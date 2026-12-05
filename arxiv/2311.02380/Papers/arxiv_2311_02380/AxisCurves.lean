module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Herbert Egger and Michael Mandlmayr,
"On implicit interpolation models for nonlinear anisotropic magnetic material behavior",
arXiv:2311.02380 (v1), https://arxiv.org/abs/2311.02380v1.
Original paper copyright (c) 2023 Herbert Egger and Michael Mandlmayr, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2311_02380/README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong

/-!
# Planar Constitutive Laws and Principal B--H Axis Curves

Formalization of the planar constitutive framework, convexity properties, principal-axis B--H
curves, and inverse axis coenergy primitives for Egger and Mandlmayr (arXiv:2311.02380v1).

## Main declarations

* `MagneticAnisotropy.planarVec` and coordinate, norm, inner-product, and smoothness helpers.
* `MagneticAnisotropy.fieldFromEnergy`, `MagneticAnisotropy.fluxFromCoenergy`,
  `MagneticAnisotropy.reluctivityOp`, `MagneticAnisotropy.reluctivityMatrix`,
  `MagneticAnisotropy.permeabilityOp`, `MagneticAnisotropy.permeabilityMatrix`, and inverse tensor
  identities (`MagneticAnisotropy.toEuclideanCLM_inv_reluctivityMatrix`,
  `MagneticAnisotropy.permeabilityMatrix_eq_inv_reluctivityMatrix`,
  `MagneticAnisotropy.reluctivityMatrix_mul_permeabilityMatrix_eq_one`).
* `MagneticAnisotropy.convex_sublevel_of_convexOn`,
  `MagneticAnisotropy.not_convex_levelSet_half_norm_sq`,
  `MagneticAnisotropy.convexOn_slice_fst`, `MagneticAnisotropy.convexOn_slice_snd`,
  `MagneticAnisotropy.isSymm_permeabilityMatrix`,
  `MagneticAnisotropy.posSemidef_permeabilityMatrix_of_convexOn`,
  `MagneticAnisotropy.posSemidef_permeabilityMatrix_of_strictConvexOn`,
  `MagneticAnisotropy.posDef_permeabilityMatrix_of_strongConvexOn`,
  `MagneticAnisotropy.posDef_reluctivityMatrix_of_strongConvexOn`,
  `MagneticAnisotropy.quarticCoenergy`,
  `MagneticAnisotropy.not_posDef_permeabilityMatrix_quartic_zero`,
  `MagneticAnisotropy.strictConvexOn_of_posDef_permeabilityMatrix`.
* `MagneticAnisotropy.IsAxisCollinear`, `MagneticAnisotropy.IsPrincipalBHCurve`,
  `MagneticAnisotropy.invBHCurve`, `MagneticAnisotropy.linearBHCurve`,
  `MagneticAnisotropy.saturatingBHCurve`.
* `MagneticAnisotropy.axisCoenergy`, `MagneticAnisotropy.invAxisCoenergy`,
  `MagneticAnisotropy.strictConcaveOn_invAxisCoenergy`,
  `MagneticAnisotropy.not_convexOn_invAxisCoenergy`,
  `MagneticAnisotropy.not_convexOn_Ioi_invAxisCoenergy`.

## Source correspondence

* Section 1 (`\label{eq:1}`, `\label{eq:2}`): constitutive gradient laws and inverse Jacobians.
* Section 2.1 (`\label{ass:1}`): axis collinearity, principal B--H curves, and global inverse
  `invBHCurve` for the energy setting (`\label{wec:2.6}`).
* Section 2.2: integrated axis coenergy `axisCoenergy` and its inverse `invAxisCoenergy`.
* Section 2.5 (first remark): convexity properties of energy and coenergy functionals.

## Formalization notes

* Section 2.5, item (i) (`arXiv:2311.02380v1`) states that level sets `{(h₁, h₂) : w_*(h) = s}`
  of a convex function are convex; only sublevel sets `{h : w_*(h) ≤ s}` are convex
  (`convex_sublevel_of_convexOn`), whereas level sets can fail to be convex even for
  `(1 / 2) ‖h‖²` (`not_convex_levelSet_half_norm_sq`).
* Section 2.5, item (iii) states that the Hessian of a strictly convex `C²` function is symmetric
  positive definite; strict convexity only gives positive semidefiniteness
  (`posSemidef_permeabilityMatrix_of_strictConvexOn`), while positive definiteness uses strong
  convexity (`posDef_permeabilityMatrix_of_strongConvexOn`), refuted at `0` by `quarticCoenergy`
  (`not_posDef_permeabilityMatrix_quartic_zero`).
* Section 2.2 states that the inverse axis coenergies `invAxisCoenergy` are convex; since
  `axisCoenergy` is strictly convex and strictly increasing on `[0, ∞)`, `invAxisCoenergy` is
  strictly concave on `[0, ∞)` (`strictConcaveOn_invAxisCoenergy`) and not convex on `(0, ∞)` or
  `[0, ∞)` (`not_convexOn_Ioi_invAxisCoenergy`, `not_convexOn_invAxisCoenergy`).
-/

@[expose] public section

open Filter Matrix MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Interval RealInnerProductSpace Topology

namespace Papers.arxiv_2311_02380

namespace MagneticAnisotropy

/-! ### Planar vector helpers on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarVec

/-- Construct a planar vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
def planarVec (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, x₂]

theorem planarVec_def (x₁ x₂ : ℝ) : planarVec x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := rfl
@[simp, grind =] theorem planarVec_apply_zero (x₁ x₂ : ℝ) : planarVec x₁ x₂ 0 = x₁ := rfl
@[simp, grind =] theorem planarVec_apply_one (x₁ x₂ : ℝ) : planarVec x₁ x₂ 1 = x₂ := rfl

@[simp] theorem planarVec_eta (v : EuclideanSpace ℝ (Fin 2)) : planarVec (v 0) (v 1) = v := by
  ext i; fin_cases i <;> rfl

@[simp] theorem planarVec_zero_zero : planarVec 0 0 = 0 := by ext i; fin_cases i <;> rfl

theorem planarVec_eq_iff {x₁ x₂ y₁ y₂ : ℝ} :
    planarVec x₁ x₂ = planarVec y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

theorem planarVec_eq_zero_iff {x₁ x₂ : ℝ} : planarVec x₁ x₂ = 0 ↔ x₁ = 0 ∧ x₂ = 0 := by
  simpa using (planarVec_eq_iff (x₁ := x₁) (x₂ := x₂) (y₁ := 0) (y₂ := 0))

theorem planarVec_ne_zero_iff {x₁ x₂ : ℝ} : planarVec x₁ x₂ ≠ 0 ↔ x₁ ≠ 0 ∨ x₂ ≠ 0 := by
  rw [ne_eq, planarVec_eq_zero_iff, not_and_or]

/-- Addition of planar vectors acts coordinatewise. -/
theorem planarVec_add (x₁ x₂ y₁ y₂ : ℝ) :
    planarVec x₁ x₂ + planarVec y₁ y₂ = planarVec (x₁ + y₁) (x₂ + y₂) := by
  ext i; fin_cases i <;> simp

/-- Subtraction of planar vectors acts coordinatewise. -/
theorem planarVec_sub (x₁ x₂ y₁ y₂ : ℝ) :
    planarVec x₁ x₂ - planarVec y₁ y₂ = planarVec (x₁ - y₁) (x₂ - y₂) := by
  ext i; fin_cases i <;> simp

/-- Negation of a planar vector acts coordinatewise. -/
theorem planarVec_neg (x₁ x₂ : ℝ) : -planarVec x₁ x₂ = planarVec (-x₁) (-x₂) := by
  ext i; fin_cases i <;> simp

/-- Scalar multiplication on planar vectors acts coordinatewise. -/
theorem planarVec_smul (c x₁ x₂ : ℝ) : c • planarVec x₁ x₂ = planarVec (c * x₁) (c * x₂) := by
  ext i; fin_cases i <;> simp

/-- Squared Euclidean norm of `planarVec x₁ x₂`. -/
theorem norm_planarVec_sq (x₁ x₂ : ℝ) : ‖planarVec x₁ x₂‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Euclidean norm of `planarVec x₁ x₂`. -/
theorem norm_planarVec (x₁ x₂ : ℝ) : ‖planarVec x₁ x₂‖ = Real.sqrt (x₁ ^ 2 + x₂ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_planarVec_sq]

/-- Euclidean inner product of two planar vectors. -/
theorem inner_planarVec (x₁ x₂ y₁ y₂ : ℝ) :
    ⟪planarVec x₁ x₂, planarVec y₁ y₂⟫_ℝ = x₁ * y₁ + x₂ * y₂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private noncomputable def planarCoordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma planarVec_eq_smul_add_smul (x₁ x₂ : ℝ) :
    planarVec x₁ x₂ = x₁ • planarVec 1 0 + x₂ • planarVec 0 1 := by
  rw [planarVec_smul, planarVec_smul, planarVec_add]; simp

/-- Varying the first coordinate of `planarVec` is real-analytic. -/
theorem contDiff_planarVec_left (x₂ : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω) (fun x₁ ↦ planarVec x₁ x₂) := by
  rw [show (fun x₁ ↦ planarVec x₁ x₂) = fun x₁ ↦ x₁ • planarVec 1 0 + x₂ • planarVec 0 1 from
    funext fun x₁ ↦ planarVec_eq_smul_add_smul x₁ x₂]
  exact (contDiff_id.smul contDiff_const).add contDiff_const

/-- Varying the second coordinate of `planarVec` is real-analytic. -/
theorem contDiff_planarVec_right (x₁ : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω) (fun x₂ ↦ planarVec x₁ x₂) := by
  rw [show (fun x₂ ↦ planarVec x₁ x₂) = fun x₂ ↦ x₁ • planarVec 1 0 + x₂ • planarVec 0 1 from
    funext fun x₂ ↦ planarVec_eq_smul_add_smul x₁ x₂]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

end PlanarVec

/-! ### Constitutive laws, differential tensors, and convexity properties -/

section Constitutive

/-- Magnetic field `h(b) = ∇_b w(b)` associated with a magnetic energy functional `w`. -/
noncomputable def fieldFromEnergy (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := gradient w b

theorem fieldFromEnergy_def (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fieldFromEnergy w = gradient w := rfl

@[simp, grind =] theorem fieldFromEnergy_apply (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) : fieldFromEnergy w b = gradient w b := rfl

/-- Magnetic flux `b(h) = ∇_h w_*(h)` associated with a magnetic coenergy functional `w_*`. -/
noncomputable def fluxFromCoenergy (wStar : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := gradient wStar h

theorem fluxFromCoenergy_def (wStar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fluxFromCoenergy wStar = gradient wStar := rfl

@[simp, grind =] theorem fluxFromCoenergy_apply (wStar : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) : fluxFromCoenergy wStar h = gradient wStar h := rfl

/-- Differential reluctivity operator `ν'(b) = D(∇ w)(b)` as a continuous linear endomorphism. -/
noncomputable def reluctivityOp (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ (fieldFromEnergy w) b

theorem reluctivityOp_def (w : EuclideanSpace ℝ (Fin 2) → ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    reluctivityOp w b = fderiv ℝ (fieldFromEnergy w) b := rfl

theorem reluctivityOp_apply (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b v : EuclideanSpace ℝ (Fin 2)) : reluctivityOp w b v = fderiv ℝ (fieldFromEnergy w) b v := rfl

/-- Differential reluctivity matrix representing `reluctivityOp w b` in standard coordinates. -/
noncomputable def reluctivityMatrix (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (reluctivityOp w b)

theorem reluctivityMatrix_def (w : EuclideanSpace ℝ (Fin 2) → ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    reluctivityMatrix w b = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (reluctivityOp w b) := rfl

@[simp] theorem toEuclideanCLM_reluctivityMatrix (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (reluctivityMatrix w b) = reluctivityOp w b :=
  StarAlgEquiv.apply_symm_apply _ _

private lemma toEuclideanCLM_symm_entry
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T i j = T (EuclideanSpace.single j 1) i := by
  set M := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (L (EuclideanSpace.single j (1 : ℝ))) i)
    (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℝ)) T)
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j (1 : ℝ))) i = M i j := by
    have hs : (EuclideanSpace.single j (1 : ℝ)) = WithLp.toLp 2 (Pi.single j (1 : ℝ)) := rfl
    rw [hs, Matrix.toEuclideanCLM_toLp]; simp [Matrix.mulVec_single]
  exact hmul.symm.trans h

theorem reluctivityMatrix_apply (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    reluctivityMatrix w b i j = reluctivityOp w b (EuclideanSpace.single j 1) i :=
  toEuclideanCLM_symm_entry (reluctivityOp w b) i j

/-- Differential permeability operator `μ'(h) = D(∇ w_*)(h)` as a continuous linear endomorphism. -/
noncomputable def permeabilityOp (wStar : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ (fluxFromCoenergy wStar) h

theorem permeabilityOp_def (wStar : EuclideanSpace ℝ (Fin 2) → ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    permeabilityOp wStar h = fderiv ℝ (fluxFromCoenergy wStar) h := rfl

theorem permeabilityOp_apply (wStar : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h v : EuclideanSpace ℝ (Fin 2)) :
    permeabilityOp wStar h v = fderiv ℝ (fluxFromCoenergy wStar) h v := rfl

/-- Differential permeability matrix representing `permeabilityOp wStar h` in standard
coordinates. -/
noncomputable def permeabilityMatrix (wStar : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (permeabilityOp wStar h)

theorem permeabilityMatrix_def (wStar : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) :
    permeabilityMatrix wStar h = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (permeabilityOp wStar h) :=
  rfl

@[simp] theorem toEuclideanCLM_permeabilityMatrix (wStar : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (permeabilityMatrix wStar h) = permeabilityOp wStar h :=
  StarAlgEquiv.apply_symm_apply _ _

theorem permeabilityMatrix_apply (wStar : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    permeabilityMatrix wStar h i j = permeabilityOp wStar h (EuclideanSpace.single j 1) i :=
  toEuclideanCLM_symm_entry (permeabilityOp wStar h) i j

/-- When `fieldFromEnergy w` and `fluxFromCoenergy wStar` are differentiable on open sets `U`, `V`
and mutually inverse, `(reluctivityMatrix w b)⁻¹` represents `permeabilityOp wStar`. -/
theorem toEuclideanCLM_inv_reluctivityMatrix
    {w wStar : EuclideanSpace ℝ (Fin 2) → ℝ} {U V : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hV : IsOpen V) (hw : DifferentiableOn ℝ (fieldFromEnergy w) U)
    (hmaps : MapsTo (fieldFromEnergy w) U V)
    (hwStar : DifferentiableOn ℝ (fluxFromCoenergy wStar) V)
    (hRL : RightInvOn (fluxFromCoenergy wStar) (fieldFromEnergy w) V)
    (hLR : LeftInvOn (fluxFromCoenergy wStar) (fieldFromEnergy w) U)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ U) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (reluctivityMatrix w b)⁻¹ =
      permeabilityOp wStar (fieldFromEnergy w b) :=
  TauCeti.toEuclideanCLM_inv_fderiv_of_invOn (U := ⟨U, hU⟩) (V := ⟨V, hV⟩)
    hw hmaps hwStar hRL hLR hb

/-- When `fieldFromEnergy w` and `fluxFromCoenergy wStar` are differentiable on open sets and
mutually inverse, `permeabilityMatrix wStar (fieldFromEnergy w b) = (reluctivityMatrix w b)⁻¹`. -/
theorem permeabilityMatrix_eq_inv_reluctivityMatrix
    {w wStar : EuclideanSpace ℝ (Fin 2) → ℝ} {U V : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hV : IsOpen V) (hw : DifferentiableOn ℝ (fieldFromEnergy w) U)
    (hmaps : MapsTo (fieldFromEnergy w) U V)
    (hwStar : DifferentiableOn ℝ (fluxFromCoenergy wStar) V)
    (hRL : RightInvOn (fluxFromCoenergy wStar) (fieldFromEnergy w) V)
    (hLR : LeftInvOn (fluxFromCoenergy wStar) (fieldFromEnergy w) U)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ U) :
    permeabilityMatrix wStar (fieldFromEnergy w b) = (reluctivityMatrix w b)⁻¹ := by
  have h := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
    (toEuclideanCLM_inv_reluctivityMatrix hU hV hw hmaps hwStar hRL hLR hb)
  simpa [permeabilityMatrix_def] using h.symm

/-- When `fieldFromEnergy w` and `fluxFromCoenergy wStar` are differentiable on open sets and
mutually inverse, `reluctivityMatrix w b * permeabilityMatrix wStar (fieldFromEnergy w b) = 1`. -/
theorem reluctivityMatrix_mul_permeabilityMatrix_eq_one
    {w wStar : EuclideanSpace ℝ (Fin 2) → ℝ} {U V : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hV : IsOpen V) (hw : DifferentiableOn ℝ (fieldFromEnergy w) U)
    (hmaps : MapsTo (fieldFromEnergy w) U V)
    (hwStar : DifferentiableOn ℝ (fluxFromCoenergy wStar) V)
    (hRL : RightInvOn (fluxFromCoenergy wStar) (fieldFromEnergy w) V)
    (hLR : LeftInvOn (fluxFromCoenergy wStar) (fieldFromEnergy w) U)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ U) :
    reluctivityMatrix w b * permeabilityMatrix wStar (fieldFromEnergy w b) = 1 := by
  have hcomp := TauCeti.fderiv_comp_fderiv_eq_id_of_invOn (U := ⟨U, hU⟩) (V := ⟨V, hV⟩)
    hw hmaps hwStar hRL hLR hb
  have h := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm hcomp
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def, map_mul, map_one] at h
  exact h

/-- Sublevel sets `{h | wStar h ≤ s}` of a convex functional on the plane are convex. -/
theorem convex_sublevel_of_convexOn {wStar : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ConvexOn ℝ Set.univ wStar) (s : ℝ) : Convex ℝ {h | wStar h ≤ s} := by
  simpa using hw.convex_le s

/-- Exact level sets of a convex functional need not be convex: `h ↦ (1 / 2) ‖h‖²` is globally
convex, yet its level set at `1 / 2` is not convex. -/
theorem not_convex_levelSet_half_norm_sq :
    ConvexOn ℝ Set.univ (fun h : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2) ∧
      ¬ Convex ℝ {h : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) * ‖h‖ ^ 2 = 1 / 2} := by
  refine ⟨(strongConvexOn_iff_convex (m := 1).2 ?_).convexOn
      (fun r ↦ mul_nonneg (by norm_num) (sq_nonneg r)), fun hc ↦ ?_⟩
  · convert convexOn_const (0 : ℝ) convex_univ using 1; ext h; ring
  · have hx : planarVec 1 0 ∈ {h : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) * ‖h‖ ^ 2 = 1 / 2} := by
      change (1 / 2 : ℝ) * ‖planarVec 1 0‖ ^ 2 = 1 / 2; rw [norm_planarVec_sq]; norm_num
    have hy : planarVec (-1) 0 ∈
        {h : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) * ‖h‖ ^ 2 = 1 / 2} := by
      change (1 / 2 : ℝ) * ‖planarVec (-1) 0‖ ^ 2 = 1 / 2; rw [norm_planarVec_sq]; norm_num
    have hmid := hc hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [show (1 / 2 : ℝ) • planarVec 1 0 + (1 / 2 : ℝ) • planarVec (-1) 0 = 0 by
      rw [planarVec_smul, planarVec_smul, planarVec_add]; simp] at hmid
    simp at hmid

/-- Restricting a convex planar functional to the first principal axis yields a convex function. -/
theorem convexOn_slice_fst {wStar : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ConvexOn ℝ Set.univ wStar) :
    ConvexOn ℝ Set.univ (fun h₁ : ℝ ↦ wStar (planarVec h₁ 0)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  rw [show planarVec (a * x + b * y) 0 = a • planarVec x 0 + b • planarVec y 0 by
    rw [planarVec_smul, planarVec_smul, planarVec_add]; simp]
  exact hw.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Restricting a convex planar functional to the second principal axis yields a convex function. -/
theorem convexOn_slice_snd {wStar : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ConvexOn ℝ Set.univ wStar) :
    ConvexOn ℝ Set.univ (fun h₂ : ℝ ↦ wStar (planarVec 0 h₂)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  rw [show planarVec 0 (a * x + b * y) = a • planarVec 0 x + b • planarVec 0 y by
    rw [planarVec_smul, planarVec_smul, planarVec_add]; simp]
  exact hw.2 (mem_univ _) (mem_univ _) ha hb hab

private lemma isSymm_toEuclideanCLM_symm_of_isSymmetric
    {T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hT : (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T).IsSymm := by
  set M := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T
  ext i j
  have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = T := StarAlgEquiv.apply_symm_apply _ T
  have h1 : ⟪T (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = M i j := by
    rw [← hM, real_inner_comm, Matrix.inner_toEuclideanCLM]; simp [Matrix.mulVec_single]
  have h2 : ⟪EuclideanSpace.single j (1 : ℝ), T (EuclideanSpace.single i (1 : ℝ))⟫_ℝ = M j i := by
    rw [← hM, Matrix.inner_toEuclideanCLM]; simp [Matrix.mulVec_single]
  rw [Matrix.transpose_apply, ← h1, ← h2]
  exact (hT (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)).symm

private lemma isSymmetric_fderiv_gradient_of_contDiffAt
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    (fderiv ℝ (gradient f) x :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
  TauCeti.isSymmetric_of_hasFDerivAt_gradient
    ((hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
    ((hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt

/-- The differential permeability matrix of a `C²` coenergy functional is symmetric. -/
theorem isSymm_permeabilityMatrix {wStar : EuclideanSpace ℝ (Fin 2) → ℝ}
    {h : EuclideanSpace ℝ (Fin 2)} (hw : ContDiffAt ℝ 2 wStar h) :
    (permeabilityMatrix wStar h).IsSymm :=
  isSymm_toEuclideanCLM_symm_of_isSymmetric (isSymmetric_fderiv_gradient_of_contDiffAt hw)

private lemma posSemidef_hessianMatrix_of_convexOn
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : EuclideanSpace ℝ (Fin 2)} (hC2 : ContDiffAt ℝ 2 f x) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (gradient f) x)).PosSemidef := by
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hC2.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hpos := hf.isPositive_of_hasFDerivAt_gradient univ_mem hd
    ((hC2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2
    ⟨(Matrix.isHermitian_iff_isSymm).2 (isSymm_toEuclideanCLM_symm_of_isSymmetric hpos.1),
      fun v ↦ ?_⟩
  set M := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (gradient f) x)
  have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = fderiv ℝ (gradient f) x :=
    StarAlgEquiv.apply_symm_apply _ _
  have hinner : ⟪WithLp.toLp 2 v, Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v)⟫_ℝ =
      star v ⬝ᵥ (M *ᵥ v) := by rw [Matrix.inner_toEuclideanCLM]; simp
  rw [hM, real_inner_comm] at hinner; exact hinner ▸ hpos.2 (WithLp.toLp 2 v)

/-- The differential permeability matrix of a `C²` convex coenergy functional is positive
semidefinite. -/
theorem posSemidef_permeabilityMatrix_of_convexOn {wStar : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ConvexOn ℝ Set.univ wStar) {h : EuclideanSpace ℝ (Fin 2)}
    (hC2 : ContDiffAt ℝ 2 wStar h) : (permeabilityMatrix wStar h).PosSemidef :=
  posSemidef_hessianMatrix_of_convexOn hw hC2

/-- The differential permeability matrix of a `C²` strictly convex coenergy functional is positive
semidefinite. -/
theorem posSemidef_permeabilityMatrix_of_strictConvexOn {wStar : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : StrictConvexOn ℝ Set.univ wStar) {h : EuclideanSpace ℝ (Fin 2)}
    (hC2 : ContDiffAt ℝ 2 wStar h) : (permeabilityMatrix wStar h).PosSemidef :=
  posSemidef_permeabilityMatrix_of_convexOn hw.convexOn hC2

private lemma posDef_hessianMatrix_of_strongConvexOn
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : StrongConvexOn Set.univ m f) {x : EuclideanSpace ℝ (Fin 2)}
    (hC2 : ContDiffAt ℝ 2 f x) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (gradient f) x)).PosDef := by
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ f y - m / 2 * ‖y‖ ^ 2
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞ω) (fun y : EuclideanSpace ℝ (Fin 2) ↦ m / 2 * ‖y‖ ^ 2) :=
    contDiff_const.mul (by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ from
        funext fun y ↦ (real_inner_self_eq_norm_sq y).symm]
      exact contDiff_id.inner ℝ contDiff_id)
  have hg_psd := posSemidef_hessianMatrix_of_convexOn (strongConvexOn_iff_convex.1 hf)
    (hC2.sub (hq_smooth.contDiffAt.of_le le_top))
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hC2.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hgrad_eq : gradient g =ᶠ[𝓝 x] fun y ↦ gradient f y - m • y := by
    filter_upwards [hd] with y hy
    have hq_grad : gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ m / 2 * ‖z‖ ^ 2) y = m • y := by
      simpa using TauCeti.gradient_mul_norm_sq_add m (0 : ℝ) y
    rw [show g = f - fun z : EuclideanSpace ℝ (Fin 2) ↦ m / 2 * ‖z‖ ^ 2 from rfl,
      TauCeti.gradient_sub hy (hq_smooth.differentiable (by simp)).differentiableAt, hq_grad]
  have hgrad_fderiv : fderiv ℝ (gradient g) x =
      fderiv ℝ (gradient f) x - m • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [hgrad_eq.fderiv_eq]
    exact (((hC2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.sub
      (m • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt).fderiv
  refine Matrix.posDef_iff_dotProduct_mulVec.2
    ⟨(Matrix.isHermitian_iff_isSymm).2
      (isSymm_toEuclideanCLM_symm_of_isSymmetric (isSymmetric_fderiv_gradient_of_contDiffAt hC2)),
      fun v hv ↦ ?_⟩
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  have hu : u ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  have hquad_nonneg : 0 ≤ ⟪u, fderiv ℝ (gradient g) x u⟫_ℝ := by
    rw [← StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℝ)) (fderiv ℝ (gradient g) x),
      Matrix.inner_toEuclideanCLM]
    simpa [u] using hg_psd.dotProduct_mulVec_nonneg v
  have hquad_eq : ⟪u, fderiv ℝ (gradient g) x u⟫_ℝ =
      star v ⬝ᵥ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (gradient f) x) *ᵥ v) -
        m * ‖u‖ ^ 2 := by
    set Mf := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (gradient f) x)
    have hMf : Matrix.toEuclideanCLM (𝕜 := ℝ) Mf = fderiv ℝ (gradient f) x :=
      StarAlgEquiv.apply_symm_apply _ _
    rw [hgrad_fderiv, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, ← hMf, Matrix.inner_toEuclideanCLM]
    simp [u]
  have hpos_m : 0 < m * ‖u‖ ^ 2 := mul_pos hm (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hu))
  linarith

/-- The differential permeability matrix of a `C²`, `m`-strongly convex coenergy functional
(`0 < m`) is positive definite. -/
theorem posDef_permeabilityMatrix_of_strongConvexOn {wStar : EuclideanSpace ℝ (Fin 2) → ℝ}
    {m : ℝ} (hm : 0 < m) (hw : StrongConvexOn Set.univ m wStar)
    {h : EuclideanSpace ℝ (Fin 2)} (hC2 : ContDiffAt ℝ 2 wStar h) :
    (permeabilityMatrix wStar h).PosDef :=
  posDef_hessianMatrix_of_strongConvexOn hm hw hC2

/-- The differential reluctivity matrix of a `C²`, `m`-strongly convex energy functional
(`0 < m`) is positive definite. -/
theorem posDef_reluctivityMatrix_of_strongConvexOn {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {m : ℝ} (hm : 0 < m) (hw : StrongConvexOn Set.univ m w)
    {b : EuclideanSpace ℝ (Fin 2)} (hC2 : ContDiffAt ℝ 2 w b) :
    (reluctivityMatrix w b).PosDef :=
  posDef_hessianMatrix_of_strongConvexOn hm hw hC2

/-- Quartic planar coenergy functional `h ↦ h₀⁴ + h₁⁴`, which is globally `C^ω` and strictly
convex, yet has vanishing Hessian at the origin. -/
def quarticCoenergy (h : EuclideanSpace ℝ (Fin 2)) : ℝ := (h 0) ^ 4 + (h 1) ^ 4

theorem quarticCoenergy_def (h : EuclideanSpace ℝ (Fin 2)) :
    quarticCoenergy h = (h 0) ^ 4 + (h 1) ^ 4 := rfl

@[simp, grind =] theorem quarticCoenergy_apply (h : EuclideanSpace ℝ (Fin 2)) :
    quarticCoenergy h = (h 0) ^ 4 + (h 1) ^ 4 := rfl

private lemma strictConvexOn_pow_four : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) := by
  refine StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) ?_
  rw [show deriv (fun t : ℝ ↦ t ^ 4) = fun t : ℝ ↦ 4 * t ^ 3 from funext fun t ↦ by simp]
  exact (Odd.strictMono_pow (by decide : Odd 3)).const_mul (by norm_num : (0 : ℝ) < 4)

/-- `quarticCoenergy` is strictly convex on the plane. -/
theorem strictConvexOn_quarticCoenergy : StrictConvexOn ℝ Set.univ quarticCoenergy := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hle (i : Fin 2) : (a * x i + b * y i) ^ 4 ≤ a * (x i) ^ 4 + b * (y i) ^ 4 :=
    strictConvexOn_pow_four.convexOn.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra hcon; push Not at hcon
    exact hxy (by ext i; fin_cases i <;> [exact hcon.1; exact hcon.2])
  simp only [quarticCoenergy_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hne with h0 | h1
  · exact (add_lt_add_of_lt_of_le
      (strictConvexOn_pow_four.2 (mem_univ _) (mem_univ _) h0 ha hb hab) (hle 1)).trans_eq (by ring)
  · exact (add_lt_add_of_le_of_lt (hle 0)
      (strictConvexOn_pow_four.2 (mem_univ _) (mem_univ _) h1 ha hb hab)).trans_eq (by ring)

/-- `quarticCoenergy` is real-analytic (`C^ω`) on the plane. -/
theorem contDiff_quarticCoenergy : ContDiff ℝ (⊤ : ℕ∞ω) quarticCoenergy :=
  ((planarCoordCLM 0).contDiff.pow 4).add ((planarCoordCLM 1).contDiff.pow 4)

/-- The differential permeability matrix of `quarticCoenergy` vanishes at the origin. -/
theorem permeabilityMatrix_quarticCoenergy_zero :
    permeabilityMatrix quarticCoenergy 0 = 0 := by
  have hq : quarticCoenergy = fun x ↦ (planarCoordCLM 0 x) ^ 4 + (planarCoordCLM 1 x) ^ 4 := rfl
  have hgrad (h : EuclideanSpace ℝ (Fin 2)) :
      HasGradientAt quarticCoenergy (planarVec (4 * (h 0) ^ 3) (4 * (h 1) ^ 3)) h := by
    rw [hasGradientAt_iff_hasFDerivAt, hq]
    refine (((planarCoordCLM 0).hasFDerivAt.pow 4).add
      ((planarCoordCLM 1).hasFDerivAt.pow 4)).congr_fderiv ?_
    ext v
    have hinner : ⟪planarVec (4 * (h 0) ^ 3) (4 * (h 1) ^ 3), v⟫_ℝ =
        4 * (h 0) ^ 3 * v 0 + 4 * (h 1) ^ 3 * v 1 := by
      rw [← planarVec_eta v, inner_planarVec]; simp
    have hc (i : Fin 2) : planarCoordCLM i h = h i := rfl
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hc,
      InnerProductSpace.toDual_apply_apply, hinner]
    rfl
  have hderiv0 : HasFDerivAt (fluxFromCoenergy quarticCoenergy)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    rw [show fluxFromCoenergy quarticCoenergy = fun h ↦ planarVec (4 * (h 0) ^ 3) (4 * (h 1) ^ 3)
      from funext fun h ↦ (hgrad h).gradient]
    have hcomp (i : Fin 2) :
        HasFDerivAt (fun h : EuclideanSpace ℝ (Fin 2) ↦ 4 * (planarCoordCLM i h) ^ 3)
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      simpa using ((planarCoordCLM i).hasFDerivAt (x := 0) |>.pow 3).const_mul (4 : ℝ)
    rw [show (fun h : EuclideanSpace ℝ (Fin 2) ↦ planarVec (4 * (h 0) ^ 3) (4 * (h 1) ^ 3)) =
        fun h ↦ (4 * (planarCoordCLM 0 h) ^ 3) • planarVec 1 0 +
          (4 * (planarCoordCLM 1 h) ^ 3) • planarVec 0 1 from
      funext fun h ↦ planarVec_eq_smul_add_smul _ _]
    refine (((hcomp 0).smul_const (planarVec 1 0)).add
      ((hcomp 1).smul_const (planarVec 0 1))).congr_fderiv (by ext; simp)
  rw [permeabilityMatrix_def, permeabilityOp_def, hderiv0.fderiv, map_zero]

/-- `quarticCoenergy` is strictly convex and smooth, yet its Hessian at the origin is not
positive definite. -/
theorem not_posDef_permeabilityMatrix_quartic_zero :
    ¬ (permeabilityMatrix quarticCoenergy 0).PosDef := fun hpd ↦ by
  have hdiag : 0 < permeabilityMatrix quarticCoenergy 0 0 0 := hpd.diag_pos
  rw [permeabilityMatrix_quarticCoenergy_zero] at hdiag; exact lt_irrefl 0 hdiag

/-- A `C²` functional whose Hessian matrix is positive definite everywhere on the plane is strictly
convex. -/
theorem strictConvexOn_of_posDef_permeabilityMatrix {wStar : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ContDiff ℝ 2 wStar) (hpos : ∀ h, (permeabilityMatrix wStar h).PosDef) :
    StrictConvexOn ℝ Set.univ wStar := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin 2) := y - x
  have hv : v ≠ 0 := sub_ne_zero.2 hxy.symm
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • v
  set φ : ℝ → ℝ := wStar ∘ ℓ
  have hℓ (t : ℝ) : HasDerivAt ℓ v t :=
    (((hasDerivAt_id t).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hφ1 (t : ℝ) : HasDerivAt φ ⟪gradient wStar (ℓ t), v⟫_ℝ t := by
    simpa [φ, InnerProductSpace.toDual_apply_apply] using
      ((hw.differentiable (by norm_num)) (ℓ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hℓ t)
  have hgrad_diff : Differentiable ℝ (gradient wStar) :=
    (hw.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hderiv_eq : deriv φ = fun s ↦ ⟪v, gradient wStar (ℓ s)⟫_ℝ :=
    funext fun s ↦ by rw [(hφ1 s).deriv, real_inner_comm]
  have hφ2 (t : ℝ) : HasDerivAt (deriv φ) ⟪v, permeabilityOp wStar (ℓ t) v⟫_ℝ t := by
    rw [hderiv_eq]
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
      ((hgrad_diff (ℓ t)).hasFDerivAt.comp_hasDerivAt t (hℓ t))
  have hφ_pos2 (t : ℝ) : 0 < (deriv^[2] φ) t := by
    change 0 < deriv (deriv φ) t
    rw [(hφ2 t).deriv, ← toEuclideanCLM_permeabilityMatrix wStar (ℓ t), Matrix.inner_toEuclideanCLM]
    exact (hpos (ℓ t)).dotProduct_mulVec_pos fun h ↦ hv (by ext i; exact congrFun h i)
  have hlt := (strictConvexOn_univ_of_deriv2_pos (hw.continuous.comp (by fun_prop)) hφ_pos2).2
    (mem_univ 0) (mem_univ 1) zero_ne_one ha hb hab
  have h0 : ℓ 0 = x := by simp [ℓ]
  have h1 : ℓ 1 = y := by simp [ℓ, v]
  have hpt : a • x + b • y = ℓ b := by
    rw [show a = 1 - b by linarith]; simp only [ℓ, v]; module
  simpa [φ, h0, h1, hpt] using hlt

end Constitutive

/-! ### Principal-axis collinearity and principal B--H curves -/

section PrincipalCurves

/-- Along the two coordinate axes, the magnetic flux `B(h)` is collinear with `h` and given by
scalar curves `b₁, b₂`. -/
def IsAxisCollinear (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (b₁ b₂ : ℝ → ℝ) : Prop :=
  (∀ h₁ : ℝ, B (planarVec h₁ 0) = planarVec (b₁ h₁) 0) ∧
    (∀ h₂ : ℝ, B (planarVec 0 h₂) = planarVec 0 (b₂ h₂))

theorem isAxisCollinear_def (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (b₁ b₂ : ℝ → ℝ) :
    IsAxisCollinear B b₁ b₂ =
      ((∀ h₁ : ℝ, B (planarVec h₁ 0) = planarVec (b₁ h₁) 0) ∧
        (∀ h₂ : ℝ, B (planarVec 0 h₂) = planarVec 0 (b₂ h₂))) := rfl

@[simp, grind =] theorem isAxisCollinear_iff
    (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (b₁ b₂ : ℝ → ℝ) :
    IsAxisCollinear B b₁ b₂ ↔
      (∀ h₁ : ℝ, B (planarVec h₁ 0) = planarVec (b₁ h₁) 0) ∧
        (∀ h₂ : ℝ, B (planarVec 0 h₂) = planarVec 0 (b₂ h₂)) := Iff.rfl

/-- Principal-axis B--H curve predicate: smooth (`C^∞`), odd, with uniformly positive and
globally bounded derivative `0 < β₁ ≤ b'(s) ≤ β₂`. -/
structure IsPrincipalBHCurve (b : ℝ → ℝ) : Prop where
  /-- The B--H curve is smooth (`C^∞`) on `ℝ`. -/
  smooth : ContDiff ℝ ∞ b
  /-- The B--H curve is odd: `b(-s) = -b(s)`. -/
  odd : Function.Odd b
  /-- Uniform positive lower bound and global upper bound on `b'`. -/
  deriv_bounds : ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ ∀ s : ℝ, β₁ ≤ deriv b s ∧ deriv b s ≤ β₂

theorem isPrincipalBHCurve_iff (b : ℝ → ℝ) :
    IsPrincipalBHCurve b ↔
      ContDiff ℝ ∞ b ∧ Function.Odd b ∧
        ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ ∀ s : ℝ, β₁ ≤ deriv b s ∧ deriv b s ≤ β₂ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsPrincipalBHCurve

/-- A principal B--H curve vanishes at zero. -/
theorem apply_zero {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) : b 0 = 0 := by
  have h := hb.odd 0; rw [neg_zero] at h; linarith

/-- Antisymmetry of a principal B--H curve. -/
theorem apply_neg {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (s : ℝ) : b (-s) = -b s := hb.odd s

/-- A principal B--H curve is differentiable everywhere. -/
theorem differentiable {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) : Differentiable ℝ b :=
  hb.smooth.differentiable (by simp)

/-- A principal B--H curve is continuous everywhere. -/
theorem continuous {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) : Continuous b := hb.smooth.continuous

/-- The derivative of a principal B--H curve is strictly positive everywhere. -/
theorem deriv_pos {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (s : ℝ) : 0 < deriv b s := by
  obtain ⟨β₁, _, hβ₁, hβ⟩ := hb.deriv_bounds; exact hβ₁.trans_le (hβ s).1

/-- A principal B--H curve is strictly increasing on `ℝ`. -/
theorem strictMono {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) : StrictMono b :=
  strictMono_of_deriv_pos hb.deriv_pos

/-- Linear lower bound `β₁ * s ≤ b s` for `0 ≤ s` under `β₁ ≤ deriv b`. -/
theorem mul_le_apply {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {β₁ : ℝ}
    (hβ : ∀ s : ℝ, β₁ ≤ deriv b s) {s : ℝ} (hs : 0 ≤ s) : β₁ * s ≤ b s := by
  simpa [hb.apply_zero] using mul_sub_le_image_sub_of_le_deriv hb.differentiable hβ hs

/-- Linear upper bound `b s ≤ β₂ * s` for `0 ≤ s` under `deriv b ≤ β₂`. -/
theorem apply_le_mul {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {β₂ : ℝ}
    (hβ : ∀ s : ℝ, deriv b s ≤ β₂) {s : ℝ} (hs : 0 ≤ s) : b s ≤ β₂ * s := by
  simpa [hb.apply_zero] using image_sub_le_mul_sub_of_deriv_le hb.differentiable hβ hs

theorem apply_pos_iff {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {s : ℝ} : 0 < b s ↔ 0 < s := by
  simpa [hb.apply_zero] using hb.strictMono.lt_iff_lt (a := 0) (b := s)

theorem apply_nonneg_iff {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {s : ℝ} : 0 ≤ b s ↔ 0 ≤ s := by
  simpa [hb.apply_zero] using hb.strictMono.le_iff_le (a := 0) (b := s)

theorem apply_eq_zero_iff {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {s : ℝ} : b s = 0 ↔ s = 0 := by
  simpa [hb.apply_zero] using hb.strictMono.injective.eq_iff (a := s) (b := 0)

/-- A principal B--H curve diverges to `+∞` as `s → +∞`. -/
theorem tendsto_atTop {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) : Tendsto b atTop atTop := by
  obtain ⟨β₁, _, hβ₁, hβ⟩ := hb.deriv_bounds
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hβ₁)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact hb.mul_le_apply (fun t ↦ (hβ t).1) hs

/-- A principal B--H curve diverges to `-∞` as `s → -∞`. -/
theorem tendsto_atBot {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) : Tendsto b atBot atBot := by
  have hneg : b = fun s ↦ -b (-s) := funext fun s ↦ by rw [hb.apply_neg, neg_neg]
  rw [hneg]; exact tendsto_neg_atBot_iff.2 (hb.tendsto_atTop.comp tendsto_neg_atBot_atTop)

/-- A principal B--H curve is bijective on `ℝ`. -/
theorem bijective {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) : Function.Bijective b :=
  ⟨hb.strictMono.injective, hb.continuous.surjective hb.tendsto_atTop hb.tendsto_atBot⟩

/-- Global Lipschitz bound with explicit constant `β₂` bounding `deriv b`. -/
theorem lipschitzWith {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {β₂ : NNReal}
    (hβ : ∀ s : ℝ, deriv b s ≤ β₂) : LipschitzWith β₂ b := by
  refine lipschitzWith_of_nnNorm_deriv_le hb.differentiable fun s ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (hb.deriv_pos s).le]; exact hβ s

/-- Every principal B--H curve is globally Lipschitz. -/
theorem exists_lipschitzWith {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    ∃ L : NNReal, LipschitzWith L b := by
  obtain ⟨β₁, β₂, hβ₁, hβ⟩ := hb.deriv_bounds
  exact ⟨⟨β₂, hβ₁.le.trans ((hβ 0).1.trans (hβ 0).2)⟩, hb.lipschitzWith fun s ↦ (hβ s).2⟩

end IsPrincipalBHCurve

/-- Global inverse of a principal-axis B--H curve, normalized to `0` at `0`. -/
noncomputable def invBHCurve (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else Function.invFun b t

theorem invBHCurve_def (b : ℝ → ℝ) (t : ℝ) :
    invBHCurve b t = if t = 0 then 0 else Function.invFun b t := rfl

@[simp] theorem invBHCurve_zero (b : ℝ → ℝ) : invBHCurve b 0 = 0 := by simp [invBHCurve_def]

/-- For a principal B--H curve, `invBHCurve b` coincides everywhere with `Function.invFun b`. -/
theorem invBHCurve_eq_invFun {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (t : ℝ) :
    invBHCurve b t = Function.invFun b t := by
  by_cases ht : t = 0
  · subst ht; rw [invBHCurve_zero]; symm
    simpa [hb.apply_zero] using Function.leftInverse_invFun hb.bijective.injective 0
  · simp [invBHCurve_def, ht]

/-- Left inverse identity `invBHCurve b (b s) = s` for a principal B--H curve. -/
theorem invBHCurve_apply {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (s : ℝ) :
    invBHCurve b (b s) = s := by
  rw [invBHCurve_eq_invFun hb]; exact Function.leftInverse_invFun hb.bijective.injective s

/-- Right inverse identity `b (invBHCurve b t) = t` for a principal B--H curve. -/
theorem apply_invBHCurve {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (t : ℝ) :
    b (invBHCurve b t) = t := by
  rw [invBHCurve_eq_invFun hb]; exact Function.rightInverse_invFun hb.bijective.surjective t

private lemma continuous_invBHCurve {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    Continuous (invBHCurve b) := by
  let e : ℝ ≃o ℝ := hb.strictMono.orderIsoOfSurjective b hb.bijective.surjective
  rw [show invBHCurve b = e.symm from funext fun t ↦ hb.bijective.injective <| by
    rw [apply_invBHCurve hb]; exact (e.apply_symm_apply t).symm]
  exact e.symm.continuous

/-- Derivative of the global inverse B--H curve `invBHCurve b`. -/
theorem hasDerivAt_invBHCurve {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (t : ℝ) :
    HasDerivAt (invBHCurve b) (deriv b (invBHCurve b t))⁻¹ t :=
  HasDerivAt.of_local_left_inverse (continuous_invBHCurve hb).continuousAt
    (hb.differentiable (invBHCurve b t)).hasDerivAt (hb.deriv_pos _).ne'
    (Eventually.of_forall (apply_invBHCurve hb))

/-- The global inverse of a principal B--H curve is again a principal B--H curve. -/
theorem IsPrincipalBHCurve.invBHCurve {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    IsPrincipalBHCurve (_root_.Papers.arxiv_2311_02380.MagneticAnisotropy.invBHCurve b) where
  smooth := by
    rw [contDiff_iff_contDiffAt]; intro t
    set s := _root_.Papers.arxiv_2311_02380.MagneticAnisotropy.invBHCurve b t
    have hbs : ContDiffAt ℝ ∞ b s := hb.smooth.contDiffAt
    have hsf : HasFDerivAt b
        (ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ (hb.deriv_pos s).ne') : ℝ →L[ℝ] ℝ) s :=
      (hb.differentiable s).hasDerivAt.hasFDerivAt_equiv (hb.deriv_pos s).ne'
    have hloc : ContDiffAt ℝ ∞ (hbs.localInverse hsf (by simp)) t := by
      rw [← apply_invBHCurve hb t]; exact hbs.to_localInverse hsf (by simp)
    have hre : ∀ᶠ y in 𝓝 t, b (hbs.localInverse hsf (by simp) y) = y := by
      rw [← apply_invBHCurve hb t]
      exact (hbs.hasStrictFDerivAt hsf (by simp)).eventually_right_inverse
    exact hloc.congr_of_eventuallyEq (hre.mono fun y hy ↦
      (hb.bijective.injective (hy.trans (apply_invBHCurve hb y).symm)).symm)
  odd := fun t ↦ hb.bijective.injective <| by
    rw [apply_invBHCurve hb, hb.apply_neg, apply_invBHCurve hb]
  deriv_bounds := by
    obtain ⟨β₁, β₂, hβ₁, hβ⟩ := hb.deriv_bounds
    refine ⟨β₂⁻¹, β₁⁻¹, inv_pos.2 (hβ₁.trans_le ((hβ 0).1.trans (hβ 0).2)), fun t ↦ ?_⟩
    rw [(hasDerivAt_invBHCurve hb t).deriv]
    exact ⟨inv_anti₀ (hb.deriv_pos _) (hβ _).2, inv_anti₀ hβ₁ (hβ _).1⟩

/-- Linear principal-axis B--H curve `s ↦ s / c²`. -/
noncomputable def linearBHCurve (c : ℝ) (s : ℝ) : ℝ := s / c ^ 2

theorem linearBHCurve_def (c s : ℝ) : linearBHCurve c s = s / c ^ 2 := rfl
@[simp, grind =] theorem linearBHCurve_apply (c s : ℝ) : linearBHCurve c s = s / c ^ 2 := rfl

/-- For `c ≠ 0`, `linearBHCurve c` is a principal B--H curve. -/
theorem isPrincipalBHCurve_linearBHCurve {c : ℝ} (hc : c ≠ 0) :
    IsPrincipalBHCurve (linearBHCurve c) where
  smooth := contDiff_id.div_const (c ^ 2)
  odd := fun s ↦ by simp [neg_div]
  deriv_bounds := by
    refine ⟨(c ^ 2)⁻¹, (c ^ 2)⁻¹, inv_pos.2 (sq_pos_of_ne_zero hc), fun s ↦ ?_⟩
    have h1 := ((hasDerivAt_id s).div_const (c ^ 2)).deriv
    have hfun : (fun x : ℝ ↦ id x / c ^ 2) = linearBHCurve c := rfl
    rw [hfun, one_div] at h1; rw [h1]; exact ⟨le_rfl, le_rfl⟩

/-- Explicit inverse formula for `linearBHCurve c`. -/
theorem invBHCurve_linearBHCurve {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    invBHCurve (linearBHCurve c) t = c ^ 2 * t := by
  have hb := isPrincipalBHCurve_linearBHCurve hc
  apply hb.bijective.injective
  rw [apply_invBHCurve hb t, linearBHCurve_apply]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp

/-- Saturating principal-axis B--H curve `s ↦ α s + γ arctan s`. -/
noncomputable def saturatingBHCurve (α γ : ℝ) (s : ℝ) : ℝ := α * s + γ * Real.arctan s

theorem saturatingBHCurve_def (α γ s : ℝ) :
    saturatingBHCurve α γ s = α * s + γ * Real.arctan s := rfl

@[simp, grind =] theorem saturatingBHCurve_apply (α γ s : ℝ) :
    saturatingBHCurve α γ s = α * s + γ * Real.arctan s := rfl

/-- For `0 < α` and `0 ≤ γ`, `saturatingBHCurve α γ` is a principal B--H curve. -/
theorem isPrincipalBHCurve_saturatingBHCurve {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) :
    IsPrincipalBHCurve (saturatingBHCurve α γ) where
  smooth := (contDiff_const.mul contDiff_id).add (contDiff_const.mul Real.contDiff_arctan)
  odd := fun s ↦ by simp only [saturatingBHCurve_apply, Real.arctan_neg]; ring
  deriv_bounds := by
    refine ⟨α, α + γ, hα, fun s ↦ ?_⟩
    have hd := (by simpa using (hasDerivAt_id s).const_mul α :
      HasDerivAt (fun y : ℝ ↦ α * y) α s).fun_add ((Real.hasDerivAt_arctan s).const_mul γ)
    rw [show saturatingBHCurve α γ = fun y ↦ α * y + γ * Real.arctan y from rfl, hd.deriv]
    have h1 : 1 / (1 + s ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg s]) (by positivity)
    exact ⟨le_add_of_nonneg_right (mul_nonneg hγ (by positivity)),
      by linarith [mul_le_of_le_one_right hγ h1]⟩

/-- Positive coordinate rescaling preserves `IsPrincipalBHCurve`. -/
theorem IsPrincipalBHCurve.rescale {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {lam : ℝ}
    (hlam : 0 < lam) : IsPrincipalBHCurve (fun s ↦ lam⁻¹ * b (lam⁻¹ * s)) where
  smooth := contDiff_const.mul (hb.smooth.comp (contDiff_const.mul contDiff_id))
  odd := fun s ↦ by dsimp only; rw [mul_neg, hb.apply_neg, mul_neg]
  deriv_bounds := by
    obtain ⟨β₁, β₂, hβ₁, hβ⟩ := hb.deriv_bounds
    have hl2 : 0 < lam⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.2 hlam)
    refine ⟨lam⁻¹ ^ 2 * β₁, lam⁻¹ ^ 2 * β₂, mul_pos hl2 hβ₁, fun s ↦ ?_⟩
    have hd : HasDerivAt (fun s ↦ lam⁻¹ * b (lam⁻¹ * s))
        (lam⁻¹ * (deriv b (lam⁻¹ * s) * lam⁻¹)) s :=
      ((hb.differentiable _).hasDerivAt.comp s
        (by simpa using (hasDerivAt_id s).const_mul lam⁻¹)).const_mul lam⁻¹
    rw [hd.deriv, show lam⁻¹ * (deriv b (lam⁻¹ * s) * lam⁻¹) = lam⁻¹ ^ 2 * deriv b (lam⁻¹ * s)
      from by ring]
    exact ⟨mul_le_mul_of_nonneg_left (hβ _).1 hl2.le,
      mul_le_mul_of_nonneg_left (hβ _).2 hl2.le⟩

end PrincipalCurves

/-! ### Axis coenergy and its inverse -/

section AxisCoenergy

/-- Integrated axis coenergy `w_{*,i}(h) = ∫₀^h b(s) ds`. -/
noncomputable def axisCoenergy (b : ℝ → ℝ) (h : ℝ) : ℝ := ∫ s in (0 : ℝ)..h, b s

theorem axisCoenergy_def (b : ℝ → ℝ) (h : ℝ) : axisCoenergy b h = ∫ s in (0 : ℝ)..h, b s := rfl

@[simp] theorem axisCoenergy_zero (b : ℝ → ℝ) : axisCoenergy b 0 = 0 :=
  intervalIntegral.integral_same

/-- Fundamental theorem of calculus for `axisCoenergy`. -/
theorem hasDerivAt_axisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (h : ℝ) :
    HasDerivAt (axisCoenergy b) (b h) h := (hb.continuous.integral_hasStrictDerivAt 0 h).hasDerivAt

/-- Derivative of `axisCoenergy b`. -/
theorem deriv_axisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (h : ℝ) :
    deriv (axisCoenergy b) h = b h := (hasDerivAt_axisCoenergy hb h).deriv

/-- `axisCoenergy b` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_axisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    ContDiff ℝ ∞ (axisCoenergy b) := by
  rw [show (∞ : ℕ∞ω) = ∞ + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun h ↦ (hasDerivAt_axisCoenergy hb h).differentiableAt, fun h ↦ by simp at h, ?_⟩
  simpa [show deriv (axisCoenergy b) = b from funext (deriv_axisCoenergy hb)] using hb.smooth

/-- Evenness of `axisCoenergy b`. -/
theorem axisCoenergy_neg {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (h : ℝ) :
    axisCoenergy b (-h) = axisCoenergy b h := by
  have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := h) (f := b)
  simp only [neg_zero] at hcomp
  rw [show (fun x : ℝ ↦ b (-x)) = fun x ↦ -b x from funext hb.apply_neg,
    intervalIntegral.integral_neg, intervalIntegral.integral_symm 0 (-h)] at hcomp
  rw [axisCoenergy_def, axisCoenergy_def]; linarith

/-- `axisCoenergy b` depends only on `|h|`. -/
theorem axisCoenergy_abs {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (h : ℝ) :
    axisCoenergy b |h| = axisCoenergy b h := by
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  · rw [abs_of_nonpos hh, axisCoenergy_neg hb]

private lemma integral_id_zero_right (a : ℝ) : ∫ s in (0 : ℝ)..a, s = a ^ 2 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2 / 2)
    (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s).div_const 2)
    (continuous_id.intervalIntegrable 0 a)
  simpa using h

/-- Quadratic lower bound `β₁ / 2 * h² ≤ axisCoenergy b h` under `β₁ ≤ deriv b`. -/
theorem mul_sq_le_axisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {β₁ : ℝ}
    (hβ : ∀ s : ℝ, β₁ ≤ deriv b s) (h : ℝ) : β₁ / 2 * h ^ 2 ≤ axisCoenergy b h := by
  rw [← axisCoenergy_abs hb h, ← sq_abs h, ← show ∫ s in (0 : ℝ)..|h|, β₁ * s = β₁ / 2 * |h| ^ 2
    by rw [intervalIntegral.integral_const_mul, integral_id_zero_right]; ring, axisCoenergy_def]
  exact intervalIntegral.integral_mono_on (abs_nonneg h)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 |h|)
    (hb.continuous.intervalIntegrable 0 |h|) fun s hs ↦ hb.mul_le_apply hβ hs.1

/-- Quadratic upper bound `axisCoenergy b h ≤ β₂ / 2 * h²` under `deriv b ≤ β₂`. -/
theorem axisCoenergy_le_mul_sq {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {β₂ : ℝ}
    (hβ : ∀ s : ℝ, deriv b s ≤ β₂) (h : ℝ) : axisCoenergy b h ≤ β₂ / 2 * h ^ 2 := by
  rw [← axisCoenergy_abs hb h, ← sq_abs h, ← show ∫ s in (0 : ℝ)..|h|, β₂ * s = β₂ / 2 * |h| ^ 2
    by rw [intervalIntegral.integral_const_mul, integral_id_zero_right]; ring, axisCoenergy_def]
  exact intervalIntegral.integral_mono_on (abs_nonneg h)
    (hb.continuous.intervalIntegrable 0 |h|)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 |h|)
    fun s hs ↦ hb.apply_le_mul hβ hs.1

/-- Nonnegativity of `axisCoenergy b h`. -/
theorem axisCoenergy_nonneg {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (h : ℝ) :
    0 ≤ axisCoenergy b h := by
  obtain ⟨β₁, _, hβ₁, hβ⟩ := hb.deriv_bounds
  exact (mul_nonneg (div_nonneg hβ₁.le zero_le_two) (sq_nonneg h)).trans
    (mul_sq_le_axisCoenergy hb (fun s ↦ (hβ s).1) h)

theorem axisCoenergy_eq_zero_iff {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {h : ℝ} :
    axisCoenergy b h = 0 ↔ h = 0 := by
  refine ⟨fun hz ↦ ?_, by rintro rfl; exact axisCoenergy_zero b⟩
  obtain ⟨β₁, _, hβ₁, hβ⟩ := hb.deriv_bounds
  have hle := mul_sq_le_axisCoenergy hb (fun s ↦ (hβ s).1) h
  rw [hz] at hle; exact sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg h))

theorem axisCoenergy_pos_iff {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {h : ℝ} :
    0 < axisCoenergy b h ↔ h ≠ 0 :=
  ⟨fun hpos ↦ (axisCoenergy_eq_zero_iff hb).not.1 hpos.ne',
    fun hne ↦ lt_of_le_of_ne (axisCoenergy_nonneg hb h)
      (Ne.symm ((axisCoenergy_eq_zero_iff hb).not.2 hne))⟩

/-- `axisCoenergy b` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_axisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    StrictMonoOn (axisCoenergy b) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (contDiff_axisCoenergy hb).continuous.continuousOn fun h hh ↦ ?_
  rw [interior_Ici] at hh; rw [deriv_axisCoenergy hb h]; exact hb.apply_pos_iff.2 hh

/-- `axisCoenergy b` is `β₁`-strongly convex on `ℝ` whenever `β₁ ≤ deriv b`. -/
theorem strongConvexOn_axisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {β₁ : ℝ}
    (hβ : ∀ s : ℝ, β₁ ≤ deriv b s) : StrongConvexOn Set.univ β₁ (axisCoenergy b) := by
  rw [strongConvexOn_iff_convex]
  set g : ℝ → ℝ := fun h ↦ axisCoenergy b h - β₁ / 2 * ‖h‖ ^ 2
  have hg_deriv (h : ℝ) : HasDerivAt g (b h - β₁ * h) h := by
    have hq : HasDerivAt (fun t : ℝ ↦ β₁ / 2 * t ^ 2) (β₁ * h) h := by
      convert (hasDerivAt_pow 2 h).const_mul (β₁ / 2) using 1; ring
    simpa only [g, Real.norm_eq_abs, sq_abs] using (hasDerivAt_axisCoenergy hb h).fun_sub hq
  have hderiv_mono : Monotone (deriv g) := by
    have hdeq : deriv g = fun h ↦ b h - β₁ * h := funext fun h ↦ (hg_deriv h).deriv
    rw [hdeq]
    refine monotone_of_deriv_nonneg (hb.differentiable.sub (differentiable_id.const_mul β₁))
      fun h ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ β₁ * t) β₁ h := by
      simpa using (hasDerivAt_id h).const_mul β₁
    rw [((hb.differentiable h).hasDerivAt.fun_sub hlin).deriv]; simpa using hβ h
  exact hderiv_mono.convexOn_univ_of_deriv fun h ↦ (hg_deriv h).differentiableAt

/-- `axisCoenergy b` is strictly convex on `ℝ`. -/
theorem strictConvexOn_axisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    StrictConvexOn ℝ Set.univ (axisCoenergy b) := by
  obtain ⟨β₁, _, hβ₁, hβ⟩ := hb.deriv_bounds
  exact (strongConvexOn_axisCoenergy hb fun s ↦ (hβ s).1).strictConvexOn hβ₁

/-- `axisCoenergy b` is convex on `ℝ`. -/
theorem convexOn_axisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    ConvexOn ℝ Set.univ (axisCoenergy b) := (strictConvexOn_axisCoenergy hb).convexOn

/-- `axisCoenergy b h → +∞` as `h → +∞`. -/
theorem tendsto_axisCoenergy_atTop {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    Tendsto (axisCoenergy b) atTop atTop := by
  obtain ⟨β₁, _, hβ₁, hβ⟩ := hb.deriv_bounds
  exact tendsto_atTop_mono (mul_sq_le_axisCoenergy hb fun s ↦ (hβ s).1)
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (div_pos hβ₁ zero_lt_two))

/-- Rescaling identity for `axisCoenergy`. -/
theorem axisCoenergy_rescale (b : ℝ → ℝ) (lam h : ℝ) :
    axisCoenergy (fun s ↦ lam⁻¹ * b (lam⁻¹ * s)) h = axisCoenergy b (lam⁻¹ * h) := by
  rw [axisCoenergy_def, axisCoenergy_def, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left, mul_zero]

/-- Explicit quadratic formula for `axisCoenergy (linearBHCurve c)`. -/
theorem axisCoenergy_linearBHCurve {c : ℝ} (h : ℝ) :
    axisCoenergy (linearBHCurve c) h = h ^ 2 / (2 * c ^ 2) := by
  rw [axisCoenergy_def, show (fun s : ℝ ↦ linearBHCurve c s) = fun s ↦ (c ^ 2)⁻¹ * s from
      funext fun s ↦ by simp [div_eq_inv_mul],
    intervalIntegral.integral_const_mul, integral_id_zero_right]
  ring

/-- Inverse axis coenergy function `w_* ↦ h_i(w_*)` for `w_* > 0`, extended by `0` on `w_* ≤ 0`. -/
noncomputable def invAxisCoenergy (b : ℝ → ℝ) (w : ℝ) : ℝ :=
  if 0 < w then Function.invFunOn (axisCoenergy b) (Set.Ici 0) w else 0

theorem invAxisCoenergy_def (b : ℝ → ℝ) (w : ℝ) :
    invAxisCoenergy b w = if 0 < w then Function.invFunOn (axisCoenergy b) (Set.Ici 0) w else 0 :=
  rfl

@[simp] theorem invAxisCoenergy_of_nonpos {b : ℝ → ℝ} {w : ℝ} (hw : w ≤ 0) :
    invAxisCoenergy b w = 0 := by simp [invAxisCoenergy_def, not_lt.2 hw]

/-- `invAxisCoenergy b` vanishes at `0`. -/
theorem invAxisCoenergy_zero (b : ℝ → ℝ) : invAxisCoenergy b 0 = 0 :=
  invAxisCoenergy_of_nonpos le_rfl

private lemma axisCoenergy_orderIso_exists {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    ∃ e : ℝ ≃o ℝ, (∀ h : ℝ, 0 ≤ h → e h = axisCoenergy b h) ∧
      (∀ w : ℝ, invAxisCoenergy b w = max 0 (e.symm w)) := by
  let φ : ℝ → ℝ := fun h ↦ if 0 ≤ h then axisCoenergy b h else -axisCoenergy b (-h)
  have hφ_pos (h : ℝ) (hh : 0 ≤ h) : φ h = axisCoenergy b h := by simp [φ, hh]
  have hφ_neg (h : ℝ) (hh : h ≤ 0) : φ h = -axisCoenergy b (-h) := by
    rcases eq_or_lt_of_le hh with rfl | hlt <;> simp [φ, *]
  have hφ_mono : StrictMono φ := fun x y hxy ↦ by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [hφ_pos x hx, hφ_pos y hy]; exact strictMonoOn_axisCoenergy hb hx hy hxy
    · linarith
    · rw [hφ_neg x hx, hφ_pos y hy]
      rcases eq_or_lt_of_le hx with rfl | hxlt
      · rw [neg_zero, axisCoenergy_zero, neg_zero]; exact (axisCoenergy_pos_iff hb).2 hxy.ne'
      · have h1 : 0 < axisCoenergy b (-x) := (axisCoenergy_pos_iff hb).2 (neg_ne_zero.2 hxlt.ne)
        linarith [axisCoenergy_nonneg hb y]
    · rw [hφ_neg x hx, hφ_neg y hy]
      exact neg_lt_neg (strictMonoOn_axisCoenergy hb (neg_nonneg.2 hy) (neg_nonneg.2 hx)
        (neg_lt_neg hxy))
  have hφ_cont : Continuous φ := by
    have hglue : ContinuousOn φ (Set.Ici 0 ∪ Set.Iic 0) := ContinuousOn.union_of_isClosed
      ((contDiff_axisCoenergy hb).continuous.continuousOn.congr fun h hh ↦ hφ_pos h hh)
      (((contDiff_axisCoenergy hb).continuous.comp continuous_neg).neg.continuousOn.congr
        fun h hh ↦ hφ_neg h hh) isClosed_Ici isClosed_Iic
    rwa [Set.Ici_union_Iic, continuousOn_univ] at hglue
  let e : ℝ ≃o ℝ := hφ_mono.orderIsoOfSurjective φ (hφ_cont.surjective
    ((tendsto_axisCoenergy_atTop hb).congr' (eventually_atTop.2 ⟨0, fun h hh ↦ (hφ_pos h hh).symm⟩))
    ((tendsto_neg_atBot_iff.2 ((tendsto_axisCoenergy_atTop hb).comp
      tendsto_neg_atBot_atTop)).congr' (eventually_atBot.2 ⟨0, fun h hh ↦ (hφ_neg h hh).symm⟩)))
  have he_symm0 : e.symm 0 = 0 := by
    conv_lhs => rw [← (by simp [e, φ] : e 0 = 0)]
    exact e.symm_apply_apply 0
  refine ⟨e, hφ_pos, fun w ↦ ?_⟩
  rcases le_or_gt w 0 with hw | hw
  · rw [invAxisCoenergy_of_nonpos hw, max_eq_left (he_symm0 ▸ e.symm.monotone hw)]
  · have hpos : 0 < e.symm w := he_symm0 ▸ e.symm.strictMono hw
    have heq2 : axisCoenergy b (e.symm w) = w := by
      rw [← hφ_pos _ hpos.le]; exact e.apply_symm_apply w
    have hmem : w ∈ axisCoenergy b '' Set.Ici 0 := ⟨e.symm w, hpos.le, heq2⟩
    simp only [invAxisCoenergy_def, hw, ite_true, max_eq_right hpos.le]
    exact (strictMonoOn_axisCoenergy hb).injOn (Function.invFunOn_mem hmem) hpos.le
      ((Function.invFunOn_eq hmem).trans heq2.symm)

/-- Nonnegativity of `invAxisCoenergy b w`. -/
theorem invAxisCoenergy_nonneg {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (w : ℝ) :
    0 ≤ invAxisCoenergy b w := by
  obtain ⟨_, _, hinv⟩ := axisCoenergy_orderIso_exists hb; rw [hinv w]; exact le_max_left _ _

/-- Left inverse identity `invAxisCoenergy b (axisCoenergy b h) = h` for `0 ≤ h`. -/
theorem invAxisCoenergy_axisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {h : ℝ} (hh : 0 ≤ h) : invAxisCoenergy b (axisCoenergy b h) = h := by
  obtain ⟨e, he, hinv⟩ := axisCoenergy_orderIso_exists hb
  rw [hinv, ← he h hh, e.symm_apply_apply, max_eq_right hh]

/-- Absolute-value left inverse identity `invAxisCoenergy b (axisCoenergy b h) = |h|`. -/
theorem invAxisCoenergy_axisCoenergy_abs {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (h : ℝ) :
    invAxisCoenergy b (axisCoenergy b h) = |h| := by
  rw [← axisCoenergy_abs hb h, invAxisCoenergy_axisCoenergy hb (abs_nonneg h)]

/-- Right inverse identity `axisCoenergy b (invAxisCoenergy b w) = w` for `0 ≤ w`. -/
theorem axisCoenergy_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {w : ℝ} (hw : 0 ≤ w) : axisCoenergy b (invAxisCoenergy b w) = w := by
  obtain ⟨e, he, hinv⟩ := axisCoenergy_orderIso_exists hb
  have he0 : e.symm 0 = 0 := e.symm_apply_eq.2 (by simpa using (he 0 le_rfl).symm)
  have hnonneg : 0 ≤ e.symm w := he0 ▸ e.symm.monotone hw
  rw [hinv w, max_eq_right hnonneg, ← he _ hnonneg, e.apply_symm_apply]

theorem invAxisCoenergy_pos_iff {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {w : ℝ} :
    0 < invAxisCoenergy b w ↔ 0 < w := by
  refine ⟨fun hpos ↦ by_contra fun hle ↦ ?_, fun hw ↦ by_contra fun hle ↦ ?_⟩
  · rw [not_lt] at hle; rw [invAxisCoenergy_of_nonpos hle] at hpos; exact lt_irrefl 0 hpos
  · have h0 : invAxisCoenergy b w = 0 := le_antisymm (not_lt.1 hle) (invAxisCoenergy_nonneg hb w)
    have h1 := axisCoenergy_invAxisCoenergy hb hw.le; rw [h0, axisCoenergy_zero] at h1; linarith

/-- `invAxisCoenergy b` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    StrictMonoOn (invAxisCoenergy b) (Set.Ici 0) := fun w₁ hw₁ w₂ hw₂ hlt ↦ by_contra fun hle ↦ by
  rw [not_lt] at hle
  have hmono := (strictMonoOn_axisCoenergy hb).monotoneOn
    (invAxisCoenergy_nonneg hb w₂) (invAxisCoenergy_nonneg hb w₁) hle
  rw [axisCoenergy_invAxisCoenergy hb hw₁, axisCoenergy_invAxisCoenergy hb hw₂] at hmono; linarith

/-- `invAxisCoenergy b` is globally continuous on `ℝ`. -/
theorem continuous_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    Continuous (invAxisCoenergy b) := by
  obtain ⟨e, _, hinv⟩ := axisCoenergy_orderIso_exists hb
  rw [show invAxisCoenergy b = fun w ↦ max 0 (e.symm w) from funext hinv]
  exact continuous_const.max e.symm.continuous

/-- `invAxisCoenergy b` is continuous on `[0, ∞)`. -/
theorem continuousOn_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    ContinuousOn (invAxisCoenergy b) (Set.Ici 0) := (continuous_invAxisCoenergy hb).continuousOn

/-- `invAxisCoenergy b w → +∞` as `w → +∞`. -/
theorem tendsto_invAxisCoenergy_atTop {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    Tendsto (invAxisCoenergy b) atTop atTop := by
  obtain ⟨e, _, hinv⟩ := axisCoenergy_orderIso_exists hb
  rw [show invAxisCoenergy b = fun w ↦ max 0 (e.symm w) from funext hinv]
  exact tendsto_atTop_mono (fun w ↦ le_max_right 0 (e.symm w)) e.symm.tendsto_atTop

/-- Square-root lower bound `√(2 w / β₂) ≤ invAxisCoenergy b w` for `0 ≤ w` under `deriv b ≤ β₂`. -/
theorem sqrt_le_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {β₂ : ℝ}
    (hβ : ∀ s : ℝ, deriv b s ≤ β₂) {w : ℝ} (hw : 0 ≤ w) :
    Real.sqrt (2 * w / β₂) ≤ invAxisCoenergy b w := by
  have hupper := axisCoenergy_le_mul_sq hb hβ (invAxisCoenergy b w)
  rw [axisCoenergy_invAxisCoenergy hb hw] at hupper
  have hmul : 2 * w ≤ invAxisCoenergy b w ^ 2 * β₂ := by nlinarith
  simpa [Real.sqrt_sq (invAxisCoenergy_nonneg hb w)] using
    Real.sqrt_le_sqrt ((div_le_iff₀ ((hb.deriv_pos 0).trans_le (hβ 0))).2 hmul)

/-- Square-root upper bound `invAxisCoenergy b w ≤ √(2 w / β₁)` for `0 ≤ w` under
`0 < β₁ ≤ deriv b`. -/
theorem invAxisCoenergy_le_sqrt {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {β₁ : ℝ}
    (hβ₁ : 0 < β₁) (hβ : ∀ s : ℝ, β₁ ≤ deriv b s) {w : ℝ} (hw : 0 ≤ w) :
    invAxisCoenergy b w ≤ Real.sqrt (2 * w / β₁) := by
  have hlower := mul_sq_le_axisCoenergy hb hβ (invAxisCoenergy b w)
  rw [axisCoenergy_invAxisCoenergy hb hw] at hlower
  have hmul : invAxisCoenergy b w ^ 2 * β₁ ≤ 2 * w := by nlinarith
  simpa [Real.sqrt_sq (invAxisCoenergy_nonneg hb w)] using
    Real.sqrt_le_sqrt ((le_div_iff₀ hβ₁).2 hmul)

/-- Derivative of `invAxisCoenergy b` at `w > 0`. -/
theorem hasDerivAt_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {w : ℝ} (hw : 0 < w) : HasDerivAt (invAxisCoenergy b) (b (invAxisCoenergy b w))⁻¹ w := by
  refine HasDerivAt.of_local_left_inverse (continuous_invAxisCoenergy hb).continuousAt
    (hasDerivAt_axisCoenergy hb _) (hb.apply_pos_iff.2 ((invAxisCoenergy_pos_iff hb).2 hw)).ne' ?_
  filter_upwards [Ioi_mem_nhds hw] with y (hy : 0 < y); exact axisCoenergy_invAxisCoenergy hb hy.le

/-- Derivative value of `invAxisCoenergy b` at `w > 0`. -/
theorem deriv_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {w : ℝ} (hw : 0 < w) : deriv (invAxisCoenergy b) w = (b (invAxisCoenergy b w))⁻¹ :=
  (hasDerivAt_invAxisCoenergy hb hw).deriv

/-- `invAxisCoenergy b` is smooth (`C^∞`) at every `w > 0`. -/
theorem contDiffAt_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {w : ℝ} (hw : 0 < w) : ContDiffAt ℝ ∞ (invAxisCoenergy b) w := by
  set h := invAxisCoenergy b w
  have hh_pos : 0 < h := (invAxisCoenergy_pos_iff hb).2 hw
  have hbh_ne : b h ≠ 0 := (hb.apply_pos_iff.2 hh_pos).ne'
  have hco : ContDiffAt ℝ ∞ (axisCoenergy b) h := (contDiff_axisCoenergy hb).contDiffAt
  have hsf : HasFDerivAt (axisCoenergy b)
      (ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hbh_ne) : ℝ →L[ℝ] ℝ) h :=
    (hasDerivAt_axisCoenergy hb h).hasFDerivAt_equiv hbh_ne
  have hloc : ContDiffAt ℝ ∞ (hco.localInverse hsf (by simp)) w := by
    rw [← axisCoenergy_invAxisCoenergy hb hw.le]; exact hco.to_localInverse hsf (by simp)
  have hloc_w : hco.localInverse hsf (by simp) w = h := by
    rw [← axisCoenergy_invAxisCoenergy hb hw.le]; exact hco.localInverse_apply_image hsf (by simp)
  have hnhds : ∀ᶠ y in 𝓝 h, 0 < y := Ioi_mem_nhds hh_pos
  have hloc_pos : ∀ᶠ y in 𝓝 w, 0 < hco.localInverse hsf (by simp) y := by
    rw [← hloc_w] at hnhds; exact hloc.continuousAt.eventually hnhds
  have hright : ∀ᶠ y in 𝓝 w, axisCoenergy b (hco.localInverse hsf (by simp) y) = y := by
    rw [← axisCoenergy_invAxisCoenergy hb hw.le]
    exact (hco.hasStrictFDerivAt hsf (by simp)).eventually_right_inverse
  refine hloc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hw, hloc_pos, hright] with y (hy : 0 < y) hy_pos hy_eq
  exact (strictMonoOn_axisCoenergy hb).injOn (invAxisCoenergy_nonneg hb y) hy_pos.le
    (by rw [axisCoenergy_invAxisCoenergy hb hy.le, hy_eq])

/-- Rescaling identity for `invAxisCoenergy`. -/
theorem invAxisCoenergy_rescale {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {lam : ℝ}
    (hlam : 0 < lam) (w : ℝ) :
    invAxisCoenergy (fun s ↦ lam⁻¹ * b (lam⁻¹ * s)) w = lam * invAxisCoenergy b w := by
  rcases le_or_gt w 0 with hw | hw
  · simp [invAxisCoenergy_of_nonpos hw]
  · have hb' := hb.rescale hlam
    have hco : axisCoenergy (fun s ↦ lam⁻¹ * b (lam⁻¹ * s)) (lam * invAxisCoenergy b w) = w := by
      rw [axisCoenergy_rescale, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul,
        axisCoenergy_invAxisCoenergy hb hw.le]
    exact (strictMonoOn_axisCoenergy hb').injOn (invAxisCoenergy_nonneg hb' w)
      (mul_nonneg hlam.le (invAxisCoenergy_nonneg hb w))
      ((axisCoenergy_invAxisCoenergy hb' hw.le).trans hco.symm)

/-- Explicit square-root formula for `invAxisCoenergy (linearBHCurve c)`. -/
theorem invAxisCoenergy_linearBHCurve {c : ℝ} (hc : 0 < c) {w : ℝ} (hw : 0 ≤ w) :
    invAxisCoenergy (linearBHCurve c) w = c * Real.sqrt (2 * w) := by
  have hb := isPrincipalBHCurve_linearBHCurve hc.ne'
  have hco : axisCoenergy (linearBHCurve c) (c * Real.sqrt (2 * w)) = w := by
    rw [axisCoenergy_linearBHCurve, mul_pow, Real.sq_sqrt (by linarith)]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp
  nth_rw 1 [← hco]; exact invAxisCoenergy_axisCoenergy hb (mul_nonneg hc.le (Real.sqrt_nonneg _))

/-- `invAxisCoenergy b` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    StrictConcaveOn ℝ (Set.Ici 0) (invAxisCoenergy b) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) (continuousOn_invAxisCoenergy hb) ?_
  rw [interior_Ici]
  intro w₁ hw₁ w₂ hw₂ hlt
  rw [deriv_invAxisCoenergy hb hw₁, deriv_invAxisCoenergy hb hw₂]
  exact inv_strictAnti₀ (hb.apply_pos_iff.2 ((invAxisCoenergy_pos_iff hb).2 hw₁))
    (hb.strictMono (strictMonoOn_invAxisCoenergy hb hw₁.le hw₂.le hlt))

/-- `invAxisCoenergy b` is not convex on `(0, ∞)`. -/
theorem not_convexOn_Ioi_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    ¬ ConvexOn ℝ (Set.Ioi 0) (invAxisCoenergy b) := fun hconv ↦ by
  have hsc : StrictConcaveOn ℝ (Set.Ioi 0) (invAxisCoenergy b) :=
    (strictConcaveOn_invAxisCoenergy hb).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hlt := hsc.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (1 : ℝ) ≠ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle := hconv.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact lt_irrefl _ (hlt.trans_le hle)

/-- `invAxisCoenergy b` is not convex on `[0, ∞)`. -/
theorem not_convexOn_invAxisCoenergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    ¬ ConvexOn ℝ (Set.Ici 0) (invAxisCoenergy b) := fun hconv ↦
  not_convexOn_Ioi_invAxisCoenergy hb (hconv.subset Set.Ioi_subset_Ici_self (convex_Ioi 0))

end AxisCoenergy

end MagneticAnisotropy

end Papers.arxiv_2311_02380
