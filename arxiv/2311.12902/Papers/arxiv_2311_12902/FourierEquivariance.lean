module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanle Zhao, Yue Sun, Tielin Zhang, Bo Xu,
   "Enhancing Solutions for Complex PDEs: Introducing Complementary Convolution and Equivariant
   Attention in Fourier Neural Operators", arXiv:2311.12902 (v2),
   https://arxiv.org/abs/2311.12902v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12902.Defs
public import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Orthogonal Group Equivariance of Fourier Transforms and FNO Layers (`arXiv:2311.12902v2`)

Formalizes the orthogonal group $O(d)$ equivariance properties of Fourier transforms, Fourier
Neural Operator (FNO) layers, and affine coordinate transformations from Zhao, Sun, Zhang, and Xu
(`arXiv:2311.12902v2`), using standard Lean axioms:

1. **Orthogonal group action identities** (`orthEquiv_one`, `orthEquiv_mul_apply`,
   `orthEquiv_inv_apply`, `norm_orthEquiv`, `orthAct_one`, `orthAct_mul`, `orthAct_inv_orthAct`,
   `orthAct_orthAct_inv`, corresponding to `main.tex:329`).
2. **Theorem 2 — $O(d)$-equivariance of Fourier transforms, FNO layers, and AE-FNO layers**
   (`fourier_orthAct`, `fourierInv_orthAct`, `bochnerFourier_orthAct`,
   `bochnerFourierInv_orthAct`, `truncatedFourierMultiplier_orth_equivariant`,
   `fourierLayer_orth_equivariant`, `fourierLayer_radial_orth_equivariant`,
   `attentiveFourierLayer_orth_equivariant`, `attentiveFourierLayer_radial_orth_equivariant`,
   corresponding to `main.tex:264, 329-335`, Equations (3) and (8)).
3. **Affine and orthogonal change-of-variables formulas** (`fourier_affineAct`,
   `fourier_orth_affineAct`, corresponding to `appendix.tex:138-160`, Equation (21)).
4. **Counterexamples to the sign typo in `appendix.tex:140, 145`**
   (`not_appendix_negative_sign_orth_affine_fourier`, `not_appendix_negative_sign_affine_fourier`,
   demonstrating for real-valued integrable functions that `(affineAct A b f) x = f (A x + b)`
   produces `+2πi ⟨A⁻ᵀ ξ, b⟩` rather than `-2πi ⟨A⁻ᵀ ξ, b⟩`).

## Main declarations

* `orthEquiv_one`, `orthEquiv_mul_apply`, `orthEquiv_inv_apply`, `norm_orthEquiv`
* `orthAct_one`, `orthAct_mul`, `orthAct_inv_orthAct`, `orthAct_orthAct_inv`
* `fourier_orthAct`, `fourierInv_orthAct`, `bochnerFourier_orthAct`, `bochnerFourierInv_orthAct`
* `fourierLayer_orth_equivariant`, `fourierLayer_radial_orth_equivariant`
* `attentiveFourierLayer_orth_equivariant`, `attentiveFourierLayer_radial_orth_equivariant`
* `fourier_affineAct`, `fourier_orth_affineAct`
* `not_appendix_negative_sign_orth_affine_fourier`, `not_appendix_negative_sign_affine_fourier`

## Source correspondence

* `main.tex:329` (Theorem 2 group action): `orthEquiv_one`, `orthEquiv_mul_apply`,
  `orthEquiv_inv_apply`, `norm_orthEquiv`, `orthAct_one`, `orthAct_mul`, `orthAct_inv_orthAct`,
  `orthAct_orthAct_inv`.
* `main.tex:264, 329-335` (Theorem 2, Equations (3) and (8)): `fourier_orthAct`,
  `fourierInv_orthAct`, `bochnerFourier_orthAct`, `bochnerFourierInv_orthAct`,
  `truncatedFourierMultiplier_orth_equivariant`, `fourierLayer_orth_equivariant`,
  `fourierLayer_radial_orth_equivariant`, `attentiveFourierLayer_orth_equivariant`,
  `attentiveFourierLayer_radial_orth_equivariant`.
* `appendix.tex:138-160` (Symmetry of Fourier transform to $O(d)$, Equation (21)):
  `fourier_affineAct`, `fourier_orth_affineAct`,
  `not_appendix_negative_sign_orth_affine_fourier`, `not_appendix_negative_sign_affine_fourier`.

## Formalization Notes

* `appendix.tex:140, 145`: The two displayed formulas print `e^{-2πi ⟨A⁻ᵀ ξ, b⟩}` and
  `e^{-2πi ⟨O ξ, b⟩}` for real-valued `f_{(A,b)}(x) = f(Ax + b)`, contradicting the derivation in
  `appendix.tex:154-158` (`+2πi`). Disproved in `not_appendix_negative_sign_orth_affine_fourier`
  and `not_appendix_negative_sign_affine_fourier` and recorded in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped FourierTransform InnerProductSpace Matrix

namespace Papers.arxiv_2311_12902

/-! ### Orthogonal Group Action Identities -/

section OrthogonalGroupAction

variable {d : ℕ} {α : Type*}

/-- The identity matrix in `O(d)` acts as the identity linear isometry on
`EuclideanSpace ℝ (Fin d)` (`main.tex:329`). -/
@[simp]
theorem orthEquiv_one :
    orthEquiv (1 : Matrix.orthogonalGroup (Fin d) ℝ) =
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) := by
  rw [orthEquiv_def, map_one]
  rfl

/-- Multiplicativity of `orthEquiv` on `EuclideanSpace ℝ (Fin d)` (`main.tex:329`). -/
theorem orthEquiv_mul_apply (O₁ O₂ : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthEquiv (O₁ * O₂) x = orthEquiv O₁ (orthEquiv O₂ x) := by
  rw [orthEquiv_apply, orthEquiv_apply, orthEquiv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]

/-- Inverse of `orthEquiv O` on `EuclideanSpace ℝ (Fin d)` (`main.tex:329`). -/
theorem orthEquiv_inv_apply (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthEquiv O⁻¹ x = (orthEquiv O).symm x := by
  rw [orthEquiv_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply, orthEquiv_def]

/-- Elements of `O(d)` preserve the Euclidean norm on `EuclideanSpace ℝ (Fin d)`
(`main.tex:329`). -/
theorem norm_orthEquiv (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖orthEquiv O x‖ = ‖x‖ := by
  rw [orthEquiv_apply, LinearIsometryEquiv.norm_map]

/-- The identity element of `O(d)` acts trivially by `orthAct` (`main.tex:329`). -/
@[simp]
theorem orthAct_one (f : EuclideanSpace ℝ (Fin d) → α) :
    orthAct (1 : Matrix.orthogonalGroup (Fin d) ℝ) f = f := by
  ext x
  rw [orthAct_apply, inv_one, orthEquiv_one]
  rfl

/-- Left action compatibility `orthAct (O₁ * O₂) f = orthAct O₁ (orthAct O₂ f)` (`main.tex:329`). -/
theorem orthAct_mul (O₁ O₂ : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → α) :
    orthAct (O₁ * O₂) f = orthAct O₁ (orthAct O₂ f) := by
  ext x
  rw [orthAct_apply, orthAct_apply, orthAct_apply, mul_inv_rev, orthEquiv_mul_apply]

/-- Left-inverse cancellation `orthAct O⁻¹ (orthAct O f) = f` (`main.tex:329`). -/
@[simp]
theorem orthAct_inv_orthAct (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → α) :
    orthAct O⁻¹ (orthAct O f) = f := by
  rw [← orthAct_mul, inv_mul_cancel, orthAct_one]

/-- Right-inverse cancellation `orthAct O (orthAct O⁻¹ f) = f` (`main.tex:329`). -/
@[simp]
theorem orthAct_orthAct_inv (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → α) :
    orthAct O (orthAct O⁻¹ f) = f := by
  rw [← orthAct_mul, mul_inv_cancel, orthAct_one]

end OrthogonalGroupAction

/-! ### Theorem 2: $O(d)$-Equivariance of Fourier Transforms and FNO Layers -/

section TheoremTwoEquivariance

variable {d : ℕ}

/-- **Theorem 2 (`main.tex:329`)**: The Fourier transform on `EuclideanSpace ℝ (Fin d)` commutes
with the left orthogonal group action `orthAct O` for every `O ∈ O(d)`. -/
theorem fourier_orthAct (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    𝓕 (orthAct O f) = orthAct O (𝓕 f) := by
  ext ξ
  rw [orthAct_def, orthAct_apply]
  exact Real.fourier_comp_linearIsometry (orthEquiv O⁻¹) f ξ

/-- Inverse Fourier transform counterpart of Theorem 2 (`main.tex:329-334`): `𝓕⁻` commutes with
the left orthogonal group action `orthAct O` for every `O ∈ O(d)`. -/
theorem fourierInv_orthAct (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    𝓕⁻ (orthAct O f) = orthAct O (𝓕⁻ f) := by
  ext ξ
  rw [orthAct_def, orthAct_apply]
  exact Real.fourierInv_comp_linearIsometry (orthEquiv O⁻¹) f ξ

/-- Bochner-normalized Fourier transform counterpart of Theorem 2 (`main.tex:329`,
`appendix.tex:153`): `MeasureTheory.bochnerFourier` commutes with `orthAct O` for every
`O ∈ O(d)`. -/
theorem bochnerFourier_orthAct (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    MeasureTheory.bochnerFourier (orthAct O f) = orthAct O (MeasureTheory.bochnerFourier f) := by
  ext ξ
  rw [orthAct_apply, MeasureTheory.bochnerFourier_eq_smul_fourier,
    MeasureTheory.bochnerFourier_eq_smul_fourier, fourier_orthAct, orthAct_apply, map_smul]

/-- Bochner-normalized inverse Fourier transform counterpart of Theorem 2 (`main.tex:329`):
`MeasureTheory.bochnerFourierInv` commutes with `orthAct O` for every `O ∈ O(d)`. -/
theorem bochnerFourierInv_orthAct (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    MeasureTheory.bochnerFourierInv (orthAct O f) =
      orthAct O (MeasureTheory.bochnerFourierInv f) := by
  ext ξ
  rw [orthAct_apply, MeasureTheory.bochnerFourierInv_eq_smul_fourierInv,
    MeasureTheory.bochnerFourierInv_eq_smul_fourierInv, fourierInv_orthAct, orthAct_apply,
    map_smul]

/-- Low-frequency truncated Fourier multiplier (`main.tex:272-284`, `334`) commutes with `orthAct O`
whenever the spectral filter `R` is `O`-invariant. -/
theorem truncatedFourierMultiplier_orth_equivariant (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (T_ω : ℝ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (hR : ∀ ξ : EuclideanSpace ℝ (Fin d), R (orthEquiv O⁻¹ ξ) = R ξ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    truncatedFourierMultiplier T_ω R (orthAct O a) =
      orthAct O (truncatedFourierMultiplier T_ω R a) := by
  have hmul :
      (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 (orthAct O a) ω) =
        orthAct O (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω) := by
    ext ω
    rw [orthAct_apply, lowFreqMask_apply, lowFreqMask_apply, norm_orthEquiv, hR ω,
      fourier_orthAct, orthAct_apply]
  ext x
  rw [truncatedFourierMultiplier_apply, orthAct_apply, truncatedFourierMultiplier_apply, hmul,
    fourierInv_orthAct, orthAct_apply]

/-- **$O(d)$-Equivariance of Fourier Neural Operator Layers (`main.tex:264, 329-335`, Eq. (3))**:
if the spectral multiplier `R` is invariant under `O ∈ O(d)` (`∀ ξ, R (orthEquiv O⁻¹ ξ) = R ξ`),
then the FNO layer `fourierLayer σ W R` commutes with `orthAct O`. -/
theorem fourierLayer_orth_equivariant (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (σ W : ℂ → ℂ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (hR : ∀ ξ : EuclideanSpace ℝ (Fin d), R (orthEquiv O⁻¹ ξ) = R ξ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    fourierLayer σ W R (orthAct O a) = orthAct O (fourierLayer σ W R a) := by
  have hmul :
      (fun ω ↦ R ω * 𝓕 (orthAct O a) ω) = orthAct O (fun ω ↦ R ω * 𝓕 a ω) := by
    ext ω
    rw [orthAct_apply, hR ω, fourier_orthAct, orthAct_apply]
  ext x
  rw [fourierLayer_apply, orthAct_apply, orthAct_apply, fourierLayer_apply, hmul,
    fourierInv_orthAct, orthAct_apply]

/-- Radial spectral filters `R ω = ρ ‖ω‖` (`main.tex:334`) automatically satisfy `O(d)`-invariance,
making `fourierLayer σ W (fun ω ↦ ρ ‖ω‖)` globally `O(d)`-equivariant. -/
theorem fourierLayer_radial_orth_equivariant (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (σ W : ℂ → ℂ) (ρ : ℝ → ℂ) (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    fourierLayer σ W (fun ω ↦ ρ ‖ω‖) (orthAct O a) =
      orthAct O (fourierLayer σ W (fun ω ↦ ρ ‖ω‖) a) :=
  fourierLayer_orth_equivariant O σ W (fun ω ↦ ρ ‖ω‖) (fun ξ ↦ by rw [norm_orthEquiv]) a

/-- **$O(d)$-Equivariance of the Attentive Equivariant FNO Layer (`main.tex:332-335`, Eq. (8))**:
if the spectral multiplier `R` is `O`-invariant, the spatial attention map `αX` is `O`-equivariant,
and the channel attention scalar `αC` is `O`-invariant, then `attentiveFourierLayer mlp σ W R αX αC`
commutes with `orthAct O`. -/
theorem attentiveFourierLayer_orth_equivariant (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (mlp σ W : ℂ → ℂ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (αX : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (αC : (EuclideanSpace ℝ (Fin d) → ℂ) → ℂ)
    (hR : ∀ ξ : EuclideanSpace ℝ (Fin d), R (orthEquiv O⁻¹ ξ) = R ξ)
    (hαX : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, αX (orthAct O f) = orthAct O (αX f))
    (hαC : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, αC (orthAct O f) = αC f)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    attentiveFourierLayer mlp σ W R αX αC (orthAct O a) =
      orthAct O (attentiveFourierLayer mlp σ W R αX αC a) := by
  have hatt :
      (fun y ↦ αX (orthAct O a) y * αC (orthAct O a) * orthAct O a y) =
        orthAct O (fun y ↦ αX a y * αC a * a y) := by
    ext y
    rw [hαX a, hαC a, orthAct_apply, orthAct_apply, orthAct_apply]
  have hmul :
      (fun ω ↦ R ω * 𝓕 (fun y ↦ αX (orthAct O a) y * αC (orthAct O a) * orthAct O a y) ω) =
        orthAct O (fun ω ↦ R ω * 𝓕 (fun y ↦ αX a y * αC a * a y) ω) := by
    ext ω
    rw [hatt, fourier_orthAct, orthAct_apply, orthAct_apply, hR ω]
  ext x
  rw [attentiveFourierLayer_apply, orthAct_apply, orthAct_apply, attentiveFourierLayer_apply,
    hmul, fourierInv_orthAct, orthAct_apply]

/-- Radial specialization of Eq. (8) (`main.tex:332-335`): for any radial spectral multiplier
`R ω = ρ ‖ω‖`, `O`-equivariant spatial attention `αX`, and `O`-invariant channel attention `αC`,
`attentiveFourierLayer mlp σ W (fun ω ↦ ρ ‖ω‖) αX αC` is `O(d)`-equivariant. -/
theorem attentiveFourierLayer_radial_orth_equivariant (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (mlp σ W : ℂ → ℂ) (ρ : ℝ → ℂ)
    (αX : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (αC : (EuclideanSpace ℝ (Fin d) → ℂ) → ℂ)
    (hαX : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, αX (orthAct O f) = orthAct O (αX f))
    (hαC : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, αC (orthAct O f) = αC f)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    attentiveFourierLayer mlp σ W (fun ω ↦ ρ ‖ω‖) αX αC (orthAct O a) =
      orthAct O (attentiveFourierLayer mlp σ W (fun ω ↦ ρ ‖ω‖) αX αC a) :=
  attentiveFourierLayer_orth_equivariant O mlp σ W (fun ω ↦ ρ ‖ω‖) αX αC
    (fun ξ ↦ by rw [norm_orthEquiv]) hαX hαC a

end TheoremTwoEquivariance

/-! ### Appendix Affine and Orthogonal Change-of-Variables Formulas -/

section AffineChangeOfVariables

variable {d : ℕ}

private lemma fourier_translate_add (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (b η : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun y ↦ f (y + b)) η =
      Complex.exp (2 * Real.pi * Complex.I * (⟪η, b⟫_ℝ : ℂ)) * 𝓕 f η := by
  have hshift :
      ∫ y : EuclideanSpace ℝ (Fin d), 𝐞 (-⟪y, η⟫_ℝ) • f (y + b) =
        ∫ y : EuclideanSpace ℝ (Fin d), 𝐞 (-⟪y - b, η⟫_ℝ) • f y := by
    have h := MeasureTheory.integral_add_right_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun y : EuclideanSpace ℝ (Fin d) ↦ 𝐞 (-⟪y - b, η⟫_ℝ) • f y) b
    simpa [add_sub_cancel_right] using h
  have hchar (y : EuclideanSpace ℝ (Fin d)) :
      𝐞 (-⟪y - b, η⟫_ℝ) • f y =
        Complex.exp (2 * Real.pi * Complex.I * (⟪η, b⟫_ℝ : ℂ)) * (𝐞 (-⟪y, η⟫_ℝ) • f y) := by
    have hinner : -⟪y - b, η⟫_ℝ = ⟪η, b⟫_ℝ + (-⟪y, η⟫_ℝ) := by
      rw [inner_sub_left, real_inner_comm b η]
      ring
    rw [hinner, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul]
    congr 2
    push_cast
    ring
  simp only [Real.fourier_eq]
  rw [hshift]
  simp_rw [hchar]
  rw [MeasureTheory.integral_const_mul]

private lemma adjoint_toEuclideanCLE_symm (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    ContinuousLinearMap.adjoint
      ((A.toEuclideanCLE hA).symm :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹)ᵀ := by
  have hsymm :
      ((A.toEuclideanCLE hA).symm :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ := by
    ext y i
    simp [Matrix.toEuclideanCLM_apply]
  have hconj : A⁻¹ᴴ = (A⁻¹)ᵀ := by
    ext i j
    simp
  rw [hsymm, Matrix.adjoint_toEuclideanCLM, hconj]

/-- **Affine Change-of-Variables Formula for the Fourier Transform (`appendix.tex:138-160`)**:
for any invertible matrix `A : Matrix (Fin d) (Fin d) ℝ` (`hA : A.det ≠ 0`), translation
`b : EuclideanSpace ℝ (Fin d)`, function `f : EuclideanSpace ℝ (Fin d) → ℂ`, and frequency
`ξ : EuclideanSpace ℝ (Fin d)`,
`𝓕 (affineAct A b f) ξ = |A.det|⁻¹ * exp(2πi ⟨A⁻ᵀ ξ, b⟩) * 𝓕 f (A⁻ᵀ ξ)`. -/
theorem fourier_affineAct (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (b : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (affineAct A b f) ξ =
      ((|A.det|⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪(A⁻¹)ᵀ.toEuclideanLin ξ, b⟫_ℝ : ℂ)) *
        𝓕 f ((A⁻¹)ᵀ.toEuclideanLin ξ) := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ f (y + b)
  have hcomp : affineAct A b f = g ∘ A.toEuclideanCLE hA := by
    ext x
    rw [affineAct_apply, Function.comp_apply, Matrix.toEuclideanCLE_apply]
  have hadj :
      ContinuousLinearMap.adjoint
        ((A.toEuclideanCLE hA).symm :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ξ =
        (A⁻¹)ᵀ.toEuclideanLin ξ := by
    rw [adjoint_toEuclideanCLE_symm A hA, Matrix.toEuclideanCLM_apply]
  rw [hcomp, ContinuousLinearEquiv.fourier_comp, Matrix.det_toEuclideanCLE A hA, hadj,
    fourier_translate_add f b ((A⁻¹)ᵀ.toEuclideanLin ξ), Complex.real_smul, ← mul_assoc]

private lemma orthogonal_transpose_mul_self (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    (O : Matrix (Fin d) (Fin d) ℝ)ᵀ * (O : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h := Matrix.UnitaryGroup.star_mul_self O
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma orthogonal_det_ne_zero (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    (O : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by
  have horth := orthogonal_transpose_mul_self O
  have hdet : (O : Matrix (Fin d) (Fin d) ℝ).det * (O : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
    calc
      (O : Matrix (Fin d) (Fin d) ℝ).det * (O : Matrix (Fin d) (Fin d) ℝ).det
          = ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ).det * (O : Matrix (Fin d) (Fin d) ℝ).det := by
              rw [Matrix.det_transpose]
      _ = ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * (O : Matrix (Fin d) (Fin d) ℝ)).det := by
              rw [← Matrix.det_mul]
      _ = 1 := by rw [horth, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

private lemma orthogonal_abs_det (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    |(O : Matrix (Fin d) (Fin d) ℝ).det| = 1 := by
  have horth := orthogonal_transpose_mul_self O
  have hdet_sq : (O : Matrix (Fin d) (Fin d) ℝ).det ^ 2 = 1 := by
    calc
      (O : Matrix (Fin d) (Fin d) ℝ).det ^ 2
          = ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ).det * (O : Matrix (Fin d) (Fin d) ℝ).det := by
              rw [sq, Matrix.det_transpose]
      _ = ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * (O : Matrix (Fin d) (Fin d) ℝ)).det := by
              rw [← Matrix.det_mul]
      _ = 1 := by rw [horth, Matrix.det_one]
  rcases sq_eq_one_iff.mp hdet_sq with h1 | hm1
  · simp [h1]
  · simp [hm1]

private lemma orthogonal_inv_transpose (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    ((O : Matrix (Fin d) (Fin d) ℝ)⁻¹)ᵀ = (O : Matrix (Fin d) (Fin d) ℝ) := by
  have horth := orthogonal_transpose_mul_self O
  rw [Matrix.inv_eq_left_inv horth, Matrix.transpose_transpose]

/-- **Orthogonal-Affine Change-of-Variables Specialization (`appendix.tex:143-146`)**:
for any `O ∈ O(d)`, translation `b : EuclideanSpace ℝ (Fin d)`,
`f : EuclideanSpace ℝ (Fin d) → ℂ`, and `ξ : EuclideanSpace ℝ (Fin d)`,
`𝓕 (affineAct O b f) ξ = exp(2πi ⟨O ξ, b⟩) * 𝓕 f (O ξ)`. -/
theorem fourier_orth_affineAct (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (affineAct (O : Matrix (Fin d) (Fin d) ℝ) b f) ξ =
      Complex.exp
        (2 * Real.pi * Complex.I *
          (⟪(O : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ, b⟫_ℝ : ℂ)) *
        𝓕 f ((O : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ) := by
  rw [fourier_affineAct (O : Matrix (Fin d) (Fin d) ℝ) (orthogonal_det_ne_zero O) b f ξ,
    orthogonal_abs_det O, orthogonal_inv_transpose O]
  simp

end AffineChangeOfVariables

/-! ### Appendix Phase-Sign Discrepancy Counterexamples (`appendix.tex:140, 145`) -/

section AppendixSignDiscrepancy

/-- **Appendix phase-sign discrepancy (`appendix.tex:145`)**:
For `(affineAct O b f) x = f (O x + b)` with `O ∈ O(d)` and real-valued Lebesgue-integrable
`f : ℝ^d → ℝ`, the displayed equation in `appendix.tex:145` prints `exp(-2πi ⟨O ξ, b⟩)` instead of
`exp(+2πi ⟨O ξ, b⟩)`. Instantiating `d = 1`, `O = 1`, `b = EuclideanSpace.single 0 1`,
`ξ = EuclideanSpace.single 0 (1 / 4 : ℝ)`, and the real-valued integrable Gaussian
`f x = Real.exp (-Real.pi * ‖x‖ ^ 2)`, the true Fourier transform has imaginary part
`+exp(-π / 16) > 0`, whereas the minus-sign formula yields `-exp(-π / 16) < 0`. -/
theorem not_appendix_negative_sign_orth_affine_fourier :
    ¬ ∀ (d : ℕ) (O : Matrix.orthogonalGroup (Fin d) ℝ)
      (b : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (ξ : EuclideanSpace ℝ (Fin d)),
      Integrable f →
      𝓕 (affineAct (O : Matrix (Fin d) (Fin d) ℝ) b (fun x ↦ (f x : ℂ))) ξ =
        Complex.exp
          (-2 * Real.pi * Complex.I *
            (⟪(O : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ, b⟫_ℝ : ℂ)) *
          𝓕 (fun x ↦ (f x : ℂ)) ((O : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ) := by
  intro hfalse
  let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ξ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 4 : ℝ)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)
  let fC : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (f x : ℂ)
  have hfC_eq : fC = fun x ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    simp only [fC, f, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hpi : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have hfC_int : Integrable fC := by
    rw [hfC_eq]
    simpa using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hpi 0 (0 : EuclideanSpace ℝ (Fin 1)))
  have hf_int : Integrable f := by
    simpa [fC] using Complex.reCLM.integrable_comp hfC_int
  have hclaim := hfalse 1 (1 : Matrix.orthogonalGroup (Fin 1) ℝ) b f ξ hf_int
  have htrue := fourier_orth_affineAct (1 : Matrix.orthogonalGroup (Fin 1) ℝ) b fC ξ
  have h1_lin : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ = ξ := by
    ext i
    simp [Matrix.toEuclideanLin]
  have hinner : ⟪ξ, b⟫_ℝ = (1 / 4 : ℝ) := by
    simp [ξ, b, PiLp.inner_apply]
  have hnorm_sq : ‖ξ‖ ^ 2 = (1 / 16 : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [ξ]
    norm_num
  have hfourier_f : 𝓕 fC ξ = ((Real.exp (-Real.pi / 16) : ℝ) : ℂ) := by
    rw [hfC_eq]
    have hg := fourier_gaussian_innerProductSpace hpi ξ
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
      simp
    have hcoeff :
        ((Real.pi : ℂ) / (Real.pi : ℂ)) ^
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) / 2 : ℂ) = 1 := by
      rw [hfinrank, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow]
    have hexp_arg : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (Real.pi : ℂ) =
        ((-Real.pi / 16 : ℝ) : ℂ) := by
      have hnorm_c : ((‖ξ‖ : ℂ) ^ 2) = ((1 / 16 : ℝ) : ℂ) := by
        exact_mod_cast hnorm_sq
      rw [hnorm_c]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]
      push_cast
      ring
    exact hg.trans (by rw [hcoeff, hexp_arg, one_mul, Complex.ofReal_exp])
  have hphase_pos :
      Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, b⟫_ℝ : ℂ)) = Complex.I := by
    rw [hinner]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) =
        (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have hphase_neg :
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, b⟫_ℝ : ℂ)) = -Complex.I := by
    rw [hinner]
    have harg : -2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) =
        -((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have him_true : (𝓕 (affineAct 1 b fC) ξ).im = Real.exp (-Real.pi / 16) := by
    have htrue' : 𝓕 (affineAct 1 b fC) ξ =
        Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, b⟫_ℝ : ℂ)) * 𝓕 fC ξ := by
      simpa [h1_lin] using htrue
    rw [htrue', hphase_pos, hfourier_f, Complex.I_mul, Complex.ofReal_re]
  have him_false : (𝓕 (affineAct 1 b fC) ξ).im = -Real.exp (-Real.pi / 16) := by
    have hclaim' : 𝓕 (affineAct 1 b fC) ξ =
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, b⟫_ℝ : ℂ)) * 𝓕 fC ξ := by
      simpa [fC, h1_lin] using hclaim
    rw [hclaim', hphase_neg, hfourier_f, neg_mul, Complex.neg_im, Complex.I_mul, Complex.ofReal_re]
  have hexp_pos : 0 < Real.exp (-Real.pi / 16) := Real.exp_pos _
  linarith

/-- **Appendix phase-sign discrepancy (`appendix.tex:140`)**:
For invertible `A ∈ GL_d(ℝ)` and real-valued Lebesgue-integrable `f : ℝ^d → ℝ`, the displayed
equation in `appendix.tex:140` prints `exp(-2πi ⟨A⁻ᵀ ξ, b⟩)` instead of `exp(+2πi ⟨A⁻ᵀ ξ, b⟩)`,
disproved immediately by restricting to `O(d)`. -/
theorem not_appendix_negative_sign_affine_fourier :
    ¬ ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (_hA : A.det ≠ 0)
      (b : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (ξ : EuclideanSpace ℝ (Fin d)),
      Integrable f →
      𝓕 (affineAct A b (fun x ↦ (f x : ℂ))) ξ =
        ((|A.det|⁻¹ : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪(A⁻¹)ᵀ.toEuclideanLin ξ, b⟫_ℝ : ℂ)) *
          𝓕 (fun x ↦ (f x : ℂ)) ((A⁻¹)ᵀ.toEuclideanLin ξ) := by
  intro hfalse
  refine not_appendix_negative_sign_orth_affine_fourier ?_
  intro d O b f ξ hf
  have h := hfalse d (O : Matrix (Fin d) (Fin d) ℝ) (orthogonal_det_ne_zero O) b f ξ hf
  rw [orthogonal_abs_det O, orthogonal_inv_transpose O] at h
  simpa using h

end AppendixSignDiscrepancy

end Papers.arxiv_2311_12902
