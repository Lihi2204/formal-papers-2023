module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v1),
   https://arxiv.org/abs/2301.02269v1, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_02269.U2LadderDeriv

import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Action Operator `S₂₁(t)` and Unbounded Integration-by-Parts Formula

Defines the action operator `S21Core` (`S₂₁(t) = ∫₀ᵗ (H₂ - H₁(s)) ds`) on `SpinBosonCore`
(`ℂ² ⊗ 𝓢(ℝ, ℂ)`) and its closure `S21Op` on `SpinBosonH` (`ℂ² ⊗ L²(ℝ; ℂ)`), proves Lemma
`lemmaaction` (closed-form integral, Schwartz-core invariance, and strong derivative
`d/dt S₂₁(t) Ψ = (H₂ - H₁(t)) Ψ`), and establishes Lemma `eqn:intparts1` (the unbounded
integration-by-parts identity for `i (U₂(t) - U₁(t)) Ψ`), under standard Lean axioms.

## Main declarations

- **Action operator `S₂₁(t)` & Lemma `lemmaaction`**:
  - `Papers.arxiv_2301_02269.VCore`, `Papers.arxiv_2301_02269.H2Core_sub_H1Core`
  - `Papers.arxiv_2301_02269.S21Core`, `Papers.arxiv_2301_02269.S21Op`,
    `Papers.arxiv_2301_02269.core_le_S21Op`, `Papers.arxiv_2301_02269.S21Op_mapsTo_schwartzCore`
  - `Papers.arxiv_2301_02269.hasDerivAt_coreToHilbert_S21Core`,
    `Papers.arxiv_2301_02269.intervalIntegral_H2_sub_H1_eq_S21`
- **Commutator operator `X(s)` & Lemma `eqn:intparts1`**:
  - `Papers.arxiv_2301_02269.XCore`, `Papers.arxiv_2301_02269.hasDerivAt_U1_adjoint_U2`,
    `Papers.arxiv_2301_02269.hasDerivAt_U1_adjoint_S21_U2`
  - `Papers.arxiv_2301_02269.integration_by_parts_duhamel`,
    `Papers.arxiv_2301_02269.integration_by_parts`,
    `Papers.arxiv_2301_02269.U2_sub_U1_eq_intparts`

## Source correspondence

Formalizes `RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v1`):
- Appendix, Section 1.2, Lemma `lemmaaction` (`lines 485–505`): `S₂₁(t)` integral formula,
  Schwartz-core invariance, and strong differentiability (with the tacit nonzero-frequency
  hypothesis `ω ≠ 0` made explicit).
- Appendix, Section 1.2, Lemma `eqn:intparts1` (`lines 507–538`): unbounded integration-by-parts
  representation of `i (U₂(t) - U₁(t)) Ψ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02269

open Filter MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace TensorProduct Topology

/-! ### 1. Counter-Rotating Difference `V(t)` and Action Operator `S₂₁(t)` -/

/-- Counter-rotating Hamiltonian difference
`V(t) = H₂ - H₁(t) = -λ (e^{2 i t ω} σ_+ ⊗ a† + e^{-2 i t ω} σ_- ⊗ a)` on `SpinBosonCore`. -/
noncomputable def VCore (lam ω t : ℝ) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  (-(lam : ℂ)) •
    (Complex.exp (2 * Complex.I * (t : ℂ) * (ω : ℂ)) • coreTensorOp sigmaPlus createCLM +
      Complex.exp (-(2 * Complex.I * (t : ℂ) * (ω : ℂ))) • coreTensorOp sigmaMinus annihilCLM)

theorem VCore_def (lam ω t : ℝ) :
    VCore lam ω t = (-(lam : ℂ)) •
      (Complex.exp (2 * Complex.I * (t : ℂ) * (ω : ℂ)) • coreTensorOp sigmaPlus createCLM +
        Complex.exp (-(2 * Complex.I * (t : ℂ) * (ω : ℂ))) •
          coreTensorOp sigmaMinus annihilCLM) := by rfl

/-- Exact identity `H₂ - H₁(t) = V(t)` on `SpinBosonCore`. -/
theorem H2Core_sub_H1Core (lam ω Ω t : ℝ) :
    H2Core lam (Ω - ω) - H1Core lam ω Ω t = VCore lam ω t := by
  apply TensorProduct.ext'; intro v ψ
  simp only [LinearMap.sub_apply, H2Core_tmul, H1Core_tmul, VCore_def, LinearMap.smul_apply,
    LinearMap.add_apply, coreTensorOp_tmul]
  module

/-- Action operator `S₂₁(t) = -(λ sin(t ω) / ω) (e^{i t ω} σ_+ ⊗ a† + e^{-i t ω} σ_- ⊗ a)` on
`SpinBosonCore`. -/
noncomputable def S21Core (lam ω t : ℝ) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  (-((lam * Real.sin (t * ω) / ω : ℝ) : ℂ)) •
    (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) • coreTensorOp sigmaPlus createCLM +
      Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ))) • coreTensorOp sigmaMinus annihilCLM)

theorem S21Core_def (lam ω t : ℝ) :
    S21Core lam ω t = (-((lam * Real.sin (t * ω) / ω : ℝ) : ℂ)) •
      (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) • coreTensorOp sigmaPlus createCLM +
        Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ))) • coreTensorOp sigmaMinus annihilCLM) := by
  rfl

@[simp] theorem S21Core_tmul (lam ω t : ℝ) (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    S21Core lam ω t (v ⊗ₜ[ℂ] ψ) =
      (-((lam * Real.sin (t * ω) / ω : ℝ) : ℂ)) •
        (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) • (sigmaPlus v ⊗ₜ[ℂ] createCLM ψ) +
          Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ))) • (sigmaMinus v ⊗ₜ[ℂ] annihilCLM ψ)) := by
  rw [S21Core_def]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, coreTensorOp_tmul]

@[simp] theorem S21Core_zero (lam ω : ℝ) (Φ : SpinBosonCore) : S21Core lam ω 0 Φ = 0 := by
  rw [S21Core_def]
  simp [zero_mul, Real.sin_zero]

private theorem inner_coreToHilbert_S21Core (lam ω t : ℝ) (Φ Ψ : SpinBosonCore) :
    ⟪coreToHilbert (S21Core lam ω t Φ), coreToHilbert Ψ⟫_ℂ =
      ⟪coreToHilbert Φ, coreToHilbert (S21Core lam ω t Ψ)⟫_ℂ := by
  refine TensorProduct.inductionOn
    (motive := fun Φ ↦ ⟪coreToHilbert (S21Core lam ω t Φ), coreToHilbert Ψ⟫_ℂ =
      ⟪coreToHilbert Φ, coreToHilbert (S21Core lam ω t Ψ)⟫_ℂ)
    Φ (fun v ψ ↦ ?_) (fun x y hx hy ↦ by
      simp only [map_add, inner_add_left, hx, hy])
  refine TensorProduct.inductionOn
    (motive := fun Ψ ↦ ⟪coreToHilbert (S21Core lam ω t (v ⊗ₜ[ℂ] ψ)), coreToHilbert Ψ⟫_ℂ =
      ⟪coreToHilbert (v ⊗ₜ[ℂ] ψ), coreToHilbert (S21Core lam ω t Ψ)⟫_ℂ)
    Ψ (fun w φ ↦ ?_) (fun x y hx hy ↦ by
      simp only [map_add, inner_add_right, hx, hy])
  simp only [S21Core_tmul, map_smul, map_add, coreToHilbert_tmul, inner_add_left, inner_add_right,
    spinBoson_inner_smul_left, spinBoson_inner_smul_right, TensorProduct.inner_tmul]
  have h1 : ⟪sigmaPlus v, w⟫_ℂ = ⟪v, sigmaMinus w⟫_ℂ := by
    rw [← adjoint_sigmaMinus, ContinuousLinearMap.adjoint_inner_left]
  have h2 : ⟪sigmaMinus v, w⟫_ℂ = ⟪v, sigmaPlus w⟫_ℂ := by
    rw [← adjoint_sigmaPlus, ContinuousLinearMap.adjoint_inner_left]
  have h3 : ⟪toL2CLM (createCLM ψ), toL2CLM φ⟫_ℂ = ⟪toL2CLM ψ, toL2CLM (annihilCLM φ)⟫_ℂ :=
    inner_createCLM_toL2 ψ φ
  have h4 : ⟪toL2CLM (annihilCLM ψ), toL2CLM φ⟫_ℂ = ⟪toL2CLM ψ, toL2CLM (createCLM φ)⟫_ℂ :=
    inner_annihilCLM_toL2 ψ φ
  have hconj1 : starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) =
      Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1; simp [mul_comm, mul_left_comm]
  have hconj2 : starRingEnd ℂ (Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ)))) =
      Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1; simp [mul_comm, mul_left_comm]
  have hconjR : starRingEnd ℂ (-((lam * Real.sin (t * ω) / ω : ℝ) : ℂ)) =
      -((lam * Real.sin (t * ω) / ω : ℝ) : ℂ) := by
    rw [map_neg, Complex.conj_ofReal]
  rw [hconjR, hconj1, hconj2, h1, h2, h3, h4]
  ring

/-- `liftCorePMap (S21Core lam ω t)` is symmetric on `schwartzCore`. -/
theorem isFormalAdjoint_liftCorePMap_S21Core (lam ω t : ℝ) :
    (liftCorePMap (S21Core lam ω t)).IsFormalAdjoint (liftCorePMap (S21Core lam ω t)) := by
  intro x y
  obtain ⟨Φ, hΦ⟩ := (mem_schwartzCore_iff (x : SpinBosonH)).mp x.2
  obtain ⟨Ψ, hΨ⟩ := (mem_schwartzCore_iff (y : SpinBosonH)).mp y.2
  have hx : x = ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ := Subtype.ext hΦ.symm
  have hy : y = ⟨coreToHilbert Ψ, coreToHilbert_mem_schwartzCore Ψ⟩ := Subtype.ext hΨ.symm
  rw [hx, hy, liftCorePMap_coreToHilbert, liftCorePMap_coreToHilbert]
  exact inner_coreToHilbert_S21Core lam ω t Φ Ψ

/-- `liftCorePMap (S21Core lam ω t)` is closable on `SpinBosonH`. -/
theorem isClosable_liftCorePMap_S21Core (lam ω t : ℝ) :
    (liftCorePMap (S21Core lam ω t)).IsClosable :=
  (isFormalAdjoint_liftCorePMap_S21Core lam ω t).isClosable dense_schwartzCore

/-- Closed realization `S₂₁(t)` on `SpinBosonH`, defined as the closure of `S21Core` on
`schwartzCore`. -/
noncomputable def S21Op (lam ω t : ℝ) : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  (liftCorePMap (S21Core lam ω t)).closure

theorem S21Op_def (lam ω t : ℝ) : S21Op lam ω t = (liftCorePMap (S21Core lam ω t)).closure := by rfl

theorem core_le_S21Op (lam ω t : ℝ) : liftCorePMap (S21Core lam ω t) ≤ S21Op lam ω t :=
  LinearPMap.le_closure _

theorem coreToHilbert_mem_S21Op_domain (lam ω t : ℝ) (Φ : SpinBosonCore) :
    coreToHilbert Φ ∈ (S21Op lam ω t).domain :=
  (core_le_S21Op lam ω t).1 (coreToHilbert_mem_schwartzCore Φ)

theorem S21Op_coreToHilbert (lam ω t : ℝ) (Φ : SpinBosonCore) :
    S21Op lam ω t ⟨coreToHilbert Φ, coreToHilbert_mem_S21Op_domain lam ω t Φ⟩ =
      coreToHilbert (S21Core lam ω t Φ) := by
  have h := (core_le_S21Op lam ω t).2
    (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
    (y := ⟨coreToHilbert Φ, coreToHilbert_mem_S21Op_domain lam ω t Φ⟩) rfl
  rw [← h, liftCorePMap_coreToHilbert]

/-- Lemma `lemmaaction` (bullet 1): `S₂₁(t)(ℂ² ⊗ 𝓢(ℝ, ℂ)) ⊆ ℂ² ⊗ 𝓢(ℝ, ℂ)` for all `t ∈ ℝ`. -/
theorem S21Op_mapsTo_schwartzCore (lam ω t : ℝ) (Φ : SpinBosonCore) :
    S21Op lam ω t ⟨coreToHilbert Φ, coreToHilbert_mem_S21Op_domain lam ω t Φ⟩ ∈ schwartzCore := by
  rw [S21Op_coreToHilbert]
  exact coreToHilbert_mem_schwartzCore _

/-! ### 2. Scalar Trigonometric Identities and Lemma `lemmaaction` -/

private noncomputable def s21PlusCoeff (lam ω s : ℝ) : ℂ :=
  (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ))

private noncomputable def s21MinusCoeff (lam ω s : ℝ) : ℂ :=
  (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ)))

private theorem csin_mul_eq (ω s : ℝ) :
    (Real.sin (s * ω) : ℂ) =
      (Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) -
        Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ)))) / (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.ofReal_mul, Complex.sin]
  have h1 : (s : ℂ) * (ω : ℂ) * Complex.I = Complex.I * (s : ℂ) * (ω : ℂ) := by ring
  have h2 : -((s : ℂ) * (ω : ℂ)) * Complex.I = -(Complex.I * (s : ℂ) * (ω : ℂ)) := by ring
  rw [h1, h2]
  field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]; ring

private theorem s21PlusCoeff_eq (lam ω s : ℝ) (hω : ω ≠ 0) :
    s21PlusCoeff lam ω s =
      -((lam : ℂ) / (2 * Complex.I * (ω : ℂ))) *
        (Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ)) - 1) := by
  rw [s21PlusCoeff, Complex.ofReal_div, Complex.ofReal_mul, csin_mul_eq]
  have hexp_mul : Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) *
      Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) =
      Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_inv : Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ))) *
      Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  field_simp [hωC, Complex.I_ne_zero]
  rw [show Complex.I * (s : ℂ) * (ω : ℂ) * 2 = 2 * Complex.I * (s : ℂ) * (ω : ℂ) by ring]
  linear_combination -(lam : ℂ) * hexp_mul + (lam : ℂ) * hexp_inv

private theorem s21MinusCoeff_eq (lam ω s : ℝ) (hω : ω ≠ 0) :
    s21MinusCoeff lam ω s =
      ((lam : ℂ) / (2 * Complex.I * (ω : ℂ))) *
        (Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ))) - 1) := by
  rw [s21MinusCoeff, Complex.ofReal_div, Complex.ofReal_mul, csin_mul_eq]
  have hexp_mul : Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ))) *
      Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ))) =
      Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_inv : Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) *
      Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  field_simp [hωC, Complex.I_ne_zero]
  rw [show Complex.I * (s : ℂ) * (ω : ℂ) * 2 = 2 * Complex.I * (s : ℂ) * (ω : ℂ) by ring]
  linear_combination (lam : ℂ) * hexp_mul - (lam : ℂ) * hexp_inv

private theorem hasDerivAt_s21PlusCoeff (lam ω : ℝ) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s21PlusCoeff lam ω s)
      (-(lam : ℂ) * Complex.exp (2 * Complex.I * (t : ℂ) * (ω : ℂ))) t := by
  have heq : (fun s : ℝ ↦ s21PlusCoeff lam ω s) = fun s : ℝ ↦
      -((lam : ℂ) / (2 * Complex.I * (ω : ℂ))) *
        (Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ)) - 1) := by
    ext s; exact s21PlusCoeff_eq lam ω s hω
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Complex.I * (s : ℂ) * (ω : ℂ))
      (2 * Complex.I * (ω : ℂ)) t := by
    have h0 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Complex.I * (ω : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h0
  have hexp := (Complex.hasDerivAt_exp _).comp t hlin
  have hsub := hexp.sub_const (1 : ℂ)
  have hmul := hsub.const_mul (-((lam : ℂ) / (2 * Complex.I * (ω : ℂ))))
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hderiv :
      -((lam : ℂ) / (2 * Complex.I * (ω : ℂ))) *
          (Complex.exp (2 * Complex.I * (t : ℂ) * (ω : ℂ)) * (2 * Complex.I * (ω : ℂ))) =
        -(lam : ℂ) * Complex.exp (2 * Complex.I * (t : ℂ) * (ω : ℂ)) := by
    field_simp [hωC, Complex.I_ne_zero]
  exact hderiv ▸ hmul

private theorem hasDerivAt_s21MinusCoeff (lam ω : ℝ) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s21MinusCoeff lam ω s)
      (-(lam : ℂ) * Complex.exp (-(2 * Complex.I * (t : ℂ) * (ω : ℂ)))) t := by
  have heq : (fun s : ℝ ↦ s21MinusCoeff lam ω s) = fun s : ℝ ↦
      ((lam : ℂ) / (2 * Complex.I * (ω : ℂ))) *
        (Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ))) - 1) := by
    ext s; exact s21MinusCoeff_eq lam ω s hω
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ ↦ -(2 * Complex.I * (s : ℂ) * (ω : ℂ)))
      (-(2 * Complex.I * (ω : ℂ))) t := by
    have h0 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(2 * Complex.I * (ω : ℂ)))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h0
  have hexp := (Complex.hasDerivAt_exp _).comp t hlin
  have hsub := hexp.sub_const (1 : ℂ)
  have hmul := hsub.const_mul ((lam : ℂ) / (2 * Complex.I * (ω : ℂ)))
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hderiv :
      (lam : ℂ) / (2 * Complex.I * (ω : ℂ)) *
          (Complex.exp (-(2 * Complex.I * (t : ℂ) * (ω : ℂ))) * -(2 * Complex.I * (ω : ℂ))) =
        -(lam : ℂ) * Complex.exp (-(2 * Complex.I * (t : ℂ) * (ω : ℂ))) := by
    field_simp [hωC, Complex.I_ne_zero]
  exact hderiv ▸ hmul

private theorem coreToHilbert_S21Core_eq (lam ω s : ℝ) (Φ : SpinBosonCore) :
    coreToHilbert (S21Core lam ω s Φ) =
      s21PlusCoeff lam ω s • coreToHilbert (coreTensorOp sigmaPlus createCLM Φ) +
        s21MinusCoeff lam ω s • coreToHilbert (coreTensorOp sigmaMinus annihilCLM Φ) := by
  rw [S21Core_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
    s21PlusCoeff, s21MinusCoeff]

private theorem coreToHilbert_VCore_eq (lam ω s : ℝ) (Φ : SpinBosonCore) :
    coreToHilbert (VCore lam ω s Φ) =
      (-(lam : ℂ) * Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ))) •
          coreToHilbert (coreTensorOp sigmaPlus createCLM Φ) +
        (-(lam : ℂ) * Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ)))) •
          coreToHilbert (coreTensorOp sigmaMinus annihilCLM Φ) := by
  rw [VCore_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]

/-- Lemma `lemmaaction` (bullet 2): for `ω ≠ 0`, `Φ ∈ ℂ² ⊗ 𝓢(ℝ, ℂ)`, and `t ∈ ℝ`,
`d/dt (S₂₁(t) Φ) = (H₂ - H₁(t)) Φ` strongly in `SpinBosonH`. -/
theorem hasDerivAt_coreToHilbert_S21Core (lam ω Ω : ℝ) (hω : ω ≠ 0) (Φ : SpinBosonCore) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coreToHilbert (S21Core lam ω s Φ))
      (coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω t) Φ)) t := by
  rw [H2Core_sub_H1Core, coreToHilbert_VCore_eq]
  have heq : (fun s : ℝ ↦ coreToHilbert (S21Core lam ω s Φ)) = fun s : ℝ ↦
      s21PlusCoeff lam ω s • coreToHilbert (coreTensorOp sigmaPlus createCLM Φ) +
        s21MinusCoeff lam ω s • coreToHilbert (coreTensorOp sigmaMinus annihilCLM Φ) := by
    ext s; exact coreToHilbert_S21Core_eq lam ω s Φ
  rw [heq]
  exact ((hasDerivAt_s21PlusCoeff lam ω hω t).smul_const _).add
    ((hasDerivAt_s21MinusCoeff lam ω hω t).smul_const _)

/-- Lemma `lemmaaction` (integral identity): for `ω ≠ 0`, `Φ ∈ ℂ² ⊗ 𝓢(ℝ, ℂ)`, and `t ∈ ℝ`,
`∫₀ᵗ (H₂ - H₁(s)) Φ ds = S₂₁(t) Φ` in `SpinBosonH`. -/
theorem intervalIntegral_H2_sub_H1_eq_S21 (lam ω Ω : ℝ) (hω : ω ≠ 0) (Φ : SpinBosonCore) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s) Φ) =
      coreToHilbert (S21Core lam ω t Φ) := by
  have hcont : Continuous (fun s : ℝ ↦
      coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s) Φ)) := by
    have heq : (fun s : ℝ ↦ coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s) Φ)) =
        fun s : ℝ ↦
          (-(lam : ℂ) * Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ))) •
              coreToHilbert (coreTensorOp sigmaPlus createCLM Φ) +
            (-(lam : ℂ) * Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ)))) •
              coreToHilbert (coreTensorOp sigmaMinus annihilCLM Φ) := by
      ext s; rw [H2Core_sub_H1Core, coreToHilbert_VCore_eq]
    rw [heq]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_coreToHilbert_S21Core lam ω Ω hω Φ s)
    (hcont.intervalIntegrable 0 t)
  rw [hftc, S21Core_zero, map_zero, sub_zero]

/-! ### 3. Unbounded Integration-by-Parts Formula (Lemma `eqn:intparts1`) -/

/-- Commutator-remainder operator `X(s) = S₂₁(s) H₂ - H₁(s) S₂₁(s)` on `SpinBosonCore`. -/
noncomputable def XCore (lam ω Ω s : ℝ) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  (S21Core lam ω s).comp (H2Core lam (Ω - ω)) - (H1Core lam ω Ω s).comp (S21Core lam ω s)

theorem XCore_def (lam ω Ω s : ℝ) :
    XCore lam ω Ω s =
      (S21Core lam ω s).comp (H2Core lam (Ω - ω)) - (H1Core lam ω Ω s).comp (S21Core lam ω s) := by
  rfl

private theorem continuous_toUnitaryCLM_apply_fun
    (U : TauCeti.Semigroups.StronglyContinuousGroup SpinBosonH) (hU : U.IsUnitary)
    {v : ℝ → SpinBosonH} (hv : Continuous v) :
    Continuous (fun s : ℝ ↦ toUnitaryCLM U hU s (v s)) := by
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  have hv_cont := Metric.continuous_iff.mp hv s₀ (ε / 2) (half_pos hε)
  have hu_cont := Metric.continuous_iff.mp (U.continuous_orbit (v s₀)) s₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, h1⟩ := hv_cont
  obtain ⟨δ₂, hδ₂, h2⟩ := hu_cont
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  have hsplit : toUnitaryCLM U hU s (v s) - toUnitaryCLM U hU s₀ (v s₀) =
      toUnitaryCLM U hU s (v s - v s₀) + (U s (v s₀) - U s₀ (v s₀)) := by
    rw [map_sub, toUnitaryCLM_apply, toUnitaryCLM_apply, toUnitaryCLM_apply]; abel
  calc ‖toUnitaryCLM U hU s (v s) - toUnitaryCLM U hU s₀ (v s₀)‖
      ≤ ‖toUnitaryCLM U hU s (v s - v s₀)‖ + ‖U s (v s₀) - U s₀ (v s₀)‖ := by
          rw [hsplit]; exact norm_add_le _ _
    _ = ‖v s - v s₀‖ + ‖U s (v s₀) - U s₀ (v s₀)‖ := by rw [norm_toUnitaryCLM]
    _ < ε / 2 + ε / 2 := add_lt_add
          (by simpa only [dist_eq_norm] using h1 s (lt_of_lt_of_le hs (min_le_left _ _)))
          (by simpa only [dist_eq_norm] using h2 s (lt_of_lt_of_le hs (min_le_right _ _)))
    _ = ε := add_halves ε

private theorem continuous_U1_adjoint_apply_fun (lam ω Ω : ℝ)
    {v : ℝ → SpinBosonH} (hv : Continuous v) :
    Continuous (fun s : ℝ ↦ (U1 lam ω Ω s).adjoint (v s)) := by
  have heq : (fun s : ℝ ↦ (U1 lam ω Ω s).adjoint (v s)) =
      fun s : ℝ ↦ toUnitaryCLM (unitaryGroupH lam ω Ω) (isUnitary_unitaryGroupH lam ω Ω) s
        (toUnitaryCLM (unitaryGroupH0 ω) (isUnitary_unitaryGroupH0 ω) (-s) (v s)) := by
    ext s
    rw [U1_adjoint, ContinuousLinearMap.comp_apply, evolH_def, neg_neg, evolH0_def]
  rw [heq]
  have hv0 : Continuous (fun s : ℝ ↦
      toUnitaryCLM (unitaryGroupH0 ω) (isUnitary_unitaryGroupH0 ω) (-s) (v s)) := by
    have hcomp := continuous_toUnitaryCLM_apply_fun (unitaryGroupH0 ω) (isUnitary_unitaryGroupH0 ω)
      (hv.comp continuous_neg)
    simpa only [Function.comp_def, neg_neg] using hcomp.comp continuous_neg
  exact continuous_toUnitaryCLM_apply_fun (unitaryGroupH lam ω Ω)
    (isUnitary_unitaryGroupH lam ω Ω) hv0

private theorem linearPMap_eval_of_eq {A B : SpinBosonH →ₗ.[ℂ] SpinBosonH} (hAB : A = B)
    {x : SpinBosonH} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  cases hAB; rfl

private theorem hasDerivAt_evolH_neg_apply_fun (lam ω Ω : ℝ)
    {g : ℝ → SpinBosonH} {g' : SpinBosonH} {s : ℝ}
    (hg : HasDerivAt g g' s) (hgH : g s ∈ (HOp lam ω Ω).domain) :
    HasDerivAt (fun r : ℝ ↦ evolH lam ω Ω (-r) (g r))
      (evolH lam ω Ω (-s) (Complex.I • HOp lam ω Ω ⟨g s, hgH⟩ + g')) s := by
  let U := unitaryGroupH lam ω Ω
  have hU := isUnitary_unitaryGroupH lam ω Ω
  have hgen : U.complexGenerator hU = Complex.I • HOp lam ω Ω := by
    simpa only [U, unitaryGroupH_def] using
      LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM (isSelfAdjoint_HOp lam ω Ω)
  have hgU : g s ∈ U.domain := by
    rw [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hgen, LinearPMap.smul_domain]
    exact hgH
  have hd := toUnitaryCLM_hasDerivAt_apply_fun U hU hg hgU
  have hgen_eval : U.generator ⟨g s, U.generator_domain ▸ hgU⟩ =
      Complex.I • HOp lam ω Ω ⟨g s, hgH⟩ := by
    have hcx : g s ∈ (U.complexGenerator hU).domain := by
      rw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU]; exact hgU
    rw [← U.complexGenerator_apply hU ⟨g s, hcx⟩,
      linearPMap_eval_of_eq hgen hcx (by rw [LinearPMap.smul_domain]; exact hgH),
      LinearPMap.smul_apply]
  rw [hgen_eval] at hd
  have hfun : (fun r : ℝ ↦ evolH lam ω Ω (-r) (g r)) =
      fun r : ℝ ↦ toUnitaryCLM U hU r (g r) := by
    ext r; rw [evolH_def, neg_neg]
  rw [hfun, evolH_def, neg_neg]
  exact hd

private theorem hasDerivAt_evolH0_apply_fun (ω : ℝ)
    {h : ℝ → SpinBosonH} {h' : SpinBosonH} {s : ℝ}
    (hh : HasDerivAt h h' s) (hh0 : h s ∈ (H0Op ω).domain) :
    HasDerivAt (fun r : ℝ ↦ evolH0 ω r (h r))
      (evolH0 ω s (-(Complex.I) • H0Op ω ⟨h s, hh0⟩ + h')) s := by
  have hd := pvmUnitaryGroup_hasDerivAt_apply_fun (isSelfAdjoint_H0Op ω) hh hh0
  have hfun : (fun r : ℝ ↦ evolH0 ω r (h r)) = fun r : ℝ ↦
      toUnitaryCLM (TauCeti.ProjValMeasure.pvmUnitaryGroup
        ((H0Op ω).realSpectralPVM (isSelfAdjoint_H0Op ω)))
        (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) (-r) (h r) := by
    ext r; rw [evolH0_def]; simp only [unitaryGroupH0_def]
  rw [hfun, evolH0_def]
  simpa only [unitaryGroupH0_def] using hd

private theorem hasDerivAt_U1_adjoint_apply_core (lam ω Ω : ℝ)
    {h : ℝ → SpinBosonCore} {h' : SpinBosonH} {s : ℝ}
    (hh : HasDerivAt (fun r : ℝ ↦ coreToHilbert (h r)) h' s) :
    HasDerivAt (fun r : ℝ ↦ (U1 lam ω Ω r).adjoint (coreToHilbert (h r)))
      ((U1 lam ω Ω s).adjoint (Complex.I • coreToHilbert (H1Core lam ω Ω s (h s)) + h')) s := by
  have hh0 : coreToHilbert (h s) ∈ (H0Op ω).domain :=
    (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore _)
  have hg := hasDerivAt_evolH0_apply_fun ω hh hh0
  have hg_core : evolH0 ω s (coreToHilbert (h s)) = coreToHilbert (coreH0Flow ω s (h s)) :=
    evolH0_coreToHilbert ω s (h s)
  have hgH : evolH0 ω s (coreToHilbert (h s)) ∈ (HOp lam ω Ω).domain := by
    rw [hg_core]; exact (core_le_HOp lam ω Ω).1 (coreToHilbert_mem_schwartzCore _)
  have hd := hasDerivAt_evolH_neg_apply_fun lam ω Ω hg hgH
  have hfun : (fun r : ℝ ↦ (U1 lam ω Ω r).adjoint (coreToHilbert (h r))) =
      fun r : ℝ ↦ evolH lam ω Ω (-r) (evolH0 ω r (coreToHilbert (h r))) := by
    ext r; rw [U1_adjoint, ContinuousLinearMap.comp_apply]
  rw [hfun]
  convert hd using 1
  have hH_val : HOp lam ω Ω ⟨evolH0 ω s (coreToHilbert (h s)), hgH⟩ =
      coreToHilbert (HCore lam ω Ω (coreH0Flow ω s (h s))) := by
    have hpt : (⟨evolH0 ω s (coreToHilbert (h s)), hgH⟩ : (HOp lam ω Ω).domain) =
        ⟨coreToHilbert (coreH0Flow ω s (h s)),
          (core_le_HOp lam ω Ω).1 (coreToHilbert_mem_schwartzCore _)⟩ := Subtype.ext hg_core
    rw [hpt]
    have h1 := (core_le_HOp lam ω Ω).2
      (x := ⟨coreToHilbert (coreH0Flow ω s (h s)), coreToHilbert_mem_schwartzCore _⟩)
      (y := ⟨coreToHilbert (coreH0Flow ω s (h s)),
        (core_le_HOp lam ω Ω).1 (coreToHilbert_mem_schwartzCore _)⟩) rfl
    rw [← h1, liftCorePMap_coreToHilbert]
  have hH0_val : H0Op ω ⟨coreToHilbert (h s), hh0⟩ = coreToHilbert (H0Core ω (h s)) := by
    have h1 := (core_le_H0Op ω).2
      (x := ⟨coreToHilbert (h s), coreToHilbert_mem_schwartzCore _⟩)
      (y := ⟨coreToHilbert (h s), hh0⟩) rfl
    rw [← h1, liftCorePMap_coreToHilbert]
  have hH0_comm : evolH0 ω s (coreToHilbert (H0Core ω (h s))) =
      coreToHilbert (H0Core ω (coreH0Flow ω s (h s))) := by
    rw [evolH0_coreToHilbert]
    congr 1
    refine TensorProduct.inductionOn
      (motive := fun Φ ↦ coreH0Flow ω s (H0Core ω Φ) = H0Core ω (coreH0Flow ω s Φ)) (h s)
      (fun v ψ ↦ ?_) (fun x y hx hy ↦ by simp only [map_add, hx, hy])
    simp only [H0Core_tmul, coreH0Flow_tmul, map_add, map_smul]
    have hZ : qubitPhase (ω * s) (sigmaZ v) = sigmaZ (qubitPhase (ω * s) v) := by
      have h1 := clm_fin2_ext (A := (qubitPhase (ω * s)).comp sigmaZ)
        (B := sigmaZ.comp (qubitPhase (ω * s))) (by simp) (by simp)
      simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h1 v
    have hN : oscillatorPhase (ω * s) (numberCLM ψ) = numberCLM (oscillatorPhase (ω * s) ψ) := by
      rw [numberCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have h3 : oscillatorPhase (ω * s) (createCLM (annihilCLM ψ)) =
          Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) •
            createCLM (oscillatorPhase (ω * s) (annihilCLM ψ)) := by
        have h4 := oscillatorPhase_createCLM (ω * s) (annihilCLM ψ)
        have h5 := congrArg (oscillatorPhase (ω * s)) h4
        rw [← oscillatorPhase_add, add_neg_cancel, oscillatorPhase_zero, map_smul] at h5
        calc oscillatorPhase (ω * s) (createCLM (annihilCLM ψ))
            = Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) •
                (Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ)) •
                  oscillatorPhase (ω * s) (createCLM (annihilCLM ψ))) := by
              rw [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
          _ = Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) •
                createCLM (oscillatorPhase (ω * s) (annihilCLM ψ)) := by rw [← h5]
      have h6 : oscillatorPhase (ω * s) (annihilCLM ψ) =
          Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ)) •
            annihilCLM (oscillatorPhase (ω * s) ψ) := by
        have h4 := oscillatorPhase_annihilCLM (ω * s) ψ
        have h5 := congrArg (oscillatorPhase (ω * s)) h4
        rw [← oscillatorPhase_add, add_neg_cancel, oscillatorPhase_zero, map_smul] at h5
        calc oscillatorPhase (ω * s) (annihilCLM ψ)
            = Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ)) •
                (Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) •
                  oscillatorPhase (ω * s) (annihilCLM ψ)) := by
              rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
          _ = Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ)) •
                annihilCLM (oscillatorPhase (ω * s) ψ) := by rw [← h5]
      rw [h3, h6, map_smul, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
        one_smul]
    rw [hZ, hN]
  have hH1_conj : coreToHilbert (HCore lam ω Ω (coreH0Flow ω s (h s))) -
      coreToHilbert (H0Core ω (coreH0Flow ω s (h s))) =
      evolH0 ω s (coreToHilbert (H1Core lam ω Ω s (h s))) := by
    rw [evolH0_coreToHilbert, ← coreH0Flow_conj_H_sub_H0, ← coreH0Flow_add, add_neg_cancel,
      coreH0Flow_zero, LinearMap.sub_apply, map_sub]
  simp only [U1_adjoint, ContinuousLinearMap.comp_apply, ← hH1_conj, map_add, map_sub, map_smul,
    hH_val, hH0_val, hH0_comm]
  module

/-- Strong derivative `d/ds (U₁(s)† U₂(s) Ψ) = -i U₁(s)† (H₂ - H₁(s)) U₂(s) Ψ` on `SpinBosonCore`.
-/
theorem hasDerivAt_U1_adjoint_U2 (lam ω Ω : ℝ) (Φ : SpinBosonCore) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (U1 lam ω Ω r).adjoint (U2 lam (Ω - ω) r (coreToHilbert Φ)))
      (-(Complex.I) • (U1 lam ω Ω s).adjoint
        (coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s)
          (coreU2Flow lam (Ω - ω) s Φ)))) s := by
  have heq : (fun r : ℝ ↦ (U1 lam ω Ω r).adjoint (U2 lam (Ω - ω) r (coreToHilbert Φ))) =
      fun r : ℝ ↦ (U1 lam ω Ω r).adjoint (coreToHilbert (coreU2Flow lam (Ω - ω) r Φ)) := by
    ext r; rw [coreToHilbert_coreU2Flow]
  rw [heq]
  have hd := hasDerivAt_U1_adjoint_apply_core lam ω Ω
    (h := fun r ↦ coreU2Flow lam (Ω - ω) r Φ)
    (hasDerivAt_coreToHilbert_coreU2Flow lam (Ω - ω) Φ s)
  convert hd using 1
  simp only [LinearMap.sub_apply, map_sub, map_add, map_smul]
  module

private theorem hasDerivAt_coreToHilbert_S21Core_coreU2Flow
    (lam ω Ω : ℝ) (hω : ω ≠ 0) (Φ : SpinBosonCore) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ coreToHilbert (S21Core lam ω r (coreU2Flow lam (Ω - ω) r Φ)))
      (coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s) (coreU2Flow lam (Ω - ω) s Φ)) -
        Complex.I • coreToHilbert
          (S21Core lam ω s (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ)))) s := by
  have heq : (fun r : ℝ ↦ coreToHilbert (S21Core lam ω r (coreU2Flow lam (Ω - ω) r Φ))) =
      fun r : ℝ ↦
        s21PlusCoeff lam ω r •
            coreToHilbert (coreTensorOp sigmaPlus createCLM (coreU2Flow lam (Ω - ω) r Φ)) +
          s21MinusCoeff lam ω r •
            coreToHilbert (coreTensorOp sigmaMinus annihilCLM (coreU2Flow lam (Ω - ω) r Φ)) := by
    ext r; exact coreToHilbert_S21Core_eq lam ω r (coreU2Flow lam (Ω - ω) r Φ)
  have hd1 := (hasDerivAt_s21PlusCoeff lam ω hω s).smul
    (hasDerivAt_coreToHilbert_coreTensorOp_coreU2Flow sigmaPlus createCLM lam (Ω - ω) Φ s)
  have hd2 := (hasDerivAt_s21MinusCoeff lam ω hω s).smul
    (hasDerivAt_coreToHilbert_coreTensorOp_coreU2Flow sigmaMinus annihilCLM lam (Ω - ω) Φ s)
  have hd := (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ congrFun heq r)
  have hderiv :
      coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s) (coreU2Flow lam (Ω - ω) s Φ)) -
          Complex.I • coreToHilbert
            (S21Core lam ω s (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ))) =
        (s21PlusCoeff lam ω s • -(Complex.I) • coreToHilbert (coreTensorOp sigmaPlus createCLM
            (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ))) +
          (-(lam : ℂ) * Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ))) •
            coreToHilbert (coreTensorOp sigmaPlus createCLM (coreU2Flow lam (Ω - ω) s Φ))) +
        (s21MinusCoeff lam ω s • -(Complex.I) • coreToHilbert (coreTensorOp sigmaMinus annihilCLM
            (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ))) +
          (-(lam : ℂ) * Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ)))) •
            coreToHilbert (coreTensorOp sigmaMinus annihilCLM (coreU2Flow lam (Ω - ω) s Φ))) := by
    rw [H2Core_sub_H1Core, coreToHilbert_VCore_eq, coreToHilbert_S21Core_eq]
    module
  exact hderiv ▸ hd

/-- Strong derivative
`d/ds (U₁(s)† S₂₁(s) U₂(s) Ψ) = i U₁(s)† (H₁(s) S₂₁(s) - S₂₁(s) H₂) U₂(s) Ψ +
  U₁(s)† (H₂ - H₁(s)) U₂(s) Ψ` on `SpinBosonCore` (`RWA_22_12_31_arXiv7.tex:528–529`). -/
theorem hasDerivAt_U1_adjoint_S21_U2 (lam ω Ω : ℝ) (hω : ω ≠ 0) (Φ : SpinBosonCore) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦
        (U1 lam ω Ω r).adjoint (coreToHilbert (S21Core lam ω r (coreU2Flow lam (Ω - ω) r Φ))))
      (-(Complex.I) • (U1 lam ω Ω s).adjoint
          (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))) +
        (U1 lam ω Ω s).adjoint
          (coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s)
            (coreU2Flow lam (Ω - ω) s Φ)))) s := by
  have hd := hasDerivAt_U1_adjoint_apply_core lam ω Ω
    (h := fun r ↦ S21Core lam ω r (coreU2Flow lam (Ω - ω) r Φ))
    (hasDerivAt_coreToHilbert_S21Core_coreU2Flow lam ω Ω hω Φ s)
  convert hd using 1
  rw [XCore_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_sub, map_sub,
    map_add, map_sub, map_smul, map_smul]
  module

private theorem continuous_coreToHilbert_VCore_coreU2Flow (lam ω Ω : ℝ) (Φ : SpinBosonCore) :
    Continuous (fun s : ℝ ↦
      coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s)
        (coreU2Flow lam (Ω - ω) s Φ))) := by
  have heq : (fun s : ℝ ↦ coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s)
      (coreU2Flow lam (Ω - ω) s Φ))) = fun s : ℝ ↦
        (-(lam : ℂ) * Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ))) •
            coreToHilbert (coreTensorOp sigmaPlus createCLM (coreU2Flow lam (Ω - ω) s Φ)) +
          (-(lam : ℂ) * Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ)))) •
            coreToHilbert (coreTensorOp sigmaMinus annihilCLM (coreU2Flow lam (Ω - ω) s Φ)) := by
    ext s; rw [H2Core_sub_H1Core, coreToHilbert_VCore_eq]
  rw [heq]
  have hc1 : Continuous (fun s : ℝ ↦
      -(lam : ℂ) * Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ))) := by fun_prop
  have hc2 : Continuous (fun s : ℝ ↦
      -(lam : ℂ) * Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ)))) := by fun_prop
  exact (hc1.smul
    (continuous_coreToHilbert_coreTensorOp_coreU2Flow sigmaPlus createCLM lam (Ω - ω) Φ)).add
    (hc2.smul
      (continuous_coreToHilbert_coreTensorOp_coreU2Flow sigmaMinus annihilCLM lam (Ω - ω) Φ))

private theorem continuous_coreToHilbert_coreTensorOp_comp_coreU2Flow
    (A₁ A₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (B₁ B₂ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (lam Δ : ℝ) (Φ : SpinBosonCore) :
    Continuous (fun s : ℝ ↦ coreToHilbert
      (coreTensorOp A₁ B₁ (coreTensorOp A₂ B₂ (coreU2Flow lam Δ s Φ)))) := by
  have heq : (fun s : ℝ ↦ coreToHilbert
      (coreTensorOp A₁ B₁ (coreTensorOp A₂ B₂ (coreU2Flow lam Δ s Φ)))) =
      fun s : ℝ ↦ coreToHilbert (coreTensorOp (A₁.comp A₂) (B₁.comp B₂)
        (coreU2Flow lam Δ s Φ)) := by
    ext s; congr 1
    refine TensorProduct.inductionOn
      (motive := fun Ξ ↦ coreTensorOp A₁ B₁ (coreTensorOp A₂ B₂ Ξ) =
        coreTensorOp (A₁.comp A₂) (B₁.comp B₂) Ξ)
      (coreU2Flow lam Δ s Φ) (fun v ψ ↦ by simp)
      (fun x y hx hy ↦ by simp only [map_add, hx, hy])
  rw [heq]
  exact continuous_coreToHilbert_coreTensorOp_coreU2Flow (A₁.comp A₂) (B₁.comp B₂) lam Δ Φ

/-- Continuity of `s ↦ coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))`. -/
theorem continuous_coreToHilbert_XCore_coreU2Flow (lam ω Ω : ℝ) (Φ : SpinBosonCore) :
    Continuous (fun s : ℝ ↦
      coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))) := by
  have hS21_H2 : Continuous (fun s : ℝ ↦
      coreToHilbert (S21Core lam ω s (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ)))) := by
    have hcomp (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (B : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
        Continuous (fun s : ℝ ↦
          coreToHilbert (coreTensorOp A B (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ)))) := by
      have heq : (fun s : ℝ ↦
            coreToHilbert (coreTensorOp A B (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ)))) =
          fun s : ℝ ↦
            (((Ω - ω) / 2 : ℝ) : ℂ) • coreToHilbert
                (coreTensorOp A B (coreTensorOp sigmaZ (.id ℂ _) (coreU2Flow lam (Ω - ω) s Φ))) +
              (lam : ℂ) • (coreToHilbert
                  (coreTensorOp A B (coreTensorOp sigmaPlus annihilCLM
                    (coreU2Flow lam (Ω - ω) s Φ))) +
                coreToHilbert
                  (coreTensorOp A B (coreTensorOp sigmaMinus createCLM
                    (coreU2Flow lam (Ω - ω) s Φ)))) := by
        ext s
        rw [H2Core_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          LinearMap.add_apply, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
          map_add]
      rw [heq]
      exact ((continuous_coreToHilbert_coreTensorOp_comp_coreU2Flow
        A sigmaZ B (.id ℂ _) lam (Ω - ω) Φ).const_smul (((Ω - ω) / 2 : ℝ) : ℂ)).add
        (((continuous_coreToHilbert_coreTensorOp_comp_coreU2Flow
          A sigmaPlus B annihilCLM lam (Ω - ω) Φ).add
          (continuous_coreToHilbert_coreTensorOp_comp_coreU2Flow
            A sigmaMinus B createCLM lam (Ω - ω) Φ)).const_smul (lam : ℂ))
    have heq : (fun s : ℝ ↦
          coreToHilbert (S21Core lam ω s (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ)))) =
        fun s : ℝ ↦
          s21PlusCoeff lam ω s • coreToHilbert
              (coreTensorOp sigmaPlus createCLM (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ))) +
            s21MinusCoeff lam ω s • coreToHilbert
              (coreTensorOp sigmaMinus annihilCLM
                (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ))) := by
      ext s; exact coreToHilbert_S21Core_eq lam ω s _
    rw [heq]
    have hc1 : Continuous (s21PlusCoeff lam ω) := by unfold s21PlusCoeff; fun_prop
    have hc2 : Continuous (s21MinusCoeff lam ω) := by unfold s21MinusCoeff; fun_prop
    exact (hc1.smul (hcomp sigmaPlus createCLM)).add (hc2.smul (hcomp sigmaMinus annihilCLM))
  have hH1_S21 : Continuous (fun s : ℝ ↦
      coreToHilbert (H1Core lam ω Ω s (S21Core lam ω s (coreU2Flow lam (Ω - ω) s Φ)))) := by
    have hcomp (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (B : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
        Continuous (fun s : ℝ ↦
          coreToHilbert (coreTensorOp A B (S21Core lam ω s (coreU2Flow lam (Ω - ω) s Φ)))) := by
      have heq : (fun s : ℝ ↦
            coreToHilbert (coreTensorOp A B (S21Core lam ω s (coreU2Flow lam (Ω - ω) s Φ)))) =
          fun s : ℝ ↦
            s21PlusCoeff lam ω s • coreToHilbert
                (coreTensorOp A B (coreTensorOp sigmaPlus createCLM
                  (coreU2Flow lam (Ω - ω) s Φ))) +
              s21MinusCoeff lam ω s • coreToHilbert
                (coreTensorOp A B (coreTensorOp sigmaMinus annihilCLM
                  (coreU2Flow lam (Ω - ω) s Φ))) := by
        ext s
        rw [S21Core_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, map_smul, map_add, map_smul, map_smul, map_smul, map_add, map_smul,
          map_smul, smul_add, smul_smul, smul_smul, s21PlusCoeff, s21MinusCoeff]
      rw [heq]
      have hc1 : Continuous (s21PlusCoeff lam ω) := by unfold s21PlusCoeff; fun_prop
      have hc2 : Continuous (s21MinusCoeff lam ω) := by unfold s21MinusCoeff; fun_prop
      exact (hc1.smul (continuous_coreToHilbert_coreTensorOp_comp_coreU2Flow
        A sigmaPlus B createCLM lam (Ω - ω) Φ)).add
        (hc2.smul (continuous_coreToHilbert_coreTensorOp_comp_coreU2Flow
          A sigmaMinus B annihilCLM lam (Ω - ω) Φ))
    have heq : (fun s : ℝ ↦
          coreToHilbert (H1Core lam ω Ω s (S21Core lam ω s (coreU2Flow lam (Ω - ω) s Φ)))) =
        fun s : ℝ ↦
          (((Ω - ω) / 2 : ℝ) : ℂ) • coreToHilbert
              (coreTensorOp sigmaZ (.id ℂ _) (S21Core lam ω s (coreU2Flow lam (Ω - ω) s Φ))) +
            (lam : ℂ) • (coreToHilbert
                (coreTensorOp sigmaPlus annihilCLM (S21Core lam ω s (coreU2Flow lam (Ω - ω) s Φ))) +
              coreToHilbert
                (coreTensorOp sigmaMinus createCLM (S21Core lam ω s (coreU2Flow lam (Ω - ω) s Φ))) +
              Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ)) • coreToHilbert
                (coreTensorOp sigmaPlus createCLM (S21Core lam ω s (coreU2Flow lam (Ω - ω) s Φ))) +
              Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ))) • coreToHilbert
                (coreTensorOp sigmaMinus annihilCLM
                  (S21Core lam ω s (coreU2Flow lam (Ω - ω) s Φ)))) := by
      ext s
      rw [H1Core_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, map_add, map_smul, map_smul, map_add, map_add, map_add, map_smul,
        map_smul]
    rw [heq]
    have he1 : Continuous (fun s : ℝ ↦ Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ))) := by
      fun_prop
    have he2 : Continuous (fun s : ℝ ↦ Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ)))) := by
      fun_prop
    exact ((hcomp sigmaZ (.id ℂ _)).const_smul (((Ω - ω) / 2 : ℝ) : ℂ)).add
      (((((hcomp sigmaPlus annihilCLM).add (hcomp sigmaMinus createCLM)).add
        (he1.smul (hcomp sigmaPlus createCLM))).add
        (he2.smul (hcomp sigmaMinus annihilCLM))).const_smul (lam : ℂ))
  have heq : (fun s : ℝ ↦ coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))) =
      fun s : ℝ ↦
        coreToHilbert (S21Core lam ω s (H2Core lam (Ω - ω) (coreU2Flow lam (Ω - ω) s Φ))) -
          coreToHilbert (H1Core lam ω Ω s (S21Core lam ω s (coreU2Flow lam (Ω - ω) s Φ))) := by
    ext s; rw [XCore_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_sub]
  rw [heq]
  exact hS21_H2.sub hH1_S21

private theorem U1_comp_U1_adjoint (lam ω Ω t : ℝ) (Ψ : SpinBosonH) :
    U1 lam ω Ω t ((U1 lam ω Ω t).adjoint Ψ) = Ψ := by
  rw [U1_adjoint, U1_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (g := evolH lam ω Ω t), ← evolH_add, add_neg_cancel,
    evolH_zero, ContinuousLinearMap.id_apply, ← ContinuousLinearMap.comp_apply, ← evolH0_add,
    neg_add_cancel, evolH0_zero, ContinuousLinearMap.id_apply]

/-- Duhamel formula (`RWA_22_12_31_arXiv7.tex:524`):
`i (U₂(t) - U₁(t)) Ψ = U₁(t) ∫₀ᵗ U₁(s)† (H₂ - H₁(s)) U₂(s) Ψ ds` for `Ψ ∈ ℂ² ⊗ 𝓢(ℝ, ℂ)`. -/
theorem integration_by_parts_duhamel (lam ω Ω : ℝ) (Φ : SpinBosonCore) (t : ℝ) :
    Complex.I • ((U2 lam (Ω - ω) t - U1 lam ω Ω t) (coreToHilbert Φ)) =
      U1 lam ω Ω t (∫ s in (0 : ℝ)..t,
        (U1 lam ω Ω s).adjoint
          (coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s)
            (coreU2Flow lam (Ω - ω) s Φ)))) := by
  have hcont : Continuous (fun s : ℝ ↦
      -(Complex.I) • (U1 lam ω Ω s).adjoint
        (coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s)
          (coreU2Flow lam (Ω - ω) s Φ)))) :=
    (continuous_U1_adjoint_apply_fun lam ω Ω
      (continuous_coreToHilbert_VCore_coreU2Flow lam ω Ω Φ)).const_smul (-(Complex.I))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_U1_adjoint_U2 lam ω Ω Φ s) (hcont.intervalIntegrable 0 t)
  simp only [U1_zero, U2_zero, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hftc
  have hsmul := congrArg (fun v : SpinBosonH ↦ Complex.I • U1 lam ω Ω t v) hftc
  simp only [intervalIntegral.integral_smul, map_smul, smul_smul] at hsmul
  have hI : Complex.I * -(Complex.I) = 1 := by simp
  rw [hI, one_smul, map_sub, U1_comp_U1_adjoint] at hsmul
  simpa only [sub_apply] using hsmul.symm

/-- Lemma `eqn:intparts1` (`RWA_22_12_31_arXiv7.tex:507–513`): for `ω ≠ 0`, `Φ ∈ ℂ² ⊗ 𝓢(ℝ, ℂ)`,
and `t ∈ ℝ`,
`i (U₂(t) - U₁(t)) Ψ = S₂₁(t) U₂(t) Ψ + i ∫₀ᵗ U₁(t) U₁(s)† (S₂₁(s) H₂ - H₁(s) S₂₁(s)) U₂(s) Ψ ds`.
-/
theorem integration_by_parts (lam ω Ω : ℝ) (hω : ω ≠ 0) (Φ : SpinBosonCore) (t : ℝ) :
    Complex.I • ((U2 lam (Ω - ω) t - U1 lam ω Ω t) (coreToHilbert Φ)) =
      coreToHilbert (S21Core lam ω t (coreU2Flow lam (Ω - ω) t Φ)) +
        Complex.I • ∫ s in (0 : ℝ)..t,
          U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
            (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ)))) := by
  have hcontX : Continuous (fun s : ℝ ↦
      (U1 lam ω Ω s).adjoint (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ)))) :=
    continuous_U1_adjoint_apply_fun lam ω Ω (continuous_coreToHilbert_XCore_coreU2Flow lam ω Ω Φ)
  have hcontV : Continuous (fun s : ℝ ↦
      (U1 lam ω Ω s).adjoint (coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s)
        (coreU2Flow lam (Ω - ω) s Φ)))) :=
    continuous_U1_adjoint_apply_fun lam ω Ω (continuous_coreToHilbert_VCore_coreU2Flow lam ω Ω Φ)
  have hintX : IntervalIntegrable (fun s : ℝ ↦
      -(Complex.I) • (U1 lam ω Ω s).adjoint
        (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ)))) volume 0 t :=
    (hcontX.const_smul (-(Complex.I))).intervalIntegrable (μ := volume) 0 t
  have hintV : IntervalIntegrable (fun s : ℝ ↦
      (U1 lam ω Ω s).adjoint (coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s)
        (coreU2Flow lam (Ω - ω) s Φ)))) volume 0 t :=
    hcontV.intervalIntegrable (μ := volume) 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_U1_adjoint_S21_U2 lam ω Ω hω Φ s) (hintX.add hintV)
  simp only [S21Core_zero, map_zero, sub_zero] at hftc
  rw [intervalIntegral.integral_add hintX hintV, intervalIntegral.integral_smul] at hftc
  have hV_int : ∫ s in (0 : ℝ)..t,
        (U1 lam ω Ω s).adjoint (coreToHilbert ((H2Core lam (Ω - ω) - H1Core lam ω Ω s)
          (coreU2Flow lam (Ω - ω) s Φ))) =
      (U1 lam ω Ω t).adjoint (coreToHilbert (S21Core lam ω t (coreU2Flow lam (Ω - ω) t Φ))) +
        Complex.I • ∫ s in (0 : ℝ)..t,
          (U1 lam ω Ω s).adjoint
            (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))) := by
    rw [neg_smul] at hftc
    exact eq_add_of_sub_eq (by simpa only [neg_add_eq_sub] using hftc)
  rw [integration_by_parts_duhamel lam ω Ω Φ t, hV_int, map_add, map_smul, U1_comp_U1_adjoint,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (L := U1 lam ω Ω t)
      (hcontX.intervalIntegrable (μ := volume) 0 t)]

/-- Equivalent form of Lemma `eqn:intparts1` (`RWA_22_12_31_arXiv7.tex:582, 680`):
`(U₂(t) - U₁(t)) Ψ = -i S₂₁(t) U₂(t) Ψ + ∫₀ᵗ U₁(t) U₁(s)† X(s) U₂(s) Ψ ds`. -/
theorem U2_sub_U1_eq_intparts (lam ω Ω : ℝ) (hω : ω ≠ 0) (Φ : SpinBosonCore) (t : ℝ) :
    (U2 lam (Ω - ω) t - U1 lam ω Ω t) (coreToHilbert Φ) =
      -(Complex.I) • coreToHilbert (S21Core lam ω t (coreU2Flow lam (Ω - ω) t Φ)) +
        ∫ s in (0 : ℝ)..t,
          U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
            (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ)))) := by
  have h := congrArg (fun v : SpinBosonH ↦ -(Complex.I) • v)
    (integration_by_parts lam ω Ω hω Φ t)
  simp only [smul_add, smul_smul] at h
  have hI : -(Complex.I) * Complex.I = 1 := by simp
  simpa only [hI, one_smul] using h

end Papers.arxiv_2301_02269
