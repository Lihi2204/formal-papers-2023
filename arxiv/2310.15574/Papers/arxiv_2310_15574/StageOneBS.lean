module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Guangji Chen, Kaitao Meng,
   Shaodan Ma, Chau Yuen, Hing Cheung So, "3D Multi-Target Localization Via Intelligent
   Reflecting Surface: Protocol and Analysis", arXiv:2310.15574 (v2),
   https://arxiv.org/abs/2310.15574v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.InformationTheory.FisherInformation.Multivariate.ProperComplexGaussian
public import PaperLib.LinearAlgebra.Matrix.TraceInverse
public import Papers.arxiv_2310_15574.SignalModel

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic

/-! # Stage I BS-Target DoA Estimation, FIM, CRB, and Theorem 1 Analysis (`arXiv:2310.15574v2`)

Formalizes Section III, Lemma 1 (`FIM_1`–`FIM_6` with repaired `T₁` factor in `FIM_2`),
Lemma 2 (`Matrix.PosDef.sum_inv_diag_le_trace_inv`), Theorem 1 positive diagonalization and DFT
codebook (`L331`), and compiling counterexamples for Errata #1 and #2 (Appendix A missing `T₁`,
Appendix B `Ȧ_μᴴ Ȧ_μ` identity, Theorem 1 pointwise `dirWaveform` and uniform `(μ, ν)`-independent
4-corner `cornerWaveform` refutations of `\eqref{problem1}` and `\eqref{max_min}`) under standard
Lean axioms. -/

public section
noncomputable section

namespace Papers.arxiv_2310_15574

open scoped ComplexOrder InnerProductSpace Matrix

/-! ### Stage-I Gaussian Statistical Model, Score Operator, and Slepian–Bangs FIM -/

/-- Vectorized Stage-I mean echo `β_BTB * vec(A(μ, ν) * W)` parametrized by
`η = (μ, ν, Re β_BTB, Im β_BTB) : Fin 4 → ℝ`. -/
def stageIMean (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ) (η : Fin 4 → ℝ) :
    ((Fin Ny × Fin Nz) × Fin T₁) → ℂ :=
  fun pt ↦ (↑(η 2) + ↑(η 3) * Complex.I) * (upaGramMatrix (η 0) (η 1) Ny Nz * W) pt.1 pt.2
theorem stageIMean_def (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ) :
    stageIMean Ny Nz T₁ W = fun η pt ↦
      (↑(η 2) + ↑(η 3) * Complex.I) * (upaGramMatrix (η 0) (η 1) Ny Nz * W) pt.1 pt.2 := by rfl
@[simp] theorem stageIMean_apply (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ)
    (η : Fin 4 → ℝ) (pt : (Fin Ny × Fin Nz) × Fin T₁) : stageIMean Ny Nz T₁ W η pt =
    (↑(η 2) + ↑(η 3) * Complex.I) * (upaGramMatrix (η 0) (η 1) Ny Nz * W) pt.1 pt.2 := by rfl
/-- Identification of `stageIMean` with the noiseless `stageISignalMatrix`. -/
theorem stageIMean_eq_stageISignalMatrix (Ny Nz T₁ : ℕ)
    (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ) (η : Fin 4 → ℝ)
    (pt : (Fin Ny × Fin Nz) × Fin T₁) : stageIMean Ny Nz T₁ W η pt =
    stageISignalMatrix (↑(η 2) + ↑(η 3) * Complex.I) (η 0) (η 1) Ny Nz T₁ W 0 pt.1 pt.2 := by
  simp [stageISignalMatrix_def, Matrix.smul_mul]
/-- Fréchet derivative continuous linear map of `stageIMean Ny Nz T₁ W` at `η₀ : Fin 4 → ℝ`. -/
def stageIMeanDeriv (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ)
    (η₀ : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (((Fin Ny × Fin Nz) × Fin T₁) → ℂ) :=
  let β₀ : ℂ := ↑(η₀ 2) + ↑(η₀ 3) * Complex.I
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
  (p 0).smulRight (fun pt ↦ β₀ * (upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) +
    (p 1).smulRight (fun pt ↦ β₀ * (upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) +
    (p 2).smulRight (fun pt ↦ (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) +
    (p 3).smulRight (fun pt ↦ Complex.I * (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2)
theorem stageIMeanDeriv_def (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ)
    (η₀ : Fin 4 → ℝ) : stageIMeanDeriv Ny Nz T₁ W η₀ =
    let β₀ : ℂ := ↑(η₀ 2) + ↑(η₀ 3) * Complex.I
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
    (p 0).smulRight (fun pt ↦ β₀ * (upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) +
      (p 1).smulRight (fun pt ↦ β₀ * (upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) +
      (p 2).smulRight (fun pt ↦ (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) +
      (p 3).smulRight (fun pt ↦
        Complex.I * (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) := by rfl
@[simp] theorem stageIMeanDeriv_apply (Ny Nz T₁ : ℕ)
    (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ) (η₀ v : Fin 4 → ℝ)
    (pt : (Fin Ny × Fin Nz) × Fin T₁) : stageIMeanDeriv Ny Nz T₁ W η₀ v pt =
    (v 0 : ℂ) * ((↑(η₀ 2) + ↑(η₀ 3) * Complex.I) *
      (upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) + (v 1 : ℂ) * ((↑(η₀ 2) +
      ↑(η₀ 3) * Complex.I) * (upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) + (v 2 : ℂ) *
      (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2 + (v 3 : ℂ) * (Complex.I *
      (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) := by
  simp [stageIMeanDeriv_def, Complex.real_smul]
private theorem hasFDerivAt_upaGramMatrix_entry (Ny Nz : ℕ) (p q : Fin Ny × Fin Nz)
    (η₀ : Fin 4 → ℝ) : HasFDerivAt (fun η : Fin 4 → ℝ ↦ upaGramMatrix (η 0) (η 1) Ny Nz p q)
    (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).smulRight
        (upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz p q)) +
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)).smulRight
        (upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz p q))) η₀ := by
  let p4 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
  let a : ℝ := ((2 * (p.1 : ℝ) - Ny + 1) + (2 * (q.1 : ℝ) - Ny + 1)) * Real.pi / 2
  let b : ℝ := ((2 * (p.2 : ℝ) - Nz + 1) + (2 * (q.2 : ℝ) - Nz + 1)) * Real.pi / 2
  let L := (p4 0).smulRight (Complex.I * (a : ℂ)) + (p4 1).smulRight (Complex.I * (b : ℂ))
  have hEq : (fun η : Fin 4 → ℝ ↦ upaGramMatrix (η 0) (η 1) Ny Nz p q) =
      fun η ↦ Complex.exp (L η) := by
    ext η; simp only [L, p4, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Complex.real_smul, upaGramMatrix_apply, upaResponse_apply,
      steeringVector_apply, ← Complex.exp_add]; congr 1; simp only [a, b]; push_cast; ring
  rw [hEq]; refine L.hasFDerivAt.cexp.congr_fderiv ?_; ext v
  rw [smul_apply, smul_eq_mul, (congrFun hEq η₀).symm]
  simp only [L, p4, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Complex.real_smul, upaGramMatrix_apply, upaGramDerivMu_apply,
    upaGramDerivNu_apply, upaDerivMu_apply, upaDerivNu_apply, upaResponse_apply,
    steeringDeriv_apply, a, b]; push_cast; ring
/-- Exact Fréchet differentiability of the Stage-I mean echo `stageIMean` at every `η₀`. -/
theorem hasFDerivAt_stageIMean (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ)
    (η₀ : Fin 4 → ℝ) :
    HasFDerivAt (stageIMean Ny Nz T₁ W) (stageIMeanDeriv Ny Nz T₁ W η₀) η₀ := by
  let p4 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
  let Lβ : (Fin 4 → ℝ) →L[ℝ] ℂ := (p4 2).smulRight (1 : ℂ) + (p4 3).smulRight Complex.I
  have hβ : HasFDerivAt (fun η : Fin 4 → ℝ ↦ (↑(η 2) + ↑(η 3) * Complex.I : ℂ)) Lβ η₀ := by
    convert Lβ.hasFDerivAt using 1; ext η; simp [Lβ, p4, Complex.real_smul]
  have hpt : ∀ pt : (Fin Ny × Fin Nz) × Fin T₁,
      HasFDerivAt (fun η : Fin 4 → ℝ ↦ stageIMean Ny Nz T₁ W η pt)
        ((ContinuousLinearMap.proj (R := ℝ) pt).comp (stageIMeanDeriv Ny Nz T₁ W η₀)) η₀ := by
    intro pt
    have hq (q : Fin Ny × Fin Nz) : HasFDerivAt
        (fun η : Fin 4 → ℝ ↦ upaGramMatrix (η 0) (η 1) Ny Nz pt.1 q * W q pt.2)
        ((p4 0).smulRight (upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz pt.1 q * W q pt.2) +
          (p4 1).smulRight (upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz pt.1 q * W q pt.2)) η₀ :=
      ((hasFDerivAt_upaGramMatrix_entry Ny Nz pt.1 q η₀).mul_const (W q pt.2)).congr_fderiv
        (by ext v; simp [p4, Complex.real_smul, smul_eq_mul]; ring)
    have hsum : HasFDerivAt (fun η : Fin 4 → ℝ ↦ (upaGramMatrix (η 0) (η 1) Ny Nz * W) pt.1 pt.2)
        ((p4 0).smulRight ((upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2) +
          (p4 1).smulRight ((upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz * W) pt.1 pt.2)) η₀ := by
      simp_rw [Matrix.mul_apply]; refine (HasFDerivAt.fun_sum fun q _ ↦ hq q).congr_fderiv ?_
      ext v; simp [p4, Complex.real_smul, Finset.sum_add_distrib, Finset.mul_sum]
    refine (hβ.mul hsum).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      stageIMeanDeriv_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply, Lβ, p4,
      Complex.real_smul]; ring
  exact (hasFDerivAt_pi.mpr hpt).congr_fderiv (by ext v pt; rfl)
/-- Continuous linear score operator of the Stage-I isotropic proper complex Gaussian model. -/
def stageIScoreOp (σ : ℝ) (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ)
    (η₀ : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2
      (TauCeti.Probability.properComplexGaussianMeasure (stageIMean Ny Nz T₁ W η₀)
        (((σ ^ 2 : ℝ) : ℂ) • 1)) :=
  InformationTheory.properComplexGaussianIsotropicScoreOp σ (stageIMean Ny Nz T₁ W)
    (stageIMeanDeriv Ny Nz T₁ W η₀) η₀
theorem stageIScoreOp_def (σ : ℝ) (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ)
    (η₀ : Fin 4 → ℝ) : stageIScoreOp σ Ny Nz T₁ W η₀ =
    InformationTheory.properComplexGaussianIsotropicScoreOp σ (stageIMean Ny Nz T₁ W)
      (stageIMeanDeriv Ny Nz T₁ W η₀) η₀ := by rfl
/-- Stage-I Gaussian family admits `stageIScoreOp` as its continuous linear score operator. -/
theorem hasLinearScoreOpAt_stageI {σ : ℝ} (hσ : σ ≠ 0) (Ny Nz T₁ : ℕ)
    (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ) (η₀ : Fin 4 → ℝ) :
    InformationTheory.HasLinearScoreOpAt (fun η ↦
      TauCeti.Probability.properComplexGaussianMeasure (stageIMean Ny Nz T₁ W η)
        (((σ ^ 2 : ℝ) : ℂ) • 1)) η₀ (stageIScoreOp σ Ny Nz T₁ W η₀) :=
  InformationTheory.hasLinearScoreOpAt_properComplexGaussian_isotropic hσ
    (hasFDerivAt_stageIMean Ny Nz T₁ W η₀)
/-- Stage-I Fisher information matrix `F_{η_BS^I} : Matrix (Fin 4) (Fin 4) ℝ`. -/
def stageIFIM (σ : ℝ) (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ)
    (η₀ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  InformationTheory.fisherMatrix (stageIScoreOp σ Ny Nz T₁ W η₀)
theorem stageIFIM_def (σ : ℝ) (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ)
    (η₀ : Fin 4 → ℝ) : stageIFIM σ Ny Nz T₁ W η₀ =
    InformationTheory.fisherMatrix (stageIScoreOp σ Ny Nz T₁ W η₀) := by rfl
theorem stageIFIM_isSymm (σ : ℝ) (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ)
    (η₀ : Fin 4 → ℝ) : (stageIFIM σ Ny Nz T₁ W η₀).IsSymm :=
  InformationTheory.isSymm_fisherMatrix _
theorem stageIFIM_posSemidef (σ : ℝ) (Ny Nz T₁ : ℕ) (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ)
    (η₀ : Fin 4 → ℝ) : (stageIFIM σ Ny Nz T₁ W η₀).PosSemidef :=
  InformationTheory.posSemidef_fisherMatrix _
/-- Matrix Cramér–Rao Loewner inequality and total-MSE trace lower bound for Stage I. -/
theorem stageI_cramerRao {σ : ℝ} {Ny Nz T₁ : ℕ}
    {W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ} {η₀ : Fin 4 → ℝ}
    (hpos : (stageIFIM σ Ny Nz T₁ W η₀).PosDef)
    {T : (((Fin Ny × Fin Nz) × Fin T₁) → ℂ) → (Fin 4 → ℝ)}
    (hT : ∀ a : Fin 4, MeasureTheory.MemLp (fun z ↦ T z a) 2
      (TauCeti.Probability.properComplexGaussianMeasure (stageIMean Ny Nz T₁ W η₀)
        (((σ ^ 2 : ℝ) : ℂ) • 1)))
    (hcov : ∀ v w : Fin 4 → ℝ, w ⬝ᵥ v = ∫ z, (w ⬝ᵥ (T z - fun a ↦ ∫ y, T y a
      ∂TauCeti.Probability.properComplexGaussianMeasure (stageIMean Ny Nz T₁ W η₀)
        (((σ ^ 2 : ℝ) : ℂ) • 1))) * (stageIScoreOp σ Ny Nz T₁ W η₀ v) z
      ∂TauCeti.Probability.properComplexGaussianMeasure (stageIMean Ny Nz T₁ W η₀)
        (((σ ^ 2 : ℝ) : ℂ) • 1)) :
    (∀ w : Fin 4 → ℝ, w ⬝ᵥ ((stageIFIM σ Ny Nz T₁ W η₀)⁻¹ *ᵥ w) ≤
      ∫ z, (w ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂TauCeti.Probability.properComplexGaussianMeasure
        (stageIMean Ny Nz T₁ W η₀) (((σ ^ 2 : ℝ) : ℂ) • 1))) ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure (stageIMean Ny Nz T₁ W η₀)
          (((σ ^ 2 : ℝ) : ℂ) • 1)) ∧
    (stageIFIM σ Ny Nz T₁ W η₀)⁻¹.trace ≤
      ∑ i : Fin 4, ∫ z, (T z i - ∫ y, T y i ∂TauCeti.Probability.properComplexGaussianMeasure
        (stageIMean Ny Nz T₁ W η₀) (((σ ^ 2 : ℝ) : ℂ) • 1)) ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure (stageIMean Ny Nz T₁ W η₀)
          (((σ ^ 2 : ℝ) : ℂ) • 1) := by
  have hL (w : Fin 4 → ℝ) := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral
    hpos hT (J := 1) (fun v w' ↦ by simpa using hcov v w') w
  exact ⟨fun w ↦ by simpa [stageIFIM_def] using hL w, by
    simpa [stageIFIM_def, Matrix.trace, dotProduct, Matrix.mulVec, Pi.single_apply] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun i _ ↦ hL (Pi.single i 1)⟩

/-! ### Lemma 1 (`FIM_1`–`FIM_6`, App. A) and Erratum #1 -/

private theorem stageIFIM_entry_formula {σ : ℝ} {Ny Nz T₁ : ℕ} (hT : 0 < T₁)
    (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ) (c₁ c₂ : ℂ)
    (M₁ M₂ : Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ) :
    (2 / σ ^ 2) * (star (fun pt : (Fin Ny × Fin Nz) × Fin T₁ ↦ c₁ * (M₁ * W) pt.1 pt.2) ⬝ᵥ
      fun pt ↦ c₂ * (M₂ * W) pt.1 pt.2).re =
      (2 * (T₁ : ℝ) / σ ^ 2) * (star c₁ * c₂ * (M₂ * sampleCoherence W * M₁ᴴ).trace).re := by
  have hT_ne : (T₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have htr : (M₂ * sampleCoherence W * M₁ᴴ).trace = (T₁ : ℂ)⁻¹ *
      ∑ p : Fin Ny × Fin Nz, ∑ t : Fin T₁, (M₂ * W) p t * star ((M₁ * W) p t) := by
    rw [sampleCoherence_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      ← Matrix.mul_assoc M₂ W, Matrix.mul_assoc (M₂ * W), ← Matrix.conjTranspose_mul M₁ W]; rfl
  have hdot : (star (fun pt : (Fin Ny × Fin Nz) × Fin T₁ ↦ c₁ * (M₁ * W) pt.1 pt.2) ⬝ᵥ
      fun pt ↦ c₂ * (M₂ * W) pt.1 pt.2) =
      star c₁ * c₂ * (T₁ : ℂ) * (M₂ * sampleCoherence W * M₁ᴴ).trace := by
    rw [htr, ← mul_assoc (star c₁ * c₂ * (T₁ : ℂ)), mul_assoc (star c₁ * c₂),
      mul_inv_cancel₀ hT_ne, mul_one, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
        simp [Pi.star_apply, RCLike.star_def]; ring
  rw [hdot, show star c₁ * c₂ * (T₁ : ℂ) * (M₂ * sampleCoherence W * M₁ᴴ).trace =
      ((T₁ : ℝ) : ℂ) * (star c₁ * c₂ * (M₂ * sampleCoherence W * M₁ᴴ).trace) by
      push_cast; ring, Complex.re_ofReal_mul]; ring
private theorem trace_hermitian_conj_quad_im {n : Type*} [Fintype n]
    (A R : Matrix n n ℂ) (hR : R.IsHermitian) : (A * R * Aᴴ).trace.im = 0 := by
  have hH : (A * R * Aᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hR.eq, Matrix.mul_assoc]
  have hst : star (A * R * Aᴴ).trace = (A * R * Aᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  exact Complex.conj_eq_iff_im.mp (by simpa using hst)
private theorem stageIFIM_entry_single {σ : ℝ} {Ny Nz T₁ : ℕ} (hT : 0 < T₁)
    (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ) (η₀ : Fin 4 → ℝ) {i j : Fin 4}
    {c₁ c₂ : ℂ} {M₁ M₂ : Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ}
    (hi : stageIMeanDeriv Ny Nz T₁ W η₀ (Pi.single i 1) = fun pt ↦ c₁ * (M₁ * W) pt.1 pt.2)
    (hj : stageIMeanDeriv Ny Nz T₁ W η₀ (Pi.single j 1) = fun pt ↦ c₂ * (M₂ * W) pt.1 pt.2) :
    stageIFIM σ Ny Nz T₁ W η₀ i j = (2 * (T₁ : ℝ) / σ ^ 2) *
      (star c₁ * c₂ * (M₂ * sampleCoherence W * M₁ᴴ).trace).re := by
  rw [stageIFIM_def, stageIScoreOp_def,
    InformationTheory.fisherMatrix_properComplexGaussianIsotropicScoreOp, hi, hj,
    stageIFIM_entry_formula hT W c₁ c₂ M₁ M₂]
private theorem trace_vecMulVec {n : Type*} [Fintype n] (u v : n → ℂ) :
    (Matrix.vecMulVec u v).trace = u ⬝ᵥ v := rfl
/-- **Lemma 1 (`FIM_1`–`FIM_6`, App. A, with repaired factor `T₁` in `FIM_2`)**: exact closed
formulas for all 16 entries of the Stage-I Fisher information matrix `stageIFIM`. -/
theorem stageIFIM_entries {σ : ℝ} {Ny Nz T₁ : ℕ} (hT : 0 < T₁)
    (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ) (η₀ : Fin 4 → ℝ) :
    let μ₀ := η₀ 0; let ν₀ := η₀ 1; let β₀ : ℂ := ↑(η₀ 2) + ↑(η₀ 3) * Complex.I
    let R := sampleCoherence W; let A := upaGramMatrix μ₀ ν₀ Ny Nz
    let Aμ := upaGramDerivMu μ₀ ν₀ Ny Nz; let Aν := upaGramDerivNu μ₀ ν₀ Ny Nz
    let F := stageIFIM σ Ny Nz T₁ W η₀
    F 0 0 = (2 * ‖β₀‖ ^ 2 * (T₁ : ℝ) / σ ^ 2) * (Aμ * R * Aμᴴ).trace.re ∧
    F 0 1 = (2 * ‖β₀‖ ^ 2 * (T₁ : ℝ) / σ ^ 2) * (Aν * R * Aμᴴ).trace.re ∧
    F 1 0 = (2 * ‖β₀‖ ^ 2 * (T₁ : ℝ) / σ ^ 2) * (Aν * R * Aμᴴ).trace.re ∧
    F 0 2 = (2 * (T₁ : ℝ) / σ ^ 2) * (star β₀ * 1 * (A * R * Aμᴴ).trace).re ∧
    F 0 3 = (2 * (T₁ : ℝ) / σ ^ 2) * (star β₀ * Complex.I * (A * R * Aμᴴ).trace).re ∧
    F 2 0 = (2 * (T₁ : ℝ) / σ ^ 2) * (star β₀ * 1 * (A * R * Aμᴴ).trace).re ∧
    F 3 0 = (2 * (T₁ : ℝ) / σ ^ 2) * (star β₀ * Complex.I * (A * R * Aμᴴ).trace).re ∧
    F 1 1 = (2 * ‖β₀‖ ^ 2 * (T₁ : ℝ) / σ ^ 2) * (Aν * R * Aνᴴ).trace.re ∧
    F 1 2 = (2 * (T₁ : ℝ) / σ ^ 2) * (star β₀ * 1 * (A * R * Aνᴴ).trace).re ∧
    F 1 3 = (2 * (T₁ : ℝ) / σ ^ 2) * (star β₀ * Complex.I * (A * R * Aνᴴ).trace).re ∧
    F 2 1 = (2 * (T₁ : ℝ) / σ ^ 2) * (star β₀ * 1 * (A * R * Aνᴴ).trace).re ∧
    F 3 1 = (2 * (T₁ : ℝ) / σ ^ 2) * (star β₀ * Complex.I * (A * R * Aνᴴ).trace).re ∧
    F 2 2 = (2 * (T₁ : ℝ) / σ ^ 2) * (A * R * Aᴴ).trace.re ∧
    F 3 3 = (2 * (T₁ : ℝ) / σ ^ 2) * (A * R * Aᴴ).trace.re ∧ F 2 3 = 0 ∧ F 3 2 = 0 := by
  intro μ₀ ν₀ β₀ R A Aμ Aν F; let d := stageIMeanDeriv Ny Nz T₁ W η₀
  have hs0 : d (Pi.single 0 1) = fun pt ↦ β₀ * (Aμ * W) pt.1 pt.2 := by
    ext pt; simp [d, β₀, Aμ, μ₀, ν₀]
  have hs1 : d (Pi.single 1 1) = fun pt ↦ β₀ * (Aν * W) pt.1 pt.2 := by
    ext pt; simp [d, β₀, Aν, μ₀, ν₀]
  have hs2 : d (Pi.single 2 1) = fun pt ↦ 1 * (A * W) pt.1 pt.2 := by
    ext pt; simp [d, A, μ₀, ν₀]
  have hs3 : d (Pi.single 3 1) = fun pt ↦ Complex.I * (A * W) pt.1 pt.2 := by
    ext pt; simp [d, A, μ₀, ν₀]
  have hβ : star β₀ * β₀ = ((‖β₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj']; push_cast; rfl
  have hdiag {i j M₁ M₂} (hi : d (Pi.single i 1) = fun pt ↦ β₀ * (M₁ * W) pt.1 pt.2)
      (hj : d (Pi.single j 1) = fun pt ↦ β₀ * (M₂ * W) pt.1 pt.2) :
      F i j = (2 * ‖β₀‖ ^ 2 * (T₁ : ℝ) / σ ^ 2) * (M₂ * R * M₁ᴴ).trace.re := by
    dsimp only [F]; rw [stageIFIM_entry_single (σ := σ) hT W η₀ hi hj, hβ, Complex.re_ofReal_mul]
    ring
  have e := @stageIFIM_entry_single σ Ny Nz T₁ hT W η₀
  have h23 : F 2 3 = 0 := by
    simpa [R, trace_hermitian_conj_quad_im A R (posSemidef_sampleCoherence W).isHermitian]
      using e hs2 hs3
  have hsym := (stageIFIM_isSymm σ Ny Nz T₁ W η₀).apply
  exact ⟨hdiag hs0 hs0, hdiag hs0 hs1, (hsym 0 1).trans (hdiag hs0 hs1), e hs0 hs2, e hs0 hs3,
    (hsym 0 2).trans (e hs0 hs2), (hsym 0 3).trans (e hs0 hs3), hdiag hs1 hs1, e hs1 hs2,
    e hs1 hs3, (hsym 1 2).trans (e hs1 hs2), (hsym 1 3).trans (e hs1 hs3),
    by simpa [R] using e hs2 hs2, by simpa [R] using e hs3 hs3, h23, (hsym 2 3).trans h23⟩
/-- **Erratum #1 compiling disproof**: at `T₁ = 2`, `Ny = 2`, `Nz = 2`, `μ₀ = 0`, `ν₀ = 0`,
`β₀ = 1`, `σ = 1` and single-antenna probing waveform `W`, `stageIFIM ... 0 1 = 4 * π ^ 2`,
refuting the missing-`T₁` expression `(2 * |β|² / σ²) * Re(tr(Ȧ_ν R_w Ȧ_μᴴ)) = 2 * π ^ 2`
in `\eqref{FIM_2}` (L296, App. A L877). -/
theorem erratum_lemma1_fim2_missing_T1 :
    let W : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
      fun p _ ↦ if p = ((0 : Fin 2), (0 : Fin 2)) then 1 else 0
    (sampleCoherence W).PosSemidef ∧ (sampleCoherence W).trace = (1 : ℂ) ∧
    stageIFIM 1 2 2 2 W ![0, 0, 1, 0] 0 1 = 4 * Real.pi ^ 2 ∧
    stageIFIM 1 2 2 2 W ![0, 0, 1, 0] 0 1 ≠
      (2 * ‖(1 : ℂ)‖ ^ 2 / 1 ^ 2) *
        (upaGramDerivNu 0 0 2 2 * sampleCoherence W * (upaGramDerivMu 0 0 2 2)ᴴ).trace.re := by
  intro W; let e0 : Fin 2 × Fin 2 → ℂ := Pi.single ((0 : Fin 2), (0 : Fin 2)) 1
  have hR : sampleCoherence W = Matrix.vecMulVec e0 e0 := by
    ext p q; rw [sampleCoherence_apply, Matrix.vecMulVec_apply]
    simp only [W, e0, Pi.single_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    split_ifs <;> simp
  have htr : (upaGramDerivNu 0 0 2 2 * sampleCoherence W *
      (upaGramDerivMu 0 0 2 2)ᴴ).trace = ((Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [hR, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, trace_vecMulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, e0, Pi.single_apply, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, upaGramDerivNu_apply,
      upaGramDerivMu_apply, upaDerivNu_apply, upaDerivMu_apply, upaResponse_apply,
      steeringVector_zero, steeringDeriv_apply, RCLike.star_def, map_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Fin.isValue]
    norm_num [Fin.val_zero, Fin.val_one]; ring_nf; rw [Complex.I_sq]; ring
  have h01 : stageIFIM 1 2 2 2 W ![0, 0, 1, 0] 0 1 = 4 * Real.pi ^ 2 := by
    have hfim := (stageIFIM_entries (σ := 1) (Ny := 2) (Nz := 2) (by decide : 0 < 2)
      W ![0, 0, 1, 0]).2.1
    rw [show (![0, 0, 1, 0] : Fin 4 → ℝ) 0 = 0 from rfl, show (![0, 0, 1, 0] : Fin 4 → ℝ) 1 = 0
      from rfl, show (![0, 0, 1, 0] : Fin 4 → ℝ) 2 = 1 from rfl,
      show (![0, 0, 1, 0] : Fin 4 → ℝ) 3 = 0 from rfl, htr] at hfim
    rw [hfim, Complex.ofReal_re]; norm_num
  refine ⟨posSemidef_sampleCoherence W, by rw [hR, trace_vecMulVec]; simp [e0], h01, ?_⟩
  rw [h01, htr]; simp only [norm_one, one_pow, mul_one, div_one, Complex.ofReal_re]
  nlinarith [Real.pi_pos]

/-! ### Lemma 2 Application (`DiagonalInverseBound`) -/

/-- **Lemma 2 (`DiagonalInverseBound`)**: for any positive-definite Stage-I Fisher information
matrix, `∑ i, (F i i)⁻¹ ≤ tr(F⁻¹)`, with equality if and only if `F` is diagonal. -/
theorem stageIFIM_trace_inv_lower_bound {σ : ℝ} {Ny Nz T₁ : ℕ}
    {W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ} {η₀ : Fin 4 → ℝ}
    (hpos : (stageIFIM σ Ny Nz T₁ W η₀).PosDef) :
    ∑ i : Fin 4, (stageIFIM σ Ny Nz T₁ W η₀ i i)⁻¹ ≤
        (stageIFIM σ Ny Nz T₁ W η₀)⁻¹.trace ∧
      (∑ i : Fin 4, (stageIFIM σ Ny Nz T₁ W η₀ i i)⁻¹ =
          (stageIFIM σ Ny Nz T₁ W η₀)⁻¹.trace ↔ (stageIFIM σ Ny Nz T₁ W η₀).IsDiag) :=
  ⟨hpos.sum_inv_diag_le_trace_inv, hpos.sum_inv_diag_eq_trace_inv_iff⟩

/-! ### Theorem 1 Positive Diagonalization, DFT Codebook (L331), and Erratum #2 -/

private theorem posDef_diagonal_fin4 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : (Matrix.diagonal ![a, b, c, d]).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> [exact ha; exact hb; exact hc; exact hd]
private theorem fin4_vec_ext {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ} (h0 : a₀ = b₀) (h1 : a₁ = b₁)
    (h2 : a₂ = b₂) (h3 : a₃ = b₃) : (![a₀, a₁, a₂, a₃] : Fin 4 → ℝ) = ![b₀, b₁, b₂, b₃] := by
  rw [h0, h1, h2, h3]
private theorem stageIFIM_diagonal_of_traces {σ : ℝ} {Ny Nz T₁ : ℕ} (hT : 0 < T₁)
    (W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ) (η₀ : Fin 4 → ℝ) (dμ dν dβ : ℝ)
    (hμμ : (upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz * sampleCoherence W *
      (upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz)ᴴ).trace = (dμ : ℂ))
    (hνν : (upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz * sampleCoherence W *
      (upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz)ᴴ).trace = (dν : ℂ))
    (hAA : (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz * sampleCoherence W *
      (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz)ᴴ).trace = (dβ : ℂ))
    (hνμ : (upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz * sampleCoherence W *
      (upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz)ᴴ).trace = 0)
    (hAμ : (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz * sampleCoherence W *
      (upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz)ᴴ).trace = 0)
    (hAν : (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz * sampleCoherence W *
      (upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz)ᴴ).trace = 0) :
    let β₀sq := η₀ 2 ^ 2 + η₀ 3 ^ 2
    stageIFIM σ Ny Nz T₁ W η₀ = Matrix.diagonal ![
      2 * β₀sq * (T₁ : ℝ) * dμ / σ ^ 2, 2 * β₀sq * (T₁ : ℝ) * dν / σ ^ 2,
      2 * (T₁ : ℝ) * dβ / σ ^ 2, 2 * (T₁ : ℝ) * dβ / σ ^ 2] := by
  intro β₀sq
  have hβsq : ‖(↑(η₀ 2) + ↑(η₀ 3) * Complex.I : ℂ)‖ ^ 2 = β₀sq := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [β₀sq, sq]
  obtain ⟨h00, h01, h10, h02, h03, h20, h30, h11, h12, h13, h21, h31, h22, h33, h23, h32⟩ :=
    stageIFIM_entries (σ := σ) hT W η₀
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  all_goals
    first
    | exact h23
    | exact h32
    | (rw [h01, hνμ]; simp)
    | (rw [h10, hνμ]; simp)
    | (rw [h02, hAμ]; simp)
    | (rw [h20, hAμ]; simp)
    | (rw [h03, hAμ]; simp)
    | (rw [h30, hAμ]; simp)
    | (rw [h12, hAν]; simp)
    | (rw [h21, hAν]; simp)
    | (rw [h13, hAν]; simp)
    | (rw [h31, hAν]; simp)
    | (rw [h00, hβsq, hμμ, Complex.ofReal_re]; ring)
    | (rw [h11, hβsq, hνν, Complex.ofReal_re]; ring)
    | (rw [h22, hAA, Complex.ofReal_re]; dsimp; ring)
    | (rw [h33, hAA, Complex.ofReal_re]; dsimp; ring)
private theorem trace_mul_smul_conjTranspose {n : Type*} [Fintype n]
    (c : ℂ) (R₀ M₁ M₂ : Matrix n n ℂ) :
    (M₂ * (c • R₀) * M₁ᴴ).trace = c * (M₁ᴴ * M₂ * R₀).trace := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm (M₂ * R₀) M₁ᴴ, ← Matrix.mul_assoc]
private theorem ulaDerivNormSq_pos {N : ℕ} (hN : 2 ≤ N) : 0 < ulaDerivNormSq N := by
  rw [ulaDerivNormSq_def]; have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have : (0 : ℝ) < N := by linarith
  have := Real.pi_pos; positivity

/-- Spatially white sample coherence matrix `(P_BS / N_BS) • I_{N_BS}`. -/
def whiteCoherence (PBS : ℝ) (Ny Nz : ℕ) :
    Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ :=
  ((PBS / ((Ny * Nz : ℕ) : ℝ) : ℝ) : ℂ) • 1
theorem whiteCoherence_def (PBS : ℝ) (Ny Nz : ℕ) :
    whiteCoherence PBS Ny Nz = ((PBS / ((Ny * Nz : ℕ) : ℝ) : ℝ) : ℂ) • 1 := by rfl
@[simp] theorem whiteCoherence_apply (PBS : ℝ) (Ny Nz : ℕ) (p q : Fin Ny × Fin Nz) :
    whiteCoherence PBS Ny Nz p q =
      if p = q then ((PBS / ((Ny * Nz : ℕ) : ℝ) : ℝ) : ℂ) else 0 := by
  simp [whiteCoherence_def, Matrix.one_apply]
/-- `whiteCoherence` is positive semidefinite for `0 ≤ PBS`. -/
theorem posSemidef_whiteCoherence {PBS : ℝ} (hP : 0 ≤ PBS) (Ny Nz : ℕ) :
    (whiteCoherence PBS Ny Nz).PosSemidef :=
  Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (div_nonneg hP (Nat.cast_nonneg _)))
/-- Trace of `whiteCoherence PBS Ny Nz` equals `PBS` whenever `0 < Ny` and `0 < Nz`. -/
theorem trace_whiteCoherence (PBS : ℝ) {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz) :
    (whiteCoherence PBS Ny Nz).trace = (PBS : ℂ) := by
  have hN : (Ny : ℂ) * (Nz : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hNy.ne') (Nat.cast_ne_zero.mpr hNz.ne')
  simp only [whiteCoherence_def, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    Fintype.card_prod, Fintype.card_fin, Complex.ofReal_div, Complex.ofReal_mul, Nat.cast_mul]
  exact div_mul_cancel₀ _ hN
/-- DFT codebook waveform (L331):
`[W]_p,t = √(P_BS / N_BS) * exp (-I * 2π * t * idx(p) / T₁)`. -/
def dftWaveform (PBS : ℝ) (Ny Nz T₁ : ℕ) : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ :=
  fun p t ↦ ((Real.sqrt (PBS / ((Ny * Nz : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I *
    (((2 * Real.pi * (t : ℝ) * ((finProdFinEquiv p : ℕ) : ℝ) / (T₁ : ℝ) : ℝ) : ℂ)))
theorem dftWaveform_def (PBS : ℝ) (Ny Nz T₁ : ℕ) : dftWaveform PBS Ny Nz T₁ =
    fun (p : Fin Ny × Fin Nz) (t : Fin T₁) ↦ ((Real.sqrt (PBS / ((Ny * Nz : ℕ) : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (((2 * Real.pi * (t : ℝ) *
        ((finProdFinEquiv p : ℕ) : ℝ) / (T₁ : ℝ) : ℝ) : ℂ))) := by rfl
@[simp] theorem dftWaveform_apply (PBS : ℝ) (Ny Nz T₁ : ℕ) (p : Fin Ny × Fin Nz) (t : Fin T₁) :
    dftWaveform PBS Ny Nz T₁ p t = ((Real.sqrt (PBS / ((Ny * Nz : ℕ) : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (((2 * Real.pi * (t : ℝ) *
        ((finProdFinEquiv p : ℕ) : ℝ) / (T₁ : ℝ) : ℝ) : ℂ))) := by rfl
/-- For `0 ≤ PBS`, `0 < Ny`, `0 < Nz`, and `Ny * Nz ≤ T₁`, the DFT codebook realizes
`whiteCoherence PBS Ny Nz`. -/
theorem sampleCoherence_dftWaveform {PBS : ℝ} (hP : 0 ≤ PBS) {Ny Nz T₁ : ℕ}
    (hNy : 0 < Ny) (hNz : 0 < Nz) (hT : Ny * Nz ≤ T₁) :
    sampleCoherence (dftWaveform PBS Ny Nz T₁) = whiteCoherence PBS Ny Nz := by
  have hTpos : 0 < T₁ := lt_of_lt_of_le (Nat.mul_pos hNy hNz) hT
  have hT_ne : (T₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hTpos.ne'
  ext p q; rw [sampleCoherence_apply, whiteCoherence_apply]
  let m : ℕ := (finProdFinEquiv p : ℕ); let n : ℕ := (finProdFinEquiv q : ℕ)
  let ζ : ℂ := Complex.exp (Complex.I *
    (((2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (T₁ : ℝ) : ℝ) : ℂ)))
  have hterm (t : Fin T₁) : dftWaveform PBS Ny Nz T₁ p t * star (dftWaveform PBS Ny Nz T₁ q t) =
      ((PBS / ((Ny * Nz : ℕ) : ℝ) : ℝ) : ℂ) * ζ ^ (t : ℕ) := by
    simp only [dftWaveform_apply, RCLike.star_def, map_mul, map_neg, Complex.conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I, neg_neg]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg hP (Nat.cast_nonneg _)), ← Complex.exp_add,
      ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  by_cases hpq : p = q
  · subst hpq; simp [ζ, m, n]; field_simp [hT_ne]
  · have hmn : m ≠ n := fun h ↦ hpq (finProdFinEquiv.injective (Fin.ext h))
    have hm_lt : m < T₁ := lt_of_lt_of_le (finProdFinEquiv p).isLt hT
    have hn_lt : n < T₁ := lt_of_lt_of_le (finProdFinEquiv q).isLt hT
    have hζ_ne : ζ ≠ 1 := by
      intro h1; dsimp only [ζ] at h1; rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
      have hkC : (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) / (T₁ : ℂ) = (k : ℂ) := mul_right_cancel₀
        (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi : ℂ) * Complex.I ≠ 0) (by
          rw [show (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) / (T₁ : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
            Complex.I * (((2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (T₁ : ℝ) : ℝ) : ℂ))
            by push_cast; ring, hk])
      have hkZ : (n : ℤ) - (m : ℤ) = k * (T₁ : ℤ) := by
        have hkR : (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (T₁ : ℝ) = (k : ℝ) := by exact_mod_cast hkC
        exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hTpos.ne')).mp hkR
      have hk0 : k = 0 := by nlinarith
      subst hk0; simp at hkZ; exact hmn (by omega)
    have hζT : ζ ^ T₁ = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul, show (T₁ : ℂ) * (Complex.I * (((2 * Real.pi *
        (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (T₁ : ℝ) : ℝ) : ℂ))) =
        (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hT_ne], Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne T₁, hζT, ite_eq_right_iff.mpr (fun h ↦ absurd h hpq)]; simp

private theorem whiteCoherence_traces (PBS : ℝ) {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz)
    (μ ν : ℝ) :
    let R := whiteCoherence PBS Ny Nz; let A := upaGramMatrix μ ν Ny Nz
    let Aμ := upaGramDerivMu μ ν Ny Nz; let Aν := upaGramDerivNu μ ν Ny Nz
    (Aμ * R * Aμᴴ).trace = ((2 * PBS * (Nz : ℝ) * ulaDerivNormSq Ny : ℝ) : ℂ) ∧
    (Aν * R * Aνᴴ).trace = ((2 * PBS * (Ny : ℝ) * ulaDerivNormSq Nz : ℝ) : ℂ) ∧
    (A * R * Aᴴ).trace = ((((Ny * Nz : ℕ) : ℝ) * PBS : ℝ) : ℂ) ∧
    (Aν * R * Aμᴴ).trace = 0 ∧ (A * R * Aμᴴ).trace = 0 ∧ (A * R * Aνᴴ).trace = 0 := by
  have hN : (Ny : ℂ) * (Nz : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hNy.ne') (Nat.cast_ne_zero.mpr hNz.ne')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [whiteCoherence_def, trace_mul_smul_conjTranspose,
    Matrix.mul_one]
  · rw [conjTranspose_upaGramDerivMu_mul_self, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, trace_vecMulVec, trace_vecMulVec,
      star_upaResponse_dotProduct_self, star_upaDerivMu_dotProduct_self]
    push_cast; field_simp [hN]; ring
  · rw [conjTranspose_upaGramDerivNu_mul_self, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, trace_vecMulVec, trace_vecMulVec,
      star_upaResponse_dotProduct_self, star_upaDerivNu_dotProduct_self]
    push_cast; field_simp [hN]; ring
  · rw [conjTranspose_upaGramMatrix_mul_self, Matrix.trace_smul, smul_eq_mul, trace_vecMulVec,
      star_upaResponse_dotProduct_self]; push_cast; field_simp [hN]
  · rw [conjTranspose_upaGramDerivMu_mul_upaGramDerivNu, Matrix.trace_smul, trace_vecMulVec,
      star_upaDerivMu_dotProduct_upaDerivNu]; simp
  · rw [conjTranspose_upaGramDerivMu_mul_upaGramMatrix, Matrix.trace_smul, trace_vecMulVec,
      star_upaDerivMu_dotProduct_upaResponse]; simp
  · rw [conjTranspose_upaGramDerivNu_mul_upaGramMatrix, Matrix.trace_smul, trace_vecMulVec,
      star_upaDerivNu_dotProduct_upaResponse]; simp
/-- **Theorem 1 positive diagonalization (App. B L966–971)**: whenever `0 < T₁`, `0 < Ny`,
`0 < Nz`, and `sampleCoherence W = whiteCoherence PBS Ny Nz`, `stageIFIM` is diagonal with exact
diagonal entries matching App. B. -/
theorem stageIFIM_white_eq_diagonal {σ PBS : ℝ} {Ny Nz T₁ : ℕ} (hT : 0 < T₁)
    (hNy : 0 < Ny) (hNz : 0 < Nz) {W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ}
    (hW : sampleCoherence W = whiteCoherence PBS Ny Nz) (η₀ : Fin 4 → ℝ) :
    let β₀sq := η₀ 2 ^ 2 + η₀ 3 ^ 2
    let fμμ := 4 * β₀sq * (T₁ : ℝ) * PBS * (Nz : ℝ) * ulaDerivNormSq Ny / σ ^ 2
    let fνν := 4 * β₀sq * (T₁ : ℝ) * PBS * (Ny : ℝ) * ulaDerivNormSq Nz / σ ^ 2
    let fβ := 2 * (T₁ : ℝ) * ((Ny * Nz : ℕ) : ℝ) * PBS / σ ^ 2
    stageIFIM σ Ny Nz T₁ W η₀ = Matrix.diagonal ![fμμ, fνν, fβ, fβ] := by
  intro β₀sq fμμ fνν fβ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := whiteCoherence_traces PBS hNy hNz (η₀ 0) (η₀ 1)
  rw [stageIFIM_diagonal_of_traces (σ := σ) hT W η₀
    (2 * PBS * (Nz : ℝ) * ulaDerivNormSq Ny) (2 * PBS * (Ny : ℝ) * ulaDerivNormSq Nz)
    (((Ny * Nz : ℕ) : ℝ) * PBS) (hW ▸ h1) (hW ▸ h2) (hW ▸ h3) (hW ▸ h4) (hW ▸ h5) (hW ▸ h6)]
  congr 1; exact fin4_vec_ext (by simp only [fμμ, β₀sq]; ring) (by simp only [fνν, β₀sq]; ring)
    (by simp only [fβ]; ring) (by simp only [fβ]; ring)
/-- Positive definiteness of `stageIFIM` under spatially white probing (`2 ≤ Ny, Nz`, `0 < T₁`,
`0 < PBS`, `σ ≠ 0`, `β₀ ≠ 0`). -/
theorem stageIFIM_white_posDef {σ PBS : ℝ} {Ny Nz T₁ : ℕ} (hT : 0 < T₁)
    (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz) (hP : 0 < PBS) (hσ : σ ≠ 0)
    {W : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ}
    (hW : sampleCoherence W = whiteCoherence PBS Ny Nz) {η₀ : Fin 4 → ℝ}
    (hβ : 0 < η₀ 2 ^ 2 + η₀ 3 ^ 2) : (stageIFIM σ Ny Nz T₁ W η₀).PosDef := by
  rw [stageIFIM_white_eq_diagonal hT (by omega) (by omega) hW η₀]
  have := ulaDerivNormSq_pos hNy; have := ulaDerivNormSq_pos hNz
  have : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have : 0 < Ny * Nz := Nat.mul_pos (by omega) (by omega)
  refine posDef_diagonal_fin4 ?_ ?_ ?_ ?_ <;> positivity
/-- **Erratum #2 intermediate disproof (App. B `\eqref{appendxi2_1}`, L953)**: at
`Ny = 2, Nz = 2, μ = 0, ν = 0`, `Ȧ_μᴴ Ȧ_μ ≠ 2 c_y (a* aᵀ + a aᴴ)`. -/
theorem erratum_appendixB_dotA_mul_self_ne :
    (upaGramDerivMu 0 0 2 2)ᴴ * upaGramDerivMu 0 0 2 2 ≠
      (((2 : ℝ) * ulaDerivNormSq 2 : ℝ) : ℂ) •
        (Matrix.vecMulVec (star (upaResponse 0 0 2 2)) (upaResponse 0 0 2 2) +
          Matrix.vecMulVec (upaResponse 0 0 2 2) (star (upaResponse 0 0 2 2))) := by
  intro heq
  have hentry := congrArg Complex.re
    (congrFun (congrFun heq ((0 : Fin 2), (0 : Fin 2))) ((1 : Fin 2), (0 : Fin 2)))
  have hnorm2 : ulaDerivNormSq 2 = Real.pi ^ 2 / 2 := by rw [ulaDerivNormSq_def]; ring
  simp only [conjTranspose_upaGramDerivMu_mul_self, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, upaDerivMu_apply,
    upaResponse_apply, steeringVector_zero, steeringDeriv_apply, hnorm2, Fin.isValue,
    map_mul, map_one, Complex.conj_I, Complex.conj_ofReal] at hentry
  norm_num [Fin.val_zero, Fin.val_one] at hentry
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hentry
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Directional rank-1 probing waveform aligned with `star (a(μ, ν))` in slot `t = 0`. -/
def dirWaveform (PBS : ℝ) (Ny Nz T₁ : ℕ) (μ ν : ℝ) : Matrix (Fin Ny × Fin Nz) (Fin T₁) ℂ :=
  fun p t ↦ if (t : ℕ) = 0 then
    ((Real.sqrt ((T₁ : ℝ) * PBS / ((Ny * Nz : ℕ) : ℝ)) : ℝ) : ℂ) *
      star (upaResponse μ ν Ny Nz p) else 0
theorem dirWaveform_def (PBS : ℝ) (Ny Nz T₁ : ℕ) (μ ν : ℝ) : dirWaveform PBS Ny Nz T₁ μ ν =
    fun (p : Fin Ny × Fin Nz) (t : Fin T₁) ↦ if (t : ℕ) = 0 then
      ((Real.sqrt ((T₁ : ℝ) * PBS / ((Ny * Nz : ℕ) : ℝ)) : ℝ) : ℂ) *
        star (upaResponse μ ν Ny Nz p) else 0 := by rfl
@[simp] theorem dirWaveform_apply (PBS : ℝ) (Ny Nz T₁ : ℕ) (μ ν : ℝ)
    (p : Fin Ny × Fin Nz) (t : Fin T₁) : dirWaveform PBS Ny Nz T₁ μ ν p t = if (t : ℕ) = 0 then
    ((Real.sqrt ((T₁ : ℝ) * PBS / ((Ny * Nz : ℕ) : ℝ)) : ℝ) : ℂ) *
      star (upaResponse μ ν Ny Nz p) else 0 := by rfl
/-- Exact rank-1 sample coherence of `dirWaveform`. -/
theorem sampleCoherence_dirWaveform {PBS : ℝ} (hP : 0 ≤ PBS) {Ny Nz T₁ : ℕ} (hT : 0 < T₁)
    (μ ν : ℝ) : sampleCoherence (dirWaveform PBS Ny Nz T₁ μ ν) =
    ((PBS / ((Ny * Nz : ℕ) : ℝ) : ℝ) : ℂ) •
      Matrix.vecMulVec (star (upaResponse μ ν Ny Nz)) (upaResponse μ ν Ny Nz) := by
  have hT_ne : (T₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  ext p q; rw [sampleCoherence_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single (⟨0, hT⟩ : Fin T₁)
    (fun t _ ht ↦ by simp [show (t : ℕ) ≠ 0 from fun h ↦ ht (Fin.ext h)]) (by simp)]
  simp only [dirWaveform_apply, ↓reduceIte, RCLike.star_def, map_mul, Complex.conj_ofReal,
    Pi.star_apply, Complex.conj_conj]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) (Nat.cast_nonneg _))]
  push_cast; field_simp [hT_ne]
/-- Trace of `sampleCoherence (dirWaveform ...)` equals `PBS` for `0 < T₁, Ny, Nz`. -/
theorem trace_sampleCoherence_dirWaveform {PBS : ℝ} (hP : 0 ≤ PBS) {Ny Nz T₁ : ℕ}
    (hT : 0 < T₁) (hNy : 0 < Ny) (hNz : 0 < Nz) (μ ν : ℝ) :
    (sampleCoherence (dirWaveform PBS Ny Nz T₁ μ ν)).trace = (PBS : ℂ) := by
  have hN : (Ny : ℂ) * (Nz : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hNy.ne') (Nat.cast_ne_zero.mpr hNz.ne')
  rw [sampleCoherence_dirWaveform hP hT, Matrix.trace_smul, smul_eq_mul, trace_vecMulVec,
    star_upaResponse_dotProduct_self]; push_cast; field_simp [hN]

private theorem trace_vecMulVec_mul_vecMulVec {n : Type*} [Fintype n] (u₁ v₁ u₂ v₂ : n → ℂ) :
    (Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂).trace = (v₁ ⬝ᵥ u₂) * (u₁ ⬝ᵥ v₂) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, Matrix.trace_smul, smul_eq_mul,
    trace_vecMulVec]
private theorem dirCoherence_traces {PBS : ℝ} (hP : 0 ≤ PBS) {Ny Nz T₁ : ℕ} (hT : 0 < T₁)
    (hNy : 0 < Ny) (hNz : 0 < Nz) (μ ν : ℝ) :
    let R := sampleCoherence (dirWaveform PBS Ny Nz T₁ μ ν)
    let A := upaGramMatrix μ ν Ny Nz; let Aμ := upaGramDerivMu μ ν Ny Nz
    let Aν := upaGramDerivNu μ ν Ny Nz
    (Aμ * R * Aμᴴ).trace = ((((Ny * Nz : ℕ) : ℝ) * PBS *
        ((Nz : ℝ) * ulaDerivNormSq Ny) : ℝ) : ℂ) ∧
    (Aν * R * Aμᴴ).trace = 0 ∧ (A * R * Aμᴴ).trace = 0 ∧
    (Aν * R * Aνᴴ).trace = ((((Ny * Nz : ℕ) : ℝ) * PBS *
        ((Ny : ℝ) * ulaDerivNormSq Nz) : ℝ) : ℂ) ∧
    (A * R * Aνᴴ).trace = 0 ∧
    (A * R * Aᴴ).trace = ((((Ny * Nz : ℕ) : ℝ) ^ 2 * PBS : ℝ) : ℂ) := by
  intro R A Aμ Aν
  have hN : (Ny : ℂ) * (Nz : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hNy.ne') (Nat.cast_ne_zero.mpr hNz.ne')
  have haμ := (dotProduct_comm (upaDerivMu μ ν Ny Nz) _).trans
    (star_upaResponse_dotProduct_upaDerivMu μ ν Ny Nz)
  have haν := (dotProduct_comm (upaDerivNu μ ν Ny Nz) _).trans
    (star_upaResponse_dotProduct_upaDerivNu μ ν Ny Nz)
  have haa := (dotProduct_comm (upaResponse μ ν Ny Nz) _).trans
    (star_upaResponse_dotProduct_self μ ν Ny Nz)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [show R = _ from
    sampleCoherence_dirWaveform hP hT μ ν (Ny := Ny) (Nz := Nz), trace_mul_smul_conjTranspose]
  · rw [conjTranspose_upaGramDerivMu_mul_self, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_vecMulVec_mul_vecMulVec,
      trace_vecMulVec_mul_vecMulVec, haa, star_upaResponse_dotProduct_self, haμ]; simp
    field_simp [hN]
  · rw [conjTranspose_upaGramDerivMu_mul_upaGramDerivNu, Matrix.smul_mul, Matrix.trace_smul,
      trace_vecMulVec_mul_vecMulVec, haν]; simp
  · rw [conjTranspose_upaGramDerivMu_mul_upaGramMatrix, Matrix.smul_mul, Matrix.trace_smul,
      trace_vecMulVec_mul_vecMulVec, haa, star_upaDerivMu_dotProduct_upaResponse]; simp
  · rw [conjTranspose_upaGramDerivNu_mul_self, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_vecMulVec_mul_vecMulVec,
      trace_vecMulVec_mul_vecMulVec, haa, star_upaResponse_dotProduct_self, haν]; simp
    field_simp [hN]
  · rw [conjTranspose_upaGramDerivNu_mul_upaGramMatrix, Matrix.smul_mul, Matrix.trace_smul,
      trace_vecMulVec_mul_vecMulVec, haa, star_upaDerivNu_dotProduct_upaResponse]; simp
  · rw [conjTranspose_upaGramMatrix_mul_self, Matrix.smul_mul, Matrix.trace_smul,
      trace_vecMulVec_mul_vecMulVec, haa, star_upaResponse_dotProduct_self, smul_eq_mul]
    push_cast; field_simp [hN]
/-- Diagonal Stage-I FIM formula for `dirWaveform` at the matched direction `(η₀ 0, η₀ 1)`. -/
theorem stageIFIM_dirWaveform_eq_diagonal {σ PBS : ℝ} (hP : 0 ≤ PBS) {Ny Nz T₁ : ℕ}
    (hT : 0 < T₁) (hNy : 0 < Ny) (hNz : 0 < Nz) (η₀ : Fin 4 → ℝ) :
    let β₀sq := η₀ 2 ^ 2 + η₀ 3 ^ 2; let NbsR := ((Ny * Nz : ℕ) : ℝ)
    let fμμ := 2 * β₀sq * (T₁ : ℝ) * NbsR * PBS * (Nz : ℝ) * ulaDerivNormSq Ny / σ ^ 2
    let fνν := 2 * β₀sq * (T₁ : ℝ) * NbsR * PBS * (Ny : ℝ) * ulaDerivNormSq Nz / σ ^ 2
    let fβ := 2 * (T₁ : ℝ) * NbsR ^ 2 * PBS / σ ^ 2
    stageIFIM σ Ny Nz T₁ (dirWaveform PBS Ny Nz T₁ (η₀ 0) (η₀ 1)) η₀ =
      Matrix.diagonal ![fμμ, fνν, fβ, fβ] := by
  intro β₀sq NbsR fμμ fνν fβ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dirCoherence_traces hP hT hNy hNz (η₀ 0) (η₀ 1)
  rw [stageIFIM_diagonal_of_traces hT _ η₀ _ _ _ h1 h4 h6 h2 h3 h5]; congr 1
  exact fin4_vec_ext (by simp only [fμμ, β₀sq, NbsR]; ring)
    (by simp only [fνν, β₀sq, NbsR]; ring) (by simp only [fβ, NbsR]; ring)
    (by simp only [fβ, NbsR]; ring)

private theorem trace_inv_diagonal_fin4 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : (Matrix.diagonal ![a, b, c, d])⁻¹.trace = a⁻¹ + b⁻¹ + c⁻¹ + d⁻¹ := by
  have hsum : ∑ i : Fin 4, (Matrix.diagonal ![a, b, c, d] i i)⁻¹ =
      (Matrix.diagonal ![a, b, c, d])⁻¹.trace := by
    simpa using ((posDef_diagonal_fin4 ha hb hc hd).sum_inv_diag_eq_trace_inv_iff).mpr
      (Matrix.isDiag_diagonal _)
  rw [← hsum, Fin.sum_univ_four]; rfl
private theorem trace_inv_diag_fin4_lt {a b c a' b' c' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (haa : a < a') (hbb : b < b') (hcc : c ≤ c') :
    (Matrix.diagonal ![a', b', c', c'])⁻¹.trace <
      (Matrix.diagonal ![a, b, c, c])⁻¹.trace := by
  rw [trace_inv_diagonal_fin4 (ha.trans haa) (hb.trans hbb) (hc.trans_le hcc) (hc.trans_le hcc),
    trace_inv_diagonal_fin4 ha hb hc hc]
  linarith [inv_strictAnti₀ ha haa, inv_strictAnti₀ hb hbb, inv_anti₀ hc hcc]
private theorem trace_mul_conjTranspose_mul {n : Type*} [Fintype n] (R M : Matrix n n ℂ) :
    (R * (Mᴴ * M)).trace = (M * R * Mᴴ).trace := by
  rw [Matrix.trace_mul_comm R, Matrix.mul_assoc, Matrix.trace_mul_comm Mᴴ]
/-- **Erratum #2 pointwise disproof (Theorem 1 `\eqref{problem1}` and `\eqref{max_min}`)**: for
any `2 ≤ Ny, 2 ≤ Nz, Ny * Nz ≤ T₁, 0 < PBS, σ ≠ 0, β₀ ≠ 0`, `dirWaveform` produces a diagonal
`PosDef` FIM with strictly smaller `tr(CRB)` than `dftWaveform` AND strictly larger worst-case
`min_{E ∈ Eset} Re(tr(R E))` than `whiteCoherence`. -/
theorem erratum_theorem1_directional_beats_white {Ny Nz T₁ : ℕ} {PBS σ : ℝ} {η₀ : Fin 4 → ℝ}
    (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz) (hT : Ny * Nz ≤ T₁) (hP : 0 < PBS) (hσ : σ ≠ 0)
    (hβ : 0 < η₀ 2 ^ 2 + η₀ 3 ^ 2) :
    let W_dir := dirWaveform PBS Ny Nz T₁ (η₀ 0) (η₀ 1); let W_dft := dftWaveform PBS Ny Nz T₁
    let R_dir := sampleCoherence W_dir; let R_white := sampleCoherence W_dft
    let E₁ := (upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz)ᴴ * upaGramDerivMu (η₀ 0) (η₀ 1) Ny Nz
    let E₂ := (upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz)ᴴ * upaGramDerivNu (η₀ 0) (η₀ 1) Ny Nz
    let E₃ := (upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz)ᴴ * upaGramMatrix (η₀ 0) (η₀ 1) Ny Nz
    R_dir.PosSemidef ∧ R_dir.trace = (PBS : ℂ) ∧
    (stageIFIM σ Ny Nz T₁ W_dir η₀).PosDef ∧ (stageIFIM σ Ny Nz T₁ W_dir η₀).IsDiag ∧
    (stageIFIM σ Ny Nz T₁ W_dir η₀)⁻¹.trace < (stageIFIM σ Ny Nz T₁ W_dft η₀)⁻¹.trace ∧
    E₁.PosSemidef ∧ E₂.PosSemidef ∧ E₃.PosSemidef ∧
    min (R_white * E₁).trace.re (min (R_white * E₂).trace.re (R_white * E₃).trace.re) <
      min (R_dir * E₁).trace.re (min (R_dir * E₂).trace.re (R_dir * E₃).trace.re) := by
  intro W_dir W_dft R_dir R_white E₁ E₂ E₃
  have ⟨hNy0, hNz0⟩ : 0 < Ny ∧ 0 < Nz := ⟨by omega, by omega⟩
  have hT0 : 0 < T₁ := lt_of_lt_of_le (Nat.mul_pos hNy0 hNz0) hT
  have hcy := ulaDerivNormSq_pos hNy; have hcz := ulaDerivNormSq_pos hNz
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hN_gt2 : (2 : ℝ) < ((Ny * Nz : ℕ) : ℝ) := by
    have := Nat.mul_le_mul hNy hNz; exact_mod_cast (by omega : 2 < Ny * Nz)
  have hN_gt1 : (1 : ℝ) < ((Ny * Nz : ℕ) : ℝ) := by linarith
  have hW_dft := sampleCoherence_dftWaveform hP.le hNy0 hNz0 hT
  have hF_dir := stageIFIM_dirWaveform_eq_diagonal hP.le hT0 hNy0 hNz0 η₀ (σ := σ)
  have hF_white := stageIFIM_white_eq_diagonal hT0 hNy0 hNz0 hW_dft η₀ (σ := σ)
  let β := η₀ 2 ^ 2 + η₀ 3 ^ 2; let NbsR := ((Ny * Nz : ℕ) : ℝ)
  have hlt_d (c : ℝ) (hc : 0 < c) : 4 * c < 2 * NbsR * c :=
    mul_lt_mul_of_pos_right (by linarith) hc
  have hlt0 : 4 * β * (T₁ : ℝ) * PBS * (Nz : ℝ) * ulaDerivNormSq Ny / σ ^ 2 <
      2 * β * (T₁ : ℝ) * NbsR * PBS * (Nz : ℝ) * ulaDerivNormSq Ny / σ ^ 2 := by
    convert hlt_d _ (by positivity :
      0 < β * (T₁ : ℝ) * PBS * (Nz : ℝ) * ulaDerivNormSq Ny / σ ^ 2) using 1 <;> ring
  have hlt1 : 4 * β * (T₁ : ℝ) * PBS * (Ny : ℝ) * ulaDerivNormSq Nz / σ ^ 2 <
      2 * β * (T₁ : ℝ) * NbsR * PBS * (Ny : ℝ) * ulaDerivNormSq Nz / σ ^ 2 := by
    convert hlt_d _ (by positivity :
      0 < β * (T₁ : ℝ) * PBS * (Ny : ℝ) * ulaDerivNormSq Nz / σ ^ 2) using 1 <;> ring
  have hlt2 : 2 * (T₁ : ℝ) * NbsR * PBS / σ ^ 2 ≤ 2 * (T₁ : ℝ) * NbsR ^ 2 * PBS / σ ^ 2 := by
    convert (mul_lt_mul_of_pos_right hN_gt1 (by positivity :
      0 < 2 * (T₁ : ℝ) * NbsR * PBS / σ ^ 2)).le using 1 <;> ring
  obtain ⟨hw1, hw2, hw3, _⟩ := whiteCoherence_traces PBS hNy0 hNz0 (η₀ 0) (η₀ 1)
  obtain ⟨hd1, _, _, hd2, _, hd3⟩ := dirCoherence_traces hP.le hT0 hNy0 hNz0 (η₀ 0) (η₀ 1)
  have hre_lt {M : Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ} {x y : ℝ}
      (hx : (M * whiteCoherence PBS Ny Nz * Mᴴ).trace = (x : ℂ))
      (hy : (M * sampleCoherence W_dir * Mᴴ).trace = (y : ℂ)) (hxy : x < y) :
      (R_white * (Mᴴ * M)).trace.re < (R_dir * (Mᴴ * M)).trace.re := by
    dsimp only [R_white, R_dir]
    rw [hW_dft, trace_mul_conjTranspose_mul, trace_mul_conjTranspose_mul, hx, hy]; simpa
  have hβ' : 0 < β := hβ
  have hNbs : 0 < NbsR := Nat.cast_pos.mpr (Nat.mul_pos hNy0 hNz0)
  have hpos_dir : (stageIFIM σ Ny Nz T₁ W_dir η₀).PosDef := by
    rw [hF_dir]; refine posDef_diagonal_fin4 ?_ ?_ ?_ ?_ <;> positivity
  have hcrb : (stageIFIM σ Ny Nz T₁ W_dir η₀)⁻¹.trace <
      (stageIFIM σ Ny Nz T₁ W_dft η₀)⁻¹.trace := by
    rw [hF_dir, hF_white]
    exact trace_inv_diag_fin4_lt (by positivity) (by positivity) (by positivity) hlt0 hlt1 hlt2
  exact ⟨posSemidef_sampleCoherence W_dir,
    trace_sampleCoherence_dirWaveform hP.le hT0 hNy0 hNz0 _ _,
    hpos_dir, (by rw [hF_dir]; exact Matrix.isDiag_diagonal _), hcrb,
    Matrix.posSemidef_conjTranspose_mul_self _, Matrix.posSemidef_conjTranspose_mul_self _,
    Matrix.posSemidef_conjTranspose_mul_self _,
    lt_min (lt_of_le_of_lt (min_le_left _ _) (hre_lt hw1 hd1 (by
      convert mul_lt_mul_of_pos_right hN_gt2 (by positivity :
        0 < PBS * (Nz : ℝ) * ulaDerivNormSq Ny) using 1 <;> ring)))
      (lt_min (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (hre_lt hw2 hd2 (by
        convert mul_lt_mul_of_pos_right hN_gt2 (by positivity :
          0 < PBS * (Ny : ℝ) * ulaDerivNormSq Nz) using 1 <;> ring)))
        (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (hre_lt hw3 hd3 (by
          convert mul_lt_mul_of_pos_right hN_gt1 (by positivity :
            0 < NbsR * PBS) using 1 <;> ring))))⟩

/-- Uniform `(μ, ν)`-independent 4-corner probing waveform on a `3 × 3` UPA putting equal
power `PBS / 4` on the four corners `{0, 2} × {0, 2}` in distinct time slots. -/
def cornerWaveform (PBS : ℝ) (T₁ : ℕ) : Matrix (Fin 3 × Fin 3) (Fin T₁) ℂ :=
  fun p t ↦ if p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ (t : ℕ) = (finProdFinEquiv p : ℕ) then
    ((Real.sqrt ((T₁ : ℝ) * PBS / 4) : ℝ) : ℂ) else 0
theorem cornerWaveform_def (PBS : ℝ) (T₁ : ℕ) : cornerWaveform PBS T₁ =
    fun (p : Fin 3 × Fin 3) (t : Fin T₁) ↦
      if p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ (t : ℕ) = (finProdFinEquiv p : ℕ) then
        ((Real.sqrt ((T₁ : ℝ) * PBS / 4) : ℝ) : ℂ) else 0 := by rfl
@[simp] theorem cornerWaveform_apply (PBS : ℝ) (T₁ : ℕ) (p : Fin 3 × Fin 3) (t : Fin T₁) :
    cornerWaveform PBS T₁ p t = if p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ (t : ℕ) = (finProdFinEquiv p : ℕ) then
      ((Real.sqrt ((T₁ : ℝ) * PBS / 4) : ℝ) : ℂ) else 0 := by rfl
/-- Sample coherence of `cornerWaveform PBS T₁` is the `(μ, ν)`-independent diagonal 4-corner
matrix putting `PBS / 4` on `{0, 2} × {0, 2}` whenever `0 ≤ PBS` and `9 ≤ T₁`. -/
theorem sampleCoherence_cornerWaveform {PBS : ℝ} (hP : 0 ≤ PBS) {T₁ : ℕ} (hT : 9 ≤ T₁) :
    sampleCoherence (cornerWaveform PBS T₁) = Matrix.diagonal (fun p : Fin 3 × Fin 3 ↦
      if p.1 ≠ 1 ∧ p.2 ≠ 1 then ((PBS / 4 : ℝ) : ℂ) else 0) := by
  have hTpos : 0 < T₁ := by omega
  have hT_ne : (T₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hTpos.ne'
  ext p q; rw [sampleCoherence_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    by_cases hp : p.1 ≠ 1 ∧ p.2 ≠ 1
    · have hlt : (finProdFinEquiv p : ℕ) < T₁ := lt_of_lt_of_le (finProdFinEquiv p).isLt hT
      rw [Finset.sum_eq_single (⟨(finProdFinEquiv p : ℕ), hlt⟩ : Fin T₁)
        (fun t _ ht ↦ by simp [show (t : ℕ) ≠ (finProdFinEquiv p : ℕ) from
          fun h ↦ ht (Fin.ext h)]) (by simp)]
      simp only [cornerWaveform_apply, hp.1, hp.2, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [Real.mul_self_sqrt (by positivity)]; push_cast; field_simp [hT_ne]
    · rw [Finset.sum_eq_zero fun t _ ↦ by
        simp only [cornerWaveform_apply]; split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hp
        · simp, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq), Finset.sum_eq_zero fun t _ ↦ by
      simp only [cornerWaveform_apply]; split_ifs with h1 h2
      · exfalso; exact hpq (finProdFinEquiv.injective (Fin.ext (h1.2.2.symm.trans h2.2.2)))
      all_goals simp, mul_zero]

private def cornerWeight3 (k : Fin 3) : ℂ := if k = 1 then 0 else 1
private theorem sum_cornerWeight3 (f : Fin 3 → ℂ) :
    ∑ k : Fin 3, cornerWeight3 k * f k = f 0 + f 2 := by simp [Fin.sum_univ_three, cornerWeight3]
private theorem kron_weighted_dot {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w₁ : ι → ℂ) (w₂ : κ → ℂ) (u₁ u₂ : ι → ℂ) (v₁ v₂ : κ → ℂ) :
    star (fun p : ι × κ ↦ u₁ p.1 * v₁ p.2) ⬝ᵥ
        ((fun p : ι × κ ↦ w₁ p.1 * w₂ p.2) * (fun p : ι × κ ↦ u₂ p.1 * v₂ p.2)) =
      (∑ i : ι, w₁ i * star (u₁ i) * u₂ i) * (∑ j : κ, w₂ j * star (v₁ j) * v₂ j) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, Pi.mul_apply, RCLike.star_def,
    map_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
private theorem trace_vecMulVec_diagonal_conjTranspose_vecMulVec {n : Type*} [Fintype n]
    [DecidableEq n] (u₁ v₁ u₂ v₂ d : n → ℂ) :
    (Matrix.vecMulVec u₁ v₁ * Matrix.diagonal d * (Matrix.vecMulVec u₂ v₂)ᴴ).trace =
      (star u₂ ⬝ᵥ u₁) * (star v₂ ⬝ᵥ (d * v₁)) := by
  rw [show Matrix.vecMulVec u₁ v₁ * Matrix.diagonal d = Matrix.vecMulVec u₁ (d * v₁) by
      ext i j; simp only [Matrix.mul_diagonal, Matrix.vecMulVec_apply, Pi.mul_apply]; ring,
    show (Matrix.vecMulVec u₂ v₂)ᴴ = Matrix.vecMulVec (star v₂) (star u₂) by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm],
    Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, Matrix.trace_smul, smul_eq_mul,
    trace_vecMulVec, dotProduct_comm (d * v₁), dotProduct_comm u₁, mul_comm]
private theorem trace_add_vecMulVec_diagonal_conjTranspose_add_vecMulVec {n : Type*} [Fintype n]
    [DecidableEq n] (u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂' d : n → ℂ) :
    ((Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₁' v₁') * Matrix.diagonal d *
        (Matrix.vecMulVec u₂ v₂ + Matrix.vecMulVec u₂' v₂')ᴴ).trace =
      (star u₂ ⬝ᵥ u₁) * (star v₂ ⬝ᵥ (d * v₁)) + (star u₂' ⬝ᵥ u₁) * (star v₂' ⬝ᵥ (d * v₁)) +
      (star u₂ ⬝ᵥ u₁') * (star v₂ ⬝ᵥ (d * v₁')) +
      (star u₂' ⬝ᵥ u₁') * (star v₂' ⬝ᵥ (d * v₁')) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_add, Matrix.trace_add,
    trace_vecMulVec_diagonal_conjTranspose_vecMulVec]; ring
private theorem corner_ula_sums (φ : ℝ) :
    (∑ k : Fin 3, cornerWeight3 k * star (steeringVector φ 3 k) * steeringVector φ 3 k = 2) ∧
    (∑ k : Fin 3, cornerWeight3 k * star (steeringVector φ 3 k) * steeringDeriv φ 3 k = 0) ∧
    (∑ k : Fin 3, cornerWeight3 k * star (steeringDeriv φ 3 k) * steeringVector φ 3 k = 0) ∧
    (∑ k : Fin 3, cornerWeight3 k * star (steeringDeriv φ 3 k) * steeringDeriv φ 3 k =
      ((2 * Real.pi ^ 2 : ℝ) : ℂ)) := by
  have hsc (k : Fin 3) : star (steeringVector φ 3 k) * steeringVector φ 3 k = 1 := by
    change (star (steeringVector φ 3)) k * steeringVector φ 3 k = 1
    rw [star_steeringVector, ← Pi.mul_apply, ← steeringVector_add, neg_add_cancel,
      steeringVector_zero]
  have hsv (k : Fin 3) : star (steeringVector φ 3 k) * steeringDeriv φ 3 k =
      Complex.I * (((2 * (k : ℝ) - 3 + 1) * Real.pi / 2 : ℝ) : ℂ) := by
    rw [steeringDeriv_apply, mul_left_comm, hsc k, mul_one]; push_cast; rfl
  have hvs (k : Fin 3) : star (steeringDeriv φ 3 k) * steeringVector φ 3 k =
      -Complex.I * (((2 * (k : ℝ) - 3 + 1) * Real.pi / 2 : ℝ) : ℂ) := by
    have h := hsc k; simp only [RCLike.star_def] at h
    simp only [steeringDeriv_apply, RCLike.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
      mul_assoc, h, mul_one]; push_cast; rfl
  have hsd (k : Fin 3) : star (steeringDeriv φ 3 k) * steeringDeriv φ 3 k =
      (((2 * (k : ℝ) - 3 + 1) * Real.pi / 2 : ℝ) : ℂ) ^ 2 := by
    have h := hsc k; simp only [RCLike.star_def] at h
    simp only [steeringDeriv_apply, RCLike.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    calc _ = (-Complex.I * Complex.I) * (↑((2 * (k : ℝ) - 3 + 1) * Real.pi / 2)) ^ 2 *
            ((starRingEnd ℂ) (steeringVector φ 3 k) * steeringVector φ 3 k) := by push_cast; ring
      _ = _ := by rw [h, neg_mul, Complex.I_mul_I, neg_neg, one_mul, mul_one]
  simp only [mul_assoc, sum_cornerWeight3, hsc, hsv, hvs, hsd]
  exact ⟨by norm_num, by norm_num; ring, by norm_num; ring, by norm_num; ring⟩
/-- Diagonal Stage-I FIM for the `(μ, ν)`-independent 4-corner waveform `cornerWaveform 4 9`
at every `(μ, ν) ∈ ℝ²`. -/
theorem stageIFIM_cornerWaveform_eq_diagonal (μ ν : ℝ) :
    stageIFIM 1 3 3 9 (cornerWaveform 4 9) ![μ, ν, 1, 0] =
      Matrix.diagonal ![1080 * Real.pi ^ 2, 1080 * Real.pi ^ 2, 648, 648] := by
  let d : Fin 3 × Fin 3 → ℂ := fun p ↦ cornerWeight3 p.1 * cornerWeight3 p.2
  have hW : sampleCoherence (cornerWaveform 4 9) = Matrix.diagonal d := by
    rw [sampleCoherence_cornerWaveform (by norm_num) (by decide)]; congr 1; ext p
    by_cases h1 : p.1 = 1 <;> by_cases h2 : p.2 = 1 <;> simp [d, cornerWeight3, h1, h2]
  have haa : star (upaResponse μ ν 3 3) ⬝ᵥ upaResponse μ ν 3 3 = 9 := by
    simpa using star_upaResponse_dotProduct_self μ ν 3 3
  have haμaμ : star (upaDerivMu μ ν 3 3) ⬝ᵥ upaDerivMu μ ν 3 3 = ((6 * Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [star_upaDerivMu_dotProduct_self, ulaDerivNormSq_def]; congr 1; norm_num; ring
  have haνaν : star (upaDerivNu μ ν 3 3) ⬝ᵥ upaDerivNu μ ν 3 3 = ((6 * Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [star_upaDerivNu_dotProduct_self, ulaDerivNormSq_def]; congr 1; norm_num; ring
  obtain ⟨hy0, hy1, hy2, hy3⟩ := corner_ula_sums μ
  obtain ⟨hz0, hz1, hz2, hz3⟩ := corner_ula_sums ν
  have hd_aa : star (upaResponse μ ν 3 3) ⬝ᵥ (d * upaResponse μ ν 3 3) = 4 := by
    rw [upaResponse_def, kron_weighted_dot, hy0, hz0]; norm_num
  have hd_aμa : star (upaDerivMu μ ν 3 3) ⬝ᵥ (d * upaResponse μ ν 3 3) = 0 := by
    rw [upaDerivMu_def, upaResponse_def, kron_weighted_dot, hy2, zero_mul]
  have hd_aνa : star (upaDerivNu μ ν 3 3) ⬝ᵥ (d * upaResponse μ ν 3 3) = 0 := by
    rw [upaDerivNu_def, upaResponse_def, kron_weighted_dot, hy0, hz2, mul_zero]
  have hd_aμaν : star (upaDerivMu μ ν 3 3) ⬝ᵥ (d * upaDerivNu μ ν 3 3) = 0 := by
    rw [upaDerivMu_def, upaDerivNu_def, kron_weighted_dot, hy2, zero_mul]
  have hd_aμaμ : star (upaDerivMu μ ν 3 3) ⬝ᵥ (d * upaDerivMu μ ν 3 3) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [upaDerivMu_def, kron_weighted_dot, hy3, hz0]; push_cast; ring
  have hd_aνaν : star (upaDerivNu μ ν 3 3) ⬝ᵥ (d * upaDerivNu μ ν 3 3) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [upaDerivNu_def, kron_weighted_dot, hy0, hz3]; push_cast; ring
  rw [stageIFIM_diagonal_of_traces (σ := 1) (by decide : 0 < 9) (cornerWaveform 4 9)
    ![μ, ν, 1, 0] (60 * Real.pi ^ 2) (60 * Real.pi ^ 2) 36
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hW, upaGramDerivMu_def,
      trace_add_vecMulVec_diagonal_conjTranspose_add_vecMulVec, haμaμ, hd_aa, haa, hd_aμaμ,
      star_upaResponse_dotProduct_upaDerivMu, star_upaDerivMu_dotProduct_upaResponse]
        push_cast; ring)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hW, upaGramDerivNu_def,
      trace_add_vecMulVec_diagonal_conjTranspose_add_vecMulVec, haνaν, hd_aa, haa, hd_aνaν,
      star_upaResponse_dotProduct_upaDerivNu, star_upaDerivNu_dotProduct_upaResponse]
        push_cast; ring)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hW, upaGramMatrix_def,
      trace_vecMulVec_diagonal_conjTranspose_vecMulVec, haa, hd_aa]; norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hW, upaGramDerivNu_def,
      upaGramDerivMu_def, trace_add_vecMulVec_diagonal_conjTranspose_add_vecMulVec,
      star_upaDerivMu_dotProduct_upaDerivNu, star_upaResponse_dotProduct_upaDerivNu,
      star_upaDerivMu_dotProduct_upaResponse, hd_aμaν, zero_mul, mul_zero, add_zero])
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hW, upaGramMatrix_def,
      upaGramDerivMu_def, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.trace_add,
      trace_vecMulVec_diagonal_conjTranspose_vecMulVec, star_upaDerivMu_dotProduct_upaResponse,
      hd_aμa, zero_mul, mul_zero, add_zero])
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hW, upaGramMatrix_def,
      upaGramDerivNu_def, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.trace_add,
      trace_vecMulVec_diagonal_conjTranspose_vecMulVec, star_upaDerivNu_dotProduct_upaResponse,
      hd_aνa, zero_mul, mul_zero, add_zero])]
  congr 1; exact fin4_vec_ext (by norm_num; ring) (by norm_num; ring) (by norm_num) (by norm_num)
/-- **Erratum #2 uniform `(μ, ν)`-independent disproof (Theorem 1 `\eqref{problem1}`)**: the
target-independent 4-corner waveform `cornerWaveform 4 9` satisfies `PosSemidef` and `tr(R) = 4`,
makes `stageIFIM` diagonal and `PosDef`, and strictly beats `dftWaveform 4 3 3 9` in `tr(CRB)`
for EVERY target direction `(μ, ν) : ℝ × ℝ`. -/
theorem erratum_theorem1_uniform_corner_beats_white :
    let W_corner := cornerWaveform 4 9
    (sampleCoherence W_corner).PosSemidef ∧ (sampleCoherence W_corner).trace = (4 : ℂ) ∧
    ∀ μ ν : ℝ,
      (stageIFIM 1 3 3 9 W_corner ![μ, ν, 1, 0]).PosDef ∧
      (stageIFIM 1 3 3 9 W_corner ![μ, ν, 1, 0]).IsDiag ∧
      (stageIFIM 1 3 3 9 W_corner ![μ, ν, 1, 0])⁻¹.trace <
        (stageIFIM 1 3 3 9 (dftWaveform 4 3 3 9) ![μ, ν, 1, 0])⁻¹.trace := by
  intro W_corner
  have hR_eq := sampleCoherence_cornerWaveform (by norm_num : (0 : ℝ) ≤ 4) (by decide : 9 ≤ 9)
  refine ⟨posSemidef_sampleCoherence W_corner, by
    rw [hR_eq, Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]; norm_num, fun μ ν ↦ ?_⟩
  have hF_corner := stageIFIM_cornerWaveform_eq_diagonal μ ν
  have hW_dft := sampleCoherence_dftWaveform (by norm_num : (0 : ℝ) ≤ 4) (by decide : 0 < 3)
    (by decide : 0 < 3) (by decide : 3 * 3 ≤ 9)
  have hnorm3 : ulaDerivNormSq 3 = 2 * Real.pi ^ 2 := by rw [ulaDerivNormSq_def]; ring
  have hF_white' : stageIFIM 1 3 3 9 (dftWaveform 4 3 3 9) ![μ, ν, 1, 0] =
      Matrix.diagonal ![864 * Real.pi ^ 2, 864 * Real.pi ^ 2, 648, 648] := by
    rw [stageIFIM_white_eq_diagonal (σ := 1) (PBS := 4) (by decide) (by decide) (by decide)
      hW_dft ![μ, ν, 1, 0]]
    congr 1; exact fin4_vec_ext (by simp only [hnorm3]; norm_num; ring)
      (by simp only [hnorm3]; norm_num; ring) (by norm_num) (by norm_num)
  have hpos_corner : (stageIFIM 1 3 3 9 W_corner ![μ, ν, 1, 0]).PosDef := by
    rw [hF_corner]
    refine posDef_diagonal_fin4 ?_ ?_ ?_ ?_ <;> positivity
  have hdiag_corner : (stageIFIM 1 3 3 9 W_corner ![μ, ν, 1, 0]).IsDiag := by
    rw [hF_corner]; exact Matrix.isDiag_diagonal _
  have hcrb_corner : (stageIFIM 1 3 3 9 W_corner ![μ, ν, 1, 0])⁻¹.trace <
      (stageIFIM 1 3 3 9 (dftWaveform 4 3 3 9) ![μ, ν, 1, 0])⁻¹.trace := by
    rw [hF_corner, hF_white']
    exact trace_inv_diag_fin4_lt (by positivity) (by positivity) (by positivity)
      (by nlinarith [sq_pos_of_pos Real.pi_pos]) (by nlinarith [sq_pos_of_pos Real.pi_pos]) le_rfl
  exact ⟨hpos_corner, hdiag_corner, hcrb_corner⟩

end Papers.arxiv_2310_15574
