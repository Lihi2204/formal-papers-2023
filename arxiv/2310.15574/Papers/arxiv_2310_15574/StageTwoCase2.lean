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

public import PaperLib.InformationTheory.FisherInformation.Multivariate.ProperComplexGaussian
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2310_15574.StageTwoIRS

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Stage-II Case-2 Model, FIM, and Universal CRB Refutation (`arXiv:2310.15574v2`)

Formalizes Section IV.3 (`arXiv:2310.15574v2`, Eqs. `600–621`) under standard Lean axioms:
6-parameter Case-2 stacked mean vector, Fréchet differentiability, Slepian–Bangs linear score,
closed-form Case-2 FIM entries, constant-beam rank `≤ 2` singularity, universal rank `≤ 4`
CRB refutation for arbitrary multi-beam schedules (`caseIIFIM_universal_singular`), and a
standing-hypothesis multi-beam non-vacuity witness (`caseII_nonvacuity_and_singularity_witness`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_15574

open InformationTheory TauCeti.Probability
open ContinuousLinearMap (proj)
open scoped InnerProductSpace Matrix

/-! ## Section IV.3: Case-2 Statistical Model and Fisher Information Matrix (`600–621`) -/

section Case2

/-- Stage-II Case-2 stacked mean vector `û_{IRS}^{II}(η) = α̃ b W_{IRS}^T q` on
`η = ![μ_{I2T}^D, ν_{I2T}^D, μ_{B2T}^D, ν_{B2T}^D, Re α̃, Im α̃]` from Eq. `(608)`. -/
def caseIIMean (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η : Fin 6 → ℝ) : Fin T₂ → ℂ :=
  fun t ↦ ((η 4 : ℂ) + (η 5 : ℂ) * Complex.I) *
    (star (upaResponse μI νI NBSy NBSz) ⬝ᵥ upaResponse (η 2) (η 3) NBSy NBSz) *
    (upaResponse (μA + η 0) (νA + η 1) Nry Nrz ⬝ᵥ wIRS t)

theorem caseIIMean_def (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) : caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS =
      fun η t ↦ ((η 4 : ℂ) + (η 5 : ℂ) * Complex.I) *
        (star (upaResponse μI νI NBSy NBSz) ⬝ᵥ upaResponse (η 2) (η 3) NBSy NBSz) *
        (upaResponse (μA + η 0) (νA + η 1) Nry Nrz ⬝ᵥ wIRS t) := by rfl

@[simp] theorem caseIIMean_apply (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η : Fin 6 → ℝ) (t : Fin T₂) :
    caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η t =
      ((η 4 : ℂ) + (η 5 : ℂ) * Complex.I) *
        (star (upaResponse μI νI NBSy NBSz) ⬝ᵥ upaResponse (η 2) (η 3) NBSy NBSz) *
        (upaResponse (μA + η 0) (νA + η 1) Nry Nrz ⬝ᵥ wIRS t) := by rfl

/-- Partial sensitivity vectors `∂û_{IRS}^{II} / ∂η_k` (`k : Fin 6`) from Eqs. `(614)–(616)`. -/
def caseIIPartial (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η : Fin 6 → ℝ) (k : Fin 6) (t : Fin T₂) : ℂ :=
  let αt : ℂ := (η 4 : ℂ) + (η 5 : ℂ) * Complex.I
  let a := star (upaResponse μI νI NBSy NBSz)
  let b := a ⬝ᵥ upaResponse (η 2) (η 3) NBSy NBSz
  let bμ := a ⬝ᵥ upaDerivMu (η 2) (η 3) NBSy NBSz
  let bν := a ⬝ᵥ upaDerivNu (η 2) (η 3) NBSy NBSz
  let q := upaResponse (μA + η 0) (νA + η 1) Nry Nrz
  match k with
  | 0 => αt * b * (upaDerivMu (μA + η 0) (νA + η 1) Nry Nrz ⬝ᵥ wIRS t)
  | 1 => αt * b * (upaDerivNu (μA + η 0) (νA + η 1) Nry Nrz ⬝ᵥ wIRS t)
  | 2 => αt * bμ * (q ⬝ᵥ wIRS t)
  | 3 => αt * bν * (q ⬝ᵥ wIRS t)
  | 4 => b * (q ⬝ᵥ wIRS t)
  | 5 => Complex.I * b * (q ⬝ᵥ wIRS t)

/-- Fréchet derivative of `caseIIMean` at `η : Fin 6 → ℝ`, matching Eqs. `(614)–(616)`. -/
def caseIIMeanDeriv (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η : Fin 6 → ℝ) : (Fin 6 → ℝ) →L[ℝ] (Fin T₂ → ℂ) :=
  ∑ k : Fin 6, (proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).smulRight
    (caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η k)

theorem caseIIMeanDeriv_def (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η : Fin 6 → ℝ) :
    caseIIMeanDeriv Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η = ∑ k : Fin 6,
      (proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).smulRight
        (caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η k) := by rfl

/-- Componentwise evaluation of `caseIIMeanDeriv` on `v : Fin 6 → ℝ`. -/
theorem caseIIMeanDeriv_apply (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η v : Fin 6 → ℝ) (t : Fin T₂) :
    caseIIMeanDeriv Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η v t =
      ((η 4 : ℂ) + (η 5 : ℂ) * Complex.I) *
        (star (upaResponse μI νI NBSy NBSz) ⬝ᵥ upaResponse (η 2) (η 3) NBSy NBSz) *
        ((v 0 : ℂ) * (upaDerivMu (μA + η 0) (νA + η 1) Nry Nrz ⬝ᵥ wIRS t) +
         (v 1 : ℂ) * (upaDerivNu (μA + η 0) (νA + η 1) Nry Nrz ⬝ᵥ wIRS t)) +
      ((η 4 : ℂ) + (η 5 : ℂ) * Complex.I) *
        ((v 2 : ℂ) * (star (upaResponse μI νI NBSy NBSz) ⬝ᵥ upaDerivMu (η 2) (η 3) NBSy NBSz) +
         (v 3 : ℂ) * (star (upaResponse μI νI NBSy NBSz) ⬝ᵥ upaDerivNu (η 2) (η 3) NBSy NBSz)) *
        (upaResponse (μA + η 0) (νA + η 1) Nry Nrz ⬝ᵥ wIRS t) +
      ((v 4 : ℂ) + (v 5 : ℂ) * Complex.I) *
        (star (upaResponse μI νI NBSy NBSz) ⬝ᵥ upaResponse (η 2) (η 3) NBSy NBSz) *
        (upaResponse (μA + η 0) (νA + η 1) Nry Nrz ⬝ᵥ wIRS t) := by
  rw [caseIIMeanDeriv_def, Fin.sum_univ_six]
  simp only [add_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Complex.real_smul, caseIIPartial]; ring

private lemma upaDerivMu_dot_add (μ₁ ν₁ μ₂ ν₂ : ℝ) (Ny Nz : ℕ) (w : Fin Ny × Fin Nz → ℂ) :
    upaDerivMu μ₂ ν₂ Ny Nz ⬝ᵥ (upaResponse μ₁ ν₁ Ny Nz * w) =
      upaDerivMu (μ₁ + μ₂) (ν₁ + ν₂) Ny Nz ⬝ᵥ w := by
  simp only [dotProduct, Pi.mul_apply, upaDerivMu_apply, upaResponse_apply, steeringDeriv_apply,
    congrFun (steeringVector_add μ₁ μ₂ Ny), congrFun (steeringVector_add ν₁ ν₂ Nz)]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma upaDerivNu_dot_add (μ₁ ν₁ μ₂ ν₂ : ℝ) (Ny Nz : ℕ) (w : Fin Ny × Fin Nz → ℂ) :
    upaDerivNu μ₂ ν₂ Ny Nz ⬝ᵥ (upaResponse μ₁ ν₁ Ny Nz * w) =
      upaDerivNu (μ₁ + μ₂) (ν₁ + ν₂) Ny Nz ⬝ᵥ w := by
  simp only [dotProduct, Pi.mul_apply, upaDerivNu_apply, upaResponse_apply, steeringDeriv_apply,
    congrFun (steeringVector_add μ₁ μ₂ Ny), congrFun (steeringVector_add ν₁ ν₂ Nz)]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fréchet differentiability of the Stage-II Case-2 mean map `caseIIMean`. -/
theorem hasFDerivAt_caseIIMean (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 6 → ℝ) :
    HasFDerivAt (caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS)
      (caseIIMeanDeriv Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀) η₀ := by
  let Lα : (Fin 6 → ℝ) →L[ℝ] ℂ := ((proj (R := ℝ) (4 : Fin 6)).smulRight (1 : ℂ)) +
    ((proj (R := ℝ) (5 : Fin 6)).smulRight Complex.I)
  have hα : HasFDerivAt (fun η : Fin 6 → ℝ ↦ (η 4 : ℂ) + (η 5 : ℂ) * Complex.I) Lα η₀ := by
    convert Lα.hasFDerivAt using 1; ext η; simp [Lα, Complex.real_smul]
  have hb := (hasFDerivAt_upaResponse_dot (2 : Fin 6) 3 NBSy NBSz
    (star (upaResponse μI νI NBSy NBSz)) η₀).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun η ↦ dotProduct_comm _ _)
  have hpt (t : Fin T₂) :
      HasFDerivAt (fun η : Fin 6 → ℝ ↦ caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η t)
        ((proj (R := ℝ) t).comp (caseIIMeanDeriv Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀))
        η₀ := by
    have hq : HasFDerivAt
        (fun η : Fin 6 → ℝ ↦ upaResponse (μA + η 0) (νA + η 1) Nry Nrz ⬝ᵥ wIRS t)
        (((proj (R := ℝ) (0 : Fin 6)).smulRight
            (upaDerivMu (η₀ 0) (η₀ 1) Nry Nrz ⬝ᵥ (upaResponse μA νA Nry Nrz * wIRS t))) +
          ((proj (R := ℝ) (1 : Fin 6)).smulRight
            (upaDerivNu (η₀ 0) (η₀ 1) Nry Nrz ⬝ᵥ (upaResponse μA νA Nry Nrz * wIRS t)))) η₀ :=
      (hasFDerivAt_upaResponse_dot (0 : Fin 6) 1 Nry Nrz (upaResponse μA νA Nry Nrz * wIRS t)
        η₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦ by
          dsimp only; rw [← upaResponse_hadamard]
          simp only [dotProduct, Pi.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    refine ((hα.mul hb).mul hq).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, Complex.real_smul,
      Pi.mul_apply, Lα, caseIIMeanDeriv_apply, upaDerivMu_dot_add, upaDerivNu_dot_add,
      dotProduct_comm _ (star (upaResponse μI νI NBSy NBSz))]; ring
  exact (hasFDerivAt_pi.mpr hpt).congr_fderiv (by ext v t; rfl)

/-- Continuous linear score operator for the Stage-II Case-2 Gaussian model. -/
def caseIIScoreOp (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 6 → ℝ) :
    (Fin 6 → ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 (properComplexGaussianMeasure
      (caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀)
      ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1)) :=
  (properComplexGaussianMeasure_effVar_eq (caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀)
      NBSy NBSz σ) ▸ properComplexGaussianIsotropicScoreOp (Real.sqrt ((NBSy * NBSz : ℕ) : ℝ) * σ)
    (caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS)
    (caseIIMeanDeriv Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀) η₀

theorem caseIIScoreOp_def (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 6 → ℝ) :
    caseIIScoreOp Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀ =
      (properComplexGaussianMeasure_effVar_eq (caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀)
          NBSy NBSz σ) ▸ properComplexGaussianIsotropicScoreOp
        (Real.sqrt ((NBSy * NBSz : ℕ) : ℝ) * σ) (caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS)
        (caseIIMeanDeriv Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀) η₀ := by rfl

/-- Slepian–Bangs score validity for the Stage-II Case-2 Gaussian law. -/
theorem hasLinearScoreOpAt_caseII (Nry Nrz : ℕ) {NBSy NBSz : ℕ} (T₂ : ℕ)
    (hNBSy : 0 < NBSy) (hNBSz : 0 < NBSz) (μA νA μI νI : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 6 → ℝ) :
    HasLinearScoreOpAt (fun η ↦ properComplexGaussianMeasure
        (caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η)
        ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1))
      η₀ (caseIIScoreOp Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀) :=
  hasLinearScoreOpAt_properComplexGaussian_cov_eq hNBSy hNBSz hσ
    (hasFDerivAt_caseIIMean Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀)

/-- Fisher information matrix `F̂_{η_{IRS}^{II}}` for the Stage-II Case-2 model. -/
def caseIIFIM (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fisherMatrix (caseIIScoreOp Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀)

theorem caseIIFIM_def (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 6 → ℝ) :
    caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀ =
      fisherMatrix (caseIIScoreOp Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀) := by rfl

private lemma caseIIFIM_entry_raw (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 6 → ℝ) (i j : Fin 6) :
    caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀ i j =
      (2 / (((NBSy * NBSz : ℕ) : ℝ) * σ ^ 2)) *
        (star (caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ i) ⬝ᵥ
          caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ j).re := by
  rw [caseIIFIM_def, caseIIScoreOp_def, fisherMatrix_measure_eq,
    fisherMatrix_properComplexGaussianIsotropicScoreOp, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcol (k : Fin 6) : caseIIMeanDeriv Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀
      (Pi.single k 1) = caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ k := by
    ext t; rw [caseIIMeanDeriv_apply]; fin_cases k <;> simp [caseIIPartial]
  rw [hcol i, hcol j]

/-- Exact Stage-II Case-2 FIM entry formulas matching Eqs. `(614)–(619)`. -/
theorem caseIIFIM_entries (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 6 → ℝ) (i j : Fin 6) :
    let αt : ℂ := (η₀ 4 : ℂ) + (η₀ 5 : ℂ) * Complex.I
    let b : ℂ := star (upaResponse μI νI NBSy NBSz) ⬝ᵥ upaResponse (η₀ 2) (η₀ 3) NBSy NBSz
    let bμ : ℂ := star (upaResponse μI νI NBSy NBSz) ⬝ᵥ upaDerivMu (η₀ 2) (η₀ 3) NBSy NBSz
    let bν : ℂ := star (upaResponse μI νI NBSy NBSz) ⬝ᵥ upaDerivNu (η₀ 2) (η₀ 3) NBSy NBSz
    let partials : Fin 6 → Fin T₂ → ℂ := fun k t ↦ match k with
      | 0 => αt * b * (upaDerivMu (μA + η₀ 0) (νA + η₀ 1) Nry Nrz ⬝ᵥ wIRS t)
      | 1 => αt * b * (upaDerivNu (μA + η₀ 0) (νA + η₀ 1) Nry Nrz ⬝ᵥ wIRS t)
      | 2 => αt * bμ * (upaResponse (μA + η₀ 0) (νA + η₀ 1) Nry Nrz ⬝ᵥ wIRS t)
      | 3 => αt * bν * (upaResponse (μA + η₀ 0) (νA + η₀ 1) Nry Nrz ⬝ᵥ wIRS t)
      | 4 => b * (upaResponse (μA + η₀ 0) (νA + η₀ 1) Nry Nrz ⬝ᵥ wIRS t)
      | 5 => Complex.I * b * (upaResponse (μA + η₀ 0) (νA + η₀ 1) Nry Nrz ⬝ᵥ wIRS t)
    caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀ i j =
      (2 / (((NBSy * NBSz : ℕ) : ℝ) * σ ^ 2)) * (star (partials i) ⬝ᵥ partials j).re := by
  intro αt b bμ bν partials
  have hp (k) : caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ k = partials k := by
    ext t; fin_cases k <;> rfl
  rw [caseIIFIM_entry_raw, hp i, hp j]

/-- Case-2 rank-deficiency under a constant IRS beam `wIRS t = w₀` (Section IV-B `L621`):
the `6 × 6` FIM has rank at most `2`, determinant `0`, and is not positive definite. Compare
`caseIIFIM_universal_singular` for arbitrary multi-beam schedules `wIRS`. -/
theorem caseIIFIM_const_singular (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI σ : ℝ)
    (w₀ : Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 6 → ℝ) :
    (caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ (fun _ ↦ w₀) η₀).rank ≤ 2 ∧
    (caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ (fun _ ↦ w₀) η₀).det = 0 ∧
    ¬ (caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ (fun _ ↦ w₀) η₀).PosDef := by
  let F := caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ (fun _ ↦ w₀) η₀
  let γ : ℝ := (2 / (((NBSy * NBSz : ℕ) : ℝ) * σ ^ 2)) * (T₂ : ℝ)
  let z := fun k ↦ caseIIPartial Nry Nrz NBSy NBSz 1 μA νA μI νI (fun _ ↦ w₀) η₀ k 0
  have hF_entry (i j : Fin 6) : F i j = γ * (star (z i) * z j).re := by
    dsimp only [F]; rw [caseIIFIM_entry_raw]
    have hz (k : Fin 6) : caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI (fun _ ↦ w₀) η₀ k =
        fun _ ↦ z k := by ext t; fin_cases k <;> rfl
    rw [hz i, hz j, dotProduct_star_const_vec]; simp only [γ]; ring
  have hrank : F.rank ≤ 2 := rank_le_two_of_const_star_mul γ z F hF_entry
  have hdet : F.det = 0 := by
    by_contra hnz; have h6 := Matrix.rank_of_det_ne_zero hnz; rw [Fintype.card_fin] at h6; omega
  exact ⟨hrank, hdet, fun hpos ↦ ne_of_gt hpos.det_pos hdet⟩

/-- **Case-2 universal CRB refutation (`TeX L619–621`)**: for every array dimension, beam count
`T₂`, multi-beam schedule `wIRS`, and 6-parameter vector `η₀`, partials `2..5` lie in the
2-dimensional real span of `t ↦ q ⬝ᵥ wIRS t` and `i * (q ⬝ᵥ wIRS t)`, so `caseIIFIM` factors
through a `6 × 4` matrix and satisfies `rank ≤ 4 < 6`, `det = 0`, and `¬ PosDef`. -/
theorem caseIIFIM_universal_singular (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA μI νI σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 6 → ℝ) :
    (caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀).rank ≤ 4 ∧
    (caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀).det = 0 ∧
    ¬ (caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀).PosDef := by
  let F := caseIIFIM Nry Nrz NBSy NBSz T₂ μA νA μI νI σ wIRS η₀
  let γ : ℝ := 2 / (((NBSy * NBSz : ℕ) : ℝ) * σ ^ 2)
  let αt : ℂ := (η₀ 4 : ℂ) + (η₀ 5 : ℂ) * Complex.I
  let a := star (upaResponse μI νI NBSy NBSz)
  let b : ℂ := a ⬝ᵥ upaResponse (η₀ 2) (η₀ 3) NBSy NBSz
  let bμ : ℂ := a ⬝ᵥ upaDerivMu (η₀ 2) (η₀ 3) NBSy NBSz
  let bν : ℂ := a ⬝ᵥ upaDerivNu (η₀ 2) (η₀ 3) NBSy NBSz
  let qobs : Fin T₂ → ℂ := fun t ↦ upaResponse (μA + η₀ 0) (νA + η₀ 1) Nry Nrz ⬝ᵥ wIRS t
  let g : Fin 4 → Fin T₂ → ℂ := fun r t ↦ match r with
    | 0 => caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ 0 t
    | 1 => caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ 1 t
    | 2 => qobs t
    | 3 => Complex.I * qobs t
  let C : Matrix (Fin 6) (Fin 4) ℝ := Matrix.of fun k r ↦
    match k with
    | 0 => if r = 0 then 1 else 0
    | 1 => if r = 1 then 1 else 0
    | 2 => if r = 2 then (αt * bμ).re else if r = 3 then (αt * bμ).im else 0
    | 3 => if r = 2 then (αt * bν).re else if r = 3 then (αt * bν).im else 0
    | 4 => if r = 2 then b.re else if r = 3 then b.im else 0
    | 5 => if r = 2 then (Complex.I * b).re else if r = 3 then (Complex.I * b).im else 0
  let G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r s ↦ γ * (star (g r) ⬝ᵥ g s).re
  have hp_expand (k : Fin 6) (t : Fin T₂) :
      caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ k t =
        ∑ r : Fin 4, (C k r : ℂ) * g r t := by
    have hsplit (c z : ℂ) : c * z = (c.re : ℂ) * z + (c.im : ℂ) * (Complex.I * z) := by
      calc c * z = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * z := by rw [Complex.re_add_im]
        _ = (c.re : ℂ) * z + (c.im : ℂ) * (Complex.I * z) := by ring
    fin_cases k <;>
      dsimp only [C, Matrix.of_apply, g, qobs, αt, a, b, bμ, bν, caseIIPartial] <;>
      simp only [Fin.sum_univ_four, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
        zero_add, add_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      exact hsplit _ _
  have hdot (i j : Fin 6) :
      (star (caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ i) ⬝ᵥ
          caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ j).re =
        ∑ r : Fin 4, C i r * ∑ s : Fin 4, (star (g r) ⬝ᵥ g s).re * C j s := by
    have hterm (t : Fin T₂) (r s : Fin 4) :
        (star ((C i r : ℂ) * g r t) * ((C j s : ℂ) * g s t)).re =
          C i r * C j s * (star (g r t) * g s t).re := by
      rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def,
        show star (g r t) * (C i r : ℂ) * ((C j s : ℂ) * g s t) =
            ((C i r * C j s : ℝ) : ℂ) * (star (g r t) * g s t) by push_cast; ring,
        Complex.re_ofReal_mul]
    calc (star (caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ i) ⬝ᵥ
            caseIIPartial Nry Nrz NBSy NBSz T₂ μA νA μI νI wIRS η₀ j).re
        = ∑ t : Fin T₂, ∑ r : Fin 4, ∑ s : Fin 4,
            C i r * C j s * (star (g r t) * g s t).re := by
          simp only [dotProduct, Pi.star_apply, hp_expand, star_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_mul, Complex.re_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Complex.re_sum]
          exact Finset.sum_congr rfl fun s _ ↦ hterm t r s
      _ = ∑ r : Fin 4, C i r * ∑ s : Fin 4, (star (g r) ⬝ᵥ g s).re * C j s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hfac : F = C * (G * Cᵀ) := by
    ext i j; dsimp only [F]; rw [caseIIFIM_entry_raw, hdot]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, G, Matrix.of_apply, γ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hrank : F.rank ≤ 4 := by
    rw [hfac]; exact (Matrix.rank_mul_le_left C (G * Cᵀ)).trans
      (by simpa [Fintype.card_fin] using Matrix.rank_le_width C)
  have hdet : F.det = 0 := by
    by_contra hnz; have h6 := Matrix.rank_of_det_ne_zero hnz; rw [Fintype.card_fin] at h6; omega
  exact ⟨hrank, hdet, fun hpos ↦ ne_of_gt hpos.det_pos hdet⟩

/-- **Case-2 standing-hypothesis non-vacuity and singularity witness**: with a `2 × 2` IRS,
`2 × 2` BS, `σ = 1`, `η₀ = ![0, 0, 1/2, 1/2, 1, 0]`, and `3` pairwise distinct unit-modulus
IRS beams, every scalar assumption (`α̃ ≠ 0, b ≠ 0, b_μ ≠ 0, b_ν ≠ 0`) and every partial column
(`k : Fin 6`) is nonzero, yet `caseIIFIM` still has `rank ≤ 4`, `det = 0`, and `¬ PosDef`. -/
theorem caseII_nonvacuity_and_singularity_witness :
    ∃ (wIRS : Fin 3 → Fin 2 × Fin 2 → ℂ),
      let η₀ : Fin 6 → ℝ := ![0, 0, 1 / 2, 1 / 2, 1, 0]
      let F := caseIIFIM 2 2 2 2 3 0 0 0 0 1 wIRS η₀
      (∀ t p, ‖wIRS t p‖ = 1) ∧
      Pairwise (fun t₁ t₂ : Fin 3 ↦ wIRS t₁ ≠ wIRS t₂) ∧
      ((η₀ 4 : ℂ) + (η₀ 5 : ℂ) * Complex.I) ≠ 0 ∧
      (star (upaResponse 0 0 2 2) ⬝ᵥ upaResponse (η₀ 2) (η₀ 3) 2 2) ≠ 0 ∧
      (∀ k : Fin 6, caseIIPartial 2 2 2 2 3 0 0 0 0 wIRS η₀ k ≠ 0) ∧
      F.rank ≤ 4 ∧ F.det = 0 ∧ ¬ F.PosDef := by
  let wIRS : Fin 3 → Fin 2 × Fin 2 → ℂ := fun t p ↦ match t with
    | 0 => 1 | 1 => if p.1 = 0 then 1 else Complex.I | 2 => if p.2 = 0 then 1 else Complex.I
  let η₀ : Fin 6 → ℝ := ![0, 0, 1 / 2, 1 / 2, 1, 0]
  have hunit : ∀ t p, ‖wIRS t p‖ = 1 := fun t p ↦ by
    fin_cases t <;> simp [wIRS] <;> split_ifs <;> simp
  have hpair : Pairwise (fun t₁ t₂ : Fin 3 ↦ wIRS t₁ ≠ wIRS t₂) := by
    intro t₁ t₂ hne heq; fin_cases t₁ <;> fin_cases t₂ <;> try exact absurd rfl hne
    · have h := congrArg Complex.re (congrFun heq (1, 0)); simp [wIRS] at h
    · have h := congrArg Complex.re (congrFun heq (0, 1)); simp [wIRS] at h
    · have h := congrArg Complex.re (congrFun heq (1, 0)); simp [wIRS] at h
    · have h := congrArg Complex.re (congrFun heq (1, 0)); simp [wIRS] at h
    · have h := congrArg Complex.re (congrFun heq (0, 1)); simp [wIRS] at h
    · have h := congrArg Complex.re (congrFun heq (1, 0)); simp [wIRS] at h
  have hα : ((η₀ 4 : ℂ) + (η₀ 5 : ℂ) * Complex.I) ≠ 0 := by simp [η₀]
  have hsv0 : steeringVector (1 / 2) 2 0 = Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) := by
    rw [steeringVector_apply]; congr 1
    simp only [Fin.val_zero, Nat.cast_zero]; push_cast; ring
  have hsv1 : steeringVector (1 / 2) 2 1 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    rw [steeringVector_apply]; congr 1
    simp only [Fin.val_one, Nat.cast_one]; push_cast; ring
  have hsum_sv : ∑ k : Fin 2, steeringVector (1 / 2) 2 k =
      ((2 * Real.cos (Real.pi / 4) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_two, hsv0, hsv1, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsum_sd : ∑ k : Fin 2, steeringDeriv (1 / 2) 2 k =
      ((-Real.pi * Real.sin (Real.pi / 4) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_two, steeringDeriv_apply, steeringDeriv_apply, hsv0, hsv1,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Fin.val_zero, Fin.val_one, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hstar0 : star (upaResponse 0 0 2 2) = fun _ ↦ (1 : ℂ) := by
    ext p; simp [upaResponse_def]
  have hη2 : η₀ 2 = 1 / 2 := rfl
  have hη3 : η₀ 3 = 1 / 2 := rfl
  have hb_eq : star (upaResponse 0 0 2 2) ⬝ᵥ upaResponse (η₀ 2) (η₀ 3) 2 2 =
      (((2 * Real.cos (Real.pi / 4)) ^ 2 : ℝ) : ℂ) := by
    rw [hη2, hη3, hstar0, dotProduct, Fintype.sum_prod_type]
    simp_rw [one_mul, upaResponse_apply, ← Finset.sum_mul_sum, hsum_sv]
    push_cast; ring
  have hb : star (upaResponse 0 0 2 2) ⬝ᵥ upaResponse (η₀ 2) (η₀ 3) 2 2 ≠ 0 := by
    rw [hb_eq, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hbμ : star (upaResponse 0 0 2 2) ⬝ᵥ upaDerivMu (η₀ 2) (η₀ 3) 2 2 ≠ 0 := by
    have hμ : star (upaResponse 0 0 2 2) ⬝ᵥ upaDerivMu (η₀ 2) (η₀ 3) 2 2 =
        ((-2 * Real.pi * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) : ℝ) : ℂ) := by
      rw [hη2, hη3, hstar0, dotProduct, Fintype.sum_prod_type]
      simp_rw [one_mul, upaDerivMu_apply, ← Finset.sum_mul_sum, hsum_sv, hsum_sd]
      push_cast; ring
    rw [hμ, ne_eq, Complex.ofReal_eq_zero]
    have hpos : 0 < 2 * Real.pi * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) := by
      have := Real.pi_pos; positivity
    linarith
  have hbν : star (upaResponse 0 0 2 2) ⬝ᵥ upaDerivNu (η₀ 2) (η₀ 3) 2 2 ≠ 0 := by
    have hν : star (upaResponse 0 0 2 2) ⬝ᵥ upaDerivNu (η₀ 2) (η₀ 3) 2 2 =
        ((-2 * Real.pi * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) : ℝ) : ℂ) := by
      rw [hη2, hη3, hstar0, dotProduct, Fintype.sum_prod_type]
      simp_rw [one_mul, upaDerivNu_apply, ← Finset.sum_mul_sum, hsum_sv, hsum_sd]
      push_cast; ring
    rw [hν, ne_eq, Complex.ofReal_eq_zero]
    have hpos : 0 < 2 * Real.pi * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) := by
      have := Real.pi_pos; positivity
    linarith
  have hq0 : upaResponse 0 0 2 2 ⬝ᵥ wIRS 0 ≠ 0 := by
    rw [show upaResponse 0 0 2 2 ⬝ᵥ wIRS 0 = 4 by
      simp [wIRS, dotProduct]]
    norm_num
  have hq1 : upaDerivMu 0 0 2 2 ⬝ᵥ wIRS 1 ≠ 0 := by
    intro h
    have hval : upaDerivMu 0 0 2 2 ⬝ᵥ wIRS 1 =
        ((-Real.pi : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I := by
      simp [wIRS, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring_nf; rw [Complex.I_sq]; ring
    have hre := congrArg Complex.re h
    rw [hval, Complex.zero_re] at hre
    simp at hre
  have hq2 : upaDerivNu 0 0 2 2 ⬝ᵥ wIRS 2 ≠ 0 := by
    intro h
    have hval : upaDerivNu 0 0 2 2 ⬝ᵥ wIRS 2 =
        ((-Real.pi : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I := by
      simp [wIRS, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring_nf; rw [Complex.I_sq]; ring
    have hre := congrArg Complex.re h
    rw [hval, Complex.zero_re] at hre
    simp at hre
  have h00 : η₀ 0 = 0 := rfl
  have h01 : η₀ 1 = 0 := rfl
  have hpart : ∀ k : Fin 6, caseIIPartial 2 2 2 2 3 0 0 0 0 wIRS η₀ k ≠ 0 := by
    intro k hk; fin_cases k
    · have h := congrFun hk 1; dsimp only [caseIIPartial] at h
      rw [h00, h01, zero_add] at h
      exact absurd h (mul_ne_zero (mul_ne_zero hα hb) hq1)
    · have h := congrFun hk 2; dsimp only [caseIIPartial] at h
      rw [h00, h01, zero_add] at h
      exact absurd h (mul_ne_zero (mul_ne_zero hα hb) hq2)
    · have h := congrFun hk 0; dsimp only [caseIIPartial] at h
      rw [h00, h01, zero_add] at h
      exact absurd h (mul_ne_zero (mul_ne_zero hα hbμ) hq0)
    · have h := congrFun hk 0; dsimp only [caseIIPartial] at h
      rw [h00, h01, zero_add] at h
      exact absurd h (mul_ne_zero (mul_ne_zero hα hbν) hq0)
    · have h := congrFun hk 0; dsimp only [caseIIPartial] at h
      rw [h00, h01, zero_add] at h
      exact absurd h (mul_ne_zero hb hq0)
    · have h := congrFun hk 0; dsimp only [caseIIPartial] at h
      rw [h00, h01, zero_add] at h
      exact absurd h (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hb) hq0)
  exact ⟨wIRS, hunit, hpair, hα, hb, hpart,
    caseIIFIM_universal_singular 2 2 2 2 3 0 0 0 0 1 wIRS η₀⟩

end Case2

end Papers.arxiv_2310_15574
