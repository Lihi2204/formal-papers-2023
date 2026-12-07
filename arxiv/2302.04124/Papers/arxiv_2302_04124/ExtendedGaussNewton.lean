
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "An extended Gauss-Newton
   method for full waveform inversion", arXiv:2302.04124, https://arxiv.org/abs/2302.04124.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04124.FWIFormulation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Extended Gauss-Newton Method, Born Modeling, Step Length, and Double Sketching

This module formalizes Sections 3.1–3.6 (including Figure 1 `imagepoint`) of Ali Gholami,
*An extended Gauss-Newton method for full waveform inversion* (`arXiv:2302.04124v2`):

- **Section 3.1 (Equations (19)–(23))**:
  - Relaxed Extended Gauss-Newton (EGN) Sylvester matrix equation
    `Sᴴ S Δm Uᴴ U = Sᴴ Δd U` (`egnSylvesterLHS`, `egnSylvesterRHS`), reducing on diagonal
    matrices `Δm = diagonal δm` to the standard Gauss-Newton system
    (`egnSylvester_diagonal_iff_gaussNewton`).
  - Damped normal-equation closed form (`egnDirectionNormal`, Equation (20)), data-space
    receiver and source Hessians (`receiverSpaceHessian`, `sourceSpaceHessian`, Equation (23)),
    deblurred data residual `Δdᵉ = H_r⁻¹ Δd H_s⁻¹` (`deblurredResidual`, Equation (22)),
    and equivalence `egnDirectionNormal_eq_egnDirectionDeblur` (Equation (20) = Equation (21))
    via Guttman's push-through identity.
  - Unique solvability of the damped Sylvester system (`egnDirectionNormal_solves_damped_sylvester`)
    and global variational Tikhonov optimality (`egnDampedBornObjective`,
    `isMinOn_egnDampedBornObjective_iff`).
- **Section 3.2 & Figure 1 (`imagepoint`, Equations (24)–(25))**:
  - Standard and extended Born modeling operators (`bornDataMatrix`, `extendedBornDataMatrix`),
    entrywise decomposition into zero-offset (`j = k`) and nonzero subsurface-offset (`j ≠ k`)
    scattering paths (`extendedBornDataMatrix_apply_decomp`), and least-squares normal-equation
    equivalences (`isMinOn_extendedBornMisfit_iff_sylvester`,
    `isMinOn_bornMisfit_iff_gaussNewton`).
- **Section 3.3 (Equation (26), Fresnel-Zone Weighted Half-Offset Extraction)**:
  - Entrywise cross-correlation formula `egnDirectionDeblur_apply`, general weighted symmetric
    half-offset cross-correlation operator (`fresnelSearchDirection`, `fresnelWeightedAverage`,
    `fresnelSearchDirection_eq_fresnelWeightedAverage_deblur`), zero-offset specialization
    (`fresnelWeightedAverage_zero_offset`), and uniform row-stencil specialization
    (`fresnelAverage`, `fresnelAverage_singleton`, `fresnelAverage_eq_col_average_of_isHermitian`,
    `sum_card_mul_fresnelAverage`, `sum_card_mul_fresnelAverage_of_isHermitian`).
- **Section 3.4 (Equations (27)–(28))**:
  - Line-search model update (`modelUpdate`), exact derivative of `α ↦ E(m + α δm)`
    (`hasDerivAt_misfitObjective_line`), real-projected fixed-point step-length map
    (`stepLengthPhi`, `hasDerivAt_misfitObjective_line_eq_zero_iff`), fixed-point iteration
    (`stepLengthIter`), and recovery of Pratt's linearized Gauss-Newton step length at the
    first iterate (`stepLengthIter_one_eq_pratt`).
- **Sections 3.5–3.6 (Equations (29)–(30))**:
  - Randomized double-sketching operators (`sketchedReceiverGreen`, `sketchedSourceWavefield`,
    `sketchedResidual`), exact recovery under left-coisometric sketches, unbiasedness in
    expectation (`MeasureTheory.integral`), and wave-equation solve counts
    (`deterministicEGNSolves`, `randomizedEGNSolves`).
-/

public section

namespace Papers.arxiv_2302_04124

open Matrix MeasureTheory
open scoped Matrix RCLike ComplexOrder Topology Matrix.Norms.Elementwise

section Section31EGNSystem

variable {n r s : Type*} [Fintype n] [Fintype r] [Fintype s]

/-- Left-hand side `Sᴴ * S * Δm * Uᴴ * U` of the Extended Gauss-Newton Sylvester matrix equation
(`EGN_final_2024.tex`, Section 3.1, eq. `Extended_GN`). -/
def egnSylvesterLHS (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δm : Matrix n n ℂ) : Matrix n n ℂ :=
  Sᴴ * S * Δm * Uᴴ * U

theorem egnSylvesterLHS_def (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δm : Matrix n n ℂ) :
    egnSylvesterLHS S U Δm = Sᴴ * S * Δm * Uᴴ * U := by
  unfold egnSylvesterLHS; rfl

/-- Right-hand side `Sᴴ * Δd * U` of the Extended Gauss-Newton Sylvester matrix equation
(`EGN_final_2024.tex`, Section 3.1, eq. `Extended_GN`). -/
def egnSylvesterRHS (S : Matrix r n ℂ) (Δd : Matrix r s ℂ) (U : Matrix s n ℂ) : Matrix n n ℂ :=
  Sᴴ * Δd * U

omit [Fintype n] in
theorem egnSylvesterRHS_def (S : Matrix r n ℂ) (Δd : Matrix r s ℂ) (U : Matrix s n ℂ) :
    egnSylvesterRHS S Δd U = Sᴴ * Δd * U := by
  unfold egnSylvesterRHS; rfl

/-- **Diagonal specialization of Equation (19)** (`EGN_final_2024.tex`, Section 3.1,
lines 231–240): restricting `Δm = diagonal δm` in the EGN Sylvester equation and comparing
diagonal entries is equivalent to solving the standard Gauss-Newton system `H_GN δm = -∇E`. -/
theorem egnSylvester_diagonal_iff_gaussNewton [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ) (δm : n → ℂ) :
    (∀ j : n,
      egnSylvesterLHS (receiverGreenMatrix P Δ ω m) (sourceWavefieldMatrix Δ ω B m)
        (Matrix.diagonal δm) j j =
      egnSylvesterRHS (receiverGreenMatrix P Δ ω m) (dataResidualMatrix P Δ ω B D m)
        (sourceWavefieldMatrix Δ ω B m) j j) ↔
    gnHessianMatrix P Δ ω B m *ᵥ δm = -gnGradientVec P Δ ω B D m := by
  rw [gaussNewton_system_iff_diag_eq]
  refine forall_congr' fun j => ?_
  simp only [egnSylvesterLHS_def, egnSylvesterRHS_def, Matrix.mul_assoc]

/-- Damped receiver-space Hessian `H_r = S * Sᴴ + μ_S I` (`EGN_final_2024.tex`, eq. `Hessians`). -/
def receiverSpaceHessian [DecidableEq r] (S : Matrix r n ℂ) (μS : ℝ) : Matrix r r ℂ :=
  S * Sᴴ + (μS : ℂ) • (1 : Matrix r r ℂ)

omit [Fintype r] in
theorem receiverSpaceHessian_def [DecidableEq r] (S : Matrix r n ℂ) (μS : ℝ) :
    receiverSpaceHessian S μS = S * Sᴴ + (μS : ℂ) • (1 : Matrix r r ℂ) := by
  unfold receiverSpaceHessian; rfl

/-- Damped source-space Hessian `H_s = U * Uᴴ + μ_U I` (`EGN_final_2024.tex`, eq. `Hessians`). -/
def sourceSpaceHessian [DecidableEq s] (U : Matrix s n ℂ) (μU : ℝ) : Matrix s s ℂ :=
  U * Uᴴ + (μU : ℂ) • (1 : Matrix s s ℂ)

omit [Fintype s] in
theorem sourceSpaceHessian_def [DecidableEq s] (U : Matrix s n ℂ) (μU : ℝ) :
    sourceSpaceHessian U μU = U * Uᴴ + (μU : ℂ) • (1 : Matrix s s ℂ) := by
  unfold sourceSpaceHessian; rfl

omit [Fintype r] in
theorem posDef_receiverSpaceHessian [Finite r] [DecidableEq r] (S : Matrix r n ℂ) {μS : ℝ}
    (hμS : 0 < μS) : (receiverSpaceHessian S μS).PosDef := by
  rw [receiverSpaceHessian_def]
  exact posDef_mul_conjTranspose_add_smul_one S hμS

omit [Fintype s] in
theorem posDef_sourceSpaceHessian [Finite s] [DecidableEq s] (U : Matrix s n ℂ) {μU : ℝ}
    (hμU : 0 < μU) : (sourceSpaceHessian U μU).PosDef := by
  rw [sourceSpaceHessian_def]
  exact posDef_mul_conjTranspose_add_smul_one U hμU

theorem isUnit_receiverSpaceHessian [DecidableEq r] (S : Matrix r n ℂ) {μS : ℝ}
    (hμS : 0 < μS) : IsUnit (receiverSpaceHessian S μS) := by
  rw [receiverSpaceHessian_def]
  exact isUnit_mul_conjTranspose_add_smul_one S hμS

theorem isUnit_sourceSpaceHessian [DecidableEq s] (U : Matrix s n ℂ) {μU : ℝ}
    (hμU : 0 < μU) : IsUnit (sourceSpaceHessian U μU) := by
  rw [sourceSpaceHessian_def]
  exact isUnit_mul_conjTranspose_add_smul_one U hμU

/-- Deblurred extended data residual `Δdᵉ = H_r⁻¹ * Δd * H_s⁻¹`
(`EGN_final_2024.tex`, eq. `deblur`). -/
noncomputable def deblurredResidual [DecidableEq r] [DecidableEq s]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (μS μU : ℝ) : Matrix r s ℂ :=
  (receiverSpaceHessian S μS)⁻¹ * Δd * (sourceSpaceHessian U μU)⁻¹

theorem deblurredResidual_def [DecidableEq r] [DecidableEq s]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (μS μU : ℝ) :
    deblurredResidual S U Δd μS μU =
      (receiverSpaceHessian S μS)⁻¹ * Δd * (sourceSpaceHessian U μU)⁻¹ := by
  unfold deblurredResidual; rfl

/-- Normal-equation closed form of the damped EGN search direction
`Δm = (Sᴴ S + μ_S I)⁻¹ Sᴴ Δd U (Uᴴ U + μ_U I)⁻¹` (`EGN_final_2024.tex`, eq. `dm_ext`). -/
noncomputable def egnDirectionNormal [DecidableEq n]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (μS μU : ℝ) : Matrix n n ℂ :=
  (Sᴴ * S + (μS : ℂ) • (1 : Matrix n n ℂ))⁻¹ * Sᴴ * Δd * U *
    (Uᴴ * U + (μU : ℂ) • (1 : Matrix n n ℂ))⁻¹

theorem egnDirectionNormal_def [DecidableEq n]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (μS μU : ℝ) :
    egnDirectionNormal S U Δd μS μU =
      (Sᴴ * S + (μS : ℂ) • (1 : Matrix n n ℂ))⁻¹ * Sᴴ * Δd * U *
        (Uᴴ * U + (μU : ℂ) • (1 : Matrix n n ℂ))⁻¹ := by
  unfold egnDirectionNormal; rfl

/-- Data-space deblurring form of the damped EGN search direction
`Δm = Sᴴ Δdᵉ U` (`EGN_final_2024.tex`, eq. `Delta_m`). -/
noncomputable def egnDirectionDeblur [DecidableEq r] [DecidableEq s]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (μS μU : ℝ) : Matrix n n ℂ :=
  Sᴴ * deblurredResidual S U Δd μS μU * U

theorem egnDirectionDeblur_def [DecidableEq r] [DecidableEq s]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (μS μU : ℝ) :
    egnDirectionDeblur S U Δd μS μU = Sᴴ * deblurredResidual S U Δd μS μU * U := by
  unfold egnDirectionDeblur; rfl

/-- **Equivalence of Equations (20) and (21)** (`EGN_final_2024.tex`, eqs. `dm_ext` & `Delta_m`):
for `μ_S, μ_U > 0`, Guttman's push-through identity transforms the `N × N` normal-equation inverse
into data-space deblurring `Sᴴ H_r⁻¹ Δd H_s⁻¹ U`. -/
theorem egnDirectionNormal_eq_egnDirectionDeblur [DecidableEq n] [DecidableEq r] [DecidableEq s]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) {μS μU : ℝ}
    (hμS : 0 < μS) (hμU : 0 < μU) :
    egnDirectionNormal S U Δd μS μU = egnDirectionDeblur S U Δd μS μU := by
  rw [egnDirectionNormal_def, egnDirectionDeblur_def, deblurredResidual_def,
    receiverSpaceHessian_def, sourceSpaceHessian_def]
  have hS : (Sᴴ * S + (μS : ℂ) • (1 : Matrix n n ℂ))⁻¹ * Sᴴ =
      Sᴴ * (S * Sᴴ + (μS : ℂ) • (1 : Matrix r r ℂ))⁻¹ :=
    inv_conjTranspose_mul_add_smul_mul_conjTranspose (𝕜 := ℂ) S hμS
  have hU : U * (Uᴴ * U + (μU : ℂ) • (1 : Matrix n n ℂ))⁻¹ =
      (U * Uᴴ + (μU : ℂ) • (1 : Matrix s s ℂ))⁻¹ * U :=
    mul_inv_conjTranspose_mul_add_smul (𝕜 := ℂ) U hμU
  calc (Sᴴ * S + (μS : ℂ) • 1)⁻¹ * Sᴴ * Δd * U * (Uᴴ * U + (μU : ℂ) • 1)⁻¹
      = ((Sᴴ * S + (μS : ℂ) • 1)⁻¹ * Sᴴ) * (Δd * (U * (Uᴴ * U + (μU : ℂ) • 1)⁻¹)) := by
          simp only [Matrix.mul_assoc]
    _ = (Sᴴ * (S * Sᴴ + (μS : ℂ) • 1)⁻¹) * (Δd * ((U * Uᴴ + (μU : ℂ) • 1)⁻¹ * U)) := by
          rw [hS, hU]
    _ = Sᴴ * ((S * Sᴴ + (μS : ℂ) • 1)⁻¹ * Δd * (U * Uᴴ + (μU : ℂ) • 1)⁻¹) * U := by
          simp only [Matrix.mul_assoc]

/-- **Unique solvability of the damped EGN Sylvester equation** (`EGN_final_2024.tex`,
lines 245–248): for `μ_S, μ_U > 0`, `(Sᴴ S + μ_S I) Δm (Uᴴ U + μ_U I) = Sᴴ Δd U` holds if and
only if `Δm = egnDirectionNormal S U Δd μS μU`. -/
theorem egnDirectionNormal_solves_damped_sylvester [DecidableEq n]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) {μS μU : ℝ}
    (hμS : 0 < μS) (hμU : 0 < μU) (Δm : Matrix n n ℂ) :
    (Sᴴ * S + (μS : ℂ) • (1 : Matrix n n ℂ)) * Δm *
        (Uᴴ * U + (μU : ℂ) • (1 : Matrix n n ℂ)) =
      Sᴴ * Δd * U ↔
    Δm = egnDirectionNormal S U Δd μS μU := by
  have hLdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_conjTranspose_mul_add_smul_one S hμS)
  have hRdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_conjTranspose_mul_add_smul_one U hμU)
  set L := Sᴴ * S + (μS : ℂ) • (1 : Matrix n n ℂ)
  set R := Uᴴ * U + (μU : ℂ) • (1 : Matrix n n ℂ)
  rw [egnDirectionNormal_def]
  change L * Δm * R = Sᴴ * Δd * U ↔ Δm = L⁻¹ * Sᴴ * Δd * U * R⁻¹
  constructor
  · intro h
    calc Δm = (L⁻¹ * L) * Δm * (R * R⁻¹) := by
            rw [Matrix.nonsing_inv_mul L hLdet, Matrix.mul_nonsing_inv R hRdet,
              Matrix.one_mul, Matrix.mul_one]
      _ = L⁻¹ * (L * Δm * R) * R⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (Sᴴ * Δd * U) * R⁻¹ := by
            rw [h]
      _ = L⁻¹ * Sᴴ * Δd * U * R⁻¹ := by
            simp only [Matrix.mul_assoc]
  · intro h
    rw [h]
    calc L * (L⁻¹ * Sᴴ * Δd * U * R⁻¹) * R
        = (L * L⁻¹) * (Sᴴ * Δd * U) * (R⁻¹ * R) := by
            simp only [Matrix.mul_assoc]
      _ = Sᴴ * Δd * U := by
            rw [Matrix.mul_nonsing_inv L hLdet, Matrix.nonsing_inv_mul R hRdet,
              Matrix.one_mul, Matrix.mul_one]

/-- Tikhonov-regularized extended Born least-squares objective whose unique global minimizer
is `egnDirectionNormal S U Δd μS μU`. -/
noncomputable def egnDampedBornObjective (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ)
    (μS μU : ℝ) (Δm : Matrix n n ℂ) : ℝ :=
  frobNormSq (S * Δm * Uᴴ - Δd) + μS * frobNormSq (Δm * Uᴴ) +
    μU * frobNormSq (S * Δm) + (μS * μU) * frobNormSq Δm

theorem egnDampedBornObjective_def (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ)
    (μS μU : ℝ) (Δm : Matrix n n ℂ) :
    egnDampedBornObjective S U Δd μS μU Δm =
      frobNormSq (S * Δm * Uᴴ - Δd) + μS * frobNormSq (Δm * Uᴴ) +
        μU * frobNormSq (S * Δm) + (μS * μU) * frobNormSq Δm := by
  unfold egnDampedBornObjective; rfl

private theorem frobInner_neg_left {m k : Type*} [Fintype m] [Fintype k]
    (A B : Matrix m k ℂ) :
    frobInner (-A) B = -frobInner A B := by
  rw [frobInner_def, frobInner_def, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg]

private theorem frobInner_mul_conjTranspose_right {m k p : Type*} [Fintype m] [Fintype k]
    [Fintype p] (A : Matrix m k ℂ) (U : Matrix p k ℂ) (B : Matrix m p ℂ) :
    frobInner (A * Uᴴ) B = frobInner A (B * U) := by
  rw [frobInner_def, frobInner_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc U Aᴴ B, Matrix.trace_mul_comm U (Aᴴ * B), ← Matrix.mul_assoc]

private theorem frobInner_right_mul_conjTranspose {m k p : Type*} [Fintype m] [Fintype k]
    [Fintype p] (B : Matrix m p ℂ) (A : Matrix m k ℂ) (U : Matrix p k ℂ) :
    frobInner B (A * Uᴴ) = frobInner (B * U) A := by
  rw [frobInner_def, frobInner_def, Matrix.conjTranspose_mul,
    Matrix.trace_mul_comm Bᴴ (A * Uᴴ), Matrix.mul_assoc, Matrix.trace_mul_comm (Uᴴ * Bᴴ) A]

private theorem frobInner_right_mul_left {m k p : Type*} [Fintype m] [Fintype k]
    [Fintype p] (B : Matrix k p ℂ) (S : Matrix k m ℂ) (A : Matrix m p ℂ) :
    frobInner B (S * A) = frobInner (Sᴴ * B) A := by
  rw [frobInner_def, frobInner_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private theorem frobNormSq_add_eq {m k : Type*} [Fintype m] [Fintype k] (A B : Matrix m k ℂ) :
    frobNormSq (A + B) = frobNormSq A + 2 * RCLike.re (frobInner A B) + frobNormSq B := by
  have h := frobNormSq_sub_eq A (-B)
  rw [sub_neg_eq_add] at h
  have hneg : frobNormSq (-B) = frobNormSq B := by
    simp only [frobNormSq_def, Matrix.neg_apply, norm_neg]
  have hinner : frobInner A (-B) = -frobInner A B := by
    rw [frobInner_def, frobInner_def, Matrix.mul_neg, Matrix.trace_neg]
  rw [hneg, hinner, map_neg] at h
  linarith

private theorem egnDampedBornObjective_expand [DecidableEq n]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) {μS μU : ℝ}
    (hμS : 0 < μS) (hμU : 0 < μU) (Δm : Matrix n n ℂ) :
    let ΔmStar := egnDirectionNormal S U Δd μS μU
    let H := Δm - ΔmStar
    egnDampedBornObjective S U Δd μS μU Δm =
      egnDampedBornObjective S U Δd μS μU ΔmStar +
        (frobNormSq (S * H * Uᴴ) + μS * frobNormSq (H * Uᴴ) +
          μU * frobNormSq (S * H) + (μS * μU) * frobNormSq H) := by
  intro ΔmStar H
  have hsol : (Sᴴ * S + (μS : ℂ) • (1 : Matrix n n ℂ)) * ΔmStar *
      (Uᴴ * U + (μU : ℂ) • (1 : Matrix n n ℂ)) = Sᴴ * Δd * U :=
    (egnDirectionNormal_solves_damped_sylvester S U Δd hμS hμU ΔmStar).mpr rfl
  have hΔm : Δm = ΔmStar + H := (add_sub_cancel ΔmStar Δm).symm
  rw [hΔm, egnDampedBornObjective_def, egnDampedBornObjective_def]
  have h1 : S * (ΔmStar + H) * Uᴴ - Δd = (S * ΔmStar * Uᴴ - Δd) + S * H * Uᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, add_sub_right_comm]
  have h2 : (ΔmStar + H) * Uᴴ = ΔmStar * Uᴴ + H * Uᴴ := Matrix.add_mul _ _ _
  have h3 : S * (ΔmStar + H) = S * ΔmStar + S * H := Matrix.mul_add _ _ _
  rw [h1, h2, h3, frobNormSq_add_eq, frobNormSq_add_eq, frobNormSq_add_eq, frobNormSq_add_eq]
  have hc1 : frobInner (S * ΔmStar * Uᴴ - Δd) (S * H * Uᴴ) =
      frobInner (Sᴴ * (S * ΔmStar * Uᴴ - Δd) * U) H := by
    rw [frobInner_right_mul_conjTranspose, frobInner_right_mul_left, ← Matrix.mul_assoc]
  have hc2 : frobInner (ΔmStar * Uᴴ) (H * Uᴴ) = frobInner (ΔmStar * Uᴴ * U) H :=
    frobInner_right_mul_conjTranspose (ΔmStar * Uᴴ) H U
  have hc3 : frobInner (S * ΔmStar) (S * H) = frobInner (Sᴴ * S * ΔmStar) H := by
    rw [frobInner_right_mul_left, ← Matrix.mul_assoc]
  have hcross :
      frobInner (S * ΔmStar * Uᴴ - Δd) (S * H * Uᴴ) +
        (μS : ℂ) * frobInner (ΔmStar * Uᴴ) (H * Uᴴ) +
        (μU : ℂ) * frobInner (S * ΔmStar) (S * H) +
        ((μS * μU : ℝ) : ℂ) * frobInner ΔmStar H = 0 := by
    rw [hc1, hc2, hc3]
    have hs1 : (μS : ℂ) * frobInner (ΔmStar * Uᴴ * U) H =
        frobInner ((μS : ℂ) • (ΔmStar * Uᴴ * U)) H := by
      rw [frobInner_smul_left]; simp [RCLike.star_def]
    have hs2 : (μU : ℂ) * frobInner (Sᴴ * S * ΔmStar) H =
        frobInner ((μU : ℂ) • (Sᴴ * S * ΔmStar)) H := by
      rw [frobInner_smul_left]; simp [RCLike.star_def]
    have hs3 : ((μS * μU : ℝ) : ℂ) * frobInner ΔmStar H =
        frobInner (((μS * μU : ℝ) : ℂ) • ΔmStar) H := by
      rw [frobInner_smul_left]; simp [RCLike.star_def]
    rw [hs1, hs2, hs3, ← frobInner_add_left, ← frobInner_add_left, ← frobInner_add_left]
    have hmat : Sᴴ * (S * ΔmStar * Uᴴ - Δd) * U +
        (μS : ℂ) • (ΔmStar * Uᴴ * U) +
        (μU : ℂ) • (Sᴴ * S * ΔmStar) +
        ((μS * μU : ℝ) : ℂ) • ΔmStar = 0 := by
      have hLHS : Sᴴ * S * ΔmStar * Uᴴ * U +
          (μS : ℂ) • (ΔmStar * Uᴴ * U) +
          (μU : ℂ) • (Sᴴ * S * ΔmStar) +
          ((μS * μU : ℝ) : ℂ) • ΔmStar =
          (Sᴴ * S + (μS : ℂ) • (1 : Matrix n n ℂ)) * ΔmStar *
            (Uᴴ * U + (μU : ℂ) • (1 : Matrix n n ℂ)) := by
        simp only [Complex.ofReal_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, Matrix.mul_assoc]
        rw [mul_comm (μU : ℂ) (μS : ℂ)]
        abel
      calc Sᴴ * (S * ΔmStar * Uᴴ - Δd) * U +
              (μS : ℂ) • (ΔmStar * Uᴴ * U) +
              (μU : ℂ) • (Sᴴ * S * ΔmStar) +
              ((μS * μU : ℝ) : ℂ) • ΔmStar
          = (Sᴴ * S * ΔmStar * Uᴴ * U +
              (μS : ℂ) • (ΔmStar * Uᴴ * U) +
              (μU : ℂ) • (Sᴴ * S * ΔmStar) +
              ((μS * μU : ℝ) : ℂ) • ΔmStar) - Sᴴ * Δd * U := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
              simp only [Matrix.mul_assoc]
              abel
        _ = 0 := by rw [hLHS, hsol, sub_self]
    rw [hmat, frobInner_zero_left]
  have hcross_re := congrArg RCLike.re hcross
  simp only [map_add, map_zero, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hcross_re
  change frobNormSq (S * ΔmStar * Uᴴ - Δd) +
      2 * (frobInner (S * ΔmStar * Uᴴ - Δd) (S * H * Uᴴ)).re +
      frobNormSq (S * H * Uᴴ) +
      μS * (frobNormSq (ΔmStar * Uᴴ) + 2 * (frobInner (ΔmStar * Uᴴ) (H * Uᴴ)).re +
        frobNormSq (H * Uᴴ)) +
      μU * (frobNormSq (S * ΔmStar) + 2 * (frobInner (S * ΔmStar) (S * H)).re +
        frobNormSq (S * H)) +
      μS * μU * (frobNormSq ΔmStar + 2 * (frobInner ΔmStar H).re + frobNormSq H) = _
  linarith

/-- **Variational Tikhonov characterization of the damped EGN direction**:
for `μ_S, μ_U > 0`, `Δm` is a global minimizer of `egnDampedBornObjective S U Δd μS μU` over
`Matrix n n ℂ` if and only if `Δm = egnDirectionNormal S U Δd μS μU`. -/
theorem isMinOn_egnDampedBornObjective_iff [DecidableEq n]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) {μS μU : ℝ}
    (hμS : 0 < μS) (hμU : 0 < μU) (Δm : Matrix n n ℂ) :
    IsMinOn (egnDampedBornObjective S U Δd μS μU) Set.univ Δm ↔
      Δm = egnDirectionNormal S U Δd μS μU := by
  set ΔmStar := egnDirectionNormal S U Δd μS μU
  constructor
  · intro hmin
    have hle : egnDampedBornObjective S U Δd μS μU Δm ≤
        egnDampedBornObjective S U Δd μS μU ΔmStar := hmin (Set.mem_univ ΔmStar)
    have hexp := egnDampedBornObjective_expand S U Δd hμS hμU Δm
    dsimp only at hexp
    have h1 : 0 ≤ frobNormSq (S * (Δm - ΔmStar) * Uᴴ) := frobNormSq_nonneg _
    have h2 : 0 ≤ μS * frobNormSq ((Δm - ΔmStar) * Uᴴ) :=
      mul_nonneg hμS.le (frobNormSq_nonneg _)
    have h3 : 0 ≤ μU * frobNormSq (S * (Δm - ΔmStar)) :=
      mul_nonneg hμU.le (frobNormSq_nonneg _)
    have h4 : 0 ≤ (μS * μU) * frobNormSq (Δm - ΔmStar) :=
      mul_nonneg (mul_pos hμS hμU).le (frobNormSq_nonneg _)
    have h4zero : (μS * μU) * frobNormSq (Δm - ΔmStar) = 0 := by linarith
    have hnorm0 : frobNormSq (Δm - ΔmStar) = 0 :=
      (mul_eq_zero.mp h4zero).resolve_left (mul_pos hμS hμU).ne'
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hnorm0)
  · intro hEq
    subst hEq
    intro X _
    change egnDampedBornObjective S U Δd μS μU ΔmStar ≤ egnDampedBornObjective S U Δd μS μU X
    have hexp := egnDampedBornObjective_expand S U Δd hμS hμU X
    dsimp only at hexp
    have h1 : 0 ≤ frobNormSq (S * (X - ΔmStar) * Uᴴ) := frobNormSq_nonneg _
    have h2 : 0 ≤ μS * frobNormSq ((X - ΔmStar) * Uᴴ) :=
      mul_nonneg hμS.le (frobNormSq_nonneg _)
    have h3 : 0 ≤ μU * frobNormSq (S * (X - ΔmStar)) :=
      mul_nonneg hμU.le (frobNormSq_nonneg _)
    have h4 : 0 ≤ (μS * μU) * frobNormSq (X - ΔmStar) :=
      mul_nonneg (mul_pos hμS hμU).le (frobNormSq_nonneg _)
    rw [hexp]
    linarith

end Section31EGNSystem

section Section32ExtendedBorn

variable {n r s : Type*} [Fintype n]

/-- Standard Born linearized forward modeling operator `S * diagonal δm * Uᴴ`
(`EGN_final_2024.tex`, Section 3.2, eq. `Extended_Born1`). -/
def bornDataMatrix [DecidableEq n] (S : Matrix r n ℂ) (U : Matrix s n ℂ) (δm : n → ℂ) :
    Matrix r s ℂ :=
  S * Matrix.diagonal δm * Uᴴ

theorem bornDataMatrix_def [DecidableEq n] (S : Matrix r n ℂ) (U : Matrix s n ℂ) (δm : n → ℂ) :
    bornDataMatrix S U δm = S * Matrix.diagonal δm * Uᴴ := by
  unfold bornDataMatrix; rfl

/-- Extended Born modeling operator `S * Δm * Uᴴ` (`EGN_final_2024.tex`, Section 3.2,
eq. `Extended_Born`). -/
def extendedBornDataMatrix (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δm : Matrix n n ℂ) :
    Matrix r s ℂ :=
  S * Δm * Uᴴ

theorem extendedBornDataMatrix_def (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δm : Matrix n n ℂ) :
    extendedBornDataMatrix S U Δm = S * Δm * Uᴴ := by
  unfold extendedBornDataMatrix; rfl

theorem bornDataMatrix_eq_extendedBornDataMatrix_diagonal [DecidableEq n]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (δm : n → ℂ) :
    extendedBornDataMatrix S U (Matrix.diagonal δm) = bornDataMatrix S U δm := by
  rw [extendedBornDataMatrix_def, bornDataMatrix_def]

/-- Entrywise expansion of standard Born modeling: only zero-offset reflections `j = k`
contribute (`EGN_final_2024.tex`, Section 3.2, line 274, Figure 1 `imagepoint`). -/
theorem bornDataMatrix_apply [DecidableEq n]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (δm : n → ℂ) (i_r : r) (i_s : s) :
    bornDataMatrix S U δm i_r i_s = ∑ j : n, S i_r j * δm j * star (U i_s j) := by
  simp only [bornDataMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- **Ray-path decomposition of Extended Born modeling** (`EGN_final_2024.tex`, Section 3.2,
lines 282–283, Figure 1 `imagepoint`): separates zero-offset scattering (`j = k`, weighted by
`Δm j j`) from nonzero subsurface-offset scattering (`j ≠ k`, weighted by `Δm j k`). -/
theorem extendedBornDataMatrix_apply_decomp [DecidableEq n]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δm : Matrix n n ℂ) (i_r : r) (i_s : s) :
    extendedBornDataMatrix S U Δm i_r i_s =
      (∑ j : n, S i_r j * Δm j j * star (U i_s j)) +
        ∑ j : n, ∑ k ∈ Finset.univ.erase j, S i_r j * Δm j k * star (U i_s k) := by
  have hsum : extendedBornDataMatrix S U Δm i_r i_s =
      ∑ j : n, ∑ k : n, S i_r j * Δm j k * star (U i_s k) := by
    simp only [extendedBornDataMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Finset.add_sum_erase Finset.univ (fun k => S i_r j * Δm j k * star (U i_s k))
    (Finset.mem_univ j)).symm

/-- **Least-squares normal-equation equivalence for Extended Born modeling** (`EGN_final_2024.tex`,
Section 3.2, eq. `Extended_Born`, line 278): `Δm` minimizes `(1/2) ‖S Δm Uᴴ - Δd‖_F²` over
`Matrix n n ℂ` if and only if `Δm` solves the unregularized EGN Sylvester equation
`Sᴴ S Δm Uᴴ U = Sᴴ Δd U`. -/
theorem isMinOn_extendedBornMisfit_iff_sylvester [Fintype r] [Fintype s]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (Δm : Matrix n n ℂ) :
    IsMinOn (fun X : Matrix n n ℂ =>
        (1 / 2 : ℝ) * frobNormSq (extendedBornDataMatrix S U X - Δd)) Set.univ Δm ↔
      egnSylvesterLHS S U Δm = egnSylvesterRHS S Δd U := by
  have hexp : ∀ H : Matrix n n ℂ,
      frobNormSq (extendedBornDataMatrix S U (Δm + H) - Δd) =
        frobNormSq (extendedBornDataMatrix S U Δm - Δd) +
          2 * RCLike.re (frobInner (egnSylvesterLHS S U Δm - egnSylvesterRHS S Δd U) H) +
          frobNormSq (S * H * Uᴴ) := by
    intro H
    have hsplit : extendedBornDataMatrix S U (Δm + H) - Δd =
        (extendedBornDataMatrix S U Δm - Δd) + S * H * Uᴴ := by
      simp only [extendedBornDataMatrix_def, Matrix.mul_add, Matrix.add_mul, add_sub_right_comm]
    rw [hsplit, frobNormSq_add_eq]
    congr 2
    congr 1
    rw [frobInner_right_mul_conjTranspose, frobInner_right_mul_left, ← Matrix.mul_assoc]
    congr 1
    simp only [extendedBornDataMatrix_def, egnSylvesterLHS_def, egnSylvesterRHS_def,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  constructor
  · intro hmin
    set R := egnSylvesterLHS S U Δm - egnSylvesterRHS S Δd U
    by_contra hne
    have hRne : R ≠ 0 := sub_ne_zero.mpr hne
    have hRpos : 0 < frobNormSq R :=
      lt_of_le_of_ne (frobNormSq_nonneg R) (Ne.symm (mt (frobNormSq_eq_zero_iff R).mp hRne))
    set Q := frobNormSq (S * R * Uᴴ)
    have hQnonneg : 0 ≤ Q := frobNormSq_nonneg _
    set t : ℝ := frobNormSq R / (Q + 1)
    have htpos : 0 < t := div_pos hRpos (by linarith)
    have hle : (1 / 2 : ℝ) * frobNormSq (extendedBornDataMatrix S U Δm - Δd) ≤
        (1 / 2 : ℝ) * frobNormSq (extendedBornDataMatrix S U (Δm + ((-t : ℝ) : ℂ) • R) - Δd) :=
      hmin (Set.mem_univ (Δm + ((-t : ℝ) : ℂ) • R))
    rw [hexp (((-t : ℝ) : ℂ) • R)] at hle
    have hlin : RCLike.re (frobInner R (((-t : ℝ) : ℂ) • R)) = -t * frobNormSq R := by
      rw [frobInner_smul_right, frobInner_self_eq_ofReal, RCLike.ofReal_eq_complex_ofReal]
      simp only [Complex.ofReal_neg, RCLike.re_to_complex, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    have hquad : frobNormSq (S * (((-t : ℝ) : ℂ) • R) * Uᴴ) = t ^ 2 * Q := by
      have hsmul : S * (((-t : ℝ) : ℂ) • R) * Uᴴ = ((-t : ℝ) : ℂ) • (S * R * Uᴴ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsmul]
      dsimp only [Q]
      simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, Complex.norm_mul,
        Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Finset.mul_sum]
    rw [hlin, hquad] at hle
    have hstep : t * frobNormSq R ≤ (1 / 2 : ℝ) * (t ^ 2 * Q) := by linarith
    have hstep2 : frobNormSq R ≤ (1 / 2 : ℝ) * (t * Q) := by
      nlinarith
    have hbound : t * Q ≤ frobNormSq R := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · intro heq X _
    change (1 / 2 : ℝ) * frobNormSq (extendedBornDataMatrix S U Δm - Δd) ≤
      (1 / 2 : ℝ) * frobNormSq (extendedBornDataMatrix S U X - Δd)
    have hX : X = Δm + (X - Δm) := (add_sub_cancel Δm X).symm
    rw [hX, hexp (X - Δm), heq, sub_self, frobInner_zero_left, map_zero, mul_zero, add_zero]
    have hnonneg : 0 ≤ frobNormSq (S * (X - Δm) * Uᴴ) := frobNormSq_nonneg _
    linarith

/-- **Least-squares normal-equation equivalence for Standard Born modeling** (`EGN_final_2024.tex`,
Section 3.2, line 270, eq. `Extended_Born1`): `δm : n → ℂ` minimizes
`(1/2) ‖S diagonal(δm) Uᴴ - Δd‖_F²` if and only if `[Sᴴ S diagonal(δm) Uᴴ U]_jj = [Sᴴ Δd U]_jj`
for all `j`. -/
theorem isMinOn_bornMisfit_iff_diag_eq [Fintype r] [Fintype s] [DecidableEq n]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (δm : n → ℂ) :
    IsMinOn (fun x : n → ℂ =>
        (1 / 2 : ℝ) * frobNormSq (bornDataMatrix S U x - Δd)) Set.univ δm ↔
      ∀ j : n, egnSylvesterLHS S U (Matrix.diagonal δm) j j = egnSylvesterRHS S Δd U j j := by
  have hdiag_inner : ∀ (M : Matrix n n ℂ) (h : n → ℂ),
      frobInner M (Matrix.diagonal h) = ∑ j : n, star (M j j) * h j := by
    intro M h
    simp only [frobInner_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hexp : ∀ h : n → ℂ,
      frobNormSq (bornDataMatrix S U (δm + h) - Δd) =
        frobNormSq (bornDataMatrix S U δm - Δd) +
          2 * RCLike.re (frobInner
            (egnSylvesterLHS S U (Matrix.diagonal δm) - egnSylvesterRHS S Δd U)
            (Matrix.diagonal h)) +
          frobNormSq (bornDataMatrix S U h) := by
    intro h
    have hsplit : bornDataMatrix S U (δm + h) - Δd =
        (bornDataMatrix S U δm - Δd) + bornDataMatrix S U h := by
      rw [bornDataMatrix_def, bornDataMatrix_def, bornDataMatrix_def,
        Pi.add_def, ← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul, add_sub_right_comm]
    rw [hsplit, frobNormSq_add_eq]
    congr 2
    congr 1
    rw [bornDataMatrix_def S U h, frobInner_right_mul_conjTranspose, frobInner_right_mul_left,
      ← Matrix.mul_assoc]
    congr 1
    simp only [bornDataMatrix_def, egnSylvesterLHS_def, egnSylvesterRHS_def,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  constructor
  · intro hmin j
    set R := egnSylvesterLHS S U (Matrix.diagonal δm) - egnSylvesterRHS S Δd U
    suffices hRj : R j j = 0 from sub_eq_zero.mp hRj
    by_contra hne
    set r_vec : n → ℂ := fun i => R i i
    have hrpos : 0 < vecNormSq r_vec := by
      have hne0 : r_vec ≠ 0 := fun h0 => hne (congrFun h0 j)
      exact lt_of_le_of_ne (vecNormSq_nonneg r_vec)
        (Ne.symm (mt (vecNormSq_eq_zero_iff r_vec).mp hne0))
    set Q := frobNormSq (bornDataMatrix S U r_vec)
    have hQnonneg : 0 ≤ Q := frobNormSq_nonneg _
    set t : ℝ := vecNormSq r_vec / (Q + 1)
    have htpos : 0 < t := div_pos hrpos (by linarith)
    have hle : (1 / 2 : ℝ) * frobNormSq (bornDataMatrix S U δm - Δd) ≤
        (1 / 2 : ℝ) * frobNormSq (bornDataMatrix S U (δm + ((-t : ℝ) : ℂ) • r_vec) - Δd) :=
      hmin (Set.mem_univ (δm + ((-t : ℝ) : ℂ) • r_vec))
    rw [hexp (((-t : ℝ) : ℂ) • r_vec)] at hle
    have hlin : RCLike.re (frobInner R (Matrix.diagonal (((-t : ℝ) : ℂ) • r_vec))) =
        -t * vecNormSq r_vec := by
      rw [hdiag_inner]
      have hsum : (∑ i : n, star (R i i) * (((-t : ℝ) : ℂ) • r_vec) i) =
          ((-t : ℝ) : ℂ) * ((vecNormSq r_vec : ℝ) : ℂ) := by
        have hself : vecInner r_vec r_vec = ((vecNormSq r_vec : ℝ) : ℂ) := by
          rw [vecInner_self_eq_ofReal, RCLike.ofReal_eq_complex_ofReal]
        rw [← hself, vecInner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, r_vec]
        ring
      rw [hsum]
      simp only [Complex.ofReal_neg, RCLike.re_to_complex, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    have hquad : frobNormSq (bornDataMatrix S U (((-t : ℝ) : ℂ) • r_vec)) = t ^ 2 * Q := by
      have hsmul : bornDataMatrix S U (((-t : ℝ) : ℂ) • r_vec) =
          ((-t : ℝ) : ℂ) • bornDataMatrix S U r_vec := by
        ext a b
        simp only [bornDataMatrix_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsmul]
      dsimp only [Q]
      simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, Complex.norm_mul,
        Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Finset.mul_sum]
    rw [hlin, hquad] at hle
    have hstep : t * vecNormSq r_vec ≤ (1 / 2 : ℝ) * (t ^ 2 * Q) := by linarith
    have hstep2 : vecNormSq r_vec ≤ (1 / 2 : ℝ) * (t * Q) := by nlinarith
    have hbound : t * Q ≤ vecNormSq r_vec := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · intro hdiag x _
    change (1 / 2 : ℝ) * frobNormSq (bornDataMatrix S U δm - Δd) ≤
      (1 / 2 : ℝ) * frobNormSq (bornDataMatrix S U x - Δd)
    have hx : x = δm + (x - δm) := (add_sub_cancel δm x).symm
    rw [hx, hexp (x - δm), hdiag_inner]
    have hzero : (∑ j : n,
        star ((egnSylvesterLHS S U (Matrix.diagonal δm) - egnSylvesterRHS S Δd U) j j) *
          (x - δm) j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hdiag j]
    rw [hzero, map_zero, mul_zero, add_zero]
    have hnonneg : 0 ≤ frobNormSq (bornDataMatrix S U (x - δm)) := frobNormSq_nonneg _
    linarith

/-- Corollary for FWI: `δm : n → ℂ` minimizes the standard Born linearized misfit if and only if
`δm` solves `H_GN δm = -∇E` (`EGN_final_2024.tex`, Section 3.2, lines 270–271). -/
theorem isMinOn_bornMisfit_iff_gaussNewton [Fintype r] [Fintype s] [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ) (δm : n → ℂ) :
    IsMinOn (fun x : n → ℂ =>
        (1 / 2 : ℝ) *
          frobNormSq (bornDataMatrix (receiverGreenMatrix P Δ ω m)
            (sourceWavefieldMatrix Δ ω B m) x -
            dataResidualMatrix P Δ ω B D m)) Set.univ δm ↔
      gnHessianMatrix P Δ ω B m *ᵥ δm = -gnGradientVec P Δ ω B D m := by
  rw [isMinOn_bornMisfit_iff_diag_eq, egnSylvester_diagonal_iff_gaussNewton]

end Section32ExtendedBorn

section Section33FresnelExtraction

variable {n r s : Type*} [Fintype n] [Fintype r] [Fintype s]

/-- Entrywise cross-correlation formula for `Δm = Sᴴ Δdᵉ U` (`EGN_final_2024.tex`, Section 3.3,
lines 330–331): each `(j, k)` entry can be computed independently without forming the full `N × N`
matrix. -/
theorem egnDirectionDeblur_apply [DecidableEq r] [DecidableEq s]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (μS μU : ℝ) (j k : n) :
    egnDirectionDeblur S U Δd μS μU j k =
      ∑ i_r : r, ∑ i_s : s,
        star (S i_r j) * deblurredResidual S U Δd μS μU i_r i_s * U i_s k := by
  simp only [egnDirectionDeblur_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Equation (26)** (`EGN_final_2024.tex`, Section 3.3, eq. `model_update`, lines 339–342):
general weighted symmetric half-offset Fresnel-zone cross-correlation operator computing the
reduced search direction `δm(x)` from source wavefields `u(ω, x - h; x_s)`, radiation pattern
`radPat ω = ∂A(m)/∂m`, adjoint receiver wavefields `v(ω, x + h; x_s)`, and half-offset weight
function `φ(h)`, summed over sources `s`, frequencies `ω ∈ Ω`, and half-offsets `h ∈ H`. -/
noncomputable def fresnelSearchDirection
    {X W : Type*} [AddCommGroup X]
    (Ω : Finset W) (H : Finset X) (φ : X → ℝ)
    (radPat : W → (X → ℂ) → (X → ℂ))
    (u v : W → s → X → ℂ) (x : X) : ℝ :=
  Complex.re
    (∑ i : s, ∑ ω ∈ Ω, ∑ h ∈ H,
      (φ h : ℂ) * star (radPat ω (u ω i) (x - h)) * v ω i (x + h))

omit [Fintype n] [Fintype r] in
theorem fresnelSearchDirection_def
    {X W : Type*} [AddCommGroup X]
    (Ω : Finset W) (H : Finset X) (φ : X → ℝ)
    (radPat : W → (X → ℂ) → (X → ℂ))
    (u v : W → s → X → ℂ) (x : X) :
    fresnelSearchDirection Ω H φ radPat u v x =
      Complex.re
        (∑ i : s, ∑ ω ∈ Ω, ∑ h ∈ H,
          (φ h : ℂ) * star (radPat ω (u ω i) (x - h)) * v ω i (x + h)) := by
  unfold fresnelSearchDirection; rfl

/-- Weighted multi-frequency symmetric half-offset Fresnel-zone extraction from a family of
extended search direction matrices `Δm_ω`:
`∑_{ω ∈ Ω} ∑_{h ∈ H} φ(h) Re(Δm_ω(x + h, x - h))`
(`EGN_final_2024.tex`, Section 3.3, eq. `model_update`, lines 339–356). -/
noncomputable def fresnelWeightedAverage
    {X W : Type*} [AddCommGroup X]
    (Ω : Finset W) (H : Finset X) (φ : X → ℝ)
    (Δm : W → Matrix X X ℂ) (x : X) : ℝ :=
  ∑ ω ∈ Ω, ∑ h ∈ H, φ h * (Δm ω (x + h) (x - h)).re

omit [Fintype n] [Fintype r] [Fintype s] in
theorem fresnelWeightedAverage_def
    {X W : Type*} [AddCommGroup X]
    (Ω : Finset W) (H : Finset X) (φ : X → ℝ)
    (Δm : W → Matrix X X ℂ) (x : X) :
    fresnelWeightedAverage Ω H φ Δm x =
      ∑ ω ∈ Ω, ∑ h ∈ H, φ h * (Δm ω (x + h) (x - h)).re := by
  unfold fresnelWeightedAverage; rfl

/-- **On-the-fly equivalence for Equation (26)** (`EGN_final_2024.tex`, Section 3.3,
lines 339–356): for the frequency-domain Helmholtz operator `A_ω(m) = Δ_ω + ω² diag(m)`
(`∂A_ω/∂m` scaling by `ω²`), forward source wavefield `u_s(ω) = A_ω(m)⁻¹ b_s(ω)`, and
deblurred adjoint receiver wavefield `v_s(ω) = S_ωᴴ δd_sᵉ(ω)`, the weighted symmetric
half-offset cross-correlation `fresnelSearchDirection` equals `fresnelWeightedAverage` of the
damped EGN extended matrices `Δm_ω = S_ωᴴ Δd_ωᵉ U_ω`. -/
theorem fresnelSearchDirection_eq_fresnelWeightedAverage_deblur
    {X : Type*} [Fintype X] [AddCommGroup X] [DecidableEq X] [DecidableEq r] [DecidableEq s]
    (P : ℝ → Matrix r X ℂ) (Δ : ℝ → Matrix X X ℂ)
    (B : ℝ → Matrix X s ℂ) (D : ℝ → Matrix r s ℂ)
    (m : X → ℝ) (μS μU : ℝ) (Ω : Finset ℝ) (H : Finset X) (φ : X → ℝ) (x : X) :
    let S : ℝ → Matrix r X ℂ := fun ω => receiverGreenMatrix (P ω) (Δ ω) (ω : ℂ) m
    let U : ℝ → Matrix s X ℂ := fun ω => sourceWavefieldMatrix (Δ ω) (ω : ℂ) (B ω) m
    let Δd : ℝ → Matrix r s ℂ := fun ω => dataResidualMatrix (P ω) (Δ ω) (ω : ℂ) (B ω) (D ω) m
    let Δd_e : ℝ → Matrix r s ℂ := fun ω => deblurredResidual (S ω) (U ω) (Δd ω) μS μU
    let radPat : ℝ → (X → ℂ) → (X → ℂ) := fun ω f y => ((ω : ℂ) ^ 2) * f y
    let u : ℝ → s → X → ℂ := fun ω i => wavefield (Δ ω) (ω : ℂ) (fun k => B ω k i) m
    let v : ℝ → s → X → ℂ := fun ω i => (S ω)ᴴ *ᵥ (fun i_r => Δd_e ω i_r i)
    fresnelSearchDirection Ω H φ radPat u v x =
      fresnelWeightedAverage Ω H φ
        (fun ω => egnDirectionDeblur (S ω) (U ω) (Δd ω) μS μU) x := by
  intro S U Δd Δd_e radPat u v
  rw [fresnelSearchDirection_def, fresnelWeightedAverage_def]
  simp only [Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hmul :
      ∑ i : s, ((φ h : ℂ) * star (radPat ω (u ω i) (x - h)) * v ω i (x + h)).re =
        φ h * (∑ i : s, star (radPat ω (u ω i) (x - h)) * v ω i (x + h)).re := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
  rw [hmul]
  congr 1
  have hterm : ∀ i : s,
      star (radPat ω (u ω i) (x - h)) * v ω i (x + h) =
        (∑ i_r : r, star (S ω i_r (x + h)) * Δd_e ω i_r i) * U ω i (x - h) := by
    intro i
    have hU : star (radPat ω (u ω i) (x - h)) = U ω i (x - h) := by
      dsimp [radPat, U, u]
      rw [sourceWavefieldMatrix_apply]
      simp [RCLike.star_def]
    have hv : v ω i (x + h) = ∑ i_r : r, star (S ω i_r (x + h)) * Δd_e ω i_r i := by
      simp [v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    rw [hU, hv, mul_comm]
  simp_rw [hterm]
  rw [egnDirectionDeblur_apply]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Fintype n] [Fintype r] [Fintype s] in
/-- **Zero-offset delta-weight specialization of Equation (26)** (`EGN_final_2024.tex`,
Section 5, lines 524–526): taking `H = {0}` with `φ 0 = 1` extracts the diagonal real part
`∑_{ω ∈ Ω} (Δm_ω x x).re`. -/
theorem fresnelWeightedAverage_zero_offset
    {X W : Type*} [AddCommGroup X]
    (Ω : Finset W) (φ : X → ℝ) (hφ : φ 0 = 1)
    (Δm : W → Matrix X X ℂ) (x : X) :
    fresnelWeightedAverage Ω {0} φ Δm x = ∑ ω ∈ Ω, (Δm ω x x).re := by
  simp [fresnelWeightedAverage_def, hφ]

omit [Fintype n] [Fintype r] [Fintype s] in
/-- Symmetry of `fresnelWeightedAverage` for Hermitian extended matrices `Δm_ω`: swapping `x + h`
and `x - h` preserves the real part pointwise. -/
theorem fresnelWeightedAverage_eq_of_isHermitian
    {X W : Type*} [AddCommGroup X]
    (Ω : Finset W) (H : Finset X) (φ : X → ℝ)
    (Δm : W → Matrix X X ℂ) (hherm : ∀ ω ∈ Ω, (Δm ω).IsHermitian) (x : X) :
    fresnelWeightedAverage Ω H φ Δm x =
      ∑ ω ∈ Ω, ∑ h ∈ H, φ h * (Δm ω (x - h) (x + h)).re := by
  rw [fresnelWeightedAverage_def]
  refine Finset.sum_congr rfl fun ω hω => Finset.sum_congr rfl fun h _ => ?_
  have hjk := congrFun (congrFun (hherm ω hω) (x - h)) (x + h)
  rw [Matrix.conjTranspose_apply, RCLike.star_def] at hjk
  have hre : (Δm ω (x + h) (x - h)).re = (Δm ω (x - h) (x + h)).re := by
    have hre1 := congrArg Complex.re hjk
    simpa [Complex.conj_re] using hre1
  rw [hre]

omit [Fintype n] [Fintype r] [Fintype s] in
/-- Symmetry of `fresnelWeightedAverage` under symmetric half-offset set `-h ∈ H ↔ h ∈ H` and
even weight `φ(-h) = φ(h)`. -/
theorem fresnelWeightedAverage_eq_of_symm
    {X W : Type*} [AddCommGroup X]
    (Ω : Finset W) (H : Finset X) (φ : X → ℝ)
    (hH : ∀ h : X, -h ∈ H ↔ h ∈ H) (hφ : ∀ h : X, φ (-h) = φ h)
    (Δm : W → Matrix X X ℂ) (x : X) :
    fresnelWeightedAverage Ω H φ Δm x =
      ∑ ω ∈ Ω, ∑ h ∈ H, φ h * (Δm ω (x - h) (x + h)).re := by
  rw [fresnelWeightedAverage_def]
  refine Finset.sum_congr rfl fun ω _ => ?_
  refine Finset.sum_bij (fun h _ => -h) (fun h hh => (hH h).mpr hh)
    (fun _ _ _ _ heq => neg_injective heq)
    (fun h hh => ⟨-h, (hH h).mpr hh, neg_neg h⟩) fun h _ => ?_
  rw [hφ h, sub_neg_eq_add, ← sub_eq_add_neg x h]

/-- Uniform unweighted single-frequency row-stencil specialization of Fresnel-zone averaging
for a matrix `Δm` (`EGN_final_2024.tex`, Section 3.3, lines 334–339). -/
noncomputable def fresnelAverage (stencil : n → Finset n) (Δm : Matrix n n ℂ) (j : n) : ℝ :=
  ((stencil j).card : ℝ)⁻¹ * ∑ k ∈ stencil j, (Δm j k).re

omit [Fintype n] in
theorem fresnelAverage_def (stencil : n → Finset n) (Δm : Matrix n n ℂ) (j : n) :
    fresnelAverage stencil Δm j =
      ((stencil j).card : ℝ)⁻¹ * ∑ k ∈ stencil j, (Δm j k).re := by
  unfold fresnelAverage; rfl

omit [Fintype n] in
/-- Zero-offset singleton stencil `stencil j = {j}` recovers the real part of the diagonal
`(Δm j j).re`. -/
theorem fresnelAverage_singleton (Δm : Matrix n n ℂ) (j : n) :
    fresnelAverage (fun _ => {j}) Δm j = (Δm j j).re := by
  simp [fresnelAverage_def]

omit [Fintype n] [Fintype r] [Fintype s] in
/-- At a single frequency `Ω = {ω₀}`, zero-offset singleton `fresnelAverage` coincides with the
zero-offset specialization of `fresnelWeightedAverage`. -/
theorem fresnelAverage_singleton_eq_fresnelWeightedAverage
    {X W : Type*} [AddCommGroup X]
    (ω₀ : W) (Δm : W → Matrix X X ℂ) (x : X) :
    fresnelAverage (fun _ => {x}) (Δm ω₀) x =
      fresnelWeightedAverage {ω₀} {0} (fun _ => 1) Δm x := by
  rw [fresnelAverage_singleton, fresnelWeightedAverage_zero_offset _ _ rfl, Finset.sum_singleton]

omit [Fintype n] in
/-- For a Hermitian extended matrix `Δm` (`Δmᴴ = Δm`), row-stencil averaging equals
column-stencil averaging at every point `j`. -/
theorem fresnelAverage_eq_col_average_of_isHermitian
    (stencil : n → Finset n) (Δm : Matrix n n ℂ)
    (hherm : Δm.IsHermitian) (j : n) :
    fresnelAverage stencil Δm j =
      ((stencil j).card : ℝ)⁻¹ * ∑ k ∈ stencil j, (Δm k j).re := by
  rw [fresnelAverage_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hjk := congrFun (congrFun hherm k) j
  rw [Matrix.conjTranspose_apply, RCLike.star_def] at hjk
  have hre1 := congrArg Complex.re hjk
  simp only [Complex.conj_re] at hre1
  exact hre1

/-- For a symmetric stencil relation `k ∈ stencil j ↔ j ∈ stencil k`, the stencil-weighted sum
of `fresnelAverage` is invariant under swapping stencil indices. -/
theorem sum_card_mul_fresnelAverage
    (stencil : n → Finset n) (Δm : Matrix n n ℂ)
    (hsym : ∀ j k : n, k ∈ stencil j ↔ j ∈ stencil k) :
    ∑ j : n, ((stencil j).card : ℝ) * fresnelAverage stencil Δm j =
      ∑ k : n, ∑ j ∈ stencil k, (Δm j k).re := by
  have hcard : ∀ j : n,
      ((stencil j).card : ℝ) * fresnelAverage stencil Δm j = ∑ k ∈ stencil j, (Δm j k).re := by
    intro j
    rw [fresnelAverage_def]
    by_cases hc : (stencil j).card = 0
    · simp [Finset.card_eq_zero.mp hc]
    · have hcR : ((stencil j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
      rw [← mul_assoc, mul_inv_cancel₀ hcR, one_mul]
  simp_rw [hcard]
  classical
  have hswap : ∀ M : n → n → ℝ,
      (∑ j : n, ∑ k ∈ stencil j, M j k) = ∑ k : n, ∑ j ∈ stencil k, M j k := by
    intro M
    have h1 : (∑ j : n, ∑ k ∈ stencil j, M j k) =
        ∑ j : n, ∑ k : n, if k ∈ stencil j then M j k else 0 :=
      Finset.sum_congr rfl fun j _ => by simp [Finset.sum_ite_mem]
    have h2 : (∑ k : n, ∑ j ∈ stencil k, M j k) =
        ∑ k : n, ∑ j : n, if j ∈ stencil k then M j k else 0 :=
      Finset.sum_congr rfl fun k _ => by simp [Finset.sum_ite_mem]
    rw [h1, h2, Finset.sum_comm]
    simp only [hsym]
  exact hswap (fun j k => (Δm j k).re)

/-- Backward-compatible Hermitian specialization of `sum_card_mul_fresnelAverage`. -/
theorem sum_card_mul_fresnelAverage_of_isHermitian
    (stencil : n → Finset n) (Δm : Matrix n n ℂ)
    (hherm : Δm.IsHermitian)
    (hsym : ∀ j k : n, k ∈ stencil j ↔ j ∈ stencil k) :
    ∑ j : n, ((stencil j).card : ℝ) * fresnelAverage stencil Δm j =
      ∑ k : n, ∑ j ∈ stencil k, (Δm j k).re := by
  have _ := hherm
  exact sum_card_mul_fresnelAverage stencil Δm hsym

end Section33FresnelExtraction

section Section34StepLength

variable {n r s : Type*} [Fintype n] [Fintype r] [Fintype s]

/-- Line-search model update `m_{k+1} = m_k + α • δm` (`EGN_final_2024.tex`, eq. (6), line 170). -/
def modelUpdate (m δm : n → ℝ) (α : ℝ) : n → ℝ :=
  m + α • δm

omit [Fintype n] in
theorem modelUpdate_def (m δm : n → ℝ) (α : ℝ) :
    modelUpdate m δm α = m + α • δm := by
  unfold modelUpdate; rfl

omit [Fintype n] in
@[simp]
theorem modelUpdate_zero (m δm : n → ℝ) :
    modelUpdate m δm 0 = m := by
  simp [modelUpdate_def]

/-- Real-projected fixed-point step-length map `φ(α)` (`EGN_final_2024.tex`, Section 3.4,
eq. `fixedpoint`, line 370), taking `RCLike.re` on both complex Frobenius inner products so
`φ(α) : ℝ`. -/
noncomputable def stepLengthPhi [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m δm : n → ℝ) (α : ℝ) : ℝ :=
  let δmC : n → ℂ := fun j => (δm j : ℂ)
  let Bα := bornDataMatrix (receiverGreenMatrix P Δ ω (modelUpdate m δm α))
    (sourceWavefieldMatrix Δ ω B (modelUpdate m δm α)) δmC
  let B0 := bornDataMatrix (receiverGreenMatrix P Δ ω m)
    (sourceWavefieldMatrix Δ ω B (modelUpdate m δm α)) δmC
  RCLike.re (frobInner Bα (dataResidualMatrix P Δ ω B D m)) /
    RCLike.re (frobInner Bα B0)

theorem stepLengthPhi_def [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m δm : n → ℝ) (α : ℝ) :
    stepLengthPhi P Δ ω B D m δm α =
      RCLike.re (frobInner
        (bornDataMatrix (receiverGreenMatrix P Δ ω (modelUpdate m δm α))
          (sourceWavefieldMatrix Δ ω B (modelUpdate m δm α)) (fun j => (δm j : ℂ)))
        (dataResidualMatrix P Δ ω B D m)) /
      RCLike.re (frobInner
        (bornDataMatrix (receiverGreenMatrix P Δ ω (modelUpdate m δm α))
          (sourceWavefieldMatrix Δ ω B (modelUpdate m δm α)) (fun j => (δm j : ℂ)))
        (bornDataMatrix (receiverGreenMatrix P Δ ω m)
          (sourceWavefieldMatrix Δ ω B (modelUpdate m δm α)) (fun j => (δm j : ℂ)))) := by
  unfold stepLengthPhi; rfl

/-- Fixed-point iteration `α_{l+1} = φ(α_l)` starting from `α_0 = 0` (`EGN_final_2024.tex`,
Section 3.4, eq. `FPT`, line 383). -/
noncomputable def stepLengthIter [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m δm : n → ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => stepLengthPhi P Δ ω B D m δm (stepLengthIter P Δ ω B D m δm l)

@[simp]
theorem stepLengthIter_zero [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m δm : n → ℝ) :
    stepLengthIter P Δ ω B D m δm 0 = 0 := by
  simp [stepLengthIter]

@[simp]
theorem stepLengthIter_succ [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m δm : n → ℝ) (l : ℕ) :
    stepLengthIter P Δ ω B D m δm (l + 1) =
      stepLengthPhi P Δ ω B D m δm (stepLengthIter P Δ ω B D m δm l) := by
  simp [stepLengthIter]

/-- **Exact line-search derivative along `α ↦ m + α • δm`** (`EGN_final_2024.tex`, Section 3.4,
line 369): whenever `A(m)` and `A(m + α • δm)` are invertible, `t ↦ E(m + t • δm)` is
differentiable at `α` with derivative
`Re ⟨-(S(α) diag(δm) U(α)ᴴ), Δd - α • (S(0) diag(δm) U(α)ᴴ)⟩_F`. -/
theorem hasDerivAt_misfitObjective_line [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m δm : n → ℝ) (α : ℝ)
    (hA0 : IsUnit (helmholtzMatrix Δ ω m))
    (hAα : IsUnit (helmholtzMatrix Δ ω (m + α • δm))) :
    HasDerivAt (fun t : ℝ => misfitObjective P Δ ω B D (m + t • δm))
      (RCLike.re (frobInner
        (-(receiverGreenMatrix P Δ ω (m + α • δm) *
          Matrix.diagonal (fun j => (δm j : ℂ)) *
          (sourceWavefieldMatrix Δ ω B (m + α • δm))ᴴ))
        (dataResidualMatrix P Δ ω B D m -
          α • (receiverGreenMatrix P Δ ω m *
            Matrix.diagonal (fun j => (δm j : ℂ)) *
            (sourceWavefieldMatrix Δ ω B (m + α • δm))ᴴ)))) α := by
  have hline : HasDerivAt (fun t : ℝ => m + t • δm) δm α := by
    simpa using ((hasDerivAt_id α).smul_const δm).const_add m
  have hf := (hasFDerivAt_misfitObjective P Δ ω B D (m + α • δm) hAα).comp_hasDerivAt α hline
  refine hf.congr_deriv ?_
  set mα := m + α • δm
  have hsum_vec :
      (∑ i : s,
        LinearMap.toContinuousLinearMap
          { toFun := fun δm : n → ℝ =>
              RCLike.re (vecInner (fun j => (δm j : ℂ))
                ((jacobianMatrix P Δ ω (fun k => B k i) mα)ᴴ *ᵥ
                  dataResidual P Δ ω (fun k => B k i) (fun k => D k i) mα))
            map_add' := fun x y => by
              have hxy : (fun j => ((x + y) j : ℂ)) =
                  (fun j => (x j : ℂ)) + (fun j => (y j : ℂ)) := by ext j; simp
              rw [hxy, vecInner_add_left, map_add]
            map_smul' := fun (c : ℝ) (x : n → ℝ) => by
              have hcx : (fun j => ((c • x) j : ℂ)) = (c : ℂ) • (fun j => (x j : ℂ)) := by
                ext j; simp
              rw [hcx, vecInner_smul_left]
              simp only [RCLike.star_def, Complex.conj_ofReal, RCLike.re_to_complex,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                RingHom.id_apply, smul_eq_mul] }) δm =
      RCLike.re (vecInner (fun j => (δm j : ℂ)) (gnGradientVec P Δ ω B D mα)) := by
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, LinearMap.coe_mk,
      AddHom.coe_mk, gnGradientVec_def, ← map_sum]
    congr 1
    simp only [vecInner_apply, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  -- Rewrite `vecInner δm (gnGradientVec mα)` as a Frobenius inner product
  have hgrad_frob :
      vecInner (fun j => (δm j : ℂ)) (gnGradientVec P Δ ω B D mα) =
        frobInner
          (-(receiverGreenMatrix P Δ ω mα *
            Matrix.diagonal (fun j => (δm j : ℂ)) *
            (sourceWavefieldMatrix Δ ω B mα)ᴴ))
          (dataResidualMatrix P Δ ω B D mα) := by
    rw [vecInner_apply]
    simp_rw [gnGradientVec_apply_eq_diag]
    rw [frobInner_neg_left,
      frobInner_mul_conjTranspose_right (receiverGreenMatrix P Δ ω mα *
        Matrix.diagonal (fun j => (δm j : ℂ))) (sourceWavefieldMatrix Δ ω B mα)
        (dataResidualMatrix P Δ ω B D mα),
      frobInner_mul_left (receiverGreenMatrix P Δ ω mα)
        (Matrix.diagonal (fun j => (δm j : ℂ)))
        (dataResidualMatrix P Δ ω B D mα * sourceWavefieldMatrix Δ ω B mα),
      ← Matrix.mul_assoc]
    simp only [frobInner_apply, Matrix.diagonal_apply, RCLike.star_def, Complex.conj_ofReal,
      mul_neg, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  -- Expand `dataResidualMatrix mα` via exact secant perturbation `forwardMatrix_sub_eq`
  have hres_secant :
      dataResidualMatrix P Δ ω B D mα =
        dataResidualMatrix P Δ ω B D m -
          α • (receiverGreenMatrix P Δ ω m *
            Matrix.diagonal (fun j => (δm j : ℂ)) *
            (sourceWavefieldMatrix Δ ω B mα)ᴴ) := by
    have hsec := forwardMatrix_sub_eq P Δ ω B m (α • δm) hA0 hAα
    have hdiag_smul : Matrix.diagonal (fun j => ((α • δm) j : ℂ)) =
        (α : ℂ) • Matrix.diagonal (fun j => (δm j : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag_smul, Matrix.mul_smul, Matrix.smul_mul] at hsec
    calc dataResidualMatrix P Δ ω B D (m + α • δm)
        = (forwardMatrix P Δ ω B m - D) +
            (forwardMatrix P Δ ω B (m + α • δm) - forwardMatrix P Δ ω B m) := by
            simp only [dataResidualMatrix_def]
            abel
      _ = dataResidualMatrix P Δ ω B D m -
            α • (receiverGreenMatrix P Δ ω m *
              Matrix.diagonal (fun j => (δm j : ℂ)) *
              (sourceWavefieldMatrix Δ ω B (m + α • δm))ᴴ) := by
            have hreal_smul : ∀ M : Matrix r s ℂ, (α : ℂ) • M = α • M := fun M => by
              ext i j; simp [Complex.real_smul]
            rw [← dataResidualMatrix_def, hsec, ← sub_eq_add_neg, hreal_smul]
  exact hsum_vec.trans (by rw [hgrad_frob, hres_secant])

/-- **Line-search stationarity fixed-point equivalence** (`EGN_final_2024.tex`, Section 3.4,
eq. `fixedpoint`, line 370): when the denominator of `φ(α)` is nonzero,
`deriv (fun t => E(m + t • δm)) α = 0` if and only if `α = stepLengthPhi P Δ ω B D m δm α`. -/
theorem hasDerivAt_misfitObjective_line_eq_zero_iff [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m δm : n → ℝ) (α : ℝ)
    (hA0 : IsUnit (helmholtzMatrix Δ ω m))
    (hAα : IsUnit (helmholtzMatrix Δ ω (m + α • δm)))
    (hden : RCLike.re (frobInner
      (bornDataMatrix (receiverGreenMatrix P Δ ω (modelUpdate m δm α))
        (sourceWavefieldMatrix Δ ω B (modelUpdate m δm α)) (fun j => (δm j : ℂ)))
      (bornDataMatrix (receiverGreenMatrix P Δ ω m)
        (sourceWavefieldMatrix Δ ω B (modelUpdate m δm α)) (fun j => (δm j : ℂ)))) ≠ 0) :
    deriv (fun t : ℝ => misfitObjective P Δ ω B D (m + t • δm)) α = 0 ↔
      α = stepLengthPhi P Δ ω B D m δm α := by
  rw [(hasDerivAt_misfitObjective_line P Δ ω B D m δm α hA0 hAα).deriv, stepLengthPhi_def]
  set Bα := bornDataMatrix (receiverGreenMatrix P Δ ω (modelUpdate m δm α))
    (sourceWavefieldMatrix Δ ω B (modelUpdate m δm α)) (fun j => (δm j : ℂ))
  set B0 := bornDataMatrix (receiverGreenMatrix P Δ ω m)
    (sourceWavefieldMatrix Δ ω B (modelUpdate m δm α)) (fun j => (δm j : ℂ))
  set Δd := dataResidualMatrix P Δ ω B D m
  have hBα : receiverGreenMatrix P Δ ω (m + α • δm) *
      Matrix.diagonal (fun j => (δm j : ℂ)) *
      (sourceWavefieldMatrix Δ ω B (m + α • δm))ᴴ = Bα := rfl
  have hB0 : receiverGreenMatrix P Δ ω m *
      Matrix.diagonal (fun j => (δm j : ℂ)) *
      (sourceWavefieldMatrix Δ ω B (m + α • δm))ᴴ = B0 := rfl
  rw [hBα, hB0]
  have hsmulB0 : α • B0 = (α : ℂ) • B0 := by
    ext i j; simp [Complex.real_smul]
  rw [hsmulB0, frobInner_neg_left, frobInner_sub_right, frobInner_smul_right, map_neg, map_sub]
  have hre_smul : RCLike.re ((α : ℂ) * frobInner Bα B0) = α * RCLike.re (frobInner Bα B0) := by
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre_smul]
  constructor
  · intro h0
    have heq : α * RCLike.re (frobInner Bα B0) = RCLike.re (frobInner Bα Δd) := by linarith
    exact (eq_div_iff hden).mpr heq
  · intro hα
    have heq : α * RCLike.re (frobInner Bα B0) = RCLike.re (frobInner Bα Δd) :=
      (eq_div_iff hden).mp hα
    linarith

/-- **Recovery of Pratt's (1998) Gauss-Newton step length at the first fixed-point iterate**
(`EGN_final_2024.tex`, Section 3.4, line 387): starting from `α_0 = 0`,
`α_1 = - Re ⟨δm, ∇E(m)⟩ / ‖S(m) diag(δm) U(m)ᴴ‖_F²`. -/
theorem stepLengthIter_one_eq_pratt [DecidableEq n]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m δm : n → ℝ) :
    stepLengthIter P Δ ω B D m δm 1 =
      -RCLike.re (vecInner (fun j => (δm j : ℂ)) (gnGradientVec P Δ ω B D m)) /
        frobNormSq (bornDataMatrix (receiverGreenMatrix P Δ ω m)
          (sourceWavefieldMatrix Δ ω B m) (fun j => (δm j : ℂ))) := by
  rw [stepLengthIter_succ, stepLengthIter_zero, stepLengthPhi_def, modelUpdate_zero]
  set S := receiverGreenMatrix P Δ ω m
  set U := sourceWavefieldMatrix Δ ω B m
  set Δd := dataResidualMatrix P Δ ω B D m
  set δmC : n → ℂ := fun j => (δm j : ℂ)
  have hden : RCLike.re (frobInner (bornDataMatrix S U δmC) (bornDataMatrix S U δmC)) =
      frobNormSq (bornDataMatrix S U δmC) := by
    rw [frobInner_self_eq_ofReal, RCLike.ofReal_re]
  have hnum : frobInner (bornDataMatrix S U δmC) Δd =
      -vecInner δmC (gnGradientVec P Δ ω B D m) := by
    rw [bornDataMatrix_def,
      frobInner_mul_conjTranspose_right (S * Matrix.diagonal δmC) U Δd,
      frobInner_mul_left S (Matrix.diagonal δmC) (Δd * U),
      ← Matrix.mul_assoc, vecInner_apply]
    simp_rw [gnGradientVec_apply_eq_diag]
    simp only [frobInner_apply, Matrix.diagonal_apply, mul_neg, Finset.sum_neg_distrib]
    rw [neg_neg]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm : ∀ x : n,
        star (if x = j then δmC x else 0) * (Sᴴ * Δd * U) x j =
          if x = j then star (δmC x) * (Sᴴ * Δd * U) x j else 0 := fun x => by
      split_ifs <;> simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hden, hnum, map_neg]

end Section34StepLength

section Section35And36RandomizedEGN

variable {n r s p q : Type*} [Fintype n] [Fintype r] [Fintype s] [Fintype p] [Fintype q]

/-- Sketched receiver-side Green function matrix `S_Π = Π_rᴴ * S` (`EGN_final_2024.tex`,
Section 3.5, line 397). -/
def sketchedReceiverGreen (PiR : Matrix r p ℂ) (S : Matrix r n ℂ) : Matrix p n ℂ :=
  PiRᴴ * S

omit [Fintype n] [Fintype p] in
theorem sketchedReceiverGreen_def (PiR : Matrix r p ℂ) (S : Matrix r n ℂ) :
    sketchedReceiverGreen PiR S = PiRᴴ * S := by
  unfold sketchedReceiverGreen; rfl

/-- Sketched source-side wavefield matrix `U_Π = Π_sᴴ * U` (`EGN_final_2024.tex`,
Section 3.5, line 397). -/
def sketchedSourceWavefield (PiS : Matrix s q ℂ) (U : Matrix s n ℂ) : Matrix q n ℂ :=
  PiSᴴ * U

omit [Fintype n] [Fintype q] in
theorem sketchedSourceWavefield_def (PiS : Matrix s q ℂ) (U : Matrix s n ℂ) :
    sketchedSourceWavefield PiS U = PiSᴴ * U := by
  unfold sketchedSourceWavefield; rfl

/-- Doubly-sketched data residual matrix `Δd_Π = Π_rᴴ * Δd * Π_s` (`EGN_final_2024.tex`,
Section 3.5, line 398). -/
def sketchedResidual (PiR : Matrix r p ℂ) (PiS : Matrix s q ℂ) (Δd : Matrix r s ℂ) :
    Matrix p q ℂ :=
  PiRᴴ * Δd * PiS

omit [Fintype p] [Fintype q] in
theorem sketchedResidual_def (PiR : Matrix r p ℂ) (PiS : Matrix s q ℂ) (Δd : Matrix r s ℂ) :
    sketchedResidual PiR PiS Δd = PiRᴴ * Δd * PiS := by
  unfold sketchedResidual; rfl

omit [Fintype p] [Fintype q] in
/-- Sketched extended Born operator (`EGN_final_2024.tex`, Section 3.5, eq. `Extended_GNr`,
line 401): `S_Π * Δm * U_Πᴴ = Π_rᴴ * (S * Δm * Uᴴ) * Π_s`. -/
theorem extendedBornDataMatrix_sketched
    (PiR : Matrix r p ℂ) (PiS : Matrix s q ℂ)
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δm : Matrix n n ℂ) :
    extendedBornDataMatrix (sketchedReceiverGreen PiR S) (sketchedSourceWavefield PiS U) Δm =
      sketchedResidual PiR PiS (extendedBornDataMatrix S U Δm) := by
  simp only [extendedBornDataMatrix_def, sketchedReceiverGreen_def, sketchedSourceWavefield_def,
    sketchedResidual_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Exact recovery of the EGN Sylvester left-hand side when `Π_r * Π_rᴴ = 1` and
`Π_s * Π_sᴴ = 1`. -/
theorem egnSylvesterLHS_sketched_eq_of_isometry [DecidableEq r] [DecidableEq s]
    (PiR : Matrix r p ℂ) (PiS : Matrix s q ℂ)
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δm : Matrix n n ℂ)
    (hPiR : PiR * PiRᴴ = 1) (hPiS : PiS * PiSᴴ = 1) :
    egnSylvesterLHS (sketchedReceiverGreen PiR S) (sketchedSourceWavefield PiS U) Δm =
      egnSylvesterLHS S U Δm := by
  simp only [egnSylvesterLHS_def, sketchedReceiverGreen_def, sketchedSourceWavefield_def,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc Sᴴ * PiR * (PiRᴴ * S) * Δm * (Uᴴ * PiS) * (PiSᴴ * U)
      = Sᴴ * (PiR * PiRᴴ) * S * Δm * Uᴴ * (PiS * PiSᴴ) * U := by
          simp only [Matrix.mul_assoc]
    _ = Sᴴ * S * Δm * Uᴴ * U := by
          rw [hPiR, hPiS, Matrix.mul_one, Matrix.mul_one]

omit [Fintype n] in
/-- Exact recovery of the EGN Sylvester right-hand side when `Π_r * Π_rᴴ = 1` and
`Π_s * Π_sᴴ = 1`. -/
theorem egnSylvesterRHS_sketched_eq_of_isometry [DecidableEq r] [DecidableEq s]
    (PiR : Matrix r p ℂ) (PiS : Matrix s q ℂ)
    (S : Matrix r n ℂ) (Δd : Matrix r s ℂ) (U : Matrix s n ℂ)
    (hPiR : PiR * PiRᴴ = 1) (hPiS : PiS * PiSᴴ = 1) :
    egnSylvesterRHS (sketchedReceiverGreen PiR S) (sketchedResidual PiR PiS Δd)
      (sketchedSourceWavefield PiS U) = egnSylvesterRHS S Δd U := by
  simp only [egnSylvesterRHS_def, sketchedReceiverGreen_def, sketchedSourceWavefield_def,
    sketchedResidual_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc Sᴴ * PiR * (PiRᴴ * Δd * PiS) * (PiSᴴ * U)
      = Sᴴ * (PiR * PiRᴴ) * Δd * (PiS * PiSᴴ) * U := by
          simp only [Matrix.mul_assoc]
    _ = Sᴴ * Δd * U := by
          rw [hPiR, hPiS, Matrix.mul_one, Matrix.mul_one]

/-- Exact recovery of the damped EGN direction when `Π_r * Π_rᴴ = 1` and `Π_s * Π_sᴴ = 1`. -/
theorem egnDirectionNormal_sketched_eq_of_isometry [DecidableEq n] [DecidableEq r] [DecidableEq s]
    (PiR : Matrix r p ℂ) (PiS : Matrix s q ℂ)
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (μS μU : ℝ)
    (hPiR : PiR * PiRᴴ = 1) (hPiS : PiS * PiSᴴ = 1) :
    egnDirectionNormal (sketchedReceiverGreen PiR S) (sketchedSourceWavefield PiS U)
      (sketchedResidual PiR PiS Δd) μS μU = egnDirectionNormal S U Δd μS μU := by
  have hS : (sketchedReceiverGreen PiR S)ᴴ * sketchedReceiverGreen PiR S = Sᴴ * S := by
    simp only [sketchedReceiverGreen_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc Sᴴ * PiR * (PiRᴴ * S) = Sᴴ * (PiR * PiRᴴ) * S := by simp only [Matrix.mul_assoc]
      _ = Sᴴ * S := by rw [hPiR, Matrix.mul_one]
  have hU : (sketchedSourceWavefield PiS U)ᴴ * sketchedSourceWavefield PiS U = Uᴴ * U := by
    simp only [sketchedSourceWavefield_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * PiS * (PiSᴴ * U) = Uᴴ * (PiS * PiSᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hPiS, Matrix.mul_one]
  have hRHS := egnSylvesterRHS_sketched_eq_of_isometry PiR PiS S Δd U hPiR hPiS
  simp only [egnSylvesterRHS_def] at hRHS
  simp only [egnDirectionNormal_def, hS, hU]
  calc (Sᴴ * S + (μS : ℂ) • 1)⁻¹ * (sketchedReceiverGreen PiR S)ᴴ *
        sketchedResidual PiR PiS Δd * sketchedSourceWavefield PiS U *
        (Uᴴ * U + (μU : ℂ) • 1)⁻¹
      = (Sᴴ * S + (μS : ℂ) • 1)⁻¹ *
          ((sketchedReceiverGreen PiR S)ᴴ * sketchedResidual PiR PiS Δd *
            sketchedSourceWavefield PiS U) *
          (Uᴴ * U + (μU : ℂ) • 1)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (Sᴴ * S + (μS : ℂ) • 1)⁻¹ * (Sᴴ * Δd * U) * (Uᴴ * U + (μU : ℂ) • 1)⁻¹ := by
          rw [hRHS]
    _ = (Sᴴ * S + (μS : ℂ) • 1)⁻¹ * Sᴴ * Δd * U * (Uᴴ * U + (μU : ℂ) • 1)⁻¹ := by
          simp only [Matrix.mul_assoc]

/-- Identity-sketch specialization (`Π_r = 1`, `Π_s = 1`) recovers the exact EGN direction. -/
theorem egnDirectionNormal_sketched_one [DecidableEq n] [DecidableEq r] [DecidableEq s]
    (S : Matrix r n ℂ) (U : Matrix s n ℂ) (Δd : Matrix r s ℂ) (μS μU : ℝ) :
    egnDirectionNormal (sketchedReceiverGreen (1 : Matrix r r ℂ) S)
      (sketchedSourceWavefield (1 : Matrix s s ℂ) U)
      (sketchedResidual (1 : Matrix r r ℂ) (1 : Matrix s s ℂ) Δd) μS μU =
      egnDirectionNormal S U Δd μS μU :=
  egnDirectionNormal_sketched_eq_of_isometry 1 1 S U Δd μS μU
    (by simp) (by simp)

private noncomputable def mulLeftRightCLM {a b c d : Type*} [Fintype b] [Fintype c]
    (A : Matrix a b ℂ) (B : Matrix c d ℂ) :
    Matrix b c ℂ →L[ℂ] Matrix a d ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => A * X * B
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        rfl }

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- **Unbiasedness of sketched receiver Gramian** (`EGN_final_2024.tex`, Section 3.5, line 395):
if `𝔼[Π_r Π_rᴴ] = I`, then `𝔼[S_Πᴴ S_Π] = Sᴴ S`. -/
theorem integral_sketchedReceiverGreen_gram {Ω : Type*} [MeasureSpace Ω] [DecidableEq r]
    (PiR : Ω → Matrix r p ℂ) (S : Matrix r n ℂ)
    (hInt : Integrable (fun ω : Ω => PiR ω * (PiR ω)ᴴ))
    (hIso : (∫ ω : Ω, PiR ω * (PiR ω)ᴴ) = 1) :
    (∫ ω : Ω, (sketchedReceiverGreen (PiR ω) S)ᴴ * sketchedReceiverGreen (PiR ω) S) =
      Sᴴ * S := by
  have heq :
      (fun ω : Ω => (sketchedReceiverGreen (PiR ω) S)ᴴ * sketchedReceiverGreen (PiR ω) S) =
      fun ω => mulLeftRightCLM Sᴴ S (PiR ω * (PiR ω)ᴴ) := by
    ext ω
    simp only [sketchedReceiverGreen_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mulLeftRightCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
  rw [heq]
  exact ((mulLeftRightCLM Sᴴ S).integral_comp_comm hInt).trans (by
    rw [hIso]
    change Sᴴ * (1 : Matrix r r ℂ) * S = Sᴴ * S
    simp)

/-- **Unbiasedness of sketched source Gramian** (`EGN_final_2024.tex`, Section 3.5, line 395):
if `𝔼[Π_s Π_sᴴ] = I`, then `𝔼[U_Πᴴ U_Π] = Uᴴ U`. -/
theorem integral_sketchedSourceWavefield_gram {Ω : Type*} [MeasureSpace Ω] [DecidableEq s]
    (PiS : Ω → Matrix s q ℂ) (U : Matrix s n ℂ)
    (hInt : Integrable (fun ω : Ω => PiS ω * (PiS ω)ᴴ))
    (hIso : (∫ ω : Ω, PiS ω * (PiS ω)ᴴ) = 1) :
    (∫ ω : Ω, (sketchedSourceWavefield (PiS ω) U)ᴴ * sketchedSourceWavefield (PiS ω) U) =
      Uᴴ * U := by
  have heq :
      (fun ω : Ω =>
        (sketchedSourceWavefield (PiS ω) U)ᴴ * sketchedSourceWavefield (PiS ω) U) =
      fun ω => mulLeftRightCLM Uᴴ U (PiS ω * (PiS ω)ᴴ) := by
    ext ω
    simp only [sketchedSourceWavefield_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mulLeftRightCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
  rw [heq]
  exact ((mulLeftRightCLM Uᴴ U).integral_comp_comm hInt).trans (by
    rw [hIso]
    change Uᴴ * (1 : Matrix s s ℂ) * U = Uᴴ * U
    simp)

/-- **Unbiasedness of doubly-sketched EGN right-hand side** (`EGN_final_2024.tex`, Section 3.5,
eq. `Extended_GNr`): when independent receiver and source sketches satisfy
`𝔼[Π_r Π_rᴴ Δd Π_s Π_sᴴ] = Δd`, `𝔼[S_Πᴴ Δd_Π U_Π] = Sᴴ Δd U`. -/
theorem integral_egnSylvesterRHS_sketched {Ω : Type*} [MeasureSpace Ω]
    (PiR : Ω → Matrix r p ℂ) (PiS : Ω → Matrix s q ℂ)
    (S : Matrix r n ℂ) (Δd : Matrix r s ℂ) (U : Matrix s n ℂ)
    (hInt : Integrable (fun ω : Ω => PiR ω * (PiR ω)ᴴ * Δd * PiS ω * (PiS ω)ᴴ))
    (hBilin : (∫ ω : Ω, PiR ω * (PiR ω)ᴴ * Δd * PiS ω * (PiS ω)ᴴ) = Δd) :
    (∫ ω : Ω,
      egnSylvesterRHS (sketchedReceiverGreen (PiR ω) S)
        (sketchedResidual (PiR ω) (PiS ω) Δd)
        (sketchedSourceWavefield (PiS ω) U)) =
      egnSylvesterRHS S Δd U := by
  have heq :
      (fun ω : Ω =>
        egnSylvesterRHS (sketchedReceiverGreen (PiR ω) S)
          (sketchedResidual (PiR ω) (PiS ω) Δd)
          (sketchedSourceWavefield (PiS ω) U)) =
      fun ω => mulLeftRightCLM Sᴴ U (PiR ω * (PiR ω)ᴴ * Δd * PiS ω * (PiS ω)ᴴ) := by
    ext ω
    simp only [egnSylvesterRHS_def, sketchedReceiverGreen_def, sketchedResidual_def,
      sketchedSourceWavefield_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      mulLeftRightCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_assoc]
  rw [heq]
  exact ((mulLeftRightCLM Sᴴ U).integral_comp_comm hInt).trans (by
    rw [hBilin]
    rw [egnSylvesterRHS_def]
    rfl)

end

/-- Total wave-equation solves per iteration in deterministic EGN (`N_s` forward solves for
`H_s` and data residuals plus `N_r` backward solves for `H_r`, `EGN_final_2024.tex`, Section 3.6,
lines 408–409). -/
def deterministicEGNSolves (Ns Nr : ℕ) : ℕ :=
  Ns + Nr

omit [Fintype n] [Fintype r] [Fintype s] [Fintype p] [Fintype q] in
theorem deterministicEGNSolves_def (Ns Nr : ℕ) :
    deterministicEGNSolves Ns Nr = Ns + Nr := by
  unfold deterministicEGNSolves; rfl

/-- Total wave-equation solves per iteration in receiver-sketched randomized EGN (`N_s` forward
solves plus `N_p` backward solves for sketched `H_r`, `EGN_final_2024.tex`, Section 3.6,
line 410). -/
def randomizedEGNSolves (Ns Np : ℕ) : ℕ :=
  Ns + Np

omit [Fintype n] [Fintype r] [Fintype s] [Fintype p] [Fintype q] in
theorem randomizedEGNSolves_def (Ns Np : ℕ) :
    randomizedEGNSolves Ns Np = Ns + Np := by
  unfold randomizedEGNSolves; rfl

/-- Receiver sketching reduces the total wave-equation solve count by `N_r - N_p` whenever
`N_p ≤ N_r` (`EGN_final_2024.tex`, Section 3.6, lines 409–410). -/
theorem deterministicEGNSolves_sub_randomizedEGNSolves (Ns Nr Np : ℕ) :
    deterministicEGNSolves Ns Nr - randomizedEGNSolves Ns Np = Nr - Np := by
  simp only [deterministicEGNSolves, randomizedEGNSolves]
  omega

theorem randomizedEGNSolves_le_deterministicEGNSolves (Ns Nr Np : ℕ) (h : Np ≤ Nr) :
    randomizedEGNSolves Ns Np ≤ deterministicEGNSolves Ns Nr := by
  simp [deterministicEGNSolves, randomizedEGNSolves]
  omega

end Section35And36RandomizedEGN

end Papers.arxiv_2302_04124
