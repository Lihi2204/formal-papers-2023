module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Faouzi Bellili, Amine
   Mezghani, Josef A. Nossek, "Physically Consistent Models for Intelligent Reflective
   Surface-assisted Communications under Mutual Coupling and Element Size Constraint",
   arXiv:2302.11130 (v1), https://arxiv.org/abs/2302.11130v1. Copyright (c) 2023 Mohamed Akrout,
   Faouzi Bellili, Amine Mezghani, Josef A. Nossek; notice: "This work was supported by the
   Discovery Grants Program of the Natural Sciences and Engineering Research Council of Canada
   (NSERC) and Futurewei Technologies." Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianLogDet
public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.Channel
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Multi-Port IRS-Assisted MIMO Channel Model and Achievable Rate

This file formalizes the multi-port circuit-theoretic channel model, unilateral approximation,
end-to-end input-output voltage relationship, auxiliary channel matrices, matched-impedance
specialization, and achievable rate from Section III and Section V of Akrout, Bellili, Mezghani,
and Nossek, *Physically Consistent Models for Intelligent Reflective Surface-assisted
Communications under Mutual Coupling and Element Size Constraint* (`arXiv:2302.11130v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_11130.multiportVec`: stacked multi-port voltage or current vector across
  transmit (`ιT`), IRS (`ιS`), and receive (`ιR`) ports.
* `Papers.arxiv_2302_11130.jointImpedanceMatrix`: the `(N_T + N_S + N_R) × (N_T + N_S + N_R)`
  block impedance matrix `Z_MIMO^IRS(f)` of the IRS-assisted MIMO multi-port network.
* `Papers.arxiv_2302_11130.multiportOhmLaw_iff`: equivalence between the block multi-port Ohm's
  law equation and the coupled three-port subsystem equations.
* `Papers.arxiv_2302_11130.isSymm_jointImpedanceMatrix_iff`: reciprocity characterization of
  symmetry of `Z_MIMO^IRS(f)` in terms of self-impedance symmetry and pairwise transimpedance
  transposition.
* `Papers.arxiv_2302_11130.frobeniusNorm` and
  `Papers.arxiv_2302_11130.frobeniusNorm_reciprocity_eq`: matrix Frobenius norm and norm
  equalities under antenna reciprocity.
* `Papers.arxiv_2302_11130.multiportOhmLaw_unilateral_iff`: multi-port Ohm's law under the
  far-field unilateral approximation (`Z_TR = 0`, `Z_TS = 0`, `Z_SR = 0`).
* `Papers.arxiv_2302_11130.irsLoadMatrix` and `Papers.arxiv_2302_11130.pureReactanceVec`:
  diagonal IRS tunable load matrix `Z_IRS(f) = diag(z_IRS)` and purely reactive loads `j X`.
* `Papers.arxiv_2302_11130.channelMatrix` and
  `Papers.arxiv_2302_11130.input_output_relationship_of_unilateral_circuit`: end-to-end MIMO
  channel matrix `H(f)` and derivation of `v_L = H(f) v_G` from the unilateral multi-port circuit
  and generator/IRS/load termination equations.
* `Papers.arxiv_2302_11130.auxMatrixA`, `Papers.arxiv_2302_11130.auxMatrixB`,
  `Papers.arxiv_2302_11130.auxMatrixC`, `Papers.arxiv_2302_11130.channelMatrixABC`, and
  `Papers.arxiv_2302_11130.channelMatrix_eq_channelMatrixABC`: auxiliary matrices `A, B, C` and
  reduced channel parameterization `H(z_IRS) = A - B (diag(z_IRS) + Z_S)⁻¹ C`.
* `Papers.arxiv_2302_11130.channelMatrix_of_matched_no_direct_link`: matched-impedance and
  blocked-direct-link specialization of `A, B, C` and `H`.
* `Papers.arxiv_2302_11130.transmitCovariance`,
  `Papers.arxiv_2302_11130.signalPlusNoiseMatrix`,
  `Papers.arxiv_2302_11130.achievableRate`,
  `Papers.arxiv_2302_11130.achievableRate_eq_mimoInstCapacity`, and
  `Papers.arxiv_2302_11130.achievableRate_eq_sum_eigenvalues`: normalized isotropic transmit
  covariance `R_T = I_{N_T} / N_T`, signal-plus-noise matrix `I + H R_T Hᴴ`, positive-definiteness
  and determinant lower bound `1 ≤ re(det(I + H R_T Hᴴ))`, achievable rate `C(z_IRS)`, and
  bridges to `InformationTheory.mimoInstCapacity`.

## Source correspondence

* Section III, Eq. (3) (`eq:siso-V=ZI`), Fig. 4 (`fig:channel-equivalent-circuit-model`),
  Fig. 5 (`fig:channel-circuit-models`) -> `multiportVec`, `jointImpedanceMatrix`,
  `multiportOhmLaw_iff`, `isSymm_jointImpedanceMatrix_iff`, `isSymm_jointImpedanceMatrix`.
* Section I notation (`∥A∥_F`) and Section III, Eqs. (4a)-(4c) (`eq:unilateral-approx`) ->
  `frobeniusNorm`, `frobeniusNorm_transpose`, `frobeniusNorm_reciprocity_eq`,
  `multiportOhmLaw_unilateral_iff`.
* Section III-B, Eqs. (7)-(9) (`eq:input-output-relationship`, `eq:channel-model`,
  `eq:phase-shiter-impedance`) -> `irsLoadMatrix`, `pureReactanceVec`, `channelMatrix`,
  `input_output_relationship_of_unilateral_circuit`.
* Section III-B, Eqs. (10a)-(10c) and (11) (`eq:ABC-variables`, `eq:channel-model-ABC`) ->
  `auxMatrixA`, `auxMatrixB`, `auxMatrixC`, `channelMatrixABC`,
  `channelMatrix_eq_channelMatrixABC`.
* Section V matched-impedance specialization -> `auxMatrixA_of_no_direct_link`,
  `auxMatrixB_of_matched_load`, `auxMatrixC_of_matched_generator`,
  `channelMatrix_of_matched_no_direct_link`.
* Section III-B, Eq. (12) (`eq:capacity`) -> `transmitCovariance`, `signalPlusNoiseMatrix`,
  `posDef_signalPlusNoiseMatrix`, `one_le_re_det_signalPlusNoiseMatrix`, `achievableRate`,
  `achievableRate_eq_mimoInstCapacity`, `achievableRate_eq_sum_eigenvalues`,
  `achievableRate_transmitCovariance_eq_mimoInstCapacity_comm`, `achievableRate_nonneg`.

## Formalization Notes

See `README.md#formalization-notes` for minor notation notes (`I_M` vs. `I_{N_R}` in Eq. (8)).
-/

public section

namespace Papers.arxiv_2302_11130

open Matrix Complex PaperLib
open scoped Matrix ComplexOrder

variable {ιT ιS ιR : Type*}

/-! ### Section III: Multi-Port Network Representation, Ohm's Law, and Reciprocity -/

/-- Stacked multi-port voltage or current vector `[(v_T, v_S), v_R]ᵀ` over the composite port
index `(ιT ⊕ ιS) ⊕ ιR` of transmit, IRS, and receive ports. -/
def multiportVec (v_T : ιT → ℂ) (v_S : ιS → ℂ) (v_R : ιR → ℂ) : (ιT ⊕ ιS) ⊕ ιR → ℂ :=
  Sum.elim (Sum.elim v_T v_S) v_R

theorem multiportVec_def (v_T : ιT → ℂ) (v_S : ιS → ℂ) (v_R : ιR → ℂ) :
    multiportVec v_T v_S v_R = Sum.elim (Sum.elim v_T v_S) v_R := by
  rfl

@[simp, grind =]
theorem multiportVec_inl_inl (v_T : ιT → ℂ) (v_S : ιS → ℂ) (v_R : ιR → ℂ) (i : ιT) :
    multiportVec v_T v_S v_R (Sum.inl (Sum.inl i)) = v_T i := by
  rfl

@[simp, grind =]
theorem multiportVec_inl_inr (v_T : ιT → ℂ) (v_S : ιS → ℂ) (v_R : ιR → ℂ) (i : ιS) :
    multiportVec v_T v_S v_R (Sum.inl (Sum.inr i)) = v_S i := by
  rfl

@[simp, grind =]
theorem multiportVec_inr (v_T : ιT → ℂ) (v_S : ιS → ℂ) (v_R : ιR → ℂ) (i : ιR) :
    multiportVec v_T v_S v_R (Sum.inr i) = v_R i := by
  rfl

/-- Two stacked multi-port vectors are equal if and only if their transmit, IRS, and receive
subvectors are equal. -/
@[simp, grind =]
theorem multiportVec_inj_iff {v_T w_T : ιT → ℂ} {v_S w_S : ιS → ℂ} {v_R w_R : ιR → ℂ} :
    multiportVec v_T v_S v_R = multiportVec w_T w_S w_R ↔
      v_T = w_T ∧ v_S = w_S ∧ v_R = w_R := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ congrFun h (Sum.inl (Sum.inl i)),
      funext fun i ↦ congrFun h (Sum.inl (Sum.inr i)),
      funext fun i ↦ congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Joint `(N_T + N_S + N_R) × (N_T + N_S + N_R)` multi-port block impedance matrix
`Z_MIMO^IRS(f)` of an IRS-assisted MIMO communication system, assembling the self/mutual
impedance matrices `Z_T, Z_S, Z_R` and pairwise transimpedance matrices
`Z_TS, Z_TR, Z_ST, Z_SR, Z_RT, Z_RS`. -/
def jointImpedanceMatrix
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) :
    Matrix ((ιT ⊕ ιS) ⊕ ιR) ((ιT ⊕ ιS) ⊕ ιR) ℂ :=
  Matrix.fromBlocks (Matrix.fromBlocks Z_T Z_TS Z_ST Z_S)
    (fun x j ↦ Sum.casesOn x (fun i ↦ Z_TR i j) (fun i ↦ Z_SR i j))
    (fun i y ↦ Sum.casesOn y (fun j ↦ Z_RT i j) (fun j ↦ Z_RS i j))
    Z_R

theorem jointImpedanceMatrix_def
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R =
      Matrix.fromBlocks (Matrix.fromBlocks Z_T Z_TS Z_ST Z_S)
        (fun x j ↦ Sum.casesOn x (fun i ↦ Z_TR i j) (fun i ↦ Z_SR i j))
        (fun i y ↦ Sum.casesOn y (fun j ↦ Z_RT i j) (fun j ↦ Z_RS i j))
        Z_R := by
  rfl

@[simp, grind =]
theorem jointImpedanceMatrix_inl_inl_inl_inl
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) (i j : ιT) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R
      (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = Z_T i j := by
  rfl

@[simp, grind =]
theorem jointImpedanceMatrix_inl_inl_inl_inr
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) (i : ιT) (j : ιS) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R
      (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = Z_TS i j := by
  rfl

@[simp, grind =]
theorem jointImpedanceMatrix_inl_inl_inr
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) (i : ιT) (j : ιR) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R
      (Sum.inl (Sum.inl i)) (Sum.inr j) = Z_TR i j := by
  rfl

@[simp, grind =]
theorem jointImpedanceMatrix_inl_inr_inl_inl
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) (i : ιS) (j : ιT) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R
      (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) = Z_ST i j := by
  rfl

@[simp, grind =]
theorem jointImpedanceMatrix_inl_inr_inl_inr
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) (i j : ιS) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R
      (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) = Z_S i j := by
  rfl

@[simp, grind =]
theorem jointImpedanceMatrix_inl_inr_inr
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) (i : ιS) (j : ιR) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R
      (Sum.inl (Sum.inr i)) (Sum.inr j) = Z_SR i j := by
  rfl

@[simp, grind =]
theorem jointImpedanceMatrix_inr_inl_inl
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) (i : ιR) (j : ιT) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R
      (Sum.inr i) (Sum.inl (Sum.inl j)) = Z_RT i j := by
  rfl

@[simp, grind =]
theorem jointImpedanceMatrix_inr_inl_inr
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) (i : ιR) (j : ιS) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R
      (Sum.inr i) (Sum.inl (Sum.inr j)) = Z_RS i j := by
  rfl

@[simp, grind =]
theorem jointImpedanceMatrix_inr_inr
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ) (i j : ιR) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R
      (Sum.inr i) (Sum.inr j) = Z_R i j := by
  rfl

/-- Matrix-vector product of the joint multi-port impedance matrix `Z_MIMO^IRS(f)` with a stacked
port current vector `[(i_T, i_S), i_R]ᵀ`. -/
theorem jointImpedanceMatrix_mulVec [Fintype ιT] [Fintype ιS] [Fintype ιR]
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ)
    (i_T : ιT → ℂ) (i_S : ιS → ℂ) (i_R : ιR → ℂ) :
    jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R *ᵥ
      multiportVec i_T i_S i_R =
      multiportVec (Z_T *ᵥ i_T + Z_TS *ᵥ i_S + Z_TR *ᵥ i_R)
        (Z_ST *ᵥ i_T + Z_S *ᵥ i_S + Z_SR *ᵥ i_R)
        (Z_RT *ᵥ i_T + Z_RS *ᵥ i_S + Z_R *ᵥ i_R) := by
  ext x
  rcases x with (i | i) | i <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Multi-port Ohm's law for an IRS-assisted MIMO communication network: the block matrix equation
`[v_T, v_S, v_R]ᵀ = Z_MIMO^IRS [i_T, i_S, i_R]ᵀ` is equivalent to the coupled three-port voltage
equations at the transmitter, IRS, and receiver arrays. -/
theorem multiportOhmLaw_iff [Fintype ιT] [Fintype ιS] [Fintype ιR]
    (Z_T : Matrix ιT ιT ℂ) (Z_TS : Matrix ιT ιS ℂ) (Z_TR : Matrix ιT ιR ℂ)
    (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_SR : Matrix ιS ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ)
    (v_T i_T : ιT → ℂ) (v_S i_S : ιS → ℂ) (v_R i_R : ιR → ℂ) :
    multiportVec v_T v_S v_R =
      jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R *ᵥ
        multiportVec i_T i_S i_R ↔
      v_T = Z_T *ᵥ i_T + Z_TS *ᵥ i_S + Z_TR *ᵥ i_R ∧
      v_S = Z_ST *ᵥ i_T + Z_S *ᵥ i_S + Z_SR *ᵥ i_R ∧
      v_R = Z_RT *ᵥ i_T + Z_RS *ᵥ i_S + Z_R *ᵥ i_R := by
  rw [jointImpedanceMatrix_mulVec, multiportVec_inj_iff]

/-- Reciprocity characterization of symmetry of the joint multi-port impedance matrix
`Z_MIMO^IRS(f)`: the joint matrix is symmetric if and only if each array self/mutual impedance
matrix `Z_T, Z_S, Z_R` is symmetric and the pairwise transimpedance blocks satisfy
`Z_TS = Z_STᵀ`, `Z_TR = Z_RTᵀ`, and `Z_SR = Z_RSᵀ`. -/
theorem isSymm_jointImpedanceMatrix_iff
    {Z_T : Matrix ιT ιT ℂ} {Z_TS : Matrix ιT ιS ℂ} {Z_TR : Matrix ιT ιR ℂ}
    {Z_ST : Matrix ιS ιT ℂ} {Z_S : Matrix ιS ιS ℂ} {Z_SR : Matrix ιS ιR ℂ}
    {Z_RT : Matrix ιR ιT ℂ} {Z_RS : Matrix ιR ιS ℂ} {Z_R : Matrix ιR ιR ℂ} :
    (jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R).IsSymm ↔
      Z_T.IsSymm ∧ Z_S.IsSymm ∧ Z_R.IsSymm ∧
      Z_TS = Z_STᵀ ∧ Z_TR = Z_RTᵀ ∧ Z_SR = Z_RSᵀ := by
  simp only [Matrix.IsSymm.ext_iff, ← Matrix.ext_iff, Matrix.transpose_apply]
  constructor
  · intro h
    refine ⟨fun i j ↦ h (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)),
      fun i j ↦ h (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)),
      fun i j ↦ h (Sum.inr i) (Sum.inr j),
      fun i j ↦ (h (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j))).symm,
      fun i j ↦ (h (Sum.inl (Sum.inl i)) (Sum.inr j)).symm,
      fun i j ↦ (h (Sum.inl (Sum.inr i)) (Sum.inr j)).symm⟩
  · rintro ⟨hT, hS, hR, hTS, hTR, hSR⟩ x y
    rcases x with (i | i) | i <;> rcases y with (j | j) | j
    · exact hT i j
    · exact (hTS i j).symm
    · exact (hTR i j).symm
    · exact hTS j i
    · exact hS i j
    · exact (hSR i j).symm
    · exact hTR j i
    · exact hSR j i
    · exact hR i j

/-- Under antenna reciprocity (`Z_T, Z_S, Z_R` symmetric and `Z_TS = Z_STᵀ`, `Z_TR = Z_RTᵀ`,
`Z_SR = Z_RSᵀ`), the joint multi-port impedance matrix `Z_MIMO^IRS(f)` is symmetric. -/
theorem isSymm_jointImpedanceMatrix
    {Z_T : Matrix ιT ιT ℂ} {Z_TS : Matrix ιT ιS ℂ} {Z_TR : Matrix ιT ιR ℂ}
    {Z_ST : Matrix ιS ιT ℂ} {Z_S : Matrix ιS ιS ℂ} {Z_SR : Matrix ιS ιR ℂ}
    {Z_RT : Matrix ιR ιT ℂ} {Z_RS : Matrix ιR ιS ℂ} {Z_R : Matrix ιR ιR ℂ}
    (hT : Z_T.IsSymm) (hS : Z_S.IsSymm) (hR : Z_R.IsSymm)
    (hTS : Z_TS = Z_STᵀ) (hTR : Z_TR = Z_RTᵀ) (hSR : Z_SR = Z_RSᵀ) :
    (jointImpedanceMatrix Z_T Z_TS Z_TR Z_ST Z_S Z_SR Z_RT Z_RS Z_R).IsSymm :=
  isSymm_jointImpedanceMatrix_iff.mpr ⟨hT, hS, hR, hTS, hTR, hSR⟩

/-! ### Frobenius Norm and Far-Field Unilateral Approximation -/

/-- Frobenius norm `∥A∥_F = √(∑_{i,j} ‖A_{i,j}‖²)` of a complex matrix `A`, using Mathlib's
canonical `Matrix.frobeniusNormedAddCommGroup`. -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  ‖A‖

theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A = Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  change ‖A‖ = Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

/-- The Frobenius norm of a matrix is nonnegative. -/
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNorm A := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  exact norm_nonneg A

@[simp, grind =]
theorem frobeniusNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNorm (0 : Matrix m n ℂ) = 0 := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  exact norm_zero

/-- The Frobenius norm is invariant under matrix transposition. -/
@[simp, grind =]
theorem frobeniusNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm Aᵀ = frobeniusNorm A := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  let _ := Matrix.frobeniusNormedAddCommGroup (m := n) (n := m) (α := ℂ)
  exact Matrix.frobenius_norm_transpose A

/-- Under antenna reciprocity (`Z_TR = Z_RTᵀ`, `Z_TS = Z_STᵀ`, `Z_SR = Z_RSᵀ`), the forward and
reverse transimpedance matrices have equal Frobenius norms:
`∥Z_TR∥_F = ∥Z_RT∥_F`, `∥Z_TS∥_F = ∥Z_ST∥_F`, and `∥Z_RS∥_F = ∥Z_SR∥_F`. -/
theorem frobeniusNorm_reciprocity_eq [Fintype ιT] [Fintype ιS] [Fintype ιR]
    {Z_TR : Matrix ιT ιR ℂ} {Z_RT : Matrix ιR ιT ℂ}
    {Z_TS : Matrix ιT ιS ℂ} {Z_ST : Matrix ιS ιT ℂ}
    {Z_SR : Matrix ιS ιR ℂ} {Z_RS : Matrix ιR ιS ℂ}
    (hTR : Z_TR = Z_RTᵀ) (hTS : Z_TS = Z_STᵀ) (hSR : Z_SR = Z_RSᵀ) :
    frobeniusNorm Z_TR = frobeniusNorm Z_RT ∧
      frobeniusNorm Z_TS = frobeniusNorm Z_ST ∧
      frobeniusNorm Z_RS = frobeniusNorm Z_SR := by
  subst hTR hTS hSR
  simp

/-- Under the far-field unilateral approximation (`Z_TR = 0`, `Z_TS = 0`, `Z_SR = 0`), the
multi-port Ohm's law reduces to a lower block-triangular system in which the transmit array is
unperturbed by the IRS and receiver (`v_T = Z_T i_T`), the IRS is driven only by the transmitter
and its own currents (`v_S = Z_ST i_T + Z_S i_S`), and the receiver is driven by the transmitter,
IRS, and receive currents (`v_R = Z_RT i_T + Z_RS i_S + Z_R i_R`). -/
theorem multiportOhmLaw_unilateral_iff [Fintype ιT] [Fintype ιS] [Fintype ιR]
    (Z_T : Matrix ιT ιT ℂ) (Z_ST : Matrix ιS ιT ℂ) (Z_S : Matrix ιS ιS ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_R : Matrix ιR ιR ℂ)
    (v_T i_T : ιT → ℂ) (v_S i_S : ιS → ℂ) (v_R i_R : ιR → ℂ) :
    multiportVec v_T v_S v_R =
      jointImpedanceMatrix Z_T 0 0 Z_ST Z_S 0 Z_RT Z_RS Z_R *ᵥ multiportVec i_T i_S i_R ↔
      v_T = Z_T *ᵥ i_T ∧
      v_S = Z_ST *ᵥ i_T + Z_S *ᵥ i_S ∧
      v_R = Z_RT *ᵥ i_T + Z_RS *ᵥ i_S + Z_R *ᵥ i_R := by
  rw [multiportOhmLaw_iff]
  simp

/-! ### Section III-B: IRS Tunable Load Matrix, Input-Output Relationship, and Channel Matrix -/

/-- Diagonal IRS phase-shifter load impedance matrix `Z_IRS(f) = diag(z_IRS)`. -/
def irsLoadMatrix [DecidableEq ιS] (z_IRS : ιS → ℂ) : Matrix ιS ιS ℂ :=
  Matrix.diagonal z_IRS

theorem irsLoadMatrix_def [DecidableEq ιS] (z_IRS : ιS → ℂ) :
    irsLoadMatrix z_IRS = Matrix.diagonal z_IRS := by
  rfl

@[simp, grind =]
theorem irsLoadMatrix_apply_same [DecidableEq ιS] (z_IRS : ιS → ℂ) (k : ιS) :
    irsLoadMatrix z_IRS k k = z_IRS k :=
  Matrix.diagonal_apply_eq z_IRS k

@[simp, grind =]
theorem irsLoadMatrix_apply_ne [DecidableEq ιS] (z_IRS : ιS → ℂ) {k l : ιS} (hkl : k ≠ l) :
    irsLoadMatrix z_IRS k l = 0 :=
  Matrix.diagonal_apply_ne z_IRS hkl

theorem isDiag_irsLoadMatrix [DecidableEq ιS] (z_IRS : ιS → ℂ) :
    (irsLoadMatrix z_IRS).IsDiag :=
  Matrix.isDiag_diagonal z_IRS

theorem isSymm_irsLoadMatrix [DecidableEq ιS] (z_IRS : ιS → ℂ) :
    (irsLoadMatrix z_IRS).IsSymm :=
  Matrix.isSymm_diagonal z_IRS

/-- Purely reactive IRS phase-shifter impedance vector `z_IRS,k = j X_k` with real reactances
`X : ιS → ℝ`. -/
def pureReactanceVec (X : ιS → ℝ) : ιS → ℂ :=
  fun k ↦ Complex.I * (X k : ℂ)

theorem pureReactanceVec_def (X : ιS → ℝ) :
    pureReactanceVec X = fun k ↦ Complex.I * (X k : ℂ) := by
  rfl

@[simp, grind =]
theorem pureReactanceVec_apply (X : ιS → ℝ) (k : ιS) :
    pureReactanceVec X k = Complex.I * (X k : ℂ) := by
  rfl

theorem re_pureReactanceVec_apply (X : ιS → ℝ) (k : ιS) :
    (pureReactanceVec X k).re = 0 := by
  simp [pureReactanceVec]

theorem im_pureReactanceVec_apply (X : ιS → ℝ) (k : ιS) :
    (pureReactanceVec X k).im = X k := by
  simp [pureReactanceVec]

/-- End-to-end MIMO channel matrix
`H(f) = (I + Z_R Z_L⁻¹)⁻¹ (Z_RT - Z_RS (Z_IRS + Z_S)⁻¹ Z_ST) (Z_G + Z_T)⁻¹`
mapping the transmit generator voltage vector `v_G(f)` to the receiver load voltage vector
`v_L(f)` under the unilateral approximation. -/
noncomputable def channelMatrix [Fintype ιT] [DecidableEq ιT] [Fintype ιS] [DecidableEq ιS]
    [Fintype ιR] [DecidableEq ιR]
    (Z_G Z_T : Matrix ιT ιT ℂ) (Z_S Z_IRS : Matrix ιS ιS ℂ) (Z_R Z_L : Matrix ιR ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_ST : Matrix ιS ιT ℂ) :
    Matrix ιR ιT ℂ :=
  (1 + Z_R * Z_L⁻¹)⁻¹ * (Z_RT - Z_RS * (Z_IRS + Z_S)⁻¹ * Z_ST) * (Z_G + Z_T)⁻¹

theorem channelMatrix_def [Fintype ιT] [DecidableEq ιT] [Fintype ιS] [DecidableEq ιS]
    [Fintype ιR] [DecidableEq ιR]
    (Z_G Z_T : Matrix ιT ιT ℂ) (Z_S Z_IRS : Matrix ιS ιS ℂ) (Z_R Z_L : Matrix ιR ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_ST : Matrix ιS ιT ℂ) :
    channelMatrix Z_G Z_T Z_S Z_IRS Z_R Z_L Z_RT Z_RS Z_ST =
      (1 + Z_R * Z_L⁻¹)⁻¹ * (Z_RT - Z_RS * (Z_IRS + Z_S)⁻¹ * Z_ST) * (Z_G + Z_T)⁻¹ := by
  rfl

private lemma eq_nonsing_inv_mulVec_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {x y : n → ℂ} (hM : IsUnit M.det) (h : M *ᵥ x = y) :
    x = M⁻¹ *ᵥ y := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]

/-- Derivation of the end-to-end input-output voltage relationship `v_L = H(f) v_G` from the
unilateral multi-port Ohm's law equations together with the transmitter voltage generator equation
`v_T = v_G - Z_G i_T`, the passive IRS termination `v_S = -Z_IRS i_S`, and the receiver load
termination `v_L = v_R = -Z_L i_R`. -/
theorem input_output_relationship_of_unilateral_circuit
    [Fintype ιT] [DecidableEq ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    {Z_G Z_T : Matrix ιT ιT ℂ} {Z_S Z_IRS : Matrix ιS ιS ℂ} {Z_R Z_L : Matrix ιR ιR ℂ}
    {Z_RT : Matrix ιR ιT ℂ} {Z_RS : Matrix ιR ιS ℂ} {Z_ST : Matrix ιS ιT ℂ}
    {v_G v_T i_T : ιT → ℂ} {v_S i_S : ιS → ℂ} {v_L v_R i_R : ιR → ℂ}
    (hvT : v_T = Z_T *ᵥ i_T)
    (hvS : v_S = Z_ST *ᵥ i_T + Z_S *ᵥ i_S)
    (hvR : v_R = Z_RT *ᵥ i_T + Z_RS *ᵥ i_S + Z_R *ᵥ i_R)
    (hgen : v_T = v_G - Z_G *ᵥ i_T)
    (hirs : v_S = -(Z_IRS *ᵥ i_S))
    (hload_v : v_L = v_R)
    (hload_i : v_L = -(Z_L *ᵥ i_R))
    (hGT : IsUnit (Z_G + Z_T).det)
    (hIS : IsUnit (Z_IRS + Z_S).det)
    (hL : IsUnit Z_L.det)
    (hRL : IsUnit (1 + Z_R * Z_L⁻¹).det) :
    v_L = channelMatrix Z_G Z_T Z_S Z_IRS Z_R Z_L Z_RT Z_RS Z_ST *ᵥ v_G := by
  have hiT : i_T = (Z_G + Z_T)⁻¹ *ᵥ v_G := by
    apply eq_nonsing_inv_mulVec_of_mulVec_eq hGT
    rw [Matrix.add_mulVec, ← hvT, hgen, add_sub_cancel]
  have hiS : i_S = -(((Z_IRS + Z_S)⁻¹ * Z_ST) *ᵥ i_T) := by
    have h1 : (Z_IRS + Z_S) *ᵥ i_S = -(Z_ST *ᵥ i_T) := by
      rw [Matrix.add_mulVec, eq_neg_iff_add_eq_zero]
      have h2 : -(Z_IRS *ᵥ i_S) = Z_ST *ᵥ i_T + Z_S *ᵥ i_S := hirs.symm.trans hvS
      rw [neg_eq_iff_add_eq_zero] at h2
      abel_nf at h2 ⊢
      exact h2
    have h3 := eq_nonsing_inv_mulVec_of_mulVec_eq hIS h1
    rw [h3, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  have hiR : i_R = -(Z_L⁻¹ *ᵥ v_L) := by
    have h1 : Z_L *ᵥ i_R = -v_L := by
      rw [hload_i, neg_neg]
    have h2 := eq_nonsing_inv_mulVec_of_mulVec_eq hL h1
    rw [h2, Matrix.mulVec_neg]
  have hvL : (1 + Z_R * Z_L⁻¹) *ᵥ v_L =
      (Z_RT - Z_RS * (Z_IRS + Z_S)⁻¹ * Z_ST) *ᵥ i_T := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    have h1 : v_L = (Z_RT - Z_RS * (Z_IRS + Z_S)⁻¹ * Z_ST) *ᵥ i_T -
        (Z_R * Z_L⁻¹) *ᵥ v_L := by
      calc v_L = Z_RT *ᵥ i_T + Z_RS *ᵥ i_S + Z_R *ᵥ i_R := hload_v.trans hvR
        _ = Z_RT *ᵥ i_T + Z_RS *ᵥ (-(((Z_IRS + Z_S)⁻¹ * Z_ST) *ᵥ i_T)) +
              Z_R *ᵥ (-(Z_L⁻¹ *ᵥ v_L)) := by rw [hiS, hiR]
        _ = (Z_RT - Z_RS * (Z_IRS + Z_S)⁻¹ * Z_ST) *ᵥ i_T -
              (Z_R * Z_L⁻¹) *ᵥ v_L := by
            rw [Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mul_assoc,
              ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [eq_sub_iff_add_eq] at h1
    exact h1
  have hvL' := eq_nonsing_inv_mulVec_of_mulVec_eq hRL hvL
  rw [hvL', hiT, channelMatrix, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-! ### Auxiliary Matrices `A`, `B`, `C` and Reduced Channel Matrix `H(z_IRS)` -/

/-- Auxiliary direct-link matrix `A = (I + Z_R Z_L⁻¹)⁻¹ Z_RT (Z_G + Z_T)⁻¹`. -/
noncomputable def auxMatrixA [Fintype ιT] [DecidableEq ιT] [Fintype ιR] [DecidableEq ιR]
    (Z_G Z_T : Matrix ιT ιT ℂ) (Z_R Z_L : Matrix ιR ιR ℂ) (Z_RT : Matrix ιR ιT ℂ) :
    Matrix ιR ιT ℂ :=
  (1 + Z_R * Z_L⁻¹)⁻¹ * Z_RT * (Z_G + Z_T)⁻¹

theorem auxMatrixA_def [Fintype ιT] [DecidableEq ιT] [Fintype ιR] [DecidableEq ιR]
    (Z_G Z_T : Matrix ιT ιT ℂ) (Z_R Z_L : Matrix ιR ιR ℂ) (Z_RT : Matrix ιR ιT ℂ) :
    auxMatrixA Z_G Z_T Z_R Z_L Z_RT = (1 + Z_R * Z_L⁻¹)⁻¹ * Z_RT * (Z_G + Z_T)⁻¹ := by
  rfl

/-- Auxiliary IRS-to-receiver matrix `B = (I + Z_R Z_L⁻¹)⁻¹ Z_RS`. -/
noncomputable def auxMatrixB [Fintype ιR] [DecidableEq ιR]
    (Z_R Z_L : Matrix ιR ιR ℂ) (Z_RS : Matrix ιR ιS ℂ) : Matrix ιR ιS ℂ :=
  (1 + Z_R * Z_L⁻¹)⁻¹ * Z_RS

theorem auxMatrixB_def [Fintype ιR] [DecidableEq ιR]
    (Z_R Z_L : Matrix ιR ιR ℂ) (Z_RS : Matrix ιR ιS ℂ) :
    auxMatrixB Z_R Z_L Z_RS = (1 + Z_R * Z_L⁻¹)⁻¹ * Z_RS := by
  rfl

/-- Auxiliary transmitter-to-IRS matrix `C = Z_ST (Z_G + Z_T)⁻¹`. -/
noncomputable def auxMatrixC [Fintype ιT] [DecidableEq ιT]
    (Z_G Z_T : Matrix ιT ιT ℂ) (Z_ST : Matrix ιS ιT ℂ) : Matrix ιS ιT ℂ :=
  Z_ST * (Z_G + Z_T)⁻¹

theorem auxMatrixC_def [Fintype ιT] [DecidableEq ιT]
    (Z_G Z_T : Matrix ιT ιT ℂ) (Z_ST : Matrix ιS ιT ℂ) :
    auxMatrixC Z_G Z_T Z_ST = Z_ST * (Z_G + Z_T)⁻¹ := by
  rfl

/-- Reduced channel matrix `H(z_IRS) = A - B (diag(z_IRS) + Z_S)⁻¹ C` parameterized by the
auxiliary matrices `A, B, C`, the IRS impedance matrix `Z_S`, and the IRS phase-shifter impedance
vector `z_IRS`. -/
noncomputable def channelMatrixABC [Fintype ιS] [DecidableEq ιS]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (z_IRS : ιS → ℂ) : Matrix ιR ιT ℂ :=
  A - B * (Matrix.diagonal z_IRS + Z_S)⁻¹ * C

theorem channelMatrixABC_def [Fintype ιS] [DecidableEq ιS]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (z_IRS : ιS → ℂ) :
    channelMatrixABC A B C Z_S z_IRS = A - B * (Matrix.diagonal z_IRS + Z_S)⁻¹ * C := by
  rfl

/-- Substituting `Z_IRS = diag(z_IRS)` and the auxiliary matrices `A, B, C` into the end-to-end
channel matrix `H(f)` yields the reduced representation
`H(z_IRS) = A - B (diag(z_IRS) + Z_S)⁻¹ C`. -/
theorem channelMatrix_eq_channelMatrixABC
    [Fintype ιT] [DecidableEq ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (Z_G Z_T : Matrix ιT ιT ℂ) (Z_S : Matrix ιS ιS ℂ) (Z_R Z_L : Matrix ιR ιR ℂ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RS : Matrix ιR ιS ℂ) (Z_ST : Matrix ιS ιT ℂ)
    (z_IRS : ιS → ℂ) :
    channelMatrix Z_G Z_T Z_S (irsLoadMatrix z_IRS) Z_R Z_L Z_RT Z_RS Z_ST =
      channelMatrixABC (auxMatrixA Z_G Z_T Z_R Z_L Z_RT) (auxMatrixB Z_R Z_L Z_RS)
        (auxMatrixC Z_G Z_T Z_ST) Z_S z_IRS := by
  simp only [channelMatrix, irsLoadMatrix, channelMatrixABC, auxMatrixA, auxMatrixB, auxMatrixC,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-! ### Section V: Matched-Impedance and Blocked-Direct-Link Specialization -/

private lemma inv_smul_one {n : Type*} [Fintype n] [DecidableEq n] {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℂ))⁻¹ = c⁻¹ • (1 : Matrix n n ℂ) :=
  Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_mul, one_smul])

/-- When the direct transmitter-receiver link is blocked (`Z_RT = 0`), the auxiliary matrix `A`
vanishes (`A = 0`). -/
@[simp, grind =]
theorem auxMatrixA_of_no_direct_link [Fintype ιT] [DecidableEq ιT] [Fintype ιR] [DecidableEq ιR]
    (Z_G Z_T : Matrix ιT ιT ℂ) (Z_R Z_L : Matrix ιR ιR ℂ) :
    auxMatrixA Z_G Z_T Z_R Z_L (0 : Matrix ιR ιT ℂ) = 0 := by
  simp [auxMatrixA]

/-- When the receiver antennas are decoupled and matched to their loads (`Z_R = Z_L = R₀ I_{N_R}`
with `R₀ ≠ 0`), the auxiliary matrix `B` simplifies to `(1 / 2) Z_RS`. -/
theorem auxMatrixB_of_matched_load [Fintype ιR] [DecidableEq ιR]
    {R₀ : ℝ} (hR₀ : (R₀ : ℂ) ≠ 0) (Z_RS : Matrix ιR ιS ℂ) :
    auxMatrixB ((R₀ : ℂ) • (1 : Matrix ιR ιR ℂ)) ((R₀ : ℂ) • (1 : Matrix ιR ιR ℂ)) Z_RS =
      (2 : ℂ)⁻¹ • Z_RS := by
  unfold auxMatrixB
  rw [inv_smul_one hR₀, smul_mul_smul_comm, mul_inv_cancel₀ hR₀, one_mul, one_smul]
  have h1 : (1 : Matrix ιR ιR ℂ) + 1 = (2 : ℂ) • (1 : Matrix ιR ιR ℂ) := by
    rw [← two_smul ℂ (1 : Matrix ιR ιR ℂ)]
  rw [h1, inv_smul_one two_ne_zero, Matrix.smul_mul, Matrix.one_mul]

/-- When the transmit antennas are decoupled and matched to their generators
(`Z_G = Z_T = R₀ I_{N_T}` with `R₀ ≠ 0`), the auxiliary matrix `C` simplifies to
`(2 R₀)⁻¹ Z_ST`. -/
theorem auxMatrixC_of_matched_generator [Fintype ιT] [DecidableEq ιT]
    {R₀ : ℝ} (hR₀ : (R₀ : ℂ) ≠ 0) (Z_ST : Matrix ιS ιT ℂ) :
    auxMatrixC ((R₀ : ℂ) • (1 : Matrix ιT ιT ℂ)) ((R₀ : ℂ) • (1 : Matrix ιT ιT ℂ)) Z_ST =
      (2 * (R₀ : ℂ))⁻¹ • Z_ST := by
  unfold auxMatrixC
  have h1 : (R₀ : ℂ) • (1 : Matrix ιT ιT ℂ) + (R₀ : ℂ) • (1 : Matrix ιT ιT ℂ) =
      (2 * (R₀ : ℂ)) • (1 : Matrix ιT ιT ℂ) := by
    rw [← add_smul, ← two_mul]
  rw [h1, inv_smul_one (mul_ne_zero two_ne_zero hR₀), Matrix.mul_smul, Matrix.mul_one]

/-- Under matched transmitter and receiver impedances (`Z_G = Z_T = R₀ I_{N_T}`,
`Z_L = Z_R = R₀ I_{N_R}` with `R₀ ≠ 0`) and a blocked direct link (`Z_RT = 0`), the end-to-end
channel matrix reduces to `H(z_IRS) = -(4 R₀)⁻¹ Z_RS (diag(z_IRS) + Z_S)⁻¹ Z_ST`. -/
theorem channelMatrix_of_matched_no_direct_link
    [Fintype ιT] [DecidableEq ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    {R₀ : ℝ} (hR₀ : (R₀ : ℂ) ≠ 0) (Z_S : Matrix ιS ιS ℂ)
    (Z_RS : Matrix ιR ιS ℂ) (Z_ST : Matrix ιS ιT ℂ) (z_IRS : ιS → ℂ) :
    channelMatrix ((R₀ : ℂ) • (1 : Matrix ιT ιT ℂ)) ((R₀ : ℂ) • (1 : Matrix ιT ιT ℂ))
      Z_S (irsLoadMatrix z_IRS)
      ((R₀ : ℂ) • (1 : Matrix ιR ιR ℂ)) ((R₀ : ℂ) • (1 : Matrix ιR ιR ℂ))
      0 Z_RS Z_ST =
      -((4 * (R₀ : ℂ))⁻¹) • (Z_RS * (Matrix.diagonal z_IRS + Z_S)⁻¹ * Z_ST) := by
  rw [channelMatrix_eq_channelMatrixABC, auxMatrixA_of_no_direct_link,
    auxMatrixB_of_matched_load hR₀, auxMatrixC_of_matched_generator hR₀,
    channelMatrixABC, zero_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← neg_smul]
  congr 1
  ring

/-! ### Transmit Covariance, Signal-Plus-Noise Matrix, and Achievable Rate -/

/-- Isotropic transmit signal covariance matrix `R_T = I_{N_T} / N_T`. -/
noncomputable def transmitCovariance (ιT : Type*) [Fintype ιT] [DecidableEq ιT] :
    Matrix ιT ιT ℂ :=
  ((Fintype.card ιT : ℂ)⁻¹) • (1 : Matrix ιT ιT ℂ)

theorem transmitCovariance_def (ιT : Type*) [Fintype ιT] [DecidableEq ιT] :
    transmitCovariance ιT = ((Fintype.card ιT : ℂ)⁻¹) • (1 : Matrix ιT ιT ℂ) := by
  rfl

/-- Note that `transmitCovariance ιT` equals the real scalar `(Fintype.card ιT : ℝ)⁻¹` smul `1`. -/
private lemma transmitCovariance_eq_real_smul (ιT : Type*) [Fintype ιT] [DecidableEq ιT] :
    transmitCovariance ιT = ((Fintype.card ιT : ℝ)⁻¹ : ℝ) • (1 : Matrix ιT ιT ℂ) := by
  rw [transmitCovariance, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.coe_smul]

/-- The transmit covariance matrix `R_T = I_{N_T} / N_T` is positive semidefinite. -/
theorem posSemidef_transmitCovariance [Fintype ιT] [DecidableEq ιT] :
    (transmitCovariance ιT).PosSemidef := by
  rw [transmitCovariance_eq_real_smul]
  exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The transmit covariance matrix `R_T = I_{N_T} / N_T` is Hermitian. -/
theorem isHermitian_transmitCovariance [Fintype ιT] [DecidableEq ιT] :
    (transmitCovariance ιT).IsHermitian :=
  posSemidef_transmitCovariance.isHermitian

/-- When `ιT` is nonempty (`N_T ≥ 1`), the transmit covariance matrix `R_T = I_{N_T} / N_T` is
strictly positive definite. -/
theorem posDef_transmitCovariance [Fintype ιT] [DecidableEq ιT] [Nonempty ιT] :
    (transmitCovariance ιT).PosDef := by
  rw [transmitCovariance_eq_real_smul]
  exact Matrix.PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- Signal-plus-noise covariance matrix `I + H R_T Hᴴ` appearing inside the achievable rate
determinant. -/
def signalPlusNoiseMatrix [Fintype ιT] [DecidableEq ιR]
    (H : Matrix ιR ιT ℂ) (R_T : Matrix ιT ιT ℂ) : Matrix ιR ιR ℂ :=
  1 + H * R_T * Hᴴ

theorem signalPlusNoiseMatrix_def [Fintype ιT] [DecidableEq ιR]
    (H : Matrix ιR ιT ℂ) (R_T : Matrix ιT ιT ℂ) :
    signalPlusNoiseMatrix H R_T = 1 + H * R_T * Hᴴ := by
  rfl

@[simp, grind =]
theorem signalPlusNoiseMatrix_zero_left [Fintype ιT] [DecidableEq ιR]
    (R_T : Matrix ιT ιT ℂ) :
    signalPlusNoiseMatrix (0 : Matrix ιR ιT ℂ) R_T = 1 := by
  simp [signalPlusNoiseMatrix]

/-- If the transmit covariance `R_T` is Hermitian, then the signal-plus-noise matrix
`I + H R_T Hᴴ` is Hermitian. -/
theorem isHermitian_signalPlusNoiseMatrix [Fintype ιT] [DecidableEq ιR]
    (H : Matrix ιR ιT ℂ) {R_T : Matrix ιT ιT ℂ} (hR : R_T.IsHermitian) :
    (signalPlusNoiseMatrix H R_T).IsHermitian := by
  unfold signalPlusNoiseMatrix
  refine Matrix.isHermitian_one.add ?_
  simpa only [Matrix.conjTranspose_conjTranspose] using
    Matrix.isHermitian_conjTranspose_mul_mul Hᴴ hR

/-- If the transmit covariance `R_T` is positive semidefinite, then the signal-plus-noise matrix
`I + H R_T Hᴴ` is strictly positive definite. -/
theorem posDef_signalPlusNoiseMatrix [Fintype ιT] [Finite ιR] [DecidableEq ιR]
    (H : Matrix ιR ιT ℂ) {R_T : Matrix ιT ιT ℂ} (hR : R_T.PosSemidef) :
    (signalPlusNoiseMatrix H R_T).PosDef :=
  Matrix.PosDef.one.add_posSemidef (hR.mul_mul_conjTranspose_same H)

/-- If the transmit covariance `R_T` is positive semidefinite, then the determinant of the
signal-plus-noise matrix `I + H R_T Hᴴ` has real part at least `1`. -/
theorem one_le_re_det_signalPlusNoiseMatrix [Fintype ιT] [Fintype ιR] [DecidableEq ιR]
    (H : Matrix ιR ιT ℂ) {R_T : Matrix ιT ιT ℂ} (hR : R_T.PosSemidef) :
    1 ≤ (signalPlusNoiseMatrix H R_T).det.re := by
  have hS : (signalPlusNoiseMatrix H R_T - 1).PosSemidef := by
    simpa [signalPlusNoiseMatrix_def] using hR.mul_mul_conjTranspose_same H
  simpa using (Matrix.PosDef.one (R := ℂ)).re_det_le_of_sub_posSemidef hS

/-- If the transmit covariance `R_T` is positive semidefinite, then the determinant of
`I + H R_T Hᴴ` has strictly positive real part, zero imaginary part, is nonzero, and is a unit. -/
theorem det_signalPlusNoiseMatrix_pos [Fintype ιT] [Fintype ιR] [DecidableEq ιR]
    (H : Matrix ιR ιT ℂ) {R_T : Matrix ιT ιT ℂ} (hR : R_T.PosSemidef) :
    0 < (signalPlusNoiseMatrix H R_T).det.re ∧
      (signalPlusNoiseMatrix H R_T).det.im = 0 ∧
      (signalPlusNoiseMatrix H R_T).det ≠ 0 ∧
      IsUnit (signalPlusNoiseMatrix H R_T).det := by
  have hM_pd : (signalPlusNoiseMatrix H R_T).PosDef := posDef_signalPlusNoiseMatrix H hR
  have hre : 0 < (signalPlusNoiseMatrix H R_T).det.re :=
    lt_of_lt_of_le zero_lt_one (one_le_re_det_signalPlusNoiseMatrix H hR)
  have him : (signalPlusNoiseMatrix H R_T).det.im = 0 := by
    rw [hM_pd.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    exact Complex.ofReal_im _
  have hne : (signalPlusNoiseMatrix H R_T).det ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  exact ⟨hre, him, hne, hne.isUnit⟩

/-- For positive semidefinite transmit covariance `R_T`, the determinant of `I + H R_T Hᴴ`
equals the complexification of its real part. -/
theorem ofReal_re_det_signalPlusNoiseMatrix [Fintype ιT] [Fintype ιR] [DecidableEq ιR]
    (H : Matrix ιR ιT ℂ) {R_T : Matrix ιT ιT ℂ} (hR : R_T.PosSemidef) :
    ((signalPlusNoiseMatrix H R_T).det.re : ℂ) = (signalPlusNoiseMatrix H R_T).det :=
  Complex.ext rfl (det_signalPlusNoiseMatrix_pos H hR).2.1.symm

/-- Achievable rate `C(z_IRS) = log₂ det(I + H(z_IRS) R_T H(z_IRS)ᴴ)` of the IRS-assisted MIMO
communication system. -/
noncomputable def achievableRate [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) : ℝ :=
  Real.logb 2 (signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T).det.re

theorem achievableRate_def [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    achievableRate A B C Z_S R_T z_IRS =
      Real.logb 2 (signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T).det.re := by
  rfl

/-- On finite `Fin N_R` receive ports, `achievableRate` coincides with `PaperLib`'s canonical
instantaneous MIMO capacity `InformationTheory.mimoInstCapacity (H R_T Hᴴ)`. -/
theorem achievableRate_eq_mimoInstCapacity {N_R : ℕ} [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    (A : Matrix (Fin N_R) ιT ℂ) (B : Matrix (Fin N_R) ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    achievableRate A B C Z_S R_T z_IRS =
      InformationTheory.mimoInstCapacity
        (channelMatrixABC A B C Z_S z_IRS * R_T * (channelMatrixABC A B C Z_S z_IRS)ᴴ) := by
  rw [achievableRate_def, InformationTheory.mimoInstCapacity_def, signalPlusNoiseMatrix_def]

/-- Spectral eigenvalue formula for `achievableRate` on `Fin N_R` receive ports via
`InformationTheory.mimoInstCapacityNats_eq_sum_eigenvalues`. -/
theorem achievableRate_eq_sum_eigenvalues {N_R : ℕ} [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    (A : Matrix (Fin N_R) ιT ℂ) (B : Matrix (Fin N_R) ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) {R_T : Matrix ιT ιT ℂ} (hR : R_T.PosSemidef) (z_IRS : ιS → ℂ) :
    let H := channelMatrixABC A B C Z_S z_IRS
    achievableRate A B C Z_S R_T z_IRS =
      ∑ i : Fin N_R,
        Real.logb 2 (1 + (hR.mul_mul_conjTranspose_same H).isHermitian.eigenvalues i) := by
  intro H
  rw [achievableRate_eq_mimoInstCapacity, InformationTheory.mimoInstCapacity_eq_div_log,
    InformationTheory.mimoInstCapacityNats_eq_sum_eigenvalues (hR.mul_mul_conjTranspose_same H),
    Finset.sum_div]
  rfl

/-- Weinstein–Aronszajn dual capacity formula for isotropic transmit covariance
`R_T = I_{N_T} / N_T` via `InformationTheory.mimoInstCapacity_smul_mul_conjTranspose`. -/
theorem achievableRate_transmitCovariance_eq_mimoInstCapacity_comm
    {N_T N_R : ℕ} [Fintype ιS] [DecidableEq ιS]
    (A : Matrix (Fin N_R) (Fin N_T) ℂ) (B : Matrix (Fin N_R) ιS ℂ) (C : Matrix ιS (Fin N_T) ℂ)
    (Z_S : Matrix ιS ιS ℂ) (z_IRS : ιS → ℂ) :
    let H := channelMatrixABC A B C Z_S z_IRS
    achievableRate A B C Z_S (transmitCovariance (Fin N_T)) z_IRS =
      InformationTheory.mimoInstCapacity ((N_T : ℝ)⁻¹ • (Hᴴ * H)) := by
  intro H
  rw [achievableRate_eq_mimoInstCapacity, transmitCovariance_eq_real_smul, Fintype.card_fin]
  have hsmul : H * (((N_T : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) * Hᴴ =
      (N_T : ℝ)⁻¹ • (H * Hᴴ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hsmul, InformationTheory.mimoInstCapacity_smul_mul_conjTranspose]

/-- For any positive semidefinite transmit covariance matrix `R_T` (in particular for
`transmitCovariance ιT`), the achievable rate `C(z_IRS)` is nonnegative. -/
theorem achievableRate_nonneg [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) {R_T : Matrix ιT ιT ℂ} (hR : R_T.PosSemidef) (z_IRS : ιS → ℂ) :
    0 ≤ achievableRate A B C Z_S R_T z_IRS :=
  Real.logb_nonneg one_lt_two
    (one_le_re_det_signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) hR)

/-- When the effective channel matrix `H(z_IRS)` is zero, the achievable rate vanishes. -/
@[simp, grind =]
theorem achievableRate_zero_channel [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    [Fintype ιR] [DecidableEq ιR]
    {A : Matrix ιR ιT ℂ} {B : Matrix ιR ιS ℂ} {C : Matrix ιS ιT ℂ}
    {Z_S : Matrix ιS ιS ℂ} (R_T : Matrix ιT ιT ℂ) {z_IRS : ιS → ℂ}
    (hH : channelMatrixABC A B C Z_S z_IRS = 0) :
    achievableRate A B C Z_S R_T z_IRS = 0 := by
  simp [achievableRate, hH]

end Papers.arxiv_2302_11130
