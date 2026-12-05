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

public import PaperLib.Analysis.Matrix.Wirtinger
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Papers.arxiv_2302_11130.ChannelModel
public import Papers.arxiv_2302_11130.MutualCoupling
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Wirtinger Gradient of the IRS-Assisted MIMO Achievable Rate

This module formalizes the resolvent differentiation lemma (Appendix I, Lemma 1), the determinant
factorization of the signal-plus-noise matrix (Section IV and Appendix I, Eqs. (17)–(18)), the
affine log-determinant matrix derivative identity (Appendix I, line 409), and the closed-form
Wirtinger derivative and complex conjugate gradient (Section IV, Eq. (14) and Appendix I,
Eqs. (20)–(21)) of Mohamed Akrout, Faouzi Bellili, Amine Mezghani, and Josef A. Nossek,
*"Physically Consistent Models for Intelligent Reflective Surface-assisted Communications under
Mutual Coupling and Element Size Constraint"* (`arXiv:2302.11130v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11130.matrixQ`: IRS resolvent matrix
  $\bm{Q}(\bm{z}_{\mathrm{IRS}}) =
  (\mathrm{diag}(\bm{z}_{\mathrm{IRS}}) + \bm{Z}_{\mathrm{S}})^{-1}$.
- `Papers.arxiv_2302_11130.basisVec` and `Papers.arxiv_2302_11130.basisMatrix`: canonical basis
  vector $\bm{e}_k$ and rank-one basis matrix $\bm{e}_k \bm{e}_k^{\mathsf{T}}$.
- `Papers.arxiv_2302_11130.hasDerivAt_det`,
  `Papers.arxiv_2302_11130.differentiableAt_det_affine`,
  `Papers.arxiv_2302_11130.fderiv_det_affine_apply`,
  `Papers.arxiv_2302_11130.differentiableAt_complexLog_det_affine`, and
  `Papers.arxiv_2302_11130.fderiv_complexLog_det_affine_single`: Jacobi's determinant derivative
  formula and the affine log-determinant matrix derivative identity
  $\frac{\partial}{\partial \bm{X}} \log \det(\bm{S}\bm{X}\bm{T} + \bm{Y}) =
  (\bm{T}(\bm{S}\bm{X}\bm{T} + \bm{Y})^{-1}\bm{S})^{\mathsf{T}}$ (Appendix I, line 409).
- `Papers.arxiv_2302_11130.hasDerivAt_matrix_inv_apply`,
  `Papers.arxiv_2302_11130.hasDerivAt_matrixQ_update`, and
  `Papers.arxiv_2302_11130.deriv_matrixQ_update`: entrywise matrix inverse derivative identity
  and Appendix I Lemma 1
  $\frac{\partial \bm{Q}}{\partial z_{\mathrm{IRS},k}} = -\bm{Q} \bm{e}_k \bm{e}_k^{\mathsf{T}}
  \bm{Q}$.
- `Papers.arxiv_2302_11130.matrixD`, `Papers.arxiv_2302_11130.matrixDSecIV`, and
  `Papers.arxiv_2302_11130.matrixE`: auxiliary matrices $\bm{D}$ and $\bm{E}$ in the determinant
  expansion of $C(\bm{z}_{\mathrm{IRS}})$.
- `Papers.arxiv_2302_11130.signalPlusNoiseMatrix_eq_expanded`,
  `Papers.arxiv_2302_11130.signalPlusNoiseMatrix_eq_matrixD_add_mul`, and
  `Papers.arxiv_2302_11130.achievableRate_eq_logb_det_matrixD_add`: determinant expansion
  $C(\bm{z}_{\mathrm{IRS}}) = \log_2 \det(\bm{D} + \bm{B} \bm{Q} \bm{E})$.
- `Papers.arxiv_2302_11130.matrixP` and `Papers.arxiv_2302_11130.irsMatrixP`: gradient factor
  matrix $\bm{P} = -\log_2(e) (\bm{E}(\bm{B}\bm{Q}\bm{E} + \bm{D})^{-1}\bm{B})\bm{Q}$.
- `Papers.arxiv_2302_11130.hasDerivAt_holomorphic_det_factor`,
  `Papers.arxiv_2302_11130.wirtingerDerivativeVec`,
  `Papers.arxiv_2302_11130.conjugateGradientVec`,
  `Papers.arxiv_2302_11130.hasFDerivAt_achievableRate`,
  `Papers.arxiv_2302_11130.fderiv_achievableRate_apply`,
  `Papers.arxiv_2302_11130.conjWirtingerGrad_achievableRate`,
  `Papers.arxiv_2302_11130.wirtingerGrad_achievableRate`,
  `Papers.arxiv_2302_11130.hasFDerivAt_achievableRate_update`,
  `Papers.arxiv_2302_11130.wirtingerDeriv_achievableRate_update`,
  `Papers.arxiv_2302_11130.conjWirtingerDeriv_achievableRate_update`,
  `Papers.arxiv_2302_11130.wirtingerDeriv_achievableRate_basisVec`, and
  `Papers.arxiv_2302_11130.conjWirtingerDeriv_achievableRate_basisVec`: full real Fréchet
  derivative and multivariable/coordinate Wirtinger gradients via `Matrix.wirtingerGrad`,
  `Matrix.conjWirtingerGrad`, `TauCeti.wirtingerDeriv`, and `TauCeti.conjWirtingerDeriv`.

## Source correspondence

- Section IV, Eqs. (14)–(15) (`\label{eq:grad-expression}`,
  `main.tex` lines 297–312): closed-form gradient $\nabla_{\bm{z}_{\mathrm{IRS}}} C =
  \mathrm{diag}(\bm{Q}\bm{P})^*$ and auxiliary matrices $\bm{P}, \bm{Q}, \bm{D}, \bm{E}$.
- Appendix I (`\label{appendix:gradient-derivation}`, `main.tex` lines 364–440): Lemma 1,
  determinant expansion Eqs. (17)–(18), affine log-det matrix derivative identity (line 409),
  element-wise
  Wirtinger derivative Eq. (20), and stacked gradient vector Eq. (21)
  (lines 430–438, specifically line 436).

## Formalization Notes

See `Papers.arxiv_2302_11130.PhaseShiftOptimization` and `README.md#formalization-notes` for
the missing Hermitian conjugate on $\bm{Q}$ in Section IV Eq. (15c) and the missing complex
conjugate in Appendix I Eq. (21) (line 436).
-/

public section

namespace Papers.arxiv_2302_11130

open Matrix Complex
open scoped Matrix BigOperators ComplexOrder

variable {ιT ιS ιR : Type*}

/-! ### Resolvent Matrix $\bm{Q}(\bm{z}_{\mathrm{IRS}})$ and Canonical Basis Matrix -/

/-- The IRS resolvent matrix
$\bm{Q}(\bm{z}_{\mathrm{IRS}}) = (\mathrm{diag}(\bm{z}_{\mathrm{IRS}}) + \bm{Z}_{\mathrm{S}})^{-1}$.
-/
noncomputable def matrixQ [Fintype ιS] [DecidableEq ιS]
    (Z_S : Matrix ιS ιS ℂ) (z_IRS : ιS → ℂ) : Matrix ιS ιS ℂ :=
  (Matrix.diagonal z_IRS + Z_S)⁻¹

theorem matrixQ_def [Fintype ιS] [DecidableEq ιS]
    (Z_S : Matrix ιS ιS ℂ) (z_IRS : ιS → ℂ) :
    matrixQ Z_S z_IRS = (Matrix.diagonal z_IRS + Z_S)⁻¹ := by
  rfl

theorem matrixQ_eq_inv_irsLoadMatrix_add [Fintype ιS] [DecidableEq ιS]
    (Z_S : Matrix ιS ιS ℂ) (z_IRS : ιS → ℂ) :
    matrixQ Z_S z_IRS = (irsLoadMatrix z_IRS + Z_S)⁻¹ := by
  rw [matrixQ_def, irsLoadMatrix_def]

/-- The reduced channel matrix expressed in terms of $\bm{Q}(\bm{z}_{\mathrm{IRS}})$:
$\bm{H}(\bm{z}_{\mathrm{IRS}}) = \bm{A} - \bm{B}\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{C}$. -/
theorem channelMatrixABC_eq_sub_mul_matrixQ [Fintype ιS] [DecidableEq ιS]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (z_IRS : ιS → ℂ) :
    channelMatrixABC A B C Z_S z_IRS = A - B * matrixQ Z_S z_IRS * C := by
  rw [channelMatrixABC_def, matrixQ_def]

/-- If the IRS mutual impedance matrix $\bm{Z}_{\mathrm{S}}$ is symmetric (by reciprocity), then
the resolvent matrix $\bm{Q}(\bm{z}_{\mathrm{IRS}})$ is symmetric. -/
theorem isSymm_matrixQ [Fintype ιS] [DecidableEq ιS]
    {Z_S : Matrix ιS ιS ℂ} (hS : Z_S.IsSymm) (z_IRS : ιS → ℂ) :
    (matrixQ Z_S z_IRS).IsSymm := by
  have hsum : (Matrix.diagonal z_IRS + Z_S).IsSymm :=
    (Matrix.isSymm_diagonal z_IRS).add hS
  rw [Matrix.IsSymm, matrixQ, Matrix.transpose_nonsing_inv, hsum.eq]

/-- Left-multiplication of $\bm{Q}(\bm{z}_{\mathrm{IRS}})$ by
$\mathrm{diag}(\bm{z}_{\mathrm{IRS}}) + \bm{Z}_{\mathrm{S}}$ yields the identity matrix when
$\mathrm{diag}(\bm{z}_{\mathrm{IRS}}) + \bm{Z}_{\mathrm{S}}$ is invertible. -/
theorem mul_matrixQ [Fintype ιS] [DecidableEq ιS]
    {Z_S : Matrix ιS ιS ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det) :
    (Matrix.diagonal z_IRS + Z_S) * matrixQ Z_S z_IRS = 1 :=
  Matrix.mul_nonsing_inv _ hQ

/-- Right-multiplication of $\bm{Q}(\bm{z}_{\mathrm{IRS}})$ by
$\mathrm{diag}(\bm{z}_{\mathrm{IRS}}) + \bm{Z}_{\mathrm{S}}$ yields the identity matrix when
$\mathrm{diag}(\bm{z}_{\mathrm{IRS}}) + \bm{Z}_{\mathrm{S}}$ is invertible. -/
theorem matrixQ_mul [Fintype ιS] [DecidableEq ιS]
    {Z_S : Matrix ιS ιS ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det) :
    matrixQ Z_S z_IRS * (Matrix.diagonal z_IRS + Z_S) = 1 :=
  Matrix.nonsing_inv_mul _ hQ

/-- Canonical $k$-th basis vector $\bm{e}_k = [0, \dots, 0, 1, 0, \dots, 0]^{\mathsf{T}}$ with a
single $1$ in position $k$. -/
def basisVec [DecidableEq ιS] (k : ιS) : ιS → ℂ :=
  Pi.single k 1

theorem basisVec_def [DecidableEq ιS] (k : ιS) :
    basisVec k = Pi.single k 1 := by
  rfl

@[grind =]
theorem basisVec_apply [DecidableEq ιS] (k i : ιS) :
    basisVec k i = if i = k then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

@[simp]
theorem basisVec_apply_same [DecidableEq ιS] (k : ιS) :
    basisVec k k = 1 := by
  simp [basisVec]

@[simp]
theorem basisVec_apply_ne [DecidableEq ιS] {k i : ιS} (h : i ≠ k) :
    basisVec k i = 0 := by
  simp [basisVec, h]

/-- Rank-one canonical basis matrix $\bm{e}_k \bm{e}_k^{\mathsf{T}}$ having $1$ at entry $(k, k)$
and $0$ elsewhere. -/
def basisMatrix [DecidableEq ιS] (k : ιS) : Matrix ιS ιS ℂ :=
  Matrix.vecMulVec (basisVec k) (basisVec k)

theorem basisMatrix_def [DecidableEq ιS] (k : ιS) :
    basisMatrix k = Matrix.vecMulVec (basisVec k) (basisVec k) := by
  rfl

@[grind =]
theorem basisMatrix_apply [DecidableEq ιS] (k i j : ιS) :
    basisMatrix k i j = if i = k ∧ j = k then 1 else 0 := by
  simp only [basisMatrix, Matrix.vecMulVec_apply, basisVec_apply]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]

theorem basisMatrix_eq_single [DecidableEq ιS] (k : ιS) :
    basisMatrix k = Matrix.single k k 1 := by
  ext i j
  rw [basisMatrix_apply, Matrix.single_apply]
  simp [eq_comm]

@[simp]
theorem basisMatrix_apply_same [DecidableEq ιS] (k : ιS) :
    basisMatrix k k k = 1 := by
  simp [basisMatrix_apply]

theorem isSymm_basisMatrix [DecidableEq ιS] (k : ιS) :
    (basisMatrix k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, basisMatrix_apply, and_comm]

theorem isHermitian_basisMatrix [DecidableEq ιS] (k : ιS) :
    (basisMatrix k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, basisMatrix_apply, and_comm]
  split_ifs <;> simp

/-- Entry $(i, j)$ of the product $\bm{M} (\bm{e}_k \bm{e}_k^{\mathsf{T}}) \bm{N}$ equals
$M_{i,k} N_{k,j}$. -/
@[simp, grind =]
theorem mul_basisMatrix_mul_apply {m n : Type*} [Fintype ιS] [DecidableEq ιS]
    (M : Matrix m ιS ℂ) (N : Matrix ιS n ℂ) (k : ιS) (i : m) (j : n) :
    (M * basisMatrix k * N) i j = M i k * N k j := by
  simp only [Matrix.mul_apply, basisMatrix_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      simp [hlk]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  · intro l _ hlk
    simp [hlk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Trace of $\bm{P} (\bm{e}_k \bm{e}_k^{\mathsf{T}}) \bm{Q}$ equals the $k$-th diagonal entry of
$\bm{Q}\bm{P}$. -/
@[simp, grind =]
theorem trace_mul_basisMatrix_mul [Fintype ιS] [DecidableEq ιS]
    (P Q : Matrix ιS ιS ℂ) (k : ιS) :
    Matrix.trace (P * basisMatrix k * Q) = (Q * P) k k := by
  simp only [Matrix.trace, Matrix.diag_apply, mul_basisMatrix_mul_apply]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Trace pairing against the standard matrix unit `Matrix.single i j (1 : ℂ)` extracts
`(Mᵀ) i j`. -/
theorem trace_mul_single {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (M : Matrix q p ℂ) (i : p) (j : q) :
    Matrix.trace (M * Matrix.single i j (1 : ℂ)) = (Mᵀ) i j := by
  simp only [Matrix.trace, Matrix.transpose_apply]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      simp [hli.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · intro r _ hrj
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hrj.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-! ### Jacobi's Determinant Derivative, Affine Log-Det Identity, and Appendix I Lemma 1 -/

section MatrixCalculus

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_finset_sum {𝕜 𝔽 ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup 𝔽] [NormedSpace 𝕜 𝔽]
    (s : Finset ι) {f : ι → 𝕜 → 𝔽} {f' : ι → 𝔽} {b : 𝕜}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) b) :
    HasDerivAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, f' i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const b (0 : 𝔽)
  | @insert a s ha ih =>
    have hEq : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      ext w
      exact Finset.sum_insert ha
    rw [hEq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def rowsToMatrixCLM (𝕜 𝔽 : Type*) [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝔽] [NormedAlgebra 𝕜 𝔽] (n : Type*) :
    (n → n → 𝔽) →L[𝕜] Matrix n n 𝔽 :=
  { toLinearMap := ((Matrix.ofLinearEquiv 𝔽).toLinearMap).restrictScalars 𝕜
    cont := (continuous_id : Continuous (fun X : n → n → 𝔽 ↦ X)).matrixOf }

private lemma hasDerivAt_of_entries {𝕜 𝔽 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝔽] [NormedAlgebra 𝕜 𝔽] {n : Type*} [Finite n]
    {M : 𝕜 → Matrix n n 𝔽} {M' : Matrix n n 𝔽} {z₀ : 𝕜}
    (hM : ∀ i j, HasDerivAt (fun z ↦ M z i j) (M' i j) z₀) :
    HasDerivAt M M' z₀ := by
  have := Fintype.ofFinite n
  have hRow : ∀ i : n, HasFDerivAt (fun z (j : n) ↦ M z i j)
      (ContinuousLinearMap.pi fun j : n ↦ (1 : 𝕜 →L[𝕜] 𝕜).smulRight (M' i j)) z₀ :=
    fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hM i j).hasFDerivAt
  have hPi : HasFDerivAt (fun z (i j : n) ↦ M z i j)
      (ContinuousLinearMap.pi fun i : n ↦
        ContinuousLinearMap.pi fun j : n ↦ (1 : 𝕜 →L[𝕜] 𝕜).smulRight (M' i j)) z₀ :=
    (hasFDerivAt_pi (φ := fun i z j ↦ M z i j)).mpr hRow
  refine ((rowsToMatrixCLM 𝕜 𝔽 n).hasFDerivAt.comp z₀ hPi).hasDerivAt.congr_deriv ?_
  ext i j
  change ((ContinuousLinearMap.pi fun i : n ↦
    ContinuousLinearMap.pi fun j : n ↦ (1 : 𝕜 →L[𝕜] 𝕜).smulRight (M' i j)) 1) i j = M' i j
  simp

/-- Jacobi's determinant derivative formula derived from `Matrix.hasFDerivAt_det`:
if $\bm{M} : \mathbb{K} \to \mathrm{Matrix}(n, n, \mathbb{F})$ is entrywise differentiable at
$z_0$ with derivative matrix $\bm{M}'$ and $\bm{M}(z_0)$ is invertible, then
$\frac{\mathrm{d}}{\mathrm{d}z} \det \bm{M}(z)\big|_{z=z_0} =
(\det \bm{M}(z_0)) \mathrm{Tr}(\bm{M}(z_0)^{-1} \bm{M}')$. -/
theorem hasDerivAt_det {𝕜 𝔽 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝔽] [NormedAlgebra 𝕜 𝔽]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : 𝕜 → Matrix n n 𝔽} {M' : Matrix n n 𝔽} {z₀ : 𝕜}
    (hM : ∀ i j, HasDerivAt (fun z ↦ M z i j) (M' i j) z₀)
    (hUnit : IsUnit (M z₀).det) :
    HasDerivAt (fun z ↦ (M z).det) ((M z₀).det * Matrix.trace ((M z₀)⁻¹ * M')) z₀ := by
  have hDet : HasFDerivAt (det : Matrix n n 𝔽 → 𝔽) _ (M z₀) :=
    (Matrix.hasFDerivAt_det hUnit).restrictScalars 𝕜
  have hComp := hDet.comp_hasDerivAt z₀ (hasDerivAt_of_entries hM)
  refine hComp.congr_deriv ?_
  change (M z₀).det * Matrix.trace ((ContinuousLinearMap.mul 𝔽 (Matrix n n 𝔽)) (M z₀)⁻¹ M') = _
  simp [ContinuousLinearMap.mul_apply']

private noncomputable def mulSandwichCLM {m p q : Type*} [Fintype p] [Fintype q]
    (S : Matrix m p ℂ) (T : Matrix q m ℂ) : Matrix p q ℂ →L[ℂ] Matrix m m ℂ :=
  ({ toFun := fun W ↦ S * W * T
     map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun c A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
    Matrix p q ℂ →ₗ[ℂ] Matrix m m ℂ).toContinuousLinearMap

private noncomputable def affineDetCLM {m p q : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q]
    (S : Matrix m p ℂ) (T : Matrix q m ℂ) (Y : Matrix m m ℂ) (X : Matrix p q ℂ) :
    Matrix p q ℂ →L[ℂ] ℂ :=
  ({ toFun := fun H ↦
      (S * X * T + Y).det * Matrix.trace (T * (S * X * T + Y)⁻¹ * S * H)
     map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.trace_add, mul_add]
     map_smul' := fun c A ↦ by
       simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
       ring } : Matrix p q ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap

private lemma hasFDerivAt_det_affine_clm {m p q : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q]
    (S : Matrix m p ℂ) (T : Matrix q m ℂ) (Y : Matrix m m ℂ) {X : Matrix p q ℂ}
    (hUnit : IsUnit (S * X * T + Y).det) :
    HasFDerivAt (fun W : Matrix p q ℂ ↦ (S * W * T + Y).det)
      (affineDetCLM S T Y X) X := by
  have hAff : HasFDerivAt (fun W : Matrix p q ℂ ↦ S * W * T + Y) (mulSandwichCLM S T) X :=
    (mulSandwichCLM S T).hasFDerivAt.add_const Y
  refine ((Matrix.hasFDerivAt_det hUnit).comp X hAff).congr_fderiv ?_
  ext H
  change (S * X * T + Y).det * Matrix.trace ((S * X * T + Y)⁻¹ * (S * H * T)) =
    (S * X * T + Y).det * Matrix.trace (T * (S * X * T + Y)⁻¹ * S * H)
  congr 1
  have hassoc : (S * X * T + Y)⁻¹ * (S * H * T) = ((S * X * T + Y)⁻¹ * S * H) * T := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Complex differentiability of `W ↦ (S * W * T + Y).det` at any matrix `X` where
`S * X * T + Y` is invertible. -/
theorem differentiableAt_det_affine {m p q : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q]
    (S : Matrix m p ℂ) (T : Matrix q m ℂ) (Y : Matrix m m ℂ) {X : Matrix p q ℂ}
    (hUnit : IsUnit (S * X * T + Y).det) :
    DifferentiableAt ℂ (fun W : Matrix p q ℂ ↦ (S * W * T + Y).det) X :=
  (hasFDerivAt_det_affine_clm S T Y hUnit).differentiableAt

/-- Matrix Fréchet derivative of `W ↦ (S * W * T + Y).det` in direction `H`:
`D(W ↦ det(S W T + Y))(X)(H) = det(S X T + Y) · Tr(T (S X T + Y)⁻¹ S H)`. -/
theorem fderiv_det_affine_apply {m p q : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q]
    (S : Matrix m p ℂ) (T : Matrix q m ℂ) (Y : Matrix m m ℂ) {X : Matrix p q ℂ}
    (hUnit : IsUnit (S * X * T + Y).det) (H : Matrix p q ℂ) :
    fderiv ℂ (fun W : Matrix p q ℂ ↦ (S * W * T + Y).det) X H =
      (S * X * T + Y).det * Matrix.trace (T * (S * X * T + Y)⁻¹ * S * H) := by
  rw [(hasFDerivAt_det_affine_clm S T Y hUnit).fderiv]
  rfl

/-- Complex differentiability of `W ↦ Complex.log (S * W * T + Y).det` whenever
`(S * X * T + Y).det ∈ Complex.slitPlane`. -/
theorem differentiableAt_complexLog_det_affine {m p q : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q]
    (S : Matrix m p ℂ) (T : Matrix q m ℂ) (Y : Matrix m m ℂ) {X : Matrix p q ℂ}
    (hSlit : (S * X * T + Y).det ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun W : Matrix p q ℂ ↦ Complex.log (S * W * T + Y).det) X := by
  have hUnit : IsUnit (S * X * T + Y).det := (Complex.slitPlane_ne_zero hSlit).isUnit
  exact ((hasFDerivAt_det_affine_clm S T Y hUnit).clog hSlit).differentiableAt

/-- General matrix log-determinant derivative identity (Appendix I, line 409) in direction `H`:
`D(W ↦ log det(S W T + Y))(X)(H) = Tr(T (S X T + Y)⁻¹ S H)`. -/
theorem fderiv_complexLog_det_affine_apply {m p q : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q]
    (S : Matrix m p ℂ) (T : Matrix q m ℂ) (Y : Matrix m m ℂ) {X : Matrix p q ℂ}
    (hSlit : (S * X * T + Y).det ∈ Complex.slitPlane) (H : Matrix p q ℂ) :
    fderiv ℂ (fun W : Matrix p q ℂ ↦ Complex.log (S * W * T + Y).det) X H =
      Matrix.trace (T * (S * X * T + Y)⁻¹ * S * H) := by
  have hNe : (S * X * T + Y).det ≠ 0 := Complex.slitPlane_ne_zero hSlit
  have hLog := (hasFDerivAt_det_affine_clm S T Y hNe.isUnit).clog hSlit
  have hfd :
      fderiv ℂ (fun W : Matrix p q ℂ ↦ Complex.log (S * W * T + Y).det) X =
        ((S * X * T + Y).det)⁻¹ • affineDetCLM S T Y X :=
    hLog.fderiv
  rw [hfd]
  change (S * X * T + Y).det⁻¹ *
      ((S * X * T + Y).det * Matrix.trace (T * (S * X * T + Y)⁻¹ * S * H)) = _
  rw [inv_mul_cancel_left₀ hNe]

/-- Coordinatewise matrix log-determinant derivative identity (Appendix I, line 409):
$\frac{\partial}{\partial X_{i,j}} \log\det(\bm{S}\bm{X}\bm{T} + \bm{Y}) =
\big((\bm{T}(\bm{S}\bm{X}\bm{T} + \bm{Y})^{-1}\bm{S})^{\mathsf{T}}\big)_{i,j}$. -/
theorem fderiv_complexLog_det_affine_single {m p q : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (S : Matrix m p ℂ) (T : Matrix q m ℂ) (Y : Matrix m m ℂ) {X : Matrix p q ℂ}
    (hSlit : (S * X * T + Y).det ∈ Complex.slitPlane) (i : p) (j : q) :
    fderiv ℂ (fun W : Matrix p q ℂ ↦ Complex.log (S * W * T + Y).det) X (Matrix.single i j 1) =
      ((T * (S * X * T + Y)⁻¹ * S)ᵀ) i j := by
  rw [fderiv_complexLog_det_affine_apply S T Y hSlit, trace_mul_single]

private lemma hasFDerivAt_det_ofRows {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A.det) :
    HasFDerivAt (fun M : n → n → ℂ ↦ (Matrix.of M).det)
      (A.det •
        ({ toFun := fun H : n → n → ℂ ↦ Matrix.trace (A⁻¹ * Matrix.of H)
           map_add' := fun H₁ H₂ ↦ by
             change Matrix.trace (A⁻¹ * (Matrix.of H₁ + Matrix.of H₂)) = _
             rw [Matrix.mul_add, Matrix.trace_add]
           map_smul' := fun c H ↦ by
             change Matrix.trace (A⁻¹ * (c • Matrix.of H)) = _
             rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] } :
          (n → n → ℂ) →ₗ[ℂ] ℂ).toContinuousLinearMap)
      (fun i j ↦ A i j) := by
  have hDet :
      HasFDerivAt (det : Matrix n n ℂ → ℂ) _ (rowsToMatrixCLM ℂ ℂ n (fun i j ↦ A i j)) :=
    Matrix.hasFDerivAt_det hA
  refine (hDet.comp (fun i j ↦ A i j) (rowsToMatrixCLM ℂ ℂ n).hasFDerivAt).congr_fderiv ?_
  ext H
  change (Matrix.of fun i j ↦ A i j).det *
      Matrix.trace
        ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)) (Matrix.of fun i j ↦ A i j)⁻¹ (Matrix.of H)) =
    A.det * Matrix.trace (A⁻¹ * Matrix.of H)
  rw [ContinuousLinearMap.mul_apply']
  rfl

/-- Entrywise derivative of a matrix inverse $\bm{G}(w)^{-1}$:
$\frac{\partial (\bm{G}^{-1})}{\partial w} = -\bm{G}^{-1} \frac{\partial \bm{G}}{\partial w}
\bm{G}^{-1}$. -/
theorem hasDerivAt_matrix_inv_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : Type*} [Fintype n] [DecidableEq n]
    {G : 𝕜 → Matrix n n 𝕜} {G' : Matrix n n 𝕜} {b : 𝕜}
    (hG : ∀ i j, HasDerivAt (fun w ↦ G w i j) (G' i j) b)
    (hUnit : IsUnit (G b).det) (i j : n) :
    HasDerivAt (fun w ↦ (G w)⁻¹ i j) ((-(G b)⁻¹ * G' * (G b)⁻¹) i j) b := by
  have hGmat : HasDerivAt G G' b := hasDerivAt_of_entries hG
  have hDiffDet : DifferentiableAt 𝕜 (fun w ↦ (G w).det) b :=
    (Matrix.differentiable_det (G b)).comp b hGmat.differentiableAt
  have hDetNe : (G b).det ≠ 0 := hUnit.ne_zero
  have hAdj : ∀ r s, DifferentiableAt 𝕜 (fun w ↦ (G w).adjugate r s) b := by
    intro r s
    have hEq : (fun w ↦ (G w).adjugate r s) =
        fun w ↦ ((G w).updateRow s (Pi.single r (1 : 𝕜))).det := by
      ext w
      exact Matrix.adjugate_apply (G w) r s
    rw [hEq]
    have hUpd : DifferentiableAt 𝕜 (fun w ↦ (G w).updateRow s (Pi.single r (1 : 𝕜))) b := by
      have hEnt : ∀ a c,
          HasDerivAt (fun w ↦ (G w).updateRow s (Pi.single r (1 : 𝕜)) a c)
            (if a = s then 0 else G' a c) b := by
        intro a c
        by_cases ha : a = s
        · subst ha
          simpa using hasDerivAt_const b ((Pi.single r (1 : 𝕜) : n → 𝕜) c)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
          simpa [Matrix.updateRow_ne ha] using hG a c
      exact (hasDerivAt_of_entries hEnt).differentiableAt
    exact (Matrix.differentiable_det _).comp b hUpd
  have hDiffInv : ∀ r s, DifferentiableAt 𝕜 (fun w ↦ (G w)⁻¹ r s) b := by
    intro r s
    have hEq : (fun w ↦ (G w)⁻¹ r s) = fun w ↦ ((G w).det)⁻¹ * (G w).adjugate r s := by
      ext w
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hEq]
    exact (hDiffDet.inv hDetNe).mul (hAdj r s)
  let H' : Matrix n n 𝕜 := fun r s ↦ deriv (fun w ↦ (G w)⁻¹ r s) b
  have hH : ∀ r s, HasDerivAt (fun w ↦ (G w)⁻¹ r s) (H' r s) b :=
    fun r s ↦ (hDiffInv r s).hasDerivAt
  have hEvNe : ∀ᶠ w in nhds b, (G w).det ≠ 0 :=
    hDiffDet.continuousAt.eventually_ne hDetNe
  have hProdEq : ∀ r s, (G' * (G b)⁻¹ + G b * H') r s = 0 := by
    intro r s
    have hEvConst :
        (fun w ↦ ∑ l : n, G w r l * (G w)⁻¹ l s) =ᶠ[nhds b]
          fun _ ↦ (1 : Matrix n n 𝕜) r s := by
      filter_upwards [hEvNe] with w hw
      change (G w * (G w)⁻¹) r s = (1 : Matrix n n 𝕜) r s
      rw [Matrix.mul_nonsing_inv _ hw.isUnit]
    have hDerivZero : HasDerivAt (fun w ↦ ∑ l : n, G w r l * (G w)⁻¹ l s) 0 b :=
      (hasDerivAt_const b ((1 : Matrix n n 𝕜) r s)).congr_of_eventuallyEq hEvConst
    have hDerivSum :
        HasDerivAt (fun w ↦ ∑ l : n, G w r l * (G w)⁻¹ l s)
          (∑ l : n, (G' r l * (G b)⁻¹ l s + G b r l * H' l s)) b :=
      hasDerivAt_finset_sum Finset.univ fun l _ ↦ (hG r l).mul (hH l s)
    simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using
      hDerivSum.unique hDerivZero
  have hGbH : G b * H' = -(G' * (G b)⁻¹) := eq_neg_of_add_eq_zero_right (Matrix.ext hProdEq)
  have hH'_eq : H' = -(G b)⁻¹ * G' * (G b)⁻¹ := by
    calc H' = (1 : Matrix n n 𝕜) * H' := (Matrix.one_mul H').symm
      _ = ((G b)⁻¹ * G b) * H' := by rw [Matrix.nonsing_inv_mul _ hUnit]
      _ = (G b)⁻¹ * (G b * H') := Matrix.mul_assoc _ _ _
      _ = (G b)⁻¹ * (-(G' * (G b)⁻¹)) := by rw [hGbH]
      _ = -(G b)⁻¹ * G' * (G b)⁻¹ := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  rw [← hH'_eq]
  exact hH i j

end MatrixCalculus

/-- Entrywise derivative of $\mathrm{diag}(\mathrm{update}(\bm{z}_{\mathrm{IRS}}, k, z_k)) +
\bm{Z}_{\mathrm{S}}$ with respect to $z_k$ equals the rank-one basis matrix
$\bm{e}_k \bm{e}_k^{\mathsf{T}}$. -/
theorem hasDerivAt_diagonal_update_add [DecidableEq ιS]
    (Z_S : Matrix ιS ιS ℂ) (z_IRS : ιS → ℂ) (k i j : ιS) :
    HasDerivAt
      (fun z_k : ℂ ↦ (Matrix.diagonal (Function.update z_IRS k z_k) + Z_S) i j)
      (basisMatrix k i j) (z_IRS k) := by
  by_cases hij : i = k ∧ j = k
  · rcases hij with ⟨hik, hjk⟩
    subst i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Function.update_self,
      basisMatrix_apply_same]
    exact (hasDerivAt_id (z_IRS k)).add_const (Z_S k k)
  · have hConst :
        (fun z_k : ℂ ↦ (Matrix.diagonal (Function.update z_IRS k z_k) + Z_S) i j) =
          fun _ ↦ (if i = j then z_IRS i else 0) + Z_S i j := by
      ext z_k
      simp only [Matrix.add_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h
        have hik : i ≠ k := fun hik ↦ hij ⟨hik, hik⟩
        simp [Function.update_of_ne hik]
      · simp [h]
    have hBasisZero : basisMatrix k i j = 0 := by
      simp [basisMatrix_apply, hij]
    rw [hConst, hBasisZero]
    exact hasDerivAt_const (z_IRS k) _

/-- Partial derivative of the IRS resolvent matrix $\bm{Q}(\bm{z}_{\mathrm{IRS}})$ with respect to
the $k$-th IRS load $z_{\mathrm{IRS},k}$ (Appendix I, Lemma 1):
$\frac{\partial \bm{Q}}{\partial z_{\mathrm{IRS},k}} = -\bm{Q}(\bm{e}_k \bm{e}_k^{\mathsf{T}})
\bm{Q}$. -/
theorem hasDerivAt_matrixQ_update [Fintype ιS] [DecidableEq ιS]
    {Z_S : Matrix ιS ιS ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det) (k i j : ιS) :
    HasDerivAt
      (fun z_k : ℂ ↦ matrixQ Z_S (Function.update z_IRS k z_k) i j)
      ((-matrixQ Z_S z_IRS * basisMatrix k * matrixQ Z_S z_IRS) i j) (z_IRS k) := by
  have hUnit :
      IsUnit (Matrix.diagonal (Function.update z_IRS k (z_IRS k)) + Z_S).det := by
    rwa [Function.update_eq_self]
  have hInv := hasDerivAt_matrix_inv_apply
    (fun r s ↦ hasDerivAt_diagonal_update_add Z_S z_IRS k r s) hUnit i j
  simpa only [matrixQ, Function.update_eq_self] using hInv

/-- Matrix form of Appendix I, Lemma 1:
$\frac{\partial \bm{Q}}{\partial z_{\mathrm{IRS},k}} =
-\bm{Q}(\bm{e}_k \bm{e}_k^{\mathsf{T}})\bm{Q}$. -/
theorem deriv_matrixQ_update [Fintype ιS] [DecidableEq ιS]
    {Z_S : Matrix ιS ιS ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det) (k : ιS) :
    Matrix.of
        (fun i j ↦
          deriv (fun z_k : ℂ ↦ matrixQ Z_S (Function.update z_IRS k z_k) i j) (z_IRS k)) =
      -matrixQ Z_S z_IRS * basisMatrix k * matrixQ Z_S z_IRS := by
  ext i j
  exact (hasDerivAt_matrixQ_update hQ k i j).deriv

/-! ### Auxiliary Matrices $\bm{D}$ and $\bm{E}$ and Determinant Expansion (Eqs. (17)–(18)) -/

/-- Auxiliary matrix
$\bm{D} = \mathbf{I} + \bm{A}\bm{R}_{\mathrm{T}}\bm{A}^{\mathsf{H}} -
\bm{A}\bm{R}_{\mathrm{T}}\bm{C}^{\mathsf{H}}\bm{Q}(\bm{z}_{\mathrm{IRS}})^{\mathsf{H}}
\bm{B}^{\mathsf{H}}$ in the determinant factorization of $C(\bm{z}_{\mathrm{IRS}})$. -/
noncomputable def matrixD [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) : Matrix ιR ιR ℂ :=
  1 + A * R_T * Aᴴ - A * R_T * Cᴴ * (matrixQ Z_S z_IRS)ᴴ * Bᴴ

theorem matrixD_def [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    matrixD A B C Z_S R_T z_IRS =
      1 + A * R_T * Aᴴ - A * R_T * Cᴴ * (matrixQ Z_S z_IRS)ᴴ * Bᴴ := by
  rfl

/-- Auxiliary matrix
$\bm{D}_{\mathrm{SecIV}} = \mathbf{I} + \bm{A}\bm{R}_{\mathrm{T}}\bm{A}^{\mathsf{H}} -
\bm{A}\bm{R}_{\mathrm{T}}\bm{C}^{\mathsf{H}}\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{B}^{\mathsf{H}}$
as printed in Section IV Eq. (15c) without the Hermitian conjugate on $\bm{Q}$. -/
noncomputable def matrixDSecIV [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) : Matrix ιR ιR ℂ :=
  1 + A * R_T * Aᴴ - A * R_T * Cᴴ * matrixQ Z_S z_IRS * Bᴴ

theorem matrixDSecIV_def [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    matrixDSecIV A B C Z_S R_T z_IRS =
      1 + A * R_T * Aᴴ - A * R_T * Cᴴ * matrixQ Z_S z_IRS * Bᴴ := by
  rfl

/-- Auxiliary matrix
$\bm{E} = \bm{C}\bm{R}_{\mathrm{T}}(\bm{B}\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{C} -
\bm{A})^{\mathsf{H}}$. -/
noncomputable def matrixE [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) : Matrix ιS ιR ℂ :=
  C * R_T * (B * matrixQ Z_S z_IRS * C - A)ᴴ

theorem matrixE_def [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    matrixE A B C Z_S R_T z_IRS = C * R_T * (B * matrixQ Z_S z_IRS * C - A)ᴴ := by
  rfl

/-- Relationship between $\bm{E}$ and the Hermitian conjugate of the effective channel matrix
$\bm{H}(\bm{z}_{\mathrm{IRS}})$:
$\bm{E} = -\bm{C}\bm{R}_{\mathrm{T}}\bm{H}(\bm{z}_{\mathrm{IRS}})^{\mathsf{H}}$. -/
theorem matrixE_eq_neg_mul_channelMatrixABC_conjTranspose
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    matrixE A B C Z_S R_T z_IRS = -C * R_T * (channelMatrixABC A B C Z_S z_IRS)ᴴ := by
  rw [matrixE_def, channelMatrixABC_eq_sub_mul_matrixQ]
  have hSub : (B * matrixQ Z_S z_IRS * C - A)ᴴ = -(A - B * matrixQ Z_S z_IRS * C)ᴴ := by
    rw [← neg_sub A (B * matrixQ Z_S z_IRS * C), Matrix.conjTranspose_neg]
  rw [hSub, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul]

/-- Expansion of the signal-plus-noise matrix
$\mathbf{I} + \bm{H}\bm{R}_{\mathrm{T}}\bm{H}^{\mathsf{H}}$ in terms of $\bm{A}, \bm{B}, \bm{C}$,
and $\bm{Q}(\bm{z}_{\mathrm{IRS}})$. -/
theorem signalPlusNoiseMatrix_eq_expanded
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T =
      1 + A * R_T * Aᴴ - A * R_T * Cᴴ * (matrixQ Z_S z_IRS)ᴴ * Bᴴ -
        B * matrixQ Z_S z_IRS * C * R_T * (A - B * matrixQ Z_S z_IRS * C)ᴴ := by
  rw [signalPlusNoiseMatrix_def, channelMatrixABC_eq_sub_mul_matrixQ]
  have h1 :
      (A - B * matrixQ Z_S z_IRS * C) * R_T * (A - B * matrixQ Z_S z_IRS * C)ᴴ =
        A * R_T * (A - B * matrixQ Z_S z_IRS * C)ᴴ -
          B * matrixQ Z_S z_IRS * C * R_T * (A - B * matrixQ Z_S z_IRS * C)ᴴ := by
    rw [Matrix.sub_mul, Matrix.sub_mul]
  have h2 :
      A * R_T * (A - B * matrixQ Z_S z_IRS * C)ᴴ =
        A * R_T * Aᴴ - A * R_T * Cᴴ * (matrixQ Z_S z_IRS)ᴴ * Bᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
  rw [h1, h2, add_sub_assoc, add_sub_assoc]

/-- Expansion of the achievable rate $C(\bm{z}_{\mathrm{IRS}})$ (Appendix I, Eq. (17)). -/
theorem achievableRate_eq_expanded
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    achievableRate A B C Z_S R_T z_IRS =
      Real.logb 2
        (1 + A * R_T * Aᴴ - A * R_T * Cᴴ * (matrixQ Z_S z_IRS)ᴴ * Bᴴ -
          B * matrixQ Z_S z_IRS * C * R_T * (A - B * matrixQ Z_S z_IRS * C)ᴴ).det.re := by
  rw [achievableRate_def, signalPlusNoiseMatrix_eq_expanded]

/-- Factorization of the signal-plus-noise matrix as
$\mathbf{I} + \bm{H}\bm{R}_{\mathrm{T}}\bm{H}^{\mathsf{H}} =
\bm{D} + \bm{B}\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{E}$. -/
theorem signalPlusNoiseMatrix_eq_matrixD_add_mul
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T =
      matrixD A B C Z_S R_T z_IRS +
        B * matrixQ Z_S z_IRS * matrixE A B C Z_S R_T z_IRS := by
  rw [signalPlusNoiseMatrix_eq_expanded, matrixD_def, matrixE_def]
  have hSub :
      (B * matrixQ Z_S z_IRS * C - A)ᴴ = -(A - B * matrixQ Z_S z_IRS * C)ᴴ := by
    rw [← neg_sub A (B * matrixQ Z_S z_IRS * C), Matrix.conjTranspose_neg]
  rw [hSub, Matrix.mul_neg, Matrix.mul_neg, ← sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

/-- Commuted addition form
$\mathbf{I} + \bm{H}\bm{R}_{\mathrm{T}}\bm{H}^{\mathsf{H}} =
\bm{B}\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{E} + \bm{D}$. -/
theorem signalPlusNoiseMatrix_eq_mul_add_matrixD
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T =
      B * matrixQ Z_S z_IRS * matrixE A B C Z_S R_T z_IRS +
        matrixD A B C Z_S R_T z_IRS := by
  rw [signalPlusNoiseMatrix_eq_matrixD_add_mul, add_comm]

/-- Compact determinant form $C(\bm{z}_{\mathrm{IRS}}) =
\log_2 \det(\bm{D} + \bm{B}\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{E})$ (Appendix I, Eq. (18)). -/
theorem achievableRate_eq_logb_det_matrixD_add
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    achievableRate A B C Z_S R_T z_IRS =
      Real.logb 2
        (matrixD A B C Z_S R_T z_IRS +
          B * matrixQ Z_S z_IRS * matrixE A B C Z_S R_T z_IRS).det.re := by
  rw [achievableRate_def, signalPlusNoiseMatrix_eq_matrixD_add_mul]

/-- Exact difference between $\bm{D}_{\mathrm{SecIV}}$ (without Hermitian conjugate on $\bm{Q}$)
and $\bm{D}$ (with $\bm{Q}^{\mathsf{H}}$):
$\bm{D}_{\mathrm{SecIV}} - \bm{D} =
\bm{A}\bm{R}_{\mathrm{T}}\bm{C}^{\mathsf{H}}(\bm{Q}^{\mathsf{H}} - \bm{Q})\bm{B}^{\mathsf{H}}$. -/
theorem matrixDSecIV_sub_matrixD
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    matrixDSecIV A B C Z_S R_T z_IRS - matrixD A B C Z_S R_T z_IRS =
      A * R_T * Cᴴ * ((matrixQ Z_S z_IRS)ᴴ - matrixQ Z_S z_IRS) * Bᴴ := by
  rw [matrixDSecIV_def, matrixD_def, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- When the direct link vanishes ($\bm{A} = \mathbf{0}$, as in Section V where
$\bm{Z}_{\mathrm{RT}} = \mathbf{0}$), both $\bm{D}_{\mathrm{SecIV}}$ and $\bm{D}$ reduce to the
identity matrix $\mathbf{I}$ and therefore coincide. -/
@[simp, grind =]
theorem matrixDSecIV_eq_matrixD_of_auxMatrixA_zero
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [DecidableEq ιR]
    (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    matrixDSecIV (0 : Matrix ιR ιT ℂ) B C Z_S R_T z_IRS =
      matrixD (0 : Matrix ιR ιT ℂ) B C Z_S R_T z_IRS := by
  simp [matrixDSecIV_def, matrixD_def]

@[simp, grind =]
theorem matrixD_zero_left
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [DecidableEq ιR]
    (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    matrixD (0 : Matrix ιR ιT ℂ) B C Z_S R_T z_IRS = 1 := by
  simp [matrixD_def]

/-! ### Matrix $\bm{P}$, Wirtinger Derivative Vectors, and Gradient Identities -/

/-- Auxiliary gradient factor matrix
$\bm{P} = -\log_2(e) (\bm{E}(\bm{B}\bm{Q}\bm{E} + \bm{D})^{-1}\bm{B})\bm{Q}$. -/
noncomputable def matrixP [Fintype ιS] [Fintype ιR] [DecidableEq ιR]
    (B : Matrix ιR ιS ℂ) (D : Matrix ιR ιR ℂ) (E : Matrix ιS ιR ℂ)
    (Q : Matrix ιS ιS ℂ) : Matrix ιS ιS ℂ :=
  (-((Real.logb 2 (Real.exp 1) : ℝ) : ℂ)) • ((E * (B * Q * E + D)⁻¹ * B) * Q)

theorem matrixP_def [Fintype ιS] [Fintype ιR] [DecidableEq ιR]
    (B : Matrix ιR ιS ℂ) (D : Matrix ιR ιR ℂ) (E : Matrix ιS ιR ℂ)
    (Q : Matrix ιS ιS ℂ) :
    matrixP B D E Q =
      (-((Real.logb 2 (Real.exp 1) : ℝ) : ℂ)) • ((E * (B * Q * E + D)⁻¹ * B) * Q) := by
  rfl

/-- Specialized gradient factor matrix $\bm{P}(\bm{z}_{\mathrm{IRS}})$ for the IRS-assisted MIMO
channel with parameters
$(\bm{A}, \bm{B}, \bm{C}, \bm{Z}_{\mathrm{S}}, \bm{R}_{\mathrm{T}}, \bm{z}_{\mathrm{IRS}})$. -/
noncomputable def irsMatrixP [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) : Matrix ιS ιS ℂ :=
  matrixP B (matrixD A B C Z_S R_T z_IRS) (matrixE A B C Z_S R_T z_IRS) (matrixQ Z_S z_IRS)

theorem irsMatrixP_def [Fintype ιT] [Fintype ιS] [DecidableEq ιS]
    [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    irsMatrixP A B C Z_S R_T z_IRS =
      matrixP B (matrixD A B C Z_S R_T z_IRS) (matrixE A B C Z_S R_T z_IRS)
        (matrixQ Z_S z_IRS) := by
  rfl

/-- Expressing $\bm{P}(\bm{z}_{\mathrm{IRS}})$ directly in terms of the inverse of the
signal-plus-noise matrix $\mathbf{I} + \bm{H}\bm{R}_{\mathrm{T}}\bm{H}^{\mathsf{H}}$. -/
theorem irsMatrixP_eq_signalPlusNoiseMatrix_inv
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    irsMatrixP A B C Z_S R_T z_IRS =
      (-((Real.logb 2 (Real.exp 1) : ℝ) : ℂ)) •
        ((matrixE A B C Z_S R_T z_IRS *
            (signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T)⁻¹ * B) *
          matrixQ Z_S z_IRS) := by
  rw [irsMatrixP_def, matrixP_def, signalPlusNoiseMatrix_eq_mul_add_matrixD]

/-- Element-wise Wirtinger partial derivative trace identity:
$\mathrm{Tr}(-\log_2(e)(\bm{E}(\bm{B}\bm{Q}\bm{E} + \bm{D})^{-1}\bm{B})
(\bm{Q}\bm{e}_k\bm{e}_k^{\mathsf{T}}\bm{Q})) =
\mathrm{Tr}(\bm{P}\bm{e}_k\bm{e}_k^{\mathsf{T}}\bm{Q})$. -/
theorem wirtingerPartialTrace_eq_trace_matrixP
    [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (B : Matrix ιR ιS ℂ) (D : Matrix ιR ιR ℂ) (E : Matrix ιS ιR ℂ)
    (Q : Matrix ιS ιS ℂ) (k : ιS) :
    Matrix.trace
        (((-((Real.logb 2 (Real.exp 1) : ℝ) : ℂ)) • (E * (B * Q * E + D)⁻¹ * B)) *
          (Q * basisMatrix k * Q)) =
      Matrix.trace (matrixP B D E Q * basisMatrix k * Q) := by
  rw [matrixP_def]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- Evaluating the element-wise trace $\mathrm{Tr}(\bm{P}\bm{e}_k\bm{e}_k^{\mathsf{T}}\bm{Q})$ as
the $k$-th diagonal entry of $\bm{Q}\bm{P}$. -/
theorem trace_matrixP_mul_basisMatrix_mul_eq_diag
    [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (B : Matrix ιR ιS ℂ) (D : Matrix ιR ιR ℂ) (E : Matrix ιS ιR ℂ)
    (Q : Matrix ιS ιS ℂ) (k : ιS) :
    Matrix.trace (matrixP B D E Q * basisMatrix k * Q) =
      Matrix.diag (Q * matrixP B D E Q) k :=
  trace_mul_basisMatrix_mul (matrixP B D E Q) Q k

/-- Stacked Wirtinger partial derivative vector
$\frac{\partial C(\bm{z}_{\mathrm{IRS}})}{\partial \bm{z}_{\mathrm{IRS}}} =
\mathrm{diag}(\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{P}(\bm{z}_{\mathrm{IRS}}))$ from Appendix I. -/
noncomputable def wirtingerDerivativeVec
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) : ιS → ℂ :=
  Matrix.diag (matrixQ Z_S z_IRS * irsMatrixP A B C Z_S R_T z_IRS)

theorem wirtingerDerivativeVec_def
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    wirtingerDerivativeVec A B C Z_S R_T z_IRS =
      Matrix.diag (matrixQ Z_S z_IRS * irsMatrixP A B C Z_S R_T z_IRS) := by
  rfl

/-- Each component $k$ of the stacked Wirtinger derivative vector equals the trace
$\mathrm{Tr}(\bm{P}\bm{e}_k\bm{e}_k^{\mathsf{T}}\bm{Q})$. -/
theorem wirtingerDerivativeVec_apply
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) (k : ιS) :
    wirtingerDerivativeVec A B C Z_S R_T z_IRS k =
      Matrix.trace (irsMatrixP A B C Z_S R_T z_IRS * basisMatrix k * matrixQ Z_S z_IRS) := by
  rw [wirtingerDerivativeVec, trace_mul_basisMatrix_mul, Matrix.diag_apply]

/-- Complex conjugate gradient vector
$\nabla_{\bm{z}_{\mathrm{IRS}}} C(\bm{z}_{\mathrm{IRS}}) =
\mathrm{diag}(\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{P}(\bm{z}_{\mathrm{IRS}}))^*$ from Section IV,
Eq. (14). -/
noncomputable def conjugateGradientVec
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) : ιS → ℂ :=
  star (Matrix.diag (matrixQ Z_S z_IRS * irsMatrixP A B C Z_S R_T z_IRS))

theorem conjugateGradientVec_def
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    conjugateGradientVec A B C Z_S R_T z_IRS =
      star (Matrix.diag (matrixQ Z_S z_IRS * irsMatrixP A B C Z_S R_T z_IRS)) := by
  rfl

@[simp, grind =]
theorem conjugateGradientVec_apply
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) (k : ιS) :
    conjugateGradientVec A B C Z_S R_T z_IRS k =
      star (wirtingerDerivativeVec A B C Z_S R_T z_IRS k) := by
  rfl

theorem conjugateGradientVec_eq_star_wirtingerDerivativeVec
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    conjugateGradientVec A B C Z_S R_T z_IRS =
      star (wirtingerDerivativeVec A B C Z_S R_T z_IRS) := by
  rfl

/-- Diagonal matrix representation
$\mathrm{diag}(\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{P}(\bm{z}_{\mathrm{IRS}}))^*$ of the complex
conjugate gradient using `diagMatrix` and `conjMatrix`. -/
noncomputable def conjugateGradientMatrix
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) : Matrix ιS ιS ℂ :=
  conjMatrix (diagMatrix (matrixQ Z_S z_IRS * irsMatrixP A B C Z_S R_T z_IRS))

theorem conjugateGradientMatrix_def
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    conjugateGradientMatrix A B C Z_S R_T z_IRS =
      conjMatrix (diagMatrix (matrixQ Z_S z_IRS * irsMatrixP A B C Z_S R_T z_IRS)) := by
  rfl

@[simp, grind =]
theorem diag_conjugateGradientMatrix
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (z_IRS : ιS → ℂ) :
    Matrix.diag (conjugateGradientMatrix A B C Z_S R_T z_IRS) =
      conjugateGradientVec A B C Z_S R_T z_IRS := by
  ext k
  simp [conjugateGradientMatrix, conjugateGradientVec]

section HolomorphicDetFactor

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_mul_matrixQ_update
    [Fintype ιS] [DecidableEq ιS]
    (B : Matrix ιT ιS ℂ) {Z_S : Matrix ιS ιS ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det) (k : ιS) (r : ιT) (s : ιS) :
    HasDerivAt
      (fun z_k : ℂ ↦ (B * matrixQ Z_S (Function.update z_IRS k z_k)) r s)
      ((B * (-matrixQ Z_S z_IRS * basisMatrix k * matrixQ Z_S z_IRS)) r s) (z_IRS k) :=
  hasDerivAt_finset_sum Finset.univ fun l _ ↦
    (hasDerivAt_matrixQ_update hQ k l s).const_mul (B r l)

/-- Rigorous holomorphic Wirtinger derivative of the determinant factor
$z_k \mapsto \det(\bm{D}_0 + \bm{B}\bm{Q}(\mathrm{update}(\bm{z}_{\mathrm{IRS}}, k, z_k))\bm{E}_0)$
holding the anti-holomorphic factors $\bm{D}_0 = \bm{D}(\bm{z}_{\mathrm{IRS}})$ and
$\bm{E}_0 = \bm{E}(\bm{z}_{\mathrm{IRS}})$ fixed. -/
theorem hasDerivAt_holomorphic_det_factor
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) (k : ιS) :
    let D₀ := matrixD A B C Z_S R_T z_IRS
    let E₀ := matrixE A B C Z_S R_T z_IRS
    let Q₀ := matrixQ Z_S z_IRS
    HasDerivAt
      (fun z_k : ℂ ↦ (D₀ + B * matrixQ Z_S (Function.update z_IRS k z_k) * E₀).det)
      ((D₀ + B * Q₀ * E₀).det *
        Matrix.trace ((D₀ + B * Q₀ * E₀)⁻¹ * (-B * Q₀ * basisMatrix k * Q₀ * E₀)))
      (z_IRS k) ∧
    ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) *
        Matrix.trace ((D₀ + B * Q₀ * E₀)⁻¹ * (-B * Q₀ * basisMatrix k * Q₀ * E₀)) =
      wirtingerDerivativeVec A B C Z_S R_T z_IRS k := by
  intro D₀ E₀ Q₀
  have hM₀_eq : D₀ + B * Q₀ * E₀ = signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T :=
    (signalPlusNoiseMatrix_eq_matrixD_add_mul A B C Z_S R_T z_IRS).symm
  have hUnit : IsUnit (D₀ + B * Q₀ * E₀).det := by
    rw [hM₀_eq]
    exact (det_signalPlusNoiseMatrix_pos (channelMatrixABC A B C Z_S z_IRS) hR).2.2.2
  have hUnit' :
      IsUnit (D₀ + B * matrixQ Z_S (Function.update z_IRS k (z_IRS k)) * E₀).det := by
    simpa only [Function.update_eq_self] using hUnit
  have hEntry : ∀ i j : ιR,
      HasDerivAt
        (fun z_k : ℂ ↦ (D₀ + B * matrixQ Z_S (Function.update z_IRS k z_k) * E₀) i j)
        ((-B * Q₀ * basisMatrix k * Q₀ * E₀) i j) (z_IRS k) := by
    intro i j
    have hBQE :
        HasDerivAt
          (fun z_k : ℂ ↦ (B * matrixQ Z_S (Function.update z_IRS k z_k) * E₀) i j)
          ((B * (-Q₀ * basisMatrix k * Q₀) * E₀) i j) (z_IRS k) :=
      hasDerivAt_finset_sum Finset.univ fun l _ ↦
        (hasDerivAt_mul_matrixQ_update B hQ k i l).mul_const (E₀ l j)
    have hAdd := hBQE.const_add (D₀ i j)
    have hMatEq :
        B * (-Q₀ * basisMatrix k * Q₀) * E₀ = -B * Q₀ * basisMatrix k * Q₀ * E₀ := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rwa [hMatEq] at hAdd
  have hDet :
      HasDerivAt
        (fun z_k : ℂ ↦ (D₀ + B * matrixQ Z_S (Function.update z_IRS k z_k) * E₀).det)
        ((D₀ + B * Q₀ * E₀).det *
          Matrix.trace ((D₀ + B * Q₀ * E₀)⁻¹ * (-B * Q₀ * basisMatrix k * Q₀ * E₀)))
        (z_IRS k) := by
    have h0 := hasDerivAt_det hEntry hUnit'
    simpa only [Function.update_eq_self] using h0
  refine ⟨hDet, ?_⟩
  rw [wirtingerDerivativeVec_apply, irsMatrixP_def, matrixP_def, add_comm D₀ (B * Q₀ * E₀)]
  have hTrace :
      Matrix.trace
        ((B * Q₀ * E₀ + D₀)⁻¹ * (-B * Q₀ * basisMatrix k * Q₀ * E₀)) =
      -Matrix.trace ((E₀ * (B * Q₀ * E₀ + D₀)⁻¹ * B * Q₀) * basisMatrix k * Q₀) := by
    have h1 :
        (B * Q₀ * E₀ + D₀)⁻¹ * (-B * Q₀ * basisMatrix k * Q₀ * E₀) =
          -(((B * Q₀ * E₀ + D₀)⁻¹ * B * Q₀ * basisMatrix k * Q₀) * E₀) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [h1, Matrix.trace_neg, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hTrace, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, neg_mul, mul_neg]

end HolomorphicDetFactor

/-! ### Multivariable Real Fréchet Derivative and Wirtinger Gradients via `PaperLib` -/

/-- The $\mathbb{R}$-linear functional $v \mapsto 2 \Re\{v \cdot w\}$ on $\mathbb{C}$ representing
the real differential of a real-valued function with holomorphic Wirtinger derivative $w$. -/
noncomputable def realLinearMulReCLM (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 : ℝ) • (Complex.reCLM.comp
    { toLinearMap := (LinearMap.mul ℝ ℂ).flip w
      cont := continuous_id.mul continuous_const })

theorem realLinearMulReCLM_def (w : ℂ) :
    realLinearMulReCLM w =
      (2 : ℝ) • (Complex.reCLM.comp
        { toLinearMap := (LinearMap.mul ℝ ℂ).flip w
          cont := continuous_id.mul continuous_const }) := by
  rfl

@[simp]
theorem realLinearMulReCLM_apply (w v : ℂ) :
    realLinearMulReCLM w v = 2 * (v * w).re := by
  change (2 : ℝ) * (v * w).re = 2 * (v * w).re
  rfl

/-- The $\mathbb{R}$-linear functional $\bm{h} \mapsto 2 \Re\big\{\sum_k h_k w_k\big\}$ on
$\mathbb{C}^{\iota_S}$ representing the full real Fréchet differential of a real-valued map
with holomorphic Wirtinger gradient $\bm{w}$. -/
noncomputable def realLinearSumReCLM [Fintype ιS] (w : ιS → ℂ) : (ιS → ℂ) →L[ℝ] ℝ :=
  ({ toFun := fun h ↦ 2 * (∑ k : ιS, h k * w k).re
     map_add' := fun u v ↦ by
       simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re, mul_add]
     map_smul' := fun (r : ℝ) u ↦ by
       simp only [RingHom.id_apply, Pi.smul_apply, Complex.real_smul, mul_assoc,
         ← Finset.mul_sum, Complex.re_ofReal_mul, smul_eq_mul]
       ring } : (ιS → ℂ) →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem realLinearSumReCLM_def [Fintype ιS] (w : ιS → ℂ) :
    realLinearSumReCLM w =
      ({ toFun := fun h ↦ 2 * (∑ k : ιS, h k * w k).re
         map_add' := fun u v ↦ by
           simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re, mul_add]
         map_smul' := fun (r : ℝ) u ↦ by
           simp only [RingHom.id_apply, Pi.smul_apply, Complex.real_smul, mul_assoc,
             ← Finset.mul_sum, Complex.re_ofReal_mul, smul_eq_mul]
           ring } : (ιS → ℂ) →ₗ[ℝ] ℝ).toContinuousLinearMap := by
  rfl

@[simp]
theorem realLinearSumReCLM_apply [Fintype ιS] (w h : ιS → ℂ) :
    realLinearSumReCLM w h = 2 * (∑ k : ιS, h k * w k).re := by
  rfl

section WirtingerCalculus

open scoped Matrix.Norms.L2Operator

/-- Local real normed algebra structure on square complex matrices induced by the
$\ell^2$ operator norm. -/
noncomputable local instance instMatrixL2OpNormedAlgebraReal (n : Type*)
    [Fintype n] [DecidableEq n] : NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private noncomputable def matrixToRowsCLM (n : Type*) [Fintype n] :
    Matrix n n ℂ →L[ℝ] (n → n → ℂ) :=
  ({ toFun := fun A i j ↦ A i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Matrix n n ℂ →ₗ[ℝ] (n → n → ℂ)).toContinuousLinearMap

private lemma trace_diagonal_mul_left {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (K : Matrix n n ℂ) :
    Matrix.trace (Matrix.diagonal d * K) = ∑ k : n, d k * K k k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk.symm]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Full multivariable real Fréchet derivative of the achievable rate map
$C : \mathbb{C}^{\iota_S} \to \mathbb{R}$ at any invertible resolvent point $\bm{z}_{\mathrm{IRS}}$:
$\mathrm{D}C(\bm{z}_{\mathrm{IRS}})(\bm{h}) =
2\Re\big\{\sum_k h_k\,\mathrm{diag}(\bm{Q}\bm{P})_k\big\}$. -/
theorem hasFDerivAt_achievableRate
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) :
    HasFDerivAt (fun z : ιS → ℂ ↦ achievableRate A B C Z_S R_T z)
      (realLinearSumReCLM (wirtingerDerivativeVec A B C Z_S R_T z_IRS)) z_IRS := by
  classical
  let Q₀ : Matrix ιS ιS ℂ := matrixQ Z_S z_IRS
  let H₀ : Matrix ιR ιT ℂ := channelMatrixABC A B C Z_S z_IRS
  let M₀ : Matrix ιR ιR ℂ := signalPlusNoiseMatrix H₀ R_T
  let E₀ : Matrix ιS ιR ℂ := matrixE A B C Z_S R_T z_IRS
  let Q' : (ιS → ℂ) →L[ℝ] Matrix ιS ιS ℂ :=
    (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ιS ιS ℂ) Q₀ Q₀).comp
      (Matrix.diagonalCLM ιS)
  let H' : (ιS → ℂ) →L[ℝ] Matrix ιR ιT ℂ :=
    -((Matrix.mulRightCLM C).comp ((Matrix.mulLeftCLM B).comp Q'))
  let M' : (ιS → ℂ) →L[ℝ] Matrix ιR ιR ℂ :=
    (Matrix.mulLeftCLM (H₀ * R_T)).comp ((Matrix.conjTransposeCLM ιR ιT).comp H') +
      (Matrix.mulRightCLM H₀ᴴ).comp ((Matrix.mulRightCLM R_T).comp H')
  have hQ_unit : IsUnit (Matrix.diagonal z_IRS + Z_S) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hQ
  have hDiagAdd :
      HasFDerivAt (fun z : ιS → ℂ ↦ Matrix.diagonal z + Z_S) (Matrix.diagonalCLM ιS) z_IRS :=
    (Matrix.hasFDerivAt_diagonal z_IRS).add_const Z_S
  have hQ_fd : HasFDerivAt (matrixQ Z_S) Q' z_IRS := by
    have hEq : (matrixQ Z_S) = fun z ↦ (Matrix.diagonal z + Z_S)⁻¹ :=
      funext fun z ↦ matrixQ_def Z_S z
    rw [hEq]
    simpa only [Q', Q₀, matrixQ_def] using hDiagAdd.matrix_inv hQ_unit
  have hH_fd : HasFDerivAt (channelMatrixABC A B C Z_S) H' z_IRS := by
    have hEq : (channelMatrixABC A B C Z_S) = fun z ↦ A - B * matrixQ Z_S z * C :=
      funext fun z ↦ channelMatrixABC_eq_sub_mul_matrixQ A B C Z_S z
    rw [hEq]
    have hBQC := (Matrix.mulRightCLM C).hasFDerivAt.comp z_IRS
      ((Matrix.mulLeftCLM B).hasFDerivAt.comp z_IRS hQ_fd)
    exact hBQC.const_sub A
  have hHR_fd : HasFDerivAt (fun z : ιS → ℂ ↦ channelMatrixABC A B C Z_S z * R_T)
      ((Matrix.mulRightCLM R_T).comp H') z_IRS :=
    (Matrix.mulRightCLM R_T).hasFDerivAt.comp z_IRS hH_fd
  have hM_fd :
      HasFDerivAt (fun z : ιS → ℂ ↦ signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z) R_T)
        M' z_IRS := by
    have hEq :
        (fun z : ιS → ℂ ↦ signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z) R_T) =
          fun z ↦ 1 + (channelMatrixABC A B C Z_S z * R_T) * (channelMatrixABC A B C Z_S z)ᴴ :=
      funext fun z ↦ signalPlusNoiseMatrix_def _ R_T
    rw [hEq]
    exact (hHR_fd.matrix_mul hH_fd.conjTranspose).const_add 1
  obtain ⟨hDetRePos, hDetImZero, _, hDetUnit⟩ := det_signalPlusNoiseMatrix_pos H₀ hR
  have hDetRows :
      HasFDerivAt (fun M : ιR → ιR → ℂ ↦ (Matrix.of M).det) _ (fun i j ↦ M₀ i j) :=
    (hasFDerivAt_det_ofRows (A := M₀) hDetUnit).restrictScalars ℝ
  have hDet_fd := hDetRows.comp z_IRS ((matrixToRowsCLM ιR).hasFDerivAt.comp z_IRS hM_fd)
  have hDetRe_fd := Complex.reCLM.hasFDerivAt.comp z_IRS hDet_fd
  have hDetRe_ne : ((Matrix.of (matrixToRowsCLM ιR M₀)).det).re ≠ 0 := hDetRePos.ne'
  have hLog_fd := (hDetRe_fd.log hDetRe_ne).mul_const (Real.log 2)⁻¹
  have hLog_fd' :
      HasFDerivAt (fun z : ιS → ℂ ↦ achievableRate A B C Z_S R_T z)
        ((Real.log 2)⁻¹ •
          ((Complex.reCLM ∘ (fun M : ιR → ιR → ℂ ↦ (Matrix.of M).det) ∘
              (matrixToRowsCLM ιR) ∘
              fun z ↦ signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z) R_T) z_IRS)⁻¹ •
            Complex.reCLM.comp
              ((ContinuousLinearMap.restrictScalars ℝ
                (M₀.det •
                  ({ toFun := fun H : ιR → ιR → ℂ ↦ Matrix.trace (M₀⁻¹ * Matrix.of H)
                     map_add' := fun H₁ H₂ ↦ by
                       change Matrix.trace (M₀⁻¹ * (Matrix.of H₁ + Matrix.of H₂)) = _
                       rw [Matrix.mul_add, Matrix.trace_add]
                     map_smul' := fun c H ↦ by
                       change Matrix.trace (M₀⁻¹ * (c • Matrix.of H)) = _
                       rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] } :
                    (ιR → ιR → ℂ) →ₗ[ℂ] ℂ).toContinuousLinearMap)).comp
                ((matrixToRowsCLM ιR).comp M')))
        z_IRS := by
    refine hLog_fd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    change achievableRate A B C Z_S R_T z =
      Real.log (signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z) R_T).det.re * (Real.log 2)⁻¹
    rw [achievableRate_def, Real.logb, div_eq_mul_inv]
  refine hLog_fd'.congr_fderiv ?_
  have hM₀_herm : M₀.IsHermitian := isHermitian_signalPlusNoiseMatrix H₀ hR.isHermitian
  have hM₀_inv_herm : (M₀⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hM₀_herm.eq]
  have hLog2e : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  ext h
  let dH : Matrix ιR ιT ℂ := H' h
  have hdH_eq : dH = B * Q₀ * Matrix.diagonal h * Q₀ * C := by
    dsimp [dH, H', Q']
    simp [Matrix.mul_assoc]
  have hTraceSym :
      Matrix.trace (M₀⁻¹ * ((H₀ * R_T) * dHᴴ)) =
        star (Matrix.trace (M₀⁻¹ * ((dH * R_T) * H₀ᴴ))) := by
    have hadj : ((dH * R_T * H₀ᴴ) * M₀⁻¹)ᴴ = M₀⁻¹ * ((H₀ * R_T) * dHᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM₀_inv_herm.eq,
        hR.isHermitian.eq, Matrix.mul_assoc]
    calc Matrix.trace (M₀⁻¹ * ((H₀ * R_T) * dHᴴ))
        = Matrix.trace ((dH * R_T * H₀ᴴ) * M₀⁻¹)ᴴ := by rw [hadj]
      _ = star (Matrix.trace ((dH * R_T * H₀ᴴ) * M₀⁻¹)) := Matrix.trace_conjTranspose _
      _ = star (Matrix.trace (M₀⁻¹ * ((dH * R_T) * H₀ᴴ))) := by rw [Matrix.trace_mul_comm]
  have hTraceTerm :
      Matrix.trace (M₀⁻¹ * ((dH * R_T) * H₀ᴴ)) =
        -Matrix.trace (Matrix.diagonal h * (Q₀ * E₀ * M₀⁻¹ * B * Q₀)) := by
    have hNegE : C * R_T * H₀ᴴ = -E₀ := by
      dsimp [E₀, H₀]
      rw [matrixE_eq_neg_mul_channelMatrixABC_conjTranspose]
      simp
    have hMat :
        M₀⁻¹ * ((dH * R_T) * H₀ᴴ) =
          -((M₀⁻¹ * B * Q₀) * (Matrix.diagonal h * (Q₀ * E₀))) := by
      rw [hdH_eq]
      calc M₀⁻¹ * ((B * Q₀ * Matrix.diagonal h * Q₀ * C * R_T) * H₀ᴴ)
          = (M₀⁻¹ * B * Q₀) * (Matrix.diagonal h * (Q₀ * (C * R_T * H₀ᴴ))) := by
              simp only [Matrix.mul_assoc]
        _ = (M₀⁻¹ * B * Q₀) * (Matrix.diagonal h * (Q₀ * (-E₀))) := by rw [hNegE]
        _ = -((M₀⁻¹ * B * Q₀) * (Matrix.diagonal h * (Q₀ * E₀))) := by
              simp only [Matrix.mul_neg]
    rw [hMat, Matrix.trace_neg, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hM'h :
      M' h = (H₀ * R_T) * dHᴴ + (dH * R_T) * H₀ᴴ := by
    rfl
  have hTraceAll :
      (Matrix.trace (M₀⁻¹ * M' h)).re =
        2 * (Matrix.trace (M₀⁻¹ * ((dH * R_T) * H₀ᴴ))).re := by
    rw [hM'h, Matrix.mul_add, Matrix.trace_add, hTraceSym, Complex.add_re, Complex.star_def,
      Complex.conj_re]
    ring
  have hLHS :
      (Real.log 2)⁻¹ *
          ((M₀.det.re)⁻¹ *
            (Complex.reCLM ((Matrix.of (matrixToRowsCLM ιR M₀)).det •
              Matrix.trace (M₀⁻¹ * Matrix.of (matrixToRowsCLM ιR (M' h)))))) =
        Real.logb 2 (Real.exp 1) * (2 * (Matrix.trace (M₀⁻¹ * ((dH * R_T) * H₀ᴴ))).re) := by
    have hDetReMul :
        (Complex.reCLM ((Matrix.of (matrixToRowsCLM ιR M₀)).det •
          Matrix.trace (M₀⁻¹ * Matrix.of (matrixToRowsCLM ιR (M' h))))) =
          M₀.det.re * (Matrix.trace (M₀⁻¹ * M' h)).re := by
      change (M₀.det * Matrix.trace (M₀⁻¹ * M' h)).re = _
      rw [Complex.mul_re, hDetImZero, zero_mul, sub_zero]
    rw [hDetReMul, inv_mul_cancel_left₀ hDetRePos.ne', hTraceAll, hLog2e]
  have hRHS :
      realLinearSumReCLM (wirtingerDerivativeVec A B C Z_S R_T z_IRS) h =
        Real.logb 2 (Real.exp 1) * (2 * (Matrix.trace (M₀⁻¹ * ((dH * R_T) * H₀ᴴ))).re) := by
    rw [realLinearSumReCLM_apply]
    have hSum :
        ∑ k : ιS, h k * wirtingerDerivativeVec A B C Z_S R_T z_IRS k =
          Matrix.trace (Matrix.diagonal h * (Q₀ * irsMatrixP A B C Z_S R_T z_IRS)) := by
      rw [trace_diagonal_mul_left]
      refine Finset.sum_congr rfl fun k _ ↦ rfl
    have hQP :
        Q₀ * irsMatrixP A B C Z_S R_T z_IRS =
          (-((Real.logb 2 (Real.exp 1) : ℝ) : ℂ)) • (Q₀ * E₀ * M₀⁻¹ * B * Q₀) := by
      rw [irsMatrixP_eq_signalPlusNoiseMatrix_inv]
      simp only [Matrix.mul_smul, Matrix.mul_assoc, Q₀, H₀, M₀, E₀]
    have hNegTrace :
        -Matrix.trace (Matrix.diagonal h * (Q₀ * E₀ * M₀⁻¹ * B * Q₀)) =
          Matrix.trace (M₀⁻¹ * ((dH * R_T) * H₀ᴴ)) :=
      hTraceTerm.symm
    rw [hSum, hQP, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, neg_mul, ← mul_neg,
      hNegTrace]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  change (Real.log 2)⁻¹ *
      ((M₀.det.re)⁻¹ *
        (Complex.reCLM ((Matrix.of (matrixToRowsCLM ιR M₀)).det •
          Matrix.trace (M₀⁻¹ * Matrix.of (matrixToRowsCLM ιR (M' h)))))) =
    realLinearSumReCLM (wirtingerDerivativeVec A B C Z_S R_T z_IRS) h
  exact hLHS.trans hRHS.symm

/-- Real differentiability of the full multivariable achievable rate map
$\bm{z}_{\mathrm{IRS}} \mapsto C(\bm{z}_{\mathrm{IRS}})$ on $\mathbb{C}^{\iota_S}$ wherever
$\mathrm{diag}(\bm{z}_{\mathrm{IRS}}) + \bm{Z}_{\mathrm{S}}$ is invertible. -/
theorem differentiableAt_achievableRate
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) :
    DifferentiableAt ℝ (fun z : ιS → ℂ ↦ achievableRate A B C Z_S R_T z) z_IRS :=
  (hasFDerivAt_achievableRate A B C hQ hR).differentiableAt

/-- Value of the multivariable real Fréchet derivative of $C$ in direction $\bm{h}$. -/
theorem fderiv_achievableRate_apply
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) (h : ιS → ℂ) :
    fderiv ℝ (fun z : ιS → ℂ ↦ achievableRate A B C Z_S R_T z) z_IRS h =
      2 * (∑ k : ιS, h k * wirtingerDerivativeVec A B C Z_S R_T z_IRS k).re := by
  rw [(hasFDerivAt_achievableRate A B C hQ hR).fderiv, realLinearSumReCLM_apply]

/-- Closed-form conjugate Wirtinger gradient via `PaperLib`'s `Matrix.conjWirtingerGrad`
(Section IV, Eq. (14)):
$\nabla_{\bm{z}_{\mathrm{IRS}}^*} C(\bm{z}_{\mathrm{IRS}}) =
\mathrm{diag}(\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{P}(\bm{z}_{\mathrm{IRS}}))^*$. -/
theorem conjWirtingerGrad_achievableRate
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) :
    Matrix.conjWirtingerGrad (achievableRate A B C Z_S R_T) z_IRS =
      conjugateGradientVec A B C Z_S R_T z_IRS := by
  ext i
  rw [Matrix.conjWirtingerGrad_of_hasFDerivAt_real (hasFDerivAt_achievableRate A B C hQ hR) i,
    conjugateGradientVec_apply]
  simp only [realLinearSumReCLM_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_ite,
    mul_zero, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- Closed-form Wirtinger gradient via `PaperLib`'s canonical `Matrix.wirtingerGrad`
(Appendix I, Eq. (20) & Eq. (21)):
$\nabla_{\bm{z}_{\mathrm{IRS}}} C(\bm{z}_{\mathrm{IRS}}) =
\mathrm{diag}(\bm{Q}(\bm{z}_{\mathrm{IRS}})\bm{P}(\bm{z}_{\mathrm{IRS}}))$. -/
theorem wirtingerGrad_achievableRate
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) :
    Matrix.wirtingerGrad (achievableRate A B C Z_S R_T) z_IRS =
      wirtingerDerivativeVec A B C Z_S R_T z_IRS := by
  ext i
  rw [Matrix.wirtingerGrad_eq_star_conjWirtingerGrad,
    conjWirtingerGrad_achievableRate A B C hQ hR, conjugateGradientVec_apply, star_star]

/-- Real Fréchet derivative of the coordinate slice $z_k \mapsto
C(\mathrm{update}(\bm{z}_{\mathrm{IRS}}, k, z_k))$ at $z_{\mathrm{IRS}, k}$:
$\mathrm{D}_k C(z_{\mathrm{IRS},k})(v) = 2 \Re\{v \cdot \mathrm{diag}(\bm{Q}\bm{P})_k\}$. -/
theorem hasFDerivAt_achievableRate_update
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) (k : ιS) :
    HasFDerivAt
      (fun z_k : ℂ ↦ achievableRate A B C Z_S R_T (Function.update z_IRS k z_k))
      (realLinearMulReCLM (wirtingerDerivativeVec A B C Z_S R_T z_IRS k)) (z_IRS k) := by
  let L : ℂ →L[ℝ] (ιS → ℂ) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (Pi.single k (1 : ℂ))).restrictScalars ℝ
  have hUpd : HasFDerivAt (fun z_k : ℂ ↦ Function.update z_IRS k z_k) L (z_IRS k) := by
    have hFun :
        (fun z_k : ℂ ↦ Function.update z_IRS k z_k) =
          fun z_k : ℂ ↦ Function.update z_IRS k 0 + L z_k := by
      ext z_k i
      by_cases hi : i = k
      · subst hi
        simp [L]
      · simp [L, hi]
    rw [hFun]
    exact L.hasFDerivAt.const_add (Function.update z_IRS k 0)
  have hF :
      HasFDerivAt (fun z : ιS → ℂ ↦ achievableRate A B C Z_S R_T z)
        (realLinearSumReCLM (wirtingerDerivativeVec A B C Z_S R_T z_IRS))
        (Function.update z_IRS k (z_IRS k)) := by
    simpa only [Function.update_eq_self] using hasFDerivAt_achievableRate A B C hQ hR
  refine (hF.comp (z_IRS k) hUpd).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, realLinearSumReCLM_apply, realLinearMulReCLM_apply,
    L, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Rigorous coordinate Wirtinger derivative of the achievable rate
(Appendix I, Eq. (20) and Eq. (21)):
$\frac{\partial C(\bm{z}_{\mathrm{IRS}})}{\partial z_{\mathrm{IRS},k}} =
\mathrm{diag}(\bm{Q}\bm{P})_k$. -/
theorem wirtingerDeriv_achievableRate_update
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) (k : ιS) :
    TauCeti.wirtingerDeriv
        (fun z_k : ℂ ↦ (achievableRate A B C Z_S R_T (Function.update z_IRS k z_k) : ℂ))
        (z_IRS k) 1 =
      wirtingerDerivativeVec A B C Z_S R_T z_IRS k := by
  have hf := hasFDerivAt_achievableRate_update A B C hQ hR k
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.fderiv_ofReal_comp_apply _ _ 1,
    TauCeti.fderiv_ofReal_comp_apply _ _ (Complex.I • 1), hf.fderiv]
  simp only [realLinearMulReCLM_apply, one_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, zero_sub, smul_eq_mul]
  apply Complex.ext <;> simp

/-- Rigorous coordinate conjugate Wirtinger gradient of the achievable rate
(Section IV, Eq. (14)):
$\left(\frac{\partial C(\bm{z}_{\mathrm{IRS}})}{\partial z_{\mathrm{IRS},k}}\right)^* =
(\mathrm{diag}(\bm{Q}\bm{P})^*)_k$. -/
theorem conjWirtingerDeriv_achievableRate_update
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) (k : ιS) :
    TauCeti.conjWirtingerDeriv
        (fun z_k : ℂ ↦ (achievableRate A B C Z_S R_T (Function.update z_IRS k z_k) : ℂ))
        (z_IRS k) 1 =
      conjugateGradientVec A B C Z_S R_T z_IRS k := by
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply,
    wirtingerDeriv_achievableRate_update A B C hQ hR k, conjugateGradientVec_apply,
    Complex.star_def]

/-- Multivariable coordinate Wirtinger derivative of the full achievable rate map
$C : \mathbb{C}^{\iota_S} \to \mathbb{R}$ in direction $\bm{e}_k$
(Appendix I, Eq. (20)):
$\partial C(\bm{z}_{\mathrm{IRS}})(\bm{e}_k) = \mathrm{diag}(\bm{Q}\bm{P})_k$. -/
theorem wirtingerDeriv_achievableRate_basisVec
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) (k : ιS) :
    TauCeti.wirtingerDeriv (fun z : ιS → ℂ ↦ (achievableRate A B C Z_S R_T z : ℂ)) z_IRS
        (basisVec k) =
      wirtingerDerivativeVec A B C Z_S R_T z_IRS k := by
  rw [basisVec_def, ← Matrix.wirtingerGrad_apply, wirtingerGrad_achievableRate A B C hQ hR]

/-- Multivariable coordinate conjugate Wirtinger gradient of the full achievable rate map
$C : \mathbb{C}^{\iota_S} \to \mathbb{R}$ in direction $\bm{e}_k$
(Section IV, Eq. (14)):
$\bar\partial C(\bm{z}_{\mathrm{IRS}})(\bm{e}_k) = (\mathrm{diag}(\bm{Q}\bm{P})^*)_k$. -/
theorem conjWirtingerDeriv_achievableRate_basisVec
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {z_IRS : ιS → ℂ}
    (hQ : IsUnit (Matrix.diagonal z_IRS + Z_S).det)
    (hR : R_T.PosSemidef) (k : ιS) :
    TauCeti.conjWirtingerDeriv (fun z : ιS → ℂ ↦ (achievableRate A B C Z_S R_T z : ℂ)) z_IRS
        (basisVec k) =
      conjugateGradientVec A B C Z_S R_T z_IRS k := by
  rw [basisVec_def, ← Matrix.conjWirtingerGrad_apply, conjWirtingerGrad_achievableRate A B C hQ hR]

end WirtingerCalculus

end Papers.arxiv_2302_11130
