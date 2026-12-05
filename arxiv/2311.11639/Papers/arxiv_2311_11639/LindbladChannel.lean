module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Este Jaloveckas, Minh Tham Pham
   Nguyen, Lilly Palackal, Jeanette Miriam Lorenz, Hans Ehm, "Efficient learning of Sparse Pauli
   Lindblad models for fully connected qubit topology", arXiv:2311.11639 (v1),
   https://arxiv.org/abs/2311.11639v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2311_11639.Defs
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Sparse Pauli-Lindblad Noise Generators, Commuting Pauli Channels, and Channel Exponential

This module formalizes the Sparse Pauli-Lindblad (SPL) quantum noise model on `N`-qubit operator
spaces `Matrix (Fin N → Bool) (Fin N → Bool) ℂ` and proves Equation (1) of Jaloveckas, Pham
Nguyen, Palackal, Lorenz, and Ehm, `arXiv:2311.11639v1`, under standard Lean axioms:

1. **Pauli conjugation superoperator**: `pauliConjugationLin` and its continuous linear lift
   `pauliConjugationCLM` (`ρ ↦ P_k ρ P_k†`), with involutivity, trace and Hermiticity
   preservation, and pairwise commutativity `commute_pauliConjugationCLM` for all Pauli strings.
2. **SPL Lindblad generators and Pauli channels**: `splTermGeneratorCLM`, `splGeneratorCLM`
   (`ℒ(ρ) = ∑_{k ∈ K} λ_k (P_k ρ P_k† - ρ)`), mixing weights `splWeight`
   (`w_k = (1 + e^{-2 λ_k}) / 2`), and single-factor channels `splFactorChannelCLM`.
3. **Factorized SPL channel**: single-term exponential `exp_splTermGeneratorCLM`, Equation (1)
   factorization `exp_splGeneratorCLM_eq_noncommProd`, operator-level evaluation and recursion
   corollaries, trace and Hermiticity preservation, depth-`d` power scaling, and a two-qubit
   two-local non-vacuity check.

## Main declarations

* `pauliConjugationLin`, `pauliConjugationCLM`, `commute_pauliConjugationCLM`.
* `splTermGeneratorCLM`, `splGeneratorCLM`, `splWeight`, `splFactorChannelCLM`.
* `exp_splTermGeneratorCLM`, `exp_splGeneratorCLM_eq_noncommProd`, `exp_splGeneratorCLM_apply`,
  `trace_exp_splGeneratorCLM`, `isHermitian_exp_splGeneratorCLM`.

## Source correspondence

* `main.tex`, lines 78–86 (`sec:preliminaries`, Equation (1)):
  SPL Lindblad generator `ℒ`, factorized channel `Λ = exp[ℒ]`, and weights `w_k`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_11639

open Matrix QuantumInformation
open scoped Matrix.Norms.L2Operator

/-! ### Pauli conjugation superoperator and pairwise commutativity -/

private lemma pauliNMat_eq_pauliPhase_smul {N : ℕ} (k : ZMod 4) (x z : Fin N → Bool) :
    pauliNMat k x z = pauliPhase k • pauliNMat 0 x z := by
  ext a b; rw [Matrix.smul_apply, smul_eq_mul, pauliNMat_def, pauliNMat_def, pauliPhase_zero,
    one_mul]

/-- Linear `N`-qubit Pauli conjugation superoperator sending an operator `ρ` to `P ρ P†`. -/
noncomputable def pauliConjugationLin {N : ℕ} (P : Fin N → SinglePauli) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ →ₗ[ℂ] Matrix (Fin N → Bool) (Fin N → Bool) ℂ where
  toFun ρ := pauliStringMatrix P * ρ * (pauliStringMatrix P)ᴴ
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Evaluation of `pauliConjugationLin` in `P ρ P†` form. -/
lemma pauliConjugationLin_def {N : ℕ} (P : Fin N → SinglePauli)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    pauliConjugationLin P ρ = pauliStringMatrix P * ρ * (pauliStringMatrix P)ᴴ := by rfl

@[simp]
lemma pauliConjugationLin_apply {N : ℕ} (P : Fin N → SinglePauli)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    pauliConjugationLin P ρ = pauliStringMatrix P * ρ * pauliStringMatrix P := by
  rw [pauliConjugationLin_def, conjTranspose_pauliStringMatrix]

/-- Continuous `ℂ`-linear `N`-qubit Pauli conjugation superoperator `ρ ↦ P ρ P†`, obtained from
`pauliConjugationLin` via finite-dimensional automatic continuity. -/
noncomputable def pauliConjugationCLM {N : ℕ} (P : Fin N → SinglePauli) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ →L[ℂ] Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  LinearMap.toContinuousLinearMap (pauliConjugationLin P)

/-- Definitional equation for `pauliConjugationCLM`. -/
lemma pauliConjugationCLM_def {N : ℕ} (P : Fin N → SinglePauli) :
    pauliConjugationCLM P = LinearMap.toContinuousLinearMap (pauliConjugationLin P) := by rfl

@[simp]
theorem pauliConjugationCLM_apply {N : ℕ} (P : Fin N → SinglePauli)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    pauliConjugationCLM P ρ = pauliStringMatrix P * ρ * pauliStringMatrix P := by
  have h : pauliConjugationCLM P ρ = pauliStringMatrix P * ρ * (pauliStringMatrix P)ᴴ := by rfl
  rw [h, conjTranspose_pauliStringMatrix]

/-- Conjugation by the all-identity Pauli string is the identity superoperator. -/
@[simp]
theorem pauliConjugationCLM_const_I {N : ℕ} :
    pauliConjugationCLM (fun _ : Fin N ↦ SinglePauli.I) = 1 := by ext ρ a b; simp

/-- Every Pauli conjugation superoperator is an involution (`Ad_P * Ad_P = 1`). -/
@[simp]
theorem pauliConjugationCLM_mul_self {N : ℕ} (P : Fin N → SinglePauli) :
    pauliConjugationCLM P * pauliConjugationCLM P = 1 := by
  refine ContinuousLinearMap.ext fun ρ ↦ ?_
  change pauliConjugationCLM P (pauliConjugationCLM P ρ) = ρ
  rw [pauliConjugationCLM_apply, pauliConjugationCLM_apply]
  calc
    pauliStringMatrix P * (pauliStringMatrix P * ρ * pauliStringMatrix P) *
        pauliStringMatrix P =
      (pauliStringMatrix P * pauliStringMatrix P) * ρ *
        (pauliStringMatrix P * pauliStringMatrix P) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [pauliStringMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Pauli conjugation preserves the matrix trace (`Tr(P ρ P†) = Tr(ρ)`). -/
theorem trace_pauliConjugationCLM {N : ℕ} (P : Fin N → SinglePauli)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (pauliConjugationCLM P ρ).trace = ρ.trace := by
  rw [pauliConjugationCLM_apply, Matrix.trace_mul_comm (pauliStringMatrix P * ρ),
    ← Matrix.mul_assoc, pauliStringMatrix_mul_self, Matrix.one_mul]

/-- Pauli conjugation preserves Hermiticity of operators. -/
theorem isHermitian_pauliConjugationCLM {N : ℕ} (P : Fin N → SinglePauli)
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsHermitian) :
    (pauliConjugationCLM P ρ).IsHermitian := by
  rw [Matrix.IsHermitian, pauliConjugationCLM_apply, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, conjTranspose_pauliStringMatrix, hρ.eq, Matrix.mul_assoc]

private theorem pauliConjugationCLM_mul_apply_eq_xor {N : ℕ} (P Q : Fin N → SinglePauli)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (pauliConjugationCLM P * pauliConjugationCLM Q) ρ =
      pauliNMat 0 (fun i ↦ xor (P i).toBitPair.1 (Q i).toBitPair.1)
          (fun i ↦ xor (P i).toBitPair.2 (Q i).toBitPair.2) * ρ *
        pauliNMat 0 (fun i ↦ xor (P i).toBitPair.1 (Q i).toBitPair.1)
          (fun i ↦ xor (P i).toBitPair.2 (Q i).toBitPair.2) := by
  change pauliConjugationCLM P (pauliConjugationCLM Q ρ) = _
  rw [pauliConjugationCLM_apply, pauliConjugationCLM_apply]
  let c : ZMod 4 := 0 + 0 + ∑ i : Fin N,
    pauliMulPhase (P i).toBitPair.1 (P i).toBitPair.2 (Q i).toBitPair.1 (Q i).toBitPair.2
  let xPQ : Fin N → Bool := fun i ↦ xor (P i).toBitPair.1 (Q i).toBitPair.1
  let zPQ : Fin N → Bool := fun i ↦ xor (P i).toBitPair.2 (Q i).toBitPair.2
  have hPQ : pauliStringMatrix P * pauliStringMatrix Q = pauliNMat c xPQ zPQ := by
    rw [pauliStringMatrix_def, pauliStringMatrix_def]; exact pauliNMat_mul 0 0 _ _ _ _
  have hQP : pauliStringMatrix Q * pauliStringMatrix P = pauliNMat (-c) xPQ zPQ := by
    rw [← conjTranspose_pauliStringMatrix Q, ← conjTranspose_pauliStringMatrix P,
      ← Matrix.conjTranspose_mul, hPQ, pauliNMat_conjTranspose]
  calc
    pauliStringMatrix P * (pauliStringMatrix Q * ρ * pauliStringMatrix Q) *
        pauliStringMatrix P =
      (pauliStringMatrix P * pauliStringMatrix Q) * ρ *
        (pauliStringMatrix Q * pauliStringMatrix P) := by simp only [Matrix.mul_assoc]
    _ = (pauliPhase (-c) * pauliPhase c) • (pauliNMat 0 xPQ zPQ * ρ * pauliNMat 0 xPQ zPQ) := by
      rw [hPQ, hQP, pauliNMat_eq_pauliPhase_smul c, pauliNMat_eq_pauliPhase_smul (-c),
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = pauliNMat 0 xPQ zPQ * ρ * pauliNMat 0 xPQ zPQ := by
      rw [← pauliPhase_add, neg_add_cancel, pauliPhase_zero, one_smul]

/-- All `N`-qubit Pauli conjugation superoperators pairwise commute, even when the underlying
Pauli matrices anticommute: global `{±1, ±i}` phases cancel against their conjugates. -/
theorem commute_pauliConjugationCLM {N : ℕ} (P Q : Fin N → SinglePauli) :
    Commute (pauliConjugationCLM P) (pauliConjugationCLM Q) := by
  refine ContinuousLinearMap.ext fun ρ ↦ ?_
  rw [pauliConjugationCLM_mul_apply_eq_xor, pauliConjugationCLM_mul_apply_eq_xor]
  simp only [Bool.xor_comm]

/-! ### SPL Lindblad generators, mixing weights, and single-factor Pauli channels -/

/-- Single-term Pauli-Lindblad superoperator generator `ρ ↦ rate • (P ρ P† - ρ)`. -/
noncomputable def splTermGeneratorCLM {N : ℕ} (P : Fin N → SinglePauli) (rate : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ →L[ℂ] Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (rate : ℂ) • (pauliConjugationCLM P - 1)

/-- Definitional equation for `splTermGeneratorCLM`. -/
lemma splTermGeneratorCLM_def {N : ℕ} (P : Fin N → SinglePauli) (rate : ℝ) :
    splTermGeneratorCLM P rate = (rate : ℂ) • (pauliConjugationCLM P - 1) := by rfl

@[simp]
theorem splTermGeneratorCLM_apply {N : ℕ} (P : Fin N → SinglePauli) (rate : ℝ)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    splTermGeneratorCLM P rate ρ =
      (rate : ℂ) • (pauliStringMatrix P * ρ * pauliStringMatrix P - ρ) := by
  have h : splTermGeneratorCLM P rate ρ = (rate : ℂ) • (pauliConjugationCLM P ρ - ρ) := by rfl
  rw [h, pauliConjugationCLM_apply]

/-- Every single-term Pauli-Lindblad generator is trace-annihilating. -/
theorem trace_splTermGeneratorCLM {N : ℕ} (P : Fin N → SinglePauli) (rate : ℝ)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (splTermGeneratorCLM P rate ρ).trace = 0 := by
  have h : splTermGeneratorCLM P rate ρ = (rate : ℂ) • (pauliConjugationCLM P ρ - ρ) := by rfl
  rw [h, Matrix.trace_smul, Matrix.trace_sub, trace_pauliConjugationCLM, sub_self, smul_zero]

/-- Any two single-term Pauli-Lindblad generators commute. -/
theorem commute_splTermGeneratorCLM {N : ℕ} (P Q : Fin N → SinglePauli) (r₁ r₂ : ℝ) :
    Commute (splTermGeneratorCLM P r₁) (splTermGeneratorCLM Q r₂) := by
  rw [splTermGeneratorCLM_def, splTermGeneratorCLM_def]
  exact (((commute_pauliConjugationCLM P Q).sub_right (Commute.one_right _)).sub_left
    (Commute.one_left _)).smul_left (r₁ : ℂ) |>.smul_right (r₂ : ℂ)

/-- Sparse Pauli-Lindblad (SPL) generator `ℒ(ρ) = ∑_{P ∈ K} rate(P) (P ρ P† - ρ)` indexed by a
finite support set `K` of `N`-qubit Pauli strings and model coefficients `rate`. -/
noncomputable def splGeneratorCLM {N : ℕ} (K : Finset (Fin N → SinglePauli))
    (rate : (Fin N → SinglePauli) → ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ →L[ℂ] Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ∑ P ∈ K, splTermGeneratorCLM P (rate P)

/-- Definitional equation for `splGeneratorCLM`. -/
lemma splGeneratorCLM_def {N : ℕ} (K : Finset (Fin N → SinglePauli))
    (rate : (Fin N → SinglePauli) → ℝ) :
    splGeneratorCLM K rate = ∑ P ∈ K, splTermGeneratorCLM P (rate P) := by rfl

@[simp]
theorem splGeneratorCLM_apply {N : ℕ} (K : Finset (Fin N → SinglePauli))
    (rate : (Fin N → SinglePauli) → ℝ) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    splGeneratorCLM K rate ρ =
      ∑ P ∈ K, (rate P : ℂ) • (pauliStringMatrix P * ρ * pauliStringMatrix P - ρ) := by
  rw [splGeneratorCLM_def, sum_apply]; simp only [splTermGeneratorCLM_apply]

/-- The full SPL generator annihilates the matrix trace. -/
theorem trace_splGeneratorCLM {N : ℕ} (K : Finset (Fin N → SinglePauli))
    (rate : (Fin N → SinglePauli) → ℝ) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (splGeneratorCLM K rate ρ).trace = 0 := by
  rw [splGeneratorCLM_def, sum_apply, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun P _ ↦ trace_splTermGeneratorCLM P (rate P) ρ

/-- Mixing weight `w = (1 + exp(-2 * rate)) / 2` associated to a Lindblad coefficient `rate`. -/
noncomputable def splWeight (rate : ℝ) : ℝ := (1 + Real.exp (-2 * rate)) / 2

/-- Definitional equation for `splWeight`. -/
lemma splWeight_def (rate : ℝ) : splWeight rate = (1 + Real.exp (-2 * rate)) / 2 := by rfl

@[simp]
theorem splWeight_zero : splWeight 0 = 1 := by rw [splWeight_def]; norm_num

/-- `splWeight rate` strictly exceeds `1 / 2` for every real `rate`. -/
theorem one_half_lt_splWeight (rate : ℝ) : 1 / 2 < splWeight rate := by
  rw [splWeight_def]; linarith [Real.exp_pos (-2 * rate)]

/-- For non-negative Lindblad rate `0 ≤ rate`, `splWeight rate ≤ 1`. -/
theorem splWeight_le_one {rate : ℝ} (hrate : 0 ≤ rate) : splWeight rate ≤ 1 := by
  rw [splWeight_def]; linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * rate ≤ 0)]

/-- For strictly positive Lindblad rate `0 < rate`, `splWeight rate < 1`. -/
theorem splWeight_lt_one {rate : ℝ} (hrate : 0 < rate) : splWeight rate < 1 := by
  rw [splWeight_def]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * rate < 0)]

/-- For non-negative Lindblad rate `0 ≤ rate`, `0 ≤ 1 - splWeight rate`. -/
theorem one_sub_splWeight_nonneg {rate : ℝ} (hrate : 0 ≤ rate) : 0 ≤ 1 - splWeight rate :=
  sub_nonneg.mpr (splWeight_le_one hrate)

/-- Single-factor `N`-qubit Pauli channel `ρ ↦ w • ρ + (1 - w) • (P ρ P†)`. -/
noncomputable def splFactorChannelCLM {N : ℕ} (P : Fin N → SinglePauli) (w : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ →L[ℂ] Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (w : ℂ) • 1 + ((1 - w : ℝ) : ℂ) • pauliConjugationCLM P

/-- Definitional equation for `splFactorChannelCLM`. -/
lemma splFactorChannelCLM_def {N : ℕ} (P : Fin N → SinglePauli) (w : ℝ) :
    splFactorChannelCLM P w = (w : ℂ) • 1 + ((1 - w : ℝ) : ℂ) • pauliConjugationCLM P := by rfl

@[simp]
theorem splFactorChannelCLM_apply {N : ℕ} (P : Fin N → SinglePauli) (w : ℝ)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    splFactorChannelCLM P w ρ =
      (w : ℂ) • ρ + ((1 - w : ℝ) : ℂ) • (pauliStringMatrix P * ρ * pauliStringMatrix P) := by
  have h : splFactorChannelCLM P w ρ =
      (w : ℂ) • ρ + ((1 - w : ℝ) : ℂ) • pauliConjugationCLM P ρ := by rfl
  rw [h, pauliConjugationCLM_apply]

/-- Every single-factor Pauli channel is trace-preserving. -/
theorem trace_splFactorChannelCLM {N : ℕ} (P : Fin N → SinglePauli) (w : ℝ)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (splFactorChannelCLM P w ρ).trace = ρ.trace := by
  have h : splFactorChannelCLM P w ρ =
      (w : ℂ) • ρ + ((1 - w : ℝ) : ℂ) • pauliConjugationCLM P ρ := by rfl
  rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_pauliConjugationCLM,
    ← add_smul]
  push_cast; rw [add_sub_cancel, one_smul]

/-- Every single-factor Pauli channel preserves Hermiticity. -/
theorem isHermitian_splFactorChannelCLM {N : ℕ} (P : Fin N → SinglePauli) (w : ℝ)
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsHermitian) :
    (splFactorChannelCLM P w ρ).IsHermitian := by
  have h : splFactorChannelCLM P w ρ =
      (w : ℂ) • ρ + ((1 - w : ℝ) : ℂ) • pauliConjugationCLM P ρ := by rfl
  rw [Matrix.IsHermitian, h, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    hρ.eq, (isHermitian_pauliConjugationCLM P hρ).eq]

/-- Any two single-factor Pauli channels commute. -/
theorem commute_splFactorChannelCLM {N : ℕ} (P Q : Fin N → SinglePauli) (w₁ w₂ : ℝ) :
    Commute (splFactorChannelCLM P w₁) (splFactorChannelCLM Q w₂) := by
  rw [splFactorChannelCLM_def, splFactorChannelCLM_def]
  exact Commute.add_left
    (Commute.add_right ((Commute.one_left _).smul_left _ |>.smul_right _)
      ((Commute.one_left _).smul_left _ |>.smul_right _))
    (Commute.add_right ((Commute.one_right _).smul_left _ |>.smul_right _)
      ((commute_pauliConjugationCLM P Q).smul_left _ |>.smul_right _))

/-- Pairwise commutativity of any `Finset`-indexed family of single-factor Pauli channels,
supplying the commutativity proof obligation for `Finset.noncommProd`. -/
theorem pairwise_commute_splFactorChannelCLM {N : ℕ} (K : Finset (Fin N → SinglePauli))
    (w : (Fin N → SinglePauli) → ℝ) :
    (K : Set (Fin N → SinglePauli)).Pairwise
      (Function.onFun Commute fun P ↦ splFactorChannelCLM P (w P)) :=
  fun P _ Q _ _ ↦ commute_splFactorChannelCLM P Q (w P) (w Q)

/-! ### Closed-form superoperator exponential and factorized SPL noise channel -/

private lemma pow_succ_of_idempotent {𝔸 : Type*} [Ring 𝔸] {e : 𝔸} (he : e * e = e) :
    ∀ n : ℕ, e ^ (n + 1) = e
  | 0 => pow_one e
  | n + 1 => by rw [pow_succ, pow_succ_of_idempotent he n, he]

private lemma exp_smul_of_idempotent {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (z : ℂ) {e : 𝔸} (he : e * e = e) :
    NormedSpace.exp (z • e) = 1 + (NormedSpace.exp z - 1) • e := by
  have hsum_e : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * z ^ n) • e)
      (NormedSpace.exp z • e) := by
    simpa [smul_smul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const e
  have hfun : (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (z • e) ^ n) = fun n : ℕ ↦
      ((n.factorial : ℂ)⁻¹ * z ^ n) • e + if n = 0 then (1 : 𝔸) - e else 0 := by
    funext n; rcases n with _ | n
    · simp
    · simp [smul_pow, pow_succ_of_idempotent he n, smul_smul]
  have hexp : NormedSpace.exp (z • e) = NormedSpace.exp z • e + (1 - e) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • e)).unique
      (hfun ▸ hsum_e.add (hasSum_ite_eq 0 (1 - e)))
  rw [hexp, sub_smul, one_smul]; abel

/-- Closed-form exponential of a single-term Pauli-Lindblad generator:
`exp(rate • (Ad_P - 1)) = w • 1 + (1 - w) • Ad_P` with `w = (1 + exp(-2 * rate)) / 2`. -/
theorem exp_splTermGeneratorCLM {N : ℕ} (P : Fin N → SinglePauli) (rate : ℝ) :
    NormedSpace.exp (splTermGeneratorCLM P rate) = splFactorChannelCLM P (splWeight rate) := by
  let U := pauliConjugationCLM P
  let proj := ((1 / 2 : ℂ)) • (1 - U)
  have h1 : (1 - U) * (1 - U) = (2 : ℂ) • (1 - U) := by
    have hU : U * U = 1 := pauliConjugationCLM_mul_self P
    simp only [mul_sub, sub_mul, one_mul, mul_one, hU, two_smul]; abel
  have hproj_idem : proj * proj = proj := by
    dsimp only [proj]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h1, smul_smul, smul_smul]; norm_num
  have hgen : splTermGeneratorCLM P rate = ((-2 * rate : ℝ) : ℂ) • proj := by
    refine ContinuousLinearMap.ext fun ρ ↦ ?_
    ext a b; simp [splTermGeneratorCLM_def, proj, U]; ring
  have hexp_scalar : NormedSpace.exp ((-2 * rate : ℝ) : ℂ) = (Real.exp (-2 * rate) : ℂ) := by
    rw [← NormedSpace.ofReal_exp_ℝ_ℝ, ← Real.exp_eq_exp_ℝ]
  rw [hgen, exp_smul_of_idempotent ((-2 * rate : ℝ) : ℂ) hproj_idem, hexp_scalar]
  refine ContinuousLinearMap.ext fun ρ ↦ ?_
  ext a b; simp [proj, U, splFactorChannelCLM_def, splWeight_def]; ring

/-- **Factorization of the Sparse Pauli-Lindblad noise channel**: the Banach-algebra exponential
`exp(ℒ)` of `splGeneratorCLM K rate` factors as the commuting `Finset.noncommProd` of
single-Pauli channels `w_P id + (1 - w_P) Ad_P` with `w_P = (1 + exp(-2 * rate P)) / 2`. -/
theorem exp_splGeneratorCLM_eq_noncommProd {N : ℕ} (K : Finset (Fin N → SinglePauli))
    (rate : (Fin N → SinglePauli) → ℝ) :
    NormedSpace.exp (splGeneratorCLM K rate) =
      K.noncommProd (fun P ↦ splFactorChannelCLM P (splWeight (rate P)))
        (pairwise_commute_splFactorChannelCLM K (fun P ↦ splWeight (rate P))) := by
  let _ : NormedAlgebra ℚ
      (Matrix (Fin N → Bool) (Fin N → Bool) ℂ →L[ℂ]
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := .restrictScalars ℚ ℂ _
  have hcomm : (K : Set (Fin N → SinglePauli)).Pairwise
      (Function.onFun Commute fun P ↦ splTermGeneratorCLM P (rate P)) :=
    fun P _ Q _ _ ↦ commute_splTermGeneratorCLM P Q (rate P) (rate Q)
  rw [splGeneratorCLM_def, NormedSpace.exp_sum_of_commute K _ hcomm]
  exact Finset.noncommProd_congr rfl (fun P _ ↦ exp_splTermGeneratorCLM P (rate P)) _

/-- Applied form of the SPL channel factorization on an `N`-qubit operator `ρ`. -/
theorem exp_splGeneratorCLM_apply {N : ℕ} (K : Finset (Fin N → SinglePauli))
    (rate : (Fin N → SinglePauli) → ℝ) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (NormedSpace.exp (splGeneratorCLM K rate)) ρ =
      (K.noncommProd (fun P ↦ splFactorChannelCLM P (splWeight (rate P)))
        (pairwise_commute_splFactorChannelCLM K (fun P ↦ splWeight (rate P)))) ρ :=
  congrArg (fun Φ ↦ Φ ρ) (exp_splGeneratorCLM_eq_noncommProd K rate)

/-- Recursive operator-level evaluation of `exp(splGeneratorCLM (insert P K) rate)` on `ρ` for
`P ∉ K`, applying `w_P id + (1 - w_P) Ad_P` to `(exp(splGeneratorCLM K rate)) ρ`. -/
theorem exp_splGeneratorCLM_insert_apply {N : ℕ}
    {P : Fin N → SinglePauli} {K : Finset (Fin N → SinglePauli)} (hP : P ∉ K)
    (rate : (Fin N → SinglePauli) → ℝ) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (NormedSpace.exp (splGeneratorCLM (insert P K) rate)) ρ =
      (splWeight (rate P) : ℂ) • (NormedSpace.exp (splGeneratorCLM K rate)) ρ +
        ((1 - splWeight (rate P) : ℝ) : ℂ) •
          (pauliStringMatrix P * (NormedSpace.exp (splGeneratorCLM K rate)) ρ *
            (pauliStringMatrix P)ᴴ) := by
  rw [exp_splGeneratorCLM_eq_noncommProd, Finset.noncommProd_insert_of_notMem _ _ _ _ hP]
  change splFactorChannelCLM P (splWeight (rate P))
      ((K.noncommProd (fun Q ↦ splFactorChannelCLM Q (splWeight (rate Q)))
        (pairwise_commute_splFactorChannelCLM K (fun Q ↦ splWeight (rate Q)))) ρ) = _
  rw [← exp_splGeneratorCLM_eq_noncommProd K rate, splFactorChannelCLM_apply,
    conjTranspose_pauliStringMatrix]

/-- Depth-`d` repetition of the SPL noise channel scales all Lindblad rates by `d`. -/
theorem exp_splGeneratorCLM_pow {N : ℕ} (K : Finset (Fin N → SinglePauli))
    (rate : (Fin N → SinglePauli) → ℝ) (d : ℕ) :
    NormedSpace.exp (splGeneratorCLM K rate) ^ d =
      NormedSpace.exp (splGeneratorCLM K fun P ↦ (d : ℝ) * rate P) := by
  let _ : NormedAlgebra ℚ
      (Matrix (Fin N → Bool) (Fin N → Bool) ℂ →L[ℂ]
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := .restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_nsmul]; congr 1
  rw [splGeneratorCLM_def, splGeneratorCLM_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ, splTermGeneratorCLM_def, splTermGeneratorCLM_def, smul_smul]
  push_cast; rfl

/-- The exponential SPL noise channel `exp(splGeneratorCLM K rate)` is trace-preserving on all
`N`-qubit operators. -/
@[simp]
theorem trace_exp_splGeneratorCLM {N : ℕ} (K : Finset (Fin N → SinglePauli))
    (rate : (Fin N → SinglePauli) → ℝ) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ((NormedSpace.exp (splGeneratorCLM K rate)) ρ).trace = ρ.trace := by
  rw [exp_splGeneratorCLM_eq_noncommProd]
  exact Finset.noncommProd_induction K
    (fun P ↦ splFactorChannelCLM P (splWeight (rate P)))
    (pairwise_commute_splFactorChannelCLM K (fun P ↦ splWeight (rate P)))
    (fun Φ ↦ ∀ σ, (Φ σ).trace = σ.trace)
    (fun Φ Ψ hΦ hΨ σ ↦ by change (Φ (Ψ σ)).trace = σ.trace; rw [hΦ, hΨ])
    (fun _ ↦ rfl) (fun P _ σ ↦ trace_splFactorChannelCLM P (splWeight (rate P)) σ) ρ

/-- The exponential SPL noise channel preserves Hermiticity of density operators. -/
theorem isHermitian_exp_splGeneratorCLM {N : ℕ} (K : Finset (Fin N → SinglePauli))
    (rate : (Fin N → SinglePauli) → ℝ) {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hρ : ρ.IsHermitian) :
    ((NormedSpace.exp (splGeneratorCLM K rate)) ρ).IsHermitian := by
  rw [exp_splGeneratorCLM_eq_noncommProd]
  exact Finset.noncommProd_induction K
    (fun P ↦ splFactorChannelCLM P (splWeight (rate P)))
    (pairwise_commute_splFactorChannelCLM K (fun P ↦ splWeight (rate P)))
    (fun Φ ↦ ∀ σ, σ.IsHermitian → (Φ σ).IsHermitian)
    (fun _ _ hΦ hΨ _ hσ ↦ hΦ _ (hΨ _ hσ)) (fun _ hσ ↦ hσ)
    (fun P _ _ hσ ↦ isHermitian_splFactorChannelCLM P (splWeight (rate P)) hσ) ρ hρ

/-! ### Non-vacuity verification on a two-qubit two-local SPL model -/

/-- Concrete weight-`2` `Z ⊗ Z` Pauli string on `N = 2` qubits. -/
def twoQubitZZString : Fin 2 → SinglePauli := fun _ ↦ .Z

/-- Concrete weight-`1` `X ⊗ I` Pauli string on `N = 2` qubits. -/
def twoQubitXIString : Fin 2 → SinglePauli | 0 => .X | 1 => .I

/-- Both `X ⊗ I` and `Z ⊗ Z` are two-local Pauli strings on the two-qubit complete graph `⊤`,
have non-commuting matrix representations, yet induce strictly commuting non-identity SPL factor
channels for any positive rate. -/
theorem twoQubit_twoLocal_spl_nonvacuous {r : ℝ} (hr : 0 < r) :
    IsTwoLocalOnGraph (⊤ : SimpleGraph (Fin 2)) twoQubitXIString ∧
      IsTwoLocalOnGraph (⊤ : SimpleGraph (Fin 2)) twoQubitZZString ∧
      ¬ Commute (pauliStringMatrix twoQubitXIString) (pauliStringMatrix twoQubitZZString) ∧
      (1 / 2 : ℝ) < splWeight r ∧ splWeight r < 1 ∧
      NormedSpace.exp
          (splGeneratorCLM ({twoQubitXIString, twoQubitZZString} : Finset (Fin 2 → SinglePauli))
            (fun _ ↦ r)) =
        splFactorChannelCLM twoQubitXIString (splWeight r) *
          splFactorChannelCLM twoQubitZZString (splWeight r) := by
  have hne : twoQubitXIString ≠ twoQubitZZString := by
    intro h; have h0 := congrFun h 0; simp [twoQubitXIString, twoQubitZZString] at h0
  refine ⟨?_, ?_, ?_, one_half_lt_splWeight r, splWeight_lt_one hr, ?_⟩
  · rw [isTwoLocalOnGraph_iff]; left
    rw [pauliWeight_def, Fin.sum_univ_two, weightPattern_apply_of_ne_I (by decide),
      weightPattern_apply_of_eq_I rfl]
  · rw [isTwoLocalOnGraph_iff]; right; refine ⟨0, 1, by decide, ?_⟩
    ext i; rw [mem_pauliSupport_iff]; fin_cases i <;> decide
  · intro hcomm
    rw [Commute, SemiconjBy, pauliStringMatrix_def, pauliStringMatrix_def,
      pauliNMat_mul, pauliNMat_mul] at hcomm
    let mkT (A B : Fin 2 → SinglePauli) : ZMod 4 × (Fin 2 → Bool) × (Fin 2 → Bool) :=
      (0 + 0 + ∑ i : Fin 2, pauliMulPhase (A i).toBitPair.1 (A i).toBitPair.2
          (B i).toBitPair.1 (B i).toBitPair.2,
        (fun i ↦ xor (A i).toBitPair.1 (B i).toBitPair.1,
         fun i ↦ xor (A i).toBitPair.2 (B i).toBitPair.2))
    let p₁ := mkT twoQubitXIString twoQubitZZString
    let p₂ := mkT twoQubitZZString twoQubitXIString
    have hunit : pauliNUnitary p₁.1 p₁.2.1 p₁.2.2 = pauliNUnitary p₂.1 p₂.2.1 p₂.2.2 := by
      apply Subtype.ext; rw [coe_pauliNUnitary, coe_pauliNUnitary]; exact hcomm
    have hc := congrArg Prod.fst (pauliNUnitary_injective (n := 2) hunit)
    have hc_eval :
        pauliMulPhase true false false true = pauliMulPhase false true true false := by
      simpa [p₁, p₂, mkT, Fin.sum_univ_two, twoQubitXIString, twoQubitZZString] using hc
    exact absurd hc_eval (by decide)
  · rw [exp_splGeneratorCLM_eq_noncommProd
        ({twoQubitXIString, twoQubitZZString} : Finset (Fin 2 → SinglePauli)) (fun _ ↦ r),
      Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_singleton.mpr hne),
      Finset.noncommProd_singleton]

end Papers.arxiv_2311_11639
