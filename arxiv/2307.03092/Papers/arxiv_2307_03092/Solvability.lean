module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Assanova, Carsten Trunk, Roza
   Uteshova, "On the solvability of boundary value problems for linear differential-algebraic
   equations with constant coefficients", arXiv:2307.03092, https://arxiv.org/abs/2307.03092.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_03092.Basic
public import Papers.arxiv_2307_03092.DecouplingAndIVP

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Separation.Hausdorff

/-!
# Solvability Criteria for Linear Constant-Coefficient DAE Boundary Value Problems

Reduction of the Weierstrass-decoupled parameterized boundary value problem to the finite
algebraic system `\tilde{D} \tilde{\mu}_1 = \tilde{d}`, unique solvability criteria for both the
normalized parameterized BVP and the original DAE BVP, initial value problem specialization,
purely algebraic `E = 0` analysis, and formal counterexamples with repaired statements for the two
source discrepancies.

## Main declarations

* `Papers.arxiv_2307_03092.paramCharMatrix`, `Papers.arxiv_2307_03092.paramCharRHS`:
  characteristic matrix `\tilde{D} = \tilde{B}_1 + \tilde{C}_1 + \tilde{C}_1 J \int_0^T
  \exp((T - s) J) \, ds` and right-hand side `\tilde{d}` of `\eqref{alg_syst}`.
* `Papers.arxiv_2307_03092.paramCharMatrix_eq_add_mul_exp`,
  `Papers.arxiv_2307_03092.paramCharMatrix_diagonal`,
  `Papers.arxiv_2307_03092.isUnit_paramCharMatrix_diagonal`: exponential simplification
  `\tilde{D} = \tilde{B}_1 + \tilde{C}_1 \exp(T J)` and diagonal specialization.
* `Papers.arxiv_2307_03092.isDecoupledParamDAEBVPSol_block_iff`: equivalence between
  `IsDecoupledParamDAEBVPSol` under block boundary conditions `\eqref{BC0}` and the explicit IVP
  formulas plus `\ker N` compatibility and `\tilde{D} \tilde{\mu}_1 = \tilde{d}`.
* `Papers.arxiv_2307_03092.theorem_th1_literal_counterexample`,
  `Papers.arxiv_2307_03092.existsUnique_normalized_decoupledParamDAEBVPSol_iff`,
  `Papers.arxiv_2307_03092.existsUnique_decoupledParamDAEBVPSol_iff`: counterexample to the
  literal statement of Theorem `th1` (parameter non-uniqueness along `\ker N` when `n₂ > 0` and
  non-necessity of `\eqref{mu2}` without `\tilde{u}_2(0) = 0`) and sharp repaired `↔` theorems.
* `Papers.arxiv_2307_03092.existsUnique_isDAEBVPSol_of_isUnit`,
  `Papers.arxiv_2307_03092.existsUnique_isDAEBVPSol_iff_isUnit`,
  `Papers.arxiv_2307_03092.existsUnique_isDAEBVPSol_of_isRegularPencil`: main unique solvability
  criterion and explicit solution formula for `IsDAEBVPSol`.
* `Papers.arxiv_2307_03092.remark_ivp_literal_counterexample`,
  `Papers.arxiv_2307_03092.exists_isDAEIVPSol_iff`,
  `Papers.arxiv_2307_03092.existsUnique_isDAEIVPSol_iff`: counterexample to Remark 1 and exact
  `↔` initial-condition consistency theorems for `B = I_n`, `C = 0`.
* `Papers.arxiv_2307_03092.paramDAEBVPSol_purely_algebraic`: Remark 2 analysis of `E = 0`.
* `Papers.arxiv_2307_03092.intendedDomain_index_two_bvp_witness`: concrete `3 × 3` index-2
  two-point DAE boundary value problem witnessing joint satisfiability of all main hypotheses.

## Source correspondence

* Section 2 (`\eqref{BC0}`--`\eqref{alg_syst}`, `\eqref{sol_1}`, `\eqref{sol_2}`, Theorem `th1`,
  unlabelled Main Theorem, Remark 1 `\eqref{ivp_ic}`, and Remark 2) of Anar Assanova, Carsten
  Trunk, and Roza Uteshova, *On the solvability of boundary value problems for linear
  differential-algebraic equations with constant coefficients* (`arXiv:2307.03092`).
-/

public section

namespace Papers.arxiv_2307_03092

open Filter Matrix MeasureTheory Set Topology

private noncomputable def matCLM {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

@[simp]
private lemma matCLM_apply {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) :
    matCLM M v = M *ᵥ v :=
  rfl

private lemma continuousOn_fst_split {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (P : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → Fin n → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ (splitVec hn (P *ᵥ f t)).1) s := by
  have hL : Continuous ((ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ)).comp
      ((splitVec hn).toContinuousLinearMap.comp (matCLM P))) :=
    ContinuousLinearMap.continuous _
  exact hL.comp_continuousOn hf

private lemma contDiffOn_snd_split {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (P : Matrix (Fin n) (Fin n) ℝ) {ν : ℕ} {f : ℝ → Fin n → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ ν f s) :
    ContDiffOn ℝ ν (fun t ↦ (splitVec hn (P *ᵥ f t)).2) s := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n₂ → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ)).comp
      ((splitVec hn).toContinuousLinearMap.comp (matCLM P))
  exact (L.contDiff.of_le le_top).comp_contDiffOn hf

private lemma exists_ne_zero_mulVec_eq_zero_of_isNilpotent {m : ℕ} (hm : 0 < m)
    {N : Matrix (Fin m) (Fin m) ℝ} (hN : IsNilpotent N) :
    ∃ v : Fin m → ℝ, v ≠ 0 ∧ N *ᵥ v = 0 := by
  have hpos : 0 < nilpotencyIndex N := nilpotencyIndex_pos_of_pos hm hN
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hne : N ^ k ≠ 0 := pow_ne_zero_of_lt_nilpotencyIndex hN (hk ▸ Nat.lt_succ_self k)
  have hex : ∃ i₀ j₀ : Fin m, (N ^ k) i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext fun i j ↦ h i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hk1 : k + 1 = nilpotencyIndex N := hk.symm
  refine ⟨(N ^ k) *ᵥ Pi.single j₀ 1, ?_, ?_⟩
  · intro hv0
    have hentry : ((N ^ k) *ᵥ Pi.single j₀ (1 : ℝ)) i₀ = 0 := congrFun hv0 i₀
    simp [Matrix.mulVec_single, hij] at hentry
  · rw [Matrix.mulVec_mulVec _ N (N ^ k), ← pow_succ', hk1, pow_nilpotencyIndex hN,
      Matrix.zero_mulVec]

/-! ### Boundary Reduction System `\eqref{alg_syst}` and Diagonal Specialization -/

section BoundarySystem

/-- Characteristic matrix `\tilde{D} = \tilde{B}_1 + \tilde{C}_1 + \tilde{C}_1 J \int_0^T
\exp((T - s) J) \, ds` of the reduced algebraic system `\eqref{alg_syst}`. -/
@[expose]
noncomputable def paramCharMatrix {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (T : ℝ)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  Btilde1 + Ctilde1 + Ctilde1 * J * matrixExpIntegral J T

/-- Definitional unfolding of `paramCharMatrix`. -/
theorem paramCharMatrix_def {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (T : ℝ)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ) :
    paramCharMatrix J T Btilde1 Ctilde1 =
      Btilde1 + Ctilde1 + Ctilde1 * J * matrixExpIntegral J T :=
  rfl

/-- Exponential simplification `\tilde{D} = \tilde{B}_1 + \tilde{C}_1 \exp(T J)`. -/
theorem paramCharMatrix_eq_add_mul_exp {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (T : ℝ)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ) :
    paramCharMatrix J T Btilde1 Ctilde1 = Btilde1 + Ctilde1 * NormedSpace.exp (T • J) := by
  rw [paramCharMatrix_def, ← one_add_mul_matrixExpIntegral J T, Matrix.mul_add, Matrix.mul_one,
    ← Matrix.mul_assoc, add_assoc]

/-- Exponential of a scaled diagonal matrix `t • \mathrm{diag}(λ)`. -/
theorem exp_smul_diagonal {n₁ : ℕ} (lam : Fin n₁ → ℝ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.diagonal lam) =
      Matrix.diagonal (fun i ↦ Real.exp (t * lam i)) := by
  have hsmul : t • Matrix.diagonal lam = Matrix.diagonal (fun i ↦ t * lam i) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hsmul, Matrix.exp_diagonal]
  congr 1
  ext i
  simp [Real.exp_eq_exp_ℝ]

/-- Diagonal specialization of `matrixExpIntegral`. -/
theorem matrixExpIntegral_diagonal {n₁ : ℕ} (lam : Fin n₁ → ℝ) (T : ℝ) :
    matrixExpIntegral (Matrix.diagonal lam) T =
      Matrix.diagonal (fun i ↦ ∫ s in (0 : ℝ)..T, Real.exp ((T - s) * lam i)) := by
  ext i j
  rw [matrixExpIntegral_apply]
  simp_rw [exp_smul_diagonal]
  rw [Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    simp
  · simp [hij]

/-- Explicit diagonal form of `paramCharMatrix` when `J = \mathrm{diag}(λ_1, \dots, λ_{n_1})`. -/
theorem paramCharMatrix_diagonal {n₁ : ℕ} (lam : Fin n₁ → ℝ) (T : ℝ)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ) :
    paramCharMatrix (Matrix.diagonal lam) T Btilde1 Ctilde1 =
      Btilde1 + Ctilde1 *
        Matrix.diagonal (fun i ↦ 1 + lam i * ∫ s in (0 : ℝ)..T, Real.exp ((T - s) * lam i)) := by
  rw [paramCharMatrix_def, matrixExpIntegral_diagonal]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [add_assoc]
  congr 1
  have hdiag : Ctilde1 i j = ∑ k : Fin n₁, if k = j then Ctilde1 i k else 0 := by simp
  rw [hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hkj
  · subst hkj
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp

/-- Invertibility equivalence `\mathrm{IsUnit}(\tilde{D}) \leftrightarrow
\mathrm{IsUnit}(\tilde{B}_1 + \tilde{C}_1 \exp(T J))` for diagonal `J`. -/
theorem isUnit_paramCharMatrix_diagonal {n₁ : ℕ} (lam : Fin n₁ → ℝ) (T : ℝ)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ) :
    IsUnit (paramCharMatrix (Matrix.diagonal lam) T Btilde1 Ctilde1) ↔
      IsUnit (Btilde1 + Ctilde1 * Matrix.diagonal (fun i ↦ Real.exp (T * lam i))) := by
  rw [paramCharMatrix_eq_add_mul_exp, exp_smul_diagonal]

/-- Right-hand side vector `\tilde{d}` of the reduced algebraic system `\eqref{alg_syst}`:
`\tilde{d} = d_1 - \tilde{C}_1 \int_0^T \exp((T - s) J) \tilde{f}_1(s) \, ds
+ \tilde{B}_2 \sum_{i=0}^{ν-1} N^i \tilde{f}_2^{(i)}(0)
+ \tilde{C}_2 \sum_{i=0}^{ν-1} N^i \tilde{f}_2^{(i)}(T)`. -/
@[expose]
noncomputable def paramCharRHS {n₁ n₂ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (Btilde2 : Matrix (Fin n₁) (Fin n₂) ℝ) (Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ) (d1 : Fin n₁ → ℝ)
    (ftilde1 : ℝ → Fin n₁ → ℝ) (ftilde2 : ℝ → Fin n₂ → ℝ) : Fin n₁ → ℝ :=
  d1 - Ctilde1 *ᵥ
      (fun i ↦ ∫ s in (0 : ℝ)..T, (NormedSpace.exp ((T - s) • J) *ᵥ ftilde1 s) i) +
    Btilde2 *ᵥ (∑ i ∈ Finset.range (nilpotencyIndex N),
      (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) +
    Ctilde2 *ᵥ (∑ i ∈ Finset.range (nilpotencyIndex N),
      (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) T)

/-- Definitional unfolding of `paramCharRHS`. -/
theorem paramCharRHS_def {n₁ n₂ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (Btilde2 : Matrix (Fin n₁) (Fin n₂) ℝ) (Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ) (d1 : Fin n₁ → ℝ)
    (ftilde1 : ℝ → Fin n₁ → ℝ) (ftilde2 : ℝ → Fin n₂ → ℝ) :
    paramCharRHS J N T Btilde2 Ctilde1 Ctilde2 d1 ftilde1 ftilde2 =
      d1 - Ctilde1 *ᵥ
          (fun i ↦ ∫ s in (0 : ℝ)..T, (NormedSpace.exp ((T - s) • J) *ᵥ ftilde1 s) i) +
        Btilde2 *ᵥ (∑ i ∈ Finset.range (nilpotencyIndex N),
          (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) +
        Ctilde2 *ᵥ (∑ i ∈ Finset.range (nilpotencyIndex N),
          (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) T) :=
  rfl

private lemma vec_add_sub_iff {m : ℕ} (a b c e f : Fin m → ℝ) :
    a + c + (-b) + (-e) = f ↔ a = f - c + b + e := by
  constructor <;> intro h <;> ext i <;>
    have hi := congrFun h i <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢ <;>
    linarith

private lemma block_bc_left_eq {n₁ n₂ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
    (ftilde1 : ℝ → Fin n₁ → ℝ) (ftilde2 : ℝ → Fin n₂ → ℝ) (mu1 : Fin n₁ → ℝ) :
    Btilde1 *ᵥ mu1 + -(Btilde2 *ᵥ ∑ i ∈ Finset.range (nilpotencyIndex N),
      (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) +
    (Ctilde1 *ᵥ (mu1 + ((J * matrixExpIntegral J T) *ᵥ mu1 +
      fun i ↦ ∫ s in (0 : ℝ)..T, (NormedSpace.exp ((T - s) • J) *ᵥ ftilde1 s) i)) +
    -(Ctilde2 *ᵥ ∑ i ∈ Finset.range (nilpotencyIndex N),
      (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) T)) =
    paramCharMatrix J T Btilde1 Ctilde1 *ᵥ mu1 +
      Ctilde1 *ᵥ (fun i ↦ ∫ s in (0 : ℝ)..T,
        (NormedSpace.exp ((T - s) • J) *ᵥ ftilde1 s) i) +
      (-(Btilde2 *ᵥ ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0)) +
      (-(Ctilde2 *ᵥ ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) T)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec _ Ctilde1 _,
    ← Matrix.mul_assoc, paramCharMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec]
  abel

/-- Characterization of `IsDecoupledParamDAEBVPSol` under block boundary conditions `\eqref{BC0}`:
`(μ₁, μ₂, u₁, u₂)` solves `\eqref{difeq}`--`\eqref{BC_trans}` if and only if `u₁` and `u₂` match
the explicit IVP formulas on `[0, T]`, `μ₂ + \sum_{i=0}^{ν-1} N^i \tilde{f}_2^{(i)}(0) ∈ \ker N`,
and `\tilde{D} \tilde{\mu}_1 = \tilde{d}` (`\eqref{alg_syst}`). -/
theorem isDecoupledParamDAEBVPSol_block_iff {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {T : ℝ} (hT : 0 < T) (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (hN : IsNilpotent N)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
    (d1 : Fin n₁ → ℝ) {ftilde1 : ℝ → Fin n₁ → ℝ} {ftilde2 : ℝ → Fin n₂ → ℝ}
    (hf1 : ContinuousOn ftilde1 (Set.Icc 0 T))
    (hf2 : ContDiffOn ℝ (nilpotencyIndex N) ftilde2 (Set.Icc 0 T))
    (mu1 : Fin n₁ → ℝ) (mu2 : Fin n₂ → ℝ)
    (u1 : ℝ → Fin n₁ → ℝ) (u2 : ℝ → Fin n₂ → ℝ) :
    IsDecoupledParamDAEBVPSol hn J N
        (blockMatrix hn Btilde1 Btilde2 0 0) (blockMatrix hn Ctilde1 Ctilde2 0 0)
        (joinVec hn (d1, 0)) T ftilde1 ftilde2 mu1 mu2 u1 u2 ↔
      (∀ t ∈ Set.Icc 0 T, u1 t = diffPartSol J ftilde1 mu1 t) ∧
        (∀ t ∈ Set.Icc 0 T, u2 t = algPartSol N T ftilde2 mu2 t) ∧
        (N *ᵥ (mu2 + ∑ i ∈ Finset.range (nilpotencyIndex N),
          (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) = 0) ∧
        paramCharMatrix J T Btilde1 Ctilde1 *ᵥ mu1 =
          paramCharRHS J N T Btilde2 Ctilde1 Ctilde2 d1 ftilde1 ftilde2 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := left_mem_Icc.2 hT.le
  have hT_mem : T ∈ Set.Icc 0 T := right_mem_Icc.2 hT.le
  constructor
  · intro h
    have hu1 : ∀ t ∈ Set.Icc 0 T, u1 t = diffPartSol J ftilde1 mu1 t :=
      (isDiffPartIVPSol_iff hT J hf1 mu1).1 ⟨h.1, h.2.2.1, h.2.2.2.1⟩
    have hu2 : ∀ t ∈ Set.Icc 0 T, u2 t = algPartSol N T ftilde2 mu2 t :=
      (isAlgPartODESol_iff hT N hN hf2 mu2).1 ⟨h.2.1, h.2.2.2.2.1⟩
    have hic : N *ᵥ (mu2 + ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) = 0 := by
      have hu20 : u2 0 = algPartSol N T ftilde2 mu2 0 := hu2 0 h0_mem
      have hN0 : N *ᵥ algPartSol N T ftilde2 mu2 0 = 0 := by
        rw [← hu20]
        exact h.2.2.2.2.2.1
      exact (algPartIC_iff N T ftilde2 mu2).1 hN0
    refine ⟨hu1, hu2, hic, ?_⟩
    have hbc := congrArg (splitVec hn) h.2.2.2.2.2.2
    simp only [blockMatrix_mulVec_joinVec, map_add, splitVec_joinVec] at hbc
    have hbc1 := (Prod.mk.inj hbc).1
    dsimp only at hbc1
    rw [hu1 0 h0_mem, diffPartSol_zero, add_zero, hu1 T hT_mem, diffPartSol_def,
      hu2 0 h0_mem, hu2 T hT_mem, add_algPartSol, add_algPartSol,
      Matrix.mulVec_neg, Matrix.mulVec_neg,
      block_bc_left_eq J N T Btilde1 Ctilde1 Btilde2 Ctilde2 ftilde1 ftilde2 mu1,
      vec_add_sub_iff] at hbc1
    exact hbc1
  · rintro ⟨hu1, hu2, hic, halg⟩
    have hdiff := (isDiffPartIVPSol_iff hT J hf1 mu1).2 hu1
    have halg_ode := (isAlgPartODESol_iff hT N hN hf2 mu2).2 hu2
    have hu20 : u2 0 = algPartSol N T ftilde2 mu2 0 := hu2 0 h0_mem
    have hN0 : N *ᵥ u2 0 = 0 := by
      rw [hu20]
      exact (algPartIC_iff N T ftilde2 mu2).2 hic
    refine ⟨hdiff.1, halg_ode.1, hdiff.2.1, hdiff.2.2, halg_ode.2, hN0, ?_⟩
    apply (splitVec hn).injective
    simp only [blockMatrix_mulVec_joinVec, map_add, splitVec_joinVec]
    refine Prod.ext ?_ (by simp)
    dsimp only
    rw [Prod.fst_add, hu1 0 h0_mem, diffPartSol_zero, add_zero, hu1 T hT_mem, diffPartSol_def,
      hu2 0 h0_mem, hu2 T hT_mem, add_algPartSol, add_algPartSol]
    simp_rw [Matrix.mulVec_neg]
    rw [block_bc_left_eq J N T Btilde1 Ctilde1 Btilde2 Ctilde2 ftilde1 ftilde2 mu1,
      vec_add_sub_iff]
    exact halg

end BoundarySystem

/-! ### Explicit Parameterized Formulas `\eqref{sol_1}`--`\eqref{sol_2}` & Theorem `th1` -/

section ParameterizedSolvability

/-- Explicit parameter component `\tilde{\mu}_1 = \tilde{D}^{-1} \tilde{d}` in `\eqref{sol_1}`. -/
@[expose]
noncomputable def decoupledParamMu1 {n₁ n₂ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
    (d1 : Fin n₁ → ℝ) (ftilde1 : ℝ → Fin n₁ → ℝ) (ftilde2 : ℝ → Fin n₂ → ℝ) :
    Fin n₁ → ℝ :=
  (paramCharMatrix J T Btilde1 Ctilde1)⁻¹ *ᵥ
    paramCharRHS J N T Btilde2 Ctilde1 Ctilde2 d1 ftilde1 ftilde2

/-- Explicit differential component `\tilde{u}_1(t)` in `\eqref{sol_1}`. -/
@[expose]
noncomputable def decoupledParamU1 {n₁ n₂ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
    (d1 : Fin n₁ → ℝ) (ftilde1 : ℝ → Fin n₁ → ℝ) (ftilde2 : ℝ → Fin n₂ → ℝ)
    (t : ℝ) : Fin n₁ → ℝ :=
  diffPartSol J ftilde1
    (decoupledParamMu1 J N T Btilde1 Ctilde1 Btilde2 Ctilde2 d1 ftilde1 ftilde2) t

/-- Commutativity `\int_0^t \exp((t - s) J) \, ds * J = J * \int_0^t \exp((t - s) J) \, ds`
reconciling `\eqref{u_dif}` and `\eqref{sol_1}`. -/
theorem matrixExpIntegral_mul_comm {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (t : ℝ) :
    matrixExpIntegral J t * J = J * matrixExpIntegral J t := by
  rw [matrixExpIntegral_mul_eq, mul_matrixExpIntegral_eq]

/-- Explicit normalized algebraic parameter `\tilde{\mu}_2 = -\sum_{i=0}^{ν-1} N^i
\tilde{f}_2^{(i)}(0)` in `\eqref{mu2}` and `\eqref{sol_2}`. -/
@[expose]
noncomputable def decoupledParamMu2 {n₂ : ℕ} (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (ftilde2 : ℝ → Fin n₂ → ℝ) : Fin n₂ → ℝ :=
  -∑ i ∈ Finset.range (nilpotencyIndex N),
    (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0

/-- Explicit normalized algebraic state `\tilde{u}_2(t)` in `\eqref{sol_2}`. -/
@[expose]
noncomputable def decoupledParamU2 {n₂ : ℕ} (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (ftilde2 : ℝ → Fin n₂ → ℝ) (t : ℝ) : Fin n₂ → ℝ :=
  algPartSol N T ftilde2 (decoupledParamMu2 N T ftilde2) t

/-- Formula `\eqref{sol_2}`:
`\tilde{u}_2(t) = -\sum_{i=0}^{ν-1} N^i [\tilde{f}_2^{(i)}(t) - \tilde{f}_2^{(i)}(0)]`. -/
theorem decoupledParamU2_eq {n₂ : ℕ} (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (ftilde2 : ℝ → Fin n₂ → ℝ) (t : ℝ) :
    decoupledParamU2 N T ftilde2 t =
      -∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ (iteratedDerivWithin i ftilde2 (Set.Icc 0 T) t -
          iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) := by
  rw [decoupledParamU2, decoupledParamMu2, algPartSol_def]
  simp_rw [Matrix.mulVec_sub, Finset.sum_sub_distrib]
  abel

@[simp]
theorem decoupledParamU2_zero {n₂ : ℕ} (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (ftilde2 : ℝ → Fin n₂ → ℝ) :
    decoupledParamU2 N T ftilde2 0 = 0 := by
  simp [decoupledParamU2_eq]

/-- Repaired Theorem `th1` (normalized parameterized BVP): under the initial normalization
`\tilde{u}_2(0) = 0` (i.e. `\tilde{u}(0) = 0`, matching `\mu = x(0)`), the decoupled parameterized
BVP `\eqref{difeq}`--`\eqref{BC_trans}` has a unique solution `(μ₁, μ₂, u₁, u₂)` on `[0, T]` if
and only if `IsUnit (paramCharMatrix J T Btilde1 Ctilde1)`. When invertible, the unique normalized
solution is given by `decoupledParamMu1`, `decoupledParamMu2`, `decoupledParamU1`, and
`decoupledParamU2` (`\eqref{sol_1}`--`\eqref{sol_2}`). -/
theorem existsUnique_normalized_decoupledParamDAEBVPSol_iff {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {T : ℝ} (hT : 0 < T) (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (hN : IsNilpotent N)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
    (d1 : Fin n₁ → ℝ) {ftilde1 : ℝ → Fin n₁ → ℝ} {ftilde2 : ℝ → Fin n₂ → ℝ}
    (hf1 : ContinuousOn ftilde1 (Set.Icc 0 T))
    (hf2 : ContDiffOn ℝ (nilpotencyIndex N) ftilde2 (Set.Icc 0 T)) :
    (∃ (mu1 : Fin n₁ → ℝ) (mu2 : Fin n₂ → ℝ)
        (u1 : ℝ → Fin n₁ → ℝ) (u2 : ℝ → Fin n₂ → ℝ),
        (IsDecoupledParamDAEBVPSol hn J N
            (blockMatrix hn Btilde1 Btilde2 0 0) (blockMatrix hn Ctilde1 Ctilde2 0 0)
            (joinVec hn (d1, 0)) T ftilde1 ftilde2 mu1 mu2 u1 u2 ∧ u2 0 = 0) ∧
        (∀ (nu1 : Fin n₁ → ℝ) (nu2 : Fin n₂ → ℝ)
            (v1 : ℝ → Fin n₁ → ℝ) (v2 : ℝ → Fin n₂ → ℝ),
            IsDecoupledParamDAEBVPSol hn J N
              (blockMatrix hn Btilde1 Btilde2 0 0) (blockMatrix hn Ctilde1 Ctilde2 0 0)
              (joinVec hn (d1, 0)) T ftilde1 ftilde2 nu1 nu2 v1 v2 →
            v2 0 = 0 →
            nu1 = mu1 ∧ nu2 = mu2 ∧
              (∀ t ∈ Set.Icc 0 T, v1 t = u1 t) ∧ (∀ t ∈ Set.Icc 0 T, v2 t = u2 t))) ↔
      IsUnit (paramCharMatrix J T Btilde1 Ctilde1) := by
  let Btilde := blockMatrix hn Btilde1 Btilde2 0 0
  let Ctilde := blockMatrix hn Ctilde1 Ctilde2 0 0
  let d := joinVec hn (d1, 0)
  let D := paramCharMatrix J T Btilde1 Ctilde1
  let dtilde := paramCharRHS J N T Btilde2 Ctilde1 Ctilde2 d1 ftilde1 ftilde2
  constructor
  · rintro ⟨mu1, mu2, u1, u2, ⟨hsol, hu20⟩, huniq⟩
    rw [isDecoupledParamDAEBVPSol_block_iff hn hT J N hN Btilde1 Ctilde1 Btilde2 Ctilde2 d1 hf1 hf2]
      at hsol
    rcases hsol with ⟨hu1, hu2, hic, halg⟩
    by_contra hnot_unit
    have hdet0 : D.det = 0 := by
      by_contra hne
      exact hnot_unit ((Matrix.isUnit_iff_isUnit_det D).2 (Ne.isUnit hne))
    obtain ⟨w, hw_ne, hw_ker⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := D)).2 hdet0
    have halg' : D *ᵥ (mu1 + w) = dtilde := by
      rw [Matrix.mulVec_add, halg, hw_ker, add_zero]
    have hsol' : IsDecoupledParamDAEBVPSol hn J N Btilde Ctilde d T ftilde1 ftilde2
        (mu1 + w) mu2 (diffPartSol J ftilde1 (mu1 + w)) (algPartSol N T ftilde2 mu2) := by
      rw [isDecoupledParamDAEBVPSol_block_iff hn hT J N hN Btilde1 Ctilde1 Btilde2 Ctilde2 d1
        hf1 hf2]
      exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, hic, halg'⟩
    have hv20 : algPartSol N T ftilde2 mu2 0 = 0 := by
      rw [← hu2 0 (left_mem_Icc.2 hT.le), hu20]
    have hmu_eq := (huniq (mu1 + w) mu2 (diffPartSol J ftilde1 (mu1 + w))
      (algPartSol N T ftilde2 mu2) hsol' hv20).1
    have hw0 : w = 0 := by
      calc
        w = (mu1 + w) - mu1 := (add_sub_cancel_left mu1 w).symm
        _ = mu1 - mu1 := by rw [hmu_eq]
        _ = 0 := sub_self mu1
    exact hw_ne hw0
  · intro hD
    have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 hD
    have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
    have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD_det
    let mu1Star := decoupledParamMu1 J N T Btilde1 Ctilde1 Btilde2 Ctilde2 d1 ftilde1 ftilde2
    let mu2Star := decoupledParamMu2 N T ftilde2
    let u1Star := decoupledParamU1 J N T Btilde1 Ctilde1 Btilde2 Ctilde2 d1 ftilde1 ftilde2
    let u2Star := decoupledParamU2 N T ftilde2
    have halgStar : D *ᵥ mu1Star = dtilde := by
      change D *ᵥ (D⁻¹ *ᵥ dtilde) = dtilde
      rw [Matrix.mulVec_mulVec dtilde D D⁻¹, hDDinv, Matrix.one_mulVec]
    have hicStar : N *ᵥ (mu2Star + ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) = 0 := by
      have h0 : mu2Star + ∑ i ∈ Finset.range (nilpotencyIndex N),
          (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0 = 0 := by
        simp only [mu2Star, decoupledParamMu2, neg_add_cancel]
      rw [h0, Matrix.mulVec_zero]
    have hsolStar : IsDecoupledParamDAEBVPSol hn J N Btilde Ctilde d T ftilde1 ftilde2
        mu1Star mu2Star u1Star u2Star := by
      rw [isDecoupledParamDAEBVPSol_block_iff hn hT J N hN Btilde1 Ctilde1 Btilde2 Ctilde2 d1
        hf1 hf2]
      exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, hicStar, halgStar⟩
    refine ⟨mu1Star, mu2Star, u1Star, u2Star, ⟨hsolStar, decoupledParamU2_zero N T ftilde2⟩, ?_⟩
    intro nu1 nu2 v1 v2 hsol_v hv20
    rw [isDecoupledParamDAEBVPSol_block_iff hn hT J N hN Btilde1 Ctilde1 Btilde2 Ctilde2 d1 hf1 hf2]
      at hsol_v
    rcases hsol_v with ⟨hv1, hv2, _, halg_v⟩
    have hnu1 : nu1 = mu1Star := by
      calc
        nu1 = 1 *ᵥ nu1 := (Matrix.one_mulVec nu1).symm
        _ = (D⁻¹ * D) *ᵥ nu1 := by rw [hDinvD]
        _ = D⁻¹ *ᵥ (D *ᵥ nu1) := (Matrix.mulVec_mulVec nu1 D⁻¹ D).symm
        _ = mu1Star := by rw [halg_v]; rfl
    have hnu2 : nu2 = mu2Star := by
      have h0 : algPartSol N T ftilde2 nu2 0 = 0 := by
        rw [← hv2 0 (left_mem_Icc.2 hT.le), hv20]
      exact (algPartZero_iff N T ftilde2 nu2).1 h0
    refine ⟨hnu1, hnu2, ?_, ?_⟩
    · intro t ht
      rw [hv1 t ht, hnu1]
      rfl
    · intro t ht
      rw [hv2 t ht, hnu2]
      rfl

/-- Exact unique solvability equivalence for the unnormalized decoupled parameterized problem
`\eqref{difeq}`--`\eqref{BC_trans}`: because `\eqref{algeq_ic}` only constrains `\tilde{u}_2(0)`
modulo `\ker N` (`N \tilde{u}_2(0) = 0`) and `N` is nilpotent, a unique solution `(μ₁, μ₂, u₁, u₂)`
exists if and only if `IsUnit (paramCharMatrix J T Btilde1 Ctilde1)` AND `n₂ = 0`. -/
theorem existsUnique_decoupledParamDAEBVPSol_iff {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {T : ℝ} (hT : 0 < T) (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (hN : IsNilpotent N)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
    (d1 : Fin n₁ → ℝ) {ftilde1 : ℝ → Fin n₁ → ℝ} {ftilde2 : ℝ → Fin n₂ → ℝ}
    (hf1 : ContinuousOn ftilde1 (Set.Icc 0 T))
    (hf2 : ContDiffOn ℝ (nilpotencyIndex N) ftilde2 (Set.Icc 0 T)) :
    (∃ (mu1 : Fin n₁ → ℝ) (mu2 : Fin n₂ → ℝ)
        (u1 : ℝ → Fin n₁ → ℝ) (u2 : ℝ → Fin n₂ → ℝ),
        IsDecoupledParamDAEBVPSol hn J N
          (blockMatrix hn Btilde1 Btilde2 0 0) (blockMatrix hn Ctilde1 Ctilde2 0 0)
          (joinVec hn (d1, 0)) T ftilde1 ftilde2 mu1 mu2 u1 u2 ∧
        (∀ (nu1 : Fin n₁ → ℝ) (nu2 : Fin n₂ → ℝ)
            (v1 : ℝ → Fin n₁ → ℝ) (v2 : ℝ → Fin n₂ → ℝ),
            IsDecoupledParamDAEBVPSol hn J N
              (blockMatrix hn Btilde1 Btilde2 0 0) (blockMatrix hn Ctilde1 Ctilde2 0 0)
              (joinVec hn (d1, 0)) T ftilde1 ftilde2 nu1 nu2 v1 v2 →
            nu1 = mu1 ∧ nu2 = mu2 ∧
              (∀ t ∈ Set.Icc 0 T, v1 t = u1 t) ∧ (∀ t ∈ Set.Icc 0 T, v2 t = u2 t))) ↔
      IsUnit (paramCharMatrix J T Btilde1 Ctilde1) ∧ n₂ = 0 := by
  let Btilde := blockMatrix hn Btilde1 Btilde2 0 0
  let Ctilde := blockMatrix hn Ctilde1 Ctilde2 0 0
  let d := joinVec hn (d1, 0)
  constructor
  · rintro ⟨mu1, mu2, u1, u2, hsol, huniq⟩
    have hn2 : n₂ = 0 := by
      by_contra hne
      obtain ⟨v, hv_ne, hv_ker⟩ :=
        exists_ne_zero_mulVec_eq_zero_of_isNilpotent (Nat.pos_of_ne_zero hne) hN
      have hsol_unpack := hsol
      rw [isDecoupledParamDAEBVPSol_block_iff hn hT J N hN Btilde1 Ctilde1 Btilde2 Ctilde2 d1
        hf1 hf2] at hsol_unpack
      rcases hsol_unpack with ⟨_, _, hic, halg⟩
      have hic' : N *ᵥ ((mu2 + v) + ∑ i ∈ Finset.range (nilpotencyIndex N),
          (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) = 0 := by
        rw [add_right_comm, Matrix.mulVec_add, hic, hv_ker, add_zero]
      have hsol' : IsDecoupledParamDAEBVPSol hn J N Btilde Ctilde d T ftilde1 ftilde2
          mu1 (mu2 + v) (diffPartSol J ftilde1 mu1) (algPartSol N T ftilde2 (mu2 + v)) := by
        rw [isDecoupledParamDAEBVPSol_block_iff hn hT J N hN Btilde1 Ctilde1 Btilde2 Ctilde2 d1
          hf1 hf2]
        exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, hic', halg⟩
      have hmu2_eq := (huniq mu1 (mu2 + v) (diffPartSol J ftilde1 mu1)
        (algPartSol N T ftilde2 (mu2 + v)) hsol').2.1
      have hv0 : v = 0 := by
        calc
          v = (mu2 + v) - mu2 := (add_sub_cancel_left mu2 v).symm
          _ = mu2 - mu2 := by rw [hmu2_eq]
          _ = 0 := sub_self mu2
      exact hv_ne hv0
    refine ⟨?_, hn2⟩
    rw [← existsUnique_normalized_decoupledParamDAEBVPSol_iff hn hT J N hN
      Btilde1 Ctilde1 Btilde2 Ctilde2 d1 hf1 hf2]
    subst hn2
    refine ⟨mu1, mu2, u1, u2, ⟨hsol, Subsingleton.elim _ _⟩, fun nu1 nu2 v1 v2 hsol_v _ ↦
      huniq nu1 nu2 v1 v2 hsol_v⟩
  · rintro ⟨hD, hn2⟩
    obtain ⟨mu1, mu2, u1, u2, ⟨hsol, _⟩, huniq⟩ :=
      (existsUnique_normalized_decoupledParamDAEBVPSol_iff hn hT J N hN
        Btilde1 Ctilde1 Btilde2 Ctilde2 d1 hf1 hf2).2 hD
    subst hn2
    exact ⟨mu1, mu2, u1, u2, hsol, fun nu1 nu2 v1 v2 hsol_v ↦
      huniq nu1 nu2 v1 v2 hsol_v (Subsingleton.elim _ _)⟩

/-- Counterexample refuting the literal statement of Theorem `th1` (`\eqref{difeq}`--
`\eqref{BC_trans}`): for the regular `2 × 2` index-1 pair `E = \mathrm{diag}(1, 0)`,
`A = \mathrm{diag}(0, 1)` (`P = Q = I_2`, `n₁ = n₂ = ν = 1`), `B̃ = \mathrm{diag}(1, 0)`
(`B̃₁ = I_1`, `B̃₂ = 0`), `C̃ = 0`, `d = 0`, `f = 0`, `T = 1`, the characteristic matrix
`\tilde{D} = I_1` is invertible, yet:
1. `(0, 0, 0, 0)` and `(0, 1, 0, -1)` are two distinct solutions of `IsDecoupledParamDAEBVPSol`
   (refuting uniqueness when `n₂ > 0` without the normalization `\tilde{u}_2(0) = 0`), and
2. the second solution `(0, 1, 0, -1)` violates `\eqref{mu2}` (`\tilde{\mu}_2 = 1 ≠ 0`), refuting
   necessity of `\eqref{mu2}`. -/
theorem theorem_th1_literal_counterexample :
    ∃ (n₁ n₂ n : ℕ) (hn : n₁ + n₂ = n) (T : ℝ)
      (E A P Q : Matrix (Fin n) (Fin n) ℝ)
      (J : Matrix (Fin n₁) (Fin n₁) ℝ) (N : Matrix (Fin n₂) (Fin n₂) ℝ)
      (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
      (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
      (d1 : Fin n₁ → ℝ) (f : ℝ → Fin n → ℝ),
      0 < T ∧ IsRegularPencil E A ∧ IsUnit P ∧ IsUnit Q ∧ IsNilpotent N ∧
        P * E * Q = blockMatrix hn 1 0 0 N ∧
        P * A * Q = blockMatrix hn J 0 0 1 ∧
        ContDiffOn ℝ (nilpotencyIndex N) f (Set.Icc 0 T) ∧
        IsUnit (paramCharMatrix J T Btilde1 Ctilde1) ∧
        ∃ (mu1 : Fin n₁ → ℝ) (mu2a mu2b : Fin n₂ → ℝ)
          (u1 : ℝ → Fin n₁ → ℝ) (u2a u2b : ℝ → Fin n₂ → ℝ),
          IsDecoupledParamDAEBVPSol hn J N
            (blockMatrix hn Btilde1 Btilde2 0 0) (blockMatrix hn Ctilde1 Ctilde2 0 0)
            (joinVec hn (d1, 0)) T
            (fun t ↦ (splitVec hn (P *ᵥ f t)).1) (fun t ↦ (splitVec hn (P *ᵥ f t)).2)
            mu1 mu2a u1 u2a ∧
          IsDecoupledParamDAEBVPSol hn J N
            (blockMatrix hn Btilde1 Btilde2 0 0) (blockMatrix hn Ctilde1 Ctilde2 0 0)
            (joinVec hn (d1, 0)) T
            (fun t ↦ (splitVec hn (P *ᵥ f t)).1) (fun t ↦ (splitVec hn (P *ᵥ f t)).2)
            mu1 mu2b u1 u2b ∧
          mu2a ≠ mu2b ∧
          mu2b ≠ -∑ i ∈ Finset.range (nilpotencyIndex N),
            (N ^ i) *ᵥ iteratedDerivWithin i
              (fun t ↦ (splitVec hn (P *ᵥ f t)).2) (Set.Icc 0 T) 0 := by
  have hn : 1 + 1 = 2 := rfl
  let E : Matrix (Fin 2) (Fin 2) ℝ := blockMatrix hn 1 0 0 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := blockMatrix hn 0 0 0 1
  have hP : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ) := isUnit_one
  have hN : IsNilpotent (0 : Matrix (Fin 1) (Fin 1) ℝ) := IsNilpotent.zero
  have hPEQ : (1 : Matrix (Fin 2) (Fin 2) ℝ) * E * 1 = blockMatrix hn 1 0 0 0 := by
    simp [E]
  have hPAQ : (1 : Matrix (Fin 2) (Fin 2) ℝ) * A * 1 = blockMatrix hn 0 0 0 1 := by
    simp [A]
  have hreg : IsRegularPencil E A := isRegularPencil_of_weierstrass hn hP hP hN hPEQ hPAQ
  have hD : IsUnit (paramCharMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 0) := by
    rw [paramCharMatrix_def]
    simp
  refine ⟨1, 1, 2, hn, 1, E, A, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0,
    one_pos, hreg, hP, hP, hN, hPEQ, hPAQ, contDiffOn_const, hD, ?_⟩
  refine ⟨0, 0, fun _ ↦ 1, 0, 0, fun _ _ ↦ -1, ?_, ?_, ?_, ?_⟩
  · refine ⟨contDiffOn_const, contDiffOn_const, fun t _ ↦ by ext i; simp, rfl,
      fun t _ ↦ by ext i; simp, by ext i; simp, by ext i; simp⟩
  · refine ⟨contDiffOn_const, contDiffOn_const, fun t _ ↦ by ext i; simp, rfl,
      fun t _ ↦ by ext i; simp, by ext i; simp, ?_⟩
    ext i
    simp [blockMatrix_mulVec_joinVec]
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · have hrhs : (-∑ i ∈ Finset.range (nilpotencyIndex (0 : Matrix (Fin 1) (Fin 1) ℝ)),
        ((0 : Matrix (Fin 1) (Fin 1) ℝ) ^ i) *ᵥ iteratedDerivWithin i
          (fun t ↦ (splitVec hn ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (0 : ℝ → Fin 2 → ℝ) t)).2)
          (Set.Icc 0 1) 0) = (0 : Fin 1 → ℝ) := by
      ext i
      simp
    rw [hrhs]
    intro h
    have h0 := congrFun h 0
    simp at h0

end ParameterizedSolvability

/-! ### Main Unlabelled Solvability Theorem for the Original DAE BVP -/

section OriginalBVP

/-- Explicit solution `x(t) = Q (\tilde{\mu} + \tilde{u}(t))` of the original DAE boundary value
problem `\eqref{dae}`, `\eqref{BC}` under block boundary conditions `\eqref{BC0}` and invertible
characteristic matrix `\tilde{D}`. -/
@[expose]
noncomputable def daeBVPSol {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (P Q : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
    (d1 : Fin n₁ → ℝ) (T : ℝ) (f : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  let ftilde1 : ℝ → Fin n₁ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).1
  let ftilde2 : ℝ → Fin n₂ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).2
  let mu1 : Fin n₁ → ℝ :=
    decoupledParamMu1 J N T Btilde1 Ctilde1 Btilde2 Ctilde2 d1 ftilde1 ftilde2
  Q *ᵥ joinVec hn
    (mu1 + diffPartSol J ftilde1 mu1 t,
     -∑ i ∈ Finset.range (nilpotencyIndex N),
       (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) t)

private lemma daeBVPSol_eq_lift {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (P Q : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ)
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
    (d1 : Fin n₁ → ℝ) (T : ℝ) (f : ℝ → Fin n → ℝ) (t : ℝ) :
    daeBVPSol hn P Q J N Btilde1 Ctilde1 Btilde2 Ctilde2 d1 T f t =
      (Q *ᵥ joinVec hn
        (decoupledParamMu1 J N T Btilde1 Ctilde1 Btilde2 Ctilde2 d1
          (fun s ↦ (splitVec hn (P *ᵥ f s)).1) (fun s ↦ (splitVec hn (P *ᵥ f s)).2),
         decoupledParamMu2 N T (fun s ↦ (splitVec hn (P *ᵥ f s)).2))) +
      (Q *ᵥ joinVec hn
        (decoupledParamU1 J N T Btilde1 Ctilde1 Btilde2 Ctilde2 d1
          (fun s ↦ (splitVec hn (P *ᵥ f s)).1) (fun s ↦ (splitVec hn (P *ᵥ f s)).2) t,
         decoupledParamU2 N T (fun s ↦ (splitVec hn (P *ᵥ f s)).2) t)) := by
  dsimp only [daeBVPSol]
  rw [← Matrix.mulVec_add, ← map_add]
  refine congrArg (fun p ↦ Q *ᵥ joinVec hn p) (Prod.ext rfl ?_)
  dsimp only [decoupledParamU2]
  exact (add_algPartSol N T _ _ t).symm

private lemma exists_decoupled_of_isDAEBVPSol {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {E A B C P Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    {J : Matrix (Fin n₁) (Fin n₁) ℝ} {N : Matrix (Fin n₂) (Fin n₂) ℝ}
    {T : ℝ} {f y : ℝ → Fin n → ℝ} (hQ : IsUnit Q)
    (hPEQ : P * E * Q = blockMatrix hn 1 0 0 N)
    (hPAQ : P * A * Q = blockMatrix hn J 0 0 1)
    (hy : IsDAEBVPSol E A B C d T f y) :
    ∃ (nu1 : Fin n₁ → ℝ) (nu2 : Fin n₂ → ℝ)
      (v1 : ℝ → Fin n₁ → ℝ) (v2 : ℝ → Fin n₂ → ℝ),
      IsDecoupledParamDAEBVPSol hn J N (B * Q) (C * Q) d T
        (fun s ↦ (splitVec hn (P *ᵥ f s)).1) (fun s ↦ (splitVec hn (P *ᵥ f s)).2)
        nu1 nu2 v1 v2 ∧
      (∀ t : ℝ, y t = Q *ᵥ joinVec hn (nu1 + v1 t, nu2 + v2 t)) := by
  obtain ⟨nu, v, hv_param, hy_eq⟩ := isDAEBVPSol_iff_exists_isParamDAEBVPSol.1 hy
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
  refine ⟨(splitVec hn (Q⁻¹ *ᵥ nu)).1, (splitVec hn (Q⁻¹ *ᵥ nu)).2,
    fun s ↦ (splitVec hn (Q⁻¹ *ᵥ v s)).1, fun s ↦ (splitVec hn (Q⁻¹ *ᵥ v s)).2,
    isDecoupledParamDAEBVPSol_of_isParamDAEBVPSol hQ hPEQ hPAQ hv_param, fun t ↦ ?_⟩
  have hpair :
      ((splitVec hn (Q⁻¹ *ᵥ nu)).1 + (splitVec hn (Q⁻¹ *ᵥ v t)).1,
       (splitVec hn (Q⁻¹ *ᵥ nu)).2 + (splitVec hn (Q⁻¹ *ᵥ v t)).2) =
      splitVec hn (Q⁻¹ *ᵥ nu) + splitVec hn (Q⁻¹ *ᵥ v t) := rfl
  rw [hpair, map_add (joinVec hn), Matrix.mulVec_add,
    joinVec_splitVec, joinVec_splitVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hQQinv, Matrix.one_mulVec, Matrix.one_mulVec, hy_eq t]

/-- Main Theorem (Section 2, unlabelled theorem): if `(E, A)` is transformed by invertible `P, Q`
to Weierstrass canonical form `(diag(I_{n₁}, N), diag(J, I_{n₂}))` with `N` nilpotent of index `ν`,
`B Q = [[B̃₁, B̃₂], [0, 0]]`, `C Q = [[C̃₁, C̃₂], [0, 0]]`, `d = (d₁, 0)^T`, `f ∈ C^ν([0, T], ℝ^n)`,
and `\tilde{D} = \tilde{B}_1 + \tilde{C}_1 + \tilde{C}_1 J \int_0^T e^{(T-s)J} ds` is
invertible, then `IsDAEBVPSol E A B C d T f` has a unique solution on `[0, T]`, given explicitly by
`daeBVPSol` (`x(t) = Q (\tilde{\mu} + \tilde{u}(t))`). -/
theorem existsUnique_isDAEBVPSol_of_isUnit {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {E A B C P Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    {J : Matrix (Fin n₁) (Fin n₁) ℝ} {N : Matrix (Fin n₂) (Fin n₂) ℝ}
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
    (d1 : Fin n₁ → ℝ) {T : ℝ} (hT : 0 < T) {f : ℝ → Fin n → ℝ}
    (hP : IsUnit P) (hQ : IsUnit Q) (hN : IsNilpotent N)
    (hPEQ : P * E * Q = blockMatrix hn 1 0 0 N)
    (hPAQ : P * A * Q = blockMatrix hn J 0 0 1)
    (hBQ : B * Q = blockMatrix hn Btilde1 Btilde2 0 0)
    (hCQ : C * Q = blockMatrix hn Ctilde1 Ctilde2 0 0)
    (hd : d = joinVec hn (d1, 0))
    (hf : ContDiffOn ℝ (nilpotencyIndex N) f (Set.Icc 0 T))
    (hD : IsUnit (paramCharMatrix J T Btilde1 Ctilde1)) :
    IsDAEBVPSol E A B C d T f
        (daeBVPSol hn P Q J N Btilde1 Ctilde1 Btilde2 Ctilde2 d1 T f) ∧
      ∀ y : ℝ → Fin n → ℝ, IsDAEBVPSol E A B C d T f y →
        ∀ t ∈ Set.Icc 0 T,
          y t = daeBVPSol hn P Q J N Btilde1 Ctilde1 Btilde2 Ctilde2 d1 T f t := by
  have hf1 : ContinuousOn (fun s ↦ (splitVec hn (P *ᵥ f s)).1) (Set.Icc 0 T) :=
    continuousOn_fst_split hn P hf.continuousOn
  have hf2 : ContDiffOn ℝ (nilpotencyIndex N) (fun s ↦ (splitVec hn (P *ᵥ f s)).2)
      (Set.Icc 0 T) :=
    contDiffOn_snd_split hn P hf
  let ftilde1 : ℝ → Fin n₁ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).1
  let ftilde2 : ℝ → Fin n₂ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).2
  let mu1 := decoupledParamMu1 J N T Btilde1 Ctilde1 Btilde2 Ctilde2 d1 ftilde1 ftilde2
  let mu2 := decoupledParamMu2 N T ftilde2
  let u1 := decoupledParamU1 J N T Btilde1 Ctilde1 Btilde2 Ctilde2 d1 ftilde1 ftilde2
  let u2 := decoupledParamU2 N T ftilde2
  have hD_det : IsUnit (paramCharMatrix J T Btilde1 Ctilde1).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hD
  have hDDinv :
      paramCharMatrix J T Btilde1 Ctilde1 * (paramCharMatrix J T Btilde1 Ctilde1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hD_det
  have hDinvD :
      (paramCharMatrix J T Btilde1 Ctilde1)⁻¹ * paramCharMatrix J T Btilde1 Ctilde1 = 1 :=
    Matrix.nonsing_inv_mul _ hD_det
  have halgStar : paramCharMatrix J T Btilde1 Ctilde1 *ᵥ mu1 =
      paramCharRHS J N T Btilde2 Ctilde1 Ctilde2 d1 ftilde1 ftilde2 := by
    change paramCharMatrix J T Btilde1 Ctilde1 *ᵥ
        ((paramCharMatrix J T Btilde1 Ctilde1)⁻¹ *ᵥ
          paramCharRHS J N T Btilde2 Ctilde1 Ctilde2 d1 ftilde1 ftilde2) =
      paramCharRHS J N T Btilde2 Ctilde1 Ctilde2 d1 ftilde1 ftilde2
    rw [Matrix.mulVec_mulVec, hDDinv, Matrix.one_mulVec]
  have hicStar : N *ᵥ (mu2 + ∑ i ∈ Finset.range (nilpotencyIndex N),
      (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) = 0 := by
    have h0 : mu2 + ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0 = 0 := by
      simp only [mu2, decoupledParamMu2, neg_add_cancel]
    rw [h0, Matrix.mulVec_zero]
  have hdec : IsDecoupledParamDAEBVPSol hn J N (B * Q) (C * Q) d T ftilde1 ftilde2
      mu1 mu2 u1 u2 := by
    rw [hBQ, hCQ, hd,
      isDecoupledParamDAEBVPSol_block_iff hn hT J N hN Btilde1 Ctilde1 Btilde2 Ctilde2 d1 hf1 hf2]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, hicStar, halgStar⟩
  have hparam : IsParamDAEBVPSol E A B C d T f
      (Q *ᵥ joinVec hn (mu1, mu2)) (fun t ↦ Q *ᵥ joinVec hn (u1 t, u2 t)) :=
    isParamDAEBVPSol_of_isDecoupledParamDAEBVPSol hP hPEQ hPAQ hdec
  have horig : IsDAEBVPSol E A B C d T f
      (fun t ↦ Q *ᵥ joinVec hn (mu1, mu2) + Q *ᵥ joinVec hn (u1 t, u2 t)) :=
    isDAEBVPSol_of_isParamDAEBVPSol hparam
  have hex_eq :
      (fun t ↦ Q *ᵥ joinVec hn (mu1, mu2) + Q *ᵥ joinVec hn (u1 t, u2 t)) =
        daeBVPSol hn P Q J N Btilde1 Ctilde1 Btilde2 Ctilde2 d1 T f :=
    funext fun t ↦ (daeBVPSol_eq_lift hn P Q J N Btilde1 Ctilde1 Btilde2 Ctilde2 d1 T f t).symm
  rw [hex_eq] at horig
  refine ⟨horig, fun y hy t ht ↦ ?_⟩
  obtain ⟨nu1, nu2, v1, v2, hdec_y, hy_eq⟩ :=
    exists_decoupled_of_isDAEBVPSol hn hQ hPEQ hPAQ hy
  rw [hBQ, hCQ, hd,
    isDecoupledParamDAEBVPSol_block_iff hn hT J N hN Btilde1 Ctilde1 Btilde2 Ctilde2 d1 hf1 hf2]
    at hdec_y
  rcases hdec_y with ⟨hv1, hv2, _, halg_y⟩
  have hnu1_eq :
      nu1 = decoupledParamMu1 J N T Btilde1 Ctilde1 Btilde2 Ctilde2 d1 ftilde1 ftilde2 := by
    calc
      nu1 = 1 *ᵥ nu1 := (Matrix.one_mulVec nu1).symm
      _ = ((paramCharMatrix J T Btilde1 Ctilde1)⁻¹ *
            paramCharMatrix J T Btilde1 Ctilde1) *ᵥ nu1 := by rw [hDinvD]
      _ = (paramCharMatrix J T Btilde1 Ctilde1)⁻¹ *ᵥ
            (paramCharMatrix J T Btilde1 Ctilde1 *ᵥ nu1) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = decoupledParamMu1 J N T Btilde1 Ctilde1 Btilde2 Ctilde2 d1 ftilde1 ftilde2 := by
        rw [halg_y]; rfl
  rw [hy_eq t, daeBVPSol]
  refine congrArg (fun p ↦ Q *ᵥ joinVec hn p) (Prod.ext ?_ ?_)
  · rw [hv1 t ht, hnu1_eq]
  · rw [hv2 t ht, add_algPartSol]

/-- Full `↔` characterization of unique solvability of the original DAE boundary value problem
`IsDAEBVPSol E A B C d T f` under `\eqref{BC0}`: a unique `C^1([0, T], ℝ^n)` solution exists if
and only if `IsUnit (paramCharMatrix J T Btilde1 Ctilde1)`. -/
theorem existsUnique_isDAEBVPSol_iff_isUnit {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {E A B C P Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    {J : Matrix (Fin n₁) (Fin n₁) ℝ} {N : Matrix (Fin n₂) (Fin n₂) ℝ}
    (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
    (d1 : Fin n₁ → ℝ) {T : ℝ} (hT : 0 < T) {f : ℝ → Fin n → ℝ}
    (hP : IsUnit P) (hQ : IsUnit Q) (hN : IsNilpotent N)
    (hPEQ : P * E * Q = blockMatrix hn 1 0 0 N)
    (hPAQ : P * A * Q = blockMatrix hn J 0 0 1)
    (hBQ : B * Q = blockMatrix hn Btilde1 Btilde2 0 0)
    (hCQ : C * Q = blockMatrix hn Ctilde1 Ctilde2 0 0)
    (hd : d = joinVec hn (d1, 0))
    (hf : ContDiffOn ℝ (nilpotencyIndex N) f (Set.Icc 0 T)) :
    (∃ x : ℝ → Fin n → ℝ, IsDAEBVPSol E A B C d T f x ∧
        ∀ y : ℝ → Fin n → ℝ, IsDAEBVPSol E A B C d T f y → ∀ t ∈ Set.Icc 0 T, y t = x t) ↔
      IsUnit (paramCharMatrix J T Btilde1 Ctilde1) := by
  constructor
  · rintro ⟨x, hx, huniq⟩
    by_contra hnot_unit
    have hdet0 : (paramCharMatrix J T Btilde1 Ctilde1).det = 0 := by
      by_contra hne
      exact hnot_unit ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hne))
    obtain ⟨w, hw_ne, hw_ker⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := paramCharMatrix J T Btilde1 Ctilde1)).2 hdet0
    have hf1 := continuousOn_fst_split hn P hf.continuousOn
    have hf2 := contDiffOn_snd_split hn P hf
    let ftilde1 : ℝ → Fin n₁ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).1
    let ftilde2 : ℝ → Fin n₂ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).2
    obtain ⟨mu1, mu2, u1, u2, hdec, hx_eq⟩ :=
      exists_decoupled_of_isDAEBVPSol hn hQ hPEQ hPAQ hx
    have hQinvQ : Q⁻¹ * Q = 1 :=
      Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).1 hQ)
    rw [hBQ, hCQ, hd,
      isDecoupledParamDAEBVPSol_block_iff hn hT J N hN Btilde1 Ctilde1 Btilde2 Ctilde2 d1 hf1 hf2]
      at hdec
    rcases hdec with ⟨hu1, hu2, hic, halg⟩
    have halg' : paramCharMatrix J T Btilde1 Ctilde1 *ᵥ (mu1 + w) =
        paramCharRHS J N T Btilde2 Ctilde1 Ctilde2 d1 ftilde1 ftilde2 := by
      rw [Matrix.mulVec_add, halg, hw_ker, add_zero]
    have hdec' : IsDecoupledParamDAEBVPSol hn J N
        (blockMatrix hn Btilde1 Btilde2 0 0) (blockMatrix hn Ctilde1 Ctilde2 0 0)
        (joinVec hn (d1, 0)) T ftilde1 ftilde2
        (mu1 + w) mu2 (diffPartSol J ftilde1 (mu1 + w)) (algPartSol N T ftilde2 mu2) := by
      rw [isDecoupledParamDAEBVPSol_block_iff hn hT J N hN Btilde1 Ctilde1 Btilde2 Ctilde2 d1
        hf1 hf2]
      exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, hic, halg'⟩
    rw [← hBQ, ← hCQ, ← hd] at hdec'
    have hy_param := isParamDAEBVPSol_of_isDecoupledParamDAEBVPSol hP hPEQ hPAQ hdec'
    have hy : IsDAEBVPSol E A B C d T f
        (fun s ↦ Q *ᵥ joinVec hn (mu1 + w, mu2) +
          Q *ᵥ joinVec hn (diffPartSol J ftilde1 (mu1 + w) s, algPartSol N T ftilde2 mu2 s)) :=
      isDAEBVPSol_of_isParamDAEBVPSol hy_param
    have hy0 := huniq _ hy 0 (left_mem_Icc.2 hT.le)
    have hx0 : x 0 = Q *ᵥ joinVec hn (mu1, mu2 + algPartSol N T ftilde2 mu2 0) := by
      rw [hx_eq 0, hu1 0 (left_mem_Icc.2 hT.le), diffPartSol_zero, add_zero,
        hu2 0 (left_mem_Icc.2 hT.le)]
    have hy0_simp :
        Q *ᵥ joinVec hn (mu1 + w, mu2) +
          Q *ᵥ joinVec hn (diffPartSol J ftilde1 (mu1 + w) 0, algPartSol N T ftilde2 mu2 0) =
        Q *ᵥ joinVec hn (mu1 + w, mu2 + algPartSol N T ftilde2 mu2 0) := by
      rw [← Matrix.mulVec_add, ← map_add]
      refine congrArg (fun p ↦ Q *ᵥ joinVec hn p) (Prod.ext ?_ rfl)
      rw [Prod.fst_add, diffPartSol_zero, add_zero]
    rw [hx0, hy0_simp] at hy0
    have hsplit_eq : mu1 + w = mu1 := by
      have hsp := congrArg (fun z ↦ (splitVec hn (Q⁻¹ *ᵥ z)).1) hy0
      simp only [Matrix.mulVec_mulVec, hQinvQ, Matrix.one_mulVec, splitVec_joinVec] at hsp
      exact hsp
    have hw0 : w = 0 := by
      calc
        w = (mu1 + w) - mu1 := (add_sub_cancel_left mu1 w).symm
        _ = mu1 - mu1 := by rw [hsplit_eq]
        _ = 0 := sub_self mu1
    exact hw_ne hw0
  · intro hD
    obtain ⟨hsol, huniq⟩ := existsUnique_isDAEBVPSol_of_isUnit hn
      Btilde1 Ctilde1 Btilde2 Ctilde2 d1 hT hP hQ hN hPEQ hPAQ hBQ hCQ hd hf hD
    exact ⟨_, hsol, huniq⟩

/-- Direct regular-pencil entry point: every regular matrix pair `(E, A)` admits invertible
Weierstrass transformations `(P, Q)` to `(diag(I_{n₁}, N), diag(J, I_{n₂}))` with `N` nilpotent of
index `ν`, and for any boundary matrices `B, C` and right-hand side `d = (d₁, 0)^T` satisfying
`\eqref{BC0}` and `f ∈ C^ν([0, T], ℝ^n)`, `IsDAEBVPSol E A B C d T f` has a unique solution on
`[0, T]` if and only if `IsUnit (paramCharMatrix J T Btilde1 Ctilde1)`. -/
theorem existsUnique_isDAEBVPSol_of_isRegularPencil {n : ℕ}
    (E A : Matrix (Fin n) (Fin n) ℝ) (hreg : IsRegularPencil E A) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + n₂ = n) (P Q : Matrix (Fin n) (Fin n) ℝ)
      (J : Matrix (Fin n₁) (Fin n₁) ℝ) (N : Matrix (Fin n₂) (Fin n₂) ℝ),
      IsUnit P ∧ IsUnit Q ∧ IsNilpotent N ∧
        P * E * Q = blockMatrix hn 1 0 0 N ∧
        P * A * Q = blockMatrix hn J 0 0 1 ∧
        ∀ (B C : Matrix (Fin n) (Fin n) ℝ)
          (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
          (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
          (d1 : Fin n₁ → ℝ) {T : ℝ}, 0 < T →
          B * Q = blockMatrix hn Btilde1 Btilde2 0 0 →
          C * Q = blockMatrix hn Ctilde1 Ctilde2 0 0 →
          ∀ {f : ℝ → Fin n → ℝ},
            ContDiffOn ℝ (nilpotencyIndex N) f (Set.Icc 0 T) →
            ((∃ x : ℝ → Fin n → ℝ,
                IsDAEBVPSol E A B C (joinVec hn (d1, 0)) T f x ∧
                ∀ y : ℝ → Fin n → ℝ,
                  IsDAEBVPSol E A B C (joinVec hn (d1, 0)) T f y →
                  ∀ t ∈ Set.Icc 0 T, y t = x t) ↔
              IsUnit (paramCharMatrix J T Btilde1 Ctilde1)) := by
  obtain ⟨n₁, n₂, hn, P, Q, J, N, hP, hQ, hN, hPEQ, hPAQ⟩ :=
    exists_weierstrass_of_isRegularPencil hreg
  refine ⟨n₁, n₂, hn, P, Q, J, N, hP, hQ, hN, hPEQ, hPAQ,
    fun B C Btilde1 Ctilde1 Btilde2 Ctilde2 d1 T hT hBQ hCQ f hf ↦
      existsUnique_isDAEBVPSol_iff_isUnit hn Btilde1 Ctilde1 Btilde2 Ctilde2 d1
        hT hP hQ hN hPEQ hPAQ hBQ hCQ rfl hf⟩

end OriginalBVP

/-! ### Initial Value Problem (`B = I_n`, `C = 0`, Remark 1) and Purely Algebraic Case (`E = 0`) -/

section RemarksAndErrata

/-- Explicit solution formula for the DAE initial value problem `E x'(t) = A x(t) + f(t)`,
`x(0) = d` when the consistency condition `(Q⁻¹ d)₂ = -\sum_{i=0}^{ν-1} N^i \tilde{f}_2^{(i)}(0)`
holds. -/
@[expose]
noncomputable def daeIVPSol {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (P Q : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (d : Fin n → ℝ) (T : ℝ)
    (f : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  let ftilde1 : ℝ → Fin n₁ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).1
  let ftilde2 : ℝ → Fin n₂ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).2
  let dtilde1 : Fin n₁ → ℝ := (splitVec hn (Q⁻¹ *ᵥ d)).1
  Q *ᵥ joinVec hn
    (dtilde1 + diffPartSol J ftilde1 dtilde1 t,
     -∑ i ∈ Finset.range (nilpotencyIndex N),
       (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) t)

private lemma ivp_cons_of_sol {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {E A P Q : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin n₁) (Fin n₁) ℝ} {N : Matrix (Fin n₂) (Fin n₂) ℝ}
    {d : Fin n → ℝ} {T : ℝ} (hT : 0 < T) {f x : ℝ → Fin n → ℝ}
    (hQ : IsUnit Q) (hN : IsNilpotent N)
    (hPEQ : P * E * Q = blockMatrix hn 1 0 0 N)
    (hPAQ : P * A * Q = blockMatrix hn J 0 0 1)
    (hf : ContDiffOn ℝ (nilpotencyIndex N) f (Set.Icc 0 T))
    (hx : IsDAEBVPSol E A 1 0 d T f x) :
    (splitVec hn (Q⁻¹ *ᵥ d)).2 =
      -∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i
          (fun s ↦ (splitVec hn (P *ᵥ f s)).2) (Set.Icc 0 T) 0 := by
  have hf1 := continuousOn_fst_split hn P hf.continuousOn
  have hf2 := contDiffOn_snd_split hn P hf
  let ftilde2 : ℝ → Fin n₂ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).2
  have hQinvQ : Q⁻¹ * Q = 1 :=
    Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).1 hQ)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := left_mem_Icc.2 hT.le
  obtain ⟨mu1, mu2, u1, u2, hdec, hx_eq⟩ :=
    exists_decoupled_of_isDAEBVPSol hn hQ hPEQ hPAQ hx
  have hu1 : u1 0 = 0 :=
    ((isDiffPartIVPSol_iff hT J hf1 mu1).1 ⟨hdec.1, hdec.2.2.1, hdec.2.2.2.1⟩) 0 h0_mem ▸
      diffPartSol_zero J _ mu1
  have hu2 : u2 0 = algPartSol N T ftilde2 mu2 0 :=
    ((isAlgPartODESol_iff hT N hN hf2 mu2).1 ⟨hdec.2.1, hdec.2.2.2.2.1⟩) 0 h0_mem
  have hx0 : x 0 = d := by simpa using hx.2.2
  have hQ0 : Q *ᵥ joinVec hn (mu1, mu2 + algPartSol N T ftilde2 mu2 0) = d := by
    rw [← hx0, hx_eq 0, hu1, add_zero, hu2]
  have hsp0 := congrArg (fun z ↦ (splitVec hn (Q⁻¹ *ᵥ z)).2) hQ0
  simp only [Matrix.mulVec_mulVec, hQinvQ, Matrix.one_mulVec, splitVec_joinVec,
    add_algPartSol] at hsp0
  exact hsp0.symm

/-- Existence and uniqueness equivalence for the DAE initial value problem `E x'(t) = A x(t) +
f(t)`, `x(0) = d`: a solution exists on `[0, T]` (and is then unique on `[0, T]`, given by
`daeIVPSol`) if and only if
`(Q⁻¹ d)₂ = -\sum_{i=0}^{ν-1} N^i \tilde{f}_2^{(i)}(0)`. -/
theorem existsUnique_isDAEIVPSol_iff {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {E A P Q : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin n₁) (Fin n₁) ℝ} {N : Matrix (Fin n₂) (Fin n₂) ℝ}
    (d : Fin n → ℝ) {T : ℝ} (hT : 0 < T) {f : ℝ → Fin n → ℝ}
    (hP : IsUnit P) (hQ : IsUnit Q) (hN : IsNilpotent N)
    (hPEQ : P * E * Q = blockMatrix hn 1 0 0 N)
    (hPAQ : P * A * Q = blockMatrix hn J 0 0 1)
    (hf : ContDiffOn ℝ (nilpotencyIndex N) f (Set.Icc 0 T)) :
    (∃ x : ℝ → Fin n → ℝ, IsDAEBVPSol E A 1 0 d T f x ∧
        ∀ y : ℝ → Fin n → ℝ, IsDAEBVPSol E A 1 0 d T f y → ∀ t ∈ Set.Icc 0 T, y t = x t) ↔
      (splitVec hn (Q⁻¹ *ᵥ d)).2 =
        -∑ i ∈ Finset.range (nilpotencyIndex N),
          (N ^ i) *ᵥ
            iteratedDerivWithin i (fun s ↦ (splitVec hn (P *ᵥ f s)).2) (Set.Icc 0 T) 0 := by
  constructor
  · rintro ⟨x, hx, _⟩
    exact ivp_cons_of_sol hn hT hQ hN hPEQ hPAQ hf hx
  · intro hcons
    have hf1 := continuousOn_fst_split hn P hf.continuousOn
    have hf2 := contDiffOn_snd_split hn P hf
    let ftilde1 : ℝ → Fin n₁ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).1
    let ftilde2 : ℝ → Fin n₂ → ℝ := fun s ↦ (splitVec hn (P *ᵥ f s)).2
    have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
    have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
    have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_det
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := left_mem_Icc.2 hT.le
    let dtilde1 : Fin n₁ → ℝ := (splitVec hn (Q⁻¹ *ᵥ d)).1
    let dtilde2 : Fin n₂ → ℝ := (splitVec hn (Q⁻¹ *ᵥ d)).2
    let u1Star : ℝ → Fin n₁ → ℝ := diffPartSol J ftilde1 dtilde1
    let u2Star : ℝ → Fin n₂ → ℝ := algPartSol N T ftilde2 dtilde2
    have hu1_diff := (isDiffPartIVPSol_iff hT J hf1 dtilde1).2 fun _ _ ↦ rfl
    have hu2_alg := (isAlgPartODESol_iff hT N hN hf2 dtilde2).2 fun _ _ ↦ rfl
    have hic_zero : algPartSol N T ftilde2 dtilde2 0 = 0 :=
      (algPartZero_iff N T ftilde2 dtilde2).2 hcons
    have hNu20 : N *ᵥ u2Star 0 = 0 := by
      change N *ᵥ algPartSol N T ftilde2 dtilde2 0 = 0
      rw [hic_zero, Matrix.mulVec_zero]
    have hbcStar : (1 * Q) *ᵥ joinVec hn (dtilde1 + u1Star 0, dtilde2 + u2Star 0) +
        (0 * Q) *ᵥ joinVec hn (dtilde1 + u1Star T, dtilde2 + u2Star T) = d := by
      change (1 * Q) *ᵥ joinVec hn (dtilde1 + diffPartSol J ftilde1 dtilde1 0,
        dtilde2 + algPartSol N T ftilde2 dtilde2 0) + _ = d
      rw [one_mul, zero_mul, Matrix.zero_mulVec, add_zero, diffPartSol_zero, add_zero,
        hic_zero, add_zero]
      have hsp : joinVec hn (dtilde1, dtilde2) = Q⁻¹ *ᵥ d := joinVec_splitVec hn (Q⁻¹ *ᵥ d)
      rw [hsp, Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
    have hdecStar : IsDecoupledParamDAEBVPSol hn J N (1 * Q) (0 * Q) d T ftilde1 ftilde2
        dtilde1 dtilde2 u1Star u2Star :=
      ⟨hu1_diff.1, hu2_alg.1, hu1_diff.2.1, hu1_diff.2.2, hu2_alg.2, hNu20, hbcStar⟩
    have hparamStar := isParamDAEBVPSol_of_isDecoupledParamDAEBVPSol hP hPEQ hPAQ hdecStar
    have hxStar := isDAEBVPSol_of_isParamDAEBVPSol hparamStar
    have hx_eq :
        (fun t ↦ Q *ᵥ joinVec hn (dtilde1, dtilde2) + Q *ᵥ joinVec hn (u1Star t, u2Star t)) =
          daeIVPSol hn P Q J N d T f := by
      ext t i
      rw [daeIVPSol, ← Matrix.mulVec_add, ← map_add]
      refine congrArg (fun p ↦ (Q *ᵥ joinVec hn p) i) (Prod.ext rfl ?_)
      exact add_algPartSol N T ftilde2 dtilde2 t
    rw [hx_eq] at hxStar
    refine ⟨daeIVPSol hn P Q J N d T f, hxStar, fun y hy t ht ↦ ?_⟩
    obtain ⟨nu1, nu2, v1, v2, hdec_y, hy_eq⟩ :=
      exists_decoupled_of_isDAEBVPSol hn hQ hPEQ hPAQ hy
    have hv1 : ∀ s ∈ Set.Icc 0 T, v1 s = diffPartSol J ftilde1 nu1 s :=
      (isDiffPartIVPSol_iff hT J hf1 nu1).1 ⟨hdec_y.1, hdec_y.2.2.1, hdec_y.2.2.2.1⟩
    have hv2 : ∀ s ∈ Set.Icc 0 T, v2 s = algPartSol N T ftilde2 nu2 s :=
      (isAlgPartODESol_iff hT N hN hf2 nu2).1 ⟨hdec_y.2.1, hdec_y.2.2.2.2.1⟩
    have hy0 : y 0 = d := by simpa using hy.2.2
    have hQ0 : Q *ᵥ joinVec hn (nu1, nu2 + algPartSol N T ftilde2 nu2 0) = d := by
      rw [← hy0, hy_eq 0, hv1 0 h0_mem, diffPartSol_zero, add_zero, hv2 0 h0_mem]
    have hsp1 := congrArg (fun z ↦ (splitVec hn (Q⁻¹ *ᵥ z)).1) hQ0
    simp only [Matrix.mulVec_mulVec, hQinvQ, Matrix.one_mulVec, splitVec_joinVec] at hsp1
    rw [hy_eq t, daeIVPSol]
    refine congrArg (fun p ↦ Q *ᵥ joinVec hn p) (Prod.ext ?_ ?_)
    · rw [hv1 t ht, hsp1]
    · rw [hv2 t ht, add_algPartSol]

/-- Existence equivalence for the DAE initial value problem `E x'(t) = A x(t) + f(t)`,
`x(0) = d`: a `C^1([0, T], ℝ^n)` solution exists if and only if
`(Q⁻¹ d)₂ = -\sum_{i=0}^{ν-1} N^i \tilde{f}_2^{(i)}(0)`. -/
theorem exists_isDAEIVPSol_iff {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {E A P Q : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin n₁) (Fin n₁) ℝ} {N : Matrix (Fin n₂) (Fin n₂) ℝ}
    (d : Fin n → ℝ) {T : ℝ} (hT : 0 < T) {f : ℝ → Fin n → ℝ}
    (hP : IsUnit P) (hQ : IsUnit Q) (hN : IsNilpotent N)
    (hPEQ : P * E * Q = blockMatrix hn 1 0 0 N)
    (hPAQ : P * A * Q = blockMatrix hn J 0 0 1)
    (hf : ContDiffOn ℝ (nilpotencyIndex N) f (Set.Icc 0 T)) :
    (∃ x : ℝ → Fin n → ℝ, IsDAEBVPSol E A 1 0 d T f x) ↔
      (splitVec hn (Q⁻¹ *ᵥ d)).2 =
        -∑ i ∈ Finset.range (nilpotencyIndex N),
          (N ^ i) *ᵥ
            iteratedDerivWithin i (fun s ↦ (splitVec hn (P *ᵥ f s)).2) (Set.Icc 0 T) 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ivp_cons_of_sol hn hT hQ hN hPEQ hPAQ hf hx
  · intro hcons
    obtain ⟨x, hx, _⟩ :=
      (existsUnique_isDAEIVPSol_iff hn d hT hP hQ hN hPEQ hPAQ hf).2 hcons
    exact ⟨x, hx⟩

/-- Counterexample refuting Remark 1 (`\eqref{ivp_ic}`, `B = I_n`, `C = 0`):
1. Taking `P = I_2`, `Q = [[1, 0], [1, 1]]`, `E = diag(1, 0) Q⁻¹`, `A = diag(0, 1) Q⁻¹`,
   `f(t) = (0, 1)^T`, `T = 1`, the vector `d = (1, 1)^T` satisfies Remark 1's literal condition
   `d_2 = \sum_{i=0}^{ν-1} N^i \tilde{f}_2^{(i)}(0)` (`1 = 1`), yet no solution of `IsDAEBVPSol E A
   1 0 d 1 f` exists (because `(Q⁻¹ d)_2 = 0 ≠ -1`).
2. For the same system, `d' = (1, 0)^T` violates Remark 1's literal condition (`0 ≠ 1`), yet a
   unique solution exists (because `(Q⁻¹ d')_2 = -1`).
3. For `E₀ = diag(1, 0)`, `A₀ = diag(0, 1)`, `P₀ = Q₀ = I_2`, `d₀ = 0`, `f₀ = 0`, the pair
   `μ = (0, 1)^T`, `u(t) = (0, -1)^T` solves `IsParamDAEBVPSol E₀ A₀ 1 0 d₀ 1 f₀ μ u` (with
   `x(0) = d₀`), yet `Q₀ μ ≠ d₀`. -/
theorem remark_ivp_literal_counterexample :
    ∃ (n₁ n₂ n : ℕ) (hn : n₁ + n₂ = n) (T : ℝ)
      (E A P Q : Matrix (Fin n) (Fin n) ℝ)
      (J : Matrix (Fin n₁) (Fin n₁) ℝ) (N : Matrix (Fin n₂) (Fin n₂) ℝ)
      (d d' : Fin n → ℝ) (f : ℝ → Fin n → ℝ),
      0 < T ∧ IsRegularPencil E A ∧ IsUnit P ∧ IsUnit Q ∧ IsNilpotent N ∧
        P * E * Q = blockMatrix hn 1 0 0 N ∧
        P * A * Q = blockMatrix hn J 0 0 1 ∧
        ContDiffOn ℝ (nilpotencyIndex N) f (Set.Icc 0 T) ∧
        ((splitVec hn d).2 =
          ∑ i ∈ Finset.range (nilpotencyIndex N),
            (N ^ i) *ᵥ iteratedDerivWithin i
              (fun s ↦ (splitVec hn (P *ᵥ f s)).2) (Set.Icc 0 T) 0) ∧
        (¬ ∃ x : ℝ → Fin n → ℝ, IsDAEBVPSol E A 1 0 d T f x) ∧
        ((splitVec hn d').2 ≠
          ∑ i ∈ Finset.range (nilpotencyIndex N),
            (N ^ i) *ᵥ iteratedDerivWithin i
              (fun s ↦ (splitVec hn (P *ᵥ f s)).2) (Set.Icc 0 T) 0) ∧
        (∃ x : ℝ → Fin n → ℝ, IsDAEBVPSol E A 1 0 d' T f x ∧
          ∀ y : ℝ → Fin n → ℝ, IsDAEBVPSol E A 1 0 d' T f y → ∀ t ∈ Set.Icc 0 T, y t = x t) ∧
        (∃ (E₀ A₀ P₀ Q₀ : Matrix (Fin n) (Fin n) ℝ)
          (J₀ : Matrix (Fin n₁) (Fin n₁) ℝ) (N₀ : Matrix (Fin n₂) (Fin n₂) ℝ)
          (d₀ mu : Fin n → ℝ) (f₀ u : ℝ → Fin n → ℝ),
          IsUnit P₀ ∧ IsUnit Q₀ ∧ IsNilpotent N₀ ∧
            P₀ * E₀ * Q₀ = blockMatrix hn 1 0 0 N₀ ∧
            P₀ * A₀ * Q₀ = blockMatrix hn J₀ 0 0 1 ∧
            IsParamDAEBVPSol E₀ A₀ 1 0 d₀ T f₀ mu u ∧
            Q₀ *ᵥ mu ≠ d₀) := by
  have hn : 1 + 1 = 2 := rfl
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
  let Qinv : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Qinv]
  have hQinvQ : Qinv * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Qinv]
  have hQ : IsUnit Q := ⟨⟨Q, Qinv, hQQinv, hQinvQ⟩, rfl⟩
  have hQ_inv_eq : Q⁻¹ = Qinv := Matrix.inv_eq_right_inv hQQinv
  have hP : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ) := isUnit_one
  have hN : IsNilpotent (0 : Matrix (Fin 1) (Fin 1) ℝ) := IsNilpotent.zero
  let E : Matrix (Fin 2) (Fin 2) ℝ := blockMatrix hn 1 0 0 0 * Qinv
  let A : Matrix (Fin 2) (Fin 2) ℝ := blockMatrix hn 0 0 0 1 * Qinv
  have hPEQ : (1 : Matrix (Fin 2) (Fin 2) ℝ) * E * Q = blockMatrix hn 1 0 0 0 := by
    rw [one_mul, Matrix.mul_assoc, hQinvQ, mul_one]
  have hPAQ : (1 : Matrix (Fin 2) (Fin 2) ℝ) * A * Q = blockMatrix hn 0 0 0 1 := by
    rw [one_mul, Matrix.mul_assoc, hQinvQ, mul_one]
  have hreg : IsRegularPencil E A := isRegularPencil_of_weierstrass hn hP hQ hN hPEQ hPAQ
  let d : Fin 2 → ℝ := joinVec hn (fun _ ↦ 1, fun _ ↦ 1)
  let d' : Fin 2 → ℝ := joinVec hn (fun _ ↦ 1, fun _ ↦ 0)
  let f : ℝ → Fin 2 → ℝ := fun _ ↦ joinVec hn (0, fun _ ↦ 1)
  have hnil_idx : nilpotencyIndex (0 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    classical
    have hex : ∃ k : ℕ, (0 : Matrix (Fin 1) (Fin 1) ℝ) ^ k = 0 := ⟨1, pow_one 0⟩
    rw [nilpotencyIndex_def, dite_eq_left hex]
    refine (Nat.find_eq_iff hex).2 ⟨pow_one 0, fun m hm hpow0 ↦ ?_⟩
    obtain rfl : m = 0 := Nat.lt_one_iff.1 hm
    have h10 : (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
      congrFun (congrFun hpow0 0) 0
    simp at h10
  have hsum_val :
      (∑ i ∈ Finset.range (nilpotencyIndex (0 : Matrix (Fin 1) (Fin 1) ℝ)),
        ((0 : Matrix (Fin 1) (Fin 1) ℝ) ^ i) *ᵥ iteratedDerivWithin i
          (fun s ↦ (splitVec hn ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ f s)).2)
          (Set.Icc 0 1) 0) = fun _ ↦ 1 := by
    rw [hnil_idx, Finset.sum_range_one]
    ext i
    simp [f]
  have hd_lit : (splitVec hn d).2 = fun _ ↦ 1 := by ext i; simp [d]
  have hd'_lit : (splitVec hn d').2 = fun _ ↦ 0 := by ext i; simp [d']
  have hbe_inl : blockEquiv hn (Sum.inl 0) = 0 := rfl
  have hbe_inr : blockEquiv hn (Sum.inr 0) = 1 := rfl
  have hbe_symm0 : (blockEquiv hn).symm 0 = Sum.inl 0 := rfl
  have hbe_symm1 : (blockEquiv hn).symm 1 = Sum.inr 0 := rfl
  have hQinv_d : (splitVec hn (Q⁻¹ *ᵥ d)).2 = fun _ ↦ 0 := by
    ext ⟨i, hi⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    change (Q⁻¹ *ᵥ d) (blockEquiv hn (Sum.inr 0)) = 0
    rw [hQ_inv_eq, hbe_inr]
    simp only [d, Qinv, joinVec_def, hbe_symm0, hbe_symm1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Sum.elim_inl, Sum.elim_inr]
    norm_num
  have hQinv_d' : (splitVec hn (Q⁻¹ *ᵥ d')).2 = fun _ ↦ -1 := by
    ext ⟨i, hi⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    change (Q⁻¹ *ᵥ d') (blockEquiv hn (Sum.inr 0)) = -1
    rw [hQ_inv_eq, hbe_inr]
    simp only [d', Qinv, joinVec_def, hbe_symm0, hbe_symm1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Sum.elim_inl, Sum.elim_inr]
    norm_num
  refine ⟨1, 1, 2, hn, 1, E, A, 1, Q, 0, 0, d, d', f,
    one_pos, hreg, hP, hQ, hN, hPEQ, hPAQ, contDiffOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd_lit, hsum_val]
  · rw [exists_isDAEIVPSol_iff hn d one_pos hP hQ hN hPEQ hPAQ contDiffOn_const,
      hQinv_d, hsum_val]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  · rw [hd'_lit, hsum_val]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  · rw [existsUnique_isDAEIVPSol_iff hn d' one_pos hP hQ hN hPEQ hPAQ contDiffOn_const,
      hQinv_d', hsum_val]
    ext i
    simp
  · let E₀ : Matrix (Fin 2) (Fin 2) ℝ := blockMatrix hn 1 0 0 0
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := blockMatrix hn 0 0 0 1
    let mu : Fin 2 → ℝ := joinVec hn (0, fun _ ↦ 1)
    let u : ℝ → Fin 2 → ℝ := fun _ ↦ joinVec hn (0, fun _ ↦ -1)
    have hpair0 :
        ((0 : Fin 1 → ℝ) + 0, (fun _ : Fin 1 ↦ (-1 : ℝ)) + fun _ ↦ 1) = (0, 0) := by
      ext i <;> simp
    have hpair0' :
        ((0 : Fin 1 → ℝ) + 0, (fun _ : Fin 1 ↦ (1 : ℝ)) + fun _ ↦ -1) = (0, 0) := by
      ext i <;> simp
    refine ⟨E₀, A₀, 1, 1, 0, 0, 0, mu, 0, u, hP, hP, hN,
      by simp [E₀], by simp [A₀], ?_, ?_⟩
    · refine ⟨contDiffOn_const, fun t _ ↦ ?_, ?_, ?_⟩
      · rw [deriv_const, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
        dsimp only [A₀, u, mu]
        rw [← map_add]
        change (0 : Fin 2 → ℝ) =
          blockMatrix hn (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 *ᵥ
            joinVec hn ((0 : Fin 1 → ℝ) + 0, (fun _ : Fin 1 ↦ (-1 : ℝ)) + fun _ ↦ 1)
        rw [hpair0, Prod.mk_zero_zero, map_zero, Matrix.mulVec_zero]
      · simp [E₀, u, blockMatrix_mulVec_joinVec]
      · rw [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
        dsimp only [mu, u]
        rw [← map_add]
        change joinVec hn ((0 : Fin 1 → ℝ) + 0, (fun _ : Fin 1 ↦ (1 : ℝ)) + fun _ ↦ -1) = 0
        rw [hpair0', Prod.mk_zero_zero, map_zero]
    · intro h
      have h0 := congrFun h (blockEquiv hn (Sum.inr 0))
      simp [mu] at h0

/-- Remark 2 (purely algebraic system `E = 0`):
1. The defining relation `0 *ᵥ μ = 0 *ᵥ x(0)` holds identically for every `μ ∈ ℝ^n`.
2. `IsParamDAEBVPSol 0 A B C d T f` is invariant under shifting `(μ, u) ↦ (μ + v, u - v)` for
   any constant vector `v ∈ ℝ^n`.
3. When `IsUnit A`, `0 < T`, and `f ∈ C^1([0, T], ℝ^n)`, `IsDAEBVPSol 0 A B C d T f` admits a
   unique solution on `[0, T]` (namely `x(t) = -A⁻¹ f(t)`) if and only if
   `B (-A⁻¹ f(0)) + C (-A⁻¹ f(T)) = d`. -/
theorem paramDAEBVPSol_purely_algebraic {n : ℕ} :
    (∀ (x : ℝ → Fin n → ℝ) (mu : Fin n → ℝ),
        (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ mu = (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x 0) ∧
      (∀ (A B C : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (T : ℝ)
          (f : ℝ → Fin n → ℝ) (mu : Fin n → ℝ) (u : ℝ → Fin n → ℝ) (v : Fin n → ℝ),
          IsParamDAEBVPSol 0 A B C d T f (mu + v) (fun t ↦ u t - v) ↔
            IsParamDAEBVPSol 0 A B C d T f mu u) ∧
      (∀ (A B C : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) {T : ℝ}, 0 < T →
          ∀ {f : ℝ → Fin n → ℝ}, IsUnit A → ContDiffOn ℝ 1 f (Set.Icc 0 T) →
          ((∃ x : ℝ → Fin n → ℝ, IsDAEBVPSol 0 A B C d T f x ∧
              ∀ y : ℝ → Fin n → ℝ, IsDAEBVPSol 0 A B C d T f y → ∀ t ∈ Set.Icc 0 T, y t = x t) ↔
            B *ᵥ (-(A⁻¹ *ᵥ f 0)) + C *ᵥ (-(A⁻¹ *ᵥ f T)) = d)) := by
  refine ⟨fun _ _ ↦ by simp, ?_, ?_⟩
  · intro A B C d T f mu u v
    have hc1_iff : ContDiffOn ℝ 1 (fun t ↦ u t - v) (Set.Icc 0 T) ↔
        ContDiffOn ℝ 1 u (Set.Icc 0 T) := by
      refine ⟨fun h ↦ ?_, fun h ↦ h.sub contDiffOn_const⟩
      have h' : (fun t ↦ (u t - v) + v) = u := by
        ext t i
        simp
      rw [← h']
      exact h.add contDiffOn_const
    have huv_add : ∀ t : ℝ, (u t - v) + (mu + v) = u t + mu := fun t ↦ by abel
    have hmuu_add : ∀ t : ℝ, (mu + v) + (u t - v) = mu + u t := fun t ↦ by abel
    simp only [isParamDAEBVPSol_iff, Matrix.zero_mulVec, huv_add, hmuu_add, hc1_iff, true_and]
  · intro A B C d T hT f hA hf
    have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
    have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det
    let xAlg : ℝ → Fin n → ℝ := fun t ↦ -(A⁻¹ *ᵥ f t)
    have hx_eq_of_sol : ∀ y : ℝ → Fin n → ℝ, IsDAEBVPSol 0 A B C d T f y →
        ∀ t ∈ Set.Icc 0 T, y t = xAlg t := by
      intro y hy t ht
      have hlhs : ContinuousOn (fun s ↦ A *ᵥ y s + f s) (Set.Icc 0 T) :=
        ((matCLM A).continuous.comp_continuousOn hy.1.continuousOn).add hf.continuousOn
      have hzero : Set.EqOn (fun s ↦ A *ᵥ y s + f s) 0 (Set.Ioo 0 T) := by
        intro s hs
        have hode := hy.2.1 s hs
        rw [Matrix.zero_mulVec] at hode
        exact hode.symm
      have hicc : A *ᵥ y t + f t = 0 :=
        hzero.of_subset_closure hlhs continuousOn_const Ioo_subset_Icc_self
          (by rw [closure_Ioo hT.ne]) ht
      have hAy : A *ᵥ y t = -f t := eq_neg_of_add_eq_zero_left hicc
      calc
        y t = 1 *ᵥ y t := (Matrix.one_mulVec (y t)).symm
        _ = (A⁻¹ * A) *ᵥ y t := by rw [hAinvA]
        _ = A⁻¹ *ᵥ (A *ᵥ y t) := (Matrix.mulVec_mulVec (y t) A⁻¹ A).symm
        _ = xAlg t := by rw [hAy, Matrix.mulVec_neg]
    constructor
    · rintro ⟨x, hx, _⟩
      have h0 : x 0 = -(A⁻¹ *ᵥ f 0) := hx_eq_of_sol x hx 0 (left_mem_Icc.2 hT.le)
      have hT_eq : x T = -(A⁻¹ *ᵥ f T) := hx_eq_of_sol x hx T (right_mem_Icc.2 hT.le)
      rw [← h0, ← hT_eq]
      exact hx.2.2
    · intro hbc
      have hx_c1 : ContDiffOn ℝ 1 xAlg (Set.Icc 0 T) :=
        ((matCLM A⁻¹).contDiff.comp_contDiffOn hf).neg
      have hx_sol : IsDAEBVPSol 0 A B C d T f xAlg := by
        refine ⟨hx_c1, fun t _ ↦ ?_, hbc⟩
        rw [Matrix.zero_mulVec]
        dsimp only [xAlg]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec, neg_add_cancel]
      exact ⟨xAlg, hx_sol, fun y hy t ht ↦ hx_eq_of_sol y hy t ht⟩

/-! ### Joint Intended-Domain Non-Vacuity Witness (Index-2 Two-Point BVP) -/

/-- Concrete `3 × 3` index-2 regular DAE two-point boundary value problem (`n₁ = 1`, `n₂ = 2`,
`ν = 2`, non-zero nilpotent `N ≠ 0` with `N^2 = 0`, non-identity invertible `P, Q`, non-zero `J`,
non-zero two-point boundary matrices `B, C`, and smooth non-zero forcing `f`) demonstrating that all
hypotheses of `existsUnique_isDAEBVPSol_of_isUnit` and `IsRegularPencil` are jointly inhabited on a
non-trivial higher-index system. -/
theorem intendedDomain_index_two_bvp_witness :
    ∃ (n₁ n₂ n : ℕ) (hn : n₁ + n₂ = n) (T : ℝ)
      (E A B C P Q : Matrix (Fin n) (Fin n) ℝ)
      (J : Matrix (Fin n₁) (Fin n₁) ℝ) (N : Matrix (Fin n₂) (Fin n₂) ℝ)
      (Btilde1 Ctilde1 : Matrix (Fin n₁) (Fin n₁) ℝ)
      (Btilde2 Ctilde2 : Matrix (Fin n₁) (Fin n₂) ℝ)
      (d1 : Fin n₁ → ℝ) (f : ℝ → Fin n → ℝ),
      0 < T ∧ N ≠ 0 ∧ nilpotencyIndex N = 2 ∧
        IsRegularPencil E A ∧ IsUnit P ∧ IsUnit Q ∧ IsNilpotent N ∧
        P * E * Q = blockMatrix hn 1 0 0 N ∧
        P * A * Q = blockMatrix hn J 0 0 1 ∧
        B * Q = blockMatrix hn Btilde1 Btilde2 0 0 ∧
        C * Q = blockMatrix hn Ctilde1 Ctilde2 0 0 ∧
        ContDiffOn ℝ (nilpotencyIndex N) f (Set.Icc 0 T) ∧
        IsUnit (paramCharMatrix J T Btilde1 Ctilde1) ∧
        (IsDAEBVPSol E A B C (joinVec hn (d1, 0)) T f
            (daeBVPSol hn P Q J N Btilde1 Ctilde1 Btilde2 Ctilde2 d1 T f) ∧
          ∀ y : ℝ → Fin n → ℝ,
            IsDAEBVPSol E A B C (joinVec hn (d1, 0)) T f y →
            ∀ t ∈ Set.Icc 0 T,
              y t = daeBVPSol hn P Q J N Btilde1 Ctilde1 Btilde2 Ctilde2 d1 T f t) := by
  have hn : 1 + 2 = 3 := rfl
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 0; 0, 0, 1]
  let Pinv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -1, 1, 0; 0, 0, 1]
  have hPPinv : P * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Pinv]
  have hPinvP : Pinv * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Pinv]
  have hP : IsUnit P := ⟨⟨P, Pinv, hPPinv, hPinvP⟩, rfl⟩
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 1, 1]
  let Qinv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, -1, 1]
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Qinv]
  have hQinvQ : Qinv * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Qinv]
  have hQ : IsUnit Q := ⟨⟨Q, Qinv, hQQinv, hQinvQ⟩, rfl⟩
  let J : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hN_ne : N ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [N] at h01
  have hN_sq : N ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sq, N]
  have hN : IsNilpotent N := ⟨2, hN_sq⟩
  have hN_idx : nilpotencyIndex N = 2 := by
    classical
    have hex : ∃ k : ℕ, N ^ k = 0 := hN
    rw [nilpotencyIndex_def, dite_eq_left hex]
    refine (Nat.find_eq_iff hex).2 ⟨hN_sq, fun m hm hpow0 ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm1 | rfl
    · obtain rfl : m = 0 := Nat.lt_one_iff.1 hm1
      have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
        congrFun (congrFun hpow0 0) 0
      simp at h10
    · rw [pow_one] at hpow0
      exact hN_ne hpow0
  let E : Matrix (Fin 3) (Fin 3) ℝ := Pinv * blockMatrix hn 1 0 0 N * Qinv
  let A : Matrix (Fin 3) (Fin 3) ℝ := Pinv * blockMatrix hn J 0 0 1 * Qinv
  have hPEQ : P * E * Q = blockMatrix hn 1 0 0 N := by
    calc
      P * E * Q = (P * Pinv) * blockMatrix hn 1 0 0 N * (Qinv * Q) := by
        simp only [E, Matrix.mul_assoc]
      _ = blockMatrix hn 1 0 0 N := by rw [hPPinv, hQinvQ, one_mul, mul_one]
  have hPAQ : P * A * Q = blockMatrix hn J 0 0 1 := by
    calc
      P * A * Q = (P * Pinv) * blockMatrix hn J 0 0 1 * (Qinv * Q) := by
        simp only [A, Matrix.mul_assoc]
      _ = blockMatrix hn J 0 0 1 := by rw [hPPinv, hQinvQ, one_mul, mul_one]
  have hreg : IsRegularPencil E A := isRegularPencil_of_weierstrass hn hP hQ hN hPEQ hPAQ
  let Btilde1 : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let Ctilde1 : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let Btilde2 : Matrix (Fin 1) (Fin 2) ℝ := !![1, 2]
  let Ctilde2 : Matrix (Fin 1) (Fin 2) ℝ := !![3, 4]
  let B : Matrix (Fin 3) (Fin 3) ℝ := blockMatrix hn Btilde1 Btilde2 0 0 * Qinv
  let C : Matrix (Fin 3) (Fin 3) ℝ := blockMatrix hn Ctilde1 Ctilde2 0 0 * Qinv
  have hBQ : B * Q = blockMatrix hn Btilde1 Btilde2 0 0 := by
    rw [Matrix.mul_assoc, hQinvQ, mul_one]
  have hCQ : C * Q = blockMatrix hn Ctilde1 Ctilde2 0 0 := by
    rw [Matrix.mul_assoc, hQinvQ, mul_one]
  let d1 : Fin 1 → ℝ := fun _ ↦ 5
  let f : ℝ → Fin 3 → ℝ := fun t ↦ ![t + 1, t ^ 2, 2 * t + 3]
  have hf_smooth : ContDiff ℝ (nilpotencyIndex N) f := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ (nilpotencyIndex N) (fun t : ℝ ↦ t + 1)
      fun_prop
    · change ContDiff ℝ (nilpotencyIndex N) (fun t : ℝ ↦ t ^ 2)
      fun_prop
    · change ContDiff ℝ (nilpotencyIndex N) (fun t : ℝ ↦ 2 * t + 3)
      fun_prop
  have hD : IsUnit (paramCharMatrix J 1 Btilde1 Ctilde1) := by
    have hJ_diag : J = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [J]
    rw [hJ_diag, isUnit_paramCharMatrix_diagonal]
    have hsum_diag :
        Btilde1 + Ctilde1 * Matrix.diagonal (fun _ ↦ Real.exp (1 * 1)) =
          Matrix.diagonal (fun _ ↦ (1 + Real.exp 1 : ℝ)) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Btilde1, Ctilde1]
    rw [hsum_diag]
    exact Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ ↦ Ne.isUnit (by positivity))
  exact ⟨1, 2, 3, hn, 1, E, A, B, C, P, Q, J, N, Btilde1, Ctilde1, Btilde2, Ctilde2, d1, f,
    one_pos, hN_ne, hN_idx, hreg, hP, hQ, hN, hPEQ, hPAQ, hBQ, hCQ, hf_smooth.contDiffOn, hD,
    existsUnique_isDAEBVPSol_of_isUnit hn Btilde1 Ctilde1 Btilde2 Ctilde2 d1 one_pos hP hQ hN
      hPEQ hPAQ hBQ hCQ rfl hf_smooth.contDiffOn hD⟩

end RemarksAndErrata

end Papers.arxiv_2307_03092
