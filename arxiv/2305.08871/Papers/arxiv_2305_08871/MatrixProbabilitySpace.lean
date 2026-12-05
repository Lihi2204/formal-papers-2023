module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurusch Ebrahimi-Fard, Frederic Patras,
   "Effective Action in Free Probability", arXiv:2305.08871, https://arxiv.org/abs/2305.08871,
   DOI: https://doi.org/10.61102/1024-2953-mprf.2024.30.1.006. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08871.EffectiveAction
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normalized-Trace Matrix Probability Spaces and Noncommutative Witness

This module formalizes the normalized-trace matrix noncommutative probability space example from
Section 2 of Ebrahimi-Fard and Patras, *Effective Action in Free Probability*
(`arXiv:2305.08871v1`), and establishes joint non-vacuity of the centered regular hypotheses used
in the effective-action formalization via concrete Pauli-matrix algebras over `ℚ`.

## Main declarations

- `Papers.arxiv_2305_08871.normalizedTrace`, `normalizedTraceLinearMap`, `normalizedTrace_one`:
  normalized matrix trace `φ(M) = (|n|)⁻¹ * trace M` as a unital, tracial `K`-linear form on
  `Matrix n n K`.
- `Papers.arxiv_2305_08871.pauliZ`, `pauliX`, `matState`, `matVars`, `pauliZ_mul_pauliX_ne`,
  `matVars_centered`, `jointRSeries_matVars_covMatrix`, `jointRSeries_matVars_regular`:
  a concrete two-variable genuinely noncommutative, centered, regular matrix probability space
  over `ℚ` with covariance matrix `1` and 1PI quadratic matrix `1`.
- `Papers.arxiv_2305_08871.matVars3`, `jointRSeries_matVars3_covMatrix`,
  `jointRSeries_matVars3_regular`, `cumulant_matVars3_three_not_perm_invariant`:
  a three-variable noncommutative centered regular witness demonstrating non-symmetry of order-3
  moments and free cumulants (`m^{(3)}_{012} = k^{(3)}_{012} ≠ k^{(3)}_{021}`).
- `Papers.arxiv_2305_08871.exists_noncomm_centered_regular_space`:
  non-vacuity witness proving existence of a noncommuting, unital, centered, regular
  noncommutative probability space over `ℚ`.

## Source correspondence

- `1PI_final-arXiv-1.tex`:
  - Section `\label{sec:freeproba}` (matrix algebra with normalized trace; permutation
    non-invariance of moments and free cumulants; low-degree moment-cumulant formulas).
  - Section `\label{sec:changevar}` (`\label{covariance}`,
    `\eqref{matrix1bis}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_08871

open Finset TauCeti

/-! ### Normalized-trace matrix noncommutative probability spaces -/

section NormalizedTrace

variable {n K : Type*}

/-- Normalized matrix trace `(Fintype.card n : K)⁻¹ * Matrix.trace M` on `Matrix n n K`, giving a
unital tracial `K`-linear functional whenever `Fintype.card n` is invertible in `K`. -/
def normalizedTrace [Fintype n] [Semifield K] (M : Matrix n n K) : K :=
  (Fintype.card n : K)⁻¹ * Matrix.trace M

theorem normalizedTrace_def [Fintype n] [Semifield K] (M : Matrix n n K) :
    normalizedTrace M = (Fintype.card n : K)⁻¹ * Matrix.trace M := by rfl

@[simp] theorem normalizedTrace_zero [Fintype n] [Semifield K] :
    normalizedTrace (0 : Matrix n n K) = 0 := by simp [normalizedTrace_def]

@[simp] theorem normalizedTrace_add [Fintype n] [Semifield K] (M N : Matrix n n K) :
    normalizedTrace (M + N) = normalizedTrace M + normalizedTrace N := by
  simp [normalizedTrace_def, mul_add]

@[simp] theorem normalizedTrace_sub [Fintype n] [Field K] (M N : Matrix n n K) :
    normalizedTrace (M - N) = normalizedTrace M - normalizedTrace N := by
  simp [normalizedTrace_def, mul_sub]

@[simp] theorem normalizedTrace_neg [Fintype n] [Field K] (M : Matrix n n K) :
    normalizedTrace (-M) = -normalizedTrace M := by simp [normalizedTrace_def]

@[simp] theorem normalizedTrace_smul [Fintype n] [Semifield K] (r : K) (M : Matrix n n K) :
    normalizedTrace (r • M) = r * normalizedTrace M := by
  simp only [normalizedTrace_def, Matrix.trace_smul, smul_eq_mul]; ring

/-- Traciality of the normalized matrix trace: `φ(A B) = φ(B A)`. -/
theorem normalizedTrace_mul_comm [Fintype n] [Semifield K] (A B : Matrix n n K) :
    normalizedTrace (A * B) = normalizedTrace (B * A) := by
  rw [normalizedTrace_def, Matrix.trace_mul_comm, ← normalizedTrace_def]

/-- Unitality of the normalized trace whenever `Fintype.card n` is nonzero in `K`. -/
theorem normalizedTrace_one_of_ne_zero [Fintype n] [DecidableEq n] [Semifield K]
    (hn : (Fintype.card n : K) ≠ 0) : normalizedTrace (1 : Matrix n n K) = 1 := by
  rw [normalizedTrace_def, Matrix.trace_one, inv_mul_cancel₀ hn]

/-- Unitality of the normalized trace on nonempty finite matrices over a characteristic-zero
semifield. -/
@[simp] theorem normalizedTrace_one [Fintype n] [DecidableEq n] [Nonempty n] [Semifield K]
    [CharZero K] : normalizedTrace (1 : Matrix n n K) = 1 :=
  normalizedTrace_one_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Explicit formula for the normalized trace on `2 × 2` matrices. -/
theorem normalizedTrace_fin_two [Semifield K] (M : Matrix (Fin 2) (Fin 2) K) :
    normalizedTrace M = (2 : K)⁻¹ * (M 0 0 + M 1 1) := by
  rw [normalizedTrace_def, Fintype.card_fin, Matrix.trace_fin_two]; norm_num

/-- Normalized matrix trace as a `K`-linear form `Matrix n n K →ₗ[K] K`. -/
def normalizedTraceLinearMap [Fintype n] [Semifield K] : Matrix n n K →ₗ[K] K where
  toFun := normalizedTrace
  map_add' := normalizedTrace_add
  map_smul' r M := by simp

@[simp] theorem normalizedTraceLinearMap_apply [Fintype n] [Semifield K] (M : Matrix n n K) :
    normalizedTraceLinearMap M = normalizedTrace M := by rfl

end NormalizedTrace

/-! ### Concrete two-variable noncommutative centered regular witness over `ℚ` -/

section PauliWitness

/-- Diagonal Pauli-Z matrix `diag(1, -1)` in `Matrix (Fin 2) (Fin 2) ℚ`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else -1) else 0

/-- Off-diagonal Pauli-X swap matrix in `Matrix (Fin 2) (Fin 2) ℚ`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j => if i = j then 0 else 1

@[simp] theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by rfl

@[simp] theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then 0 else 1 := by rfl

/-- Normalized trace state `M ↦ (1 / 2) * trace M` on `Matrix (Fin 2) (Fin 2) ℚ`. -/
def matState (M : Matrix (Fin 2) (Fin 2) ℚ) : ℚ := normalizedTrace M

theorem matState_def : matState = (normalizedTrace : Matrix (Fin 2) (Fin 2) ℚ → ℚ) := by rfl

@[simp] theorem matState_apply (M : Matrix (Fin 2) (Fin 2) ℚ) :
    matState M = (2 : ℚ)⁻¹ * (M 0 0 + M 1 1) := by rw [matState, normalizedTrace_fin_two]

/-- Unitality of `matState`: `matState 1 = 1`. -/
theorem matState_one : matState 1 = 1 := by simp; norm_num

/-- Involution identity `pauliZ * pauliZ = 1`. -/
theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Involution identity `pauliX * pauliX = 1`. -/
theorem pauliX_mul_pauliX : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Anticommutation relation `pauliX * pauliZ = -(pauliZ * pauliX)`. -/
theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Noncommutativity of the Pauli pair: `pauliZ * pauliX ≠ pauliX * pauliZ`. -/
theorem pauliZ_mul_pauliX_ne : pauliZ * pauliX ≠ pauliX * pauliZ := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) h
  simp [Matrix.mul_apply] at h01
  norm_num at h01

/-- Two-variable noncommutative family `![pauliZ, pauliX]` in `Matrix (Fin 2) (Fin 2) ℚ`. -/
def matVars : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![pauliZ, pauliX]

theorem matVars_def : matVars = ![pauliZ, pauliX] := by rfl

@[simp] theorem matVars_zero : matVars 0 = pauliZ := by rfl

@[simp] theorem matVars_one : matVars 1 = pauliX := by rfl

/-- Centering of `matVars`: `matState (matVars i) = 0` for every `i : Fin 2`. -/
theorem matVars_centered : ∀ i : Fin 2, matState (matVars i) = 0 := by
  intro i; fin_cases i <;> simp

/-- Second moments of `matVars` under `matState`: `φ(a_i a_j) = δ_{i j}`. -/
theorem matState_matVars_mul (i j : Fin 2) :
    matState (matVars i * matVars j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num

private lemma coeff_jointRSeries_matVars_singleton (i : Fin 2) :
    WordSeries.coeff (FreeMonoid.ofList [i]) (jointRSeries matState matVars) = 0 := by
  change WordSeries.coeff (FreeMonoid.of i) (jointRSeries matState matVars) = 0
  rw [← moment_one matState matVars i, coeff_jointMomentSeries]
  simpa using matVars_centered i

private lemma coeff_jointRSeries_matVars_pair (i j : Fin 2) :
    WordSeries.coeff (FreeMonoid.ofList [i, j]) (jointRSeries matState matVars) =
      if i = j then 1 else 0 := by
  have hm := (moment_two matState matState_one matVars i j).2
  dsimp only at hm
  rw [coeff_jointMomentSeries] at hm
  have hmom : matState (([i, j].map matVars).prod) = if i = j then 1 else 0 := by
    simpa [mul_one] using matState_matVars_mul i j
  rw [hmom, coeff_jointRSeries_matVars_singleton i, coeff_jointRSeries_matVars_singleton j,
    zero_mul, zero_add] at hm
  exact hm.symm

/-- Covariance matrix of `matVars` under `matState`:
`covMatrix (jointRSeries matState matVars) = 1`. -/
theorem jointRSeries_matVars_covMatrix :
    covMatrix (jointRSeries matState matVars) = 1 := by
  ext i j; rw [covMatrix_apply, coeff_jointRSeries_matVars_pair, Matrix.one_apply]

/-- Regularity of the conjugate field `Φ = ∂K` for `matVars` under `matState`. -/
theorem jointRSeries_matVars_regular :
    IsRegularConjField (jointRSeries matState matVars) := by
  rw [isRegularConjField_iff]
  refine ⟨conjField_jointRSeries_constantCoeff_eq_zero_of_centered matState matVars
    matVars_centered, ?_⟩
  rw [jointRSeries_matVars_covMatrix]; exact isUnit_one

/-- Quadratic 1PI matrix `ℒ = 𝒦⁻¹ = 1` for `matVars` under `matState`. -/
theorem onePIMatrix_jointRSeries_matVars :
    onePIMatrix (jointRSeries matState matVars) = 1 := by
  rw [onePIMatrix_eq_inv_covMatrix jointRSeries_matVars_regular,
    jointRSeries_matVars_covMatrix, inv_one]

/-- Non-vacuity witness for the effective-action and graphical-calculus hypotheses: there exists
a noncommutative associative `ℚ`-algebra `A` with a unital `ℚ`-linear functional `φ : A →ₗ[ℚ] ℚ`
and centered variables `a : Fin 2 → A` (`a 0 * a 1 ≠ a 1 * a 0`, `∀ i, φ (a i) = 0`) whose
conjugate field is regular. -/
theorem exists_noncomm_centered_regular_space :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A) (φ : A →ₗ[ℚ] ℚ) (a : Fin 2 → A),
      a 0 * a 1 ≠ a 1 * a 0 ∧
      φ 1 = 1 ∧
      (∀ i : Fin 2, φ (a i) = 0) ∧
      IsRegularConjField (jointRSeries φ a) := by
  refine ⟨Matrix (Fin 2) (Fin 2) ℚ, inferInstance, inferInstance,
    normalizedTraceLinearMap, matVars, ?_, ?_, ?_, ?_⟩
  · simpa [matVars_zero, matVars_one] using pauliZ_mul_pauliX_ne
  · simp [normalizedTraceLinearMap_apply]
  · intro i; rw [normalizedTraceLinearMap_apply, ← matState_def]; exact matVars_centered i
  · have hfn : (normalizedTraceLinearMap : Matrix (Fin 2) (Fin 2) ℚ → ℚ) = matState := rfl
    rw [hfn]; exact jointRSeries_matVars_regular

end PauliWitness

/-! ### Order-3 and order-4 non-symmetry of moments and free cumulants -/

section NonSymmetryChecks

private lemma coeff_jointRSeries_matVars_triple (i j l : Fin 2) :
    WordSeries.coeff (FreeMonoid.ofList [i, j, l]) (jointRSeries matState matVars) = 0 := by
  have h3 := (moment_three matState matState_one matVars i j l).2
  dsimp only at h3
  rw [coeff_jointMomentSeries] at h3
  have hm3 : matState (([i, j, l].map matVars).prod) = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hm3, coeff_jointRSeries_matVars_singleton i, coeff_jointRSeries_matVars_singleton j,
    coeff_jointRSeries_matVars_singleton l] at h3
  simp only [zero_mul, mul_zero, zero_add, add_zero] at h3
  exact h3.symm

/-- Order-4 free cumulant non-symmetry for `matVars`:
`k^{(4)}_{0011} = 0` while `k^{(4)}_{0101} = -1`, illustrating permutation non-invariance of
multivariate moments and free cumulants. -/
theorem cumulant_matVars_four_not_perm_invariant :
    WordSeries.coeff (FreeMonoid.ofList ([0, 0, 1, 1] : List (Fin 2)))
        (jointRSeries matState matVars) = 0 ∧
      WordSeries.coeff (FreeMonoid.ofList ([0, 1, 0, 1] : List (Fin 2)))
        (jointRSeries matState matVars) = -1 := by
  have h4a := moment_four matState matState_one matVars 0 0 1 1
  have h4b := moment_four matState matState_one matVars 0 1 0 1
  dsimp only at h4a h4b
  rw [coeff_jointMomentSeries] at h4a h4b
  have hm_a : matState (([0, 0, 1, 1].map matVars).prod) = 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hm_b : matState (([0, 1, 0, 1].map matVars).prod) = -1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hm1 : ∀ i : Fin 2, WordSeries.coeff (FreeMonoid.ofList [i])
      (jointMomentSeries matState matVars) = 0 := fun i => by
    rw [coeff_jointMomentSeries, List.map_singleton, List.prod_singleton]
    exact matVars_centered i
  have hm2 : ∀ i j : Fin 2, WordSeries.coeff (FreeMonoid.ofList [i, j])
      (jointMomentSeries matState matVars) = if i = j then 1 else 0 := fun i j => by
    rw [coeff_jointMomentSeries]; simpa [mul_one] using matState_matVars_mul i j
  rw [hm_a, coeff_jointRSeries_matVars_singleton, hm1, hm1, coeff_jointRSeries_matVars_pair,
    hm2, coeff_jointRSeries_matVars_pair, hm2, coeff_jointRSeries_matVars_triple,
    coeff_jointRSeries_matVars_triple] at h4a
  rw [hm_b, coeff_jointRSeries_matVars_singleton, hm1, hm1, coeff_jointRSeries_matVars_pair,
    hm2, coeff_jointRSeries_matVars_pair, hm2, coeff_jointRSeries_matVars_triple,
    coeff_jointRSeries_matVars_triple] at h4b
  simp only [reduceIte, zero_ne_one, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, one_mul,
    zero_add, add_zero] at h4a h4b
  exact ⟨(add_left_cancel (a := (1 : ℚ)) (by rw [add_zero]; exact h4a)).symm, h4b.symm⟩

/-- Three-variable Pauli witness `![pauliZ, pauliX, pauliZ * pauliX]` over `ℚ`, which is
centered, regular, and exhibits order-3 moment and free-cumulant permutation non-symmetry. -/
def matVars3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ := ![pauliZ, pauliX, pauliZ * pauliX]

theorem matVars3_def : matVars3 = ![pauliZ, pauliX, pauliZ * pauliX] := by rfl

@[simp] theorem matVars3_zero : matVars3 0 = pauliZ := by rfl
@[simp] theorem matVars3_one : matVars3 1 = pauliX := by rfl
@[simp] theorem matVars3_two : matVars3 2 = pauliZ * pauliX := by rfl

/-- Centering of `matVars3`: `matState (matVars3 i) = 0` for all `i : Fin 3`. -/
theorem matVars3_centered : ∀ i : Fin 3, matState (matVars3 i) = 0 := by
  intro i; fin_cases i <;> simp [Matrix.mul_apply]

/-- Second moments of `matVars3`: diagonal matrix `diag(1, 1, -1)`. -/
theorem matState_matVars3_mul (i j : Fin 3) :
    matState (matVars3 i * matVars3 j) = if i = j then (if i = 2 then -1 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma coeff_jointRSeries_matVars3_singleton (i : Fin 3) :
    WordSeries.coeff (FreeMonoid.ofList [i]) (jointRSeries matState matVars3) = 0 := by
  change WordSeries.coeff (FreeMonoid.of i) (jointRSeries matState matVars3) = 0
  rw [← moment_one matState matVars3 i, coeff_jointMomentSeries]; simpa using matVars3_centered i

/-- Diagonal covariance matrix `diag(1, 1, -1)` for the three-variable Pauli witness. -/
theorem jointRSeries_matVars3_covMatrix :
    covMatrix (jointRSeries matState matVars3) = Matrix.diagonal ![1, 1, -1] := by
  ext i j
  have hm := (moment_two matState matState_one matVars3 i j).2
  dsimp only at hm
  rw [coeff_jointMomentSeries] at hm
  have hmom : matState (([i, j].map matVars3).prod) =
      if i = j then (if i = 2 then -1 else 1) else 0 := by
    simpa [mul_one] using matState_matVars3_mul i j
  rw [hmom, coeff_jointRSeries_matVars3_singleton i, coeff_jointRSeries_matVars3_singleton j,
    zero_mul, zero_add] at hm
  rw [covMatrix_apply, ← hm]; fin_cases i <;> fin_cases j <;> simp

/-- Regularity of the three-variable Pauli conjugate field over `ℚ`. -/
theorem jointRSeries_matVars3_regular :
    IsRegularConjField (jointRSeries matState matVars3) := by
  rw [isRegularConjField_iff]
  refine ⟨conjField_jointRSeries_constantCoeff_eq_zero_of_centered matState matVars3
    matVars3_centered, ?_⟩
  rw [jointRSeries_matVars3_covMatrix]
  refine IsUnit.of_mul_eq_one (Matrix.diagonal ![1, 1, -1]) ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Order-3 moment and free-cumulant permutation non-symmetry for `matVars3`:
`k^{(3)}_{012} = -1` whereas `k^{(3)}_{021} = 1`. -/
theorem cumulant_matVars3_three_not_perm_invariant :
    WordSeries.coeff (FreeMonoid.ofList ([0, 1, 2] : List (Fin 3)))
        (jointRSeries matState matVars3) = -1 ∧
      WordSeries.coeff (FreeMonoid.ofList ([0, 2, 1] : List (Fin 3)))
        (jointRSeries matState matVars3) = 1 ∧
      WordSeries.coeff (FreeMonoid.ofList ([0, 1, 2] : List (Fin 3)))
          (jointRSeries matState matVars3) ≠
        WordSeries.coeff (FreeMonoid.ofList ([0, 2, 1] : List (Fin 3)))
          (jointRSeries matState matVars3) := by
  have h3a := (moment_three matState matState_one matVars3 0 1 2).2
  have h3b := (moment_three matState matState_one matVars3 0 2 1).2
  dsimp only at h3a h3b
  rw [coeff_jointMomentSeries] at h3a h3b
  have hm_a : matState (([0, 1, 2].map matVars3).prod) = -1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hm_b : matState (([0, 2, 1].map matVars3).prod) = 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [hm_a, coeff_jointRSeries_matVars3_singleton, coeff_jointRSeries_matVars3_singleton,
    coeff_jointRSeries_matVars3_singleton] at h3a
  rw [hm_b, coeff_jointRSeries_matVars3_singleton, coeff_jointRSeries_matVars3_singleton,
    coeff_jointRSeries_matVars3_singleton] at h3b
  simp only [zero_mul, mul_zero, zero_add, add_zero] at h3a h3b
  refine ⟨h3a.symm, h3b.symm, ?_⟩
  rw [← h3a, ← h3b]; norm_num

end NonSymmetryChecks

end Papers.arxiv_2305_08871
