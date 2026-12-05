module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Ping Liu, "Stability of the non-Hermitian skin effect",
   arXiv:2308.06124 (v1), https://arxiv.org/abs/2308.06124. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06124.EigenvalueStability

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Perturbed Eigenvector Construction and Recurrence Bounds (Section 4, Part I)

This module constructs the perturbed eigenvectors `\widehat{\mathbf{x}}_k` of
`\widehat{T}_N^{(η, β)}` and establishes the inductive
majorant recurrence bound for Section 4 of Ammari, Barandun, Davies, Hiltunen, and Liu
(`arXiv:2308.06124v1`):

- `Papers.arxiv_2308_06124.abs_eigPolyFactor_le` and
  `Papers.arxiv_2308_06124.abs_scaled_eigPolyFactor_le`: unperturbed bounds
  `\label{equ:boundonp1}` and `\label{equ:eigenvectorstability1}`.
- `Papers.arxiv_2308_06124.perturbedEigvecDelta` and
  `Papers.arxiv_2308_06124.perturbedEigvec`: recursive construction of `δ_j(λ_k)` with
  `δ_0 = sgn(η) * ε` (guaranteeing `perturbedEigvec_ne_zero` unconditionally for `η ≠ 0`, `k ≠ 0`).
- `Papers.arxiv_2308_06124.perturbedCornerToeplitz_mulVec_perturbedEigvec`: proof via
  `Matrix.exists_smul_eq_of_upperHessenberg_mulVec_eq_smul` that `\widehat{\mathbf{x}}_k` solves
  the full `N × N` eigenvalue equation
  `(\widehat{T}_N^{(η, β)} - \widehat{λ}_k I) \widehat{\mathbf{x}}_k = 0`.
- `Papers.arxiv_2308_06124.majorantSeq` and
  `Papers.arxiv_2308_06124.abs_perturbedEigvecDelta_le_majorantSeq`: the three-term majorant
  recurrence `M_j` and the inductive bound `\label{equ:proofeigenvectorstability0}`.
- `Papers.arxiv_2308_06124.errata_delta0_cancellation_counterexample`: explicit `N = 6`
  counterexample showing that the literal `δ_0 = +ε` (`stabilityofskineffect2.tex:606`) can cancel
  `p_0 + δ_0 = 0` when `η < 0`, forcing the recurrence solution to vanish identically.

## Source correspondence

- `\label{equ:boundonp1}`, `\label{equ:eigenvectorstability1}`: `abs_eigPolyFactor_le`,
  `abs_scaled_eigPolyFactor_le`.
- `\label{equ:eigenvectorperturb1}`, `\label{equ:proofeigenvectorstability1}`:
  `perturbedEigvecDelta`, `perturbedEigvec`, `perturbedEigvec_ne_zero`,
  `perturbedCornerToeplitz_mulVec_perturbedEigvec`, `errata_delta0_cancellation_counterexample`.
- `\label{equ:proofeigenvectorstability0}`, `\label{equ:proofvectorstablity1}`: `majorantSeq`,
  `abs_perturbedEigvecDelta_le_majorantSeq`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2308_06124

/-! ### 1. Unperturbed Polynomial Factor Bounds -/

section UnperturbedFactorBounds

/-- Uniform bound `|p_j(λ_k)| ≤ |η| * (1 + √(η / β))`. -/
theorem abs_eigPolyFactor_le (N : ℕ) (η β : ℝ) (k : Fin N) (j : ℕ) :
    |eigPolyFactor N η β k j| ≤ |η| * (1 + Real.sqrt (η / β)) := by
  rw [eigPolyFactor_def]
  set θ1 : ℝ := ((j + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)
  set θ2 : ℝ := (j : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)
  calc |η * Real.sin θ1 - η * Real.sqrt (η / β) * Real.sin θ2|
      ≤ |η * Real.sin θ1| + |η * Real.sqrt (η / β) * Real.sin θ2| := abs_sub _ _
    _ = |η| * |Real.sin θ1| + |η| * Real.sqrt (η / β) * |Real.sin θ2| := by
        simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ |η| * 1 + |η| * Real.sqrt (η / β) * 1 := by
        gcongr
        · exact Real.abs_sin_le_one θ1
        · exact Real.abs_sin_le_one θ2
    _ = |η| * (1 + Real.sqrt (η / β)) := by ring

/-- Scaled unperturbed eigenvector component bound:
`|(-√(η / β))^j * p_j(λ_k)| ≤ (√(η / β))^j * |η| * (1 + √(η / β))`. -/
theorem abs_scaled_eigPolyFactor_le (N : ℕ) (η β : ℝ) (k : Fin N) (j : ℕ) :
    |(-Real.sqrt (η / β)) ^ j * eigPolyFactor N η β k j| ≤
      Real.sqrt (η / β) ^ j * (|η| * (1 + Real.sqrt (η / β))) := by
  rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_eigPolyFactor_le N η β k j)
    (pow_nonneg (Real.sqrt_nonneg _) j)

end UnperturbedFactorBounds

/-! ### 2. Perturbed Eigenvector Construction and Rigidity -/

section PerturbedEigenvectorDefinition

private lemma tridiag_mulVec_row_zero {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin N) (Fin N) ℝ)
    (hzero : ∀ i j : Fin N, i ≠ j → i.1 ≠ j.1 + 1 → i.1 + 1 ≠ j.1 → M i j = 0)
    (v : Fin N → ℝ) :
    (M *ᵥ v) ⟨0, by omega⟩ =
      M ⟨0, by omega⟩ ⟨0, by omega⟩ * v ⟨0, by omega⟩ +
        M ⟨0, by omega⟩ ⟨1, by omega⟩ * v ⟨1, by omega⟩ := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  rw [Finset.sum_eq_single_of_mem i1 (Finset.mem_erase.mpr
    ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega, Finset.mem_univ _⟩)]
  · intro j hjmem hjne
    have h1 : i0 ≠ j := (Finset.mem_erase.mp hjmem).1.symm
    have h2 : i0.1 ≠ j.1 + 1 := by dsimp [i0]; omega
    have h3 : i0.1 + 1 ≠ j.1 := fun h ↦ hjne (Fin.ext (by dsimp [i0, i1] at h ⊢; omega))
    rw [hzero i0 j h1 h2 h3, zero_mul]

private lemma tridiag_mulVec_row_succ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hzero : ∀ i j : Fin N, i ≠ j → i.1 ≠ j.1 + 1 → i.1 + 1 ≠ j.1 → M i j = 0)
    (v : Fin N → ℝ) (m : ℕ) (hm : m + 2 < N) :
    (M *ᵥ v) ⟨m + 1, by omega⟩ =
      M ⟨m + 1, by omega⟩ ⟨m, by omega⟩ * v ⟨m, by omega⟩ +
        M ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ * v ⟨m + 1, by omega⟩ +
        M ⟨m + 1, by omega⟩ ⟨m + 2, hm⟩ * v ⟨m + 2, hm⟩ := by
  let ip : Fin N := ⟨m, by omega⟩
  let ic : Fin N := ⟨m + 1, by omega⟩
  let isuc : Fin N := ⟨m + 2, hm⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ic)]
  have hip_mem : ip ∈ Finset.univ.erase ic :=
    Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [ip, ic] at this; omega, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase ic) _ hip_mem]
  have hisuc_mem : isuc ∈ (Finset.univ.erase ic).erase ip :=
    Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [ip, isuc] at this; omega,
       Finset.mem_erase.mpr
         ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [ic, isuc] at this; omega,
          Finset.mem_univ _⟩⟩
  rw [Finset.sum_eq_single_of_mem isuc hisuc_mem]
  · ring
  · intro j hjmem hjne
    have hjip : j ≠ ip := (Finset.mem_erase.mp hjmem).1
    have h1 : ic ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hjmem).2).1.symm
    have h2 : ic.1 ≠ j.1 + 1 := fun h ↦ hjip (Fin.ext (by dsimp [ip, ic] at h ⊢; omega))
    have h3 : ic.1 + 1 ≠ j.1 := fun h ↦ hjne (Fin.ext (by dsimp [ic, isuc] at h ⊢; omega))
    rw [hzero ic j h1 h2 h3, zero_mul]

/-- Recursive perturbation offsets `δ_j(λ_k)` (`j = 0, ..., N - 1`) determined by
`δ_0 = sgn(η) * ε` (signed to avoid cancelling `p_0` when `η < 0`) and the first `N - 1` rows of
`(\widehat{T}_N^{(η, β)} - \widehat{λ}_k I) \widehat{\mathbf{x}}_k = 0`. -/
noncomputable def perturbedEigvecDelta (N : ℕ) [NeZero N] (η α β : ℝ)
    (εη εα εβ : Fin N → ℝ) (k : Fin N) (lamHat : ℝ) : ℕ → ℝ
  | 0 => (if 0 ≤ η then 1 else -1) * perturbationLevel εη εα εβ
  | 1 =>
    if hN : 2 ≤ N then
      -((α + η + εα ⟨0, by omega⟩ - lamHat) *
          (eigPolyFactor N η β k 0 +
            (if 0 ≤ η then 1 else -1) * perturbationLevel εη εα εβ) +
        (β + εβ ⟨0, by omega⟩) * Real.sqrt (η / β) * eigPolyFactor N η β k 1) /
        ((β + εβ ⟨0, by omega⟩) * Real.sqrt (η / β))
    else 0
  | j + 2 =>
    if hj : j + 2 < N then
      -((η + εη ⟨j + 1, by omega⟩) *
          (eigPolyFactor N η β k j + perturbedEigvecDelta N η α β εη εα εβ k lamHat j) +
        (α + εα ⟨j + 1, by omega⟩ - lamHat) * Real.sqrt (η / β) *
          (eigPolyFactor N η β k (j + 1) +
            perturbedEigvecDelta N η α β εη εα εβ k lamHat (j + 1)) +
        (β + εβ ⟨j + 1, by omega⟩) * Real.sqrt (η / β) ^ 2 * eigPolyFactor N η β k (j + 2)) /
        ((β + εβ ⟨j + 1, by omega⟩) * Real.sqrt (η / β) ^ 2)
    else 0

/-- Base case `δ_0 = (if 0 ≤ η then 1 else -1) * ε`. -/
theorem perturbedEigvecDelta_zero (N : ℕ) [NeZero N] (η α β : ℝ)
    (εη εα εβ : Fin N → ℝ) (k : Fin N) (lamHat : ℝ) :
    perturbedEigvecDelta N η α β εη εα εβ k lamHat 0 =
      (if 0 ≤ η then 1 else -1) * perturbationLevel εη εα εβ := by
  unfold perturbedEigvecDelta; rfl

/-- Absolute value of `δ_0` equals `perturbationLevel εη εα εβ`. -/
@[simp]
theorem abs_perturbedEigvecDelta_zero (N : ℕ) [NeZero N] (η α β : ℝ)
    (εη εα εβ : Fin N → ℝ) (k : Fin N) (lamHat : ℝ) :
    |perturbedEigvecDelta N η α β εη εα εβ k lamHat 0| = perturbationLevel εη εα εβ := by
  rw [perturbedEigvecDelta_zero, abs_mul, abs_of_nonneg (perturbationLevel_nonneg εη εα εβ)]
  split_ifs <;> simp

/-- Step `j = 1` formula for `perturbedEigvecDelta` when `2 ≤ N`. -/
theorem perturbedEigvecDelta_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (η α β : ℝ)
    (εη εα εβ : Fin N → ℝ) (k : Fin N) (lamHat : ℝ) :
    perturbedEigvecDelta N η α β εη εα εβ k lamHat 1 =
      -((α + η + εα ⟨0, by omega⟩ - lamHat) *
          (eigPolyFactor N η β k 0 +
            (if 0 ≤ η then 1 else -1) * perturbationLevel εη εα εβ) +
        (β + εβ ⟨0, by omega⟩) * Real.sqrt (η / β) * eigPolyFactor N η β k 1) /
        ((β + εβ ⟨0, by omega⟩) * Real.sqrt (η / β)) := by
  simp [perturbedEigvecDelta, hN]

/-- Inductive step `j + 2 < N` formula for `perturbedEigvecDelta`. -/
theorem perturbedEigvecDelta_succ_succ {N : ℕ} [NeZero N] (η α β : ℝ)
    (εη εα εβ : Fin N → ℝ) (k : Fin N) (lamHat : ℝ) {j : ℕ} (hj : j + 2 < N) :
    perturbedEigvecDelta N η α β εη εα εβ k lamHat (j + 2) =
      -((η + εη ⟨j + 1, by omega⟩) *
          (eigPolyFactor N η β k j + perturbedEigvecDelta N η α β εη εα εβ k lamHat j) +
        (α + εα ⟨j + 1, by omega⟩ - lamHat) * Real.sqrt (η / β) *
          (eigPolyFactor N η β k (j + 1) +
            perturbedEigvecDelta N η α β εη εα εβ k lamHat (j + 1)) +
        (β + εβ ⟨j + 1, by omega⟩) * Real.sqrt (η / β) ^ 2 * eigPolyFactor N η β k (j + 2)) /
        ((β + εβ ⟨j + 1, by omega⟩) * Real.sqrt (η / β) ^ 2) := by
  simp [perturbedEigvecDelta, hj]

/-- The perturbed eigenvector `\widehat{\mathbf{x}}_k`:
entry `j` equals `(√(η / β))^j * (p_j(λ_k) + δ_j(λ_k))`. -/
noncomputable def perturbedEigvec (N : ℕ) [NeZero N] (η α β : ℝ)
    (εη εα εβ : Fin N → ℝ) (k : Fin N) (lamHat : ℝ) : Fin N → ℝ :=
  fun j ↦ (Real.sqrt (η / β)) ^ j.1 *
    (eigPolyFactor N η β k j.1 + perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1)

/-- Entrywise unfolding lemma for `perturbedEigvec`. -/
theorem perturbedEigvec_apply (N : ℕ) [NeZero N] (η α β : ℝ)
    (εη εα εβ : Fin N → ℝ) (k : Fin N) (lamHat : ℝ) (j : Fin N) :
    perturbedEigvec N η α β εη εα εβ k lamHat j =
      (Real.sqrt (η / β)) ^ j.1 *
        (eigPolyFactor N η β k j.1 + perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1) := by
  rfl

/-- Entry `0` of `perturbedEigvec` equals `p_0(λ_k) + sgn(η) * ε`. -/
theorem perturbedEigvec_zero (N : ℕ) [NeZero N] (η α β : ℝ)
    (εη εα εβ : Fin N → ℝ) (k : Fin N) (lamHat : ℝ) :
    perturbedEigvec N η α β εη εα εβ k lamHat 0 =
      eigPolyFactor N η β k 0 + (if 0 ≤ η then 1 else -1) * perturbationLevel εη εα εβ := by
  rw [perturbedEigvec_apply, Fin.val_zero, pow_zero, one_mul, perturbedEigvecDelta_zero]

/-- `perturbedEigvec` is unconditionally nonzero for `η ≠ 0` and `k.1 ≠ 0`, because
`|p_0(λ_k) + δ_0| = |η| * sin (k π / N) + ε > 0`. -/
theorem perturbedEigvec_ne_zero {N : ℕ} [NeZero N] {η α β : ℝ} (hη : η ≠ 0)
    (εη εα εβ : Fin N → ℝ) {k : Fin N} (hk : k.1 ≠ 0) (lamHat : ℝ) :
    perturbedEigvec N η α β εη εα εβ k lamHat ≠ 0 := by
  have hε := perturbationLevel_nonneg εη εα εβ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hθ_pos : 0 < (k.1 : ℝ) * Real.pi / (N : ℝ) := by
    have hkpos : (0 : ℝ) < k.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    positivity
  have hθ_lt : (k.1 : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
    have hklt : (k.1 : ℝ) < N := Nat.cast_lt.mpr k.2
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin ((k.1 : ℝ) * Real.pi / (N : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hp0 : eigPolyFactor N η β k 0 = η * Real.sin ((k.1 : ℝ) * Real.pi / (N : ℝ)) := by
    simp [eigPolyFactor_def]
  intro heq
  have h0 := congrFun heq 0
  rw [perturbedEigvec_zero, Pi.zero_apply, hp0] at h0
  rcases lt_or_gt_of_ne hη with hηn | hηp
  · have hnot : ¬ 0 ≤ η := not_le.mpr hηn
    simp only [hnot, ↓reduceIte, neg_one_mul] at h0
    linarith [mul_neg_of_neg_of_pos hηn hsin]
  · have hle : 0 ≤ η := le_of_lt hηp
    simp only [hle, ↓reduceIte, one_mul] at h0
    linarith [mul_pos hηp hsin]

private noncomputable def lastRowDiagMod {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    (lamHat : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 = N then (if i = j then lamHat else 0) else T i j

private lemma lastRowDiagMod_upperHessenberg {N : ℕ} {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : T.IsTridiagonal) (hsup : ∀ i : Fin (N - 1), T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0)
    (lamHat : ℝ) :
    (∀ i j : Fin N, i.1 + 1 < j.1 → lastRowDiagMod T lamHat i j = 0) ∧
      (∀ i : Fin (N - 1),
        lastRowDiagMod T lamHat ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [lastRowDiagMod, Matrix.of_apply]
    by_cases hiN : i.1 + 1 = N
    · exfalso; omega
    · simp [hiN, Matrix.isTridiagonal_iff.mp hT i j (Or.inl hij)]
  · have hiN : i.1 + 1 ≠ N := by omega
    simpa [lastRowDiagMod, Matrix.of_apply, hiN] using hsup i

private lemma lastRowDiagMod_mulVec_eq {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (lamHat : ℝ)
    (v : Fin N → ℝ) (hv : ∀ i : Fin N, i.1 + 1 ≠ N → (T *ᵥ v) i = lamHat * v i) :
    lastRowDiagMod T lamHat *ᵥ v = lamHat • v := by
  ext i
  by_cases hiN : i.1 + 1 = N
  · simp only [Matrix.mulVec, dotProduct, lastRowDiagMod, Matrix.of_apply, hiN, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  · simpa [Matrix.mulVec, dotProduct, lastRowDiagMod, Matrix.of_apply, hiN] using hv i hiN

/-- For any eigenvalue `lamHat` of `\widehat{T}_N^{(η, β)}`
(`det (\widehat{T}_N^{(η, β)} - lamHat I) = 0`) and `0 < η * β`, `ε < min |β| |η|`, the vector
`\widehat{\mathbf{x}}_k` solves the full `N × N` homogeneous linear system
`(\widehat{T}_N^{(η, β)} - lamHat I) \widehat{\mathbf{x}}_k = 0`. -/
theorem perturbedCornerToeplitz_mulVec_perturbedEigvec {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {η α β : ℝ} (hηβ : 0 < η * β) {εη εα εβ : Fin N → ℝ}
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|)
    (k : Fin N) {lamHat : ℝ}
    (hdet : (perturbedCornerToeplitz N η α β η β εη εα εβ -
      algebraMap ℝ (Matrix (Fin N) (Fin N) ℝ) lamHat).det = 0) :
    (perturbedCornerToeplitz N η α β η β εη εα εβ -
      algebraMap ℝ (Matrix (Fin N) (Fin N) ℝ) lamHat) *ᵥ
      perturbedEigvec N η α β εη εα εβ k lamHat = 0 := by
  set T := perturbedCornerToeplitz N η α β η β εη εα εβ
  set x := perturbedEigvec N η α β εη εα εβ k lamHat
  have hT_trid : T.IsTridiagonal := isTridiagonal_perturbedCornerToeplitz N η α β η β εη εα εβ
  have hT_zero : ∀ i j : Fin N, i ≠ j → i.1 ≠ j.1 + 1 → i.1 + 1 ≠ j.1 → T i j = 0 :=
    fun i j hij h1 h2 ↦
      Matrix.isTridiagonal_iff.mp hT_trid i j (by have := Fin.val_ne_of_ne hij; omega)
  have hs_pos : 0 < Real.sqrt (η / β) := Real.sqrt_pos.mpr (by
    rcases mul_pos_iff.mp hηβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h1 h2
    · exact div_pos_of_neg_of_neg h1 h2)
  have hs_ne : Real.sqrt (η / β) ≠ 0 := ne_of_gt hs_pos
  have hsup_ne : ∀ j : Fin (N - 1), β + εβ ⟨j.1, by omega⟩ ≠ 0 := fun j ↦ by
    have hlt : |εβ ⟨j.1, by omega⟩| < |β| :=
      lt_of_le_of_lt (abs_le_perturbationLevel εη εα εβ ⟨j.1, by omega⟩).2.2
        (lt_of_lt_of_le hε_lt (min_le_left _ _))
    intro h0
    have : |εβ ⟨j.1, by omega⟩| = |β| := by rw [eq_neg_of_add_eq_zero_right h0, abs_neg]
    linarith
  have hsuper : ∀ i : Fin (N - 1), T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0 := fun i ↦ by
    have hij : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨i.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have h1 : (i.1 : ℕ) ≠ (i.1 + 1) + 1 := by omega
    simp [T, perturbedCornerToeplitz_apply, hij, h1, hsup_ne i]
  have hscal : ∀ v : Fin N → ℝ, algebraMap ℝ (Matrix (Fin N) (Fin N) ℝ) lamHat *ᵥ v = lamHat • v :=
    fun v ↦ by ext i; simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hw_mv : T *ᵥ w = lamHat • w := by
    rw [Matrix.sub_mulVec, hscal] at hw_ker
    exact sub_eq_zero.mp hw_ker
  obtain ⟨hband', hsuper'⟩ := lastRowDiagMod_upperHessenberg hT_trid hsuper lamHat
  have hw' := lastRowDiagMod_mulVec_eq T lamHat w fun i _ ↦ congrFun hw_mv i
  have hx' := lastRowDiagMod_mulVec_eq T lamHat x fun i hiN ↦ by
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hieq, tridiag_mulVec_row_zero hN T hT_zero x]
      have h00 : T ⟨0, by omega⟩ ⟨0, by omega⟩ = α + η + εα ⟨0, by omega⟩ := by
        simp [T, perturbedCornerToeplitz_apply]; omega
      have h01 : T ⟨0, by omega⟩ ⟨1, by omega⟩ = β + εβ ⟨0, by omega⟩ := by
        simp [T, perturbedCornerToeplitz_apply]
      rw [h00, h01]
      simp only [x, perturbedEigvec_apply, pow_zero, one_mul, pow_one,
        perturbedEigvecDelta_zero N, perturbedEigvecDelta_one hN]
      have hsup0 : β + εβ ⟨0, by omega⟩ ≠ 0 := hsup_ne ⟨0, by omega⟩
      field_simp; ring
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hr2 : r + 2 < N := by omega
      have hieq : i = ⟨r + 1, by omega⟩ := Fin.ext hr
      rw [hieq, tridiag_mulVec_row_succ T hT_zero x r hr2]
      have hp_ne : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨r, by omega⟩ := Fin.ne_of_val_ne (by simp)
      have hs_ne' : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨r + 2, hr2⟩ := Fin.ne_of_val_ne (by simp)
      have hsub : T ⟨r + 1, by omega⟩ ⟨r, by omega⟩ = η + εη ⟨r + 1, by omega⟩ := by
        simp [T, perturbedCornerToeplitz_apply, hp_ne]
      have hdiag : T ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩ = α + εα ⟨r + 1, by omega⟩ := by
        have hrN : r + 1 + 1 ≠ N := by omega
        simp [T, perturbedCornerToeplitz_apply, hrN]
      have hsup : T ⟨r + 1, by omega⟩ ⟨r + 2, hr2⟩ = β + εβ ⟨r + 1, by omega⟩ := by
        simp [T, perturbedCornerToeplitz_apply, hs_ne']
      rw [hsub, hdiag, hsup]
      simp only [x, perturbedEigvec_apply,
        perturbedEigvecDelta_succ_succ η α β εη εα εβ k lamHat hr2]
      set s : ℝ := Real.sqrt (η / β)
      rw [pow_succ s r, show s ^ (r + 2) = s ^ r * s ^ 2 by rw [pow_succ, pow_succ]; ring]
      have hsupr : β + εβ ⟨r + 1, by omega⟩ ≠ 0 := hsup_ne ⟨r + 1, by omega⟩
      field_simp; ring
  obtain ⟨c, hc⟩ :=
    Matrix.exists_smul_eq_of_upperHessenberg_mulVec_eq_smul hband' hsuper' hx' hw' hw_ne
  rw [Matrix.sub_mulVec, hscal, show T *ᵥ x = lamHat • x by
    rw [hc, Matrix.mulVec_smul, hw_mv, smul_comm], sub_self]

/-- Explicit `N = 6` counterexample (`η = -1, α = 3, β = -2, ε = 1/2 < min |β| |η|, k = 1`)
showing that the literal initialization `δ_0 = +ε` (`stabilityofskineffect2.tex:606`) cancels
`p_0(λ_k) + ε = 0`, forcing every solution of the first `N - 1` recurrence rows to vanish
identically (`v = 0`), whereas the signed choice `δ_0 = sgn(η) * ε` produces a genuine nonzero
eigenvector for the same eigenvalue `lamHat`. -/
theorem errata_delta0_cancellation_counterexample :
    let εη : Fin 6 → ℝ := 0
    let εα : Fin 6 → ℝ := fun _ ↦ 1 / 2
    let εβ : Fin 6 → ℝ := 0
    let T := perturbedCornerToeplitz 6 (-1) 3 (-2) (-1) (-2) εη εα εβ
    let k : Fin 6 := ⟨1, by decide⟩
    let lamHat : ℝ := signedUnperturbedEig 6 (-1) 3 (-2) k + 1 / 2
    ((-1 : ℝ) + 3 + (-2) = 0 ∧ (0 : ℝ) < (-1) * (-2)) ∧
      perturbationLevel εη εα εβ = 1 / 2 ∧
      perturbationLevel εη εα εβ < min |(-2 : ℝ)| |(-1 : ℝ)| ∧
      (T - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) lamHat).det = 0 ∧
      eigPolyFactor 6 (-1) (-2) k 0 + perturbationLevel εη εα εβ = 0 ∧
      (∀ v : Fin 6 → ℝ,
        v 0 = eigPolyFactor 6 (-1) (-2) k 0 + perturbationLevel εη εα εβ →
        (∀ j : Fin 5, (T *ᵥ v) ⟨j.1, by omega⟩ = lamHat * v ⟨j.1, by omega⟩) →
        v = 0) ∧
      (perturbedEigvec 6 (-1) 3 (-2) εη εα εβ k lamHat ≠ 0 ∧
        T *ᵥ perturbedEigvec 6 (-1) 3 (-2) εη εα εβ k lamHat =
          lamHat • perturbedEigvec 6 (-1) 3 (-2) εη εα εβ k lamHat) := by
  dsimp only
  set εη : Fin 6 → ℝ := 0
  set εα : Fin 6 → ℝ := fun _ ↦ 1 / 2
  set εβ : Fin 6 → ℝ := 0
  set T := perturbedCornerToeplitz 6 (-1) 3 (-2) (-1) (-2) εη εα εβ
  set k : Fin 6 := ⟨1, by decide⟩
  set lamHat : ℝ := signedUnperturbedEig 6 (-1) 3 (-2) k + 1 / 2
  have hε_eq : perturbationLevel εη εα εβ = 1 / 2 := by
    apply le_antisymm
    · rw [perturbationLevel_def]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      dsimp [εη, εα, εβ]; norm_num
    · have h0 := (abs_le_perturbationLevel εη εα εβ 0).2.1
      have habs : |εα 0| = 1 / 2 := by dsimp [εα]; norm_num
      rw [habs] at h0; exact h0
  have hε_lt : perturbationLevel εη εα εβ < min |(-2 : ℝ)| |(-1 : ℝ)| := by
    rw [hε_eq]; norm_num
  have hp0 : eigPolyFactor 6 (-1) (-2) k 0 = -1 / 2 := by
    have hang : (((0 + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / ((6 : ℕ) : ℝ)) = Real.pi / 6 := by
      dsimp [k]; norm_num
    rw [eigPolyFactor_def, hang, Real.sin_pi_div_six]
    simp
    ring
  have hT_eq : T = cornerPerturbedToeplitz 6 (-1) 3 (-2) (-1) (-2) +
      (1 / 2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    ext i j
    simp only [T, perturbedCornerToeplitz_apply, Matrix.add_apply, cornerPerturbedToeplitz_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, εη, εα, εβ, Pi.zero_apply]
    split_ifs <;> ring
  have hscal : ∀ v : Fin 6 → ℝ, algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) lamHat *ᵥ v = lamHat • v :=
    fun v ↦ by ext i; simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
  have hu_mv : T *ᵥ unperturbedEigvec 6 (-1) (-2) k = lamHat • unperturbedEigvec 6 (-1) (-2) k := by
    rw [hT_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      cornerPerturbedToeplitz_mulVec_unperturbedEigvec (by decide) (by norm_num) (by decide),
      add_smul]
  have hdet : (T - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) lamHat).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨unperturbedEigvec 6 (-1) (-2) k, unperturbedEigvec_ne_zero (by norm_num) (by decide), ?_⟩
    rw [Matrix.sub_mulVec, hscal, hu_mv, sub_self]
  refine ⟨⟨by norm_num, by norm_num⟩, hε_eq, hε_lt, hdet, by rw [hp0, hε_eq]; ring, ?_, ?_⟩
  · intro v hv0 hrows
    have hsuper : ∀ i : Fin 5, T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0 := fun i ↦ by
      have hij : (⟨i.1, by omega⟩ : Fin 6) ≠ ⟨i.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by simp)
      have h1 : (i.1 : ℕ) ≠ (i.1 + 1) + 1 := by omega
      simp [T, perturbedCornerToeplitz_apply, hij, h1, εβ]
    obtain ⟨hband', hsuper'⟩ := lastRowDiagMod_upperHessenberg
      (isTridiagonal_perturbedCornerToeplitz 6 (-1) 3 (-2) (-1) (-2) εη εα εβ) hsuper lamHat
    have hv' := lastRowDiagMod_mulVec_eq T lamHat v fun i hiN ↦ hrows ⟨i.1, by omega⟩
    have hv0' : v 0 = 0 := by rw [hv0, hp0, hε_eq]; ring
    exact Matrix.eq_zero_of_upperHessenberg_mulVec_eq_smul_of_apply_zero hband' hsuper' hv'
      fun _ ↦ hv0'
  · refine ⟨perturbedEigvec_ne_zero (by norm_num) εη εα εβ (by decide) lamHat, ?_⟩
    have hker := perturbedCornerToeplitz_mulVec_perturbedEigvec (by decide)
      (by norm_num : (0 : ℝ) < (-1) * (-2)) hε_lt k hdet
    rw [Matrix.sub_mulVec, hscal] at hker
    exact sub_eq_zero.mp hker

end PerturbedEigenvectorDefinition

/-! ### 3. Three-Term Majorant Recurrence `M_j` -/

section MajorantRecurrence

/-- The majorant sequence `M_j` defined recursively by `M_0 = 1`, `M_1 = recurrenceInitOne`, and
`M_{j + 2} = 2 * B_k * M_{j + 1} + M_j + C_3`. -/
noncomputable def majorantSeq (N : ℕ) (η β ε : ℝ) (k : Fin N) : ℕ → ℝ
  | 0 => 1
  | 1 => recurrenceInitOne N η β ε k
  | j + 2 =>
    2 * recurrenceHalfCoeff N η β ε k * majorantSeq N η β ε k (j + 1) +
      majorantSeq N η β ε k j + eigvecStabConstThree η β ε

/-- `majorantSeq` at `0` equals `1`. -/
@[simp]
theorem majorantSeq_zero (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    majorantSeq N η β ε k 0 = 1 := by
  unfold majorantSeq; rfl

/-- `majorantSeq` at `1` equals `recurrenceInitOne`. -/
@[simp]
theorem majorantSeq_one (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    majorantSeq N η β ε k 1 = recurrenceInitOne N η β ε k := by
  unfold majorantSeq; rfl

/-- Recurrence step for `majorantSeq`. -/
@[simp]
theorem majorantSeq_succ_succ (N : ℕ) (η β ε : ℝ) (k : Fin N) (j : ℕ) :
    majorantSeq N η β ε k (j + 2) =
      2 * recurrenceHalfCoeff N η β ε k * majorantSeq N η β ε k (j + 1) +
        majorantSeq N η β ε k j + eigvecStabConstThree η β ε := by
  conv_lhs => unfold majorantSeq

/-- `eigvecStabConstTwo` is at least `1` whenever `0 < η * β` and `0 ≤ ε`. -/
theorem one_le_eigvecStabConstTwo {η β ε : ℝ} (hηβ : 0 < η * β) (hε : 0 ≤ ε) :
    1 ≤ eigvecStabConstTwo η β ε := by
  rw [eigvecStabConstTwo_def, eigStabConstSharp_def]
  have hβ : 0 < β * η := by linarith [mul_comm β η]
  have hdiv : 0 ≤ 2 * (|β| + |η| + ε) / Real.sqrt (β * η) := by positivity
  linarith

/-- `eigvecStabConstThree` is nonnegative whenever `0 < η * β` and `0 ≤ ε`. -/
theorem eigvecStabConstThree_nonneg {η β ε : ℝ} (hηβ : 0 < η * β) (hε : 0 ≤ ε) :
    0 ≤ eigvecStabConstThree η β ε := by
  rw [eigvecStabConstThree_def]
  have hc2 := one_le_eigvecStabConstTwo hηβ hε
  have hs := Real.sqrt_nonneg (η / β)
  positivity

/-- `recurrenceHalfCoeff` is nonnegative whenever `0 < η * β` and `0 ≤ ε`. -/
theorem recurrenceHalfCoeff_nonneg (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β) (hε : 0 ≤ ε) (k : Fin N) :
    0 ≤ recurrenceHalfCoeff N η β ε k := by
  rw [recurrenceHalfCoeff_def]
  have hc2 := one_le_eigvecStabConstTwo hηβ hε
  have h1 : 0 ≤ |Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ))| := abs_nonneg _
  have h2 : 0 ≤ eigvecStabConstTwo η β ε * ε / Real.sqrt (η * β) := by positivity
  linarith

/-- `recurrenceInitOne` is nonnegative whenever `0 < η * β` and `0 ≤ ε`. -/
theorem recurrenceInitOne_nonneg (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β) (hε : 0 ≤ ε) (k : Fin N) :
    0 ≤ recurrenceInitOne N η β ε k := by
  rw [recurrenceInitOne_def]
  have hc2 := one_le_eigvecStabConstTwo hηβ hε
  have hb := recurrenceHalfCoeff_nonneg N hηβ hε k
  have hs := Real.sqrt_nonneg (η / β)
  positivity

/-- Every term of `majorantSeq` is nonnegative when `0 < η * β` and `0 ≤ ε`. -/
theorem majorantSeq_nonneg (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β) (hε : 0 ≤ ε) (k : Fin N)
    (j : ℕ) : 0 ≤ majorantSeq N η β ε k j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | r
    · simp
    · simpa using recurrenceInitOne_nonneg N hηβ hε k
    · change 0 ≤ majorantSeq N η β ε k (r + 2)
      rw [majorantSeq_succ_succ]
      have hb := recurrenceHalfCoeff_nonneg N hηβ hε k
      have hc3 := eigvecStabConstThree_nonneg hηβ hε
      have h1 := ih (r + 1) (by omega)
      have h0 := ih r (by omega)
      positivity

private lemma sqrt_div_sq_of_mul_pos {η β : ℝ} (hηβ : 0 < η * β) :
    Real.sqrt (η / β) ^ 2 = |η| / |β| := by
  have hdiv_nonneg : 0 ≤ η / β := by
    rcases mul_pos_iff.mp hηβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg (le_of_lt h1) (le_of_lt h2)
    · rw [← neg_div_neg_eq]
      exact div_nonneg (neg_nonneg.mpr (le_of_lt h1)) (neg_nonneg.mpr (le_of_lt h2))
  rw [Real.sq_sqrt hdiv_nonneg]
  rcases mul_pos_iff.mp hηβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1, abs_of_pos h2]
  · rw [abs_of_neg h1, abs_of_neg h2, neg_div_neg_eq]

private lemma sqrt_mul_div_sqrt_div {η β : ℝ} (hηβ : 0 < η * β) :
    Real.sqrt (η * β) / Real.sqrt (η / β) = |β| := by
  rcases mul_pos_iff.mp hηβ with ⟨hηp, hβp⟩ | ⟨hηn, hβn⟩
  · rw [abs_of_pos hβp, Real.sqrt_mul (le_of_lt hηp), Real.sqrt_div (le_of_lt hηp)]
    have hsη : Real.sqrt η ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hηp)
    have hsβ : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβp)
    field_simp [hsη, hsβ]; exact Real.sq_sqrt (le_of_lt hβp)
  · rw [abs_of_neg hβn, show η * β = (-η) * (-β) by ring, show η / β = (-η) / (-β) by ring,
      Real.sqrt_mul (by linarith), Real.sqrt_div (by linarith)]
    have hsη : Real.sqrt (-η) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hηn))
    have hsβ : Real.sqrt (-β) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hβn))
    field_simp [hsη, hsβ]; exact Real.sq_sqrt (by linarith)

private lemma eigPolyFactor_row_zero {N : ℕ} (hN : 2 ≤ N) {η α β : ℝ} (hηβ : 0 < η * β)
    {k : Fin N} (hk : k.1 ≠ 0) :
    (α + η - signedUnperturbedEig N η α β k) * eigPolyFactor N η β k 0 +
      β * Real.sqrt (η / β) * eigPolyFactor N η β k 1 = 0 := by
  have hrow := congrFun
    (cornerPerturbedToeplitz_mulVec_unperturbedEigvec (α := α) hN hηβ hk) ⟨0, by omega⟩
  rw [tridiag_mulVec_row_zero hN (cornerPerturbedToeplitz N η α β η β)
    (fun i j hij h1 h2 ↦ by simp [cornerPerturbedToeplitz_apply, hij, h1, h2])] at hrow
  have hc00 : cornerPerturbedToeplitz N η α β η β ⟨0, by omega⟩ ⟨0, by omega⟩ = α + η := by
    simp [cornerPerturbedToeplitz_apply]; omega
  have hc01 : cornerPerturbedToeplitz N η α β η β ⟨0, by omega⟩ ⟨1, by omega⟩ = β := by
    simp [cornerPerturbedToeplitz_apply]
  rw [hc00, hc01] at hrow
  simp only [unperturbedEigvec_def, hk, ↓reduceIte, pow_zero, one_mul, pow_one,
    Pi.smul_apply, smul_eq_mul] at hrow
  linear_combination hrow

private lemma eigPolyFactor_row_succ {N : ℕ} (hN : 2 ≤ N) {η α β : ℝ} (hηβ : 0 < η * β)
    {k : Fin N} (hk : k.1 ≠ 0) {r : ℕ} (hr : r + 2 < N) :
    η * eigPolyFactor N η β k r +
      (α - signedUnperturbedEig N η α β k) * Real.sqrt (η / β) *
        eigPolyFactor N η β k (r + 1) +
      β * Real.sqrt (η / β) ^ 2 * eigPolyFactor N η β k (r + 2) = 0 := by
  set s : ℝ := Real.sqrt (η / β)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    rcases mul_pos_iff.mp hηβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h1 h2
    · exact div_pos_of_neg_of_neg h1 h2)
  have hrN : r + 1 + 1 ≠ N := by omega
  have hp_ne : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨r, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have hs_ne' : (⟨r + 1, by omega⟩ : Fin N) ≠ ⟨r + 2, hr⟩ := Fin.ne_of_val_ne (by simp)
  have hrow := congrFun
    (cornerPerturbedToeplitz_mulVec_unperturbedEigvec (α := α) hN hηβ hk) ⟨r + 1, by omega⟩
  rw [tridiag_mulVec_row_succ (cornerPerturbedToeplitz N η α β η β)
    (fun i j hij h1 h2 ↦ by simp [cornerPerturbedToeplitz_apply, hij, h1, h2]) _ r hr] at hrow
  have hc_sub : cornerPerturbedToeplitz N η α β η β ⟨r + 1, by omega⟩ ⟨r, by omega⟩ = η := by
    simp [cornerPerturbedToeplitz_apply, hp_ne]
  have hc_diag :
      cornerPerturbedToeplitz N η α β η β ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩ = α := by
    simp [cornerPerturbedToeplitz_apply, hrN]
  have hc_sup : cornerPerturbedToeplitz N η α β η β ⟨r + 1, by omega⟩ ⟨r + 2, hr⟩ = β := by
    simp [cornerPerturbedToeplitz_apply, hs_ne']
  rw [hc_sub, hc_diag, hc_sup] at hrow
  simp only [unperturbedEigvec_def, hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hrow
  have hfac : s ^ r * (η * eigPolyFactor N η β k r +
      (α - signedUnperturbedEig N η α β k) * s * eigPolyFactor N η β k (r + 1) +
      β * s ^ 2 * eigPolyFactor N η β k (r + 2)) = 0 := by
    have hrow' : η * (s ^ r * eigPolyFactor N η β k r) +
        α * (s ^ (r + 1) * eigPolyFactor N η β k (r + 1)) +
        β * (s ^ (r + 2) * eigPolyFactor N η β k (r + 2)) -
        signedUnperturbedEig N η α β k * (s ^ (r + 1) * eigPolyFactor N η β k (r + 1)) = 0 := by
      dsimp [s]; linear_combination hrow
    rw [pow_succ s r, show s ^ (r + 2) = s ^ r * s ^ 2 by rw [pow_succ, pow_succ]; ring] at hrow'
    linear_combination hrow'
  exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero r (ne_of_gt hs_pos))

/-- Inductive majorant bound `\label{equ:proofeigenvectorstability0}`:
`|δ_j(λ_k)| ≤ (|β| * (|η| + ε) / ((|β| - ε) * |η|))^j * M_j * ε` for all `j < N`. -/
theorem abs_perturbedEigvecDelta_le_majorantSeq {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {η α β : ℝ} (hηβ : 0 < η * β) {εη εα εβ : Fin N → ℝ}
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|)
    {k : Fin N} (hk : k.1 ≠ 0) {lamHat : ℝ}
    (heig : |lamHat - signedUnperturbedEig N η α β k| ≤
      eigvecStabConstTwo η β (perturbationLevel εη εα εβ) * perturbationLevel εη εα εβ)
    (j : ℕ) (hj : j < N) :
    let ε := perturbationLevel εη εα εβ
    let ρ := |β| * (|η| + ε) / ((|β| - ε) * |η|)
    |perturbedEigvecDelta N η α β εη εα εβ k lamHat j| ≤
      ρ ^ j * majorantSeq N η β ε k j * ε := by
  dsimp only
  set ε := perturbationLevel εη εα εβ
  set ρ := |β| * (|η| + ε) / ((|β| - ε) * |η|)
  set s := Real.sqrt (η / β)
  set c2 := eigvecStabConstTwo η β ε
  set C := |Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ))|
  set p := eigPolyFactor N η β k
  set δ := perturbedEigvecDelta N η α β εη εα εβ k lamHat
  set M := majorantSeq N η β ε k
  have hε_nonneg : 0 ≤ ε := perturbationLevel_nonneg εη εα εβ
  have hη_pos : 0 < |η| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_pos : 0 < |β| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_sub_pos : 0 < |β| - ε := by linarith [lt_of_lt_of_le hε_lt (min_le_left _ _)]
  have hs_sq : s ^ 2 = |η| / |β| := sqrt_div_sq_of_mul_pos hηβ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    rcases mul_pos_iff.mp hηβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h1 h2
    · exact div_pos_of_neg_of_neg h1 h2)
  have hη_eq : |η| = |β| * s ^ 2 := by rw [hs_sq]; field_simp [ne_of_gt hβ_pos]
  have hρ_ge_one : 1 ≤ ρ := by
    rw [show ρ = |β| * (|η| + ε) / ((|β| - ε) * |η|) from rfl,
      le_div_iff₀ (mul_pos hβ_sub_pos hη_pos), one_mul]
    nlinarith
  have hρ_nonneg : 0 ≤ ρ := le_trans zero_le_one hρ_ge_one
  have hβ_ratio_le_ρ : |β| / (|β| - ε) ≤ ρ := by
    calc |β| / (|β| - ε) = |β| * |η| / ((|β| - ε) * |η|) := by field_simp [ne_of_gt hη_pos]
      _ ≤ |β| * (|η| + ε) / ((|β| - ε) * |η|) := by gcongr; linarith
  have hc2_ge_one : 1 ≤ c2 := one_le_eigvecStabConstTwo hηβ hε_nonneg
  have hlam_diff : ∀ i : Fin N,
      |α + εα i - lamHat| ≤ 2 * Real.sqrt (η * β) * C + 2 * c2 * ε := fun i ↦ by
    have hsign : |(if 0 < η then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    set t := 2 * (if 0 < η then (1 : ℝ) else -1) * Real.sqrt (η * β) *
      Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ))
    have ht_abs : |t| = 2 * Real.sqrt (η * β) * C := by
      dsimp [t, C]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, hsign,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_one]
    have hdecomp : α + εα i - lamHat =
        -t + εα i - (lamHat - signedUnperturbedEig N η α β k) := by
      dsimp [t]; simp only [signedUnperturbedEig_def, hk, ↓reduceIte]; ring
    have hεα := (abs_le_perturbationLevel εη εα εβ i).2.1
    have h1 : |-t + εα i| ≤ 2 * Real.sqrt (η * β) * C + ε := by
      calc |-t + εα i| ≤ |-t| + |εα i| := abs_add_le _ _
        _ ≤ 2 * Real.sqrt (η * β) * C + ε := by rw [abs_neg, ht_abs]; gcongr
    have h2 : |α + εα i - lamHat| ≤ 2 * Real.sqrt (η * β) * C + ε + c2 * ε := by
      rw [hdecomp]; exact le_trans (abs_sub _ _) (add_le_add h1 heig)
    nlinarith [mul_le_mul_of_nonneg_right hc2_ge_one hε_nonneg]
  have hsup_lb : ∀ i : Fin N, |β| - ε ≤ |β + εβ i| := fun i ↦ by
    have htri := abs_sub_abs_le_abs_sub β (-εβ i)
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith [(abs_le_perturbationLevel εη εα εβ i).2.2]
  have hb_eq : 2 * recurrenceHalfCoeff N η β ε k =
      (2 * Real.sqrt (η * β) * C + 2 * c2 * ε) / (|β| * s) := by
    rw [recurrenceHalfCoeff_def]
    have hratio : Real.sqrt (η * β) / s = |β| := sqrt_mul_div_sqrt_div hηβ
    have hβs : |β| * s ≠ 0 := mul_ne_zero (ne_of_gt hβ_pos) (ne_of_gt hs_pos)
    calc 2 * (|Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ))| + c2 * ε / Real.sqrt (η * β))
        = 2 * (C + c2 * ε / (|β| * s)) := by
            rw [← hratio, div_mul_cancel₀ _ (ne_of_gt hs_pos), mul_comm (k.1 : ℝ) Real.pi]
      _ = (2 * Real.sqrt (η * β) * C + 2 * c2 * ε) / (|β| * s) := by
            have : (2 * (|β| * s) * C + 2 * c2 * ε) / (|β| * s) =
                (2 * Real.sqrt (η * β) * C + 2 * c2 * ε) / (|β| * s) := by
              congr 1; rw [← hratio, div_mul_cancel₀ _ (ne_of_gt hs_pos)]
            rw [← this]; field_simp [hβs]
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | r
    · simp only [δ, M, abs_perturbedEigvecDelta_zero, majorantSeq_zero, pow_zero, one_mul]; rfl
    · change |δ 1| ≤ ρ ^ 1 * M 1 * ε
      dsimp only [δ, M]
      rw [perturbedEigvecDelta_one hN, majorantSeq_one, pow_one]
      have hp0 := abs_eigPolyFactor_le N η β k 0
      have hp1 := abs_eigPolyFactor_le N η β k 1
      have hεα0 := (abs_le_perturbationLevel εη εα εβ ⟨0, by omega⟩).2.1
      have hεβ0 := (abs_le_perturbationLevel εη εα εβ ⟨0, by omega⟩).2.2
      have hδ0_abs : |(if 0 ≤ η then (1 : ℝ) else -1) * ε| = ε := by
        rw [abs_mul, abs_of_nonneg hε_nonneg]; split_ifs <;> simp
      have hd0 : |α + η + εα ⟨0, by omega⟩ - lamHat| ≤
          |η| + 2 * Real.sqrt (η * β) * C + 2 * c2 * ε := by
        rw [show α + η + εα ⟨0, by omega⟩ - lamHat = η + (α + εα ⟨0, by omega⟩ - lamHat) by ring]
        linarith [abs_add_le η (α + εα ⟨0, by omega⟩ - lamHat), hlam_diff ⟨0, by omega⟩]
      have hden_pos : 0 < (|β| - ε) * s := mul_pos hβ_sub_pos hs_pos
      set d0 : ℝ := (if 0 ≤ η then (1 : ℝ) else -1) * ε
      set err1 := -((εα ⟨0, by omega⟩ - (lamHat - signedUnperturbedEig N η α β k)) * p 0 +
        εβ ⟨0, by omega⟩ * s * p 1)
      set num1 := -((α + η + εα ⟨0, by omega⟩ - lamHat) * (p 0 + d0) +
        (β + εβ ⟨0, by omega⟩) * s * p 1)
      have hrewrite : num1 = err1 - (α + η + εα ⟨0, by omega⟩ - lamHat) * d0 := by
        dsimp [num1, err1, p]; linear_combination -(eigPolyFactor_row_zero (α := α) hN hηβ hk)
      have hdiff1 :
          |εα ⟨0, by omega⟩ - (lamHat - signedUnperturbedEig N η α β k)| ≤ 2 * c2 * ε := by
        have := le_trans (abs_sub _ _) (add_le_add hεα0 heig); nlinarith
      have hpart1 : |err1| ≤ |η| * (1 + s) * (2 * c2 + s) * ε := by
        dsimp [err1]; rw [abs_neg]
        have he1 := abs_add_le
          ((εα ⟨0, by omega⟩ - (lamHat - signedUnperturbedEig N η α β k)) * p 0)
          (εβ ⟨0, by omega⟩ * s * p 1)
        simp only [abs_mul, abs_of_pos hs_pos] at he1
        have he2 : |εα ⟨0, by omega⟩ - (lamHat - signedUnperturbedEig N η α β k)| * |p 0| +
            |εβ ⟨0, by omega⟩| * s * |p 1| ≤
            (2 * c2 * ε) * (|η| * (1 + s)) + ε * s * (|η| * (1 + s)) := by gcongr
        exact le_trans he1 (he2.trans_eq (by ring))
      have hpart2 : |(α + η + εα ⟨0, by omega⟩ - lamHat) * d0| ≤
          (|η| + 2 * Real.sqrt (η * β) * C + 2 * c2 * ε) * ε := by
        rw [abs_mul, hδ0_abs]; exact mul_le_mul_of_nonneg_right hd0 hε_nonneg
      have hnum1 : |num1| ≤ (|η| * (1 + s) * (2 * c2 + s) +
          (|η| + 2 * Real.sqrt (η * β) * C + 2 * c2 * ε)) * ε := by
        rw [hrewrite]; exact le_trans (abs_sub _ _) (by linarith)
      have hquot : |num1 / ((β + εβ ⟨0, by omega⟩) * s)| ≤
          (|β| / (|β| - ε)) * recurrenceInitOne N η β ε k * ε := by
        rw [abs_div, abs_mul, abs_of_pos hs_pos]
        have hden_le : (|β| - ε) * s ≤ |β + εβ ⟨0, by omega⟩| * s :=
          mul_le_mul_of_nonneg_right (hsup_lb ⟨0, by omega⟩) (le_of_lt hs_pos)
        calc |num1| / (|β + εβ ⟨0, by omega⟩| * s)
            ≤ |num1| / ((|β| - ε) * s) := div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le
          _ ≤ ((|η| * (1 + s) * (2 * c2 + s) +
                (|η| + 2 * Real.sqrt (η * β) * C + 2 * c2 * ε)) * ε) / ((|β| - ε) * s) :=
              div_le_div_of_nonneg_right hnum1 (le_of_lt hden_pos)
          _ = (|β| / (|β| - ε)) * recurrenceInitOne N η β ε k * ε := by
              rw [recurrenceInitOne_def, hb_eq, hη_eq]
              field_simp [ne_of_gt hβ_sub_pos, ne_of_gt hs_pos, ne_of_gt hβ_pos]; ring
      exact le_trans hquot (by have hm1 := recurrenceInitOne_nonneg N hηβ hε_nonneg k; gcongr)
    · change |δ (r + 2)| ≤ ρ ^ (r + 2) * M (r + 2) * ε
      have ih_prev : |δ r| ≤ ρ ^ r * M r * ε := ih r (by omega) (by omega)
      have ih_curr : |δ (r + 1)| ≤ ρ ^ (r + 1) * M (r + 1) * ε := ih (r + 1) (by omega) (by omega)
      have hm_prev : 0 ≤ M r := majorantSeq_nonneg N hηβ hε_nonneg k r
      have hm_curr : 0 ≤ M (r + 1) := majorantSeq_nonneg N hηβ hε_nonneg k (r + 1)
      have hεη := (abs_le_perturbationLevel εη εα εβ ⟨r + 1, by omega⟩).1
      have hεα := (abs_le_perturbationLevel εη εα εβ ⟨r + 1, by omega⟩).2.1
      have hεβ := (abs_le_perturbationLevel εη εα εβ ⟨r + 1, by omega⟩).2.2
      have hden_pos : 0 < (|β| - ε) * s ^ 2 := mul_pos hβ_sub_pos (sq_pos_of_pos hs_pos)
      dsimp only [δ, M]
      rw [perturbedEigvecDelta_succ_succ η α β εη εα εβ k lamHat hj, majorantSeq_succ_succ]
      set err := -(εη ⟨r + 1, by omega⟩ * p r +
        (εα ⟨r + 1, by omega⟩ - (lamHat - signedUnperturbedEig N η α β k)) * s * p (r + 1) +
        εβ ⟨r + 1, by omega⟩ * s ^ 2 * p (r + 2))
      set num := -((η + εη ⟨r + 1, by omega⟩) * (p r + δ r) +
        (α + εα ⟨r + 1, by omega⟩ - lamHat) * s * (p (r + 1) + δ (r + 1)) +
        (β + εβ ⟨r + 1, by omega⟩) * s ^ 2 * p (r + 2))
      have hsplit : num = err - (η + εη ⟨r + 1, by omega⟩) * δ r -
          (α + εα ⟨r + 1, by omega⟩ - lamHat) * s * δ (r + 1) := by
        dsimp [num, err, p]; linear_combination -(eigPolyFactor_row_succ (α := α) hN hηβ hk hj)
      have hi1 : |err| ≤ (1 + 2 * c2 * s + s ^ 2) * |η| * (1 + s) * ε := by
        dsimp [err]; rw [abs_neg]
        have hp0 := abs_eigPolyFactor_le N η β k r
        have hp1 := abs_eigPolyFactor_le N η β k (r + 1)
        have hp2 := abs_eigPolyFactor_le N η β k (r + 2)
        have hdiff1 : |εα ⟨r + 1, by omega⟩ - (lamHat - signedUnperturbedEig N η α β k)| ≤
            2 * c2 * ε := by
          have := le_trans (abs_sub _ _) (add_le_add hεα heig); nlinarith
        have htri : |εη ⟨r + 1, by omega⟩ * p r +
              (εα ⟨r + 1, by omega⟩ - (lamHat - signedUnperturbedEig N η α β k)) * s * p (r + 1) +
              εβ ⟨r + 1, by omega⟩ * s ^ 2 * p (r + 2)| ≤
            |εη ⟨r + 1, by omega⟩| * |p r| +
              |εα ⟨r + 1, by omega⟩ - (lamHat - signedUnperturbedEig N η α β k)| * s * |p (r + 1)| +
              |εβ ⟨r + 1, by omega⟩| * s ^ 2 * |p (r + 2)| := by
          refine le_trans (abs_add_le _ _) ?_
          refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
          exact le_of_eq (by simp only [abs_mul, abs_pow, abs_of_pos hs_pos])
        have hbnd : |εη ⟨r + 1, by omega⟩| * |p r| +
            |εα ⟨r + 1, by omega⟩ - (lamHat - signedUnperturbedEig N η α β k)| * s * |p (r + 1)| +
            |εβ ⟨r + 1, by omega⟩| * s ^ 2 * |p (r + 2)| ≤
            ε * (|η| * (1 + s)) + (2 * c2 * ε) * s * (|η| * (1 + s)) +
              ε * s ^ 2 * (|η| * (1 + s)) := by gcongr
        exact le_trans htri (hbnd.trans_eq (by ring))
      have hi2 : |(η + εη ⟨r + 1, by omega⟩) * δ r| ≤ (|η| + ε) * (ρ ^ r * M r * ε) := by
        rw [abs_mul]
        have h1 : |η + εη ⟨r + 1, by omega⟩| ≤ |η| + ε := by
          linarith [abs_add_le η (εη ⟨r + 1, by omega⟩), hεη]
        gcongr
      have hi3 : |(α + εα ⟨r + 1, by omega⟩ - lamHat) * s * δ (r + 1)| ≤
          (2 * Real.sqrt (η * β) * C + 2 * c2 * ε) * s * (ρ ^ (r + 1) * M (r + 1) * ε) := by
        rw [abs_mul, abs_mul, abs_of_pos hs_pos]; have := hlam_diff ⟨r + 1, by omega⟩; gcongr
      set a1 := (1 + 2 * c2 * s + s ^ 2) * |η| * (1 + s) * ε
      set a2 := (|η| + ε) * (ρ ^ r * M r * ε)
      set a3 := (2 * Real.sqrt (η * β) * C + 2 * c2 * ε) * s * (ρ ^ (r + 1) * M (r + 1) * ε)
      have hnum : |num| ≤ a1 + a2 + a3 := by
        rw [hsplit]
        exact le_trans (abs_sub _ _) (add_le_add (le_trans (abs_sub _ _) (add_le_add hi1 hi2)) hi3)
      have hden_le : (|β| - ε) * s ^ 2 ≤ |β + εβ ⟨r + 1, by omega⟩| * s ^ 2 :=
        mul_le_mul_of_nonneg_right (hsup_lb ⟨r + 1, by omega⟩) (sq_nonneg _)
      have hne1 : |β| - ε ≠ 0 := ne_of_gt hβ_sub_pos
      have hne2 : s ≠ 0 := ne_of_gt hs_pos
      have hne3 : |β| ≠ 0 := ne_of_gt hβ_pos
      have hterm1 : a1 / ((|β| - ε) * s ^ 2) ≤ ρ ^ (r + 2) * eigvecStabConstThree η β ε * ε := by
        have heq : a1 / ((|β| - ε) * s ^ 2) =
            (|β| / (|β| - ε)) * eigvecStabConstThree η β ε * ε := by
          dsimp [a1]; rw [eigvecStabConstThree_def, hη_eq]; field_simp [hne1, hne2, hne3]; ring
        rw [heq]
        have hρ_pow : ρ ≤ ρ ^ (r + 2) := by
          simpa using pow_le_pow_right₀ hρ_ge_one (by omega : 1 ≤ r + 2)
        have hc3 := eigvecStabConstThree_nonneg hηβ hε_nonneg
        have h1 : |β| / (|β| - ε) ≤ ρ ^ (r + 2) := le_trans hβ_ratio_le_ρ hρ_pow
        gcongr
      have hterm2 : a2 / ((|β| - ε) * s ^ 2) ≤ ρ ^ (r + 2) * M r * ε := by
        have heq : a2 / ((|β| - ε) * s ^ 2) = ρ ^ (r + 1) * M r * ε := by
          dsimp [a2]; nth_rw 2 [pow_succ']
          change (|η| + ε) * (ρ ^ r * M r * ε) / ((|β| - ε) * s ^ 2) =
            (|β| * (|η| + ε) / ((|β| - ε) * |η|)) * ρ ^ r * M r * ε
          rw [hη_eq]; field_simp
        rw [heq]; have hρ_pow : ρ ^ (r + 1) ≤ ρ ^ (r + 2) := pow_le_pow_right₀ hρ_ge_one (by omega)
        gcongr
      have hterm3 : a3 / ((|β| - ε) * s ^ 2) ≤
          ρ ^ (r + 2) * (2 * recurrenceHalfCoeff N η β ε k * M (r + 1)) * ε := by
        have heq : a3 / ((|β| - ε) * s ^ 2) =
            (|β| / (|β| - ε)) * ρ ^ (r + 1) *
              (2 * recurrenceHalfCoeff N η β ε k * M (r + 1)) * ε := by
          dsimp [a3]; rw [hb_eq]; field_simp [hne1, hne2, hne3]
        rw [heq]; have hb_nn := recurrenceHalfCoeff_nonneg N hηβ hε_nonneg k
        have h1 : (|β| / (|β| - ε)) * ρ ^ (r + 1) ≤ ρ ^ (r + 2) := by
          nth_rw 2 [pow_succ']
          exact mul_le_mul_of_nonneg_right hβ_ratio_le_ρ (pow_nonneg hρ_nonneg _)
        gcongr
      calc |num / ((β + εβ ⟨r + 1, by omega⟩) * s ^ 2)|
          = |num| / (|β + εβ ⟨r + 1, by omega⟩| * s ^ 2) := by
            rw [abs_div, abs_mul, abs_pow, abs_of_pos hs_pos]
        _ ≤ |num| / ((|β| - ε) * s ^ 2) := div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le
        _ ≤ (a1 + a2 + a3) / ((|β| - ε) * s ^ 2) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
        _ = a1 / ((|β| - ε) * s ^ 2) + a2 / ((|β| - ε) * s ^ 2) + a3 / ((|β| - ε) * s ^ 2) := by
            ring
        _ ≤ ρ ^ (r + 2) * eigvecStabConstThree η β ε * ε + ρ ^ (r + 2) * M r * ε +
              ρ ^ (r + 2) * (2 * recurrenceHalfCoeff N η β ε k * M (r + 1)) * ε := by linarith
        _ = ρ ^ (r + 2) * (2 * recurrenceHalfCoeff N η β ε k * M (r + 1) + M r +
              eigvecStabConstThree η β ε) * ε := by ring

end MajorantRecurrence

end Papers.arxiv_2308_06124
