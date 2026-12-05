module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Qinshuang Wei, Zhenyu Gao, John-Paul Clarke, and Ufuk Topcu,
   "Risk-aware Urban Air Mobility Network Design with Overflow Redundancy",
   arXiv:2306.05581 (v1), https://arxiv.org/abs/2306.05581.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, statements, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Big-$M$ Matrix Linearization and Bilinear Reductions

Formalization of the matrix Big-$M$ linearization and bilinear-to-Hadamard capacity reductions
from the MILP reformulation of risk-aware Urban Air Mobility (UAM) network design with overflow
redundancy.

## Main declarations

- **Matrix helpers**: `Papers.arxiv_2306_05581.allOnesMatrix`,
  `Papers.arxiv_2306_05581.allOnesMatrix_def`, `Papers.arxiv_2306_05581.allOnesMatrix_apply`,
  `Papers.arxiv_2306_05581.colBroadcast`, `Papers.arxiv_2306_05581.colBroadcast_def`,
  `Papers.arxiv_2306_05581.colBroadcast_apply`, `Papers.arxiv_2306_05581.colBroadcast_one`,
  `Papers.arxiv_2306_05581.hadamard_allOnesMatrix`,
  `Papers.arxiv_2306_05581.allOnesMatrix_hadamard`,
  `Papers.arxiv_2306_05581.isBinaryMatrix_iff_optimization_isBinary`.
- **Matrix Big-$M$ linearization**: `Papers.arxiv_2306_05581.IsBigMLinearized`,
  `Papers.arxiv_2306_05581.isBigMLinearized_def`,
  `Papers.arxiv_2306_05581.isBigMLinearized_iff`,
  `Papers.arxiv_2306_05581.isBigMLinearized_iff_allOnesMatrix`,
  `Papers.arxiv_2306_05581.isBigMLinearized_implies_bounds_and_hadamard`,
  `Papers.arxiv_2306_05581.bigM_hadamard_iff`,
  `Papers.arxiv_2306_05581.existsUnique_isBigMLinearized`.
- **Bilinear-to-Hadamard reductions**:
  `Papers.arxiv_2306_05581.grandSum_hadamard_colBroadcast_hadamard`,
  `Papers.arxiv_2306_05581.bilinear_backupLink_eq`,
  `Papers.arxiv_2306_05581.bilinear_backupNode_eq`,
  `Papers.arxiv_2306_05581.bilinear_adjNode_eq`.
- **Non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2306_05581.bigM_hadamard_witness_fin2`,
  `Papers.arxiv_2306_05581.bilinear_witness_fin2`,
  `Papers.arxiv_2306_05581.not_exists_isBigMLinearized_of_lt`,
  `Papers.arxiv_2306_05581.not_exists_isBigMLinearized_of_neg`,
  `Papers.arxiv_2306_05581.not_exists_isBigMLinearized_witness_fin2`.

## Source correspondence

Corresponds to Section 4.2 of Qinshuang Wei, Zhenyu Gao, John-Paul Clarke,
and Ufuk Topcu, *"Risk-aware Urban Air Mobility Network Design with Overflow Redundancy"*
(`arXiv:2306.05581v1`):

- Proposition 2 and `\label{eq:bigM_1}`--`\label{eq:bigM_2}`:
  `Papers.arxiv_2306_05581.IsBigMLinearized`,
  `Papers.arxiv_2306_05581.isBigMLinearized_implies_bounds_and_hadamard`,
  `Papers.arxiv_2306_05581.bigM_hadamard_iff` (formalizing Proposition 2 in sharp form
  without the redundant row-sum `Z *ᵥ 1 = 1` and strict-positivity `0 < M_Λ` assumptions),
  and `Papers.arxiv_2306_05581.existsUnique_isBigMLinearized`.
- `\label{prop:bilinear}` (items 1--3):
  `Papers.arxiv_2306_05581.grandSum_hadamard_colBroadcast_hadamard`,
  `Papers.arxiv_2306_05581.bilinear_backupLink_eq`,
  `Papers.arxiv_2306_05581.bilinear_backupNode_eq`, and
  `Papers.arxiv_2306_05581.bilinear_adjNode_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Helper matrix operations -/

section Helpers

/-- The `m × n` real matrix with every entry equal to `1`. -/
def allOnesMatrix (m n : Type*) : Matrix m n ℝ := Matrix.of fun _ _ ↦ 1

lemma allOnesMatrix_def (m n : Type*) :
    allOnesMatrix m n = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
lemma allOnesMatrix_apply (m n : Type*) (i : m) (j : n) :
    allOnesMatrix m n i j = 1 := rfl

/-- Broadcast a column vector `v : m → ℝ` across `n` identical columns (`v 1ᵀ`). -/
def colBroadcast {m : Type*} (v : m → ℝ) (n : Type*) : Matrix m n ℝ :=
  Matrix.of fun i _ ↦ v i

lemma colBroadcast_def {m : Type*} (v : m → ℝ) (n : Type*) :
    colBroadcast v n = Matrix.of fun i _ ↦ v i := rfl

@[simp, grind =]
lemma colBroadcast_apply {m : Type*} (v : m → ℝ) (n : Type*) (i : m) (j : n) :
    colBroadcast v n i j = v i := rfl

/-- Broadcasting the constant `1` vector yields `allOnesMatrix`. -/
theorem colBroadcast_one (m n : Type*) :
    colBroadcast (fun _ : m ↦ (1 : ℝ)) n = allOnesMatrix m n := rfl

/-- Hadamard multiplication on the right by `allOnesMatrix` is the identity. -/
@[simp]
theorem hadamard_allOnesMatrix {m n : Type*} (A : Matrix m n ℝ) :
    A ⊙ allOnesMatrix m n = A := by
  ext i j
  simp [Matrix.hadamard_apply]

/-- Hadamard multiplication on the left by `allOnesMatrix` is the identity. -/
@[simp]
theorem allOnesMatrix_hadamard {m n : Type*} (A : Matrix m n ℝ) :
    allOnesMatrix m n ⊙ A = A := by
  ext i j
  simp [Matrix.hadamard_apply]

/-- A real matrix satisfies `UnitCommitment.IsBinaryMatrix` if and only if every entry satisfies
`Optimization.IsBinary`. -/
theorem isBinaryMatrix_iff_optimization_isBinary {m n : Type*} (Z : Matrix m n ℝ) :
    UnitCommitment.IsBinaryMatrix Z ↔ ∀ i j, Optimization.IsBinary (Z i j) := by
  simp only [UnitCommitment.isBinaryMatrix_iff, Optimization.isBinary_iff]

end Helpers

/-! ### Matrix Big-$M$ linearization -/

section BigMLinearization

/-- Entrywise Big-$M$ linearization predicate for `Λ' = Λ ⊙ Z` with bound constant `M_Λ`:
`0 ≤ Λ' ≤ M_Λ * Z` and `0 ≤ Λ - Λ' ≤ M_Λ * (1 - Z)` entrywise. -/
def IsBigMLinearized {m n : Type*} (Z Λ Λ' : Matrix m n ℝ) (M_Λ : ℝ) : Prop :=
  (∀ i j, 0 ≤ Λ' i j ∧ Λ' i j ≤ M_Λ * Z i j) ∧
    (∀ i j, 0 ≤ Λ i j - Λ' i j ∧ Λ i j - Λ' i j ≤ M_Λ * (1 - Z i j))

lemma isBigMLinearized_def {m n : Type*} (Z Λ Λ' : Matrix m n ℝ) (M_Λ : ℝ) :
    IsBigMLinearized Z Λ Λ' M_Λ =
      ((∀ i j, 0 ≤ Λ' i j ∧ Λ' i j ≤ M_Λ * Z i j) ∧
        (∀ i j, 0 ≤ Λ i j - Λ' i j ∧ Λ i j - Λ' i j ≤ M_Λ * (1 - Z i j))) := rfl

@[simp, grind =]
lemma isBigMLinearized_iff {m n : Type*} (Z Λ Λ' : Matrix m n ℝ) (M_Λ : ℝ) :
    IsBigMLinearized Z Λ Λ' M_Λ ↔
      (∀ i j, 0 ≤ Λ' i j ∧ Λ' i j ≤ M_Λ * Z i j) ∧
        (∀ i j, 0 ≤ Λ i j - Λ' i j ∧ Λ i j - Λ' i j ≤ M_Λ * (1 - Z i j)) := Iff.rfl

/-- Matrix-form phrasing of `IsBigMLinearized` using `allOnesMatrix m n - Z`. -/
theorem isBigMLinearized_iff_allOnesMatrix {m n : Type*} (Z Λ Λ' : Matrix m n ℝ) (M_Λ : ℝ) :
    IsBigMLinearized Z Λ Λ' M_Λ ↔
      (∀ i j, 0 ≤ Λ' i j ∧ Λ' i j ≤ (M_Λ • Z) i j) ∧
        (∀ i j, 0 ≤ (Λ - Λ') i j ∧ (Λ - Λ') i j ≤ (M_Λ • (allOnesMatrix m n - Z)) i j) := by
  simp [isBigMLinearized_iff, smul_eq_mul]

/-- Unconditional soundness of the matrix Big-$M$ system without prior box bounds on `Λ`:
if `Z` is binary and `IsBigMLinearized Z Λ Λ' M_Λ` holds, then every entry of `Λ` lies in
`[0, M_Λ]` and `Λ' = Λ ⊙ Z`. -/
theorem isBigMLinearized_implies_bounds_and_hadamard {m n : Type*}
    {Z Λ Λ' : Matrix m n ℝ} {M_Λ : ℝ}
    (hZ : UnitCommitment.IsBinaryMatrix Z) (hM : IsBigMLinearized Z Λ Λ' M_Λ) :
    (∀ i j, 0 ≤ Λ i j ∧ Λ i j ≤ M_Λ) ∧ Λ' = Λ ⊙ Z := by
  rcases hM with ⟨h1, h2⟩
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rcases hZ i j with hZ0 | hZ1
    · obtain ⟨h0, hup⟩ := h1 i j
      obtain ⟨hd0, hdup⟩ := h2 i j
      rw [hZ0, mul_zero] at hup
      rw [hZ0, sub_zero, mul_one] at hdup
      have hΛ' : Λ' i j = 0 := le_antisymm hup h0
      rw [hΛ', sub_zero] at hd0 hdup
      exact ⟨hd0, hdup⟩
    · obtain ⟨h0, hup⟩ := h1 i j
      obtain ⟨hd0, hdup⟩ := h2 i j
      rw [hZ1, mul_one] at hup
      rw [hZ1, sub_self, mul_zero] at hdup
      have hsub : Λ i j - Λ' i j = 0 := le_antisymm hdup hd0
      have hΛ' : Λ' i j = Λ i j := (sub_eq_zero.mp hsub).symm
      rw [hΛ'] at h0 hup
      exact ⟨h0, hup⟩
  · ext i j
    rw [Matrix.hadamard_apply]
    rcases hZ i j with hZ0 | hZ1
    · obtain ⟨h0, hup⟩ := h1 i j
      rw [hZ0, mul_zero] at hup ⊢
      exact le_antisymm hup h0
    · obtain ⟨hd0, hdup⟩ := h2 i j
      rw [hZ1, sub_self, mul_zero] at hdup
      rw [hZ1, mul_one]
      exact (sub_eq_zero.mp (le_antisymm hdup hd0)).symm

/-- Exact matrix Big-$M$ equivalence: if `Z` is binary and `0 ≤ Λ i j ≤ M_Λ` entrywise, then
`IsBigMLinearized Z Λ Λ' M_Λ ↔ Λ' = Λ ⊙ Z`. Neither row-sum normalization `Z *ᵥ 1 = 1` nor
strict positivity `0 < M_Λ` is needed for this matrix equivalence. -/
theorem bigM_hadamard_iff {m n : Type*} {Z Λ Λ' : Matrix m n ℝ} {M_Λ : ℝ}
    (hZ : UnitCommitment.IsBinaryMatrix Z)
    (hΛ0 : ∀ i j, 0 ≤ Λ i j) (hΛM : ∀ i j, Λ i j ≤ M_Λ) :
    IsBigMLinearized Z Λ Λ' M_Λ ↔ Λ' = Λ ⊙ Z := by
  refine ⟨fun hM ↦ (isBigMLinearized_implies_bounds_and_hadamard hZ hM).2, ?_⟩
  rintro rfl
  rw [isBigMLinearized_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [Matrix.hadamard_apply]
    rcases hZ i j with hZ0 | hZ1
    · simp [hZ0]
    · simp [hZ1, hΛ0 i j, hΛM i j]
  · rw [Matrix.hadamard_apply]
    rcases hZ i j with hZ0 | hZ1
    · simp [hZ0, hΛ0 i j, hΛM i j]
    · simp [hZ1]

/-- Existence and uniqueness of the matrix Big-$M$ linearization `Λ' = Λ ⊙ Z` whenever `Z` is
binary and `0 ≤ Λ i j ≤ M_Λ` entrywise. -/
theorem existsUnique_isBigMLinearized {m n : Type*} {Z Λ : Matrix m n ℝ} {M_Λ : ℝ}
    (hZ : UnitCommitment.IsBinaryMatrix Z)
    (hΛ0 : ∀ i j, 0 ≤ Λ i j) (hΛM : ∀ i j, Λ i j ≤ M_Λ) :
    ∃! Λ' : Matrix m n ℝ, IsBigMLinearized Z Λ Λ' M_Λ :=
  ⟨Λ ⊙ Z, (bigM_hadamard_iff hZ hΛ0 hΛM).mpr rfl,
    fun _ h ↦ (bigM_hadamard_iff hZ hΛ0 hΛM).mp h⟩

end BigMLinearization

/-! ### Bilinear-to-Hadamard reductions -/

section BilinearReduction

/-- General bilinear-to-Hadamard reduction: summing all entries of `(C_all ⊙ colBroadcast y k) ⊙ Z`
equals the dot product of `y` with the row sums of `C_all ⊙ Z`. -/
theorem grandSum_hadamard_colBroadcast_hadamard {m k : Type*} [Fintype m] [Fintype k]
    (C_all Z : Matrix m k ℝ) (y : m → ℝ) :
    UnitCommitment.grandSum ((C_all ⊙ colBroadcast y k) ⊙ Z) =
      y ⬝ᵥ UnitCommitment.rowSum (C_all ⊙ Z) := by
  have hmat : (C_all ⊙ colBroadcast y k) ⊙ Z = Matrix.of (fun i _ ↦ y i) ⊙ (C_all ⊙ Z) := by
    ext i j
    simp [Matrix.hadamard_apply, mul_left_comm, mul_comm]
  rw [hmat, UnitCommitment.grandSum_hadamard_rowWeight]
  simp [dotProduct]

/-- Bilinear capacity reduction for backup links: when
`Λ = C_all ⊙ colBroadcast (E_b2_abs *ᵥ h₁₂) (Fin K_Z)` and `Λ' = Λ ⊙ Z`, the grand sum of `Λ'`
equals `h₁₂ ⬝ᵥ C_Eb`, where `C_Vb := UnitCommitment.rowSum (C_all ⊙ Z)` and
`C_Eb := (E_b2_abs ⊙ colBroadcast C_Vb (Fin N_Eb))ᵀ *ᵥ (fun _ ↦ 1)`. -/
theorem bilinear_backupLink_eq {N_Vb N_Eb K_Z : ℕ}
    (E_b2_abs : Matrix (Fin N_Vb) (Fin N_Eb) ℝ) (h₁₂ : Fin N_Eb → ℝ)
    (C_all Z Λ Λ' : Matrix (Fin N_Vb) (Fin K_Z) ℝ)
    (hΛ : Λ = C_all ⊙ colBroadcast (E_b2_abs *ᵥ h₁₂) (Fin K_Z))
    (hΛ' : Λ' = Λ ⊙ Z) :
    let C_Vb := UnitCommitment.rowSum (C_all ⊙ Z)
    let C_Eb := (E_b2_abs ⊙ colBroadcast C_Vb (Fin N_Eb))ᵀ *ᵥ (fun _ ↦ 1)
    UnitCommitment.grandSum Λ' = h₁₂ ⬝ᵥ C_Eb := by
  dsimp only
  rw [hΛ', hΛ, grandSum_hadamard_colBroadcast_hadamard]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.hadamard_apply,
    colBroadcast_apply, mul_one]
  calc
    ∑ i : Fin N_Vb, (∑ j : Fin N_Eb, E_b2_abs i j * h₁₂ j) *
        UnitCommitment.rowSum (C_all ⊙ Z) i
      = ∑ i : Fin N_Vb, ∑ j : Fin N_Eb,
          h₁₂ j * (E_b2_abs i j * UnitCommitment.rowSum (C_all ⊙ Z) i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = ∑ j : Fin N_Eb, h₁₂ j *
          ∑ i : Fin N_Vb, E_b2_abs i j * UnitCommitment.rowSum (C_all ⊙ Z) i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]

/-- Bilinear capacity reduction for backup nodes: when `Λ = C_all ⊙ colBroadcast h₂₂ (Fin K_Z)`
and `Λ' = Λ ⊙ Z`, the grand sum of `Λ'` equals `h₂₂ ⬝ᵥ UnitCommitment.rowSum (C_all ⊙ Z)`. -/
theorem bilinear_backupNode_eq {N_Vb K_Z : ℕ}
    (h₂₂ : Fin N_Vb → ℝ) (C_all Z Λ Λ' : Matrix (Fin N_Vb) (Fin K_Z) ℝ)
    (hΛ : Λ = C_all ⊙ colBroadcast h₂₂ (Fin K_Z))
    (hΛ' : Λ' = Λ ⊙ Z) :
    UnitCommitment.grandSum Λ' = h₂₂ ⬝ᵥ UnitCommitment.rowSum (C_all ⊙ Z) := by
  rw [hΛ', hΛ, grandSum_hadamard_colBroadcast_hadamard]

/-- Bilinear capacity reduction for an original node `v` with adjacent backup nodes: with
`e_v : Fin N_V → ℝ := fun i ↦ if i = v then 1 else 0`, when
`Λ = C_all ⊙ colBroadcast (Δ_adjᵀ *ᵥ (fun i ↦ e_v i * h₂ i)) (Fin K_Z)` and `Λ' = Λ ⊙ Z`,
the grand sum of `Λ'` equals
`h₂ ⬝ᵥ (fun i ↦ e_v i * (Δ_adj *ᵥ UnitCommitment.rowSum (C_all ⊙ Z)) i)`. -/
theorem bilinear_adjNode_eq {N_V N_Vb K_Z : ℕ}
    (Δ_adj : Matrix (Fin N_V) (Fin N_Vb) ℝ) (v : Fin N_V) (h₂ : Fin N_V → ℝ)
    (C_all Z Λ Λ' : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    let e_v : Fin N_V → ℝ := fun i ↦ if i = v then 1 else 0
    Λ = C_all ⊙ colBroadcast (Δ_adjᵀ *ᵥ (fun i ↦ e_v i * h₂ i)) (Fin K_Z) →
    Λ' = Λ ⊙ Z →
    UnitCommitment.grandSum Λ' =
      h₂ ⬝ᵥ (fun i ↦ e_v i * (Δ_adj *ᵥ UnitCommitment.rowSum (C_all ⊙ Z)) i) := by
  intro e_v hΛ hΛ'
  rw [hΛ', hΛ, grandSum_hadamard_colBroadcast_hadamard]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  calc
    ∑ j : Fin N_Vb, (∑ i : Fin N_V, Δ_adj i j * (e_v i * h₂ i)) *
        UnitCommitment.rowSum (C_all ⊙ Z) j
      = ∑ j : Fin N_Vb, ∑ i : Fin N_V,
          h₂ i * (e_v i * (Δ_adj i j * UnitCommitment.rowSum (C_all ⊙ Z) j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ i : Fin N_V, h₂ i *
          (e_v i * ∑ j : Fin N_Vb, Δ_adj i j * UnitCommitment.rowSum (C_all ⊙ Z) j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]

end BilinearReduction

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-trivial `Fin 2 × Fin 2` witness confirming consistency of binary selection `Z`,
box-bounded `Λ`, Big-$M$ linearization `Λ' = Λ ⊙ Z`, and row-sum/grand-sum aggregation. -/
theorem bigM_hadamard_witness_fin2 :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
    let Λ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ (i.1 : ℝ) + 2 * (j.1 : ℝ) + 1
    UnitCommitment.IsBinaryMatrix Z ∧
      Z *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
      (∀ i j, 0 ≤ Λ i j ∧ Λ i j ≤ 4) ∧
      IsBigMLinearized Z Λ (Λ ⊙ Z) 4 ∧
      UnitCommitment.grandSum (Λ ⊙ Z) = 5 := by
  intro Z Λ
  have hZ : UnitCommitment.IsBinaryMatrix Z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Z]
  have hZrow : Z *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
    ext i
    fin_cases i <;> simp [Z, Matrix.mulVec, dotProduct]
  have hΛ0 : ∀ i j, 0 ≤ Λ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Λ]
  have hΛM : ∀ i j, Λ i j ≤ 4 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Λ]
  have hBigM : IsBigMLinearized Z Λ (Λ ⊙ Z) 4 :=
    (bigM_hadamard_iff hZ hΛ0 hΛM).mpr rfl
  have hsum : UnitCommitment.grandSum (Λ ⊙ Z) = 5 := by
    rw [UnitCommitment.grandSum_def]
    simp only [Z, Λ, Matrix.hadamard_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, ↓reduceIte, mul_one]
    norm_num
  exact ⟨hZ, hZrow, fun i j ↦ ⟨hΛ0 i j, hΛM i j⟩, hBigM, hsum⟩

/-- Non-trivial `Fin 2 × Fin 2` witness evaluating all three bilinear capacity reductions
simultaneously against explicit `C_all`, `Z`, `E_b2_abs`, `Δ_adj`, and dual vectors. -/
theorem bilinear_witness_fin2 :
    let C_all : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ (i.1 : ℝ) + 2 * (j.1 : ℝ) + 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
    let E_b2_abs : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (i.1 : ℝ) + (j.1 : ℝ) + 1
    let Δ_adj : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ 2 * (i.1 : ℝ) + (j.1 : ℝ) + 1
    let h₁₂ : Fin 2 → ℝ := fun j ↦ (j.1 : ℝ) + 1
    let h₂₂ : Fin 2 → ℝ := fun i ↦ (i.1 : ℝ) + 2
    let h₂ : Fin 2 → ℝ := fun i ↦ (i.1 : ℝ) + 3
    let C_Vb := UnitCommitment.rowSum (C_all ⊙ Z)
    let C_Eb := (E_b2_abs ⊙ colBroadcast C_Vb (Fin 2))ᵀ *ᵥ (fun _ ↦ 1)
    let e_0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    UnitCommitment.grandSum ((C_all ⊙ colBroadcast (E_b2_abs *ᵥ h₁₂) (Fin 2)) ⊙ Z) =
        h₁₂ ⬝ᵥ C_Eb ∧
      UnitCommitment.grandSum ((C_all ⊙ colBroadcast h₂₂ (Fin 2)) ⊙ Z) = h₂₂ ⬝ᵥ C_Vb ∧
      UnitCommitment.grandSum
        ((C_all ⊙ colBroadcast (Δ_adjᵀ *ᵥ (fun i ↦ e_0 i * h₂ i)) (Fin 2)) ⊙ Z) =
        h₂ ⬝ᵥ (fun i ↦ e_0 i * (Δ_adj *ᵥ C_Vb) i) := by
  intro C_all Z E_b2_abs Δ_adj h₁₂ h₂₂ h₂ C_Vb C_Eb e_0
  refine ⟨?_, ?_, ?_⟩
  · exact bilinear_backupLink_eq E_b2_abs h₁₂ C_all Z _ _ rfl rfl
  · exact bilinear_backupNode_eq h₂₂ C_all Z _ _ rfl rfl
  · exact bilinear_adjNode_eq Δ_adj 0 h₂ C_all Z _ _ rfl rfl

/-- Sharpness of the Big-$M$ upper bound: if `Z i j = 0` and `M_Λ < Λ i j`, then no matrix `Λ'`
can satisfy `IsBigMLinearized Z Λ Λ' M_Λ`. -/
theorem not_exists_isBigMLinearized_of_lt {m n : Type*} {Z Λ : Matrix m n ℝ} {M_Λ : ℝ}
    {i : m} {j : n} (hZ : Z i j = 0) (hM : M_Λ < Λ i j) :
    ¬ ∃ Λ' : Matrix m n ℝ, IsBigMLinearized Z Λ Λ' M_Λ := by
  rintro ⟨Λ', h1, h2⟩
  obtain ⟨h0, hup⟩ := h1 i j
  obtain ⟨_, hdup⟩ := h2 i j
  rw [hZ, mul_zero] at hup
  rw [hZ, sub_zero, mul_one] at hdup
  linarith

/-- Sharpness of the Big-$M$ lower bound: if `Λ i j < 0` at any entry, then no matrix `Λ'` can
satisfy `IsBigMLinearized Z Λ Λ' M_Λ`. -/
theorem not_exists_isBigMLinearized_of_neg {m n : Type*} {Z Λ : Matrix m n ℝ} {M_Λ : ℝ}
    {i : m} {j : n} (hΛ : Λ i j < 0) :
    ¬ ∃ Λ' : Matrix m n ℝ, IsBigMLinearized Z Λ Λ' M_Λ := by
  rintro ⟨Λ', h1, h2⟩
  obtain ⟨h0, _⟩ := h1 i j
  obtain ⟨hd0, _⟩ := h2 i j
  linarith

/-- Concrete `Fin 2 × Fin 2` sharpness witness showing infeasibility of `IsBigMLinearized` when
`M_Λ = 2` is strictly smaller than the entry `Λ 0 1 = 3` at `Z 0 1 = 0`. -/
theorem not_exists_isBigMLinearized_witness_fin2 :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
    let Λ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ (i.1 : ℝ) + 2 * (j.1 : ℝ) + 1
    ¬ ∃ Λ' : Matrix (Fin 2) (Fin 2) ℝ, IsBigMLinearized Z Λ Λ' 2 := by
  intro Z Λ
  refine not_exists_isBigMLinearized_of_lt (i := (0 : Fin 2)) (j := (1 : Fin 2)) ?_ ?_
  · simp [Z]
  · norm_num [Λ]

end Witnesses

end Papers.arxiv_2306_05581
