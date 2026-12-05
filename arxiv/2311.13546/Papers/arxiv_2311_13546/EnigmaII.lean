module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Ayanzadeh, Ahmad Mousavi, Amirhossein
   Basareh, Narges Alavisamani, Kazem Taram, "Enigma: Application-Layer Privacy for Quantum
   Optimization on Untrusted Computers", arXiv:2311.13546, https://arxiv.org/abs/2311.13546.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Topology.Order.Basic
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Papers.arxiv_2311_13546.EnigmaI
public import Papers.arxiv_2311_13546.IsingQubo

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enigma-II: Adding Decoy Qubits (arXiv:2311.13546, Section 5)

Formalizes Section 5 (`sec:e2`, `main.tex:728-996`) of `arXiv:2311.13546`:
block-matrix decoy augmentation, the quadratic expansion, sufficient conditions for guaranteed
solution recovery (`sec:successful_recovery`), zero-decoy optimality and strict-diagonal decoy
uniqueness, permutation-matrix invariance (`Equiv.Perm.permMatrix` and
`Matrix.IsPermutationMatrix`), full end-to-end Enigma-II encoding and decryption, roulette-wheel
inverse-probability uniformization (`sec:decoy_weights`), keyspace attack complexity
(`eqn:e2_attack_complexity`), complete-graph preservation, and vanishing relative decoy overhead
`m / n → 0`.

## Main definitions

* `augmentMatrix`, `augmentMatrixFin`: block-augmented QUBO matrix `[[A, B], [Bᵀ, C]]`
  (`eqn:A_tilde`, `main.tex:785-792`).
* `permuteQubo`: permuted QUBO matrix `P M Pᵀ` (`main.tex:907`).
* `enigmaIIEncode`, `enigmaIIDecode`, `enigmaIIEncodeSpin`: full Enigma-II pipeline
  (Ising → QUBO → decoy augmentation → permutation → QUBO-to-Ising → Enigma-I) and its decoder.
* `rouletteInverseWeight`, `rouletteInverseProb`: inverse-probability roulette-wheel decoy-weight
  selection (`sec:decoy_weights`, `main.tex:883-888`).

## Main results

* `quboEval_augmentMatrix`: `x̃ᵀ Ã x̃ = xᵀ A x + 2 xᵀ B y + yᵀ C y` (`main.tex:835`).
* `isQuboGlobalMin_augmentMatrix_of_sufficient` and
  `isQuboGlobalMin_primary_of_augmentMatrix`: the three sufficient conditions of
  `sec:successful_recovery` (`main.tex:844-849`) guarantee both forward optimality of `[x*; y*]`
  and recovery of an optimal primary assignment from every global minimizer of `Ã`.
* `isQuboGlobalMin_augmentMatrix_nonneg_recovery` and
  `isQuboGlobalMin_decoy_eq_zero_of_pos_diag`: specialization to `B ≥ 0`, `C ≥ 0`, `y* = 0`
  (`main.tex:851-853`) plus uniqueness of `y = 0` when `C` has positive diagonal.
* `quboEval_permuteQubo`, `isQuboGlobalMin_permuteQubo_iff`: permutation invariance
  (`main.tex:899-907`).
* `enigmaII_recovery`, `enigmaII_encode_isGlobalMin`: end-to-end Enigma-II recovery theorem.
* `rouletteInverseProb_anti`, `card_enigmaII_keyspace`, `enigmaII_complete_graph_preserved`,
  `enigmaII_relative_overhead_tendsto_zero`.
-/

public section

namespace Papers.arxiv_2311_13546

open Finset Filter Matrix
open scoped Topology

/-! ### Block augmentation and sufficient conditions for recovery -/

/-- Decoy-augmented block QUBO matrix `Ã = [[A, B], [Bᵀ, C]]` (`eqn:A_tilde`, `main.tex:785-792`).
-/
def augmentMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks A B Bᵀ C

/-- Top-left block entry of `augmentMatrix`. -/
@[simp]
theorem augmentMatrix_apply_inl_inl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ) (i j : Fin n) :
    augmentMatrix A B C (.inl i) (.inl j) = A i j := by
  rfl

/-- Top-right block entry of `augmentMatrix`. -/
@[simp]
theorem augmentMatrix_apply_inl_inr {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    augmentMatrix A B C (.inl i) (.inr j) = B i j := by
  rfl

/-- Bottom-left block entry of `augmentMatrix`. -/
@[simp]
theorem augmentMatrix_apply_inr_inl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    augmentMatrix A B C (.inr i) (.inl j) = B j i := by
  rfl

/-- Bottom-right block entry of `augmentMatrix`. -/
@[simp]
theorem augmentMatrix_apply_inr_inr {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    augmentMatrix A B C (.inr i) (.inr j) = C i j := by
  rfl

/-- `augmentMatrix A B C` is symmetric whenever `A` and `C` are symmetric. -/
theorem augmentMatrix_isSymm {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (hC : C.IsSymm) :
    (augmentMatrix A B C).IsSymm := by
  unfold augmentMatrix
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hA.eq, hC.eq, Matrix.transpose_transpose]

/-- Block quadratic expansion (`main.tex:818-836`):
`[x; y]ᵀ [[A, B], [Bᵀ, C]] [x; y] = xᵀ A x + 2 xᵀ B y + yᵀ C y`. -/
theorem quboEval_augmentMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    quboEval (augmentMatrix A B C) (Sum.elim x y) =
      quboEval A x + 2 * (x ⬝ᵥ (B *ᵥ y)) + quboEval C y := by
  rw [quboEval_eq, quboEval_eq, quboEval_eq, augmentMatrix, Matrix.fromBlocks_mulVec,
    Matrix.dotProduct_block]
  have h1 : (Sum.elim x y) ∘ Sum.inl = x := rfl
  have h2 : (Sum.elim x y) ∘ Sum.inr = y := rfl
  have h3 : (Sum.elim (A *ᵥ x + B *ᵥ y) (Bᵀ *ᵥ x + C *ᵥ y)) ∘ Sum.inl = A *ᵥ x + B *ᵥ y := rfl
  have h4 : (Sum.elim (A *ᵥ x + B *ᵥ y) (Bᵀ *ᵥ x + C *ᵥ y)) ∘ Sum.inr = Bᵀ *ᵥ x + C *ᵥ y := rfl
  rw [h1, h2, h3, h4, dotProduct_add, dotProduct_add]
  have hcross : y ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hcross]
  ring

/-- Nonnegativity of the cross term `xᵀ B y` when `B ≥ 0` and `x, y` are binary vectors. -/
theorem cross_term_nonneg_of_nonneg {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : IsBinaryVec x) (hy : IsBinaryVec y) :
    0 ≤ x ⬝ᵥ (B *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  refine mul_nonneg (hx.nonneg i) ?_
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hy.nonneg j)

/-- **Forward optimality under the three sufficient conditions** (`sec:successful_recovery`,
`main.tex:844-849`): if `B ≥ 0`, `yStar` minimizes `yᵀ C y` on `{0, 1}ᵐ`, and `xᵀ B yStar = 0`
for all binary `x`, then extending any global minimizer `xStar` of `A` by `yStar` gives a global
minimizer `[xStar; yStar]` of `augmentMatrix A B C`. -/
theorem isQuboGlobalMin_augmentMatrix_of_sufficient {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {B : Matrix (Fin n) (Fin m) ℝ}
    (C : Matrix (Fin m) (Fin m) ℝ) {xStar : Fin n → ℝ} {yStar : Fin m → ℝ}
    (hB : ∀ i j, 0 ≤ B i j)
    (hxStar : IsQuboGlobalMin A xStar)
    (hyStar : IsQuboGlobalMin C yStar)
    (horth : ∀ x, IsBinaryVec x → x ⬝ᵥ (B *ᵥ yStar) = 0) :
    IsQuboGlobalMin (augmentMatrix A B C) (Sum.elim xStar yStar) := by
  rw [isQuboGlobalMin_iff] at hxStar hyStar ⊢
  refine ⟨isBinaryVec_sumElim_iff.2 ⟨hxStar.1, hyStar.1⟩, fun u hu ↦ ?_⟩
  have hu_eq : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by
    funext k
    cases k <;> rfl
  have hux : IsBinaryVec (u ∘ Sum.inl) :=
    isBinaryVec_iff.2 (fun i ↦ (isBinaryVec_iff.1 hu) (.inl i))
  have huy : IsBinaryVec (u ∘ Sum.inr) :=
    isBinaryVec_iff.2 (fun j ↦ (isBinaryVec_iff.1 hu) (.inr j))
  rw [hu_eq, quboEval_augmentMatrix, quboEval_augmentMatrix, horth xStar hxStar.1]
  have h1 := hxStar.2 (u ∘ Sum.inl) hux
  have h2 := hyStar.2 (u ∘ Sum.inr) huy
  have h3 := cross_term_nonneg_of_nonneg hB hux huy
  linarith

/-- **Converse recovery under the three sufficient conditions** (`sec:successful_recovery`,
`main.tex:810-849`): under the same three conditions on `B`, `C`, and `yStar`, for *every* global
minimizer `u` of `augmentMatrix A B C`, its primary prefix `u ∘ Sum.inl` is guaranteed to be a
global minimizer of `A` (and `u ∘ Sum.inr` minimizes `C` with vanishing cross term). -/
theorem isQuboGlobalMin_primary_of_augmentMatrix {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {B : Matrix (Fin n) (Fin m) ℝ}
    (C : Matrix (Fin m) (Fin m) ℝ) {yStar : Fin m → ℝ}
    (hB : ∀ i j, 0 ≤ B i j)
    (hyStar : IsQuboGlobalMin C yStar)
    (horth : ∀ x, IsBinaryVec x → x ⬝ᵥ (B *ᵥ yStar) = 0)
    {u : Fin n ⊕ Fin m → ℝ} (hu : IsQuboGlobalMin (augmentMatrix A B C) u) :
    IsQuboGlobalMin A (u ∘ Sum.inl) ∧
      IsQuboGlobalMin C (u ∘ Sum.inr) ∧
      (u ∘ Sum.inl) ⬝ᵥ (B *ᵥ (u ∘ Sum.inr)) = 0 := by
  obtain ⟨xStar, hxStar, _⟩ := exists_isQuboGlobalMin A
  have hu_bin : IsBinaryVec u := (isQuboGlobalMin_iff.1 hu).1
  have hux : IsBinaryVec (u ∘ Sum.inl) :=
    isBinaryVec_iff.2 (fun i ↦ (isBinaryVec_iff.1 hu_bin) (.inl i))
  have huy : IsBinaryVec (u ∘ Sum.inr) :=
    isBinaryVec_iff.2 (fun j ↦ (isBinaryVec_iff.1 hu_bin) (.inr j))
  have hxStar' := isQuboGlobalMin_iff.1 hxStar
  have hyStar' := isQuboGlobalMin_iff.1 hyStar
  have hopt_le := (isQuboGlobalMin_iff.1 hu).2 (Sum.elim xStar yStar)
    (isBinaryVec_sumElim_iff.2 ⟨hxStar'.1, hyStar'.1⟩)
  have hu_eq : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by
    funext k
    cases k <;> rfl
  rw [hu_eq, quboEval_augmentMatrix, quboEval_augmentMatrix, horth xStar hxStar'.1] at hopt_le
  have h1 : quboEval A xStar ≤ quboEval A (u ∘ Sum.inl) := hxStar'.2 _ hux
  have h2 : quboEval C yStar ≤ quboEval C (u ∘ Sum.inr) := hyStar'.2 _ huy
  have h3 : 0 ≤ (u ∘ Sum.inl) ⬝ᵥ (B *ᵥ (u ∘ Sum.inr)) :=
    cross_term_nonneg_of_nonneg hB hux huy
  have hA_eq : quboEval A (u ∘ Sum.inl) = quboEval A xStar := by linarith
  have hC_eq : quboEval C (u ∘ Sum.inr) = quboEval C yStar := by linarith
  have hcross_eq : (u ∘ Sum.inl) ⬝ᵥ (B *ᵥ (u ∘ Sum.inr)) = 0 := by linarith
  refine ⟨?_, ?_, hcross_eq⟩
  · rw [isQuboGlobalMin_iff]
    exact ⟨hux, fun w hw ↦ hA_eq.symm ▸ hxStar'.2 w hw⟩
  · rw [isQuboGlobalMin_iff]
    exact ⟨huy, fun w hw ↦ hC_eq.symm ▸ hyStar'.2 w hw⟩

/-- When `C` is entrywise nonnegative, `y = 0` is a global minimizer of `yᵀ C y` on `{0, 1}ᵐ`
with value `0` (`main.tex:852-853`). -/
theorem isQuboGlobalMin_zero_of_nonneg {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) :
    IsQuboGlobalMin C 0 := by
  rw [isQuboGlobalMin_iff]
  refine ⟨isBinaryVec_zero, fun y hy ↦ ?_⟩
  rw [quboEval_eq, quboEval_eq]
  have h0 : (0 : Fin m → ℝ) ⬝ᵥ (C *ᵥ 0) = 0 := by simp
  rw [h0]
  exact cross_term_nonneg_of_nonneg hC hy hy

/-- Specialization of Enigma-II recovery to `B ≥ 0`, `C ≥ 0`, and `y* = 0` (`main.tex:851-853`):
the minimum value is unchanged, `[x*; 0]` is optimal whenever `x*` is optimal, and every global
minimizer of `augmentMatrix A B C` has an optimal primary prefix. -/
theorem isQuboGlobalMin_augmentMatrix_nonneg_recovery {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i j, 0 ≤ C i j) :
    (quboMinVal (augmentMatrix A B C) = quboMinVal A) ∧
    (∀ xStar, IsQuboGlobalMin A xStar →
      IsQuboGlobalMin (augmentMatrix A B C) (Sum.elim xStar 0)) ∧
    (∀ u, IsQuboGlobalMin (augmentMatrix A B C) u → IsQuboGlobalMin A (u ∘ Sum.inl)) := by
  have hy0 : IsQuboGlobalMin C 0 := isQuboGlobalMin_zero_of_nonneg hC
  have horth : ∀ x, IsBinaryVec x → x ⬝ᵥ (B *ᵥ (0 : Fin m → ℝ)) = 0 := fun x _ ↦ by simp
  have hfwd : ∀ xStar, IsQuboGlobalMin A xStar →
      IsQuboGlobalMin (augmentMatrix A B C) (Sum.elim xStar 0) :=
    fun xStar hxStar ↦ isQuboGlobalMin_augmentMatrix_of_sufficient A C hB hxStar hy0 horth
  have hrec : ∀ u, IsQuboGlobalMin (augmentMatrix A B C) u → IsQuboGlobalMin A (u ∘ Sum.inl) :=
    fun u hu ↦ (isQuboGlobalMin_primary_of_augmentMatrix A C hB hy0 horth hu).1
  refine ⟨?_, hfwd, hrec⟩
  obtain ⟨xStar, hxStar, hval⟩ := exists_isQuboGlobalMin A
  have hmin_aug := hfwd xStar hxStar
  have hval_aug := (isQuboGlobalMin_iff_eval_eq_quboMinVal (augmentMatrix A B C)).1 hmin_aug
  have hC0 : quboEval C 0 = 0 := by rw [quboEval_eq]; simp
  rw [quboEval_augmentMatrix, hC0] at hval_aug
  simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero] at hval_aug
  linarith

/-- If `C` is nonnegative and has strictly positive diagonal entries `0 < C j j`, then `y = 0` is
the *unique* global minimizer of `yᵀ C y` on `{0, 1}ᵐ`, forcing every global minimizer of
`augmentMatrix A B C` to vanish identically on the decoy coordinates. -/
theorem isQuboGlobalMin_decoy_eq_zero_of_pos_diag {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i j, 0 ≤ C i j) (hdiag : ∀ j, 0 < C j j)
    {u : Fin n ⊕ Fin m → ℝ} (hu : IsQuboGlobalMin (augmentMatrix A B C) u) :
    u ∘ Sum.inr = 0 := by
  have hy0 : IsQuboGlobalMin C 0 := isQuboGlobalMin_zero_of_nonneg hC
  have horth : ∀ x, IsBinaryVec x → x ⬝ᵥ (B *ᵥ (0 : Fin m → ℝ)) = 0 := fun x _ ↦ by simp
  have hCmin := (isQuboGlobalMin_primary_of_augmentMatrix A C hB hy0 horth hu).2.1
  have hy_bin : IsBinaryVec (u ∘ Sum.inr) := (isQuboGlobalMin_iff.1 hCmin).1
  have hy_le : quboEval C (u ∘ Sum.inr) ≤ 0 := by
    have hle := (isQuboGlobalMin_iff.1 hCmin).2 0 isBinaryVec_zero
    have h0 : quboEval C 0 = 0 := by rw [quboEval_eq]; simp
    linarith
  rw [quboEval_binary_split C hy_bin] at hy_le
  simp only [Function.comp_apply] at hy_le
  have hoff_nonneg :
      0 ≤ ∑ i : Fin m, ∑ j : Fin m with i < j,
        (C i j + C j i) * (u (.inr i)) * (u (.inr j)) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (mul_nonneg (add_nonneg (hC i j) (hC j i)) (hy_bin.nonneg i))
      (hy_bin.nonneg j)
  have hdiag_le : ∑ i : Fin m, C i i * u (.inr i) ≤ 0 := by linarith
  have hdiag_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ C i i * u (.inr i) :=
    fun i _ ↦ mul_nonneg (le_of_lt (hdiag i)) (hy_bin.nonneg i)
  have hdiag_eq : ∑ i : Fin m, C i i * u (.inr i) = 0 :=
    le_antisymm hdiag_le (Finset.sum_nonneg hdiag_nonneg)
  funext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hdiag_nonneg).1 hdiag_eq j (Finset.mem_univ j)
  rcases mul_eq_zero.1 hj with hC0 | hu0
  · linarith [hdiag j]
  · exact hu0

/-! ### Permutation matrices and qubit permutation invariance -/

/-- Every Mathlib permutation matrix `σ.permMatrix ℝ` satisfies PaperLib's
`Matrix.IsPermutationMatrix` predicate (each row and column has a unique `1` and `0`s elsewhere,
matching `main.tex:897`). -/
theorem permMatrix_isPermutationMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    (σ.permMatrix ℝ).IsPermutationMatrix :=
  ⟨σ, rfl⟩

/-- Orthogonality of permutation matrices: `Pᵀ * P = 1` (`main.tex:899`). -/
private theorem permMatrix_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Orthogonality of permutation matrices: `P * Pᵀ = 1` (`main.tex:899`). -/
private theorem permMatrix_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Applying `Pᵀ` inverts `P` on vectors (`main.tex:934`). -/
private theorem permMatrix_transpose_mulVec_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (v : ι → ℝ) :
    (σ.permMatrix ℝ)ᵀ *ᵥ (σ.permMatrix ℝ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, permMatrix_transpose_mul_self, Matrix.one_mulVec]

/-- Applying `P` inverts `Pᵀ` on vectors. -/
private theorem permMatrix_mulVec_transpose_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (v : ι → ℝ) :
    σ.permMatrix ℝ *ᵥ ((σ.permMatrix ℝ)ᵀ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, permMatrix_mul_transpose_self, Matrix.one_mulVec]

/-- Permutation matrices preserve binary vectors (`main.tex:897`). -/
theorem isBinaryVec_permMatrix_mulVec_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (v : ι → ℝ) :
    IsBinaryVec (σ.permMatrix ℝ *ᵥ v) ↔ IsBinaryVec v := by
  rw [Matrix.permMatrix_mulVec]
  exact isBinaryVec_comp_equiv_iff σ

/-- Permuted QUBO matrix `Â = P Ã Pᵀ` (`main.tex:907`). -/
def permuteQubo {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ

/-- Permuting a symmetric QUBO matrix preserves symmetry. -/
theorem permuteQubo_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (permuteQubo σ M).IsSymm := by
  unfold permuteQubo
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

/-- Entry formula for `permuteQubo`: `(permuteQubo σ M) i j = M (σ i) (σ j)`. -/
theorem permuteQubo_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (M : Matrix ι ι ℝ) (i j : ι) :
    permuteQubo σ M i j = M (σ i) (σ j) := by
  unfold permuteQubo
  rw [Matrix.mul_assoc]
  have h1 : (σ.permMatrix ℝ * (M * (σ.permMatrix ℝ)ᵀ)) i j =
      (M * (σ.permMatrix ℝ)ᵀ) (σ i) j := by
    calc
      (σ.permMatrix ℝ * (M * (σ.permMatrix ℝ)ᵀ)) i j =
          (σ.permMatrix ℝ *ᵥ fun k ↦ (M * (σ.permMatrix ℝ)ᵀ) k j) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      _ = (M * (σ.permMatrix ℝ)ᵀ) (σ i) j := by
        rw [Matrix.permMatrix_mulVec]
        rfl
  have h2 : (M * (σ.permMatrix ℝ)ᵀ) (σ i) j = M (σ i) (σ j) := by
    calc
      (M * (σ.permMatrix ℝ)ᵀ) (σ i) j =
          (σ.permMatrix ℝ *ᵥ fun k ↦ M (σ i) k) j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = M (σ i) (σ j) := by
        rw [Matrix.permMatrix_mulVec]
        rfl
  exact h1.trans h2

/-- Graph isomorphism induced by `permuteQubo`: `matrixSupportGraph (permuteQubo σ M)` is
isomorphic to `matrixSupportGraph M` via `σ`. -/
def permuteQuboSupportIso {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (M : Matrix ι ι ℝ) :
    matrixSupportGraph (permuteQubo σ M) ≃g matrixSupportGraph M where
  toEquiv := σ
  map_rel_iff' := by
    intro i j
    simp only [matrixSupportGraph_adj_iff, permuteQubo_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- **Permutation invariance of the QUBO objective** (`main.tex:899-907`):
`(P x̃)ᵀ (P Ã Pᵀ) (P x̃) = x̃ᵀ Ã x̃`. -/
theorem quboEval_permuteQubo {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    quboEval (permuteQubo σ M) (σ.permMatrix ℝ *ᵥ v) = quboEval M v := by
  rw [quboEval_eq, quboEval_eq, permuteQubo]
  calc
    (σ.permMatrix ℝ *ᵥ v) ⬝ᵥ ((σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ) *ᵥ (σ.permMatrix ℝ *ᵥ v))
        = (σ.permMatrix ℝ *ᵥ v) ⬝ᵥ
            (σ.permMatrix ℝ *ᵥ (M *ᵥ ((σ.permMatrix ℝ)ᵀ *ᵥ (σ.permMatrix ℝ *ᵥ v)))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (σ.permMatrix ℝ *ᵥ v) ⬝ᵥ (σ.permMatrix ℝ *ᵥ (M *ᵥ v)) := by
          rw [permMatrix_transpose_mulVec_cancel]
    _ = ((σ.permMatrix ℝ)ᵀ *ᵥ (σ.permMatrix ℝ *ᵥ v)) ⬝ᵥ (M *ᵥ v) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (M *ᵥ v) := by
          rw [permMatrix_transpose_mulVec_cancel]

/-- Global minimizers under permutation correspond bijectively via `v ↦ P v` (`main.tex:933-935`).
-/
theorem isQuboGlobalMin_permuteQubo_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    IsQuboGlobalMin (permuteQubo σ M) v ↔ IsQuboGlobalMin M ((σ.permMatrix ℝ)ᵀ *ᵥ v) := by
  have hv_bin : IsBinaryVec ((σ.permMatrix ℝ)ᵀ *ᵥ v) ↔ IsBinaryVec v := by
    rw [Matrix.transpose_permMatrix]
    exact isBinaryVec_permMatrix_mulVec_iff σ⁻¹ v
  have hval : quboEval (permuteQubo σ M) v = quboEval M ((σ.permMatrix ℝ)ᵀ *ᵥ v) := by
    conv_lhs => rw [← permMatrix_mulVec_transpose_cancel σ v]
    exact quboEval_permuteQubo σ M ((σ.permMatrix ℝ)ᵀ *ᵥ v)
  rw [isQuboGlobalMin_iff, isQuboGlobalMin_iff, hv_bin, hval]
  constructor
  · rintro ⟨hv, hmin⟩
    refine ⟨hv, fun w hw ↦ ?_⟩
    have h1 := hmin (σ.permMatrix ℝ *ᵥ w) ((isBinaryVec_permMatrix_mulVec_iff σ w).2 hw)
    rw [quboEval_permuteQubo] at h1
    exact h1
  · rintro ⟨hv, hmin⟩
    refine ⟨hv, fun w hw ↦ ?_⟩
    have h1 := hmin ((σ.permMatrix ℝ)ᵀ *ᵥ w) (by
      rw [Matrix.transpose_permMatrix]
      exact (isBinaryVec_permMatrix_mulVec_iff σ⁻¹ w).2 hw)
    have hw_eq : quboEval (permuteQubo σ M) w = quboEval M ((σ.permMatrix ℝ)ᵀ *ᵥ w) := by
      conv_lhs => rw [← permMatrix_mulVec_transpose_cancel σ w]
      exact quboEval_permuteQubo σ M ((σ.permMatrix ℝ)ᵀ *ᵥ w)
    rw [hw_eq]
    exact h1

/-! ### Full end-to-end Enigma-II encoding and decryption -/

/-- Reindex the augmented `(Fin n ⊕ Fin m)` block matrix onto `Fin (n + m)` via
`finSumFinEquiv`. -/
def augmentMatrixFin {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  (augmentMatrix A B C).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Entry formula for `augmentMatrixFin`. -/
theorem augmentMatrixFin_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ) (a b : Fin (n + m)) :
    augmentMatrixFin A B C a b =
      augmentMatrix A B C (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) := by
  rfl

/-- `augmentMatrixFin` is symmetric whenever `A` and `C` are symmetric. -/
theorem augmentMatrixFin_isSymm {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (hC : C.IsSymm) :
    (augmentMatrixFin A B C).IsSymm := by
  unfold augmentMatrixFin
  rw [Matrix.IsSymm, Matrix.transpose_submatrix, (augmentMatrix_isSymm hA hC).eq]

/-- Reindexing along `finSumFinEquiv` preserves `quboEval`. -/
theorem quboEval_augmentMatrixFin {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin (n + m) → ℝ) :
    quboEval (augmentMatrixFin A B C) u =
      quboEval (augmentMatrix A B C) (u ∘ finSumFinEquiv) := by
  rw [quboEval_eq, quboEval_eq, augmentMatrixFin]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  calc
    ∑ i : Fin (n + m), u i * ∑ j : Fin (n + m),
        augmentMatrix A B C (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) * u j
        = ∑ i : Fin n ⊕ Fin m, u (finSumFinEquiv i) * ∑ j : Fin (n + m),
            augmentMatrix A B C i (finSumFinEquiv.symm j) * u j := by
          refine (Fintype.sum_equiv finSumFinEquiv _ _ fun i ↦ ?_).symm
          simp
    _ = ∑ i : Fin n ⊕ Fin m, u (finSumFinEquiv i) * ∑ j : Fin n ⊕ Fin m,
            augmentMatrix A B C i j * u (finSumFinEquiv j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          refine (Fintype.sum_equiv finSumFinEquiv _ _ fun j ↦ ?_).symm
          simp

/-- Reindexing preserves QUBO global minimizers. -/
theorem isQuboGlobalMin_augmentMatrixFin_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin (n + m) → ℝ) :
    IsQuboGlobalMin (augmentMatrixFin A B C) u ↔
      IsQuboGlobalMin (augmentMatrix A B C) (u ∘ finSumFinEquiv) := by
  rw [isQuboGlobalMin_iff, isQuboGlobalMin_iff, isBinaryVec_comp_equiv_iff finSumFinEquiv,
    quboEval_augmentMatrixFin]
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨hu, fun w hw ↦ ?_⟩
    have h1 := hmin (w ∘ finSumFinEquiv.symm)
      ((isBinaryVec_comp_equiv_iff finSumFinEquiv.symm).2 hw)
    rw [quboEval_augmentMatrixFin] at h1
    have hcomp : (w ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = w := by
      funext k; simp
    rwa [hcomp] at h1
  · rintro ⟨hu, hmin⟩
    refine ⟨hu, fun w hw ↦ ?_⟩
    rw [quboEval_augmentMatrixFin]
    exact hmin (w ∘ finSumFinEquiv) ((isBinaryVec_comp_equiv_iff finSumFinEquiv).2 hw)

/-- Full **Enigma-II** encoding (`sec:e2`, `main.tex:753-926`):
1. Convert Ising `H` to symmetric QUBO matrix `A` with offset `c₀`,
2. Embed `m` decoy qubits via `augmentMatrixFin A B C`,
3. Permute all `n + m` qubits via `P = σ.permMatrix ℝ` to `Â = P Ã Pᵀ`,
4. Convert back to Ising `quboToIsing Â c₀`,
5. Apply Enigma-I with target set `T` and scale `τ`. -/
noncomputable def enigmaIIEncode {n m : ℕ} (H : IsingHamiltonian n)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin (n + m))) (T : Finset (Fin (n + m))) (τ : ℝ) :
    IsingHamiltonian (n + m) :=
  enigmaI T τ
    (quboToIsing
      (permuteQubo σ (augmentMatrixFin (isingToQuboMatrix H) B C))
      (isingToQuboOffset H))

/-- For symmetric decoy matrix `C` and nonzero `τ`, the problem graph of `enigmaIIEncode` equals
the off-diagonal support graph of `permuteQubo σ (augmentMatrixFin (isingToQuboMatrix H) B C)`. -/
theorem problemGraph_enigmaIIEncode {n m : ℕ} (H : IsingHamiltonian n)
    (B : Matrix (Fin n) (Fin m) ℝ) {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsSymm)
    (σ : Equiv.Perm (Fin (n + m))) (T : Finset (Fin (n + m))) {τ : ℝ} (hτ : τ ≠ 0) :
    (enigmaIIEncode H B C σ T τ).problemGraph =
      matrixSupportGraph (permuteQubo σ (augmentMatrixFin (isingToQuboMatrix H) B C)) := by
  have hperm_symm : (permuteQubo σ (augmentMatrixFin (isingToQuboMatrix H) B C)).IsSymm :=
    permuteQubo_isSymm σ (augmentMatrixFin_isSymm (isingToQuboMatrix_isSymm H) hC)
  unfold enigmaIIEncode
  rw [problemGraph_enigmaI T hτ, problemGraph_quboToIsing hperm_symm]

/-- Full **Enigma-II** decoding (`main.tex:928-938`):
1. Undo Enigma-I spin flips on `T`,
2. Map spins to binary `x̂ = binaryOfSpin z'`,
3. Unpermute via `x̃ = Pᵀ x̂`,
4. Extract the first `n` primary coordinates and map back to spins. -/
noncomputable def enigmaIIDecode {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (T : Finset (Fin (n + m))) (z : Fin (n + m) → ℝ) : Fin n → ℝ :=
  spinOfBinary (fun i : Fin n ↦
    ((σ.permMatrix ℝ)ᵀ *ᵥ binaryOfSpin (flipSpin T z)) (finSumFinEquiv (.inl i)))

/-- Embed a primary spin vector `z` with zero decoy binary variables through the Enigma-II
forward map (binary → append `0` → permute `P` → spin → flip `T`). -/
noncomputable def enigmaIIEncodeSpin {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (T : Finset (Fin (n + m))) (z : Fin n → ℝ) : Fin (n + m) → ℝ :=
  flipSpin T (spinOfBinary
    (σ.permMatrix ℝ *ᵥ ((Sum.elim (binaryOfSpin z) (0 : Fin m → ℝ)) ∘ finSumFinEquiv.symm)))

/-- Round-trip: `enigmaIIDecode σ T (enigmaIIEncodeSpin σ T z) = z`. -/
theorem enigmaIIDecode_enigmaIIEncodeSpin {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (T : Finset (Fin (n + m))) (z : Fin n → ℝ) :
    enigmaIIDecode σ T (enigmaIIEncodeSpin σ T z) = z := by
  unfold enigmaIIDecode enigmaIIEncodeSpin
  rw [flipSpin_flipSpin, binaryOfSpin_spinOfBinary, permMatrix_transpose_mulVec_cancel]
  funext i
  simp [spinOfBinary_apply, binaryOfSpin_apply]
  ring

/-- **End-to-end Enigma-II Recovery Theorem** (`sec:e2`, `sec:successful_recovery`,
`main.tex:808-938`): for any nonnegative decoy matrices `B ≥ 0`, `C ≥ 0`, any permutation `σ`,
any target set `T`, and any positive scale `τ > 0`, every global minimizer `zStar` of the
obfuscated Hamiltonian `enigmaIIEncode H B C σ T τ` decodes via `enigmaIIDecode σ T zStar` to
a global minimizer of the original Ising Hamiltonian `H`. -/
theorem enigmaII_recovery {n m : ℕ} (H : IsingHamiltonian n)
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i j, 0 ≤ C i j)
    (σ : Equiv.Perm (Fin (n + m))) (T : Finset (Fin (n + m))) {τ : ℝ} (hτ : 0 < τ)
    {zStar : Fin (n + m) → ℝ} (hzStar : (enigmaIIEncode H B C σ T τ).IsGlobalMin zStar) :
    H.IsGlobalMin (enigmaIIDecode σ T zStar) := by
  have h1 : (quboToIsing
      (permuteQubo σ (augmentMatrixFin (isingToQuboMatrix H) B C))
      (isingToQuboOffset H)).IsGlobalMin (flipSpin T zStar) :=
    (isGlobalMin_enigmaI_iff T hτ _ zStar).1 hzStar
  have h2 : IsQuboGlobalMin
      (permuteQubo σ (augmentMatrixFin (isingToQuboMatrix H) B C))
      (binaryOfSpin (flipSpin T zStar)) := by
    rw [isQuboGlobalMin_iff_quboToIsing _ (isingToQuboOffset H), spinOfBinary_binaryOfSpin]
    exact h1
  have h3 : IsQuboGlobalMin
      (augmentMatrixFin (isingToQuboMatrix H) B C)
      ((σ.permMatrix ℝ)ᵀ *ᵥ binaryOfSpin (flipSpin T zStar)) :=
    (isQuboGlobalMin_permuteQubo_iff σ _ _).1 h2
  have h4 : IsQuboGlobalMin
      (augmentMatrix (isingToQuboMatrix H) B C)
      (((σ.permMatrix ℝ)ᵀ *ᵥ binaryOfSpin (flipSpin T zStar)) ∘ finSumFinEquiv) :=
    (isQuboGlobalMin_augmentMatrixFin_iff _ _ _ _).1 h3
  have h5 : IsQuboGlobalMin (isingToQuboMatrix H)
      (fun i : Fin n ↦
        ((σ.permMatrix ℝ)ᵀ *ᵥ binaryOfSpin (flipSpin T zStar)) (finSumFinEquiv (.inl i))) :=
    (isQuboGlobalMin_augmentMatrix_nonneg_recovery (isingToQuboMatrix H) hB hC).2.2 _ h4
  rw [isGlobalMin_ising_iff_qubo, enigmaIIDecode, binaryOfSpin_spinOfBinary]
  exact h5

/-- **End-to-end Enigma-II Forward Optimality**: every global minimizer `z` of `H` embeds via
`enigmaIIEncodeSpin` (with zero decoy bits) to a global minimizer of
`enigmaIIEncode H B C σ T τ`, with exact energy `τ * H.eval z`. -/
theorem enigmaII_encode_isGlobalMin {n m : ℕ} (H : IsingHamiltonian n)
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i j, 0 ≤ C i j)
    (σ : Equiv.Perm (Fin (n + m))) (T : Finset (Fin (n + m))) {τ : ℝ} (hτ : 0 < τ)
    {z : Fin n → ℝ} (hz : H.IsGlobalMin z) :
    (enigmaIIEncode H B C σ T τ).IsGlobalMin (enigmaIIEncodeSpin σ T z) ∧
      (enigmaIIEncode H B C σ T τ).eval (enigmaIIEncodeSpin σ T z) = τ * H.eval z := by
  have hx : IsQuboGlobalMin (isingToQuboMatrix H) (binaryOfSpin z) :=
    (isGlobalMin_ising_iff_qubo H z).1 hz
  have haug : IsQuboGlobalMin (augmentMatrix (isingToQuboMatrix H) B C)
      (Sum.elim (binaryOfSpin z) (0 : Fin m → ℝ)) :=
    (isQuboGlobalMin_augmentMatrix_nonneg_recovery (isingToQuboMatrix H) hB hC).2.1 _ hx
  have hfin : IsQuboGlobalMin (augmentMatrixFin (isingToQuboMatrix H) B C)
      ((Sum.elim (binaryOfSpin z) (0 : Fin m → ℝ)) ∘ finSumFinEquiv.symm) := by
    rw [isQuboGlobalMin_augmentMatrixFin_iff]
    have hcomp : ((Sum.elim (binaryOfSpin z) (0 : Fin m → ℝ)) ∘ finSumFinEquiv.symm) ∘
        finSumFinEquiv = Sum.elim (binaryOfSpin z) 0 := by
      funext k; simp
    rwa [hcomp]
  have hperm : IsQuboGlobalMin
      (permuteQubo σ (augmentMatrixFin (isingToQuboMatrix H) B C))
      (σ.permMatrix ℝ *ᵥ ((Sum.elim (binaryOfSpin z) (0 : Fin m → ℝ)) ∘ finSumFinEquiv.symm)) := by
    rw [isQuboGlobalMin_permuteQubo_iff, permMatrix_transpose_mulVec_cancel]
    exact hfin
  have hising : (quboToIsing
      (permuteQubo σ (augmentMatrixFin (isingToQuboMatrix H) B C))
      (isingToQuboOffset H)).IsGlobalMin
      (spinOfBinary (σ.permMatrix ℝ *ᵥ
        ((Sum.elim (binaryOfSpin z) (0 : Fin m → ℝ)) ∘ finSumFinEquiv.symm))) :=
    (isQuboGlobalMin_iff_quboToIsing _ (isingToQuboOffset H) _).1 hperm
  have hmin : (enigmaIIEncode H B C σ T τ).IsGlobalMin (enigmaIIEncodeSpin σ T z) := by
    rw [enigmaIIEncode, isGlobalMin_enigmaI_iff T hτ, enigmaIIEncodeSpin, flipSpin_flipSpin]
    exact hising
  refine ⟨hmin, ?_⟩
  have hspin_enc : IsSpinVec (spinOfBinary (σ.permMatrix ℝ *ᵥ
      ((Sum.elim (binaryOfSpin z) (0 : Fin m → ℝ)) ∘ finSumFinEquiv.symm))) :=
    (IsingHamiltonian.isGlobalMin_iff.1 hising).1
  rw [enigmaIIEncode, eval_enigmaI, enigmaIIEncodeSpin, flipSpin_flipSpin,
    eval_quboToIsing _ _ hspin_enc, binaryOfSpin_spinOfBinary, quboEval_permuteQubo,
    quboEval_augmentMatrixFin]
  have hcomp : ((Sum.elim (binaryOfSpin z) (0 : Fin m → ℝ)) ∘ finSumFinEquiv.symm) ∘
      finSumFinEquiv = Sum.elim (binaryOfSpin z) 0 := by
    funext k; simp
  have hC0 : quboEval C 0 = 0 := by rw [quboEval_eq]; simp
  rw [hcomp, quboEval_augmentMatrix, hC0]
  simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]
  have hz_bin : IsBinaryVec (binaryOfSpin z) :=
    isBinaryVec_binaryOfSpin (IsingHamiltonian.isGlobalMin_iff.1 hz).1
  have heval := eval_ising_eq_quboEval H hz_bin
  rw [spinOfBinary_binaryOfSpin] at heval
  rw [heval]

/-! ### Roulette-wheel uniformization, security analysis, and asymptotics -/

/-- Inverse-probability roulette-wheel sector value `Rᵢ = 1 / pᵢ` (`sec:decoy_weights`,
`main.tex:887`). -/
noncomputable def rouletteInverseWeight {b : ℕ} (p : Fin b → ℝ) (i : Fin b) : ℝ :=
  (p i)⁻¹

/-- Normalized inverse-probability roulette-wheel selection probability
`qᵢ = Rᵢ / ∑ j, Rⱼ` (`sec:decoy_weights`, `main.tex:885-888`). -/
noncomputable def rouletteInverseProb {b : ℕ} (p : Fin b → ℝ) (i : Fin b) : ℝ :=
  rouletteInverseWeight p i / ∑ j : Fin b, rouletteInverseWeight p j

/-- Properties of inverse-probability roulette-wheel decoy-weight sampling (`sec:decoy_weights`,
`main.tex:885-888`): `pᵢ * Rᵢ = 1`, `q` is a strictly positive probability distribution, and rarer
bins (`pᵢ < pⱼ`) receive strictly higher selection probability (`qⱼ < qᵢ`). -/
theorem rouletteInverseProb_spec {b : ℕ} [NeZero b] {p : Fin b → ℝ} (hp : ∀ i, 0 < p i) :
    (∀ i, p i * rouletteInverseWeight p i = 1) ∧
    IsProbDist (rouletteInverseProb p) ∧
    (∀ i j, p i < p j → rouletteInverseProb p j < rouletteInverseProb p i) := by
  have hR_pos : ∀ i, 0 < rouletteInverseWeight p i := fun i ↦ inv_pos.mpr (hp i)
  have hsum_pos : 0 < ∑ j : Fin b, rouletteInverseWeight p j :=
    Finset.sum_pos (fun j _ ↦ hR_pos j) Finset.univ_nonempty
  refine ⟨fun i ↦ mul_inv_cancel₀ (ne_of_gt (hp i)), ?_, ?_⟩
  · rw [isProbDist_iff]
    refine ⟨fun i ↦ div_nonneg (le_of_lt (hR_pos i)) (le_of_lt hsum_pos), ?_⟩
    simp only [rouletteInverseProb, ← Finset.sum_div]
    exact div_self (ne_of_gt hsum_pos)
  · intro i j hij
    unfold rouletteInverseProb rouletteInverseWeight
    have hinv : (p j)⁻¹ < (p i)⁻¹ := (inv_lt_inv₀ (hp j) (hp i)).2 hij
    exact div_lt_div_of_pos_right hinv hsum_pos

/-- **Enigma-II (and Enigma-III) Keyspace Attack Complexity** (`eqn:e2_attack_complexity`,
`main.tex:959-971`, `1153-1161`): combining the `n + m` split choices, `(n + m)!` qubit
permutations, and `2^(n + m)` Enigma-I sign-flip keys gives `(n + m) * (n + m)! * 2^(n + m)`. -/
theorem card_enigmaII_keyspace (n m : ℕ) :
    Fintype.card (Fin (n + m) × Equiv.Perm (Fin (n + m)) × Finset (Fin (n + m))) =
      (n + m) * (n + m).factorial * 2 ^ (n + m) := by
  simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_finset, mul_assoc]

/-- **Complete-graph preservation under Enigma-II** (`main.tex:981`): connecting `m` decoy qubits
to all primary and decoy qubits turns a complete graph on `n` vertices into a complete graph on
`n + m` vertices, which is `(n + m - 1)`-regular. -/
theorem enigmaII_complete_graph_preserved {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin m) ℝ}
    (hA : matrixSupportGraph A = ⊤)
    (hB : ∀ i j, B i j ≠ 0)
    (hC : ∀ i j, i ≠ j → C i j ≠ 0) :
    matrixSupportGraph (augmentMatrix A B C) = ⊤ ∧
      ∀ [DecidableRel (matrixSupportGraph (augmentMatrix A B C)).Adj],
        (matrixSupportGraph (augmentMatrix A B C)).IsRegularOfDegree (n + m - 1) := by
  have htop : matrixSupportGraph (augmentMatrix A B C) = ⊤ := by
    ext u v
    rw [matrixSupportGraph_adj_iff, SimpleGraph.top_adj]
    constructor
    · exact fun h ↦ h.1
    · intro hne
      refine ⟨hne, ?_⟩
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inl h)
          have hadj : (matrixSupportGraph A).Adj i j := by rw [hA]; exact hij
          exact (matrixSupportGraph_adj_iff A i j).1 hadj |>.2
        | inr j =>
          exact Or.inl (hB i j)
      | inr i =>
        cases v with
        | inl j =>
          exact Or.inr (hB j i)
        | inr j =>
          have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inr h)
          exact Or.inl (hC i j hij)
  refine ⟨htop, ?_⟩
  intro _ v
  have hdeg_eq : (matrixSupportGraph (augmentMatrix A B C)).degree v =
      (⊤ : SimpleGraph (Fin n ⊕ Fin m)).degree v := by
    rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
      SimpleGraph.neighborFinset_eq_filter]
    congr 1
    ext w
    simp [htop]
  rw [hdeg_eq]
  simp [Fintype.card_sum, Fintype.card_fin]

/-- **Vanishing relative decoy overhead of Enigma-II** (`main.tex:992`, `1258`): for any fixed
number of decoy qubits `m`, the ratio `m / n` converges to `0` as `n → ∞`. -/
theorem enigmaII_relative_overhead_tendsto_zero (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (m : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
  exact h

end Papers.arxiv_2311_13546
