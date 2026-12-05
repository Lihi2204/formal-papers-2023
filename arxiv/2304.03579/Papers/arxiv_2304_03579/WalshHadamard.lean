module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Kazemian, Markus Helfert, "A
   lightweight Encryption Method For Privacy-Preserving in Process Mining", arXiv:2304.03579,
   https://arxiv.org/abs/2304.03579, DOI:
   https://doi.org/10.1109/DASC/PiCom/CBDCom/Cy59711.2023.10361442. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Walsh-Hadamard Matrices and Structural Properties

This module formalizes Definition 2 (Equations (7)–(8), `main.tex:152-170`) and
the Walsh-Hadamard structural vulnerability claims of Section 5.3.2 (`main.tex:401-403`) of
Kazemian and Helfert (`arXiv:2304.03579`), reusing Mathlib's `Matrix.IsHadamard` and Kronecker
product `Matrix.kronecker`.

## Main definitions

* `Papers.arxiv_2304_03579.whBase`: the base `2 × 2` Walsh-Hadamard matrix `[[1, 1], [1, -1]]`.
* `Papers.arxiv_2304_03579.walshHadamardMatrix`: the order-`2 ^ l` Walsh-Hadamard matrix
  `H̄_{2^l}` defined recursively by Kronecker products `H̄_{2^(l+1)} = H̄_{2^l} ⊗ H̄_2`.
* `Papers.arxiv_2304_03579.walshHadamardCore`: the `(2 ^ l - 1) × (2 ^ l - 1)` core obtained by
  deleting row `0` and column `0` (`main.tex:402`).

## Main results

* `Papers.arxiv_2304_03579.walshHadamardMatrix_block_eq`: agreement between the Kronecker
  definition `H̄_{2^l} ⊗ H̄_2` and the block recursion
  `[[H̄_{2^l}, H̄_{2^l}], [H̄_{2^l}, -H̄_{2^l}]]`.
* `Papers.arxiv_2304_03579.walshHadamardMatrix_isHadamard`: `walshHadamardMatrix l` satisfies
  Mathlib's `Matrix.IsHadamard`.
* `Papers.arxiv_2304_03579.walshHadamardMatrix_entry_ne_zero`: every entry is `±1` and hence
  nonzero (`main.tex:170`).
* `Papers.arxiv_2304_03579.walshHadamardMatrix_top_row` and
  `Papers.arxiv_2304_03579.walshHadamardMatrix_left_col`: row `0` and column `0` consist solely
  of `+1` (`main.tex:402`).
* `Papers.arxiv_2304_03579.walshHadamardCore_two_cyclic_shift`: positive proof that the core of
  `H̄_4` has the cyclic-shift row property.
* `Papers.arxiv_2304_03579.walshHadamardCore_not_cyclic_shift_of_three_le`: disproof showing
  that for every `l ≥ 3` (`N ≥ 8`), core row `1` is not a cyclic shift of core row `0`.
-/

public section

namespace Papers.arxiv_2304_03579

open Matrix
open scoped Kronecker

/-- Local binary-digit equivalence `Fin (2 ^ l) × Fin 2 ≃ Fin (2 ^ (l + 1))`. -/
private def whProdEquiv (l : ℕ) : Fin (2 ^ l) × Fin 2 ≃ Fin (2 ^ (l + 1)) where
  toFun p := ⟨2 * p.1.val + p.2.val, by rw [pow_succ]; omega⟩
  invFun j := (⟨j.val / 2, by rw [pow_succ] at j; omega⟩, ⟨j.val % 2, Nat.mod_lt _ two_pos⟩)
  left_inv p := by
    rcases p with ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
    ext <;> dsimp <;> omega
  right_inv j := by
    ext
    dsimp
    omega

/-- The base `2 × 2` Walsh-Hadamard matrix `H̄_2 = [[1, 1], [1, -1]]` (`main.tex:162-167`). -/
def whBase : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 1 then -1 else 1

/-- The base matrix `whBase` is symmetric. -/
theorem whBase_transpose : whBaseᵀ = whBase := by
  ext i j
  simp [whBase, and_comm]

/-- The base matrix `whBase` is a Mathlib `Matrix.IsHadamard` matrix. -/
theorem whBase_isHadamard : whBase.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    fin_cases i <;> fin_cases j <;> simp [whBase]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [whBase]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [whBase]

/-- **Walsh-Hadamard matrix** `H̄_{2^l}` of order `2 ^ l` (Definition 2,
`main.tex:152-168`), defined recursively by `H̄_1 = [1]` and
`H̄_{2^(l+1)} = H̄_{2^l} ⊗ H̄_2`. -/
def walshHadamardMatrix : (l : ℕ) → Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | l + 1 =>
    Matrix.reindex (whProdEquiv l) (whProdEquiv l) (walshHadamardMatrix l ⊗ₖ whBase)

/-- Entrywise Kronecker recurrence for `walshHadamardMatrix (l + 1)`. -/
theorem walshHadamardMatrix_succ_apply (l : ℕ) (i j : Fin (2 ^ (l + 1))) :
    walshHadamardMatrix (l + 1) i j =
      walshHadamardMatrix l ⟨i.val / 2, by rw [pow_succ] at i; omega⟩
        ⟨j.val / 2, by rw [pow_succ] at j; omega⟩ *
      (if i.val % 2 = 1 ∧ j.val % 2 = 1 then -1 else 1) := by
  simp [walshHadamardMatrix, whProdEquiv, whBase]

/-- `walshHadamardMatrix 1` equals `whBase = [[1, 1], [1, -1]]`. -/
theorem walshHadamardMatrix_one_eq_whBase :
    walshHadamardMatrix 1 = whBase.submatrix (Fin.cast rfl) (Fin.cast rfl) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [walshHadamardMatrix, whProdEquiv, whBase]

/-- **Block-matrix form (Equation, `main.tex:155-158`)**:
`H̄_{2^(l+1)} = [[H̄_{2^l}, H̄_{2^l}], [H̄_{2^l}, -H̄_{2^l}]]`. -/
theorem walshHadamardMatrix_block_eq (l : ℕ) (i j : Fin (2 ^ (l + 1))) :
    walshHadamardMatrix (l + 1) i j =
      (if 2 ^ l ≤ i.val ∧ 2 ^ l ≤ j.val then (-1 : ℝ) else 1) *
        walshHadamardMatrix l ⟨i.val % 2 ^ l, Nat.mod_lt _ (Nat.two_pow_pos l)⟩
          ⟨j.val % 2 ^ l, Nat.mod_lt _ (Nat.two_pow_pos l)⟩ := by
  induction l with
  | zero =>
    rw [walshHadamardMatrix_succ_apply]
    have hi : i.val < 2 := i.isLt
    have hj : j.val < 2 := j.isLt
    have h1 : (2 ^ 0 ≤ i.val ∧ 2 ^ 0 ≤ j.val) ↔ (i.val % 2 = 1 ∧ j.val % 2 = 1) := by omega
    simp only [walshHadamardMatrix, Matrix.of_apply, one_mul, mul_one, h1]
  | succ l ih =>
    rw [walshHadamardMatrix_succ_apply]
    have hih := ih ⟨i.val / 2, by rw [pow_succ] at i; omega⟩
      ⟨j.val / 2, by rw [pow_succ] at j; omega⟩
    rw [hih, walshHadamardMatrix_succ_apply]
    have hpow2 : 2 ^ (l + 1) = 2 ^ l * 2 := pow_succ 2 l
    have hge_i : 2 ^ l ≤ i.val / 2 ↔ 2 ^ (l + 1) ≤ i.val := by omega
    have hge_j : 2 ^ l ≤ j.val / 2 ↔ 2 ^ (l + 1) ≤ j.val := by omega
    have hmod_div_i : (i.val / 2) % 2 ^ l = (i.val % 2 ^ (l + 1)) / 2 := by
      rw [hpow2, Nat.mod_mul_left_div_self]
    have hmod_div_j : (j.val / 2) % 2 ^ l = (j.val % 2 ^ (l + 1)) / 2 := by
      rw [hpow2, Nat.mod_mul_left_div_self]
    have hmod2_i : (i.val % 2 ^ (l + 1)) % 2 = i.val % 2 := by
      have hdvd : 2 ∣ 2 ^ (l + 1) := dvd_pow_self 2 (Nat.succ_ne_zero l)
      exact Nat.mod_mod_of_dvd i.val hdvd
    have hmod2_j : (j.val % 2 ^ (l + 1)) % 2 = j.val % 2 := by
      have hdvd : 2 ∣ 2 ^ (l + 1) := dvd_pow_self 2 (Nat.succ_ne_zero l)
      exact Nat.mod_mod_of_dvd j.val hdvd
    have hfin_i : (⟨(i.val / 2) % 2 ^ l, Nat.mod_lt _ (Nat.two_pow_pos l)⟩ : Fin (2 ^ l)) =
        ⟨(i.val % 2 ^ (l + 1)) / 2, by
          have := Nat.mod_lt i.val (Nat.two_pow_pos (l + 1))
          omega⟩ := by
      ext; exact hmod_div_i
    have hfin_j : (⟨(j.val / 2) % 2 ^ l, Nat.mod_lt _ (Nat.two_pow_pos l)⟩ : Fin (2 ^ l)) =
        ⟨(j.val % 2 ^ (l + 1)) / 2, by
          have := Nat.mod_lt j.val (Nat.two_pow_pos (l + 1))
          omega⟩ := by
      ext; exact hmod_div_j
    simp only [hge_i, hge_j, hfin_i, hfin_j, hmod2_i, hmod2_j]
    ring

/-- **Hadamard property**: `walshHadamardMatrix l` is a Hadamard matrix (`Matrix.IsHadamard`). -/
theorem walshHadamardMatrix_isHadamard (l : ℕ) : (walshHadamardMatrix l).IsHadamard := by
  induction l with
  | zero =>
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · rw [Unitary.mem_iff]; simp [walshHadamardMatrix]
    · ext i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi; subst hj
      simp [walshHadamardMatrix, Matrix.mul_apply]
    · ext i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi; subst hj
      simp [walshHadamardMatrix, Matrix.mul_apply]
  | succ l ih =>
    exact (ih.kronecker whBase_isHadamard).reindex (whProdEquiv l) (whProdEquiv l)

/-- **Symmetry**: `walshHadamardMatrix l` is symmetric (`H̄ᵀ = H̄`). -/
theorem walshHadamardMatrix_transpose (l : ℕ) :
    (walshHadamardMatrix l)ᵀ = walshHadamardMatrix l := by
  induction l with
  | zero =>
    ext _ _
    simp [walshHadamardMatrix]
  | succ l ih =>
    ext i j
    rw [Matrix.transpose_apply, walshHadamardMatrix_succ_apply, walshHadamardMatrix_succ_apply]
    have hsym := congrFun (congrFun ih ⟨j.val / 2, by rw [pow_succ] at j; omega⟩)
      ⟨i.val / 2, by rw [pow_succ] at i; omega⟩
    rw [Matrix.transpose_apply] at hsym
    simp only [hsym, and_comm]

/-- **Orthogonality**: `H̄_{2^l} * H̄_{2^l}ᵀ = 2 ^ l • 1`. -/
theorem walshHadamardMatrix_mul_transpose (l : ℕ) :
    walshHadamardMatrix l * (walshHadamardMatrix l)ᵀ =
      (2 ^ l : ℝ) • (1 : Matrix (Fin (2 ^ l)) _ ℝ) := by
  have h := (walshHadamardMatrix_isHadamard l).mul_conjTranspose
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- **Self-product**: `H̄_{2^l} * H̄_{2^l} = 2 ^ l • 1`. -/
theorem walshHadamardMatrix_mul_self (l : ℕ) :
    walshHadamardMatrix l * walshHadamardMatrix l =
      (2 ^ l : ℝ) • (1 : Matrix (Fin (2 ^ l)) _ ℝ) := by
  simpa [walshHadamardMatrix_transpose] using walshHadamardMatrix_mul_transpose l

/-- **All entries are `±1`**: every entry of `walshHadamardMatrix l` is `1` or `-1`. -/
theorem walshHadamardMatrix_entry_eq_one_or_neg_one (l : ℕ) (i j : Fin (2 ^ l)) :
    walshHadamardMatrix l i j = 1 ∨ walshHadamardMatrix l i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp ((walshHadamardMatrix_isHadamard l).apply_mem i j)

/-- **Absence of zero entries (Definition 2, `main.tex:170`)**: no entry of
`walshHadamardMatrix l` is zero. -/
theorem walshHadamardMatrix_entry_ne_zero (l : ℕ) (i j : Fin (2 ^ l)) :
    walshHadamardMatrix l i j ≠ 0 := by
  rcases walshHadamardMatrix_entry_eq_one_or_neg_one l i j with h | h <;> rw [h] <;> norm_num

/-- **Top-row `+1` property (Section 5.3.2, `main.tex:402`)**: the top row of
`walshHadamardMatrix l` consists solely of `+1`. -/
theorem walshHadamardMatrix_top_row (l : ℕ) (j : Fin (2 ^ l)) :
    walshHadamardMatrix l ⟨0, Nat.two_pow_pos l⟩ j = 1 := by
  induction l with
  | zero => simp [walshHadamardMatrix]
  | succ l ih =>
    rw [walshHadamardMatrix_succ_apply]
    simp only [Nat.zero_div, ih ⟨j.val / 2, by rw [pow_succ] at j; omega⟩, Nat.zero_mod,
      zero_ne_one, false_and, ↓reduceIte, mul_one]

/-- **Left-most column `+1` property (Section 5.3.2, `main.tex:402`)**: the left-most column of
`walshHadamardMatrix l` consists solely of `+1`. -/
theorem walshHadamardMatrix_left_col (l : ℕ) (i : Fin (2 ^ l)) :
    walshHadamardMatrix l i ⟨0, Nat.two_pow_pos l⟩ = 1 := by
  rw [← walshHadamardMatrix_transpose, Matrix.transpose_apply]
  exact walshHadamardMatrix_top_row l i

/-! ### Cyclic-shift core analysis (Section 5.3.2, `main.tex:402`) -/

/-- The `(2 ^ l - 1) × (2 ^ l - 1)` Walsh-Hadamard core obtained by deleting row `0` and column `0`
(Section 5.3.2, `main.tex:402`). -/
def walshHadamardCore (l : ℕ) : Matrix (Fin (2 ^ l - 1)) (Fin (2 ^ l - 1)) ℝ :=
  Matrix.of fun i j ↦
    walshHadamardMatrix l ⟨i.val + 1, by have := Nat.two_pow_pos l; omega⟩
      ⟨j.val + 1, by have := Nat.two_pow_pos l; omega⟩

/-- Row `1` of `walshHadamardMatrix l` (`l ≥ 1`) alternates `1, -1, 1, -1, …`. -/
theorem walshHadamardMatrix_row_one {l : ℕ} (hl : 1 ≤ l) (j : Fin (2 ^ l)) :
    walshHadamardMatrix l ⟨1, by have := Nat.pow_le_pow_right two_pos hl; omega⟩ j =
      if j.val % 2 = 1 then -1 else 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [walshHadamardMatrix_succ_apply]
  have h0 : (⟨1 / 2, by have := Nat.two_pow_pos k; omega⟩ : Fin (2 ^ k)) =
      ⟨0, Nat.two_pow_pos k⟩ := by ext; rfl
  rw [h0, walshHadamardMatrix_top_row]
  simp

/-- Row `2` of `walshHadamardMatrix l` (`l ≥ 2`) has entry `-1` iff `(j / 2) % 2 = 1`. -/
theorem walshHadamardMatrix_row_two {l : ℕ} (hl : 2 ≤ l) (j : Fin (2 ^ l)) :
    walshHadamardMatrix l ⟨2, by have := Nat.pow_le_pow_right two_pos hl; omega⟩ j =
      if (j.val / 2) % 2 = 1 then -1 else 1 := by
  cases l with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    rw [walshHadamardMatrix_succ_apply]
    have h1 : (⟨2 / 2, by have := Nat.pow_le_pow_right two_pos hm; omega⟩ : Fin (2 ^ m)) =
        ⟨1, by have := Nat.pow_le_pow_right two_pos hm; omega⟩ := by ext; rfl
    rw [h1, walshHadamardMatrix_row_one hm]
    simp

/-- **Positive cyclic-shift theorem for `l = 2` (`N = 4`)**: every row of `walshHadamardCore 2`
is a cyclic shift of row `0` (`[-1, 1, -1]`). -/
theorem walshHadamardCore_two_cyclic_shift :
    ∀ i : Fin (2 ^ 2 - 1), ∃ s : ℕ, ∀ j : Fin (2 ^ 2 - 1),
      walshHadamardCore 2 i j =
        walshHadamardCore 2 ⟨0, by decide⟩
          ⟨(j.val + s) % (2 ^ 2 - 1), Nat.mod_lt _ (by decide)⟩ := by
  intro i
  fin_cases i
  · refine ⟨0, fun j ↦ ?_⟩
    fin_cases j <;> simp [walshHadamardCore]
  · refine ⟨1, fun j ↦ ?_⟩
    fin_cases j <;> simp [walshHadamardCore, walshHadamardMatrix, whProdEquiv, whBase]
  · refine ⟨2, fun j ↦ ?_⟩
    fin_cases j <;> simp [walshHadamardCore, walshHadamardMatrix, whProdEquiv, whBase]

/-- **Disproof of the general cyclic-shift property for `l ≥ 3` (`N ≥ 8`, `main.tex:402`)**:
for every `l ≥ 3`, core row `1` (original row `2`) is not a cyclic shift of core row `0`
(original row `1`), because core row `1` contains two cyclically adjacent `+1` entries while
core row `0` has none. -/
theorem walshHadamardCore_not_cyclic_shift_of_three_le {l : ℕ} (hl : 3 ≤ l) :
    ¬∃ s : ℕ, ∀ j : Fin (2 ^ l - 1),
      walshHadamardCore l ⟨1, by have := Nat.pow_le_pow_right two_pos hl; omega⟩ j =
        walshHadamardCore l ⟨0, by have := Nat.pow_le_pow_right two_pos hl; omega⟩
          ⟨(j.val + s) % (2 ^ l - 1),
            Nat.mod_lt _ (by have := Nat.pow_le_pow_right two_pos hl; omega)⟩ := by
  have h8 : 8 ≤ 2 ^ l := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ l := Nat.pow_le_pow_right two_pos hl
  rintro ⟨s, hs⟩
  let j₃ : Fin (2 ^ l - 1) := ⟨3, by omega⟩
  let j₄ : Fin (2 ^ l - 1) := ⟨4, by omega⟩
  have h3 : walshHadamardCore l ⟨1, by omega⟩ j₃ = 1 := by
    simp only [walshHadamardCore, Matrix.of_apply, j₃]
    rw [walshHadamardMatrix_row_two (by omega)]
    norm_num
  have h4 : walshHadamardCore l ⟨1, by omega⟩ j₄ = 1 := by
    simp only [walshHadamardCore, Matrix.of_apply, j₄]
    rw [walshHadamardMatrix_row_two (by omega)]
    norm_num
  have hs3 := hs j₃
  have hs4 := hs j₄
  rw [h3] at hs3
  rw [h4] at hs4
  simp only [walshHadamardCore, Matrix.of_apply] at hs3 hs4
  rw [walshHadamardMatrix_row_one (by omega)] at hs3 hs4
  dsimp only [j₃, j₄] at hs3 hs4
  set a := (3 + s) % (2 ^ l - 1) with ha_def
  set b := (4 + s) % (2 ^ l - 1) with hb_def
  have ha_even : (a + 1) % 2 ≠ 1 := by
    intro hodd
    simp only [← ha_def, hodd, ↓reduceIte] at hs3
    norm_num at hs3
  have hb_even : (b + 1) % 2 ≠ 1 := by
    intro hodd
    simp only [← hb_def, hodd, ↓reduceIte] at hs4
    norm_num at hs4
  have ha_odd : a % 2 = 1 := by omega
  have hb_odd : b % 2 = 1 := by omega
  have ha_lt : a < 2 ^ l - 1 := Nat.mod_lt _ (by omega)
  have hstep : b = (a + 1) % (2 ^ l - 1) := by
    dsimp [a, b]
    rw [Nat.mod_add_mod]
    congr 1
    omega
  by_cases hwrap : a + 1 < 2 ^ l - 1
  · rw [Nat.mod_eq_of_lt hwrap] at hstep
    omega
  · have ha_top : a + 1 = 2 ^ l - 1 := by omega
    rw [ha_top, Nat.mod_self] at hstep
    omega

end Papers.arxiv_2304_03579
