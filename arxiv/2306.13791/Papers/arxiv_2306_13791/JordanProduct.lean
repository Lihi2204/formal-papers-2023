/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Wang, "Suzuki Type Estimates for
   Exponentiated Sums and Generalized Lie-Trotter Formulas in Banach Algebras", arXiv:2306.13791
   (v4), https://arxiv.org/abs/2306.13791. Original paper copyright (c) 2023 Zhenhua Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.JordanBanach.LieTrotter
public import Mathlib.Analysis.Normed.Algebra.Exponential

import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Jordan Products, Triple Products, and Suzuki Approximants in Banach Algebras

Defines the Jordan product $A \circ B = (AB + BA)/2$, the Jordan triple product
$\{ABC\} = (A \circ B) \circ C + (C \circ B) \circ A - (A \circ C) \circ B = (ABC + CBA)/2$,
the left-iterated Jordan product approximant $g_n(\{A_j\})$, and the nested Jordan triple
product approximant $h_n(\{A_j\})$ in a unital Banach algebra $\mathcal{A}$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, together with their norm bounds and bridges to
`NormSymAlg 𝕜 𝔸`.

## Main declarations

* `Papers.arxiv_2306_13791.jordanProd`, `Papers.arxiv_2306_13791.jordanTripleProd`
* `Papers.arxiv_2306_13791.leftJordanIter`, `Papers.arxiv_2306_13791.nestedJordanTripleIter`
* `Papers.arxiv_2306_13791.suzukiJordanApprox`, `Papers.arxiv_2306_13791.suzukiTripleApprox`
* `Papers.arxiv_2306_13791.norm_pow_sub_pow_le_of_sub_one_le`
* `Papers.arxiv_2306_13791.ofNormSym_jordanBanach_exp`,
  `Papers.arxiv_2306_13791.suzukiJordanApprox_eq_ofNormSym`,
  `Papers.arxiv_2306_13791.exp_pow_nat_smul`,
  `Papers.arxiv_2306_13791.norm_exp_sub_one_le`

## Source correspondence

* `arXiv:2306.13791v4`, Sections 1–3:
  - Section 1 — `jordanProd`, `jordanProd_comm`, `norm_jordanProd_le`,
    `jordanTripleProd`, `jordanTripleProd_eq_assoc`, `norm_jordanTripleProd_le`
  - Section 2, Theorem 2.1 — `leftJordanIter`, `suzukiJordanApprox`
  - Section 3, Theorem 3.1 — `nestedJordanTripleIter`, `suzukiTripleApprox`
-/

public section

noncomputable section

open PaperLib (NormSymAlg)

namespace Papers.arxiv_2306_13791

section AlgebraicOperations

variable (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [Ring 𝔸] [Module 𝕜 𝔸]

/-- The Jordan product `A ∘ B = (2 : 𝕜)⁻¹ • (A * B + B * A)` in a unital `𝕜`-algebra `𝔸`. -/
def jordanProd (A B : 𝔸) : 𝔸 :=
  (2 : 𝕜)⁻¹ • (A * B + B * A)

/-- Definitional formula for `jordanProd`. -/
theorem jordanProd_def (A B : 𝔸) :
    jordanProd 𝕜 A B = (2 : 𝕜)⁻¹ • (A * B + B * A) := by rfl

/-- Commutativity of the Jordan product `A ∘ B = B ∘ A`. -/
theorem jordanProd_comm (A B : 𝔸) : jordanProd 𝕜 A B = jordanProd 𝕜 B A := by
  simp only [jordanProd_def, add_comm]

/-- Left identity `1 ∘ A = A` for the Jordan product. -/
@[simp]
theorem jordanProd_one_left (A : 𝔸) :
    jordanProd 𝕜 1 A = A := by
  simp only [jordanProd_def, one_mul, mul_one, ← two_smul 𝕜 A, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]

/-- Right identity `A ∘ 1 = A` for the Jordan product. -/
@[simp]
theorem jordanProd_one_right (A : 𝔸) :
    jordanProd 𝕜 A 1 = A := by
  rw [jordanProd_comm, jordanProd_one_left]

/-- Jordan square `A ∘ A = A * A`. -/
@[simp]
theorem jordanProd_self (A : 𝔸) :
    jordanProd 𝕜 A A = A * A := by
  simp only [jordanProd_def, ← two_smul 𝕜 (A * A), smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]

/-- The Jordan triple product `{A B C} = (A ∘ B) ∘ C + (C ∘ B) ∘ A - (A ∘ C) ∘ B`. -/
def jordanTripleProd (A B C : 𝔸) : 𝔸 :=
  jordanProd 𝕜 (jordanProd 𝕜 A B) C + jordanProd 𝕜 (jordanProd 𝕜 C B) A -
    jordanProd 𝕜 (jordanProd 𝕜 A C) B

/-- Definitional formula for `jordanTripleProd`. -/
theorem jordanTripleProd_def (A B C : 𝔸) :
    jordanTripleProd 𝕜 A B C =
      jordanProd 𝕜 (jordanProd 𝕜 A B) C + jordanProd 𝕜 (jordanProd 𝕜 C B) A -
        jordanProd 𝕜 (jordanProd 𝕜 A C) B := by rfl

/-- Associative simplification `{A B C} = (2 : 𝕜)⁻¹ • (A * B * C + C * B * A)` in an associative
`𝕜`-algebra `𝔸`. -/
theorem jordanTripleProd_eq_assoc [IsScalarTower 𝕜 𝔸 𝔸] [SMulCommClass 𝕜 𝔸 𝔸] (A B C : 𝔸) :
    jordanTripleProd 𝕜 A B C = (2 : 𝕜)⁻¹ • (A * B * C + C * B * A) := by
  have h2 : (2 : 𝕜) ≠ 0 := by norm_num
  have h4 : ((2 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹) * (2 : 𝕜) = (2 : 𝕜)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hcancel :
      ((A * B + B * A) * C + C * (A * B + B * A)) +
        ((C * B + B * C) * A + A * (C * B + B * C)) -
        ((A * C + C * A) * B + B * (A * C + C * A)) =
      (2 : 𝕜) • (A * B * C + C * B * A) := by
    rw [two_smul]
    simp only [add_mul, mul_add, mul_assoc]
    abel
  simp only [jordanTripleProd_def, jordanProd_def, smul_mul_assoc, mul_smul_comm, ← smul_add,
    ← smul_sub, smul_smul]
  rw [hcancel, smul_smul, h4]

/-- Outer symmetry `{A B C} = {C B A}` of the Jordan triple product. -/
theorem jordanTripleProd_comm_outer (A B C : 𝔸) :
    jordanTripleProd 𝕜 A B C = jordanTripleProd 𝕜 C B A := by
  simp only [jordanTripleProd_def, jordanProd_comm 𝕜 A C]
  abel

/-- Unit identity `{1 B 1} = B`. -/
theorem jordanTripleProd_one_left_right (B : 𝔸) :
    jordanTripleProd 𝕜 1 B 1 = B := by
  simp [jordanTripleProd_def]

/-- Unit identity `{A 1 1} = A`. -/
theorem jordanTripleProd_one_mid_right (A : 𝔸) :
    jordanTripleProd 𝕜 A 1 1 = A := by
  simp [jordanTripleProd_def]

/-- Unit identity `{1 1 C} = C`. -/
theorem jordanTripleProd_one_left_mid (C : 𝔸) :
    jordanTripleProd 𝕜 1 1 C = C := by
  simp [jordanTripleProd_def]

/-- Unit identity `{A 1 C} = A ∘ C`. -/
@[simp]
theorem jordanTripleProd_one_mid (A C : 𝔸) :
    jordanTripleProd 𝕜 A 1 C = jordanProd 𝕜 A C := by
  simp [jordanTripleProd_def, jordanProd_comm]

/-- Unit identity `{A B 1} = A ∘ B`. -/
@[simp]
theorem jordanTripleProd_one_right (A B : 𝔸) :
    jordanTripleProd 𝕜 A B 1 = jordanProd 𝕜 A B := by
  simp [jordanTripleProd_def, jordanProd_comm]

/-- Unit identity `{1 B C} = B ∘ C`. -/
@[simp]
theorem jordanTripleProd_one_left (B C : 𝔸) :
    jordanTripleProd 𝕜 1 B C = jordanProd 𝕜 B C := by
  simp [jordanTripleProd_def, jordanProd_comm]

/-- Sandwich identity `{A B A} = A * B * A` in an associative `𝕜`-algebra `𝔸`. -/
@[simp]
theorem jordanTripleProd_symm_outer [IsScalarTower 𝕜 𝔸 𝔸] [SMulCommClass 𝕜 𝔸 𝔸] (A B : 𝔸) :
    jordanTripleProd 𝕜 A B A = A * B * A := by
  rw [jordanTripleProd_eq_assoc, ← two_smul 𝕜 (A * B * A), smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]

/-- Left-iterated Jordan product `((1 ∘ X 0) ∘ X 1) ∘ ... ∘ X (m - 1)` of a finite family. -/
def leftJordanIter {m : ℕ} (X : Fin m → 𝔸) : 𝔸 :=
  Fin.foldl m (fun acc j ↦ jordanProd 𝕜 acc (X j)) 1

/-- Definitional formula for `leftJordanIter`. -/
theorem leftJordanIter_def {m : ℕ} (X : Fin m → 𝔸) :
    leftJordanIter 𝕜 X = Fin.foldl m (fun acc j ↦ jordanProd 𝕜 acc (X j)) 1 := by rfl

/-- Empty left-iterated Jordan product equals `1`. -/
@[simp]
theorem leftJordanIter_zero (X : Fin 0 → 𝔸) : leftJordanIter 𝕜 X = 1 := by rfl

/-- Splitting off the last factor of `leftJordanIter`. -/
theorem leftJordanIter_castSucc {m : ℕ} (X : Fin (m + 1) → 𝔸) :
    leftJordanIter 𝕜 X =
      jordanProd 𝕜 (leftJordanIter 𝕜 (fun j : Fin m ↦ X j.castSucc)) (X (Fin.last m)) :=
  Fin.foldl_succ_last (fun acc j ↦ jordanProd 𝕜 acc (X j)) 1

/-- Single-element left-iterated Jordan product equals `X 0`. -/
@[simp]
theorem leftJordanIter_one (X : Fin 1 → 𝔸) :
    leftJordanIter 𝕜 X = X 0 := by
  rw [leftJordanIter_castSucc, leftJordanIter_zero, jordanProd_one_left]
  rfl

/-- Two-element left-iterated Jordan product equals `X 0 ∘ X 1`. -/
@[simp]
theorem leftJordanIter_two (X : Fin 2 → 𝔸) :
    leftJordanIter 𝕜 X = jordanProd 𝕜 (X 0) (X 1) := by
  rw [leftJordanIter_castSucc, leftJordanIter_one]
  rfl

/-- Left-iterated Jordan product of the constant `1` family equals `1`. -/
theorem leftJordanIter_const_one (m : ℕ) :
    leftJordanIter 𝕜 (fun _ : Fin m ↦ (1 : 𝔸)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [leftJordanIter_castSucc, ih, jordanProd_one_left]

/-- Nested Jordan triple product `{X_{2p} ... {X_2 X_1 X_3} ... X_{2p+1}}` of `2 * p + 1`
elements (0-indexed: `H_0 = X 0`, `H_{k+1} = {X (2k+1), H_k, X (2k+2)}`). -/
def nestedJordanTripleIter : {p : ℕ} → (Fin (2 * p + 1) → 𝔸) → 𝔸
  | 0, X => X 0
  | p + 1, X =>
    jordanTripleProd 𝕜
      (X ⟨2 * p + 1, by omega⟩)
      (nestedJordanTripleIter (fun j : Fin (2 * p + 1) ↦ X ⟨j.1, by omega⟩))
      (X ⟨2 * p + 2, by omega⟩)

/-- Base case `p = 0` of `nestedJordanTripleIter`. -/
@[simp]
theorem nestedJordanTripleIter_zero (X : Fin (2 * 0 + 1) → 𝔸) :
    nestedJordanTripleIter 𝕜 X = X 0 := by rfl

/-- Inductive step `p + 1` of `nestedJordanTripleIter`. -/
theorem nestedJordanTripleIter_succ {p : ℕ} (X : Fin (2 * (p + 1) + 1) → 𝔸) :
    nestedJordanTripleIter 𝕜 X =
      jordanTripleProd 𝕜
        (X ⟨2 * p + 1, by omega⟩)
        (nestedJordanTripleIter 𝕜 (fun j : Fin (2 * p + 1) ↦ X ⟨j.1, by omega⟩))
        (X ⟨2 * p + 2, by omega⟩) := by rfl

/-- Three-element case `p = 1` of `nestedJordanTripleIter`. -/
@[simp]
theorem nestedJordanTripleIter_one (X : Fin (2 * 1 + 1) → 𝔸) :
    nestedJordanTripleIter 𝕜 X = jordanTripleProd 𝕜 (X 1) (X 0) (X 2) := by rfl

/-- Nested Jordan triple product of the constant `1` family equals `1`. -/
theorem nestedJordanTripleIter_const_one (p : ℕ) :
    nestedJordanTripleIter 𝕜 (fun _ : Fin (2 * p + 1) ↦ (1 : 𝔸)) = 1 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [nestedJordanTripleIter_succ, ih, jordanTripleProd_one_left_right]

end AlgebraicOperations

section NormBoundsAndApproximants

variable (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedSpace 𝕜 𝔸]

/-- Submultiplicativity `‖A ∘ B‖ ≤ ‖A‖ * ‖B‖` of the Jordan product in a Banach algebra. -/
theorem norm_jordanProd_le (A B : 𝔸) : ‖jordanProd 𝕜 A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [jordanProd_def, norm_smul, norm_inv, RCLike.norm_ofNat]
  have hsum : ‖A * B + B * A‖ ≤ 2 * (‖A‖ * ‖B‖) := by
    calc
      ‖A * B + B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * (‖A‖ * ‖B‖) := by ring
  calc
    (2 : ℝ)⁻¹ * ‖A * B + B * A‖ ≤ (2 : ℝ)⁻¹ * (2 * (‖A‖ * ‖B‖)) := by gcongr
    _ = ‖A‖ * ‖B‖ := by ring

/-- Submultiplicativity `‖{A B C}‖ ≤ ‖A‖ * ‖B‖ * ‖C‖` of the Jordan triple product in an
associative Banach algebra. -/
theorem norm_jordanTripleProd_le [IsScalarTower 𝕜 𝔸 𝔸] [SMulCommClass 𝕜 𝔸 𝔸] (A B C : 𝔸) :
    ‖jordanTripleProd 𝕜 A B C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := by
  rw [jordanTripleProd_eq_assoc, norm_smul, norm_inv, RCLike.norm_ofNat]
  have hsum : ‖A * B * C + C * B * A‖ ≤ 2 * (‖A‖ * ‖B‖ * ‖C‖) := by
    calc
      ‖A * B * C + C * B * A‖
          ≤ ‖A * B * C‖ + ‖C * B * A‖ := norm_add_le _ _
      _ ≤ ‖A * B‖ * ‖C‖ + ‖C * B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (‖A‖ * ‖B‖) * ‖C‖ + (‖C‖ * ‖B‖) * ‖A‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = 2 * (‖A‖ * ‖B‖ * ‖C‖) := by ring
  calc
    (2 : ℝ)⁻¹ * ‖A * B * C + C * B * A‖
        ≤ (2 : ℝ)⁻¹ * (2 * (‖A‖ * ‖B‖ * ‖C‖)) := by gcongr
    _ = ‖A‖ * ‖B‖ * ‖C‖ := by ring

/-- Norm bound `‖leftJordanIter 𝕜 X‖ ≤ ∏ j, ‖X j‖` when `‖(1 : 𝔸)‖ ≤ 1`. -/
theorem norm_leftJordanIter_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {m : ℕ} (X : Fin m → 𝔸) :
    ‖leftJordanIter 𝕜 X‖ ≤ ∏ j, ‖X j‖ := by
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [leftJordanIter_castSucc, Fin.prod_univ_castSucc]
    exact (norm_jordanProd_le 𝕜 _ _).trans
      (mul_le_mul (ih _) le_rfl (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- Norm bound `‖nestedJordanTripleIter 𝕜 X‖ ≤ ∏ j, ‖X j‖` without needing `‖(1 : 𝔸)‖ ≤ 1`. -/
theorem norm_nestedJordanTripleIter_le [IsScalarTower 𝕜 𝔸 𝔸] [SMulCommClass 𝕜 𝔸 𝔸]
    {p : ℕ} (X : Fin (2 * p + 1) → 𝔸) :
    ‖nestedJordanTripleIter 𝕜 X‖ ≤ ∏ j, ‖X j‖ := by
  induction p with
  | zero => simp [nestedJordanTripleIter_zero]
  | succ p ih =>
    rw [nestedJordanTripleIter_succ]
    have hprod : ∏ j : Fin (2 * (p + 1) + 1), ‖X j‖ =
        ‖X ⟨2 * p + 1, by omega⟩‖ *
          (∏ j : Fin (2 * p + 1), ‖X ⟨j.1, by omega⟩‖) *
          ‖X ⟨2 * p + 2, by omega⟩‖ := by
      have hsplit1 : ∏ j : Fin (2 * (p + 1) + 1), ‖X j‖ =
          (∏ j : Fin (2 * p + 2), ‖X j.castSucc‖) * ‖X (Fin.last (2 * p + 2))‖ :=
        Fin.prod_univ_castSucc (fun j : Fin (2 * (p + 1) + 1) ↦ ‖X j‖)
      have hsplit2 : ∏ j : Fin (2 * p + 2), ‖X j.castSucc‖ =
          (∏ j : Fin (2 * p + 1), ‖X j.castSucc.castSucc‖) *
            ‖X (Fin.last (2 * p + 1)).castSucc‖ :=
        Fin.prod_univ_castSucc (fun j : Fin (2 * p + 2) ↦ ‖X j.castSucc‖)
      rw [hsplit1, hsplit2]
      have hlast1 : X (Fin.last (2 * p + 2)) = X ⟨2 * p + 2, by omega⟩ := rfl
      have hlast2 : X (Fin.last (2 * p + 1)).castSucc = X ⟨2 * p + 1, by omega⟩ := rfl
      have hsub : ∏ j : Fin (2 * p + 1), ‖X j.castSucc.castSucc‖ =
          ∏ j : Fin (2 * p + 1), ‖X ⟨j.1, by omega⟩‖ :=
        Finset.prod_congr rfl fun _ _ ↦ rfl
      rw [hlast1, hlast2, hsub]
      ring
    rw [hprod]
    refine (norm_jordanTripleProd_le 𝕜 _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)) (norm_nonneg _)

/-- Suzuki's left-iterated Jordan product approximant
`g_n({A_j}) = ([(\exp(A_1/n) ∘ \exp(A_2/n)) ∘ ...] ∘ \exp(A_m/n))^n`. -/
def suzukiJordanApprox (n : ℕ) {m : ℕ} (A : Fin m → 𝔸) : 𝔸 :=
  (leftJordanIter 𝕜 (fun j ↦ NormedSpace.exp ((n : 𝕜)⁻¹ • A j))) ^ n

/-- Definitional formula for `suzukiJordanApprox`. -/
theorem suzukiJordanApprox_def (n : ℕ) {m : ℕ} (A : Fin m → 𝔸) :
    suzukiJordanApprox 𝕜 n A =
      (leftJordanIter 𝕜 (fun j ↦ NormedSpace.exp ((n : 𝕜)⁻¹ • A j))) ^ n := by rfl

/-- Suzuki's nested Jordan triple product approximant
`h_n({A_j}) = {\exp(A_{2p}/n) ... {\exp(A_2/n) \exp(A_1/n) \exp(A_3/n)} ... \exp(A_{2p+1}/n)}^n`. -/
def suzukiTripleApprox (n : ℕ) {p : ℕ} (A : Fin (2 * p + 1) → 𝔸) : 𝔸 :=
  (nestedJordanTripleIter 𝕜 (fun j ↦ NormedSpace.exp ((n : 𝕜)⁻¹ • A j))) ^ n

/-- Definitional formula for `suzukiTripleApprox`. -/
theorem suzukiTripleApprox_def (n : ℕ) {p : ℕ} (A : Fin (2 * p + 1) → 𝔸) :
    suzukiTripleApprox 𝕜 n A =
      (nestedJordanTripleIter 𝕜 (fun j ↦ NormedSpace.exp ((n : 𝕜)⁻¹ • A j))) ^ n := by rfl

end NormBoundsAndApproximants

section TelescopingBound

private theorem norm_pow_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] (u : 𝔸) (k : ℕ) :
    ‖(1 + u) ^ k - 1‖ ≤ (1 + ‖u‖) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (1 + u) ^ (k + 1) - 1 =
        u + ((1 + u) ^ k - 1) + u * ((1 + u) ^ k - 1) := by
      rw [pow_succ', add_mul, one_mul, mul_sub, mul_one]
      abel
    rw [hstep]
    have h1 : ‖u + ((1 + u) ^ k - 1) + u * ((1 + u) ^ k - 1)‖ ≤
        ‖u‖ + ‖(1 + u) ^ k - 1‖ + ‖u‖ * ‖(1 + u) ^ k - 1‖ := by
      calc
        ‖u + ((1 + u) ^ k - 1) + u * ((1 + u) ^ k - 1)‖
            ≤ ‖u + ((1 + u) ^ k - 1)‖ + ‖u * ((1 + u) ^ k - 1)‖ := norm_add_le _ _
        _ ≤ (‖u‖ + ‖(1 + u) ^ k - 1‖) + ‖u‖ * ‖(1 + u) ^ k - 1‖ :=
          add_le_add (norm_add_le _ _) (norm_mul_le _ _)
    have h2 : ‖u‖ + ‖(1 + u) ^ k - 1‖ + ‖u‖ * ‖(1 + u) ^ k - 1‖ ≤
        ‖u‖ + ((1 + ‖u‖) ^ k - 1) + ‖u‖ * ((1 + ‖u‖) ^ k - 1) := by
      have hu : 0 ≤ ‖u‖ := norm_nonneg u
      nlinarith
    have h3 : ‖u‖ + ((1 + ‖u‖) ^ k - 1) + ‖u‖ * ((1 + ‖u‖) ^ k - 1) =
        (1 + ‖u‖) ^ (k + 1) - 1 := by
      rw [pow_succ']
      ring
    linarith

private theorem pow_sub_pow_eq_sum {𝔸 : Type*} [Ring 𝔸] (C D : 𝔸) {n : ℕ} (hn : 0 < n) :
    C ^ n - D ^ n = ∑ k ∈ Finset.range n, C ^ k * (C - D) * D ^ (n - 1 - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ k ∈ Finset.range (m + 1), C ^ k * (C - D) * D ^ (m + 1 + 1 - 1 - k) =
          (∑ k ∈ Finset.range (m + 1), C ^ k * (C - D) * D ^ (m + 1 - 1 - k)) * D := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : m + 1 + 1 - 1 - k = (m + 1 - 1 - k) + 1 := by omega
      rw [hexp, pow_succ, ← mul_assoc]
    rw [hsplit, ← ih]
    have hlast : m + 1 + 1 - 1 - (m + 1) = 0 := by omega
    rw [hlast, pow_zero, mul_one, sub_mul, mul_sub, ← pow_succ C, ← pow_succ D]
    abel

/-- Unit-norm-free telescoping power difference bound: if `‖C - 1‖ ≤ r` and `‖D - 1‖ ≤ r`
with `0 ≤ r` in any normed ring `𝔸` (without requiring `‖(1 : 𝔸)‖ ≤ 1`), then
`‖C ^ n - D ^ n‖ ≤ (n : ℝ) * ‖C - D‖ * (1 + r) ^ (n - 1)` for all `0 < n`. -/
theorem norm_pow_sub_pow_le_of_sub_one_le {𝔸 : Type*} [NormedRing 𝔸]
    {C D : 𝔸} {r : ℝ} (hr : 0 ≤ r) (hC : ‖C - 1‖ ≤ r) (hD : ‖D - 1‖ ≤ r)
    {n : ℕ} (hn : 0 < n) :
    ‖C ^ n - D ^ n‖ ≤ (n : ℝ) * ‖C - D‖ * (1 + r) ^ (n - 1) := by
  rw [pow_sub_pow_eq_sum C D hn]
  calc
    ‖∑ k ∈ Finset.range n, C ^ k * (C - D) * D ^ (n - 1 - k)‖
        ≤ ∑ k ∈ Finset.range n, ‖C ^ k * (C - D) * D ^ (n - 1 - k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, ‖C - D‖ * (1 + r) ^ (n - 1) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      set x : 𝔸 := C ^ k - 1
      set y : 𝔸 := D ^ (n - 1 - k) - 1
      have hCk : C ^ k = 1 + x := (add_sub_cancel 1 (C ^ k)).symm
      have hDk : D ^ (n - 1 - k) = 1 + y := (add_sub_cancel 1 (D ^ (n - 1 - k))).symm
      have hdecomp : C ^ k * (C - D) * D ^ (n - 1 - k) =
          (C - D) + x * (C - D) + (C - D) * y + x * (C - D) * y := by
        rw [hCk, hDk]
        simp only [add_mul, mul_add, one_mul, mul_one]
        abel
      have hx : ‖x‖ ≤ (1 + r) ^ k - 1 := by
        have hCeq : C = 1 + (C - 1) := (add_sub_cancel 1 C).symm
        calc
          ‖x‖ = ‖(1 + (C - 1)) ^ k - 1‖ := by rw [← hCeq]
          _ ≤ (1 + ‖C - 1‖) ^ k - 1 := norm_pow_sub_one_le (C - 1) k
          _ ≤ (1 + r) ^ k - 1 := by gcongr
      have hy : ‖y‖ ≤ (1 + r) ^ (n - 1 - k) - 1 := by
        have hDeq : D = 1 + (D - 1) := (add_sub_cancel 1 D).symm
        calc
          ‖y‖ = ‖(1 + (D - 1)) ^ (n - 1 - k) - 1‖ := by rw [← hDeq]
          _ ≤ (1 + ‖D - 1‖) ^ (n - 1 - k) - 1 := norm_pow_sub_one_le (D - 1) (n - 1 - k)
          _ ≤ (1 + r) ^ (n - 1 - k) - 1 := by gcongr
      have h1 : ‖(C - D) + x * (C - D) + (C - D) * y + x * (C - D) * y‖ ≤
          ‖C - D‖ + ‖x‖ * ‖C - D‖ + ‖C - D‖ * ‖y‖ + ‖x‖ * ‖C - D‖ * ‖y‖ := by
        calc
          ‖(C - D) + x * (C - D) + (C - D) * y + x * (C - D) * y‖
              ≤ ‖(C - D) + x * (C - D) + (C - D) * y‖ + ‖x * (C - D) * y‖ := norm_add_le _ _
          _ ≤ (‖(C - D) + x * (C - D)‖ + ‖(C - D) * y‖) + ‖x * (C - D)‖ * ‖y‖ :=
            add_le_add (norm_add_le _ _) (norm_mul_le _ _)
          _ ≤ (‖C - D‖ + ‖x * (C - D)‖ + ‖C - D‖ * ‖y‖) + (‖x‖ * ‖C - D‖) * ‖y‖ :=
            add_le_add
              (add_le_add (norm_add_le _ _) (norm_mul_le _ _))
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ ‖C - D‖ + ‖x‖ * ‖C - D‖ + ‖C - D‖ * ‖y‖ + ‖x‖ * ‖C - D‖ * ‖y‖ := by
            have := norm_mul_le x (C - D)
            linarith
      have hfac : ‖C - D‖ + ‖x‖ * ‖C - D‖ + ‖C - D‖ * ‖y‖ + ‖x‖ * ‖C - D‖ * ‖y‖ =
          ‖C - D‖ * (1 + ‖x‖) * (1 + ‖y‖) := by ring
      have hpow : (1 + r) ^ k * (1 + r) ^ (n - 1 - k) = (1 + r) ^ (n - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hdecomp]
      calc
        ‖(C - D) + x * (C - D) + (C - D) * y + x * (C - D) * y‖
            ≤ ‖C - D‖ * (1 + ‖x‖) * (1 + ‖y‖) := hfac ▸ h1
        _ ≤ ‖C - D‖ * (1 + r) ^ k * (1 + r) ^ (n - 1 - k) := by
          have hx' : 1 + ‖x‖ ≤ (1 + r) ^ k := by linarith
          have hy' : 1 + ‖y‖ ≤ (1 + r) ^ (n - 1 - k) := by linarith
          have hr1 : 0 ≤ 1 + r := by linarith
          have h1x : 0 ≤ 1 + ‖x‖ := by positivity
          have h1y : 0 ≤ 1 + ‖y‖ := by positivity
          have hpk : 0 ≤ (1 + r) ^ k := pow_nonneg hr1 k
          gcongr
        _ = ‖C - D‖ * ((1 + r) ^ k * (1 + r) ^ (n - 1 - k)) := by ring
        _ = ‖C - D‖ * (1 + r) ^ (n - 1) := by rw [hpow]
    _ = (n : ℝ) * ‖C - D‖ * (1 + r) ^ (n - 1) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end TelescopingBound

section NormSymAlgBridge

variable (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedSpace 𝕜 𝔸]

/-- Multiplication in `NormSymAlg 𝕜 𝔸` unwraps to `jordanProd 𝕜` in `𝔸`. -/
theorem ofNormSym_mul_eq_jordanProd (x y : NormSymAlg 𝕜 𝔸) :
    NormSymAlg.ofNormSym (x * y) =
      jordanProd 𝕜 (NormSymAlg.ofNormSym x) (NormSymAlg.ofNormSym y) := by
  rw [NormSymAlg.ofNormSym_mul, invOf_eq_inv, jordanProd_def]

/-- `leftJordanIter 𝕜 X` agrees with `NormSymAlg.ofNormSym` applied to
`JordanBanach.leftJordanProd` in `NormSymAlg 𝕜 𝔸`. -/
theorem leftJordanIter_eq_ofNormSym {m : ℕ} (X : Fin m → 𝔸) :
    leftJordanIter 𝕜 X =
      NormSymAlg.ofNormSym
        (JordanBanach.leftJordanProd (fun j ↦ NormSymAlg.toNormSym 𝕜 (X j))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [leftJordanIter_castSucc, JordanBanach.leftJordanProd_castSucc,
      ofNormSym_mul_eq_jordanProd, NormSymAlg.ofNormSym_toNormSym, ih]

end NormSymAlgBridge

section ExponentialBridge

variable (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- Unital Jordan powers of `NormSymAlg.toNormSym 𝕜 A` unwrap to associative powers `A ^ k`. -/
theorem ofNormSym_unitalMulPow_toNormSym (A : 𝔸) (k : ℕ) :
    NormSymAlg.ofNormSym (unitalMulPow (NormSymAlg.toNormSym 𝕜 A) k) = A ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [unitalMulPow_succ]
    induction k with
    | zero => simp [rightMulPow_zero]
    | succ k ih =>
      rw [rightMulPow_succ, ofNormSym_mul_eq_jordanProd, ih, NormSymAlg.ofNormSym_toNormSym,
        jordanProd_def, ← pow_succ, ← pow_succ', ← two_smul 𝕜 (A ^ (k + 2)), smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]

/-- Unital Jordan powers in `NormSymAlg 𝕜 𝔸` unwrap to associative powers in `𝔸`. -/
theorem ofNormSym_unitalMulPow (x : NormSymAlg 𝕜 𝔸) (n : ℕ) :
    NormSymAlg.ofNormSym (unitalMulPow x n) = (NormSymAlg.ofNormSym x) ^ n := by
  have hx : NormSymAlg.toNormSym 𝕜 (NormSymAlg.ofNormSym x) = x :=
    NormSymAlg.toNormSym_ofNormSym x
  conv_lhs => rw [← hx]
  exact ofNormSym_unitalMulPow_toNormSym 𝕜 (NormSymAlg.ofNormSym x) n

variable [CompleteSpace 𝔸]

/-- The Jordan exponential in `NormSymAlg 𝕜 𝔸` unwraps to `NormedSpace.exp` in `𝔸`. -/
theorem ofNormSym_jordanBanach_exp (A : 𝔸) :
    NormSymAlg.ofNormSym (JordanBanach.exp 𝕜 (NormSymAlg.toNormSym 𝕜 A)) = NormedSpace.exp A := by
  have hiso : Isometry (NormSymAlg.ofNormSym : NormSymAlg 𝕜 𝔸 → 𝔸) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  have hcont : Continuous (NormSymAlg.ofNormSym : NormSymAlg 𝕜 𝔸 → 𝔸) := hiso.continuous
  let toAddHom : NormSymAlg 𝕜 𝔸 →+ 𝔸 :=
    { toFun := NormSymAlg.ofNormSym
      map_zero' := NormSymAlg.ofNormSym_zero
      map_add' := NormSymAlg.ofNormSym_add }
  have hsum : HasSum
      (fun k ↦ NormSymAlg.ofNormSym (JordanBanach.expTerm 𝕜 (NormSymAlg.toNormSym 𝕜 A) k))
      (NormSymAlg.ofNormSym (JordanBanach.exp 𝕜 (NormSymAlg.toNormSym 𝕜 A))) :=
    (JordanBanach.hasSum_exp 𝕜 (NormSymAlg.toNormSym 𝕜 A)).map toAddHom hcont
  have hterm :
      (fun k ↦ NormSymAlg.ofNormSym (JordanBanach.expTerm 𝕜 (NormSymAlg.toNormSym 𝕜 A) k)) =
      (fun k ↦ (Nat.factorial k : 𝕜)⁻¹ • A ^ k) := by
    ext k
    rw [JordanBanach.expTerm_def, NormSymAlg.ofNormSym_smul, ofNormSym_unitalMulPow_toNormSym]
  rw [hterm] at hsum
  exact hsum.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) A)

/-- `suzukiJordanApprox 𝕜 n A` unwraps from the Jordan-Banach power in `NormSymAlg 𝕜 𝔸`. -/
theorem suzukiJordanApprox_eq_ofNormSym (n : ℕ) {m : ℕ} (A : Fin m → 𝔸) :
    suzukiJordanApprox 𝕜 n A =
      NormSymAlg.ofNormSym
        (unitalMulPow
          (JordanBanach.leftJordanProd
            (fun j ↦ JordanBanach.exp 𝕜 ((n : 𝕜)⁻¹ • NormSymAlg.toNormSym 𝕜 (A j)))) n) := by
  rw [suzukiJordanApprox_def, leftJordanIter_eq_ofNormSym, ofNormSym_unitalMulPow]
  refine congrArg
    (fun f : Fin m → NormSymAlg 𝕜 𝔸 ↦
      (NormSymAlg.ofNormSym (JordanBanach.leftJordanProd f)) ^ n)
    (funext fun j ↦ ?_)
  apply NormSymAlg.ofNormSym.injective
  rw [NormSymAlg.ofNormSym_toNormSym, ← NormSymAlg.toNormSym_smul]
  exact (ofNormSym_jordanBanach_exp 𝕜 ((n : 𝕜)⁻¹ • A j)).symm

/-- Natural-number power identity `(exp Y) ^ n = exp ((n : 𝕜) • Y)` in a unital Banach
algebra over `𝕜`, without requiring `‖(1 : 𝔸)‖ ≤ 1`. -/
theorem exp_pow_nat_smul (Y : 𝔸) (n : ℕ) :
    (NormedSpace.exp Y) ^ n = NormedSpace.exp ((n : 𝕜) • Y) := by
  rw [← ofNormSym_jordanBanach_exp 𝕜 Y, ← ofNormSym_unitalMulPow,
    JordanBanach.unitalMulPow_exp, ← NormSymAlg.toNormSym_smul, ofNormSym_jordanBanach_exp]

end ExponentialBridge

/-- Unit-norm-free exponential deviation bound `‖exp Y - 1‖ ≤ Real.exp ‖Y‖ - 1` in a unital
Banach algebra over `𝕜`. -/
theorem norm_exp_sub_one_le (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸] (Y : 𝔸) :
    ‖NormedSpace.exp Y - 1‖ ≤ Real.exp ‖Y‖ - 1 := by
  rw [← ofNormSym_jordanBanach_exp 𝕜 Y, ← NormSymAlg.ofNormSym_one (R := 𝕜),
    ← NormSymAlg.ofNormSym_sub, NormSymAlg.norm_ofNormSym]
  simpa only [NormSymAlg.norm_toNormSym] using
    JordanBanach.norm_exp_sub_one_le (𝕜 := 𝕜) (NormSymAlg.toNormSym 𝕜 Y)

end Papers.arxiv_2306_13791
end
