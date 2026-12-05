module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Yuri Nikolayevsky, Joseph A.
   Wolf, Shaoxiang Zhang, "Pseudo-Riemannian geodesic orbit nilmanifolds of signature
   $\boldsymbol{(n-2,2)}$", arXiv:2307.07937, https://arxiv.org/abs/2307.07937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Skew-Symmetric Matrices, 4D Hodge Star, and $\mathfrak{so}(4)$ Normalizers

This module proves the low-dimensional orthogonal Lie algebra and matrix lemmas used in the
classification of geodesic orbit nilmanifolds of signature $(n - 2, 2)$:

* Skew-symmetric matrices `IsSkewMatrix`, the $4$-dimensional Hodge star `hodgeStar4`, and its
  self-dual/anti-self-dual decomposition.
* The $4$-dimensional Hodge wedge identity (`hodgeStar4_wedge_eq_zero`).
* Normalizer rigidity for $\mathfrak{so}(2)$ (`skewMatrix_two_comm`), $\mathfrak{so}(3)$
  (`normalizer_two_dim_so3_comm`), and $\mathfrak{so}(4)$ (`normalizer_two_dim_so4_nonabelian`).
* The PSD-times-skew vanishing lemma (`psd_mul_skew_eq_zero_of_isSymm` and
  `transpose_mul_self_mul_skew_eq_zero_of_isSymm`).

All results are proved under standard Lean axioms.

## Source correspondence

In `main.tex` (`arXiv:2307.07937`):
* Section 4 ($\mathfrak{so}(d)$ normalizers, $4$-dimensional Hodge star, and PSD-skew equation):
  `hodgeStar4`, `hodgeStar4_wedge_eq_zero`, `skewMatrix_two_comm`, `normalizer_two_dim_so3_comm`,
  `normalizer_two_dim_so4_nonabelian`, `psd_mul_skew_eq_zero_of_isSymm`.
-/

public section

namespace Papers.arxiv_2307_07937

open scoped Matrix

/-! ### Skew-symmetric matrices, 4D Hodge star, $\mathfrak{so}(d)$ normalizers,
  and PSD-skew lemma -/

section SkewAndSO4

/-- A real square matrix is skew-symmetric ($K \in \mathfrak{so}(d)$) if $K^T = -K$. -/
def IsSkewMatrix {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Kᵀ = -K

theorem isSkewMatrix_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    IsSkewMatrix K = (Kᵀ = -K) := by rfl

@[simp]
theorem isSkewMatrix_iff {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} :
    IsSkewMatrix K ↔ Kᵀ = -K := Iff.rfl

theorem IsSkewMatrix.apply_swap {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : IsSkewMatrix K)
    (i j : Fin d) : K j i = -K i j := by
  have := congrFun (congrFun (isSkewMatrix_iff.mp hK) i) j
  simpa [Matrix.transpose_apply] using this

theorem IsSkewMatrix.diag_zero {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : IsSkewMatrix K)
    (i : Fin d) : K i i = 0 := by
  have := hK.apply_swap i i
  linarith

theorem IsSkewMatrix.commutator {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsSkewMatrix A) (hB : IsSkewMatrix B) : IsSkewMatrix (A * B - B * A) := by
  rw [isSkewMatrix_iff, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    isSkewMatrix_iff.mp hA, isSkewMatrix_iff.mp hB]
  simp only [neg_mul, mul_neg, neg_neg, neg_sub]

/-- The $4$-dimensional Hodge star operator $\star : \mathfrak{so}(4) \to \mathfrak{so}(4)$. -/
def hodgeStar4 (K : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, K 2 3, -K 1 3, K 1 2],
    ![-K 2 3, 0, K 0 3, -K 0 2],
    ![K 1 3, -K 0 3, 0, K 0 1],
    ![-K 1 2, K 0 2, -K 0 1, 0]]

theorem hodgeStar4_def (K : Matrix (Fin 4) (Fin 4) ℝ) :
    hodgeStar4 K =
      ![![0, K 2 3, -K 1 3, K 1 2],
        ![-K 2 3, 0, K 0 3, -K 0 2],
        ![K 1 3, -K 0 3, 0, K 0 1],
        ![-K 1 2, K 0 2, -K 0 1, 0]] := by rfl

private theorem mat4_eq_iff {A B : Matrix (Fin 4) (Fin 4) ℝ} :
    A = B ↔
      (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 0 3 = B 0 3) ∧
      (A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧ A 1 3 = B 1 3) ∧
      (A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 ∧ A 2 3 = B 2 3) ∧
      (A 3 0 = B 3 0 ∧ A 3 1 = B 3 1 ∧ A 3 2 = B 3 2 ∧ A 3 3 = B 3 3) := by
  constructor
  · intro h; subst h; exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  · rintro ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩, ⟨h20, h21, h22, h23⟩,
      ⟨h30, h31, h32, h33⟩⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first
      | exact h00 | exact h01 | exact h02 | exact h03
      | exact h10 | exact h11 | exact h12 | exact h13
      | exact h20 | exact h21 | exact h22 | exact h23
      | exact h30 | exact h31 | exact h32 | exact h33

private theorem mat4_ext {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) (h23 : A 2 3 = B 2 3)
    (h30 : A 3 0 = B 3 0) (h31 : A 3 1 = B 3 1) (h32 : A 3 2 = B 3 2) (h33 : A 3 3 = B 3 3) :
    A = B :=
  mat4_eq_iff.mpr ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩,
    ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩

private theorem vec3_ext {u v : Fin 3 → ℝ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

private theorem vec4_ext {u v : Fin 4 → ℝ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

private theorem mat3_ext {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) :
    A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | exact h00 | exact h01 | exact h02
    | exact h10 | exact h11 | exact h12
    | exact h20 | exact h21 | exact h22

private theorem mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11

private theorem hodgeStar4_00 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 0 0 = 0 := rfl
private theorem hodgeStar4_01 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 0 1 = K 2 3 := rfl
private theorem hodgeStar4_02 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 0 2 = -K 1 3 := rfl
private theorem hodgeStar4_03 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 0 3 = K 1 2 := rfl
private theorem hodgeStar4_10 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 1 0 = -K 2 3 := rfl
private theorem hodgeStar4_11 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 1 1 = 0 := rfl
private theorem hodgeStar4_12 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 1 2 = K 0 3 := rfl
private theorem hodgeStar4_13 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 1 3 = -K 0 2 := rfl
private theorem hodgeStar4_20 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 2 0 = K 1 3 := rfl
private theorem hodgeStar4_21 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 2 1 = -K 0 3 := rfl
private theorem hodgeStar4_22 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 2 2 = 0 := rfl
private theorem hodgeStar4_23 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 2 3 = K 0 1 := rfl
private theorem hodgeStar4_30 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 3 0 = -K 1 2 := rfl
private theorem hodgeStar4_31 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 3 1 = K 0 2 := rfl
private theorem hodgeStar4_32 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 3 2 = -K 0 1 := rfl
private theorem hodgeStar4_33 (K : Matrix (Fin 4) (Fin 4) ℝ) : hodgeStar4 K 3 3 = 0 := rfl

private theorem mat4_mul_entry (A B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

theorem isSkewMatrix_hodgeStar4 (K : Matrix (Fin 4) (Fin 4) ℝ) :
    IsSkewMatrix (hodgeStar4 K) := by
  rw [isSkewMatrix_iff]
  apply mat4_ext <;>
    simp only [Matrix.transpose_apply, Matrix.neg_apply,
      hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03,
      hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13,
      hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23,
      hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33,
      neg_zero, neg_neg]

theorem hodgeStar4_hodgeStar4 {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkewMatrix K) :
    hodgeStar4 (hodgeStar4 K) = K := by
  have sw := hK.apply_swap
  have dg := hK.diag_zero
  apply mat4_ext <;> simp only [
    hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03,
    hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13,
    hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23,
    hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33] <;>
    linarith [dg 0, dg 1, dg 2, dg 3, sw 0 1, sw 0 2, sw 0 3, sw 1 2, sw 1 3, sw 2 3]

theorem hodgeStar4_add (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    hodgeStar4 (A + B) = hodgeStar4 A + hodgeStar4 B := by
  apply mat4_ext <;> simp only [Matrix.add_apply,
    hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03,
    hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13,
    hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23,
    hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33] <;> ring

theorem hodgeStar4_smul (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    hodgeStar4 (c • A) = c • hodgeStar4 A := by
  apply mat4_ext <;> simp only [Matrix.smul_apply, smul_eq_mul,
    hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03,
    hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13,
    hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23,
    hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33] <;> ring

theorem hodgeStar4_neg (A : Matrix (Fin 4) (Fin 4) ℝ) :
    hodgeStar4 (-A) = -hodgeStar4 A := by
  apply mat4_ext <;> simp only [Matrix.neg_apply,
    hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03,
    hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13,
    hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23,
    hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33] <;> ring

theorem hodgeStar4_sub (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    hodgeStar4 (A - B) = hodgeStar4 A - hodgeStar4 B := by
  rw [sub_eq_add_neg, hodgeStar4_add, hodgeStar4_neg, ← sub_eq_add_neg]

theorem hodgeStar4_decomp (K : Matrix (Fin 4) (Fin 4) ℝ) :
    K = (1 / 2 : ℝ) • (K + hodgeStar4 K) + (1 / 2 : ℝ) • (K - hodgeStar4 K) := by
  ext i j; simp; ring

theorem hodgeStar4_selfDual_add {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkewMatrix K) :
    hodgeStar4 ((1 / 2 : ℝ) • (K + hodgeStar4 K)) = (1 / 2 : ℝ) • (K + hodgeStar4 K) := by
  rw [hodgeStar4_smul, hodgeStar4_add, hodgeStar4_hodgeStar4 hK, add_comm]

theorem hodgeStar4_antiSelfDual_sub {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkewMatrix K) :
    hodgeStar4 ((1 / 2 : ℝ) • (K - hodgeStar4 K)) = -((1 / 2 : ℝ) • (K - hodgeStar4 K)) := by
  rw [hodgeStar4_smul, hodgeStar4_sub, hodgeStar4_hodgeStar4 hK, ← smul_neg, neg_sub]

private theorem skew4_sd_entries {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkewMatrix K)
    (hsd : hodgeStar4 K = K) :
    K 0 0 = 0 ∧ K 1 0 = -K 0 1 ∧ K 1 1 = 0 ∧ K 1 2 = K 0 3 ∧ K 1 3 = -K 0 2 ∧
    K 2 0 = -K 0 2 ∧ K 2 1 = -K 0 3 ∧ K 2 2 = 0 ∧ K 2 3 = K 0 1 ∧
    K 3 0 = -K 0 3 ∧ K 3 1 = K 0 2 ∧ K 3 2 = -K 0 1 ∧ K 3 3 = 0 := by
  have h12 : K 1 2 = K 0 3 := (congrFun (congrFun hsd 1) 2).symm
  have h13 : K 1 3 = -K 0 2 := (congrFun (congrFun hsd 1) 3).symm
  have h23 : K 2 3 = K 0 1 := (congrFun (congrFun hsd 2) 3).symm
  have sw := hK.apply_swap
  have dg := hK.diag_zero
  refine ⟨dg 0, sw 0 1, dg 1, h12, h13, sw 0 2, ?_, dg 2, h23, sw 0 3, ?_, ?_, dg 3⟩
  · linarith [sw 1 2, h12]
  · linarith [sw 1 3, h13]
  · linarith [sw 2 3, h23]

private theorem skew4_asd_entries {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkewMatrix K)
    (hasd : hodgeStar4 K = -K) :
    K 0 0 = 0 ∧ K 1 0 = -K 0 1 ∧ K 1 1 = 0 ∧ K 1 2 = -K 0 3 ∧ K 1 3 = K 0 2 ∧
    K 2 0 = -K 0 2 ∧ K 2 1 = K 0 3 ∧ K 2 2 = 0 ∧ K 2 3 = -K 0 1 ∧
    K 3 0 = -K 0 3 ∧ K 3 1 = -K 0 2 ∧ K 3 2 = K 0 1 ∧ K 3 3 = 0 := by
  have h12 : K 1 2 = -K 0 3 := by
    have := congrFun (congrFun hasd 1) 2
    change K 0 3 = -K 1 2 at this; linarith
  have h13 : K 1 3 = K 0 2 := by
    have := congrFun (congrFun hasd 1) 3
    change -K 0 2 = -K 1 3 at this; linarith
  have h23 : K 2 3 = -K 0 1 := by
    have := congrFun (congrFun hasd 2) 3
    change K 0 1 = -K 2 3 at this; linarith
  have sw := hK.apply_swap
  have dg := hK.diag_zero
  refine ⟨dg 0, sw 0 1, dg 1, h12, h13, sw 0 2, ?_, dg 2, h23, sw 0 3, ?_, ?_, dg 3⟩
  · linarith [sw 1 2, h12]
  · linarith [sw 1 3, h13]
  · linarith [sw 2 3, h23]

/-- Self-dual and anti-self-dual matrices in $\mathfrak{so}(4)$ commute. -/
theorem hodgeStar4_comm_of_selfDual_antiSelfDual {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsSkewMatrix A) (hB : IsSkewMatrix B)
    (hAsd : hodgeStar4 A = A) (hBasd : hodgeStar4 B = -B) :
    A * B = B * A := by
  rcases skew4_sd_entries hA hAsd with
    ⟨a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩
  rcases skew4_asd_entries hB hBasd with
    ⟨b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33⟩
  apply mat4_ext <;>
    (simp only [mat4_mul_entry, a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33,
      b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33]; ring)

/-- The commutator of two self-dual matrices in $\mathfrak{so}(4)$ is self-dual. -/
theorem hodgeStar4_commutator_selfDual {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsSkewMatrix A) (hB : IsSkewMatrix B)
    (hAsd : hodgeStar4 A = A) (hBsd : hodgeStar4 B = B) :
    hodgeStar4 (A * B - B * A) = A * B - B * A := by
  rcases skew4_sd_entries hA hAsd with
    ⟨a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩
  rcases skew4_sd_entries hB hBsd with
    ⟨b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33⟩
  apply mat4_ext <;>
    (simp only [hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03,
      hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13,
      hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23,
      hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33,
      Matrix.sub_apply, mat4_mul_entry,
      a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33,
      b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33]; ring)

/-- The commutator of two anti-self-dual matrices in $\mathfrak{so}(4)$ is anti-self-dual. -/
theorem hodgeStar4_commutator_antiSelfDual {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsSkewMatrix A) (hB : IsSkewMatrix B)
    (hAasd : hodgeStar4 A = -A) (hBasd : hodgeStar4 B = -B) :
    hodgeStar4 (A * B - B * A) = -(A * B - B * A) := by
  rcases skew4_asd_entries hA hAasd with
    ⟨a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩
  rcases skew4_asd_entries hB hBasd with
    ⟨b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33⟩
  apply mat4_ext <;>
    (simp only [hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03,
      hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13,
      hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23,
      hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33,
      Matrix.neg_apply, Matrix.sub_apply, mat4_mul_entry,
      a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33,
      b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33]; ring)

/-- A self-dual matrix in $\mathfrak{so}(4)$ satisfies
$K^2 = -(K_{01}^2 + K_{02}^2 + K_{03}^2) I$. -/
theorem selfDual_sq {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkewMatrix K)
    (hsd : hodgeStar4 K = K) :
    K * K = -(K 0 1 ^ 2 + K 0 2 ^ 2 + K 0 3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rcases skew4_sd_entries hK hsd with
    ⟨k00, k10, k11, k12, k13, k20, k21, k22, k23, k30, k31, k32, k33⟩
  apply mat4_ext <;>
    (simp only [mat4_mul_entry, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      k00, k10, k11, k12, k13, k20, k21, k22, k23, k30, k31, k32, k33]; norm_num; ring)

/-- An anti-self-dual matrix in $\mathfrak{so}(4)$ satisfies
$K^2 = -(K_{01}^2 + K_{02}^2 + K_{03}^2) I$. -/
theorem antiSelfDual_sq {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkewMatrix K)
    (hasd : hodgeStar4 K = -K) :
    K * K = -(K 0 1 ^ 2 + K 0 2 ^ 2 + K 0 3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rcases skew4_asd_entries hK hasd with
    ⟨k00, k10, k11, k12, k13, k20, k21, k22, k23, k30, k31, k32, k33⟩
  apply mat4_ext <;>
    (simp only [mat4_mul_entry, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      k00, k10, k11, k12, k13, k20, k21, k22, k23, k30, k31, k32, k33]; norm_num; ring)

/-- Product identity for two self-dual matrices in $\mathfrak{so}(4)$:
$K_1 K_2 = \nu I + \frac{1}{2}[K_1, K_2]$. -/
theorem selfDual_mul_eq {K₁ K₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hK₁ : IsSkewMatrix K₁) (hK₂ : IsSkewMatrix K₂)
    (h1 : hodgeStar4 K₁ = K₁) (h2 : hodgeStar4 K₂ = K₂) :
    K₁ * K₂ = -(K₁ 0 1 * K₂ 0 1 + K₁ 0 2 * K₂ 0 2 + K₁ 0 3 * K₂ 0 3) •
        (1 : Matrix (Fin 4) (Fin 4) ℝ) + (1 / 2 : ℝ) • (K₁ * K₂ - K₂ * K₁) := by
  rcases skew4_sd_entries hK₁ h1 with
    ⟨a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩
  rcases skew4_sd_entries hK₂ h2 with
    ⟨b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33⟩
  apply mat4_ext <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, mat4_mul_entry,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33,
      b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33]; norm_num; ring)

/-- Product identity for two anti-self-dual matrices in $\mathfrak{so}(4)$:
$K_1 K_2 = \nu I + \frac{1}{2}[K_1, K_2]$. -/
theorem antiSelfDual_mul_eq {K₁ K₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hK₁ : IsSkewMatrix K₁) (hK₂ : IsSkewMatrix K₂)
    (h1 : hodgeStar4 K₁ = -K₁) (h2 : hodgeStar4 K₂ = -K₂) :
    K₁ * K₂ = -(K₁ 0 1 * K₂ 0 1 + K₁ 0 2 * K₂ 0 2 + K₁ 0 3 * K₂ 0 3) •
        (1 : Matrix (Fin 4) (Fin 4) ℝ) + (1 / 2 : ℝ) • (K₁ * K₂ - K₂ * K₁) := by
  rcases skew4_asd_entries hK₁ h1 with
    ⟨a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩
  rcases skew4_asd_entries hK₂ h2 with
    ⟨b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33⟩
  apply mat4_ext <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, mat4_mul_entry,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33,
      b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33]; norm_num; ring)

/-- Every nonzero self-dual matrix in $\mathfrak{so}(4)$ is invertible. -/
theorem isUnit_of_selfDual_ne_zero {K : Matrix (Fin 4) (Fin 4) ℝ}
    (hK : IsSkewMatrix K) (hsd : hodgeStar4 K = K) (hK0 : K ≠ 0) : IsUnit K := by
  let c := K 0 1 ^ 2 + K 0 2 ^ 2 + K 0 3 ^ 2
  have hc : c ≠ 0 := by
    intro h0
    have h1 : K 0 1 = 0 := by nlinarith [sq_nonneg (K 0 2), sq_nonneg (K 0 3)]
    have h2 : K 0 2 = 0 := by nlinarith [sq_nonneg (K 0 1), sq_nonneg (K 0 3)]
    have h3 : K 0 3 = 0 := by nlinarith [sq_nonneg (K 0 1), sq_nonneg (K 0 2)]
    rcases skew4_sd_entries hK hsd with
      ⟨k00, k10, k11, k12, k13, k20, k21, k22, k23, k30, k31, k32, k33⟩
    apply hK0
    apply mat4_ext <;>
      simp only [Matrix.zero_apply, k00, k10, k11, k12, k13, k20, k21, k22, k23,
        k30, k31, k32, k33, h1, h2, h3, neg_zero]
  have hsq : K * K = (-c) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    simpa [c] using selfDual_sq hK hsd
  refine ⟨⟨K, (-c⁻¹) • K, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, hsq, smul_smul]; simp [hc]
  · rw [Matrix.smul_mul, hsq, smul_smul]; simp [hc]

/-- Every nonzero anti-self-dual matrix in $\mathfrak{so}(4)$ is invertible. -/
theorem isUnit_of_antiSelfDual_ne_zero {K : Matrix (Fin 4) (Fin 4) ℝ}
    (hK : IsSkewMatrix K) (hasd : hodgeStar4 K = -K) (hK0 : K ≠ 0) : IsUnit K := by
  let c := K 0 1 ^ 2 + K 0 2 ^ 2 + K 0 3 ^ 2
  have hc : c ≠ 0 := by
    intro h0
    have h1 : K 0 1 = 0 := by nlinarith [sq_nonneg (K 0 2), sq_nonneg (K 0 3)]
    have h2 : K 0 2 = 0 := by nlinarith [sq_nonneg (K 0 1), sq_nonneg (K 0 3)]
    have h3 : K 0 3 = 0 := by nlinarith [sq_nonneg (K 0 1), sq_nonneg (K 0 2)]
    rcases skew4_asd_entries hK hasd with
      ⟨k00, k10, k11, k12, k13, k20, k21, k22, k23, k30, k31, k32, k33⟩
    apply hK0
    apply mat4_ext <;>
      simp only [Matrix.zero_apply, k00, k10, k11, k12, k13, k20, k21, k22, k23,
        k30, k31, k32, k33, h1, h2, h3, neg_zero]
  have hsq : K * K = (-c) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    simpa [c] using antiSelfDual_sq hK hasd
  refine ⟨⟨K, (-c⁻¹) • K, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, hsq, smul_smul]; simp [hc]
  · rw [Matrix.smul_mul, hsq, smul_smul]; simp [hc]

/-- **4D Hodge star wedge identity**: if $K_1, K_2 \in \mathfrak{so}(4)$ and $u, v \in \mathbb{R}^4$
satisfy the cyclic $3$-form identity $\omega_{K_1} \wedge u + \omega_{K_2} \wedge v = 0$, then
$(\star K_1) u + (\star K_2) v = 0$. -/
theorem hodgeStar4_wedge_eq_zero {K₁ K₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hK₁ : IsSkewMatrix K₁) (hK₂ : IsSkewMatrix K₂) (u v : Fin 4 → ℝ)
    (h : ∀ x y z : Fin 4 → ℝ,
      (dotProduct x (K₁ *ᵥ y) * dotProduct u z + dotProduct y (K₁ *ᵥ z) * dotProduct u x +
          dotProduct z (K₁ *ᵥ x) * dotProduct u y) +
        (dotProduct x (K₂ *ᵥ y) * dotProduct v z + dotProduct y (K₂ *ᵥ z) * dotProduct v x +
          dotProduct z (K₂ *ᵥ x) * dotProduct v y) = 0) :
    hodgeStar4 K₁ *ᵥ u + hodgeStar4 K₂ *ᵥ v = 0 := by
  have he : ∀ i j k : Fin 4,
      (K₁ i j * u k + K₁ j k * u i + K₁ k i * u j) +
        (K₂ i j * v k + K₂ j k * v i + K₂ k i * v j) = 0 := by
    intro i j k
    simpa [Matrix.mulVec_single, dotProduct_single, single_dotProduct] using
      h (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
  have hmv : ∀ (K : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ) (i : Fin 4),
      (hodgeStar4 K *ᵥ w) i =
        hodgeStar4 K i 0 * w 0 + hodgeStar4 K i 1 * w 1 +
          hodgeStar4 K i 2 * w 2 + hodgeStar4 K i 3 * w 3 := by
    intro K w i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have c0 : (hodgeStar4 K₁ *ᵥ u + hodgeStar4 K₂ *ᵥ v) 0 = 0 := by
    have h0 := he 1 2 3
    rw [hK₁.apply_swap 1 3, hK₂.apply_swap 1 3] at h0
    rw [Pi.add_apply, hmv, hmv, hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03,
      hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03]
    linarith
  have c1 : (hodgeStar4 K₁ *ᵥ u + hodgeStar4 K₂ *ᵥ v) 1 = 0 := by
    have h1 := he 2 3 0
    rw [hK₁.apply_swap 0 3, hK₂.apply_swap 0 3] at h1
    rw [Pi.add_apply, hmv, hmv, hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13,
      hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13]
    linarith
  have c2 : (hodgeStar4 K₁ *ᵥ u + hodgeStar4 K₂ *ᵥ v) 2 = 0 := by
    have h2 := he 0 1 3
    rw [hK₁.apply_swap 0 3, hK₂.apply_swap 0 3] at h2
    rw [Pi.add_apply, hmv, hmv, hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23,
      hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23]
    linarith
  have c3 : (hodgeStar4 K₁ *ᵥ u + hodgeStar4 K₂ *ᵥ v) 3 = 0 := by
    have h3 := he 0 1 2
    rw [hK₁.apply_swap 0 2, hK₂.apply_swap 0 2] at h3
    rw [Pi.add_apply, hmv, hmv, hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33,
      hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33]
    linarith
  exact vec4_ext c0 c1 c2 c3

private def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private theorem cross3_0 (u v : Fin 3 → ℝ) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
private theorem cross3_1 (u v : Fin 3 → ℝ) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
private theorem cross3_2 (u v : Fin 3 → ℝ) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private theorem cross3_smul_of_eq_zero {u v : Fin 3 → ℝ} (hv : v ≠ 0) (h : cross3 u v = 0) :
    ∃ t : ℝ, u = t • v := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun h 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun h 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun h 2
  by_cases hv0 : v 0 ≠ 0
  · refine ⟨u 0 / v 0, ?_⟩
    apply vec3_ext
    · simp [div_mul_cancel₀ _ hv0]
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hv0]; linarith
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hv0]; linarith
  · push Not at hv0
    by_cases hv1 : v 1 ≠ 0
    · refine ⟨u 1 / v 1, ?_⟩
      apply vec3_ext
      · simp only [Pi.smul_apply, smul_eq_mul, hv0, mul_zero]
        rw [hv0, mul_zero, sub_zero] at h2
        exact (mul_eq_zero.mp h2).resolve_right hv1
      · simp [div_mul_cancel₀ _ hv1]
      · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hv1]; linarith
    · push Not at hv1
      have hv2 : v 2 ≠ 0 := by
        intro hv2; apply hv; exact vec3_ext hv0 hv1 hv2
      refine ⟨u 2 / v 2, ?_⟩
      apply vec3_ext
      · simp only [Pi.smul_apply, smul_eq_mul, hv0, mul_zero]
        rw [hv0, mul_zero, zero_sub, neg_eq_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hv2
      · simp only [Pi.smul_apply, smul_eq_mul, hv1, mul_zero]
        rw [hv1, mul_zero, sub_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right hv2
      · simp [div_mul_cancel₀ _ hv2]

private theorem cross3_comm_of_cross3_eq_zero {w₁ w₂ v : Fin 3 → ℝ} (hv : v ≠ 0)
    (h1 : cross3 w₁ v = 0) (h2 : cross3 w₂ v = 0) : cross3 w₁ w₂ = 0 := by
  obtain ⟨t₁, rfl⟩ := cross3_smul_of_eq_zero hv h1
  obtain ⟨t₂, rfl⟩ := cross3_smul_of_eq_zero hv h2
  apply vec3_ext <;>
    (simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; ring)

private theorem cross3_eq_zero_of_cross3_eq_smul {w v : Fin 3 → ℝ} {c : ℝ}
    (h : cross3 w v = c • v) : cross3 w v = 0 := by
  have hd : dotProduct (cross3 w v) v = 0 := by
    simp [cross3, dotProduct, Fin.sum_univ_three]; ring
  rw [h, smul_dotProduct, smul_eq_mul] at hd
  rcases mul_eq_zero.mp hd with rfl | hv0
  · rw [h, zero_smul]
  · have hv : v = 0 := by
      simp only [dotProduct, Fin.sum_univ_three] at hv0
      have c0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have c1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have c2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact vec3_ext c0 c1 c2
    rw [h, hv, smul_zero]

private theorem cross3_comm_of_preserve_span {v₁ v₂ w₁ w₂ : Fin 3 → ℝ}
    (hne : v₁ ≠ 0 ∨ v₂ ≠ 0)
    (h1 : cross3 w₁ v₁ ∈ Submodule.span ℝ ({v₁, v₂} : Set (Fin 3 → ℝ)) ∧
      cross3 w₁ v₂ ∈ Submodule.span ℝ ({v₁, v₂} : Set (Fin 3 → ℝ)))
    (h2 : cross3 w₂ v₁ ∈ Submodule.span ℝ ({v₁, v₂} : Set (Fin 3 → ℝ)) ∧
      cross3 w₂ v₂ ∈ Submodule.span ℝ ({v₁, v₂} : Set (Fin 3 → ℝ))) :
    cross3 w₁ w₂ = 0 := by
  by_cases hn : cross3 v₁ v₂ = 0
  · rcases hne with hv1 | hv2
    · have hswap0 : cross3 v₂ v₁ = 0 := by
        have k0 : cross3 v₁ v₂ 0 = 0 := congrFun hn 0
        have k1 : cross3 v₁ v₂ 1 = 0 := congrFun hn 1
        have k2 : cross3 v₁ v₂ 2 = 0 := congrFun hn 2
        rw [cross3_0] at k0; rw [cross3_1] at k1; rw [cross3_2] at k2
        apply vec3_ext <;> (simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply]; linarith)
      obtain ⟨t, rfl⟩ := cross3_smul_of_eq_zero hv1 hswap0
      have hsub : ∀ {u}, u ∈ Submodule.span ℝ ({v₁, t • v₁} : Set (Fin 3 → ℝ)) →
          ∃ c : ℝ, u = c • v₁ := by
        intro u hu
        rcases Submodule.mem_span_pair.mp hu with ⟨a, b, rfl⟩
        exact ⟨a + b * t, by rw [smul_smul, ← add_smul]⟩
      obtain ⟨c₁, hc₁⟩ := hsub h1.1
      obtain ⟨c₂, hc₂⟩ := hsub h2.1
      exact cross3_comm_of_cross3_eq_zero hv1
        (cross3_eq_zero_of_cross3_eq_smul hc₁) (cross3_eq_zero_of_cross3_eq_smul hc₂)
    · obtain ⟨t, rfl⟩ := cross3_smul_of_eq_zero hv2 hn
      have hsub : ∀ {u}, u ∈ Submodule.span ℝ ({t • v₂, v₂} : Set (Fin 3 → ℝ)) →
          ∃ c : ℝ, u = c • v₂ := by
        intro u hu
        rcases Submodule.mem_span_pair.mp hu with ⟨a, b, rfl⟩
        exact ⟨a * t + b, by rw [smul_smul, ← add_smul]⟩
      obtain ⟨c₁, hc₁⟩ := hsub h1.2
      obtain ⟨c₂, hc₂⟩ := hsub h2.2
      exact cross3_comm_of_cross3_eq_zero hv2
        (cross3_eq_zero_of_cross3_eq_smul hc₁) (cross3_eq_zero_of_cross3_eq_smul hc₂)
  · have hperp : ∀ w : Fin 3 → ℝ,
        cross3 w v₁ ∈ Submodule.span ℝ ({v₁, v₂} : Set (Fin 3 → ℝ)) →
        cross3 w v₂ ∈ Submodule.span ℝ ({v₁, v₂} : Set (Fin 3 → ℝ)) →
        cross3 w (cross3 v₁ v₂) = 0 := by
      intro w hw1 hw2
      let n := cross3 v₁ v₂
      let u := cross3 w n
      rcases Submodule.mem_span_pair.mp hw1 with ⟨a₁, b₁, hab1⟩
      rcases Submodule.mem_span_pair.mp hw2 with ⟨a₂, b₂, hab2⟩
      have hd1 : dotProduct (cross3 w v₁) n = 0 := by
        rw [← hab1]; simp [n, cross3, dotProduct, Fin.sum_univ_three]; ring
      have hd2 : dotProduct (cross3 w v₂) n = 0 := by
        rw [← hab2]; simp [n, cross3, dotProduct, Fin.sum_univ_three]; ring
      have hu1 : dotProduct u v₁ = 0 := by
        have : dotProduct u v₁ = -dotProduct (cross3 w v₁) n := by
          simp [u, n, cross3, dotProduct, Fin.sum_univ_three]; ring
        linarith
      have hu2 : dotProduct u v₂ = 0 := by
        have : dotProduct u v₂ = -dotProduct (cross3 w v₂) n := by
          simp [u, n, cross3, dotProduct, Fin.sum_univ_three]; ring
        linarith
      have hbac : u = (dotProduct w v₂) • v₁ - (dotProduct w v₁) • v₂ := by
        apply vec3_ext <;>
          (simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three];
            dsimp [u, n, cross3]; ring)
      have huu : dotProduct u u = 0 := by
        conv_lhs => arg 2; rw [hbac]
        rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hu1, hu2, mul_zero, mul_zero, sub_self]
      simp only [dotProduct, Fin.sum_univ_three] at huu
      have c0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have c1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have c2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      exact vec3_ext c0 c1 c2
    exact cross3_comm_of_cross3_eq_zero hn (hperp w₁ h1.1 h1.2) (hperp w₂ h2.1 h2.2)

/-- Linearly independent self-dual matrices in $\mathfrak{so}(4)$ have nonzero commutator. -/
theorem commutator_ne_zero_of_linearIndependent_selfDual {K₁ K₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hK₁ : IsSkewMatrix K₁) (hK₂ : IsSkewMatrix K₂)
    (h1 : hodgeStar4 K₁ = K₁) (h2 : hodgeStar4 K₂ = K₂)
    (hli : LinearIndependent ℝ ![K₁, K₂]) : K₁ * K₂ - K₂ * K₁ ≠ 0 := by
  intro h0
  let v₁ : Fin 3 → ℝ := ![K₁ 0 1, K₁ 0 2, K₁ 0 3]
  let v₂ : Fin 3 → ℝ := ![K₂ 0 1, K₂ 0 2, K₂ 0 3]
  rcases skew4_sd_entries hK₁ h1 with
    ⟨a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩
  rcases skew4_sd_entries hK₂ h2 with
    ⟨b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33⟩
  have hcr : cross3 v₁ v₂ = 0 := by
    have h01 : (K₁ * K₂ - K₂ * K₁) 0 1 = 0 := by rw [h0]; rfl
    have h02 : (K₁ * K₂ - K₂ * K₁) 0 2 = 0 := by rw [h0]; rfl
    have h03 : (K₁ * K₂ - K₂ * K₁) 0 3 = 0 := by rw [h0]; rfl
    simp only [Matrix.sub_apply, mat4_mul_entry,
      a00, a11, a12, a13, a21, a22, a23, a31, a32, a33,
      b00, b11, b12, b13, b21, b22, b23, b31, b32, b33] at h01 h02 h03
    apply vec3_ext <;>
      (simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply]; dsimp [v₁, v₂]; linarith)
  have hv₂ : v₂ ≠ 0 := by
    intro hv0
    apply hli.ne_zero 1
    change K₂ = 0
    have c0 : K₂ 0 1 = 0 := congrFun hv0 0
    have c1 : K₂ 0 2 = 0 := congrFun hv0 1
    have c2 : K₂ 0 3 = 0 := congrFun hv0 2
    apply mat4_ext <;>
      simp only [Matrix.zero_apply, b00, b10, b11, b12, b13, b20, b21, b22, b23,
        b30, b31, b32, b33, c0, c1, c2, neg_zero]
  obtain ⟨t, ht⟩ := cross3_smul_of_eq_zero hv₂ hcr
  have hKeq : K₁ = t • K₂ := by
    have c0 : K₁ 0 1 = t * K₂ 0 1 := congrFun ht 0
    have c1 : K₁ 0 2 = t * K₂ 0 2 := congrFun ht 1
    have c2 : K₁ 0 3 = t * K₂ 0 3 := congrFun ht 2
    apply mat4_ext <;>
      simp only [Matrix.smul_apply, smul_eq_mul,
        a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33,
        b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33,
        c0, c1, c2, mul_zero, mul_neg]
  have hdep := Fintype.linearIndependent_iff.mp hli ![1, -t] (by
    simp [Fin.sum_univ_two, hKeq]) 0
  norm_num at hdep

/-- Linearly independent anti-self-dual matrices in $\mathfrak{so}(4)$ have nonzero commutator. -/
theorem commutator_ne_zero_of_linearIndependent_antiSelfDual {K₁ K₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hK₁ : IsSkewMatrix K₁) (hK₂ : IsSkewMatrix K₂)
    (h1 : hodgeStar4 K₁ = -K₁) (h2 : hodgeStar4 K₂ = -K₂)
    (hli : LinearIndependent ℝ ![K₁, K₂]) : K₁ * K₂ - K₂ * K₁ ≠ 0 := by
  intro h0
  let v₁ : Fin 3 → ℝ := ![K₁ 0 1, K₁ 0 2, K₁ 0 3]
  let v₂ : Fin 3 → ℝ := ![K₂ 0 1, K₂ 0 2, K₂ 0 3]
  rcases skew4_asd_entries hK₁ h1 with
    ⟨a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩
  rcases skew4_asd_entries hK₂ h2 with
    ⟨b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33⟩
  have hcr : cross3 v₁ v₂ = 0 := by
    have h01 : (K₁ * K₂ - K₂ * K₁) 0 1 = 0 := by rw [h0]; rfl
    have h02 : (K₁ * K₂ - K₂ * K₁) 0 2 = 0 := by rw [h0]; rfl
    have h03 : (K₁ * K₂ - K₂ * K₁) 0 3 = 0 := by rw [h0]; rfl
    simp only [Matrix.sub_apply, mat4_mul_entry,
      a00, a11, a12, a13, a21, a22, a23, a31, a32, a33,
      b00, b11, b12, b13, b21, b22, b23, b31, b32, b33] at h01 h02 h03
    apply vec3_ext <;>
      (simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply]; dsimp [v₁, v₂]; linarith)
  have hv₂ : v₂ ≠ 0 := by
    intro hv0
    apply hli.ne_zero 1
    change K₂ = 0
    have c0 : K₂ 0 1 = 0 := congrFun hv0 0
    have c1 : K₂ 0 2 = 0 := congrFun hv0 1
    have c2 : K₂ 0 3 = 0 := congrFun hv0 2
    apply mat4_ext <;>
      simp only [Matrix.zero_apply, b00, b10, b11, b12, b13, b20, b21, b22, b23,
        b30, b31, b32, b33, c0, c1, c2, neg_zero]
  obtain ⟨t, ht⟩ := cross3_smul_of_eq_zero hv₂ hcr
  have hKeq : K₁ = t • K₂ := by
    have c0 : K₁ 0 1 = t * K₂ 0 1 := congrFun ht 0
    have c1 : K₁ 0 2 = t * K₂ 0 2 := congrFun ht 1
    have c2 : K₁ 0 3 = t * K₂ 0 3 := congrFun ht 2
    apply mat4_ext <;>
      simp only [Matrix.smul_apply, smul_eq_mul,
        a00, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33,
        b00, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33,
        c0, c1, c2, mul_zero, mul_neg]
  have hdep := Fintype.linearIndependent_iff.mp hli ![1, -t] (by
    simp [Fin.sum_univ_two, hKeq]) 0
  norm_num at hdep

/-- Any two skew-symmetric $2 \times 2$ matrices commute ($\mathfrak{so}(2)$ is abelian). -/
theorem skewMatrix_two_comm {K₁ K₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hK₁ : IsSkewMatrix K₁) (hK₂ : IsSkewMatrix K₂) : K₁ * K₂ = K₂ * K₁ := by
  have d1 := hK₁.diag_zero; have d2 := hK₂.diag_zero
  have s1 := hK₁.apply_swap; have s2 := hK₂.apply_swap
  have h2m : ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
      (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := fun A B i j ↦
    Matrix.mul_apply.trans (Fin.sum_univ_two _)
  apply mat2_ext <;>
    (simp only [h2m, d1 0, d1 1, d2 0, d2 1, s1 0 1, s2 0 1]; ring)

private def so3Vec (K : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![K 2 1, K 0 2, K 1 0]

private theorem so3Vec_0 (K : Matrix (Fin 3) (Fin 3) ℝ) : so3Vec K 0 = K 2 1 := rfl
private theorem so3Vec_1 (K : Matrix (Fin 3) (Fin 3) ℝ) : so3Vec K 1 = K 0 2 := rfl
private theorem so3Vec_2 (K : Matrix (Fin 3) (Fin 3) ℝ) : so3Vec K 2 = K 1 0 := rfl

private theorem skew3_entries {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : IsSkewMatrix K) :
    K 0 0 = 0 ∧ K 2 0 = -K 0 2 ∧ K 0 1 = -K 1 0 ∧ K 1 1 = 0 ∧ K 1 2 = -K 2 1 ∧ K 2 2 = 0 :=
  ⟨hK.diag_zero 0, hK.apply_swap 0 2, hK.apply_swap 1 0,
    hK.diag_zero 1, hK.apply_swap 2 1, hK.diag_zero 2⟩

private theorem mat3_mul_entry (A B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

private theorem so3Vec_commutator {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsSkewMatrix A) (hB : IsSkewMatrix B) :
    so3Vec (A * B - B * A) = cross3 (so3Vec A) (so3Vec B) := by
  rcases skew3_entries hA with ⟨a00, a20, a01, a11, a12, a22⟩
  rcases skew3_entries hB with ⟨b00, b20, b01, b11, b12, b22⟩
  apply vec3_ext <;>
    (simp only [so3Vec_0, so3Vec_1, so3Vec_2, cross3_0, cross3_1, cross3_2,
      Matrix.sub_apply, mat3_mul_entry,
      a00, a20, a01, a11, a12, a22, b00, b20, b01, b11, b12, b22]; ring)

/-- **Normalizer rigidity in $\mathfrak{so}(3)$**: any set $H \subseteq \mathfrak{so}(3)$
normalizing a $2$-dimensional subspace $\mathrm{span}(K_1, K_2)$ is abelian. -/
theorem normalizer_two_dim_so3_comm {K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hK₁ : IsSkewMatrix K₁) (hK₂ : IsSkewMatrix K₂)
    (hli : LinearIndependent ℝ ![K₁, K₂])
    {H : Set (Matrix (Fin 3) (Fin 3) ℝ)} (hH_skew : ∀ A ∈ H, IsSkewMatrix A)
    (hH_norm : ∀ A ∈ H,
      A * K₁ - K₁ * A ∈ Submodule.span ℝ ({K₁, K₂} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
      A * K₂ - K₂ * A ∈ Submodule.span ℝ ({K₁, K₂} : Set (Matrix (Fin 3) (Fin 3) ℝ))) :
    ∀ A₁ ∈ H, ∀ A₂ ∈ H, A₁ * A₂ = A₂ * A₁ := by
  intro A₁ hA₁ A₂ hA₂
  have h1s := hH_skew A₁ hA₁
  have h2s := hH_skew A₂ hA₂
  have hspan : ∀ A ∈ H,
      cross3 (so3Vec A) (so3Vec K₁) ∈
          Submodule.span ℝ ({so3Vec K₁, so3Vec K₂} : Set (Fin 3 → ℝ)) ∧
        cross3 (so3Vec A) (so3Vec K₂) ∈
          Submodule.span ℝ ({so3Vec K₁, so3Vec K₂} : Set (Fin 3 → ℝ)) := by
    intro A hA
    rcases hH_norm A hA with ⟨hm1, hm2⟩
    rcases Submodule.mem_span_pair.mp hm1 with ⟨a₁, b₁, hab1⟩
    rcases Submodule.mem_span_pair.mp hm2 with ⟨a₂, b₂, hab2⟩
    refine ⟨Submodule.mem_span_pair.mpr ⟨a₁, b₁, ?_⟩,
      Submodule.mem_span_pair.mpr ⟨a₂, b₂, ?_⟩⟩
    · rw [← so3Vec_commutator (hH_skew A hA) hK₁, ← hab1]
      apply vec3_ext <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, so3Vec_0, so3Vec_1, so3Vec_2,
          Matrix.add_apply, Matrix.smul_apply]
    · rw [← so3Vec_commutator (hH_skew A hA) hK₂, ← hab2]
      apply vec3_ext <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, so3Vec_0, so3Vec_1, so3Vec_2,
          Matrix.add_apply, Matrix.smul_apply]
  have hv1 : so3Vec K₁ ≠ 0 := by
    intro hv0
    apply hli.ne_zero 0
    change K₁ = 0
    rcases skew3_entries hK₁ with ⟨k00, k20, k01, k11, k12, k22⟩
    have c0 : K₁ 2 1 = 0 := congrFun hv0 0
    have c1 : K₁ 0 2 = 0 := congrFun hv0 1
    have c2 : K₁ 1 0 = 0 := congrFun hv0 2
    apply mat3_ext <;>
      simp only [Matrix.zero_apply, k00, k20, k01, k11, k12, k22, c0, c1, c2, neg_zero]
  have hcr := cross3_comm_of_preserve_span (Or.inl hv1) (hspan A₁ hA₁) (hspan A₂ hA₂)
  rw [← so3Vec_commutator h1s h2s] at hcr
  have hcomm_skew := h1s.commutator h2s
  have hsub : A₁ * A₂ - A₂ * A₁ = 0 := by
    rcases skew3_entries hcomm_skew with ⟨k00, k20, k01, k11, k12, k22⟩
    have c0 : (A₁ * A₂ - A₂ * A₁) 2 1 = 0 := congrFun hcr 0
    have c1 : (A₁ * A₂ - A₂ * A₁) 0 2 = 0 := congrFun hcr 1
    have c2 : (A₁ * A₂ - A₂ * A₁) 1 0 = 0 := congrFun hcr 2
    apply mat3_ext <;>
      simp only [Matrix.zero_apply, k00, k20, k01, k11, k12, k22, c0, c1, c2, neg_zero]
  exact sub_eq_zero.mp hsub

private noncomputable def sdVec (K : Matrix (Fin 4) (Fin 4) ℝ) : Fin 3 → ℝ :=
  ![(K 0 1 + K 2 3) / 2, (K 0 2 - K 1 3) / 2, (K 0 3 + K 1 2) / 2]

private noncomputable def asdVec (K : Matrix (Fin 4) (Fin 4) ℝ) : Fin 3 → ℝ :=
  ![(K 0 1 - K 2 3) / 2, (K 0 2 + K 1 3) / 2, (K 0 3 - K 1 2) / 2]

private theorem sdVec_0 (K : Matrix (Fin 4) (Fin 4) ℝ) : sdVec K 0 = (K 0 1 + K 2 3) / 2 := rfl
private theorem sdVec_1 (K : Matrix (Fin 4) (Fin 4) ℝ) : sdVec K 1 = (K 0 2 - K 1 3) / 2 := rfl
private theorem sdVec_2 (K : Matrix (Fin 4) (Fin 4) ℝ) : sdVec K 2 = (K 0 3 + K 1 2) / 2 := rfl

private theorem asdVec_0 (K : Matrix (Fin 4) (Fin 4) ℝ) :
    asdVec K 0 = (K 0 1 - K 2 3) / 2 := rfl
private theorem asdVec_1 (K : Matrix (Fin 4) (Fin 4) ℝ) :
    asdVec K 1 = (K 0 2 + K 1 3) / 2 := rfl
private theorem asdVec_2 (K : Matrix (Fin 4) (Fin 4) ℝ) :
    asdVec K 2 = (K 0 3 - K 1 2) / 2 := rfl

private theorem skew4_entries {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkewMatrix K) :
    K 0 0 = 0 ∧ K 1 0 = -K 0 1 ∧ K 1 1 = 0 ∧ K 2 0 = -K 0 2 ∧ K 2 1 = -K 1 2 ∧
    K 2 2 = 0 ∧ K 3 0 = -K 0 3 ∧ K 3 1 = -K 1 3 ∧ K 3 2 = -K 2 3 ∧ K 3 3 = 0 :=
  ⟨hK.diag_zero 0, hK.apply_swap 0 1, hK.diag_zero 1, hK.apply_swap 0 2, hK.apply_swap 1 2,
    hK.diag_zero 2, hK.apply_swap 0 3, hK.apply_swap 1 3, hK.apply_swap 2 3, hK.diag_zero 3⟩

private theorem sdVec_commutator {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsSkewMatrix A) (hB : IsSkewMatrix B) :
    sdVec (A * B - B * A) = (-2 : ℝ) • cross3 (sdVec A) (sdVec B) := by
  rcases skew4_entries hA with ⟨a00, a10, a11, a20, a21, a22, _, a31, a32, a33⟩
  rcases skew4_entries hB with ⟨b00, b10, b11, b20, b21, b22, _, b31, b32, b33⟩
  apply vec3_ext <;>
    (simp only [sdVec_0, sdVec_1, sdVec_2, cross3_0, cross3_1, cross3_2,
      Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, mat4_mul_entry,
      a00, a10, a11, a20, a21, a22, a31, a32, a33,
      b00, b10, b11, b20, b21, b22, b31, b32, b33]; ring)

private theorem asdVec_commutator {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsSkewMatrix A) (hB : IsSkewMatrix B) :
    asdVec (A * B - B * A) = (2 : ℝ) • cross3 (asdVec A) (asdVec B) := by
  rcases skew4_entries hA with ⟨a00, a10, a11, a20, a21, a22, _, a31, a32, a33⟩
  rcases skew4_entries hB with ⟨b00, b10, b11, b20, b21, b22, _, b31, b32, b33⟩
  apply vec3_ext <;>
    (simp only [asdVec_0, asdVec_1, asdVec_2, cross3_0, cross3_1, cross3_2,
      Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, mat4_mul_entry,
      a00, a10, a11, a20, a21, a22, a31, a32, a33,
      b00, b10, b11, b20, b21, b22, b31, b32, b33]; ring)

/-- **Normalizer classification in $\mathfrak{so}(4)$**: if a non-abelian set
$H \subseteq \mathfrak{so}(4)$ normalizes $\mathrm{span}(K_1, K_2)$, then either $K_1, K_2$ are
both self-dual ($\star K_i = K_i$) or both anti-self-dual ($\star K_i = -K_i$). -/
theorem normalizer_two_dim_so4_nonabelian {K₁ K₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hK₁ : IsSkewMatrix K₁) (hK₂ : IsSkewMatrix K₂)
    {H : Set (Matrix (Fin 4) (Fin 4) ℝ)} (hH_skew : ∀ A ∈ H, IsSkewMatrix A)
    (hH_norm : ∀ A ∈ H,
      A * K₁ - K₁ * A ∈ Submodule.span ℝ ({K₁, K₂} : Set (Matrix (Fin 4) (Fin 4) ℝ)) ∧
      A * K₂ - K₂ * A ∈ Submodule.span ℝ ({K₁, K₂} : Set (Matrix (Fin 4) (Fin 4) ℝ)))
    (hH_nonab : ∃ A₁ ∈ H, ∃ A₂ ∈ H, A₁ * A₂ ≠ A₂ * A₁) :
    (hodgeStar4 K₁ = K₁ ∧ hodgeStar4 K₂ = K₂) ∨
      (hodgeStar4 K₁ = -K₁ ∧ hodgeStar4 K₂ = -K₂) := by
  have hsd_iff : ∀ {K : Matrix (Fin 4) (Fin 4) ℝ}, IsSkewMatrix K →
      (hodgeStar4 K = K ↔ asdVec K = 0) := by
    intro K hK
    constructor
    · intro h
      rcases skew4_sd_entries hK h with
        ⟨_, _, _, k12, k13, _, _, _, k23, _, _, _, _⟩
      apply vec3_ext <;>
        (simp only [Pi.zero_apply, asdVec_0, asdVec_1, asdVec_2, k12, k13, k23]; ring)
    · intro h
      have h0 : (K 0 1 - K 2 3) / 2 = 0 := congrFun h 0
      have h1 : (K 0 2 + K 1 3) / 2 = 0 := congrFun h 1
      have h2 : (K 0 3 - K 1 2) / 2 = 0 := congrFun h 2
      rcases skew4_entries hK with ⟨k00, k10, k11, k20, k21, k22, k30, k31, k32, k33⟩
      apply mat4_ext <;>
        simp only [hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03,
          hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13,
          hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23,
          hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33,
          k00, k10, k11, k20, k21, k22, k30, k31, k32, k33] <;> linarith
  have hasd_iff : ∀ {K : Matrix (Fin 4) (Fin 4) ℝ}, IsSkewMatrix K →
      (hodgeStar4 K = -K ↔ sdVec K = 0) := by
    intro K hK
    constructor
    · intro h
      rcases skew4_asd_entries hK h with
        ⟨_, _, _, k12, k13, _, _, _, k23, _, _, _, _⟩
      apply vec3_ext <;>
        (simp only [Pi.zero_apply, sdVec_0, sdVec_1, sdVec_2, k12, k13, k23]; ring)
    · intro h
      have h0 : (K 0 1 + K 2 3) / 2 = 0 := congrFun h 0
      have h1 : (K 0 2 - K 1 3) / 2 = 0 := congrFun h 1
      have h2 : (K 0 3 + K 1 2) / 2 = 0 := congrFun h 2
      rcases skew4_entries hK with ⟨k00, k10, k11, k20, k21, k22, k30, k31, k32, k33⟩
      apply mat4_ext <;>
        simp only [Matrix.neg_apply,
          hodgeStar4_00, hodgeStar4_01, hodgeStar4_02, hodgeStar4_03,
          hodgeStar4_10, hodgeStar4_11, hodgeStar4_12, hodgeStar4_13,
          hodgeStar4_20, hodgeStar4_21, hodgeStar4_22, hodgeStar4_23,
          hodgeStar4_30, hodgeStar4_31, hodgeStar4_32, hodgeStar4_33,
          k00, k10, k11, k20, k21, k22, k30, k31, k32, k33] <;> linarith
  rw [hsd_iff hK₁, hsd_iff hK₂, hasd_iff hK₁, hasd_iff hK₂]
  by_contra hneither
  push Not at hneither
  have hsd_ne : sdVec K₁ ≠ 0 ∨ sdVec K₂ ≠ 0 := by
    by_contra h0; push Not at h0; exact hneither.2 h0.1 h0.2
  have hasd_ne : asdVec K₁ ≠ 0 ∨ asdVec K₂ ≠ 0 := by
    by_contra h0; push Not at h0; exact hneither.1 h0.1 h0.2
  obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := hH_nonab
  have hsd_span : ∀ A ∈ H,
      cross3 (sdVec A) (sdVec K₁) ∈
          Submodule.span ℝ ({sdVec K₁, sdVec K₂} : Set (Fin 3 → ℝ)) ∧
        cross3 (sdVec A) (sdVec K₂) ∈
          Submodule.span ℝ ({sdVec K₁, sdVec K₂} : Set (Fin 3 → ℝ)) := by
    intro A hA
    rcases hH_norm A hA with ⟨hm1, hm2⟩
    rcases Submodule.mem_span_pair.mp hm1 with ⟨a₁, b₁, hab1⟩
    rcases Submodule.mem_span_pair.mp hm2 with ⟨a₂, b₂, hab2⟩
    refine ⟨Submodule.mem_span_pair.mpr ⟨(-1 / 2) * a₁, (-1 / 2) * b₁, ?_⟩,
      Submodule.mem_span_pair.mpr ⟨(-1 / 2) * a₂, (-1 / 2) * b₂, ?_⟩⟩
    · have h1 := sdVec_commutator (hH_skew A hA) hK₁
      rw [← hab1] at h1
      have hi0 := congrFun h1 0
      have hi1 := congrFun h1 1
      have hi2 := congrFun h1 2
      simp only [sdVec_0, sdVec_1, sdVec_2, Matrix.add_apply, Matrix.smul_apply,
        Pi.smul_apply, smul_eq_mul] at hi0 hi1 hi2
      apply vec3_ext <;>
        (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sdVec_0, sdVec_1, sdVec_2]; linarith)
    · have h2 := sdVec_commutator (hH_skew A hA) hK₂
      rw [← hab2] at h2
      have hi0 := congrFun h2 0
      have hi1 := congrFun h2 1
      have hi2 := congrFun h2 2
      simp only [sdVec_0, sdVec_1, sdVec_2, Matrix.add_apply, Matrix.smul_apply,
        Pi.smul_apply, smul_eq_mul] at hi0 hi1 hi2
      apply vec3_ext <;>
        (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sdVec_0, sdVec_1, sdVec_2]; linarith)
  have hasd_span : ∀ A ∈ H,
      cross3 (asdVec A) (asdVec K₁) ∈
          Submodule.span ℝ ({asdVec K₁, asdVec K₂} : Set (Fin 3 → ℝ)) ∧
        cross3 (asdVec A) (asdVec K₂) ∈
          Submodule.span ℝ ({asdVec K₁, asdVec K₂} : Set (Fin 3 → ℝ)) := by
    intro A hA
    rcases hH_norm A hA with ⟨hm1, hm2⟩
    rcases Submodule.mem_span_pair.mp hm1 with ⟨a₁, b₁, hab1⟩
    rcases Submodule.mem_span_pair.mp hm2 with ⟨a₂, b₂, hab2⟩
    refine ⟨Submodule.mem_span_pair.mpr ⟨(1 / 2) * a₁, (1 / 2) * b₁, ?_⟩,
      Submodule.mem_span_pair.mpr ⟨(1 / 2) * a₂, (1 / 2) * b₂, ?_⟩⟩
    · have h1 := asdVec_commutator (hH_skew A hA) hK₁
      rw [← hab1] at h1
      have hi0 := congrFun h1 0
      have hi1 := congrFun h1 1
      have hi2 := congrFun h1 2
      simp only [asdVec_0, asdVec_1, asdVec_2, Matrix.add_apply, Matrix.smul_apply,
        Pi.smul_apply, smul_eq_mul] at hi0 hi1 hi2
      apply vec3_ext <;>
        (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, asdVec_0, asdVec_1, asdVec_2];
          linarith)
    · have h2 := asdVec_commutator (hH_skew A hA) hK₂
      rw [← hab2] at h2
      have hi0 := congrFun h2 0
      have hi1 := congrFun h2 1
      have hi2 := congrFun h2 2
      simp only [asdVec_0, asdVec_1, asdVec_2, Matrix.add_apply, Matrix.smul_apply,
        Pi.smul_apply, smul_eq_mul] at hi0 hi1 hi2
      apply vec3_ext <;>
        (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, asdVec_0, asdVec_1, asdVec_2];
          linarith)
  have hcr_sd := cross3_comm_of_preserve_span hsd_ne (hsd_span A₁ hA₁) (hsd_span A₂ hA₂)
  have hcr_asd := cross3_comm_of_preserve_span hasd_ne (hasd_span A₁ hA₁) (hasd_span A₂ hA₂)
  have hsd0 : sdVec (A₁ * A₂ - A₂ * A₁) = 0 := by
    rw [sdVec_commutator (hH_skew A₁ hA₁) (hH_skew A₂ hA₂), hcr_sd, smul_zero]
  have hasd0 : asdVec (A₁ * A₂ - A₂ * A₁) = 0 := by
    rw [asdVec_commutator (hH_skew A₁ hA₁) (hH_skew A₂ hA₂), hcr_asd, smul_zero]
  apply hne
  apply sub_eq_zero.mp
  let C := A₁ * A₂ - A₂ * A₁
  have hC_skew : IsSkewMatrix C := (hH_skew A₁ hA₁).commutator (hH_skew A₂ hA₂)
  have s0 : (C 0 1 + C 2 3) / 2 = 0 := congrFun hsd0 0
  have s1 : (C 0 2 - C 1 3) / 2 = 0 := congrFun hsd0 1
  have s2 : (C 0 3 + C 1 2) / 2 = 0 := congrFun hsd0 2
  have a0 : (C 0 1 - C 2 3) / 2 = 0 := congrFun hasd0 0
  have a1 : (C 0 2 + C 1 3) / 2 = 0 := congrFun hasd0 1
  have a2 : (C 0 3 - C 1 2) / 2 = 0 := congrFun hasd0 2
  rcases skew4_entries hC_skew with ⟨c00, c10, c11, c20, c21, c22, c30, c31, c32, c33⟩
  change C = 0
  apply mat4_ext <;>
    simp only [Matrix.zero_apply, c00, c10, c11, c20, c21, c22, c30, c31, c32, c33] <;> linarith

/-- **PSD times invertible skew lemma**: if $P$ is a symmetric positive semidefinite real matrix
and $K$ is an injective skew-symmetric real matrix such that $P K$ is symmetric, then $P = 0$. -/
theorem psd_mul_skew_eq_zero_of_isSymm {d : ℕ} {P K : Matrix (Fin d) (Fin d) ℝ}
    (hP_symm : Pᵀ = P) (hP_psd : ∀ x : Fin d → ℝ, 0 ≤ dotProduct x (P *ᵥ x))
    (hK_skew : IsSkewMatrix K) (hK_inj : ∀ x : Fin d → ℝ, K *ᵥ x = 0 → x = 0)
    (hPK_symm : (P * K)ᵀ = P * K) : P = 0 := by
  have hH : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP_symm
  have hanti : P * K = -(K * P) := by
    rw [← hPK_symm, Matrix.transpose_mul, isSkewMatrix_iff.mp hK_skew, hP_symm, neg_mul]
  have hdot_pos : ∀ x : Fin d → ℝ, x ≠ 0 → 0 < dotProduct x x := by
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (funext h0)
    have hnonneg : ∀ j ∈ Finset.univ, (0 : ℝ) ≤ x j * x j := fun j _ ↦ mul_self_nonneg (x j)
    exact Finset.sum_pos' hnonneg ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have heig0 : hH.eigenvalues = 0 := by
    ext i
    let v : Fin d → ℝ := hH.eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hve : hH.eigenvectorBasis i = 0 := by
        ext j; exact congrFun h0 j
      rw [hve, norm_zero] at hnorm
      norm_num at hnorm
    have hPv : P *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    have hnonneg : 0 ≤ hH.eigenvalues i := by
      have h1 := hP_psd v
      rw [hPv, dotProduct_smul, smul_eq_mul] at h1
      exact nonneg_of_mul_nonneg_left h1 (hdot_pos v hv_ne)
    have hPKv : P *ᵥ (K *ᵥ v) = (-hH.eigenvalues i) • (K *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hanti, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hPv,
        Matrix.mulVec_smul, neg_smul]
    have hKv_ne : K *ᵥ v ≠ 0 := fun h0 ↦ hv_ne (hK_inj v h0)
    have hnonpos : hH.eigenvalues i ≤ 0 := by
      have h1 := hP_psd (K *ᵥ v)
      rw [hPKv, dotProduct_smul, smul_eq_mul] at h1
      have hneg := nonneg_of_mul_nonneg_left h1 (hdot_pos (K *ᵥ v) hKv_ne)
      linarith
    exact le_antisymm hnonpos hnonneg
  exact hH.eigenvalues_eq_zero_iff.mp heig0

/-- Specialisation of `psd_mul_skew_eq_zero_of_isSymm` to Gram matrices $P = U^T U$ and
invertible skew-symmetric matrices $K$. -/
theorem transpose_mul_self_mul_skew_eq_zero_of_isSymm {r d : ℕ}
    {U : Matrix (Fin r) (Fin d) ℝ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK_skew : IsSkewMatrix K) (hK_unit : IsUnit K)
    (hUK_symm : (Uᵀ * U * K)ᵀ = Uᵀ * U * K) : Uᵀ * U = 0 := by
  refine psd_mul_skew_eq_zero_of_isSymm (by simp [Matrix.transpose_mul]) ?_ hK_skew ?_ hUK_symm
  · intro x
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((U *ᵥ x) i)
  · intro x hx
    rcases hK_unit with ⟨u, rfl⟩
    calc
      x = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((↑u⁻¹ : Matrix (Fin d) (Fin d) ℝ) * (u : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x := by simp
      _ = (↑u⁻¹ : Matrix (Fin d) (Fin d) ℝ) *ᵥ ((u : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hx, Matrix.mulVec_zero]

end SkewAndSO4

end Papers.arxiv_2307_07937
