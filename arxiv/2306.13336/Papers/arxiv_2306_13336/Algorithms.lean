module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armend Salihu, Orgest Zaka, "The
   Determinant of Cubic-Matrix of order 2 and order 3: Some basic Properties and Algorithms",
   arXiv:2306.13336 (v1), https://arxiv.org/abs/2306.13336v1, DOI:
   https://doi.org/10.55549/epstem.1605538. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13336.Properties

import Mathlib.GroupTheory.Perm.Fin

/-!
# Cofactor Expansion and Determinant Algorithms for Cubic Matrices

Formalization of Section 4 of Armend Salihu and Orgest Zaka, *The Determinant of Cubic-Matrix of
order 2 and order 3: Some basic Properties and Algorithms* (`arXiv:2306.13336v1`).

We prove:

1. **General cofactor expansion along any horizontal layer `i₀`** (`cubicDet_succ_horizontal`):
   $\det(A) = \sum_{j, k} (-1)^{j + k} A_{i_0, j, k}
   \det(A_{\widehat{i_0}, \widehat{j}, \widehat{k}})$
   for every order $n + 1$ and commutative ring $R$.
2. **General recursive cofactor algorithm** (`cubicDetRec`) and its exact correctness
   (`cubicDetRec_eq_cubicDet`) for all orders $n \in \mathbb{N}$.
3. **Direct order-$\le 3$ algorithm `det3DDirect`** (Algorithm `P 1`, Section 4.1) and
   **recursive nested-loop algorithm `det3DOptimized`** (Algorithm `P 2`, Section 4.2) for
   arbitrary $m \times n \times p$ 3D matrices, proving exact agreement with `cubicDet` in orders
   $1, 2, 3$ and global equivalence `det3DOptimized_eq_det3DDirect` across all dimensions
   $(m, n, p)$.

## Main declarations

- `cubicDet_succ_horizontal`: cofactor expansion of `cubicDet` along any horizontal layer `i₀`.
- `cubicDetRec`, `cubicDetRec_eq_cubicDet`: recursive cofactor algorithm for all orders `n` and
  proof of agreement with `cubicDet`.
- `det3DDirect`, `det3DDirect_one`, `det3DDirect_two`, `det3DDirect_three`,
  `det3DDirect_of_not_cubic`, `det3DDirect_of_three_lt`: direct evaluation algorithm (`P 1`).
- `det3DOptimized`, `det3DOptimized_one`, `det3DOptimized_two_step`, `det3DOptimized_three_step`,
  `det3DOptimized_two`, `det3DOptimized_three`, `det3DOptimized_of_not_cubic`,
  `det3DOptimized_of_three_lt`, `det3DOptimized_eq_det3DDirect`:
  optimized nested-loop recursive algorithm (`P 2`) and proof of equivalence with `P 1`.

## Source correspondence

Compiled source: `SalihuZaka-paper1-22Jun2023.tex`
(`arXiv:2306.13336v1`):

- Section 4.1, Algorithm `P 1` (L1914–2000): `det3DDirect`, `det3DDirect_one`, `det3DDirect_two`,
  `det3DDirect_three`, `det3DDirect_of_not_cubic`, `det3DDirect_of_three_lt`.
- Section 4.2, Algorithm `P 2` (L2004–2086): `cubicDet_succ_horizontal`, `cubicDetRec`,
  `cubicDetRec_eq_cubicDet`, `det3DOptimized`, `det3DOptimized_one`, `det3DOptimized_two_step`,
  `det3DOptimized_three_step`, `det3DOptimized_two`, `det3DOptimized_three`,
  `det3DOptimized_of_not_cubic`, `det3DOptimized_of_three_lt`, `det3DOptimized_eq_det3DDirect`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13336

variable {R : Type*} [CommRing R]

private lemma neg_one_pow_two_add_succ_add_succ (a b : ℕ) :
    (-1 : R) ^ (2 + (a + 1) + (b + 1)) = (-1 : R) ^ (a + b) := by
  have hexp : 2 + (a + 1) + (b + 1) = (a + b) + 4 := by omega
  rw [hexp, pow_add]
  norm_num

/-! ### 1. General Cofactor Expansion and Recursive Algorithm -/

section Cofactor

/-- Cofactor expansion of `cubicDet` along an arbitrary horizontal layer `i₀ : Fin (n + 1)`
for any positive order `n + 1` over a commutative ring `R`. -/
theorem cubicDet_succ_horizontal {n : ℕ}
    (A : TubalTensor.Tensor3 R (n + 1) (n + 1) (n + 1)) (i₀ : Fin (n + 1)) :
    cubicDet A = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      (-1 : R) ^ (j.val + k.val) * A i₀ j k * cubicDet (minor3D A i₀ j k) := by
  cases n with
  | zero =>
    have hi : i₀ = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i₀.isLt))
    rw [hi]
    exact cubicDet_succ_zero A
  | succ m =>
    let π : Equiv.Perm (Fin (m + 2)) := Equiv.Perm.decomposeFin'Symm i₀ 1
    rw [← cubicDet_permuteHorizontal A π, cubicDet_succ_zero]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have h0 : permuteHorizontal A π 0 j k = A i₀ j k := by
      simp [π]
    have hminor : minor3D (permuteHorizontal A π) 0 j k = minor3D A i₀ j k := by
      funext i j' k'
      simp [π]
    rw [h0, hminor]

/-- Recursive cofactor-expansion algorithm computing the determinant of an order-`n` cubic matrix
by expanding along the first horizontal layer (`i = 0`) using the 1-indexed sign factor
$(-1)^{2 + (j + 1) + (k + 1)}$. -/
def cubicDetRec : ∀ {n : ℕ}, TubalTensor.Tensor3 R n n n → R
  | 0, _ => 1
  | 1, A => A 0 0 0
  | n + 2, A =>
    ∑ j : Fin (n + 2), ∑ k : Fin (n + 2),
      (-1 : R) ^ (2 + (j.val + 1) + (k.val + 1)) * A 0 j k * cubicDetRec (minor3D A 0 j k)

@[simp]
theorem cubicDetRec_zero (A : TubalTensor.Tensor3 R 0 0 0) : cubicDetRec A = 1 := by rfl

@[simp]
theorem cubicDetRec_one (A : TubalTensor.Tensor3 R 1 1 1) : cubicDetRec A = A 0 0 0 := by rfl

/-- Recursive unfolding equation of `cubicDetRec` in orders `n + 2`. -/
theorem cubicDetRec_succ_succ {n : ℕ}
    (A : TubalTensor.Tensor3 R (n + 2) (n + 2) (n + 2)) :
    cubicDetRec A = ∑ j : Fin (n + 2), ∑ k : Fin (n + 2),
      (-1 : R) ^ (2 + (j.val + 1) + (k.val + 1)) * A 0 j k * cubicDetRec (minor3D A 0 j k) := by
  rfl

/-- The recursive cofactor algorithm `cubicDetRec` agrees with `cubicDet` for every order
`n : ℕ` and every cubic matrix `A : TubalTensor.Tensor3 R n n n` over a commutative ring `R`. -/
theorem cubicDetRec_eq_cubicDet :
    ∀ {n : ℕ} (A : TubalTensor.Tensor3 R n n n), cubicDetRec A = cubicDet A
  | 0, A => by simp [cubicDet_zero_eq]
  | 1, A => by simp [cubicDet_one_eq]
  | n + 2, A => by
    rw [cubicDetRec_succ_succ, cubicDet_succ_zero]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_pow_two_add_succ_add_succ, cubicDetRec_eq_cubicDet (minor3D A 0 j k)]

end Cofactor

/-! ### 2. Direct Algorithm (`P 1`) and Optimized Recursive Algorithm (`P 2`) -/

section AlgorithmsP1P2

/-- Direct determinant algorithm (`P 1`, Section 4.1) for an $m \times n \times p$ 3D matrix:
returns `0` when the matrix is not cubic, has order `0`, or has order `> 3`, and otherwise
evaluates the order-1 entry, `detOrder2`, or `detOrder3` directly. -/
def det3DDirect {m n p : ℕ} (A : TubalTensor.Tensor3 R m n p) : R :=
  match m, n, p, A with
  | 1, 1, 1, A => A 0 0 0
  | 2, 2, 2, A => detOrder2 A
  | 3, 3, 3, A => detOrder3 A
  | _, _, _, _ => 0

/-- Direct algorithm `P 1` on a $1 \times 1 \times 1$ cubic matrix equals `cubicDet A`. -/
theorem det3DDirect_one (A : TubalTensor.Tensor3 R 1 1 1) :
    det3DDirect A = cubicDet A := by
  rw [cubicDet_one_eq]; rfl

/-- Direct algorithm `P 1` on a $2 \times 2 \times 2$ cubic matrix equals `cubicDet A`. -/
theorem det3DDirect_two (A : TubalTensor.Tensor3 R 2 2 2) :
    det3DDirect A = cubicDet A := by
  rw [cubicDet_two_eq]; rfl

/-- Direct algorithm `P 1` on a $3 \times 3 \times 3$ cubic matrix equals `cubicDet A`. -/
theorem det3DDirect_three (A : TubalTensor.Tensor3 R 3 3 3) :
    det3DDirect A = cubicDet A := by
  rw [cubicDet_three_eq]; rfl

/-- Direct algorithm `P 1` returns `0` for every non-cubic 3D matrix. -/
theorem det3DDirect_of_not_cubic {m n p : ℕ} (A : TubalTensor.Tensor3 R m n p)
    (h : ¬ (m = n ∧ n = p)) : det3DDirect A = 0 := by
  rcases m with _ | _ | _ | _ | m <;>
    rcases n with _ | _ | _ | _ | n <;>
    rcases p with _ | _ | _ | _ | p <;>
    first | exact (h ⟨rfl, rfl⟩).elim | rfl

/-- Direct algorithm `P 1` returns `0` when the first dimension exceeds `3`. -/
theorem det3DDirect_of_three_lt {m n p : ℕ} (A : TubalTensor.Tensor3 R m n p)
    (h : 3 < m) : det3DDirect A = 0 := by
  rcases m with _ | _ | _ | _ | m
  · omega
  · omega
  · omega
  · omega
  · rfl

/-- Optimized nested-loop recursive determinant algorithm (`P 2`, Section 4.2) for an
$m \times n \times p$ 3D matrix: returns `0` when the matrix is not cubic, has order `0`, or
has order `> 3`; returns `A 0 0 0` in order `1`; and expands via nested `(j, k)` cofactor sums
via `cubicDetRec` in orders `2` and `3`. -/
def det3DOptimized {m n p : ℕ} (A : TubalTensor.Tensor3 R m n p) : R :=
  match m, n, p, A with
  | 1, 1, 1, A => cubicDetRec A
  | 2, 2, 2, A => cubicDetRec A
  | 3, 3, 3, A => cubicDetRec A
  | _, _, _, _ => 0

/-- Optimized algorithm `P 2` on a $1 \times 1 \times 1$ cubic matrix equals `cubicDet A`. -/
theorem det3DOptimized_one (A : TubalTensor.Tensor3 R 1 1 1) :
    det3DOptimized A = cubicDet A := by
  exact cubicDetRec_eq_cubicDet A

/-- Step 6 recurrence of Algorithm `P 2`: order-2 evaluation as a nested `(j, k)` sum of signed
order-1 recursive calls. -/
theorem det3DOptimized_two_step (A : TubalTensor.Tensor3 R 2 2 2) :
    det3DOptimized A = ∑ j : Fin 2, ∑ k : Fin 2,
      (-1 : R) ^ (2 + (j.val + 1) + (k.val + 1)) * A 0 j k *
        det3DOptimized (minor3D A 0 j k) := by
  rfl

/-- Step 7 recurrence of Algorithm `P 2`: order-3 evaluation as a nested `(j, k)` sum of signed
order-2 recursive calls. -/
theorem det3DOptimized_three_step (A : TubalTensor.Tensor3 R 3 3 3) :
    det3DOptimized A = ∑ j : Fin 3, ∑ k : Fin 3,
      (-1 : R) ^ (2 + (j.val + 1) + (k.val + 1)) * A 0 j k *
        det3DOptimized (minor3D A 0 j k) := by
  rfl

/-- Optimized algorithm `P 2` on a $2 \times 2 \times 2$ cubic matrix equals `cubicDet A`. -/
theorem det3DOptimized_two (A : TubalTensor.Tensor3 R 2 2 2) :
    det3DOptimized A = cubicDet A := by
  exact cubicDetRec_eq_cubicDet A

/-- Optimized algorithm `P 2` on a $3 \times 3 \times 3$ cubic matrix equals `cubicDet A`. -/
theorem det3DOptimized_three (A : TubalTensor.Tensor3 R 3 3 3) :
    det3DOptimized A = cubicDet A := by
  exact cubicDetRec_eq_cubicDet A

/-- Optimized algorithm `P 2` returns `0` for every non-cubic 3D matrix. -/
theorem det3DOptimized_of_not_cubic {m n p : ℕ} (A : TubalTensor.Tensor3 R m n p)
    (h : ¬ (m = n ∧ n = p)) : det3DOptimized A = 0 := by
  rcases m with _ | _ | _ | _ | m <;>
    rcases n with _ | _ | _ | _ | n <;>
    rcases p with _ | _ | _ | _ | p <;>
    first | exact (h ⟨rfl, rfl⟩).elim | rfl

/-- Optimized algorithm `P 2` returns `0` when the first dimension exceeds `3`. -/
theorem det3DOptimized_of_three_lt {m n p : ℕ} (A : TubalTensor.Tensor3 R m n p)
    (h : 3 < m) : det3DOptimized A = 0 := by
  rcases m with _ | _ | _ | _ | m
  · omega
  · omega
  · omega
  · omega
  · rfl

/-- Equivalence of Algorithms `P 1` and `P 2`: for every 3D matrix `A` of any dimensions
`m × n × p` over a commutative ring `R`, `det3DOptimized A = det3DDirect A`. -/
theorem det3DOptimized_eq_det3DDirect {m n p : ℕ} (A : TubalTensor.Tensor3 R m n p) :
    det3DOptimized A = det3DDirect A := by
  rcases m with _ | _ | _ | _ | m <;>
    rcases n with _ | _ | _ | _ | n <;>
    rcases p with _ | _ | _ | _ | p <;>
    try rfl
  · exact (det3DOptimized_two A).trans (det3DDirect_two A).symm
  · exact (det3DOptimized_three A).trans (det3DDirect_three A).symm

end AlgorithmsP1P2

end Papers.arxiv_2306_13336
