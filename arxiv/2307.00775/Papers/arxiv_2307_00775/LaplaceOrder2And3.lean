module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, Armend Salihu, "Laplace Method
   for calculate the Determinant of cubic-matrix of order 2 and order 3", arXiv:2307.00775 (v1),
   https://arxiv.org/abs/2307.00775, DOI: https://doi.org/10.55549/epstem.1566170. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00775.LaplaceGeneral

import Mathlib.Tactic.Ring

/-!
# Laplace Expansion Theorems for Order 2 and Order 3, and Algorithm P 1

Formalization of Section 4 (Subsections 4.1, 4.2, and 4.3) of Orgest Zaka and Armend Salihu,
*Laplace Method for calculate the Determinant of cubic-matrix of order 2 and order 3*,
`arXiv:2307.00775v1` (`math.GM`).

## Main declarations

* `Papers.arxiv_2307_00775.laplaceOrder2`: Theorem `\ref{LaplaceOrder2}` (repaired Laplace
  expansion across all three slice axes `L_1`, `L_2`, `L_3` for order-`2` cubic matrices).
* `Papers.arxiv_2307_00775.laplaceOrder2_L1_0`, `Papers.arxiv_2307_00775.laplaceOrder2_L1_1`,
  `Papers.arxiv_2307_00775.laplaceOrder2_L2_0`, `Papers.arxiv_2307_00775.laplaceOrder2_L2_1`,
  `Papers.arxiv_2307_00775.laplaceOrder2_L3_0`, `Papers.arxiv_2307_00775.laplaceOrder2_L3_1`:
  the six explicit 4-term slice expansions of Theorem `\ref{LaplaceOrder2}` (Equations (3)–(8)).
* `Papers.arxiv_2307_00775.laplaceOrder3`, `Papers.arxiv_2307_00775.laplaceOrder3_L1_explicit`,
  `Papers.arxiv_2307_00775.laplaceOrder3_L2_explicit`,
  `Papers.arxiv_2307_00775.laplaceOrder3_L3_explicit`: Theorem `\ref{LaplaceOrder3}` and its
  explicit 9-term `2 × 2 × 2`-minor expansions along every horizontal layer, vertical page, and
  vertical layer.
* `Papers.arxiv_2307_00775.laplaceExpansionThm_order2_and_order3`: Theorem
  `\ref{LaplaceExpansionThm}` combining order-`2` and order-`3` Laplace expansions.
* `Papers.arxiv_2307_00775.ExpansionAxis`, `Papers.arxiv_2307_00775.det3DLaplace`,
  `Papers.arxiv_2307_00775.det3DLaplaceBounded`,
  `Papers.arxiv_2307_00775.det3DLaplace_eq_cubicDet`,
  `Papers.arxiv_2307_00775.det3DLaplaceLiteralP1`: recursive Laplace determinant algorithm
  (Algorithm P 1, Section 4.3), proof of exact agreement with `cubicDet`, and characterization of
  the literal P 1 sign factor at slice index `2`.

## Source correspondence

* Section 4.1, Theorem `\ref{LaplaceOrder2}`: `laplaceOrder2`, `laplaceOrder2_L1_0`,
  `laplaceOrder2_L1_1`, `laplaceOrder2_L2_0`, `laplaceOrder2_L2_1`, `laplaceOrder2_L3_0`,
  `laplaceOrder2_L3_1`, `laplaceOrder2_unadjusted_cofactor_L1`.
* Section 4.2, Theorem `\ref{LaplaceOrder3}`: `laplaceOrder3`, `laplaceOrder3_L1_explicit`,
  `laplaceOrder3_L2_explicit`, `laplaceOrder3_L3_explicit`,
  `laplaceOrder3_unadjusted_cofactor_L1`.
* Section 4.2, Theorem `\ref{LaplaceExpansionThm}`: `laplaceExpansionThm_order2_and_order3`.
* Section 4.3, Algorithm P 1: `ExpansionAxis`, `det3DLaplace`, `det3DLaplaceBounded`,
  `det3DLaplace_eq_cubicDet`, `det3DLaplaceBounded_eq_cubicDet_two`,
  `det3DLaplaceBounded_eq_cubicDet_three`, `det3DLaplaceLiteralP1Horizontal`,
  `det3DLaplaceLiteralP1Horizontal_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2307_00775

open Finset

/-! ### 1. Order-2 Laplace Expansion -/

section Order2

variable {R : Type*} [CommRing R]

/-- **Theorem `\ref{LaplaceOrder2}` (repaired Laplace expansion for order 2)**: for every
order-`2` cubic matrix `A` over a commutative ring `R`, `cubicDet A` is invariant under Laplace
expansion along any horizontal layer (`L_1`), any vertical page (`L_2`), and any vertical layer
(`L_3`) using `laplaceCofactor`. -/
theorem laplaceOrder2 (A : CubicMatrix 2 R) :
    (∀ i : Fin 2, cubicDet A = ∑ j : Fin 2, ∑ k : Fin 2, A i j k * laplaceCofactor A i j k) ∧
    (∀ j : Fin 2, cubicDet A = ∑ i : Fin 2, ∑ k : Fin 2, A i j k * laplaceCofactor A i j k) ∧
    (∀ k : Fin 2, cubicDet A = ∑ i : Fin 2, ∑ j : Fin 2, A i j k * laplaceCofactor A i j k) :=
  ⟨fun i ↦ cubicDet_eq_sum_horizontalLayer A i,
   fun j ↦ cubicDet_eq_sum_verticalPage A j,
   fun k ↦ cubicDet_eq_sum_verticalLayer A k⟩

/-- Explicit 4-term expansion of `cubicDet A` along the first horizontal layer (`i = 0`, 1-based
`i = 1`), matching Equation (3) of the proof of Theorem `\ref{LaplaceOrder2}`. -/
theorem laplaceOrder2_L1_0 (A : CubicMatrix 2 R) :
    cubicDet A = A 0 0 0 * A 1 1 1 - A 0 1 0 * A 1 0 1 - A 0 0 1 * A 1 1 0 + A 0 1 1 * A 1 0 0 := by
  rw [cubicDet_two_eq, cubicDet2_def]
  ring

/-- Explicit 4-term expansion of `cubicDet A` along the second horizontal layer (`i = 1`, 1-based
`i = 2`), matching Equation (4) of the proof of Theorem `\ref{LaplaceOrder2}`. -/
theorem laplaceOrder2_L1_1 (A : CubicMatrix 2 R) :
    cubicDet A = A 1 0 0 * A 0 1 1 - A 1 1 0 * A 0 0 1 - A 1 0 1 * A 0 1 0 + A 1 1 1 * A 0 0 0 := by
  rw [cubicDet_two_eq, cubicDet2_def]
  ring

/-- Explicit 4-term expansion of `cubicDet A` along the first vertical page (`j = 0`, 1-based
`j = 1`), repairing the `- a_{212} a_{121}` sign in Equation (5) of Theorem
`\ref{LaplaceOrder2}`. -/
theorem laplaceOrder2_L2_0 (A : CubicMatrix 2 R) :
    cubicDet A = A 0 0 0 * A 1 1 1 + A 1 0 0 * A 0 1 1 - A 0 0 1 * A 1 1 0 - A 1 0 1 * A 0 1 0 := by
  rw [cubicDet_two_eq, cubicDet2_def]
  ring

/-- Explicit 4-term expansion of `cubicDet A` along the second vertical page (`j = 1`, 1-based
`j = 2`), matching Equation (6) of the proof of Theorem `\ref{LaplaceOrder2}`. -/
theorem laplaceOrder2_L2_1 (A : CubicMatrix 2 R) :
    cubicDet A =
      -A 0 1 0 * A 1 0 1 - A 1 1 0 * A 0 0 1 + A 0 1 1 * A 1 0 0 + A 1 1 1 * A 0 0 0 := by
  rw [cubicDet_two_eq, cubicDet2_def]
  ring

/-- Explicit 4-term expansion of `cubicDet A` along the first vertical layer (`k = 0`, 1-based
`k = 1`), matching Equation (7) of the proof of Theorem `\ref{LaplaceOrder2}`. -/
theorem laplaceOrder2_L3_0 (A : CubicMatrix 2 R) :
    cubicDet A = A 0 0 0 * A 1 1 1 - A 0 1 0 * A 1 0 1 + A 1 0 0 * A 0 1 1 - A 1 1 0 * A 0 0 1 := by
  rw [cubicDet_two_eq, cubicDet2_def]
  ring

/-- Explicit 4-term expansion of `cubicDet A` along the second vertical layer (`k = 1`, 1-based
`k = 2`), repairing the `a_{122} a_{211}` minor index in Equation (8) of Theorem
`\ref{LaplaceOrder2}`. -/
theorem laplaceOrder2_L3_1 (A : CubicMatrix 2 R) :
    cubicDet A =
      -A 0 0 1 * A 1 1 0 + A 0 1 1 * A 1 0 0 - A 1 0 1 * A 0 1 0 + A 1 1 1 * A 0 0 0 := by
  rw [cubicDet_two_eq, cubicDet2_def]
  ring

/-- Exact evaluation of Definition 5's unadjusted `cofactor` sum along horizontal layers `i = 0`
and `i = 1` for order-`2` cubic matrices: layer `i = 0` yields `-cubicDet A`, while layer `i = 1`
yields `cubicDet A`. -/
theorem laplaceOrder2_unadjusted_cofactor_L1 (A : CubicMatrix 2 R) :
    (∑ j : Fin 2, ∑ k : Fin 2, A 0 j k * cofactor A 0 j k = -cubicDet A) ∧
    (∑ j : Fin 2, ∑ k : Fin 2, A 1 j k * cofactor A 1 j k = cubicDet A) := by
  constructor
  · rw [sum_horizontalLayer_mul_cofactor]
    simp
  · rw [sum_horizontalLayer_mul_cofactor]
    simp

end Order2

/-! ### 2. Order-3 Laplace Expansion and Combined Theorem -/

section Order3

variable {R : Type*} [CommRing R]

/-- **Theorem `\ref{LaplaceOrder3}` (repaired Laplace expansion for order 3)**: for every
order-`3` cubic matrix `A` over a commutative ring `R`, `cubicDet A` is invariant under Laplace
expansion along any horizontal layer (`L_1`), any vertical page (`L_2`), and any vertical layer
(`L_3`) using `laplaceCofactor`. -/
theorem laplaceOrder3 (A : CubicMatrix 3 R) :
    (∀ i : Fin 3, cubicDet A = ∑ j : Fin 3, ∑ k : Fin 3, A i j k * laplaceCofactor A i j k) ∧
    (∀ j : Fin 3, cubicDet A = ∑ i : Fin 3, ∑ k : Fin 3, A i j k * laplaceCofactor A i j k) ∧
    (∀ k : Fin 3, cubicDet A = ∑ i : Fin 3, ∑ j : Fin 3, A i j k * laplaceCofactor A i j k) :=
  ⟨fun i ↦ cubicDet_eq_sum_horizontalLayer A i,
   fun j ↦ cubicDet_eq_sum_verticalPage A j,
   fun k ↦ cubicDet_eq_sum_verticalLayer A k⟩

/-- Explicit 9-term expansion of `cubicDet A` along horizontal layer `i : Fin 3` in terms of its
`2 × 2 × 2` minors `minor A i j k`. -/
theorem laplaceOrder3_L1_explicit (A : CubicMatrix 3 R) (i : Fin 3) :
    cubicDet A =
      A i 0 0 * minor A i 0 0 - A i 1 0 * minor A i 1 0 + A i 2 0 * minor A i 2 0
      - A i 0 1 * minor A i 0 1 + A i 1 1 * minor A i 1 1 - A i 2 1 * minor A i 2 1
      + A i 0 2 * minor A i 0 2 - A i 1 2 * minor A i 1 2 + A i 2 2 * minor A i 2 2 := by
  rw [cubicDet_eq_sum_horizontalMinor A i]
  simp only [Nat.reduceAdd, Fin.sum_univ_three]
  norm_num
  ring

/-- Explicit 9-term expansion of `cubicDet A` along vertical page `j : Fin 3` in terms of its
`2 × 2 × 2` minors `minor A i j k`. -/
theorem laplaceOrder3_L2_explicit (A : CubicMatrix 3 R) (j : Fin 3) :
    cubicDet A =
      (-1 : R) ^ j.val *
        (A 0 j 0 * minor A 0 j 0 + A 1 j 0 * minor A 1 j 0 + A 2 j 0 * minor A 2 j 0
        - A 0 j 1 * minor A 0 j 1 - A 1 j 1 * minor A 1 j 1 - A 2 j 1 * minor A 2 j 1
        + A 0 j 2 * minor A 0 j 2 + A 1 j 2 * minor A 1 j 2 + A 2 j 2 * minor A 2 j 2) := by
  rw [cubicDet_eq_sum_verticalPageMinor A j]
  simp only [Nat.reduceAdd, Fin.sum_univ_three, pow_add]
  norm_num
  ring

/-- Explicit 9-term expansion of `cubicDet A` along vertical layer `k : Fin 3` in terms of its
`2 × 2 × 2` minors `minor A i j k`. -/
theorem laplaceOrder3_L3_explicit (A : CubicMatrix 3 R) (k : Fin 3) :
    cubicDet A =
      (-1 : R) ^ k.val *
        (A 0 0 k * minor A 0 0 k - A 0 1 k * minor A 0 1 k + A 0 2 k * minor A 0 2 k
        + A 1 0 k * minor A 1 0 k - A 1 1 k * minor A 1 1 k + A 1 2 k * minor A 1 2 k
        + A 2 0 k * minor A 2 0 k - A 2 1 k * minor A 2 1 k + A 2 2 k * minor A 2 2 k) := by
  rw [cubicDet_eq_sum_verticalLayerMinor A k]
  simp only [Nat.reduceAdd, Fin.sum_univ_three, pow_add]
  norm_num
  ring

/-- Exact evaluation of Definition 5's unadjusted `cofactor` sum along horizontal layers `i = 0`,
`i = 1`, and `i = 2` for order-`3` cubic matrices: layers `0` and `2` yield `-cubicDet A`, while
layer `1` yields `cubicDet A`. -/
theorem laplaceOrder3_unadjusted_cofactor_L1 (A : CubicMatrix 3 R) :
    (∑ j : Fin 3, ∑ k : Fin 3, A 0 j k * cofactor A 0 j k = -cubicDet A) ∧
    (∑ j : Fin 3, ∑ k : Fin 3, A 1 j k * cofactor A 1 j k = cubicDet A) ∧
    (∑ j : Fin 3, ∑ k : Fin 3, A 2 j k * cofactor A 2 j k = -cubicDet A) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_horizontalLayer_mul_cofactor]; simp
  · rw [sum_horizontalLayer_mul_cofactor]; simp
  · rw [sum_horizontalLayer_mul_cofactor]; simp [pow_succ]

/-- **Theorem `\ref{LaplaceExpansionThm}`**: the repaired Laplace expansion holds for cubic
matrices of order `2` and order `3` across all three expansion families. -/
theorem laplaceExpansionThm_order2_and_order3 :
    (∀ (A : CubicMatrix 2 R),
      (∀ i : Fin 2, cubicDet A = ∑ j : Fin 2, ∑ k : Fin 2, A i j k * laplaceCofactor A i j k) ∧
      (∀ j : Fin 2, cubicDet A = ∑ i : Fin 2, ∑ k : Fin 2, A i j k * laplaceCofactor A i j k) ∧
      (∀ k : Fin 2, cubicDet A = ∑ i : Fin 2, ∑ j : Fin 2, A i j k * laplaceCofactor A i j k)) ∧
    (∀ (A : CubicMatrix 3 R),
      (∀ i : Fin 3, cubicDet A = ∑ j : Fin 3, ∑ k : Fin 3, A i j k * laplaceCofactor A i j k) ∧
      (∀ j : Fin 3, cubicDet A = ∑ i : Fin 3, ∑ k : Fin 3, A i j k * laplaceCofactor A i j k) ∧
      (∀ k : Fin 3, cubicDet A = ∑ i : Fin 3, ∑ j : Fin 3, A i j k * laplaceCofactor A i j k)) :=
  ⟨laplaceOrder2, laplaceOrder3⟩

end Order3

/-! ### 3. Recursive Laplace Algorithm (Section 4.3, Algorithm P 1) -/

section AlgorithmP1

/-- Slice family selected in Step 6 of Algorithm P 1 (`horizontalLayer`, `verticalPage`, or
`verticalLayer`). -/
inductive ExpansionAxis
  | horizontalLayer
  | verticalPage
  | verticalLayer
  deriving DecidableEq, Repr

variable {R : Type*} [CommRing R]

/-- Recursive Laplace determinant algorithm (`det_3DLaplace`, Steps 4–8 of Algorithm P 1)
repaired with the true Laplace sign `(-1)^(j + k)`, parameterized by an expansion axis and a
slice-index schedule `sched : Fin n → ℕ`. -/
def det3DLaplace : ∀ {n : ℕ}, ExpansionAxis → (Fin n → ℕ) → CubicMatrix n R → R
  | 0, _, _, _ => 1
  | 1, _, _, A => A 0 0 0
  | m + 2, axis, sched, A =>
    let s : Fin (m + 2) := Fin.ofNat (m + 2) (sched 0)
    let subSched : Fin (m + 1) → ℕ := fun r ↦ sched r.succ
    match axis with
    | .horizontalLayer =>
      ∑ j : Fin (m + 2), ∑ k : Fin (m + 2),
        (-1 : R) ^ (j.val + k.val) * A s j k * det3DLaplace axis subSched (submatrix3D A s j k)
    | .verticalPage =>
      ∑ i : Fin (m + 2), ∑ k : Fin (m + 2),
        (-1 : R) ^ (s.val + k.val) * A i s k * det3DLaplace axis subSched (submatrix3D A i s k)
    | .verticalLayer =>
      ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        (-1 : R) ^ (j.val + s.val) * A i j s * det3DLaplace axis subSched (submatrix3D A i j s)

/-- Bounded-order wrapper modeling Steps 1–8 of Algorithm P 1: returns `0` when `n = 0` or `n > 3`
and runs `det3DLaplace` for orders `1 ≤ n ≤ 3`. -/
def det3DLaplaceBounded {n : ℕ} (axis : ExpansionAxis) (sched : Fin n → ℕ)
    (A : CubicMatrix n R) : R :=
  if 1 ≤ n ∧ n ≤ 3 then det3DLaplace axis sched A else 0

/-- Correctness of the repaired recursive Laplace algorithm `det3DLaplace` for every order `n`,
every axis choice, and every slice-index schedule. -/
theorem det3DLaplace_eq_cubicDet :
    ∀ {n : ℕ} (axis : ExpansionAxis) (sched : Fin n → ℕ) (A : CubicMatrix n R),
      det3DLaplace axis sched A = cubicDet A
  | 0, _, _, A => (cubicDet_zero A).symm
  | 1, _, _, A => (cubicDet_one A).symm
  | m + 2, axis, sched, A => by
    let s : Fin (m + 2) := Fin.ofNat (m + 2) (sched 0)
    let subSched : Fin (m + 1) → ℕ := fun r ↦ sched r.succ
    cases axis
    · simp only [det3DLaplace]
      rw [cubicDet_eq_sum_horizontalMinor A s]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [det3DLaplace_eq_cubicDet .horizontalLayer subSched (submatrix3D A s j k)]
      rfl
    · simp only [det3DLaplace]
      rw [cubicDet_eq_sum_verticalPageMinor A s]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [det3DLaplace_eq_cubicDet .verticalPage subSched (submatrix3D A i s k)]
      rfl
    · simp only [det3DLaplace]
      rw [cubicDet_eq_sum_verticalLayerMinor A s]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [det3DLaplace_eq_cubicDet .verticalLayer subSched (submatrix3D A i j s)]
      rfl

/-- `det3DLaplaceBounded` computes `cubicDet A` on order-`2` cubic matrices. -/
theorem det3DLaplaceBounded_eq_cubicDet_two (axis : ExpansionAxis) (sched : Fin 2 → ℕ)
    (A : CubicMatrix 2 R) :
    det3DLaplaceBounded axis sched A = cubicDet A := by
  simp [det3DLaplaceBounded, det3DLaplace_eq_cubicDet]

/-- `det3DLaplaceBounded` computes `cubicDet A` on order-`3` cubic matrices. -/
theorem det3DLaplaceBounded_eq_cubicDet_three (axis : ExpansionAxis) (sched : Fin 3 → ℕ)
    (A : CubicMatrix 3 R) :
    det3DLaplaceBounded axis sched A = cubicDet A := by
  simp [det3DLaplaceBounded, det3DLaplace_eq_cubicDet]

/-- Literal horizontal-layer recurrence from Step 7 of Algorithm P 1 (`(-1)^(1 + x_1 + i + j)`
in 1-based indexing, i.e., `(-1)^((s.val + 1) + (j.val + 1) + (k.val + 1) + 1)` in 0-based
indexing). -/
def det3DLaplaceLiteralP1Horizontal {n : ℕ} (s : Fin (n + 1)) (A : CubicMatrix (n + 1) R) : R :=
  ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
    (-1 : R) ^ ((s.val + 1) + (j.val + 1) + (k.val + 1) + 1) * A s j k * minor A s j k

/-- Exact evaluation of `det3DLaplaceLiteralP1Horizontal`: for any slice `s : Fin (n + 1)`, it
equals `(-1)^s.val * cubicDet A` (hence `cubicDet A` at `s = 0, 2` and `-cubicDet A` at
`s = 1`). -/
theorem det3DLaplaceLiteralP1Horizontal_eq {n : ℕ} (s : Fin (n + 1))
    (A : CubicMatrix (n + 1) R) :
    det3DLaplaceLiteralP1Horizontal s A = (-1 : R) ^ s.val * cubicDet A := by
  rw [cubicDet_eq_sum_horizontalMinor A s, mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : (s.val + 1) + (j.val + 1) + (k.val + 1) + 1 =
      s.val + (j.val + k.val) + 4 := by omega
  rw [hexp, pow_add, pow_add]
  norm_num
  ring

end AlgorithmP1

end Papers.arxiv_2307_00775
