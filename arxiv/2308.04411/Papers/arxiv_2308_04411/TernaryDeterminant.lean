module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Khurana, T. Y. Lam, "A New
   Determinantal Formula for Three Matrices", arXiv:2308.04411,
   https://arxiv.org/abs/2308.04411. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NoncommRing

/-!
# A Ternary Determinantal Formula for Three Matrices

This module formalizes Sections 1 and 2 of Dinesh Khurana and T. Y. Lam, *A New Determinantal
Formula for Three Matrices* (`arXiv:2308.04411`), proving the ternary determinantal identity
$\det(A + B - AXB) = \det(A + B - BXA)$ over any commutative ring together with Super Jacobson's
Lemma over arbitrary associative rings, both retrievals of Sylvester's Determinant Identity, the
trace comparison and cyclic determinant separation examples, the invertible-matrix identity,
matrix equivalence and $\mathrm{SL}$-equivalence of suspended ternary matrices, and the
non-equivalence example over $\mathbb{Z}[X]$.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2308_04411`.

- `ring_isUnit_add_sub_mul_mul_comm`: Super Jacobson's Lemma over any associative ring `R`,
  `IsUnit (a + b - a * x * b) ↔ IsUnit (a + b - b * x * a)`.
- `fromBlocks_ternary_mul_lower`, `fromBlocks_ternary_mul_upper_left`,
  `fromBlocks_ternary_mul_upper_right`: the three $2 \times 2$ block matrix identities
  underlying the block-elimination proof over any associative ring.
- `det_add_sub_mul_mul_comm`: for any square matrices `A, B, X` over a commutative ring `S`,
  `(A + B - A * X * B).det = (A + B - B * X * A).det`.
- `isUnit_add_sub_mul_mul_comm`: the $\mathrm{GL}_n(S)$ invertibility equivalence deduced
  from the ternary determinantal formula.
- `det_one_sub_mul_comm_of_ternary_one`, `det_one_sub_mul_comm_of_ternary_add`:
  both derivations of Sylvester's Determinant Identity from `det_add_sub_mul_mul_comm`.
- `trace_add_sub_mul_mul_ne_of_single`, `exists_trace_add_sub_mul_mul_ne`:
  matrix-unit counterexamples showing that determinant cannot be replaced by trace for $n \ge 2$.
- `trace_add_sub_mul_mul_cyclic`: cyclic trace invariance of
  $A + B - AXB$, $A + B - XBA$, and $A + B - BAX$.
- `cyclicDetWitnessA`, `cyclicDetWitnessB`, `cyclicDetWitnessX`,
  `det_cyclicDetWitness_axb`, `det_cyclicDetWitness_xba`,
  `det_cyclicDetWitness_bax`, `det_cyclicDetWitness_pairwise_ne`,
  `exists_det_add_sub_mul_mul_cyclic_ne`: $2 \times 2$ matrices demonstrating that the three
  cyclic matrices can have pairwise distinct determinants.
- `inv_mul_add_sub_mul_mul_inv_eq`, `inv_mul_add_sub_mul_mul_comm_inv_eq`,
  `inv_mul_ternary_inv_eq_comm`: the invertible-case identity
  $A^{-1}(A + B - AXB)B^{-1} = B^{-1} + A^{-1} - X = B^{-1}(A + B - BXA)A^{-1}$.
- `IsEquivalent`, `IsSLEquivalent`: matrix equivalence via $\mathrm{GL}_m(S)$ and
  $\mathrm{SL}$-equivalence via $\mathrm{SL}_m(S)$, with equivalence-relation and determinant API.
- `isSLEquivalent_fromBlocks_ternary`: $\mathrm{SL}$-equivalence of the suspended matrices
  $\mathrm{diag}(A + B - AXB, I_n)$ and $\mathrm{diag}(A + B - BXA, I_n)$.
- `isEquivalent_add_sub_mul_mul_comm_of_gl`: equivalence of $A + B - AXB$ and
  $A + B - BXA$ when $A, B \in \mathrm{GL}_n(S)$.
- `nonEquivWitnessA`, `nonEquivWitnessB`, `not_isEquivalent_nonEquivWitness`:
  explicit $2 \times 2$ matrices over $\mathbb{Z}[X]$ for which $A + B - AB$ and $A + B - BA$ are
  not equivalent in $\mathbb{M}_2(\mathbb{Z}[X])$.

## Source correspondence

- Section 1, eq. (1.1) and lines 84–88: `det_add_sub_mul_mul_comm`,
  `det_one_sub_mul_comm_of_ternary_one`, `det_one_sub_mul_comm_of_ternary_add`.
- Section 2, Super Jacobson's Lemma (lines 127–130): `ring_isUnit_add_sub_mul_mul_comm`.
- Section 2, Theorem 2.1, eqs. (2.2)–(2.7) (lines 149–222): `fromBlocks_ternary_mul_lower`,
  `fromBlocks_ternary_mul_upper_left`, `fromBlocks_ternary_mul_upper_right`,
  `det_add_sub_mul_mul_comm`, `isUnit_add_sub_mul_mul_comm`,
  `trace_add_sub_mul_mul_ne_of_single`, `exists_trace_add_sub_mul_mul_ne`,
  `trace_add_sub_mul_mul_cyclic`, `det_cyclicDetWitness_axb`,
  `det_cyclicDetWitness_xba`, `det_cyclicDetWitness_bax`,
  `det_cyclicDetWitness_pairwise_ne`, `exists_det_add_sub_mul_mul_cyclic_ne`.
- Section 2, eq. (2.8) (lines 234–243): `inv_mul_add_sub_mul_mul_inv_eq`,
  `inv_mul_add_sub_mul_mul_comm_inv_eq`, `inv_mul_ternary_inv_eq_comm`.
- Section 2, equivalence and $\mathrm{SL}$-equivalence remarks (lines 246–266):
  `IsEquivalent`, `IsSLEquivalent`, `isSLEquivalent_fromBlocks_ternary`,
  `isEquivalent_add_sub_mul_mul_comm_of_gl`, `nonEquivWitness_add_sub_mul_mul_eq`,
  `nonEquivWitness_add_sub_mul_mul_comm_eq`, `not_isEquivalent_nonEquivWitness`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04411

open Matrix

private lemma isUnit_add_sub_mul_mul_of_isUnit {R : Type*} [Ring R] (a b x : R)
    (h : IsUnit (a + b - a * x * b)) : IsUnit (a + b - b * x * a) := by
  obtain ⟨u, hu⟩ := h
  have hL : (a + b - b * x * a) * (1 - x * b) = (1 - b * x) * (u : R) := by
    rw [hu]
    noncomm_ring
  have hR : (1 - a * x) * (a + b - b * x * a) = (u : R) * (1 - x * a) := by
    rw [hu]
    noncomm_ring
  refine ⟨⟨a + b - b * x * a, x + (1 - x * b) * ↑u⁻¹ * (1 - a * x), ?_, ?_⟩, rfl⟩
  · calc (a + b - b * x * a) * (x + (1 - x * b) * ↑u⁻¹ * (1 - a * x))
        = (a + b - b * x * a) * x +
            ((a + b - b * x * a) * (1 - x * b)) * ↑u⁻¹ * (1 - a * x) := by noncomm_ring
      _ = (a + b - b * x * a) * x + ((1 - b * x) * ((u : R) * ↑u⁻¹)) * (1 - a * x) := by
            rw [hL]
            noncomm_ring
      _ = (a + b - b * x * a) * x + (1 - b * x) * (1 - a * x) := by
            rw [Units.mul_inv, mul_one]
      _ = 1 := by noncomm_ring
  · calc (x + (1 - x * b) * ↑u⁻¹ * (1 - a * x)) * (a + b - b * x * a)
        = x * (a + b - b * x * a) +
            (1 - x * b) * ↑u⁻¹ * ((1 - a * x) * (a + b - b * x * a)) := by noncomm_ring
      _ = x * (a + b - b * x * a) + (1 - x * b) * ((↑u⁻¹ * (u : R)) * (1 - x * a)) := by
            rw [hR]
            noncomm_ring
      _ = x * (a + b - b * x * a) + (1 - x * b) * (1 - x * a) := by
            rw [Units.inv_mul, one_mul]
      _ = 1 := by noncomm_ring

/-- Super Jacobson's Lemma: for any three elements `a, b, x` in an associative ring `R`,
`a + b - a * x * b` is a unit if and only if `a + b - b * x * a` is a unit. -/
theorem ring_isUnit_add_sub_mul_mul_comm {R : Type*} [Ring R] (a b x : R) :
    IsUnit (a + b - a * x * b) ↔ IsUnit (a + b - b * x * a) :=
  ⟨isUnit_add_sub_mul_mul_of_isUnit a b x, fun h ↦ by
    simpa only [add_comm] using
      isUnit_add_sub_mul_mul_of_isUnit b a x (by simpa only [add_comm] using h)⟩

open scoped Polynomial

section BlockIdentities

variable {n S : Type*} [Fintype n] [DecidableEq n] [Ring S]

/-- Lower block-triangular column transformation identity relating `fromBlocks 1 (-B) (1 - A * X) A`
to `fromBlocks (1 - B * X) (-B) 1 A` over any associative ring. -/
theorem fromBlocks_ternary_mul_lower (A B X : Matrix n n S) :
    fromBlocks 1 (-B) (1 - A * X) A * fromBlocks 1 0 X 1 =
      fromBlocks (1 - B * X) (-B) 1 A := by
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.neg_mul,
    zero_add, sub_add_cancel]
  congr 1
  exact (sub_eq_add_neg 1 (B * X)).symm

/-- Upper block-triangular column transformation reducing `fromBlocks 1 (-B) (1 - A * X) A`
to a lower block-triangular matrix with lower-right block `A + B - A * X * B`. -/
theorem fromBlocks_ternary_mul_upper_left (A B X : Matrix n n S) :
    fromBlocks 1 (-B) (1 - A * X) A * fromBlocks 1 B 0 1 =
      fromBlocks 1 0 (1 - A * X) (A + B - A * X * B) := by
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    add_zero, add_neg_cancel, Matrix.sub_mul]
  congr 1
  abel

/-- Upper block-triangular column transformation reducing `fromBlocks (1 - B * X) (-B) 1 A`
to an anti-triangular block matrix with upper-right block `-A - B + B * X * A`. -/
theorem fromBlocks_ternary_mul_upper_right (A B X : Matrix n n S) :
    fromBlocks (1 - B * X) (-B) 1 A * fromBlocks 1 (-A) 0 1 =
      fromBlocks (1 - B * X) (-A - B + B * X * A) 1 0 := by
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.mul_neg, add_zero, neg_add_cancel, Matrix.sub_mul]
  congr 1
  abel

end BlockIdentities

section TernaryDeterminant

variable {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]

private lemma fromBlocks_zero_one_neg_one_zero_eq :
    fromBlocks (0 : Matrix n n S) (1 : Matrix n n S) (-1 : Matrix n n S) (0 : Matrix n n S) =
      fromBlocks 1 1 0 1 * fromBlocks 1 0 (-1) 1 * fromBlocks 1 1 0 1 := by
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    Matrix.mul_neg, add_zero, zero_add, add_neg_cancel, neg_add_cancel]

private lemma det_fromBlocks_zero_one_neg_one_zero :
    (fromBlocks (0 : Matrix n n S) (1 : Matrix n n S) (-1 : Matrix n n S)
      (0 : Matrix n n S)).det = 1 := by
  rw [fromBlocks_zero_one_neg_one_zero_eq, det_mul, det_mul, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₁₂, det_one, mul_one, mul_one, mul_one]

private lemma fromBlocks_zero_neg_one_one_zero_eq :
    fromBlocks (0 : Matrix n n S) (-1 : Matrix n n S) (1 : Matrix n n S) (0 : Matrix n n S) =
      fromBlocks 1 (-1) 0 1 * fromBlocks 1 0 1 1 * fromBlocks 1 (-1) 0 1 := by
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    Matrix.mul_neg, neg_zero, add_zero, zero_add, add_neg_cancel, neg_add_cancel]

private lemma det_fromBlocks_zero_neg_one_one_zero :
    (fromBlocks (0 : Matrix n n S) (-1 : Matrix n n S) (1 : Matrix n n S)
      (0 : Matrix n n S)).det = 1 := by
  rw [fromBlocks_zero_neg_one_one_zero_eq, det_mul, det_mul, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₁₂, det_one, mul_one, mul_one, mul_one]

private lemma fromBlocks_swap_mul_upper_right (A B X : Matrix n n S) :
    fromBlocks (0 : Matrix n n S) (1 : Matrix n n S) (-1) 0 *
      fromBlocks (1 - B * X) (-A - B + B * X * A) 1 0 =
      fromBlocks 1 0 (-(1 - B * X)) (A + B - B * X * A) := by
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.neg_mul, zero_add, add_zero]
  congr 1
  abel

/-- Ternary determinantal formula: for any three square matrices `A, B, X` over a commutative
ring `S`, `(A + B - A * X * B).det = (A + B - B * X * A).det`. -/
theorem det_add_sub_mul_mul_comm (A B X : Matrix n n S) :
    (A + B - A * X * B).det = (A + B - B * X * A).det := by
  have h1 : (fromBlocks 1 (-B) (1 - A * X) A).det = (A + B - A * X * B).det := by
    have hmul := congrArg Matrix.det (fromBlocks_ternary_mul_upper_left A B X)
    rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, mul_one,
      one_mul] at hmul
    exact hmul
  have h2 : (fromBlocks 1 (-B) (1 - A * X) A).det =
      (fromBlocks (1 - B * X) (-B) 1 A).det := by
    have hmul := congrArg Matrix.det (fromBlocks_ternary_mul_lower A B X)
    rw [det_mul, det_fromBlocks_zero₁₂, det_one, mul_one, mul_one] at hmul
    exact hmul
  have h3 : (fromBlocks (1 - B * X) (-B) 1 A).det =
      (fromBlocks (1 - B * X) (-A - B + B * X * A) 1 0).det := by
    have hmul := congrArg Matrix.det (fromBlocks_ternary_mul_upper_right A B X)
    rw [det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, mul_one] at hmul
    exact hmul
  have h4 : (fromBlocks (1 - B * X) (-A - B + B * X * A) 1 0).det =
      (A + B - B * X * A).det := by
    have hmul := congrArg Matrix.det (fromBlocks_swap_mul_upper_right A B X)
    rw [det_mul, det_fromBlocks_zero_one_neg_one_zero, one_mul, det_fromBlocks_zero₁₂,
      det_one, one_mul] at hmul
    exact hmul
  exact h1.symm.trans (h2.trans (h3.trans h4))

/-- Over a commutative ring `S`, `A + B - A * X * B` is invertible in `Matrix n n S` if and only
if `A + B - B * X * A` is invertible, deduced from `det_add_sub_mul_mul_comm` and
`Matrix.isUnit_iff_isUnit_det` (see `ring_isUnit_add_sub_mul_mul_comm` over arbitrary rings). -/
theorem isUnit_add_sub_mul_mul_comm (A B X : Matrix n n S) :
    IsUnit (A + B - A * X * B) ↔ IsUnit (A + B - B * X * A) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_add_sub_mul_mul_comm]

/-- Retrieval of Sylvester's Determinant Identity `(1 - A * B).det = (1 - B * A).det` from
`det_add_sub_mul_mul_comm` by setting `X = 1` and substituting `1 - A` and `1 - B`. -/
theorem det_one_sub_mul_comm_of_ternary_one (A B : Matrix n n S) :
    (1 - A * B).det = (1 - B * A).det := by
  have h := det_add_sub_mul_mul_comm (1 - A) (1 - B) 1
  have hL : (1 - A) + (1 - B) - (1 - A) * 1 * (1 - B) = 1 - A * B := by
    simp only [Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
    abel
  have hR : (1 - A) + (1 - B) - (1 - B) * 1 * (1 - A) = 1 - B * A := by
    simp only [Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
    abel
  rw [hL, hR] at h
  exact h

/-- Second retrieval of Sylvester's Determinant Identity `(1 - A * B).det = (1 - B * A).det` from
`det_add_sub_mul_mul_comm` by setting `B ↦ 1` and `X ↦ 1 + B`. -/
theorem det_one_sub_mul_comm_of_ternary_add (A B : Matrix n n S) :
    (1 - A * B).det = (1 - B * A).det := by
  have h := det_add_sub_mul_mul_comm A 1 (1 + B)
  have hL : A + 1 - A * (1 + B) * 1 = 1 - A * B := by
    simp only [Matrix.mul_one, Matrix.mul_add]
    abel
  have hR : A + 1 - 1 * (1 + B) * A = 1 - B * A := by
    simp only [Matrix.one_mul, Matrix.add_mul]
    abel
  rw [hL, hR] at h
  exact h

end TernaryDeterminant

section TraceComparison

/-- Matrix-unit witness showing that `trace (A + B - A * X * B)` need not equal
`trace (A + B - B * X * A)` whenever there are two distinct indices `i₀ ≠ i₁` and a nonzero
scalar `s` in an associative ring `S`. -/
theorem trace_add_sub_mul_mul_ne_of_single {ι S : Type*} [Fintype ι] [DecidableEq ι] [Ring S]
    {i₀ i₁ : ι} (h : i₀ ≠ i₁) {s : S} (hs : s ≠ 0) :
    (single i₀ i₀ (1 : S) + single i₁ i₀ s -
      single i₀ i₀ 1 * single i₀ i₁ 1 * single i₁ i₀ s).trace ≠
    (single i₀ i₀ (1 : S) + single i₁ i₀ s -
      single i₁ i₀ s * single i₀ i₁ 1 * single i₀ i₀ 1).trace := by
  have h1 : single i₀ i₀ (1 : S) * single i₀ i₁ 1 * single i₁ i₀ s = single i₀ i₀ s := by
    simp only [single_mul_single_same, one_mul]
  have h2 : single i₁ i₀ s * single i₀ i₁ 1 * single i₀ i₀ (1 : S) = 0 := by
    rw [Matrix.mul_assoc, single_mul_single_of_ne (h := h.symm), Matrix.mul_zero]
  rw [h1, h2, trace_sub, trace_sub, trace_single_eq_same, trace_zero, sub_zero]
  intro heq
  exact hs (sub_eq_self.mp heq)

/-- Over any nontrivial associative ring `S` and any dimension `n ≥ 2`, there exist matrices
`A, B, X` such that `(A + B - A * X * B).trace ≠ (A + B - B * X * A).trace`. -/
theorem exists_trace_add_sub_mul_mul_ne {S : Type*} [Ring S] [Nontrivial S]
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B X : Matrix (Fin n) (Fin n) S,
      (A + B - A * X * B).trace ≠ (A + B - B * X * A).trace := by
  refine ⟨single ⟨0, by omega⟩ ⟨0, by omega⟩ 1, single ⟨1, by omega⟩ ⟨0, by omega⟩ 1,
    single ⟨0, by omega⟩ ⟨1, by omega⟩ 1, ?_⟩
  exact trace_add_sub_mul_mul_ne_of_single (by simp [Fin.ext_iff]) one_ne_zero

/-- Cyclic trace invariance: for any square matrices `A, B, X` over a commutative ring `S`,
`A + B - A * X * B`, `A + B - X * B * A`, and `A + B - B * A * X` all have the same trace. -/
theorem trace_add_sub_mul_mul_cyclic {n S : Type*} [Fintype n] [CommRing S]
    (A B X : Matrix n n S) :
    (A + B - A * X * B).trace = (A + B - X * B * A).trace ∧
    (A + B - X * B * A).trace = (A + B - B * A * X).trace := by
  constructor
  · rw [trace_sub, trace_sub, trace_mul_cycle X B A]
  · rw [trace_sub, trace_sub, trace_mul_cycle B A X]

end TraceComparison

section CyclicDetWitness

/-- First `2 × 2` matrix witness `[[0, 1], [0, 0]]` separating the determinants of
`A + B - A * X * B`, `A + B - X * B * A`, and `A + B - B * A * X`. -/
def cyclicDetWitnessA (S : Type*) [Zero S] [One S] : Matrix (Fin 2) (Fin 2) S :=
  of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

lemma cyclicDetWitnessA_def (S : Type*) [Zero S] [One S] :
    cyclicDetWitnessA S = of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := rfl

@[simp, grind =]
lemma cyclicDetWitnessA_apply (S : Type*) [Zero S] [One S] (i j : Fin 2) :
    cyclicDetWitnessA S i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Second `2 × 2` matrix witness `[[0, 1], [1, 0]]` separating the determinants of
`A + B - A * X * B`, `A + B - X * B * A`, and `A + B - B * A * X`. -/
def cyclicDetWitnessB (S : Type*) [Zero S] [One S] : Matrix (Fin 2) (Fin 2) S :=
  of fun i j ↦ if i ≠ j then 1 else 0

lemma cyclicDetWitnessB_def (S : Type*) [Zero S] [One S] :
    cyclicDetWitnessB S = of fun i j ↦ if i ≠ j then 1 else 0 := rfl

@[simp, grind =]
lemma cyclicDetWitnessB_apply (S : Type*) [Zero S] [One S] (i j : Fin 2) :
    cyclicDetWitnessB S i j = if i ≠ j then 1 else 0 := rfl

/-- Third `2 × 2` matrix witness `[[0, x], [y, 1]]` separating the determinants of
`A + B - A * X * B`, `A + B - X * B * A`, and `A + B - B * A * X`. -/
def cyclicDetWitnessX {S : Type*} [Zero S] [One S] (x y : S) : Matrix (Fin 2) (Fin 2) S :=
  of fun i j ↦ if i = 0 then (if j = 1 then x else 0) else (if j = 0 then y else 1)

lemma cyclicDetWitnessX_def {S : Type*} [Zero S] [One S] (x y : S) :
    cyclicDetWitnessX x y =
      of fun i j ↦ if i = 0 then (if j = 1 then x else 0) else (if j = 0 then y else 1) := rfl

@[simp, grind =]
lemma cyclicDetWitnessX_apply {S : Type*} [Zero S] [One S] (x y : S) (i j : Fin 2) :
    cyclicDetWitnessX x y i j =
      if i = 0 then (if j = 1 then x else 0) else (if j = 0 then y else 1) := rfl

/-- Determinant computation for `A + B - A * X * B` on the `2 × 2` cyclic witness matrices. -/
theorem det_cyclicDetWitness_axb {S : Type*} [CommRing S] (x y : S) :
    (cyclicDetWitnessA S + cyclicDetWitnessB S -
      cyclicDetWitnessA S * cyclicDetWitnessX x y * cyclicDetWitnessB S).det = y - 2 := by
  rw [det_fin_two]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    cyclicDetWitnessA_apply, cyclicDetWitnessB_apply, cyclicDetWitnessX_apply]
  norm_num

/-- Determinant computation for `A + B - X * B * A` on the `2 × 2` cyclic witness matrices. -/
theorem det_cyclicDetWitness_xba {S : Type*} [CommRing S] (x y : S) :
    (cyclicDetWitnessA S + cyclicDetWitnessB S -
      cyclicDetWitnessX x y * cyclicDetWitnessB S * cyclicDetWitnessA S).det = x - 2 := by
  rw [det_fin_two]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    cyclicDetWitnessA_apply, cyclicDetWitnessB_apply, cyclicDetWitnessX_apply]
  norm_num

/-- Determinant computation for `A + B - B * A * X` on the `2 × 2` cyclic witness matrices. -/
theorem det_cyclicDetWitness_bax {S : Type*} [CommRing S] (x y : S) :
    (cyclicDetWitnessA S + cyclicDetWitnessB S -
      cyclicDetWitnessB S * cyclicDetWitnessA S * cyclicDetWitnessX x y).det = 2 * y - 2 := by
  rw [det_fin_two]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    cyclicDetWitnessA_apply, cyclicDetWitnessB_apply, cyclicDetWitnessX_apply]
  norm_num
  ring

/-- Whenever `x ≠ y`, `y ≠ 0`, and `x ≠ 2 * y` in a commutative ring `S`, the three cyclic
matrices built from `cyclicDetWitnessA`, `cyclicDetWitnessB`, and `cyclicDetWitnessX x y` have
pairwise distinct determinants. -/
theorem det_cyclicDetWitness_pairwise_ne {S : Type*} [CommRing S] {x y : S}
    (hxy : x ≠ y) (hy : y ≠ 0) (hx2y : x ≠ 2 * y) :
    let A := cyclicDetWitnessA S
    let B := cyclicDetWitnessB S
    let X := cyclicDetWitnessX x y
    (A + B - A * X * B).det ≠ (A + B - X * B * A).det ∧
    (A + B - X * B * A).det ≠ (A + B - B * A * X).det ∧
    (A + B - A * X * B).det ≠ (A + B - B * A * X).det := by
  dsimp only
  rw [det_cyclicDetWitness_axb, det_cyclicDetWitness_xba, det_cyclicDetWitness_bax]
  refine ⟨fun h ↦ hxy (sub_left_inj.mp h).symm, fun h ↦ hx2y (sub_left_inj.mp h), fun h ↦ ?_⟩
  apply hy
  have h1 : y = 2 * y := sub_left_inj.mp h
  have h2 : y - y = 2 * y - y := congrArg (· - y) h1
  simpa only [sub_self, two_mul, add_sub_cancel_right] using h2.symm

/-- Over `ℤ`, there exist `2 × 2` matrices `A, B, X` whose three cyclic trace-equivalent matrices
`A + B - A * X * B`, `A + B - X * B * A`, and `A + B - B * A * X` have pairwise distinct
determinants. -/
theorem exists_det_add_sub_mul_mul_cyclic_ne :
    ∃ A B X : Matrix (Fin 2) (Fin 2) ℤ,
      (A + B - A * X * B).det ≠ (A + B - X * B * A).det ∧
      (A + B - X * B * A).det ≠ (A + B - B * A * X).det ∧
      (A + B - A * X * B).det ≠ (A + B - B * A * X).det :=
  ⟨cyclicDetWitnessA ℤ, cyclicDetWitnessB ℤ, cyclicDetWitnessX 3 1,
    det_cyclicDetWitness_pairwise_ne (by decide) (by decide) (by decide)⟩

end CyclicDetWitness

section InvertibleIdentity

variable {n S : Type*} [Fintype n] [DecidableEq n] [Ring S]

/-- Invertible-matrix reduction of `A + B - A * X * B`: multiplying on the left by `A⁻¹` and on
the right by `B⁻¹` yields `B⁻¹ + A⁻¹ - X` over any associative ring. -/
theorem inv_mul_add_sub_mul_mul_inv_eq (A B : GeneralLinearGroup n S) (X : Matrix n n S) :
    (↑A⁻¹ : Matrix n n S) * ((A : Matrix n n S) + B - A * X * B) * (↑B⁻¹ : Matrix n n S) =
      (↑B⁻¹ : Matrix n n S) + ↑A⁻¹ - X := by
  have hA : (↑A⁻¹ : Matrix n n S) * (A : Matrix n n S) = 1 := A.inv_val
  have hB : (B : Matrix n n S) * (↑B⁻¹ : Matrix n n S) = 1 := B.val_inv
  calc (↑A⁻¹ : Matrix n n S) * ((A : Matrix n n S) + B - A * X * B) * (↑B⁻¹ : Matrix n n S)
      = ((↑A⁻¹ : Matrix n n S) * A + ↑A⁻¹ * B - (↑A⁻¹ * A) * X * B) *
          (↑B⁻¹ : Matrix n n S) := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
    _ = (1 + (↑A⁻¹ : Matrix n n S) * B - X * B) * (↑B⁻¹ : Matrix n n S) := by
          rw [hA, Matrix.one_mul]
    _ = (↑B⁻¹ : Matrix n n S) + ↑A⁻¹ * (B * ↑B⁻¹) - X * (B * ↑B⁻¹) := by
          simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = (↑B⁻¹ : Matrix n n S) + ↑A⁻¹ - X := by
          rw [hB, Matrix.mul_one, Matrix.mul_one]

/-- Symmetric invertible-matrix reduction of `A + B - B * X * A`: multiplying on the left by `B⁻¹`
and on the right by `A⁻¹` yields `B⁻¹ + A⁻¹ - X` over any associative ring. -/
theorem inv_mul_add_sub_mul_mul_comm_inv_eq (A B : GeneralLinearGroup n S) (X : Matrix n n S) :
    (↑B⁻¹ : Matrix n n S) * ((A : Matrix n n S) + B - B * X * A) * (↑A⁻¹ : Matrix n n S) =
      (↑B⁻¹ : Matrix n n S) + ↑A⁻¹ - X := by
  have h := inv_mul_add_sub_mul_mul_inv_eq B A X
  simpa only [add_comm] using h

/-- For invertible matrices `A, B ∈ GL_n(S)` and arbitrary `X`, the two two-sided reductions
`A⁻¹ * (A + B - A * X * B) * B⁻¹` and `B⁻¹ * (A + B - B * X * A) * A⁻¹` coincide. -/
theorem inv_mul_ternary_inv_eq_comm (A B : GeneralLinearGroup n S) (X : Matrix n n S) :
    (↑A⁻¹ : Matrix n n S) * ((A : Matrix n n S) + B - A * X * B) * (↑B⁻¹ : Matrix n n S) =
      (↑B⁻¹ : Matrix n n S) * ((A : Matrix n n S) + B - B * X * A) * (↑A⁻¹ : Matrix n n S) := by
  rw [inv_mul_add_sub_mul_mul_inv_eq, inv_mul_add_sub_mul_mul_comm_inv_eq]

end InvertibleIdentity

section MatrixEquivalence

/-- Two square matrices `M` and `N` over a semiring `S` are equivalent if `N = U * M * V` for some
`U, V ∈ GL_m(S)`. -/
def IsEquivalent {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [Semiring S]
    (M N : Matrix m m S) : Prop :=
  ∃ U V : GeneralLinearGroup m S, N = (U : Matrix m m S) * M * (V : Matrix m m S)

lemma isEquivalent_def {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [Semiring S]
    (M N : Matrix m m S) :
    IsEquivalent M N =
      ∃ U V : GeneralLinearGroup m S, N = (U : Matrix m m S) * M * (V : Matrix m m S) := rfl

@[simp, grind =]
lemma isEquivalent_iff {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [Semiring S]
    (M N : Matrix m m S) :
    IsEquivalent M N ↔
      ∃ U V : GeneralLinearGroup m S, N = (U : Matrix m m S) * M * (V : Matrix m m S) := Iff.rfl

/-- Matrix equivalence is reflexive. -/
theorem IsEquivalent.refl {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [Semiring S]
    (M : Matrix m m S) : IsEquivalent M M :=
  ⟨1, 1, by simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one]⟩

/-- Matrix equivalence is symmetric. -/
theorem IsEquivalent.symm {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [Semiring S]
    {M N : Matrix m m S} (h : IsEquivalent M N) : IsEquivalent N M := by
  obtain ⟨U, V, rfl⟩ := h
  refine ⟨U⁻¹, V⁻¹, ?_⟩
  have hU : (↑U⁻¹ : Matrix m m S) * (U : Matrix m m S) = 1 := U.inv_val
  have hV : (V : Matrix m m S) * (↑V⁻¹ : Matrix m m S) = 1 := V.val_inv
  calc M = 1 * M * 1 := by simp only [Matrix.one_mul, Matrix.mul_one]
    _ = ((↑U⁻¹ : Matrix m m S) * U) * M * (V * ↑V⁻¹) := by rw [hU, hV]
    _ = (↑U⁻¹ : Matrix m m S) * ((U : Matrix m m S) * M * V) * (↑V⁻¹ : Matrix m m S) := by
          simp only [Matrix.mul_assoc]

/-- Matrix equivalence is transitive. -/
theorem IsEquivalent.trans {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [Semiring S]
    {L M N : Matrix m m S} (h₁ : IsEquivalent L M) (h₂ : IsEquivalent M N) :
    IsEquivalent L N := by
  obtain ⟨U₁, V₁, rfl⟩ := h₁
  obtain ⟨U₂, V₂, rfl⟩ := h₂
  refine ⟨U₂ * U₁, V₁ * V₂, ?_⟩
  simp only [Units.val_mul, Matrix.mul_assoc]

/-- `IsEquivalent` is an equivalence relation on square matrices over any semiring. -/
theorem equivalence_isEquivalent {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [Semiring S] :
    Equivalence (IsEquivalent (m := m) (S := S)) :=
  ⟨IsEquivalent.refl, IsEquivalent.symm, IsEquivalent.trans⟩

/-- Two square matrices `M` and `N` over a commutative ring `S` are $\mathrm{SL}$-equivalent if
`N = U * M * V` for some `U, V ∈ SL_m(S)`. -/
def IsSLEquivalent {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [CommRing S]
    (M N : Matrix m m S) : Prop :=
  ∃ U V : SpecialLinearGroup m S, N = (U : Matrix m m S) * M * (V : Matrix m m S)

lemma isSLEquivalent_def {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [CommRing S]
    (M N : Matrix m m S) :
    IsSLEquivalent M N =
      ∃ U V : SpecialLinearGroup m S, N = (U : Matrix m m S) * M * (V : Matrix m m S) := rfl

@[simp, grind =]
lemma isSLEquivalent_iff {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [CommRing S]
    (M N : Matrix m m S) :
    IsSLEquivalent M N ↔
      ∃ U V : SpecialLinearGroup m S, N = (U : Matrix m m S) * M * (V : Matrix m m S) := Iff.rfl

/-- $\mathrm{SL}$-equivalence of matrices is reflexive. -/
theorem IsSLEquivalent.refl {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [CommRing S]
    (M : Matrix m m S) : IsSLEquivalent M M :=
  ⟨1, 1, by simp only [SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one]⟩

/-- $\mathrm{SL}$-equivalence of matrices is symmetric. -/
theorem IsSLEquivalent.symm {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [CommRing S]
    {M N : Matrix m m S} (h : IsSLEquivalent M N) : IsSLEquivalent N M := by
  obtain ⟨U, V, rfl⟩ := h
  refine ⟨U⁻¹, V⁻¹, ?_⟩
  have hU : ((U⁻¹ : SpecialLinearGroup m S) : Matrix m m S) * (U : Matrix m m S) = 1 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  have hV : (V : Matrix m m S) * ((V⁻¹ : SpecialLinearGroup m S) : Matrix m m S) = 1 := by
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
  calc M = 1 * M * 1 := by simp only [Matrix.one_mul, Matrix.mul_one]
    _ = (((U⁻¹ : SpecialLinearGroup m S) : Matrix m m S) * U) * M *
          (V * ((V⁻¹ : SpecialLinearGroup m S) : Matrix m m S)) := by rw [hU, hV]
    _ = ((U⁻¹ : SpecialLinearGroup m S) : Matrix m m S) * ((U : Matrix m m S) * M * V) *
          ((V⁻¹ : SpecialLinearGroup m S) : Matrix m m S) := by simp only [Matrix.mul_assoc]

/-- $\mathrm{SL}$-equivalence of matrices is transitive. -/
theorem IsSLEquivalent.trans {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [CommRing S]
    {L M N : Matrix m m S} (h₁ : IsSLEquivalent L M) (h₂ : IsSLEquivalent M N) :
    IsSLEquivalent L N := by
  obtain ⟨U₁, V₁, rfl⟩ := h₁
  obtain ⟨U₂, V₂, rfl⟩ := h₂
  refine ⟨U₂ * U₁, V₁ * V₂, ?_⟩
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- `IsSLEquivalent` is an equivalence relation on square matrices over any commutative
ring. -/
theorem equivalence_isSLEquivalent {m : Type*} [Fintype m] [DecidableEq m]
    {S : Type*} [CommRing S] :
    Equivalence (IsSLEquivalent (m := m) (S := S)) :=
  ⟨IsSLEquivalent.refl, IsSLEquivalent.symm, IsSLEquivalent.trans⟩

/-- $\mathrm{SL}$-equivalent matrices are equivalent over $\mathrm{GL}_m(S)$. -/
theorem IsSLEquivalent.isEquivalent {m : Type*} [Fintype m] [DecidableEq m]
    {S : Type*} [CommRing S] {M N : Matrix m m S} (h : IsSLEquivalent M N) :
    IsEquivalent M N :=
  let ⟨U, V, hN⟩ := h
  ⟨SpecialLinearGroup.toGL U, SpecialLinearGroup.toGL V, hN⟩

/-- $\mathrm{SL}$-equivalent matrices have the same determinant. -/
theorem IsSLEquivalent.det_eq {m : Type*} [Fintype m] [DecidableEq m]
    {S : Type*} [CommRing S] {M N : Matrix m m S} (h : IsSLEquivalent M N) :
    M.det = N.det := by
  obtain ⟨U, V, rfl⟩ := h
  rw [det_mul, det_mul, U.det_coe, V.det_coe, one_mul, mul_one]

private def slUpper {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]
    (C : Matrix n n S) : SpecialLinearGroup (n ⊕ n) S :=
  ⟨fromBlocks 1 C 0 1, by rw [det_fromBlocks_zero₂₁, det_one, mul_one]⟩

private def slLower {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]
    (C : Matrix n n S) : SpecialLinearGroup (n ⊕ n) S :=
  ⟨fromBlocks 1 0 C 1, by rw [det_fromBlocks_zero₁₂, det_one, mul_one]⟩

private def slSwap {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S] :
    SpecialLinearGroup (n ⊕ n) S :=
  ⟨fromBlocks 0 1 (-1) 0, det_fromBlocks_zero_one_neg_one_zero⟩

private def slSwapInv {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S] :
    SpecialLinearGroup (n ⊕ n) S :=
  ⟨fromBlocks 0 (-1) 1 0, det_fromBlocks_zero_neg_one_one_zero⟩

private lemma isSLEquivalent_fromBlocks_swap {n S : Type*} [Fintype n] [DecidableEq n]
    [CommRing S] (M : Matrix n n S) :
    IsSLEquivalent (fromBlocks 1 0 0 M) (fromBlocks M 0 0 1) := by
  refine ⟨slSwap, slSwapInv, ?_⟩
  simp only [slSwap, slSwapInv, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, neg_neg, neg_zero, zero_add, add_zero]

/-- Suspended $\mathrm{SL}$-equivalence: for any square matrices `A, B, X` over a commutative
ring `S`, the $2n \times 2n$ block-diagonal matrices `fromBlocks (A + B - A * X * B) 0 0 1` and
`fromBlocks (A + B - B * X * A) 0 0 1` are $\mathrm{SL}$-equivalent. -/
theorem isSLEquivalent_fromBlocks_ternary {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]
    (A B X : Matrix n n S) :
    IsSLEquivalent
      (fromBlocks (A + B - A * X * B) 0 0 (1 : Matrix n n S))
      (fromBlocks (A + B - B * X * A) 0 0 (1 : Matrix n n S)) := by
  have h1 : IsSLEquivalent
      (fromBlocks 1 (-B) (1 - A * X) A)
      (fromBlocks 1 0 0 (A + B - A * X * B)) := by
    refine ⟨slLower (-(1 - A * X)), slUpper B, ?_⟩
    dsimp only [slLower, slUpper, SpecialLinearGroup.coe_mk]
    calc fromBlocks 1 0 0 (A + B - A * X * B)
        = fromBlocks 1 0 (-(1 - A * X)) 1 *
            fromBlocks 1 0 (1 - A * X) (A + B - A * X * B) := by
          simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
            Matrix.mul_zero, add_zero, zero_add, neg_add_cancel]
      _ = fromBlocks 1 0 (-(1 - A * X)) 1 *
            (fromBlocks 1 (-B) (1 - A * X) A * fromBlocks 1 B 0 1) := by
          rw [fromBlocks_ternary_mul_upper_left]
      _ = fromBlocks 1 0 (-(1 - A * X)) 1 *
            fromBlocks 1 (-B) (1 - A * X) A * fromBlocks 1 B 0 1 := by
          rw [Matrix.mul_assoc]
  have h2 : IsSLEquivalent
      (fromBlocks 1 (-B) (1 - A * X) A)
      (fromBlocks 1 0 0 (A + B - B * X * A)) := by
    refine ⟨slLower (1 - B * X) * slSwap, slLower X * slUpper (-A), ?_⟩
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    dsimp only [slLower, slUpper, slSwap, SpecialLinearGroup.coe_mk]
    calc fromBlocks 1 0 0 (A + B - B * X * A)
        = fromBlocks 1 0 (1 - B * X) 1 *
            fromBlocks 1 0 (-(1 - B * X)) (A + B - B * X * A) := by
          simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
            Matrix.mul_zero, add_zero, zero_add, add_neg_cancel]
      _ = fromBlocks 1 0 (1 - B * X) 1 *
            (fromBlocks 0 1 (-1) 0 *
              fromBlocks (1 - B * X) (-A - B + B * X * A) 1 0) := by
          rw [fromBlocks_swap_mul_upper_right]
      _ = (fromBlocks 1 0 (1 - B * X) 1 * fromBlocks 0 1 (-1) 0) *
            fromBlocks 1 (-B) (1 - A * X) A *
            (fromBlocks 1 0 X 1 * fromBlocks 1 (-A) 0 1) := by
          rw [← fromBlocks_ternary_mul_upper_right, ← fromBlocks_ternary_mul_lower]
          simp only [Matrix.mul_assoc]
  exact ((isSLEquivalent_fromBlocks_swap _).symm.trans h1.symm).trans
    (h2.trans (isSLEquivalent_fromBlocks_swap _))

/-- When `A, B ∈ GL_n(S)` are invertible over an associative ring `S`, the matrices
`A + B - A * X * B` and `A + B - B * X * A` are themselves equivalent in `Matrix n n S`. -/
theorem isEquivalent_add_sub_mul_mul_comm_of_gl {n S : Type*} [Fintype n] [DecidableEq n] [Ring S]
    (A B : GeneralLinearGroup n S) (X : Matrix n n S) :
    IsEquivalent
      ((A : Matrix n n S) + (B : Matrix n n S) - (A : Matrix n n S) * X * (B : Matrix n n S))
      ((A : Matrix n n S) + (B : Matrix n n S) - (B : Matrix n n S) * X * (A : Matrix n n S)) := by
  refine ⟨B * A⁻¹, B⁻¹ * A, ?_⟩
  have h := inv_mul_ternary_inv_eq_comm A B X
  have hA : (↑A⁻¹ : Matrix n n S) * (A : Matrix n n S) = 1 := A.inv_val
  have hB : (B : Matrix n n S) * (↑B⁻¹ : Matrix n n S) = 1 := B.val_inv
  calc (A : Matrix n n S) + (B : Matrix n n S) - (B : Matrix n n S) * X * (A : Matrix n n S)
      = 1 * ((A : Matrix n n S) + B - B * X * A) * 1 := by
          simp only [Matrix.one_mul, Matrix.mul_one]
    _ = ((B : Matrix n n S) * ↑B⁻¹) * ((A : Matrix n n S) + B - B * X * A) *
          ((↑A⁻¹ : Matrix n n S) * A) := by
          rw [hA, hB]
    _ = (B : Matrix n n S) *
          ((↑B⁻¹ : Matrix n n S) * ((A : Matrix n n S) + B - B * X * A) *
            (↑A⁻¹ : Matrix n n S)) * A := by
          simp only [Matrix.mul_assoc]
    _ = (B : Matrix n n S) *
          ((↑A⁻¹ : Matrix n n S) * ((A : Matrix n n S) + B - A * X * B) *
            (↑B⁻¹ : Matrix n n S)) * A := by
          rw [← h]
    _ = ↑(B * A⁻¹) * ((A : Matrix n n S) + B - A * X * B) * (↑(B⁻¹ * A) : Matrix n n S) := by
          simp only [Units.val_mul, Matrix.mul_assoc]

end MatrixEquivalence

section NonEquivalenceExample

/-- First `2 × 2` matrix witness `[[0, 0], [0, X]]` over `ℤ[X]` whose ternary matrices for
`X = 1` are not equivalent. -/
noncomputable def nonEquivWitnessA : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  of fun i j ↦ if i = 1 ∧ j = 1 then Polynomial.X else 0

lemma nonEquivWitnessA_def :
    nonEquivWitnessA = of fun i j ↦ if i = 1 ∧ j = 1 then Polynomial.X else 0 := rfl

@[simp, grind =]
lemma nonEquivWitnessA_apply (i j : Fin 2) :
    nonEquivWitnessA i j = if i = 1 ∧ j = 1 then Polynomial.X else 0 := rfl

/-- Second `2 × 2` matrix witness `[[0, 2], [0, X]]` over `ℤ[X]` whose ternary matrices for
`X = 1` are not equivalent. -/
noncomputable def nonEquivWitnessB : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  of fun i j ↦ if j = 1 then (if i = 0 then 2 else Polynomial.X) else 0

lemma nonEquivWitnessB_def :
    nonEquivWitnessB =
      of fun i j ↦ if j = 1 then (if i = 0 then 2 else Polynomial.X) else 0 := rfl

@[simp, grind =]
lemma nonEquivWitnessB_apply (i j : Fin 2) :
    nonEquivWitnessB i j = if j = 1 then (if i = 0 then 2 else Polynomial.X) else 0 := rfl

/-- Explicit entries of `P = A + B - A * 1 * B` for the `ℤ[X]` non-equivalence witness:
`[[0, 2], [0, 2 * X - X ^ 2]]`. -/
theorem nonEquivWitness_add_sub_mul_mul_eq :
    nonEquivWitnessA + nonEquivWitnessB - nonEquivWitnessA * 1 * nonEquivWitnessB =
      of fun i j ↦
        if j = 1 then (if i = 0 then 2 else 2 * Polynomial.X - Polynomial.X ^ 2) else 0 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_one, Matrix.mul_apply,
      Fin.sum_univ_two, nonEquivWitnessA_apply, nonEquivWitnessB_apply, of_apply] <;>
    norm_num
  ring

/-- Explicit entries of `Q = A + B - B * 1 * A` for the `ℤ[X]` non-equivalence witness:
`[[0, 2 - 2 * X], [0, 2 * X - X ^ 2]]`. -/
theorem nonEquivWitness_add_sub_mul_mul_comm_eq :
    nonEquivWitnessA + nonEquivWitnessB - nonEquivWitnessB * 1 * nonEquivWitnessA =
      of fun i j ↦
        if j = 1 then
          (if i = 0 then 2 - 2 * Polynomial.X else 2 * Polynomial.X - Polynomial.X ^ 2)
        else 0 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_one, Matrix.mul_apply,
      Fin.sum_univ_two, nonEquivWitnessA_apply, nonEquivWitnessB_apply, of_apply] <;>
    norm_num
  ring

private lemma zmod2_poly_eq_one_of_isUnit {p : (ZMod 2)[X]} (hp : IsUnit p) : p = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hp
  have hr0 : r ≠ 0 := hr.ne_zero
  fin_cases r
  · exact absurd rfl hr0
  · exact Polynomial.C_1

private lemma two_dvd_of_map_zmod2_eq_zero {p : ℤ[X]}
    (hp : Polynomial.mapRingHom (Int.castRingHom (ZMod 2)) p = 0) :
    ∃ q : ℤ[X], p = 2 * q := by
  have hdvd : Polynomial.C (2 : ℤ) ∣ p := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro k
    have hk : (Polynomial.mapRingHom (Int.castRingHom (ZMod 2)) p).coeff k = 0 := by
      rw [hp, Polynomial.coeff_zero]
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast] at hk
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (p.coeff k) 2).mp hk
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨q, by simpa only [map_ofNat] using hq⟩

private lemma false_of_nonEquiv_system {a b c d : ℤ[X]}
    (heq1 : 2 * a + (2 * Polynomial.X - Polynomial.X ^ 2) * b = 2 - 2 * Polynomial.X)
    (heq2 : 2 * c + (2 * Polynomial.X - Polynomial.X ^ 2) * d = 2 * Polynomial.X - Polynomial.X ^ 2)
    (hdet_unit : IsUnit (a * d - b * c)) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : ℤ[X] →+* (ZMod 2)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have hφ2 : φ 2 = 0 := by
    have h2z : (2 : (ZMod 2)[X]) = 0 := by
      rw [← Polynomial.C_ofNat]
      have h2m : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
      rw [h2m, map_zero]
    rw [map_ofNat, h2z]
  have hφX : φ Polynomial.X = Polynomial.X := by
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.map_X]
  have hφ_quad : φ (2 * Polynomial.X - Polynomial.X ^ 2) = -(Polynomial.X ^ 2) := by
    rw [map_sub, map_mul, hφ2, zero_mul, zero_sub, map_pow, hφX]
  have hX2_ne : (Polynomial.X : (ZMod 2)[X]) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hφb : φ b = 0 := by
    have h1 := congrArg φ heq1
    rw [map_add, map_mul, hφ2, zero_mul, zero_add, map_mul, hφ_quad, map_sub, hφ2,
      map_mul, hφ2, zero_mul, sub_zero, neg_mul, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hX2_ne
  have hφd : φ d = 1 := by
    have h2 := congrArg φ heq2
    rw [map_add, map_mul, hφ2, zero_mul, zero_add, map_mul, hφ_quad] at h2
    have h2' : (Polynomial.X : (ZMod 2)[X]) ^ 2 * (φ d - 1) = 0 := by
      calc (Polynomial.X : (ZMod 2)[X]) ^ 2 * (φ d - 1)
          = -(-(Polynomial.X : (ZMod 2)[X]) ^ 2 * φ d - -(Polynomial.X : (ZMod 2)[X]) ^ 2) := by
              ring
        _ = 0 := by rw [h2, sub_self, neg_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hX2_ne)
  have hφa : φ a = 1 := by
    have hunit : φ (a * d - b * c) = 1 := zmod2_poly_eq_one_of_isUnit (hdet_unit.map φ)
    rw [map_sub, map_mul, map_mul, hφd, hφb, mul_one, zero_mul, sub_zero] at hunit
    exact hunit
  obtain ⟨b₁, hb₁⟩ := two_dvd_of_map_zmod2_eq_zero hφb
  have heq1_half : a + (2 * Polynomial.X - Polynomial.X ^ 2) * b₁ = 1 - Polynomial.X := by
    have h2eq : (2 : ℤ[X]) * (a + (2 * Polynomial.X - Polynomial.X ^ 2) * b₁) =
        2 * (1 - Polynomial.X) := by
      calc (2 : ℤ[X]) * (a + (2 * Polynomial.X - Polynomial.X ^ 2) * b₁)
          = 2 * a + (2 * Polynomial.X - Polynomial.X ^ 2) * (2 * b₁) := by ring
        _ = 2 - 2 * Polynomial.X := by rw [← hb₁, heq1]
        _ = 2 * (1 - Polynomial.X) := by ring
    have h2ne : (2 : ℤ[X]) ≠ 0 := by
      intro h0
      have hc : ((2 : ℤ[X]).coeff 0) = 0 := by rw [h0, Polynomial.coeff_zero]
      norm_num at hc
    exact mul_left_cancel₀ h2ne h2eq
  have hcontra : (Polynomial.X : (ZMod 2)[X]) ^ 2 * φ b₁ = Polynomial.X := by
    have h1 := congrArg φ heq1_half
    rw [map_add, hφa, map_mul, hφ_quad, map_sub, map_one, hφX, neg_mul] at h1
    have h2 : -((Polynomial.X : (ZMod 2)[X]) ^ 2 * φ b₁) = -Polynomial.X := by
      have hsub := congrArg (· - 1) h1
      simpa only [add_sub_cancel_left, sub_sub_cancel_left] using hsub
    exact neg_inj.mp h2
  have hcoeff1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hcontra
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_one] at hcoeff1
  norm_num at hcoeff1

/-- Over `ℤ[X]`, the ternary matrices `A + B - A * 1 * B` and `A + B - B * 1 * A` attached to
`nonEquivWitnessA` and `nonEquivWitnessB` are not equivalent in `Matrix (Fin 2) (Fin 2) ℤ[X]`. -/
theorem not_isEquivalent_nonEquivWitness :
    ¬ IsEquivalent
      (nonEquivWitnessA + nonEquivWitnessB - nonEquivWitnessA * 1 * nonEquivWitnessB)
      (nonEquivWitnessA + nonEquivWitnessB - nonEquivWitnessB * 1 * nonEquivWitnessA) := by
  rw [nonEquivWitness_add_sub_mul_mul_eq, nonEquivWitness_add_sub_mul_mul_comm_eq]
  set P : Matrix (Fin 2) (Fin 2) ℤ[X] :=
    of fun i j ↦
      if j = 1 then (if i = 0 then 2 else 2 * Polynomial.X - Polynomial.X ^ 2) else 0
  set Q : Matrix (Fin 2) (Fin 2) ℤ[X] :=
    of fun i j ↦
      if j = 1 then
        (if i = 0 then 2 - 2 * Polynomial.X else 2 * Polynomial.X - Polynomial.X ^ 2)
      else 0
  rintro ⟨U, V, hQ⟩
  set uM : Matrix (Fin 2) (Fin 2) ℤ[X] := ↑U
  set vM : Matrix (Fin 2) (Fin 2) ℤ[X] := ↑V
  set W : Matrix (Fin 2) (Fin 2) ℤ[X] := uM * P
  have hQ' : Q = W * vM := hQ
  have hW_col0 : ∀ i : Fin 2, W i 0 = 0 := by
    intro i
    simp only [W, Matrix.mul_apply, Fin.sum_univ_two, P, of_apply]
    norm_num
  have hW_ne : W 0 1 ≠ 0 ∨ W 1 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hW0 : W = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j
      · exact hW_col0 0
      · exact hboth.1
      · exact hW_col0 1
      · exact hboth.2
    have hUinv : (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ[X]) * uM = 1 := U.inv_val
    have hP0 : P = 0 := by
      calc P = 1 * P := (Matrix.one_mul P).symm
        _ = ((↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ[X]) * uM) * P := by rw [hUinv]
        _ = (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℤ[X]) * W := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hW0, Matrix.mul_zero]
    have h20 : (2 : ℤ[X]) = 0 := by
      have h01 : P 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℤ[X]) 0 1 := congrFun (congrFun hP0 0) 1
      simpa only [P, of_apply, Matrix.zero_apply, ite_true] using h01
    have hcoeff : ((2 : ℤ[X]).coeff 0) = 0 := by rw [h20, Polynomial.coeff_zero]
    norm_num at hcoeff
  have hV10 : vM 1 0 = 0 := by
    have hQ00 : W 0 1 * vM 1 0 = 0 := by
      have h00 : Q 0 0 = (W * vM) 0 0 := congrFun (congrFun hQ' 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hW_col0 0, zero_mul, zero_add] at h00
      simpa only [Q, of_apply, zero_ne_one, ↓reduceIte] using h00.symm
    have hQ10 : W 1 1 * vM 1 0 = 0 := by
      have h10 : Q 1 0 = (W * vM) 1 0 := congrFun (congrFun hQ' 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hW_col0 1, zero_mul, zero_add] at h10
      simpa only [Q, of_apply, zero_ne_one, ↓reduceIte] using h10.symm
    rcases hW_ne with h0 | h1
    · exact (mul_eq_zero.mp hQ00).resolve_left h0
    · exact (mul_eq_zero.mp hQ10).resolve_left h1
  have hV11_unit : IsUnit (vM 1 1) := by
    have hVdet : IsUnit vM.det := (isUnit_iff_isUnit_det vM).mp V.isUnit
    rw [det_fin_two, hV10, mul_zero, sub_zero] at hVdet
    exact isUnit_of_mul_isUnit_right hVdet
  have heq1 : 2 * (uM 0 0 * vM 1 1) + (2 * Polynomial.X - Polynomial.X ^ 2) * (uM 0 1 * vM 1 1) =
      2 - 2 * Polynomial.X := by
    have h01 : Q 0 1 = (uM * P * vM) 0 1 := congrFun (congrFun hQ 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, P, Q, of_apply, zero_ne_one, one_ne_zero,
      ↓reduceIte, mul_zero, zero_mul, zero_add, add_zero] at h01
    have h01' : 2 * (uM 0 0 * vM 1 1) +
        (2 * Polynomial.X - Polynomial.X ^ 2) * (uM 0 1 * vM 1 1) =
        (uM 0 0 * 2 + uM 0 1 * (2 * Polynomial.X - Polynomial.X ^ 2)) * vM 1 1 := by
      ring
    exact h01'.trans h01.symm
  have heq2 : 2 * (uM 1 0 * vM 1 1) + (2 * Polynomial.X - Polynomial.X ^ 2) * (uM 1 1 * vM 1 1) =
      2 * Polynomial.X - Polynomial.X ^ 2 := by
    have h11 : Q 1 1 = (uM * P * vM) 1 1 := congrFun (congrFun hQ 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, P, Q, of_apply, zero_ne_one, one_ne_zero,
      ↓reduceIte, mul_zero, zero_mul, zero_add, add_zero] at h11
    have h11' : 2 * (uM 1 0 * vM 1 1) +
        (2 * Polynomial.X - Polynomial.X ^ 2) * (uM 1 1 * vM 1 1) =
        (uM 1 0 * 2 + uM 1 1 * (2 * Polynomial.X - Polynomial.X ^ 2)) * vM 1 1 := by
      ring
    exact h11'.trans h11.symm
  have hdet_unit : IsUnit ((uM 0 0 * vM 1 1) * (uM 1 1 * vM 1 1) -
      (uM 0 1 * vM 1 1) * (uM 1 0 * vM 1 1)) := by
    have hUdet : IsUnit uM.det := (isUnit_iff_isUnit_det uM).mp U.isUnit
    have hfact : (uM 0 0 * vM 1 1) * (uM 1 1 * vM 1 1) -
        (uM 0 1 * vM 1 1) * (uM 1 0 * vM 1 1) = uM.det * (vM 1 1 * vM 1 1) := by
      rw [det_fin_two]
      ring
    rw [hfact]
    exact hUdet.mul (hV11_unit.mul hV11_unit)
  exact false_of_nonEquiv_system heq1 heq2 hdet_unit

end NonEquivalenceExample

end Papers.arxiv_2308_04411
