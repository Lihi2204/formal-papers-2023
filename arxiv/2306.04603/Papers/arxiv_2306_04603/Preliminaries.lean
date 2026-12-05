module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Romeo, Sathi P H, "Some ordered
   matrix semigroups", arXiv:2306.04603v1, https://arxiv.org/abs/2306.04603v1. Original paper
   copyright (c) 2023 P. G. Romeo, Sathi P H, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Rel
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NoncommRing

/-!
# Preliminaries on Regular, Weakly Separative, and Ordered Semigroups

This module formalizes Section 1 of P. G. Romeo and Sathi P H, *Some ordered matrix semigroups*
(`arXiv:2306.04603v1`), covering semigroups, von Neumann regular elements and inverse semigroups,
inner/outer/reflexive generalized inverses, weakly separative semigroups, matrix products,
ordered semigroups, equality orders, largest compatible suborders, $s$-invariants, and
subsemigroups.

## Main declarations

- `Papers.arxiv_2306_04603.IsOuterInverse`, `Papers.arxiv_2306_04603.IsReflexiveInverse`,
  `Papers.arxiv_2306_04603.innerInverses`, `Papers.arxiv_2306_04603.outerInverses`,
  `Papers.arxiv_2306_04603.reflexiveInverses`: generalized inverse sets $a\{1\}$, $a\{2\}$,
  and $a\{1,2\}$ in a semigroup.
- `Papers.arxiv_2306_04603.IsWeaklySeparative`,
  `Papers.arxiv_2306_04603.isWeaklySeparative_of_regular`: weakly separative semigroups and
  proof that every von Neumann regular semigroup is weakly separative.
- `Papers.arxiv_2306_04603.fullTrans_isRegular`,
  `Papers.arxiv_2306_04603.matrix_isRegular_of_isVonNeumannRegular`,
  `Papers.arxiv_2306_04603.matrix_int_two_not_regular`: full transformation semigroup regularity,
  matrix semigroup regularity over von Neumann regular rings (and fields), and counterexample for
  $M_2(\mathbb{Z})$.
- `Papers.arxiv_2306_04603.matrixHadamardSemigroup`,
  `Papers.arxiv_2306_04603.kronecker_fin_two_dimension_mismatch`: Hadamard semigroup structure on
  $M_n(R)$ and size change under Kronecker multiplication.
- `Papers.arxiv_2306_04603.setRel_isOrderedSemigroup`,
  `Papers.arxiv_2306_04603.discreteOrderedSemigroup`,
  `Papers.arxiv_2306_04603.largestCompatibleOrder`,
  `Papers.arxiv_2306_04603.largestCompatibleOrder_is_largest`,
  `Papers.arxiv_2306_04603.largestCompatibleOrderMonoid_is_largest`,
  `Papers.arxiv_2306_04603.twoElemZero_largestCompatible_not_suborder`: ordered semigroups
  including $B(X)$, equality order, largest compatible suborder $P_1$, and counterexample to the
  unital-free claim for $P_1$.
- `Papers.arxiv_2306_04603.SInvariant`, `Papers.arxiv_2306_04603.SInvariant.instSemigroup`,
  `Papers.arxiv_2306_04603.SInvariant.mul_left_mono`,
  `Papers.arxiv_2306_04603.SInvariant.mul_right_mono`: the $s$-invariant ordered semigroup.

## Source correspondence

- `main.tex`, Section 1 (lines 28–125):
  - Introductory examples `(ℤ, *)`, `(ℕ, +)`, `Function.End X`, `Matrix n n F` (lines 30–34):
    `int_mul_semigroup_not_group`, `nat_add_semigroup_not_group`, `fullTrans_semigroup`,
    `matrix_mul_semigroup`.
  - Definition 1 (`a{1}`, `a{2}`, `a{1,2}`, lines 38–47): `innerInverses`, `outerInverses`,
    `reflexiveInverses`.
  - Definition 2 and Lemma 1 (lines 49–60): `IsWeaklySeparative`,
    `isWeaklySeparative_of_regular`.
  - Example 1 (lines 62–64): `fullTrans_isRegular`,
    `matrix_isRegular_of_isVonNeumannRegular`, `matrix_int_two_not_regular`.
  - Kronecker and Hadamard products (lines 66–97): `matrixHadamardSemigroup`,
    `kronecker_assoc_reindexed`, `kronecker_fin_two_dimension_mismatch`.
  - Definition 3, Example 2, and equality order (lines 99–111): `setRel_isOrderedSemigroup`,
    `discreteOrderedSemigroup`.
  - Largest compatible suborder `P₁` (lines 112–114): `largestCompatibleOrder`,
    `largestCompatibleOrder_is_largest`, `largestCompatibleOrderMonoid_is_largest`,
    `twoElemZero_largestCompatible_not_suborder`.
  - Lemma 2 and Definition 4 (lines 116–124): `SInvariant`, `SInvariant.instSemigroup`,
    `SInvariant.mul_left_mono`, `SInvariant.mul_right_mono`, `OrderedSubsemigroup`.

## Formalization notes

- Example 1(2) (lines 62–63) asserts that $M_n(R)$ is regular for any ring $R$; this holds over
  von Neumann regular rings (`matrix_isRegular_of_isVonNeumannRegular`) and fails over $\mathbb{Z}$
  (`matrix_int_two_not_regular`).
- Kronecker product discussion (lines 66–84) treats $A \otimes B$ as a binary operation on $M_n$
  for $n \ge 2$, whereas the dimension changes from $n \times n$ to $n^2 \times n^2$
  (`kronecker_fin_two_dimension_mismatch`), with associativity holding modulo `Equiv.prodAssoc`
  (`kronecker_assoc_reindexed`).
- Largest compatible partial order `P₁` (lines 112–114) omits the identity action $(1, b)$ and
  $(a, 1)$ when $S$ lacks an identity; over a two-element zero semigroup with equality order,
  `P₁` collapses to the total relation (`twoElemZero_largestCompatible_not_suborder`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2306_04603

section IntroExamples

/-- The integers under multiplication form a semigroup that is not a group. -/
theorem int_mul_semigroup_not_group :
    Nonempty (Semigroup ℤ) ∧ ¬ (∀ a : ℤ, IsUnit a) :=
  ⟨⟨inferInstance⟩, fun h ↦ by
    have hu : IsUnit (2 : ℤ) := h 2
    obtain ⟨u, hu2⟩ := hu
    have hmul : (2 : ℤ) * (↑u⁻¹ : ℤ) = 1 := hu2.symm ▸ u.mul_inv
    omega⟩

/-- The natural numbers under addition form an additive semigroup that is not a group. -/
theorem nat_add_semigroup_not_group :
    Nonempty (AddSemigroup ℕ) ∧ ¬ (∀ a : ℕ, ∃ b : ℕ, a + b = 0) :=
  ⟨⟨inferInstance⟩, fun h ↦ by
    obtain ⟨b, hb⟩ := h 1
    omega⟩

/-- Full transformation semigroup `Function.End X` is a semigroup under composition. -/
theorem fullTrans_semigroup (X : Type*) : Nonempty (Semigroup (Function.End X)) :=
  ⟨inferInstance⟩

/-- Square matrices `Matrix n n R` over any semiring form a semigroup under multiplication. -/
theorem matrix_mul_semigroup (n R : Type*) [Finite n] [Semiring R] :
    Nonempty (Semigroup (Matrix n n R)) := by
  have : Fintype n := Fintype.ofFinite n
  exact ⟨inferInstance⟩

end IntroExamples

section GeneralizedInverses

variable {S : Type*}

/-- An element `x` is an outer (`{2}`-) inverse of `a` if `x * a * x = x`. -/
def IsOuterInverse [Mul S] (a x : S) : Prop :=
  x * a * x = x

/-- Definitional formula for `IsOuterInverse`. -/
theorem isOuterInverse_def [Mul S] (a x : S) : IsOuterInverse a x ↔ x * a * x = x :=
  Iff.rfl

/-- Characterization of `IsOuterInverse`. -/
@[simp, grind =]
theorem isOuterInverse_iff [Mul S] {a x : S} : IsOuterInverse a x ↔ x * a * x = x :=
  Iff.rfl

/-- An element `x` is a reflexive (`{1,2}`-) inverse of `a` if
`a * x * a = a` and `x * a * x = x`. -/
def IsReflexiveInverse [Mul S] (a x : S) : Prop :=
  IsInnerInverse a x ∧ IsOuterInverse a x

/-- Definitional formula for `IsReflexiveInverse`. -/
theorem isReflexiveInverse_def [Mul S] (a x : S) :
    IsReflexiveInverse a x ↔ IsInnerInverse a x ∧ IsOuterInverse a x :=
  Iff.rfl

/-- Equivalence between `IsReflexiveInverse` in a semigroup and `IsSemigroupInverse`. -/
@[simp, grind =]
theorem isReflexiveInverse_iff_isSemigroupInverse [Semigroup S] {a x : S} :
    IsReflexiveInverse a x ↔ IsSemigroupInverse a x :=
  Iff.rfl

/-- The set `a{1}` of all inner (`{1}`-) inverses of `a`. -/
def innerInverses [Mul S] (a : S) : Set S :=
  {x : S | IsInnerInverse a x}

/-- Definitional formula for `innerInverses`. -/
theorem innerInverses_def [Mul S] (a : S) : innerInverses a = {x : S | IsInnerInverse a x} :=
  rfl

/-- Membership characterization for `innerInverses`. -/
@[simp, grind =]
theorem mem_innerInverses_iff [Mul S] {a x : S} : x ∈ innerInverses a ↔ a * x * a = a :=
  Iff.rfl

/-- The set `a{2}` of all outer (`{2}`-) inverses of `a`. -/
def outerInverses [Mul S] (a : S) : Set S :=
  {x : S | IsOuterInverse a x}

/-- Definitional formula for `outerInverses`. -/
theorem outerInverses_def [Mul S] (a : S) : outerInverses a = {x : S | IsOuterInverse a x} :=
  rfl

/-- Membership characterization for `outerInverses`. -/
@[simp, grind =]
theorem mem_outerInverses_iff [Mul S] {a x : S} : x ∈ outerInverses a ↔ x * a * x = x :=
  Iff.rfl

/-- The set `a{1,2}` of all reflexive (`{1,2}`-) inverses of `a`. -/
def reflexiveInverses [Mul S] (a : S) : Set S :=
  {x : S | IsReflexiveInverse a x}

/-- Definitional formula for `reflexiveInverses`. -/
theorem reflexiveInverses_def [Mul S] (a : S) :
    reflexiveInverses a = {x : S | IsReflexiveInverse a x} :=
  rfl

/-- Membership characterization for `reflexiveInverses`. -/
@[simp, grind =]
theorem mem_reflexiveInverses_iff [Mul S] {a x : S} :
    x ∈ reflexiveInverses a ↔ a * x * a = a ∧ x * a * x = x :=
  Iff.rfl

/-- `a{1,2}` equals the intersection `a{1} ∩ a{2}`. -/
theorem reflexiveInverses_eq_inter [Mul S] (a : S) :
    reflexiveInverses a = innerInverses a ∩ outerInverses a :=
  rfl

/-- A semigroup is von Neumann regular if every element admits an inner inverse. -/
def IsRegularSemigroup (M : Type*) [Mul M] : Prop :=
  ∀ a : M, IsVonNeumannRegularElem a

/-- Definitional formula for `IsRegularSemigroup`. -/
theorem isRegularSemigroup_def (M : Type*) [Mul M] :
    IsRegularSemigroup M ↔ ∀ a : M, IsVonNeumannRegularElem a :=
  Iff.rfl

/-- Characterization of `IsRegularSemigroup`. -/
@[simp, grind =]
theorem isRegularSemigroup_iff {M : Type*} [Mul M] :
    IsRegularSemigroup M ↔ ∀ a : M, ∃ x : M, a * x * a = a :=
  Iff.rfl

/-- Every inverse semigroup is a regular semigroup whose idempotents commute. -/
theorem isRegularSemigroup_of_inverseSemigroup (M : Type*) [InverseSemigroup M] :
    IsRegularSemigroup M ∧
      ∀ e f : M, e ∈ InverseSemigroup.idempotents M → f ∈ InverseSemigroup.idempotents M →
        e * f = f * e :=
  ⟨fun a ↦ ⟨star a, InverseSemigroup.mul_star_mul_self a⟩,
   fun _ _ he hf ↦ InverseSemigroup.comm_of_idempotent he hf⟩

/-- A unital ring `R` is *von Neumann regular* if every element `a : R` admits an inner inverse
`x : R` satisfying `a * x * a = a`. -/
class IsVonNeumannRegular (R : Type*) [Ring R] : Prop where
  /-- Every element of `R` admits an inner inverse. -/
  exists_mul_self : ∀ a : R, ∃ x : R, a * x * a = a

/-- A ring `R` is von Neumann regular if and only if its multiplicative semigroup is regular. -/
theorem isVonNeumannRegular_iff_isRegularSemigroup (R : Type*) [Ring R] :
    IsVonNeumannRegular R ↔ IsRegularSemigroup R :=
  ⟨fun h ↦ h.exists_mul_self, fun h ↦ ⟨h⟩⟩

/-- Every division ring (in particular every field) is von Neumann regular. -/
instance isVonNeumannRegular_of_divisionRing (D : Type*) [DivisionRing D] :
    IsVonNeumannRegular D where
  exists_mul_self a := by
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    · exact ⟨a⁻¹, by rw [mul_inv_cancel₀ ha, one_mul]⟩

end GeneralizedInverses

section WeakSeparativity

/-- A semigroup `S` is *weakly separative* if for all `a, b : S`,
`∀ s : S, a * s * a = a * s * b ∧ a * s * b = b * s * a ∧ b * s * a = b * s * b` implies `a = b`. -/
def IsWeaklySeparative (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, (∀ s : S, a * s * a = a * s * b ∧ a * s * b = b * s * a ∧ b * s * a = b * s * b) →
    a = b

/-- Definitional formula for `IsWeaklySeparative`. -/
theorem isWeaklySeparative_def (S : Type*) [Semigroup S] :
    IsWeaklySeparative S ↔
      ∀ a b : S,
        (∀ s : S, a * s * a = a * s * b ∧ a * s * b = b * s * a ∧ b * s * a = b * s * b) →
          a = b :=
  Iff.rfl

/-- Equivalence characterization for `IsWeaklySeparative`. -/
@[simp, grind =]
theorem isWeaklySeparative_iff {S : Type*} [Semigroup S] :
    IsWeaklySeparative S ↔
      ∀ a b : S,
        (∀ s : S, a * s * a = a * s * b ∧ a * s * b = b * s * a ∧ b * s * a = b * s * b) →
          a = b :=
  Iff.rfl

/-- Every von Neumann regular semigroup is weakly separative. -/
theorem isWeaklySeparative_of_regular {S : Type*} [Semigroup S] (hreg : IsRegularSemigroup S) :
    IsWeaklySeparative S := by
  intro a b hab
  obtain ⟨x, hx⟩ := hreg a
  obtain ⟨y, hy⟩ := hreg b
  have hax := hab x
  have hay := hab y
  have h_axb : a * x * a = a * x * b := hax.1
  have h_ayb : a * y * b = b * y * b := hay.2.1.trans hay.2.2
  calc
    a = a * x * a := hx.symm
    _ = a * x * b := h_axb
    _ = a * x * (b * y * b) := by rw [hy]
    _ = (a * x * b) * y * b := by simp only [mul_assoc]
    _ = (a * x * a) * y * b := by rw [← h_axb]
    _ = a * y * b := by rw [hx]
    _ = b * y * b := h_ayb
    _ = b := hy

end WeakSeparativity

section ExampleOneAndMatrixProducts

/-- **Example 1(1)**: The full transformation semigroup `Function.End X` is regular. -/
theorem fullTrans_isRegular (X : Type*) : IsRegularSemigroup (Function.End X) := by
  intro f
  classical
  refine ⟨fun y ↦ if hy : ∃ x : X, f x = y then Classical.choose hy else y, ?_⟩
  change Function.comp f (Function.comp
    (fun y ↦ if hy : ∃ x : X, f x = y then Classical.choose hy else y) f) = f
  funext x
  change f (if hy : ∃ z : X, f z = f x then Classical.choose hy else f x) = f x
  have hfx : ∃ z : X, f z = f x := ⟨x, rfl⟩
  simp only [hfx, ↓reduceDIte]
  exact Classical.choose_spec hfx

private lemma exists_mul_self_of_sub_mul_mul {S : Type*} [Ring S] {u y : S}
    (h : ∃ z : S, (u - u * y * u) * z * (u - u * y * u) = u - u * y * u) :
    ∃ v : S, u * v * u = u := by
  obtain ⟨z, hz⟩ := h
  refine ⟨y + (1 - y * u) * z * (1 - u * y), ?_⟩
  have h1 : u * (1 - y * u) = u - u * y * u := by
    rw [mul_sub, mul_one, ← mul_assoc]
  have h2 : (1 - u * y) * u = u - u * y * u := by
    rw [sub_mul, one_mul]
  calc
    u * (y + (1 - y * u) * z * (1 - u * y)) * u
        = u * y * u + (u * (1 - y * u)) * z * ((1 - u * y) * u) := by
          simp only [mul_add, add_mul, mul_assoc]
    _ = u * y * u + (u - u * y * u) * z * (u - u * y * u) := by
          rw [h1, h2]
    _ = u * y * u + (u - u * y * u) := by rw [hz]
    _ = (u - u * y * u) + u * y * u := add_comm _ _
    _ = u := sub_add_cancel _ _

private lemma matrix_fin_isRegular_aux {R : Type*} [Ring R] [IsVonNeumannRegular R] (k : ℕ) :
    ∀ d : ℕ, d ≤ k * k → ∀ M : Matrix (Fin k) (Fin k) R,
      (∀ r s : Fin k, r.val * k + s.val + d < k * k → M r s = 0) →
      ∃ X : Matrix (Fin k) (Fin k) R, M * X * M = M := by
  intro d
  induction d with
  | zero =>
    intro _ M hM
    have hM0 : M = 0 := by
      ext r s
      refine hM r s ?_
      have h1 : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt r.isLt)
      have h2 : (r.val + 1) * k = r.val * k + k := Nat.succ_mul r.val k
      have hs : s.val < k := s.isLt
      omega
    exact ⟨0, by simp [hM0]⟩
  | succ d ih =>
    intro hd M hM
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst hk0
      simp at hd
    let p : ℕ := k * k - (d + 1)
    have hp : p < k * k := by omega
    let i : Fin k := ⟨p / k, Nat.div_lt_of_lt_mul hp⟩
    let j : Fin k := ⟨p % k, Nat.mod_lt p hk⟩
    have hij : i.val * k + j.val = p := by
      dsimp only [i, j]
      rw [mul_comm]
      exact Nat.div_add_mod p k
    obtain ⟨x, hx⟩ := IsVonNeumannRegular.exists_mul_self (M i j)
    let Y : Matrix (Fin k) (Fin k) R := Matrix.of fun a b ↦ if a = j ∧ b = i then x else 0
    have hMYM : ∀ r s : Fin k, (M * Y * M) r s = M r j * x * M i s := fun r s ↦ by
      simp only [Matrix.mul_apply, Y, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro a _ hai
        have hzero : (∑ b : Fin k, M r b * if b = j ∧ a = i then x else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [hai]
        rw [hzero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    refine exists_mul_self_of_sub_mul_mul (y := Y)
      (ih (Nat.le_of_succ_le hd) (M - M * Y * M) fun r s hrs ↦ ?_)
    rw [Matrix.sub_apply, hMYM r s]
    rcases lt_trichotomy r.val i.val with hlt | heq | hgt
    · have h1 : (r.val + 1) * k ≤ i.val * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt)
      have h2 : (r.val + 1) * k = r.val * k + k := Nat.succ_mul r.val k
      have hs : s.val < k := s.isLt
      have hj : j.val < k := j.isLt
      have hMrs : M r s = 0 := hM r s (by omega)
      have hMrj : M r j = 0 := hM r j (by omega)
      rw [hMrs, hMrj, zero_mul, zero_mul, sub_zero]
    · have hr : r = i := Fin.ext heq
      subst hr
      rcases eq_or_lt_of_le (show s.val ≤ j.val by omega) with hseq | hslt
      · have hs : s = j := Fin.ext hseq
        subst hs
        rw [hx, sub_self]
      · have hMis : M i s = 0 := hM i s (by omega)
        rw [hMis, mul_zero, sub_zero]
    · have h1 : (i.val + 1) * k ≤ r.val * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hgt)
      have h2 : (i.val + 1) * k = i.val * k + k := Nat.succ_mul i.val k
      have hj : j.val < k := j.isLt
      omega

/-- **Example 1(2) (repaired)**: For any finite index type `n` and any von Neumann regular ring `R`
(in particular any field `F`), the matrix semigroup `Matrix n n R` is regular. -/
theorem matrix_isRegular_of_isVonNeumannRegular (n R : Type*) [Fintype n] [Ring R]
    [IsVonNeumannRegular R] : IsRegularSemigroup (Matrix n n R) := fun A ↦ by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let k : ℕ := Fintype.card n
  let A' : Matrix (Fin k) (Fin k) R := Matrix.of fun i j ↦ A (e.symm i) (e.symm j)
  obtain ⟨X', hX'⟩ := matrix_fin_isRegular_aux k (k * k) le_rfl A' (fun _ _ h ↦ by omega)
  let X : Matrix n n R := Matrix.of fun i j ↦ X' (e i) (e j)
  refine ⟨X, ?_⟩
  ext i j
  have hij := congrArg (fun M : Matrix (Fin k) (Fin k) R ↦ M (e i) (e j)) hX'
  simp only [Matrix.mul_apply, A', X, Matrix.of_apply] at hij ⊢
  have hsum :
      (∑ a : n, (∑ b : n, A i b * X' (e b) (e a)) * A a j) =
        ∑ a : Fin k, (∑ b : Fin k, A (e.symm (e i)) (e.symm b) * X' b a) *
          A (e.symm a) (e.symm (e j)) := by
    refine Fintype.sum_equiv e _ _ fun a ↦ ?_
    congr 1
    · refine Fintype.sum_equiv e _ _ fun b ↦ ?_
      simp
    · simp
  simpa using hsum.trans hij

/-- For any finite index type `n` and any von Neumann regular ring `R`, `Matrix n n R` is
von Neumann regular. -/
instance isVonNeumannRegular_matrix (n R : Type*) [Fintype n] [DecidableEq n] [Ring R]
    [IsVonNeumannRegular R] : IsVonNeumannRegular (Matrix n n R) :=
  ⟨matrix_isRegular_of_isVonNeumannRegular n R⟩

/-- Every matrix ring over a field `F` is a regular semigroup. -/
theorem matrix_isRegular_of_field (n F : Type*) [Fintype n] [Field F] :
    IsRegularSemigroup (Matrix n n F) :=
  matrix_isRegular_of_isVonNeumannRegular n F

/-- Counterexample to Example 1(2) over arbitrary rings: `2 • 1 : Matrix (Fin 2) (Fin 2) ℤ`
has no inner inverse in `Matrix (Fin 2) (Fin 2) ℤ`, so `Matrix (Fin 2) (Fin 2) ℤ` is not
regular. -/
theorem matrix_int_two_not_regular : ¬ IsRegularSemigroup (Matrix (Fin 2) (Fin 2) ℤ) := by
  intro hreg
  obtain ⟨X, hX⟩ := hreg ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hX
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul] at h00
  omega

/-- The Hadamard (Schur) product equips `Matrix m n S` with a semigroup structure whenever
`S` is a semigroup. -/
@[instance_reducible]
def matrixHadamardSemigroup (m n S : Type*) [Semigroup S] : Semigroup (Matrix m n S) where
  mul := Matrix.hadamard
  mul_assoc A B C := Matrix.hadamard_assoc A B C

/-- Entrywise evaluation of the Hadamard semigroup product. -/
theorem matrixHadamardSemigroup_mul_apply {m n S : Type*} [Semigroup S]
    (A B : Matrix m n S) (i : m) (j : n) :
    let _ : Semigroup (Matrix m n S) := matrixHadamardSemigroup m n S
    (A * B) i j = A i j * B i j :=
  rfl

/-- The Kronecker product is associative modulo the canonical index reindexing
`Equiv.prodAssoc`. -/
theorem kronecker_assoc_reindexed {R l m n p q r : Type*} [Semigroup R]
    (A : Matrix l m R) (B : Matrix n p R) (D : Matrix q r R) :
    Matrix.reindex (Equiv.prodAssoc l n q) (Equiv.prodAssoc m p r)
        (Matrix.kroneckerMap (· * ·) (Matrix.kroneckerMap (· * ·) A B) D) =
      Matrix.kroneckerMap (· * ·) A (Matrix.kroneckerMap (· * ·) B D) :=
  Matrix.kroneckerMap_assoc₁ (· * ·) (· * ·) (· * ·) (· * ·) A B D mul_assoc

/-- Dimension obstruction for Kronecker multiplication on `M_n`: for `n = 2`, the Kronecker
product of two `2 × 2` matrices has `4 × 4` index cardinality (`4 ≠ 2`), so Kronecker
multiplication is not an internal binary operation on `Matrix (Fin 2) (Fin 2) R`. -/
theorem kronecker_fin_two_dimension_mismatch :
    Fintype.card (Fin 2 × Fin 2) ≠ Fintype.card (Fin 2) := by
  decide

end ExampleOneAndMatrixProducts

section OrderedSemigroups

/-- A binary relation `r` on a semigroup `S` defines an ordered semigroup structure if it is a
partial order compatible with left and right multiplication. -/
structure IsCompatiblePartialOrder (S : Type*) [Semigroup S] (r : S → S → Prop) : Prop where
  /-- `r` is a partial order. -/
  isPartialOrder : IsPartialOrder S r
  /-- Left multiplication preserves `r`. -/
  mul_left_mono : ∀ ⦃a b : S⦄, r a b → ∀ c : S, r (c * a) (c * b)
  /-- Right multiplication preserves `r`. -/
  mul_right_mono : ∀ ⦃a b : S⦄, r a b → ∀ c : S, r (a * c) (b * c)

/-- Package any compatible partial order on a semigroup `S` as a `PartialOrder` instance
together with `MulLeftMono` and `MulRightMono`. -/
@[instance_reducible]
def partialOrderOfCompatible {S : Type*} [Semigroup S] {r : S → S → Prop}
    (hr : IsCompatiblePartialOrder S r) : PartialOrder S where
  le := r
  le_refl := hr.isPartialOrder.toIsPreorder.refl
  le_trans := @fun _ _ _ h₁ h₂ ↦ hr.isPartialOrder.toIsPreorder.trans _ _ _ h₁ h₂
  le_antisymm := @fun _ _ h₁ h₂ ↦ hr.isPartialOrder.toAntisymm.antisymm _ _ h₁ h₂

/-- A compatible partial order induces `MulLeftMono` and `MulRightMono`. -/
theorem compatible_mul_mono {S : Type*} [Semigroup S] {r : S → S → Prop}
    (hr : IsCompatiblePartialOrder S r) :
    let _ : PartialOrder S := partialOrderOfCompatible hr
    MulLeftMono S ∧ MulRightMono S := by
  let _ : PartialOrder S := partialOrderOfCompatible hr
  exact ⟨⟨fun c _ _ hab ↦ hr.mul_left_mono hab c⟩, ⟨fun c _ _ hab ↦ hr.mul_right_mono hab c⟩⟩

/-- **Example 2**: The set `SetRel X X` of all binary relations on a set `X` is an ordered
semigroup under relation composition `SetRel.comp` (`○`) and subset inclusion `⊆`. -/
theorem setRel_isOrderedSemigroup (X : Type*) :
    let _ : Semigroup (SetRel X X) :=
      { mul := SetRel.comp
        mul_assoc := SetRel.comp_assoc }
    MulLeftMono (SetRel X X) ∧ MulRightMono (SetRel X X) := by
  let _ : Semigroup (SetRel X X) :=
    { mul := SetRel.comp
      mul_assoc := SetRel.comp_assoc }
  exact ⟨⟨fun _ _ _ hbc ↦ SetRel.comp_subset_comp_right hbc⟩,
    ⟨fun _ _ _ hab ↦ SetRel.comp_subset_comp_left hab⟩⟩

/-- Any type `S` carries the discrete (equality) partial order, making any semigroup on `S` an
ordered semigroup. -/
@[instance_reducible]
def discreteOrderedSemigroup (S : Type*) : PartialOrder S where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ _ := h₁

/-- Discrete equality order satisfies left and right multiplication monotonicity. -/
theorem discreteOrderedSemigroup_mono (S : Type*) [Semigroup S] :
    let _ : PartialOrder S := discreteOrderedSemigroup S
    MulLeftMono S ∧ MulRightMono S := by
  let _ : PartialOrder S := discreteOrderedSemigroup S
  exact ⟨⟨fun c _ _ h ↦ h ▸ rfl⟩, ⟨fun c _ _ h ↦ h ▸ rfl⟩⟩

/-- Paper's two-sided multiplier candidate `P₁` over a semigroup `S`:
`P₁ x y ↔ ∀ a b : S, r (a * x * b) (a * y * b)`. -/
def largestCompatibleOrder (S : Type*) [Mul S] (r : S → S → Prop) (x y : S) : Prop :=
  ∀ a b : S, r (a * x * b) (a * y * b)

/-- Definitional formula for `largestCompatibleOrder`. -/
theorem largestCompatibleOrder_def {S : Type*} [Mul S] (r : S → S → Prop) (x y : S) :
    largestCompatibleOrder S r x y ↔ ∀ a b : S, r (a * x * b) (a * y * b) :=
  Iff.rfl

/-- Characterization of `largestCompatibleOrder`. -/
@[simp, grind =]
theorem largestCompatibleOrder_iff {S : Type*} [Mul S] {r : S → S → Prop} {x y : S} :
    largestCompatibleOrder S r x y ↔ ∀ a b : S, r (a * x * b) (a * y * b) :=
  Iff.rfl

/-- Corrected definition of `P₁` for arbitrary semigroups using `WithOne S`:
`∀ a b : WithOne S, r' (a * x * b) (a * y * b)` where `WithOne.coe` embeds `S`. -/
def largestCompatibleOrderWithOne (S : Type*) [Mul S] (r : S → S → Prop) (x y : S) : Prop :=
  ∀ a b : WithOne S,
    WithOne.recOneCoe (WithOne.recOneCoe (r x y) (fun b' ↦ r (x * b') (y * b')) b)
      (fun a' ↦ WithOne.recOneCoe (r (a' * x) (a' * y))
        (fun b' ↦ r (a' * x * b') (a' * y * b')) b) a

/-- Definitional formula for `largestCompatibleOrderWithOne`. -/
theorem largestCompatibleOrderWithOne_def {S : Type*} [Mul S] (r : S → S → Prop) (x y : S) :
    largestCompatibleOrderWithOne S r x y ↔
      r x y ∧ (∀ a : S, r (a * x) (a * y)) ∧ (∀ b : S, r (x * b) (y * b)) ∧
        (∀ a b : S, r (a * x * b) (a * y * b)) := by
  refine ⟨fun h ↦ ⟨h 1 1, fun a ↦ h (↑a) 1, fun b ↦ h 1 (↑b), fun a b ↦ h (↑a) (↑b)⟩, ?_⟩
  rintro ⟨h0, hl, hr, hlr⟩ a b
  cases a using WithOne.recOneCoe with
  | one =>
    cases b using WithOne.recOneCoe with
    | one => exact h0
    | coe b' => exact hr b'
  | coe a' =>
    cases b using WithOne.recOneCoe with
    | one => exact hl a'
    | coe b' => exact hlr a' b'

/-- In any semigroup `S`, `largestCompatibleOrderWithOne` is the largest compatible partial order
contained in any given partial order `r`. -/
theorem largestCompatibleOrder_is_largest {S : Type*} [Semigroup S] {r : S → S → Prop}
    (hr : IsPartialOrder S r) :
    IsCompatiblePartialOrder S (largestCompatibleOrderWithOne S r) ∧
      (∀ x y : S, largestCompatibleOrderWithOne S r x y → r x y) ∧
      ∀ r' : S → S → Prop, IsCompatiblePartialOrder S r' →
        (∀ x y : S, r' x y → r x y) →
        ∀ x y : S, r' x y → largestCompatibleOrderWithOne S r x y := by
  have hrefl : ∀ x : S, largestCompatibleOrderWithOne S r x x := fun x ↦
    (largestCompatibleOrderWithOne_def r x x).mpr
      ⟨hr.toIsPreorder.refl x, fun _ ↦ hr.toIsPreorder.refl _, fun _ ↦ hr.toIsPreorder.refl _,
        fun _ _ ↦ hr.toIsPreorder.refl _⟩
  have htrans : ∀ x y z : S, largestCompatibleOrderWithOne S r x y →
      largestCompatibleOrderWithOne S r y z → largestCompatibleOrderWithOne S r x z := by
    intro x y z hxy hyz
    obtain ⟨h01, hl1, hr1, hlr1⟩ := (largestCompatibleOrderWithOne_def r x y).mp hxy
    obtain ⟨h02, hl2, hr2, hlr2⟩ := (largestCompatibleOrderWithOne_def r y z).mp hyz
    exact (largestCompatibleOrderWithOne_def r x z).mpr
      ⟨hr.toIsPreorder.trans x y z h01 h02,
        fun a ↦ hr.toIsPreorder.trans _ _ _ (hl1 a) (hl2 a),
        fun b ↦ hr.toIsPreorder.trans _ _ _ (hr1 b) (hr2 b),
        fun a b ↦ hr.toIsPreorder.trans _ _ _ (hlr1 a b) (hlr2 a b)⟩
  have hanti : ∀ x y : S, largestCompatibleOrderWithOne S r x y →
      largestCompatibleOrderWithOne S r y x → x = y := fun x y hxy hyx ↦
    hr.toAntisymm.antisymm x y
      ((largestCompatibleOrderWithOne_def r x y).mp hxy).1
      ((largestCompatibleOrderWithOne_def r y x).mp hyx).1
  have hpo : IsPartialOrder S (largestCompatibleOrderWithOne S r) :=
    { toIsPreorder := { refl := hrefl, trans := htrans }, antisymm := hanti }
  refine ⟨⟨hpo, ?_, ?_⟩, ?_, ?_⟩
  · intro x y hxy c
    obtain ⟨_, hl, _, hlr⟩ := (largestCompatibleOrderWithOne_def r x y).mp hxy
    refine (largestCompatibleOrderWithOne_def r (c * x) (c * y)).mpr
      ⟨hl c, fun a ↦ ?_, fun b ↦ ?_, fun a b ↦ ?_⟩
    · simpa only [mul_assoc] using hl (a * c)
    · simpa only [mul_assoc] using hlr c b
    · simpa only [mul_assoc] using hlr (a * c) b
  · intro x y hxy c
    obtain ⟨_, _, hr', hlr⟩ := (largestCompatibleOrderWithOne_def r x y).mp hxy
    refine (largestCompatibleOrderWithOne_def r (x * c) (y * c)).mpr
      ⟨hr' c, fun a ↦ by simpa only [mul_assoc] using hlr a c, fun b ↦ ?_, fun a b ↦ ?_⟩
    · simpa only [mul_assoc] using hr' (c * b)
    · simpa only [mul_assoc] using hlr a (c * b)
  · intro x y hxy
    exact ((largestCompatibleOrderWithOne_def r x y).mp hxy).1
  · intro r' hr' hsub x y hxy
    refine (largestCompatibleOrderWithOne_def r x y).mpr
      ⟨hsub x y hxy, fun a ↦ hsub _ _ (hr'.mul_left_mono hxy a),
        fun b ↦ hsub _ _ (hr'.mul_right_mono hxy b),
        fun a b ↦ hsub _ _ (hr'.mul_right_mono (hr'.mul_left_mono hxy a) b)⟩

/-- Over any monoid `M`, the paper's literal formula `largestCompatibleOrder M r` coincides with
`largestCompatibleOrderWithOne M r`, hence is the largest compatible partial order inside `r`. -/
theorem largestCompatibleOrderMonoid_is_largest {M : Type*} [Monoid M] {r : M → M → Prop}
    (hr : IsPartialOrder M r) :
    IsCompatiblePartialOrder M (largestCompatibleOrder M r) ∧
      (∀ x y : M, largestCompatibleOrder M r x y → r x y) ∧
      ∀ r' : M → M → Prop, IsCompatiblePartialOrder M r' →
        (∀ x y : M, r' x y → r x y) →
        ∀ x y : M, r' x y → largestCompatibleOrder M r x y := by
  have heq : largestCompatibleOrder M r = largestCompatibleOrderWithOne M r := by
    ext x y
    rw [largestCompatibleOrder_iff, largestCompatibleOrderWithOne_def]
    refine ⟨fun h ↦ ⟨by simpa only [one_mul, mul_one] using h 1 1,
      fun a ↦ by simpa only [mul_one] using h a 1,
      fun b ↦ by simpa only [one_mul] using h 1 b, h⟩, fun h a b ↦ h.2.2.2 a b⟩
  simpa only [heq] using largestCompatibleOrder_is_largest hr

/-- Two-element zero semigroup on `Bool` (`a * b = false` for all `a, b`), illustrating the
failure of the literal `P₁` formula for non-unital semigroups. -/
local instance instTwoElemZeroSemigroup : Semigroup Bool where
  mul _ _ := false
  mul_assoc _ _ _ := rfl

/-- Counterexample for non-unital semigroups: on the two-element zero semigroup on `Bool` with the
equality partial order `P = (· = ·)`, the paper's formula `P₁(x, y) ↔ ∀ a b, a * x * b = a * y * b`
holds for `(false, true)`, so `P₁` is neither contained in `P` nor antisymmetric. -/
theorem twoElemZero_largestCompatible_not_suborder :
    let _ : Semigroup Bool := instTwoElemZeroSemigroup
    largestCompatibleOrder Bool Eq false true ∧
      largestCompatibleOrder Bool Eq true false ∧
      false ≠ true := by
  let _ : Semigroup Bool := instTwoElemZeroSemigroup
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, Bool.false_ne_true⟩

end OrderedSemigroups

section SInvariantAndSubsemigroups

/-- Wrapper type carrying the `s`-invariant semigroup operation `x *ₛ y := x * s * y` and the
underlying partial order of `S`. -/
@[ext]
structure SInvariant {S : Type*} (s : S) where
  /-- The underlying element of `S`. -/
  val : S

/-- Equivalence between `SInvariant s` and `S`. -/
def sInvariantEquiv {S : Type*} (s : S) : SInvariant s ≃ S where
  toFun := SInvariant.val
  invFun := SInvariant.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem sInvariantEquiv_apply {S : Type*} {s : S} (x : SInvariant s) :
    sInvariantEquiv s x = x.val :=
  rfl

@[simp]
theorem sInvariantEquiv_symm_apply {S : Type*} {s : S} (x : S) :
    (sInvariantEquiv s).symm x = ⟨x⟩ :=
  rfl

/-- **Lemma 2 (semigroup part)**: `(S, fun x y ↦ x * s * y)` is a semigroup. -/
@[instance_reducible]
def SInvariant.instSemigroup {S : Type*} [Semigroup S] (s : S) : Semigroup (SInvariant s) where
  mul x y := ⟨x.val * s * y.val⟩
  mul_assoc x y z := by
    ext
    change (x.val * s * y.val) * s * z.val = x.val * s * (y.val * s * z.val)
    simp only [mul_assoc]

/-- Evaluation of multiplication in the `s`-invariant semigroup. -/
@[simp]
theorem SInvariant.mul_val {S : Type*} [Semigroup S] {s : S} (x y : SInvariant s) :
    let _ : Semigroup (SInvariant s) := SInvariant.instSemigroup s
    (x * y).val = x.val * s * y.val :=
  rfl

/-- Inherited partial order on `SInvariant s`. -/
@[instance_reducible]
def SInvariant.instPartialOrder {S : Type*} [PartialOrder S] (s : S) :
    PartialOrder (SInvariant s) :=
  PartialOrder.lift SInvariant.val (fun _ _ h ↦ SInvariant.ext h)

@[simp]
theorem SInvariant.le_iff {S : Type*} [PartialOrder S] {s : S} {x y : SInvariant s} :
    let _ : PartialOrder (SInvariant s) := SInvariant.instPartialOrder s
    x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

/-- **Lemma 2 (left compatibility)**: If `(S, *, ≤)` is an ordered semigroup, then the
`s`-invariant `(S, x * s * y, ≤)` is left-monotone. -/
theorem SInvariant.mul_left_mono {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S]
    (s : S) :
    let _ : Semigroup (SInvariant s) := SInvariant.instSemigroup s
    let _ : PartialOrder (SInvariant s) := SInvariant.instPartialOrder s
    MulLeftMono (SInvariant s) :=
  let _ : Semigroup (SInvariant s) := SInvariant.instSemigroup s
  let _ : PartialOrder (SInvariant s) := SInvariant.instPartialOrder s
  ⟨fun c _ _ hab ↦ by
    simpa only [SInvariant.le_iff, SInvariant.mul_val, mul_assoc] using
      mul_le_mul_right (α := S) (SInvariant.le_iff.mp hab) (c.val * s)⟩

/-- **Lemma 2 (right compatibility)**: If `(S, *, ≤)` is an ordered semigroup, then the
`s`-invariant `(S, x * s * y, ≤)` is right-monotone. -/
theorem SInvariant.mul_right_mono {S : Type*} [Semigroup S] [PartialOrder S] [MulRightMono S]
    (s : S) :
    let _ : Semigroup (SInvariant s) := SInvariant.instSemigroup s
    let _ : PartialOrder (SInvariant s) := SInvariant.instPartialOrder s
    MulRightMono (SInvariant s) :=
  let _ : Semigroup (SInvariant s) := SInvariant.instSemigroup s
  let _ : PartialOrder (SInvariant s) := SInvariant.instPartialOrder s
  ⟨fun c _ _ hab ↦ by
    simpa only [SInvariant.le_iff, SInvariant.mul_val, mul_assoc] using
      mul_le_mul_left (α := S) (SInvariant.le_iff.mp hab) (s * c.val)⟩

/-- **Definition 4**: A nonempty subset `A` of an ordered semigroup `S` is a subsemigroup if it is
closed under multiplication (`Subsemigroup S`), inheriting both the semigroup operation and the
compatible partial order. -/
@[ext]
structure OrderedSubsemigroup (S : Type*) [Semigroup S] [PartialOrder S] where
  /-- The underlying multiplicative subsemigroup. -/
  toSubsemigroup : Subsemigroup S
  /-- Nonemptiness requirement from Definition 4. -/
  nonempty' : (toSubsemigroup : Set S).Nonempty

/-- Every nonempty subsemigroup inherits a semigroup and compatible partial order structure. -/
@[instance_reducible]
def OrderedSubsemigroup.instPartialOrder {S : Type*} [Semigroup S] [PartialOrder S]
    (A : OrderedSubsemigroup S) : PartialOrder A.toSubsemigroup :=
  inferInstance

/-- Multiplication on an ordered subsemigroup remains monotone on both sides. -/
theorem OrderedSubsemigroup.ordered_mono {S : Type*} [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] (A : OrderedSubsemigroup S) :
    MulLeftMono A.toSubsemigroup ∧ MulRightMono A.toSubsemigroup :=
  ⟨⟨fun c _ _ h ↦ Subtype.coe_le_coe.mpr (mul_le_mul_right (α := S) (Subtype.coe_le_coe.mp h) c.1)⟩,
   ⟨fun c _ _ h ↦ Subtype.coe_le_coe.mpr (mul_le_mul_left (α := S) (Subtype.coe_le_coe.mp h) c.1)⟩⟩

/-- Concrete non-vacuity witness for `OrderedSubsemigroup` on `(ℤ, *, ≤)` using positive
integers. -/
theorem exists_orderedSubsemigroup_int_pos :
    ∃ A : OrderedSubsemigroup ℤ, (1 : ℤ) ∈ A.toSubsemigroup :=
  ⟨{ toSubsemigroup :=
      { carrier := {n : ℤ | 0 < n}
        mul_mem' := fun ha hb ↦ by
          rw [Set.mem_ofPred_eq] at ha hb ⊢
          exact mul_pos ha hb }
     nonempty' := ⟨1, by change (0 : ℤ) < 1; omega⟩ }, by change (0 : ℤ) < 1; omega⟩

end SInvariantAndSubsemigroups

end Papers.arxiv_2306_04603
