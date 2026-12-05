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

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Defs.Unbundled
public import Papers.arxiv_2306_04603.Preliminaries

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Matrix Orders: Entrywise, Conrad, Left Star, and Right Star Orderings

This module formalizes Section 2, Subsection 2.1, and Subsection 2.2 of P. G. Romeo and
Sathi P H, *Some ordered matrix semigroups* (`arXiv:2306.04603v1`), covering entrywise orders on
$M_n(\mathbb{R})$ and $M_n(\mathbb{Z}_+)$, Abian's partial order, Conrad's relation, the
Burgess–Raphael theorem, Lemma 4 (repaired to semiprime rings), and the left and right star orders
(Lemmas 5 and 6 with sharp conditions and counterexamples).

## Main declarations

- `Papers.arxiv_2306_04603.matrix_real_entrywise_not_orderedSemigroup`,
  `Papers.arxiv_2306_04603.matrix_nat_entrywise_isOrderedSemigroup`: failure of entrywise
  monotonicity on $M_n(\mathbb{R})$ and entrywise ordered semigroup structure on
  $M_n(\mathbb{N})$ (Lemma 3).
- `Papers.arxiv_2306_04603.AbianRel`, `Papers.arxiv_2306_04603.ConradRel`,
  `Papers.arxiv_2306_04603.conradRel_isPartialOrder_iff_isWeaklySeparative`,
  `Papers.arxiv_2306_04603.isSemiprimeRing_iff_isWeaklySeparative`,
  `Papers.arxiv_2306_04603.conradRel_matrix_isCompatiblePartialOrder_iff`,
  `Papers.arxiv_2306_04603.conradRel_zmod4_fin_two_counterexample`: Abian and Conrad
  relations, Burgess–Raphael characterization, exact semiprime characterization of Lemma 4, and
  counterexample over `ZMod 4`.
- `Papers.arxiv_2306_04603.LeftStarLE`, `Papers.arxiv_2306_04603.RightStarLE`,
  `Papers.arxiv_2306_04603.leftStarLE_isPartialOrder`,
  `Papers.arxiv_2306_04603.rightStarLE_isPartialOrder`,
  `Papers.arxiv_2306_04603.leftStarLE_zmod2_not_antisymm`,
  `Papers.arxiv_2306_04603.leftStarLE_zmod5_not_antisymm`,
  `Papers.arxiv_2306_04603.leftStarLE_real_fin_two_not_mul_compat`,
  `Papers.arxiv_2306_04603.leftStarLE_complex_fin_two_not_mul_compat`: left and right star orders,
  sharp partial-order proofs over star-ordered rings with proper star, failure of antisymmetry
  over `ZMod 2` and `ZMod 5`, and failure of multiplicative compatibility over $\mathbb{R}$ and
  $\mathbb{C}$ for $n \ge 2$ together with sharp unit/isometry invariance results.

## Source correspondence

- `main.tex`, Section 2, §2.1, §2.2 (lines 126–208):
  - Entrywise order on `M_n(ℝ)` and Lemma 3 on `M_n(ℤ_+)` (lines 128–144):
    `matrix_real_entrywise_not_orderedSemigroup`, `matrix_entrywise_mul_mono_of_nonneg`,
    `matrix_nat_entrywise_isOrderedSemigroup`.
  - Abian and Conrad orders, Burgess–Raphael, and Lemma 4 (lines 146–165):
    `AbianRel`, `abianRel_iff_conradRel`, `abianRel_isCompatiblePartialOrder`, `ConradRel`,
    `conradRel_isPartialOrder_iff_isWeaklySeparative`,
    `isSemiprimeRing_iff_isWeaklySeparative`, `conradRel_matrix_isCompatiblePartialOrder_iff`,
    `conradRel_matrix_of_isSemiprimeRing`, `conradRel_matrix_of_isVonNeumannRegular`,
    `conradRel_zmod4_fin_two_counterexample`.
  - Left star and right star orders, Lemma 5, and Lemma 6 (lines 168–208):
    `LeftStarLE`, `RightStarLE`, `leftStarLE_iff_exists_mul`,
    `leftStarLE_iff_linearMap_range_le`, `leftStarLE_isPartialOrder`,
    `rightStarLE_isPartialOrder`, `leftStarLE_zmod2_not_antisymm`,
    `leftStarLE_zmod5_not_antisymm`, `leftStarLE_real_fin_two_not_mul_compat`,
    `leftStarLE_complex_fin_two_not_mul_compat`, `rightStarLE_real_fin_two_not_mul_compat`,
    `leftStarLE_fin_one_mul_compat`, `leftStarLE_mul_left_of_isometry`,
    `leftStarLE_mul_right_of_isUnit`.

## Formalization notes

- Lemma 4 (line 158) states that Conrad's relation on $M_n(R)$ is a compatible partial order for
  arbitrary rings $R$. This holds if and only if $R$ is semiprime
  (`conradRel_matrix_isCompatiblePartialOrder_iff`) and fails over $\mathbb{Z}/4\mathbb{Z}$
  (`conradRel_zmod4_fin_two_counterexample`).
- Lemma 5 (line 178) claims the left and right star orders are partial orders on $M_n(R)$ for any
  ring $R$. Antisymmetry fails without a proper star order, even over $\mathbb{Z}/2\mathbb{Z}$
  (`leftStarLE_zmod2_not_antisymm`) or $\mathbb{Z}/5\mathbb{Z}$ (`leftStarLE_zmod5_not_antisymm`),
  while the lemma holds over any star-ordered ring with proper star (`leftStarLE_isPartialOrder`,
  `rightStarLE_isPartialOrder`).
- Lemma 6 (line 192) claims $M_n(R)$ is an ordered semigroup under the left (and right) star
  ordering. Both left and right compatibility fail even over $\mathbb{R}$ and $\mathbb{C}$ for
  $n \ge 2$ (`leftStarLE_real_fin_two_not_mul_compat`,
  `rightStarLE_real_fin_two_not_mul_compat`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2306_04603

section EntrywiseOrders

/-- Entrywise partial order on `Matrix m n α` for any `[PartialOrder α]`. -/
@[instance_reducible]
def entrywisePartialOrder {m n α : Type*} [PartialOrder α] : PartialOrder (Matrix m n α) :=
  Pi.partialOrder

/-- Entrywise multiplication monotonicity holds for matrices over any ordered semiring whose
elements are all nonnegative (for example `ℕ`). -/
theorem matrix_entrywise_mul_mono_of_nonneg {n R : Type*} [Fintype n] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] (hnonneg : ∀ r : R, 0 ≤ r) :
    let _ : PartialOrder (Matrix n n R) := entrywisePartialOrder
    MulLeftMono (Matrix n n R) ∧ MulRightMono (Matrix n n R) := by
  let _ : PartialOrder (Matrix n n R) := entrywisePartialOrder
  refine ⟨⟨fun C A B hAB i j ↦ ?_⟩, ⟨fun C A B hAB i j ↦ ?_⟩⟩
  · simp only [Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hAB k j) (hnonneg (C i k))
  · exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hAB i k) (hnonneg (C k j))

/-- **Lemma 3**: `Matrix n n ℕ` under matrix multiplication and entrywise `≤` is an ordered
semigroup. -/
theorem matrix_nat_entrywise_isOrderedSemigroup (n : Type*) [Fintype n] :
    let _ : PartialOrder (Matrix n n ℕ) := entrywisePartialOrder
    MulLeftMono (Matrix n n ℕ) ∧ MulRightMono (Matrix n n ℕ) :=
  matrix_entrywise_mul_mono_of_nonneg (fun _ ↦ Nat.zero_le _)

/-- Entrywise order on `Matrix n n ℝ` fails left (and right) multiplication monotonicity whenever
`Nonempty n`. -/
theorem matrix_real_entrywise_not_orderedSemigroup (n : Type*) [Fintype n] [Nonempty n] :
    let _ : PartialOrder (Matrix n n ℝ) := entrywisePartialOrder
    ¬ MulLeftMono (Matrix n n ℝ) ∧ ¬ MulRightMono (Matrix n n ℝ) := by
  let _ : PartialOrder (Matrix n n ℝ) := entrywisePartialOrder
  let i₀ : n := Classical.arbitrary n
  let A : Matrix n n ℝ := Matrix.of fun _ _ ↦ 0
  let B : Matrix n n ℝ := Matrix.of fun _ _ ↦ 1
  let C : Matrix n n ℝ := Matrix.of fun _ _ ↦ -1
  have hAB : A ≤ B := fun i j ↦ by norm_num [A, B]
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro hl
    have hmul : (C * A) i₀ i₀ ≤ (C * B) i₀ i₀ := (hl.elim C hAB) i₀ i₀
    simp only [Matrix.mul_apply, A, B, C, Matrix.of_apply, mul_zero, mul_one,
      Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg_one] at hmul
    linarith
  · intro hr
    have hmul : (A * C) i₀ i₀ ≤ (B * C) i₀ i₀ := (hr.elim C hAB) i₀ i₀
    simp only [Matrix.mul_apply, A, B, C, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_neg_one] at hmul
    linarith

end EntrywiseOrders

section AbianAndConrad

/-- Abian's relation on a ring `R`: `a ≤ b ↔ ∀ r : R, a * r * b = a * r * a`. -/
def AbianRel (R : Type*) [Ring R] (a b : R) : Prop :=
  ∀ r : R, a * r * b = a * r * a

/-- Definitional formula for `AbianRel`. -/
theorem abianRel_def {R : Type*} [Ring R] (a b : R) :
    AbianRel R a b ↔ ∀ r : R, a * r * b = a * r * a :=
  Iff.rfl

/-- Characterization of `AbianRel`. -/
@[simp, grind =]
theorem abianRel_iff {R : Type*} [Ring R] {a b : R} :
    AbianRel R a b ↔ ∀ r : R, a * r * b = a * r * a :=
  Iff.rfl

/-- Conrad's relation on a semigroup `S`:
`a ρ b ↔ ∀ s : S, a * s * a = a * s * b ∧ a * s * b = b * s * a`. -/
def ConradRel (S : Type*) [Mul S] (a b : S) : Prop :=
  ∀ s : S, a * s * a = a * s * b ∧ a * s * b = b * s * a

/-- Definitional formula for `ConradRel`. -/
theorem conradRel_def {S : Type*} [Mul S] (a b : S) :
    ConradRel S a b ↔ ∀ s : S, a * s * a = a * s * b ∧ a * s * b = b * s * a :=
  Iff.rfl

/-- Characterization of `ConradRel`. -/
@[simp, grind =]
theorem conradRel_iff {S : Type*} [Mul S] {a b : S} :
    ConradRel S a b ↔ ∀ s : S, a * s * a = a * s * b ∧ a * s * b = b * s * a :=
  Iff.rfl

/-- Reflexivity of `ConradRel` in any `Mul` type. -/
theorem conradRel_refl {S : Type*} [Mul S] (a : S) : ConradRel S a a :=
  fun _ ↦ ⟨rfl, rfl⟩

/-- Left multiplicative compatibility of `ConradRel` in any `Semigroup`. -/
theorem conradRel_mul_left {S : Type*} [Semigroup S] {a b : S} (h : ConradRel S a b) (c : S) :
    ConradRel S (c * a) (c * b) := fun s ↦ by
  have hsc := h (s * c)
  constructor <;> simp only [mul_assoc]
  · exact congrArg (c * ·) (by simpa only [mul_assoc] using hsc.1)
  · exact congrArg (c * ·) (by simpa only [mul_assoc] using hsc.2)

/-- Right multiplicative compatibility of `ConradRel` in any `Semigroup`. -/
theorem conradRel_mul_right {S : Type*} [Semigroup S] {a b : S} (h : ConradRel S a b) (c : S) :
    ConradRel S (a * c) (b * c) := fun s ↦ by
  have hcs := h (c * s)
  constructor
  · have h1 := congrArg (· * c) hcs.1
    simpa only [mul_assoc] using h1
  · have h2 := congrArg (· * c) hcs.2
    simpa only [mul_assoc] using h2

private lemma conradRel_trans_step_left {S : Type*} [Semigroup S] {a b c : S}
    (hab : ConradRel S a b) (hbc : ConradRel S b c) (s p : S) :
    (a * s * c) * p * (a * s * a) = (a * s * a) * p * (a * s * a) := by
  calc
    (a * s * c) * p * (a * s * a)
        = (a * (s * c * p) * a) * s * a := by simp only [mul_assoc]
    _ = (b * (s * c * p) * a) * s * a := by
        rw [(hab (s * c * p)).1, (hab (s * c * p)).2]
    _ = (b * s * c) * p * (a * s * a) := by simp only [mul_assoc]
    _ = (b * s * b) * p * (a * s * a) := by rw [← (hbc s).1]
    _ = b * s * (b * p * a) * s * b := by rw [(hab s).1]; simp only [mul_assoc]
    _ = b * s * (a * p * a) * s * b := by rw [← (hab p).2, ← (hab p).1]
    _ = (b * s * a) * p * (a * s * b) := by simp only [mul_assoc]
    _ = (a * s * a) * p * (a * s * a) := by rw [← (hab s).2, ← (hab s).1]

private lemma conradRel_trans_step_right {S : Type*} [Semigroup S] {a b c : S}
    (hab : ConradRel S a b) (hbc : ConradRel S b c) (s p : S) :
    (a * s * a) * p * (a * s * c) = (a * s * a) * p * (a * s * a) := by
  calc
    (a * s * a) * p * (a * s * c)
        = (b * s * a) * p * (a * s * c) := by rw [(hab s).1, (hab s).2]
    _ = b * s * (a * p * a) * s * c := by simp only [mul_assoc]
    _ = b * s * (a * p * b) * s * c := by rw [(hab p).1]
    _ = (b * s * a) * p * (b * s * c) := by simp only [mul_assoc]
    _ = (b * s * a) * p * (b * s * b) := by rw [← (hbc s).1]
    _ = a * (s * b * p * b * s) * b := by rw [← (hab s).2]; simp only [mul_assoc]
    _ = a * (s * b * p * b * s) * a := by rw [← (hab (s * b * p * b * s)).1]
    _ = (a * s * b) * p * (b * s * a) := by simp only [mul_assoc]
    _ = (a * s * a) * p * (a * s * a) := by rw [← (hab s).1, ← (hab s).2, ← (hab s).1]

private lemma conradRel_trans_step_sq {S : Type*} [Semigroup S] {a b c : S}
    (hab : ConradRel S a b) (hbc : ConradRel S b c) (s p : S) :
    (a * s * c) * p * (a * s * c) = (a * s * a) * p * (a * s * a) := by
  calc
    (a * s * c) * p * (a * s * c)
        = (a * (s * c * p) * a) * s * c := by simp only [mul_assoc]
    _ = (b * (s * c * p) * a) * s * c := by
        rw [(hab (s * c * p)).1, (hab (s * c * p)).2]
    _ = (b * s * c) * p * (a * s * c) := by simp only [mul_assoc]
    _ = (b * s * b) * p * (a * s * c) := by rw [← (hbc s).1]
    _ = (b * (s * b * p) * a) * s * c := by simp only [mul_assoc]
    _ = (a * (s * b * p) * b) * s * c := by rw [← (hab (s * b * p)).2]
    _ = (a * s * b) * p * (b * s * c) := by simp only [mul_assoc]
    _ = (a * s * b) * p * (b * s * b) := by rw [← (hbc s).1]
    _ = a * (s * b * p * b * s) * b := by simp only [mul_assoc]
    _ = a * (s * b * p * b * s) * a := by rw [← (hab (s * b * p * b * s)).1]
    _ = (a * s * b) * p * (b * s * a) := by simp only [mul_assoc]
    _ = (a * s * a) * p * (a * s * a) := by rw [← (hab s).1, ← (hab s).2, ← (hab s).1]

private lemma conradRel_trans_symm_left {S : Type*} [Semigroup S] {a b c : S}
    (hab : ConradRel S a b) (hbc : ConradRel S b c) (s p : S) :
    (c * s * a) * p * (a * s * a) = (a * s * a) * p * (a * s * a) := by
  calc
    (c * s * a) * p * (a * s * a)
        = c * s * (a * p * a) * s * a := by simp only [mul_assoc]
    _ = c * s * (b * p * a) * s * a := by rw [(hab p).1, (hab p).2]
    _ = (c * s * b) * p * (a * s * a) := by simp only [mul_assoc]
    _ = (b * s * c) * p * (a * s * a) := by rw [(hbc s).2]
    _ = (b * s * b) * p * (a * s * a) := by rw [← (hbc s).1]
    _ = b * s * (b * p * a) * s * b := by rw [(hab s).1]; simp only [mul_assoc]
    _ = b * s * (a * p * a) * s * b := by rw [← (hab p).2, ← (hab p).1]
    _ = (b * s * a) * p * (a * s * b) := by simp only [mul_assoc]
    _ = (a * s * a) * p * (a * s * a) := by rw [← (hab s).2, ← (hab s).1]

private lemma conradRel_trans_symm_right {S : Type*} [Semigroup S] {a b c : S}
    (hab : ConradRel S a b) (hbc : ConradRel S b c) (s p : S) :
    (a * s * a) * p * (c * s * a) = (a * s * a) * p * (a * s * a) := by
  calc
    (a * s * a) * p * (c * s * a)
        = a * s * (a * (p * c * s) * a) := by simp only [mul_assoc]
    _ = a * s * (a * (p * c * s) * b) := by rw [(hab (p * c * s)).1]
    _ = (a * s * a) * p * (c * s * b) := by simp only [mul_assoc]
    _ = (a * s * a) * p * (b * s * b) := by rw [← (hbc s).2, ← (hbc s).1]
    _ = (a * s * b) * p * (b * s * b) := by rw [(hab s).1]
    _ = a * (s * b * p * b * s) * b := by simp only [mul_assoc]
    _ = a * (s * b * p * b * s) * a := by rw [← (hab (s * b * p * b * s)).1]
    _ = (a * s * b) * p * (b * s * a) := by simp only [mul_assoc]
    _ = (a * s * a) * p * (a * s * a) := by rw [← (hab s).1, ← (hab s).2, ← (hab s).1]

private lemma conradRel_trans_symm_sq {S : Type*} [Semigroup S] {a b c : S}
    (hab : ConradRel S a b) (hbc : ConradRel S b c) (s p : S) :
    (c * s * a) * p * (c * s * a) = (a * s * a) * p * (a * s * a) := by
  calc
    (c * s * a) * p * (c * s * a)
        = (c * s * a) * p * (c * s * b) := by
          have h1 : a * (p * c * s) * a = a * (p * c * s) * b := (hab (p * c * s)).1
          have h1' : (c * s * a) * p * (c * s * a) = (c * s * a) * p * (c * s * b) := by
            simpa only [mul_assoc] using congrArg ((c * s) * ·) h1
          exact h1'
    _ = (c * s * a) * p * (b * s * b) := by
          have h2 : c * s * b = b * s * b := (hbc s).2.symm.trans (hbc s).1.symm
          simpa only [mul_assoc] using congrArg ((c * s * a) * p * ·) h2
    _ = c * s * (a * (p * b * s) * b) := by simp only [mul_assoc]
    _ = c * s * (b * (p * b * s) * a) := by rw [(hab (p * b * s)).2]
    _ = (c * s * b) * p * (b * s * a) := by simp only [mul_assoc]
    _ = (b * s * b) * p * (b * s * a) := by
          have h3 : c * s * b = b * s * b := (hbc s).2.symm.trans (hbc s).1.symm
          rw [h3]
    _ = (b * s * b) * p * (a * s * b) := by rw [← (hab s).2]
    _ = b * s * (b * p * a) * s * b := by simp only [mul_assoc]
    _ = b * s * (a * p * a) * s * b := by rw [← (hab p).2, ← (hab p).1]
    _ = (b * s * a) * p * (a * s * b) := by simp only [mul_assoc]
    _ = (a * s * a) * p * (a * s * a) := by rw [← (hab s).2, ← (hab s).1]

private lemma conradRel_trans_aux {S : Type*} [Semigroup S] {a b c : S}
    (hab : ConradRel S a b) (hbc : ConradRel S b c) (s : S) :
    let u : S := a * s * c
    let v : S := c * s * a
    let w : S := a * s * a
    (∀ p : S, w * p * w = w * p * u ∧ w * p * u = u * p * w ∧ u * p * w = u * p * u) ∧
      (∀ p : S, w * p * w = w * p * v ∧ w * p * v = v * p * w ∧ v * p * w = v * p * v) := by
  refine ⟨fun p ↦ ⟨?_, ?_, ?_⟩, fun p ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (conradRel_trans_step_right hab hbc s p).symm
  · exact (conradRel_trans_step_right hab hbc s p).trans
      (conradRel_trans_step_left hab hbc s p).symm
  · exact (conradRel_trans_step_left hab hbc s p).trans
      (conradRel_trans_step_sq hab hbc s p).symm
  · exact (conradRel_trans_symm_right hab hbc s p).symm
  · exact (conradRel_trans_symm_right hab hbc s p).trans
      (conradRel_trans_symm_left hab hbc s p).symm
  · exact (conradRel_trans_symm_left hab hbc s p).trans
      (conradRel_trans_symm_sq hab hbc s p).symm

/-- **Burgess–Raphael theorem**: Conrad's relation `ConradRel S` on a semigroup `S` is a partial
order if and only if `S` is weakly separative. -/
theorem conradRel_isPartialOrder_iff_isWeaklySeparative (S : Type*) [Semigroup S] :
    IsPartialOrder S (ConradRel S) ↔ IsWeaklySeparative S := by
  refine ⟨fun hpo a b hab ↦ hpo.toAntisymm.antisymm a b ?_ ?_, fun hws ↦ ?_⟩
  · exact fun s ↦ ⟨(hab s).1, (hab s).2.1⟩
  · exact fun s ↦ ⟨(hab s).2.2.symm, (hab s).2.1.symm⟩
  · have hanti : ∀ a b : S, ConradRel S a b → ConradRel S b a → a = b := fun a b hab hba ↦
      hws a b fun s ↦ ⟨(hab s).1, (hab s).2, (hba s).1.symm⟩
    have htrans : ∀ a b c : S, ConradRel S a b → ConradRel S b c → ConradRel S a c := by
      intro a b c hab hbc s
      obtain ⟨h1, h2⟩ := conradRel_trans_aux hab hbc s
      have hac : a * s * a = a * s * c := hws _ _ h1
      have hca : a * s * a = c * s * a := hws _ _ h2
      exact ⟨hac, hac.symm.trans hca⟩
    exact { toIsPreorder := { refl := conradRel_refl, trans := htrans }, antisymm := hanti }

/-- `ConradRel S` is a compatible partial order on a semigroup `S` if and only if `S` is weakly
separative. -/
theorem conradRel_isCompatiblePartialOrder_iff (S : Type*) [Semigroup S] :
    IsCompatiblePartialOrder S (ConradRel S) ↔ IsWeaklySeparative S :=
  ⟨fun h ↦ (conradRel_isPartialOrder_iff_isWeaklySeparative S).mp h.isPartialOrder,
   fun h ↦
     { isPartialOrder := (conradRel_isPartialOrder_iff_isWeaklySeparative S).mpr h
       mul_left_mono := fun _ _ hab c ↦ conradRel_mul_left hab c
       mul_right_mono := fun _ _ hab c ↦ conradRel_mul_right hab c }⟩

/-- Over any semiprime ring `R`, Abian's relation `AbianRel R` coincides with Conrad's relation
`ConradRel R`. -/
theorem abianRel_iff_conradRel {R : Type*} [Ring R] [IsSemiprimeRing R] {a b : R} :
    AbianRel R a b ↔ ConradRel R a b := by
  refine ⟨fun hab s ↦ ⟨(hab s).symm, ?_⟩, fun h r ↦ (h r).1.symm⟩
  have heq : a * s * a = b * s * a := by
    rw [← sub_eq_zero]
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp ‹_›) (a * s * a - b * s * a) fun r ↦ ?_
    have har : a * r * b = a * r * a := hab r
    have h1 : a * r * a - a * r * b = 0 := sub_eq_zero.mpr har.symm
    calc
      (a * s * a - b * s * a) * r * (a * s * a - b * s * a)
          = (a * s - b * s) * ((a * r * a - a * r * b) * (s * a)) := by
            simp only [sub_mul, mul_sub, mul_assoc]
      _ = 0 := by rw [h1, zero_mul, mul_zero]
  exact (hab s).trans heq

/-- Abian's relation on a semiprime ring `R` is a compatible partial order under multiplication. -/
theorem abianRel_isCompatiblePartialOrder (R : Type*) [Ring R] [IsSemiprimeRing R] :
    IsCompatiblePartialOrder R (AbianRel R) := by
  have hiso : AbianRel R = ConradRel R := funext₂ fun _ _ ↦ propext abianRel_iff_conradRel
  have hws : IsWeaklySeparative R := by
    intro a b hab
    rw [← sub_eq_zero]
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp ‹_›) (a - b) fun r ↦ ?_
    have hr := hab r
    calc
      (a - b) * r * (a - b) = (a * r * a - a * r * b) - (b * r * a - b * r * b) := by
        simp only [sub_mul, mul_sub]
        abel
      _ = 0 := by rw [hr.1, hr.2.2, sub_self, sub_self, sub_self]
  rw [hiso]
  exact (conradRel_isCompatiblePartialOrder_iff R).mpr hws

/-- A unital ring `R` is semiprime if and only if its multiplicative semigroup is weakly
separative. -/
theorem isSemiprimeRing_iff_isWeaklySeparative (R : Type*) [Ring R] :
    IsSemiprimeRing R ↔ IsWeaklySeparative R := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨fun hsp a b hab ↦ ?_, fun hws a ha ↦ ?_⟩
  · rw [← sub_eq_zero]
    refine hsp (a - b) fun r ↦ ?_
    have hr := hab r
    calc
      (a - b) * r * (a - b) = (a * r * a - a * r * b) - (b * r * a - b * r * b) := by
        simp only [sub_mul, mul_sub]
        abel
      _ = 0 := by rw [hr.1, hr.2.2, sub_self, sub_self, sub_self]
  · refine hws a 0 fun r ↦ ?_
    simp only [mul_zero, zero_mul, ha r, and_self]

/-- **Lemma 4 (exact characterization)**: for a nonempty finite index type `n` and a ring `R`,
Conrad's relation on `Matrix n n R` is a compatible partial order if and only if `R` is
semiprime. -/
theorem conradRel_matrix_isCompatiblePartialOrder_iff (n R : Type*) [Fintype n] [Nonempty n]
    [Ring R] :
    IsCompatiblePartialOrder (Matrix n n R) (ConradRel (Matrix n n R)) ↔ IsSemiprimeRing R := by
  classical
  rw [conradRel_isCompatiblePartialOrder_iff]
  exact (isSemiprimeRing_iff_isWeaklySeparative (Matrix n n R)).symm.trans
    matrix_isSemiprimeRing_iff

/-- **Lemma 4 (repaired for semiprime rings)**: over any semiprime ring `R`, Conrad's relation on
`Matrix n n R` is a compatible partial order making `Matrix n n R` an ordered semigroup. -/
theorem conradRel_matrix_of_isSemiprimeRing (n R : Type*) [Fintype n] [Ring R]
    [IsSemiprimeRing R] :
    IsCompatiblePartialOrder (Matrix n n R) (ConradRel (Matrix n n R)) := by
  by_cases hn : Nonempty n
  · exact (conradRel_matrix_isCompatiblePartialOrder_iff n R).mpr ‹_›
  · rw [conradRel_isCompatiblePartialOrder_iff]
    intro a b _
    ext i j
    exact (hn ⟨i⟩).elim

/-- **Lemma 4 (repaired for von Neumann regular rings)**: over any von Neumann regular ring `R`
(in particular any field `F`), Conrad's relation on `Matrix n n R` is a compatible partial order. -/
theorem conradRel_matrix_of_isVonNeumannRegular (n R : Type*) [Fintype n] [Ring R]
    [IsVonNeumannRegular R] :
    IsCompatiblePartialOrder (Matrix n n R) (ConradRel (Matrix n n R)) :=
  (conradRel_isCompatiblePartialOrder_iff _).mpr
    (isWeaklySeparative_of_regular (matrix_isRegular_of_isVonNeumannRegular n R))

/-- Counterexample to Lemma 4 over arbitrary rings: in `Matrix (Fin 2) (Fin 2) (ZMod 4)`,
`A = 2 • 1` satisfies `ConradRel A 0` and `ConradRel 0 A` while `A ≠ 0`, so Conrad's relation is
not antisymmetric (nor a partial order). -/
theorem conradRel_zmod4_fin_two_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 4) := (2 : ZMod 4) • 1
    ConradRel (Matrix (Fin 2) (Fin 2) (ZMod 4)) A 0 ∧
      ConradRel (Matrix (Fin 2) (Fin 2) (ZMod 4)) 0 A ∧
      A ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 4) := (2 : ZMod 4) • 1
  have hsq : ∀ S : Matrix (Fin 2) (Fin 2) (ZMod 4), A * S * A = 0 := fun S ↦ by
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    ext i j
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    calc
      (2 : ZMod 4) * ((2 : ZMod 4) * S i j) = ((2 : ZMod 4) * 2) * S i j := by ring
      _ = 0 := by rw [h4, zero_mul]
  refine ⟨fun S ↦ ⟨hsq S, ?_⟩, fun S ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [Matrix.mul_zero, Matrix.zero_mul]
  · simp only [Matrix.zero_mul]
  · simp only [Matrix.zero_mul, Matrix.mul_zero]
  · intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) ↦ M 0 0) h0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    exact absurd h00 (by decide)

end AbianAndConrad

section StarOrders

open scoped Matrix

/-- Left star order on `Matrix m n R`:
`A ≤ₗ* B ↔ Aᴴ * A = Aᴴ * B ∧ Set.range A.mulVec ⊆ Set.range B.mulVec`. -/
def LeftStarLE {m n R : Type*} [Fintype m] [Fintype n] [Ring R] [StarRing R]
    (A B : Matrix m n R) : Prop :=
  Aᴴ * A = Aᴴ * B ∧ Set.range A.mulVec ⊆ Set.range B.mulVec

/-- Definitional formula for `LeftStarLE`. -/
theorem leftStarLE_def {m n R : Type*} [Fintype m] [Fintype n] [Ring R] [StarRing R]
    (A B : Matrix m n R) :
    LeftStarLE A B ↔ Aᴴ * A = Aᴴ * B ∧ Set.range A.mulVec ⊆ Set.range B.mulVec :=
  Iff.rfl

/-- Characterization of `LeftStarLE`. -/
@[simp, grind =]
theorem leftStarLE_iff {m n R : Type*} [Fintype m] [Fintype n] [Ring R] [StarRing R]
    {A B : Matrix m n R} :
    LeftStarLE A B ↔ Aᴴ * A = Aᴴ * B ∧ Set.range A.mulVec ⊆ Set.range B.mulVec :=
  Iff.rfl

/-- Right star order on `Matrix m n R`:
`A ≤*ᵣ B ↔ A * Aᴴ = B * Aᴴ ∧ Set.range Aᴴ.mulVec ⊆ Set.range Bᴴ.mulVec`
(equivalently `LeftStarLE Aᴴ Bᴴ`). -/
def RightStarLE {m n R : Type*} [Fintype m] [Fintype n] [Ring R] [StarRing R]
    (A B : Matrix m n R) : Prop :=
  LeftStarLE Aᴴ Bᴴ

/-- Definitional formula for `RightStarLE`. -/
theorem rightStarLE_def {m n R : Type*} [Fintype m] [Fintype n] [Ring R] [StarRing R]
    (A B : Matrix m n R) :
    RightStarLE A B ↔ LeftStarLE Aᴴ Bᴴ :=
  Iff.rfl

/-- Characterization of `RightStarLE` matching the source formula
`A * Aᴴ = B * Aᴴ ∧ Set.range Aᴴ.mulVec ⊆ Set.range Bᴴ.mulVec`. -/
@[simp, grind =]
theorem rightStarLE_iff {m n R : Type*} [Fintype m] [Fintype n] [Ring R] [StarRing R]
    {A B : Matrix m n R} :
    RightStarLE A B ↔ A * Aᴴ = B * Aᴴ ∧ Set.range Aᴴ.mulVec ⊆ Set.range Bᴴ.mulVec := by
  simp only [RightStarLE, leftStarLE_iff, Matrix.conjTranspose_conjTranspose]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hstar := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hstar
  · have hstar := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hstar

/-- Equivalent factorization characterization of `LeftStarLE`:
`LeftStarLE A B ↔ Aᴴ * A = Aᴴ * B ∧ ∃ K : Matrix n n R, A = B * K`. -/
theorem leftStarLE_iff_exists_mul {m n R : Type*} [Fintype m] [Fintype n]
    [Ring R] [StarRing R] {A B : Matrix m n R} :
    LeftStarLE A B ↔ Aᴴ * A = Aᴴ * B ∧ ∃ K : Matrix n n R, A = B * K := by
  classical
  refine and_congr_right fun _ ↦ ⟨fun hrange ↦ ?_, fun ⟨K, hK⟩ ↦ ?_⟩
  · choose cols hcols using fun j : n ↦ hrange ⟨Pi.single j 1, rfl⟩
    refine ⟨Matrix.of fun i j ↦ cols j i, ?_⟩
    ext i j
    have hj := congr_fun (hcols j) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    simpa [Matrix.mul_apply, Matrix.of_apply] using hj.symm
  · rintro _ ⟨v, rfl⟩
    exact ⟨K *ᵥ v, by rw [hK, Matrix.mulVec_mulVec]⟩

/-- Module-range formulation of `LeftStarLE`: the subspace inclusion matches
`LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin`. -/
theorem leftStarLE_iff_linearMap_range_le {m n R : Type*} [Fintype m] [Fintype n]
    [CommRing R] [StarRing R] {A B : Matrix m n R} :
    LeftStarLE A B ↔
      Aᴴ * A = Aᴴ * B ∧ LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin := by
  refine and_congr_right fun _ ↦ ⟨fun h y ⟨x, hx⟩ ↦ ?_, fun h y ⟨x, hx⟩ ↦ ?_⟩
  · exact h ⟨x, hx⟩
  · exact h ⟨x, hx⟩

private lemma leftStarLE_antisymm_aux {m n R : Type*} [Fintype m] [Fintype n]
    [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R]
    {A B : Matrix m n R} (hAB : LeftStarLE A B) (hBA : LeftStarLE B A) : A = B := by
  have h1 : Aᴴ * (B - A) = 0 := by
    rw [Matrix.mul_sub, ← hAB.1, sub_self]
  have h2 : Bᴴ * (B - A) = 0 := by
    rw [Matrix.mul_sub, hBA.1, sub_self]
  have h3 : (B - A)ᴴ * (B - A) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, h2, h1, sub_zero]
  exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp h3)).symm

private lemma leftStarLE_trans_aux {m n R : Type*} [Fintype m] [Fintype n]
    [Ring R] [StarRing R]
    {A B C : Matrix m n R} (hAB : LeftStarLE A B) (hBC : LeftStarLE B C) :
    LeftStarLE A C := by
  classical
  refine ⟨?_, hAB.2.trans hBC.2⟩
  have hB : Bᴴ * (C - B) = 0 := by
    rw [Matrix.mul_sub, ← hBC.1, sub_self]
  have hcol : ∀ j : n, ∃ v : n → R, A *ᵥ Pi.single j 1 = B *ᵥ v := fun j ↦ by
    obtain ⟨v, hv⟩ := hAB.2 ⟨Pi.single j 1, rfl⟩
    exact ⟨v, hv.symm⟩
  choose cols hcols using hcol
  let K : Matrix n n R := Matrix.of fun i j ↦ cols j i
  have hBK : A = B * K := by
    ext i j
    have hj := congr_fun (hcols j) i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, K, Matrix.of_apply] at hj ⊢
    rw [← hj]
    simp [Pi.single_apply]
  have hAK : Aᴴ * (C - B) = 0 := by
    calc
      Aᴴ * (C - B) = (B * K)ᴴ * (C - B) := by rw [hBK]
      _ = Kᴴ * (Bᴴ * (C - B)) := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hB, Matrix.mul_zero]
  calc
    Aᴴ * A = Aᴴ * B := hAB.1
    _ = Aᴴ * C - Aᴴ * (C - B) := by rw [Matrix.mul_sub]; simp only [sub_sub_cancel]
    _ = Aᴴ * C := by rw [hAK, sub_zero]

/-- **Lemma 5 (left star order, repaired)**: over any star-ordered ring `R` with proper star
(e.g. `ℤ`, `ℚ`, `ℝ`, `ℂ`), `LeftStarLE` is a partial order on `Matrix m n R`. -/
theorem leftStarLE_isPartialOrder (m n R : Type*) [Fintype m] [Fintype n]
    [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] :
    IsPartialOrder (Matrix m n R) LeftStarLE :=
  { toIsPreorder :=
      { refl := fun _ ↦ ⟨rfl, Set.Subset.rfl⟩
        trans := fun _ _ _ h₁ h₂ ↦ leftStarLE_trans_aux h₁ h₂ }
    antisymm := fun _ _ h₁ h₂ ↦ leftStarLE_antisymm_aux h₁ h₂ }

/-- **Lemma 5 (right star order, repaired)**: over any star-ordered ring `R` with proper star,
`RightStarLE` is a partial order on `Matrix m n R`. -/
theorem rightStarLE_isPartialOrder (m n R : Type*) [Fintype m] [Fintype n]
    [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] :
    IsPartialOrder (Matrix m n R) RightStarLE :=
  { toIsPreorder :=
      { refl := fun _ ↦ (leftStarLE_isPartialOrder n m R).toIsPreorder.refl _
        trans := fun _ _ _ h₁ h₂ ↦
          (leftStarLE_isPartialOrder n m R).toIsPreorder.trans _ _ _ h₁ h₂ }
    antisymm := fun A B h₁ h₂ ↦ by
      have hH : Aᴴ = Bᴴ := (leftStarLE_isPartialOrder n m R).toAntisymm.antisymm Aᴴ Bᴴ h₁ h₂
      simpa only [Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hH }

/-- Counterexample to Lemma 5 over arbitrary rings: over `ZMod 2` with trivial star, distinct
matrices `[1, 0; 1, 0]` and `[1, 1; 1, 1]` satisfy both `LeftStarLE A B` and `LeftStarLE B A`. -/
theorem leftStarLE_zmod2_not_antisymm :
    let _ : StarRing (ZMod 2) :=
      { star := id
        star_involutive := fun _ ↦ rfl
        star_mul := fun x y ↦ mul_comm x y
        star_add := fun _ _ ↦ rfl }
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2),
      LeftStarLE A B ∧ LeftStarLE B A ∧ A ≠ B := by
  let _ : StarRing (ZMod 2) :=
    { star := id
      star_involutive := fun _ ↦ rfl
      star_mul := fun x y ↦ mul_comm x y
      star_add := fun _ _ ↦ rfl }
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  refine ⟨A, B, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun j ↦ if j = 0 then v 0 else 0, ?_⟩
    ext i; fin_cases i <;> simp [A, B, Matrix.mulVec, dotProduct]
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun j ↦ if j = 0 then v 0 + v 1 else 0, ?_⟩
    ext i; fin_cases i <;> simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 1) h
    simp [A, B] at h01

/-- Counterexample to Lemma 5 over fields without proper star order: over `ZMod 5` with trivial
star, `A = Matrix.of (fun i j ↦ if j = 0 then (if i = 0 then 1 else 2) else 0)` and
`B = Matrix.of (fun i j ↦ (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2))` are distinct,
yet satisfy both `LeftStarLE A B` and `LeftStarLE B A` (since `1 ^ 2 + 2 ^ 2 = 0` in `ZMod 5`). -/
theorem leftStarLE_zmod5_not_antisymm :
    let _ : StarRing (ZMod 5) :=
      { star := id
        star_involutive := fun _ ↦ rfl
        star_mul := fun x y ↦ mul_comm x y
        star_add := fun _ _ ↦ rfl }
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 5),
      LeftStarLE A B ∧ LeftStarLE B A ∧ A ≠ B := by
  let _ : StarRing (ZMod 5) :=
    { star := id
      star_involutive := fun _ ↦ rfl
      star_mul := fun x y ↦ mul_comm x y
      star_add := fun _ _ ↦ rfl }
  let A : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else 2) else 0
  let B : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
    Matrix.of fun i j ↦ (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2)
  refine ⟨A, B, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun j ↦ if j = 0 then v 0 else 0, ?_⟩
    ext i; fin_cases i <;> simp [A, B, Matrix.mulVec, dotProduct]
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun j ↦ if j = 0 then v 0 + 2 * v 1 else 0, ?_⟩
    ext i
    fin_cases i
    · simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ M 0 1) h
    simp only [A, B, Matrix.of_apply, ↓reduceIte] at h01
    exact absurd h01 (by decide)

/-- Counterexample to Lemma 6 over `ℝ`: for `n = 2`, neither left nor right multiplication
preserves `LeftStarLE`. -/
theorem leftStarLE_real_fin_two_not_mul_compat :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℝ,
      LeftStarLE A B ∧ ¬ LeftStarLE (C * A) (C * B) ∧
      ∃ D : Matrix (Fin 2) (Fin 2) ℝ, ¬ LeftStarLE (A * D) (B * D) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  refine ⟨A, B, C, ⟨?_, ?_⟩, ?_, D, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.sum_univ_two]; simp)
  · rintro _ ⟨v, rfl⟩
    exact ⟨A *ᵥ v, by simp [B]⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h.1
    simp only [A, B, C, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two] at h01
    simp at h01
  · intro h
    have hmem : (A * D) *ᵥ (fun _ ↦ 1) ∈ Set.range (B * D).mulVec := h.2 ⟨_, rfl⟩
    rcases hmem with ⟨v, hv⟩
    have h0 := congr_fun hv 0
    have h1 := congr_fun hv 1
    simp only [A, B, D, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two] at h0 h1
    simp at h0 h1
    simp [h1] at h0

/-- Counterexample to Lemma 6 over `ℂ`: for `n = 2`, neither left nor right multiplication
preserves `LeftStarLE`. -/
theorem leftStarLE_complex_fin_two_not_mul_compat :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℂ,
      LeftStarLE A B ∧ ¬ LeftStarLE (C * A) (C * B) ∧
      ∃ D : Matrix (Fin 2) (Fin 2) ℂ, ¬ LeftStarLE (A * D) (B * D) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  refine ⟨A, B, C, ⟨?_, ?_⟩, ?_, D, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.sum_univ_two]; simp)
  · rintro _ ⟨v, rfl⟩
    exact ⟨A *ᵥ v, by simp [B]⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h.1
    simp only [A, B, C, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two] at h01
    simp at h01
  · intro h
    have hmem : (A * D) *ᵥ (fun _ ↦ 1) ∈ Set.range (B * D).mulVec := h.2 ⟨_, rfl⟩
    rcases hmem with ⟨v, hv⟩
    have h0 := congr_fun hv 0
    have h1 := congr_fun hv 1
    simp only [A, B, D, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two] at h0 h1
    simp at h0 h1
    simp [h1] at h0

/-- Counterexample to Lemma 6 for `RightStarLE` over `ℝ`: for `n = 2`, neither left nor right
multiplication preserves `RightStarLE`. -/
theorem rightStarLE_real_fin_two_not_mul_compat :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℝ,
      RightStarLE A B ∧ ¬ RightStarLE (C * A) (C * B) ∧
      ∃ D : Matrix (Fin 2) (Fin 2) ℝ, ¬ RightStarLE (A * D) (B * D) := by
  obtain ⟨A, B, C, hAB, hC, D, hD⟩ := leftStarLE_real_fin_two_not_mul_compat
  refine ⟨Aᴴ, Bᴴ, Dᴴ, ?_, ?_, Cᴴ, ?_⟩
  · simpa only [RightStarLE, Matrix.conjTranspose_conjTranspose] using hAB
  · intro h
    apply hD
    simpa only [RightStarLE, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  · intro h
    apply hC
    simpa only [RightStarLE, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h

/-- Sharp positive case for Lemma 6 (`n = 1` over a commutative star-ordered ring with proper
star and no zero divisors): in `1 × 1` matrices, `LeftStarLE` reduces to `A = 0 ∨ A = B`, hence is
compatible with multiplication. -/
theorem leftStarLE_fin_one_mul_compat (R : Type*) [CommRing R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [IsProperStar R] [IsDomain R] :
    let _ : PartialOrder (Matrix (Fin 1) (Fin 1) R) :=
      { le := LeftStarLE
        le_refl := (leftStarLE_isPartialOrder (Fin 1) (Fin 1) R).toIsPreorder.refl
        le_trans := (leftStarLE_isPartialOrder (Fin 1) (Fin 1) R).toIsPreorder.trans
        le_antisymm := (leftStarLE_isPartialOrder (Fin 1) (Fin 1) R).toAntisymm.antisymm }
    MulLeftMono (Matrix (Fin 1) (Fin 1) R) ∧ MulRightMono (Matrix (Fin 1) (Fin 1) R) := by
  let _ : PartialOrder (Matrix (Fin 1) (Fin 1) R) :=
    { le := LeftStarLE
      le_refl := (leftStarLE_isPartialOrder (Fin 1) (Fin 1) R).toIsPreorder.refl
      le_trans := (leftStarLE_isPartialOrder (Fin 1) (Fin 1) R).toIsPreorder.trans
      le_antisymm := (leftStarLE_isPartialOrder (Fin 1) (Fin 1) R).toAntisymm.antisymm }
  have hchar : ∀ A B : Matrix (Fin 1) (Fin 1) R, LeftStarLE A B → A = 0 ∨ A = B := by
    intro A B hAB
    by_cases hA : A 0 0 = 0
    · left; ext i j; fin_cases i; fin_cases j; exact hA
    · right
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) R ↦ M 0 0) hAB.1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one] at h00
      have hstar : star (A 0 0) ≠ 0 := fun hs ↦ hA (by simpa using congrArg star hs)
      have heq : A 0 0 = B 0 0 := mul_left_cancel₀ hstar h00
      ext i j; fin_cases i; fin_cases j; exact heq
  refine ⟨⟨fun C A B hAB ↦ ?_⟩, ⟨fun C A B hAB ↦ ?_⟩⟩
  · rcases hchar A B hAB with rfl | rfl
    · refine ⟨by simp, fun y ⟨v, hv⟩ ↦ ⟨0, by simp [← hv]⟩⟩
    · exact ⟨rfl, Set.Subset.rfl⟩
  · rcases hchar A B hAB with rfl | rfl
    · refine ⟨by simp, fun y ⟨v, hv⟩ ↦ ⟨0, ?_⟩⟩
      dsimp only [Function.swap] at hv ⊢
      simp [← hv]
    · exact ⟨rfl, Set.Subset.rfl⟩

/-- Left multiplication by an isometry (`Cᴴ * C = 1`) preserves `LeftStarLE`. -/
theorem leftStarLE_mul_left_of_isometry {m n p R : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [Ring R] [StarRing R] {A B : Matrix n p R} (C : Matrix m n R) (hC : Cᴴ * C = 1)
    (hAB : LeftStarLE A B) : LeftStarLE (C * A) (C * B) := by
  refine ⟨?_, ?_⟩
  · calc
      (C * A)ᴴ * (C * A) = Aᴴ * (Cᴴ * C) * A := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hC, Matrix.mul_one]
      _ = Aᴴ * B := hAB.1
      _ = Aᴴ * (Cᴴ * C) * B := by rw [hC, Matrix.mul_one]
      _ = (C * A)ᴴ * (C * B) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hAB.2 ⟨v, rfl⟩
    exact ⟨w, by rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_mulVec]⟩

/-- Right multiplication by a unit matrix (`IsUnit C`) preserves `LeftStarLE`. -/
theorem leftStarLE_mul_right_of_isUnit {m R : Type*} [Fintype m] [DecidableEq m]
    [Ring R] [StarRing R] {A B C : Matrix m m R} (hC : IsUnit C)
    (hAB : LeftStarLE A B) : LeftStarLE (A * C) (B * C) := by
  refine ⟨?_, ?_⟩
  · calc
      (A * C)ᴴ * (A * C) = Cᴴ * (Aᴴ * A) * C := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Cᴴ * (Aᴴ * B) * C := by rw [hAB.1]
      _ = (A * C)ᴴ * (B * C) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hAB.2 ⟨C *ᵥ v, rfl⟩
    obtain ⟨Cinv, hCinv⟩ := hC.exists_right_inv
    refine ⟨Cinv *ᵥ w, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hCinv, Matrix.mul_one, hw, Matrix.mulVec_mulVec]

end StarOrders

end Papers.arxiv_2306_04603
