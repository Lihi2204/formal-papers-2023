module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shumyatsky, Matteo Vannacci,
   "Commuting and product-zero probability in finite rings", arXiv:2307.12633,
   https://arxiv.org/abs/2307.12633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2307_12633.ZeroProbability

/-!
# One-Sided Annihilator Counterexamples for Proposition 3.1 (`arXiv:2307.12633v1`)

Constructs the explicit family `RightBoundedUnboundedSquareRing N` of finite associative non-unital
rings of cardinality `2 ^ (N + 1)` on `(Fin N → ZMod 2) × ZMod 2` with multiplication
`(u, c) * (v, d) = (d • u, c * d)` (realized by `(N + 1) × (N + 1)` block matrices
`[[0, uᵀ], [0, c]]` over `ZMod 2`), proving that one-sided annihilator index bounds do not
control `|R^2|` or opposite-sided annihilator indices (`main.tex:183, 185-195, 216`).

## Main declarations

- `Papers.arxiv_2307_12633.RightBoundedUnboundedSquareRing` and its `AddCommGroup`,
  `NonUnitalRing`, and `Fintype` instances.
- `Papers.arxiv_2307_12633.rightAnnihilator_index_le_two_rightBoundedUnboundedSquareRing`,
  `Papers.arxiv_2307_12633.leftAnnihilator_index_rightBoundedUnboundedSquareRing`, and
  `Papers.arxiv_2307_12633.card_ringSquareSet_rightBoundedUnboundedSquareRing`.
- `Papers.arxiv_2307_12633.counterexample_right_only_prop_bounded_square_ring` and
  `Papers.arxiv_2307_12633.counterexample_left_only_prop_bounded_square_ring`.

## Source correspondence

- `main.tex`, Section 3 (`main.tex:183, 185-195, 216`).

## Formalization Notes

- Refutes the one-sided statement of Proposition 3.1 (`main.tex:185-195`) and the left/right
  annihilator index symmetry remark (`main.tex:216`); see `README.md#formalization-notes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2307_12633

section OneSidedCounterexamples

/-- Explicit family of finite associative non-unital rings `(Fin N → ZMod 2) × ZMod 2` with
componentwise addition and multiplication `(u, c) * (v, d) = (d • u, c * d)`.
Every right annihilator has index at most `2`, while `leftAnnihilator {(0, 1)}` has index
`2 ^ (N + 1)` and `|R^2| = 2 ^ (N + 1)`, refuting one-sided versions of Proposition 3.1 and
the left/right index symmetry remark at `main.tex:216`. -/
@[ext]
structure RightBoundedUnboundedSquareRing (N : ℕ) : Type where
  /-- Vector component in `Fin N → ZMod 2`. -/
  vec : Fin N → ZMod 2
  /-- Scalar component in `ZMod 2`. -/
  scalar : ZMod 2

instance instAddCommGroupRightBoundedUnboundedSquareRing (N : ℕ) :
    AddCommGroup (RightBoundedUnboundedSquareRing N) where
  add x y := ⟨x.vec + y.vec, x.scalar + y.scalar⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.vec, -x.scalar⟩
  nsmul k x := ⟨k • x.vec, k • x.scalar⟩
  zsmul k x := ⟨k • x.vec, k • x.scalar⟩
  add_assoc x y z :=
    RightBoundedUnboundedSquareRing.ext (add_assoc x.vec y.vec z.vec) (add_assoc _ _ _)
  zero_add x := RightBoundedUnboundedSquareRing.ext (zero_add x.vec) (zero_add _)
  add_zero x := RightBoundedUnboundedSquareRing.ext (add_zero x.vec) (add_zero _)
  nsmul_zero x := RightBoundedUnboundedSquareRing.ext (zero_nsmul x.vec) (zero_nsmul _)
  nsmul_succ k x := RightBoundedUnboundedSquareRing.ext (succ_nsmul x.vec k) (succ_nsmul _ _)
  zsmul_zero' x := RightBoundedUnboundedSquareRing.ext (zero_zsmul x.vec) (zero_zsmul _)
  zsmul_succ' k x :=
    RightBoundedUnboundedSquareRing.ext (add_one_zsmul x.vec k) (add_one_zsmul x.scalar k)
  zsmul_neg' k x := RightBoundedUnboundedSquareRing.ext
    (SubNegMonoid.zsmul_neg' k x.vec) (SubNegMonoid.zsmul_neg' k x.scalar)
  neg_add_cancel x :=
    RightBoundedUnboundedSquareRing.ext (neg_add_cancel x.vec) (neg_add_cancel _)
  add_comm x y := RightBoundedUnboundedSquareRing.ext (add_comm x.vec y.vec) (add_comm _ _)

instance instNonUnitalRingRightBoundedUnboundedSquareRing (N : ℕ) :
    NonUnitalRing (RightBoundedUnboundedSquareRing N) where
  mul x y := ⟨y.scalar • x.vec, x.scalar * y.scalar⟩
  left_distrib x y z := by
    exact RightBoundedUnboundedSquareRing.ext (add_smul y.scalar z.scalar x.vec) (mul_add _ _ _)
  right_distrib x y z := by
    exact RightBoundedUnboundedSquareRing.ext (smul_add z.scalar x.vec y.vec) (add_mul _ _ _)
  zero_mul y := by
    exact RightBoundedUnboundedSquareRing.ext (smul_zero y.scalar) (zero_mul _)
  mul_zero x := by
    exact RightBoundedUnboundedSquareRing.ext (zero_smul (ZMod 2) x.vec) (mul_zero _)
  mul_assoc x y z := by
    refine RightBoundedUnboundedSquareRing.ext ?_ (mul_assoc _ _ _)
    change z.scalar • (y.scalar • x.vec) = (y.scalar * z.scalar) • x.vec
    rw [← mul_smul, mul_comm z.scalar y.scalar]

/-- Underlying product equivalence `(Fin N → ZMod 2) × ZMod 2` for
`RightBoundedUnboundedSquareRing N`. -/
def rightBoundedEquivProd (N : ℕ) :
    RightBoundedUnboundedSquareRing N ≃ (Fin N → ZMod 2) × ZMod 2 where
  toFun x := (x.vec, x.scalar)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance instFintypeRightBoundedUnboundedSquareRing (N : ℕ) :
    Fintype (RightBoundedUnboundedSquareRing N) :=
  Fintype.ofEquiv _ (rightBoundedEquivProd N).symm

/-- Cardinality of `RightBoundedUnboundedSquareRing N` is `2 ^ (N + 1)`. -/
theorem card_rightBoundedUnboundedSquareRing (N : ℕ) :
    Nat.card (RightBoundedUnboundedSquareRing N) = 2 ^ (N + 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (rightBoundedEquivProd N), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ]

/-- Every element of `RightBoundedUnboundedSquareRing N` has right annihilator of index at most
`2`. -/
theorem rightAnnihilator_index_le_two_rightBoundedUnboundedSquareRing (N : ℕ)
    (x : RightBoundedUnboundedSquareRing N) :
    (NonUnitalSubring.rightAnnihilator
      ({x} : Set (RightBoundedUnboundedSquareRing N))).toAddSubgroup.index ≤ 2 := by
  rw [Ring.index_rightAnnihilator_singleton]
  let g : ZMod 2 → RightBoundedUnboundedSquareRing N := fun d ↦ ⟨d • x.vec, x.scalar * d⟩
  have hsub : (Ring.mulRightRange x : Set (RightBoundedUnboundedSquareRing N)) ⊆ Set.range g := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y.scalar, rfl⟩
  have hle1 : Nat.card (Ring.mulRightRange x) ≤ Nat.card (Set.range g) :=
    Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hle2 : Nat.card (Set.range g) ≤ Nat.card (ZMod 2) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization g) Set.rangeFactorization_surjective
  have hcard2 : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  exact hle1.trans (hle2.trans hcard2.le)

/-- The left annihilator of `(0, 1)` in `RightBoundedUnboundedSquareRing N` has index
`2 ^ (N + 1)`. -/
theorem leftAnnihilator_index_rightBoundedUnboundedSquareRing (N : ℕ) :
    (NonUnitalSubring.leftAnnihilator
      ({(⟨0, 1⟩ : RightBoundedUnboundedSquareRing N)} :
        Set (RightBoundedUnboundedSquareRing N))).toAddSubgroup.index =
      2 ^ (N + 1) := by
  rw [Ring.index_leftAnnihilator_singleton]
  have htop : Ring.mulLeftRange (⟨0, 1⟩ : RightBoundedUnboundedSquareRing N) = ⊤ := by
    ext y
    simp only [Ring.mem_mulLeftRange_iff, AddSubgroup.mem_top, iff_true]
    refine ⟨y, ?_⟩
    ext i
    · change (1 : ZMod 2) • y.vec i = y.vec i
      exact one_smul (ZMod 2) (y.vec i)
    · exact mul_one y.scalar
  rw [htop, AddSubgroup.card_top, card_rightBoundedUnboundedSquareRing]

/-- The product-square set of `RightBoundedUnboundedSquareRing N` is the whole ring and has
cardinality `2 ^ (N + 1)`. -/
theorem card_ringSquareSet_rightBoundedUnboundedSquareRing (N : ℕ) :
    Nat.card ↥(ringSquareSet (Set.univ : Set (RightBoundedUnboundedSquareRing N))) =
      2 ^ (N + 1) := by
  have huniv : ringSquareSet (Set.univ : Set (RightBoundedUnboundedSquareRing N)) = Set.univ := by
    ext y
    simp only [mem_ringSquareSet_iff, Set.mem_univ, true_and, iff_true]
    refine ⟨y, ⟨0, 1⟩, ?_⟩
    ext i
    · change (1 : ZMod 2) • y.vec i = y.vec i
      exact one_smul (ZMod 2) (y.vec i)
    · exact mul_one y.scalar
  rw [huniv, Nat.card_congr (Equiv.Set.univ _), card_rightBoundedUnboundedSquareRing]

/-- Counterexample to right-only Proposition 3.1 (`main.tex:185-195`) and left/right annihilator
index symmetry (`main.tex:216`): for every `M : ℕ`, there exists a finite associative non-unital
ring `R` whose right annihilators all have index at most `2`, while `|R^2| > M` and some element
has left annihilator of index `> M`. -/
theorem counterexample_right_only_prop_bounded_square_ring (M : ℕ) :
    ∃ (R : Type) (_ : NonUnitalRing R) (_ : Finite R),
      (∀ x : R, (NonUnitalSubring.rightAnnihilator ({x} : Set R)).toAddSubgroup.index ≤ 2) ∧
      M < Nat.card ↥(ringSquareSet (Set.univ : Set R)) ∧
      ∃ y : R, M < (NonUnitalSubring.leftAnnihilator ({y} : Set R)).toAddSubgroup.index := by
  refine ⟨RightBoundedUnboundedSquareRing M, inferInstance, inferInstance, ?_, ?_, ⟨0, 1⟩, ?_⟩
  · exact rightAnnihilator_index_le_two_rightBoundedUnboundedSquareRing M
  · rw [card_ringSquareSet_rightBoundedUnboundedSquareRing]
    exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [leftAnnihilator_index_rightBoundedUnboundedSquareRing]
    exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem index_op_eq_of_iff_ce {A : Type*} [AddCommGroup A]
    (H_op : AddSubgroup Aᵐᵒᵖ) (H : AddSubgroup A)
    (hiff : ∀ z : Aᵐᵒᵖ, z ∈ H_op ↔ z.unop ∈ H) :
    H_op.index = H.index := by
  rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  refine Nat.card_congr (Quotient.congr (MulOpposite.opEquiv.symm) fun a b ↦ ?_)
  change (QuotientAddGroup.leftRel H_op) a b ↔ (QuotientAddGroup.leftRel H) a.unop b.unop
  rw [QuotientAddGroup.leftRel_apply, QuotientAddGroup.leftRel_apply, hiff]
  rfl

private theorem index_leftAnnihilator_op_ce {R : Type*} [NonUnitalRing R] (b : Rᵐᵒᵖ) :
    (NonUnitalSubring.leftAnnihilator ({b} : Set Rᵐᵒᵖ)).toAddSubgroup.index =
      (NonUnitalSubring.rightAnnihilator ({b.unop} : Set R)).toAddSubgroup.index := by
  refine index_op_eq_of_iff_ce _ _ fun z ↦ ?_
  simp only [NonUnitalSubring.mem_toAddSubgroup, NonUnitalSubring.mem_leftAnnihilator_iff,
    NonUnitalSubring.mem_rightAnnihilator_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun hz ↦ MulOpposite.op_injective (by simpa [MulOpposite.op_mul] using hz),
    fun hw ↦ by rw [← MulOpposite.op_unop b, ← MulOpposite.op_unop z, ← MulOpposite.op_mul,
      hw, MulOpposite.op_zero]⟩

private theorem index_rightAnnihilator_op_ce {R : Type*} [NonUnitalRing R] (b : Rᵐᵒᵖ) :
    (NonUnitalSubring.rightAnnihilator ({b} : Set Rᵐᵒᵖ)).toAddSubgroup.index =
      (NonUnitalSubring.leftAnnihilator ({b.unop} : Set R)).toAddSubgroup.index := by
  refine index_op_eq_of_iff_ce _ _ fun z ↦ ?_
  simp only [NonUnitalSubring.mem_toAddSubgroup, NonUnitalSubring.mem_rightAnnihilator_iff,
    NonUnitalSubring.mem_leftAnnihilator_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun hz ↦ MulOpposite.op_injective (by simpa [MulOpposite.op_mul] using hz),
    fun hw ↦ by rw [← MulOpposite.op_unop b, ← MulOpposite.op_unop z, ← MulOpposite.op_mul,
      hw, MulOpposite.op_zero]⟩

private theorem card_ringSquareSet_op_ce {R : Type*} [Mul R] (S : Set R) :
    Nat.card ↥(ringSquareSet (MulOpposite.unop ⁻¹' S : Set Rᵐᵒᵖ)) =
      Nat.card ↥(ringSquareSet S) := by
  have hsq :
      ringSquareSet (MulOpposite.unop ⁻¹' S : Set Rᵐᵒᵖ) = MulOpposite.op '' ringSquareSet S := by
    ext z
    simp only [mem_ringSquareSet_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b.unop * a.unop, ⟨b.unop, hb, a.unop, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨MulOpposite.op b, hb, MulOpposite.op a, ha, rfl⟩
  rw [hsq, Nat.card_image_of_injective MulOpposite.op_injective]

/-- Counterexample to left-only Proposition 3.1: passing to the opposite ring
`(RightBoundedUnboundedSquareRing M)ᵐᵒᵖ` yields a finite associative non-unital ring whose left
annihilators all have index at most `2`, while `|R^2| > M` and some element has right annihilator
of index `> M`. -/
theorem counterexample_left_only_prop_bounded_square_ring (M : ℕ) :
    ∃ (R : Type) (_ : NonUnitalRing R) (_ : Finite R),
      (∀ x : R, (NonUnitalSubring.leftAnnihilator ({x} : Set R)).toAddSubgroup.index ≤ 2) ∧
      M < Nat.card ↥(ringSquareSet (Set.univ : Set R)) ∧
      ∃ y : R, M < (NonUnitalSubring.rightAnnihilator ({y} : Set R)).toAddSubgroup.index := by
  refine ⟨(RightBoundedUnboundedSquareRing M)ᵐᵒᵖ, inferInstance,
    Finite.of_equiv (RightBoundedUnboundedSquareRing M) MulOpposite.opEquiv, ?_, ?_,
    MulOpposite.op ⟨0, 1⟩, ?_⟩
  · intro x
    rw [index_leftAnnihilator_op_ce]
    exact rightAnnihilator_index_le_two_rightBoundedUnboundedSquareRing M x.unop
  · rw [show (Set.univ : Set (RightBoundedUnboundedSquareRing M)ᵐᵒᵖ) =
        MulOpposite.unop ⁻¹' Set.univ from rfl,
      card_ringSquareSet_op_ce, card_ringSquareSet_rightBoundedUnboundedSquareRing]
    exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [index_rightAnnihilator_op_ce, MulOpposite.unop_op,
      leftAnnihilator_index_rightBoundedUnboundedSquareRing]
    exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))

end OneSidedCounterexamples

end Papers.arxiv_2307_12633
