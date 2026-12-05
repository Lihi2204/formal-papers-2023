module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinsong Xu, Wenjie Liu, Wenbin Yu, "Quantum
   forgery attacks on COPA,AES-COPA and marble authenticated encryption algorithms",
   arXiv:2309.14368, https://arxiv.org/abs/2309.14368, DOI:
   https://doi.org/10.1007/s11128-021-03036-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Pad10Star
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2309_14368.GF128Poly
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Finite Field $\mathrm{GF}(2^{128})$, Paper Constants, Padding, and Inverse Permutation

This module defines the diamond-free finite field `GF128` isomorphic to
$\mathbb{F}_2[X] / (X^{128} + X^7 + X^2 + X + 1)$ (`arXiv:2309.14368`, Section 2.1, Table 1),
establishes the canonical additive isomorphism `gf128EquivBitString : GF128 ≃+ Cslib.BitString 128`,
proves all $\mathrm{GF}(2^{128})$ polynomial-multiplication and XOR identities used in Sections 3–5,
formalizes $10^*$ block padding and unpadding (`pad10StarBlock`, `unpad10StarBlock`), and proves
4-differential-uniformity of the AES-style inverse permutation `invPerm`.

## Main definitions

* `Papers.arxiv_2309_14368.GF128`: the finite field $\mathrm{GF}(2^{128})$.
* `Papers.arxiv_2309_14368.gf128EquivBitString`: additive isomorphism with `Cslib.BitString 128`.
* `Papers.arxiv_2309_14368.pad10StarBlock`, `Papers.arxiv_2309_14368.unpad10StarBlock`:
  $10^*$ padding and unpadding on 128-bit blocks.
* `Papers.arxiv_2309_14368.invPerm`: the shifted inverse permutation $x \mapsto (x + c)^{-1}$.

## Main results

* `Papers.arxiv_2309_14368.card_gf128`: $|\mathrm{GF}(2^{128})| = 2^{128}$.
* `Papers.arxiv_2309_14368.unpad10StarBlock_pad10StarBlock`,
  `Papers.arxiv_2309_14368.exists_nonempty_unpad10StarBlock`: $10^*$ round-trip and domain
  characterization.
* `Papers.arxiv_2309_14368.card_invPerm_diff_collision_le`: $x \mapsto E(x + a) + E(x + b)$
  for `invPerm c` collides with any non-trivial $t$-shift on at most $4$ inputs in `GF128`.
-/

public section

namespace Papers.arxiv_2309_14368

open Polynomial Finset

/-- The 128-bit Galois field
$\mathrm{GF}(2^{128}) = \mathbb{F}_2[X] / (X^{128} + X^7 + X^2 + X + 1)$
used in COPA, AES-COPA, and Marble (`arXiv:2309.14368`, Table 1). Defined as a nominal wrapper
structure so `Field GF128` is unique and free of `CommRing` diamonds with `AdjoinRoot`. -/
@[ext]
structure GF128 : Type where
  /-- Underlying quotient-ring representative in `AdjoinRoot gf128Poly`. -/
  val : AdjoinRoot gf128Poly

/-- Underlying bijection between `GF128` and `AdjoinRoot gf128Poly`. -/
@[expose] def gf128EquivAdjoin : GF128 ≃ AdjoinRoot gf128Poly where
  toFun := GF128.val
  invFun := GF128.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `GF128` is a field, proved unconditionally from `irreducible_gf128Poly`. -/
noncomputable instance instFieldGF128 : Field GF128 :=
  @Equiv.field GF128 (AdjoinRoot gf128Poly) gf128EquivAdjoin
    (@AdjoinRoot.instField (ZMod 2) _ gf128Poly ⟨irreducible_gf128Poly⟩)

/-- `GF128` has decidable equality. -/
noncomputable instance instDecidableEqGF128 : DecidableEq GF128 :=
  Classical.decEq GF128

private noncomputable def gf128RingEquiv : GF128 ≃+* AdjoinRoot gf128Poly where
  toEquiv := gf128EquivAdjoin
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- `GF128` has characteristic $2$. -/
instance instCharPGF128 : CharP GF128 2 := by
  refine ⟨fun n => ?_⟩
  have h2 : (2 : GF128) = 0 := by
    apply gf128RingEquiv.injective
    rw [map_ofNat, map_zero]
    have h2z : (2 : ZMod 2) = 0 := rfl
    rw [← map_ofNat (AdjoinRoot.of gf128Poly) 2, h2z, map_zero]
  constructor
  · intro h
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact dvd_mul_right 2 k
    · exfalso
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2, zero_mul, zero_add] at h
      exact one_ne_zero h
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]

/-- The generator $X \bmod (X^{128} + X^7 + X^2 + X + 1)$ of `GF128`. -/
noncomputable def gf128X : GF128 := gf128RingEquiv.symm (AdjoinRoot.root gf128Poly)

/-- Additive equivalence between `ZMod 2` and `Bool` (with `Bool`'s XOR addition). -/
def zmod2EquivBool : ZMod 2 ≃+ Bool where
  toFun x := x == 1
  invFun b := if b then 1 else 0
  left_inv x := by
    fin_cases x
    · rfl
    · rfl
  right_inv b := by cases b <;> rfl
  map_add' x y := by
    fin_cases x <;> fin_cases y <;> rfl

/-- Canonical additive equivalence `GF128 ≃+ Cslib.BitString 128` identifying polynomial
addition in $\mathrm{GF}(2^{128})$ with bitwise XOR on 128-bit strings (`arXiv:2309.14368`,
Table 1). -/
noncomputable def gf128EquivBitString : GF128 ≃+ Cslib.BitString 128 :=
  let basis := (AdjoinRoot.powerBasisAux' monic_gf128Poly).reindex (finCongr natDegree_gf128Poly)
  gf128RingEquiv.toAddEquiv.trans
    (basis.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => zmod2EquivBool))

/-- `GF128` is finite. -/
instance instFiniteGF128 : Finite GF128 :=
  Finite.of_equiv (Cslib.BitString 128) gf128EquivBitString.symm

/-- `GF128` carries an opaque classical `Fintype` instance (avoiding WHNF expansion of $2^{128}$
elements). -/
noncomputable instance instFintypeGF128 : Fintype GF128 :=
  Fintype.ofFinite GF128

/-- Cardinality of `GF128`: $|\mathrm{GF}(2^{128})| = 2^{128}$. -/
theorem card_gf128 : Fintype.card GF128 = 2 ^ 128 := by
  rw [Fintype.card_congr gf128EquivBitString.toEquiv, Cslib.BitString.card]

/-- Self-cancellation in characteristic 2: $x \oplus x = 0$ in `GF128`. -/
@[simp] theorem gf128_add_self (x : GF128) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- Left cancellation of XOR in `GF128`. -/
@[simp] theorem gf128_add_cancel_left (x y : GF128) : x + (x + y) = y := by
  rw [← add_assoc, gf128_add_self, zero_add]

/-- Right cancellation of XOR in `GF128`. -/
@[simp] theorem gf128_add_cancel_right (x y : GF128) : x + y + y = x := by
  rw [add_assoc, gf128_add_self, add_zero]

/-- Negation is the identity in `GF128`. -/
theorem gf128_neg (x : GF128) : -x = x := CharTwo.neg_eq x

/-- Subtraction equals addition in `GF128`. -/
theorem gf128_sub (x y : GF128) : x - y = x + y := CharTwo.sub_eq_add x y

/-! ### Binary-Represented Constants in `GF128` (`arXiv:2309.14368`, Sections 2–5) -/

/-- Constant $2 = X \in \mathrm{GF}(2^{128})$. -/
noncomputable def c2 : GF128 := gf128X

/-- Constant $3 = X + 1 \in \mathrm{GF}(2^{128})$. -/
noncomputable def c3 : GF128 := gf128X + 1

/-- Constant $4 = X^2 \in \mathrm{GF}(2^{128})$. -/
noncomputable def c4 : GF128 := gf128X ^ 2

/-- Constant $5 = X^2 + 1 \in \mathrm{GF}(2^{128})$. -/
noncomputable def c5 : GF128 := gf128X ^ 2 + 1

/-- Constant $6 = X^2 + X \in \mathrm{GF}(2^{128})$. -/
noncomputable def c6 : GF128 := gf128X ^ 2 + gf128X

/-- Constant $7 = X^2 + X + 1 \in \mathrm{GF}(2^{128})$. -/
noncomputable def c7 : GF128 := gf128X ^ 2 + gf128X + 1

/-- Constant $10 = X^3 + X \in \mathrm{GF}(2^{128})$. -/
noncomputable def c10 : GF128 := gf128X ^ 3 + gf128X

/-- Constant $14 = X^3 + X^2 + X \in \mathrm{GF}(2^{128})$. -/
noncomputable def c14 : GF128 := gf128X ^ 3 + gf128X ^ 2 + gf128X

/-- Constant $15 = X^3 + X^2 + X + 1 \in \mathrm{GF}(2^{128})$. -/
noncomputable def c15 : GF128 := gf128X ^ 3 + gf128X ^ 2 + gf128X + 1

/-- Constant $17 = X^4 + 1 \in \mathrm{GF}(2^{128})$. -/
noncomputable def c17 : GF128 := gf128X ^ 4 + 1

/-- Constant $18 = X^4 + X \in \mathrm{GF}(2^{128})$. -/
noncomputable def c18 : GF128 := gf128X ^ 4 + gf128X

/-- Constant $24 = X^4 + X^3 \in \mathrm{GF}(2^{128})$. -/
noncomputable def c24 : GF128 := gf128X ^ 4 + gf128X ^ 3

/-- Constant $27 = X^4 + X^3 + X + 1 \in \mathrm{GF}(2^{128})$. -/
noncomputable def c27 : GF128 := gf128X ^ 4 + gf128X ^ 3 + gf128X + 1

/-- Constant $28 = X^4 + X^3 + X^2 \in \mathrm{GF}(2^{128})$. -/
noncomputable def c28 : GF128 := gf128X ^ 4 + gf128X ^ 3 + gf128X ^ 2

/-- Constant $30 = X^4 + X^3 + X^2 + X \in \mathrm{GF}(2^{128})$. -/
noncomputable def c30 : GF128 := gf128X ^ 4 + gf128X ^ 3 + gf128X ^ 2 + gf128X

/-- Constant $54 = X^5 + X^4 + X^2 + X \in \mathrm{GF}(2^{128})$. -/
noncomputable def c54 : GF128 := gf128X ^ 5 + gf128X ^ 4 + gf128X ^ 2 + gf128X

private lemma gf128_two_eq_zero : (2 : GF128) = 0 := CharTwo.two_eq_zero

/-- $3^2 = 5$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 3.2, line 299). -/
theorem c3_sq : c3 ^ 2 = c5 := by
  unfold c3 c5
  have h2 := gf128_two_eq_zero
  calc (gf128X + 1) ^ 2 = gf128X ^ 2 + 2 * gf128X + 1 := by ring
    _ = gf128X ^ 2 + 1 := by rw [h2, zero_mul, add_zero]

/-- $2 \cdot 3 = 6$ in $\mathrm{GF}(2^{128})$. -/
theorem c2_mul_c3 : c2 * c3 = c6 := by unfold c2 c3 c6; ring

/-- $2^2 = 4$ in $\mathrm{GF}(2^{128})$. -/
theorem c2_sq : c2 ^ 2 = c4 := by rfl

/-- $6 \oplus 5 = 3$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 3.2, line 324). -/
theorem c6_add_c5 : c6 + c5 = c3 := by
  unfold c6 c5 c3
  have h2 := gf128_two_eq_zero
  calc (gf128X ^ 2 + gf128X) + (gf128X ^ 2 + 1) =
        2 * gf128X ^ 2 + (gf128X + 1) := by ring
    _ = gf128X + 1 := by rw [h2, zero_mul, zero_add]

/-- $6 \oplus 3 = 5$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 3.2, line 324). -/
theorem c6_add_c3 : c6 + c3 = c5 := by rw [← c6_add_c5, gf128_add_cancel_left]

/-- $5 \oplus 6 = 3$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 3.2, Case 2). -/
theorem c5_add_c6 : c5 + c6 = c3 := by rw [add_comm, c6_add_c5]

/-- $5 \oplus 3 = 6$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 3.2, Case 2). -/
theorem c5_add_c3 : c5 + c3 = c6 := by rw [← c5_add_c6, gf128_add_cancel_left]

/-- $2 \cdot 3^2 = 10$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 3.2, line 368). -/
theorem c2_mul_c3_sq : c2 * c3 ^ 2 = c10 := by rw [c3_sq]; unfold c2 c5 c10; ring

/-- $2 \cdot 7 = 14$ in $\mathrm{GF}(2^{128})$. -/
theorem c2_mul_c7 : c2 * c7 = c14 := by unfold c2 c7 c14; ring

/-- $2^2 \cdot 7 = 28$ in $\mathrm{GF}(2^{128})$. -/
theorem c2_sq_mul_c7 : c2 ^ 2 * c7 = c28 := by unfold c2 c7 c28; ring

/-- $3^3 = 15$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 3.3, line 418). -/
theorem c3_cube : c3 ^ 3 = c15 := by
  rw [pow_succ, c3_sq]
  unfold c5 c3 c15
  ring

/-- $2 \cdot 3^3 = 30$ in $\mathrm{GF}(2^{128})$. -/
theorem c2_mul_c3_cube : c2 * c3 ^ 3 = c30 := by
  rw [c3_cube]
  unfold c2 c15 c30
  ring

/-- $3^4 = 17$ in $\mathrm{GF}(2^{128})$. -/
theorem c3_pow_four : c3 ^ 4 = c17 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, c3_sq]
  unfold c5 c17
  have h2 := gf128_two_eq_zero
  calc (gf128X ^ 2 + 1) ^ 2 = gf128X ^ 4 + 2 * gf128X ^ 2 + 1 := by ring
    _ = gf128X ^ 4 + 1 := by rw [h2, zero_mul, add_zero]

/-- $17 \oplus 15 = 30$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 3.3, Case 3). -/
theorem c17_add_c15 : c17 + c15 = c30 := by
  have h : c3 ^ 3 + c2 * c3 ^ 3 = c3 ^ 4 := by
    have : (1 + c2) = c3 := by unfold c2 c3; ring
    calc c3 ^ 3 + c2 * c3 ^ 3 = (1 + c2) * c3 ^ 3 := by ring
      _ = c3 * c3 ^ 3 := by rw [this]
      _ = c3 ^ 4 := by ring
  rw [c2_mul_c3_cube, c3_cube, c3_pow_four] at h
  rw [← h, add_comm c15 c30, gf128_add_cancel_right]

/-- $17 \oplus 30 = 15$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 3.3, Case 3). -/
theorem c17_add_c30 : c17 + c30 = c15 := by rw [← c17_add_c15, gf128_add_cancel_left]

/-- $3^2 \cdot 7 = 27$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 4.2, line 578). -/
theorem c3_sq_mul_c7 : c3 ^ 2 * c7 = c27 := by
  rw [c3_sq]
  unfold c5 c7 c27
  have h2 := gf128_two_eq_zero
  calc (gf128X ^ 2 + 1) * (gf128X ^ 2 + gf128X + 1) =
        gf128X ^ 4 + gf128X ^ 3 + 2 * gf128X ^ 2 + gf128X + 1 := by ring
    _ = gf128X ^ 4 + gf128X ^ 3 + gf128X + 1 := by rw [h2, zero_mul, add_zero]

/-- $24 \oplus 27 = 3$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 4.2, Case 1). -/
theorem c24_add_c27 : c24 + c27 = c3 := by
  unfold c24 c27 c3
  have h2 := gf128_two_eq_zero
  calc (gf128X ^ 4 + gf128X ^ 3) + (gf128X ^ 4 + gf128X ^ 3 + gf128X + 1) =
        2 * (gf128X ^ 4 + gf128X ^ 3) + (gf128X + 1) := by ring
    _ = gf128X + 1 := by rw [h2, zero_mul, zero_add]

/-- $24 \oplus 3 = 27$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 4.2, Case 1). -/
theorem c24_add_c3 : c24 + c3 = c27 := by rw [← c24_add_c27, gf128_add_cancel_left]

/-- $2 \cdot 3^2 \cdot 7 = 54$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 4.2,
line 589). -/
theorem c2_mul_c3_sq_mul_c7 : c2 * c3 ^ 2 * c7 = c54 := by
  rw [mul_assoc, c3_sq_mul_c7]
  unfold c2 c27 c54
  ring

/-- $2 \cdot 3 \cdot 7 = 18$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 4.2,
line 589). -/
theorem c2_mul_c3_mul_c7 : c2 * c3 * c7 = c18 := by
  unfold c2 c3 c7 c18
  have h2 := gf128_two_eq_zero
  calc gf128X * (gf128X + 1) * (gf128X ^ 2 + gf128X + 1) =
        gf128X ^ 4 + 2 * (gf128X ^ 3 + gf128X ^ 2) + gf128X := by ring
    _ = gf128X ^ 4 + gf128X := by rw [h2, zero_mul, add_zero]

/-- $17 \oplus 3 = 18$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 4.2, Case 2). -/
theorem c17_add_c3 : c17 + c3 = c18 := by
  unfold c17 c3 c18
  have h2 := gf128_two_eq_zero
  calc (gf128X ^ 4 + 1) + (gf128X + 1) = gf128X ^ 4 + gf128X + 2 := by ring
    _ = gf128X ^ 4 + gf128X := by rw [h2, add_zero]

/-- $17 \oplus 18 = 3$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 4.2, Case 2). -/
theorem c17_add_c18 : c17 + c18 = c3 := by rw [← c17_add_c3, gf128_add_cancel_left]

/-- $6 \oplus 2 = 4$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 5, line 625). -/
theorem c6_add_c2 : c6 + c2 = c4 := by
  unfold c6 c2 c4
  rw [add_assoc, gf128_add_self, add_zero]

/-- $6 \oplus 4 = 2$ in $\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Section 5, line 625). -/
theorem c6_add_c4 : c6 + c4 = c2 := by rw [← c6_add_c2, gf128_add_cancel_left]

/-- Generator characterization of $2 = X$ in `GF128`. -/
theorem c2_eq_gf128X : c2 = gf128X := by rfl

/-- Generator characterization of $3 = X + 1$ in `GF128`. -/
theorem c3_eq_gf128X_add_one : c3 = gf128X + 1 := by rfl

/-- $3 \oplus 1 = 2$ in `GF128`. -/
theorem c3_add_one : c3 + 1 = c2 := by
  unfold c3 c2
  rw [add_assoc, gf128_add_self, add_zero]

/-- $5 \oplus 1 = 4 = X^2$ in `GF128`. -/
theorem c5_add_one : c5 + 1 = gf128X ^ 2 := by
  unfold c5
  rw [add_assoc, gf128_add_self, add_zero]

/-- $17 \oplus 1 = X^4$ in `GF128`. -/
theorem c17_add_one : c17 + 1 = gf128X ^ 4 := by
  unfold c17
  rw [add_assoc, gf128_add_self, add_zero]

/-- $7^2 = X^4 + X^2 + 1$ in `GF128` (Frobenius squaring in characteristic 2). -/
theorem c7_sq : c7 ^ 2 = gf128X ^ 4 + gf128X ^ 2 + 1 := by
  unfold c7
  have h2 := gf128_two_eq_zero
  calc (gf128X ^ 2 + gf128X + 1) ^ 2 =
        gf128X ^ 4 + gf128X ^ 2 + 1 + 2 * (gf128X ^ 3 + gf128X ^ 2 + gf128X) := by ring
    _ = gf128X ^ 4 + gf128X ^ 2 + 1 := by rw [h2, zero_mul, add_zero]

/-- $5 + 17 + 1 = X^4 + X^2 + 1$ in `GF128`. -/
theorem c5_add_c17_add_one : c5 + c17 + 1 = gf128X ^ 4 + gf128X ^ 2 + 1 := by
  unfold c5 c17
  calc (gf128X ^ 2 + 1) + (gf128X ^ 4 + 1) + 1 =
        gf128X ^ 4 + gf128X ^ 2 + 1 + (1 + 1) := by ring
    _ = gf128X ^ 4 + gf128X ^ 2 + 1 := by rw [gf128_add_self, add_zero]

/-- $17 = X^4 + 1$ in `GF128`. -/
theorem c17_eq_gf128X_pow_four_add_one : c17 = gf128X ^ 4 + 1 := by rfl

/-- $5 = X^2 + 1$ in `GF128`. -/
theorem c5_eq_gf128X_sq_add_one : c5 = gf128X ^ 2 + 1 := by rfl

/-! ### Non-Zero Proofs for Field Constants -/

private lemma mk_ne_zero_of_lt {p : (ZMod 2)[X]} (hp0 : p ≠ 0) (hpdeg : p.natDegree < 128) :
    gf128RingEquiv.symm (AdjoinRoot.mk gf128Poly p) ≠ 0 := by
  intro h
  have h0 : AdjoinRoot.mk gf128Poly p = 0 := by
    have := congrArg gf128RingEquiv h
    simpa using this
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt monic_gf128Poly hp0
    (natDegree_gf128Poly ▸ hpdeg) h0

/-- A nonempty sum of distinct powers `gf128X ^ i` with all exponents `< 128` is nonzero in
`GF128` (linear independence of $\{1, X, \dots, X^{127}\}$ over $\mathbb{F}_2$). -/
theorem gf128X_sum_pow_ne_zero {S : Finset ℕ} (hne : S.Nonempty)
    (hbound : ∀ i ∈ S, i < 128) :
    ∑ i ∈ S, gf128X ^ i ≠ 0 := by
  let p : (ZMod 2)[X] := ∑ i ∈ S, (X ^ i : (ZMod 2)[X])
  have heval : gf128RingEquiv.symm (AdjoinRoot.mk gf128Poly p) = ∑ i ∈ S, gf128X ^ i := by
    simp only [p, map_sum, map_pow, AdjoinRoot.mk_X]
    rfl
  rw [← heval]
  refine mk_ne_zero_of_lt ?_ ?_
  · intro h0
    set m := S.max' hne
    have hm : m ∈ S := S.max'_mem hne
    have hcoeff := congrArg (fun q : (ZMod 2)[X] => q.coeff m) h0
    simp only [p, Polynomial.finsetSum_coeff, coeff_X_pow, coeff_zero] at hcoeff
    rw [Finset.sum_eq_single m] at hcoeff
    · simp at hcoeff
    · intro b _ hbm
      simp [hbm.symm]
    · intro hnm
      exact absurd hm hnm
  · refine lt_of_le_of_lt (natDegree_sum_le S (fun i => (X ^ i : (ZMod 2)[X]))) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun i hi => ?_⟩
    dsimp only [Function.comp_apply]
    rw [natDegree_X_pow]
    exact hbound i hi

/-- $7 = X^2 + X + 1 \neq 0$ in `GF128`. -/
theorem c7_ne_zero : c7 ≠ 0 := by
  have h : c7 = ∑ i ∈ ({0, 1, 2} : Finset ℕ), gf128X ^ i := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      pow_zero, pow_one, c7]
    ring
  rw [h]
  exact gf128X_sum_pow_ne_zero ⟨0, by simp⟩ (by intro i hi; simp at hi; omega)

/-- $2 = X \neq 0$ in `GF128`. -/
theorem c2_ne_zero : c2 ≠ 0 := by
  have h : c2 = gf128RingEquiv.symm (AdjoinRoot.mk gf128Poly X) := by
    simp [c2, gf128X, AdjoinRoot.mk_X]
  rw [h]
  exact mk_ne_zero_of_lt X_ne_zero (by simp)

/-- $3 = X + 1 \neq 0$ in `GF128`. -/
theorem c3_ne_zero : c3 ≠ 0 := by
  have h : c3 = gf128RingEquiv.symm (AdjoinRoot.mk gf128Poly (X + 1)) := by
    rw [map_add, AdjoinRoot.mk_X, map_one, map_add, map_one]
    rfl
  rw [h]
  refine mk_ne_zero_of_lt ?_ ?_
  · intro h0
    have := congrArg (fun p => p.coeff 1) h0
    simp [coeff_X, coeff_one] at this
  · have : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    omega

/-- $5 = 3^2 \neq 0$ in `GF128`. -/
theorem c5_ne_zero : c5 ≠ 0 := by rw [← c3_sq]; exact pow_ne_zero 2 c3_ne_zero

/-- $6 = 2 \cdot 3 \neq 0$ in `GF128`. -/
theorem c6_ne_zero : c6 ≠ 0 := by rw [← c2_mul_c3]; exact mul_ne_zero c2_ne_zero c3_ne_zero

/-- $17 = 3^4 \neq 0$ in `GF128`. -/
theorem c17_ne_zero : c17 ≠ 0 := by rw [← c3_pow_four]; exact pow_ne_zero 4 c3_ne_zero

/-- $24 = X^3(X + 1) \neq 0$ in `GF128`. -/
theorem c24_ne_zero : c24 ≠ 0 := by
  have h : c24 = c2 ^ 3 * c3 := by unfold c24 c2 c3; ring
  rw [h]
  exact mul_ne_zero (pow_ne_zero 3 c2_ne_zero) c3_ne_zero

/-- $5 \neq 17$ in `GF128`. -/
theorem c5_ne_c17 : c5 ≠ c17 := by
  intro h
  have h0 : c3 ^ 4 + c3 ^ 2 = 0 := by rw [c3_pow_four, c3_sq, ← h, gf128_add_self]
  have hfac : c3 ^ 2 * (c3 ^ 2 + 1) = 0 := by
    calc c3 ^ 2 * (c3 ^ 2 + 1) = c3 ^ 4 + c3 ^ 2 := by ring
      _ = 0 := h0
  have h3sq1 : c3 ^ 2 + 1 = c2 ^ 2 := by
    rw [c3_sq]
    unfold c5 c2
    rw [add_assoc, gf128_add_self, add_zero]
  rw [h3sq1] at hfac
  exact mul_ne_zero (pow_ne_zero 2 c3_ne_zero) (pow_ne_zero 2 c2_ne_zero) hfac

/-- $6 \neq 18$ in `GF128`. -/
theorem c6_ne_c18 : c6 ≠ c18 := by
  intro h
  have : c5 = c17 := by
    calc c5 = c6 + c3 := c6_add_c3.symm
      _ = c18 + c3 := by rw [h]
      _ = c17 := by rw [← c17_add_c18, add_comm c17 c18, gf128_add_cancel_left]
  exact c5_ne_c17 this

/-! ### $10^*$ Padding and Unpadding on 128-Bit Blocks (`arXiv:2309.14368`, Sects. 2.1, 3.3, 4.2) -/

/-- Pad a fractional bit list `m` (of length $< 128$) to a 128-bit string $m \| 10^*$ using
`Cslib.BitString.pad10star`, then interpret it in `GF128`. -/
noncomputable def pad10StarBlock (m : List Bool) : GF128 :=
  gf128EquivBitString.symm fun i : Fin 128 => (Cslib.BitString.pad10star 128 m).getD i false

/-- Remove trailing $10^*$ padding (`⌊x⌋_{10^*}` in `arXiv:2309.14368`, Section 4.2, line 580),
returning `none` when `x = 0` (no `true` bit exists). -/
noncomputable def unpad10StarBlock (x : GF128) : Option (List Bool) :=
  let bs := List.ofFn (gf128EquivBitString x)
  match bs.reverse.dropWhile (!·) with
  | [] => none
  | _ :: rest => some rest.reverse

private lemma getD_eq_getElem_local {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma pad10Star_list_ofFn {m : List Bool} (hm : m.length < 128) :
    List.ofFn (gf128EquivBitString (pad10StarBlock m)) = Cslib.BitString.pad10star 128 m := by
  have hlen : (Cslib.BitString.pad10star 128 m).length = 128 := by
    rw [Cslib.BitString.length_pad10star (by omega), Nat.div_eq_of_lt hm]
  apply List.ext_getElem
  · rw [List.length_ofFn, hlen]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    have hinv :
        gf128EquivBitString (pad10StarBlock m) ⟨i, by rw [List.length_ofFn] at hi1; exact hi1⟩ =
        (Cslib.BitString.pad10star 128 m).getD i false := by
      unfold pad10StarBlock
      rw [AddEquiv.apply_symm_apply]
    rw [hinv]
    exact getD_eq_getElem_local _ _ _ hi2

/-- `unpad10StarBlock` is a left inverse to `pad10StarBlock` on all bit lists of length $< 128$. -/
theorem unpad10StarBlock_pad10StarBlock {m : List Bool} (hm : m.length < 128) :
    unpad10StarBlock (pad10StarBlock m) = some m := by
  unfold unpad10StarBlock
  dsimp only
  rw [pad10Star_list_ofFn hm, Cslib.BitString.pad10star]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.singleton_append]
  have hdrop : ∀ k (l : List Bool),
      (List.replicate k false ++ true :: l).dropWhile (!·) = true :: l := by
    intro k l
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hdrop]
  simp only [List.reverse_reverse]

/-- Every nonzero element `x ∈ GF128` unpads to a unique bit list `m` of length $< 128$ whose
$10^*$-padding equals `x`. -/
theorem exists_unpad10StarBlock_of_ne_zero {x : GF128} (hx : x ≠ 0) :
    ∃ m : List Bool, m.length < 128 ∧
      unpad10StarBlock x = some m ∧ pad10StarBlock m = x := by
  set bs : List Bool := List.ofFn (gf128EquivBitString x) with hbs
  have hbs_len : bs.length = 128 := by rw [hbs, List.length_ofFn]
  have hne : bs.reverse.dropWhile (!·) ≠ [] := by
    intro hemp
    apply hx
    apply gf128EquivBitString.injective
    rw [map_zero]
    funext i
    have hmem : (gf128EquivBitString x) i ∈ bs.reverse := by
      rw [List.mem_reverse, hbs, List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hall : ∀ b ∈ bs.reverse, (!b) = true := List.dropWhile_eq_nil_iff.mp hemp
    have hi := hall _ hmem
    simpa [Bool.zero_eq_false] using hi
  cases hcase : bs.reverse.dropWhile (!·) with
  | nil => exact absurd hcase hne
  | cons b rest =>
    have hb : b = true := by
      have hnot := List.head_dropWhile_not (!·) (l := bs.reverse) (by rw [hcase]; simp)
      simp only [hcase, List.head_cons, Bool.not_eq_false'] at hnot
      exact hnot
    subst hb
    set prefixF := bs.reverse.takeWhile (!·)
    have hsplit : prefixF ++ true :: rest = bs.reverse := by
      rw [← hcase]
      exact List.takeWhile_append_dropWhile
    have hpref : prefixF = List.replicate prefixF.length false := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun a ha => ?_⟩
      have := List.mem_takeWhile_imp ha
      simpa using this
    set m := rest.reverse
    have hm_len : m.length < 128 := by
      have hlen := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons, List.length_reverse, hbs_len] at hlen
      have : m.length = rest.length := List.length_reverse
      omega
    have hbs_eq : bs = Cslib.BitString.pad10star 128 m := by
      have hrev := congrArg List.reverse hsplit
      simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
        List.append_assoc, List.singleton_append] at hrev
      rw [hpref, List.reverse_replicate] at hrev
      have hplen : prefixF.length = (128 - (m.length + 1) % 128) % 128 := by
        have hlen := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons, List.length_reverse, hbs_len] at hlen
        have hml : m.length = rest.length := List.length_reverse
        have hlt : m.length + 1 ≤ 128 := by omega
        rcases eq_or_lt_of_le hlt with heq | hlt'
        · rw [heq]; omega
        · rw [Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt (by omega)]; omega
      rw [Cslib.BitString.pad10star, ← hplen]
      exact hrev.symm
    refine ⟨m, hm_len, ?_, ?_⟩
    · simp only [unpad10StarBlock, ← hbs, hcase, m]
    · apply gf128EquivBitString.injective
      funext i
      have hget := congrArg (fun l => l.getD (i : ℕ) false) hbs_eq
      have h1 : bs.getD (i : ℕ) false = gf128EquivBitString x i := by
        rw [getD_eq_getElem_local _ _ _ (by rw [hbs_len]; exact i.isLt)]
        simp only [hbs, List.getElem_ofFn, Fin.eta]
      unfold pad10StarBlock
      rw [AddEquiv.apply_symm_apply, ← hget, h1]

/-- A nonzero element `x ∈ GF128` unpads to a *nonempty* fractional bit list (`1 ≤ |m| ≤ 127`)
iff `x ≠ 0` and `x ≠ pad10StarBlock []`. -/
theorem exists_nonempty_unpad10StarBlock {x : GF128} (hx0 : x ≠ 0)
    (hx1 : x ≠ pad10StarBlock []) :
    ∃ m : List Bool, 1 ≤ m.length ∧ m.length < 128 ∧
      unpad10StarBlock x = some m ∧ pad10StarBlock m = x := by
  obtain ⟨m, hm_lt, hunpad, hpad⟩ := exists_unpad10StarBlock_of_ne_zero hx0
  have hm_pos : 1 ≤ m.length := by
    by_contra h0
    have hnil : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact hx1 hpad.symm
  exact ⟨m, hm_pos, hm_lt, hunpad, hpad⟩

/-! ### AES-Style Inverse Permutation and 4-Differential-Uniformity on `GF128` -/

/-- The AES-style shifted inverse permutation $x \mapsto (x + c)^{-1}$ on `GF128` (with $0^{-1} = 0$
in Lean's `Field`), an involution on all $2^{128}$ field elements. -/
noncomputable def invPerm (c : GF128) : Equiv.Perm GF128 where
  toFun x := (x + c)⁻¹
  invFun y := y⁻¹ + c
  left_inv x := by simp
  right_inv y := by simp

/-- Evaluation of `invPerm`. -/
@[simp] theorem invPerm_apply (c x : GF128) : invPerm c x = (x + c)⁻¹ := by rfl

/-- For any shifted inverse cipher $E(x) = (x + c)^{-1}$ on `GF128`, any distinct offsets $a \neq b$
(period $s = a + b \neq 0$), and any $t \notin \{0, s\}$, the function
$g(x) = E(x + a) + E(x + b)$ collides with its $t$-shift on at most $4$ inputs in `GF128`. -/
theorem card_invPerm_diff_collision_le (c a b t : GF128) (hab : a ≠ b)
    (ht0 : t ≠ 0) (hts : t ≠ a + b) :
    #{x : GF128 | invPerm c (x + a) + invPerm c (x + b) =
        invPerm c (x + t + a) + invPerm c (x + t + b)} ≤ 4 := by
  set s := a + b with hs_def
  have hs0 : s ≠ 0 := by
    intro h
    have h1 : a + (a + b) = a + 0 := congrArg (a + ·) h
    rw [gf128_add_cancel_left, add_zero] at h1
    exact hab h1.symm
  let bad : Finset GF128 := {a + c, b + c, a + c + t, b + c + t}
  have hsub : (univ.filter fun x : GF128 =>
      invPerm c (x + a) + invPerm c (x + b) =
        invPerm c (x + t + a) + invPerm c (x + t + b)) ⊆ bad := by
    intro x hx
    have heq : (x + a + c)⁻¹ + (x + b + c)⁻¹ = (x + t + a + c)⁻¹ + (x + t + b + c)⁻¹ := by
      simpa only [invPerm_apply] using (mem_filter.mp hx).2
    by_contra hnot
    have hnot1 : x ≠ a + c := fun h => hnot (by simp [bad, h])
    have hnot2 : x ≠ b + c := fun h => hnot (by simp [bad, h])
    have hnot3 : x ≠ a + c + t := fun h => hnot (by simp [bad, h])
    have hnot4 : x ≠ b + c + t := fun h => hnot (by simp [bad, h])
    set z := x + a + c with hz
    have hzb : x + b + c = z + s := by
      rw [hz, hs_def]
      calc x + b + c = x + (a + a) + b + c := by rw [gf128_add_self, add_zero]
        _ = x + a + c + (a + b) := by ring
    have hzt : x + t + a + c = z + t := by rw [hz]; ring
    have hztb : x + t + b + c = z + t + s := by
      calc x + t + b + c = (x + b + c) + t := by ring
        _ = (z + s) + t := by rw [hzb]
        _ = z + t + s := by ring
    have hz0 : z ≠ 0 := by
      intro h0
      apply hnot1
      have : x + (a + c) = 0 := by rw [← add_assoc]; exact h0
      have h1 := congrArg (· + (a + c)) this
      rw [gf128_add_cancel_right, zero_add] at h1
      exact h1
    have hzs0 : z + s ≠ 0 := by
      intro h0
      apply hnot2
      rw [← hzb] at h0
      have : x + (b + c) = 0 := by rw [← add_assoc]; exact h0
      have h1 := congrArg (· + (b + c)) this
      rw [gf128_add_cancel_right, zero_add] at h1
      exact h1
    have hzt0 : z + t ≠ 0 := by
      intro h0
      apply hnot3
      have : x + (a + c + t) = 0 := by
        calc x + (a + c + t) = z + t := by rw [hz]; ring
          _ = 0 := h0
      have h1 := congrArg (· + (a + c + t)) this
      rw [gf128_add_cancel_right, zero_add] at h1
      exact h1
    have hzts0 : z + t + s ≠ 0 := by
      intro h0
      apply hnot4
      have : x + (b + c + t) = 0 := by
        calc x + (b + c + t) = x + t + b + c := by ring
          _ = z + t + s := hztb
          _ = 0 := h0
      have h1 := congrArg (· + (b + c + t)) this
      rw [gf128_add_cancel_right, zero_add] at h1
      exact h1
    rw [hzb, hzt, hztb] at heq
    have hfrac1 : z⁻¹ + (z + s)⁻¹ = s / (z * (z + s)) := by
      field_simp [hz0, hzs0]
      calc (z + s) + z = (z + z) + s := by ring
        _ = s := by rw [gf128_add_self, zero_add]
    have hfrac2 : (z + t)⁻¹ + (z + t + s)⁻¹ = s / ((z + t) * (z + t + s)) := by
      field_simp [hzt0, hzts0]
      calc (z + t + s) + (z + t) = ((z + t) + (z + t)) + s := by ring
        _ = s := by rw [gf128_add_self, zero_add]
    rw [hfrac1, hfrac2] at heq
    have hden : z * (z + s) = (z + t) * (z + t + s) := by
      have hmul : s * ((z + t) * (z + t + s)) = s * (z * (z + s)) := by
        have hd1 : z * (z + s) ≠ 0 := mul_ne_zero hz0 hzs0
        have hd2 : (z + t) * (z + t + s) ≠ 0 := mul_ne_zero hzt0 hzts0
        exact (div_eq_div_iff hd1 hd2).mp heq
      exact (mul_left_cancel₀ hs0 hmul).symm
    have hts_zero : t * (t + s) = 0 := by
      have hdiff : (z + t) * (z + t + s) + z * (z + s) = 0 := by
        rw [← hden, gf128_add_self]
      have h2 := gf128_two_eq_zero
      have hexp : (z + t) * (z + t + s) + z * (z + s) = t * (t + s) := by
        calc (z + t) * (z + t + s) + z * (z + s) =
              2 * (z ^ 2 + z * t + z * s) + t * (t + s) := by ring
          _ = t * (t + s) := by rw [h2, zero_mul, zero_add]
      rw [hexp] at hdiff
      exact hdiff
    rcases mul_eq_zero.mp hts_zero with rfl | hts'
    · exact ht0 rfl
    · apply hts
      have h1 := congrArg (· + s) hts'
      rw [gf128_add_cancel_right, zero_add] at h1
      exact h1
  calc
    #{x : GF128 | invPerm c (x + a) + invPerm c (x + b) =
        invPerm c (x + t + a) + invPerm c (x + t + b)}
      ≤ #bad := card_le_card hsub
    _ ≤ 4 := by
      refine le_trans (card_insert_le _ _) ?_
      refine Nat.add_le_add_right (le_trans (card_insert_le _ _) ?_) 1
      refine Nat.add_le_add_right (le_trans (card_insert_le _ _) ?_) 1
      simp

end Papers.arxiv_2309_14368
