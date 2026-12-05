module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Grierson, Konstantinos Chalkias,
   William J Buchanan, Leandros Maglaras, "Double Public Key Signing Function Oracle Attack on
   EdDSA Software Implementations", arXiv:2308.15009, https://arxiv.org/abs/2308.15009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# EdDSA Curve Group Decomposition and RFC 8032 Parameter Notes

This module formalizes the elliptic-curve group decomposition `E ≃+ ZMod ℓ × ZMod c`, the point
order classification (small order, mixed order, prime order `ℓ`), and Table 1 parameter notes
from Section 2 (`sec:eddsa`, `main.tex:89, 97-120`) of Grierson, Chalkias, Buchanan, and Maglaras,
*Double Public Key Signing Function Oracle Attack on EdDSA Software Implementations*
(`arXiv:2308.15009`).

## Main definitions

* `GroupDecomposition`: explicit isomorphism `E ≃+ ZMod ℓ × ZMod c` with base point `G` and
  small-order torsion generator `T_c` (`main.tex:117-120`).
* `GroupDecomposition.IsSmallOrder`, `GroupDecomposition.IsMixedOrder`,
  `GroupDecomposition.IsPrimeOrder`: point order classification (`main.tex:119`).
* `ed25519Prime`, `ed448RfcPrime`, `paperEd448Modulus`: field moduli from Table 1
  (`main.tex:89, 105`).

## Main results

* `GroupDecomposition.natCard_eq`: `Nat.card E = c * ℓ` (`main.tex:117`).
* `GroupDecomposition.existsUnique_decomp`: unique representation `P = g • G + t • T_c`
  (`main.tex:119`).
* `GroupDecomposition.isSmallOrder_iff_exists_torsionGen` and
  `GroupDecomposition.isSmallOrder_iff_cofactor_smul_eq_zero`: characterizations of small-order
  points (`main.tex:157, 162`).
* `GroupDecomposition.isPrimeOrder_iff_addOrderOf_eq`: order-`ℓ` points have exact additive order
  `ℓ` (`main.tex:119`).
* `dvd_paperEd448Modulus`, `not_prime_paperEd448Modulus`: formalization note proving that
  `2^448 - 2^244 - 1` (`main.tex:89, 105`) is divisible by `181` and hence composite.
-/

public section

namespace Papers.arxiv_2308_15009

/-- Decomposition of an EdDSA curve group `E` as `E ≃+ ZMod ℓ × ZMod c` (`main.tex:117-120`),
with base point `G` generating the subgroup of order `ℓ` and torsion point `T_c` generating the
subgroup of order `c`. -/
structure GroupDecomposition (E : Type*) [AddCommGroup E] (ℓ c : ℕ) where
  /-- Explicit additive group isomorphism `E ≃+ ZMod ℓ × ZMod c`. -/
  equiv : E ≃+ ZMod ℓ × ZMod c

namespace GroupDecomposition

variable {E : Type*} [AddCommGroup E] {ℓ c : ℕ} (D : GroupDecomposition E ℓ c)

/-- Base point `G ∈ E` corresponding to `(1, 0) ∈ ZMod ℓ × ZMod c` (`main.tex:119`). -/
def basePoint : E := D.equiv.symm (1, 0)

/-- Small torsion generator `T_c ∈ E` corresponding to `(0, 1) ∈ ZMod ℓ × ZMod c`
(`main.tex:119`). -/
def torsionGen : E := D.equiv.symm (0, 1)

/-- The `ZMod ℓ`-coordinate (discrete log component `g`) of a point `P ∈ E`. -/
def logCoord (P : E) : ZMod ℓ := (D.equiv P).1

/-- The `ZMod c`-coordinate (small-order torsion component `t`) of a point `P ∈ E`. -/
def torsionCoord (P : E) : ZMod c := (D.equiv P).2

/-- Scalar multiplication acts on `logCoord` as multiplication by `k : ZMod ℓ`. -/
@[simp] theorem logCoord_nsmul (k : ℕ) (P : E) :
    D.logCoord (k • P) = (k : ZMod ℓ) * D.logCoord P := by
  simp [logCoord, map_nsmul, nsmul_eq_mul]

/-- Scalar multiplication acts on `torsionCoord` as multiplication by `k : ZMod c`. -/
@[simp] theorem torsionCoord_nsmul (k : ℕ) (P : E) :
    D.torsionCoord (k • P) = (k : ZMod c) * D.torsionCoord P := by
  simp [torsionCoord, map_nsmul, nsmul_eq_mul]

/-- `logCoord` is additive on `E`. -/
@[simp] theorem logCoord_add (P Q : E) :
    D.logCoord (P + Q) = D.logCoord P + D.logCoord Q := by
  simp [logCoord, map_add]

/-- `torsionCoord` is additive on `E`. -/
@[simp] theorem torsionCoord_add (P Q : E) :
    D.torsionCoord (P + Q) = D.torsionCoord P + D.torsionCoord Q := by
  simp [torsionCoord, map_add]

@[simp] theorem equiv_basePoint : D.equiv D.basePoint = (1, 0) :=
  D.equiv.apply_symm_apply (1, 0)

@[simp] theorem equiv_torsionGen : D.equiv D.torsionGen = (0, 1) :=
  D.equiv.apply_symm_apply (0, 1)

@[simp] theorem logCoord_basePoint : D.logCoord D.basePoint = 1 := by
  simp [logCoord]

@[simp] theorem torsionCoord_basePoint : D.torsionCoord D.basePoint = 0 := by
  simp [torsionCoord]

@[simp] theorem logCoord_torsionGen : D.logCoord D.torsionGen = 0 := by
  simp [logCoord]

@[simp] theorem torsionCoord_torsionGen : D.torsionCoord D.torsionGen = 1 := by
  simp [torsionCoord]

/-- `ℓ • G = 0` (`G` lies in the `ℓ`-torsion subgroup). -/
theorem order_smul_basePoint : ℓ • D.basePoint = 0 := by
  apply D.equiv.injective
  simp

/-- `c • T_c = 0` (`T_c` lies in the `c`-torsion subgroup). -/
theorem cofactor_smul_torsionGen : c • D.torsionGen = 0 := by
  apply D.equiv.injective
  simp

/-- Exact additive order of `G` is `ℓ` (`main.tex:119`). -/
theorem addOrderOf_basePoint : addOrderOf D.basePoint = ℓ := by
  have h1 : addOrderOf D.basePoint = addOrderOf (D.equiv D.basePoint) :=
    (AddEquiv.addOrderOf_eq D.equiv D.basePoint).symm
  rw [h1, equiv_basePoint, Prod.addOrderOf_mk, addOrderOf_zero, Nat.lcm_one_right,
    ZMod.addOrderOf_one]

/-- Exact additive order of `T_c` is `c` (`main.tex:119`). -/
theorem addOrderOf_torsionGen : addOrderOf D.torsionGen = c := by
  have h1 : addOrderOf D.torsionGen = addOrderOf (D.equiv D.torsionGen) :=
    (AddEquiv.addOrderOf_eq D.equiv D.torsionGen).symm
  rw [h1, equiv_torsionGen, Prod.addOrderOf_mk, addOrderOf_zero, Nat.lcm_one_left,
    ZMod.addOrderOf_one]

/-- Cardinality of the curve group is `|E| = c * ℓ` (`main.tex:117`). -/
theorem natCard_eq (D : GroupDecomposition E ℓ c) :
    Nat.card E = c * ℓ := by
  rw [Nat.card_congr (D.equiv : E ≃ ZMod ℓ × ZMod c), Nat.card_prod, Nat.card_zmod,
    Nat.card_zmod, mul_comm]

/-- Every point `P ∈ E` has a unique representation `P = g • G + t • T_c` with `0 ≤ g < ℓ` and
`0 ≤ t < c` (`main.tex:119`). -/
theorem existsUnique_decomp [NeZero ℓ] [NeZero c] (P : E) :
    ∃! gt : Fin ℓ × Fin c, P = gt.1.val • D.basePoint + gt.2.val • D.torsionGen := by
  refine ⟨(⟨(D.logCoord P).val, ZMod.val_lt _⟩, ⟨(D.torsionCoord P).val, ZMod.val_lt _⟩), ?_, ?_⟩
  · apply D.equiv.injective
    simp only [map_add, map_nsmul, equiv_basePoint, equiv_torsionGen, Prod.smul_mk, smul_zero,
      nsmul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add, logCoord, torsionCoord,
      ZMod.natCast_zmod_val]
  · rintro ⟨⟨g, hg⟩, ⟨t, ht⟩⟩ hP
    have hmap := congrArg D.equiv hP
    simp only [map_add, map_nsmul, equiv_basePoint, equiv_torsionGen, Prod.smul_mk, smul_zero,
      nsmul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add] at hmap
    have h1 : (D.logCoord P).val = g := by
      have : D.logCoord P = (g : ZMod ℓ) := congrArg Prod.fst hmap
      rw [this, ZMod.val_natCast_of_lt hg]
    have h2 : (D.torsionCoord P).val = t := by
      have : D.torsionCoord P = (t : ZMod c) := congrArg Prod.snd hmap
      rw [this, ZMod.val_natCast_of_lt ht]
    ext <;> simp [h1, h2]

/-- A point `P ∈ E` is *small order* when its `G`-component vanishes (`g = 0`; `main.tex:119`). -/
def IsSmallOrder (P : E) : Prop := D.logCoord P = 0

/-- A point `P ∈ E` is *mixed order* when both components are nonzero (`g ≠ 0` and `t ≠ 0`;
`main.tex:119`). -/
def IsMixedOrder (P : E) : Prop := D.logCoord P ≠ 0 ∧ D.torsionCoord P ≠ 0

/-- A point `P ∈ E` has *order `ℓ`* when `g ≠ 0` and `t = 0` (`main.tex:119`). -/
def IsPrimeOrder (P : E) : Prop := D.logCoord P ≠ 0 ∧ D.torsionCoord P = 0

/-- Exhaustive trichotomy of points in `E`: every point is either small order, mixed order, or
order `ℓ` (`main.tex:119`). -/
theorem order_trichotomy (P : E) :
    D.IsSmallOrder P ∨ D.IsMixedOrder P ∨ D.IsPrimeOrder P := by
  by_cases hg : D.logCoord P = 0
  · exact Or.inl hg
  · by_cases ht : D.torsionCoord P = 0
    · exact Or.inr (Or.inr ⟨hg, ht⟩)
    · exact Or.inr (Or.inl ⟨hg, ht⟩)

/-- A point is small order iff it equals `t • T_c` for some `t < c` (`main.tex:157, 162`). -/
theorem isSmallOrder_iff_exists_torsionGen [NeZero c] (P : E) :
    D.IsSmallOrder P ↔ ∃ t : Fin c, P = t.val • D.torsionGen := by
  constructor
  · intro hg
    refine ⟨⟨(D.torsionCoord P).val, ZMod.val_lt _⟩, ?_⟩
    apply D.equiv.injective
    simp only [map_nsmul, equiv_torsionGen, Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_one,
      torsionCoord, ZMod.natCast_zmod_val]
    exact Prod.ext hg rfl
  · rintro ⟨t, rfl⟩
    simp [IsSmallOrder, logCoord]

/-- When `gcd(c, ℓ) = 1`, a point `P ∈ E` is small order iff `c • P = 0` (`main.tex:162`). -/
theorem isSmallOrder_iff_cofactor_smul_eq_zero (hcop : Nat.Coprime c ℓ) (P : E) :
    D.IsSmallOrder P ↔ c • P = 0 := by
  constructor
  · intro hg
    apply D.equiv.injective
    simp only [map_nsmul, map_zero, Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · change c • D.logCoord P = 0
      rw [show D.logCoord P = 0 from hg, smul_zero]
    · change c • D.torsionCoord P = 0
      simp [nsmul_eq_mul]
  · intro hcP
    have hmap : c • D.logCoord P = 0 := by
      have := congrArg (fun x ↦ (D.equiv x).1) hcP
      simpa [logCoord, map_nsmul] using this
    rw [nsmul_eq_mul] at hmap
    have hu : IsUnit (c : ZMod ℓ) := (ZMod.isUnit_iff_coprime c ℓ).mpr hcop
    exact hu.mul_right_eq_zero.mp hmap

/-- When `ℓ` is prime and `gcd(c, ℓ) = 1`, `IsPrimeOrder P` holds iff `addOrderOf P = ℓ`
(`main.tex:119`). -/
theorem isPrimeOrder_iff_addOrderOf_eq [Fact ℓ.Prime] (hcop : Nat.Coprime c ℓ) (P : E) :
    D.IsPrimeOrder P ↔ addOrderOf P = ℓ := by
  have hord :
      addOrderOf P = Nat.lcm (addOrderOf (D.logCoord P)) (addOrderOf (D.torsionCoord P)) := by
    rw [← AddEquiv.addOrderOf_eq D.equiv P]
    exact Prod.addOrderOf_mk
  have hord_g : addOrderOf (D.logCoord P) = 1 → D.logCoord P = 0 := fun hx ↦ by
    have h := addOrderOf_nsmul_eq_zero (D.logCoord P)
    rwa [hx, one_nsmul] at h
  have hord_t : addOrderOf (D.torsionCoord P) = 1 → D.torsionCoord P = 0 := fun hx ↦ by
    have h := addOrderOf_nsmul_eq_zero (D.torsionCoord P)
    rwa [hx, one_nsmul] at h
  constructor
  · rintro ⟨hg, ht⟩
    rw [hord, ht, addOrderOf_zero, Nat.lcm_one_right]
    have hdvd : addOrderOf (D.logCoord P) ∣ ℓ := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      simp [nsmul_eq_mul]
    rcases (Fact.out : ℓ.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hℓ
    · exact absurd (hord_g h1) hg
    · exact hℓ
  · intro hP
    have hP' : Nat.lcm (addOrderOf (D.logCoord P)) (addOrderOf (D.torsionCoord P)) = ℓ :=
      hord.symm.trans hP
    have hdvd_t1 : addOrderOf (D.torsionCoord P) ∣ ℓ := by
      have h := Nat.dvd_lcm_right (addOrderOf (D.logCoord P)) (addOrderOf (D.torsionCoord P))
      rwa [hP'] at h
    have hdvd_t2 : addOrderOf (D.torsionCoord P) ∣ c := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      simp [nsmul_eq_mul]
    have ht1 : addOrderOf (D.torsionCoord P) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop hdvd_t2 hdvd_t1
    have ht0 : D.torsionCoord P = 0 := hord_t ht1
    refine ⟨?_, ht0⟩
    intro hg
    have h1 : addOrderOf (D.logCoord P) = 1 := by rw [hg, addOrderOf_zero]
    rw [h1, ht1, Nat.lcm_one_right] at hP'
    exact (Fact.out : ℓ.Prime).ne_one hP'.symm

end GroupDecomposition

/-! ### Table 1 Parameters and Ed448 Field Modulus Formalization Note -/

/-- The Ed25519 field prime `2^255 - 19` (Table 1, `main.tex:89, 105`). -/
def ed25519Prime : ℕ := 2 ^ 255 - 19

/-- Explicit value of `ed25519Prime`. -/
theorem ed25519Prime_eq : ed25519Prime = 2 ^ 255 - 19 := by rfl

/-- The RFC 8032 Ed448 Goldilocks field prime `2^448 - 2^224 - 1`. -/
def ed448RfcPrime : ℕ := 2 ^ 448 - 2 ^ 224 - 1

/-- The Ed448 field modulus `2^448 - 2^244 - 1` as written in `main.tex:89` and Table 1
(`main.tex:105`). -/
def paperEd448Modulus : ℕ := 2 ^ 448 - 2 ^ 244 - 1

private lemma paperEd448Modulus_eq_sq :
    paperEd448Modulus = (2 ^ 224) ^ 2 - 2 ^ 244 - 1 := by
  unfold paperEd448Modulus
  rw [show (448 : ℕ) = 224 * 2 by rfl, pow_mul]

/-- Formalization Note (`main.tex:89`, Table 1 `main.tex:105`): the modulus `2^448 - 2^244 - 1`
written for Ed448 in the paper is divisible by `181` and therefore not prime (hence does not define
a prime field `𝔽_p`). The RFC 8032 Ed448 prime is `2^448 - 2^224 - 1`. -/
theorem dvd_paperEd448Modulus : 181 ∣ paperEd448Modulus := by
  rw [paperEd448Modulus_eq_sq]
  have h1 : 2 ^ 244 + 1 ≤ (2 ^ 224) ^ 2 := by
    have h245 : 2 ^ 244 + 1 ≤ 2 ^ 245 := by
      have hpos : 1 ≤ 2 ^ 244 := Nat.one_le_pow 244 2 (by norm_num)
      rw [pow_succ, mul_two]
      exact Nat.add_le_add_left hpos _
    have h224 : 2 ^ 245 ≤ (2 ^ 224) ^ 2 := by
      rw [show (245 : ℕ) = 224 + 21 by rfl, pow_add, sq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    exact le_trans h245 h224
  rw [Nat.sub_sub, ← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat]
  have h2_90 : (2 : ZMod 181) ^ 90 = -1 := by decide
  have h2_180 : (2 : ZMod 181) ^ 180 = 1 := by
    rw [show (180 : ℕ) = 90 * 2 by rfl, pow_mul, h2_90]; norm_num
  have h224 : (2 : ZMod 181) ^ 224 = (2 : ZMod 181) ^ 44 := by
    rw [show (224 : ℕ) = 180 + 44 by rfl, pow_add, h2_180, one_mul]
  have h244 : (2 : ZMod 181) ^ 244 = (2 : ZMod 181) ^ 64 := by
    rw [show (244 : ℕ) = 180 + 64 by rfl, pow_add, h2_180, one_mul]
  rw [h224, h244]
  decide

/-- Formalization Note (`main.tex:89`, Table 1 `main.tex:105`): `2^448 - 2^244 - 1` is composite,
witnessed by the nontrivial divisor `181`. -/
theorem not_prime_paperEd448Modulus : ¬ Nat.Prime paperEd448Modulus := by
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd 181 dvd_paperEd448Modulus with h1 | h2
  · omega
  · have h183 : 183 ≤ 2 ^ 244 :=
      le_trans (by norm_num : 183 ≤ 2 ^ 8)
        (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by norm_num : 8 ≤ 244))
    have hmul : 2 ^ 244 + 2 ^ 244 = 2 ^ 245 := by rw [← two_mul, ← pow_succ']
    have hstep1 : 2 ^ 244 + 183 ≤ 2 ^ 245 := by
      calc 2 ^ 244 + 183 ≤ 2 ^ 244 + 2 ^ 244 := Nat.add_le_add_left h183 _
        _ = 2 ^ 245 := hmul
    have hstep2 : 2 ^ 245 ≤ (2 ^ 224) ^ 2 := by
      rw [show (245 : ℕ) = 224 + 21 by rfl, pow_add, sq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    have hstep3 : 182 + (2 ^ 244 + 1) ≤ (2 ^ 224) ^ 2 := by
      have := le_trans hstep1 hstep2
      have hcomm : 182 + (2 ^ 244 + 1) = 2 ^ 244 + 183 := by
        rw [Nat.add_comm 182, Nat.add_assoc]
      rwa [hcomm]
    have hstep4 : 181 < paperEd448Modulus := by
      rw [paperEd448Modulus_eq_sq, Nat.sub_sub]
      exact Nat.lt_sub_of_add_lt (Nat.lt_of_succ_le hstep3)
    omega

end Papers.arxiv_2308_15009
