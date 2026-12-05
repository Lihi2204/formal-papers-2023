module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum forgery attacks against OTR structures based on Simon's algorithm",
   arXiv:2310.02924, https://arxiv.org/abs/2310.02924, DOI:
   https://doi.org/10.1142/s021773232350092x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.Cipher.EvenMansour
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# OTR, Prøst-OTR-Even-Mansour, and Characteristic-Two Mask Arithmetic

This module formalizes the underlying algebraic and cryptographic definitions for
Liu–Wang–Li (`arXiv:2310.02924`, Sections 2.1, 3, and 4):

* **GF(2ⁿ) doubling and mask arithmetic** (`gfCoeff`, `gfMask`, `natToGF2Poly`): over any
  characteristic-2 commutative ring `K` with a distinguished doubling element `α : K` (modeling
  multiplication by `X` in `𝔽₂[X] / (p(X))`), integer mask labels `c : ℕ` represent binary
  polynomials evaluated at `α`, so `gfMask α a δ + gfMask α b δ = gfMask α (a ^^^ b) δ`.
* **Canonical `BitString n ≃+ AdjoinRoot p` bridge** (`bitStringEquivAdjoinRoot`) and concrete
  finite field `AdjoinRoot gf32Poly` (`p(X) = X^5 + X^2 + 1`, `n = 5`) with nonlinear Gold APN
  bijection `cubicPermGF32 : Equiv.Perm (AdjoinRoot gf32Poly)` (`x ↦ x^3`).
* **Offset Two-Round (OTR) encryption, decryption, checksum, and tag generation**
  (`otrPairEncrypt`, `otrPairDecrypt`, `otrLastEvenEncrypt`, `otrLastEvenDecrypt`,
  `otrLastOddEncrypt`, `otrEncrypt`, `otrDecrypt`, `otrChecksum`, `otrTagMask`, `otrTag`,
  `otrTagFromCipher`, `otrAuthTag`), matching Minematsu (2014) and Section 2.1 / Eqs. (5)–(9), (16)
  of `arXiv:2310.02924`.
* **Prøst-OTR-Even-Mansour** (`prostOTREncrypt`, `prostOTRTag`), instantiating OTR directly with
  `Cslib.Crypto.EvenMansour.evenMansourEncrypt`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_02924

open Cslib Cslib.Crypto.EvenMansour Polynomial

/-! ### Characteristic-two GF(2ⁿ) mask coefficients -/

section MaskArithmetic

/-- Polynomial evaluation of the binary expansion of `c : ℕ` at `α : K`. Over a characteristic-2
field `𝔽₂[X] / (p(X))` with doubling generator `α = X`, `gfCoeff α c` is the field element
corresponding to the integer mask multiplier `c` in OTR (so `gfCoeff α 2 = α`,
`gfCoeff α 3 = α + 1`, `gfCoeff α 4 = α^2`, `gfCoeff α 5 = α^2 + 1`, etc.). -/
def gfCoeff {K : Type*} [Semiring K] (α : K) (c : ℕ) : K :=
  if c = 0 then 0
  else (if c % 2 = 1 then 1 else 0) + α * gfCoeff α (c / 2)
termination_by c

/-- Binary polynomial in `(ZMod 2)[X]` whose bits are the binary digits of `c : ℕ`. -/
noncomputable def natToGF2Poly (c : ℕ) : Polynomial (ZMod 2) :=
  if c = 0 then 0
  else (if c % 2 = 1 then 1 else 0) + Polynomial.X * natToGF2Poly (c / 2)
termination_by c

/-- OTR mask `c · δ` in a characteristic-2 ring `K` with doubling element `α`. -/
def gfMask {K : Type*} [Semiring K] (α : K) (c : ℕ) (δ : K) : K :=
  gfCoeff α c * δ

/-- Evaluation of `gfMask` as polynomial coefficient multiplication. -/
theorem gfMask_eq {K : Type*} [Semiring K] (α : K) (c : ℕ) (δ : K) :
    gfMask α c δ = gfCoeff α c * δ := by
  rfl

/-- Unit-offset OTR mask `gfMask α c 1 = gfCoeff α c`. -/
@[simp] theorem gfMask_one_right {K : Type*} [Semiring K] (α : K) (c : ℕ) :
    gfMask α c 1 = gfCoeff α c := by
  rw [gfMask_eq, mul_one]

@[simp] theorem gfCoeff_zero {K : Type*} [Semiring K] (α : K) : gfCoeff α 0 = 0 := by
  rw [gfCoeff]; simp

theorem gfCoeff_eq_of_ne_zero {K : Type*} [Semiring K] (α : K) {c : ℕ} (hc : c ≠ 0) :
    gfCoeff α c = (if c % 2 = 1 then 1 else 0) + α * gfCoeff α (c / 2) := by
  rw [gfCoeff]; simp [hc]

@[simp] theorem gfCoeff_one {K : Type*} [Semiring K] (α : K) : gfCoeff α 1 = 1 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]; simp

@[simp] theorem gfCoeff_two {K : Type*} [Semiring K] (α : K) : gfCoeff α 2 = α := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]; simp

theorem gfCoeff_three {K : Type*} [Semiring K] (α : K) : gfCoeff α 3 = 1 + α := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]; simp

theorem gfCoeff_four {K : Type*} [Semiring K] (α : K) : gfCoeff α 4 = α ^ 2 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]
  simp [sq]

theorem gfCoeff_five {K : Type*} [Semiring K] (α : K) : gfCoeff α 5 = 1 + α ^ 2 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]
  simp [sq]

theorem gfCoeff_eight {K : Type*} [Semiring K] (α : K) : gfCoeff α 8 = α ^ 3 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]
  simp [gfCoeff_four, pow_succ']

theorem gfCoeff_nine {K : Type*} [Semiring K] (α : K) : gfCoeff α 9 = 1 + α ^ 3 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]
  simp [gfCoeff_four, pow_succ']

theorem gfCoeff_ten {K : Type*} [Semiring K] (α : K) : gfCoeff α 10 = α + α ^ 3 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]
  simp [gfCoeff_five, mul_add, pow_succ']

theorem gfCoeff_twelve {K : Type*} [Semiring K] (α : K) : gfCoeff α 12 = α ^ 2 + α ^ 3 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega), gfCoeff_eq_of_ne_zero α (c := 6) (by omega)]
  simp [gfCoeff_three, mul_add, pow_succ']

theorem gfCoeff_thirteen {K : Type*} [Semiring K] (α : K) :
    gfCoeff α 13 = 1 + α ^ 2 + α ^ 3 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega), gfCoeff_eq_of_ne_zero α (c := 6) (by omega)]
  simp [gfCoeff_three, mul_add, pow_succ', add_assoc]

theorem gfCoeff_fourteen {K : Type*} [Semiring K] (α : K) :
    gfCoeff α 14 = α + α ^ 2 + α ^ 3 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega), gfCoeff_eq_of_ne_zero α (c := 7) (by omega)]
  simp [gfCoeff_three, mul_add, pow_succ', add_assoc]

theorem gfCoeff_sixteen {K : Type*} [Semiring K] (α : K) : gfCoeff α 16 = α ^ 4 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]
  simp [gfCoeff_eight, pow_succ']

theorem gfCoeff_twenty {K : Type*} [Semiring K] (α : K) : gfCoeff α 20 = α ^ 2 + α ^ 4 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]
  simp [gfCoeff_ten, mul_add, pow_succ']

theorem gfCoeff_twenty_six {K : Type*} [Semiring K] (α : K) :
    gfCoeff α 26 = α + α ^ 3 + α ^ 4 := by
  rw [gfCoeff_eq_of_ne_zero α (by omega)]
  simp [gfCoeff_thirteen, mul_add, pow_succ', add_assoc]

/-- Power-of-two mask coefficient `gfCoeff α (2 ^ k) = α ^ k`. -/
theorem gfCoeff_two_pow {K : Type*} [Semiring K] (α : K) (k : ℕ) :
    gfCoeff α (2 ^ k) = α ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : 2 ^ (k + 1) ≠ 0 := by positivity
    rw [gfCoeff_eq_of_ne_zero α hne]
    have hmod : 2 ^ (k + 1) % 2 = 0 := by
      rw [pow_succ]
      omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ]
      omega
    rw [hmod, hdiv, ih]
    simp [pow_succ']

private theorem nat_eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hi ⊢

private theorem nat_xor_mod_two (a b : ℕ) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have h1 : (a ^^^ b).testBit 0 = ((a.testBit 0) != (b.testBit 0)) := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h1
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;>
    simp [ha, hb, hab] at h1 ⊢

private theorem nat_xor_div_two (a b : ℕ) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_div_two, Nat.testBit_xor]

/-- In characteristic 2, `gfCoeff α` converts bitwise XOR of natural numbers into ring addition. -/
theorem gfCoeff_xor {K : Type*} [CommRing K] [CharP K 2] (α : K) (a b : ℕ) :
    gfCoeff α (a ^^^ b) = gfCoeff α a + gfCoeff α b := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    have hlt : a / 2 + b / 2 < n := by omega
    have hrec := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
    have hbit : ((if (a ^^^ b) % 2 = 1 then (1 : K) else 0)) =
        (if a % 2 = 1 then 1 else 0) + (if b % 2 = 1 then 1 else 0) := by
      have hmod := nat_xor_mod_two a b
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
      · simp [hmod, ha0, hb0]
      · simp [hmod, ha0, hb1]
      · simp [hmod, ha1, hb0]
      · simp [hmod, ha1, hb1, CharTwo.add_self_eq_zero]
    have hdiv := nat_xor_div_two a b
    by_cases hab : a ^^^ b = 0
    · have heq : a = b := nat_eq_of_xor_eq_zero hab
      subst heq
      rw [hab, gfCoeff_zero, CharTwo.add_self_eq_zero]
    · rw [gfCoeff_eq_of_ne_zero α hab, gfCoeff_eq_of_ne_zero α ha, gfCoeff_eq_of_ne_zero α hb,
        hbit, hdiv, hrec]
      ring

/-- Bitwise XOR of OTR mask indices corresponds to ring addition of masks. -/
theorem gfMask_xor {K : Type*} [CommRing K] [CharP K 2] (α : K) (a b : ℕ) (δ : K) :
    gfMask α (a ^^^ b) δ = gfMask α a δ + gfMask α b δ := by
  simp only [gfMask, gfCoeff_xor, add_mul]

/-- Ring addition of two OTR masks equals the mask of their bitwise XOR index. -/
theorem gfMask_add {K : Type*} [CommRing K] [CharP K 2] (α : K) (a b : ℕ) (δ : K) :
    gfMask α a δ + gfMask α b δ = gfMask α (a ^^^ b) δ :=
  (gfMask_xor α a b δ).symm

/-- Mask doubling identity: `α ^ k * δ = gfMask α (2 ^ k) δ`. -/
theorem pow_mul_eq_gfMask_two_pow {K : Type*} [Semiring K] (α δ : K) (k : ℕ) :
    α ^ k * δ = gfMask α (2 ^ k) δ := by
  rw [gfMask, gfCoeff_two_pow]

@[simp] theorem natToGF2Poly_zero : natToGF2Poly 0 = 0 := by
  rw [natToGF2Poly]; simp

theorem natToGF2Poly_eq_of_ne_zero {c : ℕ} (hc : c ≠ 0) :
    natToGF2Poly c = (if c % 2 = 1 then 1 else 0) + Polynomial.X * natToGF2Poly (c / 2) := by
  rw [natToGF2Poly]; simp [hc]

/-- Evaluating `natToGF2Poly c` at `α` in a `ZMod 2`-algebra recovers `gfCoeff α c`. -/
theorem aeval_natToGF2Poly {K : Type*} [CommRing K] [Algebra (ZMod 2) K] (α : K) (c : ℕ) :
    Polynomial.aeval α (natToGF2Poly c) = gfCoeff α c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    by_cases hc : c = 0
    · subst hc; simp
    · rw [natToGF2Poly_eq_of_ne_zero hc, gfCoeff_eq_of_ne_zero α hc,
        map_add, map_mul, Polynomial.aeval_X, ih (c / 2) (by omega)]
      split_ifs <;> simp

/-- Every nonzero `c : ℕ` maps to a nonzero binary polynomial `natToGF2Poly c`. -/
theorem natToGF2Poly_ne_zero {c : ℕ} (hc : c ≠ 0) : natToGF2Poly c ≠ 0 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rw [natToGF2Poly_eq_of_ne_zero hc]
    by_cases hodd : c % 2 = 1
    · intro hzero
      have h0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hzero
      simp [hodd] at h0
    · have hdiv : c / 2 ≠ 0 := by omega
      have hne := ih (c / 2) (by omega) hdiv
      simp only [hodd, ↓reduceIte, zero_add]
      exact mul_ne_zero Polynomial.X_ne_zero hne

/-- If `c < 2 ^ n` with `1 ≤ n`, then `(natToGF2Poly c).natDegree < n`. -/
theorem natToGF2Poly_natDegree_lt {c n : ℕ} (hn : 1 ≤ n) (hc : c < 2 ^ n) :
    (natToGF2Poly c).natDegree < n := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    by_cases hc0 : c = 0
    · subst hc0; simp
    rw [natToGF2Poly_eq_of_ne_zero hc0]
    rcases n with _ | n
    · have hc1 : c = 1 := by omega
      subst hc1
      simp
    · have hdiv : c / 2 < 2 ^ (n + 1) := by
        rw [pow_succ'] at hc
        omega
      have hdeg := ih (by omega) hdiv
      have hconst : ((if c % 2 = 1 then (1 : Polynomial (ZMod 2)) else 0)).natDegree ≤ 0 := by
        split_ifs <;> simp
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt (by omega) ?_)
      by_cases hq : natToGF2Poly (c / 2) = 0
      · simp [hq]
      · rw [Polynomial.natDegree_X_mul hq]
        omega

/-- Characteristic `2` of `AdjoinRoot p` for any irreducible `p : (ZMod 2)[X]`. -/
theorem charP_adjoinRoot {p : Polynomial (ZMod 2)} (hp : Irreducible p) :
    CharP (AdjoinRoot p) 2 := by
  have : Fact (Irreducible p) := ⟨hp⟩
  exact Algebra.charP_iff (ZMod 2) (AdjoinRoot p) 2 |>.mp inferInstance

/-- In `AdjoinRoot p` for irreducible `p : (ZMod 2)[X]`, every nonzero mask index
`0 < c < 2 ^ p.natDegree` yields a nonzero field element `gfCoeff (AdjoinRoot.root p) c ≠ 0`. -/
theorem gfCoeff_adjoinRoot_ne_zero {p : Polynomial (ZMod 2)} (hp : Irreducible p)
    {c : ℕ} (hc0 : c ≠ 0) (hc : c < 2 ^ p.natDegree) :
    gfCoeff (AdjoinRoot.root p) c ≠ 0 := by
  have hpdeg : 1 ≤ p.natDegree := by
    by_contra h
    have h0 : p.natDegree = 0 := by omega
    have hunit : IsUnit p := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact (isUnit_iff_ne_zero.mpr (by
        intro hC
        exact hp.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hC, map_zero]))).map
        Polynomial.C
    exact hp.not_isUnit hunit
  rw [← aeval_natToGF2Poly]
  intro hzero
  have hdvd : p ∣ natToGF2Poly c := by
    rwa [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hzero
  have hle : p.natDegree ≤ (natToGF2Poly c).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd (natToGF2Poly_ne_zero hc0)
  exact absurd hle (not_le_of_gt (natToGF2Poly_natDegree_lt hpdeg hc))

/-- Distinct mask indices below `2 ^ p.natDegree` yield distinct coefficients in `AdjoinRoot p`. -/
theorem gfCoeff_adjoinRoot_ne {p : Polynomial (ZMod 2)} (hp : Irreducible p)
    {a b : ℕ} (hab : a ≠ b) (ha : a < 2 ^ p.natDegree) (hb : b < 2 ^ p.natDegree) :
    gfCoeff (AdjoinRoot.root p) a ≠ gfCoeff (AdjoinRoot.root p) b := by
  have : CharP (AdjoinRoot p) 2 := charP_adjoinRoot hp
  intro heq
  have hsum : gfCoeff (AdjoinRoot.root p) (a ^^^ b) = 0 := by
    rw [gfCoeff_xor, heq, CharTwo.add_self_eq_zero]
  have hne : a ^^^ b ≠ 0 := fun h => hab (nat_eq_of_xor_eq_zero h)
  have hlt : a ^^^ b < 2 ^ p.natDegree := Nat.xor_lt_two_pow ha hb
  exact gfCoeff_adjoinRoot_ne_zero hp hne hlt hsum

end MaskArithmetic

/-! ### Canonical `BitString n ≃+ AdjoinRoot p` bridge and concrete `𝔽₃₂` witness -/

section FiniteFieldBridge

/-- Additive group isomorphism between `Bool` (under XOR `+`) and `ZMod 2`. -/
def boolAddEquivZMod2 : Bool ≃+ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_add' a b := by cases a <;> cases b <;> rfl

/-- Canonical additive group equivalence `BitString p.natDegree ≃+ AdjoinRoot p` induced by
`AdjoinRoot.powerBasis` for any irreducible polynomial `p : (ZMod 2)[X]`. -/
noncomputable def bitStringEquivAdjoinRoot {p : Polynomial (ZMod 2)} (hp : Irreducible p) :
    BitString p.natDegree ≃+ AdjoinRoot p :=
  let pb := AdjoinRoot.powerBasis hp.ne_zero
  let eBits : BitString p.natDegree ≃+ (Fin p.natDegree → ZMod 2) :=
    AddEquiv.piCongrRight fun _ => boolAddEquivZMod2
  let hdim : pb.dim = p.natDegree := AdjoinRoot.powerBasis_dim hp.ne_zero
  let eDim : (Fin p.natDegree → ZMod 2) ≃+ (Fin pb.dim → ZMod 2) :=
    { toFun := fun f i => f (finCongr hdim i)
      invFun := fun g i => g (finCongr hdim.symm i)
      left_inv := fun f => by ext i; simp
      right_inv := fun g => by ext i; simp
      map_add' := fun _ _ => rfl }
  eBits.trans (eDim.trans pb.basis.equivFun.toAddEquiv.symm)

/-- The standard degree-5 primitive polynomial `X⁵ + X² + 1 ∈ 𝔽₂[X]` defining `𝔽₃₂`. -/
noncomputable def gf32Poly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1

@[simp] theorem natDegree_gf32Poly : gf32Poly.natDegree = 5 := by
  have h1 : (Polynomial.X ^ 2 + (1 : Polynomial (ZMod 2))).natDegree <
      (Polynomial.X ^ 5 : Polynomial (ZMod 2)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have hle : (Polynomial.X ^ 2 + (1 : Polynomial (ZMod 2))).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    omega
  rw [gf32Poly, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1,
    Polynomial.natDegree_X_pow]

theorem monic_gf32Poly : gf32Poly.Monic := by
  have h1 : (Polynomial.X ^ 2 + (1 : Polynomial (ZMod 2))).natDegree <
      (Polynomial.X ^ 5 : Polynomial (ZMod 2)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have hle : (Polynomial.X ^ 2 + (1 : Polynomial (ZMod 2))).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    omega
  rw [gf32Poly, add_assoc]
  exact (Polynomial.monic_X_pow 5).add_of_left (Polynomial.degree_lt_degree h1)

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-- `X⁵ + X² + 1` is irreducible over `𝔽₂`. -/
theorem irreducible_gf32Poly : Irreducible gf32Poly := by
  have hne0 : gf32Poly ≠ 0 := monic_gf32Poly.ne_zero
  have hnotunit : ¬ IsUnit gf32Poly := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_gf32Poly] at hdeg
    omega
  refine ⟨hnotunit, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h => hne0 (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h => hne0 (by simp [hab, h])
  have hdeg : a.natDegree + b.natDegree = 5 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, natDegree_gf32Poly]
  have no_root : ∀ r : ZMod 2, Polynomial.eval r gf32Poly ≠ 0 := by
    intro r
    rcases zmod2_eq_zero_or_one r with rfl | rfl <;>
      simp only [gf32Poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] <;> decide
  have no_deg1 : ∀ q : Polynomial (ZMod 2), q.natDegree = 1 → ¬ q ∣ gf32Poly := by
    intro q hq hdvd
    have hlc : q.leadingCoeff = 1 := by
      have hne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; simp [h0] at hq)
      rcases zmod2_eq_zero_or_one q.leadingCoeff with h0 | h1
      · exact absurd h0 hne
      · exact h1
    have hq_eq : q = Polynomial.X + Polynomial.C (q.coeff 0) := by
      have hq1 : q.coeff 1 = 1 := by
        rw [← hq]
        exact hlc
      ext i
      rcases i with _ | _ | i
      · simp
      · simp [hq1]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
        have hgt : q.natDegree < i + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    have hroot : Polynomial.eval (q.coeff 0) q = 0 := by
      rw [hq_eq]
      simp [CharTwo.add_self_eq_zero]
    rcases hdvd with ⟨k, hk⟩
    have hval : Polynomial.eval (q.coeff 0) gf32Poly = 0 := by
      rw [hk, Polynomial.eval_mul, hroot, zero_mul]
    exact no_root (q.coeff 0) hval
  have no_deg2 : ∀ q : Polynomial (ZMod 2), q.natDegree = 2 → ¬ q ∣ gf32Poly := by
    intro q hq hdvd
    have hlc : q.leadingCoeff = 1 := by
      have hne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; simp [h0] at hq)
      rcases zmod2_eq_zero_or_one q.leadingCoeff with h0 | h1
      · exact absurd h0 hne
      · exact h1
    have hq_eq : q = Polynomial.X ^ 2 + Polynomial.C (q.coeff 1) * Polynomial.X +
        Polynomial.C (q.coeff 0) := by
      have hq2 : q.coeff 2 = 1 := by
        simpa [← hq] using hlc
      ext i
      rcases i with _ | _ | _ | i
      · simp
      · simp
      · simp [hq2]
      · have hgt : q.natDegree < i + 3 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X_pow]
    rcases hdvd with ⟨k, hk⟩
    have hc0 : q.coeff 0 = 1 := by
      rcases zmod2_eq_zero_or_one (q.coeff 0) with h0 | h1
      · have hroot0 : Polynomial.eval 0 q = 0 := by rw [hq_eq, h0]; simp
        exact absurd (by rw [hk, Polynomial.eval_mul, hroot0, zero_mul]) (no_root 0)
      · exact h1
    have hc1 : q.coeff 1 = 1 := by
      rcases zmod2_eq_zero_or_one (q.coeff 1) with h0 | h1
      · have hroot1 : Polynomial.eval 1 q = 0 := by
          rw [hq_eq, hc0, h0]
          simp [CharTwo.add_self_eq_zero]
        exact absurd (by rw [hk, Polynomial.eval_mul, hroot1, zero_mul]) (no_root 1)
      · exact h1
    have hq_is : q = Polynomial.X ^ 2 + Polynomial.X + 1 := by
      rw [hq_eq, hc0, hc1]; simp
    have hrem : gf32Poly = q * (Polynomial.X ^ 3 + Polynomial.X ^ 2) + 1 := by
      rw [hq_is, gf32Poly]
      calc (Polynomial.X : Polynomial (ZMod 2)) ^ 5 + Polynomial.X ^ 2 + 1
          = (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2) + 1 -
              ((Polynomial.X ^ 4 + Polynomial.X ^ 4) + (Polynomial.X ^ 3 + Polynomial.X ^ 3)) := by
            ring
        _ = (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2) + 1 := by
            simp [CharTwo.add_self_eq_zero]
    have hdiv1 : q ∣ 1 := by
      refine ⟨k - (Polynomial.X ^ 3 + Polynomial.X ^ 2), ?_⟩
      calc (1 : Polynomial (ZMod 2))
          = gf32Poly - q * (Polynomial.X ^ 3 + Polynomial.X ^ 2) := by rw [hrem]; abel
        _ = q * k - q * (Polynomial.X ^ 3 + Polynomial.X ^ 2) := by rw [hk]
        _ = q * (k - (Polynomial.X ^ 3 + Polynomial.X ^ 2)) := by rw [mul_sub]
    have hle : q.natDegree ≤ (1 : Polynomial (ZMod 2)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdiv1 one_ne_zero
    simp [hq] at hle
  by_cases ha0' : a.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha0']
    exact (isUnit_iff_ne_zero.mpr (fun hC => ha0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0', hC, map_zero]))).map Polynomial.C
  · by_cases hb0' : b.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb0']
      exact (isUnit_iff_ne_zero.mpr (fun hC => hb0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0', hC, map_zero]))).map Polynomial.C
    · by_cases ha1 : a.natDegree = 1
      · exact absurd ⟨b, hab⟩ (no_deg1 a ha1)
      · by_cases ha2 : a.natDegree = 2
        · exact absurd ⟨b, hab⟩ (no_deg2 a ha2)
        · by_cases hb1 : b.natDegree = 1
          · exact absurd ⟨a, by rw [mul_comm]; exact hab⟩ (no_deg1 b hb1)
          · have hb2 : b.natDegree = 2 := by omega
            exact absurd ⟨a, by rw [mul_comm]; exact hab⟩ (no_deg2 b hb2)

/-- The canonical `BitString 5 ≃+ AdjoinRoot gf32Poly` additive isomorphism. -/
noncomputable def bitString5EquivGF32 : BitString 5 ≃+ AdjoinRoot gf32Poly :=
  let eCast : BitString 5 ≃+ BitString gf32Poly.natDegree :=
    { toFun := fun f i => f (finCongr natDegree_gf32Poly i)
      invFun := fun g i => g (finCongr natDegree_gf32Poly.symm i)
      left_inv := fun f => by ext i; simp
      right_inv := fun g => by ext i; simp
      map_add' := fun _ _ => rfl }
  eCast.trans (bitStringEquivAdjoinRoot irreducible_gf32Poly)

/-- The Gold APN cubic permutation `x ↦ x^3` on `AdjoinRoot gf32Poly` (bijective because
`3 * 21 = 63 ≡ 1 mod 31`). -/
noncomputable def cubicPermGF32 : Equiv.Perm (AdjoinRoot gf32Poly) where
  toFun x := x ^ 3
  invFun y := y ^ 21
  left_inv x := by
    have : Fact (Irreducible gf32Poly) := ⟨irreducible_gf32Poly⟩
    have : Fintype (AdjoinRoot gf32Poly) :=
      Fintype.ofEquiv (BitString 5) bitString5EquivGF32.toEquiv
    have hcard : Fintype.card (AdjoinRoot gf32Poly) = 32 := by
      rw [← Fintype.card_congr bitString5EquivGF32.toEquiv, BitString.card]
      rfl
    by_cases hx : x = 0
    · subst hx; simp
    · have h31 : x ^ 31 = 1 := by
        have h := FiniteField.pow_card_sub_one_eq_one x hx
        simpa [hcard] using h
      calc (x ^ 3) ^ 21 = x ^ (31 * 2 + 1) := by ring
        _ = (x ^ 31) ^ 2 * x := by rw [pow_add, pow_mul, pow_one]
        _ = x := by rw [h31, one_pow, one_mul]
  right_inv y := by
    have : Fact (Irreducible gf32Poly) := ⟨irreducible_gf32Poly⟩
    have : Fintype (AdjoinRoot gf32Poly) :=
      Fintype.ofEquiv (BitString 5) bitString5EquivGF32.toEquiv
    have hcard : Fintype.card (AdjoinRoot gf32Poly) = 32 := by
      rw [← Fintype.card_congr bitString5EquivGF32.toEquiv, BitString.card]
      rfl
    by_cases hy : y = 0
    · subst hy; simp
    · have h31 : y ^ 31 = 1 := by
        have h := FiniteField.pow_card_sub_one_eq_one y hy
        simpa [hcard] using h
      calc (y ^ 21) ^ 3 = y ^ (31 * 2 + 1) := by ring
        _ = (y ^ 31) ^ 2 * y := by rw [pow_add, pow_mul, pow_one]
        _ = y := by rw [h31, one_pow, one_mul]

/-- The canonical generator `α = AdjoinRoot.root gf32Poly` of `𝔽₃₂ = 𝔽₂[X] / (X⁵ + X² + 1)`. -/
noncomputable abbrev gf32Root : AdjoinRoot gf32Poly :=
  AdjoinRoot.root gf32Poly

/-- Defining polynomial relation `α⁵ + α² + 1 = 0` for `gf32Root` in `𝔽₃₂`. -/
theorem gf32Root_rel : gf32Root ^ 5 + gf32Root ^ 2 + 1 = 0 := by
  have h : AdjoinRoot.mk gf32Poly (X ^ 5 + X ^ 2 + 1) = 0 := AdjoinRoot.mk_self
  simpa [gf32Root, map_add, map_pow, map_one, AdjoinRoot.mk_X] using h

/-- Evaluation of `cubicPermGF32`: `x ↦ x ^ 3`. -/
@[simp] theorem cubicPermGF32_apply (x : AdjoinRoot gf32Poly) : cubicPermGF32 x = x ^ 3 := by
  rfl

end FiniteFieldBridge

/-! ### Offset Two-Round (OTR) Encryption, Decryption, and Tag Generation -/

section OTRStructure

variable {K : Type*} [CommRing K]

/-- Two-round Feistel-style encryption of a non-last plaintext pair `(m₁, m₂)` in OTR with mask `L`
and nonce offset `δ`:
`c₁ = E(L ⊕ m₁) ⊕ m₂`, `c₂ = E(L ⊕ δ ⊕ c₁) ⊕ m₁` (Minematsu 2014; `main.tex` Fig. 1). -/
def otrPairEncrypt (E : K → K) (L δ m₁ m₂ : K) : K × K :=
  let c₁ := E (L + m₁) + m₂
  (c₁, E (L + δ + c₁) + m₁)

/-- Decryption of a non-last ciphertext pair `(c₁, c₂)` in OTR using only the forward cipher `E`:
`m₁ = E(L ⊕ δ ⊕ c₁) ⊕ c₂`, `m₂ = E(L ⊕ m₁) ⊕ c₁` (`main.tex` Eqs. (6)–(7)). -/
def otrPairDecrypt (E : K → K) (L δ c₁ c₂ : K) : K × K :=
  let m₁ := E (L + δ + c₁) + c₂
  (m₁, E (L + m₁) + c₁)

/-- Encryption of the final full-block plaintext pair `(m₁, m₂)` when the block count `d` is even:
`c₂ = E(L ⊕ m₁) ⊕ m₂`, `c₁ = E(L ⊕ δ ⊕ c₂) ⊕ m₁` (`main.tex` Fig. 2, Eq. (16)). -/
def otrLastEvenEncrypt (E : K → K) (L δ m₁ m₂ : K) : K × K :=
  let c₂ := E (L + m₁) + m₂
  (E (L + δ + c₂) + m₁, c₂)

/-- Decryption of the final full-block ciphertext pair `(c₁, c₂)` when `d` is even:
`m₁ = E(L ⊕ δ ⊕ c₂) ⊕ c₁`, `m₂ = E(L ⊕ m₁) ⊕ c₂` (`main.tex` Eq. (16)). -/
def otrLastEvenDecrypt (E : K → K) (L δ c₁ c₂ : K) : K × K :=
  let m₁ := E (L + δ + c₂) + c₁
  (m₁, E (L + m₁) + c₂)

/-- Encryption (and decryption) of the final full plaintext block when `d` is odd (`main.tex`
Eq. (9)): `c = E(L) ⊕ m`. -/
def otrLastOddEncrypt (E : K → K) (L m : K) : K :=
  E L + m

/-- Exact invertibility of non-last OTR pair encryption using only the forward cipher `E`. -/
theorem otrPairDecrypt_otrPairEncrypt [CharP K 2] (E : K → K) (L δ m₁ m₂ : K) :
    let c := otrPairEncrypt E L δ m₁ m₂
    otrPairDecrypt E L δ c.1 c.2 = (m₁, m₂) := by
  dsimp only [otrPairEncrypt, otrPairDecrypt]
  have hm1 : E (L + δ + (E (L + m₁) + m₂)) + (E (L + δ + (E (L + m₁) + m₂)) + m₁) = m₁ := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine Prod.ext hm1 ?_
  rw [hm1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Exact right-invertibility of non-last OTR pair decryption. -/
theorem otrPairEncrypt_otrPairDecrypt [CharP K 2] (E : K → K) (L δ c₁ c₂ : K) :
    let m := otrPairDecrypt E L δ c₁ c₂
    otrPairEncrypt E L δ m.1 m.2 = (c₁, c₂) := by
  dsimp only [otrPairEncrypt, otrPairDecrypt]
  have hc1 : E (L + (E (L + δ + c₁) + c₂)) + (E (L + (E (L + δ + c₁) + c₂)) + c₁) = c₁ := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine Prod.ext hc1 ?_
  rw [hc1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Exact invertibility of final even-length OTR pair encryption. -/
theorem otrLastEvenDecrypt_otrLastEvenEncrypt [CharP K 2] (E : K → K) (L δ m₁ m₂ : K) :
    let c := otrLastEvenEncrypt E L δ m₁ m₂
    otrLastEvenDecrypt E L δ c.1 c.2 = (m₁, m₂) := by
  dsimp only [otrLastEvenEncrypt, otrLastEvenDecrypt]
  have hm1 : E (L + δ + (E (L + m₁) + m₂)) + (E (L + δ + (E (L + m₁) + m₂)) + m₁) = m₁ := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine Prod.ext hm1 ?_
  rw [hm1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Exact right-invertibility of final even-length OTR pair decryption. -/
theorem otrLastEvenEncrypt_otrLastEvenDecrypt [CharP K 2] (E : K → K) (L δ c₁ c₂ : K) :
    let m := otrLastEvenDecrypt E L δ c₁ c₂
    otrLastEvenEncrypt E L δ m.1 m.2 = (c₁, c₂) := by
  dsimp only [otrLastEvenEncrypt, otrLastEvenDecrypt]
  have hc2 : E (L + (E (L + δ + c₂) + c₁)) + (E (L + (E (L + δ + c₂) + c₁)) + c₂) = c₂ := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine Prod.ext ?_ hc2
  rw [hc2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Involution property of odd final-block OTR encryption. -/
theorem otrLastOddEncrypt_involutive [CharP K 2] (E : K → K) (L m : K) :
    otrLastOddEncrypt E L (otrLastOddEncrypt E L m) = m := by
  simp only [otrLastOddEncrypt, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Pair mask `L_p = 2^{p+2} δ` for 0-indexed block pair `p` (so `p = 0` gives `4δ`, `p = 1` gives
`8δ`, `p = 2` gives `16δ`). -/
def otrPairMask (α δ : K) (p : ℕ) : K :=
  α ^ (p + 2) * δ

/-- Final pair mask `L = 2^{⌈d/2⌉ + 1} δ` after processing `d` blocks. -/
def otrFinalL (α δ : K) (d : ℕ) : K :=
  α ^ ((d + 1) / 2 + 1) * δ

/-- Final offset `L* = L ⊕ δ` (`main.tex` line 128). -/
def otrLStar (α δ : K) (d : ℕ) : K :=
  otrFinalL α δ d + δ

/-- OTR tag mask `3 L* ⊕ δ` in `𝔽₂[X] / (p(X))` (`main.tex` Eq. (5) & Eq. (16)). -/
def otrTagMask (α δ : K) (d : ℕ) : K :=
  gfCoeff α 3 * otrLStar α δ d + δ

/-- Full-block OTR encryption of a `d`-block plaintext `M : Fin d → K`. -/
def otrEncrypt (E : K → K) (α δ : K) {d : ℕ} (M : Fin d → K) : Fin d → K :=
  fun j =>
    let L := otrPairMask α δ (j.val / 2)
    if hodd : j.val + 1 = d ∧ d % 2 = 1 then
      otrLastOddEncrypt E L (M j)
    else if heven : j.val / 2 = (d - 1) / 2 ∧ d % 2 = 0 then
      if hp : j.val % 2 = 0 then
        (otrLastEvenEncrypt E L δ (M j) (M ⟨j.val + 1, by have := j.isLt; omega⟩)).1
      else
        (otrLastEvenEncrypt E L δ (M ⟨j.val - 1, by have := j.isLt; omega⟩) (M j)).2
    else
      if hp : j.val % 2 = 0 then
        (otrPairEncrypt E L δ (M j) (M ⟨j.val + 1, by have := j.isLt; omega⟩)).1
      else
        (otrPairEncrypt E L δ (M ⟨j.val - 1, by have := j.isLt; omega⟩) (M j)).2

/-- Full-block OTR decryption of a `d`-block ciphertext `C : Fin d → K`. -/
def otrDecrypt (E : K → K) (α δ : K) {d : ℕ} (C : Fin d → K) : Fin d → K :=
  fun j =>
    let L := otrPairMask α δ (j.val / 2)
    if hodd : j.val + 1 = d ∧ d % 2 = 1 then
      otrLastOddEncrypt E L (C j)
    else if heven : j.val / 2 = (d - 1) / 2 ∧ d % 2 = 0 then
      if hp : j.val % 2 = 0 then
        (otrLastEvenDecrypt E L δ (C j) (C ⟨j.val + 1, by have := j.isLt; omega⟩)).1
      else
        (otrLastEvenDecrypt E L δ (C ⟨j.val - 1, by have := j.isLt; omega⟩) (C j)).2
    else
      if hp : j.val % 2 = 0 then
        (otrPairDecrypt E L δ (C j) (C ⟨j.val + 1, by have := j.isLt; omega⟩)).1
      else
        (otrPairDecrypt E L δ (C ⟨j.val - 1, by have := j.isLt; omega⟩) (C j)).2

/-- Decryption inverts full-block OTR encryption for every `d`-block message `M`. -/
theorem otrDecrypt_otrEncrypt [CharP K 2] (E : K → K) (α δ : K) {d : ℕ} (M : Fin d → K) :
    otrDecrypt E α δ (otrEncrypt E α δ M) = M := by
  funext j
  have hj := j.isLt
  dsimp only [otrDecrypt]
  by_cases hodd : j.val + 1 = d ∧ d % 2 = 1
  · rw [dite_eq_left hodd]
    dsimp only [otrEncrypt]
    rw [dite_eq_left hodd]
    exact otrLastOddEncrypt_involutive E _ _
  · rw [dite_eq_right hodd]
    by_cases heven : j.val / 2 = (d - 1) / 2 ∧ d % 2 = 0
    · rw [dite_eq_left heven]
      by_cases hp : j.val % 2 = 0
      · rw [dite_eq_left hp]
        have h2 : ¬ ((j.val + 1) + 1 = d ∧ d % 2 = 1) := by omega
        have h2e : (j.val + 1) / 2 = (d - 1) / 2 ∧ d % 2 = 0 := by omega
        have h2p : ¬ (j.val + 1) % 2 = 0 := by omega
        have hsub : (⟨j.val + 1 - 1, by omega⟩ : Fin d) = j := by ext; dsimp
        have hL : otrPairMask α δ ((j.val + 1) / 2) = otrPairMask α δ (j.val / 2) := by
          congr 1; omega
        dsimp only [otrEncrypt]
        rw [dite_eq_right hodd, dite_eq_left heven, dite_eq_left hp,
          dite_eq_right h2, dite_eq_left h2e, dite_eq_right h2p, hsub, hL]
        exact congrArg Prod.fst (otrLastEvenDecrypt_otrLastEvenEncrypt E _ δ _ _)
      · rw [dite_eq_right hp]
        have h1 : ¬ (j.val - 1 + 1 = d ∧ d % 2 = 1) := by omega
        have h1e : (j.val - 1) / 2 = (d - 1) / 2 ∧ d % 2 = 0 := by omega
        have h1p : (j.val - 1) % 2 = 0 := by omega
        have hadd : (⟨j.val - 1 + 1, by omega⟩ : Fin d) = j := by ext; dsimp; omega
        have hL : otrPairMask α δ ((j.val - 1) / 2) = otrPairMask α δ (j.val / 2) := by
          congr 1; omega
        dsimp only [otrEncrypt]
        rw [dite_eq_right h1, dite_eq_left h1e, dite_eq_left h1p, hadd, hL,
          dite_eq_right hodd, dite_eq_left heven, dite_eq_right hp]
        exact congrArg Prod.snd (otrLastEvenDecrypt_otrLastEvenEncrypt E _ δ _ _)
    · rw [dite_eq_right heven]
      by_cases hp : j.val % 2 = 0
      · rw [dite_eq_left hp]
        have h2 : ¬ (j.val + 1 + 1 = d ∧ d % 2 = 1) := by omega
        have h2e : ¬ ((j.val + 1) / 2 = (d - 1) / 2 ∧ d % 2 = 0) := by omega
        have h2p : ¬ (j.val + 1) % 2 = 0 := by omega
        have hsub : (⟨j.val + 1 - 1, by omega⟩ : Fin d) = j := by ext; dsimp
        have hL : otrPairMask α δ ((j.val + 1) / 2) = otrPairMask α δ (j.val / 2) := by
          congr 1; omega
        dsimp only [otrEncrypt]
        rw [dite_eq_right hodd, dite_eq_right heven, dite_eq_left hp,
          dite_eq_right h2, dite_eq_right h2e, dite_eq_right h2p, hsub, hL]
        exact congrArg Prod.fst (otrPairDecrypt_otrPairEncrypt E _ δ _ _)
      · rw [dite_eq_right hp]
        have h1 : ¬ (j.val - 1 + 1 = d ∧ d % 2 = 1) := by omega
        have h1e : ¬ ((j.val - 1) / 2 = (d - 1) / 2 ∧ d % 2 = 0) := by omega
        have h1p : (j.val - 1) % 2 = 0 := by omega
        have hadd : (⟨j.val - 1 + 1, by omega⟩ : Fin d) = j := by ext; dsimp; omega
        have hL : otrPairMask α δ ((j.val - 1) / 2) = otrPairMask α δ (j.val / 2) := by
          congr 1; omega
        dsimp only [otrEncrypt]
        rw [dite_eq_right h1, dite_eq_right h1e, dite_eq_left h1p, hadd, hL,
          dite_eq_right hodd, dite_eq_right heven, dite_eq_right hp]
        exact congrArg Prod.snd (otrPairDecrypt_otrPairEncrypt E _ δ _ _)

/-- OTR plaintext checksum `Σ = M[2] ⊕ M[4] ⊕ ⋯ ⊕ M[d]` (0-indexed: all odd indices plus the
final block when `d` is odd; `main.tex` Eq. (5) & Eq. (17)). -/
def otrChecksum {d : ℕ} (M : Fin d → K) : K :=
  ∑ j : Fin d with j.val % 2 = 1 ∨ j.val + 1 = d, M j

/-- Encryption tag `TE = E(3 L* ⊕ δ ⊕ Σ)` of OTR (`main.tex` Eq. (5)). -/
def otrTag (E : K → K) (α δ : K) {d : ℕ} (M : Fin d → K) : K :=
  E (otrTagMask α δ d + otrChecksum M)

/-- OTR encryption tag viewed as a function of the ciphertext `C` (empty associated data). -/
def otrTagFromCipher (E : K → K) (α δ : K) {d : ℕ} (C : Fin d → K) : K :=
  otrTag E α δ (otrDecrypt E α δ C)

/-- Full OTR authentication tag `Tag_OTR = TE ⊕ TA` (`main.tex` Section 2.1, line 81). -/
def otrAuthTag (TE TA : K) : K :=
  TE + TA

/-- When associated data `A` is empty (`TA = 0`), `Tag_OTR = TE` (`main.tex` line 81). -/
@[simp] theorem otrAuthTag_empty_ad (TE : K) : otrAuthTag TE 0 = TE :=
  add_zero TE

/-- Computing the tag from the ciphertext of `M` yields the encryption tag of `M`. -/
theorem otrTagFromCipher_otrEncrypt [CharP K 2] (E : K → K) (α δ : K) {d : ℕ} (M : Fin d → K) :
    otrTagFromCipher E α δ (otrEncrypt E α δ M) = otrTag E α δ M := by
  simp only [otrTagFromCipher, otrDecrypt_otrEncrypt]

/-- When two ciphertexts `C₁, C₂ : Fin d → K` agree on all blocks `j ≥ 4`, their OTR decryptions
agree on every block index `j ≥ 4`. -/
theorem otrDecrypt_eq_of_ge_four (E : K → K) (α δ : K) {d : ℕ}
    {C₁ C₂ : Fin d → K} (hge : ∀ j : Fin d, 4 ≤ j.val → C₁ j = C₂ j)
    {j : Fin d} (hj : 4 ≤ j.val) :
    otrDecrypt E α δ C₁ j = otrDecrypt E α δ C₂ j := by
  have hjlt := j.isLt
  dsimp only [otrDecrypt]
  by_cases hodd : j.val + 1 = d ∧ d % 2 = 1
  · rw [dite_eq_left hodd, dite_eq_left hodd, hge j hj]
  · rw [dite_eq_right hodd, dite_eq_right hodd]
    by_cases heven : j.val / 2 = (d - 1) / 2 ∧ d % 2 = 0
    · rw [dite_eq_left heven, dite_eq_left heven]
      by_cases hp : j.val % 2 = 0
      · rw [dite_eq_left hp, dite_eq_left hp, hge j hj, hge ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
      · rw [dite_eq_right hp, dite_eq_right hp, hge ⟨j.val - 1, by omega⟩ (by dsimp; omega),
          hge j hj]
    · rw [dite_eq_right heven, dite_eq_right heven]
      by_cases hp : j.val % 2 = 0
      · rw [dite_eq_left hp, dite_eq_left hp, hge j hj, hge ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
      · rw [dite_eq_right hp, dite_eq_right hp, hge ⟨j.val - 1, by omega⟩ (by dsimp; omega),
          hge j hj]

/-- For `d > 4`, if two ciphertexts `C₁, C₂` agree on blocks `j ≥ 4` and produce the same sum of
decrypted blocks `M[2] ⊕ M[4]`, then their OTR tags are identical (`main.tex` Eq. (8)). -/
theorem otrTagFromCipher_eq_of_pair12_sum (E : K → K) (α δ : K) {d : ℕ} (hd : 4 < d)
    {C₁ C₂ : Fin d → K} (hge : ∀ j : Fin d, 4 ≤ j.val → C₁ j = C₂ j)
    (h12 : otrDecrypt E α δ C₁ ⟨1, by omega⟩ + otrDecrypt E α δ C₁ ⟨3, by omega⟩ =
      otrDecrypt E α δ C₂ ⟨1, by omega⟩ + otrDecrypt E α δ C₂ ⟨3, by omega⟩) :
    otrTagFromCipher E α δ C₁ = otrTagFromCipher E α δ C₂ := by
  unfold otrTagFromCipher otrTag
  congr 1
  congr 1
  unfold otrChecksum
  set S : Finset (Fin d) := Finset.univ.filter fun j : Fin d => j.val % 2 = 1 ∨ j.val + 1 = d
  have h1S : (⟨1, by omega⟩ : Fin d) ∈ S := by simp [S]
  have h3S : (⟨3, by omega⟩ : Fin d) ∈ S := by simp [S]
  have h13 : (⟨1, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := by intro h; simp at h
  have hsplit : ∀ M : Fin d → K,
      ∑ j ∈ S, M j = (M ⟨1, by omega⟩ + M ⟨3, by omega⟩) +
        ∑ j ∈ (S.erase ⟨1, by omega⟩).erase ⟨3, by omega⟩, M j := by
    intro M
    have h3in : (⟨3, by omega⟩ : Fin d) ∈ S.erase ⟨1, by omega⟩ :=
      Finset.mem_erase.mpr ⟨h13.symm, h3S⟩
    rw [← Finset.add_sum_erase S M h1S, ← Finset.add_sum_erase (S.erase ⟨1, by omega⟩) M h3in,
      add_assoc]
  rw [hsplit, hsplit, h12]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj3 : j ≠ ⟨3, by omega⟩ := (Finset.mem_erase.mp hj).1
  have hj1 : j ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  have hjS : j.val % 2 = 1 ∨ j.val + 1 = d :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).2
  have hjge : 4 ≤ j.val := by
    have hne1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
    have hne3 : j.val ≠ 3 := fun h => hj3 (Fin.ext h)
    omega
  exact otrDecrypt_eq_of_ge_four E α δ hge hjge

/-! ### Explicit OTR tag mask and decryption formulas (Eqs. (6)–(9), (16)) -/

/-- Exact OTR tag mask for `d = 2`: `3 L* ⊕ δ = 14 δ` in `𝔽₂[X] / (p(X))`. -/
theorem otrTagMask_two [CharP K 2] (α δ : K) :
    otrTagMask α δ 2 = gfMask α 14 δ := by
  simp only [otrTagMask, otrLStar, otrFinalL, gfMask, gfCoeff_three, gfCoeff_fourteen]
  calc (1 + α) * (α ^ ((2 + 1) / 2 + 1) * δ + δ) + δ
      = (α + α ^ 2 + α ^ 3) * δ + (δ + δ) := by ring
    _ = (α + α ^ 2 + α ^ 3) * δ := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- Exact OTR tag mask for `d = 4`: `3 L* ⊕ δ = 26 δ` (`main.tex` Eq. (16) & Eq. (19)). -/
theorem otrTagMask_four [CharP K 2] (α δ : K) :
    otrTagMask α δ 4 = gfMask α 26 δ := by
  simp only [otrTagMask, otrLStar, otrFinalL, gfMask, gfCoeff_three, gfCoeff_twenty_six]
  calc (1 + α) * (α ^ ((4 + 1) / 2 + 1) * δ + δ) + δ
      = (α + α ^ 3 + α ^ 4) * δ + (δ + δ) := by ring
    _ = (α + α ^ 3 + α ^ 4) * δ := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- Equation (6) of `arXiv:2310.02924`: for `d > 4`,
`M[2] = E(4δ ⊕ E(5δ ⊕ C[1]) ⊕ C[2]) ⊕ C[1]`. -/
theorem otrDecrypt_block2_gt4 (E : K → K) (α δ : K) {d : ℕ} (hd : 4 < d)
    (C : Fin d → K) :
    otrDecrypt E α δ C ⟨1, by omega⟩ =
      E (gfMask α 4 δ + E (gfMask α 5 δ + C ⟨0, by omega⟩) + C ⟨1, by omega⟩) +
        C ⟨0, by omega⟩ := by
  dsimp only [otrDecrypt, otrPairDecrypt, otrPairMask]
  have h1 : ¬ (1 + 1 = d ∧ d % 2 = 1) := by omega
  have h2 : ¬ (1 / 2 = (d - 1) / 2 ∧ d % 2 = 0) := by omega
  have h3 : ¬ (1 % 2 = 0) := by omega
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
  have hm4 : α ^ (1 / 2 + 2) * δ = gfMask α 4 δ := by
    simp [gfMask, gfCoeff_four]
  have hm5 : α ^ (1 / 2 + 2) * δ + δ = gfMask α 5 δ := by
    simp [gfMask, gfCoeff_five, add_mul, add_comm]
  rw [hm5, hm4, add_assoc]

/-- Equation (7) of `arXiv:2310.02924`: for `d > 4`,
`M[4] = E(8δ ⊕ E(9δ ⊕ C[3]) ⊕ C[4]) ⊕ C[3]`. -/
theorem otrDecrypt_block4_gt4 (E : K → K) (α δ : K) {d : ℕ} (hd : 4 < d)
    (C : Fin d → K) :
    otrDecrypt E α δ C ⟨3, by omega⟩ =
      E (gfMask α 8 δ + E (gfMask α 9 δ + C ⟨2, by omega⟩) + C ⟨3, by omega⟩) +
        C ⟨2, by omega⟩ := by
  dsimp only [otrDecrypt, otrPairDecrypt, otrPairMask]
  have h1 : ¬ (3 + 1 = d ∧ d % 2 = 1) := by omega
  have h2 : ¬ (3 / 2 = (d - 1) / 2 ∧ d % 2 = 0) := by omega
  have h3 : ¬ (3 % 2 = 0) := by omega
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
  have hm8 : α ^ (3 / 2 + 2) * δ = gfMask α 8 δ := by
    simp [gfMask, gfCoeff_eight]
  have hm9 : α ^ (3 / 2 + 2) * δ + δ = gfMask α 9 δ := by
    simp [gfMask, gfCoeff_nine, add_mul, add_comm]
  rw [hm9, hm8, add_assoc]

/-- Decryption of the fifth block when `d = 5`: `M[5] = E(16δ) ⊕ C[5]` (`main.tex` Eq. (9)). -/
theorem otrDecrypt_block5_five (E : K → K) (α δ : K) (C : Fin 5 → K) :
    otrDecrypt E α δ C ⟨4, by omega⟩ = E (gfMask α 16 δ) + C ⟨4, by omega⟩ := by
  dsimp only [otrDecrypt, otrLastOddEncrypt, otrPairMask]
  have h1 : 4 + 1 = 5 ∧ 5 % 2 = 1 := by omega
  rw [dite_eq_left h1]
  simp [gfMask, gfCoeff_sixteen]

/-- Equation (9) of `arXiv:2310.02924`: explicit OTR tag formula for `d = 5` in terms of
`C[1], ..., C[5]`. -/
theorem otrTagFromCipher_five (E : K → K) (α δ : K) (C : Fin 5 → K) :
    otrTagFromCipher E α δ C =
      E (otrTagMask α δ 5 +
        (E (gfMask α 4 δ + E (gfMask α 5 δ + C 0) + C 1) + C 0) +
        (E (gfMask α 8 δ + E (gfMask α 9 δ + C 2) + C 3) + C 2) +
        (E (gfMask α 16 δ) + C 4)) := by
  dsimp only [otrTagFromCipher, otrTag, otrChecksum]
  have hsum : ∑ j : Fin 5 with j.val % 2 = 1 ∨ j.val + 1 = 5, otrDecrypt E α δ C j =
      otrDecrypt E α δ C ⟨1, by omega⟩ + otrDecrypt E α δ C ⟨3, by omega⟩ +
        otrDecrypt E α δ C ⟨4, by omega⟩ := by
    have hfilt : (Finset.univ.filter fun j : Fin 5 => j.val % 2 = 1 ∨ j.val + 1 = 5) =
        {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by decide
    rw [hfilt]
    simp [add_assoc]
  rw [hsum, otrDecrypt_block2_gt4 E α δ (by omega) C, otrDecrypt_block4_gt4 E α δ (by omega) C,
    otrDecrypt_block5_five E α δ C]
  have h0 : (⟨0, by omega⟩ : Fin 5) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 5) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 5) = 2 := rfl
  have h3 : (⟨3, by omega⟩ : Fin 5) = 3 := rfl
  have h4 : (⟨4, by omega⟩ : Fin 5) = 4 := rfl
  simp only [h0, h1, h2, h3, h4]
  congr 1
  ring

/-- Equation (16) of `arXiv:2310.02924`: explicit OTR tag formula for `d = 4` in terms of
`C[1], C[2], C[3], C[4]` (note the swapped positions of `C[3]` and `C[4]` in the second pair and the
tag mask `26δ`). -/
theorem otrTagFromCipher_four [CharP K 2] (E : K → K) (α δ : K) (C : Fin 4 → K) :
    otrTagFromCipher E α δ C =
      E (gfMask α 26 δ +
        (E (gfMask α 4 δ + E (gfMask α 5 δ + C 0) + C 1) + C 0) +
        (E (gfMask α 8 δ + E (gfMask α 9 δ + C 3) + C 2) + C 3)) := by
  dsimp only [otrTagFromCipher, otrTag, otrChecksum]
  rw [otrTagMask_four]
  have hsum : ∑ j : Fin 4 with j.val % 2 = 1 ∨ j.val + 1 = 4, otrDecrypt E α δ C j =
      otrDecrypt E α δ C 1 + otrDecrypt E α δ C 3 := by
    have hfilt : (Finset.univ.filter fun j : Fin 4 => j.val % 2 = 1 ∨ j.val + 1 = 4) =
        {1, 3} := by decide
    rw [hfilt]
    simp
  have hm2 : otrDecrypt E α δ C 1 =
      E (gfMask α 4 δ + E (gfMask α 5 δ + C 0) + C 1) + C 0 := by
    dsimp only [otrDecrypt, otrPairDecrypt, otrPairMask]
    have h1 : ¬ ((1 : Fin 4).val + 1 = 4 ∧ 4 % 2 = 1) := by decide
    have h2 : ¬ ((1 : Fin 4).val / 2 = (4 - 1) / 2 ∧ 4 % 2 = 0) := by decide
    have h3 : ¬ ((1 : Fin 4).val % 2 = 0) := by decide
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
    have hm4 : α ^ ((1 : Fin 4).val / 2 + 2) * δ = gfMask α 4 δ := by
      simp [gfMask, gfCoeff_four]
    have hm5 : α ^ ((1 : Fin 4).val / 2 + 2) * δ + δ = gfMask α 5 δ := by
      simp [gfMask, gfCoeff_five, add_mul, add_comm]
    rw [hm5, hm4, add_assoc]
    rfl
  have hm4 : otrDecrypt E α δ C 3 =
      E (gfMask α 8 δ + E (gfMask α 9 δ + C 3) + C 2) + C 3 := by
    dsimp only [otrDecrypt, otrLastEvenDecrypt, otrPairMask]
    have h1 : ¬ ((3 : Fin 4).val + 1 = 4 ∧ 4 % 2 = 1) := by decide
    have h2 : (3 : Fin 4).val / 2 = (4 - 1) / 2 ∧ 4 % 2 = 0 := by decide
    have h3 : ¬ ((3 : Fin 4).val % 2 = 0) := by decide
    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h3]
    have hm8 : α ^ ((3 : Fin 4).val / 2 + 2) * δ = gfMask α 8 δ := by
      simp [gfMask, gfCoeff_eight]
    have hm9 : α ^ ((3 : Fin 4).val / 2 + 2) * δ + δ = gfMask α 9 δ := by
      simp [gfMask, gfCoeff_nine, add_mul, add_comm]
    rw [hm9, hm8, add_assoc]
    rfl
  rw [hsum, hm2, hm4]
  congr 1
  abel

/-! ### Prøst-OTR-Even-Mansour (Section 4) -/

/-- Prøst-OTR-Even-Mansour encryption: OTR instantiated with the Even–Mansour block cipher
`Cslib.Crypto.EvenMansour.evenMansourEncrypt P k₁ k₂`. -/
def prostOTREncrypt (P : K → K) (k₁ k₂ α L : K) {d : ℕ} (M : Fin d → K) : Fin d → K :=
  otrEncrypt (evenMansourEncrypt P k₁ k₂) α L M

/-- Prøst-OTR-Even-Mansour tag generation `TE = k₂ ⊕ P(Σ ⊕ mask(d, L) ⊕ k₁)` (`main.tex`
Section 4, Eq. (17)). -/
def prostOTRTag (P : K → K) (k₁ k₂ α L : K) {d : ℕ} (M : Fin d → K) : K :=
  otrTag (evenMansourEncrypt P k₁ k₂) α L M

/-- Verification consistency of Prøst-OTR-Even-Mansour: `otrTagFromCipher` recovers `prostOTRTag`
on `prostOTREncrypt`. -/
theorem otrTagFromCipher_prostOTREncrypt [CharP K 2] (P : K → K) (k₁ k₂ α L : K)
    {d : ℕ} (M : Fin d → K) :
    otrTagFromCipher (evenMansourEncrypt P k₁ k₂) α L (prostOTREncrypt P k₁ k₂ α L M) =
      prostOTRTag P k₁ k₂ α L M :=
  otrTagFromCipher_otrEncrypt (evenMansourEncrypt P k₁ k₂) α L M

/-- Closed-form tag equation for Prøst-OTR-Even-Mansour (`main.tex` Eq. (17)). -/
theorem prostOTRTag_eq (P : K → K) (k₁ k₂ α L : K) {d : ℕ} (M : Fin d → K) :
    prostOTRTag P k₁ k₂ α L M = k₂ + P (otrChecksum M + otrTagMask α L d + k₁) := by
  simp only [prostOTRTag, otrTag, evenMansourEncrypt]
  rw [add_comm (otrTagMask α L d) (otrChecksum M), add_comm (P _) k₂]

/-- Checksum for `d = 2` is `M[2]`. -/
theorem otrChecksum_two (M : Fin 2 → K) : otrChecksum M = M 1 := by
  dsimp only [otrChecksum]
  have hfilt : (Finset.univ.filter fun j : Fin 2 => j.val % 2 = 1 ∨ j.val + 1 = 2) = {1} := by
    decide
  rw [hfilt, Finset.sum_singleton]

/-- Checksum for `d = 4` is `M[2] ⊕ M[4]`. -/
theorem otrChecksum_four (M : Fin 4 → K) : otrChecksum M = M 1 + M 3 := by
  dsimp only [otrChecksum]
  have hfilt : (Finset.univ.filter fun j : Fin 4 => j.val % 2 = 1 ∨ j.val + 1 = 4) = {1, 3} := by
    decide
  rw [hfilt]
  simp

/-- Prøst-OTR-Even-Mansour tag for `d = 4` equals `k₂ ⊕ P(M[2] ⊕ M[4] ⊕ 26 L ⊕ k₁)` (`main.tex`
Eq. (19)). -/
theorem prostOTRTag_four [CharP K 2] (P : K → K) (k₁ k₂ α L : K) (M : Fin 4 → K) :
    prostOTRTag P k₁ k₂ α L M = k₂ + P (M 1 + M 3 + gfMask α 26 L + k₁) := by
  rw [prostOTRTag_eq, otrChecksum_four, otrTagMask_four]

/-- Prøst-OTR-Even-Mansour tag for `d = 2` under the GF(2ⁿ) OTR tag mask `3 L* ⊕ L = 14 L`
(compare `main.tex` Eq. (18), which writes `16 L` by evaluating `3(4+1)+1` in `ℤ`). -/
theorem prostOTRTag_two [CharP K 2] (P : K → K) (k₁ k₂ α L : K) (M : Fin 2 → K) :
    prostOTRTag P k₁ k₂ α L M = k₂ + P (M 1 + gfMask α 14 L + k₁) := by
  rw [prostOTRTag_eq, otrChecksum_two, otrTagMask_two]

end OTRStructure

end Papers.arxiv_2310_02924
