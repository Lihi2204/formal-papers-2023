module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00753.BinaryPolyCert
public import Papers.arxiv_2301_00753.NearlySelfOrthogonalParameter

import Papers.arxiv_2301_00753.BinaryTableCert

/-!
# Cyclic-Projection Minimum-Weight Certificates for Binary Additive Cyclic Codes

Executable RREF and cyclic-projection low-weight certificates (`checkWeight2Bound`,
`checkDualBasisMem`, `checkSumBasisMem`) together with soundness proofs
`extendedMinDist_dual_ge_of_bool_cert` and `extendedMinDist_sum_ge_of_bool_cert` bounding
`extendedMinDist (C^{⊥_s})` and `extendedMinDist (C^{⊥_s} ⊔ C)`.
-/

public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

section MinDistCert

/-- Binary popcount of the low `k` bits of `u`. -/
@[expose] def wtBelow : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, u, acc => wtBelow k (u >>> 1) (acc + (u &&& 1))

private theorem wtBelow_acc (k u acc : ℕ) :
    wtBelow k u acc = acc + wtBelow k u 0 := by
  induction k generalizing u acc with
  | zero => simp [wtBelow]
  | succ k ih =>
    rw [wtBelow, wtBelow, ih (u >>> 1) (acc + (u &&& 1)), ih (u >>> 1) (0 + (u &&& 1))]
    omega

private theorem wtBelow_step (k u acc : ℕ) :
    wtBelow (k + 1) u acc = wtBelow k (u >>> 1) acc + (u &&& 1) := by
  rw [wtBelow, wtBelow_acc k (u >>> 1) (acc + (u &&& 1)), wtBelow_acc k (u >>> 1) acc]
  omega

private theorem wtBelow_eq_card (n u : ℕ) :
    wtBelow n u 0 = (Finset.univ.filter fun i : Fin n ↦ u.testBit i.1).card := by
  induction n generalizing u with
  | zero => simp [wtBelow]
  | succ n ih =>
    rw [wtBelow_step, ih (u >>> 1)]
    have hsucc : ∀ i : Fin n, u.testBit (i.1 + 1) = (u >>> 1).testBit i.1 := by
      intro i
      rw [Nat.testBit_shiftRight]
      congr 1
      omega
    have hsplit : (Finset.univ.filter fun i : Fin (n + 1) ↦ u.testBit i.1).card =
        (if u.testBit 0 then 1 else 0) +
          (Finset.univ.filter fun i : Fin n ↦ (u >>> 1).testBit i.1).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      simp [hsucc]
    have hbit : (u &&& 1) = if u.testBit 0 then 1 else 0 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one u with hm | hm <;>
        simp [Nat.and_one_is_mod, hm]
    rw [hsplit, hbit, add_comm]

/-- Coordinate bit `pb` (`pb < n` for coord 0, `n ≤ pb < 2 * n` for coord 1) of `(lo, hi)`. -/
@[expose] def pivBitBool (n pb : ℕ) (lh : ℕ × ℕ) : Bool :=
  if pb < n then lh.1.testBit pb else lh.2.testBit (pb - n)

/-- RREF pivot check for basis list `pivs : List (ℕ × ℕ × ℕ)`:
each `(pb, lo, hi)` has `pb < 2 * n`, `lo < 2 ^ n`, `hi < 2 ^ n`, and `pivBitBool` equals
the identity matrix on the pivot coordinates. -/
@[expose] def checkRrefBasis (n dimV : ℕ) (pivs : List (ℕ × ℕ × ℕ)) : Bool :=
  (pivs.length == dimV) &&
  (pivs.all fun t ↦ (t.1 < 2 * n) && (t.2.1 < 1 <<< n) && (t.2.2 < 1 <<< n)) &&
  (List.range pivs.length).all fun i ↦
    (List.range pivs.length).all fun j ↦
      match pivs[i]?, pivs[j]? with
      | some ti, some tj => pivBitBool n ti.1 tj.2 == (i == j)
      | _, _ => false

/-- Check every basis vector `(lo, hi)` belongs to `symplecticDual` of `C`. -/
@[expose] def checkDualBasisMem (n : ℕ) (gExps kExps hExps : List ℕ)
    (pivs : List (ℕ × ℕ × ℕ)) : Bool :=
  if n == 0 then false else
  let xn := expsToNat [0, n]
  let g := expsToNat gExps
  let k := expsToNat kExps
  let h := expsToNat hExps
  let gi := polyInvNat n g
  let ki := polyInvNat n k
  let hi_inv := polyInvNat n h
  pivs.all fun (_, lo, hi) ↦
    checkZeroMod xn (polyMulNat hi gi ^^^ polyMulNat lo ki) &&
    checkZeroMod xn (polyMulNat lo hi_inv)

/-- Check every `(pb, lo, hi, aMask)` belongs to `symplecticDual ⊔ C` (`hExps = []`). -/
@[expose] def checkSumBasisMem (n : ℕ) (gExps kExps hExps : List ℕ)
    (sumCert : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  if n == 0 then false else
  let xn := expsToNat [0, n]
  let g := expsToNat gExps
  let k := expsToNat kExps
  let gi := polyInvNat n g
  let ki := polyInvNat n k
  hExps.isEmpty &&
  sumCert.all fun (_, lo, hi, aMask) ↦
    let dLo := lo ^^^ polyMulNat aMask g
    let dHi := hi ^^^ polyMulNat aMask k
    checkZeroMod xn (polyMulNat dHi gi ^^^ polyMulNat dLo ki)

/-- Check all bitmasked XOR combinations of `ker` starting from `(lo, hi)` vanish or have
`F4`-weight `≥ D`. -/
@[expose] def checkKerList (n D : ℕ) : Nat → Nat → List (Nat × Nat) → Bool
  | lo, hi, [] => (lo == 0 && hi == 0) || D <= wtBelow n (lo ||| hi) 0
  | lo, hi, (klo, khi) :: ks =>
    checkKerList n D lo hi ks && checkKerList n D (lo ^^^ klo) (hi ^^^ khi) ks

/-- Check all combinations with `(lo1, hi1)` plus at most one front block `(a0, b0), (a1, b1)`
and arbitrary kernel combination. -/
@[expose] def checkWith2 (n D : ℕ) (ker : List (Nat × Nat)) (lo1 hi1 : Nat) :
    List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], _ => checkKerList n D lo1 hi1 ker
  | _, [] => true
  | (a0, b0) :: r0, (a1, b1) :: r1 =>
    checkKerList n D (lo1 ^^^ a0) (hi1 ^^^ b0) ker &&
    checkKerList n D (lo1 ^^^ a1) (hi1 ^^^ b1) ker &&
    checkKerList n D (lo1 ^^^ a0 ^^^ a1) (hi1 ^^^ b0 ^^^ b1) ker &&
    checkWith2 n D ker lo1 hi1 r0 r1

/-- Check all nonzero combinations of at most two front blocks plus arbitrary kernel vectors have
`F4`-weight `≥ D`. -/
@[expose] def checkAllPairs (n D : ℕ) (ker : List (Nat × Nat)) :
    List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], _ => checkKerList n D 0 0 ker
  | _, [] => true
  | (a0, b0) :: r0, (a1, b1) :: r1 =>
    checkWith2 n D ker a0 b0 r0 r1 &&
    checkWith2 n D ker a1 b1 r0 r1 &&
    checkWith2 n D ker (a0 ^^^ a1) (b0 ^^^ b1) r0 r1 &&
    checkAllPairs n D ker r0 r1

/-- Look up the basis pair `(lo, hi)` at pivot coordinate `target`. -/
@[expose] def findPivPair : List (ℕ × ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | (pb, lo, hi) :: rest, target => if pb == target then (lo, hi) else findPivPair rest target

/-- Check every nonzero vector in `span pivs` with `F4`-weight `≤ 2` on `[0..m-1]` has total
`F4`-weight `≥ D`, and `m * (D - 1) < n * 3` for cyclic pigeonhole. -/
@[expose] def checkWeight2Bound (n dimV D m : ℕ) (pivs : List (ℕ × ℕ × ℕ)) : Bool :=
  (n != 0) && (0 < m) && (m <= n) && (m * (D - 1) < n * 3) &&
  checkRrefBasis n dimV pivs &&
  let f0 := (List.range m).map fun p ↦ findPivPair pivs p
  let f1 := (List.range m).map fun p ↦ findPivPair pivs (n + p)
  let ker := (pivs.filter fun t ↦ !(t.1 < m || (n <= t.1 && t.1 < n + m))).map
    fun t ↦ (t.2.1, t.2.2)
  checkAllPairs n D ker f0 f1

private def xorMask : ℕ → ℕ × ℕ → List (ℕ × ℕ) → ℕ × ℕ
  | _, acc, [] => acc
  | km, acc, p :: ps =>
    xorMask (km >>> 1) (if km.testBit 0 then (acc.1 ^^^ p.1, acc.2 ^^^ p.2) else acc) ps

private theorem xorMask_xor_init (km : ℕ) (xs : List (ℕ × ℕ)) (init₀ init₁ : ℕ × ℕ) :
    xorMask km (init₀.1 ^^^ init₁.1, init₀.2 ^^^ init₁.2) xs =
      let r := xorMask km init₁ xs
      (init₀.1 ^^^ r.1, init₀.2 ^^^ r.2) := by
  induction xs generalizing km init₁ with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [xorMask]
    by_cases hb : km.testBit 0 = true
    · simp only [hb, ↓reduceIte, Nat.xor_assoc]
      exact ih (km >>> 1) (init₁.1 ^^^ x.1, init₁.2 ^^^ x.2)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih (km >>> 1) init₁

/-- Decode `(lo, hi) : ℕ × ℕ` into a codeword `Fin n → F`. -/
private noncomputable def vecOfPair (F : Type*) [Field F] [Algebra (ZMod 2) F] (ω : F)
    (n : ℕ) (lh : ℕ × ℕ) : Fin n → F :=
  fun i ↦
    algebraMap (ZMod 2) F (boolToZMod2 (lh.1.testBit i.1)) +
      algebraMap (ZMod 2) F (boolToZMod2 (lh.2.testBit i.1)) * ω

private theorem coord_vecOfPair {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (lh : ℕ × ℕ) (i : Fin n) :
    coordZero 2 F ω (vecOfPair F ω n lh i) = boolToZMod2 (lh.1.testBit i.1) ∧
      coordOne 2 F ω (vecOfPair F ω n lh i) = boolToZMod2 (lh.2.testBit i.1) := by
  have h1 := eq_coordZero_add_coordOne_mul (p := 2) (ω := ω) (vecOfPair F ω n lh i)
  have hdiff : algebraMap (ZMod 2) F
        (coordZero 2 F ω (vecOfPair F ω n lh i) - boolToZMod2 (lh.1.testBit i.1)) +
      algebraMap (ZMod 2) F
        (coordOne 2 F ω (vecOfPair F ω n lh i) - boolToZMod2 (lh.2.testBit i.1)) * ω = 0 := by
    simp only [map_sub, vecOfPair] at h1 ⊢
    linear_combination -h1
  have h01 := Fintype.linearIndependent_iff.mp
    (QuadraticBasis.linearIndependent_one_ω (p := 2) (F := F) (ω := ω))
    ![coordZero 2 F ω (vecOfPair F ω n lh i) - boolToZMod2 (lh.1.testBit i.1),
      coordOne 2 F ω (vecOfPair F ω n lh i) - boolToZMod2 (lh.2.testBit i.1)]
    (by
      rw [Fin.sum_univ_two]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] using
        hdiff)
  exact ⟨sub_eq_zero.mp (h01 0), sub_eq_zero.mp (h01 1)⟩

private theorem coordZero_vecOfPair {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (lh : ℕ × ℕ) (i : Fin n) :
    coordZero 2 F ω (vecOfPair F ω n lh i) = boolToZMod2 (lh.1.testBit i.1) :=
  (coord_vecOfPair lh i).1

private theorem coordOne_vecOfPair {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (lh : ℕ × ℕ) (i : Fin n) :
    coordOne 2 F ω (vecOfPair F ω n lh i) = boolToZMod2 (lh.2.testBit i.1) :=
  (coord_vecOfPair lh i).2

private theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a != b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private theorem vecOfPair_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] (ω : F) (n : ℕ) :
    vecOfPair F ω n (0, 0) = 0 := by
  ext i
  simp [vecOfPair]

private theorem vecOfPair_xor {F : Type*} [Field F] [Algebra (ZMod 2) F] (ω : F) (n : ℕ)
    (a₁ b₁ a₂ b₂ : ℕ) :
    vecOfPair F ω n (a₁ ^^^ a₂, b₁ ^^^ b₂) =
      vecOfPair F ω n (a₁, b₁) + vecOfPair F ω n (a₂, b₂) := by
  ext i
  simp only [vecOfPair, Nat.testBit_xor, boolToZMod2_xor, map_add, Pi.add_apply]
  ring

private theorem hammingNorm_vecOfPair {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] (n : ℕ) (lh : ℕ × ℕ) :
    by classical exact hammingNorm (vecOfPair F ω n lh) = wtBelow n (lh.1 ||| lh.2) 0 := by
  classical
  rw [wtBelow_eq_card]
  have hcard : hammingNorm (vecOfPair F ω n lh) =
      (Finset.univ.filter fun i : Fin n ↦ vecOfPair F ω n lh i ≠ 0).card := rfl
  rw [hcard]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · intro hne
    by_contra hboth
    rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at hboth
    apply hne
    simp [vecOfPair, hboth.1, hboth.2]
  · rintro (h1 | h2) hz
    · have hc := coordZero_vecOfPair (F := F) (ω := ω) lh i
      rw [hz, map_zero, h1, boolToZMod2_true] at hc
      exact zero_ne_one hc
    · have hc := coordOne_vecOfPair (F := F) (ω := ω) lh i
      rw [hz, map_zero, h2, boolToZMod2_true] at hc
      exact zero_ne_one hc

private theorem cyclicQuot_vecOfPair {F : Type*} [Field F] [Algebra (ZMod 2) F] (ω : F)
    {n : ℕ} [NeZero n] {lo hi : ℕ} (hlo : lo < 2 ^ n) (hhi : hi < 2 ^ n) :
    TauCeti.cyclicQuotLinearEquiv F n (vecOfPair F ω n (lo, hi)) =
      liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly lo)) +
        mkPolyQuot n (Polynomial.C ω) * liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly hi)) := by
  rw [TauCeti.cyclicQuotLinearEquiv_apply]
  have hcw : TauCeti.codewordToPoly (vecOfPair F ω n (lo, hi)) =
      (ofNatPoly lo).map (algebraMap (ZMod 2) F) +
        Polynomial.C ω * (ofNatPoly hi).map (algebraMap (ZMod 2) F) := by
    ext m
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
      coeff_ofNatPoly, coeff_ofNatPoly]
    by_cases hm : m < n
    · rw [TauCeti.coeff_codewordToPoly _ ⟨m, hm⟩]
      dsimp only [vecOfPair]
      cases lo.testBit m <;> cases hi.testBit m <;> simp [boolToZMod2_false, boolToZMod2_true]
    · rw [TauCeti.coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hm)]
      have hge : n ≤ m := Nat.not_lt.mp hm
      have hpow : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hge
      have hbl : lo.testBit m = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo hpow)
      have hbh : hi.testBit m = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hhi hpow)
      simp [hbl, hbh]
  rw [hcw]
  simp only [liftPolyQuot2_mk, ← mkPolyQuot_apply, map_add, map_mul]

private theorem checkKerList_spec {n D : ℕ} {ker : List (ℕ × ℕ)} {lo hi : ℕ}
    (hchk : checkKerList n D lo hi ker = true) :
    ∀ km : ℕ,
      let v := xorMask km (lo, hi) ker
      (v.1 = 0 ∧ v.2 = 0) ∨ D ≤ wtBelow n (v.1 ||| v.2) 0 := by
  induction ker generalizing lo hi with
  | nil =>
    intro km
    dsimp only [xorMask]
    dsimp only [checkKerList] at hchk
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hchk
  | cons kv ks ih =>
    rcases kv with ⟨klo, khi⟩
    dsimp only [checkKerList] at hchk
    rw [Bool.and_eq_true] at hchk
    intro km
    dsimp only [xorMask]
    by_cases hb0 : km.testBit 0 = true
    · simp only [hb0, ↓reduceIte]
      exact ih hchk.2 (km >>> 1)
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      exact ih hchk.1 (km >>> 1)

private theorem checkWith2_spec {n D : ℕ} {ker : List (ℕ × ℕ)} {lo1 hi1 : ℕ}
    {f0 f1 : List (ℕ × ℕ)} (hlen : f0.length = f1.length)
    (hchk : checkWith2 n D ker lo1 hi1 f0 f1 = true) :
    (∀ km : ℕ,
      let v := xorMask km (lo1, hi1) ker
      (v.1 = 0 ∧ v.2 = 0) ∨ D ≤ wtBelow n (v.1 ||| v.2) 0) ∧
    (∀ (j : Fin f0.length) (b0 b1 : Bool) (km : ℕ),
      let a0 := if b0 then f0[j.1].1 else 0
      let b0' := if b0 then f0[j.1].2 else 0
      let a1 := if b1 then f1[j.1].1 else 0
      let b1' := if b1 then f1[j.1].2 else 0
      let v := xorMask km (lo1 ^^^ a0 ^^^ a1, hi1 ^^^ b0' ^^^ b1') ker
      (v.1 = 0 ∧ v.2 = 0) ∨ D ≤ wtBelow n (v.1 ||| v.2) 0) := by
  induction f0 generalizing f1 with
  | nil =>
    cases f1 with
    | nil =>
      dsimp only [checkWith2] at hchk
      refine ⟨checkKerList_spec hchk, fun j ↦ Fin.elim0 j⟩
    | cons _ _ => simp at hlen
  | cons p0 r0 ih =>
    cases f1 with
    | nil => simp at hlen
    | cons p1 r1 =>
      rcases p0 with ⟨a0, b0⟩
      rcases p1 with ⟨a1, b1⟩
      dsimp only [checkWith2] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨h01, h10⟩, h11⟩, hrest⟩
      have ih' := ih (Nat.succ.inj hlen) hrest
      refine ⟨ih'.1, fun j c0 c1 km ↦ ?_⟩
      cases j using Fin.cases with
      | zero =>
        cases c0 <;> cases c1
        · simpa using ih'.1 km
        · simpa using checkKerList_spec h10 km
        · simpa using checkKerList_spec h01 km
        · simpa [Nat.xor_assoc] using checkKerList_spec h11 km
      | succ j' => exact ih'.2 j' c0 c1 km

private theorem checkAllPairs_spec {n D : ℕ} {ker : List (ℕ × ℕ)}
    {f0 f1 : List (ℕ × ℕ)} (hlen : f0.length = f1.length)
    (hchk : checkAllPairs n D ker f0 f1 = true) :
    ∀ (i j : Fin f0.length) (bi0 bi1 bj0 bj1 : Bool) (km : ℕ),
      let ai := (if bi0 then f0[i.1].1 else 0) ^^^ (if bi1 then f1[i.1].1 else 0)
      let bi := (if bi0 then f0[i.1].2 else 0) ^^^ (if bi1 then f1[i.1].2 else 0)
      let aj := (if bj0 then f0[j.1].1 else 0) ^^^ (if bj1 then f1[j.1].1 else 0)
      let bj := (if bj0 then f0[j.1].2 else 0) ^^^ (if bj1 then f1[j.1].2 else 0)
      let v := xorMask km (if i = j then (ai, bi) else (ai ^^^ aj, bi ^^^ bj)) ker
      (v.1 = 0 ∧ v.2 = 0) ∨ D ≤ wtBelow n (v.1 ||| v.2) 0 := by
  induction f0 generalizing f1 with
  | nil =>
    intro i; exact Fin.elim0 i
  | cons p0 r0 ih =>
    cases f1 with
    | nil => simp at hlen
    | cons p1 r1 =>
      rcases p0 with ⟨a0, b0⟩
      rcases p1 with ⟨a1, b1⟩
      dsimp only [checkAllPairs] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hw01, hw10⟩, hw11⟩, hrest⟩
      have hlen' : r0.length = r1.length := Nat.succ.inj hlen
      have h01 := checkWith2_spec hlen' hw01
      have h10 := checkWith2_spec hlen' hw10
      have h11 := checkWith2_spec hlen' hw11
      have ih' := ih hlen' hrest
      have h00_ker : ∀ km : ℕ,
          let v := xorMask km (0, 0) ker
          (v.1 = 0 ∧ v.2 = 0) ∨ D ≤ wtBelow n (v.1 ||| v.2) 0 := by
        cases r0 with
        | nil =>
          cases r1 with
          | nil =>
            dsimp only [checkAllPairs] at hrest
            exact checkKerList_spec hrest
          | cons _ _ => simp at hlen'
        | cons _ _ =>
          intro km
          simpa using ih' 0 0 false false false false km
      intro i j bi0 bi1 bj0 bj1 km
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          simp only [↓reduceIte, Fin.val_zero, List.getElem_cons_zero]
          cases bi0 <;> cases bi1
          · simpa using h00_ker km
          · simpa using h10.1 km
          · simpa using h01.1 km
          · simpa using h11.1 km
        | succ j' =>
          have hne : (0 : Fin (r0.length + 1)) ≠ j'.succ := Fin.succ_ne_zero j' |>.symm
          simp only [hne, ↓reduceIte, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ]
          cases bi0 <;> cases bi1
          · simpa using ih' j' j' bj0 bj1 false false km
          · simpa [Nat.xor_assoc] using h10.2 j' bj0 bj1 km
          · simpa [Nat.xor_assoc] using h01.2 j' bj0 bj1 km
          · simpa [Nat.xor_assoc] using h11.2 j' bj0 bj1 km
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hne : i'.succ ≠ (0 : Fin (r0.length + 1)) := Fin.succ_ne_zero i'
          simp only [hne, ↓reduceIte, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ]
          cases bj0 <;> cases bj1
          · simpa using ih' i' i' bi0 bi1 false false km
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
            rw [Nat.xor_comm _ a1, Nat.xor_comm _ b1]
            simpa only [Nat.xor_assoc] using h10.2 i' bi0 bi1 km
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
            rw [Nat.xor_comm _ a0, Nat.xor_comm _ b0]
            simpa only [Nat.xor_assoc] using h01.2 i' bi0 bi1 km
          · have h := h11.2 i' bi0 bi1 km
            dsimp only at h ⊢
            simp only [↓reduceIte]
            rw [Nat.xor_comm ((if bi0 = true then r0[i'.1].1 else 0) ^^^
              (if bi1 = true then r1[i'.1].1 else 0)) (a0 ^^^ a1)]
            rw [Nat.xor_comm ((if bi0 = true then r0[i'.1].2 else 0) ^^^
              (if bi1 = true then r1[i'.1].2 else 0)) (b0 ^^^ b1)]
            simpa only [Nat.xor_assoc] using h
        | succ j' =>
          simp only [Fin.val_succ, List.getElem_cons_succ]
          by_cases hij : i' = j'
          · subst hij
            simpa only [↓reduceIte] using ih' i' i' bi0 bi1 bj0 bj1 km
          · have hne : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_inj.mp h)
            simp only [hne, ↓reduceIte]
            simpa only [ite_eq_right hij] using ih' i' j' bi0 bi1 bj0 bj1 km

private theorem checkAllPairs_range_spec {n D m : ℕ} {ker : List (ℕ × ℕ)}
    {pivs : List (ℕ × ℕ × ℕ)}
    (hchk : checkAllPairs n D ker
      ((List.range m).map fun p ↦ findPivPair pivs p)
      ((List.range m).map fun p ↦ findPivPair pivs (n + p)) = true) :
    ∀ (i j : Fin m) (bi0 bi1 bj0 bj1 : Bool) (km : ℕ),
      let ai := (if bi0 then (findPivPair pivs i.1).1 else 0) ^^^
        (if bi1 then (findPivPair pivs (n + i.1)).1 else 0)
      let bi := (if bi0 then (findPivPair pivs i.1).2 else 0) ^^^
        (if bi1 then (findPivPair pivs (n + i.1)).2 else 0)
      let aj := (if bj0 then (findPivPair pivs j.1).1 else 0) ^^^
        (if bj1 then (findPivPair pivs (n + j.1)).1 else 0)
      let bj := (if bj0 then (findPivPair pivs j.1).2 else 0) ^^^
        (if bj1 then (findPivPair pivs (n + j.1)).2 else 0)
      let v := xorMask km (if i = j then (ai, bi) else (ai ^^^ aj, bi ^^^ bj)) ker
      (v.1 = 0 ∧ v.2 = 0) ∨ D ≤ wtBelow n (v.1 ||| v.2) 0 := by
  intro i j bi0 bi1 bj0 bj1 km
  let f0 := (List.range m).map fun p ↦ findPivPair pivs p
  let f1 := (List.range m).map fun p ↦ findPivPair pivs (n + p)
  have hlen : f0.length = f1.length := by simp [f0, f1]
  have hf0 : f0.length = m := by simp [f0]
  let i' : Fin f0.length := ⟨i.1, hf0.symm ▸ i.2⟩
  let j' : Fin f0.length := ⟨j.1, hf0.symm ▸ j.2⟩
  have hspec := checkAllPairs_spec hlen hchk i' j' bi0 bi1 bj0 bj1 km
  have h0 : f0[i'.1] = findPivPair pivs i.1 := by simp [f0, i']
  have h1 : f1[i'.1]'(hlen ▸ i'.2) = findPivPair pivs (n + i.1) := by simp [f1, i']
  have h2 : f0[j'.1] = findPivPair pivs j.1 := by simp [f0, j']
  have h3 : f1[j'.1]'(hlen ▸ j'.2) = findPivPair pivs (n + j.1) := by simp [f1, j']
  by_cases hij : i = j
  · have hij' : i' = j' := Fin.ext (by simp [i', j', hij])
    dsimp only at hspec ⊢; rw [ite_eq_left hij', h0, h1] at hspec
    rw [ite_eq_left hij]; exact hspec
  · have hij' : i' ≠ j' := fun h ↦ hij (Fin.ext (congrArg (fun x : Fin f0.length ↦ x.1) h))
    dsimp only at hspec ⊢; rw [ite_eq_right hij', h0, h1, h2, h3] at hspec
    rw [ite_eq_right hij]; exact hspec

private theorem findPivPair_spec (pivs : List (ℕ × ℕ × ℕ)) (target : ℕ)
    (huniq : ∀ i j : Fin pivs.length, pivs[i.1].1 = pivs[j.1].1 → i = j) :
    (findPivPair pivs target = (0, 0) ∧ ∀ t ∈ pivs, t.1 ≠ target) ∨
      ∃ (idx : Fin pivs.length),
        pivs[idx.1].1 = target ∧ findPivPair pivs target = pivs[idx.1].2 := by
  induction pivs with
  | nil => exact Or.inl ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons t ts ih =>
    rcases t with ⟨pb, lo, hi⟩
    by_cases hpb : pb = target
    · right
      refine ⟨0, hpb, ?_⟩
      simp [findPivPair, hpb]
    · have huniq' : ∀ i j : Fin ts.length, ts[i.1].1 = ts[j.1].1 → i = j := fun i j h ↦
        Fin.succ_inj.mp (huniq i.succ j.succ h)
      rcases ih huniq' with ⟨h0, hnot⟩ | ⟨idx, h1, h2⟩
      · left
        refine ⟨?_, fun x hx ↦ ?_⟩
        · simp [findPivPair, beq_false_of_ne hpb, h0]
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hpb
          · exact hnot x hx'
      · right
        refine ⟨idx.succ, h1, ?_⟩
        simp [findPivPair, beq_false_of_ne hpb, h2]

private theorem linearIndependent_rrefPivs {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} {pivs : List (ℕ × ℕ × ℕ)}
    (hbounds : ∀ t ∈ pivs, t.1 < 2 * n)
    (hmat' : ∀ i j : Fin pivs.length,
      pivBitBool n pivs[i.1].1 pivs[j.1].2 = decide (i = j)) :
    LinearIndependent (ZMod 2) (fun i : Fin pivs.length ↦ vecOfPair F ω n pivs[i.1].2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hp_lt : pivs[i.1].1 < 2 * n := hbounds pivs[i.1] (List.getElem_mem i.2)
  by_cases hlt : pivs[i.1].1 < n
  · let idx : Fin n := ⟨pivs[i.1].1, hlt⟩
    have hcz := congrArg (fun x : Fin n → F ↦ coordZero 2 F ω (x idx)) hc
    rw [Pi.zero_apply, map_zero,
      Finset.sum_apply idx Finset.univ (fun j ↦ c j • vecOfPair F ω n pivs[j.1].2), map_sum]
      at hcz
    have hterm : ∀ j : Fin pivs.length,
        coordZero 2 F ω ((c j • vecOfPair F ω n pivs[j.1].2) idx) = if j = i then c i else 0 := by
      intro j
      rw [Pi.smul_apply, map_smul, smul_eq_mul, coordZero_vecOfPair]
      have hm := hmat' i j
      dsimp only [pivBitBool] at hm
      rw [ite_eq_left hlt] at hm
      by_cases hjk : j = i
      · subst hjk
        rw [decide_eq_true rfl] at hm
        simp [idx, hm]
      · have hij : i ≠ j := fun h ↦ hjk h.symm
        rw [decide_eq_false hij] at hm
        simp [idx, hm, hjk]
    simp_rw [hterm] at hcz
    simpa using hcz
  · let idx : Fin n := ⟨pivs[i.1].1 - n, by omega⟩
    have hco := congrArg (fun x : Fin n → F ↦ coordOne 2 F ω (x idx)) hc
    rw [Pi.zero_apply, map_zero,
      Finset.sum_apply idx Finset.univ (fun j ↦ c j • vecOfPair F ω n pivs[j.1].2), map_sum]
      at hco
    have hterm : ∀ j : Fin pivs.length,
        coordOne 2 F ω ((c j • vecOfPair F ω n pivs[j.1].2) idx) = if j = i then c i else 0 := by
      intro j
      rw [Pi.smul_apply, map_smul, smul_eq_mul, coordOne_vecOfPair]
      have hm := hmat' i j
      dsimp only [pivBitBool] at hm
      rw [ite_eq_right hlt] at hm
      by_cases hjk : j = i
      · subst hjk
        rw [decide_eq_true rfl] at hm
        simp [idx, hm]
      · have hij : i ≠ j := fun h ↦ hjk h.symm
        rw [decide_eq_false hij] at hm
        simp [idx, hm, hjk]
    simp_rw [hterm] at hco
    simpa using hco

private theorem hammingNorm_cyclicShift {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) :
    by classical exact hammingNorm (TauCeti.cyclicShift F n x) = hammingNorm x := by
  classical
  have hcard : ∀ v : Fin n → F, hammingNorm v = ∑ i : Fin n, if v i ≠ 0 then 1 else 0 := by
    intro v
    have hc : hammingNorm v = (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).card := rfl
    rw [hc, Finset.card_filter]
  rw [hcard, hcard]
  simp_rw [TauCeti.cyclicShift_apply]
  exact Fintype.sum_equiv (TauCeti.cyclicShiftPerm n).symm _
    (fun q ↦ if x q ≠ 0 then 1 else 0) (fun _ ↦ rfl)

private theorem cyclicShiftPerm_symm_eq_sub_one (n : ℕ) [NeZero n] (j : Fin n) :
    (TauCeti.cyclicShiftPerm n).symm j = j - 1 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    cases m with
    | zero => exact Fin.ext (by simp)
    | succ m' =>
      ext
      by_cases hj : j.1 = 0
      · have hj0 : j = 0 := Fin.ext hj
        rw [hj0]
        change (0 + (m' + 1)) % (m' + 2) = (0 - 1 : Fin (m' + 2)).1
        have h1 : (0 - 1 : Fin (m' + 2)).1 = m' + 1 := by
          rw [Fin.val_sub]; simp
        rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · change (j.1 + (m' + 1)) % (m' + 2) = (j - 1 : Fin (m' + 2)).1
        have hle : (1 : Fin (m' + 2)) ≤ j := by change (1 : ℕ) ≤ j.1; omega
        rw [Fin.coe_sub_iff_le.mpr hle]
        have h1 : (1 : Fin (m' + 2)).1 = 1 := rfl
        rw [h1]
        have heq : j.1 + (m' + 1) = (m' + 2) + (j.1 - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem cyclicShift_perm_iter_eq_sub {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (x : Fin n → F) (k : ℕ) (i : Fin n) :
    (TauCeti.cyclicShift F n)^[k] x i =
      x (i - ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩) := by
  induction k generalizing i with
  | zero =>
    have h0 : (⟨0 % n, Nat.mod_lt 0 (NeZero.pos n)⟩ : Fin n) = 0 := Fin.ext (Nat.zero_mod n)
    rw [Function.iterate_zero_apply, h0, sub_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', TauCeti.cyclicShift_apply, ih,
      cyclicShiftPerm_symm_eq_sub_one]
    congr 1
    rw [sub_sub]
    congr 1
    apply Fin.ext
    rw [Fin.val_add]
    change ((1 : Fin n).1 + k % n) % n = (k + 1) % n
    rw [Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_comm]

private theorem rref_kerFold_spec {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} (n : ℕ) (coeffAt : ℕ → ZMod 2)
    (L : List (ℕ × ℕ × ℕ)) :
    ∃ (km : ℕ) (acc : ℕ × ℕ),
      acc = xorMask km (0, 0) (L.map fun t ↦ (t.2.1, t.2.2)) ∧
      vecOfPair F ω n acc =
        ∑ k : Fin L.length, coeffAt L[k.1].1 • vecOfPair F ω n L[k.1].2 := by
  induction L with
  | nil => exact ⟨0, (0, 0), rfl, by simp [vecOfPair_zero]⟩
  | cons t ts ih =>
    rcases ih with ⟨km', acc', hacc', hsum'⟩
    let b0 : Bool := decide (coeffAt t.1 = 1)
    let km : ℕ := (if b0 then 1 else 0) + 2 * km'
    have hkm0 : km.testBit 0 = b0 := by
      simp only [km, Nat.testBit_zero]
      cases b0 <;> simp
    have hkm_shr : km >>> 1 = km' := by
      have hdiv : km / 2 = km' := by
        dsimp only [km]
        cases hb0 : b0
        · change (0 + 2 * km') / 2 = km'; omega
        · change (1 + 2 * km') / 2 = km'; omega
      simpa [Nat.shiftRight_eq_div_pow] using hdiv
    refine ⟨km, if b0 then (t.2.1 ^^^ acc'.1, t.2.2 ^^^ acc'.2) else acc', ?_, ?_⟩
    · simp only [List.map_cons, xorMask, hkm0, hkm_shr]
      cases b0
      · simp [hacc']
      · have hx := xorMask_xor_init km' (ts.map fun t ↦ (t.2.1, t.2.2)) t.2 (0, 0)
        simp only [Nat.xor_zero] at hx
        rw [← hacc'] at hx
        simpa [Nat.xor_comm] using hx.symm
    · have hhead : coeffAt t.1 • vecOfPair F ω n t.2 =
          if b0 then vecOfPair F ω n t.2 else 0 := by
        have hz2 : coeffAt t.1 = 0 ∨ coeffAt t.1 = 1 := by
          generalize hc : coeffAt t.1 = cv
          fin_cases cv <;> [left; right] <;> rfl
        rcases hz2 with hz | ho
        · have hb : b0 = false := by simp [b0, hz]
          simp [hz, hb]
        · have hb : b0 = true := by simp [b0, ho]
          simp [ho, hb]
      change vecOfPair F ω n (if b0 then (t.2.1 ^^^ acc'.1, t.2.2 ^^^ acc'.2) else acc') =
        ∑ k : Fin (ts.length + 1), coeffAt (t :: ts)[k.1].1 • vecOfPair F ω n (t :: ts)[k.1].2
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        hhead, ← hsum']
      cases b0 <;> simp [vecOfPair_xor]

private theorem rref_kerPart_eq {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} (n : ℕ) (isFront : ℕ → Bool) (coeffAt : ℕ → ZMod 2)
    (L : List (ℕ × ℕ × ℕ)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin L.length ↦ isFront L[k.1].1 = false),
      coeffAt L[k.1].1 • vecOfPair F ω n L[k.1].2) =
    ∑ k : Fin (L.filter fun t ↦ !isFront t.1).length,
      coeffAt (L.filter fun t ↦ !isFront t.1)[k.1].1 •
        vecOfPair F ω n (L.filter fun t ↦ !isFront t.1)[k.1].2 := by
  induction L with
  | nil =>
    simp only [List.length_nil, List.filter_nil]
    exact (Fintype.sum_empty _).symm
  | cons t ts ih =>
    rw [Finset.sum_filter]
    change (∑ k : Fin (ts.length + 1),
        if isFront (t :: ts)[k.1].1 = false
        then coeffAt (t :: ts)[k.1].1 • vecOfPair F ω n (t :: ts)[k.1].2 else 0) = _
    rw [Fin.sum_univ_succ]
    by_cases ht : isFront t.1 = true
    · have hflt : ((t :: ts).filter fun t ↦ !isFront t.1) =
          ts.filter fun t ↦ !isFront t.1 := by
        simp [ht]
      simp only [Fin.val_zero, List.getElem_cons_zero, ht, Fin.val_succ, List.getElem_cons_succ]
      change (if true = false then _ else 0) + _ = _
      rw [ite_eq_right (by decide), zero_add, ← Finset.sum_filter, ih]
      let eFin := finCongr (congrArg List.length hflt).symm
      refine Fintype.sum_equiv eFin _ _ fun k ↦ ?_
      have hval : (eFin k).1 = k.1 := by simp [eFin]
      congr 2 <;> simp [hflt, hval]
    · have htf : isFront t.1 = false := Bool.eq_false_iff.mpr ht
      let L' := (t :: ts).filter fun t ↦ !isFront t.1
      have hflt : L' = t :: ts.filter fun t ↦ !isFront t.1 := by simp [L', htf]
      simp only [Fin.val_zero, List.getElem_cons_zero, htf, ↓reduceIte,
        Fin.val_succ, List.getElem_cons_succ]
      rw [← Finset.sum_filter, ih]
      have hcard_eq : L'.length = (ts.filter fun t ↦ !isFront t.1).length + 1 := by
        simp [L', htf]
      let eFin : Fin L'.length ≃ Fin ((ts.filter fun t ↦ !isFront t.1).length + 1) :=
        finCongr hcard_eq
      have hsum_r : (∑ k : Fin L'.length, coeffAt L'[k.1].1 • vecOfPair F ω n L'[k.1].2) =
          ∑ k : Fin ((ts.filter fun t ↦ !isFront t.1).length + 1),
            coeffAt (t :: ts.filter fun t ↦ !isFront t.1)[k.1].1 •
              vecOfPair F ω n (t :: ts.filter fun t ↦ !isFront t.1)[k.1].2 := by
        refine Fintype.sum_equiv eFin _ _ fun k ↦ ?_
        have hval : (eFin k).1 = k.1 := by simp [eFin]
        congr 2 <;> simp [hflt, hval]
      change coeffAt t.1 • vecOfPair F ω n t.2 + _ =
        ∑ k : Fin L'.length, coeffAt L'[k.1].1 • vecOfPair F ω n L'[k.1].2
      rw [hsum_r, Fin.sum_univ_succ]
      rfl

private theorem card_le_two_exists_pair {m : ℕ} (hm_pos : 0 < m)
    {S : Finset (Fin m)} (hScard : S.card ≤ 2) :
    ∃ i₀ j₀ : Fin m, ∀ p ∈ S, p = i₀ ∨ p = j₀ := by
  rcases S.eq_empty_or_nonempty with hSe | ⟨i₀, hi₀⟩
  · exact ⟨⟨0, hm_pos⟩, ⟨0, hm_pos⟩, fun p hp ↦ False.elim (by simp [hSe] at hp)⟩
  · let S' := S.erase i₀
    have hS'_card : S'.card ≤ 1 := by
      rw [Finset.card_erase_of_mem hi₀]
      omega
    rcases S'.eq_empty_or_nonempty with hS'e | ⟨j₀, hj₀⟩
    · refine ⟨i₀, i₀, fun p hp ↦ Or.inl ?_⟩
      by_contra hne
      have hp' : p ∈ S' := Finset.mem_erase.mpr ⟨hne, hp⟩
      simp [hS'e] at hp'
    · refine ⟨i₀, j₀, fun p hp ↦ ?_⟩
      by_cases hpi : p = i₀
      · exact Or.inl hpi
      · right
        have hp' : p ∈ S' := Finset.mem_erase.mpr ⟨hpi, hp⟩
        by_contra hpj
        have h2 : ({j₀, p} : Finset (Fin m)).card = 2 := Finset.card_pair (Ne.symm hpj)
        have hsub : ({j₀, p} : Finset (Fin m)) ⊆ S' := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hj₀
          · rw [Finset.mem_singleton.mp hz']; exact hp'
        have hle := Finset.card_le_card hsub
        omega

private theorem rref_front_eval_target {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} {n : ℕ} (hn0 : 0 < n)
    (pivs : List (ℕ × ℕ × ℕ))
    (huniq : ∀ i j : Fin pivs.length, pivs[i.1].1 = pivs[j.1].1 → i = j)
    (coeffAt : ℕ → ZMod 2) (p : ℕ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin pivs.length ↦
        pivs[k.1].1 = p ∨ pivs[k.1].1 = n + p),
      coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2) =
    vecOfPair F ω n
      ((if decide (coeffAt p = 1) then findPivPair pivs p else (0, 0)).1 ^^^
        (if decide (coeffAt (n + p) = 1) then findPivPair pivs (n + p) else (0, 0)).1,
       (if decide (coeffAt p = 1) then findPivPair pivs p else (0, 0)).2 ^^^
        (if decide (coeffAt (n + p) = 1) then findPivPair pivs (n + p) else (0, 0)).2) := by
  have h0_part : ∀ (target : ℕ),
      (∑ k ∈ Finset.univ.filter (fun k : Fin pivs.length ↦ pivs[k.1].1 = target),
        coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2) =
      vecOfPair F ω n
        (if decide (coeffAt target = 1) then findPivPair pivs target else (0, 0)) := by
    intro target
    rcases findPivPair_spec pivs target huniq with ⟨h0, hnone⟩ | ⟨idx, hpb, hfp⟩
    · have hemp :
          Finset.univ.filter (fun k : Fin pivs.length ↦ pivs[k.1].1 = target) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _
        exact hnone pivs[k.1] (List.getElem_mem k.2)
      rw [hemp, Finset.sum_empty, h0]
      split_ifs <;> simp [vecOfPair_zero]
    · have hsing :
          Finset.univ.filter (fun k : Fin pivs.length ↦ pivs[k.1].1 = target) = {idx} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hk ↦ huniq k idx (hk.trans hpb.symm), fun hk ↦ hk ▸ hpb⟩
      rw [hsing, Finset.sum_singleton, hpb, hfp]
      have hz2 : coeffAt target = 0 ∨ coeffAt target = 1 := by
        generalize hc : coeffAt target = cv
        fin_cases cv <;> [left; right] <;> rfl
      rcases hz2 with hz | ho
      · simp [hz, vecOfPair_zero]
      · simp [ho]
  have hdisj_targ : Disjoint
      (Finset.univ.filter (fun k : Fin pivs.length ↦ pivs[k.1].1 = p))
      (Finset.univ.filter (fun k : Fin pivs.length ↦ pivs[k.1].1 = n + p)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    omega
  have hunion_targ :
      Finset.univ.filter (fun k : Fin pivs.length ↦
        pivs[k.1].1 = p ∨ pivs[k.1].1 = n + p) =
      Finset.univ.filter (fun k : Fin pivs.length ↦ pivs[k.1].1 = p) ∪
        Finset.univ.filter (fun k : Fin pivs.length ↦ pivs[k.1].1 = n + p) := by
    ext k; simp
  rw [hunion_targ, Finset.sum_union hdisj_targ, h0_part p, h0_part (n + p), vecOfPair_xor]

private theorem rref_front_part {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n m : ℕ} (hn0 : 0 < n) (hm_le : m ≤ n) (y : Fin n → F)
    (pivs : List (ℕ × ℕ × ℕ))
    (huniq : ∀ i j : Fin pivs.length, pivs[i.1].1 = pivs[j.1].1 → i = j)
    (coeffAt : ℕ → ZMod 2)
    (hc0 : ∀ p : Fin m, coeffAt p.1 = coordZero 2 F ω (y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩))
    (hc1 : ∀ p : Fin m,
      coeffAt (n + p.1) = coordOne 2 F ω (y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩))
    (i₀ j₀ : Fin m)
    (hS_sub : ∀ p : Fin m, y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩ ≠ 0 → p = i₀ ∨ p = j₀) :
    let isFront := fun pb : ℕ ↦ pb < m || (n <= pb && pb < n + m)
    let bi0 := decide (coordZero 2 F ω (y ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hm_le⟩) = 1)
    let bi1 := decide (coordOne 2 F ω (y ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hm_le⟩) = 1)
    let bj0 := decide (coordZero 2 F ω (y ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 hm_le⟩) = 1)
    let bj1 := decide (coordOne 2 F ω (y ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 hm_le⟩) = 1)
    let ai := (if bi0 then (findPivPair pivs i₀.1).1 else 0) ^^^
      (if bi1 then (findPivPair pivs (n + i₀.1)).1 else 0)
    let bi := (if bi0 then (findPivPair pivs i₀.1).2 else 0) ^^^
      (if bi1 then (findPivPair pivs (n + i₀.1)).2 else 0)
    let aj := (if bj0 then (findPivPair pivs j₀.1).1 else 0) ^^^
      (if bj1 then (findPivPair pivs (n + j₀.1)).1 else 0)
    let bj := (if bj0 then (findPivPair pivs j₀.1).2 else 0) ^^^
      (if bj1 then (findPivPair pivs (n + j₀.1)).2 else 0)
    (∑ k ∈ Finset.univ.filter (fun k : Fin pivs.length ↦ isFront pivs[k.1].1 = true),
      coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2) =
      vecOfPair F ω n (if i₀ = j₀ then (ai, bi) else (ai ^^^ aj, bi ^^^ bj)) := by
  intro isFront bi0 bi1 bj0 bj1 ai bi aj bj
  have hzero_other : ∀ k : Fin pivs.length, isFront pivs[k.1].1 = true →
      ¬ (pivs[k.1].1 = i₀.1 ∨ pivs[k.1].1 = n + i₀.1 ∨
          pivs[k.1].1 = j₀.1 ∨ pivs[k.1].1 = n + j₀.1) →
      coeffAt pivs[k.1].1 = 0 := by
    intro k hfk hnot
    have hp_front : pivs[k.1].1 < m ∨ (n ≤ pivs[k.1].1 ∧ pivs[k.1].1 < n + m) := by
      simpa [isFront, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hfk
    rcases hp_front with hp1 | ⟨hp2a, hp2b⟩
    · let p : Fin m := ⟨pivs[k.1].1, hp1⟩
      have hyp0 : y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩ = 0 := by
        by_contra hne
        rcases hS_sub p hne with hpi | hpj
        · exact hnot (Or.inl (congrArg Fin.val hpi))
        · exact hnot (Or.inr (Or.inr (Or.inl (congrArg Fin.val hpj))))
      rw [hc0 p, hyp0, map_zero]
    · let p : Fin m := ⟨pivs[k.1].1 - n, by omega⟩
      have hyp0 : y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩ = 0 := by
        by_contra hne
        rcases hS_sub p hne with hpi | hpj
        · have hv : pivs[k.1].1 - n = i₀.1 := congrArg Fin.val hpi
          exact hnot (Or.inr (Or.inl (by omega)))
        · have hv : pivs[k.1].1 - n = j₀.1 := congrArg Fin.val hpj
          exact hnot (Or.inr (Or.inr (Or.inr (by omega))))
      have hnp : pivs[k.1].1 = n + p.1 := by dsimp only [p]; omega
      rw [hnp, hc1 p, hyp0, map_zero]
  let A : Finset (Fin pivs.length) :=
    Finset.univ.filter (fun k : Fin pivs.length ↦ isFront pivs[k.1].1 = true)
  have hterm0 : ∀ k ∈ A,
      ¬ (pivs[k.1].1 = i₀.1 ∨ pivs[k.1].1 = n + i₀.1 ∨
          pivs[k.1].1 = j₀.1 ∨ pivs[k.1].1 = n + j₀.1) →
      coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2 = 0 := by
    intro k hk hnot
    have hfk : isFront pivs[k.1].1 = true := (Finset.mem_filter.mp hk).2
    rw [hzero_other k hfk hnot, zero_smul]
  have hB_sub : ∀ q : Fin m,
      Finset.univ.filter (fun k : Fin pivs.length ↦
        pivs[k.1].1 = q.1 ∨ pivs[k.1].1 = n + q.1) ⊆ A := by
    intro q k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp hk).2 with h1 | h2
    · have hlt : pivs[k.1].1 < m := h1 ▸ q.2
      simp [isFront, hlt]
    · have hlt : pivs[k.1].1 < n + m := by have := q.2; omega
      have hle : n ≤ pivs[k.1].1 := by omega
      simp [isFront, hlt, hle]
  have hev_fn : ∀ q : Fin m,
      (∑ k ∈ Finset.univ.filter (fun k : Fin pivs.length ↦
          pivs[k.1].1 = q.1 ∨ pivs[k.1].1 = n + q.1),
        coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2) =
      vecOfPair F ω n
        ((if decide (coordZero 2 F ω (y ⟨q.1, Nat.lt_of_lt_of_le q.2 hm_le⟩) = 1)
            then (findPivPair pivs q.1).1 else 0) ^^^
          (if decide (coordOne 2 F ω (y ⟨q.1, Nat.lt_of_lt_of_le q.2 hm_le⟩) = 1)
            then (findPivPair pivs (n + q.1)).1 else 0),
         (if decide (coordZero 2 F ω (y ⟨q.1, Nat.lt_of_lt_of_le q.2 hm_le⟩) = 1)
            then (findPivPair pivs q.1).2 else 0) ^^^
          (if decide (coordOne 2 F ω (y ⟨q.1, Nat.lt_of_lt_of_le q.2 hm_le⟩) = 1)
            then (findPivPair pivs (n + q.1)).2 else 0)) := by
    intro q
    rw [rref_front_eval_target hn0 pivs huniq coeffAt q.1, hc0 q, hc1 q]
    simp only [apply_ite Prod.fst, apply_ite Prod.snd]
  by_cases hij : i₀ = j₀
  · simp only [hij, ↓reduceIte]
    subst hij
    dsimp only [ai, bi, bi0, bi1]
    rw [← hev_fn i₀]
    symm
    refine Finset.sum_subset (hB_sub i₀) fun k hkA hkn ↦ hterm0 k hkA fun h ↦ hkn ?_
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases h with h1 | h2 | h1 | h2 <;> [exact Or.inl h1; exact Or.inr h2;
      exact Or.inl h1; exact Or.inr h2]
  · simp only [hij, ↓reduceIte]
    let Bi := Finset.univ.filter (fun k : Fin pivs.length ↦
      pivs[k.1].1 = i₀.1 ∨ pivs[k.1].1 = n + i₀.1)
    let Bj := Finset.univ.filter (fun k : Fin pivs.length ↦
      pivs[k.1].1 = j₀.1 ∨ pivs[k.1].1 = n + j₀.1)
    have hdisj : Disjoint Bi Bj := by
      rw [Finset.disjoint_left]
      intro k hki hkj
      rcases (Finset.mem_filter.mp hki).2 with h1 | h1 <;>
        rcases (Finset.mem_filter.mp hkj).2 with h2 | h2
      · exact hij (Fin.ext (by omega))
      · have := i₀.2; omega
      · have := j₀.2; omega
      · exact hij (Fin.ext (by omega))
    have hsum_A : ∑ k ∈ A, coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2 =
        ∑ k ∈ Bi ∪ Bj, coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2 := by
      symm
      refine Finset.sum_subset (Finset.union_subset (hB_sub i₀) (hB_sub j₀))
        fun k hkA hkn ↦ hterm0 k hkA fun h ↦ hkn ?_
      rw [Finset.mem_union]
      rcases h with h1 | h2 | h3 | h4
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h3⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h4⟩)
    rw [hsum_A, Finset.sum_union hdisj, hev_fn i₀, hev_fn j₀, ← vecOfPair_xor]

private theorem extendedMinDist_ge_of_span_weight2 {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n dimV D m : ℕ} [NeZero n]
    {V : Submodule (ZMod 2) (Fin n → F)}
    (hcyclic : ∀ x ∈ V, TauCeti.cyclicShift F n x ∈ V)
    (hfin : Module.finrank (ZMod 2) V = dimV)
    {pivs : List (ℕ × ℕ × ℕ)}
    (hmem : ∀ t ∈ pivs, vecOfPair F ω n t.2 ∈ V)
    (hchk : checkWeight2Bound n dimV D m pivs = true) :
    (D : WithTop ℕ) ≤ extendedMinDist (V : Set (Fin n → F)) := by
  classical
  dsimp only [checkWeight2Bound] at hchk
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hn0, hm_pos⟩, hm_le⟩, hpig⟩, hrref⟩, hpairs⟩
  dsimp only [checkRrefBasis] at hrref
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at hrref
  rcases hrref with ⟨⟨hlen, hbounds⟩, hmat⟩
  have hmat' : ∀ i j : Fin pivs.length,
      pivBitBool n pivs[i.1].1 pivs[j.1].2 = decide (i = j) := by
    intro i j
    have h0 := hmat i.1 i.2 j.1 j.2
    simp only [i.2, getElem?_pos, j.2, beq_iff_eq] at h0
    have hfin_eq : decide (i.1 = j.1) = decide (i = j) := by
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hij, hne]
    exact h0.trans hfin_eq
  have huniq : ∀ i j : Fin pivs.length, pivs[i.1].1 = pivs[j.1].1 → i = j := by
    intro i j heq
    have hj := hmat' i j
    rw [heq] at hj
    have hjj := hmat' j j
    rw [decide_eq_true rfl] at hjj
    exact decide_eq_true_eq.mp (hj.symm.trans hjj)
  let B : Fin pivs.length → (Fin n → F) := fun i ↦ vecOfPair F ω n pivs[i.1].2
  have hB_mem : ∀ i, B i ∈ V := fun i ↦ hmem pivs[i.1] (List.getElem_mem i.2)
  have hB_indep : LinearIndependent (ZMod 2) B :=
    linearIndependent_rrefPivs (fun t ht ↦ (hbounds t ht).1.1) hmat'
  have hspan_eq : Submodule.span (ZMod 2) (Set.range B) = V := by
    let _ : FiniteDimensional (ZMod 2) F := finiteDimensional_of_quadraticBasis 2 F ω
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hB_mem)
    · rw [finrank_span_eq_card hB_indep, Fintype.card_fin, hlen, hfin]
  rw [le_extendedMinDist_iff]
  intro x hxV hx0
  by_contra hlt
  have hlt_nat : hammingNorm x < D := by
    by_contra hge
    exact hlt (WithTop.coe_le_coe.mpr (Nat.not_lt.mp hge))
  have hsh_mem : ∀ k : ℕ, (TauCeti.cyclicShift F n)^[k] x ∈ V := by
    intro k
    induction k with
    | zero => simpa using hxV
    | succ k ih => rw [Function.iterate_succ_apply']; exact hcyclic _ ih
  have hsh_wt : ∀ k : ℕ, hammingNorm ((TauCeti.cyclicShift F n)^[k] x) = hammingNorm x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hammingNorm_cyclicShift, ih]
  have hsh_ne : ∀ k : ℕ, (TauCeti.cyclicShift F n)^[k] x ≠ 0 := by
    intro k hk
    have hw := hsh_wt k
    rw [hk, hammingNorm_zero] at hw
    exact hx0 (hammingNorm_eq_zero.mp hw.symm)
  let wtFront (y : Fin n → F) : ℕ :=
    (Finset.univ.filter fun p : Fin m ↦ y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩ ≠ 0).card
  have hsum_wt : ∑ s : Fin n, wtFront ((TauCeti.cyclicShift F n)^[s.1] x) =
      m * hammingNorm x := by
    have hcard_eq : ∀ y : Fin n → F, wtFront y =
        ∑ p : Fin m, if y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩ ≠ 0 then 1 else 0 := fun y ↦ by
      simp only [wtFront, Finset.card_filter]
    have hs_eq : ∀ s : Fin n, (⟨s.1 % n, Nat.mod_lt s.1 (NeZero.pos n)⟩ : Fin n) = s :=
      fun s ↦ Fin.ext (Nat.mod_eq_of_lt s.2)
    simp_rw [hcard_eq, cyclicShift_perm_iter_eq_sub, hs_eq]
    rw [Finset.sum_comm]
    have hinner : ∀ p : Fin m,
        (∑ s : Fin n, if x (⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩ - s) ≠ 0 then 1 else 0) =
          hammingNorm x := by
      intro p
      let p' : Fin n := ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩
      have hbij : ∑ s : Fin n, (if x (p' - s) ≠ 0 then 1 else 0) =
          ∑ q : Fin n, (if x q ≠ 0 then 1 else 0) :=
        Fintype.sum_equiv (Equiv.subLeft p') _ (fun q ↦ if x q ≠ 0 then 1 else 0) (fun _ ↦ rfl)
      rw [hbij]
      have hcard : hammingNorm x = (Finset.univ.filter fun q : Fin n ↦ x q ≠ 0).card := rfl
      rw [hcard, Finset.card_filter]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpig_exists : ∃ s : Fin n, wtFront ((TauCeti.cyclicShift F n)^[s.1] x) ≤ 2 := by
    by_contra hnone
    push Not at hnone
    have hge3 : ∑ s : Fin n, 3 ≤ ∑ s : Fin n, wtFront ((TauCeti.cyclicShift F n)^[s.1] x) :=
      Finset.sum_le_sum fun s _ ↦ hnone s
    rw [hsum_wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge3
    have hleD : hammingNorm x ≤ D - 1 := by omega
    have hm_mul : m * hammingNorm x ≤ m * (D - 1) := Nat.mul_le_mul_left m hleD
    omega
  obtain ⟨s, hs⟩ := hpig_exists
  let y : Fin n → F := (TauCeti.cyclicShift F n)^[s.1] x
  have hy_mem : y ∈ V := hsh_mem s.1
  have hy_ne : y ≠ 0 := hsh_ne s.1
  have hy_wt_eq : hammingNorm y = hammingNorm x := hsh_wt s.1
  have hy_wt_lt : hammingNorm y < D := hy_wt_eq ▸ hlt_nat
  have hy_span : y ∈ Submodule.span (ZMod 2) (Set.range B) := hspan_eq.symm ▸ hy_mem
  rw [← Set.image_univ, Finsupp.mem_span_image_iff_linearCombination] at hy_span
  rcases hy_span with ⟨c, _, hc_eq⟩
  have hy_sum : y = ∑ k : Fin pivs.length, c k • B k := by
    rw [← hc_eq, Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype c (fun j cj ↦ cj • B j) (fun _ ↦ zero_smul _ _)
  let coeffAt (pb : ℕ) : ZMod 2 :=
    if h1 : pb < n then coordZero 2 F ω (y ⟨pb, h1⟩)
    else if h2 : pb < 2 * n then coordOne 2 F ω (y ⟨pb - n, by omega⟩)
    else 0
  have hc_val : ∀ k : Fin pivs.length, c k = coeffAt pivs[k.1].1 := by
    intro k
    have hbi := (hbounds pivs[k.1] (List.getElem_mem k.2)).1.1
    by_cases hlt1 : pivs[k.1].1 < n
    · have hcp : coeffAt pivs[k.1].1 = coordZero 2 F ω (y ⟨pivs[k.1].1, hlt1⟩) :=
        dite_eq_left hlt1
      rw [hcp]
      let idx : Fin n := ⟨pivs[k.1].1, hlt1⟩
      have hy0 := congrArg (fun z : Fin n → F ↦ coordZero 2 F ω (z idx)) hy_sum
      simp only [Finset.sum_apply, map_sum] at hy0
      have hterm : ∀ j : Fin pivs.length,
          coordZero 2 F ω ((c j • B j) idx) = if j = k then c k else 0 := by
        intro j
        rw [Pi.smul_apply, map_smul, smul_eq_mul, coordZero_vecOfPair]
        have hm := hmat' k j
        dsimp only [pivBitBool] at hm
        rw [ite_eq_left hlt1] at hm
        by_cases hjk : j = k
        · subst hjk
          rw [decide_eq_true rfl] at hm
          simp [idx, hm]
        · have hkj : k ≠ j := fun h ↦ hjk h.symm
          rw [decide_eq_false hkj] at hm
          simp [idx, hm, hjk]
      simp_rw [hterm] at hy0
      simpa using hy0.symm
    · have hcp : coeffAt pivs[k.1].1 = coordOne 2 F ω (y ⟨pivs[k.1].1 - n, by omega⟩) := by
        simp only [coeffAt, dite_eq_right hlt1, dite_eq_left hbi]
      rw [hcp]
      let idx : Fin n := ⟨pivs[k.1].1 - n, by omega⟩
      have hy1 := congrArg (fun z : Fin n → F ↦ coordOne 2 F ω (z idx)) hy_sum
      simp only [Finset.sum_apply, map_sum] at hy1
      have hterm : ∀ j : Fin pivs.length,
          coordOne 2 F ω ((c j • B j) idx) = if j = k then c k else 0 := by
        intro j
        rw [Pi.smul_apply, map_smul, smul_eq_mul, coordOne_vecOfPair]
        have hm := hmat' k j
        dsimp only [pivBitBool] at hm
        rw [ite_eq_right hlt1] at hm
        by_cases hjk : j = k
        · subst hjk
          rw [decide_eq_true rfl] at hm
          simp [idx, hm]
        · have hkj : k ≠ j := fun h ↦ hjk h.symm
          rw [decide_eq_false hkj] at hm
          simp [idx, hm, hjk]
      simp_rw [hterm] at hy1
      simpa using hy1.symm
  let S : Finset (Fin m) :=
    Finset.univ.filter fun p : Fin m ↦ y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩ ≠ 0
  obtain ⟨i₀, j₀, hS_sub⟩ := card_le_two_exists_pair hm_pos hs
  let isFront (pb : ℕ) : Bool := pb < m || (n <= pb && pb < n + m)
  let kerFull := pivs.filter fun t ↦ !isFront t.1
  let ker := kerFull.map fun t ↦ (t.2.1, t.2.2)
  have hall_spec := checkAllPairs_range_spec hpairs
  let bi0 : Bool := decide (coordZero 2 F ω (y ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hm_le⟩) = 1)
  let bi1 : Bool := decide (coordOne 2 F ω (y ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hm_le⟩) = 1)
  let bj0 : Bool := decide (coordZero 2 F ω (y ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 hm_le⟩) = 1)
  let bj1 : Bool := decide (coordOne 2 F ω (y ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 hm_le⟩) = 1)
  obtain ⟨km, kerAcc, hkerAcc_eq, hkerAcc_sum⟩ :=
    rref_kerFold_spec (F := F) (ω := ω) n coeffAt kerFull
  have hc_coeff : (∑ k : Fin pivs.length, c k • B k) =
      ∑ k : Fin pivs.length, coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc_val k]
  have hsplit_fin :
      (∑ k : Fin pivs.length, coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin pivs.length ↦ isFront pivs[k.1].1 = true),
          coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin pivs.length ↦ isFront pivs[k.1].1 = false),
          coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2) := by
    have hnot : (Finset.univ.filter fun k : Fin pivs.length ↦
        ¬(isFront pivs[k.1].1 = true)) =
        Finset.univ.filter fun k : Fin pivs.length ↦ isFront pivs[k.1].1 = false := by
      ext k; simp
    rw [← hnot]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin pivs.length ↦ isFront pivs[k.1].1 = true) _).symm
  have hker_part :
      (∑ k ∈ Finset.univ.filter (fun k : Fin pivs.length ↦ isFront pivs[k.1].1 = false),
          coeffAt pivs[k.1].1 • vecOfPair F ω n pivs[k.1].2) =
        vecOfPair F ω n kerAcc := by
    rw [hkerAcc_sum]
    exact rref_kerPart_eq n isFront coeffAt pivs
  have hc0 : ∀ p : Fin m,
      coeffAt p.1 = coordZero 2 F ω (y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩) := fun p ↦ by
    simp [coeffAt, Nat.lt_of_lt_of_le p.2 hm_le]
  have hc1 : ∀ p : Fin m,
      coeffAt (n + p.1) = coordOne 2 F ω (y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩) := fun p ↦ by
    have hlt_n : ¬ (n + p.1 < n) := by omega
    have hlt_2n : n + p.1 < 2 * n := by omega
    simp [coeffAt, dite_eq_right hlt_n, dite_eq_left hlt_2n]
  have hS_imp : ∀ p : Fin m,
      y ⟨p.1, Nat.lt_of_lt_of_le p.2 hm_le⟩ ≠ 0 → p = i₀ ∨ p = j₀ := fun p hp ↦
    hS_sub p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have hfront_part := rref_front_part (F := F) (ω := ω)
    (NeZero.pos n) hm_le y pivs huniq coeffAt hc0 hc1 i₀ j₀ hS_imp
  let ai :=
    (if bi0 then (findPivPair pivs i₀.1).1 else 0) ^^^
      (if bi1 then (findPivPair pivs (n + i₀.1)).1 else 0)
  let bi :=
    (if bi0 then (findPivPair pivs i₀.1).2 else 0) ^^^
      (if bi1 then (findPivPair pivs (n + i₀.1)).2 else 0)
  let aj :=
    (if bj0 then (findPivPair pivs j₀.1).1 else 0) ^^^
      (if bj1 then (findPivPair pivs (n + j₀.1)).1 else 0)
  let bj :=
    (if bj0 then (findPivPair pivs j₀.1).2 else 0) ^^^
      (if bj1 then (findPivPair pivs (n + j₀.1)).2 else 0)
  let base := if i₀ = j₀ then (ai, bi) else (ai ^^^ aj, bi ^^^ bj)
  have hsum_pivs : (∑ k : Fin pivs.length, c k • B k) =
      vecOfPair F ω n (base.1 ^^^ kerAcc.1, base.2 ^^^ kerAcc.2) := by
    rw [hc_coeff, hsplit_fin, hfront_part, hker_part, ← vecOfPair_xor]
  have hfold_base : xorMask km base ker = (base.1 ^^^ kerAcc.1, base.2 ^^^ kerAcc.2) := by
    have hx := xorMask_xor_init km ker base (0, 0)
    simp only [Nat.xor_zero] at hx
    rw [hkerAcc_eq]
    simpa [ker] using hx
  have hy_vec : y = vecOfPair F ω n (base.1 ^^^ kerAcc.1, base.2 ^^^ kerAcc.2) := by
    rw [hy_sum, hsum_pivs]
  have hv := hall_spec i₀ j₀ bi0 bi1 bj0 bj1 km
  dsimp only at hv
  rw [hfold_base] at hv
  rcases hv with ⟨h0a, h0b⟩ | hwt
  · apply hy_ne
    dsimp only at h0a h0b
    rw [hy_vec, h0a, h0b, vecOfPair_zero]
  · rw [hy_vec] at hy_wt_lt
    have hnorm := hammingNorm_vecOfPair (F := F) (ω := ω) n
      (base.1 ^^^ kerAcc.1, base.2 ^^^ kerAcc.2)
    rw [hnorm] at hy_wt_lt
    omega

private theorem cyclicShift_map_cyclicQuot {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} [NeZero n] (M : Submodule (ZMod 2)[X] (PolyQuot F n)) :
    ∀ x ∈ (submoduleToZModSubmodule M).map
      ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap,
      TauCeti.cyclicShift F n x ∈ (submoduleToZModSubmodule M).map
        ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap := by
  intro x hx
  rcases Submodule.mem_map.mp hx with ⟨y, hyM, rfl⟩
  refine Submodule.mem_map.mpr ⟨(X : (ZMod 2)[X]) • y, M.smul_mem X hyM, ?_⟩
  apply (TauCeti.cyclicQuotLinearEquiv F n).injective
  simp only [LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
    TauCeti.cyclicQuotLinearEquiv_cyclicShift, LinearEquiv.apply_symm_apply]
  rw [zmodPoly_smul_def, Polynomial.map_X, mkPolyQuot_apply]

private theorem cyclicShift_iterate_n_eq_self {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (w : Fin n → F) :
    (TauCeti.cyclicShift F n)^[n] w = w := by
  have hiter : ∀ k : ℕ, TauCeti.cyclicQuotLinearEquiv F n ((TauCeti.cyclicShift F n)^[k] w) =
      mkPolyQuot n (X ^ k) * TauCeti.cyclicQuotLinearEquiv F n w := by
    intro k
    induction k with
    | zero => simp [mkPolyQuot_apply]
    | succ k ih =>
      rw [Function.iterate_succ_apply', TauCeti.cyclicQuotLinearEquiv_cyclicShift, ih,
        pow_succ', mkPolyQuot_apply, map_mul, mul_assoc]
      rfl
  apply (TauCeti.cyclicQuotLinearEquiv F n).injective
  rw [hiter n]
  have hx1 : mkPolyQuot n (X ^ n : F[X]) = 1 :=
    ((mkPolyQuot_eq_iff (R := F) n (X ^ n) 1).mpr ⟨1, by ring⟩).trans (map_one _)
  rw [hx1, one_mul]

private theorem symplecticDual_cyclic {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} [NeZero n]
    {C : Submodule (ZMod 2) (Fin n → F)}
    (hC : ∀ w ∈ C, TauCeti.cyclicShift F n w ∈ C) :
    ∀ x ∈ symplecticDual 2 F ω n C, TauCeti.cyclicShift F n x ∈ symplecticDual 2 F ω n C := by
  intro x hx
  rw [mem_symplecticDual_iff_left] at hx ⊢
  intro w hw
  have hsh : ∀ k : ℕ, (TauCeti.cyclicShift F n)^[k] w ∈ C := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih => rw [Function.iterate_succ_apply']; exact hC _ ih
  let u := (TauCeti.cyclicShift F n)^[n - 1] w
  have hu : u ∈ C := hsh (n - 1)
  have hu_sh : TauCeti.cyclicShift F n u = w := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have heq : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
    calc
      TauCeti.cyclicShift F n u = (TauCeti.cyclicShift F n)^[(n - 1) + 1] w :=
        (Function.iterate_succ_apply' (TauCeti.cyclicShift F n) (n - 1) w).symm
      _ = (TauCeti.cyclicShift F n)^[n] w := by rw [heq]
      _ = w := cyclicShift_iterate_n_eq_self w
  calc
    symplecticForm 2 F ω n (TauCeti.cyclicShift F n x) w =
      symplecticForm 2 F ω n (TauCeti.cyclicShift F n x) (TauCeti.cyclicShift F n u) := by
        rw [hu_sh]
    _ = symplecticForm 2 F ω n x u := symplecticForm_cyclicShift 2 F ω n x u
    _ = 0 := hx u hu

private theorem neg_eq_self_zmod2_polyQuot (n : ℕ) (a : PolyQuot (ZMod 2) n) : -a = a := by
  have h2 : (2 : PolyQuot (ZMod 2) n) = 0 := by
    rw [← map_ofNat (mkPolyQuot n) 2,
      ← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2,
      show (2 : ZMod 2) = 0 from rfl, map_zero, map_zero]
  calc
    -a = -a + 2 * a := by rw [h2, zero_mul, add_zero]
    _ = a := by ring

private theorem rref_piv_lt {n dimV D m : ℕ} {pivs : List (ℕ × ℕ × ℕ)}
    (hwt : checkWeight2Bound n dimV D m pivs = true) :
    ∀ t ∈ pivs, t.2.1 < 2 ^ n ∧ t.2.2 < 2 ^ n := by
  have hwt' := hwt
  dsimp only [checkWeight2Bound] at hwt'
  simp only [Bool.and_eq_true] at hwt'
  have hr := hwt'.1.2
  dsimp only [checkRrefBasis] at hr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
  intro t ht
  have h1 := hr.1.2 t ht
  rw [Nat.shiftLeft_eq, one_mul] at h1
  exact ⟨h1.1.2, h1.2⟩

private theorem polyQuot_sub_eq_add {F : Type*} [Field F] [Algebra (ZMod 2) F] (n : ℕ)
    (u v : PolyQuot F n) : u - v = u + v := by
  have h2 : (2 : PolyQuot F n) = 0 := by
    rw [← map_ofNat (mkPolyQuot n) 2, ← map_ofNat (Polynomial.C : F →+* F[X]) 2,
      ← map_ofNat (algebraMap (ZMod 2) F) 2, show (2 : ZMod 2) = 0 from rfl,
      map_zero, map_zero, map_zero]
  calc
    u - v = u - v + 2 * v := by rw [h2, zero_mul, add_zero]
    _ = u + v := by ring

/-- Soundness of cyclic-projection RREF weight certificate for `symplecticDual` of a binary
additive cyclic code given by `(gExps, kExps, hExps)`. -/
theorem extendedMinDist_dual_ge_of_bool_cert {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n dimV D m : ℕ} [NeZero n]
    {gExps kExps hExps : List ℕ} {pivs : List (ℕ × ℕ × ℕ)}
    (hdim : Module.finrank (ZMod 2)
      ↥(symplecticDual 2 F ω n ((submoduleToZModSubmodule
          (polyTripleCode F ω n
            { g := polyOfExponents gExps, k := polyOfExponents kExps,
              h := polyOfExponents hExps })).map
          ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap)) =
      dimV)
    (hmem : checkDualBasisMem n gExps kExps hExps pivs = true)
    (hwt : checkWeight2Bound n dimV D m pivs = true) :
    (D : WithTop ℕ) ≤ extendedMinDist
      (symplecticDual 2 F ω n ((submoduleToZModSubmodule
          (polyTripleCode F ω n
            { g := polyOfExponents gExps, k := polyOfExponents kExps,
              h := polyOfExponents hExps })).map
          ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap) :
        Set (Fin n → F)) := by
  let C_poly := polyTripleCode F ω n
    { g := polyOfExponents gExps, k := polyOfExponents kExps, h := polyOfExponents hExps }
  let C : Submodule (ZMod 2) (Fin n → F) := (submoduleToZModSubmodule C_poly).map
    ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap
  change (D : WithTop ℕ) ≤ extendedMinDist (symplecticDual 2 F ω n C : Set (Fin n → F))
  have hn0 : n ≠ 0 := NeZero.ne n
  have hC_cyc : ∀ w ∈ C, TauCeti.cyclicShift F n w ∈ C := cyclicShift_map_cyclicQuot C_poly
  have hdual_cyc : ∀ x ∈ symplecticDual 2 F ω n C,
      TauCeti.cyclicShift F n x ∈ symplecticDual 2 F ω n C :=
    symplecticDual_cyclic hC_cyc
  have hrref := rref_piv_lt hwt
  have hmem_dual : ∀ t ∈ pivs, vecOfPair F ω n t.2 ∈ symplecticDual 2 F ω n C := by
    intro t ht
    rcases t with ⟨pb, lo, hi⟩
    have hmem' := hmem
    dsimp only [checkDualBasisMem] at hmem'
    rw [ite_eq_right (by simpa [beq_iff_eq] using hn0)] at hmem'
    simp only [List.all_eq_true, Bool.and_eq_true] at hmem'
    obtain ⟨hc1, hc2⟩ := hmem' (pb, lo, hi) ht
    have hz1 := mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod (n := n) hc1
    rw [ofNatPoly_xor, ofNatPoly_polyMulNat, ofNatPoly_polyMulNat, map_add, map_mul, map_mul,
      mkPolyQuot_ofNatPoly_polyInvNat, mkPolyQuot_ofNatPoly_polyInvNat] at hz1
    have horth1 : mkPolyQuot n (ofNatPoly hi) *
          polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat gExps))) -
        mkPolyQuot n (ofNatPoly lo) *
          polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat kExps))) = 0 := by
      rw [sub_eq_add_neg, neg_eq_self_zmod2_polyQuot]
      exact hz1
    have hz2 := mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod (n := n) hc2
    rw [ofNatPoly_polyMulNat, map_mul, mkPolyQuot_ofNatPoly_polyInvNat] at hz2
    have horth2 : mkPolyQuot n (ofNatPoly hi) *
          polyInvQuot n (mkPolyQuot n (ofNatPoly 0)) -
        mkPolyQuot n (ofNatPoly lo) *
          polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat hExps))) = 0 := by
      rw [ofNatPoly_zero, map_zero, map_zero, mul_zero, zero_sub, neg_eq_zero, hz2]
    have hfp1 := polySympForm_fpSpan_of_eq (F := F) (ω := ω) (n := n)
      lo hi (expsToNat gExps) (expsToNat kExps) horth1
    have hfp2 := polySympForm_fpSpan_of_eq (F := F) (ω := ω) (n := n)
      lo hi 0 (expsToNat hExps) horth2
    let v_poly := liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly lo)) +
      mkPolyQuot n (Polynomial.C ω) * liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly hi))
    have hv_eq : TauCeti.cyclicQuotLinearEquiv F n (vecOfPair F ω n (lo, hi)) = v_poly :=
      cyclicQuot_vecOfPair ω (hrref (pb, lo, hi) ht).1 (hrref (pb, lo, hi) ht).2
    rw [mem_symplecticDual_iff_left]
    intro w hwC
    rcases Submodule.mem_map.mp hwC with ⟨w_poly, hw_poly, rfl⟩
    have hw_sup : w_poly ∈ fpSpan (p := 2)
          (liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat gExps))) +
            mkPolyQuot n (Polynomial.C ω) *
              liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat kExps)))) ⊔
        fpSpan (p := 2) (liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly 0)) +
          mkPolyQuot n (Polynomial.C ω) *
            liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat hExps)))) := by
      simp only [liftPolyQuot2_mk, ofNatPoly_zero, ofNatPoly_expsToNat, map_zero, zero_add,
        ← map_mul, ← map_add]
      change w_poly ∈ C_poly at hw_poly
      dsimp only [C_poly] at hw_poly
      rwa [polyTripleCode_def] at hw_poly
    rcases Submodule.mem_sup.mp hw_sup with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    have h1 := hfp1 v_poly (Submodule.subset_span rfl) w₁ hw₁
    have h2 := hfp2 v_poly (Submodule.subset_span rfl) w₂ hw₂
    have hform : polySympForm 2 F ω n v_poly (w₁ + w₂) =
        symplecticForm 2 F ω n (vecOfPair F ω n (lo, hi))
          ((TauCeti.cyclicQuotLinearEquiv F n).symm (w₁ + w₂)) := by
      rw [polySympForm_apply, ← hv_eq, LinearEquiv.symm_apply_apply]
    change symplecticForm 2 F ω n (vecOfPair F ω n (lo, hi))
        ((TauCeti.cyclicQuotLinearEquiv F n).symm (w₁ + w₂)) = 0
    rw [← hform, map_add, h1, h2, add_zero]
  exact extendedMinDist_ge_of_span_weight2 hdual_cyc hdim hmem_dual hwt

/-- Soundness of cyclic-projection RREF weight certificate for `symplecticDual ⊔ C` of a binary
additive cyclic code given by `(gExps, kExps, hExps)` (`hExps = []`). -/
theorem extendedMinDist_sum_ge_of_bool_cert {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n dimV D m : ℕ} [NeZero n]
    {gExps kExps hExps : List ℕ} {sumCert : List (ℕ × ℕ × ℕ × ℕ)}
    (hdim : Module.finrank (ZMod 2)
      ↥(symplecticDual 2 F ω n ((submoduleToZModSubmodule
          (polyTripleCode F ω n
            { g := polyOfExponents gExps, k := polyOfExponents kExps,
              h := polyOfExponents hExps })).map
          ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap) ⊔
        ((submoduleToZModSubmodule
          (polyTripleCode F ω n
            { g := polyOfExponents gExps, k := polyOfExponents kExps,
              h := polyOfExponents hExps })).map
          ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap)) =
      dimV)
    (hmem : checkSumBasisMem n gExps kExps hExps sumCert = true)
    (hwt : checkWeight2Bound n dimV D m (sumCert.map fun t ↦ (t.1, t.2.1, t.2.2.1)) = true) :
    (D : WithTop ℕ) ≤ extendedMinDist
      (((symplecticDual 2 F ω n ((submoduleToZModSubmodule
          (polyTripleCode F ω n
            { g := polyOfExponents gExps, k := polyOfExponents kExps,
              h := polyOfExponents hExps })).map
          ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap) ⊔
        ((submoduleToZModSubmodule
          (polyTripleCode F ω n
            { g := polyOfExponents gExps, k := polyOfExponents kExps,
              h := polyOfExponents hExps })).map
          ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap) :
          Submodule (ZMod 2) (Fin n → F)) : Set (Fin n → F))) := by
  let C_poly := polyTripleCode F ω n
    { g := polyOfExponents gExps, k := polyOfExponents kExps, h := polyOfExponents hExps }
  let C : Submodule (ZMod 2) (Fin n → F) := (submoduleToZModSubmodule C_poly).map
    ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap
  change (D : WithTop ℕ) ≤ extendedMinDist
    (((symplecticDual 2 F ω n C ⊔ C : Submodule (ZMod 2) (Fin n → F)) : Set (Fin n → F)))
  have hn0 : n ≠ 0 := NeZero.ne n
  have hC_cyc : ∀ w ∈ C, TauCeti.cyclicShift F n w ∈ C := cyclicShift_map_cyclicQuot C_poly
  have hdual_cyc : ∀ x ∈ symplecticDual 2 F ω n C,
      TauCeti.cyclicShift F n x ∈ symplecticDual 2 F ω n C :=
    symplecticDual_cyclic hC_cyc
  have hsum_cyc : ∀ x ∈ symplecticDual 2 F ω n C ⊔ C,
      TauCeti.cyclicShift F n x ∈ symplecticDual 2 F ω n C ⊔ C := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨d, hd, c, hc, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hdual_cyc d hd) (hC_cyc c hc)
  let pivs := sumCert.map fun t ↦ (t.1, t.2.1, t.2.2.1)
  have hrref := rref_piv_lt hwt
  have hmem' := hmem
  dsimp only [checkSumBasisMem] at hmem'
  rw [ite_eq_right (by simpa [beq_iff_eq] using hn0)] at hmem'
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hmem'
  obtain ⟨hh_nil, hall⟩ := hmem'
  have hmem_sum : ∀ t ∈ pivs, vecOfPair F ω n t.2 ∈ symplecticDual 2 F ω n C ⊔ C := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨⟨pb, lo, hi, aMask⟩, hcert_mem, rfl⟩
    have ⟨hlo_lt, hhi_lt⟩ := hrref (pb, lo, hi) ht
    have hc := hall (pb, lo, hi, aMask) hcert_mem
    dsimp only at hc
    let dLo := lo ^^^ polyMulNat aMask (expsToNat gExps)
    let dHi := hi ^^^ polyMulNat aMask (expsToNat kExps)
    have hz := mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod (n := n) hc
    rw [ofNatPoly_xor, ofNatPoly_polyMulNat, ofNatPoly_polyMulNat, map_add, map_mul, map_mul,
      mkPolyQuot_ofNatPoly_polyInvNat, mkPolyQuot_ofNatPoly_polyInvNat] at hz
    have horth : mkPolyQuot n (ofNatPoly dHi) *
          polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat gExps))) -
        mkPolyQuot n (ofNatPoly dLo) *
          polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat kExps))) = 0 := by
      rw [sub_eq_add_neg, neg_eq_self_zmod2_polyQuot]
      exact hz
    have hfp := polySympForm_fpSpan_of_eq (F := F) (ω := ω) (n := n)
      dLo dHi (expsToNat gExps) (expsToNat kExps) horth
    let gen1 : PolyQuot F n :=
      liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat gExps))) +
        mkPolyQuot n (Polynomial.C ω) *
          liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat kExps)))
    have hgen1_eq : gen1 =
        mkPolyQuot n ((polyOfExponents gExps).map (algebraMap (ZMod 2) F) +
          Polynomial.C ω * (polyOfExponents kExps).map (algebraMap (ZMod 2) F)) := by
      dsimp only [gen1]
      rw [liftPolyQuot2_mk, liftPolyQuot2_mk, ofNatPoly_expsToNat, ofNatPoly_expsToNat,
        ← map_mul, ← map_add]
    have hC_eq : C_poly = fpSpan (p := 2) gen1 := by
      dsimp only [C_poly]
      rw [polyTripleCode_def, hh_nil, polyOfExponents_nil, Polynomial.map_zero, mul_zero,
        map_zero, hgen1_eq]
      have hbot : fpSpan (p := 2) (0 : PolyQuot F n) = ⊥ := by ext z; simp [fpSpan_def]
      rw [hbot, sup_bot_eq]
    let c_a_poly : PolyQuot F n := (ofNatPoly aMask : (ZMod 2)[X]) • gen1
    have hca_mem_poly : c_a_poly ∈ C_poly :=
      hC_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    let c_a : Fin n → F :=
      ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap c_a_poly
    have hca_mem : c_a ∈ C := Submodule.mem_map.mpr ⟨c_a_poly, hca_mem_poly, rfl⟩
    let d_vec : Fin n → F := vecOfPair F ω n (lo, hi) - c_a
    have hsum_eq : vecOfPair F ω n (lo, hi) = d_vec + c_a := (sub_add_cancel _ _).symm
    have hca_eq : c_a_poly =
        liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (polyMulNat aMask (expsToNat gExps)))) +
          mkPolyQuot n (Polynomial.C ω) *
            liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (polyMulNat aMask (expsToNat kExps)))) := by
      dsimp only [c_a_poly, gen1]
      rw [zmodPoly_smul_def, mul_add, ← mul_assoc]
      simp only [liftPolyQuot2_mk, ofNatPoly_polyMulNat, map_mul]
      ring
    have hd_poly : TauCeti.cyclicQuotLinearEquiv F n d_vec =
        liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly dLo)) +
          mkPolyQuot n (Polynomial.C ω) * liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly dHi)) := by
      rw [show d_vec = vecOfPair F ω n (lo, hi) - c_a from rfl, map_sub,
        cyclicQuot_vecOfPair ω hlo_lt hhi_lt]
      have hca_q : TauCeti.cyclicQuotLinearEquiv F n c_a = c_a_poly :=
        (TauCeti.cyclicQuotLinearEquiv F n).apply_symm_apply c_a_poly
      rw [hca_q, hca_eq]
      have hsub : ∀ x y' : ℕ, liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly x)) -
          liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly y')) =
          liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (x ^^^ y'))) := fun x y' ↦ by
        rw [polyQuot_sub_eq_add, ← map_add, ← map_add, ← ofNatPoly_xor]
      rw [← hsub lo (polyMulNat aMask (expsToNat gExps)),
        ← hsub hi (polyMulNat aMask (expsToNat kExps))]
      ring
    have hd_dual : d_vec ∈ symplecticDual 2 F ω n C := by
      rw [mem_symplecticDual_iff_left]
      intro w hwC
      rcases Submodule.mem_map.mp hwC with ⟨w_poly, hw_poly, rfl⟩
      have hw_gen1 : w_poly ∈ fpSpan (p := 2) gen1 := hC_eq ▸ (hw_poly : w_poly ∈ C_poly)
      have h0 := hfp _ (Submodule.subset_span rfl) w_poly hw_gen1
      rw [← hd_poly, polySympForm_apply, LinearEquiv.symm_apply_apply] at h0; exact h0
    rw [hsum_eq]; exact Submodule.add_mem_sup hd_dual hca_mem
  exact extendedMinDist_ge_of_span_weight2 hsum_cyc hdim hmem_sum hwt

end MinDistCert

end Papers.arxiv_2301_00753
