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

public import Papers.arxiv_2301_00753.CanonicalDecomposition
public import Papers.arxiv_2301_00753.SymplecticDualClassification

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Computable Binary Polynomial Arithmetic and Dimension Certificates

Computable `Nat`-bitmask polynomial arithmetic over `ZMod 2`, decision-checkers for Section 5
worked examples/tables, and verified dimension certificates (`finrank_polyTripleCode_of_bool_cert`).
-/

public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

section BinaryPolyNats

/-- Convert a `Bool` to `ZMod 2`. -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

@[simp]
theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl

@[simp]
theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

/-- Interpret a natural number `m` as a binary polynomial `∑ i, bit_i(m) * X^i` over `ZMod 2`. -/
@[expose] noncomputable def ofNatPoly (m : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (Nat.log2 m + 1),
    if Nat.testBit m i then (X : (ZMod 2)[X]) ^ i else 0

theorem coeff_ofNatPoly (m i : ℕ) :
    (ofNatPoly m).coeff i = if m.testBit i then 1 else 0 := by
  rw [ofNatPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ j,
      (if m.testBit j then (X : (ZMod 2)[X]) ^ j else 0).coeff i =
        if j = i then (if m.testBit i then 1 else 0) else 0 := by
    intro j
    by_cases h1 : m.testBit j <;> by_cases h2 : j = i
    · subst h2; simp [h1]
    · rw [ite_eq_left h1, ite_eq_right h2, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm h2)]
    · subst h2; simp [h1]
    · rw [ite_eq_right h1, ite_eq_right h2, Polynomial.coeff_zero]
  simp_rw [hterm]
  by_cases hi : i ∈ Finset.range (Nat.log2 m + 1)
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right hj) (fun h ↦ absurd hi h),
      ite_eq_left rfl]
  · have hge : Nat.log2 m + 1 ≤ i := by simpa [Finset.mem_range] using hi
    have hpow : m < 2 ^ (Nat.log2 m + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self Nat.one_lt_two m
    have hlt : m < 2 ^ i := lt_of_lt_of_le hpow (Nat.pow_le_pow_right Nat.two_pos hge)
    have hf : m.testBit i = false := Nat.testBit_lt_two_pow hlt
    rw [Finset.sum_eq_zero (fun j hj ↦ ite_eq_right (fun (h : j = i) ↦ hi (h ▸ hj))), hf]
    rfl

@[simp]
theorem ofNatPoly_zero : ofNatPoly 0 = 0 := by
  ext i; simp [coeff_ofNatPoly]

@[simp]
theorem ofNatPoly_one : ofNatPoly 1 = 1 := by
  ext i
  rw [coeff_ofNatPoly, Polynomial.coeff_one]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have hlt : (1 : ℕ) < 2 ^ (i + 1) :=
      calc
        (1 : ℕ) < 2 ^ 1 := by decide
        _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ (Nat.zero_le i))
    rw [Nat.testBit_lt_two_pow hlt]
    simp

theorem ofNatPoly_xor (a b : ℕ) : ofNatPoly (a ^^^ b) = ofNatPoly a + ofNatPoly b := by
  ext i
  simp only [coeff_ofNatPoly, Polynomial.coeff_add, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem ofNatPoly_shiftLeft (a k : ℕ) : ofNatPoly (a <<< k) = X ^ k * ofNatPoly a := by
  ext i
  rw [coeff_ofNatPoly, Polynomial.coeff_X_pow_mul', Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · simp [h, coeff_ofNatPoly]
  · simp [h]

theorem ofNatPoly_div2_step (a : ℕ) :
    ofNatPoly a = Polynomial.C (boolToZMod2 (a % 2 == 1)) + X * ofNatPoly (a / 2) := by
  ext i
  cases i with
  | zero =>
    rw [coeff_ofNatPoly, Nat.testBit_zero, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, add_zero]
    cases h : (a % 2 == 1) <;> simp_all [boolToZMod2]
  | succ i =>
    rw [coeff_ofNatPoly, Nat.testBit_succ, Polynomial.coeff_add, Polynomial.coeff_C_succ,
      zero_add, Polynomial.coeff_X_mul, coeff_ofNatPoly]

theorem natDegree_ofNatPoly {a : ℕ} (ha : a ≠ 0) : (ofNatPoly a).natDegree = Nat.log2 a := by
  have hle : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
  have hlt : a < 2 ^ (Nat.log2 a + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two a
  have hdiv : a / 2 ^ Nat.log2 a = 1 := by
    refine le_antisymm ?_ (Nat.div_pos hle (pow_pos Nat.two_pos _))
    have hlt2 : a < 2 ^ Nat.log2 a * 2 := by
      calc
        a < 2 ^ (Nat.log2 a + 1) := hlt
        _ = 2 ^ Nat.log2 a * 2 := by rw [pow_succ]
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt2)
  have hbit : a.testBit (Nat.log2 a) = true := by
    change (1 &&& (a >>> Nat.log2 a) != 0) = true
    rw [Nat.shiftRight_eq_div_pow, hdiv]
    rfl
  have htop : (ofNatPoly a).coeff (Nat.log2 a) ≠ 0 := by
    rw [coeff_ofNatPoly, hbit]
    decide
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_ofNatPoly]
    have hN_lt : a < 2 ^ N :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right Nat.two_pos hN)
    rw [Nat.testBit_lt_two_pow hN_lt]
    rfl
  · exact Polynomial.le_natDegree_of_ne_zero htop

/-- Convert a list of exponents into a `Nat` bitmask. -/
@[expose] def expsToNat (exps : List ℕ) : ℕ :=
  exps.foldl (fun acc k ↦ acc ^^^ (1 <<< k)) 0

/-- Polynomial over `ZMod 2` built from a list of exponents. -/
noncomputable def polyOfExponents (exps : List ℕ) : (ZMod 2)[X] :=
  (exps.map fun i ↦ (X : (ZMod 2)[X]) ^ i).sum

theorem polyOfExponents_def (exps : List ℕ) :
    polyOfExponents exps = (exps.map fun i ↦ (X : (ZMod 2)[X]) ^ i).sum := by
  unfold polyOfExponents
  rfl

theorem ofNatPoly_expsToNat (exps : List ℕ) :
    ofNatPoly (expsToNat exps) = polyOfExponents exps := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      ofNatPoly (l.foldl (fun a k ↦ a ^^^ (1 <<< k)) acc) =
        ofNatPoly acc + (l.map fun i ↦ (X : (ZMod 2)[X]) ^ i).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons k l ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ofNatPoly_xor,
        ofNatPoly_shiftLeft, ofNatPoly_one, mul_one]
      ring
  simpa [expsToNat, polyOfExponents] using hfold exps 0

private theorem ofNatPoly_split (a S : ℕ) :
    ofNatPoly a = ofNatPoly (a % 2 ^ S) + X ^ S * ofNatPoly (a / 2 ^ S) := by
  ext i
  rw [coeff_ofNatPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_ofNatPoly]
  by_cases h : S ≤ i
  · have hlt : i < S → False := Nat.not_lt.mpr h
    rw [Nat.testBit_mod_two_pow, decide_eq_false hlt, Bool.false_and]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, h, coeff_ofNatPoly,
      Nat.testBit_div_two_pow, Nat.sub_add_cancel h]
  · have hi : i < S := Nat.lt_of_not_ge h
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, ite_eq_right h, add_zero]

private theorem lt_two_pow_two_pow_log2 (a : ℕ) :
    a < 2 ^ (2 ^ (Nat.log2 (Nat.log2 a + 1) + 1)) := by
  have h1 : a < 2 ^ (Nat.log2 a + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two a
  have h2 : Nat.log2 a + 1 < 2 ^ (Nat.log2 (Nat.log2 a + 1) + 1) := by
    nth_rw 2 [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two (Nat.log2 a + 1)
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.two_pos (le_of_lt h2))

/-- Divide-and-conquer binary polynomial multiplication over `ZMod 2` (depth `O(log deg)`). -/
@[expose] def polyMulNatTree : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a % 2 == 1 then b else 0
  | k + 1, a, b =>
    if a == 0 then 0 else
    let S := 1 <<< k
    let mask := 1 <<< S
    polyMulNatTree k (a % mask) b ^^^ (polyMulNatTree k (a / mask) b <<< S)

/-- Bitwise polynomial multiplication over `ZMod 2`. -/
@[expose] def polyMulNat (a b : ℕ) : ℕ :=
  polyMulNatTree (Nat.log2 (Nat.log2 a + 1) + 1) a b

theorem ofNatPoly_polyMulNat (a b : ℕ) :
    ofNatPoly (polyMulNat a b) = ofNatPoly a * ofNatPoly b := by
  have haux : ∀ k a b, a < 2 ^ (2 ^ k) →
      ofNatPoly (polyMulNatTree k a b) = ofNatPoly a * ofNatPoly b := by
    intro k
    induction k with
    | zero =>
      intro a b ha
      have ha2 : a < 2 := by simpa using ha
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp [polyMulNatTree]
    | succ k ih =>
      intro a b ha
      dsimp only [polyMulNatTree]
      by_cases ha0 : a == 0
      · have ha' : a = 0 := beq_iff_eq.mp ha0
        subst ha'; simp
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
        have hS : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
        have hmask : (1 <<< (1 <<< k)) = 2 ^ (2 ^ k) := by rw [hS, Nat.shiftLeft_eq, one_mul]
        have hmod : a % (1 <<< (1 <<< k)) < 2 ^ (2 ^ k) := by
          rw [hmask]; exact Nat.mod_lt _ (pow_pos Nat.two_pos _)
        have hdiv : a / (1 <<< (1 <<< k)) < 2 ^ (2 ^ k) := by
          rw [hmask]
          have ha' : a < 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
            rwa [← pow_add, ← mul_two, ← pow_succ]
          exact Nat.div_lt_of_lt_mul ha'
        rw [ofNatPoly_xor, ofNatPoly_shiftLeft, ih _ _ hmod, ih _ _ hdiv, hmask, hS]
        conv_rhs => rw [ofNatPoly_split a (2 ^ k)]
        ring
  exact haux _ a b (lt_two_pow_two_pow_log2 a)

/-- Unverified polynomial Euclidean division over `ZMod 2` on `Nat` bitmasks. -/
@[expose] def polyDivModNatFuel : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, _, q => (q, a)
  | fuel + 1, a, b, q =>
    if b == 0 || a < b then (q, a)
    else
      let shift := Nat.log2 a - Nat.log2 b
      polyDivModNatFuel fuel (a ^^^ (b <<< shift)) b (q ^^^ (1 <<< shift))

/-- Unverified polynomial Euclidean division returning `(quotient, remainder)`. -/
@[expose] def polyDivModNat (a b : ℕ) : ℕ × ℕ :=
  polyDivModNatFuel (Nat.log2 a + 2) a b 0

/-- Unverified extended Euclidean algorithm returning `(gcd, u, v)` on `Nat` bitmasks. -/
@[expose] def polyXgcdNatFuel :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, r0, _, s0, _, t0, _ => (r0, s0, t0)
  | fuel + 1, r0, r1, s0, s1, t0, t1 =>
    if r1 == 0 then (r0, s0, t0)
    else
      let (q, r2) := polyDivModNat r0 r1
      polyXgcdNatFuel fuel r1 r2 s1 (s0 ^^^ polyMulNat q s1)
        t1 (t0 ^^^ polyMulNat q t1)

/-- Unverified extended Euclidean algorithm for `Nat`-bitmask polynomials. -/
@[expose] def polyXgcdNat (a b : ℕ) : ℕ × ℕ × ℕ :=
  polyXgcdNatFuel (Nat.log2 a + Nat.log2 b + 4) a b 1 0 0 1

/-- Divide-and-conquer helper for `polyInvQuot` on `Nat` bitmasks (depth `O(log deg)`). -/
@[expose] def polyInvNatTree (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, off, a => if a % 2 == 1 then (1 <<< ((n - off % n) % n)) else 0
  | k + 1, off, a =>
    if a == 0 then 0 else
    let S := 1 <<< k
    let mask := 1 <<< S
    polyInvNatTree n k off (a % mask) ^^^ polyInvNatTree n k (off + S) (a / mask)

/-- Polynomial reciprocal `P(X⁻¹) mod (X^n - 1)` on `Nat` bitmasks. -/
@[expose] def polyInvNat (n a : ℕ) : ℕ :=
  polyInvNatTree n (Nat.log2 (Nat.log2 a + 1) + 1) 0 a

private theorem mkPolyQuot_X_pow_sub_one_pow {R : Type*} [CommRing R] (n k : ℕ) [NeZero n] :
    (mkPolyQuot (R := R) n (X ^ (n - 1))) ^ k =
      mkPolyQuot (R := R) n (X ^ ((n - k % n) % n)) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hinv_x : mkPolyQuot (R := R) n (X ^ (n - 1)) * mkPolyQuot n X = 1 := by
    rw [← map_mul, ← pow_succ, Nat.sub_add_cancel hn_pos]
    exact ((mkPolyQuot_eq_iff (R := R) n (X ^ n) 1).mpr ⟨1, by ring⟩).trans (map_one _)
  have hpow : ∀ m : ℕ, (mkPolyQuot (R := R) n (X ^ (n - 1))) ^ m *
      (mkPolyQuot (R := R) n X) ^ m = 1 := by
    intro m
    rw [← mul_pow, hinv_x, one_pow]
  have hdm : n * (k / n) + k % n = k := Nat.div_add_mod k n
  have hsum_mod : (n - k % n) % n + k =
      n * (k / n + if k % n = 0 then 0 else 1) := by
    have hlt := Nat.mod_lt k hn_pos
    by_cases h0 : k % n = 0
    · simp only [h0, tsub_zero, Nat.mod_self, zero_add, ↓reduceIte, add_zero]
      omega
    · have hlt2 : n - k % n < n := by omega
      rw [Nat.mod_eq_of_lt hlt2, ite_eq_right h0, mul_add, mul_one]
      omega
  have hmul : mkPolyQuot (R := R) n (X ^ ((n - k % n) % n)) *
      (mkPolyQuot (R := R) n X) ^ k = 1 := by
    rw [← map_pow, ← map_mul, ← pow_add, hsum_mod, pow_mul, map_pow]
    have h1 : mkPolyQuot (R := R) n (X ^ n) = 1 :=
      ((mkPolyQuot_eq_iff (R := R) n (X ^ n) 1).mpr ⟨1, by ring⟩).trans (map_one _)
    rw [h1, one_pow]
  have hmul_eq : (mkPolyQuot (R := R) n (X ^ (n - 1))) ^ k * (mkPolyQuot (R := R) n X) ^ k =
      mkPolyQuot (R := R) n (X ^ ((n - k % n) % n)) * (mkPolyQuot (R := R) n X) ^ k :=
    (hpow k).trans hmul.symm
  have hcancel := congrArg (· * (mkPolyQuot (R := R) n (X ^ (n - 1))) ^ k) hmul_eq
  have hcomm : ∀ a : PolyQuot R n,
      (a * (mkPolyQuot n X) ^ k) * (mkPolyQuot n (X ^ (n - 1))) ^ k = a := by
    intro a
    rw [mul_assoc, mul_comm ((mkPolyQuot n X) ^ k), hpow k, mul_one]
  rwa [hcomm, hcomm] at hcancel

theorem mkPolyQuot_ofNatPoly_polyInvNat (n : ℕ) [NeZero n] (a : ℕ) :
    mkPolyQuot n (ofNatPoly (polyInvNat n a)) = polyInvQuot n (mkPolyQuot n (ofNatPoly a)) := by
  have haux : ∀ k off a, a < 2 ^ (2 ^ k) →
      mkPolyQuot n (ofNatPoly (polyInvNatTree n k off a)) =
        (mkPolyQuot (R := ZMod 2) n (X ^ (n - 1))) ^ off *
          polyInvQuot n (mkPolyQuot n (ofNatPoly a)) := by
    intro k
    induction k with
    | zero =>
      intro off a ha
      have ha2 : a < 2 := by simpa using ha
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · simp [polyInvNatTree]
      · simp only [polyInvNatTree, Nat.one_mod, beq_self_eq_true, ↓reduceIte,
          ofNatPoly_shiftLeft, ofNatPoly_one, mul_one, map_one]
        exact (mkPolyQuot_X_pow_sub_one_pow n off).symm
    | succ k ih =>
      intro off a ha
      dsimp only [polyInvNatTree]
      by_cases ha0 : a == 0
      · have ha' : a = 0 := beq_iff_eq.mp ha0
        subst ha'; simp
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
        have hS : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
        have hmask : (1 <<< (1 <<< k)) = 2 ^ (2 ^ k) := by rw [hS, Nat.shiftLeft_eq, one_mul]
        have hmod : a % (1 <<< (1 <<< k)) < 2 ^ (2 ^ k) := by
          rw [hmask]; exact Nat.mod_lt _ (pow_pos Nat.two_pos _)
        have hdiv : a / (1 <<< (1 <<< k)) < 2 ^ (2 ^ k) := by
          rw [hmask]
          have ha' : a < 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
            rwa [← pow_add, ← mul_two, ← pow_succ]
          exact Nat.div_lt_of_lt_mul ha'
        rw [ofNatPoly_xor, map_add, ih _ _ hmod, ih _ _ hdiv, hmask, hS, pow_add]
        conv_rhs => rw [ofNatPoly_split a (2 ^ k)]
        simp only [map_add, map_mul, map_pow, polyInvQuot_mk_X]
        ring
  simpa [polyInvNat] using haux _ 0 a (lt_two_pow_two_pow_log2 a)

end BinaryPolyNats

section CertificateChecks

/-- Check `dim_{𝔽_2}(polyTripleCode F4 ω n ⟨g, k, h⟩) = dimVal` via a two-step extended-GCD
certificate. -/
@[expose] def checkDimCert (n : ℕ) (gExps kExps hExps : List ℕ) (dimVal : ℕ) : Bool :=
  if n == 0 then false else
  let xn := expsToNat [0, n]
  let g := expsToNat gExps
  let k := expsToNat kExps
  let h := expsToNat hExps
  let (d1, u1, v1) := polyXgcdNat g xn
  let G := (polyDivModNat xn d1).1
  let qg := (polyDivModNat g d1).1
  let Gk := polyMulNat G k
  let (gkh, a, b) := polyXgcdNat Gk h
  let (d2, u2', w2) := polyXgcdNat gkh xn
  let u2 := polyMulNat u2' a
  let v2 := polyMulNat u2' b
  let qx := (polyDivModNat xn d2).1
  let qk := (polyDivModNat Gk d2).1
  let qh := (polyDivModNat h d2).1
  (polyMulNat d1 G == xn) &&
  (polyMulNat d1 qg == g) &&
  ((polyMulNat u1 g ^^^ polyMulNat v1 xn) == d1) &&
  (polyMulNat d2 qx == xn) &&
  (polyMulNat d2 qk == Gk) &&
  (polyMulNat d2 qh == h) &&
  (((polyMulNat u2 Gk ^^^ polyMulNat v2 h) ^^^ polyMulNat w2 xn) == d2) &&
  ((n - Nat.log2 d1) + (n - Nat.log2 d2) == dimVal)

/-- Check `P ≡ 0 (mod X^n - 1)` using `polyDivModNat` quotient witness. -/
@[expose] def checkZeroMod (xn p : ℕ) : Bool :=
  let q := (polyDivModNat p xn).1
  polyMulNat q xn == p

/-- Check `P ≡ R (mod X^n - 1)`. -/
@[expose] def checkModEq (xn p r : ℕ) : Bool :=
  checkZeroMod xn (p ^^^ r)

/-- Check `e(C) = 0` when `h = 0`: verifies `g * k(X⁻¹) + k * g(X⁻¹) ≡ 0 (mod X^n - 1)`. -/
@[expose] def checkSelfOrthogonalCert (n : ℕ) (gExps kExps hExps : List ℕ) : Bool :=
  if n == 0 then false else
  let xn := expsToNat [0, n]
  let g := expsToNat gExps
  let k := expsToNat kExps
  hExps.isEmpty &&
  checkZeroMod xn (polyMulNat g (polyInvNat n k) ^^^ polyMulNat k (polyInvNat n g))

/-- Check `D ≤ C ⊓ C^{⊥_s}` and `dim D = dimD` from explicit generator/representation
witnesses. -/
@[expose] def checkSubcodeDualCert (n : ℕ)
    (gExps kExps hExps gpExps kpExps hpExps a1Exps b1Exps a2Exps b2Exps : List ℕ)
    (dimD : ℕ) : Bool :=
  if n == 0 then false else
  let xn := expsToNat [0, n]
  let g := expsToNat gExps
  let k := expsToNat kExps
  let h := expsToNat hExps
  let gp := expsToNat gpExps
  let kp := expsToNat kpExps
  let hp := expsToNat hpExps
  let a1 := expsToNat a1Exps
  let b1 := expsToNat b1Exps
  let a2 := expsToNat a2Exps
  let b2 := expsToNat b2Exps
  checkDimCert n gpExps kpExps hpExps dimD &&
  checkModEq xn (polyMulNat a1 g) gp &&
  checkModEq xn (polyMulNat a1 k ^^^ polyMulNat b1 h) kp &&
  checkZeroMod xn (polyMulNat a2 g) &&
  checkModEq xn (polyMulNat a2 k ^^^ polyMulNat b2 h) hp &&
  checkZeroMod xn (polyMulNat kp (polyInvNat n g) ^^^ polyMulNat gp (polyInvNat n k)) &&
  checkZeroMod xn (polyMulNat gp (polyInvNat n h)) &&
  checkZeroMod xn (polyMulNat hp (polyInvNat n g))

/-- Compute reduced representative modulo `xn` and return its constant coefficient `Bool`. -/
@[expose] def sympPairDot (n : ℕ) (xn g k h : ℕ)
    (uv₁ uv₂ : List ℕ × List ℕ) : Option Bool :=
  let u₁ := expsToNat uv₁.1
  let v₁ := expsToNat uv₁.2
  let u₂ := expsToNat uv₂.1
  let v₂ := expsToNat uv₂.2
  let p₁ := polyMulNat u₁ g
  let q₁ := polyMulNat u₁ k ^^^ polyMulNat v₁ h
  let p₂ := polyMulNat u₂ g
  let q₂ := polyMulNat u₂ k ^^^ polyMulNat v₂ h
  let prod := polyMulNat q₁ (polyInvNat n p₂) ^^^ polyMulNat p₁ (polyInvNat n q₂)
  let (q, r) := polyDivModNat prod xn
  if ((polyMulNat q xn ^^^ r) == prod) && (r == 0 || Nat.log2 r < n) then
    some (r % 2 == 1)
  else
    none

/-- Verify that a list of `2 * m` pairs `(uᵢ, vᵢ)` spans `m` orthogonal hyperbolic pairs in
`C`. -/
@[expose] def checkHyperbolicPairs (n : ℕ) (gExps kExps hExps : List ℕ)
    (pairs : List (List ℕ × List ℕ)) : Bool :=
  if n == 0 then false else
  (pairs.length % 2 == 0) &&
  let xn := expsToNat [0, n]
  let g := expsToNat gExps
  let k := expsToNat kExps
  let h := expsToNat hExps
  let idx := List.range pairs.length
  idx.all fun i ↦ idx.all fun j ↦
    match pairs[i]?, pairs[j]? with
    | some p₁, some p₂ =>
      let expected : Bool := (i / 2 == j / 2) && (i != j)
      sympPairDot n xn g k h p₁ p₂ == some expected
    | _, _ => false

end CertificateChecks

section DimensionProofs

theorem xn_ofNatPoly_eq (n : ℕ) :
    ofNatPoly (expsToNat [0, n]) = (X ^ n - 1 : (ZMod 2)[X]) := by
  rw [ofNatPoly_expsToNat, polyOfExponents]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero]
  have hneg : (-1 : (ZMod 2)[X]) = 1 := by
    rw [← map_one (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]), ← map_neg,
      show (-1 : ZMod 2) = 1 from rfl]
  rw [sub_eq_add_neg, hneg, add_comm]

theorem mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod {n : ℕ} {p : ℕ}
    (h : checkZeroMod (expsToNat [0, n]) p = true) :
    mkPolyQuot n (ofNatPoly p) = 0 := by
  dsimp only [checkZeroMod] at h
  have heq := congrArg ofNatPoly (beq_iff_eq.mp h)
  rw [ofNatPoly_polyMulNat, xn_ofNatPoly_eq] at heq
  rw [mkPolyQuot_eq_zero_iff]
  exact ⟨_, heq.symm.trans (mul_comm _ _)⟩

theorem mkPolyQuot_ofNatPoly_eq_of_checkModEq {n : ℕ} {p r : ℕ}
    (h : checkModEq (expsToNat [0, n]) p r = true) :
    mkPolyQuot n (ofNatPoly p) = mkPolyQuot n (ofNatPoly r) := by
  have hz := mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod (n := n) h
  rw [ofNatPoly_xor, map_add] at hz
  have hsub := eq_neg_of_add_eq_zero_left hz
  have hneg : -(mkPolyQuot n (ofNatPoly r)) = mkPolyQuot n (ofNatPoly r) := by
    have h2 : (2 : PolyQuot (ZMod 2) n) = 0 := by
      rw [← map_ofNat (mkPolyQuot n) 2,
        ← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2,
        show (2 : ZMod 2) = 0 from rfl, map_zero, map_zero]
    calc
      -(mkPolyQuot n (ofNatPoly r)) =
          -(mkPolyQuot n (ofNatPoly r)) + 2 * mkPolyQuot n (ofNatPoly r) := by
        rw [h2, zero_mul, add_zero]
      _ = mkPolyQuot n (ofNatPoly r) := by ring
  rwa [hneg] at hsub

theorem polyOfExponents_nil : polyOfExponents [] = 0 := by
  simp [polyOfExponents]

theorem checkSelfOrthogonalCert_spec {n : ℕ} (hn0 : n ≠ 0) {gExps kExps hExps : List ℕ}
    (hchk : checkSelfOrthogonalCert n gExps kExps hExps = true) :
    hExps = [] ∧
      checkZeroMod (expsToNat [0, n])
        (polyMulNat (expsToNat gExps) (polyInvNat n (expsToNat kExps)) ^^^
          polyMulNat (expsToNat kExps) (polyInvNat n (expsToNat gExps))) = true := by
  have hne_b : (n == 0) = false := beq_false_of_ne hn0
  dsimp only [checkSelfOrthogonalCert] at hchk
  rw [hne_b] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact hchk

theorem checkSubcodeDualCert_spec {n : ℕ} (hn0 : n ≠ 0)
    {gExps kExps hExps gpExps kpExps hpExps a1Exps b1Exps a2Exps b2Exps : List ℕ} {dimD : ℕ}
    (hchk : checkSubcodeDualCert n gExps kExps hExps gpExps kpExps hpExps
      a1Exps b1Exps a2Exps b2Exps dimD = true) :
    checkDimCert n gpExps kpExps hpExps dimD = true ∧
      checkModEq (expsToNat [0, n])
        (polyMulNat (expsToNat a1Exps) (expsToNat gExps)) (expsToNat gpExps) = true ∧
      checkModEq (expsToNat [0, n])
        (polyMulNat (expsToNat a1Exps) (expsToNat kExps) ^^^
          polyMulNat (expsToNat b1Exps) (expsToNat hExps))
        (expsToNat kpExps) = true ∧
      checkZeroMod (expsToNat [0, n])
        (polyMulNat (expsToNat a2Exps) (expsToNat gExps)) = true ∧
      checkModEq (expsToNat [0, n])
        (polyMulNat (expsToNat a2Exps) (expsToNat kExps) ^^^
          polyMulNat (expsToNat b2Exps) (expsToNat hExps))
        (expsToNat hpExps) = true ∧
      checkZeroMod (expsToNat [0, n])
        (polyMulNat (expsToNat kpExps) (polyInvNat n (expsToNat gExps)) ^^^
          polyMulNat (expsToNat gpExps) (polyInvNat n (expsToNat kExps))) = true ∧
      checkZeroMod (expsToNat [0, n])
        (polyMulNat (expsToNat gpExps) (polyInvNat n (expsToNat hExps))) = true ∧
      checkZeroMod (expsToNat [0, n])
        (polyMulNat (expsToNat hpExps) (polyInvNat n (expsToNat gExps))) = true := by
  have hne_b : (n == 0) = false := beq_false_of_ne hn0
  dsimp only [checkSubcodeDualCert] at hchk
  rw [hne_b] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hdimD, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨hdimD, h1, h2, h3, h4, h5, h6, h7⟩

theorem sympPairDot_spec {n : ℕ} {xn g k h : ℕ}
    {uv₁ uv₂ : List ℕ × List ℕ} {b : Bool}
    (hs : sympPairDot n xn g k h uv₁ uv₂ = some b) :
    let u₁ := expsToNat uv₁.1
    let v₁ := expsToNat uv₁.2
    let u₂ := expsToNat uv₂.1
    let v₂ := expsToNat uv₂.2
    let p₁ := polyMulNat u₁ g
    let q₁ := polyMulNat u₁ k ^^^ polyMulNat v₁ h
    let p₂ := polyMulNat u₂ g
    let q₂ := polyMulNat u₂ k ^^^ polyMulNat v₂ h
    let prod := polyMulNat q₁ (polyInvNat n p₂) ^^^ polyMulNat p₁ (polyInvNat n q₂)
    let qr := polyDivModNat prod xn
    ((polyMulNat qr.1 xn ^^^ qr.2) == prod) = true ∧
      (qr.2 == 0 || decide (Nat.log2 qr.2 < n)) = true ∧ (qr.2 % 2 == 1) = b := by
  dsimp only [sympPairDot] at hs
  split_ifs at hs with hprod
  simp only [Bool.and_eq_true, beq_iff_eq] at hprod
  exact ⟨beq_iff_eq.mpr hprod.1, hprod.2, Option.some_inj.mp hs⟩

theorem checkHyperbolicPairs_spec {n : ℕ} (hn0 : n ≠ 0) {gExps kExps hExps : List ℕ}
    {pairs : List (List ℕ × List ℕ)}
    (hchk : checkHyperbolicPairs n gExps kExps hExps pairs = true) :
    pairs.length % 2 = 0 ∧
      ∀ i j : Fin pairs.length,
        sympPairDot n (expsToNat [0, n]) (expsToNat gExps)
          (expsToNat kExps) (expsToNat hExps) pairs[i.1] pairs[j.1] =
          some ((i.1 / 2 == j.1 / 2) && (i.1 != j.1)) := by
  have hne_b : (n == 0) = false := beq_false_of_ne hn0
  dsimp only [checkHyperbolicPairs] at hchk
  rw [hne_b] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hchk
  refine ⟨hchk.1, fun i j ↦ ?_⟩
  have hhi := hchk.2 i.1 i.2 j.1 j.2
  simp only [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2] at hhi
  exact beq_iff_eq.mp hhi

/-- Ring lift `PolyQuot (ZMod 2) n →+* PolyQuot F n`. -/
@[expose] noncomputable def liftPolyQuot2 (F : Type*) [Field F] [Algebra (ZMod 2) F] (n : ℕ) :
    PolyQuot (ZMod 2) n →+* PolyQuot F n :=
  Ideal.Quotient.lift (Ideal.span {X ^ n - 1})
    ((Ideal.Quotient.mk (Ideal.span {X ^ n - 1})).comp
      (Polynomial.mapRingHom (algebraMap (ZMod 2) F))) (by
      intro P hP
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨Q, rfl⟩
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))

theorem liftPolyQuot2_mk {F : Type*} [Field F] [Algebra (ZMod 2) F] (n : ℕ)
    (P : (ZMod 2)[X]) :
    liftPolyQuot2 F n (mkPolyQuot n P) = mkPolyQuot n (P.map (algebraMap (ZMod 2) F)) := rfl

private theorem coeff_finset_sum_fin {k : ℕ} (s : Finset (Fin k)) (f : Fin k → (ZMod 2)[X])
    (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [ha]

private theorem finrank_span_singleton_polyQuot {n : ℕ} [NeZero n] (d Q : (ZMod 2)[X])
    (hfac : d * Q = X ^ n - 1) :
    Module.finrank (ZMod 2)
      ((Ideal.span {mkPolyQuot n d} : Ideal (PolyQuot (ZMod 2) n)).restrictScalars (ZMod 2)) =
      Q.natDegree := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hxn_ne : (X ^ n - 1 : (ZMod 2)[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1 : ZMod 2) hn0).ne_zero
  have hd_ne : d ≠ 0 := fun h ↦ hxn_ne (by simpa [h] using hfac.symm)
  have hQ_ne : Q ≠ 0 := fun h ↦ hxn_ne (by simpa [h] using hfac.symm)
  let M := (Ideal.span {mkPolyQuot n d} : Ideal (PolyQuot (ZMod 2) n)).restrictScalars (ZMod 2)
  let toPoly : (Fin Q.natDegree → ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X] :=
    { toFun := fun c ↦ ∑ j : Fin Q.natDegree, Polynomial.C (c j) * X ^ (j : ℕ)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, Polynomial.algebraMap_eq]
        ring }
  have htoPoly_deg : ∀ c, (toPoly c).natDegree < Q.natDegree ∨ toPoly c = 0 := by
    intro c
    by_cases hc : toPoly c = 0
    · exact Or.inr hc
    · left
      have hpos : 0 < Q.natDegree := Nat.pos_of_ne_zero fun hq0 ↦ hc (by
        simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hq0 ▸ j))
      have hle : (toPoly c).natDegree ≤ Q.natDegree - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
        dsimp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk]
        rw [coeff_finset_sum_fin]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : N ≠ j.1 := by omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      omega
  have hmem_M : ∀ R : (ZMod 2)[X], mkPolyQuot n (R * d) ∈ M := by
    intro R
    change mkPolyQuot n (R * d) ∈ (Ideal.span {mkPolyQuot n d} : Ideal (PolyQuot (ZMod 2) n))
    rw [Ideal.mem_span_singleton]
    exact ⟨mkPolyQuot n R, by rw [← map_mul, mul_comm]⟩
  let L : (Fin Q.natDegree → ZMod 2) →ₗ[ZMod 2] M :=
    { toFun := fun c ↦ ⟨mkPolyQuot n (toPoly c * d), hmem_M (toPoly c)⟩
      map_add' := fun c₁ c₂ ↦ by
        ext; simp [map_add, add_mul]
      map_smul' := fun a c ↦ by
        ext
        simp only [SetLike.val_smul]
        change mkPolyQuot n (toPoly (a • c) * d) = a • mkPolyQuot n (toPoly c * d)
        rw [map_smul, Algebra.smul_def, Polynomial.algebraMap_eq, mul_assoc, map_mul,
          Algebra.smul_def]
        rfl }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc0 : mkPolyQuot n (toPoly c * d) = 0 := congrArg Subtype.val hc
    rw [mkPolyQuot_eq_zero_iff, ← hfac, mul_comm d Q] at hc0
    have hdvd : Q ∣ toPoly c := by
      rcases hc0 with ⟨U, hU⟩
      exact ⟨U, mul_right_cancel₀ hd_ne (by linear_combination hU)⟩
    have hzero : toPoly c = 0 := by
      rcases htoPoly_deg c with hlt | hz
      · exact Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hlt
      · exact hz
    ext j
    have hcoeff := congrArg (fun P : (ZMod 2)[X] ↦ P.coeff j.1) hzero
    dsimp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk] at hcoeff
    rw [coeff_finset_sum_fin, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hcoeff
    · intro i _ hij
      have hne : (j : ℕ) ≠ i := fun h ↦ hij (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hL_surj : Function.Surjective L := by
    rintro ⟨y, hy⟩
    change y ∈ (Ideal.span {mkPolyQuot n d} : Ideal (PolyQuot (ZMod 2) n)) at hy
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨q, rfl⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hP_smul : mkPolyQuot n d * mkPolyQuot n P = mkPolyQuot n (P * d) := by
      rw [← map_mul, mul_comm]
    let R := P % Q
    have hR_deg : R.natDegree < Q.natDegree ∨ R = 0 := by
      by_cases hQ0 : Q.natDegree = 0
      · right
        have hq_c : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
        have hnz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        have hq1 : Q.coeff 0 = 1 := hnz _ (fun hc0 ↦ hQ_ne (by rw [hq_c, hc0, map_zero]))
        have hq_one : Q = 1 := by rw [hq_c, hq1, map_one]
        dsimp only [R]
        rw [hq_one]
        simp
      · left
        exact Polynomial.natDegree_mod_lt P hQ0
    have hR_sum : toPoly (fun j ↦ R.coeff j.1) = R := by
      rcases hR_deg with hlt | hz
      · ext m
        dsimp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk]
        rw [coeff_finset_sum_fin]
        by_cases hm : m < Q.natDegree
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro i _ him
            have hne : m ≠ (i : ℕ) := fun h ↦ him (Fin.ext h.symm)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
          · intro hi; exact absurd (Finset.mem_univ _) hi
        · rw [Finset.sum_eq_zero]
          · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          · intro i _
            have hne : m ≠ (i : ℕ) := fun h ↦ hm (h ▸ i.2)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · rw [hz]
        dsimp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk]
        simp
    refine ⟨fun j ↦ R.coeff j.1, Subtype.ext ?_⟩
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hR_sum]
    change mkPolyQuot n (R * d) = mkPolyQuot n d * mkPolyQuot n P
    rw [hP_smul, mkPolyQuot_eq_iff]
    refine ⟨-(P / Q), ?_⟩
    have hdiv : Q * (P / Q) + P % Q = P := EuclideanDomain.div_add_mod P Q
    calc
      R * d - P * d = (R - P) * d := by ring
      _ = -(Q * (P / Q)) * d := by linear_combination d * hdiv
      _ = (X ^ n - 1) * -(P / Q) := by rw [← hfac]; ring
  let eqv := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  rw [← eqv.finrank_eq, Module.finrank_fin_fun]

private noncomputable def pairLiftMap {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (ω : F) (n : ℕ) :
    PolyQuot (ZMod 2) n × PolyQuot (ZMod 2) n →ₗ[ZMod 2] PolyQuot F n :=
  { toFun := fun ab ↦
      liftPolyQuot2 F n ab.1 + mkPolyQuot n (Polynomial.C ω) * liftPolyQuot2 F n ab.2
    map_add' := fun a b ↦ by simp [map_add]; ring
    map_smul' := fun c a ↦ by
      have hlift_smul : ∀ (r : ZMod 2) (x : PolyQuot (ZMod 2) n),
          liftPolyQuot2 F n (r • x) = r • liftPolyQuot2 F n x := by
        intro r x
        obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hr : (r • mkPolyQuot n P : PolyQuot (ZMod 2) n) =
            mkPolyQuot n (Polynomial.C r) * mkPolyQuot n P := by
          rw [Algebra.smul_def]; rfl
        change liftPolyQuot2 F n (r • mkPolyQuot n P) =
          r • liftPolyQuot2 F n (mkPolyQuot n P)
        rw [hr, map_mul, liftPolyQuot2_mk, Polynomial.map_C, Algebra.smul_def]
        rfl
      simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
      rw [hlift_smul, hlift_smul, smul_add, mul_smul_comm] }

private theorem polyTripleCode_eq_map_pair {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] (n : ℕ) [NeZero n] (g k h : (ZMod 2)[X]) :
    let φ := pairLiftMap ω n
    let M : Submodule (PolyQuot (ZMod 2) n) (PolyQuot (ZMod 2) n × PolyQuot (ZMod 2) n) :=
      Submodule.span (PolyQuot (ZMod 2) n) {(mkPolyQuot n g, mkPolyQuot n k), (0, mkPolyQuot n h)}
    Function.Injective φ ∧
      submoduleToZModSubmodule (polyTripleCode F ω n { g := g, k := k, h := h }) =
        (M.restrictScalars (ZMod 2)).map φ := by
  intro φ M
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    obtain ⟨A₀, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨B₀, rfl⟩ := Ideal.Quotient.mk_surjective b
    let A := A₀ % (X ^ n - 1)
    let B := B₀ % (X ^ n - 1)
    have hn0 : n ≠ 0 := NeZero.ne n
    have hA_eq : Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) A₀ = mkPolyQuot n A := by
      change mkPolyQuot n A₀ = mkPolyQuot n A
      rw [mkPolyQuot_eq_iff]
      have hdiv := EuclideanDomain.div_add_mod A₀ (X ^ n - 1)
      refine ⟨A₀ / (X ^ n - 1), ?_⟩
      linear_combination -hdiv
    have hB_eq : Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) B₀ = mkPolyQuot n B := by
      change mkPolyQuot n B₀ = mkPolyQuot n B
      rw [mkPolyQuot_eq_iff]
      have hdiv := EuclideanDomain.div_add_mod B₀ (X ^ n - 1)
      refine ⟨B₀ / (X ^ n - 1), ?_⟩
      linear_combination -hdiv
    rw [hA_eq, hB_eq] at hab ⊢
    dsimp only [φ, pairLiftMap, LinearMap.coe_mk, AddHom.coe_mk] at hab
    rw [liftPolyQuot2_mk, liftPolyQuot2_mk, ← map_mul, ← map_add, mkPolyQuot_eq_zero_iff] at hab
    have hdeg_xn : (X ^ n - 1 : F[X]).natDegree = n := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)
    have hxn_deg : (X ^ n - 1 : (ZMod 2)[X]).natDegree = n := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : (ZMod 2))
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hA_deg : A.natDegree < n := by
      rw [← hxn_deg]; exact Polynomial.natDegree_mod_lt A₀ (by rw [hxn_deg]; omega)
    have hB_deg : B.natDegree < n := by
      rw [← hxn_deg]; exact Polynomial.natDegree_mod_lt B₀ (by rw [hxn_deg]; omega)
    have hsum_deg : (A.map (algebraMap (ZMod 2) F) +
        Polynomial.C ω * B.map (algebraMap (ZMod 2) F)).natDegree < n ∨
        A.map (algebraMap (ZMod 2) F) +
          Polynomial.C ω * B.map (algebraMap (ZMod 2) F) = 0 := by
      by_cases h0 : A.map (algebraMap (ZMod 2) F) +
          Polynomial.C ω * B.map (algebraMap (ZMod 2) F) = 0
      · exact Or.inr h0
      · left
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact (Polynomial.natDegree_map_le).trans_lt hA_deg
        · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
            ((Polynomial.natDegree_map_le).trans_lt hB_deg)
    have hpoly0 : A.map (algebraMap (ZMod 2) F) +
        Polynomial.C ω * B.map (algebraMap (ZMod 2) F) = 0 := by
      rcases hsum_deg with hlt | hz
      · exact Polynomial.eq_zero_of_dvd_of_natDegree_lt hab (by rwa [hdeg_xn])
      · exact hz
    have hAB0 : A = 0 ∧ B = 0 := by
      have hcoeff : ∀ i, A.coeff i = 0 ∧ B.coeff i = 0 := by
        intro i
        have hc := congrArg (fun P : F[X] ↦ P.coeff i) hpoly0
        simp only [Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C_mul,
          Polynomial.coeff_zero] at hc
        have hlin := Fintype.linearIndependent_iff.mp
          (QuadraticBasis.linearIndependent_one_ω (p := 2) (F := F) (ω := ω))
          ![A.coeff i, B.coeff i] (by
            rw [Fin.sum_univ_two]
            simpa [Algebra.smul_def, mul_comm] using hc)
        exact ⟨hlin 0, hlin 1⟩
      refine ⟨?_, ?_⟩
      · ext i; simp [(hcoeff i).1]
      · ext i; simp [(hcoeff i).2]
    rw [hAB0.1, hAB0.2, map_zero]
    rfl
  refine ⟨hinj, ?_⟩
  have hmem_iff : ∀ z : PolyQuot F n, z ∈ polyTripleCode F ω n { g := g, k := k, h := h } ↔
      ∃ P Q : (ZMod 2)[X],
        z = φ (mkPolyQuot n (P * g), mkPolyQuot n (P * k + Q * h)) := by
    intro z
    rw [polyTripleCode_def, Submodule.mem_sup]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨P, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨Q, rfl⟩
      refine ⟨P, Q, ?_⟩
      dsimp only [φ, pairLiftMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [liftPolyQuot2_mk, liftPolyQuot2_mk]
      simp only [zmodPoly_smul_def, mkPolyQuot_apply, Polynomial.map_mul, Polynomial.map_add,
        map_mul, map_add]
      ring
    · rintro ⟨P, Q, rfl⟩
      refine ⟨P • mkPolyQuot n (g.map (algebraMap (ZMod 2) F) +
          Polynomial.C ω * k.map (algebraMap (ZMod 2) F)),
        Submodule.smul_mem _ P (Submodule.subset_span rfl),
        Q • mkPolyQuot n (Polynomial.C ω * h.map (algebraMap (ZMod 2) F)),
        Submodule.smul_mem _ Q (Submodule.subset_span rfl), ?_⟩
      dsimp only [φ, pairLiftMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [liftPolyQuot2_mk, liftPolyQuot2_mk]
      simp only [zmodPoly_smul_def, mkPolyQuot_apply, Polynomial.map_mul, Polynomial.map_add,
        map_mul, map_add]
      ring
  have hM_iff : ∀ ab : PolyQuot (ZMod 2) n × PolyQuot (ZMod 2) n, ab ∈ M ↔
      ∃ P Q : (ZMod 2)[X], ab = (mkPolyQuot n (P * g), mkPolyQuot n (P * k + Q * h)) := by
    intro ab
    rw [show M = Submodule.span (PolyQuot (ZMod 2) n) {(mkPolyQuot n g, mkPolyQuot n k)} ⊔
        Submodule.span (PolyQuot (ZMod 2) n) {(0, mkPolyQuot n h)} by
      rw [← Submodule.span_union, Set.singleton_union]]
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨p, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv with ⟨q, rfl⟩
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨P, Q, Prod.ext ?_ ?_⟩ <;>
        simp [smul_eq_mul, map_mul, map_add]
    · rintro ⟨P, Q, rfl⟩
      refine ⟨mkPolyQuot n P • (mkPolyQuot n g, mkPolyQuot n k),
        Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        mkPolyQuot n Q • (0, mkPolyQuot n h),
        Submodule.smul_mem _ _ (Submodule.subset_span rfl), Prod.ext ?_ ?_⟩ <;>
        simp [smul_eq_mul, map_mul, map_add]
  ext z
  simp only [mem_submoduleToZModSubmodule, Submodule.mem_map, Submodule.restrictScalars_mem]
  constructor
  · intro hz
    obtain ⟨P, Q, rfl⟩ := (hmem_iff z).mp hz
    exact ⟨_, (hM_iff _).mpr ⟨P, Q, rfl⟩, rfl⟩
  · rintro ⟨ab, hab, rfl⟩
    obtain ⟨P, Q, rfl⟩ := (hM_iff ab).mp hab
    exact (hmem_iff _).mpr ⟨P, Q, rfl⟩

theorem finrank_polyTripleCode_of_bool_cert {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} [NeZero n]
    {gExps kExps hExps : List ℕ} {dimVal : ℕ}
    (hcert : checkDimCert n gExps kExps hExps dimVal = true) :
    Module.finrank (ZMod 2)
      (submoduleToZModSubmodule (polyTripleCode F ω n
        { g := polyOfExponents gExps, k := polyOfExponents kExps,
          h := polyOfExponents hExps })) =
      dimVal := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hne_b : (n == 0) = false := beq_false_of_ne hn0
  dsimp only [checkDimCert] at hcert
  rw [hne_b] at hcert
  simp only [Bool.false_eq_true, ↓reduceIte] at hcert
  set xn := expsToNat [0, n]
  set g := expsToNat gExps
  set k := expsToNat kExps
  set h := expsToNat hExps
  set x1 := polyXgcdNat g xn
  set d1 := x1.1
  set u1 := x1.2.1
  set v1 := x1.2.2
  set G := (polyDivModNat xn d1).1
  set qg := (polyDivModNat g d1).1
  set Gk := polyMulNat G k
  set x2 := polyXgcdNat Gk h
  set a := x2.2.1
  set b := x2.2.2
  set x3 := polyXgcdNat x2.1 xn
  set d2 := x3.1
  set u2' := x3.2.1
  set w2 := x3.2.2
  set u2 := polyMulNat u2' a
  set v2 := polyMulNat u2' b
  set qx := (polyDivModNat xn d2).1
  set qk := (polyDivModNat Gk d2).1
  set qh := (polyDivModNat h d2).1
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  rcases hcert with
    ⟨⟨⟨⟨⟨⟨⟨hd1G, hd1qg⟩, hbez1⟩, hd2qx⟩,
      hd2qk⟩, hd2qh⟩, hbez2⟩, hdim_eq⟩
  have heq1 : ofNatPoly d1 * ofNatPoly G = X ^ n - 1 := by
    have h1 := congrArg ofNatPoly hd1G
    rw [ofNatPoly_polyMulNat] at h1
    simpa [xn, xn_ofNatPoly_eq] using h1
  have heq_qg : ofNatPoly d1 * ofNatPoly qg = ofNatPoly g := by
    simpa [ofNatPoly_polyMulNat] using congrArg ofNatPoly hd1qg
  have heq_bez1 : ofNatPoly u1 * ofNatPoly g + ofNatPoly v1 * (X ^ n - 1) = ofNatPoly d1 := by
    have h1 := congrArg ofNatPoly hbez1
    rw [ofNatPoly_xor, ofNatPoly_polyMulNat, ofNatPoly_polyMulNat] at h1
    simpa [xn, xn_ofNatPoly_eq] using h1
  have heq2 : ofNatPoly d2 * ofNatPoly qx = X ^ n - 1 := by
    have h1 := congrArg ofNatPoly hd2qx
    rw [ofNatPoly_polyMulNat] at h1
    simpa [xn, xn_ofNatPoly_eq] using h1
  have heq_qk : ofNatPoly d2 * ofNatPoly qk = ofNatPoly G * ofNatPoly k := by
    simpa [Gk, ofNatPoly_polyMulNat] using congrArg ofNatPoly hd2qk
  have heq_qh : ofNatPoly d2 * ofNatPoly qh = ofNatPoly h := by
    simpa [ofNatPoly_polyMulNat] using congrArg ofNatPoly hd2qh
  have heq_bez2 : ofNatPoly u2 * (ofNatPoly G * ofNatPoly k) + ofNatPoly v2 * ofNatPoly h +
      ofNatPoly w2 * (X ^ n - 1) = ofNatPoly d2 := by
    have h1 := congrArg ofNatPoly hbez2
    rw [ofNatPoly_xor, ofNatPoly_xor, ofNatPoly_polyMulNat u2,
      ofNatPoly_polyMulNat v2, ofNatPoly_polyMulNat w2, ofNatPoly_polyMulNat G] at h1
    rw [show xn = expsToNat [0, n] from rfl, xn_ofNatPoly_eq] at h1
    exact h1
  have hxn_ne : (X ^ n - 1 : (ZMod 2)[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1 : ZMod 2) hn0).ne_zero
  have hd1_ne : ofNatPoly d1 ≠ 0 := fun hz ↦ hxn_ne (by simpa [hz] using heq1.symm)
  have hG_ne : ofNatPoly G ≠ 0 := fun hz ↦ hxn_ne (by simpa [hz] using heq1.symm)
  have hd2_ne : ofNatPoly d2 ≠ 0 := fun hz ↦ hxn_ne (by simpa [hz] using heq2.symm)
  have hqx_ne : ofNatPoly qx ≠ 0 := fun hz ↦ hxn_ne (by simpa [hz] using heq2.symm)
  have hdeg_xn : (X ^ n - 1 : (ZMod 2)[X]).natDegree = n := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : ZMod 2)
  have hdeg1 : (ofNatPoly d1).natDegree + (ofNatPoly G).natDegree = n := by
    rw [← Polynomial.natDegree_mul hd1_ne hG_ne, heq1, hdeg_xn]
  have hdeg2 : (ofNatPoly d2).natDegree + (ofNatPoly qx).natDegree = n := by
    rw [← Polynomial.natDegree_mul hd2_ne hqx_ne, heq2, hdeg_xn]
  have hd1_ne_nat : d1 ≠ 0 := fun hz ↦ hd1_ne (by rw [hz, ofNatPoly_zero])
  have hd2_ne_nat : d2 ≠ 0 := fun hz ↦ hd2_ne (by rw [hz, ofNatPoly_zero])
  have hd1_deg : (ofNatPoly d1).natDegree = Nat.log2 d1 := natDegree_ofNatPoly hd1_ne_nat
  have hd2_deg : (ofNatPoly d2).natDegree = Nat.log2 d2 := natDegree_ofNatPoly hd2_ne_nat
  have hcop : ofNatPoly u1 * ofNatPoly qg + ofNatPoly v1 * ofNatPoly G = 1 := by
    have hmul : ofNatPoly d1 * (ofNatPoly u1 * ofNatPoly qg + ofNatPoly v1 * ofNatPoly G) =
        ofNatPoly d1 * 1 := by
      calc
        ofNatPoly d1 * (ofNatPoly u1 * ofNatPoly qg + ofNatPoly v1 * ofNatPoly G) =
            ofNatPoly u1 * (ofNatPoly d1 * ofNatPoly qg) +
              ofNatPoly v1 * (ofNatPoly d1 * ofNatPoly G) := by ring
        _ = ofNatPoly u1 * ofNatPoly g + ofNatPoly v1 * (X ^ n - 1) := by rw [heq_qg, heq1]
        _ = ofNatPoly d1 * 1 := by rw [heq_bez1, mul_one]
    exact mul_left_cancel₀ hd1_ne hmul
  rw [← ofNatPoly_expsToNat gExps, ← ofNatPoly_expsToNat kExps, ← ofNatPoly_expsToNat hExps]
  obtain ⟨hinj, hmap⟩ :=
    polyTripleCode_eq_map_pair (F := F) (ω := ω) n (ofNatPoly g) (ofNatPoly k) (ofNatPoly h)
  let M : Submodule (PolyQuot (ZMod 2) n) (PolyQuot (ZMod 2) n × PolyQuot (ZMod 2) n) :=
    Submodule.span (PolyQuot (ZMod 2) n)
      {(mkPolyQuot n (ofNatPoly g), mkPolyQuot n (ofNatPoly k)),
        (0, mkPolyQuot n (ofNatPoly h))}
  change Module.finrank (ZMod 2) (submoduleToZModSubmodule _) = dimVal
  rw [hmap]
  change Module.finrank (ZMod 2) ↥((M.restrictScalars (ZMod 2)).map (pairLiftMap ω n)) = dimVal
  rw [(Submodule.equivMapOfInjective (pairLiftMap ω n) hinj
    (M.restrictScalars (ZMod 2))).symm.finrank_eq]
  let _ : FiniteDimensional (ZMod 2) (PolyQuot (ZMod 2) n) :=
    (TauCeti.cyclicQuotLinearEquiv (ZMod 2) n).finiteDimensional
  let fst : M.restrictScalars (ZMod 2) →ₗ[ZMod 2] PolyQuot (ZMod 2) n :=
    LinearMap.fst (ZMod 2) (PolyQuot (ZMod 2) n) (PolyQuot (ZMod 2) n) ∘ₗ
      (M.restrictScalars (ZMod 2)).subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker fst
  have hM_mem : ∀ ab, ab ∈ M ↔ ∃ P Q : (ZMod 2)[X],
      ab = (mkPolyQuot n (P * ofNatPoly g), mkPolyQuot n (P * ofNatPoly k + Q * ofNatPoly h)) := by
    intro ab
    rw [show M = Submodule.span (PolyQuot (ZMod 2) n)
          {(mkPolyQuot n (ofNatPoly g), mkPolyQuot n (ofNatPoly k))} ⊔
        Submodule.span (PolyQuot (ZMod 2) n) {(0, mkPolyQuot n (ofNatPoly h))} by
      rw [← Submodule.span_union, Set.singleton_union]]
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      rcases Submodule.mem_span_singleton.mp hs with ⟨p, rfl⟩
      rcases Submodule.mem_span_singleton.mp ht with ⟨q, rfl⟩
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨P, Q, Prod.ext (by simp [smul_eq_mul, map_mul])
        (by simp [smul_eq_mul, map_mul, map_add])⟩
    · rintro ⟨P, Q, rfl⟩
      exact ⟨mkPolyQuot n P • (mkPolyQuot n (ofNatPoly g), mkPolyQuot n (ofNatPoly k)),
        Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        mkPolyQuot n Q • (0, mkPolyQuot n (ofNatPoly h)),
        Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        Prod.ext (by simp [smul_eq_mul, map_mul])
          (by simp [smul_eq_mul, map_mul, map_add])⟩
  have hrange : LinearMap.range fst =
      (Ideal.span {mkPolyQuot n (ofNatPoly d1)} : Ideal (PolyQuot (ZMod 2) n)).restrictScalars
        (ZMod 2) := by
    ext x
    simp only [LinearMap.mem_range, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨⟨ab, hab⟩, rfl⟩
      obtain ⟨P, Q, rfl⟩ := (hM_mem ab).mp hab
      refine ⟨mkPolyQuot n (P * ofNatPoly qg), ?_⟩
      dsimp only [fst, LinearMap.coe_comp, Submodule.coe_subtype, LinearMap.fst_apply,
        Function.comp_apply]
      rw [← map_mul, ← mul_assoc, mul_comm (ofNatPoly d1), mul_assoc, heq_qg]
    · rintro ⟨q, rfl⟩
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hmem : (mkPolyQuot n ((Q * ofNatPoly u1) * ofNatPoly g),
          mkPolyQuot n ((Q * ofNatPoly u1) * ofNatPoly k + 0 * ofNatPoly h)) ∈ M :=
        (hM_mem _).mpr ⟨Q * ofNatPoly u1, 0, rfl⟩
      refine ⟨⟨_, hmem⟩, ?_⟩
      dsimp only [fst, LinearMap.coe_comp, Submodule.coe_subtype, LinearMap.fst_apply,
        Function.comp_apply]
      have hquot : mkPolyQuot n (ofNatPoly u1 * ofNatPoly g) = mkPolyQuot n (ofNatPoly d1) := by
        rw [mkPolyQuot_eq_iff]
        refine ⟨-(ofNatPoly v1), ?_⟩
        linear_combination heq_bez1
      rw [mul_assoc, map_mul, hquot, mul_comm]
      rfl
  have hker : LinearMap.ker fst ≃ₗ[ZMod 2]
      (Ideal.span {mkPolyQuot n (ofNatPoly d2)} : Ideal (PolyQuot (ZMod 2) n)).restrictScalars
        (ZMod 2) := by
    let snd : LinearMap.ker fst →ₗ[ZMod 2]
        (Ideal.span {mkPolyQuot n (ofNatPoly d2)} : Ideal (PolyQuot (ZMod 2) n)).restrictScalars
          (ZMod 2) :=
      { toFun := fun ⟨⟨ab, hab⟩, hfst⟩ ↦ ⟨ab.2, by
          change ab.2 ∈
            (Ideal.span {mkPolyQuot n (ofNatPoly d2)} : Ideal (PolyQuot (ZMod 2) n))
          rcases (hM_mem ab).mp hab with ⟨P, Q, rfl⟩
          have ha0 : mkPolyQuot n (P * ofNatPoly g) = 0 := hfst
          rw [mkPolyQuot_eq_zero_iff, ← heq1, ← heq_qg] at ha0
          rcases ha0 with ⟨U, hU⟩
          have hG_dvd : ofNatPoly G ∣ P * ofNatPoly qg :=
            ⟨U, mul_left_cancel₀ hd1_ne (by linear_combination hU)⟩
          rcases hG_dvd with ⟨R, hR⟩
          have hG_dvd_P : ofNatPoly G ∣ P := by
            refine ⟨P * ofNatPoly v1 + ofNatPoly u1 * R, ?_⟩
            calc
              P = P * (ofNatPoly u1 * ofNatPoly qg + ofNatPoly v1 * ofNatPoly G) := by
                rw [hcop, mul_one]
              _ = P * ofNatPoly v1 * ofNatPoly G + ofNatPoly u1 * (P * ofNatPoly qg) := by ring
              _ = P * ofNatPoly v1 * ofNatPoly G + ofNatPoly u1 * (ofNatPoly G * R) := by
                rw [hR]
              _ = ofNatPoly G * (P * ofNatPoly v1 + ofNatPoly u1 * R) := by ring
          rcases hG_dvd_P with ⟨S, rfl⟩
          rw [Ideal.mem_span_singleton]
          refine ⟨mkPolyQuot n (S * ofNatPoly qk + Q * ofNatPoly qh), ?_⟩
          dsimp only
          rw [← map_mul]
          congr 1
          calc
            (ofNatPoly G * S) * ofNatPoly k + Q * ofNatPoly h =
                S * (ofNatPoly d2 * ofNatPoly qk) + Q * (ofNatPoly d2 * ofNatPoly qh) := by
              rw [heq_qk, heq_qh]; ring
            _ = ofNatPoly d2 * (S * ofNatPoly qk + Q * ofNatPoly qh) := by ring⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine LinearEquiv.ofBijective snd ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨⟨⟨a, b⟩, hab⟩, hfst⟩ h0
      have ha0 : a = 0 := hfst
      have hb0 : b = 0 := congrArg Subtype.val h0
      exact Subtype.ext (Subtype.ext (Prod.ext ha0 hb0))
    · rintro ⟨y, hy⟩
      change y ∈ (Ideal.span {mkPolyQuot n (ofNatPoly d2)} : Ideal (PolyQuot (ZMod 2) n)) at hy
      rw [Ideal.mem_span_singleton] at hy
      rcases hy with ⟨s, rfl⟩
      obtain ⟨S, rfl⟩ := Ideal.Quotient.mk_surjective s
      have hS_smul : mkPolyQuot n (ofNatPoly d2) * mkPolyQuot n S =
          mkPolyQuot n ((S * ofNatPoly u2 * ofNatPoly G) * ofNatPoly k +
            (S * ofNatPoly v2) * ofNatPoly h) := by
        rw [← map_mul, mkPolyQuot_eq_iff]
        refine ⟨S * ofNatPoly w2, ?_⟩
        linear_combination -S * heq_bez2
      have hmem : (0, mkPolyQuot n (ofNatPoly d2) * mkPolyQuot n S) ∈ M := by
        rw [hS_smul]
        have hzero : mkPolyQuot n ((S * ofNatPoly u2 * ofNatPoly G) * ofNatPoly g) = 0 := by
          rw [mkPolyQuot_eq_zero_iff, ← heq1, ← heq_qg]
          exact ⟨S * ofNatPoly u2 * ofNatPoly qg, by ring⟩
        rw [← hzero]
        exact (hM_mem _).mpr ⟨S * ofNatPoly u2 * ofNatPoly G, S * ofNatPoly v2, rfl⟩
      exact ⟨⟨⟨_, hmem⟩, rfl⟩, Subtype.ext rfl⟩
  have hfin1 := finrank_span_singleton_polyQuot (ofNatPoly d1) (ofNatPoly G) heq1
  have hfin2 := finrank_span_singleton_polyQuot (ofNatPoly d2) (ofNatPoly qx) heq2
  rw [← hrk, hrange, hker.finrank_eq, hfin1, hfin2]
  omega

end DimensionProofs

end Papers.arxiv_2301_00753
