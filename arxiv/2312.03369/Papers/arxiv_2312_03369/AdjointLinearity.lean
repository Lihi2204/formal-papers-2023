module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bansal, Pramod Subramanyan, Satyadev
   Nandakumar, "Analysis of Linux-PRNG (Pseudo Random Number Generator)", arXiv:2312.03369,
   https://arxiv.org/abs/2312.03369. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03369.AdjointReduction

/-!
# `GF(2)` Inner Products, Adjoint Word Operators, and Packed Multi-Word Arithmetic

Establishes the `GF(2)` bilinear adjoint identities connecting the executable pure-`Nat` operators
in `AdjointReduction` (`twistAdjNat`, `twistInvAdjNat`, `rotAdjNat`, `rotWindowMask`, `getWNat`)
to the concrete `BitVec 32` mixing operations (`twistStep`, `twistStepInv`, `rotateWord`), plus
packed multi-word dot-product linearity (`dotHist_mul_condWordMask`).

## Main definitions

* `Papers.arxiv_2312_03369.xorRange`: finite `Bool` XOR fold over `0, ..., n - 1`.
* `Papers.arxiv_2312_03369.dotBV`: `GF(2)` bit inner product on `BitVec n`.
* `Papers.arxiv_2312_03369.getWBV`, `dotHist`: packed 32-bit word extraction and history inner
  product.
* `Papers.arxiv_2312_03369.condWordMask`: conditional word-slot bitmask builder unifying
  `midMask`, `frontMask`, and `backMask`.

## Main results

* `Papers.arxiv_2312_03369.dotBV_twistAdj`, `dotBV_twistInvAdj`, `dotBV_rotateWord`,
  `dotBV_setWidth_byte`, `dotBV_masked_window`: adjoint and masking identities.
* `Papers.arxiv_2312_03369.dotHist_mul_condWordMask`: exact expansion of packed word-mask
  multiplication under `dotHist`.
-/

public section

namespace Papers.arxiv_2312_03369

private lemma nat_xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private lemma nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
private lemma nat_shiftLeft_eq (a s : Nat) : Nat.shiftLeft a s = a <<< s := rfl
private lemma nat_shiftRight_eq (a s : Nat) : Nat.shiftRight a s = a >>> s := rfl

private lemma land_mask32 (x : Nat) : Nat.land x 0xffffffff = x % 2 ^ 32 :=
  Nat.and_two_pow_sub_one_eq_mod x 32

private lemma land_mask8 (x : Nat) : Nat.land x 0xff = x % 2 ^ 8 :=
  Nat.and_two_pow_sub_one_eq_mod x 8

private lemma land_mask1 (x : Nat) : Nat.land x 1 = x % 2 :=
  Nat.and_two_pow_sub_one_eq_mod x 1

private lemma land_zero_left (b : Nat) : Nat.land 0 b = 0 := Nat.zero_and b

private lemma mod2_beq_one (m : Nat) : (m % 2 == 1) = m.testBit 0 := by
  rw [Nat.testBit_zero]
  by_cases h : m % 2 = 1
  · simp [h]
  · have h0 : m % 2 = 0 := by omega
    simp [h0]

/-- XOR fold of `f 0, ..., f (n - 1)`. -/
def xorRange (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xorRange f n ^^ f n

/-- Base case `xorRange f 0 = false`. -/
@[simp] theorem xorRange_zero (f : Nat → Bool) : xorRange f 0 = false := by
  rfl

/-- Singleton case `xorRange f 1 = f 0`. -/
@[simp] theorem xorRange_one (f : Nat → Bool) : xorRange f 1 = f 0 := by
  simp [xorRange]

/-- Congruence of `xorRange` on `[0, n)`. -/
theorem xorRange_congr {f g : Nat → Bool} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : xorRange f n = xorRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorRange, ih (fun i hi ↦ h i (by omega)), h n (by omega)]

/-- XOR of `n` copies of `false` is `false`. -/
@[simp] theorem xorRange_false (n : Nat) : xorRange (fun _ ↦ false) n = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorRange, ih]

/-- Linearity of `xorRange` under pointwise `Bool.xor`. -/
theorem xorRange_xor (f g : Nat → Bool) (n : Nat) :
    xorRange (fun i ↦ f i ^^ g i) n = (xorRange f n ^^ xorRange g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorRange, ih]
    cases xorRange f n <;> cases xorRange g n <;> cases f n <;> cases g n <;> rfl

/-- Splitting `xorRange` over a sum `m + n`. -/
theorem xorRange_add (f : Nat → Bool) (m n : Nat) :
    xorRange f (m + n) = (xorRange f m ^^ xorRange (fun k ↦ f (m + k)) n) := by
  induction n with
  | zero => simp [xorRange]
  | succ n ih =>
    rw [← Nat.add_assoc, xorRange, ih, xorRange, Bool.xor_assoc]

/-- Splitting `xorRange` at any decomposition `m + n = k`. -/
theorem xorRange_split (f : Nat → Bool) {m n k : Nat} (h : m + n = k) :
    xorRange f k = (xorRange f m ^^ xorRange (fun i ↦ f (m + i)) n) := by
  subst h; exact xorRange_add f m n

/-- Evaluation of `xorRange` when all terms except index `k < n` are `false`. -/
theorem xorRange_single {f : Nat → Bool} {n k : Nat} (hk : k < n)
    (hzero : ∀ i, i < n → i ≠ k → f i = false) :
    xorRange f n = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [xorRange]
    by_cases hkn : k = n
    · subst hkn
      have h0 : xorRange f k = false := by
        rw [xorRange_congr (g := fun _ ↦ false) (fun i hi ↦ hzero i (by omega) (by omega)),
          xorRange_false]
      rw [h0, Bool.false_xor]
    · rw [hzero n (by omega) (Ne.symm hkn), Bool.xor_false]
      exact ih (by omega) (fun i hi hne ↦ hzero i (by omega) hne)

/-- `GF(2)` bit inner product of two `n`-bit vectors. -/
def dotBV {n : Nat} (a b : BitVec n) : Bool :=
  xorRange (fun i ↦ a.getLsbD i && b.getLsbD i) n

/-- Left-zero law for `dotBV`. -/
@[simp] theorem dotBV_zero_left {n : Nat} (b : BitVec n) : dotBV (0#n) b = false := by
  unfold dotBV
  rw [xorRange_congr (g := fun _ ↦ false) (fun i _ ↦ by simp), xorRange_false]

/-- Right-zero law for `dotBV`. -/
@[simp] theorem dotBV_zero_right {n : Nat} (a : BitVec n) : dotBV a (0#n) = false := by
  unfold dotBV
  rw [xorRange_congr (g := fun _ ↦ false) (fun i _ ↦ by simp), xorRange_false]

/-- Left-linearity of `dotBV` over bitwise XOR. -/
theorem dotBV_xor_left {n : Nat} (a₁ a₂ b : BitVec n) :
    dotBV (a₁ ^^^ a₂) b = (dotBV a₁ b ^^ dotBV a₂ b) := by
  unfold dotBV
  rw [← xorRange_xor]
  refine xorRange_congr fun i _ ↦ ?_
  simp only [BitVec.getLsbD_xor]
  cases a₁.getLsbD i <;> cases a₂.getLsbD i <;> cases b.getLsbD i <;> rfl

/-- Right-linearity of `dotBV` over bitwise XOR. -/
theorem dotBV_xor_right {n : Nat} (a b₁ b₂ : BitVec n) :
    dotBV a (b₁ ^^^ b₂) = (dotBV a b₁ ^^ dotBV a b₂) := by
  unfold dotBV
  rw [← xorRange_xor]
  refine xorRange_congr fun i _ ↦ ?_
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b₁.getLsbD i <;> cases b₂.getLsbD i <;> rfl

private lemma xorRange_testBit_fold (k x : Nat) :
    xorRange (fun i ↦ x.testBit i) (k + k) =
      xorRange (fun i ↦ (Nat.xor x (Nat.shiftRight x k)).testBit i) k := by
  rw [xorRange_add, ← xorRange_xor]
  refine xorRange_congr fun i _ ↦ ?_
  rw [nat_xor_eq, nat_shiftRight_eq, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm]

private lemma parity32_eq_xorRange (x : Nat) :
    (parity32 x == 1) = xorRange (fun i ↦ x.testBit i) 32 := by
  rw [parity32_eq]
  have h16 := xorRange_testBit_fold 16 x
  set x1 := Nat.xor x (Nat.shiftRight x 16)
  have h8 := xorRange_testBit_fold 8 x1
  set x2 := Nat.xor x1 (Nat.shiftRight x1 8)
  have h4 := xorRange_testBit_fold 4 x2
  set x3 := Nat.xor x2 (Nat.shiftRight x2 4)
  have h2 := xorRange_testBit_fold 2 x3
  set x4 := Nat.xor x3 (Nat.shiftRight x3 2)
  have h1 := xorRange_testBit_fold 1 x4
  set x5 := Nat.xor x4 (Nat.shiftRight x4 1)
  change (Nat.land x5 1 == 1) = xorRange (fun i ↦ x.testBit i) 32
  have hchain : xorRange (fun i ↦ x.testBit i) 32 = x5.testBit 0 := by
    rw [show (32 : Nat) = 16 + 16 by rfl, h16, show (16 : Nat) = 8 + 8 by rfl, h8,
      show (8 : Nat) = 4 + 4 by rfl, h4, show (4 : Nat) = 2 + 2 by rfl, h2,
      show (2 : Nat) = 1 + 1 by rfl, h1, xorRange_one]
  rw [hchain, land_mask1, mod2_beq_one]

private lemma parity32_land_eq_dotBV (a b : BitVec 32) :
    (parity32 (Nat.land a.toNat b.toNat) == 1) = dotBV a b := by
  rw [parity32_eq_xorRange]
  unfold dotBV
  refine xorRange_congr fun i _ ↦ ?_
  rw [nat_land_eq, Nat.testBit_and]
  rfl

/-- Range bound `twist1AdjNat a < 2^32`. -/
theorem twist1AdjNat_lt (a : Nat) : twist1AdjNat a < 2 ^ 32 := by
  rw [twist1AdjNat_eq, nat_xor_eq]
  have h1 : Nat.land (Nat.shiftLeft a 1) 0xffffffff < 2 ^ 32 := by
    rw [land_mask32]; exact Nat.mod_lt _ (by omega)
  have h2 : parity32 (Nat.land a 0xedb88320) < 2 ^ 32 := by
    rw [parity32_eq]; dsimp only; rw [land_mask1]; omega
  exact Nat.xor_lt_two_pow h1 h2

private lemma dotBV_twist1Adj (a b : BitVec 32) :
    dotBV (BitVec.ofNat 32 (twist1AdjNat a.toNat)) b = dotBV a (twistStep1 b) := by
  have hbit : ∀ i < 32,
      (BitVec.ofNat 32 (twist1AdjNat a.toNat)).getLsbD i =
        if i = 0 then dotBV a crc32ReflectedPoly else a.getLsbD (i - 1) := by
    intro i hi
    simp only [twist1AdjNat_eq, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      nat_xor_eq, Nat.testBit_xor, land_mask32, Nat.testBit_mod_two_pow,
      nat_shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hi0 : i = 0
    · subst hi0
      have hp := parity32_land_eq_dotBV a crc32ReflectedPoly
      have hpoly : crc32ReflectedPoly.toNat = 0xedb88320 := rfl
      rw [hpoly] at hp
      have hlt : parity32 (Nat.land a.toNat 0xedb88320) < 2 := by
        rw [parity32_eq]; dsimp only; rw [land_mask1]; exact Nat.mod_lt _ (by omega)
      simp only [↓reduceIte, show ¬ (0 : Nat) ≥ 1 by omega, decide_false, Bool.false_and,
        Bool.false_xor]
      rw [← hp, ← mod2_beq_one, Nat.mod_eq_of_lt hlt]
    · have hge : i ≥ 1 := by omega
      have hpar_zero : (parity32 (Nat.land a.toNat 0xedb88320)).testBit i = false := by
        have hlt : parity32 (Nat.land a.toNat 0xedb88320) < 2 ^ 1 := by
          rw [parity32_eq]; dsimp only; rw [land_mask1]; omega
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hge))
      rw [ite_eq_right hi0, decide_eq_true hge, Bool.true_and, hpar_zero, Bool.xor_false]
      rfl
  have hshift : dotBV a (b >>> 1) =
      xorRange (fun i ↦ a.getLsbD i && b.getLsbD (i + 1)) 31 := by
    unfold dotBV
    rw [xorRange_split _ (m := 31) (n := 1) rfl, xorRange_one]
    have h31 : (b >>> 1).getLsbD 31 = false := by
      rw [BitVec.getLsbD_ushiftRight]
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega)
        (by omega)))
    rw [Nat.add_zero, h31, Bool.and_false, Bool.xor_false]
    refine xorRange_congr fun i _ ↦ ?_
    rw [BitVec.getLsbD_ushiftRight, Nat.add_comm]
  have hlhs : dotBV (BitVec.ofNat 32 (twist1AdjNat a.toNat)) b =
      ((dotBV a crc32ReflectedPoly && b.getLsbD 0) ^^
        xorRange (fun i ↦ a.getLsbD i && b.getLsbD (i + 1)) 31) := by
    unfold dotBV
    rw [xorRange_split _ (m := 1) (n := 31) rfl, xorRange_one, hbit 0 (by omega), ite_eq_left rfl]
    congr 1
    refine xorRange_congr fun i hi ↦ ?_
    rw [hbit (1 + i) (by omega), ite_eq_right (by omega),
      show 1 + i - 1 = i by omega, Nat.add_comm 1 i]
  rw [hlhs, twistStep1_eq, dotBV_xor_right, hshift]
  by_cases hb : b.getLsbD 0 = true
  · rw [ite_eq_left hb, hb, Bool.and_true, Bool.xor_comm]
  · have hbf : b.getLsbD 0 = false := Bool.eq_false_iff.mpr hb
    rw [ite_eq_right hb, hbf, Bool.and_false, Bool.false_xor, dotBV_zero_right, Bool.xor_false]

/-- Adjoint identity for `twistStep`: `⟨twistAdjNat a, b⟩ = ⟨a, twistStep b⟩`. -/
theorem dotBV_twistAdj (a b : BitVec 32) :
    dotBV (BitVec.ofNat 32 (twistAdjNat a.toNat)) b = dotBV a (twistStep b) := by
  rw [twistAdjNat_eq, twistStep_eq_iter_twistStep1]
  have h1 : (BitVec.ofNat 32 (twist1AdjNat a.toNat)).toNat = twist1AdjNat a.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (twist1AdjNat_lt _)]
  have h2 : (BitVec.ofNat 32 (twist1AdjNat (twist1AdjNat a.toNat))).toNat =
      twist1AdjNat (twist1AdjNat a.toNat) := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (twist1AdjNat_lt _)]
  rw [← h2, dotBV_twist1Adj, ← h1, dotBV_twist1Adj, dotBV_twist1Adj]

private lemma twistStep1Inv_eq_xor (b : BitVec 32) :
    twistStep1Inv b = (b <<< 1) ^^^ (if b.getLsbD 31 then 0xdb710641#32 else 0#32) := by
  have hc : (crc32ReflectedPoly <<< 1) ||| 1#32 = 0xdb710641#32 := by decide
  by_cases hb : b.getLsbD 31 = true
  · rw [twistStep1Inv_eq, ite_eq_left hb, ite_eq_left hb]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true,
      Bool.true_and]
    rw [← hc]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have h1 : decide (i < 1) = false := decide_eq_false (by omega)
      have h1bit : (1#32 : BitVec 32).getLsbD i = false := by simp [hi, hi0]
      simp only [h1, h1bit, Bool.not_false, Bool.true_and, Bool.or_false]
  · rw [twistStep1Inv_eq, ite_eq_right hb, ite_eq_right hb, BitVec.xor_zero]

/-- Range bound `twist1InvAdjNat a < 2^32` whenever `a < 2^32`. -/
theorem twist1InvAdjNat_lt {a : Nat} (ha : a < 2 ^ 32) : twist1InvAdjNat a < 2 ^ 32 := by
  rw [twist1InvAdjNat_eq, nat_xor_eq]
  have h1 : Nat.shiftRight a 1 < 2 ^ 32 := by
    rw [nat_shiftRight_eq, Nat.shiftRight_eq_div_pow]; omega
  have h2 : (if parity32 (Nat.land a 0xdb710641) == 1 then 0x80000000 else 0) < 2 ^ 32 := by
    split_ifs <;> omega
  exact Nat.xor_lt_two_pow h1 h2

private lemma dotBV_twist1InvAdj (a b : BitVec 32) :
    dotBV (BitVec.ofNat 32 (twist1InvAdjNat a.toNat)) b = dotBV a (twistStep1Inv b) := by
  have hc_val : (0xdb710641#32 : BitVec 32).toNat = 0xdb710641 := rfl
  have hp := parity32_land_eq_dotBV a 0xdb710641#32
  rw [hc_val] at hp
  have hbit : ∀ i < 32,
      (BitVec.ofNat 32 (twist1InvAdjNat a.toNat)).getLsbD i =
        if i = 31 then dotBV a 0xdb710641#32 else a.getLsbD (i + 1) := by
    intro i hi
    simp only [twist1InvAdjNat_eq, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      nat_xor_eq, Nat.testBit_xor, nat_shiftRight_eq, Nat.testBit_shiftRight, Nat.add_comm]
    by_cases h31 : i = 31
    · subst h31
      have ha32 : a.toNat.testBit 32 = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega)
          (by omega)))
      rw [show (31 + 1 : Nat) = 32 by rfl, ha32, Bool.false_xor, ← hp, ite_eq_left rfl]
      split_ifs with h
      · rw [h]; decide
      · have hf : (parity32 (Nat.land a.toNat 0xdb710641) == 1) = false := by simpa using h
        rw [hf]; decide
    · have hbit0 : (if parity32 (Nat.land a.toNat 0xdb710641) == 1 then (0x80000000 : Nat)
          else 0).testBit i = false := by
        split_ifs
        · rw [show (0x80000000 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]
          simp [show 31 ≠ i by omega]
        · simp
      rw [hbit0, Bool.xor_false, ite_eq_right h31]
      rfl
  have hshift : dotBV a (b <<< 1) =
      xorRange (fun i ↦ a.getLsbD (i + 1) && b.getLsbD i) 31 := by
    unfold dotBV
    rw [xorRange_split _ (m := 1) (n := 31) rfl, xorRange_one]
    have h0 : (a.getLsbD 0 && (b <<< 1).getLsbD 0) = false := by simp
    rw [h0, Bool.false_xor]
    refine xorRange_congr fun i hi ↦ ?_
    rw [Nat.add_comm 1 i]
    simp only [BitVec.getLsbD_shiftLeft, show i + 1 < 32 by omega, decide_true, Bool.true_and,
      show ¬ i + 1 < 1 by omega, decide_false, Bool.not_false, show i + 1 - 1 = i by omega]
  have hlhs : dotBV (BitVec.ofNat 32 (twist1InvAdjNat a.toNat)) b =
      (xorRange (fun i ↦ a.getLsbD (i + 1) && b.getLsbD i) 31 ^^
        (dotBV a 0xdb710641#32 && b.getLsbD 31)) := by
    unfold dotBV
    rw [xorRange_split _ (m := 31) (n := 1) rfl, xorRange_one, Nat.add_zero, hbit 31 (by omega),
      ite_eq_left rfl]
    congr 1
    refine xorRange_congr fun i hi ↦ ?_
    rw [hbit i (by omega), ite_eq_right (by omega)]
  rw [hlhs, twistStep1Inv_eq_xor, dotBV_xor_right, hshift]
  by_cases hb : b.getLsbD 31 = true
  · rw [ite_eq_left hb, hb, Bool.and_true]
  · have hbf : b.getLsbD 31 = false := Bool.eq_false_iff.mpr hb
    rw [ite_eq_right hb, hbf, Bool.and_false, Bool.xor_false, dotBV_zero_right, Bool.xor_false]

/-- Adjoint identity for `twistStepInv`: `⟨twistInvAdjNat a, b⟩ = ⟨a, twistStepInv b⟩`. -/
theorem dotBV_twistInvAdj (a b : BitVec 32) :
    dotBV (BitVec.ofNat 32 (twistInvAdjNat a.toNat)) b = dotBV a (twistStepInv b) := by
  rw [twistInvAdjNat_eq, twistStepInv_eq]
  have h1lt : twist1InvAdjNat a.toNat < 2 ^ 32 := twist1InvAdjNat_lt a.isLt
  have h2lt : twist1InvAdjNat (twist1InvAdjNat a.toNat) < 2 ^ 32 := twist1InvAdjNat_lt h1lt
  have h1 : (BitVec.ofNat 32 (twist1InvAdjNat a.toNat)).toNat = twist1InvAdjNat a.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
  have h2 : (BitVec.ofNat 32 (twist1InvAdjNat (twist1InvAdjNat a.toNat))).toNat =
      twist1InvAdjNat (twist1InvAdjNat a.toNat) := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt]
  rw [← h2, dotBV_twist1InvAdj, ← h1, dotBV_twist1InvAdj, dotBV_twist1InvAdj]

private lemma ofNat_rol32Nat (a : BitVec 32) (s : Nat) :
    BitVec.ofNat 32 (rol32Nat a.toNat s) = rol32 a s := by
  have hs : s % 32 < 32 := Nat.mod_lt s (by omega)
  rw [rol32Nat_eq, rol32_eq]
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : s % 32 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_ofNat, hi, decide_true,
      Bool.true_and, land_mask32, Nat.testBit_mod_two_pow, BitVec.getLsbD_rotateLeft]
    simp [BitVec.getLsbD]
  · have hbeq : (s % 32 == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_ofNat, hi, decide_true,
      Bool.true_and, land_mask32, Nat.testBit_mod_two_pow, nat_lor_eq, Nat.testBit_or,
      nat_shiftLeft_eq, Nat.testBit_shiftLeft, nat_shiftRight_eq, Nat.testBit_shiftRight,
      BitVec.getLsbD_rotateLeft]
    by_cases hlt : i < s % 32
    · have hge : ¬ i ≥ s % 32 := by omega
      simp [hlt, hge, BitVec.getLsbD, Nat.add_comm]
    · have hge : i ≥ s % 32 := by omega
      have hhi : a.toNat.testBit (32 - s % 32 + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega)
          (by omega)))
      simp [hlt, hge, hhi, BitVec.getLsbD]

private lemma ofNat_ror32Nat (a : BitVec 32) (s : Nat) :
    BitVec.ofNat 32 (ror32Nat a.toNat s) = ror32 a s := by
  have hs : s % 32 < 32 := Nat.mod_lt s (by omega)
  rw [ror32Nat_eq, ror32_eq]
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : s % 32 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_ofNat, hi, decide_true,
      Bool.true_and, land_mask32, Nat.testBit_mod_two_pow, BitVec.getLsbD_rotateRight]
    simp [BitVec.getLsbD]
  · have hbeq : (s % 32 == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_ofNat, hi, decide_true,
      Bool.true_and, land_mask32, Nat.testBit_mod_two_pow, nat_lor_eq, Nat.testBit_or,
      nat_shiftLeft_eq, Nat.testBit_shiftLeft, nat_shiftRight_eq, Nat.testBit_shiftRight,
      BitVec.getLsbD_rotateRight]
    by_cases hlt : i < 32 - s % 32
    · have hge : ¬ i ≥ 32 - s % 32 := by omega
      simp [hlt, hge, BitVec.getLsbD]
    · have hge : i ≥ 32 - s % 32 := by omega
      have hhi : a.toNat.testBit (s % 32 + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega)
          (by omega)))
      simp [hlt, hge, hhi, BitVec.getLsbD]

/-- `rotAdjNat` implements `rotateWordInv` on `BitVec 32`. -/
theorem ofNat_rotAdjNat (mode : RotationMode) (a : BitVec 32) (s : Nat) :
    BitVec.ofNat 32 (rotAdjNat mode a.toNat s) = rotateWordInv mode a s := by
  cases mode
  · exact ofNat_ror32Nat a s
  · exact ofNat_rol32Nat a s

private lemma ofNat_rotWindowMask (mode : RotationMode) (s : Nat) :
    BitVec.ofNat 32 (rotWindowMask mode s) = rotateWord mode 0xff#32 s := by
  cases mode
  · exact ofNat_rol32Nat 0xff#32 s
  · exact ofNat_ror32Nat 0xff#32 s

/-- Range bound `rol32Nat w s < 2^32`. -/
theorem rol32Nat_lt (w s : Nat) : rol32Nat w s < 2 ^ 32 := by
  rw [rol32Nat_eq]; dsimp only
  split_ifs <;> (rw [land_mask32]; exact Nat.mod_lt _ (by omega))

/-- Range bound `ror32Nat w s < 2^32`. -/
theorem ror32Nat_lt (w s : Nat) : ror32Nat w s < 2 ^ 32 := by
  rw [ror32Nat_eq]; dsimp only
  split_ifs <;> (rw [land_mask32]; exact Nat.mod_lt _ (by omega))

/-- Range bound `rotAdjNat mode w s < 2^32`. -/
theorem rotAdjNat_lt (mode : RotationMode) (w s : Nat) : rotAdjNat mode w s < 2 ^ 32 := by
  cases mode
  · exact ror32Nat_lt w s
  · exact rol32Nat_lt w s

/-- Range bound `rotWindowMask mode s < 2^32`. -/
theorem rotWindowMask_lt (mode : RotationMode) (s : Nat) : rotWindowMask mode s < 2 ^ 32 := by
  cases mode
  · exact rol32Nat_lt 0xff s
  · exact ror32Nat_lt 0xff s

/-- Adjoint identity for `rotateWord`: `⟨rotateWordInv mode a s, b⟩ = ⟨a, rotateWord mode b s⟩`. -/
theorem dotBV_rotateWord (mode : RotationMode) (a b : BitVec 32) (s : Nat) :
    dotBV (rotateWordInv mode a s) b = dotBV a (rotateWord mode b s) := by
  have hs : s % 32 < 32 := Nat.mod_lt s (by omega)
  cases mode with
  | left =>
    unfold dotBV
    set r := s % 32
    have hlhs : xorRange (fun i ↦ (ror32 a s).getLsbD i && b.getLsbD i) 32 =
        (xorRange (fun i ↦ a.getLsbD (r + i) && b.getLsbD i) (32 - r) ^^
          xorRange (fun i ↦ a.getLsbD i && b.getLsbD (32 - r + i)) r) := by
      rw [xorRange_split _ (m := 32 - r) (n := r) (by omega)]
      congr 1
      · refine xorRange_congr fun i hi ↦ ?_
        simp only [ror32_eq, BitVec.getLsbD_rotateRight, r, hi, ↓reduceIte]
      · refine xorRange_congr fun i hi ↦ ?_
        simp only [ror32_eq, BitVec.getLsbD_rotateRight, r, show 32 - r + i < 32 by omega,
          decide_true, Bool.true_and, show ¬ 32 - r + i < 32 - r by omega, ↓reduceIte,
          show 32 - r + i - (32 - r) = i by omega]
    have hrhs : xorRange (fun i ↦ a.getLsbD i && (rol32 b s).getLsbD i) 32 =
        (xorRange (fun i ↦ a.getLsbD i && b.getLsbD (32 - r + i)) r ^^
          xorRange (fun i ↦ a.getLsbD (r + i) && b.getLsbD i) (32 - r)) := by
      rw [xorRange_split _ (m := r) (n := 32 - r) (by omega)]
      congr 1
      · refine xorRange_congr fun i hi ↦ ?_
        simp only [rol32_eq, BitVec.getLsbD_rotateLeft, r, hi, ↓reduceIte]
      · refine xorRange_congr fun i hi ↦ ?_
        simp only [rol32_eq, BitVec.getLsbD_rotateLeft, r, show r + i < 32 by omega, decide_true,
          Bool.true_and, show ¬ r + i < r by omega, ↓reduceIte, show r + i - r = i by omega]
    simp only [rotateWordInv_left, rotateWord_left, hlhs, hrhs, Bool.xor_comm]
  | right =>
    unfold dotBV
    set r := s % 32
    have hlhs : xorRange (fun i ↦ (rol32 a s).getLsbD i && b.getLsbD i) 32 =
        (xorRange (fun i ↦ a.getLsbD (32 - r + i) && b.getLsbD i) r ^^
          xorRange (fun i ↦ a.getLsbD i && b.getLsbD (r + i)) (32 - r)) := by
      rw [xorRange_split _ (m := r) (n := 32 - r) (by omega)]
      congr 1
      · refine xorRange_congr fun i hi ↦ ?_
        simp only [rol32_eq, BitVec.getLsbD_rotateLeft, r, hi, ↓reduceIte]
      · refine xorRange_congr fun i hi ↦ ?_
        simp only [rol32_eq, BitVec.getLsbD_rotateLeft, r, show r + i < 32 by omega, decide_true,
          Bool.true_and, show ¬ r + i < r by omega, ↓reduceIte, show r + i - r = i by omega]
    have hrhs : xorRange (fun i ↦ a.getLsbD i && (ror32 b s).getLsbD i) 32 =
        (xorRange (fun i ↦ a.getLsbD i && b.getLsbD (r + i)) (32 - r) ^^
          xorRange (fun i ↦ a.getLsbD (32 - r + i) && b.getLsbD i) r) := by
      rw [xorRange_split _ (m := 32 - r) (n := r) (by omega)]
      congr 1
      · refine xorRange_congr fun i hi ↦ ?_
        simp only [ror32_eq, BitVec.getLsbD_rotateRight, r, hi, ↓reduceIte]
      · refine xorRange_congr fun i hi ↦ ?_
        simp only [ror32_eq, BitVec.getLsbD_rotateRight, r, show 32 - r + i < 32 by omega,
          decide_true, Bool.true_and, show ¬ 32 - r + i < 32 - r by omega, ↓reduceIte,
          show 32 - r + i - (32 - r) = i by omega]
    simp only [rotateWordInv_right, rotateWord_right, hlhs, hrhs, Bool.xor_comm]

/-- Pairing a 32-bit mask with a zero-extended byte depends only on the low 8 bits of the mask. -/
theorem dotBV_setWidth_byte (a : BitVec 32) (b : BitVec 8) :
    dotBV a (BitVec.setWidth 32 b) = dotBV (BitVec.ofNat 8 (Nat.land a.toNat 0xff)) b := by
  unfold dotBV
  rw [xorRange_split _ (m := 8) (n := 24) rfl]
  have htail : xorRange (fun k ↦ a.getLsbD (8 + k) && (BitVec.setWidth 32 b).getLsbD (8 + k)) 24 =
      false := by
    rw [xorRange_congr (g := fun _ ↦ false) (fun k hk ↦ by
      simp [show 8 + k < 32 by omega]), xorRange_false]
  rw [htail, Bool.xor_false]
  refine xorRange_congr fun i hi ↦ ?_
  simp only [BitVec.getLsbD_setWidth, show i < 32 by omega, decide_true, Bool.true_and,
    BitVec.getLsbD_ofNat, hi, land_mask8, Nat.testBit_mod_two_pow]
  rfl

/-- Masking out the rotated 8-bit byte window annihilates every rotated byte `b`. -/
theorem dotBV_masked_window (mode : RotationMode) (raw : Nat) (s : Nat) (b : BitVec 8) :
    dotBV (BitVec.ofNat 32 (Nat.land raw (Nat.xor 0xffffffff (rotWindowMask mode s))))
      (rotateWord mode (BitVec.setWidth 32 b) s) = false := by
  unfold dotBV
  rw [xorRange_congr (g := fun _ ↦ false), xorRange_false]
  intro i hi
  have hs : s % 32 < 32 := Nat.mod_lt s (by omega)
  have hwin : (BitVec.ofNat 32 (rotWindowMask mode s)).getLsbD i =
      (rotateWord mode 0xff#32 s).getLsbD i := by rw [ofNat_rotWindowMask]
  by_cases hb : (rotateWord mode (BitVec.setWidth 32 b) s).getLsbD i = true
  · have hff : (rotateWord mode 0xff#32 s).getLsbD i = true := by
      cases mode with
      | left =>
        simp only [rotateWord_left, rol32_eq, BitVec.getLsbD_rotateLeft, hi, decide_true,
          Bool.true_and] at hb ⊢
        by_cases hcmp : i < s % 32
        · simp only [hcmp, ↓reduceIte, BitVec.getLsbD_setWidth,
            show 32 - s % 32 + i < 32 by omega, decide_true, Bool.true_and] at hb ⊢
          have h8 : 32 - s % 32 + i < 8 := by
            by_contra hge
            have hlt : b.getLsbD (32 - s % 32 + i) = false := by
              simp only [BitVec.getLsbD]
              exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [hlt] at hb
          simp only [BitVec.getLsbD_ofNat, show 32 - s % 32 + i < 32 by omega, decide_true,
            Bool.true_and, show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one,
            decide_eq_true h8]
        · simp only [hcmp, ↓reduceIte, BitVec.getLsbD_setWidth,
            show i - s % 32 < 32 by omega, decide_true, Bool.true_and] at hb ⊢
          have h8 : i - s % 32 < 8 := by
            by_contra hge
            have hlt : b.getLsbD (i - s % 32) = false := by
              simp only [BitVec.getLsbD]
              exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [hlt] at hb
          simp only [BitVec.getLsbD_ofNat, show i - s % 32 < 32 by omega, decide_true,
            Bool.true_and, show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one,
            decide_eq_true h8]
      | right =>
        simp only [rotateWord_right, ror32_eq, BitVec.getLsbD_rotateRight, hi, decide_true,
          Bool.true_and] at hb ⊢
        by_cases hcmp : i < 32 - s % 32
        · simp only [hcmp, ↓reduceIte, BitVec.getLsbD_setWidth,
            show s % 32 + i < 32 by omega, decide_true, Bool.true_and] at hb ⊢
          have h8 : s % 32 + i < 8 := by
            by_contra hge
            have hlt : b.getLsbD (s % 32 + i) = false := by
              simp only [BitVec.getLsbD]
              exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [hlt] at hb
          simp only [BitVec.getLsbD_ofNat, show s % 32 + i < 32 by omega, decide_true,
            Bool.true_and, show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one,
            decide_eq_true h8]
        · simp only [hcmp, ↓reduceIte, BitVec.getLsbD_setWidth,
            show i - (32 - s % 32) < 32 by omega, decide_true, Bool.true_and] at hb ⊢
          have h8 : i - (32 - s % 32) < 8 := by
            by_contra hge
            have hlt : b.getLsbD (i - (32 - s % 32)) = false := by
              simp only [BitVec.getLsbD]
              exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [hlt] at hb
          simp only [BitVec.getLsbD_ofNat, show i - (32 - s % 32) < 32 by omega, decide_true,
            Bool.true_and, show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one,
            decide_eq_true h8]
    have hmask : (rotWindowMask mode s).testBit i = true := by
      have h1 := hwin.trans hff
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and] at h1
      exact h1
    have hones : (0xffffffff : Nat).testBit i = true := by
      rw [show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hi]
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, nat_land_eq, Nat.testBit_and,
      nat_xor_eq, Nat.testBit_xor, hones, hmask, Bool.xor_self, Bool.and_false, Bool.false_and]
  · have hbf : (rotateWord mode (BitVec.setWidth 32 b) s).getLsbD i = false :=
      Bool.eq_false_iff.mpr hb
    simp [hbf]

/-! ### Packed multi-word `Nat` arithmetic and `dotHist` linearity -/

private lemma add_eq_xor_of_land_eq_zero {a b : Nat} (h : Nat.land a b = 0) :
    a + b = Nat.xor a b := by
  induction n : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    by_cases ha0 : a = 0
    · subst ha0; rw [← n]; simp
    · by_cases hb0 : b = 0
      · subst hb0; rw [← n]; simp
      · have hpair : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
          intro ⟨h1, h2⟩
          have h0 := congrArg (fun x ↦ x.testBit 0) h
          rw [nat_land_eq, Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero,
            Nat.zero_testBit] at h0
          simp [h1, h2] at h0
        have hdiv_and : Nat.land (a / 2) (b / 2) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro k
          have hk := congrArg (fun x ↦ x.testBit (k + 1)) h
          rw [nat_land_eq, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ,
            Nat.zero_testBit] at hk
          rw [nat_land_eq, Nat.testBit_and, Nat.zero_testBit]
          exact hk
        have hih := ih (a / 2 + b / 2) (by omega) hdiv_and rfl
        apply Nat.eq_of_testBit_eq
        intro k
        cases k with
        | zero =>
          rw [← n, nat_xor_eq, Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero,
            Nat.testBit_zero]
          have hlt : a % 2 < 2 := Nat.mod_lt a (by omega)
          have hlt2 : b % 2 < 2 := Nat.mod_lt b (by omega)
          by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1
          · exact absurd ⟨ha1, hb1⟩ hpair
          · have hb0' : b % 2 = 0 := by omega
            have hab : (a + b) % 2 = 1 := by omega
            simp [ha1, hb0', hab]
          · have ha0' : a % 2 = 0 := by omega
            have hab : (a + b) % 2 = 1 := by omega
            simp [ha0', hb1, hab]
          · have ha0' : a % 2 = 0 := by omega
            have hb0' : b % 2 = 0 := by omega
            have hab : (a + b) % 2 = 0 := by omega
            simp [ha0', hb0', hab]
        | succ k =>
          have hdiv_eq : (a + b) / 2 = a / 2 + b / 2 := by omega
          rw [← n, Nat.testBit_succ, hdiv_eq, hih, nat_xor_eq, nat_xor_eq, Nat.testBit_xor,
            Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]

private lemma land_shiftLeft_word_zero {v w k₁ k₂ : Nat} (hv : v < 2 ^ 32) (hw : w < 2 ^ 32)
    (hne : k₁ ≠ k₂) :
    Nat.land (Nat.shiftLeft v (k₁ * 32)) (Nat.shiftLeft w (k₂ * 32)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [nat_land_eq, Nat.testBit_and, nat_shiftLeft_eq, nat_shiftLeft_eq,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases h1 : i ≥ k₁ * 32
  · by_cases h1lt : i - k₁ * 32 < 32
    · by_cases h2 : i ≥ k₂ * 32
      · have h2ge : 32 ≤ i - k₂ * 32 := by omega
        have h0 : w.testBit (i - k₂ * 32) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) h2ge))
        simp [h0]
      · simp [h2]
    · have h0 : v.testBit (i - k₁ * 32) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h0]
  · simp [h1]

/-- Extract 32-bit word `i` from a packed multi-word `Nat` as a `BitVec 32`. -/
def getWBV (cx i : Nat) : BitVec 32 := BitVec.ofNat 32 (getWNat cx i)

/-- `getWBV cx i` equals `BitVec.ofNat 32 (getWNat cx i)`. -/
theorem getWBV_eq_ofNat (cx i : Nat) : getWBV cx i = BitVec.ofNat 32 (getWNat cx i) := by
  rfl

/-- `toNat` of `getWBV cx i` equals `getWNat cx i`. -/
theorem toNat_getWBV (cx i : Nat) : (getWBV cx i).toNat = getWNat cx i := by
  have hlt : getWNat cx i < 2 ^ 32 := by
    rw [getWNat_eq, land_mask32]; exact Nat.mod_lt _ (by omega)
  simp [getWBV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- `getWBV` is `GF(2)`-linear over `Nat.xor`. -/
theorem getWBV_xor (cx₁ cx₂ i : Nat) :
    getWBV (Nat.xor cx₁ cx₂) i = getWBV cx₁ i ^^^ getWBV cx₂ i := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [getWBV, getWNat_eq, BitVec.getLsbD_ofNat, BitVec.getLsbD_xor, hb, decide_true,
    Bool.true_and, land_mask32, Nat.testBit_mod_two_pow, nat_shiftRight_eq,
    Nat.testBit_shiftRight, nat_xor_eq, Nat.testBit_xor]

/-- `getWBV` of a single shifted 32-bit word picks out slot `k`. -/
theorem getWBV_shiftLeft_word {v k j : Nat} (hv : v < 2 ^ 32) :
    getWBV (Nat.shiftLeft v (k * 32)) j = if j = k then BitVec.ofNat 32 v else 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [getWBV, getWNat_eq, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and,
    land_mask32, Nat.testBit_mod_two_pow, nat_shiftRight_eq, Nat.testBit_shiftRight,
    nat_shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and,
      show j * 32 + b ≥ j * 32 by omega, show j * 32 + b - j * 32 = b by omega]
  · rw [ite_eq_right hjk]
    simp only [BitVec.getLsbD_zero]
    by_cases hge : j * 32 + b ≥ k * 32
    · have h0 : v.testBit (j * 32 + b - k * 32) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h0]
    · simp [hge]

/-- Inner product of packed dual words `cx[lo .. hi - 1]` with word history `x`. -/
def dotHist (lo hi : Nat) (cx : Nat) (x : Nat → BitVec 32) : Bool :=
  xorRange (fun k ↦ dotBV (getWBV cx (lo + k)) (x (lo + k))) (hi - lo)

/-- Empty range `dotHist k k = false`. -/
@[simp] theorem dotHist_self (k cx : Nat) (x : Nat → BitVec 32) :
    dotHist k k cx x = false := by
  simp [dotHist]

/-- Single-word range `dotHist k (k + 1)` evaluates `dotBV` at slot `k`. -/
theorem dotHist_succ (k cx : Nat) (x : Nat → BitVec 32) :
    dotHist k (k + 1) cx x = dotBV (getWBV cx k) (x k) := by
  unfold dotHist
  rw [show k + 1 - k = 1 by omega, xorRange_one, Nat.add_zero]

/-- Unit-mask inner product on a single byte extracts bit `k`. -/
theorem dotBV_unit_byte {k : Nat} (hk : k < 8) (byte : BitVec 8) :
    dotBV (BitVec.ofNat 8 (Nat.shiftLeft 1 k)) byte = byte.getLsbD k := by
  have h2 : Nat.shiftLeft 1 k = 2 ^ k := by rw [nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
  unfold dotBV
  rw [h2, xorRange_single hk]
  · simp only [BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and, Nat.testBit_two_pow]
  · intro i hi hne
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_two_pow,
      decide_eq_false (show k ≠ i by omega), Bool.false_and]

/-- Linearity of `dotHist` over `Nat.xor`. -/
theorem dotHist_xor (lo hi cx₁ cx₂ : Nat) (x : Nat → BitVec 32) :
    dotHist lo hi (Nat.xor cx₁ cx₂) x = (dotHist lo hi cx₁ x ^^ dotHist lo hi cx₂ x) := by
  unfold dotHist
  rw [← xorRange_xor]
  refine xorRange_congr fun k _ ↦ ?_
  rw [getWBV_xor, dotBV_xor_left]

/-- Zero dual vector has `dotHist = false`. -/
@[simp] theorem dotHist_zero (lo hi : Nat) (x : Nat → BitVec 32) :
    dotHist lo hi 0 x = false := by
  unfold dotHist
  rw [xorRange_congr (g := fun _ ↦ false), xorRange_false]
  intro k _
  have h0 : getWBV 0 (lo + k) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [getWBV, getWNat_eq, hi]
  rw [h0, dotBV_zero_left]

/-- Splitting `dotHist` across `[lo, mid)` and `[mid, hi)`. -/
theorem dotHist_split (lo mid hi cx : Nat) (x : Nat → BitVec 32)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dotHist lo hi cx x = (dotHist lo mid cx x ^^ dotHist mid hi cx x) := by
  unfold dotHist
  rw [xorRange_split _ (m := mid - lo) (n := hi - mid) (by omega)]
  congr 1
  refine xorRange_congr fun k _ ↦ ?_
  rw [show lo + (mid - lo + k) = mid + k by omega]

/-- `dotHist` on a single shifted 32-bit word evaluates `dotBV` at slot `k`. -/
theorem dotHist_shiftLeft_word {lo hi v k : Nat} (hv : v < 2 ^ 32) (x : Nat → BitVec 32) :
    dotHist lo hi (Nat.shiftLeft v (k * 32)) x =
      if lo ≤ k ∧ k < hi then dotBV (BitVec.ofNat 32 v) (x k) else false := by
  unfold dotHist
  by_cases hmem : lo ≤ k ∧ k < hi
  · rw [ite_eq_left hmem, xorRange_single (show k - lo < hi - lo by omega)]
    · rw [show lo + (k - lo) = k by omega, getWBV_shiftLeft_word hv, ite_eq_left rfl]
    · intro i _ hne
      rw [getWBV_shiftLeft_word hv, ite_eq_right (by omega), dotBV_zero_left]
  · rw [ite_eq_right hmem, xorRange_congr (g := fun _ ↦ false), xorRange_false]
    intro i hi'
    rw [getWBV_shiftLeft_word hv, ite_eq_right (by omega), dotBV_zero_left]

private lemma mul_wordMask_eq_xor {v : Nat} (hv : v < 2 ^ 32) {ks : List Nat} (hnd : ks.Nodup) :
    v * (ks.foldl (fun acc k ↦ acc + Nat.shiftLeft 1 (k * 32)) 0) =
      ks.foldl (fun acc k ↦ Nat.xor acc (Nat.shiftLeft v (k * 32))) 0 := by
  suffices h : ∀ (l : List Nat) (acc : Nat), l.Nodup →
      (∀ k ∈ l, Nat.land acc (Nat.shiftLeft v (k * 32)) = 0) →
      acc + v * (l.foldl (fun a k ↦ a + Nat.shiftLeft 1 (k * 32)) 0) =
        l.foldl (fun a k ↦ Nat.xor a (Nat.shiftLeft v (k * 32))) acc by
    simpa [land_zero_left] using h ks 0 hnd (fun _ _ ↦ land_zero_left _)
  intro l
  induction l with
  | nil => intro acc _ _; simp
  | cons k rest ih =>
    intro acc hnod hdisj
    have hmem : k ∉ rest := (List.nodup_cons.mp hnod).1
    have hnod' : rest.Nodup := (List.nodup_cons.mp hnod).2
    have hfold_add : ∀ (xs : List Nat) (a : Nat),
        xs.foldl (fun s j ↦ s + Nat.shiftLeft 1 (j * 32)) a =
          a + xs.foldl (fun s j ↦ s + Nat.shiftLeft 1 (j * 32)) 0 := by
      intro xs
      induction xs with
      | nil => intro a; simp
      | cons y ys ihy =>
        intro a
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ihy (a + Nat.shiftLeft 1 (y * 32)), ihy (Nat.shiftLeft 1 (y * 32)), Nat.add_assoc]
    simp only [List.foldl_cons, Nat.zero_add]
    rw [hfold_add rest (Nat.shiftLeft 1 (k * 32)), Nat.mul_add, ← Nat.add_assoc]
    have hmul1 : v * Nat.shiftLeft 1 (k * 32) = Nat.shiftLeft v (k * 32) := by
      simp [Nat.shiftLeft_eq]
    rw [hmul1, add_eq_xor_of_land_eq_zero (hdisj k (by simp))]
    apply ih _ hnod'
    intro j hj
    have hne : k ≠ j := by
      intro heq; subst heq; exact hmem hj
    have h1 := hdisj j (by simp [hj])
    have h2 := land_shiftLeft_word_zero hv hv hne
    apply Nat.eq_of_testBit_eq
    intro b
    have hb1 := congrArg (fun x ↦ x.testBit b) h1
    have hb2 := congrArg (fun x ↦ x.testBit b) h2
    simp only [nat_land_eq, Nat.testBit_and, nat_xor_eq, Nat.testBit_xor, Nat.zero_testBit]
      at hb1 hb2 ⊢
    cases ha : acc.testBit b <;> cases hk : (Nat.shiftLeft v (k * 32)).testBit b <;>
      cases hj' : (Nat.shiftLeft v (j * 32)).testBit b <;>
      simp only [ha, hk, hj', Bool.and_true, Bool.and_false, Bool.xor_true, Bool.xor_false]
        at hb1 hb2 ⊢ <;>
      first | rfl | exact absurd hb1 (by decide) | exact absurd hb2 (by decide)

/-- Conditional word-slot mask builder unifying `midMask`, `frontMask`, and `backMask`. -/
def condWordMask (items : List (Bool × Nat)) : Nat :=
  items.foldl (fun acc p ↦ if p.1 then acc + Nat.shiftLeft 1 (p.2 * 32) else acc) 0

private lemma condWordMask_eq_filter (items : List (Bool × Nat)) :
    condWordMask items =
      ((items.filter Prod.fst).map Prod.snd).foldl
        (fun acc k ↦ acc + Nat.shiftLeft 1 (k * 32)) 0 := by
  suffices h : ∀ (l : List (Bool × Nat)) (acc : Nat),
      l.foldl (fun a p ↦ if p.1 then a + Nat.shiftLeft 1 (p.2 * 32) else a) acc =
        ((l.filter Prod.fst).map Prod.snd).foldl (fun a k ↦ a + Nat.shiftLeft 1 (k * 32)) acc from
    h items 0
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons p rest ih =>
    intro acc
    cases hp : p.1
    · simp only [List.foldl_cons, List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact ih acc
    · simp only [List.foldl_cons, List.filter_cons, hp, ↓reduceIte, List.map_cons]
      exact ih (acc + Nat.shiftLeft 1 (p.2 * 32))

/-- Exact expansion of `dotHist` on a 32-bit word multiplied by a `condWordMask`. -/
theorem dotHist_mul_condWordMask {lo hi v : Nat} (hv : v < 2 ^ 32)
    (items : List (Bool × Nat)) (hnd : ((items.filter Prod.fst).map Prod.snd).Nodup)
    (x : Nat → BitVec 32) :
    dotHist lo hi (v * condWordMask items) x =
      items.foldl (fun acc p ↦
        acc ^^ (if p.1 = true ∧ lo ≤ p.2 ∧ p.2 < hi then dotBV (BitVec.ofNat 32 v) (x p.2)
          else false)) false := by
  rw [condWordMask_eq_filter, mul_wordMask_eq_xor hv hnd]
  suffices h : ∀ (l : List (Bool × Nat)) (cxAcc : Nat) (bAcc : Bool),
      dotHist lo hi cxAcc x = bAcc →
      dotHist lo hi (((l.filter Prod.fst).map Prod.snd).foldl
          (fun a k ↦ Nat.xor a (Nat.shiftLeft v (k * 32))) cxAcc) x =
        l.foldl (fun a p ↦
          a ^^ (if p.1 = true ∧ lo ≤ p.2 ∧ p.2 < hi then dotBV (BitVec.ofNat 32 v) (x p.2)
            else false)) bAcc from
    h items 0 false (dotHist_zero lo hi x)
  intro l
  induction l with
  | nil => intro _ _ hb; exact hb
  | cons p rest ih =>
    intro cxAcc bAcc hb
    cases hp : p.1
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, false_and, List.foldl_cons,
        Bool.xor_false]
      exact ih cxAcc bAcc hb
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.foldl_cons, true_and]
      apply ih
      rw [dotHist_xor, hb, dotHist_shiftLeft_word hv]

/-- `midMask t` expressed as a `condWordMask`. -/
theorem midMask_eq_condWordMask (t : Nat) :
    midMask t = condWordMask [(true, t - 1), (true, t - 7), (true, t - 14),
      (true, t - 19), (decide (t ≥ 26), t - 26), (decide (t ≥ 32), t - 32)] := by
  simp [midMask_eq, condWordMask]

/-- `frontMask k` expressed as a `condWordMask`. -/
theorem frontMask_eq_condWordMask (k : Nat) :
    frontMask k = condWordMask [(decide (k ≥ 1), k - 1), (decide (k ≥ 7), k - 7),
      (decide (k ≥ 14), k - 14), (decide (k ≥ 19), k - 19)] := by
  simp [frontMask_eq, condWordMask]

/-- `backMask u` expressed as a `condWordMask`. -/
theorem backMask_eq_condWordMask (u : Nat) :
    backMask u = condWordMask [(decide (u + 32 - 1 < 56), u + 32 - 1),
      (decide (u + 32 - 7 < 56), u + 32 - 7), (decide (u + 32 - 14 < 56), u + 32 - 14),
      (decide (u + 32 - 19 < 56), u + 32 - 19), (decide (u + 32 - 26 < 56), u + 32 - 26)] := by
  simp [backMask_eq, condWordMask]

end Papers.arxiv_2312_03369
