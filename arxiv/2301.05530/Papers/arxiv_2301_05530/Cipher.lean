module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruby Kumari, Jai Gopal Pandey, Abhijit
   Karmakar, "An RTL Implementation of the Data Encryption Standard (DES)", arXiv:2301.05530,
   https://arxiv.org/abs/2301.05530. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
public import Papers.arxiv_2301_05530.Tables

/-!
# DES Key Schedule, Feistel Network, and Encryption/Decryption Correctness

This module formalizes the mathematical structure of the Data Encryption Standard (DES) and
general balanced Feistel ciphers presented in `arXiv:2301.05530` (§1.2–§1.3, §3–§4, §6, §10):

- **Key schedule** (§6, `main.tex:757–895`): 28-bit circular left shifts (`rotLeft28`), the 17
  half-key states `(C_r, D_r)` (`desKeyCD`), and the 16 48-bit round subkeys `K_1, …, K_16`
  (`desRoundKeys`). We prove cyclic return `desKeyCD k 16 = desKeyCD k 0` (since the shifts sum
  to `28`) and exact parity-bit invariance (`desRoundKeys_parity_invariant`, `main.tex:753`).
- **Round function** (§4.2–§4.5, §6 eq. (5) `main.tex:960`): `f(R, K) = P(S(E(R) ⊕ K))`
  (`desRoundFn`), together with complement invariance `desRoundFn rᶜ kᶜ = desRoundFn r k`.
- **Feistel network with final swap** (§3–§4, §6 eqs. `(\ref{eq1})`–`(\ref{eqn:RL})`,
  `main.tex:667–675, 912–1014`): built directly on `Cslib.Crypto.LubyRackoff.feistelNetwork` and
  `Cslib.Crypto.LubyRackoff.prodComm_trans_feistelNetwork_reverse_trans_prodComm`, yielding
  `(feistelWithSwapEquiv fs).symm = feistelWithSwapEquiv fs.reverse` over any additive group of
  exponent two.
- **Full DES cipher**: `desEncryptEquiv`, `desDecryptEquiv`, `desEncrypt`, `desDecrypt`, and the
  canonical `Cslib.Crypto.Cipher` packaging `desCipher`, proving exact two-sided decryption
  invertibility (`desDecrypt_desEncrypt`, `desEncrypt_desDecrypt`, `desCipher_correct`),
  parity-bit invariance (`desEncrypt_parity_invariant`), and the DES complementation law
  (`desEncrypt_compl`).
- **Two-round 8-bit Feistel framework for S-DES** (§1.3, `main.tex:557–563`): `sdesFeistelEquiv`
  and its reversed-key invertibility (`sdesFeistelEquiv_symm`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_05530

open Cslib
open Cslib.Crypto.LubyRackoff

/-! ### Bit-string complement and exponent-two XOR helpers -/

private theorem bitString_neg_eq_self {n : ℕ} (x : BitString n) : -x = x := by
  funext i
  change (-x i) = x i
  cases x i <;> rfl

private theorem bitString_compl_add_compl {n : ℕ} (x y : BitString n) :
    xᶜ + yᶜ = x + y := by
  funext i
  change (!x i ^^ !y i) = (x i ^^ y i)
  cases x i <;> cases y i <;> rfl

private theorem bitString_compl_add_right {n : ℕ} (x y : BitString n) :
    xᶜ + y = (x + y)ᶜ := by
  funext i
  change (!x i ^^ y i) = !(x i ^^ y i)
  cases x i <;> cases y i <;> rfl

private theorem halfSplitEquiv_compl (n : ℕ) (x : BitString n) :
    BitString.halfSplitEquiv n xᶜ =
      ((BitString.halfSplitEquiv n x).1ᶜ, (BitString.halfSplitEquiv n x).2ᶜ) :=
  rfl

private theorem halfSplitEquiv_symm_compl (n : ℕ) (p : BitString (n / 2) × BitString (n - n / 2)) :
    (BitString.halfSplitEquiv n).symm (p.1ᶜ, p.2ᶜ) = ((BitString.halfSplitEquiv n).symm p)ᶜ := by
  apply (BitString.halfSplitEquiv n).injective
  rw [Equiv.apply_symm_apply, halfSplitEquiv_compl, Equiv.apply_symm_apply]

/-! ### 28-Bit Circular Left Shifts and DES Key Schedule (§6) -/

/-- Circular left shift of a 28-bit half-key by `s` positions (§6, `main.tex:784–819`). -/
def rotLeft28 (s : ℕ) (x : BitString 28) : BitString 28 :=
  fun i => x ⟨(i.val + s) % 28, Nat.mod_lt _ (by omega)⟩

/-- Bit `i` of `rotLeft28 s x` is bit `(i + s) % 28` of `x`. -/
@[simp] theorem rotLeft28_apply (s : ℕ) (x : BitString 28) (i : Fin 28) :
    rotLeft28 s x i = x ⟨(i.val + s) % 28, Nat.mod_lt _ (by omega)⟩ := by
  rfl

/-- Shifting by `0` leaves a 28-bit half-key unchanged. -/
@[simp] theorem rotLeft28_zero (x : BitString 28) : rotLeft28 0 x = x := by
  funext i
  simp only [rotLeft28_apply, Nat.add_zero, Nat.mod_eq_of_lt i.isLt, Fin.eta]

/-- Composing two circular left shifts adds the shift amounts. -/
theorem rotLeft28_add (s t : ℕ) (x : BitString 28) :
    rotLeft28 t (rotLeft28 s x) = rotLeft28 (s + t) x := by
  funext i
  simp only [rotLeft28_apply]
  congr 1
  apply Fin.ext
  change ((i.val + t) % 28 + s) % 28 = (i.val + (s + t)) % 28
  omega

/-- Shifting a 28-bit half-key left by `28` bits returns the original half-key. -/
@[simp] theorem rotLeft28_28 (x : BitString 28) : rotLeft28 28 x = x := by
  funext i
  simp only [rotLeft28_apply]
  congr 1
  apply Fin.ext
  change (i.val + 28) % 28 = i.val
  omega

/-- `rotLeft28` commutes with bitwise complement `ᶜ`. -/
@[simp] theorem rotLeft28_compl (s : ℕ) (x : BitString 28) :
    rotLeft28 s xᶜ = (rotLeft28 s x)ᶜ := by
  rfl

/-- Circular left shift by `s` bundled as a permutation of `BitString 28`. -/
def rotLeft28Equiv (s : ℕ) : Equiv.Perm (BitString 28) where
  toFun := rotLeft28 s
  invFun := rotLeft28 (28 - s % 28)
  left_inv x := by
    rw [rotLeft28_add]
    funext i
    simp only [rotLeft28_apply]
    congr 1
    apply Fin.ext
    change (i.val + (s + (28 - s % 28))) % 28 = i.val
    omega
  right_inv x := by
    rw [rotLeft28_add]
    funext i
    simp only [rotLeft28_apply]
    congr 1
    apply Fin.ext
    change (i.val + (28 - s % 28 + s)) % 28 = i.val
    omega

/-- Initial 56-bit permuted key `K_+ = PC-1(K)` (§6, `main.tex:758–782`). -/
def desPermutedKey (k : BitString 64) : BitString 56 :=
  applyBitTable pc1Table k

/-- Evaluating `desPermutedKey` applies `pc1Table`. -/
theorem desPermutedKey_eq (k : BitString 64) :
    desPermutedKey k = applyBitTable pc1Table k := by
  rfl

/-- Key-schedule half-key pair `(C_r, D_r)` at round `r` (`0 ≤ r ≤ 16`; §6,
`main.tex:784–819`). -/
def desKeyCD (k : BitString 64) : ℕ → BitString 28 × BitString 28
  | 0 => BitString.halfSplitEquiv 56 (desPermutedKey k)
  | r + 1 =>
    if h : r < 16 then
      let cd := desKeyCD k r
      (rotLeft28 (shiftSchedule ⟨r, h⟩) cd.1, rotLeft28 (shiftSchedule ⟨r, h⟩) cd.2)
    else
      desKeyCD k r

/-- `(C_0, D_0)` is the half-split of `PC-1(k)`. -/
@[simp] theorem desKeyCD_zero (k : BitString 64) :
    desKeyCD k 0 = BitString.halfSplitEquiv 56 (desPermutedKey k) := by
  rfl

/-- One-step recurrence for `(C_{r+1}, D_{r+1})`. -/
theorem desKeyCD_succ (k : BitString 64) (r : ℕ) :
    desKeyCD k (r + 1) =
      if h : r < 16 then
        let cd := desKeyCD k r
        (rotLeft28 (shiftSchedule ⟨r, h⟩) cd.1, rotLeft28 (shiftSchedule ⟨r, h⟩) cd.2)
      else
        desKeyCD k r := by
  rfl

/-- Closed-form expression for `(C_r, D_r)` in terms of the cumulative shift `cumShift r`. -/
theorem desKeyCD_eq_rotLeft28_cumShift (k : BitString 64) (r : ℕ) :
    desKeyCD k r =
      (rotLeft28 (cumShift r) (desKeyCD k 0).1, rotLeft28 (cumShift r) (desKeyCD k 0).2) := by
  induction r with
  | zero =>
    simp [cumShift_zero]
  | succ r ih =>
    by_cases h : r < 16
    · simp only [desKeyCD_succ, cumShift_succ, h, ↓reduceDIte, ih, rotLeft28_add]
    · simp only [desKeyCD_succ, cumShift_succ, h, ↓reduceDIte, ih]

/-- **Cyclic return of DES key-schedule halves**: after all 16 rounds, `(C_16, D_16) = (C_0, D_0)`
for every 64-bit key `k` (illustrated in `main.tex:786, 792, 818–819`). -/
theorem desKeyCD_sixteen_eq_zero (k : BitString 64) :
    desKeyCD k 16 = desKeyCD k 0 := by
  rw [desKeyCD_eq_rotLeft28_cumShift, cumShift_sixteen, rotLeft28_28, rotLeft28_28]

/-- Complementing the 64-bit key complements both half-keys `(C_r, D_r)` at every round `r`. -/
theorem desKeyCD_compl (k : BitString 64) (r : ℕ) :
    desKeyCD kᶜ r = ((desKeyCD k r).1ᶜ, (desKeyCD k r).2ᶜ) := by
  rw [desKeyCD_eq_rotLeft28_cumShift kᶜ r, desKeyCD_eq_rotLeft28_cumShift k r]
  have h0 : desKeyCD kᶜ 0 = ((desKeyCD k 0).1ᶜ, (desKeyCD k 0).2ᶜ) := by
    simpa only [desKeyCD_zero, desPermutedKey, applyBitTable_compl] using
      halfSplitEquiv_compl 56 (applyBitTable pc1Table k)
  rw [h0, rotLeft28_compl, rotLeft28_compl]

/-- The `(r + 1)`-th 48-bit DES round subkey `K_{r+1} = PC-2(C_{r+1} ‖ D_{r+1})` (`r : Fin 16`;
§6, `main.tex:861–895`). -/
def desSubkey (k : BitString 64) (r : Fin 16) : BitString 48 :=
  applyBitTable pc2Table ((BitString.halfSplitEquiv 56).symm (desKeyCD k (r.val + 1)))

/-- Evaluation formula for `desSubkey`. -/
theorem desSubkey_eq (k : BitString 64) (r : Fin 16) :
    desSubkey k r =
      applyBitTable pc2Table ((BitString.halfSplitEquiv 56).symm (desKeyCD k (r.val + 1))) := by
  rfl

/-- The ordered list `[K_1, …, K_16]` of 16 DES round subkeys generated from a 64-bit key `k`. -/
def desRoundKeys (k : BitString 64) : List (BitString 48) :=
  List.ofFn (desSubkey k)

/-- `desRoundKeys k` equals `List.ofFn (desSubkey k)`. -/
theorem desRoundKeys_eq (k : BitString 64) :
    desRoundKeys k = List.ofFn (desSubkey k) := by
  rfl

/-- `desRoundKeys k` always has length `16`. -/
@[simp] theorem length_desRoundKeys (k : BitString 64) : (desRoundKeys k).length = 16 :=
  List.length_ofFn

/-- Complementing the 64-bit key complements every round subkey `K_r`. -/
theorem desSubkey_compl (k : BitString 64) (r : Fin 16) :
    desSubkey kᶜ r = (desSubkey k r)ᶜ := by
  simp only [desSubkey, desKeyCD_compl]
  rw [halfSplitEquiv_symm_compl 56 (desKeyCD k (r.val + 1)), applyBitTable_compl]

/-- Complementing the 64-bit key maps `desRoundKeys k` to `(desRoundKeys k).map Compl.compl`. -/
theorem desRoundKeys_compl (k : BitString 64) :
    desRoundKeys kᶜ = (desRoundKeys k).map Compl.compl := by
  simp only [desRoundKeys, List.map_ofFn]
  congr 1
  funext r
  exact desSubkey_compl k r

/-- **Parity-bit invariance of `PC-1` and DES round keys** (§5, `main.tex:753`): if two 64-bit
keys agree on all 56 non-parity positions (`j.val % 8 ≠ 7`), they produce identical `K_+`,
identical `(C_r, D_r)`, and identical round subkeys `[K_1, …, K_16]`. -/
theorem desRoundKeys_parity_invariant {k₁ k₂ : BitString 64}
    (h : ∀ j : Fin 64, j.val % 8 ≠ 7 → k₁ j = k₂ j) :
    desRoundKeys k₁ = desRoundKeys k₂ := by
  have hpc1 : desPermutedKey k₁ = desPermutedKey k₂ := by
    funext i
    simp only [desPermutedKey, applyBitTable_apply]
    exact h (pc1Table i) (pc1Table_omits_parityBits i)
  have hcd : ∀ r, desKeyCD k₁ r = desKeyCD k₂ r := fun r => by
    rw [desKeyCD_eq_rotLeft28_cumShift k₁ r, desKeyCD_eq_rotLeft28_cumShift k₂ r,
      desKeyCD_zero, desKeyCD_zero, hpc1]
  simp only [desRoundKeys]
  congr 1
  funext r
  simp only [desSubkey, hcd]

/-! ### DES Round Function `f(R, K) = P(S(E(R) ⊕ K))` (§4.2–§4.5, §6) -/

/-- Expansion D-box `E : BitString 32 → BitString 48` (§4.2, `main.tex:687–704`). -/
def desExpand (r : BitString 32) : BitString 48 :=
  applyBitTable expandTable r

/-- Evaluating `desExpand` applies `expandTable`. -/
theorem desExpand_eq (r : BitString 32) : desExpand r = applyBitTable expandTable r := by
  rfl

/-- `desExpand` commutes with bitwise complement `ᶜ`. -/
@[simp] theorem desExpand_compl (r : BitString 32) : desExpand rᶜ = (desExpand r)ᶜ :=
  applyBitTable_compl expandTable r

/-- Evaluate DES S-box `b : Fin 8` on a 6-bit block `x : BitString 6`, using outer bits `(x 0, x 5)`
to select the row (`0..3`) and middle bits `(x 1, x 2, x 3, x 4)` to select the column (`0..15`),
returning the 4-bit big-endian output (§4.4, `main.tex:718–725`, §6 `main.tex:944–956`). -/
def desSBoxEval (b : Fin 8) (x : BitString 6) : BitString 4 :=
  let row : Fin 4 :=
    ⟨(x ⟨0, by omega⟩).toNat * 2 + (x ⟨5, by omega⟩).toNat, by
      cases x ⟨0, by omega⟩ <;> cases x ⟨5, by omega⟩ <;> decide⟩
  let col : Fin 16 :=
    ⟨(x ⟨1, by omega⟩).toNat * 8 + (x ⟨2, by omega⟩).toNat * 4 +
      (x ⟨3, by omega⟩).toNat * 2 + (x ⟨4, by omega⟩).toNat, by
      cases x ⟨1, by omega⟩ <;> cases x ⟨2, by omega⟩ <;>
        cases x ⟨3, by omega⟩ <;> cases x ⟨4, by omega⟩ <;> decide⟩
  bitStringOfBE (BitVec.ofNat 4 (sBoxLookup b row col).val)

/-- Parallel layer of all eight DES S-boxes mapping 48 bits (`B_1 ‖ … ‖ B_8`) to 32 bits
(`S_1(B_1) ‖ … ‖ S_8(B_8)`; §4.4, `main.tex:725`, §6 `main.tex:948–956`). -/
def desSBoxLayer (x : BitString 48) : BitString 32 :=
  fun i =>
    desSBoxEval ⟨i.val / 4, by omega⟩
      (fun k => x ⟨6 * (i.val / 4) + k.val, by omega⟩)
      ⟨i.val % 4, by omega⟩

/-- Bit `i` of `desSBoxLayer x` equals bit `i % 4` of S-box `i / 4` applied to chunk `i / 4`. -/
theorem desSBoxLayer_apply (x : BitString 48) (i : Fin 32) :
    desSBoxLayer x i =
      let b : Fin 8 := ⟨i.val / 4, by omega⟩
      let row : Fin 4 :=
        ⟨(x ⟨6 * b.val, by omega⟩).toNat * 2 + (x ⟨6 * b.val + 5, by omega⟩).toNat, by
          cases x ⟨6 * b.val, by omega⟩ <;> cases x ⟨6 * b.val + 5, by omega⟩ <;> decide⟩
      let col : Fin 16 :=
        ⟨(x ⟨6 * b.val + 1, by omega⟩).toNat * 8 + (x ⟨6 * b.val + 2, by omega⟩).toNat * 4 +
          (x ⟨6 * b.val + 3, by omega⟩).toNat * 2 + (x ⟨6 * b.val + 4, by omega⟩).toNat, by
          cases x ⟨6 * b.val + 1, by omega⟩ <;> cases x ⟨6 * b.val + 2, by omega⟩ <;>
            cases x ⟨6 * b.val + 3, by omega⟩ <;> cases x ⟨6 * b.val + 4, by omega⟩ <;> decide⟩
      (BitVec.ofNat 4 (sBoxLookup b row col).val).getMsbD (i.val % 4) := by
  rfl

/-- The DES round function `f(R, K) = P(S(E(R) ⊕ K))` (§4.2–§4.5, §6 eq. (5) `main.tex:960`). -/
def desRoundFn (r : BitString 32) (subkey : BitString 48) : BitString 32 :=
  desPBox (desSBoxLayer (desExpand r + subkey))

/-- Evaluation formula for `desRoundFn`. -/
theorem desRoundFn_eq (r : BitString 32) (subkey : BitString 48) :
    desRoundFn r subkey = desPBox (desSBoxLayer (desExpand r + subkey)) := by
  rfl

/-- Complementing both the 32-bit half-block `r` and the 48-bit round subkey leaves `desRoundFn`
invariant: `f(rᶜ, kᶜ) = f(r, k)`. -/
@[simp] theorem desRoundFn_compl (r : BitString 32) (subkey : BitString 48) :
    desRoundFn rᶜ subkeyᶜ = desRoundFn r subkey := by
  simp only [desRoundFn, desExpand_compl, bitString_compl_add_compl]

/-! ### General Feistel Network with Final Swap & Full DES Cipher (§3–§4, §6) -/

/-- Balanced Feistel network followed by a final left/right half swap (`(L_n, R_n) ↦ (R_n, L_n)`),
built directly on `Cslib.Crypto.LubyRackoff.feistelNetwork` (§3 `main.tex:612`, §6 eq.
`(\ref{eqn:RL})` `main.tex:997`). -/
def feistelWithSwapEquiv {G : Type*} [AddGroup G] (fs : List (G → G)) : Equiv.Perm (G × G) :=
  (feistelNetwork fs).trans (Equiv.prodComm G G)

/-- **General Feistel-with-swap self-duality theorem**: over any additive group `G` of exponent
two (`∀ x : G, -x = x`, such as `BitString w`), the inverse of `feistelWithSwapEquiv fs` is the
exact same Feistel-with-swap algorithm run with reversed round functions `fs.reverse`. -/
theorem feistelWithSwapEquiv_symm {G : Type*} [AddGroup G] (hneg : ∀ x : G, -x = x)
    (fs : List (G → G)) :
    (feistelWithSwapEquiv fs).symm = feistelWithSwapEquiv fs.reverse := by
  have hrev := prodComm_trans_feistelNetwork_reverse_trans_prodComm hneg fs
  refine Equiv.ext fun p => ?_
  have hp := Equiv.congr_fun hrev (Equiv.prodComm G G p)
  simp only [feistelWithSwapEquiv, Equiv.symm_trans_apply, Equiv.trans_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_swap] at hp ⊢
  exact hp.symm

/-- Initial permutation followed by splitting a 64-bit DES block into `(L_0, R_0)` (`BitString 32 ×
BitString 32`; §3.1, §6 `main.tex:904–910`). -/
def desBlockSplit : BitString 64 ≃ BitString 32 × BitString 32 :=
  desInitialPerm.trans (BitString.halfSplitEquiv 64)

/-- Generalized DES Feistel block permutation parameterized by any list of 48-bit round subkeys
`ks`: applies `IP`, runs the Feistel rounds using `ks` with final swap `R_n L_n`, and applies
`IP⁻¹`. -/
def desFeistelEquiv (ks : List (BitString 48)) : Equiv.Perm (BitString 64) :=
  desBlockSplit.trans
    ((feistelWithSwapEquiv (ks.map fun k r => desRoundFn r k)).trans desBlockSplit.symm)

/-- Evaluation formula for `desFeistelEquiv` in terms of `IP`, half-splitting, `feistelNetwork`,
final swap, and `IP⁻¹`. -/
theorem desFeistelEquiv_apply (ks : List (BitString 48)) (m : BitString 64) :
    desFeistelEquiv ks m =
      desFinalPerm
        ((BitString.halfSplitEquiv 64).symm
          ((feistelNetwork (ks.map fun k r => desRoundFn r k)
            (BitString.halfSplitEquiv 64 (desInitialPerm m))).swap)) := by
  simp only [desFeistelEquiv, desBlockSplit, feistelWithSwapEquiv, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.prodComm_apply, desInitialPerm_symm_eq]

/-- **Reversing the round subkeys inverts `desFeistelEquiv`**: `(desFeistelEquiv ks).symm =
desFeistelEquiv ks.reverse` (§6, `main.tex:1014`). -/
theorem desFeistelEquiv_symm (ks : List (BitString 48)) :
    (desFeistelEquiv ks).symm = desFeistelEquiv ks.reverse := by
  have hswap := feistelWithSwapEquiv_symm (G := BitString 32) bitString_neg_eq_self
    (ks.map fun k r => desRoundFn r k)
  rw [← List.map_reverse] at hswap
  ext x
  simp only [desFeistelEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply]
  rw [hswap]

/-- Full 16-round DES encryption bundled as a permutation of `BitString 64` for a 64-bit key `k`
(§3–§4, §6 `main.tex:609–1014`). -/
def desEncryptEquiv (k : BitString 64) : Equiv.Perm (BitString 64) :=
  desFeistelEquiv (desRoundKeys k)

/-- Full 16-round DES decryption bundled as a permutation of `BitString 64`: the exact same
algorithm as `desEncryptEquiv` with the 16 round subkeys applied in reverse order
(`main.tex:1014`). -/
def desDecryptEquiv (k : BitString 64) : Equiv.Perm (BitString 64) :=
  desFeistelEquiv (desRoundKeys k).reverse

/-- DES encryption `E(K, M)` (§1.2 eq. `(\ref{eqq})`, §3–§6). -/
def desEncrypt (k m : BitString 64) : BitString 64 :=
  desEncryptEquiv k m

/-- DES decryption `D(K, C)` (§1.2 `main.tex:554`, §6 `main.tex:1014`). -/
def desDecrypt (k c : BitString 64) : BitString 64 :=
  desDecryptEquiv k c

/-- `desEncrypt` equals `desFeistelEquiv (desRoundKeys k)`. -/
theorem desEncrypt_eq_feistel (k m : BitString 64) :
    desEncrypt k m = desFeistelEquiv (desRoundKeys k) m := by
  rfl

/-- `desDecrypt` equals `desFeistelEquiv (desRoundKeys k).reverse`. -/
theorem desDecrypt_eq_feistel (k c : BitString 64) :
    desDecrypt k c = desFeistelEquiv (desRoundKeys k).reverse c := by
  rfl

/-- Evaluating `desEncryptEquiv` applies `desEncrypt`. -/
@[simp] theorem desEncryptEquiv_apply (k m : BitString 64) :
    desEncryptEquiv k m = desEncrypt k m := by
  rfl

/-- Evaluating `desDecryptEquiv` applies `desDecrypt`. -/
@[simp] theorem desDecryptEquiv_apply (k c : BitString 64) :
    desDecryptEquiv k c = desDecrypt k c := by
  rfl

/-- **DES decryption is the exact inverse permutation of DES encryption** (§6, `main.tex:1014`). -/
@[simp] theorem desEncryptEquiv_symm (k : BitString 64) :
    (desEncryptEquiv k).symm = desDecryptEquiv k :=
  desFeistelEquiv_symm (desRoundKeys k)

/-- **DES encryption is the exact inverse permutation of DES decryption**. -/
@[simp] theorem desDecryptEquiv_symm (k : BitString 64) :
    (desDecryptEquiv k).symm = desEncryptEquiv k := by
  rw [← desEncryptEquiv_symm, Equiv.symm_symm]

/-- **DES decryption correctness**: for every 64-bit key `k` and 64-bit plaintext `m`,
`D(k, E(k, m)) = m` (§1.2 `main.tex:553–554`, §6 `main.tex:1014`, §10 `main.tex:1260`). -/
@[simp] theorem desDecrypt_desEncrypt (k m : BitString 64) :
    desDecrypt k (desEncrypt k m) = m := by
  rw [← desDecryptEquiv_apply, ← desEncryptEquiv_symm, ← desEncryptEquiv_apply,
    Equiv.symm_apply_apply]

/-- **DES encryption inverts DES decryption**: for every 64-bit key `k` and 64-bit ciphertext `c`,
`E(k, D(k, c)) = c`. -/
@[simp] theorem desEncrypt_desDecrypt (k c : BitString 64) :
    desEncrypt k (desDecrypt k c) = c := by
  rw [← desEncryptEquiv_apply, ← desDecryptEquiv_apply, ← desEncryptEquiv_symm,
    Equiv.apply_symm_apply]

/-- DES encryption under any fixed 64-bit key `k` is a bijection on `BitString 64`. -/
theorem desEncrypt_bijective (k : BitString 64) : Function.Bijective (desEncrypt k) :=
  (desEncryptEquiv k).bijective

/-- DES decryption under any fixed 64-bit key `k` is a bijection on `BitString 64`. -/
theorem desDecrypt_bijective (k : BitString 64) : Function.Bijective (desDecrypt k) :=
  (desDecryptEquiv k).bijective

/-- **Parity-bit invariance of DES encryption and decryption** (§5, `main.tex:753`): keys
differing only on the eight parity bits (1-indexed bits `8, 16, 24, 32, 40, 48, 56, 64`) induce
identical encryption and decryption functions. -/
theorem desEncrypt_parity_invariant {k₁ k₂ : BitString 64}
    (h : ∀ j : Fin 64, j.val % 8 ≠ 7 → k₁ j = k₂ j) (m : BitString 64) :
    desEncrypt k₁ m = desEncrypt k₂ m ∧ desDecrypt k₁ m = desDecrypt k₂ m := by
  have hks := desRoundKeys_parity_invariant h
  exact ⟨by simp [desEncrypt, desEncryptEquiv, hks], by simp [desDecrypt, desDecryptEquiv, hks]⟩

/-! ### DES Complementation Property -/

private theorem feistelNetwork_compl_des (ks : List (BitString 48))
    (p : BitString 32 × BitString 32) :
    feistelNetwork ((ks.map Compl.compl).map fun k r => desRoundFn r k) (p.1ᶜ, p.2ᶜ) =
      let q := feistelNetwork (ks.map fun k r => desRoundFn r k) p
      (q.1ᶜ, q.2ᶜ) := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, feistelNetwork_cons, Equiv.trans_apply, feistelRoundEquiv_apply,
      feistelRound, desRoundFn_compl, bitString_compl_add_right]
    exact ih (p.2, p.1 + desRoundFn p.2 k)

/-- **DES complementation property**: complementing both the 64-bit key `k` and the 64-bit
plaintext `m` complements the ciphertext, `E(kᶜ, mᶜ) = (E(k, m))ᶜ`. -/
theorem desEncrypt_compl (k m : BitString 64) :
    desEncrypt kᶜ mᶜ = (desEncrypt k m)ᶜ := by
  have hsplit : desBlockSplit mᶜ = ((desBlockSplit m).1ᶜ, (desBlockSplit m).2ᶜ) := by
    simp only [desBlockSplit, Equiv.trans_apply, desInitialPerm_compl]
    exact halfSplitEquiv_compl 64 (desInitialPerm m)
  have hsplitSymm : ∀ p : BitString 32 × BitString 32,
      desBlockSplit.symm (p.1ᶜ, p.2ᶜ) = (desBlockSplit.symm p)ᶜ := fun p => by
    simp only [desBlockSplit, Equiv.symm_trans_apply, desInitialPerm_symm_eq]
    rw [halfSplitEquiv_symm_compl 64 p, desFinalPerm_compl]
  simp only [desEncrypt, desEncryptEquiv, desFeistelEquiv, desRoundKeys_compl, Equiv.trans_apply,
    feistelWithSwapEquiv, hsplit, feistelNetwork_compl_des, Equiv.prodComm_apply, Prod.swap_prod_mk]
  exact hsplitSymm
    ((feistelNetwork (List.map (fun k r => desRoundFn r k) (desRoundKeys k))
      (desBlockSplit m)).swap)

/-- **DES decryption complementation property**: `D(kᶜ, cᶜ) = (D(k, c))ᶜ`. -/
theorem desDecrypt_compl (k c : BitString 64) :
    desDecrypt kᶜ cᶜ = (desDecrypt k c)ᶜ := by
  have h := desEncrypt_compl k (desDecrypt k c)
  rw [desEncrypt_desDecrypt] at h
  have h' := congrArg (desDecrypt kᶜ) h.symm
  rw [desDecrypt_desEncrypt] at h'
  exact h'

/-! ### Canonical `Cslib.Crypto.Cipher` Packaging -/

/-- DES packaged as a canonical deterministic `Cslib.Crypto.Cipher` over 64-bit keys and 64-bit
blocks (`CslibFrontier.Crypto.Computational.Encryption.Cipher`). -/
def desCipher : Cslib.Crypto.Cipher (BitString 64) (BitString 64) (BitString 64) where
  encrypt k m := pure (desEncrypt k m)
  decrypt k c := some (desDecrypt k c)

/-- `desCipher` satisfies `Cslib.Crypto.Cipher.Correct`: encrypting and then decrypting under any
key `k` recovers the plaintext with probability `1`. -/
theorem desCipher_correct : desCipher.Correct := by
  intro k m
  simp [desCipher]

/-! ### Two-Round 8-Bit Feistel Scheme for Simplified DES (§1.3, `main.tex:557–563`) -/

/-- General two-round 8-bit Feistel cipher matching the Simplified DES (S-DES) block structure
described in §1.3 (`main.tex:559`): applies an 8-bit initial permutation `ip`, splits into two
4-bit halves, runs two Feistel rounds with round functions `f₁, f₂` and final swap, and applies
`ip.symm`. -/
def sdesFeistelEquiv (ip : Equiv.Perm (BitString 8)) (f₁ f₂ : BitString 4 → BitString 4) :
    Equiv.Perm (BitString 8) :=
  let split : BitString 8 ≃ BitString 4 × BitString 4 := ip.trans (BitString.halfSplitEquiv 8)
  split.trans ((feistelWithSwapEquiv [f₁, f₂]).trans split.symm)

/-- **S-DES two-round Feistel invertibility** (§1.3, `main.tex:559`): decrypting with the same
initial permutation and reversed round functions `(f₂, f₁)` is the exact inverse of encrypting
with `(f₁, f₂)`. -/
theorem sdesFeistelEquiv_symm (ip : Equiv.Perm (BitString 8)) (f₁ f₂ : BitString 4 → BitString 4) :
    (sdesFeistelEquiv ip f₁ f₂).symm = sdesFeistelEquiv ip f₂ f₁ := by
  have hswap := feistelWithSwapEquiv_symm (G := BitString 4) bitString_neg_eq_self [f₁, f₂]
  ext x
  simp only [sdesFeistelEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply]
  rw [hswap]
  rfl

/-- Concrete non-degenerate 8-bit S-DES Feistel witness showing `sdesFeistelEquiv` is non-trivial
and invertible on genuine 8-bit blocks. -/
theorem sdesFeistelEquiv_nondegenerate :
    ∃ (ip : Equiv.Perm (BitString 8)) (f₁ f₂ : BitString 4 → BitString 4) (m : BitString 8),
      sdesFeistelEquiv ip f₁ f₂ m ≠ m ∧
      sdesFeistelEquiv ip f₂ f₁ (sdesFeistelEquiv ip f₁ f₂ m) = m := by
  refine ⟨Equiv.refl _, fun _ => bitStringOfBE 0xA#4, fun _ => bitStringOfBE 0xF#4,
    bitStringOfBE 0x00#8, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    have hval : sdesFeistelEquiv (Equiv.refl _) (fun _ => bitStringOfBE 0xA#4)
        (fun _ => bitStringOfBE 0xF#4) (bitStringOfBE 0x00#8) ⟨0, by omega⟩ = true := by
      decide
    have hz : bitStringOfBE 0x00#8 ⟨0, by omega⟩ = false := by decide
    rw [hval, hz] at h0
    exact Bool.noConfusion h0
  · rw [← sdesFeistelEquiv_symm]
    exact Equiv.symm_apply_apply _ _

end Papers.arxiv_2301_05530
