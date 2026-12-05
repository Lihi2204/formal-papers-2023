module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Khwaja Ahmad Hassan, Yahya
   Tauqeer Bhatti, "Dynamic S-BOX using Chaotic Map for VPN Data Security", arXiv:2310.05940,
   https://arxiv.org/abs/2310.05940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks
public import Papers.arxiv_2310_05940.Algorithms
public import Papers.arxiv_2310_05940.FastVerify
public import Papers.arxiv_2310_05940.SBoxMetrics

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Verification of the Proposed S-Box (Tables 1–9) & SPN (`arXiv:2310.05940`)

Verifies every published cryptographic security metric of the 8×8 substitution box proposed in
Ishaq, Hassan, and Bhatti, *Dynamic S-BOX using Chaotic Map for VPN Data Security*
(`arXiv:2310.05940`, Tables 1–9 and Section IV), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`, zero `native_decide`):

- **Table 6 = Table 7 (`table6_eq_table7`)**: the printed 16×16 Initial S-Box (Table 6) and
  Final S-Box (Table 7) are entry-for-entry identical (consistent with `alg2_literal_noop`).
- **Bijectivity & SPN Cipher (`proposedSBox_bijective`, `proposedSPNNetwork_bijective`)**: proves
  bijectivity of `proposedSBox` and `proposedSBoxColMajor` on `Cslib.BitString 8`, and instantiates
  a 128-bit Substitution-Permutation Network via `Cslib.Crypto.SPN.spnNetworkEquiv`.
- **Row-major vs. Column-major relation (`proposedSBoxColMajor_eq_comp_nibbleSwap`)**: reading
  Table 7 column-major (`sT`) equals composing row-major `proposedSBox` with the 4-bit `nibbleSwap`
  coordinate permutation, which by our general invariance theorems preserves Nonlinearity, BIC-NL,
  SAC average/offset, DU, DP, and LP identically.
- **Fixed Points (Section IV.B)**: row-major `proposedSBox` has zero fixed points and zero opposite
  fixed points (`proposedSBox_hasNoFixedPoints`, `proposedSBox_hasNoOppositeFixedPoints`), whereas
  column-major `proposedSBoxColMajor` has the unique fixed point `205` (`row 13, col 12`).
- **Nonlinearity (Tables 3–4, Section IV.A)**: exact component nonlinearities
  `[110, 110, 108, 110, 110, 110, 108, 110]`, `min = 108`, `max = 110`, `avg = 219 / 2 = 109.5`.
- **SAC (Tables 1 and 5, Section IV.C)**: exact 8×8 rational SAC matrix matching every 4-decimal
  entry of Table 5 under `proposedSBoxColMajor`, exact average `2051 / 4096 = 0.500732421875`, and
  exact offset `3 / 4096 = 0.000732421875` (matching Table 1's `0.0007` and clarifying the typo
  `0.007` in Section IV.C prose).
- **BIC-NL (Tables 1 and 8, Section IV.E)**: all 64 exact entries of Table 8 verified, with exact
  off-diagonal average `1451 / 14 ≈ 103.6429`.
- **Differential Uniformity & DP (Equation 8, Tables 2 and 9, Section IV.D)**: all 256 entries of
  Table 9 verified under `proposedSBoxColMajor`, with exact `DU = 10` and `DP = 5 / 128 = 0.0390625`
  for both `proposedSBox` and `proposedSBoxColMajor`.
- **Linear Approximation Probability (Table 2)**: exact peak nontrivial linear Walsh amplitude `68`
  and `LP = 17 / 128 = 0.1328125` for both `proposedSBox` and `proposedSBoxColMajor`.
-/

public section

namespace Papers.arxiv_2310_05940

open Cslib Cslib.BitString Cslib.Crypto.SPN Finset

/-! ### Exact Published Data Tables (Tables 4–9) -/

/-- Exact 16×16 Initial S-Box from Table 6 (`paper.md:327-347`). -/
@[expose] def table6InitialSBox : List (List ℕ) :=
  [ [ 206, 113,  43, 191,  87, 159,  83, 244,  93,  89,  96, 214,  80, 217, 222, 133 ],
    [ 247,  65, 234, 171,  91,  84,  95, 168, 117,  38,  68, 151, 130,  40,  86, 194 ],
    [ 251,  14, 125, 148, 162, 170, 115, 246, 137,  63, 146, 198, 207, 231,  57, 241 ],
    [ 156,  33, 149, 136, 240,  21, 178, 145,  76, 242,  74, 245,  73,  31, 155,  51 ],
    [ 114,  54, 255, 109,  39, 199,  67, 216, 141,  41, 218, 210, 165,  62, 140,  22 ],
    [ 138,  88, 215,  97,  45, 193,  90,  20, 153, 158,  24,  35, 235, 112,  34,  19 ],
    [ 157, 248,  77,  59, 204,  25, 173,  94, 238,   9, 121, 201,  23, 233,  99,  70 ],
    [ 118,  98, 102, 254, 169, 106, 243, 174, 185, 230, 164, 184, 144, 160, 195, 182 ],
    [ 110, 103, 142, 183, 172, 239,   7, 127, 225, 208,   1, 104,  36, 129, 131,  75 ],
    [ 147, 202, 150,  66,  85,  92, 100,   0,  60, 167, 179,  69, 152,  16, 209,   3 ],
    [  29, 120, 122,  44, 181,  12,  50,  13, 212, 188,  49, 177,  47, 203,  32, 237 ],
    [ 200, 227,  61,   4,  71, 232,  64, 186,  15,  72,  81,  58, 154,  52, 252, 229 ],
    [ 220,  56, 119, 105, 221, 132,  11,  79, 180, 111, 253, 139, 224, 236, 187, 176 ],
    [  27, 107, 249, 197, 213,  28, 192, 196, 126, 128, 124,  37, 205, 143,  42,  53 ],
    [  18, 135, 189,  48,  17,   8,  55, 223, 163,  46,   5, 134,  26,  30, 228, 190 ],
    [   2,  78, 219,   6, 211, 175, 161, 250, 101, 166,  10, 108,  82, 123, 226, 116 ] ]

/-- Exact 16×16 Final S-Box from Table 7 (`paper.md:351-371`). -/
@[expose] def table7FinalSBox : List (List ℕ) :=
  [ [ 206, 113,  43, 191,  87, 159,  83, 244,  93,  89,  96, 214,  80, 217, 222, 133 ],
    [ 247,  65, 234, 171,  91,  84,  95, 168, 117,  38,  68, 151, 130,  40,  86, 194 ],
    [ 251,  14, 125, 148, 162, 170, 115, 246, 137,  63, 146, 198, 207, 231,  57, 241 ],
    [ 156,  33, 149, 136, 240,  21, 178, 145,  76, 242,  74, 245,  73,  31, 155,  51 ],
    [ 114,  54, 255, 109,  39, 199,  67, 216, 141,  41, 218, 210, 165,  62, 140,  22 ],
    [ 138,  88, 215,  97,  45, 193,  90,  20, 153, 158,  24,  35, 235, 112,  34,  19 ],
    [ 157, 248,  77,  59, 204,  25, 173,  94, 238,   9, 121, 201,  23, 233,  99,  70 ],
    [ 118,  98, 102, 254, 169, 106, 243, 174, 185, 230, 164, 184, 144, 160, 195, 182 ],
    [ 110, 103, 142, 183, 172, 239,   7, 127, 225, 208,   1, 104,  36, 129, 131,  75 ],
    [ 147, 202, 150,  66,  85,  92, 100,   0,  60, 167, 179,  69, 152,  16, 209,   3 ],
    [  29, 120, 122,  44, 181,  12,  50,  13, 212, 188,  49, 177,  47, 203,  32, 237 ],
    [ 200, 227,  61,   4,  71, 232,  64, 186,  15,  72,  81,  58, 154,  52, 252, 229 ],
    [ 220,  56, 119, 105, 221, 132,  11,  79, 180, 111, 253, 139, 224, 236, 187, 176 ],
    [  27, 107, 249, 197, 213,  28, 192, 196, 126, 128, 124,  37, 205, 143,  42,  53 ],
    [  18, 135, 189,  48,  17,   8,  55, 223, 163,  46,   5, 134,  26,  30, 228, 190 ],
    [   2,  78, 219,   6, 211, 175, 161, 250, 101, 166,  10, 108,  82, 123, 226, 116 ] ]

/-- Explicit 16×16 inverse lookup table of `table7FinalSBox` (`S⁻¹[S[k]] = k`). -/
@[expose] def table7InvSBox : List (List ℕ) :=
  [ [ 151, 138, 240, 159, 179, 234, 243, 134, 229, 105, 250, 198, 165, 167,  33, 184 ],
    [ 157, 228, 224,  95,  87,  53,  79, 108,  90, 101, 236, 208, 213, 160, 237,  61 ],
    [ 174,  49,  94,  91, 140, 219,  25,  68,  29,  73, 222,   2, 163,  84, 233, 172 ],
    [ 227, 170, 166,  63, 189, 223,  65, 230, 193,  46, 187,  99, 152, 178,  77,  41 ],
    [ 182,  17, 147,  70,  26, 155, 111, 180, 185,  60,  58, 143,  56,  98, 241, 199 ],
    [  12, 186, 252,   6,  21, 148,  30,   4,  81,   9,  86,  20, 149,   8, 103,  22 ],
    [  10,  83, 113, 110, 150, 248, 114, 129, 139, 195, 117, 209, 251,  67, 128, 201 ],
    [  93,   1,  64,  38, 255,  24, 112, 194, 161, 106, 162, 253, 218,  34, 216, 135 ],
    [ 217, 141,  28, 142, 197,  15, 235, 225,  51,  40,  80, 203,  78,  72, 130, 221 ],
    [ 124,  55,  42, 144,  35,  50, 146,  27, 156,  88, 188,  62,  48,  96,  89,   5 ],
    [ 125, 246,  36, 232, 122,  76, 249, 153,  23, 116,  37,  19, 132, 102, 119, 245 ],
    [ 207, 171,  54, 154, 200, 164, 127, 131, 123, 120, 183, 206, 169, 226, 239,   3 ],
    [ 214,  85,  31, 126, 215, 211,  43,  69, 176, 107, 145, 173, 100, 220,   0,  44 ],
    [ 137, 158,  75, 244, 168, 212,  11,  82,  71,  13,  74, 242, 192, 196,  14, 231 ],
    [ 204, 136, 254, 177, 238, 191, 121,  45, 181, 109,  18,  92, 205, 175, 104, 133 ],
    [  52,  47,  57, 118,   7,  59,  39,  16,  97, 210, 247,  32, 190, 202, 115,  66 ] ]

/-- Component Boolean-function nonlinearities `[R1..R8]` from Table 4 (`paper.md:276-282`). -/
@[expose] def table4ComponentNL : List ℕ :=
  [110, 110, 108, 110, 110, 110, 108, 110]

/-- Exact numerators (over `256`) of the 8×8 SAC dependency matrix in Table 5 (`paper.md:303-315`)
under column-major indexing `proposedSBoxColMajor` (every entry divides `256` to match Table 5 to
4 decimal places). -/
@[expose] def table5SACNumerators : List (List ℕ) :=
  [ [128, 124, 128, 128, 108, 120, 140, 140],
    [132, 148, 120, 124, 132, 156, 124, 120],
    [120, 124, 148, 116, 144, 128, 152, 124],
    [120, 132, 132, 128, 124, 120, 128, 128],
    [132, 112, 132, 136, 136, 116, 124, 128],
    [132, 128, 136, 116, 120, 108, 136, 132],
    [132, 116, 132, 116, 128, 124, 124, 120],
    [140, 136, 124, 136, 112, 120, 140, 140] ]

/-- Exact 8×8 BIC-NL matrix from Table 8 (`paper.md:393-405`). -/
@[expose] def table8BICNL : List (List ℕ) :=
  [ [  0, 106, 102, 100, 104, 104, 104, 102],
    [106,   0, 100, 104, 104, 106, 104, 100],
    [102, 100,   0, 104, 104, 108, 106, 100],
    [100, 104, 104,   0, 100, 104, 104, 102],
    [104, 104, 104, 100,   0, 106, 108, 106],
    [104, 106, 108, 104, 106,   0, 102, 106],
    [104, 104, 106, 104, 108, 102,   0, 102],
    [102, 100, 100, 102, 106, 106, 102,   0] ]

/-- Exact 16×16 Differential Uniformity matrix from Table 9 (`paper.md:409-429`), containing
`ddtRowMax proposedSBoxColMajor dx` for `dx = 1..255` followed by trailing `0` at `(15, 15)`. -/
@[expose] def table9DU : List (List ℕ) :=
  [ [  6,  8,  6,  6,  6,  6,  8,  6,  8,  6,  8,  4,  8,  6,  6,  8 ],
    [  8,  6,  6,  6,  6,  6,  6,  8,  6,  8,  6,  8,  8,  8,  6,  8 ],
    [  4,  8,  6,  8,  8,  6,  6,  8,  6,  8,  8,  6,  6,  6,  6,  8 ],
    [  6,  8,  6,  8, 10,  6,  6,  8,  6,  6,  6,  8,  8,  8,  6,  8 ],
    [  6,  8,  8,  8,  6,  8,  8,  8,  8,  6,  6,  6,  6,  6,  6,  6 ],
    [  6, 10,  8,  6,  6,  8,  6,  8,  6,  8,  8,  8,  6,  8,  6,  6 ],
    [  6,  8,  6,  6,  6,  6,  6,  6,  6,  6,  8,  8,  8,  8,  6,  6 ],
    [  6,  8,  6,  6,  8,  8,  6,  6,  8,  8,  6,  8,  6,  6,  6,  8 ],
    [  8,  6,  6,  6,  8,  6,  6,  8,  6, 10, 10,  6,  6,  6,  8,  6 ],
    [  8,  6,  6,  6,  6,  6,  6,  6,  8,  6,  6,  8,  4,  8, 10,  6 ],
    [  8,  8,  6,  6,  6,  8,  6,  8,  8,  8,  6,  6,  6,  8,  6,  6 ],
    [  6,  8, 10,  8,  6,  6,  8,  8,  6,  8,  8,  8,  8,  8,  8,  8 ],
    [  6,  6,  8,  8,  6,  6,  6,  8,  6,  8,  6,  6,  8,  8,  8,  6 ],
    [  6,  8,  4,  6,  6,  8,  6,  8,  8,  8,  8,  6,  6,  6,  6,  6 ],
    [  6,  6,  6,  8,  6,  6,  8,  6,  4,  6,  8,  6,  6,  6,  6,  6 ],
    [  8,  6,  6,  8,  6,  6,  8,  8, 10,  6,  8, 10,  6,  6,  6,  0 ] ]

/-- Table 6 (Initial S-Box) and Table 7 (Final S-Box) in `paper.md` are entry-for-entry
identical. -/
theorem table6_eq_table7 : table6InitialSBox = table7FinalSBox := by
  rfl

/-! ### Proposed S-Box Carriers on `Cslib.BitString 8` -/

/-- Row-major entry lookup in a 16×16 `List (List ℕ)` table: entry `k` is `grid[k / 16][k % 16]`. -/
@[expose] def grid16Get (grid : List (List ℕ)) (k : ℕ) : ℕ :=
  (grid.getD (k / 16) []).getD (k % 16) 0

/-- Interpret a 16×16 grid `grid : List (List ℕ)` as an `8 × 8` S-box on `Cslib.BitString 8` via
`Cslib.BitString.equivFin 8`. -/
def sboxOfGrid16 (grid : List (List ℕ)) (x : BitString 8) : BitString 8 :=
  (BitString.equivFin 8).symm
    ⟨grid16Get grid (BitString.equivFin 8 x : ℕ) % 256, Nat.mod_lt _ (by norm_num)⟩

/-- Row-major proposed S-box from Table 7 (`S[16 * row + col] = Table7[row][col]`). -/
def proposedSBox : BitString 8 → BitString 8 :=
  sboxOfGrid16 table7FinalSBox

/-- Involutive 4-bit nibble-swap permutation `i ↦ (i + 4) mod 8` on `Fin 8`. -/
def nibbleSwap : Equiv.Perm (Fin 8) where
  toFun i := ⟨(i.val + 4) % 8, Nat.mod_lt _ (by norm_num)⟩
  invFun i := ⟨(i.val + 4) % 8, Nat.mod_lt _ (by norm_num)⟩
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt
    dsimp only
    omega
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    dsimp only
    omega

/-- Column-major reading of Table 7 (`proposedSBoxColMajor x = proposedSBox (x ∘ nibbleSwap⁻¹)`),
matching MATLAB's column-major linearization `S(:)` used to produce Tables 5 and 9. -/
def proposedSBoxColMajor (x : BitString 8) : BitString 8 :=
  proposedSBox fun k ↦ x (nibbleSwap.symm k)

/-- Explicit relation between `proposedSBoxColMajor` and `proposedSBox` via `nibbleSwap`. -/
theorem proposedSBoxColMajor_eq_comp_nibbleSwap (x : BitString 8) :
    proposedSBoxColMajor x = proposedSBox (fun k ↦ x (nibbleSwap.symm k)) := by
  rfl

private theorem proposedSBoxColMajor_eq_fun :
    proposedSBoxColMajor = fun x ↦ proposedSBox (fun k ↦ x (nibbleSwap.symm k)) :=
  funext proposedSBoxColMajor_eq_comp_nibbleSwap

private theorem val_equivFin_zero8 : (BitString.equivFin 8 0 : ℕ) = 0 :=
  val_equivFin_false 8

private theorem nat_beq_true {a b : ℕ} (h : Nat.beq a b = true) : a = b :=
  (beq_iff_eq (a := a) (b := b)).mp h

private theorem nat_beq_true_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  beq_iff_eq (a := a) (b := b)

private theorem nat_beq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b :=
  beq_eq_false_iff_ne (a := a) (b := b)

private theorem testBit_sixteen_mul_add (q r m : ℕ) (hr : r < 16) :
    Nat.testBit (16 * q + r) m = if m < 4 then Nat.testBit r m else Nat.testBit q (m - 4) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hm
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    have h16 : 16 * q + r = r + 2 ^ (4 - m) * q * 2 ^ m := by
      have hpow : 2 ^ (4 - m) * 2 ^ m = 16 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
        norm_num
      calc 16 * q + r = r + 16 * q := by ring
        _ = r + (2 ^ (4 - m) * 2 ^ m) * q := by rw [hpow]
        _ = r + 2 ^ (4 - m) * q * 2 ^ m := by ring
    rw [h16, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m)]
    have heven : 2 ∣ 2 ^ (4 - m) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨t, ht⟩
    rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    have hpow : 2 ^ m = 16 * 2 ^ (m - 4) := by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, add_comm, mul_comm 16 q,
      Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hr, zero_add]

private theorem testBit_nibbleSwap (q r m : ℕ) (hq : q < 16) (hr : r < 16) (hm : m < 8) :
    Nat.testBit (16 * q + r) ((m + 4) % 8) = Nat.testBit (16 * r + q) m := by
  rw [testBit_sixteen_mul_add q r ((m + 4) % 8) hr, testBit_sixteen_mul_add r q m hq]
  by_cases h4 : m < 4
  · have hmod : (m + 4) % 8 = m + 4 := Nat.mod_eq_of_lt (by omega)
    simp [h4, hmod]
  · have hmod : (m + 4) % 8 = m - 4 := by omega
    have hlt' : m - 4 < 4 := by omega
    simp [h4, hmod, hlt']

/-- Applying `nibbleSwap` to the bit coordinates of `x : BitString 8` swaps its high and low 4-bit
nibbles in unsigned representation: `equivFin 8 (x ∘ nibbleSwap⁻¹) = (k % 16) * 16 + k / 16`. -/
theorem val_equivFin_comp_nibbleSwap (x : BitString 8) :
    (BitString.equivFin 8 (fun k ↦ x (nibbleSwap.symm k)) : ℕ) =
      ((BitString.equivFin 8 x : ℕ) % 16) * 16 + (BitString.equivFin 8 x : ℕ) / 16 := by
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < 8
  · have hlhs :
        Nat.testBit (BitString.equivFin 8 (fun k ↦ x (nibbleSwap.symm k)) : ℕ) m =
          x (nibbleSwap.symm ⟨m, hm⟩) :=
      testBit_val_equivFin (fun k ↦ x (nibbleSwap.symm k)) ⟨m, hm⟩
    have hbit : x (nibbleSwap.symm ⟨m, hm⟩) =
        Nat.testBit (BitString.equivFin 8 x : ℕ) ((m + 4) % 8) := by
      rw [← testBit_val_equivFin x (nibbleSwap.symm ⟨m, hm⟩)]
      rfl
    rw [hlhs, hbit]
    have hk : (BitString.equivFin 8 x : ℕ) < 256 := (BitString.equivFin 8 x).isLt
    have hq : (BitString.equivFin 8 x : ℕ) / 16 < 16 := by omega
    have hr : (BitString.equivFin 8 x : ℕ) % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have hdecomp : (BitString.equivFin 8 x : ℕ) =
        16 * ((BitString.equivFin 8 x : ℕ) / 16) + (BitString.equivFin 8 x : ℕ) % 16 := by omega
    have hrw : ((BitString.equivFin 8 x : ℕ) % 16) * 16 + (BitString.equivFin 8 x : ℕ) / 16 =
        16 * ((BitString.equivFin 8 x : ℕ) % 16) + (BitString.equivFin 8 x : ℕ) / 16 := by ring
    rw [hrw]
    conv_lhs => rw [hdecomp]
    exact testBit_nibbleSwap _ _ m hq hr hm
  · have hge : 8 ≤ m := Nat.le_of_not_lt hm
    have hpow : 2 ^ 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hge
    have h1 : (BitString.equivFin 8 (fun k ↦ x (nibbleSwap.symm k)) : ℕ) < 2 ^ m :=
      lt_of_lt_of_le (BitString.equivFin 8 _).isLt hpow
    have h2 : ((BitString.equivFin 8 x : ℕ) % 16) * 16 +
        (BitString.equivFin 8 x : ℕ) / 16 < 2 ^ m := by
      have hx : (BitString.equivFin 8 x : ℕ) < 256 := (BitString.equivFin 8 x).isLt
      have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
      omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-! ### Private Packed Base-`256` Tables (Pure-GMP `O(1)` Lookup) -/

private def table7ColMajorGrid : List (List ℕ) :=
  (List.range 16).map fun c ↦ (List.range 16).map fun r ↦
    (table7FinalSBox.getD r []).getD c 0

private def sboxNat : ℕ := packGrid8 table7FinalSBox
private def invSBoxNat : ℕ := packGrid8 table7InvSBox
private def colMajorNat : ℕ := packGrid8 table7ColMajorGrid
private def table9Nat : ℕ := packGrid8 table9DU

private theorem table7_rows : table7FinalSBox.length = 16 := by rfl
private theorem table7_cols : ∀ r ∈ table7FinalSBox, r.length = 16 := by decide
private theorem table7Inv_rows : table7InvSBox.length = 16 := by rfl
private theorem table7Inv_cols : ∀ r ∈ table7InvSBox, r.length = 16 := by decide
private theorem table9_rows : table9DU.length = 16 := by rfl
private theorem table9_cols : ∀ r ∈ table9DU, r.length = 16 := by decide

private theorem table7ColMajor_rows : table7ColMajorGrid.length = 16 := by rfl
private theorem table7ColMajor_cols : ∀ r ∈ table7ColMajorGrid, r.length = 16 := by decide

private theorem table7_lt_256 : ∀ k < 256, grid16Get table7FinalSBox k < 256 := by
  have h : allPow2 4 0 (fun r ↦ allPow2 4 0 fun c ↦
      Nat.ble ((table7FinalSBox.getD r []).getD c 0) 255) = true := by rfl
  intro k hk
  have hr := allPow2_eq_true h (k / 16) (Nat.zero_le _) (by omega)
  have hc := allPow2_eq_true hr (k % 16) (Nat.zero_le _) (by omega)
  have hle := Nat.ble_eq.mp hc
  dsimp only [grid16Get]
  omega

private theorem table7Inv_lt_256 : ∀ k < 256, grid16Get table7InvSBox k < 256 := by
  have h : allPow2 4 0 (fun r ↦ allPow2 4 0 fun c ↦
      Nat.ble ((table7InvSBox.getD r []).getD c 0) 255) = true := by rfl
  intro k hk
  have hr := allPow2_eq_true h (k / 16) (Nat.zero_le _) (by omega)
  have hc := allPow2_eq_true hr (k % 16) (Nat.zero_le _) (by omega)
  have hle := Nat.ble_eq.mp hc
  dsimp only [grid16Get]
  omega

private theorem table9_lt_256 : ∀ k < 256, grid16Get table9DU k < 256 := by
  have h : allPow2 4 0 (fun r ↦ allPow2 4 0 fun c ↦
      Nat.ble ((table9DU.getD r []).getD c 0) 255) = true := by rfl
  intro k hk
  have hr := allPow2_eq_true h (k / 16) (Nat.zero_le _) (by omega)
  have hc := allPow2_eq_true hr (k % 16) (Nat.zero_le _) (by omega)
  have hle := Nat.ble_eq.mp hc
  dsimp only [grid16Get]
  omega

private theorem table7ColMajor_get (k : ℕ) (hk : k < 256) :
    (table7ColMajorGrid.getD (k / 16) []).getD (k % 16) 0 =
      grid16Get table7FinalSBox ((k % 16) * 16 + k / 16) := by
  have hq : k / 16 < 16 := by omega
  have hr : k % 16 < 16 := Nat.mod_lt k (by norm_num)
  have hrow : table7ColMajorGrid.getD (k / 16) [] =
      (List.range 16).map fun r ↦ (table7FinalSBox.getD r []).getD (k / 16) 0 := by
    simp only [table7ColMajorGrid, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hq] : k / 16 < ((List.range 16).map _).length),
      Option.getD_some, List.getElem_map, List.getElem_range]
  rw [hrow]
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hr] : k % 16 < ((List.range 16).map _).length),
    Option.getD_some, List.getElem_map, List.getElem_range, grid16Get]
  have hdiv : ((k % 16) * 16 + k / 16) / 16 = k % 16 := by omega
  have hmod : ((k % 16) * 16 + k / 16) % 16 = k / 16 := by omega
  rw [hdiv, hmod]

private theorem sboxNat_get_eq (k : ℕ) (hk : k < 256) :
    getByte sboxNat k = grid16Get table7FinalSBox k :=
  getByte_packGrid8 table7FinalSBox table7_rows table7_cols table7_lt_256 k hk

private theorem invSBoxNat_get_eq (k : ℕ) (hk : k < 256) :
    getByte invSBoxNat k = grid16Get table7InvSBox k :=
  getByte_packGrid8 table7InvSBox table7Inv_rows table7Inv_cols table7Inv_lt_256 k hk

private theorem colMajorNat_get_eq (k : ℕ) (hk : k < 256) :
    getByte colMajorNat k = grid16Get table7FinalSBox ((k % 16) * 16 + k / 16) := by
  have hlt : ∀ i < 256, (table7ColMajorGrid.getD (i / 16) []).getD (i % 16) 0 < 256 := fun i hi ↦ by
    rw [table7ColMajor_get i hi]
    exact table7_lt_256 _ (by omega)
  rw [colMajorNat, getByte_packGrid8 table7ColMajorGrid table7ColMajor_rows
    table7ColMajor_cols hlt k hk, table7ColMajor_get k hk]

private theorem table9Nat_get_eq (k : ℕ) (hk : k < 256) :
    getByte table9Nat k = grid16Get table9DU k :=
  getByte_packGrid8 table9DU table9_rows table9_cols table9_lt_256 k hk

private theorem val_equivFin_proposedSBox (x : BitString 8) :
    (BitString.equivFin 8 (proposedSBox x) : ℕ) =
      grid16Get table7FinalSBox (BitString.equivFin 8 x : ℕ) := by
  simp only [proposedSBox, sboxOfGrid16, Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt (table7_lt_256 _ (BitString.equivFin 8 x).isLt)

private theorem val_equivFin_proposedSBoxColMajor (x : BitString 8) :
    (BitString.equivFin 8 (proposedSBoxColMajor x) : ℕ) =
      getByte colMajorNat (BitString.equivFin 8 x : ℕ) := by
  rw [proposedSBoxColMajor, val_equivFin_proposedSBox, val_equivFin_comp_nibbleSwap,
    colMajorNat_get_eq _ (BitString.equivFin 8 x).isLt]

/-! ### Bijectivity and SPN Block Cipher Instantiation -/

/-- The proposed Table 7 S-box is a bijection on `Cslib.BitString 8`. -/
theorem proposedSBox_bijective : Function.Bijective proposedSBox := by
  have hL : allPow2 8 0 (fun k ↦ Nat.beq (getByte invSBoxNat (getByte sboxNat k)) k) = true := by
    rfl
  have hR : allPow2 8 0 (fun k ↦ Nat.beq (getByte sboxNat (getByte invSBoxNat k)) k) = true := by
    rfl
  let invF : BitString 8 → BitString 8 := sboxOfGrid16 table7InvSBox
  have hvalInv : ∀ y : BitString 8,
      (BitString.equivFin 8 (invF y) : ℕ) =
        grid16Get table7InvSBox (BitString.equivFin 8 y : ℕ) := by
    intro y
    simp only [invF, sboxOfGrid16, Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt (table7Inv_lt_256 _ (BitString.equivFin 8 y).isLt)
  refine Function.bijective_iff_has_inverse.mpr ⟨invF, ?_, ?_⟩
  · intro x
    apply (BitString.equivFin 8).injective
    apply Fin.ext
    rw [hvalInv, val_equivFin_proposedSBox]
    have hx := (BitString.equivFin 8 x).isLt
    have hb := nat_beq_true
      (allPow2_eq_true hL (BitString.equivFin 8 x : ℕ) (Nat.zero_le _) (by simp))
    rw [sboxNat_get_eq _ hx, invSBoxNat_get_eq _ (table7_lt_256 _ hx)] at hb
    exact hb
  · intro y
    apply (BitString.equivFin 8).injective
    apply Fin.ext
    rw [val_equivFin_proposedSBox, hvalInv]
    have hy := (BitString.equivFin 8 y).isLt
    have hb := nat_beq_true
      (allPow2_eq_true hR (BitString.equivFin 8 y : ℕ) (Nat.zero_le _) (by simp))
    rw [invSBoxNat_get_eq _ hy, sboxNat_get_eq _ (table7Inv_lt_256 _ hy)] at hb
    exact hb

/-- The proposed Table 7 S-box bundled as an `Equiv.Perm (BitString 8)`. -/
noncomputable def proposedSBoxPerm : Equiv.Perm (BitString 8) :=
  Equiv.ofBijective proposedSBox proposedSBox_bijective

/-- Evaluating `proposedSBoxPerm` agrees with `proposedSBox`. -/
theorem proposedSBoxPerm_apply (x : BitString 8) : proposedSBoxPerm x = proposedSBox x := by
  rfl

/-- Column-major `proposedSBoxColMajor` is also bijective on `Cslib.BitString 8`. -/
theorem proposedSBoxColMajor_bijective : Function.Bijective proposedSBoxColMajor := by
  let φ : Equiv.Perm (BitString 8) := nibbleSwap.arrowCongr (Equiv.refl Bool)
  have hcomp : proposedSBoxColMajor = proposedSBox ∘ φ := funext fun _ ↦ rfl
  rw [hcomp]
  exact proposedSBox_bijective.comp φ.bijective

/-- 128-bit Substitution-Permutation Network (16 parallel copies of `proposedSBoxPerm`) constructed
via `Cslib.Crypto.SPN.spnNetworkEquiv` (`CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks`). -/
noncomputable def proposedSPNNetwork
    (mixLayer : Equiv.Perm (SPNState 16 (BitString 8)))
    (roundKeys : List (SPNState 16 (BitString 8)))
    (finalKey : SPNState 16 (BitString 8)) :
    Equiv.Perm (SPNState 16 (BitString 8)) :=
  spnNetworkEquiv (fun _ ↦ proposedSBoxPerm) mixLayer roundKeys finalKey

/-- Any SPN block cipher instantiated with `proposedSBoxPerm` is bijective (invertible). -/
theorem proposedSPNNetwork_bijective
    (mixLayer : Equiv.Perm (SPNState 16 (BitString 8)))
    (roundKeys : List (SPNState 16 (BitString 8)))
    (finalKey : SPNState 16 (BitString 8)) :
    Function.Bijective (proposedSPNNetwork mixLayer roundKeys finalKey) :=
  bijective_spnNetworkEquiv (fun _ ↦ proposedSBoxPerm) mixLayer roundKeys finalKey

/-! ### Section IV.B: Fixed Points and Opposite Fixed Points -/

/-- Section IV.B (`paper.md:293-295`): row-major `proposedSBox` has zero fixed points. -/
theorem proposedSBox_hasNoFixedPoints : HasNoFixedPoints proposedSBox := by
  have h : allPow2 8 0 (fun k ↦ !Nat.beq (getByte sboxNat k) k) = true := by rfl
  rw [hasNoFixedPoints_iff]
  intro x hfix
  have hx := (BitString.equivFin 8 x).isLt
  have hb := allPow2_eq_true h (BitString.equivFin 8 x : ℕ) (Nat.zero_le _) (by simp)
  rw [Bool.not_eq_true', nat_beq_false_iff, sboxNat_get_eq _ hx] at hb
  have hval := congrArg (fun y ↦ (BitString.equivFin 8 y : ℕ)) hfix
  rw [val_equivFin_proposedSBox] at hval
  exact hb hval

/-- Row-major `proposedSBox` also has zero opposite fixed points (`S(x) ≠ ¬x`). -/
theorem proposedSBox_hasNoOppositeFixedPoints : HasNoOppositeFixedPoints proposedSBox := by
  have h : allPow2 8 0 (fun k ↦ !Nat.beq (xor8 (getByte sboxNat k) k) 255) = true := by rfl
  rw [hasNoOppositeFixedPoints_iff]
  intro x hopp
  have hx := (BitString.equivFin 8 x).isLt
  have hb := allPow2_eq_true h (BitString.equivFin 8 x : ℕ) (Nat.zero_le _) (by simp)
  rw [Bool.not_eq_true', nat_beq_false_iff, sboxNat_get_eq _ hx,
    xor8_eq _ _ (table7_lt_256 _ hx) hx] at hb
  have hxor : proposedSBox x + x = fun _ ↦ true := by
    funext i
    rw [Pi.add_apply, hopp, Bool.add_eq_xor]
    dsimp only
    cases x i <;> rfl
  have hval := congrArg (fun y ↦ (BitString.equivFin 8 y : ℕ)) hxor
  rw [val_equivFin_add, val_equivFin_proposedSBox] at hval
  have h255 : (BitString.equivFin 8 (fun _ ↦ true) : ℕ) = 255 := by
    rw [val_equivFin_eq_sum]
    decide
  rw [h255] at hval
  exact hb hval

/-- Column-major `proposedSBoxColMajor` has the unique fixed point `205` (row 13, col 12 of
Table 7, where `Table7[13][12] = 205 = 12 * 16 + 13`). -/
theorem proposedSBoxColMajor_fixedPoint_iff (x : BitString 8) :
    proposedSBoxColMajor x = x ↔ (BitString.equivFin 8 x : ℕ) = 205 := by
  have h : allPow2 8 0
      (fun k ↦ (Nat.beq (getByte colMajorNat k) k) == Nat.beq k 205) = true := by rfl
  have hb := beq_iff_eq.mp
    (allPow2_eq_true h (BitString.equivFin 8 x : ℕ) (Nat.zero_le _) (by simp))
  have hiff : (getByte colMajorNat (BitString.equivFin 8 x : ℕ) =
      (BitString.equivFin 8 x : ℕ)) ↔ (BitString.equivFin 8 x : ℕ) = 205 := by
    rw [← nat_beq_true_iff, ← nat_beq_true_iff, hb]
  rw [← hiff, ← val_equivFin_proposedSBoxColMajor]
  exact ⟨fun heq ↦ congrArg (fun y ↦ (BitString.equivFin 8 y : ℕ)) heq,
    fun hval ↦ (BitString.equivFin 8).injective (Fin.ext hval)⟩

/-! ### Tables 3 & 4 (Section IV.A): Nonlinearity -/

private def compPack (j : ℕ) : ℕ :=
  packGrid12 (fun v ↦ Nat.sub 2 (Nat.mul 2 (Nat.mod (Nat.div v (Nat.pow 2 j)) 2))) table7FinalSBox

private theorem compPack_eq_sum (j : Fin 8) :
    compPack j.val = ∑ i : Fin 256,
      (if componentFunc proposedSBox j ((BitString.equivFin 8).symm i) then 0 else 2) *
        4096 ^ i.val := by
  rw [compPack, packGrid12_eq_sum _ table7FinalSBox table7_rows table7_cols]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [componentFunc_eval, ← testBit_val_equivFin (proposedSBox _) j, val_equivFin_proposedSBox,
    Equiv.apply_symm_apply]
  simp only [Nat.testBit_eq_decide_div_mod_eq, grid16Get]
  set v := (table7FinalSBox.getD (i.val / 16) []).getD (i.val % 16) 0
  change 2 - 2 * ((v / 2 ^ j.val) % 2) = _
  by_cases hb : (v / 2 ^ j.val) % 2 = 1
  · simp [hb]
  · have h0 : (v / 2 ^ j.val) % 2 = 0 := by omega
    simp [h0]

/-- Table 4 (`paper.md:276-282`): exact nonlinearities `[110, 110, 108, 110, 110, 110, 108, 110]`
of all 8 component Boolean functions `R1..R8` of `proposedSBox`. -/
theorem proposedSBox_component_nonlinearity (j : Fin 8) :
    nonlinearityNat (componentFunc proposedSBox j) = table4ComponentNL.getD j.val 0 := by
  have h : allPow2 3 0
      (fun m ↦ Nat.beq (Nat.div (Nat.sub 256 (swarFWHTMax 8 1 false (compPack m))) 2)
        (table4ComponentNL.getD m 0)) = true := by rfl
  have hsw := swarFWHTMax_eq_walshMax (componentFunc proposedSBox j) (compPack j.val)
    (compPack_eq_sum j)
  rw [nonlinearityNat_eq_div, ← hsw]
  exact nat_beq_true (allPow2_eq_true h j.val (Nat.zero_le _) (by simp))

/-- Column-major `proposedSBoxColMajor` has the exact same component nonlinearities as Table 4. -/
theorem proposedSBoxColMajor_component_nonlinearity (j : Fin 8) :
    nonlinearityNat (componentFunc proposedSBoxColMajor j) = table4ComponentNL.getD j.val 0 := by
  have heq : componentFunc proposedSBoxColMajor j =
      fun x : BitString 8 ↦ componentFunc proposedSBox j fun k ↦ x (nibbleSwap.symm k) := by
    funext x
    simp only [componentFunc_eval, proposedSBoxColMajor_eq_comp_nibbleSwap]
  rw [heq, nonlinearityNat_comp_perm, proposedSBox_component_nonlinearity]

/-- Table 3 & Section IV.A (`paper.md:99, 291`): minimum, maximum, and average nonlinearity of
`proposedSBox` are `NL_min = 108`, `NL_max = 110`, and `NL_avg = 109.5 (= 219 / 2)`. -/
theorem proposedSBox_nonlinearity_summary :
    (Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin 8 ↦ nonlinearityNat (componentFunc proposedSBox j)) = 108) ∧
    (Finset.univ.sup (fun j : Fin 8 ↦ nonlinearityNat (componentFunc proposedSBox j)) = 110) ∧
    ((∑ j : Fin 8, nonlinearity (componentFunc proposedSBox j)) / 8 = 219 / 2) := by
  have hcomp : ∀ j : Fin 8, nonlinearityNat (componentFunc proposedSBox j) =
      table4ComponentNL.getD j.val 0 := proposedSBox_component_nonlinearity
  refine ⟨?_, ?_, ?_⟩
  · simp only [hcomp]
    decide
  · simp only [hcomp]
    decide
  · simp only [nonlinearity_eq_natCast, hcomp, Fin.sum_univ_eight]
    norm_num [table4ComponentNL]

/-- Every component Boolean function of `proposedSBox` is balanced (`walshCoeff _ ∅ = 0`) and
strictly satisfies the balanced 8-bit theoretical bound `nonlinearityNat ≤ 118`. -/
theorem proposedSBox_component_balanced_and_le_118 (j : Fin 8) :
    walshCoeff (componentFunc proposedSBox j) ∅ = 0 ∧
      nonlinearityNat (componentFunc proposedSBox j) ≤ 118 := by
  have heq : componentFunc proposedSBox j = fun x ↦ parityOn {j} (proposedSBoxPerm x) := by
    funext x
    simp [componentFunc_eval, parityOn_singleton, proposedSBoxPerm_apply]
  have hbal : walshCoeff (componentFunc proposedSBox j) ∅ = 0 := by
    rw [heq]
    exact walshCoeff_empty_of_bijective proposedSBoxPerm (Finset.singleton_nonempty j)
  exact ⟨hbal, nonlinearityNat_le_118_of_balanced hbal⟩

/-! ### Tables 1 & 8 (Section IV.E): Bit Independence Criterion (BIC-NL) -/

private def xorCompPack (j k : ℕ) : ℕ :=
  packGrid12 (fun v ↦ Nat.sub 2 (Nat.mul 2
    (Nat.mod (Nat.add (Nat.div v (Nat.pow 2 j)) (Nat.div v (Nat.pow 2 k))) 2))) table7FinalSBox

private theorem xorCompPack_eq_sum (j k : Fin 8) :
    xorCompPack j.val k.val = ∑ i : Fin 256,
      (if (proposedSBox ((BitString.equivFin 8).symm i) j ^^
            proposedSBox ((BitString.equivFin 8).symm i) k) then 0 else 2) *
        4096 ^ i.val := by
  rw [xorCompPack, packGrid12_eq_sum _ table7FinalSBox table7_rows table7_cols]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← testBit_val_equivFin (proposedSBox _) j, ← testBit_val_equivFin (proposedSBox _) k,
    val_equivFin_proposedSBox, Equiv.apply_symm_apply]
  simp only [Nat.testBit_eq_decide_div_mod_eq, grid16Get]
  set v := (table7FinalSBox.getD (i.val / 16) []).getD (i.val % 16) 0
  change 2 - 2 * ((v / 2 ^ j.val + v / 2 ^ k.val) % 2) = _
  by_cases h1 : (v / 2 ^ j.val) % 2 = 1 <;> by_cases h2 : (v / 2 ^ k.val) % 2 = 1
  · have hsum : (v / 2 ^ j.val + v / 2 ^ k.val) % 2 = 0 := by omega
    simp [h1, h2, hsum]
  · have hsum : (v / 2 ^ j.val + v / 2 ^ k.val) % 2 = 1 := by omega
    simp [h1, h2, hsum]
  · have hsum : (v / 2 ^ j.val + v / 2 ^ k.val) % 2 = 1 := by omega
    simp [h1, h2, hsum]
  · have hsum : (v / 2 ^ j.val + v / 2 ^ k.val) % 2 = 0 := by omega
    simp [h1, h2, hsum]

private def checkBICRow (a : ℕ) : Bool :=
  allPow2 3 0 fun b ↦
    if a < b then
      Nat.beq (Nat.div (Nat.sub 256 (swarFWHTMax 8 1 false (xorCompPack a b))) 2)
        ((table8BICNL.getD a []).getD b 0)
    else true

private theorem bic_row_0 : checkBICRow 0 = true := by rfl
private theorem bic_row_1 : checkBICRow 1 = true := by rfl
private theorem bic_row_2 : checkBICRow 2 = true := by rfl
private theorem bic_row_3 : checkBICRow 3 = true := by rfl
private theorem bic_row_4 : checkBICRow 4 = true := by rfl
private theorem bic_row_5 : checkBICRow 5 = true := by rfl
private theorem bic_row_6 : checkBICRow 6 = true := by rfl

private theorem bic_upper_ok {a b : ℕ} (ha : a < 8) (hb : b < 8) (hlt : a < b) :
    (256 - swarFWHTMax 8 1 false (xorCompPack a b)) / 2 =
      (table8BICNL.getD a []).getD b 0 := by
  have hrow : checkBICRow a = true := by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bic_row_0
    · exact bic_row_1
    · exact bic_row_2
    · exact bic_row_3
    · exact bic_row_4
    · exact bic_row_5
    · exact bic_row_6
  have h := allPow2_eq_true hrow b (Nat.zero_le _) (by simpa using hb)
  simp only [hlt, ↓reduceIte] at h
  exact nat_beq_true h

/-- Table 8 (`paper.md:393-405`): all 64 entries of the BIC-NL matrix of `proposedSBox` match
Table 8 entry by entry. -/
theorem proposedSBox_bicNLEntry (j k : Fin 8) :
    bicNLEntryNat proposedSBox j k = (table8BICNL.getD j.val []).getD k.val 0 := by
  have hsym : allPow2 3 0 (fun a ↦ allPow2 3 0 fun b ↦
      Nat.beq ((table8BICNL.getD a []).getD b 0) ((table8BICNL.getD b []).getD a 0)) = true := by
    rfl
  have hdiag : allPow2 3 0 (fun a ↦ Nat.beq ((table8BICNL.getD a []).getD a 0) 0) = true := by rfl
  rcases lt_trichotomy j.val k.val with hlt | heq | hgt
  · have hne : j ≠ k := fun he ↦ by rw [he] at hlt; exact lt_irrefl _ hlt
    have hsw := swarFWHTMax_eq_walshMax (fun x ↦ proposedSBox x j ^^ proposedSBox x k)
      (xorCompPack j.val k.val) (xorCompPack_eq_sum j k)
    rw [bicNLEntryNat_of_ne proposedSBox hne, nonlinearityNat_eq_div, ← hsw]
    exact bic_upper_ok j.isLt k.isLt hlt
  · have hjk : j = k := Fin.ext heq
    subst hjk
    rw [bicNLEntryNat_self]
    exact (nat_beq_true (allPow2_eq_true hdiag j.val (Nat.zero_le _) (by simp))).symm
  · have hne : k ≠ j := fun he ↦ by rw [he] at hgt; exact lt_irrefl _ hgt
    have hsw := swarFWHTMax_eq_walshMax (fun x ↦ proposedSBox x k ^^ proposedSBox x j)
      (xorCompPack k.val j.val) (xorCompPack_eq_sum k j)
    rw [bicNLEntryNat_symm, bicNLEntryNat_of_ne proposedSBox hne, nonlinearityNat_eq_div, ← hsw]
    have hupper := bic_upper_ok k.isLt j.isLt hgt
    have hs := nat_beq_true (allPow2_eq_true
      (allPow2_eq_true hsym j.val (Nat.zero_le _) (by simp)) k.val (Nat.zero_le _) (by simp))
    omega

/-- Column-major `proposedSBoxColMajor` has the exact same Table 8 BIC-NL matrix. -/
theorem proposedSBoxColMajor_bicNLEntry (j k : Fin 8) :
    bicNLEntryNat proposedSBoxColMajor j k = (table8BICNL.getD j.val []).getD k.val 0 := by
  rw [proposedSBoxColMajor_eq_fun]
  exact (bicNLEntryNat_comp_perm nibbleSwap proposedSBox j k).trans (proposedSBox_bicNLEntry j k)

/-- Table 1 & Section IV.E (`paper.md:45, 389`): exact average BIC-NL of `proposedSBox` is
`1451 / 14` (`≈ 103.6429`, reported as `103.6` in Table 1). -/
theorem proposedSBox_bicNLAverage :
    bicNLAverage proposedSBox = 1451 / 14 ∧
      bicNLAverage proposedSBoxColMajor = 1451 / 14 := by
  have h1 : bicNLAverage proposedSBox = 1451 / 14 := by
    rw [bicNLAverage_eq_sum_div]
    simp only [bicNLEntry_eq_natCast, proposedSBox_bicNLEntry, Fin.sum_univ_eight]
    norm_num [table8BICNL]
  exact ⟨h1, by
    rw [proposedSBoxColMajor_eq_fun]
    exact (bicNLAverage_comp_perm nibbleSwap proposedSBox).trans h1⟩

/-! ### Tables 1 & 5 (Section IV.C): Strict Avalanche Criterion (SAC) -/

private def sacFlipCount (i j : ℕ) : ℕ :=
  let mask := Nat.pow 2 i
  let bitDiv := Nat.pow 2 j
  countPow2 8 0 fun k ↦
    !Nat.beq
      (Nat.mod (Nat.div (getByte colMajorNat (xor8 k mask)) bitDiv) 2)
      (Nat.mod (Nat.div (getByte colMajorNat k) bitDiv) 2)

private def checkSACRow (i : ℕ) : Bool :=
  allPow2 3 0 fun j ↦ Nat.beq (sacFlipCount i j) ((table5SACNumerators.getD i []).getD j 0)

private theorem sac_row_0 : checkSACRow 0 = true := by rfl
private theorem sac_row_1 : checkSACRow 1 = true := by rfl
private theorem sac_row_2 : checkSACRow 2 = true := by rfl
private theorem sac_row_3 : checkSACRow 3 = true := by rfl
private theorem sac_row_4 : checkSACRow 4 = true := by rfl
private theorem sac_row_5 : checkSACRow 5 = true := by rfl
private theorem sac_row_6 : checkSACRow 6 = true := by rfl
private theorem sac_row_7 : checkSACRow 7 = true := by rfl

private theorem sacFlipCount_eq_table5 (i j : Fin 8) :
    sacFlipCount i.val j.val = (table5SACNumerators.getD i.val []).getD j.val 0 := by
  have hrow : checkSACRow i.val = true := by
    have hi := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
        i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 by omega) with
      h | h | h | h | h | h | h | h <;> rw [h]
    · exact sac_row_0
    · exact sac_row_1
    · exact sac_row_2
    · exact sac_row_3
    · exact sac_row_4
    · exact sac_row_5
    · exact sac_row_6
    · exact sac_row_7
  exact nat_beq_true (allPow2_eq_true hrow j.val (Nat.zero_le _) (by simp))

private theorem val_equivFin_update_not (x : BitString 8) (i : Fin 8) :
    (BitString.equivFin 8 (Function.update x i (!x i)) : ℕ) =
      (BitString.equivFin 8 x : ℕ) ^^^ 2 ^ i.val := by
  have hadd : Function.update x i (!x i) = x + Pi.single i true := by
    funext m
    by_cases hm : m = i
    · subst hm
      simp [Bool.add_eq_xor]
    · simp [hm, Bool.add_eq_xor, Bool.zero_eq_false]
  rw [hadd, val_equivFin_add]
  congr 1
  rw [val_equivFin_eq_sum]
  have hsingle : ∀ m : Fin 8,
      ((Pi.single i true : BitString 8) m).toNat * 2 ^ m.val =
        if m = i then 2 ^ i.val else 0 := by
    intro m
    by_cases hm : m = i
    · subst hm; simp
    · simp [hm, Bool.zero_eq_false]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem testBit_eq_iff_mod2_eq (u v j : ℕ) :
    (Nat.testBit u j = Nat.testBit v j) ↔ ((u / 2 ^ j) % 2 = (v / 2 ^ j) % 2) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
  constructor <;> intro h <;> omega

/-- Table 5 (`paper.md:303-315`): every `(i, j)` entry of the SAC dependency matrix of
`proposedSBoxColMajor` equals the exact fraction `table5SACNumerators[i][j] / 256`. -/
theorem proposedSBoxColMajor_sacEntry (i j : Fin 8) :
    sacEntry proposedSBoxColMajor i j =
      (((table5SACNumerators.getD i.val []).getD j.val 0 : ℕ) : ℝ) / 256 := by
  rw [sacEntry_eq_card_div]
  have h256 : (2 ^ 8 : ℝ) = 256 := by norm_num
  rw [h256]
  congr 1
  norm_cast
  rw [← sacFlipCount_eq_table5 i j, sacFlipCount, countPow2_eq_card]
  have hpow_lt : 2 ^ i.val < 256 := by
    have hi := i.isLt
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hi) (by norm_num)
  refine Finset.card_bij (fun x _ ↦ BitString.equivFin 8 x) ?_
    (fun _ _ _ _ h ↦ (BitString.equivFin 8).injective h) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add,
      Bool.not_eq_true', nat_beq_false_iff] at hx ⊢
    rw [← testBit_val_equivFin (proposedSBoxColMajor _) j,
      ← testBit_val_equivFin (proposedSBoxColMajor x) j,
      val_equivFin_proposedSBoxColMajor, val_equivFin_proposedSBoxColMajor,
      val_equivFin_update_not, testBit_eq_iff_mod2_eq] at hx
    change (getByte colMajorNat (xor8 (BitString.equivFin 8 x : ℕ) (2 ^ i.val)) / 2 ^ j.val) % 2 ≠
      (getByte colMajorNat (BitString.equivFin 8 x : ℕ) / 2 ^ j.val) % 2
    rw [xor8_eq _ _ (BitString.equivFin 8 x).isLt hpow_lt]
    exact hx
  · intro k hk
    refine ⟨(BitString.equivFin 8).symm k, ?_, Equiv.apply_symm_apply _ k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add,
      Bool.not_eq_true', nat_beq_false_iff] at hk ⊢
    rw [← testBit_val_equivFin (proposedSBoxColMajor _) j,
      ← testBit_val_equivFin (proposedSBoxColMajor _) j,
      val_equivFin_proposedSBoxColMajor, val_equivFin_proposedSBoxColMajor,
      val_equivFin_update_not, Equiv.apply_symm_apply, testBit_eq_iff_mod2_eq]
    change (getByte colMajorNat (xor8 k.val (2 ^ i.val)) / 2 ^ j.val) % 2 ≠
      (getByte colMajorNat k.val / 2 ^ j.val) % 2 at hk
    rw [xor8_eq _ _ k.isLt hpow_lt] at hk
    exact hk

/-- Table 1 & Section IV.C (`paper.md:45, 317`): exact SAC average `2051 / 4096 (= 0.500732421875)`
and exact SAC offset `3 / 4096 (= 0.000732421875)` for both `proposedSBox` and
`proposedSBoxColMajor` (matching Table 1's `0.5007` and `0.0007`). -/
theorem proposedSBox_sac_summary :
    sacAverage proposedSBox = 2051 / 4096 ∧
      sacAverage proposedSBoxColMajor = 2051 / 4096 ∧
      sacOffset proposedSBox = 3 / 4096 ∧
      sacOffset proposedSBoxColMajor = 3 / 4096 := by
  have hcol : sacAverage proposedSBoxColMajor = 2051 / 4096 := by
    rw [sacAverage_eq_sum_div]
    simp only [proposedSBoxColMajor_sacEntry, Fin.sum_univ_eight]
    norm_num [table5SACNumerators]
  have hrow : sacAverage proposedSBox = 2051 / 4096 := by
    rw [proposedSBoxColMajor_eq_fun] at hcol
    exact (sacAverage_comp_perm nibbleSwap proposedSBox).symm.trans hcol
  have hoff_row : sacOffset proposedSBox = 3 / 4096 := by
    rw [sacOffset_eq_abs, hrow]
    norm_num
  have hoff_col : sacOffset proposedSBoxColMajor = 3 / 4096 := by
    rw [sacOffset_eq_abs, hcol]
    norm_num
  exact ⟨hrow, hcol, hoff_row, hoff_col⟩

/-! ### Equation (8) & Tables 2, 9 (Section IV.D): Differential Uniformity & DP -/

private def checkTable9Row (idx : ℕ) : Bool :=
  if idx < 255 then
    Nat.beq (ddtRowMaxNat colMajorNat (Nat.add idx 1)) (getByte table9Nat idx)
  else true

private theorem table9_c00 : allPow2 3 0 checkTable9Row = true := by rfl
private theorem table9_c01 : allPow2 3 8 checkTable9Row = true := by rfl
private theorem table9_c02 : allPow2 3 16 checkTable9Row = true := by rfl
private theorem table9_c03 : allPow2 3 24 checkTable9Row = true := by rfl
private theorem table9_c04 : allPow2 3 32 checkTable9Row = true := by rfl
private theorem table9_c05 : allPow2 3 40 checkTable9Row = true := by rfl
private theorem table9_c06 : allPow2 3 48 checkTable9Row = true := by rfl
private theorem table9_c07 : allPow2 3 56 checkTable9Row = true := by rfl
private theorem table9_c08 : allPow2 3 64 checkTable9Row = true := by rfl
private theorem table9_c09 : allPow2 3 72 checkTable9Row = true := by rfl
private theorem table9_c10 : allPow2 3 80 checkTable9Row = true := by rfl
private theorem table9_c11 : allPow2 3 88 checkTable9Row = true := by rfl
private theorem table9_c12 : allPow2 3 96 checkTable9Row = true := by rfl
private theorem table9_c13 : allPow2 3 104 checkTable9Row = true := by rfl
private theorem table9_c14 : allPow2 3 112 checkTable9Row = true := by rfl
private theorem table9_c15 : allPow2 3 120 checkTable9Row = true := by rfl
private theorem table9_c16 : allPow2 3 128 checkTable9Row = true := by rfl
private theorem table9_c17 : allPow2 3 136 checkTable9Row = true := by rfl
private theorem table9_c18 : allPow2 3 144 checkTable9Row = true := by rfl
private theorem table9_c19 : allPow2 3 152 checkTable9Row = true := by rfl
private theorem table9_c20 : allPow2 3 160 checkTable9Row = true := by rfl
private theorem table9_c21 : allPow2 3 168 checkTable9Row = true := by rfl
private theorem table9_c22 : allPow2 3 176 checkTable9Row = true := by rfl
private theorem table9_c23 : allPow2 3 184 checkTable9Row = true := by rfl
private theorem table9_c24 : allPow2 3 192 checkTable9Row = true := by rfl
private theorem table9_c25 : allPow2 3 200 checkTable9Row = true := by rfl
private theorem table9_c26 : allPow2 3 208 checkTable9Row = true := by rfl
private theorem table9_c27 : allPow2 3 216 checkTable9Row = true := by rfl
private theorem table9_c28 : allPow2 3 224 checkTable9Row = true := by rfl
private theorem table9_c29 : allPow2 3 232 checkTable9Row = true := by rfl
private theorem table9_c30 : allPow2 3 240 checkTable9Row = true := by rfl
private theorem table9_c31 : allPow2 3 248 checkTable9Row = true := by rfl

private theorem table9_q0 (idx : ℕ) (h : idx < 64) : checkTable9Row idx = true := by
  rcases (show idx / 8 = 0 ∨ idx / 8 = 1 ∨ idx / 8 = 2 ∨ idx / 8 = 3 ∨
      idx / 8 = 4 ∨ idx / 8 = 5 ∨ idx / 8 = 6 ∨ idx / 8 = 7 by omega) with
    hq | hq | hq | hq | hq | hq | hq | hq
  · exact allPow2_eq_true table9_c00 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c01 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c02 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c03 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c04 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c05 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c06 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c07 idx (by omega) (by omega)

private theorem table9_q1 (idx : ℕ) (h1 : 64 ≤ idx) (h2 : idx < 128) :
    checkTable9Row idx = true := by
  rcases (show idx / 8 = 8 ∨ idx / 8 = 9 ∨ idx / 8 = 10 ∨ idx / 8 = 11 ∨
      idx / 8 = 12 ∨ idx / 8 = 13 ∨ idx / 8 = 14 ∨ idx / 8 = 15 by omega) with
    hq | hq | hq | hq | hq | hq | hq | hq
  · exact allPow2_eq_true table9_c08 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c09 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c10 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c11 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c12 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c13 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c14 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c15 idx (by omega) (by omega)

private theorem table9_q2 (idx : ℕ) (h1 : 128 ≤ idx) (h2 : idx < 192) :
    checkTable9Row idx = true := by
  rcases (show idx / 8 = 16 ∨ idx / 8 = 17 ∨ idx / 8 = 18 ∨ idx / 8 = 19 ∨
      idx / 8 = 20 ∨ idx / 8 = 21 ∨ idx / 8 = 22 ∨ idx / 8 = 23 by omega) with
    hq | hq | hq | hq | hq | hq | hq | hq
  · exact allPow2_eq_true table9_c16 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c17 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c18 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c19 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c20 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c21 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c22 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c23 idx (by omega) (by omega)

private theorem table9_q3 (idx : ℕ) (h1 : 192 ≤ idx) (h2 : idx < 256) :
    checkTable9Row idx = true := by
  rcases (show idx / 8 = 24 ∨ idx / 8 = 25 ∨ idx / 8 = 26 ∨ idx / 8 = 27 ∨
      idx / 8 = 28 ∨ idx / 8 = 29 ∨ idx / 8 = 30 ∨ idx / 8 = 31 by omega) with
    hq | hq | hq | hq | hq | hq | hq | hq
  · exact allPow2_eq_true table9_c24 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c25 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c26 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c27 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c28 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c29 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c30 idx (by omega) (by omega)
  · exact allPow2_eq_true table9_c31 idx (by omega) (by omega)

private theorem table9_all_ok (idx : ℕ) (hidx : idx < 255) : checkTable9Row idx = true := by
  by_cases h0 : idx < 64
  · exact table9_q0 idx h0
  · by_cases h1 : idx < 128
    · exact table9_q1 idx (by omega) h1
    · by_cases h2 : idx < 192
      · exact table9_q2 idx (by omega) h2
      · exact table9_q3 idx (by omega) (by omega)

/-- Table 9 (`paper.md:409-429`): for every nonzero input difference `dx ∈ 1..255`,
`ddtRowMax proposedSBoxColMajor dx` equals entry `dx - 1` of Table 9 (and the trailing entry
`(15, 15)` of Table 9 is `0`). -/
theorem proposedSBoxColMajor_ddtRowMax_eq_table9 (dx : Fin 255) :
    ddtRowMax proposedSBoxColMajor
        ((BitString.equivFin 8).symm ⟨dx.val + 1, by omega⟩) =
      grid16Get table9DU dx.val := by
  have hdx_ne : (BitString.equivFin 8).symm ⟨dx.val + 1, by omega⟩ ≠ 0 := by
    intro h0
    have hval := congrArg (fun y ↦ (BitString.equivFin 8 y : ℕ)) h0
    rw [Equiv.apply_symm_apply, val_equivFin_zero8] at hval
    simp at hval
  have htbl : ∀ x : BitString 8,
      getByte colMajorNat (BitString.equivFin 8 x : ℕ) =
        (BitString.equivFin 8 (proposedSBoxColMajor x) : ℕ) :=
    fun x ↦ (val_equivFin_proposedSBoxColMajor x).symm
  rw [ddtRowMax_eq_ddtRowMaxNat proposedSBoxColMajor colMajorNat htbl _ hdx_ne,
    Equiv.apply_symm_apply, ← table9Nat_get_eq dx.val (by omega)]
  have h := table9_all_ok dx.val dx.isLt
  simp only [checkTable9Row, dx.isLt, ↓reduceIte] at h
  exact nat_beq_true h

/-- Trailing entry `(15, 15)` of Table 9 is `0`. -/
theorem table9_last_entry : grid16Get table9DU 255 = 0 := by rfl

/-- Equation (8), Table 2 & Section IV.D (`paper.md:72, 381, 385`): exact Differential Uniformity
`DU = 10` and exact Differential Approximation Probability `DP = 5 / 128 (= 0.0390625)` for both
`proposedSBox` and `proposedSBoxColMajor` (matching Table 2's `0.0391`). -/
theorem proposedSBox_differential_summary :
    differentialUniformity proposedSBox = 10 ∧
      differentialUniformity proposedSBoxColMajor = 10 ∧
      differentialProb proposedSBox = 5 / 128 ∧
      differentialProb proposedSBoxColMajor = 5 / 128 := by
  have hmax : allPow2 8 0 (fun k ↦ Nat.ble (getByte table9Nat k) 10) = true := by rfl
  have h52 : getByte table9Nat 52 = 10 := by rfl
  have hdu_col : differentialUniformity proposedSBoxColMajor = 10 := by
    rw [differentialUniformity_eq_sup]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun dx hdx ↦ ?_
      have hne : (BitString.equivFin 8 dx : ℕ) ≠ 0 := by
        intro h0
        have hdx0 : dx = 0 :=
          (BitString.equivFin 8).injective (Fin.ext (h0.trans val_equivFin_zero8.symm))
        exact (Finset.mem_erase.mp hdx).1 hdx0
      have hlt := (BitString.equivFin 8 dx).isLt
      let idx : Fin 255 := ⟨(BitString.equivFin 8 dx : ℕ) - 1, by omega⟩
      have heq : dx = (BitString.equivFin 8).symm ⟨idx.val + 1, by omega⟩ := by
        apply (BitString.equivFin 8).injective
        apply Fin.ext
        rw [Equiv.apply_symm_apply]
        simp only [idx]
        omega
      rw [heq, proposedSBoxColMajor_ddtRowMax_eq_table9 idx,
        ← table9Nat_get_eq idx.val (by omega)]
      exact Nat.ble_eq.mp (allPow2_eq_true hmax idx.val (Nat.zero_le _) (by omega))
    · let dx0 : BitString 8 := (BitString.equivFin 8).symm ⟨53, by norm_num⟩
      have hne : dx0 ≠ 0 := by
        intro h0
        have hval := congrArg (fun y ↦ (BitString.equivFin 8 y : ℕ)) h0
        rw [Equiv.apply_symm_apply, val_equivFin_zero8] at hval
        norm_num at hval
      have hle := Finset.le_sup (s := Finset.univ.erase (0 : BitString 8))
        (f := ddtRowMax proposedSBoxColMajor) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ dx0⟩)
      have hrow := proposedSBoxColMajor_ddtRowMax_eq_table9 ⟨52, by norm_num⟩
      rw [← table9Nat_get_eq 52 (by norm_num), h52] at hrow
      simpa only [dx0, hrow] using hle
  have hdu_row : differentialUniformity proposedSBox = 10 := by
    rw [proposedSBoxColMajor_eq_fun] at hdu_col
    exact (differentialUniformity_comp_perm nibbleSwap proposedSBox).symm.trans hdu_col
  have hdp_row : differentialProb proposedSBox = 5 / 128 := by
    rw [differentialProb_eq_div, hdu_row]
    norm_num
  have hdp_col : differentialProb proposedSBoxColMajor = 5 / 128 := by
    rw [differentialProb_eq_div, hdu_col]
    norm_num
  exact ⟨hdu_row, hdu_col, hdp_row, hdp_col⟩

/-! ### Table 2: Linear Approximation Probability (LP) -/

private def maskPack (b : ℕ) : ℕ :=
  packGrid12 (fun v ↦ Nat.sub 2 (Nat.mul 2 (dotMod2 b v))) table7FinalSBox

private theorem maskPack_eq_sum (b : Fin 256) :
    maskPack b.val = ∑ i : Fin 256,
      (if parityOn (maskOfBitString ((BitString.equivFin 8).symm b))
            (proposedSBox ((BitString.equivFin 8).symm i)) then 0 else 2) *
        4096 ^ i.val := by
  rw [maskPack, packGrid12_eq_sum _ table7FinalSBox table7_rows table7_cols]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hdot := dotMod2_eq_parityOn_toNat ((BitString.equivFin 8).symm b)
    (proposedSBox ((BitString.equivFin 8).symm i))
  rw [Equiv.apply_symm_apply, val_equivFin_proposedSBox, Equiv.apply_symm_apply] at hdot
  change 2 - 2 * dotMod2 b.val (grid16Get table7FinalSBox i.val) = _
  rw [hdot]
  cases parityOn (maskOfBitString ((BitString.equivFin 8).symm b))
      (proposedSBox ((BitString.equivFin 8).symm i)) <;> rfl

private def checkLPMask (b : ℕ) : Bool :=
  if Nat.beq b 0 then true
  else Nat.ble (swarFWHTMax 8 1 true (maskPack b)) 68

private theorem lp_c00 : allPow2 4 0 checkLPMask = true := by rfl
private theorem lp_c01 : allPow2 4 16 checkLPMask = true := by rfl
private theorem lp_c02 : allPow2 4 32 checkLPMask = true := by rfl
private theorem lp_c03 : allPow2 4 48 checkLPMask = true := by rfl
private theorem lp_c04 : allPow2 4 64 checkLPMask = true := by rfl
private theorem lp_c05 : allPow2 4 80 checkLPMask = true := by rfl
private theorem lp_c06 : allPow2 4 96 checkLPMask = true := by rfl
private theorem lp_c07 : allPow2 4 112 checkLPMask = true := by rfl
private theorem lp_c08 : allPow2 4 128 checkLPMask = true := by rfl
private theorem lp_c09 : allPow2 4 144 checkLPMask = true := by rfl
private theorem lp_c10 : allPow2 4 160 checkLPMask = true := by rfl
private theorem lp_c11 : allPow2 4 176 checkLPMask = true := by rfl
private theorem lp_c12 : allPow2 4 192 checkLPMask = true := by rfl
private theorem lp_c13 : allPow2 4 208 checkLPMask = true := by rfl
private theorem lp_c14 : allPow2 4 224 checkLPMask = true := by rfl
private theorem lp_c15 : allPow2 4 240 checkLPMask = true := by rfl

private theorem lp_all_ok (b : ℕ) (hb : b < 256) : checkLPMask b = true := by
  by_cases hhalf : b < 128
  · rcases (show b / 16 = 0 ∨ b / 16 = 1 ∨ b / 16 = 2 ∨ b / 16 = 3 ∨
        b / 16 = 4 ∨ b / 16 = 5 ∨ b / 16 = 6 ∨ b / 16 = 7 by omega) with
      h | h | h | h | h | h | h | h
    · exact allPow2_eq_true lp_c00 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c01 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c02 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c03 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c04 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c05 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c06 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c07 b (by omega) (by omega)
  · rcases (show b / 16 = 8 ∨ b / 16 = 9 ∨ b / 16 = 10 ∨ b / 16 = 11 ∨
        b / 16 = 12 ∨ b / 16 = 13 ∨ b / 16 = 14 ∨ b / 16 = 15 by omega) with
      h | h | h | h | h | h | h | h
    · exact allPow2_eq_true lp_c08 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c09 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c10 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c11 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c12 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c13 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c14 b (by omega) (by omega)
    · exact allPow2_eq_true lp_c15 b (by omega) (by omega)

/-- Table 2 (`paper.md:72`): exact peak linear Walsh amplitude `maxLinearWalsh = 68` and exact
Linear Approximation Probability `LP = 17 / 128 (= 0.1328125)` for both `proposedSBox` and
`proposedSBoxColMajor` (matching Table 2's `0.1328`). -/
theorem proposedSBox_linearApproxProb_summary :
    maxLinearWalsh proposedSBox = 68 ∧
      maxLinearWalsh proposedSBoxColMajor = 68 ∧
      linearApproxProb proposedSBox = 17 / 128 ∧
      linearApproxProb proposedSBoxColMajor = 17 / 128 := by
  have h43 : swarFWHTMax 8 1 true (maskPack 43) = 68 := by rfl
  have hmax_row : maxLinearWalsh proposedSBox = 68 := by
    rw [maxLinearWalsh_eq_sup]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun B hB ↦ ?_
      let bVec : BitString 8 := bitStringOfMask B
      have hB_eq : maskOfBitString bVec = B := maskOfBitString_bitStringOfMask B
      let bFin : Fin 256 := BitString.equivFin 8 bVec
      have hb_ne0 : bFin.val ≠ 0 := by
        intro h0
        have hb0 : bVec = 0 :=
          (BitString.equivFin 8).injective (Fin.ext (h0.trans val_equivFin_zero8.symm))
        have hBe : B = ∅ := by rw [← hB_eq, hb0, maskOfBitString_zero]
        exact (Finset.mem_erase.mp hB).1 hBe
      have hmask : maskOfBitString ((BitString.equivFin 8).symm bFin) = B := by
        simpa [bFin] using hB_eq
      have hsw := swarFWHTMax_eq_sup_nonzero
        (fun x ↦ parityOn (maskOfBitString ((BitString.equivFin 8).symm bFin)) (proposedSBox x))
        (maskPack bFin.val) (maskPack_eq_sum bFin)
      rw [← hmask, ← hsw]
      have h := lp_all_ok bFin.val bFin.isLt
      have hbeq : Nat.beq bFin.val 0 = false := (nat_beq_false_iff _ _).mpr hb_ne0
      simp only [checkLPMask, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h
      exact h
    · let bFin : Fin 256 := ⟨43, by norm_num⟩
      let B0 : Finset (Fin 8) := maskOfBitString ((BitString.equivFin 8).symm bFin)
      have hB0 : B0 ≠ ∅ := by
        intro hempty
        have h0 : (BitString.equivFin 8).symm bFin = 0 :=
          maskOfBitString_injective 8 (hempty.trans (maskOfBitString_zero 8).symm)
        have hval := congrArg (fun y ↦ (BitString.equivFin 8 y : ℕ)) h0
        rw [Equiv.apply_symm_apply, val_equivFin_zero8] at hval
        norm_num [bFin] at hval
      have hle := Finset.le_sup (s := Finset.univ.erase (∅ : Finset (Fin 8)))
        (f := fun B ↦ (Finset.univ.erase (∅ : Finset (Fin 8))).sup fun A ↦
          (walshCoeff (fun x ↦ parityOn B (proposedSBox x)) A).natAbs)
        (Finset.mem_erase.mpr ⟨hB0, Finset.mem_univ B0⟩)
      have hsw := swarFWHTMax_eq_sup_nonzero
        (fun x ↦ parityOn B0 (proposedSBox x)) (maskPack bFin.val) (maskPack_eq_sum bFin)
      rw [← hsw] at hle
      simpa only [bFin, h43] using hle
  have hmax_col : maxLinearWalsh proposedSBoxColMajor = 68 := by
    rw [proposedSBoxColMajor_eq_fun]
    exact (maxLinearWalsh_comp_perm nibbleSwap proposedSBox).trans hmax_row
  have hlp_row : linearApproxProb proposedSBox = 17 / 128 := by
    rw [linearApproxProb_eq_div, hmax_row]
    norm_num
  have hlp_col : linearApproxProb proposedSBoxColMajor = 17 / 128 := by
    rw [linearApproxProb_eq_div, hmax_col]
    norm_num
  exact ⟨hmax_row, hmax_col, hlp_row, hlp_col⟩

end Papers.arxiv_2310_05940
