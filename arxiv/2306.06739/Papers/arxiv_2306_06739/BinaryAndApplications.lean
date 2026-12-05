module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Aharoni, Nir Drucker, Eyal Kushnir,
   Ramy Masalha, Hayim Shaul, "Generating One-Hot Maps under Encryption", arXiv:2306.06739,
   https://arxiv.org/abs/2306.06739, DOI: https://doi.org/10.1007/978-3-031-34671-2_8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06739.CRTConversion
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Conversions, One-Hot Applications, Comparisons, and Tile Tensors

This module formalizes Sections 4.4–4.6, 5, and 6 of Aharoni, Drucker, Kushnir, Masalha, and
Shaul, *Generating One-Hot Maps under Encryption* (`arXiv:2306.06739`):

* **Section 4.4 (`main.tex:569-576, 583-594`) — Binary to one-hot**:
  Binary encoding/decoding (`binaryEncode`, `binaryDecode`), the blending identity
  `binary_mask_blend_eq` (`a * w + (1 - a) * (1 - w) = 1 - w + a * (2 * w - 1)`, `main.tex:573`),
  the slot-wise product conversion `binaryToOneHot` and its arithmetic circuit
  `binaryToOneHotCircuit` (multiplicative depth `≤ Nat.clog 2 d + 1`, exact HE decryption), a
  counterexample `binaryToOneHot_literal_mod_counterexample` to the literal `x % 2^i = 1` mask
  condition (`main.tex:571`), and the `n = 8, a = 3` example (`main.tex:583-594`).
* **Sections 4.5–4.6 (`main.tex:577-582`) — One-hot to binary / CRT / CRT sub-maps**:
  Inner-product conversions `oneHotToBinary`, `oneHotToCRTNumeric`, and `oneHotToCRTSubMap`, plus
  a counterexample to the literal `m_k[i] = i % 2^(k + 1)` mask (`main.tex:578`).
* **Section 5.1 (`main.tex:598-623`) — Single-element comparisons**:
  Algebraic boolean gates (`gateAND`, `gateXOR`, `gateXNOR`, `gateOR`), bit-vector equality
  `bitVecEq`, Hamming XOR-sum `bitVecXorSum` (noting `1 - EQ(s, 0)` vs
  `EQ(s, 0)` on `main.tex:609`) with `xorSumOfDiffsCircuit` (`mulCount = d`, `mulDepth = 1`),
  **complex-plane CKKS bit-pair packing** (`complexBitPack`, proving `complex_mul_conj_eq_sq_norm`
  `d * conj d = ‖d‖^2`, `∑ ‖d[k]‖^2 = bitVecXorSum`, `0 ≤ ‖d[k]‖^2 ≤ 2`, and a counterexample
  disproving strict `< 2` in `main.tex:614`), and the `n = 7, a = 3` one-hot equality example
  (`main.tex:620-622`).
* **Section 5.2 (`main.tex:624-646`) — Greater / less-than maps (Definition 2)**:
  `greaterMap`, `lessThanMap`, `greaterEqMap`, `lessEqMap`, dot-product comparison circuit
  (`mulCount = n`, `mulDepth ≤ 1`), inclusive prefix sum & `OR`-recurrence (producing
  `greaterEqMap`, with a counterexample at `j = a` against Definition 2's strict `greaterMap`),
  and the strict prefix sum & shifted `OR`-recurrence matching Definition 2 exactly.
* **Section 5.3 (`main.tex:647-649`) — Range comparisons**:
  Testing `x ∈ [a, b]` via `AND(GE, LE)` and via a single inner product with `greaterEqMap a -
  greaterMap b`.
* **Section 6 (`main.tex:650-661`) — Packing and tile tensors**:
  `TileShape`, exact bijection `tilePackEquiv`, general padded `tilePack`/`tileUnpack` with
  left-inverse theorem `tileUnpack_tilePack`, SIMD homomorphic addition/Hadamard-product
  commutation, and the concrete shapes `[m/1, n/s]`, `[m/s, n/1]`, and `[m/16, n/64]` (`s = 1024`).
-/

public section

namespace Papers.arxiv_2306_06739

open Cslib.Circuits

/-! ### Section 4.4: Binary representation and Binary-to-One-Hot conversion -/

/-- LSB-first `d`-bit binary encoding of `a ∈ [2 ^ d]` over any ring with `0` and `1`:
`(binaryEncode d a) i = 1` if bit `i` of `a` is set, and `0` otherwise (`main.tex:571`). -/
def binaryEncode {R : Type*} [Zero R] [One R] (d : ℕ) (a : Fin (2 ^ d)) : Fin d → R :=
  fun i => if a.val.testBit i.val then 1 else 0

/-- Numeric value reconstructed from a `d`-bit vector: `∑_{i=0}^{d-1} v[i] * 2^i`
(`main.tex:571, 602`). -/
def binaryDecode {R : Type*} [Semiring R] (d : ℕ) (v : Fin d → R) : R :=
  ∑ i : Fin d, v i * ((2 ^ i.val : ℕ) : R)

private theorem sum_testBit_mul_two_pow (d n : ℕ) :
    ∑ i : Fin d, (if n.testBit i.val then (1 : ℕ) else 0) * 2 ^ i.val = n % 2 ^ d := by
  induction d generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, Nat.mod_one]
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Nat.testBit_succ, Nat.testBit_zero]
    have hshift :
        ∑ x : Fin d, (if (n / 2).testBit x.val then 1 else 0) * 2 ^ (x.val + 1) =
          (∑ x : Fin d, (if (n / 2).testBit x.val then 1 else 0) * 2 ^ x.val) * 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.pow_succ, mul_assoc]
    rw [hshift, ih (n / 2)]
    have hmod : n % 2 ^ (d + 1) = n % 2 + (n / 2 % 2 ^ d) * 2 := by
      have h1 := Nat.div_add_mod n 2
      have h2 := Nat.div_add_mod (n / 2) (2 ^ d)
      have h3 := Nat.div_add_mod n (2 ^ (d + 1))
      have h4 : n / 2 ^ (d + 1) = (n / 2) / 2 ^ d := by
        rw [Nat.pow_succ, mul_comm (2 ^ d) 2, Nat.div_div_eq_div_mul]
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, mul_comm]
      rw [h4, hpow] at h3
      rw [hpow]
      linarith
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    · simp only [h1, decide_true, ↓reduceIte]

/-- Round-trip binary decoding (`main.tex:571`): `∑_{i=0}^{d-1} a[i] * 2^i = a` in any semiring
`R`. -/
theorem binaryDecode_encode {R : Type*} [Semiring R] (d : ℕ) (a : Fin (2 ^ d)) :
    binaryDecode d (binaryEncode (R := R) d a) = (a.val : R) := by
  rw [binaryDecode]
  have hnat := sum_testBit_mul_two_pow d a.val
  rw [Nat.mod_eq_of_lt a.isLt] at hnat
  rw [← hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [binaryEncode, Nat.cast_mul]
  split_ifs <;> simp

/-- Distinct indices in `[2 ^ d]` differ in at least one bit `i < d`. -/
theorem exists_testBit_ne_of_ne {d : ℕ} {a b : Fin (2 ^ d)} (hne : a ≠ b) :
    ∃ i : Fin d, a.val.testBit i.val ≠ b.val.testBit i.val := by
  by_contra hall
  push Not at hall
  have hsum : a.val % 2 ^ d = b.val % 2 ^ d := by
    rw [← sum_testBit_mul_two_pow d a.val, ← sum_testBit_mul_two_pow d b.val]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hall i]
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hsum
  exact hne (Fin.ext hsum)

/-- Binary encoding is injective over any nontrivial ring (`1 ≠ 0`). -/
theorem binaryEncode_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)] (d : ℕ) :
    Function.Injective (binaryEncode (R := R) d) := by
  intro a b hab
  by_contra hne
  rcases exists_testBit_ne_of_ne hne with ⟨i, hi⟩
  have hval := congrFun hab i
  simp only [binaryEncode] at hval
  cases ha : a.val.testBit i.val <;> cases hb : b.val.testBit i.val
  · exact hi (by rw [ha, hb])
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hval
    exact NeZero.ne (1 : R) hval.symm
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hval
    exact NeZero.ne (1 : R) hval
  · exact hi (by rw [ha, hb])

/-- Algebraic blending identity of Section 4.4 (`main.tex:573`):
`a * w + (1 - a) * (1 - w) = 1 - w + a * (2 * w - 1)`, reducing selective bit duplication to one
plaintext-ciphertext multiplication per bit layer. -/
theorem binary_mask_blend_eq {R : Type*} [CommRing R] (a w : R) :
    a * w + (1 - a) * (1 - w) = 1 - w + a * (2 * w - 1) := by
  ring

/-- Pre-computed `i`-th bit plaintext mask `w_i[x] ∈ {0, 1}`: `1` if bit `i` of `x` is set
(`Nat.testBit x i`), and `0` otherwise (`main.tex:571, 578`). -/
def bitMask {R : Type*} [Zero R] [One R] (n i : ℕ) (x : Fin n) : R :=
  if x.val.testBit i then 1 else 0

/-- Duplicated bit layer `a^d_i[x] = 1 - w_i[x] + v[i] * (2 * w_i[x] - 1)` from `main.tex:573`. -/
def binaryDupLayer {R : Type*} [CommRing R] (d : ℕ) (v : Fin d → R) (i : Fin d)
    (x : Fin (2 ^ d)) : R :=
  1 - bitMask (2 ^ d) i.val x + v i * (2 * bitMask (2 ^ d) i.val x - 1)

/-- `binaryDupLayer d v i x` selects `v i` when bit `i` of `x` is `1` and `1 - v i` otherwise. -/
theorem binaryDupLayer_eq_ite {R : Type*} [CommRing R] (d : ℕ) (v : Fin d → R) (i : Fin d)
    (x : Fin (2 ^ d)) :
    binaryDupLayer d v i x = if x.val.testBit i.val then v i else 1 - v i := by
  rw [binaryDupLayer, bitMask]
  split_ifs <;> ring

/-- Binary-to-one-hot conversion (`main.tex:571-574`): slot-wise product of the `d` duplicated bit
layers `a^d_i`. -/
def binaryToOneHot {R : Type*} [CommRing R] (d : ℕ) (v : Fin d → R) : Fin (2 ^ d) → R :=
  fun x => ∏ i : Fin d, binaryDupLayer d v i x

/-- **Main Binary-to-One-Hot Theorem (Section 4.4, `main.tex:571-574`)**: over any commutative
ring `R`, `binaryToOneHot d (binaryEncode d a) = oneHot a`. -/
theorem binaryToOneHot_binaryEncode {R : Type*} [CommRing R] (d : ℕ) (a : Fin (2 ^ d)) :
    binaryToOneHot d (binaryEncode (R := R) d a) = oneHot a := by
  funext x
  rw [binaryToOneHot, oneHot_apply]
  by_cases hxa : x = a
  · subst hxa
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [binaryDupLayer_eq_ite, binaryEncode]
    cases hx : x.val.testBit i.val <;> simp
  · simp only [hxa, ↓reduceIte]
    rcases exists_testBit_ne_of_ne hxa with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [binaryDupLayer_eq_ite, binaryEncode]
    cases hx : x.val.testBit i.val <;> cases ha : a.val.testBit i.val
    · exact absurd (hx.trans ha.symm) hi
    · simp
    · simp
    · exact absurd (hx.trans ha.symm) hi

/-- Counterexample to the literal bit-mask condition `x % 2^i = 1` in Section 4.4
(`main.tex:571`):
1. At `i = 0`, `x % 2 ^ 0 = 0 ≠ 1` for every `x` (in particular at `x = 1`, where bit `0` is `1`);
2. At `i = 2, x = 4`, `4 % 2 ^ 2 = 0 ≠ 1`, whereas bit `2` of `4 = (100)₂` is `1`
   (`Nat.testBit 4 2 = true`). -/
theorem binaryToOneHot_literal_mod_counterexample :
    (1 % 2 ^ 0 ≠ 1 ∧ Nat.testBit 1 0 = true) ∧
    (4 % 2 ^ 2 ≠ 1 ∧ Nat.testBit 4 2 = true) := by
  decide

private def binaryLayerCircuit (F : Type*) [Ring F] (d : ℕ) (x : Fin (2 ^ d)) :
    Circuit (arithSignature F) d d :=
  go d le_rfl
where
  go : (k : ℕ) → k ≤ d → Circuit (arithSignature F) d k
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | k + 1, hk =>
      let w : F := bitMask (2 ^ d) k x
      let single : Circuit (arithSignature F) 1 1 :=
        (shiftConstCircuit (w - 1)).comp (scaleConstCircuit (2 * w - 1))
      (go k (Nat.le_of_succ_le hk)).append
        (single.mapInputs fun _ => ⟨k, hk⟩)

private theorem binaryLayerCircuit_eval {F : Type*} [CommRing F] (d : ℕ) (x : Fin (2 ^ d))
    (v : Fin d → F) (i : Fin d) :
    (binaryLayerCircuit F d x).eval (arithInterpretation F) v i =
      binaryDupLayer d v i x := by
  suffices ∀ (k : ℕ) (hk : k ≤ d) (j : Fin k),
      (binaryLayerCircuit.go F d x k hk).eval (arithInterpretation F) v j =
        binaryDupLayer d v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ x from
    this d le_rfl i
  intro k
  induction k with
  | zero => intro _ j; exact Fin.elim0 j
  | succ k ih =>
    intro hk j
    rw [binaryLayerCircuit.go, Circuit.eval_append]
    refine Fin.lastCases ?_ ?_ j
    · have hadd : (Fin.last k : Fin (k + 1)) = Fin.natAdd k (0 : Fin 1) := by
        apply Fin.ext; simp
      rw [hadd, Fin.append_right, Circuit.eval_mapInputs, Circuit.eval_comp,
        shiftConstCircuit_eval, scaleConstCircuit_eval, binaryDupLayer]
      simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_zero, add_zero]
      ring
    · intro j'
      have hcast : j'.castSucc = Fin.castAdd 1 j' := rfl
      rw [hcast, Fin.append_left]
      exact ih (Nat.le_of_succ_le hk) j'

private theorem mulDepth_binaryLayerCircuit_le (F : Type*) [Ring F] (d : ℕ) (x : Fin (2 ^ d)) :
    mulDepth (binaryLayerCircuit F d x) ≤ 1 := by
  suffices ∀ (k : ℕ) (hk : k ≤ d), mulDepth (binaryLayerCircuit.go F d x k hk) ≤ 1 from
    this d le_rfl
  intro k
  induction k with
  | zero => intro _; rw [binaryLayerCircuit.go, mulDepth_wiring]; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    rw [binaryLayerCircuit.go]
    refine (mulDepth_append_le _ _).trans (max_le (ih (Nat.le_of_succ_le hk)) ?_)
    rw [mulDepth_mapInputs]
    refine (mulDepth_comp_le _ _).trans ?_
    have hshift : mulDepth (shiftConstCircuit (bitMask (R := F) (2 ^ d) k x - 1)) = 0 := by
      rw [mulDepth_eq_sup_eval]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by simp [shiftConstCircuit_depth])
    have hscale : mulDepth (scaleConstCircuit (2 * bitMask (R := F) (2 ^ d) k x - 1)) ≤ 1 := by
      rw [mulDepth_eq_sup_eval]
      exact Finset.sup_le fun j _ => by simp [scaleConstCircuit_depth]
    omega

/-- Explicit `Cslib.Circuits.Circuit` realization of Section 4.4's binary-to-one-hot conversion
(`main.tex:571-574`): computes the `d` blended bit masks and reduces each slot by a balanced
product tree (`prodTreeCircuit`). -/
def binaryToOneHotCircuit (F : Type*) [Ring F] (d : ℕ) :
    Circuit (arithSignature F) d (2 ^ d) :=
  go (2 ^ d) le_rfl
where
  go : (r : ℕ) → r ≤ 2 ^ d → Circuit (arithSignature F) d r
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | r + 1, hr =>
      (go r (Nat.le_of_succ_le hr)).append
        ((prodTreeCircuit F d).comp (binaryLayerCircuit F d ⟨r, hr⟩))

/-- `binaryToOneHotCircuit` computes `binaryToOneHot d` on every input vector `v : Fin d → F`. -/
theorem binaryToOneHotCircuit_eval {F : Type*} [CommRing F] (d : ℕ) (v : Fin d → F)
    (x : Fin (2 ^ d)) :
    (binaryToOneHotCircuit F d).eval (arithInterpretation F) v x = binaryToOneHot d v x := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ d) (j : Fin r),
      (binaryToOneHotCircuit.go F d r hr).eval (arithInterpretation F) v j =
        binaryToOneHot d v ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ from
    this (2 ^ d) le_rfl x
  intro r
  induction r with
  | zero => intro _ j; exact Fin.elim0 j
  | succ r ih =>
    intro hr j
    rw [binaryToOneHotCircuit.go, Circuit.eval_append]
    refine Fin.lastCases ?_ ?_ j
    · have hadd : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by
        apply Fin.ext; simp
      rw [hadd, Fin.append_right, Circuit.eval_comp, prodTreeCircuit_eval, binaryToOneHot]
      exact Finset.prod_congr rfl fun i _ => binaryLayerCircuit_eval d ⟨r, hr⟩ v i
    · intro j'
      have hcast : j'.castSucc = Fin.castAdd 1 j' := rfl
      rw [hcast, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) j'

/-- Multiplicative depth of `binaryToOneHotCircuit F d` is at most `Nat.clog 2 d + 1` (1 plaintext
mask multiplication plus `⌈log₂ d⌉` balanced product-tree levels). -/
theorem mulDepth_binaryToOneHotCircuit_le (F : Type*) [Ring F] (d : ℕ) :
    mulDepth (binaryToOneHotCircuit F d) ≤ Nat.clog 2 d + 1 := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ d),
      mulDepth (binaryToOneHotCircuit.go F d r hr) ≤ Nat.clog 2 d + 1 from
    this (2 ^ d) le_rfl
  intro r
  induction r with
  | zero => intro _; rw [binaryToOneHotCircuit.go, mulDepth_wiring]; exact Nat.zero_le _
  | succ r ih =>
    intro hr
    rw [binaryToOneHotCircuit.go]
    refine (mulDepth_append_le _ _).trans (max_le (ih (Nat.le_of_succ_le hr)) ?_)
    refine (mulDepth_comp_le _ _).trans ?_
    have h1 := mulDepth_binaryLayerCircuit_le F d ⟨r, hr⟩
    have h2 := mulDepth_prodTreeCircuit_le F d
    omega

/-- Exact homomorphic evaluation of `binaryToOneHotCircuit` under any `ExactHE`: decrypting the
encrypted output on `he.enc ∘ binaryEncode d a` recovers `oneHot a`. -/
theorem binaryToOneHotCircuit_exactHE {F C : Type*} [CommRing F] [CommRing C]
    (he : ExactHE F C) (d : ℕ) (a : Fin (2 ^ d)) :
    he.dec ∘ (binaryToOneHotCircuit F d).eval (arithInterpretationWith F he.enc)
        (he.enc ∘ binaryEncode d a) = oneHot a := by
  rw [he.dec_eval_circuit]
  funext x
  rw [binaryToOneHotCircuit_eval, binaryToOneHot_binaryEncode]

/-- Concrete verification of Example (`main.tex:583-594`): for `n = 8` (`d = 3`) and `a = 3`,
the LSB binary representation is `(1, 1, 0)`, the three duplicated layers are
`(0,1,0,1,0,1,0,1)`, `(0,0,1,1,0,0,1,1)`, `(1,1,1,1,0,0,0,0)`, and their slot-wise product is
`oneHot 3`. -/
theorem example_binary_to_oneHot_8_3 :
    binaryEncode (R := ℤ) 3 ⟨3, by decide⟩ = ![1, 1, 0] ∧
    binaryDupLayer (R := ℤ) 3 (binaryEncode 3 ⟨3, by decide⟩) ⟨0, by decide⟩ =
      ![0, 1, 0, 1, 0, 1, 0, 1] ∧
    binaryDupLayer (R := ℤ) 3 (binaryEncode 3 ⟨3, by decide⟩) ⟨1, by decide⟩ =
      ![0, 0, 1, 1, 0, 0, 1, 1] ∧
    binaryDupLayer (R := ℤ) 3 (binaryEncode 3 ⟨3, by decide⟩) ⟨2, by decide⟩ =
      ![1, 1, 1, 1, 0, 0, 0, 0] ∧
    binaryToOneHot (R := ℤ) 3 (binaryEncode 3 ⟨3, by decide⟩) =
      oneHot (R := ℤ) (⟨3, by decide⟩ : Fin 8) := by
  refine ⟨?_, ?_, ?_, ?_, binaryToOneHot_binaryEncode 3 ⟨3, by decide⟩⟩
  · funext i; fin_cases i <;> decide
  · funext x; fin_cases x <;> decide
  · funext x; fin_cases x <;> decide
  · funext x; fin_cases x <;> decide

/-! ### Sections 4.5–4.6: From One-Hot to Binary, Numeric CRT, and CRT Sub-Maps -/

/-- Section 4.5 (`main.tex:578`) conversion from one-hot to binary representation via inner
products with bit masks `bitMask (2 ^ d) k`. -/
def oneHotToBinary {R : Type*} [Semiring R] (d : ℕ) (o : Fin (2 ^ d) → R) : Fin d → R :=
  fun k => dotProduct (bitMask (2 ^ d) k.val) o

/-- Correctness of `oneHotToBinary`: `oneHotToBinary d (oneHot a) = binaryEncode d a`. -/
theorem oneHotToBinary_oneHot {R : Type*} [Semiring R] (d : ℕ) (a : Fin (2 ^ d)) :
    oneHotToBinary d (oneHot (R := R) a) = binaryEncode d a := by
  funext k
  rw [oneHotToBinary, dotProduct_oneHot_right, bitMask, binaryEncode]

/-- Counterexample to the literal Section 4.5 mask `m_k[i] = i % 2^(k + 1)` (`main.tex:578`):
at `n = 8, a = 3, k = 1`, taking the inner product with `i ↦ i % 2^(1 + 1)` returns `3 % 4 = 3`,
which is not even a bit in `{0, 1}` (whereas bit `1` of `3` is `1`). -/
theorem oneHotToBinary_literal_mod_counterexample :
    dotProduct (fun i : Fin 8 => (i.val % 2 ^ (1 + 1) : ℕ)) (oneHot (⟨3, by decide⟩ : Fin 8)) = 3 ∧
    (3 : ℕ) ≠ 0 ∧ (3 : ℕ) ≠ 1 := by
  rw [dotProduct_oneHot_right]
  decide

/-- Section 4.5 (`main.tex:578`) conversion from one-hot to numeric CRT residues via masks
`m_k[i] = i % p_k`. -/
def oneHotToCRTNumeric {R : Type*} [Semiring R] {n k : ℕ} (p : Fin k → ℕ)
    (o : Fin n → R) : Fin k → R :=
  fun j => dotProduct (fun i : Fin n => ((i.val % p j : ℕ) : R)) o

/-- Correctness of `oneHotToCRTNumeric`: evaluating on `oneHot a` yields `a % p j` for each
modulus `p j`. -/
theorem oneHotToCRTNumeric_oneHot {R : Type*} [Semiring R] {n k : ℕ} (p : Fin k → ℕ)
    (a : Fin n) (j : Fin k) :
    oneHotToCRTNumeric (R := R) p (oneHot a) j = ((a.val % p j : ℕ) : R) := by
  rw [oneHotToCRTNumeric, dotProduct_oneHot_right]

/-- Section 4.6 (`main.tex:581`) conversion from a one-hot map of size `n` to a CRT one-hot
sub-map of modulus `mj`: slot `r` is the inner product with the indicator `i % mj = r`. -/
def oneHotToCRTSubMap {R : Type*} [Semiring R] {n : ℕ} (mj : ℕ) (o : Fin n → R) : Fin mj → R :=
  fun r => dotProduct (fun i : Fin n => if i.val % mj = r.val then (1 : R) else 0) o

/-- Correctness of `oneHotToCRTSubMap`: recovers `crtSubMap m hm a.val j` exactly. -/
theorem oneHotToCRTSubMap_oneHot {R : Type*} [Semiring R] {n k : ℕ}
    (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (a : Fin n) (j : Fin k) :
    oneHotToCRTSubMap (m j) (oneHot (R := R) a) = crtSubMap m hm a.val j := by
  funext r
  rw [oneHotToCRTSubMap, dotProduct_oneHot_right, crtSubMap_eq_oneHot, oneHot_apply]
  by_cases h : a.val % m j = r.val
  · have hfin : r = ⟨a.val % m j, Nat.mod_lt a.val (hm j)⟩ := Fin.ext h.symm
    rw [hfin]
    simp only [↓reduceIte]
  · have hfin : r ≠ ⟨a.val % m j, Nat.mod_lt a.val (hm j)⟩ := fun heq =>
      h (congrArg Fin.val heq).symm
    simp only [h, hfin, ↓reduceIte]

/-! ### Section 5.1: Algebraic Gates, Bit-Vector Equality, XOR-Sum, and Complex CKKS Packing -/

/-- Algebraic `AND` gate `x * y` (`main.tex:602`). -/
def gateAND {R : Type*} [Mul R] (x y : R) : R := x * y

/-- Algebraic `XOR` gate `(x - y)^2` (`main.tex:609`). -/
def gateXOR {R : Type*} [Ring R] (x y : R) : R := (x - y) ^ 2

/-- Algebraic `XNOR` gate `1 - (x - y)^2` (`main.tex:602`). -/
def gateXNOR {R : Type*} [Ring R] (x y : R) : R := 1 - (x - y) ^ 2

/-- Algebraic `OR` gate `x + y - x * y` (`main.tex:645`). -/
def gateOR {R : Type*} [Ring R] (x y : R) : R := x + y - x * y

/-- Truth-table verification of `gateAND`, `gateXOR`, `gateXNOR`, and `gateOR` on `{0, 1}`. -/
theorem gates_on_bits {R : Type*} [CommRing R] (p q : Bool) :
    gateAND (if p then (1 : R) else 0) (if q then 1 else 0) = (if (p && q) then 1 else 0) ∧
    gateXOR (if p then (1 : R) else 0) (if q then 1 else 0) = (if (p != q) then 1 else 0) ∧
    gateXNOR (if p then (1 : R) else 0) (if q then 1 else 0) = (if (p == q) then 1 else 0) ∧
    gateOR (if p then (1 : R) else 0) (if q then 1 else 0) = (if (p || q) then 1 else 0) := by
  cases p <;> cases q <;> simp [gateAND, gateXOR, gateXNOR, gateOR]

/-- Bit-vector equality `∏_i XNOR(a[i], b[i])` (`main.tex:602`). -/
def bitVecEq {R : Type*} [CommRing R] {d : ℕ} (a b : Fin d → R) : R :=
  ∏ i : Fin d, gateXNOR (a i) (b i)

/-- Correctness of bit-vector equality (`main.tex:602`): equals `1` if `a = b` and `0` otherwise. -/
theorem bitVecEq_binaryEncode {R : Type*} [CommRing R] {d : ℕ} (a b : Fin (2 ^ d)) :
    bitVecEq (binaryEncode (R := R) d a) (binaryEncode (R := R) d b) = if a = b then 1 else 0 := by
  rw [bitVecEq]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [gateXNOR]
  · simp only [hab, ↓reduceIte]
    rcases exists_testBit_ne_of_ne hab with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [binaryEncode, binaryEncode, gateXNOR]
    cases ha : a.val.testBit i.val <;> cases hb : b.val.testBit i.val
    · exact absurd (ha.trans hb.symm) hi
    · norm_num
    · norm_num
    · exact absurd (ha.trans hb.symm) hi

/-- Hamming XOR-sum `s = ∑_i XOR(a[i], b[i])` (`main.tex:607-609`). -/
def bitVecXorSum {R : Type*} [Ring R] {d : ℕ} (a b : Fin d → R) : R :=
  ∑ i : Fin d, gateXOR (a i) (b i)

/-- Bounds on the Hamming XOR-sum (`main.tex:609`): `0 ≤ s ≤ d` for binary vectors. -/
theorem bitVecXorSum_binaryEncode_bounds {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} (a b : Fin (2 ^ d)) :
    0 ≤ bitVecXorSum (binaryEncode (R := R) d a) (binaryEncode (R := R) d b) ∧
    bitVecXorSum (binaryEncode (R := R) d a) (binaryEncode (R := R) d b) ≤ (d : R) := by
  rw [bitVecXorSum]
  constructor
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · calc
      ∑ i : Fin d, gateXOR (binaryEncode (R := R) d a i) (binaryEncode (R := R) d b i) ≤
        ∑ _i : Fin d, (1 : R) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [gateXOR, binaryEncode, binaryEncode]
        split_ifs <;> norm_num
      _ = (d : R) := by simp

/-- Exact zero characterization of the XOR-sum (`main.tex:609`): `s = 0 ↔ a = b`. -/
theorem bitVecXorSum_binaryEncode_eq_zero_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} (a b : Fin (2 ^ d)) :
    bitVecXorSum (binaryEncode (R := R) d a) (binaryEncode (R := R) d b) = 0 ↔ a = b := by
  constructor
  · intro h0
    by_contra hne
    rcases exists_testBit_ne_of_ne hne with ⟨i, hi⟩
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ gateXOR (binaryEncode (R := R) d a j) (binaryEncode (R := R) d b j) :=
      fun j _ => sq_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 i (Finset.mem_univ i)
    rw [gateXOR, binaryEncode, binaryEncode] at hzero
    cases ha : a.val.testBit i.val <;> cases hb : b.val.testBit i.val
    · exact hi (ha.trans hb.symm)
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hzero; norm_num at hzero
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hzero; norm_num at hzero
    · exact hi (ha.trans hb.symm)
  · rintro rfl
    rw [bitVecXorSum]
    exact Finset.sum_eq_zero fun i _ => by simp [gateXOR]

/-- Counterexample to the literal `1 - EQ(s, 0)` formula for equality in `main.tex:609`:
when `EQ(x, y) = 1 ↔ x = y` (`main.tex:600`), equal inputs give `s = 0` and hence
`1 - EQ(0, 0) = 0 ≠ 1` (`1 - EQ(s, 0)` computes inequality `a ≠ b`; equality is `EQ(s, 0)`). -/
theorem xorSum_literal_one_sub_eq_counterexample :
    let eqInd : ℤ → ℤ → ℤ := fun x y => if x = y then 1 else 0
    let s : ℤ := bitVecXorSum (binaryEncode (R := ℤ) 3 ⟨5, by decide⟩)
      (binaryEncode (R := ℤ) 3 ⟨5, by decide⟩)
    s = 0 ∧ 1 - eqInd s 0 = 0 ∧ eqInd s 0 = 1 := by
  decide

private def squareLayerCircuit (F : Type*) (d : ℕ) : Circuit (arithSignature F) d d :=
  go d le_rfl
where
  go : (k : ℕ) → k ≤ d → Circuit (arithSignature F) d k
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | k + 1, hk =>
      (go k (Nat.le_of_succ_le hk)).append
        ((mulTwoCircuit F).mapInputs fun _ => ⟨k, hk⟩)

private theorem squareLayerCircuit_eval {F : Type*} [Semiring F] (d : ℕ) (x : Fin d → F)
    (i : Fin d) :
    (squareLayerCircuit F d).eval (arithInterpretation F) x i = x i ^ 2 := by
  suffices ∀ (k : ℕ) (hk : k ≤ d) (j : Fin k),
      (squareLayerCircuit.go F d k hk).eval (arithInterpretation F) x j =
        x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ ^ 2 from
    this d le_rfl i
  intro k
  induction k with
  | zero => intro _ j; exact Fin.elim0 j
  | succ k ih =>
    intro hk j
    rw [squareLayerCircuit.go, Circuit.eval_append]
    refine Fin.lastCases ?_ ?_ j
    · have hadd : (Fin.last k : Fin (k + 1)) = Fin.natAdd k (0 : Fin 1) := by
        apply Fin.ext; simp
      rw [hadd, Fin.append_right, Circuit.eval_mapInputs, mulTwoCircuit_eval, sq]
      rfl
    · intro j'
      have hcast : j'.castSucc = Fin.castAdd 1 j' := rfl
      rw [hcast, Fin.append_left]
      exact ih (Nat.le_of_succ_le hk) j'

private theorem mulCount_squareLayerCircuit (F : Type*) (d : ℕ) :
    mulCount (squareLayerCircuit F d) = d := by
  suffices ∀ (k : ℕ) (hk : k ≤ d), mulCount (squareLayerCircuit.go F d k hk) = k from
    this d le_rfl
  intro k
  induction k with
  | zero => intro _; exact mulCount_wiring _
  | succ k ih =>
    intro hk
    simp only [squareLayerCircuit.go, mulCount_append, mulCount_mapInputs, mulCount_mulTwoCircuit,
      ih (Nat.le_of_succ_le hk)]

private theorem mulDepth_squareLayerCircuit_le (F : Type*) (d : ℕ) :
    mulDepth (squareLayerCircuit F d) ≤ 1 := by
  suffices ∀ (k : ℕ) (hk : k ≤ d), mulDepth (squareLayerCircuit.go F d k hk) ≤ 1 from
    this d le_rfl
  intro k
  induction k with
  | zero => intro _; rw [squareLayerCircuit.go, mulDepth_wiring]; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    rw [squareLayerCircuit.go]
    refine (mulDepth_append_le _ _).trans (max_le (ih (Nat.le_of_succ_le hk)) ?_)
    rw [mulDepth_mapInputs, mulDepth_mulTwoCircuit]

/-- Arithmetic circuit computing the XOR-sum `s = ∑_i (diff i)^2` from pre-subtracted bit
differences `diff_i = a_i - b_i` (`main.tex:607-609`): uses exactly `d` multiplications and
multiplicative depth `≤ 1` (`= 1` for `d ≥ 1`). -/
def xorSumOfDiffsCircuit (F : Type*) [Zero F] (d : ℕ) : Circuit (arithSignature F) d 1 :=
  (sumTreeCircuit F d).comp (squareLayerCircuit F d)

/-- `xorSumOfDiffsCircuit` computes `bitVecXorSum a b` on `diff = a - b`. -/
theorem xorSumOfDiffsCircuit_eval {F : Type*} [CommRing F] (d : ℕ) (a b : Fin d → F) :
    (xorSumOfDiffsCircuit F d).eval (arithInterpretation F) (fun i => a i - b i) 0 =
      bitVecXorSum a b := by
  rw [xorSumOfDiffsCircuit, Circuit.eval_comp, sumTreeCircuit_eval, bitVecXorSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [squareLayerCircuit_eval, gateXOR]

/-- Exact multiplication count of `xorSumOfDiffsCircuit F d`: `d` (`main.tex:609`). -/
theorem mulCount_xorSumOfDiffsCircuit (F : Type*) [Zero F] (d : ℕ) :
    mulCount (xorSumOfDiffsCircuit F d) = d := by
  rw [xorSumOfDiffsCircuit, mulCount_comp, mulCount_sumTreeCircuit, mulCount_squareLayerCircuit,
    add_zero]

/-- Multiplicative depth of `xorSumOfDiffsCircuit F d` is at most `1` (`main.tex:609`). -/
theorem mulDepth_xorSumOfDiffsCircuit_le (F : Type*) [Zero F] (d : ℕ) :
    mulDepth (xorSumOfDiffsCircuit F d) ≤ 1 := by
  rw [xorSumOfDiffsCircuit]
  refine (mulDepth_comp_le _ _).trans ?_
  rw [mulDepth_sumTreeCircuit, add_zero]
  exact mulDepth_squareLayerCircuit_le F d

/-- Exact HE correctness of `xorSumOfDiffsCircuit`: decrypting the encrypted output on
`he.enc ∘ (a - b)` recovers `bitVecXorSum a b`. -/
theorem xorSumOfDiffsCircuit_exactHE {F C : Type*} [CommRing F] [Semiring C]
    (he : ExactHE F C) (d : ℕ) (a b : Fin d → F) :
    he.dec ((xorSumOfDiffsCircuit F d).eval (arithInterpretationWith F he.enc)
      (he.enc ∘ fun i => a i - b i) 0) = bitVecXorSum a b := by
  have h := congrFun (he.dec_eval_circuit (xorSumOfDiffsCircuit F d) (fun i => a i - b i)) 0
  simp only [Function.comp_apply, xorSumOfDiffsCircuit_eval] at h
  exact h

/-- Complex-plane CKKS bit-pair packing (`main.tex:611-616`): packs every sequential pair of bits
`(a[2k], a[2k + 1])` into the complex number `a[2k] + i * a[2k + 1] ∈ ℂ`, halving slot count. -/
def complexBitPack {m : ℕ} (a : Fin (2 * m) → ℝ) : Fin m → ℂ :=
  fun k => ⟨a ⟨2 * k.val, by omega⟩, a ⟨2 * k.val + 1, by omega⟩⟩

/-- Complex conjugate product equals squared norm (`main.tex:613-614`):
`z * conj z = (Complex.normSq z : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ)`. -/
theorem complex_mul_conj_eq_sq_norm (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.sq_norm]

/-- Slot-wise squared norm of `d^c = a^c - b^c` equals the sum of the two paired bit XORs. -/
theorem complexBitPack_diff_sq_norm {m : ℕ} (a b : Fin (2 * m) → ℝ) (k : Fin m) :
    ‖complexBitPack a k - complexBitPack b k‖ ^ 2 =
      gateXOR (a ⟨2 * k.val, by omega⟩) (b ⟨2 * k.val, by omega⟩) +
      gateXOR (a ⟨2 * k.val + 1, by omega⟩) (b ⟨2 * k.val + 1, by omega⟩) := by
  rw [Complex.sq_norm, Complex.normSq_apply, complexBitPack, complexBitPack, gateXOR, gateXOR]
  simp only [Complex.sub_re, Complex.sub_im, sq]

/-- **Complex-Plane CKKS Optimization Identity (`main.tex:613-614`)**: summing `‖d^c[k]‖^2` over
the `m = n / 2` complex slots recovers the exact `2 * m`-bit Hamming XOR-sum `bitVecXorSum a b`. -/
theorem complexBitPack_sum_sq_norm_eq_xorSum {m : ℕ} (a b : Fin (2 * m) → ℝ) :
    ∑ k : Fin m, ‖complexBitPack a k - complexBitPack b k‖ ^ 2 = bitVecXorSum a b := by
  simp_rw [complexBitPack_diff_sq_norm]
  rw [Finset.sum_add_distrib, bitVecXorSum]
  have hpart :
      (Finset.univ : Finset (Fin (2 * m))) =
        Finset.univ.image (fun k : Fin m => (⟨2 * k.val, by omega⟩ : Fin (2 * m))) ∪
        Finset.univ.image (fun k : Fin m => (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨⟨k, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    · exact Or.inr ⟨⟨k, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  have hdisj :
      Disjoint
        (Finset.univ.image (fun k : Fin m => (⟨2 * k.val, by omega⟩ : Fin (2 * m))))
        (Finset.univ.image (fun k : Fin m => (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)))) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    have hv := congrArg Fin.val (hk1.trans hk2.symm)
    dsimp only at hv
    omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
  · intro k₁ _ k₂ _ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro k₁ _ k₂ _ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)

/-- Sharp per-slot bound for complex-packed binary vectors (`main.tex:614`):
`0 ≤ ‖d^c[k]‖^2 ≤ 2`, and total sum `0 ≤ ∑_k ‖d^c[k]‖^2 ≤ 2 * m = n` with `= 0 ↔ a = b`. -/
theorem complexBitPack_bounds_and_eq_zero_iff {m : ℕ} {a b : Fin (2 * m) → ℝ}
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    (∀ k : Fin m, 0 ≤ ‖complexBitPack a k - complexBitPack b k‖ ^ 2 ∧
      ‖complexBitPack a k - complexBitPack b k‖ ^ 2 ≤ 2) ∧
    (0 ≤ ∑ k : Fin m, ‖complexBitPack a k - complexBitPack b k‖ ^ 2 ∧
      ∑ k : Fin m, ‖complexBitPack a k - complexBitPack b k‖ ^ 2 ≤ (2 * m : ℝ)) ∧
    (∑ k : Fin m, ‖complexBitPack a k - complexBitPack b k‖ ^ 2 = 0 ↔ a = b) := by
  have hslot : ∀ k : Fin m, 0 ≤ ‖complexBitPack a k - complexBitPack b k‖ ^ 2 ∧
      ‖complexBitPack a k - complexBitPack b k‖ ^ 2 ≤ 2 := by
    intro k
    rw [complexBitPack_diff_sq_norm, gateXOR, gateXOR]
    rcases ha ⟨2 * k.val, by omega⟩ with h1 | h1 <;>
      rcases hb ⟨2 * k.val, by omega⟩ with h2 | h2 <;>
      rcases ha ⟨2 * k.val + 1, by omega⟩ with h3 | h3 <;>
      rcases hb ⟨2 * k.val + 1, by omega⟩ with h4 | h4 <;>
      simp only [h1, h2, h3, h4] <;> norm_num
  refine ⟨hslot, ⟨?_, ?_⟩, ?_⟩
  · exact Finset.sum_nonneg fun k _ => (hslot k).1
  · calc
      ∑ k : Fin m, ‖complexBitPack a k - complexBitPack b k‖ ^ 2 ≤
        ∑ _k : Fin m, (2 : ℝ) := Finset.sum_le_sum fun k _ => (hslot k).2
      _ = (2 * m : ℝ) := by simp [mul_comm]
  · rw [complexBitPack_sum_sq_norm_eq_xorSum, bitVecXorSum]
    constructor
    · intro h0
      funext i
      have hzero :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (a j - b j)).mp h0 i
          (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    · rintro rfl
      exact Finset.sum_eq_zero fun i _ => by dsimp only [gateXOR]; ring

/-- Counterexample disproving the strict subscript bound `‖d^c‖^2 < 2` in `main.tex:614`:
for `m = 1`, `a = (1, 1)` and `b = (0, 0)`, `d^c[0] = 1 + i` satisfies `‖d^c[0]‖^2 = 2` (attaining
equality in the sharp bound `≤ 2`). -/
theorem complexBitPack_normSq_not_strict_lt_two :
    let a : Fin (2 * 1) → ℝ := ![1, 1]
    let b : Fin (2 * 1) → ℝ := ![0, 0]
    ‖complexBitPack (m := 1) a ⟨0, by decide⟩ - complexBitPack (m := 1) b ⟨0, by decide⟩‖ ^ 2 = 2 ∧
    ¬ (‖complexBitPack (m := 1) a ⟨0, by decide⟩ -
        complexBitPack (m := 1) b ⟨0, by decide⟩‖ ^ 2 < 2) := by
  dsimp only
  have hval : ‖complexBitPack (m := 1) (![1, 1] : Fin (2 * 1) → ℝ) ⟨0, by decide⟩ -
      complexBitPack (m := 1) (![0, 0] : Fin (2 * 1) → ℝ) ⟨0, by decide⟩‖ ^ 2 = 2 := by
    rw [complexBitPack_diff_sq_norm, gateXOR, gateXOR]
    norm_num
  exact ⟨hval, by linarith⟩

/-- Concrete verification of Example (`main.tex:620-622`): for `n = 7, a = 3`, the one-hot map is
`(0, 0, 0, 1, 0, 0, 0)`, and reading slot `3` directly checks equality with `0` multiplications. -/
theorem example_oneHot_eq_7_3 :
    oneHot (R := ℕ) (⟨3, by decide⟩ : Fin 7) = ![0, 0, 0, 1, 0, 0, 0] ∧
    oneHot (R := ℕ) (⟨3, by decide⟩ : Fin 7) ⟨3, by decide⟩ = 1 ∧
    oneHot (R := ℕ) (⟨3, by decide⟩ : Fin 7) ⟨5, by decide⟩ = 0 := by
  refine ⟨?_, oneHot_self _, oneHot_ne (by decide)⟩
  funext i
  fin_cases i <;> simp [oneHot_apply]

/-! ### Section 5.2: Greater / Less-Than Maps (Definition 2) and Prefix Sums -/

/-- **Definition 2 (`main.tex:628-637`) — Greater map**: `greaterMap a i = 1` if `a < i` and `0`
if `i ≤ a`. -/
def greaterMap {R : Type*} [Zero R] [One R] {n : ℕ} (a : Fin n) : Fin n → R :=
  fun i => if a < i then 1 else 0

/-- Slot evaluation formula for `greaterMap`. -/
theorem greaterMap_apply {R : Type*} [Zero R] [One R] {n : ℕ} (a i : Fin n) :
    greaterMap (R := R) a i = if a < i then 1 else 0 := by
  rfl

/-- **Definition 2 (`main.tex:628-637`) — Less-than map**: `lessThanMap a i = 1` if `i < a` and
`0` if `i ≥ a`. -/
def lessThanMap {R : Type*} [Zero R] [One R] {n : ℕ} (a : Fin n) : Fin n → R :=
  fun i => if i < a then 1 else 0

/-- Slot evaluation formula for `lessThanMap`. -/
theorem lessThanMap_apply {R : Type*} [Zero R] [One R] {n : ℕ} (a i : Fin n) :
    lessThanMap (R := R) a i = if i < a then 1 else 0 := by
  rfl

/-- Non-strict greater-or-equal map: `greaterEqMap a i = 1` if `a ≤ i` and `0` if `i < a`. -/
def greaterEqMap {R : Type*} [Zero R] [One R] {n : ℕ} (a : Fin n) : Fin n → R :=
  fun i => if a ≤ i then 1 else 0

/-- Slot evaluation formula for `greaterEqMap`. -/
theorem greaterEqMap_apply {R : Type*} [Zero R] [One R] {n : ℕ} (a i : Fin n) :
    greaterEqMap (R := R) a i = if a ≤ i then 1 else 0 := by
  rfl

/-- Non-strict less-or-equal map: `lessEqMap a i = 1` if `i ≤ a` and `0` if `a < i`. -/
def lessEqMap {R : Type*} [Zero R] [One R] {n : ℕ} (a : Fin n) : Fin n → R :=
  fun i => if i ≤ a then 1 else 0

/-- Slot evaluation formula for `lessEqMap`. -/
theorem lessEqMap_apply {R : Type*} [Zero R] [One R] {n : ℕ} (a i : Fin n) :
    lessEqMap (R := R) a i = if i ≤ a then 1 else 0 := by
  rfl

/-- Strict greater comparison via inner product (`main.tex:641`):
`∑_{i=0}^{n-1} AND(o_b[i], g_a[i]) = 1` iff `a < b`. -/
theorem dotProduct_oneHot_greaterMap {R : Type*} [Semiring R] {n : ℕ} (a b : Fin n) :
    dotProduct (oneHot b) (greaterMap (R := R) a) = if a < b then 1 else 0 := by
  rw [dotProduct_oneHot_left, greaterMap]

/-- Strict less-than comparison via inner product: `⟨o_b, lt_a⟩ = 1` iff `b < a`. -/
theorem dotProduct_oneHot_lessThanMap {R : Type*} [Semiring R] {n : ℕ} (a b : Fin n) :
    dotProduct (oneHot b) (lessThanMap (R := R) a) = if b < a then 1 else 0 := by
  rw [dotProduct_oneHot_left, lessThanMap]

/-- Greater-or-equal comparison via inner product: `⟨o_b, ge_a⟩ = 1` iff `a ≤ b`. -/
theorem dotProduct_oneHot_greaterEqMap {R : Type*} [Semiring R] {n : ℕ} (a b : Fin n) :
    dotProduct (oneHot b) (greaterEqMap (R := R) a) = if a ≤ b then 1 else 0 := by
  rw [dotProduct_oneHot_left, greaterEqMap]

/-- Arithmetic circuit for encrypted greater-than comparison (`main.tex:641-643`):
exact `mulCount = n` and `mulDepth ≤ 1`. -/
def greaterCompareCircuit (F : Type*) [Semiring F] (n : ℕ) :
    Circuit (arithSignature F) (n + n) 1 :=
  dotProductCircuit F n

/-- `greaterCompareCircuit` evaluates `⟨o_b, g_a⟩ = (if a < b then 1 else 0)` with exact
multiplication count `n` and multiplicative depth `≤ 1` (`main.tex:643`). -/
theorem greaterCompareCircuit_spec {F : Type*} [CommSemiring F] (n : ℕ) (a b : Fin n) :
    (greaterCompareCircuit F n).eval (arithInterpretation F)
        (Fin.append (oneHot b) (greaterMap a)) 0 = (if a < b then (1 : F) else 0) ∧
    mulCount (greaterCompareCircuit F n) = n ∧
    mulDepth (greaterCompareCircuit F n) ≤ 1 := by
  refine ⟨?_, mulCount_dotProductCircuit F n, mulDepth_dotProductCircuit_le F n⟩
  rw [greaterCompareCircuit, dotProductCircuit_eval, dotProduct_oneHot_greaterMap]

/-- Exact HE correctness of `greaterCompareCircuit`. -/
theorem greaterCompareCircuit_exactHE {F C : Type*} [CommSemiring F] [Semiring C]
    (he : ExactHE F C) {n : ℕ} (a b : Fin n) :
    he.dec ((greaterCompareCircuit F n).eval (arithInterpretationWith F he.enc)
      (he.enc ∘ Fin.append (oneHot b) (greaterMap a)) 0) = if a < b then (1 : F) else 0 := by
  have h := congrFun (he.dec_eval_circuit (greaterCompareCircuit F n)
    (Fin.append (oneHot b) (greaterMap a))) 0
  simp only [Function.comp_apply] at h
  rw [h, (greaterCompareCircuit_spec n a b).1]

/-- Inclusive prefix sum `g[j] = ∑_{i=0}^j o[i]` (`main.tex:645`). -/
def prefixSumInclusive {R : Type*} [AddCommMonoid R] {n : ℕ} (o : Fin n → R) : Fin n → R :=
  fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ j), o i

/-- Inclusive `OR`-recurrence `g[0] = o[0]`, `g[k+1] = OR(o[k+1], g[k])` (`main.tex:645`). -/
def orRecurrenceInclusive {R : Type*} [Ring R] {n : ℕ} (o : Fin n → R) : Fin n → R :=
  fun j => go j.val j.isLt
where
  go : (k : ℕ) → k < n → R
    | 0, hk => o ⟨0, hk⟩
    | k + 1, hk => gateOR (o ⟨k + 1, hk⟩) (go k (by omega))

/-- Inclusive prefix sum on `oneHot a` produces the **greater-or-equal** map `greaterEqMap a`. -/
theorem prefixSumInclusive_oneHot {R : Type*} [Semiring R] {n : ℕ} (a : Fin n) :
    prefixSumInclusive (oneHot (R := R) a) = greaterEqMap a := by
  funext j
  rw [prefixSumInclusive, greaterEqMap]
  by_cases haj : a ≤ j
  · simp only [haj, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · exact oneHot_self a
    · intro i _ hia; exact oneHot_ne hia
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haj⟩) hnot
  · simp only [haj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ j := (Finset.mem_filter.mp hi).2
    exact oneHot_ne fun heq => haj (heq ▸ hle)

/-- Inclusive `OR`-recurrence on `oneHot a` agrees with `prefixSumInclusive` and produces
`greaterEqMap a`. -/
theorem orRecurrenceInclusive_oneHot {R : Type*} [CommRing R] {n : ℕ} (a : Fin n) :
    orRecurrenceInclusive (oneHot (R := R) a) = greaterEqMap a := by
  funext j
  rw [orRecurrenceInclusive, greaterEqMap]
  suffices ∀ (k : ℕ) (hk : k < n),
      orRecurrenceInclusive.go (oneHot (R := R) a) k hk =
        if a.val ≤ k then (1 : R) else 0 by
    exact this j.val j.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    rw [orRecurrenceInclusive.go, oneHot_apply]
    by_cases ha0 : a.val = 0
    · have heq : (⟨0, hk⟩ : Fin n) = a := Fin.ext ha0.symm
      simp [heq, ha0]
    · have hne : (⟨0, hk⟩ : Fin n) ≠ a := fun h => ha0 (congrArg Fin.val h).symm
      have hle : ¬ (a.val ≤ 0) := by omega
      simp [hne, hle]
  | succ k ih =>
    intro hk
    rw [orRecurrenceInclusive.go, ih (by omega), oneHot_apply, gateOR]
    by_cases heq : (⟨k + 1, hk⟩ : Fin n) = a
    · have ha : a.val = k + 1 := (congrArg Fin.val heq).symm
      have hnot : ¬ (a.val ≤ k) := by omega
      have hle : a.val ≤ k + 1 := by omega
      simp only [heq, hnot, hle, ↓reduceIte]
      ring
    · have ha : a.val ≠ k + 1 := fun h => heq (Fin.ext h.symm)
      simp only [heq, ↓reduceIte]
      by_cases hle : a.val ≤ k
      · have hle' : a.val ≤ k + 1 := by omega
        simp only [hle, hle', ↓reduceIte]
        ring
      · have hle' : ¬ (a.val ≤ k + 1) := by omega
        simp only [hle, hle', ↓reduceIte]
        ring

/-- Counterexample showing that the inclusive prefix sum and inclusive `OR`-recurrence on
`main.tex:645` yield `1` at `j = a` (matching `greaterEqMap`), whereas Definition 2
(`main.tex:633`) defines strict `greaterMap a` with value `0` at `j = a`. -/
theorem prefixSum_vs_def2_counterexample :
    prefixSumInclusive (oneHot (R := ℤ) (⟨1, by decide⟩ : Fin 4)) ⟨1, by decide⟩ = 1 ∧
    orRecurrenceInclusive (oneHot (R := ℤ) (⟨1, by decide⟩ : Fin 4)) ⟨1, by decide⟩ = 1 ∧
    greaterMap (R := ℤ) (⟨1, by decide⟩ : Fin 4) ⟨1, by decide⟩ = 0 := by
  rw [prefixSumInclusive_oneHot, orRecurrenceInclusive_oneHot]
  decide

/-- Strict prefix sum `g[j] = ∑_{i < j} o[i]`, repairing `main.tex:645` to match Definition 2's
strict `greaterMap` exactly. -/
def prefixSumStrict {R : Type*} [AddCommMonoid R] {n : ℕ} (o : Fin n → R) : Fin n → R :=
  fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), o i

/-- Shifted strict `OR`-recurrence `g[0] = 0`, `g[k+1] = OR(o[k], g[k])`, matching Definition 2's
strict `greaterMap` exactly. -/
def orRecurrenceStrict {R : Type*} [Ring R] {n : ℕ} (o : Fin n → R) : Fin n → R :=
  fun j => go j.val j.isLt
where
  go : (k : ℕ) → k < n → R
    | 0, _ => 0
    | k + 1, hk => gateOR (o ⟨k, by omega⟩) (go k (by omega))

/-- Strict prefix sum on `oneHot a` equals Definition 2's strict `greaterMap a`. -/
theorem prefixSumStrict_oneHot {R : Type*} [Semiring R] {n : ℕ} (a : Fin n) :
    prefixSumStrict (oneHot (R := R) a) = greaterMap a := by
  funext j
  rw [prefixSumStrict, greaterMap]
  by_cases haj : a < j
  · simp only [haj, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · exact oneHot_self a
    · intro i _ hia; exact oneHot_ne hia
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haj⟩) hnot
  · simp only [haj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hlt : i < j := (Finset.mem_filter.mp hi).2
    exact oneHot_ne fun heq => haj (heq ▸ hlt)

/-- Shifted strict `OR`-recurrence on `oneHot a` equals Definition 2's strict `greaterMap a`. -/
theorem orRecurrenceStrict_oneHot {R : Type*} [CommRing R] {n : ℕ} (a : Fin n) :
    orRecurrenceStrict (oneHot (R := R) a) = greaterMap a := by
  funext j
  rw [orRecurrenceStrict, greaterMap]
  suffices ∀ (k : ℕ) (hk : k < n),
      orRecurrenceStrict.go (oneHot (R := R) a) k hk =
        if a.val < k then (1 : R) else 0 by
    exact this j.val j.isLt
  intro k
  induction k with
  | zero =>
    intro _
    rw [orRecurrenceStrict.go]
    simp
  | succ k ih =>
    intro hk
    rw [orRecurrenceStrict.go, ih (by omega), oneHot_apply, gateOR]
    by_cases heq : (⟨k, by omega⟩ : Fin n) = a
    · have ha : a.val = k := (congrArg Fin.val heq).symm
      have hnot : ¬ (a.val < k) := by omega
      have hlt : a.val < k + 1 := by omega
      simp only [heq, hnot, hlt, ↓reduceIte]
      ring
    · have ha : a.val ≠ k := fun h => heq (Fin.ext h.symm)
      simp only [heq, ↓reduceIte]
      by_cases hlt : a.val < k
      · have hlt' : a.val < k + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte]
        ring
      · have hlt' : ¬ (a.val < k + 1) := by omega
        simp only [hlt, hlt', ↓reduceIte]
        ring

/-! ### Section 5.3: Range Comparisons (`main.tex:647-649`) -/

/-- Closed-interval membership `x ∈ [a, b]` via `AND` of two comparisons (`main.tex:648`). -/
theorem rangeCompare_via_and {R : Type*} [Semiring R] {n : ℕ} (a b x : Fin n) :
    gateAND (if a ≤ x then (1 : R) else 0) (if x ≤ b then 1 else 0) =
      if a ≤ x ∧ x ≤ b then 1 else 0 := by
  rw [gateAND]
  split_ifs <;> simp_all

/-- Range comparison via one-hot inner product with pointwise `AND(greaterEqMap a, lessEqMap b)`. -/
theorem rangeCompare_oneHot_and {R : Type*} [Semiring R] {n : ℕ} (a b x : Fin n) :
    dotProduct (oneHot x) (fun i => gateAND (greaterEqMap (R := R) a i) (lessEqMap b i)) =
      if a ≤ x ∧ x ≤ b then 1 else 0 := by
  rw [dotProduct_oneHot_left, greaterEqMap, lessEqMap, rangeCompare_via_and]

/-- Range comparison via linear difference of greater maps (`a ≤ b`):
`⟨o_x, greaterEqMap a - greaterMap b⟩ = 1` iff `a ≤ x ≤ b` (no multiplication needed to build the
range mask). -/
theorem rangeCompare_oneHot_sub {R : Type*} [Ring R] {n : ℕ} {a b : Fin n} (hab : a ≤ b)
    (x : Fin n) :
    dotProduct (oneHot x) (fun i => greaterEqMap (R := R) a i - greaterMap b i) =
      if a ≤ x ∧ x ≤ b then 1 else 0 := by
  rw [dotProduct_oneHot_left, greaterEqMap, greaterMap]
  by_cases hax : a ≤ x
  · by_cases hxb : x ≤ b
    · have hnot : ¬ (b < x) := not_lt.mpr hxb
      simp [hax, hxb, hnot]
    · have hbx : b < x := lt_of_not_ge hxb
      simp [hax, hxb, hbx]
  · have hnot : ¬ (b < x) := fun hbx => hax (le_trans hab (le_of_lt hbx))
    simp [hax, hnot]

/-! ### Section 6: Packing and Tile Tensors (`main.tex:650-661`) -/

/-- A 2D tile tensor shape `[t₁, t₂]` partitioning an `[m, n]` matrix into ciphertext tiles of
size `s = t₁ * t₂` (`main.tex:656-658`). -/
@[ext] structure TileShape where
  /-- Tile height (rows per tile). -/
  t₁ : ℕ
  /-- Tile width (columns per tile). -/
  t₂ : ℕ
  /-- Positivity of tile height. -/
  t₁_pos : 0 < t₁
  /-- Positivity of tile width. -/
  t₂_pos : 0 < t₂

/-- Ciphertext slot count `s = t₁ * t₂` of a tile shape (`main.tex:656`). -/
def TileShape.slotCount (T : TileShape) : ℕ := T.t₁ * T.t₂

/-- Exact slot count is positive. -/
theorem TileShape.slotCount_pos (T : TileShape) : 0 < T.slotCount :=
  Nat.mul_pos T.t₁_pos T.t₂_pos

/-- Exact bijection between a tiled matrix `Fin (q₁ * t₁) × Fin (q₂ * t₂)` and its flattened
tile-tensor layout `(Fin q₁ × Fin q₂) × Fin (t₁ * t₂)` (`main.tex:656-658`). -/
def tilePackEquiv (T : TileShape) (q₁ q₂ : ℕ) :
    Fin (q₁ * T.t₁) × Fin (q₂ * T.t₂) ≃ (Fin q₁ × Fin q₂) × Fin T.slotCount where
  toFun rc :=
    ((⟨rc.1.val / T.t₁, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq rc.1.isLt (mul_comm _ _))⟩,
      ⟨rc.2.val / T.t₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq rc.2.isLt (mul_comm _ _))⟩),
     ⟨(rc.1.val % T.t₁) * T.t₂ + rc.2.val % T.t₂, by
       have hr : rc.1.val % T.t₁ < T.t₁ := Nat.mod_lt _ T.t₁_pos
       have hc : rc.2.val % T.t₂ < T.t₂ := Nat.mod_lt _ T.t₂_pos
       calc
         (rc.1.val % T.t₁) * T.t₂ + rc.2.val % T.t₂
           < (rc.1.val % T.t₁) * T.t₂ + T.t₂ := Nat.add_lt_add_left hc _
         _ = (rc.1.val % T.t₁ + 1) * T.t₂ := by ring
         _ ≤ T.t₁ * T.t₂ := Nat.mul_le_mul_right _ hr⟩)
  invFun p :=
    (⟨p.1.1.val * T.t₁ + p.2.val / T.t₂, by
       have hs : p.2.val / T.t₂ < T.t₁ :=
         Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (mul_comm T.t₁ T.t₂))
       calc
         p.1.1.val * T.t₁ + p.2.val / T.t₂
           < p.1.1.val * T.t₁ + T.t₁ := Nat.add_lt_add_left hs _
         _ = (p.1.1.val + 1) * T.t₁ := by ring
         _ ≤ q₁ * T.t₁ := Nat.mul_le_mul_right _ p.1.1.isLt⟩,
     ⟨p.1.2.val * T.t₂ + p.2.val % T.t₂, by
       have hs : p.2.val % T.t₂ < T.t₂ := Nat.mod_lt _ T.t₂_pos
       calc
         p.1.2.val * T.t₂ + p.2.val % T.t₂
           < p.1.2.val * T.t₂ + T.t₂ := Nat.add_lt_add_left hs _
         _ = (p.1.2.val + 1) * T.t₂ := by ring
         _ ≤ q₂ * T.t₂ := Nat.mul_le_mul_right _ p.1.2.isLt⟩)
  left_inv rc := by
    apply Prod.ext <;> apply Fin.ext
    · dsimp only
      have hdiv : ((rc.1.val % T.t₁) * T.t₂ + rc.2.val % T.t₂) / T.t₂ = rc.1.val % T.t₁ := by
        rw [mul_comm _ T.t₂, Nat.mul_add_div T.t₂_pos,
          Nat.div_eq_of_lt (Nat.mod_lt _ T.t₂_pos), add_zero]
      rw [hdiv, mul_comm, Nat.div_add_mod]
    · dsimp only
      have hmod : ((rc.1.val % T.t₁) * T.t₂ + rc.2.val % T.t₂) % T.t₂ = rc.2.val % T.t₂ := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ T.t₂_pos)]
      rw [hmod, mul_comm, Nat.div_add_mod]
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext <;> apply Fin.ext
      · dsimp only
        have hs : p.2.val / T.t₂ < T.t₁ :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (mul_comm T.t₁ T.t₂))
        rw [mul_comm _ T.t₁, Nat.mul_add_div T.t₁_pos, Nat.div_eq_of_lt hs, add_zero]
      · dsimp only
        have hs : p.2.val % T.t₂ < T.t₂ := Nat.mod_lt _ T.t₂_pos
        rw [mul_comm _ T.t₂, Nat.mul_add_div T.t₂_pos, Nat.div_eq_of_lt hs, add_zero]
    · apply Fin.ext
      dsimp only
      have hs1 : p.2.val / T.t₂ < T.t₁ :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (mul_comm T.t₁ T.t₂))
      have hs2 : p.2.val % T.t₂ < T.t₂ := Nat.mod_lt _ T.t₂_pos
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs1,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs2, mul_comm, Nat.div_add_mod]

/-- Number of row tiles `⌈m / t₁⌉` needed to cover `m` rows (`[m / t₁, n / t₂]`). -/
def tileRows (T : TileShape) (m : ℕ) : ℕ := (m + T.t₁ - 1) / T.t₁

/-- Number of column tiles `⌈n / t₂⌉` needed to cover `n` columns (`[m / t₁, n / t₂]`). -/
def tileCols (T : TileShape) (n : ℕ) : ℕ := (n + T.t₂ - 1) / T.t₂

/-- General zero-padded tile tensor packing of an arbitrary `[m, n]` matrix into a
`tileRows T m × tileCols T n` grid of `T.slotCount`-slot SIMD vectors (`main.tex:656-658`). -/
def tilePack {R : Type*} [Zero R] (T : TileShape) {m n : ℕ} (M : Fin m → Fin n → R) :
    Fin (tileRows T m) → Fin (tileCols T n) → Fin T.slotCount → R :=
  fun br bc s =>
    let r := br.val * T.t₁ + s.val / T.t₂
    let c := bc.val * T.t₂ + s.val % T.t₂
    if hr : r < m then
      if hc : c < n then M ⟨r, hr⟩ ⟨c, hc⟩ else 0
    else 0

private theorem div_lt_ceil_div {a b : ℕ} (hb : 0 < b) {x : ℕ} (hx : x < a) :
    x / b < (a + b - 1) / b := by
  have ha : 1 ≤ a := by omega
  have hlt : x / b * b + x % b < a := by rw [mul_comm, Nat.div_add_mod]; exact hx
  have hle : (x / b + 1) * b ≤ a + b - 1 := by
    have : x / b * b + b ≤ a + b - 1 := by omega
    linarith
  have hdiv := Nat.div_le_div_right (c := b) hle
  rw [Nat.mul_div_cancel _ hb] at hdiv
  omega

/-- Unpacking a tile tensor back to an `[m, n]` matrix. -/
def tileUnpack {R : Type*} (T : TileShape) {m n : ℕ}
    (P : Fin (tileRows T m) → Fin (tileCols T n) → Fin T.slotCount → R) : Fin m → Fin n → R :=
  fun r c =>
    P ⟨r.val / T.t₁, div_lt_ceil_div T.t₁_pos r.isLt⟩
      ⟨c.val / T.t₂, div_lt_ceil_div T.t₂_pos c.isLt⟩
      ⟨(r.val % T.t₁) * T.t₂ + c.val % T.t₂, by
        have hr : r.val % T.t₁ < T.t₁ := Nat.mod_lt _ T.t₁_pos
        have hc : c.val % T.t₂ < T.t₂ := Nat.mod_lt _ T.t₂_pos
        calc
          (r.val % T.t₁) * T.t₂ + c.val % T.t₂
            < (r.val % T.t₁) * T.t₂ + T.t₂ := Nat.add_lt_add_left hc _
          _ = (r.val % T.t₁ + 1) * T.t₂ := by ring
          _ ≤ T.t₁ * T.t₂ := Nat.mul_le_mul_right _ hr⟩

/-- **Tile-Tensor Round-Trip Theorem (`main.tex:656-658`)**: unpacking a tile-packed matrix
recovers every entry of `M` exactly, regardless of whether `t₁ ∣ m` or `t₂ ∣ n`. -/
theorem tileUnpack_tilePack {R : Type*} [Zero R] (T : TileShape) {m n : ℕ}
    (M : Fin m → Fin n → R) :
    tileUnpack T (tilePack T M) = M := by
  funext r c
  rw [tileUnpack, tilePack]
  have hr_eq : r.val / T.t₁ * T.t₁ + ((r.val % T.t₁) * T.t₂ + c.val % T.t₂) / T.t₂ = r.val := by
    rw [mul_comm _ T.t₂, Nat.mul_add_div T.t₂_pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ T.t₂_pos), add_zero, mul_comm, Nat.div_add_mod]
  have hc_eq : c.val / T.t₂ * T.t₂ + ((r.val % T.t₁) * T.t₂ + c.val % T.t₂) % T.t₂ = c.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ T.t₂_pos), mul_comm,
      Nat.div_add_mod]
  dsimp only
  have hr : r.val / T.t₁ * T.t₁ + ((r.val % T.t₁) * T.t₂ + c.val % T.t₂) / T.t₂ < m := by
    rw [hr_eq]; exact r.isLt
  have hc : c.val / T.t₂ * T.t₂ + ((r.val % T.t₁) * T.t₂ + c.val % T.t₂) % T.t₂ < n := by
    rw [hc_eq]; exact c.isLt
  simp only [hr, hc, ↓reduceDIte]
  congr 1 <;> exact Fin.ext (by assumption)

/-- Pointwise matrix addition commutes with `tilePack`. -/
theorem tilePack_add {R : Type*} [AddZeroClass R] (T : TileShape) {m n : ℕ}
    (M₁ M₂ : Fin m → Fin n → R) (br : Fin (tileRows T m)) (bc : Fin (tileCols T n)) :
    tilePack T (fun r c => M₁ r c + M₂ r c) br bc =
      fun s => tilePack T M₁ br bc s + tilePack T M₂ br bc s := by
  funext s
  simp only [tilePack]
  split_ifs <;> simp

/-- Pointwise matrix (Hadamard) multiplication commutes with `tilePack`. -/
theorem tilePack_mul {R : Type*} [MulZeroClass R] (T : TileShape) {m n : ℕ}
    (M₁ M₂ : Fin m → Fin n → R) (br : Fin (tileRows T m)) (bc : Fin (tileCols T n)) :
    tilePack T (fun r c => M₁ r c * M₂ r c) br bc =
      fun s => tilePack T M₁ br bc s * tilePack T M₂ br bc s := by
  funext s
  simp only [tilePack]
  split_ifs <;> simp

/-- **SIMD Homomorphic Tile-Tensor Commutation (`main.tex:652-658`)**: encrypting each tile of
`M₁` and `M₂` under `he.toSimd T.slotCount`, adding or multiplying tiles homomorphically,
decrypting, and unpacking recovers the exact entrywise matrix sum and Hadamard product. -/
theorem tilePack_simdHE {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (he : ExactHE R₁ R₂) (T : TileShape) {m n : ℕ} (M₁ M₂ : Fin m → Fin n → R₁) :
    let simd := he.toSimd T.slotCount
    tileUnpack T (fun br bc =>
        simd.dec (simd.enc (tilePack T M₁ br bc) + simd.enc (tilePack T M₂ br bc))) =
      (fun r c => M₁ r c + M₂ r c) ∧
    tileUnpack T (fun br bc =>
        simd.dec (simd.enc (tilePack T M₁ br bc) * simd.enc (tilePack T M₂ br bc))) =
      (fun r c => M₁ r c * M₂ r c) := by
  dsimp only
  constructor
  · have h : (fun br bc =>
        (he.toSimd T.slotCount).dec
          ((he.toSimd T.slotCount).enc (tilePack T M₁ br bc) +
            (he.toSimd T.slotCount).enc (tilePack T M₂ br bc))) =
        tilePack T (fun r c => M₁ r c + M₂ r c) := by
      funext br bc
      rw [(he.toSimd T.slotCount).dec_enc_add, tilePack_add]
      rfl
    rw [h, tileUnpack_tilePack]
  · have h : (fun br bc =>
        (he.toSimd T.slotCount).dec
          ((he.toSimd T.slotCount).enc (tilePack T M₁ br bc) *
            (he.toSimd T.slotCount).enc (tilePack T M₂ br bc))) =
        tilePack T (fun r c => M₁ r c * M₂ r c) := by
      funext br bc
      rw [(he.toSimd T.slotCount).dec_enc_mul, tilePack_mul]
      rfl
    rw [h, tileUnpack_tilePack]

/-- Row-wise tile shape `[m/1, n/s]` storing each row in a single `s`-slot ciphertext
(`main.tex:658`). -/
def rowTileShape (s : ℕ) (hs : 0 < s) : TileShape := ⟨1, s, Nat.zero_lt_one, hs⟩

/-- Column-wise tile shape `[m/s, n/1]` storing each column in a single `s`-slot ciphertext
(`main.tex:658`). -/
def colTileShape (s : ℕ) (hs : 0 < s) : TileShape := ⟨s, 1, hs, Nat.zero_lt_one⟩

/-- Concrete verification of Section 6's three packing shapes (`main.tex:658`):
* `[m/1, n/s]`: for `0 < n ≤ s`, uses `m` ciphertexts (`tileRows = m`, `tileCols = 1`);
* `[m/s, n/1]`: for `0 < m ≤ s`, uses `n` ciphertexts (`tileRows = 1`, `tileCols = n`);
* `[m/16, n/64]`: tile size `16 × 64` has exactly `s = 1024` ciphertext slots. -/
theorem example_tileShapes_section6 (m n s : ℕ) (hs : 0 < s)
    (hm : 0 < m) (hms : m ≤ s) (hn : 0 < n) (hns : n ≤ s) :
    tileRows (rowTileShape s hs) m = m ∧
    tileCols (rowTileShape s hs) n = 1 ∧
    tileRows (colTileShape s hs) m = 1 ∧
    tileCols (colTileShape s hs) n = n ∧
    (TileShape.mk 16 64 (by decide) (by decide)).slotCount = 1024 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · simp [tileRows, rowTileShape]
  · simp only [tileCols, rowTileShape]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · simp only [tileRows, colTileShape]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · simp [tileCols, colTileShape]

end Papers.arxiv_2306_06739
