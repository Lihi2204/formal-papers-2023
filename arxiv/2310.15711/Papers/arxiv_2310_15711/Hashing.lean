module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew N. Palmer, Simone Faro, Stefano
   Scafiti, "Efficient Online String Matching through Linked Weak Factors", arXiv:2310.15711,
   https://arxiv.org/abs/2310.15711. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hash Functions and $q$-Gram Chain Combinatorics (`arXiv:2310.15711`, Sections 3.1–3.2)

Defines the shift-then-add hash function $h$ (Eq. (3)–(4), Fig. 1), the single-bit link hash
function $\lambda$ (Eq. (5), Fig. 1), and the $q$-gram chain decomposition of a pattern of length
$m$ (`main.tex:157-166`), and proves their algebraic and combinatorial properties.

## Main definitions

* `Papers.arxiv_2310_15711.bitShift`, `filterMask`, `hashRec`, `hashLoopAux`, `hashPseudocode`,
  `hashGram`: the shift-then-add $q$-gram hash function $h$ (`main.tex:174-188`, Eq. (3)–(4),
  Fig. 1).
* `Papers.arxiv_2310_15711.linkHash`, `linkHashPseudocode`: the single-bit link hash function
  $\lambda(v) = 2^{v \bmod w}$ (`main.tex:190-196`, Eq. (5), Fig. 1).
* `Papers.arxiv_2310_15711.qGramChainEnds`, `qGramChainStarts`, `allAnchorChains`,
  `nonEmptyChains`: the $q$-gram chains partitioning the pattern's $q$-grams (`main.tex:157-166`).

## Main results

* `Papers.arxiv_2310_15711.hashPseudocode_eq_hashRec`: the iterative `Hash(x, p, q, s, 2^α - 1)`
  loop in Fig. 1 (`main.tex:209-213`) computes the recursive Eq. (3) hash `hashRec`
  (`main.tex:174-180`) on the $q$-gram `x[p - q + 1 .. p]`.
* `Papers.arxiv_2310_15711.hashPseudocode_eq_sum_mod`: closed-form polynomial formula
  `(∑ k : Fin q, code x[p + 1 - q + k] * 2 ^ (k * s)) % 2 ^ α`.
* `Papers.arxiv_2310_15711.hashPseudocode_congr_extract`: two equal $q$-grams in any arrays
  hash to identical buckets.
* `Papers.arxiv_2310_15711.linkHashPseudocode_eq_linkHash`, `linkHash_ne_zero`,
  `and_linkHash_ne_zero_iff`: bitmasking equivalence when $w = 2^k$ (`main.tex:196`) and
  single-bit characterization of $\lambda(v) = 2^{v \bmod w}$.
* `Papers.arxiv_2310_15711.length_qGramChainEnds`, `length_nonEmptyChains`,
  `mem_flatten_nonEmptyChains_iff`, `nodup_flatten_nonEmptyChains`,
  `length_flatten_nonEmptyChains`: exact chain lengths $\lfloor (j + 1) / q \rfloor$, chain count
  $\min(m - q + 1, q)$ (`main.tex:157-164`), and partition of all $m - q + 1$ $q$-grams.
-/

public section

namespace Papers.arxiv_2310_15711

/-! ## Hash Function Definitions (Section 3.2, Eqs. (3)–(5), Fig. 1) -/

/-- Bit shift $s = \lfloor \alpha / q \rfloor$ for the shift-then-add hash (`main.tex:185`,
Eq. (4)). -/
@[expose] def bitShift (α q : ℕ) : ℕ :=
  α / q

/-- Bitmask $F' = 2^\alpha - 1$ reducing hash values modulo $2^\alpha$ (`main.tex:188, 230`). -/
@[expose] def filterMask (α : ℕ) : ℕ :=
  2 ^ α - 1

/-- Recursive shift-then-add hash function $h$ over a list of characters (`main.tex:174-180`,
Eq. (3)): $h(\varepsilon) = 0$ and $h(c \cdot u) = (h(u) \cdot 2^s + \mathrm{code}(c)) \bmod
2^\alpha$. -/
@[expose] def hashRec {A : Type*} (code : A → ℕ) (s α : ℕ) : List A → ℕ
  | [] => 0
  | c :: rest => (hashRec code s α rest * 2 ^ s + code c) % 2 ^ α

/-- Inner accumulation loop of `Hash(x, p, q, s, F')` (Fig. 1, `main.tex:210-212`), scanning
`rem` positions downwards from `pos`. -/
@[expose] def hashLoopAux {A : Type*} (code : A → ℕ) (x : Array A) (s : ℕ) :
    ℕ → ℕ → ℕ → ℕ
  | acc, _, 0 => acc
  | acc, pos, rem + 1 =>
    let ch := (x[pos]?.map code).getD 0
    hashLoopAux code x s ((acc <<< s) + ch) (pos - 1) rem

/-- Pseudocode hash function `Hash(x, p, q, s, F')` (Fig. 1, `main.tex:209-213`), hashing the
$q$-gram ending at position `p` in array `x` and masking with `mask`. -/
@[expose] def hashPseudocode {A : Type*} (code : A → ℕ) (x : Array A)
    (p q s mask : ℕ) : ℕ :=
  hashLoopAux code x s 0 p q &&& mask

/-- Convenience wrapper for `hashPseudocode` using `mask = filterMask α`. -/
@[expose] def hashGram {A : Type*} (code : A → ℕ) (x : Array A) (p q s α : ℕ) : ℕ :=
  hashPseudocode code x p q s (filterMask α)

/-- Link hash function $\lambda(v) = 2^{v \bmod w}$ as a $w$-bit word (`main.tex:193`,
Eq. (5)). -/
@[expose] def linkHash (w v : ℕ) : BitVec w :=
  1#w <<< (v % w)

/-- Bitmask implementation `LinkHash(v) = 1 << (v & (w - 1))` (Fig. 1, `main.tex:217-218`),
which agrees with `linkHash` whenever $w$ is a power of two. -/
@[expose] def linkHashPseudocode (w v : ℕ) : BitVec w :=
  1#w <<< (v &&& (w - 1))

/-! ## $q$-Gram Chain Definitions (Section 3.1, `main.tex:157-166`) -/

/-- Ending positions $j, j - q, j - 2q, \dots \ge q - 1$ of the $q$-gram chain anchored at
ending position `j` (`main.tex:157-160`). -/
@[expose] def qGramChainEnds (q j : ℕ) : List ℕ :=
  if _hq : 1 ≤ q then
    if q - 1 ≤ j then
      if 2 * q - 1 ≤ j then
        j :: qGramChainEnds q (j - q)
      else
        [j]
    else []
  else []
termination_by j

/-- Starting positions $i = j - q + 1, j - 2q + 1, \dots \ge 0$ of the $q$-gram chain anchored
at ending position `j` (`main.tex:159`). -/
@[expose] def qGramChainStarts (q j : ℕ) : List ℕ :=
  (qGramChainEnds q j).map (fun p ↦ p + 1 - q)

/-- All $q$-gram chains anchored at $j \in \{m - q, \dots, m - 1\}$ (`main.tex:157`). -/
@[expose] def allAnchorChains (m q : ℕ) : List (List ℕ) :=
  ((List.range q).map (fun t ↦ m - q + t)).map (qGramChainEnds q)

/-- Non-empty $q$-gram chains of a pattern of length `m`, matching the loop in Fig. 1 line 5
(`i` from `min (m - q + 1) q` down to `1`). -/
@[expose] def nonEmptyChains (m q : ℕ) : List (List ℕ) :=
  let k := min (m + 1 - q) q
  (List.range k).map (fun t ↦ qGramChainEnds q (m - (k - t)))

/-! ## Shift-then-Add Hash Equivalence (Eq. (3) and Fig. 1 `Hash`) -/

/-- Base equation for `hashLoopAux` when `rem = 0`. -/
@[simp]
theorem hashLoopAux_zero {A : Type*} (code : A → ℕ) (x : Array A) (s acc pos : ℕ) :
    hashLoopAux code x s acc pos 0 = acc := rfl

/-- Step equation for `hashLoopAux` when `rem = r + 1`. -/
theorem hashLoopAux_succ {A : Type*} (code : A → ℕ) (x : Array A) (s acc pos rem : ℕ) :
    hashLoopAux code x s acc pos (rem + 1) =
      hashLoopAux code x s ((acc <<< s) + (x[pos]?.map code).getD 0) (pos - 1) rem := rfl

/-- Masking characterization of `hashPseudocode`. -/
theorem hashPseudocode_eq_and {A : Type*} (code : A → ℕ) (x : Array A) (p q s mask : ℕ) :
    hashPseudocode code x p q s mask = hashLoopAux code x s 0 p q &&& mask := rfl

/-- Masking with `filterMask α = 2 ^ α - 1` computes remainder modulo `2 ^ α` (`main.tex:188`). -/
theorem and_filterMask_eq_mod (v α : ℕ) : v &&& filterMask α = v % 2 ^ α := by
  simp [filterMask]

/-- `hashPseudocode` with `filterMask α` equals `hashLoopAux ... % 2 ^ α`. -/
theorem hashPseudocode_eq_mod {A : Type*} (code : A → ℕ) (x : Array A) (p q s α : ℕ) :
    hashPseudocode code x p q s (filterMask α) = hashLoopAux code x s 0 p q % 2 ^ α := by
  simpa [hashPseudocode] using and_filterMask_eq_mod (hashLoopAux code x s 0 p q) α

/-- `hashPseudocode` with `filterMask α` always lands in `{0, ..., 2^α - 1}`. -/
theorem hashPseudocode_lt {A : Type*} (code : A → ℕ) (x : Array A) (p q s α : ℕ) :
    hashPseudocode code x p q s (filterMask α) < 2 ^ α := by
  rw [hashPseudocode_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos α)

/-- `hashGram` always lands in `{0, ..., 2^α - 1}`. -/
theorem hashGram_lt {A : Type*} (code : A → ℕ) (x : Array A) (p q s α : ℕ) :
    hashGram code x p q s α < 2 ^ α :=
  hashPseudocode_lt code x p q s α

/-- `hashRec` always lands in `{0, ..., 2^α - 1}`. -/
theorem hashRec_lt {A : Type*} (code : A → ℕ) (s α : ℕ) (u : List A) :
    hashRec code s α u < 2 ^ α := by
  cases u with
  | nil => exact Nat.two_pow_pos α
  | cons c rest => exact Nat.mod_lt _ (Nat.two_pow_pos α)

/-- Peeling off the final (leftmost) iteration of `hashLoopAux`. -/
theorem hashLoopAux_succ_right {A : Type*} (code : A → ℕ) (x : Array A) (s : ℕ) :
    ∀ (rem acc pos : ℕ), rem ≤ pos →
      hashLoopAux code x s acc pos (rem + 1) =
        (hashLoopAux code x s acc pos rem <<< s) + (x[pos - rem]?.map code).getD 0
  | 0, acc, pos, _ => by
    simp [hashLoopAux]
  | rem + 1, acc, pos, hle => by
    have hrem : rem ≤ pos - 1 := by omega
    have hpos : pos - 1 - rem = pos - (rem + 1) := by omega
    change hashLoopAux code x s ((acc <<< s) + (x[pos]?.map code).getD 0) (pos - 1) (rem + 1) = _
    rw [hashLoopAux_succ_right code x s rem _ (pos - 1) hrem, hpos]
    rfl

private theorem extract_toList_cons {A : Type*} (x : Array A) {a b : ℕ}
    (hab : a < b) (hb : b ≤ x.size) :
    (x.extract a b).toList = x[a]'(by omega) :: (x.extract (a + 1) b).toList := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [Array.length_toList, Array.size_extract] at h1
    rw [Array.getElem_toList, Array.getElem_extract]
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.getElem_cons_succ, Array.getElem_toList, Array.getElem_extract]
      congr 1
      omega

/-- Equivalence between Fig. 1's iterative `Hash(x, p, q, s, 2^α - 1)` (`main.tex:209-213`)
and the recursive Eq. (3) hash `hashRec` (`main.tex:174-180`) on `x[p - q + 1 .. p]`. -/
theorem hashPseudocode_eq_hashRec {A : Type*} (code : A → ℕ) (x : Array A)
    {p q s α : ℕ} (hqp : q ≤ p + 1) (hpx : p < x.size) :
    hashPseudocode code x p q s (filterMask α) =
      hashRec code s α (x.extract (p + 1 - q) (p + 1)).toList := by
  rw [hashPseudocode_eq_mod]
  induction q with
  | zero =>
    simp [hashLoopAux, hashRec, Array.extract_empty_of_stop_le_start]
  | succ r ih =>
    have hr : r ≤ p := by omega
    have hrec_prev := ih (by omega)
    rw [hashLoopAux_succ_right code x s r 0 p hr]
    have hpos_eq : p + 1 - (r + 1) = p - r := by omega
    have hnext_eq : p - r + 1 = p + 1 - r := by omega
    rw [hpos_eq, extract_toList_cons x (by omega) (by omega), hnext_eq]
    simp only [hashRec, Nat.shiftLeft_eq]
    have hget : (x[p - r]?.map code).getD 0 = code (x[p - r]'(by omega)) := by
      simp [Array.getElem?_eq_getElem (by omega : p - r < x.size)]
    rw [hget, ← hrec_prev]
    simp [Nat.add_mod, Nat.mul_mod]

/-- Closed-form shift-then-add polynomial formula for `Hash(x, p, q, s, 2^α - 1)`. -/
theorem hashPseudocode_eq_sum_mod {A : Type*} (code : A → ℕ) (x : Array A)
    {p q s α : ℕ} (hqp : q ≤ p + 1) (hpx : p < x.size) :
    hashPseudocode code x p q s (filterMask α) =
      (∑ k : Fin q, code (x[p + 1 - q + k.1]'(by omega)) * 2 ^ (k.1 * s)) % 2 ^ α := by
  rw [hashPseudocode_eq_mod]
  suffices hraw :
      hashLoopAux code x s 0 p q =
        ∑ k : Fin q, code (x[p + 1 - q + k.1]'(by omega)) * 2 ^ (k.1 * s) by
    rw [hraw]
  induction q with
  | zero =>
    simp [hashLoopAux]
  | succ r ih =>
    have hr : r ≤ p := by omega
    rw [hashLoopAux_succ_right code x s r 0 p hr, ih (by omega), Nat.shiftLeft_eq]
    have hget : (x[p - r]?.map code).getD 0 = code (x[p - r]'(by omega)) := by
      simp [Array.getElem?_eq_getElem (by omega : p - r < x.size)]
    rw [hget, Finset.sum_mul, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_mul, pow_zero, mul_one, Nat.add_zero, Fin.val_succ]
    rw [add_comm]
    congr 1
    · congr 2; omega
    · apply Finset.sum_congr rfl
      intro k _
      rw [mul_assoc, ← pow_add, show k.1 * s + s = (k.1 + 1) * s by ring]
      congr 3
      omega

/-- Two equal $q$-grams in any two arrays produce the same hash value. -/
theorem hashPseudocode_congr_extract {A : Type*} (code : A → ℕ) {x y : Array A}
    {p₁ p₂ q s α : ℕ} (hq1 : q ≤ p₁ + 1) (hx1 : p₁ < x.size)
    (hq2 : q ≤ p₂ + 1) (hy2 : p₂ < y.size)
    (heq : x.extract (p₁ + 1 - q) (p₁ + 1) = y.extract (p₂ + 1 - q) (p₂ + 1)) :
    hashPseudocode code x p₁ q s (filterMask α) =
      hashPseudocode code y p₂ q s (filterMask α) := by
  rw [hashPseudocode_eq_hashRec code x hq1 hx1,
    hashPseudocode_eq_hashRec code y hq2 hy2, heq]

/-- Appending a sentinel array `x` to `y` leaves `hashLoopAux` unchanged on positions
`p < y.size`. -/
theorem hashLoopAux_append_left {A : Type*} (code : A → ℕ) (y x : Array A) (s : ℕ) :
    ∀ (rem acc pos : ℕ), pos < y.size →
      hashLoopAux code (y ++ x) s acc pos rem = hashLoopAux code y s acc pos rem
  | 0, _, _, _ => rfl
  | rem + 1, acc, pos, hpos => by
    simp only [hashLoopAux]
    have hget : (y ++ x)[pos]? = y[pos]? := by
      rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem hpos,
        Array.getElem_append_left hpos]
    rw [hget]
    exact hashLoopAux_append_left code y x s rem _ (pos - 1) (by omega)

/-- Appending a sentinel array `x` to `y` leaves `hashPseudocode` unchanged on positions
`p < y.size`. -/
theorem hashPseudocode_append_left {A : Type*} (code : A → ℕ) (y x : Array A)
    {p q s mask : ℕ} (hp : p < y.size) :
    hashPseudocode code (y ++ x) p q s mask = hashPseudocode code y p q s mask := by
  simp only [hashPseudocode, hashLoopAux_append_left code y x s q 0 p hp]

/-- A $q$-gram lying entirely inside the appended sentinel `x` of `y ++ x` hashes identically to
the corresponding $q$-gram in `x`. -/
theorem hashPseudocode_append_right {A : Type*} (code : A → ℕ) (y x : Array A)
    {p q s α : ℕ} (hqp : q ≤ p + 1) (hpx : p < x.size) :
    hashPseudocode code (y ++ x) (y.size + p) q s (filterMask α) =
      hashPseudocode code x p q s (filterMask α) := by
  apply hashPseudocode_congr_extract code (by omega) (by simp; omega) hqp hpx
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_append] at h1 h2
    rw [Array.getElem_extract, Array.getElem_extract,
      Array.getElem_append_right (by omega)]
    congr 1
    omega

/-! ## Link Hash Function $\lambda$ (Eq. (5) and Fig. 1 `LinkHash`) -/

/-- When the word width $w = 2^k$ is a power of two (`main.tex:196`), `LinkHash(v)` using
`v & (w - 1)` agrees identically with `linkHash w v = 1#w <<< (v % w)`. -/
theorem linkHashPseudocode_eq_linkHash (k v : ℕ) :
    linkHashPseudocode (2 ^ k) v = linkHash (2 ^ k) v := by
  simp [linkHashPseudocode, linkHash, Nat.and_two_pow_sub_one_eq_mod]

/-- Numerical value of `linkHash w v`: `(linkHash w v).toNat = 2 ^ (v % w)` for `1 ≤ w`
(`main.tex:193`, Eq. (5)). -/
theorem linkHash_toNat {w : ℕ} (hw : 1 ≤ w) (v : ℕ) :
    (linkHash w v).toNat = 2 ^ (v % w) := by
  have hlt : v % w < w := Nat.mod_lt v (by omega)
  have hpow : 2 ^ (v % w) < 2 ^ w := Nat.pow_lt_pow_right (by omega) hlt
  simp only [linkHash, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1mod : 1 % 2 ^ w = 1 :=
    Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega)
  rw [h1mod, one_mul, Nat.mod_eq_of_lt hpow]

/-- `linkHash w v` is always nonzero when `1 ≤ w`. -/
theorem linkHash_ne_zero {w : ℕ} (hw : 1 ≤ w) (v : ℕ) : linkHash w v ≠ 0#w := by
  intro h
  have h0 : (linkHash w v).toNat = 0 := by simp [h]
  rw [linkHash_toNat hw] at h0
  exact (Nat.two_pow_pos (v % w)).ne' h0

/-- Exact bit characterization of `linkHash w v`: bit `b < w` is set iff `b = v % w`. -/
theorem getLsbD_linkHash {w : ℕ} (hw : 1 ≤ w) (v b : ℕ) :
    (linkHash w v).getLsbD b = decide (b = v % w) := by
  change (linkHash w v).toNat.testBit b = decide (b = v % w)
  rw [linkHash_toNat hw, Nat.testBit_two_pow]
  by_cases h : v % w = b
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Testing `(z &&& linkHash w v) ≠ 0#w` is equivalent to testing bit `v % w` of `z`. -/
theorem and_linkHash_ne_zero_iff {w : ℕ} (hw : 1 ≤ w) (z : BitVec w) (v : ℕ) :
    (z &&& linkHash w v) ≠ 0#w ↔ z.getLsbD (v % w) = true := by
  constructor
  · intro hne
    by_contra hfalse
    have hz : z.getLsbD (v % w) = false := Bool.eq_false_iff.mpr hfalse
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, getLsbD_linkHash hw v i, BitVec.getLsbD_zero]
    by_cases heq : i = v % w
    · subst heq; simp [hz]
    · simp [heq]
  · intro htrue hzero
    have hbit := congrArg (fun x : BitVec w ↦ x.getLsbD (v % w)) hzero
    simp only [BitVec.getLsbD_and, getLsbD_linkHash hw v (v % w), decide_true,
      BitVec.getLsbD_zero, htrue, Bool.and_true] at hbit
    exact Bool.noConfusion hbit

/-- Setting `linkHash w v` into `z` via bitwise OR ensures the link test succeeds. -/
theorem or_and_linkHash_ne_zero {w : ℕ} (hw : 1 ≤ w) (z : BitVec w) (v : ℕ) :
    ((z ||| linkHash w v) &&& linkHash w v) ≠ 0#w := by
  rw [and_linkHash_ne_zero_iff hw]
  simp [BitVec.getLsbD_or, getLsbD_linkHash hw v (v % w)]

/-- Bitwise OR with `linkHash w v` always yields a nonzero word when `1 ≤ w`. -/
theorem or_linkHash_ne_zero {w : ℕ} (hw : 1 ≤ w) (z : BitVec w) (v : ℕ) :
    (z ||| linkHash w v) ≠ 0#w := by
  intro h
  have hbit := congrArg (fun x : BitVec w ↦ x.getLsbD (v % w)) h
  simp only [BitVec.getLsbD_or, getLsbD_linkHash hw v (v % w),
    decide_true, Bool.or_true, BitVec.getLsbD_zero] at hbit
  exact Bool.noConfusion hbit

/-- Bitwise OR preserves existing link tests (`z & mask ≠ 0 → (z | extra) & mask ≠ 0`). -/
theorem or_preserves_and_linkHash {w : ℕ} (hw : 1 ≤ w) (z extra : BitVec w) (v : ℕ)
    (h : (z &&& linkHash w v) ≠ 0#w) : ((z ||| extra) &&& linkHash w v) ≠ 0#w := by
  rw [and_linkHash_ne_zero_iff hw] at h ⊢
  simp [BitVec.getLsbD_or, h]

/-- Bitwise OR preserves nonzeroness. -/
theorem or_ne_zero_of_left {w : ℕ} {z extra : BitVec w} (hz : z ≠ 0#w) :
    (z ||| extra) ≠ 0#w := by
  intro h
  apply hz
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hbit := congrArg (fun x : BitVec w ↦ x.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbit
  simpa using hbit.1

/-! ## $q$-Gram Chain Combinatorics (Section 3.1, `main.tex:157-166`) -/

/-- Exact length of the $q$-gram chain anchored at ending position `j`:
$\lfloor (j + 1) / q \rfloor$ (`main.tex:157`). -/
theorem length_qGramChainEnds {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    (qGramChainEnds q j).length = (j + 1) / q := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [qGramChainEnds]
    simp only [hq, ↓reduceDIte]
    by_cases h1 : q - 1 ≤ j
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 2 * q - 1 ≤ j
      · simp only [h2, ↓reduceIte, List.length_cons]
        rw [ih (j - q) (by omega)]
        have hstep : j + 1 = (j - q + 1) + q := by omega
        rw [hstep, Nat.add_div_right _ (by omega)]
      · simp only [h2, ↓reduceIte, List.length_singleton]
        exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
    · simp only [h1, ↓reduceIte, List.length_nil]
      exact (Nat.div_eq_of_lt (by omega)).symm

/-- Exact length of `qGramChainStarts q j`: $\lfloor (j + 1) / q \rfloor$. -/
theorem length_qGramChainStarts {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    (qGramChainStarts q j).length = (j + 1) / q := by
  simp [qGramChainStarts, length_qGramChainEnds hq]

/-- Membership characterization for `qGramChainEnds q j`: `p` belongs to the chain anchored at `j`
iff `q - 1 ≤ p ≤ j` and `p ≡ j (mod q)`. -/
theorem mem_qGramChainEnds_iff {q : ℕ} (hq : 1 ≤ q) (j p : ℕ) :
    p ∈ qGramChainEnds q j ↔ q - 1 ≤ p ∧ p ≤ j ∧ p % q = j % q := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [qGramChainEnds]
    simp only [hq, ↓reduceDIte]
    by_cases h1 : q - 1 ≤ j
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 2 * q - 1 ≤ j
      · simp only [h2, ↓reduceIte, List.mem_cons]
        rw [ih (j - q) (by omega)]
        have hmod : (j - q) % q = j % q := by
          have : j = (j - q) + q := by omega
          conv_rhs => rw [this, Nat.add_mod_right]
        rw [hmod]
        constructor
        · rintro (rfl | ⟨hp1, hp2, hp3⟩)
          · exact ⟨h1, le_rfl, rfl⟩
          · exact ⟨hp1, by omega, hp3⟩
        · rintro ⟨hp1, hp2, hp3⟩
          by_cases heq : p = j
          · exact Or.inl heq
          · right
            refine ⟨hp1, ?_, hp3⟩
            have h1' : j = q * (j / q) + j % q := (Nat.div_add_mod j q).symm
            have h2' : p = q * (p / q) + p % q := (Nat.div_add_mod p q).symm
            have hlt_div : p / q < j / q := by
              by_contra hge
              have hle : j / q ≤ p / q := Nat.le_of_not_lt hge
              have := Nat.mul_le_mul_left q hle
              omega
            have hstep : q * (p / q) + q ≤ q * (j / q) := by
              have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hlt_div)
              linarith
            omega
      · simp only [h2, ↓reduceIte, List.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨h1, le_rfl, rfl⟩
        · rintro ⟨hp1, hp2, hp3⟩
          have hdiff : j - p < q := by omega
          have h1' : j = q * (j / q) + j % q := (Nat.div_add_mod j q).symm
          have h2' : p = q * (p / q) + p % q := (Nat.div_add_mod p q).symm
          have hle_div : p / q ≤ j / q := Nat.div_le_div_right hp2
          by_cases heq_div : p / q = j / q
          · rw [heq_div, hp3] at h2'; omega
          · exfalso
            have hlt_div : p / q < j / q := lt_of_le_of_ne hle_div heq_div
            have hstep : q * (p / q) + q ≤ q * (j / q) := by
              have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hlt_div)
              linarith
            omega
    · simp only [h1, ↓reduceIte, List.not_mem_nil, false_iff]
      omega

/-- Elements of `qGramChainEnds q j` are strictly decreasing. -/
theorem pairwise_gt_qGramChainEnds {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    (qGramChainEnds q j).Pairwise (· > ·) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [qGramChainEnds]
    simp only [hq, ↓reduceDIte]
    split_ifs with h1 h2
    · rw [List.pairwise_cons]
      refine ⟨fun p hp ↦ ?_, ih (j - q) (by omega)⟩
      have hmem := (mem_qGramChainEnds_iff hq (j - q) p).mp hp
      omega
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil

/-- `qGramChainEnds q j` has no duplicate elements. -/
theorem nodup_qGramChainEnds {q : ℕ} (hq : 1 ≤ q) (j : ℕ) : (qGramChainEnds q j).Nodup :=
  (pairwise_gt_qGramChainEnds hq j).imp (fun h ↦ Nat.ne_of_gt h)

/-- Number of distinct non-empty $q$-gram chains is $\min(m - q + 1, q)$ (`main.tex:164`). -/
theorem length_nonEmptyChains (m q : ℕ) :
    (nonEmptyChains m q).length = min (m + 1 - q) q := by
  simp [nonEmptyChains]

/-- When $m < 2q - 1$ (and $q \le m$), the pattern has $m - q + 1$ distinct chains
(`main.tex:164`). -/
theorem length_nonEmptyChains_of_lt {m q : ℕ} (h : m < 2 * q - 1) :
    (nonEmptyChains m q).length = m + 1 - q := by
  rw [length_nonEmptyChains]
  omega

/-- When $m \ge 2q - 1$, the pattern has $q$ distinct chains (`main.tex:164`). -/
theorem length_nonEmptyChains_of_ge {m q : ℕ} (h : 2 * q - 1 ≤ m) :
    (nonEmptyChains m q).length = q := by
  rw [length_nonEmptyChains]
  omega

/-- When $m = q \ge 1$, there is 1 chain containing 1 $q$-gram (`main.tex:164`). -/
theorem nonEmptyChains_of_eq {q : ℕ} (hq : 1 ≤ q) :
    nonEmptyChains q q = [[q - 1]] := by
  have hmin : min (q + 1 - q) q = 1 := by omega
  simp only [nonEmptyChains, hmin, List.range_one, List.map_cons, List.map_nil, Nat.sub_zero]
  congr 1
  rw [qGramChainEnds]
  simp only [hq, ↓reduceDIte, le_rfl, ↓reduceIte]
  split_ifs with h2
  · omega
  · rfl

/-- Every chain in `nonEmptyChains m q` is non-empty when `1 ≤ q ≤ m`. -/
theorem nonEmptyChains_all_nonempty {m q : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    ∀ c ∈ nonEmptyChains m q, c ≠ [] := by
  intro c hc
  simp only [nonEmptyChains, List.mem_map, List.mem_range] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  intro hemp
  have hlen := congrArg List.length hemp
  rw [length_qGramChainEnds hq, List.length_nil] at hlen
  have hpos : q ≤ m - (min (m + 1 - q) q - t) + 1 := by omega
  have : 1 ≤ (m - (min (m + 1 - q) q - t) + 1) / q := Nat.div_pos hpos (by omega)
  omega

/-- The non-empty chains partition all $q$-gram ending positions `{q - 1, ..., m - 1}`. -/
theorem mem_flatten_nonEmptyChains_iff {m q p : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    p ∈ (nonEmptyChains m q).flatten ↔ q - 1 ≤ p ∧ p < m := by
  simp only [List.mem_flatten, nonEmptyChains, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c, ⟨t, ht, rfl⟩, hp⟩
    rw [mem_qGramChainEnds_iff hq] at hp
    omega
  · rintro ⟨hp1, hp2⟩
    set k := min (m + 1 - q) q
    have hk : 1 ≤ k := by omega
    let r := (m - 1 - p) % q
    have hr_lt : r < q := Nat.mod_lt _ (by omega)
    let j := m - 1 - r
    have hj_ge_p : p ≤ j := by
      have : r ≤ m - 1 - p := Nat.mod_le _ _
      omega
    have hr_lt_k : r < k := by
      have : m - 1 - r ≥ q - 1 := by omega
      omega
    refine ⟨qGramChainEnds q j, ⟨k - 1 - r, by omega, ?_⟩, ?_⟩
    · congr 1; omega
    · rw [mem_qGramChainEnds_iff hq]
      refine ⟨hp1, hj_ge_p, ?_⟩
      have hdvd : q ∣ (j - p) := by
        have hdm := Nat.div_add_mod (m - 1 - p) q
        refine ⟨(m - 1 - p) / q, ?_⟩
        omega
      obtain ⟨u, hu⟩ := hdvd
      have hj_eq : j = p + q * u := by omega
      rw [hj_eq, Nat.add_mul_mod_self_left]

/-- Every $q$-gram ending position `p ∈ [q - 1, m)` lies in the chain anchored at `m - i` for some
`1 ≤ i ≤ min (m + 1 - q) q`. -/
theorem exists_anchor_of_qGram_pos {m q p : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m)
    (hp1 : q - 1 ≤ p) (hp2 : p < m) :
    ∃ i, 1 ≤ i ∧ i ≤ min (m + 1 - q) q ∧ p ∈ qGramChainEnds q (m - i) := by
  have hp_mem : p ∈ (nonEmptyChains m q).flatten :=
    (mem_flatten_nonEmptyChains_iff hq hqm).mpr ⟨hp1, hp2⟩
  simp only [List.mem_flatten, nonEmptyChains, List.mem_map, List.mem_range] at hp_mem
  obtain ⟨c, ⟨t, ht, rfl⟩, hpc⟩ := hp_mem
  exact ⟨min (m + 1 - q) q - t, by omega, by omega, hpc⟩

/-- The flattened list of all non-empty chains has no duplicates (pairwise disjoint chains). -/
theorem nodup_flatten_nonEmptyChains {m q : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    (nonEmptyChains m q).flatten.Nodup := by
  set k := min (m + 1 - q) q with hk_def
  rw [List.nodup_flatten]
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · simp only [nonEmptyChains, List.mem_map] at hc
    obtain ⟨t, _, rfl⟩ := hc
    exact nodup_qGramChainEnds hq _
  · simp only [nonEmptyChains, ← hk_def]
    rw [List.pairwise_map]
    have hrange : (List.range k).Pairwise (fun a b ↦ a < b ∧ b < k) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_range] at hi hj
      simp only [List.getElem_range]
      exact ⟨hij, hj⟩
    refine hrange.imp ?_
    intro t₁ t₂ ⟨hlt, ht₂⟩ p hp1 hp2
    rw [mem_qGramChainEnds_iff hq] at hp1 hp2
    have h1 : m - (k - t₁) < m - (k - t₂) := by omega
    have hdiff : (m - (k - t₂)) - (m - (k - t₁)) = t₂ - t₁ := by omega
    have hdiff_lt : t₂ - t₁ < q := by omega
    have hmod_eq : (m - (k - t₁)) % q = (m - (k - t₂)) % q := hp1.2.2.symm.trans hp2.2.2
    have hdiv1 := Nat.div_add_mod (m - (k - t₁)) q
    have hdiv2 := Nat.div_add_mod (m - (k - t₂)) q
    have hle_div : (m - (k - t₁)) / q ≤ (m - (k - t₂)) / q := Nat.div_le_div_right h1.le
    have hne_div : (m - (k - t₁)) / q ≠ (m - (k - t₂)) / q := by
      intro heq
      rw [heq, hmod_eq] at hdiv1
      omega
    have hdiv_lt : (m - (k - t₁)) / q < (m - (k - t₂)) / q := lt_of_le_of_ne hle_div hne_div
    have hstep : q * ((m - (k - t₁)) / q) + q ≤ q * ((m - (k - t₂)) / q) := by
      have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hdiv_lt)
      linarith
    omega

/-- The total number of $q$-grams across all non-empty chains is `m - q + 1`
(`main.tex:259`). -/
theorem length_flatten_nonEmptyChains {m q : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    (nonEmptyChains m q).flatten.length = m + 1 - q := by
  have hnd1 : (nonEmptyChains m q).flatten.Nodup := nodup_flatten_nonEmptyChains hq hqm
  have htarget_nd : ((List.range (m + 1 - q)).map (fun i ↦ q - 1 + i)).Nodup :=
    List.nodup_range.map (fun a b h ↦ by omega)
  have hperm : (nonEmptyChains m q).flatten.Perm
      ((List.range (m + 1 - q)).map (fun i ↦ q - 1 + i)) := by
    rw [List.perm_ext_iff_of_nodup hnd1 htarget_nd]
    intro p
    rw [mem_flatten_nonEmptyChains_iff hq hqm]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨p - (q - 1), by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  simpa using hperm.length_eq

/-- Explicit range-form corollary of `length_flatten_nonEmptyChains`. -/
theorem length_flatten_range_qGramChainEnds {m q : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    ((List.range (min (m + 1 - q) q)).map
      (fun t ↦ qGramChainEnds q (m - (min (m + 1 - q) q - t)))).flatten.length =
      m + 1 - q :=
  length_flatten_nonEmptyChains hq hqm

/-- Recursive step equation for `qGramChainEnds`. -/
theorem qGramChainEnds_rec {q j : ℕ} (hq : 1 ≤ q) (hj : 2 * q - 1 ≤ j) :
    qGramChainEnds q j = j :: qGramChainEnds q (j - q) := by
  rw [qGramChainEnds]
  have h1 : q - 1 ≤ j := by omega
  simp [hq, h1, hj]

/-- Base case equation for `qGramChainEnds`. -/
theorem qGramChainEnds_base {q j : ℕ} (hq : 1 ≤ q) (h1 : q - 1 ≤ j) (h2 : j < 2 * q - 1) :
    qGramChainEnds q j = [j] := by
  rw [qGramChainEnds]
  have hnot : ¬ (2 * q - 1 ≤ j) := by omega
  simp [hq, h1, hnot]

/-- Paper example (`main.tex:161`): a pattern of length $m = 13$ with $q = 3$ has 3 chains
starting at positions `[8, 5, 2]`, `[9, 6, 3, 0]`, `[10, 7, 4, 1]` (total 11 $q$-grams). -/
theorem example_chains_m13_q3 :
    (nonEmptyChains 13 3).map (List.map (fun p ↦ p + 1 - 3)) =
      [[8, 5, 2], [9, 6, 3, 0], [10, 7, 4, 1]] := by
  have h10 : qGramChainEnds 3 10 = [10, 7, 4] := by
    rw [qGramChainEnds_rec (by omega) (by omega), qGramChainEnds_rec (by omega) (by omega),
      qGramChainEnds_base (by omega) (by omega) (by omega)]
  have h11 : qGramChainEnds 3 11 = [11, 8, 5, 2] := by
    rw [qGramChainEnds_rec (by omega) (by omega), qGramChainEnds_rec (by omega) (by omega),
      qGramChainEnds_rec (by omega) (by omega),
      qGramChainEnds_base (by omega) (by omega) (by omega)]
  have h12 : qGramChainEnds 3 12 = [12, 9, 6, 3] := by
    rw [qGramChainEnds_rec (by omega) (by omega), qGramChainEnds_rec (by omega) (by omega),
      qGramChainEnds_rec (by omega) (by omega),
      qGramChainEnds_base (by omega) (by omega) (by omega)]
  have hrange : List.range (min (13 + 1 - 3) 3) = [0, 1, 2] := by decide
  simp only [nonEmptyChains, hrange, List.map_cons, List.map_nil]
  rw [show 13 - (min (13 + 1 - 3) 3 - 0) = 10 by omega,
    show 13 - (min (13 + 1 - 3) 3 - 1) = 11 by omega,
    show 13 - (min (13 + 1 - 3) 3 - 2) = 12 by omega, h10, h11, h12]
  decide

/-- Paper example (`main.tex:166`): a pattern of length $m = 16$ (`acgtgtacgctgcaca`) with
$q = 4$ has 4 chains starting at positions `[9, 5, 1]`, `[10, 6, 2]`, `[11, 7, 3]`,
`[12, 8, 4, 0]` (listed in reverse order from chain end). -/
theorem example_chains_m16_q4 :
    (nonEmptyChains 16 4).map (List.map (fun p ↦ p + 1 - 4)) =
      [[9, 5, 1], [10, 6, 2], [11, 7, 3], [12, 8, 4, 0]] := by
  have h12 : qGramChainEnds 4 12 = [12, 8, 4] := by
    rw [qGramChainEnds_rec (by omega) (by omega), qGramChainEnds_rec (by omega) (by omega),
      qGramChainEnds_base (by omega) (by omega) (by omega)]
  have h13 : qGramChainEnds 4 13 = [13, 9, 5] := by
    rw [qGramChainEnds_rec (by omega) (by omega), qGramChainEnds_rec (by omega) (by omega),
      qGramChainEnds_base (by omega) (by omega) (by omega)]
  have h14 : qGramChainEnds 4 14 = [14, 10, 6] := by
    rw [qGramChainEnds_rec (by omega) (by omega), qGramChainEnds_rec (by omega) (by omega),
      qGramChainEnds_base (by omega) (by omega) (by omega)]
  have h15 : qGramChainEnds 4 15 = [15, 11, 7, 3] := by
    rw [qGramChainEnds_rec (by omega) (by omega), qGramChainEnds_rec (by omega) (by omega),
      qGramChainEnds_rec (by omega) (by omega),
      qGramChainEnds_base (by omega) (by omega) (by omega)]
  have hrange : List.range (min (16 + 1 - 4) 4) = [0, 1, 2, 3] := by decide
  simp only [nonEmptyChains, hrange, List.map_cons, List.map_nil]
  rw [show 16 - (min (16 + 1 - 4) 4 - 0) = 12 by omega,
    show 16 - (min (16 + 1 - 4) 4 - 1) = 13 by omega,
    show 16 - (min (16 + 1 - 4) 4 - 2) = 14 by omega,
    show 16 - (min (16 + 1 - 4) 4 - 3) = 15 by omega, h12, h13, h14, h15]
  decide

end Papers.arxiv_2310_15711
