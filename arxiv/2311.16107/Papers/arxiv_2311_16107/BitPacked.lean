module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Awais Ahmed Qarni, "An
   Innovative Design of Substitution Box Using Trigonometric Transformation", arXiv:2311.16107,
   https://arxiv.org/abs/2311.16107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16107.FastTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bit-Packed Lane Arithmetic and 256-Bit Boolean Operations (`arXiv:2311.16107`)

This module provides kernel-verified `w`-bit lane arithmetic and 256-bit packed `Nat` Boolean
function primitives used for fast pure-kernel verification (`decide +kernel`, standard Lean axioms
only) of SAC, BIC-SAC, ANF / algebraic degree, SWAR FWHT, and SWAR DDT bounds:

1. **General `w`-bit lane arithmetic**: `lane`, `lane_add`, `lane_sub`, `lane_shiftLeft`,
   `lane_shiftRight`, `lane_land`, `lane_lor`, `lane_xor`, `lane_single`, `land_full_mask`,
   `repBits`, and the unified even-lane mask theorem `lane_repBits_even`.
2. **`BitString 8` index-bit bridges**: `testBit_equivFin8`, `equivFin8_add_eq_xor`,
   `equivFin8_update_not`, `equivFin8_update_false`, `equivFin8_update_true`.
3. **256-bit packed Boolean operations**: `BTree.packBits`, `even256`, `flip256`, `popcount256`,
   and `fmt256` with exact soundness against `Finset.card`, `anfCoeff`, `algebraicDegree`, and
   `anfNonzeroCount`.
-/

public section

namespace Papers.arxiv_2311_16107

open Cslib Cslib.BitString Finset

/-! ### 1. General `w`-Bit Lane Arithmetic and Bitwise Helpers -/

/-- Extract the `i`-th `w`-bit lane `(x >>> (w * i)) % 2 ^ w` of a natural number `x`. -/
@[expose] def lane (w x i : ℕ) : ℕ :=
  (x >>> (w * i)) % 2 ^ w

/-- Lane extraction in terms of `Nat.div` and `Nat.mod`. -/
theorem lane_eq_div_mod (w x i : ℕ) : lane w x i = (x / 2 ^ (w * i)) % 2 ^ w := by
  simp [lane, Nat.shiftRight_eq_div_pow]

/-- Every `w`-bit lane is strictly less than `2 ^ w`. -/
theorem lane_lt (w x i : ℕ) : lane w x i < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

/-- Every lane of `0` is `0`. -/
theorem lane_zero (w i : ℕ) : lane w 0 i = 0 := by
  simp [lane_eq_div_mod]

/-- Shifting right by `2 ^ w` shifts lane indices down by `1`. -/
theorem lane_div_pow (w x i : ℕ) : lane w (x / 2 ^ w) i = lane w x (i + 1) := by
  rw [lane_eq_div_mod, lane_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add, mul_add, mul_one,
    Nat.add_comm]

/-- Bit `b < w` of `lane w x i` equals bit `w * i + b` of `x`. -/
theorem testBit_lane (w x i b : ℕ) (hb : b < w) :
    (lane w x i).testBit b = x.testBit (w * i + b) := by
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hb]

/-- A `w`-bit lane equals `v < 2 ^ w` iff all `w` corresponding bits agree with `v`. -/
theorem lane_eq_iff (w x i v : ℕ) (hv : v < 2 ^ w) :
    lane w x i = v ↔ ∀ b < w, x.testBit (w * i + b) = v.testBit b := by
  constructor
  · intro h b hb
    rw [← testBit_lane w x i b hb, h]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < w
    · rw [testBit_lane w x i b hb]
      exact h b hb
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt w x i)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hv
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb)))]

/-- Two `w`-bit lanes agree iff all `w` corresponding bits agree. -/
theorem lane_eq_iff_testBit (w x y i : ℕ) :
    lane w x i = lane w y i ↔ ∀ b < w, x.testBit (w * i + b) = y.testBit (w * i + b) := by
  rw [lane_eq_iff w x i (lane w y i) (lane_lt w y i)]
  constructor <;> intro h b hb
  · rw [← testBit_lane w y i b hb]; exact h b hb
  · rw [testBit_lane w y i b hb]; exact h b hb

/-- A natural number whose bits at positions `≥ n` all vanish is strictly less than `2 ^ n`. -/
theorem lt_two_pow_of_testBit_false {x n : ℕ} (h : ∀ m, n ≤ m → x.testBit m = false) :
    x < 2 ^ n := by
  have hmod : x % 2 ^ n = x := by
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.testBit_mod_two_pow]
    by_cases hm : m < n
    · simp [hm]
    · simp [hm, h m (Nat.le_of_not_lt hm)]
  rw [← hmod]
  exact Nat.mod_lt x (Nat.two_pow_pos n)

/-- Carry-free lanewise addition: if every lane sum stays below `2 ^ w`, lanes add pointwise. -/
theorem lane_add (w a b : ℕ) (h : ∀ j, lane w a j + lane w b j < 2 ^ w) (i : ℕ) :
    lane w (a + b) i = lane w a i + lane w b i := by
  induction i generalizing a b with
  | zero =>
    have h0 := h 0
    simp only [lane_eq_div_mod, mul_zero, pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0
    simp only [lane_eq_div_mod, mul_zero, pow_zero, Nat.div_one] at h0
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hdiv : (a + b) / 2 ^ w = a / 2 ^ w + b / 2 ^ w := by
      have ha := Nat.div_add_mod a (2 ^ w)
      have hb := Nat.div_add_mod b (2 ^ w)
      have heq : a + b = 2 ^ w * (a / 2 ^ w + b / 2 ^ w) + (a % 2 ^ w + b % 2 ^ w) := by
        linarith
      rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt h0, add_zero]
    rw [← lane_div_pow, hdiv, ih (a / 2 ^ w) (b / 2 ^ w) (fun j ↦ by
      rw [lane_div_pow, lane_div_pow]; exact h (j + 1)), lane_div_pow, lane_div_pow]

private theorem lane_sub_aux (w : ℕ) (hw : 0 < w) :
    ∀ (n a b : ℕ), a < 2 ^ (w * n) → b < 2 ^ (w * n) →
      (∀ j, lane w b j ≤ lane w a j) →
      b ≤ a ∧ ∀ i, lane w (a - b) i = lane w a i - lane w b i
  | 0, a, b, ha, hb, _ => by
    simp only [mul_zero, pow_zero] at ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    exact ⟨le_rfl, fun _ ↦ by simp [lane_zero]⟩
  | n + 1, a, b, ha, hb, hle => by
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hpow : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by
      rw [mul_add, mul_one, pow_add, Nat.mul_comm]
    have ha' : a / 2 ^ w < 2 ^ (w * n) :=
      Nat.div_lt_of_lt_mul (by rw [← hpow]; exact ha)
    have hb' : b / 2 ^ w < 2 ^ (w * n) :=
      Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hb)
    have hle' : ∀ j, lane w (b / 2 ^ w) j ≤ lane w (a / 2 ^ w) j := fun j ↦ by
      rw [lane_div_pow, lane_div_pow]; exact hle (j + 1)
    obtain ⟨hdiv_le, hih⟩ := lane_sub_aux w hw n (a / 2 ^ w) (b / 2 ^ w) ha' hb' hle'
    have hmod_le : b % 2 ^ w ≤ a % 2 ^ w := by
      simpa [lane_eq_div_mod] using hle 0
    have hqa := Nat.div_add_mod a (2 ^ w)
    have hqb := Nat.div_add_mod b (2 ^ w)
    have hba : b ≤ a := by
      have : 2 ^ w * (b / 2 ^ w) ≤ 2 ^ w * (a / 2 ^ w) := Nat.mul_le_mul_left _ hdiv_le
      omega
    have hsub : a - b = 2 ^ w * (a / 2 ^ w - b / 2 ^ w) + (a % 2 ^ w - b % 2 ^ w) := by
      have h1 : 2 ^ w * (a / 2 ^ w - b / 2 ^ w) + 2 ^ w * (b / 2 ^ w) =
          2 ^ w * (a / 2 ^ w) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
      omega
    have hmod_lt : a % 2 ^ w - b % 2 ^ w < 2 ^ w :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt a hpos)
    refine ⟨hba, fun i ↦ ?_⟩
    cases i with
    | zero =>
      simp only [lane_eq_div_mod, mul_zero, pow_zero, Nat.div_one]
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    | succ i =>
      rw [← lane_div_pow, hsub, Nat.mul_add_div hpos, Nat.div_eq_of_lt hmod_lt, add_zero,
        hih i, lane_div_pow, lane_div_pow]

/-- Borrow-free lanewise subtraction: if `lane w b j ≤ lane w a j` for all `j`, lanes subtract
pointwise. -/
theorem lane_sub (w a b : ℕ) (hw : 0 < w) (h : ∀ j, lane w b j ≤ lane w a j) (i : ℕ) :
    lane w (a - b) i = lane w a i - lane w b i := by
  have ha : a < 2 ^ (w * (a + b + 1)) :=
    lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hb : b < 2 ^ (w * (a + b + 1)) :=
    lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by nlinarith))
  exact (lane_sub_aux w hw (a + b + 1) a b ha hb h).2 i

/-- 1-bit lane extraction equals `(x.testBit j).toNat`. -/
theorem lane_one_eq_testBit (x j : ℕ) : lane 1 x j = (x.testBit j).toNat := by
  rw [lane_eq_div_mod, one_mul, pow_one, Nat.testBit_eq_decide_div_mod_eq]
  cases h : x / 2 ^ j % 2 with
  | zero => rfl
  | succ m =>
    have hlt := Nat.mod_lt (x / 2 ^ j) (by decide : 0 < 2)
    have hm : m = 0 := by omega
    subst hm; rfl

/-- Disjoint bitwise addition equals bitwise OR: `a &&& b = 0 → a + b = a ||| b`. -/
theorem add_eq_or_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  have hlane : ∀ j, lane 1 a j + lane 1 b j < 2 ^ 1 := fun j ↦ by
    have h0 := congrArg (fun z ↦ z.testBit j) h
    rw [Nat.testBit_and, Nat.zero_testBit] at h0
    rw [lane_one_eq_testBit, lane_one_eq_testBit]
    cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp_all
  apply Nat.eq_of_testBit_eq
  intro j
  have h0 := congrArg (fun z ↦ z.testBit j) h
  rw [Nat.testBit_and, Nat.zero_testBit] at h0
  have hadd := lane_add 1 a b hlane j
  rw [lane_one_eq_testBit, lane_one_eq_testBit, lane_one_eq_testBit] at hadd
  rw [Nat.testBit_or]
  cases hab : (a + b).testBit j <;> cases ha : a.testBit j <;> cases hb : b.testBit j <;>
    simp_all

/-- Bitwise implication implies `≤` on `ℕ`. -/
theorem le_of_testBit_imp {a b : ℕ} (h : ∀ j, a.testBit j = true → b.testBit j = true) :
    a ≤ b := by
  have hdisj : a &&& (b ^^^ a) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases ha : a.testBit j
    · simp
    · simp [h j ha]
  have hor : a ||| (b ^^^ a) = b := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, Nat.testBit_xor]
    cases ha : a.testBit j
    · simp
    · simp [h j ha]
  have heq : a + (b ^^^ a) = b := (add_eq_or_of_and_eq_zero hdisj).trans hor
  omega

/-- If bit `k` of `i` is `false`, then `i ^^^ 2 ^ k = i + 2 ^ k`. -/
theorem xor_two_pow_of_testBit_false {i k : ℕ} (h : i.testBit k = false) :
    i ^^^ 2 ^ k = i + 2 ^ k := by
  have hdisj : i &&& 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases ht : k = t
    · subst ht; simp [h]
    · simp [ht]
  rw [add_eq_or_of_and_eq_zero hdisj]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases ht : k = t
  · subst ht; simp [h]
  · simp [ht]

/-- If bit `k` of `i` is `true`, then `2 ^ k ≤ i` and `i ^^^ 2 ^ k = i - 2 ^ k`. -/
theorem xor_two_pow_of_testBit_true {i k : ℕ} (h : i.testBit k = true) :
    i ^^^ 2 ^ k = i - 2 ^ k := by
  have hbit0 : (i ^^^ 2 ^ k).testBit k = false := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self, h]; rfl
  have hadd := xor_two_pow_of_testBit_false hbit0
  have hxx : (i ^^^ 2 ^ k) ^^^ 2 ^ k = i := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hxx] at hadd
  omega

/-- Subtracting `2 ^ k` flips bit `k` of `i` whenever `2 ^ k ≤ i`. -/
theorem testBit_sub_two_pow {i k : ℕ} (hge : 2 ^ k ≤ i) :
    (i - 2 ^ k).testBit k = !i.testBit k := by
  have h1 : i = (i - 2 ^ k) + 2 ^ k := (Nat.sub_add_cancel hge).symm
  have hdiv : i / 2 ^ k = (i - 2 ^ k) / 2 ^ k + 1 := by
    conv_lhs => rw [h1]
    rw [Nat.add_div_right _ (Nat.two_pow_pos k)]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  cases hmod : (i - 2 ^ k) / 2 ^ k % 2 with
  | zero =>
    have : ((i - 2 ^ k) / 2 ^ k + 1) % 2 = 1 := by omega
    simp [this]
  | succ m =>
    have hlt := Nat.mod_lt ((i - 2 ^ k) / 2 ^ k) (by decide : 0 < 2)
    have hm : m = 0 := by omega
    subst hm
    have : ((i - 2 ^ k) / 2 ^ k + 1) % 2 = 0 := by omega
    simp [this]

/-- Left shift by `w * s` shifts lanes up by `s` with zero fill. -/
theorem lane_shiftLeft (w x s i : ℕ) :
    lane w (x <<< (w * s)) i = if i < s then 0 else lane w x (i - s) := by
  split_ifs with his
  · rw [lane_eq_iff w _ i 0 (Nat.two_pow_pos w)]
    intro b hb
    rw [Nat.testBit_shiftLeft, Nat.zero_testBit]
    have hlt : w * i + b < w * s := by
      have : i + 1 ≤ s := his
      nlinarith
    simp [Nat.not_le.mpr hlt]
  · rw [lane_eq_iff w _ i (lane w x (i - s)) (lane_lt w x (i - s))]
    intro b hb
    rw [Nat.testBit_shiftLeft, testBit_lane w x (i - s) b hb]
    have hle : w * s ≤ w * i + b := by
      have : s ≤ i := Nat.le_of_not_lt his
      nlinarith
    have heq : w * i + b - w * s = w * (i - s) + b := by
      have hsi : s ≤ i := Nat.le_of_not_lt his
      have hmul : w * s ≤ w * i := Nat.mul_le_mul_left w hsi
      rw [Nat.mul_sub]
      omega
    simp [hle, heq]

/-- Right shift by `w * s` shifts lanes down by `s`. -/
theorem lane_shiftRight (w x s i : ℕ) : lane w (x >>> (w * s)) i = lane w x (i + s) := by
  rw [lane_eq_div_mod, lane_eq_div_mod, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← pow_add, ← mul_add, Nat.add_comm]

/-- Bitwise AND operates lanewise. -/
theorem lane_land (w a b i : ℕ) : lane w (a &&& b) i = lane w a i &&& lane w b i := by
  apply Nat.eq_of_testBit_eq
  intro b'
  by_cases hb : b' < w
  · rw [Nat.testBit_and, testBit_lane w _ i b' hb, testBit_lane w a i b' hb,
      testBit_lane w b i b' hb, Nat.testBit_and]
  · rw [Nat.testBit_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt w _ i)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt w a i)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb)))]
    simp

/-- Bitwise OR operates lanewise. -/
theorem lane_lor (w a b i : ℕ) : lane w (a ||| b) i = lane w a i ||| lane w b i := by
  apply Nat.eq_of_testBit_eq
  intro b'
  by_cases hb : b' < w
  · rw [Nat.testBit_or, testBit_lane w _ i b' hb, testBit_lane w a i b' hb,
      testBit_lane w b i b' hb, Nat.testBit_or]
  · rw [Nat.testBit_or,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt w _ i)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt w a i)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt w b i)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb)))]
    simp

/-- Bitwise XOR operates lanewise. -/
theorem lane_xor (w a b i : ℕ) : lane w (a ^^^ b) i = lane w a i ^^^ lane w b i := by
  apply Nat.eq_of_testBit_eq
  intro b'
  by_cases hb : b' < w
  · rw [Nat.testBit_xor, testBit_lane w _ i b' hb, testBit_lane w a i b' hb,
      testBit_lane w b i b' hb, Nat.testBit_xor]
  · rw [Nat.testBit_xor,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt w _ i)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt w a i)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt w b i)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb)))]
    simp

/-- `1 <<< (w * d)` has `1` in lane `d` and `0` in all other lanes. -/
theorem lane_single (w d y : ℕ) (hw : 0 < w) :
    lane w (1 <<< (w * d)) y = if y = d then 1 else 0 := by
  rw [lane_shiftLeft]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · subst h2
    simp only [Nat.sub_self, lane_eq_div_mod, mul_zero, pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) hw))
  · have hpos : 0 < y - d := by omega
    have hge : 1 ≤ w * (y - d) := by nlinarith
    rw [lane_eq_div_mod, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) hge)), Nat.zero_mod]

/-- Masking `a` against a full-ones `w`-bit lane (`2 ^ w - 1`) is the identity on `a < 2 ^ w`. -/
theorem land_full_mask (w a : ℕ) (ha : a < 2 ^ w) : a &&& (2 ^ w - 1) = a := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

/-- Recursive doubling: repeat a `step`-bit pattern `2 ^ k` times at spacing `step`. -/
@[expose] def repBits (step : ℕ) : ℕ → ℕ → ℕ
  | 0, pat => pat
  | k + 1, pat =>
    let r := repBits step k pat
    r ||| (r <<< (step * 2 ^ k))

/-- Exact bit-level characterization of `repBits`. -/
theorem testBit_repBits (step : ℕ) (hstep : 0 < step) :
    ∀ (k pat : ℕ), pat < 2 ^ step → ∀ m : ℕ,
      (repBits step k pat).testBit m = (decide (m / step < 2 ^ k) && pat.testBit (m % step))
  | 0, pat, hpat, m => by
    simp only [repBits, pow_zero]
    by_cases hm : m < step
    · have hdiv : m / step = 0 := Nat.div_eq_of_lt hm
      have hmod : m % step = m := Nat.mod_eq_of_lt hm
      simp [hdiv, hmod]
    · have hge : 1 ≤ m / step := Nat.div_pos (Nat.le_of_not_lt hm) hstep
      have hlt : pat < 2 ^ m := lt_of_lt_of_le hpat
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hm))
      rw [Nat.testBit_lt_two_pow hlt]
      have hnot : ¬ (m / step < 1) := by omega
      simp [hnot]
  | k + 1, pat, hpat, m => by
    simp only [repBits, Nat.testBit_or, Nat.testBit_shiftLeft]
    rw [testBit_repBits step hstep k pat hpat m,
      testBit_repBits step hstep k pat hpat (m - step * 2 ^ k)]
    by_cases h1 : m / step < 2 ^ k
    · have hmlt : m < step * 2 ^ k := by
        have := Nat.div_add_mod m step
        have := Nat.mod_lt m hstep
        nlinarith
      have h2 : m / step < 2 ^ (k + 1) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ k))
      simp [h1, h2, Nat.not_le.mpr hmlt]
    · have hmge : step * 2 ^ k ≤ m := by
        have hdm := Nat.div_add_mod m step
        have hge : 2 ^ k ≤ m / step := Nat.le_of_not_lt h1
        have hmul : step * 2 ^ k ≤ step * (m / step) := Nat.mul_le_mul_left step hge
        omega
      have hsub_div : (m - step * 2 ^ k) / step = m / step - 2 ^ k := by
        have heq : m - step * 2 ^ k + step * 2 ^ k = m := Nat.sub_add_cancel hmge
        have hd := Nat.add_mul_div_left (m - step * 2 ^ k) (2 ^ k) hstep
        rw [heq] at hd
        omega
      have hsub_mod : (m - step * 2 ^ k) % step = m % step := by
        have heq : m - step * 2 ^ k + step * 2 ^ k = m := Nat.sub_add_cancel hmge
        have hm' := Nat.add_mul_mod_self_left (m - step * 2 ^ k) step (2 ^ k)
        rw [heq] at hm'
        exact hm'.symm
      rw [hsub_div, hsub_mod]
      by_cases h2 : m / step < 2 ^ (k + 1)
      · have h3 : m / step - 2 ^ k < 2 ^ k := by rw [pow_succ] at h2; omega
        simp [h1, h2, hmge, h3]
      · have h3 : ¬ (m / step - 2 ^ k < 2 ^ k) := by rw [pow_succ] at h2; omega
        simp [h1, h2, h3]

/-- Upper bound `repBits step k pat < 2 ^ (step * 2 ^ k)` whenever `pat < 2 ^ step`. -/
theorem repBits_lt (step : ℕ) (hstep : 0 < step) (k pat : ℕ) (hpat : pat < 2 ^ step) :
    repBits step k pat < 2 ^ (step * 2 ^ k) := by
  apply lt_two_pow_of_testBit_false
  intro m hm
  rw [testBit_repBits step hstep k pat hpat m]
  have hdiv : 2 ^ k ≤ m / step := by
    rw [Nat.le_div_iff_mul_le hstep, Nat.mul_comm]
    exact hm
  simp [Nat.not_lt.mpr hdiv]

/-- Exact `w`-bit lane specification of `repBits w 8 c` for `c < 2 ^ w`. -/
theorem lane_repBits_const (w c : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) (i : ℕ) :
    lane w (repBits w 8 c) i = if i < 256 then c else 0 := by
  have hval_lt : (if i < 256 then c else 0) < 2 ^ w := by
    split_ifs <;> [exact hc; exact Nat.two_pow_pos w]
  rw [lane_eq_iff w _ i _ hval_lt]
  intro b hb
  rw [testBit_repBits w hw 8 c hc (w * i + b), Nat.mul_add_div hw, Nat.div_eq_of_lt hb, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  split_ifs with hi
  · simp [hi]
  · simp [hi]

/-- Multiplying `repBits w 8 1` by `c < 2 ^ w` equals `repBits w 8 c` and places `c` in every
lane `< 256`. -/
theorem lane_mul_repBits_one (w c : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) (i : ℕ) :
    lane w (c * repBits w 8 1) i = if i < 256 then c else 0 := by
  have hmul : c * repBits w 8 1 = repBits w 8 c := by
    have h1 : 1 < 2 ^ w := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) hw)
    have hgen : ∀ k, c * repBits w k 1 = repBits w k c := by
      intro k
      induction k with
      | zero => simp [repBits]
      | succ k ih =>
        have hlt_r : repBits w k c < 2 ^ (w * 2 ^ k) := repBits_lt w hw k c hc
        have hlt_1 : repBits w k 1 < 2 ^ (w * 2 ^ k) := repBits_lt w hw k 1 h1
        have hor_eq : ∀ x : ℕ, x < 2 ^ (w * 2 ^ k) →
            x ||| (x <<< (w * 2 ^ k)) = x + x * 2 ^ (w * 2 ^ k) := by
          intro x hx
          have hdisj : x &&& (x <<< (w * 2 ^ k)) = 0 := by
            apply Nat.eq_of_testBit_eq; intro m
            rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
            by_cases hm : m < w * 2 ^ k
            · simp [Nat.not_le.mpr hm]
            · have hge : w * 2 ^ k ≤ m := Nat.le_of_not_lt hm
              rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))]
              simp
          rw [← add_eq_or_of_and_eq_zero hdisj, Nat.shiftLeft_eq]
        simp only [repBits]
        rw [hor_eq (repBits w k 1) hlt_1, hor_eq (repBits w k c) hlt_r, Nat.mul_add, ← ih]
        ring
    exact hgen 8
  rw [hmul]
  exact lane_repBits_const w c hw hc i

/-- Unified lane specification for masks of the form
`repBits (w * 2 ^ (k + 1)) (7 - k) (repBits w k c)` (`k < 8`, `c < 2 ^ w`): places `c` in every
`w`-bit lane `i < 256` with bit `k` equal to `0`, and `0` elsewhere. -/
theorem lane_repBits_even (w k c : ℕ) (hw : 0 < w) (hk : k < 8) (hc : c < 2 ^ w) (i : ℕ) :
    lane w (repBits (w * 2 ^ (k + 1)) (7 - k) (repBits w k c)) i =
      if i < 256 ∧ !i.testBit k then c else 0 := by
  have hinner_lt : repBits w k c < 2 ^ (w * 2 ^ (k + 1)) := by
    have h := repBits_lt w hw k c hc
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))))
  have hval_lt : (if i < 256 ∧ !i.testBit k then c else 0) < 2 ^ w := by
    split_ifs <;> [exact hc; exact Nat.two_pow_pos w]
  rw [lane_eq_iff w _ i _ hval_lt]
  intro b hb
  rw [testBit_repBits (w * 2 ^ (k + 1)) (Nat.mul_pos hw (Nat.two_pow_pos _)) (7 - k)
    _ hinner_lt (w * i + b),
    testBit_repBits w hw k c hc]
  have hdiv : (w * i + b) / (w * 2 ^ (k + 1)) = i / 2 ^ (k + 1) := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div hw, Nat.div_eq_of_lt hb, add_zero]
  have hmod : (w * i + b) % (w * 2 ^ (k + 1)) = w * (i % 2 ^ (k + 1)) + b := by
    have hqi := Nat.div_add_mod i (2 ^ (k + 1))
    have hlt_r : w * (i % 2 ^ (k + 1)) + b < w * 2 ^ (k + 1) := by
      have hm := Nat.mod_lt i (Nat.two_pow_pos (k + 1))
      have hle : i % 2 ^ (k + 1) + 1 ≤ 2 ^ (k + 1) := hm
      nlinarith
    have heq : w * i + b =
        (w * 2 ^ (k + 1)) * (i / 2 ^ (k + 1)) + (w * (i % 2 ^ (k + 1)) + b) := by
      calc w * i + b
          = w * (2 ^ (k + 1) * (i / 2 ^ (k + 1)) + i % 2 ^ (k + 1)) + b := by rw [hqi]
        _ = (w * 2 ^ (k + 1)) * (i / 2 ^ (k + 1)) + (w * (i % 2 ^ (k + 1)) + b) := by ring
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  rw [hdiv, hmod, Nat.mul_add_div hw, Nat.div_eq_of_lt hb, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have hpow : 2 ^ (k + 1) * 2 ^ (7 - k) = 256 := by
    rw [← pow_add]
    have : k + 1 + (7 - k) = 8 := by omega
    rw [this]; rfl
  have hdiv_iff : i / 2 ^ (k + 1) < 2 ^ (7 - k) ↔ i < 256 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hpow, Nat.mul_comm]
  have hbit_iff : i % 2 ^ (k + 1) < 2 ^ k ↔ !i.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    have hr := Nat.mod_lt i (Nat.two_pow_pos k)
    have hbit := Nat.mod_lt (i / 2 ^ k) (by decide : 0 < 2)
    have hmod_split : i % 2 ^ (k + 1) = (i / 2 ^ k % 2) * 2 ^ k + i % 2 ^ k := by
      have hq1 := Nat.div_add_mod i (2 ^ k)
      have hq2 := Nat.div_add_mod (i / 2 ^ k) 2
      have hlt2 : (i / 2 ^ k % 2) * 2 ^ k + i % 2 ^ k < 2 ^ (k + 1) := by
        have hle1 : i / 2 ^ k % 2 ≤ 1 := by omega
        have hm1 : (i / 2 ^ k % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hle1
        rw [pow_succ]; omega
      have heq : i = 2 ^ (k + 1) * (i / 2 ^ k / 2) + ((i / 2 ^ k % 2) * 2 ^ k + i % 2 ^ k) := by
        calc i = 2 ^ k * (i / 2 ^ k) + i % 2 ^ k := hq1.symm
          _ = 2 ^ k * (2 * (i / 2 ^ k / 2) + i / 2 ^ k % 2) + i % 2 ^ k := by rw [hq2]
          _ = 2 ^ (k + 1) * (i / 2 ^ k / 2) + ((i / 2 ^ k % 2) * 2 ^ k + i % 2 ^ k) := by
            rw [pow_succ]; ring
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
    rw [hmod_split]
    cases hbm : i / 2 ^ k % 2 with
    | zero => simp [hr]
    | succ m =>
      have hm : m = 0 := by omega
      subst hm
      simp
  split_ifs with hcond
  · rcases hcond with ⟨hi, hnb⟩
    simp [hdiv_iff.mpr hi, hbit_iff.mpr hnb]
  · rw [Nat.zero_testBit]
    by_cases hi : i < 256
    · have hnb : ¬ (!i.testBit k = true) := fun c' ↦ hcond ⟨hi, c'⟩
      have hnot : ¬ (i % 2 ^ (k + 1) < 2 ^ k) := fun c' ↦ hnb (hbit_iff.mp c')
      simp [hnot]
    · have hnot : ¬ (i / 2 ^ (k + 1) < 2 ^ (7 - k)) := fun c' ↦ hi (hdiv_iff.mp c')
      simp [hnot]

/-! ### 2. `BitString 8` Index-Bit Bridges -/

/-- Bit `k` of `(equivFin 8 x : ℕ)` equals `x k`. -/
theorem testBit_equivFin8 (x : BitString 8) (k : Fin 8) :
    (BitString.equivFin 8 x : ℕ).testBit k.val = x k := by
  have hval := BitString.val_equivFin_eq_sum x
  rw [Nat.testBit_eq_decide_div_mod_eq, hval]
  have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 8)))
    (f := fun j : Fin 8 ↦ (x j).toNat * 2 ^ j.val) (Finset.mem_univ k)
  have hlow : ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val),
      (x j).toNat * 2 ^ j.val < 2 ^ k.val := by
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val),
          (x j).toNat * 2 ^ j.val
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val), 2 ^ j.val := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          cases x j <;> simp
      _ = ∑ m ∈ Finset.range k.val, 2 ^ m := by
          refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro m hm
            exact ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
          · intro _ _; rfl
      _ < 2 ^ k.val := by
          have hgeom : ∀ n : ℕ, ∑ m ∈ Finset.range n, 2 ^ m < 2 ^ n := fun n ↦ by
            induction n with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
          exact hgeom k.val
  have hhi : 2 ^ (k.val + 1) ∣
      ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ k.val < j.val),
        (x j).toNat * 2 ^ j.val := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hlt : k.val + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hlt) _
  have herase : Finset.univ.erase k =
      Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val) ∪
      Finset.univ.filter (fun j : Fin 8 ↦ k.val < j.val) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    constructor
    · intro hne
      have hvalne : j.val ≠ k.val := fun h ↦ hne (Fin.ext h)
      omega
    · intro hor hEq; subst hEq; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val))
      (Finset.univ.filter (fun j : Fin 8 ↦ k.val < j.val)) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  rw [← hsplit, herase, Finset.sum_union hdisj]
  obtain ⟨q, hq⟩ := hhi
  rw [hq]
  set lo := ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val),
    (x j).toNat * 2 ^ j.val
  have heq : lo + 2 ^ (k.val + 1) * q + (x k).toNat * 2 ^ k.val =
      lo + (2 * q + (x k).toNat) * 2 ^ k.val := by
    rw [pow_succ]; ring
  rw [heq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k.val),
    Nat.div_eq_of_lt hlow, zero_add, Nat.mul_add_mod]
  cases x k <;> decide

/-- Bitwise XOR of `equivFin 8` indices corresponds to `BitString 8` addition. -/
theorem equivFin8_add_eq_xor (x y : BitString 8) :
    (BitString.equivFin 8 (x + y) : ℕ) =
      (BitString.equivFin 8 x : ℕ) ^^^ (BitString.equivFin 8 y : ℕ) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hk : k < 8
  · rw [testBit_equivFin8 (x + y) ⟨k, hk⟩, testBit_equivFin8 x ⟨k, hk⟩,
      testBit_equivFin8 y ⟨k, hk⟩, Pi.add_apply, Bool.add_eq_xor]
  · have hge : 8 ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitString.equivFin 8 (x + y)).isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitString.equivFin 8 x).isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitString.equivFin 8 y).isLt hpow)]
    rfl

/-- Flipping coordinate `k` of `x : BitString 8` XORs `equivFin 8 x` with `2 ^ k`. -/
theorem equivFin8_update_not (x : BitString 8) (k : Fin 8) :
    (BitString.equivFin 8 (Function.update x k (!x k)) : ℕ) =
      (BitString.equivFin 8 x : ℕ) ^^^ 2 ^ k.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : j < 8
  · rw [testBit_equivFin8 _ ⟨j, hj⟩, testBit_equivFin8 _ ⟨j, hj⟩]
    by_cases hjk : (⟨j, hj⟩ : Fin 8) = k
    · subst hjk; simp [Function.update_self]
    · have hne : k.val ≠ j := fun h ↦ hjk (Fin.ext h.symm)
      simp [Function.update_of_ne hjk, hne]
  · have hge : 8 ≤ j := Nat.le_of_not_lt hj
    have hpow : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge
    have hne : k.val ≠ j := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitString.equivFin 8 _).isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitString.equivFin 8 x).isLt hpow)]
    simp [hne]

/-- Setting coordinate `k` of `x : BitString 8` to `false` clears bit `k` of `equivFin 8 x`. -/
theorem equivFin8_update_false (x : BitString 8) (k : Fin 8) :
    (BitString.equivFin 8 (Function.update x k false) : ℕ) =
      if x k then (BitString.equivFin 8 x : ℕ) - 2 ^ k.val else (BitString.equivFin 8 x : ℕ) := by
  cases hx : x k
  · have hupd : Function.update x k false = x := by
      funext j; by_cases h : j = k <;> simp [h, hx]
    simp [hupd]
  · have hupd : Function.update x k false = Function.update x k (!x k) := by simp [hx]
    have hbit : (BitString.equivFin 8 x : ℕ).testBit k.val = true := by
      rw [testBit_equivFin8, hx]
    rw [hupd, equivFin8_update_not, xor_two_pow_of_testBit_true hbit]
    simp

/-- Setting coordinate `k` of `x : BitString 8` to `true` sets bit `k` of `equivFin 8 x`. -/
theorem equivFin8_update_true (x : BitString 8) (k : Fin 8) :
    (BitString.equivFin 8 (Function.update x k true) : ℕ) =
      if x k then (BitString.equivFin 8 x : ℕ) else (BitString.equivFin 8 x : ℕ) + 2 ^ k.val := by
  cases hx : x k
  · have hupd : Function.update x k true = Function.update x k (!x k) := by simp [hx]
    have hbit : (BitString.equivFin 8 x : ℕ).testBit k.val = false := by
      rw [testBit_equivFin8, hx]
    rw [hupd, equivFin8_update_not, xor_two_pow_of_testBit_false hbit]
    simp
  · have hupd : Function.update x k true = x := by
      funext j; by_cases h : j = k <;> simp [h, hx]
    simp [hupd]

/-! ### 3. 256-Bit Packed Boolean Operations (`packBits`, `flip256`, `popcount256`, `fmt256`) -/

/-- Pack a Boolean `BTree Bool n` into a `2 ^ n`-bit natural number. -/
@[expose] def BTree.packBits : ∀ {n : ℕ}, BTree Bool n → ℕ
  | 0, .leaf b => if b then 1 else 0
  | n + 1, .node l r => l.packBits ||| (r.packBits <<< (2 ^ n))

/-- `t.packBits` fits in `2 ^ n` bits. -/
theorem BTree.packBits_lt : ∀ {n : ℕ} (t : BTree Bool n), t.packBits < 2 ^ (2 ^ n)
  | 0, .leaf false => by decide
  | 0, .leaf true => by decide
  | n + 1, .node l r => by
    apply lt_two_pow_of_testBit_false
    intro m hm
    simp only [BTree.packBits, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hl0 : l.packBits.testBit m = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (BTree.packBits_lt l)
        (Nat.pow_le_pow_right (by decide)
          (le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) hm)))
    have hr0 : r.packBits.testBit (m - 2 ^ n) = false := by
      refine Nat.testBit_lt_two_pow (lt_of_lt_of_le (BTree.packBits_lt r)
        (Nat.pow_le_pow_right (by decide) ?_))
      rw [pow_succ] at hm; omega
    simp [hl0, hr0]

/-- Bit `equivFin n x` of `t.packBits` equals `t.get x`. -/
theorem BTree.packBits_testBit :
    ∀ {n : ℕ} (t : BTree Bool n) (x : BitString n),
      t.packBits.testBit (BitString.equivFin n x : ℕ) = t.get x
  | 0, .leaf b, x => by
    have h0 : (BitString.equivFin 0 x : ℕ) = 0 := by
      have := (BitString.equivFin 0 x).isLt; omega
    rw [h0]; cases b <;> rfl
  | n + 1, .node l r, x => by
    simp only [BTree.packBits, BTree.get_node, Nat.testBit_or, Nat.testBit_shiftLeft,
      BitString.val_equivFin_succ]
    have hinit : (BitString.equivFin n (Fin.init x) : ℕ) < 2 ^ n :=
      (BitString.equivFin n (Fin.init x)).isLt
    cases hx : x (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul, add_zero]
      have hnot : ¬ (2 ^ n ≤ (BitString.equivFin n (Fin.init x) : ℕ)) := by omega
      simp [hnot, BTree.packBits_testBit l (Fin.init x)]
    · simp only [↓reduceIte, Bool.toNat_true, one_mul]
      have hle : 2 ^ n ≤ (BitString.equivFin n (Fin.init x) : ℕ) + 2 ^ n := by omega
      have hl0 : l.packBits.testBit ((BitString.equivFin n (Fin.init x) : ℕ) + 2 ^ n) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (BTree.packBits_lt l)
          (Nat.pow_le_pow_right (by decide) hle))
      rw [hl0, Bool.false_or, Nat.add_sub_cancel]
      simp [hle, BTree.packBits_testBit r (Fin.init x)]

/-- Bitmask selecting all indices `i < 256` whose `k`-th bit is `0`. -/
@[expose] def even256 (k : ℕ) : ℕ :=
  repBits (2 ^ (k + 1)) (7 - k) (repBits 1 k 1)

/-- Cached `even256` masks for `k = 0 .. 7`. -/
@[expose] def ev256 : Fin 8 → ℕ
  | 0 => even256 0 | 1 => even256 1 | 2 => even256 2 | 3 => even256 3
  | 4 => even256 4 | 5 => even256 5 | 6 => even256 6 | 7 => even256 7

/-- `ev256 k` equals `even256 k.val`. -/
theorem ev256_eq (k : Fin 8) : ev256 k = even256 k.val := by
  fin_cases k <;> rfl

/-- Exact bit specification of `even256 k` for `k < 8`. -/
theorem testBit_even256 (k : ℕ) (hk : k < 8) (i : ℕ) :
    (even256 k).testBit i = (decide (i < 256) && !i.testBit k) := by
  have h := lane_repBits_even 1 k 1 (by decide) hk (by decide) i
  rw [one_mul] at h
  have h1 := lane_one_eq_testBit (even256 k) i
  rw [even256] at h1
  rw [h1] at h
  by_cases hi : i < 256
  · cases hb : i.testBit k
    · simp only [hi, hb, Bool.not_false, and_self, ↓reduceIte, decide_true, Bool.and_true] at h ⊢
      cases ht : (even256 k).testBit i <;> simp_all [even256]
    · simp only [hi, hb, Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte, decide_true,
        Bool.true_and] at h ⊢
      cases ht : (even256 k).testBit i <;> simp_all [even256]
  · simp only [hi, false_and, ↓reduceIte, decide_false, Bool.false_and] at h ⊢
    cases ht : (even256 k).testBit i <;> simp_all [even256]

/-- Swap pairs of bits at stride `2 ^ k` inside a 256-bit `Nat`. -/
@[expose] def flip256 (k : Fin 8) (v : ℕ) : ℕ :=
  ((v &&& ev256 k) <<< (2 ^ k.val)) ||| ((v >>> (2 ^ k.val)) &&& ev256 k)

/-- Bit `i < 256` of `flip256 k v` equals bit `i ^^^ 2 ^ k` of `v`. -/
theorem testBit_flip256 (k : Fin 8) (v : ℕ) (i : ℕ) (hi : i < 256) :
    (flip256 k v).testBit i = v.testBit (i ^^^ 2 ^ k.val) := by
  rw [flip256, ev256_eq, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_and, Nat.testBit_shiftRight, testBit_even256 k.val k.isLt i]
  cases hbit : i.testBit k.val
  · have hleft : (decide (2 ^ k.val ≤ i) &&
        (v.testBit (i - 2 ^ k.val) && (even256 k.val).testBit (i - 2 ^ k.val))) = false := by
      by_cases hge : 2 ^ k.val ≤ i
      · rw [testBit_even256 k.val k.isLt (i - 2 ^ k.val), testBit_sub_two_pow hge, hbit]
        simp
      · simp [hge]
    rw [hleft, Bool.false_or, xor_two_pow_of_testBit_false hbit, Nat.add_comm]
    simp [hi]
  · have hge : 2 ^ k.val ≤ i := by
      by_contra hlt
      have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
      simp [hbit] at this
    have hsub_lt : i - 2 ^ k.val < 256 := lt_of_le_of_lt (Nat.sub_le _ _) hi
    rw [testBit_even256 k.val k.isLt (i - 2 ^ k.val), testBit_sub_two_pow hge, hbit,
      xor_two_pow_of_testBit_true hbit]
    simp [hge, hsub_lt]

/-- `flip256 k v` remains strictly less than `2 ^ 256` for any `v`. -/
theorem flip256_lt (k : Fin 8) (v : ℕ) : flip256 k v < 2 ^ 256 := by
  apply lt_two_pow_of_testBit_false
  intro m hm
  rw [flip256, ev256_eq, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_and, testBit_even256 k.val k.isLt m]
  have hnot1 : ¬ (m < 256) := by omega
  have h2k_le : 2 ^ k.val ≤ m :=
    le_trans (Nat.pow_le_pow_right (by decide) k.isLt.le) hm
  rw [testBit_even256 k.val k.isLt (m - 2 ^ k.val)]
  by_cases hs : m - 2 ^ k.val < 256
  · have hge_sub : 256 - 2 ^ k.val ≤ m - 2 ^ k.val := by omega
    have hmul : 2 ^ (8 - k.val) * 2 ^ k.val = 256 := by
      rw [← pow_add, show 8 - k.val + k.val = 8 by omega]; rfl
    have hmul2 : (2 ^ (8 - k.val) - 1) * 2 ^ k.val = 256 - 2 ^ k.val := by
      rw [Nat.sub_mul, one_mul, hmul]
    have hlt_div : (m - 2 ^ k.val) / 2 ^ k.val < 2 ^ (8 - k.val) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hmul]; exact hs
    have hge_div : 2 ^ (8 - k.val) - 1 ≤ (m - 2 ^ k.val) / 2 ^ k.val := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), hmul2]; exact hge_sub
    have hdiv : (m - 2 ^ k.val) / 2 ^ k.val = 2 ^ (8 - k.val) - 1 := by omega
    have htb_sub : (m - 2 ^ k.val).testBit k.val = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (8 - k.val) := dvd_pow_self 2 (by omega)
      have hgt0 : 0 < 2 ^ (8 - k.val) := Nat.two_pow_pos _
      rw [ht] at hgt0 ⊢
      have : (2 * t - 1) % 2 = 1 := by omega
      simp [this]
    simp [hnot1, htb_sub]
  · simp [hnot1, hs]

/-- Popcount mask for stage 0 (`0x5555...`). -/
@[expose] def pm0 : ℕ := repBits 2 7 1
/-- Popcount mask for stage 1 (`0x3333...`). -/
@[expose] def pm1 : ℕ := repBits 4 6 3
/-- Popcount mask for stage 2 (`0x0f0f...`). -/
@[expose] def pm2 : ℕ := repBits 8 5 15
/-- Popcount mask for stage 3 (`0x00ff...`). -/
@[expose] def pm3 : ℕ := repBits 16 4 255
/-- Popcount mask for stage 4 (`16`-bit alternating mask). -/
@[expose] def pm4 : ℕ := repBits 32 3 65535
/-- Popcount mask for stage 5 (`32`-bit alternating mask). -/
@[expose] def pm5 : ℕ := repBits 64 2 ((1 <<< 32) - 1)
/-- Popcount mask for stage 6 (`64`-bit alternating mask). -/
@[expose] def pm6 : ℕ := repBits 128 1 ((1 <<< 64) - 1)
/-- Popcount mask for stage 7 (lower `128` bits). -/
@[expose] def pm7 : ℕ := (1 <<< 128) - 1

/-- Single stage `j < 8` of parallel 256-bit popcount. -/
@[expose] def popStep (j : ℕ) (v : ℕ) : ℕ :=
  let m := repBits (2 ^ (j + 1)) (7 - j) ((1 <<< (2 ^ j)) - 1)
  (v &&& m) + ((v >>> (2 ^ j)) &&& m)

/-- Iterative `k`-stage popcount helper for inductive verification. -/
private def popIter (v : ℕ) : ℕ → ℕ
  | 0 => v
  | j + 1 => popStep j (popIter v j)

/-- Fast 8-stage GMP parallel popcount on a 256-bit `Nat`. -/
@[expose] def popcount256 (v : ℕ) : ℕ :=
  let v := (v &&& pm0) + ((v >>> 1) &&& pm0)
  let v := (v &&& pm1) + ((v >>> 2) &&& pm1)
  let v := (v &&& pm2) + ((v >>> 4) &&& pm2)
  let v := (v &&& pm3) + ((v >>> 8) &&& pm3)
  let v := (v &&& pm4) + ((v >>> 16) &&& pm4)
  let v := (v &&& pm5) + ((v >>> 32) &&& pm5)
  let v := (v &&& pm6) + ((v >>> 64) &&& pm6)
  (v &&& pm7) + ((v >>> 128) &&& pm7)

private theorem popcount256_eq_popIter (v : ℕ) : popcount256 v = popIter v 8 := rfl

private theorem lane_popMask (j : ℕ) (i : ℕ) :
    lane (2 ^ (j + 1)) (repBits (2 ^ (j + 1)) (7 - j) ((1 <<< (2 ^ j)) - 1)) i =
      if i < 2 ^ (7 - j) then 2 ^ (2 ^ j) - 1 else 0 := by
  have hw : 0 < 2 ^ (j + 1) := Nat.two_pow_pos _
  have hpat_eq : (1 <<< (2 ^ j)) - 1 = 2 ^ (2 ^ j) - 1 := by
    rw [Nat.shiftLeft_eq, one_mul]
  have hpat_lt : 2 ^ (2 ^ j) - 1 < 2 ^ (2 ^ (j + 1)) := by
    have h1 : 2 ^ (2 ^ j) ≤ 2 ^ (2 ^ (j + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
    have hpos : 0 < 2 ^ (2 ^ j) := Nat.two_pow_pos _
    omega
  have hval_lt : (if i < 2 ^ (7 - j) then 2 ^ (2 ^ j) - 1 else 0) < 2 ^ (2 ^ (j + 1)) := by
    split_ifs <;> [exact hpat_lt; exact Nat.two_pow_pos _]
  rw [hpat_eq, lane_eq_iff (2 ^ (j + 1)) _ i _ hval_lt]
  intro b hb
  rw [testBit_repBits (2 ^ (j + 1)) hw (7 - j) _ hpat_lt,
    Nat.mul_add_div hw, Nat.div_eq_of_lt hb, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  split_ifs with hi
  · simp [hi]
  · simp [hi]

private theorem lane_popStep (j : ℕ) (v : ℕ)
    (hle : ∀ i, lane (2 ^ j) v i ≤ 2 ^ j) (i : ℕ) :
    lane (2 ^ (j + 1)) (popStep j v) i =
      if i < 2 ^ (7 - j) then lane (2 ^ j) v (2 * i) + lane (2 ^ j) v (2 * i + 1) else 0 := by
  set w := 2 ^ j
  set w2 := 2 ^ (j + 1)
  have hw2 : w2 = 2 * w := by simp [w, w2, pow_succ, Nat.mul_comm]
  set m := repBits w2 (7 - j) ((1 <<< w) - 1)
  have hm : ∀ k, lane w2 m k = if k < 2 ^ (7 - j) then 2 ^ w - 1 else 0 := lane_popMask j
  have hlow_half : ∀ u k, lane w2 u k &&& (2 ^ w - 1) = lane w u (2 * k) := by
    intro u k
    rw [Nat.and_two_pow_sub_one_eq_mod, lane_eq_div_mod, lane_eq_div_mod]
    have hdvd : 2 ^ w ∣ 2 ^ w2 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have heq : w2 * k = w * (2 * k) := by rw [hw2]; ring
    rw [heq]
  have hleft : ∀ k, lane w2 (v &&& m) k = if k < 2 ^ (7 - j) then lane w v (2 * k) else 0 := by
    intro k; rw [lane_land, hm k]; split_ifs
    · exact hlow_half v k
    · simp
  have hright : ∀ k, lane w2 ((v >>> w) &&& m) k =
      if k < 2 ^ (7 - j) then lane w v (2 * k + 1) else 0 := by
    intro k; rw [lane_land, hm k]; split_ifs
    · rw [hlow_half (v >>> w) k]
      simpa using lane_shiftRight w v 1 (2 * k)
    · simp
  have hsum_lt : ∀ k, lane w2 (v &&& m) k + lane w2 ((v >>> w) &&& m) k < 2 ^ w2 := by
    intro k
    rw [hleft k, hright k]
    split_ifs
    · have h1 := hle (2 * k)
      have h2 := hle (2 * k + 1)
      have hpow : 2 * 2 ^ j < 2 ^ (2 ^ (j + 1)) := by
        have hlt : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
        calc 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]
          _ < 2 ^ (2 ^ (j + 1)) := Nat.pow_lt_pow_right (by decide) hlt
      dsimp only [w, w2] at h1 h2 ⊢
      omega
    · exact Nat.two_pow_pos _
  rw [popStep, lane_add w2 _ _ hsum_lt i, hleft i, hright i]
  split_ifs <;> simp

/-- **Soundness of `popcount256`**: for any `v < 2 ^ 256`, `popcount256 v` equals the number of
`x : BitString 8` whose bit `equivFin 8 x` in `v` is `true`. -/
theorem popcount256_eq_card (v : ℕ) (hv : v < 2 ^ 256) :
    popcount256 v = #{x : BitString 8 | v.testBit (BitString.equivFin 8 x : ℕ) = true} := by
  have hgo : ∀ j ≤ 8,
      (∀ i, lane (2 ^ j) (popIter v j) i =
        if i < 2 ^ (8 - j) then
          ∑ r ∈ Finset.range (2 ^ j), if v.testBit (i * 2 ^ j + r) then 1 else 0
        else 0) ∧
      (∀ i, lane (2 ^ j) (popIter v j) i ≤ 2 ^ j) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [popIter, pow_zero, Nat.sub_zero, Finset.range_one, Finset.sum_singleton,
          mul_one, add_zero, lane_one_eq_testBit]
        by_cases hi : i < 256
        · simp only [show i < 2 ^ 8 from hi, ↓reduceIte]
          cases v.testBit i <;> rfl
        · simp only [show ¬ (i < 2 ^ 8) from hi, ↓reduceIte]
          have hge : 256 ≤ i := Nat.le_of_not_lt hi
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hge))]
          rfl
      · have hlt := lane_lt (2 ^ 0) (popIter v 0) i
        simp only [pow_zero, pow_one] at hlt ⊢; omega
    | succ j ih =>
      obtain ⟨hprev_eq, hprev_le⟩ := ih (Nat.le_of_succ_le hj)
      have hstep : ∀ i, lane (2 ^ (j + 1)) (popIter v (j + 1)) i =
          if i < 2 ^ (8 - (j + 1)) then
            ∑ r ∈ Finset.range (2 ^ (j + 1)), if v.testBit (i * 2 ^ (j + 1) + r) then 1 else 0
          else 0 := by
        intro i
        have heq_exp : 7 - j = 8 - (j + 1) := by omega
        rw [popIter, lane_popStep j (popIter v j) hprev_le i, heq_exp]
        split_ifs with hi
        · have hpow : 2 ^ (8 - j) = 2 * 2 ^ (8 - (j + 1)) := by
            rw [show 8 - j = (8 - (j + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
          have h2i : 2 * i < 2 ^ (8 - j) := by omega
          have h2i1 : 2 * i + 1 < 2 ^ (8 - j) := by omega
          rw [hprev_eq (2 * i), hprev_eq (2 * i + 1)]
          simp only [h2i, h2i1, ↓reduceIte]
          rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [pow_succ]; ring, Finset.sum_range_add]
          congr 1
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            have : 2 * i * 2 ^ j + r = i * (2 ^ j + 2 ^ j) + r := by ring
            rw [this]
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            have : (2 * i + 1) * 2 ^ j + r = i * (2 ^ j + 2 ^ j) + (2 ^ j + r) := by ring
            rw [this]
        · rfl
      refine ⟨hstep, fun i ↦ ?_⟩
      rw [hstep i]
      split_ifs
      · calc ∑ r ∈ Finset.range (2 ^ (j + 1)),
              (if v.testBit (i * 2 ^ (j + 1) + r) then 1 else 0)
            ≤ ∑ _r ∈ Finset.range (2 ^ (j + 1)), 1 := Finset.sum_le_sum fun _ _ ↦ by
              split_ifs <;> omega
          _ = 2 ^ (j + 1) := by simp
      · exact Nat.zero_le _
  have h8 := (hgo 8 le_rfl).1 0
  have hlt_go8 : popIter v 8 < 2 ^ 256 := by
    apply lt_two_pow_of_testBit_false
    intro m hm
    have hm_lane := testBit_lane 256 (popIter v 8) (m / 256) (m % 256) (Nat.mod_lt m (by decide))
    rw [Nat.div_add_mod] at hm_lane
    have hdiv_pos : 1 ≤ m / 256 := Nat.div_pos hm (by decide)
    have h0 := (hgo 8 le_rfl).1 (m / 256)
    simp only [Nat.sub_self, pow_zero, show ¬ (m / 256 < 1) by omega, ↓reduceIte] at h0
    rw [show (2 ^ 8 : ℕ) = 256 from rfl] at h0
    rw [← hm_lane, h0, Nat.zero_testBit]
  rw [popcount256_eq_popIter]
  have hlane0 : lane (2 ^ 8) (popIter v 8) 0 = popIter v 8 := by
    rw [lane_eq_div_mod, mul_zero, pow_zero, Nat.div_one, show (2 ^ 8 : ℕ) = 256 from rfl,
      Nat.mod_eq_of_lt hlt_go8]
  rw [← hlane0, h8]
  simp only [Nat.sub_self, pow_zero, zero_lt_one, ↓reduceIte, zero_mul, zero_add]
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ ↦ (BitString.equivFin 8 x : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (BitString.equivFin 8 x).isLt,
      (Finset.mem_filter.mp hx).2⟩
  · intro x₁ _ x₂ _ h
    exact (BitString.equivFin 8).injective (Fin.ext h)
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrlt, hrtb⟩
    refine ⟨(BitString.equivFin 8).symm ⟨r, Finset.mem_range.mp hrlt⟩, ?_, ?_⟩
    · simp [hrtb]
    · simp
  · intro _ _; rfl

/-- Single stage `k < 8` of 256-bit parallel Fast Möbius Transform (ANF). -/
@[expose] def fmtStep (k : Fin 8) (v : ℕ) : ℕ :=
  v ^^^ ((v &&& ev256 k) <<< (2 ^ k.val))

/-- Iterative `k`-stage FMT helper for inductive verification. -/
private def fmtIter (v : ℕ) : ℕ → ℕ
  | 0 => v
  | k + 1 => if hk : k < 8 then fmtStep ⟨k, hk⟩ (fmtIter v k) else fmtIter v k

/-- Fast 8-stage GMP Fast Möbius Transform on a 256-bit `Nat` truth table. -/
@[expose] def fmt256 (v : ℕ) : ℕ :=
  let v := fmtStep 0 v
  let v := fmtStep 1 v
  let v := fmtStep 2 v
  let v := fmtStep 3 v
  let v := fmtStep 4 v
  let v := fmtStep 5 v
  let v := fmtStep 6 v
  fmtStep 7 v

private theorem fmt256_eq_fmtIter (v : ℕ) : fmt256 v = fmtIter v 8 := rfl

/-- `fmtStep k v` preserves `< 2 ^ 256`. -/
theorem fmtStep_lt (k : Fin 8) (v : ℕ) (hv : v < 2 ^ 256) : fmtStep k v < 2 ^ 256 := by
  have hsh_lt : ((v &&& ev256 k) <<< (2 ^ k.val)) < 2 ^ 256 := by
    have hle : ((v &&& ev256 k) <<< (2 ^ k.val)) ≤ flip256 k v :=
      le_of_testBit_imp fun j hj ↦ by rw [flip256, Nat.testBit_or, hj]; rfl
    exact lt_of_le_of_lt hle (flip256_lt k v)
  exact Nat.xor_lt_two_pow hv hsh_lt

/-- `fmt256 v` stays strictly below `2 ^ 256` whenever `v < 2 ^ 256`. -/
theorem fmt256_lt (v : ℕ) (hv : v < 2 ^ 256) : fmt256 v < 2 ^ 256 := by
  unfold fmt256
  exact fmtStep_lt 7 _ (fmtStep_lt 6 _ (fmtStep_lt 5 _ (fmtStep_lt 4 _
    (fmtStep_lt 3 _ (fmtStep_lt 2 _ (fmtStep_lt 1 _ (fmtStep_lt 0 v hv)))))))

/-- Exact bit-level effect of `fmtStep k` on indices `i < 256`. -/
theorem testBit_fmtStep (k : Fin 8) (v : ℕ) (i : ℕ) (hi : i < 256) :
    (fmtStep k v).testBit i =
      if i.testBit k.val then v.testBit i ^^ v.testBit (i - 2 ^ k.val) else v.testBit i := by
  rw [fmtStep, ev256_eq, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and]
  cases hbit : i.testBit k.val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hge : 2 ^ k.val ≤ i
    · rw [testBit_even256 k.val k.isLt (i - 2 ^ k.val), testBit_sub_two_pow hge, hbit]
      simp
    · simp [hge]
  · simp only [↓reduceIte]
    have hge : 2 ^ k.val ≤ i := by
      by_contra hlt
      have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
      simp [hbit] at this
    have hsub_lt : i - 2 ^ k.val < 256 := lt_of_le_of_lt (Nat.sub_le _ _) hi
    rw [testBit_even256 k.val k.isLt (i - 2 ^ k.val), testBit_sub_two_pow hge, hbit]
    simp [hge, hsub_lt]

/-- **Soundness of `fmt256`**: if bit `equivFin 8 x` of `v` equals `f x`, then bit
`equivFin 8 a` of `fmt256 v` equals the ANF coefficient `anfCoeff f (maskSupport a)` (in
`ZMod 2`). -/
theorem fmt256_testBit_eq_anfCoeff (f : BooleanFunction 8) (v : ℕ)
    (hv : ∀ x : BitString 8, v.testBit (BitString.equivFin 8 x : ℕ) = f x) (a : BitString 8) :
    bitVal (ZMod 2) ((fmt256 v).testBit (BitString.equivFin 8 a : ℕ)) =
      anfCoeff f (maskSupport a) := by
  have hinv : ∀ k ≤ 8, ∀ s : BitString 8,
      bitVal (ZMod 2) ((fmtIter v k).testBit (BitString.equivFin 8 s : ℕ)) =
        ∑ x ∈ Finset.univ.filter (fun x : BitString 8 ↦
          (∀ j : Fin 8, k ≤ j.val → x j = s j) ∧
          (∀ j : Fin 8, j.val < k → x j = true → s j = true)),
          bitVal (ZMod 2) (f x) := by
    intro k hk
    induction k with
    | zero =>
      intro s
      have hfilt : Finset.univ.filter (fun x : BitString 8 ↦
          (∀ j : Fin 8, 0 ≤ j.val → x j = s j) ∧
          (∀ j : Fin 8, j.val < 0 → x j = true → s j = true)) = {s} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨h1, _⟩; funext j; exact h1 j (Nat.zero_le _)
        · rintro rfl; exact ⟨fun _ _ ↦ rfl, fun j hj ↦ by omega⟩
      rw [hfilt, Finset.sum_singleton]
      exact congrArg (bitVal (ZMod 2)) (hv s)
    | succ k ih =>
      intro s
      have hk8 : k < 8 := hk
      have hiter_step : fmtIter v (k + 1) = fmtStep ⟨k, hk8⟩ (fmtIter v k) := by
        simp [fmtIter, hk8]
      rw [hiter_step, testBit_fmtStep ⟨k, hk8⟩ (fmtIter v k) _ (BitString.equivFin 8 s).isLt,
        testBit_equivFin8 s ⟨k, hk8⟩]
      cases hs : s ⟨k, hk8⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (Nat.le_of_succ_le hk) s]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨fun j hj ↦ h1 j (by omega), fun j hj hxj ↦ ?_⟩
          by_cases hjk : j.val = k
          · have hjeq : j = ⟨k, hk8⟩ := Fin.ext hjk
            subst hjeq
            have := h1 ⟨k, hk8⟩ le_rfl
            rw [this, hs] at hxj
            exact absurd hxj Bool.false_ne_true
          · exact h2 j (by omega) hxj
        · intro ⟨h1, h2⟩
          refine ⟨fun j hj ↦ ?_, fun j hj hxj ↦ h2 j (by omega) hxj⟩
          by_cases hjk : j.val = k
          · have hjeq : j = ⟨k, hk8⟩ := Fin.ext hjk
            subst hjeq
            rw [hs]
            cases hxk : x ⟨k, hk8⟩
            · rfl
            · have := h2 ⟨k, hk8⟩ (Nat.lt_succ_self k) hxk
              rw [hs] at this; exact absurd this Bool.false_ne_true
          · exact h1 j (by omega)
      · simp only [↓reduceIte]
        have hxor_zmod : ∀ b₁ b₂ : Bool,
            bitVal (ZMod 2) (b₁ ^^ b₂) = bitVal (ZMod 2) b₁ + bitVal (ZMod 2) b₂ := by
          intro b₁ b₂; cases b₁ <;> cases b₂ <;> decide
        rw [hxor_zmod]
        have hsub : (BitString.equivFin 8 s : ℕ) - 2 ^ k =
            (BitString.equivFin 8 (Function.update s ⟨k, hk8⟩ false) : ℕ) := by
          rw [equivFin8_update_false, hs]; simp
        rw [hsub, ih (Nat.le_of_succ_le hk) s,
          ih (Nat.le_of_succ_le hk) (Function.update s ⟨k, hk8⟩ false)]
        rw [← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · refine ⟨fun j hj ↦ h1 j (by omega), fun j hj hxj ↦ ?_⟩
              by_cases hjk : j.val = k
              · have hjeq : j = ⟨k, hk8⟩ := Fin.ext hjk
                subst hjeq; exact hs
              · exact h2 j (by omega) hxj
            · refine ⟨fun j hj ↦ ?_, fun j hj hxj ↦ ?_⟩
              · have hne : j ≠ ⟨k, hk8⟩ := fun h ↦ by subst h; dsimp at hj; omega
                simpa [Function.update_of_ne hne] using h1 j (by omega)
              · by_cases hjk : j.val = k
                · have hjeq : j = ⟨k, hk8⟩ := Fin.ext hjk
                  subst hjeq; exact hs
                · have hne : j ≠ ⟨k, hk8⟩ := fun h ↦ hjk (congrArg Fin.val h)
                  simpa [Function.update_of_ne hne] using h2 j (by omega) hxj
          · intro ⟨h1, h2⟩
            cases hxk : x ⟨k, hk8⟩
            · right
              refine ⟨fun j hj ↦ ?_, fun j hj hxj ↦ ?_⟩
              · by_cases hjk : j = ⟨k, hk8⟩
                · subst hjk; simp [hxk]
                · rw [Function.update_of_ne hjk]
                  exact h1 j (by have : j.val ≠ k := fun h ↦ hjk (Fin.ext h); omega)
              · have hne : j ≠ ⟨k, hk8⟩ := fun h ↦ by subst h; dsimp at hj; omega
                rw [Function.update_of_ne hne]
                exact h2 j (by omega) hxj
            · left
              refine ⟨fun j hj ↦ ?_, fun j hj hxj ↦ h2 j (by omega) hxj⟩
              by_cases hjk : j = ⟨k, hk8⟩
              · subst hjk; rw [hxk, hs]
              · exact h1 j (by have : j.val ≠ k := fun h ↦ hjk (Fin.ext h); omega)
        · rw [Finset.disjoint_filter]
          intro x _ ⟨h1, _⟩ ⟨h2, _⟩
          have a1 := h1 ⟨k, hk8⟩ le_rfl
          have a2 := h2 ⟨k, hk8⟩ le_rfl
          simp only [hs, Function.update_self] at a1 a2
          rw [a1] at a2
          exact Bool.false_ne_true a2.symm
  rw [fmt256_eq_fmtIter, hinv 8 le_rfl a, anfCoeff_eq, subsetMobius]
  have hneg1 : ∀ (m : ℕ) (z : ZMod 2), (-1 : ℤ) ^ m • z = z := fun m z ↦ by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have h : (-1 : ZMod 2) = 1 := by decide
    rw [h, one_pow, one_mul]
  simp_rw [hneg1]
  refine Finset.sum_bij (fun x _ ↦ maskSupport x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_powerset]
    intro j hj
    rw [mem_maskSupport] at hj ⊢
    exact (Finset.mem_filter.mp hx).2.2 j j.isLt hj
  · intro x₁ _ x₂ _ heq
    exact (maskSupportEquiv 8).injective (by simpa [maskSupportEquiv_apply] using heq)
  · intro T hT
    refine ⟨(maskSupportEquiv 8).symm T, ?_,
      by rw [← maskSupportEquiv_apply]; exact (maskSupportEquiv 8).apply_symm_apply T⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j hj ↦ absurd hj (Nat.not_le.mpr j.isLt), fun j _ hxj ↦ ?_⟩
    have hmem : j ∈ T := by
      have hsup : maskSupport ((maskSupportEquiv 8).symm T) = T := by
        rw [← maskSupportEquiv_apply]; exact (maskSupportEquiv 8).apply_symm_apply T
      rw [← hsup, mem_maskSupport]
      exact hxj
    exact mem_maskSupport.mp (Finset.mem_powerset.mp hT hmem)
  · intro x _
    congr 2
    funext j
    simp [mem_maskSupport]

/-- If bit `equivFin 8 a` of `fmt256 v` is `true`, then `#(maskSupport a) ≤ algebraicDegree f`. -/
theorem card_le_algebraicDegree_of_fmt256 (f : BooleanFunction 8) (v : ℕ)
    (hv : ∀ x : BitString 8, v.testBit (BitString.equivFin 8 x : ℕ) = f x)
    (a : BitString 8) (htb : (fmt256 v).testBit (BitString.equivFin 8 a : ℕ) = true) :
    #(maskSupport a) ≤ algebraicDegree f := by
  have hanf : anfCoeff f (maskSupport a) ≠ 0 := by
    rw [← fmt256_testBit_eq_anfCoeff f v hv a, htb]
    decide
  exact card_le_algebraicDegree_of_anfCoeff_ne_zero hanf

/-- `popcount256 (fmt256 v)` equals `anfNonzeroCount f`. -/
theorem popcount256_fmt256_eq_anfNonzeroCount (f : BooleanFunction 8) (v : ℕ)
    (hvlt : v < 2 ^ 256)
    (hv : ∀ x : BitString 8, v.testBit (BitString.equivFin 8 x : ℕ) = f x) :
    popcount256 (fmt256 v) = anfNonzeroCount f := by
  rw [popcount256_eq_card _ (fmt256_lt v hvlt), anfNonzeroCount_eq]
  refine Finset.card_bij (fun a _ ↦ maskSupport a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← fmt256_testBit_eq_anfCoeff f v hv a, ha.2]
    decide
  · intro a₁ _ a₂ _ h
    exact (maskSupportEquiv 8).injective (by simpa [maskSupportEquiv_apply] using h)
  · intro T hT
    refine ⟨(maskSupportEquiv 8).symm T, ?_,
      by rw [← maskSupportEquiv_apply]; exact (maskSupportEquiv 8).apply_symm_apply T⟩
    rw [Finset.mem_filter] at hT ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcoeff := fmt256_testBit_eq_anfCoeff f v hv ((maskSupportEquiv 8).symm T)
    rw [← maskSupportEquiv_apply, (maskSupportEquiv 8).apply_symm_apply] at hcoeff
    cases hb : (fmt256 v).testBit (BitString.equivFin 8 ((maskSupportEquiv 8).symm T) : ℕ)
    · rw [hb] at hcoeff
      exact absurd hcoeff.symm hT.2
    · rfl

end Papers.arxiv_2311_16107
