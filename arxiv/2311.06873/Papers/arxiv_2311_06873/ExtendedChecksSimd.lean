module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06873.ExtendedChecksBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SIMD Bit-Packing, Bit-Clearing, Popcount, and Pascal Row Specifications

Specification lemmas for slot-packed arithmetic (`slotGet`), SIMD bit-clearing
(`clearSimdBits`), popcount collapsing (`collapseSimdHist`), offset bucket merging
(`mergeCollapsedAtOffset`), and alternating Pascal row accumulation (`coeffsFromHistAux`)
used in `ExtendedChecksBase`.

All definitions and theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

private theorem ite_t {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private theorem ite_f {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ### 1. Slot packing and arithmetic -/

/-- Every unpacked SIMD slot is strictly less than `2 ^ W`. -/
theorem slotGet_lt (W s lo : ℕ) : slotGet W s lo < 2 ^ W := by
  rw [slotGet_def]; exact Nat.mod_lt _ (Nat.two_pow_pos W)

/-- Slots at or beyond the bound `n` are zero when `s < 2 ^ (W * n)`. -/
theorem slotGet_of_lt {W s n lo : ℕ} (hs : s < 2 ^ (W * n)) (hn : n ≤ lo) :
    slotGet W s lo = 0 := by
  rw [slotGet_def, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le hs
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W hn))), Nat.zero_mod]

private theorem slotGet_shiftRight_slot (W m x lo : ℕ) :
    slotGet W (x >>> (W * m)) lo = slotGet W x (lo + m) := by
  simp only [slotGet_def, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [← Nat.pow_add, Nat.mul_add, Nat.add_comm (W * m)]

private theorem sum_shift_slot (W N : ℕ) (g : ℕ → ℕ) :
    ∑ lo ∈ Finset.range N, g (lo + 1) * 2 ^ (W * (lo + 1)) =
      2 ^ W * ∑ lo ∈ Finset.range N, g (lo + 1) * 2 ^ (W * lo) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lo _ ↦ ?_
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]; ring

/-- A word `s < 2 ^ (W * N)` expands uniquely as the base-`2 ^ W` sum of its first `N` slots. -/
theorem slot_expansion {W N s : ℕ} (hs : s < 2 ^ (W * N)) :
    s = ∑ lo ∈ Finset.range N, slotGet W s lo * 2 ^ (W * lo) := by
  induction N generalizing s with
  | zero => simp only [Nat.mul_zero, pow_zero, Finset.range_zero, Finset.sum_empty] at hs ⊢; omega
  | succ N ih =>
    rw [Finset.sum_range_succ', Nat.mul_zero, pow_zero, Nat.mul_one, sum_shift_slot,
      show ∑ lo ∈ Finset.range N, slotGet W s (lo + 1) * 2 ^ (W * lo) =
          ∑ lo ∈ Finset.range N, slotGet W (s / 2 ^ W) lo * 2 ^ (W * lo) from
        Finset.sum_congr rfl fun lo _ ↦ by
          have hsh := slotGet_shiftRight_slot W 1 s lo
          rw [Nat.mul_one, Nat.shiftRight_eq_div_pow] at hsh; rw [hsh],
      ← ih (by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W), ← Nat.pow_add, ← Nat.mul_succ]; exact hs),
      show slotGet W s 0 = s % 2 ^ W by simp [slotGet_def, Nat.shiftRight_zero]]
    exact (Nat.div_add_mod s (2 ^ W)).symm

/-- A sum of `N` slot values strictly below `2 ^ W` is strictly below `2 ^ (W * N)`. -/
theorem sum_slot_lt {W N : ℕ} {f : ℕ → ℕ} (hf : ∀ lo < N, f lo < 2 ^ W) :
    ∑ lo ∈ Finset.range N, f lo * 2 ^ (W * lo) < 2 ^ (W * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]; have h1 := ih fun lo hlo ↦ hf lo (Nat.lt_succ_of_lt hlo)
    calc _ < (f N + 1) * 2 ^ (W * N) := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ 2 ^ W * 2 ^ (W * N) := Nat.mul_le_mul_right _ (hf N (Nat.lt_succ_self N))
      _ = 2 ^ (W * (N + 1)) := by rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

/-- Reading slot `lo₀` from a packed slot sum recovers `f lo₀` for `lo₀ < N` and `0` otherwise. -/
theorem slotGet_sum_slot {W N : ℕ} {f : ℕ → ℕ} (hf : ∀ lo < N, f lo < 2 ^ W) (lo₀ : ℕ) :
    slotGet W (∑ lo ∈ Finset.range N, f lo * 2 ^ (W * lo)) lo₀ =
      if lo₀ < N then f lo₀ else 0 := by
  induction N generalizing f lo₀ with
  | zero => simp [slotGet_def]
  | succ N ih =>
    rw [Finset.sum_range_succ', Nat.mul_zero, pow_zero, Nat.mul_one, sum_shift_slot]
    have hf0 := hf 0 (Nat.zero_lt_succ N); cases lo₀ with
    | zero => simp [slotGet_def, Nat.mod_eq_of_lt hf0]
    | succ lo₀ =>
      have h := slotGet_shiftRight_slot W 1
        (2 ^ W * ∑ lo ∈ Finset.range N, f (lo + 1) * 2 ^ (W * lo) + f 0) lo₀
      rw [Nat.mul_one, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.two_pow_pos W),
        Nat.div_eq_of_lt hf0, Nat.add_zero] at h
      rw [← h, ih (fun lo hlo ↦ hf _ (Nat.succ_lt_succ hlo)) lo₀]; simp

/-- Adding two packed slot words without slot overflow adds all slots pointwise. -/
theorem slotGet_add {W N s₁ s₂ : ℕ} (h₁ : s₁ < 2 ^ (W * N)) (h₂ : s₂ < 2 ^ (W * N))
    (hsum : ∀ lo < N, slotGet W s₁ lo + slotGet W s₂ lo < 2 ^ W) :
    s₁ + s₂ < 2 ^ (W * N) ∧ ∀ lo, slotGet W (s₁ + s₂) lo = slotGet W s₁ lo + slotGet W s₂ lo := by
  have heq : s₁ + s₂ =
      ∑ lo ∈ Finset.range N, (slotGet W s₁ lo + slotGet W s₂ lo) * 2 ^ (W * lo) := by
    conv_lhs => rw [slot_expansion h₁, slot_expansion h₂]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨heq ▸ sum_slot_lt hsum, fun lo ↦ ?_⟩; rw [heq, slotGet_sum_slot hsum lo]
  split_ifs with hlo; · rfl
  · have hle := Nat.le_of_not_lt hlo; rw [slotGet_of_lt h₁ hle, slotGet_of_lt h₂ hle]

/-- Scaling a packed slot word without slot overflow scales all slots pointwise. -/
theorem slotGet_mul {W N m s : ℕ} (hs : s < 2 ^ (W * N))
    (hm : ∀ lo < N, m * slotGet W s lo < 2 ^ W) :
    m * s < 2 ^ (W * N) ∧ ∀ lo, slotGet W (m * s) lo = m * slotGet W s lo := by
  have heq : m * s = ∑ lo ∈ Finset.range N, (m * slotGet W s lo) * 2 ^ (W * lo) := by
    conv_lhs => rw [slot_expansion hs]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨heq ▸ sum_slot_lt hm, fun lo ↦ ?_⟩; rw [heq, slotGet_sum_slot hm lo]
  split_ifs with hlo; · rfl
  · rw [slotGet_of_lt hs (Nat.le_of_not_lt hlo), Nat.mul_zero]

/-! ### 2. Popcount and SIMD bit-clearing -/

/-- Binary Hamming weight (number of `1` bits in the binary expansion of `n`). -/
@[expose] def popcountNat : ℕ → ℕ
  | 0 => 0 | n + 1 => (n + 1) % 2 + popcountNat ((n + 1) / 2)
termination_by n => n

/-- `popcountNat` vanishes at `0`. -/
@[simp] theorem popcountNat_zero : popcountNat 0 = 0 := by simp [popcountNat]

/-- Binary recurrence for `popcountNat`. -/
theorem popcountNat_eq (n : ℕ) : popcountNat n = n % 2 + popcountNat (n / 2) := by
  cases n <;> simp [popcountNat]

private theorem popcountNat_two_pow_mul_add (b q r : ℕ) (hr : r < 2 ^ b) :
    popcountNat (2 ^ b * q + r) = popcountNat q + popcountNat r := by
  induction b generalizing q r with
  | zero => simp only [pow_zero] at hr; simp [show r = 0 by omega]
  | succ b ih =>
    have hq : 2 ^ (b + 1) * q + r = 2 * (2 ^ b * q + r / 2) + r % 2 := by
      have : 2 ^ (b + 1) * q = 2 * (2 ^ b * q) := by rw [Nat.pow_succ]; ring
      omega
    rw [hq, popcountNat_eq (2 * _ + r % 2), Nat.mul_add_mod, Nat.mod_mod,
      Nat.mul_add_div (by decide), show r % 2 / 2 = 0 by omega, Nat.add_zero,
      ih q (r / 2) (by rw [Nat.pow_succ] at hr; omega), popcountNat_eq r]; omega

/-- Fuel-bounded 4-bit popcount `popcountAux` agrees with `popcountNat` when
`n < 2 ^ (4 * fuel)`. -/
theorem popcountAux_eq {fuel n : ℕ} (hn : n < 2 ^ (4 * fuel)) :
    popcountAux fuel n = popcountNat n := by
  induction fuel generalizing n with
  | zero => simp only [Nat.mul_zero, pow_zero] at hn; simp [show n = 0 by omega, popcountAux_zero]
  | succ fuel ih =>
    rw [popcountAux_succ]; by_cases h0 : n = 0; · subst h0; simp
    · have hp4 : popcount4 (n % 16) = popcountNat (n % 16) := by
        have hm := Nat.mod_lt n (by decide : 0 < 16)
        rcases (by omega : n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 3 ∨ n % 16 = 4 ∨
            n % 16 = 5 ∨ n % 16 = 6 ∨ n % 16 = 7 ∨ n % 16 = 8 ∨ n % 16 = 9 ∨ n % 16 = 10 ∨
            n % 16 = 11 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15) with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp [h, popcount4_eq_ite, popcountNat]
      rw [ite_f (by simp [h0]), hp4, ih (by
        rw [Nat.div_lt_iff_lt_mul (by decide), show 2 ^ (4 * fuel) * 16 = 2 ^ (4 * (fuel + 1))
          from by rw [show 4 * (fuel + 1) = 4 * fuel + 4 by omega, Nat.pow_add]]; exact hn)]
      conv_rhs =>
        rw [← Nat.div_add_mod n (2 ^ 4),
          popcountNat_two_pow_mul_add 4 (n / 2 ^ 4) (n % 2 ^ 4) (Nat.mod_lt _ (by decide))]
      rw [show (2 ^ 4 : ℕ) = 16 by decide]; ring

private theorem testBit_sub_two_pow {lo b : ℕ} (h : lo.testBit b = true) :
    2 ^ b ≤ lo ∧ (lo - 2 ^ b).testBit b = false := by
  have hge : 2 ^ b ≤ lo := by_contra fun hlt ↦ by
    have := Nat.testBit_lt_two_pow (Nat.lt_of_not_le hlt); simp [h] at this
  have hadd := Nat.testBit_two_pow_add_eq (lo - 2 ^ b) b
  rw [Nat.add_comm, Nat.sub_add_cancel hge, h] at hadd
  exact ⟨hge, by cases hsub : (lo - 2 ^ b).testBit b <;> [rfl; simp [hsub] at hadd]⟩

private theorem nat_mod_two_pow_succ_eq (lo b : ℕ) :
    lo % 2 ^ (b + 1) = 2 ^ b * (lo / 2 ^ b % 2) + lo % 2 ^ b := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt lo (Nat.two_pow_pos b))]
  by_cases hi : i < b
  · simp [Nat.lt_succ_of_lt hi, hi, Nat.testBit_mod_two_pow]
  · rw [Nat.testBit_mod_two_pow]; by_cases hib : i = b
    · subst hib; simp [Nat.testBit_eq_decide_div_mod_eq]
    · have hlt2 : lo / 2 ^ b % 2 < 2 ^ (i - b) := lt_of_lt_of_le (Nat.mod_lt _ (by decide))
        (show (2 ^ 1 : ℕ) ≤ 2 ^ (i - b) from Nat.pow_le_pow_right (by decide) (by omega))
      simp [show ¬(i < b + 1) by omega, hi, Nat.testBit_lt_two_pow hlt2]

private theorem testBit_add_two_pow_of_false {x b i : ℕ} (hx : x.testBit b = false) :
    (x + 2 ^ b).testBit i = if i = b then true else x.testBit i := by
  have hm0 : x / 2 ^ b % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hx; omega
  have hdb : x / 2 ^ b = 2 * (x / 2 ^ (b + 1)) := by
    have := (Nat.div_add_mod (x / 2 ^ b) 2).symm
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, hm0, Nat.add_zero] at this; exact this
  have hxb : x + 2 ^ b = 2 ^ (b + 1) * (x / 2 ^ (b + 1)) + (2 ^ b + x % 2 ^ b) := by
    have h1 := Nat.div_add_mod x (2 ^ b)
    rw [hdb, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one] at h1; omega
  have hrl : 2 ^ b + x % 2 ^ b < 2 ^ (b + 1) := by
    have := Nat.mod_lt x (Nat.two_pow_pos b); rw [Nat.pow_succ]; omega
  rw [hxb, Nat.testBit_two_pow_mul_add _ hrl]
  by_cases hib : i = b
  · subst hib; simp [Nat.testBit_two_pow_add_eq, hx]
  · rcases Nat.lt_or_gt_of_ne hib with hlt | hgt
    · simp [Nat.lt_succ_of_lt hlt, hib, Nat.testBit_two_pow_add_gt hlt,
        Nat.testBit_mod_two_pow, hlt]
    · simp only [show ¬(i < b + 1) by omega, ↓reduceIte, hib]
      conv_rhs => rw [← Nat.div_add_mod x (2 ^ (b + 1)),
        Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos (b + 1)))]
      simp [show ¬(i < b + 1) by omega]

private theorem add_two_pow_lt_of_testBit_false {L b lo : ℕ} (hb : b < L)
    (hlo : lo < 2 ^ L) (hbit : lo.testBit b = false) : lo + 2 ^ b < 2 ^ L :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    rw [testBit_add_two_pow_of_false hbit, ite_f (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hi))

private theorem testBit_buildSimdMaskAux (n s acc : ℕ) (hs : 0 < s) (hacc : acc < 2 ^ s) (j : ℕ) :
    (buildSimdMaskAux s n acc).testBit j = (decide (j < 2 ^ n * s) && acc.testBit (j % s)) := by
  induction n generalizing s acc j with
  | zero =>
    rw [buildSimdMaskAux_zero, Nat.pow_zero, Nat.one_mul]; by_cases hj : j < s
    · simp [hj, Nat.mod_eq_of_lt hj]
    · simp [hj, Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hj)))]
  | succ n ih =>
    rw [buildSimdMaskAux_succ]; set acc' := acc ||| (acc <<< s)
    have hstep (k : ℕ) : acc'.testBit k = (decide (k < s * 2) && acc.testBit (k % s)) := by
      simp only [acc', Nat.testBit_or, Nat.testBit_shiftLeft]
      have hf (m : ℕ) (hm : s ≤ m) :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) hm))
      by_cases hk1 : k < s
      · simp [hk1, show k < s * 2 by omega, Nat.mod_eq_of_lt hk1]
      · by_cases hk2 : k < s * 2
        · simp [hk2, show k ≥ s by omega, hf k (by omega), show k - s = k % s by
            conv_rhs => rw [show k = 1 * s + (k - s) by omega, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt (by omega)]]
        · simp [hk2, hf k (by omega), hf (k - s) (by omega)]
    rw [ih (s * 2) acc' (by omega) (Nat.lt_pow_two_of_testBit _ fun k hk ↦ by
        rw [hstep, decide_eq_false (by omega), Bool.false_and]) j, hstep,
      Nat.mod_mod_of_dvd j ⟨2, by ring⟩]
    simp [Nat.mod_lt j (show 0 < s * 2 by omega), show 2 ^ n * (s * 2) = 2 ^ (n + 1) * s by ring]

private theorem makeBitClearSpec_spec {L W b : ℕ} (hW : 0 < W) (hb : b < L) :
    (makeBitClearSpec L W b).1 = W * 2 ^ b ∧ (makeBitClearSpec L W b).2 < 2 ^ (W * 2 ^ L) ∧
    (∀ lo < 2 ^ L, ∀ k < W, (makeBitClearSpec L W b).2.testBit (W * lo + k) = !lo.testBit b) ∧
    (∀ j ≥ W * 2 ^ L, (makeBitClearSpec L W b).2.testBit j = false) := by
  simp only [makeBitClearSpec_def]; set sh := W * 2 ^ b; set block := (1 <<< sh) - 1
  have hsh : 0 < sh := Nat.mul_pos hW (Nat.two_pow_pos b)
  have hbeq : block = 2 ^ sh - 1 := by simp [block, Nat.one_shiftLeft]
  have htest (j : ℕ) : (buildSimdMaskAux (sh * 2) (L - 1 - b) block).testBit j =
      (decide (j < W * 2 ^ L) && decide (j % (sh * 2) < sh)) := by
    rw [testBit_buildSimdMaskAux _ (sh * 2) block (by omega) (hbeq ▸ lt_of_lt_of_le
      (Nat.sub_lt (Nat.two_pow_pos sh) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))
      j, show 2 ^ (L - 1 - b) * (sh * 2) = W * 2 ^ L by
        rw [show sh * 2 = W * (2 ^ b * 2) by ring, ← Nat.pow_succ, ← Nat.mul_assoc,
          Nat.mul_comm _ W, Nat.mul_assoc, ← Nat.pow_add, show L - 1 - b + (b + 1) = L by omega]]
    by_cases hj : j < W * 2 ^ L
    · rw [hbeq, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.true_and]
    · simp [hj]
  refine ⟨trivial, Nat.lt_pow_two_of_testBit _ (fun j hj ↦ by
    rw [htest, decide_eq_false (by omega), Bool.false_and]), ?_, fun j hj ↦ by
    rw [htest, decide_eq_false (by omega), Bool.false_and]⟩
  intro lo hlo k hk; set r := lo % 2 ^ (b + 1)
  have hr_lt : r < 2 ^ (b + 1) := Nat.mod_lt lo (Nat.two_pow_pos (b + 1))
  have hdec : W * r + k < sh ↔ r < 2 ^ b := ⟨fun h ↦ by
    by_contra hge; exact absurd h (Nat.not_lt.mpr (le_trans (Nat.mul_le_mul_left W (by omega))
      (Nat.le_add_right _ _))), fun h ↦ by
    have hmul : W * (r + 1) ≤ sh := Nat.mul_le_mul_left W h
    rw [Nat.mul_add_one] at hmul; omega⟩
  rw [htest, decide_eq_true (lt_of_lt_of_le (by rw [Nat.mul_add_one]; omega)
      (Nat.mul_le_mul_left W hlo)), Bool.true_and,
    show sh * 2 = W * 2 ^ (b + 1) by rw [Nat.pow_succ]; ring,
    show W * lo + k = (W * 2 ^ (b + 1)) * (lo / 2 ^ (b + 1)) + (W * r + k) by
      conv_lhs => rw [← Nat.div_add_mod lo (2 ^ (b + 1)), Nat.mul_add, ← Nat.mul_assoc]
      rw [Nat.add_assoc],
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (lt_of_lt_of_le (by rw [Nat.mul_add_one]; omega)
      (Nat.mul_le_mul_left W hr_lt)), Nat.testBit_eq_decide_div_mod_eq,
    show decide (W * r + k < sh) = decide (r < 2 ^ b) from decide_eq_decide.mpr hdec,
    show r = 2 ^ b * (lo / 2 ^ b % 2) + lo % 2 ^ b from nat_mod_two_pow_succ_eq lo b]
  have := Nat.mod_lt lo (Nat.two_pow_pos b)
  rcases Nat.mod_two_eq_zero_or_one (lo / 2 ^ b) with h0 | h1
  · simp [h0, this]
  · simp [h1, show ¬(2 ^ b + lo % 2 ^ b < 2 ^ b) by omega]

private theorem splitMask_spec {L W s b : ℕ} (hW : 0 < W) (hb : b < L)
    (hs : s < 2 ^ (W * 2 ^ L)) :
    let sp := makeBitClearSpec L W b; let s0 := s &&& sp.2; let s1 := (s - s0) >>> sp.1
    s0 < 2 ^ (W * 2 ^ L) ∧ s1 < 2 ^ (W * 2 ^ L) ∧
    (∀ lo < 2 ^ L, slotGet W s0 lo = if lo.testBit b then 0 else slotGet W s lo) ∧
    ∀ lo < 2 ^ L, slotGet W s1 lo = if lo.testBit b then 0 else slotGet W s (lo + 2 ^ b) := by
  intro sp s0 s1; rcases makeBitClearSpec_spec hW hb with ⟨hsp1, _, hsp3, hsp4⟩
  have hs0_lt : s0 < 2 ^ (W * 2 ^ L) := Nat.lt_pow_two_of_testBit _ fun j hj ↦ by
    rw [Nat.testBit_and, hsp4 j hj, Bool.and_false]
  have hs0_slot : ∀ lo < 2 ^ L, slotGet W s0 lo = if lo.testBit b then 0 else slotGet W s lo :=
    fun lo hlo ↦ Nat.eq_of_testBit_eq fun k ↦ by
      by_cases hk : k < W
      · rw [slotGet_def, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hk,
          Bool.true_and, Nat.testBit_and, hsp3 lo hlo k hk]
        cases lo.testBit b <;> simp [slotGet_def, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
          hk]
      · simp [slotGet_def, Nat.testBit_mod_two_pow, hk]
        cases lo.testBit b <;> simp [Nat.testBit_mod_two_pow, hk]
  have hs1_eq : s - s0 = ∑ lo ∈ Finset.range (2 ^ L),
      (if lo.testBit b then slotGet W s lo else 0) * 2 ^ (W * lo) := by
    suffices s0 + ∑ lo ∈ Finset.range (2 ^ L),
        (if lo.testBit b then slotGet W s lo else 0) * 2 ^ (W * lo) = s by omega
    rw [show s0 = ∑ lo ∈ Finset.range (2 ^ L),
        (if lo.testBit b then 0 else slotGet W s lo) * 2 ^ (W * lo) by
      conv_lhs => rw [slot_expansion hs0_lt]
      exact Finset.sum_congr rfl fun lo hlo ↦ by rw [hs0_slot lo (Finset.mem_range.mp hlo)],
      ← Finset.sum_add_distrib]
    conv_rhs => rw [slot_expansion hs]
    exact Finset.sum_congr rfl fun lo _ ↦ by cases lo.testBit b <;> simp
  have hs1_lt : s - s0 < 2 ^ (W * 2 ^ L) := hs1_eq ▸ sum_slot_lt fun lo _ ↦ by
    cases lo.testBit b <;> [exact Nat.two_pow_pos W; exact slotGet_lt W s lo]
  have hsh_lt : s1 < 2 ^ (W * 2 ^ L) := by
    rw [show s1 = (s - s0) >>> sp.1 from rfl, hsp1, Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hs1_lt
  refine ⟨hs0_lt, hsh_lt, hs0_slot, fun lo _ ↦ ?_⟩
  rw [show s1 = (s - s0) >>> sp.1 from rfl, hsp1, slotGet_shiftRight_slot]
  by_cases hhi : lo + 2 ^ b < 2 ^ L
  · rw [hs1_eq, slotGet_sum_slot (fun lo' _ ↦ by
      cases lo'.testBit b <;> [exact Nat.two_pow_pos W; exact slotGet_lt W s lo']),
      ite_t hhi, Nat.add_comm lo, Nat.testBit_two_pow_add_eq]; cases lo.testBit b <;> simp
  · rw [slotGet_of_lt hs1_lt (Nat.le_of_not_lt hhi), slotGet_of_lt hs (Nat.le_of_not_lt hhi)]
    cases lo.testBit b <;> rfl

private theorem clearStep_spec {L W s b : ℕ} (hW : 0 < W) (hb : b < L)
    (hs : s < 2 ^ (W * 2 ^ L)) (hsum : ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo < 2 ^ W) :
    let sp := makeBitClearSpec L W b; let s0 := s &&& sp.2; let s' := s0 + ((s - s0) >>> sp.1)
    s' < 2 ^ (W * 2 ^ L) ∧ (∑ lo ∈ Finset.range (2 ^ L), slotGet W s' lo =
      ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo) ∧
    ∀ lo < 2 ^ L, slotGet W s' lo =
      if lo.testBit b then 0 else slotGet W s lo + slotGet W s (lo + 2 ^ b) := by
  intro sp s0 s'; rcases splitMask_spec hW hb hs with ⟨hs0_lt, hsh_lt, hs0_slot, hsh_slot⟩
  rcases slotGet_add hs0_lt hsh_lt (fun lo hlo ↦ by
    rw [hs0_slot lo hlo, hsh_slot lo hlo]; cases hbit : lo.testBit b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : lo ≠ lo + 2 ^ b := by have := Nat.two_pow_pos b; omega
      have := Finset.add_sum_erase (Finset.range (2 ^ L)) (fun x ↦ slotGet W s x)
        (Finset.mem_range.mpr hlo)
      have := Finset.single_le_sum (f := fun x ↦ slotGet W s x) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr
          (add_two_pow_lt_of_testBit_false hb hlo hbit)⟩); omega
    · simp [Nat.two_pow_pos W]) with ⟨hs'_lt, hs'_slot⟩
  refine ⟨hs'_lt, ?_, fun lo hlo ↦ by
    rw [hs'_slot lo, hs0_slot lo hlo, hsh_slot lo hlo]; cases lo.testBit b <;> simp⟩
  let swap (lo : ℕ) : ℕ := if lo.testBit b then lo - 2 ^ b else lo + 2 ^ b
  have hswap (lo : ℕ) (hlo : lo < 2 ^ L) :
      swap lo < 2 ^ L ∧ swap (swap lo) = lo ∧ (swap lo).testBit b = !lo.testBit b := by
    by_cases hbit : lo.testBit b
    · rcases testBit_sub_two_pow hbit with ⟨hge, hflip⟩
      simp [swap, hbit, hflip, Nat.sub_add_cancel hge, lt_of_le_of_lt (Nat.sub_le _ _) hlo]
    · have hfb := Bool.eq_false_iff.mpr hbit
      have hlt := add_two_pow_lt_of_testBit_false hb hlo hfb; rw [Nat.add_comm] at hlt
      simp [swap, hbit, Nat.add_comm lo, Nat.testBit_two_pow_add_eq, hlt]
  rw [Finset.sum_congr rfl fun lo _ ↦ hs'_slot lo, Finset.sum_add_distrib,
    Finset.sum_congr rfl fun lo hlo ↦ hs0_slot lo (Finset.mem_range.mp hlo),
    show ∑ lo ∈ Finset.range (2 ^ L), slotGet W ((s - s0) >>> sp.1) lo =
        ∑ lo ∈ Finset.range (2 ^ L), if lo.testBit b then slotGet W s lo else 0 by
      rw [Finset.sum_congr rfl fun lo hlo ↦ hsh_slot lo (Finset.mem_range.mp hlo)]
      exact Finset.sum_bij' (fun lo _ ↦ swap lo) (fun lo _ ↦ swap lo)
        (fun lo hlo ↦ Finset.mem_range.mpr (hswap lo (Finset.mem_range.mp hlo)).1)
        (fun lo hlo ↦ Finset.mem_range.mpr (hswap lo (Finset.mem_range.mp hlo)).1)
        (fun lo hlo ↦ (hswap lo (Finset.mem_range.mp hlo)).2.1)
        (fun lo hlo ↦ (hswap lo (Finset.mem_range.mp hlo)).2.1) (fun lo hlo ↦ by
          rw [(hswap lo (Finset.mem_range.mp hlo)).2.2]
          cases hbit : lo.testBit b <;> simp [swap, hbit]),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun lo _ ↦ by cases lo.testBit b <;> simp

private theorem ldiff_two_pow_eq_iff (b lo' lo : ℕ) :
    Nat.ldiff lo' (2 ^ b) = lo ↔ lo.testBit b = false ∧ (lo' = lo ∨ lo' = lo + 2 ^ b) := by
  have hld (x y i : ℕ) : (Nat.ldiff x y).testBit i = (x.testBit i && !y.testBit i) := by
    rw [Nat.ldiff, Nat.testBit_bitwise (by decide)]
  constructor
  · intro heq
    have hf : lo.testBit b = false := by rw [← heq, hld, Nat.testBit_two_pow]; simp
    refine ⟨hf, ?_⟩; by_cases hb' : lo'.testBit b = false
    · left; exact Nat.eq_of_testBit_eq fun i ↦ by
        have hi := congrArg (fun n ↦ n.testBit i) heq; rw [hld, Nat.testBit_two_pow] at hi
        by_cases hbi : b = i; · subst hbi; rw [hb', hf]
        · simpa [hbi] using hi
    · right; rcases testBit_sub_two_pow (Bool.eq_true_of_not_eq_false hb') with ⟨hge, hsub⟩
      suffices lo' - 2 ^ b = lo by omega
      exact Nat.eq_of_testBit_eq fun i ↦ by
        by_cases hbi : b = i; · subst hbi; rw [hsub, hf]
        · have h1 := testBit_add_two_pow_of_false hsub (i := i)
          have hi := congrArg (fun n ↦ n.testBit i) heq
          rw [Nat.sub_add_cancel hge, ite_f (Ne.symm hbi)] at h1
          rw [hld, Nat.testBit_two_pow] at hi; simpa [hbi, ← h1] using hi
  · rintro ⟨hf, rfl | rfl⟩ <;> refine Nat.eq_of_testBit_eq fun i ↦ ?_
    · rw [hld, Nat.testBit_two_pow]; by_cases hbi : b = i
      · subst hbi; simp [hf]
      · simp [hbi]
    · rw [hld, Nat.testBit_two_pow, testBit_add_two_pow_of_false hf]
      by_cases hbi : b = i
      · subst hbi; simp [hf]
      · simp [hbi, Ne.symm hbi]

private theorem map_range_shift {α : Type*} (f : ℕ → α) (k n : ℕ) :
    (List.range (n + 1)).map (fun i ↦ f (k + i)) =
      f k :: (List.range n).map (fun i ↦ f (k + 1 + i)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  exact congrArg _ (List.map_congr_left fun i _ ↦ by simp [Nat.add_assoc, Nat.add_comm 1 i])

private theorem clearSimdBits_extractAux (L W s loCm : ℕ) (hW : 0 < W) :
    ∀ n k cur : ℕ, k + n ≤ L → cur < 2 ^ (W * 2 ^ L) →
      (∑ lo ∈ Finset.range (2 ^ L), slotGet W cur lo =
        ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo) →
      (∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo < 2 ^ W) →
      (∀ lo < 2 ^ L, slotGet W cur lo = ∑ lo' ∈ Finset.range (2 ^ L),
        if Nat.ldiff lo' (loCm % 2 ^ k) == lo then slotGet W s lo' else 0) →
      let sp := (List.range n).map fun i ↦ makeBitClearSpec L W (k + i)
      let res := clearSimdBits cur (extractBitSpecsAux sp (loCm / 2 ^ k))
      res < 2 ^ (W * 2 ^ L) ∧ (∑ lo ∈ Finset.range (2 ^ L), slotGet W res lo =
        ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo) ∧
      ∀ lo < 2 ^ L, slotGet W res lo = ∑ lo' ∈ Finset.range (2 ^ L),
        if Nat.ldiff lo' (loCm % 2 ^ (k + n)) == lo then slotGet W s lo' else 0 := by
  intro n; induction n with
  | zero =>
    intro k cur _ hcur hse _ hsl
    simp only [List.range_zero, List.map_nil, extractBitSpecsAux_nil, clearSimdBits_nil,
      Nat.add_zero]
    exact ⟨hcur, hse, hsl⟩
  | succ n ih =>
    intro k cur hkn hcur hse hslt hsl; have hkl : k < L := by omega
    rw [map_range_shift (makeBitClearSpec L W) k n]; dsimp only
    rw [extractBitSpecsAux_cons]; dsimp only
    rw [show (loCm / 2 ^ k) / 2 = loCm / 2 ^ (k + 1) by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]]
    by_cases hbit : loCm / 2 ^ k % 2 = 1
    · rw [ite_t (by simp [hbit]), clearSimdBits_cons]
      rcases clearStep_spec hW hkl hcur (hse ▸ hslt) with ⟨hcur', hsum', hsl'⟩
      set cur' := (cur &&& (makeBitClearSpec L W k).2) +
        ((cur - (cur &&& (makeBitClearSpec L W k).2)) >>> (makeBitClearSpec L W k).1)
      have hres := ih (k + 1) cur' (by omega) hcur' (hsum'.trans hse) hslt fun lo hlo ↦ by
        rw [hsl' lo hlo]
        have hld (lo' : ℕ) : Nat.ldiff lo' (loCm % 2 ^ (k + 1)) =
            Nat.ldiff (Nat.ldiff lo' (loCm % 2 ^ k)) (2 ^ k) := Nat.eq_of_testBit_eq fun i ↦ by
          have htw (x y : ℕ) : (Nat.ldiff x y).testBit i = (x.testBit i && !y.testBit i) := by
            rw [Nat.ldiff, Nat.testBit_bitwise (by decide)]
          rw [htw, htw, htw, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
          by_cases hik : i = k
          · subst hik; simp [Nat.testBit_eq_decide_div_mod_eq, hbit]
          · by_cases hlt : i < k <;> simp [Ne.symm hik, hlt, show i < k + 1 ↔ i < k by omega]
        cases hlob : lo.testBit k
        · rw [ite_f (by decide), hsl lo hlo, hsl (lo + 2 ^ k)
            (add_two_pow_lt_of_testBit_false hkl hlo hlob), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun lo' _ ↦ ?_
          rw [hld]; simp only [beq_iff_eq, ldiff_two_pow_eq_iff, hlob, true_and]
          by_cases h1 : Nat.ldiff lo' (loCm % 2 ^ k) = lo <;>
            by_cases h2 : Nat.ldiff lo' (loCm % 2 ^ k) = lo + 2 ^ k <;> simp [h1, h2]
        · rw [ite_t (by decide)]; symm; refine Finset.sum_eq_zero fun lo' _ ↦ ?_
          rw [hld]; simp [beq_iff_eq, ldiff_two_pow_eq_iff, hlob]
      rwa [Nat.add_assoc, Nat.add_comm 1 n] at hres
    · have hm0 : loCm / 2 ^ k % 2 = 0 := by omega
      rw [ite_f (by simp [hm0])]
      have hres := ih (k + 1) cur (by omega) hcur hse hslt (by
        rwa [nat_mod_two_pow_succ_eq loCm k, hm0, Nat.mul_zero, Nat.zero_add])
      rwa [Nat.add_assoc, Nat.add_comm 1 n] at hres

/-- Clearing bits of `s` according to `extractBitSpecsAux (getBitSpecs L W) loCm` preserves slot
boundedness and total mass while collapsing slots `lo'` into `Nat.ldiff lo' loCm`. -/
theorem clearSimdBits_extractBitSpecsAux {L W s loCm : ℕ} (hW : 0 < W)
    (hs : s < 2 ^ (W * 2 ^ L))
    (hsum : ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo < 2 ^ W) (hcm : loCm < 2 ^ L) :
    let s' := clearSimdBits s (extractBitSpecsAux (getBitSpecs L W) loCm)
    s' < 2 ^ (W * 2 ^ L) ∧ (∑ lo ∈ Finset.range (2 ^ L), slotGet W s' lo =
      ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo) ∧
    ∀ lo < 2 ^ L, slotGet W s' lo =
      ∑ lo' ∈ Finset.range (2 ^ L), if Nat.ldiff lo' loCm == lo then slotGet W s lo' else 0 := by
  have h := clearSimdBits_extractAux L W s loCm hW L 0 s (by omega) hs rfl hsum fun lo hlo ↦ by
    have hld0 (x : ℕ) : Nat.ldiff x 0 = x := Nat.eq_of_testBit_eq fun i ↦ by
      rw [Nat.ldiff, Nat.testBit_bitwise (by decide), Nat.zero_testBit]; simp
    simp only [Nat.pow_zero, Nat.mod_one, hld0]; symm; rw [Finset.sum_eq_single lo]
    exacts [by simp, fun lo' _ hne ↦ by simp [hne], fun hn ↦ absurd (Finset.mem_range.mpr hlo) hn]
  simp only [Nat.zero_add, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hcm] at h
  rwa [getBitSpecs_eq_map]

/-! ### 3. SIMD popcount collapse and bucket merging -/

private theorem popcountNat_lt_le {x b : ℕ} (hx : x < 2 ^ b) : popcountNat x ≤ b := by
  induction b generalizing x with
  | zero => simp only [pow_zero] at hx; simp [show x = 0 by omega]
  | succ b ih =>
    rw [popcountNat_eq]; have := ih (show x / 2 < 2 ^ b by rw [Nat.pow_succ] at hx; omega); omega

private def bucketSum (L W s b m : ℕ) : ℕ :=
  if m % 2 ^ b ≤ b then ∑ lo' ∈ Finset.range (2 ^ L),
    if lo' / 2 ^ b == m / 2 ^ b ∧ popcountNat (lo' % 2 ^ b) == m % 2 ^ b then
      slotGet W s lo' else 0 else 0

private theorem collapse_step_eval {L W s b cur evenP oddP lo : ℕ} (hb : b < L)
    (hlo : lo < 2 ^ L)
    (heven : slotGet W evenP lo = if lo.testBit b then 0 else slotGet W cur lo)
    (hodd : ∀ m < 2 ^ L,
      slotGet W oddP m = if m.testBit b then 0 else slotGet W cur (m + 2 ^ b))
    (hsh : slotGet W (oddP <<< W) lo = if lo = 0 then 0 else slotGet W oddP (lo - 1))
    (hcur : ∀ m < 2 ^ L, slotGet W cur m = bucketSum L W s b m) :
    slotGet W evenP lo + slotGet W (oddP <<< W) lo = bucketSum L W s (b + 1) lo := by
  have hm (lo' q : ℕ) (bit : Bool) : (lo' / 2 ^ b == 2 * q + bit.toNat) =
      (lo' / 2 ^ (b + 1) == q && lo'.testBit b == bit) := by
    have h1 := (Nat.div_add_mod (lo' / 2 ^ b) 2).symm
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h1
    rw [h1, Nat.testBit_eq_decide_div_mod_eq, h1]
    rcases Nat.mod_two_eq_zero_or_one (lo' / 2 ^ b) with h | h <;>
      cases bit <;> by_cases hd : lo' / 2 ^ (b + 1) = q <;> simp [h, hd] <;> omega
  have hpc (lo' : ℕ) : popcountNat (lo' % 2 ^ (b + 1)) =
      popcountNat (lo' % 2 ^ b) + if lo'.testBit b then 1 else 0 := by
    rw [nat_mod_two_pow_succ_eq,
      popcountNat_two_pow_mul_add b _ _ (Nat.mod_lt lo' (Nat.two_pow_pos b)),
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (lo' / 2 ^ b) with h | h <;>
      simp [h, popcountNat_eq 1, Nat.add_comm]
  have hev : slotGet W evenP lo = if lo % 2 ^ (b + 1) ≤ b then ∑ lo' ∈ Finset.range (2 ^ L),
      if lo' / 2 ^ (b + 1) == lo / 2 ^ (b + 1) ∧ lo'.testBit b == false ∧
          popcountNat (lo' % 2 ^ b) == lo % 2 ^ (b + 1) then slotGet W s lo' else 0 else 0 := by
    rw [heven]; by_cases hr : lo % 2 ^ (b + 1) ≤ b
    · have hb0 : lo / 2 ^ b % 2 = 0 := by
        have hlt2 : lo % 2 ^ (b + 1) < 2 ^ b := lt_of_le_of_lt hr Nat.lt_two_pow_self
        rcases Nat.mod_two_eq_zero_or_one (lo / 2 ^ b) with h | h; · exact h
        · rw [nat_mod_two_pow_succ_eq, h, Nat.mul_one] at hlt2; omega
      have hmod : lo % 2 ^ b = lo % 2 ^ (b + 1) := by
        rw [nat_mod_two_pow_succ_eq, hb0, Nat.mul_zero, Nat.zero_add]
      have hdiv : lo / 2 ^ b = 2 * (lo / 2 ^ (b + 1)) := by
        have := (Nat.div_add_mod (lo / 2 ^ b) 2).symm
        rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ, hb0, Nat.add_zero] at this
      rw [ite_f (by simp [Nat.testBit_eq_decide_div_mod_eq, hb0]),
        hcur lo hlo, bucketSum, ite_t hr, ite_t (hmod ▸ hr), hmod, hdiv]
      refine Finset.sum_congr rfl fun lo' _ ↦ ?_
      have h0 := hm lo' (lo / 2 ^ (b + 1)) false
      simp only [Bool.toNat_false, Nat.add_zero] at h0
      simp only [h0, Bool.and_eq_true, beq_iff_eq, and_assoc]
    · rw [ite_f hr]; by_cases hbt : lo.testBit b = true; · rw [ite_t hbt]
      · have hb0 : lo / 2 ^ b % 2 = 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbt; omega
        rw [ite_f hbt, hcur lo hlo, bucketSum, ite_f (by
          rw [nat_mod_two_pow_succ_eq lo b, hb0, Nat.mul_zero, Nat.zero_add] at hr; exact hr)]
  have hod : slotGet W (oddP <<< W) lo =
      if 0 < lo % 2 ^ (b + 1) ∧ lo % 2 ^ (b + 1) ≤ b + 1 then ∑ lo' ∈ Finset.range (2 ^ L),
        if lo' / 2 ^ (b + 1) == lo / 2 ^ (b + 1) ∧ lo'.testBit b == true ∧
            popcountNat (lo' % 2 ^ b) == lo % 2 ^ (b + 1) - 1 then
          slotGet W s lo' else 0 else 0 := by
    rw [hsh]; by_cases hzero : lo % 2 ^ (b + 1) = 0
    · conv_rhs => rw [ite_f (by omega)]
      cases lo with
      | zero => rfl
      | succ m =>
        rw [ite_f (by omega), Nat.add_sub_cancel, hodd m (by omega)]
        have hmod1 : (m % 2 ^ (b + 1) + 1) % 2 ^ (b + 1) = 0 := by rw [Nat.mod_add_mod, hzero]
        have hlt := Nat.mod_lt m (Nat.two_pow_pos (b + 1))
        have hmeq : m % 2 ^ (b + 1) = 2 ^ (b + 1) - 1 := by
          by_contra hne
          have := Nat.mod_eq_of_lt (show m % 2 ^ (b + 1) + 1 < 2 ^ (b + 1) by omega); omega
        have hm1 : m.testBit b = true := by
          have := Nat.testBit_mod_two_pow m (b + 1) b
          rw [hmeq, Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.lt_succ_self b),
            Bool.true_and] at this; exact this.symm
        simp [hm1]
    · have hne : lo ≠ 0 := fun h0 ↦ by subst h0; simp at hzero
      rw [ite_f hne, hodd (lo - 1) (by omega)]
      have hm_eq : lo - 1 = 2 ^ (b + 1) * (lo / 2 ^ (b + 1)) + (lo % 2 ^ (b + 1) - 1) := by
        have := Nat.div_add_mod lo (2 ^ (b + 1)); omega
      have hlt_rem : lo % 2 ^ (b + 1) - 1 < 2 ^ (b + 1) :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt lo (Nat.two_pow_pos (b + 1)))
      have hm_mod : (lo - 1) % 2 ^ (b + 1) = lo % 2 ^ (b + 1) - 1 := by
        rw [hm_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
      by_cases hmbt : (lo - 1).testBit b = true
      · simp only [hmbt, ↓reduceIte]; symm; rw [ite_f]; intro ⟨_, hle⟩
        have h1 : ((lo - 1) % 2 ^ (b + 1)).testBit b = true := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_succ_self b), Bool.true_and, hmbt]
        rw [Nat.testBit_lt_two_pow (hm_mod.symm ▸ lt_of_le_of_lt (by omega)
          Nat.lt_two_pow_self)] at h1; exact Bool.noConfusion h1
      · have hmbf : (lo - 1).testBit b = false := Bool.eq_false_iff.mpr hmbt
        have hmb0 : (lo - 1) / 2 ^ b % 2 = 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hmbf; omega
        have hmb : (lo - 1) % 2 ^ b = lo % 2 ^ (b + 1) - 1 := by
          have h1 := nat_mod_two_pow_succ_eq (lo - 1) b
          rw [hmb0, Nat.mul_zero, Nat.zero_add, hm_mod] at h1; exact h1.symm
        rw [ite_f hmbt, hcur _ (add_two_pow_lt_of_testBit_false hb (by omega) hmbf), bucketSum]
        by_cases hr : lo % 2 ^ (b + 1) ≤ b + 1
        · have hdiv1 : (lo - 1 + 2 ^ b) / 2 ^ b = 2 * (lo / 2 ^ (b + 1)) + 1 := by
            have hd := (Nat.div_add_mod ((lo - 1) / 2 ^ b) 2).symm
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, hmb0, Nat.add_zero, show (lo - 1) /
                2 ^ (b + 1) = lo / 2 ^ (b + 1) by rw [hm_eq,
                  Nat.mul_add_div (Nat.two_pow_pos (b + 1)), Nat.div_eq_of_lt hlt_rem,
                  Nat.add_zero]] at hd
            rw [Nat.add_div_right _ (Nat.two_pow_pos b), hd]
          rw [ite_t (by rw [Nat.add_mod_right, hmb]; omega), ite_t ⟨Nat.pos_of_ne_zero hzero, hr⟩,
            Nat.add_mod_right, hmb, hdiv1]
          refine Finset.sum_congr rfl fun lo' _ ↦ ?_
          have h1 := hm lo' (lo / 2 ^ (b + 1)) true
          simp only [Bool.toNat_true] at h1; simp only [h1, Bool.and_eq_true, beq_iff_eq, and_assoc]
        · rw [ite_f (by rw [Nat.add_mod_right, hmb]; omega), ite_f (fun h ↦ hr h.2)]
  rw [hev, hod, bucketSum]; by_cases hr1 : lo % 2 ^ (b + 1) ≤ b + 1
  · rw [ite_t hr1]; by_cases hzero : lo % 2 ^ (b + 1) = 0
    · simp only [hzero, Nat.zero_le, ↓reduceIte, lt_self_iff_false, false_and, Nat.add_zero]
      refine Finset.sum_congr rfl fun lo' _ ↦ ?_
      rw [hpc]; cases lo'.testBit b <;> simp
    · by_cases hleb : lo % 2 ^ (b + 1) ≤ b
      · rw [ite_t hleb, ite_t ⟨Nat.pos_of_ne_zero hzero, hr1⟩, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun lo' _ ↦ ?_; rw [hpc]
        cases lo'.testBit b <;> simp [show ∀ x, x + 1 = lo % 2 ^ (b + 1) ↔
          x = lo % 2 ^ (b + 1) - 1 from fun _ ↦ by omega]
      · rw [show lo % 2 ^ (b + 1) = b + 1 by omega, ite_f (by omega),
          ite_t ⟨Nat.succ_pos b, le_refl _⟩, Nat.zero_add, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun lo' _ ↦ ?_; rw [hpc]
        have hltb := popcountNat_lt_le (Nat.mod_lt lo' (Nat.two_pow_pos b))
        cases lo'.testBit b <;> simp [show popcountNat (lo' % 2 ^ b) ≠ b + 1 by omega]
  · rw [ite_f hr1, ite_f (fun h ↦ hr1 (Nat.le_succ_of_le h)), ite_f (fun h ↦ hr1 h.2)]

private theorem collapseSimdHist_aux (L W s : ℕ) (hW : 0 < W)
    (hsum : ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo < 2 ^ W) :
    ∀ n b cur : ℕ, b + n = L → cur < 2 ^ (W * 2 ^ L) →
      (∀ lo < 2 ^ L, slotGet W cur lo = bucketSum L W s b lo) →
      let res := collapseSimdHist W ((List.range n).map fun i ↦ makeBitClearSpec L W (b + i)) cur
      res < 2 ^ (W * 2 ^ L) ∧ ∀ lo < 2 ^ L, slotGet W res lo = bucketSum L W s (b + n) lo := by
  intro n; induction n with
  | zero => intro b cur _ hcur hsl; simp only [List.range_zero, List.map_nil,
      collapseSimdHist_nil, Nat.add_zero]; exact ⟨hcur, hsl⟩
  | succ n ih =>
    intro b cur hbn hcur hsl; have hbl : b < L := by omega
    rw [map_range_shift (makeBitClearSpec L W) b n]; dsimp only
    rw [collapseSimdHist_cons]; dsimp only
    set sp := makeBitClearSpec L W b; set evenP := cur &&& sp.2; set oddP := (cur - evenP) >>> sp.1
    rcases splitMask_spec hW hbl hcur with ⟨heven_lt, hodd_lt, heven_slot, hodd_slot⟩
    have hsh_lt : oddP <<< W < 2 ^ (W * 2 ^ L) := by
      have hposL := Nat.two_pow_pos L; have hexp := slot_expansion hodd_lt
      have hlast : slotGet W oddP (2 ^ L - 1) = 0 := by
        rw [hodd_slot (2 ^ L - 1) (by omega), Nat.testBit_two_pow_sub_one, decide_eq_true hbl]; rfl
      rw [show 2 ^ L = (2 ^ L - 1) + 1 by omega, Finset.sum_range_succ, hlast, Nat.zero_mul,
        Nat.add_zero] at hexp
      have hodd_pred : oddP < 2 ^ (W * (2 ^ L - 1)) := by
        calc oddP = ∑ lo ∈ Finset.range (2 ^ L - 1), slotGet W oddP lo * 2 ^ (W * lo) := hexp
          _ < 2 ^ (W * (2 ^ L - 1)) := sum_slot_lt fun lo _ ↦ slotGet_lt W oddP lo
      rw [Nat.shiftLeft_eq, show W * 2 ^ L = W * (2 ^ L - 1) + W by
        rw [← Nat.mul_add_one, show 2 ^ L - 1 + 1 = 2 ^ L by omega], Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hodd_pred (Nat.two_pow_pos W)
    have hsh_slot : ∀ lo < 2 ^ L, slotGet W (oddP <<< W) lo =
        if lo = 0 then 0 else slotGet W oddP (lo - 1) := fun lo _ ↦ by
      cases lo with
      | zero => simp [slotGet_def, Nat.shiftLeft_eq]
      | succ lo =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          slotGet_def, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos W)]
    have h_step (lo : ℕ) (hlo : lo < 2 ^ L) :
        slotGet W evenP lo + slotGet W (oddP <<< W) lo = bucketSum L W s (b + 1) lo :=
      collapse_step_eval hbl hlo (heven_slot lo hlo) hodd_slot (hsh_slot lo hlo) hsl
    rcases slotGet_add heven_lt hsh_lt (fun lo hlo ↦ by
      rw [h_step lo hlo, bucketSum]; split_ifs
      · exact lt_of_le_of_lt (Finset.sum_le_sum fun lo' _ ↦ by split_ifs <;> omega) hsum
      · exact Nat.two_pow_pos W) with ⟨hs'_lt, hs'_slot⟩
    have hres := ih (b + 1) (evenP + (oddP <<< W)) (by omega) hs'_lt fun lo hlo ↦ by
      rw [hs'_slot lo, h_step lo hlo]
    rwa [Nat.add_assoc, Nat.add_comm 1 n] at hres

/-- `collapseSimdHist` collapses `2 ^ L` SIMD slots of width `W` into `L + 1` popcount buckets
when the total mass fits in `2 ^ W`. -/
theorem collapseSimdHist_spec {L W s : ℕ} (hW : 0 < W)
    (hs : s < 2 ^ (W * 2 ^ L)) (hsum : ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo < 2 ^ W) :
    let c := collapseSimdHist W (getBitSpecs L W) s
    c < 2 ^ (W * (L + 1)) ∧ ∀ p, slotGet W c p = if p ≤ L then
        ∑ lo ∈ Finset.range (2 ^ L), if popcountNat lo == p then slotGet W s lo else 0
      else 0 := by
  rcases collapseSimdHist_aux L W s hW hsum L 0 s (by omega) hs fun lo hlo ↦ by
    simp only [bucketSum, Nat.pow_zero, Nat.mod_one, Nat.div_one, Nat.zero_le, ↓reduceIte,
      popcountNat_zero, beq_self_eq_true]; symm; rw [Finset.sum_eq_single lo]
    exacts [by simp, fun lo' _ hne ↦ by simp [hne], fun hn ↦ absurd (Finset.mem_range.mpr hlo) hn]
    with ⟨hc_lt, hc_slot⟩
  simp only [Nat.zero_add] at hc_lt hc_slot
  rw [getBitSpecs_eq_map]
  have hslot_all (p : ℕ) :
      slotGet W (collapseSimdHist W ((List.range L).map (makeBitClearSpec L W)) s) p =
      if p ≤ L then ∑ lo ∈ Finset.range (2 ^ L), if popcountNat lo == p then slotGet W s lo else 0
      else 0 := by
    by_cases hp : p < 2 ^ L
    · rw [hc_slot p hp, bucketSum, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp]; split_ifs
      · refine Finset.sum_congr rfl fun lo hlo ↦ ?_
        have hlo' := Finset.mem_range.mp hlo; simp [Nat.div_eq_of_lt hlo', Nat.mod_eq_of_lt hlo']
      · rfl
    · have hnotL : ¬ (p ≤ L) := by have : L < 2 ^ L := Nat.lt_two_pow_self; omega
      rw [slotGet_of_lt hc_lt (Nat.le_of_not_lt hp), ite_f hnotL]
  refine ⟨?_, hslot_all⟩; have hexp := slot_expansion hc_lt
  rw [← Finset.sum_subset (Finset.range_mono Nat.lt_two_pow_self) (fun p _ hpnot ↦ by
    have hp_not_le : ¬ (p ≤ L) := by simp only [Finset.mem_range, not_lt] at hpnot; omega
    rw [hslot_all p, ite_f hp_not_le, Nat.zero_mul])] at hexp
  exact hexp ▸ sum_slot_lt fun p _ ↦ slotGet_lt W _ p

private theorem addPackedBuckets_spec (W n packed : ℕ) :
    ∀ acc : List ℕ, n ≤ acc.length →
      let res := addPackedBuckets W ((1 <<< W) - 1) n packed acc
      res.length = acc.length ∧
      ∀ p < acc.length, res.getD p 0 =
        acc.getD p 0 + if p < n then slotGet W packed p else 0 := by
  induction n generalizing packed with
  | zero => intro acc _; simp [addPackedBuckets_zero]
  | succ n ih =>
    intro acc hlen; rw [addPackedBuckets_succ]; by_cases hp0 : packed = 0
    · simp [hp0, slotGet_def, Nat.zero_shiftRight]
    · cases acc with
      | nil => simp at hlen
      | cons h t =>
        have hv : packed &&& ((1 <<< W) - 1) = slotGet W packed 0 := by
          rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, slotGet_def, Nat.mul_zero,
            Nat.shiftRight_zero]
        have hrec := ih (packed >>> W) t (by simp only [List.length_cons] at hlen; omega)
        simp only [show (packed == 0) = false by simp [hp0], Bool.false_eq_true, ↓reduceIte]
        have hacc' : (if (packed &&& ((1 <<< W) - 1) == 0) then h :: t else
            (h :: t).set 0 ((h :: t).headD 0 + (packed &&& ((1 <<< W) - 1)))) =
            (h + slotGet W packed 0) :: t := by
          by_cases hv0 : packed &&& ((1 <<< W) - 1) = 0 <;> simp [hv0, hv, hv ▸ hv0]
        rw [hacc']; refine ⟨by simp [hrec.1], fun p hp ↦ ?_⟩; cases p with
        | zero => simp
        | succ p =>
          simp only [List.getD_cons_succ, hrec.2 p (by simp only [List.length_cons] at hp; omega),
            Nat.succ_lt_succ_iff]; congr 1; split_ifs
          · rw [← slotGet_shiftRight_slot W 1 packed p, Nat.mul_one]
          · rfl

private theorem mergeCollapsedAtOffset_aux (W L a : ℕ) :
    ∀ rest : List ℕ, ∀ off : ℕ, ∀ acc : List ℕ,
      acc.length = a → off + rest.length + L ≤ a →
      let res := mergeCollapsedAtOffset W ((1 <<< W) - 1) L off rest acc
      res.length = a ∧ ∀ p < a, res.getD p 0 = acc.getD p 0 +
        ∑ h ∈ Finset.range rest.length,
          if off + h ≤ p ∧ p ≤ off + h + L then
            slotGet W (rest.getD h 0) (p - (off + h)) else 0 := by
  intro rest; induction rest with
  | nil => intro off acc hacc _; simp [mergeCollapsedAtOffset_nil, hacc]
  | cons packed rest ih =>
    intro off acc hacc hb; rw [mergeCollapsedAtOffset_cons]
    have hb' : (off + 1) + rest.length + L ≤ a := by simp only [List.length_cons] at hb; omega
    by_cases hp0 : packed = 0
    · rw [ite_t (by simp [hp0])]; have hrec := ih (off + 1) acc hacc hb'
      refine ⟨hrec.1, fun p hp ↦ ?_⟩; rw [hrec.2 p hp, List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero, List.getD_cons_zero, hp0, slotGet_def, Nat.zero_shiftRight,
        Nat.zero_mod, ite_self, List.getD_cons_succ]; congr 1
      exact Finset.sum_congr rfl fun h _ ↦ by rw [show off + 1 + h = off + (h + 1) by omega]
    · rw [ite_f (by simp [hp0])]
      have htk : (acc.take off).length = off := by
        rw [List.length_take, hacc]; simp only [List.length_cons] at hb; omega
      have hadd := addPackedBuckets_spec W (L + 1) packed (acc.drop off)
        (by simp only [List.length_drop, hacc]; simp only [List.length_cons] at hb; omega)
      set acc' := acc.take off ++ addPackedBuckets W ((1 <<< W) - 1) (L + 1) packed (acc.drop off)
      have hrec := ih (off + 1) acc' (by
        simp only [acc', List.length_append, htk, hadd.1, List.length_drop, hacc]
        simp only [List.length_cons] at hb; omega) hb'
      refine ⟨hrec.1, fun p hp ↦ ?_⟩
      rw [hrec.2 p hp, show acc'.getD p 0 = acc.getD p 0 +
          if off ≤ p ∧ p ≤ off + L then slotGet W packed (p - off) else 0 by
        simp only [acc', List.getD_eq_getElem?_getD]; by_cases hpo : p < off
        · rw [List.getElem?_append_left (by rw [htk]; exact hpo), List.getElem?_take, ite_t hpo]
          simp [show ¬ (off ≤ p ∧ p ≤ off + L) by omega]
        · have hge : off ≤ p := Nat.le_of_not_lt hpo
          rw [List.getElem?_append_right (by rw [htk]; exact hge), htk]
          have hg := hadd.2 (p - off) (by rw [List.length_drop, hacc]; omega)
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at hg
          rw [Nat.add_sub_cancel' hge] at hg; rw [hg]; congr 1
          have hiff : p - off < L + 1 ↔ off ≤ p ∧ p ≤ off + L := by omega
          by_cases hlt : p - off < L + 1 <;> simp [hlt, hiff.mp, mt hiff.mpr],
        List.length_cons, Finset.sum_range_succ', Nat.add_assoc]; congr 1
      rw [Nat.add_comm]; congr 1; exact Finset.sum_congr rfl fun h _ ↦ by
        rw [show off + 1 + h = off + (h + 1) by omega, List.getD_cons_succ]

/-- `mergeCollapsedAtOffset` merges a list of collapsed popcount words into a length-`a`
histogram by shifting each element by its high-bit popcount offset `h`. -/
theorem mergeCollapsedAtOffset_spec {W K L a : ℕ} {collapsed : List ℕ}
    (ha : K + L + 1 = a) (hlen : collapsed.length ≤ K + 1) :
    (mergeCollapsedAtOffset W ((1 <<< W) - 1) L 0 collapsed (List.replicate a 0)).length = a ∧
    ∀ p < a,
      (mergeCollapsedAtOffset W ((1 <<< W) - 1) L 0 collapsed (List.replicate a 0)).getD p 0 =
        ∑ h ∈ Finset.range collapsed.length,
          if h ≤ p ∧ p ≤ h + L then slotGet W (collapsed.getD h 0) (p - h) else 0 := by
  have h := mergeCollapsedAtOffset_aux W L a collapsed 0 (List.replicate a 0)
    List.length_replicate (by omega)
  refine ⟨h.1, fun p hp ↦ ?_⟩; rw [h.2 p hp]; simp [List.getD_eq_getElem?_getD, hp]

/-! ### 4. Alternating Pascal row and histogram-to-coefficients -/

private theorem nextAltPascalRow_spec {p : ℕ} {row : List ℤ} (hlen : row.length = p + 1)
    (hrow : ∀ j, row.getD j 0 = (-1 : ℤ) ^ j * (p.choose j : ℤ)) :
    (nextAltPascalRow row).length = (p + 1) + 1 ∧
    ∀ j, (nextAltPascalRow row).getD j 0 = (-1 : ℤ) ^ j * ((p + 1).choose j : ℤ) := by
  have hsub : ∀ xs ys : List ℤ, xs.length = ys.length →
      (subIntLists xs ys).length = xs.length ∧
      ∀ j, (subIntLists xs ys).getD j 0 = xs.getD j 0 - ys.getD j 0 := by
    intro xs; induction xs with
    | nil => intro ys h; cases ys <;> simp_all [subIntLists_nil_left]
    | cons x xs ih =>
      intro ys h; cases ys with
      | nil => simp at h
      | cons y ys =>
        have hr := ih ys (by simpa using h)
        exact ⟨by simp [subIntLists_cons_cons, hr.1], fun j ↦ by
          cases j <;> [simp [subIntLists_cons_cons]; exact hr.2 _]⟩
  have h1 := hsub (row ++ [0]) (0 :: row) (by simp [hlen])
  refine ⟨by rw [nextAltPascalRow_def, h1.1]; simp [hlen], fun j ↦ ?_⟩
  rw [nextAltPascalRow_def, h1.2 j]; cases j with
  | zero =>
    rw [List.getD_cons_zero, sub_zero, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
      show row.getD 0 0 = 1 by simpa using hrow 0]; simp
  | succ j =>
    have happ : (row ++ [0]).getD (j + 1) 0 = row.getD (j + 1) 0 := by
      simp only [List.getD_eq_getElem?_getD]; by_cases hj : j + 1 < row.length
      · rw [List.getElem?_append_left hj]
      · have hj' := Nat.le_of_not_lt hj
        rw [List.getElem?_append_right hj', List.getElem?_eq_none hj']
        cases j + 1 - row.length <;> simp
    rw [happ, List.getD_cons_succ, hrow (j + 1), hrow j, Nat.choose_succ_succ]; push_cast; ring

private theorem addCoeffRow_spec (c : ℤ) : ∀ acc row : List ℤ,
    (addCoeffRow c acc row).length = acc.length ∧
    ∀ j, (addCoeffRow c acc row).getD j 0 =
      if j < acc.length then acc.getD j 0 + c * row.getD j 0 else 0
  | [], _ => by simp [addCoeffRow_nil_left]
  | x :: xs, [] => ⟨by simp [addCoeffRow_nil_right], fun j ↦ by
    simp only [addCoeffRow_nil_right, List.getD_nil, mul_zero, add_zero]; split_ifs with hj
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]; rfl⟩
  | x :: xs, r :: rs => by
    have hr := addCoeffRow_spec c xs rs; refine ⟨by simp [addCoeffRow_cons_cons, hr.1], fun j ↦ ?_⟩
    cases j <;> [simp [addCoeffRow_cons_cons]; exact by
      simp only [addCoeffRow_cons_cons, List.getD_cons_succ, List.length_cons,
        Nat.succ_lt_succ_iff]
      exact hr.2 _]

private theorem coeffsFromHistAux_gen (a : ℕ) : ∀ cs : List ℕ, ∀ p : ℕ, ∀ row acc : List ℤ,
    acc.length = a → row.length = p + 1 →
    (∀ j, row.getD j 0 = (-1 : ℤ) ^ j * (p.choose j : ℤ)) →
    ∀ j, (coeffsFromHistAux row acc cs).getD j 0 =
      if j < a then acc.getD j 0 + ∑ k ∈ Finset.range cs.length,
        (cs.getD k 0 : ℤ) * (-1 : ℤ) ^ j * ((p + k).choose j : ℤ) else 0 := by
  intro cs; induction cs with
  | nil =>
    intro p row acc hacc _ _ j
    simp only [coeffsFromHistAux_nil, List.length_nil, Finset.range_zero, Finset.sum_empty,
      add_zero]
    split_ifs with hj; · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hacc]; omega)]; rfl
  | cons c cs ih =>
    intro p row acc hacc hrl hrow j; rw [coeffsFromHistAux_cons]
    have hn := nextAltPascalRow_spec hrl hrow
    set acc' := if c == 0 then acc else addCoeffRow (c : ℤ) acc row
    rw [ih (p + 1) (nextAltPascalRow row) acc' (by
        by_cases hc0 : c = 0 <;> simp [acc', hc0, (addCoeffRow_spec (c : ℤ) acc row).1, hacc])
        hn.1 hn.2 j, show acc'.getD j 0 =
          if j < a then acc.getD j 0 + (c : ℤ) * (-1 : ℤ) ^ j * (p.choose j : ℤ) else 0 by
        by_cases hc0 : c = 0
        · simp only [acc', beq_iff_eq, hc0, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
          split_ifs with hj'; · rfl
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hacc]; omega)]; rfl
        · simp only [acc', show (c == 0) = false by simp [hc0], Bool.false_eq_true, ↓reduceIte,
            (addCoeffRow_spec (c : ℤ) acc row).2 j, hacc, hrow j]; split_ifs <;> simp [mul_assoc]]
    by_cases hj : j < a
    · simp only [hj, ↓reduceIte, List.length_cons, Finset.sum_range_succ', Nat.add_zero,
        List.getD_cons_zero, List.getD_cons_succ]
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [show p + 1 + k = p + (k + 1) by omega]]; ring
    · simp [hj]

/-- `coeffsFromHistAux` computes the alternating binomial transform of `hist`. -/
theorem coeffsFromHistAux_spec {a : ℕ} {hist : List ℕ} (hlen : hist.length = a) (j : ℕ) :
    (coeffsFromHistAux [1] (List.replicate a 0) hist).getD j 0 =
      if j < a then
        ∑ p ∈ Finset.range a, (hist.getD p 0 : ℤ) * (-1 : ℤ) ^ j * (p.choose j : ℤ)
      else 0 := by
  have h := coeffsFromHistAux_gen a hist 0 [1] (List.replicate a 0) List.length_replicate rfl
    (fun k ↦ by cases k <;> simp) j
  rw [h, hlen]; by_cases hj : j < a <;> simp [hj, List.getD_eq_getElem?_getD]

end

end Papers.arxiv_2311_06873
