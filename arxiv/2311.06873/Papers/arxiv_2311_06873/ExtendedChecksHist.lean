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
public import Papers.arxiv_2311_06873.ExtendedChecksSimd
import Mathlib.Tactic.Ring

/-!
# High-Bit Popcount Collection and Last-Prime Projection Helpers

Proofs of the bitwise/popcount lemmas, the `TotalMassBound` invariant, the high-bit popcount
projection (`collectByHiOnes_spec`), and the leaf-level helper specifications used by
`ExtendedChecksProj` to prove `applyLastPrimeTree_spec` and `histProjection_spec`.

All definitions and theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

private theorem ite_t {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem ite_f {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ### 1. Bitwise, popcount, and list-summation helpers -/

/-- Every slot of the zero SIMD word is `0`. -/
theorem slotGet_zero (W lo : ℕ) : slotGet W 0 lo = 0 := by
  rw [slotGet_def, Nat.zero_shiftRight, Nat.zero_mod]

/-- Popcount splits additively across a `2 ^ b` bit boundary when `r < 2 ^ b`. -/
theorem popcountNat_two_pow_mul_add (b q r : ℕ) (hr : r < 2 ^ b) :
    popcountNat (2 ^ b * q + r) = popcountNat q + popcountNat r := by
  induction b generalizing q r with
  | zero => simp only [pow_zero] at hr; simp [show r = 0 by omega]
  | succ b ih =>
    have hq : 2 ^ (b + 1) * q + r = 2 * (2 ^ b * q + r / 2) + r % 2 := by
      have : 2 ^ (b + 1) * q = 2 * (2 ^ b * q) := by rw [Nat.pow_succ]; ring
      omega
    rw [hq, popcountNat_eq (2 * _ + r % 2), Nat.mul_add_mod, Nat.mod_mod,
      Nat.mul_add_div (by decide), show r % 2 / 2 = 0 by omega, Nat.add_zero,
      ih q (r / 2) (by rw [Nat.pow_succ] at hr; omega), popcountNat_eq r]
    omega

/-- Any integer below `2 ^ b` has Hamming weight at most `b`. -/
theorem popcountNat_lt_le {x b : ℕ} (hx : x < 2 ^ b) : popcountNat x ≤ b := by
  induction b generalizing x with
  | zero => simp only [pow_zero] at hx; simp [show x = 0 by omega]
  | succ b ih =>
    rw [popcountNat_eq]
    have := ih (show x / 2 < 2 ^ b by rw [Nat.pow_succ] at hx; omega)
    omega

private theorem popcountNat_two_mul (x : ℕ) : popcountNat (2 * x) = popcountNat x := by
  simpa using popcountNat_two_pow_mul_add 1 x 0 (by decide)

private theorem popcountNat_two_mul_add_one (x : ℕ) :
    popcountNat (2 * x + 1) = popcountNat x + 1 := by
  have h1 : popcountNat 1 = 1 := by rw [popcountNat_eq 1]; simp
  simpa [h1] using popcountNat_two_pow_mul_add 1 x 1 (by decide)

private theorem ldiff_zero_right (x : ℕ) : Nat.ldiff x 0 = x :=
  Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.ldiff, Nat.testBit_bitwise (by decide), Nat.zero_testBit]; simp

/-- Bitwise difference preserves upper bounds of the form `2 ^ b`. -/
theorem ldiff_lt_two_pow {x y b : ℕ} (hx : x < 2 ^ b) : Nat.ldiff x y < 2 ^ b :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    rw [Nat.ldiff, Nat.testBit_bitwise (by decide),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))]
    rfl

private theorem and_lt_two_pow {x y b : ℕ} (hx : x < 2 ^ b) : x &&& y < 2 ^ b :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    rw [Nat.testBit_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))]
    rfl

private theorem popcountNat_ldiff_add_and (x y : ℕ) :
    popcountNat (Nat.ldiff x y) + popcountNat (x &&& y) = popcountNat x := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    rcases x with _ | x
    · have h0 : Nat.ldiff 0 y = 0 := Nat.eq_of_testBit_eq fun i ↦ by
        rw [Nat.ldiff, Nat.testBit_bitwise (by decide)]; simp
      simp [h0]
    · set x' := (x + 1) >>> 1
      set y' := y >>> 1
      set b1 := if (x + 1).testBit 0 && !y.testBit 0 then 1 else 0
      set b2 := if (x + 1).testBit 0 && y.testBit 0 then 1 else 0
      set b3 := if (x + 1).testBit 0 then 1 else 0
      have hb1 : b1 < 2 ^ 1 := by simp only [b1]; split_ifs <;> decide
      have hb2 : b2 < 2 ^ 1 := by simp only [b2]; split_ifs <;> decide
      have hb3 : b3 < 2 ^ 1 := by simp only [b3]; split_ifs <;> decide
      have hld : Nat.ldiff (x + 1) y = 2 ^ 1 * Nat.ldiff x' y' + b1 := by
        refine Nat.eq_of_testBit_eq fun i ↦ ?_
        rw [Nat.testBit_two_pow_mul_add _ hb1, Nat.ldiff, Nat.testBit_bitwise (by decide)]
        rcases i with _ | i
        · simp only [Nat.zero_lt_one, ↓reduceIte, b1]
          cases (x + 1).testBit 0 <;> cases y.testBit 0 <;> rfl
        · simp only [show ¬(i + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.testBit_bitwise (by decide)]
          simp only [x', y', Nat.testBit_shiftRight, Nat.add_comm 1 i]
      have hand : (x + 1) &&& y = 2 ^ 1 * (x' &&& y') + b2 := by
        refine Nat.eq_of_testBit_eq fun i ↦ ?_
        rw [Nat.testBit_two_pow_mul_add _ hb2, Nat.testBit_and]
        rcases i with _ | i
        · simp only [Nat.zero_lt_one, ↓reduceIte, b2]
          cases (x + 1).testBit 0 <;> cases y.testBit 0 <;> rfl
        · simp only [show ¬(i + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel,
            Nat.testBit_and, x', y', Nat.testBit_shiftRight, Nat.add_comm 1 i]
      have hx : x + 1 = 2 ^ 1 * x' + b3 := by
        refine Nat.eq_of_testBit_eq fun i ↦ ?_
        rw [Nat.testBit_two_pow_mul_add _ hb3]
        rcases i with _ | i
        · simp only [Nat.zero_lt_one, ↓reduceIte, b3]
          cases (x + 1).testBit 0 <;> rfl
        · simp only [show ¬(i + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel,
            x', Nat.testBit_shiftRight, Nat.add_comm 1 i]
      have hxlt : x' < x + 1 := by
        rw [show x' = (x + 1) / 2 from Nat.shiftRight_eq_div_pow _ 1]; omega
      have hrec := ih x' hxlt y'
      rw [hld, hand, hx,
        popcountNat_two_pow_mul_add 1 _ b1 hb1,
        popcountNat_two_pow_mul_add 1 _ b2 hb2,
        popcountNat_two_pow_mul_add 1 _ b3 hb3]
      have hb : popcountNat b1 + popcountNat b2 = popcountNat b3 := by
        have h1 : popcountNat 1 = 1 := by rw [popcountNat_eq 1]; simp
        simp only [b1, b2, b3]
        cases (x + 1).testBit 0 <;> cases y.testBit 0 <;> simp [h1]
      omega

private theorem popcountNat_ldiff_eq {fuel K hiMask hiCm : ℕ}
    (hK : K ≤ 4 * fuel) (hhi : hiMask < 2 ^ K) :
    (if (hiMask &&& hiCm) == 0 then popcountNat hiMask
      else popcountNat hiMask - popcountAux fuel (hiMask &&& hiCm)) =
      popcountNat (Nat.ldiff hiMask hiCm) := by
  have hlt : hiMask &&& hiCm < 2 ^ (4 * fuel) :=
    lt_of_lt_of_le (and_lt_two_pow hhi) (Nat.pow_le_pow_right (by decide) hK)
  have hsum := popcountNat_ldiff_add_and hiMask hiCm
  rw [popcountAux_eq hlt]
  split_ifs with h0
  · rw [beq_iff_eq.mp h0, popcountNat_zero] at hsum; omega
  · omega

/-- Splitting a sum over `Finset.range (2 * N)` into even and odd indices. -/
theorem sum_range_two_mul (N : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (2 * N), f i =
      (∑ i ∈ Finset.range N, f (2 * i)) + ∑ i ∈ Finset.range N, f (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    omega

/-- Any element of `l` is realized as `l.getD q 0` for some `q < l.length`. -/
theorem getD_of_mem {l : List ℕ} {c : ℕ} (hc : c ∈ l) :
    ∃ q < l.length, l.getD q 0 = c := by
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
  exact ⟨q, hq, by simp [List.getD_eq_getElem?_getD, hq]⟩

private theorem getD_eq_zero_of_le {l : List ℕ} {q : ℕ} (hq : l.length ≤ q) :
    l.getD q 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hq]

/-- Extending a range sum of `f (l.getD q 0)` beyond `l.length` does not change its value
when `f 0 = 0`. -/
theorem sum_range_eq_of_getD_zero {l : List ℕ} {M : ℕ} (hM : l.length ≤ M)
    (f : ℕ → ℕ) (hf0 : f 0 = 0) :
    ∑ q ∈ Finset.range M, f (l.getD q 0) = ∑ q ∈ Finset.range l.length, f (l.getD q 0) := by
  symm
  refine Finset.sum_subset (Finset.range_mono hM) fun q _ hq ↦ ?_
  simp only [Finset.mem_range, not_lt] at hq
  rw [getD_eq_zero_of_le hq, hf0]

/-! ### 2. `TotalMassBound` and `collectByHiOnes_spec` -/

private theorem trieMass_eq_sum {L W k : ℕ} {t : HTrie} (ht : TrieWF L W k t) :
    trieMass L W k t =
      ∑ hi ∈ Finset.range (2 ^ k), ∑ lo ∈ Finset.range (2 ^ L), trieGet W k t hi lo := by
  induction k generalizing t with
  | zero =>
    cases t with
    | empty => simp [trieMass_zero_empty, trieGet_empty]
    | leaf s => simp [trieMass_zero_leaf, trieGet_zero_leaf]
    | node z o => simp [TrieWF_zero_node] at ht
  | succ k ih =>
    cases t with
    | empty => simp [trieMass_succ_empty, trieGet_empty]
    | leaf s => simp [TrieWF_succ_leaf] at ht
    | node z o =>
      rw [TrieWF_succ_node] at ht
      rw [trieMass_succ_node, ih ht.1, ih ht.2, Nat.pow_succ, Nat.mul_comm,
        sum_range_two_mul (2 ^ k)]
      congr 1
      · refine Finset.sum_congr rfl fun hi _ ↦ Finset.sum_congr rfl fun lo _ ↦ ?_
        rw [trieGet_succ_node]; simp
      · refine Finset.sum_congr rfl fun hi _ ↦ Finset.sum_congr rfl fun lo _ ↦ ?_
        rw [trieGet_succ_node]; simp [show (2 * hi + 1) / 2 = hi by omega]

/-- Slot-width and total-mass invariant for a list of bit-packed SIMD words indexed by
high-bit popcount. -/
@[expose] def TotalMassBound (L W M : ℕ) (xs : List ℕ) : Prop :=
  (∀ q, xs.getD q 0 < 2 ^ (W * 2 ^ L)) ∧
  (∑ q ∈ Finset.range xs.length, ∑ lo ∈ Finset.range (2 ^ L), slotGet W (xs.getD q 0) lo ≤ M)

/-- The empty list satisfies `TotalMassBound` for every mass bound `M`. -/
theorem totalMassBound_nil (L W M : ℕ) : TotalMassBound L W M [] :=
  ⟨fun _ ↦ Nat.two_pow_pos _, by simp⟩

private theorem totalMassBound_mono {L W M₁ M₂ : ℕ} {xs : List ℕ} (hM : M₁ ≤ M₂)
    (h : TotalMassBound L W M₁ xs) : TotalMassBound L W M₂ xs :=
  ⟨h.1, le_trans h.2 hM⟩

/-- Each individual SIMD word in a `TotalMassBound` list has slot sum at most `M`. -/
theorem totalMassBound_slot_sum {L W M : ℕ} {xs : List ℕ}
    (h : TotalMassBound L W M xs) (q : ℕ) :
    ∑ lo ∈ Finset.range (2 ^ L), slotGet W (xs.getD q 0) lo ≤ M := by
  rcases h with ⟨_, hsum⟩
  by_cases hq : q < xs.length
  · exact le_trans (Finset.single_le_sum
      (f := fun i ↦ ∑ lo ∈ Finset.range (2 ^ L), slotGet W (xs.getD i 0) lo)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hq)) hsum
  · rw [getD_eq_zero_of_le (Nat.le_of_not_lt hq)]
    simp [slotGet_zero]

/-- Length of elementwise list addition `zipAddLists`. -/
theorem zipAddLists_length (xs ys : List ℕ) :
    (zipAddLists xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [zipAddLists_nil_left]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipAddLists_nil_right]
    | cons y ys => simp [zipAddLists_cons_cons, ih ys]

private theorem zipAddLists_getD (xs ys : List ℕ) (q : ℕ) :
    (zipAddLists xs ys).getD q 0 = xs.getD q 0 + ys.getD q 0 := by
  induction xs generalizing ys q with
  | nil => simp [zipAddLists_nil_left]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipAddLists_nil_right]
    | cons y ys =>
      cases q with
      | zero => simp [zipAddLists_cons_cons]
      | succ q =>
        rw [zipAddLists_cons_cons, List.getD_cons_succ, List.getD_cons_succ,
          List.getD_cons_succ, ih ys q]

/-- Adding two `TotalMassBound` lists via `zipAddLists` preserves `TotalMassBound` and adds
slots pointwise without overflow when `M₁ + M₂ < 2 ^ W`. -/
theorem totalMassBound_zipAddLists {L W M₁ M₂ : ℕ} {xs ys : List ℕ}
    (hx : TotalMassBound L W M₁ xs) (hy : TotalMassBound L W M₂ ys) (hW : M₁ + M₂ < 2 ^ W) :
    TotalMassBound L W (M₁ + M₂) (zipAddLists xs ys) ∧
    ∀ q lo, slotGet W ((zipAddLists xs ys).getD q 0) lo =
      slotGet W (xs.getD q 0) lo + slotGet W (ys.getD q 0) lo := by
  have hslot (q : ℕ) : (xs.getD q 0 + ys.getD q 0 < 2 ^ (W * 2 ^ L)) ∧
      ∀ lo, slotGet W (xs.getD q 0 + ys.getD q 0) lo =
        slotGet W (xs.getD q 0) lo + slotGet W (ys.getD q 0) lo := by
    refine slotGet_add (hx.1 q) (hy.1 q) fun lo hlo ↦ ?_
    have h1 : slotGet W (xs.getD q 0) lo ≤ M₁ := le_trans (Finset.single_le_sum
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)) (totalMassBound_slot_sum hx q)
    have h2 : slotGet W (ys.getD q 0) lo ≤ M₂ := le_trans (Finset.single_le_sum
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)) (totalMassBound_slot_sum hy q)
    omega
  refine ⟨⟨fun q ↦ ?_, ?_⟩, fun q lo ↦ ?_⟩
  · rw [zipAddLists_getD]; exact (hslot q).1
  · let N := (zipAddLists xs ys).length
    have hNx : xs.length ≤ N := by
      dsimp only [N]; rw [zipAddLists_length]; exact le_max_left _ _
    have hNy : ys.length ≤ N := by
      dsimp only [N]; rw [zipAddLists_length]; exact le_max_right _ _
    let f : ℕ → ℕ := fun x ↦ ∑ lo ∈ Finset.range (2 ^ L), slotGet W x lo
    have hf0 : f 0 = 0 := by simp [f, slotGet_zero]
    calc ∑ q ∈ Finset.range N, f ((zipAddLists xs ys).getD q 0)
      _ = ∑ q ∈ Finset.range N, (f (xs.getD q 0) + f (ys.getD q 0)) :=
        Finset.sum_congr rfl fun q _ ↦ by
          simp only [f, zipAddLists_getD, (hslot q).2, Finset.sum_add_distrib]
      _ = (∑ q ∈ Finset.range N, f (xs.getD q 0)) + (∑ q ∈ Finset.range N, f (ys.getD q 0)) :=
        Finset.sum_add_distrib
      _ = (∑ q ∈ Finset.range xs.length, f (xs.getD q 0)) +
          (∑ q ∈ Finset.range ys.length, f (ys.getD q 0)) := by
        rw [sum_range_eq_of_getD_zero hNx f hf0, sum_range_eq_of_getD_zero hNy f hf0]
      _ ≤ M₁ + M₂ := Nat.add_le_add hx.2 hy.2
  · rw [zipAddLists_getD, (hslot q).2]

private theorem collectByHiOnes_node_getD (z o : HTrie) (q : ℕ) :
    (collectByHiOnes (.node z o)).getD q 0 =
      (collectByHiOnes z).getD q 0 + (0 :: collectByHiOnes o).getD q 0 := by
  rw [collectByHiOnes_node]; dsimp only
  cases ho : collectByHiOnes o with
  | nil => cases q <;> simp
  | cons y ys => rw [zipAddLists_getD]

private theorem collectByHiOnes_node_length (z o : HTrie) :
    (collectByHiOnes (.node z o)).length ≤
      max (collectByHiOnes z).length ((collectByHiOnes o).length + 1) := by
  rw [collectByHiOnes_node]; dsimp only
  cases ho : collectByHiOnes o with
  | nil => simp
  | cons y ys => rw [zipAddLists_length]; simp

/-- Auxiliary inductive invariant for `collectByHiOnes`, bundling length, `TotalMassBound`,
and exact slot evaluation. -/
theorem collectByHiOnes_aux (L W k : ℕ) (t : HTrie)
    (ht : TrieWF L W k t) (hmass : trieMass L W k t < 2 ^ W) :
    let xs := collectByHiOnes t
    xs.length ≤ k + 1 ∧
    TotalMassBound L W (trieMass L W k t) xs ∧
    ∀ q lo, lo < 2 ^ L → slotGet W (xs.getD q 0) lo =
      ∑ hi ∈ Finset.range (2 ^ k), if popcountNat hi == q then trieGet W k t hi lo else 0 := by
  induction k generalizing t with
  | zero =>
    cases t with
    | empty =>
      refine ⟨by simp [collectByHiOnes_empty], totalMassBound_nil L W _, fun q lo _ ↦ ?_⟩
      simp [collectByHiOnes_empty, slotGet_zero, trieGet_empty]
    | leaf s =>
      rw [TrieWF_zero_leaf] at ht
      rw [trieMass_zero_leaf] at hmass ⊢
      refine ⟨by simp [collectByHiOnes_leaf], ⟨fun q ↦ ?_, ?_⟩, fun q lo _ ↦ ?_⟩
      · cases q with
        | zero => simpa [collectByHiOnes_leaf] using ht
        | succ q => simp [collectByHiOnes_leaf]
      · simp [collectByHiOnes_leaf]
      · simp only [collectByHiOnes_leaf, pow_zero, Finset.range_one, Finset.sum_singleton,
          popcountNat_zero, trieGet_zero_leaf]
        cases q with
        | zero => simp
        | succ q => simp [slotGet_zero]
    | node z o => simp [TrieWF_zero_node] at ht
  | succ k ih =>
    cases t with
    | empty =>
      refine ⟨by simp [collectByHiOnes_empty], totalMassBound_nil L W _, fun q lo _ ↦ ?_⟩
      simp [collectByHiOnes_empty, slotGet_zero, trieGet_empty]
    | leaf s => simp [TrieWF_succ_leaf] at ht
    | node z o =>
      rw [TrieWF_succ_node] at ht
      rw [trieMass_succ_node] at hmass ⊢
      rcases ih z ht.1 (by omega) with ⟨hlenz, hmbz, hgetz⟩
      rcases ih o ht.2 (by omega) with ⟨hleno, hmbo, hgeto⟩
      let zl := collectByHiOnes z
      let ol := collectByHiOnes o
      have hmb_ol : TotalMassBound L W (trieMass L W k o) (0 :: ol) := by
        refine ⟨fun q ↦ ?_, ?_⟩
        · cases q with
          | zero => simp
          | succ q => exact hmbo.1 q
        · rw [List.length_cons, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, slotGet_zero, Finset.sum_const_zero, Nat.add_zero,
            List.getD_cons_succ]
          exact hmbo.2
      have hmb_node : TotalMassBound L W (trieMass L W k z + trieMass L W k o)
          (collectByHiOnes (.node z o)) := by
        rw [collectByHiOnes_node]; dsimp only
        cases ho : collectByHiOnes o with
        | nil => exact totalMassBound_mono (Nat.le_add_right _ _) hmbz
        | cons y ys =>
          have hzip := (totalMassBound_zipAddLists hmbz hmb_ol hmass).1
          simpa [ol, ho] using hzip
      have hslot_node (q lo : ℕ) :
          slotGet W ((collectByHiOnes (.node z o)).getD q 0) lo =
            slotGet W (zl.getD q 0) lo + slotGet W ((0 :: ol).getD q 0) lo := by
        have hzip := (totalMassBound_zipAddLists hmbz hmb_ol hmass).2 q lo
        rw [collectByHiOnes_node_getD, ← zipAddLists_getD]
        exact hzip
      refine ⟨le_trans (collectByHiOnes_node_length z o) (max_le (by omega) (by omega)),
        hmb_node, fun q lo hlo ↦ ?_⟩
      rw [hslot_node q lo, hgetz q lo hlo, Nat.pow_succ, Nat.mul_comm,
        sum_range_two_mul (2 ^ k)]
      congr 1
      · refine Finset.sum_congr rfl fun hi' _ ↦ ?_
        rw [popcountNat_two_mul, trieGet_succ_node]; simp
      · cases q with
        | zero =>
          simp only [List.getD_cons_zero, slotGet_zero]
          symm
          refine Finset.sum_eq_zero fun hi' _ ↦ ?_
          rw [popcountNat_two_mul_add_one]; simp
        | succ q =>
          simp only [List.getD_cons_succ, ol]
          rw [hgeto q lo hlo]
          refine Finset.sum_congr rfl fun hi' _ ↦ ?_
          rw [popcountNat_two_mul_add_one, trieGet_succ_node]
          simp [show (2 * hi' + 1) / 2 = hi' by omega]

/-- `collectByHiOnes` groups leaf words of a well-formed `HTrie` by the Hamming weight of
their high-bit index without slot overflow when total trie mass is below `2 ^ W`. -/
theorem collectByHiOnes_spec {L W k : ℕ} {t : HTrie}
    (ht : TrieWF L W k t) (hmass : trieMass L W k t < 2 ^ W) :
    let xs := collectByHiOnes t
    xs.length ≤ k + 1 ∧
    (∀ c ∈ xs, c < 2 ^ (W * 2 ^ L)) ∧
    (∑ q ∈ Finset.range xs.length, ∑ lo ∈ Finset.range (2 ^ L),
      slotGet W (xs.getD q 0) lo = trieMass L W k t) ∧
    ∀ q lo, lo < 2 ^ L →
      slotGet W (xs.getD q 0) lo =
        ∑ hi ∈ Finset.range (2 ^ k),
          if popcountNat hi == q then trieGet W k t hi lo else 0 := by
  rcases collectByHiOnes_aux L W k t ht hmass with ⟨hlen, hmb, hget⟩
  let xs := collectByHiOnes t
  refine ⟨hlen, fun c hc ↦ ?_, ?_, hget⟩
  · obtain ⟨q, _, rfl⟩ := getD_of_mem hc
    exact hmb.1 q
  · rw [trieMass_eq_sum ht]
    calc ∑ q ∈ Finset.range xs.length, ∑ lo ∈ Finset.range (2 ^ L),
          slotGet W (xs.getD q 0) lo
      _ = ∑ q ∈ Finset.range xs.length, ∑ lo ∈ Finset.range (2 ^ L),
          ∑ hi ∈ Finset.range (2 ^ k),
            if popcountNat hi == q then trieGet W k t hi lo else 0 :=
        Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun lo hlo ↦
          hget q lo (Finset.mem_range.mp hlo)
      _ = ∑ hi ∈ Finset.range (2 ^ k), ∑ q ∈ Finset.range xs.length,
          if popcountNat hi == q then
            (∑ lo ∈ Finset.range (2 ^ L), trieGet W k t hi lo)
          else 0 := by
        simp_rw [Finset.sum_comm (s := Finset.range (2 ^ L)) (t := Finset.range (2 ^ k))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun hi _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp
      _ = ∑ hi ∈ Finset.range (2 ^ k), ∑ lo ∈ Finset.range (2 ^ L), trieGet W k t hi lo := by
        refine Finset.sum_congr rfl fun hi hhi ↦ ?_
        by_cases hq : popcountNat hi < xs.length
        · rw [Finset.sum_eq_single (popcountNat hi)]
          · simp
          · intro q _ hne; simp [Ne.symm hne]
          · intro hn; exact absurd (Finset.mem_range.mpr hq) hn
        · have hge : xs.length ≤ popcountNat hi := Nat.le_of_not_lt hq
          have hlhs : ∑ q ∈ Finset.range xs.length,
              (if popcountNat hi == q then
                ∑ lo ∈ Finset.range (2 ^ L), trieGet W k t hi lo else 0) = 0 :=
            Finset.sum_eq_zero fun q hq' ↦ by
              have hlt := Finset.mem_range.mp hq'
              simp [show popcountNat hi ≠ q by omega]
          have hrhs : ∑ lo ∈ Finset.range (2 ^ L), trieGet W k t hi lo = 0 := by
            refine Finset.sum_eq_zero fun lo hlo ↦ ?_
            have h0 := hget (popcountNat hi) lo (Finset.mem_range.mp hlo)
            rw [getD_eq_zero_of_le hge, slotGet_zero] at h0
            have hle := Finset.single_le_sum
              (f := fun hi' ↦ if popcountNat hi' == popcountNat hi then
                trieGet W k t hi' lo else 0)
              (fun _ _ ↦ Nat.zero_le _) hhi
            simp only [beq_self_eq_true, ↓reduceIte, ← h0] at hle
            omega
          rw [hlhs, hrhs]

/-! ### 3. List, group, and leaf-accumulation helpers for final-prime projection -/

/-- Length upper bound for `addAtIdx`. -/
theorem addAtIdx_length_le (idx v : ℕ) (acc : List ℕ) :
    (addAtIdx idx v acc).length ≤ max acc.length (idx + 1) := by
  by_cases hv : v = 0
  · subst hv; rw [addAtIdx_zero_val]; exact le_max_left _ _
  · induction idx generalizing acc with
    | zero =>
      cases acc with
      | nil => simp [addAtIdx_zero_nil, hv]
      | cons x xs => simp [addAtIdx_zero_cons, hv]
    | succ idx ih =>
      cases acc with
      | nil =>
        simp only [addAtIdx_succ_nil, beq_iff_eq, hv, ↓reduceIte, List.length_cons,
          List.length_nil, Nat.zero_max]
        have := ih []
        simp only [List.length_nil, Nat.zero_max] at this
        omega
      | cons x xs =>
        simp only [addAtIdx_succ_cons, beq_iff_eq, hv, ↓reduceIte, List.length_cons]
        have := ih xs
        omega

/-- Pointwise `getD` specification for `addAtIdx`. -/
theorem addAtIdx_getD (idx v : ℕ) (acc : List ℕ) (q : ℕ) :
    (addAtIdx idx v acc).getD q 0 = acc.getD q 0 + if q == idx then v else 0 := by
  by_cases hv : v = 0
  · subst hv; rw [addAtIdx_zero_val]; simp
  · induction idx generalizing acc q with
    | zero =>
      cases acc <;> cases q <;> simp [addAtIdx_zero_nil, addAtIdx_zero_cons, hv]
    | succ idx ih =>
      cases acc with
      | nil =>
        cases q with
        | zero => simp [addAtIdx_succ_nil, hv]
        | succ q =>
          rw [addAtIdx_succ_nil, ite_f (by simp [hv]), List.getD_cons_succ, ih [] q]
          simp
      | cons x xs =>
        cases q with
        | zero => simp [addAtIdx_succ_cons, hv]
        | succ q =>
          rw [addAtIdx_succ_cons, ite_f (by simp [hv]), List.getD_cons_succ,
            List.getD_cons_succ, ih xs q]
          simp

private theorem totalMassBound_addAtIdx {L W M idx w : ℕ} {xs : List ℕ}
    (hx : TotalMassBound L W M xs) (hw : w < 2 ^ (W * 2 ^ L))
    (hsum : M + (∑ lo ∈ Finset.range (2 ^ L), slotGet W w lo) < 2 ^ W) :
    TotalMassBound L W (M + ∑ lo ∈ Finset.range (2 ^ L), slotGet W w lo) (addAtIdx idx w xs) ∧
    ∀ q lo, slotGet W ((addAtIdx idx w xs).getD q 0) lo =
      slotGet W (xs.getD q 0) lo + if q == idx then slotGet W w lo else 0 := by
  let mw := ∑ lo ∈ Finset.range (2 ^ L), slotGet W w lo
  have hslot (q : ℕ) : (xs.getD q 0 + (if q == idx then w else 0) < 2 ^ (W * 2 ^ L)) ∧
      ∀ lo, slotGet W (xs.getD q 0 + (if q == idx then w else 0)) lo =
        slotGet W (xs.getD q 0) lo + if q == idx then slotGet W w lo else 0 := by
    by_cases hq : q = idx
    · subst hq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine slotGet_add (hx.1 q) hw fun lo hlo ↦ ?_
      have h1 : slotGet W (xs.getD q 0) lo ≤ M := le_trans (Finset.single_le_sum
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)) (totalMassBound_slot_sum hx q)
      have h2 : slotGet W w lo ≤ mw := Finset.single_le_sum
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)
      omega
    · simp only [show (q == idx) = false by simp [hq], Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
      exact ⟨hx.1 q, fun _ ↦ trivial⟩
  refine ⟨⟨fun q ↦ ?_, ?_⟩, fun q lo ↦ ?_⟩
  · rw [addAtIdx_getD]; exact (hslot q).1
  · let N := max xs.length (idx + 1)
    have hN1 : (addAtIdx idx w xs).length ≤ N := addAtIdx_length_le idx w xs
    have hN2 : xs.length ≤ N := le_max_left _ _
    let f : ℕ → ℕ := fun x ↦ ∑ lo ∈ Finset.range (2 ^ L), slotGet W x lo
    have hf0 : f 0 = 0 := by simp [f, slotGet_zero]
    rw [← sum_range_eq_of_getD_zero hN1 f hf0]
    calc ∑ q ∈ Finset.range N, f ((addAtIdx idx w xs).getD q 0)
      _ = ∑ q ∈ Finset.range N, (f (xs.getD q 0) + if q == idx then mw else 0) :=
        Finset.sum_congr rfl fun q _ ↦ by
          simp only [f, addAtIdx_getD, (hslot q).2, Finset.sum_add_distrib]
          congr 1
          split_ifs <;> simp [mw]
      _ = (∑ q ∈ Finset.range N, f (xs.getD q 0)) +
          (∑ q ∈ Finset.range N, if q == idx then mw else 0) :=
        Finset.sum_add_distrib
      _ = (∑ q ∈ Finset.range xs.length, f (xs.getD q 0)) + mw := by
        rw [sum_range_eq_of_getD_zero hN2 f hf0]
        congr 1
        rw [Finset.sum_eq_single idx]
        · simp
        · intro q _ hne; simp [hne]
        · intro hn; exact absurd (Finset.mem_range.mpr (by omega : idx < N)) hn
      _ ≤ M + mw := Nat.add_le_add_right hx.2 mw
  · rw [addAtIdx_getD, (hslot q).2]

/-- Length preservation for `scaleListNat`. -/
theorem scaleListNat_length (s : ℕ) (cs : List ℕ) :
    (scaleListNat s cs).length = cs.length := by
  induction cs with
  | nil => rw [scaleListNat_nil]
  | cons c cs ih => rw [scaleListNat_cons, List.length_cons, List.length_cons, ih]

/-- Pointwise `getD` specification for `scaleListNat`. -/
theorem scaleListNat_getD (s : ℕ) (cs : List ℕ) (q : ℕ) :
    (scaleListNat s cs).getD q 0 = cs.getD q 0 * s := by
  induction cs generalizing q with
  | nil => simp [scaleListNat_nil]
  | cons c cs ih =>
    have hmul : (if c == 0 then 0 else if c == 1 then s else c * s) = c * s := by
      by_cases h0 : c = 0
      · simp [h0]
      · by_cases h1 : c = 1 <;> simp [h0, h1]
    cases q with
    | zero =>
      rw [scaleListNat_cons, List.getD_cons_zero, List.getD_cons_zero]
      exact hmul
    | succ q =>
      rw [scaleListNat_cons, List.getD_cons_succ, List.getD_cons_succ, ih q]

/-- Clearing SIMD bits on the zero word yields `0`. -/
theorem clearSimdBits_zero (bitSpecs : List (ℕ × ℕ)) :
    clearSimdBits 0 bitSpecs = 0 := by
  induction bitSpecs with
  | nil => rw [clearSimdBits_nil]
  | cons sp rest ih =>
    rw [clearSimdBits_cons]
    simpa using ih

/-- Exact sum formula for `evalLeafGroups`. -/
theorem evalLeafGroups_eq (s : ℕ) (groups : List (ℕ × List (ℕ × ℕ))) (acc : ℕ) :
    evalLeafGroups s groups acc =
      acc + (groups.map fun g ↦ g.1 * clearSimdBits s g.2).sum := by
  induction groups generalizing acc with
  | nil => simp [evalLeafGroups_nil]
  | cons g rest ih =>
    rcases g with ⟨mult, bitSpecs⟩
    rw [evalLeafGroups_cons]; dsimp only
    rw [ih]
    have hm : (if mult == 1 then clearSimdBits s bitSpecs else mult * clearSimdBits s bitSpecs) =
        mult * clearSimdBits s bitSpecs := by
      by_cases h1 : (mult == 1) = true
      · rw [ite_t h1, beq_iff_eq.mp h1, Nat.one_mul]
      · rw [ite_f h1]
    have ha : (if acc == 0 then
          (if mult == 1 then clearSimdBits s bitSpecs else mult * clearSimdBits s bitSpecs)
        else acc +
          (if mult == 1 then clearSimdBits s bitSpecs else mult * clearSimdBits s bitSpecs)) =
        acc + mult * clearSimdBits s bitSpecs := by
      rw [hm]
      by_cases h0 : (acc == 0) = true
      · rw [ite_t h0, beq_iff_eq.mp h0, Nat.zero_add]
      · rw [ite_f h0]
    rw [ha]
    simp only [List.map_cons, List.sum_cons]
    ring

private theorem insertLoGroup_inv (f : ℕ → List (ℕ × ℕ)) (cm : ℕ)
    (acc : List (ℕ × ℕ × List (ℕ × ℕ))) (hacc : ∀ x ∈ acc, x.2.2 = f x.1) :
    ∀ x ∈ insertLoGroup cm (f cm) acc, x.2.2 = f x.1 := by
  induction acc with
  | nil =>
    intro x hx
    rw [insertLoGroup_nil, List.mem_singleton] at hx
    subst hx; rfl
  | cons y rest ih =>
    rcases y with ⟨cm', mult, sp'⟩
    intro x hx
    rw [insertLoGroup_cons] at hx
    by_cases hcm : (cm == cm') = true
    · obtain rfl := beq_iff_eq.mp hcm
      rw [ite_t hcm, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hacc (cm, mult, sp') (by simp)
      · exact hacc _ (by simp [hx])
    · rw [ite_f hcm, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hacc _ (by simp)
      · exact ih (fun z hz ↦ hacc _ (by simp [hz])) x hx

private theorem insertLoGroup_sum (s : ℕ) (f : ℕ → List (ℕ × ℕ)) (cm : ℕ)
    (acc : List (ℕ × ℕ × List (ℕ × ℕ))) (hacc : ∀ x ∈ acc, x.2.2 = f x.1) :
    ((insertLoGroup cm (f cm) acc).map fun x ↦ x.2.1 * clearSimdBits s x.2.2).sum =
      clearSimdBits s (f cm) + (acc.map fun x ↦ x.2.1 * clearSimdBits s x.2.2).sum := by
  induction acc with
  | nil => simp [insertLoGroup_nil]
  | cons y rest ih =>
    rcases y with ⟨cm', mult, sp'⟩
    rw [insertLoGroup_cons]
    by_cases hcm : (cm == cm') = true
    · obtain rfl := beq_iff_eq.mp hcm
      have hsp : sp' = f cm := hacc (cm, mult, sp') (by simp)
      rw [ite_t hcm]
      simp only [List.map_cons, List.sum_cons, hsp]
      ring
    · rw [ite_f hcm]
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun z hz ↦ hacc _ (by simp [hz]))]
      ring

/-- Grouping duplicate low-mask specifications via `groupLoCmsAux` preserves the weighted sum
of `clearSimdBits`. -/
theorem groupLoCmsAux_sum (s : ℕ) (f : ℕ → List (ℕ × ℕ)) (raw : List ℕ)
    (acc : List (ℕ × ℕ × List (ℕ × ℕ))) (hacc : ∀ x ∈ acc, x.2.2 = f x.1) :
    ((groupLoCmsAux (raw.map fun cm ↦ (cm, f cm)) acc).map
      fun g ↦ g.1 * clearSimdBits s g.2).sum =
    (acc.map fun x ↦ x.2.1 * clearSimdBits s x.2.2).sum +
      (raw.map fun cm ↦ clearSimdBits s (f cm)).sum := by
  induction raw generalizing acc with
  | nil =>
    simp only [List.map_nil, groupLoCmsAux_nil, List.map_map, Function.comp_def,
      List.sum_nil, Nat.add_zero]
  | cons cm rest ih =>
    simp only [List.map_cons, groupLoCmsAux_cons, List.sum_cons]
    rw [ih (insertLoGroup cm (f cm) acc) (insertLoGroup_inv f cm acc hacc),
      insertLoGroup_sum s f cm acc hacc]
    ring

private theorem insertLoGroup_ne_nil (cm : ℕ) (sp : List (ℕ × ℕ))
    (acc : List (ℕ × ℕ × List (ℕ × ℕ))) :
    insertLoGroup cm sp acc ≠ [] := by
  cases acc with
  | nil => simp [insertLoGroup_nil]
  | cons y rest =>
    rcases y with ⟨cm', mult, sp'⟩
    rw [insertLoGroup_cons]
    split_ifs <;> simp

/-- `groupLoCmsAux` returns a nonempty list whenever its input list is nonempty. -/
theorem groupLoCmsAux_ne_nil_of_cons (hd : ℕ × List (ℕ × ℕ))
    (tl : List (ℕ × List (ℕ × ℕ))) (acc : List (ℕ × ℕ × List (ℕ × ℕ))) :
    groupLoCmsAux (hd :: tl) acc ≠ [] := by
  rw [groupLoCmsAux_cons]
  have hne : insertLoGroup hd.1 hd.2 acc ≠ [] := insertLoGroup_ne_nil hd.1 hd.2 acc
  induction tl generalizing acc hd with
  | nil =>
    rw [groupLoCmsAux_nil]
    intro hmap
    exact hne (List.map_eq_nil_iff.mp hmap)
  | cons hd2 tl2 ih =>
    rw [groupLoCmsAux_cons]
    exact ih hd2 (insertLoGroup hd.1 hd.2 acc) (insertLoGroup_ne_nil _ _ _)

/-- Summing a list of SIMD words whose total slot mass is below `2 ^ W` commutes with `slotGet`. -/
theorem slotGet_list_sum {L W : ℕ} (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x < 2 ^ (W * 2 ^ L))
    (hsum : (xs.map fun x ↦ ∑ lo ∈ Finset.range (2 ^ L), slotGet W x lo).sum < 2 ^ W) :
    xs.sum < 2 ^ (W * 2 ^ L) ∧
    ∀ lo, slotGet W xs.sum lo = (xs.map fun x ↦ slotGet W x lo).sum := by
  induction xs with
  | nil =>
    refine ⟨Nat.two_pow_pos _, fun lo ↦ ?_⟩
    simp [slotGet_zero]
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons] at hxs hsum ⊢
    rcases ih hxs.2 (by omega) with ⟨hsum_lt, hslot⟩
    obtain ⟨hlt, hadd⟩ := slotGet_add hxs.1 hsum_lt fun lo hlo ↦ by
      have h1 : slotGet W x lo ≤ ∑ lo' ∈ Finset.range (2 ^ L), slotGet W x lo' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)
      have h2 : slotGet W xs.sum lo ≤
          (xs.map fun y ↦ ∑ lo' ∈ Finset.range (2 ^ L), slotGet W y lo').sum := by
        rw [hslot lo]
        exact List.sum_le_sum fun y _ ↦
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)
      omega
    exact ⟨hlt, fun lo ↦ by rw [hadd lo, hslot lo]⟩

/-- Specification of `countHiTargets` for high-only clearing masks. -/
theorem countHiTargets_spec {fuel K hiMask hiOnes : ℕ}
    (hK : K ≤ 4 * fuel) (hhi : hiMask < 2 ^ K) (hones : hiOnes = popcountNat hiMask)
    (hiList acc : List ℕ) :
    let res := countHiTargets fuel hiMask hiOnes hiList acc
    res.length ≤ max acc.length (hiOnes + 1) ∧
    (∀ q, res.getD q 0 = acc.getD q 0 +
      (hiList.map fun hiCm ↦
        if popcountNat (Nat.ldiff hiMask hiCm) == q then 1 else 0).sum) ∧
    (∑ q ∈ Finset.range res.length, res.getD q 0 =
      (∑ q ∈ Finset.range acc.length, acc.getD q 0) + hiList.length) := by
  induction hiList generalizing acc with
  | nil =>
    refine ⟨le_max_left _ _, fun _ ↦ by simp [countHiTargets_nil], by simp [countHiTargets_nil]⟩
  | cons hiCm rest ih =>
    rw [countHiTargets_cons]; dsimp only
    have hpop : (if (hiMask &&& hiCm) == 0 then hiOnes
        else hiOnes - popcountAux fuel (hiMask &&& hiCm)) =
        popcountNat (Nat.ldiff hiMask hiCm) := by
      rw [hones]; exact popcountNat_ldiff_eq hK hhi
    let tgt := if (hiMask &&& hiCm) == 0 then hiOnes
      else hiOnes - popcountAux fuel (hiMask &&& hiCm)
    have htgt_le : tgt ≤ hiOnes := by
      have : tgt = popcountNat (Nat.ldiff hiMask hiCm) := hpop
      have := popcountNat_ldiff_add_and hiMask hiCm
      omega
    let acc' := addAtIdx tgt 1 acc
    rcases ih acc' with ⟨hlen', hget', hsum'⟩
    have hacc'_len : acc'.length ≤ max acc.length (hiOnes + 1) :=
      le_trans (addAtIdx_length_le tgt 1 acc) (max_le_max_left _ (by omega))
    have hacc'_sum : ∑ q ∈ Finset.range acc'.length, acc'.getD q 0 =
        (∑ q ∈ Finset.range acc.length, acc.getD q 0) + 1 := by
      let N := max acc.length (tgt + 1)
      have hN1 : acc'.length ≤ N := addAtIdx_length_le tgt 1 acc
      have hN2 : acc.length ≤ N := le_max_left _ _
      rw [← sum_range_eq_of_getD_zero hN1 (fun x ↦ x) rfl]
      calc ∑ q ∈ Finset.range N, acc'.getD q 0
        _ = ∑ q ∈ Finset.range N, (acc.getD q 0 + if q == tgt then 1 else 0) :=
          Finset.sum_congr rfl fun q _ ↦ addAtIdx_getD tgt 1 acc q
        _ = (∑ q ∈ Finset.range N, acc.getD q 0) +
            (∑ q ∈ Finset.range N, if q == tgt then 1 else 0) :=
          Finset.sum_add_distrib
        _ = (∑ q ∈ Finset.range acc.length, acc.getD q 0) + 1 := by
          rw [sum_range_eq_of_getD_zero hN2 (fun x ↦ x) rfl]
          congr 1
          rw [Finset.sum_eq_single tgt]
          · simp
          · intro q _ hne; simp [hne]
          · intro hn; exact absurd (Finset.mem_range.mpr (by omega : tgt < N)) hn
    refine ⟨le_trans hlen' (max_le hacc'_len (le_max_right _ _)), fun q ↦ ?_, ?_⟩
    · rw [hget' q, addAtIdx_getD tgt 1 acc q,
        show tgt = popcountNat (Nat.ldiff hiMask hiCm) from hpop]
      simp only [List.map_cons, List.sum_cons]
      have hbeq : (q == popcountNat (Nat.ldiff hiMask hiCm)) =
          (popcountNat (Nat.ldiff hiMask hiCm) == q) := by
        by_cases h : q = popcountNat (Nat.ldiff hiMask hiCm) <;> simp [h, eq_comm]
      rw [hbeq]; omega
    · rw [hsum', hacc'_sum, List.length_cons]; omega

/-- Specification of `addBothLeaves` for split masks clearing both high and low bits. -/
theorem addBothLeaves_spec {L W fuel K s hiMask hiOnes M : ℕ}
    (hW : 0 < W) (hs : s < 2 ^ (W * 2 ^ L)) (hK : K ≤ 4 * fuel)
    (hhi : hiMask < 2 ^ K) (hones : hiOnes = popcountNat hiMask)
    (bothList : List (ℕ × List (ℕ × ℕ)))
    (hboth : ∀ p ∈ bothList, ∃ cm < 2 ^ L, p.2 = extractBitSpecsAux (getBitSpecs L W) cm)
    (acc : List ℕ) (hacc : TotalMassBound L W M acc)
    (hmass : M + bothList.length * (∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo) < 2 ^ W) :
    let res := addBothLeaves fuel s hiMask hiOnes bothList acc
    res.length ≤ max acc.length (hiOnes + 1) ∧
    TotalMassBound L W
      (M + bothList.length * (∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo)) res ∧
    ∀ q lo, lo < 2 ^ L →
      slotGet W (res.getD q 0) lo =
        slotGet W (acc.getD q 0) lo +
          (bothList.map fun p ↦
            if popcountNat (Nat.ldiff hiMask p.1) == q then
              slotGet W (clearSimdBits s p.2) lo
            else 0).sum := by
  let ms := ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo
  induction bothList generalizing acc M with
  | nil =>
    refine ⟨le_max_left _ _, by simpa [addBothLeaves_nil] using hacc,
      fun _ _ _ ↦ by simp [addBothLeaves_nil]⟩
  | cons p rest ih =>
    rcases p with ⟨hiCm, bitSpecs⟩
    rw [addBothLeaves_cons]; dsimp only
    simp only [List.mem_cons, forall_eq_or_imp, List.length_cons] at hboth hmass
    obtain ⟨cm, hcm, rfl⟩ := hboth.1
    change M + (rest.length + 1) * ms < 2 ^ W at hmass
    have hms_le_prod : ms ≤ (rest.length + 1) * ms := Nat.le_mul_of_pos_left ms (by omega)
    have hms_lt : ms < 2 ^ W := by omega
    rcases clearSimdBits_extractBitSpecsAux hW hs hms_lt hcm with ⟨hw_lt, hw_sum, _⟩
    have hpop : (if (hiMask &&& hiCm) == 0 then hiOnes
        else hiOnes - popcountAux fuel (hiMask &&& hiCm)) =
        popcountNat (Nat.ldiff hiMask hiCm) := by
      rw [hones]; exact popcountNat_ldiff_eq hK hhi
    let tgt := if (hiMask &&& hiCm) == 0 then hiOnes
      else hiOnes - popcountAux fuel (hiMask &&& hiCm)
    have htgt_le : tgt ≤ hiOnes := by
      have : tgt = popcountNat (Nat.ldiff hiMask hiCm) := hpop
      have := popcountNat_ldiff_add_and hiMask hiCm
      omega
    let w := clearSimdBits s (extractBitSpecsAux (getBitSpecs L W) cm)
    have hstep_mass : M + (∑ lo ∈ Finset.range (2 ^ L), slotGet W w lo) < 2 ^ W := by
      change M + (∑ lo ∈ Finset.range (2 ^ L),
        slotGet W (clearSimdBits s (extractBitSpecsAux (getBitSpecs L W) cm)) lo) < 2 ^ W
      rw [hw_sum]
      change M + ms < 2 ^ W
      omega
    rcases totalMassBound_addAtIdx (idx := tgt) hacc hw_lt hstep_mass with ⟨hacc', hslot'⟩
    rw [show ∑ lo ∈ Finset.range (2 ^ L), slotGet W w lo = ms from hw_sum] at hacc'
    have hmass' : (M + ms) + rest.length * ms < 2 ^ W := by
      rw [show (M + ms) + rest.length * ms = M + (rest.length + 1) * ms by ring]
      exact hmass
    rcases ih hboth.2 (addAtIdx tgt w acc) hacc' hmass' with ⟨hlen'', hmb'', hget''⟩
    have hlen_step : (addAtIdx tgt w acc).length ≤ max acc.length (hiOnes + 1) :=
      le_trans (addAtIdx_length_le tgt w acc) (max_le_max_left _ (by omega))
    refine ⟨le_trans hlen'' (max_le hlen_step (le_max_right _ _)), ?_, fun q lo hlo ↦ ?_⟩
    · rw [show (M + ms) + rest.length * ms = M + (rest.length + 1) * ms by ring] at hmb''
      exact hmb''
    · rw [hget'' q lo hlo, hslot' q lo, show tgt = popcountNat (Nat.ldiff hiMask hiCm) from hpop]
      simp only [List.map_cons, List.sum_cons]
      have hbeq : (q == popcountNat (Nat.ldiff hiMask hiCm)) =
          (popcountNat (Nat.ldiff hiMask hiCm) == q) := by
        by_cases h : q = popcountNat (Nat.ldiff hiMask hiCm) <;> simp [h, eq_comm]
      rw [hbeq]; omega

/-- Partitioning a list of split mask pairs into zero, high-only, low-only, and both-nonzero
parts preserves mapped sums. -/
theorem filter_four_way (splits : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    ((splits.filter fun p ↦ p.1 == 0 && p.2 == 0).map f).sum +
    ((splits.filter fun p ↦ p.1 != 0 && p.2 == 0).map f).sum +
    ((splits.filter fun p ↦ p.1 == 0 && p.2 != 0).map f).sum +
    ((splits.filter fun p ↦ p.1 != 0 && p.2 != 0).map f).sum =
      (splits.map f).sum := by
  induction splits with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [ha, hb]; omega
    · have hb0 : (b == 0) = false := beq_false_of_ne hb
      simp [ha, hb, hb0]; omega
    · have ha0 : (a == 0) = false := beq_false_of_ne ha
      simp [ha, hb, ha0]; omega
    · have ha0 : (a == 0) = false := beq_false_of_ne ha
      have hb0 : (b == 0) = false := beq_false_of_ne hb
      simp [ha, hb, ha0, hb0]; omega

/-- `zeroCnt` field of `buildLastPrimePlan`. -/
theorem buildLastPrimePlan_zeroCnt (specs splits : List (ℕ × ℕ)) :
    (buildLastPrimePlan specs splits).zeroCnt =
      (splits.filter fun p ↦ p.1 == 0 && p.2 == 0).length := by
  rw [buildLastPrimePlan_def]

/-- `hiOnly` field of `buildLastPrimePlan`. -/
theorem buildLastPrimePlan_hiOnly (specs splits : List (ℕ × ℕ)) :
    (buildLastPrimePlan specs splits).hiOnly =
      (splits.filter fun p ↦ p.1 != 0 && p.2 == 0).map Prod.fst := by
  rw [buildLastPrimePlan_def]

/-- `loOnly` field of `buildLastPrimePlan`. -/
theorem buildLastPrimePlan_loOnly (specs splits : List (ℕ × ℕ)) :
    (buildLastPrimePlan specs splits).loOnly =
      groupLoCmsAux ((splits.filter fun p ↦ p.1 == 0 && p.2 != 0).map
        fun p ↦ (p.2, extractBitSpecsAux specs p.2)) [] := by
  rw [buildLastPrimePlan_def]

/-- `both` field of `buildLastPrimePlan`. -/
theorem buildLastPrimePlan_both (specs splits : List (ℕ × ℕ)) :
    (buildLastPrimePlan specs splits).both =
      (splits.filter fun p ↦ p.1 != 0 && p.2 != 0).map
        fun p ↦ (p.1, extractBitSpecsAux specs p.2) := by
  rw [buildLastPrimePlan_def]

end

end Papers.arxiv_2311_06873
