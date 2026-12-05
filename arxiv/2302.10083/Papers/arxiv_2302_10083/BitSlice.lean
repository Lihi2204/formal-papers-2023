module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Udovenko, "DenseQMC: an efficient
   bit-slice implementation of the Quine-McCluskey algorithm", arXiv:2302.10083,
   https://arxiv.org/abs/2302.10083. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10083.DimTransforms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Sliced Two-Layer Representation and Algorithm 4 (Section 4.2)

Formalizes the bit-slicing mathematics of Section 4.2 (,
`main.tex:752-902`) and the bottom-layer fusion observation of Section 6 (`main.tex:936`) of
`arXiv:2302.10083`:

* **Example 3** (`main.tex:773-775`): block packing sizes (`3^3 = 27 ≤ 32`, `3^5 = 243 ≤ 256`).
* **Notation 2** (`main.tex:777-783`): two-layer representation splitting `Σ^n` into
  `3^(n - h)` blocks of `3^h` bits via `concatMinterm`.
* **Notation 3** (`main.tex:819-824`):
  - Public counterexample `notation3_literal_bounds_counterexample` to the literal summation
    limits `b ∈ [0, 3^h - i]`, `c ∈ [0, 3^{i-1}]`.
  - Repaired `bottomMask h i` with exact bit predicate `testBit_bottomMask` and the closed-form
    Word-RAM identity `bottomMask_eq_div_mul`:
    `μ_i = ((2^(3^h) - 1) / (2^(3^i) - 1)) * (2^(3^(i-1)) - 1)`.
* **Algorithm 4** (, `main.tex:837-902`): word-level `wordMerge`,
  `wordReduce`, `topLayerStep`, `bottomLayerStep`, full `bitsliceDenseQMC`, and proof
  `bitsliceDenseQMC_correct` that Algorithm 4 computes all prime implicants of `f`.
* **Section 6 fusion** (`main.tex:936`): `bitsliceDenseQMC_fused_correct`.

## Main definitions

* `concatMinterm`, `splitTop`, `splitBottom`: bijection between `Minterm n` and
  `Minterm (n - h) × Minterm h`.
* `bottomMaskLiteral`, `bottomMask`: literal and repaired masks `μ_i` (Notation 3).
* `wordMerge`, `wordReduce`, `bottomLayerStep`, `topLayerStep`, `bitsliceDenseQMC`: Algorithm 4.

## Main results

* `example_block_sizes`: Example 3 (`main.tex:773-775`).
* `notation3_literal_bounds_counterexample`: counterexample to literal Notation 3 bounds.
* `testBit_bottomMask`, `bottomMask_eq_div_mul`: bit characterization and closed-form formula.
* `testBit_bottomLayerStep_merge`, `testBit_bottomLayerStep_reduce`: bit-level equivalence of
  shift-mask bottom steps with single-coordinate `Merge`/`Reduce`.
* `bitsliceDenseQMC_correct`: full correctness of Algorithm 4.
* `bitsliceDenseQMC_fused_correct`: correctness of Section 6 bottom-layer fusion.
-/

public section

namespace Papers.arxiv_2302_10083

open Cslib.Circuits

/-! ### Example 3 (`main.tex:773-775`) -/

/-- Example 3 (`main.tex:773-775`): 32-bit blocks fit `h = 3` (`3^3 = 27 ≤ 32`), 128-bit blocks
fit `h = 4` (`3^4 = 81 ≤ 128 < 3^5`), and 256-bit blocks fit `h = 5` (`3^5 = 243 ≤ 256`). -/
theorem example_block_sizes :
    3 ^ 3 = 27 ∧ 27 ≤ 32 ∧ 32 < 3 ^ 4 ∧
    3 ^ 4 = 81 ∧ 81 ≤ 128 ∧ 128 < 3 ^ 5 ∧
    3 ^ 5 = 243 ∧ 243 ≤ 256 ∧ 256 < 3 ^ 6 := by
  decide

/-! ### Notation 2 (`main.tex:777-783`): Concatenation and two-layer state -/

/-- Concatenate `a ∈ Σ^(n - h)` and `b ∈ Σ^h` into `a || b ∈ Σ^n` (Notation 2,
`main.tex:782`). -/
@[expose]
def concatMinterm {n h : ℕ} (hh : h ≤ n) (a : Minterm (n - h)) (b : Minterm h) : Minterm n :=
  fun k ↦
    if hk : k.val < n - h then a ⟨k.val, hk⟩
    else b ⟨k.val - (n - h), by omega⟩

/-- Evaluating `concatMinterm` at a coordinate in the top layer. -/
theorem concatMinterm_apply_lt {n h : ℕ} (hh : h ≤ n) (a : Minterm (n - h)) (b : Minterm h)
    {k : Fin n} (hk : k.val < n - h) :
    concatMinterm hh a b k = a ⟨k.val, hk⟩ := by
  simp [concatMinterm, hk]

/-- Evaluating `concatMinterm` at a coordinate in the bottom layer. -/
theorem concatMinterm_apply_ge {n h : ℕ} (hh : h ≤ n) (a : Minterm (n - h)) (b : Minterm h)
    {k : Fin n} (hk : ¬k.val < n - h) :
    concatMinterm hh a b k = b ⟨k.val - (n - h), by omega⟩ := by
  simp [concatMinterm, hk]

/-- Extract the top `n - h` coordinates of `s ∈ Σ^n`. -/
@[expose]
def splitTop {n h : ℕ} (hh : h ≤ n) (s : Minterm n) : Minterm (n - h) :=
  fun i ↦ s ⟨i.val, by omega⟩

/-- Extract the bottom `h` coordinates of `s ∈ Σ^n`. -/
@[expose]
def splitBottom {n h : ℕ} (hh : h ≤ n) (s : Minterm n) : Minterm h :=
  fun j ↦ s ⟨(n - h) + j.val, by omega⟩

@[simp]
theorem splitTop_concatMinterm {n h : ℕ} (hh : h ≤ n) (a : Minterm (n - h)) (b : Minterm h) :
    splitTop hh (concatMinterm hh a b) = a := by
  funext i
  simp [splitTop, concatMinterm, i.isLt]

@[simp]
theorem splitBottom_concatMinterm {n h : ℕ} (hh : h ≤ n) (a : Minterm (n - h)) (b : Minterm h) :
    splitBottom hh (concatMinterm hh a b) = b := by
  funext j
  have hge : ¬((n - h) + j.val < n - h) := by omega
  simp [splitBottom, concatMinterm, hge]

@[simp]
theorem concatMinterm_split {n h : ℕ} (hh : h ≤ n) (s : Minterm n) :
    concatMinterm hh (splitTop hh s) (splitBottom hh s) = s := by
  funext k
  unfold concatMinterm splitTop splitBottom
  by_cases hk : k.val < n - h
  · simp [hk]
  · simp only [hk, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega

theorem concatMinterm_update_top {n h : ℕ} (hh : h ≤ n) (a : Minterm (n - h)) (b : Minterm h)
    (i : Fin (n - h)) (sym : Symbol) :
    concatMinterm hh (Function.update a i sym) b =
      Function.update (concatMinterm hh a b) ⟨i.val, by omega⟩ sym := by
  funext k
  by_cases hk : k.val < n - h
  · by_cases hki : k.val = i.val
    · have h1 : (⟨k.val, hk⟩ : Fin (n - h)) = i := Fin.ext hki
      have h2 : k = ⟨i.val, by omega⟩ := Fin.ext hki
      rw [h2, Function.update_self]
      have hi : i.val < n - h := i.isLt
      simp only [concatMinterm, hi, ↓reduceDIte, Function.update_self]
    · have h1 : (⟨k.val, hk⟩ : Fin (n - h)) ≠ i := fun h ↦ hki (congrArg Fin.val h)
      have h2 : k ≠ ⟨i.val, by omega⟩ := fun h ↦ hki (congrArg Fin.val h)
      rw [Function.update_of_ne h2]
      simp only [concatMinterm, hk, ↓reduceDIte, Function.update_of_ne h1]
  · have h2 : k ≠ ⟨i.val, by omega⟩ := fun h ↦ hk (by rw [h]; exact i.isLt)
    rw [Function.update_of_ne h2]
    simp only [concatMinterm, hk, ↓reduceDIte]

theorem concatMinterm_update_bottom {n h : ℕ} (hh : h ≤ n) (a : Minterm (n - h)) (b : Minterm h)
    (j : Fin h) (sym : Symbol) :
    concatMinterm hh a (Function.update b j sym) =
      Function.update (concatMinterm hh a b) ⟨(n - h) + j.val, by omega⟩ sym := by
  funext k
  by_cases hk : k.val < n - h
  · have h2 : k ≠ ⟨(n - h) + j.val, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    rw [Function.update_of_ne h2]
    simp only [concatMinterm, hk, ↓reduceDIte]
  · by_cases hkj : k.val = (n - h) + j.val
    · have h2 : k = ⟨(n - h) + j.val, by omega⟩ := Fin.ext hkj
      have hge : ¬((n - h) + j.val < n - h) := by omega
      have hsub : (⟨(n - h) + j.val - (n - h), by omega⟩ : Fin h) = j :=
        Fin.ext (by dsimp only; omega)
      rw [h2, Function.update_self]
      simp only [concatMinterm, hge, ↓reduceDIte, hsub, Function.update_self]
    · have h1 : (⟨k.val - (n - h), by omega⟩ : Fin h) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      have h2 : k ≠ ⟨(n - h) + j.val, by omega⟩ := fun h ↦ hkj (congrArg Fin.val h)
      rw [Function.update_of_ne h2]
      simp only [concatMinterm, hk, ↓reduceDIte, Function.update_of_ne h1]

/-- Pack a Boolean state `T : Fin (3^n) → Bool` into the two-layer representation of `3^(n - h)`
unsigned words of `3^h` bits each (Notation 2, `main.tex:777-783`). -/
@[expose]
def boolToTwoLayer {n h : ℕ} (hh : h ≤ n) (T : Fin (3 ^ n) → Bool) :
    Fin (3 ^ (n - h)) → ℕ :=
  fun a ↦ ∑ j ∈ (Finset.range (3 ^ h)).filter
    (fun j ↦ T (rho n (concatMinterm hh ((rho (n - h)).symm a) (ofRhoVal h j))) = true),
    2 ^ j

/-- Read a two-layer state back into a Boolean indicator vector on `Fin (3^n)`. -/
@[expose]
def twoLayerToBool {n h : ℕ} (hh : h ≤ n) (S : Fin (3 ^ (n - h)) → ℕ) : Fin (3 ^ n) → Bool :=
  fun k ↦
    let s := (rho n).symm k
    (S (rho (n - h) (splitTop hh s))).testBit (rhoVal (splitBottom hh s))

/-- Sum of distinct powers of two over a subset of `Finset.range m` is strictly below `2^m`. -/
theorem sum_pow_two_lt {m : ℕ} (s : Finset ℕ) (hs : ∀ j ∈ s, j < m) :
    (∑ j ∈ s, 2 ^ j) < 2 ^ m := by
  have hsub : s ⊆ Finset.range m := fun j hj ↦ Finset.mem_range.mpr (hs j hj)
  have hle : (∑ j ∈ s, 2 ^ j) ≤ ∑ j ∈ Finset.range m, 2 ^ j :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom : ∀ k, (∑ j ∈ Finset.range k, 2 ^ j) + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ']
      omega
  have := hgeom m
  omega

/-- If two natural numbers have disjoint binary supports (`a &&& b = 0`), then `a + b = a ||| b`. -/
theorem add_eq_or_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hdiv_lt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by decide)
      have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have hk := congrArg (fun x ↦ x.testBit (k + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at hk ⊢
        rw [← Nat.shiftRight_one, ← Nat.shiftRight_one, Nat.testBit_shiftRight,
          Nat.testBit_shiftRight, Nat.add_comm 1 k]
        exact hk
      have ih' := ih (a / 2) hdiv_lt hdiv_and
      have h0 : (a &&& b).testBit 0 = false := by rw [h]; rfl
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hnotboth : ¬(a % 2 = 1 ∧ b % 2 = 1) := by
        rintro ⟨h1, h2⟩
        simp [h1, h2] at h0
      have hor_decomp : a ||| b = 2 * ((a / 2) ||| (b / 2)) + (a % 2 + b % 2) := by
        apply Nat.eq_of_testBit_eq
        intro k
        cases k with
        | zero =>
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
          rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2
          · simp [ha2, hb2]
          · simp [ha2, hb2]
          · simp [ha2, hb2]
          · exact absurd ⟨ha2, hb2⟩ hnotboth
        | succ k =>
          rw [Nat.testBit_or]
          have hdiv_rhs : (2 * ((a / 2) ||| (b / 2)) + (a % 2 + b % 2)) / 2 =
              (a / 2) ||| (b / 2) := by
            have hsum_lt : a % 2 + b % 2 < 2 := by omega
            rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hsum_lt, add_zero]
          have hstep : ∀ x : ℕ, x.testBit (k + 1) = (x / 2).testBit k := fun x ↦ by
            rw [← Nat.shiftRight_one, Nat.testBit_shiftRight, Nat.add_comm 1 k]
          rw [hstep (2 * ((a / 2) ||| (b / 2)) + (a % 2 + b % 2)), hdiv_rhs, Nat.testBit_or,
            hstep a, hstep b]
      rw [hor_decomp, ← ih']
      have ha_eq := Nat.div_add_mod a 2
      have hb_eq := Nat.div_add_mod b 2
      omega

/-- Bit `j` of a sum of distinct powers of `2` over a finite set `s` is `true` iff `j ∈ s`. -/
theorem testBit_sum_pow_two (s : Finset ℕ) (j : ℕ) :
    (∑ k ∈ s, 2 ^ k).testBit j = decide (j ∈ s) := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj : ∀ k, ((2 ^ a).testBit k && (∑ x ∈ s, 2 ^ x).testBit k) = false := by
      intro k
      rw [Nat.testBit_two_pow, ih k]
      by_cases hka : a = k
      · subst hka; simp [ha]
      · simp [hka]
    have hor : 2 ^ a + ∑ x ∈ s, 2 ^ x = (2 ^ a) ||| (∑ x ∈ s, 2 ^ x) :=
      add_eq_or_of_and_eq_zero (Nat.eq_of_testBit_eq fun k ↦ by
        simp only [Nat.testBit_and, Nat.zero_testBit]
        exact hdisj k)
    rw [hor, Nat.testBit_or, Nat.testBit_two_pow, ih j]
    by_cases hja : a = j
    · subst hja; simp
    · have hne : j ≠ a := Ne.symm hja
      simp [hja, hne]

theorem boolToTwoLayer_lt {n h : ℕ} (hh : h ≤ n) (T : Fin (3 ^ n) → Bool)
    (a : Fin (3 ^ (n - h))) : boolToTwoLayer hh T a < 2 ^ (3 ^ h) :=
  sum_pow_two_lt _ fun _j hj ↦ Finset.mem_range.mp (Finset.mem_filter.mp hj).1

theorem testBit_boolToTwoLayer {n h : ℕ} (hh : h ≤ n) (T : Fin (3 ^ n) → Bool)
    (a : Minterm (n - h)) (b : Minterm h) :
    (boolToTwoLayer hh T (rho (n - h) a)).testBit (rhoVal b) =
      T (rho n (concatMinterm hh a b)) := by
  unfold boolToTwoLayer
  rw [testBit_sum_pow_two]
  simp only [Finset.mem_filter, Finset.mem_range, rhoVal_lt b, true_and,
    Equiv.symm_apply_apply, ofRhoVal_rhoVal]
  cases T (rho n (concatMinterm hh a b)) <;> rfl

theorem twoLayerToBool_rho_concat {n h : ℕ} (hh : h ≤ n) (S : Fin (3 ^ (n - h)) → ℕ)
    (a : Minterm (n - h)) (b : Minterm h) :
    twoLayerToBool hh S (rho n (concatMinterm hh a b)) =
      (S (rho (n - h) a)).testBit (rhoVal b) := by
  simp [twoLayerToBool]

theorem twoLayerToBool_boolToTwoLayer {n h : ℕ} (hh : h ≤ n) (T : Fin (3 ^ n) → Bool) :
    twoLayerToBool hh (boolToTwoLayer hh T) = T := by
  funext k
  have hk : k = rho n ((rho n).symm k) := (Equiv.apply_symm_apply (rho n) k).symm
  rw [hk]
  let s := (rho n).symm k
  have hsplit : concatMinterm hh (splitTop hh s) (splitBottom hh s) = s :=
    concatMinterm_split hh s
  change twoLayerToBool hh (boolToTwoLayer hh T) (rho n s) = T (rho n s)
  rw [← hsplit, twoLayerToBool_rho_concat, testBit_boolToTwoLayer]

/-! ### Notation 3 (`main.tex:819-824`): Bit masks `μ_i` -/

/-- Literal summation formula printed in Notation 3 (`main.tex:821`):
`∑_{b=0}^{3^h - i} ∑_{c=0}^{3^{i-1}} 2^{3^i b + c}`. -/
@[expose]
def bottomMaskLiteral (h i : ℕ) : ℕ :=
  ∑ b ∈ Finset.range (3 ^ h - i + 1), ∑ c ∈ Finset.range (3 ^ (i - 1) + 1), 2 ^ (3 ^ i * b + c)

/-- **Case-1 counterexample to Notation 3's literal summation bounds** (`main.tex:821`):
for `h = 2, i = 1`, `bottomMaskLiteral 2 1` overflows the `3^2 = 9`-bit block (`≥ 2^9`) and sets
bit position `1` (whereas `μ₁` on `h = 2` has bits strictly at `{0, 3, 6}`, matching
`main.tex:797`). -/
theorem notation3_literal_bounds_counterexample :
    2 ^ (3 ^ 2) ≤ bottomMaskLiteral 2 1 ∧ (bottomMaskLiteral 2 1).testBit 1 = true := by
  decide

/-- Repaired `i`-th bottom-layer mask `μ_i` (`1 ≤ i ≤ h`, `main.tex:797, 819-824`):
`μ_i = ∑_{b=0}^{3^{h-i}-1} ∑_{c=0}^{3^{i-1}-1} 2^{3^i b + c}`. -/
@[expose]
def bottomMask (h i : ℕ) : ℕ :=
  ∑ b ∈ Finset.range (3 ^ (h - i)), ∑ c ∈ Finset.range (3 ^ (i - 1)), 2 ^ (3 ^ i * b + c)

/-- The set of bit positions set in `bottomMask h i`. -/
private def bottomMaskSet (h i : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ h)).filter fun j ↦ (j / 3 ^ (i - 1)) % 3 = 0

private theorem bottomMask_eq_sum_set {h i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h) :
    bottomMask h i = ∑ j ∈ bottomMaskSet h i, 2 ^ j := by
  unfold bottomMask
  have hpow_i : 3 ^ i = 3 * 3 ^ (i - 1) := by
    cases i with
    | zero => omega
    | succ k => simp [pow_succ']
  have hpow_h : 3 ^ h = 3 ^ i * 3 ^ (h - i) := by
    rw [← pow_add, Nat.add_sub_of_le hih]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ 3 ^ i * p.1 + p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [bottomMaskSet, Finset.mem_filter, Finset.mem_range]
    have hlt : 3 ^ i * p.1 + p.2 < 3 ^ h := by
      have h1 : 3 ^ (i - 1) ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 3 ^ i * p.1 + p.2 < 3 ^ i * (p.1 + 1) := by nlinarith
      have h3 : 3 ^ i * (p.1 + 1) ≤ 3 ^ i * 3 ^ (h - i) := Nat.mul_le_mul_left _ hp.1
      omega
    refine ⟨hlt, ?_⟩
    have hdiv : (3 ^ i * p.1 + p.2) / 3 ^ (i - 1) = 3 * p.1 := by
      have hmul : 3 ^ i * p.1 = 3 ^ (i - 1) * (3 * p.1) := by rw [hpow_i]; ring
      rw [hmul, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hp.2, add_zero]
    rw [hdiv, Nat.mul_mod_right]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have hc1 : p₁.2 < 3 ^ i := lt_of_lt_of_le hp₁.2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hc2 : p₂.2 < 3 ^ i := lt_of_lt_of_le hp₂.2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hq : p₁.1 = p₂.1 := by
      have h1 := congrArg (· / 3 ^ i) heq
      rw [Nat.mul_add_div (by positivity), Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt hc1, Nat.div_eq_of_lt hc2, add_zero, add_zero] at h1
      exact h1
    have hr : p₁.2 = p₂.2 := by
      have h2 := congrArg (· % 3 ^ i) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h2
      exact h2
    exact Prod.ext hq hr
  · intro j hj
    simp only [bottomMaskSet, Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨(j / 3 ^ i, j % 3 ^ (i - 1)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      refine ⟨?_, Nat.mod_lt _ (by positivity)⟩
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow_h]
      exact hj.1
    · have h1 : j / 3 ^ i = (j / 3 ^ (i - 1)) / 3 := by
        rw [hpow_i, mul_comm, Nat.div_div_eq_div_mul]
      have h2 : j / 3 ^ (i - 1) = 3 * (j / 3 ^ i) := by
        rw [h1]
        have := Nat.div_add_mod (j / 3 ^ (i - 1)) 3
        omega
      calc
        3 ^ i * (j / 3 ^ i) + j % 3 ^ (i - 1)
          = 3 ^ (i - 1) * (3 * (j / 3 ^ i)) + j % 3 ^ (i - 1) := by rw [hpow_i]; ring
        _ = 3 ^ (i - 1) * (j / 3 ^ (i - 1)) + j % 3 ^ (i - 1) := by rw [← h2]
        _ = j := Nat.div_add_mod j (3 ^ (i - 1))
  · intro _ _
    rfl

/-- Exact bit characterization of `bottomMask h i` (`1 ≤ i ≤ h`): bit `j` is `1` iff
`j < 3^h` and the `(i - 1)`-th base-3 digit of `j` is `0`. -/
theorem testBit_bottomMask {h i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h) (j : ℕ) :
    (bottomMask h i).testBit j = decide (j < 3 ^ h ∧ (j / 3 ^ (i - 1)) % 3 = 0) := by
  rw [bottomMask_eq_sum_set hi1 hih, testBit_sum_pow_two]
  simp [bottomMaskSet]

/-- `bottomMask h i` fits inside a `3^h`-bit block (`< 2^(3^h)`). -/
theorem bottomMask_lt {h i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h) :
    bottomMask h i < 2 ^ (3 ^ h) := by
  rw [bottomMask_eq_sum_set hi1 hih]
  exact sum_pow_two_lt _ fun j hj ↦ Finset.mem_range.mp (Finset.mem_filter.mp hj).1

/-- Geometric sum identity `(2^d - 1) * ∑_{b < m} 2^(d * b) = 2^(d * m) - 1`. -/
theorem geom_pow_two_mul {d m : ℕ} (hd : 1 ≤ d) :
    (2 ^ d - 1) * (∑ b ∈ Finset.range m, 2 ^ (d * b)) = 2 ^ (d * m) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (d * m) := Nat.one_le_two_pow
    have hmul : (2 ^ d - 1) * 2 ^ (d * m) = 2 ^ (d * (m + 1)) - 2 ^ (d * m) := by
      have hexp : 2 ^ d * 2 ^ (d * m) = 2 ^ (d * (m + 1)) := by
        rw [← pow_add]
        congr 1
        ring
      rw [Nat.sub_mul, one_mul, hexp]
    have hle : 2 ^ (d * m) ≤ 2 ^ (d * (m + 1)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    rw [hmul]
    omega

/-- **Closed-form Word-RAM formula for `bottomMask h i`** (`i ≤ h`):
`μ_i = ((2^(3^h) - 1) / (2^(3^i) - 1)) * (2^(3^(i - 1)) - 1)`.
This enables computing `μ_i` on the fly in `O(1)` Word-RAM instructions and zero extra memory. -/
theorem bottomMask_eq_div_mul {h i : ℕ} (hih : i ≤ h) :
    bottomMask h i =
      ((2 ^ (3 ^ h) - 1) / (2 ^ (3 ^ i) - 1)) * (2 ^ (3 ^ (i - 1)) - 1) := by
  have hpow_h : 3 ^ h = 3 ^ i * 3 ^ (h - i) := by
    rw [← pow_add, Nat.add_sub_of_le hih]
  have hd_pos : 1 ≤ 3 ^ i := Nat.one_le_pow _ _ (by decide)
  have hden_pos : 0 < 2 ^ (3 ^ i) - 1 := by
    have : 2 ≤ 2 ^ (3 ^ i) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (3 ^ i) := Nat.pow_le_pow_right (by decide) hd_pos
    omega
  have hgeom1 : (2 ^ (3 ^ i) - 1) * (∑ b ∈ Finset.range (3 ^ (h - i)), 2 ^ (3 ^ i * b)) =
      2 ^ (3 ^ h) - 1 := by
    rw [geom_pow_two_mul hd_pos, ← hpow_h]
  have hdiv : (2 ^ (3 ^ h) - 1) / (2 ^ (3 ^ i) - 1) =
      ∑ b ∈ Finset.range (3 ^ (h - i)), 2 ^ (3 ^ i * b) := by
    rw [← hgeom1, Nat.mul_div_cancel_left _ hden_pos]
  have hgeom2 : ∑ c ∈ Finset.range (3 ^ (i - 1)), 2 ^ c = 2 ^ (3 ^ (i - 1)) - 1 := by
    have h := geom_pow_two_mul (d := 1) (m := 3 ^ (i - 1)) (le_refl 1)
    simpa using h
  rw [hdiv, ← hgeom2, Finset.sum_mul]
  unfold bottomMask
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← pow_add]

/-- Boundary case `i = h`: `bottomMask h h = 2^(3^(h - 1)) - 1`. -/
theorem bottomMask_top (h : ℕ) :
    bottomMask h h = 2 ^ (3 ^ (h - 1)) - 1 := by
  rw [bottomMask_eq_div_mul (le_refl h)]
  have hpos : 0 < 2 ^ (3 ^ h) - 1 := by
    have : 2 ≤ 2 ^ (3 ^ h) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (3 ^ h) := Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by decide))
    omega
  rw [Nat.div_self hpos, one_mul]

/-! ### Bit-sliced word operations (`wordMerge`, `wordReduce`, bottom & top layers) -/

/-- Bitwise parallel `Merge` on unsigned machine words (`main.tex:860, 871`). -/
@[expose]
def wordMerge (s t u : ℕ) : ℕ × ℕ × ℕ :=
  (s, t, u ||| (s &&& t))

/-- Bitwise parallel `Reduce` on unsigned machine words using `s ^^^ (s &&& u)` for `s ∧ ¬u`
(avoiding width-dependent bitwise negation and never overflowing, `main.tex:889-890`). -/
@[expose]
def wordReduce (s t u : ℕ) : ℕ × ℕ × ℕ :=
  (s ^^^ (s &&& u), t ^^^ (t &&& u), u)

theorem testBit_xor_and (a b j : ℕ) :
    (a ^^^ (a &&& b)).testBit j = (a.testBit j && !b.testBit j) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit j <;> cases b.testBit j <;> rfl

theorem xor_and_lt {a b K : ℕ} (ha : a < 2 ^ K) : a ^^^ (a &&& b) < 2 ^ K := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
  rw [testBit_xor_and,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hj))]
  rfl

theorem or_and_lt {a b c K : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K) (hc : c < 2 ^ K) :
    c ||| (a &&& b) < 2 ^ K := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
  have hpow : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  rw [Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hc hpow),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]
  rfl

/-- Single bottom-layer bit-slice pass along dimension `i` (`1 ≤ i ≤ h`) on a single `3^h`-bit
block `v` (Algorithm 4 lines 868–872, `main.tex:868-872`). -/
@[expose]
def bottomLayerStep (isMerge : Bool) (h i v : ℕ) : ℕ :=
  let m := bottomMask h i
  let sh := 3 ^ (i - 1)
  let s := v &&& m
  let t := (v >>> sh) &&& m
  let u := (v >>> (2 * sh)) &&& m
  let r := if isMerge then wordMerge s t u else wordReduce s t u
  r.1 ||| (r.2.1 <<< sh) ||| (r.2.2 <<< (2 * sh))

/-- Explicit bitwise formula for `bottomLayerStep true` (`Merge` on bottom dimension `i`). -/
theorem bottomLayerStep_true_eq (h i v : ℕ) :
    let m := bottomMask h i
    let sh := 3 ^ (i - 1)
    bottomLayerStep true h i v =
      ((v &&& m) ||| (((v >>> sh) &&& m) <<< sh)) |||
        ((((v >>> (2 * sh)) &&& m) ||| ((v &&& m) &&& ((v >>> sh) &&& m))) <<< (2 * sh)) := rfl

/-- Explicit bitwise formula for `bottomLayerStep false` (`Reduce` on bottom dimension `i`). -/
theorem bottomLayerStep_false_eq (h i v : ℕ) :
    let m := bottomMask h i
    let sh := 3 ^ (i - 1)
    bottomLayerStep false h i v =
      (((v &&& m) ^^^ ((v &&& m) &&& ((v >>> (2 * sh)) &&& m))) |||
        ((((v >>> sh) &&& m) ^^^ (((v >>> sh) &&& m) &&& ((v >>> (2 * sh)) &&& m))) <<< sh)) |||
        (((v >>> (2 * sh)) &&& m) <<< (2 * sh)) := rfl

/-- Helper: bit `j` of `(x &&& μ_i) <<< (d * 3^(i-1))` for `d ∈ {0, 1, 2}`. -/
private theorem testBit_masked_shift {h i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h)
    (d : ℕ) (hd : d < 3) (x : ℕ) (hx : ∀ k, x.testBit k = true → (bottomMask h i).testBit k = true)
    (j : ℕ) :
    (x <<< (d * 3 ^ (i - 1))).testBit j =
      if j < 3 ^ h ∧ (j / 3 ^ (i - 1)) % 3 = d then x.testBit (j - d * 3 ^ (i - 1))
      else false := by
  have hpow_i : 3 ^ i = 3 * 3 ^ (i - 1) := by
    cases i with
    | zero => omega
    | succ k => simp [pow_succ']
  have hpow_h : 3 ^ h = 3 ^ i * 3 ^ (h - i) := by
    rw [← pow_add, Nat.add_sub_of_le hih]
  rw [Nat.testBit_shiftLeft]
  by_cases hge : d * 3 ^ (i - 1) ≤ j
  · simp only [decide_eq_true hge, Bool.true_and]
    cases hxt : x.testBit (j - d * 3 ^ (i - 1)) with
    | false =>
      split_ifs <;> rfl
    | true =>
      have hm := hx _ hxt
      rw [testBit_bottomMask hi1 hih, decide_eq_true_eq] at hm
      have hdiv_sub : (j - d * 3 ^ (i - 1)) / 3 ^ (i - 1) = j / 3 ^ (i - 1) - d := by
        have hpos : 0 < 3 ^ (i - 1) := by positivity
        have h1 : j = (j - d * 3 ^ (i - 1)) + d * 3 ^ (i - 1) := (Nat.sub_add_cancel hge).symm
        conv_rhs => rw [h1]
        rw [Nat.add_mul_div_right _ _ hpos, Nat.add_sub_cancel]
      have hmod_j : (j / 3 ^ (i - 1)) % 3 = d := by
        have hge_div : d ≤ j / 3 ^ (i - 1) := by
          rw [Nat.le_div_iff_mul_le (by positivity)]
          exact hge
        omega
      have hj_lt : j < 3 ^ h := by
        have h1 : (j - d * 3 ^ (i - 1)) / 3 ^ (i - 1) < 3 * 3 ^ (h - i) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          have : 3 * 3 ^ (h - i) * 3 ^ (i - 1) = 3 ^ h := by
            rw [hpow_h, hpow_i]; ring
          rw [this]
          exact hm.1
        have hq_lt : (j - d * 3 ^ (i - 1)) / 3 ^ (i - 1) + d < 3 * 3 ^ (h - i) := by
          omega
        have hj_div : j / 3 ^ (i - 1) = (j - d * 3 ^ (i - 1)) / 3 ^ (i - 1) + d := by
          have hge_div : d ≤ j / 3 ^ (i - 1) := by
            rw [Nat.le_div_iff_mul_le (by positivity)]
            exact hge
          omega
        have hlt_mul : j < 3 ^ (i - 1) * (3 * 3 ^ (h - i)) := by
          have hdm := Nat.div_add_mod j (3 ^ (i - 1))
          have hmod_lt := Nat.mod_lt j (by positivity : 0 < 3 ^ (i - 1))
          nlinarith
        have h3h : 3 ^ (i - 1) * (3 * 3 ^ (h - i)) = 3 ^ h := by
          rw [hpow_h, hpow_i]; ring
        omega
      simp [hj_lt, hmod_j]
  · simp only [decide_eq_false hge, Bool.false_and]
    symm
    split_ifs with hcond
    · exfalso
      have hmod_le : (j / 3 ^ (i - 1)) % 3 ≤ j / 3 ^ (i - 1) := Nat.mod_le _ 3
      have hge_div : d ≤ j / 3 ^ (i - 1) := by omega
      have : d * 3 ^ (i - 1) ≤ j := (Nat.le_div_iff_mul_le (by positivity)).mp hge_div
      exact hge this
    · rfl

/-- Exact bit-level semantics of `bottomLayerStep true` (`Merge` on bottom dimension `i`,
`1 ≤ i ≤ h`): agrees identically with applying `Merge` along coordinate `⟨i - 1, _⟩` of `Σ^h`. -/
theorem testBit_bottomLayerStep_merge {h i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h)
    (v : ℕ) (b : Minterm h) :
    let idx : Fin h := ⟨i - 1, by omega⟩
    (bottomLayerStep true h i v).testBit (rhoVal b) =
      if b idx = .star then
        (v.testBit (rhoVal b) ||
          (v.testBit (rhoVal (Function.update b idx .zero)) &&
           v.testBit (rhoVal (Function.update b idx .one))))
      else v.testBit (rhoVal b) := by
  intro idx
  unfold bottomLayerStep wordMerge
  simp only [↓reduceIte]
  rw [Nat.testBit_or, Nat.testBit_or]
  have hs_m : ∀ k, (v &&& bottomMask h i).testBit k = true → (bottomMask h i).testBit k = true := by
    intro k hk; simp only [Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  have ht_m : ∀ k, ((v >>> 3 ^ (i - 1)) &&& bottomMask h i).testBit k = true →
      (bottomMask h i).testBit k = true := by
    intro k hk; simp only [Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  have hu_m : ∀ k, (((v >>> (2 * 3 ^ (i - 1))) &&& bottomMask h i) |||
      ((v &&& bottomMask h i) &&& ((v >>> 3 ^ (i - 1)) &&& bottomMask h i))).testBit k = true →
      (bottomMask h i).testBit k = true := by
    intro k hk
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hk
    rcases hk with ⟨_, hm⟩ | ⟨⟨_, hm⟩, _⟩ <;> exact hm
  have ht0 := testBit_masked_shift hi1 hih 0 (by decide) _ hs_m (rhoVal b)
  simp only [zero_mul, Nat.shiftLeft_zero, Nat.sub_zero] at ht0
  have ht1 := testBit_masked_shift hi1 hih 1 (by decide) _ ht_m (rhoVal b)
  simp only [one_mul] at ht1
  have ht2 := testBit_masked_shift hi1 hih 2 (by decide) _ hu_m (rhoVal b)
  rw [ht0, ht1, ht2]
  have hlt : rhoVal b < 3 ^ h := rhoVal_lt b
  have hdig : (rhoVal b / 3 ^ (i - 1)) % 3 = (b idx).toNat := rhoVal_div_mod b idx
  cases hbi : b idx with
  | zero =>
    have hdig0 : (rhoVal b / 3 ^ (i - 1)) % 3 = 0 := by rw [hdig, hbi]; rfl
    have hm0 : (bottomMask h i).testBit (rhoVal b) = true := by
      rw [testBit_bottomMask hi1 hih]; exact decide_eq_true ⟨hlt, hdig0⟩
    simp only [hlt, hdig0, true_and, ↓reduceIte,
      Nat.zero_ne_one, Bool.or_false, Nat.testBit_and,
      hm0, Bool.and_true, reduceCtorEq]
  | one =>
    have hdig1 : (rhoVal b / 3 ^ (i - 1)) % 3 = 1 := by rw [hdig, hbi]; rfl
    have hge1 : 3 ^ (i - 1) ≤ rhoVal b := by
      have hmod_le : (rhoVal b / 3 ^ (i - 1)) % 3 ≤ rhoVal b / 3 ^ (i - 1) := Nat.mod_le _ 3
      have h1 : 1 ≤ rhoVal b / 3 ^ (i - 1) := by omega
      simpa using (Nat.le_div_iff_mul_le (by positivity)).mp h1
    have hsub1_lt : rhoVal b - 3 ^ (i - 1) < 3 ^ h :=
      lt_of_le_of_lt (Nat.sub_le _ _) hlt
    have hsub1_dig : ((rhoVal b - 3 ^ (i - 1)) / 3 ^ (i - 1)) % 3 = 0 := by
      have hpos : 0 < 3 ^ (i - 1) := by positivity
      have h1 : rhoVal b = (rhoVal b - 3 ^ (i - 1)) + 1 * 3 ^ (i - 1) := by omega
      have h2 : rhoVal b / 3 ^ (i - 1) = (rhoVal b - 3 ^ (i - 1)) / 3 ^ (i - 1) + 1 := by
        conv_lhs => rw [h1]
        rw [Nat.add_mul_div_right _ _ hpos]
      omega
    have hm1 : (bottomMask h i).testBit (rhoVal b - 3 ^ (i - 1)) = true := by
      rw [testBit_bottomMask hi1 hih]; exact decide_eq_true ⟨hsub1_lt, hsub1_dig⟩
    simp only [hlt, hdig1, true_and, Nat.one_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
      Bool.false_or, Bool.or_false, Nat.testBit_and, Nat.testBit_shiftRight,
      hm1, Bool.and_true, reduceCtorEq]
    rw [Nat.add_sub_of_le hge1]
  | star =>
    have hdig2 : (rhoVal b / 3 ^ (i - 1)) % 3 = 2 := by rw [hdig, hbi]; rfl
    have hbase_zero : Function.update b idx .zero idx = .zero := Function.update_self ..
    have hrho0 : rhoVal b = rhoVal (Function.update b idx .zero) + 2 * 3 ^ (i - 1) := by
      have hupd : Function.update (Function.update b idx .zero) idx .star = b := by
        funext k
        by_cases hk : k = idx
        · subst hk; simp [hbi]
        · simp [Function.update_of_ne hk]
      have h := rhoVal_update_star_of_zero (Function.update b idx .zero) hbase_zero
      rw [hupd] at h
      exact h
    have hrho1 : rhoVal (Function.update b idx .one) =
        rhoVal (Function.update b idx .zero) + 3 ^ (i - 1) := by
      have hupd : Function.update (Function.update b idx .zero) idx .one =
          Function.update b idx .one := Function.update_idem ..
      have h := rhoVal_update_one_of_zero (Function.update b idx .zero) hbase_zero
      rw [hupd] at h
      exact h
    have hsub2 : rhoVal b - 2 * 3 ^ (i - 1) = rhoVal (Function.update b idx .zero) := by omega
    have hm0 : (bottomMask h i).testBit (rhoVal (Function.update b idx .zero)) = true := by
      rw [testBit_bottomMask hi1 hih, decide_eq_true_eq]
      refine ⟨rhoVal_lt _, ?_⟩
      rw [rhoVal_div_mod _ idx, hbase_zero]
      rfl
    simp only [hlt, hdig2, true_and, Nat.reduceEqDiff, ↓reduceIte, Bool.false_or, Nat.testBit_or,
      Nat.testBit_and, Nat.testBit_shiftRight, hsub2, hm0, Bool.and_true]
    rw [Nat.add_comm (2 * 3 ^ (i - 1)), ← hrho0, Nat.add_comm (3 ^ (i - 1)), ← hrho1]

/-- Exact bit-level semantics of `bottomLayerStep false` (`Reduce` on bottom dimension `i`,
`1 ≤ i ≤ h`): agrees identically with applying `Reduce` along coordinate `⟨i - 1, _⟩` of `Σ^h`. -/
theorem testBit_bottomLayerStep_reduce {h i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h)
    (v : ℕ) (b : Minterm h) :
    let idx : Fin h := ⟨i - 1, by omega⟩
    (bottomLayerStep false h i v).testBit (rhoVal b) =
      if b idx = .star then v.testBit (rhoVal b)
      else (v.testBit (rhoVal b) && !v.testBit (rhoVal (Function.update b idx .star))) := by
  intro idx
  unfold bottomLayerStep wordReduce
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Nat.testBit_or, Nat.testBit_or]
  have hs_m : ∀ k, ((v &&& bottomMask h i) ^^^
      ((v &&& bottomMask h i) &&& ((v >>> (2 * 3 ^ (i - 1))) &&& bottomMask h i))).testBit k =
        true → (bottomMask h i).testBit k = true := by
    intro k hk
    rw [testBit_xor_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hk
    exact hk.1.2
  have ht_m : ∀ k, (((v >>> 3 ^ (i - 1)) &&& bottomMask h i) ^^^
      (((v >>> 3 ^ (i - 1)) &&& bottomMask h i) &&&
        ((v >>> (2 * 3 ^ (i - 1))) &&& bottomMask h i))).testBit k = true →
      (bottomMask h i).testBit k = true := by
    intro k hk
    rw [testBit_xor_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hk
    exact hk.1.2
  have hu_m : ∀ k, ((v >>> (2 * 3 ^ (i - 1))) &&& bottomMask h i).testBit k = true →
      (bottomMask h i).testBit k = true := by
    intro k hk
    simp only [Nat.testBit_and, Bool.and_eq_true] at hk
    exact hk.2
  have ht0 := testBit_masked_shift hi1 hih 0 (by decide) _ hs_m (rhoVal b)
  simp only [zero_mul, Nat.shiftLeft_zero, Nat.sub_zero] at ht0
  have ht1 := testBit_masked_shift hi1 hih 1 (by decide) _ ht_m (rhoVal b)
  simp only [one_mul] at ht1
  have ht2 := testBit_masked_shift hi1 hih 2 (by decide) _ hu_m (rhoVal b)
  rw [ht0, ht1, ht2]
  have hlt : rhoVal b < 3 ^ h := rhoVal_lt b
  have hdig : (rhoVal b / 3 ^ (i - 1)) % 3 = (b idx).toNat := rhoVal_div_mod b idx
  cases hbi : b idx with
  | zero =>
    have hdig0 : (rhoVal b / 3 ^ (i - 1)) % 3 = 0 := by rw [hdig, hbi]; rfl
    have hrho_star : rhoVal (Function.update b idx .star) = rhoVal b + 2 * 3 ^ (i - 1) :=
      rhoVal_update_star_of_zero b hbi
    have hm0 : (bottomMask h i).testBit (rhoVal b) = true := by
      rw [testBit_bottomMask hi1 hih]; exact decide_eq_true ⟨hlt, hdig0⟩
    simp only [hlt, hdig0, true_and, ↓reduceIte, Nat.zero_ne_one,
      Bool.or_false, testBit_xor_and, Nat.testBit_and, Nat.testBit_shiftRight, hm0,
      Bool.and_true, reduceCtorEq]
    rw [Nat.add_comm (2 * 3 ^ (i - 1)), ← hrho_star]
  | one =>
    have hdig1 : (rhoVal b / 3 ^ (i - 1)) % 3 = 1 := by rw [hdig, hbi]; rfl
    have hbase_zero : Function.update b idx .zero idx = .zero := Function.update_self ..
    have hrho1 : rhoVal b = rhoVal (Function.update b idx .zero) + 3 ^ (i - 1) := by
      have hupd : Function.update (Function.update b idx .zero) idx .one = b := by
        funext k
        by_cases hk : k = idx
        · subst hk; simp [hbi]
        · simp [Function.update_of_ne hk]
      have h := rhoVal_update_one_of_zero (Function.update b idx .zero) hbase_zero
      rw [hupd] at h
      exact h
    have hrho_star : rhoVal (Function.update b idx .star) =
        rhoVal (Function.update b idx .zero) + 2 * 3 ^ (i - 1) := by
      have hupd : Function.update (Function.update b idx .zero) idx .star =
          Function.update b idx .star := Function.update_idem ..
      have h := rhoVal_update_star_of_zero (Function.update b idx .zero) hbase_zero
      rw [hupd] at h
      exact h
    have hsub1 : rhoVal b - 3 ^ (i - 1) = rhoVal (Function.update b idx .zero) := by omega
    have hm0 : (bottomMask h i).testBit (rhoVal (Function.update b idx .zero)) = true := by
      rw [testBit_bottomMask hi1 hih, decide_eq_true_eq]
      refine ⟨rhoVal_lt _, ?_⟩
      rw [rhoVal_div_mod _ idx, hbase_zero]
      rfl
    simp only [hlt, hdig1, true_and, Nat.one_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
      Bool.false_or, Bool.or_false, testBit_xor_and, Nat.testBit_and, Nat.testBit_shiftRight,
      hsub1, hm0, Bool.and_true, reduceCtorEq]
    rw [Nat.add_comm (3 ^ (i - 1)), ← hrho1, Nat.add_comm (2 * 3 ^ (i - 1)), ← hrho_star]
  | star =>
    have hdig2 : (rhoVal b / 3 ^ (i - 1)) % 3 = 2 := by rw [hdig, hbi]; rfl
    have hbase_zero : Function.update b idx .zero idx = .zero := Function.update_self ..
    have hrho0 : rhoVal b = rhoVal (Function.update b idx .zero) + 2 * 3 ^ (i - 1) := by
      have hupd : Function.update (Function.update b idx .zero) idx .star = b := by
        funext k
        by_cases hk : k = idx
        · subst hk; simp [hbi]
        · simp [Function.update_of_ne hk]
      have h := rhoVal_update_star_of_zero (Function.update b idx .zero) hbase_zero
      rw [hupd] at h
      exact h
    have hsub2 : rhoVal b - 2 * 3 ^ (i - 1) = rhoVal (Function.update b idx .zero) := by omega
    have hm0 : (bottomMask h i).testBit (rhoVal (Function.update b idx .zero)) = true := by
      rw [testBit_bottomMask hi1 hih, decide_eq_true_eq]
      refine ⟨rhoVal_lt _, ?_⟩
      rw [rhoVal_div_mod _ idx, hbase_zero]
      rfl
    simp only [hlt, hdig2, true_and, Nat.reduceEqDiff, ↓reduceIte, Bool.false_or,
      Nat.testBit_and, Nat.testBit_shiftRight, hsub2, hm0, Bool.and_true]
    rw [Nat.add_comm (2 * 3 ^ (i - 1)), ← hrho0]

/-- `bottomLayerStep` preserves the `3^h`-bit block bound `< 2^(3^h)`. -/
theorem bottomLayerStep_lt {h i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h)
    (isMerge : Bool) (v : ℕ) : bottomLayerStep isMerge h i v < 2 ^ (3 ^ h) := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
  unfold bottomLayerStep
  rw [Nat.testBit_or, Nat.testBit_or]
  have hm_sub : ∀ (x k : ℕ), (x &&& bottomMask h i).testBit k = true →
      (bottomMask h i).testBit k = true := by
    intro x k hk; simp only [Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  cases isMerge
  · simp only [Bool.false_eq_true, ↓reduceIte, wordReduce]
    have h0 : ∀ k, ((v &&& bottomMask h i) ^^^ ((v &&& bottomMask h i) &&&
        ((v >>> (2 * 3 ^ (i - 1))) &&& bottomMask h i))).testBit k = true →
        (bottomMask h i).testBit k = true := by
      intro k hk
      rw [testBit_xor_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hk
      exact hk.1.2
    have h1 : ∀ k, (((v >>> 3 ^ (i - 1)) &&& bottomMask h i) ^^^
        (((v >>> 3 ^ (i - 1)) &&& bottomMask h i) &&&
          ((v >>> (2 * 3 ^ (i - 1))) &&& bottomMask h i))).testBit k = true →
        (bottomMask h i).testBit k = true := by
      intro k hk
      rw [testBit_xor_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hk
      exact hk.1.2
    have h2 : ∀ k, ((v >>> (2 * 3 ^ (i - 1))) &&& bottomMask h i).testBit k = true →
        (bottomMask h i).testBit k = true := hm_sub _
    have ht0 := testBit_masked_shift hi1 hih 0 (by decide) _ h0 j
    simp only [zero_mul, Nat.shiftLeft_zero] at ht0
    have ht1 := testBit_masked_shift hi1 hih 1 (by decide) _ h1 j
    simp only [one_mul] at ht1
    have ht2 := testBit_masked_shift hi1 hih 2 (by decide) _ h2 j
    rw [ht0, ht1, ht2]
    have hnot : ¬(j < 3 ^ h) := not_lt.mpr hj
    simp [hnot]
  · simp only [↓reduceIte, wordMerge]
    have h0 : ∀ k, (v &&& bottomMask h i).testBit k = true →
        (bottomMask h i).testBit k = true := hm_sub _
    have h1 : ∀ k, ((v >>> 3 ^ (i - 1)) &&& bottomMask h i).testBit k = true →
        (bottomMask h i).testBit k = true := hm_sub _
    have h2 : ∀ k, (((v >>> (2 * 3 ^ (i - 1))) &&& bottomMask h i) |||
        ((v &&& bottomMask h i) &&& ((v >>> 3 ^ (i - 1)) &&& bottomMask h i))).testBit k = true →
        (bottomMask h i).testBit k = true := by
      intro k hk
      simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with ⟨_, hm⟩ | ⟨⟨_, hm⟩, _⟩ <;> exact hm
    have ht0 := testBit_masked_shift hi1 hih 0 (by decide) _ h0 j
    simp only [zero_mul, Nat.shiftLeft_zero] at ht0
    have ht1 := testBit_masked_shift hi1 hih 1 (by decide) _ h1 j
    simp only [one_mul] at ht1
    have ht2 := testBit_masked_shift hi1 hih 2 (by decide) _ h2 j
    rw [ht0, ht1, ht2]
    have hnot : ¬(j < 3 ^ h) := not_lt.mpr hj
    simp [hnot]

/-- Single top-layer bit-slice pass along dimension `i` (`1 ≤ i ≤ m`) on `3^m` blocks
(Algorithm 4 lines 856–864, `main.tex:856-864`). -/
@[expose]
def topLayerStep (isMerge : Bool) (m i : ℕ) (S : Fin (3 ^ m) → ℕ) : Fin (3 ^ m) → ℕ :=
  if h : 1 ≤ i ∧ i ≤ m then
    fun k ↦
      let a := (rho m).symm k
      let idx : Fin m := ⟨i - 1, by omega⟩
      let s := S (rho m (Function.update a idx .zero))
      let t := S (rho m (Function.update a idx .one))
      let u := S (rho m (Function.update a idx .star))
      let r := if isMerge then wordMerge s t u else wordReduce s t u
      match a idx with
      | .zero => r.1
      | .one => r.2.1
      | .star => r.2.2
  else S

/-- Top-layer triple index characterization matching Algorithm 4 lines 857–859
(`main.tex:789-792, 857-859`): for `1 ≤ i ≤ m`, `q < 3^(m - i)`, `c < 3^(i - 1)`,
the triple `(i_s, i_t, i_u) = (3^i q + c, 3^i q + c + 3^(i-1), 3^i q + c + 2·3^(i-1))`
corresponds to a minterm `a ∈ Σ^m` with `a_{i-1} = 0` and its `1` and `*` variants. -/
theorem topLayer_triple_indices {m i q c : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hq : q < 3 ^ (m - i)) (hc : c < 3 ^ (i - 1)) :
    let b := 3 ^ i * q
    let step := 3 ^ (i - 1)
    let is := b + c
    let it := b + c + step
    let iu := b + c + 2 * step
    is < 3 ^ m ∧ it < 3 ^ m ∧ iu < 3 ^ m ∧
      (ofRhoVal m is ⟨i - 1, by omega⟩ = .zero ∧
       Function.update (ofRhoVal m is) ⟨i - 1, by omega⟩ .one = ofRhoVal m it ∧
       Function.update (ofRhoVal m is) ⟨i - 1, by omega⟩ .star = ofRhoVal m iu) := by
  intro b step is it iu
  have hpow_i : 3 ^ i = 3 * 3 ^ (i - 1) := by
    cases i with
    | zero => omega
    | succ k => simp [pow_succ']
  have hpow_m : 3 ^ m = 3 ^ i * 3 ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_of_le him]
  have hiu_lt : iu < 3 ^ m := by
    have h1 : iu < 3 ^ i * (q + 1) := by
      dsimp only [iu, b, step]
      rw [hpow_i]
      nlinarith
    have h2 : 3 ^ i * (q + 1) ≤ 3 ^ i * 3 ^ (m - i) := Nat.mul_le_mul_left _ hq
    omega
  have his_lt : is < 3 ^ m := by omega
  have hit_lt : it < 3 ^ m := by omega
  have hdig : (is / 3 ^ (i - 1)) % 3 = 0 := by
    dsimp only [is, b]
    have hmul : 3 ^ i * q = 3 ^ (i - 1) * (3 * q) := by rw [hpow_i]; ring
    rw [hmul, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hc, add_zero, Nat.mul_mod_right]
  have his_zero : ofRhoVal m is ⟨i - 1, by omega⟩ = .zero :=
    ofRhoVal_eq_zero_of_mod_zero hdig
  refine ⟨his_lt, hit_lt, hiu_lt, his_zero, ?_, ?_⟩
  · apply (rho m).injective
    apply Fin.ext
    simp only [rho_val]
    rw [rhoVal_update_one_of_zero _ his_zero, rhoVal_ofRhoVal his_lt, rhoVal_ofRhoVal hit_lt]
  · apply (rho m).injective
    apply Fin.ext
    simp only [rho_val]
    rw [rhoVal_update_star_of_zero _ his_zero, rhoVal_ofRhoVal his_lt, rhoVal_ofRhoVal hiu_lt]

/-- Explicit action of `topLayerStep isMerge m (dim + 1)` on the triple `(k0, k1, k2)` generated
by `(q, c)` in Algorithm 4 lines 857–862. -/
theorem topLayerStep_at_triple {m dim q c : ℕ} (isMerge : Bool)
    (hdim : dim < m) (hq : q < 3 ^ (m - (dim + 1))) (hc : c < 3 ^ dim)
    (S : Fin (3 ^ m) → ℕ) :
    let step := 3 ^ dim
    let b := 3 ^ (dim + 1) * q
    let htri := topLayer_triple_indices (m := m) (i := dim + 1) (by omega) (by omega) hq hc
    let k0 : Fin (3 ^ m) := ⟨b + c, htri.1⟩
    let k1 : Fin (3 ^ m) := ⟨b + c + step, htri.2.1⟩
    let k2 : Fin (3 ^ m) := ⟨b + c + 2 * step, htri.2.2.1⟩
    let r := if isMerge then wordMerge (S k0) (S k1) (S k2) else wordReduce (S k0) (S k1) (S k2)
    topLayerStep isMerge m (dim + 1) S k0 = r.1 ∧
    topLayerStep isMerge m (dim + 1) S k1 = r.2.1 ∧
    topLayerStep isMerge m (dim + 1) S k2 = r.2.2 := by
  intro step b htri k0 k1 k2 r
  have hsymm0 : (rho m).symm k0 = ofRhoVal m (b + c) := by
    apply (rho m).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simp only [rho_val, k0]; exact (rhoVal_ofRhoVal htri.1).symm)
  have hsymm1 : (rho m).symm k1 = ofRhoVal m (b + c + step) := by
    apply (rho m).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simp only [rho_val, k1]; exact (rhoVal_ofRhoVal htri.2.1).symm)
  have hsymm2 : (rho m).symm k2 = ofRhoVal m (b + c + 2 * step) := by
    apply (rho m).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simp only [rho_val, k2]; exact (rhoVal_ofRhoVal htri.2.2.1).symm)
  let idx : Fin m := ⟨dim, hdim⟩
  have ha0 : ofRhoVal m (b + c) idx = .zero := htri.2.2.2.1
  have hu0 : Function.update (ofRhoVal m (b + c)) idx .zero = ofRhoVal m (b + c) :=
    Function.update_eq_self_iff.mpr ha0.symm
  have hu1 : Function.update (ofRhoVal m (b + c)) idx .one = ofRhoVal m (b + c + step) :=
    htri.2.2.2.2.1
  have hu2 : Function.update (ofRhoVal m (b + c)) idx .star = ofRhoVal m (b + c + 2 * step) :=
    htri.2.2.2.2.2
  have hrho0 : rho m (ofRhoVal m (b + c)) = k0 := by
    rw [← hsymm0, Equiv.apply_symm_apply]
  have hrho1 : rho m (ofRhoVal m (b + c + step)) = k1 := by
    rw [← hsymm1, Equiv.apply_symm_apply]
  have hrho2 : rho m (ofRhoVal m (b + c + 2 * step)) = k2 := by
    rw [← hsymm2, Equiv.apply_symm_apply]
  have hidx_eq : (⟨dim + 1 - 1, by omega⟩ : Fin m) = idx := Fin.ext (by simp [idx])
  refine ⟨?_, ?_, ?_⟩
  · unfold topLayerStep
    simp only [Nat.le_add_left, hdim, Nat.succ_le_of_lt, and_self, ↓reduceDIte, hsymm0, hidx_eq,
      ha0, hu0, hu1, hu2, hrho0, hrho1, hrho2]
    rfl
  · unfold topLayerStep
    have ha1 : ofRhoVal m (b + c + step) idx = .one := by rw [← hu1]; simp
    have h10 : Function.update (ofRhoVal m (b + c + step)) idx .zero = ofRhoVal m (b + c) := by
      rw [← hu1, Function.update_idem, hu0]
    have h11 : Function.update (ofRhoVal m (b + c + step)) idx .one =
        ofRhoVal m (b + c + step) := Function.update_eq_self_iff.mpr ha1.symm
    have h12 : Function.update (ofRhoVal m (b + c + step)) idx .star =
        ofRhoVal m (b + c + 2 * step) := by rw [← hu1, Function.update_idem, hu2]
    simp only [Nat.le_add_left, hdim, Nat.succ_le_of_lt, and_self, ↓reduceDIte, hsymm1, hidx_eq,
      ha1, h10, h11, h12, hrho0, hrho1, hrho2]
    rfl
  · unfold topLayerStep
    have ha2 : ofRhoVal m (b + c + 2 * step) idx = .star := by rw [← hu2]; simp
    have h20 : Function.update (ofRhoVal m (b + c + 2 * step)) idx .zero = ofRhoVal m (b + c) := by
      rw [← hu2, Function.update_idem, hu0]
    have h21 : Function.update (ofRhoVal m (b + c + 2 * step)) idx .one =
        ofRhoVal m (b + c + step) := by rw [← hu2, Function.update_idem, hu1]
    have h22 : Function.update (ofRhoVal m (b + c + 2 * step)) idx .star =
        ofRhoVal m (b + c + 2 * step) := Function.update_eq_self_iff.mpr ha2.symm
    simp only [Nat.le_add_left, hdim, Nat.succ_le_of_lt, and_self, ↓reduceDIte, hsymm2, hidx_eq,
      ha2, h20, h21, h22, hrho0, hrho1, hrho2]
    rfl

/-- `topLayerStep` acts bit-for-bit identically to `dimMergeCircuit` (when `isMerge = true`) or
`dimReduceCircuit` (when `isMerge = false`) on top coordinate `⟨i - 1, _⟩`. -/
theorem twoLayerToBool_topLayerStep {n h i : ℕ} (hh : h ≤ n) (hi1 : 1 ≤ i) (him : i ≤ n - h)
    (isMerge : Bool) (S : Fin (3 ^ (n - h)) → ℕ) :
    twoLayerToBool hh (topLayerStep isMerge (n - h) i S) =
      (if isMerge then dimMergeCircuit n ⟨i - 1, by omega⟩
       else dimReduceCircuit n ⟨i - 1, by omega⟩).eval Boolean.interpretation
        (twoLayerToBool hh S) := by
  funext k
  have hk : k = rho n ((rho n).symm k) := (Equiv.apply_symm_apply (rho n) k).symm
  rw [hk]
  let u := (rho n).symm k
  have hu : u = concatMinterm hh (splitTop hh u) (splitBottom hh u) :=
    (concatMinterm_split hh u).symm
  let a := splitTop hh u
  let b := splitBottom hh u
  let idxTop : Fin (n - h) := ⟨i - 1, by omega⟩
  let idxN : Fin n := ⟨i - 1, by omega⟩
  have ha_eq : u idxN = a idxTop := rfl
  have hupd0 : Function.update u idxN .zero =
    concatMinterm hh (Function.update a idxTop .zero) b := by
    conv_lhs => rw [hu]
    exact (concatMinterm_update_top hh a b idxTop .zero).symm
  have hupd1 : Function.update u idxN .one =
    concatMinterm hh (Function.update a idxTop .one) b := by
    conv_lhs => rw [hu]
    exact (concatMinterm_update_top hh a b idxTop .one).symm
  have hupds : Function.update u idxN .star =
    concatMinterm hh (Function.update a idxTop .star) b := by
    conv_lhs => rw [hu]
    exact (concatMinterm_update_top hh a b idxTop .star).symm
  change twoLayerToBool hh (topLayerStep isMerge (n - h) i S) (rho n u) =
    (if isMerge then dimMergeCircuit n ⟨i - 1, by omega⟩
     else dimReduceCircuit n ⟨i - 1, by omega⟩).eval Boolean.interpretation
      (twoLayerToBool hh S) (rho n u)
  conv_lhs => rw [hu, twoLayerToBool_rho_concat]
  unfold topLayerStep
  simp only [hi1, him, and_self, ↓reduceDIte, Equiv.symm_apply_apply]
  cases isMerge with
  | true =>
    simp only [↓reduceIte, wordMerge]
    rw [eval_dimMergeCircuit, hu, twoLayerToBool_rho_concat, ← hu, hupd0, hupd1,
      twoLayerToBool_rho_concat, twoLayerToBool_rho_concat]
    change (match a idxTop with
      | .zero => S (rho (n - h) (Function.update a idxTop .zero))
      | .one => S (rho (n - h) (Function.update a idxTop .one))
      | .star => S (rho (n - h) (Function.update a idxTop .star)) |||
          (S (rho (n - h) (Function.update a idxTop .zero)) &&&
           S (rho (n - h) (Function.update a idxTop .one)))).testBit (rhoVal b) =
      if a idxTop = .star then
        ((S (rho (n - h) a)).testBit (rhoVal b) ||
          ((S (rho (n - h) (Function.update a idxTop .zero))).testBit (rhoVal b) &&
           (S (rho (n - h) (Function.update a idxTop .one))).testBit (rhoVal b)))
      else (S (rho (n - h) a)).testBit (rhoVal b)
    cases hai : a idxTop with
    | zero =>
      have h0 : Function.update a idxTop .zero = a := Function.update_eq_self_iff.mpr hai.symm
      simp [h0]
    | one =>
      have h1 : Function.update a idxTop .one = a := Function.update_eq_self_iff.mpr hai.symm
      simp [h1]
    | star =>
      have hs : Function.update a idxTop .star = a := Function.update_eq_self_iff.mpr hai.symm
      simp [hs, Nat.testBit_or, Nat.testBit_and]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, wordReduce]
    rw [eval_dimReduceCircuit, hu, twoLayerToBool_rho_concat, ← hu, hupds,
      twoLayerToBool_rho_concat]
    change (match a idxTop with
      | .zero => S (rho (n - h) (Function.update a idxTop .zero)) ^^^
          (S (rho (n - h) (Function.update a idxTop .zero)) &&&
           S (rho (n - h) (Function.update a idxTop .star)))
      | .one => S (rho (n - h) (Function.update a idxTop .one)) ^^^
          (S (rho (n - h) (Function.update a idxTop .one)) &&&
           S (rho (n - h) (Function.update a idxTop .star)))
      | .star => S (rho (n - h) (Function.update a idxTop .star))).testBit (rhoVal b) =
      if a idxTop = .star then (S (rho (n - h) a)).testBit (rhoVal b)
      else ((S (rho (n - h) a)).testBit (rhoVal b) &&
        !(S (rho (n - h) (Function.update a idxTop .star))).testBit (rhoVal b))
    cases hai : a idxTop with
    | zero =>
      have h0 : Function.update a idxTop .zero = a := Function.update_eq_self_iff.mpr hai.symm
      simp only [reduceCtorEq, ↓reduceIte]
      rw [h0, testBit_xor_and]
    | one =>
      have h1 : Function.update a idxTop .one = a := Function.update_eq_self_iff.mpr hai.symm
      simp only [reduceCtorEq, ↓reduceIte]
      rw [h1, testBit_xor_and]
    | star =>
      have hs : Function.update a idxTop .star = a := Function.update_eq_self_iff.mpr hai.symm
      simp [hs]

/-- Applying `bottomLayerStep` to every block acts bit-for-bit identically to `dimMergeCircuit`
or `dimReduceCircuit` on bottom coordinate `⟨(n - h) + (i - 1), _⟩`. -/
theorem twoLayerToBool_bottomLayerStep {n h i : ℕ} (hh : h ≤ n) (hi1 : 1 ≤ i) (hih : i ≤ h)
    (isMerge : Bool) (S : Fin (3 ^ (n - h)) → ℕ) :
    twoLayerToBool hh (fun a ↦ bottomLayerStep isMerge h i (S a)) =
      (if isMerge then dimMergeCircuit n ⟨(n - h) + (i - 1), by omega⟩
       else dimReduceCircuit n ⟨(n - h) + (i - 1), by omega⟩).eval Boolean.interpretation
        (twoLayerToBool hh S) := by
  funext k
  have hk : k = rho n ((rho n).symm k) := (Equiv.apply_symm_apply (rho n) k).symm
  rw [hk]
  let u := (rho n).symm k
  have hu : u = concatMinterm hh (splitTop hh u) (splitBottom hh u) :=
    (concatMinterm_split hh u).symm
  let a := splitTop hh u
  let b := splitBottom hh u
  let idxBot : Fin h := ⟨i - 1, by omega⟩
  let idxN : Fin n := ⟨(n - h) + (i - 1), by omega⟩
  have hupd0 : Function.update u idxN .zero =
    concatMinterm hh a (Function.update b idxBot .zero) := by
    conv_lhs => rw [hu]
    exact (concatMinterm_update_bottom hh a b idxBot .zero).symm
  have hupd1 : Function.update u idxN .one =
    concatMinterm hh a (Function.update b idxBot .one) := by
    conv_lhs => rw [hu]
    exact (concatMinterm_update_bottom hh a b idxBot .one).symm
  have hupds : Function.update u idxN .star =
    concatMinterm hh a (Function.update b idxBot .star) := by
    conv_lhs => rw [hu]
    exact (concatMinterm_update_bottom hh a b idxBot .star).symm
  have hb_idx : concatMinterm hh a b idxN = b idxBot := by
    have hge : ¬((n - h) + (i - 1) < n - h) := by omega
    simp [concatMinterm, idxN, idxBot, hge]
  change twoLayerToBool hh (fun a ↦ bottomLayerStep isMerge h i (S a)) (rho n u) =
    (if isMerge then dimMergeCircuit n ⟨(n - h) + (i - 1), by omega⟩
     else dimReduceCircuit n ⟨(n - h) + (i - 1), by omega⟩).eval Boolean.interpretation
      (twoLayerToBool hh S) (rho n u)
  conv_lhs => rw [hu, twoLayerToBool_rho_concat]
  cases isMerge with
  | true =>
    simp only [↓reduceIte]
    rw [eval_dimMergeCircuit, hu, twoLayerToBool_rho_concat, ← hu, hupd0, hupd1,
      twoLayerToBool_rho_concat, twoLayerToBool_rho_concat, hu, hb_idx]
    simp only [splitTop_concatMinterm, splitBottom_concatMinterm]
    exact testBit_bottomLayerStep_merge hi1 hih (S (rho (n - h) a)) b
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_dimReduceCircuit, hu, twoLayerToBool_rho_concat, ← hu, hupds,
      twoLayerToBool_rho_concat, hu, hb_idx]
    simp only [splitTop_concatMinterm, splitBottom_concatMinterm]
    exact testBit_bottomLayerStep_reduce hi1 hih (S (rho (n - h) a)) b

/-- Full top-layer pass over dimensions `1, ..., m` (Algorithm 4 lines 856–864). -/
@[expose]
def topLayerPass (isMerge : Bool) (m : ℕ) (S : Fin (3 ^ m) → ℕ) : Fin (3 ^ m) → ℕ :=
  ((List.range m).map (· + 1)).foldl (fun st i ↦ topLayerStep isMerge m i st) S

/-- Full bottom-layer pass over dimensions `1, ..., h` on a single block
(Algorithm 4 lines 867–876). -/
@[expose]
def bottomLayerBlockPass (isMerge : Bool) (h : ℕ) (v : ℕ) : ℕ :=
  ((List.range h).map (· + 1)).foldl (fun acc i ↦ bottomLayerStep isMerge h i acc) v

/-- Full bottom-layer pass across all `3^(n - h)` blocks (Algorithm 4 lines 866–877). -/
@[expose]
def bottomLayerPass (isMerge : Bool) (m h : ℕ) (S : Fin (3 ^ m) → ℕ) : Fin (3 ^ m) → ℕ :=
  fun a ↦ bottomLayerBlockPass isMerge h (S a)

/-- **Algorithm 4** (, `main.tex:837-902`) functional model in the
two-layer representation: Load → Top Merge → Bottom Merge → Top Reduce → Bottom Reduce. -/
@[expose]
def bitsliceDenseQMC {n h : ℕ} (hh : h ≤ n) (f : Cslib.BooleanFunction n) :
    Fin (3 ^ (n - h)) → ℕ :=
  let s0 := boolToTwoLayer hh (supportIndicator f)
  let s1 := topLayerPass true (n - h) s0
  let s2 := bottomLayerPass true (n - h) h s1
  let s3 := topLayerPass false (n - h) s2
  bottomLayerPass false (n - h) h s3

/-- Section 6 optimized variant (`main.tex:936`) fusing the bottom-layer Merge and Reduce passes
before running the top-layer Reduce pass. -/
@[expose]
def bitsliceDenseQMCFused {n h : ℕ} (hh : h ≤ n) (f : Cslib.BooleanFunction n) :
    Fin (3 ^ (n - h)) → ℕ :=
  let s0 := boolToTwoLayer hh (supportIndicator f)
  let s1 := topLayerPass true (n - h) s0
  let s2 := fun a ↦ bottomLayerBlockPass false h (bottomLayerBlockPass true h (s1 a))
  topLayerPass false (n - h) s2

private def topCoords {n h : ℕ} (hh : h ≤ n) : List (Fin n) :=
  (List.finRange (n - h)).map fun i ↦ ⟨i.val, by omega⟩

private def bottomCoords {n h : ℕ} (hh : h ≤ n) : List (Fin n) :=
  (List.finRange h).map fun j ↦ ⟨(n - h) + j.val, by omega⟩

private theorem twoLayerToBool_topLayerPass {n h : ℕ} (hh : h ≤ n) (isMerge : Bool)
    (S : Fin (3 ^ (n - h)) → ℕ) :
    twoLayerToBool hh (topLayerPass isMerge (n - h) S) =
      (if isMerge then mergeDimListCircuit n (topCoords hh)
       else reduceDimListCircuit n (topCoords hh)).eval Boolean.interpretation
        (twoLayerToBool hh S) := by
  unfold topLayerPass topCoords
  have hgen : ∀ (k : ℕ) (hk : k ≤ n - h) (st : Fin (3 ^ (n - h)) → ℕ),
      twoLayerToBool hh (((List.range k).map (· + 1)).foldl
        (fun acc i ↦ topLayerStep isMerge (n - h) i acc) st) =
      (if isMerge then mergeDimListCircuit n
          ((List.range k).attach.map fun ⟨i, hi⟩ ↦ ⟨i, by have := List.mem_range.mp hi; omega⟩)
       else reduceDimListCircuit n
          ((List.range k).attach.map
            fun ⟨i, hi⟩ ↦ ⟨i, by have := List.mem_range.mp hi; omega⟩)).eval
        Boolean.interpretation (twoLayerToBool hh st) := by
    intro k
    induction k with
    | zero =>
      intro _ st
      cases isMerge
      · simp only [Bool.false_eq_true, ↓reduceIte, List.range_zero, List.map_nil, List.foldl_nil,
          List.attach_nil, eval_reduceDimListCircuit_nil]
      · simp only [↓reduceIte, List.range_zero, List.map_nil, List.foldl_nil,
          List.attach_nil, eval_mergeDimListCircuit_nil]
    | succ k ih =>
      intro hk st
      conv_lhs => rw [List.range_succ, List.map_append, List.foldl_append]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      rw [twoLayerToBool_topLayerStep hh (by omega) hk isMerge, ih (Nat.le_of_succ_le hk) st]
      have hlist : ((List.range (k + 1)).attach.map fun ⟨i, hi⟩ ↦
            (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin n)) =
          ((List.range k).attach.map fun ⟨i, hi⟩ ↦
            (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin n)) ++ [⟨k, by omega⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.length_map, List.length_attach, List.length_range] at h1
          by_cases hlt : idx < k
          · simp [List.getElem_append_left, hlt]
          · have heq : idx = k := by omega
            subst heq
            simp [List.getElem_append_right]
      rw [hlist]
      cases isMerge
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_reduceDimListCircuit_append,
          eval_reduceDimListCircuit_singleton, Nat.add_sub_cancel]
      · simp only [↓reduceIte, eval_mergeDimListCircuit_append,
          eval_mergeDimListCircuit_singleton, Nat.add_sub_cancel]
  have hfin : ((List.range (n - h)).attach.map fun ⟨i, hi⟩ ↦
        (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin n)) =
      (List.finRange (n - h)).map fun i ↦ ⟨i.val, by omega⟩ := by
    apply List.ext_getElem <;> simp
  rw [hgen (n - h) (le_refl _) S, hfin]

private theorem twoLayerToBool_bottomLayerPass {n h : ℕ} (hh : h ≤ n) (isMerge : Bool)
    (S : Fin (3 ^ (n - h)) → ℕ) :
    twoLayerToBool hh (bottomLayerPass isMerge (n - h) h S) =
      (if isMerge then mergeDimListCircuit n (bottomCoords hh)
       else reduceDimListCircuit n (bottomCoords hh)).eval Boolean.interpretation
        (twoLayerToBool hh S) := by
  unfold bottomLayerPass bottomLayerBlockPass bottomCoords
  have hgen : ∀ (k : ℕ) (hk : k ≤ h) (st : Fin (3 ^ (n - h)) → ℕ),
      twoLayerToBool hh (fun a ↦ ((List.range k).map (· + 1)).foldl
        (fun acc i ↦ bottomLayerStep isMerge h i acc) (st a)) =
      (if isMerge then mergeDimListCircuit n
          ((List.range k).attach.map fun ⟨i, hi⟩ ↦
            ⟨(n - h) + i, by have := List.mem_range.mp hi; omega⟩)
       else reduceDimListCircuit n
          ((List.range k).attach.map fun ⟨i, hi⟩ ↦
            ⟨(n - h) + i, by have := List.mem_range.mp hi; omega⟩)).eval
        Boolean.interpretation (twoLayerToBool hh st) := by
    intro k
    induction k with
    | zero =>
      intro _ st
      cases isMerge
      · simp only [Bool.false_eq_true, ↓reduceIte, List.range_zero, List.map_nil, List.foldl_nil,
          List.attach_nil, eval_reduceDimListCircuit_nil]
      · simp only [↓reduceIte, List.range_zero, List.map_nil, List.foldl_nil,
          List.attach_nil, eval_mergeDimListCircuit_nil]
    | succ k ih =>
      intro hk st
      have hfold : (fun a ↦ ((List.range (k + 1)).map (· + 1)).foldl
          (fun acc i ↦ bottomLayerStep isMerge h i acc) (st a)) =
          (fun a ↦ bottomLayerStep isMerge h (k + 1)
            (((List.range k).map (· + 1)).foldl
              (fun acc i ↦ bottomLayerStep isMerge h i acc) (st a))) := by
        funext a
        rw [List.range_succ, List.map_append, List.foldl_append]
        simp
      rw [hfold, twoLayerToBool_bottomLayerStep hh (by omega) hk isMerge,
        ih (Nat.le_of_succ_le hk) st]
      have hlist : ((List.range (k + 1)).attach.map fun ⟨i, hi⟩ ↦
            (⟨(n - h) + i, by have := List.mem_range.mp hi; omega⟩ : Fin n)) =
          ((List.range k).attach.map fun ⟨i, hi⟩ ↦
            (⟨(n - h) + i, by have := List.mem_range.mp hi; omega⟩ : Fin n)) ++
            [⟨(n - h) + k, by omega⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.length_map, List.length_attach, List.length_range] at h1
          by_cases hlt : idx < k
          · simp [List.getElem_append_left, hlt]
          · have heq : idx = k := by omega
            subst heq
            simp [List.getElem_append_right]
      rw [hlist]
      cases isMerge
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_reduceDimListCircuit_append,
          eval_reduceDimListCircuit_singleton, Nat.add_sub_cancel]
      · simp only [↓reduceIte, eval_mergeDimListCircuit_append,
          eval_mergeDimListCircuit_singleton, Nat.add_sub_cancel]
  have hfin : ((List.range h).attach.map fun ⟨i, hi⟩ ↦
        (⟨(n - h) + i, by have := List.mem_range.mp hi; omega⟩ : Fin n)) =
      (List.finRange h).map fun j ↦ ⟨(n - h) + j.val, by omega⟩ := by
    apply List.ext_getElem <;> simp
  rw [hgen h (le_refl _) S, hfin]

private theorem mem_topCoords_append_bottomCoords {n h : ℕ} (hh : h ≤ n) (i : Fin n) :
    i ∈ topCoords hh ++ bottomCoords hh := by
  rw [List.mem_append]
  by_cases hi : i.val < n - h
  · left
    simp only [topCoords, List.mem_map, List.mem_finRange, true_and]
    exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  · right
    simp only [bottomCoords, List.mem_map, List.mem_finRange, true_and]
    exact ⟨⟨i.val - (n - h), by omega⟩, Fin.ext (by dsimp only; omega)⟩

/-- **Correctness of Algorithm 4** (, `main.tex:837-902`):
for every `h ≤ n` and every `f : Cslib.BooleanFunction n`, the two-layer bit-sliced output
`bitsliceDenseQMC hh f` encodes the exact indicator vector of all prime implicants of `f`. -/
theorem bitsliceDenseQMC_correct {n h : ℕ} (hh : h ≤ n) (f : Cslib.BooleanFunction n) :
    twoLayerToBool hh (bitsliceDenseQMC hh f) = primeImplicantIndicator f := by
  unfold bitsliceDenseQMC
  dsimp only
  rw [twoLayerToBool_bottomLayerPass hh false, twoLayerToBool_topLayerPass hh false,
    twoLayerToBool_bottomLayerPass hh true, twoLayerToBool_topLayerPass hh true,
    twoLayerToBool_boolToTwoLayer]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← eval_mergeDimListCircuit_append, ← eval_reduceDimListCircuit_append, ← Circuit.eval_comp]
  exact mergeReduce_any_coord_order (topCoords hh ++ bottomCoords hh)
    (topCoords hh ++ bottomCoords hh) (mem_topCoords_append_bottomCoords hh)
    (mem_topCoords_append_bottomCoords hh) f

/-- Bit-level corollary of Algorithm 4 correctness: bit `ρ(b)` of block `ρ(a)` equals `1` iff
`a || b` is a prime implicant of `f`. -/
theorem testBit_bitsliceDenseQMC {n h : ℕ} (hh : h ≤ n) (f : Cslib.BooleanFunction n)
    (a : Minterm (n - h)) (b : Minterm h) :
    (bitsliceDenseQMC hh f (rho (n - h) a)).testBit (rhoVal b) =
      decide (IsPrimeImplicant f (concatMinterm hh a b)) := by
  rw [← twoLayerToBool_rho_concat hh, bitsliceDenseQMC_correct, primeImplicantIndicator_rho]

/-- **Correctness of Section 6 bottom-layer fusion** (`main.tex:936`): swapping the top and bottom
`Reduce` layers and fusing the bottom `Merge` and `Reduce` passes computes the exact same prime
implicants of `f`. -/
theorem bitsliceDenseQMC_fused_correct {n h : ℕ} (hh : h ≤ n) (f : Cslib.BooleanFunction n) :
    twoLayerToBool hh (bitsliceDenseQMCFused hh f) = primeImplicantIndicator f := by
  unfold bitsliceDenseQMCFused
  dsimp only
  have hbot : (fun a ↦ bottomLayerBlockPass false h
      (bottomLayerBlockPass true h (topLayerPass true (n - h)
        (boolToTwoLayer hh (supportIndicator f)) a))) =
      bottomLayerPass false (n - h) h
        (bottomLayerPass true (n - h) h
          (topLayerPass true (n - h) (boolToTwoLayer hh (supportIndicator f)))) := rfl
  rw [hbot, twoLayerToBool_topLayerPass hh false, twoLayerToBool_bottomLayerPass hh false,
    twoLayerToBool_bottomLayerPass hh true, twoLayerToBool_topLayerPass hh true,
    twoLayerToBool_boolToTwoLayer]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← eval_mergeDimListCircuit_append, ← eval_reduceDimListCircuit_append, ← Circuit.eval_comp]
  exact mergeReduce_any_coord_order (topCoords hh ++ bottomCoords hh)
    (bottomCoords hh ++ topCoords hh) (mem_topCoords_append_bottomCoords hh)
    (fun i ↦ by
      have h := mem_topCoords_append_bottomCoords hh i
      simp only [List.mem_append] at h ⊢
      exact h.symm) f

/-- `topLayerStep` preserves any uniform word-size bound `< 2^K`. -/
theorem topLayerStep_lt {m i K : ℕ} (isMerge : Bool) {S : Fin (3 ^ m) → ℕ}
    (hS : ∀ k, S k < 2 ^ K) (k : Fin (3 ^ m)) :
    topLayerStep isMerge m i S k < 2 ^ K := by
  unfold topLayerStep
  by_cases h : 1 ≤ i ∧ i ≤ m
  · simp only [h.1, h.2, and_self, ↓reduceDIte]
    cases isMerge
    · simp only [Bool.false_eq_true, ↓reduceIte, wordReduce]
      cases ((rho m).symm k ⟨i - 1, by omega⟩)
      · exact xor_and_lt (hS _)
      · exact xor_and_lt (hS _)
      · exact hS _
    · simp only [↓reduceIte, wordMerge]
      cases ((rho m).symm k ⟨i - 1, by omega⟩)
      · exact hS _
      · exact hS _
      · exact or_and_lt (hS _) (hS _) (hS _)
  · simp only [h, ↓reduceDIte]
    exact hS k

/-- `topLayerPass` preserves any uniform word-size bound `< 2^K`. -/
theorem topLayerPass_lt {m K : ℕ} (isMerge : Bool) {S : Fin (3 ^ m) → ℕ}
    (hS : ∀ k, S k < 2 ^ K) (k : Fin (3 ^ m)) :
    topLayerPass isMerge m S k < 2 ^ K := by
  unfold topLayerPass
  have hfold : ∀ (ls : List ℕ) (st : Fin (3 ^ m) → ℕ), (∀ j, st j < 2 ^ K) →
      ∀ j, (ls.foldl (fun acc i ↦ topLayerStep isMerge m i acc) st) j < 2 ^ K := by
    intro ls
    induction ls with
    | nil => intro st hst j; exact hst j
    | cons i ls ih =>
      intro st hst j
      exact ih _ (fun a ↦ topLayerStep_lt isMerge hst a) j
  exact hfold _ S hS k

/-- `bottomLayerBlockPass` preserves the `3^h`-bit block bound `< 2^(3^h)`. -/
theorem bottomLayerBlockPass_lt {h : ℕ} (isMerge : Bool) {v : ℕ} (hv : v < 2 ^ (3 ^ h)) :
    bottomLayerBlockPass isMerge h v < 2 ^ (3 ^ h) := by
  unfold bottomLayerBlockPass
  have hfold : ∀ (ls : List ℕ) (acc : ℕ), (∀ i ∈ ls, 1 ≤ i ∧ i ≤ h) → acc < 2 ^ (3 ^ h) →
      ls.foldl (fun x i ↦ bottomLayerStep isMerge h i x) acc < 2 ^ (3 ^ h) := by
    intro ls
    induction ls with
    | nil => intro acc _ hacc; exact hacc
    | cons i ls ih =>
      intro acc hls _
      have hi := hls i (by simp)
      exact ih _ (fun j hj ↦ hls j (by simp [hj])) (bottomLayerStep_lt hi.1 hi.2 isMerge acc)
  refine hfold _ v (fun i hi ↦ ?_) hv
  simp only [List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  omega

/-- `bottomLayerPass` preserves the `3^h`-bit block bound `< 2^(3^h)`. -/
theorem bottomLayerPass_lt {m h : ℕ} (isMerge : Bool) {S : Fin (3 ^ m) → ℕ}
    (hS : ∀ k, S k < 2 ^ (3 ^ h)) (k : Fin (3 ^ m)) :
    bottomLayerPass isMerge m h S k < 2 ^ (3 ^ h) :=
  bottomLayerBlockPass_lt isMerge (hS k)

end Papers.arxiv_2302_10083
