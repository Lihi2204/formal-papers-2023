module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Saha, Om Khanna, "Intermediate-qudit
   assisted Improved quantum algorithm for string matching with an Advanced Decomposition of
   Fredkin gate", arXiv:2304.03050, https://arxiv.org/abs/2304.03050. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03050.QuditGates
import Mathlib.Tactic.FinCases

/-!
# Controlled Cyclic Shift via Parallel Intermediate-Qutrit Fredkin Gates

Formalizes Step 3 of the quantum string-matching algorithm (§3.2, `main.tex:362-377`,
Fig. 6) of Amit Saha and Om Khanna (`arXiv:2304.03050`):

## Main definitions

* `shiftStringLeft`: cyclic left shift `i ↦ t ((i + k) mod N)` on strings of length `N`.
* `indexVal`, `indexEquiv`: binary encoding equivalence `(Fin n → Bool) ≃ Fin (2 ^ n)`.
* `reflZero`, `reflShift`, `involutionPairs`: two-reflection parallel SWAP decomposition of any
  cyclic left shift `shiftStringLeft r` on `Fin N` into at most two disjoint swap layers of
  size `≤ N / 2` (total swaps `≤ N - 1`).
* `fanoutTreeCircuit`: balanced binary CNOT fan-out tree copying one control qubit to `a` clean
  ancillas in parallel depth `≤ Nat.clog 2 (a + 1)` using exactly `a` binary CNOTs and `0` T gates.
* `parallelFredkinCircuit`: parallel layer of pairwise-disjoint intermediate-qutrit Fredkin gates
  of depth `≤ 5` (`0` T gates).
* `controlledCyclicShiftCircuit`: full controlled cyclic shift mapping
  `|k⟩|t⟩|0^{⌊N/2⌋}⟩ ↦ |k⟩|S^k t⟩|0^{⌊N/2⌋}⟩` in depth `≤ n * (2 * Nat.clog 2 (N / 2 + 1) + 10)`,
  with `⌊N/2⌋` ancillas and `0` T gates.
* `halvingShift8`: explicit 3-layer (`4 + 2 + 1 = 7` swaps) halving cyclic shift on `N = 8`
  (Fig. 6, `main.tex:371-376, 421-447`).

## Main results

* `reflShift_comp_reflZero`: `(t ∘ reflShift N hN r) ∘ reflZero N hN = shiftStringLeft r t`.
* `involutionPairs_reflShift_add_reflZero_le`: total swaps across both layers `≤ N - 1`.
* `fanoutTreeCircuit_eval_ket`, `fanoutTreeCircuit_depth_le`, `fanoutTreeCircuit_cnotCount`:
  exact fan-out semantics, logarithmic depth, and exact CNOT count.
* `controlledCyclicShift_eval_ket`, `controlledCyclicShift_depth_le`,
  `controlledCyclicShift_tGateCount`: exact ket evolution, `O(n log N)` parallel depth, and zero T
  gates for the controlled cyclic shift operator.
* `halvingShift8_eq_shiftStringLeft_one`: exact verification of the 3-layer halving shift for
  `N = 8`.
-/

public section

namespace Papers.arxiv_2304_03050

open Finset Cslib.Quantum

/-! ### 1. Cyclic Left Shifts and Binary Index Encoding -/

/-- Cyclic left shift of a length-`N` string `t` by `k` positions:
`(shiftStringLeft k t) i = t ((i + k) mod N)`. -/
def shiftStringLeft {α : Type*} {N : ℕ} (k : ℕ) (t : Fin N → α) : Fin N → α :=
  fun i ↦ t ⟨(i.val + k) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

@[simp]
theorem shiftStringLeft_zero {α : Type*} {N : ℕ} (t : Fin N → α) :
    shiftStringLeft 0 t = t := by
  funext i
  simp [shiftStringLeft, Nat.mod_eq_of_lt i.isLt]

theorem shiftStringLeft_add {α : Type*} {N : ℕ} (k₁ k₂ : ℕ) (t : Fin N → α) :
    shiftStringLeft k₂ (shiftStringLeft k₁ t) = shiftStringLeft (k₁ + k₂) t := by
  funext i
  simp only [shiftStringLeft]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.mod_add_mod]
  simp [Nat.add_comm, Nat.add_left_comm]

theorem shiftStringLeft_apply_no_wrap {α : Type*} {N : ℕ} (k : ℕ) (t : Fin N → α)
    (i : Fin N) (h : i.val + k < N) :
    shiftStringLeft k t i = t ⟨i.val + k, h⟩ := by
  simp only [shiftStringLeft]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt h)

/-- Unsigned integer value of an `n`-bit little-endian index register `k : Fin n → Bool`. -/
def indexVal {n : ℕ} (k : Fin n → Bool) : ℕ :=
  ∑ j : Fin n, if k j then 2 ^ j.val else 0

theorem indexVal_lt {n : ℕ} (k : Fin n → Bool) : indexVal k < 2 ^ n := by
  induction n with
  | zero => simp [indexVal]
  | succ n ih =>
    unfold indexVal
    rw [Fin.sum_univ_castSucc]
    have hlt : (∑ i : Fin n, if k i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ n := by
      simpa [indexVal] using ih (fun i ↦ k i.castSucc)
    have hlast : (if k (Fin.last n) then 2 ^ (Fin.last n).val else 0) ≤ 2 ^ n := by
      simp only [Fin.val_last]; split_ifs <;> omega
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    omega

@[simp]
theorem indexVal_zero (k : Fin 0 → Bool) : indexVal k = 0 := by
  simp [indexVal]

/-- Inductive bit-splitting recurrence for `indexVal`. -/
theorem indexVal_succ {n : ℕ} (k : Fin (n + 1) → Bool) :
    indexVal k = indexVal (fun i : Fin n ↦ k i.castSucc) +
      if k (Fin.last n) then 2 ^ n else 0 := by
  unfold indexVal
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last]

/-- Bit-extraction inverse of `indexVal`. -/
def bitsOfFin {n : ℕ} (m : Fin (2 ^ n)) : Fin n → Bool :=
  fun j ↦ Nat.testBit m.val j.val

private theorem indexVal_bitsOfFin_aux :
    ∀ (n m : ℕ), m < 2 ^ n →
      (∑ j : Fin n, if Nat.testBit m j.val then 2 ^ j.val else 0) = m := by
  intro n
  induction n with
  | zero => intro m hm; simp at hm; simp [hm]
  | succ n ih =>
    intro m hm
    rw [Fin.sum_univ_castSucc]
    have hlow : (∑ i : Fin n, if Nat.testBit m i.castSucc.val then 2 ^ i.castSucc.val else 0) =
        m % 2 ^ n := by
      have hmod_lt : m % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
      calc
        (∑ i : Fin n, if Nat.testBit m i.castSucc.val then 2 ^ i.castSucc.val else 0)
            = ∑ i : Fin n, if Nat.testBit (m % 2 ^ n) i.val then 2 ^ i.val else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Fin.val_castSucc, Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
        _ = m % 2 ^ n := ih (m % 2 ^ n) hmod_lt
    rw [hlow]
    simp only [Fin.val_last]
    have htop : Nat.testBit m n = decide (2 ^ n ≤ m) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt2 : m / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]
        simpa [pow_succ, Nat.mul_comm] using hm
      by_cases hge : 2 ^ n ≤ m
      · have hpos : 1 ≤ m / 2 ^ n := Nat.div_pos hge (Nat.two_pow_pos n)
        have h1 : m / 2 ^ n = 1 := by omega
        simp [h1, hge]
      · have h0 : m / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
        simp [h0, hge]
    rw [htop]
    by_cases hge : 2 ^ n ≤ m
    · have hmod : m % 2 ^ n = m - 2 ^ n := by
        have hlt2 : m < 2 ^ n + 2 ^ n := by rw [pow_succ] at hm; omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      simp only [hge, decide_true, ↓reduceIte, hmod]
      omega
    · have hmod : m % 2 ^ n = m := Nat.mod_eq_of_lt (by omega)
      simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, hmod, add_zero]

private theorem testBit_indexVal :
    ∀ {n : ℕ} (k : Fin n → Bool) (j : Fin n),
      Nat.testBit (indexVal k) j.val = k j := by
  intro n
  induction n with
  | zero => intro _ j; exact Fin.elim0 j
  | succ n ih =>
    intro k j
    have hsplit : indexVal k =
        indexVal (fun i : Fin n ↦ k i.castSucc) + if k (Fin.last n) then 2 ^ n else 0 := by
      unfold indexVal
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_last]
    rw [hsplit]
    have hlt : indexVal (fun i : Fin n ↦ k i.castSucc) < 2 ^ n := indexVal_lt _
    by_cases hj : j.val < n
    · let j' : Fin n := ⟨j.val, hj⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      cases hk : k (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        simpa [j', hcast] using ih (fun i ↦ k i.castSucc) j'
      · simp only [↓reduceIte]
        have hmod : (indexVal (fun i : Fin n ↦ k i.castSucc) + 2 ^ n) % 2 ^ n =
            indexVal (fun i : Fin n ↦ k i.castSucc) := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have htb : Nat.testBit (indexVal (fun i : Fin n ↦ k i.castSucc) + 2 ^ n) j.val =
            Nat.testBit (indexVal (fun i : Fin n ↦ k i.castSucc)) j.val := by
          calc
            Nat.testBit (indexVal (fun i : Fin n ↦ k i.castSucc) + 2 ^ n) j.val
                = Nat.testBit
                    ((indexVal (fun i : Fin n ↦ k i.castSucc) + 2 ^ n) % 2 ^ n) j.val := by
                  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
            _ = Nat.testBit (indexVal (fun i : Fin n ↦ k i.castSucc)) j.val := by rw [hmod]
        rw [htb]
        simpa [j', hcast] using ih (fun i ↦ k i.castSucc) j'
    · have hjeq : j = Fin.last n := Fin.ext (by simp; omega)
      subst hjeq
      simp only [Fin.val_last]
      cases hk : k (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
        simp
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (indexVal (fun i : Fin n ↦ k i.castSucc) + 2 ^ n) / 2 ^ n = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt]
        simp [hdiv]

/-- Canonical binary encoding equivalence between `n`-qubit basis states and `Fin (2 ^ n)`. -/
def indexEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun k := ⟨indexVal k, indexVal_lt k⟩
  invFun m := bitsOfFin m
  left_inv k := funext fun j ↦ testBit_indexVal k j
  right_inv m := Fin.ext (indexVal_bitsOfFin_aux n m.val m.isLt)

@[simp]
theorem indexEquiv_apply_val {n : ℕ} (k : Fin n → Bool) :
    (indexEquiv n k).val = indexVal k := by rfl

/-! ### 2. Two-Reflection Parallel SWAP Decomposition of Arbitrary Cyclic Shifts -/

/-- Reflection involution `i ↦ (-i) mod N` on `Fin N` (`1 ≤ N`), fixing `0`. -/
def reflZero (N : ℕ) (hN : 1 ≤ N) (i : Fin N) : Fin N :=
  ⟨(N - i.val) % N, Nat.mod_lt _ (by omega)⟩

/-- Shifted reflection involution `i ↦ (r - i) mod N` on `Fin N` (`1 ≤ N`). -/
def reflShift (N : ℕ) (hN : 1 ≤ N) (r : ℕ) (i : Fin N) : Fin N :=
  ⟨(r % N + (N - i.val) % N) % N, Nat.mod_lt _ (by omega)⟩

theorem reflZero_involutive (N : ℕ) (hN : 1 ≤ N) : Function.Involutive (reflZero N hN) := by
  intro i
  apply Fin.ext
  dsimp only [reflZero]
  by_cases hi : i.val = 0
  · simp [hi]
  · have hlt : N - i.val < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : N - (N - i.val) = i.val := by omega
    rw [hsub, Nat.mod_eq_of_lt i.isLt]

theorem reflZero_zero (N : ℕ) (hN : 1 ≤ N) :
    reflZero N hN ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext
  simp [reflZero]

theorem reflShift_involutive (N : ℕ) (hN : 1 ≤ N) (r : ℕ) :
    Function.Involutive (reflShift N hN r) := by
  intro i
  apply Fin.ext
  dsimp only [reflShift]
  set r' := r % N
  have hr' : r' < N := Nat.mod_lt r (by omega)
  by_cases hi : i.val = 0
  · simp only [hi, Nat.sub_zero, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hr']
    by_cases hr0 : r' = 0
    · simp [hr0]
    · have h1 : N - r' < N := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : r' + (N - r') = N := by omega
      rw [h2, Nat.mod_self]
  · have h1 : N - i.val < N := by omega
    rw [Nat.mod_eq_of_lt h1]
    by_cases hsum : r' + (N - i.val) < N
    · rw [Nat.mod_eq_of_lt hsum]
      have h2 : N - (r' + (N - i.val)) < N := by omega
      rw [Nat.mod_eq_of_lt h2]
      have h3 : r' + (N - (r' + (N - i.val))) = i.val := by omega
      rw [h3, Nat.mod_eq_of_lt i.isLt]
    · have hsum2 : r' + (N - i.val) - N < N := by omega
      have hmod : (r' + (N - i.val)) % N = r' + (N - i.val) - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsum2]
      rw [hmod]
      by_cases hz : r' + (N - i.val) - N = 0
      · rw [hz, Nat.sub_zero, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hr']
        omega
      · have h2 : N - (r' + (N - i.val) - N) < N := by omega
        rw [Nat.mod_eq_of_lt h2]
        have h3 : r' + (N - (r' + (N - i.val) - N)) = N + i.val := by omega
        rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]

/-- Key algebraic identity: composing `reflShift N hN r` with `reflZero N hN` yields the cyclic
left shift by `r` modulo `N`. -/
theorem reflShift_reflZero_eq (N : ℕ) (hN : 1 ≤ N) (r : ℕ) (i : Fin N) :
    reflShift N hN r (reflZero N hN i) = ⟨(i.val + r) % N, Nat.mod_lt _ (by omega)⟩ := by
  apply Fin.ext
  dsimp only [reflShift, reflZero]
  have hrev : (N - (N - i.val) % N) % N = i.val := by
    have h := congrArg Fin.val (reflZero_involutive N hN i)
    simpa [reflZero] using h
  rw [hrev, Nat.mod_add_mod, Nat.add_comm]

theorem reflShift_comp_reflZero {α : Type*} {N : ℕ} (hN : 1 ≤ N) (r : ℕ) (t : Fin N → α) :
    (t ∘ reflShift N hN r) ∘ reflZero N hN = shiftStringLeft r t := by
  funext i
  simp only [Function.comp_apply, reflShift_reflZero_eq, shiftStringLeft]

/-- List of disjoint swap pairs `(a, σ a)` with `a < σ a` decomposing an involution `σ`. -/
def involutionPairs {N : ℕ} (σ : Fin N → Fin N) : List (Fin N × Fin N) :=
  ((List.finRange N).filter (fun i ↦ decide (i.val < (σ i).val))).map (fun i ↦ (i, σ i))

/-- Pairwise wire disjointness predicate for a list of swap pairs on `Fin N`. -/
def SwapPairsDisjoint {N : ℕ} (pairs : List (Fin N × Fin N)) : Prop :=
  (∀ p ∈ pairs, p.1 ≠ p.2) ∧
    pairs.Pairwise (fun p₁ p₂ ↦ p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2)

/-- Sequential execution of a list of swap pairs on a string `t : Fin N → α`. -/
def applySwapPairs {α : Type*} {N : ℕ} : List (Fin N × Fin N) → (Fin N → α) → Fin N → α
  | [], t => t
  | (a, b) :: ps, t =>
    applySwapPairs ps (fun i ↦ if i = a then t b else if i = b then t a else t i)

theorem involutionPairs_disjoint {N : ℕ} {σ : Fin N → Fin N} (hσ : Function.Involutive σ) :
    SwapPairsDisjoint (involutionPairs σ) := by
  constructor
  · intro p hp
    simp only [involutionPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hp
    rcases hp with ⟨i, hlt, rfl⟩
    intro heq
    have hv : i.val = (σ i).val := congrArg Fin.val heq
    omega
  · unfold involutionPairs
    rw [List.pairwise_map]
    have hnd : ((List.finRange N).filter (fun i ↦ decide (i.val < (σ i).val))).Pairwise (· ≠ ·) :=
      (List.nodup_finRange N).filter _
    have hlt_all : ∀ i ∈ (List.finRange N).filter (fun i ↦ decide (i.val < (σ i).val)),
        i.val < (σ i).val := by
      intro i hi
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
      exact hi
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro a b ha hb hne
    have h1 := hlt_all a ha
    have h2 := hlt_all b hb
    refine ⟨hne, ?_, ?_, ?_⟩
    · intro heq
      dsimp only at heq
      have hba : σ a = b := by rw [heq, hσ b]
      have hv1 : (σ a).val = b.val := congrArg Fin.val hba
      have hv2 : a.val = (σ b).val := congrArg Fin.val heq
      omega
    · intro heq
      dsimp only at heq
      have hab : a = σ b := by rw [← heq, hσ a]
      have hv1 : (σ a).val = b.val := congrArg Fin.val heq
      have hv2 : a.val = (σ b).val := congrArg Fin.val hab
      omega
    · intro heq
      dsimp only at heq
      exact hne (by simpa [hσ a, hσ b] using congrArg σ heq)

private theorem flatMap_pairs_nodup {N : ℕ} (pairs : List (Fin N × Fin N))
    (hdisj : SwapPairsDisjoint pairs) :
    (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    have hp_ne : p.1 ≠ p.2 := hdisj.1 p List.mem_cons_self
    have hps_disj : SwapPairsDisjoint ps :=
      ⟨fun q hq ↦ hdisj.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp hdisj.2).2⟩
    have hhead := (List.pairwise_cons.mp hdisj.2).1
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and]
    refine ⟨⟨hp_ne, fun q hq ↦ ⟨(hhead q hq).1, (hhead q hq).2.1, List.not_mem_nil⟩⟩,
      fun q hq ↦ ⟨(hhead q hq).2.2.1, (hhead q hq).2.2.2, List.not_mem_nil⟩, ih hps_disj⟩

private theorem flatMap_pairs_length {N : ℕ} (pairs : List (Fin N × Fin N)) :
    (pairs.flatMap fun p ↦ [p.1, p.2]).length = 2 * pairs.length := by
  induction pairs with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons, ih]; omega

theorem swapPairs_length_le_half {N : ℕ} (pairs : List (Fin N × Fin N))
    (hdisj : SwapPairsDisjoint pairs) :
    pairs.length ≤ N / 2 := by
  have hnd := flatMap_pairs_nodup pairs hdisj
  have hcard : (pairs.flatMap fun p ↦ [p.1, p.2]).length ≤ Fintype.card (Fin N) :=
    hnd.length_le_card
  rw [flatMap_pairs_length, Fintype.card_fin] at hcard
  omega

theorem involutionPairs_length_le_half_of_fixed {N : ℕ} {σ : Fin N → Fin N}
    (hσ : Function.Involutive σ) (p₀ : Fin N) (hfix : σ p₀ = p₀) :
    (involutionPairs σ).length ≤ (N - 1) / 2 := by
  have hdisj := involutionPairs_disjoint hσ
  have hnd := flatMap_pairs_nodup (involutionPairs σ) hdisj
  have hnotmem : p₀ ∉ (involutionPairs σ).flatMap (fun p ↦ [p.1, p.2]) := by
    simp only [List.mem_flatMap, involutionPairs, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, not_exists, not_and]
    rintro p ⟨i, hlt, rfl⟩ hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hp | hp
    · rw [← hp, hfix] at hlt; omega
    · have hi : i = p₀ := by rw [← hσ i, ← hp, hfix]
      rw [hi, hfix] at hlt; omega
  have hnd' : (p₀ :: (involutionPairs σ).flatMap (fun p ↦ [p.1, p.2])).Nodup :=
    List.nodup_cons.mpr ⟨hnotmem, hnd⟩
  have hcard := hnd'.length_le_card
  simp only [List.length_cons, flatMap_pairs_length, Fintype.card_fin] at hcard
  omega

/-- Total swap count across the two reflection layers for any shift `r` on length `N ≥ 1` is at
most `N - 1`. -/
theorem involutionPairs_reflShift_add_reflZero_le (N : ℕ) (hN : 1 ≤ N) (r : ℕ) :
    (involutionPairs (reflShift N hN r)).length + (involutionPairs (reflZero N hN)).length ≤
      N - 1 := by
  have h1 := swapPairs_length_le_half _ (involutionPairs_disjoint (reflShift_involutive N hN r))
  have h2 := involutionPairs_length_le_half_of_fixed (reflZero_involutive N hN)
    ⟨0, by omega⟩ (reflZero_zero N hN)
  omega

/-- Pointwise characterization of `applySwapPairs` on pairwise-disjoint swap pairs. -/
theorem applySwapPairs_apply {α : Type*} {N : ℕ} (pairs : List (Fin N × Fin N))
    (hdisj : SwapPairsDisjoint pairs) (t : Fin N → α) (i : Fin N) :
    (∀ a b, (a, b) ∈ pairs → applySwapPairs pairs t a = t b ∧ applySwapPairs pairs t b = t a) ∧
    ((∀ p ∈ pairs, i ≠ p.1 ∧ i ≠ p.2) → applySwapPairs pairs t i = t i) := by
  induction pairs generalizing t i with
  | nil => simp [applySwapPairs]
  | cons p ps ih =>
    rcases p with ⟨a₀, b₀⟩
    have hne : a₀ ≠ b₀ := hdisj.1 (a₀, b₀) List.mem_cons_self
    have hps : SwapPairsDisjoint ps :=
      ⟨fun q hq ↦ hdisj.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp hdisj.2).2⟩
    have hhead := (List.pairwise_cons.mp hdisj.2).1
    let t' : Fin N → α := fun j ↦ if j = a₀ then t b₀ else if j = b₀ then t a₀ else t j
    have ht'_a0 : t' a₀ = t b₀ := by simp [t']
    have ht'_b0 : t' b₀ = t a₀ := by simp [t', hne.symm]
    have ht'_other : ∀ j, j ≠ a₀ → j ≠ b₀ → t' j = t j := fun j h1 h2 ↦ by simp [t', h1, h2]
    have ha0_not : ∀ q ∈ ps, a₀ ≠ q.1 ∧ a₀ ≠ q.2 := fun q hq ↦
      ⟨(hhead q hq).1, (hhead q hq).2.1⟩
    have hb0_not : ∀ q ∈ ps, b₀ ≠ q.1 ∧ b₀ ≠ q.2 := fun q hq ↦
      ⟨(hhead q hq).2.2.1, (hhead q hq).2.2.2⟩
    constructor
    · intro a b hab
      simp only [List.mem_cons, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | hmem
      · simp only [applySwapPairs]
        exact ⟨by rw [(ih hps t' a).2 ha0_not, ht'_a0], by rw [(ih hps t' b).2 hb0_not, ht'_b0]⟩
      · simp only [applySwapPairs]
        have hrel := hhead (a, b) hmem
        have ⟨h1, h2⟩ := (ih hps t' i).1 a b hmem
        rw [h1, h2, ht'_other b hrel.2.1.symm hrel.2.2.2.symm,
          ht'_other a hrel.1.symm hrel.2.2.1.symm]
        exact ⟨rfl, rfl⟩
    · intro hnot
      simp only [applySwapPairs]
      have hi0 := hnot (a₀, b₀) List.mem_cons_self
      have hips : ∀ q ∈ ps, i ≠ q.1 ∧ i ≠ q.2 := fun q hq ↦ hnot q (List.mem_cons_of_mem _ hq)
      rw [(ih hps t' i).2 hips, ht'_other i hi0.1 hi0.2]

theorem applySwapPairs_involutionPairs {α : Type*} {N : ℕ} {σ : Fin N → Fin N}
    (hσ : Function.Involutive σ) (t : Fin N → α) :
    applySwapPairs (involutionPairs σ) t = t ∘ σ := by
  funext i
  have hdisj := involutionPairs_disjoint hσ
  have hchar := applySwapPairs_apply (involutionPairs σ) hdisj t i
  by_cases hlt : i.val < (σ i).val
  · have hmem : (i, σ i) ∈ involutionPairs σ := by
      simp only [involutionPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      exact ⟨i, hlt, rfl⟩
    exact (hchar.1 i (σ i) hmem).1
  · by_cases hgt : (σ i).val < i.val
    · have hmem : (σ i, i) ∈ involutionPairs σ := by
        simp only [involutionPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        exact ⟨σ i, by simpa [hσ i] using hgt, by rw [hσ i]⟩
      exact (hchar.1 (σ i) i hmem).2
    · have hfix : σ i = i := Fin.ext (by omega)
      have hnot : ∀ p ∈ involutionPairs σ, i ≠ p.1 ∧ i ≠ p.2 := by
        intro p hp
        simp only [involutionPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hp
        rcases hp with ⟨j, hjlt, rfl⟩
        constructor
        · rintro rfl; rw [hfix] at hjlt; omega
        · intro heq
          have : σ i = j := by rw [heq, hσ j]
          rw [hfix] at this
          subst this
          rw [hfix] at hjlt; omega
      rw [hchar.2 hnot, Function.comp_apply, hfix]

/-! ### 3. Balanced Binary CNOT Fan-Out Tree (Depth `≤ ⌈log₂(a + 1)⌉`, Exact `a` CNOTs) -/

/-- Source wire `j` (`0 ≤ j < s`) for fan-out: `0 ↦ ctrl`, `j + 1 ↦ targets j`. -/
private def fanoutSrc {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (j : ℕ) (hj : j ≤ a) : Fin W :=
  if h0 : j = 0 then ctrl else targets ⟨j - 1, by omega⟩

/-- One parallel layer of `m` pairwise-disjoint binary CNOTs copying from `fanoutSrc j` (`j < m`)
to `targets (s - 1 + j)` (`m ≤ s`, `s - 1 + m ≤ a`), built via `Layer.mergeDisjoint`. -/
private def fanoutStepLayerAux {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) (s : ℕ) (hs1 : 1 ≤ s) :
    (m : ℕ) → m ≤ s → s - 1 + m ≤ a →
    { L : Layer 4 W //
      L.wireSet ⊆
        (if 0 < m then {ctrl} else ∅) ∪
        Finset.univ.image
          (fun l : { l : Fin a // l.val + 1 < m ∨ (s - 1 ≤ l.val ∧ l.val < s - 1 + m) } ↦
            targets l.1) }
  | 0, _, _ => ⟨Layer.empty 4 W, by simp⟩
  | m + 1, hms, hma =>
    let rest := fanoutStepLayerAux ctrl targets hctrl s hs1 m (by omega) (by omega)
    let src : Fin W := fanoutSrc ctrl targets m (by omega)
    let dst : Fin W := targets ⟨s - 1 + m, by omega⟩
    have hne : src ≠ dst := by
      dsimp only [src, dst, fanoutSrc]
      split_ifs with h0
      · exact (hctrl _).symm
      · intro h; have := congrArg Fin.val (targets.injective h); simp at this; omega
    let gLayer : Layer 4 W :=
      layer2 (.binaryCNOT (by omega)) (ElemGate.arity_binaryCNOT _) src dst hne
    have hdisj : Disjoint rest.1.wireSet gLayer.wireSet := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hw1' := rest.2 hw₁
      simp only [gLayer, wireSet_layer2, Finset.mem_insert, Finset.mem_singleton] at hw₂
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw1'
      rcases hw1' with hctrlM | ⟨⟨l, hl⟩, rfl⟩
      · split_ifs at hctrlM with hm0
        · simp only [Finset.mem_singleton] at hctrlM; subst hctrlM
          rcases hw₂ with heq | heq
          · dsimp only [src, fanoutSrc] at heq
            have hnz : m ≠ 0 := by omega
            simp only [hnz, ↓reduceDIte] at heq
            exact hctrl _ heq.symm
          · exact hctrl _ heq.symm
        · simp at hctrlM
      · rcases hw₂ with heq | heq
        · dsimp only [src, fanoutSrc] at heq
          split_ifs at heq with hm0
          · exact hctrl l heq
          · have := congrArg Fin.val (targets.injective heq); simp at this; omega
        · have := congrArg Fin.val (targets.injective heq); simp at this; omega
    ⟨Layer.mergeDisjoint rest.1 gLayer hdisj, by
      intro w hw
      rw [Layer.wireSet_mergeDisjoint, Finset.mem_union] at hw
      simp only [Nat.zero_lt_succ, ↓reduceIte, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and]
      rcases hw with hw₁ | hw₂
      · have hw1' := rest.2 hw₁
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw1'
        rcases hw1' with hctrlM | ⟨⟨l, hl⟩, rfl⟩
        · split_ifs at hctrlM
          · simp only [Finset.mem_singleton] at hctrlM; exact Or.inl hctrlM
          · simp at hctrlM
        · exact Or.inr ⟨⟨l, by omega⟩, rfl⟩
      · simp only [gLayer, wireSet_layer2, Finset.mem_insert, Finset.mem_singleton] at hw₂
        rcases hw₂ with rfl | rfl
        · dsimp only [src, fanoutSrc]
          split_ifs with hm0
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨⟨m - 1, by omega⟩, Or.inl (by simp; omega)⟩, rfl⟩
        · exact Or.inr ⟨⟨⟨s - 1 + m, by omega⟩, Or.inr ⟨by simp, by simp⟩⟩, rfl⟩⟩

private theorem fanoutStepLayerAux_props {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) (s : ℕ) (hs1 : 1 ≤ s) :
    ∀ (m : ℕ) (hms : m ≤ s) (hma : s - 1 + m ≤ a),
      let L := (fanoutStepLayerAux ctrl targets hctrl s hs1 m hms hma).1
      L.cnotCount = m ∧
      L.ternaryCNOTCount = 0 ∧
      L.quaternaryCNOTCount = 0 ∧
      L.tGateCount = 0 ∧
      L.wireSet ⊆ insert ctrl (Finset.univ.image targets) ∧
      ∀ x : Fin W → Bool,
        (∀ l : Fin a, l.val < s - 1 → x (targets l) = x ctrl) →
        (∀ l : Fin a, s - 1 ≤ l.val → x (targets l) = false) →
        L.eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
          ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
            if ∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + m ∧ targets l = w
            then x ctrl else x w)) := by
  intro m
  induction m with
  | zero =>
    intro hms hma
    refine ⟨by simp [fanoutStepLayerAux], by simp [fanoutStepLayerAux],
      by simp [fanoutStepLayerAux], by simp [fanoutStepLayerAux],
      by simp [fanoutStepLayerAux], fun x _ _ ↦ ?_⟩
    simp only [fanoutStepLayerAux, Layer.eval_empty]
    congr 1; congr 1; funext w
    have hnot : ¬∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + 0 ∧ targets l = w := by
      rintro ⟨l, h1, h2, _⟩; omega
    simp only [hnot, ↓reduceIte]
  | succ m ih =>
    intro hms hma
    obtain ⟨hcn, hter, hqua, htg, hws, heval⟩ := ih (by omega) (by omega)
    dsimp only [fanoutStepLayerAux]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hcn]
    · simp [hter]
    · simp [hqua]
    · simp [htg]
    · rw [Layer.wireSet_mergeDisjoint, wireSet_layer2]
      refine Finset.union_subset hws ?_
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · dsimp only [fanoutSrc]
        split_ifs
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · intro x hknown hclean
      rw [Layer.eval_mergeDisjoint, heval x hknown hclean, eval_layer2_binaryCNOT_ket]
      let x' : Fin W → Bool := fun w ↦
        if ∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + m ∧ targets l = w
        then x ctrl else x w
      let src := fanoutSrc ctrl targets m (by omega)
      let dst := targets ⟨s - 1 + m, by omega⟩
      have hx'src : x' src = x ctrl := by
        dsimp only [src, fanoutSrc]
        split_ifs with h0
        · have hnot : ¬∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + m ∧ targets l = ctrl := by
            rintro ⟨l, _, _, hl⟩; exact hctrl l hl
          simp only [x', hnot, ↓reduceIte]
        · have hnot : ¬∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + m ∧
              targets l = targets ⟨m - 1, by omega⟩ := by
            rintro ⟨l, hl1, _, heq⟩
            have := congrArg Fin.val (targets.injective heq); simp at this; omega
          simp only [x', hnot, ↓reduceIte]
          exact hknown ⟨m - 1, by omega⟩ (by simp; omega)
      have hx'dst : x' dst = false := by
        have hnot : ¬∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + m ∧ targets l = dst := by
          rintro ⟨l, _, hl2, heq⟩
          have := congrArg Fin.val (targets.injective heq); simp at this; omega
        simp only [x', hnot, ↓reduceIte]
        exact hclean ⟨s - 1 + m, by omega⟩ (by simp)
      congr 1; funext w
      change Function.update (embedBits (by omega : 2 ≤ 4) x') dst
        (if (embedBits (by omega : 2 ≤ 4) x' src).val = 1 then
          flip01Perm (by omega : 2 ≤ 4) (embedBits (by omega : 2 ≤ 4) x' dst)
        else embedBits (by omega : 2 ≤ 4) x' dst) w =
        embedBits (by omega : 2 ≤ 4)
          (fun w ↦ if ∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + (m + 1) ∧ targets l = w
            then x ctrl else x w) w
      by_cases hw : w = dst
      · subst hw
        have hex : ∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + (m + 1) ∧ targets l = dst :=
          ⟨⟨s - 1 + m, by omega⟩, by simp, by simp, rfl⟩
        simp only [Function.update_self, embedBits_coord, hx'src, hx'dst, hex, ↓reduceIte]
        cases x ctrl <;> exact Fin.ext (by simp [flip01Perm_apply])
      · rw [Function.update_of_ne hw]
        have hiff : (∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + (m + 1) ∧ targets l = w) ↔
            (∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + m ∧ targets l = w) := by
          constructor
          · rintro ⟨l, h1, h2, rfl⟩
            have hne' : l.val ≠ s - 1 + m := fun h ↦
              hw (congrArg targets (Fin.ext (by simp [h])))
            exact ⟨l, h1, by omega, rfl⟩
          · rintro ⟨l, h1, h2, rfl⟩
            exact ⟨l, h1, by omega, rfl⟩
        simp only [embedBits_coord, x']
        by_cases h : ∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + m ∧ targets l = w
        · simp only [h, hiff.mpr h, ↓reduceIte]
        · simp only [h, mt hiff.mp h, ↓reduceIte]

/-- Recursive doubling construction of the balanced binary CNOT fan-out tree. -/
private def fanoutLayersAux {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) :
    (k s : ℕ) → (1 ≤ s) → (s ≤ a + 1) → LayeredCircuit 4 W
  | 0, _, _, _ => []
  | k + 1, s, hs1, hle =>
    if hdone : s = a + 1 then []
    else
      let step := min s (a + 1 - s)
      (fanoutStepLayerAux ctrl targets hctrl s hs1 step (Nat.min_le_left _ _) (by omega)).1 ::
        fanoutLayersAux ctrl targets hctrl k (s + step) (by omega) (by omega)

private theorem fanoutLayersAux_props {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) :
    ∀ (k s : ℕ) (hs1 : 1 ≤ s) (hle : s ≤ a + 1), a + 1 ≤ s * 2 ^ k →
      let C := fanoutLayersAux ctrl targets hctrl k s hs1 hle
      C.depth ≤ k ∧
      C.cnotCount = a + 1 - s ∧
      C.ternaryCNOTCount = 0 ∧
      C.quaternaryCNOTCount = 0 ∧
      C.tGateCount = 0 ∧
      C.wireSet ⊆ insert ctrl (Finset.univ.image targets) ∧
      ∀ x : Fin W → Bool,
        (∀ l : Fin a, l.val < s - 1 → x (targets l) = x ctrl) →
        (∀ l : Fin a, s - 1 ≤ l.val → x (targets l) = false) →
        C.eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
          ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
            if ∃ l : Fin a, targets l = w then x ctrl else x w)) := by
  intro k
  induction k with
  | zero =>
    intro s hs1 hle hpow
    have hseq : s = a + 1 := by simp at hpow; omega
    refine ⟨by simp [fanoutLayersAux], by simp [fanoutLayersAux]; omega,
      by simp [fanoutLayersAux], by simp [fanoutLayersAux], by simp [fanoutLayersAux],
      by simp [fanoutLayersAux], fun x hknown _ ↦ ?_⟩
    simp only [fanoutLayersAux, LayeredCircuit.eval_nil]
    congr 1; congr 1; funext w
    by_cases h : ∃ l : Fin a, targets l = w
    · obtain ⟨l, rfl⟩ := h
      simp [hknown l (by omega)]
    · simp [h]
  | succ k ih =>
    intro s hs1 hle hpow
    by_cases hdone : s = a + 1
    · refine ⟨by simp [fanoutLayersAux, hdone], by simp [fanoutLayersAux, hdone],
        by simp [fanoutLayersAux, hdone], by simp [fanoutLayersAux, hdone],
        by simp [fanoutLayersAux, hdone], by simp [fanoutLayersAux, hdone], fun x hknown _ ↦ ?_⟩
      simp only [fanoutLayersAux, hdone, ↓reduceDIte, LayeredCircuit.eval_nil]
      congr 1; congr 1; funext w
      by_cases h : ∃ l : Fin a, targets l = w
      · obtain ⟨l, rfl⟩ := h
        simp [hknown l (by omega)]
      · simp [h]
    · set step := min s (a + 1 - s)
      have hpow' : a + 1 ≤ (s + step) * 2 ^ k := by
        by_cases hmin : s ≤ a + 1 - s
        · have hs2 : s + step = 2 * s := by simp [step, Nat.min_eq_left hmin]; omega
          rw [hs2]
          have : 2 * s * 2 ^ k = s * 2 ^ (k + 1) := by rw [pow_succ]; ring
          omega
        · have hs2 : s + step = a + 1 := by
            simp [step, Nat.min_eq_right (by omega : a + 1 - s ≤ s)]; omega
          rw [hs2]
          exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
      obtain ⟨hd, hcn, hter, hqua, htg, hws, heval⟩ :=
        ih (s + step) (by omega) (by omega) hpow'
      obtain ⟨hcn1, hter1, hqua1, htg1, hws1, heval1⟩ :=
        fanoutStepLayerAux_props ctrl targets hctrl s hs1 step (Nat.min_le_left _ _) (by omega)
      have hdef : fanoutLayersAux ctrl targets hctrl (k + 1) s hs1 hle =
          (fanoutStepLayerAux ctrl targets hctrl s hs1 step (Nat.min_le_left _ _) (by omega)).1 ::
            fanoutLayersAux ctrl targets hctrl k (s + step) (by omega) (by omega) := by
        simp [fanoutLayersAux, hdone, step]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdef, LayeredCircuit.depth_cons]; omega
      · rw [hdef, LayeredCircuit.cnotCount_cons, hcn1, hcn]; omega
      · rw [hdef, LayeredCircuit.ternaryCNOTCount_cons, hter1, hter]
      · rw [hdef, LayeredCircuit.quaternaryCNOTCount_cons, hqua1, hqua]
      · rw [hdef, LayeredCircuit.tGateCount_cons, htg1, htg]
      · rw [hdef, LayeredCircuit.wireSet_cons]
        exact Finset.union_subset hws1 hws
      · intro x hknown hclean
        rw [hdef, LayeredCircuit.eval_cons, heval1 x hknown hclean]
        let x' : Fin W → Bool := fun w ↦
          if ∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + step ∧ targets l = w
          then x ctrl else x w
        have hx'ctrl : x' ctrl = x ctrl := by
          have hnot : ¬∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + step ∧ targets l = ctrl := by
            rintro ⟨l, _, _, hl⟩; exact hctrl l hl
          simp only [x', hnot, ↓reduceIte]
        have hknown' : ∀ l : Fin a, l.val < s + step - 1 → x' (targets l) = x' ctrl := by
          intro l hl
          rw [hx'ctrl]
          by_cases hl0 : l.val < s - 1
          · have hnot : ¬∃ l' : Fin a, s - 1 ≤ l'.val ∧ l'.val < s - 1 + step ∧
                targets l' = targets l := by
              rintro ⟨l', h1, _, heq⟩
              have := targets.injective heq; subst this; omega
            simp only [x', hnot, ↓reduceIte]
            exact hknown l hl0
          · have hex : ∃ l' : Fin a, s - 1 ≤ l'.val ∧ l'.val < s - 1 + step ∧
                targets l' = targets l := ⟨l, by omega, by omega, rfl⟩
            simp only [x', hex, ↓reduceIte]
        have hclean' : ∀ l : Fin a, s + step - 1 ≤ l.val → x' (targets l) = false := by
          intro l hl
          have hnot : ¬∃ l' : Fin a, s - 1 ≤ l'.val ∧ l'.val < s - 1 + step ∧
              targets l' = targets l := by
            rintro ⟨l', _, h2, heq⟩
            have := targets.injective heq; subst this; omega
          simp only [x', hnot, ↓reduceIte]
          exact hclean l (by omega)
        rw [heval x' hknown' hclean']
        congr 1; congr 1; funext w
        rw [hx'ctrl]
        by_cases h : ∃ l : Fin a, targets l = w
        · simp only [h, ↓reduceIte]
        · have hnot : ¬∃ l : Fin a, s - 1 ≤ l.val ∧ l.val < s - 1 + step ∧ targets l = w := by
            rintro ⟨l, _, _, hl⟩; exact h ⟨l, hl⟩
          simp only [x', h, hnot, ↓reduceIte]

/-- **Balanced binary CNOT fan-out tree**: copies control wire `ctrl` onto `a` clean target
ancillas (`targets : Fin a ↪ Fin W`) initialized to `|0⟩` in parallel depth `≤ Nat.clog 2 (a + 1)`
using exactly `a` binary CNOT gates and `0` T gates. -/
def fanoutTreeCircuit {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) : LayeredCircuit 4 W :=
  fanoutLayersAux ctrl targets hctrl (Nat.clog 2 (a + 1)) 1 le_rfl (by omega)

theorem fanoutTreeCircuit_depth_le {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) :
    (fanoutTreeCircuit ctrl targets hctrl).depth ≤ Nat.clog 2 (a + 1) :=
  (fanoutLayersAux_props ctrl targets hctrl (Nat.clog 2 (a + 1)) 1 le_rfl (by omega)
    (by simpa using Nat.le_pow_clog (by omega : 1 < 2) (a + 1))).1

theorem fanoutTreeCircuit_cnotCount {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) :
    (fanoutTreeCircuit ctrl targets hctrl).cnotCount = a := by
  have h := (fanoutLayersAux_props ctrl targets hctrl (Nat.clog 2 (a + 1)) 1 le_rfl (by omega)
    (by simpa using Nat.le_pow_clog (by omega : 1 < 2) (a + 1))).2.1
  simpa [fanoutTreeCircuit] using h

theorem fanoutTreeCircuit_ternaryCNOTCount {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) :
    (fanoutTreeCircuit ctrl targets hctrl).ternaryCNOTCount = 0 :=
  (fanoutLayersAux_props ctrl targets hctrl (Nat.clog 2 (a + 1)) 1 le_rfl (by omega)
    (by simpa using Nat.le_pow_clog (by omega : 1 < 2) (a + 1))).2.2.1

theorem fanoutTreeCircuit_quaternaryCNOTCount {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) :
    (fanoutTreeCircuit ctrl targets hctrl).quaternaryCNOTCount = 0 :=
  (fanoutLayersAux_props ctrl targets hctrl (Nat.clog 2 (a + 1)) 1 le_rfl (by omega)
    (by simpa using Nat.le_pow_clog (by omega : 1 < 2) (a + 1))).2.2.2.1

theorem fanoutTreeCircuit_tGateCount {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) :
    (fanoutTreeCircuit ctrl targets hctrl).tGateCount = 0 :=
  (fanoutLayersAux_props ctrl targets hctrl (Nat.clog 2 (a + 1)) 1 le_rfl (by omega)
    (by simpa using Nat.le_pow_clog (by omega : 1 < 2) (a + 1))).2.2.2.2.1

theorem fanoutTreeCircuit_wireSet_subset {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) :
    (fanoutTreeCircuit ctrl targets hctrl).wireSet ⊆ insert ctrl (Finset.univ.image targets) :=
  (fanoutLayersAux_props ctrl targets hctrl (Nat.clog 2 (a + 1)) 1 le_rfl (by omega)
    (by simpa using Nat.le_pow_clog (by omega : 1 < 2) (a + 1))).2.2.2.2.2.1

theorem fanoutTreeCircuit_eval_ket {W a : ℕ} (ctrl : Fin W) (targets : Fin a ↪ Fin W)
    (hctrl : ∀ l, targets l ≠ ctrl) (x : Fin W → Bool)
    (hclean : ∀ l : Fin a, x (targets l) = false) :
    (fanoutTreeCircuit ctrl targets hctrl).eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
      ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
        if ∃ l : Fin a, targets l = w then x ctrl else x w)) :=
  (fanoutLayersAux_props ctrl targets hctrl (Nat.clog 2 (a + 1)) 1 le_rfl (by omega)
    (by simpa using Nat.le_pow_clog (by omega : 1 < 2) (a + 1))).2.2.2.2.2.2
    x (fun _ h ↦ absurd h (by omega)) (fun l _ ↦ hclean l)

/-! ### 4. Parallel Layer of Intermediate-Qutrit Fredkin Gates -/

/-- Embedding a 3-wire Fredkin gate onto distinct wires `(c, a, b)` inside a `W`-ququart circuit. -/
private def fredkinTripleEmb {W : ℕ} (c a b : Fin W)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) : Fin 3 ↪ Fin W :=
  ⟨fun i ↦ if i.val = 0 then c else if i.val = 1 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hca.symm, hcb.symm, hab.symm]⟩

private theorem fredkinTripleEmb_eval_ket {W : ℕ} (c a b : Fin W)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (x : Fin W → Bool) :
    ((qutritFredkinCircuit (by omega : 3 ≤ 4)).mapWires
        (fredkinTripleEmb c a b hca hcb hab)).eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
      ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
        if x c then (if w = a then x b else if w = b then x a else x w) else x w)) := by
  let e := fredkinTripleEmb c a b hca hcb hab
  let y : Fin W → Bool := fun w ↦
    if x c then (if w = a then x b else if w = b then x a else x w) else x w
  have hcomp_x : embedBits (by omega : 2 ≤ 4) x ∘ e = embedBits (by omega : 2 ≤ 4) (x ∘ e) := rfl
  have hcomp_y : embedBits (by omega : 2 ≤ 4) y ∘ e =
      embedBits (by omega : 2 ≤ 4) (fredkinFun (x ∘ e)) := by
    funext i
    fin_cases i
    · change embedBit (by omega : 2 ≤ 4) (y c) = embedBit (by omega : 2 ≤ 4) (fredkinFun (x ∘ e) 0)
      cases hxc : x c <;> simp [y, e, fredkinTripleEmb, hxc, hca, hcb]
    · change embedBit (by omega : 2 ≤ 4) (y a) = embedBit (by omega : 2 ≤ 4) (fredkinFun (x ∘ e) 1)
      cases hxc : x c <;> simp [y, e, fredkinTripleEmb, hxc]
    · change embedBit (by omega : 2 ≤ 4) (y b) = embedBit (by omega : 2 ≤ 4) (fredkinFun (x ∘ e) 2)
      cases hxc : x c <;> simp [y, e, fredkinTripleEmb, hxc, hab.symm]
  refine LayeredCircuit.eval_mapWires_ket e (qutritFredkinCircuit (by omega : 3 ≤ 4))
    (embedBits (by omega : 2 ≤ 4) x) (embedBits (by omega : 2 ≤ 4) y) ?_ ?_
  · rw [hcomp_x, hcomp_y]
    exact qutritFredkin_eval_ket (by omega : 3 ≤ 4) (x ∘ e)
  · intro j hj
    have hja : j ≠ a := fun h ↦ hj ⟨1, h.symm⟩
    have hjb : j ≠ b := fun h ↦ hj ⟨2, h.symm⟩
    simp [embedBits_coord, y, hja, hjb]

/-- Auxiliary builder zipping intermediate-qutrit Fredkin gates in parallel over a list of
pairwise-disjoint swap pairs on `txt : Fin N ↪ Fin W`, using distinct ancillas starting at
`off` inside `anc : Fin A ↪ Fin W` (disjoint from `txt`). -/
private def parallelFredkinAux {W N A : ℕ} (txt : Fin N ↪ Fin W) (anc : Fin A ↪ Fin W)
    (hdisjReg : ∀ i l, txt i ≠ anc l) :
    (pairs : List (Fin N × Fin N)) → SwapPairsDisjoint pairs →
    (off : ℕ) → off + pairs.length ≤ A →
    { C : LayeredCircuit 4 W //
      C.wireSet ⊆
        Finset.univ.image (fun l : { l : Fin A // off ≤ l.val ∧ l.val < off + pairs.length } ↦
          anc l.1) ∪
        Finset.univ.image (fun i : { i : Fin N // ∃ p ∈ pairs, i = p.1 ∨ i = p.2 } ↦ txt i.1) }
  | [], _, _, _ => ⟨[], by simp⟩
  | (a, b) :: ps, hdisj, off, hle =>
    have hle' : off + (ps.length + 1) ≤ A := by simpa using hle
    have hab : a ≠ b := hdisj.1 (a, b) List.mem_cons_self
    have hps : SwapPairsDisjoint ps :=
      ⟨fun q hq ↦ hdisj.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp hdisj.2).2⟩
    have hhead := (List.pairwise_cons.mp hdisj.2).1
    let cW : Fin W := anc ⟨off, by omega⟩
    let aW : Fin W := txt a
    let bW : Fin W := txt b
    have hca : cW ≠ aW := (hdisjReg a ⟨off, by omega⟩).symm
    have hcb : cW ≠ bW := (hdisjReg b ⟨off, by omega⟩).symm
    have habW : aW ≠ bW := fun h ↦ hab (txt.injective h)
    let e := fredkinTripleEmb cW aW bW hca hcb habW
    let C₁ : LayeredCircuit 4 W := (qutritFredkinCircuit (by omega : 3 ≤ 4)).mapWires e
    let rest := parallelFredkinAux txt anc hdisjReg ps hps (off + 1) (by omega)
    have hC₁_sub : C₁.wireSet ⊆ {cW, aW, bW} := by
      intro w hw
      rw [LayeredCircuit.wireSet_mapWires, Finset.mem_image] at hw
      rcases hw with ⟨i, _, rfl⟩
      fin_cases i <;> simp [e, fredkinTripleEmb]
    have hdisj_circ : Disjoint C₁.wireSet rest.1.wireSet := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hw1' := hC₁_sub hw₁
      have hw2' := rest.2 hw₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1'
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw2'
      rcases hw2' with ⟨⟨l, hl1, _⟩, rfl⟩ | ⟨⟨i, p, hp, hip⟩, rfl⟩
      · rcases hw1' with heq | heq | heq
        · have := congrArg Fin.val (anc.injective heq); simp at this; omega
        · exact hdisjReg a l heq.symm
        · exact hdisjReg b l heq.symm
      · rcases hw1' with heq | heq | heq
        · exact hdisjReg i ⟨off, by omega⟩ heq
        · have hi : i = a := txt.injective heq
          have hr := hhead p hp
          rcases hip with rfl | rfl
          · exact hr.1 hi.symm
          · exact hr.2.1 hi.symm
        · have hi : i = b := txt.injective heq
          have hr := hhead p hp
          rcases hip with rfl | rfl
          · exact hr.2.2.1 hi.symm
          · exact hr.2.2.2 hi.symm
    ⟨LayeredCircuit.zipDisjoint C₁ rest.1 hdisj_circ, by
      intro w hw
      have hsub := LayeredCircuit.wireSet_zipDisjoint_subset C₁ rest.1 hdisj_circ hw
      rcases Finset.mem_union.mp hsub with hw₁ | hw₂
      · have hw1' := hC₁_sub hw₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1'
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        rcases hw1' with rfl | rfl | rfl
        · exact Or.inl ⟨⟨⟨off, by omega⟩, le_rfl, by simp⟩, rfl⟩
        · exact Or.inr ⟨⟨a, (a, b), List.mem_cons_self, Or.inl rfl⟩, rfl⟩
        · exact Or.inr ⟨⟨b, (a, b), List.mem_cons_self, Or.inr rfl⟩, rfl⟩
      · have hw2' := rest.2 hw₂
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw2' ⊢
        rcases hw2' with ⟨⟨l, hl1, hl2⟩, rfl⟩ | ⟨⟨i, p, hp, hip⟩, rfl⟩
        · exact Or.inl ⟨⟨l, by omega, by simp; omega⟩, rfl⟩
        · exact Or.inr ⟨⟨i, p, List.mem_cons_of_mem _ hp, hip⟩, rfl⟩⟩

/-- **Parallel intermediate-qutrit Fredkin swap layer**: executes up to `A` pairwise-disjoint
controlled SWAPs simultaneously in depth `≤ 5` using `qutritFredkinCircuit`, with `2 * m` CNOTs,
`3 * m` ternary CNOTs, `0` quaternary CNOTs, and `0` T gates. -/
def parallelFredkinCircuit {W N A : ℕ} (txt : Fin N ↪ Fin W) (anc : Fin A ↪ Fin W)
    (hdisjReg : ∀ i l, txt i ≠ anc l) (pairs : List (Fin N × Fin N))
    (hdisj : SwapPairsDisjoint pairs) (hlen : pairs.length ≤ A) : LayeredCircuit 4 W :=
  (parallelFredkinAux txt anc hdisjReg pairs hdisj 0 (by omega)).1

private theorem parallelFredkinAux_props {W N A : ℕ} (txt : Fin N ↪ Fin W) (anc : Fin A ↪ Fin W)
    (hdisjReg : ∀ i l, txt i ≠ anc l) :
    ∀ (pairs : List (Fin N × Fin N)) (hdisj : SwapPairsDisjoint pairs)
      (off : ℕ) (hle : off + pairs.length ≤ A),
      let C := (parallelFredkinAux txt anc hdisjReg pairs hdisj off hle).1
      C.depth ≤ 5 ∧
      C.cnotCount = 2 * pairs.length ∧
      C.ternaryCNOTCount = 3 * pairs.length ∧
      C.quaternaryCNOTCount = 0 ∧
      C.tGateCount = 0 ∧
      ∀ (c : Bool) (x : Fin W → Bool),
        (∀ l : Fin A, off ≤ l.val → l.val < off + pairs.length → x (anc l) = c) →
        C.eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
          ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
            if h : ∃ i : Fin N, txt i = w then
              if c then applySwapPairs pairs (x ∘ txt) h.choose else x w
            else x w)) := by
  intro pairs
  induction pairs with
  | nil =>
    intro hdisj off hle
    refine ⟨by simp [parallelFredkinAux], by simp [parallelFredkinAux],
      by simp [parallelFredkinAux], by simp [parallelFredkinAux],
      by simp [parallelFredkinAux], fun c x _ ↦ ?_⟩
    simp only [parallelFredkinAux, LayeredCircuit.eval_nil]
    congr 1; congr 1; funext w
    split_ifs with h hc
    · simp only [applySwapPairs, Function.comp_apply, h.choose_spec]
    · rfl
    · rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    intro hdisj off hle
    have hle' : off + (ps.length + 1) ≤ A := by simpa using hle
    have hps : SwapPairsDisjoint ps :=
      ⟨fun q hq ↦ hdisj.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp hdisj.2).2⟩
    obtain ⟨hd, hcn, hter, hqua, htg, heval⟩ := ih hps (off + 1) (by omega)
    dsimp only [parallelFredkinAux]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [LayeredCircuit.depth_zipDisjoint, LayeredCircuit.depth_mapWires, qutritFredkin_depth]
      omega
    · rw [LayeredCircuit.cnotCount_zipDisjoint, LayeredCircuit.cnotCount_mapWires,
        qutritFredkin_cnotCount, hcn]
      simp; omega
    · rw [LayeredCircuit.ternaryCNOTCount_zipDisjoint, LayeredCircuit.ternaryCNOTCount_mapWires,
        qutritFredkin_ternaryCNOTCount, hter]
      simp; omega
    · rw [LayeredCircuit.quaternaryCNOTCount_zipDisjoint,
        LayeredCircuit.quaternaryCNOTCount_mapWires, qutritFredkin_quaternaryCNOTCount, hqua]
    · rw [LayeredCircuit.tGateCount_zipDisjoint, LayeredCircuit.tGateCount_mapWires,
        qutritFredkin_tGateCount, htg]
    · intro c x hanc
      rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.matrix_zipDisjoint, unitaryEquiv_mul,
        ← LayeredCircuit.eval_eq_unitaryEquiv, ← LayeredCircuit.eval_eq_unitaryEquiv,
        fredkinTripleEmb_eval_ket]
      have hxc : x (anc ⟨off, by omega⟩) = c := hanc ⟨off, by omega⟩ le_rfl (by simp)
      let x' : Fin W → Bool := fun w ↦
        if x (anc ⟨off, by omega⟩) then
          (if w = txt a then x (txt b) else if w = txt b then x (txt a) else x w)
        else x w
      have hanc' : ∀ l : Fin A, off + 1 ≤ l.val → l.val < off + 1 + ps.length → x' (anc l) = c := by
        intro l hl1 hl2
        have h1 : anc l ≠ txt a := (hdisjReg a l).symm
        have h2 : anc l ≠ txt b := (hdisjReg b l).symm
        have hxl : x (anc l) = c := hanc l (by omega) (by simp; omega)
        simp [x', h1, h2, hxl]
      rw [heval c x' hanc']
      congr 1; congr 1; funext w
      by_cases hw : ∃ i : Fin N, txt i = w
      · obtain ⟨i, rfl⟩ := hw
        simp only [show ∃ j, txt j = txt i from ⟨i, rfl⟩, ↓reduceDIte]
        have hch : (Exists.choose (show ∃ j, txt j = txt i from ⟨i, rfl⟩)) = i :=
          txt.injective (Exists.choose_spec (show ∃ j, txt j = txt i from ⟨i, rfl⟩))
        rw [hch]
        cases c
        · simp [x', hxc]
        · simp only [↓reduceIte, applySwapPairs]
          congr 1
          funext j
          simp only [Function.comp_apply, x', hxc, ↓reduceIte, txt.injective.eq_iff]
      · simp only [hw, ↓reduceDIte]
        have hna : w ≠ txt a := fun h ↦ hw ⟨a, h.symm⟩
        have hnb : w ≠ txt b := fun h ↦ hw ⟨b, h.symm⟩
        simp [x', hna, hnb]

theorem parallelFredkinCircuit_depth_le {W N A : ℕ} (txt : Fin N ↪ Fin W) (anc : Fin A ↪ Fin W)
    (hdisjReg : ∀ i l, txt i ≠ anc l) (pairs : List (Fin N × Fin N))
    (hdisj : SwapPairsDisjoint pairs) (hlen : pairs.length ≤ A) :
    (parallelFredkinCircuit txt anc hdisjReg pairs hdisj hlen).depth ≤ 5 :=
  (parallelFredkinAux_props txt anc hdisjReg pairs hdisj 0 (by omega)).1

theorem parallelFredkinCircuit_cnotCount {W N A : ℕ} (txt : Fin N ↪ Fin W) (anc : Fin A ↪ Fin W)
    (hdisjReg : ∀ i l, txt i ≠ anc l) (pairs : List (Fin N × Fin N))
    (hdisj : SwapPairsDisjoint pairs) (hlen : pairs.length ≤ A) :
    (parallelFredkinCircuit txt anc hdisjReg pairs hdisj hlen).cnotCount = 2 * pairs.length :=
  (parallelFredkinAux_props txt anc hdisjReg pairs hdisj 0 (by omega)).2.1

theorem parallelFredkinCircuit_ternaryCNOTCount {W N A : ℕ} (txt : Fin N ↪ Fin W)
    (anc : Fin A ↪ Fin W) (hdisjReg : ∀ i l, txt i ≠ anc l) (pairs : List (Fin N × Fin N))
    (hdisj : SwapPairsDisjoint pairs) (hlen : pairs.length ≤ A) :
    (parallelFredkinCircuit txt anc hdisjReg pairs hdisj hlen).ternaryCNOTCount =
      3 * pairs.length :=
  (parallelFredkinAux_props txt anc hdisjReg pairs hdisj 0 (by omega)).2.2.1

theorem parallelFredkinCircuit_quaternaryCNOTCount {W N A : ℕ} (txt : Fin N ↪ Fin W)
    (anc : Fin A ↪ Fin W) (hdisjReg : ∀ i l, txt i ≠ anc l) (pairs : List (Fin N × Fin N))
    (hdisj : SwapPairsDisjoint pairs) (hlen : pairs.length ≤ A) :
    (parallelFredkinCircuit txt anc hdisjReg pairs hdisj hlen).quaternaryCNOTCount = 0 :=
  (parallelFredkinAux_props txt anc hdisjReg pairs hdisj 0 (by omega)).2.2.2.1

theorem parallelFredkinCircuit_tGateCount {W N A : ℕ} (txt : Fin N ↪ Fin W) (anc : Fin A ↪ Fin W)
    (hdisjReg : ∀ i l, txt i ≠ anc l) (pairs : List (Fin N × Fin N))
    (hdisj : SwapPairsDisjoint pairs) (hlen : pairs.length ≤ A) :
    (parallelFredkinCircuit txt anc hdisjReg pairs hdisj hlen).tGateCount = 0 :=
  (parallelFredkinAux_props txt anc hdisjReg pairs hdisj 0 (by omega)).2.2.2.2.1

theorem parallelFredkinCircuit_eval_ket {W N A : ℕ} (txt : Fin N ↪ Fin W) (anc : Fin A ↪ Fin W)
    (hdisjReg : ∀ i l, txt i ≠ anc l) (pairs : List (Fin N × Fin N))
    (hdisj : SwapPairsDisjoint pairs) (hlen : pairs.length ≤ A)
    (c : Bool) (x : Fin W → Bool) (hanc : ∀ l : Fin A, x (anc l) = c) :
    (parallelFredkinCircuit txt anc hdisjReg pairs hdisj hlen).eval
      (ket (embedBits (by omega : 2 ≤ 4) x)) =
      ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
        if h : ∃ i : Fin N, txt i = w then
          if c then applySwapPairs pairs (x ∘ txt) h.choose else x w
        else x w)) :=
  (parallelFredkinAux_props txt anc hdisjReg pairs hdisj 0 (by omega)).2.2.2.2.2 c x
    (fun l _ _ ↦ hanc l)

/-! ### 5. Full Controlled Cyclic Shift Circuit (`Step 3`, `main.tex:362-377`) -/

/-- Index wire embedding `Fin n ↪ Fin (n + N + N / 2)`. -/
def shiftIdxEmb (n N : ℕ) : Fin n ↪ Fin (n + N + N / 2) :=
  ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Text wire embedding `Fin N ↪ Fin (n + N + N / 2)`. -/
def shiftTxtEmb (n N : ℕ) : Fin N ↪ Fin (n + N + N / 2) :=
  ⟨fun i ↦ ⟨n + i.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Ancilla wire embedding `Fin (N / 2) ↪ Fin (n + N + N / 2)`. -/
def shiftAncEmb (n N : ℕ) : Fin (N / 2) ↪ Fin (n + N + N / 2) :=
  ⟨fun l ↦ ⟨n + N + l.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

@[simp] theorem shiftIdxEmb_val (n N : ℕ) (j : Fin n) :
    (shiftIdxEmb n N j).val = j.val := by rfl
@[simp] theorem shiftTxtEmb_val (n N : ℕ) (i : Fin N) :
    (shiftTxtEmb n N i).val = n + i.val := by rfl
@[simp] theorem shiftAncEmb_val (n N : ℕ) (l : Fin (N / 2)) :
    (shiftAncEmb n N l).val = n + N + l.val := by rfl

private theorem shiftTxt_ne_anc (n N : ℕ) (i : Fin N) (l : Fin (N / 2)) :
    shiftTxtEmb n N i ≠ shiftAncEmb n N l := by
  intro h; have := congrArg Fin.val h; simp at this; omega

private theorem shiftAnc_ne_idx (n N : ℕ) (j : Fin n) (l : Fin (N / 2)) :
    shiftAncEmb n N l ≠ shiftIdxEmb n N j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Single-bit controlled cyclic left shift by `r` conditioned on index qubit `j`. -/
def singleBitControlledShift (n N : ℕ) (hN : 1 ≤ N) (j : Fin n) (r : ℕ) :
    LayeredCircuit 4 (n + N + N / 2) :=
  let fan := fanoutTreeCircuit (shiftIdxEmb n N j) (shiftAncEmb n N) (shiftAnc_ne_idx n N j)
  let p1 := involutionPairs (reflShift N hN r)
  let p2 := involutionPairs (reflZero N hN)
  let d1 := involutionPairs_disjoint (reflShift_involutive N hN r)
  let d2 := involutionPairs_disjoint (reflZero_involutive N hN)
  let layer1 := parallelFredkinCircuit (shiftTxtEmb n N) (shiftAncEmb n N) (shiftTxt_ne_anc n N)
    p1 d1 (swapPairs_length_le_half p1 d1)
  let layer2 := parallelFredkinCircuit (shiftTxtEmb n N) (shiftAncEmb n N) (shiftTxt_ne_anc n N)
    p2 d2 (swapPairs_length_le_half p2 d2)
  fan ++ layer1 ++ layer2 ++ fan.inverse

/-- Pack index `k`, text `t`, and ancilla `a` into a combined `(n + N + N / 2)`-bit state. -/
def packShiftState {n N : ℕ} (k : Fin n → Bool) (t : Fin N → Bool) (a : Fin (N / 2) → Bool) :
    Fin (n + N + N / 2) → Bool :=
  fun w ↦
    if h1 : w.val < n then k ⟨w.val, h1⟩
    else if h2 : w.val < n + N then t ⟨w.val - n, by omega⟩
    else a ⟨w.val - (n + N), by omega⟩

@[simp]
theorem packShiftState_idx {n N : ℕ} (k : Fin n → Bool) (t : Fin N → Bool)
    (a : Fin (N / 2) → Bool) (j : Fin n) :
    packShiftState k t a (shiftIdxEmb n N j) = k j := by
  simp [packShiftState]

@[simp]
theorem packShiftState_txt {n N : ℕ} (k : Fin n → Bool) (t : Fin N → Bool)
    (a : Fin (N / 2) → Bool) (i : Fin N) :
    packShiftState k t a (shiftTxtEmb n N i) = t i := by
  have h1 : ¬n + i.val < n := by omega
  have h2 : n + i.val < n + N := by omega
  simp [packShiftState, h1, h2]

@[simp]
theorem packShiftState_anc {n N : ℕ} (k : Fin n → Bool) (t : Fin N → Bool)
    (a : Fin (N / 2) → Bool) (l : Fin (N / 2)) :
    packShiftState k t a (shiftAncEmb n N l) = a l := by
  have h1 : ¬n + N + l.val < n := by omega
  have h2 : ¬n + N + l.val < n + N := by omega
  simp [packShiftState, h1, h2]

private theorem fanout_packShiftState (n N : ℕ) (j : Fin n)
    (k : Fin n → Bool) (t : Fin N → Bool) :
    (fanoutTreeCircuit (shiftIdxEmb n N j) (shiftAncEmb n N) (shiftAnc_ne_idx n N j)).eval
      (ket (embedBits (by omega : 2 ≤ 4) (packShiftState k t (fun _ ↦ false)))) =
      ket (embedBits (by omega : 2 ≤ 4) (packShiftState k t (fun _ ↦ k j))) := by
  rw [fanoutTreeCircuit_eval_ket _ _ _ _ (fun l ↦ packShiftState_anc k t (fun _ ↦ false) l)]
  congr 1; congr 1; funext w
  rw [packShiftState_idx]
  by_cases h1 : w.val < n
  · have hnot : ¬∃ l : Fin (N / 2), shiftAncEmb n N l = w := by
      rintro ⟨l, hl⟩; have := congrArg Fin.val hl; simp at this; omega
    simp [hnot, packShiftState, h1]
  · by_cases h2 : w.val < n + N
    · have hnot : ¬∃ l : Fin (N / 2), shiftAncEmb n N l = w := by
        rintro ⟨l, hl⟩; have := congrArg Fin.val hl; simp at this; omega
      simp [hnot, packShiftState, h1, h2]
    · have hex : ∃ l : Fin (N / 2), shiftAncEmb n N l = w :=
        ⟨⟨w.val - (n + N), by omega⟩, Fin.ext (by simp; omega)⟩
      simp [hex, packShiftState, h1, h2]

private theorem parallelFredkin_involution_packShiftState (n N : ℕ) (σ : Fin N → Fin N)
    (hσ : Function.Involutive σ) (k : Fin n → Bool) (t : Fin N → Bool) (c : Bool) :
    (parallelFredkinCircuit (shiftTxtEmb n N) (shiftAncEmb n N) (shiftTxt_ne_anc n N)
      (involutionPairs σ) (involutionPairs_disjoint hσ)
      (swapPairs_length_le_half _ (involutionPairs_disjoint hσ))).eval
      (ket (embedBits (by omega : 2 ≤ 4) (packShiftState k t (fun _ ↦ c)))) =
      ket (embedBits (by omega : 2 ≤ 4)
        (packShiftState k (if c then t ∘ σ else t) (fun _ ↦ c))) := by
  rw [parallelFredkinCircuit_eval_ket _ _ _ _ _ _ c _ (fun l ↦ packShiftState_anc k t _ l)]
  congr 1; congr 1; funext w
  have hcomp : packShiftState k t (fun _ ↦ c) ∘ shiftTxtEmb n N = t :=
    funext fun i ↦ packShiftState_txt k t _ i
  rw [hcomp, applySwapPairs_involutionPairs hσ]
  by_cases h1 : w.val < n
  · have hnot : ¬∃ i : Fin N, shiftTxtEmb n N i = w := by
      rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
    simp [hnot, packShiftState, h1]
  · by_cases h2 : w.val < n + N
    · have hex : ∃ i : Fin N, shiftTxtEmb n N i = w :=
        ⟨⟨w.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
      have hch : hex.choose = ⟨w.val - n, by omega⟩ :=
        (shiftTxtEmb n N).injective (by rw [hex.choose_spec]; exact Fin.ext (by simp; omega))
      simp only [hex, ↓reduceDIte, hch]
      cases c <;> simp [packShiftState, h1, h2]
    · have hnot : ¬∃ i : Fin N, shiftTxtEmb n N i = w := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
      simp [hnot, packShiftState, h1, h2]

theorem singleBitControlledShift_eval_ket (n N : ℕ) (hN : 1 ≤ N) (j : Fin n) (r : ℕ)
    (k : Fin n → Bool) (t : Fin N → Bool) :
    (singleBitControlledShift n N hN j r).eval
      (ket (embedBits (by omega : 2 ≤ 4) (packShiftState k t (fun _ ↦ false)))) =
      ket (embedBits (by omega : 2 ≤ 4)
        (packShiftState k (if k j then shiftStringLeft r t else t) (fun _ ↦ false))) := by
  unfold singleBitControlledShift
  simp only [LayeredCircuit.eval_append]
  rw [fanout_packShiftState n N j k t,
    parallelFredkin_involution_packShiftState n N (reflShift N hN r)
      (reflShift_involutive N hN r) k t (k j),
    parallelFredkin_involution_packShiftState n N (reflZero N hN)
      (reflZero_involutive N hN) k _ (k j)]
  have hcomb : (if k j then (if k j then t ∘ reflShift N hN r else t) ∘ reflZero N hN
      else if k j then t ∘ reflShift N hN r else t) =
      if k j then shiftStringLeft r t else t := by
    cases k j
    · simp
    · simp only [↓reduceIte, reflShift_comp_reflZero]
  rw [hcomb, ← fanout_packShiftState n N j k (if k j then shiftStringLeft r t else t),
    LayeredCircuit.eval_inverse_eval]

theorem singleBitControlledShift_depth_le (n N : ℕ) (hN : 1 ≤ N) (j : Fin n) (r : ℕ) :
    (singleBitControlledShift n N hN j r).depth ≤ 2 * Nat.clog 2 (N / 2 + 1) + 10 := by
  unfold singleBitControlledShift
  simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_inverse]
  have hfan := fanoutTreeCircuit_depth_le (shiftIdxEmb n N j) (shiftAncEmb n N)
    (shiftAnc_ne_idx n N j)
  have h1 := parallelFredkinCircuit_depth_le (shiftTxtEmb n N) (shiftAncEmb n N)
    (shiftTxt_ne_anc n N) (involutionPairs (reflShift N hN r))
    (involutionPairs_disjoint (reflShift_involutive N hN r))
    (swapPairs_length_le_half _ (involutionPairs_disjoint (reflShift_involutive N hN r)))
  have h2 := parallelFredkinCircuit_depth_le (shiftTxtEmb n N) (shiftAncEmb n N)
    (shiftTxt_ne_anc n N) (involutionPairs (reflZero N hN))
    (involutionPairs_disjoint (reflZero_involutive N hN))
    (swapPairs_length_le_half _ (involutionPairs_disjoint (reflZero_involutive N hN)))
  omega

theorem singleBitControlledShift_tGateCount (n N : ℕ) (hN : 1 ≤ N) (j : Fin n) (r : ℕ) :
    (singleBitControlledShift n N hN j r).tGateCount = 0 := by
  unfold singleBitControlledShift
  simp [fanoutTreeCircuit_tGateCount, parallelFredkinCircuit_tGateCount]

theorem singleBitControlledShift_quaternaryCNOTCount (n N : ℕ) (hN : 1 ≤ N) (j : Fin n) (r : ℕ) :
    (singleBitControlledShift n N hN j r).quaternaryCNOTCount = 0 := by
  unfold singleBitControlledShift
  simp [fanoutTreeCircuit_quaternaryCNOTCount, parallelFredkinCircuit_quaternaryCNOTCount]

theorem singleBitControlledShift_cnotCount_le (n N : ℕ) (hN : 1 ≤ N) (j : Fin n) (r : ℕ) :
    (singleBitControlledShift n N hN j r).cnotCount ≤ 2 * (N / 2) + 2 * (N - 1) := by
  unfold singleBitControlledShift
  simp only [LayeredCircuit.cnotCount_append, LayeredCircuit.cnotCount_inverse,
    fanoutTreeCircuit_cnotCount, parallelFredkinCircuit_cnotCount]
  have hsum := involutionPairs_reflShift_add_reflZero_le N hN r
  omega

theorem singleBitControlledShift_ternaryCNOTCount_le (n N : ℕ) (hN : 1 ≤ N) (j : Fin n) (r : ℕ) :
    (singleBitControlledShift n N hN j r).ternaryCNOTCount ≤ 3 * (N - 1) := by
  unfold singleBitControlledShift
  simp only [LayeredCircuit.ternaryCNOTCount_append, LayeredCircuit.ternaryCNOTCount_inverse,
    fanoutTreeCircuit_ternaryCNOTCount, parallelFredkinCircuit_ternaryCNOTCount]
  have hsum := involutionPairs_reflShift_add_reflZero_le N hN r
  omega

/-- Auxiliary prefix composition of controlled shifts for bits `0, …, m - 1`. -/
private def controlledCyclicShiftPrefix (n N : ℕ) (hN : 1 ≤ N) :
    (m : ℕ) → m ≤ n → LayeredCircuit 4 (n + N + N / 2)
  | 0, _ => []
  | m + 1, hm =>
    controlledCyclicShiftPrefix n N hN m (by omega) ++
      singleBitControlledShift n N hN ⟨m, hm⟩ (2 ^ m)

/-- **Full controlled cyclic shift circuit** (Step 3, `main.tex:362-377`):
acts on `n` index qubits, `N` text qubits, and `⌊N / 2⌋` clean ancillas, mapping
`|k⟩|t⟩|0^{⌊N/2⌋}⟩ ↦ |k⟩|S^k t⟩|0^{⌊N/2⌋}⟩` in depth `≤ n * (2 * ⌈log₂(⌊N/2⌋ + 1)⌉ + 10)`
with zero T gates and zero quaternary CNOT gates. -/
def controlledCyclicShiftCircuit (n N : ℕ) (hN : 1 ≤ N) : LayeredCircuit 4 (n + N + N / 2) :=
  controlledCyclicShiftPrefix n N hN n le_rfl

private theorem controlledCyclicShiftPrefix_eval_ket (n N : ℕ) (hN : 1 ≤ N) :
    ∀ (m : ℕ) (hm : m ≤ n) (k : Fin n → Bool) (t : Fin N → Bool),
      (controlledCyclicShiftPrefix n N hN m hm).eval
        (ket (embedBits (by omega : 2 ≤ 4) (packShiftState k t (fun _ ↦ false)))) =
        ket (embedBits (by omega : 2 ≤ 4)
          (packShiftState k
            (shiftStringLeft (∑ i : Fin m, if k ⟨i.val, by omega⟩ then 2 ^ i.val else 0) t)
            (fun _ ↦ false))) := by
  intro m
  induction m with
  | zero =>
    intro _ k t
    simp [controlledCyclicShiftPrefix]
  | succ m ih =>
    intro hm k t
    simp only [controlledCyclicShiftPrefix, LayeredCircuit.eval_append]
    rw [ih (by omega) k t, singleBitControlledShift_eval_ket]
    congr 1; congr 1
    have hsum : (∑ i : Fin (m + 1), if k ⟨i.val, by omega⟩ then 2 ^ i.val else 0) =
        (∑ i : Fin m, if k ⟨i.val, by omega⟩ then 2 ^ i.val else 0) +
          (if k ⟨m, hm⟩ then 2 ^ m else 0) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_last]
    rw [hsum]
    cases k ⟨m, hm⟩
    · simp
    · simp only [↓reduceIte, shiftStringLeft_add]

/-- **Correctness of the controlled cyclic shift circuit (`main.tex:365-368`)**:
maps `|k⟩|t⟩|0^{⌊N/2⌋}⟩` cleanly to `|k⟩|shiftStringLeft (indexVal k) t⟩|0^{⌊N/2⌋}⟩`. -/
theorem controlledCyclicShift_eval_ket (n N : ℕ) (hN : 1 ≤ N)
    (k : Fin n → Bool) (t : Fin N → Bool) :
    (controlledCyclicShiftCircuit n N hN).eval
      (ket (embedBits (by omega : 2 ≤ 4) (packShiftState k t (fun _ ↦ false)))) =
      ket (embedBits (by omega : 2 ≤ 4)
        (packShiftState k (shiftStringLeft (indexVal k) t) (fun _ ↦ false))) := by
  simpa [controlledCyclicShiftCircuit, indexVal] using
    controlledCyclicShiftPrefix_eval_ket n N hN n le_rfl k t

private theorem controlledCyclicShiftPrefix_bounds (n N : ℕ) (hN : 1 ≤ N) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (controlledCyclicShiftPrefix n N hN m hm).depth ≤
        m * (2 * Nat.clog 2 (N / 2 + 1) + 10) ∧
      (controlledCyclicShiftPrefix n N hN m hm).tGateCount = 0 ∧
      (controlledCyclicShiftPrefix n N hN m hm).quaternaryCNOTCount = 0 ∧
      (controlledCyclicShiftPrefix n N hN m hm).cnotCount ≤
        m * (2 * (N / 2) + 2 * (N - 1)) ∧
      (controlledCyclicShiftPrefix n N hN m hm).ternaryCNOTCount ≤
        m * (3 * (N - 1)) := by
  intro m
  induction m with
  | zero => intro _; simp [controlledCyclicShiftPrefix]
  | succ m ih =>
    intro hm
    obtain ⟨hd, htg, hqua, hcn, hter⟩ := ih (by omega)
    simp only [controlledCyclicShiftPrefix, LayeredCircuit.depth_append,
      LayeredCircuit.tGateCount_append, LayeredCircuit.quaternaryCNOTCount_append,
      LayeredCircuit.cnotCount_append, LayeredCircuit.ternaryCNOTCount_append,
      singleBitControlledShift_tGateCount, singleBitControlledShift_quaternaryCNOTCount]
    have hd1 := singleBitControlledShift_depth_le n N hN ⟨m, hm⟩ (2 ^ m)
    have hcn1 := singleBitControlledShift_cnotCount_le n N hN ⟨m, hm⟩ (2 ^ m)
    have hter1 := singleBitControlledShift_ternaryCNOTCount_le n N hN ⟨m, hm⟩ (2 ^ m)
    refine ⟨?_, by omega, by omega, ?_, ?_⟩
    · have : (m + 1) * (2 * Nat.clog 2 (N / 2 + 1) + 10) =
          m * (2 * Nat.clog 2 (N / 2 + 1) + 10) + (2 * Nat.clog 2 (N / 2 + 1) + 10) := by ring
      omega
    · have : (m + 1) * (2 * (N / 2) + 2 * (N - 1)) =
          m * (2 * (N / 2) + 2 * (N - 1)) + (2 * (N / 2) + 2 * (N - 1)) := by ring
      omega
    · have : (m + 1) * (3 * (N - 1)) = m * (3 * (N - 1)) + 3 * (N - 1) := by ring
      omega

/-- **Depth bound of controlled cyclic shift (`main.tex:374, 496`)**:
`O(log(N - M + 1) * log N)` parallel depth for `n = ⌈log₂(N - M + 1)⌉`. -/
theorem controlledCyclicShift_depth_le (n N : ℕ) (hN : 1 ≤ N) :
    (controlledCyclicShiftCircuit n N hN).depth ≤ n * (2 * Nat.clog 2 (N / 2 + 1) + 10) :=
  (controlledCyclicShiftPrefix_bounds n N hN n le_rfl).1

theorem controlledCyclicShift_tGateCount (n N : ℕ) (hN : 1 ≤ N) :
    (controlledCyclicShiftCircuit n N hN).tGateCount = 0 :=
  (controlledCyclicShiftPrefix_bounds n N hN n le_rfl).2.1

theorem controlledCyclicShift_quaternaryCNOTCount (n N : ℕ) (hN : 1 ≤ N) :
    (controlledCyclicShiftCircuit n N hN).quaternaryCNOTCount = 0 :=
  (controlledCyclicShiftPrefix_bounds n N hN n le_rfl).2.2.1

theorem controlledCyclicShift_cnotCount_le (n N : ℕ) (hN : 1 ≤ N) :
    (controlledCyclicShiftCircuit n N hN).cnotCount ≤ n * (2 * (N / 2) + 2 * (N - 1)) :=
  (controlledCyclicShiftPrefix_bounds n N hN n le_rfl).2.2.2.1

theorem controlledCyclicShift_ternaryCNOTCount_le (n N : ℕ) (hN : 1 ≤ N) :
    (controlledCyclicShiftCircuit n N hN).ternaryCNOTCount ≤ n * (3 * (N - 1)) :=
  (controlledCyclicShiftPrefix_bounds n N hN n le_rfl).2.2.2.2

/-! ### 6. Explicit 3-Layer Halving Cyclic Shift by 1 on `N = 8` (Fig. 6) -/

/-- Layer 1 of the halving cyclic shift by 1 on `N = 8`: 4 disjoint SWAPs
`(0,1), (2,3), (4,5), (6,7)`. -/
def halvingShift8Layer1 : List (Fin 8 × Fin 8) := [(0, 1), (2, 3), (4, 5), (6, 7)]

/-- Layer 2 of the halving cyclic shift by 1 on `N = 8`: 2 disjoint SWAPs `(1,3), (5,7)`. -/
def halvingShift8Layer2 : List (Fin 8 × Fin 8) := [(1, 3), (5, 7)]

/-- Layer 3 of the halving cyclic shift by 1 on `N = 8`: 1 SWAP `(3,7)`. -/
def halvingShift8Layer3 : List (Fin 8 × Fin 8) := [(3, 7)]

/-- Composed 3-layer halving cyclic left shift on `N = 8` (`4 + 2 + 1 = 7` swaps,
depth `3 = log₂ 8`; Fig. 6 and worked example `main.tex:421-447`). -/
def halvingShift8 {α : Type*} (t : Fin 8 → α) : Fin 8 → α :=
  applySwapPairs halvingShift8Layer3
    (applySwapPairs halvingShift8Layer2
      (applySwapPairs halvingShift8Layer1 t))

theorem halvingShift8_layers_disjoint :
    SwapPairsDisjoint halvingShift8Layer1 ∧
    SwapPairsDisjoint halvingShift8Layer2 ∧
    SwapPairsDisjoint halvingShift8Layer3 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

theorem halvingShift8_swap_count :
    halvingShift8Layer1.length + halvingShift8Layer2.length +
      halvingShift8Layer3.length = 7 := by
  decide

/-- Explicit coordinate action of Layer 1 of the 8-element halving shift. -/
theorem halvingShift8Layer1_apply {α : Type*} (t : Fin 8 → α) (i : Fin 8) :
    applySwapPairs halvingShift8Layer1 t i =
      t (match i with
        | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
        | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 6) := by
  fin_cases i <;> simp [halvingShift8Layer1, applySwapPairs]

/-- Explicit coordinate action of Layer 2 of the 8-element halving shift. -/
theorem halvingShift8Layer2_apply {α : Type*} (t : Fin 8 → α) (i : Fin 8) :
    applySwapPairs halvingShift8Layer2 t i =
      t (match i with
        | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 1
        | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 7 | ⟨6, _⟩ => 6 | ⟨7, _⟩ => 5) := by
  fin_cases i <;> simp [halvingShift8Layer2, applySwapPairs]

/-- The 3-layer halving SWAP network realizes `shiftStringLeft 1` identically on every length-8
string (including `ABCDEFGH ↦ BCDEFGHA`, `main.tex:421-447`). -/
theorem halvingShift8_eq_shiftStringLeft_one {α : Type*} (t : Fin 8 → α) :
    halvingShift8 t = shiftStringLeft 1 t := by
  funext i
  fin_cases i <;>
    simp [halvingShift8, halvingShift8Layer1, halvingShift8Layer2, halvingShift8Layer3,
      applySwapPairs, shiftStringLeft]

end Papers.arxiv_2304_03050
