module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayato Isa, "Generalized Werner's formula
   and the connection between trigonometry with target sum problems", arXiv:2311.03398 (v1),
   https://arxiv.org/abs/2311.03398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Target Sum Functions and Index-Swap Symmetry

This module defines the target sum count $T(X_n)$ and the even-positive-sign target sum count
$T_{e,m}(X_n)$ for an integer sequence $X_n = \{b_i \in \mathbb{Z}\}_{i=0}^n$ represented by
`b : Fin (n + 1) → ℤ`, and establishes their basic combinatorial properties and index-swap
invariance.

## Main declarations

- `Papers.arxiv_2311_03398.signVal`: maps `Bool` sign choices to `1` (`true`) or `-1` (`false`).
- `Papers.arxiv_2311_03398.signedSum`: the signed sum $\sum_{i=1}^n e_i b_i$ for
  $e \in \{1, -1\}^n$.
- `Papers.arxiv_2311_03398.targetSum`: $T(X_n)$, the number of sign choices
  $(e_1, \dots, e_n) \in \{1, -1\}^n$ satisfying $\sum_{i=1}^n e_i b_i = b_0$.
- `Papers.arxiv_2311_03398.posSignCount`: count of positive signs among the first $m$ terms
  $b_1, \dots, b_m$.
- `Papers.arxiv_2311_03398.evenPosTargetSum`: $T_{e,m}(X_n)$, the number of sign choices
  satisfying $\sum_{i=1}^n e_i b_i = b_0$ with an even number of positive signs in
  $b_1, \dots, b_m$.
- `Papers.arxiv_2311_03398.targetSum_swap_zero`: invariance $T(X_n) = T(Y_n)$ under swapping the
  $0$-th and $k$-th entries ($0 < k \le n$).

## Source correspondence

- `main.tex`, Section 1.1 (`lines 38-50`): worked example
  `targetSum_example_zero_one_two_three` and definition of $T(X_n)$.
- `main.tex`, Section 1.2 (`lines 52-57`): definitions of $T(X_n)$
  and $T_{e,m}(X_n)$.
- `main.tex`, Section 2, Theorem 1 (`lines 71-76`):
  `targetSum_swap_zero`.
-/

public section

namespace Papers.arxiv_2311_03398

/-- Interpret a boolean choice as a sign in `{1, -1} ⊆ ℤ` (`true ↦ 1`, `false ↦ -1`). -/
def signVal (b : Bool) : ℤ :=
  if b then 1 else -1

lemma signVal_def (b : Bool) : signVal b = if b then 1 else -1 := by
  rw [signVal]

@[simp]
lemma signVal_true : signVal true = 1 := by
  rw [signVal]; rfl

@[simp]
lemma signVal_false : signVal false = -1 := by
  rw [signVal]; rfl

@[simp]
lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp

@[simp]
lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> simp

@[simp]
lemma signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by
  cases b <;> simp

/-- Signed sum $\sum_{i=1}^n e_i b_i$ of the tail entries `b 1, ..., b n` under sign choice `s`. -/
def signedSum {n : ℕ} (b : Fin (n + 1) → ℤ) (s : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, signVal (s i) * b i.succ

lemma signedSum_def {n : ℕ} (b : Fin (n + 1) → ℤ) (s : Fin n → Bool) :
    signedSum b s = ∑ i : Fin n, signVal (s i) * b i.succ := by
  rw [signedSum]

@[simp]
lemma signedSum_zero (b : Fin 1 → ℤ) (s : Fin 0 → Bool) : signedSum b s = 0 := by
  simp [signedSum]

lemma signedSum_snoc {n : ℕ} (b : Fin (n + 2) → ℤ) (s : Fin n → Bool) (c : Bool) :
    signedSum b (Fin.snoc s c) =
      signedSum (b ∘ Fin.castSucc) s + signVal c * b (Fin.last (n + 1)) := by
  simp only [signedSum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Function.comp_apply, Fin.succ_castSucc, Fin.succ_last]

/-- The target sum count $T(X_n)$: the number of sign choices `(e₁, ..., eₙ) ∈ {1, -1}^n`
satisfying `e₁ b₁ + ... + eₙ bₙ = b₀`. -/
def targetSum {n : ℕ} (b : Fin (n + 1) → ℤ) : ℕ :=
  Finset.card (Finset.univ.filter fun s : Fin n → Bool ↦ signedSum b s = b 0)

lemma targetSum_def {n : ℕ} (b : Fin (n + 1) → ℤ) :
    targetSum b =
      Finset.card (Finset.univ.filter fun s : Fin n → Bool ↦ signedSum b s = b 0) := by
  rw [targetSum]

/-- The target sum count $T(X_n)$ never exceeds the total number $2^n$ of sign choices. -/
theorem targetSum_le_two_pow {n : ℕ} (b : Fin (n + 1) → ℤ) : targetSum b ≤ 2 ^ n := by
  calc
    targetSum b ≤ Finset.card (Finset.univ : Finset (Fin n → Bool)) :=
      Finset.card_filter_le _ _
    _ = 2 ^ n := by simp

/-- Worked example from Section 1.1: for `X₃ = (0, 1, 2, 3)`, there are `2` sign choices
(`+1 + 2 - 3 = 0` and `-1 - 2 + 3 = 0`) achieving target `0`. -/
theorem targetSum_example_zero_one_two_three :
    targetSum (![0, 1, 2, 3] : Fin 4 → ℤ) = 2 := by
  rw [targetSum_def]
  simp only [signedSum_def]
  decide

/-- Number of positive signs (`true`) among the entries `b₁, ..., bₘ` (for `1 ≤ j ≤ m`). -/
def posSignCount {n : ℕ} (m : ℤ) (s : Fin n → Bool) : ℕ :=
  Finset.card (Finset.univ.filter fun i : Fin n ↦ (i.1 + 1 : ℤ) ≤ m ∧ s i = true)

lemma posSignCount_def {n : ℕ} (m : ℤ) (s : Fin n → Bool) :
    posSignCount m s =
      Finset.card (Finset.univ.filter fun i : Fin n ↦ (i.1 + 1 : ℤ) ≤ m ∧ s i = true) := by
  rw [posSignCount]

@[simp]
lemma posSignCount_neg_one {n : ℕ} (s : Fin n → Bool) : posSignCount (-1) s = 0 := by
  rw [posSignCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  omega

@[simp]
lemma posSignCount_zero {n : ℕ} (s : Fin n → Bool) : posSignCount 0 s = 0 := by
  rw [posSignCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  omega

/-- The even-positive-sign target sum count $T_{e,m}(X_n)$: the number of sign choices
`(e₁, ..., eₙ) ∈ {1, -1}^n` satisfying `e₁ b₁ + ... + eₙ bₙ = b₀` such that the number of
positive signs among `b₁, ..., bₘ` is even. -/
def evenPosTargetSum {n : ℕ} (b : Fin (n + 1) → ℤ) (m : ℤ) : ℕ :=
  Finset.card (Finset.univ.filter fun s : Fin n → Bool ↦
    signedSum b s = b 0 ∧ Even (posSignCount m s))

lemma evenPosTargetSum_def {n : ℕ} (b : Fin (n + 1) → ℤ) (m : ℤ) :
    evenPosTargetSum b m =
      Finset.card (Finset.univ.filter fun s : Fin n → Bool ↦
        signedSum b s = b 0 ∧ Even (posSignCount m s)) := by
  rw [evenPosTargetSum]

@[simp]
lemma evenPosTargetSum_neg_one {n : ℕ} (b : Fin (n + 1) → ℤ) :
    evenPosTargetSum b (-1) = targetSum b := by
  simp [evenPosTargetSum, targetSum]

@[simp]
lemma evenPosTargetSum_zero {n : ℕ} (b : Fin (n + 1) → ℤ) :
    evenPosTargetSum b 0 = targetSum b := by
  simp [evenPosTargetSum, targetSum]

/-- `T_{e,m}(X_n) ≤ T(X_n)` for all sequences `X_n` and integers `m`. -/
theorem evenPosTargetSum_le_targetSum {n : ℕ} (b : Fin (n + 1) → ℤ) (m : ℤ) :
    evenPosTargetSum b m ≤ targetSum b := by
  rw [evenPosTargetSum_def, targetSum_def]
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact hs.1

/-- Sanity check on $T_{e,1}(X_3)$ for `X₃ = (0, 1, 2, 3)`: only `-1 - 2 + 3 = 0` uses an even
number (`0`) of positive signs on `b₁`, so `T_{e,1}(X₃) = 1`. -/
theorem evenPosTargetSum_example_zero_one_two_three :
    evenPosTargetSum (![0, 1, 2, 3] : Fin 4 → ℤ) 1 = 1 := by
  rw [evenPosTargetSum_def]
  simp only [signedSum_def, posSignCount_def]
  decide

private def swapZeroSignInvolution {n : ℕ} (j₀ : Fin n) (s : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if i = j₀ then s j₀ else !(s j₀ == s i)

private lemma swapZeroSignInvolution_involutive {n : ℕ} (j₀ : Fin n) :
    Function.Involutive (swapZeroSignInvolution j₀) := by
  intro s
  funext i
  simp only [swapZeroSignInvolution]
  split_ifs with hi
  · subst hi; rfl
  · cases hj : s j₀ <;> cases hsi : s i <;> rfl

private lemma signVal_swapZeroSignInvolution_of_ne {n : ℕ} (j₀ i : Fin n) (hi : i ≠ j₀)
    (s : Fin n → Bool) :
    signVal (swapZeroSignInvolution j₀ s i) = -(signVal (s j₀) * signVal (s i)) := by
  simp only [swapZeroSignInvolution, hi, ↓reduceIte]
  cases hj : s j₀ <;> cases hsi : s i <;> simp

private lemma signedSum_swap_zero_iff {n : ℕ} (b : Fin (n + 1) → ℤ) (j₀ : Fin n)
    (s : Fin n → Bool) :
    signedSum (b ∘ Equiv.swap 0 j₀.succ) (swapZeroSignInvolution j₀ s) =
      (b ∘ Equiv.swap 0 j₀.succ) 0 ↔ signedSum b s = b 0 := by
  have hsum' :
      signedSum (b ∘ Equiv.swap 0 j₀.succ) (swapZeroSignInvolution j₀ s) =
        signVal (s j₀) * b 0 +
          ∑ i ∈ Finset.univ.erase j₀,
            -(signVal (s j₀) * signVal (s i)) * b i.succ := by
    rw [signedSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    congr 1
    · simp [swapZeroSignInvolution, Equiv.swap_apply_right]
    · apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
      have hne_succ : i.succ ≠ j₀.succ := Fin.succ_injective _ |>.ne hne
      have hne_zero : i.succ ≠ 0 := Fin.succ_ne_zero i
      rw [signVal_swapZeroSignInvolution_of_ne j₀ i hne s]
      simp [Equiv.swap_apply_of_ne_of_ne hne_zero hne_succ]
  have hsum :
      signedSum b s =
        signVal (s j₀) * b j₀.succ +
          ∑ i ∈ Finset.univ.erase j₀, signVal (s i) * b i.succ := by
    rw [signedSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hswap0 : (b ∘ Equiv.swap 0 j₀.succ) 0 = b j₀.succ := by
    simp [Equiv.swap_apply_left]
  rw [hsum', hsum, hswap0]
  set R : ℤ := ∑ i ∈ Finset.univ.erase j₀, signVal (s i) * b i.succ
  have hfactor :
      (∑ i ∈ Finset.univ.erase j₀, -(signVal (s j₀) * signVal (s i)) * b i.succ) =
        -signVal (s j₀) * R := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfactor]
  cases h : s j₀ <;> simp only [signVal_true, signVal_false] <;> constructor <;> intro heq <;>
    linarith

/-- **Theorem 1** (`main.tex`, lines 71–73): For every sequence $X_n = \{b_i\}_{i=0}^n$ and every
$0 < k \le n$, swapping the $0$-th and $k$-th terms leaves $T(X_n)$ invariant. -/
theorem targetSum_swap_zero {n : ℕ} (b : Fin (n + 1) → ℤ) {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    targetSum (b ∘ Equiv.swap 0 ⟨k, Nat.lt_succ_of_le hkn⟩) = targetSum b := by
  let j₀ : Fin n := ⟨k - 1, by omega⟩
  have hj₀_succ : j₀.succ = ⟨k, Nat.lt_succ_of_le hkn⟩ := by
    ext
    simp [j₀, Nat.sub_add_cancel hk0]
  rw [← hj₀_succ, targetSum_def, targetSum_def]
  symm
  refine Finset.card_bij (fun s _ ↦ swapZeroSignInvolution j₀ s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact (signedSum_swap_zero_iff b j₀ s).mpr hs
  · intro s₁ _ s₂ _ h
    exact (swapZeroSignInvolution_involutive j₀).injective h
  · intro s' hs'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs'
    refine ⟨swapZeroSignInvolution j₀ s', ?_, swapZeroSignInvolution_involutive j₀ s'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← signedSum_swap_zero_iff b j₀, swapZeroSignInvolution_involutive j₀]
    exact hs'

/-- Negating the entire sequence $X_n$ leaves $T(X_n)$ unchanged. -/
theorem targetSum_neg {n : ℕ} (b : Fin (n + 1) → ℤ) :
    targetSum (-b) = targetSum b := by
  rw [targetSum_def, targetSum_def]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, signedSum_def,
    mul_neg, Finset.sum_neg_distrib, neg_inj]

end Papers.arxiv_2311_03398
end
