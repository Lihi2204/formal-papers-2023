module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-Sided-Error Noisy Backtracking Binary Search

To preserve the paper's `O(log n)` binary-search iteration bound (`main.tex:222, 332, 574`) under
constant-error quantum decision oracles without incurring a `log log n` union-bound blowup, this
module formalizes a Feige–Raghavan–Peleg–Upfal backtracking random walk on the complete binary
search tree of height `H = Nat.clog 2 (N + 1)` specialized to **one-sided-error** oracles
(zero false positives, true-positive probability `≥ 7/8`).

## Main definitions

- `Papers.arxiv_2309_01250.heapLo`, `heapHi`, `heapMid`: interval endpoints of binary-heap node
  `v ∈ {1, ..., 2^(H+1) - 1}` in the complete binary search tree of height `H`.
- `Papers.arxiv_2309_01250.heapDist`: shortest-path tree distance between two binary-heap nodes.
- `Papers.arxiv_2309_01250.noisyBinSearchStep`, `noisyBinSearchDist`: exact Markov transition
  kernel and `T`-step state distribution of the one-sided-error backtracking binary search
  (at most `2` oracle tests per step).
- `Papers.arxiv_2309_01250.noisyBinSearchOutputProb`: probability mass of returning integer `d`.

## Main results

- `Papers.arxiv_2309_01250.noisyBinSearch_potential_le`: exponential potential contraction
  `∑ v, dist T v * (2 ^ heapDist v target - 1) ≤ (3 / 4) ^ T * (2 ^ H - 1)`.
- `Papers.arxiv_2309_01250.noisyBinSearch_success_ge_two_thirds`: in `T = 3 * H + 4` steps
  (at most `6 * Nat.clog 2 (N + 1) + 8` oracle calls), returns `opt` with probability `≥ 2 / 3`.
- `Papers.arxiv_2309_01250.noisyBinSearch_success_ge_five_sixths`: in `T = 3 * H + 7` steps
  (at most `6 * Nat.clog 2 (N + 1) + 14` oracle calls), returns `opt` with probability `≥ 5 / 6`.
-/

namespace Papers.arxiv_2309_01250

public section

/-! ### Binary-Heap Tree Coordinates and Distance -/

/-- Left endpoint of the search interval represented by heap node `v` in a tree of height `H`. -/
@[expose] def heapLo (H v : ℕ) : ℕ :=
  v * 2 ^ (H - Nat.log 2 v) - 2 ^ H

/-- Right endpoint of the search interval represented by heap node `v` in a tree of height `H`. -/
@[expose] def heapHi (H v : ℕ) : ℕ :=
  (v + 1) * 2 ^ (H - Nat.log 2 v) - 1 - 2 ^ H

/-- Start of the right child's interval for an internal heap node `v` (`1 ≤ v < 2 ^ H`). -/
@[expose] def heapMid (H v : ℕ) : ℕ :=
  (2 * v + 1) * 2 ^ (H - Nat.log 2 v - 1) - 2 ^ H

/-- Shortest-path tree distance between positive binary-heap nodes `v` and `s`. -/
@[expose] def heapDist (v s : ℕ) : ℕ :=
  if v = s then 0
  else if v < s then heapDist v (s / 2) + 1
  else heapDist (v / 2) s + 1
termination_by v + s
decreasing_by
  all_goals omega

/-- Binary-heap ancestor relation: `u` is an ancestor of `w` iff `w / 2^k = u` for some `k`. -/
private def IsHeapAnc (u w : ℕ) : Prop :=
  0 < u ∧ ∃ k : ℕ, w / 2 ^ k = u

private theorem div_eq_iff_bounds {a b c : ℕ} (hb : 0 < b) :
    a / b = c ↔ c * b ≤ a ∧ a < (c + 1) * b := by
  constructor
  · rintro rfl
    refine ⟨Nat.div_mul_le_self a b, ?_⟩
    have := Nat.lt_div_mul_add (a := a) hb
    have hmul : (a / b + 1) * b = a / b * b + b := by ring
    omega
  · rintro ⟨h1, h2⟩
    have hle : c ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr h1
    have hlt : a / b < c + 1 := (Nat.div_lt_iff_lt_mul hb).mpr h2
    omega

private theorem heapDist_self (v : ℕ) : heapDist v v = 0 := by
  rw [heapDist]; simp

private theorem heapDist_eq_zero_iff (v s : ℕ) : heapDist v s = 0 ↔ v = s := by
  constructor
  · intro h
    rw [heapDist] at h
    by_cases h1 : v = s
    · exact h1
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : v < s <;> simp [h2] at h
  · rintro rfl; exact heapDist_self v

private theorem heapDist_of_anc {v s k : ℕ} (hv : 0 < v) (hk : s / 2 ^ k = v) :
    heapDist v s = k := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hk
    rw [hk, heapDist_self]
  | succ k ih =>
    have hdiv : (s / 2) / 2 ^ k = v := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ]
      exact hk
    have hvs : v < s := by
      have hge : 2 ^ (k + 1) * v ≤ s := by
        rw [← hk]; exact Nat.mul_div_le s (2 ^ (k + 1))
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    rw [heapDist]
    simp only [show v ≠ s by omega, ↓reduceIte, hvs, ih hdiv]

private theorem heapDist_div_two_of_not_anc {v s : ℕ} (hv : 2 ≤ v) (hs : 1 ≤ s)
    (hnot : ¬ IsHeapAnc v s) :
    heapDist v s = heapDist (v / 2) s + 1 := by
  induction hsum : v + s using Nat.strong_induction_on generalizing v s with
  | ind n ih =>
    have hne : v ≠ s := by
      rintro rfl
      exact hnot ⟨by omega, 0, by simp⟩
    by_cases hlt : v < s
    · have hnot' : ¬ IsHeapAnc v (s / 2) := by
        rintro ⟨hv0, k, hk⟩
        refine hnot ⟨hv0, k + 1, ?_⟩
        rw [pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]
        exact hk
      have hs2 : 1 ≤ s / 2 := by omega
      have hsub := ih (v + s / 2) (by omega) hv hs2 hnot' rfl
      have hv2_lt : v / 2 < s := by omega
      have hL : heapDist v s = heapDist v (s / 2) + 1 := by
        rw [heapDist]; simp only [hne, ↓reduceIte, hlt]
      have hR : heapDist (v / 2) s = heapDist (v / 2) (s / 2) + 1 := by
        rw [heapDist]; simp only [show v / 2 ≠ s by omega, ↓reduceIte, hv2_lt]
      omega
    · rw [heapDist]
      simp only [hne, hlt, ↓reduceIte]

private theorem pow_log_mul_sub {H v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2 ^ (H + 1)) :
    Nat.log 2 v ≤ H ∧
      2 ^ H ≤ v * 2 ^ (H - Nat.log 2 v) ∧
      (v + 1) * 2 ^ (H - Nat.log 2 v) ≤ 2 ^ (H + 1) := by
  have hlog : Nat.log 2 v ≤ H := by
    have hlt := Nat.log_lt_of_lt_pow (by omega : v ≠ 0) hv2
    omega
  have h1 : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 (by omega)
  have h2 : v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
  have hpow : 2 ^ Nat.log 2 v * 2 ^ (H - Nat.log 2 v) = 2 ^ H := by
    rw [← pow_add, Nat.add_sub_of_le hlog]
  refine ⟨hlog, ?_, ?_⟩
  · calc 2 ^ H = 2 ^ Nat.log 2 v * 2 ^ (H - Nat.log 2 v) := hpow.symm
      _ ≤ v * 2 ^ (H - Nat.log 2 v) := Nat.mul_le_mul_right _ h1
  · calc (v + 1) * 2 ^ (H - Nat.log 2 v)
        ≤ 2 ^ (Nat.log 2 v + 1) * 2 ^ (H - Nat.log 2 v) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (Nat.log 2 v + 1 + (H - Nat.log 2 v)) := (pow_add 2 _ _).symm
      _ = 2 ^ (H + 1) := by congr 1; omega

private theorem log_two_mul {v : ℕ} (hv : 1 ≤ v) : Nat.log 2 (2 * v) = Nat.log 2 v + 1 := by
  rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]

private theorem log_two_mul_add_one {v : ℕ} (hv : 1 ≤ v) :
    Nat.log 2 (2 * v + 1) = Nat.log 2 v + 1 := by
  have h1 : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 (by omega)
  have h2 : v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
  apply le_antisymm
  · have hlt : 2 * v + 1 < 2 ^ (Nat.log 2 v + 1 + 1) := by
      have : 2 ^ (Nat.log 2 v + 1 + 1) = 2 * 2 ^ (Nat.log 2 v + 1) := by ring
      omega
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  · apply Nat.le_log_of_pow_le (by norm_num)
    have : 2 ^ (Nat.log 2 v + 1) = 2 * 2 ^ Nat.log 2 v := by ring
    omega

private theorem log_div_two (v : ℕ) : Nat.log 2 (v / 2) = Nat.log 2 v - 1 := by
  rw [Nat.log_div_base]

private theorem heapLo_div_two_le {H v : ℕ} (hv : 2 ≤ v) (hv2 : v < 2 ^ (H + 1)) :
    heapLo H (v / 2) ≤ heapLo H v := by
  have hlog : 1 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by norm_num) (by simpa using hv)
  have hlogH := (pow_log_mul_sub (by omega) hv2).1
  simp only [heapLo, log_div_two]
  have heq : H - (Nat.log 2 v - 1) = (H - Nat.log 2 v) + 1 := by omega
  rw [heq, pow_succ]
  have hmul : v / 2 * (2 ^ (H - Nat.log 2 v) * 2) ≤ v * 2 ^ (H - Nat.log 2 v) := by
    have : v / 2 * 2 ≤ v := Nat.div_mul_le_self v 2
    calc v / 2 * (2 ^ (H - Nat.log 2 v) * 2)
        = (v / 2 * 2) * 2 ^ (H - Nat.log 2 v) := by ring
      _ ≤ v * 2 ^ (H - Nat.log 2 v) := Nat.mul_le_mul_right _ this
  exact Nat.sub_le_sub_right hmul (2 ^ H)

private theorem heapLo_one (H : ℕ) : heapLo H 1 = 0 := by
  simp [heapLo]

private theorem heapHi_one (H : ℕ) : heapHi H 1 = 2 ^ H - 1 := by
  simp only [heapHi, Nat.log_one_right, Nat.sub_zero]
  have hpos : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  omega

private theorem heapLo_leaf {H v : ℕ} (hv1 : 2 ^ H ≤ v) (hv2 : v < 2 ^ (H + 1)) :
    heapLo H v = v - 2 ^ H := by
  have hlog : Nat.log 2 v = H := by
    apply le_antisymm
    · have := Nat.log_lt_of_lt_pow (by have : 1 ≤ 2 ^ H := Nat.one_le_two_pow; omega) hv2
      omega
    · exact Nat.le_log_of_pow_le (by norm_num) hv1
  simp [heapLo, hlog]

private theorem heapHi_leaf {H v : ℕ} (hv1 : 2 ^ H ≤ v) (hv2 : v < 2 ^ (H + 1)) :
    heapHi H v = v - 2 ^ H := by
  have hlog : Nat.log 2 v = H := by
    apply le_antisymm
    · have := Nat.log_lt_of_lt_pow (by have : 1 ≤ 2 ^ H := Nat.one_le_two_pow; omega) hv2
      omega
    · exact Nat.le_log_of_pow_le (by norm_num) hv1
  simp only [heapHi, hlog, Nat.sub_self, pow_zero, mul_one]
  omega

private theorem heapLo_left {H v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2 ^ H) :
    heapLo H (2 * v) = heapLo H v := by
  have hlog : Nat.log 2 v < H := Nat.log_lt_of_lt_pow (by omega) hv2
  simp only [heapLo, log_two_mul hv1]
  have heq : 2 * v * 2 ^ (H - (Nat.log 2 v + 1)) = v * 2 ^ (H - Nat.log 2 v) := by
    have : H - Nat.log 2 v = (H - (Nat.log 2 v + 1)) + 1 := by omega
    rw [this, pow_succ]; ring
  rw [heq]

private theorem heapLo_right {H v : ℕ} (hv1 : 1 ≤ v) :
    heapLo H (2 * v + 1) = heapMid H v := by
  simp only [heapLo, heapMid, log_two_mul_add_one hv1]
  rfl

private theorem heapHi_left {H v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2 ^ H) :
    heapHi H (2 * v) + 1 = heapMid H v := by
  have hlog : Nat.log 2 v < H := Nat.log_lt_of_lt_pow (by omega) hv2
  have hv_lt2 : v < 2 ^ (H + 1) := by
    have : 2 ^ H ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hge : 2 ^ H < (2 * v + 1) * 2 ^ (H - Nat.log 2 v - 1) := by
    have h := (pow_log_mul_sub hv1 hv_lt2).2.1
    have hpow : 2 ^ (H - Nat.log 2 v) = 2 * 2 ^ (H - Nat.log 2 v - 1) := by
      conv_lhs => rw [show H - Nat.log 2 v = (H - Nat.log 2 v - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow] at h
    have hpos : 1 ≤ 2 ^ (H - Nat.log 2 v - 1) := Nat.one_le_two_pow
    nlinarith
  simp only [heapHi, heapMid, log_two_mul hv1]
  have hsub : H - (Nat.log 2 v + 1) = H - Nat.log 2 v - 1 := by omega
  rw [hsub]
  omega

private theorem heapHi_right {H v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2 ^ H) :
    heapHi H (2 * v + 1) = heapHi H v := by
  have hlog : Nat.log 2 v < H := Nat.log_lt_of_lt_pow (by omega) hv2
  simp only [heapHi, log_two_mul_add_one hv1]
  have heq : (2 * v + 1 + 1) * 2 ^ (H - (Nat.log 2 v + 1)) =
      (v + 1) * 2 ^ (H - Nat.log 2 v) := by
    have : H - Nat.log 2 v = (H - (Nat.log 2 v + 1)) + 1 := by omega
    rw [this, pow_succ]; ring
  rw [heq]

private theorem isHeapAnc_target_iff {H opt v : ℕ} (hopt : opt < 2 ^ H)
    (hv1 : 1 ≤ v) (hv2 : v < 2 ^ (H + 1)) :
    IsHeapAnc v (2 ^ H + opt) ↔ heapLo H v ≤ opt ∧ opt ≤ heapHi H v := by
  have ⟨hlog, hge, hle⟩ := pow_log_mul_sub hv1 hv2
  set h := H - Nat.log 2 v
  have hpow_pos : 0 < 2 ^ h := Nat.two_pow_pos h
  have hsucc : (v + 1) * 2 ^ h = v * 2 ^ h + 2 ^ h := by ring
  have hdiv_iff : (2 ^ H + opt) / 2 ^ h = v ↔ heapLo H v ≤ opt ∧ opt ≤ heapHi H v := by
    rw [div_eq_iff_bounds hpow_pos, heapLo, heapHi]
    change v * 2 ^ h ≤ 2 ^ H + opt ∧ 2 ^ H + opt < (v + 1) * 2 ^ h ↔
      v * 2 ^ h - 2 ^ H ≤ opt ∧ opt ≤ (v + 1) * 2 ^ h - 1 - 2 ^ H
    omega
  constructor
  · rintro ⟨_, k, hk⟩
    have hks : k = h := by
      have hlog_div : Nat.log 2 ((2 ^ H + opt) / 2 ^ k) = Nat.log 2 v := congrArg (Nat.log 2) hk
      have hkd : k ≤ H := by
        by_contra hgt
        have hlt : 2 ^ H + opt < 2 ^ k := by
          have : 2 ^ (H + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ] at this; omega
        rw [Nat.div_eq_of_lt hlt] at hk; omega
      have h1 : 2 ^ (H - k) ≤ (2 ^ H + opt) / 2 ^ k := by
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos k), ← pow_add, Nat.sub_add_cancel hkd]
        omega
      have h2 : (2 ^ H + opt) / 2 ^ k < 2 ^ (H - k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← pow_add]
        have : H - k + 1 + k = H + 1 := by omega
        rw [this, pow_succ]; omega
      have hlog_q : Nat.log 2 ((2 ^ H + opt) / 2 ^ k) = H - k := by
        apply le_antisymm
        · have := Nat.log_lt_of_lt_pow (by rw [hk]; omega) h2; omega
        · exact Nat.le_log_of_pow_le (by norm_num) h1
      omega
    subst hks
    exact hdiv_iff.mp hk
  · intro hbounds
    exact ⟨by omega, h, hdiv_iff.mpr hbounds⟩

private theorem heapDist_of_isHeapAnc_target {H opt v : ℕ} (hopt : opt < 2 ^ H)
    (hv1 : 1 ≤ v) (hv2 : v < 2 ^ (H + 1)) (hanc : IsHeapAnc v (2 ^ H + opt)) :
    heapDist v (2 ^ H + opt) = H - Nat.log 2 v := by
  have ⟨hlo, hhi⟩ := (isHeapAnc_target_iff hopt hv1 hv2).mp hanc
  have ⟨_, hge, _⟩ := pow_log_mul_sub hv1 hv2
  have hpow_pos : 0 < 2 ^ (H - Nat.log 2 v) := Nat.two_pow_pos _
  have hsucc : (v + 1) * 2 ^ (H - Nat.log 2 v) =
      v * 2 ^ (H - Nat.log 2 v) + 2 ^ (H - Nat.log 2 v) := by ring
  have hdiv : (2 ^ H + opt) / 2 ^ (H - Nat.log 2 v) = v := by
    rw [div_eq_iff_bounds hpow_pos]
    simp only [heapLo, heapHi] at hlo hhi
    omega
  exact heapDist_of_anc (by omega) hdiv

private theorem heapDist_one_target {H opt : ℕ} (hopt : opt < 2 ^ H) :
    heapDist 1 (2 ^ H + opt) = H := by
  have hdiv : (2 ^ H + opt) / 2 ^ H = 1 := by
    rw [div_eq_iff_bounds (Nat.two_pow_pos H)]
    omega
  exact heapDist_of_anc (by norm_num) hdiv

/-! ### One-Sided-Error Backtracking Binary Search Markov Chain -/

/-- Transition probability `P(v → w)` for one step of the one-sided-error backtracking binary
search on `[0, N]` driven by an oracle `q : ℕ → ℝ` (`q d` = probability of answering YES on `d`).
Uses at most `2` oracle queries per step. -/
noncomputable def noisyBinSearchStep (N : ℕ) (q : ℕ → ℝ)
    (v w : Fin (2 ^ (Nat.clog 2 (N + 1) + 1))) : ℝ :=
  let H := Nat.clog 2 (N + 1)
  if v.val = 0 then
    if w.val = 0 then 1 else 0
  else
    let p1 := if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0
    if 2 ^ H ≤ v.val then
      (if w.val = v.val / 2 then p1 else 0) +
      (if w.val = v.val then 1 - p1 else 0)
    else
      let p2 := if heapMid H v.val ≤ N then q (heapMid H v.val) else 0
      (if w.val = v.val / 2 then p1 else 0) +
      (if w.val = 2 * v.val + 1 then (1 - p1) * p2 else 0) +
      (if w.val = 2 * v.val then (1 - p1) * (1 - p2) else 0)

/-- State distribution after `T` steps of the one-sided-error backtracking binary search starting at
the root `v = 1`. -/
noncomputable def noisyBinSearchDist (N : ℕ) (q : ℕ → ℝ) :
    ℕ → Fin (2 ^ (Nat.clog 2 (N + 1) + 1)) → ℝ
  | 0, w => if w.val = 1 then 1 else 0
  | T + 1, w => ∑ v, noisyBinSearchDist N q T v * noisyBinSearchStep N q v w

/-- Probability that the `T`-step backtracking binary search outputs candidate value `d`. -/
noncomputable def noisyBinSearchOutputProb (N : ℕ) (q : ℕ → ℝ) (T d : ℕ) : ℝ :=
  ∑ v : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)) with
    1 ≤ v.val ∧ heapLo (Nat.clog 2 (N + 1)) v.val = d,
    noisyBinSearchDist N q T v

/-- Maximum number of oracle queries performed in `T` steps of the backtracking binary search. -/
@[expose] def noisyBinSearchQueries (T : ℕ) : ℕ :=
  2 * T

/-- Each step of the backtracking binary search makes at most `2` oracle queries. -/
theorem noisyBinSearchQueries_le (T : ℕ) : noisyBinSearchQueries T ≤ 2 * T :=
  le_rfl

private theorem noisyBinSearchStep_nonneg {N : ℕ} {q : ℕ → ℝ}
    (hq0 : ∀ d, 0 ≤ q d) (hq1 : ∀ d, q d ≤ 1)
    (v w : Fin (2 ^ (Nat.clog 2 (N + 1) + 1))) :
    0 ≤ noisyBinSearchStep N q v w := by
  let H := Nat.clog 2 (N + 1)
  simp only [noisyBinSearchStep]
  by_cases hv : v.val = 0
  · simp only [hv, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hv, ↓reduceIte]
    have hp1_0 : 0 ≤ if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0 := by
      split_ifs
      · exact hq0 _
      · exact le_rfl
    have hp1_1 : (if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0) ≤ 1 := by
      split_ifs
      · exact hq1 _
      · norm_num
    by_cases hleaf : 2 ^ H ≤ v.val
    · simp only [H] at hleaf hp1_0 hp1_1
      simp only [hleaf, ↓reduceIte]
      apply add_nonneg
      · by_cases hw : w.val = v.val / 2
        · simp only [hw, ↓reduceIte]; exact hp1_0
        · simp only [hw, ↓reduceIte]; exact le_rfl
      · by_cases hw : w.val = v.val
        · simp only [hw, ↓reduceIte]; linarith
        · simp only [hw, ↓reduceIte]; exact le_rfl
    · have hp2_0 : 0 ≤ if heapMid H v.val ≤ N then q (heapMid H v.val) else 0 := by
        split_ifs
        · exact hq0 _
        · exact le_rfl
      have hp2_1 : (if heapMid H v.val ≤ N then q (heapMid H v.val) else 0) ≤ 1 := by
        split_ifs
        · exact hq1 _
        · norm_num
      simp only [H] at hleaf hp1_0 hp1_1 hp2_0 hp2_1
      simp only [hleaf, ↓reduceIte]
      have hm1 : 0 ≤ (1 - if heapHi (Nat.clog 2 (N + 1)) v.val + 1 ≤ N then
          q (heapHi (Nat.clog 2 (N + 1)) v.val + 1) else 0) *
          (if heapMid (Nat.clog 2 (N + 1)) v.val ≤ N then
            q (heapMid (Nat.clog 2 (N + 1)) v.val) else 0) :=
        mul_nonneg (by linarith) hp2_0
      have hm2 : 0 ≤ (1 - if heapHi (Nat.clog 2 (N + 1)) v.val + 1 ≤ N then
          q (heapHi (Nat.clog 2 (N + 1)) v.val + 1) else 0) *
          (1 - if heapMid (Nat.clog 2 (N + 1)) v.val ≤ N then
            q (heapMid (Nat.clog 2 (N + 1)) v.val) else 0) :=
        mul_nonneg (by linarith) (by linarith)
      apply add_nonneg
      · apply add_nonneg
        · by_cases hw : w.val = v.val / 2
          · simp only [hw, ↓reduceIte]; exact hp1_0
          · simp only [hw, ↓reduceIte]; exact le_rfl
        · by_cases hw : w.val = 2 * v.val + 1
          · simp only [hw, ↓reduceIte]; exact hm1
          · simp only [hw, ↓reduceIte]; exact le_rfl
      · by_cases hw : w.val = 2 * v.val
        · simp only [hw, ↓reduceIte]; exact hm2
        · simp only [hw, ↓reduceIte]; exact le_rfl

private theorem sum_ite_val_mul {M : ℕ} (a : ℕ) (ha : a < M) (c : ℝ) (f : Fin M → ℝ) :
    ∑ w : Fin M, (if w.val = a then c else 0) * f w = c * f ⟨a, ha⟩ := by
  have heq : ∀ w : Fin M,
      (if w.val = a then c else 0) * f w = if w = ⟨a, ha⟩ then c * f w else 0 := fun w ↦ by
    by_cases hw : w = ⟨a, ha⟩
    · subst hw; simp
    · have hne : w.val ≠ a := fun h ↦ hw (Fin.ext h)
      simp [hw, hne]
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem sum_noisyBinSearchStep_mul (N : ℕ) (q : ℕ → ℝ)
    (v : Fin (2 ^ (Nat.clog 2 (N + 1) + 1))) (hv : 1 ≤ v.val)
    (f : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)) → ℝ) :
    let H := Nat.clog 2 (N + 1)
    let p1 := if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0
    ∑ w, noisyBinSearchStep N q v w * f w =
      if hleaf : 2 ^ H ≤ v.val then
        p1 * f ⟨v.val / 2, by omega⟩ + (1 - p1) * f v
      else
        let p2 := if heapMid H v.val ≤ N then q (heapMid H v.val) else 0
        p1 * f ⟨v.val / 2, by omega⟩ +
        (1 - p1) * p2 * f ⟨2 * v.val + 1, by
          have : 2 ^ (Nat.clog 2 (N + 1) + 1) = 2 ^ Nat.clog 2 (N + 1) * 2 := pow_succ _ _
          dsimp only [H] at hleaf; omega⟩ +
        (1 - p1) * (1 - p2) * f ⟨2 * v.val, by
          have : 2 ^ (Nat.clog 2 (N + 1) + 1) = 2 ^ Nat.clog 2 (N + 1) * 2 := pow_succ _ _
          dsimp only [H] at hleaf; omega⟩ := by
  simp only [noisyBinSearchStep, show v.val ≠ 0 by omega, ↓reduceIte]
  by_cases hleaf : 2 ^ Nat.clog 2 (N + 1) ≤ v.val
  · simp only [hleaf, ↓reduceIte, ↓reduceDIte, add_mul, Finset.sum_add_distrib]
    rw [sum_ite_val_mul (v.val / 2) (by omega), sum_ite_val_mul v.val v.isLt]
  · simp only [hleaf, ↓reduceIte, ↓reduceDIte, add_mul, Finset.sum_add_distrib]
    have hpow2 : 2 ^ (Nat.clog 2 (N + 1) + 1) = 2 ^ Nat.clog 2 (N + 1) * 2 := pow_succ _ _
    rw [sum_ite_val_mul (v.val / 2) (by omega),
      sum_ite_val_mul (2 * v.val + 1) (by omega),
      sum_ite_val_mul (2 * v.val) (by omega)]

/-- The state distribution is nonnegative at every step. -/
theorem noisyBinSearchDist_nonneg {N : ℕ} {q : ℕ → ℝ}
    (hq0 : ∀ d, 0 ≤ q d) (hq1 : ∀ d, q d ≤ 1)
    (T : ℕ) (w : Fin (2 ^ (Nat.clog 2 (N + 1) + 1))) :
    0 ≤ noisyBinSearchDist N q T w := by
  induction T generalizing w with
  | zero => simp only [noisyBinSearchDist]; split_ifs <;> norm_num
  | succ T ih =>
    exact Finset.sum_nonneg fun v _ ↦
      mul_nonneg (ih v) (noisyBinSearchStep_nonneg hq0 hq1 v w)

/-- The output probability of any candidate value `d` is nonnegative. -/
theorem noisyBinSearchOutputProb_nonneg {N : ℕ} {q : ℕ → ℝ}
    (hq0 : ∀ d, 0 ≤ q d) (hq1 : ∀ d, q d ≤ 1) (T d : ℕ) :
    0 ≤ noisyBinSearchOutputProb N q T d :=
  Finset.sum_nonneg fun v _ ↦ noisyBinSearchDist_nonneg hq0 hq1 T v

/-- The state distribution sums to `1` at every step. -/
theorem sum_noisyBinSearchDist (N : ℕ) (q : ℕ → ℝ) (T : ℕ) :
    ∑ w, noisyBinSearchDist N q T w = 1 := by
  induction T with
  | zero =>
    have h1 : 1 < 2 ^ (Nat.clog 2 (N + 1) + 1) := by
      have : 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have := sum_ite_val_mul (M := 2 ^ (Nat.clog 2 (N + 1) + 1)) 1 h1 1 (fun _ ↦ 1)
    simpa [noisyBinSearchDist] using this
  | succ T ih =>
    simp only [noisyBinSearchDist]
    rw [Finset.sum_comm]
    have hrow : ∀ v : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)),
        ∑ w, noisyBinSearchDist N q T v * noisyBinSearchStep N q v w =
          noisyBinSearchDist N q T v := fun v ↦ by
      rw [← Finset.mul_sum]
      have h1 : ∑ w, noisyBinSearchStep N q v w = 1 := by
        by_cases hv : v.val = 0
        · simp [noisyBinSearchStep, hv]
        · have hstep := sum_noisyBinSearchStep_mul N q v (by omega) (fun _ ↦ 1)
          simp only [mul_one] at hstep
          rw [hstep]
          split_ifs <;> ring
      rw [h1, mul_one]
    simp only [hrow, ih]

/-- **Deterministic one-sided-error invariant**: with zero false positives (`d > opt → q d = 0`),
the search never visits `v = 0` or any node `v` with `heapLo H v > opt`. -/
theorem noisyBinSearchDist_eq_zero_of_invalid {N opt : ℕ} {q : ℕ → ℝ}
    (hfp : ∀ d, opt < d → q d = 0) (T : ℕ) (w : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)))
    (hinv : w.val = 0 ∨ opt < heapLo (Nat.clog 2 (N + 1)) w.val) :
    noisyBinSearchDist N q T w = 0 := by
  have hN_lt : N < 2 ^ Nat.clog 2 (N + 1) := by
    have : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog (by norm_num) (N + 1)
    omega
  induction T generalizing w with
  | zero =>
    simp only [noisyBinSearchDist]
    split_ifs with hw1
    · rcases hinv with h0 | hgt
      · omega
      · rw [hw1, heapLo_one] at hgt; omega
    · rfl
  | succ T ih =>
    simp only [noisyBinSearchDist]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv_bad : v.val = 0 ∨ opt < heapLo (Nat.clog 2 (N + 1)) v.val
    · rw [ih v hv_bad, zero_mul]
    · push Not at hv_bad
      have hv1 : 1 ≤ v.val := by omega
      have hv_lo : heapLo (Nat.clog 2 (N + 1)) v.val ≤ opt := hv_bad.2
      suffices hstep0 : noisyBinSearchStep N q v w = 0 by rw [hstep0, mul_zero]
      simp only [noisyBinSearchStep, show v.val ≠ 0 by omega, ↓reduceIte]
      have hterm1 : (if w.val = v.val / 2 then
          if heapHi (Nat.clog 2 (N + 1)) v.val + 1 ≤ N then
            q (heapHi (Nat.clog 2 (N + 1)) v.val + 1) else 0 else 0) = 0 := by
        by_cases hw : w.val = v.val / 2
        · simp only [hw, ↓reduceIte]
          by_cases hhi : heapHi (Nat.clog 2 (N + 1)) v.val + 1 ≤ N
          · by_cases hv_eq : v.val = 1
            · rw [hv_eq, heapHi_one] at hhi
              have : 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.one_le_two_pow; omega
            · rw [hw] at hinv
              rcases hinv with h0 | hgt
              · omega
              · have := heapLo_div_two_le (by omega : 2 ≤ v.val) v.isLt
                omega
          · simp [hhi]
        · simp [hw]
      by_cases hleaf : 2 ^ Nat.clog 2 (N + 1) ≤ v.val
      · simp only [hleaf, ↓reduceIte]
        have hterm2 : (if w.val = v.val then
            1 - if heapHi (Nat.clog 2 (N + 1)) v.val + 1 ≤ N then
              q (heapHi (Nat.clog 2 (N + 1)) v.val + 1) else 0 else 0) = 0 := by
          by_cases hw : w.val = v.val
          · rw [hw] at hinv
            rcases hinv with h0 | hgt <;> omega
          · simp [hw]
        rw [hterm1, hterm2, add_zero]
      · simp only [hleaf, ↓reduceIte]
        have hv_lt : v.val < 2 ^ Nat.clog 2 (N + 1) := by omega
        have hterm2 : (if w.val = 2 * v.val + 1 then
            (1 - if heapHi (Nat.clog 2 (N + 1)) v.val + 1 ≤ N then
              q (heapHi (Nat.clog 2 (N + 1)) v.val + 1) else 0) *
              (if heapMid (Nat.clog 2 (N + 1)) v.val ≤ N then
                q (heapMid (Nat.clog 2 (N + 1)) v.val) else 0) else 0) = 0 := by
          by_cases hw : w.val = 2 * v.val + 1
          · simp only [hw, ↓reduceIte]
            by_cases hmid : heapMid (Nat.clog 2 (N + 1)) v.val ≤ N
            · simp only [hmid, ↓reduceIte]
              rw [hw] at hinv
              rcases hinv with h0 | hgt
              · omega
              · rw [heapLo_right hv1] at hgt
                rw [hfp _ hgt, mul_zero]
            · simp [hmid]
          · simp [hw]
        have hterm3 : (if w.val = 2 * v.val then
            (1 - if heapHi (Nat.clog 2 (N + 1)) v.val + 1 ≤ N then
              q (heapHi (Nat.clog 2 (N + 1)) v.val + 1) else 0) *
              (1 - if heapMid (Nat.clog 2 (N + 1)) v.val ≤ N then
                q (heapMid (Nat.clog 2 (N + 1)) v.val) else 0) else 0) = 0 := by
          by_cases hw : w.val = 2 * v.val
          · rw [hw] at hinv
            rcases hinv with h0 | hgt
            · omega
            · rw [heapLo_left hv1 hv_lt] at hgt
              omega
          · simp [hw]
        rw [hterm1, hterm2, hterm3, add_zero, add_zero]

/-- One-step exponential potential contraction from every reachable valid node `v`. -/
private theorem one_step_potential_le {N opt : ℕ} (hopt : opt ≤ N) {q : ℕ → ℝ}
    (hq1 : ∀ d, q d ≤ 1) (hfp : ∀ d, opt < d → q d = 0) (htp : ∀ d, d ≤ opt → (7 : ℝ) / 8 ≤ q d)
    (v : Fin (2 ^ (Nat.clog 2 (N + 1) + 1))) (hv1 : 1 ≤ v.val)
    (hv_lo : heapLo (Nat.clog 2 (N + 1)) v.val ≤ opt) :
    ∑ w, noisyBinSearchStep N q v w *
        ((2 : ℝ) ^ heapDist w.val (2 ^ Nat.clog 2 (N + 1) + opt) - 1) ≤
      (3 / 4 : ℝ) * ((2 : ℝ) ^ heapDist v.val (2 ^ Nat.clog 2 (N + 1) + opt) - 1) := by
  let H := Nat.clog 2 (N + 1)
  let s := 2 ^ H + opt
  let pot : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)) → ℝ :=
    fun w ↦ (2 : ℝ) ^ heapDist w.val s - 1
  have hN_lt : N < 2 ^ H := by
    have : N + 1 ≤ 2 ^ H := Nat.le_pow_clog (by norm_num) (N + 1); omega
  have hopt_lt : opt < 2 ^ H := by omega
  have hs_pos : 1 ≤ s := by have : 1 ≤ 2 ^ H := Nat.one_le_two_pow; omega
  have hstep := sum_noisyBinSearchStep_mul N q v hv1 pot
  change ∑ w, noisyBinSearchStep N q v w * pot w ≤ (3 / 4 : ℝ) * pot v
  rw [hstep]
  by_cases hhi : opt ≤ heapHi H v.val
  · have hanc : IsHeapAnc v.val s := (isHeapAnc_target_iff hopt_lt hv1 v.isLt).mpr ⟨hv_lo, hhi⟩
    have hp1 : (if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0) = 0 := by
      split_ifs with hle
      · exact hfp _ (by omega)
      · rfl
    by_cases hleaf : 2 ^ Nat.clog 2 (N + 1) ≤ v.val
    · simp only [hleaf, ↓reduceDIte]
      change (if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0) * pot ⟨v.val / 2, _⟩ +
        (1 - if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0) * pot v ≤
          (3 / 4 : ℝ) * pot v
      rw [hp1]
      have hvs : v.val = s := by
        rw [heapLo_leaf hleaf v.isLt] at hv_lo
        rw [heapHi_leaf hleaf v.isLt] at hhi
        dsimp only [H, s] at hleaf hv_lo hhi ⊢
        omega
      simp [pot, hvs, heapDist_self]
    · simp only [hleaf, ↓reduceDIte]
      change (if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0) * pot ⟨v.val / 2, _⟩ +
        (1 - if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0) *
          (if heapMid H v.val ≤ N then q (heapMid H v.val) else 0) * pot ⟨2 * v.val + 1, _⟩ +
        (1 - if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0) *
          (1 - if heapMid H v.val ≤ N then q (heapMid H v.val) else 0) * pot ⟨2 * v.val, _⟩ ≤
          (3 / 4 : ℝ) * pot v
      rw [hp1]
      have hv_lt : v.val < 2 ^ H := by dsimp only [H]; omega
      have hlog : Nat.log 2 v.val < H := Nat.log_lt_of_lt_pow (by omega) hv_lt
      have hdv : heapDist v.val s = H - Nat.log 2 v.val :=
        heapDist_of_isHeapAnc_target hopt_lt hv1 v.isLt hanc
      set k := heapDist v.val s
      have hk1 : 1 ≤ k := by omega
      have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        rw [mul_comm]
      have h2k_pos : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
        exact_mod_cast Nat.one_le_two_pow (n := k - 1)
      have hpow2 : 2 ^ (H + 1) = 2 ^ H * 2 := pow_succ 2 H
      have hL_lt : 2 * v.val < 2 ^ (H + 1) := by omega
      have hR_lt : 2 * v.val + 1 < 2 ^ (H + 1) := by omega
      by_cases hmid : opt < heapMid H v.val
      · have hp2 : (if heapMid H v.val ≤ N then q (heapMid H v.val) else 0) = 0 := by
          split_ifs with hle
          · exact hfp _ hmid
          · rfl
        have hancL : IsHeapAnc (2 * v.val) s :=
          (isHeapAnc_target_iff hopt_lt (by omega) hL_lt).mpr
            ⟨by rw [heapLo_left hv1 hv_lt]; exact hv_lo,
             by have := heapHi_left hv1 hv_lt; omega⟩
        have hdL : heapDist (2 * v.val) s = k - 1 := by
          rw [heapDist_of_isHeapAnc_target hopt_lt (by omega) hL_lt hancL, log_two_mul hv1]
          omega
        simp only [hp2, zero_mul, mul_zero, zero_add, sub_zero, mul_one, pot, hdL]
        nlinarith
      · push Not at hmid
        have hp2_ge : (7 : ℝ) / 8 ≤ if heapMid H v.val ≤ N then q (heapMid H v.val) else 0 := by
          simp only [show heapMid H v.val ≤ N by omega, ↓reduceIte]
          exact htp _ hmid
        have hancR : IsHeapAnc (2 * v.val + 1) s :=
          (isHeapAnc_target_iff hopt_lt (by omega) hR_lt).mpr
            ⟨by rw [heapLo_right hv1]; exact hmid,
             by rw [heapHi_right hv1 hv_lt]; exact hhi⟩
        have hnotL : ¬ IsHeapAnc (2 * v.val) s := by
          rw [isHeapAnc_target_iff hopt_lt (by omega) hL_lt]
          have := heapHi_left hv1 hv_lt
          omega
        have hdR : heapDist (2 * v.val + 1) s = k - 1 := by
          rw [heapDist_of_isHeapAnc_target hopt_lt (by omega) hR_lt hancR,
            log_two_mul_add_one hv1]
          omega
        have hdL : heapDist (2 * v.val) s = k + 1 := by
          have := heapDist_div_two_of_not_anc (by omega : 2 ≤ 2 * v.val) hs_pos hnotL
          simpa [Nat.mul_div_right _ (by norm_num : 0 < 2)] using this
        set p2 := if heapMid H v.val ≤ N then q (heapMid H v.val) else 0
        have hpotR : pot ⟨2 * v.val + 1, hR_lt⟩ = (2 : ℝ) ^ (k - 1) - 1 := by simp [pot, hdR]
        have hpotL : pot ⟨2 * v.val, hL_lt⟩ = 4 * (2 : ℝ) ^ (k - 1) - 1 := by
          simp only [pot, hdL, pow_succ, h2k]; ring
        have hpotV : pot v = 2 * (2 : ℝ) ^ (k - 1) - 1 := by simp only [pot]; rw [h2k]
        rw [hpotR, hpotL, hpotV]
        nlinarith
  · push Not at hhi
    have hv2 : 2 ≤ v.val := by
      by_contra hlt
      have hv_eq : v.val = 1 := by omega
      rw [hv_eq, heapHi_one] at hhi
      omega
    have hnotV : ¬ IsHeapAnc v.val s := by
      rw [isHeapAnc_target_iff hopt_lt hv1 v.isLt]; omega
    have hdv_div : heapDist v.val s = heapDist (v.val / 2) s + 1 :=
      heapDist_div_two_of_not_anc hv2 hs_pos hnotV
    set k := heapDist v.val s
    have hk1 : 1 ≤ k := by omega
    have hd_par : heapDist (v.val / 2) s = k - 1 := by omega
    have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [mul_comm]
    have h2k_pos : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      exact_mod_cast Nat.one_le_two_pow (n := k - 1)
    set p1 := if heapHi H v.val + 1 ≤ N then q (heapHi H v.val + 1) else 0
    have hp1_ge : (7 : ℝ) / 8 ≤ p1 := by
      simp only [p1, show heapHi H v.val + 1 ≤ N by omega, ↓reduceIte]
      exact htp _ (by omega)
    have hp1_le : p1 ≤ 1 := by
      simp only [p1, show heapHi H v.val + 1 ≤ N by omega, ↓reduceIte]
      exact hq1 _
    have hpotPar : pot ⟨v.val / 2, by omega⟩ = (2 : ℝ) ^ (k - 1) - 1 := by
      simp [pot, hd_par]
    have hpotV : pot v = 2 * (2 : ℝ) ^ (k - 1) - 1 := by simp only [pot]; rw [h2k]
    by_cases hleaf : 2 ^ Nat.clog 2 (N + 1) ≤ v.val
    · simp only [hleaf, ↓reduceDIte]
      change p1 * pot ⟨v.val / 2, _⟩ + (1 - p1) * pot v ≤ (3 / 4 : ℝ) * pot v
      rw [hpotPar, hpotV]
      nlinarith
    · simp only [hleaf, ↓reduceDIte]
      change p1 * pot ⟨v.val / 2, _⟩ +
        (1 - p1) * (if heapMid H v.val ≤ N then q (heapMid H v.val) else 0) *
          pot ⟨2 * v.val + 1, _⟩ +
        (1 - p1) * (1 - if heapMid H v.val ≤ N then q (heapMid H v.val) else 0) *
          pot ⟨2 * v.val, _⟩ ≤ (3 / 4 : ℝ) * pot v
      have hv_lt : v.val < 2 ^ H := by dsimp only [H]; omega
      have hpow2 : 2 ^ (H + 1) = 2 ^ H * 2 := pow_succ 2 H
      have hL_lt : 2 * v.val < 2 ^ (H + 1) := by omega
      have hR_lt : 2 * v.val + 1 < 2 ^ (H + 1) := by omega
      have hnotL : ¬ IsHeapAnc (2 * v.val) s := by
        rintro ⟨_, m, hm⟩
        refine hnotV ⟨by omega, m + 1, ?_⟩
        rw [pow_succ, ← Nat.div_div_eq_div_mul, hm]
        exact Nat.mul_div_right v.val (by norm_num)
      have hnotR : ¬ IsHeapAnc (2 * v.val + 1) s := by
        rintro ⟨_, m, hm⟩
        refine hnotV ⟨by omega, m + 1, ?_⟩
        rw [pow_succ, ← Nat.div_div_eq_div_mul, hm]
        omega
      have hdL : heapDist (2 * v.val) s = k + 1 := by
        have := heapDist_div_two_of_not_anc (by omega : 2 ≤ 2 * v.val) hs_pos hnotL
        simpa [Nat.mul_div_right _ (by norm_num : 0 < 2)] using this
      have hdR : heapDist (2 * v.val + 1) s = k + 1 := by
        have := heapDist_div_two_of_not_anc (by omega : 2 ≤ 2 * v.val + 1) hs_pos hnotR
        have hdiv : (2 * v.val + 1) / 2 = v.val := by omega
        rwa [hdiv] at this
      have hpotL : pot ⟨2 * v.val, hL_lt⟩ = 4 * (2 : ℝ) ^ (k - 1) - 1 := by
        simp only [pot, hdL, pow_succ, h2k]; ring
      have hpotR : pot ⟨2 * v.val + 1, hR_lt⟩ = 4 * (2 : ℝ) ^ (k - 1) - 1 := by
        simp only [pot, hdR, pow_succ, h2k]; ring
      rw [hpotPar, hpotL, hpotR, hpotV]
      nlinarith

/-- **Exponential potential contraction theorem**: after `T` steps, the expected potential
`E[2^{heapDist(V_T, target)} - 1]` is at most `(3 / 4) ^ T * (2 ^ H - 1)`. -/
theorem noisyBinSearch_potential_le {N opt : ℕ} (hopt : opt ≤ N) {q : ℕ → ℝ}
    (hq0 : ∀ d, 0 ≤ q d) (hq1 : ∀ d, q d ≤ 1)
    (hfp : ∀ d, opt < d → q d = 0) (htp : ∀ d, d ≤ opt → (7 : ℝ) / 8 ≤ q d)
    (T : ℕ) :
    ∑ v : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)),
      noisyBinSearchDist N q T v *
        ((2 : ℝ) ^ heapDist v.val (2 ^ Nat.clog 2 (N + 1) + opt) - 1) ≤
      ((3 : ℝ) / 4) ^ T * ((2 : ℝ) ^ Nat.clog 2 (N + 1) - 1) := by
  let H := Nat.clog 2 (N + 1)
  have hN_lt : N < 2 ^ H := by
    have : N + 1 ≤ 2 ^ H := Nat.le_pow_clog (by norm_num) (N + 1); omega
  have hopt_lt : opt < 2 ^ H := by omega
  let pot : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)) → ℝ :=
    fun w ↦ (2 : ℝ) ^ heapDist w.val (2 ^ H + opt) - 1
  change ∑ v, noisyBinSearchDist N q T v * pot v ≤ ((3 : ℝ) / 4) ^ T * ((2 : ℝ) ^ H - 1)
  induction T with
  | zero =>
    have h1_lt : 1 < 2 ^ (H + 1) := by
      have : 1 ≤ 2 ^ H := Nat.one_le_two_pow; rw [pow_succ]; omega
    have hsum := sum_ite_val_mul (M := 2 ^ (Nat.clog 2 (N + 1) + 1)) 1 h1_lt 1 pot
    simp only [noisyBinSearchDist, pow_zero, one_mul] at hsum ⊢
    rw [hsum]
    simp [pot, heapDist_one_target hopt_lt]
  | succ T ih =>
    have hrewrite :
        ∑ w : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)), noisyBinSearchDist N q (T + 1) w * pot w =
          ∑ v : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)),
            noisyBinSearchDist N q T v * (∑ w, noisyBinSearchStep N q v w * pot w) := by
      simp only [noisyBinSearchDist, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ mul_assoc _ _ _
    rw [hrewrite]
    calc ∑ v, noisyBinSearchDist N q T v * (∑ w, noisyBinSearchStep N q v w * pot w)
        ≤ ∑ v, noisyBinSearchDist N q T v * ((3 / 4 : ℝ) * pot v) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          by_cases hbad : v.val = 0 ∨ opt < heapLo H v.val
          · rw [noisyBinSearchDist_eq_zero_of_invalid hfp T v hbad]; simp
          · push Not at hbad
            exact mul_le_mul_of_nonneg_left
              (one_step_potential_le hopt hq1 hfp htp v (by omega) hbad.2)
              (noisyBinSearchDist_nonneg hq0 hq1 T v)
      _ = (3 / 4 : ℝ) * ∑ v, noisyBinSearchDist N q T v * pot v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ ≤ (3 / 4 : ℝ) * (((3 : ℝ) / 4) ^ T * ((2 : ℝ) ^ H - 1)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((3 : ℝ) / 4) ^ (T + 1) * ((2 : ℝ) ^ H - 1) := by rw [pow_succ]; ring

/-- Lower bound on the probability of outputting `opt` in terms of `T` and `H = Nat.clog 2 (N + 1)`.
-/
theorem noisyBinSearch_outputProb_ge {N opt : ℕ} (hopt : opt ≤ N) {q : ℕ → ℝ}
    (hq0 : ∀ d, 0 ≤ q d) (hq1 : ∀ d, q d ≤ 1)
    (hfp : ∀ d, opt < d → q d = 0) (htp : ∀ d, d ≤ opt → (7 : ℝ) / 8 ≤ q d)
    (T : ℕ) :
    1 - ((3 : ℝ) / 4) ^ T * ((2 : ℝ) ^ Nat.clog 2 (N + 1) - 1) ≤
      noisyBinSearchOutputProb N q T opt := by
  let H := Nat.clog 2 (N + 1)
  have hN_lt : N < 2 ^ H := by
    have : N + 1 ≤ 2 ^ H := Nat.le_pow_clog (by norm_num) (N + 1); omega
  have hs_lt : 2 ^ H + opt < 2 ^ (H + 1) := by rw [pow_succ]; omega
  let target : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)) := ⟨2 ^ H + opt, hs_lt⟩
  have hmem : target ∈ Finset.univ.filter (fun v : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)) ↦
      1 ≤ v.val ∧ heapLo H v.val = opt) := by
    rw [Finset.mem_filter]
    have hpos : 1 ≤ 2 ^ H := Nat.one_le_two_pow
    refine ⟨Finset.mem_univ _, by change 1 ≤ 2 ^ H + opt; omega, ?_⟩
    change heapLo H (2 ^ H + opt) = opt
    rw [heapLo_leaf (by omega) hs_lt]
    omega
  have hle_out : noisyBinSearchDist N q T target ≤ noisyBinSearchOutputProb N q T opt :=
    Finset.single_le_sum (fun v _ ↦ noisyBinSearchDist_nonneg hq0 hq1 T v) hmem
  have hmarkov : 1 - noisyBinSearchDist N q T target ≤
      ∑ v : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)),
        noisyBinSearchDist N q T v * ((2 : ℝ) ^ heapDist v.val (2 ^ H + opt) - 1) := by
    have hsum1 := sum_noisyBinSearchDist N q T
    have hsplit : 1 - noisyBinSearchDist N q T target =
        ∑ v : Fin (2 ^ (Nat.clog 2 (N + 1) + 1)),
          if v = target then 0 else noisyBinSearchDist N q T v := by
      have := Finset.sum_ite_eq' Finset.univ target (noisyBinSearchDist N q T)
      have hadd :
          (∑ v, if v = target then noisyBinSearchDist N q T v else 0) +
          (∑ v, if v = target then 0 else noisyBinSearchDist N q T v) =
          ∑ v, noisyBinSearchDist N q T v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      simp only [Finset.mem_univ, ↓reduceIte] at this
      linarith
    rw [hsplit]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hv : v = target
    · subst hv; simp [target, heapDist_self]
    · simp only [hv, ↓reduceIte]
      have hd_pos : 1 ≤ heapDist v.val (2 ^ H + opt) := by
        by_contra h0
        have hze : heapDist v.val (2 ^ H + opt) = 0 := by omega
        have heq := (heapDist_eq_zero_iff _ _).mp hze
        exact hv (Fin.ext heq)
      have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ heapDist v.val (2 ^ H + opt) := by
        have : 2 ^ 1 ≤ 2 ^ heapDist v.val (2 ^ H + opt) :=
          Nat.pow_le_pow_right (by norm_num) hd_pos
        exact_mod_cast this
      have hnn := noisyBinSearchDist_nonneg hq0 hq1 T v
      nlinarith
  have hpot := noisyBinSearch_potential_le hopt hq0 hq1 hfp htp T
  linarith

/-- **Main constant-error noisy binary search guarantee (`≥ 2/3` in `O(log N)` queries)**:
in `T = 3 * Nat.clog 2 (N + 1) + 4` steps (at most `6 * Nat.clog 2 (N + 1) + 8` oracle calls),
the backtracking binary search outputs `opt` with probability `≥ 2 / 3`. -/
theorem noisyBinSearch_success_ge_two_thirds {N opt : ℕ} (hopt : opt ≤ N) {q : ℕ → ℝ}
    (hq0 : ∀ d, 0 ≤ q d) (hq1 : ∀ d, q d ≤ 1)
    (hfp : ∀ d, opt < d → q d = 0) (htp : ∀ d, d ≤ opt → (7 : ℝ) / 8 ≤ q d) :
    (2 : ℝ) / 3 ≤ noisyBinSearchOutputProb N q (3 * Nat.clog 2 (N + 1) + 4) opt := by
  set H := Nat.clog 2 (N + 1)
  have hbound := noisyBinSearch_outputProb_ge hopt hq0 hq1 hfp htp (3 * H + 4)
  have hpow : ((3 : ℝ) / 4) ^ (3 * H + 4) * (2 : ℝ) ^ H ≤ 81 / 256 := by
    have hsplit : ((3 : ℝ) / 4) ^ (3 * H + 4) * (2 : ℝ) ^ H =
        ((27 : ℝ) / 32) ^ H * ((3 : ℝ) / 4) ^ 4 := by
      rw [pow_add, pow_mul]
      have h1 : (((3 : ℝ) / 4) ^ 3) ^ H * (2 : ℝ) ^ H = (((3 : ℝ) / 4) ^ 3 * 2) ^ H :=
        (mul_pow _ _ _).symm
      calc (((3 : ℝ) / 4) ^ 3) ^ H * ((3 : ℝ) / 4) ^ 4 * (2 : ℝ) ^ H
          = ((((3 : ℝ) / 4) ^ 3) ^ H * (2 : ℝ) ^ H) * ((3 : ℝ) / 4) ^ 4 := by ring
        _ = (((3 : ℝ) / 4) ^ 3 * 2) ^ H * ((3 : ℝ) / 4) ^ 4 := by rw [h1]
        _ = ((27 : ℝ) / 32) ^ H * ((3 : ℝ) / 4) ^ 4 := by norm_num
    rw [hsplit]
    have hle1 : ((27 : ℝ) / 32) ^ H ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : ((3 : ℝ) / 4) ^ 4 = 81 / 256 := by norm_num
    rw [h4]; nlinarith
  have hnn : 0 ≤ ((3 : ℝ) / 4) ^ (3 * H + 4) := by positivity
  linarith

/-- **Boosted constant-error noisy binary search guarantee (`≥ 5/6` in `O(log N)` queries)**:
in `T = 3 * Nat.clog 2 (N + 1) + 7` steps (at most `6 * Nat.clog 2 (N + 1) + 14` oracle calls),
used for each parity branch of the repaired LPS algorithm, returns `opt` with probability `≥ 5 / 6`.
-/
theorem noisyBinSearch_success_ge_five_sixths {N opt : ℕ} (hopt : opt ≤ N) {q : ℕ → ℝ}
    (hq0 : ∀ d, 0 ≤ q d) (hq1 : ∀ d, q d ≤ 1)
    (hfp : ∀ d, opt < d → q d = 0) (htp : ∀ d, d ≤ opt → (7 : ℝ) / 8 ≤ q d) :
    (5 : ℝ) / 6 ≤ noisyBinSearchOutputProb N q (3 * Nat.clog 2 (N + 1) + 7) opt := by
  set H := Nat.clog 2 (N + 1)
  have hbound := noisyBinSearch_outputProb_ge hopt hq0 hq1 hfp htp (3 * H + 7)
  have hpow : ((3 : ℝ) / 4) ^ (3 * H + 7) * (2 : ℝ) ^ H ≤ 2187 / 16384 := by
    have hsplit : ((3 : ℝ) / 4) ^ (3 * H + 7) * (2 : ℝ) ^ H =
        ((27 : ℝ) / 32) ^ H * ((3 : ℝ) / 4) ^ 7 := by
      rw [pow_add, pow_mul]
      have h1 : (((3 : ℝ) / 4) ^ 3) ^ H * (2 : ℝ) ^ H = (((3 : ℝ) / 4) ^ 3 * 2) ^ H :=
        (mul_pow _ _ _).symm
      calc (((3 : ℝ) / 4) ^ 3) ^ H * ((3 : ℝ) / 4) ^ 7 * (2 : ℝ) ^ H
          = ((((3 : ℝ) / 4) ^ 3) ^ H * (2 : ℝ) ^ H) * ((3 : ℝ) / 4) ^ 7 := by ring
        _ = (((3 : ℝ) / 4) ^ 3 * 2) ^ H * ((3 : ℝ) / 4) ^ 7 := by rw [h1]
        _ = ((27 : ℝ) / 32) ^ H * ((3 : ℝ) / 4) ^ 7 := by norm_num
    rw [hsplit]
    have hle1 : ((27 : ℝ) / 32) ^ H ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h7 : ((3 : ℝ) / 4) ^ 7 = 2187 / 16384 := by norm_num
    rw [h7]; nlinarith
  have hnn : 0 ≤ ((3 : ℝ) / 4) ^ (3 * H + 7) := by positivity
  linarith

end

end Papers.arxiv_2309_01250
