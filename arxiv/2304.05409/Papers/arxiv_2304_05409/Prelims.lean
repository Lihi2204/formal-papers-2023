module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, Nurettin Irmak, Steven J.
   Miller, Laszlo Szalay, Sindy Xin Zhang, "Schreier Multisets and the $s$-step Fibonacci
   Sequences", arXiv:2304.05409 (v2), https://arxiv.org/abs/2304.05409. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import Papers.arxiv_2304_05409.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries: $s$-Pascal Triangle, Diagonal Sums, and Stars-and-Bars

This module establishes the combinatorial preliminaries from Section 2 (and Section 1 remarks)
of Chu–Irmak–Miller–Szalay–Zhang (`arXiv:2304.05409v2`):

- `sStepFib_two_eq_fib`, `delayedFib_two_eq_fib`, `sStepFib_eq_kBonacci`, and
  `sStepFib_three_eq_tribonacci`: specializations and canonical `Nat.kBonacci` /
  `Nat.tribonacci` bridges for $F^{(s)}_n$ and $K^{(2)}_n$.
- `sPascal_succ` and `sPascal_recurrence`: Eq. (3), the $s$-Pascal recurrence
  $\binom{n}{k}_s = \sum_{j=0}^{s} \binom{n-1}{k-j}_s$.
- `sum_sPascal_diag`, `sum_sPascal_diag_two_tribonacci`, and `tribonacci_diag_examples`:
  Eq. (4), the diagonal-sum identity
  $\sum_{k=0}^{\lfloor sn/(s+1) \rfloor} \binom{n-k}{k}_s = F^{(s+1)}_{n+1}$, together with its
  Tribonacci specialization and Section 2 numerical examples.
- `sum_range_choose_add`: the hockey-stick identity used in Lemma 1 and Theorem 5.
- `card_weak_compositions`, `card_solutions_ge`, and `card_solutions_ge_nat`: Lemma 1, the
  stars-and-bars counting formula with lower bounds.
- `delayedFib_stride_recurrence`, `delayedFib_stride_recurrence_tau`, and
  `delayedFib_four_stride_recurrence`: the direct order-$s$ stride recurrence for
  $\tau_n = K^{(s)}_{(s-1)(n-1)+1}$ remarked after Theorem 3.
-/

public section

namespace Papers.arxiv_2304_05409

open PaperLib

/-! ### Fibonacci specializations and hockey-stick identity -/

/-- For $s = 2$, the $s$-step Fibonacci sequence coincides with the classical Fibonacci sequence. -/
theorem sStepFib_two_eq_fib (n : ℕ) : sStepFib 2 n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 =>
      rw [sStepFib_add_two]
      simp [Nat.fib_two]
    | m + 3 =>
      rw [sStepFib_add_two]
      have hmin : min 2 (m + 2) = 2 := by omega
      rw [hmin]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      have h1 : m + 1 + 2 - 1 = m + 2 := by omega
      have h2 : m + 1 + 2 - 2 = m + 1 := by omega
      have hfib : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
      rw [h1, h2, ih (m + 2) (by omega), ih (m + 1) (by omega), hfib, add_comm]

/-- For $u = 2$, the delayed Fibonacci sequence $K^{(2)}_n$ coincides with $F_n$. -/
theorem delayedFib_two_eq_fib (n : ℕ) : delayedFib 2 n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [delayedFib_of_le (by omega) (by omega) (by omega)]
      simp
    | 2 =>
      rw [delayedFib_of_le (by omega) (by omega) (by omega)]
      simp [Nat.fib_two]
    | m + 3 =>
      rw [delayedFib_rec (by omega) (by omega)]
      have h1 : m + 3 - 1 = m + 2 := by omega
      have h2 : m + 3 - 2 = m + 1 := by omega
      have hfib : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
      rw [h1, h2, ih (m + 2) (by omega), ih (m + 1) (by omega), hfib, add_comm]

/-- For $s \ge 2$, the paper's $s$-step Fibonacci sequence $F^{(s)}_n$ coincides with the
canonical shifted $k$-bonacci sequence `Nat.kBonacci s (n + s - 2)`. -/
theorem sStepFib_eq_kBonacci {s : ℕ} (hs : 2 ≤ s) (n : ℕ) :
    sStepFib s n = Nat.kBonacci s (n + s - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [sStepFib_zero, zero_add]
      exact (Nat.kBonacci_eq_zero_of_lt (by omega)).symm
    | 1 =>
      rw [sStepFib_one, show 1 + s - 2 = s - 1 by omega]
      exact (Nat.kBonacci_sub_one (by omega)).symm
    | m + 2 =>
      rw [sStepFib_add_two, show m + 2 + s - 2 = m + s by omega,
        Nat.kBonacci_add_eq_sum (by omega : 1 ≤ s) m]
      have hreindex :
          ∑ j ∈ Finset.Ico m (m + s), Nat.kBonacci s j =
            ∑ t ∈ Finset.Icc 1 s, Nat.kBonacci s (m + s - t) := by
        refine Finset.sum_bij (fun j _ => m + s - j) ?_ ?_ ?_ ?_
        · intro j hj
          have hj' := Finset.mem_Ico.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_Ico.mp hj₁).2
          have h2 := (Finset.mem_Ico.mp hj₂).2
          omega
        · intro t ht
          have ht' := Finset.mem_Icc.mp ht
          refine ⟨m + s - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hj' := Finset.mem_Ico.mp hj
          rw [show m + s - (m + s - j) = j by omega]
      rw [hreindex]
      have hsub : Finset.Icc 1 (min s (m + 1)) ⊆ Finset.Icc 1 s :=
        Finset.Icc_subset_Icc_right (min_le_left _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have ht' := Finset.mem_Icc.mp ht
        have htm : t ≤ m + 1 := le_trans ht'.2 (min_le_right _ _)
        rw [ih (m + 2 - t) (by omega), show m + 2 - t + s - 2 = m + s - t by omega]
      · intro t ht hnot
        have ht' := Finset.mem_Icc.mp ht
        have hgt : m + 1 < t := by
          by_contra hle
          exact hnot (Finset.mem_Icc.mpr ⟨ht'.1, le_min ht'.2 (not_lt.mp hle)⟩)
        exact Nat.kBonacci_eq_zero_of_lt (by omega)

/-- For $s = 3$, the $3$-step Fibonacci sequence coincides with the canonical Tribonacci sequence
`Nat.tribonacci` shifted by $1$. -/
theorem sStepFib_three_eq_tribonacci (n : ℕ) :
    sStepFib 3 n = Nat.tribonacci (n + 1) := by
  rw [sStepFib_eq_kBonacci (by decide) n, Nat.tribonacci_def, show n + 3 - 2 = n + 1 by omega]

/-- Hockey-stick identity: $\sum_{t=0}^{k} \binom{t + a}{a} = \binom{k + a + 1}{a + 1}$. -/
theorem sum_range_choose_add (a k : ℕ) :
    ∑ t ∈ Finset.range (k + 1), Nat.choose (t + a) a = Nat.choose (k + a + 1) (a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + 1 + a + 1 = (k + a + 1) + 1 := by omega
    have h2 : k + 1 + a = k + a + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (k + a + 1) a, add_comm]

/-! ### Basic properties and recurrence for the $s$-Pascal triangle -/

/-- Row $0$ of the $s$-Pascal triangle: $\binom{0}{k}_s = 1$ if $k = 0$ and $0$ otherwise. -/
theorem sPascal_zero_left (s k : ℕ) : sPascal s 0 k = if k = 0 then 1 else 0 := by
  rw [sPascal_def]
  split_ifs with hk
  · subst hk
    have h :
        Finset.univ.filter (fun f : Fin 0 → Fin (s + 1) => ∑ i, (f i : ℕ) = 0) = Finset.univ := by
      ext f
      simp
    rw [h, Finset.card_univ, Fintype.card_fun]
    simp
  · have h :
        Finset.univ.filter (fun f : Fin 0 → Fin (s + 1) => ∑ i, (f i : ℕ) = k) = ∅ := by
      ext f
      simp [Ne.symm hk]
    rw [h, Finset.card_empty]

/-- Column $0$ of the $s$-Pascal triangle: $\binom{n}{0}_s = 1$. -/
theorem sPascal_zero_right (s n : ℕ) : sPascal s n 0 = 1 := by
  rw [sPascal_def]
  have h :
      Finset.univ.filter (fun f : Fin n → Fin (s + 1) => ∑ i, (f i : ℕ) = 0) =
        {fun _ => ⟨0, Nat.succ_pos s⟩} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hsum
      funext i
      have hi : (f i : ℕ) = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      exact Fin.ext hi
    · rintro rfl
      simp
  rw [h, Finset.card_singleton]

/-- Outside the $s$-Pascal triangle ($k > sn$), $\binom{n}{k}_s = 0$. -/
theorem sPascal_eq_zero_of_gt {s n k : ℕ} (h : s * n < k) : sPascal s n k = 0 := by
  rw [sPascal_def]
  have hempty :
      Finset.univ.filter (fun f : Fin n → Fin (s + 1) => ∑ i, (f i : ℕ) = k) = ∅ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hsum
    have hle : ∑ i : Fin n, (f i : ℕ) ≤ ∑ _i : Fin n, s :=
      Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (f i).isLt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    rw [Nat.mul_comm] at hle
    omega
  rw [hempty, Finset.card_empty]

/-- Eq. (3): the $s$-Pascal recurrence
$\binom{n+1}{k}_s = \sum_{j=0}^{s} \binom{n}{k-j}_s$ (with $\binom{n}{k-j}_s = 0$ for $j > k$). -/
theorem sPascal_succ (s n k : ℕ) :
    sPascal s (n + 1) k =
      ∑ j ∈ Finset.Icc 0 s, if j ≤ k then sPascal s n (k - j) else 0 := by
  rw [sPascal_def]
  have hmaps :
      ∀ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → Fin (s + 1) => ∑ i, (f i : ℕ) = k),
        (f 0 : ℕ) ∈ Finset.Icc 0 s := by
    intro f _
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (f 0).isLt⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2
  split_ifs with hjk
  · rw [sPascal_def]
    refine Finset.card_bij (fun f _ => Fin.tail f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hsum := hf.1
      rw [Fin.sum_univ_succ] at hsum
      have hf0 : (f 0 : ℕ) = j := hf.2
      simp only [Fin.tail]
      omega
    · intro f₁ hf₁ f₂ hf₂ htail
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      funext i
      refine Fin.cases ?_ ?_ i
      · exact Fin.ext (hf₁.2.trans hf₂.2.symm)
      · intro m
        exact congrFun htail m
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨Fin.cons ⟨j, Nat.lt_succ_of_le hjs⟩ g, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · funext m
        simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    intro hf0
    rw [Fin.sum_univ_succ] at hf
    omega

/-- Eq. (3) in truncated form for $n \ge 1$:
$\binom{n}{k}_s = \sum_{j=0}^{\min(s, k)} \binom{n-1}{k-j}_s$. -/
theorem sPascal_recurrence {s n k : ℕ} (hn : 1 ≤ n) :
    sPascal s n k = ∑ j ∈ Finset.Icc 0 (min s k), sPascal s (n - 1) (k - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sPascal_succ, Nat.add_sub_cancel]
  have hsub : Finset.Icc 0 (min s k) ⊆ Finset.Icc 0 s :=
    Finset.Icc_subset_Icc_right (min_le_left _ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := le_trans (Finset.mem_Icc.mp hj).2 (min_le_right _ _)
    simp [hjk]
  · intro j hj hnot
    have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2
    have hgt : ¬ j ≤ k := by
      intro hjk
      exact hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_min hjs hjk⟩)
    simp [hgt]

/-- For $s = 1$, the $1$-Pascal triangle recovers the classical binomial coefficients. -/
theorem sPascal_one (n k : ℕ) : sPascal 1 n k = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    rw [sPascal_zero_left]
    cases k <;> simp
  | succ n ih =>
    rw [sPascal_succ]
    have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    cases k with
    | zero => simp [ih]
    | succ k =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.succ_le_succ_iff,
        Nat.add_sub_cancel, ih]
      rw [Nat.choose_succ_succ, add_comm]

/-! ### Diagonal sums of the $s$-Pascal triangle (Eq. 4) -/

/-- Full-range diagonal sum identity:
$\sum_{k=0}^{n} \binom{n-k}{k}_s = F^{(s+1)}_{n+1}$ for all $n \ge 0$ and $s \ge 0$. -/
private theorem sum_sPascal_diag_full (s n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, sPascal s (n - k) k = sStepFib (s + 1) (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp [sPascal_zero_left]
    | m + 1 =>
      rw [sStepFib_add_two]
      have hsplit :
          ∑ k ∈ Finset.Icc 0 (m + 1), sPascal s (m + 1 - k) k =
            ∑ k ∈ Finset.Icc 0 m, sPascal s (m + 1 - k) k := by
        have hIcc : Finset.Icc 0 (m + 1) = insert (m + 1) (Finset.Icc 0 m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hlast : sPascal s (m + 1 - (m + 1)) (m + 1) = 0 := by
          rw [Nat.sub_self, sPascal_zero_left]
          simp
        rw [hlast, zero_add]
      rw [hsplit]
      have hstep :
          ∀ k ∈ Finset.Icc 0 m,
            sPascal s (m + 1 - k) k =
              ∑ j ∈ Finset.Icc 0 s, if j ≤ k then sPascal s (m - k) (k - j) else 0 := by
        intro k hk
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        have heq : m + 1 - k = (m - k) + 1 := by omega
        rw [heq, sPascal_succ]
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      have hsub : Finset.Icc 0 (min s m) ⊆ Finset.Icc 0 s :=
        Finset.Icc_subset_Icc_right (min_le_left _ _)
      rw [← Finset.sum_subset hsub]
      · have hreindex :
            ∑ j ∈ Finset.Icc 0 (min s m),
                ∑ k ∈ Finset.Icc 0 m, (if j ≤ k then sPascal s (m - k) (k - j) else 0) =
              ∑ j ∈ Finset.Icc 0 (min s m), sStepFib (s + 1) (m - j + 1) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := le_trans (Finset.mem_Icc.mp hj).2 (min_le_right _ _)
          rw [← ih (m - j) (by omega)]
          have hsubk : Finset.Icc j m ⊆ Finset.Icc 0 m :=
            Finset.Icc_subset_Icc_left (Nat.zero_le _)
          rw [← Finset.sum_subset hsubk]
          · refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
            · intro k hk
              have hk' := Finset.mem_Icc.mp hk
              exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
            · intro k₁ hk₁ k₂ hk₂ heq
              have h1 := (Finset.mem_Icc.mp hk₁).1
              have h2 := (Finset.mem_Icc.mp hk₂).1
              omega
            · intro t ht
              have ht' := Finset.mem_Icc.mp ht
              refine ⟨t + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk
              have hjk : j ≤ k := (Finset.mem_Icc.mp hk).1
              have heq : m - j - (k - j) = m - k := by omega
              simp [hjk, heq]
          · intro k hk hnot
            have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
            have hlt : ¬ j ≤ k := by
              intro hjk
              exact hnot (Finset.mem_Icc.mpr ⟨hjk, hkm⟩)
            simp [hlt]
        rw [hreindex]
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hj' := Finset.mem_Icc.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ heq
          omega
        · intro r hr
          have hr' := Finset.mem_Icc.mp hr
          refine ⟨r - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
        · intro j hj
          have hjm : j ≤ m := le_trans (Finset.mem_Icc.mp hj).2 (min_le_right _ _)
          have heq : m - j + 1 = m + 2 - (j + 1) := by omega
          rw [heq]
      · intro j hj hnot
        have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2
        have hgt : m < j := by
          by_contra hle
          exact hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_min hjs (not_lt.mp hle)⟩)
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        have hnjk : ¬ j ≤ k := by omega
        simp [hnjk]

/-- Eq. (4), connecting the $s$-Pascal triangle with the $(s+1)$-step
Fibonacci sequence: $\sum_{k=0}^{\lfloor sn/(s+1) \rfloor} \binom{n-k}{k}_s = F^{(s+1)}_{n+1}$
for all $n \ge 0$ and $s \ge 0$ (in particular $s \ge 1$). -/
theorem sum_sPascal_diag (s n : ℕ) :
    ∑ k ∈ Finset.Icc 0 (s * n / (s + 1)), sPascal s (n - k) k = sStepFib (s + 1) (n + 1) := by
  rw [← sum_sPascal_diag_full s n]
  have hle : s * n / (s + 1) ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos s)]
    nlinarith
  have hsub : Finset.Icc 0 (s * n / (s + 1)) ⊆ Finset.Icc 0 n :=
    Finset.Icc_subset_Icc_right hle
  refine Finset.sum_subset hsub fun k hk hnot => ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hgt : s * n / (s + 1) < k := by
    by_contra hkle
    exact hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le _, not_lt.mp hkle⟩)
  have hmul : s * n < k * (s + 1) := by
    have h1 := Nat.lt_mul_of_div_lt hgt (Nat.succ_pos s)
    linarith
  have hsgt : s * (n - k) < k := by
    have hmul' : s * (n - k) + s * k = s * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hkn]
    nlinarith
  exact sPascal_eq_zero_of_gt hsgt

/-- Eq. (4) at $s = 2$: the ascending diagonal sums of the $2$-Pascal triangle
equal the canonical Tribonacci sequence `Nat.tribonacci (n + 2)`. -/
theorem sum_sPascal_diag_two_tribonacci (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 (2 * n / 3), sPascal 2 (n - k) k = Nat.tribonacci (n + 2) := by
  have h := sum_sPascal_diag 2 n
  rw [show (2 + 1 : ℕ) = 3 by decide, sStepFib_three_eq_tribonacci,
    show n + 1 + 1 = n + 2 by omega] at h
  exact h

/-- Section 2 diagonal-sum examples for the $2$-Pascal triangle, giving
$T_1 = 1$, $T_2 = 1$, $T_3 = 2$, $T_4 = 4$, and $T_5 = 7$ in shifted canonical indexing
(`Nat.tribonacci 2` through `Nat.tribonacci 6`). -/
theorem tribonacci_diag_examples :
    (∑ k ∈ Finset.Icc 0 (2 * 0 / 3), sPascal 2 (0 - k) k = Nat.tribonacci 2 ∧
      Nat.tribonacci 2 = 1) ∧
    (∑ k ∈ Finset.Icc 0 (2 * 1 / 3), sPascal 2 (1 - k) k = Nat.tribonacci 3 ∧
      Nat.tribonacci 3 = 1) ∧
    (∑ k ∈ Finset.Icc 0 (2 * 2 / 3), sPascal 2 (2 - k) k = Nat.tribonacci 4 ∧
      Nat.tribonacci 4 = 2) ∧
    (∑ k ∈ Finset.Icc 0 (2 * 3 / 3), sPascal 2 (3 - k) k = Nat.tribonacci 5 ∧
      Nat.tribonacci 5 = 4) ∧
    (∑ k ∈ Finset.Icc 0 (2 * 4 / 3), sPascal 2 (4 - k) k = Nat.tribonacci 6 ∧
      Nat.tribonacci 6 = 7) :=
  ⟨⟨sum_sPascal_diag_two_tribonacci 0, Nat.tribonacci_two⟩,
   ⟨sum_sPascal_diag_two_tribonacci 1, Nat.tribonacci_three⟩,
   ⟨sum_sPascal_diag_two_tribonacci 2, Nat.tribonacci_four⟩,
   ⟨sum_sPascal_diag_two_tribonacci 3, Nat.tribonacci_five⟩,
   ⟨sum_sPascal_diag_two_tribonacci 4, Nat.tribonacci_six⟩⟩

/-! ### Stars-and-bars (Lemma 1) -/

/-- Weak compositions: the number of nonnegative integer solutions to
$y_1 + \dots + y_m = k$ is $\binom{k + m - 1}{m - 1}$ for $m \ge 1$. -/
theorem card_weak_compositions {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (Finset.univ.filter (fun y : Fin m → Fin (k + 1) => ∑ i, (y i : ℕ) = k)).card =
      Nat.choose (k + m - 1) (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r generalizing k with
  | zero =>
    have h :
        Finset.univ.filter (fun y : Fin 1 → Fin (k + 1) => ∑ i, (y i : ℕ) = k) =
          {fun _ => ⟨k, Nat.lt_succ_self k⟩} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_one]
      constructor
      · intro hy
        funext i
        rw [Fin.eq_zero i]
        exact Fin.ext hy
      · rintro rfl
        rfl
    rw [h, Finset.card_singleton]
    simp
  | succ r ih =>
    have hmaps :
        ∀ y ∈ Finset.univ.filter (fun y : Fin (r + 2) → Fin (k + 1) => ∑ i, (y i : ℕ) = k),
          (y 0 : ℕ) ∈ Finset.Icc 0 k := by
      intro y _
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (y 0).isLt⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber :
        ∀ j ∈ Finset.Icc 0 k,
          ((Finset.univ.filter (fun y : Fin (r + 2) → Fin (k + 1) => ∑ i, (y i : ℕ) = k)).filter
            (fun y => (y 0 : ℕ) = j)).card = Nat.choose (k - j + r) r := by
      intro j hj
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hsub : k - j + (r + 1) - 1 = k - j + r := by omega
      have hr1 : r + 1 - 1 = r := by omega
      have hih := ih (k - j)
      rw [hsub, hr1] at hih
      rw [← hih]
      refine Finset.card_bij
        (fun y hy => fun i : Fin (r + 1) => ⟨(y i.succ : ℕ), ?_⟩) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hsum := hy.1
        rw [Fin.sum_univ_succ] at hsum
        have hle : (y i.succ : ℕ) ≤ ∑ m : Fin (r + 1), (y m.succ : ℕ) :=
          Finset.single_le_sum (f := fun m : Fin (r + 1) => (y m.succ : ℕ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hsum := hy.1
        rw [Fin.sum_univ_succ] at hsum
        omega
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        funext i
        refine Fin.cases ?_ ?_ i
        · exact Fin.ext (hy₁.2.trans hy₂.2.symm)
        · intro m
          have hm' := congrArg Fin.val (congrFun heq m)
          exact Fin.ext hm'
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        let y : Fin (r + 2) → Fin (k + 1) :=
          Fin.cons ⟨j, Nat.lt_succ_of_le hjk⟩
            (fun m => ⟨(z m : ℕ), Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp (z m).isLt)
              (Nat.sub_le k j))⟩)
        refine ⟨y, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
          refine ⟨?_, rfl⟩
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · funext m
          exact Fin.ext rfl
    rw [Finset.sum_congr rfl hfiber]
    have hreindex :
        ∑ j ∈ Finset.Icc 0 k, Nat.choose (k - j + r) r =
          ∑ t ∈ Finset.range (k + 1), Nat.choose (t + r) r := by
      refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ ≤ k := (Finset.mem_Icc.mp hj₁).2
        have h2 : j₂ ≤ k := (Finset.mem_Icc.mp hj₂).2
        omega
      · intro t ht
        have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        refine ⟨k - t, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
      · intro _ _
        rfl
    rw [hreindex, sum_range_choose_add]
    have h1 : k + (r + 2) - 1 = k + r + 1 := by omega
    have h2 : r + 2 - 1 = r + 1 := by omega
    rw [h1, h2]

/-- Lemma 1, stars-and-bars with lower bounds: the number of solutions to
$x_1 + \dots + x_p = n$ with $x_i \ge c_i$ is
$\binom{n - \sum_{i=1}^p c_i + (p - 1)}{p - 1}$, using the convention $\binom{u}{v} = 0$
whenever $u < v$. -/
theorem card_solutions_ge {p : ℕ} (hp : 1 ≤ p) (n : ℕ) (c : Fin p → ℕ) :
    (Finset.univ.filter (fun x : Fin p → Fin (n + 1) =>
        (∑ i, (x i : ℕ)) = n ∧ ∀ i, c i ≤ (x i : ℕ))).card =
      intChoose ((n : ℤ) - (∑ i, (c i : ℤ)) + ((p - 1 : ℕ) : ℤ)) (p - 1) := by
  by_cases hc : ∑ i, c i ≤ n
  · set k : ℕ := n - ∑ i, c i
    have hcast :
        (n : ℤ) - (∑ i, (c i : ℤ)) + ((p - 1 : ℕ) : ℤ) = ((k + p - 1 : ℕ) : ℤ) := by
      have hsum : (∑ i : Fin p, (c i : ℤ)) = ((∑ i : Fin p, c i : ℕ) : ℤ) := by
        exact_mod_cast (Nat.cast_sum Finset.univ c).symm
      rw [hsum]
      omega
    rw [hcast, intChoose_natCast, ← card_weak_compositions hp k]
    refine Finset.card_bij
      (fun x hx => fun i : Fin p => ⟨(x i : ℕ) - c i, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hle : (x i : ℕ) - c i ≤ ∑ j : Fin p, ((x j : ℕ) - c j) :=
        Finset.single_le_sum (f := fun j : Fin p => (x j : ℕ) - c j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hsubsum : ∑ j : Fin p, ((x j : ℕ) - c j) = k := by
        have hadd :
            ∑ j : Fin p, ((x j : ℕ) - c j) + ∑ j : Fin p, c j = ∑ j : Fin p, (x j : ℕ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hx.2 j)
        omega
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hadd :
          ∑ j : Fin p, ((x j : ℕ) - c j) + ∑ j : Fin p, c j = ∑ j : Fin p, (x j : ℕ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hx.2 j)
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      funext i
      have hi := congrArg Fin.val (congrFun heq i)
      dsimp only at hi
      have h1 := hx₁.2 i
      have h2 := hx₂.2 i
      exact Fin.ext (by omega)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hbound : ∀ i : Fin p, (y i : ℕ) + c i ≤ n := by
        intro i
        have hyi : (y i : ℕ) ≤ ∑ j : Fin p, (y j : ℕ) :=
          Finset.single_le_sum (f := fun j : Fin p => (y j : ℕ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hci : c i ≤ ∑ j : Fin p, c j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      let x : Fin p → Fin (n + 1) := fun i => ⟨(y i : ℕ) + c i, Nat.lt_succ_of_le (hbound i)⟩
      refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
        refine ⟨?_, fun i => Nat.le_add_left (c i) (y i : ℕ)⟩
        rw [Finset.sum_add_distrib, hy]
        omega
      · funext i
        exact Fin.ext (Nat.add_sub_cancel (y i : ℕ) (c i))
  · have hlt :
        (n : ℤ) - (∑ i, (c i : ℤ)) + ((p - 1 : ℕ) : ℤ) < ((p - 1 : ℕ) : ℤ) := by
      have hsum : (∑ i : Fin p, (c i : ℤ)) = ((∑ i : Fin p, c i : ℕ) : ℤ) := by
        exact_mod_cast (Nat.cast_sum Finset.univ c).symm
      rw [hsum]
      omega
    rw [intChoose_of_lt hlt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have hle : ∑ i : Fin p, c i ≤ ∑ i : Fin p, (x i : ℕ) :=
      Finset.sum_le_sum fun i _ => hx.2 i
    omega

/-- Lemma 1 in natural-number form when $\sum_{i=1}^p c_i \le n$. -/
theorem card_solutions_ge_nat {p : ℕ} (hp : 1 ≤ p) {n : ℕ} {c : Fin p → ℕ}
    (hc : ∑ i, c i ≤ n) :
    (Finset.univ.filter (fun x : Fin p → Fin (n + 1) =>
        (∑ i, (x i : ℕ)) = n ∧ ∀ i, c i ≤ (x i : ℕ))).card =
      Nat.choose (n - ∑ i, c i + (p - 1)) (p - 1) := by
  rw [card_solutions_ge hp n c]
  have hcast :
      (n : ℤ) - (∑ i, (c i : ℤ)) + ((p - 1 : ℕ) : ℤ) =
        ((n - ∑ i, c i + (p - 1) : ℕ) : ℤ) := by
    have hsum : (∑ i : Fin p, (c i : ℤ)) = ((∑ i : Fin p, c i : ℕ) : ℤ) := by
      exact_mod_cast (Nat.cast_sum Finset.univ c).symm
    rw [hsum]
    omega
  rw [hcast, intChoose_natCast]

/-! ### Direct stride recurrence for $K^{(s)}_{(s-1)(n-1)+1}$ -/

/-- Binomial expansion of $m$ applications of the delayed Fibonacci shift relation
$K^{(s)}_{r + s} = K^{(s)}_{r + s - 1} + K^{(s)}_r$. -/
private theorem delayedFib_shift_pow {s : ℕ} (hs : 2 ≤ s) (m : ℕ) :
    ∀ {r : ℕ}, 1 ≤ r →
      delayedFib s (r + m * s) =
        ∑ j ∈ Finset.range (m + 1), Nat.choose m j * delayedFib s (r + j * (s - 1)) := by
  induction m with
  | zero =>
    intro r _
    simp
  | succ m ih =>
    intro r hr
    have hstep : r + (m + 1) * s = (r + s) + m * s := by ring
    rw [hstep, ih (by omega)]
    have hsplit :
        ∀ j ∈ Finset.range (m + 1),
          Nat.choose m j * delayedFib s (r + s + j * (s - 1)) =
            Nat.choose m j * delayedFib s (r + (j + 1) * (s - 1)) +
              Nat.choose m j * delayedFib s (r + j * (s - 1)) := by
      intro j _
      have hrec := delayedFib_rec (u := s) (n := r + s + j * (s - 1)) (by omega) (by omega)
      have h1 : r + s + j * (s - 1) - 1 = r + (j + 1) * (s - 1) := by
        have : (j + 1) * (s - 1) = j * (s - 1) + (s - 1) := by ring
        omega
      have h2 : r + s + j * (s - 1) - s = r + j * (s - 1) := by omega
      rw [hrec, h1, h2, Nat.mul_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 :
        ∑ j ∈ Finset.range (m + 1), Nat.choose m j * delayedFib s (r + (j + 1) * (s - 1)) =
          ∑ j ∈ Finset.range m, Nat.choose m j * delayedFib s (r + (j + 1) * (s - 1)) +
            delayedFib s (r + (m + 1) * (s - 1)) := by
      rw [Finset.sum_range_succ, Nat.choose_self, one_mul]
    have h2 :
        ∑ j ∈ Finset.range (m + 1), Nat.choose m j * delayedFib s (r + j * (s - 1)) =
          ∑ j ∈ Finset.range m, Nat.choose m (j + 1) * delayedFib s (r + (j + 1) * (s - 1)) +
            delayedFib s r := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, one_mul, zero_mul, add_zero]
    have h3 :
        ∑ j ∈ Finset.range (m + 2), Nat.choose (m + 1) j * delayedFib s (r + j * (s - 1)) =
          ∑ j ∈ Finset.range m,
              Nat.choose (m + 1) (j + 1) * delayedFib s (r + (j + 1) * (s - 1)) +
            delayedFib s r + delayedFib s (r + (m + 1) * (s - 1)) := by
      rw [Finset.sum_range_succ, Nat.choose_self, one_mul,
        Finset.sum_range_succ', Nat.choose_zero_right, one_mul, zero_mul, add_zero]
    have hmid :
        ∑ j ∈ Finset.range m, Nat.choose m j * delayedFib s (r + (j + 1) * (s - 1)) +
          ∑ j ∈ Finset.range m, Nat.choose m (j + 1) * delayedFib s (r + (j + 1) * (s - 1)) =
          ∑ j ∈ Finset.range m,
            Nat.choose (m + 1) (j + 1) * delayedFib s (r + (j + 1) * (s - 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Nat.add_mul, Nat.choose_succ_succ]
    linarith

/-- Direct order-$s$ recurrence for the strided delayed Fibonacci sequence
$\tau_n = K^{(s)}_{(s-1)(n-1)+1}$ (remark following Theorem 3):
$K^{(s)}_{r + s(s-1)} = \sum_{j=0}^{s-1} \binom{s-1}{j} K^{(s)}_{r + j(s-1)}$ for $r \ge 1$. -/
theorem delayedFib_stride_recurrence {s : ℕ} (hs : 2 ≤ s) {r : ℕ} (hr : 1 ≤ r) :
    delayedFib s (r + s * (s - 1)) =
      ∑ j ∈ Finset.range s, Nat.choose (s - 1) j * delayedFib s (r + j * (s - 1)) := by
  have hmul : s * (s - 1) = (s - 1) * s := Nat.mul_comm s (s - 1)
  have hlen : s - 1 + 1 = s := by omega
  rw [hmul, delayedFib_shift_pow hs (s - 1) hr, hlen]

/-- Direct order-$s$ recurrence for $\tau_n = K^{(s)}_{(s-1)(n-1)+1}$ in explicit $\tau_n$ index
form (Section 1 remark following Theorem 3): for $s \ge 2$ and $n \ge s + 1$,
$\tau_n = \sum_{j=0}^{s-1} \binom{s-1}{j} \tau_{n - (s - j)}$. -/
theorem delayedFib_stride_recurrence_tau {s : ℕ} (hs : 2 ≤ s) {n : ℕ} (hn : s + 1 ≤ n) :
    delayedFib s ((s - 1) * (n - 1) + 1) =
      ∑ j ∈ Finset.range s,
        Nat.choose (s - 1) j * delayedFib s ((s - 1) * (n - (s - j) - 1) + 1) := by
  have h := delayedFib_stride_recurrence hs (r := (s - 1) * (n - s - 1) + 1) (by omega)
  have hlhs : (s - 1) * (n - s - 1) + 1 + s * (s - 1) = (s - 1) * (n - 1) + 1 := by
    have hsub : n - s - 1 + s = n - 1 := by omega
    calc
      (s - 1) * (n - s - 1) + 1 + s * (s - 1) = (s - 1) * (n - s - 1 + s) + 1 := by ring
      _ = (s - 1) * (n - 1) + 1 := by rw [hsub]
  rw [hlhs] at h
  rw [h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjs : j < s := Finset.mem_range.mp hj
  have hsub : n - s - 1 + j = n - (s - j) - 1 := by omega
  have hrhs : (s - 1) * (n - s - 1) + 1 + j * (s - 1) = (s - 1) * (n - (s - j) - 1) + 1 := by
    calc
      (s - 1) * (n - s - 1) + 1 + j * (s - 1) = (s - 1) * (n - s - 1 + j) + 1 := by ring
      _ = (s - 1) * (n - (s - j) - 1) + 1 := by rw [hsub]
  rw [hrhs]

/-- Concrete $s = 4$ remark recurrence (Section 1, following Theorem 3):
for $\tau_n = K^{(4)}_{3(n-1)+1}$ and $n \ge 5$,
$\tau_n = \tau_{n-1} + 3\tau_{n-2} + 3\tau_{n-3} + \tau_{n-4}$. -/
theorem delayedFib_four_stride_recurrence {n : ℕ} (hn : 5 ≤ n) :
    delayedFib 4 (3 * (n - 1) + 1) =
      delayedFib 4 (3 * (n - 2) + 1) + 3 * delayedFib 4 (3 * (n - 3) + 1) +
        3 * delayedFib 4 (3 * (n - 4) + 1) + delayedFib 4 (3 * (n - 5) + 1) := by
  have h := delayedFib_stride_recurrence (s := 4) (r := 3 * (n - 5) + 1) (by omega) (by omega)
  have hlhs : 3 * (n - 5) + 1 + 4 * (4 - 1) = 3 * (n - 1) + 1 := by omega
  rw [hlhs] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : Nat.choose 3 0 = 1 := by decide
  have hc1 : Nat.choose 3 1 = 3 := by decide
  have hc2 : Nat.choose 3 2 = 3 := by decide
  have hc3 : Nat.choose 3 3 = 1 := by decide
  have h1 : 3 * (n - 5) + 1 + 0 * (4 - 1) = 3 * (n - 5) + 1 := by omega
  have h2 : 3 * (n - 5) + 1 + 1 * (4 - 1) = 3 * (n - 4) + 1 := by omega
  have h3 : 3 * (n - 5) + 1 + 2 * (4 - 1) = 3 * (n - 3) + 1 := by omega
  have h4 : 3 * (n - 5) + 1 + 3 * (4 - 1) = 3 * (n - 2) + 1 := by omega
  rw [h1, h2, h3, h4]
  simp only [show (4 - 1 : ℕ) = 3 by decide, hc0, hc1, hc2, hc3, one_mul]
  ring

end Papers.arxiv_2304_05409
