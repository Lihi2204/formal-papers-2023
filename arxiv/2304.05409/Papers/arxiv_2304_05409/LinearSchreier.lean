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

public import Papers.arxiv_2304_05409.Prelims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Schreier Multiset Families and Colored Schreier Sets

This module proves Theorems 1, 2, and 3 from Section 2 of
Chu–Irmak–Miller–Szalay–Zhang (`arXiv:2304.05409v2`):

- `card_schreierMultisetA_filter_card`, `card_schreierMultisetA`, `card_schreierMultisetA_two`,
  and `card_schreierMultisetA_eq_kBonacci`: Theorem 1, showing $|\mathcal{A}^{(s-1)}_n| =
  F^{(s)}_n$, recovering Bird's Fibonacci identity at $s = 2$, and bridging to `Nat.kBonacci`.
- `schreierMultisetB_eq_singleton_zero`, `card_schreierMultisetB_filter_card`,
  `card_schreierMultisetB_eq_sum`, `card_schreierMultisetB_rec`, `card_schreierMultisetB`,
  `card_schreierMultisetB_two`, `card_schreierMultisetB_witness`, and
  `card_schreierMultisetB_two_witness`: Theorem 2, showing $|\mathcal{B}^{\mathbf{s}, u}_n| =
  K^{(u)}_n$, its Fibonacci specialization at $u = 2$, and non-degenerate witnesses.
- `card_coloredSchreierSet_filter_card`, `card_coloredSchreierSet`,
  `delayedFib_four_initial_values`, and `card_coloredSchreierSet_four_values`: Theorem 3, showing
  $|\mathcal{C}^{(s-1)}_n| = K^{(s)}_{(s-1)(n-1)+1}$, together with the Section 1 values for
  $s = 4$.
-/

public section

namespace Papers.arxiv_2304_05409

open PaperLib

/-! ### Helper lemmas for multisets supported on intervals -/

private theorem multiset_eq_sum_replicate {A : Multiset ℕ} {S : Finset ℕ}
    (hA : ∀ x ∈ A, x ∈ S) :
    A = ∑ x ∈ S, Multiset.replicate (A.count x) x := by
  ext y
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_ite_eq']
  split_ifs with hy
  · rfl
  · exact Multiset.count_eq_zero.mpr (fun h => hy (hA y h))

private theorem multiset_card_eq_sum_count {A : Multiset ℕ} {S : Finset ℕ}
    (hA : ∀ x ∈ A, x ∈ S) :
    A.card = ∑ x ∈ S, A.count x := by
  conv_lhs => rw [multiset_eq_sum_replicate hA]
  rw [Multiset.card_sum]
  simp

private theorem count_sum_replicate_shift {m a : ℕ} (f : Fin m → ℕ) (x : ℕ) :
    Multiset.count x (∑ i : Fin m, Multiset.replicate (f i) (a + i.1)) =
      if h : a ≤ x ∧ x < a + m then f ⟨x - a, by omega⟩ else 0 := by
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨x - a, by omega⟩]
    · have hx : a + (x - a) = x := by omega
      simp [hx]
    · intro i _ hne
      have hx : a + i.1 ≠ x := by
        intro heq
        apply hne
        exact Fin.ext (by dsimp only; omega)
      simp [hx]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hx : a + i.1 ≠ x := by omega
    simp [hx]

private theorem sum_Icc_eq_sum_fin {a b : ℕ} (g : ℕ → ℕ) :
    ∑ x ∈ Finset.Icc a b, g x = ∑ i : Fin (b + 1 - a), g (a + i.1) := by
  refine Finset.sum_bij (fun x hx => ⟨x - a, ?_⟩) ?_ ?_ ?_ ?_
  · have hx' := Finset.mem_Icc.mp hx
    omega
  · intro _ _
    exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_Icc.mp hx₁).1
    have h2 := (Finset.mem_Icc.mp hx₂).1
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  · intro i _
    refine ⟨a + i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  · intro x hx
    have hx1 := (Finset.mem_Icc.mp hx).1
    have hadd : a + (x - a) = x := by omega
    rw [hadd]

private theorem sum_Icc_eq_sum_fin_of_eq {a b m : ℕ} (hm : b + 1 - a = m) (g : ℕ → ℕ) :
    ∑ x ∈ Finset.Icc a b, g x = ∑ i : Fin m, g (a + i.1) := by
  subst hm
  exact sum_Icc_eq_sum_fin g

/-! ### Theorem 1: Schreier multisets and $s$-step Fibonacci numbers -/

/-- Exact fiber count for Theorem 1: the number of multisets in $\mathcal{A}^{(s-1)}_n$ of
cardinality $k + 1$ equals the $(s - 1)$-Pascal coefficient $\binom{n - 1 - k}{k}_{s - 1}$. -/
theorem card_schreierMultisetA_filter_card {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) (k : ℕ) :
    ((schreierMultisetA s n).filter (fun A => A.card = k + 1)).card =
      sPascal (s - 1) (n - 1 - k) k := by
  have hs1 : s - 1 + 1 = s := by omega
  rw [sPascal_def, hs1]
  refine Finset.card_bij
    (fun A hA => fun i : Fin (n - 1 - k) => ⟨A.count (k + 1 + i.1), ?_⟩) ?_ ?_ ?_
  · simp only [Finset.mem_filter, mem_schreierMultisetA] at hA
    have hle := Multiset.le_iff_count.mp hA.1.1 (k + 1 + i.1)
    rw [count_baseMultisetA hn] at hle
    have hrange : 1 ≤ k + 1 + i.1 ∧ k + 1 + i.1 ≤ n - 1 := ⟨by omega, by omega⟩
    simp only [hrange, and_self, ↓reduceIte] at hle
    omega
  · intro A hA
    simp only [Finset.mem_filter, mem_schreierMultisetA, Finset.mem_univ, true_and] at hA ⊢
    rcases hA with ⟨⟨hAle, hnA, hmin⟩, hcard⟩
    have hsupp : ∀ x ∈ A, x ∈ insert n (Finset.Icc (k + 1) (n - 1)) := by
      intro x hx
      have hcnt : 0 < Multiset.count x (baseMultisetA s n) :=
        lt_of_lt_of_le (Multiset.count_pos.mpr hx) (Multiset.le_iff_count.mp hAle x)
      rw [count_baseMultisetA hn] at hcnt
      have hkx : k + 1 ≤ x := hcard ▸ hmin x hx
      rw [Finset.mem_insert, Finset.mem_Icc]
      by_cases hx1 : 1 ≤ x ∧ x ≤ n - 1
      · exact Or.inr ⟨hkx, hx1.2⟩
      · simp only [hx1, ↓reduceIte] at hcnt
        by_cases hxn : x = n
        · exact Or.inl hxn
        · simp [hxn] at hcnt
    have hcard_sum := multiset_card_eq_sum_count hsupp
    have hn_not : n ∉ Finset.Icc (k + 1) (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_insert hn_not] at hcard_sum
    have hcnt_n : A.count n = 1 := by
      have hge : 1 ≤ A.count n := Nat.succ_le_of_lt (Multiset.count_pos.mpr hnA)
      have hle := Multiset.le_iff_count.mp hAle n
      rw [count_baseMultisetA hn] at hle
      have hnot : ¬ (1 ≤ n ∧ n ≤ n - 1) := by omega
      simp only [hnot, ↓reduceIte] at hle
      omega
    rw [hcnt_n, sum_Icc_eq_sum_fin_of_eq (by omega : n - 1 + 1 - (k + 1) = n - 1 - k)] at hcard_sum
    omega
  · intro A₁ hA₁ A₂ hA₂ heq
    simp only [Finset.mem_filter, mem_schreierMultisetA] at hA₁ hA₂
    ext x
    by_cases hxn : x = n
    · subst hxn
      have hc₁ : A₁.count x = 1 := by
        have hge : 1 ≤ A₁.count x := Nat.succ_le_of_lt (Multiset.count_pos.mpr hA₁.1.2.1)
        have hle := Multiset.le_iff_count.mp hA₁.1.1 x
        rw [count_baseMultisetA hn] at hle
        have hnot : ¬ (1 ≤ x ∧ x ≤ x - 1) := by omega
        simp only [hnot, ↓reduceIte] at hle
        omega
      have hc₂ : A₂.count x = 1 := by
        have hge : 1 ≤ A₂.count x := Nat.succ_le_of_lt (Multiset.count_pos.mpr hA₂.1.2.1)
        have hle := Multiset.le_iff_count.mp hA₂.1.1 x
        rw [count_baseMultisetA hn] at hle
        have hnot : ¬ (1 ≤ x ∧ x ≤ x - 1) := by omega
        simp only [hnot, ↓reduceIte] at hle
        omega
      omega
    · by_cases hxr : k + 1 ≤ x ∧ x ≤ n - 1
      · have hi := congrArg Fin.val (congrFun heq ⟨x - (k + 1), by omega⟩)
        dsimp only at hi
        have hxadd : k + 1 + (x - (k + 1)) = x := by omega
        rw [hxadd] at hi
        exact hi
      · have hzero : ∀ {A : Multiset ℕ},
            (A ≤ baseMultisetA s n ∧ n ∈ A ∧ ∀ y ∈ A, A.card ≤ y) ∧ A.card = k + 1 →
            A.count x = 0 := by
          intro A hA
          refine Multiset.count_eq_zero.mpr fun hxA => ?_
          have hcnt : 0 < Multiset.count x (baseMultisetA s n) :=
            lt_of_lt_of_le (Multiset.count_pos.mpr hxA) (Multiset.le_iff_count.mp hA.1.1 x)
          rw [count_baseMultisetA hn] at hcnt
          have hkx : k + 1 ≤ x := hA.2 ▸ hA.1.2.2 x hxA
          by_cases hx1 : 1 ≤ x ∧ x ≤ n - 1
          · exact hxr ⟨hkx, hx1.2⟩
          · simp [hx1, hxn] at hcnt
        rw [hzero hA₁, hzero hA₂]
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let A : Multiset ℕ :=
      (∑ i : Fin (n - 1 - k), Multiset.replicate (f i : ℕ) (k + 1 + i.1)) + {n}
    have hcountA : ∀ x : ℕ,
        A.count x =
          (if h : k + 1 ≤ x ∧ x < k + 1 + (n - 1 - k) then
            (f ⟨x - (k + 1), by omega⟩ : ℕ) else 0) + (if x = n then 1 else 0) := by
      intro x
      simp only [A, Multiset.count_add, Multiset.count_singleton]
      rw [count_sum_replicate_shift (fun i => (f i : ℕ)) x]
    have hkn : k + 1 ≤ n := by
      by_contra hgt
      have hzero : n - 1 - k = 0 := by omega
      have hsum0 : ∑ i : Fin (n - 1 - k), (f i : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := i.isLt
        omega
      omega
    refine ⟨A, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_schreierMultisetA]
      have hcardA : A.card = k + 1 := by
        simp only [A, Multiset.card_add, Multiset.card_sum, Multiset.card_replicate,
          Multiset.card_singleton]
        omega
      refine ⟨⟨?_, ?_, ?_⟩, hcardA⟩
      · rw [Multiset.le_iff_count]
        intro x
        rw [hcountA x, count_baseMultisetA hn]
        by_cases hx : k + 1 ≤ x ∧ x < k + 1 + (n - 1 - k)
        · have hx1 : 1 ≤ x ∧ x ≤ n - 1 := ⟨by omega, by omega⟩
          have hne : x ≠ n := by omega
          have hflt : (f ⟨x - (k + 1), by omega⟩ : ℕ) < s := (f _).isLt
          rw [dite_eq_left hx, ite_eq_right hne, add_zero, ite_eq_left hx1]
          omega
        · by_cases hxn : x = n
          · subst hxn
            have hx1 : ¬ (1 ≤ x ∧ x ≤ x - 1) := by omega
            simp [hx, hx1]
          · simp [hx, hxn]
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self n))
      · intro x hx
        have hpos : 0 < A.count x := Multiset.count_pos.mpr hx
        rw [hcountA x] at hpos
        rw [hcardA]
        by_cases hxr : k + 1 ≤ x ∧ x < k + 1 + (n - 1 - k)
        · exact hxr.1
        · by_cases hxn : x = n
          · omega
          · simp [hxr, hxn] at hpos
    · funext j
      apply Fin.ext
      dsimp only
      rw [hcountA (k + 1 + j.1)]
      have hxr : k + 1 ≤ k + 1 + j.1 ∧ k + 1 + j.1 < k + 1 + (n - 1 - k) := ⟨by omega, by omega⟩
      have hne : k + 1 + j.1 ≠ n := by omega
      rw [dite_eq_left hxr, ite_eq_right hne, add_zero]
      have hj : (⟨k + 1 + j.1 - (k + 1), by omega⟩ : Fin (n - 1 - k)) = j :=
        Fin.ext (by dsimp only; omega)
      rw [hj]

/-- Theorem 1: for all $n \ge 1$ and $s \ge 2$,
$|\mathcal{A}^{(s-1)}_n| = F^{(s)}_n$. -/
theorem card_schreierMultisetA {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) :
    (schreierMultisetA s n).card = sStepFib s n := by
  have hmaps : ∀ A ∈ schreierMultisetA s n, A.card - 1 ∈ Finset.Icc 0 ((s - 1) * (n - 1) / s) := by
    intro A hA
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    set k := A.card - 1
    have hA1 : 1 ≤ A.card := Nat.succ_le_of_lt (Multiset.card_pos_iff_exists_mem.mpr
      ⟨n, (mem_schreierMultisetA.mp hA).2.1⟩)
    have hkcard : A.card = k + 1 := by omega
    have hpos : 0 < ((schreierMultisetA s n).filter (fun B => B.card = k + 1)).card :=
      Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hkcard⟩⟩
    rw [card_schreierMultisetA_filter_card hn hs k] at hpos
    have hle : k ≤ (s - 1) * (n - 1 - k) := by
      by_contra hgt
      have hz := sPascal_eq_zero_of_gt (not_le.mp hgt)
      omega
    have hkn : k ≤ n - 1 := by
      by_contra hgt
      have hz : n - 1 - k = 0 := by omega
      rw [hz, Nat.mul_zero] at hle
      omega
    have hmul : (s - 1) * (n - 1 - k) + (s - 1) * k = (s - 1) * (n - 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hkn]
    have hsk : k * s ≤ (s - 1) * (n - 1) := by
      have : k * s = k + (s - 1) * k := by
        have hs1 : s = 1 + (s - 1) := by omega
        conv_lhs => rw [hs1]
        ring
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hsk
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm :
      ∀ k ∈ Finset.Icc 0 ((s - 1) * (n - 1) / s),
        ((schreierMultisetA s n).filter (fun A => A.card - 1 = k)).card =
          sPascal (s - 1) (n - 1 - k) k := by
    intro k _
    have hfilt :
        (schreierMultisetA s n).filter (fun A => A.card - 1 = k) =
          (schreierMultisetA s n).filter (fun A => A.card = k + 1) := by
      ext A
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hA, hsub⟩
        have hA1 : 1 ≤ A.card := Nat.succ_le_of_lt (Multiset.card_pos_iff_exists_mem.mpr
          ⟨n, (mem_schreierMultisetA.mp hA).2.1⟩)
        exact ⟨hA, by omega⟩
      · rintro ⟨hA, heq⟩
        exact ⟨hA, by omega⟩
    rw [hfilt, card_schreierMultisetA_filter_card hn hs k]
  rw [Finset.sum_congr rfl hterm]
  have hdiag := sum_sPascal_diag (s - 1) (n - 1)
  have hs1 : s - 1 + 1 = s := by omega
  have hn1 : n - 1 + 1 = n := by omega
  rw [hs1, hn1] at hdiag
  exact hdiag

/-- Bird's theorem as the $s = 2$ specialization of Theorem 1:
$|\mathcal{A}^{(1)}_n| = F_n$ for all $n \ge 1$. -/
theorem card_schreierMultisetA_two {n : ℕ} (hn : 1 ≤ n) :
    (schreierMultisetA 2 n).card = Nat.fib n := by
  rw [card_schreierMultisetA hn (by omega), sStepFib_two_eq_fib]

/-- Theorem 1 expressed in terms of `PaperLib`'s `Nat.kBonacci`. -/
theorem card_schreierMultisetA_eq_kBonacci {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) :
    (schreierMultisetA s n).card = Nat.kBonacci s (n + s - 2) := by
  rw [card_schreierMultisetA hn hs, sStepFib_eq_kBonacci hs n]

/-! ### Theorem 2: Unfixed-maximum Schreier multisets and $K^{(u)}_n$ -/

private theorem le_of_mem_of_le_baseMultisetB {s : ℕ → ℕ} {n : ℕ} {B : Multiset ℕ}
    (hBle : B ≤ baseMultisetB s n) {x : ℕ} (hx : x ∈ B) : x ≤ n := by
  have hcnt : 0 < Multiset.count x (baseMultisetB s n) :=
    lt_of_lt_of_le (Multiset.count_pos.mpr hx) (Multiset.le_iff_count.mp hBle x)
  rw [count_baseMultisetB] at hcnt
  by_contra hgt
  have hnot : ¬ (1 ≤ x ∧ x ≤ n) := by omega
  simp [hnot] at hcnt

/-- Base cases of Theorem 2: for $n \le u$, the only multiset in $\mathcal{B}^{\mathbf{s}, u}_n$
is the empty multiset. -/
theorem schreierMultisetB_eq_singleton_zero {s : ℕ → ℕ} {u n : ℕ} (hnu : n ≤ u) :
    schreierMultisetB s u n = {0} := by
  ext B
  simp only [mem_schreierMultisetB, Finset.mem_singleton]
  constructor
  · rintro ⟨hBle, hmin⟩
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hxB
    have hcard : 1 ≤ B.card := Nat.succ_le_of_lt (Multiset.card_pos_iff_exists_mem.mpr ⟨x, hxB⟩)
    have hge : u * B.card + 1 ≤ x := hmin x hxB
    have hle : x ≤ n := le_of_mem_of_le_baseMultisetB hBle hxB
    have hu : u ≤ u * B.card := Nat.le_mul_of_pos_right u hcard
    omega
  · rintro rfl
    simp

/-- Eq. (5): for $u \ge 2$, $n \ge 1$, and $k \le \lfloor (n - 1) / u \rfloor$,
the number of $k$-element multisets in $\mathcal{B}^{\mathbf{s}, u}_n$ is
$\binom{k + n - uk - 1}{k}$. -/
theorem card_schreierMultisetB_filter_card {u : ℕ} (hu : 2 ≤ u) {s : ℕ → ℕ}
    (hs : ∀ m k, 1 ≤ k → u * k + 1 ≤ m → k ≤ s m) {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ (n - 1) / u) :
    ((schreierMultisetB s u n).filter (fun B => B.card = k)).card =
      Nat.choose (k + n - u * k - 1) k := by
  have huk : u * k ≤ n - 1 := by
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mp hk
    rw [Nat.mul_comm] at h
    exact h
  have hm : 1 ≤ n - u * k := by omega
  have hsymm : Nat.choose (k + (n - u * k) - 1) (n - u * k - 1) =
      Nat.choose (k + n - u * k - 1) k := by
    have htop : k + (n - u * k) - 1 = k + n - u * k - 1 := by omega
    rw [htop, ← Nat.choose_symm (by omega : n - u * k - 1 ≤ k + n - u * k - 1)]
    congr 1
    omega
  rw [← hsymm, ← card_weak_compositions hm k]
  refine Finset.card_bij
    (fun B hB => fun i : Fin (n - u * k) => ⟨B.count (u * k + 1 + i.1), ?_⟩) ?_ ?_ ?_
  · simp only [Finset.mem_filter] at hB
    have hle : B.count (u * k + 1 + i.1) ≤ B.card := Multiset.count_le_card _ _
    omega
  · intro B hB
    simp only [Finset.mem_filter, mem_schreierMultisetB, Finset.mem_univ, true_and] at hB ⊢
    rcases hB with ⟨⟨hBle, hmin⟩, hcard⟩
    have hsupp : ∀ x ∈ B, x ∈ Finset.Icc (u * k + 1) n := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨hcard ▸ hmin x hx, le_of_mem_of_le_baseMultisetB hBle hx⟩
    have hcard_sum := multiset_card_eq_sum_count hsupp
    rw [sum_Icc_eq_sum_fin_of_eq (by omega : n + 1 - (u * k + 1) = n - u * k)] at hcard_sum
    omega
  · intro B₁ hB₁ B₂ hB₂ heq
    simp only [Finset.mem_filter, mem_schreierMultisetB] at hB₁ hB₂
    ext x
    by_cases hxr : u * k + 1 ≤ x ∧ x ≤ n
    · have hi := congrArg Fin.val (congrFun heq ⟨x - (u * k + 1), by omega⟩)
      dsimp only at hi
      have hxadd : u * k + 1 + (x - (u * k + 1)) = x := by omega
      rw [hxadd] at hi
      exact hi
    · have hzero : ∀ {B : Multiset ℕ},
          (B ≤ baseMultisetB s n ∧ ∀ y ∈ B, u * B.card + 1 ≤ y) ∧ B.card = k →
          B.count x = 0 := by
        intro B hB
        refine Multiset.count_eq_zero.mpr fun hxB => ?_
        exact hxr ⟨hB.2 ▸ hB.1.2 x hxB, le_of_mem_of_le_baseMultisetB hB.1.1 hxB⟩
      rw [hzero hB₁, hzero hB₂]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    let B : Multiset ℕ :=
      ∑ i : Fin (n - u * k), Multiset.replicate (y i : ℕ) (u * k + 1 + i.1)
    have hcountB : ∀ x : ℕ,
        B.count x =
          if h : u * k + 1 ≤ x ∧ x < u * k + 1 + (n - u * k) then
            (y ⟨x - (u * k + 1), by omega⟩ : ℕ) else 0 := by
      intro x
      exact count_sum_replicate_shift (fun i => (y i : ℕ)) x
    have hcardB : B.card = k := by
      simp only [B, Multiset.card_sum, Multiset.card_replicate]
      exact hy
    refine ⟨B, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_schreierMultisetB]
      refine ⟨⟨?_, ?_⟩, hcardB⟩
      · rw [Multiset.le_iff_count]
        intro x
        rw [hcountB x, count_baseMultisetB]
        split_ifs with hx1 hx2
        · by_cases hk0 : k = 0
          · have hy0 : (y ⟨x - (u * k + 1), by omega⟩ : ℕ) = 0 := by
              have hlt := (y ⟨x - (u * k + 1), by omega⟩).isLt
              omega
            omega
          · have hyle : (y ⟨x - (u * k + 1), by omega⟩ : ℕ) ≤ k :=
              Nat.lt_succ_iff.mp (y _).isLt
            exact le_trans hyle (hs x k (by omega) hx1.1)
        · exfalso
          exact hx2 ⟨by omega, by omega⟩
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      · intro x hx
        have hpos : 0 < B.count x := Multiset.count_pos.mpr hx
        rw [hcountB x] at hpos
        split_ifs at hpos with hxr
        · rw [hcardB]
          exact hxr.1
        · omega
    · funext j
      apply Fin.ext
      dsimp only
      rw [hcountB (u * k + 1 + j.1)]
      have hxr : u * k + 1 ≤ u * k + 1 + j.1 ∧ u * k + 1 + j.1 < u * k + 1 + (n - u * k) :=
        ⟨by omega, by omega⟩
      rw [dite_eq_left hxr]
      have hj : (⟨u * k + 1 + j.1 - (u * k + 1), by omega⟩ : Fin (n - u * k)) = j :=
        Fin.ext (by dsimp only; omega)
      rw [hj]

/-- Eq. (6): the binomial-sum formula
$|\mathcal{B}^{\mathbf{s}, u}_n| = \sum_{k=0}^{\lfloor (n - 1) / u \rfloor}
\binom{k + n - uk - 1}{k}$. -/
theorem card_schreierMultisetB_eq_sum {u : ℕ} (hu : 2 ≤ u) {s : ℕ → ℕ}
    (hs : ∀ m k, 1 ≤ k → u * k + 1 ≤ m → k ≤ s m) {n : ℕ} (hn : 1 ≤ n) :
    (schreierMultisetB s u n).card =
      ∑ k ∈ Finset.Icc 0 ((n - 1) / u), Nat.choose (k + n - u * k - 1) k := by
  have hmaps : ∀ B ∈ schreierMultisetB s u n, B.card ∈ Finset.Icc 0 ((n - 1) / u) := by
    intro B hB
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    by_cases h0 : B.card = 0
    · rw [h0]
      exact Nat.zero_le _
    · obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero h0)
      have hBm := mem_schreierMultisetB.mp hB
      have hge : u * B.card + 1 ≤ x := hBm.2 x hx
      have hle : x ≤ n := le_of_mem_of_le_baseMultisetB hBm.1 hx
      rw [Nat.le_div_iff_mul_le (by omega : 0 < u), Nat.mul_comm]
      omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact card_schreierMultisetB_filter_card hu hs hn (Finset.mem_Icc.mp hk).2

/-- Recurrence for Theorem 2: for $n \ge u + 1$,
$|\mathcal{B}^{\mathbf{s}, u}_n| = |\mathcal{B}^{\mathbf{s}, u}_{n-1}| +
|\mathcal{B}^{\mathbf{s}, u}_{n-u}|$. -/
theorem card_schreierMultisetB_rec {u : ℕ} (hu : 2 ≤ u) {s : ℕ → ℕ}
    (hs : ∀ m k, 1 ≤ k → u * k + 1 ≤ m → k ≤ s m) {n : ℕ} (hn : u + 1 ≤ n) :
    (schreierMultisetB s u n).card =
      (schreierMultisetB s u (n - 1)).card + (schreierMultisetB s u (n - u)).card := by
  rw [card_schreierMultisetB_eq_sum hu hs (by omega),
    card_schreierMultisetB_eq_sum hu hs (by omega),
    card_schreierMultisetB_eq_sum hu hs (by omega)]
  set m := (n - 1) / u with hm_def
  have hm1 : 1 ≤ m := by
    rw [hm_def, Nat.le_div_iff_mul_le (by omega : 0 < u)]
    omega
  have hdiv_eq : u * m + (n - 1) % u = n - 1 := by
    rw [hm_def]
    exact Nat.div_add_mod (n - 1) u
  have hum1 : u * (m - 1) + u = u * m := by
    conv_rhs => rw [← Nat.sub_add_cancel hm1]
    rw [Nat.mul_add, Nat.mul_one]
  have hdiv_sub : (n - u - 1) / u = m - 1 := by
    have hsplit : n - 1 = (n - u - 1) + u := by omega
    rw [hm_def, hsplit, Nat.add_div_right _ (by omega : 0 < u), Nat.add_sub_cancel]
  rw [hdiv_sub]
  have hshift :
      ∑ j ∈ Finset.Icc 0 (m - 1), Nat.choose (j + (n - u) - u * j - 1) j =
        ∑ k ∈ Finset.Icc 1 m, Nat.choose (k - 1 + (n - u) - u * (k - 1) - 1) (k - 1) := by
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ heq
      omega
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
    · intro j _
      simp
  rw [hshift]
  have hpascal :
      ∀ k, 1 ≤ k → u * k ≤ n - 2 →
        Nat.choose (k + n - u * k - 1) k =
          Nat.choose (k + (n - 1) - u * k - 1) k +
            Nat.choose (k - 1 + (n - u) - u * (k - 1) - 1) (k - 1) := by
    intro k hk1 huk2
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have huk_mul : u * r + u = u * (r + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have h1 : r + 1 + n - u * (r + 1) - 1 = (r + 1 + (n - 1) - u * (r + 1) - 1) + 1 := by omega
    have h2 : r + 1 - 1 + (n - u) - u * (r + 1 - 1) - 1 =
        r + 1 + (n - 1) - u * (r + 1) - 1 := by
      rw [Nat.add_sub_cancel]
      omega
    rw [h1, h2, Nat.add_sub_cancel, Nat.choose_succ_succ, add_comm]
  have hsplit_zero : ∀ M (f : ℕ → ℕ),
      ∑ k ∈ Finset.Icc 0 M, f k = f 0 + ∑ k ∈ Finset.Icc 1 M, f k := by
    intro M f
    have hIcc : Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
  by_cases hmod : (n - 1) % u = 0
  · have hmul : u * m = n - 1 := by omega
    have hdiv_prev : (n - 1 - 1) / u = m - 1 := by
      have hdecomp : n - 1 - 1 = (u - 1) + u * (m - 1) := by omega
      rw [hdecomp, Nat.add_mul_div_left _ _ (by omega : 0 < u),
        Nat.div_eq_of_lt (by omega : u - 1 < u), zero_add]
    rw [hdiv_prev, hsplit_zero m, hsplit_zero (m - 1)]
    have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hm_not : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc_m, Finset.sum_insert hm_not, Finset.sum_insert hm_not]
    have htop_eq :
        Nat.choose (m + n - u * m - 1) m =
          Nat.choose (m - 1 + (n - u) - u * (m - 1) - 1) (m - 1) := by
      have ha : m + n - u * m - 1 = m := by omega
      have hb : m - 1 + (n - u) - u * (m - 1) - 1 = m - 1 := by omega
      rw [ha, hb, Nat.choose_self, Nat.choose_self]
    have hmid :
        ∑ k ∈ Finset.Icc 1 (m - 1), Nat.choose (k + n - u * k - 1) k =
          ∑ k ∈ Finset.Icc 1 (m - 1), Nat.choose (k + (n - 1) - u * k - 1) k +
            ∑ k ∈ Finset.Icc 1 (m - 1),
              Nat.choose (k - 1 + (n - u) - u * (k - 1) - 1) (k - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      have hle : u * k ≤ u * (m - 1) := Nat.mul_le_mul_left u hk'.2
      exact hpascal k hk'.1 (by omega)
    simp only [Nat.choose_zero_right]
    linarith
  · have hrem : 1 ≤ (n - 1) % u ∧ (n - 1) % u < u :=
      ⟨Nat.pos_of_ne_zero hmod, Nat.mod_lt _ (by omega : 0 < u)⟩
    have hdiv_prev : (n - 1 - 1) / u = m := by
      have hdecomp : n - 1 - 1 = ((n - 1) % u - 1) + u * m := by omega
      rw [hdecomp, Nat.add_mul_div_left _ _ (by omega : 0 < u),
        Nat.div_eq_of_lt (by omega : (n - 1) % u - 1 < u), zero_add]
    rw [hdiv_prev, hsplit_zero m, hsplit_zero m]
    have hmid :
        ∑ k ∈ Finset.Icc 1 m, Nat.choose (k + n - u * k - 1) k =
          ∑ k ∈ Finset.Icc 1 m, Nat.choose (k + (n - 1) - u * k - 1) k +
            ∑ k ∈ Finset.Icc 1 m,
              Nat.choose (k - 1 + (n - u) - u * (k - 1) - 1) (k - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      have hle : u * k ≤ u * m := Nat.mul_le_mul_left u hk'.2
      exact hpascal k hk'.1 (by omega)
    simp only [Nat.choose_zero_right]
    linarith

/-- Theorem 2: for $u \ge 2$ and any sequence $\mathbf{s}$ with
$s_m \ge k$ whenever $k \ge 1$ and $m \ge uk + 1$, we have
$|\mathcal{B}^{\mathbf{s}, u}_n| = K^{(u)}_n$ for all $n \ge 1$. -/
theorem card_schreierMultisetB {u : ℕ} (hu : 2 ≤ u) {s : ℕ → ℕ}
    (hs : ∀ m k, 1 ≤ k → u * k + 1 ≤ m → k ≤ s m) {n : ℕ} (hn : 1 ≤ n) :
    (schreierMultisetB s u n).card = delayedFib u n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnu : n ≤ u
    · rw [schreierMultisetB_eq_singleton_zero hnu, Finset.card_singleton,
        delayedFib_of_le (by omega) hn hnu]
    · have hge : u + 1 ≤ n := by omega
      rw [card_schreierMultisetB_rec hu hs hge, delayedFib_rec (by omega) hge,
        ih (n - 1) (by omega) (by omega), ih (n - u) (by omega) (by omega)]

/-- The $u = 2$ Fibonacci specialization of Theorem 2:
$|\mathcal{B}^{\mathbf{s}, 2}_n| = F_n$ for all $n \ge 1$. -/
theorem card_schreierMultisetB_two {s : ℕ → ℕ}
    (hs : ∀ m k, 1 ≤ k → 2 * k + 1 ≤ m → k ≤ s m) {n : ℕ} (hn : 1 ≤ n) :
    (schreierMultisetB s 2 n).card = Nat.fib n := by
  rw [card_schreierMultisetB (by omega) hs hn, delayedFib_two_eq_fib]

/-- Non-degenerate witness for Theorem 2 at $u = 3$, $s_m = \lfloor (m - 1) / 3 \rfloor$,
and $n = 5$. -/
theorem card_schreierMultisetB_witness :
    (∀ m k, 1 ≤ k → 3 * k + 1 ≤ m → k ≤ (m - 1) / 3) ∧
    (schreierMultisetB (fun m => (m - 1) / 3) 3 5).card = delayedFib 3 5 ∧
    delayedFib 3 5 = 3 := by
  have hs : ∀ m k, 1 ≤ k → 3 * k + 1 ≤ m → k ≤ (m - 1) / 3 := by
    intro m k _ hmk
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h1 : delayedFib 3 1 = 1 := delayedFib_of_le (by omega) (by omega) (by omega)
  have h2 : delayedFib 3 2 = 1 := delayedFib_of_le (by omega) (by omega) (by omega)
  have h3 : delayedFib 3 3 = 1 := delayedFib_of_le (by omega) (by omega) (by omega)
  have h4rec : delayedFib 3 4 = delayedFib 3 3 + delayedFib 3 1 :=
    delayedFib_rec (by omega) (by omega)
  have h5rec : delayedFib 3 5 = delayedFib 3 4 + delayedFib 3 2 :=
    delayedFib_rec (by omega) (by omega)
  have h5 : delayedFib 3 5 = 3 := by omega
  exact ⟨hs, card_schreierMultisetB (by omega) hs (by omega), h5⟩

/-- Non-degenerate witness for the $u = 2$ specialization of Theorem 2 at $s_m = m$ and
$n = 5$. -/
theorem card_schreierMultisetB_two_witness :
    (∀ m k, 1 ≤ k → 2 * k + 1 ≤ m → k ≤ id m) ∧
    (schreierMultisetB id 2 5).card = Nat.fib 5 ∧
    Nat.fib 5 = 5 := by
  have hs : ∀ m k, 1 ≤ k → 2 * k + 1 ≤ m → k ≤ id m := by
    intro m k _ hmk
    dsimp [id]
    omega
  exact ⟨hs, card_schreierMultisetB_two hs (by omega), by decide⟩

/-! ### Theorem 3: Colored Schreier sets and strided delayed Fibonacci numbers -/

/-- Exact fiber count for Theorem 3: the number of $k$-element sets in $\mathcal{C}^{(s-1)}_n$
equals $\binom{(n - k)(s - 1)}{k - 1}$ for all $n \ge 1$, $s \ge 2$, and $k \ge 1$. -/
theorem card_coloredSchreierSet_filter_card {n s k : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (hk : 1 ≤ k) :
    ((coloredSchreierSet s n).filter (fun C => C.card = k)).card =
      Nat.choose ((n - k) * (s - 1)) (k - 1) := by
  set U : Finset (ℕ × ℕ) := (Finset.Icc k (n - 1)) ×ˢ (Finset.Icc 1 (s - 1))
  have hUcard : U.card = (n - k) * (s - 1) := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    have h1 : n - 1 + 1 - k = n - k := by omega
    have h2 : s - 1 + 1 - 1 = s - 1 := by omega
    rw [h1, h2]
  rw [← hUcard, ← Finset.card_powersetCard (k - 1) U]
  refine Finset.card_bij (fun C _ => C.erase (n, 0)) ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_filter, mem_coloredSchreierSet, Finset.mem_powersetCard] at hC ⊢
    rcases hC with ⟨⟨hCsub, hnC, hmin⟩, hcard⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_erase] at hx
      have hbase := mem_coloredBaseSet.mp (hCsub hx.2)
      rcases hbase with rfl | ⟨⟨_, hx1⟩, ⟨hx2l, hx2u⟩⟩
      · exact absurd rfl hx.1
      · have hkx : k ≤ x.1 := hcard ▸ hmin x hx.2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hkx, hx1⟩, Finset.mem_Icc.mpr ⟨hx2l, hx2u⟩⟩
    · rw [Finset.card_erase_of_mem hnC, hcard]
  · intro C₁ hC₁ C₂ hC₂ heq
    simp only [Finset.mem_filter, mem_coloredSchreierSet] at hC₁ hC₂
    have h1 : insert (n, 0) (C₁.erase (n, 0)) = C₁ := Finset.insert_erase hC₁.1.2.1
    have h2 : insert (n, 0) (C₂.erase (n, 0)) = C₂ := Finset.insert_erase hC₂.1.2.1
    rw [← h1, ← h2, heq]
  · intro D hD
    rw [Finset.mem_powersetCard] at hD
    rcases hD with ⟨hDU, hDcard⟩
    have hn_not : (n, 0) ∉ D := by
      intro hmem
      have hmemU := Finset.mem_product.mp (hDU hmem)
      have hle := (Finset.mem_Icc.mp hmemU.1).2
      omega
    have hkn : k ≤ n := by
      by_cases hk1 : k = 1
      · omega
      · have hne : D.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hxD⟩ := hne
        have hmemU := Finset.mem_product.mp (hDU hxD)
        have hkx := Finset.mem_Icc.mp hmemU.1
        omega
    refine ⟨insert (n, 0) D, ?_, Finset.erase_insert hn_not⟩
    simp only [Finset.mem_filter, mem_coloredSchreierSet]
    have hcard : (insert (n, 0) D).card = k := by
      rw [Finset.card_insert_of_notMem hn_not, hDcard]
      omega
    refine ⟨⟨?_, Finset.mem_insert_self _ _, ?_⟩, hcard⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rw [mem_coloredBaseSet]
      rcases hx with rfl | hxD
      · exact Or.inl rfl
      · have hmemU := Finset.mem_product.mp (hDU hxD)
        have h1 := Finset.mem_Icc.mp hmemU.1
        have h2 := Finset.mem_Icc.mp hmemU.2
        exact Or.inr ⟨⟨by omega, h1.2⟩, h2⟩
    · intro x hx
      rw [hcard]
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxD
      · exact hkn
      · exact (Finset.mem_Icc.mp (Finset.mem_product.mp (hDU hxD)).1).1

/-- Theorem 3: for all $n \ge 1$ and $s \ge 2$,
$|\mathcal{C}^{(s-1)}_n| = K^{(s)}_{(s-1)(n-1)+1}$. -/
theorem card_coloredSchreierSet {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) :
    (coloredSchreierSet s n).card = delayedFib s ((s - 1) * (n - 1) + 1) := by
  have hmaps :
      ∀ C ∈ coloredSchreierSet s n, C.card ∈ Finset.Icc 1 ((n * (s - 1) + 1) / s) := by
    intro C hC
    have hCm := mem_coloredSchreierSet.mp hC
    have hk1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨(n, 0), hCm.2.1⟩
    have hkn : C.card ≤ n := hCm.2.2 (n, 0) hCm.2.1
    have hpos : 0 < ((coloredSchreierSet s n).filter (fun D => D.card = C.card)).card :=
      Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, rfl⟩⟩
    rw [card_coloredSchreierSet_filter_card hn hs hk1] at hpos
    have hle : C.card - 1 ≤ (n - C.card) * (s - 1) := by
      by_contra hgt
      have hz := Nat.choose_eq_zero_of_lt (not_le.mp hgt)
      omega
    have hmul : (n - C.card) * (s - 1) + C.card * (s - 1) = n * (s - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hkn]
    have hcs : C.card * s = C.card + C.card * (s - 1) := by
      have hs1 : s = 1 + (s - 1) := by omega
      conv_lhs => rw [hs1]
      ring
    refine Finset.mem_Icc.mpr ⟨hk1, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega : 0 < s)]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm :
      ∀ k ∈ Finset.Icc 1 ((n * (s - 1) + 1) / s),
        ((coloredSchreierSet s n).filter (fun C => C.card = k)).card =
          Nat.choose ((n - k) * (s - 1)) (k - 1) := by
    intro k hk
    exact card_coloredSchreierSet_filter_card hn hs (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_congr rfl hterm]
  have hbound : (n * (s - 1) + 1) / s = (s - 1) * (n - 1) / s + 1 := by
    have hnum : n * (s - 1) + 1 = (s - 1) * (n - 1) + s := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hs1 : s = (s - 1) + 1 := by omega
      calc
        n * (s - 1) + 1 = ((n - 1) + 1) * (s - 1) + 1 := by rw [← hn1]
        _ = (s - 1) * (n - 1) + ((s - 1) + 1) := by ring
        _ = (s - 1) * (n - 1) + s := by rw [← hs1]
    rw [hnum, Nat.add_div_right _ (by omega : 0 < s)]
  set N := (s - 1) * (n - 1) + 1 with hN_def
  have hreindex :
      ∑ k ∈ Finset.Icc 1 ((n * (s - 1) + 1) / s), Nat.choose ((n - k) * (s - 1)) (k - 1) =
        ∑ j ∈ Finset.Icc 0 ((N - 1) / s), Nat.choose (j + N - s * j - 1) j := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hN1 : N - 1 = (s - 1) * (n - 1) := by omega
      rw [hN1]
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_Icc.mp hk₁).1
      have h2 := (Finset.mem_Icc.mp hk₂).1
      omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hN1 : N - 1 = (s - 1) * (n - 1) := by omega
      rw [hN1] at hj'
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      set j := k - 1
      have hk_eq : k = j + 1 := by omega
      have hj_le : j ≤ (s - 1) * (n - 1) / s := by omega
      have hsj : s * j ≤ (s - 1) * (n - 1) := by
        have h := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mp hj_le
        rw [Nat.mul_comm] at h
        exact h
      have hjn : j ≤ n - 1 := by
        have h1 : (s - 1) * (n - 1) ≤ s * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
        exact Nat.le_of_mul_le_mul_left (le_trans hsj h1) (by omega : 0 < s)
      have hsub_mul : (n - k) * (s - 1) + j * (s - 1) = (s - 1) * (n - 1) := by
        have hnk : n - k + j = n - 1 := by omega
        rw [← Nat.add_mul, hnk, Nat.mul_comm]
      have hsj_split : s * j = j * (s - 1) + j := by
        have hs1 : s = (s - 1) + 1 := by omega
        conv_lhs => rw [hs1]
        ring
      have htop : (n - k) * (s - 1) = j + N - s * j - 1 := by omega
      rw [htop]
  rw [hreindex]
  have hid : ∀ m k, 1 ≤ k → s * k + 1 ≤ m → k ≤ id m := by
    intro m k _ hmk
    have : k ≤ s * k := Nat.le_mul_of_pos_left k (by omega)
    dsimp [id]
    omega
  rw [← card_schreierMultisetB_eq_sum hs hid (by omega : 1 ≤ N),
    card_schreierMultisetB hs hid (by omega : 1 ≤ N)]

/-- First ten values of the $4$-delayed Fibonacci sequence $K^{(4)}_n$
(Section 1, remark following Theorem 3): $1, 1, 1, 1, 2, 3, 4, 5, 7, 10$. -/
theorem delayedFib_four_initial_values :
    delayedFib 4 1 = 1 ∧ delayedFib 4 2 = 1 ∧ delayedFib 4 3 = 1 ∧ delayedFib 4 4 = 1 ∧
    delayedFib 4 5 = 2 ∧ delayedFib 4 6 = 3 ∧ delayedFib 4 7 = 4 ∧ delayedFib 4 8 = 5 ∧
    delayedFib 4 9 = 7 ∧ delayedFib 4 10 = 10 := by
  have h1 : delayedFib 4 1 = 1 := delayedFib_of_le (by omega) (by omega) (by omega)
  have h2 : delayedFib 4 2 = 1 := delayedFib_of_le (by omega) (by omega) (by omega)
  have h3 : delayedFib 4 3 = 1 := delayedFib_of_le (by omega) (by omega) (by omega)
  have h4 : delayedFib 4 4 = 1 := delayedFib_of_le (by omega) (by omega) (by omega)
  have h5rec : delayedFib 4 5 = delayedFib 4 4 + delayedFib 4 1 :=
    delayedFib_rec (by omega) (by omega)
  have h6rec : delayedFib 4 6 = delayedFib 4 5 + delayedFib 4 2 :=
    delayedFib_rec (by omega) (by omega)
  have h7rec : delayedFib 4 7 = delayedFib 4 6 + delayedFib 4 3 :=
    delayedFib_rec (by omega) (by omega)
  have h8rec : delayedFib 4 8 = delayedFib 4 7 + delayedFib 4 4 :=
    delayedFib_rec (by omega) (by omega)
  have h9rec : delayedFib 4 9 = delayedFib 4 8 + delayedFib 4 5 :=
    delayedFib_rec (by omega) (by omega)
  have h10rec : delayedFib 4 10 = delayedFib 4 9 + delayedFib 4 6 :=
    delayedFib_rec (by omega) (by omega)
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Concrete evaluations of Theorem 3 at $s = 4$ for $n = 1, 2, 3, 4$:
$|\mathcal{C}^{(3)}_1| = 1$, $|\mathcal{C}^{(3)}_2| = 1$, $|\mathcal{C}^{(3)}_3| = 4$, and
$|\mathcal{C}^{(3)}_4| = 10$. -/
theorem card_coloredSchreierSet_four_values :
    (coloredSchreierSet 4 1).card = 1 ∧ (coloredSchreierSet 4 2).card = 1 ∧
    (coloredSchreierSet 4 3).card = 4 ∧ (coloredSchreierSet 4 4).card = 10 := by
  have hvals := delayedFib_four_initial_values
  have h1 : (coloredSchreierSet 4 1).card = delayedFib 4 1 :=
    card_coloredSchreierSet (n := 1) (s := 4) (by omega) (by omega)
  have h2 : (coloredSchreierSet 4 2).card = delayedFib 4 4 :=
    card_coloredSchreierSet (n := 2) (s := 4) (by omega) (by omega)
  have h3 : (coloredSchreierSet 4 3).card = delayedFib 4 7 :=
    card_coloredSchreierSet (n := 3) (s := 4) (by omega) (by omega)
  have h4 : (coloredSchreierSet 4 4).card = delayedFib 4 10 :=
    card_coloredSchreierSet (n := 4) (s := 4) (by omega) (by omega)
  omega

end Papers.arxiv_2304_05409
