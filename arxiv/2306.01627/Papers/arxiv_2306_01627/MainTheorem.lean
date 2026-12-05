module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena V. Konstantinova, Artem Kravchuk,
   "Distinct eigenvalues of the Transposition graph", arXiv:2306.01627v1,
   https://arxiv.org/abs/2306.01627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01627.TranspositionGraph
import Papers.arxiv_2306_01627.TechnicalLemmas

/-!
# Distinct Eigenvalues of the Transposition Graph: Main Theorem and Covering Proof

This module completes the formalization of Elena V. Konstantinova and Artem Kravchuk,
*Distinct eigenvalues of the Transposition graph* (`main.tex`),
inside `namespace Papers.«arxiv-2306.01627»`, proving the interval covering argument of Section 2
(`\label{sec2}`), the KK22 initial-segment theorems (`\label{KK22}`), the Main Theorem
(`\label{segment_0_n2_theorem}`), counterexamples to the Section 2 / Table 1 even upper-subsegment
bound, and concrete joint non-vacuity witnesses on $T_{14}$, $T_{19}$, $T_{20}$, and $T_{22}$.

## Main declarations

- **Zero eigenvalue and KK22 initial-segment theorems**:
  `zero_mem_spectrumMultiset_transpositionGraph`,
  `kk22_theorem2_explicit`,
  `kk22_theorem2`,
  `mem_spectrumMultiset_transpositionGraph_of_abs_le_tenth`.
- **Section 2 interval decomposition and counterexamples**:
  `sec2_odd_covering`,
  `sec2_even_covering`,
  `even_upper_misprint_interval_empty`,
  `sec2_even_upper_segment_counterexample`.
- **Main spectrum theorems for $n \ge 19$**:
  `mem_spectrumMultiset_transpositionGraph_of_nonneg_le`,
  `segment_0_n2_theorem`,
  `mem_spectrumMultiset_transpositionGraph_iff_exists_int_of_abs_le`.
- **Joint intended-domain witnesses**:
  `transpositionGraph_19_segment_witness`,
  `transpositionGraph_20_segment_witness`,
  `transpositionGraph_22_segment_witness`,
  `transpositionGraph_14_kk22_witness`.

## Source correspondence

Anchored to `main.tex` and
`table.tex`:

- Abstract (`main.tex` line 80, $0 \in \mathrm{Spec}(T_n)$ for $n \ge 4$):
  `zero_mem_spectrumMultiset_transpositionGraph`.
- `\label{KK22}` (`\cite[Theorem~2]{KK22}`, `main.tex` lines 123--127):
  `kk22_theorem2_explicit`, `kk22_theorem2`,
  `mem_spectrumMultiset_transpositionGraph_of_abs_le_tenth`.
- `\label{sec2}` (`main.tex` lines 137--167) and `\label{main-table}` (`table.tex` line 24):
  `sec2_odd_covering`, `sec2_even_covering`,
  `mem_spectrumMultiset_transpositionGraph_of_nonneg_le`,
  `mem_spectrumMultiset_transpositionGraph_iff_exists_int_of_abs_le`,
  together with `even_upper_misprint_interval_empty` and
  `sec2_even_upper_segment_counterexample`.
- `\label{segment_0_n2_theorem}` (`main.tex` lines 131--133):
  `segment_0_n2_theorem`.

## Source Notes

- **Section 2 and Table 1 even upper subsegment (`main.tex:151`
  and `table.tex:24`)**: both tables print the second even
  subsegment as $[\frac{n+2}{2}, \frac{n-4}{2}]$, which is empty for every $n \in \mathbb{N}$
  (`even_upper_misprint_interval_empty`) and misses integers in $[0, \frac{n-4}{2}]$ such as
  $(n = 20, \lambda = 6)$ (`sec2_even_upper_segment_counterexample`). The sharp interval established
  by `even_n2` is $[\frac{n+2}{4}, \frac{n-4}{2}]$ (`sec2_even_covering`).
-/

@[expose] public section

namespace Papers.arxiv_2306_01627

open SimpleGraph

/-! ### 1. Zero Eigenvalue for $n \ge 4$ and the KK22 Initial Interval -/

section InitialIntervals

/-- For every $n \ge 4$, `0` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem zero_mem_spectrumMultiset_transpositionGraph {n : ℕ} (hn : 4 ≤ n) :
    (0 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact zero_mem_spectrumMultiset_transpositionGraph_of_even hn heven
  · exact zero_mem_spectrumMultiset_transpositionGraph_of_odd hodd

/-- Explicit initial-segment eigenvalue bound with threshold $n(k) = 10k + 4$: for every
`k : ℕ`, every $n \ge 10k + 4$, and every $m \le k$, `(m : ℝ)` belongs to the adjacency spectrum
of `SimpleGraph.transpositionGraph n`. -/
theorem kk22_theorem2_explicit (k : ℕ) {n : ℕ} (hn : 10 * k + 4 ≤ n) {m : ℕ} (hm : m ≤ k) :
    (m : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · obtain rfl : m = 0 := by omega
    simpa using zero_mem_spectrumMultiset_transpositionGraph (by omega)
  · have hn14 : 14 ≤ n := by omega
    simpa using (eigens_01 hn14).2
  · have hm2' : 2 ≤ m := by omega
    rcases Nat.even_or_odd n with heven | hodd
    · refine even_0_n_4_4 (by omega) heven hm2' ?_
      have h4m : 4 * m + 4 ≤ n := by omega
      have h4mR : (4 : ℝ) * (m : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h4m
      linarith
    · refine kk_22_l5 (by omega) hodd (by omega : 1 ≤ m) ?_
      have h4m : 4 * m + 3 ≤ n := by omega
      have h4mR : (4 : ℝ) * (m : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast h4m
      linarith

/-- For every integer $k \ge 0$, there exists $n(k)$ such that for all $n \ge n(k)$ and all
integers $m \in \{0, \dots, k\}$, `(m : ℝ)` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem kk22_theorem2 {k : ℤ} (hk : 0 ≤ k) :
    ∃ nk : ℕ, ∀ {n : ℕ}, nk ≤ n → ∀ {m : ℤ}, 0 ≤ m → m ≤ k →
      (m : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  refine ⟨10 * k.toNat + 4, fun {n} hn {m} hm0 hmk ↦ ?_⟩
  have hm_le : m.toNat ≤ k.toNat := by
    rw [← Int.ofNat_le, Int.toNat_of_nonneg hm0, Int.toNat_of_nonneg hk]
    exact hmk
  have hmem := kk22_theorem2_explicit k.toNat hn hm_le
  have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm0
  rwa [hm_cast] at hmem

/-- Every integer $m$ in the symmetric interval $[-\frac{n-4}{10}, \frac{n-4}{10}]$ belongs to
the adjacency spectrum of `SimpleGraph.transpositionGraph n`. -/
theorem mem_spectrumMultiset_transpositionGraph_of_abs_le_tenth {n : ℕ} {m : ℤ}
    (hm1 : -(((n : ℝ) - 4) / 10) ≤ (m : ℝ)) (hm2 : (m : ℝ) ≤ ((n : ℝ) - 4) / 10) :
    (m : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  have habs : ((m.natAbs : ℕ) : ℝ) ≤ ((n : ℝ) - 4) / 10 := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact abs_le.mpr ⟨hm1, hm2⟩
  have hn_bound : 10 * m.natAbs + 4 ≤ n := by
    have hr : (10 : ℝ) * (m.natAbs : ℝ) + 4 ≤ (n : ℝ) := by linarith
    exact_mod_cast hr
  have hmem := kk22_theorem2_explicit m.natAbs hn_bound le_rfl
  rcases Int.natAbs_eq m with hm | hm
  · exact (congrArg (fun x : ℤ ↦ ((x : ℝ) ∈ (transpositionGraph n).spectrumMultiset)) hm).mpr
      (by simpa using hmem)
  · have hneg := (neg_mem_spectrumMultiset_transpositionGraph_iff n (m.natAbs : ℝ)).mpr hmem
    exact (congrArg (fun x : ℤ ↦ ((x : ℝ) ∈ (transpositionGraph n).spectrumMultiset)) hm).mpr
      (by simpa using hneg)

end InitialIntervals

/-! ### 2. Section 2 Interval Decomposition and Counterexamples -/

section CoveringAndCounterexamples

private lemma floor_sub_three_div_four_add_one_eq_int {n : ℕ} {z : ℤ}
    (hlo : 4 * z - 1 ≤ (n : ℤ)) (hhi : (n : ℤ) ≤ 4 * z + 2) :
    ⌊((n : ℝ) - 3) / 4⌋ + 1 = z := by
  rw [← eq_sub_iff_add_eq, Int.floor_eq_iff]
  have hlo' : (4 : ℝ) * (z : ℝ) - 1 ≤ (n : ℝ) := by exact_mod_cast hlo
  have hhi' : (n : ℝ) ≤ (4 : ℝ) * (z : ℝ) + 2 := by exact_mod_cast hhi
  push_cast
  constructor <;> linarith

private lemma floor_sub_three_div_four_add_one_of_odd {n : ℕ} (hodd : Odd n) :
    (⌊((n : ℝ) - 3) / 4⌋ + 1 = (((n - 1) / 4 : ℕ) : ℤ) ∧ n % 4 = 1) ∨
      (⌊((n : ℝ) - 3) / 4⌋ + 1 = (((n + 1) / 4 : ℕ) : ℤ) ∧ n % 4 = 3) := by
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  rcases hmod with hmod | hmod
  · left
    exact ⟨floor_sub_three_div_four_add_one_eq_int (by omega) (by omega), hmod⟩
  · right
    exact ⟨floor_sub_three_div_four_add_one_eq_int (by omega) (by omega), hmod⟩

private lemma floor_sub_three_div_four_add_one_of_even {n : ℕ} (heven : Even n) :
    (⌊((n : ℝ) - 3) / 4⌋ + 1 = (((n / 4 : ℕ) : ℤ)) ∧ n % 4 = 0) ∨
      (⌊((n : ℝ) - 3) / 4⌋ + 1 = (((n - 2) / 4 : ℕ) : ℤ) ∧ n % 4 = 2) := by
  have hmod : n % 4 = 0 ∨ n % 4 = 2 := by
    obtain ⟨k, rfl⟩ := heven
    omega
  rcases hmod with hmod | hmod
  · left
    exact ⟨floor_sub_three_div_four_add_one_eq_int (by omega) (by omega), hmod⟩
  · right
    exact ⟨floor_sub_three_div_four_add_one_eq_int (by omega) (by omega), hmod⟩

/-- Odd-$n$ interval covering: for odd $n$, every natural number $m \le \frac{n - 4}{2}$ lies in
$\{0\}$, in $[1, \frac{n - 3}{4}]$, at $\lfloor \frac{n - 3}{4} \rfloor + 1$, or in
$[\frac{n + 3}{4}, \frac{n - 1}{2}]$. -/
theorem sec2_odd_covering {n : ℕ} (hodd : Odd n) {m : ℕ} (hm : (m : ℝ) ≤ ((n : ℝ) - 4) / 2) :
    m = 0 ∨ (1 ≤ m ∧ (m : ℝ) ≤ ((n : ℝ) - 3) / 4) ∨
      (m : ℤ) = ⌊((n : ℝ) - 3) / 4⌋ + 1 ∨
      (((n : ℝ) + 3) / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) - 1) / 2) := by
  have hmN : 2 * m + 4 ≤ n := by
    have hr : (2 : ℝ) * (m : ℝ) + 4 ≤ (n : ℝ) := by linarith
    exact_mod_cast hr
  rcases eq_or_ne m 0 with rfl | hm0
  · exact Or.inl rfl
  rcases floor_sub_three_div_four_add_one_of_odd hodd with ⟨hfl, hmod⟩ | ⟨hfl, hmod⟩
  · let q : ℕ := (n - 1) / 4
    have hnq : n = 4 * q + 1 := by omega
    rcases lt_trichotomy m q with hlt | heq | hgt
    · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      have h4m : 4 * m + 3 ≤ n := by omega
      have h4mR : (4 : ℝ) * (m : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast h4m
      linarith
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [hfl, heq]
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · have hlo : n + 3 ≤ 4 * m := by omega
        have hloR : (n : ℝ) + 3 ≤ (4 : ℝ) * (m : ℝ) := by exact_mod_cast hlo
        linarith
      · have hhi : 2 * m + 1 ≤ n := by omega
        have hhiR : (2 : ℝ) * (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hhi
        linarith
  · let q : ℕ := (n + 1) / 4
    have hnq : n = 4 * q - 1 := by omega
    rcases lt_trichotomy m q with hlt | heq | hgt
    · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      have h4m : 4 * m + 3 ≤ n := by omega
      have h4mR : (4 : ℝ) * (m : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast h4m
      linarith
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [hfl, heq]
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · have hlo : n + 3 ≤ 4 * m := by omega
        have hloR : (n : ℝ) + 3 ≤ (4 : ℝ) * (m : ℝ) := by exact_mod_cast hlo
        linarith
      · have hhi : 2 * m + 1 ≤ n := by omega
        have hhiR : (2 : ℝ) * (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hhi
        linarith

/-- Even-$n$ interval covering (with repaired lower bound $\frac{n + 2}{4}$): for even $n$,
every natural number $m \le \frac{n - 4}{2}$ lies in $\{0, 1\}$, in $[2, \frac{n - 4}{4}]$,
at $\lfloor \frac{n - 3}{4} \rfloor + 1$, or in $[\frac{n + 2}{4}, \frac{n - 4}{2}]$. -/
theorem sec2_even_covering {n : ℕ} (heven : Even n) {m : ℕ} (hm : (m : ℝ) ≤ ((n : ℝ) - 4) / 2) :
    m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ (m : ℝ) ≤ ((n : ℝ) - 4) / 4) ∨
      (m : ℤ) = ⌊((n : ℝ) - 3) / 4⌋ + 1 ∨
      (((n : ℝ) + 2) / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) - 4) / 2) := by
  have hmN : 2 * m + 4 ≤ n := by
    have hr : (2 : ℝ) * (m : ℝ) + 4 ≤ (n : ℝ) := by linarith
    exact_mod_cast hr
  rcases eq_or_ne m 0 with rfl | hm0
  · exact Or.inl rfl
  rcases eq_or_ne m 1 with rfl | hm1
  · exact Or.inr (Or.inl rfl)
  have hm2 : 2 ≤ m := by omega
  rcases floor_sub_three_div_four_add_one_of_even heven with ⟨hfl, hmod⟩ | ⟨hfl, hmod⟩
  · let q : ℕ := n / 4
    have hnq : n = 4 * q := by omega
    rcases lt_trichotomy m q with hlt | heq | hgt
    · refine Or.inr (Or.inr (Or.inl ⟨hm2, ?_⟩))
      have h4m : 4 * m + 4 ≤ n := by omega
      have h4mR : (4 : ℝ) * (m : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h4m
      linarith
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      rw [hfl, heq]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hm⟩)))
      have hlo : n + 2 ≤ 4 * m := by omega
      have hloR : (n : ℝ) + 2 ≤ (4 : ℝ) * (m : ℝ) := by exact_mod_cast hlo
      linarith
  · let q : ℕ := (n - 2) / 4
    have hnq : n = 4 * q + 2 := by omega
    rcases lt_trichotomy m q with hlt | heq | hgt
    · refine Or.inr (Or.inr (Or.inl ⟨hm2, ?_⟩))
      have h4m : 4 * m + 4 ≤ n := by omega
      have h4mR : (4 : ℝ) * (m : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h4m
      linarith
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      rw [hfl, heq]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hm⟩)))
      have hlo : n + 2 ≤ 4 * m := by omega
      have hloR : (n : ℝ) + 2 ≤ (4 : ℝ) * (m : ℝ) := by exact_mod_cast hlo
      linarith

/-- Interval emptiness disproof: the closed real interval $[\frac{n + 2}{2}, \frac{n - 4}{2}]$ is
empty for every $n \in \mathbb{N}$. -/
theorem even_upper_misprint_interval_empty (n : ℕ) (x : ℝ) :
    ¬ (((n : ℝ) + 2) / 2 ≤ x ∧ x ≤ ((n : ℝ) - 4) / 2) := by
  intro ⟨h1, h2⟩
  linarith

/-- Covering counterexample at $n = 20$ and $\lambda = 6 \in [0, \frac{20 - 4}{2}]$: $\lambda$
is missed by the interval union $\{0, 1, \lfloor \frac{n - 3}{4} \rfloor + 1\} \cup
[2, \frac{n - 4}{4}] \cup [\frac{n + 2}{2}, \frac{n - 4}{2}]$. -/
theorem sec2_even_upper_segment_counterexample :
    ∃ (n lam : ℕ), 19 ≤ n ∧ Even n ∧ (lam : ℝ) ≤ ((n : ℝ) - 4) / 2 ∧
      ¬ (lam = 0 ∨ lam = 1 ∨ (2 ≤ lam ∧ (lam : ℝ) ≤ ((n : ℝ) - 4) / 4) ∨
        (lam : ℤ) = ⌊((n : ℝ) - 3) / 4⌋ + 1 ∨
        (((n : ℝ) + 2) / 2 ≤ (lam : ℝ) ∧ (lam : ℝ) ≤ ((n : ℝ) - 4) / 2)) := by
  refine ⟨20, 6, by decide, by decide, by norm_num, ?_⟩
  rintro (h0 | h1 | ⟨_, h2⟩ | hfl | hmis)
  · omega
  · omega
  · norm_num at h2
  · have h5 : ⌊(((20 : ℕ) : ℝ) - 3) / 4⌋ + 1 = 5 :=
      floor_sub_three_div_four_add_one_eq_int (n := 20) (z := 5) (by decide) (by decide)
    rw [h5] at hfl
    omega
  · exact even_upper_misprint_interval_empty 20 6 hmis

end CoveringAndCounterexamples

/-! ### 3. Main Theorem: Spectrum Segment $[-\frac{n-4}{2}, \frac{n-4}{2}]$ for $n \ge 19$ -/

section MainTheorems

/-- Nonnegative half of the main theorem: for every $n \ge 19$ and every natural number $m$ with
$0 \le m \le \frac{n - 4}{2}$, `(m : ℝ)` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem mem_spectrumMultiset_transpositionGraph_of_nonneg_le {n : ℕ} (hn : 19 ≤ n) {m : ℕ}
    (hm : (m : ℝ) ≤ ((n : ℝ) - 4) / 2) :
    (m : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rcases Nat.even_or_odd n with heven | hodd
  · rcases sec2_even_covering heven hm with
      rfl | rfl | ⟨hm2, hquarter⟩ | hfl | ⟨hlo, hhi⟩
    · simpa using (eigens_01 (by omega : 14 ≤ n)).1
    · simpa using (eigens_01 (by omega : 14 ≤ n)).2
    · exact even_0_n_4_4 (by omega) heven hm2 hquarter
    · have hm_eq : (m : ℝ) = ((⌊((n : ℝ) - 3) / 4⌋ + 1 : ℤ) : ℝ) := by
        exact_mod_cast hfl
      rw [hm_eq]
      exact floor_sub_three_div_four_add_one_mem_spectrumMultiset hn
    · exact even_n2 (by omega) heven hlo hhi
  · rcases sec2_odd_covering hodd hm with rfl | ⟨hm1, hquarter⟩ | hfl | ⟨hlo, hhi⟩
    · simpa using (eigens_01 (by omega : 14 ≤ n)).1
    · exact kk_22_l5 (by omega) hodd hm1 hquarter
    · have hm_eq : (m : ℝ) = ((⌊((n : ℝ) - 3) / 4⌋ + 1 : ℤ) : ℝ) := by
        exact_mod_cast hfl
      rw [hm_eq]
      exact floor_sub_three_div_four_add_one_mem_spectrumMultiset hn
    · exact odd_n2 (by omega) hodd hlo hhi

/-- **Main Theorem**: for every $n \ge 19$, every integer $m$ in the closed segment
$[-\frac{n - 4}{2}, \frac{n - 4}{2}]$ lies in the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
theorem segment_0_n2_theorem {n : ℕ} (hn : 19 ≤ n) {m : ℤ}
    (hm1 : -(((n : ℝ) - 4) / 2) ≤ (m : ℝ)) (hm2 : (m : ℝ) ≤ ((n : ℝ) - 4) / 2) :
    (m : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  have hnat : ((m.natAbs : ℕ) : ℝ) ≤ ((n : ℝ) - 4) / 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact abs_le.mpr ⟨hm1, hm2⟩
  have hmem := mem_spectrumMultiset_transpositionGraph_of_nonneg_le hn hnat
  rcases Int.natAbs_eq m with hm | hm
  · exact (congrArg (fun x : ℤ ↦ ((x : ℝ) ∈ (transpositionGraph n).spectrumMultiset)) hm).mpr
      (by simpa using hmem)
  · have hneg := (neg_mem_spectrumMultiset_transpositionGraph_iff n (m.natAbs : ℝ)).mpr hmem
    exact (congrArg (fun x : ℤ ↦ ((x : ℝ) ∈ (transpositionGraph n).spectrumMultiset)) hm).mpr
      (by simpa using hneg)

/-- Exact real-number characterization inside the segment $[-\frac{n - 4}{2}, \frac{n - 4}{2}]$:
for $n \ge 19$, a real number $\theta \in [-\frac{n - 4}{2}, \frac{n - 4}{2}]$ lies in the
adjacency spectrum of `SimpleGraph.transpositionGraph n` if and only if $\theta$ is an integer.
-/
theorem mem_spectrumMultiset_transpositionGraph_iff_exists_int_of_abs_le {n : ℕ} (hn : 19 ≤ n)
    {θ : ℝ} (h1 : -(((n : ℝ) - 4) / 2) ≤ θ) (h2 : θ ≤ ((n : ℝ) - 4) / 2) :
    θ ∈ (transpositionGraph n).spectrumMultiset ↔ ∃ m : ℤ, (m : ℝ) = θ := by
  constructor
  · exact exists_int_eq_of_mem_spectrumMultiset_transpositionGraph n
  · rintro ⟨m, rfl⟩
    exact segment_0_n2_theorem hn h1 h2

end MainTheorems

/-! ### 4. Joint Intended-Domain Witnesses -/

section Witnesses

/-- Concrete joint intended-domain witness on $T_{19}$ ($n = 19 \equiv 3 \pmod{4}$, non-abelian
symmetric group $\mathfrak{S}_{19}$): $T_{19}$ is connected, bipartite, and
$\binom{19}{2}$-regular, and $-7, -5, 0, 5, 7 \in \mathrm{Spec}(T_{19})$, covering the boundary
endpoints $\pm 7$ and the $\lfloor (19 - 3)/4 \rfloor + 1 = 5$ residue class. -/
theorem transpositionGraph_19_segment_witness :
    (transpositionGraph 19).Connected ∧
      (transpositionGraph 19).IsBipartite ∧
      (transpositionGraph 19).IsRegularOfDegree (Nat.choose 19 2) ∧
      ((-7 : ℤ) : ℝ) ∈ (transpositionGraph 19).spectrumMultiset ∧
      ((-5 : ℤ) : ℝ) ∈ (transpositionGraph 19).spectrumMultiset ∧
      ((0 : ℤ) : ℝ) ∈ (transpositionGraph 19).spectrumMultiset ∧
      ((5 : ℤ) : ℝ) ∈ (transpositionGraph 19).spectrumMultiset ∧
      ((7 : ℤ) : ℝ) ∈ (transpositionGraph 19).spectrumMultiset :=
  ⟨connected_transpositionGraph 19,
    colorable_two_transpositionGraph 19,
    isRegularOfDegree_transpositionGraph 19,
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num),
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num),
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num),
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num),
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num)⟩

/-- Concrete joint intended-domain witness on $T_{20}$ ($n = 20 \equiv 0 \pmod{4}$): $T_{20}$ is
$\binom{20}{2}$-regular and $-8, 5, 6, 8 \in \mathrm{Spec}(T_{20})$, witnessing both the
repaired upper-subsegment eigenvalue $\lambda = 6$ and the segment endpoints
$\pm 8 = \pm \frac{20 - 4}{2}$. -/
theorem transpositionGraph_20_segment_witness :
    (transpositionGraph 20).IsRegularOfDegree (Nat.choose 20 2) ∧
      ((-8 : ℤ) : ℝ) ∈ (transpositionGraph 20).spectrumMultiset ∧
      ((5 : ℤ) : ℝ) ∈ (transpositionGraph 20).spectrumMultiset ∧
      ((6 : ℤ) : ℝ) ∈ (transpositionGraph 20).spectrumMultiset ∧
      ((8 : ℤ) : ℝ) ∈ (transpositionGraph 20).spectrumMultiset :=
  ⟨isRegularOfDegree_transpositionGraph 20,
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num),
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num),
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num),
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num)⟩

/-- Concrete joint intended-domain witness on $T_{22}$ ($n = 22 \equiv 2 \pmod{4}$, threshold of
the $2 \pmod{4}$ residue lemma): $-9, 5, 9 \in \mathrm{Spec}(T_{22})$. -/
theorem transpositionGraph_22_segment_witness :
    ((-9 : ℤ) : ℝ) ∈ (transpositionGraph 22).spectrumMultiset ∧
      ((5 : ℤ) : ℝ) ∈ (transpositionGraph 22).spectrumMultiset ∧
      ((9 : ℤ) : ℝ) ∈ (transpositionGraph 22).spectrumMultiset :=
  ⟨segment_0_n2_theorem (by decide) (by norm_num) (by norm_num),
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num),
    segment_0_n2_theorem (by decide) (by norm_num) (by norm_num)⟩

/-- Concrete witness for the linear tenth-interval bound at $k = 1$ ($n = 14 = 10 \cdot 1 + 4$):
$-1, 0, 1 \in \mathrm{Spec}(T_{14})$. -/
theorem transpositionGraph_14_kk22_witness :
    ((-1 : ℤ) : ℝ) ∈ (transpositionGraph 14).spectrumMultiset ∧
      ((0 : ℤ) : ℝ) ∈ (transpositionGraph 14).spectrumMultiset ∧
      ((1 : ℤ) : ℝ) ∈ (transpositionGraph 14).spectrumMultiset :=
  ⟨mem_spectrumMultiset_transpositionGraph_of_abs_le_tenth (by norm_num) (by norm_num),
    mem_spectrumMultiset_transpositionGraph_of_abs_le_tenth (by norm_num) (by norm_num),
    mem_spectrumMultiset_transpositionGraph_of_abs_le_tenth (by norm_num) (by norm_num)⟩

end Witnesses

end Papers.arxiv_2306_01627
