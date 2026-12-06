module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmet Daşdemir and Ahmet Emin, "Fibonacci or Lucas numbers that are products of two Lucas numbers
or two Fibonacci numbers", arXiv:2312.02577 (v1), https://arxiv.org/abs/2312.02577. Original paper
copyright (c) 2023 Ahmet Daşdemir and Ahmet Emin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_02577.LucasNumber

/-!
# Complete Solutions to $F_k = L_m L_n$ and $L_k = F_m F_n$, Common Terms, and Squares

This module formalizes Section 3 (`Main Results`) of Ahmet Daşdemir and Ahmet Emin,
*Fibonacci or Lucas numbers that are products of two Lucas numbers or two Fibonacci numbers*
(`arXiv:2312.02577v1`), under standard Lean axioms.

Using the consecutive Fibonacci--Lucas sandwich inequalities from
`Papers.arxiv_2312_02577.LucasNumber`, we establish exhaustive classifications of all
solutions to the Diophantine equations $F_k = L_m L_n$ and $L_k = F_m F_n$ across ordered positive
indices ($1 \le k$, $1 \le m \le n$), unordered nonzero indices ($k, m, n \neq 0$), and arbitrary
natural-number indices ($0 \le m \le n$), together with the a priori solution-range bounds,
common-term characterizations for $\{F_n\}$ and $\{L_n\}$, and specializations to Lucas-square
Fibonacci numbers ($F_k = L_n^2$) and Fibonacci-square Lucas numbers ($L_k = F_n^2$).

## Main declarations

- **Complete classifications of $F_k = L_m L_n$ and $L_k = F_m F_n$**:
  - `Papers.arxiv_2312_02577.fib_eq_lucas_mul_lucas_ordered_iff`: ordered positive-integer
    classification of $F_k = L_m L_n$ ($1 \le k$, $1 \le m \le n$).
  - `Papers.arxiv_2312_02577.lucas_eq_fib_mul_fib_ordered_iff`: ordered positive-integer
    classification of $L_k = F_m F_n$ ($1 \le k$, $1 \le m \le n$).
  - `Papers.arxiv_2312_02577.fib_four_eq_lucas_two_mul_lucas_one`,
    `Papers.arxiv_2312_02577.lucas_one_eq_fib_two_mul_fib_one`: unordered nonzero symmetry
    witnesses $(4, 2, 1)$ and $(1, 2, 1)$.
  - `Papers.arxiv_2312_02577.fib_eq_lucas_mul_lucas_ne_zero_iff`,
    `Papers.arxiv_2312_02577.lucas_eq_fib_mul_fib_ne_zero_iff`: complete unordered nonzero
    natural-number classifications ($k \neq 0$, $m \neq 0$, $n \neq 0$).
  - `Papers.arxiv_2312_02577.fib_eq_lucas_mul_lucas_nat_iff`,
    `Papers.arxiv_2312_02577.lucas_eq_fib_mul_fib_nat_iff`: full ordered classifications on
    $\mathbb{N}$ ($m \le n$, including index $0$).
- **Finite search-range reduction and logarithmic ratio evaluation**:
  - `Papers.arxiv_2312_02577.bounds_of_fib_eq_lucas_mul_lucas_or_lucas_eq_fib_mul_fib`: every
    ordered positive-integer solution to $F_k = L_m L_n$ or $L_k = F_m F_n$ satisfies $k < 4n$,
    $1 \le m \le n$, and $n < 2.25 \times 10^{27}$.
  - `Papers.arxiv_2312_02577.not_forall_fib_lucas_eq_on_lemma4_range`: explicit witnesses
    $(1, 1, 2)$ and $(1, 1, 3)$ refuting the literal universal-quantifier phrasing on that box.
  - `Papers.arxiv_2312_02577.pos_and_log_abs_goldenConj_ne_zero`,
    `Papers.arxiv_2312_02577.log_goldenRatio_div_log_abs_goldenConj_eq_neg_one`,
    `Papers.arxiv_2312_02577.not_irrational_log_goldenRatio_div_log_abs_goldenConj`: proof
    that $\tau = \log \alpha / \log |\beta| = -1$ is rational.
- **Common Fibonacci--Lucas terms and square specializations**:
  - `Papers.arxiv_2312_02577.fib_eq_lucas_pos_iff`,
    `Papers.arxiv_2312_02577.common_pos_index_fib_lucas_iff`,
    `Papers.arxiv_2312_02577.exists_common_fib_lucas_term_two`,
    `Papers.arxiv_2312_02577.fib_eq_lucas_iff`,
    `Papers.arxiv_2312_02577.range_fib_inter_range_lucas`: positive-index and full
    zero-indexed intersections of the Fibonacci and Lucas sequences.
  - `Papers.arxiv_2312_02577.fib_eq_lucas_sq_iff`,
    `Papers.arxiv_2312_02577.exists_fib_eq_lucas_sq_val_iff`,
    `Papers.arxiv_2312_02577.fib_one_eq_lucas_one_sq`,
    `Papers.arxiv_2312_02577.fib_two_eq_lucas_one_sq`: Lucas-square Fibonacci numbers.
  - `Papers.arxiv_2312_02577.lucas_eq_fib_sq_iff`,
    `Papers.arxiv_2312_02577.exists_lucas_eq_fib_sq_val_iff`,
    `Papers.arxiv_2312_02577.lucas_one_eq_fib_one_sq`,
    `Papers.arxiv_2312_02577.lucas_one_eq_fib_two_sq`,
    `Papers.arxiv_2312_02577.lucas_three_eq_fib_three_sq`: Fibonacci-square Lucas numbers.

## Source correspondence

- Section 1 (`\label{Int}`, Equations `\label{I2}`, lines 68--81) and Section 3
  (`\label{Mai}`, Theorem 2 `\label{T1}`, Equations `\label{M1}`, lines 180--193):
  `fib_eq_lucas_mul_lucas_ordered_iff`, `lucas_eq_fib_mul_fib_ordered_iff`,
  `fib_four_eq_lucas_two_mul_lucas_one`, `lucas_one_eq_fib_two_mul_fib_one`,
  `fib_eq_lucas_mul_lucas_ne_zero_iff`, `lucas_eq_fib_mul_fib_ne_zero_iff`,
  `fib_eq_lucas_mul_lucas_nat_iff`, `lucas_eq_fib_mul_fib_nat_iff`.
- Section 3, Lemma 4 (`\label{T2}`, lines 268--270):
  `not_forall_fib_lucas_eq_on_lemma4_range`,
  `bounds_of_fib_eq_lucas_mul_lucas_or_lucas_eq_fib_mul_fib`.
- Section 3, proof of Theorem 2 (`\label{Mai}`, lines 290--298 and 314--322):
  `pos_and_log_abs_goldenConj_ne_zero`,
  `log_goldenRatio_div_log_abs_goldenConj_eq_neg_one`,
  `not_irrational_log_goldenRatio_div_log_abs_goldenConj`.
- Section 3, Corollary 1 (`\label{T3}`, lines 338--343):
  `exists_common_fib_lucas_term_two`, `fib_eq_lucas_pos_iff`,
  `common_pos_index_fib_lucas_iff`, `fib_eq_lucas_iff`, `range_fib_inter_range_lucas`.
- Section 3, Corollary 2 (`\label{T4}`, lines 347--352):
  `fib_eq_lucas_sq_iff`, `exists_fib_eq_lucas_sq_val_iff`,
  `fib_one_eq_lucas_one_sq`, `fib_two_eq_lucas_one_sq`.
- Section 3, Corollary 3 (`\label{T5}`, lines 356--361):
  `lucas_eq_fib_sq_iff`, `exists_lucas_eq_fib_sq_val_iff`,
  `lucas_one_eq_fib_one_sq`, `lucas_one_eq_fib_two_sq`, `lucas_three_eq_fib_three_sq`.

## Formalization Notes

Four statement or proof-step discrepancies in Section 3 of `arXiv:2312.02577v1` are recorded with
compiling witnesses alongside their repaired statements (see `README.md#formalization-notes`):

1. **Theorem 2 (`\label{T1}`, lines 180--193)**: Section 1 (line 76) restricts to $1 \le m \le n$
   by multiplicative symmetry, whereas Theorem 2 states "Let $k$, $m$, and $n$ be a non-zero
   integer" without repeating $m \le n$, omitting the swapped triples $(4, 2, 1), (8, 4, 2)$ for
   $F_k = L_m L_n$ and $(1, 2, 1), (2, 4, 1), (2, 4, 2)$ for $L_k = F_m F_n$
   (`fib_four_eq_lucas_two_mul_lucas_one`, `lucas_one_eq_fib_two_mul_fib_one`). Both the ordered
   ($1 \le m \le n$) and full unordered ($k, m, n \neq 0$) classifications are formalized.
2. **Lemma 4 (`\label{T2}`, lines 268--270)**: The English phrasing states that both equations
   "are satisfied for all the ordered triples of $(k, m, n)$ over the ranges $k < 4n$,
   $1 \le m \le n$, and $n < 2.25 \times 10^{27}$", inverting the intended implication that every
   ordered positive-integer solution lies within those bounds
   (`not_forall_fib_lucas_eq_on_lemma4_range`,
   `bounds_of_fib_eq_lucas_mul_lucas_or_lucas_eq_fib_mul_fib`).
3. **Proof of Theorem 2 (`\label{Mai}`, lines 290--298 and 314--322)**: The reduction step sets
   $\tau = \log \alpha / \log |\beta|$ and invokes the continued-fraction reduction lemma for
   irrational $\tau$, whereas $|\beta| = \alpha^{-1}$ implies $\tau = -1 \in \mathbb{Z}$
   (`log_goldenRatio_div_log_abs_goldenConj_eq_neg_one`,
   `not_irrational_log_goldenRatio_div_log_abs_goldenConj`). In this formalization, Theorem 2 is
   proved directly via consecutive Fibonacci--Lucas sandwich inequalities.
4. **Corollary 1 (`\label{T3}`, lines 338--343)**: Section 1 (line 56) defines the sequences
   $\{F_n\}_{n \ge 0}$ and $\{L_n\}_{n \ge 0}$ starting at index $0$, where $L_0 = 2 = F_3$ gives
   the common term $2$ (`exists_common_fib_lucas_term_two`), omitted because the corollary proof
   specializes $F_k = L_m L_n$ at $m = 1$ with positive indices $k, n \ge 1$. Both the
   positive-index intersection $\{1, 3\}$ (`common_pos_index_fib_lucas_iff`) and the full
   zero-indexed range intersection $\{1, 2, 3\}$ (`range_fib_inter_range_lucas`) are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2312_02577

/-! ### Private arithmetic and monotonicity helpers -/

private lemma lucas_three_eq : lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, lucas_add_two, lucas_one, lucas_two]

private lemma lucas_four_eq : lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, lucas_add_two, lucas_two, lucas_three_eq]

private lemma not_fib_lt_and_lt_fib_succ {j k : ℕ} (h1 : Nat.fib j < Nat.fib k)
    (h2 : Nat.fib k < Nat.fib (j + 1)) : False := by
  rcases le_or_gt k j with hkj | hjk
  · exact absurd (Nat.fib_mono hkj) (not_le_of_gt h1)
  · exact absurd (Nat.fib_mono hjk) (not_le_of_gt h2)

private lemma not_lucas_lt_and_lt_lucas_succ {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h1 : lucas j < lucas k) (h2 : lucas k < lucas (j + 1)) : False := by
  rcases le_or_gt k j with hkj | hjk
  · exact absurd (lucas_le_lucas hk hkj) (not_le_of_gt h1)
  · exact absurd (lucas_le_lucas (by omega) hjk) (not_le_of_gt h2)

private lemma fib_eq_one_iff {k : ℕ} : Nat.fib k = 1 ↔ k = 1 ∨ k = 2 := by
  constructor
  · intro hk
    rcases lt_or_ge k 3 with hk3 | hk3
    · interval_cases k <;> norm_num at hk <;> omega
    · have hge : Nat.fib 3 ≤ Nat.fib k := Nat.fib_mono hk3
      norm_num at hge
      omega
  · rintro (rfl | rfl) <;> rfl

private lemma fib_eq_two_iff {k : ℕ} : Nat.fib k = 2 ↔ k = 3 := by
  constructor
  · intro hk
    rcases lt_or_ge k 4 with hk4 | hk4
    · interval_cases k <;> norm_num at hk; rfl
    · have hge : Nat.fib 4 ≤ Nat.fib k := Nat.fib_mono hk4
      norm_num at hge
      omega
  · rintro rfl; rfl

private lemma fib_eq_three_iff {k : ℕ} : Nat.fib k = 3 ↔ k = 4 := by
  constructor
  · intro hk
    rcases lt_or_ge k 5 with hk5 | hk5
    · interval_cases k <;> norm_num at hk; rfl
    · have hge : Nat.fib 5 ≤ Nat.fib k := Nat.fib_mono hk5
      norm_num at hge
      omega
  · rintro rfl; rfl

private lemma fib_eq_eight_iff {k : ℕ} : Nat.fib k = 8 ↔ k = 6 := by
  constructor
  · intro hk
    rcases lt_or_ge k 7 with hk7 | hk7
    · interval_cases k <;> norm_num at hk; rfl
    · have hge : Nat.fib 7 ≤ Nat.fib k := Nat.fib_mono hk7
      norm_num at hge
      omega
  · rintro rfl; rfl

private lemma fib_eq_twenty_one_iff {k : ℕ} : Nat.fib k = 21 ↔ k = 8 := by
  constructor
  · intro hk
    rcases lt_or_ge k 9 with hk9 | hk9
    · interval_cases k <;> norm_num at hk; rfl
    · have hge : Nat.fib 9 ≤ Nat.fib k := Nat.fib_mono hk9
      norm_num at hge
      omega
  · rintro rfl; rfl

private lemma fib_add_three_lt_two_mul_lucas_lt_fib_add_four {n : ℕ} (hn : 4 ≤ n) :
    Nat.fib (n + 3) < 2 * lucas n ∧ 2 * lucas n < Nat.fib (n + 4) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hL : lucas (j + 4) = Nat.fib (j + 3) + Nat.fib (j + 5) := by
    simpa using lucas_succ_eq_fib_add_fib (j + 3)
  have hf3 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
  have hf4 : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
  have hf5 : Nat.fib (j + 5) = Nat.fib (j + 3) + Nat.fib (j + 4) := Nat.fib_add_two
  have hf6 : Nat.fib (j + 6) = Nat.fib (j + 4) + Nat.fib (j + 5) := Nat.fib_add_two
  have hf7 : Nat.fib (j + 7) = Nat.fib (j + 5) + Nat.fib (j + 6) := Nat.fib_add_two
  have hf8 : Nat.fib (j + 8) = Nat.fib (j + 6) + Nat.fib (j + 7) := Nat.fib_add_two
  have hpos1 : 0 < Nat.fib (j + 1) := Nat.fib_pos.mpr (by omega)
  have hpos2 : 0 < Nat.fib (j + 2) := Nat.fib_pos.mpr (by omega)
  rw [show j + 4 + 3 = j + 7 by omega, show j + 4 + 4 = j + 8 by omega]
  omega

/-! ### Complete Classifications for $F_k = L_m L_n$ and $L_k = F_m F_n$ -/

/-- For positive integers `k`, `m`, and `n` with `1 ≤ k` and `1 ≤ m ≤ n`, the Diophantine equation
`F_k = L_m * L_n` holds if and only if `(k, m, n)` belongs to
`{(1, 1, 1), (2, 1, 1), (4, 1, 2), (8, 2, 4)}`. -/
theorem fib_eq_lucas_mul_lucas_ordered_iff {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Nat.fib k = lucas m * lucas n ↔
      (k, m, n) ∈ ({(1, 1, 1), (2, 1, 1), (4, 1, 2), (8, 2, 4)} : Set (ℕ × ℕ × ℕ)) := by
  constructor
  · intro h
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [lucas_one, one_mul] at h
      rcases lt_or_ge n 3 with hn3 | hn3
      · interval_cases n
        · rw [lucas_one] at h
          rcases lt_or_ge k 3 with hk3 | hk3
          · interval_cases k <;> simp
          · have hge : Nat.fib 3 ≤ Nat.fib k := Nat.fib_mono hk3
            norm_num at hge
            omega
        · rw [lucas_two, fib_eq_three_iff] at h
          subst h
          simp
      · exfalso
        have hlow : Nat.fib (n + 1) < Nat.fib k := by
          rw [h]
          exact fib_succ_lt_lucas (by omega)
        have hhigh : Nat.fib k < Nat.fib (n + 2) := by
          rw [h]
          exact lucas_lt_fib_add_two hn3
        exact not_fib_lt_and_lt_fib_succ hlow hhigh
    · by_cases h22 : m = 2 ∧ n = 2
      · rcases h22 with ⟨rfl, rfl⟩
        obtain ⟨h1, h2⟩ := fib_six_lt_lucas_two_sq_lt_fib_seven
        rw [← h] at h1 h2
        exact False.elim (not_fib_lt_and_lt_fib_succ h1 h2)
      · by_cases h24 : m = 2 ∧ n = 4
        · rcases h24 with ⟨rfl, rfl⟩
          rw [(lucas_two_mul_lucas_four_eq_fib_eight).1,
            (lucas_two_mul_lucas_four_eq_fib_eight).2, fib_eq_twenty_one_iff] at h
          subst h
          simp
        · exfalso
          have hlow : Nat.fib (m + n + 1) < Nat.fib k := by
            rw [h]
            exact fib_add_succ_lt_lucas_mul_lucas hm2 hmn
          have hhigh : Nat.fib k < Nat.fib (m + n + 2) := by
            rw [h]
            exact lucas_mul_lucas_lt_fib_add_two hm2 hmn h22 h24
          exact not_fib_lt_and_lt_fib_succ hlow hhigh
  · rintro (h | h | h | h) <;>
      rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
      rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
      norm_num [lucas_one, lucas_two, lucas_four_eq]

/-- For positive integers `k`, `m`, and `n` with `1 ≤ k` and `1 ≤ m ≤ n`, the Diophantine equation
`L_k = F_m * F_n` holds if and only if `(k, m, n)` belongs to
`{(1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 1, 4), (2, 2, 4), (3, 3, 3)}`. -/
theorem lucas_eq_fib_mul_fib_ordered_iff {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n) :
    lucas k = Nat.fib m * Nat.fib n ↔
      (k, m, n) ∈
        ({(1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 1, 4), (2, 2, 4), (3, 3, 3)} :
          Set (ℕ × ℕ × ℕ)) := by
  constructor
  · intro h
    rcases lt_or_ge m 3 with hm3 | hm3
    · have hfm : Nat.fib m = 1 := by interval_cases m <;> rfl
      rw [hfm, one_mul] at h
      rcases lt_or_ge k 3 with hk3 | hk3
      · interval_cases k
        · rw [lucas_one] at h
          rcases fib_eq_one_iff.mp h.symm with rfl | rfl
          · have hm1 : m = 1 := by omega
            subst hm1
            simp
          · interval_cases m <;> simp
        · rw [lucas_two] at h
          have hn4 : n = 4 := fib_eq_three_iff.mp h.symm
          subst hn4
          interval_cases m <;> simp
      · exfalso
        have hlow : Nat.fib (k + 1) < Nat.fib n := by
          rw [← h]
          exact fib_succ_lt_lucas (by omega)
        have hhigh : Nat.fib n < Nat.fib (k + 2) := by
          rw [← h]
          exact lucas_lt_fib_add_two hk3
        exact not_fib_lt_and_lt_fib_succ hlow hhigh
    · by_cases h33 : m = 3 ∧ n = 3
      · rcases h33 with ⟨rfl, rfl⟩
        rw [(fib_three_mul_fib_three_eq_lucas_three).1] at h
        have hk3 : k = 3 := lucas_injective h
        subst hk3
        simp
      · exfalso
        have hlow : lucas (m + n - 4) < lucas k := by
          rw [h]
          exact lucas_add_sub_four_lt_fib_mul_fib hm3 hmn h33
        have hhigh : lucas k < lucas (m + n - 4 + 1) := by
          rw [show m + n - 4 + 1 = m + n - 3 by omega, h]
          exact fib_mul_fib_lt_lucas_add_sub_three hm3 hmn h33
        exact not_lucas_lt_and_lt_lucas_succ (by omega) hk hlow hhigh
  · rintro (h | h | h | h | h | h) <;>
      rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
      rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
      norm_num [lucas_one, lucas_two, lucas_three_eq]

/-- The nonzero triple `(k, m, n) = (4, 2, 1)` satisfies `F_4 = L_2 * L_1 = 3` while lying outside
the ordered solution list `{(1, 1, 1), (2, 1, 1), (4, 1, 2), (8, 2, 4)}`. -/
theorem fib_four_eq_lucas_two_mul_lucas_one :
    (4 : ℕ) ≠ 0 ∧ (2 : ℕ) ≠ 0 ∧ (1 : ℕ) ≠ 0 ∧
      Nat.fib 4 = lucas 2 * lucas 1 ∧
      (4, 2, 1) ∉ ({(1, 1, 1), (2, 1, 1), (4, 1, 2), (8, 2, 4)} : Set (ℕ × ℕ × ℕ)) := by
  norm_num [lucas_one, lucas_two]

/-- The nonzero triple `(k, m, n) = (1, 2, 1)` satisfies `L_1 = F_2 * F_1 = 1` while lying outside
the ordered solution list `{(1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 1, 4), (2, 2, 4), (3, 3, 3)}`. -/
theorem lucas_one_eq_fib_two_mul_fib_one :
    (1 : ℕ) ≠ 0 ∧ (2 : ℕ) ≠ 0 ∧ (1 : ℕ) ≠ 0 ∧
      lucas 1 = Nat.fib 2 * Nat.fib 1 ∧
      (1, 2, 1) ∉
        ({(1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 1, 4), (2, 2, 4), (3, 3, 3)} :
          Set (ℕ × ℕ × ℕ)) := by
  norm_num [lucas_one]

/-- For arbitrary nonzero natural numbers `k`, `m`, and `n` (without assuming `m ≤ n`), the
equation `F_k = L_m * L_n` holds if and only if `(k, m, n)` belongs to
`{(1, 1, 1), (2, 1, 1), (4, 1, 2), (4, 2, 1), (8, 2, 4), (8, 4, 2)}`. -/
theorem fib_eq_lucas_mul_lucas_ne_zero_iff {k m n : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    Nat.fib k = lucas m * lucas n ↔
      (k, m, n) ∈
        ({(1, 1, 1), (2, 1, 1), (4, 1, 2), (4, 2, 1), (8, 2, 4), (8, 4, 2)} :
          Set (ℕ × ℕ × ℕ)) := by
  rcases le_total m n with hmn | hnm
  · rw [fib_eq_lucas_mul_lucas_ordered_iff (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hm) hmn]
    constructor
    · rintro (h | h | h | h) <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
        simp
    · rintro (h | h | h | h | h | h) <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
        first | decide | omega
  · rw [mul_comm,
      fib_eq_lucas_mul_lucas_ordered_iff (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hn) hnm]
    constructor
    · rintro (h | h | h | h) <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
        simp
    · rintro (h | h | h | h | h | h) <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
        first | decide | omega

/-- For arbitrary nonzero natural numbers `k`, `m`, and `n` (without assuming `m ≤ n`), the
equation `L_k = F_m * F_n` holds if and only if `(k, m, n)` belongs to
`{(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2), (2, 1, 4), (2, 4, 1), (2, 2, 4), (2, 4, 2),
(3, 3, 3)}`. -/
theorem lucas_eq_fib_mul_fib_ne_zero_iff {k m n : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    lucas k = Nat.fib m * Nat.fib n ↔
      (k, m, n) ∈
        ({(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2), (2, 1, 4), (2, 4, 1), (2, 2, 4),
          (2, 4, 2), (3, 3, 3)} : Set (ℕ × ℕ × ℕ)) := by
  rcases le_total m n with hmn | hnm
  · rw [lucas_eq_fib_mul_fib_ordered_iff (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hm) hmn]
    constructor
    · rintro (h | h | h | h | h | h) <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
        simp
    · rintro (h | h | h | h | h | h | h | h | h) <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
        first | decide | omega
  · rw [mul_comm,
      lucas_eq_fib_mul_fib_ordered_iff (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hn) hnm]
    constructor
    · rintro (h | h | h | h | h | h) <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
        simp
    · rintro (h | h | h | h | h | h | h | h | h) <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
        first | decide | omega

/-- Over all natural numbers `k`, `m`, and `n` (including index `0`) with `m ≤ n`, the equation
`F_k = L_m * L_n` holds if and only if `(k, m, n)` belongs to
`{(1, 1, 1), (2, 1, 1), (3, 0, 1), (4, 1, 2), (6, 0, 3), (8, 2, 4)}`. -/
theorem fib_eq_lucas_mul_lucas_nat_iff {k m n : ℕ} (hmn : m ≤ n) :
    Nat.fib k = lucas m * lucas n ↔
      (k, m, n) ∈
        ({(1, 1, 1), (2, 1, 1), (3, 0, 1), (4, 1, 2), (6, 0, 3), (8, 2, 4)} :
          Set (ℕ × ℕ × ℕ)) := by
  constructor
  · intro h
    cases m with
    | zero =>
      rw [lucas_zero] at h
      rcases lt_or_ge n 4 with hn4 | hn4
      · interval_cases n
        · rw [lucas_zero] at h
          have hlow : Nat.fib 4 < Nat.fib k := by rw [h]; decide
          have hhigh : Nat.fib k < Nat.fib 5 := by rw [h]; decide
          exact False.elim (not_fib_lt_and_lt_fib_succ hlow hhigh)
        · rw [lucas_one, mul_one, fib_eq_two_iff] at h
          subst h
          simp
        · rw [lucas_two] at h
          have hlow : Nat.fib 5 < Nat.fib k := by rw [h]; decide
          have hhigh : Nat.fib k < Nat.fib 6 := by rw [h]; decide
          exact False.elim (not_fib_lt_and_lt_fib_succ hlow hhigh)
        · rw [lucas_three_eq, fib_eq_eight_iff] at h
          subst h
          simp
      · obtain ⟨hlow, hhigh⟩ := fib_add_three_lt_two_mul_lucas_lt_fib_add_four hn4
        rw [← h] at hlow hhigh
        exact False.elim (not_fib_lt_and_lt_fib_succ hlow hhigh)
    | succ m' =>
      have hk1 : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · have hpos : 0 < lucas (m' + 1) * lucas n :=
            Nat.mul_pos (lucas_pos _) (lucas_pos _)
          rw [Nat.fib_zero] at h
          omega
        · omega
      have hmem := (fib_eq_lucas_mul_lucas_ordered_iff hk1 (by omega) hmn).mp h
      rcases hmem with h | h | h | h <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        rcases Prod.mk.inj h' with ⟨h1, rfl⟩ <;>
        rw [h1] <;> simp
  · rintro (h | h | h | h | h | h) <;>
      rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
      rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
      norm_num [lucas_zero, lucas_one, lucas_two, lucas_three_eq, lucas_four_eq]

/-- Over all natural numbers `k`, `m`, and `n` (including index `0`) with `m ≤ n`, the equation
`L_k = F_m * F_n` holds if and only if `(k, m, n)` belongs to
`{(0, 1, 3), (0, 2, 3), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 1, 4), (2, 2, 4), (3, 3, 3)}`. -/
theorem lucas_eq_fib_mul_fib_nat_iff {k m n : ℕ} (hmn : m ≤ n) :
    lucas k = Nat.fib m * Nat.fib n ↔
      (k, m, n) ∈
        ({(0, 1, 3), (0, 2, 3), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 1, 4), (2, 2, 4),
          (3, 3, 3)} : Set (ℕ × ℕ × ℕ)) := by
  constructor
  · intro h
    cases m with
    | zero =>
      have hpos : 0 < lucas k := lucas_pos k
      rw [Nat.fib_zero, zero_mul] at h
      omega
    | succ m' =>
      cases k with
      | zero =>
        rw [lucas_zero] at h
        rcases lt_or_ge (m' + 1) 3 with hm3 | hm3
        · have hm2 : m' < 2 := by omega
          have hfm : Nat.fib (m' + 1) = 1 := by interval_cases m' <;> rfl
          rw [hfm, one_mul] at h
          have hn3 : n = 3 := fib_eq_two_iff.mp h.symm
          subst hn3
          interval_cases m' <;> simp
        · have hge_m : Nat.fib 3 ≤ Nat.fib (m' + 1) := Nat.fib_mono hm3
          have hge_n : Nat.fib 3 ≤ Nat.fib n := Nat.fib_mono (hm3.trans hmn)
          norm_num at hge_m hge_n
          have hprod : 4 ≤ Nat.fib (m' + 1) * Nat.fib n := Nat.mul_le_mul hge_m hge_n
          omega
      | succ k' =>
        have hmem :=
          (lucas_eq_fib_mul_fib_ordered_iff (by omega) (by omega) hmn).mp h
        rcases hmem with h | h | h | h | h | h <;>
          rcases Prod.mk.inj h with ⟨h1, h'⟩ <;>
          rcases Prod.mk.inj h' with ⟨h2, rfl⟩ <;>
          rw [h1, h2] <;> simp
  · rintro (h | h | h | h | h | h | h | h) <;>
      rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
      rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;>
      norm_num [lucas_zero, lucas_one, lucas_two, lucas_three_eq]

/-! ### Finite Search-Range Bounds and Logarithmic Ratio Evaluation -/

/-- Explicit positive-integer triples `(1, 1, 2)` and `(1, 1, 3)` satisfy `1 ≤ k`, `k < 4 * n`,
`1 ≤ m ≤ n`, and `(n : ℝ) < 2.25 * 10 ^ 27`, yet `(1, 1, 2)` fails `F_k = L_m * L_n` and
`(1, 1, 3)` fails both `F_k = L_m * L_n` and `L_k = F_m * F_n`. -/
theorem not_forall_fib_lucas_eq_on_lemma4_range :
    ((1 ≤ (1 : ℕ) ∧ (1 : ℕ) < 4 * 2 ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 ∧
        ((2 : ℕ) : ℝ) < 2.25 * (10 : ℝ) ^ (27 : ℕ)) ∧
      Nat.fib 1 ≠ lucas 1 * lucas 2) ∧
    ((1 ≤ (1 : ℕ) ∧ (1 : ℕ) < 4 * 3 ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 3 ∧
        ((3 : ℕ) : ℝ) < 2.25 * (10 : ℝ) ^ (27 : ℕ)) ∧
      Nat.fib 1 ≠ lucas 1 * lucas 3 ∧
      lucas 1 ≠ Nat.fib 1 * Nat.fib 3) ∧
    ¬∀ k m n : ℕ,
      1 ≤ k → k < 4 * n → 1 ≤ m → m ≤ n → (n : ℝ) < 2.25 * (10 : ℝ) ^ (27 : ℕ) →
        Nat.fib k = lucas m * lucas n ∨ lucas k = Nat.fib m * Nat.fib n := by
  have hb2 : ((2 : ℕ) : ℝ) < 2.25 * (10 : ℝ) ^ (27 : ℕ) := by norm_num
  have hb3 : ((3 : ℕ) : ℝ) < 2.25 * (10 : ℝ) ^ (27 : ℕ) := by norm_num
  have h12 : Nat.fib 1 ≠ lucas 1 * lucas 2 := by norm_num [lucas_one, lucas_two]
  have h13_fib : Nat.fib 1 ≠ lucas 1 * lucas 3 := by
    norm_num [lucas_one, lucas_three_eq]
  have h13_luc : lucas 1 ≠ Nat.fib 1 * Nat.fib 3 := by norm_num [lucas_one]
  refine ⟨⟨⟨by omega, by omega, by omega, by omega, hb2⟩, h12⟩,
    ⟨⟨by omega, by omega, by omega, by omega, hb3⟩, h13_fib, h13_luc⟩, ?_⟩
  intro hall
  rcases hall 1 1 3 (by omega) (by omega) (by omega) (by omega) hb3 with hA | hB
  · exact h13_fib hA
  · exact h13_luc hB

/-- Every ordered positive-integer triple `(k, m, n)` (`1 ≤ k`, `1 ≤ m ≤ n`) satisfying either
`F_k = L_m * L_n` or `L_k = F_m * F_n` lies strictly inside the range `k < 4 * n`, `1 ≤ m ≤ n`,
and `(n : ℝ) < 2.25 * 10 ^ 27`. -/
theorem bounds_of_fib_eq_lucas_mul_lucas_or_lucas_eq_fib_mul_fib {k m n : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n)
    (h : Nat.fib k = lucas m * lucas n ∨ lucas k = Nat.fib m * Nat.fib n) :
    k < 4 * n ∧ 1 ≤ m ∧ m ≤ n ∧ (n : ℝ) < 2.25 * (10 : ℝ) ^ (27 : ℕ) := by
  have hn_le : k < 4 * n ∧ n ≤ 4 := by
    rcases h with hfib | hluc
    · have hmem := (fib_eq_lucas_mul_lucas_ordered_iff hk hm hmn).mp hfib
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      omega
    · have hmem := (lucas_eq_fib_mul_fib_ordered_iff hk hm hmn).mp hluc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      omega
  refine ⟨hn_le.1, hm, hmn, ?_⟩
  have hn_real : (n : ℝ) ≤ 4 := by exact_mod_cast hn_le.2
  have h4_lt : (4 : ℝ) < 2.25 * (10 : ℝ) ^ (27 : ℕ) := by norm_num
  linarith

/-- Both the golden ratio `φ` and `|ψ|` are strictly positive, and `log |ψ|` is strictly negative
(in particular nonzero), ensuring the logarithmic ratio `log φ / log |ψ|` is non-degenerate. -/
theorem pos_and_log_abs_goldenConj_ne_zero :
    0 < Real.goldenRatio ∧ 0 < |Real.goldenConj| ∧ Real.log |Real.goldenConj| ≠ 0 := by
  refine ⟨Real.goldenRatio_pos, ?_, ?_⟩
  · rw [abs_goldenConj_eq_inv_goldenRatio]
    exact inv_pos.mpr Real.goldenRatio_pos
  · rw [log_abs_goldenConj]
    exact neg_ne_zero.mpr (Real.log_pos Real.one_lt_goldenRatio).ne'

/-- Because `|ψ| = φ⁻¹`, the logarithmic ratio `τ = log φ / log |ψ|` equals `-1`. -/
theorem log_goldenRatio_div_log_abs_goldenConj_eq_neg_one :
    Real.log Real.goldenRatio / Real.log |Real.goldenConj| = -1 := by
  have hpos : Real.log Real.goldenRatio ≠ 0 := (Real.log_pos Real.one_lt_goldenRatio).ne'
  rw [log_abs_goldenConj, div_neg, div_self hpos]

/-- The logarithmic ratio `τ = log φ / log |ψ|` is not irrational (since it equals `-1`). -/
theorem not_irrational_log_goldenRatio_div_log_abs_goldenConj :
    ¬Irrational (Real.log Real.goldenRatio / Real.log |Real.goldenConj|) := by
  rw [log_goldenRatio_div_log_abs_goldenConj_eq_neg_one]
  intro hirr
  exact hirr ⟨-1, by norm_num⟩

/-! ### Common Terms of the Fibonacci and Lucas Sequences -/

/-- At index `0`, `L_0 = 2 = F_3`, so `2` belongs to the intersection of the full zero-indexed
Fibonacci and Lucas ranges while lying outside `{1, 3}`. -/
theorem exists_common_fib_lucas_term_two :
    (2 : ℕ) ∈ Set.range Nat.fib ∩ Set.range lucas ∧ (2 : ℕ) ∉ ({1, 3} : Set ℕ) := by
  refine ⟨⟨⟨3, rfl⟩, ⟨0, lucas_zero⟩⟩, ?_⟩
  simp

/-- For positive indices `1 ≤ k` and `1 ≤ n`, `F_k = L_n` holds if and only if
`(k, n) ∈ {(1, 1), (2, 1), (4, 2)}`. -/
theorem fib_eq_lucas_pos_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Nat.fib k = lucas n ↔ (k, n) ∈ ({(1, 1), (2, 1), (4, 2)} : Set (ℕ × ℕ)) := by
  have h1 := fib_eq_lucas_mul_lucas_ordered_iff hk (le_refl 1) hn
  rw [lucas_one, one_mul] at h1
  rw [h1]
  constructor
  · rintro (h | h | h | h) <;>
      rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
      rcases Prod.mk.inj h' with ⟨h12, rfl⟩ <;>
      first | decide | cases h12
  · rintro (h | h | h) <;>
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
      simp

/-- A natural number `v` occurs both as `F_k` for some `k ≥ 1` and as `L_n` for some `n ≥ 1` if
and only if `v ∈ {1, 3}`. -/
theorem common_pos_index_fib_lucas_iff {v : ℕ} :
    ((∃ k ≥ 1, Nat.fib k = v) ∧ (∃ n ≥ 1, lucas n = v)) ↔ v ∈ ({1, 3} : Set ℕ) := by
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, ⟨n, hn, hln⟩⟩
    have hmem := (fib_eq_lucas_pos_iff hk hn).mp hln.symm
    rcases hmem with h | h | h <;>
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
      norm_num
  · rintro (rfl | rfl)
    · exact ⟨⟨1, le_rfl, rfl⟩, ⟨1, le_rfl, lucas_one⟩⟩
    · exact ⟨⟨4, by omega, rfl⟩, ⟨2, by omega, lucas_two⟩⟩

/-- Over all natural-number indices `k, n : ℕ` (including `0`), `F_k = L_n` holds if and only if
`(k, n) ∈ {(1, 1), (2, 1), (3, 0), (4, 2)}`. -/
theorem fib_eq_lucas_iff {k n : ℕ} :
    Nat.fib k = lucas n ↔ (k, n) ∈ ({(1, 1), (2, 1), (3, 0), (4, 2)} : Set (ℕ × ℕ)) := by
  cases n with
  | zero =>
    rw [lucas_zero, fib_eq_two_iff]
    constructor
    · rintro rfl; simp
    · rintro (h | h | h | h) <;>
        rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
        first | rfl | cases h'
  | succ n' =>
    cases k with
    | zero =>
      have hpos : 0 < lucas (n' + 1) := lucas_pos _
      rw [Nat.fib_zero]
      constructor
      · intro h; omega
      · rintro (h | h | h | h) <;> rcases Prod.mk.inj h with ⟨h0, _⟩ <;> cases h0
    | succ k' =>
      rw [fib_eq_lucas_pos_iff (by omega) (by omega)]
      constructor
      · rintro (h | h | h) <;>
          rcases Prod.mk.inj h with ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> simp
      · rintro (h | h | h | h) <;>
          rcases Prod.mk.inj h with ⟨h1, h2⟩ <;>
          first | (rw [h1, h2]; decide) | cases h2

/-- Across all natural-number indices (including `0`), the common values of `Nat.fib` and
`lucas` are `{1, 2, 3}`. -/
theorem range_fib_inter_range_lucas :
    Set.range Nat.fib ∩ Set.range lucas = ({1, 2, 3} : Set ℕ) := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨k, rfl⟩, ⟨n, hn⟩⟩
    have hmem := fib_eq_lucas_iff.mp hn.symm
    rcases hmem with h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
      norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨1, rfl⟩, ⟨1, lucas_one⟩⟩
    · exact ⟨⟨3, rfl⟩, ⟨0, lucas_zero⟩⟩
    · exact ⟨⟨4, rfl⟩, ⟨2, lucas_two⟩⟩

/-! ### Lucas-Square Fibonacci Numbers and Fibonacci-Square Lucas Numbers -/

/-- Over all natural numbers `k, n : ℕ`, `F_k = L_n ^ 2` holds if and only if `(k, n) = (1, 1)` or
`(k, n) = (2, 1)`. -/
theorem fib_eq_lucas_sq_iff {k n : ℕ} :
    Nat.fib k = lucas n ^ 2 ↔ (k = 1 ∧ n = 1) ∨ (k = 2 ∧ n = 1) := by
  rw [sq, fib_eq_lucas_mul_lucas_nat_iff (le_refl n)]
  constructor
  · rintro (h | h | h | h | h | h) <;>
      rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
      rcases Prod.mk.inj h' with ⟨h1, h2⟩ <;>
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- The only natural number representable as a Fibonacci number equal to the square of a Lucas
number is `1`. -/
theorem exists_fib_eq_lucas_sq_val_iff {v : ℕ} :
    (∃ k n : ℕ, v = Nat.fib k ∧ Nat.fib k = lucas n ^ 2) ↔ v = 1 := by
  constructor
  · rintro ⟨k, n, rfl, h⟩
    rcases fib_eq_lucas_sq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rintro rfl
    exact ⟨1, 1, rfl, by norm_num [lucas_one]⟩

/-- First Lucas-square Fibonacci identity `F_1 = L_1 ^ 2 = 1`. -/
theorem fib_one_eq_lucas_one_sq : Nat.fib 1 = lucas 1 ^ 2 ∧ lucas 1 ^ 2 = 1 := by
  norm_num [lucas_one]

/-- Second Lucas-square Fibonacci identity `F_2 = L_1 ^ 2 = 1`. -/
theorem fib_two_eq_lucas_one_sq : Nat.fib 2 = lucas 1 ^ 2 ∧ lucas 1 ^ 2 = 1 := by
  norm_num [lucas_one]

/-- Over all natural numbers `k, n : ℕ`, `L_k = F_n ^ 2` holds if and only if `(k, n) = (1, 1)`,
`(k, n) = (1, 2)`, or `(k, n) = (3, 3)`. -/
theorem lucas_eq_fib_sq_iff {k n : ℕ} :
    lucas k = Nat.fib n ^ 2 ↔
      (k = 1 ∧ n = 1) ∨ (k = 1 ∧ n = 2) ∨ (k = 3 ∧ n = 3) := by
  rw [sq, lucas_eq_fib_mul_fib_nat_iff (le_refl n)]
  constructor
  · rintro (h | h | h | h | h | h | h | h) <;>
      rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
      rcases Prod.mk.inj h' with ⟨h1, h2⟩ <;>
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- The only natural numbers representable as a Lucas number equal to the square of a Fibonacci
number are `1` and `4`. -/
theorem exists_lucas_eq_fib_sq_val_iff {v : ℕ} :
    (∃ k n : ℕ, v = lucas k ∧ lucas k = Nat.fib n ^ 2) ↔ v = 1 ∨ v = 4 := by
  constructor
  · rintro ⟨k, n, rfl, h⟩
    rcases lucas_eq_fib_sq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl lucas_one
    · exact Or.inl lucas_one
    · exact Or.inr lucas_three_eq
  · rintro (rfl | rfl)
    · exact ⟨1, 1, lucas_one.symm, by norm_num [lucas_one]⟩
    · exact ⟨3, 3, lucas_three_eq.symm, by norm_num [lucas_three_eq]⟩

/-- First Fibonacci-square Lucas identity `L_1 = F_1 ^ 2 = 1`. -/
theorem lucas_one_eq_fib_one_sq : lucas 1 = Nat.fib 1 ^ 2 ∧ Nat.fib 1 ^ 2 = 1 := by
  norm_num [lucas_one]

/-- Second Fibonacci-square Lucas identity `L_1 = F_2 ^ 2 = 1`. -/
theorem lucas_one_eq_fib_two_sq : lucas 1 = Nat.fib 2 ^ 2 ∧ Nat.fib 2 ^ 2 = 1 := by
  norm_num [lucas_one]

/-- Third Fibonacci-square Lucas identity `L_3 = F_3 ^ 2 = 4`. -/
theorem lucas_three_eq_fib_three_sq : lucas 3 = Nat.fib 3 ^ 2 ∧ Nat.fib 3 ^ 2 = 4 := by
  norm_num [lucas_three_eq]

end Papers.arxiv_2312_02577
