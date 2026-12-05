module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Kwan, Lele Wang, "Constructions
   for Nonadaptive Tropical Group Testing", arXiv:2305.05112 (v1),
   https://arxiv.org/abs/2305.05112v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05112.Performance
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Formalization Notes Counterexamples and Necessity Bounds (`arXiv:2305.05112v1`)

This module proves, under standard Lean axioms, concrete counterexamples and necessity bounds for
three minor repairable discrepancies in the source `main.tex`
(`arXiv:2305.05112v1`), documented in `README.md#formalization-notes`:

1. **Boundary case $d = 1$ in Lemma 1 (`\label{thm:construction}`, `main.tex:372-376`) and
   Theorem 3 (`\label{thm:performance}`, `main.tex:431-436`)**:
   Because Section IV-B imposes $P(s = 0) = 0$ (`main.tex:351`), at $d = 1$ every valid row
   distribution `IsValidRowDistribution 1 q p` satisfies $1 / n \le q$
   (`one_div_le_of_isValidRowDistribution_one`), and the Farkas proof step $y_1 \ge 0$
   (`main.tex:389`, relying on a zero entry in the bottom row of Equation (4)) fails because
   $n - d + 1 = n$. Consequently, both Lemma 1 (witnessed at $n = 2, d = 1, t = 10, \Delta = 1$)
   and Theorem 3 (witnessed at $n = 3, d = 1, \varepsilon = 1/2, t = 30$) fail at $d = 1$.
   The sharp repair is $d \ge 2$ (already enforced in `lemma_construction` and `thm_performance`).
2. **Non-asymptotic failure of Equation (5) (`\label{eq:grossbound}`, `main.tex:476-479`)**:
   Every `IsValidRowDistribution d q p` satisfies $q \le \mathrm{weightIsolationRatio}\ n\ d\ (n/d)$
   (`le_weightIsolationRatio_of_isValidRowDistribution`). Because Equation (5) keeps the asymptotic
   Stirling factor $\sqrt{(n - d) / n} < 1$, there exist strictly interior parameters
   ($n = 5, d = 4, \varepsilon = 1/2, t = 56$) with $2 \le d < n$ and
   `directGrossTestThreshold 5 4 (1/2) < 56` for which no valid doubly disjunct row distribution
   and no nonnegative solution to Equation (4) exists (`eq_grossbound_counterexample`).
   Dropping the factor $\sqrt{(n - d)/n}$ yields `expTestThreshold n d ε`, which holds
   non-asymptotically (`isProbTropicalCode_constructedDoublyDisjunctPMF_of_exp_bound`) and still
   implies Theorem 3 verbatim.
3. **Reversed intermediate inequality in the proof of Theorem 3 (`main.tex:462`)**:
   For every $L > 0$, $\exp(-1 - L) < \exp(-(2 + 2L)^2 / (2(4 + 2L)))$, reversing the middle step
   at `main.tex:462`, whereas the next line (`main.tex:463`, $\le \exp(-L)$) holds directly
   (`exp_doublyDisjunct_intermediate_step_counterexample`).

## Main declarations

* `Papers.arxiv_2305_05112.one_div_le_of_isValidRowDistribution_one`,
  `Papers.arxiv_2305_05112.one_div_le_of_designSystem_one`:
  Lower bound $1 / n \le q$ for $d = 1$ under $P(s = 0) = 0$.
* `Papers.arxiv_2305_05112.le_weightIsolationRatio_of_isValidRowDistribution`:
  General upper bound
  $q \le \binom{n - d}{\lfloor n/d \rfloor - 1} / \binom{n}{\lfloor n/d \rfloor}$
  for any valid row distribution.
* `Papers.arxiv_2305_05112.lemma_construction_counterexample_d_eq_one`,
  `Papers.arxiv_2305_05112.thm_performance_counterexample_d_eq_one`,
  `Papers.arxiv_2305_05112.eq_grossbound_counterexample`,
  `Papers.arxiv_2305_05112.exp_doublyDisjunct_intermediate_step_counterexample`:
  Concrete counterexamples to the three source discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2305_05112

open Finset Real
open scoped BigOperators Matrix

/-! ### Necessity Bounds for Valid Row Distributions -/

/-- When $d = 1$ and $n \ge 1$, the standing constraint $P(s = 0) = 0$ of Section IV-B forces every
valid row distribution `IsValidRowDistribution 1 q p` to satisfy $1 / n \le q$. -/
theorem one_div_le_of_isValidRowDistribution_one {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    {p : (Fin n → Fin 2) → ℝ} (hp : IsValidRowDistribution 1 q p) :
    (1 : ℝ) / (n : ℝ) ≤ q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_i :
      ∑ i : Fin n, ∑ x : Fin n → Fin 2, (if x i = 1 then p x else 0) = (n : ℝ) * q := by
    have hconst : ∀ i : Fin n, ∑ x : Fin n → Fin 2, (if x i = 1 then p x else 0) = q := by
      intro i
      have hm := hp.marginal_eq i ∅ (by simp) (by simp)
      rw [← Finset.sum_filter]
      simpa using hm
    simp [hconst]
  have hswap :
      (∑ i : Fin n, ∑ x : Fin n → Fin 2, (if x i = 1 then p x else 0)) =
        ∑ x : Fin n → Fin 2, (hammingWeight x : ℝ) * p x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hammingWeight_eq_card_rowSupport]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ x i = 1) = rowSupport x := by
      ext i
      simp
    rw [hfilt]
  have hterm_ge : ∀ x : Fin n → Fin 2, p x ≤ (hammingWeight x : ℝ) * p x := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      simp [hp.zero_eq_zero]
    · have hw1 : (1 : ℝ) ≤ (hammingWeight x : ℝ) := by
        exact_mod_cast (hammingWeight_pos_iff x).mpr hx0
      nlinarith [hp.nonneg x]
  have hone_le : (1 : ℝ) ≤ (n : ℝ) * q := by
    calc
      (1 : ℝ) = ∑ x : Fin n → Fin 2, p x := hp.sum_eq_one.symm
      _ ≤ ∑ x : Fin n → Fin 2, (hammingWeight x : ℝ) * p x :=
          Finset.sum_le_sum fun x _ ↦ hterm_ge x
      _ = (n : ℝ) * q := by rw [← hswap, hsum_i]
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- When $d = 1$ and $n \ge 1$, any nonnegative solution $p_{\mathrm{vec}}$ to the weight linear
system `designSystemMatrix n 1 *ᵥ pVec = ![1, q]` satisfies $1 / n \le q$. -/
theorem one_div_le_of_designSystem_one {n : ℕ} (hn : 1 ≤ n) {q : ℝ} {pVec : Fin n → ℝ}
    (hp_nonneg : ∀ w, 0 ≤ pVec w) (hp_eq : designSystemMatrix n 1 *ᵥ pVec = ![1, q]) :
    (1 : ℝ) / (n : ℝ) ≤ q :=
  one_div_le_of_isValidRowDistribution_one hn
    (isValidRowDistribution_weightSymmetricPMF le_rfl hp_nonneg hp_eq)

private theorem nat_isolation_ratio_mul {n d w : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) :
    w * (n - w).choose (d - 1) * n.choose w =
      n * (n - 1).choose (d - 1) * (n - d).choose (w - 1) := by
  by_cases hwd : w + d ≤ n + 1
  · have h1 : w * n.choose w = n * (n - 1).choose (w - 1) := by
      have hm := @Nat.choose_mul n w 1 hw1
      simpa [Nat.choose_one_right, mul_comm] using hm
    have h2 : (n - 1).choose (w - 1) = (n - 1).choose (n - w) := by
      have hsub : n - 1 - (w - 1) = n - w := by omega
      rw [← hsub]
      exact (Nat.choose_symm (by omega : w - 1 ≤ n - 1)).symm
    have h3 : (n - 1).choose (n - w) * (n - w).choose (d - 1) =
        (n - 1).choose (d - 1) * (n - d).choose (n - w - (d - 1)) := by
      have hm := @Nat.choose_mul (n - 1) (n - w) (d - 1) (by omega)
      have hsub : n - 1 - (d - 1) = n - d := by omega
      rw [hsub] at hm
      exact hm
    have h4 : (n - d).choose (n - w - (d - 1)) = (n - d).choose (w - 1) := by
      have hsub : n - d - (w - 1) = n - w - (d - 1) := by omega
      rw [← hsub]
      exact Nat.choose_symm (by omega : w - 1 ≤ n - d)
    calc
      w * (n - w).choose (d - 1) * n.choose w
        = (w * n.choose w) * (n - w).choose (d - 1) := by ring
      _ = n * ((n - 1).choose (w - 1) * (n - w).choose (d - 1)) := by rw [h1]; ring
      _ = n * ((n - 1).choose (n - w) * (n - w).choose (d - 1)) := by rw [h2]
      _ = n * ((n - 1).choose (d - 1) * (n - d).choose (n - w - (d - 1))) := by rw [h3]
      _ = n * (n - 1).choose (d - 1) * (n - d).choose (w - 1) := by rw [h4]; ring
  · have hlt1 : n - w < d - 1 := by omega
    have hlt2 : n - d < w - 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]

private theorem fin2_eq_zero_of_ne_one (b : Fin 2) (hb : b ≠ 1) : b = 0 := by
  match b with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => exact False.elim (hb rfl)

private theorem card_isolating_pairs {n d : ℕ} (x : Fin n → Fin 2) :
    (Finset.univ.filter (fun p : Fin n × Finset (Fin n) ↦
        p.2.card = d - 1 ∧ p.1 ∉ p.2 ∧ isolatesRow p.1 p.2 x)).card =
      hammingWeight x * (n - hammingWeight x).choose (d - 1) := by
  let supp : Finset (Fin n) := rowSupport x
  have hsupp_card : supp.card = hammingWeight x := (hammingWeight_eq_card_rowSupport x).symm
  have hcompl_card : suppᶜ.card = n - hammingWeight x := by
    rw [Finset.card_compl, Fintype.card_fin, hsupp_card]
  have hset :
      Finset.univ.filter (fun p : Fin n × Finset (Fin n) ↦
        p.2.card = d - 1 ∧ p.1 ∉ p.2 ∧ isolatesRow p.1 p.2 x) =
      supp ×ˢ suppᶜ.powersetCard (d - 1) := by
    ext ⟨i, S⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
    simp only [Finset.mem_univ, true_and, isolatesRow_iff, supp, mem_rowSupport_iff]
    constructor
    · rintro ⟨hcard, _, hi, hS⟩
      refine ⟨hi, ?_, hcard⟩
      intro j hj
      rw [Finset.mem_compl, mem_rowSupport_iff]
      have hx0 : x j = 0 := hS j hj
      simp [hx0]
    · rintro ⟨hi, hSsub, hcard⟩
      refine ⟨hcard, ?_, hi, ?_⟩
      · intro hiS
        have hnot := hSsub hiS
        rw [Finset.mem_compl, mem_rowSupport_iff] at hnot
        exact hnot hi
      · intro j hj
        have hnot := hSsub hj
        rw [Finset.mem_compl, mem_rowSupport_iff] at hnot
        exact fin2_eq_zero_of_ne_one (x j) hnot
  rw [hset, Finset.card_product, Finset.card_powersetCard, hsupp_card, hcompl_card]

private theorem card_all_isolation_pairs (n d : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Finset (Fin n) ↦
        p.2.card = d - 1 ∧ p.1 ∉ p.2)).card =
      n * (n - 1).choose (d - 1) := by
  let I : Finset (Fin n × Finset (Fin n)) :=
    Finset.univ.filter (fun p ↦ p.2.card = d - 1 ∧ p.1 ∉ p.2)
  have hbij : I = (Finset.univ.sigma (fun i : Fin n ↦
      (Finset.univ.erase i).powersetCard (d - 1))).map
      ⟨fun a ↦ (a.1, a.2), fun a b h ↦ by
        cases a
        cases b
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl⟩ := by
    ext ⟨i, S⟩
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_powersetCard, Sigma.exists]
    constructor
    · rintro ⟨hcard, hiS⟩
      refine ⟨i, S, ⟨?_, hcard⟩, rfl⟩
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun hji ↦ hiS (hji ▸ hj), Finset.mem_univ j⟩
    · rintro ⟨i', S', ⟨hsub, hcard⟩, hEq⟩
      have hEq' : i' = i ∧ S' = S := Prod.mk.inj hEq
      rcases hEq' with ⟨rfl, rfl⟩
      refine ⟨hcard, fun hiS ↦ ?_⟩
      exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
  rw [show (Finset.univ.filter (fun p : Fin n × Finset (Fin n) ↦
      p.2.card = d - 1 ∧ p.1 ∉ p.2)) = I from rfl, hbij, Finset.card_map, Finset.card_sigma]
  simp [Finset.card_powersetCard]

/-- **Necessity of the Optimal Binomial-Ratio Bound.**
For $1 \le d \le n$, every valid row distribution `IsValidRowDistribution d q p` (not necessarily
weight-symmetric) satisfies
$$q \le \mathrm{weightIsolationRatio}\ n\ d\ \lfloor n / d \rfloor
  = \frac{\binom{n - d}{\lfloor n / d \rfloor - 1}}{\binom{n}{\lfloor n / d \rfloor}}.$$ -/
theorem le_weightIsolationRatio_of_isValidRowDistribution {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {q : ℝ} {p : (Fin n → Fin 2) → ℝ} (hp : IsValidRowDistribution d q p) :
    q ≤ weightIsolationRatio n d (n / d) := by
  let I : Finset (Fin n × Finset (Fin n)) :=
    Finset.univ.filter (fun pair ↦ pair.2.card = d - 1 ∧ pair.1 ∉ pair.2)
  have hI_card : I.card = n * (n - 1).choose (d - 1) := card_all_isolation_pairs n d
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by
    rw [hI_card]
    have h1 : 0 < n := by omega
    have h2 : 0 < (n - 1).choose (d - 1) := Nat.choose_pos (by omega)
    exact_mod_cast Nat.mul_pos h1 h2
  have hsum_I :
      ∑ pair ∈ I, ∑ x : Fin n → Fin 2, (if isolatesRow pair.1 pair.2 x then p x else 0) =
        (I.card : ℝ) * q := by
    have hconst : ∀ pair ∈ I,
        ∑ x : Fin n → Fin 2, (if isolatesRow pair.1 pair.2 x then p x else 0) = q := by
      intro ⟨i, S⟩ hmem
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hm := hp.marginal_eq i S hmem.2 hmem.1
      rw [← Finset.sum_filter]
      simpa [isolatesRow_iff] using hm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hswap :
      (∑ pair ∈ I, ∑ x : Fin n → Fin 2, (if isolatesRow pair.1 pair.2 x then p x else 0)) =
        ∑ x : Fin n → Fin 2,
          ((hammingWeight x * (n - hammingWeight x).choose (d - 1) : ℕ) : ℝ) * p x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt :
        I.filter (fun pair ↦ isolatesRow pair.1 pair.2 x) =
          Finset.univ.filter (fun pair : Fin n × Finset (Fin n) ↦
            pair.2.card = d - 1 ∧ pair.1 ∉ pair.2 ∧ isolatesRow pair.1 pair.2 x) := by
      ext pair
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    rw [hfilt, card_isolating_pairs x]
  have hterm_le :
      ∀ x : Fin n → Fin 2,
        ((hammingWeight x * (n - hammingWeight x).choose (d - 1) : ℕ) : ℝ) * p x ≤
          (I.card : ℝ) * weightIsolationRatio n d (n / d) * p x := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      simp [hp.zero_eq_zero]
    · have hw1 : 1 ≤ hammingWeight x := (hammingWeight_pos_iff x).mpr hx0
      have hwn : hammingWeight x ≤ n := by
        rw [hammingWeight_eq_card_rowSupport]
        simpa using Finset.card_le_univ (rowSupport x)
      have hchoose_pos : (0 : ℝ) < (n.choose (hammingWeight x) : ℝ) := by
        exact_mod_cast Nat.choose_pos hwn
      have hratio_eq :
          ((hammingWeight x * (n - hammingWeight x).choose (d - 1) : ℕ) : ℝ) =
            (I.card : ℝ) * weightIsolationRatio n d (hammingWeight x) := by
        rw [hI_card, weightIsolationRatio_def]
        have hnat :
            ((hammingWeight x * (n - hammingWeight x).choose (d - 1) *
                n.choose (hammingWeight x) : ℕ) : ℝ) =
              ((n * (n - 1).choose (d - 1) *
                (n - d).choose (hammingWeight x - 1) : ℕ) : ℝ) := by
          exact_mod_cast nat_isolation_ratio_mul hd1 hdn hw1 hwn
        push_cast at hnat ⊢
        field_simp [hchoose_pos.ne']
        linarith
      rw [hratio_eq]
      have hopt : weightIsolationRatio n d (hammingWeight x) ≤ weightIsolationRatio n d (n / d) :=
        weightIsolationRatio_le_at_div hd1 hdn hw1 hwn
      have hfac : (I.card : ℝ) * weightIsolationRatio n d (hammingWeight x) ≤
          (I.card : ℝ) * weightIsolationRatio n d (n / d) :=
        mul_le_mul_of_nonneg_left hopt hI_pos.le
      exact mul_le_mul_of_nonneg_right hfac (hp.nonneg x)
  have hIq_le : (I.card : ℝ) * q ≤ (I.card : ℝ) * weightIsolationRatio n d (n / d) := by
    calc
      (I.card : ℝ) * q
        = ∑ x : Fin n → Fin 2,
            ((hammingWeight x * (n - hammingWeight x).choose (d - 1) : ℕ) : ℝ) * p x := by
          rw [← hswap, hsum_I]
      _ ≤ ∑ x : Fin n → Fin 2, (I.card : ℝ) * weightIsolationRatio n d (n / d) * p x :=
          Finset.sum_le_sum fun x _ ↦ hterm_le x
      _ = (I.card : ℝ) * weightIsolationRatio n d (n / d) * ∑ x : Fin n → Fin 2, p x := by
          rw [Finset.mul_sum]
      _ = (I.card : ℝ) * weightIsolationRatio n d (n / d) := by rw [hp.sum_eq_one, mul_one]
  exact le_of_mul_le_mul_left hIq_le hI_pos

/-! ### Erratum 1: Failure of Lemma 1 and Theorem 3 at the Boundary $d = 1$ -/

/-- **Counterexample to Lemma 1 (`\label{thm:construction}`, `main.tex:372-376`) at $d = 1$.**
At $n = 2, d = 1, t = 10, \Delta = 1$, all stated hypotheses of Lemma 1 hold — in particular
$(2 + \Delta)/t = 3/10 < 1 = \binom{2 - 1}{2 - 1} / \binom{2}{2}$ — yet under the standing
constraint $P(s = 0) = 0$ no valid doubly disjunct row distribution and no nonnegative solution to
Equation (4) exists. -/
theorem lemma_construction_counterexample_d_eq_one :
    (1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 2 ∧ (0 : ℕ) < 10 ∧ (0 : ℝ) < 1 ∧
    (2 + (1 : ℝ)) / (10 : ℝ) < weightIsolationRatio 2 1 (2 / 1) ∧
    (∀ p : (Fin 2 → Fin 2) → ℝ, ¬ IsDoublyDisjunctRowDistribution 2 1 (10 : ℝ) 1 p) ∧
    (∀ pVec : Fin 2 → ℝ, (∀ w, 0 ≤ pVec w) →
      designSystemMatrix 2 1 *ᵥ pVec ≠ ![1, (2 + (1 : ℝ)) / (10 : ℝ)]) := by
  refine ⟨le_rfl, by decide, by decide, zero_lt_one, ?_, ?_, ?_⟩
  · rw [weightIsolationRatio_def]
    norm_num
  · intro p hp
    have hvalid : IsValidRowDistribution 1 ((2 + (1 : ℝ)) / (10 : ℝ)) p :=
      (isDoublyDisjunctRowDistribution_iff _ _ _ _ _).mp hp
    have hge := one_div_le_of_isValidRowDistribution_one (by decide : 1 ≤ 2) hvalid
    norm_num at hge
  · intro pVec hnonneg heq
    have hge := one_div_le_of_designSystem_one (by decide : 1 ≤ 2) hnonneg heq
    norm_num at hge

private theorem log_six_lt_two : Real.log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 6)]
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [hsq]
  nlinarith

/-- **Counterexample to Theorem 3 (`\label{thm:performance}`, `main.tex:431-436`) at $d = 1$.**
At $n = 3, d = 1, \varepsilon = 1/2, t = 30$, all stated hypotheses of Theorem 3 hold — including
$t > 2e(d^2 \log(ne/d) + d \log(d/\varepsilon) + 2d)$ — yet under the standing constraint
$P(s = 0) = 0$ no valid doubly disjunct row distribution and no nonnegative solution to Equation (4)
exists. -/
theorem thm_performance_counterexample_d_eq_one :
    (1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 3 ∧ (0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
    directTestThreshold 3 1 (1 / 2) < (30 : ℝ) ∧
    (∀ p : (Fin 3 → Fin 2) → ℝ,
      ¬ IsDoublyDisjunctRowDistribution 3 1 (30 : ℝ)
          (2 + 2 * Real.log (((1 : ℝ) / (1 / 2 : ℝ)) * ((3 : ℕ).choose 1 : ℝ))) p) ∧
    (∀ pVec : Fin 3 → ℝ, (∀ w, 0 ≤ pVec w) →
      designSystemMatrix 3 1 *ᵥ pVec ≠
        ![1, (4 + 2 * Real.log (((1 : ℝ) / (1 / 2 : ℝ)) * ((3 : ℕ).choose 1 : ℝ))) /
          (30 : ℝ)]) := by
  have hlog6 : Real.log 6 < 2 := log_six_lt_two
  have harg : ((1 : ℝ) / (1 / 2 : ℝ)) * ((3 : ℕ).choose 1 : ℝ) = 6 := by
    norm_num [Nat.choose]
  refine ⟨le_rfl, by decide, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [directTestThreshold_def]
    push_cast
    have hlog_eq :
        Real.log ((3 : ℝ) * Real.exp 1 / (1 : ℝ)) + Real.log ((1 : ℝ) / (1 / 2 : ℝ)) =
          Real.log 6 + 1 := by
      have h1 : (3 : ℝ) * Real.exp 1 / (1 : ℝ) = 3 * Real.exp 1 := by ring
      have h2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      rw [h1, h2, Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
      have h6 : (6 : ℝ) = 3 * 2 := by norm_num
      rw [h6, Real.log_mul (by norm_num) (by norm_num)]
      ring
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hsimp :
        (1 : ℝ) ^ 2 * Real.log ((3 : ℝ) * Real.exp 1 / (1 : ℝ)) +
          (1 : ℝ) * Real.log ((1 : ℝ) / (1 / 2 : ℝ)) + 2 * (1 : ℝ) =
        Real.log 6 + 3 := by
      linarith [hlog_eq]
    rw [hsimp]
    nlinarith
  · intro p hp
    have hvalid :
        IsValidRowDistribution 1
          ((2 + (2 + 2 * Real.log (((1 : ℝ) / (1 / 2 : ℝ)) * ((3 : ℕ).choose 1 : ℝ)))) / (30 : ℝ))
          p :=
      (isDoublyDisjunctRowDistribution_iff _ _ _ _ _).mp hp
    have hge := one_div_le_of_isValidRowDistribution_one (by decide : 1 ≤ 3) hvalid
    rw [harg] at hge
    linarith
  · intro pVec hnonneg heq
    have hge := one_div_le_of_designSystem_one (by decide : 1 ≤ 3) hnonneg heq
    rw [harg] at hge
    linarith

/-! ### Erratum 2: Non-Asymptotic Counterexample to Equation (5) -/

private theorem log_forty_gt : (18 / 5 : ℝ) < Real.log 40 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 40)]
  have hpow : (Real.exp (18 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 18 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hpow_lt : (Real.exp 1) ^ 18 < (40 : ℝ) ^ 5 := by
    have h1 : (Real.exp 1) ^ 18 ≤ (2.7182818286 : ℝ) ^ 18 :=
      pow_le_pow_left₀ he_pos he_lt.le 18
    norm_num at h1 ⊢
    linarith
  have h5 : (Real.exp (18 / 5 : ℝ)) ^ 5 < (40 : ℝ) ^ 5 := by rwa [hpow]
  by_contra hge
  push Not at hge
  have : (40 : ℝ) ^ 5 ≤ (Real.exp (18 / 5 : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
  linarith

private theorem log_forty_lt : Real.log 40 < (37 / 10 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 40)]
  have hpow : (Real.exp (37 / 10 : ℝ)) ^ 10 = (Real.exp 1) ^ 37 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow_gt : (40 : ℝ) ^ 10 < (Real.exp 1) ^ 37 := by
    have h1 : (2.7182818283 : ℝ) ^ 37 ≤ (Real.exp 1) ^ 37 :=
      pow_le_pow_left₀ (by norm_num) he_gt.le 37
    norm_num at h1 ⊢
    linarith
  have h10 : (40 : ℝ) ^ 10 < (Real.exp (37 / 10 : ℝ)) ^ 10 := by rwa [hpow]
  by_contra hge
  push Not at hge
  have : (Real.exp (37 / 10 : ℝ)) ^ 10 ≤ (40 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hge 10
  linarith

/-- **Non-Asymptotic Counterexample to Equation (5) (`\label{eq:grossbound}`, `main.tex:476-479`).**
At the strictly interior parameters $n = 5, d = 4, \varepsilon = 1/2, t = 56$ ($2 \le d < n$),
Equation (5) is strictly satisfied (`directGrossTestThreshold 5 4 (1 / 2) < 56`), yet
$(4 + 2 \log 40) / 56 > 1/5 = \mathrm{weightIsolationRatio}\ 5\ 4\ \lfloor 5 / 4 \rfloor$, so no
valid doubly disjunct row distribution and no nonnegative solution to Equation (4) exists. -/
theorem eq_grossbound_counterexample :
    (2 : ℕ) ≤ 4 ∧ (4 : ℕ) < 5 ∧ (0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
    directGrossTestThreshold 5 4 (1 / 2) < (56 : ℝ) ∧
    (∀ p : (Fin 5 → Fin 2) → ℝ,
      ¬ IsDoublyDisjunctRowDistribution 5 4 (56 : ℝ)
          (2 + 2 * Real.log (((4 : ℝ) / (1 / 2 : ℝ)) * ((5 : ℕ).choose 4 : ℝ))) p) ∧
    (∀ pVec : Fin 5 → ℝ, (∀ w, 0 ≤ pVec w) →
      designSystemMatrix 5 4 *ᵥ pVec ≠
        ![1, (4 + 2 * Real.log (((4 : ℝ) / (1 / 2 : ℝ)) * ((5 : ℕ).choose 4 : ℝ))) /
          (56 : ℝ)]) := by
  have harg : ((4 : ℝ) / (1 / 2 : ℝ)) * ((5 : ℕ).choose 4 : ℝ) = 40 := by
    norm_num [Nat.choose]
  have hlog_gt : (18 / 5 : ℝ) < Real.log 40 := log_forty_gt
  have hlog_lt : Real.log 40 < (37 / 10 : ℝ) := log_forty_lt
  have hopt : weightIsolationRatio 5 4 (5 / 4) = 1 / 5 := by
    rw [weightIsolationRatio_def]
    norm_num [Nat.choose]
  refine ⟨by decide, by decide, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [directGrossTestThreshold_def]
    have hsub : (((5 - 4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) = (1 : ℝ) / 5 := by norm_num
    rw [hsub]
    have harg' : (((4 : ℕ) : ℝ) / (1 / 2 : ℝ)) * ((5 : ℕ).choose 4 : ℝ) = 40 := by
      norm_num [Nat.choose]
    rw [harg']
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hfac_lt : Real.exp 1 * (4 + 2 * Real.log 40) < 31 := by
      have h1 : 4 + 2 * Real.log 40 < 11.4 := by linarith
      nlinarith
    have hsqrt_gt : (31 : ℝ) < 14 * Real.sqrt 5 := by
      have hsq : (31 : ℝ) ^ 2 < (14 * Real.sqrt 5) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        norm_num
      have hpos : 0 ≤ 14 * Real.sqrt 5 := by positivity
      nlinarith
    have hsqrt_eq : Real.sqrt ((1 : ℝ) / 5) = 1 / Real.sqrt 5 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    rw [hsqrt_eq]
    have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hrew :
        (1 / Real.sqrt 5) * Real.exp 1 * ((4 : ℕ) : ℝ) * (4 + 2 * Real.log 40) =
          (4 * (Real.exp 1 * (4 + 2 * Real.log 40))) / Real.sqrt 5 := by
      push_cast
      ring
    rw [hrew, div_lt_iff₀ hsqrt5_pos]
    linarith
  · intro p hp
    have hvalid :
        IsValidRowDistribution 4
          ((2 + (2 + 2 * Real.log (((4 : ℝ) / (1 / 2 : ℝ)) * ((5 : ℕ).choose 4 : ℝ)))) / (56 : ℝ))
          p :=
      (isDoublyDisjunctRowDistribution_iff _ _ _ _ _).mp hp
    have hle := le_weightIsolationRatio_of_isValidRowDistribution (by decide) (by decide) hvalid
    rw [harg, hopt] at hle
    linarith
  · intro pVec hnonneg heq
    have hvalid :
        IsValidRowDistribution 4
          ((4 + 2 * Real.log (((4 : ℝ) / (1 / 2 : ℝ)) * ((5 : ℕ).choose 4 : ℝ))) / (56 : ℝ))
          (weightSymmetricPMF pVec) :=
      isValidRowDistribution_weightSymmetricPMF (by decide : 1 ≤ 4) hnonneg heq
    have hle := le_weightIsolationRatio_of_isValidRowDistribution (by decide) (by decide) hvalid
    rw [harg, hopt] at hle
    linarith

/-! ### Erratum 3: Reversed Intermediate Step in the Proof of Theorem 3 (`main.tex:462`) -/

/-- **Counterexample to the Intermediate Step in the Proof of Theorem 3 (`main.tex:462`).**
Setting $L = \log((d / \varepsilon)\binom{n}{d}) > 0$, the proof of Theorem 3 writes
$\exp(-(2 + 2L)^2 / (2(4 + 2L))) \le \exp(-1 - L) < \exp(-L)$ (`main.tex:462-463`).
In fact, for every $L > 0$ the middle inequality is strictly reversed, while the final bound
$\exp(-(2 + 2L)^2 / (2(4 + 2L))) \le \exp(-L)$ holds directly. -/
theorem exp_doublyDisjunct_intermediate_step_counterexample {L : ℝ} (hL : 0 < L) :
    Real.exp (-1 - L) < Real.exp (-(2 + 2 * L) ^ 2 / (2 * (4 + 2 * L))) ∧
    Real.exp (-(2 + 2 * L) ^ 2 / (2 * (4 + 2 * L))) ≤ Real.exp (-L) := by
  have hden : 0 < 2 * (4 + 2 * L) := by linarith
  refine ⟨Real.exp_lt_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_le_iff₀ hden]
    nlinarith

end Papers.arxiv_2305_05112
