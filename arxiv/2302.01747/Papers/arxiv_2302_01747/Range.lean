module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "Approximation by Egyptian
   Fractions and the Weak Greedy Algorithm", arXiv:2302.01747, https://arxiv.org/abs/2302.01747.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01747.Convergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Range of the Weak Greedy Approximation Algorithm

This module formalizes Section 3 of Hùng Việt Chu, *Approximation by Egyptian
fractions and the weak greedy algorithm* (`arXiv:2302.01747`).

## Main declarations

- `exampleThreeFourthsSeq` and `example_three_fourths_not_producedByWgaa`: Example 3.1, showing
  that $b_n = (n + 1)(n + 3)$ (i.e. $n(n + 2)$ in 1-based indexing) is
  a weak greedy approximation of $\theta = 3/4$ with greedy denominators $a_n = n + 2$, yet
  $b_n / a_n \to \infty$ so $(b_n)$ cannot be produced by the WGAA.
- `not_producedByWgaa_iff_tendsto_ratio_one`: Proposition 3.2, proving that for any
  weak greedy approximation $(b_n)$ of $\theta$, $\{n : b_n / a_n \le t\}$ is finite for all
  $t \ge 1$ if and only if $\lim_{n \to \infty} a_{n+1} / a_n = 1$.
- `producedByWgaa_iff_frequently_ratio_gt`: Corollary 3.3, characterizing when a
  weak greedy approximation is produced by the WGAA via $a_{n+1} > (1 + \varepsilon) a_n$
  infinitely often.
- `strict_underapprox_ratio_tendsto_one`: Remark 3.4, showing that when $\sum 1 / b_n < \theta$,
  the greedy denominators $a_n$ are bounded and $a_{n+1} / a_n \to 1$.
- `exists_theta_seq_of_monotone`: Theorem 3.5, proving that every non-decreasing
  sequence $(a_n)$ with $a_0 \ge 2$ and $a_n \to \infty$ arises from some $\theta \in (0, 1)$
  and $(b_n)$ via $\sum 1 / b_n = \theta$ and $a_n = G(\theta - \sum_{i < n} 1 / b_i)$.
- `exists_wgaa_iff_not_tendsto_ratio_one`: Corollary 3.6, characterizing sequences
  $(a_n)$ obtainable from the WGAA by $\lim_{n \to \infty} a_{n+1} / a_n \ne 1$.
- `e17_imp_e8`: Remark 3.7, showing that for non-decreasing $(a_n)$ with $a_0 \ge 2$, the
  two-sided condition `\eqref{e17}` implies `\eqref{e8}`.

## Source correspondence

- Section 3 (`arXiv:2302.01747`, lines 245–358): Example `\ref{ex1}`, Proposition `\ref{p2}`,
  Corollary `\ref{c1}`, Remark 3.4, Theorem `\ref{m1}` (`\eqref{e11}`, `\eqref{e17}`,
  `\eqref{e12}`), Corollary `\ref{c2}`, and Remark 3.7 (`\eqref{e8}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01747

open Filter Finset Set Topology

/-- The denominator sequence $b_n = (n + 1)(n + 3)$ ($n(n + 2)$ in 1-based indexing) from
Example 3.1. -/
def exampleThreeFourthsSeq (n : ℕ) : ℕ :=
  (n + 1) * (n + 3)

/-- Telescoping partial sum formula for Example 3.1:
$\sum_{i < n} \frac{1}{(i + 1)(i + 3)} = \frac{3}{4} - \frac{2n + 3}{2(n + 1)(n + 2)}$. -/
theorem example_three_fourths_partialInvSum (n : ℕ) :
    partialInvSum exampleThreeFourthsSeq n =
      3 / 4 - (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero =>
    simp
    norm_num
  | succ n ih =>
    rw [partialInvSum_succ, ih, exampleThreeFourthsSeq]
    push_cast
    field_simp
    ring

/-- The series $\sum_{n=0}^\infty \frac{1}{(n + 1)(n + 3)}$ converges to $3 / 4$. -/
theorem example_three_fourths_hasSum :
    HasSum (fun n ↦ (1 : ℝ) / exampleThreeFourthsSeq n) (3 / 4) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (f := fun n ↦ (1 : ℝ) / exampleThreeFourthsSeq n)
    (fun _ ↦ by positivity)]
  change Tendsto (partialInvSum exampleThreeFourthsSeq) atTop (nhds (3 / 4))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1))
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
  · rw [example_three_fourths_partialInvSum, Real.dist_eq]
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hrem_pos :
        0 < (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
    have habs :
        |3 / 4 - (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) - 3 / 4| =
          (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      rw [show 3 / 4 - (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) - 3 / 4 =
        -((2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) by ring,
        abs_neg, abs_of_pos hrem_pos]
    rw [habs, div_le_div_iff₀ (by positivity) hpos1]
    nlinarith
  · exact (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

/-- For Example 3.1, the greedy denominator at step $n$ is $a_n = n + 2$
($n + 1$ in 1-based indexing). -/
theorem example_three_fourths_greedyDenom (n : ℕ) :
    greedyDenom (3 / 4 - partialInvSum exampleThreeFourthsSeq n) = n + 2 := by
  have hrem : 3 / 4 - partialInvSum exampleThreeFourthsSeq n =
      (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [example_three_fourths_partialInvSum]
    ring
  rw [hrem, greedyDenom_eq_iff (by positivity) ?_ (n + 2)]
  · refine ⟨by omega, ?_, ?_⟩
    · push_cast
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have hcast : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
        have : n + 2 - 1 = n + 1 := by omega
        rw [this]
        push_cast
        ring
      rw [hcast, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  · rw [div_le_one (by positivity)]
    nlinarith

/-- Example 3.1: $b_n = (n + 1)(n + 3)$ is a weak greedy approximation of
$\theta = 3/4$ with $a_n = n + 2$, yet $b_n / a_n \to \infty$ so $(b_n)$ cannot be produced by
the WGAA. -/
theorem example_three_fourths_not_producedByWgaa :
    IsWeakGreedyApprox (3 / 4) exampleThreeFourthsSeq ∧
      Tendsto (fun n ↦ (exampleThreeFourthsSeq n : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop atTop ∧
      ¬ IsProducedByWgaa (3 / 4) (fun n ↦ n + 2) exampleThreeFourthsSeq := by
  have hb1 : ∀ n, 1 ≤ exampleThreeFourthsSeq n := fun n ↦ by
    simp only [exampleThreeFourthsSeq]
    nlinarith
  have hwga : IsWeakGreedyApprox (3 / 4) exampleThreeFourthsSeq :=
    (isWeakGreedyApprox_iff_hasSum hb1).mpr example_three_fourths_hasSum
  have hratio : Tendsto (fun n ↦ (exampleThreeFourthsSeq n : ℝ) / ((n + 2 : ℕ) : ℝ))
      atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hden : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hden, exampleThreeFourthsSeq]
    push_cast
    nlinarith
  refine ⟨hwga, hratio, ?_⟩
  rintro ⟨t, ht, Λ, hΛ, hw⟩
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hratio (t + 1)
  obtain ⟨n, hnΛ, hnN⟩ := hΛ.exists_gt N
  have hle1 : t + 1 ≤ (exampleThreeFourthsSeq n : ℝ) / ((n + 2 : ℕ) : ℝ) := hN n hnN.le
  have hle2 : (exampleThreeFourthsSeq n : ℝ) ≤ t * ((n + 2 : ℕ) : ℝ) := hw.2.2 n hnΛ
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hlt : t * ((n + 2 : ℕ) : ℝ) < (t + 1) * ((n + 2 : ℕ) : ℝ) := by nlinarith
  have hle3 : (t + 1) * ((n + 2 : ℕ) : ℝ) ≤ (exampleThreeFourthsSeq n : ℝ) :=
    (le_div_iff₀ hpos).mp hle1
  linarith

/-- Helper lemma: for any weak greedy approximation $(b_n)$ of $\theta \in (0, 1]$, the greedy
sequence $a_n = G(\theta - \sum_{i < n} 1 / b_i)$ satisfies $2 \le a_n$, $a_n$ is monotone, and
$a_n \to \infty$. -/
private lemma weakGreedyApprox_a_props {θ : ℝ} {a b : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hb : IsWeakGreedyApprox θ b) (ha : ∀ n, a n = greedyDenom (θ - partialInvSum b n)) :
    (∀ n, 2 ≤ a n) ∧ Monotone a ∧ Tendsto a atTop atTop ∧
      ∀ n, 0 < θ - partialInvSum b n ∧ θ - partialInvSum b n ≤ 1 := by
  have hw0 : IsWgaa 1 ∅ θ a b := ⟨ha, fun n ↦ (ha n) ▸ hb.2.2 n, fun _ h ↦ False.elim h⟩
  have h2 : ∀ n, 2 ≤ a n := fun n ↦ (hw0.two_le_and_rem_mem h0 h1 n).1
  have hrem : ∀ n, 0 < θ - partialInvSum b n ∧ θ - partialInvSum b n ≤ 1 :=
    fun n ↦ (hw0.two_le_and_rem_mem h0 h1 n).2.2
  have hmono : Monotone a := hw0.monotone_a h0 h1
  have hsum_tendsto : Tendsto (partialInvSum b) atTop (nhds θ) :=
    (hasSum_iff_tendsto_nat_of_nonneg (f := fun n ↦ (1 : ℝ) / b n)
      (fun _ ↦ by positivity) θ).mp hb.2.1
  have ha_top : Tendsto a atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K ↦ ?_
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_tendsto (1 / ((K : ℝ) + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, abs_of_nonpos (by linarith [(hrem n).1]), neg_sub] at hdist
    have hinv_a : (1 : ℝ) / a n < 1 / ((K : ℝ) + 1) := by
      have := (ha n) ▸ inv_greedyDenom_lt (hrem n).1
      linarith
    have ha_pos : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by have := h2 n; omega)
    have hlt_real : (K : ℝ) + 1 < a n := (one_div_lt_one_div ha_pos hKpos).mp hinv_a
    have hlt_nat : K + 1 ≤ a n := Nat.le_of_lt (by exact_mod_cast hlt_real)
    omega
  exact ⟨h2, hmono, ha_top, hrem⟩

/-- Proposition 3.2: let $(b_n)$ be a weak greedy approximation of
$\theta \in (0, 1]$ and $a_n = G(\theta - \sum_{i < n} 1 / b_i)$. Then $\{n : b_n / a_n \le t\}$ is
finite for all $t \ge 1$ if and only if $\lim_{n \to \infty} a_{n+1} / a_n = 1$. -/
theorem not_producedByWgaa_iff_tendsto_ratio_one {θ : ℝ} {a b : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hb : IsWeakGreedyApprox θ b) (ha : ∀ n, a n = greedyDenom (θ - partialInvSum b n)) :
    (∀ t ≥ 1, {n : ℕ | (b n : ℝ) / a n ≤ t}.Finite) ↔
      Tendsto (fun n ↦ (a (n + 1) : ℝ) / a n) atTop (nhds 1) := by
  rcases weakGreedyApprox_a_props h0 h1 hb ha with ⟨h2, hmono, ha_top, hrem⟩
  constructor
  · intro hfin
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε + 1)
    have hM2 : 2 ≤ M := by
      have : (1 : ℝ) < M := by linarith [show 0 < 2 / ε by positivity]
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      linarith
    have hfinM : {n : ℕ | (b n : ℝ) / a n ≤ (M : ℝ)}.Finite :=
      hfin M (by exact_mod_cast (show 1 ≤ M by omega))
    obtain ⟨N₁, hN₁⟩ := hfinM.bddAbove
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    obtain ⟨N₃, hN₃⟩ := tendsto_atTop_atTop.mp ha_top N₂
    refine ⟨max (N₁ + 1) N₃, fun n hn ↦ ?_⟩
    have hn1 : N₁ < n := Nat.lt_of_succ_le (le_trans (le_max_left _ _) hn)
    have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
    have han_pos : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by have := h2 n; omega)
    have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast hb.1 n
    have hnot_mem : n ∉ {k : ℕ | (b k : ℝ) / a k ≤ (M : ℝ)} := fun hmem ↦
      not_lt_of_ge (hN₁ hmem) hn1
    simp only [mem_ofPred_eq, not_le] at hnot_mem
    have hbn_gt : (M : ℝ) * a n < b n := (lt_div_iff₀ han_pos).mp hnot_mem
    have hinv := wgaa_inv_between hrem ha n
    have hinv_b : (1 : ℝ) / b n < (1 : ℝ) / ((M : ℝ) * a n) :=
      (one_div_lt_one_div hbn_pos (mul_pos hM_pos han_pos)).mpr hbn_gt
    have hasucc1 : 0 < (a (n + 1) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ a (n + 1) := by exact_mod_cast h2 (n + 1)
      linarith
    have hstep1 : ((M : ℝ) - 1) / ((M : ℝ) * a n) < (1 : ℝ) / ((a (n + 1) : ℝ) - 1) := by
      have hdiff : (1 : ℝ) / a n - (1 : ℝ) / ((M : ℝ) * a n) =
          ((M : ℝ) - 1) / ((M : ℝ) * a n) := by
        field_simp
      linarith [hinv.1]
    have hstep2 : (a (n + 1) : ℝ) / a n < (M : ℝ) / ((M : ℝ) - 1) + 1 / (a n : ℝ) := by
      have hcross := (div_lt_div_iff₀ (mul_pos hM_pos han_pos) hasucc1).mp hstep1
      rw [div_lt_iff₀ han_pos, add_mul, one_div_mul_eq_div, div_self han_pos.ne',
        div_mul_eq_mul_div, div_add_one hM1_pos.ne', lt_div_iff₀ hM1_pos]
      nlinarith
    have hM_bound : (M : ℝ) / ((M : ℝ) - 1) < 1 + ε / 2 := by
      rw [div_lt_iff₀ hM1_pos]
      have : 2 < ε * ((M : ℝ) - 1) := by
        have := (div_lt_iff₀ hε).mp (show 2 / ε < (M : ℝ) - 1 by linarith)
        linarith
      linarith
    have ha_bound : 1 / (a n : ℝ) < ε / 2 := by
      have hN2_le : (N₂ : ℝ) ≤ a n := by exact_mod_cast hN₃ n hn3
      rw [div_lt_iff₀ han_pos]
      have : 2 < ε * (N₂ : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN₂
        linarith
      nlinarith
    have hge1 : (1 : ℝ) ≤ (a (n + 1) : ℝ) / a n :=
      (one_le_div han_pos).mpr (by exact_mod_cast hmono (Nat.le_succ n))
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  · intro hlim
    by_contra hnot
    push Not at hnot
    obtain ⟨t, ht, hinf⟩ := hnot
    let A : Set ℕ := {n : ℕ | (b n : ℝ) / a n ≤ t}
    have hA : A.Infinite := hinf
    rcases eq_or_lt_of_le ht with rfl | ht_gt
    · obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
      obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp ha_top 3
      obtain ⟨n, hnA, hn_gt⟩ := hA.exists_gt (max N₁ N₂)
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn_gt.le
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn_gt.le
      have han3 : 3 ≤ a n := hN₂ n hn2
      have han_pos : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by omega)
      have hasucc_pos : (0 : ℝ) < a (n + 1) := by
        exact_mod_cast (show 0 < a (n + 1) by have := h2 (n + 1); omega)
      have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast hb.1 n
      have hbn_le : (b n : ℝ) ≤ a n := by
        have := (div_le_iff₀ han_pos).mp hnA
        linarith
      have hinv := wgaa_inv_between hrem ha n
      have han1_pos : (0 : ℝ) < (a n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ a n := by exact_mod_cast han3
        linarith
      have hlt1 : (1 : ℝ) / a (n + 1) < (1 : ℝ) / ((a n : ℝ) * ((a n : ℝ) - 1)) := by
        have h1' : (1 : ℝ) / a n ≤ (1 : ℝ) / b n := one_div_le_one_div_of_le hbn_pos hbn_le
        have h2' : (1 : ℝ) / ((a n : ℝ) - 1) - (1 : ℝ) / a n =
            (1 : ℝ) / ((a n : ℝ) * ((a n : ℝ) - 1)) := by
          field_simp
          ring
        linarith [hinv.2]
      have hgt_prod : (a n : ℝ) * ((a n : ℝ) - 1) < a (n + 1) :=
        (one_div_lt_one_div hasucc_pos (mul_pos han_pos han1_pos)).mp hlt1
      have hdist := hN₁ n hn1
      rw [Real.dist_eq, abs_of_nonneg (by
        have : (1 : ℝ) ≤ (a (n + 1) : ℝ) / a n :=
          (one_le_div han_pos).mpr (by exact_mod_cast hmono (Nat.le_succ n))
        linarith)] at hdist
      have hlt2 : (a (n + 1) : ℝ) < 2 * a n := by
        have := (div_lt_iff₀ han_pos).mp (by linarith : (a (n + 1) : ℝ) / a n < 2)
        linarith
      have han_ge3 : (3 : ℝ) ≤ a n := by exact_mod_cast han3
      nlinarith
    · have ht_pos : 0 < t := by linarith
      have ht1 : 0 < t - 1 := by linarith
      let δ : ℝ := 1 / (1 - 1 / (2 * t)) - 1
      have hden_pos : 0 < 1 - 1 / (2 * t) := by
        have : 1 / (2 * t) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        rw [sub_pos, one_lt_div hden_pos]
        have : 0 < 1 / (2 * t) := by positivity
        linarith
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim δ hδ_pos
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (2 * t + 1) (t / (t - 1) + 1))
      obtain ⟨N₃, hN₃⟩ := tendsto_atTop_atTop.mp ha_top N₂
      obtain ⟨n, hnA, hn_gt⟩ := hA.exists_gt (max N₁ N₃)
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn_gt.le
      have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn_gt.le
      have han_pos : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by have := h2 n; omega)
      have hasucc_pos : (0 : ℝ) < a (n + 1) := by
        exact_mod_cast (show 0 < a (n + 1) by have := h2 (n + 1); omega)
      have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast hb.1 n
      have hbn_le : (b n : ℝ) ≤ t * a n := (div_le_iff₀ han_pos).mp hnA
      have han_gt : max (2 * t + 1) (t / (t - 1) + 1) < a n := by
        have : (N₂ : ℝ) ≤ a n := by exact_mod_cast hN₃ n hn3
        linarith
      have han_gt_2t : 2 * t + 1 < a n := lt_of_le_of_lt (le_max_left _ _) han_gt
      have han_gt_tr : t / (t - 1) + 1 < a n := lt_of_le_of_lt (le_max_right _ _) han_gt
      have han1_pos : (0 : ℝ) < (a n : ℝ) - 1 := by linarith
      have hinv := wgaa_inv_between hrem ha n
      have hlt1 : (1 : ℝ) / a (n + 1) < (1 : ℝ) / ((a n : ℝ) - 1) - (1 : ℝ) / (t * a n) := by
        have h1' : (1 : ℝ) / (t * a n) ≤ (1 : ℝ) / b n :=
          one_div_le_one_div_of_le hbn_pos hbn_le
        linarith [hinv.2]
      have hdiff_eq : (1 : ℝ) / ((a n : ℝ) - 1) - (1 : ℝ) / (t * a n) =
          ((t - 1) * (a n : ℝ) + 1) / (t * a n * ((a n : ℝ) - 1)) := by
        field_simp
        ring
      rw [hdiff_eq] at hlt1
      have hnum_pos : 0 < (t - 1) * (a n : ℝ) + 1 := by nlinarith
      have hcross :=
        (div_lt_div_iff₀ hasucc_pos (mul_pos (mul_pos ht_pos han_pos) han1_pos)).mp hlt1
      have hratio_gt : 1 / (1 - 1 / (2 * t)) < (a (n + 1) : ℝ) / a n := by
        rw [div_lt_div_iff₀ hden_pos han_pos]
        have hpos_mult : 0 < 2 * t * ((t - 1) * (a n : ℝ) + 1) := by positivity
        refine lt_of_mul_lt_mul_right ?_ hpos_mult.le
        have h2t_ne : 2 * t ≠ 0 := by linarith
        have h1' : (1 - 1 / (2 * t)) * (2 * t) = 2 * t - 1 := by field_simp
        have hstep1 :
            (2 * t - 1) * (t * (a n : ℝ) * ((a n : ℝ) - 1)) <
              (2 * t - 1) * (((t - 1) * (a n : ℝ) + 1) * a (n + 1)) :=
          mul_lt_mul_of_pos_left (by linarith) (by linarith)
        have hstep2 :
            1 * (a n : ℝ) * (2 * t * ((t - 1) * (a n : ℝ) + 1)) <
              (2 * t - 1) * (t * (a n : ℝ) * ((a n : ℝ) - 1)) := by
          have hid :
              (2 * t - 1) * (t * (a n : ℝ) * ((a n : ℝ) - 1)) -
                1 * (a n : ℝ) * (2 * t * ((t - 1) * (a n : ℝ) + 1)) =
                t * (a n : ℝ) * ((a n : ℝ) - (2 * t + 1)) := by ring
          have hpos_diff : 0 < t * (a n : ℝ) * ((a n : ℝ) - (2 * t + 1)) :=
            mul_pos (mul_pos ht_pos han_pos) (by linarith)
          linarith
        calc
          1 * (a n : ℝ) * (2 * t * ((t - 1) * (a n : ℝ) + 1))
              < (2 * t - 1) * (t * (a n : ℝ) * ((a n : ℝ) - 1)) := hstep2
          _ < (2 * t - 1) * (((t - 1) * (a n : ℝ) + 1) * a (n + 1)) := hstep1
          _ = (a (n + 1) : ℝ) * (1 - 1 / (2 * t)) * (2 * t * ((t - 1) * (a n : ℝ) + 1)) := by
            calc
              (2 * t - 1) * (((t - 1) * (a n : ℝ) + 1) * a (n + 1))
                  = (a (n + 1) : ℝ) * ((2 * t - 1) * ((t - 1) * (a n : ℝ) + 1)) := by ring
              _ = (a (n + 1) : ℝ) * (((1 - 1 / (2 * t)) * (2 * t)) *
                    ((t - 1) * (a n : ℝ) + 1)) := by rw [h1']
              _ = (a (n + 1) : ℝ) * (1 - 1 / (2 * t)) *
                    (2 * t * ((t - 1) * (a n : ℝ) + 1)) := by ring
      have hdist := hN₁ n hn1
      rw [Real.dist_eq, abs_of_nonneg (by
        have : (1 : ℝ) ≤ (a (n + 1) : ℝ) / a n :=
          (one_le_div han_pos).mpr (by exact_mod_cast hmono (Nat.le_succ n))
        linarith)] at hdist
      dsimp [δ] at hdist
      linarith

/-- Corollary 3.3: let $(b_n)$ be a weak greedy approximation of $\theta \in (0, 1]$
and $a_n = G(\theta - \sum_{i < n} 1 / b_i)$. Then $(a_n)$ and $(b_n)$ are obtained from the WGAA
if and only if there exists $\varepsilon > 0$ such that $a_{n+1} > (1 + \varepsilon) a_n$
infinitely often. -/
theorem producedByWgaa_iff_frequently_ratio_gt {θ : ℝ} {a b : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hb : IsWeakGreedyApprox θ b) (ha : ∀ n, a n = greedyDenom (θ - partialInvSum b n)) :
    IsProducedByWgaa θ a b ↔
      ∃ ε > 0, ∃ᶠ n in atTop, (1 + ε) * (a n : ℝ) < a (n + 1) := by
  rcases weakGreedyApprox_a_props h0 h1 hb ha with ⟨h2, hmono, _, _⟩
  have hprod_iff : IsProducedByWgaa θ a b ↔
      ¬ ∀ t ≥ 1, {n : ℕ | (b n : ℝ) / a n ≤ t}.Finite := by
    constructor
    · rintro ⟨t, ht, Λ, hΛ, hw⟩ hall
      have hsub : Λ ⊆ {n : ℕ | (b n : ℝ) / a n ≤ t} := by
        intro n hn
        have han_pos : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by have := h2 n; omega)
        exact (div_le_iff₀ han_pos).mpr (hw.2.2 n hn)
      exact hΛ ((hall t ht).subset hsub)
    · intro hnot
      push Not at hnot
      obtain ⟨t, ht, hinf⟩ := hnot
      refine ⟨t, ht, {n : ℕ | (b n : ℝ) / a n ≤ t}, hinf, ha, fun n ↦ (ha n) ▸ hb.2.2 n, ?_⟩
      intro n hn
      have han_pos : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by have := h2 n; omega)
      exact (div_le_iff₀ han_pos).mp hn
  rw [hprod_iff, not_producedByWgaa_iff_tendsto_ratio_one h0 h1 hb ha]
  constructor
  · intro hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    refine ⟨ε / 2, half_pos hε, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
    obtain ⟨n, hnN, hdist⟩ := hfreq N
    refine ⟨n, hnN, ?_⟩
    have han_pos : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by have := h2 n; omega)
    have hge1 : (1 : ℝ) ≤ (a (n + 1) : ℝ) / a n :=
      (one_le_div han_pos).mpr (by exact_mod_cast hmono (Nat.le_succ n))
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdist
    exact (lt_div_iff₀ han_pos).mp (by linarith)
  · rintro ⟨ε, hε, hfreq⟩ hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    obtain ⟨n, hnN, hlt⟩ := Filter.frequently_atTop.mp hfreq N
    have han_pos : (0 : ℝ) < a n := by
      exact_mod_cast (show 0 < a n by have := h2 n; omega)
    have hratio : 1 + ε < (a (n + 1) : ℝ) / a n :=
      (lt_div_iff₀ han_pos).mpr hlt
    have hdist := hN n hnN
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdist
    linarith

/-- Remark 3.4: if $\sum_{n=0}^\infty 1 / b_n < \theta$ with $b_n \ge 1$,
then $a_n := G(\theta - \sum_{i < n} 1 / b_i)$ is bounded by
$G(\theta - \sum_{n=0}^\infty 1 / b_n)$, $\lim_{n \to \infty} a_{n+1} / a_n = 1$,
and $\{n : b_n / a_n \le t\}$ is finite for every $t \ge 1$. -/
theorem strict_underapprox_ratio_tendsto_one {θ : ℝ} {b : ℕ → ℕ}
    (hb : ∀ n, 1 ≤ b n) (hsumm : Summable (fun n ↦ (1 : ℝ) / b n))
    (hlt : ∑' n, (1 : ℝ) / b n < θ) :
    let a := fun n ↦ greedyDenom (θ - partialInvSum b n)
    (∀ n, a n ≤ greedyDenom (θ - ∑' n, (1 : ℝ) / b n)) ∧
      Tendsto (fun n ↦ (a (n + 1) : ℝ) / a n) atTop (nhds 1) ∧
      ∀ t ≥ 1, {n : ℕ | (b n : ℝ) / a n ≤ t}.Finite := by
  intro a
  have hsum := hsumm.hasSum
  have hc_pos : 0 < θ - ∑' n, (1 : ℝ) / b n := by linarith
  have hpart_le : ∀ n, partialInvSum b n ≤ ∑' n, (1 : ℝ) / b n := fun n ↦
    sum_le_hasSum (Finset.range n) (fun _ _ ↦ by positivity) hsum
  have hbdd : ∀ n, a n ≤ greedyDenom (θ - ∑' n, (1 : ℝ) / b n) := fun n ↦
    greedyDenom_anti hc_pos (by linarith [hpart_le n])
  have hmono : Monotone a := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hrem_pos : 0 < θ - partialInvSum b (n + 1) := by linarith [hpart_le (n + 1)]
    refine greedyDenom_anti hrem_pos ?_
    rw [partialInvSum_succ]
    have : (0 : ℝ) ≤ (1 : ℝ) / b n := by positivity
    linarith
  have hconst : ∃ N, ∀ n ≥ N, a n = a N := by
    by_contra hnot
    push Not at hnot
    have hstep : ∀ k : ℕ, ∃ N, a 0 + k ≤ a N := by
      intro k
      induction k with
      | zero => exact ⟨0, le_rfl⟩
      | succ k ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨M, hMN, hne⟩ := hnot N
        have hlt_a : a N < a M := lt_of_le_of_ne (hmono hMN) hne.symm
        exact ⟨M, by omega⟩
    obtain ⟨N, hN⟩ := hstep (greedyDenom (θ - ∑' n, (1 : ℝ) / b n) + 1)
    have := hbdd N
    omega
  obtain ⟨N, hN⟩ := hconst
  have hratio : Tendsto (fun n ↦ (a (n + 1) : ℝ) / a n) atTop (nhds 1) := by
    rw [tendsto_atTop']
    intro U hU
    refine ⟨N, fun n hn ↦ ?_⟩
    have haN_pos : (0 : ℝ) < a N := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_greedyDenom _)
    have h1 : a n = a N := hN n hn
    have h2 : a (n + 1) = a N := hN (n + 1) (Nat.le_succ_of_le hn)
    have hdiv1 : (a (n + 1) : ℝ) / a n = 1 := by
      rw [h1, h2]
      exact div_self haN_pos.ne'
    simpa [hdiv1] using mem_of_mem_nhds hU
  have hinv_tendsto : Tendsto (fun n ↦ (1 : ℝ) / b n) atTop (nhds 0) :=
    hsumm.tendsto_atTop_zero
  have hfin : ∀ t ≥ 1, {n : ℕ | (b n : ℝ) / a n ≤ t}.Finite := by
    intro t ht
    let M : ℕ := greedyDenom (θ - ∑' n, (1 : ℝ) / b n)
    have hM_pos : (0 : ℝ) < M := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_greedyDenom _)
    have ht_pos : 0 < t := by linarith
    have hev : ∀ᶠ n in atTop, (1 : ℝ) / b n < 1 / (t * M) :=
      hinv_tendsto.eventually (gt_mem_nhds (by positivity))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine (Finset.range K).finite_toSet.subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have ha_pos : (0 : ℝ) < a n := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_greedyDenom _)
    have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast hb n
    have hbn_le : (b n : ℝ) ≤ t * M := by
      calc
        (b n : ℝ) ≤ t * a n := (div_le_iff₀ ha_pos).mp hn
        _ ≤ t * M := mul_le_mul_of_nonneg_left (by exact_mod_cast hbdd n) ht_pos.le
    have hinv_ge : 1 / (t * M) ≤ (1 : ℝ) / b n := one_div_le_one_div_of_le hbn_pos hbn_le
    linarith [hK n hge]
  exact ⟨hbdd, hratio, hfin⟩

/-- Helper lemma for Theorem 3.5: an unbounded sequence in $\mathbb{N}$ has infinitely
many forward jumps $a_k < a_{k+1}$. -/
private lemma exists_jump_ge {a : ℕ → ℕ} (ha_top : Tendsto a atTop atTop)
    (N : ℕ) : ∃ k, N ≤ k ∧ a k < a (k + 1) := by
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp ha_top (a N + 1)
  let K : ℕ := max N M
  have hNK : N ≤ K := le_max_left N M
  have ha_lt : a N < a K := Nat.lt_of_succ_le (hM K (le_max_right N M))
  suffices ∀ d : ℕ, ∀ m, m + d = K → a m < a K → ∃ k, m ≤ k ∧ k < K ∧ a k < a (k + 1) by
    obtain ⟨k, hmk, _, hjump⟩ := this (K - N) N (Nat.add_sub_of_le hNK) ha_lt
    exact ⟨k, hmk, hjump⟩
  intro d
  induction d with
  | zero =>
    intro m hm hlt
    rw [Nat.add_zero] at hm
    subst hm
    exact (Nat.lt_irrefl _ hlt).elim
  | succ d ih =>
    intro m hm hlt
    by_cases hstep : a m < a (m + 1)
    · exact ⟨m, le_rfl, by omega, hstep⟩
    · have hle : a (m + 1) ≤ a m := Nat.not_lt.mp hstep
      have hlt' : a (m + 1) < a K := lt_of_le_of_lt hle hlt
      obtain ⟨k, hmk, hkK, hjump⟩ := ih (m + 1) (by omega) hlt'
      exact ⟨k, by omega, hkK, hjump⟩

/-- Strictly increasing sequence enumerating the jump indices $\{k : a_k < a_{k+1}\}$. -/
private noncomputable def jumpSeq {a : ℕ → ℕ} (ha_top : Tendsto a atTop atTop) : ℕ → ℕ
  | 0 => Nat.find (exists_jump_ge ha_top 0)
  | j + 1 => Nat.find (exists_jump_ge ha_top (jumpSeq ha_top j + 1))

private lemma jumpSeq_strictMono {a : ℕ → ℕ} (ha_top : Tendsto a atTop atTop) :
    StrictMono (jumpSeq ha_top) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hspec := (Nat.find_spec (exists_jump_ge ha_top (jumpSeq ha_top j + 1))).1
  change jumpSeq ha_top j + 1 ≤ jumpSeq ha_top (j + 1) at hspec
  omega

private lemma jumpSeq_lt_succ {a : ℕ → ℕ} (ha_top : Tendsto a atTop atTop) (j : ℕ) :
    a (jumpSeq ha_top j) < a (jumpSeq ha_top j + 1) := by
  cases j with
  | zero => exact (Nat.find_spec (exists_jump_ge ha_top 0)).2
  | succ j => exact (Nat.find_spec (exists_jump_ge ha_top (jumpSeq ha_top j + 1))).2

private lemma jumpSeq_a_strictMono {a : ℕ → ℕ} (ha_mono : Monotone a)
    (ha_top : Tendsto a atTop atTop) : StrictMono (fun j ↦ a (jumpSeq ha_top j)) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hstep : jumpSeq ha_top j + 1 ≤ jumpSeq ha_top (j + 1) :=
    jumpSeq_strictMono ha_top (Nat.lt_succ_self j)
  exact lt_of_lt_of_le (jumpSeq_lt_succ ha_top j) (ha_mono hstep)

private lemma no_jump_before_zero {a : ℕ → ℕ} (ha_mono : Monotone a)
    (ha_top : Tendsto a atTop atTop) {m : ℕ} (hm : m ≤ jumpSeq ha_top 0) :
    a m = a (jumpSeq ha_top 0) := by
  have hstep : ∀ d k, k + d ≤ jumpSeq ha_top 0 → a k = a (k + d) := by
    intro d
    induction d with
    | zero => intro k _; simp
    | succ d ih =>
      intro k hkd
      have hlt : k + d < jumpSeq ha_top 0 := by omega
      have hnot : ¬ (0 ≤ k + d ∧ a (k + d) < a (k + d + 1)) :=
        Nat.find_min (exists_jump_ge ha_top 0) hlt
      have heq : a (k + d + 1) = a (k + d) :=
        Nat.le_antisymm (Nat.not_lt.mp fun h ↦ hnot ⟨Nat.zero_le _, h⟩) (ha_mono (Nat.le_succ _))
      rw [← Nat.add_assoc, heq]
      exact ih k (by omega)
  simpa [Nat.add_sub_of_le hm] using hstep (jumpSeq ha_top 0 - m) m (by omega)

private lemma no_jump_between {a : ℕ → ℕ} (ha_mono : Monotone a)
    (ha_top : Tendsto a atTop atTop) (j : ℕ) {m : ℕ}
    (hm1 : jumpSeq ha_top j < m) (hm2 : m ≤ jumpSeq ha_top (j + 1)) :
    a m = a (jumpSeq ha_top (j + 1)) := by
  have hstep : ∀ d k, jumpSeq ha_top j < k → k + d ≤ jumpSeq ha_top (j + 1) →
      a k = a (k + d) := by
    intro d
    induction d with
    | zero => intro k _ _; simp
    | succ d ih =>
      intro k hk1 hkd
      have hlt : k + d < jumpSeq ha_top (j + 1) := by omega
      have hnot : ¬ (jumpSeq ha_top j + 1 ≤ k + d ∧ a (k + d) < a (k + d + 1)) :=
        Nat.find_min (exists_jump_ge ha_top (jumpSeq ha_top j + 1)) hlt
      have heq : a (k + d + 1) = a (k + d) :=
        Nat.le_antisymm (Nat.not_lt.mp fun h ↦ hnot ⟨by omega, h⟩) (ha_mono (Nat.le_succ _))
      rw [← Nat.add_assoc, heq]
      exact ih k hk1 (by omega)
  simpa [Nat.add_sub_of_le hm2] using
    hstep (jumpSeq ha_top (j + 1) - m) m hm1 (by omega)

/-- Index $j$ of the unique jump block containing $m$. -/
private noncomputable def blockIdx {n : ℕ → ℕ} (hn : StrictMono n) (m : ℕ) : ℕ :=
  Nat.find (show ∃ j, m ≤ n j from ⟨m, hn.id_le m⟩)

private lemma le_n_blockIdx {n : ℕ → ℕ} (hn : StrictMono n) (m : ℕ) :
    m ≤ n (blockIdx hn m) :=
  Nat.find_spec (show ∃ j, m ≤ n j from ⟨m, hn.id_le m⟩)

private lemma blockIdx_eq_zero_iff {n : ℕ → ℕ} (hn : StrictMono n) (m : ℕ) :
    blockIdx hn m = 0 ↔ m ≤ n 0 := by
  constructor
  · intro h
    have := le_n_blockIdx hn m
    rwa [h] at this
  · intro h
    exact Nat.le_zero.mp (Nat.find_min' (show ∃ j, m ≤ n j from ⟨m, hn.id_le m⟩) h)

private lemma blockIdx_eq_succ_iff {n : ℕ → ℕ} (hn : StrictMono n) (m j : ℕ) :
    blockIdx hn m = j + 1 ↔ n j < m ∧ m ≤ n (j + 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hmin : blockIdx hn m ≤ j :=
        Nat.find_min' (show ∃ k, m ≤ n k from ⟨m, hn.id_le m⟩) hle
      rw [h] at hmin
      exact Nat.not_succ_le_self j hmin
    · have := le_n_blockIdx hn m
      rwa [h] at this
  · rintro ⟨hgt, hle⟩
    have hle' : blockIdx hn m ≤ j + 1 :=
      Nat.find_min' (show ∃ k, m ≤ n k from ⟨m, hn.id_le m⟩) hle
    have hgt' : j < blockIdx hn m := by
      by_contra hle''
      push Not at hle''
      have hmn := le_trans (le_n_blockIdx hn m) (hn.monotone hle'')
      exact not_lt_of_ge hmn hgt
    omega

private lemma blockIdx_n {n : ℕ → ℕ} (hn : StrictMono n) (j : ℕ) :
    blockIdx hn (n j) = j := by
  cases j with
  | zero => exact (blockIdx_eq_zero_iff hn (n 0)).mpr le_rfl
  | succ j => exact (blockIdx_eq_succ_iff hn (n (j + 1)) j).mpr ⟨hn (Nat.lt_succ_self j), le_rfl⟩

/-- Step-1 denominator choice $c_j$ at jump index $n_j$ in Theorem 3.5. -/
private noncomputable def jumpDenomChoice (a n : ℕ → ℕ) (j : ℕ) : ℕ :=
  ⌈((a (n j) : ℝ) * (a (n (j + 1)) : ℝ)) /
    ((a (n (j + 1)) : ℝ) - (a (n j) : ℝ))⌉₊ - 1

private lemma jumpDenomChoice_bounds {a n : ℕ → ℕ} (ha_n_ge2 : ∀ j, 2 ≤ a (n j))
    (ha_n_strict : StrictMono (fun j ↦ a (n j))) (j : ℕ) :
    1 ≤ jumpDenomChoice a n j ∧
      (1 : ℝ) / a (n j) - (1 : ℝ) / a (n (j + 1)) < (1 : ℝ) / jumpDenomChoice a n j ∧
      (1 : ℝ) / jumpDenomChoice a n j <
        (1 : ℝ) / ((a (n j) : ℝ) - 1) - (1 : ℝ) / ((a (n (j + 1)) : ℝ) - 1) := by
  have hxj : 2 ≤ a (n j) := ha_n_ge2 j
  have hyj : a (n j) + 1 ≤ a (n (j + 1)) := ha_n_strict (Nat.lt_succ_self j)
  have hx : (2 : ℝ) ≤ a (n j) := by exact_mod_cast hxj
  have hy : (a (n j) : ℝ) + 1 ≤ a (n (j + 1)) := by exact_mod_cast hyj
  have hx_pos : (0 : ℝ) < a (n j) := by linarith
  have hy_pos : (0 : ℝ) < a (n (j + 1)) := by linarith
  have hyx_pos : (0 : ℝ) < (a (n (j + 1)) : ℝ) - (a (n j) : ℝ) := by linarith
  let q : ℝ := ((a (n j) : ℝ) * (a (n (j + 1)) : ℝ)) /
    ((a (n (j + 1)) : ℝ) - (a (n j) : ℝ))
  have hq_pos : 0 < q := by dsimp [q]; exact div_pos (mul_pos hx_pos hy_pos) hyx_pos
  have hq_gt : (2 : ℝ) < q := by
    dsimp [q]
    rw [lt_div_iff₀ hyx_pos]
    nlinarith
  have hceil_ge3 : 3 ≤ ⌈q⌉₊ := by
    have h1 : (2 : ℝ) < (⌈q⌉₊ : ℝ) := lt_of_lt_of_le hq_gt (Nat.le_ceil q)
    have h2 : 2 < ⌈q⌉₊ := by exact_mod_cast h1
    omega
  have hc_eq : jumpDenomChoice a n j = ⌈q⌉₊ - 1 := rfl
  have hc_ge2 : 2 ≤ jumpDenomChoice a n j := by omega
  have hc_pos : (0 : ℝ) < jumpDenomChoice a n j := by
    exact_mod_cast (show 0 < jumpDenomChoice a n j by omega)
  have hc_cast : (jumpDenomChoice a n j : ℝ) = (⌈q⌉₊ : ℝ) - 1 := by
    rw [hc_eq]
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ ⌈q⌉₊ by omega)
  have hc_lt_q : (jumpDenomChoice a n j : ℝ) < q := by
    rw [hc_cast]
    linarith [Nat.ceil_lt_add_one hq_pos.le]
  have hx1_pos : (0 : ℝ) < (a (n j) : ℝ) - 1 := by linarith
  have hy1_pos : (0 : ℝ) < (a (n (j + 1)) : ℝ) - 1 := by linarith
  let low : ℝ := (((a (n j) : ℝ) - 1) * ((a (n (j + 1)) : ℝ) - 1)) /
    ((a (n (j + 1)) : ℝ) - (a (n j) : ℝ))
  have hlow_pos : 0 < low := by dsimp [low]; exact div_pos (mul_pos hx1_pos hy1_pos) hyx_pos
  have hq_sub_low : q - low =
      1 + (2 * (a (n j) : ℝ) - 1) / ((a (n (j + 1)) : ℝ) - (a (n j) : ℝ)) := by
    dsimp [q, low]
    field_simp
    ring
  have hlow_lt_c : low < (jumpDenomChoice a n j : ℝ) := by
    have hpos_extra : 0 < (2 * (a (n j) : ℝ) - 1) / ((a (n (j + 1)) : ℝ) - (a (n j) : ℝ)) :=
      div_pos (by linarith) hyx_pos
    have hceil_ge : q ≤ (⌈q⌉₊ : ℝ) := Nat.le_ceil q
    linarith
  refine ⟨by omega, ?_, ?_⟩
  · have hq_inv : 1 / q = (1 : ℝ) / a (n j) - (1 : ℝ) / a (n (j + 1)) := by
      dsimp [q]; field_simp
    rw [← hq_inv]
    exact (one_div_lt_one_div hq_pos hc_pos).mpr hc_lt_q
  · have hlow_inv : 1 / low =
        (1 : ℝ) / ((a (n j) : ℝ) - 1) - (1 : ℝ) / ((a (n (j + 1)) : ℝ) - 1) := by
      dsimp [low]; field_simp; ring
    rw [← hlow_inv]
    exact (one_div_lt_one_div hc_pos hlow_pos).mpr hlow_lt_c

private lemma jumpDenomChoice_summable_and_tail {a n : ℕ → ℕ} (ha_n_ge2 : ∀ j, 2 ≤ a (n j))
    (ha_n_strict : StrictMono (fun j ↦ a (n j))) :
    Summable (fun j ↦ (1 : ℝ) / jumpDenomChoice a n j) ∧
      ∀ j, (1 : ℝ) / a (n j) < ∑' i, (1 : ℝ) / jumpDenomChoice a n (j + i) ∧
        ∑' i, (1 : ℝ) / jumpDenomChoice a n (j + i) < (1 : ℝ) / ((a (n j) : ℝ) - 1) := by
  let c := jumpDenomChoice a n
  have hcb := jumpDenomChoice_bounds ha_n_ge2 ha_n_strict
  have hc_summ : Summable (fun j ↦ (1 : ℝ) / c j) := by
    have hbdd : BddAbove (Set.range (fun K ↦ ∑ j ∈ Finset.range K, (1 : ℝ) / c j)) := by
      refine ⟨(1 : ℝ) / ((a (n 0) : ℝ) - 1), ?_⟩
      rintro _ ⟨K, rfl⟩
      have hle_tel : ∑ j ∈ Finset.range K, (1 : ℝ) / c j ≤
          (1 : ℝ) / ((a (n 0) : ℝ) - 1) - (1 : ℝ) / ((a (n K) : ℝ) - 1) := by
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ]; linarith [(hcb K).2.2]
      have hposK : 0 ≤ (1 : ℝ) / ((a (n K) : ℝ) - 1) := by
        have : (2 : ℝ) ≤ a (n K) := by exact_mod_cast ha_n_ge2 K
        exact div_nonneg zero_le_one (by linarith)
      linarith
    have hlim := tendsto_atTop_ciSup (fun m₁ m₂ h12 ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h12) (fun _ _ _ ↦ by positivity))
      hbdd
    exact ⟨_, (hasSum_iff_tendsto_nat_of_nonneg (f := fun j ↦ (1 : ℝ) / c j)
      (fun _ ↦ by positivity) _).mpr hlim⟩
  refine ⟨hc_summ, fun j ↦ ?_⟩
  have hshift : Summable (fun i ↦ (1 : ℝ) / c (j + i)) := by
    simpa [add_comm] using (summable_nat_add_iff j).mpr hc_summ
  have hlow_sum : ∀ K : ℕ,
      (1 : ℝ) / a (n j) - (1 : ℝ) / a (n (j + K)) ≤ ∑ i ∈ Finset.range K, (1 : ℝ) / c (j + i) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, show j + (K + 1) = (j + K) + 1 by omega]
      linarith [(hcb (j + K)).2.1]
  have hhigh_sum : ∀ K : ℕ,
      ∑ i ∈ Finset.range K, (1 : ℝ) / c (j + i) ≤
        (1 : ℝ) / ((a (n j) : ℝ) - 1) - (1 : ℝ) / ((a (n (j + K)) : ℝ) - 1) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, show j + (K + 1) = (j + K) + 1 by omega]
      linarith [(hcb (j + K)).2.2]
  have hlim_tail : Tendsto (fun K ↦ ∑ i ∈ Finset.range K, (1 : ℝ) / c (j + i))
      atTop (nhds (∑' i, (1 : ℝ) / c (j + i))) :=
    (hasSum_iff_tendsto_nat_of_nonneg (f := fun i ↦ (1 : ℝ) / c (j + i))
      (fun _ ↦ by positivity) _).mp hshift.hasSum
  have htop_j : Tendsto (fun K ↦ (a (n (j + K)) : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp
        (tendsto_natCast_atTop_atTop.comp ha_n_strict.tendsto_atTop) B
      exact ⟨M, fun K hK ↦ hM (j + K) (by omega)⟩
  have hle1 : (1 : ℝ) / a (n j) ≤ ∑' i, (1 : ℝ) / c (j + i) := by
    simpa using le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htop_j)) hlim_tail
      (Eventually.of_forall hlow_sum)
  have hle2 : ∑' i, (1 : ℝ) / c (j + i) ≤ (1 : ℝ) / ((a (n j) : ℝ) - 1) := by
    simpa using le_of_tendsto_of_tendsto hlim_tail
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (htop_j.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))))
      (Eventually.of_forall hhigh_sum)
  have hshift1 : Summable (fun i ↦ (1 : ℝ) / c ((j + 1) + i)) := by
    simpa [add_comm] using (summable_nat_add_iff (j + 1)).mpr hc_summ
  have htsum_succ : ∑' i, (1 : ℝ) / c (j + i) =
      (1 : ℝ) / c j + ∑' i, (1 : ℝ) / c ((j + 1) + i) := by
    have h0 := hshift.tsum_eq_zero_add
    have hcongr : (fun i ↦ (1 : ℝ) / c (j + (i + 1))) = fun i ↦ (1 : ℝ) / c ((j + 1) + i) := by
      ext i; ring_nf
    rw [h0, hcongr, add_zero]
  have hlow_next : ∀ K, (1 : ℝ) / a (n (j + 1)) - (1 : ℝ) / a (n ((j + 1) + K)) ≤
      ∑ i ∈ Finset.range K, (1 : ℝ) / c ((j + 1) + i) := by
    intro K; induction K with | zero => simp | succ K ih =>
      rw [Finset.sum_range_succ, show (j + 1) + (K + 1) = ((j + 1) + K) + 1 by omega]
      linarith [(hcb ((j + 1) + K)).2.1]
  have hhigh_next : ∀ K, ∑ i ∈ Finset.range K, (1 : ℝ) / c ((j + 1) + i) ≤
      (1 : ℝ) / ((a (n (j + 1)) : ℝ) - 1) - (1 : ℝ) / ((a (n ((j + 1) + K)) : ℝ) - 1) := by
    intro K; induction K with | zero => simp | succ K ih =>
      rw [Finset.sum_range_succ, show (j + 1) + (K + 1) = ((j + 1) + K) + 1 by omega]
      linarith [(hcb ((j + 1) + K)).2.2]
  have hlim_t1 : Tendsto (fun K ↦ ∑ i ∈ Finset.range K, (1 : ℝ) / c ((j + 1) + i))
      atTop (nhds (∑' i, (1 : ℝ) / c ((j + 1) + i))) :=
    (hasSum_iff_tendsto_nat_of_nonneg (f := fun i ↦ (1 : ℝ) / c ((j + 1) + i))
      (fun _ ↦ by positivity) _).mp hshift1.hasSum
  have htop_j1 : Tendsto (fun K ↦ (a (n ((j + 1) + K)) : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp
        (tendsto_natCast_atTop_atTop.comp ha_n_strict.tendsto_atTop) B
      exact ⟨M, fun K hK ↦ hM ((j + 1) + K) (by omega)⟩
  have hle1_next : (1 : ℝ) / a (n (j + 1)) ≤ ∑' i, (1 : ℝ) / c ((j + 1) + i) := by
    simpa using le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htop_j1)) hlim_t1
      (Eventually.of_forall hlow_next)
  have hle2_next : ∑' i, (1 : ℝ) / c ((j + 1) + i) ≤ (1 : ℝ) / ((a (n (j + 1)) : ℝ) - 1) := by
    simpa using le_of_tendsto_of_tendsto hlim_t1
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (htop_j1.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))))
      (Eventually.of_forall hhigh_next)
  exact ⟨by linarith [(hcb j).2.1], by linarith [(hcb j).2.2]⟩

/-- Helper for Theorem 3.5: produces a baseline function
$C : \mathbb{N} \to \mathbb{N}$ such that every `offset : ℕ` yields a valid $(\theta, b)$
representation whose off-jump denominators at indices $m$ with $a_m = a_{m+1}$ equal
$C(m) + \mathrm{offset}$. -/
private lemma exists_theta_seq_of_monotone_offset {a : ℕ → ℕ} (ha_mono : Monotone a) (ha0 : 2 ≤ a 0)
    (ha_top : Tendsto a atTop atTop) :
    ∃ C : ℕ → ℕ, ∀ offset : ℕ,
      ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b : ℕ → ℕ,
        (∀ n, 1 ≤ b n) ∧
        HasSum (fun n ↦ (1 : ℝ) / b n) θ ∧
        (∀ n, a n = greedyDenom (θ - partialInvSum b n)) ∧
        ∀ m, a m = a (m + 1) → b m = C m + offset := by
  let n : ℕ → ℕ := jumpSeq ha_top
  have hn_strict : StrictMono n := jumpSeq_strictMono ha_top
  have ha_n_strict : StrictMono (fun j ↦ a (n j)) := jumpSeq_a_strictMono ha_mono ha_top
  have ha_n_ge2 : ∀ j, 2 ≤ a (n j) := fun j ↦ le_trans ha0 (ha_mono (Nat.zero_le _))
  let c : ℕ → ℕ := jumpDenomChoice a n
  have hcb := jumpDenomChoice_bounds ha_n_ge2 ha_n_strict
  obtain ⟨hc_summ, hc_tail⟩ := jumpDenomChoice_summable_and_tail ha_n_ge2 ha_n_strict
  let θ_gap : ℕ → ℝ := fun j ↦
    ((1 : ℝ) / ((a (n j) : ℝ) - 1) - ∑' i, (1 : ℝ) / c (j + i)) / 2
  have hθ_gap_pos : ∀ j, 0 < θ_gap j := fun j ↦ by
    dsimp [θ_gap]
    linarith [(hc_tail j).2]
  let gapLen : ℕ → ℕ := fun j ↦ if j = 0 then n 0 else n j - n (j - 1) - 1
  let bound : ℕ → ℝ := fun j ↦
    (Finset.range (j + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ j)⟩ fun k ↦
      (gapLen j : ℝ) * (2 : ℝ) ^ (j - k + 1) / θ_gap k
  refine ⟨fun m ↦ ⌈bound (blockIdx hn_strict m)⌉₊ + 1, fun offset ↦ ?_⟩
  let N_seq : ℕ → ℕ := fun j ↦ ⌈bound j⌉₊ + 1 + offset
  have hN_bound : ∀ j k, k ≤ j →
      (gapLen j : ℝ) / N_seq j < θ_gap k / (2 : ℝ) ^ (j - k + 1) := by
    intro j k hkj
    have hN_pos : (0 : ℝ) < N_seq j := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j - k + 1) := by positivity
    have hθ_pos : 0 < θ_gap k := hθ_gap_pos k
    have hle_sup : (gapLen j : ℝ) * (2 : ℝ) ^ (j - k + 1) / θ_gap k ≤ bound j :=
      Finset.le_sup' (fun r ↦ (gapLen j : ℝ) * (2 : ℝ) ^ (j - r + 1) / θ_gap r)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj))
    have hlt_N : bound j < (N_seq j : ℝ) := by
      dsimp [N_seq]; push_cast; linarith [Nat.le_ceil (bound j)]
    rw [div_lt_div_iff₀ hN_pos hpow_pos]
    have := (div_lt_iff₀ hθ_pos).mp (lt_of_le_of_lt hle_sup hlt_N)
    nlinarith
  let b : ℕ → ℕ := fun m ↦
    if m = n (blockIdx hn_strict m) then c (blockIdx hn_strict m) else N_seq (blockIdx hn_strict m)
  have hb_pos : ∀ m, 1 ≤ b m := fun m ↦ by
    dsimp [b]; split_ifs
    · exact (hcb _).1
    · dsimp [N_seq]; omega
  have hb_at_n : ∀ j, b (n j) = c j := fun j ↦ by
    dsimp [b]; rw [blockIdx_n hn_strict j]
    split_ifs with h
    · rfl
    · exact False.elim (h rfl)
  have hb_off_n : ∀ m, m ≠ n (blockIdx hn_strict m) → b m = N_seq (blockIdx hn_strict m) :=
    fun m hne ↦ by
      dsimp [b]
      split_ifs with h
      · exact False.elim (hne h)
      · rfl
  have hblock_sum : ∀ J : ℕ,
      partialInvSum b (n J + 1) =
        (∑ j ∈ Finset.range (J + 1), (1 : ℝ) / c j) +
          ∑ j ∈ Finset.range (J + 1), (gapLen j : ℝ) / N_seq j := by
    intro J
    induction J with
    | zero =>
      rw [partialInvSum_def, Finset.sum_range_succ, ← partialInvSum_def, hb_at_n 0]
      have hoff : partialInvSum b (n 0) = (gapLen 0 : ℝ) / N_seq 0 := by
        have hconst0 : ∀ i ∈ Finset.range (n 0), (1 : ℝ) / b i = (1 : ℝ) / N_seq 0 := by
          intro i hi; rw [Finset.mem_range] at hi
          have hblk := (blockIdx_eq_zero_iff hn_strict i).mpr hi.le
          rw [hb_off_n i (by rw [hblk]; omega), hblk]
        rw [partialInvSum_def, Finset.sum_congr rfl hconst0, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one_div]
        dsimp [gapLen]
      rw [hoff, Finset.sum_range_one, Finset.sum_range_one]; ring
    | succ J ih =>
      have hlt_n : n J < n (J + 1) := hn_strict (Nat.lt_succ_self J)
      have hsplit : Finset.range (n (J + 1) + 1) =
          Finset.range (n J + 1) ∪ Finset.Ico (n J + 1) (n (J + 1) + 1) := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (n J + 1)) (Finset.Ico (n J + 1) (n (J + 1) + 1)) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        rw [Finset.mem_range] at hm1; rw [Finset.mem_Ico] at hm2; omega
      have hico_split : Finset.Ico (n J + 1) (n (J + 1) + 1) =
          insert (n (J + 1)) (Finset.Ico (n J + 1) (n (J + 1))) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hconst_j : ∀ m ∈ Finset.Ico (n J + 1) (n (J + 1)),
          (1 : ℝ) / b m = (1 : ℝ) / N_seq (J + 1) := by
        intro m hm; rw [Finset.mem_Ico] at hm
        have hblk := (blockIdx_eq_succ_iff hn_strict m J).mpr ⟨hm.1, hm.2.le⟩
        rw [hb_off_n m (by rw [hblk]; omega), hblk]
      have hgap : gapLen (J + 1) = n (J + 1) - (n J + 1) := by
        dsimp [gapLen]
        omega
      rw [partialInvSum_def, hsplit, Finset.sum_union hdisj, ← partialInvSum_def, ih,
        hico_split, Finset.sum_insert (by simp), hb_at_n (J + 1),
        Finset.sum_congr rfl hconst_j, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        mul_one_div, ← hgap,
        Finset.sum_range_succ (fun j ↦ (1 : ℝ) / c j) (J + 1),
        Finset.sum_range_succ (fun j ↦ (gapLen j : ℝ) / N_seq j) (J + 1)]
      ring
  have hgap_summ : Summable (fun j ↦ (gapLen j : ℝ) / N_seq j) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun j ↦ (hN_bound j 0 (Nat.zero_le j)).le) ?_
    have hgeom : Summable (fun j : ℕ ↦ (θ_gap 0 / 2) * ((1 / 2 : ℝ) ^ j)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hgeom.congr fun j ↦ ?_
    simp only [Nat.sub_zero, pow_succ, one_div, inv_pow]; ring
  have hb_summ : Summable (fun m ↦ (1 : ℝ) / b m) := by
    have hbdd_sum : BddAbove (Set.range (fun M ↦ ∑ m ∈ Finset.range M, (1 : ℝ) / b m)) := by
      refine ⟨(∑' j, (1 : ℝ) / c j) + ∑' j, (gapLen j : ℝ) / N_seq j, ?_⟩
      rintro _ ⟨M, rfl⟩
      calc
        ∑ m ∈ Finset.range M, (1 : ℝ) / b m ≤ partialInvSum b (n M + 1) := by
          rw [partialInvSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ_of_le (hn_strict.id_le M))) (fun _ _ _ ↦ by positivity)
        _ = (∑ j ∈ Finset.range (M + 1), (1 : ℝ) / c j) +
              ∑ j ∈ Finset.range (M + 1), (gapLen j : ℝ) / N_seq j := hblock_sum M
        _ ≤ (∑' j, (1 : ℝ) / c j) + ∑' j, (gapLen j : ℝ) / N_seq j := by
          have h1' := sum_le_hasSum (Finset.range (M + 1)) (fun _ _ ↦ by positivity) hc_summ.hasSum
          have h2' :=
            sum_le_hasSum (Finset.range (M + 1)) (fun _ _ ↦ by positivity) hgap_summ.hasSum
          linarith
    have hlim := tendsto_atTop_ciSup (fun m₁ m₂ h12 ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h12) (fun _ _ _ ↦ by positivity))
      hbdd_sum
    exact ⟨_, (hasSum_iff_tendsto_nat_of_nonneg (f := fun m ↦ (1 : ℝ) / b m)
      (fun _ ↦ by positivity) _).mpr hlim⟩
  let θ : ℝ := ∑' m, (1 : ℝ) / b m
  have hθ_eq : θ = (∑' j, (1 : ℝ) / c j) + ∑' j, (gapLen j : ℝ) / N_seq j := by
    have hlim_b : Tendsto (fun J ↦ partialInvSum b (n J + 1)) atTop (nhds θ) :=
      ((hasSum_iff_tendsto_nat_of_nonneg (f := fun m ↦ (1 : ℝ) / b m)
        (fun _ ↦ by positivity) θ).mp hb_summ.hasSum).comp
        (tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun J hJ ↦
          le_trans hJ (Nat.le_succ_of_le (hn_strict.id_le J))⟩)
    have hlim_rhs : Tendsto
        (fun J ↦ (∑ j ∈ Finset.range (J + 1), (1 : ℝ) / c j) +
          ∑ j ∈ Finset.range (J + 1), (gapLen j : ℝ) / N_seq j)
        atTop (nhds ((∑' j, (1 : ℝ) / c j) + ∑' j, (gapLen j : ℝ) / N_seq j)) :=
      (((hasSum_iff_tendsto_nat_of_nonneg (f := fun j ↦ (1 : ℝ) / c j)
        (fun _ ↦ by positivity) _).mp hc_summ.hasSum).comp (tendsto_add_atTop_nat 1)).add
        (((hasSum_iff_tendsto_nat_of_nonneg (f := fun j ↦ (gapLen j : ℝ) / N_seq j)
          (fun _ ↦ by positivity) _).mp hgap_summ.hasSum).comp (tendsto_add_atTop_nat 1))
    simp_rw [hblock_sum] at hlim_b
    exact tendsto_nhds_unique hlim_b hlim_rhs
  have hgap_sum_lt : ∀ k : ℕ, ∑' i, (gapLen (k + i) : ℝ) / N_seq (k + i) < θ_gap k := by
    intro k
    have hshift_g : Summable (fun i ↦ (gapLen (k + i) : ℝ) / N_seq (k + i)) := by
      simpa [add_comm] using (summable_nat_add_iff k).mpr hgap_summ
    have hgeom : Summable (fun i : ℕ ↦ (θ_gap k / 2) * ((1 / 2 : ℝ) ^ i)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_i : ∀ i : ℕ,
        (gapLen (k + i) : ℝ) / N_seq (k + i) ≤ (θ_gap k / 2) * ((1 / 2 : ℝ) ^ i) := by
      intro i
      have hlt_i := hN_bound (k + i) k (Nat.le_add_right k i)
      have hsub : k + i - k + 1 = i + 1 := by omega
      rw [hsub, pow_succ] at hlt_i
      have : θ_gap k / ((2 : ℝ) ^ i * 2) = (θ_gap k / 2) * ((1 / 2 : ℝ) ^ i) := by
        simp only [one_div, inv_pow]; ring
      linarith
    have hstrict_0 :
        (gapLen (k + 0) : ℝ) / N_seq (k + 0) < (θ_gap k / 2) * ((1 / 2 : ℝ) ^ 0) := by
      have hlt_0 := hN_bound (k + 0) k (Nat.le_add_right k 0)
      have hsub : k + 0 - k + 1 = 1 := by omega
      rw [hsub, pow_one] at hlt_0
      simpa using hlt_0
    have htsum_lt := hshift_g.tsum_lt_tsum hle_i hstrict_0 hgeom
    have hgeom_val : ∑' i : ℕ, (θ_gap k / 2) * ((1 / 2 : ℝ) ^ i) = θ_gap k := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    linarith
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have h0_lt := (hc_tail 0).1; simp only [zero_add] at h0_lt
      have hpos_a0 : (0 : ℝ) < 1 / (a (n 0) : ℝ) := by
        have : (0 : ℝ) < a (n 0) := by
          exact_mod_cast (show 0 < a (n 0) by have := ha_n_ge2 0; omega)
        positivity
      have hgap_nn : 0 ≤ ∑' j, (gapLen j : ℝ) / N_seq j := tsum_nonneg fun _ ↦ by positivity
      linarith
    · have h0_gap := hgap_sum_lt 0; simp only [zero_add] at h0_gap
      have h0_tail := (hc_tail 0).2; simp only [zero_add] at h0_tail
      have ha0_le1 : (1 : ℝ) / ((a (n 0) : ℝ) - 1) ≤ 1 := by
        have : (2 : ℝ) ≤ a (n 0) := by exact_mod_cast ha_n_ge2 0
        rw [div_le_one (by linarith)]; linarith
      dsimp [θ_gap] at h0_gap; simp only [zero_add] at h0_gap
      linarith
  refine ⟨θ, hθ_mem, b, hb_pos, hb_summ.hasSum, fun m ↦ ?_, fun m ham_succ ↦ ?_⟩
  · let j : ℕ := blockIdx hn_strict m
    have ham_eq : a m = a (n j) := by
      cases hj : j with
      | zero =>
        exact no_jump_before_zero ha_mono ha_top ((blockIdx_eq_zero_iff hn_strict m).mp hj)
      | succ j' =>
        rcases (blockIdx_eq_succ_iff hn_strict m j').mp hj with ⟨h1', h2'⟩
        exact no_jump_between ha_mono ha_top j' h1' h2'
    have hlow_rem : (1 : ℝ) / a (n j) < θ - partialInvSum b m := by
      have htail_ge_nj : partialInvSum b m ≤ partialInvSum b (n j) :=
        partialInvSum_mono b (le_n_blockIdx hn_strict m)
      have hnj_rem : θ - partialInvSum b (n j) =
          (∑' i, (1 : ℝ) / c (j + i)) +
            ∑' i, (gapLen ((j + 1) + i) : ℝ) / N_seq ((j + 1) + i) := by
        have hlim_sub : Tendsto (fun K ↦ partialInvSum b (n (j + K) + 1) - partialInvSum b (n j))
            atTop (nhds (θ - partialInvSum b (n j))) :=
          (((hasSum_iff_tendsto_nat_of_nonneg (f := fun r ↦ (1 : ℝ) / b r)
            (fun _ ↦ by positivity) θ).mp hb_summ.hasSum).comp
            (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun K _ ↦ by
              have hid := hn_strict.id_le (j + K)
              change j + K ≤ n (j + K) at hid
              omega⟩)).sub tendsto_const_nhds
        have hdiff_id : ∀ K : ℕ,
            partialInvSum b (n (j + K) + 1) - partialInvSum b (n j) =
              (∑ i ∈ Finset.range (K + 1), (1 : ℝ) / c (j + i)) +
                ∑ i ∈ Finset.range K, (gapLen ((j + 1) + i) : ℝ) / N_seq ((j + 1) + i) := by
          intro K
          induction K with
          | zero =>
            rw [add_zero, partialInvSum_succ, hb_at_n j, Finset.range_one,
              Finset.sum_singleton, add_zero, Finset.range_zero, Finset.sum_empty, add_zero]
            ring
          | succ K ih =>
            have hsub1 : partialInvSum b (n (j + (K + 1)) + 1) - partialInvSum b (n j) =
                (partialInvSum b (n (j + K) + 1) - partialInvSum b (n j)) +
                  (partialInvSum b (n (j + K + 1) + 1) - partialInvSum b (n (j + K) + 1)) := by
              have : j + (K + 1) = j + K + 1 := by omega
              rw [this]; ring
            have hstep_block :
                partialInvSum b (n (j + K + 1) + 1) - partialInvSum b (n (j + K) + 1) =
                  (1 : ℝ) / c (j + (K + 1)) +
                    (gapLen ((j + 1) + K) : ℝ) / N_seq ((j + 1) + K) := by
              rw [hblock_sum (j + K + 1), hblock_sum (j + K),
                Finset.sum_range_succ (fun r ↦ (1 : ℝ) / c r),
                Finset.sum_range_succ (fun r ↦ (gapLen r : ℝ) / N_seq r),
                show j + K + 1 = j + (K + 1) by omega,
                show j + (K + 1) = (j + 1) + K by omega]
              ring
            rw [hsub1, ih, hstep_block,
              Finset.sum_range_succ (fun i ↦ (1 : ℝ) / c (j + i)) (K + 1),
              Finset.sum_range_succ (fun i ↦ (gapLen ((j + 1) + i) : ℝ) / N_seq ((j + 1) + i)) K]
            ring
        simp_rw [hdiff_id] at hlim_sub
        have hshift_c : Summable (fun i ↦ (1 : ℝ) / c (j + i)) := by
          simpa [add_comm] using (summable_nat_add_iff j).mpr hc_summ
        have hshift_g : Summable (fun i ↦ (gapLen ((j + 1) + i) : ℝ) / N_seq ((j + 1) + i)) := by
          simpa [add_comm] using (summable_nat_add_iff (j + 1)).mpr hgap_summ
        have hlim_rhs :=
          (((hasSum_iff_tendsto_nat_of_nonneg (f := fun i ↦ (1 : ℝ) / c (j + i))
            (fun _ ↦ by positivity) _).mp hshift_c.hasSum).comp (tendsto_add_atTop_nat 1)).add
            ((hasSum_iff_tendsto_nat_of_nonneg (f := fun i ↦ (gapLen ((j + 1) + i) : ℝ) /
              N_seq ((j + 1) + i)) (fun _ ↦ by positivity) _).mp hshift_g.hasSum)
        exact tendsto_nhds_unique hlim_sub hlim_rhs
      have hgap_nn : 0 ≤ ∑' i, (gapLen ((j + 1) + i) : ℝ) / N_seq ((j + 1) + i) :=
        tsum_nonneg fun _ ↦ by positivity
      linarith [(hc_tail j).1]
    have hhigh_rem : θ - partialInvSum b m < (1 : ℝ) / ((a (n j) : ℝ) - 1) := by
      have hge_prev : (if j = 0 then 0 else n (j - 1) + 1) ≤ m := by
        cases hj : j with
        | zero => simp
        | succ j' =>
          rcases (blockIdx_eq_succ_iff hn_strict m j').mp hj with ⟨h1', _⟩
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          omega
      have hpart_ge : partialInvSum b (if j = 0 then 0 else n (j - 1) + 1) ≤ partialInvSum b m :=
        partialInvSum_mono b hge_prev
      have hprev_rem : θ - partialInvSum b (if j = 0 then 0 else n (j - 1) + 1) =
          (∑' i, (1 : ℝ) / c (j + i)) + ∑' i, (gapLen (j + i) : ℝ) / N_seq (j + i) := by
        cases hj : j with
        | zero =>
          simp only [↓reduceIte, partialInvSum_zero, sub_zero, zero_add]
          exact hθ_eq
        | succ j' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have hlim_sub : Tendsto (fun K ↦ partialInvSum b (n (j' + 1 + K) + 1) -
              partialInvSum b (n j' + 1)) atTop (nhds (θ - partialInvSum b (n j' + 1))) :=
            (((hasSum_iff_tendsto_nat_of_nonneg (f := fun r ↦ (1 : ℝ) / b r)
              (fun _ ↦ by positivity) θ).mp hb_summ.hasSum).comp
              (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun K _ ↦ by
                have hid := hn_strict.id_le (j' + 1 + K)
                change j' + 1 + K ≤ n (j' + 1 + K) at hid
                omega⟩)).sub tendsto_const_nhds
          have hdiff_id : ∀ K : ℕ,
              partialInvSum b (n (j' + 1 + K) + 1) - partialInvSum b (n j' + 1) =
                (∑ i ∈ Finset.range (K + 1), (1 : ℝ) / c ((j' + 1) + i)) +
                  ∑ i ∈ Finset.range (K + 1),
                    (gapLen ((j' + 1) + i) : ℝ) / N_seq ((j' + 1) + i) := by
            intro K
            rw [hblock_sum (j' + 1 + K), hblock_sum j',
              show j' + 1 + K + 1 = (j' + 1) + (K + 1) by omega,
              Finset.sum_range_add (fun r ↦ (1 : ℝ) / c r) (j' + 1) (K + 1),
              Finset.sum_range_add (fun r ↦ (gapLen r : ℝ) / N_seq r) (j' + 1) (K + 1)]
            ring
          simp_rw [hdiff_id] at hlim_sub
          have hshift_c : Summable (fun i ↦ (1 : ℝ) / c ((j' + 1) + i)) := by
            simpa [add_comm] using (summable_nat_add_iff (j' + 1)).mpr hc_summ
          have hshift_g :
              Summable (fun i ↦ (gapLen ((j' + 1) + i) : ℝ) / N_seq ((j' + 1) + i)) := by
            simpa [add_comm] using (summable_nat_add_iff (j' + 1)).mpr hgap_summ
          have hlim_rhs :=
            (((hasSum_iff_tendsto_nat_of_nonneg (f := fun i ↦ (1 : ℝ) / c ((j' + 1) + i))
              (fun _ ↦ by positivity) _).mp hshift_c.hasSum).comp (tendsto_add_atTop_nat 1)).add
              (((hasSum_iff_tendsto_nat_of_nonneg (f := fun i ↦ (gapLen ((j' + 1) + i) : ℝ) /
                N_seq ((j' + 1) + i)) (fun _ ↦ by positivity) _).mp hshift_g.hasSum).comp
                (tendsto_add_atTop_nat 1))
          exact tendsto_nhds_unique hlim_sub hlim_rhs
      have hgap_lt := hgap_sum_lt j
      have hθ_gt := hθ_gap_pos j
      dsimp [θ_gap] at hgap_lt hθ_gt
      linarith
    have hrem_pos : 0 < θ - partialInvSum b m := by
      have : (0 : ℝ) < 1 / (a (n j) : ℝ) := by
        have : (0 : ℝ) < a (n j) := by
          exact_mod_cast (show 0 < a (n j) by have := ha_n_ge2 j; omega)
        positivity
      linarith
    have hrem_le1 : θ - partialInvSum b m ≤ 1 := by
      have : (1 : ℝ) / ((a (n j) : ℝ) - 1) ≤ 1 := by
        have : (2 : ℝ) ≤ a (n j) := by exact_mod_cast ha_n_ge2 j
        rw [div_le_one (by linarith)]; linarith
      linarith
    rw [ham_eq, eq_comm, greedyDenom_eq_iff hrem_pos hrem_le1 (a (n j))]
    have hcast_sub : ((a (n j) - 1 : ℕ) : ℝ) = (a (n j) : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ a (n j) by have := ha_n_ge2 j; omega)
    rw [hcast_sub]
    exact ⟨ha_n_ge2 j, hlow_rem, hhigh_rem.le⟩
  · have hne : m ≠ n (blockIdx hn_strict m) := by
      intro heq
      have hlt := jumpSeq_lt_succ ha_top (blockIdx hn_strict m)
      change a (n (blockIdx hn_strict m)) < a (n (blockIdx hn_strict m) + 1) at hlt
      rw [← heq] at hlt
      omega
    rw [hb_off_n m hne]

/-- Theorem 3.5: let $(a_n)_{n=0}^\infty \subset \mathbb{N}$ be non-decreasing
with $a_0 \ge 2$ and $\lim_{n \to \infty} a_n = \infty$. Then there exist $\theta \in (0, 1)$
and a sequence $(b_n)_{n=0}^\infty$ of positive integers such that
$\sum_{n=0}^\infty 1 / b_n = \theta$ and $a_n = G(\theta - \sum_{i < n} 1 / b_i)$ for all $n$. -/
theorem exists_theta_seq_of_monotone {a : ℕ → ℕ} (ha_mono : Monotone a) (ha0 : 2 ≤ a 0)
    (ha_top : Tendsto a atTop atTop) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b : ℕ → ℕ,
      (∀ n, 1 ≤ b n) ∧
      HasSum (fun n ↦ (1 : ℝ) / b n) θ ∧
      ∀ n, a n = greedyDenom (θ - partialInvSum b n) := by
  obtain ⟨_, h⟩ := exists_theta_seq_of_monotone_offset ha_mono ha0 ha_top
  obtain ⟨θ, hθ, b, hb1, hsum, ha, _⟩ := h 0
  exact ⟨θ, hθ, b, hb1, hsum, ha⟩

/-- Observation in Section 4 (`main.tex:362`): if $(a_n)_{n=0}^\infty$ is non-decreasing with
$a_0 \ge 2$ and $a_n \to \infty$, and $(a_n)$ is not strictly increasing, then there exist two
distinct pairs $(\theta, b)$ representing $(a_n)$ via the greedy denominator map. -/
theorem exists_two_theta_seq_of_not_strictMono {a : ℕ → ℕ} (ha_mono : Monotone a) (ha0 : 2 ≤ a 0)
    (ha_top : Tendsto a atTop atTop) (hnot : ¬ StrictMono a) :
    ∃ p₀ p₁ : ℝ × (ℕ → ℕ), p₀ ≠ p₁ ∧
      (p₀.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ n, 1 ≤ p₀.2 n) ∧
        HasSum (fun n ↦ (1 : ℝ) / p₀.2 n) p₀.1 ∧
        ∀ n, a n = greedyDenom (p₀.1 - partialInvSum p₀.2 n)) ∧
      (p₁.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ n, 1 ≤ p₁.2 n) ∧
        HasSum (fun n ↦ (1 : ℝ) / p₁.2 n) p₁.1 ∧
        ∀ n, a n = greedyDenom (p₁.1 - partialInvSum p₁.2 n)) := by
  have hex_eq : ∃ m, a m = a (m + 1) := by
    by_contra hall_ne
    push Not at hall_ne
    refine hnot (strictMono_nat_of_lt_succ fun m ↦ ?_)
    exact lt_of_le_of_ne (ha_mono (Nat.le_succ m)) (hall_ne m)
  obtain ⟨m, ham⟩ := hex_eq
  obtain ⟨C, hoff⟩ := exists_theta_seq_of_monotone_offset ha_mono ha0 ha_top
  obtain ⟨θ₀, hθ₀, b₀, hb₀1, hsum₀, ha₀, hbm₀⟩ := hoff 0
  obtain ⟨θ₁, hθ₁, b₁, hb₁1, hsum₁, ha₁, hbm₁⟩ := hoff 1
  refine ⟨(θ₀, b₀), (θ₁, b₁), ?_, ⟨hθ₀, hb₀1, hsum₀, ha₀⟩, ⟨hθ₁, hb₁1, hsum₁, ha₁⟩⟩
  intro heq
  have hbm_eq : b₀ m = b₁ m := congr_fun (congr_arg Prod.snd heq) m
  rw [hbm₀ m ham, hbm₁ m ham] at hbm_eq
  omega

/-- Corollary 3.6: let $(a_n)_{n=0}^\infty \subset \mathbb{N}$ be non-decreasing
with $a_0 \ge 2$ and $a_n \to \infty$. Then $\lim_{n \to \infty} a_{n+1} / a_n \ne 1$ if and only
if there exist $\theta \in (0, 1)$ and $(b_n)_{n=0}^\infty$ such that $(a_n)$ and $(b_n)$ are
obtained from the WGAA applied to $\theta$. -/
theorem exists_wgaa_iff_not_tendsto_ratio_one {a : ℕ → ℕ} (ha_mono : Monotone a) (ha0 : 2 ≤ a 0)
    (ha_top : Tendsto a atTop atTop) :
    ¬ Tendsto (fun n ↦ (a (n + 1) : ℝ) / a n) atTop (nhds 1) ↔
      ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b : ℕ → ℕ, IsProducedByWgaa θ a b := by
  constructor
  · intro hnot
    obtain ⟨θ, hθ, b, hb1, hsum, ha⟩ := exists_theta_seq_of_monotone ha_mono ha0 ha_top
    have hwga : IsWeakGreedyApprox θ b := (isWeakGreedyApprox_iff_hasSum hb1).mpr hsum
    have hprod : IsProducedByWgaa θ a b := by
      by_contra hnot_prod
      have hall : ∀ t ≥ 1, {n : ℕ | (b n : ℝ) / a n ≤ t}.Finite := by
        intro t ht
        by_contra hinf
        refine hnot_prod ⟨t, ht, {n : ℕ | (b n : ℝ) / a n ≤ t}, hinf, ha,
          fun n ↦ (ha n) ▸ hwga.2.2 n, fun n hn ↦ ?_⟩
        have han_pos : (0 : ℝ) < a n := by
          exact_mod_cast (show 0 < a n by have := le_trans ha0 (ha_mono (Nat.zero_le n)); omega)
        exact (div_le_iff₀ han_pos).mp hn
      exact hnot ((not_producedByWgaa_iff_tendsto_ratio_one hθ.1 hθ.2.le hwga ha).mp hall)
    exact ⟨θ, hθ, b, hprod⟩
  · rintro ⟨θ, hθ, b, t, ht, Λ, hΛ, hw⟩ hlim
    have hwga : IsWeakGreedyApprox θ b := hw.isWeakGreedyApprox hθ.1 hθ.2.le ht hΛ
    have hall := (not_producedByWgaa_iff_tendsto_ratio_one hθ.1 hθ.2.le hwga hw.1).mpr hlim
    have hsub : Λ ⊆ {n : ℕ | (b n : ℝ) / a n ≤ t} := by
      intro n hn
      have han_pos : (0 : ℝ) < a n := by
        exact_mod_cast (show 0 < a n by have := le_trans ha0 (ha_mono (Nat.zero_le n)); omega)
      exact (div_le_iff₀ han_pos).mpr (hw.2.2 n hn)
    exact hΛ ((hall t ht).subset hsub)

/-- Remark 3.7 (`main.tex:355–357`): for any non-decreasing sequence $(a_n)_{n=0}^\infty$ with
$a_0 \ge 2$, the two-sided condition `\eqref{e17}` is strictly stronger than `\eqref{e8}`
(specifically, $1 / a_n - 1 / (a_{n+1} - 1) < 1 / a_n - 1 / a_{n+1}$ and
$1 / (a_n - 1) - 1 / (a_{n+1} - 1) < 1 / (a_n - 1) - 1 / a_{n+1}$). -/
theorem e17_imp_e8 {a b : ℕ → ℕ} (ha_mono : Monotone a) (ha0 : 2 ≤ a 0)
    (he17 : ∀ n, (1 : ℝ) / a n - (1 : ℝ) / a (n + 1) < (1 : ℝ) / b n ∧
      (1 : ℝ) / b n < (1 : ℝ) / ((a n : ℝ) - 1) - (1 : ℝ) / ((a (n + 1) : ℝ) - 1)) (n : ℕ) :
    (1 : ℝ) / a n - (1 : ℝ) / ((a (n + 1) : ℝ) - 1) < (1 : ℝ) / b n ∧
      (1 : ℝ) / b n < (1 : ℝ) / ((a n : ℝ) - 1) - (1 : ℝ) / a (n + 1) := by
  have ha_ge2 : (2 : ℝ) ≤ a (n + 1) := by
    exact_mod_cast le_trans ha0 (ha_mono (Nat.zero_le _))
  have hlt : (1 : ℝ) / a (n + 1) < (1 : ℝ) / ((a (n + 1) : ℝ) - 1) :=
    (one_div_lt_one_div (by linarith) (by linarith)).mpr (by linarith)
  obtain ⟨h1, h2⟩ := he17 n
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2302_01747
