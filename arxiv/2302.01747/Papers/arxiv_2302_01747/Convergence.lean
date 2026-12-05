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

public import Papers.arxiv_2302_01747.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence and Growth Rates of the Weak Greedy Approximation Algorithm

This module formalizes Section 2 of Hùng Việt Chu, *Approximation by Egyptian
fractions and the weak greedy algorithm* (`arXiv:2302.01747`).

## Main declarations

- `wgaa_inv_between`: the fundamental two-sided inequality (`\eqref{e8}`) relating $1 / b_n$ to
  consecutive greedy denominators $a_n$ and $a_{n+1}$.
- `IsWgaa.tendsto_a_atTop` and `IsWgaa.hasSum`: Proposition 2.1, proving that any
  sequence $(b_n)$ produced by the $(t, \Lambda)$-WGAA on $\theta \in (0, 1]$ satisfies
  $\sum_{n=0}^\infty 1 / b_n = \theta$ and $a_n \to \infty$.
- `IsSpecialWgaa`: the deterministic variant $\mathcal{G}(t)$ with $b_n = \lceil t a_n \rceil$.
- `specialWgaa_four_thirds_outperforms_gua`: the numerical comparison for $\theta = 19/48$ showing
  that $1/3 + 1/17 < 1/4 + 1/7 < 19/48$.
- `IsSpecialWgaa.ratio_b_one_ge`, `IsSpecialWgaa.tendsto_ratio_b`, and
  `IsSpecialWgaa.tendsto_ratio_b_one`: Proposition 2.2, showing
  $b_{n+1} / b_n \ge b_n - 1 + 1 / b_n$ for $t = 1$,
  $\lim_{n \to \infty} b_{n+1} / b_n = t / (t - 1)$ for $t > 1$, and
  $\lim_{n \to \infty} b_{n+1} / b_n = \infty$ for $t = 1$.

## Source correspondence

- Section 2 (`arXiv:2302.01747`, lines 181–237): Proposition `\ref{p5}`, inequality `\eqref{e8}`,
  the $\mathcal{G}(4/3)$ vs. GUA comparison on $19/48$, and Proposition `\ref{p1}` (`\eqref{e9}`,
  `\eqref{e10}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01747

open Filter Finset Set Topology

/-- Fundamental inequality (`\eqref{e8}`) relating $1 / b_n$ to $a_n$ and $a_{n+1}$:
whenever $a_n = G(\theta - \sum_{i < n} 1 / b_i)$ with $0 < \theta - \sum_{i < n} 1 / b_i \le 1$,
$$1 / a_n - 1 / (a_{n+1} - 1) < 1 / b_n < 1 / (a_n - 1) - 1 / a_{n+1}.$$ -/
theorem wgaa_inv_between {θ : ℝ} {a b : ℕ → ℕ}
    (hrem : ∀ n, 0 < θ - partialInvSum b n ∧ θ - partialInvSum b n ≤ 1)
    (ha : ∀ n, a n = greedyDenom (θ - partialInvSum b n)) (n : ℕ) :
    (1 : ℝ) / a n - (1 : ℝ) / ((a (n + 1) : ℝ) - 1) < (1 : ℝ) / b n ∧
      (1 : ℝ) / b n < (1 : ℝ) / ((a n : ℝ) - 1) - (1 : ℝ) / a (n + 1) := by
  rcases hrem n with ⟨hrem0, hrem1⟩
  rcases hrem (n + 1) with ⟨hrem0', hrem1'⟩
  have han2 : 2 ≤ a n := (ha n) ▸ two_le_greedyDenom hrem0 hrem1
  have hasucc2 : 2 ≤ a (n + 1) := (ha (n + 1)) ▸ two_le_greedyDenom hrem0' hrem1'
  have hlow_n : (1 : ℝ) / a n < θ - partialInvSum b n :=
    (ha n) ▸ inv_greedyDenom_lt hrem0
  have hhigh_n : θ - partialInvSum b n ≤ (1 : ℝ) / (a n - 1 : ℕ) :=
    (ha n) ▸ le_inv_greedyDenom_sub_one hrem0 hrem1
  have hlow_succ : (1 : ℝ) / a (n + 1) < θ - partialInvSum b (n + 1) :=
    (ha (n + 1)) ▸ inv_greedyDenom_lt hrem0'
  have hhigh_succ : θ - partialInvSum b (n + 1) ≤ (1 : ℝ) / (a (n + 1) - 1 : ℕ) :=
    (ha (n + 1)) ▸ le_inv_greedyDenom_sub_one hrem0' hrem1'
  have hcast_n : ((a n - 1 : ℕ) : ℝ) = (a n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ a n by omega)
  have hcast_succ : ((a (n + 1) - 1 : ℕ) : ℝ) = (a (n + 1) : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ a (n + 1) by omega)
  rw [hcast_n] at hhigh_n
  rw [hcast_succ] at hhigh_succ
  have hstep : θ - partialInvSum b (n + 1) = (θ - partialInvSum b n) - (1 : ℝ) / b n := by
    rw [partialInvSum_succ]
    ring
  constructor <;> linarith

/-- In any $(t, \Lambda)$-WGAA on $\theta \in (0, 1]$ with $t \ge 1$ and $\Lambda$ infinite,
the greedy denominator sequence $(a_n)$ diverges to $+\infty$. -/
theorem IsWgaa.tendsto_a_atTop {t : ℝ} {Λ : Set ℕ} {θ : ℝ} {a b : ℕ → ℕ}
    (h0 : 0 < θ) (h1 : θ ≤ 1) (ht : 1 ≤ t) (hΛ : Λ.Infinite) (hw : IsWgaa t Λ θ a b) :
    Tendsto a atTop atTop := by
  by_contra hnot
  have hmono : Monotone a := hw.monotone_a h0 h1
  have hbdd : ∃ M : ℕ, ∀ n, a n ≤ M := by
    by_contra hunbdd
    push Not at hunbdd
    refine hnot (tendsto_atTop_atTop.mpr fun K ↦ ?_)
    obtain ⟨N, hN⟩ := hunbdd K
    exact ⟨N, fun n hn ↦ le_trans (le_of_lt hN) (hmono hn)⟩
  obtain ⟨M, hM⟩ := hbdd
  have ht_pos : 0 < t := by linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < t * ((M : ℝ) + 1) := mul_pos ht_pos hM1_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (θ * (t * ((M : ℝ) + 1)))
  obtain ⟨S, hS_sub, hS_card⟩ := hΛ.exists_subset_card_eq K
  let N : ℕ := S.sup Nat.succ
  have hrange : S ⊆ Finset.range N := by
    intro i hi
    rw [Finset.mem_range]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup hi)
  have hsum_ge : (K : ℝ) * ((1 : ℝ) / (t * ((M : ℝ) + 1))) ≤ partialInvSum b N := by
    have hsub_sum : ∑ i ∈ S, (1 : ℝ) / b i ≤ partialInvSum b N := by
      rw [partialInvSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hrange (fun i _ _ ↦ by positivity)
    have hterm_ge : ∀ i ∈ S, (1 : ℝ) / (t * ((M : ℝ) + 1)) ≤ (1 : ℝ) / b i := by
      intro i hi
      have hbi_pos : (0 : ℝ) < b i := by
        have := (hw.two_le_and_rem_mem h0 h1 i).2.1
        exact_mod_cast (show 0 < b i by omega)
      have hai_le : (a i : ℝ) ≤ (M : ℝ) + 1 := by
        have : (a i : ℝ) ≤ M := by exact_mod_cast hM i
        linarith
      have hbi_le : (b i : ℝ) ≤ t * ((M : ℝ) + 1) := by
        calc
          (b i : ℝ) ≤ t * a i := hw.2.2 i (hS_sub hi)
          _ ≤ t * ((M : ℝ) + 1) := mul_le_mul_of_nonneg_left hai_le ht_pos.le
      exact one_div_le_one_div_of_le hbi_pos hbi_le
    calc
      (K : ℝ) * ((1 : ℝ) / (t * ((M : ℝ) + 1))) = ∑ _i ∈ S, (1 : ℝ) / (t * ((M : ℝ) + 1)) := by
        rw [Finset.sum_const, hS_card, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, (1 : ℝ) / b i := Finset.sum_le_sum hterm_ge
      _ ≤ partialInvSum b N := hsub_sum
  have hrem_pos : 0 < θ - partialInvSum b N := (hw.two_le_and_rem_mem h0 h1 N).2.2.1
  have hK_lt : θ < (K : ℝ) * ((1 : ℝ) / (t * ((M : ℝ) + 1))) := by
    rw [mul_one_div, lt_div_iff₀ hden_pos]
    exact hK
  linarith

/-- Proposition 2.1: if $(b_n)_{n=0}^\infty$ is obtained from the $(t, \Lambda)$-WGAA
applied to $\theta \in (0, 1]$, then $\sum_{n=0}^\infty 1 / b_n = \theta$. -/
theorem IsWgaa.hasSum {t : ℝ} {Λ : Set ℕ} {θ : ℝ} {a b : ℕ → ℕ}
    (h0 : 0 < θ) (h1 : θ ≤ 1) (ht : 1 ≤ t) (hΛ : Λ.Infinite) (hw : IsWgaa t Λ θ a b) :
    HasSum (fun n ↦ (1 : ℝ) / b n) θ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity)]
  change Tendsto (partialInvSum b) atTop (nhds θ)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ (1 : ℝ) / (a n - 1 : ℕ))
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
  · rcases hw.two_le_and_rem_mem h0 h1 n with ⟨_, _, hrem0, hrem1⟩
    have hle : θ - partialInvSum b n ≤ (1 : ℝ) / (a n - 1 : ℕ) := by
      rw [hw.1 n]
      exact le_inv_greedyDenom_sub_one hrem0 hrem1
    rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
    exact hle
  · have ha_top := hw.tendsto_a_atTop h0 h1 ht hΛ
    have hsub : Tendsto (fun n ↦ ((a n - 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      refine tendsto_atTop_atTop.mpr fun K ↦ ?_
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp ha_top (K + 1)
      exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
    exact tendsto_const_nhds.div_atTop hsub

/-- Any sequence $(b_n)$ produced by the $(t, \Lambda)$-WGAA is a weak greedy approximation of
$\theta$. -/
theorem IsWgaa.isWeakGreedyApprox {t : ℝ} {Λ : Set ℕ} {θ : ℝ} {a b : ℕ → ℕ}
    (h0 : 0 < θ) (h1 : θ ≤ 1) (ht : 1 ≤ t) (hΛ : Λ.Infinite) (hw : IsWgaa t Λ θ a b) :
    IsWeakGreedyApprox θ b := by
  refine ⟨fun n ↦ ?_, hw.hasSum h0 h1 ht hΛ, fun n ↦ ?_⟩
  · have := (hw.two_le_and_rem_mem h0 h1 n).2.1
    omega
  · rw [← hw.1 n]
    exact hw.2.1 n

/-- The deterministic specialization $\mathcal{G}(t)$ of the WGAA:
$a_n = G(\theta - \sum_{i < n} 1 / b_i)$ and $b_n = \lceil t a_n \rceil$ for all $n$. -/
def IsSpecialWgaa (t : ℝ) (θ : ℝ) (a b : ℕ → ℕ) : Prop :=
  (∀ n, a n = greedyDenom (θ - partialInvSum b n)) ∧ ∀ n, b n = ⌈t * a n⌉₊

lemma isSpecialWgaa_iff (t : ℝ) (θ : ℝ) (a b : ℕ → ℕ) :
    IsSpecialWgaa t θ a b ↔
      (∀ n, a n = greedyDenom (θ - partialInvSum b n)) ∧ ∀ n, b n = ⌈t * a n⌉₊ :=
  Iff.rfl

/-- For $t \ge 1$ and $\theta \in (0, 1]$, any pair $(a, b)$ produced by $\mathcal{G}(t)$ is an
instance of the $(t + 1, \mathbb{N})$-WGAA (in fact $(t + 1/2, \mathbb{N})$-WGAA since
$a_n \ge 2$). -/
theorem IsSpecialWgaa.isWgaa {t θ : ℝ} {a b : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1) (ht : 1 ≤ t)
    (hs : IsSpecialWgaa t θ a b) : IsWgaa (t + 1) Set.univ θ a b := by
  have hab : ∀ n, a n ≤ b n := by
    intro n
    rw [hs.2 n]
    have hle : (a n : ℝ) ≤ t * a n := le_mul_of_one_le_left (Nat.cast_nonneg _) ht
    simpa using Nat.ceil_mono hle
  have hw0 : IsWgaa (t + 1) ∅ θ a b := ⟨hs.1, hab, fun _ h ↦ False.elim h⟩
  refine ⟨hs.1, hab, fun n _ ↦ ?_⟩
  have han : 2 ≤ a n := (hw0.two_le_and_rem_mem h0 h1 n).1
  have han_pos : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by omega)
  have hceil : (b n : ℝ) < t * a n + 1 := by
    rw [hs.2 n]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) han_pos.le)
  have h1_le : (1 : ℝ) ≤ a n := by exact_mod_cast (show 1 ≤ a n by omega)
  nlinarith

/-- For $\mathcal{G}(t)$ with $t \ge 1$ and $\theta \in (0, 1]$, $a_n \to \infty$ and
$\sum_{n=0}^\infty 1 / b_n = \theta$. -/
theorem IsSpecialWgaa.tendsto_a_atTop {t θ : ℝ} {a b : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (ht : 1 ≤ t) (hs : IsSpecialWgaa t θ a b) : Tendsto a atTop atTop :=
  (hs.isWgaa h0 h1 ht).tendsto_a_atTop h0 h1 (by linarith) Set.infinite_univ

theorem IsSpecialWgaa.hasSum {t θ : ℝ} {a b : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1) (ht : 1 ≤ t)
    (hs : IsSpecialWgaa t θ a b) : HasSum (fun n ↦ (1 : ℝ) / b n) θ :=
  (hs.isWgaa h0 h1 ht).hasSum h0 h1 (by linarith) Set.infinite_univ

/-- Section 2 numerical comparison for $\theta = 19 / 48$: the GUA gives first two denominators
$3$ and $17$, whereas $\mathcal{G}(4/3)$ gives $b_0 = 4$ and $a_1 = 7$, and
$1/3 + 1/17 < 1/4 + 1/7 < 19/48$. -/
theorem specialWgaa_four_thirds_outperforms_gua :
    greedyDenom (19 / 48) = 3 ∧
      greedyDenom (19 / 48 - 1 / 3) = 17 ∧
      ⌈(4 / 3 : ℝ) * 3⌉₊ = 4 ∧
      greedyDenom (19 / 48 - 1 / 4) = 7 ∧
      (1 : ℝ) / 3 + 1 / 17 < 1 / 4 + 1 / 7 ∧
      (1 : ℝ) / 4 + 1 / 7 < 19 / 48 := by
  have hg1 : greedyDenom (19 / 48) = 3 := by
    rw [greedyDenom_eq_iff (by norm_num) (by norm_num) 3]
    norm_num
  have hg2 : greedyDenom (19 / 48 - 1 / 3) = 17 := by
    rw [greedyDenom_eq_iff (by norm_num) (by norm_num) 17]
    norm_num
  have hc1 : ⌈(4 / 3 : ℝ) * 3⌉₊ = 4 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hg3 : greedyDenom (19 / 48 - 1 / 4) = 7 := by
    rw [greedyDenom_eq_iff (by norm_num) (by norm_num) 7]
    norm_num
  exact ⟨hg1, hg2, hc1, hg3, by norm_num, by norm_num⟩

/-- Helper bounds (`\eqref{e9}` and `\eqref{e10}`) for Proposition 2.2 when $t > 1$:
for every $n$,
$$\frac{(t + 1 / a_n)(1 - 1 / a_n)}{t - 1 + 2 / a_n} < \frac{a_{n+1}}{a_n} <
\frac{t}{t - 1} + \frac{1}{a_n}.$$ -/
theorem IsSpecialWgaa.ratio_a_bounds {t θ : ℝ} {a b : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (ht : 1 < t) (hs : IsSpecialWgaa t θ a b) (n : ℕ) :
    ((t + 1 / (a n : ℝ)) * (1 - 1 / (a n : ℝ))) / (t - 1 + 2 / (a n : ℝ)) <
      (a (n + 1) : ℝ) / a n ∧
      (a (n + 1) : ℝ) / a n < t / (t - 1) + 1 / (a n : ℝ) := by
  have hw := hs.isWgaa h0 h1 ht.le
  have han : 2 ≤ a n := (hw.two_le_and_rem_mem h0 h1 n).1
  have hasucc : 2 ≤ a (n + 1) := (hw.two_le_and_rem_mem h0 h1 (n + 1)).1
  have han_pos : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by omega)
  have hasucc_pos : (0 : ℝ) < a (n + 1) := by exact_mod_cast (show 0 < a (n + 1) by omega)
  have hbn_pos : (0 : ℝ) < b n := by
    have := (hw.two_le_and_rem_mem h0 h1 n).2.1
    exact_mod_cast (show 0 < b n by omega)
  have hinv := wgaa_inv_between
    (fun k ↦ (hw.two_le_and_rem_mem h0 h1 k).2.2) hs.1 n
  have hbn_ge : t * a n ≤ (b n : ℝ) := by
    rw [hs.2 n]
    exact Nat.le_ceil (t * a n)
  have hbn_lt : (b n : ℝ) < t * a n + 1 := by
    rw [hs.2 n]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) han_pos.le)
  have han_ge2 : (2 : ℝ) ≤ a n := by exact_mod_cast han
  have hasucc_ge2 : (2 : ℝ) ≤ a (n + 1) := by exact_mod_cast hasucc
  have ht1 : 0 < t - 1 := by linarith
  have hta1 : 0 < t * a n + 1 := by nlinarith
  have han1 : 0 < (a n : ℝ) - 1 := by linarith
  have hasucc1 : 0 < (a (n + 1) : ℝ) - 1 := by linarith
  have hden_pos : 0 < t - 1 + 2 / (a n : ℝ) := by positivity
  constructor
  · have h1' : (1 : ℝ) / a (n + 1) < (1 : ℝ) / ((a n : ℝ) - 1) - (1 : ℝ) / (t * a n + 1) := by
      have hsub : (1 : ℝ) / (t * a n + 1) < (1 : ℝ) / b n :=
        (one_div_lt_one_div hta1 hbn_pos).mpr hbn_lt
      linarith [hinv.2]
    have h2' : (1 : ℝ) / ((a n : ℝ) - 1) - (1 : ℝ) / (t * a n + 1) =
        ((t - 1) * a n + 2) / ((t * a n + 1) * ((a n : ℝ) - 1)) := by
      field_simp
      ring
    rw [h2'] at h1'
    have hnum_pos : 0 < (t - 1) * a n + 2 := by nlinarith
    have hprod_pos : 0 < (t * a n + 1) * ((a n : ℝ) - 1) := mul_pos hta1 han1
    have hrec : ((t * a n + 1) * ((a n : ℝ) - 1)) / ((t - 1) * a n + 2) < a (n + 1) := by
      rw [div_lt_iff₀ hnum_pos]
      have := (div_lt_div_iff₀ hasucc_pos hprod_pos).mp h1'
      linarith
    have hid : ((t + 1 / (a n : ℝ)) * (1 - 1 / (a n : ℝ))) / (t - 1 + 2 / (a n : ℝ)) =
        (((t * a n + 1) * ((a n : ℝ) - 1)) / ((t - 1) * a n + 2)) / a n := by
      field_simp
    rw [hid]
    exact div_lt_div_of_pos_right hrec han_pos
  · have h1' : (1 : ℝ) / ((a (n + 1) : ℝ) - 1) > (1 : ℝ) / a n - (1 : ℝ) / (t * a n) := by
      have hsub : (1 : ℝ) / b n ≤ (1 : ℝ) / (t * a n) :=
        one_div_le_one_div_of_le (mul_pos (by linarith) han_pos) hbn_ge
      linarith [hinv.1]
    have h2' : (1 : ℝ) / a n - (1 : ℝ) / (t * a n) = (t - 1) / (t * a n) := by
      field_simp
    rw [h2'] at h1'
    have hrec : (a (n + 1) : ℝ) - 1 < (t / (t - 1)) * a n := by
      have := (div_lt_div_iff₀ (mul_pos (by linarith) han_pos) hasucc1).mp h1'
      rw [div_mul_eq_mul_div, lt_div_iff₀ ht1]
      nlinarith
    have hrec2 : (a (n + 1) : ℝ) < (t / (t - 1) + 1 / (a n : ℝ)) * a n := by
      have : (1 / (a n : ℝ)) * a n = 1 := by field_simp
      linarith
    exact (div_lt_iff₀ han_pos).mpr hrec2

/-- Proposition 2.2, case $t > 1$: for $\mathcal{G}(t)$ applied to
$\theta \in (0, 1]$, $\lim_{n \to \infty} b_{n+1} / b_n = t / (t - 1)$. -/
theorem IsSpecialWgaa.tendsto_ratio_b {t θ : ℝ} {a b : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (ht : 1 < t) (hs : IsSpecialWgaa t θ a b) :
    Tendsto (fun n ↦ (b (n + 1) : ℝ) / b n) atTop (nhds (t / (t - 1))) := by
  have ha_top := hs.tendsto_a_atTop h0 h1 ht.le
  have ha_real : Tendsto (fun n ↦ (a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha_top
  have hinv_a : Tendsto (fun n ↦ 1 / (a n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ha_real
  have hratio_a : Tendsto (fun n ↦ (a (n + 1) : ℝ) / a n) atTop (nhds (t / (t - 1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
      (fun n ↦ (hs.ratio_a_bounds h0 h1 ht n).1.le)
      (fun n ↦ (hs.ratio_a_bounds h0 h1 ht n).2.le)
    · have hnum : Tendsto (fun n ↦ (t + 1 / (a n : ℝ)) * (1 - 1 / (a n : ℝ))) atTop
          (nhds ((t + 0) * (1 - 0))) :=
        (tendsto_const_nhds.add hinv_a).mul (tendsto_const_nhds.sub hinv_a)
      have hden : Tendsto (fun n ↦ t - 1 + 2 / (a n : ℝ)) atTop (nhds (t - 1 + 0)) :=
        tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop ha_real)
      have hdiv' : Tendsto
          (fun n ↦ (t + 1 / (a n : ℝ)) * (1 - 1 / (a n : ℝ)) / (t - 1 + 2 / (a n : ℝ)))
          atTop (nhds (((t + 0) * (1 - 0)) / (t - 1 + 0))) :=
        hnum.div hden (by linarith)
      simpa using hdiv'
    · simpa using (tendsto_const_nhds (x := t / (t - 1))).add hinv_a
  have hba : Tendsto (fun n ↦ (b n : ℝ) / a n) atTop (nhds t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := t))
      (by simpa using (tendsto_const_nhds (x := t)).add hinv_a) (fun n ↦ ?_) (fun n ↦ ?_)
    · have han_pos : (0 : ℝ) < a n := by
        have := ((hs.isWgaa h0 h1 ht.le).two_le_and_rem_mem h0 h1 n).1
        exact_mod_cast (show 0 < a n by omega)
      rw [le_div_iff₀ han_pos, hs.2 n]
      exact Nat.le_ceil (t * a n)
    · have han_pos : (0 : ℝ) < a n := by
        have := ((hs.isWgaa h0 h1 ht.le).two_le_and_rem_mem h0 h1 n).1
        exact_mod_cast (show 0 < a n by omega)
      have hceil : (b n : ℝ) < t * a n + 1 := by
        rw [hs.2 n]
        exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) han_pos.le)
      rw [div_le_iff₀ han_pos]
      have : (t + (a n : ℝ)⁻¹) * a n = t * a n + 1 := by field_simp
      linarith
  have hba_succ : Tendsto (fun n ↦ (b (n + 1) : ℝ) / a (n + 1)) atTop (nhds t) :=
    hba.comp (tendsto_add_atTop_nat 1)
  have hprod : Tendsto (fun n ↦ ((b (n + 1) : ℝ) / a (n + 1)) * ((a (n + 1) : ℝ) / a n) /
      ((b n : ℝ) / a n)) atTop (nhds (t * (t / (t - 1)) / t)) :=
    (hba_succ.mul hratio_a).div hba (by linarith)
  have ht_ne : t ≠ 0 := by linarith
  have hsimp_lim : t * (t / (t - 1)) / t = t / (t - 1) := by field_simp
  rw [hsimp_lim] at hprod
  refine hprod.congr fun n ↦ ?_
  have han_ne : (a n : ℝ) ≠ 0 := by
    have := ((hs.isWgaa h0 h1 ht.le).two_le_and_rem_mem h0 h1 n).1
    exact_mod_cast (show a n ≠ 0 by omega)
  have hasucc_ne : (a (n + 1) : ℝ) ≠ 0 := by
    have := ((hs.isWgaa h0 h1 ht.le).two_le_and_rem_mem h0 h1 (n + 1)).1
    exact_mod_cast (show a (n + 1) ≠ 0 by omega)
  have hbn_ne : (b n : ℝ) ≠ 0 := by
    have := ((hs.isWgaa h0 h1 ht.le).two_le_and_rem_mem h0 h1 n).2.1
    exact_mod_cast (show b n ≠ 0 by omega)
  field_simp

/-- Inequality (`main.tex:200`, citing Nathanson `\cite[(3)]{Na23}`) for $\mathcal{G}(1)$ applied
to $\theta \in (0, 1]$: $b_{n+1} / b_n \ge b_n - 1 + 1 / b_n$. -/
theorem IsSpecialWgaa.ratio_b_one_ge {θ : ℝ} {a b : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hs : IsSpecialWgaa 1 θ a b) (n : ℕ) :
    (b n : ℝ) - 1 + 1 / (b n : ℝ) ≤ (b (n + 1) : ℝ) / b n := by
  have hb_eq_a : b = a := by
    ext m
    rw [hs.2 m, one_mul, Nat.ceil_natCast]
  subst hb_eq_a
  have hgua : IsGreedyUnderapprox θ b := hs.1
  have hbn : 2 ≤ b n := (hgua.two_le_and_rem_mem h0 h1 n).1
  have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast (show 0 < b n by omega)
  have hstep : ((b n ^ 2 - b n + 1 : ℕ) : ℝ) ≤ b (n + 1) := by
    exact_mod_cast hgua.step_sq_sub_add_one h0 h1 n
  have hle_sq : b n ≤ b n ^ 2 := by nlinarith
  have hcast : ((b n ^ 2 - b n + 1 : ℕ) : ℝ) = ((b n : ℝ) - 1) * (b n : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hle_sq, Nat.cast_pow, Nat.cast_one]
    ring
  rw [hcast] at hstep
  rw [le_div_iff₀ hbn_pos]
  have hmul : ((b n : ℝ) - 1 + 1 / (b n : ℝ)) * (b n : ℝ) =
      ((b n : ℝ) - 1) * (b n : ℝ) + 1 := by
    have hbn_ne : (b n : ℝ) ≠ 0 := hbn_pos.ne'
    field_simp
  linarith

/-- Proposition 2.2, case $t = 1$: for $\mathcal{G}(1)$ (the GUA) applied to
$\theta \in (0, 1]$, $\lim_{n \to \infty} b_{n+1} / b_n = \infty$. -/
theorem IsSpecialWgaa.tendsto_ratio_b_one {θ : ℝ} {a b : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hs : IsSpecialWgaa 1 θ a b) :
    Tendsto (fun n ↦ (b (n + 1) : ℝ) / b n) atTop atTop := by
  have hb_eq_a : b = a := by
    ext n
    rw [hs.2 n, one_mul, Nat.ceil_natCast]
  have hgua : IsGreedyUnderapprox θ b := hb_eq_a ▸ hs.1
  have ha_top : Tendsto b atTop atTop := hgua.tendsto_atTop h0 h1
  have ha_real : Tendsto (fun n ↦ (b n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha_top
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (ha_real.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hge := hs.ratio_b_one_ge h0 h1 n
  have hpos : (0 : ℝ) ≤ 1 / (b n : ℝ) := by positivity
  linarith

end Papers.arxiv_2302_01747
