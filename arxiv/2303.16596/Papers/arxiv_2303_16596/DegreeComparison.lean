module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.ExplodedPGF

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stochastic Dominance, $\varepsilon$-Transformations of Degree Laws, and Giant Comparison

Stochastic dominance orders for degree distributions and removal sequences, greedy
interval-overlap transport coupling, probability-mass $\varepsilon$-transformations, monotonicity
of $\rho_{\mathrm{CM}}$ under stochastic dominance, and the `p 0 = 0` counterexample from Remco
van der Hofstad and Manish Pandey, *Connectivity of random graphs after centrality-based vertex
removal* (`arXiv:2303.16596v1`).

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Definition A.10 (lines 431–433), Theorem A.6 (lines 501–505),
  and Appendix A (Lemmas A.1–A.2, lines 1422–1716).

## Formalization notes

- `erratum_stochDomPMF_zero_deg_counterexample` shows that `rhoCM_le_of_stochDomPMF` and
  `stochastic_ordering_configuration_model` require `p 0 = q 0 = 0`.
- `rhoCM_le_of_stochDomPMF` proves the literal inequality $\rho_{\mathrm{CM}}(\boldsymbol{p}) \le
  \rho_{\mathrm{CM}}(\boldsymbol{q})$ (`new.tex` lines 502–504) without assuming `0 < p 1` or
  `0 < q 1`; `stochastic_ordering_configuration_model` adds the standing Janson–Łuczak hypotheses
  `0 < p 1` and `0 < q 1` (`new.tex` line 483) to deduce `TendstoInConfigProb` convergence.
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Topology ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal
universe u v

/-! ### 1. Stochastic Dominance Orders for Degree Laws and Removal Sequences -/

/-- Upper-tail stochastic dominance $\boldsymbol{p} \preccurlyeq_{\mathrm{st}} \boldsymbol{q}$
on `PMF ℕ`. -/
def StochDomPMF (p q : PMF ℕ) : Prop :=
  ∀ K : ℕ, (∑' i : ℕ, if K ≤ i then (p i).toReal else 0) ≤
    ∑' i : ℕ, if K ≤ i then (q i).toReal else 0

theorem stochDomPMF_iff (p q : PMF ℕ) :
    StochDomPMF p q ↔ ∀ K : ℕ, (∑' i : ℕ, if K ≤ i then (p i).toReal else 0) ≤
      ∑' i : ℕ, if K ≤ i then (q i).toReal else 0 := Iff.rfl

private lemma summable_ite_ge {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) (K : ℕ) :
    Summable (fun i : ℕ ↦ if K ≤ i then f i else 0) :=
  Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact hf0 i; exact le_rfl])
    (fun i ↦ by split_ifs <;> [exact le_rfl; exact hf0 i]) hf

private lemma tsum_ite_ge_eq_sub {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) (K : ℕ) :
    (∑' i : ℕ, if K ≤ i then f i else 0) = (∑' i : ℕ, f i) - ∑ i ∈ Finset.range K, f i := by
  have h1 := hf.sum_add_tsum_nat_add K
  have h2 := (summable_ite_ge hf0 hf K).sum_add_tsum_nat_add K
  have h0 : ∑ i ∈ Finset.range K, (if K ≤ i then f i else 0) = 0 := Finset.sum_eq_zero fun i hi ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) (not_lt.mpr h)
  have ht : (∑' i : ℕ, if K ≤ i + K then f (i + K) else 0) = ∑' i : ℕ, f (i + K) :=
    tsum_congr fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left K i) h
  rw [h0, zero_add, ht] at h2; linarith

/-- Characterization of `StochDomPMF` via cumulative distribution sums on `Finset.range K`. -/
theorem stochDomPMF_iff_range (p q : PMF ℕ) :
    StochDomPMF p q ↔
      ∀ K : ℕ, ∑ i ∈ Finset.range K, (q i).toReal ≤ ∑ i ∈ Finset.range K, (p i).toReal := by
  simp only [stochDomPMF_iff]; refine forall_congr' fun K ↦ ?_
  rw [tsum_ite_ge_eq_sub (fun _ ↦ ENNReal.toReal_nonneg) (summable_pmf_toReal p) K,
    tsum_ite_ge_eq_sub (fun _ ↦ ENNReal.toReal_nonneg) (summable_pmf_toReal q) K,
    tsum_pmf_toReal p, tsum_pmf_toReal q]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem StochDomPMF.refl (p : PMF ℕ) : StochDomPMF p p := fun _ ↦ le_rfl
theorem StochDomPMF.trans {p q r : PMF ℕ} (hpq : StochDomPMF p q) (hqr : StochDomPMF q r) :
    StochDomPMF p r := fun K ↦ (hpq K).trans (hqr K)
theorem StochDomPMF.antisymm {p q : PMF ℕ} (hpq : StochDomPMF p q) (hqp : StochDomPMF q p) :
    p = q := by
  rw [stochDomPMF_iff_range] at hpq hqp; ext K
  have h1 := le_antisymm (hqp (K + 1)) (hpq (K + 1))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, le_antisymm (hqp K) (hpq K)] at h1
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top K), ← ENNReal.ofReal_toReal (q.apply_ne_top K),
    add_left_cancel h1]

private lemma sum_Ico_tail_eq {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) (N : ℕ) :
    (∑ K ∈ Finset.Ico 1 N, ∑' j : ℕ, if K ≤ j then f j else 0) =
      (∑ j ∈ Finset.range N, (j : ℝ) * f j) +
        ((N - 1 : ℕ) : ℝ) * (∑' j : ℕ, if N ≤ j then f j else 0) := by
  have hsplit (K : ℕ) (hK : K ∈ Finset.Ico 1 N) : (∑' j : ℕ, if K ≤ j then f j else 0) =
      (∑ j ∈ Finset.range N, if K ≤ j then f j else 0) + ∑' j : ℕ, if N ≤ j then f j else 0 := by
    rw [Finset.mem_Ico] at hK; rw [tsum_ite_ge_eq_sub hf0 hf K, tsum_ite_ge_eq_sub hf0 hf N]
    have hp : ∑ j ∈ Finset.range N, f j = (∑ j ∈ Finset.range N, if j < K then f j else 0) +
        ∑ j ∈ Finset.range N, if K ≤ j then f j else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j < K <;> simp [hj, show ¬K ≤ j ↔ j < K from not_le]
    have hl : ∑ j ∈ Finset.range N, (if j < K then f j else 0) = ∑ j ∈ Finset.range K, f j := by
      rw [← Finset.sum_filter, show (Finset.range N).filter (· < K) = Finset.range K from by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    linarith
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj; rw [← Finset.sum_filter]
  rw [show (Finset.Ico 1 N).filter (· ≤ j) = Finset.Ico 1 (j + 1) from by
    ext K; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
    Finset.sum_const, Nat.card_Ico, show j + 1 - 1 = j by omega, nsmul_eq_mul]

private lemma sum_range_deg_le_of_tail_le {f g : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : Summable f) (hg : Summable g) (hg1 : Summable (fun j : ℕ ↦ (j : ℝ) * g j))
    (hle : ∀ K : ℕ, 1 ≤ K → (∑' j : ℕ, if K ≤ j then f j else 0) ≤
      ∑' j : ℕ, if K ≤ j then g j else 0) (N : ℕ) :
    ∑ j ∈ Finset.range N, (j : ℝ) * f j ≤ ∑' j : ℕ, (j : ℝ) * g j := by
  have h1 : ∑ j ∈ Finset.range N, (j : ℝ) * f j ≤
      ∑ K ∈ Finset.Ico 1 N, ∑' j : ℕ, if K ≤ j then f j else 0 := by
    rw [sum_Ico_tail_eq hf0 hf N]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (tsum_nonneg fun j ↦ by split_ifs <;> [exact hf0 j; exact le_rfl]))
  have h2 : (∑ K ∈ Finset.Ico 1 N, ∑' j : ℕ, if K ≤ j then f j else 0) ≤
      ∑ K ∈ Finset.Ico 1 N, ∑' j : ℕ, if K ≤ j then g j else 0 :=
    Finset.sum_le_sum fun K hK ↦ hle K (Finset.mem_Ico.mp hK).1
  have hmul : ((N - 1 : ℕ) : ℝ) * (∑' j : ℕ, if N ≤ j then g j else 0) ≤
      ∑' j : ℕ, if N ≤ j then (j : ℝ) * g j else 0 := by
    rw [← tsum_mul_left]; refine ((summable_ite_ge hg0 hg N).mul_left _).tsum_le_tsum (fun j ↦ ?_)
      (summable_ite_ge (fun j ↦ mul_nonneg (Nat.cast_nonneg j) (hg0 j)) hg1 N)
    split_ifs with hN
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le N 1).trans hN) (hg0 j)
    · rw [mul_zero]
  have hsub := tsum_ite_ge_eq_sub (fun j ↦ mul_nonneg (Nat.cast_nonneg j) (hg0 j)) hg1 N
  have h3 : (∑ K ∈ Finset.Ico 1 N, ∑' j : ℕ, if K ≤ j then g j else 0) ≤
      ∑' j : ℕ, (j : ℝ) * g j := by rw [sum_Ico_tail_eq hg0 hg N]; linarith
  exact (h1.trans h2).trans h3

/-- Stochastic dominance preserves finite first moments and orders `pmfMean`. -/
theorem summable_pmfMean_of_stochDomPMF {p q : PMF ℕ} (hdom : StochDomPMF p q)
    (hq : Summable (fun j : ℕ ↦ (j : ℝ) * (q j).toReal)) :
    Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_deg_le_of_tail_le
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) (summable_pmf_toReal p)
    (summable_pmf_toReal q) hq fun K _ ↦ hdom K)

theorem pmfMean_le_of_stochDomPMF {p q : PMF ℕ} (hdom : StochDomPMF p q)
    (hq : Summable (fun j : ℕ ↦ (j : ℝ) * (q j).toReal)) : pmfMean p ≤ pmfMean q := by
  rw [pmfMean_def, pmfMean_def]
  exact (summable_pmfMean_of_stochDomPMF hdom hq).tsum_le_of_sum_range_le
    (sum_range_deg_le_of_tail_le (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (summable_pmf_toReal p) (summable_pmf_toReal q) hq fun K _ ↦ hdom K)

private lemma sum_Icc_two_odd (j : ℕ) :
    ∑ k ∈ Finset.Icc 2 j, (2 * k - 3) = if 2 ≤ j then j * (j - 2) + 1 else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases lt_trichotomy j 1 with hj0 | rfl | hj1
    · obtain rfl : j = 0 := by omega
      simp
    · simp [Finset.Icc_self]
    · have hle : 2 ≤ j + 1 := by omega
      have hle' : 2 ≤ j := by omega
      rw [Finset.sum_Icc_succ_top hle, ih]; simp only [hle, hle', ↓reduceIte]
      zify [hle', show 1 ≤ j by omega, hle, show 3 ≤ 2 * (j + 1) by omega]; ring

private lemma sum_Icc_two_even (j : ℕ) :
    ∑ k ∈ Finset.Icc 2 j, 2 * (k - 1) = j * (j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases lt_trichotomy j 1 with hj0 | rfl | hj1
    · obtain rfl : j = 0 := by omega
      simp
    · simp [Finset.Icc_self]
    · rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      zify [show 1 ≤ j by omega]; ring

private lemma tsum_ennreal_Icc_mul (c : ℕ → ℕ) (w : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, ((∑ k ∈ Finset.Icc 2 j, c k : ℕ) : ℝ≥0∞) * w j) =
      ∑' k : ℕ, if 2 ≤ k then (c k : ℝ≥0∞) * ∑' j : ℕ, if k ≤ j then w j else 0 else 0 := by
  have h1 (j : ℕ) : ((∑ k ∈ Finset.Icc 2 j, c k : ℕ) : ℝ≥0∞) * w j =
      ∑' k : ℕ, if 2 ≤ k ∧ k ≤ j then (c k : ℝ≥0∞) * w j else 0 := by
    rw [tsum_eq_sum (s := Finset.Icc 2 j) fun k hk ↦ by
      simp only [Finset.mem_Icc, not_and] at hk; by_cases hk2 : 2 ≤ k <;> simp [hk2, hk],
      Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Icc] at hk; simp [hk]
  simp_rw [h1]; rw [tsum_comm]; refine tsum_congr fun k ↦ ?_; by_cases hk : 2 ≤ k
  · simp only [hk, ↓reduceIte, true_and, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun j ↦ by split_ifs <;> simp
  · simp [hk]

/-- Supercriticality is preserved upward under `StochDomPMF` when `p 0 = 0` and `q 0 = 0`. -/
theorem isSupercriticalPMF_of_stochDomPMF {p q : PMF ℕ} (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hdom : StochDomPMF p q) (hsup : IsSupercriticalPMF p) : IsSupercriticalPMF q := by
  have helper (r : PMF ℕ) (hr0 : r 0 = 0) :
      ((1 : ℝ≥0∞) < ∑' k : ℕ, if 2 ≤ k then ((2 * k - 3 : ℕ) : ℝ≥0∞) *
        ∑' j : ℕ, if k ≤ j then r j else 0 else 0) ↔ IsSupercriticalPMF r := by
    let B : ℝ≥0∞ := ∑' j : ℕ, if 2 ≤ j then r j else 0
    have h1B : r 1 + B = 1 := by
      have hs : (∑' j : ℕ, r j) = r 1 + B := by
        rw [tsum_congr fun j ↦ show r j = (if j = 1 then r 1 else 0) +
          (if 2 ≤ j then r j else 0) by rcases j with _ | _ | j <;> simp [hr0], tsum_add,
          tsum_ite_eq]
      rw [← hs, r.tsum_coe]
    have hTB : (∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * r j else 0) + B =
        ∑' j : ℕ, ((∑ k ∈ Finset.Icc 2 j, (2 * k - 3) : ℕ) : ℝ≥0∞) * r j := by
      dsimp [B]; rw [← tsum_add]; refine tsum_congr fun j ↦ ?_; rw [sum_Icc_two_odd]
      rcases j with _ | _ | _ | j <;> [simp [hr0]; simp; simp; skip]
      simp only [show 3 ≤ j + 3 by omega, ↓reduceIte, show 2 ≤ j + 3 by omega, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul]
    rw [isSupercriticalPMF_iff, ← tsum_ennreal_Icc_mul (fun k ↦ 2 * k - 3) r, ← hTB, ← h1B]
    exact ENNReal.add_lt_add_iff_right fun h ↦ by simp [h] at h1B
  have htail (r : PMF ℕ) (k : ℕ) : (∑' i : ℕ, if k ≤ i then r i else 0) =
      ENNReal.ofReal (∑' i : ℕ, if k ≤ i then (r i).toReal else 0) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg;
      exact le_rfl]) (summable_ite_ge (fun _ ↦ ENNReal.toReal_nonneg) (summable_pmf_toReal r) k)]
    exact tsum_congr fun i ↦ by split_ifs <;> simp [ENNReal.ofReal_toReal (r.apply_ne_top i)]
  rw [← helper p hp0] at hsup; rw [← helper q hq0]
  refine hsup.trans_le (tsum_le_tsum fun k ↦ ?_); split_ifs
  · rw [htail p k, htail q k]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hdom k)) zero_le
  · exact le_rfl

/-- Upper-tail stochastic dominance $\boldsymbol{r} \preccurlyeq_{\boldsymbol{p}} \boldsymbol{r}'$
for removal sequences with respect to `p`. -/
def StochDomAlpha (p : PMF ℕ) (r r' : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, 1 ≤ K → (∑' i : ℕ, if K ≤ i then (p i).toReal * r i else 0) ≤
    ∑' i : ℕ, if K ≤ i then (p i).toReal * r' i else 0

theorem stochDomAlpha_iff (p : PMF ℕ) (r r' : ℕ → ℝ) :
    StochDomAlpha p r r' ↔ ∀ K : ℕ, 1 ≤ K →
      (∑' i : ℕ, if K ≤ i then (p i).toReal * r i else 0) ≤
        ∑' i : ℕ, if K ≤ i then (p i).toReal * r' i else 0 := Iff.rfl

private lemma pmf_mul_r_nonneg {p : PMF ℕ} (hp0 : p 0 = 0) {r : ℕ → ℝ} (hr : IsRemovalSeq r)
    (i : ℕ) : 0 ≤ (p i).toReal * r i := by
  rcases eq_or_ne i 0 with rfl | hi; · simp [hp0]
  · exact mul_nonneg ENNReal.toReal_nonneg (hr.nonneg (Nat.one_le_iff_ne_zero.mpr hi))

private lemma summable_pmf_mul_ite {p : PMF ℕ} {w : ℕ → ℝ} {K : ℕ}
    (hw : ∀ j : ℕ, K ≤ j → 0 ≤ w j ∧ w j ≤ 1) :
    Summable (fun j : ℕ ↦ if K ≤ j then (p j).toReal * w j else 0) :=
  Summable.of_nonneg_of_le
    (fun j ↦ by split_ifs with h <;> [exact mul_nonneg ENNReal.toReal_nonneg (hw j h).1; rfl])
    (fun j ↦ by
      split_ifs with h
      · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hw j h).2
      · exact ENNReal.toReal_nonneg) (summable_pmf_toReal p)

private lemma tsum_ite_ge_alpha_sub {p : PMF ℕ} {α : ℝ} {s : ℕ → ℝ} (hp0 : p 0 = 0)
    (hs : IsAlphaSeq p α s) (K : ℕ) :
    (∑' i : ℕ, if K ≤ i then (p i).toReal * s i else 0) =
      α - ∑ i ∈ Finset.range K, (p i).toReal * s i := by
  rw [tsum_ite_ge_eq_sub (pmf_mul_r_nonneg hp0 hs.isRemovalSeq)
    (summable_expectedRemoval hp0 hs.isRemovalSeq), ← expectedRemoval_def, hs.expectedRemoval_eq]

/-- Characterization of `StochDomAlpha` via cumulative removal sums on `Finset.range K`. -/
theorem stochDomAlpha_iff_range {p : PMF ℕ} {α : ℝ} {r r' : ℕ → ℝ} (hp0 : p 0 = 0)
    (hr : IsAlphaSeq p α r) (hr' : IsAlphaSeq p α r') :
    StochDomAlpha p r r' ↔
      ∀ K : ℕ, ∑ i ∈ Finset.range K, (p i).toReal * r' i ≤
        ∑ i ∈ Finset.range K, (p i).toReal * r i := by
  rw [stochDomAlpha_iff]; refine ⟨fun h K ↦ ?_, fun h K _ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos K with rfl | hK; · simp
    · have h1 := h K hK; rw [tsum_ite_ge_alpha_sub hp0 hr K, tsum_ite_ge_alpha_sub hp0 hr' K] at h1
      linarith
  · rw [tsum_ite_ge_alpha_sub hp0 hr K, tsum_ite_ge_alpha_sub hp0 hr' K]; linarith [h K]

theorem StochDomAlpha.refl (p : PMF ℕ) (r : ℕ → ℝ) : StochDomAlpha p r r := fun _ _ ↦ le_rfl
theorem StochDomAlpha.trans {p : PMF ℕ} {r₁ r₂ r₃ : ℕ → ℝ} (h₁ : StochDomAlpha p r₁ r₂)
    (h₂ : StochDomAlpha p r₂ r₃) : StochDomAlpha p r₁ r₃ := fun K hK ↦ (h₁ K hK).trans (h₂ K hK)

/-- Stochastic dominance `r ≼_p r'` orders expected stub-removal `expectedDegRemoval`. -/
theorem expectedDegRemoval_le_of_stochDomAlpha {p : PMF ℕ} {r r' : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hr' : IsRemovalSeq r') (hdom : StochDomAlpha p r r') :
    expectedDegRemoval p r ≤ expectedDegRemoval p r' := by
  rw [expectedDegRemoval_def, expectedDegRemoval_def]; simp_rw [mul_assoc]
  exact ((summable_expectedDegRemoval hp0 hmean hr).congr fun _ ↦
      mul_assoc _ _ _).tsum_le_of_sum_range_le
    (sum_range_deg_le_of_tail_le (pmf_mul_r_nonneg hp0 hr) (pmf_mul_r_nonneg hp0 hr')
      (summable_expectedRemoval hp0 hr) (summable_expectedRemoval hp0 hr')
      ((summable_expectedDegRemoval hp0 hmean hr').congr fun _ ↦ mul_assoc _ _ _) hdom)

/-- Stochastic dominance `r' ≼_p r` gives `nuENNReal p r ≤ nuENNReal p r'`. -/
theorem nuENNReal_le_of_stochDomAlpha {p : PMF ℕ} {r r' : ℕ → ℝ} (hr : IsRemovalSeq r)
    (hr' : IsRemovalSeq r') (hdom : StochDomAlpha p r' r) :
    nuENNReal p r ≤ nuENNReal p r' := by
  rw [nuENNReal_def, nuENNReal_def]; refine ENNReal.div_le_div_right ?_ _
  have htail (k : ℕ) (hk : 1 ≤ k) :
      (∑' j : ℕ, if k ≤ j then ENNReal.ofReal (1 - r j) * p j else 0) ≤
        ∑' j : ℕ, if k ≤ j then ENNReal.ofReal (1 - r' j) * p j else 0 := by
    have heq (s : ℕ → ℝ) (hs : IsRemovalSeq s) :
        (∑' j : ℕ, if k ≤ j then ENNReal.ofReal (1 - s j) * p j else 0) =
          ENNReal.ofReal (∑' j : ℕ, if k ≤ j then (p j).toReal * (1 - s j) else 0) := by
      have hs1 := summable_pmf_mul_ite (p := p) (w := fun j ↦ 1 - s j) (K := k)
        fun j hj ↦ ⟨hs.one_sub_nonneg (hk.trans hj), hs.one_sub_le_one (hk.trans hj)⟩
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by
        split_ifs with hj <;> [exact mul_nonneg ENNReal.toReal_nonneg
          (hs.one_sub_nonneg (hk.trans hj)); exact le_rfl]) hs1]
      exact tsum_congr fun j ↦ by
        split_ifs with hj
        · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (p.apply_ne_top j), mul_comm]
        · exact ENNReal.ofReal_zero.symm
    have hdiff (s : ℕ → ℝ) (hs : IsRemovalSeq s) :
        (∑' j : ℕ, if k ≤ j then (p j).toReal * (1 - s j) else 0) =
          (∑' j : ℕ, if k ≤ j then (p j).toReal else 0) -
            (∑' j : ℕ, if k ≤ j then (p j).toReal * s j else 0) := by
      have hsub := (summable_ite_ge (fun _ ↦ ENNReal.toReal_nonneg)
        (summable_pmf_toReal p) k).tsum_sub (summable_pmf_mul_ite (p := p) fun j hj ↦
          ⟨hs.nonneg (hk.trans hj), hs.le_one (hk.trans hj)⟩)
      exact (tsum_congr fun j ↦ by split_ifs <;> ring).trans hsub
    rw [heq r hr, heq r' hr']; refine ENNReal.ofReal_le_ofReal ?_
    rw [hdiff r hr, hdiff r' hr']; linarith [hdom k hk]
  have hid (s : ℕ → ℝ) :
      (∑' j : ℕ, ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - s j)) * p j) =
        ∑' k : ℕ, if 2 ≤ k then ((2 * (k - 1) : ℕ) : ℝ≥0∞) *
          (∑' j : ℕ, if k ≤ j then ENNReal.ofReal (1 - s j) * p j else 0) else 0 := by
    rw [← tsum_ennreal_Icc_mul (fun k ↦ 2 * (k - 1)) (fun j ↦ ENNReal.ofReal (1 - s j) * p j)]
    refine tsum_congr fun j ↦ ?_; rw [sum_Icc_two_even, ← mul_assoc]
    rcases j with _ | _ | j <;> [simp; simp; skip]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul,
      show j + 2 - 1 = j + 1 by omega]; push_cast; ring_nf
  rw [hid r, hid r']; refine tsum_le_tsum fun k ↦ ?_
  split_ifs with hk; · exact mul_le_mul_of_nonneg_left (htail k (by omega)) zero_le
  · exact le_rfl

/-- `bottomRemovalSeq p α` is minimal in `StochDomAlpha p` among all $\alpha$-sequences. -/
theorem bottomRemovalSeq_stochDom_le {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hr : IsAlphaSeq p α r) : StochDomAlpha p (bottomRemovalSeq p α) r := by
  have hb := isAlphaSeq_bottomRemovalSeq hp0 hr.alpha_mem; intro K hK
  rcases le_or_gt K (bottomAlphaQuantile p α) with hKl | hlK
  · rw [tsum_ite_ge_alpha_sub hp0 hb K, tsum_ite_ge_alpha_sub hp0 hr K]
    refine sub_le_sub_left (Finset.sum_le_sum fun i hi ↦ ?_) α
    rw [Finset.mem_range] at hi; rw [bottomRemovalSeq_apply]
    simp only [hi.trans_le hKl, ↓reduceIte, mul_one]
    rcases eq_or_ne i 0 with rfl | hi0; · simp [hp0]
    · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
        (hr.isRemovalSeq.le_one (Nat.one_le_iff_ne_zero.mpr hi0))
  · have hz : (∑' i : ℕ, if K ≤ i then (p i).toReal * bottomRemovalSeq p α i else 0) = 0 := by
      rw [tsum_congr fun i ↦ ?_, tsum_zero]; split_ifs with hKi
      · simp [bottomRemovalSeq_apply, show ¬i < bottomAlphaQuantile p α by omega,
          show i ≠ bottomAlphaQuantile p α by omega]
      · rfl
    rw [hz]; exact tsum_nonneg fun i ↦ by
      split_ifs with hKi
      · exact mul_nonneg ENNReal.toReal_nonneg (hr.isRemovalSeq.nonneg (hK.trans hKi))
      · exact le_rfl

/-- `topRemovalSeq p α` is maximal in `StochDomAlpha p` among all $\alpha$-sequences. -/
theorem le_topRemovalSeq_stochDom {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hr : IsAlphaSeq p α r) : StochDomAlpha p r (topRemovalSeq p α) := by
  have ht := isAlphaSeq_topRemovalSeq hp0 hr.alpha_mem; intro K hK
  rcases le_or_gt K (topAlphaQuantile p α) with hKk | hkK
  · rw [tsum_ite_ge_alpha_sub hp0 hr K, tsum_ite_ge_alpha_sub hp0 ht K]
    have h0 : ∑ i ∈ Finset.range K, (p i).toReal * topRemovalSeq p α i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        simp [topRemovalSeq_apply, show i < topAlphaQuantile p α by omega]
    rw [h0, sub_zero]
    exact sub_le_self _ (Finset.sum_nonneg fun i _ ↦ pmf_mul_r_nonneg hp0 hr.isRemovalSeq i)
  · refine (summable_pmf_mul_ite (p := p) fun j hj ↦
      ⟨hr.isRemovalSeq.nonneg (hK.trans hj), hr.isRemovalSeq.le_one (hK.trans hj)⟩).tsum_le_tsum
        (fun i ↦ ?_) (summable_pmf_mul_ite (p := p) fun j hj ↦
          ⟨ht.isRemovalSeq.nonneg (hK.trans hj), ht.isRemovalSeq.le_one (hK.trans hj)⟩)
    split_ifs with hKi
    · simp only [topRemovalSeq_apply, show ¬i < topAlphaQuantile p α by omega,
        show i ≠ topAlphaQuantile p α by omega, ↓reduceIte, mul_one]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hr.isRemovalSeq.le_one (hK.trans hKi))
    · exact le_rfl

/-! ### 2. General Interval-Overlap Greedy Transport Coupling -/

private noncomputable def greedyS' (a b : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, max (a k - b k) 0
private noncomputable def greedyT' (a b : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, max (b k - a k) 0

/-- Interval-overlap greedy transport matrix $\varepsilon_{i,j}$ shifting excess mass from
smaller indices $i$ to larger indices $j$ under cumulative dominance. -/
noncomputable def greedyTransport (a b : ℕ → ℝ) (i j : ℕ) : ℝ :=
  max 0 (min (∑ k ∈ Finset.range (i + 1), max (a k - b k) 0)
      (∑ k ∈ Finset.range (j + 1), max (b k - a k) 0) -
    max (∑ k ∈ Finset.range i, max (a k - b k) 0)
      (∑ k ∈ Finset.range j, max (b k - a k) 0))

theorem greedyTransport_def (a b : ℕ → ℝ) (i j : ℕ) :
    greedyTransport a b i j =
      max 0 (min (∑ k ∈ Finset.range (i + 1), max (a k - b k) 0)
          (∑ k ∈ Finset.range (j + 1), max (b k - a k) 0) -
        max (∑ k ∈ Finset.range i, max (a k - b k) 0)
          (∑ k ∈ Finset.range j, max (b k - a k) 0)) := by unfold greedyTransport; rfl

theorem greedyTransport_nonneg (a b : ℕ → ℝ) (i j : ℕ) : 0 ≤ greedyTransport a b i j :=
  le_max_left _ _

private lemma greedyS'_le_succ (a b : ℕ → ℝ) (m : ℕ) : greedyS' a b m ≤ greedyS' a b (m + 1) := by
  dsimp [greedyS']; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (le_max_right _ _)
private lemma greedyT'_le_succ (a b : ℕ → ℝ) (m : ℕ) : greedyT' a b m ≤ greedyT' a b (m + 1) := by
  dsimp [greedyT']; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (le_max_right _ _)

private lemma greedyT'_succ_le_greedyS' {a b : ℕ → ℝ}
    (hdom : ∀ K : ℕ, ∑ i ∈ Finset.range K, b i ≤ ∑ i ∈ Finset.range K, a i) (j : ℕ) :
    greedyT' a b (j + 1) ≤ greedyS' a b j := by
  have hsum_eq (m : ℕ) : greedyS' a b m - greedyT' a b m = ∑ k ∈ Finset.range m, (a k - b k) := by
    rw [greedyS', greedyT', ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases le_total (a k) (b k) with h | h <;>
      [rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)];
       rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]] <;> ring
  rcases le_total (a j) (b j) with h | h
  · have hSj : greedyS' a b (j + 1) = greedyS' a b j := by
      rw [greedyS', Finset.sum_range_succ, max_eq_right (sub_nonpos.mpr h), add_zero]; rfl
    have hsub := hsum_eq (j + 1); rw [Finset.sum_sub_distrib] at hsub; linarith [hdom (j + 1)]
  · have hTj : greedyT' a b (j + 1) = greedyT' a b j := by
      rw [greedyT', Finset.sum_range_succ, max_eq_right (sub_nonpos.mpr h), add_zero]; rfl
    have hsub := hsum_eq j; rw [Finset.sum_sub_distrib] at hsub; linarith [hdom j]

/-- Greedy transport vanishes on and below the diagonal (`j ≤ i`). -/
theorem greedyTransport_eq_zero_of_ge {a b : ℕ → ℝ}
    (hdom : ∀ K : ℕ, ∑ i ∈ Finset.range K, b i ≤ ∑ i ∈ Finset.range K, a i)
    {i j : ℕ} (hij : j ≤ i) : greedyTransport a b i j = 0 := by
  change max 0 (min (greedyS' a b (i + 1)) (greedyT' a b (j + 1)) -
    max (greedyS' a b i) (greedyT' a b j)) = 0
  rw [max_eq_left_iff, sub_nonpos]
  have hmono : greedyS' a b j ≤ greedyS' a b i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun _ _ _ ↦ le_max_right _ _
  exact (min_le_right _ _).trans (((greedyT'_succ_le_greedyS' hdom j).trans hmono).trans
    (le_max_left _ _))

private lemma interval_overlap_eq {u v x y : ℝ} (huv : u ≤ v) (hxy : x ≤ y) :
    max 0 (min v y - max u x) = max u (min v y) - max u (min v x) := by
  simp only [max_def, min_def]; split_ifs <;> linarith

private lemma sum_range_greedyTransport_eq (a b : ℕ → ℝ) (i M : ℕ) :
    ∑ j ∈ Finset.range M, greedyTransport a b i j =
      max (greedyS' a b i) (min (greedyS' a b (i + 1)) (greedyT' a b M)) - greedyS' a b i := by
  have hstep (j : ℕ) : greedyTransport a b i j =
      max (greedyS' a b i) (min (greedyS' a b (i + 1)) (greedyT' a b (j + 1))) -
        max (greedyS' a b i) (min (greedyS' a b (i + 1)) (greedyT' a b j)) :=
    interval_overlap_eq (greedyS'_le_succ a b i) (greedyT'_le_succ a b j)
  have hS0 : 0 ≤ greedyS' a b i := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hS1 : 0 ≤ greedyS' a b (i + 1) := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  simp_rw [hstep]
  rw [Finset.sum_range_sub fun j ↦
      max (greedyS' a b i) (min (greedyS' a b (i + 1)) (greedyT' a b j)),
    show greedyT' a b 0 = 0 by simp [greedyT'], min_eq_right hS1, max_eq_left hS0]

theorem sum_range_greedyTransport_le (a b : ℕ → ℝ) (i M : ℕ) :
    ∑ j ∈ Finset.range M, greedyTransport a b i j ≤ max (a i - b i) 0 := by
  rw [sum_range_greedyTransport_eq]
  have hle : max (greedyS' a b i) (min (greedyS' a b (i + 1)) (greedyT' a b M)) ≤
      greedyS' a b (i + 1) := max_le (greedyS'_le_succ a b i) (min_le_left _ _)
  have hsucc : greedyS' a b (i + 1) = greedyS' a b i + max (a i - b i) 0 :=
    Finset.sum_range_succ _ i
  linarith

theorem sum_range_greedyTransport_col {a b : ℕ → ℝ}
    (hdom : ∀ K : ℕ, ∑ i ∈ Finset.range K, b i ≤ ∑ i ∈ Finset.range K, a i) (j : ℕ) :
    ∑ i ∈ Finset.range j, greedyTransport a b i j = max (b j - a j) 0 := by
  have hstep (i : ℕ) : greedyTransport a b i j =
      max (greedyT' a b j) (min (greedyT' a b (j + 1)) (greedyS' a b (i + 1))) -
        max (greedyT' a b j) (min (greedyT' a b (j + 1)) (greedyS' a b i)) := by
    change max 0 (min (greedyS' a b (i + 1)) (greedyT' a b (j + 1)) -
      max (greedyS' a b i) (greedyT' a b j)) = _
    rw [min_comm (greedyS' a b (i + 1)), max_comm (greedyS' a b i)]
    exact interval_overlap_eq (greedyT'_le_succ a b j) (greedyS'_le_succ a b i)
  have hT0 : 0 ≤ greedyT' a b j := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hT1 : 0 ≤ greedyT' a b (j + 1) := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  simp_rw [hstep]
  rw [Finset.sum_range_sub fun i ↦
      max (greedyT' a b j) (min (greedyT' a b (j + 1)) (greedyS' a b i)),
    show greedyS' a b 0 = 0 by simp [greedyS'], min_eq_right hT1, max_eq_left hT0,
    min_eq_left (greedyT'_succ_le_greedyS' hdom j), max_eq_right (greedyT'_le_succ a b j),
    greedyT', Finset.sum_range_succ]
  change greedyT' a b j + max (b j - a j) 0 - greedyT' a b j = _; ring

theorem tendsto_sum_range_greedyTransport_row {a b : ℕ → ℝ} (hsa : Summable a) (hsb : Summable b)
    (htsum : (∑' i : ℕ, a i) = ∑' i : ℕ, b i) (i : ℕ) :
    Tendsto (fun M ↦ ∑ j ∈ Finset.range M, greedyTransport a b i j) atTop
      (𝓝 (max (a i - b i) 0)) := by
  have hpos : Summable (fun k : ℕ ↦ max (a k - b k) 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun k ↦ max_le (le_abs_self _) (abs_nonneg _)) (hsa.sub hsb).abs
  have hneg : Summable (fun k : ℕ ↦ max (b k - a k) 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun k ↦ max_le (le_abs_self _) (abs_nonneg _)) (hsb.sub hsa).abs
  have hPQ : (∑' k : ℕ, max (a k - b k) 0) = ∑' k : ℕ, max (b k - a k) 0 := by
    have hsub := hpos.tsum_sub hneg
    have hdiff : (fun k : ℕ ↦ max (a k - b k) 0 - max (b k - a k) 0) = fun k ↦ a k - b k := by
      ext k; rcases le_total (a k) (b k) with hk | hk <;>
        [rw [max_eq_right (sub_nonpos.mpr hk), max_eq_left (sub_nonneg.mpr hk)];
         rw [max_eq_left (sub_nonneg.mpr hk), max_eq_right (sub_nonpos.mpr hk)]] <;> ring
    rw [hdiff, hsa.tsum_sub hsb, htsum, sub_self] at hsub; linarith
  have hSi_le : greedyS' a b (i + 1) ≤ ∑' k : ℕ, max (b k - a k) 0 := by
    rw [← hPQ, greedyS']
    exact hpos.sum_le_tsum (Finset.range (i + 1)) fun _ _ ↦ le_max_right _ _
  simp_rw [sum_range_greedyTransport_eq]
  have hlim := (((tendsto_const_nhds (x := greedyS' a b i)).max
    ((tendsto_const_nhds (x := greedyS' a b (i + 1))).min
      hneg.hasSum.tendsto_sum_nat)).sub_const (greedyS' a b i))
  have hlim_eq : max (greedyS' a b i)
      (min (greedyS' a b (i + 1)) (∑' k : ℕ, max (b k - a k) 0)) - greedyS' a b i =
      max (a i - b i) 0 := by
    rw [min_eq_left hSi_le, max_eq_right (greedyS'_le_succ a b i),
      show greedyS' a b (i + 1) = greedyS' a b i + max (a i - b i) 0 from Finset.sum_range_succ _ i,
      add_sub_cancel_left]
  exact hlim_eq ▸ hlim

theorem tsum_greedyTransport_row {a b : ℕ → ℝ} (hsa : Summable a) (hsb : Summable b)
    (htsum : (∑' i : ℕ, a i) = ∑' i : ℕ, b i) (i : ℕ) :
    (∑' j : ℕ, greedyTransport a b i j) = max (a i - b i) 0 :=
  ((hasSum_iff_tendsto_nat_of_nonneg (greedyTransport_nonneg a b i) (max (a i - b i) 0)).mpr
    (tendsto_sum_range_greedyTransport_row hsa hsb htsum i)).tsum_eq

theorem tsum_greedyTransport_col {a b : ℕ → ℝ}
    (hdom : ∀ K : ℕ, ∑ i ∈ Finset.range K, b i ≤ ∑ i ∈ Finset.range K, a i) (j : ℕ) :
    (∑' i : ℕ, greedyTransport a b i j) = max (b j - a j) 0 := by
  rw [tsum_eq_sum (s := Finset.range j) fun i hi ↦
    greedyTransport_eq_zero_of_ge hdom (not_lt.mp (Finset.mem_range.not.mp hi))]
  exact sum_range_greedyTransport_col hdom j

/-! ### 3. PMF $\varepsilon$-Transformations and Lemma A.2 -/

/-- Asymptotic giant component proportion $\rho_{\mathrm{CM}}(\boldsymbol{p}) = 1 - g_p(\xi_p)$
in the configuration model with limiting degree law `p`. -/
noncomputable def rhoCM (p : PMF ℕ) : ℝ := 1 - pmfPGF p (halfEdgeExtinction p)

theorem rhoCM_def (p : PMF ℕ) : rhoCM p = 1 - pmfPGF p (halfEdgeExtinction p) := by
  unfold rhoCM; rfl

private lemma halfEdgeExtinction_mem_Icc (p : PMF ℕ) :
    halfEdgeExtinction p ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp1 : p 1 = 0
  · by_cases hsup : IsSupercriticalPMF p
    · rw [halfEdgeExtinction_eq_zero_of_supercritical hp1 hsup]; exact ⟨le_rfl, zero_le_one⟩
    · have hsum_le : (∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0) ≤ 0 := by
        simpa [isSupercriticalPMF_iff, hp1] using hsup
      have hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal) :=
        summable_of_ne_finset_zero (s := Finset.range 3) fun j hj ↦ by
          have hj3 : 3 ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
          have h0 := le_antisymm ((le_tsum _ j).trans hsum_le) zero_le
          simp only [hj3, ↓reduceIte, mul_eq_zero, Nat.cast_eq_zero] at h0
          simp [h0.resolve_left (by omega)]
      rw [halfEdgeExtinction_eq_one_of_not_supercritical hmean hsup]; exact ⟨zero_le_one, le_rfl⟩
  · rw [halfEdgeExtinction_of_pos (pos_iff_ne_zero.mpr hp1)]
    let S := {s : ℝ | s ∈ Set.Ioc (0 : ℝ) 1 ∧ pmfPGFDeriv p s = pmfMean p * s}
    have h1 : (1 : ℝ) ∈ S := ⟨⟨zero_lt_one, le_rfl⟩, by simp⟩
    exact ⟨le_csInf ⟨1, h1⟩ fun s hs ↦ hs.1.1.le, csInf_le ⟨0, fun s hs ↦ hs.1.1.le⟩ h1⟩

private lemma summable_pmfPGF_term (p : PMF ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Summable (fun j : ℕ ↦ (p j).toReal * s ^ j) :=
  Summable.of_nonneg_of_le (fun j ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs0 j))
    (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs0 hs1))
    (summable_pmf_toReal p)

theorem rhoCM_nonneg (p : PMF ℕ) : 0 ≤ rhoCM p := by
  have hη := halfEdgeExtinction_mem_Icc p
  rw [rhoCM_def, sub_nonneg, pmfPGF_def, ← tsum_pmf_toReal p]
  exact (summable_pmfPGF_term p hη.1 hη.2).tsum_le_tsum
    (fun j ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hη.1 hη.2))
    (summable_pmf_toReal p)

theorem rhoCM_eq_zero_of_not_supercritical {p : PMF ℕ}
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hnsup : ¬ IsSupercriticalPMF p) :
    rhoCM p = 0 := by
  rw [rhoCM_def, halfEdgeExtinction_eq_one_of_not_supercritical hmean hnsup, pmfPGF_one, sub_self]

private noncomputable def pmfEpsClamp (p : PMF ℕ) (k l : ℕ) (ε : ℝ) : ℝ :=
  if 1 ≤ l then max 0 (min ε (p k).toReal) else 0

private noncomputable def pmfEpsRaw (p : PMF ℕ) (k l : ℕ) (ε : ℝ) (i : ℕ) : ℝ≥0∞ :=
  if 1 ≤ l then
    if i = k then p k - ENNReal.ofReal (pmfEpsClamp p k l ε)
    else if i = k + l then p (k + l) + ENNReal.ofReal (pmfEpsClamp p k l ε) else p i
  else p i

private lemma tsum_pmfEpsRaw (p : PMF ℕ) (k l : ℕ) (ε : ℝ) :
    (∑' i : ℕ, pmfEpsRaw p k l ε i) = 1 := by
  by_cases hl : 1 ≤ l
  · have hle : ENNReal.ofReal (pmfEpsClamp p k l ε) ≤ p k := by
      simp only [pmfEpsClamp, hl, ↓reduceIte]
      exact (ENNReal.ofReal_le_ofReal (max_le ENNReal.toReal_nonneg (min_le_right _ _))).trans
        (ENNReal.ofReal_toReal (p.apply_ne_top k)).le
    have hpt (i : ℕ) : pmfEpsRaw p k l ε i +
        (if i = k then ENNReal.ofReal (pmfEpsClamp p k l ε) else 0) =
        p i + (if i = k + l then ENNReal.ofReal (pmfEpsClamp p k l ε) else 0) := by
      dsimp [pmfEpsRaw]; simp only [hl, ↓reduceIte]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, show ¬i = i + l by omega, add_zero]
        exact tsub_add_cancel_of_le hle
      · by_cases hik2 : i = k + l
        · subst hik2; simp [show l ≠ 0 by omega]
        · simp [hik, hik2]
    have hsum := congrArg (fun f : ℕ → ℝ≥0∞ ↦ ∑' i, f i) (funext hpt)
    simp only [tsum_add, tsum_ite_eq, p.tsum_coe] at hsum
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hsum
  · simp [pmfEpsRaw, hl, p.tsum_coe]

/-- PMF $\varepsilon$-transformation shifting mass $\varepsilon$ from degree $k$ to degree $k + l$
(well-defined when `1 ≤ l`, `0 ≤ ε`, and `ε ≤ (p k).toReal`). -/
noncomputable def pmfEpsTransform (p : PMF ℕ) (k l : ℕ) (ε : ℝ) : PMF ℕ :=
  ⟨pmfEpsRaw p k l ε, tsum_pmfEpsRaw p k l ε ▸ CompleteLattice.summable.hasSum⟩

private lemma pmfEpsTransform_toReal_eq {p : PMF ℕ} {k l : ℕ} {ε : ℝ} (hl : 1 ≤ l)
    (hε0 : 0 ≤ ε) (hεk : ε ≤ (p k).toReal) (j : ℕ) :
    (pmfEpsTransform p k l ε j).toReal =
      (p j).toReal + (if j = k + l then ε else 0) - (if j = k then ε else 0) := by
  change (pmfEpsRaw p k l ε j).toReal = _
  have hcl : pmfEpsClamp p k l ε = ε := by simp [pmfEpsClamp, hl, min_eq_left hεk, max_eq_right hε0]
  have hle : ENNReal.ofReal ε ≤ p k :=
    (ENNReal.ofReal_le_ofReal hεk).trans (ENNReal.ofReal_toReal (p.apply_ne_top k)).le
  dsimp [pmfEpsRaw]; simp only [hl, ↓reduceIte, hcl]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, show ¬j = j + l by omega,
      ENNReal.toReal_sub_of_le hle (p.apply_ne_top j), ENNReal.toReal_ofReal hε0, add_zero]
  · by_cases hjl : j = k + l
    · subst hjl; simp only [hjk, ↓reduceIte,
        ENNReal.toReal_add (p.apply_ne_top _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε0, sub_zero]
    · simp [hjk, hjl]

theorem pmfEpsTransform_apply_first {p : PMF ℕ} {k l : ℕ} {ε : ℝ} (hl : 1 ≤ l)
    (hε0 : 0 ≤ ε) (hεk : ε ≤ (p k).toReal) :
    (pmfEpsTransform p k l ε k).toReal = (p k).toReal - ε := by
  rw [pmfEpsTransform_toReal_eq hl hε0 hεk k]; simp [show l ≠ 0 by omega]

theorem pmfEpsTransform_apply_add {p : PMF ℕ} {k l : ℕ} {ε : ℝ} (hl : 1 ≤ l)
    (hε0 : 0 ≤ ε) (hεk : ε ≤ (p k).toReal) :
    (pmfEpsTransform p k l ε (k + l)).toReal = (p (k + l)).toReal + ε := by
  rw [pmfEpsTransform_toReal_eq hl hε0 hεk (k + l)]; simp [show l ≠ 0 by omega]

theorem pmfEpsTransform_apply_of_ne {p : PMF ℕ} {k l i : ℕ} {ε : ℝ}
    (hi1 : i ≠ k) (hi2 : i ≠ k + l) : pmfEpsTransform p k l ε i = p i := by
  change pmfEpsRaw p k l ε i = p i
  by_cases hl : 1 ≤ l <;> simp [pmfEpsRaw, hl, hi1, hi2]

@[simp] theorem pmfEpsTransform_zero (p : PMF ℕ) (k l : ℕ) : pmfEpsTransform p k l 0 = p := by
  ext i; change pmfEpsRaw p k l 0 i = p i; dsimp [pmfEpsRaw, pmfEpsClamp]
  split_ifs <;> simp [*]

private lemma pmfEpsTransform_step_toReal {p : PMF ℕ} {i j : ℕ} {ε : ℝ} (hij : i < j)
    (hε0 : 0 ≤ ε) (hεi : ε ≤ (p i).toReal) (m : ℕ) :
    (pmfEpsTransform p i (j - i) ε m).toReal =
      (p m).toReal - (if m = i then ε else 0) + (if m = j then ε else 0) := by
  rw [pmfEpsTransform_toReal_eq (by omega) hε0 hεi m, Nat.add_sub_cancel' hij.le]; ring

private lemma summable_pmfEps_weight {p : PMF ℕ} {k l : ℕ} {ε : ℝ} (hl : 1 ≤ l)
    (hε0 : 0 ≤ ε) (hεk : ε ≤ (p k).toReal) {w : ℕ → ℝ}
    (hw : Summable (fun j : ℕ ↦ w j * (p j).toReal)) :
    Summable (fun j : ℕ ↦ w j * (pmfEpsTransform p k l ε j).toReal) ∧
      (∑' j : ℕ, w j * (pmfEpsTransform p k l ε j).toReal) =
        (∑' j : ℕ, w j * (p j).toReal) + w (k + l) * ε - w k * ε := by
  have heq (j : ℕ) : w j * (pmfEpsTransform p k l ε j).toReal =
      w j * (p j).toReal + (if j = k + l then w (k + l) * ε else 0) -
        (if j = k then w k * ε else 0) := by
    rw [pmfEpsTransform_toReal_eq hl hε0 hεk j]; split_ifs <;> simp_all <;> ring
  have hs1 : Summable (fun j : ℕ ↦ if j = k + l then w (k + l) * ε else 0) :=
    summable_of_ne_finset_zero (s := {k + l}) fun j hj ↦ by simp_all
  have hs2 : Summable (fun j : ℕ ↦ if j = k then w k * ε else 0) :=
    summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by simp_all
  refine ⟨((hw.add hs1).sub hs2).congr fun j ↦ (heq j).symm, ?_⟩
  simp_rw [heq]; rw [(hw.add hs1).tsum_sub hs2, hw.tsum_add hs1, tsum_ite_eq, tsum_ite_eq]

private lemma pmfMean_pmfEpsTransform {p : PMF ℕ} {k l : ℕ} {ε : ℝ}
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hl : 1 ≤ l) (hε0 : 0 ≤ ε)
    (hεk : ε ≤ (p k).toReal) : pmfMean (pmfEpsTransform p k l ε) = pmfMean p + (l : ℝ) * ε := by
  rw [pmfMean_def, pmfMean_def, (summable_pmfEps_weight hl hε0 hεk hmean).2, Nat.cast_add]; ring

private lemma pmfPGF_pmfEpsTransform {p : PMF ℕ} {k l : ℕ} {ε s : ℝ} (hl : 1 ≤ l)
    (hε0 : 0 ≤ ε) (hεk : ε ≤ (p k).toReal) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    pmfPGF (pmfEpsTransform p k l ε) s = pmfPGF p s - ε * s ^ k * (1 - s ^ l) := by
  have h := (summable_pmfEps_weight hl hε0 hεk (w := fun j ↦ s ^ j)
    ((summable_pmfPGF_term p hs0 hs1).congr fun j ↦ mul_comm _ _)).2
  simp_rw [pmfPGF_def, mul_comm ((_ : PMF ℕ) _).toReal _]; rw [h, pow_add]; ring

private lemma pmfPGFDeriv_pmfEpsTransform {p : PMF ℕ} {k l : ℕ} {ε s : ℝ}
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hl : 1 ≤ l) (hε0 : 0 ≤ ε)
    (hεk : ε ≤ (p k).toReal) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    pmfPGFDeriv (pmfEpsTransform p k l ε) s =
      pmfPGFDeriv p s + ((k + l : ℕ) : ℝ) * ε * s ^ (k + l - 1) - (k : ℝ) * ε * s ^ (k - 1) := by
  have hs_d : Summable (fun j : ℕ ↦ (j : ℝ) * s ^ (j - 1) * (p j).toReal) :=
    (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (pow_nonneg hs0 _))
      (fun _ ↦ mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs0 hs1)) hmean).congr
      fun j ↦ by ring
  have h := (summable_pmfEps_weight hl hε0 hεk hs_d).2
  simp_rw [pmfPGFDeriv_eq_tsum_sub_one, mul_right_comm ((_ : ℕ) : ℝ) ((_ : PMF ℕ) _).toReal _]
  rw [h]; ring

private lemma eps_poly_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (k : ℝ) * s ^ (k - 1) + (l : ℝ) * s - ((k + l : ℕ) : ℝ) * s ^ (k + l - 1) := by
  have hs0 : 0 < s := hs.1; have hs1 : s < 1 := hs.2
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rcases l with _ | m; · omega
    have hid : (1 : ℝ) * s ^ (1 - 1) + ((m + 1 : ℕ) : ℝ) * s -
        ((1 + (m + 1) : ℕ) : ℝ) * s ^ (1 + (m + 1) - 1) =
        (1 - s ^ (m + 1)) + ((m + 1 : ℕ) : ℝ) * s * (1 - s ^ m) := by
      simp only [Nat.sub_self, pow_zero, mul_one, add_tsub_cancel_left]
      rw [pow_succ]; push_cast; ring
    rw [Nat.cast_one, hid]
    exact add_pos_of_pos_of_nonneg
      (sub_pos.mpr (pow_lt_one₀ hs0.le hs1 (Nat.succ_ne_zero m)))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hs0.le hs1.le)))
  · have hid : (k : ℝ) * s ^ (k - 1) + (l : ℝ) * s - ((k + l : ℕ) : ℝ) * s ^ (k + l - 1) =
        s * ((k : ℝ) * (s ^ (k - 2) - s ^ (k + l - 2)) + (l : ℝ) * (1 - s ^ (k + l - 2))) := by
      rw [show k - 1 = (k - 2) + 1 by omega, show k + l - 1 = (k + l - 2) + 1 by omega,
        pow_succ, pow_succ, Nat.cast_add]; ring
    rw [hid]
    exact mul_pos hs0 (add_pos (mul_pos (by exact_mod_cast hk) (sub_pos.mpr
      (pow_lt_pow_right_of_lt_one₀ hs0 hs1 (by omega))))
      (mul_pos (by exact_mod_cast hl) (sub_pos.mpr (pow_lt_one₀ hs0.le hs1 (by omega)))))

private lemma isSupercriticalPMF_pmfEpsTransform {p : PMF ℕ} {k l : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hε0 : 0 ≤ ε) (hεk : ε ≤ (p k).toReal)
    (hsup : IsSupercriticalPMF p) : IsSupercriticalPMF (pmfEpsTransform p k l ε) := by
  let q := pmfEpsTransform p k l ε
  have hq1 : q 1 ≤ p 1 := by
    by_cases hk1 : k = 1
    · subst hk1
      rw [← ENNReal.ofReal_toReal (q.apply_ne_top 1), ← ENNReal.ofReal_toReal (p.apply_ne_top 1)]
      exact ENNReal.ofReal_le_ofReal (by rw [pmfEpsTransform_apply_first hl hε0 hεk]; linarith)
    · rw [pmfEpsTransform_apply_of_ne (Ne.symm hk1) (by omega)]
  let f : ℕ → ℕ := fun j ↦ j * (j - 2)
  have hf_mono : f k ≤ f (k + l) := Nat.mul_le_mul (by omega) (by omega)
  let S₀ : ℝ≥0∞ := ∑' j : ℕ, if j ≠ k ∧ j ≠ k + l then (f j : ℝ≥0∞) * p j else 0
  have hsplit (r : PMF ℕ) (hr : ∀ j, j ≠ k ∧ j ≠ k + l → r j = p j) :
      (∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * r j else 0) =
        S₀ + ((f k : ℝ≥0∞) * r k + (f (k + l) : ℝ≥0∞) * r (k + l)) := by
    have hpt (j : ℕ) : (if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * r j else 0) =
        (if j ≠ k ∧ j ≠ k + l then (f j : ℝ≥0∞) * p j else 0) +
          ((if j = k then (f k : ℝ≥0∞) * r k else 0) +
           (if j = k + l then (f (k + l) : ℝ≥0∞) * r (k + l) else 0)) := by
      have hfj : (if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * r j else 0) = (f j : ℝ≥0∞) * r j := by
        rcases j with _ | _ | _ | j <;> simp [f]
      rw [hfj]; rcases eq_or_ne j k with rfl | hjk
      · simp [show l ≠ 0 by omega]
      · rcases eq_or_ne j (k + l) with rfl | hjl
        · simp [show l ≠ 0 by omega]
        · simp [hjk, hjl, hr j ⟨hjk, hjl⟩]
    simp_rw [hpt, tsum_add, tsum_ite_eq]; rfl
  have hcast (m : ℕ) (r : PMF ℕ) :
      (f m : ℝ≥0∞) * r m = ENNReal.ofReal ((f m : ℝ) * (r m).toReal) := by
    symm; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (r.apply_ne_top m)]
  have hfin : (f k : ℝ≥0∞) * p k + (f (k + l) : ℝ≥0∞) * p (k + l) ≤
      (f k : ℝ≥0∞) * q k + (f (k + l) : ℝ≥0∞) * q (k + l) := by
    rw [hcast k p, hcast (k + l) p, hcast k q, hcast (k + l) q,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pmfEpsTransform_apply_first hl hε0 hεk, pmfEpsTransform_apply_add hl hε0 hεk]
    have hfk : (f k : ℝ) ≤ (f (k + l) : ℝ) := by exact_mod_cast hf_mono
    nlinarith
  rw [isSupercriticalPMF_iff] at hsup ⊢
  rw [hsplit p fun _ _ ↦ rfl] at hsup
  rw [hsplit q fun _ ⟨h1, h2⟩ ↦ pmfEpsTransform_apply_of_ne h1 h2]
  exact hq1.trans_lt (hsup.trans_le (add_le_add le_rfl hfin))

/-- **Lemma A.2**: a valid PMF $\varepsilon$-transformation with $k \ge 1, l \ge 1$ decreases
`halfEdgeExtinction` and increases `rhoCM`. -/
theorem pmfEpsTransform_step {p : PMF ℕ} {k l : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hε0 : 0 ≤ ε) (hεk : ε ≤ (p k).toReal)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) :
    halfEdgeExtinction (pmfEpsTransform p k l ε) ≤ halfEdgeExtinction p ∧
      rhoCM p ≤ rhoCM (pmfEpsTransform p k l ε) := by
  let q := pmfEpsTransform p k l ε
  have hmean_q := (summable_pmfEps_weight hl hε0 hεk hmean).1
  have hη : halfEdgeExtinction q ≤ halfEdgeExtinction p := by
    by_cases hsup : IsSupercriticalPMF p
    · have hsup_q := isSupercriticalPMF_pmfEpsTransform hk hl hε0 hεk hsup
      by_cases hp1 : p 1 = 0
      · have hq1 : q 1 = 0 := by
          by_cases hk1 : k = 1
          · subst hk1; have h0 : (p 1).toReal = 0 := by simp [hp1]
            have hεz : ε = 0 := by linarith
            simp [q, hεz, hp1]
          · rw [pmfEpsTransform_apply_of_ne (Ne.symm hk1) (by omega), hp1]
        rw [halfEdgeExtinction_eq_zero_of_supercritical hp1 hsup,
          halfEdgeExtinction_eq_zero_of_supercritical hq1 hsup_q]
      · have hp1_pos : 0 < p 1 := pos_iff_ne_zero.mpr hp1
        by_cases hq1 : q 1 = 0
        · rw [halfEdgeExtinction_eq_zero_of_supercritical hq1 hsup_q]
          exact (halfEdgeExtinction_mem_Icc p).1
        · have hq1_pos : 0 < q 1 := pos_iff_ne_zero.mpr hq1
          have hη_mem := halfEdgeExtinction_mem_Ioo_of_supercritical hmean hp1_pos hsup
          let φ : ℝ → ℝ := fun s ↦ pmfPGFDeriv q s - pmfMean q * s
          have hφ_cont : ContinuousOn φ (Set.Icc 0 (halfEdgeExtinction p)) :=
            ((continuousOn_pmfPGFDeriv hmean_q).sub (continuousOn_id.const_mul (pmfMean q))).mono
              (Set.Icc_subset_Icc_right hη_mem.2.le)
          have hφ0 : 0 < φ 0 := by
            dsimp [φ]; rw [pmfPGFDeriv_zero, mul_zero, sub_zero]
            exact ENNReal.toReal_pos hq1_pos.ne' (q.apply_ne_top 1)
          have hφη : φ (halfEdgeExtinction p) ≤ 0 := by
            dsimp [φ]
            rw [pmfPGFDeriv_pmfEpsTransform hmean hl hε0 hεk hη_mem.1.le hη_mem.2.le,
              pmfMean_pmfEpsTransform hmean hl hε0 hεk]
            have hpoly := eps_poly_pos hk hl hη_mem
            have hfp := halfEdgeExtinction_fixed_point hmean hp1_pos hsup
            have heq : pmfPGFDeriv p (halfEdgeExtinction p) + ((k + l : ℕ) : ℝ) * ε *
                halfEdgeExtinction p ^ (k + l - 1) - (k : ℝ) * ε * halfEdgeExtinction p ^ (k - 1) -
                (pmfMean p + (l : ℝ) * ε) * halfEdgeExtinction p =
                (pmfPGFDeriv p (halfEdgeExtinction p) - pmfMean p * halfEdgeExtinction p) -
                  ε * ((k : ℝ) * halfEdgeExtinction p ^ (k - 1) + (l : ℝ) * halfEdgeExtinction p -
                    ((k + l : ℕ) : ℝ) * halfEdgeExtinction p ^ (k + l - 1)) := by ring
            rw [heq, hfp, sub_self, zero_sub]; exact neg_nonpos.mpr (mul_nonneg hε0 hpoly.le)
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hη_mem.1.le hφ_cont ⟨hφη, hφ0.le⟩
          have hs_pos : 0 < s := by
            rcases eq_or_lt_of_le hs.1 with rfl | h
            · linarith
            · exact h
          let S : Set ℝ := {x : ℝ | x ∈ Set.Ioc (0 : ℝ) 1 ∧ pmfPGFDeriv q x = pmfMean q * x}
          have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1.le⟩
          have hmem : s ∈ S := ⟨⟨hs_pos, hs.2.trans hη_mem.2.le⟩, by dsimp [φ] at hs0; linarith⟩
          rw [halfEdgeExtinction_of_pos hq1_pos]
          exact (csInf_le hbdd hmem).trans hs.2
    · rw [halfEdgeExtinction_eq_one_of_not_supercritical hmean hsup]
      exact (halfEdgeExtinction_mem_Icc q).2
  refine ⟨hη, ?_⟩
  have hηp := halfEdgeExtinction_mem_Icc p; have hηq := halfEdgeExtinction_mem_Icc q
  have hpgf_mono : pmfPGF q (halfEdgeExtinction q) ≤ pmfPGF q (halfEdgeExtinction p) := by
    rw [pmfPGF_def, pmfPGF_def]
    exact (summable_pmfPGF_term q hηq.1 hηq.2).tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hηq.1 hη j) ENNReal.toReal_nonneg) (summable_pmfPGF_term q hηp.1 hηp.2)
  have hpgf_le : pmfPGF q (halfEdgeExtinction p) ≤ pmfPGF p (halfEdgeExtinction p) := by
    rw [pmfPGF_pmfEpsTransform hl hε0 hεk hηp.1 hηp.2]
    exact sub_le_self _ (mul_nonneg (mul_nonneg hε0 (pow_nonneg hηp.1 k))
      (sub_nonneg.mpr (pow_le_one₀ hηp.1 hηp.2)))
  rw [rhoCM_def, rhoCM_def]; linarith [hpgf_mono.trans hpgf_le]

/-- Application of a finite sequence of `(i, j, ε)` transformations to `p : PMF ℕ`. -/
noncomputable def pmfEpsChain (p : PMF ℕ) : List (ℕ × ℕ × ℝ) → PMF ℕ
  | [] => p
  | (i, j, ε) :: rest => pmfEpsChain (pmfEpsTransform p i (j - i) ε) rest

@[simp] theorem pmfEpsChain_nil (p : PMF ℕ) : pmfEpsChain p [] = p := by unfold pmfEpsChain; rfl
@[simp] theorem pmfEpsChain_cons (p : PMF ℕ) (i j : ℕ) (ε : ℝ) (rest : List (ℕ × ℕ × ℝ)) :
    pmfEpsChain p ((i, j, ε) :: rest) = pmfEpsChain (pmfEpsTransform p i (j - i) ε) rest := by
  conv_lhs => unfold pmfEpsChain

/-- Validity predicate for a finite chain of `(i, j, ε)` steps starting from `p`. -/
def ValidEpsChain (p : PMF ℕ) : List (ℕ × ℕ × ℝ) → Prop
  | [] => True
  | (i, j, ε) :: rest =>
    1 ≤ i ∧ i < j ∧ 0 ≤ ε ∧ ε ≤ (p i).toReal ∧
      ValidEpsChain (pmfEpsTransform p i (j - i) ε) rest

@[simp] theorem validEpsChain_nil (p : PMF ℕ) : ValidEpsChain p [] ↔ True := Iff.rfl
@[simp] theorem validEpsChain_cons (p : PMF ℕ) (i j : ℕ) (ε : ℝ) (rest : List (ℕ × ℕ × ℝ)) :
    ValidEpsChain p ((i, j, ε) :: rest) ↔
      1 ≤ i ∧ i < j ∧ 0 ≤ ε ∧ ε ≤ (p i).toReal ∧
        ValidEpsChain (pmfEpsTransform p i (j - i) ε) rest := Iff.rfl

/-- Applying any valid finite chain of `(i, j, ε)` steps (`1 ≤ i < j`) increases `rhoCM`. -/
theorem rhoCM_le_of_finEpsChain {p : PMF ℕ} {steps : List (ℕ × ℕ × ℝ)}
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hvalid : ValidEpsChain p steps) :
    rhoCM p ≤ rhoCM (pmfEpsChain p steps) := by
  induction steps generalizing p with
  | nil => exact le_rfl
  | cons hd rest ih =>
    rcases hd with ⟨i, j, ε⟩; rcases hvalid with ⟨hi, hij, hε0, hεi, hrest⟩
    exact (pmfEpsTransform_step hi (by omega) hε0 hεi hmean).2.trans
      (ih (summable_pmfEps_weight (by omega) hε0 hεi hmean).1 hrest)

private lemma row_step_bounds {p : PMF ℕ} {i j : ℕ} {ε : ℝ} {rest : List (ℕ × ℕ × ℝ)}
    (hij : i < j) (hstep : ∀ s ∈ (i, j, ε) :: rest, 1 ≤ s.1 ∧ s.1 < s.2.1 ∧ 0 ≤ s.2.2)
    (hrow : ∀ k : ℕ, (((i, j, ε) :: rest).map fun s ↦ if s.1 = k then s.2.2 else 0).sum ≤
      (p k).toReal) :
    ε ≤ (p i).toReal ∧ ∀ m : ℕ,
      (rest.map fun s ↦ if s.1 = m then s.2.2 else 0).sum ≤
        (pmfEpsTransform p i (j - i) ε m).toReal := by
  have hε0 : 0 ≤ ε := (hstep (i, j, ε) (List.mem_cons_self ..)).2.2
  have hε_le : ε ≤ (p i).toReal := by
    have hi_sum := hrow i; simp only [List.map_cons, List.sum_cons, ↓reduceIte] at hi_sum
    have hnn : 0 ≤ (rest.map fun s ↦ if s.1 = i then s.2.2 else 0).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        split_ifs <;> [exact (hstep s (List.mem_cons_of_mem _ hs)).2.2; exact le_rfl]
    linarith
  refine ⟨hε_le, fun m ↦ ?_⟩
  have hm := hrow m; simp only [List.map_cons, List.sum_cons] at hm
  rw [pmfEpsTransform_step_toReal hij hε0 hε_le m]
  rcases eq_or_ne m i with rfl | hmi
  · simp [hij.ne] at hm ⊢; linarith
  · rcases eq_or_ne m j with rfl | hmj
    · simp [hmi, Ne.symm hmi] at hm ⊢; linarith
    · simp only [hmi, Ne.symm hmi, hmj, ↓reduceIte, sub_zero, add_zero] at hm ⊢; linarith

private lemma validEpsChain_of_row_le {p : PMF ℕ} {steps : List (ℕ × ℕ × ℝ)}
    (hstep : ∀ s ∈ steps, 1 ≤ s.1 ∧ s.1 < s.2.1 ∧ 0 ≤ s.2.2)
    (hrow : ∀ k : ℕ, (steps.map fun s ↦ if s.1 = k then s.2.2 else 0).sum ≤ (p k).toReal) :
    ValidEpsChain p steps := by
  induction steps generalizing p with
  | nil => trivial
  | cons hd rest ih =>
    rcases hd with ⟨i, j, ε⟩
    obtain ⟨hi, hij, hε0⟩ := hstep (i, j, ε) (List.mem_cons_self ..)
    obtain ⟨hε_le, htail⟩ := row_step_bounds hij hstep hrow
    exact ⟨hi, hij, hε0, hε_le, ih (fun s hs ↦ hstep s (List.mem_cons_of_mem _ hs)) htail⟩

private lemma pmfEpsChain_toReal {p : PMF ℕ} {steps : List (ℕ × ℕ × ℝ)}
    (hstep : ∀ s ∈ steps, 1 ≤ s.1 ∧ s.1 < s.2.1 ∧ 0 ≤ s.2.2)
    (hrow : ∀ k : ℕ, (steps.map fun s ↦ if s.1 = k then s.2.2 else 0).sum ≤ (p k).toReal)
    (k : ℕ) : (pmfEpsChain p steps k).toReal = (p k).toReal -
      (steps.map fun s ↦ if s.1 = k then s.2.2 else 0).sum +
      (steps.map fun s ↦ if s.2.1 = k then s.2.2 else 0).sum := by
  induction steps generalizing p with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨i, j, ε⟩
    obtain ⟨_, hij, hε0⟩ := hstep (i, j, ε) (List.mem_cons_self ..)
    obtain ⟨hε_le, htail⟩ := row_step_bounds hij hstep hrow
    rw [pmfEpsChain_cons, ih (fun s hs ↦ hstep s (List.mem_cons_of_mem _ hs)) htail,
      pmfEpsTransform_step_toReal hij hε0 hε_le k]
    simp only [List.map_cons, List.sum_cons, show (i = k) ↔ (k = i) from eq_comm,
      show (j = k) ↔ (k = j) from eq_comm]; ring

/-! ### 4. Lemma A.2 and Theorem A.6 (Stochastic Ordering in the Configuration Model) -/

private noncomputable def greedyChain (p q : PMF ℕ) (M : ℕ) : List (ℕ × ℕ × ℝ) :=
  (List.range M).flatMap fun i ↦ (List.range M).flatMap fun j ↦
    if 1 ≤ i ∧ i < j then
      [(i, j, greedyTransport (fun k ↦ (p k).toReal) (fun k ↦ (q k).toReal) i j)]
    else []

private lemma sum_map_flatMap_range {β : Type*} (M : ℕ) (g : ℕ → List β) (f : β → ℝ) :
    (((List.range M).flatMap g).map f).sum = ∑ i ∈ Finset.range M, ((g i).map f).sum := by
  induction M with
  | zero => simp
  | succ M ih => simp [List.range_succ, List.flatMap_append, Finset.sum_range_succ, ih]

private lemma greedyChain_mem_prop {p q : PMF ℕ} {M : ℕ} {s : ℕ × ℕ × ℝ}
    (hs : s ∈ greedyChain p q M) : 1 ≤ s.1 ∧ s.1 < s.2.1 ∧ 0 ≤ s.2.2 := by
  simp only [greedyChain, List.mem_flatMap, List.mem_range] at hs
  rcases hs with ⟨i, _, j, _, h⟩; split_ifs at h with hij
  · simp only [List.mem_singleton] at h; subst h
    exact ⟨hij.1, hij.2, greedyTransport_nonneg _ _ _ _⟩
  · simp at h

private lemma greedyChain_sum_map {p q : PMF ℕ} (M : ℕ) (f : ℕ × ℕ × ℝ → ℝ) :
    ((greedyChain p q M).map f).sum = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      if 1 ≤ i ∧ i < j then
        f (i, j, greedyTransport (fun k ↦ (p k).toReal) (fun k ↦ (q k).toReal) i j) else 0 := by
  rw [greedyChain, sum_map_flatMap_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_map_flatMap_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

private lemma greedyChain_out_sum {p q : PMF ℕ} (M k : ℕ) :
    ((greedyChain p q M).map fun s ↦ if s.1 = k then s.2.2 else 0).sum =
      if 1 ≤ k ∧ k < M then ∑ j ∈ Finset.range M, if k < j then
        greedyTransport (fun m ↦ (p m).toReal) (fun m ↦ (q m).toReal) k j else 0 else 0 := by
  rw [greedyChain_sum_map M]; by_cases hk : 1 ≤ k ∧ k < M
  · simp only [hk]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ Finset.sum_eq_zero fun j _ ↦ by
        split_ifs <;> simp_all) (fun hkM ↦ absurd (Finset.mem_range.mpr hk.2) hkM)]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
  · simp only [hk, ↓reduceIte]; exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [Finset.mem_range] at hi; split_ifs <;> [omega; rfl; rfl]

private lemma greedyChain_in_sum {p q : PMF ℕ} (M k : ℕ) :
    ((greedyChain p q M).map fun s ↦ if s.2.1 = k then s.2.2 else 0).sum =
      if k < M then ∑ i ∈ Finset.range M, if 1 ≤ i ∧ i < k then
        greedyTransport (fun m ↦ (p m).toReal) (fun m ↦ (q m).toReal) i k else 0 else 0 := by
  rw [greedyChain_sum_map M, Finset.sum_comm]; by_cases hk : k < M
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ Finset.sum_eq_zero fun i _ ↦ by
        split_ifs <;> simp_all) (fun hkM ↦ absurd (Finset.mem_range.mpr hk) hkM)]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp_all
  · simp only [hk, ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [Finset.mem_range] at hj; split_ifs <;> [omega; rfl; rfl]

private lemma greedyTransport_zero_left {p q : PMF ℕ} (hp0 : p 0 = 0) (hq0 : q 0 = 0) (j : ℕ) :
    greedyTransport (fun k ↦ (p k).toReal) (fun k ↦ (q k).toReal) 0 j = 0 := by
  rw [greedyTransport_def]
  have hS1 : ∑ k ∈ Finset.range 1, max ((p k).toReal - (q k).toReal) 0 = 0 := by simp [hp0, hq0]
  have hT0 : 0 ≤ ∑ k ∈ Finset.range (j + 1), max ((q k).toReal - (p k).toReal) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hT'0 : 0 ≤ ∑ k ∈ Finset.range j, max ((q k).toReal - (p k).toReal) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  simp only [Nat.zero_add, hS1, Finset.range_zero, Finset.sum_empty]
  rw [min_eq_left hT0, max_eq_right hT'0, zero_sub, max_eq_left (neg_nonpos.mpr hT'0)]

private lemma rhoCM_pos_of_supercritical {p : PMF ℕ}
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hsup : IsSupercriticalPMF p) :
    0 < rhoCM p := by
  have hex3 : ∃ k : ℕ, 3 ≤ k ∧ 0 < (p k).toReal := by
    by_contra! hall
    have hz : (∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0) = 0 :=
      tsum_eq_zero_iff.mpr fun k ↦ by
        split_ifs with hk; swap; · rfl
        have hk0 : (p k).toReal = 0 := le_antisymm (hall k hk) ENNReal.toReal_nonneg
        rw [((ENNReal.toReal_eq_zero_iff _).mp hk0).resolve_right (p.apply_ne_top k), mul_zero]
    have h0 := (isSupercriticalPMF_iff p).mp hsup; rw [hz] at h0; exact not_lt_zero h0
  rcases hex3 with ⟨k, hk3, hpk⟩
  by_cases hp1 : p 1 = 0
  · have hpgf0 : pmfPGF p 0 = (p 0).toReal := by
      rw [pmfPGF_def, tsum_eq_single 0 fun j hj ↦ by simp [zero_pow hj]]; simp
    have hle : (p 0).toReal + (p k).toReal ≤ 1 := by
      rw [← tsum_pmf_toReal p]
      have hsub := (summable_pmf_toReal p).sum_le_tsum ({0, k} : Finset ℕ)
        fun _ _ ↦ ENNReal.toReal_nonneg
      rwa [Finset.sum_pair (by omega)] at hsub
    rw [rhoCM_def, halfEdgeExtinction_eq_zero_of_supercritical hp1 hsup, hpgf0]; linarith
  · have hηp := halfEdgeExtinction_mem_Ioo_of_supercritical hmean (pos_iff_ne_zero.mpr hp1) hsup
    have hlt : pmfPGF p (halfEdgeExtinction p) < 1 := by
      rw [pmfPGF_def, ← tsum_pmf_toReal p]
      exact (summable_pmfPGF_term p hηp.1.le hηp.2.le).tsum_lt_tsum
        (fun j ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hηp.1.le hηp.2.le))
        (mul_lt_of_lt_one_right hpk (pow_lt_one₀ hηp.1.le hηp.2 (by omega))) (summable_pmf_toReal p)
    rw [rhoCM_def]; linarith

/-- **Theorem A.6** (`new.tex` lines 502–504, analytic inequality): stochastic dominance
`StochDomPMF p q` with `p 0 = 0`, `q 0 = 0`, and finite mean for `q` implies `rhoCM p ≤ rhoCM q`
(without requiring `0 < p 1` or `0 < q 1`). -/
theorem rhoCM_le_of_stochDomPMF {p q : PMF ℕ} (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hmean_q : Summable (fun j : ℕ ↦ (j : ℝ) * (q j).toReal)) (hdom : StochDomPMF p q) :
    rhoCM p ≤ rhoCM q := by
  have hmean_p := summable_pmfMean_of_stochDomPMF hdom hmean_q
  by_cases hsup_p : IsSupercriticalPMF p
  · have hsup_q := isSupercriticalPMF_of_stochDomPMF hp0 hq0 hdom hsup_p
    by_cases hq1 : q 1 = 0
    · have hrq : rhoCM q = 1 := by
        rw [rhoCM_def, halfEdgeExtinction_eq_zero_of_supercritical hq1 hsup_q,
          pmfPGF_def, tsum_eq_single 0 fun j hj ↦ by simp [zero_pow hj]]
        simp [hq0]
      have hrp : rhoCM p ≤ 1 := by
        rw [rhoCM_def, sub_le_self_iff, pmfPGF_def]
        exact tsum_nonneg fun j ↦ mul_nonneg ENNReal.toReal_nonneg
          (pow_nonneg (halfEdgeExtinction_mem_Icc p).1 j)
      linarith
    · have hq1_pos : 0 < q 1 := pos_iff_ne_zero.mpr hq1
      have hq1_r : 0 < (q 1).toReal := ENNReal.toReal_pos hq1_pos.ne' (q.apply_ne_top 1)
      have hrp_pos : 0 < rhoCM p := rhoCM_pos_of_supercritical hmean_p hsup_p
      have hdom_r := (stochDomPMF_iff_range p q).mp hdom
      let a : ℕ → ℝ := fun k ↦ (p k).toReal; let b : ℕ → ℝ := fun k ↦ (q k).toReal
      have hrow_le (M k : ℕ) :
          ((greedyChain p q M).map fun s ↦ if s.1 = k then s.2.2 else 0).sum ≤ a k := by
        rw [greedyChain_out_sum M k]; split_ifs
        · refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
            ((sum_range_greedyTransport_le a b k M).trans
              (max_le (sub_le_self _ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
          split_ifs <;> [exact le_rfl; exact greedyTransport_nonneg _ _ _ _]
        · exact ENNReal.toReal_nonneg
      have hin_le (M k : ℕ) :
          ((greedyChain p q M).map fun s ↦ if s.2.1 = k then s.2.2 else 0).sum ≤ b k := by
        rw [greedyChain_in_sum M k]; split_ifs
        · have hsub : ∑ i ∈ Finset.range M, (if 1 ≤ i ∧ i < k then
              greedyTransport a b i k else 0) ≤ ∑ i ∈ Finset.range k, greedyTransport a b i k := by
            rw [← Finset.sum_filter]; refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
              (fun _ _ _ ↦ greedyTransport_nonneg _ _ _ _)
            exact (Finset.mem_filter.mp hi).2.2 |> Finset.mem_range.mpr
          exact hsub.trans ((sum_range_greedyTransport_col hdom_r k).symm ▸
            max_le (sub_le_self _ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
        · exact ENNReal.toReal_nonneg
      let pM : ℕ → PMF ℕ := fun M ↦ pmfEpsChain p (greedyChain p q M)
      have hrho_le (M : ℕ) : rhoCM p ≤ rhoCM (pM M) :=
        rhoCM_le_of_finEpsChain hmean_p
          (validEpsChain_of_row_le (fun _ hs ↦ greedyChain_mem_prop hs) (hrow_le M))
      have hpM_bound (M k : ℕ) : (pM M k).toReal ≤ a k + b k := by
        rw [pmfEpsChain_toReal (fun _ hs ↦ greedyChain_mem_prop hs) (hrow_le M) k]
        have hout_nn : 0 ≤ ((greedyChain p q M).map fun s ↦ if s.1 = k then s.2.2 else 0).sum :=
          List.sum_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
            split_ifs <;> [exact (greedyChain_mem_prop hs).2.2; exact le_rfl]
        linarith [hin_le M k]
      have hpM_lim (k : ℕ) : Tendsto (fun M ↦ (pM M k).toReal) atTop (𝓝 (b k)) := by
        have hev : ∀ᶠ M in atTop, (pM M k).toReal = a k -
            (∑ j ∈ Finset.range M, greedyTransport a b k j) + max (b k - a k) 0 := by
          filter_upwards [eventually_gt_atTop k] with M hkM
          rw [pmfEpsChain_toReal (fun _ hs ↦ greedyChain_mem_prop hs) (hrow_le M) k,
            greedyChain_out_sum M k, greedyChain_in_sum M k]
          have hout : (if 1 ≤ k ∧ k < M then ∑ j ∈ Finset.range M,
              if k < j then greedyTransport a b k j else 0 else 0) =
              ∑ j ∈ Finset.range M, greedyTransport a b k j := by
            rcases Nat.eq_zero_or_pos k with rfl | hk0
            · simp only [show ¬(1 ≤ 0 ∧ 0 < M) by omega, ↓reduceIte]
              exact (Finset.sum_eq_zero fun j _ ↦ greedyTransport_zero_left hp0 hq0 j).symm
            · have hk1 : 1 ≤ k := hk0; simp only [hk1, hkM, and_self, ↓reduceIte]
              exact Finset.sum_congr rfl fun j _ ↦ by
                split_ifs with hkj <;>
                  [rfl; exact (greedyTransport_eq_zero_of_ge hdom_r (not_lt.mp hkj)).symm]
          have hin : (if k < M then ∑ i ∈ Finset.range M, (if 1 ≤ i ∧ i < k then
              greedyTransport a b i k else 0) else 0) = max (b k - a k) 0 := by
            simp only [hkM, ↓reduceIte]; rw [← sum_range_greedyTransport_col hdom_r k]
            have hz0 : greedyTransport a b 0 k = 0 := greedyTransport_zero_left hp0 hq0 k
            have hcongr : ∑ i ∈ Finset.range M, (if 1 ≤ i ∧ i < k then greedyTransport a b i k
                else 0) = ∑ i ∈ Finset.range M, (if i < k then greedyTransport a b i k else 0) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rcases Nat.eq_zero_or_pos i with rfl | hi0
                · simp [hz0]
                · simp [show 1 ≤ i from hi0]
            rw [hcongr, ← Finset.sum_filter, show (Finset.range M).filter (· < k) = Finset.range k
              from by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
          rw [hout, hin]
        have hrow_lim := tendsto_sum_range_greedyTransport_row (summable_pmf_toReal p)
          (summable_pmf_toReal q) (by rw [tsum_pmf_toReal p, tsum_pmf_toReal q]) k
        have hid : a k - max (a k - b k) 0 + max (b k - a k) 0 = b k := by
          rcases le_total (a k) (b k) with hk | hk <;>
            [rw [max_eq_right (sub_nonpos.mpr hk), max_eq_left (sub_nonneg.mpr hk)];
             rw [max_eq_left (sub_nonneg.mpr hk), max_eq_right (sub_nonpos.mpr hk)]] <;> ring
        have hlim := ((tendsto_const_nhds (x := a k)).sub hrow_lim).add
          (tendsto_const_nhds (x := max (b k - a k) 0))
        rw [hid] at hlim; exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
      obtain ⟨η_star, hη_mem, φ, hφ_mono, hη_lim⟩ := isCompact_Icc.tendsto_subseq
        (x := fun M ↦ halfEdgeExtinction (pM M)) (fun M ↦ halfEdgeExtinction_mem_Icc (pM M))
      have hpgf_lim : Tendsto (fun n ↦ pmfPGF (pM (φ n)) (halfEdgeExtinction (pM (φ n))))
          atTop (𝓝 (pmfPGF q η_star)) := by
        simp_rw [pmfPGF_def]
        refine tendsto_tsum_of_dominated_convergence ((summable_pmf_toReal p).add
          (summable_pmf_toReal q))
          (fun j ↦ ((hpM_lim j).comp hφ_mono.tendsto_atTop).mul (hη_lim.pow j))
          (Eventually.of_forall fun n j ↦ ?_)
        have hηn := halfEdgeExtinction_mem_Icc (pM (φ n))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hηn.1 j))]
        exact (mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hηn.1 hηn.2)).trans
          (hpM_bound (φ n) j)
      have hrp_le : rhoCM p ≤ 1 - pmfPGF q η_star :=
        ge_of_tendsto ((tendsto_const_nhds (x := (1 : ℝ))).sub hpgf_lim)
          (Eventually.of_forall fun n ↦ (hrho_le (φ n)).trans_eq (rhoCM_def _))
      have hη_lt1 : η_star < 1 := by
        rcases lt_or_eq_of_le hη_mem.2 with hlt | rfl; · exact hlt
        · rw [pmfPGF_one, sub_self] at hrp_le; linarith
      have hfp_M (M : ℕ) : pmfPGFDeriv (pM M) (halfEdgeExtinction (pM M)) =
          pmfMean (pM M) * halfEdgeExtinction (pM M) := by
        have hmean_M : Summable (fun j : ℕ ↦ (j : ℝ) * (pM M j).toReal) :=
          Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
            have := mul_le_mul_of_nonneg_left (hpM_bound M j) (Nat.cast_nonneg j); linarith)
            (hmean_p.add hmean_q)
        have hsup_M : IsSupercriticalPMF (pM M) := by
          by_contra hns; linarith [rhoCM_eq_zero_of_not_supercritical hmean_M hns, hrho_le M]
        by_cases hM1 : pM M 1 = 0
        · rw [halfEdgeExtinction_eq_zero_of_supercritical hM1 hsup_M, pmfPGFDeriv_zero, mul_zero,
            hM1, ENNReal.toReal_zero]
        · exact halfEdgeExtinction_fixed_point hmean_M (pos_iff_ne_zero.mpr hM1) hsup_M
      have hmean_lim : Tendsto (fun n ↦ pmfMean (pM (φ n))) atTop (𝓝 (pmfMean q)) := by
        simp_rw [pmfMean_def]
        refine tendsto_tsum_of_dominated_convergence (hmean_p.add hmean_q)
          (fun j ↦ tendsto_const_nhds.mul ((hpM_lim j).comp hφ_mono.tendsto_atTop))
          (Eventually.of_forall fun n j ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left (hpM_bound (φ n) j) (Nat.cast_nonneg j); linarith
      have hd_lim : Tendsto (fun n ↦ pmfPGFDeriv (pM (φ n)) (halfEdgeExtinction (pM (φ n))))
          atTop (𝓝 (pmfPGFDeriv q η_star)) := by
        simp_rw [pmfPGFDeriv_eq_tsum_sub_one]
        refine tendsto_tsum_of_dominated_convergence (hmean_p.add hmean_q)
          (fun j ↦ (tendsto_const_nhds.mul ((hpM_lim j).comp hφ_mono.tendsto_atTop)).mul
            (hη_lim.pow (j - 1))) (Eventually.of_forall fun n j ↦ ?_)
        have hηn := halfEdgeExtinction_mem_Icc (pM (φ n))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hηn.1 _))]
        have h1 := mul_le_of_le_one_right (by positivity : 0 ≤ (j : ℝ) * (pM (φ n) j).toReal)
          (pow_le_one₀ hηn.1 hηn.2 (n := j - 1))
        have h2 := mul_le_mul_of_nonneg_left (hpM_bound (φ n) j) (Nat.cast_nonneg j); linarith
      have hfp_q : pmfPGFDeriv q η_star = pmfMean q * η_star :=
        tendsto_nhds_unique hd_lim ((hmean_lim.mul hη_lim).congr fun n ↦ (hfp_M (φ n)).symm)
      have hη_pos : 0 < η_star := by
        rcases lt_or_eq_of_le hη_mem.1 with hlt | heq; · exact hlt
        · rw [← heq, pmfPGFDeriv_zero, mul_zero] at hfp_q; linarith
      calc rhoCM p ≤ 1 - pmfPGF q η_star := hrp_le
        _ = rhoCM q := by rw [rhoCM_def, ← eq_halfEdgeExtinction_of_fixed_point hmean_q hq1_pos
            hsup_q ⟨hη_pos, hη_lt1⟩ hfp_q]
  · rw [rhoCM_eq_zero_of_not_supercritical hmean_p hsup_p]; exact rhoCM_nonneg q

/-- Giant component convergence in probability to `rhoCM p` across both supercritical and
subcritical regimes for regular configuration models with `0 < p 1`. -/
theorem tendsto_largestComponentVertices_rhoCM {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} (hreg : IsRegularDegreeSeq d p)
    (hp1 : 0 < p 1) :
    TendstoInConfigProb d
      (fun n C ↦ (C.largestComponentVertices : ℝ) / (Fintype.card (V n) : ℝ)) (rhoCM p) := by
  by_cases hsup : IsSupercriticalPMF p
  · rw [rhoCM_def]; exact tendsto_largestComponentVertices_of_supercritical hreg hp1 hsup
  · rw [rhoCM_eq_zero_of_not_supercritical hreg.summable_mean hsup]
    exact (janson_luczak_giant_component hreg hp1).2 hsup

/-- **Theorem A.6** (`new.tex` lines 502–504) combined with Janson–Łuczak (`new.tex` lines 482–494):
for regular configuration models with positive-degree limiting laws `p ≼_st q` (`p 0 = q 0 = 0`,
and the Janson–Łuczak `p₁ > 0` hypotheses `0 < p 1`, `0 < q 1` from `new.tex` line 483), giant
proportions converge in probability to `rhoCM p ≤ rhoCM q`. (For `rhoCM p ≤ rhoCM q` without
`0 < p 1` or `0 < q 1`, see `rhoCM_le_of_stochDomPMF`.) -/
theorem stochastic_ordering_configuration_model
    {V₁ : ℕ → Type u} [∀ n, Fintype (V₁ n)] [∀ n, DecidableEq (V₁ n)] {d₁ : ∀ n, V₁ n → ℕ}
    {V₂ : ℕ → Type v} [∀ n, Fintype (V₂ n)] [∀ n, DecidableEq (V₂ n)] {d₂ : ∀ n, V₂ n → ℕ}
    {p q : PMF ℕ} (hreg₁ : IsRegularDegreeSeq d₁ p) (hreg₂ : IsRegularDegreeSeq d₂ q)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0) (hp1 : 0 < p 1) (hq1 : 0 < q 1) (hdom : StochDomPMF p q) :
    TendstoInConfigProb d₁
        (fun n C ↦ (C.largestComponentVertices : ℝ) / (Fintype.card (V₁ n) : ℝ)) (rhoCM p) ∧
      TendstoInConfigProb d₂
        (fun n C ↦ (C.largestComponentVertices : ℝ) / (Fintype.card (V₂ n) : ℝ)) (rhoCM q) ∧
      rhoCM p ≤ rhoCM q :=
  ⟨tendsto_largestComponentVertices_rhoCM hreg₁ hp1,
    tendsto_largestComponentVertices_rhoCM hreg₂ hq1,
    rhoCM_le_of_stochDomPMF hp0 hq0 hreg₂.summable_mean hdom⟩

/-! ### 5. Counterexample for Degree-Zero Mass (`p 0 > 0`) -/

private noncomputable def threePointRaw (w0 w1 w3 : ℝ) (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then ENNReal.ofReal w0 else
    if j = 1 then ENNReal.ofReal w1 else if j = 3 then ENNReal.ofReal w3 else 0

private noncomputable def threePointPMF (w0 w1 w3 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h3 : 0 ≤ w3)
    (hsum : w0 + w1 + w3 = 1) : PMF ℕ :=
  ⟨threePointRaw w0 w1 w3, by
    have hts : (∑' j : ℕ, threePointRaw w0 w1 w3 j) = 1 := by
      rw [tsum_eq_sum (s := Finset.range 4) fun j hj ↦ by
        have := not_lt.mp (Finset.mem_range.not.mp hj)
        simp [threePointRaw, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 3 by omega]]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        threePointRaw, Nat.reduceEqDiff, ↓reduceIte, add_zero]
      rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (add_nonneg h0 h1) h3, hsum,
        ENNReal.ofReal_one]
    exact hts ▸ CompleteLattice.summable.hasSum⟩

private lemma threePointPMF_apply {w0 w1 w3 : ℝ} {h0 : 0 ≤ w0} {h1 : 0 ≤ w1} {h3 : 0 ≤ w3}
    {hs : w0 + w1 + w3 = 1} (j : ℕ) :
    threePointPMF w0 w1 w3 h0 h1 h3 hs j = threePointRaw w0 w1 w3 j := rfl

private lemma threePointPMF_toReal {w0 w1 w3 : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h3 : 0 ≤ w3)
    (hs : w0 + w1 + w3 = 1) (j : ℕ) :
    (threePointPMF w0 w1 w3 h0 h1 h3 hs j).toReal =
      if j = 0 then w0 else if j = 1 then w1 else if j = 3 then w3 else 0 := by
  rw [threePointPMF_apply, threePointRaw]; split_ifs <;> simp [ENNReal.toReal_ofReal, *]

private lemma threePointPMF_ge4 {w0 w1 w3 : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h3 : 0 ≤ w3)
    (hs : w0 + w1 + w3 = 1) {j : ℕ} (hj : 4 ≤ j) :
    threePointPMF w0 w1 w3 h0 h1 h3 hs j = 0 := by
  rw [threePointPMF_apply, threePointRaw]
  simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 3 by omega]

/-- Counterexample showing Theorem A.6 fails if `p 0 = 0` is omitted:
`p = (7/10)δ_0 + (1/10)δ_1 + (2/10)δ_3 ≼_st q = (8/10)δ_1 + (2/10)δ_3`, yet `p` is supercritical
(`halfEdgeExtinction p = 1/6`, `rhoCM p = 61/216 > 0`) while `q` is subcritical (`rhoCM q = 0`). -/
theorem erratum_stochDomPMF_zero_deg_counterexample :
    ∃ p q : PMF ℕ, StochDomPMF p q ∧
      Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal) ∧
      Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (q j).toReal) ∧
      0 < p 0 ∧ q 0 = 0 ∧ 0 < p 1 ∧ 0 < q 1 ∧ IsSupercriticalPMF p ∧ ¬ IsSupercriticalPMF q ∧
      halfEdgeExtinction p = 1 / 6 ∧ rhoCM p = 61 / 216 ∧ 0 < rhoCM p ∧ rhoCM q = 0 ∧
      rhoCM q < rhoCM p := by
  let p := threePointPMF (7 / 10) (1 / 10) (2 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let q := threePointPMF 0 (8 / 10) (2 / 10) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hsum4 {w0 w1 w3 : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h3 : 0 ≤ w3) (hs : w0 + w1 + w3 = 1)
      (K : ℕ) (hK : 4 ≤ K) :
      ∑ i ∈ Finset.range K, (threePointPMF w0 w1 w3 h0 h1 h3 hs i).toReal = 1 := by
    rw [← tsum_pmf_toReal (threePointPMF w0 w1 w3 h0 h1 h3 hs), tsum_eq_sum (s := Finset.range K)
      fun j hj ↦ by simp [threePointPMF_ge4 h0 h1 h3 hs (hK.trans (not_lt.mp
        (Finset.mem_range.not.mp hj)))]]
  have hdom : StochDomPMF p q := (stochDomPMF_iff_range p q).mpr fun K ↦ by
    rcases K with _ | _ | _ | _ | K
    · simp
    · simp [p, q, threePointPMF_toReal]; norm_num
    · simp [Finset.sum_range_succ, p, q, threePointPMF_toReal]; norm_num
    · simp [Finset.sum_range_succ, p, q, threePointPMF_toReal]; norm_num
    · rw [hsum4 _ _ _ _ (K + 4) (by omega), hsum4 _ _ _ _ (K + 4) (by omega)]
  have h2p : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal) :=
    summable_of_ne_finset_zero (s := Finset.range 4) fun j hj ↦ by
      simp [p, threePointPMF_ge4, not_lt.mp (Finset.mem_range.not.mp hj)]
  have h2q : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (q j).toReal) :=
    summable_of_ne_finset_zero (s := Finset.range 4) fun j hj ↦ by
      simp [q, threePointPMF_ge4, not_lt.mp (Finset.mem_range.not.mp hj)]
  have hmp : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal) :=
    summable_of_ne_finset_zero (s := Finset.range 4) fun j hj ↦ by
      simp [p, threePointPMF_ge4, not_lt.mp (Finset.mem_range.not.mp hj)]
  have hmq : Summable (fun j : ℕ ↦ (j : ℝ) * (q j).toReal) :=
    summable_of_ne_finset_zero (s := Finset.range 4) fun j hj ↦ by
      simp [q, threePointPMF_ge4, not_lt.mp (Finset.mem_range.not.mp hj)]
  have hsup_p : IsSupercriticalPMF p := by
    rw [isSupercriticalPMF_iff, tsum_eq_single 3 fun j hj ↦ by
      split_ifs
      · simp [p, threePointPMF_apply, threePointRaw, show j ≠ 0 by omega, show j ≠ 1 by omega, hj]
      · rfl]
    simp only [show 3 ≤ 3 by omega, ↓reduceIte, p, threePointPMF_apply, threePointRaw,
      Nat.reduceEqDiff]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hnsup_q : ¬ IsSupercriticalPMF q := by
    rw [isSupercriticalPMF_iff, not_lt, tsum_eq_single 3 fun j hj ↦ by
      split_ifs
      · simp [q, threePointPMF_apply, threePointRaw, show j ≠ 0 by omega, show j ≠ 1 by omega, hj]
      · rfl]
    simp only [show 3 ≤ 3 by omega, ↓reduceIte, q, threePointPMF_apply, threePointRaw,
      Nat.reduceEqDiff]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp0 : 0 < p 0 := by
    rw [threePointPMF_apply, threePointRaw]; simp only [↓reduceIte, ENNReal.ofReal_pos]; norm_num
  have hq0 : q 0 = 0 := by rw [threePointPMF_apply, threePointRaw]; simp
  have hp1 : 0 < p 1 := by
    rw [threePointPMF_apply, threePointRaw]
    simp only [Nat.reduceEqDiff, ↓reduceIte, ENNReal.ofReal_pos]; norm_num
  have hq1 : 0 < q 1 := by
    rw [threePointPMF_apply, threePointRaw]
    simp only [Nat.reduceEqDiff, ↓reduceIte, ENNReal.ofReal_pos]; norm_num
  have hηp : halfEdgeExtinction p = 1 / 6 := by
    symm; refine eq_halfEdgeExtinction_of_fixed_point hmp hp1 hsup_p (by norm_num) ?_
    rw [pmfPGFDeriv_eq_tsum_sub_one, pmfMean_def,
      tsum_eq_sum (s := Finset.range 4) fun j hj ↦ by
        simp [p, threePointPMF_ge4, not_lt.mp (Finset.mem_range.not.mp hj)],
      tsum_eq_sum (s := Finset.range 4) fun j hj ↦ by
        simp [p, threePointPMF_ge4, not_lt.mp (Finset.mem_range.not.mp hj)]]
    simp [Finset.sum_range_succ, p, threePointPMF_toReal]; norm_num
  have hrhop : rhoCM p = 61 / 216 := by
    rw [rhoCM_def, hηp, pmfPGF_def, tsum_eq_sum (s := Finset.range 4) fun j hj ↦ by
      simp [p, threePointPMF_ge4, not_lt.mp (Finset.mem_range.not.mp hj)]]
    simp [Finset.sum_range_succ, p, threePointPMF_toReal]; norm_num
  have hrhoq : rhoCM q = 0 := rhoCM_eq_zero_of_not_supercritical hmq hnsup_q
  exact ⟨p, q, hdom, h2p, h2q, hp0, hq0, hp1, hq1, hsup_p, hnsup_q, hηp, hrhop,
    by linarith, hrhoq, by linarith⟩

end Papers.arxiv_2303_16596

end
