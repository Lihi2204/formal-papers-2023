module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barak Budnick, Ofer Biham, Eytan Katzav,
   "The distribution of shortest path lengths on trees of a given size in subcritical
   Erdos-Renyi networks", arXiv:2310.01591 (v1), https://arxiv.org/abs/2310.01591v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044310. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01591.InversionDSPL
public import Papers.arxiv_2310_01591.MomentsAsymptotics

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Cumulative Tree DSPL and Mean Distance in Subcritical Erdős–Rényi Networks

This module formalizes the cumulative (size-truncated) shortest-path-length results from
Barak Budnick, Ofer Biham, and Eytan Katzav, *The distribution of shortest path lengths on trees of
a given size in subcritical Erdős–Rényi networks* (`arXiv:2310.01591v1`, Phys. Rev. E 108, 044310,
2023):

1. Exact tail-difference representation and large-$s$ convergence of the cumulative DSPL
   $P(L = \ell \mid S \le s)$ over tree components of size $2 \le s' \le s$ (Section II,
   Eqs. 35–36).
2. Total expectation identity $\sum_{s'=2}^{\infty} \widehat{P}(S = s') \mathbb{E}[L \mid S = s'] =
   \mathbb{E}[L \mid L < \infty]$, exact tail-difference formula, and large-$s$ convergence of
   the cumulative mean distance $\mathbb{E}[L \mid S \le s]$ (Section III, Eqs. 48–50).
3. Explicit Stirling asymptotic expansion of $\widehat{P}(S = s)$ and rigorous exponentially-damped
   $\mathcal{O}((c e^{1-c})^{s+1} / (s + 1))$ error bound for the Lerch transcendent
   approximation of $\mathbb{E}[L \mid S \le s]$ (Section III, Eqs. 51–52).

## Main declarations

* `summable_erPairTreeSizeProb`, `sum_Icc_erPairTreeSizeProb_pos`: summability and positivity of
  partial sums of $\widehat{P}(S = s')$.
* `cumTreeDSPL_nonneg`, `cumTreeDSPL_le_one`, `cumTreeDSPL_eq_tail_ratio`,
  `tendsto_cumTreeDSPL_atTop`: bounds, Eq. (36) tail formula, and convergence of
  $P(L = \ell \mid S \le s)$ to $P(L = \ell \mid L < \infty)$.
* `summable_erPairTreeSizeProb_mul_treeDSPLMean`, `tsum_erPairTreeSizeProb_mul_treeDSPLMean`,
  `cumTreeDSPLMean_eq_tail_ratio`, `tendsto_cumTreeDSPLMean_atTop`: Fubini total-mean identity,
  Eq. (50) tail formula, and convergence of $\mathbb{E}[L \mid S \le s]$ to $1 / (1 - c)$.
* `erPairTreeSizeProb_stirling_asymptotic`, `cumTreeDSPLMean_lerchApprox_error`,
  `tendsto_cumTreeDSPLLerchApprox_atTop`: Stirling expansion of $\widehat{P}(S = s)$ and
  rigorous error bound for the Eq. (51) Lerch transcendent approximation.

## Source correspondence

* `SPT.tex`:
  - Eq. (35): `cumTreeDSPL_nonneg`, `cumTreeDSPL_le_one`.
  - Eq. (36): `cumTreeDSPL_eq_tail_ratio`, `tendsto_cumTreeDSPL_atTop`.
  - Eqs. (48)–(50):
    `tsum_erPairTreeSizeProb_mul_treeDSPLMean`, `cumTreeDSPLMean_eq_tail_ratio`,
    `tendsto_cumTreeDSPLMean_atTop`.
  - Eqs. (51)–(52):
    `erPairTreeSizeProb_stirling_asymptotic`, `cumTreeDSPLMean_lerchApprox_error`,
    `tendsto_cumTreeDSPLLerchApprox_atTop`.
-/

public section

open Filter Finset
open scoped Nat Topology

namespace Papers.arxiv_2310_01591

/-! ### Section II: Cumulative Tree-Component DSPL $P(L = \ell \mid S \le s)$ (Eqs. 35–36) -/

/-- Summability of the size-biased pair tree-size distribution $\widehat{P}(S = s)$ for
$0 < c < 1$. -/
theorem summable_erPairTreeSizeProb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable (erPairTreeSizeProb c) := by
  by_contra hnot
  have h0 := tsum_eq_zero_of_not_summable hnot
  rw [tsum_erPairTreeSizeProb hc0 hc1] at h0
  exact one_ne_zero h0

/-- Strict positivity of the cumulative pair-size normalization
$\sum_{s'=2}^s \widehat{P}(S = s')$ for $0 < c < 1$ and $s \ge 2$. -/
theorem sum_Icc_erPairTreeSizeProb_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {s : ℕ}
    (hs : 2 ≤ s) :
    0 < ∑ s' ∈ Finset.Icc 2 s, erPairTreeSizeProb c s' := by
  have hmem : 2 ∈ Finset.Icc 2 s := Finset.mem_Icc.mpr ⟨le_rfl, hs⟩
  have hpos2 : 0 < erPairTreeSizeProb c 2 := by
    rw [erPairTreeSizeProb_def, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
    have h1c : 0 < 1 - c := by linarith
    positivity
  exact lt_of_lt_of_le hpos2
    (Finset.single_le_sum (fun s' _ ↦ erPairTreeSizeProb_nonneg hc0.le hc1.le s') hmem)

/-- Nonnegativity of the cumulative DSPL $P(L = \ell \mid S \le s)$ for $0 \le c \le 1$. -/
theorem cumTreeDSPL_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (s ℓ : ℕ) :
    0 ≤ cumTreeDSPL c s ℓ := by
  rw [cumTreeDSPL_def]
  exact div_nonneg
    (Finset.sum_nonneg fun s' _ ↦
      mul_nonneg (erPairTreeSizeProb_nonneg hc0 hc1 s') (treeDSPL_nonneg s' ℓ))
    (Finset.sum_nonneg fun s' _ ↦ erPairTreeSizeProb_nonneg hc0 hc1 s')

/-- Upper bound $P(L = \ell \mid S \le s) \le 1$ for $0 < c < 1$ and $s \ge 2$. -/
theorem cumTreeDSPL_le_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {s : ℕ} (hs : 2 ≤ s) (ℓ : ℕ) :
    cumTreeDSPL c s ℓ ≤ 1 := by
  rw [cumTreeDSPL_def, div_le_one (sum_Icc_erPairTreeSizeProb_pos hc0 hc1 hs)]
  refine Finset.sum_le_sum fun s' _ ↦ ?_
  exact mul_le_of_le_one_right (erPairTreeSizeProb_nonneg hc0.le hc1.le s') (treeDSPL_le_one s' ℓ)

private lemma sum_Icc_two_eq_tsum_sub_tail {f : ℕ → ℝ} (hf : Summable f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {s : ℕ} (hs : 2 ≤ s) :
    ∑ s' ∈ Finset.Icc 2 s, f s' = (∑' s' : ℕ, f s') - ∑' k : ℕ, f (s + 1 + k) := by
  have hsplit := hf.sum_add_tsum_nat_add (s + 1)
  have htail : (∑' k : ℕ, f (k + (s + 1))) = ∑' k : ℕ, f (s + 1 + k) :=
    tsum_congr fun k ↦ by rw [Nat.add_comm]
  have hrange : Finset.range (s + 1) = insert 0 (insert 1 (Finset.Icc 2 s)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hpref : ∑ s' ∈ Finset.range (s + 1), f s' = ∑ s' ∈ Finset.Icc 2 s, f s' := by
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hf0, hf1, zero_add,
      zero_add]
  rw [hpref, htail] at hsplit
  linarith

private lemma tendsto_sum_Icc_two_atTop {f : ℕ → ℝ} (hf : Summable f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    Tendsto (fun s : ℕ ↦ ∑ s' ∈ Finset.Icc 2 s, f s') atTop (nhds (∑' s' : ℕ, f s')) := by
  have h1 : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, f i) atTop (nhds (∑' s' : ℕ, f s')) :=
    hf.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun s : ℕ ↦ ∑ i ∈ Finset.range (s + 1), f i) atTop
      (nhds (∑' s' : ℕ, f s')) :=
    h1.comp (tendsto_add_atTop_nat 1)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with s hs
  have hrange : Finset.range (s + 1) = insert 0 (insert 1 (Finset.Icc 2 s)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hf0, hf1, zero_add,
    zero_add]

/-- Tail-difference representation of the cumulative DSPL $P(L = \ell \mid S \le s)$ for
$0 < c < 1$, $\ell \ge 1$, and $s \ge 2$ (Eq. 36). -/
theorem cumTreeDSPL_eq_tail_ratio {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {s : ℕ} (hs : 2 ≤ s) :
    cumTreeDSPL c s ℓ =
      (erGeomDSPL c ℓ -
          ∑' k : ℕ, erPairTreeSizeProb c (s + 1 + k) * treeDSPL (s + 1 + k) ℓ) /
        (1 - ∑' k : ℕ, erPairTreeSizeProb c (s + 1 + k)) := by
  have hsum_num : Summable fun s' : ℕ ↦ erPairTreeSizeProb c s' * treeDSPL s' ℓ :=
    (summable_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ).congr fun s' ↦ mul_comm _ _
  have htsum_num : ∑' s' : ℕ, erPairTreeSizeProb c s' * treeDSPL s' ℓ = erGeomDSPL c ℓ := by
    rw [← tsum_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ]
    exact tsum_congr fun s' ↦ mul_comm _ _
  have hnum := sum_Icc_two_eq_tsum_sub_tail hsum_num
    (by simp [erPairTreeSizeProb_def]) (by simp [erPairTreeSizeProb_def]) hs
  have hden := sum_Icc_two_eq_tsum_sub_tail (summable_erPairTreeSizeProb hc0 hc1)
    (by simp [erPairTreeSizeProb_def]) (by simp [erPairTreeSizeProb_def]) hs
  rw [cumTreeDSPL_def, hnum, hden, htsum_num, tsum_erPairTreeSizeProb hc0 hc1]

/-- Convergence of the cumulative DSPL $P(L = \ell \mid S \le s)$ to the overall subcritical DSPL
$P(L = \ell \mid L < \infty) = (1 - c) c^{\ell - 1}$ as $s \to \infty$ (Section II, line 920). -/
theorem tendsto_cumTreeDSPL_atTop {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun s : ℕ ↦ cumTreeDSPL c s ℓ) atTop (nhds (erGeomDSPL c ℓ)) := by
  have hsum_num : Summable fun s' : ℕ ↦ erPairTreeSizeProb c s' * treeDSPL s' ℓ :=
    (summable_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ).congr fun s' ↦ mul_comm _ _
  have htsum_num : ∑' s' : ℕ, erPairTreeSizeProb c s' * treeDSPL s' ℓ = erGeomDSPL c ℓ := by
    rw [← tsum_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ]
    exact tsum_congr fun s' ↦ mul_comm _ _
  have hnum := tendsto_sum_Icc_two_atTop hsum_num
    (by simp [erPairTreeSizeProb_def]) (by simp [erPairTreeSizeProb_def])
  rw [htsum_num] at hnum
  have hden := tendsto_sum_Icc_two_atTop (summable_erPairTreeSizeProb hc0 hc1)
    (by simp [erPairTreeSizeProb_def]) (by simp [erPairTreeSizeProb_def])
  rw [tsum_erPairTreeSizeProb hc0 hc1] at hden
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun s ↦ (cumTreeDSPL_def c s ℓ).symm

/-! ### Section III.1: Cumulative Mean Distance $\mathbb{E}[L \mid S \le s]$ (Eqs. 48–50) -/

private lemma erPairTreeSizeProb_mul_treeDSPLMean_eq_tsum (c : ℝ) (s' : ℕ) :
    erPairTreeSizeProb c s' * treeDSPLMean s' =
      ∑' ℓ : ℕ, erPairTreeSizeProb c s' * ((ℓ : ℝ) * treeDSPL s' ℓ) := by
  by_cases hs : 2 ≤ s'
  · rw [← treeDSPLMean_eq_sum hs, Finset.mul_sum]
    refine (tsum_eq_sum fun ℓ hℓ ↦ ?_).symm
    have hnot : ¬ (2 ≤ s' ∧ 1 ≤ ℓ ∧ ℓ ≤ s' - 1) := by
      rw [Finset.mem_Icc] at hℓ
      omega
    rw [treeDSPL_def, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
    ring
  · have hp0 : erPairTreeSizeProb c s' = 0 := by
      rw [erPairTreeSizeProb_def, ite_eq_right_iff.mpr (fun h ↦ (hs h).elim)]
    simp [hp0]

private lemma summable_pair_erPairTreeSizeProb_mul_dist {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable fun p : ℕ × ℕ ↦ erPairTreeSizeProb c p.1 * ((p.2 : ℝ) * treeDSPL p.1 p.2) := by
  let g : ℕ × ℕ → ℝ := fun q ↦ erPairTreeSizeProb c q.2 * ((q.1 : ℝ) * treeDSPL q.2 q.1)
  have hg_nonneg : ∀ q : ℕ × ℕ, 0 ≤ g q := fun q ↦
    mul_nonneg (erPairTreeSizeProb_nonneg hc0.le hc1.le q.2)
      (mul_nonneg (Nat.cast_nonneg q.1) (treeDSPL_nonneg q.2 q.1))
  have hg_inner : ∀ ℓ : ℕ, Summable fun s' : ℕ ↦ g (ℓ, s') := by
    intro ℓ
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · simp [g]
    · have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
      have h := (summable_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ1).mul_left (ℓ : ℝ)
      exact h.congr fun s' ↦ by dsimp [g]; ring
  have hg_outer_eq : (fun ℓ : ℕ ↦ ∑' s' : ℕ, g (ℓ, s')) =
      fun ℓ : ℕ ↦ (ℓ : ℝ) * erGeomDSPL c ℓ := by
    ext ℓ
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · simp [g]
    · have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
      have hterm : (fun s' : ℕ ↦ g (ℓ, s')) =
          fun s' : ℕ ↦ (ℓ : ℝ) * (treeDSPL s' ℓ * erPairTreeSizeProb c s') :=
        funext fun s' ↦ by dsimp [g]; ring
      rw [hterm, tsum_mul_left, tsum_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ1]
  have hg_outer : Summable fun ℓ : ℕ ↦ ∑' s' : ℕ, g (ℓ, s') := by
    rw [hg_outer_eq]
    by_contra hnot
    have h0 := tsum_eq_zero_of_not_summable hnot
    rw [tsum_mul_erGeomDSPL hc0.le hc1, erGeomMeanDist_def] at h0
    have h1c : 0 < 1 - c := by linarith
    linarith [div_pos zero_lt_one h1c]
  have hg_sum : Summable g := (summable_prod_of_nonneg hg_nonneg).mpr ⟨hg_inner, hg_outer⟩
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hg_sum

/-- Summability of $\widehat{P}(S = s') \mathbb{E}[L \mid S = s']$ for $0 < c < 1$. -/
theorem summable_erPairTreeSizeProb_mul_treeDSPLMean {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable fun s' : ℕ ↦ erPairTreeSizeProb c s' * treeDSPLMean s' := by
  have hp := summable_pair_erPairTreeSizeProb_mul_dist hc0 hc1
  have hp_nonneg : ∀ p : ℕ × ℕ,
      0 ≤ erPairTreeSizeProb c p.1 * ((p.2 : ℝ) * treeDSPL p.1 p.2) := fun p ↦
    mul_nonneg (erPairTreeSizeProb_nonneg hc0.le hc1.le p.1)
      (mul_nonneg (Nat.cast_nonneg p.2) (treeDSPL_nonneg p.1 p.2))
  have hfst : Summable fun s' : ℕ ↦
      ∑' ℓ : ℕ, erPairTreeSizeProb c s' * ((ℓ : ℝ) * treeDSPL s' ℓ) :=
    ((summable_prod_of_nonneg hp_nonneg).mp hp).2
  exact hfst.congr fun s' ↦ (erPairTreeSizeProb_mul_treeDSPLMean_eq_tsum c s').symm

/-- Total expectation identity $\sum_{s'=0}^{\infty} \widehat{P}(S = s') \mathbb{E}[L \mid S = s']
= \mathbb{E}[L \mid L < \infty] = \frac{1}{1 - c}$ for $0 < c < 1$ (Eqs. 49–50). -/
theorem tsum_erPairTreeSizeProb_mul_treeDSPLMean {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∑' s' : ℕ, erPairTreeSizeProb c s' * treeDSPLMean s' = erGeomMeanDist c := by
  have hp : Summable (Function.uncurry fun s' ℓ : ℕ ↦
      erPairTreeSizeProb c s' * ((ℓ : ℝ) * treeDSPL s' ℓ)) :=
    summable_pair_erPairTreeSizeProb_mul_dist hc0 hc1
  calc
    ∑' s' : ℕ, erPairTreeSizeProb c s' * treeDSPLMean s'
        = ∑' s' : ℕ, ∑' ℓ : ℕ, erPairTreeSizeProb c s' * ((ℓ : ℝ) * treeDSPL s' ℓ) :=
      tsum_congr fun s' ↦ erPairTreeSizeProb_mul_treeDSPLMean_eq_tsum c s'
    _ = ∑' ℓ : ℕ, ∑' s' : ℕ, erPairTreeSizeProb c s' * ((ℓ : ℝ) * treeDSPL s' ℓ) :=
      hp.tsum_comm.symm
    _ = ∑' ℓ : ℕ, (ℓ : ℝ) * erGeomDSPL c ℓ := by
      refine tsum_congr fun ℓ ↦ ?_
      rcases eq_or_ne ℓ 0 with rfl | hℓ0
      · simp
      · have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
        have hterm : (fun s' : ℕ ↦ erPairTreeSizeProb c s' * ((ℓ : ℝ) * treeDSPL s' ℓ)) =
            fun s' : ℕ ↦ (ℓ : ℝ) * (treeDSPL s' ℓ * erPairTreeSizeProb c s') :=
          funext fun s' ↦ by ring
        rw [hterm, tsum_mul_left, tsum_treeDSPL_mul_erPairTreeSizeProb hc0 hc1 hℓ1]
    _ = erGeomMeanDist c := tsum_mul_erGeomDSPL hc0.le hc1

/-- Tail-difference formula for the cumulative mean distance $\mathbb{E}[L \mid S \le s]$ for
$0 < c < 1$ and $s \ge 2$ (Eq. 50). -/
theorem cumTreeDSPLMean_eq_tail_ratio {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {s : ℕ} (hs : 2 ≤ s) :
    cumTreeDSPLMean c s =
      (1 / (1 - c)) *
        ((1 - (1 - c) *
            ∑' k : ℕ, erPairTreeSizeProb c (s + 1 + k) * treeDSPLMean (s + 1 + k)) /
          (1 - ∑' k : ℕ, erPairTreeSizeProb c (s + 1 + k))) := by
  have hnum := sum_Icc_two_eq_tsum_sub_tail (summable_erPairTreeSizeProb_mul_treeDSPLMean hc0 hc1)
    (by simp [erPairTreeSizeProb_def]) (by simp [erPairTreeSizeProb_def]) hs
  have hden := sum_Icc_two_eq_tsum_sub_tail (summable_erPairTreeSizeProb hc0 hc1)
    (by simp [erPairTreeSizeProb_def]) (by simp [erPairTreeSizeProb_def]) hs
  rw [cumTreeDSPLMean_def, hnum, hden, tsum_erPairTreeSizeProb_mul_treeDSPLMean hc0 hc1,
    erGeomMeanDist_def, tsum_erPairTreeSizeProb hc0 hc1]
  have h1c : 1 - c ≠ 0 := by linarith
  field_simp [h1c]

/-- Convergence of the cumulative mean distance $\mathbb{E}[L \mid S \le s]$ to
$\mathbb{E}[L \mid L < \infty] = \frac{1}{1 - c}$ as $s \to \infty$ (Section III, line 1325). -/
theorem tendsto_cumTreeDSPLMean_atTop {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun s : ℕ ↦ cumTreeDSPLMean c s) atTop (nhds (erGeomMeanDist c)) := by
  have hnum := tendsto_sum_Icc_two_atTop (summable_erPairTreeSizeProb_mul_treeDSPLMean hc0 hc1)
    (by simp [erPairTreeSizeProb_def]) (by simp [erPairTreeSizeProb_def])
  rw [tsum_erPairTreeSizeProb_mul_treeDSPLMean hc0 hc1] at hnum
  have hden := tendsto_sum_Icc_two_atTop (summable_erPairTreeSizeProb hc0 hc1)
    (by simp [erPairTreeSizeProb_def]) (by simp [erPairTreeSizeProb_def])
  rw [tsum_erPairTreeSizeProb hc0 hc1] at hden
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun s ↦ (cumTreeDSPLMean_def c s).symm

/-! ### Section III.2: Stirling Asymptotics and Lerch Transcendent Approximation (Eqs. 52–53) -/

/-- Subcritical exponential decay factor $z = c e^{1 - c} \in (0, 1)$ for $0 < c < 1$. -/
theorem mul_exp_one_sub_pos_and_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < c * Real.exp (1 - c) ∧ c * Real.exp (1 - c) < 1 := by
  refine ⟨by positivity, ?_⟩
  have h1 := mul_lt_mul_of_pos_right (mul_exp_neg_lt_exp_neg_one hc0 hc1) (Real.exp_pos 1)
  have hlhs : c * Real.exp (-c) * Real.exp 1 = c * Real.exp (1 - c) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hrhs : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have hneg : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [Real.exp_neg] at h1
    exact (le_inv_comm₀ hneg (Real.exp_pos x)).mp h1
  have h2 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ hneg]
    nlinarith
  linarith

private lemma abs_exp_sub_one_le_two_abs {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp t - 1| ≤ 2 * |t| := by
  have hlow : -(2 * |t|) ≤ Real.exp t - 1 := by
    have h1 := Real.add_one_le_exp t
    have h2 := neg_abs_le t
    linarith [abs_nonneg t]
  have hhigh : Real.exp t - 1 ≤ 2 * |t| := by
    calc
      Real.exp t - 1 ≤ Real.exp |t| - 1 := sub_le_sub_right (Real.exp_le_exp.mpr (le_abs_self t)) 1
      _ ≤ 2 * |t| := exp_sub_one_le_two_mul (abs_nonneg t) ht
  exact abs_le.mpr ⟨hlow, hhigh⟩

private lemma log_stirlingSeq_sub_log_sqrt_pi_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (m : ℝ)) := by
  have hstep : ∀ k : ℕ,
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k)) ≤
        (1 / 12 : ℝ) * (1 / (m : ℝ) - 1 / ((m + k : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      have hj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj1_pos : (0 : ℝ) < ((m + j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrob := Stirling.log_stirlingSeq_sdiff_le (m + j)
      have hdecomp : (1 : ℝ) / (12 * ((m + j : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) + 1)) =
          (1 / 12 : ℝ) * (1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ)) := by
        field_simp [hj_pos.ne', hj1_pos.ne']
        push_cast
        ring
      rw [hdecomp] at hrob
      have hrew : Real.log (Stirling.stirlingSeq m) -
          Real.log (Stirling.stirlingSeq (m + (j + 1))) =
        (Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + j))) +
          (Real.log (Stirling.stirlingSeq (m + j)) -
            Real.log (Stirling.stirlingSeq (m + j + 1))) := by
        rw [← Nat.add_assoc]
        ring
      rw [hrew, ← Nat.add_assoc]
      linarith
  have hlim : Tendsto (fun k : ℕ ↦ Real.log (Stirling.stirlingSeq (m + k))) atTop
      (nhds (Real.log (Real.sqrt Real.pi))) := by
    have hcomp : Tendsto (fun k : ℕ ↦ Stirling.stirlingSeq (k + m)) atTop
        (nhds (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat m)
    have hshift : Tendsto (fun k : ℕ ↦ Stirling.stirlingSeq (m + k)) atTop
        (nhds (Real.sqrt Real.pi)) :=
      hcomp.congr fun k ↦ by rw [Nat.add_comm]
    exact (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp hshift
  have hlim_sub : Tendsto (fun k : ℕ ↦
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k))) atTop
      (nhds (Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub hlim
  have hev : ∀ k : ℕ,
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k)) ≤
        1 / (12 * (m : ℝ)) := by
    intro k
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnonneg : 0 ≤ 1 / ((m + k : ℕ) : ℝ) := by positivity
    calc
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k))
          ≤ (1 / 12 : ℝ) * (1 / (m : ℝ) - 1 / ((m + k : ℕ) : ℝ)) := hstep k
      _ ≤ (1 / 12 : ℝ) * (1 / (m : ℝ)) := by linarith
      _ = 1 / (12 * (m : ℝ)) := by ring
  exact le_of_tendsto' hlim_sub hev

private lemma abs_sqrt_pi_div_stirlingSeq_sub_one_le {m : ℕ} (hm : 1 ≤ m) :
    |Real.sqrt Real.pi / Stirling.stirlingSeq m - 1| ≤ 1 / (6 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hge : Real.sqrt Real.pi ≤ Stirling.stirlingSeq m :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hst_pos : 0 < Stirling.stirlingSeq m := hpi_pos.trans_le hge
  have hlog := log_stirlingSeq_sub_log_sqrt_pi_le hm
  rw [← Real.log_div hst_pos.ne' hpi_pos.ne'] at hlog
  have hexp : Stirling.stirlingSeq m / Real.sqrt Real.pi ≤ Real.exp (1 / (12 * (m : ℝ))) := by
    rw [← Real.log_le_iff_le_exp (div_pos hst_pos hpi_pos)]
    exact hlog
  have h12 : 1 / (12 * (m : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hratio_le : Stirling.stirlingSeq m / Real.sqrt Real.pi ≤ 1 + 1 / (6 * (m : ℝ)) := by
    have h2 := exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ 1 / (12 * (m : ℝ))) h12
    have h2' : 2 * (1 / (12 * (m : ℝ))) = 1 / (6 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
    linarith
  have hdiv_le1 : Real.sqrt Real.pi / Stirling.stirlingSeq m ≤ 1 :=
    (div_le_one hst_pos).mpr hge
  have hdiv_ge : 1 - 1 / (6 * (m : ℝ)) ≤ Real.sqrt Real.pi / Stirling.stirlingSeq m := by
    have h1 : 1 ≤ Stirling.stirlingSeq m / Real.sqrt Real.pi := (one_le_div hpi_pos).mpr hge
    have hinv : (Stirling.stirlingSeq m / Real.sqrt Real.pi)⁻¹ =
        Real.sqrt Real.pi / Stirling.stirlingSeq m := inv_div _ _
    rw [← hinv, inv_eq_one_div, le_div_iff₀ (div_pos hst_pos hpi_pos)]
    nlinarith [show (0 : ℝ) ≤ 1 / (6 * (m : ℝ)) by positivity]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_shift_pow_mul_exp_neg_two_sub_one_le {s : ℕ} (hs : 10 ≤ s) :
    |((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) *
        Real.sqrt ((s : ℝ) / ((s : ℝ) - 2)) * Real.exp (-2) - 1| ≤
      10 / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ge10 : (10 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by linarith
  set r : ℝ := (s : ℝ) / ((s : ℝ) - 2)
  have hr_pos : 0 < r := div_pos hs_pos hs2_pos
  set u : ℝ := 2 / (s : ℝ)
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 / 2 := by
    dsimp [u]
    rw [div_le_div_iff₀ hs_pos (by norm_num)]
    linarith
  have hr_inv : r = (1 - u)⁻¹ := by
    dsimp [r, u]
    field_simp [hs_pos.ne', hs2_pos.ne']
  have h1u_pos : 0 < 1 - u := by linarith
  set L : ℝ := Real.log r
  have hL_low : u ≤ L := by
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : Real.log (1 - u) ≤ -u := (Real.log_le_iff_le_exp h1u_pos).mpr h1
    dsimp [L]
    rw [hr_inv, Real.log_inv]
    linarith
  have hL_high : L ≤ u + 2 * u ^ 2 := by
    have hprod : 1 ≤ (1 + u + 2 * u ^ 2) * (1 - u) := by nlinarith
    have hinv_le : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 :=
      (inv_le_iff_one_le_mul₀ h1u_pos).mpr hprod
    have hexp_le : (1 - u)⁻¹ ≤ Real.exp (u + 2 * u ^ 2) :=
      hinv_le.trans (by linarith [Real.add_one_le_exp (u + 2 * u ^ 2)])
    dsimp [L]
    rw [hr_inv]
    exact (Real.log_le_iff_le_exp (inv_pos.mpr h1u_pos)).mpr hexp_le
  set t : ℝ := ((s : ℝ) - 3 / 2) * L - 2
  have ht_low : -(3 / (s : ℝ)) ≤ t := by
    have hs32 : 0 ≤ (s : ℝ) - 3 / 2 := by linarith
    have h1 : ((s : ℝ) - 3 / 2) * u ≤ ((s : ℝ) - 3 / 2) * L :=
      mul_le_mul_of_nonneg_left hL_low hs32
    have h2 : ((s : ℝ) - 3 / 2) * u - 2 = -(3 / (s : ℝ)) := by
      dsimp [u]
      field_simp [hs_pos.ne']
      ring
    have ht_eq : t = ((s : ℝ) - 3 / 2) * L - 2 := rfl
    linarith
  have ht_high : t ≤ 5 / (s : ℝ) := by
    have hs32 : 0 ≤ (s : ℝ) - 3 / 2 := by linarith
    have h1 : ((s : ℝ) - 3 / 2) * L ≤ ((s : ℝ) - 3 / 2) * (u + 2 * u ^ 2) :=
      mul_le_mul_of_nonneg_left hL_high hs32
    have h2 : ((s : ℝ) - 3 / 2) * (u + 2 * u ^ 2) - 2 = 5 / (s : ℝ) - 12 / (s : ℝ) ^ 2 := by
      dsimp [u]
      field_simp [hs_pos.ne']
      ring
    have h12 : 0 ≤ 12 / (s : ℝ) ^ 2 := by positivity
    have ht_eq : t = ((s : ℝ) - 3 / 2) * L - 2 := rfl
    linarith
  have ht_abs : |t| ≤ 5 / (s : ℝ) := by
    refine abs_le.mpr ⟨?_, ht_high⟩
    have hpos5 : 3 / (s : ℝ) ≤ 5 / (s : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hs_pos.le
    linarith
  have ht_half : |t| ≤ 1 / 2 := by
    refine ht_abs.trans ?_
    rw [div_le_div_iff₀ hs_pos (by norm_num)]
    linarith
  have hexp_eq : Real.exp t = r ^ (s - 2) * Real.sqrt r * Real.exp (-2) := by
    have hs_sub2 : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by
      have : (2 : ℕ) ≤ s := by omega
      exact Nat.cast_sub this
    have ht_split : t = (((s - 2 : ℕ) : ℝ) * L + (1 / 2 : ℝ) * L) + (-2) := by
      dsimp [t]
      rw [hs_sub2]
      ring
    rw [ht_split, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hr_pos]
    dsimp [L]
    rw [Real.exp_log hr_pos, mul_comm (1 / 2 : ℝ) (Real.log r)]
  rw [← hexp_eq]
  calc
    |Real.exp t - 1| ≤ 2 * |t| := abs_exp_sub_one_le_two_abs ht_half
    _ ≤ 2 * (5 / (s : ℝ)) := mul_le_mul_of_nonneg_left ht_abs (by norm_num)
    _ = 10 / (s : ℝ) := by ring

/-- Explicit Stirling asymptotic expansion of the size-biased pair tree-size distribution
$\widehat{P}(S = s)$ for $0 < c < 1$:
$$\widehat{P}(S = s) = \frac{1 - c}{\sqrt{2\pi}\, c^2} (c e^{1-c})^s s^{-1/2} +
\mathcal{O}\!\left((c e^{1-c})^s s^{-3/2}\right)$$
(Section III, Eq. 52 derivation). -/
theorem erPairTreeSizeProb_stirling_asymptotic {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, ∀ᶠ s : ℕ in Filter.atTop,
      |erPairTreeSizeProb c s -
          ((1 - c) / (Real.sqrt (2 * Real.pi) * c ^ 2)) *
            (c * Real.exp (1 - c)) ^ s * (s : ℝ) ^ (-(1 / 2 : ℝ))| ≤
        C * ((c * Real.exp (1 - c)) ^ s * (s : ℝ) ^ (-(3 / 2 : ℝ))) := by
  let κ : ℝ := (1 - c) / (Real.sqrt (2 * Real.pi) * c ^ 2)
  let z : ℝ := c * Real.exp (1 - c)
  refine ⟨11 * κ, ?_⟩
  filter_upwards [eventually_ge_atTop 10] with s hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ge10 : (10 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by linarith
  have hm : 1 ≤ s - 2 := by omega
  have hm_cast : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := Nat.cast_sub (by omega)
  have hm_pos : (0 : ℝ) < ((s - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    have h1c : 0 < 1 - c := by linarith
    positivity
  have hz_pos : 0 < z := (mul_exp_one_sub_pos_and_lt_one hc0 hc1).1
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hst_pos : 0 < Stirling.stirlingSeq (s - 2) :=
    hpi_pos.trans_le (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  set A : ℝ := Real.sqrt Real.pi / Stirling.stirlingSeq (s - 2)
  set B : ℝ := ((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) *
      Real.sqrt ((s : ℝ) / ((s : ℝ) - 2)) * Real.exp (-2)
  have hA_err : |A - 1| ≤ 1 / (3 * (s : ℝ)) := by
    have h1 := abs_sqrt_pi_div_stirlingSeq_sub_one_le hm
    have h2 : (s : ℝ) ≤ 2 * ((s - 2 : ℕ) : ℝ) := by rw [hm_cast]; linarith
    calc
      |A - 1| ≤ 1 / (6 * ((s - 2 : ℕ) : ℝ)) := h1
      _ ≤ 1 / (3 * (s : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
  have hB_err : |B - 1| ≤ 10 / (s : ℝ) := abs_shift_pow_mul_exp_neg_two_sub_one_le hs
  have hB_abs : |B| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub B 1
    rw [abs_one] at h1
    have h2 : 10 / (s : ℝ) ≤ 1 := (div_le_one hs_pos).mpr hs_ge10
    linarith
  have hAB_err : |A * B - 1| ≤ 11 / (s : ℝ) := by
    have hsplit : A * B - 1 = (A - 1) * B + (B - 1) := by ring
    rw [hsplit]
    calc
      |(A - 1) * B + (B - 1)| ≤ |(A - 1) * B| + |B - 1| := abs_add_le _ _
      _ = |A - 1| * |B| + |B - 1| := by rw [abs_mul]
      _ ≤ (1 / (3 * (s : ℝ))) * 2 + 10 / (s : ℝ) :=
        add_le_add (mul_le_mul hA_err hB_abs (abs_nonneg B) (by positivity)) hB_err
      _ ≤ 11 / (s : ℝ) := by
        rw [show (1 / (3 * (s : ℝ))) * 2 + 10 / (s : ℝ) = 32 / (3 * (s : ℝ)) by ring]
        rw [div_le_div_iff₀ (by positivity) hs_pos]
        linarith
  have hfac_eq : ((s - 2).factorial : ℝ) =
      Stirling.stirlingSeq (s - 2) *
        (Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) * (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2)) := by
    dsimp [Stirling.stirlingSeq]
    have hden : Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) *
        (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2) ≠ 0 := by positivity
    exact (div_mul_cancel₀ _ hden).symm
  have hrpow_half : (s : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (s : ℝ))⁻¹ := by
    rw [Real.rpow_neg hs_pos.le, Real.sqrt_eq_rpow]
  have hrpow_three_half : (s : ℝ) ^ (-(3 / 2 : ℝ)) = (s : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / (s : ℝ)) := by
    have hsplit : -(3 / 2 : ℝ) = -(1 / 2 : ℝ) + (-1 : ℝ) := by ring
    rw [hsplit, Real.rpow_add hs_pos, Real.rpow_neg_one, ← one_div]
  have hsqrt_rel :
      Real.sqrt (2 * Real.pi) =
        Real.sqrt Real.pi * Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) * (Real.sqrt (s : ℝ))⁻¹ *
          Real.sqrt ((s : ℝ) / ((s : ℝ) - 2)) := by
    rw [hm_cast, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_div hs_pos.le]
    have hsq2 : Real.sqrt ((s : ℝ) - 2) ≠ 0 := (Real.sqrt_pos.2 hs2_pos).ne'
    have hsq_s : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.2 hs_pos).ne'
    field_simp [hsq2, hsq_s]
  have hpow_rel :
      ((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) * (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2) =
        (s : ℝ) ^ (s - 2) * Real.exp (-(((s - 2 : ℕ) : ℝ))) := by
    rw [hm_cast, ← mul_pow, div_mul_div_cancel₀ hs2_pos.ne', div_pow, ← Real.exp_nat_mul,
      div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    rw [hm_cast]
    ring
  have hmain_eq : erPairTreeSizeProb c s = κ * z ^ s * (s : ℝ) ^ (-(1 / 2 : ℝ)) * (A * B) := by
    rw [erPairTreeSizeProb_def, ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), hfac_eq,
      hrpow_half]
    dsimp [κ, z, A, B]
    have hexp_1c : (c * Real.exp (1 - c)) ^ s = c ^ s * Real.exp ((1 - c) * (s : ℝ)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    have hpow_c : c ^ s = c ^ 2 * c ^ (s - 2) := by
      rw [← pow_add, show 2 + (s - 2) = s by omega]
    have hexp_tot : Real.exp ((1 - c) * (s : ℝ)) * Real.exp (-2) =
        Real.exp (-c * (s : ℝ)) * Real.exp (((s - 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, hm_cast]
      congr 1
      ring
    have hc_ne : c ≠ 0 := hc0.ne'
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hst_ne : Stirling.stirlingSeq (s - 2) ≠ 0 := hst_pos.ne'
    have hsq_s2 : Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hpow_s2 : (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2) ≠ 0 := by positivity
    have hsq_s : Real.sqrt (s : ℝ) ≠ 0 := by positivity
    have hsq_c : (Real.sqrt (s : ℝ))⁻¹ * Real.sqrt (s : ℝ) = 1 := inv_mul_cancel₀ hsq_s
    have hexp_c : Real.exp (-(((s - 2 : ℕ) : ℝ))) * Real.exp (((s - 2 : ℕ) : ℝ)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hrel_prod :
        Real.sqrt (2 * Real.pi) *
          (((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) *
            (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2)) *
          (Real.sqrt (s : ℝ) * Real.exp (((s - 2 : ℕ) : ℝ))) =
        Real.sqrt Real.pi * Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) * (s : ℝ) ^ (s - 2) *
          Real.sqrt ((s : ℝ) / ((s : ℝ) - 2)) := by
      conv_lhs => rw [hsqrt_rel]
      calc
        _ = (Real.sqrt Real.pi * Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) *
              Real.sqrt ((s : ℝ) / ((s : ℝ) - 2))) *
            (((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) *
              (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2)) *
            ((Real.sqrt (s : ℝ))⁻¹ * Real.sqrt (s : ℝ)) *
            Real.exp (((s - 2 : ℕ) : ℝ)) := by ring
        _ = (Real.sqrt Real.pi * Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) *
              Real.sqrt ((s : ℝ) / ((s : ℝ) - 2))) *
            ((s : ℝ) ^ (s - 2) *
              (Real.exp (-(((s - 2 : ℕ) : ℝ))) * Real.exp (((s - 2 : ℕ) : ℝ)))) := by
          rw [hsq_c, mul_one, hpow_rel]; ring
        _ = _ := by rw [hexp_c]; ring
    rw [hexp_1c, hpow_c]
    have hgroup :
        (1 - c) / (Real.sqrt (2 * Real.pi) * c ^ 2) *
            (c ^ 2 * c ^ (s - 2) * Real.exp ((1 - c) * (s : ℝ))) *
            (Real.sqrt (s : ℝ))⁻¹ *
            (Real.sqrt Real.pi / Stirling.stirlingSeq (s - 2) *
              (((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) *
                Real.sqrt ((s : ℝ) / ((s : ℝ) - 2)) * Real.exp (-2))) =
          (1 - c) * c ^ (s - 2) *
            (Real.exp ((1 - c) * (s : ℝ)) * Real.exp (-2)) * Real.sqrt Real.pi *
            (((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) * Real.sqrt ((s : ℝ) / ((s : ℝ) - 2))) *
            (Real.sqrt (s : ℝ))⁻¹ /
            (Real.sqrt (2 * Real.pi) * Stirling.stirlingSeq (s - 2)) := by
      field_simp [hc_ne, hpi_ne, hst_ne, hsq_s]
    rw [hgroup, hexp_tot]
    have hratio :
        (Real.exp (((s - 2 : ℕ) : ℝ)) * Real.sqrt Real.pi *
            (((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) * Real.sqrt ((s : ℝ) / ((s : ℝ) - 2))) *
            (Real.sqrt (s : ℝ))⁻¹) /
          (Real.sqrt (2 * Real.pi) * Stirling.stirlingSeq (s - 2)) =
        (s : ℝ) ^ (s - 2) /
          (Stirling.stirlingSeq (s - 2) *
            (Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) *
              (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2))) := by
      rw [div_eq_div_iff (mul_ne_zero hpi_ne hst_ne)
        (mul_ne_zero hst_ne (mul_ne_zero hsq_s2 hpow_s2))]
      have h1 :
          Real.exp (((s - 2 : ℕ) : ℝ)) * Real.sqrt Real.pi *
              (((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) * Real.sqrt ((s : ℝ) / ((s : ℝ) - 2))) *
              (Real.sqrt (s : ℝ))⁻¹ *
              (Stirling.stirlingSeq (s - 2) *
                (Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) *
                  (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2))) =
            Stirling.stirlingSeq (s - 2) * (Real.sqrt (s : ℝ))⁻¹ *
              (Real.sqrt Real.pi * Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) *
                Real.sqrt ((s : ℝ) / ((s : ℝ) - 2)) *
                (((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) *
                  (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2)) *
                Real.exp (((s - 2 : ℕ) : ℝ))) := by ring
      rw [h1, hpow_rel]
      have h2 :
          Stirling.stirlingSeq (s - 2) * (Real.sqrt (s : ℝ))⁻¹ *
              (Real.sqrt Real.pi * Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) *
                Real.sqrt ((s : ℝ) / ((s : ℝ) - 2)) *
                ((s : ℝ) ^ (s - 2) * Real.exp (-(((s - 2 : ℕ) : ℝ)))) *
                Real.exp (((s - 2 : ℕ) : ℝ))) =
            Stirling.stirlingSeq (s - 2) * (s : ℝ) ^ (s - 2) *
              (Real.sqrt Real.pi * Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) *
                (Real.sqrt (s : ℝ))⁻¹ * Real.sqrt ((s : ℝ) / ((s : ℝ) - 2))) *
              (Real.exp (-(((s - 2 : ℕ) : ℝ))) * Real.exp (((s - 2 : ℕ) : ℝ))) := by ring
      rw [h2, ← hsqrt_rel, hexp_c]
      ring
    calc
      ((1 - c) * (s : ℝ) ^ (s - 2) * c ^ (s - 2) * Real.exp (-c * (s : ℝ))) /
          (Stirling.stirlingSeq (s - 2) *
            (Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) *
              (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2)))
          = ((1 - c) * c ^ (s - 2) * Real.exp (-c * (s : ℝ))) *
              ((s : ℝ) ^ (s - 2) /
                (Stirling.stirlingSeq (s - 2) *
                  (Real.sqrt (2 * ((s - 2 : ℕ) : ℝ)) *
                    (((s - 2 : ℕ) : ℝ) / Real.exp 1) ^ (s - 2)))) := by ring
      _ = ((1 - c) * c ^ (s - 2) * Real.exp (-c * (s : ℝ))) *
            ((Real.exp (((s - 2 : ℕ) : ℝ)) * Real.sqrt Real.pi *
              (((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) * Real.sqrt ((s : ℝ) / ((s : ℝ) - 2))) *
              (Real.sqrt (s : ℝ))⁻¹) /
            (Real.sqrt (2 * Real.pi) * Stirling.stirlingSeq (s - 2))) := by rw [← hratio]
      _ = ((1 - c) * c ^ (s - 2) *
            (Real.exp (-c * (s : ℝ)) * Real.exp (((s - 2 : ℕ) : ℝ))) * Real.sqrt Real.pi *
            (((s : ℝ) / ((s : ℝ) - 2)) ^ (s - 2) * Real.sqrt ((s : ℝ) / ((s : ℝ) - 2))) *
            (Real.sqrt (s : ℝ))⁻¹) /
          (Real.sqrt (2 * Real.pi) * Stirling.stirlingSeq (s - 2)) := by ring
  rw [hmain_eq, hrpow_three_half]
  have hfactor : κ * z ^ s * (s : ℝ) ^ (-(1 / 2 : ℝ)) * (A * B) -
      κ * z ^ s * (s : ℝ) ^ (-(1 / 2 : ℝ)) =
      (κ * z ^ s * (s : ℝ) ^ (-(1 / 2 : ℝ))) * (A * B - 1) := by ring
  rw [hfactor, abs_mul, abs_of_pos (by positivity : 0 < κ * z ^ s * (s : ℝ) ^ (-(1 / 2 : ℝ)))]
  calc
    κ * z ^ s * (s : ℝ) ^ (-(1 / 2 : ℝ)) * |A * B - 1|
        ≤ κ * z ^ s * (s : ℝ) ^ (-(1 / 2 : ℝ)) * (11 / (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hAB_err (by positivity)
    _ = 11 * κ * (z ^ s * ((s : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / (s : ℝ)))) := by ring

private noncomputable def lerchPhiSeriesTerm (z s a : ℝ) (n : ℕ) : ℝ :=
  z ^ n / ((n : ℝ) + a) ^ s

private lemma lerchPhiSeriesTerm_def (z s a : ℝ) (n : ℕ) :
    lerchPhiSeriesTerm z s a n = z ^ n / ((n : ℝ) + a) ^ s := rfl

private lemma summable_lerchPhiSeriesTerm {z s a : ℝ} (hs : -1 < s) (ha : 0 < a)
    (hz : |z| < 1) :
    Summable (lerchPhiSeriesTerm z s a) :=
  (Real.hasSum_lerchPhi hs ha hz).summable

private lemma lerchPhi_eq_tsum_series {z s a : ℝ} (hs : -1 < s) (ha : 0 < a) (hz : |z| < 1) :
    Real.lerchPhi z s a = ∑' n : ℕ, lerchPhiSeriesTerm z s a n :=
  (Real.tsum_eq_lerchPhi hs ha hz).symm

private lemma lerchPhi_le_inv_one_sub {z s a : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hs : 0 ≤ s) (ha : 1 ≤ a) :
    Real.lerchPhi z s a ≤ 1 / (1 - z) := by
  have hz : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have hs1 : -1 < s := by linarith
  have ha0 : 0 < a := by linarith
  rw [lerchPhi_eq_tsum_series hs1 ha0 hz]
  have hsum := summable_lerchPhiSeriesTerm hs1 ha0 hz
  have hgeom : Summable fun n : ℕ ↦ z ^ n := summable_geometric_of_lt_one hz0 hz1
  calc
    ∑' n : ℕ, lerchPhiSeriesTerm z s a n
        ≤ ∑' n : ℕ, z ^ n := by
      refine hsum.tsum_le_tsum (fun n ↦ ?_) hgeom
      rw [lerchPhiSeriesTerm_def]
      have hbase : (1 : ℝ) ≤ (n : ℝ) + a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hden : (1 : ℝ) ≤ ((n : ℝ) + a) ^ s := Real.one_le_rpow hbase hs
      exact div_le_self (pow_nonneg hz0 n) hden
    _ = 1 / (1 - z) := by rw [tsum_geometric_of_lt_one hz0 hz1, one_div]

private lemma summable_z_pow_mul_rpow_nonpos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    {p : ℝ} (hp : 0 ≤ p) (s : ℕ) :
    Summable (fun n : ℕ ↦ z ^ (s + 1 + n) * (((s + 1 + n : ℕ) : ℝ) ^ (-p))) ∧
      ∑' n : ℕ, z ^ (s + 1 + n) * (((s + 1 + n : ℕ) : ℝ) ^ (-p)) ≤
        (1 / (1 - z)) * (z ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (-p))) := by
  have hgeom : Summable fun n : ℕ ↦ (z ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (-p))) * z ^ n :=
    (summable_geometric_of_lt_one hz0.le hz1).mul_left _
  have hle : ∀ n : ℕ, z ^ (s + 1 + n) * (((s + 1 + n : ℕ) : ℝ) ^ (-p)) ≤
      (z ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (-p))) * z ^ n := by
    intro n
    have h1 : 0 < ((s + 1 : ℕ) : ℝ) := by positivity
    have h2 : ((s + 1 : ℕ) : ℝ) ≤ ((s + 1 + n : ℕ) : ℝ) := by
      exact_mod_cast (by omega : s + 1 ≤ s + 1 + n)
    have hr := Real.rpow_le_rpow_of_nonpos h1 h2 (neg_nonpos.mpr hp)
    rw [pow_add]
    calc
      z ^ (s + 1) * z ^ n * (((s + 1 + n : ℕ) : ℝ) ^ (-p))
          ≤ z ^ (s + 1) * z ^ n * (((s + 1 : ℕ) : ℝ) ^ (-p)) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (z ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (-p))) * z ^ n := by ring
  have hsum : Summable fun n : ℕ ↦ z ^ (s + 1 + n) * (((s + 1 + n : ℕ) : ℝ) ^ (-p)) :=
    hgeom.of_nonneg_of_le (fun _ ↦ by positivity) hle
  refine ⟨hsum, ?_⟩
  calc
    ∑' n : ℕ, z ^ (s + 1 + n) * (((s + 1 + n : ℕ) : ℝ) ^ (-p))
        ≤ ∑' n : ℕ, (z ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (-p))) * z ^ n :=
      hsum.tsum_le_tsum hle hgeom
    _ = (z ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (-p))) * (1 - z)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hz0.le hz1]
    _ = (1 / (1 - z)) * (z ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (-p))) := by ring

private lemma erPairTreeSizeProb_tail_lerch_error {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, ∀ᶠ s : ℕ in Filter.atTop,
      |(∑' k : ℕ, erPairTreeSizeProb c (s + 1 + k)) -
          ((1 - c) / (Real.sqrt (2 * Real.pi) * c ^ 2)) * (c * Real.exp (1 - c)) ^ (s + 1) *
            (Real.lerchPhi (c * Real.exp (1 - c)) (1 / 2) ((s : ℝ) + 1) -
              Real.lerchPhi (c * Real.exp (1 - c)) (3 / 2) ((s : ℝ) + 1))| ≤
        C * ((c * Real.exp (1 - c)) ^ (s + 1) / ((s : ℝ) + 1)) := by
  let κ : ℝ := (1 - c) / (Real.sqrt (2 * Real.pi) * c ^ 2)
  let z : ℝ := c * Real.exp (1 - c)
  have hz0 : 0 < z := (mul_exp_one_sub_pos_and_lt_one hc0 hc1).1
  have hz1 : z < 1 := (mul_exp_one_sub_pos_and_lt_one hc0 hc1).2
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    have h1c : 0 < 1 - c := by linarith
    positivity
  obtain ⟨C_P, hC_P⟩ := erPairTreeSizeProb_stirling_asymptotic hc0 hc1
  rw [eventually_atTop] at hC_P
  obtain ⟨S₀, hS₀⟩ := hC_P
  refine ⟨(max C_P 0 + κ) / (1 - z), ?_⟩
  filter_upwards [eventually_ge_atTop S₀] with s hs
  have hz_abs : |z| < 1 := by rwa [abs_of_nonneg hz0.le]
  have ha_pos : 0 < (s : ℝ) + 1 := by positivity
  have hsum_P : Summable fun k : ℕ ↦ erPairTreeSizeProb c (s + 1 + k) :=
    (summable_erPairTreeSizeProb hc0 hc1).comp_injective fun _ _ h ↦ by omega
  have hsum_L1 : Summable fun k : ℕ ↦
      κ * z ^ (s + 1) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k :=
    (summable_lerchPhiSeriesTerm (by norm_num) ha_pos hz_abs).mul_left _
  have hsum_L2 : Summable fun k : ℕ ↦
      κ * z ^ (s + 1) * lerchPhiSeriesTerm z (3 / 2) ((s : ℝ) + 1) k :=
    (summable_lerchPhiSeriesTerm (by norm_num) ha_pos hz_abs).mul_left _
  have hL_eq : κ * z ^ (s + 1) *
      (Real.lerchPhi z (1 / 2) ((s : ℝ) + 1) - Real.lerchPhi z (3 / 2) ((s : ℝ) + 1)) =
      ∑' k : ℕ, (κ * z ^ (s + 1) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k -
        κ * z ^ (s + 1) * lerchPhiSeriesTerm z (3 / 2) ((s : ℝ) + 1) k) := by
    rw [mul_sub,
      lerchPhi_eq_tsum_series (by norm_num) ha_pos hz_abs,
      lerchPhi_eq_tsum_series (by norm_num) ha_pos hz_abs,
      ← tsum_mul_left, ← tsum_mul_left, hsum_L1.tsum_sub hsum_L2]
  have hdiff_sum : Summable fun k : ℕ ↦
      erPairTreeSizeProb c (s + 1 + k) -
        (κ * z ^ (s + 1) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k -
          κ * z ^ (s + 1) * lerchPhiSeriesTerm z (3 / 2) ((s : ℝ) + 1) k) :=
    hsum_P.sub (hsum_L1.sub hsum_L2)
  rw [hL_eq, ← hsum_P.tsum_sub (hsum_L1.sub hsum_L2)]
  obtain ⟨hsum_maj, hmaj_le⟩ :=
    summable_z_pow_mul_rpow_nonpos hz0 hz1 (by norm_num : (0 : ℝ) ≤ 3 / 2) s
  have hterm_bound : ∀ k : ℕ,
      |erPairTreeSizeProb c (s + 1 + k) -
          (κ * z ^ (s + 1) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k -
            κ * z ^ (s + 1) * lerchPhiSeriesTerm z (3 / 2) ((s : ℝ) + 1) k)| ≤
        (max C_P 0 + κ) * (z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    intro k
    have hk_ge : S₀ ≤ s + 1 + k := by omega
    have hP := hS₀ (s + 1 + k) hk_ge
    have hL1 : κ * z ^ (s + 1) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k =
        κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [lerchPhiSeriesTerm_def, div_eq_mul_inv, ← Real.rpow_neg (by positivity), pow_add]
      have hcast : ((k : ℝ) + ((s : ℝ) + 1)) = ((s + 1 + k : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      ring
    have hL2 : κ * z ^ (s + 1) * lerchPhiSeriesTerm z (3 / 2) ((s : ℝ) + 1) k =
        κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
      rw [lerchPhiSeriesTerm_def, div_eq_mul_inv, ← Real.rpow_neg (by positivity), pow_add]
      have hcast : ((k : ℝ) + ((s : ℝ) + 1)) = ((s + 1 + k : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      ring
    rw [hL1, hL2]
    have hrew : erPairTreeSizeProb c (s + 1 + k) -
        (κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) -
          κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) =
        (erPairTreeSizeProb c (s + 1 + k) -
            κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) +
          κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
    rw [hrew]
    calc
      |(erPairTreeSizeProb c (s + 1 + k) -
            κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) +
          κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))|
          ≤ |erPairTreeSizeProb c (s + 1 + k) -
              κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))| +
            |κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))| := abs_add_le _ _
      _ ≤ C_P * (z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) +
            κ * (z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
        refine add_le_add hP ?_
        rw [abs_of_pos (by positivity)]
        linarith [show κ * z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
          κ * (z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) by ring]
      _ ≤ (max C_P 0 + κ) * (z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
        have hpos_t : 0 ≤ z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
          positivity
        nlinarith [le_max_left C_P 0]
  have hrpow_le_inv : ((s + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / ((s : ℝ) + 1) := by
    have h1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s + 1)
    have h2 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : -(3 / 2 : ℝ) ≤ (-1 : ℝ))
    rw [Real.rpow_neg_one, ← one_div] at h2
    convert h2 using 2
    push_cast
    ring
  calc
    |∑' k : ℕ, (erPairTreeSizeProb c (s + 1 + k) -
        (κ * z ^ (s + 1) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k -
          κ * z ^ (s + 1) * lerchPhiSeriesTerm z (3 / 2) ((s : ℝ) + 1) k))|
        ≤ ∑' k : ℕ, ‖erPairTreeSizeProb c (s + 1 + k) -
            (κ * z ^ (s + 1) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k -
              κ * z ^ (s + 1) * lerchPhiSeriesTerm z (3 / 2) ((s : ℝ) + 1) k)‖ :=
      norm_tsum_le_tsum_norm hdiff_sum.norm
    _ ≤ ∑' k : ℕ, (max C_P 0 + κ) *
          (z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      hdiff_sum.norm.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using hterm_bound k)
        (hsum_maj.mul_left _)
    _ = (max C_P 0 + κ) * ∑' k : ℕ,
          z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := tsum_mul_left
    _ ≤ (max C_P 0 + κ) * ((1 / (1 - z)) * (z ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))) :=
      mul_le_mul_of_nonneg_left hmaj_le (by positivity)
    _ ≤ (max C_P 0 + κ) * ((1 / (1 - z)) * (z ^ (s + 1) * (1 / ((s : ℝ) + 1)))) := by
      have h1z : 0 < 1 - z := by linarith
      gcongr
    _ = ((max C_P 0 + κ) / (1 - z)) * (z ^ (s + 1) / ((s : ℝ) + 1)) := by ring

private lemma erPairTreeSizeProb_mul_treeDSPLMean_tail_lerch_error
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, ∀ᶠ s : ℕ in Filter.atTop,
      |(∑' k : ℕ, erPairTreeSizeProb c (s + 1 + k) * treeDSPLMean (s + 1 + k)) -
          ((1 - c) / (Real.sqrt (2 * Real.pi) * c ^ 2)) * (c * Real.exp (1 - c)) ^ (s + 1) *
            (Real.sqrt (Real.pi / 2) / (1 - c * Real.exp (1 - c)) -
              (4 / 3 : ℝ) * Real.lerchPhi (c * Real.exp (1 - c)) (1 / 2) ((s : ℝ) + 1))| ≤
        C * ((c * Real.exp (1 - c)) ^ (s + 1) / ((s : ℝ) + 1)) := by
  let κ : ℝ := (1 - c) / (Real.sqrt (2 * Real.pi) * c ^ 2)
  let z : ℝ := c * Real.exp (1 - c)
  have hz0 : 0 < z := (mul_exp_one_sub_pos_and_lt_one hc0 hc1).1
  have hz1 : z < 1 := (mul_exp_one_sub_pos_and_lt_one hc0 hc1).2
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    have h1c : 0 < 1 - c := by linarith
    positivity
  obtain ⟨C_P, hC_P⟩ := erPairTreeSizeProb_stirling_asymptotic hc0 hc1
  obtain ⟨C_M, hC_M⟩ := treeDSPLMean_asymptotic
  let K_P : ℝ := max C_P 0
  let K_M : ℝ := max C_M 0
  let K : ℝ := κ * K_M + K_P * (Real.sqrt (Real.pi / 2) + 4 / 3) + K_P * K_M
  rw [eventually_atTop] at hC_P hC_M
  obtain ⟨S_P, hS_P⟩ := hC_P
  obtain ⟨S_M, hS_M⟩ := hC_M
  refine ⟨K / (1 - z), ?_⟩
  filter_upwards [eventually_ge_atTop (max (max S_P S_M) 1)] with s hs
  have hz_abs : |z| < 1 := by rwa [abs_of_nonneg hz0.le]
  have ha_pos : 0 < (s : ℝ) + 1 := by positivity
  have hsum_PM : Summable fun k : ℕ ↦
      erPairTreeSizeProb c (s + 1 + k) * treeDSPLMean (s + 1 + k) :=
    (summable_erPairTreeSizeProb_mul_treeDSPLMean hc0 hc1).comp_injective fun _ _ h ↦ by omega
  have hsum_G : Summable fun k : ℕ ↦ (κ * Real.sqrt (Real.pi / 2) * z ^ (s + 1)) * z ^ k :=
    (summable_geometric_of_lt_one hz0.le hz1).mul_left _
  have hsum_L : Summable fun k : ℕ ↦
      (κ * (4 / 3 : ℝ) * z ^ (s + 1)) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k :=
    (summable_lerchPhiSeriesTerm (by norm_num) ha_pos hz_abs).mul_left _
  have hsum_G' : Summable fun k : ℕ ↦
      (κ * z ^ (s + 1)) * (Real.sqrt (Real.pi / 2) * z ^ k) :=
    ((summable_geometric_of_lt_one hz0.le hz1).mul_left _).mul_left _
  have hsum_L' : Summable fun k : ℕ ↦
      (κ * z ^ (s + 1)) * ((4 / 3 : ℝ) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k) :=
    ((summable_lerchPhiSeriesTerm (by norm_num) ha_pos hz_abs).mul_left _).mul_left _
  have hA_eq : κ * z ^ (s + 1) *
      (Real.sqrt (Real.pi / 2) / (1 - z) -
        (4 / 3 : ℝ) * Real.lerchPhi z (1 / 2) ((s : ℝ) + 1)) =
      ∑' k : ℕ, ((κ * Real.sqrt (Real.pi / 2) * z ^ (s + 1)) * z ^ k -
        (κ * (4 / 3 : ℝ) * z ^ (s + 1)) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k) := by
    rw [mul_sub, div_eq_mul_inv, ← tsum_geometric_of_lt_one hz0.le hz1,
      lerchPhi_eq_tsum_series (by norm_num) ha_pos hz_abs,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← hsum_G'.tsum_sub hsum_L']
    refine tsum_congr fun k ↦ by ring
  have hdiff_sum : Summable fun k : ℕ ↦
      erPairTreeSizeProb c (s + 1 + k) * treeDSPLMean (s + 1 + k) -
        ((κ * Real.sqrt (Real.pi / 2) * z ^ (s + 1)) * z ^ k -
          (κ * (4 / 3 : ℝ) * z ^ (s + 1)) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k) :=
    hsum_PM.sub (hsum_G.sub hsum_L)
  rw [hA_eq, ← hsum_PM.tsum_sub (hsum_G.sub hsum_L)]
  obtain ⟨hsum_maj, hmaj_le⟩ :=
    summable_z_pow_mul_rpow_nonpos hz0 hz1 zero_le_one s
  have hterm_bound : ∀ k : ℕ,
      |erPairTreeSizeProb c (s + 1 + k) * treeDSPLMean (s + 1 + k) -
          ((κ * Real.sqrt (Real.pi / 2) * z ^ (s + 1)) * z ^ k -
            (κ * (4 / 3 : ℝ) * z ^ (s + 1)) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k)| ≤
        K * (z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-1 : ℝ))) := by
    intro k
    set n : ℕ := s + 1 + k
    have hn_ge1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
    have hn_ge1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    have hP_err : |erPairTreeSizeProb c n - κ * z ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ))| ≤
        K_P * (z ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
      (hS_P n (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left C_P 0) (by positivity))
    have hM_err : |treeDSPLMean n - (Real.sqrt (Real.pi / 2) * Real.sqrt (n : ℝ) - 4 / 3)| ≤
        K_M / Real.sqrt (n : ℝ) :=
      (hS_M n (by omega)).trans
        (div_le_div_of_nonneg_right (le_max_left C_M 0) (Real.sqrt_nonneg _))
    set P₀ : ℝ := κ * z ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ))
    set M₀ : ℝ := Real.sqrt (Real.pi / 2) * Real.sqrt (n : ℝ) - 4 / 3
    set EP : ℝ := erPairTreeSizeProb c n - P₀
    set EM : ℝ := treeDSPLMean n - M₀
    have hsqrt_cancel : (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (n : ℝ) = 1 := by
      rw [Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
      exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne'
    have hP₀M₀ : P₀ * M₀ =
        (κ * Real.sqrt (Real.pi / 2) * z ^ (s + 1)) * z ^ k -
          (κ * (4 / 3 : ℝ) * z ^ (s + 1)) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k := by
      have hcast : ((k : ℝ) + ((s : ℝ) + 1)) = (n : ℝ) := by dsimp [n]; push_cast; ring
      have hterm_eq : lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k =
          z ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [lerchPhiSeriesTerm_def, hcast, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      dsimp [P₀, M₀]
      rw [hterm_eq, pow_add]
      calc
        κ * (z ^ (s + 1) * z ^ k) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt (Real.pi / 2) * Real.sqrt (n : ℝ) - 4 / 3)
            = (κ * Real.sqrt (Real.pi / 2) * z ^ (s + 1)) * z ^ k *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (n : ℝ)) -
              (κ * (4 / 3 : ℝ) * z ^ (s + 1)) * (z ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = _ := by rw [hsqrt_cancel]; ring
    have hsplit : erPairTreeSizeProb c n * treeDSPLMean n - P₀ * M₀ =
        P₀ * EM + EP * M₀ + EP * EM := by
      dsimp [EP, EM]
      ring
    have hrpow_1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow, ← mul_inv,
        ← Real.rpow_add hn_pos, Real.rpow_neg_one]
      norm_num
    have hrpow_32_le_1 : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (n : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1_real (by norm_num)
    have hrpow_32_sqrt : (n : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
      have h1 : -(3 / 2 : ℝ) = (-1 : ℝ) + (-(1 / 2 : ℝ)) := by ring
      rw [h1, Real.rpow_add hn_pos, mul_assoc, hsqrt_cancel, mul_one]
    have hrpow_2_le_1 : (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ ≤ (n : ℝ) ^ (-1 : ℝ) := by
      calc
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ))⁻¹
            ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt hn_ge1_real
          exact inv_le_one_of_one_le₀ h1
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := mul_one _
        _ ≤ (n : ℝ) ^ (-1 : ℝ) := hrpow_32_le_1
    have hterm1 : |P₀ * EM| ≤ κ * K_M * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < P₀)]
      calc
        P₀ * |EM| ≤ P₀ * (K_M / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_err (by positivity)
        _ = κ * K_M * (z ^ n * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (n : ℝ))⁻¹)) := by
          dsimp [P₀]
          rw [div_eq_mul_inv]
          ring
        _ = κ * K_M * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) := by rw [hrpow_1]
    have hterm2 :
        |EP * M₀| ≤ K_P * (Real.sqrt (Real.pi / 2) + 4 / 3) * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) := by
      have hM₀_abs : |M₀| ≤ Real.sqrt (Real.pi / 2) * Real.sqrt (n : ℝ) + 4 / 3 := by
        dsimp [M₀]
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)])
      rw [abs_mul]
      calc
        |EP| * |M₀| ≤ (K_P * (z ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)))) *
            (Real.sqrt (Real.pi / 2) * Real.sqrt (n : ℝ) + 4 / 3) :=
          mul_le_mul hP_err hM₀_abs (abs_nonneg M₀) (by positivity)
        _ = K_P * Real.sqrt (Real.pi / 2) *
              (z ^ n * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt (n : ℝ))) +
              K_P * (4 / 3 : ℝ) * (z ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ K_P * Real.sqrt (Real.pi / 2) * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) +
              K_P * (4 / 3 : ℝ) * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) := by
          rw [hrpow_32_sqrt]
          gcongr
        _ = K_P * (Real.sqrt (Real.pi / 2) + 4 / 3) * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) := by ring
    have hterm3 : |EP * EM| ≤ K_P * K_M * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) := by
      rw [abs_mul]
      calc
        |EP| * |EM| ≤ (K_P * (z ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)))) * (K_M / Real.sqrt (n : ℝ)) :=
          mul_le_mul hP_err hM_err (abs_nonneg EM) (by positivity)
        _ = K_P * K_M * (z ^ n * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ))⁻¹)) := by
          rw [div_eq_mul_inv]
          ring
        _ ≤ K_P * K_M * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) := by gcongr
    rw [← hP₀M₀, hsplit]
    calc
      |P₀ * EM + EP * M₀ + EP * EM| ≤ |P₀ * EM + EP * M₀| + |EP * EM| := abs_add_le _ _
      _ ≤ (|P₀ * EM| + |EP * M₀|) + |EP * EM| := add_le_add_left (abs_add_le _ _) _
      _ ≤ κ * K_M * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) +
            K_P * (Real.sqrt (Real.pi / 2) + 4 / 3) * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) +
            K_P * K_M * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = K * (z ^ n * (n : ℝ) ^ (-1 : ℝ)) := by dsimp [K]; ring
  have hcast1 : ((s + 1 : ℕ) : ℝ) ^ (-1 : ℝ) = 1 / ((s : ℝ) + 1) := by
    rw [Real.rpow_neg_one, ← one_div]
    push_cast
    ring
  calc
    |∑' k : ℕ, (erPairTreeSizeProb c (s + 1 + k) * treeDSPLMean (s + 1 + k) -
        ((κ * Real.sqrt (Real.pi / 2) * z ^ (s + 1)) * z ^ k -
          (κ * (4 / 3 : ℝ) * z ^ (s + 1)) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k))|
        ≤ ∑' k : ℕ, ‖erPairTreeSizeProb c (s + 1 + k) * treeDSPLMean (s + 1 + k) -
            ((κ * Real.sqrt (Real.pi / 2) * z ^ (s + 1)) * z ^ k -
              (κ * (4 / 3 : ℝ) * z ^ (s + 1)) * lerchPhiSeriesTerm z (1 / 2) ((s : ℝ) + 1) k)‖ :=
      norm_tsum_le_tsum_norm hdiff_sum.norm
    _ ≤ ∑' k : ℕ, K * (z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-1 : ℝ))) :=
      hdiff_sum.norm.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using hterm_bound k)
        (hsum_maj.mul_left _)
    _ = K * ∑' k : ℕ, z ^ (s + 1 + k) * (((s + 1 + k : ℕ) : ℝ) ^ (-1 : ℝ)) := tsum_mul_left
    _ ≤ K * ((1 / (1 - z)) * (z ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (-1 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hmaj_le (by positivity)
    _ = (K / (1 - z)) * (z ^ (s + 1) / ((s : ℝ) + 1)) := by rw [hcast1]; ring

/-- Exponentially-damped asymptotic accuracy of the Lerch transcendent approximation
`cumTreeDSPLLerchApprox c s` for the cumulative mean distance $\mathbb{E}[L \mid S \le s]$
for $0 < c < 1$:
$$\left|\mathbb{E}[L \mid S \le s] - \mathrm{cumTreeDSPLLerchApprox}(c, s)\right| \le
C \frac{(c e^{1-c})^{s+1}}{s + 1}$$
(Section III, Eqs. 52–53). -/
theorem cumTreeDSPLMean_lerchApprox_error {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, ∀ᶠ s : ℕ in Filter.atTop,
      |cumTreeDSPLMean c s - cumTreeDSPLLerchApprox c s| ≤
        C * ((c * Real.exp (1 - c)) ^ (s + 1) / ((s : ℝ) + 1)) := by
  let κ : ℝ := (1 - c) / (Real.sqrt (2 * Real.pi) * c ^ 2)
  let z : ℝ := c * Real.exp (1 - c)
  have hz0 : 0 < z := (mul_exp_one_sub_pos_and_lt_one hc0 hc1).1
  have hz1 : z < 1 := (mul_exp_one_sub_pos_and_lt_one hc0 hc1).2
  have h1c : 0 < 1 - c := by linarith
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨C₁, hC₁⟩ := erPairTreeSizeProb_mul_treeDSPLMean_tail_lerch_error hc0 hc1
  obtain ⟨C₂, hC₂⟩ := erPairTreeSizeProb_tail_lerch_error hc0 hc1
  let K₁ : ℝ := max C₁ 0
  let K₂ : ℝ := max C₂ 0
  let B_num : ℝ := 1 + (1 - c) * κ * (Real.sqrt (Real.pi / 2) / (1 - z) + (4 / 3 : ℝ) / (1 - z))
  let C_tot : ℝ := (1 / (1 - c)) * (4 * ((1 - c) * K₁ + B_num * K₂))
  refine ⟨C_tot, ?_⟩
  have hden_tendsto : Tendsto (fun s : ℕ ↦ ∑' k : ℕ, erPairTreeSizeProb c (s + 1 + k))
      atTop (nhds 0) := by
    have h1 := tendsto_sum_Icc_two_atTop (summable_erPairTreeSizeProb hc0 hc1)
      (by simp [erPairTreeSizeProb_def]) (by simp [erPairTreeSizeProb_def])
    rw [tsum_erPairTreeSizeProb hc0 hc1] at h1
    have h2 : Tendsto (fun s : ℕ ↦ 1 - ∑ s' ∈ Finset.Icc 2 s, erPairTreeSizeProb c s')
        atTop (nhds (1 - 1)) := tendsto_const_nhds.sub h1
    rw [sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with s hs
    have hsub := sum_Icc_two_eq_tsum_sub_tail (summable_erPairTreeSizeProb hc0 hc1)
      (by simp [erPairTreeSizeProb_def]) (by simp [erPairTreeSizeProb_def]) hs
    rw [tsum_erPairTreeSizeProb hc0 hc1] at hsub
    linarith
  have hz_tendsto : Tendsto (fun s : ℕ ↦ z ^ (s + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1).comp (tendsto_add_atTop_nat 1)
  have hden_ev := (tendsto_order.mp hden_tendsto).2 (1 / 4 : ℝ) (by norm_num)
  have hz_ev := (tendsto_order.mp hz_tendsto).2
    (1 / (4 * (κ * (1 / (1 - z)) + 1))) (by positivity)
  filter_upwards [hC₁, hC₂, eventually_ge_atTop 2, hden_ev, hz_ev] with s h1 h2 hs2 hTden hz_small
  set T_num : ℝ := (1 - c) *
    ∑' k : ℕ, erPairTreeSizeProb c (s + 1 + k) * treeDSPLMean (s + 1 + k)
  set T_den : ℝ := ∑' k : ℕ, erPairTreeSizeProb c (s + 1 + k)
  set A_num : ℝ := (1 - c) * (κ * z ^ (s + 1)) *
    (Real.sqrt (Real.pi / 2) / (1 - z) - (4 / 3 : ℝ) * Real.lerchPhi z (1 / 2) ((s : ℝ) + 1))
  set A_den : ℝ := (κ * z ^ (s + 1)) *
    (Real.lerchPhi z (1 / 2) ((s : ℝ) + 1) - Real.lerchPhi z (3 / 2) ((s : ℝ) + 1))
  have hL1_nonneg : 0 ≤ Real.lerchPhi z (1 / 2) ((s : ℝ) + 1) :=
    Real.lerchPhi_nonneg (by norm_num) (by positivity) hz1
  have hL2_nonneg : 0 ≤ Real.lerchPhi z (3 / 2) ((s : ℝ) + 1) :=
    Real.lerchPhi_nonneg (by norm_num) (by positivity) hz1
  have hL1_le : Real.lerchPhi z (1 / 2) ((s : ℝ) + 1) ≤ 1 / (1 - z) :=
    lerchPhi_le_inv_one_sub hz0.le hz1 (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hL2_le : Real.lerchPhi z (3 / 2) ((s : ℝ) + 1) ≤ 1 / (1 - z) :=
    lerchPhi_le_inv_one_sub hz0.le hz1 (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hAden_abs : |A_den| ≤ 1 / 4 := by
    have hdiff : |Real.lerchPhi z (1 / 2) ((s : ℝ) + 1) -
        Real.lerchPhi z (3 / 2) ((s : ℝ) + 1)| ≤ 1 / (1 - z) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp [A_den]
    rw [abs_mul, abs_of_pos (by positivity : 0 < κ * z ^ (s + 1))]
    have h1 : κ * z ^ (s + 1) * (1 / (1 - z)) ≤ 1 / 4 := by
      have h1z : 0 < 1 - z := by linarith
      have hpos_coeff : 0 < κ * (1 / (1 - z)) := by positivity
      have hlt := mul_lt_mul_of_pos_left hz_small hpos_coeff
      have hle_quarter : (κ * (1 / (1 - z))) * (1 / (4 * (κ * (1 / (1 - z)) + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith [show κ * z ^ (s + 1) * (1 / (1 - z)) =
        (κ * (1 / (1 - z))) * z ^ (s + 1) by ring]
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans h1
  have hTden_nonneg : 0 ≤ T_den :=
    tsum_nonneg fun k ↦ erPairTreeSizeProb_nonneg hc0.le hc1.le _
  have h1Tden : 3 / 4 ≤ 1 - T_den := by dsimp [T_den]; linarith
  have h1Aden_low : 3 / 4 ≤ 1 - A_den := by linarith [(abs_le.mp hAden_abs).2]
  have h1Aden_high : |1 - A_den| ≤ 2 := by
    have := abs_le.mp hAden_abs
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1Anum_high : |1 - A_num| ≤ B_num := by
    have hz_le1 : z ^ (s + 1) ≤ 1 := pow_le_one₀ hz0.le hz1.le
    have hinner : |Real.sqrt (Real.pi / 2) / (1 - z) -
        (4 / 3 : ℝ) * Real.lerchPhi z (1 / 2) ((s : ℝ) + 1)| ≤
        Real.sqrt (Real.pi / 2) / (1 - z) + (4 / 3 : ℝ) / (1 - z) := by
      have h1z : 0 < 1 - z := by linarith
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3),
        abs_of_nonneg hL1_nonneg]
      have h43 : (4 / 3 : ℝ) * Real.lerchPhi z (1 / 2) ((s : ℝ) + 1) ≤ (4 / 3 : ℝ) / (1 - z) := by
        calc
          (4 / 3 : ℝ) * Real.lerchPhi z (1 / 2) ((s : ℝ) + 1)
              ≤ (4 / 3 : ℝ) * (1 / (1 - z)) :=
            mul_le_mul_of_nonneg_left hL1_le (by norm_num)
          _ = (4 / 3 : ℝ) / (1 - z) := by ring
      linarith
    have hAnum_abs : |A_num| ≤
        (1 - c) * κ * (Real.sqrt (Real.pi / 2) / (1 - z) + (4 / 3 : ℝ) / (1 - z)) := by
      dsimp [A_num]
      rw [abs_mul, abs_of_pos (by positivity : 0 < (1 - c) * (κ * z ^ (s + 1)))]
      calc
        (1 - c) * (κ * z ^ (s + 1)) *
            |Real.sqrt (Real.pi / 2) / (1 - z) -
              (4 / 3 : ℝ) * Real.lerchPhi z (1 / 2) ((s : ℝ) + 1)|
            ≤ (1 - c) * (κ * 1) *
                (Real.sqrt (Real.pi / 2) / (1 - z) + (4 / 3 : ℝ) / (1 - z)) := by gcongr
        _ = _ := by ring
    have hB_eq : B_num =
        1 + (1 - c) * κ * (Real.sqrt (Real.pi / 2) / (1 - z) + (4 / 3 : ℝ) / (1 - z)) := rfl
    exact (abs_sub _ _).trans (by rw [abs_one, hB_eq]; linarith)
  have hnum_err : |T_num - A_num| ≤ (1 - c) * K₁ * (z ^ (s + 1) / ((s : ℝ) + 1)) := by
    have hrew : T_num - A_num = (1 - c) *
        ((∑' k : ℕ, erPairTreeSizeProb c (s + 1 + k) * treeDSPLMean (s + 1 + k)) -
          κ * z ^ (s + 1) *
            (Real.sqrt (Real.pi / 2) / (1 - z) -
              (4 / 3 : ℝ) * Real.lerchPhi z (1 / 2) ((s : ℝ) + 1))) := by
      dsimp [T_num, A_num]; ring
    rw [hrew, abs_mul, abs_of_pos h1c]
    have h1' := h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity))
    calc
      (1 - c) * _ ≤ (1 - c) * (K₁ * (z ^ (s + 1) / ((s : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h1' h1c.le
      _ = (1 - c) * K₁ * (z ^ (s + 1) / ((s : ℝ) + 1)) := by ring
  have hden_err : |T_den - A_den| ≤ K₂ * (z ^ (s + 1) / ((s : ℝ) + 1)) :=
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity))
  have hexact : cumTreeDSPLMean c s = (1 / (1 - c)) * ((1 - T_num) / (1 - T_den)) := by
    rw [cumTreeDSPLMean_eq_tail_ratio hc0 hc1 hs2]
  have happrox : cumTreeDSPLLerchApprox c s = (1 / (1 - c)) * ((1 - A_num) / (1 - A_den)) := by
    rw [cumTreeDSPLLerchApprox_def]
  rw [hexact, happrox, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 - c))]
  have hfrac_id : (1 - T_num) / (1 - T_den) - (1 - A_num) / (1 - A_den) =
      ((A_num - T_num) * (1 - A_den) + (1 - A_num) * (T_den - A_den)) /
        ((1 - T_den) * (1 - A_den)) := by
    field_simp [(by linarith : 1 - T_den ≠ 0), (by linarith : 1 - A_den ≠ 0)]
    ring
  rw [hfrac_id, abs_div, abs_of_pos (by positivity : 0 < (1 - T_den) * (1 - A_den))]
  have hprod_den : 9 / 16 ≤ (1 - T_den) * (1 - A_den) := by nlinarith
  have htop : |(A_num - T_num) * (1 - A_den) + (1 - A_num) * (T_den - A_den)| ≤
      (2 * ((1 - c) * K₁ + B_num * K₂)) * (z ^ (s + 1) / ((s : ℝ) + 1)) := by
    have hAT : |A_num - T_num| = |T_num - A_num| := abs_sub_comm _ _
    have hpos_r : 0 ≤ z ^ (s + 1) / ((s : ℝ) + 1) := by positivity
    have hpos_B : 0 ≤ B_num := by dsimp [B_num]; positivity
    have hpos_K2 : 0 ≤ K₂ := le_max_right C₂ 0
    have hcomb : (1 - c) * K₁ * (z ^ (s + 1) / ((s : ℝ) + 1)) * 2 +
        B_num * (K₂ * (z ^ (s + 1) / ((s : ℝ) + 1))) ≤
        (2 * ((1 - c) * K₁ + B_num * K₂)) * (z ^ (s + 1) / ((s : ℝ) + 1)) := by
      have hmul : 0 ≤ B_num * K₂ * (z ^ (s + 1) / ((s : ℝ) + 1)) := by positivity
      linarith [show (1 - c) * K₁ * (z ^ (s + 1) / ((s : ℝ) + 1)) * 2 +
          B_num * (K₂ * (z ^ (s + 1) / ((s : ℝ) + 1))) =
        2 * (1 - c) * K₁ * (z ^ (s + 1) / ((s : ℝ) + 1)) +
          B_num * K₂ * (z ^ (s + 1) / ((s : ℝ) + 1)) by ring,
        show (2 * ((1 - c) * K₁ + B_num * K₂)) * (z ^ (s + 1) / ((s : ℝ) + 1)) =
        2 * (1 - c) * K₁ * (z ^ (s + 1) / ((s : ℝ) + 1)) +
          2 * (B_num * K₂ * (z ^ (s + 1) / ((s : ℝ) + 1))) by ring]
    calc
      |(A_num - T_num) * (1 - A_den) + (1 - A_num) * (T_den - A_den)|
          ≤ |A_num - T_num| * |1 - A_den| + |1 - A_num| * |T_den - A_den| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ ((1 - c) * K₁ * (z ^ (s + 1) / ((s : ℝ) + 1))) * 2 +
            B_num * (K₂ * (z ^ (s + 1) / ((s : ℝ) + 1))) := by
        rw [hAT]
        exact add_le_add
          (mul_le_mul hnum_err h1Aden_high (abs_nonneg _) (by positivity))
          (mul_le_mul h1Anum_high hden_err (abs_nonneg _) (by positivity))
      _ ≤ (2 * ((1 - c) * K₁ + B_num * K₂)) * (z ^ (s + 1) / ((s : ℝ) + 1)) := hcomb
  have hfrac_le :
      |(A_num - T_num) * (1 - A_den) + (1 - A_num) * (T_den - A_den)| /
          ((1 - T_den) * (1 - A_den)) ≤
        (2 * (2 * ((1 - c) * K₁ + B_num * K₂))) * (z ^ (s + 1) / ((s : ℝ) + 1)) := by
    calc
      |(A_num - T_num) * (1 - A_den) + (1 - A_num) * (T_den - A_den)| /
          ((1 - T_den) * (1 - A_den))
          ≤ ((2 * ((1 - c) * K₁ + B_num * K₂)) * (z ^ (s + 1) / ((s : ℝ) + 1))) / (9 / 16) :=
        div_le_div₀ (by positivity) htop (by norm_num) hprod_den
      _ ≤ (2 * (2 * ((1 - c) * K₁ + B_num * K₂))) * (z ^ (s + 1) / ((s : ℝ) + 1)) := by
        have hnonneg : 0 ≤ (2 * ((1 - c) * K₁ + B_num * K₂)) * (z ^ (s + 1) / ((s : ℝ) + 1)) := by
          have : 0 ≤ K₁ := le_max_right C₁ 0
          have : 0 ≤ K₂ := le_max_right C₂ 0
          have : 0 ≤ B_num := by dsimp [B_num]; positivity
          positivity
        linarith
  have hC_eq : C_tot = (1 / (1 - c)) * (4 * ((1 - c) * K₁ + B_num * K₂)) := rfl
  calc
    1 / (1 - c) *
        (|(A_num - T_num) * (1 - A_den) + (1 - A_num) * (T_den - A_den)| /
          ((1 - T_den) * (1 - A_den)))
        ≤ 1 / (1 - c) *
            ((2 * (2 * ((1 - c) * K₁ + B_num * K₂))) * (z ^ (s + 1) / ((s : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hfrac_le (by positivity)
    _ = C_tot * (z ^ (s + 1) / ((s : ℝ) + 1)) := by rw [hC_eq]; ring

/-- Convergence of the Lerch transcendent approximation `cumTreeDSPLLerchApprox c s` to
$\mathbb{E}[L \mid L < \infty] = \frac{1}{1 - c}$ as $s \to \infty$ for $0 < c < 1$. -/
theorem tendsto_cumTreeDSPLLerchApprox_atTop {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun s : ℕ ↦ cumTreeDSPLLerchApprox c s) atTop (nhds (erGeomMeanDist c)) := by
  let z : ℝ := c * Real.exp (1 - c)
  have hz0 : 0 < z := (mul_exp_one_sub_pos_and_lt_one hc0 hc1).1
  have hz1 : z < 1 := (mul_exp_one_sub_pos_and_lt_one hc0 hc1).2
  obtain ⟨C, hC⟩ := cumTreeDSPLMean_lerchApprox_error hc0 hc1
  have hmean := tendsto_cumTreeDSPLMean_atTop hc0 hc1
  have hz_tendsto : Tendsto (fun s : ℕ ↦ z ^ (s + 1) / ((s : ℝ) + 1)) atTop (nhds 0) := by
    have hp : Tendsto (fun s : ℕ ↦ z ^ (s + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1).comp (tendsto_add_atTop_nat 1)
    have hinv : Tendsto (fun s : ℕ ↦ ((s : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using hp.mul hinv
  have herr_tendsto : Tendsto (fun s : ℕ ↦ cumTreeDSPLLerchApprox c s - cumTreeDSPLMean c s)
      atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hz_tendsto.const_mul (max C 0))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hC] with s hs
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  simpa using hmean.add herr_tendsto

end Papers.arxiv_2310_01591
