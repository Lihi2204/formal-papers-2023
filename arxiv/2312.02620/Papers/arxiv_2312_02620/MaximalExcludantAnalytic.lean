module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Runqiao Li, "On the combinatorics of r-chain minimal and maximal excludants",
   arXiv:2312.02620, https://arxiv.org/abs/2312.02620v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114187. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02620.BivariateMaexSeries

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Complex-Analytic Proof of the $r$-Chain Maximal Excludant Identity via $\mathbb{P}_r^+(z, q)$

Differential evaluation of the bivariate generating series $\mathbb{P}_r^+(z, q)$ at $z = 1$ and
structurally independent complex-analytic proof on the open unit disk $\lVert q \rVert < 1$ of the
$r$-chain maximal excludant generating-function identity in Section 4 of
`main.tex` (`arXiv:2312.02620`, *On the combinatorics of $r$-chain
minimal and maximal excludants*, Bhoria--Eyyunni--Li), building on `LargestPartSeries` and
`BivariateMaexSeries` without invoking the combinatorial bijection $\Delta$.

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Differential evaluation of $\mathbb{P}_r^+(z, q)$ at $z = 1$ and analytic proof of the $r$-chain
  maximal excludant identity:
  `tsum_unboundedGapPartitions_maexChain_sub_omegaCapWeight_eq_deriv`,
  `deriv_bivariateMaexPlusSeries_one`,
  `tsum_unboundedGapPartitions_maexChain_sub_omegaCapWeight`,
  `tsum_sum_largestPart_sub_maexChain_add_omegaCapWeight_analytic`,
  `tsum_natCast_sum_largestPart_sub_maexChain_add_omegaCapWeight_analytic`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`), Section 4, analytic proof of
  Theorem :
  `tsum_unboundedGapPartitions_maexChain_sub_omegaCapWeight_eq_deriv`,
  `deriv_bivariateMaexPlusSeries_one`, `tsum_unboundedGapPartitions_maexChain_sub_omegaCapWeight`,
  `tsum_sum_largestPart_sub_maexChain_add_omegaCapWeight_analytic`,
  `tsum_natCast_sum_largestPart_sub_maexChain_add_omegaCapWeight_analytic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Filter Nat.Partition
open scoped BigOperators Topology

/-! ### Differential Evaluation of $\mathbb{P}_r^+(z, q)$ and Analytic Main Theorem -/

private lemma norm_pow_lt_one_pos {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma summable_norm_pow_succ_div_one_sub_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ‖q ^ (m + 1) / (1 - q ^ (m + 1))‖ := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ / (1 - ‖q‖)))
  have hqm_le : ‖q ^ (m + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow, pow_succ']
    exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
  have hden : 1 - ‖q‖ ≤ ‖1 - q ^ (m + 1)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (q ^ (m + 1))
    rw [norm_one] at this; linarith
  rw [norm_div, norm_pow, pow_succ', div_eq_mul_inv]
  calc ‖q‖ * ‖q‖ ^ m * ‖1 - q ^ (m + 1)‖⁻¹
      ≤ ‖q‖ * ‖q‖ ^ m * (1 - ‖q‖)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ h1q hden) (by positivity)
    _ = (‖q‖ / (1 - ‖q‖)) * ‖q‖ ^ m := by rw [div_eq_mul_inv]; ring

/-- Differential relation expressing the generating series over $\mathcal{P}_r^+(n)$ of
$\mathrm{maex}(\lambda; r) - \Omega_r(\lambda)$ via $\mathbb{P}_r^+(z, q)$ at $z = 1$. -/
theorem tsum_unboundedGapPartitions_maexChain_sub_omegaCapWeight_eq_deriv {q : ℂ} (hq : ‖q‖ < 1)
    (r : ℕ) :
    (∑' n : ℕ,
      (∑ p ∈ unboundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) *
        q ^ n) =
      deriv (fun z ↦ bivariateMaexPlusSeries r z q) 1 -
        (r : ℂ) * bivariateMaexPlusSeries r 1 q := by
  obtain ⟨hhd, hs_maex⟩ := hasDerivAt_and_summable_tsum_partition_pow_one hq
    (fun n ↦ unboundedGapPartitions n r) (fun p ↦ maexChain p r)
    (fun _ p _ ↦ (maexChain_le_largestPart p r).trans (largestPart_le p))
  have hs_card : Summable fun n : ℕ ↦ ((unboundedGapPartitions n r).card : ℂ) * q ^ n :=
    (summable_norm_card_finset_partition_mul_pow hq (fun n ↦ unboundedGapPartitions n r)).of_norm
  have heq_f : (fun z ↦ bivariateMaexPlusSeries r z q) =
      fun z ↦ ∑' n : ℕ, (∑ p ∈ unboundedGapPartitions n r, z ^ maexChain p r) * q ^ n :=
    funext fun z ↦ bivariateMaexPlusSeries_eq_tsum_unboundedGapPartitions r z q
  have hb1 : bivariateMaexPlusSeries r 1 q =
      ∑' n : ℕ, ((unboundedGapPartitions n r).card : ℂ) * q ^ n := by
    rw [bivariateMaexPlusSeries_eq_tsum_unboundedGapPartitions]
    refine tsum_congr fun n ↦ ?_
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hterm : ∀ n : ℕ,
      (∑ p ∈ unboundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) *
        q ^ n =
        (∑ p ∈ unboundedGapPartitions n r, (maexChain p r : ℂ)) * q ^ n -
          (r : ℂ) * (((unboundedGapPartitions n r).card : ℂ) * q ^ n) := fun n ↦ by
    have hsum : (∑ p ∈ unboundedGapPartitions n r,
        ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) =
        (∑ p ∈ unboundedGapPartitions n r, (maexChain p r : ℂ)) -
          (r : ℂ) * ((unboundedGapPartitions n r).card : ℂ) := by
      rw [Finset.sum_sub_distrib]; congr 1
      calc (∑ p ∈ unboundedGapPartitions n r, (omegaCapWeight r p : ℂ))
          = ∑ _p ∈ unboundedGapPartitions n r, (r : ℂ) := Finset.sum_congr rfl fun p hp ↦ by
              rw [omegaCapWeight_of_mem_unboundedGapPartitions hp]
        _ = (r : ℂ) * ((unboundedGapPartitions n r).card : ℂ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]; ring
  rw [tsum_congr hterm, hs_maex.tsum_sub (hs_card.mul_left (r : ℂ)), tsum_mul_left, heq_f,
    hhd.deriv, hb1]

private lemma hasDerivAt_tsum_maexPlusInner_one {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (_hr : 0 < r) :
    HasDerivAt (fun z : ℂ ↦ ∑' n : ℕ,
        q ^ ((r + 1) * (n + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (z * q ^ (n + 1)) q))
      (∑' n : ℕ,
        (q ^ ((r + 1) * (n + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (q ^ (n + 1)) q)) *
          ∑' k : ℕ, (q ^ (n + 1) * q ^ k) / (1 - q ^ (n + 1) * q ^ k)) 1 := by
  let δ : ℝ := (1 - ‖q‖) / 2
  let r₀ : ℝ := (1 + ‖q‖) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hr₀ : r₀ < 1 := by dsimp only [r₀]; linarith
  have hqr : ‖q ^ (r + 1)‖ < 1 := norm_pow_lt_one_pos hq (Nat.succ_pos r)
  let U := Metric.ball (1 : ℂ) δ
  have h1U : (1 : ℂ) ∈ U := Metric.mem_ball_self hδ
  let c : ℕ → ℂ := fun n ↦
    q ^ ((r + 1) * (n + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n /
      TauCeti.qPochhammer q q n
  let G : ℕ → ℂ → ℂ := fun n z ↦ c n * (1 / TauCeti.qPochhammerInf (z * q ^ (n + 1)) q)
  have hG_eq : ∀ (n : ℕ) (z : ℂ), G n z =
      q ^ ((r + 1) * (n + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (z * q ^ (n + 1)) q) :=
    fun n z ↦ by dsimp only [G, c]; ring
  let M₁ : ℝ := Real.exp (((r₀ * (1 - r₀)⁻¹ / 2 + 1) * r₀) / (1 - ‖q‖))
  let M₂ : ℝ := Real.exp (((‖q‖ * (1 - ‖q‖)⁻¹ / 2 + 1) * ‖q‖) / (1 - ‖q‖))
  let M₃ : ℝ := Real.exp (‖q ^ (r + 1)‖ / (1 - ‖q ^ (r + 1)‖))
  let K : ℝ := ‖q ^ (r + 1)‖ * M₃ * M₂ * M₁
  have hu_sum : Summable fun n : ℕ ↦ K * ‖q ^ (r + 1)‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg _) hqr).mul_left K
  have hG_diff : ∀ n : ℕ, DifferentiableOn ℂ (G n) U := fun n ↦ by
    have hqn : ‖q ^ (n + 1)‖ < 1 := norm_pow_lt_one_pos hq (Nat.succ_pos n)
    have hqn_le : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow, pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
    have hsub : U ⊆ Metric.ball (1 : ℂ) ((1 - ‖q ^ (n + 1)‖) / 2) :=
      Metric.ball_subset_ball (by dsimp only [δ]; linarith)
    exact ((differentiableOn_and_hasDerivAt_inv_qPochhammerInf_mul hq hqn).1.mono hsub).const_mul
      (c n)
  have hG_le : ∀ (n : ℕ) (z : ℂ), z ∈ U → ‖G n z‖ ≤ K * ‖q ^ (r + 1)‖ ^ n := fun n z hz ↦ by
    have hzq : ‖z * q‖ ≤ r₀ := norm_mul_le_half_add_one_of_mem_ball hq hz
    have hzqn : ‖z * q ^ (n + 1)‖ ≤ r₀ := by
      rw [pow_succ', ← mul_assoc, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans hzq
    have hc_le : ‖c n‖ ≤ ‖q ^ (r + 1)‖ * M₃ * M₂ * ‖q ^ (r + 1)‖ ^ n := by
      have hrewrite : c n = (q ^ (r + 1)) ^ (n + 1) *
          TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n *
          (1 / TauCeti.qPochhammer q q n) := by
        dsimp only [c]; rw [← pow_mul]; ring
      rw [hrewrite, norm_mul, norm_mul, norm_pow, pow_succ']
      have hp1 := QCalculus.norm_qPochhammer_le_exp (q ^ (r + 1)) hqr n
      have hp2 := norm_inv_qPochhammer_le hq n
      calc ‖q ^ (r + 1)‖ * ‖q ^ (r + 1)‖ ^ n *
            ‖TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n‖ *
            ‖1 / TauCeti.qPochhammer q q n‖
          ≤ ‖q ^ (r + 1)‖ * ‖q ^ (r + 1)‖ ^ n * M₃ * M₂ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) hp2
              (norm_nonneg _) (by positivity)
        _ = ‖q ^ (r + 1)‖ * M₃ * M₂ * ‖q ^ (r + 1)‖ ^ n := by ring
    dsimp only [G]; rw [norm_mul]
    calc ‖c n‖ * ‖1 / TauCeti.qPochhammerInf (z * q ^ (n + 1)) q‖
        ≤ (‖q ^ (r + 1)‖ * M₃ * M₂ * ‖q ^ (r + 1)‖ ^ n) * M₁ :=
          mul_le_mul hc_le (norm_inv_qPochhammerInf_le hq hr₀ hzqn) (norm_nonneg _) (by positivity)
      _ = K * ‖q ^ (r + 1)‖ ^ n := by dsimp only [K]; ring
  have hdiff : DifferentiableAt ℂ (fun z ↦ ∑' n : ℕ, G n z) 1 :=
    (Complex.differentiableOn_tsum_of_summable_norm hu_sum hG_diff Metric.isOpen_ball
      hG_le).differentiableAt (Metric.isOpen_ball.mem_nhds h1U)
  have hd_sum := Complex.hasSum_deriv_of_summable_norm hu_sum hG_diff Metric.isOpen_ball hG_le h1U
  have hd_eq : deriv (fun z ↦ ∑' n : ℕ, G n z) 1 =
      ∑' n : ℕ,
        (q ^ ((r + 1) * (n + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (q ^ (n + 1)) q)) *
          ∑' k : ℕ, (q ^ (n + 1) * q ^ k) / (1 - q ^ (n + 1) * q ^ k) := by
    rw [← hd_sum.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hqn : ‖q ^ (n + 1)‖ < 1 := norm_pow_lt_one_pos hq (Nat.succ_pos n)
    have hhd_n := (hasDerivAt_inv_qPochhammerInf_mul hq hqn).const_mul (c n)
    change deriv (G n) 1 = _
    rw [hhd_n.deriv]; dsimp only [c]; ring
  have hmain : HasDerivAt (fun z ↦ ∑' n : ℕ, G n z) _ 1 := hd_eq ▸ hdiff.hasDerivAt
  exact hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
    tsum_congr fun n ↦ (hG_eq n z).symm)

/-- Product-rule formula for $\left.\frac{\partial}{\partial z} \mathbb{P}_r^+(z, q)\right|_{z = 1}$
for $0 < r$ and $\lVert q \rVert < 1$. -/
theorem deriv_bivariateMaexPlusSeries_one {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    deriv (fun z ↦ bivariateMaexPlusSeries r z q) 1 =
      (r : ℂ) * bivariateMaexPlusSeries r 1 q +
        deriv (fun z ↦ ∑' n : ℕ,
          q ^ ((r + 1) * (n + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (z * q ^ (n + 1)) q)) 1 := by
  let Inner : ℂ → ℂ := fun z ↦ ∑' n : ℕ,
    q ^ ((r + 1) * (n + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (z * q ^ (n + 1)) q)
  have hInner_diff : DifferentiableAt ℂ Inner 1 :=
    (hasDerivAt_tsum_maexPlusInner_one hq hr).differentiableAt
  have hball : Metric.ball (1 : ℂ) ((1 - ‖q‖) / 2) ∈ nhds (1 : ℂ) :=
    Metric.ball_mem_nhds 1 (by linarith)
  have hev : (fun z ↦ bivariateMaexPlusSeries r z q) =ᶠ[nhds 1]
      fun z ↦ z ^ r * Inner z := by
    filter_upwards [hball] with z hz
    have hzq : ‖z * q‖ < 1 :=
      lt_of_le_of_lt (norm_mul_le_half_add_one_of_mem_ball hq hz) (by linarith)
    exact bivariateMaexPlusSeries_eq hq hzq hr
  have hprod := (hasDerivAt_pow r (1 : ℂ)).mul hInner_diff.hasDerivAt
  have hb1 : bivariateMaexPlusSeries r 1 q = Inner 1 := by
    dsimp only [Inner]
    simpa only [one_mul, one_pow] using
      bivariateMaexPlusSeries_eq (z := 1) hq (by simpa only [one_mul] using hq) hr
  rw [hev.deriv_eq, show (fun z : ℂ ↦ z ^ r * Inner z) = (fun x ↦ x ^ r) * Inner from rfl,
    hprod.deriv, hb1]
  simp only [one_pow, mul_one, one_mul]; dsimp only [Inner]

/-- Closed Lambert-$q$-series evaluation of the generating function over $\mathcal{P}_r^+(n)$ of
$\mathrm{maex}(\lambda; r) - \Omega_r(\lambda)$ for $0 < r$ and $\lVert q \rVert < 1$. -/
theorem tsum_unboundedGapPartitions_maexChain_sub_omegaCapWeight {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ}
    (hr : 0 < r) :
    (∑' n : ℕ,
      (∑ p ∈ unboundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) *
        q ^ n) =
      (1 / TauCeti.qPochhammerInf q q) *
        ∑' m : ℕ, (q ^ (m + 1) / (1 - q ^ (m + 1))) *
          (1 - TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (m + 1)) := by
  rw [tsum_unboundedGapPartitions_maexChain_sub_omegaCapWeight_eq_deriv hq r,
    deriv_bivariateMaexPlusSeries_one hq hr, add_sub_cancel_left,
    (hasDerivAt_tsum_maexPlusInner_one hq hr).deriv]
  let a : ℕ → ℂ := fun n ↦
    (q ^ (r + 1)) ^ (n + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n
  let b : ℕ → ℂ := fun m ↦ q ^ (m + 1) / (1 - q ^ (m + 1))
  let H : ℕ × ℕ → ℂ := fun nm ↦ if nm.1 ≤ nm.2 then a nm.1 * b nm.2 else 0
  have ha_norm : Summable fun n : ℕ ↦ ‖a n‖ :=
    summable_norm_pow_succ_mul_qPochhammer (norm_pow_lt_one_pos hq (Nat.succ_pos r))
  have hb_norm : Summable fun m : ℕ ↦ ‖b m‖ := summable_norm_pow_succ_div_one_sub_pow hq
  have hH_norm : Summable fun nm : ℕ × ℕ ↦ ‖H nm‖ := by
    have hprod_norm : Summable fun nm : ℕ × ℕ ↦ ‖a nm.1‖ * ‖b nm.2‖ := by
      rw [summable_prod_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)]
      refine ⟨fun n ↦ hb_norm.mul_left ‖a n‖, ?_⟩
      simp_rw [tsum_mul_left]
      exact ha_norm.mul_right _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun nm ↦ ?_) hprod_norm
    dsimp only [H]; split_ifs
    · rw [norm_mul]
    · rw [norm_zero]; positivity
  have hH_sum := hH_norm.of_norm
  have hrow : ∀ n : ℕ,
      (q ^ ((r + 1) * (n + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (q ^ (n + 1)) q)) *
        (∑' k : ℕ, (q ^ (n + 1) * q ^ k) / (1 - q ^ (n + 1) * q ^ k)) =
      (1 / TauCeti.qPochhammerInf q q) * ∑' m : ℕ, H (n, m) := fun n ↦ by
    have hpoch : TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (q ^ (n + 1)) q =
        TauCeti.qPochhammerInf q q := by
      have := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n
      rwa [← pow_succ' q n, eq_comm] at this
    have hshift : (∑' m : ℕ, H (n, m)) =
        a n * ∑' k : ℕ, (q ^ (n + 1) * q ^ k) / (1 - q ^ (n + 1) * q ^ k) := by
      have hinj : Function.Injective (fun k : ℕ ↦ n + k) := add_right_injective n
      have hsup : ∀ m ∉ Set.range (fun k : ℕ ↦ n + k), H (n, m) = 0 := fun m hm ↦ by
        have hlt : ¬ n ≤ m := fun hle ↦ hm ⟨m - n, Nat.add_sub_of_le hle⟩
        dsimp only [H]; exact ite_eq_right hlt
      rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr hsup), ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp only [Function.comp_apply, H, b]
      rw [ite_eq_left (Nat.le_add_right n k),
        show q ^ (n + k + 1) = q ^ (n + 1) * q ^ k by rw [← pow_add]; congr 1; omega]
    rw [hpoch, hshift]; dsimp only [a]; rw [← pow_mul]; ring
  have hcol : ∀ m : ℕ, (∑' n : ℕ, H (n, m)) =
      (q ^ (m + 1) / (1 - q ^ (m + 1))) *
        (1 - TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (m + 1)) := fun m ↦ by
    rw [tsum_eq_sum (s := Finset.range (m + 1)) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      dsimp only [H]; exact ite_eq_right (by omega)]
    calc (∑ n ∈ Finset.range (m + 1), H (n, m))
        = (∑ n ∈ Finset.range (m + 1), a n) * b m := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [Finset.mem_range] at hn; dsimp only [H]; exact ite_eq_left (by omega)
      _ = (q ^ (m + 1) / (1 - q ^ (m + 1))) *
            (1 - TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (m + 1)) := by
            dsimp only [a, b]
            rw [sum_range_pow_succ_mul_qPochhammer (q ^ (r + 1)) (m + 1), mul_comm]
  rw [tsum_congr hrow, tsum_mul_left]
  congr 1
  rw [← Summable.tsum_comm' (f := fun n m ↦ H (n, m)) hH_sum
      (fun n ↦ (hH_norm.prod_factor n).of_norm)
      (fun m ↦ (hH_norm.prod_symm.prod_factor m).of_norm),
    tsum_congr hcol]

/-- Complex-analytic proof of the $r$-chain maximal excludant identity (`0 < r`, `‖q‖ < 1`) via
logarithmic differentiation and $\mathbb{P}_r^+(z, q)$, structurally independent of $\Delta$. -/
theorem tsum_sum_largestPart_sub_maexChain_add_omegaCapWeight_analytic {q : ℂ} (hq : ‖q‖ < 1)
    {r : ℕ} (hr : 0 < r) :
    (∑' n : ℕ,
      (∑ p : n.Partition,
        ((p.largestPart : ℂ) - (maexChain p r : ℂ) + (omegaCapWeight r p : ℂ))) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q +
        (1 / TauCeti.qPochhammerInf q q) *
          ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
            (1 - q ^ (k + 1)) := by
  have hs_L : Summable fun n : ℕ ↦ (sigmaLargestPart n : ℂ) * q ^ n := by
    refine (hasDerivAt_and_summable_tsum_partition_pow_one hq (fun _ ↦ Finset.univ)
      (fun p ↦ p.largestPart) (fun _ p _ ↦ largestPart_le p)).2.congr fun n ↦ ?_
    rw [sigmaLargestPart_def, Nat.cast_sum]
  have hs_bg : Summable fun n : ℕ ↦
      (∑ p ∈ boundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) * q ^ n :=
    (summable_card_countRestricted_mul_pow hq (r + 1)).neg.congr fun n ↦ by
      have hsum : (∑ p ∈ boundedGapPartitions n r,
          ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) =
          -((boundedGapPartitions n r).card : ℂ) := by
        calc (∑ p ∈ boundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ)))
            = ∑ _p ∈ boundedGapPartitions n r, (-1 : ℂ) := Finset.sum_congr rfl fun p hp ↦ by
                rw [(mem_boundedGapPartitions_iff_maexChain_eq_zero hr).mp hp,
                  omegaCapWeight_of_mem_boundedGapPartitions hp]; norm_num
          _ = -((boundedGapPartitions n r).card : ℂ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum, card_boundedGapPartitions_eq_card_countRestricted, neg_mul]
  have hs_ub : Summable fun n : ℕ ↦
      (∑ p ∈ unboundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) *
        q ^ n := by
    have hs_m := (hasDerivAt_and_summable_tsum_partition_pow_one hq
      (fun n ↦ unboundedGapPartitions n r) (fun p ↦ maexChain p r)
      (fun _ p _ ↦ (maexChain_le_largestPart p r).trans (largestPart_le p))).2
    have hs_c : Summable fun n : ℕ ↦ ((unboundedGapPartitions n r).card : ℂ) * q ^ n :=
      (summable_norm_card_finset_partition_mul_pow hq (fun n ↦ unboundedGapPartitions n r)).of_norm
    refine (hs_m.sub (hs_c.mul_left (r : ℂ))).congr fun n ↦ ?_
    have hsum : (∑ p ∈ unboundedGapPartitions n r,
        ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) =
        (∑ p ∈ unboundedGapPartitions n r, (maexChain p r : ℂ)) -
          (r : ℂ) * ((unboundedGapPartitions n r).card : ℂ) := by
      rw [Finset.sum_sub_distrib]; congr 1
      calc (∑ p ∈ unboundedGapPartitions n r, (omegaCapWeight r p : ℂ))
          = ∑ _p ∈ unboundedGapPartitions n r, (r : ℂ) := Finset.sum_congr rfl fun p hp ↦ by
              rw [omegaCapWeight_of_mem_unboundedGapPartitions hp]
        _ = (r : ℂ) * ((unboundedGapPartitions n r).card : ℂ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]; ring
  have hterm : ∀ n : ℕ,
      (∑ p : n.Partition,
        ((p.largestPart : ℂ) - (maexChain p r : ℂ) + (omegaCapWeight r p : ℂ))) * q ^ n =
      (sigmaLargestPart n : ℂ) * q ^ n -
        ((∑ p ∈ boundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) *
            q ^ n +
          (∑ p ∈ unboundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) *
            q ^ n) := fun n ↦ by
    have hunion := boundedGapPartitions_union_unboundedGapPartitions n r
    have hdisj := disjoint_boundedGapPartitions_unboundedGapPartitions n r
    have hsplit : (∑ p : n.Partition, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) =
        (∑ p ∈ boundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) +
          (∑ p ∈ unboundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hlhs : (∑ p : n.Partition,
        ((p.largestPart : ℂ) - (maexChain p r : ℂ) + (omegaCapWeight r p : ℂ))) =
        (sigmaLargestPart n : ℂ) -
          (∑ p : n.Partition, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) := by
      rw [sigmaLargestPart_def, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hsplit]; ring
  rw [tsum_congr hterm, hs_L.tsum_sub (hs_bg.add hs_ub), hs_bg.tsum_add hs_ub,
    tsum_sigmaLargestPart_mul_pow hq, tsum_boundedGapPartitions_maexChain_sub_omegaCapWeight hq hr,
    tsum_unboundedGapPartitions_maexChain_sub_omegaCapWeight hq hr]
  have hqr : ‖q ^ (r + 1)‖ < 1 := norm_pow_lt_one_pos hq (Nat.succ_pos r)
  have hm1 : Summable fun m : ℕ ↦ q ^ (m + 1) / (1 - q ^ (m + 1)) :=
    (summable_norm_pow_succ_div_one_sub_pow hq).of_norm
  have hm2 : Summable fun m : ℕ ↦
      q ^ (m + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (m + 1) /
        (1 - q ^ (m + 1)) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_norm_pow_succ_div_one_sub_pow hq).mul_right
        (Real.exp (‖q ^ (r + 1)‖ / (1 - ‖q ^ (r + 1)‖))))
    rw [show q ^ (m + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (m + 1) /
        (1 - q ^ (m + 1)) = (q ^ (m + 1) / (1 - q ^ (m + 1))) *
          TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (m + 1) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (QCalculus.norm_qPochhammer_le_exp (q ^ (r + 1)) hqr (m + 1)) (norm_nonneg _)
  have hm_split : (∑' m : ℕ, (q ^ (m + 1) / (1 - q ^ (m + 1))) *
      (1 - TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (m + 1))) =
      (∑' m : ℕ, q ^ (m + 1) / (1 - q ^ (m + 1))) -
        ∑' m : ℕ, q ^ (m + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (m + 1) /
          (1 - q ^ (m + 1)) := by
    rw [show (fun m : ℕ ↦ (q ^ (m + 1) / (1 - q ^ (m + 1))) *
        (1 - TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (m + 1))) =
        fun m : ℕ ↦ q ^ (m + 1) / (1 - q ^ (m + 1)) -
          q ^ (m + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (m + 1) /
            (1 - q ^ (m + 1)) from funext fun _ ↦ by ring,
      hm1.tsum_sub hm2]
  rw [hm_split]; ring

/-- Natural-number cast corollary of
`tsum_sum_largestPart_sub_maexChain_add_omegaCapWeight_analytic` for $0 < r$ and
$\lVert q \rVert < 1$. -/
theorem tsum_natCast_sum_largestPart_sub_maexChain_add_omegaCapWeight_analytic {q : ℂ}
    (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    (∑' n : ℕ,
      (∑ p : n.Partition, ((p.largestPart - maexChain p r + omegaCapWeight r p : ℕ) : ℂ)) *
        q ^ n) =
      TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q +
        (1 / TauCeti.qPochhammerInf q q) *
          ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
            (1 - q ^ (k + 1)) := by
  rw [← tsum_sum_largestPart_sub_maexChain_add_omegaCapWeight_analytic hq hr]
  refine tsum_congr fun n ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_sub (maexChain_le_largestPart p r)]

end Papers.arxiv_2312_02620
