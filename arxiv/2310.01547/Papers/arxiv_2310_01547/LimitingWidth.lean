module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.Defs
public import Papers.arxiv_2310_01547.PayoffRecovery
public import PaperLib.Statistics.Sequential.WaldIdentity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# First-Order Limiting Widths, Background Facts, and PrPl-EB Limits (arXiv:2310.01547)

Formalizes the first-order asymptotic width calculations from Shekhar and Ramdas (2023,
arXiv:2310.01547v2) together with the background probability results and PrPl-EB limiting
behavior:
- First-order limiting widths of the Hoeffding, Bernstein, and Maurer–Pontil empirical Bernstein
  (MP-EB) confidence intervals, including almost-sure convergence of `empVarianceUnbiased` to the
  true variance via the strong law of large numbers.
- First Borel–Cantelli lemma and Wald's identity for i.i.d. stopped partial sums.
- Almost-sure convergence of `predVar` to the true variance, repaired limiting computations for
  `prplBet` and `prplBetTrunc` (`lim_{n → ∞} 4 ∑ ψ_E(λ_{t,n}) (X_t - μ̂_t)^2 = log(2/α)`), and a
  standard-Lean-axioms counterexample refuting the paper's `√(log(2/α))` statement on symmetric
  `Bernoulli(1/2)`.
- Finite-sample validity and first-order limiting width of the truncated PrPl-EB confidence
  interval (`prplCI`), as well as the untruncated limiting width for positive variance.

## Source correspondence

* `eq:first-order`, `eq:hoeffding-ci`, `eq:bernstein-ci`, `eq:emp-bern-ci-maurer`:
  `firstOrderWidth_hoeffdingWidth`, `firstOrderWidth_hoeffdingCI`,
  `firstOrderWidth_bernsteinWidth`, `firstOrderWidth_bernsteinCI`,
  `empVarianceUnbiased_tendsto_variance_ae`, `firstOrderWidth_mpebWidth`,
  `firstOrderWidth_mpebCI`.
* `fact:borel-cantelli`: `borel_cantelli_first`, `limsup_eq_iInter_iUnion`.
* `fact:walds-equation`: `walds_equation`.
* `fact:limiting-computations`: `predVar_tendsto_variance_ae`, `prplBet_sum_tendsto_ae`,
  `prplBetTrunc_sum_tendsto_ae`, `psiE_prplBet_sum_tendsto_ae`,
  `psiE_prplBetTrunc_sum_tendsto_ae`, `four_mul_psiE_prplBet_weighted_sum_tendsto_ae`,
  `four_mul_psiE_prplBetTrunc_weighted_sum_tendsto_ae`.
* `fact:eb-ci`: `isConfidenceInterval_prplCI_trunc`, `firstOrderWidth_prplWidth_trunc`,
  `firstOrderWidth_prplCI_trunc`, `firstOrderWidth_prplWidth`, `firstOrderWidth_prplCI`.

## Formalization notes

* `fact:limiting-computations` (`newMain.tex:687`, `795`, `797`, `819`, `1853`, `1855`, `1872`):
  states `4 ∑_{t=1}^n ψ_E(λ_{t,n}) (X_t - μ̂_{t-1})^2 → √(log(2/α))` a.s., which is false for
  `α ≠ 2 / e`; refuted on symmetric `Bernoulli(1/2)` at `α = 1/2` by
  `not_fact_limiting_computations_sqrt` and `not_fact_limiting_computations_sqrt_trunc`, and
  repaired to `log(2/α)`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset ProbabilityTheory

namespace Papers.arxiv_2310_01547

/-! ### 1. Asymptotic and calculus helpers -/

lemma firstOrderWidth_of_tendsto {Ω : Type*} {w : ℕ → Ω → ℝ} {ω : Ω} {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ Real.sqrt n * w n ω) atTop (𝓝 L)) :
    firstOrderWidth w ω = (L : EReal) :=
  firstOrderWidth_def w ω ▸ (EReal.tendsto_coe.mpr hL).limsup_eq

lemma firstOrderWidth_le_of_eventually_le {Ω : Type*} {w : ℕ → Ω → ℝ} {ω : Ω}
    {f : ℕ → ℝ} {L : ℝ} (hle : ∀ᶠ n : ℕ in atTop, Real.sqrt n * w n ω ≤ f n)
    (hf : Tendsto f atTop (𝓝 L)) : firstOrderWidth w ω ≤ (L : EReal) := by
  rw [firstOrderWidth_def]
  refine (Filter.limsup_le_limsup ?_).trans_eq (EReal.tendsto_coe.mpr hf).limsup_eq
  filter_upwards [hle] with n hn
  exact EReal.coe_le_coe_iff.mpr hn

private lemma weighted_cesaro_tendsto_zero {d ε : ℕ → ℝ} {s2 : ℝ} (hd_nn : ∀ t, 0 ≤ d t)
    (hd : Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range n, d t) / n) atTop (𝓝 s2))
    (hs2 : 0 ≤ s2) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range n, d t * ε t) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hε ⊢
  intro δ hδ
  have hδ2 : 0 < δ / (2 * (s2 + 1)) := by positivity
  obtain ⟨N, hN⟩ := hε (δ / (2 * (s2 + 1))) hδ2
  let M : ℝ := ∑ t ∈ Finset.range N, |d t * ε t|
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 * M / δ)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hd 1 zero_lt_one
  refine ⟨max N (max K₁ (max K₂ 1)), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnK₁ : K₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnK₂ : K₂ ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn1 : 1 ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos]
  have hbound : |∑ t ∈ Finset.range n, d t * ε t| ≤
      M + (∑ t ∈ Finset.range n, d t) * (δ / (2 * (s2 + 1))) := by
    calc |∑ t ∈ Finset.range n, d t * ε t|
        ≤ ∑ t ∈ Finset.range n, |d t * ε t| := Finset.abs_sum_le_sum_abs _ _
      _ = M + ∑ t ∈ Finset.Ico N n, |d t * ε t| := (Finset.sum_range_add_sum_Ico _ hnN).symm
      _ ≤ M + ∑ t ∈ Finset.Ico N n, d t * (δ / (2 * (s2 + 1))) := by
          gcongr with t ht
          rw [abs_mul, abs_of_nonneg (hd_nn t)]
          refine mul_le_mul_of_nonneg_left ?_ (hd_nn t)
          simpa [Real.dist_eq] using (hN t (Finset.mem_Ico.mp ht).1).le
      _ ≤ M + (∑ t ∈ Finset.range n, d t) * (δ / (2 * (s2 + 1))) := by
          gcongr; rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
            fun t _ _ ↦ hd_nn t) hδ2.le
  have h1 : M / n < δ / 2 := by
    rw [div_lt_iff₀ hn_pos]
    linarith [(div_lt_iff₀ hδ).mp (lt_of_lt_of_le hK₁ (Nat.cast_le.mpr hnK₁))]
  have havg : (∑ t ∈ Finset.range n, d t) / n ≤ s2 + 1 := by
    have := hK₂ n hnK₂; rw [Real.dist_eq, abs_sub_lt_iff] at this; linarith
  have h2 : ((∑ t ∈ Finset.range n, d t) / n) * (δ / (2 * (s2 + 1))) ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right havg hδ2.le).trans_eq (by
      field_simp [(by positivity : s2 + 1 ≠ 0)])
  calc |∑ t ∈ Finset.range n, d t * ε t| / n
      ≤ (M + (∑ t ∈ Finset.range n, d t) * (δ / (2 * (s2 + 1)))) / n :=
        div_le_div_of_nonneg_right hbound hn_pos.le
    _ = M / n + ((∑ t ∈ Finset.range n, d t) / n) * (δ / (2 * (s2 + 1))) := by ring
    _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le h1 h2
    _ = δ := add_halves δ

private lemma cesaro_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, a i) / n) atTop (𝓝 L) := by
  have h0 : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, 1 * (a i - L)) / n) atTop (𝓝 0) :=
    weighted_cesaro_tendsto_zero (fun _ ↦ zero_le_one)
      ((tendsto_const_nhds (x := (1 : ℝ))).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]⟩))
      zero_le_one (by simpa [sub_self] using ha.sub_const L)
  have h1 := h0.add_const L
  rw [zero_add] at h1
  refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn0]; ring

private lemma hasDerivAt_neg_log_one_sub_sub_sq_half {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s) - s - s ^ 2 / 2) (t ^ 2 / (1 - t)) t := by
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hdsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    simpa using (hasDerivAt_pow 2 t).div_const 2
  refine ((((hd1.log ht1).neg).fun_sub (hasDerivAt_id t)).fun_sub hdsq).congr_deriv ?_
  field_simp [ht1]; ring

private lemma psiE_sub_sq_div_eight_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    lam ^ 2 / 8 ≤ psiE lam := by
  let h : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / 2
  have hmono : MonotoneOn h (Set.Icc 0 lam) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 lam)
      (fun t ht ↦ (hasDerivAt_neg_log_one_sub_sub_sq_half
        ((Set.mem_Icc.mp ht).2.trans_lt h1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasDerivAt_neg_log_one_sub_sub_sq_half ((Set.mem_Icc.mp
        (interior_subset ht)).2.trans_lt h1)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    have ht1 : t < 1 := (Set.mem_Ioo.mp ht).2.trans h1
    rw [(hasDerivAt_neg_log_one_sub_sub_sq_half ht1).deriv]
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr ht1).le
  have hnn : 0 ≤ h lam := (show h 0 = 0 by simp [h]) ▸ hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  dsimp [h] at hnn; rw [psiE_def]; linarith

private lemma psiE_sub_sq_div_eight_le {lam c : ℝ} (h0 : 0 ≤ lam) (hc_le : lam ≤ c)
    (hc1 : c < 1) : psiE lam - lam ^ 2 / 8 ≤ lam ^ 3 / (12 * (1 - c)) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 3 / (3 * (1 - c)) - (-Real.log (1 - t) - t - t ^ 2 / 2)
  have hc1_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) lam,
      HasDerivAt g (t ^ 2 / (1 - c) - t ^ 2 / (1 - t)) t := fun t ht ↦
    (((hasDerivAt_pow 3 t).div_const (3 * (1 - c))).congr_deriv (by
      field_simp [hc1_pos.ne']; ring)).fun_sub
      (hasDerivAt_neg_log_one_sub_sub_sq_half (((Set.mem_Icc.mp ht).2.trans hc_le).trans_lt hc1))
  have hmono : MonotoneOn g (Set.Icc 0 lam) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 lam)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv, sub_nonneg]
    exact div_le_div_of_nonneg_left (sq_nonneg t) hc1_pos
      (by linarith [(Set.mem_Ioo.mp ht).2, hc_le])
  have hglam : 0 ≤ g lam := (show g 0 = 0 by simp [g]) ▸ hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  dsimp [g] at hglam; rw [psiE_def]
  have h4 : (lam ^ 3 / (3 * (1 - c))) / 4 = lam ^ 3 / (12 * (1 - c)) := by
    field_simp [hc1_pos.ne']; ring
  linarith [h4]

private lemma tendsto_nat_div_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hinv one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  simp only [Pi.div_apply]; field_simp [hn0, hn1]

private lemma tendsto_sqrt_div_sub_one :
    Tendsto (fun n : ℕ ↦ Real.sqrt n / ((n : ℝ) - 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmul := h1.mul tendsto_nat_div_sub_one
  rw [zero_mul] at hmul
  refine hmul.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  dsimp only; field_simp [hsqrt_ne, hn1]; exact (Real.sq_sqrt hn_pos.le).symm

lemma integral_mem_Icc_of_ae_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY01 : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, Y ω ∂P ∈ Set.Icc (0 : ℝ) 1 := by
  have hY_int : Integrable Y P := Integrable.of_bound hY.aestronglyMeasurable 1
    (hY01.mono fun _ hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  refine ⟨integral_nonneg_of_ae (hY01.mono fun _ hω ↦ hω.1), ?_⟩
  simpa [integral_const, probReal_univ] using
    integral_mono_ae hY_int (integrable_const 1) (hY01.mono fun _ hω ↦ hω.2)

private lemma memLp_two_of_ae_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY01 : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) : MemLp Y 2 P :=
  MemLp.of_bound hY.aestronglyMeasurable 1
    (hY01.mono fun _ hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2)

lemma sampleMeanPrefix_mem_Icc {Ω : Type*} {X : ℕ → Ω → ℝ} {ω : Ω}
    (hX01 : ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    sampleMeanPrefix X k ω ∈ Set.Icc (0 : ℝ) 1 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · rw [sampleMeanPrefix_apply]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ (hX01 j).1) hk_pos.le,
      (div_le_one hk_pos).mpr ((Finset.sum_le_sum fun j _ ↦ (hX01 j).2).trans_eq (by simp))⟩

/-! ### 2. First-order limiting widths of classical CIs (§2.1) -/

/-- The first-order limiting width of the Hoeffding CI width equals `2 √(log(2/α) / 2)` for
every `α ∈ (0, 1]` and sample path `ω`. -/
theorem firstOrderWidth_hoeffdingWidth {Ω : Type*} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ω : Ω) :
    firstOrderWidth (fun n (_ : Ω) ↦ hoeffdingWidth α n) ω =
      ((2 * Real.sqrt (Real.log (2 / α) / 2) : ℝ) : EReal) := by
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  refine firstOrderWidth_of_tendsto
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only; rw [hoeffdingWidth_def]
  calc 2 * Real.sqrt (Real.log (2 / α) / 2)
      = 2 * Real.sqrt (n * (Real.log (2 / α) / (2 * n))) := by
        congr 2; field_simp [hn_pos.ne']
    _ = Real.sqrt n * (2 * Real.sqrt (Real.log (2 / α) / (2 * n))) := by
        rw [Real.sqrt_mul' (n : ℝ) (by positivity)]; ring

/-- The first-order limiting width of `hoeffdingCI` equals `2 √(log(2/α) / 2)`. -/
theorem firstOrderWidth_hoeffdingCI {Ω : Type*} (X : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ω : Ω) :
    firstOrderWidth (fun n ω' ↦ ciWidth (hoeffdingCI X α n ω')) ω =
      ((2 * Real.sqrt (Real.log (2 / α) / 2) : ℝ) : EReal) := by
  simp_rw [ciWidth_hoeffdingCI]
  exact firstOrderWidth_hoeffdingWidth hα0 hα1 ω

/-- The first-order limiting width of the Bernstein CI width equals `2 σ √(2 log(2/α))` for
`σ ≥ 0` and `α ∈ (0, 1]`. -/
theorem firstOrderWidth_bernsteinWidth {Ω : Type*} {σ α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ω : Ω) :
    firstOrderWidth (fun n (_ : Ω) ↦ bernsteinWidth σ α n) ω =
      ((2 * σ * Real.sqrt (2 * Real.log (2 / α)) : ℝ) : EReal) := by
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  refine firstOrderWidth_of_tendsto ?_
  have htail : Tendsto (fun n : ℕ ↦ 4 * Real.log (2 / α) / (3 * Real.sqrt n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  have hsum := (tendsto_const_nhds (x := 2 * σ * Real.sqrt (2 * Real.log (2 / α)))).add htail
  rw [add_zero] at hsum
  refine hsum.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  dsimp only; rw [bernsteinWidth_def, mul_add]
  congr 1
  · calc 2 * σ * Real.sqrt (2 * Real.log (2 / α))
        = 2 * σ * Real.sqrt (n * (2 * Real.log (2 / α) / n)) := by
          congr 2; field_simp [hn_pos.ne']
      _ = Real.sqrt n * (2 * σ * Real.sqrt (2 * Real.log (2 / α) / n)) := by
          rw [Real.sqrt_mul' (n : ℝ) (by positivity)]; ring
  · field_simp [hsqrt_ne, hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]

/-- The first-order limiting width of `bernsteinCI` equals `2 σ √(2 log(2/α))` for `σ ≥ 0` and
`α ∈ (0, 1]`. -/
theorem firstOrderWidth_bernsteinCI {Ω : Type*} (X : ℕ → Ω → ℝ) {σ α : ℝ} (hσ : 0 ≤ σ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ω : Ω) :
    firstOrderWidth (fun n ω' ↦ ciWidth (bernsteinCI X σ α n ω')) ω =
      ((2 * σ * Real.sqrt (2 * Real.log (2 / α)) : ℝ) : EReal) := by
  simp_rw [ciWidth_bernsteinCI X hσ hα0 hα1]
  exact firstOrderWidth_bernsteinWidth hα0 hα1 ω

/-- Almost-sure convergence of `empVarianceUnbiased` to `variance (X 0) P` for i.i.d.
square-integrable random variables via the strong law of large numbers. -/
theorem empVarianceUnbiased_tendsto_variance_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empVarianceUnbiased X n ω) atTop (𝓝 (variance (X 0) P)) := by
  have hS1 := strong_law_ae_real X (hL2.integrable one_le_two)
    (fun _ _ hij ↦ hindep.indepFun hij) hident
  have hS2 := strong_law_ae_real (fun i ω ↦ X i ω ^ 2) hL2.integrable_sq
    (fun _ _ hij ↦ (hindep.indepFun hij).comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2))
    (fun i ↦ (hident i).comp (measurable_id.pow_const 2))
  have hvar : variance (X 0) P = ∫ ω', X 0 ω' ^ 2 ∂P - (∫ ω', X 0 ω' ∂P) ^ 2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub hL2
  filter_upwards [hS1, hS2] with ω h1 h2
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) *
      ((∑ i ∈ Finset.range n, X i ω ^ 2) / n - (sampleMeanPrefix X n ω) ^ 2))
      atTop (𝓝 (variance (X 0) P)) := by
    rw [hvar, ← one_mul (∫ ω', X 0 ω' ^ 2 ∂P - (∫ ω', X 0 ω' ∂P) ^ 2)]
    exact tendsto_nat_div_sub_one.mul
      (h2.sub (by simpa only [sampleMeanPrefix_apply] using h1.pow 2))
  refine hlim.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  dsimp only
  rw [empVarianceUnbiased_def, unbiasedSampleVariance_def, Fintype.card_fin]
  have hμn : sampleMean (fun i : Fin n ↦ X i.1 ω) = sampleMeanPrefix X n ω := by
    rw [sampleMean_def]; dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) n, Fintype.card_fin, sampleMeanPrefix_apply]
  have hmean_sum : ∑ i ∈ Finset.range n, X i ω = n * sampleMeanPrefix X n ω := by
    rw [sampleMeanPrefix_apply, mul_div_cancel₀ _ hn0]
  have hsum_sq :
      ∑ i : Fin n, (X i.1 ω - sampleMean (fun j : Fin n ↦ X j.1 ω)) ^ 2 =
        (∑ i ∈ Finset.range n, X i ω ^ 2) - n * (sampleMeanPrefix X n ω) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range
      (f := fun i ↦ (X i ω - sampleMean (fun j : Fin n ↦ X j.1 ω)) ^ 2), hμn]
    calc ∑ i ∈ Finset.range n, (X i ω - sampleMeanPrefix X n ω) ^ 2
        = ∑ i ∈ Finset.range n, (X i ω ^ 2 - 2 * sampleMeanPrefix X n ω * X i ω +
            (sampleMeanPrefix X n ω) ^ 2) := Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i ∈ Finset.range n, X i ω ^ 2) -
            2 * sampleMeanPrefix X n ω * (∑ i ∈ Finset.range n, X i ω) +
            n * (sampleMeanPrefix X n ω) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (∑ i ∈ Finset.range n, X i ω ^ 2) - n * (sampleMeanPrefix X n ω) ^ 2 := by
          rw [hmean_sum]; ring
  rw [hsum_sq]; field_simp [hn0, hn1]

/-- The first-order limiting width of Maurer–Pontil's empirical Bernstein width equals
`2 √(Var(X₀)) √(2 log(4/α))` almost surely for i.i.d. `L²(P)` observations and `α ∈ (0, 1]`. -/
theorem firstOrderWidth_mpebWidth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    firstOrderWidth (mpebWidth X α) =ᵐ[P] fun _ ↦
      ((2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (4 / α)) : ℝ) : EReal) := by
  have hlog : 0 ≤ Real.log (4 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  filter_upwards [empVarianceUnbiased_tendsto_variance_ae hindep hident hL2] with ω hω
  refine firstOrderWidth_of_tendsto ?_
  have hsd := Real.continuous_sqrt.continuousAt.tendsto.comp hω
  have hsum := ((hsd.const_mul 2).mul_const (Real.sqrt (2 * Real.log (4 / α)))).add
    (tendsto_sqrt_div_sub_one.const_mul (14 * Real.log (4 / α) / 3))
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [mpebWidth_def, mul_add]
  congr 1
  · calc 2 * Real.sqrt (empVarianceUnbiased X n ω) * Real.sqrt (2 * Real.log (4 / α))
        = 2 * Real.sqrt (empVarianceUnbiased X n ω) *
            Real.sqrt (n * (2 * Real.log (4 / α) / n)) := by
          congr 2; field_simp [hn_pos.ne']
      _ = Real.sqrt n * (2 * Real.sqrt (empVarianceUnbiased X n ω) *
            Real.sqrt (2 * Real.log (4 / α) / n)) := by
          rw [Real.sqrt_mul' (n : ℝ) (by positivity)]; ring
  · have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    field_simp [hn1]

/-- The first-order limiting width of `mpebCI` equals `2 √(Var(X₀)) √(2 log(4/α))` almost surely
for i.i.d. `L²(P)` observations and `α ∈ (0, 1]`. -/
theorem firstOrderWidth_mpebCI {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    firstOrderWidth (fun n ω ↦ ciWidth (mpebCI X α n ω)) =ᵐ[P] fun _ ↦
      ((2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (4 / α)) : ℝ) : EReal) := by
  filter_upwards [firstOrderWidth_mpebWidth hindep hident hL2 hα0 hα1] with ω hω
  rw [← hω, firstOrderWidth_def, firstOrderWidth_def]
  refine Filter.limsup_congr (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  rw [ciWidth_mpebCI X hα0 hα1 hn ω]

/-! ### 3. Appendix A: Borel–Cantelli and Wald's equation -/

/-- Set-theoretic representation `limsup E atTop = ⋂ N, ⋃ n ≥ N, E n` on `ℕ`. -/
theorem limsup_eq_iInter_iUnion {Ω : Type*} (E : ℕ → Set Ω) :
    Filter.limsup E Filter.atTop = ⋂ N : ℕ, ⋃ n ≥ N, E n := by
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion]

/-- **First Borel–Cantelli lemma** (`fact:borel-cantelli`): if `P` is a finite measure and
`∑ n, P.real (E n) < ∞`, then `P (limsup E atTop) = 0` and almost every `ω` belongs to `E n` for
only finitely many `n`. -/
theorem borel_cantelli_first {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] {E : ℕ → Set Ω} (hsum : Summable (fun n ↦ P.real (E n))) :
    P (Filter.limsup E Filter.atTop) = 0 ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop, ω ∉ E n := by
  have hne : ∑' n, P (E n) ≠ ⊤ := by
    have hsum_eq : (∑' n, P (E n)) = ∑' n, ENNReal.ofReal (P.real (E n)) := by
      congr 1; ext n; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P (E n))]
    exact hsum_eq ▸ hsum.tsum_ofReal_ne_top
  exact ⟨measure_limsup_atTop_eq_zero hne, ae_eventually_notMem hne⟩

/-- **Wald's equation** (`fact:walds-equation`): for i.i.d. integrable real-valued observations
`Z` and a stopping time `τ` with finite expectation w.r.t. the prefix filtration,
`E[S_τ] = E[Z₀] * E[τ]`. -/
theorem walds_equation {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0_int : Integrable (Z 0) P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (prefixFiltration Z hZ) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    ∫ ω, MeasureTheory.stoppedValue (partialSumProcess Z) τ ω ∂P =
      (∫ ω, Z 0 ω ∂P) * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal :=
  integral_stoppedValue_partialSumProcess_of_iIndepFun hZ hindep hident hZ0_int hτ hτ_int

/-! ### 4. Predictable variance convergence and limiting PrPl-EB sums -/

/-- Almost-sure convergence of the predictable variance `predVar X t ω` to `variance (X 0) P` for
i.i.d. `L²(P)` observations. -/
theorem predVar_tendsto_variance_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ predVar X t ω) atTop (𝓝 (variance (X 0) P)) := by
  set μ : ℝ := ∫ ω, X 0 ω ∂P
  set σ2 : ℝ := variance (X 0) P
  have hS1 := strong_law_ae_real X (hL2.integrable one_le_two)
    (fun _ _ hij ↦ hindep.indepFun hij) hident
  have hdiff_meas : Measurable (fun x : ℝ ↦ (x - μ) ^ 2) :=
    (measurable_id.sub_const μ).pow_const 2
  have hS2 := strong_law_ae_real (fun i ω ↦ (X i ω - μ) ^ 2)
    ((hL2.sub (memLp_const μ)).integrable_sq)
    (fun _ _ hij ↦ (hindep.indepFun hij).comp hdiff_meas hdiff_meas)
    (fun i ↦ (hident i).comp hdiff_meas)
  filter_upwards [hS1, hS2] with ω h1 h2
  have h2' : Tendsto (fun t : ℕ ↦ (∑ i ∈ Finset.range t, (X i ω - μ) ^ 2) / t) atTop (𝓝 σ2) := by
    simpa only [σ2, variance_eq_integral (hX 0).aemeasurable] using h2
  have hmu_sq : Tendsto (fun i : ℕ ↦ (μ - sampleMeanPrefix X i ω) ^ 2) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := μ)).sub h1
    rw [sub_self] at hsub
    have hsq := hsub.pow 2
    norm_num at hsq
    simpa only [sampleMeanPrefix_apply] using hsq
  have hces := cesaro_tendsto hmu_sq
  have hcross : Tendsto (fun t : ℕ ↦
      (∑ i ∈ Finset.range t, (X i ω - μ) * (μ - sampleMeanPrefix X i ω)) / t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hsq_tend := h2'.mul hces
    rw [mul_zero] at hsq_tend
    have hsq_zero : Tendsto (fun t : ℕ ↦
        |(∑ i ∈ Finset.range t, (X i ω - μ) * (μ - sampleMeanPrefix X i ω)) / t| ^ 2)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_tend
        (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
      by_cases ht : t = 0
      · simp [ht]
      · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
          (fun i ↦ X i ω - μ) (fun i ↦ μ - sampleMeanPrefix X i ω)
        rw [sq_abs, div_pow, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (abs_nonneg _)
  have hconst : Tendsto (fun t : ℕ ↦ (1 / 4 : ℝ) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htot := ((h2'.add (hcross.const_mul 2)).add hces).add hconst
  rw [mul_zero, add_zero, add_zero, add_zero] at htot
  refine htot.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  dsimp only; rw [predVar_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hexp : ∑ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2 =
      (∑ i ∈ Finset.range t, (X i ω - μ) ^ 2) +
        2 * ∑ i ∈ Finset.range t, (X i ω - μ) * (μ - sampleMeanPrefix X i ω) +
        ∑ i ∈ Finset.range t, (μ - sampleMeanPrefix X i ω) ^ 2 := by
    have hpt : ∀ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2 =
        (X i ω - μ) ^ 2 + 2 * ((X i ω - μ) * (μ - sampleMeanPrefix X i ω)) +
          (μ - sampleMeanPrefix X i ω) ^ 2 := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  rw [hexp]; ring

lemma det_eventually_bet_le {v : ℕ → ℝ} {s2 L c : ℝ} (hv_pos : ∀ t, 0 < v t)
    (hv : Tendsto v atTop (𝓝 s2)) (hs2 : 0 < s2) (hL : 0 < L) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t, δ ≤ v t) ∧
      ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, Real.sqrt (L / ((n : ℝ) * v t)) ≤ c := by
  obtain ⟨T₀, hN⟩ := Metric.tendsto_atTop.mp hv (s2 / 2) (half_pos hs2)
  have hT₀ : ∀ t ≥ T₀, s2 / 2 < v t := fun t ht ↦ by
    have := hN t ht; rw [Real.dist_eq, abs_sub_lt_iff] at this; linarith
  let S := (Finset.range (T₀ + 1)).image v
  have hSne : S.Nonempty := ⟨v 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  let δ := min (s2 / 2) (S.inf' hSne id)
  have hS_pos : 0 < S.inf' hSne id := by
    rw [Finset.lt_inf'_iff]; rintro y hy
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy; exact hv_pos t
  have hδ_pos : 0 < δ := lt_min (half_pos hs2) hS_pos
  have hδ_le : ∀ t, δ ≤ v t := fun t ↦ by
    by_cases ht : T₀ ≤ t
    · exact (min_le_left _ _).trans (hT₀ t ht).le
    · exact (min_le_right _ _).trans
        (Finset.inf'_le id (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / (c ^ 2 * δ))
  refine ⟨δ, hδ_pos, hδ_le, eventually_atTop.mpr ⟨max N₀ 1, fun n hn t ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
  have hnN₀ : L / (c ^ 2 * δ) < n :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  have h1 : L / ((n : ℝ) * v t) ≤ L / ((n : ℝ) * δ) :=
    div_le_div_of_nonneg_left hL.le (mul_pos hn_pos hδ_pos)
      (mul_le_mul_of_nonneg_left (hδ_le t) hn_pos.le)
  have h2 : L / ((n : ℝ) * δ) < c ^ 2 := by
    rw [div_lt_iff₀ (mul_pos hn_pos hδ_pos)]
    linarith [(div_lt_iff₀ (mul_pos (sq_pos_of_pos hc) hδ_pos)).mp hnN₀]
  exact (Real.sqrt_le_sqrt (h1.trans h2.le)).trans_eq (Real.sqrt_sq hc.le)

private lemma sqrt_div_mul_cube {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt (L / ((n : ℝ) * δ))) ^ 3 = (L / δ) ^ (3 / 2 : ℝ) / (n * Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show L / ((n : ℝ) * δ) = (L / δ) / n by ring, Real.sqrt_div (div_nonneg hL hδ.le), div_pow,
    show (Real.sqrt (L / δ)) ^ 3 = (L / δ) ^ (3 / 2 : ℝ) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (div_nonneg hL hδ.le)]; norm_num,
    show (Real.sqrt n) ^ 3 = (n : ℝ) * Real.sqrt n by
      calc (Real.sqrt n) ^ 3 = (Real.sqrt n) ^ 2 * Real.sqrt n := by ring
        _ = n * Real.sqrt n := by rw [Real.sq_sqrt hn_pos.le]]

private lemma det_prplBet_limits {v d : ℕ → ℝ} {s2 L c : ℝ} (hv_pos : ∀ t, 0 < v t)
    (hv : Tendsto v atTop (𝓝 s2)) (hs2 : 0 < s2) (hL : 0 < L) (hc0 : 0 < c) (hc1 : c < 1)
    (hd_nn : ∀ t, 0 ≤ d t)
    (hd : Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range n, d t) / n) atTop (𝓝 s2)) :
    (∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      min c (Real.sqrt (L / ((n : ℝ) * v t))) = Real.sqrt (L / ((n : ℝ) * v t))) ∧
    Tendsto (fun n : ℕ ↦ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n,
      Real.sqrt (L / ((n : ℝ) * v t))) atTop (𝓝 (Real.sqrt (L / s2))) ∧
    Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n,
      psiE (min c (Real.sqrt (L / ((n : ℝ) * v t))))) atTop (𝓝 (L / (8 * s2))) ∧
    Tendsto (fun n : ℕ ↦ 4 * ∑ t ∈ Finset.range n,
      psiE (min c (Real.sqrt (L / ((n : ℝ) * v t)))) * d t) atTop (𝓝 (L / 2)) := by
  let lam : ℕ → ℕ → ℝ := fun n t ↦ Real.sqrt (L / ((n : ℝ) * v t))
  let lamt : ℕ → ℕ → ℝ := fun n t ↦ min c (lam n t)
  obtain ⟨δ, hδ_pos, hδ_le, hle_ev⟩ := det_eventually_bet_le hv_pos hv hs2 hL hc0
  have heq_ev : ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, lamt n t = lam n t :=
    hle_ev.mono fun _ hn t ↦ min_eq_right (hn t)
  have hlam_sum : Tendsto (fun n : ℕ ↦ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n, lam n t)
      atTop (𝓝 (Real.sqrt (L / s2))) := by
    have hpt := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := L)).div hv hs2.ne')
    refine (cesaro_tendsto hpt).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [lam]; rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show L / ((n : ℝ) * v t) = (n : ℝ)⁻¹ * (L / v t) by
          field_simp [hn_pos.ne', (hv_pos t).ne'],
      Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv]
    calc (n : ℝ)⁻¹ * Real.sqrt (L / v t)
        = (Real.sqrt n * Real.sqrt n)⁻¹ * Real.sqrt (L / v t) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = 1 / Real.sqrt n * ((Real.sqrt n)⁻¹ * Real.sqrt (L / v t)) := by rw [mul_inv]; ring
  have hlam_sq_sum : Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n, lam n t ^ 2 / 8)
      atTop (𝓝 (L / (8 * s2))) := by
    have hpt : Tendsto (fun t ↦ L / (8 * v t)) atTop (𝓝 (L / (8 * s2))) :=
      tendsto_const_nhds.div (hv.const_mul 8) (by positivity)
    refine (cesaro_tendsto hpt).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [lam]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Real.sq_sqrt (div_nonneg hL.le (mul_nonneg hn_pos.le (hv_pos t).le))]
    field_simp [hn_pos.ne', (hv_pos t).ne']
  have hzero_err : Tendsto (fun n : ℕ ↦ (L / δ) ^ (3 / 2 : ℝ) / (12 * (1 - c) * Real.sqrt n))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by linarith [sub_pos.mpr hc1]))
  have hterm_bnd : ∀ᶠ n : ℕ in atTop, 1 ≤ n → ∀ t : ℕ,
      0 ≤ psiE (lamt n t) - lam n t ^ 2 / 8 ∧
        psiE (lamt n t) - lam n t ^ 2 / 8 ≤
          ((L / δ) ^ (3 / 2 : ℝ) / (12 * (1 - c) * Real.sqrt n)) / n := by
    filter_upwards [heq_ev, hle_ev] with n hn hle hn1 t
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    rw [hn t]
    refine ⟨sub_nonneg.mpr (psiE_sub_sq_div_eight_nonneg (Real.sqrt_nonneg _)
      ((hle t).trans_lt hc1)), ?_⟩
    calc psiE (lam n t) - lam n t ^ 2 / 8
        ≤ lam n t ^ 3 / (12 * (1 - c)) :=
          psiE_sub_sq_div_eight_le (Real.sqrt_nonneg _) (hle t) hc1
      _ ≤ (Real.sqrt (L / ((n : ℝ) * δ))) ^ 3 / (12 * (1 - c)) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hL.le (mul_pos hn_pos hδ_pos)
              (mul_le_mul_of_nonneg_left (hδ_le t) hn_pos.le))) 3)
          (mul_pos (by norm_num) (sub_pos.mpr hc1)).le
      _ = ((L / δ) ^ (3 / 2 : ℝ) / (12 * (1 - c) * Real.sqrt n)) / n := by
          rw [sqrt_div_mul_cube hL.le hδ_pos hn1]; field_simp [hn_pos.ne', hsqrt_ne]
  have hpsi_sum : Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n, psiE (lamt n t))
      atTop (𝓝 (L / (8 * s2))) := by
    have hdiff_zero : Tendsto (fun n : ℕ ↦
        ∑ t ∈ Finset.range n, psiE (lamt n t) - ∑ t ∈ Finset.range n, lam n t ^ 2 / 8)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_err ?_ ?_
      · filter_upwards [hterm_bnd, eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with n hb hn1
        rw [sub_nonneg]; exact Finset.sum_le_sum fun t _ ↦ by linarith [(hb hn1 t).1]
      · filter_upwards [hterm_bnd, eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with n hb hn1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        rw [← Finset.sum_sub_distrib]
        exact (Finset.sum_le_sum fun t _ ↦ (hb hn1 t).2).trans_eq (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne'])
    simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hlam_sq_sum
  have hquad_sq : Tendsto (fun n : ℕ ↦
      4 * ∑ t ∈ Finset.range n, (lam n t ^ 2 / 8) * d t) atTop (𝓝 (L / 2)) := by
    have hprod_err : Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range n, d t * ((v t)⁻¹ - s2⁻¹)) / n)
        atTop (𝓝 0) :=
      weighted_cesaro_tendsto_zero hd_nn hd hs2.le
        (by simpa [sub_self] using (hv.inv₀ hs2.ne').sub_const s2⁻¹)
    have hmean_div : Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range n, d t / v t) / n) atTop (𝓝 1) := by
      have hdm := hd.mul_const s2⁻¹
      rw [mul_inv_cancel₀ hs2.ne'] at hdm
      have hsum_d := hprod_err.add hdm
      rw [zero_add] at hsum_d
      refine hsum_d.congr fun n ↦ ?_
      rw [div_mul_eq_mul_div, ← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [div_eq_mul_inv]; ring
    have hmul := hmean_div.const_mul (L / 2)
    rw [mul_one] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [lam]; rw [mul_div_assoc', Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Real.sq_sqrt (div_nonneg hL.le (mul_nonneg hn_pos.le (hv_pos t).le))]
    field_simp [hn_pos.ne', (hv_pos t).ne']; ring
  have hquad_psi : Tendsto (fun n : ℕ ↦ 4 * ∑ t ∈ Finset.range n, psiE (lamt n t) * d t)
      atTop (𝓝 (L / 2)) := by
    have herr_bnd := (hzero_err.const_mul 4).mul hd
    rw [mul_zero, zero_mul] at herr_bnd
    have hdiff_zero : Tendsto (fun n : ℕ ↦
        4 * ∑ t ∈ Finset.range n, psiE (lamt n t) * d t -
          4 * ∑ t ∈ Finset.range n, (lam n t ^ 2 / 8) * d t) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_bnd ?_ ?_
      · filter_upwards [hterm_bnd, eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with n hb hn1
        rw [sub_nonneg]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_right (by linarith [(hb hn1 t).1]) (hd_nn t)) (by norm_num)
      · filter_upwards [hterm_bnd, eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with n hb hn1
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        calc 4 * ∑ t ∈ Finset.range n, (psiE (lamt n t) * d t - (lam n t ^ 2 / 8) * d t)
            ≤ 4 * ∑ t ∈ Finset.range n,
                (((L / δ) ^ (3 / 2 : ℝ) / (12 * (1 - c) * Real.sqrt n)) / n) * d t := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by norm_num)
              rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (hb hn1 t).2 (hd_nn t)
          _ = 4 * ((L / δ) ^ (3 / 2 : ℝ) / (12 * (1 - c) * Real.sqrt n)) *
                ((∑ t ∈ Finset.range n, d t) / n) := by rw [← Finset.mul_sum]; ring
    simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hquad_sq
  exact ⟨heq_ev, hlam_sum, hpsi_sum, hquad_psi⟩

private lemma det_prplBet_limits_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n : ℕ in atTop, ∀ t : ℕ, prplBetTrunc X c α n t ω = prplBet X α n t ω) ∧
      Tendsto (fun n : ℕ ↦ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n,
        prplBet X α n t ω) atTop (𝓝 (Real.sqrt (2 * Real.log (2 / α) / variance (X 0) P))) ∧
      Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n,
        psiE (prplBetTrunc X c α n t ω)) atTop (𝓝 (Real.log (2 / α) / (4 * variance (X 0) P))) ∧
      Tendsto (fun n : ℕ ↦ 4 * ∑ t ∈ Finset.range n,
        psiE (prplBetTrunc X c α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2)
        atTop (𝓝 (Real.log (2 / α))) := by
  have hL : 0 < 2 * Real.log (2 / α) :=
    mul_pos two_pos (Real.log_pos ((one_lt_div hα0).mpr (by linarith)))
  filter_upwards [predVar_tendsto_variance_ae hX hindep hident hL2] with ω hv
  have hd : Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range n, (X t ω - sampleMeanPrefix X t ω) ^ 2) / n)
      atTop (𝓝 (variance (X 0) P)) := by
    have hsub := hv.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) / n) atTop (𝓝 0))
    rw [sub_zero] at hsub
    refine hsub.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; rw [predVar_def, ite_eq_right_iff.mpr (by omega), add_div, add_sub_cancel_left]
  obtain ⟨heq, hlam, hpsi, hquad⟩ := det_prplBet_limits (fun t ↦ predVar_pos X t ω) hv hvar hL
    hc0 hc1 (fun _ ↦ sq_nonneg _) hd
  refine ⟨heq.mono fun n hn t ↦ ?_, hlam.congr fun n ↦ ?_, ?_, ?_⟩
  · rw [prplBetTrunc_def, prplBet_def, hn t]
  · simp only [prplBet_def]
  · rw [show 2 * Real.log (2 / α) / (8 * variance (X 0) P) =
        Real.log (2 / α) / (4 * variance (X 0) P) by ring] at hpsi
    exact hpsi.congr fun n ↦ Finset.sum_congr rfl fun t _ ↦ by rw [prplBetTrunc_def, prplBet_def]
  · rw [show 2 * Real.log (2 / α) / 2 = Real.log (2 / α) by ring] at hquad
    exact hquad.congr fun n ↦ by
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [prplBetTrunc_def, prplBet_def]

/-- Part 1 of the limiting PrPl-EB computation for untruncated `prplBet`:
`n⁻¹/² ∑_{t < n} λ_{t,n} → √(2 log(2/α) / σ²)` almost surely when `σ² > 0` and `α ∈ (0, 1]`. -/
theorem prplBet_sum_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n,
      prplBet X α n t ω) atTop (𝓝 (Real.sqrt (2 * Real.log (2 / α) / variance (X 0) P))) := by
  filter_upwards [det_prplBet_limits_ae hX hindep hident hL2 hvar
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα0 hα1] with ω hω
  exact hω.2.1

/-- Part 1 of the limiting PrPl-EB computation for truncated `prplBetTrunc` (`c ∈ (0, 1)`):
`n⁻¹/² ∑_{t < n} λ_{t,n}^c → √(2 log(2/α) / σ²)` almost surely when `σ² > 0` and `α ∈ (0, 1]`. -/
theorem prplBetTrunc_sum_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n,
      prplBetTrunc X c α n t ω) atTop
      (𝓝 (Real.sqrt (2 * Real.log (2 / α) / variance (X 0) P))) := by
  filter_upwards [det_prplBet_limits_ae hX hindep hident hL2 hvar hc0 hc1 hα0 hα1] with ω hω
  refine hω.2.1.congr' (hω.1.mono fun n hn ↦ ?_)
  dsimp only; congr 1; exact Finset.sum_congr rfl fun t _ ↦ (hn t).symm

/-- Almost-sure convergence `∑_{t < n} ψ_E(λ_{t,n}^c) → log(2/α) / (4 σ²)` for `prplBetTrunc`. -/
theorem psiE_prplBetTrunc_sum_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n,
      psiE (prplBetTrunc X c α n t ω)) atTop
      (𝓝 (Real.log (2 / α) / (4 * variance (X 0) P))) := by
  filter_upwards [det_prplBet_limits_ae hX hindep hident hL2 hvar hc0 hc1 hα0 hα1] with ω hω
  exact hω.2.2.1

/-- Almost-sure convergence `∑_{t < n} ψ_E(λ_{t,n}) → log(2/α) / (4 σ²)` for untruncated
`prplBet`. -/
theorem psiE_prplBet_sum_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n,
      psiE (prplBet X α n t ω)) atTop (𝓝 (Real.log (2 / α) / (4 * variance (X 0) P))) := by
  filter_upwards [det_prplBet_limits_ae hX hindep hident hL2 hvar
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα0 hα1] with ω hω
  exact hω.2.2.1.congr' (hω.1.mono fun n hn ↦ Finset.sum_congr rfl fun t _ ↦ by rw [hn t])

/-- Repaired Part 2 of the limiting PrPl-EB computation for `prplBetTrunc`:
`4 ∑_{t < n} ψ_E(λ_{t,n}^c) (X_t - μ̂_t)^2 → log(2/α)` almost surely. -/
theorem four_mul_psiE_prplBetTrunc_weighted_sum_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ 4 * ∑ t ∈ Finset.range n,
      psiE (prplBetTrunc X c α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2)
      atTop (𝓝 (Real.log (2 / α))) := by
  filter_upwards [det_prplBet_limits_ae hX hindep hident hL2 hvar hc0 hc1 hα0 hα1] with ω hω
  exact hω.2.2.2

/-- Repaired Part 2 of the limiting PrPl-EB computation for untruncated `prplBet`:
`4 ∑_{t < n} ψ_E(λ_{t,n}) (X_t - μ̂_t)^2 → log(2/α)` almost surely. -/
theorem four_mul_psiE_prplBet_weighted_sum_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ 4 * ∑ t ∈ Finset.range n,
      psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2)
      atTop (𝓝 (Real.log (2 / α))) := by
  filter_upwards [det_prplBet_limits_ae hX hindep hident hL2 hvar
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα0 hα1] with ω hω
  refine hω.2.2.2.congr' (hω.1.mono fun n hn ↦ ?_)
  dsimp only; congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [hn t]

/-! ### 5. Counterexample to the `√(log(2/α))` limiting claim -/

private noncomputable abbrev bernoulliHalfMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private def bernoulliHalfSeq (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω k then 1 else 0

private lemma bernoulliHalf_measurable (k : ℕ) : Measurable (bernoulliHalfSeq k) :=
  (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (measurable_pi_apply k)

private lemma bernoulliHalf_indep : iIndepFun bernoulliHalfSeq bernoulliHalfMeasure :=
  iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
    (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _)

private lemma bernoulliHalf_ident (k : ℕ) :
    IdentDistrib (bernoulliHalfSeq k) (bernoulliHalfSeq 0)
      bernoulliHalfMeasure bernoulliHalfMeasure := by
  have hmap : ∀ j, bernoulliHalfMeasure.map (bernoulliHalfSeq j) =
      (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).map
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) := fun j ↦ by
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    let g : (ℕ → Bool) → Bool := fun ω ↦ ω j
    change bernoulliHalfMeasure.map (f ∘ g) = _
    rw [← Measure.map_map (measurable_of_countable f) (measurable_pi_apply j),
      Measure.infinitePi_map_eval]
  exact ⟨(bernoulliHalf_measurable k).aemeasurable, (bernoulliHalf_measurable 0).aemeasurable,
    (hmap k).trans (hmap 0).symm⟩

private lemma bernoulliHalf_bdd (k : ℕ) :
    ∀ᵐ ω ∂bernoulliHalfMeasure, bernoulliHalfSeq k ω ∈ Set.Icc (0 : ℝ) 1 :=
  Eventually.of_forall fun ω ↦ by simp only [bernoulliHalfSeq]; cases ω k <;> norm_num

private lemma bernoulliHalf_memLp : MemLp (bernoulliHalfSeq 0) 2 bernoulliHalfMeasure :=
  memLp_two_of_ae_mem_Icc (bernoulliHalf_measurable 0) (bernoulliHalf_bdd 0)

private lemma bernoulliHalf_variance :
    variance (bernoulliHalfSeq 0) bernoulliHalfMeasure = 1 / 4 := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hf_meas : Measurable f := measurable_of_countable f
  have hmap : bernoulliHalfMeasure.map (fun ω : ℕ → Bool ↦ ω 0) =
      bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) 0
  have hint1 : ∫ ω, bernoulliHalfSeq 0 ω ∂bernoulliHalfMeasure = 1 / 2 := by
    have h := (integral_map (μ := bernoulliHalfMeasure) (measurable_pi_apply 0).aemeasurable
      hf_meas.aestronglyMeasurable).symm
    change ∫ ω, f (ω 0) ∂bernoulliHalfMeasure = 1 / 2
    rw [h, hmap, integral_bernoulliMeasure]; norm_num [f]
  have hint2 : ∫ ω, bernoulliHalfSeq 0 ω ^ 2 ∂bernoulliHalfMeasure = 1 / 2 := by
    have h := (integral_map (μ := bernoulliHalfMeasure) (measurable_pi_apply 0).aemeasurable
      (hf_meas.pow_const 2).aestronglyMeasurable).symm
    change ∫ ω, (f (ω 0)) ^ 2 ∂bernoulliHalfMeasure = 1 / 2
    rw [h, hmap, integral_bernoulliMeasure]; norm_num [f]
  have hv := variance_eq_sub bernoulliHalf_memLp
  simp only [Pi.pow_apply] at hv; rw [hv, hint1, hint2]; norm_num

private lemma not_log_four_eq_sqrt_log_four
    (h : Real.log (2 / (1 / 2 : ℝ)) = Real.sqrt (Real.log (2 / (1 / 2 : ℝ)))) : False := by
  have hlog_gt : 1 < Real.log (2 / (1 / 2 : ℝ)) := by
    rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num]
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_three (by norm_num))
  linarith [Real.sqrt_lt_self_iff.mpr hlog_gt]

/-- Refutation of the literal `√(log(2/α))` limiting claim in `newMain.tex:687` under all
standing i.i.d. bounded-mean hypotheses (`[0, 1]` observations, positive variance, `α ∈ (0, 1)`),
witnessed by symmetric `Bernoulli(1/2)` at `α = 1/2`. -/
theorem not_fact_limiting_computations_sqrt :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ℝ) (α : ℝ),
        (∀ k, Measurable (X k)) → iIndepFun X P →
        (∀ k, IdentDistrib (X k) (X 0) P P) →
        (∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) →
        0 < variance (X 0) P → 0 < α → α < 1 →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ 4 * ∑ t ∈ Finset.range n,
          psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2)
          atTop (𝓝 (Real.sqrt (Real.log (2 / α))))) := by
  intro hclaim
  have hfalse := hclaim (ℕ → Bool) bernoulliHalfMeasure bernoulliHalfSeq (1 / 2)
    bernoulliHalf_measurable bernoulliHalf_indep bernoulliHalf_ident bernoulliHalf_bdd
    (by rw [bernoulliHalf_variance]; norm_num) (by norm_num) (by norm_num)
  have htrue := four_mul_psiE_prplBet_weighted_sum_tendsto_ae bernoulliHalf_measurable
    bernoulliHalf_indep bernoulliHalf_ident bernoulliHalf_memLp
    (by rw [bernoulliHalf_variance]; norm_num) (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨_, hω⟩ := (htrue.and hfalse).exists
  exact not_log_four_eq_sqrt_log_four (tendsto_nhds_unique hω.1 hω.2)

/-- Refutation of the literal `√(log(2/α))` limiting claim for `prplBetTrunc` (`c = 1/2`),
witnessed by symmetric `Bernoulli(1/2)` at `α = 1/2`. -/
theorem not_fact_limiting_computations_sqrt_trunc :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ℝ) (c α : ℝ),
        (∀ k, Measurable (X k)) → iIndepFun X P →
        (∀ k, IdentDistrib (X k) (X 0) P P) →
        (∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) →
        0 < variance (X 0) P → 0 < c → c < 1 → 0 < α → α < 1 →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ 4 * ∑ t ∈ Finset.range n,
          psiE (prplBetTrunc X c α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2)
          atTop (𝓝 (Real.sqrt (Real.log (2 / α))))) := by
  intro hclaim
  have hfalse := hclaim (ℕ → Bool) bernoulliHalfMeasure bernoulliHalfSeq (1 / 2) (1 / 2)
    bernoulliHalf_measurable bernoulliHalf_indep bernoulliHalf_ident bernoulliHalf_bdd
    (by rw [bernoulliHalf_variance]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have htrue := four_mul_psiE_prplBetTrunc_weighted_sum_tendsto_ae bernoulliHalf_measurable
    bernoulliHalf_indep bernoulliHalf_ident bernoulliHalf_memLp
    (by rw [bernoulliHalf_variance]; norm_num) (c := 1 / 2) (α := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hω⟩ := (htrue.and hfalse).exists
  exact not_log_four_eq_sqrt_log_four (tendsto_nhds_unique hω.1 hω.2)

/-! ### 6. Predictability, validity, and limiting width of PrPl-EB (`fact:eb-ci`) -/

/-- `sampleMeanPrefix X t` is `prefixFiltration X hX t`-strongly measurable. -/
theorem stronglyMeasurable_sampleMeanPrefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (t : ℕ) :
    StronglyMeasurable[prefixFiltration X hX t] (sampleMeanPrefix X t) := by
  have heq : sampleMeanPrefix X t = fun ω ↦ (∑ i ∈ Finset.range t, X i ω) / t := by
    ext ω; exact sampleMeanPrefix_apply X t ω
  exact (heq ▸ (Finset.measurable_sum (Finset.range t) fun i hi ↦
    measurable_prefixFiltration_of_lt X hX
      (Finset.mem_range.mp hi)).div_const _).stronglyMeasurable

/-- `predVar X t` is `prefixFiltration X hX t`-strongly measurable. -/
theorem stronglyMeasurable_predVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (t : ℕ) :
    StronglyMeasurable[prefixFiltration X hX t] (predVar X t) := by
  refine Measurable.stronglyMeasurable ?_
  by_cases ht : t = 0
  · subst ht; rw [show predVar X 0 = fun _ ↦ (1 / 4 : ℝ) by ext ω; simp]; exact measurable_const
  · have heq : predVar X t = fun ω ↦
        (1 / 4 + ∑ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2) / t := by
      ext ω; rw [predVar_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    rw [heq]
    refine (measurable_const.add (Finset.measurable_sum (Finset.range t) fun i hi ↦ ?_)).div_const
      _
    have hi_lt : i < t := Finset.mem_range.mp hi
    exact ((measurable_prefixFiltration_of_lt X hX hi_lt).sub
      ((stronglyMeasurable_sampleMeanPrefix hX i).measurable.mono
        ((prefixFiltration X hX).mono hi_lt.le) le_rfl)).pow_const 2

/-- `prplBet X α n t` is `prefixFiltration X hX t`-strongly measurable. -/
theorem stronglyMeasurable_prplBet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (α : ℝ) (n t : ℕ) :
    StronglyMeasurable[prefixFiltration X hX t] (prplBet X α n t) := by
  have heq : prplBet X α n t = fun ω ↦
      Real.sqrt (2 * Real.log (2 / α) / (n * predVar X t ω)) := by ext ω; rw [prplBet_def]
  exact (heq ▸ (measurable_const.div (measurable_const.mul
    (stronglyMeasurable_predVar hX t).measurable)).sqrt).stronglyMeasurable

/-- `prplBetTrunc X c α n t` is `prefixFiltration X hX t`-strongly measurable. -/
theorem stronglyMeasurable_prplBetTrunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (c α : ℝ) (n t : ℕ) :
    StronglyMeasurable[prefixFiltration X hX t] (prplBetTrunc X c α n t) := by
  have heq : prplBetTrunc X c α n t = fun ω ↦ min c (prplBet X α n t ω) := by
    ext ω; rw [prplBetTrunc_def]
  exact (heq ▸ measurable_const.min
    (stronglyMeasurable_prplBet hX α n t).measurable).stronglyMeasurable

private lemma measurable_psiE {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[m] f) : Measurable[m] (fun ω ↦ psiE (f ω)) := by
  have heq : (fun ω ↦ psiE (f ω)) = fun ω ↦ (-Real.log (1 - f ω) - f ω) / 4 := by
    ext ω; rw [psiE_def]
  exact heq ▸ ((((measurable_const.sub hf).log).neg).sub hf).div_const 4

private lemma prplPayoff_le_exp_mul_linear {s lam x muhat μ : ℝ} (hs : s = 1 ∨ s = -1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hmuhat : muhat ∈ Set.Icc (0 : ℝ) 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    prplPayoff s lam x muhat μ ≤
      Real.exp (s * lam * (muhat - μ)) * (1 + s * lam * (x - muhat)) := by
  have hfan : s * lam * (x - muhat) - 4 * psiE lam * (x - muhat) ^ 2 ≤
      Real.log (1 + s * lam * (x - muhat)) := by
    rcases hs with rfl | rfl
    · simpa using fan_inequality (x := x - muhat) (by linarith [hx.1, hmuhat.2]) hlam0 hlam1
    · have hf := fan_inequality (x := muhat - x) (by linarith [hx.2, hmuhat.1]) hlam0 hlam1
      have hsq : (muhat - x) ^ 2 = (x - muhat) ^ 2 := by ring
      rw [hsq] at hf
      rw [neg_one_mul, neg_mul, show -(lam * (x - muhat)) = lam * (muhat - x) by ring]
      exact hf
  have hpos_lin : 0 < 1 + s * lam * (x - muhat) := by
    rcases hs with rfl | rfl <;> nlinarith [hx.1, hx.2, hmuhat.1, hmuhat.2]
  have hexp_le := (Real.exp_le_exp.mpr hfan).trans_eq (Real.exp_log hpos_lin)
  calc prplPayoff s lam x muhat μ
      = Real.exp (s * lam * (muhat - μ)) *
          Real.exp (s * lam * (x - muhat) - 4 * psiE lam * (x - muhat) ^ 2) := by
        simp only [prplPayoff_def, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (s * lam * (muhat - μ)) * (1 + s * lam * (x - muhat)) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)

private lemma prplPayoff_le_exp_one {s lam x muhat μ : ℝ} (hs : s = 1 ∨ s = -1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) : prplPayoff s lam x muhat μ ≤ Real.exp 1 := by
  rw [prplPayoff_def]; refine Real.exp_le_exp.mpr ?_
  have h1 : s * lam * (x - μ) ≤ 1 := by
    rcases hs with rfl | rfl <;> nlinarith [hx.1, hx.2, hμ.1, hμ.2, hlam0, hlam1]
  have h2 : 0 ≤ 4 * psiE lam * (x - muhat) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (psiE_nonneg hlam1)) (sq_nonneg _)
  linarith

private lemma integral_prod_prplPayoff_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℕ → Ω → ℝ} (hlam_sm : ∀ t, StronglyMeasurable[prefixFiltration X hX t] (lam t))
    (hlam0 : ∀ t ω, 0 ≤ lam t ω) (hlam_lt : ∃ c < 1, ∀ t ω, lam t ω ≤ c)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (n : ℕ) :
    ∫ ω, (∏ t ∈ Finset.range n,
      prplPayoff s (lam t ω) (X t ω) (sampleMeanPrefix X t ω) (∫ x, X 0 x ∂P)) ∂P ≤ 1 := by
  obtain ⟨c, hc1, hlam_le⟩ := hlam_lt
  set ℱ := prefixFiltration X hX
  set μ : ℝ := ∫ x, X 0 x ∂P
  have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 := integral_mem_Icc_of_ae_mem_Icc (hX 0) (hX01 0)
  have hae_all : ∀ᵐ ω ∂P, ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX01
  let M : ℕ → Ω → ℝ := fun k ω ↦ ∏ t ∈ Finset.range k,
    prplPayoff s (lam t ω) (X t ω) (sampleMeanPrefix X t ω) μ
  have hM_meas : ∀ k, Measurable[ℱ k] (M k) := fun k ↦
    Finset.measurable_prod (Finset.range k) fun t ht ↦ by
      have ht_lt : t < k := Finset.mem_range.mp ht
      have hlam_m := (hlam_sm t).measurable.mono (ℱ.mono ht_lt.le) le_rfl
      have hXt_m := measurable_prefixFiltration_of_lt X hX ht_lt
      have hμt_m := (stronglyMeasurable_sampleMeanPrefix hX t).measurable.mono
        (ℱ.mono ht_lt.le) le_rfl
      have harg : Measurable[ℱ k] (fun ω ↦ s * lam t ω * (X t ω - μ) -
          4 * psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2) :=
        ((measurable_const.mul hlam_m).mul (hXt_m.sub_const μ)).sub
          ((measurable_const.mul (measurable_psiE hlam_m)).mul ((hXt_m.sub hμt_m).pow_const 2))
      simpa only [prplPayoff_def] using harg.exp
  have hM_nn : ∀ k ω, 0 ≤ M k ω := fun k ω ↦
    Finset.prod_nonneg fun t _ ↦ by rw [prplPayoff_def]; exact (Real.exp_pos _).le
  have hM_bdd : ∀ k, ∀ᵐ ω ∂P, ‖M k ω‖ ≤ Real.exp k := fun k ↦ by
    induction k with
    | zero => exact Eventually.of_forall fun ω ↦ by simp [M]
    | succ k ih =>
      filter_upwards [ih, hX01 k] with ω hk hXk
      have hfac := prplPayoff_le_exp_one (muhat := sampleMeanPrefix X k ω)
        hs hXk hμ_mem (hlam0 k ω) ((hlam_le k ω).trans_lt hc1)
      rw [Real.norm_of_nonneg (hM_nn (k + 1) ω)]
      change (∏ t ∈ Finset.range (k + 1),
        prplPayoff s (lam t ω) (X t ω) (sampleMeanPrefix X t ω) μ) ≤ Real.exp (k + 1 : ℕ)
      rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, Real.exp_add]
      rw [Real.norm_of_nonneg (hM_nn k ω)] at hk
      exact mul_le_mul hk hfac (by rw [prplPayoff_def]; exact (Real.exp_pos _).le)
        (Real.exp_nonneg _)
  have hM_int : ∀ k, Integrable (M k) P := fun k ↦
    Integrable.of_bound ((hM_meas k).mono (ℱ.le k) le_rfl).aestronglyMeasurable
      (Real.exp k) (hM_bdd k)
  have hind : ∀ k, ∫ ω, M k ω ∂P ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp [M, integral_const, probReal_univ]
    | succ k ih =>
      let A : Ω → ℝ := fun ω ↦ Real.exp (s * lam k ω * (sampleMeanPrefix X k ω - μ))
      let F₁ : Ω → ℝ := fun ω ↦ M k ω * A ω * (1 - s * lam k ω * sampleMeanPrefix X k ω)
      let F₂ : Ω → ℝ := fun ω ↦ M k ω * A ω * s * lam k ω
      have hA_m : Measurable[ℱ k] A := ((measurable_const.mul (hlam_sm k).measurable).mul
        ((stronglyMeasurable_sampleMeanPrefix hX k).measurable.sub_const μ)).exp
      have hF1_m : Measurable[ℱ k] F₁ :=
        ((hM_meas k).mul hA_m).mul (measurable_const.sub ((measurable_const.mul
          (hlam_sm k).measurable).mul (stronglyMeasurable_sampleMeanPrefix hX k).measurable))
      have hF2_m : Measurable[ℱ k] F₂ :=
        (((hM_meas k).mul hA_m).mul measurable_const).mul (hlam_sm k).measurable
      have hA_bdd : ∀ᵐ ω ∂P, |A ω| ≤ Real.exp 1 := by
        filter_upwards [hae_all] with ω hω
        have hmuhat := sampleMeanPrefix_mem_Icc hω k
        have hlam_1 : lam k ω ≤ 1 := (hlam_le k ω).trans hc1.le
        rw [abs_of_pos (Real.exp_pos _)]; refine Real.exp_le_exp.mpr ?_
        rcases hs with rfl | rfl <;> nlinarith [hmuhat.1, hmuhat.2, hμ_mem.1, hμ_mem.2, hlam0 k ω]
      have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      have hF1_int : Integrable F₁ P := by
        refine Integrable.of_bound ((hF1_m.mono (ℱ.le k) le_rfl).aestronglyMeasurable)
          (Real.exp k * Real.exp 1 * 2) ?_
        filter_upwards [hM_bdd k, hA_bdd, hae_all] with ω hMk hAω hω
        have hmuhat := sampleMeanPrefix_mem_Icc hω k
        have hlam_1 : lam k ω ≤ 1 := (hlam_le k ω).trans hc1.le
        have h3 : |1 - s * lam k ω * sampleMeanPrefix X k ω| ≤ 2 := by
          rw [abs_le]; rcases hs with rfl | rfl <;> constructor <;>
            nlinarith [hmuhat.1, hmuhat.2, hlam0 k ω]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, ← Real.norm_eq_abs (M k ω)]
        exact mul_le_mul (mul_le_mul hMk hAω (abs_nonneg _) (Real.exp_nonneg _)) h3
          (abs_nonneg _) (by positivity)
      have hF2_bnd : ∀ᵐ ω ∂P, |F₂ ω| ≤ Real.exp k * Real.exp 1 := by
        filter_upwards [hM_bdd k, hA_bdd] with ω hMk hAω
        have hlam_abs : |s * lam k ω| ≤ 1 := by
          rw [abs_mul, hs1, one_mul, abs_of_nonneg (hlam0 k ω)]; exact (hlam_le k ω).trans hc1.le
        have hrew : |F₂ ω| = |M k ω| * |A ω| * |s * lam k ω| := by
          dsimp [F₂]; rw [mul_assoc (M k ω * A ω) s (lam k ω), abs_mul, abs_mul]
        rw [hrew, ← Real.norm_eq_abs (M k ω)]
        exact (mul_le_mul (mul_le_mul hMk hAω (abs_nonneg _) (Real.exp_nonneg _)) hlam_abs
          (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hF2_int : Integrable F₂ P := Integrable.of_bound
        ((hF2_m.mono (ℱ.le k) le_rfl).aestronglyMeasurable) (Real.exp k * Real.exp 1) hF2_bnd
      have hF2X_int : Integrable (fun ω ↦ F₂ ω * X k ω) P := by
        refine Integrable.of_bound
          (((hF2_m.mono (ℱ.le k) le_rfl).mul (hX k)).aestronglyMeasurable)
          (Real.exp k * Real.exp 1) ?_
        filter_upwards [hF2_bnd, hX01 k] with ω hF2ω hXk
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul hF2ω (by rw [abs_of_nonneg hXk.1]; exact hXk.2)
          (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hF2_ind : IndepFun F₂ (X k) P :=
        indep_of_indep_of_le_left (hindep.indep_prefixFiltration hX k) hF2_m.comap_le
      have hint_prod : ∫ ω, F₂ ω * X k ω ∂P = (∫ ω, F₂ ω ∂P) * μ := by
        change ∫ ω, F₂ ω * X k ω ∂P = (∫ ω, F₂ ω ∂P) * ∫ x, X 0 x ∂P
        rw [← (hident k).integral_eq]
        exact hF2_ind.integral_mul_eq_mul_integral
          (hF2_m.mono (ℱ.le k) le_rfl).aestronglyMeasurable (hX k).aestronglyMeasurable
      have hstep1 : M (k + 1) ≤ᵐ[P] fun ω ↦ F₁ ω + F₂ ω * X k ω := by
        filter_upwards [hae_all] with ω hω
        have hpt := prplPayoff_le_exp_mul_linear (μ := μ) hs (hω k)
          (sampleMeanPrefix_mem_Icc hω k) (hlam0 k ω) ((hlam_le k ω).trans_lt hc1)
        have hsucc : M (k + 1) ω =
            M k ω * prplPayoff s (lam k ω) (X k ω) (sampleMeanPrefix X k ω) μ :=
          Finset.prod_range_succ _ k
        have hrew : M k ω * (A ω * (1 + s * lam k ω * (X k ω - sampleMeanPrefix X k ω))) =
            F₁ ω + F₂ ω * X k ω := by dsimp [A, F₁, F₂]; ring
        exact hsucc ▸ hrew ▸ mul_le_mul_of_nonneg_left hpt (hM_nn k ω)
      have hstep2 : (fun ω ↦ F₁ ω + F₂ ω * μ) ≤ᵐ[P] M k := Eventually.of_forall fun ω ↦ by
        have hrew : F₁ ω + F₂ ω * μ =
            M k ω * (A ω * (1 + s * lam k ω * (μ - sampleMeanPrefix X k ω))) := by
          dsimp [A, F₁, F₂]; ring
        have hexp : A ω * (1 + s * lam k ω * (μ - sampleMeanPrefix X k ω)) ≤ 1 := by
          have h1 : 1 + s * lam k ω * (μ - sampleMeanPrefix X k ω) ≤
              Real.exp (s * lam k ω * (μ - sampleMeanPrefix X k ω)) := by
            simpa [add_comm] using
              Real.add_one_le_exp (s * lam k ω * (μ - sampleMeanPrefix X k ω))
          calc A ω * (1 + s * lam k ω * (μ - sampleMeanPrefix X k ω))
              ≤ Real.exp (s * lam k ω * (sampleMeanPrefix X k ω - μ)) *
                  Real.exp (s * lam k ω * (μ - sampleMeanPrefix X k ω)) :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
            _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        change F₁ ω + F₂ ω * μ ≤ M k ω
        rw [hrew]; exact (mul_le_mul_of_nonneg_left hexp (hM_nn k ω)).trans_eq (mul_one _)
      calc ∫ ω, M (k + 1) ω ∂P
          ≤ ∫ ω, (F₁ ω + F₂ ω * X k ω) ∂P :=
            integral_mono_ae (hM_int (k + 1)) (hF1_int.add hF2X_int) hstep1
        _ = ∫ ω, F₁ ω ∂P + ∫ ω, F₂ ω * μ ∂P := by
            rw [integral_add hF1_int hF2X_int, hint_prod, integral_mul_const]
        _ = ∫ ω, (F₁ ω + F₂ ω * μ) ∂P := (integral_add hF1_int (hF2_int.mul_const μ)).symm
        _ ≤ ∫ ω, M k ω ∂P :=
            integral_mono_ae (hF1_int.add (hF2_int.mul_const μ)) (hM_int k) hstep2
        _ ≤ 1 := ih
  exact hind n

/-- Finite-sample validity (`fact:eb-ci`) of the truncated PrPl-EB confidence interval
`prplCI X (prplBetTrunc X c α n) α n` for `n ≥ 1`, `c ∈ (0, 1)`, and `α ∈ (0, 1]`. -/
theorem isConfidenceInterval_prplCI_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    IsConfidenceInterval P X hX n (prplCI X (prplBetTrunc X c α n) α n) (∫ x, X 0 x ∂P) α := by
  set ℱ := prefixFiltration X hX
  set lam := prplBetTrunc X c α n
  set μ : ℝ := ∫ x, X 0 x ∂P
  have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 := integral_mem_Icc_of_ae_mem_Icc (hX 0) (hX01 0)
  have hlam_sm : ∀ t, StronglyMeasurable[ℱ t] (lam t) := stronglyMeasurable_prplBetTrunc hX c α n
  have hlam0 : ∀ t ω, 0 ≤ lam t ω := fun t ω ↦ prplBetTrunc_nonneg X hc0.le α n t ω
  have hlam_le : ∀ t ω, lam t ω ≤ c := fun t ω ↦ prplBetTrunc_le X c α n t ω
  have hsum_pos : ∀ ω, 0 < ∑ t ∈ Finset.range n, lam t ω := fun ω ↦ by
    have hlog : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h0_pos : 0 < lam 0 ω := by
      rw [show lam 0 ω = min c (prplBet X α n 0 ω) from prplBetTrunc_def X c α n 0 ω, prplBet_def]
      exact lt_min hc0 (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog)
        (mul_pos hn_pos (predVar_pos X 0 ω))))
    exact Finset.sum_pos' (fun t _ ↦ hlam0 t ω) ⟨0, Finset.mem_range.mpr hn, h0_pos⟩
  have hmean_m : Measurable[ℱ n] (prplMean X lam n) := by
    have heq : prplMean X lam n =
        fun ω ↦ (∑ t ∈ Finset.range n, lam t ω * X t ω) / ∑ t ∈ Finset.range n, lam t ω := by
      ext ω; exact prplMean_def X lam n ω
    exact heq ▸ (Finset.measurable_sum (Finset.range n) fun t ht ↦
      ((hlam_sm t).measurable.mono (ℱ.mono (Finset.mem_range.mp ht).le) le_rfl).mul
        (measurable_prefixFiltration_of_lt X hX (Finset.mem_range.mp ht))).div
      (Finset.measurable_sum (Finset.range n) fun t ht ↦
        (hlam_sm t).measurable.mono (ℱ.mono (Finset.mem_range.mp ht).le) le_rfl)
  have hwidth_m : Measurable[ℱ n] (prplWidth X lam α n) := by
    have heq : prplWidth X lam α n = fun ω ↦
        2 * (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n,
          psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2) /
          ∑ t ∈ Finset.range n, lam t ω := by ext ω; exact prplWidth_def X lam α n ω
    refine heq ▸ (measurable_const.mul (measurable_const.add (measurable_const.mul
      (Finset.measurable_sum (Finset.range n) fun t ht ↦ ?_)))).div
      (Finset.measurable_sum (Finset.range n) fun t ht ↦
        (hlam_sm t).measurable.mono (ℱ.mono (Finset.mem_range.mp ht).le) le_rfl)
    have ht_lt : t < n := Finset.mem_range.mp ht
    exact (measurable_psiE ((hlam_sm t).measurable.mono (ℱ.mono ht_lt.le) le_rfl)).mul
      (((measurable_prefixFiltration_of_lt X hX ht_lt).sub
        ((stronglyMeasurable_sampleMeanPrefix hX t).measurable.mono (ℱ.mono ht_lt.le)
          le_rfl)).pow_const 2)
  have hmeas_mem : ∀ m : ℝ, MeasurableSet[ℱ n] {ω | m ∈ prplCI X lam α n ω} := fun m ↦ by
    have heq : {ω | m ∈ prplCI X lam α n ω} =
        {ω | prplMean X lam n ω - prplWidth X lam α n ω / 2 ≤ m} ∩
          {ω | m ≤ prplMean X lam n ω + prplWidth X lam α n ω / 2} := by
      ext ω; simp [prplCI_def]
    exact heq ▸ (measurableSet_le (hmean_m.sub (hwidth_m.div_const 2)) measurable_const).inter
      (measurableSet_le measurable_const (hmean_m.add (hwidth_m.div_const 2)))
  rw [isConfidenceInterval_iff]; refine ⟨hmeas_mem, ?_⟩
  let W : ℝ → Ω → ℝ := fun s ω ↦
    ∏ t ∈ Finset.range n, prplPayoff s (lam t ω) (X t ω) (sampleMeanPrefix X t ω) μ
  have hW_tail : ∀ s, s = 1 ∨ s = -1 → P.real {ω | 2 / α ≤ W s ω} ≤ α / 2 := fun s hs ↦ by
    have hW_meas : Measurable (W s) := Finset.measurable_prod (Finset.range n) fun t _ ↦ by
      have hlam_t := (hlam_sm t).measurable.mono (ℱ.le t) le_rfl
      have hμt := (stronglyMeasurable_sampleMeanPrefix hX t).measurable.mono (ℱ.le t) le_rfl
      have harg : Measurable (fun ω ↦ s * lam t ω * (X t ω - μ) -
          4 * psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2) :=
        ((measurable_const.mul hlam_t).mul ((hX t).sub_const μ)).sub
          ((measurable_const.mul (measurable_psiE hlam_t)).mul (((hX t).sub hμt).pow_const 2))
      simpa only [prplPayoff_def] using harg.exp
    have hW_nn : ∀ ω, 0 ≤ W s ω := fun ω ↦
      Finset.prod_nonneg fun t _ ↦ by rw [prplPayoff_def]; exact (Real.exp_pos _).le
    have hW_int : Integrable (W s) P := by
      refine Integrable.of_bound hW_meas.aestronglyMeasurable (Real.exp n) ?_
      filter_upwards [ae_all_iff.mpr hX01] with ω hω
      rw [Real.norm_of_nonneg (hW_nn ω)]
      refine (Finset.prod_le_prod₀ (fun t _ ↦ by rw [prplPayoff_def]; exact (Real.exp_pos _).le)
        fun t _ ↦ prplPayoff_le_exp_one hs (hω t) hμ_mem (hlam0 t ω)
          ((hlam_le t ω).trans_lt hc1)).trans_eq ?_
      rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul, mul_one]
    have hmarkov : (2 / α) * P.real {ω | 2 / α ≤ W s ω} ≤ ∫ ω, W s ω ∂P :=
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hW_nn) hW_int (2 / α)
    have hexp : ∫ ω, W s ω ∂P ≤ 1 := integral_prod_prplPayoff_le_one hX hindep hident hX01
      hlam_sm hlam0 ⟨c, hc1, hlam_le⟩ hs n
    have h2α : (0 : ℝ) < 2 / α := by positivity
    calc P.real {ω | 2 / α ≤ W s ω}
        ≤ (∫ ω, W s ω ∂P) / (2 / α) := (le_div_iff₀' h2α).mpr hmarkov
      _ ≤ 1 / (2 / α) := div_le_div_of_nonneg_right hexp h2α.le
      _ = α / 2 := by field_simp [hα0.ne']
  have hsub : {ω | μ ∉ prplCI X lam α n ω} ⊆ {ω | 2 / α ≤ W 1 ω} ∪ {ω | 2 / α ≤ W (-1) ω} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hmem_eq : μ ∈ {m ∈ Set.Icc (0 : ℝ) 1 |
          (∏ t ∈ Finset.range n, prplPayoff 1 (lam t ω) (X t ω) (sampleMeanPrefix X t ω) m) <
            2 / α} ∩
        {m ∈ Set.Icc (0 : ℝ) 1 |
          (∏ t ∈ Finset.range n, prplPayoff (-1) (lam t ω) (X t ω) (sampleMeanPrefix X t ω) m) <
            2 / α} :=
      ⟨⟨hμ_mem, hnot.1⟩, ⟨hμ_mem, hnot.2⟩⟩
    rw [prplPayoff_eq_prplCI_Ioo X lam hα0 ω (hsum_pos ω)] at hmem_eq
    change μ ∉ prplCI X lam α n ω at hω
    rw [prplCI_def] at hω
    exact hω ⟨hmem_eq.2.1.le, hmem_eq.2.2.le⟩
  have hnot_le : P.real {ω | μ ∉ prplCI X lam α n ω} ≤ α :=
    (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add (hW_tail 1 (Or.inl rfl)) (hW_tail (-1) (Or.inr rfl))).trans_eq (add_halves α)))
  have hprob_compl := measureReal_add_measureReal_compl (μ := P) ((ℱ.le n) _ (hmeas_mem μ))
  rw [probReal_univ] at hprob_compl
  change P.real {ω | μ ∈ prplCI X lam α n ω} +
      P.real {ω | μ ∉ prplCI X lam α n ω} = 1 at hprob_compl
  linarith

private lemma prplWidth_lim_eq {L s2 : ℝ} (hL : 0 < L) (hs2 : 0 < s2) :
    2 * (L + L) / Real.sqrt (2 * L / s2) = 2 * Real.sqrt s2 * Real.sqrt (2 * L) := by
  have hsq : Real.sqrt (2 * L) * Real.sqrt (2 * L) = 2 * L := Real.mul_self_sqrt (by positivity)
  have hne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos two_pos hL)).ne'
  rw [Real.sqrt_div (by positivity), div_div_eq_mul_div]; field_simp [hne]; linarith [hsq]

/-- Limiting width of the truncated PrPl-EB width `prplWidth` (`fact:eb-ci`):
`firstOrderWidth = 2 * √(Var(X₀)) * √(2 log(2/α))` a.s. for all `[0, 1]` i.i.d. `X`,
`c ∈ (0, 1)`, and `α ∈ (0, 1]`. -/
theorem firstOrderWidth_prplWidth_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    firstOrderWidth (fun n ω ↦ prplWidth X (prplBetTrunc X c α n) α n ω) =ᵐ[P] fun _ ↦
      ((2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (2 / α)) : ℝ) : EReal) := by
  have hL2 : MemLp (X 0) 2 P := memLp_two_of_ae_mem_Icc (hX 0) (hX01 0)
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  rcases (variance_nonneg (X 0) P).eq_or_lt with hvar0 | hvar_pos
  · rw [← hvar0, Real.sqrt_zero, mul_zero, zero_mul]
    set μ : ℝ := ∫ x, X 0 x ∂P
    have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 := integral_mem_Icc_of_ae_mem_Icc (hX 0) (hX01 0)
    have h0_eq := ae_eq_integral_of_variance_eq_zero hL2 hvar0.symm
    have hk_eq : ∀ k, ∀ᵐ ω ∂P, X k ω = μ := fun k ↦ by
      have hm : MeasurableSet ({x : ℝ | x ≠ μ}) := (measurableSet_singleton μ).compl
      exact ae_iff.mpr (by
        change P (X k ⁻¹' {x | x ≠ μ}) = 0
        rw [← Measure.map_apply (hX k) hm, (hident k).map_eq, Measure.map_apply (hX 0) hm]
        exact ae_iff.mp h0_eq)
    filter_upwards [ae_all_iff.mpr hk_eq, ae_all_iff.mpr hX01] with ω hXeq _
    refine firstOrderWidth_of_tendsto ?_
    let δ₀ : ℝ := min c (Real.sqrt (Real.log (2 / α) / 3))
    have hδ₀_pos : 0 < δ₀ := lt_min hc0 (Real.sqrt_pos.mpr (div_pos hlog_pos (by norm_num)))
    let C₀ : ℝ := 4 * (Real.log (2 / α) + (-Real.log (1 - c))) / δ₀
    have hzero : Tendsto (fun n : ℕ ↦ C₀ / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (eventually_atTop.mpr ⟨1, fun n _ ↦ mul_nonneg (Real.sqrt_nonneg _)
        (prplWidth_nonneg X _ hα0 hα1 (fun _ _ ω' ↦ prplBetTrunc_nonneg X hc0.le α n _ ω')
          (fun _ _ ω' ↦ (prplBetTrunc_le X c α n _ ω').trans_lt hc1) ω)⟩)
      (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hmean_eq : ∀ i, i ≠ 0 → sampleMeanPrefix X i ω = μ := fun i hi ↦ by
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
      rw [sampleMeanPrefix_apply]
      calc (∑ j ∈ Finset.range i, X j ω) / i = (∑ _j ∈ Finset.range i, μ) / i := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ hXeq j
        _ = μ := by simp [hi_pos.ne']
    have hnum_le : 2 * (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n,
        psiE (prplBetTrunc X c α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2) ≤
        2 * (Real.log (2 / α) + (-Real.log (1 - c))) := by
      gcongr
      rw [Finset.sum_eq_single 0 (fun t _ ht0 ↦ by
        rw [hXeq t, hmean_eq t ht0, sub_self, sq, mul_zero, mul_zero])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)]
      have hsq0 : (X 0 ω - sampleMeanPrefix X 0 ω) ^ 2 ≤ 1 := by
        rw [sampleMeanPrefix_zero, sub_zero, hXeq 0]; nlinarith [hμ_mem.1, hμ_mem.2]
      have hpsi_le : 4 * psiE (prplBetTrunc X c α n 0 ω) ≤ -Real.log (1 - c) := by
        have hlam0 := prplBetTrunc_nonneg X hc0.le α n 0 ω
        have hlam_c := prplBetTrunc_le X c α n 0 ω
        have hlog_le := Real.log_le_log (sub_pos.mpr hc1) (sub_le_sub_left hlam_c 1)
        rw [psiE_def]; linarith
      calc 4 * (psiE (prplBetTrunc X c α n 0 ω) * (X 0 ω - sampleMeanPrefix X 0 ω) ^ 2)
          ≤ 4 * (psiE (prplBetTrunc X c α n 0 ω) * 1) := by
            gcongr; exact psiE_nonneg ((prplBetTrunc_le X c α n 0 ω).trans_lt hc1)
        _ = 4 * psiE (prplBetTrunc X c α n 0 ω) := by ring
        _ ≤ -Real.log (1 - c) := hpsi_le
    have hden_ge : (n : ℝ) / 2 * δ₀ ≤ ∑ t ∈ Finset.range n, prplBetTrunc X c α n t ω := by
      have hterm_ge : ∀ t ∈ Finset.Ico (n / 2) n, δ₀ ≤ prplBetTrunc X c α n t ω := fun t ht ↦ by
        have ht_ge : n / 2 ≤ t := (Finset.mem_Ico.mp ht).1
        have ht1 : 1 ≤ t := by omega
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
        have h3t : (n : ℝ) ≤ 3 * t := by exact_mod_cast (by omega : n ≤ 3 * t)
        have hpv : predVar X t ω ≤ 2 / t := by
          rw [predVar_def, ite_eq_right_iff.mpr (by omega)]
          refine div_le_div_of_nonneg_right ?_ ht_pos.le
          rw [Finset.sum_eq_single 0 (fun i _ hi0 ↦ by
            rw [hXeq i, hmean_eq i hi0, sub_self, sq, mul_zero])
            (fun h0 ↦ absurd (Finset.mem_range.mpr ht1) h0), sampleMeanPrefix_zero, hXeq 0]
          nlinarith [hμ_mem.1, hμ_mem.2]
        have hnpv : (n : ℝ) * predVar X t ω ≤ 6 := by
          calc (n : ℝ) * predVar X t ω
              ≤ (n : ℝ) * (2 / t) := mul_le_mul_of_nonneg_left hpv hn_pos.le
            _ ≤ (3 * t) * (2 / t) := mul_le_mul_of_nonneg_right h3t (by positivity)
            _ = 6 := by field_simp [ht_pos.ne']; norm_num
        have hbet_ge : Real.sqrt (Real.log (2 / α) / 3) ≤ prplBet X α n t ω := by
          rw [prplBet_def, show Real.log (2 / α) / 3 = 2 * Real.log (2 / α) / 6 by ring]
          exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity)
            (mul_pos hn_pos (predVar_pos X t ω)) hnpv)
        rw [prplBetTrunc_def]
        exact le_min (min_le_left _ _) ((min_le_right _ _).trans hbet_ge)
      have hcard_ge : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
        have hcast : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
        linarith
      calc (n : ℝ) / 2 * δ₀
          ≤ ((n - n / 2 : ℕ) : ℝ) * δ₀ := mul_le_mul_of_nonneg_right hcard_ge hδ₀_pos.le
        _ = ∑ _t ∈ Finset.Ico (n / 2) n, δ₀ := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.Ico (n / 2) n, prplBetTrunc X c α n t ω := Finset.sum_le_sum hterm_ge
        _ ≤ ∑ t ∈ Finset.range n, prplBetTrunc X c α n t ω :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
              fun t _ _ ↦ prplBetTrunc_nonneg X hc0.le α n t ω
    have hden_pos : 0 < (n : ℝ) / 2 * δ₀ := by positivity
    have hlog_neg_pos : 0 ≤ -Real.log (1 - c) :=
      neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hc1).le (by linarith))
    rw [prplWidth_def]
    calc Real.sqrt n * (2 * (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n,
            psiE (prplBetTrunc X c α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2) /
          ∑ t ∈ Finset.range n, prplBetTrunc X c α n t ω)
        ≤ Real.sqrt n * (2 * (Real.log (2 / α) + (-Real.log (1 - c))) / ((n : ℝ) / 2 * δ₀)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) hnum_le hden_pos hden_ge) hsqrt_pos.le
      _ = Real.sqrt n * C₀ / n := by dsimp [C₀]; ring
      _ = (Real.sqrt n * C₀) / (Real.sqrt n * Real.sqrt n) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = C₀ / Real.sqrt n := by rw [mul_div_mul_left _ _ hsqrt_pos.ne']
  · filter_upwards [det_prplBet_limits_ae hX hindep hident hL2 hvar_pos hc0 hc1 hα0 hα1] with ω hω
    refine firstOrderWidth_of_tendsto ?_
    have hnum := ((tendsto_const_nhds (x := Real.log (2 / α))).add hω.2.2.2).const_mul 2
    have hden : Tendsto (fun n : ℕ ↦ (1 / Real.sqrt n) * ∑ t ∈ Finset.range n,
        prplBetTrunc X c α n t ω) atTop
        (𝓝 (Real.sqrt (2 * Real.log (2 / α) / variance (X 0) P))) := by
      refine hω.2.1.congr' (hω.1.mono fun n hn ↦ ?_)
      dsimp only; congr 1; exact Finset.sum_congr rfl fun t _ ↦ (hn t).symm
    have hden_pos : 0 < Real.sqrt (2 * Real.log (2 / α) / variance (X 0) P) :=
      Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog_pos) hvar_pos)
    have hq := hnum.div hden hden_pos.ne'
    rw [prplWidth_lim_eq hlog_pos hvar_pos] at hq
    refine hq.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    simp only [Pi.div_apply]; rw [prplWidth_def]; field_simp [hsqrt_ne]

/-- The first-order limiting width of `prplCI X (prplBetTrunc X c α n) α n` equals
`2 √(Var(X₀)) √(2 log(2/α))` almost surely (`fact:eb-ci`). -/
theorem firstOrderWidth_prplCI_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    firstOrderWidth (fun n ω ↦ ciWidth (prplCI X (prplBetTrunc X c α n) α n ω)) =ᵐ[P] fun _ ↦
      ((2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (2 / α)) : ℝ) : EReal) := by
  filter_upwards [firstOrderWidth_prplWidth_trunc hX hindep hident hX01 hc0 hc1 hα0 hα1] with ω hω
  rw [← hω, firstOrderWidth_def, firstOrderWidth_def]
  refine Filter.limsup_congr (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  rw [ciWidth_prplCI X _ hα0 hα1 (fun _ _ ω' ↦ prplBetTrunc_nonneg X hc0.le α n _ ω')
    (fun _ _ ω' ↦ (prplBetTrunc_le X c α n _ ω').trans_lt hc1) ω]

/-- Limiting width of the untruncated PrPl-EB width `prplWidth` when `Var(X₀) > 0`. -/
theorem firstOrderWidth_prplWidth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    firstOrderWidth (fun n ω ↦ prplWidth X (prplBet X α n) α n ω) =ᵐ[P] fun _ ↦
      ((2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (2 / α)) : ℝ) : EReal) := by
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  filter_upwards [det_prplBet_limits_ae hX hindep hident hL2 hvar
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα0 hα1] with ω hω
  refine firstOrderWidth_of_tendsto ?_
  have h4sum : Tendsto (fun n : ℕ ↦ 4 * ∑ t ∈ Finset.range n,
      psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2)
      atTop (𝓝 (Real.log (2 / α))) := by
    refine hω.2.2.2.congr' (hω.1.mono fun n hn ↦ ?_)
    dsimp only; congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [hn t]
  have hnum := ((tendsto_const_nhds (x := Real.log (2 / α))).add h4sum).const_mul 2
  have hden_pos : 0 < Real.sqrt (2 * Real.log (2 / α) / variance (X 0) P) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog_pos) hvar)
  have hq := hnum.div hω.2.1 hden_pos.ne'
  rw [prplWidth_lim_eq hlog_pos hvar] at hq
  refine hq.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  simp only [Pi.div_apply]; rw [prplWidth_def]; field_simp [hsqrt_ne]

/-- Limiting width of `prplCI X (prplBet X α n) α n` when `Var(X₀) > 0`. -/
theorem firstOrderWidth_prplCI {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    firstOrderWidth (fun n ω ↦ ciWidth (prplCI X (prplBet X α n) α n ω)) =ᵐ[P] fun _ ↦
      ((2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (2 / α)) : ℝ) : EReal) := by
  have hL : 0 < 2 * Real.log (2 / α) :=
    mul_pos two_pos (Real.log_pos ((one_lt_div hα0).mpr (by linarith)))
  filter_upwards [firstOrderWidth_prplWidth hX hindep hident hL2 hvar hα0 hα1,
    predVar_tendsto_variance_ae hX hindep hident hL2] with ω hω hv
  obtain ⟨_, _, _, heq⟩ := det_eventually_bet_le (fun t ↦ predVar_pos X t ω) hv hvar hL
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← hω, firstOrderWidth_def, firstOrderWidth_def]
  refine Filter.limsup_congr (heq.mono fun n hn ↦ ?_)
  have hwidth_nn : 0 ≤ prplWidth X (prplBet X α n) α n ω := by
    rw [prplWidth_def]
    have hlog_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
    have hsum_lam : 0 ≤ ∑ t ∈ Finset.range n, prplBet X α n t ω :=
      Finset.sum_nonneg fun t _ ↦ prplBet_nonneg X α n t ω
    have hsum_psi : 0 ≤ ∑ t ∈ Finset.range n,
        psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (psiE_nonneg (by
        rw [prplBet_def]; exact (hn t).trans_lt (by norm_num))) (sq_nonneg _)
    positivity
  have hci : ciWidth (prplCI X (prplBet X α n) α n ω) = prplWidth X (prplBet X α n) α n ω := by
    rw [prplCI_def, ciWidth_Icc (by linarith)]; ring
  rw [hci]

end Papers.arxiv_2310_01547
