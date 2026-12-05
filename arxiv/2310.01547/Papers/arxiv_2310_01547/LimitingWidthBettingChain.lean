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

public import Papers.arxiv_2310_01547.LimitingWidthBetting

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Betting CI Band Enclosure, Theorem 1, and Ordering Chain (arXiv:2310.01547, §2.1, §3, App. B)

Formalizes Appendix B.3 (`lemma:betting-CI-3`), Theorem 1 (`prop:betting-CI-vs-EB-CI`), and the
§2.1 first-order CI ordering chain (`=_γ`, `<_γ`, `≤_γ`) from Shekhar and Ramdas (2023,
arXiv:2310.01547v1):
- Almost-sure finiteness of the band-enclosure threshold `fanThresholdTime`, inclusion
  `bettingCI ⊆ fanCI ⊆ bandCI`, and uniform quadratic approximation on `bandCI`
  (`lemma_betting_CI_3`, `lemma_betting_CI_3_trunc`).
- Theorem 1 (`bettingCI_vs_ebCI`, `bettingCI_vs_ebCI_trunc`): the symmetric betting CI with
  PrPl-EB bets has first-order limiting width at most `prplCI` (and `2 σ √(2 log(2/α))`) almost
  surely, covering both positive-variance observations and zero-variance degenerate laws.
- The §2.1 ordering chain comparing betting, PrPl-EB, Bernstein, MP-EB, and Hoeffding CIs.

## Source correspondence

* `lemma:betting-CI-3`: `bandCI`, `fanThresholdTime`, `lemma_betting_CI_3`,
  `lemma_betting_CI_3_trunc`.
* `prop:betting-CI-vs-EB-CI` (Theorem 1): `bettingCI_vs_ebCI`, `bettingCI_vs_ebCI_trunc`.
* Ordering chain (`newMain.tex:70-73`, `145-156`): `gammaEq_prpl_bernstein`,
  `gammaEq_prpl_bernstein_trunc`, `gammaLe_bernstein_hoeffding`, `gammaLt_bernstein_hoeffding`,
  `gammaLt_bernstein_mpeb`, `gammaLt_prpl_mpeb`, `gammaLt_prpl_mpeb_trunc`,
  `gammaLe_betting_prpl`, `gammaLe_betting_prpl_trunc`, `gammaLe_betting_bernstein`,
  `gammaLe_betting_bernstein_trunc`, `gammaLt_betting_mpeb`, `gammaLt_betting_mpeb_trunc`,
  `gammaLt_mpeb_hoeffding`, `gammaLt_betting_hoeffding`, `gammaLt_betting_hoeffding_trunc`.

## Formalization notes

* `newMain.tex:136`, `698`, `704` write untruncated `λ_{t,n}`, which exceeds `1` when `σ² = 0`
  or `n` is small (`def:betting-CI-def` requires `|λ| ≤ 1`); we prove Theorem 1 both for truncated
  `prplBetTrunc` (`σ² ≥ 0`) and untruncated `prplBet` (`σ² > 0`, where truncation vanishes a.s.).
* `newMain.tex:764` writes `{N ≥ n}` for `{n ≥ N}`; `newMain.tex:153` claims Bernstein `<_γ`
  Hoeffding for all `σ`, whereas equality holds at maximum variance `σ = 1/2` (`gammaLe` for
  `σ ≤ 1/2`, strict `gammaLt` for `σ < 1/2`); `newMain.tex:795`, `797`, `819` repeat the
  `√(log(2/α))` vs `log(2/α)` typo repaired in `LimitingWidth`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset ProbabilityTheory

namespace Papers.arxiv_2310_01547

/-! ### 0. Auxiliary helpers for band approximation and Theorem 1 -/

private lemma memLp_two_of_ae_mem_Icc' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY01 : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) : MemLp Y 2 P :=
  MemLp.of_bound hY.aestronglyMeasurable 1
    (hY01.mono fun _ hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2)

private lemma psiE_le_sq_div {lam c : ℝ} (h0 : 0 ≤ lam) (hc_le : lam ≤ c) (hc1 : c < 1) :
    4 * psiE lam ≤ lam ^ 2 / (2 * (1 - c)) := by
  have hc1_pos : 0 < 1 - c := sub_pos.mpr hc1
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / (2 * (1 - c))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) lam, HasDerivAt g (t / (1 - t) - t / (1 - c)) t :=
    fun t ht ↦ by
      have ht1 : 1 - t ≠ 0 := by linarith [(Set.mem_Icc.mp ht).2, hc_le, hc1]
      refine (((((hasDerivAt_id t).const_sub (1 : ℝ)).log ht1).neg.fun_sub
        (hasDerivAt_id t)).fun_sub ((hasDerivAt_pow 2 t).div_const (2 * (1 - c)))).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [ht1, hc1_pos.ne']; ring
  have hanti : AntitoneOn g (Set.Icc 0 lam) := antitoneOn_of_deriv_nonpos (convex_Icc 0 lam)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv, sub_nonpos]
      exact div_le_div_of_nonneg_left (Set.mem_Ioo.mp ht).1.le hc1_pos
        (by linarith [(Set.mem_Ioo.mp ht).2, hc_le])
  have hg : g lam ≤ 0 := (show g 0 = 0 by simp [g]) ▸ hanti ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  dsimp [g] at hg; rw [psiE_def]; linarith

private lemma tendsto_sqrt_log_div_atTop :
    Tendsto (fun t : ℕ ↦ Real.sqrt (Real.log t / t)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  simpa only [Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp (h.comp tendsto_natCast_atTop_atTop)

private lemma cesaro_tendsto_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range n, a t) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢; intro δ hδ
  obtain ⟨N, hN⟩ := ha (δ / 2) (half_pos hδ)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (∑ t ∈ Finset.range N, |a t|) / δ)
  refine ⟨max N (max K 1), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnK : K ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
  have hIco : ∑ t ∈ Finset.Ico N n, |a t| ≤ n * (δ / 2) :=
    (Finset.sum_le_sum (g := fun _ ↦ δ / 2) fun t ht ↦ by
      simpa [Real.dist_eq] using (hN t (Finset.mem_Ico.mp ht).1).le).trans
      (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; gcongr; exact_mod_cast n.sub_le N)
  have hbound : |∑ t ∈ Finset.range n, a t| ≤ (∑ t ∈ Finset.range N, |a t|) + n * (δ / 2) := by
    linarith [Finset.abs_sum_le_sum_abs a (Finset.range n),
      Finset.sum_range_add_sum_Ico (fun t ↦ |a t|) hnN]
  linarith [(div_lt_iff₀ hδ).mp (lt_of_lt_of_le hK (Nat.cast_le.mpr hnK))]

private lemma one_add_sum_le_prod_one_add {n : ℕ} {a : ℕ → ℝ} (ha : ∀ t < n, 0 ≤ a t) :
    1 + ∑ t ∈ Finset.range n, a t ≤ ∏ t ∈ Finset.range n, (1 + a t) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hk := ih fun t ht ↦ ha t (Nat.lt_succ_of_lt ht)
    have hnn : 0 ≤ ∑ t ∈ Finset.range k, a t :=
      Finset.sum_nonneg fun t ht ↦ ha t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))
    nlinarith [ha k (Nat.lt_succ_self k)]

private lemma prplMean_mem_Icc {Ω : Type*} {X lam : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hX01 : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) (hlam0 : ∀ t < n, 0 ≤ lam t ω)
    (hsum : 0 < ∑ t ∈ Finset.range n, lam t ω) :
    prplMean X lam n ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [prplMean_def]
  exact ⟨div_nonneg (Finset.sum_nonneg fun t ht ↦ mul_nonneg (hlam0 t (Finset.mem_range.mp ht))
      (hX01 t (Finset.mem_range.mp ht)).1) hsum.le,
    (div_le_one hsum).mpr (Finset.sum_le_sum fun t ht ↦ mul_le_of_le_one_right
      (hlam0 t (Finset.mem_range.mp ht)) (hX01 t (Finset.mem_range.mp ht)).2)⟩

/-! ### 1. Band enclosure (`lemma:betting-CI-3`) and Theorem 1 (`prop:betting-CI-vs-EB-CI`) -/

/-- Band interval `C̃_n = [μ̃_n ± 2 c₁ / √n]` (`lemma:betting-CI-3`, `newMain.tex:733`). -/
noncomputable def bandCI {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) (σ α : ℝ)
    (n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (prplMean X lam n ω - 2 * bettingLimC1 σ α / Real.sqrt n)
    (prplMean X lam n ω + 2 * bettingLimC1 σ α / Real.sqrt n)

lemma bandCI_def {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) (σ α : ℝ) (n : ℕ) (ω : Ω) :
    bandCI X lam σ α n ω =
      Set.Icc (prplMean X lam n ω - 2 * bettingLimC1 σ α / Real.sqrt n)
        (prplMean X lam n ω + 2 * bettingLimC1 σ α / Real.sqrt n) := by rfl

/-- Threshold time `N` beyond which `|fanCI| ≤ 4 c₁ / √n` (`lemma:betting-CI-3`,
`newMain.tex:737`). -/
noncomputable def fanThresholdTime {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → ℕ → Ω → ℝ)
    (σ α : ℝ) (ω : Ω) : WithTop ℕ := by
  classical
  let S : Set ℕ := {M : ℕ | 1 ≤ M ∧
    ∀ n ≥ M, ciWidth (fanCI X (lam n) α n ω) ≤ 4 * bettingLimC1 σ α / Real.sqrt n}
  exact if h : S.Nonempty then (Nat.find h : WithTop ℕ) else ⊤

lemma fanThresholdTime_lt_top_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → ℕ → Ω → ℝ)
    (σ α : ℝ) (ω : Ω) :
    fanThresholdTime X lam σ α ω < ⊤ ↔
      ∃ M : ℕ, 1 ≤ M ∧
        ∀ n ≥ M, ciWidth (fanCI X (lam n) α n ω) ≤ 4 * bettingLimC1 σ α / Real.sqrt n := by
  classical
  dsimp only [fanThresholdTime]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ WithTop.coe_lt_top _⟩
  · exact ⟨fun hlt ↦ absurd hlt (lt_irrefl _), fun hne ↦ absurd hne h⟩

lemma fanCI_subset_bandCI_of_threshold {Ω : Type*} {X : ℕ → Ω → ℝ} {lam : ℕ → ℕ → Ω → ℝ}
    {σ α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {ω : Ω} {n : ℕ}
    (hle : fanThresholdTime X lam σ α ω ≤ (n : WithTop ℕ))
    (hlam0 : ∀ t < n, 0 ≤ lam n t ω) (hlam1 : ∀ t < n, lam n t ω < 1) :
    1 ≤ n ∧ fanCI X (lam n) α n ω ⊆ bandCI X (lam n) σ α n ω := by
  classical
  dsimp only [fanThresholdTime] at hle
  split_ifs at hle with h
  · obtain ⟨hM1, hM_le⟩ := Nat.find_spec h
    have hMn : Nat.find h ≤ n := WithTop.coe_le_coe.mp hle
    have hci : ciWidth (fanCI X (lam n) α n ω) = 2 * fanHalfWidth (lam n) α n ω :=
      ciWidth_fanCI X (lam n) hα0 hα1 hlam0 hlam1
    have hhw : fanHalfWidth (lam n) α n ω ≤ 2 * bettingLimC1 σ α / Real.sqrt n := calc
      fanHalfWidth (lam n) α n ω = ciWidth (fanCI X (lam n) α n ω) / 2 := by rw [hci]; ring
      _ ≤ (4 * bettingLimC1 σ α / Real.sqrt n) / 2 := by gcongr; exact hM_le n hMn
      _ = 2 * bettingLimC1 σ α / Real.sqrt n := by ring
    refine ⟨hM1.trans hMn, fun m hm ↦ ?_⟩
    rw [fanCI_def] at hm; rw [bandCI_def]
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · exact absurd hle (not_le_of_gt (WithTop.coe_lt_top n))

private lemma psiE_lam_uniform_bound {Ω : Type*} {X : ℕ → Ω → ℝ} {c α δ : ℝ}
    (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    {ω : Ω} (hpred_ge : ∀ t, δ ≤ predVar X t ω)
    (hbet_le : ∀ t, prplBet X α n t ω ≤ c) (t : ℕ) :
    4 * psiE (prplBet X α n t ω) ≤ (Real.log (2 / α) / ((1 - c) * δ)) / (n : ℝ) := by
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : prplBet X α n t ω ^ 2 = 2 * Real.log (2 / α) / ((n : ℝ) * predVar X t ω) := by
    rw [prplBet_def, Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le hlog)
      (mul_nonneg hn_pos.le (predVar_pos X t ω).le))]
  refine (psiE_le_sq_div (prplBet_nonneg X α n t ω) (hbet_le t) hc1).trans ?_
  rw [hsq]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (mul_pos hn_pos hδ) (mul_le_mul_of_nonneg_left (hpred_ge t) hn_pos.le))
    (mul_pos two_pos (sub_pos.mpr hc1)).le).trans_eq ?_
  have hc1_ne : 1 - c ≠ 0 := (sub_pos.mpr hc1).ne'
  field_simp [hn_pos.ne', hδ.ne', hc1_ne]

private lemma quadratic_uniform_bound_on_band {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P,
      (∀ k, X k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      fanThresholdTime X (prplBet X α) (Real.sqrt (variance (X 0) P)) α ω < ⊤ ∧
      fanThresholdTime X (prplBetTrunc X c α) (Real.sqrt (variance (X 0) P)) α ω < ⊤ ∧
      (∀ᶠ n : ℕ in atTop, ∀ t, prplBet X α n t ω ≤ c) ∧
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n → (∀ t, prplBet X α n t ω ≤ c) →
          ∀ m ∈ bandCI X (prplBet X α n) (Real.sqrt (variance (X 0) P)) α n ω,
            4 * ∑ t ∈ Finset.range n,
                psiE (prplBet X α n t ω) * (X t ω - m) ^ 2 ≤
              4 * ∑ t ∈ Finset.range n,
                psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 + err n) := by
  set μ : ℝ := ∫ x, X 0 x ∂P
  set σ2 : ℝ := variance (X 0) P
  set σ : ℝ := Real.sqrt σ2
  have hL2 : MemLp (X 0) 2 P := memLp_two_of_ae_mem_Icc' (hX 0) (hX01 0)
  have hlog : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hL : 0 < 2 * Real.log (2 / α) := mul_pos two_pos hlog
  have hc1_pos : 0 < bettingLimC1 σ α := by
    rw [bettingLimC1_def]; have hσ : 0 < σ := Real.sqrt_pos.mpr hvar; positivity
  have hsum_bc : Summable (fun t : ℕ ↦ P.real (eventE X μ σ2 t)ᶜ) := by
    refine ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 8).of_nonneg_of_le
      (fun _ ↦ measureReal_nonneg) fun t ↦ ?_
    rcases t.eq_zero_or_pos with rfl | ht
    · rw [eventE_zero]; simp
    · exact (lemma_betting_CI_2 hX hindep hident hX01 hvar ht).trans_eq (by ring)
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop, ω ∈ eventE X μ σ2 t := by
    filter_upwards [(borel_cantelli_first P hsum_bc).2] with ω hω
    simpa only [Set.mem_compl_iff, not_not] using hω
  filter_upwards [ae_all_iff.mpr hX01, predVar_tendsto_variance_ae hX hindep hident hL2,
    firstOrderWidth_fanCI hX hindep hident hL2 hvar hα0 hα1,
    firstOrderWidth_fanCI_trunc hX hindep hident hL2 hvar hc0 hc1 hα0 hα1,
    psiE_prplBet_sum_tendsto_ae hX hindep hident hL2 hvar hα0 hα1, hbc]
    with ω hXall hv hfan hfan_t hpsi hE_ev
  obtain ⟨δ, hδ_pos, hδ_le, hbet_ev⟩ :=
    det_eventually_bet_le (fun t ↦ predVar_pos X t ω) hv hvar hL hc0
  have hbet_lt_ev : ∀ᶠ n : ℕ in atTop, ∀ t, prplBet X α n t ω ≤ c :=
    hbet_ev.mono fun n hn t ↦ by rw [prplBet_def]; exact hn t
  have hN_fn : ∀ (w : ℕ → Ω → ℝ),
      firstOrderWidth w ω = ((2 * bettingLimC1 σ α : ℝ) : EReal) →
      ∃ M : ℕ, 1 ≤ M ∧ ∀ n ≥ M, w n ω ≤ 4 * bettingLimC1 σ α / Real.sqrt n := fun w hw ↦ by
    have hlt_top : firstOrderWidth w ω < ((3 * bettingLimC1 σ α : ℝ) : EReal) := by
      rw [hw, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt (firstOrderWidth_def w ω ▸ hlt_top))
    refine ⟨max M 1, le_max_right _ _, fun n hn ↦ ?_⟩
    have hsqrt_pos : 0 < Real.sqrt n :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((le_max_right _ _).trans hn))
    rw [le_div_iff₀ hsqrt_pos, mul_comm]
    exact (EReal.coe_lt_coe_iff.mp (hM n ((le_max_left _ _).trans hn))).le.trans (by linarith)
  have hN1 := (fanThresholdTime_lt_top_iff _ _ _ _ _).mpr (hN_fn _ hfan)
  have hN2 := (fanThresholdTime_lt_top_iff _ _ _ _ _).mpr (hN_fn _ hfan_t)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hE_ev
  let T1 : ℕ := max T₀ 1
  have hE_all_t : ∀ t ≥ T1, ω ∈ eventE X μ σ2 t := fun t ht ↦ hT₀ t ((le_max_left _ _).trans ht)
  have hmu_tilde_tend : Tendsto (fun n ↦ |weightedSampleMean X n ω - μ|) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n : ℕ ↦ (1 + bettingConstE3 σ2 / σ2) *
        Real.sqrt (Real.log n / n)) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_sqrt_log_div_atTop.const_mul (1 + bettingConstE3 σ2 / σ2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (eventually_atTop.mpr ⟨T1, fun n hn ↦ ?_⟩)
    have hn0 : n ≠ 0 := by have : 1 ≤ n := (le_max_right _ _).trans hn; omega
    have hEn := hE_all_t n hn
    rw [eventE_of_ne_zero _ _ _ hn0, eventE1_def, eventE3_def] at hEn
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hEn
    exact (abs_sub_le (weightedSampleMean X n ω) (sampleMeanPrefix X n ω) μ).trans
      ((add_le_add hEn.2 hEn.1.1).trans_eq (by ring))
  let C1 : ℝ := Real.log (2 / α) / ((1 - c) * δ)
  let K : ℝ := 3 + 2 * bettingLimC1 σ α
  let err : ℕ → ℝ := fun n ↦
    4 * K * (|weightedSampleMean X n ω - μ| + 2 * bettingLimC1 σ α / Real.sqrt n) *
        (∑ t ∈ Finset.range n, psiE (prplBet X α n t ω)) +
      K * C1 * ((∑ t ∈ Finset.range n, Real.sqrt (Real.log t / t)) / n) +
      (T1 : ℝ) * (1 + 2 * bettingLimC1 σ α) ^ 2 * C1 / n
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hfac1 : Tendsto (fun n : ℕ ↦
        |weightedSampleMean X n ω - μ| + 2 * bettingLimC1 σ α / Real.sqrt n) atTop (𝓝 0) := by
      simpa using hmu_tilde_tend.add ((tendsto_const_nhds (x := 2 * bettingLimC1 σ α)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have ht1 := ((hfac1.const_mul (4 * K)).mul hpsi).congr (fun _ ↦ rfl)
    have ht2 := (cesaro_tendsto_zero tendsto_sqrt_log_div_atTop).const_mul (K * C1)
    have ht3 : Tendsto (fun n : ℕ ↦ (T1 : ℝ) * (1 + 2 * bettingLimC1 σ α) ^ 2 * C1 / n)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [err, add_zero, mul_zero, zero_mul] using (ht1.add ht2).add ht3
  refine ⟨hXall, hN1, hN2, hbet_lt_ev, err, herr_tend, fun n hn1 hbet_n m hm ↦ ?_⟩
  have hmean_eq := weightedSampleMean_eq_prplMean X (prplBet X α n) hα0 hα1 (t := n) hn1 ω
    (fun _ _ ↦ rfl)
  rw [bandCI_def, hmean_eq] at hm
  have hm_dist : |weightedSampleMean X n ω - m| ≤ 2 * bettingLimC1 σ α / Real.sqrt n :=
    abs_sub_le_iff.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have h1_sqrt : 1 ≤ Real.sqrt n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn1)
  have hm_bd : |weightedSampleMean X n ω - m| ≤ 2 * bettingLimC1 σ α :=
    hm_dist.trans (div_le_self (by positivity) h1_sqrt)
  have hμn_mem := weightedSampleMean_mem_Icc hn1 hXall
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hC1_nn : 0 ≤ C1 := div_nonneg hlog.le (mul_pos (sub_pos.mpr hc1) hδ_pos).le
  have h4psi_le : ∀ t, 4 * psiE (prplBet X α n t ω) ≤ C1 / n :=
    psiE_lam_uniform_bound hc1 hα0 hα1 hδ_pos hn1 hδ_le hbet_n
  have hpt : ∀ t ∈ Finset.range n, 4 * psiE (prplBet X α n t ω) * (X t ω - m) ^ 2 ≤
      4 * psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 +
        (4 * K * (|weightedSampleMean X n ω - μ| + 2 * bettingLimC1 σ α / Real.sqrt n) *
            psiE (prplBet X α n t ω) + K * (C1 / n) * Real.sqrt (Real.log t / t) +
          if t < T1 then (C1 / n) * (1 + 2 * bettingLimC1 σ α) ^ 2 else 0) := fun t _ ↦ by
    have hpsi_nn : 0 ≤ psiE (prplBet X α n t ω) := psiE_nonneg ((hbet_n t).trans_lt hc1)
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    have hμt_mem := sampleMeanPrefix_mem_Icc hXall t
    by_cases ht : T1 ≤ t
    · have ht0 : t ≠ 0 := by have : 1 ≤ t := (le_max_right _ _).trans ht; omega
      have hEt := hE_all_t t ht
      rw [eventE_of_ne_zero _ _ _ ht0, eventE1_def] at hEt
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hEt
      have hμt_m : |sampleMeanPrefix X t ω - m| ≤ 1 + 2 * bettingLimC1 σ α :=
        (abs_sub_le _ (weightedSampleMean X n ω) _).trans (add_le_add (abs_sub_le_iff.mpr
          ⟨by linarith [hμt_mem.2, hμn_mem.1], by linarith [hμt_mem.1, hμn_mem.2]⟩) hm_bd)
      have hXt_m : (X t ω - m) ^ 2 ≤
          (X t ω - sampleMeanPrefix X t ω) ^ 2 + K * |sampleMeanPrefix X t ω - m| := by
        have hsq : (sampleMeanPrefix X t ω - m) ^ 2 ≤
            (1 + 2 * bettingLimC1 σ α) * |sampleMeanPrefix X t ω - m| := by
          rw [← sq_abs, sq, mul_comm]
          exact mul_le_mul_of_nonneg_right hμt_m (abs_nonneg _)
        have hXμt : |X t ω - sampleMeanPrefix X t ω| ≤ 1 := abs_sub_le_iff.mpr
          ⟨by linarith [(hXall t).2, hμt_mem.1], by linarith [(hXall t).1, hμt_mem.2]⟩
        have hcr : 2 * (X t ω - sampleMeanPrefix X t ω) * (sampleMeanPrefix X t ω - m) ≤
            2 * |sampleMeanPrefix X t ω - m| := calc
          _ ≤ 2 * |X t ω - sampleMeanPrefix X t ω| * |sampleMeanPrefix X t ω - m| :=
              (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos two_pos])
          _ ≤ 2 * 1 * |sampleMeanPrefix X t ω - m| := by gcongr
          _ = 2 * |sampleMeanPrefix X t ω - m| := by ring
        have hid : (X t ω - m) ^ 2 = (X t ω - sampleMeanPrefix X t ω) ^ 2 +
            (sampleMeanPrefix X t ω - m) ^ 2 +
            2 * (X t ω - sampleMeanPrefix X t ω) * (sampleMeanPrefix X t ω - m) := by ring
        dsimp [K]; linarith
      have hdev_m : |sampleMeanPrefix X t ω - m| ≤
          (|weightedSampleMean X n ω - μ| + 2 * bettingLimC1 σ α / Real.sqrt n) +
            Real.sqrt (Real.log t / t) := by
        have h1 := (abs_sub_le (sampleMeanPrefix X t ω) μ m).trans
          (add_le_add hEt.1.1 (abs_sub_le μ (weightedSampleMean X n ω) m))
        rw [abs_sub_comm μ (weightedSampleMean X n ω)] at h1; linarith [hm_dist]
      have hite_nn : 0 ≤ if t < T1 then (C1 / n) * (1 + 2 * bettingLimC1 σ α) ^ 2 else 0 := by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht))]
      have hprod_sqrt : 4 * psiE (prplBet X α n t ω) * (K * Real.sqrt (Real.log t / t)) ≤
          K * (C1 / n) * Real.sqrt (Real.log t / t) :=
        (mul_le_mul_of_nonneg_right (h4psi_le t)
          (mul_nonneg hK_nn (Real.sqrt_nonneg _))).trans_eq (by ring)
      have h4_le := mul_le_mul_of_nonneg_left hXt_m (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hpsi_nn)
      have hdev_le := mul_le_mul_of_nonneg_left hdev_m
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hpsi_nn) hK_nn)
      rw [mul_add] at h4_le hdev_le
      have hmid : 4 * psiE (prplBet X α n t ω) * (K * |sampleMeanPrefix X t ω - m|) =
          4 * psiE (prplBet X α n t ω) * K * |sampleMeanPrefix X t ω - m| := by ring
      have hterm1 : 4 * psiE (prplBet X α n t ω) * K *
            (|weightedSampleMean X n ω - μ| + 2 * bettingLimC1 σ α / Real.sqrt n) =
          4 * K * (|weightedSampleMean X n ω - μ| + 2 * bettingLimC1 σ α / Real.sqrt n) *
            psiE (prplBet X α n t ω) := by ring
      have hterm2 : 4 * psiE (prplBet X α n t ω) * K * Real.sqrt (Real.log t / t) =
          4 * psiE (prplBet X α n t ω) * (K * Real.sqrt (Real.log t / t)) := by ring
      linarith
    · push Not at ht
      have hX_m_bd : |X t ω - m| ≤ 1 + 2 * bettingLimC1 σ α :=
        (abs_sub_le _ (weightedSampleMean X n ω) _).trans (add_le_add (abs_sub_le_iff.mpr
          ⟨by linarith [(hXall t).2, hμn_mem.1], by linarith [(hXall t).1, hμn_mem.2]⟩) hm_bd)
      have h1 : 4 * psiE (prplBet X α n t ω) * (X t ω - m) ^ 2 ≤
          (C1 / n) * (1 + 2 * bettingLimC1 σ α) ^ 2 :=
        (mul_le_mul_of_nonneg_left (sq_abs (X t ω - m) ▸ pow_le_pow_left₀ (abs_nonneg _)
          hX_m_bd 2) (mul_nonneg (by norm_num) hpsi_nn)).trans
          (mul_le_mul_of_nonneg_right (h4psi_le t) (sq_nonneg _))
      have hnn_a : 0 ≤ 4 * psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 :=
        by positivity
      have hnn_b : 0 ≤ 4 * K * (|weightedSampleMean X n ω - μ| +
          2 * bettingLimC1 σ α / Real.sqrt n) * psiE (prplBet X α n t ω) := by positivity
      have hnn_c : 0 ≤ K * (C1 / n) * Real.sqrt (Real.log t / t) := by positivity
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]; linarith
  have hite_sum :
      ∑ t ∈ Finset.range n,
          (if t < T1 then (C1 / n) * (1 + 2 * bettingLimC1 σ α) ^ 2 else 0) ≤
        (T1 : ℝ) * (1 + 2 * bettingLimC1 σ α) ^ 2 * C1 / n := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
      (fun _ _ _ ↦ by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc 4 * ∑ t ∈ Finset.range n, psiE (prplBet X α n t ω) * (X t ω - m) ^ 2
      = ∑ t ∈ Finset.range n, 4 * psiE (prplBet X α n t ω) * (X t ω - m) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ t ∈ Finset.range n,
          (4 * psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 +
            (4 * K * (|weightedSampleMean X n ω - μ| + 2 * bettingLimC1 σ α / Real.sqrt n) *
                psiE (prplBet X α n t ω) + K * (C1 / n) * Real.sqrt (Real.log t / t) +
              if t < T1 then (C1 / n) * (1 + 2 * bettingLimC1 σ α) ^ 2 else 0)) :=
        Finset.sum_le_sum hpt
    _ = (4 * ∑ t ∈ Finset.range n,
            psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2) +
          (4 * K * (|weightedSampleMean X n ω - μ| + 2 * bettingLimC1 σ α / Real.sqrt n) *
              (∑ t ∈ Finset.range n, psiE (prplBet X α n t ω)) +
            K * C1 * ((∑ t ∈ Finset.range n, Real.sqrt (Real.log t / t)) / n) +
            ∑ t ∈ Finset.range n,
              if t < T1 then (C1 / n) * (1 + 2 * bettingLimC1 σ α) ^ 2 else 0) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, add_assoc]
        refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) ?_
        refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) ?_
        exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) rfl
    _ ≤ 4 * ∑ t ∈ Finset.range n,
          psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 + err n := by
        dsimp [err]; linarith [hite_sum]

/-- `lemma:betting-CI-3` for untruncated `prplBet` when `Var(X₀) > 0`: `fanThresholdTime` is
almost surely finite, eventually `bettingCI ⊆ fanCI ⊆ bandCI`, and the uniform quadratic
approximation holds on `bandCI` with an `o(1)` error term independent of `m`. -/
theorem lemma_betting_CI_3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P,
      fanThresholdTime X (prplBet X α) (Real.sqrt (variance (X 0) P)) α ω < ⊤ ∧
      (∀ᶠ n : ℕ in atTop,
        bettingCI (symmBettingWealth X (prplBet X α n)) α n ω ⊆
          fanCI X (prplBet X α n) α n ω ∧
        fanCI X (prplBet X α n) α n ω ⊆
          bandCI X (prplBet X α n) (Real.sqrt (variance (X 0) P)) α n ω) ∧
      ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
        ∀ m ∈ bandCI X (prplBet X α n) (Real.sqrt (variance (X 0) P)) α n ω,
          4 * ∑ t ∈ Finset.range n, psiE (prplBet X α n t ω) * (X t ω - m) ^ 2 ≤
            4 * ∑ t ∈ Finset.range n,
              psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 + err n := by
  filter_upwards [quadratic_uniform_bound_on_band hX hindep hident hX01 hvar
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα0 hα1,
    (lemma_betting_CI_1 hX hindep hident hX01 hvar hα0 hα1).1] with ω hq hsub
  rcases hq with ⟨_, hN1, _, hbet_ev, err, herr_tend, herr_bd⟩
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hN1.ne
  refine ⟨hN1, ?_, err, herr_tend, ?_⟩
  · filter_upwards [hsub, hbet_ev, eventually_atTop.mpr ⟨max M 1, fun _ h ↦ h⟩] with n hn hbn hMn
    have hle : fanThresholdTime X (prplBet X α) (Real.sqrt (variance (X 0) P)) α ω ≤ n := by
      rw [← hM]; exact WithTop.coe_le_coe.mpr ((le_max_left _ _).trans hMn)
    exact ⟨hn, (fanCI_subset_bandCI_of_threshold hα0 hα1 hle
      (fun t _ ↦ prplBet_nonneg X α n t ω) (fun t _ ↦ (hbn t).trans_lt (by norm_num))).2⟩
  · filter_upwards [hbet_ev, eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with n hbn hn1
    exact herr_bd n hn1 hbn

/-- `lemma:betting-CI-3` for truncated `prplBetTrunc` (`c ∈ (0, 1)`) when `Var(X₀) > 0`:
`fanThresholdTime < ⊤` a.s., `bettingCI ⊆ fanCI ⊆ bandCI` for all `n ≥ fanThresholdTime`, and the
uniform quadratic approximation holds on `bandCI` for all `n ≥ fanThresholdTime`. -/
theorem lemma_betting_CI_3_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P,
      fanThresholdTime X (prplBetTrunc X c α) (Real.sqrt (variance (X 0) P)) α ω < ⊤ ∧
      (∀ n : ℕ, fanThresholdTime X (prplBetTrunc X c α) (Real.sqrt (variance (X 0) P)) α ω ≤ n →
        bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω ⊆
          fanCI X (prplBetTrunc X c α n) α n ω ∧
        fanCI X (prplBetTrunc X c α n) α n ω ⊆
          bandCI X (prplBetTrunc X c α n) (Real.sqrt (variance (X 0) P)) α n ω) ∧
      ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n : ℕ,
        fanThresholdTime X (prplBetTrunc X c α) (Real.sqrt (variance (X 0) P)) α ω ≤ n →
        ∀ m ∈ bandCI X (prplBetTrunc X c α n) (Real.sqrt (variance (X 0) P)) α n ω,
          4 * ∑ t ∈ Finset.range n, psiE (prplBetTrunc X c α n t ω) * (X t ω - m) ^ 2 ≤
            4 * ∑ t ∈ Finset.range n,
              psiE (prplBetTrunc X c α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 + err n := by
  set σ : ℝ := Real.sqrt (variance (X 0) P)
  filter_upwards [quadratic_uniform_bound_on_band hX hindep hident hX01 hvar hc0 hc1 hα0 hα1,
    (lemma_betting_CI_1_trunc hX hindep hident hX01 hvar hc0 hc1 hα0 hα1).1] with ω hq hsub
  rcases hq with ⟨hXall, _, hN2, hbet_ev, err, herr_tend, herr_bd⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbet_ev
  refine ⟨hN2, fun n hle ↦ ?_, ?_⟩
  · have hsub_band := fanCI_subset_bandCI_of_threshold hα0 hα1 hle
      (fun t _ ↦ prplBetTrunc_nonneg X hc0.le α n t ω)
      (fun t _ ↦ (prplBetTrunc_le X c α n t ω).trans_lt hc1)
    exact ⟨hsub n hsub_band.1, hsub_band.2⟩
  · let err_t : ℕ → ℝ := fun n ↦
      if n < N₀ then (n : ℝ) * (-Real.log (1 - c)) * (1 + 2 * bettingLimC1 σ α) ^ 2 else err n
    refine ⟨err_t, herr_tend.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn)).symm⟩), fun n hle m hm ↦ ?_⟩
    have hn1 := (fanCI_subset_bandCI_of_threshold hα0 hα1 hle
      (fun t _ ↦ prplBetTrunc_nonneg X hc0.le α n t ω)
      (fun t _ ↦ (prplBetTrunc_le X c α n t ω).trans_lt hc1)).1
    by_cases hn_lt : n < N₀
    · have hc1_pos : 0 < 1 - c := sub_pos.mpr hc1
      have hlog : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
      have hsum_pos : 0 < ∑ t ∈ Finset.range n, prplBetTrunc X c α n t ω :=
        Finset.sum_pos' (fun t _ ↦ prplBetTrunc_nonneg X hc0.le α n t ω)
          ⟨0, Finset.mem_range.mpr hn1, (by
            rw [prplBetTrunc_def, prplBet_def]
            exact lt_min hc0 (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog)
              (mul_pos (Nat.cast_pos.mpr hn1) (predVar_pos X 0 ω)))))⟩
      have hμ_mem := prplMean_mem_Icc (fun t _ ↦ hXall t)
        (fun t _ ↦ prplBetTrunc_nonneg X hc0.le α n t ω) hsum_pos
      have h1_sqrt : 1 ≤ Real.sqrt n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn1)
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
      have hc1_nn : 0 ≤ bettingLimC1 σ α := by rw [bettingLimC1_def]; positivity
      rw [bandCI_def] at hm
      have hm_dist : |prplMean X (prplBetTrunc X c α n) n ω - m| ≤ 2 * bettingLimC1 σ α :=
        (abs_sub_le_iff.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩).trans
          (div_le_self (by positivity) h1_sqrt)
      have h4psi_le : ∀ t, 4 * psiE (prplBetTrunc X c α n t ω) ≤ -Real.log (1 - c) := fun t ↦ by
        have := Real.log_le_log hc1_pos (sub_le_sub_left (prplBetTrunc_le X c α n t ω) 1)
        rw [psiE_def]; linarith [prplBetTrunc_nonneg X hc0.le α n t ω]
      have hsum_le : 4 * ∑ t ∈ Finset.range n, psiE (prplBetTrunc X c α n t ω) * (X t ω - m) ^ 2 ≤
          err_t n := calc
        4 * ∑ t ∈ Finset.range n, psiE (prplBetTrunc X c α n t ω) * (X t ω - m) ^ 2
            = ∑ t ∈ Finset.range n, 4 * (psiE (prplBetTrunc X c α n t ω) * (X t ω - m) ^ 2) :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ _t ∈ Finset.range n, (-Real.log (1 - c)) * (1 + 2 * bettingLimC1 σ α) ^ 2 := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              have hX_m : |X t ω - m| ≤ 1 + 2 * bettingLimC1 σ α :=
                (abs_sub_le _ (prplMean X (prplBetTrunc X c α n) n ω) _).trans
                  (add_le_add (abs_sub_le_iff.mpr ⟨by linarith [(hXall t).2, hμ_mem.1],
                    by linarith [(hXall t).1, hμ_mem.2]⟩) hm_dist)
              have hsq : (X t ω - m) ^ 2 ≤ (1 + 2 * bettingLimC1 σ α) ^ 2 :=
                sq_abs (X t ω - m) ▸ pow_le_pow_left₀ (abs_nonneg _) hX_m 2
              calc 4 * (psiE (prplBetTrunc X c α n t ω) * (X t ω - m) ^ 2)
                  = (4 * psiE (prplBetTrunc X c α n t ω)) * (X t ω - m) ^ 2 := by ring
                _ ≤ (-Real.log (1 - c)) * (1 + 2 * bettingLimC1 σ α) ^ 2 :=
                    mul_le_mul (h4psi_le t) hsq (sq_nonneg _)
                      (neg_nonneg.mpr (Real.log_nonpos hc1_pos.le (by linarith)))
        _ = err_t n := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              dsimp [err_t]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn_lt h)]; ring
      have hnn : 0 ≤ 4 * ∑ t ∈ Finset.range n,
          psiE (prplBetTrunc X c α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ ↦
          mul_nonneg (psiE_nonneg ((prplBetTrunc_le X c α n t ω).trans_lt hc1)) (sq_nonneg _))
      linarith
    · push Not at hn_lt
      have heq_t : ∀ t, prplBetTrunc X c α n t ω = prplBet X α n t ω := fun t ↦ by
        rw [prplBetTrunc_def, min_eq_right (hN₀ n hn_lt t)]
      have hmean : prplMean X (prplBetTrunc X c α n) n ω = prplMean X (prplBet X α n) n ω := by
        simp only [prplMean_def]; congr 1 <;> exact Finset.sum_congr rfl fun t _ ↦ by rw [heq_t t]
      rw [bandCI_def, hmean] at hm
      dsimp [err_t]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn_lt))]
      simpa only [heq_t] using herr_bd n hn1 (hN₀ n hn_lt) m hm

private lemma prpl_lim_const_eq {L s2 : ℝ} (hL : 0 < L) (hs2 : 0 < s2) :
    2 * (L + L) / Real.sqrt (2 * L / s2) = 2 * Real.sqrt s2 * Real.sqrt (2 * L) := by
  have hsq : Real.sqrt (2 * L) * Real.sqrt (2 * L) = 2 * L := Real.mul_self_sqrt (by positivity)
  have hne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos two_pos hL)).ne'
  rw [Real.sqrt_div (by positivity), div_div_eq_mul_div]; field_simp [hne]; linarith [hsq]

/-- **Theorem 1** (`prop:betting-CI-vs-EB-CI`, untruncated bets when `Var(X₀) > 0`): the symmetric
betting CI using `prplBet` has almost-sure first-order limiting width at most `prplWidth` and at
most `2 σ √(2 log(2/α))`. -/
theorem bettingCI_vs_ebCI {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    firstOrderWidth
        (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω)) ≤ᵐ[P]
      firstOrderWidth (fun n ω ↦ prplWidth X (prplBet X α n) α n ω) ∧
    firstOrderWidth
        (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω)) ≤ᵐ[P]
      fun _ ↦ ((2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (2 / α)) : ℝ) :
        EReal) := by
  have hL2 : MemLp (X 0) 2 P := memLp_two_of_ae_mem_Icc' (hX 0) (hX01 0)
  have hlog : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hbound_ae :
      firstOrderWidth
          (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω)) ≤ᵐ[P]
        fun _ ↦ ((2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (2 / α)) : ℝ) :
          EReal) := by
    filter_upwards [quadratic_uniform_bound_on_band hX hindep hident hX01 hvar
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα0 hα1,
      lemma_betting_CI_3 hX hindep hident hX01 hvar hα0 hα1,
      prplBet_sum_tendsto_ae hX hindep hident hL2 hvar hα0 hα1,
      four_mul_psiE_prplBet_weighted_sum_tendsto_ae hX hindep hident hL2 hvar hα0 hα1]
      with ω hq h3 hsum hQ
    rcases hq with ⟨hXall, _, _, hbet_ev, err, herr_tend, herr_bd⟩
    rcases h3 with ⟨_, h3_sub, _⟩
    let Q : ℕ → ℝ := fun n ↦
      4 * ∑ t ∈ Finset.range n, psiE (prplBet X α n t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2
    let S : ℕ → ℝ := fun n ↦ ∑ t ∈ Finset.range n, prplBet X α n t ω
    let f : ℕ → ℝ := fun n ↦
      2 * (Real.log (2 / α) + Q n + max (err n) 0) / ((1 / Real.sqrt n) * S n)
    have hf_tend : Tendsto f atTop
        (𝓝 (2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (2 / α)))) := by
      have herr_pos : Tendsto (fun n ↦ max (err n) 0) atTop (𝓝 0) := by
        simpa using herr_tend.max (tendsto_const_nhds (x := (0 : ℝ)))
      have hnum := (((tendsto_const_nhds (x := Real.log (2 / α))).add hQ).add herr_pos).const_mul 2
      have hq_lim := hnum.div hsum
        (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog) hvar)).ne'
      rwa [add_zero, prpl_lim_const_eq hlog hvar] at hq_lim
    refine firstOrderWidth_le_of_eventually_le ?_ hf_tend
    filter_upwards [h3_sub, hbet_ev, eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩]
      with n ⟨hsub_f, hfan_b⟩ hbn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hS_pos : 0 < S n := Finset.sum_pos' (fun t _ ↦ prplBet_nonneg X α n t ω)
      ⟨0, Finset.mem_range.mpr hn1, (by
        rw [prplBet_def]
        exact Real.sqrt_pos.mpr
          (div_pos (mul_pos two_pos hlog) (mul_pos hn_pos (predVar_pos X 0 ω))))⟩
    let R : ℝ := (Real.log (2 / α) + Q n + max (err n) 0) / S n
    have hQ_nn : 0 ≤ Q n := mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ ↦
      mul_nonneg (psiE_nonneg ((hbn t).trans_lt (by norm_num))) (sq_nonneg _))
    have hR_nn : 0 ≤ R :=
      div_nonneg (by linarith [hlog.le, hQ_nn, le_max_right (err n) 0]) hS_pos.le
    have hci_sub : bettingCI (symmBettingWealth X (prplBet X α n)) α n ω ⊆
        Set.Icc (prplMean X (prplBet X α n) n ω - R) (prplMean X (prplBet X α n) n ω + R) := by
      intro m hm
      have hmb_bds := mem_symmBetting_quadratic_bounds (fun t _ ↦ hXall t)
        (fun t _ ↦ prplBet_nonneg X α n t ω)
        (fun t _ ↦ (hbn t).trans_lt (by norm_num)) hS_pos hm
      have hquad_bd := herr_bd n hn1 hbn m (hfan_b (hsub_f hm))
      have hdiv_le : (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n,
            psiE (prplBet X α n t ω) * (X t ω - m) ^ 2) / S n ≤ R :=
        div_le_div_of_nonneg_right (by dsimp [Q] at hquad_bd ⊢; linarith [le_max_left (err n) 0])
          hS_pos.le
      exact ⟨by linarith [hmb_bds.1], by linarith [hmb_bds.2]⟩
    have hw_le : ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω) ≤ 2 * R :=
      (ciWidth_le_sub (by linarith) hci_sub).trans_eq (by ring)
    calc Real.sqrt n * ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω)
        ≤ Real.sqrt n * (2 * R) := mul_le_mul_of_nonneg_left hw_le hsqrt_pos.le
      _ = f n := by dsimp [f, R]; field_simp [hsqrt_pos.ne', hS_pos.ne']
  refine ⟨?_, hbound_ae⟩
  filter_upwards [hbound_ae, firstOrderWidth_prplWidth hX hindep hident hL2 hvar hα0 hα1]
    with ω hω hp
  exact hω.trans_eq hp.symm

/-- **Theorem 1** (`prop:betting-CI-vs-EB-CI`, truncated bets `prplBetTrunc`): holds for all
i.i.d. `[0, 1]`-valued observations (both `Var(X₀) > 0` and degenerate `Var(X₀) = 0`), with
first-order limiting width at most `prplWidth` and at most `2 σ √(2 log(2/α))` almost surely. -/
theorem bettingCI_vs_ebCI_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    firstOrderWidth
        (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω)) ≤ᵐ[P]
      firstOrderWidth (fun n ω ↦ prplWidth X (prplBetTrunc X c α n) α n ω) ∧
    firstOrderWidth
        (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω)) ≤ᵐ[P]
      fun _ ↦ ((2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (2 / α)) : ℝ) :
        EReal) := by
  have hL2 : MemLp (X 0) 2 P := memLp_two_of_ae_mem_Icc' (hX 0) (hX01 0)
  have hlog : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hL : 0 < 2 * Real.log (2 / α) := mul_pos two_pos hlog
  have hbound_ae :
      firstOrderWidth
          (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω)) ≤ᵐ[P]
        fun _ ↦ ((2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (2 / α)) : ℝ) :
          EReal) := by
    rcases (variance_nonneg (X 0) P).eq_or_lt with hvar0 | hvar_pos
    · rw [← hvar0, Real.sqrt_zero, mul_zero, zero_mul]
      set μ : ℝ := ∫ x, X 0 x ∂P
      have hk_eq : ∀ k, ∀ᵐ ω ∂P, X k ω = μ := fun k ↦ by
        have hm : MeasurableSet ({x : ℝ | x ≠ μ}) := (measurableSet_singleton μ).compl
        exact ae_iff.mpr (by
          change P (X k ⁻¹' {x | x ≠ μ}) = 0
          rw [← Measure.map_apply (hX k) hm, (hident k).map_eq, Measure.map_apply (hX 0) hm]
          exact ae_iff.mp (ae_eq_integral_of_variance_eq_zero hL2 hvar0.symm))
      filter_upwards [ae_all_iff.mpr hk_eq, ae_all_iff.mpr hX01] with ω hXeq _
      let δ₀ : ℝ := min c (Real.sqrt (Real.log (2 / α) / 3))
      have hδ₀_pos : 0 < δ₀ := lt_min hc0 (Real.sqrt_pos.mpr (div_pos hlog (by norm_num)))
      let C₀ : ℝ := 8 / (α * δ₀)
      refine firstOrderWidth_le_of_eventually_le (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
        ((tendsto_const_nhds (x := C₀)).div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hμ01 := integral_mem_Icc_of_ae_mem_Icc (hX 0) (hX01 0)
      have hmean_eq : ∀ i, i ≠ 0 → sampleMeanPrefix X i ω = μ := fun i hi ↦ by
        have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
        rw [sampleMeanPrefix_apply, Finset.sum_congr rfl fun j _ ↦ hXeq j, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hi_pos.ne']
      have hden_ge : (n : ℝ) / 2 * δ₀ ≤ ∑ t ∈ Finset.range n, prplBetTrunc X c α n t ω := by
        have hterm_ge : ∀ t ∈ Finset.Ico (n / 2) n, δ₀ ≤ prplBetTrunc X c α n t ω := fun t ht ↦ by
          have ht_ge := (Finset.mem_Ico.mp ht).1
          have ht1 : 1 ≤ t := by omega
          have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
          have h3t : (n : ℝ) ≤ 3 * t := by exact_mod_cast (by omega : n ≤ 3 * t)
          have hpv : predVar X t ω ≤ 2 / t := by
            rw [predVar_def, ite_eq_right_iff.mpr (by omega)]
            refine div_le_div_of_nonneg_right ?_ ht_pos.le
            rw [Finset.sum_eq_single 0 (fun i _ hi0 ↦ by
              rw [hXeq i, hmean_eq i hi0, sub_self, sq, mul_zero])
              (fun h0 ↦ absurd (Finset.mem_range.mpr ht1) h0), sampleMeanPrefix_zero, hXeq 0]
            nlinarith [hμ01.1, hμ01.2]
          have hnpv : (n : ℝ) * predVar X t ω ≤ 6 :=
            (mul_le_mul_of_nonneg_left hpv hn_pos.le).trans
              ((mul_le_mul_of_nonneg_right h3t (by positivity)).trans_eq
                (by field_simp [ht_pos.ne']; norm_num))
          have hbet_ge : Real.sqrt (Real.log (2 / α) / 3) ≤ prplBet X α n t ω := by
            rw [prplBet_def, show Real.log (2 / α) / 3 = 2 * Real.log (2 / α) / 6 by ring]
            exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity)
              (mul_pos hn_pos (predVar_pos X t ω)) hnpv)
          rw [prplBetTrunc_def]; exact le_min (min_le_left _ _) ((min_le_right _ _).trans hbet_ge)
        have hcard_ge : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
          have : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
          linarith
        calc (n : ℝ) / 2 * δ₀ ≤ ((n - n / 2 : ℕ) : ℝ) * δ₀ := by gcongr
          _ = ∑ _t ∈ Finset.Ico (n / 2) n, δ₀ := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ∑ t ∈ Finset.Ico (n / 2) n, prplBetTrunc X c α n t ω := Finset.sum_le_sum hterm_ge
          _ ≤ ∑ t ∈ Finset.range n, prplBetTrunc X c α n t ω :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun _ ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
                fun t _ _ ↦ prplBetTrunc_nonneg X hc0.le α n t ω
      have hden_pos : 0 < (n : ℝ) / 2 * δ₀ := by positivity
      have hsub : bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω ⊆
          Set.Icc (μ - (4 / (α * δ₀)) / n) (μ + (4 / (α * δ₀)) / n) := by
        intro m hm
        obtain ⟨hm01, hw⟩ := mem_bettingCI_iff.mp hm
        rw [symmBettingWealth_def] at hw
        set lam := prplBetTrunc X c α n
        set Wp := bettingWealth X (fun _ ↦ lam) m n ω
        set Wm := bettingWealth X (fun _ t ω' ↦ -lam t ω') m n ω
        have hW_pos : 0 < Wp ∧ 0 < Wm := by
          simp only [Wp, Wm, bettingWealth_eq_prod]
          constructor <;> exact Finset.prod_pos fun t _ ↦ (by
            nlinarith [hXeq t, hμ01.1, hμ01.2, hm01.1, hm01.2,
              prplBetTrunc_nonneg X hc0.le α n t ω,
              (prplBetTrunc_le X c α n t ω).trans_lt hc1])
        have hstep : ∀ {d : ℝ} (W : ℝ), 0 ≤ d → W < 2 / α →
            1 + (∑ t ∈ Finset.range n, lam t ω) * d ≤ W → d ≤ (4 / (α * δ₀)) / n :=
          fun W hd hW hprod ↦ ((le_div_iff₀' hden_pos).mpr
            ((mul_le_mul_of_nonneg_right hden_ge hd).trans (by linarith))).trans_eq
            (by field_simp [hα0.ne', hδ₀_pos.ne', hn_pos.ne']; ring)
        have hdiff_le : |m - μ| ≤ (4 / (α * δ₀)) / n := by
          rcases le_total μ m with hμm | hmμ
          · rw [abs_of_nonneg (sub_nonneg.mpr hμm)]
            exact hstep Wm (sub_nonneg.mpr hμm)
              (by have h2α : 2 * (1 / α) = 2 / α := by ring
                  linarith [hw, hW_pos.1, h2α])
              ((Finset.sum_mul (Finset.range n) (fun t ↦ lam t ω) (m - μ) ▸
                one_add_sum_le_prod_one_add fun t _ ↦ mul_nonneg
                  (prplBetTrunc_nonneg X hc0.le α n t ω) (sub_nonneg.mpr hμm)).trans_eq
                (by dsimp only [Wm]; rw [bettingWealth_eq_prod]
                    exact Finset.prod_congr rfl fun t _ ↦ by rw [hXeq t]; ring))
          · rw [abs_of_nonpos (sub_nonpos.mpr hmμ), neg_sub]
            exact hstep Wp (sub_nonneg.mpr hmμ)
              (by have h2α : 2 * (1 / α) = 2 / α := by ring
                  linarith [hw, hW_pos.2, h2α])
              ((Finset.sum_mul (Finset.range n) (fun t ↦ lam t ω) (μ - m) ▸
                one_add_sum_le_prod_one_add fun t _ ↦ mul_nonneg
                  (prplBetTrunc_nonneg X hc0.le α n t ω) (sub_nonneg.mpr hmμ)).trans_eq
                (by dsimp only [Wp]; rw [bettingWealth_eq_prod]
                    exact Finset.prod_congr rfl fun t _ ↦ by rw [hXeq t]))
        exact abs_sub_le_iff.mp hdiff_le |>.elim fun h1 h2 ↦ ⟨by linarith, by linarith⟩
      have hw_le := (ciWidth_le_sub (by linarith [show (0 : ℝ) ≤ (4 / (α * δ₀)) / n by positivity])
        hsub).trans_eq (by ring : μ + (4 / (α * δ₀)) / n - (μ - (4 / (α * δ₀)) / n) =
          8 / (α * δ₀) / n)
      calc Real.sqrt n * ciWidth (bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω)
          ≤ Real.sqrt n * (C₀ / n) := mul_le_mul_of_nonneg_left hw_le hsqrt_pos.le
        _ = (Real.sqrt n * C₀) / (Real.sqrt n * Real.sqrt n) := by
            rw [Real.mul_self_sqrt hn_pos.le]; ring
        _ = C₀ / Real.sqrt n := by rw [mul_div_mul_left _ _ hsqrt_pos.ne']
    · filter_upwards [(bettingCI_vs_ebCI hX hindep hident hX01 hvar_pos hα0 hα1).2,
        predVar_tendsto_variance_ae hX hindep hident hL2] with ω hω hv
      obtain ⟨_, _, _, heq⟩ := det_eventually_bet_le (fun t ↦ predVar_pos X t ω) hv hvar_pos hL hc0
      have heq_fow : firstOrderWidth
            (fun n ω' ↦ ciWidth (bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω'))
            ω =
          firstOrderWidth
            (fun n ω' ↦ ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω')) ω := by
        rw [firstOrderWidth_def, firstOrderWidth_def]
        refine Filter.limsup_congr (heq.mono fun n hn ↦ ?_)
        have heq_t : ∀ t, prplBetTrunc X c α n t ω = prplBet X α n t ω := fun t ↦ by
          rw [prplBetTrunc_def, prplBet_def, min_eq_right (hn t)]
        have hci_eq : bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω =
            bettingCI (symmBettingWealth X (prplBet X α n)) α n ω := by
          ext m
          have hw_eq : symmBettingWealth X (prplBetTrunc X c α n) m n ω =
              symmBettingWealth X (prplBet X α n) m n ω := by
            simp only [symmBettingWealth_def, bettingWealth_eq_prod]
            congr 2 <;> exact Finset.prod_congr rfl fun t _ ↦ by rw [heq_t t]
          simp only [mem_bettingCI_iff, hw_eq]
        rw [hci_eq]
      exact heq_fow ▸ hω
  refine ⟨?_, hbound_ae⟩
  filter_upwards [hbound_ae, firstOrderWidth_prplWidth_trunc hX hindep hident hX01 hc0 hc1 hα0 hα1]
    with ω hω hp
  exact hω.trans_eq hp.symm

/-! ### 2. First-order CI ordering chain (`=_γ`, `<_γ`, `≤_γ`, §2.1) -/

private lemma bernstein_half_eq_hoeffding_lim {L : ℝ} (hL : 0 ≤ L) :
    2 * (1 / 2 : ℝ) * Real.sqrt (2 * L) = 2 * Real.sqrt (L / 2) :=
  (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    ring)

private lemma gammaLt_of_eq_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w₁ w₂ w₃ : ℕ → Ω → ℝ} (h12 : gammaEq P w₁ w₂) (h23 : gammaLt P w₂ w₃) :
    gammaLt P w₁ w₃ := by
  rw [gammaLt_def]
  filter_upwards [(gammaEq_def _ _ _).mp h12, (gammaLt_def _ _ _).mp h23] with ω heq hlt
  exact heq ▸ hlt

private lemma gammaLt_of_le_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w₁ w₂ w₃ : ℕ → Ω → ℝ} (h12 : gammaLe P w₁ w₂) (h23 : gammaLt P w₂ w₃) :
    gammaLt P w₁ w₃ := by
  rw [gammaLt_def]
  filter_upwards [(gammaLe_def _ _ _).mp h12, (gammaLt_def _ _ _).mp h23] with ω hle hlt
  exact lt_of_le_of_lt hle hlt

/-- PrPl-EB CI (untruncated bets, `Var(X₀) > 0`) has the same first-order limiting width as the
oracle Bernstein CI (`=_γ`, `newMain.tex:156`). -/
theorem gammaEq_prpl_bernstein {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    gammaEq P (fun n ω ↦ ciWidth (prplCI X (prplBet X α n) α n ω))
      (fun n ω ↦ ciWidth (bernsteinCI X (Real.sqrt (variance (X 0) P)) α n ω)) := by
  rw [gammaEq_def]
  filter_upwards [firstOrderWidth_prplCI hX hindep hident hL2 hvar hα0 hα1] with ω hω
  rw [hω, firstOrderWidth_bernsteinCI X (Real.sqrt_nonneg _) hα0 hα1 ω]

/-- PrPl-EB CI (truncated bets) equals the oracle Bernstein CI in first-order limiting width
(`=_γ`) for all i.i.d. `[0, 1]` observations. -/
theorem gammaEq_prpl_bernstein_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaEq P (fun n ω ↦ ciWidth (prplCI X (prplBetTrunc X c α n) α n ω))
      (fun n ω ↦ ciWidth (bernsteinCI X (Real.sqrt (variance (X 0) P)) α n ω)) := by
  rw [gammaEq_def]
  filter_upwards [firstOrderWidth_prplCI_trunc hX hindep hident hX01 hc0 hc1 hα0 hα1] with ω hω
  rw [hω, firstOrderWidth_bernsteinCI X (Real.sqrt_nonneg _) hα0 hα1 ω]

/-- Bernstein CI is at most Hoeffding CI in first-order limiting width (`≤_γ`) whenever `σ ≤ 1/2`
(equality holds at the boundary `σ = 1/2`). -/
theorem gammaLe_bernstein_hoeffding {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) {σ α : ℝ} (hσ0 : 0 ≤ σ) (hσ_le : σ ≤ 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLe P (fun n ω ↦ ciWidth (bernsteinCI X σ α n ω))
      (fun n ω ↦ ciWidth (hoeffdingCI X α n ω)) := by
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  rw [gammaLe_def]; refine Eventually.of_forall fun ω ↦ ?_
  rw [firstOrderWidth_bernsteinCI X hσ0 hα0 hα1 ω, firstOrderWidth_hoeffdingCI X hα0 hα1 ω,
    EReal.coe_le_coe_iff, ← bernstein_half_eq_hoeffding_lim hlog]
  gcongr

/-- Bernstein CI strictly improves on Hoeffding CI (`<_γ`) whenever `σ < 1/2`. -/
theorem gammaLt_bernstein_hoeffding {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) {σ α : ℝ} (hσ0 : 0 ≤ σ) (hσ_lt : σ < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLt P (fun n ω ↦ ciWidth (bernsteinCI X σ α n ω))
      (fun n ω ↦ ciWidth (hoeffdingCI X α n ω)) := by
  have hlog : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  rw [gammaLt_def]; refine Eventually.of_forall fun ω ↦ ?_
  rw [firstOrderWidth_bernsteinCI X hσ0 hα0 hα1 ω, firstOrderWidth_hoeffdingCI X hα0 hα1 ω,
    EReal.coe_lt_coe_iff, ← bernstein_half_eq_hoeffding_lim hlog.le]
  exact mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.mpr (by positivity))

/-- Bernstein CI strictly improves on MP-EB CI (`<_γ`) whenever `Var(X₀) > 0` (`newMain.tex:154`).
-/
theorem gammaLt_bernstein_mpeb {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hvar : 0 < variance (X 0) P) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLt P (fun n ω ↦ ciWidth (bernsteinCI X (Real.sqrt (variance (X 0) P)) α n ω))
      (fun n ω ↦ ciWidth (mpebCI X α n ω)) := by
  have hlog2 : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hlog_lt : Real.log (2 / α) < Real.log (4 / α) :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) hα0)
  rw [gammaLt_def]
  filter_upwards [firstOrderWidth_mpebCI hindep hident hL2 hα0 hα1] with ω hω
  rw [firstOrderWidth_bernsteinCI X (Real.sqrt_nonneg _) hα0 hα1 ω, hω, EReal.coe_lt_coe_iff]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) (by linarith))
    (mul_pos two_pos (Real.sqrt_pos.mpr hvar))

/-- PrPl-EB CI (untruncated) strictly improves on MP-EB CI (`<_γ`) when `Var(X₀) > 0`. -/
theorem gammaLt_prpl_mpeb {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    gammaLt P (fun n ω ↦ ciWidth (prplCI X (prplBet X α n) α n ω))
      (fun n ω ↦ ciWidth (mpebCI X α n ω)) :=
  gammaLt_of_eq_of_lt (gammaEq_prpl_bernstein hX hindep hident hL2 hvar hα0 hα1)
    (gammaLt_bernstein_mpeb hindep hident hL2 hvar hα0 hα1)

/-- PrPl-EB CI (truncated bets) strictly improves on MP-EB CI (`<_γ`) when `Var(X₀) > 0`. -/
theorem gammaLt_prpl_mpeb_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLt P (fun n ω ↦ ciWidth (prplCI X (prplBetTrunc X c α n) α n ω))
      (fun n ω ↦ ciWidth (mpebCI X α n ω)) :=
  gammaLt_of_eq_of_lt (gammaEq_prpl_bernstein_trunc hX hindep hident hX01 hc0 hc1 hα0 hα1)
    (gammaLt_bernstein_mpeb hindep hident (memLp_two_of_ae_mem_Icc' (hX 0) (hX01 0))
      hvar hα0 hα1)

/-- Betting CI is at most PrPl-EB CI (`≤_γ`) for untruncated `prplBet` when `Var(X₀) > 0`
(`newMain.tex:71`, `prop:betting-CI-vs-EB-CI`). -/
theorem gammaLe_betting_prpl {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLe P
      (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω))
      (fun n ω ↦ ciWidth (prplCI X (prplBet X α n) α n ω)) := by
  have hL2 : MemLp (X 0) 2 P := memLp_two_of_ae_mem_Icc' (hX 0) (hX01 0)
  rw [gammaLe_def]
  filter_upwards [(bettingCI_vs_ebCI hX hindep hident hX01 hvar hα0 hα1).2,
    firstOrderWidth_prplCI hX hindep hident hL2 hvar hα0 hα1] with ω hle hp
  exact hle.trans_eq hp.symm

/-- Betting CI is at most PrPl-EB CI (`≤_γ`) for truncated `prplBetTrunc` across all `[0, 1]`
i.i.d. distributions (`Var(X₀) ≥ 0`). -/
theorem gammaLe_betting_prpl_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLe P
      (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω))
      (fun n ω ↦ ciWidth (prplCI X (prplBetTrunc X c α n) α n ω)) := by
  rw [gammaLe_def]
  filter_upwards [(bettingCI_vs_ebCI_trunc hX hindep hident hX01 hc0 hc1 hα0 hα1).2,
    firstOrderWidth_prplCI_trunc hX hindep hident hX01 hc0 hc1 hα0 hα1] with ω hle hp
  exact hle.trans_eq hp.symm

/-- Betting CI is at most oracle Bernstein CI (`≤_γ`) for untruncated `prplBet` when
`Var(X₀) > 0`. -/
theorem gammaLe_betting_bernstein {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLe P
      (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω))
      (fun n ω ↦ ciWidth (bernsteinCI X (Real.sqrt (variance (X 0) P)) α n ω)) := by
  rw [gammaLe_def]
  filter_upwards [(bettingCI_vs_ebCI hX hindep hident hX01 hvar hα0 hα1).2] with ω hω
  exact hω.trans_eq (firstOrderWidth_bernsteinCI X (Real.sqrt_nonneg _) hα0 hα1 ω).symm

/-- Betting CI is at most oracle Bernstein CI (`≤_γ`) for truncated `prplBetTrunc` (`Var(X₀) ≥ 0`).
-/
theorem gammaLe_betting_bernstein_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLe P
      (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω))
      (fun n ω ↦ ciWidth (bernsteinCI X (Real.sqrt (variance (X 0) P)) α n ω)) := by
  rw [gammaLe_def]
  filter_upwards [(bettingCI_vs_ebCI_trunc hX hindep hident hX01 hc0 hc1 hα0 hα1).2] with ω hω
  exact hω.trans_eq (firstOrderWidth_bernsteinCI X (Real.sqrt_nonneg _) hα0 hα1 ω).symm

/-- Betting CI (untruncated) strictly improves on MP-EB CI (`<_γ`) when `Var(X₀) > 0`. -/
theorem gammaLt_betting_mpeb {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLt P
      (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω))
      (fun n ω ↦ ciWidth (mpebCI X α n ω)) :=
  gammaLt_of_le_of_lt (gammaLe_betting_bernstein hX hindep hident hX01 hvar hα0 hα1)
    (gammaLt_bernstein_mpeb hindep hident (memLp_two_of_ae_mem_Icc' (hX 0) (hX01 0))
      hvar hα0 hα1)

/-- Betting CI (truncated) strictly improves on MP-EB CI (`<_γ`) when `Var(X₀) > 0`. -/
theorem gammaLt_betting_mpeb_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLt P
      (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω))
      (fun n ω ↦ ciWidth (mpebCI X α n ω)) :=
  gammaLt_of_le_of_lt (gammaLe_betting_bernstein_trunc hX hindep hident hX01 hc0 hc1 hα0 hα1)
    (gammaLt_bernstein_mpeb hindep hident (memLp_two_of_ae_mem_Icc' (hX 0) (hX01 0))
      hvar hα0 hα1)

/-- MP-EB CI strictly improves on Hoeffding CI (`<_γ`) when
`Var(X₀) < log(2/α) / (4 log(4/α))` (`newMain.tex:71–73`). -/
theorem gammaLt_mpeb_hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hvar_lt : variance (X 0) P < Real.log (2 / α) / (4 * Real.log (4 / α))) :
    gammaLt P (fun n ω ↦ ciWidth (mpebCI X α n ω))
      (fun n ω ↦ ciWidth (hoeffdingCI X α n ω)) := by
  have hlog2 : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have hlog4 : 0 < Real.log (4 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hlt_real : 2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (4 / α)) <
      2 * Real.sqrt (Real.log (2 / α) / 2) := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (variance_nonneg _ _),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith [(lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hlog4)).mp hvar_lt])
  rw [gammaLt_def]
  filter_upwards [firstOrderWidth_mpebCI hindep hident hL2 hα0 hα1] with ω hω
  rw [hω, firstOrderWidth_hoeffdingCI X hα0 hα1 ω, EReal.coe_lt_coe_iff]
  exact hlt_real

/-- Betting CI (untruncated) strictly improves on Hoeffding CI (`<_γ`) whenever
`0 < Var(X₀) < 1 / 4`. -/
theorem gammaLt_betting_hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hvar_pos : 0 < variance (X 0) P) (hvar_lt : variance (X 0) P < 1 / 4)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLt P
      (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω))
      (fun n ω ↦ ciWidth (hoeffdingCI X α n ω)) :=
  gammaLt_of_le_of_lt (gammaLe_betting_bernstein hX hindep hident hX01 hvar_pos hα0 hα1)
    (gammaLt_bernstein_hoeffding P X (Real.sqrt_nonneg _) ((Real.sqrt_lt_sqrt (variance_nonneg _ _)
      hvar_lt).trans_eq (by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])) hα0 hα1)

/-- Betting CI (truncated) strictly improves on Hoeffding CI (`<_γ`) whenever `Var(X₀) < 1 / 4`
(covering `Var(X₀) = 0` as well). -/
theorem gammaLt_betting_hoeffding_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar_lt : variance (X 0) P < 1 / 4)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaLt P
      (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω))
      (fun n ω ↦ ciWidth (hoeffdingCI X α n ω)) :=
  gammaLt_of_le_of_lt (gammaLe_betting_bernstein_trunc hX hindep hident hX01 hc0 hc1 hα0 hα1)
    (gammaLt_bernstein_hoeffding P X (Real.sqrt_nonneg _) ((Real.sqrt_lt_sqrt (variance_nonneg _ _)
      hvar_lt).trans_eq (by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])) hα0 hα1)

end Papers.arxiv_2310_01547
