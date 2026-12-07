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

public import Papers.arxiv_2310_01547.SamplingWithoutReplacement

/-!
# Sampling Without Replacement: PrPl-EB Limits and Fan Enclosure (arXiv:2310.01547, §6.3)

Formalizes the asymptotic numerator and denominator limits, WoR PrPl-EB limiting width, and
scaled Fan-inequality outer enclosure for the WoR betting CI from Shekhar and Ramdas (2023,
arXiv:2310.01547v2, §6.3 and Appendix F):
- Numerator limit `4 ∑ (X_i - μ̂_{i-1})² ψ_E(λ_{i,n}) → log(2/α)` a.s. (`lemma_eb_cs_width_3`,
  `lemma_eb_cs_width_3_trunc`) via a unified scaled-`ψ_E` weighted sum limit
  (`wor_psiE_weighted_sum_tendsto_of_event`).
- Denominator limit `(1/√n) ∑ λ_{i,n} (1 + i/(M - i)) → (1/ρ) (-log(1 - ρ)) √(2 log(2/α)) / σ`
  a.s. (`lemma_eb_cs_width_4`, `lemma_eb_cs_width_4_trunc`), yielding the exact WoR PrPl-EB
  first-order limiting width `2 σ √(2 log(2/α)) (ρ / (-log(1 - ρ)))`
  (`worFirstOrderWidth_prplCI`, `worFirstOrderWidth_prplCI_trunc`).
- Scaled Fan-inequality quadratic bounds (`mem_worSymmBetting_quadratic_bounds`), outer Fan
  enclosure `worBettingCI ⊆ worFanCI` (`worBettingCI_subset_worFanCI`), and deterministic Fan
  outer width limit `worFanCI_lim_of_event`.

The band approximation lemmas (`lemma:wor-lemma-2`, `lemma:wor-lemma-3`) and main comparison
(`prop:wor-limiting-width`) live in `SamplingWithoutReplacementMain`.

## Source correspondence

* `lemma:eb-cs-width-3`: `lemma_eb_cs_width_3`, `lemma_eb_cs_width_3_trunc`.
* `lemma:eb-cs-width-4`: `lemma_eb_cs_width_4`, `lemma_eb_cs_width_4_trunc`.
* `prop:wor-limiting-width` (PrPl-EB width & Fan enclosure): `worPrplLimitingWidth`,
  `worFirstOrderWidth_prplCI`, `worFirstOrderWidth_prplCI_trunc`,
  `mem_worSymmBetting_quadratic_bounds`, `worFanCI`, `worBettingCI_subset_worFanCI`,
  `worBettingLimC2`, `worFanCI_lim_of_event`.

## Formalization notes

* `newMain.tex:1797–1805` applies Fan's inequality to `X_t - m_t` as if `|X_t - m_t| ≤ 1` for all
  `m ∈ [0, 1]` and drops the factor `4` before `ψ_E` in `C_n^†`; for arbitrary `m ∈ [0, 1]` and
  `t < n`, `|X_t - m_t|` can exceed `1` up to `M / (M - t) ≤ B := 1 / (1 - ρ')` (where
  `ρ < ρ' < 1`). Rescaling by `B` yields `log(1 ± λ_t (X_t - m_t)) ≥ ± λ_t (X_t - m_t) -
  (4 / B²) ψ_E(B λ_t) (X_t - m_t)²`, whose leading quadratic coefficient `λ_t² / 2` is identical
  and recovers the exact limiting bound of `prop:wor-limiting-width`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset ProbabilityTheory

namespace Papers.arxiv_2310_01547

/-! ### 0. Private helpers for `worEventE` and tail-average variance concentration -/

private lemma worEventE_mean {Ω : Type*} {M n t : ℕ} {x : Fin M → ℝ}
    {π : Ω → Equiv.Perm (Fin M)} {ω : Ω} (hE : ω ∈ worEventE x π n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    |sampleMeanPrefix (worObs x π) t ω - worPopMean x| ≤ Real.sqrt (2 * Real.log n / t) := by
  rw [worEventE_def, Set.mem_inter_iff, worEventE1_def, Set.mem_ofPred_eq] at hE
  exact hE.1 t (Finset.mem_Icc.mpr ⟨ht1, htn⟩)

private lemma worEventE_var {Ω : Type*} {M n t : ℕ} {x : Fin M → ℝ}
    {π : Ω → Equiv.Perm (Fin M)} {ω : Ω} (hE : ω ∈ worEventE x π n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    |predVar (worObs x π) t ω - worPopVar x| ≤ 17 * Real.sqrt (Real.log n / t) := by
  rw [worEventE_def, Set.mem_inter_iff, worEventE2_def, Set.mem_ofPred_eq] at hE
  exact hE.2 t (Finset.mem_Icc.mpr ⟨ht1, htn⟩)

private lemma wor_tendsto_abs_zero {f : ℕ → ℝ} (hf : Tendsto (fun M ↦ |f M|) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hf)

private lemma wor_tendsto_abs_sub_zero {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun M ↦ |f M - L|) atTop (𝓝 0) := by
  have h := hf.sub_const L; rw [sub_self] at h
  simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp h

private lemma wor_avg_predVar_diff_tendsto {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {σ : ℝ}
    (hvar : Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2)))
    (hn_atTop : Tendsto n atTop atTop) {ω : Ω}
    (hE_ev : ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M)) :
    Tendsto (fun M : ℕ ↦
      (∑ i ∈ Finset.Ico (min (worCutoff σ (n M)) (n M)) (n M),
        |predVar (worObs (x M) (π M)) i ω - σ ^ 2|) / (n M : ℝ)) atTop (𝓝 0) := by
  have hsqrt_n : Tendsto (fun M : ℕ ↦ Real.sqrt (Real.log (n M) / n M)) atTop (𝓝 0) :=
    tendsto_sqrt_log_div_nat.comp hn_atTop
  have hvar_diff := wor_tendsto_abs_sub_zero hvar
  have hup : Tendsto (fun M : ℕ ↦
      34 * Real.sqrt (Real.log (n M) / n M) + |worPopVar (x M) - σ ^ 2|) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hsqrt_n.const_mul (34 : ℝ)).add hvar_diff
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Nat.cast_nonneg _)) ?_
  filter_upwards [hE_ev, hn_atTop.eventually (eventually_ge_atTop 2)] with M hEM hn2
  set m := min (worCutoff σ (n M)) (n M)
  have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n M) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n M))
  have hIco_sub : Finset.Ico m (n M) ⊆ Finset.Ico 1 (n M) := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi ⊢
    exact ⟨(le_min (one_le_worCutoff σ (n M)) (by omega)).trans hi.1, hi.2⟩
  have hsqrt_sum : ∑ i ∈ Finset.Ico m (n M), (1 : ℝ) / Real.sqrt i ≤ 2 * Real.sqrt (n M) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦ by positivity).trans
      (sum_inv_sqrt_Ico_le (n M))
  have hsum : ∑ i ∈ Finset.Ico m (n M), |predVar (worObs (x M) (π M)) i ω - σ ^ 2| ≤
      34 * Real.sqrt (Real.log (n M)) * Real.sqrt (n M) +
        (n M : ℝ) * |worPopVar (x M) - σ ^ 2| := by
    calc ∑ i ∈ Finset.Ico m (n M), |predVar (worObs (x M) (π M)) i ω - σ ^ 2|
        ≤ ∑ i ∈ Finset.Ico m (n M),
            (17 * Real.sqrt (Real.log (n M)) * (1 / Real.sqrt i) + |worPopVar (x M) - σ ^ 2|) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp (hIco_sub hi)).1
          have hi_le : i ≤ n M := (Finset.mem_Ico.mp hi).2.le
          have hE2 := worEventE_var hEM hi1 hi_le
          have hsq : Real.sqrt (Real.log (n M) / i) =
              Real.sqrt (Real.log (n M)) * (1 / Real.sqrt i) := by
            rw [Real.sqrt_div hlog_nn, mul_one_div]
          calc |predVar (worObs (x M) (π M)) i ω - σ ^ 2|
              ≤ |predVar (worObs (x M) (π M)) i ω - worPopVar (x M)| +
                  |worPopVar (x M) - σ ^ 2| := abs_sub_le _ _ _
            _ ≤ 17 * Real.sqrt (Real.log (n M) / i) + |worPopVar (x M) - σ ^ 2| := by
                linarith
            _ = 17 * Real.sqrt (Real.log (n M)) * (1 / Real.sqrt i) +
                  |worPopVar (x M) - σ ^ 2| := by rw [hsq]; ring
      _ = 17 * Real.sqrt (Real.log (n M)) * ∑ i ∈ Finset.Ico m (n M), (1 : ℝ) / Real.sqrt i +
            ((n M - m : ℕ) : ℝ) * |worPopVar (x M) - σ ^ 2| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul]
      _ ≤ 34 * Real.sqrt (Real.log (n M)) * Real.sqrt (n M) +
            (n M : ℝ) * |worPopVar (x M) - σ ^ 2| := by
          have h1 := mul_le_mul_of_nonneg_left hsqrt_sum
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17) (Real.sqrt_nonneg (Real.log (n M))))
          have h2 := mul_le_mul_of_nonneg_right
            (Nat.cast_le (α := ℝ).mpr (Nat.sub_le (n M) m)) (abs_nonneg (worPopVar (x M) - σ ^ 2))
          linarith
  calc (∑ i ∈ Finset.Ico m (n M), |predVar (worObs (x M) (π M)) i ω - σ ^ 2|) / n M
      ≤ (34 * Real.sqrt (Real.log (n M)) * Real.sqrt (n M) +
          (n M : ℝ) * |worPopVar (x M) - σ ^ 2|) / n M :=
        div_le_div_of_nonneg_right hsum hn_pos.le
    _ = 34 * Real.sqrt (Real.log (n M) / n M) + |worPopVar (x M) - σ ^ 2| := by
        rw [Real.sqrt_div hlog_nn]
        field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        have hsq : Real.sqrt (n M) * Real.sqrt (n M) = (n M : ℝ) := Real.mul_self_sqrt hn_pos.le
        linear_combination 34 * Real.sqrt (Real.log (n M)) * hsq

/-! ### 1. Weighted `ψ_E` sum limit (`lemma:eb-cs-width-3`) and denominator limit
(`lemma:eb-cs-width-4`) -/

/-- Unified deterministic scaled-`ψ_E` weighted sum limit on the concentration event `worEventE`:
for any scaling `B ≥ 1` and `[0, 1]`-bounded weights `d M i` whose empirical averages converge to
`L_d`, `(4 / B²) ∑_{i < n(M)} d M i * ψ_E(B λ_{i,n(M)}) → log(2/α) * L_d / σ²`. -/
lemma wor_psiE_weighted_sum_tendsto_of_event {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {σ α B L_d : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 1 ≤ B)
    (hvar : Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2)))
    (hn_atTop : Tendsto n atTop atTop) {d : ℕ → ℕ → ℝ}
    (hd0 : ∀ M i, 0 ≤ d M i) (hd1 : ∀ M i, d M i ≤ 1)
    (hd_lim : Tendsto (fun M : ℕ ↦ (∑ i ∈ Finset.range (n M), d M i) / (n M : ℝ)) atTop (𝓝 L_d))
    {ω : Ω} (hE_ev : ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M)) :
    Tendsto (fun M : ℕ ↦
      (4 / B ^ 2) * ∑ i ∈ Finset.range (n M),
        d M i * psiE (B * prplBet (worObs (x M) (π M)) α (n M) i ω))
      atTop (𝓝 (Real.log (2 / α) * L_d / σ ^ 2)) := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hL : 0 < 2 * Real.log (2 / α) := mul_pos two_pos hlog_pos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hmain : Tendsto (fun M : ℕ ↦
      (Real.log (2 / α) / σ ^ 2) * ((∑ i ∈ Finset.range (n M), d M i) / (n M : ℝ)))
      atTop (𝓝 (Real.log (2 / α) * L_d / σ ^ 2)) := by
    have h := hd_lim.const_mul (Real.log (2 / α) / σ ^ 2)
    rwa [show Real.log (2 / α) / σ ^ 2 * L_d = Real.log (2 / α) * L_d / σ ^ 2 by ring] at h
  have hbet_ev := wor_eventually_prplBet_le hσ hα0 hα1 (show 0 < 1 / (2 * B) by positivity)
    hvar hn_atTop hE_ev
  have hvar_ev : ∀ᶠ M : ℕ in atTop,
      3 * σ ^ 2 / 4 ≤ worPopVar (x M) ∧ worPopVar (x M) ≤ 5 * σ ^ 2 / 4 :=
    hvar.eventually (Icc_mem_nhds (by nlinarith) (by nlinarith))
  have ht0_sq := tendsto_worCutoff_sq_div hσ hn_atTop
  have ht0_lin := tendsto_worCutoff_div hσ hn_atTop
  have hinv_sqrt_n : Tendsto (fun M : ℕ ↦ (1 : ℝ) / Real.sqrt (n M)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_atTop))
  have havg_V := wor_avg_predVar_diff_tendsto hvar hn_atTop hE_ev
  have hpsi_err : Tendsto (fun M : ℕ ↦
      (4 / B ^ 2) * ∑ i ∈ Finset.range (n M),
        d M i * (psiE (B * prplBet (worObs (x M) (π M)) α (n M) i ω) -
          (B * prplBet (worObs (x M) (π M)) α (n M) i ω) ^ 2 / 8)) atTop (𝓝 0) := by
    set K : ℝ := 4 * Real.log (2 / α) / σ ^ 2
    have hK0 : 0 ≤ K := by positivity
    have hup : Tendsto (fun M : ℕ ↦
        (2 * B / 3) * (8 * Real.log (2 / α) * ((worCutoff σ (n M) : ℝ) ^ 2 / n M) +
          K * Real.sqrt K * ((1 : ℝ) / Real.sqrt (n M)))) atTop (𝓝 0) := by
      have h := ((ht0_sq.const_mul (8 * Real.log (2 / α))).add
        (hinv_sqrt_n.const_mul (K * Real.sqrt K))).const_mul (2 * B / 3)
      simpa only [mul_zero, add_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hbet_ev] with M hbet
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hd0 M i) ?_)
      have hlam0 : 0 ≤ B * prplBet (worObs (x M) (π M)) α (n M) i ω :=
        mul_nonneg hB0.le (prplBet_nonneg _ _ _ _ _)
      have hlam1 : B * prplBet (worObs (x M) (π M)) α (n M) i ω < 1 := by
        have hle := mul_le_mul_of_nonneg_left (hbet i (Finset.mem_range.mp hi)) hB0.le
        rw [show B * (1 / (2 * B)) = 1 / 2 by field_simp [hB0.ne']] at hle; linarith
      linarith [psiE_sub_sq_div_eight_nonneg_wor hlam0 hlam1]
    · filter_upwards [hE_ev, hvar_ev, hbet_ev, hn_atTop.eventually (eventually_ge_atTop 2)] with
        M hEM ⟨hlo, hhi⟩ hbet hn2
      set X := worObs (x M) (π M)
      set t₀ := worCutoff σ (n M)
      set m := min t₀ (n M)
      have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr (by omega)
      have hstep : (4 / B ^ 2) * ∑ i ∈ Finset.range (n M),
            d M i * (psiE (B * prplBet X α (n M) i ω) -
              (B * prplBet X α (n M) i ω) ^ 2 / 8) ≤
          (2 * B / 3) * ∑ i ∈ Finset.range (n M), (prplBet X α (n M) i ω) ^ 3 := by
        calc (4 / B ^ 2) * ∑ i ∈ Finset.range (n M),
              d M i * (psiE (B * prplBet X α (n M) i ω) -
                (B * prplBet X α (n M) i ω) ^ 2 / 8)
            ≤ (4 / B ^ 2) * ∑ i ∈ Finset.range (n M), (B * prplBet X α (n M) i ω) ^ 3 / 6 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
              have hlam0 : 0 ≤ B * prplBet X α (n M) i ω :=
                mul_nonneg hB0.le (prplBet_nonneg _ _ _ _ _)
              have hlam_half : B * prplBet X α (n M) i ω ≤ 1 / 2 := by
                have hle := mul_le_mul_of_nonneg_left (hbet i (Finset.mem_range.mp hi)) hB0.le
                rwa [show B * (1 / (2 * B)) = 1 / 2 by field_simp [hB0.ne']] at hle
              have hpsi := psiE_sub_sq_div_eight_le_wor hlam0 hlam_half
                (by norm_num : (1 : ℝ) / 2 < 1)
              have hdiff0 : 0 ≤ psiE (B * prplBet X α (n M) i ω) -
                  (B * prplBet X α (n M) i ω) ^ 2 / 8 := by
                linarith [psiE_sub_sq_div_eight_nonneg_wor hlam0 (hlam_half.trans_lt (by norm_num))]
              have h6 : (B * prplBet X α (n M) i ω) ^ 3 / (12 * (1 - (1 : ℝ) / 2)) =
                  (B * prplBet X α (n M) i ω) ^ 3 / 6 := by ring
              nlinarith [hd1 M i]
          _ = (2 * B / 3) * ∑ i ∈ Finset.range (n M), (prplBet X α (n M) i ω) ^ 3 := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hB0.ne']; ring
      refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Finset.sum_range_add_sum_Ico _ (min_le_right t₀ (n M))]
      have hpart1 : ∑ i ∈ Finset.range m, (prplBet X α (n M) i ω) ^ 3 ≤
          8 * Real.log (2 / α) * ((t₀ : ℝ) ^ 2 / n M) := by
        calc ∑ i ∈ Finset.range m, (prplBet X α (n M) i ω) ^ 3
            ≤ ∑ _i ∈ Finset.range m, (8 * Real.log (2 / α) * ((t₀ : ℝ) / n M)) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_t0 : i < t₀ := (Finset.mem_range.mp hi).trans_le (min_le_left _ _)
              have hi_n : i < n M := (Finset.mem_range.mp hi).trans_le (min_le_right _ _)
              have hlam_le1 : prplBet X α (n M) i ω ≤ 1 :=
                (hbet i hi_n).trans ((div_le_one (by positivity)).mpr (by linarith))
              have hlam_sq : (prplBet X α (n M) i ω) ^ 2 ≤
                  8 * Real.log (2 / α) * ((t₀ : ℝ) / n M) := by
                rw [prplBet_def, Real.sq_sqrt
                  (div_nonneg hL.le (mul_nonneg hn_pos.le (predVar_pos X i ω).le))]
                have hinv := inv_predVar_le_of_lt_worCutoff X hi_t0 ω
                calc 2 * Real.log (2 / α) / ((n M : ℝ) * predVar X i ω)
                    = (2 * Real.log (2 / α) / n M) * (predVar X i ω)⁻¹ := by ring
                  _ ≤ (2 * Real.log (2 / α) / n M) * (4 * (t₀ : ℝ)) :=
                      mul_le_mul_of_nonneg_left hinv (by positivity)
                  _ = 8 * Real.log (2 / α) * ((t₀ : ℝ) / n M) := by ring
              have hlam0 := prplBet_nonneg X α (n M) i ω
              nlinarith [sq_nonneg (prplBet X α (n M) i ω)]
          _ = (m : ℝ) * (8 * Real.log (2 / α) * ((t₀ : ℝ) / n M)) := by simp
          _ ≤ (t₀ : ℝ) * (8 * Real.log (2 / α) * ((t₀ : ℝ) / n M)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)
          _ = 8 * Real.log (2 / α) * ((t₀ : ℝ) ^ 2 / n M) := by ring
      have hpart2 : ∑ i ∈ Finset.Ico m (n M), (prplBet X α (n M) i ω) ^ 3 ≤
          K * Real.sqrt K * ((1 : ℝ) / Real.sqrt (n M)) := by
        calc ∑ i ∈ Finset.Ico m (n M), (prplBet X α (n M) i ω) ^ 3
            ≤ ∑ _i ∈ Finset.Ico m (n M), ((K / n M) * Real.sqrt (K / n M)) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_n : i < n M := (Finset.mem_Ico.mp hi).2
              have hi_t0 : t₀ ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
              have hV := (predVar_mem_of_ge_worCutoff hσ hEM hlo hhi hi_t0 hi_n.le).1
              have hsq : (prplBet X α (n M) i ω) ^ 2 ≤ K / n M := by
                rw [prplBet_def, Real.sq_sqrt
                  (div_nonneg hL.le (mul_nonneg hn_pos.le (predVar_pos X i ω).le))]
                calc 2 * Real.log (2 / α) / ((n M : ℝ) * predVar X i ω)
                    ≤ 2 * Real.log (2 / α) / ((n M : ℝ) * (σ ^ 2 / 2)) :=
                      div_le_div_of_nonneg_left hL.le (by positivity)
                        (mul_le_mul_of_nonneg_left hV hn_pos.le)
                  _ = K / n M := by dsimp [K]; ring
              have hlam_le : prplBet X α (n M) i ω ≤ Real.sqrt (K / n M) :=
                (Real.sqrt_sq (prplBet_nonneg X α (n M) i ω)).symm ▸ Real.sqrt_le_sqrt hsq
              calc (prplBet X α (n M) i ω) ^ 3
                  = (prplBet X α (n M) i ω) ^ 2 * prplBet X α (n M) i ω := by ring
                _ ≤ (K / n M) * Real.sqrt (K / n M) :=
                    mul_le_mul hsq hlam_le (prplBet_nonneg X α (n M) i ω) (by positivity)
          _ = ((n M - m : ℕ) : ℝ) * ((K / n M) * Real.sqrt (K / n M)) := by simp
          _ ≤ (n M : ℝ) * ((K / n M) * Real.sqrt (K / n M)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
          _ = K * Real.sqrt K * ((1 : ℝ) / Real.sqrt (n M)) := by
              rw [Real.sqrt_div hK0]
              field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      linarith
  have hvar_err : Tendsto (fun M : ℕ ↦
      |(4 / B ^ 2) * ∑ i ∈ Finset.range (n M),
          d M i * ((B * prplBet (worObs (x M) (π M)) α (n M) i ω) ^ 2 / 8) -
        (Real.log (2 / α) / σ ^ 2) * ((∑ i ∈ Finset.range (n M), d M i) / (n M : ℝ))|)
      atTop (𝓝 0) := by
    have hup : Tendsto (fun M : ℕ ↦
        Real.log (2 / α) * (4 * ((worCutoff σ (n M) : ℝ) ^ 2 / n M) +
          (σ ^ 2)⁻¹ * ((worCutoff σ (n M) : ℝ) / n M) +
          (2 / σ ^ 4) * ((∑ i ∈ Finset.Ico (min (worCutoff σ (n M)) (n M)) (n M),
            |predVar (worObs (x M) (π M)) i ω - σ ^ 2|) / (n M : ℝ)))) atTop (𝓝 0) := by
      have h := (((ht0_sq.const_mul (4 : ℝ)).add (ht0_lin.const_mul (σ ^ 2)⁻¹)).add
        (havg_V.const_mul (2 / σ ^ 4))).const_mul (Real.log (2 / α))
      simpa only [mul_zero, add_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hE_ev, hvar_ev, hn_atTop.eventually (eventually_ge_atTop 2)] with
      M hEM ⟨hlo, hhi⟩ hn2
    set X := worObs (x M) (π M)
    set t₀ := worCutoff σ (n M)
    set m := min t₀ (n M)
    have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr (by omega)
    have hrewrite : (4 / B ^ 2) * ∑ i ∈ Finset.range (n M),
          d M i * ((B * prplBet X α (n M) i ω) ^ 2 / 8) -
        (Real.log (2 / α) / σ ^ 2) * ((∑ i ∈ Finset.range (n M), d M i) / (n M : ℝ)) =
        (Real.log (2 / α) / n M) * ∑ i ∈ Finset.range (n M),
          d M i * ((predVar X i ω)⁻¹ - (σ ^ 2)⁻¹) := by
      have hterm : ∀ i, (4 / B ^ 2) * (d M i * ((B * prplBet X α (n M) i ω) ^ 2 / 8)) =
          (Real.log (2 / α) / n M) * (d M i * (predVar X i ω)⁻¹) := fun i ↦ by
        rw [prplBet_def, mul_pow,
          Real.sq_sqrt (div_nonneg hL.le (mul_nonneg hn_pos.le (predVar_pos X i ω).le))]
        field_simp [hB0.ne', hn_pos.ne', (predVar_pos X i ω).ne']; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
        show (Real.log (2 / α) / σ ^ 2) * ((∑ i ∈ Finset.range (n M), d M i) / (n M : ℝ)) =
          (Real.log (2 / α) / n M) * ∑ i ∈ Finset.range (n M), d M i * (σ ^ 2)⁻¹ by
            rw [← Finset.sum_mul]; ring,
        ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrewrite, abs_mul, abs_of_pos (div_pos hlog_pos hn_pos)]
    have habs_sum : |∑ i ∈ Finset.range (n M), d M i * ((predVar X i ω)⁻¹ - (σ ^ 2)⁻¹)| ≤
        ∑ i ∈ Finset.range (n M), |(predVar X i ω)⁻¹ - (σ ^ 2)⁻¹| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hd0 M i)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hd1 M i))
    have hsplit_le : (∑ i ∈ Finset.range (n M), |(predVar X i ω)⁻¹ - (σ ^ 2)⁻¹|) / n M ≤
        4 * ((t₀ : ℝ) ^ 2 / n M) + (σ ^ 2)⁻¹ * ((t₀ : ℝ) / n M) +
          (2 / σ ^ 4) * ((∑ i ∈ Finset.Ico m (n M), |predVar X i ω - σ ^ 2|) / n M) := by
      rw [← Finset.sum_range_add_sum_Ico _ (min_le_right t₀ (n M)), add_div]
      have hp1 : (∑ i ∈ Finset.range m, |(predVar X i ω)⁻¹ - (σ ^ 2)⁻¹|) / n M ≤
          4 * ((t₀ : ℝ) ^ 2 / n M) + (σ ^ 2)⁻¹ * ((t₀ : ℝ) / n M) := by
        have hs : ∑ i ∈ Finset.range m, |(predVar X i ω)⁻¹ - (σ ^ 2)⁻¹| ≤
            (t₀ : ℝ) * (4 * (t₀ : ℝ) + (σ ^ 2)⁻¹) := by
          calc ∑ i ∈ Finset.range m, |(predVar X i ω)⁻¹ - (σ ^ 2)⁻¹|
              ≤ ∑ _i ∈ Finset.range m, (4 * (t₀ : ℝ) + (σ ^ 2)⁻¹) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hinv := inv_predVar_le_of_lt_worCutoff X
                  ((Finset.mem_range.mp hi).trans_le (min_le_left _ _)) ω
                exact (abs_sub _ _).trans (by
                  rw [abs_of_nonneg (inv_nonneg.mpr (predVar_pos X i ω).le),
                    abs_of_nonneg (inv_nonneg.mpr hσ2.le)]; linarith)
            _ = (m : ℝ) * (4 * (t₀ : ℝ) + (σ ^ 2)⁻¹) := by simp [Finset.sum_const]; ring
            _ ≤ (t₀ : ℝ) * (4 * (t₀ : ℝ) + (σ ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)
        exact (div_le_div_of_nonneg_right hs hn_pos.le).trans_eq (by ring)
      have hp2 : (∑ i ∈ Finset.Ico m (n M), |(predVar X i ω)⁻¹ - (σ ^ 2)⁻¹|) / n M ≤
          (2 / σ ^ 4) * ((∑ i ∈ Finset.Ico m (n M), |predVar X i ω - σ ^ 2|) / n M) := by
        rw [← mul_div_assoc, Finset.mul_sum]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_) hn_pos.le
        have hi_n : i < n M := (Finset.mem_Ico.mp hi).2
        have hi_t0 : t₀ ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
        have hV := (predVar_mem_of_ge_worCutoff hσ hEM hlo hhi hi_t0 hi_n.le).1
        have hVp : 0 < predVar X i ω := predVar_pos X i ω
        rw [show (predVar X i ω)⁻¹ - (σ ^ 2)⁻¹ = (σ ^ 2 - predVar X i ω) / (predVar X i ω * σ ^ 2)
            by field_simp [hVp.ne', hσ2.ne'],
          abs_div, abs_sub_comm, abs_of_pos (mul_pos hVp hσ2)]
        calc |predVar X i ω - σ ^ 2| / (predVar X i ω * σ ^ 2)
            ≤ |predVar X i ω - σ ^ 2| / ((σ ^ 2 / 2) * σ ^ 2) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
                (mul_le_mul_of_nonneg_right hV hσ2.le)
          _ = (2 / σ ^ 4) * |predVar X i ω - σ ^ 2| := by field_simp [hσ2.ne']
      linarith
    calc (Real.log (2 / α) / n M) *
          |∑ i ∈ Finset.range (n M), d M i * ((predVar X i ω)⁻¹ - (σ ^ 2)⁻¹)|
        ≤ Real.log (2 / α) *
            ((∑ i ∈ Finset.range (n M), |(predVar X i ω)⁻¹ - (σ ^ 2)⁻¹|) / n M) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right habs_sum hn_pos.le) hlog_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hsplit_le hlog_pos.le
  have htot := (hpsi_err.add (wor_tendsto_abs_zero hvar_err)).add hmain
  rw [zero_add, zero_add] at htot
  refine htot.congr fun M ↦ ?_
  rw [add_assoc, sub_add_cancel, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Average squared prediction residuals `(1/n) ∑_{i < n} (X_i - μ̂_i)²` converge to `σ²`
deterministically on `worEventE`. -/
lemma wor_pred_sq_avg_tendsto_of_event {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {σ : ℝ}
    (hvar : Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2)))
    (hn_atTop : Tendsto n atTop atTop) {ω : Ω}
    (hE_ev : ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M)) :
    Tendsto (fun M : ℕ ↦
      (∑ i ∈ Finset.range (n M),
        (worObs (x M) (π M) i ω - sampleMeanPrefix (worObs (x M) (π M)) i ω) ^ 2) / (n M : ℝ))
      atTop (𝓝 (σ ^ 2)) := by
  have hV_lim : Tendsto (fun M : ℕ ↦ predVar (worObs (x M) (π M)) (n M) ω) atTop (𝓝 (σ ^ 2)) := by
    have hdiff0 : Tendsto (fun M : ℕ ↦
        |predVar (worObs (x M) (π M)) (n M) ω - worPopVar (x M)|) atTop (𝓝 0) := by
      have h17 : Tendsto (fun M : ℕ ↦ 17 * Real.sqrt (Real.log (n M) / n M)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_sqrt_log_div_nat.comp hn_atTop).const_mul (17 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h17
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [hE_ev, hn_atTop.eventually (eventually_ge_atTop 1)] with M hEM hn1
      exact worEventE_var hEM hn1 le_rfl
    simpa only [sub_add_cancel, zero_add] using (wor_tendsto_abs_zero hdiff0).add hvar
  have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / n M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_atTop)
  have hcomb := hV_lim.sub (hinv.const_mul ((1 : ℝ) / 4))
  simp only [mul_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hn_atTop.eventually (eventually_ge_atTop 1)] with M hn1
  have hn_ne : (n M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [predVar_def, show n M ≠ 0 by omega, ↓reduceIte]
  field_simp [hn_ne]; ring

/-- Average squared centered observations `(1/n) ∑_{i < n} (X_i - μ_M)²` converge to `σ²`
deterministically on `worEventE`. -/
lemma wor_centered_sq_avg_tendsto_of_event {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {σ : ℝ}
    (hx : ∀ M i, x M i ∈ Set.Icc (0 : ℝ) 1)
    (hvar : Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2)))
    (hn_atTop : Tendsto n atTop atTop)
    (hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M) {ω : Ω}
    (hE_ev : ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M)) :
    Tendsto (fun M : ℕ ↦
      (∑ i ∈ Finset.range (n M), (worObs (x M) (π M) i ω - worPopMean (x M)) ^ 2) / (n M : ℝ))
      atTop (𝓝 (σ ^ 2)) := by
  have hpred := wor_pred_sq_avg_tendsto_of_event hvar hn_atTop hE_ev
  have hdiff0 : Tendsto (fun M : ℕ ↦
      |(∑ i ∈ Finset.range (n M), (worObs (x M) (π M) i ω - worPopMean (x M)) ^ 2) / (n M : ℝ) -
        (∑ i ∈ Finset.range (n M),
          (worObs (x M) (π M) i ω - sampleMeanPrefix (worObs (x M) (π M)) i ω) ^ 2) / (n M : ℝ)|)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / n M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_atTop)
    have hsqrt : Tendsto (fun M : ℕ ↦ Real.sqrt (Real.log (n M) / n M)) atTop (𝓝 0) :=
      tendsto_sqrt_log_div_nat.comp hn_atTop
    have hup : Tendsto (fun M : ℕ ↦
        3 * ((1 : ℝ) / n M) + 6 * Real.sqrt 2 * Real.sqrt (Real.log (n M) / n M)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (hinv.const_mul 3).add (hsqrt.const_mul (6 * Real.sqrt 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hE_ev, hn_le, hn_atTop.eventually (eventually_ge_atTop 2)] with
      M hEM ⟨_, hnM⟩ hn2
    set X := worObs (x M) (π M)
    set μ := worPopMean (x M)
    have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr (by omega)
    have hμ01 := worPopMean_mem_Icc (by omega : 1 ≤ M) (hx M)
    have hlog_nn : 0 ≤ Real.log (n M) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n M))
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn_pos]
    have hpt : ∀ i ∈ Finset.range (n M),
        |(X i ω - μ) ^ 2 - (X i ω - sampleMeanPrefix X i ω) ^ 2| ≤
          3 * |sampleMeanPrefix X i ω - μ| := fun i _ ↦ by
      have hXi := worObs_mem_Icc (hx M) (π M) i ω
      have hmi := sampleMeanPrefix_mem_Icc (fun j ↦ worObs_mem_Icc (hx M) (π M) j ω) i
      have h1 : |X i ω - μ| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hXi.1, hμ01.2], by linarith [hXi.2, hμ01.1]⟩
      have h2 : |sampleMeanPrefix X i ω - μ| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hmi.1, hμ01.2], by linarith [hmi.2, hμ01.1]⟩
      rw [show (X i ω - μ) ^ 2 - (X i ω - sampleMeanPrefix X i ω) ^ 2 =
          (2 * (X i ω - μ) - (sampleMeanPrefix X i ω - μ)) * (sampleMeanPrefix X i ω - μ) by ring,
        abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |2 * (X i ω - μ) - (sampleMeanPrefix X i ω - μ)|
          ≤ |2 * (X i ω - μ)| + |sampleMeanPrefix X i ω - μ| := abs_sub _ _
        _ = 2 * |X i ω - μ| + |sampleMeanPrefix X i ω - μ| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 3 := by linarith
    have hsum_abs : ∑ i ∈ Finset.range (n M), |sampleMeanPrefix X i ω - μ| ≤
        1 + 2 * Real.sqrt (2 * Real.log (n M)) * Real.sqrt (n M) := by
      rw [show Finset.range (n M) = insert 0 (Finset.Ico 1 (n M)) by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp)]
      have h0 : |sampleMeanPrefix X 0 ω - μ| ≤ 1 := by
        rw [sampleMeanPrefix_zero]; exact abs_le.mpr ⟨by linarith [hμ01.2], by linarith [hμ01.1]⟩
      have hrest : ∑ i ∈ Finset.Ico 1 (n M), |sampleMeanPrefix X i ω - μ| ≤
          2 * Real.sqrt (2 * Real.log (n M)) * Real.sqrt (n M) := by
        calc ∑ i ∈ Finset.Ico 1 (n M), |sampleMeanPrefix X i ω - μ|
            ≤ ∑ i ∈ Finset.Ico 1 (n M), Real.sqrt (2 * Real.log (n M)) * (1 / Real.sqrt i) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hE1 := worEventE_mean hEM (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le
              rwa [Real.sqrt_div (mul_nonneg two_pos.le hlog_nn), ← mul_one_div] at hE1
          _ = Real.sqrt (2 * Real.log (n M)) *
                ∑ i ∈ Finset.Ico 1 (n M), (1 : ℝ) / Real.sqrt i := (Finset.mul_sum _ _ _).symm
          _ ≤ Real.sqrt (2 * Real.log (n M)) * (2 * Real.sqrt (n M)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sqrt_Ico_le (n M)) (Real.sqrt_nonneg _)
          _ = 2 * Real.sqrt (2 * Real.log (n M)) * Real.sqrt (n M) := by ring
      linarith
    have hbound : |∑ i ∈ Finset.range (n M),
          ((X i ω - μ) ^ 2 - (X i ω - sampleMeanPrefix X i ω) ^ 2)| ≤
        3 * (1 + 2 * Real.sqrt (2 * Real.log (n M)) * Real.sqrt (n M)) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)).trans
        (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_abs (by norm_num))
    calc |∑ i ∈ Finset.range (n M),
            ((X i ω - μ) ^ 2 - (X i ω - sampleMeanPrefix X i ω) ^ 2)| / n M
        ≤ 3 * (1 + 2 * Real.sqrt (2 * Real.log (n M)) * Real.sqrt (n M)) / n M :=
          div_le_div_of_nonneg_right hbound hn_pos.le
      _ = 3 * ((1 : ℝ) / n M) + 6 * Real.sqrt 2 * Real.sqrt (Real.log (n M) / n M) := by
          rw [Real.sqrt_mul two_pos.le, Real.sqrt_div hlog_nn]
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
          have hsq : Real.sqrt (n M) * Real.sqrt (n M) = (n M : ℝ) := Real.mul_self_sqrt hn_pos.le
          linear_combination 6 * Real.sqrt 2 * Real.sqrt (Real.log (n M)) * hsq
  simpa only [sub_add_cancel, zero_add] using (wor_tendsto_abs_zero hdiff0).add hpred

/-- **Lemma `lemma:eb-cs-width-3` (`newMain.tex:1766–1772`)**: under `WorLimitingAssumption` and
`n M / M → ρ > 0`, `4 ∑_{i < n(M)} (X_i - μ̂_i)² ψ_E(λ_{i,n(M)}) → log(2/α)` almost surely. -/
theorem lemma_eb_cs_width_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} (hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦
      4 * ∑ i ∈ Finset.range (n M),
        (worObs (x M) (π M) i ω - sampleMeanPrefix (worObs (x M) (π M)) i ω) ^ 2 *
          psiE (prplBet (worObs (x M) (π M)) α (n M) i ω))
      atTop (𝓝 (Real.log (2 / α))) := by
  obtain ⟨hx, hσ, hvar⟩ := worLimitingAssumption_iff.mp hA
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  filter_upwards [(lemma_eb_cs_width_2 hx hπ hρ0 hn_le hn_ratio).2.1] with ω hE_ev
  have h := wor_psiE_weighted_sum_tendsto_of_event (B := 1) hσ hα0 hα1 le_rfl hvar hn_atTop
    (d := fun M i ↦ (worObs (x M) (π M) i ω - sampleMeanPrefix (worObs (x M) (π M)) i ω) ^ 2)
    (fun _ _ ↦ sq_nonneg _)
    (fun M i ↦ by
      have hXi := worObs_mem_Icc (hx M) (π M) i ω
      have hmi := sampleMeanPrefix_mem_Icc (fun j ↦ worObs_mem_Icc (hx M) (π M) j ω) i
      nlinarith [hXi.1, hXi.2, hmi.1, hmi.2])
    (wor_pred_sq_avg_tendsto_of_event hvar hn_atTop hE_ev) hE_ev
  rw [mul_div_cancel_right₀ _ (sq_pos_of_pos hσ).ne'] at h
  simpa only [one_pow, div_one, one_mul] using h

/-- Truncated-bet version of `lemma_eb_cs_width_3`. -/
theorem lemma_eb_cs_width_3_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α c ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc0 : 0 < c) (hρ0 : 0 < ρ)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} (hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦
      4 * ∑ i ∈ Finset.range (n M),
        (worObs (x M) (π M) i ω - sampleMeanPrefix (worObs (x M) (π M)) i ω) ^ 2 *
          psiE (prplBetTrunc (worObs (x M) (π M)) c α (n M) i ω))
      atTop (𝓝 (Real.log (2 / α))) := by
  obtain ⟨hx, hσ, hvar⟩ := worLimitingAssumption_iff.mp hA
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  filter_upwards [(lemma_eb_cs_width_2 hx hπ hρ0 hn_le hn_ratio).2.1,
    lemma_eb_cs_width_3 hA hα0 hα1 hρ0 hπ hn_le hn_ratio] with ω hE_ev hω
  refine hω.congr' ?_
  filter_upwards [wor_eventually_prplBet_le hσ hα0 hα1 hc0 hvar hn_atTop hE_ev] with M hbet
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
    rw [prplBetTrunc_def, min_eq_right (hbet i (Finset.mem_range.mp hi))]

/-- Deterministic denominator limit on `worEventE`:
`(1 / √n) ∑_{i < n} λ_{i,n} (1 + i / (M - i)) → (1 / ρ) (-log(1 - ρ)) (√(2 log(2/α)) / σ)`. -/
lemma wor_weighted_bet_sum_tendsto_of_event {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {σ α ρ : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hvar : Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2)))
    (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) {ω : Ω}
    (hE_ev : ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M)) :
    Tendsto (fun M : ℕ ↦
      (1 / Real.sqrt (n M)) * ∑ i ∈ Finset.range (n M),
        prplBet (worObs (x M) (π M)) α (n M) i ω * worWeight M i)
      atTop (𝓝 ((1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ))) := by
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hL : 0 < 2 * Real.log (2 / α) := mul_pos two_pos hlog_pos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  set ρ' : ℝ := (1 + ρ) / 2
  have hρ_lt_ρ' : ρ < ρ' := by dsimp [ρ']; linarith
  have hρ'1 : ρ' < 1 := by dsimp [ρ']; linarith
  set B : ℝ := 1 / (1 - ρ')
  have hB0 : 0 < B := div_pos one_pos (sub_pos.mpr hρ'1)
  have hmain : Tendsto (fun M : ℕ ↦
      (1 / Real.sqrt (n M)) * ∑ i ∈ Finset.range (n M),
        (Real.sqrt (2 * Real.log (2 / α) / ((n M : ℝ) * σ ^ 2))) * worWeight M i)
      atTop (𝓝 ((1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ))) := by
    have hinv_ratio : Tendsto (fun M : ℕ ↦ (M : ℝ) / n M) atTop (𝓝 (1 / ρ)) := by
      have h := hn_ratio.inv₀ hρ0.ne'; rw [← one_div] at h
      exact h.congr fun M ↦ inv_div (n M : ℝ) (M : ℝ)
    have hprod := (hinv_ratio.mul (wor_harmonic_diff_tendsto hρ1 hn_lt hn_ratio)).mul_const
      (Real.sqrt (2 * Real.log (2 / α)) / σ)
    refine hprod.congr' ?_
    filter_upwards [hn_lt] with M ⟨hn1, hnM⟩
    have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr hn1
    have hsum_w : ∑ i ∈ Finset.range (n M), worWeight M i =
        (M : ℝ) * ∑ i ∈ Finset.range (n M), (1 : ℝ) / ((M : ℝ) - i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [worWeight_eq_div ((Finset.mem_range.mp hi).trans hnM), mul_one_div]
    rw [← Finset.mul_sum, hsum_w, Real.sqrt_div hL.le, Real.sqrt_mul hn_pos.le,
      Real.sqrt_sq hσ.le]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', hσ.ne']
    rw [Real.sq_sqrt hn_pos.le]; ring
  have herr_abs : Tendsto (fun M : ℕ ↦
      |(1 / Real.sqrt (n M)) * ∑ i ∈ Finset.range (n M),
          prplBet (worObs (x M) (π M)) α (n M) i ω * worWeight M i -
        (1 / Real.sqrt (n M)) * ∑ i ∈ Finset.range (n M),
          (Real.sqrt (2 * Real.log (2 / α) / ((n M : ℝ) * σ ^ 2))) * worWeight M i|)
      atTop (𝓝 0) := by
    have ht0_sq := tendsto_worCutoff_sq_div hσ hn_atTop
    have ht0_lin := tendsto_worCutoff_div hσ hn_atTop
    have havg_V := wor_avg_predVar_diff_tendsto hvar hn_atTop hE_ev
    set δ : ℝ := σ ^ 2 / 2
    have hδ : 0 < δ := by positivity
    set Kδ : ℝ := 1 / (2 * δ * Real.sqrt δ)
    have hup : Tendsto (fun M : ℕ ↦
        B * Real.sqrt (2 * Real.log (2 / α)) *
          (2 * ((worCutoff σ (n M) : ℝ) ^ 2 / n M) + σ⁻¹ * ((worCutoff σ (n M) : ℝ) / n M) +
            Kδ * ((∑ i ∈ Finset.Ico (min (worCutoff σ (n M)) (n M)) (n M),
              |predVar (worObs (x M) (π M)) i ω - σ ^ 2|) / (n M : ℝ)))) atTop (𝓝 0) := by
      have h := (((ht0_sq.const_mul (2 : ℝ)).add (ht0_lin.const_mul σ⁻¹)).add
        (havg_V.const_mul Kδ)).const_mul (B * Real.sqrt (2 * Real.log (2 / α)))
      simpa only [mul_zero, add_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    have hvar_ev : ∀ᶠ M : ℕ in atTop,
        3 * σ ^ 2 / 4 ≤ worPopVar (x M) ∧ worPopVar (x M) ≤ 5 * σ ^ 2 / 4 :=
      hvar.eventually (Icc_mem_nhds (by nlinarith) (by nlinarith))
    have hdiv_ev : ∀ᶠ M : ℕ in atTop, (n M : ℝ) / M ≤ ρ' :=
      hn_ratio.eventually (Iic_mem_nhds hρ_lt_ρ')
    filter_upwards [hE_ev, hvar_ev, hdiv_ev, hn_lt, hn_atTop.eventually (eventually_ge_atTop 2)]
      with M hEM ⟨hlo, hhi⟩ hdiv ⟨_, hnM⟩ hn2
    set X := worObs (x M) (π M)
    set t₀ := worCutoff σ (n M)
    set m := min t₀ (n M)
    have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr (by omega)
    have hsub_eq : (1 / Real.sqrt (n M)) * ∑ i ∈ Finset.range (n M),
          prplBet X α (n M) i ω * worWeight M i -
        (1 / Real.sqrt (n M)) * ∑ i ∈ Finset.range (n M),
          Real.sqrt (2 * Real.log (2 / α) / ((n M : ℝ) * σ ^ 2)) * worWeight M i =
        (Real.sqrt (2 * Real.log (2 / α)) / n M) * ∑ i ∈ Finset.range (n M),
          ((Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt (σ ^ 2))⁻¹) * worWeight M i := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prplBet_def, Real.sqrt_div hL.le, Real.sqrt_mul hn_pos.le,
        Real.sqrt_div hL.le, Real.sqrt_mul hn_pos.le]
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne',
        (Real.sqrt_pos.mpr (predVar_pos X i ω)).ne', (Real.sqrt_pos.mpr hσ2).ne']
      rw [Real.sq_sqrt hn_pos.le]; ring
    rw [hsub_eq, abs_mul, abs_of_pos (div_pos (Real.sqrt_pos.mpr hL) hn_pos)]
    have hsum_le : |∑ i ∈ Finset.range (n M),
          ((Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt (σ ^ 2))⁻¹) * worWeight M i| ≤
        B * ∑ i ∈ Finset.range (n M), |(Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt (σ ^ 2))⁻¹| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi_n : i < n M := Finset.mem_range.mp hi
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans (one_le_worWeight (hi_n.trans hnM)))]
      exact (mul_le_mul_of_nonneg_left (worWeight_le_of_div_le hi_n hnM hρ'1 hdiv)
        (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hsplit_le : (∑ i ∈ Finset.range (n M),
          |(Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt (σ ^ 2))⁻¹|) / n M ≤
        2 * ((t₀ : ℝ) ^ 2 / n M) + σ⁻¹ * ((t₀ : ℝ) / n M) +
          Kδ * ((∑ i ∈ Finset.Ico m (n M), |predVar X i ω - σ ^ 2|) / n M) := by
      rw [← Finset.sum_range_add_sum_Ico _ (min_le_right t₀ (n M)), add_div]
      have hp1 : (∑ i ∈ Finset.range m,
            |(Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt (σ ^ 2))⁻¹|) / n M ≤
          2 * ((t₀ : ℝ) ^ 2 / n M) + σ⁻¹ * ((t₀ : ℝ) / n M) := by
        have hs : ∑ i ∈ Finset.range m,
              |(Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt (σ ^ 2))⁻¹| ≤
            (t₀ : ℝ) * (2 * (t₀ : ℝ) + σ⁻¹) := by
          calc ∑ i ∈ Finset.range m, |(Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt (σ ^ 2))⁻¹|
              ≤ ∑ _i ∈ Finset.range m, (2 * (t₀ : ℝ) + σ⁻¹) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hinv := inv_predVar_le_of_lt_worCutoff X
                  ((Finset.mem_range.mp hi).trans_le (min_le_left _ _)) ω
                have ht01 : (1 : ℝ) ≤ t₀ := Nat.one_le_cast.mpr (one_le_worCutoff σ (n M))
                have hsqrt_inv : (Real.sqrt (predVar X i ω))⁻¹ ≤ 2 * (t₀ : ℝ) := by
                  rw [← Real.sqrt_inv]
                  exact (Real.sqrt_le_sqrt hinv).trans
                    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
                rw [Real.sqrt_sq hσ.le]
                exact (abs_sub _ _).trans (by
                  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
                    abs_of_nonneg (inv_nonneg.mpr hσ.le)]; linarith)
            _ = (m : ℝ) * (2 * (t₀ : ℝ) + σ⁻¹) := by simp [Finset.sum_const]; ring
            _ ≤ (t₀ : ℝ) * (2 * (t₀ : ℝ) + σ⁻¹) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)
        exact (div_le_div_of_nonneg_right hs hn_pos.le).trans_eq (by ring)
      have hp2 : (∑ i ∈ Finset.Ico m (n M),
            |(Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt (σ ^ 2))⁻¹|) / n M ≤
          Kδ * ((∑ i ∈ Finset.Ico m (n M), |predVar X i ω - σ ^ 2|) / n M) := by
        rw [← mul_div_assoc, Finset.mul_sum]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_) hn_pos.le
        have hi_n : i < n M := (Finset.mem_Ico.mp hi).2
        have hi_t0 : t₀ ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
        have hV := (predVar_mem_of_ge_worCutoff hσ hEM hlo hhi hi_t0 hi_n.le).1
        have hlip := abs_inv_sqrt_sub_inv_sqrt_le (b := σ ^ 2) hδ hV (by dsimp [δ]; linarith)
        exact hlip.trans_eq (by dsimp [Kδ]; ring)
      linarith
    calc (Real.sqrt (2 * Real.log (2 / α)) / n M) *
          |∑ i ∈ Finset.range (n M),
            ((Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt (σ ^ 2))⁻¹) * worWeight M i|
        ≤ B * Real.sqrt (2 * Real.log (2 / α)) *
            ((∑ i ∈ Finset.range (n M),
              |(Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt (σ ^ 2))⁻¹|) / n M) := by
          have hmul := mul_le_mul_of_nonneg_left hsum_le
            (div_nonneg (Real.sqrt_nonneg (2 * Real.log (2 / α))) hn_pos.le)
          exact hmul.trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsplit_le (by positivity)
  simpa only [sub_add_cancel, zero_add] using (wor_tendsto_abs_zero herr_abs).add hmain

/-- **Lemma `lemma:eb-cs-width-4` (`newMain.tex:1775–1781`)**: under `WorLimitingAssumption` and
`n M / M → ρ ∈ (0, 1)`, `(1/√n) ∑_{i < n} λ_{i,n} (1 + i / (M - i)) →
(1 / ρ) (-log(1 - ρ)) (√(2 log(2/α)) / σ)` almost surely. -/
theorem lemma_eb_cs_width_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦
      (1 / Real.sqrt (n M)) * ∑ i ∈ Finset.range (n M),
        prplBet (worObs (x M) (π M)) α (n M) i ω * worWeight M i)
      atTop (𝓝 ((1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ))) := by
  obtain ⟨hx, hσ, hvar⟩ := worLimitingAssumption_iff.mp hA
  have hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M := hn_lt.mono fun _ h ↦ ⟨h.1, h.2.le⟩
  filter_upwards [(lemma_eb_cs_width_2 hx hπ hρ0 hn_le hn_ratio).2.1] with ω hE_ev
  exact wor_weighted_bet_sum_tendsto_of_event hσ hα0 hα1 hρ0 hρ1 hvar hn_lt hn_ratio hE_ev

/-- Truncated-bet version of `lemma_eb_cs_width_4`. -/
theorem lemma_eb_cs_width_4_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α c ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc0 : 0 < c)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦
      (1 / Real.sqrt (n M)) * ∑ i ∈ Finset.range (n M),
        prplBetTrunc (worObs (x M) (π M)) c α (n M) i ω * worWeight M i)
      atTop (𝓝 ((1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ))) := by
  obtain ⟨hx, hσ, hvar⟩ := worLimitingAssumption_iff.mp hA
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  have hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M := hn_lt.mono fun _ h ↦ ⟨h.1, h.2.le⟩
  filter_upwards [(lemma_eb_cs_width_2 hx hπ hρ0 hn_le hn_ratio).2.1,
    lemma_eb_cs_width_4 hA hα0 hα1 hρ0 hρ1 hπ hn_lt hn_ratio] with ω hE_ev hω
  refine hω.congr' ?_
  filter_upwards [wor_eventually_prplBet_le hσ hα0 hα1 hc0 hvar hn_atTop hE_ev] with M hbet
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
    rw [prplBetTrunc_def, min_eq_right (hbet i (Finset.mem_range.mp hi))]

/-! ### 2. First-order limiting width of the WoR PrPl-EB CI -/

/-- Exact WoR PrPl-EB first-order limiting width
`2 σ √(2 log(2/α)) (ρ / (-log(1 - ρ)))` (`newMain.tex:603`). -/
noncomputable def worPrplLimitingWidth (σ α ρ : ℝ) : ℝ :=
  2 * σ * Real.sqrt (2 * Real.log (2 / α)) * (ρ / (-Real.log (1 - ρ)))

lemma worPrplLimitingWidth_def (σ α ρ : ℝ) :
    worPrplLimitingWidth σ α ρ =
      2 * σ * Real.sqrt (2 * Real.log (2 / α)) * (ρ / (-Real.log (1 - ρ))) := by rfl

/-- Exact WoR PrPl-EB first-order limiting width (`newMain.tex:603, 1783`). -/
theorem worFirstOrderWidth_prplCI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun M : ℕ ↦
        Real.sqrt (n M) * ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) α M (n M) ω))
        atTop (𝓝 (worPrplLimitingWidth σ α ρ)) ∧
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) α M (n M) ω)) ω =
        (worPrplLimitingWidth σ α ρ : EReal) := by
  obtain ⟨hx, hσ, hvar⟩ := worLimitingAssumption_iff.mp hA
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hlog_ρ : 0 < -Real.log (1 - ρ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  have hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M := hn_lt.mono fun _ h ↦ ⟨h.1, h.2.le⟩
  filter_upwards [(lemma_eb_cs_width_2 hx hπ hρ0 hn_le hn_ratio).2.1,
    lemma_eb_cs_width_3 hA hα0 hα1 hρ0 hπ hn_le hn_ratio,
    lemma_eb_cs_width_4 hA hα0 hα1 hρ0 hρ1 hπ hn_lt hn_ratio] with ω hE_ev hnum hden
  have hnum_tot : Tendsto (fun M : ℕ ↦
      2 * (Real.log (2 / α) + 4 * ∑ i ∈ Finset.range (n M),
        (worObs (x M) (π M) i ω - sampleMeanPrefix (worObs (x M) (π M)) i ω) ^ 2 *
          psiE (prplBet (worObs (x M) (π M)) α (n M) i ω)))
      atTop (𝓝 (4 * Real.log (2 / α))) := by
    have h := (hnum.const_add (Real.log (2 / α))).const_mul 2
    rwa [show 2 * (Real.log (2 / α) + Real.log (2 / α)) = 4 * Real.log (2 / α) by ring] at h
  have hden_pos : 0 < (1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ) := by
    positivity
  have hquot := hnum_tot.div hden hden_pos.ne'
  have hlim_eq : 4 * Real.log (2 / α) /
      ((1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ)) =
      worPrplLimitingWidth σ α ρ := by
    rw [worPrplLimitingWidth_def]
    field_simp [hρ0.ne', hlog_ρ.ne', hσ.ne', (Real.sqrt_pos.mpr (mul_pos two_pos hlog_pos)).ne']
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [hlim_eq] at hquot
  have htend : Tendsto (fun M : ℕ ↦
      Real.sqrt (n M) * ciWidth (worPrplCI (worObs (x M) (π M))
        (prplBet (worObs (x M) (π M)) α (n M)) α M (n M) ω))
      atTop (𝓝 (worPrplLimitingWidth σ α ρ)) := by
    refine hquot.congr' ?_
    filter_upwards [hn_lt,
      wor_eventually_prplBet_le hσ hα0 hα1 (show (0 : ℝ) < 1 / 2 by norm_num)
        hvar hn_atTop hE_ev] with M ⟨hn1, hnM⟩ hbet
    have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr hn1
    dsimp only [Pi.div_apply]
    rw [ciWidth_worPrplCI _ _ hα0 hα1 hnM.le (fun _ _ ↦ prplBet_nonneg _ _ _ _ _)
        (fun i hi ↦ (hbet i hi).trans_lt (by norm_num)),
      worPrplWidth_def, worPrplHalfWidth_def]
    have hcomm : ∑ i ∈ Finset.range (n M),
        (worObs (x M) (π M) i ω - sampleMeanPrefix (worObs (x M) (π M)) i ω) ^ 2 *
          psiE (prplBet (worObs (x M) (π M)) α (n M) i ω) =
        ∑ i ∈ Finset.range (n M),
          psiE (prplBet (worObs (x M) (π M)) α (n M) i ω) *
            (worObs (x M) (π M) i ω - sampleMeanPrefix (worObs (x M) (π M)) i ω) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
  exact ⟨htend, worFirstOrderWidth_of_tendsto htend⟩

/-- Truncated-bet version of `worFirstOrderWidth_prplCI`. -/
theorem worFirstOrderWidth_prplCI_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α c ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc0 : 0 < c)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun M : ℕ ↦
        Real.sqrt (n M) * ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) α M (n M) ω))
        atTop (𝓝 (worPrplLimitingWidth σ α ρ)) ∧
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) α M (n M) ω)) ω =
        (worPrplLimitingWidth σ α ρ : EReal) := by
  obtain ⟨hx, hσ, hvar⟩ := worLimitingAssumption_iff.mp hA
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  have hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M := hn_lt.mono fun _ h ↦ ⟨h.1, h.2.le⟩
  filter_upwards [(lemma_eb_cs_width_2 hx hπ hρ0 hn_le hn_ratio).2.1,
    worFirstOrderWidth_prplCI hA hα0 hα1 hρ0 hρ1 hπ hn_lt hn_ratio] with ω hE_ev ⟨htend, _⟩
  have htend' : Tendsto (fun M : ℕ ↦
      Real.sqrt (n M) * ciWidth (worPrplCI (worObs (x M) (π M))
        (prplBetTrunc (worObs (x M) (π M)) c α (n M)) α M (n M) ω))
      atTop (𝓝 (worPrplLimitingWidth σ α ρ)) := by
    refine htend.congr' ?_
    filter_upwards [wor_eventually_prplBet_le hσ hα0 hα1 hc0 hvar hn_atTop hE_ev] with M hbet
    have h1 : ∀ i ∈ Finset.range (n M),
        prplBet (worObs (x M) (π M)) α (n M) i ω =
          prplBetTrunc (worObs (x M) (π M)) c α (n M) i ω := fun i hi ↦ by
      rw [prplBetTrunc_def, min_eq_right (hbet i (Finset.mem_range.mp hi))]
    have hs1 : ∑ i ∈ Finset.range (n M),
          prplBet (worObs (x M) (π M)) α (n M) i ω *
            (worObs (x M) (π M) i ω +
              (∑ j ∈ Finset.range i, worObs (x M) (π M) j ω) / ((M : ℝ) - i)) =
        ∑ i ∈ Finset.range (n M),
          prplBetTrunc (worObs (x M) (π M)) c α (n M) i ω *
            (worObs (x M) (π M) i ω +
              (∑ j ∈ Finset.range i, worObs (x M) (π M) j ω) / ((M : ℝ) - i)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [h1 i hi]
    have hs2 : ∑ i ∈ Finset.range (n M),
          prplBet (worObs (x M) (π M)) α (n M) i ω * worWeight M i =
        ∑ i ∈ Finset.range (n M),
          prplBetTrunc (worObs (x M) (π M)) c α (n M) i ω * worWeight M i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [h1 i hi]
    have hs3 : ∑ i ∈ Finset.range (n M),
          psiE (prplBet (worObs (x M) (π M)) α (n M) i ω) *
            (worObs (x M) (π M) i ω - sampleMeanPrefix (worObs (x M) (π M)) i ω) ^ 2 =
        ∑ i ∈ Finset.range (n M),
          psiE (prplBetTrunc (worObs (x M) (π M)) c α (n M) i ω) *
            (worObs (x M) (π M) i ω - sampleMeanPrefix (worObs (x M) (π M)) i ω) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [h1 i hi]
    congr 1; simp only [worPrplCI_def, worWeightedMean_def, worPrplHalfWidth_def, hs1, hs2, hs3]
  exact ⟨htend', worFirstOrderWidth_of_tendsto htend'⟩

/-! ### 3. Scaled Fan outer enclosure, weighted mean (`lemma:wor-lemma-2`), and band approximation
(`lemma:wor-lemma-3`) -/

private lemma wor_sum_weighted_diff {Ω : Type*} (X lam : ℕ → Ω → ℝ) {M n : ℕ} (hn : n < M)
    (m : ℝ) (ω : Ω) (hD : ∑ i ∈ Finset.range n, lam i ω * worWeight M i ≠ 0) :
    ∑ i ∈ Finset.range n, lam i ω * (X i ω - worCondMean X M m i ω) =
      (∑ i ∈ Finset.range n, lam i ω * worWeight M i) *
        (worWeightedMean X lam M n ω - m) := by
  have hterm : ∀ i ∈ Finset.range n,
      lam i ω * (X i ω - worCondMean X M m i ω) =
        lam i ω * (X i ω + (∑ j ∈ Finset.range i, X j ω) / ((M : ℝ) - i)) -
          m * (lam i ω * worWeight M i) := fun i hi ↦ by
    have hiM : i < M := (Finset.mem_range.mp hi).trans hn
    have hMi : (M : ℝ) - i ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hiM).ne'
    rw [worCondMean_def, worWeight_eq_div hiM]
    field_simp [hMi]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, worWeightedMean_def,
    mul_sub, mul_div_cancel₀ _ hD, mul_comm m]

/-- Scaled Fan-inequality quadratic bounds for any point `m ∈ worBettingCI`: when `|X_t - m_t| ≤ B`
and `B λ_t < 1`, both `μ̃_n - m` and `m - μ̃_n` are bounded by
`(log(2/α) + (4 / B²) ∑ ψ_E(B λ_t) (X_t - m_t)²) / ∑ λ_t w_t`. -/
lemma mem_worSymmBetting_quadratic_bounds {Ω : Type*} {X lam : ℕ → Ω → ℝ} {α B m : ℝ}
    {M n : ℕ} {ω : Ω} (hB : 1 ≤ B) (hn : n < M)
    (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1)
    (hlam0 : ∀ t < n, 0 ≤ lam t ω) (hlamB : ∀ t < n, B * lam t ω < 1)
    (hwB : ∀ t < n, worWeight M t ≤ B)
    (hD : 0 < ∑ t ∈ Finset.range n, lam t ω * worWeight M t)
    (hm : m ∈ worBettingCI (worSymmBettingWealth X lam M) α n ω) :
    worWeightedMean X lam M n ω - m ≤
      (Real.log (2 / α) + (4 / B ^ 2) * ∑ t ∈ Finset.range n,
        psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2) /
          ∑ t ∈ Finset.range n, lam t ω * worWeight M t ∧
    m - worWeightedMean X lam M n ω ≤
      (Real.log (2 / α) + (4 / B ^ 2) * ∑ t ∈ Finset.range n,
        psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2) /
          ∑ t ∈ Finset.range n, lam t ω * worWeight M t := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨hm01, hWlt⟩ := mem_worBettingCI_iff.mp hm
  rw [worSymmBettingWealth_def] at hWlt
  have hstep : ∀ s : ℝ, |s| = 1 →
      0 < ∏ t ∈ Finset.range n, (1 + (s * lam t ω) * (X t ω - worCondMean X M m t ω)) ∧
      s * (∑ t ∈ Finset.range n, lam t ω * (X t ω - worCondMean X M m t ω)) -
          (4 / B ^ 2) * ∑ t ∈ Finset.range n,
            psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2 ≤
        Real.log (∏ t ∈ Finset.range n,
          (1 + (s * lam t ω) * (X t ω - worCondMean X M m t ω))) := fun s hs ↦ by
    have hfac : ∀ t ∈ Finset.range n,
        0 < 1 + (s * lam t ω) * (X t ω - worCondMean X M m t ω) ∧
        (s * lam t ω) * (X t ω - worCondMean X M m t ω) -
            (4 / B ^ 2) * (psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2) ≤
          Real.log (1 + (s * lam t ω) * (X t ω - worCondMean X M m t ω)) := fun t ht ↦ by
      have ht_n : t < n := Finset.mem_range.mp ht
      have ht_M : t < M := ht_n.trans hn
      have hy_abs : |s * (X t ω - worCondMean X M m t ω) / B| ≤ 1 := by
        rw [abs_div, abs_of_pos hB0, abs_mul, hs, one_mul, div_le_one hB0]
        refine (abs_sub_worCondMean_le ht_M (fun j hj ↦ hX j (hj.trans_lt ht_n)) hm01).trans ?_
        rw [← worWeight_eq_div ht_M]; exact hwB t ht_n
      have hy_lo : -1 ≤ s * (X t ω - worCondMean X M m t ω) / B := (abs_le.mp hy_abs).1
      have hlam_nn : 0 ≤ B * lam t ω := mul_nonneg hB0.le (hlam0 t ht_n)
      have hlam_lt : B * lam t ω < 1 := hlamB t ht_n
      have hprod_eq : (B * lam t ω) * (s * (X t ω - worCondMean X M m t ω) / B) =
          (s * lam t ω) * (X t ω - worCondMean X M m t ω) := by field_simp [hB0.ne']
      have hpos : 0 < 1 + (s * lam t ω) * (X t ω - worCondMean X M m t ω) := by
        rw [← hprod_eq]
        have := mul_le_mul_of_nonneg_left hy_lo hlam_nn
        linarith
      have hfan := fan_inequality hy_lo hlam_nn hlam_lt
      have hsq : (s * (X t ω - worCondMean X M m t ω) / B) ^ 2 =
          (X t ω - worCondMean X M m t ω) ^ 2 / B ^ 2 := by
        have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
        rw [div_pow, mul_pow, hs2, one_mul]
      rw [hprod_eq, hsq] at hfan
      refine ⟨hpos, ?_⟩
      linarith [show 4 * (psiE (B * lam t ω) * ((X t ω - worCondMean X M m t ω) ^ 2 / B ^ 2)) =
        (4 / B ^ 2) * (psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2) by ring]
    refine ⟨Finset.prod_pos fun t ht ↦ (hfac t ht).1, ?_⟩
    rw [Real.log_prod fun t ht ↦ (hfac t ht).1.ne', Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have := (hfac t ht).2; linarith
  obtain ⟨hWpos_p, hlog_p⟩ := hstep 1 (by simp)
  obtain ⟨hWpos_m, hlog_m⟩ := hstep (-1) (by simp)
  have hWp_eq : worBettingWealth X (fun _ ↦ lam) M m n ω =
      ∏ t ∈ Finset.range n, (1 + (1 * lam t ω) * (X t ω - worCondMean X M m t ω)) := by
    rw [worBettingWealth_def]; exact Finset.prod_congr rfl fun t _ ↦ by ring
  have hWm_eq : worBettingWealth X (fun _ t ω' ↦ -lam t ω') M m n ω =
      ∏ t ∈ Finset.range n, (1 + (-1 * lam t ω) * (X t ω - worCondMean X M m t ω)) := by
    rw [worBettingWealth_def]; exact Finset.prod_congr rfl fun t _ ↦ by ring
  rw [hWp_eq, hWm_eq] at hWlt
  have htwo_div : 2 * (1 / α) = 2 / α := by ring
  have hWp_lt : ∏ t ∈ Finset.range n,
      (1 + (1 * lam t ω) * (X t ω - worCondMean X M m t ω)) < 2 / α := by linarith
  have hWm_lt : ∏ t ∈ Finset.range n,
      (1 + (-1 * lam t ω) * (X t ω - worCondMean X M m t ω)) < 2 / α := by linarith
  have hlogp_lt := Real.log_lt_log hWpos_p hWp_lt
  have hlogm_lt := Real.log_lt_log hWpos_m hWm_lt
  rw [wor_sum_weighted_diff X lam hn m ω hD.ne'] at hlog_p hlog_m
  constructor <;> rw [le_div_iff₀ hD] <;> linarith

/-- Scaled Fan outer half-width `w̃_n^†(B) / 2` (`newMain.tex:1802`). -/
noncomputable def worFanHalfWidth {Ω : Type*} (lam : ℕ → Ω → ℝ) (α B : ℝ)
    (M n : ℕ) (ω : Ω) : ℝ :=
  (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n, psiE (B * lam t ω)) /
    ∑ t ∈ Finset.range n, lam t ω * worWeight M t

lemma worFanHalfWidth_def {Ω : Type*} (lam : ℕ → Ω → ℝ) (α B : ℝ) (M n : ℕ) (ω : Ω) :
    worFanHalfWidth lam α B M n ω =
      (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n, psiE (B * lam t ω)) /
        ∑ t ∈ Finset.range n, lam t ω * worWeight M t := by rfl

/-- Scaled Fan outer confidence interval `C_n^†(B) = [μ̃_n ± w̃_n^†(B) / 2]`
(`newMain.tex:1802`). -/
noncomputable def worFanCI {Ω : Type*} (X lam : ℕ → Ω → ℝ) (α B : ℝ)
    (M n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (worWeightedMean X lam M n ω - worFanHalfWidth lam α B M n ω)
    (worWeightedMean X lam M n ω + worFanHalfWidth lam α B M n ω)

lemma worFanCI_def {Ω : Type*} (X lam : ℕ → Ω → ℝ) (α B : ℝ) (M n : ℕ) (ω : Ω) :
    worFanCI X lam α B M n ω =
      Set.Icc (worWeightedMean X lam M n ω - worFanHalfWidth lam α B M n ω)
        (worWeightedMean X lam M n ω + worFanHalfWidth lam α B M n ω) := by rfl

lemma ciWidth_worFanCI {Ω : Type*} (X lam : ℕ → Ω → ℝ) {α B : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {M n : ℕ} (hn : n < M) {ω : Ω} (hlam0 : ∀ t < n, 0 ≤ lam t ω)
    (hlamB : ∀ t < n, B * lam t ω < 1) :
    ciWidth (worFanCI X lam α B M n ω) = 2 * worFanHalfWidth lam α B M n ω := by
  have hlog0 : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα0).mpr (by linarith))
  have hden0 : 0 ≤ ∑ t ∈ Finset.range n, lam t ω * worWeight M t :=
    Finset.sum_nonneg fun t ht ↦ mul_nonneg (hlam0 t (Finset.mem_range.mp ht))
      (zero_le_one.trans (one_le_worWeight ((Finset.mem_range.mp ht).trans hn)))
  have hpsi0 : 0 ≤ ∑ t ∈ Finset.range n, psiE (B * lam t ω) :=
    Finset.sum_nonneg fun t ht ↦ psiE_nonneg (hlamB t (Finset.mem_range.mp ht))
  have hhw0 : 0 ≤ worFanHalfWidth lam α B M n ω := by
    rw [worFanHalfWidth_def]; positivity
  rw [worFanCI_def, ciWidth_Icc (by linarith)]; ring

/-- Outer Fan enclosure `worBettingCI ⊆ worFanCI` (`newMain.tex:1802`). -/
lemma worBettingCI_subset_worFanCI {Ω : Type*} {X lam : ℕ → Ω → ℝ} {α B : ℝ}
    {M n : ℕ} {ω : Ω} (hB : 1 ≤ B) (hn : n < M)
    (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1)
    (hlam0 : ∀ t < n, 0 ≤ lam t ω) (hlamB : ∀ t < n, B * lam t ω < 1)
    (hwB : ∀ t < n, worWeight M t ≤ B)
    (hD : 0 < ∑ t ∈ Finset.range n, lam t ω * worWeight M t) :
    worBettingCI (worSymmBettingWealth X lam M) α n ω ⊆ worFanCI X lam α B M n ω := by
  intro m hm
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨hm01, _⟩ := mem_worBettingCI_iff.mp hm
  obtain ⟨hlo, hhi⟩ := mem_worSymmBetting_quadratic_bounds hB hn hX hlam0 hlamB hwB hD hm
  have hquad_le : (4 / B ^ 2) * ∑ t ∈ Finset.range n,
        psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2 ≤
      4 * ∑ t ∈ Finset.range n, psiE (B * lam t ω) := by
    have hsum : ∑ t ∈ Finset.range n,
          psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2 ≤
        B ^ 2 * ∑ t ∈ Finset.range n, psiE (B * lam t ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_n : t < n := Finset.mem_range.mp ht
      have habs : |X t ω - worCondMean X M m t ω| ≤ B :=
        (abs_sub_worCondMean_le (ht_n.trans hn) (fun j hj ↦ hX j (hj.trans_lt ht_n)) hm01).trans
          (by rw [← worWeight_eq_div (ht_n.trans hn)]; exact hwB t ht_n)
      have hsq : (X t ω - worCondMean X M m t ω) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hpsi0 := psiE_nonneg (hlamB t ht_n)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4 / B ^ 2 by positivity)
    exact hmul.trans_eq (by field_simp [hB0.ne'])
  have hdiv_le : (Real.log (2 / α) + (4 / B ^ 2) * ∑ t ∈ Finset.range n,
        psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2) /
      ∑ t ∈ Finset.range n, lam t ω * worWeight M t ≤ worFanHalfWidth lam α B M n ω := by
    rw [worFanHalfWidth_def]
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  rw [worFanCI_def, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- Limiting constant `c₂(B, ρ, σ, α) = (ρ / (-log(1 - ρ))) √(log(2/α) / 2) (σ + B² / σ)`
for the scaled Fan outer enclosure (`newMain.tex:1805`). -/
noncomputable def worBettingLimC2 (B ρ σ α : ℝ) : ℝ :=
  (ρ / (-Real.log (1 - ρ))) * Real.sqrt (Real.log (2 / α) / 2) * (σ + B ^ 2 / σ)

lemma worBettingLimC2_def (B ρ σ α : ℝ) :
    worBettingLimC2 B ρ σ α =
      (ρ / (-Real.log (1 - ρ))) * Real.sqrt (Real.log (2 / α) / 2) * (σ + B ^ 2 / σ) := by rfl

lemma worBettingLimC2_pos {B ρ σ α : ℝ} (hB : 1 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) : 0 < worBettingLimC2 B ρ σ α := by
  rw [worBettingLimC2_def]
  have hlog_ρ : 0 < -Real.log (1 - ρ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hlog_α : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  positivity

/-- Deterministic Fan outer width limit on `worEventE` (`newMain.tex:1805`):
`√(n M) * ciWidth (worFanCI ...) → 2 * worBettingLimC2 B ρ σ α`. -/
lemma worFanCI_lim_of_event {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {B ρ σ α : ℝ}
    (hB : 1 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hvar : Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2)))
    (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) {ω : Ω}
    (hE_ev : ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M)) :
    Tendsto (fun M : ℕ ↦
      Real.sqrt (n M) * ciWidth (worFanCI (worObs (x M) (π M))
        (prplBet (worObs (x M) (π M)) α (n M)) α B M (n M) ω))
      atTop (𝓝 (2 * worBettingLimC2 B ρ σ α)) := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hlog_α : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hlog_ρ : 0 < -Real.log (1 - ρ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  have h1_lim : Tendsto (fun M : ℕ ↦
      (∑ _i ∈ Finset.range (n M), (1 : ℝ)) / (n M : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn_atTop.eventually (eventually_ge_atTop 1)] with M hn1
    have hn_ne : (n M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hn_ne]
  have hpsi_B := (wor_psiE_weighted_sum_tendsto_of_event hσ hα0 hα1 hB hvar hn_atTop
    (d := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) h1_lim hE_ev).const_mul
    (B ^ 2)
  have hpsi_4 : Tendsto (fun M : ℕ ↦
      4 * ∑ i ∈ Finset.range (n M),
        psiE (B * prplBet (worObs (x M) (π M)) α (n M) i ω))
      atTop (𝓝 (B ^ 2 * (Real.log (2 / α) * 1 / σ ^ 2))) :=
    hpsi_B.congr fun M ↦ by simp only [one_mul]; field_simp [hB0.ne']
  have hnum : Tendsto (fun M : ℕ ↦
      2 * (Real.log (2 / α) + 4 * ∑ i ∈ Finset.range (n M),
        psiE (B * prplBet (worObs (x M) (π M)) α (n M) i ω)))
      atTop (𝓝 (2 * (Real.log (2 / α) * (1 + B ^ 2 / σ ^ 2)))) := by
    have h := (hpsi_4.const_add (Real.log (2 / α))).const_mul 2
    rwa [show 2 * (Real.log (2 / α) + B ^ 2 * (Real.log (2 / α) * 1 / σ ^ 2)) =
      2 * (Real.log (2 / α) * (1 + B ^ 2 / σ ^ 2)) by ring] at h
  have hden := wor_weighted_bet_sum_tendsto_of_event hσ hα0 hα1 hρ0 hρ1 hvar hn_lt hn_ratio hE_ev
  have hden_pos : 0 < (1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ) := by
    positivity
  have hquot := hnum.div hden hden_pos.ne'
  have hlim_eq : 2 * (Real.log (2 / α) * (1 + B ^ 2 / σ ^ 2)) /
      ((1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ)) =
      2 * worBettingLimC2 B ρ σ α := by
    rw [worBettingLimC2_def]
    have hsq1 : Real.sqrt (Real.log (2 / α) / 2) * Real.sqrt (2 * Real.log (2 / α)) =
        Real.log (2 / α) := by
      rw [← Real.sqrt_mul (by positivity),
        show Real.log (2 / α) / 2 * (2 * Real.log (2 / α)) = Real.log (2 / α) ^ 2 by ring,
        Real.sqrt_sq hlog_α.le]
    have hlog_ne : Real.log (1 - ρ) ≠ 0 := (Real.log_neg (by linarith) (by linarith)).ne
    have hsr_ne : Real.sqrt (2 * Real.log (2 / α)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos two_pos hlog_α)).ne'
    calc 2 * (Real.log (2 / α) * (1 + B ^ 2 / σ ^ 2)) /
          ((1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ))
        = 2 * ((Real.sqrt (Real.log (2 / α) / 2) * Real.sqrt (2 * Real.log (2 / α))) *
            (1 + B ^ 2 / σ ^ 2)) /
          ((1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ)) := by rw [hsq1]
      _ = 2 * ((ρ / (-Real.log (1 - ρ))) * Real.sqrt (Real.log (2 / α) / 2) *
            (σ + B ^ 2 / σ)) := by field_simp [hρ0.ne', hlog_ne, hσ.ne', hsr_ne]
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [hn_lt,
    wor_eventually_prplBet_le hσ hα0 hα1 (show 0 < 1 / (2 * B) by positivity)
      hvar hn_atTop hE_ev] with M ⟨hn1, hnM⟩ hbet
  have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr hn1
  have hlamB : ∀ t < n M, B * prplBet (worObs (x M) (π M)) α (n M) t ω < 1 := fun t ht ↦ by
    have hle := mul_le_mul_of_nonneg_left (hbet t ht) hB0.le
    rw [show B * (1 / (2 * B)) = 1 / 2 by field_simp [hB0.ne']] at hle; linarith
  dsimp only [Pi.div_apply]
  rw [ciWidth_worFanCI _ _ hα0 hα1 hnM (fun _ _ ↦ prplBet_nonneg _ _ _ _ _) hlamB,
    worFanHalfWidth_def]
  field_simp [(Real.sqrt_pos.mpr hn_pos).ne']

end Papers.arxiv_2310_01547
