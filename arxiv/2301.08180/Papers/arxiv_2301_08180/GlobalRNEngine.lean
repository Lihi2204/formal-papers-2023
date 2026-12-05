module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import PaperLib.Probability.LargeDeviations.Basic
public import Papers.arxiv_2301_08180.Defs
public import TauCeti.Probability.LargeDeviations.Basic

import PaperLib.Probability.LargeDeviations.InverseContraction
import Papers.arxiv_2301_08180.ExcessAndRemark
import Papers.arxiv_2301_08180.GlobalLDP
import Papers.arxiv_2301_08180.GlobalRNEngineOne
import Papers.arxiv_2301_08180.StirlingRates
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Shared Global-Rule Radon–Nikodym Large Deviation Principle Engine

Generic Radon–Nikodym large deviation principle (`hasLDP_globalAloha_of_rn`) for the global-rule
ALOHA models `(G, IB)` and `(G, MC)` across the entire parameter range `0 < p ≤ 1`, combining
the `0 < p < 1` local ball bounds proved in this file with the `p = 1` local ball bounds from
`Papers.arxiv_2301_08180.GlobalRNEngineOne`, for Wolfgang König and Charles Kwofie, *The
throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events*
(`arXiv:2301.08180v1`, `main.tex`). All results are proved under
standard Lean axioms.

## Main declarations

- `hasLDP_globalAloha_of_rn`: full LDP for any exponentially tight family `P` of finite measures
  related to an i.i.d. Poisson empirical feature sequence `Q` by the binomial-to-Poisson
  Radon–Nikodym density on attempt slices, for all `0 < p ≤ 1`.

## Source correspondence

- `main.tex`, `§2.2` (lines 598–631, global-rule Radon–Nikodym
  LDP proof for both `(G, IB)` and `(G, MC)`).
-/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory
namespace Papers.arxiv_2301_08180

/-! ### 1. Local Ball Bounds for `0 < p < 1` and Shared Helpers -/

private lemma alohaGlobalExcessReal_nonneg {b p a : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ha₀ : 0 ≤ a) (hab : a ≤ b) : 0 ≤ alohaGlobalExcessReal b p a := by
  by_cases hne : a = b * p
  · subst hne; rw [alohaGlobalExcessReal_def, mul_div_cancel_left₀ _ hb.ne',
      div_self (sub_pos.mpr hp₁).ne', Real.log_one, mul_zero, zero_add, sub_self]
  · exact (alohaGlobalExcessReal_pos hb hp₀ hp₁ ha₀ hab hne).le

private lemma ball_slice_sum_le {W : Type*} [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] {Q : Measure (ℝ × W)} [IsFiniteMeasure Q]
    {N m : ℕ} (hN : 1 ≤ N) (x : ℝ × W) (δ : ℝ) :
    ∑ a ∈ Finset.Iic m, Q.real ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x δ) ≤
      Q.real (Metric.closedBall x δ) := by
  let S : ℕ → Set (ℝ × W) := fun a ↦ {y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x δ
  have hS_m : ∀ a, MeasurableSet (S a) := fun a ↦
    (isClosed_eq continuous_fst continuous_const).measurableSet.inter
      Metric.isOpen_ball.measurableSet
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdisj : Set.Pairwise (Finset.Iic m : Set ℕ) fun a c ↦ Disjoint (S a) (S c) := by
    intro a _ c _ hac; rw [Set.disjoint_left]; rintro y ⟨ha, _⟩ ⟨hc, _⟩
    exact hac (Nat.cast_injective ((div_left_inj₀ hNpos.ne').mp (ha.symm.trans hc)))
  simp_rw [Measure.real_def]
  rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top _ _),
    ← measure_biUnion_finset hdisj (fun a _ ↦ hS_m a), ← Measure.real_def]
  exact measureReal_mono (Set.iUnion₂_subset fun _ _ _ hy ↦ Metric.ball_subset_closedBall hy.2)

private lemma binomial_one_real_singleton (m a : ℕ) :
    (binomial m (1 : unitInterval)).real {a} = if a = m then 1 else 0 := by
  rw [binomial_real_singleton]
  split_ifs with ham
  · subst ham; simp
  · rcases le_or_gt a m with hle | hlt
    · simp [zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne hle ham)).ne']
    · simp [Nat.choose_eq_zero_of_lt hlt]

private lemma globalAloha_hub {W : Type*} [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (P Q : ℕ → Measure (ℝ × W)) [∀ N, IsFiniteMeasure (P N)]
    (hQ_prob : ∀ N, IsProbabilityMeasure (Q N))
    (I_ref : ℝ × W → ℝ≥0∞) (hLDP_Q : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) Q I_ref)
    (hP_supp : ∀ N, 1 ≤ N → P N {x : ℝ × W | ¬(0 ≤ x.1 ∧ x.1 ≤ b)} = 0)
    (hP_RN : ∀ N, 1 ≤ N → ∀ E : Set (ℝ × W), MeasurableSet E →
      (P N).real E = ∑ a ∈ Finset.Iic (alohaParticipants b N),
        ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
          (Q N).real ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ E))
    (x : ℝ × W) :
    (⨅ (δ : ℝ) (_ : 0 < δ),
      limsup (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ)))
        atTop) ≤ -(I_ref x + alohaGlobalExcess b p x.1 : EReal) := by
  have hfin_case : ∀ {ex : ℝ}, 0 ≤ ex → alohaGlobalExcess b p x.1 = ENNReal.ofReal ex →
      (∀ ε > 0, ∃ δ₁ > 0, ∀ᶠ N : ℕ in atTop, ∀ a ∈ Finset.Iic (alohaParticipants b N),
        ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x δ₁).Nonempty →
        (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a} ≤
          Real.exp (-(N : ℝ) * (ex - ε))) →
      (⨅ (δ : ℝ) (_ : 0 < δ), limsup (fun N : ℕ ↦
        (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ))) atTop) ≤
        -(I_ref x + alohaGlobalExcess b p x.1 : EReal) := by
    intro ex hex0 hex_eq hwt
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rw [hex_eq, ← EReal.coe_ennreal_add] at hz
    obtain ⟨r_ref, ε, hr0, hε, hr_case, hz_lt⟩ := exists_ref_eps_of_neg_lt hex0 hz
    obtain ⟨δ₁, hδ₁_pos, hwt_ev⟩ := hwt ε hε
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ : ∃ δ₂ > 0,
        r_ref = 0 ∨ Metric.closedBall x δ₂ ⊆ {y | ENNReal.ofReal r_ref < I_ref y} := by
      rcases hr_case with rfl | hlt
      · exact ⟨1, one_pos, Or.inl rfl⟩
      · obtain ⟨δ₂, hδ₂_pos, hsub⟩ := Metric.isOpen_iff.mp
          (hLDP_Q.lowerSemicontinuous.isOpen_preimage _) x hlt
        exact ⟨δ₂ / 2, half_pos hδ₂_pos,
          Or.inr (Metric.closedBall_subset_ball (by linarith) |>.trans hsub)⟩
    let δ : ℝ := min δ₁ δ₂
    refine iInf₂_le_of_le δ (lt_min hδ₁_pos hδ₂_pos) ?_
    have hQ_ub := refMeasure_closedBall_ub (δ := δ) hQ_prob hLDP_Q hr0 hε
      (hδ₂.imp id fun hsub ↦ (Metric.closedBall_subset_closedBall (min_le_right δ₁ δ₂)).trans hsub)
    have hmain : ∀ᶠ N : ℕ in atTop, P N (Metric.ball x δ) ≤
        ENNReal.ofReal (Real.exp (-(N : ℝ) * (r_ref + ex - 2 * ε))) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hwt_ev, hQ_ub] with N hN hw hQ
      have := hQ_prob N
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hP_RN N hN _ Metric.isOpen_ball.measurableSet]
      have hterm : ∀ a ∈ Finset.Iic (alohaParticipants b N),
          ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
            (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
            (Q N).real ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x δ) ≤
          Real.exp (-(N : ℝ) * (ex - ε)) *
            (Q N).real ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x δ) := by
        intro a ha
        rcases Set.eq_empty_or_nonempty
            ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x δ) with hemp | hne
        · simp [hemp]
        · exact mul_le_mul_of_nonneg_right
            (hw a ha (hne.mono (Set.inter_subset_inter_right _ (Metric.ball_subset_ball
              (min_le_left _ _))))) measureReal_nonneg
      calc _ ≤ Real.exp (-(N : ℝ) * (ex - ε)) * ∑ a ∈ Finset.Iic (alohaParticipants b N),
              (Q N).real ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x δ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ Real.exp (-(N : ℝ) * (ex - ε)) * (Q N).real (Metric.closedBall x δ) :=
            mul_le_mul_of_nonneg_left (ball_slice_sum_le hN x δ) (Real.exp_pos _).le
        _ ≤ Real.exp (-(N : ℝ) * (ex - ε)) * Real.exp ((N : ℝ) * (-r_ref + ε)) :=
            mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hQ)
              (Real.exp_pos _).le
        _ = Real.exp (-(N : ℝ) * (r_ref + ex - 2 * ε)) := by
            rw [← Real.exp_add]; congr 1; ring
    have hlim := limsup_mul_ennrealLog_le_of_eventually_le_exp
      (ε := fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (eventually_ge_atTop (1 : ℕ) |>.mono fun N hN ↦ inv_pos.mpr (Nat.cast_pos.mpr hN))
      (r := -(r_ref + ex - 2 * ε)) (hmain.mono fun N hN ↦ by
        simp only [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
        convert hN using 3
        ring)
    exact (hlim.trans_lt (EReal.coe_lt_coe_iff.mpr hz_lt)).le
  rcases hp₁.lt_or_eq with hp_lt | rfl
  · by_cases hmem : 0 ≤ x.1 ∧ x.1 ≤ b
    · refine hfin_case (alohaGlobalExcessReal_nonneg hb hp₀ hp_lt hmem.1 hmem.2)
        (by rw [alohaGlobalExcess_of_mem hmem.1 hmem.2 hp_lt.ne, alohaGlobalExcessReal_def])
        fun ε hε ↦ ?_
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
        (continuous_alohaGlobalExcessReal b p).continuousAt (ε / 2) (by positivity)
      refine ⟨δ₁, hδ₁_pos, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℕ),
        binomial_real_singleton_le_exp_mul_poisson hb hp₀ hp_lt (ε / 2) (by positivity)]
        with N hN hbin a ha ⟨y, hy1, hyb⟩
      have hdist : dist ((a : ℝ) / (N : ℝ)) x.1 < δ₁ := by
        rw [Metric.mem_ball, Prod.dist_eq] at hyb; exact hy1 ▸ (le_max_left _ _).trans_lt hyb
      have hex_diff := abs_lt.mp (Real.dist_eq _ _ ▸ hδ₁ hdist)
      have hpoi_pos := poissonMeasure_real_singleton_pos a
        (r := Real.toNNReal (b * p * (N : ℝ))) (Real.toNNReal_pos.mpr (by positivity))
      exact (div_le_iff₀ hpoi_pos).mpr ((hbin a (Finset.mem_Iic.mp ha)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (by nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])) hpoi_pos.le))
    · obtain ⟨δ, hδ, hbad⟩ : ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ¬(0 ≤ y.1 ∧ y.1 ≤ b) := by
        rcases (by by_contra!; exact hmem ⟨by linarith, by linarith⟩ : x.1 < 0 ∨ b < x.1) with
          h1 | h2
        · refine ⟨(-x.1) / 2, by linarith, fun y hy ⟨hy0, _⟩ ↦ ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq] at hy
          have := (le_max_left _ _).trans_lt hy; rw [Real.dist_eq, abs_lt] at this; linarith
        · refine ⟨(x.1 - b) / 2, by linarith, fun y hy ⟨_, hyb⟩ ↦ ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq] at hy
          have := (le_max_left _ _).trans_lt hy; rw [Real.dist_eq, abs_lt] at this; linarith
      refine iInf₂_le_of_le δ hδ ?_
      have hzero : ∀ᶠ N : ℕ in atTop,
          (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ)) = ⊥ := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        have hpos_inv : (0 : ℝ) < (((N : ℝ≥0) : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hN)
        simpa using (show (((((N : ℝ≥0) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P N (Metric.ball x δ)) = ⊥) by
          rw [measure_mono_null (fun y hy ↦ hbad y hy) (hP_supp N hN), ENNReal.log_zero,
            EReal.mul_bot_of_pos (EReal.coe_pos.mpr hpos_inv)])
      rw [limsup_congr hzero, limsup_const_bot]; exact bot_le
  · by_cases hxb : x.1 = b
    · refine hfin_case le_rfl (by rw [hxb, alohaGlobalExcess_one_self hb.le, ENNReal.ofReal_zero])
        fun ε hε ↦ ⟨1, one_pos, ?_⟩
      have hlim := (tendsto_order.mp (tendsto_one_div_mul_log_poisson_alohaParticipants hb)).1
        (-ε) (by linarith)
      filter_upwards [eventually_ge_atTop (1 : ℕ), hlim] with N hN hlt a _ _
      rw [alohaGlobalProb_one, binomial_one_real_singleton]
      split_ifs with ham
      · subst ham
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hpoi_pos := poissonMeasure_real_singleton_pos (alohaParticipants b N)
          (r := Real.toNNReal (b * (N : ℝ))) (Real.toNNReal_pos.mpr (by positivity))
        have hlog : -(N : ℝ) * ε ≤ Real.log
            ((poissonMeasure (Real.toNNReal (b * (N : ℝ)))).real {alohaParticipants b N}) := by
          have := mul_le_mul_of_nonneg_left hlt.le hNpos.le
          rw [show (N : ℝ) * (1 / (N : ℝ) * _) = Real.log _ by field_simp] at this
          simpa [neg_mul, mul_comm (N : ℝ) b] using this
        rw [mul_one, one_div, inv_le_comm₀ hpoi_pos (Real.exp_pos _), ← Real.exp_neg,
          show -(N : ℝ) * (0 - ε) = (N : ℝ) * ε by ring]
        exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hpoi_pos)
      · simp [(Real.exp_pos _).le]
    · rw [alohaGlobalExcess_one_of_ne hxb, EReal.coe_ennreal_top,
        EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
      let δ : ℝ := |x.1 - b| / 2
      have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hxb)) two_pos
      refine iInf₂_le_of_le δ hδ ?_
      have hm_lim := Metric.tendsto_nhds.mp (tendsto_alohaParticipants_div hb.le) δ hδ
      have hzero : ∀ᶠ N : ℕ in atTop,
          (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ)) = ⊥ := by
        filter_upwards [eventually_ge_atTop (1 : ℕ), hm_lim] with N hN hm_d
        have hreal0 : (P N).real (Metric.ball x δ) = 0 := by
          rw [hP_RN N hN _ Metric.isOpen_ball.measurableSet]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [alohaGlobalProb_one, binomial_one_real_singleton]
          split_ifs with ham
          · subst ham
            have hemp : {y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩
                Metric.ball x δ = ∅ := by
              ext y
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨hy1, hyb⟩
              rw [Metric.mem_ball, Prod.dist_eq] at hyb
              have h1 := (le_max_left _ _).trans_lt hyb
              rw [hy1, Real.dist_eq] at h1; rw [Real.dist_eq] at hm_d
              have h2 : |x.1 - (alohaParticipants b N : ℝ) / (N : ℝ)| < δ := by
                simpa [abs_sub_comm] using h1
              have h3 : |x.1 - b| < 2 * δ := by
                simpa [two_mul] using
                  (abs_sub_le x.1 ((alohaParticipants b N : ℝ) / (N : ℝ)) b).trans_lt
                    (add_lt_add h2 hm_d)
              dsimp [δ] at h3; linarith only [h3]
            simp [hemp]
          · simp
        have hpos_inv : (0 : ℝ) < (((N : ℝ≥0) : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hN)
        simpa using (show (((((N : ℝ≥0) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P N (Metric.ball x δ)) = ⊥) by
          rw [← ofReal_measureReal (measure_ne_top _ _), hreal0, ENNReal.ofReal_zero,
            ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hpos_inv)])
      rw [limsup_congr hzero, limsup_const_bot]; exact bot_le

private lemma globalAloha_lt_one_hlow_interior {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1)
    {κ_mult : ℕ} (w : ℕ → W) (P : ℕ → Measure (ℝ × W)) [∀ N, IsFiniteMeasure (P N)]
    (I_ref : ℝ × W → ℝ≥0∞)
    (hLDP_Q : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (Measure.pi fun _ : Fin (κ_mult * N) ↦
        poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))).map
          (fun z : Fin (κ_mult * N) → ℕ ↦
            ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))) I_ref)
    (hP_RN : ∀ N, 1 ≤ N → ∀ E : Set (ℝ × W), MeasurableSet E →
      (P N).real E = ∑ a ∈ Finset.Iic (alohaParticipants b N),
        ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
          ((Measure.pi fun _ : Fin (κ_mult * N) ↦
            poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))).map
            (fun z : Fin (κ_mult * N) → ℕ ↦
              ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))).real
            ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ E))
    {x : ℝ × W} (hx_oo : x.1 ∈ Set.Ioo 0 b) {δ : ℝ} (hδ : 0 < δ) :
    -(I_ref x + alohaGlobalExcess b p x.1 : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ)))
        atTop := by
  let P_poi : ∀ N, Measure (Fin (κ_mult * N) → ℕ) := fun N ↦
    Measure.pi fun _ : Fin (κ_mult * N) ↦ poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))
  let f_ref : ∀ N, (Fin (κ_mult * N) → ℕ) → ℝ × W := fun N z ↦
    ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j))
  let Q : ℕ → Measure (ℝ × W) := fun N ↦ (P_poi N).map (f_ref N)
  rcases eq_top_or_lt_top (I_ref x + alohaGlobalExcess b p x.1) with htop | hfin
  · rw [← EReal.coe_ennreal_add, htop]; simp
  have hI_fin : I_ref x ≠ ∞ := fun h ↦ by rw [h, top_add] at hfin; exact hfin.ne rfl
  have hex_eq : alohaGlobalExcess b p x.1 = ENNReal.ofReal (alohaGlobalExcessReal b p x.1) := by
    rw [alohaGlobalExcess_of_mem hx_oo.1.le hx_oo.2.le hp₁.ne, alohaGlobalExcessReal_def]
  have hex_nn := alohaGlobalExcessReal_nonneg hb hp₀ hp₁ hx_oo.1.le hx_oo.2.le
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  lift I_ref x to ℝ≥0 using hI_fin with I_nn hI_nn
  rw [hex_eq, EReal.coe_nnreal_eq_coe_real, EReal.coe_ennreal_ofReal, max_eq_left hex_nn,
    ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hz
  let ε : ℝ := (-((I_nn : ℝ) + alohaGlobalExcessReal b p x.1) - z) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ_u, hδu_pos, hδu⟩ := tendsto_uniformOn_log_binomial_div_poisson_of_isCompact
    hb hp₀ hp₁ isCompact_singleton ε hε
  let r : ℝ := min δ (min ((b - x.1) / 2) δ_u)
  have hr_pos : 0 < r := lt_min hδ (lt_min (by linarith [hx_oo.2]) hδu_pos)
  have hQ_lb : (-((I_nn : ℝ) + ε) : EReal) <
      liminf (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (Q N (Metric.ball x r)))
        atTop := by
    refine lt_of_lt_of_le ?_ (hLDP_Q.lower_bound _ Metric.isOpen_ball)
    refine EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (biInf_le I_ref (Metric.mem_ball_self hr_pos)) |>.trans_lt ?_)
    rw [← hI_nn, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  have hQ_ev : ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(N : ℝ) * ((I_nn : ℝ) + ε))) ≤ Q N (Metric.ball x r) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_lt_of_lt_liminf hQ_lb] with N hN hlt
    have hev := (coe_le_mul_ennrealLog_iff (inv_pos.mpr (Nat.cast_pos.mpr hN))).mp hlt.le
    simp only [NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv, inv_inv] at hev
    convert hev using 3
    ring
  have hN_cut : ∀ᶠ N : ℕ in atTop, (x.1 + b) / 2 ≤ (alohaParticipants b N : ℝ) / (N : ℝ) :=
    ((tendsto_order.mp (tendsto_alohaParticipants_div hb.le)).1 ((x.1 + b) / 2)
      (by linarith [hx_oo.2])).mono fun _ h ↦ h.le
  have hmain : ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((N : ℝ) * z)) ≤ P N (Metric.ball x δ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hδu, hQ_ev, hN_cut] with N hN hu hQ hm_cut
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have : IsProbabilityMeasure (Q N) := ⟨by
      dsimp only [Q]
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      ((ofReal_measureReal (measure_ne_top (P N) (Metric.ball x r))).symm ▸
        measure_mono (Metric.ball_subset_ball (show r ≤ δ from min_le_left _ _)))
    rw [hP_RN N hN _ Metric.isOpen_ball.measurableSet]
    have hQ_slice : (Q N).real (Metric.ball x r) ≤ ∑ a ∈ Finset.Iic (alohaParticipants b N),
        (Q N).real ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x r) := by
      have hf_meas : Measurable (f_ref N) := measurable_of_countable _
      have hpart : f_ref N ⁻¹' Metric.ball x r ⊆ ⋃ a ∈ Finset.Iic (alohaParticipants b N),
          f_ref N ⁻¹' ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x r) := by
        intro zv hzb
        refine Set.mem_iUnion₂.mpr ⟨∑ j, zv j, Finset.mem_Iic.mpr ?_,
          ⟨by simp [f_ref, Nat.cast_sum], hzb⟩⟩
        have h1 : dist (f_ref N zv).1 x.1 < r := by
          change f_ref N zv ∈ Metric.ball x r at hzb
          rw [Metric.mem_ball, Prod.dist_eq] at hzb; exact (le_max_left _ _).trans_lt hzb
        rw [Real.dist_eq, abs_lt] at h1
        have hr_le : r ≤ (b - x.1) / 2 :=
          (min_le_right δ (min ((b - x.1) / 2) δ_u)).trans (min_le_left ((b - x.1) / 2) δ_u)
        have h2 : ((∑ j, zv j : ℕ) : ℝ) / (N : ℝ) < (x.1 + b) / 2 := by
          dsimp [f_ref] at h1; push_cast; linarith [h1.2, hr_le]
        exact (Nat.cast_lt.mp ((div_lt_iff₀ hNpos).mp h2 |>.trans_le
          ((le_div_iff₀ hNpos).mp hm_cut))).le
      rw [Measure.real_def, show Q N = (P_poi N).map (f_ref N) from rfl,
        Measure.map_apply hf_meas Metric.isOpen_ball.measurableSet]
      calc (P_poi N (f_ref N ⁻¹' Metric.ball x r)).toReal
          ≤ (P_poi N (⋃ a ∈ Finset.Iic (alohaParticipants b N),
              f_ref N ⁻¹' ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x r))).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hpart)
        _ ≤ (∑ a ∈ Finset.Iic (alohaParticipants b N),
              P_poi N (f_ref N ⁻¹' ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩
                Metric.ball x r))).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
              (measure_biUnion_finset_le _ _)
        _ = ∑ a ∈ Finset.Iic (alohaParticipants b N),
              (Q N).real ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x r) := by
            rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Measure.map_apply hf_meas
              ((isClosed_eq continuous_fst continuous_const).measurableSet.inter
                Metric.isOpen_ball.measurableSet), ← Measure.real_def]
    have hbin_lb : ∀ a ∈ Finset.Iic (alohaParticipants b N),
        Real.exp (-(N : ℝ) * (alohaGlobalExcessReal b p x.1 + ε)) *
          (Q N).real ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x r) ≤
        ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
          (Q N).real ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x r) := by
      intro a ha
      rcases Set.eq_empty_or_nonempty
          ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x r) with hemp | ⟨y, hy1, hyb⟩
      · simp [hemp]
      · have hdist : |(a : ℝ) / (N : ℝ) - x.1| < δ_u := by
          rw [Metric.mem_ball, Prod.dist_eq] at hyb; rw [← hy1, ← Real.dist_eq]
          exact ((le_max_left _ _).trans_lt hyb).trans_le
            ((min_le_right _ _).trans (min_le_right _ _))
        have hu_a := (abs_lt.mp (hu x.1 (mem_singleton x.1) a (Finset.mem_Iic.mp ha) hdist)).2
        have hpoi_pos := poissonMeasure_real_singleton_pos a
          (r := Real.toNNReal (b * p * (N : ℝ))) (Real.toNNReal_pos.mpr (by positivity))
        have hbin_pos : 0 < (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} := by
          rw [binomial_real_singleton, coe_alohaGlobalProb_of_mem hp₀.le hp₁.le]
          exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Finset.mem_Iic.mp ha)))
            (pow_pos hp₀ a)) (pow_pos (sub_pos.mpr hp₁) _)
        have hlog : -(N : ℝ) * (alohaGlobalExcessReal b p x.1 + ε) ≤ Real.log
            ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
              (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) := by
          have := mul_le_mul_of_nonneg_left hu_a.le hNpos.le
          have hlog_eq : (N : ℝ) * (-(1 / (N : ℝ)) * Real.log
              ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
                (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a})) =
              -Real.log ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
                (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) := by
            field_simp
          rw [mul_sub, hlog_eq] at this
          linarith
        exact mul_le_mul_of_nonneg_right
          ((Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hbin_pos hpoi_pos)))
          measureReal_nonneg
    have hQ_real : Real.exp (-(N : ℝ) * ((I_nn : ℝ) + ε)) ≤ (Q N).real (Metric.ball x r) := by
      rw [Measure.real_def]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hQ
    calc Real.exp ((N : ℝ) * z)
        ≤ Real.exp (-(N : ℝ) * (alohaGlobalExcessReal b p x.1 + ε)) *
            Real.exp (-(N : ℝ) * ((I_nn : ℝ) + ε)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have : z ≤ -((I_nn : ℝ) + alohaGlobalExcessReal b p x.1) - 2 * ε := by
            dsimp [ε]; linarith
          nlinarith [hNpos]
      _ ≤ Real.exp (-(N : ℝ) * (alohaGlobalExcessReal b p x.1 + ε)) *
            (Q N).real (Metric.ball x r) :=
          mul_le_mul_of_nonneg_left hQ_real (Real.exp_pos _).le
      _ ≤ Real.exp (-(N : ℝ) * (alohaGlobalExcessReal b p x.1 + ε)) *
            ∑ a ∈ Finset.Iic (alohaParticipants b N),
              (Q N).real ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ Metric.ball x r) :=
          mul_le_mul_of_nonneg_left hQ_slice (Real.exp_pos _).le
      _ = ∑ a ∈ Finset.Iic (alohaParticipants b N), _ := Finset.mul_sum _ _ _
      _ ≤ ∑ a ∈ Finset.Iic (alohaParticipants b N), _ := Finset.sum_le_sum hbin_lb
  exact coe_le_liminf_mul_ennrealLog_of_eventually_exp_le
    (ε := fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
    (eventually_ge_atTop (1 : ℕ) |>.mono fun N hN ↦ inv_pos.mpr (Nat.cast_pos.mpr hN))
    (r := z) (hmain.mono fun N hN ↦ by
      simp only [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
      convert hN using 3
      ring)

private lemma globalAloha_lt_one_hlow {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W] {b p : ℝ} (hb : 0 < b)
    (hp₀ : 0 < p) (hp₁ : p < 1)
    {κ_mult : ℕ} (hκ : 1 ≤ κ_mult) (w : ℕ → W) {B : ℝ} (hwB : ∀ k, ‖w k‖ ≤ B)
    (P : ℕ → Measure (ℝ × W)) [∀ N, IsFiniteMeasure (P N)] (I_ref : ℝ × W → ℝ≥0∞)
    (hI_def : ∀ x : ℝ × W, I_ref x = (κ_mult : ℝ≥0∞) *
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ_mult : ℝ) ∧
          ∫ k, w k ∂(μ : Measure ℕ) = ((κ_mult : ℝ))⁻¹ • x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))))
    (hLDP_Q : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (Measure.pi fun _ : Fin (κ_mult * N) ↦
        poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))).map
          (fun z : Fin (κ_mult * N) → ℕ ↦
            ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))) I_ref)
    (hP_RN : ∀ N, 1 ≤ N → ∀ E : Set (ℝ × W), MeasurableSet E →
      (P N).real E = ∑ a ∈ Finset.Iic (alohaParticipants b N),
        ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
          ((Measure.pi fun _ : Fin (κ_mult * N) ↦
            poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))).map
            (fun z : Fin (κ_mult * N) → ℕ ↦
              ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))).real
            ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ E))
    (x : ℝ × W) {δ : ℝ} (hδ : 0 < δ) :
    -(I_ref x + alohaGlobalExcess b p x.1 : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ)))
        atTop := by
  rcases eq_top_or_lt_top (I_ref x + alohaGlobalExcess b p x.1) with htop | hfin
  · rw [← EReal.coe_ennreal_add, htop]; simp
  by_cases hx_oo : x.1 ∈ Set.Ioo 0 b
  · exact globalAloha_lt_one_hlow_interior hb hp₀ hp₁ w P I_ref hLDP_Q hP_RN hx_oo hδ
  have hmem : 0 ≤ x.1 ∧ x.1 ≤ b := by
    by_contra! hnot
    rw [show alohaGlobalExcess b p x.1 = ∞ by
      by_cases h1 : x.1 < 0 <;> [exact alohaGlobalExcess_of_lt_zero h1;
        exact alohaGlobalExcess_of_gt (hnot (not_lt.mp h1))], add_top] at hfin
    exact hfin.ne rfl
  have hI_fin : I_ref x ≠ ∞ := fun h ↦ by rw [h, top_add] at hfin; exact hfin.ne rfl
  have hex_eq : alohaGlobalExcess b p x.1 = ENNReal.ofReal (alohaGlobalExcessReal b p x.1) := by
    rw [alohaGlobalExcess_of_mem hmem.1 hmem.2 hp₁.ne, alohaGlobalExcessReal_def]
  have hex_nn := alohaGlobalExcessReal_nonneg hb hp₀ hp₁ hmem.1 hmem.2
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  lift I_ref x to ℝ≥0 using hI_fin with I_nn hI_nn
  rw [hex_eq, EReal.coe_nnreal_eq_coe_real, EReal.coe_ennreal_ofReal, max_eq_left hex_nn,
    ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hz
  let η : ℝ := (-((I_nn : ℝ) + alohaGlobalExcessReal b p x.1) - z) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  have hκ0 : (κ_mult : ℝ) ≠ 0 := (Nat.cast_pos.mpr hκ).ne'
  have hκ_pos : (0 : ℝ≥0∞) < (κ_mult : ℝ≥0∞) := Nat.cast_pos.mpr hκ
  have hI_lt : I_ref x < ENNReal.ofReal ((I_nn : ℝ) + η) := by
    rw [← hI_nn, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [I_nn.coe_nonneg])).mpr (by linarith)
  rw [hI_def, mul_comm (κ_mult : ℝ≥0∞), ← ENNReal.lt_div_iff_mul_lt (Or.inl hκ_pos.ne')
    (Or.inl (ENNReal.natCast_ne_top κ_mult))] at hI_lt
  simp only [iInf_lt_iff] at hI_lt
  obtain ⟨μ, ⟨hμ_int, hμ_m1, hμ_m2⟩, hμ_kl⟩ := hI_lt
  let π : Measure ℕ := poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))
  have hπ_int : Integrable (fun k : ℕ ↦ (k : ℝ)) π := by
    simpa [π] using integrable_natCast_rpow_poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))
      zero_le_one
  have hπ_m1 : ∫ k, (k : ℝ) ∂π = b * p / (κ_mult : ℝ) := by
    simp [π, Real.coe_toNNReal _ (by positivity : 0 ≤ b * p / (κ_mult : ℝ))]
  have hw_int : ∀ ρ : Measure ℕ, IsFiniteMeasure ρ → Integrable w ρ := fun ρ _ ↦
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (Eventually.of_forall hwB)
  let xπ : ℝ × W := (b * p, (κ_mult : ℝ) • ∫ k, w k ∂π)
  let pt : ℝ → ℝ × W := fun t ↦ ((1 - t) * x.1 + t * xπ.1, (1 - t) • x.2 + t • xπ.2)
  have hpt_cont : Continuous pt := by dsimp [pt]; fun_prop
  obtain ⟨t₀, ht₀, ht₀_b⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp
    (by simpa [pt] using hpt_cont.continuousAt.tendsto (x := 0) : Tendsto pt (𝓝 0) (𝓝 x))
    (δ / 2) (half_pos hδ))
  obtain ⟨t₁, ht₁, ht₁_e⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp
    ((continuous_alohaGlobalExcessReal b p).continuousAt.tendsto.comp
      (by simpa [pt, Function.comp_def] using
        (continuous_fst.comp hpt_cont).continuousAt.tendsto (x := 0)) :
      Tendsto (fun t ↦ alohaGlobalExcessReal b p (pt t).1) (𝓝 0)
        (𝓝 (alohaGlobalExcessReal b p x.1)))
    η hη)
  let t : ℝ := min (1 / 2) (min (t₀ / 2) (t₁ / 2))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos ht₀) (half_pos ht₁))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let t_nn : ℝ≥0 := Real.toNNReal t; let s_nn : ℝ≥0 := Real.toNNReal (1 - t)
  have hst : s_nn + t_nn = 1 := by
    ext; simp [s_nn, t_nn, Real.coe_toNNReal _ (sub_nonneg.mpr ht_lt1.le),
      Real.coe_toNNReal _ ht_pos.le]
  let νM : Measure ℕ := s_nn • (μ : Measure ℕ) + t_nn • π
  have : IsProbabilityMeasure νM := ⟨by simpa [νM] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hst⟩
  let ν : ProbabilityMeasure ℕ := νM.toProbabilityMeasure
  have hν_m1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (ν : Measure ℕ) ∧
      ∫ k, (k : ℝ) ∂(ν : Measure ℕ) = (pt t).1 / (κ_mult : ℝ) ∧
      ∫ k, w k ∂(ν : Measure ℕ) = ((κ_mult : ℝ))⁻¹ • (pt t).2 := by
    have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (s_nn • (μ : Measure ℕ)) :=
      hμ_int.smul_measure (ENNReal.coe_ne_top (r := s_nn))
    have h2 : Integrable (fun k : ℕ ↦ (k : ℝ)) (t_nn • π) :=
      hπ_int.smul_measure (ENNReal.coe_ne_top (r := t_nn))
    have hw1 : Integrable w (s_nn • (μ : Measure ℕ)) :=
      (hw_int (μ : Measure ℕ) inferInstance).smul_measure (ENNReal.coe_ne_top (r := s_nn))
    have hw2 : Integrable w (t_nn • π) :=
      (hw_int π inferInstance).smul_measure (ENNReal.coe_ne_top (r := t_nn))
    refine ⟨by rw [Measure.coe_toProbabilityMeasure]; dsimp only [νM]; exact h1.add_measure h2,
      ?_, ?_⟩
    · rw [Measure.coe_toProbabilityMeasure]
      dsimp only [νM]
      rw [integral_add_measure h1 h2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        hμ_m1, hπ_m1]
      simp [NNReal.smul_def, smul_eq_mul, s_nn, t_nn,
        Real.coe_toNNReal _ (sub_nonneg.mpr ht_lt1.le),
        Real.coe_toNNReal _ ht_pos.le, pt, xπ]; ring
    · rw [Measure.coe_toProbabilityMeasure]
      dsimp only [νM]
      rw [integral_add_measure hw1 hw2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        hμ_m2]
      simp only [NNReal.smul_def, s_nn, t_nn, Real.coe_toNNReal _ (sub_nonneg.mpr ht_lt1.le),
        Real.coe_toNNReal _ ht_pos.le, pt, xπ]
      rw [smul_add, smul_comm (κ_mult : ℝ)⁻¹ (1 - t), smul_comm (κ_mult : ℝ)⁻¹ t]
      simp only [smul_smul, inv_mul_cancel₀ hκ0, one_smul]
  have hxt_oo : (pt t).1 ∈ Set.Ioo 0 b := by
    have hbp_lt : b * p < b := by nlinarith
    exact ⟨by dsimp [pt, xπ]; nlinarith [hmem.1, mul_pos hb hp₀],
      by dsimp [pt, xπ]; nlinarith [hmem.2]⟩
  have hxt_ball : pt t ∈ Metric.ball x (δ / 2) := ht₀_b (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ht₀))
  have hxt_ex : alohaGlobalExcessReal b p (pt t).1 < alohaGlobalExcessReal b p x.1 + η := by
    have h1 := ht₁_e (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ht₁))
    rw [Real.dist_eq, abs_lt] at h1
    dsimp only [Function.comp_def] at h1
    linarith
  have hkl_ν : (κ_mult : ℝ≥0∞) * klDiv (ν : Measure ℕ) π ≤ ENNReal.ofReal ((I_nn : ℝ) + η) := by
    rw [Measure.coe_toProbabilityMeasure]
    have hconv := TauCeti.klDiv_smul_add_smul_le (μ := (μ : Measure ℕ)) (ν := π) (ρ := π) hst
    rw [klDiv_self, mul_zero, add_zero] at hconv
    have hs1 : (s_nn : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast (Real.coe_toNNReal _ (sub_nonneg.mpr ht_lt1.le) ▸ sub_le_self 1 ht_pos.le)
    exact (mul_le_mul_of_nonneg_left (hconv.trans ((mul_le_of_le_one_left bot_le hs1).trans
      hμ_kl.le)) bot_le).trans_eq
      (ENNReal.mul_div_cancel hκ_pos.ne' (ENNReal.natCast_ne_top κ_mult))
  have hrate_xt : I_ref (pt t) + alohaGlobalExcess b p (pt t).1 ≤
      ENNReal.ofReal ((I_nn : ℝ) + alohaGlobalExcessReal b p x.1 + 2 * η) := by
    rw [hI_def, alohaGlobalExcess_of_mem hxt_oo.1.le hxt_oo.2.le hp₁.ne,
      ← alohaGlobalExcessReal_def]
    refine (add_le_add ((mul_le_mul_of_nonneg_left (iInf₂_le ν hν_m1) bot_le).trans hkl_ν)
      (ENNReal.ofReal_le_ofReal hxt_ex.le)).trans ?_
    rw [← ENNReal.ofReal_add (by linarith [I_nn.coe_nonneg]) (by linarith [hex_nn])]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlow_xt := globalAloha_lt_one_hlow_interior hb hp₀ hp₁ w P I_ref hLDP_Q hP_RN hxt_oo
    (half_pos hδ)
  have hsub_ball : Metric.ball (pt t) (δ / 2) ⊆ Metric.ball x δ := fun y hy ↦ by
    rw [Metric.mem_ball] at hy hxt_ball ⊢; linarith [dist_triangle y (pt t) x]
  have hmono : liminf (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P N (Metric.ball (pt t) (δ / 2)))) atTop ≤
      liminf (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ)))
        atTop :=
    liminf_le_liminf (Eventually.of_forall fun N ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub_ball))
        (EReal.coe_nonneg.mpr (N : ℝ≥0)⁻¹.2))
  have hneg_lt : (z : EReal) ≤ -(I_ref (pt t) + alohaGlobalExcess b p (pt t).1 : EReal) := by
    have h2 : -(ENNReal.ofReal ((I_nn : ℝ) + alohaGlobalExcessReal b p x.1 + 2 * η) : EReal) ≤
        -(I_ref (pt t) + alohaGlobalExcess b p (pt t).1 : EReal) := by
      refine EReal.neg_le_neg_iff.mpr ?_
      rw [← EReal.coe_ennreal_add]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate_xt
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith [I_nn.coe_nonneg]),
      ← EReal.coe_neg] at h2
    exact (EReal.coe_le_coe_iff.mpr (by dsimp [η]; linarith)).trans h2
  exact hneg_lt.trans (hlow_xt.trans hmono)

/-! ### 2. Generic Global-Rule Radon–Nikodym LDP Theorem (`0 < p ≤ 1`) -/

/-- Generic global-rule Radon–Nikodym large deviation principle for all `0 < p ≤ 1`: if an
exponentially tight sequence of finite measures `P N` on `ℝ × W` has binomial-to-Poisson
Radon–Nikodym density along attempt slices with respect to an i.i.d. Poisson empirical feature
law `Q N` satisfying an LDP with rate `I_ref`, then `P N` satisfies an LDP at speed `N⁻¹` with
rate `x ↦ I_ref x + alohaGlobalExcess b p x.1`. -/
theorem hasLDP_globalAloha_of_rn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1) {κ_mult : ℕ} (hκ : 1 ≤ κ_mult)
    (w : ℕ → W) {B : ℝ} (hB0 : 0 ≤ B) (hwB : ∀ k, ‖w k‖ ≤ B)
    (P : ℕ → Measure (ℝ × W)) [∀ N, IsFiniteMeasure (P N)]
    (I_ref : ℝ × W → ℝ≥0∞)
    (hI_def : ∀ x : ℝ × W, I_ref x = (κ_mult : ℝ≥0∞) *
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ_mult : ℝ) ∧
          ∫ k, w k ∂(μ : Measure ℕ) = ((κ_mult : ℝ))⁻¹ • x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))))
    (hLDP_Q : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (Measure.pi fun _ : Fin (κ_mult * N) ↦
        poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))).map
          (fun z : Fin (κ_mult * N) → ℕ ↦
            ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))) I_ref)
    (hP_RN : ∀ N, 1 ≤ N → ∀ E : Set (ℝ × W), MeasurableSet E →
      (P N).real E = ∑ a ∈ Finset.Iic (alohaParticipants b N),
        ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
          ((Measure.pi fun _ : Fin (κ_mult * N) ↦
            poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))).map
            (fun z : Fin (κ_mult * N) → ℕ ↦
              ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))).real
            ({y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩ E))
    (htight : IsExponentiallyTight atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) P) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) P (fun x ↦ I_ref x + alohaGlobalExcess b p x.1) := by
  let Q : ℕ → Measure (ℝ × W) := fun N ↦
    (Measure.pi fun _ : Fin (κ_mult * N) ↦
      poissonMeasure (Real.toNNReal (b * p / (κ_mult : ℝ)))).map
      (fun z : Fin (κ_mult * N) → ℕ ↦
        ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))
  have hQ_prob : ∀ N, IsProbabilityMeasure (Q N) := fun N ↦ ⟨by
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hε : Tendsto (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by
      simpa [NNReal.coe_inv, one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hε_pos : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ≥0)⁻¹ :=
    eventually_ge_atTop (1 : ℕ) |>.mono fun N hN ↦ inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hI : LowerSemicontinuous (fun x : ℝ × W ↦ I_ref x + alohaGlobalExcess b p x.1) :=
    hLDP_Q.lowerSemicontinuous.add
      ((lowerSemicontinuous_alohaGlobalExcess hb.le p).comp continuous_fst)
  refine hasLDP_of_ball_bounds_of_isExponentiallyTight hε hε_pos hI htight ?_ ?_
  · rcases hp₁.lt_or_eq with hp_lt | rfl
    · exact fun x _ hδ ↦ by
        simpa only [← EReal.coe_ennreal_add, NNReal.coe_inv] using
          globalAloha_lt_one_hlow hb hp₀ hp_lt hκ w hwB P I_ref hI_def hLDP_Q hP_RN x hδ
    · have hP_RN1 : ∀ N, 1 ≤ N → ∀ E : Set (ℝ × W), MeasurableSet E →
          (P N).real E =
            ((poissonMeasure (Real.toNNReal (b * (N : ℝ)))).real {alohaParticipants b N})⁻¹ *
              (Q N).real ({y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩ E) := by
        intro N hN E hE
        rw [hP_RN N hN E hE,
          Finset.sum_eq_single (alohaParticipants b N)
            (fun a _ hne ↦ by rw [alohaGlobalProb_one, binomial_one_real_singleton]; simp [hne])
            (fun hmem ↦ absurd (Finset.mem_Iic.mpr le_rfl) hmem),
          alohaGlobalProb_one, binomial_one_real_singleton]
        simp [Q]
      exact fun x _ hδ ↦ by
        simpa only [← EReal.coe_ennreal_add, NNReal.coe_inv] using
          globalAloha_one_hlow hb hκ w hB0 hwB P I_ref hI_def hP_RN1 x hδ
  · rcases hp₁.lt_or_eq with hp_lt | rfl
    · have hP_supp : ∀ N, 1 ≤ N → P N {x : ℝ × W | ¬(0 ≤ x.1 ∧ x.1 ≤ b)} = 0 := by
        intro N hN
        have hmeas : MeasurableSet {x : ℝ × W | ¬(0 ≤ x.1 ∧ x.1 ≤ b)} :=
          ((isClosed_le continuous_const continuous_fst).inter
            (isClosed_le continuous_fst continuous_const)).measurableSet.compl
        have hreal : (P N).real {x : ℝ × W | ¬(0 ≤ x.1 ∧ x.1 ≤ b)} = 0 := by
          rw [hP_RN N hN _ hmeas]
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have ha_le : (a : ℝ) / (N : ℝ) ≤ b := by
            rw [div_le_iff₀ hNpos]
            exact (Nat.cast_le.mpr (Finset.mem_Iic.mp ha)).trans
              (alohaParticipants_le_mul hb.le N)
          have hemp : {y : ℝ × W | y.1 = (a : ℝ) / (N : ℝ)} ∩
              {x : ℝ × W | ¬(0 ≤ x.1 ∧ x.1 ≤ b)} = ∅ := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hy1, hnot⟩
            exact hnot ⟨hy1 ▸ by positivity, hy1 ▸ ha_le⟩
          rw [hemp, measureReal_empty, mul_zero]
        rw [← ofReal_measureReal (measure_ne_top _ _), hreal, ENNReal.ofReal_zero]
      exact fun x ↦ by
        simpa only [← EReal.coe_ennreal_add, NNReal.coe_inv] using
          globalAloha_hub hb hp₀ hp_lt.le P Q hQ_prob I_ref hLDP_Q hP_supp hP_RN x
    · have hP_RN1 : ∀ N, 1 ≤ N → ∀ E : Set (ℝ × W), MeasurableSet E →
          (P N).real E =
            ((poissonMeasure (Real.toNNReal (b * (N : ℝ)))).real {alohaParticipants b N})⁻¹ *
              (Q N).real ({y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩ E) := by
        intro N hN E hE
        rw [hP_RN N hN E hE,
          Finset.sum_eq_single (alohaParticipants b N)
            (fun a _ hne ↦ by rw [alohaGlobalProb_one, binomial_one_real_singleton]; simp [hne])
            (fun hmem ↦ absurd (Finset.mem_Iic.mpr le_rfl) hmem),
          alohaGlobalProb_one, binomial_one_real_singleton]
        simp [Q]
      exact fun x ↦ by
        simpa only [← EReal.coe_ennreal_add, NNReal.coe_inv] using
          globalAloha_one_hub hb P Q hQ_prob I_ref hLDP_Q hP_RN1 x

end Papers.arxiv_2301_08180
