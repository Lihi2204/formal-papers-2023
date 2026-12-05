module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prathamesh Mayekar, Jonathan Scarlett,
   Vincent Y. F. Tan, "Communication-Constrained Bandits under Additive Gaussian Noise",
   arXiv:2304.12680 (v1), https://arxiv.org/abs/2304.12680. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12680.UCB

import Mathlib.Probability.Independence.Integration

/-!
# Exponential Supermartingale Process and Chernoff Tail Bounds for UCB

This module develops the shifted-start cumulative pull count `shiftedPullCount`, shifted centered
reward sum `shiftedRewardSum`, and exponential supermartingale Chernoff tail bounds used to prove
Lemma 2.2 (`\ref{l:UCB}`) in Mayekar, Scarlett, and Tan (`arXiv:2304.12680v1`).

## Main declarations

* `Papers.«arxiv-2304.12680».shiftedPullCount`, `Papers.«arxiv-2304.12680».shiftedRewardSum`:
  cumulative pulls and centered decoded reward sums for arm `j` over rounds `T₀ ≤ r < m`.
* `Papers.«arxiv-2304.12680».prob_optimal_lower_tail_le`,
  `Papers.«arxiv-2304.12680».prob_suboptimal_upper_tail_le`: `1 / T^2` Chernoff concentration
  bounds for the optimal and suboptimal arm empirical reward sums.
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

section ExponentialSupermartingale

/-- Number of times arm `j : Fin K` was pulled in rounds `r : Fin T` with `T₀ ≤ r.val < m`. -/
def shiftedPullCount {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (sch : ChannelScheme Ωalg K S T) (T₀ m : ℕ) (j : Fin K)
    (ω : GameSampleSpace Ωalg K T) : ℕ :=
  (Finset.univ.filter fun r : Fin T ↦
    T₀ ≤ r.val ∧ r.val < m ∧ chosenArm sch.alg sch.enc r ω = j).card

theorem shiftedPullCount_def {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (sch : ChannelScheme Ωalg K S T) (T₀ m : ℕ) (j : Fin K)
    (ω : GameSampleSpace Ωalg K T) :
    shiftedPullCount sch T₀ m j ω =
      (Finset.univ.filter fun r : Fin T ↦
        T₀ ≤ r.val ∧ r.val < m ∧ chosenArm sch.alg sch.enc r ω = j).card := rfl

/-- Cumulative centered decoded reward for arm `j : Fin K` in rounds `r : Fin T` with
`T₀ ≤ r.val < m`. -/
noncomputable def shiftedRewardSum {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (T₀ m : ℕ) (j : Fin K)
    (ω : GameSampleSpace Ωalg K T) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ T₀ ≤ r.val ∧ r.val < m),
    if chosenArm sch.alg sch.enc r ω = j then decodedReward sch.alg sch.enc r ω - ν.mean j else 0

theorem shiftedRewardSum_def {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (T₀ m : ℕ) (j : Fin K)
    (ω : GameSampleSpace Ωalg K T) :
    shiftedRewardSum sch ν T₀ m j ω =
      ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ T₀ ≤ r.val ∧ r.val < m),
        if chosenArm sch.alg sch.enc r ω = j then
          decodedReward sch.alg sch.enc r ω - ν.mean j
        else 0 := rfl

private noncomputable def expMartingale {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (T₀ m : ℕ) (j : Fin K) (αSq lam : ℝ)
    (ω : GameSampleSpace Ωalg K T) : ℝ :=
  Real.exp (lam * shiftedRewardSum sch ν T₀ m j ω -
    lam ^ 2 * αSq / 2 * (shiftedPullCount sch T₀ m j ω : ℝ))

private lemma exists_round_prefix_factor {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} (sch : ChannelScheme Ωalg K S T)
    {r : Fin T} {m : ℕ} (hrm : r.val < m) (hm : m ≤ T) :
    ∃ (farm : Ωalg × History K m → Fin K) (fdec : Ωalg × History K m → ℝ),
      Measurable farm ∧ Measurable fdec ∧
      (∀ ω, chosenArm sch.alg sch.enc r ω =
        farm (ω.1, simulatePrefix sch.alg sch.enc ω m hm)) ∧
      (∀ ω, decodedReward sch.alg sch.enc r ω =
        fdec (ω.1, simulatePrefix sch.alg sch.enc ω m hm)) := by
  let proj : Ωalg × History K m → Ωalg × History K r.val := fun p ↦
    (p.1, fun i : Fin r.val ↦ p.2 ⟨i.val, Nat.lt_trans i.isLt hrm⟩)
  have hproj : Measurable proj :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦
      (measurable_pi_apply (⟨i.val, Nat.lt_trans i.isLt hrm⟩ : Fin m)).comp measurable_snd)
  have hproj_eq : ∀ ω, proj (ω.1, simulatePrefix sch.alg sch.enc ω m hm) =
      (ω.1, simulatePrefix sch.alg sch.enc ω r.val r.isLt.le) := by
    intro ω
    refine Prod.ext rfl ?_
    ext i : 1
    exact simulatePrefix_eq_of_le sch.alg sch.enc ω hrm.le hm i
  let farm : Ωalg × History K m → Fin K := fun p ↦ sch.alg.arm r (proj p).1 (proj p).2
  let fside : Ωalg × History K m → S := fun p ↦ sch.alg.sideInfo r (proj p).1 (proj p).2
  let fdec : Ωalg × History K m → ℝ := fun p ↦
    sch.alg.decode r (proj p).1 (proj p).2 (p.2 ⟨r.val, hrm⟩).2 (fside p)
  refine ⟨farm, fdec, (sch.measurable_arm r).comp hproj, ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · exact (sch.measurable_decode r).comp
      (hproj.prodMk (((measurable_snd.comp ((measurable_pi_apply (⟨r.val, hrm⟩ : Fin m)).comp
        measurable_snd))).prodMk ((sch.measurable_sideInfo r).comp hproj)))
  · dsimp [farm]
    rw [chosenArm_def, hproj_eq]
  · dsimp [fdec, fside]
    rw [decodedReward_def, chosenSideInfo_def, hproj_eq]
    have hy : (simulatePrefix sch.alg sch.enc ω m hm ⟨r.val, hrm⟩).2 =
        channelOutput sch.alg sch.enc r ω := by
      have hp := simulatePrefix_eq_of_le sch.alg sch.enc ω (Nat.succ_le_of_lt hrm) hm
        ⟨r.val, Nat.lt_succ_self r.val⟩
      rw [hp, simulatePrefix_succ]
      dsimp only
      rw [dite_eq_right (Nat.lt_irrefl r.val)]
      simp only [channelOutput_def, encodedSymbol_def, chosenArm_def, chosenSideInfo_def]
    rw [hy]

private lemma exists_expMartingale_factor {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (T₀ m : ℕ) (hm : m ≤ T) (j : Fin K) (αSq lam : ℝ) :
    ∃ g : Ωalg × History K m → ℝ, Measurable g ∧
      ∀ ω, expMartingale sch ν T₀ m j αSq lam ω =
        g (ω.1, simulatePrefix sch.alg sch.enc ω m hm) := by
  classical
  let R : Finset (Fin T) := Finset.univ.filter fun r : Fin T ↦ T₀ ≤ r.val ∧ r.val < m
  have hex : ∀ r ∈ R, ∃ (farm : Ωalg × History K m → Fin K) (fdec : Ωalg × History K m → ℝ),
      Measurable farm ∧ Measurable fdec ∧
      (∀ ω, chosenArm sch.alg sch.enc r ω =
        farm (ω.1, simulatePrefix sch.alg sch.enc ω m hm)) ∧
      (∀ ω, decodedReward sch.alg sch.enc r ω =
        fdec (ω.1, simulatePrefix sch.alg sch.enc ω m hm)) := by
    intro r hr
    exact exists_round_prefix_factor sch (Finset.mem_filter.mp hr).2.2 hm
  choose farm fdec hfarm_m hfdec_m hfarm_eq hfdec_eq using hex
  let gcnt : Ωalg × History K m → ℕ := fun p ↦
    ∑ r ∈ R, if h : r ∈ R then (if farm r h p = j then 1 else 0) else 0
  let gsum : Ωalg × History K m → ℝ := fun p ↦
    ∑ r ∈ R, if h : r ∈ R then (if farm r h p = j then fdec r h p - ν.mean j else 0) else 0
  let g : Ωalg × History K m → ℝ := fun p ↦
    Real.exp (lam * gsum p - lam ^ 2 * αSq / 2 * (gcnt p : ℝ))
  refine ⟨g, ?_, fun ω ↦ ?_⟩
  · have hgcnt : Measurable gcnt := by
      refine Finset.measurable_sum R fun r hr ↦ ?_
      simp only [dite_eq_left hr]
      exact Measurable.ite (measurableSet_eq_fun (hfarm_m r hr) measurable_const)
        measurable_const measurable_const
    have hgsum : Measurable gsum := by
      refine Finset.measurable_sum R fun r hr ↦ ?_
      simp only [dite_eq_left hr]
      exact Measurable.ite (measurableSet_eq_fun (hfarm_m r hr) measurable_const)
        ((hfdec_m r hr).sub measurable_const) measurable_const
    exact ((measurable_const.mul hgsum).sub
      (measurable_const.mul (measurable_from_top.comp hgcnt))).exp
  · have hcnt_eq : shiftedPullCount sch T₀ m j ω =
        gcnt (ω.1, simulatePrefix sch.alg sch.enc ω m hm) := by
      have hfilt : (Finset.univ.filter fun r : Fin T ↦
          T₀ ≤ r.val ∧ r.val < m ∧ chosenArm sch.alg sch.enc r ω = j) =
          R.filter (fun r ↦ chosenArm sch.alg sch.enc r ω = j) := by
        ext r; simp [R, and_assoc]
      rw [shiftedPullCount, hfilt, Finset.card_filter]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [dite_eq_left hr, hfarm_eq r hr]
    have hsum_eq : shiftedRewardSum sch ν T₀ m j ω =
        gsum (ω.1, simulatePrefix sch.alg sch.enc ω m hm) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [dite_eq_left hr, hfarm_eq r hr, hfdec_eq r hr]
    simp [expMartingale, g, hcnt_eq, hsum_eq]

private lemma expMartingale_integrable_and_integral_le_one {Ωalg S : Type*}
    [MeasurableSpace Ωalg] [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B αSq : ℝ}
    (sch : ChannelScheme Ωalg K S T) (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0)
    (T₀ : ℕ) (hα : 0 < αSq) (W : Fin T → Fin K → GameSampleSpace Ωalg K T → ℝ)
    (hW_indep : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      IndepFun (fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) (W t k)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_subg : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      HasSubgaussianMGF (fun ω ↦ W t k ω - ν.mean k) (NNReal.mk αSq hα.le)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_eq : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K, ∀ ω,
      chosenArm sch.alg sch.enc t ω = k → decodedReward sch.alg sch.enc t ω = W t k ω)
    (j : Fin K) (lam : ℝ) (m : ℕ) (hm : m ≤ T) :
    Integrable (expMartingale sch ν T₀ m j αSq lam)
      (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise) ∧
    ∫ ω, expMartingale sch ν T₀ m j αSq lam ω
      ∂(@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise) ≤ 1 := by
  classical
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  let μ := @protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise
  have : IsProbabilityMeasure μ := isProbabilityMeasure_protocolMeasure sch.μalg ν vNoise
  induction m with
  | zero =>
    have h0 : expMartingale sch ν T₀ 0 j αSq lam = fun _ ↦ 1 := by
      ext ω
      simp [expMartingale, shiftedRewardSum, shiftedPullCount]
    rw [h0]
    exact ⟨integrable_const 1, by simp⟩
  | succ d ih =>
    obtain ⟨hint_d, hle_d⟩ := ih (Nat.le_of_succ_le hm)
    by_cases hd : T₀ ≤ d
    · let t : Fin T := ⟨d, hm⟩
      have hfilt_succ : (Finset.univ.filter fun r : Fin T ↦ T₀ ≤ r.val ∧ r.val < d + 1) =
          insert t (Finset.univ.filter fun r : Fin T ↦ T₀ ≤ r.val ∧ r.val < d) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, t]
        omega
      have ht_not_mem : t ∉ (Finset.univ.filter fun r : Fin T ↦ T₀ ≤ r.val ∧ r.val < d) := by
        simp [t]
      have hsum_succ : ∀ ω, shiftedRewardSum sch ν T₀ (d + 1) j ω =
          shiftedRewardSum sch ν T₀ d j ω +
            if chosenArm sch.alg sch.enc t ω = j then
              decodedReward sch.alg sch.enc t ω - ν.mean j
            else 0 := by
        intro ω
        simp only [shiftedRewardSum, hfilt_succ, Finset.sum_insert ht_not_mem, add_comm]
      have hcnt_succ : ∀ ω, shiftedPullCount sch T₀ (d + 1) j ω =
          shiftedPullCount sch T₀ d j ω +
            if chosenArm sch.alg sch.enc t ω = j then 1 else 0 := by
        intro ω
        let F1 : Finset (Fin T) := Finset.univ.filter fun r : Fin T ↦
          T₀ ≤ r.val ∧ r.val < d ∧ chosenArm sch.alg sch.enc r ω = j
        let F2 : Finset (Fin T) := Finset.univ.filter fun r : Fin T ↦
          T₀ ≤ r.val ∧ r.val < d + 1 ∧ chosenArm sch.alg sch.enc r ω = j
        change F2.card = F1.card + if chosenArm sch.alg sch.enc t ω = j then 1 else 0
        split_ifs with htj
        · have hF2 : F2 = insert t F1 := by
            ext r
            simp only [F2, F1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, t]
            constructor
            · rintro ⟨h1, h2, h3⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | h_eq
              · exact Or.inr ⟨h1, hlt, h3⟩
              · exact Or.inl h_eq
            · rintro (h_eq | ⟨h1, h2, h3⟩)
              · have hrt : r = t := Fin.ext h_eq
                rw [hrt]
                exact ⟨hd, Nat.lt_succ_self d, congrArg Fin.val htj⟩
              · exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
          have htF1 : t ∉ F1 := by simp [F1, t]
          rw [hF2, Finset.card_insert_of_notMem htF1]
        · have hF2 : F2 = F1 := by
            ext r
            simp only [F2, F1, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2, h3⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | h_eq
              · exact ⟨h1, hlt, h3⟩
              · exfalso
                have hrt : r = t := Fin.ext h_eq
                rw [hrt] at h3
                exact htj h3
            · rintro ⟨h1, h2, h3⟩
              exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
          rw [hF2, add_zero]
      let E : Set (GameSampleSpace Ωalg K T) := {ω | chosenArm sch.alg sch.enc t ω = j}
      have hE : MeasurableSet E :=
        measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const
      let U : GameSampleSpace Ωalg K T → ℝ := E.indicator (expMartingale sch ν T₀ d j αSq lam)
      let V : GameSampleSpace Ωalg K T → ℝ := fun ω ↦
        Real.exp (lam * (W t j ω - ν.mean j) - lam ^ 2 * αSq / 2)
      have hsplit : expMartingale sch ν T₀ (d + 1) j αSq lam =
          (Eᶜ).indicator (expMartingale sch ν T₀ d j αSq lam) + U * V := by
        ext ω
        simp only [Pi.add_apply, Pi.mul_apply, U, V, E, Set.indicator, Set.mem_compl_iff,
          Set.mem_ofPred_eq, expMartingale, hsum_succ, hcnt_succ]
        by_cases htj : chosenArm sch.alg sch.enc t ω = j
        · simp only [htj, not_true_eq_false, ↓reduceIte, hW_eq t hd j ω htj, Nat.cast_add,
            Nat.cast_one, zero_add, ← Real.exp_add]
          congr 1
          ring
        · simp [htj]
      obtain ⟨gM, hgM_meas, hgM_eq⟩ :=
        exists_expMartingale_factor sch ν T₀ d (Nat.le_of_succ_le hm) j αSq lam
      let φU : Ωalg × History K t.val → ℝ := fun p ↦
        if sch.alg.arm t p.1 p.2 = j then gM p else 0
      have hφU : Measurable φU :=
        Measurable.ite (measurableSet_eq_fun (sch.measurable_arm t) measurable_const)
          hgM_meas measurable_const
      have hU_eq : U = φU ∘ fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le) := by
        ext ω
        simp only [U, E, Set.indicator, Set.mem_ofPred_eq, Function.comp_apply, φU,
          chosenArm_def, hgM_eq]
        rfl
      let φV : ℝ → ℝ := fun w ↦ Real.exp (lam * (w - ν.mean j) - lam ^ 2 * αSq / 2)
      have hφV : Measurable φV :=
        ((measurable_const.mul (measurable_id.sub measurable_const)).sub measurable_const).exp
      have hV_eq : V = φV ∘ W t j := rfl
      have hindUV : IndepFun U V μ := by
        rw [hU_eq, hV_eq]
        exact (hW_indep t hd j).comp hφU hφV
      have hU_int : Integrable U μ := hint_d.indicator hE
      have hV_int : Integrable V μ := by
        have hV_rw : V = fun ω ↦
            Real.exp (-(lam ^ 2 * αSq / 2)) * Real.exp (lam * (W t j ω - ν.mean j)) := by
          ext ω
          dsimp [V]
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hV_rw]
        exact ((hW_subg t hd j).integrable_exp_mul lam).const_mul _
      have hV_int_le : ∫ ω, V ω ∂μ ≤ 1 := by
        have hV_rw : V = fun ω ↦
            Real.exp (-(lam ^ 2 * αSq / 2)) * Real.exp (lam * (W t j ω - ν.mean j)) := by
          ext ω
          dsimp [V]
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hV_rw, integral_const_mul]
        have hmgf := (hW_subg t hd j).mgf_le lam
        change ∫ ω, Real.exp (lam * (W t j ω - ν.mean j)) ∂μ ≤
          Real.exp (αSq * lam ^ 2 / 2) at hmgf
        calc Real.exp (-(lam ^ 2 * αSq / 2)) *
              ∫ ω, Real.exp (lam * (W t j ω - ν.mean j)) ∂μ
            ≤ Real.exp (-(lam ^ 2 * αSq / 2)) * Real.exp (αSq * lam ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
          _ = 1 := by
              rw [← Real.exp_add]
              have harg : -(lam ^ 2 * αSq / 2) + αSq * lam ^ 2 / 2 = 0 := by ring
              rw [harg, Real.exp_zero]
      have hUV_int : Integrable (U * V) μ := hindUV.integrable_mul hU_int hV_int
      have hEc_int : Integrable ((Eᶜ).indicator (expMartingale sch ν T₀ d j αSq lam)) μ :=
        hint_d.indicator hE.compl
      refine ⟨?_, ?_⟩
      · rw [hsplit]
        exact hEc_int.add hUV_int
      · change ∫ ω, expMartingale sch ν T₀ (d + 1) j αSq lam ω ∂μ ≤ 1
        rw [hsplit]
        simp only [Pi.add_apply]
        rw [integral_add hEc_int hUV_int]
        have hmul_eq : ∫ ω, (U * V) ω ∂μ = (∫ ω, U ω ∂μ) * ∫ ω, V ω ∂μ :=
          hindUV.integral_mul_eq_mul_integral
            hU_int.aestronglyMeasurable hV_int.aestronglyMeasurable
        have hU_nonneg : 0 ≤ ∫ ω, U ω ∂μ :=
          integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) ω
        have hUV_le : ∫ ω, (U * V) ω ∂μ ≤ ∫ ω, U ω ∂μ := by
          rw [hmul_eq]
          nlinarith
        have hpart : (∫ ω, (Eᶜ).indicator (expMartingale sch ν T₀ d j αSq lam) ω ∂μ) +
            ∫ ω, U ω ∂μ = ∫ ω, expMartingale sch ν T₀ d j αSq lam ω ∂μ := by
          rw [← integral_add hEc_int hU_int]
          congr 1
          ext ω
          by_cases hω : ω ∈ E <;> simp [U, hω, add_comm]
        linarith
    · have heq_m : expMartingale sch ν T₀ (d + 1) j αSq lam =
          expMartingale sch ν T₀ d j αSq lam := by
        ext ω
        have hf1 : (Finset.univ.filter fun r : Fin T ↦ T₀ ≤ r.val ∧ r.val < d + 1) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        have hf0 : (Finset.univ.filter fun r : Fin T ↦ T₀ ≤ r.val ∧ r.val < d) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        have hc1 : (Finset.univ.filter fun r : Fin T ↦
            T₀ ≤ r.val ∧ r.val < d + 1 ∧ chosenArm sch.alg sch.enc r ω = j) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        have hc0 : (Finset.univ.filter fun r : Fin T ↦
            T₀ ≤ r.val ∧ r.val < d ∧ chosenArm sch.alg sch.enc r ω = j) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        rw [expMartingale, expMartingale, shiftedRewardSum, shiftedRewardSum,
          shiftedPullCount, shiftedPullCount, hf1, hf0, hc1, hc0]
      rw [heq_m]
      exact ⟨hint_d, hle_d⟩

/-- Measurability of `shiftedPullCount`. -/
theorem measurable_shiftedPullCount {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} (sch : ChannelScheme Ωalg K S T)
    (T₀ m : ℕ) (j : Fin K) :
    Measurable (shiftedPullCount sch T₀ m j) := by
  classical
  let R : Finset (Fin T) := Finset.univ.filter fun r : Fin T ↦ T₀ ≤ r.val ∧ r.val < m
  have heq : shiftedPullCount sch T₀ m j =
      fun ω ↦ ∑ r ∈ R, if chosenArm sch.alg sch.enc r ω = j then 1 else 0 := by
    ext ω
    have hfilt : (Finset.univ.filter fun r : Fin T ↦
        T₀ ≤ r.val ∧ r.val < m ∧ chosenArm sch.alg sch.enc r ω = j) =
        R.filter (fun r ↦ chosenArm sch.alg sch.enc r ω = j) := by
      ext r; simp [R, and_assoc]
    rw [shiftedPullCount, hfilt, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum R fun r _ ↦ ?_
  exact Measurable.ite (measurableSet_eq_fun (measurable_chosenArm sch r) measurable_const)
    measurable_const measurable_const

/-- Measurability of `shiftedRewardSum`. -/
theorem measurable_shiftedRewardSum {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (T₀ m : ℕ) (j : Fin K) :
    Measurable (shiftedRewardSum sch ν T₀ m j) := by
  classical
  let R : Finset (Fin T) := Finset.univ.filter fun r : Fin T ↦ T₀ ≤ r.val ∧ r.val < m
  refine Finset.measurable_sum R fun r _ ↦ ?_
  exact Measurable.ite (measurableSet_eq_fun (measurable_chosenArm sch r) measurable_const)
    ((measurable_decodedReward sch r).sub measurable_const) measurable_const

private lemma chernoff_tail_le_inv_sq {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B αSq : ℝ} (hT : 2 ≤ T)
    (sch : ChannelScheme Ωalg K S T) (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0)
    (T₀ : ℕ) (hα : 0 < αSq) (W : Fin T → Fin K → GameSampleSpace Ωalg K T → ℝ)
    (hW_indep : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      IndepFun (fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) (W t k)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_subg : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      HasSubgaussianMGF (fun ω ↦ W t k ω - ν.mean k) (NNReal.mk αSq hα.le)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_eq : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K, ∀ ω,
      chosenArm sch.alg sch.enc t ω = k → decodedReward sch.alg sch.enc t ω = W t k ω)
    (j : Fin K) (m : ℕ) (hm : m ≤ T) (lam : ℝ)
    {E : Set (GameSampleSpace Ωalg K T)}
    (hbound : ∀ ω ∈ E, 2 * Real.log T ≤
      lam * shiftedRewardSum sch ν T₀ m j ω -
        lam ^ 2 * αSq / 2 * (shiftedPullCount sch T₀ m j ω : ℝ)) :
    (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise).real E ≤
      1 / (T : ℝ) ^ 2 := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  let μ := @protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise
  have : IsProbabilityMeasure μ := isProbabilityMeasure_protocolMeasure sch.μalg ν vNoise
  obtain ⟨hint, hle1⟩ := expMartingale_integrable_and_integral_le_one sch ν vNoise T₀ hα W
    hW_indep hW_subg hW_eq j lam m hm
  let ε : ℝ := Real.exp (2 * Real.log T)
  have hε_pos : 0 < ε := Real.exp_pos _
  have hsub : E ⊆ {ω | ε ≤ expMartingale sch ν T₀ m j αSq lam ω} := by
    intro ω hω
    exact Real.exp_le_exp.mpr (hbound ω hω)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hint ε
  have hmeas_le : ε * μ.real E ≤ 1 := by
    calc ε * μ.real E
        ≤ ε * μ.real {ω | ε ≤ expMartingale sch ν T₀ m j αSq lam ω} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε_pos.le
      _ ≤ ∫ ω, expMartingale sch ν T₀ m j αSq lam ω ∂μ := hmarkov
      _ ≤ 1 := hle1
  have hT_pos : (0 : ℝ) < T := by positivity
  have hε_eq : ε = (T : ℝ) ^ 2 := by
    dsimp [ε]
    rw [show 2 * Real.log T = Real.log ((T : ℝ) ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact Real.exp_log (sq_pos_of_pos hT_pos)
  rw [hε_eq] at hmeas_le
  exact (le_div_iff₀' (sq_pos_of_pos hT_pos)).mpr hmeas_le

/-- Chernoff lower-tail bound (`≤ 1 / T^2`) for the optimal arm's cumulative reward sum. -/
theorem prob_optimal_lower_tail_le {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B αSq : ℝ} (hT : 2 ≤ T)
    (sch : ChannelScheme Ωalg K S T) (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0)
    (T₀ : ℕ) (hα : 0 < αSq) (W : Fin T → Fin K → GameSampleSpace Ωalg K T → ℝ)
    (hW_indep : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      IndepFun (fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) (W t k)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_subg : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      HasSubgaussianMGF (fun ω ↦ W t k ω - ν.mean k) (NNReal.mk αSq hα.le)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_eq : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K, ∀ ω,
      chosenArm sch.alg sch.enc t ω = k → decodedReward sch.alg sch.enc t ω = W t k ω)
    (kstar : Fin K) (t : Fin T) {sStar : ℕ} (hs : 1 ≤ sStar) :
    (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise).real
      {ω | shiftedPullCount sch T₀ t.val kstar ω = sStar ∧
        shiftedRewardSum sch ν T₀ t.val kstar ω ≤ -Real.sqrt (4 * αSq * sStar * Real.log T)} ≤
      1 / (T : ℝ) ^ 2 := by
  have hs_pos : (0 : ℝ) < sStar := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  let lam : ℝ := -Real.sqrt (4 * Real.log T / (αSq * (sStar : ℝ)))
  refine chernoff_tail_le_inv_sq hT sch ν vNoise T₀ hα W hW_indep hW_subg hW_eq
    kstar t.val t.isLt.le lam ?_
  rintro ω ⟨hcnt, hsum⟩
  rw [hcnt]
  have h1 : lam * shiftedRewardSum sch ν T₀ t.val kstar ω ≥
      Real.sqrt (4 * Real.log T / (αSq * (sStar : ℝ))) *
        Real.sqrt (4 * αSq * (sStar : ℝ) * Real.log T) := by
    have hneg : -lam = Real.sqrt (4 * Real.log T / (αSq * (sStar : ℝ))) := by simp [lam]
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hsum)
      (Real.sqrt_nonneg (4 * Real.log T / (αSq * (sStar : ℝ))))
    nlinarith
  have h2 : Real.sqrt (4 * Real.log T / (αSq * (sStar : ℝ))) *
      Real.sqrt (4 * αSq * (sStar : ℝ) * Real.log T) = 4 * Real.log T := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : 4 * Real.log T / (αSq * (sStar : ℝ)) * (4 * αSq * (sStar : ℝ) * Real.log T) =
        (4 * Real.log T) ^ 2 := by
      field_simp [hα.ne', hs_pos.ne']
    rw [hprod, Real.sqrt_sq (by positivity)]
  have h3 : lam ^ 2 * αSq / 2 * (sStar : ℝ) = 2 * Real.log T := by
    have hsq : lam ^ 2 = 4 * Real.log T / (αSq * (sStar : ℝ)) := by
      dsimp [lam]
      rw [neg_sq, Real.sq_sqrt (by positivity)]
    rw [hsq]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    field_simp [hα.ne', hs_pos.ne']
    linarith
  linarith

/-- Chernoff upper-tail bound (`≤ 1 / T^2`) for a suboptimal arm's cumulative reward sum. -/
theorem prob_suboptimal_upper_tail_le {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B αSq Δ : ℝ} (hT : 2 ≤ T) (hΔ : 0 < Δ)
    (sch : ChannelScheme Ωalg K S T) (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0)
    (T₀ : ℕ) (hα : 0 < αSq) (W : Fin T → Fin K → GameSampleSpace Ωalg K T → ℝ)
    (hW_indep : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      IndepFun (fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) (W t k)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_subg : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      HasSubgaussianMGF (fun ω ↦ W t k ω - ν.mean k) (NNReal.mk αSq hα.le)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_eq : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K, ∀ ω,
      chosenArm sch.alg sch.enc t ω = k → decodedReward sch.alg sch.enc t ω = W t k ω)
    (k : Fin K) (t : Fin T) {s : ℕ} (hs_bound : 16 * αSq * Real.log T ≤ (s : ℝ) * Δ ^ 2) :
    (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise).real
      {ω | shiftedPullCount sch T₀ t.val k ω = s ∧
        (s : ℝ) * Δ / 2 ≤ shiftedRewardSum sch ν T₀ t.val k ω} ≤
      1 / (T : ℝ) ^ 2 := by
  let lam : ℝ := Δ / (2 * αSq)
  have hlam_pos : 0 < lam := by positivity
  refine chernoff_tail_le_inv_sq hT sch ν vNoise T₀ hα W hW_indep hW_subg hW_eq
    k t.val t.isLt.le lam ?_
  rintro ω ⟨hcnt, hsum⟩
  rw [hcnt]
  have h1 : lam * ((s : ℝ) * Δ / 2) ≤ lam * shiftedRewardSum sch ν T₀ t.val k ω :=
    mul_le_mul_of_nonneg_left hsum hlam_pos.le
  have h2 : lam * ((s : ℝ) * Δ / 2) - lam ^ 2 * αSq / 2 * (s : ℝ) =
      (s : ℝ) * Δ ^ 2 / (8 * αSq) := by
    dsimp [lam]
    field_simp [hα.ne']
    ring
  have h3 : 2 * Real.log T ≤ (s : ℝ) * Δ ^ 2 / (8 * αSq) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

end ExponentialSupermartingale

end Papers.arxiv_2304_12680
