module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prathamesh Mayekar, Jonathan Scarlett,
   Vincent Y. F. Tan, "Communication-Constrained Bandits under Additive Gaussian Noise",
   arXiv:2304.12680 (v2), https://arxiv.org/abs/2304.12680. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12680.UCBMartingale

/-!
# Shifted-Start and Classical UCB Regret Bounds (Lemma 2.2)

This module proves the shifted-start Phase-2 UCB regret bound `ucb_phase_regret_bound_from`,
its `T₀ = 0` specialization `ucb_phase_regret_bound`, and the classical UCB regret bound
`ucb_regret_bound` matching Lemma 2.2 (`\ref{l:UCB}`) from Section 2 of Mayekar, Scarlett, and
Tan (`arXiv:2304.12680v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2304.12680».ucb_phase_regret_bound_from`: shifted-start Phase-2 UCB regret bound
  $8\sqrt{\alpha^2 K T \ln T} + 6KB$ for sub-Gaussian decoded rewards with variance factor
  $\alpha^2$.
* `Papers.«arxiv-2304.12680».ucb_phase_regret_bound`, `Papers.«arxiv-2304.12680».ucb_regret_bound`:
  the `T₀ = 0` specialization and the classical UCB regret bound matching Lemma 2.2.
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

/-! ### UCB event decomposition and Lemma 2.2 regret bounds -/

section UCBRegretBounds

private lemma pullCountFrom_runTranscript_eq {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} (sch : ChannelScheme Ωalg K S T) (T₀ : ℕ)
    (ω : GameSampleSpace Ωalg K T) (t : Fin T) (k : Fin K) :
    pullCountFrom T₀ (runTranscript sch.alg sch.enc ω) t k =
      shiftedPullCount sch T₀ t.val k ω := by
  simp only [pullCountFrom_def, shiftedPullCount_def]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
    runTranscript_eq_channelOutput]

private lemma shiftedRewardSum_eq_mul_empMeanFrom_sub {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (T₀ : ℕ) (ω : GameSampleSpace Ωalg K T)
    (t : Fin T) (k : Fin K) :
    shiftedRewardSum sch ν T₀ t.val k ω =
      (shiftedPullCount sch T₀ t.val k ω : ℝ) *
        (empMeanFrom T₀ (runTranscript sch.alg sch.enc ω)
          (fun s ↦ decodedReward sch.alg sch.enc s ω) t k - ν.mean k) := by
  classical
  let F : Finset (Fin T) := Finset.univ.filter fun r : Fin T ↦
    T₀ ≤ r.val ∧ r.val < t.val ∧ chosenArm sch.alg sch.enc r ω = k
  have hF_eq : (Finset.univ.filter fun r : Fin T ↦
      T₀ ≤ r.val ∧ r < t ∧ (runTranscript sch.alg sch.enc ω r).1 = k) = F := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
      runTranscript_eq_channelOutput, F]
  have hsum_F : shiftedRewardSum sch ν T₀ t.val k ω =
      ∑ r ∈ F, (decodedReward sch.alg sch.enc r ω - ν.mean k) := by
    rw [shiftedRewardSum_def, ← Finset.sum_filter]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, and_assoc]
  rw [hsum_F, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (F.card : ℝ),
    empMeanFrom_def, hF_eq, pullCountFrom_runTranscript_eq]
  have hcard : (F.card : ℝ) = (shiftedPullCount sch T₀ t.val k ω : ℝ) := by
    simp only [shiftedPullCount_def, F]
  rw [hcard]
  by_cases h0 : shiftedPullCount sch T₀ t.val k ω = 0
  · have hF0 : F = ∅ := Finset.card_eq_zero.mp h0
    simp [h0, hF0]
  · have h0R : (shiftedPullCount sch T₀ t.val k ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    field_simp [h0R]

private lemma ucb_event_decomposition {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T T₀ : ℕ} [NeZero K] {c : ℝ≥0} {B αSq : ℝ} (hT : 2 ≤ T) (hα : 0 < αSq)
    (sch : ChannelScheme Ωalg K S T) (hucb : IsUCBFrom sch T₀ αSq)
    (ν : SubgaussianBanditInstance K c B) (kstar k : Fin K) (hkstar : ν.mean kstar = ν.optimalMean)
    (hΔ : 0 < ν.gap k) (u : ℕ) (hu : 16 * αSq * Real.log T / ν.gap k ^ 2 ≤ (u : ℝ))
    (t : Fin T) (ht : T₀ ≤ t.val) (ω : GameSampleSpace Ωalg K T)
    (harm : chosenArm sch.alg sch.enc t ω = k)
    (hcnt : u ≤ shiftedPullCount sch T₀ t.val k ω) :
    (∃ sStar ∈ Finset.Icc 1 T,
      shiftedPullCount sch T₀ t.val kstar ω = sStar ∧
      shiftedRewardSum sch ν T₀ t.val kstar ω ≤ -Real.sqrt (4 * αSq * sStar * Real.log T)) ∨
    (∃ s ∈ Finset.Ico u T,
      shiftedPullCount sch T₀ t.val k ω = s ∧
      (s : ℝ) * ν.gap k / 2 ≤ shiftedRewardSum sch ν T₀ t.val k ω) := by
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  have hu_pos : 1 ≤ u := by
    have : (0 : ℝ) < u := lt_of_lt_of_le (by positivity) hu
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
  have hs_pos : 1 ≤ shiftedPullCount sch T₀ t.val k ω := le_trans hu_pos hcnt
  have hucb_le := hucb t ht ω kstar
  rw [harm] at hucb_le
  have hcnt_k : pullCountFrom T₀ (runTranscript sch.alg sch.enc ω) t k ≠ 0 := by
    rw [pullCountFrom_runTranscript_eq]
    omega
  have hcnt_kstar : pullCountFrom T₀ (runTranscript sch.alg sch.enc ω) t kstar ≠ 0 := by
    intro h0
    have htop : ucbIndexFrom T₀ (runTranscript sch.alg sch.enc ω)
        (fun s ↦ decodedReward sch.alg sch.enc s ω) αSq t kstar = ⊤ := by
      simp [ucbIndexFrom_def, h0]
    have hfin : ucbIndexFrom T₀ (runTranscript sch.alg sch.enc ω)
        (fun s ↦ decodedReward sch.alg sch.enc s ω) αSq t k =
        ((empMeanFrom T₀ (runTranscript sch.alg sch.enc ω)
          (fun s ↦ decodedReward sch.alg sch.enc s ω) t k +
          Real.sqrt (4 * αSq * Real.log T /
            (pullCountFrom T₀ (runTranscript sch.alg sch.enc ω) t k : ℝ)) : ℝ) : EReal) := by
      simp [ucbIndexFrom_def, hcnt_k]
    rw [htop, hfin, top_le_iff] at hucb_le
    exact EReal.coe_ne_top _ hucb_le
  simp only [ucbIndexFrom_def, hcnt_kstar, hcnt_k, ↓reduceIte, EReal.coe_le_coe_iff] at hucb_le
  rw [pullCountFrom_runTranscript_eq] at hcnt_kstar hcnt_k
  set sStar := shiftedPullCount sch T₀ t.val kstar ω
  set s := shiftedPullCount sch T₀ t.val k ω
  have hsStar_ge1 : 1 ≤ sStar := Nat.one_le_iff_ne_zero.mpr hcnt_kstar
  have hsStar_leT : sStar ≤ T := by
    calc sStar ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_filter_le _ _
      _ = T := Fintype.card_fin T
  have hs_ltT : s < T := by
    have hsub : (Finset.univ.filter fun r : Fin T ↦
        T₀ ≤ r.val ∧ r.val < t.val ∧ chosenArm sch.alg sch.enc r ω = k) ⊆
        Finset.univ.filter fun r : Fin T ↦ r.val < t.val := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr.2.1
    have hcard_lt : s ≤ t.val := by
      calc s ≤ (Finset.univ.filter fun r : Fin T ↦ r.val < t.val).card := Finset.card_le_card hsub
        _ = t.val := by
            suffices h : (Finset.univ.filter fun r : Fin T ↦ r.val < t.val).card =
                (Finset.univ : Finset (Fin t.val)).card by
              simpa using h
            refine Finset.card_bij (fun (r : Fin T) (hr : r ∈ Finset.univ.filter _) ↦
              (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin t.val))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun i _ ↦ ⟨⟨i.val, Nat.lt_trans i.isLt t.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    exact Nat.lt_of_le_of_lt hcard_lt t.isLt
  rw [pullCountFrom_runTranscript_eq, pullCountFrom_runTranscript_eq] at hucb_le
  change empMeanFrom T₀ (runTranscript sch.alg sch.enc ω)
      (fun r ↦ decodedReward sch.alg sch.enc r ω) t kstar +
      Real.sqrt (4 * αSq * Real.log T / (sStar : ℝ)) ≤
    empMeanFrom T₀ (runTranscript sch.alg sch.enc ω)
      (fun r ↦ decodedReward sch.alg sch.enc r ω) t k +
      Real.sqrt (4 * αSq * Real.log T / (s : ℝ)) at hucb_le
  have hbonus_k : Real.sqrt (4 * αSq * Real.log T / (s : ℝ)) ≤ ν.gap k / 2 := by
    have hs_ge : 16 * αSq * Real.log T / ν.gap k ^ 2 ≤ (s : ℝ) :=
      le_trans hu (Nat.cast_le.mpr hcnt)
    have hdiv : 4 * αSq * Real.log T / (s : ℝ) ≤ (ν.gap k / 2) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hs_ge (sq_nonneg (ν.gap k))
      have hsimp : ν.gap k ^ 2 * (16 * αSq * Real.log T / ν.gap k ^ 2) =
          16 * αSq * Real.log T := by
        field_simp [hΔ.ne']
      nlinarith
    calc Real.sqrt (4 * αSq * Real.log T / (s : ℝ))
        ≤ Real.sqrt ((ν.gap k / 2) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = ν.gap k / 2 := Real.sqrt_sq (by positivity)
  have hgap_eq : ν.gap k = ν.mean kstar - ν.mean k := by
    rw [SubgaussianBanditInstance.gap_def, hkstar]
  by_cases hcase1 : empMeanFrom T₀ (runTranscript sch.alg sch.enc ω)
      (fun r ↦ decodedReward sch.alg sch.enc r ω) t kstar +
      Real.sqrt (4 * αSq * Real.log T / (sStar : ℝ)) ≤ ν.mean kstar
  · left
    refine ⟨sStar, Finset.mem_Icc.mpr ⟨hsStar_ge1, hsStar_leT⟩, rfl, ?_⟩
    rw [shiftedRewardSum_eq_mul_empMeanFrom_sub]
    change (sStar : ℝ) * _ ≤ _
    have hsStar_pos : (0 : ℝ) < sStar := by positivity
    have hmul : (sStar : ℝ) * (empMeanFrom T₀ (runTranscript sch.alg sch.enc ω)
        (fun r ↦ decodedReward sch.alg sch.enc r ω) t kstar - ν.mean kstar) ≤
        (sStar : ℝ) * (-Real.sqrt (4 * αSq * Real.log T / (sStar : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hsStar_pos.le
    have hsqrt_id : (sStar : ℝ) * Real.sqrt (4 * αSq * Real.log T / (sStar : ℝ)) =
        Real.sqrt (4 * αSq * (sStar : ℝ) * Real.log T) := by
      calc (sStar : ℝ) * Real.sqrt (4 * αSq * Real.log T / (sStar : ℝ))
          = Real.sqrt ((sStar : ℝ) ^ 2) * Real.sqrt (4 * αSq * Real.log T / (sStar : ℝ)) := by
            rw [Real.sqrt_sq hsStar_pos.le]
        _ = Real.sqrt ((sStar : ℝ) ^ 2 * (4 * αSq * Real.log T / (sStar : ℝ))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (4 * αSq * (sStar : ℝ) * Real.log T) := by
            congr 1; field_simp [hsStar_pos.ne']
    linarith
  · right
    push Not at hcase1
    refine ⟨s, Finset.mem_Ico.mpr ⟨hcnt, hs_ltT⟩, rfl, ?_⟩
    rw [shiftedRewardSum_eq_mul_empMeanFrom_sub]
    change _ ≤ (s : ℝ) * _
    have hs_pos' : (0 : ℝ) < s := by positivity
    have hmean_ge : ν.gap k / 2 ≤ empMeanFrom T₀ (runTranscript sch.alg sch.enc ω)
        (fun r ↦ decodedReward sch.alg sch.enc r ω) t k - ν.mean k := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hmean_ge hs_pos'.le
    linarith

private lemma card_filter_prefix_lt_le {T : ℕ} (S : Finset (Fin T)) (u : ℕ) :
    (S.filter fun t ↦ (S.filter fun r ↦ r < t).card < u).card ≤ u := by
  let f : Fin T → ℕ := fun t ↦ (S.filter fun r ↦ r < t).card
  let A : Finset (Fin T) := S.filter fun t ↦ f t < u
  have hinj : Set.InjOn f A := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exfalso
      have hssub : (S.filter fun r ↦ r < t₁) ⊂ (S.filter fun r ↦ r < t₂) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr ↦ ?_, ?_⟩
        · simp only [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, lt_trans hr.2 hlt⟩
        · intro heq
          have hm : t₁ ∈ S.filter fun r ↦ r < t₂ :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht₁).1, hlt⟩
          rw [← heq] at hm
          exact lt_irrefl t₁ (Finset.mem_filter.mp hm).2
      exact (Finset.card_lt_card hssub).ne hfeq
    · rfl
    · exfalso
      have hssub : (S.filter fun r ↦ r < t₂) ⊂ (S.filter fun r ↦ r < t₁) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr ↦ ?_, ?_⟩
        · simp only [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, lt_trans hr.2 hgt⟩
        · intro heq
          have hm : t₂ ∈ S.filter fun r ↦ r < t₁ :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht₂).1, hgt⟩
          rw [← heq] at hm
          exact lt_irrefl t₂ (Finset.mem_filter.mp hm).2
      exact (Finset.card_lt_card hssub).ne hfeq.symm
  have himg : A.image f ⊆ Finset.range u := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
  calc A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range u).card := Finset.card_le_card himg
    _ = u := Finset.card_range u

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma expected_suboptimal_pulls_le {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T T₀ : ℕ} [NeZero K] {c : ℝ≥0} {B αSq : ℝ} (hT : 2 ≤ T) (hα : 0 < αSq)
    (sch : ChannelScheme Ωalg K S T) (hucb : IsUCBFrom sch T₀ αSq)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0)
    (W : Fin T → Fin K → GameSampleSpace Ωalg K T → ℝ)
    (hW_indep : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      IndepFun (fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) (W t k)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_subg : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      HasSubgaussianMGF (fun ω ↦ W t k ω - ν.mean k) (NNReal.mk αSq hα.le)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_eq : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K, ∀ ω,
      chosenArm sch.alg sch.enc t ω = k → decodedReward sch.alg sch.enc t ω = W t k ω)
    (kstar k : Fin K) (hkstar : ν.mean kstar = ν.optimalMean) (hΔ : 0 < ν.gap k) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ T₀ ≤ t.val),
      (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise).real
        {ω | chosenArm sch.alg sch.enc t ω = k} ≤
      16 * αSq * Real.log T / ν.gap k ^ 2 + 3 := by
  classical
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  let μ := @protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise
  have : IsProbabilityMeasure μ := isProbabilityMeasure_protocolMeasure sch.μalg ν vNoise
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  let thresh : ℝ := 16 * αSq * Real.log T / ν.gap k ^ 2
  let u : ℕ := Nat.ceil thresh
  have hu_ge : thresh ≤ (u : ℝ) := Nat.le_ceil thresh
  have hu_lt : (u : ℝ) < thresh + 1 := Nat.ceil_lt_add_one (by positivity)
  let R₀ : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ T₀ ≤ t.val
  have hR₀_card : (R₀.card : ℝ) ≤ T := by
    calc (R₀.card : ℝ) ≤ ((Finset.univ : Finset (Fin T)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ = T := by simp
  let E₁ : Fin T → ℕ → Set (GameSampleSpace Ωalg K T) := fun t sStar ↦
    {ω | shiftedPullCount sch T₀ t.val kstar ω = sStar ∧
      shiftedRewardSum sch ν T₀ t.val kstar ω ≤ -Real.sqrt (4 * αSq * sStar * Real.log T)}
  let E₂ : Fin T → ℕ → Set (GameSampleSpace Ωalg K T) := fun t s ↦
    {ω | shiftedPullCount sch T₀ t.val k ω = s ∧
      (s : ℝ) * ν.gap k / 2 ≤ shiftedRewardSum sch ν T₀ t.val k ω}
  let A_low : Fin T → Set (GameSampleSpace Ωalg K T) := fun t ↦
    {ω | chosenArm sch.alg sch.enc t ω = k ∧ shiftedPullCount sch T₀ t.val k ω < u}
  have hmeas_E₁ : ∀ t sStar, MeasurableSet (E₁ t sStar) := fun t sStar ↦
    (measurableSet_eq_fun (measurable_shiftedPullCount sch T₀ t.val kstar) measurable_const).inter
      (measurableSet_le (measurable_shiftedRewardSum sch ν T₀ t.val kstar) measurable_const)
  have hmeas_E₂ : ∀ t s, MeasurableSet (E₂ t s) := fun t s ↦
    (measurableSet_eq_fun (measurable_shiftedPullCount sch T₀ t.val k) measurable_const).inter
      (measurableSet_le measurable_const (measurable_shiftedRewardSum sch ν T₀ t.val k))
  have hmeas_A_low : ∀ t, MeasurableSet (A_low t) := fun t ↦
    (measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const).inter
      (measurableSet_lt (measurable_shiftedPullCount sch T₀ t.val k) measurable_const)
  have hround_le : ∀ t ∈ R₀,
      μ.real {ω | chosenArm sch.alg sch.enc t ω = k} ≤
        μ.real (A_low t) + (∑ sStar ∈ Finset.Icc 1 T, μ.real (E₁ t sStar)) +
          ∑ s ∈ Finset.Ico u T, μ.real (E₂ t s) := by
    intro t ht
    have hsub : {ω | chosenArm sch.alg sch.enc t ω = k} ⊆
        A_low t ∪ (⋃ sStar ∈ Finset.Icc 1 T, E₁ t sStar) ∪
          (⋃ s ∈ Finset.Ico u T, E₂ t s) := by
      intro ω hω
      by_cases hlt : shiftedPullCount sch T₀ t.val k ω < u
      · exact Or.inl (Or.inl ⟨hω, hlt⟩)
      · push Not at hlt
        rcases ucb_event_decomposition hT hα sch hucb ν kstar k hkstar hΔ u hu_ge t
          (Finset.mem_filter.mp ht).2 ω hω hlt with ⟨sStar, hsStar, h1⟩ | ⟨s, hs, h2⟩
        · exact Or.inl (Or.inr (Set.mem_biUnion hsStar h1))
        · exact Or.inr (Set.mem_biUnion hs h2)
    have hm1 : MeasurableSet (⋃ sStar ∈ Finset.Icc 1 T, E₁ t sStar) :=
      Finset.measurableSet_biUnion _ fun sStar _ ↦ hmeas_E₁ t sStar
    have hm2 : MeasurableSet (⋃ s ∈ Finset.Ico u T, E₂ t s) :=
      Finset.measurableSet_biUnion _ fun s _ ↦ hmeas_E₂ t s
    calc μ.real {ω | chosenArm sch.alg sch.enc t ω = k}
        ≤ μ.real (A_low t ∪ (⋃ sStar ∈ Finset.Icc 1 T, E₁ t sStar) ∪
            (⋃ s ∈ Finset.Ico u T, E₂ t s)) := measureReal_mono hsub
      _ ≤ μ.real (A_low t ∪ (⋃ sStar ∈ Finset.Icc 1 T, E₁ t sStar)) +
            μ.real (⋃ s ∈ Finset.Ico u T, E₂ t s) :=
          measureReal_union_le _ _
      _ ≤ (μ.real (A_low t) + μ.real (⋃ sStar ∈ Finset.Icc 1 T, E₁ t sStar)) +
            μ.real (⋃ s ∈ Finset.Ico u T, E₂ t s) :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ μ.real (A_low t) + (∑ sStar ∈ Finset.Icc 1 T, μ.real (E₁ t sStar)) +
            ∑ s ∈ Finset.Ico u T, μ.real (E₂ t s) := by
          gcongr
          · exact measureReal_biUnion_finset_le _ _
          · exact measureReal_biUnion_finset_le _ _
  have hsum_low : ∑ t ∈ R₀, μ.real (A_low t) ≤ (u : ℝ) := by
    have h_int : ∑ t ∈ R₀, μ.real (A_low t) =
        ∫ ω, (∑ t ∈ R₀, (A_low t).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
      rw [integral_finset_sum_aux μ R₀ _
        fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas_A_low t)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_indicator_const 1 (hmeas_A_low t), smul_eq_mul, mul_one]
    rw [h_int]
    calc ∫ ω, (∑ t ∈ R₀, (A_low t).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ
        ≤ ∫ _ : GameSampleSpace Ωalg K T, (u : ℝ) ∂μ := by
          refine integral_mono
            (integrable_finset_sum_aux μ R₀ _
              fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas_A_low t))
            (integrable_const _) fun ω ↦ ?_
          let Sω : Finset (Fin T) := R₀.filter fun t ↦ chosenArm sch.alg sch.enc t ω = k
          have hsum_card : (∑ t ∈ R₀, (A_low t).indicator (fun _ ↦ (1 : ℝ)) ω) =
              ((Sω.filter fun t ↦ (Sω.filter fun r ↦ r < t).card < u).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            have h1 : (∑ t ∈ Sω, ((if (Sω.filter fun r ↦ r < t).card < u then 1 else 0 : ℕ) : ℝ)) =
                ∑ t ∈ R₀, (if chosenArm sch.alg sch.enc t ω = k then
                  ((if (Sω.filter fun r ↦ r < t).card < u then 1 else 0 : ℕ) : ℝ) else 0) := by
              rw [← Finset.sum_filter]
            rw [h1]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hcnt_eq : (Sω.filter fun r ↦ r < t).card = shiftedPullCount sch T₀ t.val k ω := by
              simp only [Sω, R₀, shiftedPullCount_def]
              congr 1
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
              tauto
            simp only [A_low, Set.indicator, Set.mem_ofPred_eq, hcnt_eq]
            by_cases ha : chosenArm sch.alg sch.enc t ω = k <;>
              by_cases hb : shiftedPullCount sch T₀ t.val k ω < u <;>
              simp [ha, hb]
          rw [hsum_card]
          exact Nat.cast_le.mpr (card_filter_prefix_lt_le Sω u)
      _ = (u : ℝ) := by simp
  have hsum_E₁ : ∑ t ∈ R₀, ∑ sStar ∈ Finset.Icc 1 T, μ.real (E₁ t sStar) ≤ 1 := by
    have hterm : ∀ t ∈ R₀, ∑ sStar ∈ Finset.Icc 1 T, μ.real (E₁ t sStar) ≤
        (T : ℝ) * (1 / (T : ℝ) ^ 2) := by
      intro t _
      calc ∑ sStar ∈ Finset.Icc 1 T, μ.real (E₁ t sStar)
          ≤ ∑ _ ∈ Finset.Icc 1 T, (1 / (T : ℝ) ^ 2) :=
            Finset.sum_le_sum fun sStar hsStar ↦
              prob_optimal_lower_tail_le hT sch ν vNoise T₀ hα W hW_indep hW_subg hW_eq
                kstar t (Finset.mem_Icc.mp hsStar).1
        _ = ((Finset.Icc 1 T).card : ℝ) * (1 / (T : ℝ) ^ 2) := by simp
        _ ≤ (T : ℝ) * (1 / (T : ℝ) ^ 2) := by
            gcongr
            rw [Nat.card_Icc]
            exact Nat.cast_le.mpr (by omega)
    have hT_ne : (T : ℝ) ≠ 0 := by positivity
    calc ∑ t ∈ R₀, ∑ sStar ∈ Finset.Icc 1 T, μ.real (E₁ t sStar)
        ≤ ∑ _ ∈ R₀, (T : ℝ) * (1 / (T : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (R₀.card : ℝ) * ((T : ℝ) * (1 / (T : ℝ) ^ 2)) := by simp
      _ ≤ (T : ℝ) * ((T : ℝ) * (1 / (T : ℝ) ^ 2)) := by gcongr
      _ = 1 := by field_simp [hT_ne]
  have hsum_E₂ : ∑ t ∈ R₀, ∑ s ∈ Finset.Ico u T, μ.real (E₂ t s) ≤ 1 := by
    have hterm : ∀ t ∈ R₀, ∑ s ∈ Finset.Ico u T, μ.real (E₂ t s) ≤
        (T : ℝ) * (1 / (T : ℝ) ^ 2) := by
      intro t _
      calc ∑ s ∈ Finset.Ico u T, μ.real (E₂ t s)
          ≤ ∑ _ ∈ Finset.Ico u T, (1 / (T : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have hs_ge : (u : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hs).1
            have hs_bound : 16 * αSq * Real.log T ≤ (s : ℝ) * ν.gap k ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_right (le_trans hu_ge hs_ge) (sq_nonneg (ν.gap k))
              have h2 : thresh * ν.gap k ^ 2 = 16 * αSq * Real.log T := by
                dsimp [thresh]
                field_simp [hΔ.ne']
              linarith
            exact prob_suboptimal_upper_tail_le hT hΔ sch ν vNoise T₀ hα W
              hW_indep hW_subg hW_eq k t hs_bound
        _ = ((Finset.Ico u T).card : ℝ) * (1 / (T : ℝ) ^ 2) := by simp
        _ ≤ (T : ℝ) * (1 / (T : ℝ) ^ 2) := by
            gcongr
            rw [Nat.card_Ico]
            exact Nat.cast_le.mpr (Nat.sub_le T u)
    have hT_ne : (T : ℝ) ≠ 0 := by positivity
    calc ∑ t ∈ R₀, ∑ s ∈ Finset.Ico u T, μ.real (E₂ t s)
        ≤ ∑ _ ∈ R₀, (T : ℝ) * (1 / (T : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (R₀.card : ℝ) * ((T : ℝ) * (1 / (T : ℝ) ^ 2)) := by simp
      _ ≤ (T : ℝ) * ((T : ℝ) * (1 / (T : ℝ) ^ 2)) := by gcongr
      _ = 1 := by field_simp [hT_ne]
  calc ∑ t ∈ R₀, μ.real {ω | chosenArm sch.alg sch.enc t ω = k}
      ≤ ∑ t ∈ R₀, (μ.real (A_low t) + (∑ sStar ∈ Finset.Icc 1 T, μ.real (E₁ t sStar)) +
          ∑ s ∈ Finset.Ico u T, μ.real (E₂ t s)) := Finset.sum_le_sum hround_le
    _ = (∑ t ∈ R₀, μ.real (A_low t)) +
          (∑ t ∈ R₀, ∑ sStar ∈ Finset.Icc 1 T, μ.real (E₁ t sStar)) +
          (∑ t ∈ R₀, ∑ s ∈ Finset.Ico u T, μ.real (E₂ t s)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (u : ℝ) + 1 + 1 := by linarith
    _ ≤ thresh + 3 := by linarith

/-- Under `protocolMeasure`, the round-`t` reward `ω.2.1 (t, k)` and round-`t` noise `ω.2.2 t`
are independent. -/
theorem indepFun_reward_noise_protocolMeasure {Ωalg : Type*} [MeasurableSpace Ωalg]
    {K T : ℕ} {c : ℝ≥0} {B : ℝ} (μalg : Measure Ωalg) [IsProbabilityMeasure μalg]
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) (t : Fin T) (k : Fin K) :
    IndepFun (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (t, k))
      (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.2 t)
      (protocolMeasure (T := T) μalg ν vNoise) := by
  have : ∀ j : Fin K, IsProbabilityMeasure (ν.armDist j) := fun j ↦ (ν.arm_valid j).isProb
  let μX : Measure (Fin T × Fin K → ℝ) := Measure.pi fun p : Fin T × Fin K ↦ ν.armDist p.2
  let μZ : Measure (Fin T → ℝ) := Measure.pi fun _ : Fin T ↦ gaussianReal 0 vNoise
  have hprod : IndepFun (fun q : (Fin T × Fin K → ℝ) × (Fin T → ℝ) ↦ q.1 (t, k))
      (fun q : (Fin T × Fin K → ℝ) × (Fin T → ℝ) ↦ q.2 t) (μX.prod μZ) :=
    ProbabilityTheory.indepFun_prod (measurable_pi_apply (t, k)) (measurable_pi_apply t)
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hprod ⊢
  intro A B hA hB
  let f : GameSampleSpace Ωalg K T → (Fin T × Fin K → ℝ) × (Fin T → ℝ) :=
    fun ω ↦ (ω.2.1, ω.2.2)
  have hf : MeasurePreserving f (protocolMeasure (T := T) μalg ν vNoise) (μX.prod μZ) :=
    measurePreserving_snd
  have hmA : MeasurableSet ((fun q : (Fin T × Fin K → ℝ) × (Fin T → ℝ) ↦ q.1 (t, k)) ⁻¹' A) :=
    ((measurable_pi_apply (t, k)).comp measurable_fst) hA
  have hmB : MeasurableSet ((fun q : (Fin T × Fin K → ℝ) × (Fin T → ℝ) ↦ q.2 t) ⁻¹' B) :=
    ((measurable_pi_apply t).comp measurable_snd) hB
  change (protocolMeasure (T := T) μalg ν vNoise)
      (f ⁻¹' ((fun q ↦ q.1 (t, k)) ⁻¹' A ∩ (fun q ↦ q.2 t) ⁻¹' B)) =
    (protocolMeasure (T := T) μalg ν vNoise) (f ⁻¹' ((fun q ↦ q.1 (t, k)) ⁻¹' A)) *
      (protocolMeasure (T := T) μalg ν vNoise) (f ⁻¹' ((fun q ↦ q.2 t) ⁻¹' B))
  rw [hf.measure_preimage (hmA.inter hmB).nullMeasurableSet,
    hf.measure_preimage hmA.nullMeasurableSet, hf.measure_preimage hmB.nullMeasurableSet]
  exact hprod A B hA hB

/-- Shifted-start Phase-2 UCB regret bound (`\ref{l:UCB}`): when `sch` selects arms according to
`IsUCBFrom sch T₀ αSq` and each round-arm reward estimate on `{A_t = k}` equals a fresh
`αSq`-sub-Gaussian variable `W t k` independent of pre-round state `(ω.1, simulatePrefix ... t)`,
the cumulative expected regret over rounds `t ≥ T₀` is at most
`8 * Real.sqrt (αSq * K * T * Real.log T) + 6 * K * B`. -/
theorem ucb_phase_regret_bound_from {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T T₀ : ℕ} [NeZero K] {c : ℝ≥0} {B αSq : ℝ}
    (hB : 0 ≤ B) (hα : 0 < αSq)
    (sch : ChannelScheme Ωalg K S T) (hucb : IsUCBFrom sch T₀ αSq)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0)
    (W : Fin T → Fin K → GameSampleSpace Ωalg K T → ℝ)
    (hW_indep : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      IndepFun (fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) (W t k)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_subg : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K,
      HasSubgaussianMGF (fun ω ↦ W t k ω - ν.mean k) (NNReal.mk αSq hα.le)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_eq : ∀ t : Fin T, T₀ ≤ t.val → ∀ k : Fin K, ∀ ω,
      chosenArm sch.alg sch.enc t ω = k → decodedReward sch.alg sch.enc t ω = W t k ω) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ T₀ ≤ t.val), ∑ k : Fin K,
      (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise).real
        {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k ≤
      8 * Real.sqrt (αSq * K * T * Real.log T) + 6 * K * B := by
  classical
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  let μ := @protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise
  have : IsProbabilityMeasure μ := isProbabilityMeasure_protocolMeasure sch.μalg ν vNoise
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  let R₀ : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ T₀ ≤ t.val
  have hpart : ∀ t : Fin T, ∑ k : Fin K, μ.real {ω | chosenArm sch.alg sch.enc t ω = k} = 1 := by
    intro t
    have hdisj : Pairwise fun i j : Fin K ↦
        Disjoint {ω | chosenArm sch.alg sch.enc t ω = i}
          {ω | chosenArm sch.alg sch.enc t ω = j} := by
      intro i j hij
      rw [Set.disjoint_left]
      intro ω hi hj
      exact hij (hi.symm.trans hj)
    have hunion : (⋃ k : Fin K, {ω | chosenArm sch.alg sch.enc t ω = k}) = Set.univ := by
      ext ω; simp
    rw [← measureReal_iUnion_fintype hdisj (fun k ↦
      measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const), hunion,
      Measure.real_def, measure_univ]
    simp
  by_cases hT : 2 ≤ T
  · obtain ⟨kstar, hkstar⟩ := ν.exists_optimal_arm
    have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
    have hT_pos : (0 : ℝ) < T := by positivity
    let Δ₀ : ℝ := Real.sqrt (16 * αSq * (K : ℝ) * Real.log T / (T : ℝ))
    have hΔ₀_pos : 0 < Δ₀ := Real.sqrt_pos.mpr (by positivity)
    let Nbar : Fin K → ℝ := fun k ↦
      ∑ t ∈ R₀, μ.real {ω | chosenArm sch.alg sch.enc t ω = k}
    have hNbar_nonneg : ∀ k : Fin K, 0 ≤ Nbar k := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hNbar_sum : ∑ k : Fin K, Nbar k ≤ T := by
      calc ∑ k : Fin K, Nbar k
          = ∑ t ∈ R₀, ∑ k : Fin K, μ.real {ω | chosenArm sch.alg sch.enc t ω = k} :=
            Finset.sum_comm
        _ = (R₀.card : ℝ) := by simp [hpart]
        _ ≤ ((Finset.univ : Finset (Fin T)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_filter_le _ _)
        _ = T := by simp
    let Small : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ ν.gap k ≤ Δ₀
    let Large : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ Δ₀ < ν.gap k
    have hsmall_le : ∑ k ∈ Small, Nbar k * ν.gap k ≤ 4 * Real.sqrt (αSq * K * T * Real.log T) := by
      have hT_sq : Real.sqrt ((T : ℝ) ^ 2) = (T : ℝ) := Real.sqrt_sq hT_pos.le
      have hT_mul : (T : ℝ) * Δ₀ = 4 * Real.sqrt (αSq * K * T * Real.log T) := by
        calc (T : ℝ) * Δ₀
            = Real.sqrt ((T : ℝ) ^ 2) *
                Real.sqrt (16 * αSq * (K : ℝ) * Real.log T / (T : ℝ)) := by
              rw [hT_sq]
          _ = Real.sqrt ((T : ℝ) ^ 2 * (16 * αSq * (K : ℝ) * Real.log T / (T : ℝ))) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (4 ^ 2 * (αSq * (K : ℝ) * (T : ℝ) * Real.log T)) := by
              congr 1; field_simp [hT_pos.ne']; ring
          _ = 4 * Real.sqrt (αSq * K * T * Real.log T) := by
              rw [Real.sqrt_mul (sq_nonneg 4), Real.sqrt_sq (by norm_num)]
      calc ∑ k ∈ Small, Nbar k * ν.gap k
          ≤ ∑ k ∈ Small, Nbar k * Δ₀ :=
            Finset.sum_le_sum fun k hk ↦
              mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hk).2 (hNbar_nonneg k)
        _ = (∑ k ∈ Small, Nbar k) * Δ₀ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ k : Fin K, Nbar k) * Δ₀ :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun k _ _ ↦ hNbar_nonneg k) hΔ₀_pos.le
        _ ≤ (T : ℝ) * Δ₀ := mul_le_mul_of_nonneg_right hNbar_sum hΔ₀_pos.le
        _ = 4 * Real.sqrt (αSq * K * T * Real.log T) := hT_mul
    have hlarge_le : ∑ k ∈ Large, Nbar k * ν.gap k ≤
        4 * Real.sqrt (αSq * K * T * Real.log T) + 6 * K * B := by
      have hterm : ∀ k ∈ Large, Nbar k * ν.gap k ≤
          4 * Real.sqrt (αSq * (T : ℝ) * Real.log T / (K : ℝ)) + 6 * B := by
        intro k hk
        have hk_gt : Δ₀ < ν.gap k := (Finset.mem_filter.mp hk).2
        have hΔk_pos : 0 < ν.gap k := lt_trans hΔ₀_pos hk_gt
        have hpulls := expected_suboptimal_pulls_le hT hα sch hucb ν vNoise W
          hW_indep hW_subg hW_eq kstar k hkstar hΔk_pos
        have hmul1 : Nbar k * ν.gap k ≤
            (16 * αSq * Real.log T / ν.gap k ^ 2 + 3) * ν.gap k :=
          mul_le_mul_of_nonneg_right hpulls hΔk_pos.le
        have hrew : (16 * αSq * Real.log T / ν.gap k ^ 2 + 3) * ν.gap k =
            16 * αSq * Real.log T / ν.gap k + 3 * ν.gap k := by
          field_simp [hΔk_pos.ne']
        have hdiv_le : 16 * αSq * Real.log T / ν.gap k ≤ 16 * αSq * Real.log T / Δ₀ :=
          div_le_div_of_nonneg_left (by positivity) hΔ₀_pos hk_gt.le
        have hΔ₀_eq : Δ₀ = 4 * Real.sqrt (αSq * (K : ℝ) * Real.log T / (T : ℝ)) := by
          calc Δ₀ = Real.sqrt (4 ^ 2 * (αSq * (K : ℝ) * Real.log T / (T : ℝ))) := by
                dsimp [Δ₀]; congr 1; ring
            _ = 4 * Real.sqrt (αSq * (K : ℝ) * Real.log T / (T : ℝ)) := by
                rw [Real.sqrt_mul (sq_nonneg 4), Real.sqrt_sq (by norm_num)]
        have hdiv_eq : 16 * αSq * Real.log T / Δ₀ =
            4 * Real.sqrt (αSq * (T : ℝ) * Real.log T / (K : ℝ)) := by
          rw [hΔ₀_eq]
          have h1 : 16 * αSq * Real.log T /
              (4 * Real.sqrt (αSq * (K : ℝ) * Real.log T / (T : ℝ))) =
              4 * (αSq * Real.log T / Real.sqrt (αSq * (K : ℝ) * Real.log T / (T : ℝ))) := by
            ring
          rw [h1]
          congr 1
          rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne',
            ← Real.sqrt_mul (by positivity)]
          have hprod : αSq * (T : ℝ) * Real.log T / (K : ℝ) *
              (αSq * (K : ℝ) * Real.log T / (T : ℝ)) = (αSq * Real.log T) ^ 2 := by
            field_simp [hK_pos.ne', hT_pos.ne']
          rw [hprod, Real.sqrt_sq (by positivity)]
        have hgap_b := ν.gap_le_two_mul hB k
        linarith
      have hLarge_card : (Large.card : ℝ) ≤ (K : ℝ) := by
        have hnat : Large.card ≤ K := by
          calc Large.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
            _ = K := Fintype.card_fin K
        exact Nat.cast_le.mpr hnat
      have hK_sq : Real.sqrt ((K : ℝ) ^ 2) = (K : ℝ) := Real.sqrt_sq hK_pos.le
      have hK_mul : (K : ℝ) * (4 * Real.sqrt (αSq * (T : ℝ) * Real.log T / (K : ℝ)) + 6 * B) =
          4 * Real.sqrt (αSq * K * T * Real.log T) + 6 * K * B := by
        calc (K : ℝ) * (4 * Real.sqrt (αSq * (T : ℝ) * Real.log T / (K : ℝ)) + 6 * B)
            = 4 * (Real.sqrt ((K : ℝ) ^ 2) *
                Real.sqrt (αSq * (T : ℝ) * Real.log T / (K : ℝ))) + 6 * (K : ℝ) * B := by
              rw [hK_sq]; ring
          _ = 4 * Real.sqrt ((K : ℝ) ^ 2 * (αSq * (T : ℝ) * Real.log T / (K : ℝ))) +
                6 * (K : ℝ) * B := by
              rw [← Real.sqrt_mul (sq_nonneg _)]
          _ = 4 * Real.sqrt (αSq * K * T * Real.log T) + 6 * K * B := by
              congr 2; field_simp [hK_pos.ne']
      calc ∑ k ∈ Large, Nbar k * ν.gap k
          ≤ ∑ _ ∈ Large, (4 * Real.sqrt (αSq * (T : ℝ) * Real.log T / (K : ℝ)) + 6 * B) :=
            Finset.sum_le_sum hterm
        _ = (Large.card : ℝ) *
              (4 * Real.sqrt (αSq * (T : ℝ) * Real.log T / (K : ℝ)) + 6 * B) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) *
              (4 * Real.sqrt (αSq * (T : ℝ) * Real.log T / (K : ℝ)) + 6 * B) :=
            mul_le_mul_of_nonneg_right hLarge_card (by positivity)
        _ = 4 * Real.sqrt (αSq * K * T * Real.log T) + 6 * K * B := hK_mul
    have hsplit_arms : ∑ k : Fin K, Nbar k * ν.gap k =
        (∑ k ∈ Small, Nbar k * ν.gap k) + (∑ k ∈ Large, Nbar k * ν.gap k) := by
      have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun k : Fin K ↦ ν.gap k ≤ Δ₀) (f := fun k : Fin K ↦ Nbar k * ν.gap k)
      have hlarge_eq : Finset.univ.filter (fun k : Fin K ↦ ¬ ν.gap k ≤ Δ₀) = Large := by
        ext k; simp [Large]
      rw [hlarge_eq] at h
      exact h.symm
    have hcomm : ∑ t ∈ R₀, ∑ k : Fin K,
        μ.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k =
        ∑ k : Fin K, Nbar k * ν.gap k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hcomm, hsplit_arms]
    linarith
  · push Not at hT
    have hsqrt_nonneg : 0 ≤ 8 * Real.sqrt (αSq * K * T * Real.log T) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hK_ge1 : (1 : ℝ) ≤ K := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
    have hR₀_leT : (R₀.card : ℝ) ≤ (T : ℝ) := by
      have hnat : R₀.card ≤ T := by
        calc R₀.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_filter_le _ _
          _ = T := Fintype.card_fin T
      exact Nat.cast_le.mpr hnat
    calc ∑ t ∈ R₀, ∑ k : Fin K,
          μ.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k
        ≤ ∑ t ∈ R₀, ∑ k : Fin K,
            μ.real {ω | chosenArm sch.alg sch.enc t ω = k} * (2 * B) := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (ν.gap_le_two_mul hB k) measureReal_nonneg
      _ = ∑ t ∈ R₀, (∑ k : Fin K, μ.real {ω | chosenArm sch.alg sch.enc t ω = k}) * (2 * B) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_mul]
      _ = (R₀.card : ℝ) * (2 * B) := by simp [hpart]
      _ ≤ (T : ℝ) * (2 * B) := mul_le_mul_of_nonneg_right hR₀_leT (by positivity)
      _ ≤ 1 * (2 * B) := by
          have hT1 : (T : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hT
          exact mul_le_mul_of_nonneg_right hT1 (by positivity)
      _ ≤ 6 * (K : ℝ) * B := by nlinarith
      _ ≤ 8 * Real.sqrt (αSq * K * T * Real.log T) + 6 * K * B := by linarith

/-- Specialization of `ucb_phase_regret_bound_from` to `T₀ = 0`: any `ChannelScheme` running UCB
from round `0` with `αSq`-sub-Gaussian decoded reward estimates incurs expected cumulative regret at
most `8 * Real.sqrt (αSq * K * T * Real.log T) + 6 * K * B`. -/
theorem ucb_phase_regret_bound {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} [NeZero K] {c : ℝ≥0} {B αSq : ℝ} (hB : 0 ≤ B) (hα : 0 < αSq)
    (sch : ChannelScheme Ωalg K S T) (hucb : IsUCBFrom sch 0 αSq)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0)
    (W : Fin T → Fin K → GameSampleSpace Ωalg K T → ℝ)
    (hW_indep : ∀ t : Fin T, ∀ k : Fin K,
      IndepFun (fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) (W t k)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_subg : ∀ t : Fin T, ∀ k : Fin K,
      HasSubgaussianMGF (fun ω ↦ W t k ω - ν.mean k) (NNReal.mk αSq hα.le)
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise))
    (hW_eq : ∀ t : Fin T, ∀ k : Fin K, ∀ ω,
      chosenArm sch.alg sch.enc t ω = k → decodedReward sch.alg sch.enc t ω = W t k ω) :
    expectedRegret sch ν vNoise ≤
      8 * Real.sqrt (αSq * K * T * Real.log T) + 6 * K * B := by
  rw [expectedRegret_eq_sum_gap]
  have h := ucb_phase_regret_bound_from hB hα sch hucb ν vNoise W
    (fun t _ k ↦ hW_indep t k) (fun t _ k ↦ hW_subg t k) (fun t _ k ↦ hW_eq t k)
  simpa using h

/-- Classical UCB regret bound (Lemma 2.2, `\ref{l:UCB}`): in the direct-feedback bandit game
(`ucbScheme (c : ℝ)` with noiseless identity feedback `vNoise = 0`), for any `c`-sub-Gaussian
bandit instance `ν : SubgaussianBanditInstance K c B` (`0 ≤ B`, `0 < (c : ℝ)`), the expected
cumulative regret satisfies
`expectedRegret (ucbScheme (c : ℝ)) ν 0 ≤ 8 * √(c * K * T * ln T) + 6 * K * B`. -/
theorem ucb_regret_bound {K T : ℕ} [NeZero K] {c : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hc : 0 < (c : ℝ)) (ν : SubgaussianBanditInstance K c B) :
    expectedRegret (ucbScheme (K := K) (T := T) (c : ℝ)) ν 0 ≤
      8 * Real.sqrt ((c : ℝ) * K * T * Real.log T) + 6 * K * B := by
  have : IsProbabilityMeasure (ucbScheme (K := K) (T := T) (c : ℝ)).μalg :=
    (ucbScheme (K := K) (T := T) (c : ℝ)).isProb_alg
  let W : Fin T → Fin K → GameSampleSpace Unit K T → ℝ :=
    fun t k ω ↦ ω.2.1 (t, k) + ω.2.2 t
  refine ucb_phase_regret_bound hB hc (ucbScheme (K := K) (T := T) (c : ℝ))
    (isUCBFrom_ucbScheme (K := K) (T := T) (c : ℝ)) ν 0 W
    (fun t k ↦ (indepFun_simulatePrefix_round (ucbScheme (K := K) (T := T) (c : ℝ)) ν 0 t).comp
      measurable_id (((measurable_pi_apply k).comp measurable_fst).add measurable_snd))
    (fun t k ↦ ?_)
    (fun t k ω harm ↦ ?_)
  · have hlawX := hasLaw_reward_protocolMeasure
      (ucbScheme (K := K) (T := T) (c : ℝ)).μalg ν 0 t k
    have hlawZ := hasLaw_noise_protocolMeasure
      (ucbScheme (K := K) (T := T) (c : ℝ)).μalg ν 0 t
    have hsubg_k : HasSubgaussianMGF (fun x : ℝ ↦ x - ν.mean k) c (ν.armDist k) :=
      (ν.arm_valid k).subgaussian_centered
    have hX : HasSubgaussianMGF (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) - ν.mean k)
        (NNReal.mk (c : ℝ) hc.le)
        (@protocolMeasure Unit _ K T c B (ucbScheme (K := K) (T := T) (c : ℝ)).μalg
          (ucbScheme (K := K) (T := T) (c : ℝ)).isProb_alg ν 0) := by
      refine ⟨fun lam ↦ ?_, fun lam ↦ ?_⟩
      · have hi := hsubg_k.integrable_exp_mul lam
        rw [← hlawX.map_eq] at hi
        exact (integrable_map_measure hi.aestronglyMeasurable hlawX.aemeasurable).mp hi
      · have hmgf : mgf (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) - ν.mean k)
            (@protocolMeasure Unit _ K T c B (ucbScheme (K := K) (T := T) (c : ℝ)).μalg
              (ucbScheme (K := K) (T := T) (c : ℝ)).isProb_alg ν 0)
            lam = mgf (fun x : ℝ ↦ x - ν.mean k) (ν.armDist k) lam := by
          rw [mgf, mgf, ← hlawX.map_eq, integral_map hlawX.aemeasurable (by fun_prop)]
        rw [hmgf]
        exact hsubg_k.mgf_le lam
    have hindXZ : IndepFun
        (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) - ν.mean k)
        (fun ω : GameSampleSpace Unit K T ↦ ω.2.2 t)
        (@protocolMeasure Unit _ K T c B (ucbScheme (K := K) (T := T) (c : ℝ)).μalg
          (ucbScheme (K := K) (T := T) (c : ℝ)).isProb_alg ν 0) :=
      (indepFun_reward_noise_protocolMeasure
        (ucbScheme (K := K) (T := T) (c : ℝ)).μalg ν 0 t k).comp
        (measurable_id.sub measurable_const) measurable_id
    have hadd := HasSubgaussianMGF.add_const_mul_gaussian (a := 1) hX hlawZ hindXZ
    have hparam : NNReal.mk (c : ℝ) hc.le + NNReal.mk (1 ^ 2) (sq_nonneg 1) * 0 =
        NNReal.mk (c : ℝ) hc.le := by
      ext; simp
    have hfun : (fun ω : GameSampleSpace Unit K T ↦
        (ω.2.1 (t, k) - ν.mean k) + 1 * ω.2.2 t) =
        fun ω ↦ W t k ω - ν.mean k := by
      ext ω; dsimp [W]; ring
    rwa [hparam, hfun] at hadd
  · rw [← harm]
    simp [decodedReward_def, channelOutput_def, encodedSymbol_def,
      ucbScheme_def, ucbAlgorithm_def, W]

/-- Corollary of `ucb_regret_bound` when `1 ≤ αSq`, using the built-in `1`-sub-Gaussianity of
every arm in `BanditInstance K B`. -/
theorem ucb_regret_bound_of_one_le {K T : ℕ} [NeZero K] {B αSq : ℝ} (hB : 0 ≤ B) (hα : 1 ≤ αSq)
    (ν : BanditInstance K B) :
    expectedRegret (ucbScheme (K := K) (T := T) αSq) ν 0 ≤
      8 * Real.sqrt (αSq * K * T * Real.log T) + 6 * K * B := by
  have hα_pos : 0 < αSq := lt_of_lt_of_le zero_lt_one hα
  let c : ℝ≥0 := NNReal.mk αSq hα_pos.le
  let ν' : SubgaussianBanditInstance K c B := {
    armDist := ν.armDist
    arm_valid := fun k ↦ {
      isProb := (ν.arm_valid k).isProb
      subgaussian_centered := by
        have h1 := (ν.arm_valid k).subgaussian_centered
        refine ⟨h1.integrable_exp_mul, fun lam ↦ ?_⟩
        refine (h1.mgf_le lam).trans (Real.exp_le_exp.mpr ?_)
        simp only [c, NNReal.coe_mk, NNReal.coe_one]
        nlinarith [sq_nonneg lam]
      second_moment_le := (ν.arm_valid k).second_moment_le
    }
  }
  exact ucb_regret_bound hB (by simpa [c] using hα_pos) ν'

/-- Non-vacuity witness for Lemma 2.2 (`ucb_regret_bound`): a concrete non-`1`-sub-Gaussian
bandit instance (`K = 2`, variance factor `c = 4`, second-moment bound `B = 3`, horizon `T = 10`)
with distinct Gaussian arms `gaussianReal 0 4` and `gaussianReal 1 4` satisfies the hypotheses and
regret bound of `ucb_regret_bound`. -/
theorem ucb_regret_bound_nonvacuous :
    ∃ ν : SubgaussianBanditInstance 2 4 3,
      ν.mean 0 < ν.mean 1 ∧
      expectedRegret (ucbScheme (K := 2) (T := 10) ((4 : ℝ≥0) : ℝ)) ν 0 ≤
        8 * Real.sqrt (((4 : ℝ≥0) : ℝ) * (2 : ℕ) * (10 : ℕ) * Real.log (10 : ℕ)) +
          6 * (2 : ℕ) * 3 := by
  let ν : SubgaussianBanditInstance 2 4 3 := {
    armDist := ![gaussianReal 0 4, gaussianReal 1 4]
    arm_valid := fun k ↦ by
      fin_cases k
      · exact IsSubgaussianArmDist.of_gaussianReal (by norm_num)
      · exact IsSubgaussianArmDist.of_gaussianReal (by norm_num)
  }
  have hmean0 : ν.mean 0 = 0 := by
    rw [SubgaussianBanditInstance.mean_def, armMean_def]
    simp [ν, integral_id_gaussianReal]
  have hmean1 : ν.mean 1 = 1 := by
    rw [SubgaussianBanditInstance.mean_def, armMean_def]
    simp [ν, integral_id_gaussianReal]
  exact ⟨ν, by linarith, ucb_regret_bound (by norm_num) (by norm_num) ν⟩

end UCBRegretBounds

end Papers.arxiv_2304_12680
