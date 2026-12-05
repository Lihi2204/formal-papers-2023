module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang, Wang Chi Cheung, "Online
   Stochastic Allocation of Reusable Resources", arXiv:2308.00281,
   https://arxiv.org/abs/2308.00281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00281.AdaptiveStep

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Adaptive Carryover MGF, Initial Resource Potential & Capacity Guard

Provides stage-sum utilities, initial resource potential bounds, the cross-stage carryover MGF tail
bound for the capacity-guarded adaptive policy `adaptiveSafePolicy`, and the split overflow guard
agreement lemma used in Lemma 3.5 of Zhang and Cheung (`arXiv:2308.00281`).

## Main declarations

- `stageCarryYhat`, `measurable_stageCarryYhat`, `adaptive_carryover_prob_le`: cumulative resource
  load carried into step `(r, t₀)` from preceding stages `τ < t^{(r)}` and its exponential MGF
  upper-tail bound under `adaptiveSafePolicy`.
- `adaptive_resPotential_zero_sum_le`: deterministic upper bound on the `s = 0` resource potential
  sum at slack `δ + 1 + θ γ`.
- `adaptiveSafePolicy_eq_of_split_overflow`: shows `adaptiveSafeActions` matches the unconstrained
  adaptive action `adaptiveActionAt` throughout `Fin M.T` whenever carryover load is at most
  `θ c_i` and within-stage occupation during active steps is at most `(1 - θ) c_i - aMax`.
- `stage_sum_reward_le_total`: relates summed stage rewards `stageZ` to total `(IP-C)` reward.

## Source correspondence

- `ieee_revision.tex`:
  - Section 3 & Appendix C (`\label{olem:3.5}`, lines 335–342 & 796–834):
    `adaptive_resPotential_zero_sum_le`, `adaptive_carryover_prob_le`,
    `adaptiveSafePolicy_eq_of_split_overflow`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section AdaptiveCarryover

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-! ### Stage Partition, Mean-Duration & Potential Sum Utilities -/

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

lemma geom_sqrt_two_sum_le (l : ℕ) :
    ∑ r ∈ Finset.range l, Real.sqrt 2 ^ r ≤ 4 * Real.sqrt 2 ^ l := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgeom : (∑ r ∈ Finset.range l, Real.sqrt 2 ^ r) * (Real.sqrt 2 - 1) =
      Real.sqrt 2 ^ l - 1 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hsub_ge : 1 / 4 ≤ Real.sqrt 2 - 1 := by
    have h1 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith only [h1]
  have hnn : 0 ≤ ∑ r ∈ Finset.range l, Real.sqrt 2 ^ r :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hsq2_pos.le _
  calc ∑ r ∈ Finset.range l, Real.sqrt 2 ^ r
      = 4 * ((∑ r ∈ Finset.range l, Real.sqrt 2 ^ r) * (1 / 4)) := by ring
    _ ≤ 4 * ((∑ r ∈ Finset.range l, Real.sqrt 2 ^ r) * (Real.sqrt 2 - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_ge hnn) (by norm_num)
    _ = 4 * (Real.sqrt 2 ^ l - 1) := by rw [hgeom]
    _ ≤ 4 * Real.sqrt 2 ^ l := by linarith

lemma sqrt_two_pow_eq (r : ℕ) : Real.sqrt (2 ^ r : ℝ) = Real.sqrt 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : (2 ^ (r + 1) : ℝ) = (2 ^ r : ℝ) * 2 := by rw [pow_succ]
    rw [hpow, Real.sqrt_mul (by positivity), ih, pow_succ]

lemma stageLen_sum_eq {T : ℕ} (S : StageSchedule T) :
    ∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) = (T : ℝ) * (1 - S.eps) := by
  have hgeom : (∑ r ∈ Finset.range S.l, (2 ^ r : ℝ)) = (2 ^ S.l : ℝ) - 1 := by
    induction S.l with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  calc ∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ)
      = ∑ r ∈ Finset.range S.l, S.eps * (T : ℝ) * (2 ^ r : ℝ) :=
        Finset.sum_congr rfl fun r _ ↦ S.stageLen_eq_eps_mul r
    _ = S.eps * (T : ℝ) * ∑ r ∈ Finset.range S.l, (2 ^ r : ℝ) := by
        rw [Finset.mul_sum]
    _ = (T : ℝ) * (S.eps * (2 ^ S.l : ℝ) - S.eps) := by rw [hgeom]; ring
    _ = (T : ℝ) * (1 - S.eps) := by rw [S.eps_mul_pow]

lemma stageTime_injective {T : ℕ} (S : StageSchedule T)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < S.l) (hr₂ : r₂ < S.l)
    (τ₁ : Fin (S.stageLen r₁)) (τ₂ : Fin (S.stageLen r₂))
    (heq : S.stageTime hr₁ τ₁ = S.stageTime hr₂ τ₂) :
    r₁ = r₂ ∧ τ₁.val = τ₂.val := by
  have hval : S.stageLen r₁ + τ₁.val = S.stageLen r₂ + τ₂.val := by
    simpa [StageSchedule.stageTime_val] using congrArg Fin.val heq
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hp : S.stageLen r₁ * 2 ≤ S.stageLen r₂ := by
        simp only [StageSchedule.stageLen_def]
        have : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ] at this
        nlinarith [S.htBase]
      omega
    · have hp : S.stageLen r₂ * 2 ≤ S.stageLen r₁ := by
        simp only [StageSchedule.stageLen_def]
        have : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ] at this
        nlinarith [S.htBase]
      omega
  subst hr_eq
  exact ⟨rfl, by omega⟩

lemma mean_duration_le_T_of_tailBound
    {M : ReusableResourceModel Ir Ic J K} (S : StageSchedule M.T)
    {δ : ℝ} {dBar : ℕ} (htail : HasTailBound M δ dBar) (hdBar_le : dBar ≤ S.tBase)
    (i : Ic) : M.d i ≤ (M.T : ℝ) := by
  rw [hasTailBound_def] at htail
  rw [M.hd_eq i]
  have hsplit : ∑ s ∈ Finset.Icc 1 M.dMax, M.tailProb i s =
      (∑ s ∈ (Finset.Icc 1 M.dMax).filter (· ≤ dBar), M.tailProb i s) +
      (∑ s ∈ (Finset.Icc 1 M.dMax).filter (fun s ↦ ¬ s ≤ dBar), M.tailProb i s) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hhead : ∑ s ∈ (Finset.Icc 1 M.dMax).filter (· ≤ dBar), M.tailProb i s ≤ (dBar : ℝ) := by
    calc _ ≤ ∑ _s ∈ (Finset.Icc 1 M.dMax).filter (· ≤ dBar), (1 : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ M.htail_le_one i s
      _ = (((Finset.Icc 1 M.dMax).filter (· ≤ dBar)).card : ℝ) := by simp
      _ ≤ (dBar : ℝ) := by
          have hsub : (Finset.Icc 1 M.dMax).filter (· ≤ dBar) ⊆ Finset.Icc 1 dBar := by
            intro s hs
            rw [Finset.mem_filter, Finset.mem_Icc] at hs
            exact Finset.mem_Icc.mpr ⟨hs.1.1, hs.2⟩
          have hcard : ((Finset.Icc 1 M.dMax).filter (· ≤ dBar)).card ≤ dBar :=
            (Finset.card_le_card hsub).trans_eq (by simp)
          exact_mod_cast hcard
  have hrest : ∑ s ∈ (Finset.Icc 1 M.dMax).filter (fun s ↦ ¬ s ≤ dBar), M.tailProb i s ≤ δ := by
    have hsub : (Finset.Icc 1 M.dMax).filter (fun s ↦ ¬ s ≤ dBar) ⊆
        Finset.Icc (dBar + 1) M.dMax := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      exact Finset.mem_Icc.mpr ⟨by omega, hs.1.2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ M.htail_nonneg i _).trans
      (htail.2.2.2 i)
  have hT_ge : (S.tBase : ℝ) + 1 ≤ (M.T : ℝ) := by
    have h2 : 2 ≤ 2 ^ S.l := by
      have : 2 ^ 1 ≤ 2 ^ S.l := Nat.pow_le_pow_right (by omega) S.hl
      simpa using this
    have hT_nat : S.tBase + 1 ≤ M.T := by
      have := S.htBase
      have := S.hT_eq
      have : S.tBase * 2 ≤ S.tBase * 2 ^ S.l := Nat.mul_le_mul_left _ h2
      omega
    exact_mod_cast hT_nat
  have hdBar_real : (dBar : ℝ) ≤ (S.tBase : ℝ) := by exact_mod_cast hdBar_le
  linarith [htail.2.1]

lemma stage_rew_ineq {len dBar : ℝ} (hlen : dBar ≤ len)
    {lamStar wMax eps rad ex ez : ℝ}
    (hlam0 : 0 ≤ lamStar) (hlam_le : lamStar ≤ wMax) (heps0 : 0 < eps)
    (hex0 : 0 ≤ ex) (hex_bd : ex ≤ (1 / 4 : ℝ) * rad)
    (hez0 : 0 ≤ ez) (hez_bd : ez ≤ (1 / 2 : ℝ) * rad) (hez_half : ez ≤ 1 / 2)
    (hdBar0 : 0 ≤ dBar) :
    len * lamStar * (1 - (5 / 4 : ℝ) * rad - eps) - dBar * wMax ≤
      (len - dBar) * (lamStar * (1 - 3 * ex)) * (1 - ez) / (1 + eps) := by
  have h1eps : 0 < 1 + eps := by linarith only [heps0]
  have hlen0 : 0 ≤ len := hdBar0.trans hlen
  have hprod_ge : 1 - (5 / 4 : ℝ) * rad - eps ≤ (1 - 3 * ex) * (1 - ez) / (1 + eps) := by
    have h1a : 1 - 3 * ex - ez ≤ (1 - 3 * ex) * (1 - ez) := by nlinarith only [hex0, hez0]
    have h1b : 3 * ex + ez ≤ (5 / 4 : ℝ) * rad := by linarith only [hex_bd, hez_bd]
    have h1 : 1 - (5 / 4 : ℝ) * rad ≤ (1 - 3 * ex) * (1 - ez) := by linarith only [h1a, h1b]
    have h2 : (1 - 3 * ex) * (1 - ez) ≤ 1 := by nlinarith only [hex0, hez0, hez_half]
    rw [le_div_iff₀ h1eps]
    nlinarith only [heps0, h1, h2]
  have hdBar_term : lamStar * ((1 - 3 * ex) * (1 - ez) / (1 + eps)) ≤ wMax := by
    have h12 : (1 - 3 * ex) * (1 - ez) ≤ 1 + eps := by
      nlinarith only [hex0, hez0, hez_half, heps0]
    have hfac_le : (1 - 3 * ex) * (1 - ez) / (1 + eps) ≤ 1 := (div_le_one h1eps).mpr h12
    calc lamStar * ((1 - 3 * ex) * (1 - ez) / (1 + eps))
        ≤ lamStar * 1 := mul_le_mul_of_nonneg_left hfac_le hlam0
      _ ≤ wMax := by linarith only [hlam_le]
  have hmain_term : len * lamStar * (1 - (5 / 4 : ℝ) * rad - eps) ≤
      len * lamStar * ((1 - 3 * ex) * (1 - ez) / (1 + eps)) :=
    mul_le_mul_of_nonneg_left hprod_ge (mul_nonneg hlen0 hlam0)
  have hdBar_mul : dBar * (lamStar * ((1 - 3 * ex) * (1 - ez) / (1 + eps))) ≤ dBar * wMax :=
    mul_le_mul_of_nonneg_left hdBar_term hdBar0
  have hsplit : (len - dBar) * (lamStar * (1 - 3 * ex)) * (1 - ez) / (1 + eps) =
      len * lamStar * ((1 - 3 * ex) * (1 - ez) / (1 + eps)) -
      dBar * (lamStar * ((1 - 3 * ex) * (1 - ez) / (1 + eps))) := by ring
  linarith only [hmain_term, hdBar_mul, hsplit]

lemma stage_sum_reward_le_total [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ) (ω : Ω)
    (hsafe : ∀ t : Fin M.T,
      adaptiveSafeActions inst S δ γ η dBar ω t = adaptiveActionAt inst S δ γ η dBar t ω)
    (i : Ir) :
    (∑ r ∈ Finset.range S.l,
      if hr : r < S.l then
        ∑ τ : Fin (S.stageLen r),
          stageZ inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω
      else 0) ≤
    ∑ t : Fin M.T, ∑ k : K,
      inst.reward t i (inst.arrival t ω) k ω *
        (adaptiveSafePolicy inst pIndep S δ γ η dBar).X t ω k := by
  let πA := adaptiveSafePolicy inst pIndep S δ γ η dBar
  have hterm_eq : ∀ (r : ℕ) (hr : r < S.l) (τ : Fin (S.stageLen r)),
      stageZ inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω =
      ∑ k : K, inst.reward (S.stageTime hr τ) i (inst.arrival (S.stageTime hr τ) ω) k ω *
        πA.X (S.stageTime hr τ) ω k := by
    intro r hr τ
    rw [stageZ_def]
    symm
    rw [Finset.sum_eq_single (adaptiveStageActions inst S δ γ η dBar hr ω τ)]
    · have hx1 : πA.X (S.stageTime hr τ) ω
          (adaptiveStageActions inst S δ γ η dBar hr ω τ) = 1 := by
        dsimp only [πA]
        rw [adaptiveSafePolicy_X_eq, hsafe (S.stageTime hr τ), adaptiveActionAt_stageTime]
        simp
      rw [hx1, mul_one]
    · intro k _ hk
      have hx0 : πA.X (S.stageTime hr τ) ω k = 0 := by
        dsimp only [πA]
        rw [adaptiveSafePolicy_X_eq, hsafe (S.stageTime hr τ), adaptiveActionAt_stageTime,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hk)]
      rw [hx0, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let stageTimes : Finset (Fin M.T) :=
    (Finset.range S.l).biUnion fun r ↦
      if hr : r < S.l then
        (Finset.univ : Finset (Fin (S.stageLen r))).image (S.stageTime hr)
      else ∅
  have hdisj : (Finset.range S.l : Set ℕ).PairwiseDisjoint fun r ↦
      if hr : r < S.l then
        (Finset.univ : Finset (Fin (S.stageLen r))).image (S.stageTime hr)
      else ∅ := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    by_cases hr₁ : r₁ < S.l
    · simp only [hr₁, ↓reduceDIte, Finset.mem_image] at ht₁
      rcases ht₁ with ⟨τ₁, _, rfl⟩
      by_cases hr₂ : r₂ < S.l
      · simp only [hr₂, ↓reduceDIte, Finset.mem_image] at ht₂
        rcases ht₂ with ⟨τ₂, _, heq⟩
        exact hne (stageTime_injective S hr₁ hr₂ τ₁ τ₂ heq.symm).1
      · simp only [hr₂, ↓reduceDIte, Finset.notMem_empty] at ht₂
    · simp only [hr₁, ↓reduceDIte, Finset.notMem_empty] at ht₁
  have hsum_stageTimes :
      (∑ r ∈ Finset.range S.l,
        if hr : r < S.l then
          ∑ τ : Fin (S.stageLen r),
            stageZ inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω
        else 0) =
      ∑ t ∈ stageTimes, ∑ k : K,
        inst.reward t i (inst.arrival t ω) k ω * πA.X t ω k := by
    dsimp only [stageTimes]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r < S.l
    · simp only [hr, ↓reduceDIte]
      rw [Finset.sum_image (fun τ₁ _ τ₂ _ heq ↦
        Fin.ext (stageTime_injective S hr hr τ₁ τ₂ heq).2)]
      refine Finset.sum_congr rfl fun τ _ ↦ hterm_eq r hr τ
    · simp only [hr, ↓reduceDIte, Finset.sum_empty]
  rw [hsum_stageTimes]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦ ?_
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (inst.reward_bounds t i _ k ω).1 (policy_X_nonneg πA t ω k)

/-! ### Initial Resource Potential, Carryover MGF, and Split Capacity Guard -/

lemma adaptiveSafePolicy_kNull_on_buffer [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ) (t : Fin M.T)
    (hbuf : ∀ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
      S.stageTime hr' s' = t → S.stageLen r' ≤ s'.val + dBar)
    (ω : Ω) :
    (adaptiveSafePolicy inst pIndep S δ γ η dBar).X t ω M.kNull = 1 := by
  rw [adaptiveSafePolicy_X_eq, adaptiveSafeActions_unfold]
  have hact_null : adaptiveActionAt inst S δ γ η dBar t ω = M.kNull := by
    by_cases hex : ∃ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')), S.stageTime hr' s' = t
    · obtain ⟨r', hr', s', hs'⟩ := hex
      rw [← hs', adaptiveActionAt_stageTime, adaptiveStageActions_unfold]
      have hbuf' : ¬ s'.val + dBar < S.stageLen r' := by
        have := hbuf r' hr' s' hs'
        omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hbuf'
    · exact adaptiveActionAt_eq_kNull inst S δ γ η dBar t ω hex
  rw [hact_null, ite_id]
  simp

/-- Initial resource potential sum bound at `s = 0` under slack `δ + 1 + θ γ`. -/
lemma adaptive_resPotential_zero_sum_le [Nonempty Ir] [Nonempty Ic]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {γ : ℝ} (δ : ℝ)
    (hγ_scale : 1280 *
        Real.log (8 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 ≤ γ)
    {r : ℕ} (hr : r < S.l) (actHist : Fin (S.stageLen r) → K) (ω : Ω) :
    let θ := S.eps / (10 * (1 + S.eps))
    ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
      resPotentialTerm inst S (δ + 1 + θ * γ) γ hr actHist 0 i t₀ ω ≤
    ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) := by
  intro θ
  let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
  let L := Real.log (8 * NI * (M.T : ℝ) / S.eps)
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hT_pos : (0 : ℝ) < (M.T : ℝ) := by exact_mod_cast M.hT
  have hNI_ge : (2 : ℝ) ≤ NI := by
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic := Nat.add_le_add Fintype.card_pos Fintype.card_pos
    dsimp only [NI]
    exact_mod_cast this
  have hNI_pos : 0 < NI := by linarith
  have hL_pos : 0 < L := by
    refine Real.log_pos ((one_lt_div S.eps_pos).mpr ?_)
    have hT1 : (1 : ℝ) ≤ (M.T : ℝ) := by exact_mod_cast M.hT
    nlinarith [S.eps_le_half]
  have hγ_pos : 0 < γ := by
    have h1 : 0 < 1280 * L / S.eps ^ 2 :=
      div_pos (mul_pos (by norm_num) hL_pos) (sq_pos_of_pos S.eps_pos)
    linarith
  have h1280L : 1280 * L ≤ S.eps ^ 2 * γ := by
    have hmul := mul_le_mul_of_nonneg_right hγ_scale (sq_nonneg S.eps)
    have hcancel : (1280 * L / S.eps ^ 2) * S.eps ^ 2 = 1280 * L := by
      field_simp [S.eps_pos.ne']
    linarith
  have hterm_le : ∀ (t₀ : Fin (S.stageLen r)) (i : Ic),
      resPotentialTerm inst S (δ + 1 + θ * γ) γ hr actHist 0 i t₀ ω ≤
        (1 + S.eps) ^ (δ + 1) * (S.eps / (8 * NI * (M.T : ℝ))) := by
    intro t₀ i
    rw [resPotentialTerm_def]
    have hemp : Finset.univ.filter
        (fun τ : Fin (S.stageLen r) ↦ τ.val < 0 ∧ τ.val ≤ t₀.val) = ∅ := by
      ext τ; simp
    simp only [hemp, Finset.sum_empty, mul_zero, Real.rpow_zero, mul_one]
    have hdi : 0 < M.d i := M.hd_pos i
    have hprod_le :
        (∏ τ ∈ Finset.Ico 0 (t₀.val + 1),
          (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))) ≤
        Real.exp (S.eps * γ / (1 + S.eps)) := by
      calc _ ≤ ∏ τ ∈ Finset.Ico 0 (t₀.val + 1),
            Real.exp (S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps)))) := by
            refine finset_prod_le_prod_of_nonneg _ _ _ (fun τ _ ↦ ?_) (fun τ _ ↦ ?_)
            · have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) :=
                mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ_pos.le (M.htail_nonneg i _))
                  (mul_nonneg hdi.le h1eps.le))
              linarith
            · linarith [Real.add_one_le_exp
                (S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))]
        _ = Real.exp (∑ τ ∈ Finset.Ico 0 (t₀.val + 1),
              S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps)))) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (S.eps * γ / (1 + S.eps)) := by
            rw [Real.exp_le_exp]
            have hsum_eq : ∑ τ ∈ Finset.Ico 0 (t₀.val + 1),
                S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) =
                (S.eps * γ / (M.d i * (1 + S.eps))) *
                  ∑ τ ∈ Finset.Ico 0 (t₀.val + 1), M.tailProb i (t₀.val - τ + 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hsum_eq]
            have htail_sum : ∑ τ ∈ Finset.Ico 0 (t₀.val + 1), M.tailProb i (t₀.val - τ + 1) ≤
                M.d i := by
              rw [M.hd_eq i]
              let f : ℕ → ℕ := fun τ ↦ t₀.val - τ + 1
              have hinj : Set.InjOn f (Finset.Ico 0 (t₀.val + 1)) := fun a ha b hb hab ↦ by
                simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
                dsimp only [f] at hab; omega
              rw [← Finset.sum_image hinj,
                ← Finset.sum_filter_add_sum_filter_not _ (· ≤ M.dMax)]
              have hz : ∑ u ∈ ((Finset.Ico 0 (t₀.val + 1)).image f).filter (fun u ↦ ¬ u ≤ M.dMax),
                  M.tailProb i u = 0 :=
                Finset.sum_eq_zero fun u hu ↦
                  M.htail_zero i u (Nat.lt_of_not_le (Finset.mem_filter.mp hu).2)
              rw [hz, add_zero]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ ↦ M.htail_nonneg i u
              intro u hu
              rw [Finset.mem_filter, Finset.mem_image] at hu
              rcases hu with ⟨⟨τ, hτ, rfl⟩, hle_d⟩
              rw [Finset.mem_Ico] at hτ
              exact Finset.mem_Icc.mpr ⟨by dsimp only [f]; omega, hle_d⟩
            calc (S.eps * γ / (M.d i * (1 + S.eps))) *
                  ∑ τ ∈ Finset.Ico 0 (t₀.val + 1), M.tailProb i (t₀.val - τ + 1)
                ≤ (S.eps * γ / (M.d i * (1 + S.eps))) * M.d i :=
                  mul_le_mul_of_nonneg_left htail_sum
                    (div_nonneg (mul_nonneg S.eps_pos.le hγ_pos.le) (mul_nonneg hdi.le h1eps.le))
              _ = S.eps * γ / (1 + S.eps) := by field_simp [hdi.ne']
    have hrpow_split : (1 + S.eps) ^ (δ + 1 + θ * γ - γ) =
        (1 + S.eps) ^ (δ + 1) * Real.exp ((θ * γ - γ) * Real.log (1 + S.eps)) := by
      have hexp : δ + 1 + θ * γ - γ = (δ + 1) + (θ * γ - γ) := by ring
      rw [hexp, Real.rpow_add h1eps, Real.rpow_def_of_pos h1eps, Real.rpow_def_of_pos h1eps]
      ring_nf
    have hexp_bound : Real.exp ((θ * γ - γ) * Real.log (1 + S.eps)) *
        Real.exp (S.eps * γ / (1 + S.eps)) ≤ S.eps / (8 * NI * (M.T : ℝ)) := by
      rw [← Real.exp_add]
      have hlog_lb := eps_div_add_sq_le_log_one_add S.eps_pos.le S.eps_le_half
      have hlog_ub : Real.log (1 + S.eps) ≤ S.eps := by
        linarith [Real.log_le_sub_one_of_pos h1eps]
      have hθ_nn : 0 ≤ θ := div_nonneg S.eps_pos.le (mul_nonneg (by norm_num) h1eps.le)
      have hθ_ub : θ * Real.log (1 + S.eps) ≤ S.eps ^ 2 / (10 * (1 + S.eps)) := by
        calc θ * Real.log (1 + S.eps) ≤ θ * S.eps :=
              mul_le_mul_of_nonneg_left hlog_ub hθ_nn
          _ = S.eps ^ 2 / (10 * (1 + S.eps)) := by dsimp only [θ]; ring
      have hgap : S.eps ^ 2 / (10 * (1 + S.eps)) ≤
          Real.log (1 + S.eps) - S.eps / (1 + S.eps) - θ * Real.log (1 + S.eps) := by
        have hhalf : S.eps ^ 2 / (5 * (1 + S.eps)) - S.eps ^ 2 / (10 * (1 + S.eps)) =
            S.eps ^ 2 / (10 * (1 + S.eps)) := by
          field_simp [h1eps.ne']; ring
        linarith
      have hL_le : L ≤ γ * (S.eps ^ 2 / (10 * (1 + S.eps))) := by
        have h10 : 10 * (1 + S.eps) ≤ 15 := by linarith [S.eps_le_half]
        have hdiv : S.eps ^ 2 / 15 ≤ S.eps ^ 2 / (10 * (1 + S.eps)) :=
          div_le_div_of_nonneg_left (sq_nonneg S.eps) (mul_pos (by norm_num) h1eps) h10
        calc L ≤ (1280 / 15 : ℝ) * L := by linarith [hL_pos]
          _ = (1280 * L) / 15 := by ring
          _ ≤ (S.eps ^ 2 * γ) / 15 := div_le_div_of_nonneg_right h1280L (by norm_num)
          _ = γ * (S.eps ^ 2 / 15) := by ring
          _ ≤ γ * (S.eps ^ 2 / (10 * (1 + S.eps))) := mul_le_mul_of_nonneg_left hdiv hγ_pos.le
      have hexp_le : (θ * γ - γ) * Real.log (1 + S.eps) + S.eps * γ / (1 + S.eps) ≤ -L := by
        have halg : (θ * γ - γ) * Real.log (1 + S.eps) + S.eps * γ / (1 + S.eps) =
            -(γ * (Real.log (1 + S.eps) - S.eps / (1 + S.eps) - θ * Real.log (1 + S.eps))) := by
          ring
        rw [halg]
        have hmul := mul_le_mul_of_nonneg_left hgap hγ_pos.le
        linarith
      have harg_pos : 0 < 8 * NI * (M.T : ℝ) / S.eps :=
        div_pos (mul_pos (mul_pos (by norm_num) hNI_pos) hT_pos) S.eps_pos
      calc Real.exp ((θ * γ - γ) * Real.log (1 + S.eps) + S.eps * γ / (1 + S.eps))
          ≤ Real.exp (-L) := Real.exp_le_exp.mpr hexp_le
        _ = S.eps / (8 * NI * (M.T : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
    calc (1 + S.eps) ^ (δ + 1 + θ * γ - γ) *
          ∏ τ ∈ Finset.Ico 0 (t₀.val + 1),
            (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))
        ≤ (1 + S.eps) ^ (δ + 1 + θ * γ - γ) * Real.exp (S.eps * γ / (1 + S.eps)) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg h1eps.le _)
      _ = (1 + S.eps) ^ (δ + 1) *
            (Real.exp ((θ * γ - γ) * Real.log (1 + S.eps)) *
              Real.exp (S.eps * γ / (1 + S.eps))) := by
          rw [hrpow_split]; ring
      _ ≤ (1 + S.eps) ^ (δ + 1) * (S.eps / (8 * NI * (M.T : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_bound (Real.rpow_nonneg h1eps.le _)
  have hfrac_nn : 0 ≤ S.eps / (8 * NI * (M.T : ℝ)) :=
    div_nonneg S.eps_pos.le (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hT_pos.le)
  calc ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        resPotentialTerm inst S (δ + 1 + θ * γ) γ hr actHist 0 i t₀ ω
      ≤ ∑ _t₀ : Fin (S.stageLen r), ∑ _i : Ic,
          (1 + S.eps) ^ (δ + 1) * (S.eps / (8 * NI * (M.T : ℝ))) :=
        Finset.sum_le_sum fun t₀ _ ↦ Finset.sum_le_sum fun i _ ↦ hterm_le t₀ i
    _ = (S.stageLen r : ℝ) * (Fintype.card Ic : ℝ) * (1 + S.eps) ^ (δ + 1) *
          (S.eps / (8 * NI * (M.T : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (S.stageLen r : ℝ) * NI * (1 + S.eps) ^ (δ + 1) *
          (S.eps / (8 * NI * (M.T : ℝ))) := by
        have hcard_le : (Fintype.card Ic : ℝ) ≤ NI := by
          dsimp only [NI]
          exact_mod_cast Nat.le_add_left (Fintype.card Ic) (Fintype.card Ir)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _))
          (Real.rpow_nonneg h1eps.le _)) hfrac_nn
    _ = ((S.stageLen r : ℝ) / (8 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ (δ + 1) := by
        field_simp [hNI_pos.ne', hT_pos.ne']

/-- Cross-stage carryover load on resource `i` at time step `t₀` of stage `r` under the
capacity-guarded adaptive policy `adaptiveSafePolicy`. -/
noncomputable def stageCarryYhat [Nonempty Ic] [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ' γ η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (t₀ : Fin (S.stageLen r)) (i : Ic) (ω : Ω) : ℝ :=
  ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r), ∑ k : K,
    (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
      inst.usage τ i (inst.arrival τ ω) k ω *
      (adaptiveSafePolicy inst pIndep S δ' γ η dBar).X τ ω k

theorem stageCarryYhat_def [Nonempty Ic] [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ' γ η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (t₀ : Fin (S.stageLen r)) (i : Ic) (ω : Ω) :
    stageCarryYhat inst pIndep S δ' γ η dBar hr t₀ i ω =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r), ∑ k : K,
        (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
          inst.usage τ i (inst.arrival τ ω) k ω *
          (adaptiveSafePolicy inst pIndep S δ' γ η dBar).X τ ω k := by rfl

lemma measurable_stageCarryYhat [Nonempty Ic] [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ' γ η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (t₀ : Fin (S.stageLen r)) (i : Ic) :
    Measurable (stageCarryYhat inst pIndep S δ' γ η dBar hr t₀ i) := by
  let πA := adaptiveSafePolicy inst pIndep S δ' γ η dBar
  refine Finset.measurable_sum _ fun τ _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hdur : Measurable (fun ω ↦
      if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas τ i))
      measurable_const measurable_const
  have husage : Measurable (fun ω ↦ inst.usage τ i (inst.arrival τ ω) k ω) := by
    have heq : (fun ω ↦ inst.usage τ i (inst.arrival τ ω) k ω) =
        fun ω ↦ ∑ j : J, if inst.arrival τ ω = j then inst.usage τ i j k ω else 0 := by
      ext ω
      rw [Finset.sum_eq_single (inst.arrival τ ω)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite ((inst.arrival_meas τ) (measurableSet_singleton j))
        (inst.usage_meas τ i j k) measurable_const
  exact (hdur.mul husage).mul (πA.X_meas τ k)

/-- Exponential Markov tail bound on cross-stage carryover load via `carryover_mgf_le_exp`. -/
lemma adaptive_carryover_prob_le [Nonempty Ir] [Nonempty Ic] [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ : ℝ} {dBar : ℕ} (htail : HasTailBound M δ dBar)
    (hγ_scale : 1280 *
        Real.log (8 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 ≤ gammaParam M)
    (δ' η : ℝ) {r : ℕ} (hr : r < S.l) (t₀ : Fin (S.stageLen r)) (i : Ic) :
    let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
    let θ := S.eps / (10 * (1 + S.eps))
    P.real {ω | θ * M.c i < stageCarryYhat inst pIndep S δ' (gammaParam M) η dBar hr t₀ i ω} ≤
      S.eps / (4 * NI * (M.T : ℝ)) := by
  intro NI θ
  have _ : IsProbabilityMeasure P := inst.hP
  rw [hasTailBound_def] at htail
  let γ := gammaParam M
  let πA := adaptiveSafePolicy inst pIndep S δ' γ η dBar
  let L := Real.log (8 * NI * (M.T : ℝ) / S.eps)
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hT_pos : (0 : ℝ) < (M.T : ℝ) := by exact_mod_cast M.hT
  have hNI_ge : (2 : ℝ) ≤ NI := by
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic := Nat.add_le_add Fintype.card_pos Fintype.card_pos
    dsimp only [NI]
    exact_mod_cast this
  have hNI_pos : 0 < NI := by linarith
  have hL_pos : 0 < L := by
    refine Real.log_pos ((one_lt_div S.eps_pos).mpr ?_)
    have hT1 : (1 : ℝ) ≤ (M.T : ℝ) := by exact_mod_cast M.hT
    nlinarith [S.eps_le_half]
  have hγ_pos : 0 < γ := by
    have h1 : 0 < 1280 * L / S.eps ^ 2 :=
      div_pos (mul_pos (by norm_num) hL_pos) (sq_pos_of_pos S.eps_pos)
    dsimp only [γ]; linarith
  have hγ_cap : ∀ i' : Ic, γ ≤ M.c i' / M.aMax := gammaParam_le_div_aMax M
  have h1280L : 1280 * L ≤ S.eps ^ 2 * γ := by
    have hmul := mul_le_mul_of_nonneg_right hγ_scale (sq_nonneg S.eps)
    have hcancel : (1280 * L / S.eps ^ 2) * S.eps ^ 2 = 1280 * L := by
      field_simp [S.eps_pos.ne']
    dsimp only [γ]
    linarith
  let Yhat := stageCarryYhat inst pIndep S δ' γ η dBar hr t₀ i
  let f : Ω → ℝ := fun ω ↦ (1 + S.eps) ^ ((γ / M.c i) * Yhat ω)
  have hf_int : Integrable f P := by
    refine Integrable.of_mem_Icc 0
      ((1 + S.eps) ^ ((γ / M.c i) * ((M.T : ℝ) * M.aMax))) ?_
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_const.pow (measurable_const.mul
        (measurable_stageCarryYhat inst pIndep S δ' γ η dBar hr t₀ i))).aemeasurable
    · refine ⟨Real.rpow_nonneg h1eps.le _,
        Real.rpow_le_rpow_of_exponent_le (by linarith [S.eps_pos]) ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hγ_pos.le (M.hc_pos i).le)
      calc Yhat ω ≤ ∑ _τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r), M.aMax := by
            refine Finset.sum_le_sum fun τ _ ↦ ?_
            calc ∑ k : K, (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω
                    then (1 : ℝ) else 0) * inst.usage τ i (inst.arrival τ ω) k ω * πA.X τ ω k
                ≤ ∑ k : K, M.aMax * πA.X τ ω k := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  have h1 : (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω
                      then (1 : ℝ) else 0) * inst.usage τ i (inst.arrival τ ω) k ω ≤ M.aMax := by
                    split_ifs
                    · simpa using (inst.usage_bounds τ i _ k ω).2
                    · simpa using M.haMax.le
                  exact mul_le_mul_of_nonneg_right h1 (policy_X_nonneg πA τ ω k)
              _ = M.aMax * ∑ k : K, πA.X τ ω k := by rw [← Finset.mul_sum]
              _ = M.aMax := by rw [πA.X_sum_one, mul_one]
        _ ≤ (M.T : ℝ) * M.aMax := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ M.haMax.le
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
  have hsub : {ω | θ * M.c i < Yhat ω} ⊆ {ω | (1 + S.eps) ^ (θ * γ) ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [S.eps_pos]) ?_
    have hci : 0 < M.c i := M.hc_pos i
    calc θ * γ = (γ / M.c i) * (θ * M.c i) := by field_simp [hci.ne']
      _ ≤ (γ / M.c i) * Yhat ω :=
          mul_le_mul_of_nonneg_left hω.le (div_nonneg hγ_pos.le hci.le)
  have hmarkov : P.real {ω | θ * M.c i < Yhat ω} ≤
      (1 + S.eps) ^ (-(θ * γ)) * ∫ ω, f ω ∂P := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg h1eps.le _) hf_int
      ((1 + S.eps) ^ (θ * γ))
    have hpos : 0 < (1 + S.eps) ^ (θ * γ) := Real.rpow_pos_of_pos h1eps _
    rw [Real.rpow_neg h1eps.le, inv_mul_eq_div, le_div_iff₀' hpos]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le).trans hm
  have hX_meas : ∀ (t : Fin M.T) (k : K),
      Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T t)]
        (fun ω ↦ πA.X t ω k) := fun t k ↦ by
    have heq : (fun ω ↦ πA.X t ω k) =
        fun ω ↦ if adaptiveSafeActions inst S δ' γ η dBar ω t = k then (1 : ℝ) else 0 :=
      funext fun ω ↦ adaptiveSafePolicy_X_eq inst pIndep S δ' γ η dBar t ω k
    rw [heq]
    exact (measurable_adaptiveSafeActions_causal inst pIndep S δ' γ η dBar t k).mono
      (causal_sup_pastCoin_le_histBlockSigma inst pIndep.coin t) le_rfl
  have hmgf := carryover_mgf_le_exp inst pIndep S hγ_pos.le hγ_cap hr πA.X hX_meas
    (policy_X_nonneg πA) πA.X_sum_one (adaptiveSafePolicy_kNull_on_buffer inst pIndep S δ' γ η dBar)
    i t₀
  have hmgf_le2 : ∫ ω, f ω ∂P ≤ 2 := by
    have htail_le : ∑ u ∈ Finset.Icc (dBar + 1) M.dMax, M.tailProb i u ≤ δ := htail.2.2.2 i
    have hexp_le : S.eps * ∑ u ∈ Finset.Icc (dBar + 1) M.dMax, M.tailProb i u ≤ 1 / 2 := by
      have h1 : S.eps * ∑ u ∈ Finset.Icc (dBar + 1) M.dMax, M.tailProb i u ≤ S.eps * δ :=
        mul_le_mul_of_nonneg_left htail_le S.eps_pos.le
      nlinarith [htail.1, htail.2.1, S.eps_pos, S.eps_le_half]
    have hexp_half_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]
    exact hmgf.trans ((Real.exp_le_exp.mpr hexp_le).trans hexp_half_le2)
  have hpref_le : (1 + S.eps) ^ (-(θ * γ)) ≤ S.eps / (8 * NI * (M.T : ℝ)) := by
    rw [Real.rpow_def_of_pos h1eps]
    have hlog_lb : S.eps / (1 + S.eps) ≤ Real.log (1 + S.eps) := by
      have h1 := eps_div_add_sq_le_log_one_add S.eps_pos.le S.eps_le_half
      have hnn : 0 ≤ S.eps ^ 2 / (5 * (1 + S.eps)) :=
        div_nonneg (sq_nonneg S.eps) (mul_nonneg (by norm_num) h1eps.le)
      linarith
    have hθ_nn : 0 ≤ θ := div_nonneg S.eps_pos.le (mul_nonneg (by norm_num) h1eps.le)
    have hθ_lb : S.eps ^ 2 / 25 ≤ θ * Real.log (1 + S.eps) := by
      have h15 : 1 + S.eps ≤ 3 / 2 := by linarith [S.eps_le_half]
      have hdiv : S.eps / (3 / 2 : ℝ) ≤ S.eps / (1 + S.eps) :=
        div_le_div_of_nonneg_left S.eps_pos.le h1eps h15
      have hθ_ge : S.eps / 15 ≤ θ := by
        dsimp only [θ]
        exact div_le_div_of_nonneg_left S.eps_pos.le (mul_pos (by norm_num) h1eps) (by linarith)
      have hdiv_nn : 0 ≤ S.eps / (3 / 2 : ℝ) := div_nonneg S.eps_pos.le (by norm_num)
      calc S.eps ^ 2 / 25 ≤ (S.eps / 15) * (S.eps / (3 / 2 : ℝ)) := by
            have : (S.eps / 15) * (S.eps / (3 / 2 : ℝ)) = 2 * S.eps ^ 2 / 45 := by ring
            nlinarith [sq_nonneg S.eps]
        _ ≤ θ * Real.log (1 + S.eps) :=
            mul_le_mul hθ_ge (hdiv.trans hlog_lb) hdiv_nn hθ_nn
    have hL_le : L ≤ θ * γ * Real.log (1 + S.eps) := by
      calc L ≤ (1280 / 25 : ℝ) * L := by linarith [hL_pos]
        _ = (1280 * L) / 25 := by ring
        _ ≤ (S.eps ^ 2 * γ) / 25 := div_le_div_of_nonneg_right h1280L (by norm_num)
        _ = γ * (S.eps ^ 2 / 25) := by ring
        _ ≤ γ * (θ * Real.log (1 + S.eps)) := mul_le_mul_of_nonneg_left hθ_lb hγ_pos.le
        _ = θ * γ * Real.log (1 + S.eps) := by ring
    have harg_pos : 0 < 8 * NI * (M.T : ℝ) / S.eps :=
      div_pos (mul_pos (mul_pos (by norm_num) hNI_pos) hT_pos) S.eps_pos
    calc Real.exp (Real.log (1 + S.eps) * -(θ * γ))
        ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
      _ = S.eps / (8 * NI * (M.T : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
  have hfrac_nn : 0 ≤ S.eps / (8 * NI * (M.T : ℝ)) :=
    div_nonneg S.eps_pos.le (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hT_pos.le)
  calc P.real {ω | θ * M.c i < Yhat ω}
      ≤ (1 + S.eps) ^ (-(θ * γ)) * ∫ ω, f ω ∂P := hmarkov
    _ ≤ (S.eps / (8 * NI * (M.T : ℝ))) * 2 :=
        mul_le_mul hpref_le hmgf_le2 (integral_nonneg fun _ ↦ Real.rpow_nonneg h1eps.le _)
          hfrac_nn
    _ = S.eps / (4 * NI * (M.T : ℝ)) := by ring

/-- Under split carryover bound (`\hat{Y} \le \theta c_i`) and within-stage active occupation
bound (`\sum Y + aMax \le (1 - \theta) c_i`), `adaptiveSafeActions` equals `adaptiveActionAt`
at every step `t : Fin M.T`. -/
lemma adaptiveSafePolicy_eq_of_split_overflow [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ' γ η θ : ℝ) (dBar : ℕ) (ω : Ω)
    (hcarry : ∀ (r : ℕ) (hr : r < S.l) (t₀ : Fin (S.stageLen r)) (i : Ic),
      stageCarryYhat inst pIndep S δ' γ η dBar hr t₀ i ω ≤ θ * M.c i)
    (hcap_in : ∀ (r : ℕ) (hr : r < S.l) (s : Fin (S.stageLen r)),
      s.val + dBar < S.stageLen r → ∀ i : Ic,
        (∑ τ' ∈ Finset.univ.filter (fun τ' : Fin (S.stageLen r) ↦ τ'.val < s.val),
          stageY inst S hr (adaptiveStageActions inst S δ' γ η dBar hr ω) i τ' s ω) +
          M.aMax ≤ (1 - θ) * M.c i) :
    ∀ t : Fin M.T,
      adaptiveSafeActions inst S δ' γ η dBar ω t = adaptiveActionAt inst S δ' γ η dBar t ω := by
  intro t
  rcases t with ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    set cur : Fin M.T := ⟨m, hm⟩
    rw [adaptiveSafeActions_unfold]
    by_cases hex : ∃ (r : ℕ) (hr : r < S.l) (s : Fin (S.stageLen r)), S.stageTime hr s = cur
    · obtain ⟨r, hr, s, hs⟩ := hex
      rw [← hs, adaptiveActionAt_stageTime, adaptiveStageActions_unfold]
      by_cases hbuf : s.val + dBar < S.stageLen r
      · simp only [hbuf, ↓reduceIte]
        have hguard : ∀ i : Ic,
            (∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < (S.stageTime hr s).val),
              if (S.stageTime hr s).val - τ.val + 1 ≤ inst.duration τ i ω then
                inst.usage τ i (inst.arrival τ ω) (adaptiveSafeActions inst S δ' γ η dBar ω τ) ω
              else 0) + M.aMax ≤ M.c i := by
          intro i
          let priorAll := Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < (S.stageTime hr s).val)
          let prevStages := Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r)
          let pastInStage := Finset.univ.filter (fun τ' : Fin (S.stageLen r) ↦ τ'.val < s.val)
          let fOcc : Fin M.T → ℝ := fun τ ↦
            if (S.stageTime hr s).val - τ.val + 1 ≤ inst.duration τ i ω then
              inst.usage τ i (inst.arrival τ ω) (adaptiveSafeActions inst S δ' γ η dBar ω τ) ω
            else 0
          have hpart : priorAll = prevStages ∪ pastInStage.image (S.stageTime hr) := by
            ext τ
            simp only [priorAll, prevStages, pastInStage, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_image, StageSchedule.stageTime_val]
            constructor
            · intro hlt
              by_cases hlt_r : τ.val < S.stageLen r
              · exact Or.inl hlt_r
              · right
                have hs_lt := s.2
                have hlt_len : τ.val - S.stageLen r < S.stageLen r := by omega
                refine ⟨⟨τ.val - S.stageLen r, hlt_len⟩, by dsimp only; omega,
                  Fin.ext (by rw [StageSchedule.stageTime_val]; dsimp only; omega)⟩
            · rintro (hlt_r | ⟨τ', hτ', rfl⟩)
              · omega
              · simp only [StageSchedule.stageTime_val]; omega
          have hdisj_part : Disjoint prevStages (pastInStage.image (S.stageTime hr)) := by
            rw [Finset.disjoint_left]
            intro τ h1 h2
            simp only [prevStages, Finset.mem_filter, Finset.mem_univ, true_and] at h1
            rcases Finset.mem_image.mp h2 with ⟨τ', _, rfl⟩
            simp only [StageSchedule.stageTime_val] at h1
            omega
          have hsum_prev : ∑ τ ∈ prevStages, fOcc τ =
              stageCarryYhat inst pIndep S δ' γ η dBar hr s i ω := by
            dsimp only [stageCarryYhat, prevStages, fOcc]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [Finset.sum_eq_single (adaptiveSafeActions inst S δ' γ η dBar ω τ)]
            · rw [adaptiveSafePolicy_X_eq]
              simp only [↓reduceIte, mul_one]
              split_ifs <;> simp
            · intro k _ hk
              rw [adaptiveSafePolicy_X_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hk)]
              ring
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hsum_in : ∑ τ ∈ pastInStage.image (S.stageTime hr), fOcc τ =
              ∑ τ' ∈ pastInStage,
                stageY inst S hr (adaptiveStageActions inst S δ' γ η dBar hr ω) i τ' s ω := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by
              have := congrArg Fin.val hab
              simp only [StageSchedule.stageTime_val] at this; omega))]
            refine Finset.sum_congr rfl fun τ' hτ' ↦ ?_
            have hτ'_lt : τ'.val < s.val := (Finset.mem_filter.mp hτ').2
            have htau_lt_m : (S.stageTime hr τ').val < m := by
              have hcur_eq : (S.stageTime hr s).val = m := congrArg Fin.val hs
              simp only [StageSchedule.stageTime_val] at hcur_eq ⊢; omega
            dsimp only [fOcc]
            rw [ih (S.stageTime hr τ').val htau_lt_m (S.stageTime hr τ').2,
              adaptiveActionAt_stageTime]
            have hdiff_eq : (S.stageTime hr s).val - (S.stageTime hr τ').val + 1 =
                s.val - τ'.val + 1 := by
              simp only [StageSchedule.stageTime_val]; omega
            rw [stageY_def, hdiff_eq]
          rw [show (∑ τ ∈ priorAll, fOcc τ) =
              ∑ τ ∈ prevStages, fOcc τ + ∑ τ ∈ pastInStage.image (S.stageTime hr), fOcc τ by
            rw [hpart, Finset.sum_union hdisj_part], hsum_prev, hsum_in]
          linarith [hcarry r hr s i, hcap_in r hr s hbuf i]
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hguard hnot]
      · simp only [hbuf, ↓reduceIte]; split_ifs <;> rfl
    · have hact_null : adaptiveActionAt inst S δ' γ η dBar cur ω = M.kNull :=
        adaptiveActionAt_eq_kNull inst S δ' γ η dBar cur ω hex
      rw [hact_null]; simp

end AdaptiveCarryover

end Papers.arxiv_2308_00281
