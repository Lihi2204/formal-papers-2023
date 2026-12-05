module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v1), https://arxiv.org/abs/2306.00196v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.DisagreementPeriods

/-!
# Disagreement-Period Survival Domination, Little's Law, and Optimality of `FTVA`

This module formalizes survival domination against the leader-and-follower chain, stationary
Little's Law for disagreement periods, Theorem 1, and Appendix D of `arXiv:2306.00196v1`:

1. **Survival domination (Lemma 4)**: `lfSyncSurv`,
   `lfSyncSurv_eq_toReal_markovChainLaw`, `hasSum_lfSyncSurv`, `armDisagreeSurv_le_lfSyncSurv`,
   `totalDisagreePeriodWork_eq_sum_toReal_lintegral`, and `avgDisagreePeriodLen_le_maxMeanSyncTime`.
2. **Stationary Little's Law (Lemma 2)**:
   `totalDisagreePeriodWork_eq_expectedBadArms` and
   `expectedBadArms_eq_avgDisagreeRate_mul_avgDisagreePeriodLen`.
3. **Theorem 1 & Appendix D**: `singleArmAverageReward_sub_ftvaAverageReward_le`,
   `nArmAverageReward_sub_ftvaAverageReward_le_of_isSingleArmLPOptimal`,
   `singleArmLPObj_sub_ftvaAverageReward_le_without_unichain`, and
   `nArmAverageReward_sub_ftvaAverageReward_le_without_unichain`.

## Main declarations

* `Papers.arxiv_2306_00196.lfSyncSurv`, `Papers.arxiv_2306_00196.armDisagreeSurv_le_lfSyncSurv`,
  `Papers.arxiv_2306_00196.avgDisagreePeriodLen_le_maxMeanSyncTime`,
  `Papers.arxiv_2306_00196.expectedBadArms_eq_avgDisagreeRate_mul_avgDisagreePeriodLen`
* `Papers.arxiv_2306_00196.singleArmAverageReward_sub_ftvaAverageReward_le`,
  `Papers.arxiv_2306_00196.nArmAverageReward_sub_ftvaAverageReward_le_of_isSingleArmLPOptimal`,
  `Papers.arxiv_2306_00196.exists_ftvaStationaryDist_optimality_gap_le`,
  `Papers.arxiv_2306_00196.singleArmLPObj_sub_ftvaAverageReward_le_without_unichain`,
  `Papers.arxiv_2306_00196.nArmAverageReward_sub_ftvaAverageReward_le_without_unichain`,
  `Papers.arxiv_2306_00196.exists_ftvaStationaryDist_of_realInit_without_unichain`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`:
  `\label{thm:main-alg}`, `\eqref{eq:single-arm-achievable}`, `\eqref{eq:main-optimality-gap}`.
* `DT-proof-neurips23f.tex`:
  Definition 1, `\label{lem:disagree-period-length}`.
* `unichain-neurips23f.tex`: `\label{sec:relax-unichain}`.

## Formalization notes

See `Papers/arxiv_2306_00196/README.md` (`## Formalization Notes`) and
`DiscreteCounterexample.lean`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 3: Leader-Follower Survival Domination and Average Disagreement Period Length -/

section SyncTimeShiftHelpers
variable {S : Type*}

private lemma hittingAfter_zero_eq_one_of_notMem {α : Type*} {A : Set α} {w : ℕ → α}
    (hw : w 0 ∉ A) :
    MeasureTheory.hittingAfter (fun n u ↦ u n) A 0 w =
      MeasureTheory.hittingAfter (fun n u ↦ u n) A 1 w := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [MeasureTheory.hittingAfter_le_iff (i := m), MeasureTheory.hittingAfter_le_iff (i := m)]
  refine ⟨fun ⟨j, ⟨_, hjm⟩, hj⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hj⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hj⟩⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd hj hw
  · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hj⟩

private lemma withTop_lt_coe_succ_iff {x : WithTop ℕ} {m : ℕ} :
    x < ((m + 1 : ℕ) : WithTop ℕ) ↔ x ≤ (m : WithTop ℕ) := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe r => exact WithTop.coe_lt_coe.trans (Nat.lt_succ_iff.trans WithTop.coe_le_coe.symm)

private lemma coe_one_le_syncTime_iff (ω : ℕ → LFState S) :
    ((1 : ℕ) : WithTop ℕ) ≤ syncTime S ω ↔ ω 0 ∉ syncSet S := by
  rw [syncTime_apply]
  refine ⟨fun hle hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have h0 : MeasureTheory.hittingAfter (fun n w ↦ w n) (syncSet S) 0 ω = 0 :=
      le_bot_iff.mp (MeasureTheory.hittingAfter_le_of_mem le_rfl hmem)
    rw [h0] at hle; exact absurd (WithTop.coe_le_coe.mp hle) (by omega)
  · by_contra hnotle
    have h0 := withTop_lt_coe_succ_iff.mp (lt_of_not_ge hnotle)
    obtain ⟨j, ⟨_, hj0⟩, hjmem⟩ := (MeasureTheory.hittingAfter_le_iff (i := 0)).mp h0
    obtain rfl : j = 0 := by omega
    exact hnot hjmem

private lemma coe_succ_succ_le_syncTime_iff (k : ℕ) (ω : ℕ → LFState S) :
    ((k + 2 : ℕ) : WithTop ℕ) ≤ syncTime S ω ↔
      ω 0 ∉ syncSet S ∧ ((k + 1 : ℕ) : WithTop ℕ) ≤ syncTime S (shift (LFState S) ω) := by
  by_cases h0 : ω 0 ∈ syncSet S
  · have hs0 : syncTime S ω = 0 :=
      le_bot_iff.mp (MeasureTheory.hittingAfter_le_of_mem le_rfl h0)
    rw [hs0]; refine iff_of_false (fun hle ↦ ?_) (fun h ↦ h.1 h0)
    have : k + 2 ≤ 0 := WithTop.coe_le_coe.mp hle; omega
  · have h01 : syncTime S ω = 1 + syncTime S (shift (LFState S) ω) := by
      rw [syncTime_apply, hittingAfter_zero_eq_one_of_notMem h0,
        Kernel.hittingAfter_one_eq_one_add_shift, syncTime_apply]
    rw [h01]; simp only [h0, not_false_eq_true, true_and]
    induction syncTime S (shift (LFState S) ω) using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      exact WithTop.coe_le_coe.trans
        ((show k + 2 ≤ 1 + m ↔ k + 1 ≤ m by omega).trans WithTop.coe_le_coe.symm)
end SyncTimeShiftHelpers

section LeaderFollowerSurvivalDomination
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `k`-step synchronization survival probability of `leaderFollowerMatrix P π` from `x`. -/
def lfSyncSurv (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) : ℕ → LFState S → ℝ
  | 0, x => if x ∈ syncSet S then 0 else 1
  | k + 1, x =>
      if x ∈ syncSet S then 0
      else ∑ y : LFState S, leaderFollowerMatrix P π x y * lfSyncSurv P π k y

@[simp, grind =]
lemma lfSyncSurv_zero (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (x : LFState S) :
    lfSyncSurv P π 0 x = if x ∈ syncSet S then 0 else 1 := rfl

@[simp, grind =]
lemma lfSyncSurv_succ (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (k : ℕ) (x : LFState S) :
    lfSyncSurv P π (k + 1) x =
      if x ∈ syncSet S then 0
      else ∑ y : LFState S, leaderFollowerMatrix P π x y * lfSyncSurv P π k y := rfl

/-- `lfSyncSurv P π k x` is nonnegative. -/
theorem lfSyncSurv_nonneg {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) (k : ℕ) (x : LFState S) :
    0 ≤ lfSyncSurv P π k x := by
  induction k generalizing x with
  | zero => rw [lfSyncSurv_zero]; split_ifs <;> norm_num
  | succ k ih =>
    rw [lfSyncSurv_succ]; split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun y _ ↦
        mul_nonneg ((isStochasticMatrix_leaderFollowerMatrix hP hπ).nonneg x y) (ih y)

private lemma sum_ftvaStateActionMatrix_lf_proj {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (z : FTVAStateAction N S) (f : LFState S → ℝ) :
    ∑ z' : FTVAStateAction N S,
        ftvaStateActionMatrix P π sel z z' *
          f ((z' i).1, (z' i).2.2.2, (z' i).2.2.1, (z' i).2.2.2) =
      ∑ y : LFState S, leaderFollowerMatrix P π (z i) y * f y := by
  rw [sum_ftvaStateActionMatrix_mul]
  have hact (s' sHat' : Fin N → S) :
      ∑ aHat' : Fin N → Fin 2, virtualActionDist π sHat' aHat' *
          f (s' i, aHat' i, sHat' i, aHat' i) =
        ∑ b : Fin 2, π (sHat' i) b * f (s' i, b, sHat' i, b) := by
    let g : Fin N → Fin 2 → ℝ := fun j b ↦
      π (sHat' j) b * (if j = i then f (s' i, b, sHat' i, b) else 1)
    have hg (aHat' : Fin N → Fin 2) :
        virtualActionDist π sHat' aHat' * f (s' i, aHat' i, sHat' i, aHat' i) =
          ∏ j : Fin N, g j (aHat' j) := by
      dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp [virtualActionDist_apply]
    simp_rw [hg, ← Fintype.prod_sum g]; rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hji; simp [g, hji, hπ.row_sum]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hact]
  let G : Fin N → S → S → ℝ := fun j u v ↦
    coupledArmStep P (z j).1 (z j).2.1 (z j).2.2.1 (z j).2.2.2 u v *
      (if j = i then ∑ b : Fin 2, π v b * f (u, b, v, b) else 1)
  have hG (s' sHat' : Fin N → S) :
      ftvaCoupledStateStep P (fun j ↦ (z j).1) (fun j ↦ (z j).2.1)
          (fun j ↦ (z j).2.2.1) (fun j ↦ (z j).2.2.2) s' sHat' *
        (∑ b : Fin 2, π (sHat' i) b * f (s' i, b, sHat' i, b)) =
        ∏ j : Fin N, G j (s' j) (sHat' j) := by
    dsimp only [G]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [ftvaCoupledStateStep_apply]
  simp_rw [hG]
  have h1 (s' : Fin N → S) : ∑ sHat' : Fin N → S, ∏ j : Fin N, G j (s' j) (sHat' j) =
      ∏ j : Fin N, ∑ v : S, G j (s' j) v :=
    (Fintype.prod_sum (fun j v ↦ G j (s' j) v)).symm
  simp_rw [h1, ← Fintype.prod_sum (fun j u ↦ ∑ v : S, G j u v)]
  rw [Finset.prod_eq_single i]
  · simp only [G, ↓reduceIte]; rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, leaderFollowerMatrix_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp [mul_assoc]
    · intro a' _ ha'; simp [ha']
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro j _ hji
    simp only [G, hji, ↓reduceIte, mul_one]
    simp_rw [sum_virtual_coupledArmStep_eq hP, hP.sum_eq_one]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Survival domination: for every `z` with `z i ∉ syncSet S` and every `k : ℕ`,
`armDisagreeSurv P π sel i k z ≤ lfSyncSurv P π k (z i)`. -/
theorem armDisagreeSurv_le_lfSyncSurv {N : ℕ} {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) {z : FTVAStateAction N S} (hz : z i ∉ syncSet S) :
    armDisagreeSurv P π sel i k z ≤ lfSyncSurv P π k (z i) := by
  induction k generalizing z with
  | zero => simp [hz]
  | succ k ih =>
    rw [armDisagreeSurv_succ, lfSyncSurv_succ]
    simp only [hz, ↓reduceIte]
    rw [← sum_ftvaStateActionMatrix_lf_proj hP hπ sel i z (lfSyncSurv P π k)]
    have hst := isStochasticMatrix_ftvaStateActionMatrix hP hπ sel
    refine Finset.sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_left ?_ (hst.nonneg z z')
    split_ifs with hterm
    · exact lfSyncSurv_nonneg hP hπ k _
    · obtain ⟨hact, hstate⟩ := (notMem_disagreeTermSet_iff (z' i)).mp hterm
      have hz' : z' i ∉ syncSet S := fun hs ↦ hstate hs.1
      have htuple : z' i = ((z' i).1, (z' i).2.2.2, (z' i).2.2.1, (z' i).2.2.2) :=
        Prod.ext rfl (Prod.ext hact (Prod.ext rfl rfl))
      exact htuple ▸ ih hz'

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Under `markovChainLaw (Measure.dirac x) (leaderFollowerKernel hP hπ)`, the probability that
`(k + 1 : WithTop ℕ) ≤ syncTime S ω` equals `ENNReal.ofReal (lfSyncSurv P π k x)`. -/
theorem markovChainLaw_coe_succ_le_syncTime_eq {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (k : ℕ) (x : LFState S) :
    markovChainLaw (Measure.dirac x) (leaderFollowerKernel hP hπ)
        {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ syncTime S ω} =
      ENNReal.ofReal (lfSyncSurv P π k x) := by
  let κ := leaderFollowerKernel hP hπ
  induction k generalizing x with
  | zero =>
    have hset : {ω : ℕ → LFState S | ((0 + 1 : ℕ) : WithTop ℕ) ≤ syncTime S ω} =
        {ω | ω 0 ∉ syncSet S} := Set.ext coe_one_le_syncTime_iff
    rw [hset, lfSyncSurv_zero]
    by_cases hx : x ∈ syncSet S
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_zero]
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [κ.ae_eval_zero_eq_self x] with ω hω hmem using (hω ▸ hmem) hx
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_one]
      have hae : {ω : ℕ → LFState S | ω 0 ∉ syncSet S} =ᵐ[markovChainLaw (Measure.dirac x) κ]
          Set.univ := by
        rw [Filter.eventuallyEqSet_iff]
        filter_upwards [κ.ae_eval_zero_eq_self x] with ω hω
        exact ⟨fun _ ↦ trivial, fun _ ↦ hω.symm ▸ hx⟩
      rw [measure_congr hae, measure_univ]
  | succ k ih =>
    rw [lfSyncSurv_succ]
    by_cases hx : x ∈ syncSet S
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_zero]
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [κ.ae_eval_zero_eq_self x] with ω hω hmem
      exact (hω ▸ ((coe_succ_succ_le_syncTime_iff k ω).mp hmem).1) hx
    · simp only [hx, ↓reduceIte]
      let F : Set (ℕ → LFState S) := {w | ((k + 1 : ℕ) : WithTop ℕ) ≤ syncTime S w}
      have hF_meas : MeasurableSet F :=
        (measurableSet_Ici : MeasurableSet (Set.Ici _)).preimage isStoppingTime_syncTime.measurable'
      have hae : {ω : ℕ → LFState S | ((k + 1 + 1 : ℕ) : WithTop ℕ) ≤ syncTime S ω} =ᵐ[
          markovChainLaw (Measure.dirac x) κ] (shift (LFState S))^[1] ⁻¹' F := by
        rw [Filter.eventuallyEqSet_iff]
        filter_upwards [κ.ae_eval_zero_eq_self x] with ω hω
        exact ⟨fun hmem ↦ ((coe_succ_succ_le_syncTime_iff k ω).mp hmem).2,
          fun hmem ↦ (coe_succ_succ_le_syncTime_iff k ω).mpr ⟨hω.symm ▸ hx, hmem⟩⟩
      rw [measure_congr hae, ← Measure.map_apply (measurable_shift_iterate 1) hF_meas,
        Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
        Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hF_meas κ.markovChainKernel.measurable.aemeasurable, lintegral_fintype]
      have hst := isStochasticMatrix_leaderFollowerMatrix hP hπ
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦
        mul_nonneg (hst.nonneg x y) (lfSyncSurv_nonneg hP hπ k y)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Kernel.markovChainKernel_apply, ih y,
        show κ x {y} = ENNReal.ofReal (leaderFollowerMatrix P π x y) from
          leaderFollowerKernel_apply_singleton hP hπ x y,
        ENNReal.ofReal_mul (hst.nonneg x y), mul_comm]

/-- `lfSyncSurv P π k x` equals the `markovChainLaw` survival probability at step `k + 1`. -/
theorem lfSyncSurv_eq_toReal_markovChainLaw {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (k : ℕ) (x : LFState S) :
    lfSyncSurv P π k x =
      (markovChainLaw (Measure.dirac x) (leaderFollowerKernel hP hπ)
        {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ syncTime S ω}).toReal := by
  rw [markovChainLaw_coe_succ_le_syncTime_eq hP hπ k x,
    ENNReal.toReal_ofReal (lfSyncSurv_nonneg hP hπ k x)]

/-- Under `HasFiniteSyncTime hP hπ`, `k ↦ lfSyncSurv P π k x` sums to `realMeanSyncTime hP hπ x`. -/
theorem hasSum_lfSyncSurv {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ)
    (x : LFState S) : HasSum (fun k : ℕ ↦ lfSyncSurv P π k x) (realMeanSyncTime hP hπ x) := by
  have htsum : meanSyncTime hP hπ x = ∑' k : ℕ, ENNReal.ofReal (lfSyncSurv P π k x) := by
    rw [meanSyncTime_apply, Kernel.meanSetHittingTime_def]
    simp_rw [← syncTime_apply]
    rw [lintegral_toENNReal_eq_tsum_measure_ge_succ _ isStoppingTime_syncTime.measurable']
    exact tsum_congr fun k ↦ markovChainLaw_coe_succ_le_syncTime_eq hP hπ k x
  have hne_top : (∑' k : ℕ, ENNReal.ofReal (lfSyncSurv P π k x)) ≠ ⊤ :=
    htsum ▸ hSA.meanSyncTime_ne_top x
  let g : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (lfSyncSurv P π k x)
  have hg_coe (k : ℕ) : (g k : ℝ≥0∞) = ENNReal.ofReal (lfSyncSurv P π k x) := rfl
  have hg_real (k : ℕ) : (g k : ℝ) = lfSyncSurv P π k x :=
    Real.coe_toNNReal _ (lfSyncSurv_nonneg hP hπ k x)
  have hsum_nn : Summable g :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [hg_coe] using hne_top)
  have hhas : HasSum (fun k ↦ (g k : ℝ)) ((∑' k, g k : ℝ≥0) : ℝ) :=
    NNReal.hasSum_coe.mpr hsum_nn.hasSum
  simp_rw [hg_real] at hhas
  convert hhas using 1
  rw [realMeanSyncTime_apply, htsum]
  simp_rw [← hg_coe, ← ENNReal.coe_tsum hsum_nn, ENNReal.coe_toReal]

/-- Under `HasFiniteSyncTime hP hπ`, `k ↦ armDisagreeSurv P π sel i k z` is summable. -/
theorem summable_armDisagreeSurv {N : ℕ} {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (z : FTVAStateAction N S) :
    Summable (fun k : ℕ ↦ armDisagreeSurv P π sel i k z) := by
  by_cases hz : z i ∈ syncSet S
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rcases k with _ | k
    · exact absurd (Finset.mem_singleton_self 0) hk
    · exact armDisagreeSurv_succ_eq_zero_of_mem_syncSet P π sel i k hz
  · exact Summable.of_nonneg_of_le (fun k ↦ armDisagreeSurv_nonneg hP hπ sel i k z)
      (fun k ↦ armDisagreeSurv_le_lfSyncSurv hP hπ sel i k hz)
      (hasSum_lfSyncSurv hSA (z i)).summable

/-- Under `HasFiniteSyncTime hP hπ` and `z i ∉ syncSet S`, `∑' k, armDisagreeSurv P π sel i k z`
is at most `maxMeanSyncTime hP hπ`. -/
theorem tsum_armDisagreeSurv_le_maxMeanSyncTime {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π}
    (hSA : HasFiniteSyncTime hP hπ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) {z : FTVAStateAction N S} (hz : z i ∉ syncSet S) :
    (∑' k : ℕ, armDisagreeSurv P π sel i k z) ≤ maxMeanSyncTime hP hπ := by
  calc ∑' k : ℕ, armDisagreeSurv P π sel i k z
      ≤ ∑' k : ℕ, lfSyncSurv P π k (z i) :=
        Summable.tsum_le_tsum (fun k ↦ armDisagreeSurv_le_lfSyncSurv hP hπ sel i k hz)
          (summable_armDisagreeSurv hSA sel i z) (hasSum_lfSyncSurv hSA (z i)).summable
    _ = realMeanSyncTime hP hπ (z i) := (hasSum_lfSyncSurv hSA (z i)).tsum_eq
    _ ≤ maxMeanSyncTime hP hπ := realMeanSyncTime_le_maxMeanSyncTime hSA (z i)

/-- Under `HasFiniteSyncTime hP hπ`, `totalDisagreePeriodWork P π sel μ` equals the sum over
`i : Fin N` of the restricted `markovChainLaw` integral of `disagreePeriodEnd`. -/
theorem totalDisagreePeriodWork_eq_sum_toReal_lintegral {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π}
    (hSA : HasFiniteSyncTime hP hπ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    totalDisagreePeriodWork P π sel μ =
      ∑ i : Fin N,
        (∫⁻ ω in {ω | (ω 0 i).2.1 ≠ (ω 0 i).2.2.2},
          ENat.toENNReal (disagreePeriodEnd S (fun t ↦ ω t i) 0)
          ∂markovChainLaw (ftvaStateActionMeasure π sel μ)
            (ftvaStateActionKernel hP hπ sel)).toReal := by
  rw [totalDisagreePeriodWork_def]
  let κ := ftvaStateActionKernel hP hπ sel
  let ν_SA := ftvaStateActionMeasure π sel μ
  have hprob := isProbDist_ftvaStateActionDist hπ sel hμ
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let D : Set (ℕ → FTVAStateAction N S) := {ω | (ω 0 i).2.1 ≠ (ω 0 i).2.2.2}
  have hD_meas : MeasurableSet D :=
    (DiscreteMeasurableSpace.forall_measurableSet {x : LFState S | x.2.1 ≠ x.2.2.2}).preimage
      (by fun_prop : Measurable fun ω : ℕ → FTVAStateAction N S ↦ ω 0 i)
  rw [lintegral_toENNReal_eq_tsum_measure_ge_succ _ (measurable_disagreePeriodEnd_arm i 0)]
  have hterm (k : ℕ) :
      ((markovChainLaw ν_SA κ).restrict D)
          {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0} =
        ENNReal.ofReal (∑ z : FTVAStateAction N S, ftvaStateActionDist π sel μ z *
          (if (z i).2.1 ≠ (z i).2.2.2 then armDisagreeSurv P π sel i k z else 0)) := by
    let E : Set (ℕ → FTVAStateAction N S) :=
      {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0}
    have hE_meas : MeasurableSet E := (measurableSet_Ici : MeasurableSet (Set.Ici _)).preimage
      (measurable_disagreePeriodEnd_arm i 0)
    rw [Measure.restrict_apply hE_meas, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply (hE_meas.inter hD_meas) κ.markovChainKernel.measurable.aemeasurable]
    dsimp only [ν_SA]
    rw [ftvaStateActionMeasure_def, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg (hprob.nonneg z)
        (by split_ifs; exacts [armDisagreeSurv_nonneg hP hπ sel i k z, le_rfl])]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [lintegral_smul_measure,
      lintegral_dirac' z (Kernel.measurable_coe κ.markovChainKernel (hE_meas.inter hD_meas)),
      smul_eq_mul, Kernel.markovChainKernel_apply, ENNReal.ofReal_mul (hprob.nonneg z)]
    congr 1
    by_cases hne : (z i).2.1 ≠ (z i).2.2.2
    · rw [ite_eq_left hne,
        ← markovChainLaw_coe_succ_le_disagreePeriodEnd_eq hP hπ sel i k z]
      refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [κ.ae_eval_zero_eq_self z] with ω hω
      exact ⟨fun h ↦ h.1, fun hE ↦ ⟨hE, by simpa only [D, Set.mem_ofPred_eq, hω] using hne⟩⟩
    · rw [ite_eq_right hne, ENNReal.ofReal_zero]
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [κ.ae_eval_zero_eq_self z] with ω hω hED using hne (hω ▸ hED.2)
  change (∑' k : ℕ, ∑ z : FTVAStateAction N S, ftvaStateActionDist π sel μ z *
      (if (z i).2.1 ≠ (z i).2.2.2 then armDisagreeSurv P π sel i k z else 0)) =
    (∑' k : ℕ, ((markovChainLaw ν_SA κ).restrict D)
      {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ disagreePeriodEnd S (fun t ↦ ω t i) 0}).toReal
  simp_rw [hterm]
  have hsumm : Summable fun k : ℕ ↦ ∑ z : FTVAStateAction N S, ftvaStateActionDist π sel μ z *
      (if (z i).2.1 ≠ (z i).2.2.2 then armDisagreeSurv P π sel i k z else 0) := by
    refine summable_sum fun z _ ↦ ?_
    by_cases hne : (z i).2.1 ≠ (z i).2.2.2
    · simp_rw [ite_eq_left hne]
      exact (summable_armDisagreeSurv hSA sel i z).mul_left _
    · simp_rw [ite_eq_right hne, mul_zero]; exact summable_zero
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Finset.sum_nonneg fun z _ ↦
      mul_nonneg (hprob.nonneg z)
        (by split_ifs; exacts [armDisagreeSurv_nonneg hP hπ sel i k z, le_rfl])) hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ Finset.sum_nonneg fun z _ ↦
      mul_nonneg (hprob.nonneg z)
        (by split_ifs; exacts [armDisagreeSurv_nonneg hP hπ sel i k z, le_rfl]))]

/-- Under `HasFiniteSyncTime hP hπ`, `totalDisagreePeriodWork P π sel μ` is at most
`avgDisagreeRate ν π B * maxMeanSyncTime hP hπ`. -/
theorem totalDisagreePeriodWork_le_avgDisagreeRate_mul_maxMeanSyncTime {N B : ℕ}
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} {hP : IsMDPTransitionKernel P}
    {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ) {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    totalDisagreePeriodWork P π sel μ ≤
      avgDisagreeRate (N := N) ν π B * maxMeanSyncTime hP hπ := by
  rw [totalDisagreePeriodWork_def, ← sum_ftvaStateActionDist_disagree_eq_avgDisagreeRate hsel hμ,
    Finset.sum_mul]
  have hprob := isProbDist_ftvaStateActionDist hπ sel hμ.isProbDist
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsumm_z (z : FTVAStateAction N S) :
      Summable fun k : ℕ ↦ ftvaStateActionDist π sel μ z *
        (if (z i).2.1 ≠ (z i).2.2.2 then armDisagreeSurv P π sel i k z else 0) := by
    by_cases hne : (z i).2.1 ≠ (z i).2.2.2
    · simp_rw [ite_eq_left hne]
      exact (summable_armDisagreeSurv hSA sel i z).mul_left _
    · simp_rw [ite_eq_right hne, mul_zero]; exact summable_zero
  rw [Summable.tsum_finsetSum (fun z _ ↦ hsumm_z z), Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hne : (z i).2.1 ≠ (z i).2.2.2
  · have hz : z i ∉ syncSet S := fun hs ↦ hne hs.2
    simp_rw [ite_eq_left hne]
    rw [mul_one, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_armDisagreeSurv_le_maxMeanSyncTime hSA sel i hz)
      (hprob.nonneg z)
  · simp_rw [ite_eq_right hne, mul_zero, zero_mul, tsum_zero, le_rfl]

/-- Under `HasFiniteSyncTime hP hπ`, the long-run average disagreement period length
`avgDisagreePeriodLen P π ν B sel μ` is at most `maxMeanSyncTime hP hπ`. -/
theorem avgDisagreePeriodLen_le_maxMeanSyncTime {N B : ℕ}
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} {hP : IsMDPTransitionKernel P}
    {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ) {ν : S → ℝ} (hν : IsProbDist ν)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    avgDisagreePeriodLen P π ν B sel μ ≤ maxMeanSyncTime hP hπ := by
  rw [avgDisagreePeriodLen_def]
  split_ifs with h0
  · exact maxMeanSyncTime_nonneg hP hπ
  · have hpos : 0 < avgDisagreeRate (N := N) ν π B :=
      lt_of_le_of_ne (avgDisagreeRate_nonneg hν hπ B) (Ne.symm h0)
    rw [div_le_iff₀' hpos]
    exact totalDisagreePeriodWork_le_avgDisagreeRate_mul_maxMeanSyncTime hSA hsel hμ

end LeaderFollowerSurvivalDomination

/-! ### Part 4: Stationary Excursion Telescoping and Little's Law for Disagreement Periods -/

section StationaryLittlesLaw
variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] in
private lemma notMem_syncSet_ite_split (x : LFState S) (v : ℝ) :
    (if x ∉ syncSet S then v else 0) =
      (if x.2.1 ≠ x.2.2.2 then v else 0) + (if x ∈ disagreeTermSet S then 0 else v) := by
  by_cases ha : x.2.1 = x.2.2.2
  · by_cases hs : x.1 = x.2.2.1 <;> simp [mem_syncSet_iff, mem_disagreeTermSet_iff, ha, hs]
  · simp [mem_syncSet_iff, mem_disagreeTermSet_iff, ha]

private def armDisagreeEntry {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (i : Fin N) (k : ℕ) : ℝ :=
  ∑ z : FTVAStateAction N S, ftvaStateActionDist π sel μ z *
    (if (z i).2.1 ≠ (z i).2.2.2 then armDisagreeSurv P π sel i k z else 0)

private def armDisagreeCont {N : ℕ} (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (i : Fin N) (k : ℕ) : ℝ :=
  ∑ z : FTVAStateAction N S, ftvaStateActionDist π sel μ z *
    (if z i ∈ disagreeTermSet S then 0 else armDisagreeSurv P π sel i k z)

private lemma armDisagreeCont_eq_succ_add_succ {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ)
    (i : Fin N) (k : ℕ) : armDisagreeCont P π sel μ i k =
      armDisagreeEntry P π sel μ i (k + 1) + armDisagreeCont P π sel μ i (k + 1) := by
  have hstat := isStationaryMeasure_ftvaStateActionDist hμ
  dsimp only [armDisagreeCont, armDisagreeEntry]; rw [← Finset.sum_add_distrib]
  have hpoint (z : FTVAStateAction N S) :
      ftvaStateActionDist π sel μ z *
          (if (z i).2.1 ≠ (z i).2.2.2 then armDisagreeSurv P π sel i (k + 1) z else 0) +
        ftvaStateActionDist π sel μ z *
          (if z i ∈ disagreeTermSet S then 0 else armDisagreeSurv P π sel i (k + 1) z) =
        ftvaStateActionDist π sel μ z * armDisagreeSurv P π sel i (k + 1) z := by
    rw [← mul_add, ← notMem_syncSet_ite_split (z i)]; congr 1
    by_cases hz : z i ∈ syncSet S
    · simp only [hz, not_true_eq_false, ↓reduceIte,
        armDisagreeSurv_succ_eq_zero_of_mem_syncSet P π sel i k hz]
    · simp only [hz, not_false_eq_true, ↓reduceIte]
  simp_rw [hpoint, armDisagreeSurv_succ, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  have hz' : ∑ z, ftvaStateActionDist π sel μ z * ftvaStateActionMatrix P π sel z z' =
      ftvaStateActionDist π sel μ z' := by
    simpa only [Matrix.vecMul, dotProduct] using congrFun hstat z'
  rw [hz']

private lemma sum_badArm_eq_sum_range_entry_add_cont {N : ℕ} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ)
    (i : Fin N) (K : ℕ) :
    (∑ z : FTVAStateAction N S,
        ftvaStateActionDist π sel μ z * (if z i ∉ syncSet S then (1 : ℝ) else 0)) =
      (∑ k ∈ Finset.range (K + 1), armDisagreeEntry P π sel μ i k) +
        armDisagreeCont P π sel μ i K := by
  induction K with
  | zero =>
    rw [Finset.sum_range_one]; dsimp only [armDisagreeEntry, armDisagreeCont]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← mul_add, armDisagreeSurv_zero, notMem_syncSet_ite_split (z i) 1]
  | succ K ih =>
    rw [ih, armDisagreeCont_eq_succ_add_succ hμ i K, Finset.sum_range_succ (n := K + 1), add_assoc]

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Stationary excursion identity: under `HasFiniteSyncTime hP hπ` and stationary `FTVA`
distribution `μ`, `totalDisagreePeriodWork P π sel μ = expectedBadArms π sel μ`. -/
theorem totalDisagreePeriodWork_eq_expectedBadArms {N : ℕ}
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} {hP : IsMDPTransitionKernel P}
    {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ) {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    totalDisagreePeriodWork P π sel μ = expectedBadArms π sel μ := by
  have hprob := isProbDist_ftvaStateActionDist hπ sel hμ.isProbDist
  have harm (i : Fin N) : (∑' k : ℕ, armDisagreeEntry P π sel μ i k) =
      ∑ z : FTVAStateAction N S,
        ftvaStateActionDist π sel μ z * (if z i ∉ syncSet S then (1 : ℝ) else 0) := by
    have hcont_zero : Tendsto (armDisagreeCont P π sel μ i) atTop (𝓝 0) := by
      have hub_zero : Tendsto (fun K : ℕ ↦ ∑ z : FTVAStateAction N S,
          ftvaStateActionDist π sel μ z * lfSyncSurv P π K (z i)) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun z _ ↦
          ((hasSum_lfSyncSurv hSA (z i)).summable.tendsto_atTop_zero.const_mul
            (ftvaStateActionDist π sel μ z))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_zero
        (fun K ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg (hprob.nonneg z) ?_) fun K ↦ ?_
      · split_ifs; exacts [le_rfl, armDisagreeSurv_nonneg hP hπ sel i K z]
      · refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hprob.nonneg z)
        split_ifs with hterm
        · exact lfSyncSurv_nonneg hP hπ K (z i)
        · exact armDisagreeSurv_le_lfSyncSurv hP hπ sel i K
            (fun hs ↦ ((notMem_disagreeTermSet_iff (z i)).mp hterm).2 hs.1)
    have hsumm : Summable (armDisagreeEntry P π sel μ i) := by
      refine summable_sum fun z _ ↦ ?_
      by_cases hne : (z i).2.1 ≠ (z i).2.2.2
      · simp_rw [ite_eq_left hne]
        exact (summable_armDisagreeSurv hSA sel i z).mul_left _
      · simp_rw [ite_eq_right hne, mul_zero]; exact summable_zero
    have htend1 : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range (K + 1),
          armDisagreeEntry P π sel μ i k) + armDisagreeCont P π sel μ i K) atTop
          (𝓝 (∑' k : ℕ, armDisagreeEntry P π sel μ i k)) := by
      simpa only [Function.comp_def, add_zero] using
        (hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add hcont_zero
    have htend2 : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range (K + 1),
          armDisagreeEntry P π sel μ i k) + armDisagreeCont P π sel μ i K) atTop
          (𝓝 (∑ z : FTVAStateAction N S,
            ftvaStateActionDist π sel μ z * (if z i ∉ syncSet S then (1 : ℝ) else 0))) :=
      tendsto_const_nhds.congr fun K ↦ sum_badArm_eq_sum_range_entry_add_cont hμ i K
    exact tendsto_nhds_unique htend1 htend2
  rw [totalDisagreePeriodWork_def]
  change (∑ i : Fin N, ∑' k : ℕ, armDisagreeEntry P π sel μ i k) = expectedBadArms π sel μ
  simp_rw [harm]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [sum_ftvaStateActionDist_mul,
    ← Fintype.sum_prod_type (f := fun ssHat : (Fin N → S) × (Fin N → S) ↦
      μ ssHat * ∑ aHat : Fin N → Fin 2, virtualActionDist π ssHat.2 aHat *
        ∑ i : Fin N,
          if (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i, ssHat.2 i, aHat i) ∉ syncSet S
          then (1 : ℝ) else 0),
    expectedBadArms_def]
  refine Finset.sum_congr rfl fun ssHat _ ↦ congrArg (μ ssHat * ·) ?_
  refine Finset.sum_congr rfl fun aHat _ ↦ congrArg (virtualActionDist π ssHat.2 aHat * ·) ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hbad : (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) ≠ (ssHat.2 i, aHat i)
  · have hmem : (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i, ssHat.2 i, aHat i) ∉ syncSet S :=
      fun h ↦ hbad (Prod.ext h.1 h.2)
    simp [hmem, hbad]
  · have hmem : (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i, ssHat.2 i, aHat i) ∈ syncSet S := by
      rw [not_ne_iff] at hbad; exact ⟨congrArg Prod.fst hbad, congrArg Prod.snd hbad⟩
    simp [hmem, hbad]

/-- Stationary Little's Law for disagreement periods: `expectedBadArms π sel μ =
avgDisagreeRate ν π B * avgDisagreePeriodLen P π ν B sel μ`. -/
theorem expectedBadArms_eq_avgDisagreeRate_mul_avgDisagreePeriodLen {N B : ℕ}
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} {hP : IsMDPTransitionKernel P}
    {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ) {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    expectedBadArms π sel μ =
      avgDisagreeRate (N := N) ν π B * avgDisagreePeriodLen P π ν B sel μ := by
  rw [← totalDisagreePeriodWork_eq_expectedBadArms hSA hμ, avgDisagreePeriodLen_def]
  split_ifs with h0
  · have hle := totalDisagreePeriodWork_le_avgDisagreeRate_mul_maxMeanSyncTime hSA hsel hμ
    have hnn := totalDisagreePeriodWork_nonneg hP hπ sel hμ.isProbDist
    rw [h0, zero_mul] at hle ⊢; linarith
  · exact (mul_div_cancel₀ (totalDisagreePeriodWork P π sel μ) h0).symm

/-- Combining Little's Law and survival domination yields
`expectedBadArms π sel μ ≤ avgDisagreeRate ν π B * maxMeanSyncTime hP hπ`. -/
theorem expectedBadArms_le_avgDisagreeRate_mul_maxMeanSyncTime {N B : ℕ}
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} {hP : IsMDPTransitionKernel P}
    {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ) {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    expectedBadArms π sel μ ≤ avgDisagreeRate (N := N) ν π B * maxMeanSyncTime hP hπ := by
  rw [← totalDisagreePeriodWork_eq_expectedBadArms hSA hμ]
  exact totalDisagreePeriodWork_le_avgDisagreeRate_mul_maxMeanSyncTime hSA hsel hμ

/-- Combined $O(\sqrt{N})$ bound on expected bad arms in steady state. -/
theorem expectedBadArms_le_half_maxMeanSyncTime_mul_sqrt {N B : ℕ}
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} {hP : IsMDPTransitionKernel P}
    {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ) {ν : S → ℝ} (hν : IsProbDist ν)
    {α : ℝ} (hα : ∑ s : S, ν s * π s 1 = α) (hB : (B : ℝ) = α * (N : ℝ))
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    expectedBadArms π sel μ ≤ (1 / 2) * maxMeanSyncTime hP hπ * Real.sqrt (N : ℝ) := by
  calc expectedBadArms π sel μ
      = avgDisagreeRate (N := N) ν π B * avgDisagreePeriodLen P π ν B sel μ :=
        expectedBadArms_eq_avgDisagreeRate_mul_avgDisagreePeriodLen hSA hsel hμ
    _ ≤ avgDisagreeRate (N := N) ν π B * maxMeanSyncTime hP hπ :=
        mul_le_mul_of_nonneg_left (avgDisagreePeriodLen_le_maxMeanSyncTime hSA hν hsel hμ)
          (avgDisagreeRate_nonneg hν hπ B)
    _ ≤ (Real.sqrt (N : ℝ) / 2) * maxMeanSyncTime hP hπ :=
        mul_le_mul_of_nonneg_right (avgDisagreeRate_le_half_sqrt hν hπ hα hB)
          (maxMeanSyncTime_nonneg hP hπ)
    _ = (1 / 2) * maxMeanSyncTime hP hπ * Real.sqrt (N : ℝ) := by ring

end StationaryLittlesLaw

/-! ### Part 5: Conversion Loss, $O(1/\sqrt{N})$ Optimality Gap, and Relaxing Unichain -/

section BudgetHelper
variable {S : Type*} [Fintype S]

private lemma budget_le_arms_of_activeRate {N B : ℕ} {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {α : ℝ}
    (hα : ∑ s : S, ν s * π s 1 = α) (hB : (B : ℝ) = α * (N : ℝ)) : B ≤ N := by
  have hα_le : α ≤ 1 := by
    rw [← hα, ← hν.sum_eq_one]
    refine Finset.sum_le_sum fun s _ ↦ mul_le_of_le_one_right (hν.nonneg s) ?_
    have hrow := hπ.row_sum s; rw [Fin.sum_univ_two] at hrow; linarith [hπ.nonneg s 0]
  exact Nat.cast_le.mp (hB ▸ mul_le_of_le_one_left (Nat.cast_nonneg N) hα_le)
end BudgetHelper

section OptimalityAndUnichainRelaxation
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma two_div_sq_mul_half_mul_eq (a b s : ℝ) (hs : s ≠ 0) :
    (2 * a / (s * s)) * ((1 / 2) * b * s) = a * b / s := by field_simp [hs]

/-- Conversion loss bound for any stationary single-armed policy `π` and stationary state
distribution `ν` without requiring `IsUnichainMDP P`. -/
theorem singleArmRewardWithInit_sub_ftvaAverageReward_le_div_sqrt {N B : ℕ} (hN : 0 < N)
    (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ)
    {ν : S → ℝ} (hν : IsProbDist ν) {α : ℝ} (hα : ∑ s : S, ν s * π s 1 = α)
    (hB : (B : ℝ) = α * (N : ℝ))
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVAStationaryDist P π ν sel μ) :
    singleArmRewardWithInit r π ν - ftvaAverageReward r π sel μ ≤
      maxAbsReward r * maxMeanSyncTime hP hπ / Real.sqrt (N : ℝ) := by
  have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hN_sq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
  calc singleArmRewardWithInit r π ν - ftvaAverageReward r π sel μ
      ≤ (2 * maxAbsReward r / (N : ℝ)) * expectedBadArms π sel μ :=
        singleArmRewardWithInit_sub_ftvaAverageReward_le hN r hπ hν sel hμ
    _ ≤ (2 * maxAbsReward r / (N : ℝ)) *
          ((1 / 2) * maxMeanSyncTime hP hπ * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (expectedBadArms_le_half_maxMeanSyncTime_mul_sqrt hSA hν hα hB hsel hμ)
          (div_nonneg (mul_nonneg (by positivity) (maxAbsReward_nonneg r)) (Nat.cast_nonneg N))
    _ = (2 * maxAbsReward r / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))) *
          ((1 / 2) * maxMeanSyncTime hP hπ * Real.sqrt (N : ℝ)) := by rw [← hN_sq]
    _ = maxAbsReward r * maxMeanSyncTime hP hπ / Real.sqrt (N : ℝ) :=
        two_div_sq_mul_half_mul_eq _ _ _ hsqrt_ne

/-- Conversion loss bound for `FTVA` in a unichain MDP: for any row-stochastic policy `π`
satisfying `HasFiniteSyncTime` and `singleArmActiveRate = α` with budget `B = α * N`, the
conversion loss is at most `maxAbsReward r * maxMeanSyncTime / √N`. -/
theorem singleArmAverageReward_sub_ftvaAverageReward_le {N B : ℕ} (hN : 0 < N)
    (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ} (hU : IsUnichainMDP P)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (hSA : HasFiniteSyncTime hU.isMDPTransitionKernel hπ) {α : ℝ}
    (hα : singleArmActiveRate (hU.isUnichain_stochastic hπ) = α) (hB : (B : ℝ) = α * (N : ℝ))
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsFTVAStationaryDist P π (policyStationary (hU.isUnichain_stochastic hπ)) sel μ) :
    singleArmAverageReward r (hU.isUnichain_stochastic hπ) - ftvaAverageReward r π sel μ ≤
      maxAbsReward r * maxMeanSyncTime hU.isMDPTransitionKernel hπ / Real.sqrt (N : ℝ) := by
  rw [singleArmAverageReward_eq_singleArmRewardWithInit]
  rw [singleArmActiveRate_eq_sum_stationary] at hα
  exact singleArmRewardWithInit_sub_ftvaAverageReward_le_div_sqrt hN r hSA
    (isProbDist_policyStationary (hU.isUnichain_stochastic hπ)) hα hB hsel hμ

/-- Optimality gap bound for `FTVA` in a unichain MDP applied to `inducedSingleArmPolicy yOpt` of
any optimal single-armed LP solution `yOpt`. -/
theorem nArmAverageReward_sub_ftvaAverageReward_le_of_isSingleArmLPOptimal {N B : ℕ} (hN : 0 < N)
    (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ} (hU : IsUnichainMDP P) {α : ℝ}
    (hB : (B : ℝ) = α * (N : ℝ)) {yOpt : S × Fin 2 → ℝ}
    (hyOpt : IsSingleArmLPOptimal P r α yOpt)
    (hSA : HasFiniteSyncTime hU.isMDPTransitionKernel
      (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg))
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsFTVAStationaryDist P (inducedSingleArmPolicy yOpt)
      (policyStationary
        (hU.isUnichain_stochastic
          (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg)))
      sel μ)
    {μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ}
    (hμOpt : IsNArmStationaryJointDist N P B μOpt) :
    nArmAverageReward N r μOpt - ftvaAverageReward r (inducedSingleArmPolicy yOpt) sel μ ≤
        singleArmAverageReward r
          (hU.isUnichain_stochastic
            (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg)) -
          ftvaAverageReward r (inducedSingleArmPolicy yOpt) sel μ ∧
      singleArmAverageReward r
          (hU.isUnichain_stochastic
            (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg)) -
          ftvaAverageReward r (inducedSingleArmPolicy yOpt) sel μ ≤
        maxAbsReward r *
          maxMeanSyncTime hU.isMDPTransitionKernel
            (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg) /
          Real.sqrt (N : ℝ) := by
  refine ⟨?_, singleArmAverageReward_sub_ftvaAverageReward_le hN r hU
    (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg) hSA
    (singleArmActiveRate_inducedSingleArmPolicy hU hyOpt.isSingleArmLPFeasible) hB hsel hμ⟩
  have hrel := nArmAverageReward_le_singleArmLPObj_of_isSingleArmLPOptimal hN hB hμOpt hyOpt
  rw [← singleArmAverageReward_inducedSingleArmPolicy r hU hyOpt.isSingleArmLPFeasible] at hrel
  linarith

/-- Unconditional stationary existence and $O(1/\sqrt{N})$ optimality gap in a unichain MDP under
the canonical selector `ftvaActionSelect B`. -/
theorem exists_ftvaStationaryDist_optimality_gap_le {N B : ℕ} (hN : 0 < N)
    (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ} (hU : IsUnichainMDP P) {α : ℝ}
    (hB : (B : ℝ) = α * (N : ℝ)) {yOpt : S × Fin 2 → ℝ}
    (hyOpt : IsSingleArmLPOptimal P r α yOpt)
    (hSA : HasFiniteSyncTime hU.isMDPTransitionKernel
      (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg)) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ,
      IsFTVAStationaryDist P (inducedSingleArmPolicy yOpt)
        (policyStationary (hU.isUnichain_stochastic
          (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg)))
        (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ ∧
      IsNArmStationaryJointDist N P B
        (ftvaRealJointDist (inducedSingleArmPolicy yOpt)
          (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ) ∧
      ∀ μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsNArmStationaryJointDist N P B μOpt →
          nArmAverageReward N r μOpt -
              ftvaAverageReward r (inducedSingleArmPolicy yOpt)
                (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ ≤
            maxAbsReward r *
              maxMeanSyncTime hU.isMDPTransitionKernel
                (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg) /
              Real.sqrt (N : ℝ) := by
  let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg
  have hBN : B ≤ N := budget_le_arms_of_activeRate
    (isProbDist_inducedStateDist hyOpt.isSingleArmLPFeasible) hπOpt
    (sum_inducedStateDist_mul_inducedSingleArmPolicy_one hyOpt.isSingleArmLPFeasible) hB
  have hsel :
      ∀ s sHat : Fin N → S, ∀ aHat, IsFTVAActionSelection B aHat (ftvaActionSelect B aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  obtain ⟨μ, hμ⟩ := exists_isFTVAStationaryDist_policyStationary hU.isMDPTransitionKernel hπOpt
    (hU.isUnichain_stochastic hπOpt) (fun _ _ aHat ↦ ftvaActionSelect B aHat)
  refine ⟨μ, hμ, isNArmStationaryJointDist_ftvaRealJointDist hU.isMDPTransitionKernel hπOpt
    hsel hμ, fun μOpt hμOpt ↦ ?_⟩
  obtain ⟨h1, h2⟩ := nArmAverageReward_sub_ftvaAverageReward_le_of_isSingleArmLPOptimal hN r hU
    hB hyOpt hSA hsel hμ hμOpt
  exact h1.trans h2

/-- Conversion loss bound for any feasible single-arm LP occupancy `y` without `IsUnichainMDP P`. -/
theorem singleArmLPObj_sub_ftvaAverageReward_le_without_unichain {N B : ℕ} (hN : 0 < N)
    (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P) {α : ℝ}
    (hB : (B : ℝ) = α * (N : ℝ)) {y : S × Fin 2 → ℝ} (hy : IsSingleArmLPFeasible P α y)
    (hSA : HasFiniteSyncTime hP (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg))
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsFTVAStationaryDist P (inducedSingleArmPolicy y) (inducedStateDist y) sel μ) :
    singleArmLPObj r y - ftvaAverageReward r (inducedSingleArmPolicy y) sel μ ≤
      maxAbsReward r *
        maxMeanSyncTime hP (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg) /
        Real.sqrt (N : ℝ) := by
  rw [← singleArmRewardWithInit_inducedSingleArmPolicy r hy]
  exact singleArmRewardWithInit_sub_ftvaAverageReward_le_div_sqrt hN r hSA
    (isProbDist_inducedStateDist hy)
    (sum_inducedStateDist_mul_inducedSingleArmPolicy_one hy) hB hsel hμ

/-- Optimality gap bound without `IsUnichainMDP P`, initializing virtual states from
`inducedStateDist yOpt`. -/
theorem nArmAverageReward_sub_ftvaAverageReward_le_without_unichain {N B : ℕ} (hN : 0 < N)
    (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P) {α : ℝ}
    (hB : (B : ℝ) = α * (N : ℝ)) {yOpt : S × Fin 2 → ℝ}
    (hyOpt : IsSingleArmLPOptimal P r α yOpt)
    (hSA : HasFiniteSyncTime hP
      (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg))
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsFTVAStationaryDist P (inducedSingleArmPolicy yOpt) (inducedStateDist yOpt) sel μ)
    {μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ}
    (hμOpt : IsNArmStationaryJointDist N P B μOpt) :
    nArmAverageReward N r μOpt - ftvaAverageReward r (inducedSingleArmPolicy yOpt) sel μ ≤
        singleArmRewardWithInit r (inducedSingleArmPolicy yOpt) (inducedStateDist yOpt) -
          ftvaAverageReward r (inducedSingleArmPolicy yOpt) sel μ ∧
      singleArmRewardWithInit r (inducedSingleArmPolicy yOpt) (inducedStateDist yOpt) -
          ftvaAverageReward r (inducedSingleArmPolicy yOpt) sel μ ≤
        maxAbsReward r *
          maxMeanSyncTime hP
            (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg) /
          Real.sqrt (N : ℝ) := by
  refine ⟨?_, singleArmRewardWithInit_sub_ftvaAverageReward_le_div_sqrt hN r hSA
    (isProbDist_inducedStateDist hyOpt.isSingleArmLPFeasible)
    (sum_inducedStateDist_mul_inducedSingleArmPolicy_one hyOpt.isSingleArmLPFeasible) hB hsel hμ⟩
  have hrel := nArmAverageReward_le_singleArmLPObj_of_isSingleArmLPOptimal hN hB hμOpt hyOpt
  rw [← singleArmRewardWithInit_inducedSingleArmPolicy r hyOpt.isSingleArmLPFeasible] at hrel
  linarith

/-- Stationary existence from any deterministic initial real state vector `s₀ : Fin N → S` without
`IsUnichainMDP P`, achieving the $O(1/\sqrt{N})$ optimality gap. -/
theorem exists_ftvaStationaryDist_of_realInit_without_unichain {N B : ℕ} (hN : 0 < N)
    (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P) {α : ℝ}
    (hB : (B : ℝ) = α * (N : ℝ)) {yOpt : S × Fin 2 → ℝ}
    (hyOpt : IsSingleArmLPOptimal P r α yOpt)
    (hSA : HasFiniteSyncTime hP
      (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg))
    (s₀ : Fin N → S) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ,
      IsFTVAStationaryDist P (inducedSingleArmPolicy yOpt) (inducedStateDist yOpt)
        (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ ∧
      IsNArmStationaryJointDist N P B
        (ftvaRealJointDist (inducedSingleArmPolicy yOpt)
          (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ) ∧
      ∀ μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsNArmStationaryJointDist N P B μOpt →
          nArmAverageReward N r μOpt -
              ftvaAverageReward r (inducedSingleArmPolicy yOpt)
                (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ ≤
            maxAbsReward r *
              maxMeanSyncTime hP
                (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg) /
              Real.sqrt (N : ℝ) := by
  let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg
  have hBN : B ≤ N := budget_le_arms_of_activeRate
    (isProbDist_inducedStateDist hyOpt.isSingleArmLPFeasible) hπOpt
    (sum_inducedStateDist_mul_inducedSingleArmPolicy_one hyOpt.isSingleArmLPFeasible) hB
  have hsel :
      ∀ s sHat : Fin N → S, ∀ aHat, IsFTVAActionSelection B aHat (ftvaActionSelect B aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  obtain ⟨μ, hμ⟩ := exists_isFTVAStationaryDist_of_realInit hP hπOpt
    (isProbDist_inducedStateDist hyOpt.isSingleArmLPFeasible)
    (isStationaryMeasure_inducedStateDist hyOpt.isSingleArmLPFeasible)
    (fun _ _ aHat ↦ ftvaActionSelect B aHat) s₀
  refine ⟨μ, hμ, isNArmStationaryJointDist_ftvaRealJointDist hP hπOpt hsel hμ,
    fun μOpt hμOpt ↦ ?_⟩
  obtain ⟨h1, h2⟩ := nArmAverageReward_sub_ftvaAverageReward_le_without_unichain hN r hP hB
    hyOpt hSA hsel hμ hμOpt
  exact h1.trans h2

end OptimalityAndUnichainRelaxation

end Papers.arxiv_2306_00196
