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

public import Papers.arxiv_2308_00281.StageSchedule
public import Papers.arxiv_2308_00281.Chernoff

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sample-Average LP Concentration (Lemma 3.3)

Proves **Lemma 3.3** of Zhang and Cheung (`arXiv:2308.00281`): for any
`\eta \in (0, 1)` and active stage `r < S.l`, under `d_i \le T` and
`3 \log(1 / \eta) / \epsilon \le \gamma`, the conservative sample-average LP value
`\lambda^{(r)} = \mu^{(r)*} / (1 + \epsilon_x^{(r-1)})` satisfies
`\tilde{\lambda}^* (1 - 3 \epsilon_x^{(r-1)}) \le \lambda^{(r)} \le \tilde{\lambda}^*`
with probability at least `1 - 2 \eta`.

## Main declarations

- `stageLambda_concentration`: **Lemma 3.3**.

## Source correspondence

- `ieee_revision.tex`:
  - `\label{olem:3.3}` (lines 232–238, 642–739): `stageLambda_concentration`.

## Formalization Notes

- Proof of Lemma 3.3 (line 648) replaces `a_{ijk}` by `a_{\max}` while keeping
  `\mathbb{E}[\sum Z_t] \le \gamma / (d_i (1 + \epsilon_x))`, which fails when `a_{ijk} = 0`; we
  normalize `Z_t` directly by `a_{ijk}` (`B = a_{\max}`), preserving the exact mean bound.
- Proof of Lemma 3.3 (line 727) invokes `\epsilon_x^{(r)} \ge \epsilon` uniformly for all `r`,
  which fails for large `\gamma`; we derive the large-deviation rate directly from
  `t^{(r-1)} \gamma \epsilon_x / T = \sqrt{4 (t^{(r-1)} / T) \gamma \log(2|\mathcal{I}|/\eta)}`
  without assuming `\epsilon_x^{(r)} \ge \epsilon`.
-/

public section

namespace Papers.arxiv_2308_00281

open LinearProgramming MeasureTheory ProbabilityTheory

section SampleAverageConcentration

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (E : ι → Set Ω) :
    P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma stageEmpirical_weighted_sum_eq {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} [DecidableEq J] (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l) (f : J → ℝ) (ω : Ω) :
    ∑ j : J, stageEmpiricalProb inst S hr ω j * f j =
      (∑ t : Fin (S.prevLen r), f (inst.arrival (S.prevTime hr t) ω)) / (S.prevLen r : ℝ) := by
  simp_rw [stageEmpiricalProb_def, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single (inst.arrival (S.prevTime hr t) ω)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma measurable_stageArrival_comp {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l) (f : J → ℝ)
    (t : Fin (S.prevLen r)) :
    Measurable (fun ω ↦ f (inst.arrival (S.prevTime hr t) ω)) := by
  classical
  have heq : (fun ω ↦ f (inst.arrival (S.prevTime hr t) ω)) =
      fun ω ↦ ∑ j : J, if inst.arrival (S.prevTime hr t) ω = j then f j else 0 := by
    ext ω
    rw [Finset.sum_eq_single (inst.arrival (S.prevTime hr t) ω)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact Measurable.ite (inst.arrival_meas (S.prevTime hr t) (measurableSet_singleton j))
    measurable_const measurable_const

private lemma integral_stageArrival_comp {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l) (f : J → ℝ)
    (t : Fin (S.prevLen r)) :
    P[fun ω ↦ f (inst.arrival (S.prevTime hr t) ω)] = ∑ j : J, M.p j * f j := by
  classical
  have hP : IsProbabilityMeasure P := inst.hP
  have heq : (fun ω ↦ f (inst.arrival (S.prevTime hr t) ω)) =
      fun ω ↦ ∑ j : J, Set.indicator (inst.arrival (S.prevTime hr t) ⁻¹' {j})
        (fun _ ↦ f j) ω := by
    ext ω
    rw [Finset.sum_eq_single (inst.arrival (S.prevTime hr t) ω)]
    · simp
    · intro j _ hj
      have hnot : ω ∉ inst.arrival (S.prevTime hr t) ⁻¹' {j} := by
        simp [Set.mem_preimage, Ne.symm hj]
      simp [Set.indicator_of_notMem hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_const (f j)).indicator
      (inst.arrival_meas (S.prevTime hr t) (measurableSet_singleton j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const (f j)
    (inst.arrival_meas (S.prevTime hr t) (measurableSet_singleton j)), smul_eq_mul]
  congr 1
  exact inst.arrival_law (S.prevTime hr t) j

private lemma iIndepFun_stageArrival_comp {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l) (f : J → ℝ) :
    iIndepFun (fun (t : Fin (S.prevLen r)) (ω : Ω) ↦
      f (inst.arrival (S.prevTime hr t) ω)) P := by
  classical
  have hind : iIndepFun (fun t : Fin (S.prevLen r) ↦ inst.arrival (S.prevTime hr t)) P :=
    inst.arrival_indep.precomp (S.prevTime_injective hr)
  have hf_meas : Measurable f := by
    have heq : f = fun x ↦ ∑ j : J, if x = j then f j else 0 := by
      ext x
      rw [Finset.sum_eq_single x]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact Measurable.ite (measurableSet_singleton j) measurable_const measurable_const
  exact hind.comp (fun _ ↦ f) (fun _ ↦ hf_meas)

private lemma lprss_weak_duality_of_dual_feasible
    (M : ReusableResourceModel Ir Ic J K) {q : J → ℝ} (hq : IsProbDist q)
    {α : Ic → ℝ} {β : J → ℝ} {ρ : Ir → ℝ}
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ j, 0 ≤ β j) (hρ_nn : ∀ i, 0 ≤ ρ i)
    (hρ_sum : ∑ i, ρ i = 1)
    (hrow_dual : ∀ j k, ∑ i : Ir, M.w i j k * ρ i ≤
      β j + ∑ i : Ic, M.a i j k * M.d i * α i) :
    lprssOptVal M q ≤ ∑ j : J, q j * β j + ∑ i : Ic, M.c i * α i := by
  rw [lprssOptVal_def]
  refine csSup_le ⟨0, _, zero_isLPRSSFeasible M q⟩ fun mu ⟨x, hx⟩ ↦ ?_
  rw [isLPRSSFeasible_iff] at hx
  calc mu = mu * ∑ i : Ir, ρ i := by rw [hρ_sum, mul_one]
    _ = ∑ i : Ir, ρ i * mu := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i : Ir, ρ i * ∑ j : J, ∑ k : K, q j * M.w i j k * x j k := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx.1 i) (hρ_nn i)
    _ = ∑ j : J, ∑ k : K, (∑ i : Ir, q j * M.w i j k * ρ i) * x j k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ j : J, ∑ k : K,
          (q j * β j + ∑ i : Ic, q j * M.a i j k * M.d i * α i) * x j k := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        have hrow_q : ∑ i : Ir, q j * M.w i j k * ρ i ≤
            q j * β j + ∑ i : Ic, q j * M.a i j k * M.d i * α i := by
          have h := mul_le_mul_of_nonneg_left (hrow_dual j k) (hq.nonneg j)
          have h1 : q j * ∑ i : Ir, M.w i j k * ρ i =
              ∑ i : Ir, q j * M.w i j k * ρ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          have h2 : q j * (β j + ∑ i : Ic, M.a i j k * M.d i * α i) =
              q j * β j + ∑ i : Ic, q j * M.a i j k * M.d i * α i := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rwa [h1, h2] at h
        exact mul_le_mul_of_nonneg_right hrow_q (hx.2.2.2 j k)
    _ = ∑ j : J, β j * (q j * ∑ k : K, x j k) +
          ∑ i : Ic, α i * ∑ j : J, ∑ k : K, q j * M.a i j k * M.d i * x j k := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        · simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          have hswap1 :
              ∑ y : K, ∑ x_1 : J, ∑ i : Ic,
                q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y =
              ∑ y : K, ∑ i : Ic, ∑ x_1 : J,
                q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          have hswap2 :
              ∑ y : K, ∑ i : Ic, ∑ x_1 : J,
                q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y =
              ∑ i : Ic, ∑ y : K, ∑ x_1 : J,
                q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y :=
            Finset.sum_comm
          have hswap3 :
              ∑ i : Ic, ∑ y : K, ∑ x_1 : J,
                q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y =
              ∑ i : Ic, ∑ x_1 : J, ∑ y : K,
                q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [hswap1, hswap2, hswap3]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ j : J, β j * (q j * 1) + ∑ i : Ic, α i * M.c i := by
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hx.2.2.1 j) (hq.nonneg j)) (hβ_nn j)
        · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx.2.1 i) (hα_nn i)
    _ = ∑ j : J, q j * β j + ∑ i : Ic, M.c i * α i := by
        congr 1
        · refine Finset.sum_congr rfl fun _ _ ↦ by ring
        · refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_bennettRate_le_mul_bennettRate {ex δ' mCap μZ : ℝ}
    (hex : 0 < ex) (hδ' : ex ≤ δ') (hmCap : 0 < mCap)
    (hμZ_le : μZ ≤ mCap) (hU : (1 + δ') * μZ = (1 + ex) * mCap) :
    mCap * bennettRate ex ≤ μZ * bennettRate δ' := by
  have hδ'_pos : 0 < δ' := lt_of_lt_of_le hex hδ'
  have h1ex : -1 < ex := by linarith
  have hδ'_nonneg : 0 ≤ δ' := hδ'_pos.le
  have h1 := mul_sub_bennettPhi_le_bennettRate hδ'_nonneg (Real.log (1 + ex))
  have h2 := mul_sub_bennettPhi_log_one_add h1ex
  have h3 := bennettPhi_nonneg (Real.log (1 + ex))
  have hrate_ratio : δ' * bennettRate ex ≤ ex * bennettRate δ' := by nlinarith
  have hm_le : mCap * ex ≤ μZ * δ' := by nlinarith
  have hbr_nn : 0 ≤ bennettRate δ' := bennettRate_nonneg hδ'_nonneg
  have hprod : δ' * (mCap * bennettRate ex) ≤ δ' * (μZ * bennettRate δ') := by
    calc δ' * (mCap * bennettRate ex)
        = mCap * (δ' * bennettRate ex) := by ring
      _ ≤ mCap * (ex * bennettRate δ') := mul_le_mul_of_nonneg_left hrate_ratio hmCap.le
      _ = (mCap * ex) * bennettRate δ' := by ring
      _ ≤ (μZ * δ') * bennettRate δ' := mul_le_mul_of_nonneg_right hm_le hbr_nn
      _ = δ' * (μZ * bennettRate δ') := by ring
  exact le_of_mul_le_mul_left hprod hδ'_pos

private lemma stageLambda_lower_bad_prob [Nonempty Ir] [Nonempty Ic]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω} [DecidableEq J]
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {r : ℕ} (hr : r < S.l)
    (hdT : ∀ i : Ic, M.d i ≤ (M.T : ℝ))
    (hγ_scale : 3 * Real.log (1 / η) / S.eps ≤ gammaParam M) :
    ∃ BadA : Set Ω, MeasurableSet BadA ∧ P.real BadA ≤ η ∧
      ∀ ω ∉ BadA,
        lpssOptVal M * (1 - 3 * epsX M S η r) ≤
          stageLambda M S η r (stageEmpiricalProb inst S hr ω) := by
  classical
  have hP : IsProbabilityMeasure P := inst.hP
  have hlog_eta_pos : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη0).mpr hη1)
  have hγ_pos : 0 < gammaParam M :=
    lt_of_lt_of_le (div_pos (mul_pos (by positivity) hlog_eta_pos) S.eps_pos) hγ_scale
  have hT_pos : (0 : ℝ) < M.T := Nat.cast_pos.mpr M.hT
  have hlpss_pos : 0 < lpssOptVal M := by
    have h1 := gammaParam_le_mul_lpssOptVal M
    have h2 : 0 < (M.T : ℝ) * lpssOptVal M / M.wMax := lt_of_lt_of_le hγ_pos h1
    have h3 : 0 < (M.T : ℝ) * lpssOptVal M := (div_pos_iff_of_pos_right M.hwMax).mp h2
    exact pos_of_mul_pos_right h3 hT_pos.le
  set Ncard : ℝ := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
  have hN_ge_two : (2 : ℝ) ≤ Ncard := by
    have hIr : 1 ≤ Fintype.card Ir := Fintype.card_pos
    have hIc : 1 ≤ Fintype.card Ic := Fintype.card_pos
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic := by omega
    dsimp only [Ncard]
    exact_mod_cast this
  have h2N_gt_one : 1 < 2 * Ncard / η := by
    rw [one_lt_div hη0]
    linarith
  have hlog_I_pos : 0 < Real.log (2 * Ncard / η) := Real.log_pos h2N_gt_one
  set n : ℕ := S.prevLen r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (S.prevLen_pos r)
  set ex : ℝ := epsX M S η r
  have hex_nonneg : 0 ≤ ex := epsX_nonneg M S η r
  have hex_sq : ex ^ 2 = 4 * (M.T : ℝ) * Real.log (2 * Ncard / η) / ((n : ℝ) * gammaParam M) := by
    dsimp only [ex]
    rw [epsX_def]
    exact Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hT_pos.le)
      hlog_I_pos.le) (mul_nonneg hn_pos.le hγ_pos.le))
  have hex_pos : 0 < ex := by
    dsimp only [ex]
    rw [epsX_def]
    exact Real.sqrt_pos.mpr
      (div_pos (mul_pos (mul_pos (by positivity) hT_pos) hlog_I_pos) (mul_pos hn_pos hγ_pos))
  have h1ex_pos : 0 < 1 + ex := by linarith
  have hxStar := Classical.choose_spec (exists_lpssOptimal M)
  set xStar := Classical.choose (exists_lpssOptimal M)
  rw [isLPSSFeasible_iff] at hxStar
  let BadRew (i : Ir) : Set Ω :=
    {ω | ∑ j : J, stageEmpiricalProb inst S hr ω j *
      (∑ k : K, M.w i j k * (xStar j k / (1 + ex))) ≤
      lpssOptVal M * (1 - ex) / (1 + ex)}
  let BadCap (i : Ic) : Set Ω :=
    {ω | M.c i < ∑ j : J, stageEmpiricalProb inst S hr ω j *
      (∑ k : K, M.a i j k * M.d i * (xStar j k / (1 + ex)))}
  let BadA : Set Ω :=
    if ex < 1 / 3 then (⋃ i : Ir, BadRew i) ∪ (⋃ i : Ic, BadCap i) else ∅
  refine ⟨BadA, ?_, ?_, ?_⟩
  · dsimp only [BadA]
    split_ifs with hex_lt
    · refine MeasurableSet.union ?_ ?_
      · refine MeasurableSet.iUnion fun i ↦ ?_
        let f : J → ℝ := fun j ↦ ∑ k : K, M.w i j k * (xStar j k / (1 + ex))
        have heq : BadRew i = {ω | (∑ t : Fin n, f (inst.arrival (S.prevTime hr t) ω)) / (n : ℝ) ≤
            lpssOptVal M * (1 - ex) / (1 + ex)} := by
          ext ω
          simp only [BadRew, Set.mem_ofPred_eq, stageEmpirical_weighted_sum_eq]
          dsimp only [f]
          exact Iff.rfl
        rw [heq]
        exact measurableSet_Iic.preimage
          ((Finset.measurable_sum Finset.univ fun t _ ↦
            measurable_stageArrival_comp inst S hr f t).div_const _)
      · refine MeasurableSet.iUnion fun i ↦ ?_
        let f : J → ℝ := fun j ↦ ∑ k : K, M.a i j k * M.d i * (xStar j k / (1 + ex))
        have heq : BadCap i = {ω | M.c i <
            (∑ t : Fin n, f (inst.arrival (S.prevTime hr t) ω)) / (n : ℝ)} := by
          ext ω
          simp only [BadCap, Set.mem_ofPred_eq, stageEmpirical_weighted_sum_eq]
          dsimp only [f]
          exact Iff.rfl
        rw [heq]
        exact measurableSet_Ioi.preimage
          ((Finset.measurable_sum Finset.univ fun t _ ↦
            measurable_stageArrival_comp inst S hr f t).div_const _)
    · exact MeasurableSet.empty
  · dsimp only [BadA]
    split_ifs with hex_lt
    · have hRew_each : ∀ i : Ir, P.real (BadRew i) ≤ η / (2 * Ncard) := by
        intro i
        let f : J → ℝ := fun j ↦ ∑ k : K, M.w i j k * (xStar j k / (1 + ex))
        have hf_bounds : ∀ j : J, 0 ≤ f j ∧ f j ≤ M.wMax / (1 + ex) := by
          intro j
          refine ⟨Finset.sum_nonneg fun k _ ↦
            mul_nonneg (M.hw_nonneg i j k) (div_nonneg (hxStar.2.2.2 j k) h1ex_pos.le), ?_⟩
          calc ∑ k : K, M.w i j k * (xStar j k / (1 + ex))
              ≤ ∑ k : K, (M.wMax / (1 + ex)) * xStar j k := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have : M.w i j k * (xStar j k / (1 + ex)) =
                    (M.w i j k / (1 + ex)) * xStar j k := by ring
                rw [this]
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (M.hw_le i j k) h1ex_pos.le) (hxStar.2.2.2 j k)
            _ = (M.wMax / (1 + ex)) * ∑ k : K, xStar j k := by rw [← Finset.mul_sum]
            _ ≤ (M.wMax / (1 + ex)) * 1 :=
                mul_le_mul_of_nonneg_left (hxStar.2.2.1 j) (div_nonneg M.hwMax.le h1ex_pos.le)
            _ = M.wMax / (1 + ex) := mul_one _
        let Y : Fin n → Ω → ℝ := fun t ω ↦ f (inst.arrival (S.prevTime hr t) ω)
        have hY_indep : iIndepFun Y P := iIndepFun_stageArrival_comp inst S hr f
        have hY_meas : ∀ t ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Y t) P :=
          fun t _ ↦ (measurable_stageArrival_comp inst S hr f t).aemeasurable
        have hY_Icc : ∀ t ∈ (Finset.univ : Finset (Fin n)),
            ∀ᵐ ω ∂P, Y t ω ∈ Set.Icc (0 : ℝ) (M.wMax / (1 + ex)) :=
          fun t _ ↦ Filter.Eventually.of_forall fun ω ↦ hf_bounds _
        have hmean_each : ∀ t : Fin n, P[Y t] = ∑ j : J, M.p j * f j :=
          fun t ↦ integral_stageArrival_comp inst S hr f t
        have hmean_ge : lpssOptVal M / (1 + ex) ≤ ∑ j : J, M.p j * f j := by
          calc lpssOptVal M / (1 + ex)
              ≤ (∑ j : J, ∑ k : K, M.p j * M.w i j k * xStar j k) / (1 + ex) :=
                div_le_div_of_nonneg_right (hxStar.1 i) h1ex_pos.le
            _ = ∑ j : J, M.p j * f j := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                dsimp only [f]
                rw [Finset.sum_div, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
        set μY : ℝ := ∑ t : Fin n, P[Y t]
        have hμY_eq : μY = (n : ℝ) * ∑ j : J, M.p j * f j := by
          simp only [μY, hmean_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        have hμY_ge : (n : ℝ) * (lpssOptVal M / (1 + ex)) ≤ μY := by
          rw [hμY_eq]
          exact mul_le_mul_of_nonneg_left hmean_ge hn_pos.le
        have hμY_pos : 0 < μY :=
          lt_of_lt_of_le (mul_pos hn_pos (div_pos hlpss_pos h1ex_pos)) hμY_ge
        set δ' : ℝ := 1 - (n : ℝ) * (lpssOptVal M * (1 - ex) / (1 + ex)) / μY
        have hδ'_ge : ex ≤ δ' := by
          dsimp only [δ']
          have h1 : (n : ℝ) * (lpssOptVal M * (1 - ex) / (1 + ex)) =
              (1 - ex) * ((n : ℝ) * (lpssOptVal M / (1 + ex))) := by ring
          rw [h1, le_sub_iff_add_le, add_comm]
          rw [← le_sub_iff_add_le, div_le_iff₀ hμY_pos]
          exact mul_le_mul_of_nonneg_left hμY_ge (by linarith)
        have hδ'_nonneg : 0 ≤ δ' := hex_nonneg.trans hδ'_ge
        have htail := chernoff_lower_tail_of_mem_Icc hY_indep
          (div_pos M.hwMax h1ex_pos) hδ'_nonneg hY_meas hY_Icc
        have hthr_eq : (1 - δ') * μY = (n : ℝ) * (lpssOptVal M * (1 - ex) / (1 + ex)) := by
          dsimp only [δ']
          rw [sub_sub_cancel, div_mul_cancel₀ _ hμY_pos.ne']
        have hsub : BadRew i ⊆ {ω | ∑ t : Fin n, Y t ω ≤ (1 - δ') * μY} := by
          intro ω hω
          simp only [BadRew, Set.mem_ofPred_eq, stageEmpirical_weighted_sum_eq] at hω ⊢
          rw [hthr_eq]
          exact (div_le_iff₀ hn_pos).mp hω |>.trans_eq (mul_comm _ _)
        have hexp_le : Real.exp (-(δ' ^ 2 * μY) / (2 * (M.wMax / (1 + ex)))) ≤
            η / (2 * Ncard) := by
          have hnum : ex ^ 2 * ((n : ℝ) * (lpssOptVal M / (1 + ex))) ≤ δ' ^ 2 * μY :=
            mul_le_mul (pow_le_pow_left₀ hex_nonneg hδ'_ge 2) hμY_ge
              (mul_nonneg hn_pos.le (div_nonneg hlpss_pos.le h1ex_pos.le))
              (sq_nonneg δ')
          have hden_pos : 0 < 2 * (M.wMax / (1 + ex)) :=
            mul_pos (by norm_num) (div_pos M.hwMax h1ex_pos)
          have hrate_ge : Real.log (2 * Ncard / η) ≤
              δ' ^ 2 * μY / (2 * (M.wMax / (1 + ex))) := by
            calc Real.log (2 * Ncard / η)
                ≤ 2 * Real.log (2 * Ncard / η) := by linarith
              _ = (4 * (M.T : ℝ) * Real.log (2 * Ncard / η) / ((n : ℝ) * gammaParam M)) *
                    ((n : ℝ) * gammaParam M) / (2 * (M.T : ℝ)) := by
                  field_simp [hn_pos.ne', hγ_pos.ne', hT_pos.ne']
                  ring
              _ = ex ^ 2 * ((n : ℝ) * gammaParam M) / (2 * (M.T : ℝ)) := by rw [hex_sq]
              _ ≤ ex ^ 2 * ((n : ℝ) * ((M.T : ℝ) * lpssOptVal M / M.wMax)) / (2 * (M.T : ℝ)) := by
                  gcongr
                  exact gammaParam_le_mul_lpssOptVal M
              _ = ex ^ 2 * ((n : ℝ) * (lpssOptVal M / (1 + ex))) /
                    (2 * (M.wMax / (1 + ex))) := by
                  field_simp [M.hwMax.ne', hT_pos.ne', h1ex_pos.ne']
              _ ≤ δ' ^ 2 * μY / (2 * (M.wMax / (1 + ex))) :=
                  div_le_div_of_nonneg_right hnum hden_pos.le
          have hneg_le : -(δ' ^ 2 * μY) / (2 * (M.wMax / (1 + ex))) ≤
              Real.log (η / (2 * Ncard)) := by
            have hlog_inv : Real.log (η / (2 * Ncard)) = -Real.log (2 * Ncard / η) := by
              rw [← Real.log_inv, inv_div]
            rw [hlog_inv]
            have : -(δ' ^ 2 * μY) / (2 * (M.wMax / (1 + ex))) =
                -(δ' ^ 2 * μY / (2 * (M.wMax / (1 + ex)))) := by ring
            linarith
          exact (Real.exp_le_exp.mpr hneg_le).trans_eq
            (Real.exp_log (div_pos hη0 (by positivity)))
        exact (measureReal_mono hsub).trans (htail.trans hexp_le)
      have hCap_each : ∀ i : Ic, P.real (BadCap i) ≤ η / (2 * Ncard) := by
        intro i
        let g : J → ℝ := fun j ↦ ∑ k : K, M.a i j k * (xStar j k / (1 + ex))
        have hg_bounds : ∀ j : J, 0 ≤ g j ∧ g j ≤ M.aMax / (1 + ex) := by
          intro j
          refine ⟨Finset.sum_nonneg fun k _ ↦
            mul_nonneg (M.ha_nonneg i j k) (div_nonneg (hxStar.2.2.2 j k) h1ex_pos.le), ?_⟩
          calc ∑ k : K, M.a i j k * (xStar j k / (1 + ex))
              ≤ ∑ k : K, (M.aMax / (1 + ex)) * xStar j k := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have : M.a i j k * (xStar j k / (1 + ex)) =
                    (M.a i j k / (1 + ex)) * xStar j k := by ring
                rw [this]
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (M.ha_le i j k) h1ex_pos.le) (hxStar.2.2.2 j k)
            _ = (M.aMax / (1 + ex)) * ∑ k : K, xStar j k := by rw [← Finset.mul_sum]
            _ ≤ (M.aMax / (1 + ex)) * 1 :=
                mul_le_mul_of_nonneg_left (hxStar.2.2.1 j) (div_nonneg M.haMax.le h1ex_pos.le)
            _ = M.aMax / (1 + ex) := mul_one _
        let Z : Fin n → Ω → ℝ := fun t ω ↦ g (inst.arrival (S.prevTime hr t) ω)
        have hZ_indep : iIndepFun Z P := iIndepFun_stageArrival_comp inst S hr g
        have hZ_meas : ∀ t ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Z t) P :=
          fun t _ ↦ (measurable_stageArrival_comp inst S hr g t).aemeasurable
        have hZ_Icc : ∀ t ∈ (Finset.univ : Finset (Fin n)),
            ∀ᵐ ω ∂P, Z t ω ∈ Set.Icc (0 : ℝ) (M.aMax / (1 + ex)) :=
          fun t _ ↦ Filter.Eventually.of_forall fun ω ↦ hg_bounds _
        have hmean_each : ∀ t : Fin n, P[Z t] = ∑ j : J, M.p j * g j :=
          fun t ↦ integral_stageArrival_comp inst S hr g t
        have hmean_le : ∑ j : J, M.p j * g j ≤ M.c i / (M.d i * (1 + ex)) := by
          have hd_pos : 0 < M.d i := M.hd_pos i
          have h1 : (∑ j : J, M.p j * g j) * (M.d i * (1 + ex)) ≤ M.c i := by
            calc (∑ j : J, M.p j * g j) * (M.d i * (1 + ex))
                = ∑ j : J, ∑ k : K, M.p j * M.a i j k * M.d i * xStar j k := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  dsimp only [g]
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  field_simp [h1ex_pos.ne']
              _ ≤ M.c i := hxStar.2.1 i
          exact (le_div_iff₀ (mul_pos hd_pos h1ex_pos)).mpr h1
        set μZ : ℝ := ∑ t : Fin n, P[Z t]
        have hμZ_eq : μZ = (n : ℝ) * ∑ j : J, M.p j * g j := by
          simp only [μZ, hmean_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        have hμZ_nonneg : 0 ≤ μZ := by
          rw [hμZ_eq]
          exact mul_nonneg hn_pos.le
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.hp.nonneg j) (hg_bounds j).1)
        set mCap : ℝ := (n : ℝ) * (M.c i / (M.d i * (1 + ex)))
        have hmCap_pos : 0 < mCap :=
          mul_pos hn_pos (div_pos (M.hc_pos i) (mul_pos (M.hd_pos i) h1ex_pos))
        have hμZ_le : μZ ≤ mCap := by
          rw [hμZ_eq]
          exact mul_le_mul_of_nonneg_left hmean_le hn_pos.le
        set U : ℝ := (1 + ex) * mCap
        have hU_eq : U = (n : ℝ) * (M.c i / M.d i) := by
          dsimp only [U, mCap]
          field_simp [h1ex_pos.ne']
        have hsub : BadCap i ⊆ {ω | U ≤ ∑ t : Fin n, Z t ω} := by
          intro ω hω
          simp only [BadCap, Set.mem_ofPred_eq] at hω
          have hrew : ∑ j : J, stageEmpiricalProb inst S hr ω j *
              (∑ k : K, M.a i j k * M.d i * (xStar j k / (1 + ex))) =
              ((∑ t : Fin n, Z t ω) / (n : ℝ)) * M.d i := by
            calc ∑ j : J, stageEmpiricalProb inst S hr ω j *
                    (∑ k : K, M.a i j k * M.d i * (xStar j k / (1 + ex)))
                = ∑ j : J, stageEmpiricalProb inst S hr ω j * (g j * M.d i) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  refine congrArg (stageEmpiricalProb inst S hr ω j * ·) ?_
                  dsimp only [g]
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ ↦ by ring
              _ = (∑ j : J, stageEmpiricalProb inst S hr ω j * g j) * M.d i := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ ↦ by ring
              _ = ((∑ t : Fin n, Z t ω) / (n : ℝ)) * M.d i := by
                  rw [stageEmpirical_weighted_sum_eq inst S hr g ω]
          rw [hrew] at hω
          have h1 : M.c i / M.d i < (∑ t : Fin n, Z t ω) / (n : ℝ) :=
            (div_lt_iff₀ (M.hd_pos i)).mpr hω
          have h2 : (M.c i / M.d i) * (n : ℝ) < ∑ t : Fin n, Z t ω := by
            rwa [lt_div_iff₀ hn_pos] at h1
          rw [hU_eq, mul_comm]
          exact h2.le
        rcases hμZ_nonneg.eq_or_lt with hμZ0 | hμZ_pos
        · have haeZ : ∀ᵐ ω ∂P, ∑ t : Fin n, Z t ω = 0 := by
            have hae_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ t : Fin n, Z t ω := by
              filter_upwards [(Filter.eventually_all_finset Finset.univ).2 hZ_Icc] with ω hω
              exact Finset.sum_nonneg fun t _ ↦ (hω t (Finset.mem_univ t)).1
            have hZint : ∀ t ∈ (Finset.univ : Finset (Fin n)), Integrable (Z t) P :=
              fun t ht ↦ Integrable.of_mem_Icc 0 (M.aMax / (1 + ex)) (hZ_meas t ht) (hZ_Icc t ht)
            have hint0 : P[fun ω ↦ ∑ t : Fin n, Z t ω] = 0 := by
              rw [integral_finsetSum Finset.univ hZint]
              exact hμZ0.symm
            exact (integral_eq_zero_iff_of_nonneg_ae hae_nn
              (integrable_finsetSum Finset.univ hZint)).mp hint0
          have hnull : P.real (BadCap i) = 0 := by
            rw [measureReal_def]
            have hm0 : P (BadCap i) = 0 := by
              refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 haeZ)
              have hUω := hsub hω
              simp only [Set.mem_ofPred_eq] at hUω ⊢
              linarith [show 0 < U from mul_pos h1ex_pos hmCap_pos]
            simp [hm0]
          rw [hnull]
          exact div_nonneg hη0.le (by positivity)
        · set δ' : ℝ := U / μZ - 1
          have hδ'_ge : ex ≤ δ' := by
            dsimp only [δ', U]
            have : (1 + ex) * mCap / μZ - 1 ≥ (1 + ex) * μZ / μZ - 1 := by
              gcongr
            rw [mul_div_cancel_right₀ _ hμZ_pos.ne', add_sub_cancel_left] at this
            exact this
          have hδ'_nonneg : 0 ≤ δ' := hex_nonneg.trans hδ'_ge
          have h1δ'_eq : (1 + δ') * μZ = U := by
            dsimp only [δ']
            rw [add_sub_cancel, div_mul_cancel₀ _ hμZ_pos.ne']
          have htail := chernoff_upper_tail_bennett_of_mem_Icc hZ_indep
            (div_pos M.haMax h1ex_pos) hδ'_nonneg hZ_meas hZ_Icc
          have hrate_mono : mCap * bennettRate ex ≤ μZ * bennettRate δ' :=
            mul_bennettRate_le_mul_bennettRate hex_pos hδ'_ge hmCap_pos hμZ_le h1δ'_eq
          have hbern : ex ^ 2 / (2 + 2 * ex / 3) ≤ bennettRate ex := by
            have h := bernstein_rate_le_bennettRate hex_nonneg
            have halg : ex ^ 2 / (2 * (1 + ex / 3)) = ex ^ 2 / (2 + 2 * ex / 3) := by ring
            rwa [halg] at h
          have hbern4 : ex ^ 2 / 4 ≤ bennettRate ex := by
            refine le_trans ?_ hbern
            exact div_le_div_of_nonneg_left (sq_nonneg ex) (by positivity) (by linarith)
          have hγ_ci : gammaParam M * M.aMax ≤ M.c i :=
            (le_div_iff₀ M.haMax).mp (gammaParam_le_div_aMax M i)
          have ha_den_pos : 0 < M.aMax / (1 + ex) := div_pos M.haMax h1ex_pos
          have hrate_final : Real.log (2 * Ncard / η) ≤
              μZ * bennettRate δ' / (M.aMax / (1 + ex)) := by
            calc Real.log (2 * Ncard / η)
                ≤ (M.T : ℝ) / M.d i * Real.log (2 * Ncard / η) := by
                  have hle1 : 1 ≤ (M.T : ℝ) / M.d i := (one_le_div (M.hd_pos i)).mpr (hdT i)
                  nlinarith
              _ = (4 * (M.T : ℝ) * Real.log (2 * Ncard / η) / ((n : ℝ) * gammaParam M)) / 4 *
                    ((n : ℝ) * gammaParam M / M.d i) := by
                  field_simp [hn_pos.ne', hγ_pos.ne', (M.hd_pos i).ne']
              _ = (ex ^ 2 / 4) * ((n : ℝ) * gammaParam M / M.d i) := by rw [hex_sq]
              _ ≤ bennettRate ex * ((n : ℝ) * (M.c i / (M.d i * M.aMax))) := by
                  refine mul_le_mul hbern4 ?_ (div_nonneg (mul_nonneg hn_pos.le hγ_pos.le)
                    (M.hd_pos i).le) (bennettRate_nonneg hex_nonneg)
                  have hdiv : gammaParam M / M.d i ≤ M.c i / (M.d i * M.aMax) := by
                    rw [div_le_div_iff₀ (M.hd_pos i) (mul_pos (M.hd_pos i) M.haMax)]
                    nlinarith [M.hd_pos i]
                  rw [mul_div_assoc]
                  exact mul_le_mul_of_nonneg_left hdiv hn_pos.le
              _ = mCap * bennettRate ex / (M.aMax / (1 + ex)) := by
                  dsimp only [mCap]
                  field_simp [(M.hd_pos i).ne', M.haMax.ne', h1ex_pos.ne']
              _ ≤ μZ * bennettRate δ' / (M.aMax / (1 + ex)) :=
                  div_le_div_of_nonneg_right hrate_mono ha_den_pos.le
          have hexp_le : Real.exp (-(μZ * bennettRate δ') / (M.aMax / (1 + ex))) ≤
              η / (2 * Ncard) := by
            have hlog_inv : Real.log (η / (2 * Ncard)) = -Real.log (2 * Ncard / η) := by
              rw [← Real.log_inv, inv_div]
            have hneg_le : -(μZ * bennettRate δ') / (M.aMax / (1 + ex)) ≤
                Real.log (η / (2 * Ncard)) := by
              rw [hlog_inv]
              have : -(μZ * bennettRate δ') / (M.aMax / (1 + ex)) =
                  -(μZ * bennettRate δ' / (M.aMax / (1 + ex))) := by ring
              linarith
            exact (Real.exp_le_exp.mpr hneg_le).trans_eq
              (Real.exp_log (div_pos hη0 (by positivity)))
          have hsub' : BadCap i ⊆ {ω | (1 + δ') * μZ ≤ ∑ t : Fin n, Z t ω} := by
            rwa [h1δ'_eq]
          exact (measureReal_mono hsub').trans (htail.trans hexp_le)
      calc P.real ((⋃ i : Ir, BadRew i) ∪ (⋃ i : Ic, BadCap i))
          ≤ P.real (⋃ i : Ir, BadRew i) + P.real (⋃ i : Ic, BadCap i) :=
            measureReal_union_le _ _
        _ ≤ (∑ i : Ir, P.real (BadRew i)) + (∑ i : Ic, P.real (BadCap i)) := by
            have hU1 : (⋃ i : Ir, BadRew i) = ⋃ i ∈ (Finset.univ : Finset Ir), BadRew i := by
              simp
            have hU2 : (⋃ i : Ic, BadCap i) = ⋃ i ∈ (Finset.univ : Finset Ic), BadCap i := by
              simp
            rw [hU1, hU2]
            exact add_le_add (measureReal_biUnion_finset_le Finset.univ _)
              (measureReal_biUnion_finset_le Finset.univ _)
        _ ≤ (∑ _i : Ir, η / (2 * Ncard)) + (∑ _i : Ic, η / (2 * Ncard)) :=
            add_le_add (Finset.sum_le_sum fun i _ ↦ hRew_each i)
              (Finset.sum_le_sum fun i _ ↦ hCap_each i)
        _ = Ncard * (η / (2 * Ncard)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Ncard, Nat.cast_add]
            ring
        _ = η / 2 := by
            have hN_ne : Ncard ≠ 0 := by linarith
            field_simp [hN_ne]
        _ ≤ η := by linarith
    · simp [hη0.le]
  · intro ω hnotA
    set q := stageEmpiricalProb inst S hr ω
    have hq : IsProbDist q := stageEmpiricalProb_isProbDist inst S hr ω
    by_cases hex_lt : ex < 1 / 3
    · dsimp only [BadA] at hnotA
      simp only [hex_lt, ↓reduceIte, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnotA
      obtain ⟨hnotRew, hnotCap⟩ := hnotA
      have hfeas_q : IsLPRSSFeasible M q (fun j k ↦ xStar j k / (1 + ex))
          (lpssOptVal M * (1 - ex) / (1 + ex)) := by
        rw [isLPRSSFeasible_iff]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j k ↦
          div_nonneg (hxStar.2.2.2 j k) h1ex_pos.le⟩
        · have h1 := hnotRew i
          simp only [BadRew, Set.mem_ofPred_eq, not_le] at h1
          calc lpssOptVal M * (1 - ex) / (1 + ex)
              ≤ ∑ j : J, q j * ∑ k : K, M.w i j k * (xStar j k / (1 + ex)) := h1.le
            _ = ∑ j : J, ∑ k : K, q j * M.w i j k * (xStar j k / (1 + ex)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
        · have h1 := hnotCap i
          simp only [BadCap, Set.mem_ofPred_eq, not_lt] at h1
          calc ∑ j : J, ∑ k : K, q j * M.a i j k * M.d i * (xStar j k / (1 + ex))
              = ∑ j : J, q j * ∑ k : K, M.a i j k * M.d i * (xStar j k / (1 + ex)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ ≤ M.c i := h1
        · calc ∑ k : K, xStar j k / (1 + ex) = (∑ k : K, xStar j k) / (1 + ex) := by
                rw [← Finset.sum_div]
            _ ≤ 1 / 1 := div_le_div₀ zero_le_one (hxStar.2.2.1 j) zero_lt_one (by linarith)
            _ = 1 := div_one 1
      have hopt_ge : lpssOptVal M * (1 - ex) / (1 + ex) ≤ lprssOptVal M q :=
        le_lprssOptVal_of_isLPRSSFeasible M hq hfeas_q
      rw [stageLambda_def]
      have h1 : lpssOptVal M * (1 - ex) / (1 + ex) ^ 2 ≤ lprssOptVal M q / (1 + ex) := by
        rw [sq, ← div_div]
        exact div_le_div_of_nonneg_right hopt_ge h1ex_pos.le
      have h2 : lpssOptVal M * (1 - 3 * ex) ≤ lpssOptVal M * (1 - ex) / (1 + ex) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos h1ex_pos)]
        have hpoly : (1 - 3 * ex) * (1 + ex) ^ 2 ≤ 1 - ex := by
          nlinarith [sq_nonneg ex]
        calc lpssOptVal M * (1 - 3 * ex) * (1 + ex) ^ 2
            = lpssOptVal M * ((1 - 3 * ex) * (1 + ex) ^ 2) := by ring
          _ ≤ lpssOptVal M * (1 - ex) :=
              mul_le_mul_of_nonneg_left hpoly hlpss_pos.le
      exact h2.trans h1
    · push Not at hex_lt
      have hneg : lpssOptVal M * (1 - 3 * ex) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlpss_pos.le (by linarith)
      exact hneg.trans (stageLambda_nonneg M S η r hq)

private lemma stageLambda_upper_bad_prob [Nonempty Ir] [Nonempty Ic]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω} [DecidableEq J]
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {r : ℕ} (hr : r < S.l)
    (hγ_scale : 3 * Real.log (1 / η) / S.eps ≤ gammaParam M) :
    ∃ BadB : Set Ω, MeasurableSet BadB ∧ P.real BadB ≤ η ∧
      ∀ ω ∉ BadB,
        stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M := by
  classical
  have hP : IsProbabilityMeasure P := inst.hP
  have hlog_eta_pos : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη0).mpr hη1)
  have hγ_pos : 0 < gammaParam M :=
    lt_of_lt_of_le (div_pos (mul_pos (by positivity) hlog_eta_pos) S.eps_pos) hγ_scale
  have hT_pos : (0 : ℝ) < M.T := Nat.cast_pos.mpr M.hT
  have hlpss_pos : 0 < lpssOptVal M := by
    have h1 := gammaParam_le_mul_lpssOptVal M
    have h2 : 0 < (M.T : ℝ) * lpssOptVal M / M.wMax := lt_of_lt_of_le hγ_pos h1
    have h3 : 0 < (M.T : ℝ) * lpssOptVal M := (div_pos_iff_of_pos_right M.hwMax).mp h2
    exact pos_of_mul_pos_right h3 hT_pos.le
  set Ncard : ℝ := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
  have hN_ge_two : (2 : ℝ) ≤ Ncard := by
    have hIr : 1 ≤ Fintype.card Ir := Fintype.card_pos
    have hIc : 1 ≤ Fintype.card Ic := Fintype.card_pos
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic := by omega
    dsimp only [Ncard]
    exact_mod_cast this
  have h2N_gt_one : 1 < 2 * Ncard / η := by
    rw [one_lt_div hη0]
    linarith
  have hlog_I_pos : 0 < Real.log (2 * Ncard / η) := Real.log_pos h2N_gt_one
  have hlog_I_ge_eta : Real.log (1 / η) ≤ Real.log (2 * Ncard / η) := by
    refine Real.log_le_log (one_div_pos.mpr hη0) ?_
    exact div_le_div_of_nonneg_right (by linarith) hη0.le
  set n : ℕ := S.prevLen r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (S.prevLen_pos r)
  set ex : ℝ := epsX M S η r
  have hex_nonneg : 0 ≤ ex := epsX_nonneg M S η r
  have hex_sq : ex ^ 2 = 4 * (M.T : ℝ) * Real.log (2 * Ncard / η) / ((n : ℝ) * gammaParam M) := by
    dsimp only [ex]
    rw [epsX_def]
    exact Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hT_pos.le)
      hlog_I_pos.le) (mul_nonneg hn_pos.le hγ_pos.le))
  have hex_pos : 0 < ex := by
    dsimp only [ex]
    rw [epsX_def]
    exact Real.sqrt_pos.mpr
      (div_pos (mul_pos (mul_pos (by positivity) hT_pos) hlog_I_pos) (mul_pos hn_pos hγ_pos))
  have h1ex_pos : 0 < 1 + ex := by linarith
  obtain ⟨αStar, βStar, ρStar, hα_nn, hβ_nn, hρ_nn, hρ_sum, hβ_le_wMax, hrow_dual, hobj_dual⟩ :=
    exists_ss_dualOptimal M M.hp
  have hlprss_p_eq : lprssOptVal M M.p = lpssOptVal M := by
    rw [lprssOptVal_def, lpssOptVal_def]
    congr 1
    ext lam
    exact exists_congr fun x ↦ isLPRSSFeasible_iff.trans isLPSSFeasible_iff.symm
  rw [hlprss_p_eq] at hobj_dual
  set Bbar : ℝ := ∑ j : J, M.p j * βStar j
  have hBbar_nonneg : 0 ≤ Bbar :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.hp.nonneg j) (hβ_nn j)
  have hBbar_le_lpss : Bbar ≤ lpssOptVal M := by
    have hcα : 0 ≤ ∑ i : Ic, M.c i * αStar i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (M.hc_pos i).le (hα_nn i)
    dsimp only [Bbar] at hobj_dual ⊢
    linarith [hobj_dual]
  let V : Fin n → Ω → ℝ := fun t ω ↦ βStar (inst.arrival (S.prevTime hr t) ω)
  have hV_indep : iIndepFun V P := iIndepFun_stageArrival_comp inst S hr βStar
  have hV_meas : ∀ t ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (V t) P :=
    fun t _ ↦ (measurable_stageArrival_comp inst S hr βStar t).aemeasurable
  have hV_Icc : ∀ t ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ ω ∂P, V t ω ∈ Set.Icc (0 : ℝ) M.wMax :=
    fun t _ ↦ Filter.Eventually.of_forall fun ω ↦ ⟨hβ_nn _, hβ_le_wMax _⟩
  have hV_mean_each : ∀ t : Fin n, P[V t] = Bbar :=
    fun t ↦ integral_stageArrival_comp inst S hr βStar t
  set μV : ℝ := ∑ t : Fin n, P[V t]
  have hμV_eq : μV = (n : ℝ) * Bbar := by
    simp only [μV, hV_mean_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  let BadB : Set Ω := {ω | μV + (n : ℝ) * lpssOptVal M * ex ≤ ∑ t : Fin n, V t ω}
  refine ⟨BadB, ?_, ?_, ?_⟩
  · exact measurableSet_Ici.preimage
      (Finset.measurable_sum Finset.univ fun t _ ↦ measurable_stageArrival_comp inst S hr βStar t)
  · rcases hBbar_nonneg.eq_or_lt with hBbar0 | hBbar_pos
    · have hμV0 : μV = 0 := by rw [hμV_eq, ← hBbar0, mul_zero]
      have haeV : ∀ᵐ ω ∂P, ∑ t : Fin n, V t ω = 0 := by
        have hae_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ t : Fin n, V t ω := by
          filter_upwards [(Filter.eventually_all_finset Finset.univ).2 hV_Icc] with ω hω
          exact Finset.sum_nonneg fun t _ ↦ (hω t (Finset.mem_univ t)).1
        have hVint : ∀ t ∈ (Finset.univ : Finset (Fin n)), Integrable (V t) P :=
          fun t ht ↦ Integrable.of_mem_Icc 0 M.wMax (hV_meas t ht) (hV_Icc t ht)
        have hint0 : P[fun ω ↦ ∑ t : Fin n, V t ω] = 0 := by
          rw [integral_finsetSum Finset.univ hVint]
          exact hμV0
        exact (integral_eq_zero_iff_of_nonneg_ae hae_nn
          (integrable_finsetSum Finset.univ hVint)).mp hint0
      have hnull : P BadB = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 haeV)
        simp only [BadB, Set.mem_ofPred_eq, hμV0, zero_add] at hω ⊢
        have hpos : 0 < (n : ℝ) * lpssOptVal M * ex :=
          mul_pos (mul_pos hn_pos hlpss_pos) hex_pos
        linarith
      simp [measureReal_def, hnull, hη0.le]
    · have hμV_pos : 0 < μV := by
        rw [hμV_eq]
        exact mul_pos hn_pos hBbar_pos
      set ey : ℝ := (n : ℝ) * lpssOptVal M * ex / μV
      have hey_pos : 0 < ey := div_pos (mul_pos (mul_pos hn_pos hlpss_pos) hex_pos) hμV_pos
      have h1ey_eq : (1 + ey) * μV = μV + (n : ℝ) * lpssOptVal M * ex := by
        dsimp only [ey]
        rw [add_mul, one_mul, div_mul_cancel₀ _ hμV_pos.ne']
      have hBadB_eq : BadB = {ω | (1 + ey) * μV ≤ ∑ t : Fin n, V t ω} := by
        ext ω
        simp only [BadB, Set.mem_ofPred_eq, h1ey_eq]
      rw [hBadB_eq]
      by_cases hey3 : ey ≤ 3
      · have htail := chernoff_upper_tail_div_four_of_mem_Icc hV_indep M.hwMax
          hey_pos.le hey3 hV_meas hV_Icc
        have hγ_lpss : gammaParam M * M.wMax ≤ (M.T : ℝ) * lpssOptVal M :=
          (le_div_iff₀ M.hwMax).mp (gammaParam_le_mul_lpssOptVal M)
        have hμV_le : μV ≤ (n : ℝ) * lpssOptVal M := by
          rw [hμV_eq]
          exact mul_le_mul_of_nonneg_left hBbar_le_lpss hn_pos.le
        have hrate_ge : Real.log (1 / η) ≤ ey ^ 2 * μV / (4 * M.wMax) := by
          have h1 : ey ^ 2 * μV = ((n : ℝ) * lpssOptVal M * ex) ^ 2 / μV := by
            dsimp only [ey]
            field_simp [hμV_pos.ne']
          have hden1 : 0 < 4 * M.wMax * μV :=
            mul_pos (mul_pos (by norm_num) M.hwMax) hμV_pos
          calc Real.log (1 / η)
              ≤ Real.log (2 * Ncard / η) := hlog_I_ge_eta
            _ = ex ^ 2 * ((n : ℝ) * gammaParam M) / (4 * (M.T : ℝ)) := by
                rw [hex_sq]
                field_simp [hn_pos.ne', hγ_pos.ne', hT_pos.ne']
            _ ≤ ex ^ 2 * ((n : ℝ) * ((M.T : ℝ) * lpssOptVal M / M.wMax)) / (4 * (M.T : ℝ)) := by
                gcongr
                exact gammaParam_le_mul_lpssOptVal M
            _ = ((n : ℝ) * lpssOptVal M * ex) ^ 2 / (4 * M.wMax * ((n : ℝ) * lpssOptVal M)) := by
                field_simp [M.hwMax.ne', hT_pos.ne', hlpss_pos.ne', hn_pos.ne']
            _ ≤ ((n : ℝ) * lpssOptVal M * ex) ^ 2 / (4 * M.wMax * μV) :=
                div_le_div_of_nonneg_left (sq_nonneg _) hden1
                  (mul_le_mul_of_nonneg_left hμV_le (mul_nonneg (by norm_num) M.hwMax.le))
            _ = ey ^ 2 * μV / (4 * M.wMax) := by
                rw [h1]
                field_simp [hμV_pos.ne', M.hwMax.ne']
        have hneg_le : -(ey ^ 2 * μV) / (4 * M.wMax) ≤ Real.log η := by
          rw [one_div, Real.log_inv] at hrate_ge
          have : -(ey ^ 2 * μV) / (4 * M.wMax) = -(ey ^ 2 * μV / (4 * M.wMax)) := by ring
          linarith
        exact htail.trans ((Real.exp_le_exp.mpr hneg_le).trans_eq (Real.exp_log hη0))
      · push Not at hey3
        have htail := chernoff_upper_tail_bennett_of_mem_Icc hV_indep M.hwMax
          hey_pos.le hV_meas hV_Icc
        have hlin := linear_le_bennettRate_of_three_le hey3.le
        have hlog4 : (38 / 100 : ℝ) ≤ Real.log 4 - 1 := by
          have h4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            norm_num
          linarith [Real.log_two_gt_d9]
        have hγ_lpss : gammaParam M * M.wMax ≤ (M.T : ℝ) * lpssOptVal M :=
          (le_div_iff₀ M.hwMax).mp (gammaParam_le_mul_lpssOptVal M)
        have hsq_ge : (3 * Real.log (1 / η)) ^ 2 ≤ ((n : ℝ) * lpssOptVal M * ex / M.wMax) ^ 2 := by
          have hstep1 : ((n : ℝ) / (M.T : ℝ)) * gammaParam M * ex ≤
              (n : ℝ) * lpssOptVal M * ex / M.wMax := by
            have h1 : gammaParam M / (M.T : ℝ) ≤ lpssOptVal M / M.wMax := by
              rw [div_le_div_iff₀ hT_pos M.hwMax]
              linarith
            calc ((n : ℝ) / (M.T : ℝ)) * gammaParam M * ex
                = (n : ℝ) * (gammaParam M / (M.T : ℝ)) * ex := by ring
              _ ≤ (n : ℝ) * (lpssOptVal M / M.wMax) * ex :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h1 hn_pos.le) hex_nonneg
              _ = (n : ℝ) * lpssOptVal M * ex / M.wMax := by ring
          have hstep2 : 3 * Real.log (1 / η) ≤ ((n : ℝ) / (M.T : ℝ)) * gammaParam M * ex := by
            have h3_le_sqrt : (3 : ℝ) ≤ Real.sqrt 12 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
              exact Real.sqrt_le_sqrt (by norm_num)
            have h12 : 12 * (Real.log (1 / η)) ^ 2 ≤
                (((n : ℝ) / (M.T : ℝ)) * gammaParam M * ex) ^ 2 := by
              have hsq' : (((n : ℝ) / (M.T : ℝ)) * gammaParam M * ex) ^ 2 =
                  4 * ((n : ℝ) / (M.T : ℝ)) * gammaParam M * Real.log (2 * Ncard / η) := by
                rw [mul_pow, hex_sq]
                field_simp [hT_pos.ne', hn_pos.ne', hγ_pos.ne']
              rw [hsq']
              have hnT : S.eps ≤ (n : ℝ) / (M.T : ℝ) :=
                (le_div_iff₀ hT_pos).mpr (S.prevLen_real_ge_eps_T r)
              have h1 : 3 * Real.log (1 / η) ≤ ((n : ℝ) / (M.T : ℝ)) * gammaParam M := by
                have h2 := (div_le_iff₀ S.eps_pos).mp hγ_scale
                calc 3 * Real.log (1 / η) ≤ gammaParam M * S.eps := h2
                  _ ≤ gammaParam M * ((n : ℝ) / (M.T : ℝ)) :=
                      mul_le_mul_of_nonneg_left hnT hγ_pos.le
                  _ = ((n : ℝ) / (M.T : ℝ)) * gammaParam M := mul_comm _ _
              calc 12 * (Real.log (1 / η)) ^ 2
                  = 4 * (3 * Real.log (1 / η)) * Real.log (1 / η) := by ring
                _ ≤ 4 * (((n : ℝ) / (M.T : ℝ)) * gammaParam M) * Real.log (2 * Ncard / η) := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num))
                      hlog_I_ge_eta hlog_eta_pos.le (by positivity)
                _ = 4 * ((n : ℝ) / (M.T : ℝ)) * gammaParam M * Real.log (2 * Ncard / η) := by ring
            have hprod : 3 * Real.log (1 / η) ≤
                Real.sqrt 12 * Real.log (1 / η) :=
              mul_le_mul_of_nonneg_right h3_le_sqrt hlog_eta_pos.le
            have hrhs_nn : 0 ≤ ((n : ℝ) / (M.T : ℝ)) * gammaParam M * ex :=
              mul_nonneg (mul_nonneg (div_nonneg hn_pos.le hT_pos.le) hγ_pos.le) hex_nonneg
            have hsqrt_le : Real.sqrt 12 * Real.log (1 / η) ≤
                ((n : ℝ) / (M.T : ℝ)) * gammaParam M * ex := by
              rw [← Real.sqrt_sq hlog_eta_pos.le, ← Real.sqrt_mul (by norm_num)]
              conv_rhs => rw [← Real.sqrt_sq hrhs_nn]
              exact Real.sqrt_le_sqrt h12
            exact hprod.trans hsqrt_le
          exact pow_le_pow_left₀ (by positivity) (hstep2.trans hstep1) 2
        have hrhs2_nn : 0 ≤ (n : ℝ) * lpssOptVal M * ex / M.wMax :=
          div_nonneg (mul_nonneg (mul_nonneg hn_pos.le hlpss_pos.le) hex_nonneg) M.hwMax.le
        have hsqrt_bound : 3 * Real.log (1 / η) ≤ (n : ℝ) * lpssOptVal M * ex / M.wMax := by
          have := Real.sqrt_le_sqrt hsq_ge
          rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hrhs2_nn] at this
        have hrate_ge : Real.log (1 / η) ≤ μV * bennettRate ey / M.wMax := by
          have hey_mul : μV * ey = (n : ℝ) * lpssOptVal M * ex := by
            dsimp only [ey]
            exact mul_div_cancel₀ _ hμV_pos.ne'
          calc Real.log (1 / η)
              ≤ (38 / 100 : ℝ) * (3 * Real.log (1 / η)) := by linarith
            _ ≤ (Real.log 4 - 1) * ((n : ℝ) * lpssOptVal M * ex / M.wMax) :=
                mul_le_mul hlog4 hsqrt_bound (by positivity) (by linarith)
            _ = ((Real.log 4 - 1) * ey) * μV / M.wMax := by
                rw [← hey_mul]; ring
            _ ≤ bennettRate ey * μV / M.wMax :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hlin hμV_pos.le) M.hwMax.le
            _ = μV * bennettRate ey / M.wMax := by ring
        have hneg_le : -(μV * bennettRate ey) / M.wMax ≤ Real.log η := by
          rw [one_div, Real.log_inv] at hrate_ge
          have : -(μV * bennettRate ey) / M.wMax = -(μV * bennettRate ey / M.wMax) := by ring
          linarith
        exact htail.trans ((Real.exp_le_exp.mpr hneg_le).trans_eq (Real.exp_log hη0))
  · intro ω hnotB
    set q := stageEmpiricalProb inst S hr ω
    have hq : IsProbDist q := stageEmpiricalProb_isProbDist inst S hr ω
    have hweak_q : lprssOptVal M q ≤ ∑ j : J, q j * βStar j + ∑ i : Ic, M.c i * αStar i :=
      lprss_weak_duality_of_dual_feasible M hq hα_nn hβ_nn hρ_nn hρ_sum hrow_dual
    simp only [BadB, Set.mem_ofPred_eq, not_le] at hnotB
    have hV_sum : ∑ j : J, q j * βStar j < Bbar + lpssOptVal M * ex := by
      have h1 : (∑ t : Fin n, V t ω) / (n : ℝ) < (μV + (n : ℝ) * lpssOptVal M * ex) / (n : ℝ) :=
        div_lt_div_of_pos_right hnotB hn_pos
      rw [← stageEmpirical_weighted_sum_eq inst S hr βStar ω] at h1
      have h2 : (μV + (n : ℝ) * lpssOptVal M * ex) / (n : ℝ) = Bbar + lpssOptVal M * ex := by
        rw [hμV_eq]
        field_simp [hn_pos.ne']
      rwa [h2] at h1
    dsimp only [Bbar] at hobj_dual
    rw [stageLambda_def, div_le_iff₀ h1ex_pos]
    linarith [hweak_q, hV_sum, hobj_dual]

/-- **Lemma 3.3**: for any `\eta \in (0, 1)` and stage `r < S.l`, under the
short-duration condition `d_i \le T` and scale condition
`3 \log(1 / \eta) / \epsilon \le \gamma`, with probability at least `1 - 2 \eta`,
`\tilde{\lambda}^* (1 - 3 \epsilon_x^{(r-1)}) \le \lambda^{(r)} \le \tilde{\lambda}^*`. -/
theorem stageLambda_concentration [Nonempty Ir] [Nonempty Ic]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω} [DecidableEq J]
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {r : ℕ} (hr : r < S.l)
    (hdT : ∀ i : Ic, M.d i ≤ (M.T : ℝ))
    (hγ_scale : 3 * Real.log (1 / η) / S.eps ≤ gammaParam M) :
    1 - 2 * η ≤ P.real {ω | lpssOptVal M * (1 - 3 * epsX M S η r) ≤
        stageLambda M S η r (stageEmpiricalProb inst S hr ω) ∧
      stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M} := by
  have hP : IsProbabilityMeasure P := inst.hP
  obtain ⟨BadA, hBadA_meas, hBadA_prob, hBadA_good⟩ :=
    stageLambda_lower_bad_prob inst S hη0 hη1 hr hdT hγ_scale
  obtain ⟨BadB, hBadB_meas, hBadB_prob, hBadB_good⟩ :=
    stageLambda_upper_bad_prob inst S hη0 hη1 hr hγ_scale
  have hgood_sub : (BadA ∪ BadB)ᶜ ⊆
      {ω | lpssOptVal M * (1 - 3 * epsX M S η r) ≤
          stageLambda M S η r (stageEmpiricalProb inst S hr ω) ∧
        stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    exact ⟨hBadA_good ω hω.1, hBadB_good ω hω.2⟩
  have hunion_le : P.real (BadA ∪ BadB) ≤ 2 * η := by
    calc P.real (BadA ∪ BadB) ≤ P.real BadA + P.real BadB := measureReal_union_le _ _
      _ ≤ η + η := add_le_add hBadA_prob hBadB_prob
      _ = 2 * η := by ring
  calc 1 - 2 * η ≤ 1 - P.real (BadA ∪ BadB) := by linarith
    _ = P.real ((BadA ∪ BadB)ᶜ) := by
        rw [measureReal_compl (hBadA_meas.union hBadB_meas), probReal_univ]
    _ ≤ P.real {ω | lpssOptVal M * (1 - 3 * epsX M S η r) ≤
          stageLambda M S η r (stageEmpiricalProb inst S hr ω) ∧
        stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M} :=
        measureReal_mono hgood_sub

end SampleAverageConcentration

end Papers.arxiv_2308_00281
