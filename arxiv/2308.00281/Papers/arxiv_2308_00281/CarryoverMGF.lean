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

public import Papers.arxiv_2308_00281.Algorithm
public import Papers.arxiv_2308_00281.Concentration

import TauCeti.Probability.Independence.DisjointBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Cross-Stage Carryover & Single-Step Static MGF Bounds

Formalizes elementary logarithmic/exponential inequalities, the cross-stage carryover
moment-generating function bound (`\hat{Y}^{(r)}_{i, t_0}`), and the single-step resource and
reward MGF bounds under the auxiliary offline static policy `S` of Zhang and Cheung
(`arXiv:2308.00281`).

## Main declarations

- `rpow_le_one_add_mul_of_mem_Icc`, `eps_div_add_sq_le_log_one_add`,
  `sub_log_one_add_le_sq_div`, `one_sub_mul_neg_log_sub_le`: elementary MGF bounds.
- `staticStageActions`, `staticPolicy_idle_on_buffer`: stage restriction of `staticActionAt`.
- `carryover_mgf_le_exp`: exponential MGF bound
  `\mathbb{E}[(1 + \epsilon)^{(\gamma / c_i) \hat{Y}^{(r)}_{i, t_0}}] \le
  \exp(\epsilon \sum_{s = \bar{d} + 1}^{d_{\max}} \Pr(D_i \ge s))`.
- `static_step_res_mgf_le`, `static_step_rew_mgf_le`: single-step resource and reward MGF
  bounds under the static randomized policy `S`.

## Source correspondence

- `ieee_revision.tex`:
  - Appendix C (`\label{olem:A.2}`, lines 748–773): `carryover_mgf_le_exp`,
    `static_step_res_mgf_le`, `static_step_rew_mgf_le`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

private lemma measurable_usage_of_arrival {Ω J' : Type*} [Finite J']
    {mΩ : MeasurableSpace Ω} [MeasurableSpace J'] [MeasurableSingletonClass J']
    {arr : Ω → J'} {use : J' → Ω → ℝ}
    (harr : Measurable[mΩ] arr)
    (husage : ∀ j : J', Measurable[mΩ] (use j)) :
    Measurable[mΩ] (fun ω ↦ use (arr ω) ω) := by
  classical
  let _ : Fintype J' := Fintype.ofFinite J'
  let : MeasurableSpace Ω := mΩ
  have heq : (fun ω ↦ use (arr ω) ω) =
      fun ω ↦ ∑ j : J', if arr ω = j then use j ω else 0 := by
    ext ω
    rw [Finset.sum_eq_single (arr ω)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.ite (harr (measurableSet_singleton j)) (husage j) measurable_const

section CarryoverAndStaticStepMGF

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

lemma policy_X_nonneg {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} {inst : StochasticInstance M Ω P} (π : NonAnticipatoryPolicy inst)
    (t : Fin M.T) (ω : Ω) (k : K) : 0 ≤ π.X t ω k := by
  rcases π.X_binary t ω k with h | h <;> simp [h]

lemma policy_X_le_one {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} {inst : StochasticInstance M Ω P} (π : NonAnticipatoryPolicy inst)
    (t : Fin M.T) (ω : Ω) (k : K) : π.X t ω k ≤ 1 := by
  rcases π.X_binary t ω k with h | h <;> simp [h]


private lemma measurable_const_of {Ω : Type*} (mΩ : MeasurableSpace Ω) (c : ℝ) :
    Measurable[mΩ] (fun _ : Ω ↦ c) :=
  let := mΩ
  measurable_const

private lemma measurable_mul_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω * g ω) :=
  let := mΩ
  hf.mul hg

private lemma measurable_ite_of {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Ω → Prop} [DecidablePred P] {f g : Ω → ℝ}
    (hs : MeasurableSet[mΩ] {ω | P ω}) (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ if P ω then f ω else g ω) :=
  let := mΩ
  Measurable.ite hs hf hg

private lemma measurable_comp_of {α β γ : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSpace γ] {g : β → γ} {f : α → β}
    (hg : Measurable g) (hf : Measurable[mα] f) :
    Measurable[mα] (g ∘ f) :=
  let := mα
  hg.comp hf

private lemma blockSigma_atom_le
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (hcoin : ∀ t, Measurable (coin t)) (S : Set (Fin M.T × AtomKind)) :
    blockSigma (atomBlock inst coin) S ≤ (inferInstance : MeasurableSpace Ω) :=
  blockSigma_le S (fun idx _ ↦ measurable_atomBlock inst hcoin idx)

private lemma indepFun_of_disjoint_blocks
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    {S T : Set (Fin M.T × AtomKind)} (hST : Disjoint S T)
    {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ] {U : Ω → γ} {V : Ω → δ}
    (hU : Measurable[blockSigma (atomBlock inst pIndep.coin) S] U)
    (hV : Measurable[blockSigma (atomBlock inst pIndep.coin) T] V) :
    IndepFun U V P :=
  indepFun_of_measurable_blockSigma
    (pIndep.atom_indep.precomp Subtype.val_injective)
    (fun idx _ ↦ measurable_atomBlock inst pIndep.coin_meas idx) hST hU hV

private lemma measurable_arrival_mul_staticAction_ind [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (q : K → ℝ) (t : Fin M.T) (j : J) (k : K) :
    Measurable (fun ω ↦
      (if inst.arrival t ω = j then (1 : ℝ) else 0) *
        (if staticAction M q (pIndep.coin t ω) = k then (1 : ℝ) else 0)) :=
  (Measurable.ite ((inst.arrival_meas t) (measurableSet_singleton j))
    measurable_const measurable_const).mul
    ((measurable_staticAction_eq_ind M q k).comp (pIndep.coin_meas t))

private lemma integral_tail_mul_usage
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (t : Fin M.T) (i : Ic) (gap : ℕ) (j : J) (k : K) :
    ∫ ω, (if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) * inst.usage t i j k ω ∂P =
      M.tailProb i gap * M.a i j k := by
  have _ : IsProbabilityMeasure P := inst.hP
  let f_ind : ℕ → ℝ := fun d ↦ if gap ≤ d then (1 : ℝ) else 0
  have hind_du := ((inst.duration_indep_usage t i j k).comp
    (measurable_of_countable f_ind) measurable_id).integral_mul_eq_mul_integral
    (Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas t i))
      measurable_const measurable_const).aestronglyMeasurable
    (inst.usage_meas t i j k).aestronglyMeasurable
  rw [show (∫ ω, (if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) *
      inst.usage t i j k ω ∂P) =
      ∫ ω, ((f_ind ∘ inst.duration t i) * (id ∘ inst.usage t i j k)) ω ∂P from rfl,
    hind_du, Function.id_comp, inst.usage_mean]
  congr 1
  have hms_d : MeasurableSet {ω | gap ≤ inst.duration t i ω} :=
    measurableSet_Ici.preimage (inst.duration_meas t i)
  rw [show (∫ ω, (f_ind ∘ inst.duration t i) ω ∂P) =
      ∫ ω, {ω | gap ≤ inst.duration t i ω}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
        congr 1; ext ω; simp [f_ind, Set.indicator],
    integral_indicator_const (1 : ℝ) hms_d, smul_eq_mul, mul_one]
  exact inst.duration_tail t i gap

private lemma integral_arrival_mul_staticAction [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    {q : K → ℝ} (hq : IsProbDist q) (t : Fin M.T) (j : J) (k : K) :
    ∫ ω, (if inst.arrival t ω = j then (1 : ℝ) else 0) *
      (if staticAction M q (pIndep.coin t ω) = k then (1 : ℝ) else 0) ∂P = M.p j * q k := by
  have _ : IsProbabilityMeasure P := inst.hP
  have hm_a : Measurable[blockSigma (atomBlock inst pIndep.coin) ({(t, AtomKind.arrival)})]
      (fun ω ↦ if inst.arrival t ω = j then (1 : ℝ) else 0) :=
    Measurable.ite ((measurable_arrival_blockSigma inst pIndep.coin (Set.mem_singleton _))
      (measurableSet_singleton j)) measurable_const measurable_const
  have hm_c : Measurable[blockSigma (atomBlock inst pIndep.coin) ({(t, AtomKind.coin)})]
      (fun ω ↦ if staticAction M q (pIndep.coin t ω) = k then (1 : ℝ) else 0) :=
    (measurable_staticAction_eq_ind M q k).comp
      (measurable_coin_blockSigma inst pIndep.coin (Set.mem_singleton _))
  have hind_ac :=
    (indepFun_of_disjoint_blocks inst pIndep
      (by rw [Set.disjoint_singleton]; simp) hm_a hm_c).integral_mul_eq_mul_integral
      (hm_a.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas
        {(t, AtomKind.arrival)}) le_rfl).aestronglyMeasurable
      (hm_c.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas
        {(t, AtomKind.coin)}) le_rfl).aestronglyMeasurable
  rw [show (∫ a, (if inst.arrival t a = j then (1 : ℝ) else 0) *
      (if staticAction M q (pIndep.coin t a) = k
      then (1 : ℝ) else 0) ∂P) =
      ∫ a, ((fun ω ↦ if inst.arrival t ω = j then (1 : ℝ) else 0) *
        (fun ω ↦ if staticAction M q (pIndep.coin t ω) = k
          then (1 : ℝ) else 0)) a ∂P from rfl, hind_ac]
  have ha_val : ∫ ω, (if inst.arrival t ω = j then (1 : ℝ) else 0) ∂P = M.p j := by
    have hms_a : MeasurableSet {ω | inst.arrival t ω = j} :=
      (inst.arrival_meas t) (measurableSet_singleton j)
    rw [show (∫ ω, (if inst.arrival t ω = j then (1 : ℝ) else 0) ∂P) =
        ∫ ω, {ω | inst.arrival t ω = j}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
          simp [Set.indicator],
      integral_indicator_const (1 : ℝ) hms_a, smul_eq_mul, mul_one,
      inst.arrival_law t j]
  have hc_val : ∫ ω, (if staticAction M q (pIndep.coin t ω) = k
      then (1 : ℝ) else 0) ∂P = q k := by
    have hms : MeasurableSet {ω | staticAction M q (pIndep.coin t ω) = k} := by
      have heq_set : {ω | staticAction M q (pIndep.coin t ω) = k} =
          {ω | (if staticAction M q (pIndep.coin t ω) = k
            then (1 : ℝ) else 0) = 1} := by
        ext ω; simp
      rw [heq_set]
      exact ((measurable_staticAction_eq_ind M q k).comp
        (pIndep.coin_meas t)) (measurableSet_singleton 1)
    rw [show (∫ ω, (if staticAction M q (pIndep.coin t ω) = k
          then (1 : ℝ) else 0) ∂P) =
        ∫ ω, {ω | staticAction M q (pIndep.coin t ω) = k}.indicator
          (fun _ ↦ (1 : ℝ)) ω ∂P by simp [Set.indicator]]
    rw [integral_indicator_const (1 : ℝ) hms, smul_eq_mul, mul_one]
    exact prob_staticAction_eq pIndep hq t k
  rw [ha_val, hc_val]

/-! ### Elementary Exponential & Logarithmic Inequalities -/

/-- For `x ∈ [0, 1]` and `0 < a`, `a ^ x ≤ 1 + (a - 1) * x` by weighted AM-GM. -/
lemma rpow_le_one_add_mul_of_mem_Icc {a x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    a ^ x ≤ 1 + (a - 1) * x := by
  have h1x : 0 ≤ 1 - x := by linarith
  have hsum : (1 - x) + x = 1 := by ring
  have h := Real.geom_mean_le_arith_mean2_weighted h1x hx0 zero_le_one ha.le hsum
  rw [Real.one_rpow, one_mul] at h
  linarith

/-- For `ε ∈ [0, 1/2]`, `ε / (1 + ε) + ε ^ 2 / (5 * (1 + ε)) ≤ Real.log (1 + ε)`. -/
lemma eps_div_add_sq_le_log_one_add {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ε / (1 + ε) + ε ^ 2 / (5 * (1 + ε)) ≤ Real.log (1 + ε) := by
  have h1 : 0 < 1 + ε / 2 := by linarith
  have h2 : 0 < 1 + ε := by linarith
  have h3 : 0 < (1 + ε) / (1 + ε / 2) := div_pos h2 h1
  have hprod : (1 + ε / 2) * ((1 + ε) / (1 + ε / 2)) = 1 + ε := by
    field_simp [h1.ne']
  have hlog1 : 1 - (1 + ε / 2)⁻¹ ≤ Real.log (1 + ε / 2) :=
    Real.one_sub_inv_le_log_of_pos h1
  have hlog2 : 1 - ((1 + ε) / (1 + ε / 2))⁻¹ ≤ Real.log ((1 + ε) / (1 + ε / 2)) :=
    Real.one_sub_inv_le_log_of_pos h3
  have hlog_split : Real.log (1 + ε) =
      Real.log (1 + ε / 2) + Real.log ((1 + ε) / (1 + ε / 2)) := by
    rw [← Real.log_mul h1.ne' h3.ne', hprod]
  have halg : ε / (1 + ε) + ε ^ 2 / (5 * (1 + ε)) ≤
      (1 - (1 + ε / 2)⁻¹) + (1 - ((1 + ε) / (1 + ε / 2))⁻¹) := by
    have hdiff : (1 - (1 + ε / 2)⁻¹) + (1 - ((1 + ε) / (1 + ε / 2))⁻¹) -
        (ε / (1 + ε) + ε ^ 2 / (5 * (1 + ε))) =
        ε ^ 2 * (1 - 2 * ε) / (20 * (1 + ε / 2) * (1 + ε)) := by
      field_simp [h1.ne', h2.ne']
      ring
    have hnn : 0 ≤ ε ^ 2 * (1 - 2 * ε) / (20 * (1 + ε / 2) * (1 + ε)) :=
      div_nonneg (mul_nonneg (sq_nonneg ε) (by linarith)) (by positivity)
    linarith
  linarith

/-- For `ε ≥ 0`, `ε - Real.log (1 + ε) ≤ ε ^ 2 / (1 + ε)`. -/
lemma sub_log_one_add_le_sq_div {ε : ℝ} (hε0 : 0 ≤ ε) :
    ε - Real.log (1 + ε) ≤ ε ^ 2 / (1 + ε) := by
  have h2 : 0 < 1 + ε := by linarith
  have hlog : 1 - (1 + ε)⁻¹ ≤ Real.log (1 + ε) := Real.one_sub_inv_le_log_of_pos h2
  have halg : ε - (1 - (1 + ε)⁻¹) = ε ^ 2 / (1 + ε) := by
    field_simp [h2.ne']
    ring
  linarith

/-- For `z ∈ [0, 1/2]`, `(1 - z) * (-Real.log (1 - z)) - z ≤ -z ^ 2 / 4`. -/
lemma one_sub_mul_neg_log_sub_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    (1 - z) * (-Real.log (1 - z)) - z ≤ -z ^ 2 / 4 := by
  have h1 : 0 < 1 - z / 2 := by linarith
  have h2 : 0 < 1 - z := by linarith
  have h3 : 0 < (1 - z) / (1 - z / 2) := div_pos h2 h1
  have hprod : (1 - z / 2) * ((1 - z) / (1 - z / 2)) = 1 - z := mul_div_cancel₀ _ h1.ne'
  have hlog1 : 1 - (1 - z / 2)⁻¹ ≤ Real.log (1 - z / 2) :=
    Real.one_sub_inv_le_log_of_pos h1
  have hlog2 : 1 - ((1 - z) / (1 - z / 2))⁻¹ ≤ Real.log ((1 - z) / (1 - z / 2)) :=
    Real.one_sub_inv_le_log_of_pos h3
  have hlog_split : Real.log (1 - z) =
      Real.log (1 - z / 2) + Real.log ((1 - z) / (1 - z / 2)) := by
    rw [← Real.log_mul h1.ne' h3.ne', hprod]
  have hmul_le : (1 - z) * Real.log (1 - z) ≥
      (1 - z) * ((1 - (1 - z / 2)⁻¹) + (1 - ((1 - z) / (1 - z / 2))⁻¹)) :=
    mul_le_mul_of_nonneg_left (by linarith) h2.le
  have halg : (1 - z) * (-((1 - (1 - z / 2)⁻¹) + (1 - ((1 - z) / (1 - z / 2))⁻¹))) - z ≤
      -z ^ 2 / 4 := by
    have hdiff : -z ^ 2 / 4 -
        ((1 - z) * (-((1 - (1 - z / 2)⁻¹) + (1 - ((1 - z) / (1 - z / 2))⁻¹))) - z) =
        z ^ 3 / (8 * (1 - z / 2)) := by
      have h2z : (2 - z : ℝ) ≠ 0 := by linarith
      field_simp [h1.ne', h2.ne', h2z]
      ring
    have hnn : 0 ≤ z ^ 3 / (8 * (1 - z / 2)) := div_nonneg (pow_nonneg hz0 3) (by positivity)
    linarith
  linarith

/-! ### Stage Restriction of the Offline Static Policy `S` -/

/-- Action sequence selected by the offline static policy `S` during stage `r < S.l`. -/
noncomputable def staticStageActions [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ)
    {r : ℕ} (hr : r < S.l) (ω : Ω) : Fin (S.stageLen r) → K :=
  fun s ↦ staticActionAt inst pIndep S dBar xStar (S.stageTime hr s) ω

theorem staticStageActions_apply [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ)
    {r : ℕ} (hr : r < S.l) (ω : Ω) (s : Fin (S.stageLen r)) :
    staticStageActions inst pIndep S dBar xStar hr ω s =
      if s.val + dBar < S.stageLen r then
        staticAction M (staticDist M xStar S.eps (inst.arrival (S.stageTime hr s) ω))
          (pIndep.coin (S.stageTime hr s) ω)
      else
        M.kNull := by
  dsimp only [staticStageActions]
  rw [staticActionAt_def]
  by_cases hbuf : s.val + dBar < S.stageLen r
  · have hex : ∃ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
        S.stageTime hr' s' = S.stageTime hr s ∧ s'.val + dBar < S.stageLen r' :=
      ⟨r, hr, s, rfl, hbuf⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hex), ite_eq_left_of_eq_true _ _ (eq_true hbuf)]
  · have hnot : ¬ ∃ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
        S.stageTime hr' s' = S.stageTime hr s ∧ s'.val + dBar < S.stageLen r' := by
      rintro ⟨r', hr', s', heq, hbuf'⟩
      have hval : S.stageLen r' + s'.val = S.stageLen r + s.val := by
        simpa [StageSchedule.stageTime_val] using congrArg Fin.val heq
      have hrr' : r' = r := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hp : S.stageLen r' * 2 ≤ S.stageLen r := by
            simp only [StageSchedule.stageLen_def]
            have : 2 ^ (r' + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
            rw [pow_succ] at this
            nlinarith [S.htBase]
          omega
        · have hp : S.stageLen r * 2 ≤ S.stageLen r' := by
            simp only [StageSchedule.stageLen_def]
            have : 2 ^ (r + 1) ≤ 2 ^ r' := Nat.pow_le_pow_right (by omega) (by omega)
            rw [pow_succ] at this
            nlinarith [S.htBase]
          omega
      subst hrr'
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_right_of_eq_false _ _ (eq_false hbuf)]

lemma staticPolicy_idle_on_buffer [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ)
    (t : Fin M.T)
    (hbuf : ∀ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
      S.stageTime hr' s' = t → S.stageLen r' ≤ s'.val + dBar)
    (ω : Ω) :
    (staticPolicy inst pIndep S dBar xStar).X t ω M.kNull = 1 := by
  rw [staticPolicy_X_eq, staticActionAt_def]
  have hnot : ¬ ∃ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
      S.stageTime hr' s' = t ∧ s'.val + dBar < S.stageLen r' := by
    rintro ⟨r', hr', s', heq, hlt⟩
    have := hbuf r' hr' s' heq
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  simp

/-! ### Cross-Stage Carryover MGF Bound (`\hat{Y}^{(r)}_{i, t_0}`) -/

private lemma carryover_step_gap_ge
    {M : ReusableResourceModel Ir Ic J K} (S : StageSchedule M.T)
    {dBar : ℕ} {r : ℕ} (hr : r < S.l) (t₀ : Fin (S.stageLen r))
    {τ : Fin M.T} (hτ_lt : τ.val < S.stageLen r)
    (hactive : ¬ ∀ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
      S.stageTime hr' s' = τ → S.stageLen r' ≤ s'.val + dBar) :
    dBar + 1 ≤ (S.stageTime hr t₀).val - τ.val + 1 := by
  push Not at hactive
  obtain ⟨r', hr', s', heq, hbuf'⟩ := hactive
  have hτ_val : τ.val = S.stageLen r' + s'.val := by
    simpa [StageSchedule.stageTime_val] using congrArg Fin.val heq.symm
  have hr'_lt_r : r' < r := by
    by_contra hge
    push Not at hge
    have hp : S.stageLen r ≤ S.stageLen r' := by
      simp only [StageSchedule.stageLen_def]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hge)
    omega
  have hp_twice : S.stageLen r' * 2 ≤ S.stageLen r := by
    simp only [StageSchedule.stageLen_def]
    have : 2 ^ (r' + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at this
    nlinarith [S.htBase]
  simp only [StageSchedule.stageTime_val]
  omega

/-- Exponential moment-generating function bound on cross-stage resource carryover
`\hat{Y}^{(r)}_{i, t_0}` (`\label{olem:A.2}`, lines 748–756): for any history-measurable policy
weights `X` that idle during stage `-1` and the `\bar{d}` end-of-stage buffer steps of prior
stages, `\mathbb{E}[(1 + \epsilon)^{(\gamma / c_i) \hat{Y}^{(r)}_{i, t_0}}] \le
\exp(\epsilon \sum_{s = \bar{d} + 1}^{d_{\max}} \Pr(D_i \ge s))`. -/
theorem carryover_mgf_le_exp
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {γ : ℝ} {dBar : ℕ}
    (hγ0 : 0 ≤ γ) (hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax)
    {r : ℕ} (hr : r < S.l)
    (X : Fin M.T → Ω → K → ℝ)
    (hX_meas : ∀ (t : Fin M.T) (k : K),
      Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T t)]
        (fun ω ↦ X t ω k))
    (hX_nonneg : ∀ (t : Fin M.T) (ω : Ω) (k : K), 0 ≤ X t ω k)
    (hX_sum : ∀ (t : Fin M.T) (ω : Ω), ∑ k : K, X t ω k = 1)
    (hX_null : ∀ t : Fin M.T,
      (∀ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
        S.stageTime hr' s' = t → S.stageLen r' ≤ s'.val + dBar) →
      ∀ ω, X t ω M.kNull = 1)
    (i : Ic) (t₀ : Fin (S.stageLen r)) :
    ∫ ω, (1 + S.eps) ^ ((γ / M.c i) *
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r),
        ∑ k : K,
          (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
            inst.usage τ i (inst.arrival τ ω) k ω * X τ ω k) ∂P ≤
      Real.exp (S.eps * ∑ u ∈ Finset.Icc (dBar + 1) M.dMax, M.tailProb i u) := by
  classical
  have _ : IsProbabilityMeasure P := inst.hP
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hci : 0 < M.c i := M.hc_pos i
  have hX_le_one : ∀ (t : Fin M.T) (ω : Ω) (k : K), X t ω k ≤ 1 := by
    intro t ω k
    calc X t ω k ≤ ∑ k' : K, X t ω k' :=
          Finset.single_le_sum (fun k' _ ↦ hX_nonneg t ω k') (Finset.mem_univ k)
      _ = 1 := hX_sum t ω
  let Ystep : Fin M.T → Ω → ℝ := fun τ ω ↦
    ∑ k : K,
      (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
        inst.usage τ i (inst.arrival τ ω) k ω * X τ ω k
  have hYstep_meas : ∀ τ : Fin M.T, Measurable (Ystep τ) := by
    intro τ
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hdur : Measurable (fun ω ↦
        if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas τ i))
        measurable_const measurable_const
    have husage : Measurable (fun ω ↦ inst.usage τ i (inst.arrival τ ω) k ω) :=
      measurable_usage_of_arrival (inst.arrival_meas τ) fun j ↦ inst.usage_meas τ i j k
    have hX : Measurable (fun ω ↦ X τ ω k) :=
      (hX_meas τ k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl
    exact (hdur.mul husage).mul hX
  have hYstep_bounds : ∀ τ ω, 0 ≤ Ystep τ ω ∧ Ystep τ ω ≤ M.aMax := by
    intro τ ω
    refine ⟨Finset.sum_nonneg fun k _ ↦ ?_, ?_⟩
    · refine mul_nonneg (mul_nonneg ?_ (inst.usage_bounds τ i _ k ω).1)
        (hX_nonneg τ ω k)
      split_ifs <;> norm_num
    · calc Ystep τ ω ≤ ∑ k : K, M.aMax * X τ ω k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 : (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω
                then (1 : ℝ) else 0) * inst.usage τ i (inst.arrival τ ω) k ω ≤ M.aMax := by
              split_ifs
              · simpa using (inst.usage_bounds τ i _ k ω).2
              · simpa using M.haMax.le
            exact mul_le_mul_of_nonneg_right h1 (hX_nonneg τ ω k)
        _ = M.aMax * ∑ k : K, X τ ω k := by rw [← Finset.mul_sum]
        _ = M.aMax := by rw [hX_sum, mul_one]
  let isActive : Fin M.T → Prop := fun τ ↦
    ¬ ∀ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
      S.stageTime hr' s' = τ → S.stageLen r' ≤ s'.val + dBar
  have hYstep_idle_ae : ∀ τ : Fin M.T, ¬ isActive τ → ∀ᵐ ω ∂P, Ystep τ ω = 0 := by
    intro τ hnot
    dsimp only [isActive] at hnot
    push Not at hnot
    have hknull_ae : ∀ᵐ ω ∂P, ∀ j : J, inst.usage τ i j M.kNull ω = 0 := by
      rw [ae_all_iff]
      intro j
      have hint : ∫ ω, inst.usage τ i j M.kNull ω ∂P = 0 := by
        rw [inst.usage_mean, M.ha_kNull]
      have hnn : 0 ≤ᵐ[P] inst.usage τ i j M.kNull :=
        Filter.Eventually.of_forall fun ω ↦ (inst.usage_bounds τ i j M.kNull ω).1
      have hable : Integrable (inst.usage τ i j M.kNull) P :=
        Integrable.of_mem_Icc 0 M.aMax (inst.usage_meas τ i j M.kNull).aemeasurable
          (Filter.Eventually.of_forall fun ω ↦ inst.usage_bounds τ i j M.kNull ω)
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hable).mp hint
    filter_upwards [hknull_ae] with ω hknull
    dsimp only [Ystep]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = M.kNull
    · subst hk
      rw [hknull]
      ring
    · have hx0 : X τ ω k = 0 := by
        have hsum1 := hX_sum τ ω
        have hk1 := hX_null τ hnot ω
        have hle : X τ ω M.kNull + X τ ω k ≤ ∑ k' : K, X τ ω k' := by
          have hsub : ({M.kNull, k} : Finset K) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k' _ _ ↦ hX_nonneg τ ω k'
          rwa [Finset.sum_pair (Ne.symm hk)] at this
        linarith [hX_nonneg τ ω k]
      rw [hx0]
      ring
  have hprefix : ∀ (m : ℕ) (hm : m ≤ S.stageLen r),
      ∫ ω, (1 + S.eps) ^ ((γ / M.c i) *
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) ∂P ≤
      ∏ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m ∧ isActive τ),
        Real.exp (S.eps * M.tailProb i ((S.stageTime hr t₀).val - τ.val + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [integral_const, probReal_univ]
    | succ m ih =>
      intro hm
      have hm_lt : m < M.T := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hm.trans (by
        calc S.stageLen r ≤ S.stageLen r + S.stageLen r := Nat.le_add_right _ _
          _ ≤ M.T := S.stageLen_add_self_le hr))
      let cur : Fin M.T := ⟨m, hm_lt⟩
      have hfilt_split : Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m + 1) =
          insert cur (Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m)) := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, cur]
        omega
      have hnot_mem : cur ∉ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m) := by
        simp [cur]
      have hexp_split : (fun ω ↦ (1 + S.eps) ^ ((γ / M.c i) *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m + 1), Ystep τ ω)) =
          fun ω ↦
            ((1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
            ((1 + S.eps) ^ ((γ / M.c i) * Ystep cur ω)) := by
        ext ω
        rw [hfilt_split, Finset.sum_insert hnot_mem, mul_add, Real.rpow_add h1eps]
        ring
      rw [hexp_split]
      have hprev_meas : Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T cur)]
          (fun ω ↦ (1 + S.eps) ^ ((γ / M.c i) *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) := by
        refine measurable_const.pow (measurable_const.mul
          (Finset.measurable_sum _ fun τ hτ ↦ ?_))
        have hτ_lt : τ < cur := (Finset.mem_filter.mp hτ).2
        have hmem_h : ∀ kind : AtomKind, (τ, kind) ∈ histBlockSet M.T cur := fun kind ↦ by
          rw [mem_histBlockSet]
          exact Or.inl hτ_lt
        refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
        have hdur := measurable_duration_blockSigma inst pIndep.coin (hmem_h .duration) i
        have hm_arr := measurable_arrival_blockSigma inst pIndep.coin (hmem_h .arrival)
        have hX : Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T cur)]
            (fun ω ↦ X τ ω k) :=
          (hX_meas τ k).mono (blockSigma_mono (histBlockSet_subset_strictPastBlockSet_of_lt hτ_lt
            |>.trans (strictPastBlockSet_subset_histBlockSet M.T cur))) le_rfl
        have husage : Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T cur)]
            (fun ω ↦ inst.usage τ i (inst.arrival τ ω) k ω) :=
          measurable_usage_of_arrival hm_arr
            fun j ↦ measurable_usage_blockSigma inst pIndep.coin (hmem_h .payoff) i j k
        exact measurable_mul_of
          (measurable_mul_of
            (measurable_ite_of (hdur measurableSet_Ici)
              (measurable_const_of _ 1) (measurable_const_of _ 0))
            husage)
          hX
      have hprev_bd : ∀ ω,
          0 ≤ (1 + S.eps) ^ ((γ / M.c i) *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) ∧
          (1 + S.eps) ^ ((γ / M.c i) *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) ≤
            (1 + S.eps) ^ ((m : ℝ)) := by
        intro ω
        refine ⟨Real.rpow_nonneg h1eps.le _,
          Real.rpow_le_rpow_of_exponent_le (by linarith [S.eps_pos]) ?_⟩
        have hsum_le : ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω ≤
            (m : ℝ) * M.aMax := by
          calc _ ≤ ∑ _τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), M.aMax :=
                Finset.sum_le_sum fun τ _ ↦ (hYstep_bounds τ ω).2
            _ ≤ (m : ℝ) * M.aMax := by
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ M.haMax.le
                have hcard : (Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m)).card ≤ m := by
                  have hsub : (Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m)).image Fin.val ⊆
                      Finset.range m := by
                    intro x hx
                    rw [Finset.mem_image] at hx
                    rcases hx with ⟨τ, hτ, rfl⟩
                    exact Finset.mem_range.mpr (Finset.mem_filter.mp hτ).2
                  calc _ = ((Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m)).image
                          Fin.val).card :=
                        (Finset.card_image_of_injective _ Fin.val_injective).symm
                    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
                    _ = m := Finset.card_range m
                exact_mod_cast hcard
        calc (γ / M.c i) * ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω
            ≤ (M.c i / M.aMax / M.c i) * ((m : ℝ) * M.aMax) :=
              mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le) hsum_le
                (Finset.sum_nonneg fun τ _ ↦ (hYstep_bounds τ ω).1)
                (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
          _ = (m : ℝ) := by field_simp [hci.ne', M.haMax.ne']
      by_cases hact : isActive cur
      · have hact_split : Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m + 1 ∧ isActive τ) =
            insert cur (Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m ∧ isActive τ)) := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, cur]
          constructor
          · rintro ⟨hlt, ha⟩
            by_cases heq : τ.val = m
            · left; exact heq
            · right; exact ⟨by omega, ha⟩
          · rintro (heq | ⟨hlt, ha⟩)
            · exact ⟨by omega, (Fin.ext heq : τ = cur) ▸ hact⟩
            · exact ⟨by omega, ha⟩
        have hnot_act : cur ∉ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m ∧ isActive τ) := by
          simp [cur]
        rw [hact_split, Finset.prod_insert hnot_act, mul_comm]
        have hpt : ∀ ω,
            ((1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
            ((1 + S.eps) ^ ((γ / M.c i) * Ystep cur ω)) ≤
            ((1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
            (1 + S.eps * ((γ / M.c i) * Ystep cur ω)) := by
          intro ω
          refine mul_le_mul_of_nonneg_left ?_ (hprev_bd ω).1
          have hx0 : 0 ≤ (γ / M.c i) * Ystep cur ω :=
            mul_nonneg (div_nonneg hγ0 hci.le) (hYstep_bounds cur ω).1
          have hx1 : (γ / M.c i) * Ystep cur ω ≤ 1 := by
            calc (γ / M.c i) * Ystep cur ω ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
                  mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le)
                    (hYstep_bounds cur ω).2 (hYstep_bounds cur ω).1
                    (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
              _ = 1 := by field_simp [hci.ne', M.haMax.ne']
          have hlin := rpow_le_one_add_mul_of_mem_Icc h1eps hx0 hx1
          linarith
        have hprev_int : Integrable (fun ω ↦ (1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) P :=
          Integrable.of_mem_Icc 0 ((1 + S.eps) ^ (m : ℝ))
            (hprev_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
              le_rfl).aemeasurable
            (Filter.Eventually.of_forall hprev_bd)
        have hcur_int : Integrable (fun ω ↦
            ((1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
            (1 + S.eps * ((γ / M.c i) * Ystep cur ω))) P := by
          refine Integrable.of_mem_Icc 0 ((1 + S.eps) ^ (m : ℝ) * (1 + S.eps)) ?_
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          · exact ((hprev_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
                le_rfl).mul
              (measurable_const.add (measurable_const.mul
                (measurable_const.mul (hYstep_meas cur))))).aemeasurable
          · constructor
            · refine mul_nonneg (hprev_bd ω).1 ?_
              have : 0 ≤ S.eps * ((γ / M.c i) * Ystep cur ω) :=
                mul_nonneg S.eps_pos.le
                  (mul_nonneg (div_nonneg hγ0 hci.le) (hYstep_bounds cur ω).1)
              linarith
            · refine mul_le_mul (hprev_bd ω).2 ?_ ?_ (Real.rpow_nonneg h1eps.le _)
              · have hx1 : (γ / M.c i) * Ystep cur ω ≤ 1 := by
                  calc (γ / M.c i) * Ystep cur ω ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
                        mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le)
                          (hYstep_bounds cur ω).2 (hYstep_bounds cur ω).1
                          (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
                    _ = 1 := by field_simp [hci.ne', M.haMax.ne']
                nlinarith [S.eps_pos]
              · have : 0 ≤ S.eps * ((γ / M.c i) * Ystep cur ω) :=
                  mul_nonneg S.eps_pos.le
                    (mul_nonneg (div_nonneg hγ0 hci.le) (hYstep_bounds cur ω).1)
                linarith
        have hlhs_int : Integrable (fun ω ↦
            ((1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
            ((1 + S.eps) ^ ((γ / M.c i) * Ystep cur ω))) P := by
          refine Integrable.of_mem_Icc 0 ((1 + S.eps) ^ ((m + 1 : ℕ) : ℝ)) ?_
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          · exact ((hprev_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
                le_rfl).mul
              (measurable_const.pow (measurable_const.mul (hYstep_meas cur)))).aemeasurable
          · constructor
            · exact mul_nonneg (hprev_bd ω).1 (Real.rpow_nonneg h1eps.le _)
            · have h2 : (1 + S.eps) ^ ((γ / M.c i) * Ystep cur ω) ≤ 1 + S.eps := by
                have hx1 : (γ / M.c i) * Ystep cur ω ≤ 1 := by
                  calc (γ / M.c i) * Ystep cur ω ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
                        mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le)
                          (hYstep_bounds cur ω).2 (hYstep_bounds cur ω).1
                          (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
                    _ = 1 := by field_simp [hci.ne', M.haMax.ne']
                calc _ ≤ (1 + S.eps) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by linarith [S.eps_pos]) hx1
                  _ = 1 + S.eps := Real.rpow_one _
              calc _ ≤ (1 + S.eps) ^ (m : ℝ) * (1 + S.eps) :=
                    mul_le_mul (hprev_bd ω).2 h2 (Real.rpow_nonneg h1eps.le _)
                      (Real.rpow_nonneg h1eps.le _)
                _ = (1 + S.eps) ^ ((m + 1 : ℕ) : ℝ) := by
                    rw [Nat.cast_add, Nat.cast_one, Real.rpow_add h1eps, Real.rpow_one]
        have hcross_bound :
            ∫ ω, ((1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
              Ystep cur ω ∂P ≤
            (M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) * M.aMax) *
              ∫ ω, (1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) ∂P := by
          set gap := (S.stageTime hr t₀).val - cur.val + 1
          have hdecomp : ∀ ω,
              ((1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                Ystep cur ω =
              ∑ j : J, ∑ k : K,
                ((if gap ≤ inst.duration cur i ω then (1 : ℝ) else 0) * inst.usage cur i j k ω) *
                (((1 + S.eps) ^ ((γ / M.c i) *
                  ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                 ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k)) := by
            intro ω
            dsimp only [Ystep]
            rw [Finset.mul_sum, Finset.sum_comm]
            rw [Finset.sum_eq_single (inst.arrival cur ω)]
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [↓reduceIte, one_mul, gap]
              ring
            · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hterm_int : ∀ (j : J) (k : K), Integrable (fun ω ↦
              ((if gap ≤ inst.duration cur i ω then (1 : ℝ) else 0) * inst.usage cur i j k ω) *
              (((1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
               ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k))) P := by
            intro j k
            refine Integrable.of_mem_Icc 0 (M.aMax * (1 + S.eps) ^ (m : ℝ)) ?_
              (Filter.Eventually.of_forall fun ω ↦ ?_)
            · have hm1 : Measurable (fun ω ↦
                  (if gap ≤ inst.duration cur i ω then (1 : ℝ) else 0) * inst.usage cur i j k ω) :=
                (Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas cur i))
                  measurable_const measurable_const).mul (inst.usage_meas cur i j k)
              have hm2 : Measurable (fun ω ↦
                  ((1 + S.eps) ^ ((γ / M.c i) *
                    ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                  ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k)) :=
                (hprev_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
                    le_rfl).mul
                  ((Measurable.ite ((inst.arrival_meas cur) (measurableSet_singleton j))
                    measurable_const measurable_const).mul
                    ((hX_meas cur k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
                      le_rfl))
              exact (hm1.mul hm2).aemeasurable
            · constructor
              · refine mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
                  (inst.usage_bounds cur i j k ω).1) (mul_nonneg (hprev_bd ω).1
                  (mul_nonneg (by split_ifs <;> norm_num) (hX_nonneg cur ω k)))
              · have ha : (if gap ≤ inst.duration cur i ω then (1 : ℝ) else 0) *
                    inst.usage cur i j k ω ≤ M.aMax := by
                  split_ifs
                  · simpa using (inst.usage_bounds cur i j k ω).2
                  · simpa using M.haMax.le
                have hb : ((1 + S.eps) ^ ((γ / M.c i) *
                      ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                    ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k) ≤
                    (1 + S.eps) ^ (m : ℝ) := by
                  have hw1 : (if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k ≤ 1 := by
                    split_ifs
                    · simpa using hX_le_one cur ω k
                    · simp
                  calc _ ≤ (1 + S.eps) ^ (m : ℝ) * 1 :=
                        mul_le_mul (hprev_bd ω).2 hw1
                          (mul_nonneg (by split_ifs <;> norm_num) (hX_nonneg cur ω k))
                          (Real.rpow_nonneg h1eps.le _)
                    _ = (1 + S.eps) ^ (m : ℝ) := mul_one _
                exact mul_le_mul ha hb (mul_nonneg (hprev_bd ω).1
                  (mul_nonneg (by split_ifs <;> norm_num) (hX_nonneg cur ω k))) M.haMax.le
          have hw_int : ∀ (j : J) (k : K), Integrable (fun ω ↦
              ((1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
              ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k)) P := by
            intro j k
            refine Integrable.of_mem_Icc 0 ((1 + S.eps) ^ (m : ℝ)) ?_
              (Filter.Eventually.of_forall fun ω ↦ ?_)
            · exact ((hprev_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
                  le_rfl).mul
                ((Measurable.ite ((inst.arrival_meas cur) (measurableSet_singleton j))
                  measurable_const measurable_const).mul
                  ((hX_meas cur k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
                    le_rfl))).aemeasurable
            · constructor
              · exact mul_nonneg (hprev_bd ω).1
                  (mul_nonneg (by split_ifs <;> norm_num) (hX_nonneg cur ω k))
              · have hw1 : (if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k ≤ 1 := by
                  split_ifs
                  · simpa using hX_le_one cur ω k
                  · simp
                calc _ ≤ (1 + S.eps) ^ (m : ℝ) * 1 :=
                      mul_le_mul (hprev_bd ω).2 hw1
                        (mul_nonneg (by split_ifs <;> norm_num) (hX_nonneg cur ω k))
                        (Real.rpow_nonneg h1eps.le _)
                  _ = (1 + S.eps) ^ (m : ℝ) := mul_one _
          simp_rw [hdecomp]
          rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int j k]
          simp_rw [integral_finsetSum _ fun k _ ↦ hterm_int _ k]
          have hfact : ∀ (j : J) (k : K),
              ∫ ω, ((if gap ≤ inst.duration cur i ω then (1 : ℝ) else 0) * inst.usage cur i j k ω) *
                (((1 + S.eps) ^ ((γ / M.c i) *
                  ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                 ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k)) ∂P =
              (M.tailProb i gap * M.a i j k) *
                ∫ ω, ((1 + S.eps) ^ ((γ / M.c i) *
                  ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                  ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k) ∂P := by
            intro j k
            have hm1 : Measurable[blockSigma (atomBlock inst pIndep.coin)
                (outcomeBlockSet M.T cur)]
                (fun ω ↦ (if gap ≤ inst.duration cur i ω then (1 : ℝ) else 0) *
                  inst.usage cur i j k ω) :=
              measurable_mul_of
                (measurable_ite_of
                  ((measurable_duration_blockSigma inst pIndep.coin
                    (by simp : (cur, AtomKind.duration) ∈ outcomeBlockSet M.T cur) i)
                    measurableSet_Ici)
                  (measurable_const_of _ 1) (measurable_const_of _ 0))
                (measurable_usage_blockSigma inst pIndep.coin
                  (by simp : (cur, AtomKind.payoff) ∈ outcomeBlockSet M.T cur) i j k)
            have hm2 : Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T cur)]
                (fun ω ↦ ((1 + S.eps) ^ ((γ / M.c i) *
                  ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                  ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k)) :=
              measurable_mul_of hprev_meas
                (measurable_mul_of
                  (measurable_ite_of
                    ((measurable_arrival_blockSigma inst pIndep.coin
                      (by simp : (cur, AtomKind.arrival) ∈ histBlockSet M.T cur))
                      (measurableSet_singleton j))
                    (measurable_const_of _ 1) (measurable_const_of _ 0))
                  (hX_meas cur k))
            have hind_fun := indepFun_of_disjoint_blocks inst pIndep
              (disjoint_outcomeBlockSet_histBlockSet M.T cur) hm1 hm2
            rw [show (∫ a, ((if gap ≤ inst.duration cur i a then (1 : ℝ) else 0) *
                  inst.usage cur i j k a) *
                  (((1 + S.eps) ^ ((γ / M.c i) *
                    ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ a)) *
                   ((if inst.arrival cur a = j then (1 : ℝ) else 0) * X cur a k)) ∂P) =
                ∫ a, ((fun ω ↦ (if gap ≤ inst.duration cur i ω then (1 : ℝ) else 0) *
                    inst.usage cur i j k ω) *
                  (fun ω ↦ ((1 + S.eps) ^ ((γ / M.c i) *
                    ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                   ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k))) a ∂P from rfl,
              hind_fun.integral_mul_eq_mul_integral
                (hm1.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
                  le_rfl).aestronglyMeasurable
                (hm2.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
                  le_rfl).aestronglyMeasurable,
              integral_tail_mul_usage inst cur i gap j k]
          simp_rw [hfact]
          calc ∑ j : J, ∑ k : K, (M.tailProb i gap * M.a i j k) *
                ∫ ω, ((1 + S.eps) ^ ((γ / M.c i) *
                  ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                  ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k) ∂P
              ≤ ∑ j : J, ∑ k : K, (M.tailProb i gap * M.aMax) *
                  ∫ ω, ((1 + S.eps) ^ ((γ / M.c i) *
                    ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                    ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k) ∂P := by
                refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (M.ha_le i j k) (M.htail_nonneg i gap)) ?_
                refine integral_nonneg fun ω ↦ mul_nonneg (hprev_bd ω).1
                  (mul_nonneg (by split_ifs <;> norm_num) (hX_nonneg cur ω k))
            _ = (M.tailProb i gap * M.aMax) *
                  ∫ ω, ∑ j : J, ∑ k : K,
                    ((1 + S.eps) ^ ((γ / M.c i) *
                      ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                    ((if inst.arrival cur ω = j then (1 : ℝ) else 0) * X cur ω k) ∂P := by
                simp_rw [← Finset.mul_sum]
                congr 1
                simp_rw [← integral_finsetSum _ fun k _ ↦ hw_int _ k]
                rw [← integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hw_int j k]
                congr 1
                ext ω
                simp_rw [← Finset.mul_sum]
            _ = (M.tailProb i gap * M.aMax) *
                  ∫ ω, (1 + S.eps) ^ ((γ / M.c i) *
                    ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) ∂P := by
                congr 1
                refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
                dsimp only
                rw [Finset.sum_eq_single (inst.arrival cur ω)]
                · simp [← Finset.mul_sum, hX_sum cur ω]
                · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hstep_exp :
            1 + S.eps * ((γ / M.c i) *
              (M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) * M.aMax)) ≤
            Real.exp (S.eps * M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1)) := by
          have h1 : S.eps * ((γ / M.c i) *
              (M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) * M.aMax)) ≤
              S.eps * M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) := by
            have hcap_le : (γ / M.c i) * M.aMax ≤ 1 := by
              calc (γ / M.c i) * M.aMax ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
                    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hγ_cap i) hci.le)
                      M.haMax.le
                _ = 1 := by field_simp [hci.ne', M.haMax.ne']
            have hnn : 0 ≤ S.eps * M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) :=
              mul_nonneg S.eps_pos.le (M.htail_nonneg i _)
            calc S.eps * ((γ / M.c i) *
                  (M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) * M.aMax))
                = (S.eps * M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1)) *
                    ((γ / M.c i) * M.aMax) := by ring
              _ ≤ (S.eps * M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1)) * 1 :=
                    mul_le_mul_of_nonneg_left hcap_le hnn
              _ = S.eps * M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) := mul_one _
          calc 1 + S.eps * ((γ / M.c i) *
                (M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) * M.aMax))
              ≤ 1 + S.eps * M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) := by linarith
            _ ≤ Real.exp (S.eps * M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1)) := by
                linarith [Real.add_one_le_exp
                  (S.eps * M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1))]
        have hlin_int :
            ∫ ω, ((1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
              (1 + S.eps * ((γ / M.c i) * Ystep cur ω)) ∂P =
            (∫ ω, (1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) ∂P) +
            S.eps * (γ / M.c i) *
              ∫ ω, ((1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                Ystep cur ω ∂P := by
          have hexp2 : (fun ω ↦
              ((1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
              (1 + S.eps * ((γ / M.c i) * Ystep cur ω))) =
              fun ω ↦
                ((1 + S.eps) ^ ((γ / M.c i) *
                  ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) +
                (S.eps * (γ / M.c i)) *
                  (((1 + S.eps) ^ ((γ / M.c i) *
                    ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                   Ystep cur ω) := by
            ext ω; ring
          have hprod_int : Integrable (fun ω ↦
              ((1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
              Ystep cur ω) P := by
            refine Integrable.of_mem_Icc 0 ((1 + S.eps) ^ (m : ℝ) * M.aMax) ?_
              (Filter.Eventually.of_forall fun ω ↦ ?_)
            · exact ((hprev_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
                  le_rfl).mul
                (hYstep_meas cur)).aemeasurable
            · exact ⟨mul_nonneg (hprev_bd ω).1 (hYstep_bounds cur ω).1,
                mul_le_mul (hprev_bd ω).2 (hYstep_bounds cur ω).2
                  (hYstep_bounds cur ω).1 (Real.rpow_nonneg h1eps.le _)⟩
          rw [hexp2, integral_add hprev_int (hprod_int.const_mul _), integral_const_mul]
        calc ∫ ω, ((1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
              ((1 + S.eps) ^ ((γ / M.c i) * Ystep cur ω)) ∂P
            ≤ ∫ ω, ((1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                (1 + S.eps * ((γ / M.c i) * Ystep cur ω)) ∂P :=
              integral_mono hlhs_int hcur_int hpt
          _ = (∫ ω, (1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) ∂P) +
              S.eps * (γ / M.c i) *
                ∫ ω, ((1 + S.eps) ^ ((γ / M.c i) *
                  ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
                  Ystep cur ω ∂P := hlin_int
          _ ≤ (∫ ω, (1 + S.eps) ^ ((γ / M.c i) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) ∂P) +
              S.eps * (γ / M.c i) *
                ((M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) * M.aMax) *
                  ∫ ω, (1 + S.eps) ^ ((γ / M.c i) *
                    ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) ∂P) := by
              gcongr
              exact mul_nonneg S.eps_pos.le (div_nonneg hγ0 hci.le)
          _ = (1 + S.eps * ((γ / M.c i) *
                (M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1) * M.aMax))) *
                ∫ ω, (1 + S.eps) ^ ((γ / M.c i) *
                  ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) ∂P := by
              ring
          _ ≤ (∏ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m ∧ isActive τ),
                Real.exp (S.eps * M.tailProb i ((S.stageTime hr t₀).val - τ.val + 1))) *
              Real.exp (S.eps * M.tailProb i ((S.stageTime hr t₀).val - cur.val + 1)) := by
              exact (mul_le_mul hstep_exp (ih (Nat.le_of_succ_le hm))
                (integral_nonneg fun ω ↦ (hprev_bd ω).1) (Real.exp_nonneg _)).trans_eq
                (mul_comm _ _)
      · have hact_same : Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m + 1 ∧ isActive τ) =
            Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m ∧ isActive τ) := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, ha⟩
            have hne : τ.val ≠ m := by
              intro heq
              have htau : τ = cur := Fin.ext heq
              exact hact (htau ▸ ha)
            exact ⟨by omega, ha⟩
          · rintro ⟨hlt, ha⟩
            exact ⟨by omega, ha⟩
        rw [hact_same]
        have hae : (fun ω ↦
            ((1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω)) *
            ((1 + S.eps) ^ ((γ / M.c i) * Ystep cur ω))) =ᵐ[P]
            fun ω ↦ (1 + S.eps) ^ ((γ / M.c i) *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m), Ystep τ ω) := by
          filter_upwards [hYstep_idle_ae cur hact] with ω hy0
          simp [hy0]
        rw [integral_congr_ae hae]
        exact ih (Nat.le_of_succ_le hm)
  have hprod_le :
      (∏ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r ∧ isActive τ),
        Real.exp (S.eps * M.tailProb i ((S.stageTime hr t₀).val - τ.val + 1))) ≤
      Real.exp (S.eps * ∑ u ∈ Finset.Icc (dBar + 1) M.dMax, M.tailProb i u) := by
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ S.eps_pos.le
    let fGap : Fin M.T → ℕ := fun τ ↦ (S.stageTime hr t₀).val - τ.val + 1
    let activeSet := Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r ∧ isActive τ)
    have ht₀_ge : S.stageLen r ≤ (S.stageTime hr t₀).val := by
      simp [StageSchedule.stageTime_val]
    have hinj : Set.InjOn fGap activeSet := by
      intro τ₁ h₁ τ₂ h₂ heq
      have hτ₁_lt : τ₁.val < S.stageLen r := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.1
      have hτ₂_lt : τ₂.val < S.stageLen r := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2.1
      dsimp only [fGap] at heq
      ext
      omega
    have hsum_img : ∑ τ ∈ activeSet, M.tailProb i (fGap τ) =
        ∑ u ∈ activeSet.image fGap, M.tailProb i u :=
      (Finset.sum_image hinj).symm
    rw [hsum_img]
    have hsplit_img : ∑ u ∈ activeSet.image fGap, M.tailProb i u =
        (∑ u ∈ (activeSet.image fGap).filter (fun u ↦ u ≤ M.dMax), M.tailProb i u) +
        (∑ u ∈ (activeSet.image fGap).filter (fun u ↦ ¬ u ≤ M.dMax), M.tailProb i u) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit_img]
    have hzero_hi :
        ∑ u ∈ (activeSet.image fGap).filter (fun u ↦ ¬ u ≤ M.dMax), M.tailProb i u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hnot : M.dMax < u := Nat.lt_of_not_le (Finset.mem_filter.mp hu).2
      exact M.htail_zero i u hnot
    rw [hzero_hi, add_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ ↦ M.htail_nonneg i u
    intro u hu
    rw [Finset.mem_filter, Finset.mem_image] at hu
    rcases hu with ⟨⟨τ, hτ, rfl⟩, hle_d⟩
    rw [Finset.mem_filter] at hτ
    rw [Finset.mem_Icc]
    exact ⟨carryover_step_gap_ge S hr t₀ hτ.2.1 hτ.2.2, hle_d⟩
  exact (hprefix (S.stageLen r) le_rfl).trans hprod_le

/-! ### Single-Step MGF Bounds under the Offline Static Policy `S` -/

lemma static_step_res_mgf_le [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax)
    {xStar : J → K → ℝ} {lamStar : ℝ} (hx_feas : IsLPSSFeasible M xStar lamStar)
    (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (τ t₀ : Fin (S.stageLen r)) (i : Ic) :
    ∫ ω, (1 + S.eps) ^ ((γ / M.c i) *
      stageY inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ t₀ ω) ∂P ≤
      1 + S.eps * (γ * M.tailProb i (t₀.val - τ.val + 1) / (M.d i * (1 + S.eps))) := by
  classical
  have _ : IsProbabilityMeasure P := inst.hP
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hci : 0 < M.c i := M.hc_pos i
  have hdi : 0 < M.d i := M.hd_pos i
  have htail_nn : 0 ≤ M.tailProb i (t₀.val - τ.val + 1) := M.htail_nonneg i _
  have hq_dist : ∀ j : J, IsProbDist (staticDist M xStar S.eps j) :=
    fun j ↦ staticDist_isProbDist M hx_feas.nonneg hx_feas.sum_le_one S.eps_pos j
  by_cases hbuf : τ.val + dBar < S.stageLen r
  · set t := S.stageTime hr τ
    set gap := t₀.val - τ.val + 1
    let Ycur : Ω → ℝ := fun ω ↦
      stageY inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ t₀ ω
    have hYcur_eq : ∀ ω, Ycur ω =
        ∑ j : J, ∑ k : K,
          ((if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) * inst.usage t i j k ω) *
          ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
            (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
             then (1 : ℝ) else 0)) := by
      intro ω
      dsimp only [Ycur]
      rw [stageY_def, staticStageActions_apply, ite_eq_left_of_eq_true _ _ (eq_true hbuf)]
      rw [Finset.sum_eq_single (inst.arrival t ω)]
      · rw [Finset.sum_eq_single
            (staticAction M (staticDist M xStar S.eps (inst.arrival t ω)) (pIndep.coin t ω))]
        · simp [t, gap]
        · intro k _ hk; simp [Ne.symm hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hYcur_meas : Measurable Ycur := by
      have heq : Ycur = fun ω ↦
          ∑ j : J, ∑ k : K,
            ((if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) * inst.usage t i j k ω) *
            ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
              (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
               then (1 : ℝ) else 0)) := funext hYcur_eq
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      have hm1 : Measurable (fun ω ↦
          (if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) * inst.usage t i j k ω) :=
        (Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas t i))
          measurable_const measurable_const).mul (inst.usage_meas t i j k)
      have hm2 := measurable_arrival_mul_staticAction_ind inst pIndep
        (staticDist M xStar S.eps j) t j k
      exact hm1.mul hm2
    have hYcur_bd : ∀ ω, 0 ≤ Ycur ω ∧ Ycur ω ≤ M.aMax := by
      intro ω
      dsimp only [Ycur]
      rw [stageY_def]
      split_ifs
      · exact inst.usage_bounds t i _ _ ω
      · exact ⟨le_rfl, M.haMax.le⟩
    have hpt : ∀ ω, (1 + S.eps) ^ ((γ / M.c i) * Ycur ω) ≤
        1 + S.eps * ((γ / M.c i) * Ycur ω) := by
      intro ω
      have hx0 : 0 ≤ (γ / M.c i) * Ycur ω :=
        mul_nonneg (div_nonneg hγ0 hci.le) (hYcur_bd ω).1
      have hx1 : (γ / M.c i) * Ycur ω ≤ 1 := by
        calc (γ / M.c i) * Ycur ω ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
              mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le)
                (hYcur_bd ω).2 (hYcur_bd ω).1
                (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
          _ = 1 := by field_simp [hci.ne', M.haMax.ne']
      have hlin := rpow_le_one_add_mul_of_mem_Icc h1eps hx0 hx1
      linarith
    have hYcur_mean : ∫ ω, Ycur ω ∂P =
        ∑ j : J, ∑ k : K,
          (M.tailProb i gap * M.a i j k) * (M.p j * staticDist M xStar S.eps j k) := by
      have heq : Ycur = fun ω ↦
          ∑ j : J, ∑ k : K,
            ((if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) * inst.usage t i j k ω) *
            ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
              (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
               then (1 : ℝ) else 0)) := funext hYcur_eq
      rw [heq]
      have hterm_int : ∀ (j : J) (k : K), Integrable (fun ω ↦
          ((if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) * inst.usage t i j k ω) *
          ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
            (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
             then (1 : ℝ) else 0))) P := by
        intro j k
        refine Integrable.of_mem_Icc 0 M.aMax ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
        · have hm1 : Measurable (fun ω ↦
              (if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) * inst.usage t i j k ω) :=
            (Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas t i))
              measurable_const measurable_const).mul (inst.usage_meas t i j k)
          have hm2 := measurable_arrival_mul_staticAction_ind inst pIndep
            (staticDist M xStar S.eps j) t j k
          exact (hm1.mul hm2).aemeasurable
        · constructor
          · refine mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
              (inst.usage_bounds t i j k ω).1) (mul_nonneg (by split_ifs <;> norm_num)
              (by split_ifs <;> norm_num))
          · have ha : (if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) * inst.usage t i j k ω ≤
                M.aMax := by
              split_ifs
              · simpa using (inst.usage_bounds t i j k ω).2
              · simpa using M.haMax.le
            have hb : (if inst.arrival t ω = j then (1 : ℝ) else 0) *
                (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
                 then (1 : ℝ) else 0) ≤ 1 := by
              split_ifs <;> norm_num
            have hnn1 : 0 ≤ (if inst.arrival t ω = j then (1 : ℝ) else 0) *
                (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
                 then (1 : ℝ) else 0) :=
              mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
            calc _ ≤ M.aMax * 1 := mul_le_mul ha hb hnn1 M.haMax.le
              _ = M.aMax := mul_one _
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int j k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hterm_int j k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hm_out : Measurable[blockSigma (atomBlock inst pIndep.coin) (outcomeBlockSet M.T t)]
          (fun ω ↦ (if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) * inst.usage t i j k ω) :=
        measurable_mul_of
          (measurable_ite_of
            ((measurable_duration_blockSigma inst pIndep.coin
              (by simp : (t, AtomKind.duration) ∈ outcomeBlockSet M.T t) i)
              measurableSet_Ici)
            (measurable_const_of _ 1) (measurable_const_of _ 0))
          (measurable_usage_blockSigma inst pIndep.coin
            (by simp : (t, AtomKind.payoff) ∈ outcomeBlockSet M.T t) i j k)
      have hm_ac : Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T t)]
          (fun ω ↦ (if inst.arrival t ω = j then (1 : ℝ) else 0) *
            (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
             then (1 : ℝ) else 0)) :=
        measurable_mul_of
          (measurable_ite_of
            ((measurable_arrival_blockSigma inst pIndep.coin
              (by simp : (t, AtomKind.arrival) ∈ histBlockSet M.T t))
              (measurableSet_singleton j))
            (measurable_const_of _ 1) (measurable_const_of _ 0))
          (measurable_comp_of (measurable_staticAction_eq_ind M (staticDist M xStar S.eps j) k)
            (measurable_coin_blockSigma inst pIndep.coin
              (by simp : (t, AtomKind.coin) ∈ histBlockSet M.T t)))
      have hind_oa :=
        (indepFun_of_disjoint_blocks inst pIndep
          (disjoint_outcomeBlockSet_histBlockSet M.T t) hm_out hm_ac).integral_mul_eq_mul_integral
          (hm_out.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas
            (outcomeBlockSet M.T t)) le_rfl).aestronglyMeasurable
          (hm_ac.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas
            (histBlockSet M.T t)) le_rfl).aestronglyMeasurable
      rw [show (∫ a, ((if gap ≤ inst.duration t i a then (1 : ℝ) else 0) * inst.usage t i j k a) *
          ((if inst.arrival t a = j then (1 : ℝ) else 0) *
            if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t a) = k
            then (1 : ℝ) else 0) ∂P) =
          ∫ a, ((fun ω ↦ (if gap ≤ inst.duration t i ω then (1 : ℝ) else 0) *
              inst.usage t i j k ω) *
            (fun ω ↦ (if inst.arrival t ω = j then (1 : ℝ) else 0) *
              if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
              then (1 : ℝ) else 0)) a ∂P from rfl,
        hind_oa, integral_tail_mul_usage inst t i gap j k,
        integral_arrival_mul_staticAction inst pIndep (hq_dist j) t j k]
    have hYcur_mean_le : ∫ ω, Ycur ω ∂P ≤
        M.tailProb i gap * (M.c i / (M.d i * (1 + S.eps))) := by
      rw [hYcur_mean]
      have hsum_eq : ∑ j : J, ∑ k : K,
          (M.tailProb i gap * M.a i j k) * (M.p j * staticDist M xStar S.eps j k) =
          (M.tailProb i gap / (M.d i * (1 + S.eps))) *
            ∑ j : J, ∑ k : K, M.p j * M.a i j k * M.d i * xStar j k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = M.kNull
        · subst hk
          simp [M.ha_kNull]
        · rw [staticDist_def, ite_eq_right_of_eq_false _ _ (eq_false hk)]
          field_simp [hdi.ne', h1eps.ne']
      rw [hsum_eq]
      have hfeas := hx_feas.usage_le i
      calc (M.tailProb i gap / (M.d i * (1 + S.eps))) *
            ∑ j : J, ∑ k : K, M.p j * M.a i j k * M.d i * xStar j k
          ≤ (M.tailProb i gap / (M.d i * (1 + S.eps))) * M.c i :=
            mul_le_mul_of_nonneg_left hfeas (div_nonneg htail_nn (mul_nonneg hdi.le h1eps.le))
        _ = M.tailProb i gap * (M.c i / (M.d i * (1 + S.eps))) := by ring
    have hlhs_int : Integrable (fun ω ↦ (1 + S.eps) ^ ((γ / M.c i) * Ycur ω)) P := by
      refine Integrable.of_mem_Icc 0 (1 + S.eps) ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact (measurable_const.pow (measurable_const.mul hYcur_meas)).aemeasurable
      · refine ⟨Real.rpow_nonneg h1eps.le _, ?_⟩
        have hx1 : (γ / M.c i) * Ycur ω ≤ 1 := by
          calc (γ / M.c i) * Ycur ω ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
                mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le)
                  (hYcur_bd ω).2 (hYcur_bd ω).1
                  (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
            _ = 1 := by field_simp [hci.ne', M.haMax.ne']
        calc _ ≤ (1 + S.eps) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [S.eps_pos]) hx1
          _ = 1 + S.eps := Real.rpow_one _
    have hrhs_int : Integrable (fun ω ↦ 1 + S.eps * ((γ / M.c i) * Ycur ω)) P :=
      (integrable_const 1).add (((Integrable.of_mem_Icc 0 M.aMax hYcur_meas.aemeasurable
        (Filter.Eventually.of_forall hYcur_bd)).const_mul (γ / M.c i)).const_mul S.eps)
    calc ∫ ω, (1 + S.eps) ^ ((γ / M.c i) * Ycur ω) ∂P
        ≤ ∫ ω, (1 + S.eps * ((γ / M.c i) * Ycur ω)) ∂P :=
          integral_mono hlhs_int hrhs_int hpt
      _ = 1 + S.eps * ((γ / M.c i) * ∫ ω, Ycur ω ∂P) := by
          have hint_sc : Integrable (fun ω ↦ S.eps * ((γ / M.c i) * Ycur ω)) P :=
            ((Integrable.of_mem_Icc 0 M.aMax hYcur_meas.aemeasurable
              (Filter.Eventually.of_forall hYcur_bd)).const_mul (γ / M.c i)).const_mul S.eps
          rw [integral_add (integrable_const 1) hint_sc, integral_const, probReal_univ, one_smul,
            integral_const_mul, integral_const_mul]
      _ ≤ 1 + S.eps * ((γ / M.c i) * (M.tailProb i gap * (M.c i / (M.d i * (1 + S.eps))))) := by
          gcongr
          exact S.eps_pos.le
      _ = 1 + S.eps * (γ * M.tailProb i gap / (M.d i * (1 + S.eps))) := by
          field_simp [hci.ne']
  · have hae : (fun ω ↦ (1 + S.eps) ^ ((γ / M.c i) *
        stageY inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ t₀ ω)) =ᵐ[P]
        fun _ ↦ (1 : ℝ) := by
      have hknull_ae : ∀ᵐ ω ∂P, ∀ j : J, inst.usage (S.stageTime hr τ) i j M.kNull ω = 0 := by
        rw [ae_all_iff]
        intro j
        have hint : ∫ ω, inst.usage (S.stageTime hr τ) i j M.kNull ω ∂P = 0 := by
          rw [inst.usage_mean, M.ha_kNull]
        have hnn : 0 ≤ᵐ[P] inst.usage (S.stageTime hr τ) i j M.kNull :=
          Filter.Eventually.of_forall fun ω ↦ (inst.usage_bounds _ i j M.kNull ω).1
        have hable : Integrable (inst.usage (S.stageTime hr τ) i j M.kNull) P :=
          Integrable.of_mem_Icc 0 M.aMax (inst.usage_meas _ i j M.kNull).aemeasurable
            (Filter.Eventually.of_forall fun ω ↦ inst.usage_bounds _ i j M.kNull ω)
        exact (integral_eq_zero_iff_of_nonneg_ae hnn hable).mp hint
      filter_upwards [hknull_ae] with ω hknull
      rw [stageY_def, staticStageActions_apply, ite_eq_right_of_eq_false _ _ (eq_false hbuf)]
      simp [hknull]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    have hnn : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ.val + 1) / (M.d i * (1 + S.eps))) :=
      mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 htail_nn) (mul_nonneg hdi.le h1eps.le))
    linarith

lemma static_step_rew_mgf_le [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (η : ℝ)
    {xStar : J → K → ℝ} {lamStar lam : ℝ} (hx_feas : IsLPSSFeasible M xStar lamStar)
    (_hlam0 : 0 ≤ lam) (hlam_le : lam ≤ lamStar)
    (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (τ : Fin (S.stageLen r)) (hbuf : τ.val + dBar < S.stageLen r) (i : Ir) :
    ∫ ω, (1 - epsZEff M S η r lam) ^ ((1 / M.wMax) *
      stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) ∂P ≤
      1 - epsZEff M S η r lam * (lam / (M.wMax * (1 + S.eps))) := by
  classical
  have _ : IsProbabilityMeasure P := inst.hP
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hwMax : 0 < M.wMax := M.hwMax
  set ez := epsZEff M S η r lam
  have hez0 : 0 ≤ ez := epsZEff_nonneg M S η r lam
  have hez1 : ez ≤ 1 / 2 := epsZEff_le_half M S η r lam
  have h1ez : 0 < 1 - ez := by linarith
  have hq_dist : ∀ j : J, IsProbDist (staticDist M xStar S.eps j) :=
    fun j ↦ staticDist_isProbDist M hx_feas.nonneg hx_feas.sum_le_one S.eps_pos j
  set t := S.stageTime hr τ
  let Zcur : Ω → ℝ := fun ω ↦
    stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω
  have hZcur_eq : ∀ ω, Zcur ω =
      ∑ j : J, ∑ k : K,
        inst.reward t i j k ω *
        ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
          (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
           then (1 : ℝ) else 0)) := by
    intro ω
    dsimp only [Zcur]
    rw [stageZ_def, staticStageActions_apply, ite_eq_left_of_eq_true _ _ (eq_true hbuf)]
    rw [Finset.sum_eq_single (inst.arrival t ω)]
    · rw [Finset.sum_eq_single
          (staticAction M (staticDist M xStar S.eps (inst.arrival t ω)) (pIndep.coin t ω))]
      · simp [t]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hZcur_meas : Measurable Zcur := by
    have heq : Zcur = fun ω ↦
        ∑ j : J, ∑ k : K,
          inst.reward t i j k ω *
          ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
            (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
             then (1 : ℝ) else 0)) := funext hZcur_eq
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hm2 := measurable_arrival_mul_staticAction_ind inst pIndep
      (staticDist M xStar S.eps j) t j k
    exact (inst.reward_meas t i j k).mul hm2
  have hZcur_bd : ∀ ω, 0 ≤ Zcur ω ∧ Zcur ω ≤ M.wMax := by
    intro ω
    dsimp only [Zcur]
    rw [stageZ_def]
    exact inst.reward_bounds t i _ _ ω
  have hpt : ∀ ω, (1 - ez) ^ ((1 / M.wMax) * Zcur ω) ≤
      1 - ez * ((1 / M.wMax) * Zcur ω) := by
    intro ω
    have hx0 : 0 ≤ (1 / M.wMax) * Zcur ω :=
      mul_nonneg (div_nonneg zero_le_one hwMax.le) (hZcur_bd ω).1
    have hx1 : (1 / M.wMax) * Zcur ω ≤ 1 := by
      calc (1 / M.wMax) * Zcur ω ≤ (1 / M.wMax) * M.wMax :=
            mul_le_mul_of_nonneg_left (hZcur_bd ω).2 (div_nonneg zero_le_one hwMax.le)
        _ = 1 := one_div_mul_cancel hwMax.ne'
    have hlin := rpow_le_one_add_mul_of_mem_Icc h1ez hx0 hx1
    linarith
  have hZcur_mean : ∫ ω, Zcur ω ∂P =
      ∑ j : J, ∑ k : K, M.w i j k * (M.p j * staticDist M xStar S.eps j k) := by
    have heq : Zcur = fun ω ↦
        ∑ j : J, ∑ k : K,
          inst.reward t i j k ω *
          ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
            (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
             then (1 : ℝ) else 0)) := funext hZcur_eq
    rw [heq]
    have hterm_int : ∀ (j : J) (k : K), Integrable (fun ω ↦
        inst.reward t i j k ω *
        ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
          (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
           then (1 : ℝ) else 0))) P := by
      intro j k
      refine Integrable.of_mem_Icc 0 M.wMax ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · have hm2 := measurable_arrival_mul_staticAction_ind inst pIndep
          (staticDist M xStar S.eps j) t j k
        exact ((inst.reward_meas t i j k).mul hm2).aemeasurable
      · constructor
        · exact mul_nonneg (inst.reward_bounds t i j k ω).1
            (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
        · have hb : (if inst.arrival t ω = j then (1 : ℝ) else 0) *
              (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
               then (1 : ℝ) else 0) ≤ 1 := by
            by_cases ha_eq : inst.arrival t ω = j <;>
              by_cases hc_eq : staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k <;>
              simp [ha_eq, hc_eq]
          have hnn1 : 0 ≤ (if inst.arrival t ω = j then (1 : ℝ) else 0) *
              (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
               then (1 : ℝ) else 0) :=
            mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
          calc inst.reward t i j k ω * ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
                if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
                then (1 : ℝ) else 0) ≤ M.wMax * 1 :=
                mul_le_mul (inst.reward_bounds t i j k ω).2 hb hnn1 hwMax.le
            _ = M.wMax := mul_one _
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hterm_int j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm_out : Measurable[blockSigma (atomBlock inst pIndep.coin) ({(t, AtomKind.payoff)})]
        (inst.reward t i j k) :=
      measurable_reward_blockSigma inst pIndep.coin (Set.mem_singleton _) i j k
    have hm_ac : Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T t)]
        (fun ω ↦ (if inst.arrival t ω = j then (1 : ℝ) else 0) *
          (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
           then (1 : ℝ) else 0)) :=
      measurable_mul_of
        (measurable_ite_of
          ((measurable_arrival_blockSigma inst pIndep.coin
            (by simp : (t, AtomKind.arrival) ∈ histBlockSet M.T t))
            (measurableSet_singleton j))
          (measurable_const_of _ 1) (measurable_const_of _ 0))
        (measurable_comp_of (measurable_staticAction_eq_ind M (staticDist M xStar S.eps j) k)
          (measurable_coin_blockSigma inst pIndep.coin
            (by simp : (t, AtomKind.coin) ∈ histBlockSet M.T t)))
    have hind_oa :=
      (indepFun_of_disjoint_blocks inst pIndep
        (disjoint_payoff_histBlockSet M.T t) hm_out hm_ac).integral_mul_eq_mul_integral
        (hm_out.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas
          {(t, AtomKind.payoff)}) le_rfl).aestronglyMeasurable
        (hm_ac.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas
          (histBlockSet M.T t)) le_rfl).aestronglyMeasurable
    rw [show (∫ a, inst.reward t i j k a *
        ((if inst.arrival t a = j then (1 : ℝ) else 0) *
          if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t a) = k
          then (1 : ℝ) else 0) ∂P) =
        ∫ a, (inst.reward t i j k *
          (fun ω ↦ (if inst.arrival t ω = j then (1 : ℝ) else 0) *
            if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
            then (1 : ℝ) else 0)) a ∂P from rfl,
      hind_oa, inst.reward_mean,
      integral_arrival_mul_staticAction inst pIndep (hq_dist j) t j k]
  have hZcur_mean_ge : lam / (1 + S.eps) ≤ ∫ ω, Zcur ω ∂P := by
    rw [hZcur_mean]
    have hsum_eq : ∑ j : J, ∑ k : K, M.w i j k * (M.p j * staticDist M xStar S.eps j k) =
        (∑ j : J, ∑ k : K, M.p j * M.w i j k * xStar j k) / (1 + S.eps) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = M.kNull
      · subst hk
        simp [M.hw_kNull]
      · rw [staticDist_def, ite_eq_right_of_eq_false _ _ (eq_false hk)]
        ring
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right (hlam_le.trans (hx_feas.reward_le i)) h1eps.le
  have hlhs_int : Integrable (fun ω ↦ (1 - ez) ^ ((1 / M.wMax) * Zcur ω)) P := by
    refine Integrable.of_mem_Icc 0 1 ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_const.pow (measurable_const.mul hZcur_meas)).aemeasurable
    · refine ⟨Real.rpow_nonneg h1ez.le _, ?_⟩
      exact Real.rpow_le_one h1ez.le (by linarith)
        (mul_nonneg (div_nonneg zero_le_one hwMax.le) (hZcur_bd ω).1)
  have hrhs_int : Integrable (fun ω ↦ 1 - ez * ((1 / M.wMax) * Zcur ω)) P :=
    (integrable_const 1).sub (((Integrable.of_mem_Icc 0 M.wMax hZcur_meas.aemeasurable
      (Filter.Eventually.of_forall hZcur_bd)).const_mul (1 / M.wMax)).const_mul ez)
  calc ∫ ω, (1 - ez) ^ ((1 / M.wMax) * Zcur ω) ∂P
      ≤ ∫ ω, (1 - ez * ((1 / M.wMax) * Zcur ω)) ∂P :=
        integral_mono hlhs_int hrhs_int hpt
    _ = 1 - ez * ((1 / M.wMax) * ∫ ω, Zcur ω ∂P) := by
        rw [integral_sub (integrable_const 1) _, integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_const_mul]
        exact ((Integrable.of_mem_Icc 0 M.wMax hZcur_meas.aemeasurable
          (Filter.Eventually.of_forall hZcur_bd)).const_mul _).const_mul _
    _ ≤ 1 - ez * ((1 / M.wMax) * (lam / (1 + S.eps))) := by
        gcongr
    _ = 1 - ez * (lam / (M.wMax * (1 + S.eps))) := by field_simp [hwMax.ne', h1eps.ne']


end CarryoverAndStaticStepMGF

end Papers.arxiv_2308_00281
