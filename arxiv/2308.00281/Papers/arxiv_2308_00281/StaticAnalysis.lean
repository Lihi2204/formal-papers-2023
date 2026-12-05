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

public import Papers.arxiv_2308_00281.StaticStage

/-!
# Multi-Stage Offline Static Policy Guarantee (Lemma 3.4)

Formalizes Lemma 3.4 of Zhang and Cheung (`arXiv:2308.00281`), combining
Lemma 3.3 (`stageLambda_concentration`) and Lemma A.2 (`stage_static_feasibility_and_reward`)
across all active stages `r \in \{0, \dots, l - 1\}`.

## Main declarations

- `static_total_reward_bound`: Lemma 3.4, establishing the multi-stage
  total reward guarantee
  `T \tilde{\lambda}^* (1 - 36 \epsilon) - \bar{d}(\delta) w_{\max} l`
  and capacity feasibility with probability at least `1 - \epsilon (1 + \epsilon)^\delta`.

## Source correspondence

- `ieee_revision.tex`:
  - Section 3 & Appendix C (`\label{olem:3.4}`, lines 324–333, 776–792):
    `static_total_reward_bound`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section StaticMultiStageAnalysis

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-! ### Multi-Stage Static Reward & Feasibility Guarantee (Lemma 3.4) -/

private lemma geom_sqrt_two_sum_le (l : ℕ) :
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
    have : (5 / 4 : ℝ) ^ 2 ≤ 2 := by norm_num
    have h1 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_le_sqrt this
    linarith
  have hnn : 0 ≤ ∑ r ∈ Finset.range l, Real.sqrt 2 ^ r :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hsq2_pos.le _
  calc ∑ r ∈ Finset.range l, Real.sqrt 2 ^ r
      = 4 * ((∑ r ∈ Finset.range l, Real.sqrt 2 ^ r) * (1 / 4)) := by ring
    _ ≤ 4 * ((∑ r ∈ Finset.range l, Real.sqrt 2 ^ r) * (Real.sqrt 2 - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_ge hnn) (by norm_num)
    _ = 4 * (Real.sqrt 2 ^ l - 1) := by rw [hgeom]
    _ ≤ 4 * Real.sqrt 2 ^ l := by linarith

private lemma mean_duration_le_T_of_tailBound
    {M : ReusableResourceModel Ir Ic J K} (S : StageSchedule M.T)
    {δ : ℝ} {dBar : ℕ} (htail : HasTailBound M δ dBar) (hdBar_le : dBar ≤ S.tBase)
    (i : Ic) : M.d i ≤ (M.T : ℝ) := by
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
            rw [Finset.mem_Icc]
            exact ⟨hs.1.1, hs.2⟩
          have hcard : ((Finset.Icc 1 M.dMax).filter (· ≤ dBar)).card ≤ dBar := by
            calc _ ≤ (Finset.Icc 1 dBar).card := Finset.card_le_card hsub
              _ = dBar := by simp
          exact_mod_cast hcard
  have hrest : ∑ s ∈ (Finset.Icc 1 M.dMax).filter (fun s ↦ ¬ s ≤ dBar), M.tailProb i s ≤ δ := by
    have hsub : (Finset.Icc 1 M.dMax).filter (fun s ↦ ¬ s ≤ dBar) ⊆
        Finset.Icc (dBar + 1) M.dMax := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      rw [Finset.mem_Icc]
      exact ⟨by omega, hs.1.2⟩
    rw [hasTailBound_def] at htail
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
  rw [hasTailBound_def] at htail
  linarith [htail.2.1]

private lemma staticStageActions_eq_staticActionAt [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ)
    {r : ℕ} (hr : r < S.l) (ω : Ω) (s : Fin (S.stageLen r)) :
    staticStageActions inst pIndep S dBar xStar hr ω s =
      staticActionAt inst pIndep S dBar xStar (S.stageTime hr s) ω := by
  rw [staticStageActions_apply, staticActionAt_def]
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

private lemma stageLen_sum_eq {T : ℕ} (S : StageSchedule T) :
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

private lemma measurable_stageEmpiricalProb_good [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (η_lp : ℝ) {r : ℕ} (hr : r < S.l) :
    MeasurableSet {ω | lpssOptVal M * (1 - 3 * epsX M S η_lp r) ≤
        stageLambda M S η_lp r (stageEmpiricalProb inst S hr ω) ∧
      stageLambda M S η_lp r (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M} := by
  let arrTuple : Ω → (Fin (S.prevLen r) → J) := fun ω t ↦ inst.arrival (S.prevTime hr t) ω
  let goodTuple : Finset (Fin (S.prevLen r) → J) :=
    Finset.univ.filter fun a ↦
      let pHat : J → ℝ := fun j ↦
        ((Finset.univ.filter (fun t : Fin (S.prevLen r) ↦ a t = j)).card : ℝ) /
          (S.prevLen r : ℝ)
      lpssOptVal M * (1 - 3 * epsX M S η_lp r) ≤ stageLambda M S η_lp r pHat ∧
      stageLambda M S η_lp r pHat ≤ lpssOptVal M
  have hGood_eq : {ω | lpssOptVal M * (1 - 3 * epsX M S η_lp r) ≤
        stageLambda M S η_lp r (stageEmpiricalProb inst S hr ω) ∧
      stageLambda M S η_lp r (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M} =
      ⋃ a ∈ goodTuple, {ω | arrTuple ω = a} := by
    ext ω
    have hp_eq : stageEmpiricalProb inst S hr ω = fun j ↦
        ((Finset.univ.filter (fun t : Fin (S.prevLen r) ↦ arrTuple ω t = j)).card : ℝ) /
          (S.prevLen r : ℝ) := by
      ext j
      rw [stageEmpiricalProb_def]
      congr 1
      have hcard_eq : (∑ t : Fin (S.prevLen r),
            if inst.arrival (S.prevTime hr t) ω = j then (1 : ℕ) else 0) =
          (Finset.univ.filter (fun t : Fin (S.prevLen r) ↦ arrTuple ω t = j)).card := by
        rw [Finset.card_filter]
      exact_mod_cast hcard_eq
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, goodTuple, hp_eq, exists_prop, exists_eq_right']
  rw [hGood_eq]
  refine Finset.measurableSet_biUnion _ fun a _ ↦ ?_
  have heq_a : {ω | arrTuple ω = a} =
      ⋂ t ∈ (Finset.univ : Finset (Fin (S.prevLen r))),
        {ω | inst.arrival (S.prevTime hr t) ω = a t} := by
    ext ω; simp [arrTuple, funext_iff]
  rw [heq_a]
  exact Finset.measurableSet_biInter _ fun t _ ↦
    (inst.arrival_meas (S.prevTime hr t)) (measurableSet_singleton (a t))

private lemma sqrt_two_pow_eq (r : ℕ) : Real.sqrt (2 ^ r : ℝ) = Real.sqrt 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : (2 ^ (r + 1) : ℝ) = (2 ^ r : ℝ) * 2 := by rw [pow_succ]
    rw [hpow, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma static_stage_rew_ineq {len dBar : ℝ} (hlen : (dBar : ℝ) ≤ len)
    {lamStar wMax eps rad ex ez : ℝ}
    (hlam0 : 0 ≤ lamStar) (hlam_le : lamStar ≤ wMax)
    (heps0 : 0 < eps)
    (hex0 : 0 ≤ ex) (hex_bd : ex ≤ (1 / 4 : ℝ) * rad)
    (hez0 : 0 ≤ ez) (hez_bd : ez ≤ (1 / 2 : ℝ) * rad) (hez_half : ez ≤ 1 / 2)
    (hdBar0 : 0 ≤ dBar) :
    len * lamStar * (1 - (5 / 4 : ℝ) * rad - eps) - dBar * wMax ≤
      (len - dBar) * (lamStar * (1 - 3 * ex)) * (1 - ez) / (1 + eps) := by
  have h1eps : 0 < 1 + eps := by linarith only [heps0]
  have hlen0 : 0 ≤ len := hdBar0.trans hlen
  have hprod_ge : 1 - (5 / 4 : ℝ) * rad - eps ≤ (1 - 3 * ex) * (1 - ez) / (1 + eps) := by
    have h1a : 1 - 3 * ex - ez ≤ (1 - 3 * ex) * (1 - ez) := by
      nlinarith only [hex0, hez0]
    have h1b : 3 * ex + ez ≤ (5 / 4 : ℝ) * rad := by linarith only [hex_bd, hez_bd]
    have h1 : 1 - (5 / 4 : ℝ) * rad ≤ (1 - 3 * ex) * (1 - ez) := by linarith only [h1a, h1b]
    have h2 : (1 - 3 * ex) * (1 - ez) ≤ 1 := by
      nlinarith only [hex0, hez0, hez_half]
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

private lemma measurable_staticBadRes [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ)
    {r : ℕ} (hr : r < S.l) :
    MeasurableSet {ω | ∃ (t₀ : Fin (S.stageLen r)) (i : Ic),
      M.c i < ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
        (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
          inst.usage τ i (inst.arrival τ ω) k ω *
          (staticPolicy inst pIndep S dBar xStar).X τ ω k} := by
  have heq_res : {ω | ∃ (t₀ : Fin (S.stageLen r)) (i : Ic),
        M.c i < ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
          (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
            inst.usage τ i (inst.arrival τ ω) k ω *
            (staticPolicy inst pIndep S dBar xStar).X τ ω k} =
      ⋃ t₀ ∈ (Finset.univ : Finset (Fin (S.stageLen r))),
        ⋃ i ∈ (Finset.univ : Finset Ic),
          {ω | M.c i < ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
            (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
              inst.usage τ i (inst.arrival τ ω) k ω *
              (staticPolicy inst pIndep S dBar xStar).X τ ω k} := by
    ext ω; simp
  rw [heq_res]
  refine Finset.measurableSet_biUnion _ fun t₀ _ ↦ Finset.measurableSet_biUnion _ fun i _ ↦ ?_
  refine measurableSet_lt measurable_const (Finset.measurable_sum _ fun τ _ ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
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
  exact ((Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas τ i))
    measurable_const measurable_const).mul husage).mul
    ((staticPolicy inst pIndep S dBar xStar).X_meas τ k)

private lemma measurable_staticBadRew [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ)
    {r : ℕ} (hr : r < S.l) (thr : ℝ) :
    MeasurableSet {ω | ∃ i : Ir,
      (∑ τ : Fin (S.stageLen r),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) < thr} := by
  let _ : DecidableEq J := Classical.decEq J
  have heq_rew : {ω | ∃ i : Ir,
        (∑ τ : Fin (S.stageLen r),
          stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) < thr} =
      ⋃ i ∈ (Finset.univ : Finset Ir),
        {ω | (∑ τ : Fin (S.stageLen r),
          stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) < thr} := by
    ext ω; simp
  rw [heq_rew]
  refine Finset.measurableSet_biUnion _ fun i _ ↦ ?_
  refine measurableSet_lt (Finset.measurable_sum Finset.univ fun τ _ ↦ ?_) measurable_const
  have heq_z : (fun ω ↦ stageZ inst S hr
        (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) =
      fun ω ↦ ∑ j : J, ∑ k : K,
        inst.reward (S.stageTime hr τ) i j k ω *
        ((if inst.arrival (S.stageTime hr τ) ω = j then (1 : ℝ) else 0) *
          (staticPolicy inst pIndep S dBar xStar).X (S.stageTime hr τ) ω k) := by
    ext ω
    rw [stageZ_def, Finset.sum_eq_single (inst.arrival (S.stageTime hr τ) ω)]
    · rw [Finset.sum_eq_single (staticStageActions inst pIndep S dBar xStar hr ω τ)]
      · have hx1 : (staticPolicy inst pIndep S dBar xStar).X (S.stageTime hr τ) ω
            (staticStageActions inst pIndep S dBar xStar hr ω τ) = 1 := by
          rw [staticPolicy_X_eq, ← staticStageActions_eq_staticActionAt]
          simp only [↓reduceIte]
        rw [hx1, mul_one]
        simp only [↓reduceIte, mul_one]
      · intro k _ hk
        have hx0 : (staticPolicy inst pIndep S dBar xStar).X (S.stageTime hr τ) ω k = 0 := by
          rw [staticPolicy_X_eq, ← staticStageActions_eq_staticActionAt]
          simp only [Ne.symm hk, ↓reduceIte]
        rw [hx0, mul_zero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Ne.symm hj, ↓reduceIte, zero_mul, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq_z]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    Finset.measurable_sum Finset.univ fun k _ ↦
      (inst.reward_meas _ i j k).mul
        ((Measurable.ite ((inst.arrival_meas _) (measurableSet_singleton j))
          measurable_const measurable_const).mul
          ((staticPolicy inst pIndep S dBar xStar).X_meas _ k))


/-- Lemma 3.4 (`\label{olem:3.4}`, lines 324–333 & 776–792): across all active stages
`r \in \{0, \dots, l - 1\}`, the offline static policy `S` satisfies all resource capacity
constraints and achieves total reward at least
`T \tilde{\lambda}^* (1 - 36 \epsilon) - \bar{d}(\delta) w_{\max} l`
for every reward type `i \in \mathcal{I}_r` with probability at least
`1 - \epsilon (1 + \epsilon)^\delta`. -/
theorem static_total_reward_bound [Nonempty Ir] [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ : ℝ} {dBar : ℕ}
    {xStar : J → K → ℝ}
    (hx_feas : IsLPSSFeasible M xStar (lpssOptVal M))
    (htail : HasTailBound M δ dBar) (hdBar_le : 2 * dBar ≤ S.tBase)
    (hγ_scale : 5 * (1 + S.eps) *
        Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 + 5 * (1 + S.eps) * δ / S.eps ≤ gammaParam M)
    (hγ_conc : 256 *
        Real.log (16 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / S.eps) /
        S.eps ^ 2 ≤ gammaParam M) :
    1 - S.eps * (1 + S.eps) ^ δ ≤
      P.real {ω |
        (∀ (r : ℕ) (hr : r < S.l) (t₀ : Fin (S.stageLen r)) (i : Ic),
          ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
            (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
              inst.usage τ i (inst.arrival τ ω) k ω *
              (staticPolicy inst pIndep S dBar xStar).X τ ω k ≤ M.c i) ∧
        (∀ i : Ir,
          (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) - (dBar : ℝ) * M.wMax * (S.l : ℝ) ≤
            ∑ r ∈ Finset.range S.l,
              if hr : r < S.l then
                ∑ τ : Fin (S.stageLen r),
                  stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω
              else 0)} := by
  have _ : IsProbabilityMeasure P := inst.hP
  have htail_unfold := (hasTailBound_def M δ dBar) ▸ htail
  have heps_pos : 0 < S.eps := S.eps_pos
  have h1eps : 0 < 1 + S.eps := by linarith
  have hδ0 : 0 ≤ δ := htail_unfold.1
  have hT_pos : (0 : ℝ) < (M.T : ℝ) := by exact_mod_cast M.hT
  have hwMax : 0 < M.wMax := M.hwMax
  have hl_pos : (0 : ℝ) < (S.l : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.hl
  have hl1 : (1 : ℝ) ≤ (S.l : ℝ) := by exact_mod_cast S.hl
  have hNI_ge : (2 : ℝ) ≤ ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic :=
      Nat.add_le_add Fintype.card_pos Fintype.card_pos
    exact_mod_cast this
  have hNI_pos : (0 : ℝ) < ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by linarith
  let NI := ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ)
  let L := Real.log (16 * NI * (S.l : ℝ) / S.eps)
  have hL_pos : 0 < L := by
    dsimp only [L]
    refine Real.log_pos ?_
    rw [one_lt_div heps_pos]
    nlinarith [S.eps_le_half]
  have hγ0 : 0 ≤ gammaParam M := gammaParam_nonneg M
  have hγ_pos : 0 < gammaParam M := by
    have : 0 < 256 * L / S.eps ^ 2 := by positivity
    linarith
  have hγ_cap : ∀ i : Ic, gammaParam M ≤ M.c i / M.aMax := fun i ↦ by
    rw [gammaParam_def]
    exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hγ_lam : gammaParam M ≤ (M.T : ℝ) * lpssOptVal M / M.wMax := by
    rw [gammaParam_def]
    exact min_le_right _ _
  have hlamStar_pos : 0 < lpssOptVal M := by
    have h1 : 0 < gammaParam M * M.wMax := mul_pos hγ_pos hwMax
    have h2 : gammaParam M * M.wMax ≤ (M.T : ℝ) * lpssOptVal M := by
      rwa [le_div_iff₀ hwMax] at hγ_lam
    nlinarith
  have hlamStar_le : lpssOptVal M ≤ M.wMax :=
    isLPTSSFeasible_le_wMax M M.dMax
      ((isLPSSFeasible_iff_isLPTSSFeasible_dMax M xStar (lpssOptVal M)).mp hx_feas)
  let η_lp := S.eps / (8 * (S.l : ℝ))
  let η_sub := (S.eps / (4 * NI * (S.l : ℝ))) ^ 2
  have hη_lp0 : 0 < η_lp := by positivity
  have hη_lp1 : η_lp < 1 := by
    dsimp only [η_lp]
    rw [div_lt_one (by positivity)]
    linarith [S.eps_le_half]
  have hη_sub0 : 0 < η_sub := by positivity
  have hη_sub1 : η_sub < 1 := by
    refine pow_lt_one₀ (by positivity) ?_ (by omega)
    rw [div_lt_one (by positivity)]
    have hNI1 : (1 : ℝ) ≤ NI := by linarith
    nlinarith [S.eps_le_half, hl_pos]
  have h128L : 256 * L ≤ S.eps ^ 2 * gammaParam M := by
    have hmul := mul_le_mul_of_nonneg_right hγ_conc (sq_nonneg S.eps)
    have hcancel : (256 * L / S.eps ^ 2) * S.eps ^ 2 = 256 * L := by
      field_simp [S.eps_pos.ne']
    linarith
  have hepsX_rad : ∀ r : ℕ, 4 * (M.T : ℝ) * Real.log (2 * NI / η_lp) /
      ((S.prevLen r : ℝ) * gammaParam M) ≤ (1 / 32 : ℝ) * (S.eps / (2 ^ r : ℝ)) := by
    intro r
    have hlog_eq : Real.log (2 * NI / η_lp) = L := by
      dsimp only [η_lp, NI, L]
      congr 1
      field_simp [S.eps_pos.ne', hl_pos.ne']
      ring
    rw [hlog_eq]
    have hlen_ge : S.eps * (M.T : ℝ) * (2 ^ r : ℝ) / 2 ≤ (S.prevLen r : ℝ) := by
      have hlen_eq : (S.stageLen r : ℝ) = S.eps * (M.T : ℝ) * (2 ^ r : ℝ) :=
        S.stageLen_eq_eps_mul r
      have h2 := S.stageLen_le_two_mul_prevLen r
      have h2r : (S.stageLen r : ℝ) ≤ 2 * (S.prevLen r : ℝ) := by exact_mod_cast h2
      linarith
    have hprev_pos : (0 : ℝ) < (S.prevLen r : ℝ) := by exact_mod_cast S.prevLen_pos r
    have hrhs_eq : (1 / 32 : ℝ) * (S.eps / (2 ^ r : ℝ)) = S.eps / (32 * (2 ^ r : ℝ)) := by ring
    rw [hrhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 4 * (M.T : ℝ) * L * (32 * (2 ^ r : ℝ))
        = (M.T : ℝ) * (2 ^ r : ℝ) * (128 * L) := by ring
      _ ≤ (M.T : ℝ) * (2 ^ r : ℝ) * (S.eps ^ 2 * gammaParam M / 2) := by
          have : 128 * L ≤ S.eps ^ 2 * gammaParam M / 2 := by linarith [h128L]
          gcongr
      _ = S.eps * ((S.eps * (M.T : ℝ) * (2 ^ r : ℝ) / 2) * gammaParam M) := by ring
      _ ≤ S.eps * ((S.prevLen r : ℝ) * gammaParam M) := by
          have h1 := mul_le_mul_of_nonneg_right hlen_ge hγ_pos.le
          exact mul_le_mul_of_nonneg_left h1 S.eps_pos.le
  have hepsX_le : ∀ r : ℕ, epsX M S η_lp r ≤
      (1 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) := by
    intro r
    rw [epsX_def]
    have hinside : 4 * (M.T : ℝ) * Real.log (2 * NI / η_lp) /
        ((S.prevLen r : ℝ) * gammaParam M) ≤ (1 / 16 : ℝ) * (S.eps / (2 ^ r : ℝ)) :=
      (hepsX_rad r).trans (by
        have hnn : 0 ≤ S.eps / (2 ^ r : ℝ) := by positivity
        nlinarith)
    calc Real.sqrt (4 * (M.T : ℝ) * Real.log (2 * NI / η_lp) /
          ((S.prevLen r : ℝ) * gammaParam M))
        ≤ Real.sqrt ((1 / 16 : ℝ) * (S.eps / (2 ^ r : ℝ))) := Real.sqrt_le_sqrt hinside
      _ = Real.sqrt ((1 / 4 : ℝ) ^ 2 * (S.eps / (2 ^ r : ℝ))) := by norm_num
      _ = (1 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hepsX_le_sixth : ∀ r : ℕ, epsX M S η_lp r ≤ 1 / 6 := by
    intro r
    rw [epsX_def]
    have hbd : S.eps / (2 ^ r : ℝ) ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ (2 ^ r : ℝ) := one_le_pow₀ (by norm_num)
      calc S.eps / (2 ^ r : ℝ)
          ≤ S.eps / 1 := div_le_div_of_nonneg_left heps_pos.le (by positivity) h1
        _ = S.eps := div_one _
        _ ≤ 1 / 2 := S.eps_le_half
    have hsq : 4 * (M.T : ℝ) * Real.log (2 * NI / η_lp) /
        ((S.prevLen r : ℝ) * gammaParam M) ≤ (1 / 6 : ℝ) ^ 2 := by
      calc 4 * (M.T : ℝ) * Real.log (2 * NI / η_lp) / ((S.prevLen r : ℝ) * gammaParam M)
          ≤ (1 / 32 : ℝ) * (S.eps / (2 ^ r : ℝ)) := hepsX_rad r
        _ ≤ (1 / 32 : ℝ) * (1 / 2 : ℝ) := by linarith
        _ ≤ (1 / 6 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt (4 * (M.T : ℝ) * Real.log (2 * NI / η_lp) /
          ((S.prevLen r : ℝ) * gammaParam M))
        ≤ Real.sqrt ((1 / 6 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 / 6 := Real.sqrt_sq (by norm_num)
  have hlog_lp_le : 256 * Real.log (1 / η_lp) ≤ S.eps ^ 2 * gammaParam M := by
    have h1 : Real.log (1 / η_lp) ≤ L := by
      refine Real.log_le_log (by positivity) ?_
      dsimp only [η_lp, NI]
      rw [one_div, inv_div, div_le_div_iff₀ S.eps_pos S.eps_pos]
      have h8 : (8 : ℝ) ≤ 16 * NI := by linarith only [hNI_ge]
      have harg1 : 8 * ((S.l : ℝ) * S.eps) ≤ (16 * NI) * ((S.l : ℝ) * S.eps) :=
        mul_le_mul_of_nonneg_right h8 (mul_pos hl_pos S.eps_pos).le
      linarith only [harg1]
    linarith only [h1, h128L]
  let lamLow : ℕ → ℝ := fun r ↦ lpssOptVal M * (1 - 3 * epsX M S η_lp r)
  have hlamLow_ge_half : ∀ r : ℕ, lpssOptVal M / 2 ≤ lamLow r := by
    intro r
    dsimp only [lamLow]
    have := hepsX_le_sixth r
    nlinarith only [this, hlamStar_pos]
  have hepsZ_le : ∀ r : ℕ, epsZ M S η_sub r (lamLow r) ≤
      (1 / 2 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) := by
    intro r
    have hll_pos : 0 < lamLow r := lt_of_lt_of_le (by positivity) (hlamLow_ge_half r)
    rw [epsZ_def, ite_eq_left_of_eq_true _ _ (eq_true hll_pos)]
    have hlog_sub : Real.log (2 * NI * (S.l : ℝ) / η_sub) ≤ 3 * L := by
      have harg : 2 * NI * (S.l : ℝ) / η_sub ≤ (16 * NI * (S.l : ℝ) / S.eps) ^ 3 := by
        dsimp only [η_sub]
        have h1 : 2 * NI * (S.l : ℝ) / (S.eps / (4 * NI * (S.l : ℝ))) ^ 2 =
            2 * NI * (S.l : ℝ) * (4 * NI * (S.l : ℝ)) ^ 2 / S.eps ^ 2 := by
          field_simp [S.eps_pos.ne', hNI_pos.ne', hl_pos.ne']
        have h2 : (16 * NI * (S.l : ℝ) / S.eps) ^ 3 =
            16 ^ 3 * NI ^ 3 * (S.l : ℝ) ^ 3 / S.eps ^ 3 := by ring
        rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
        have h32 : 2 * NI * (S.l : ℝ) * (4 * NI * (S.l : ℝ)) ^ 2 =
            32 * NI ^ 3 * (S.l : ℝ) ^ 3 := by ring
        rw [h32]
        have hcoef : (32 : ℝ) * S.eps ^ 3 ≤ 16 ^ 3 * S.eps ^ 2 := by
          have : S.eps ≤ 1 := by linarith only [S.eps_le_half]
          nlinarith [pow_nonneg S.eps_pos.le 2]
        calc 32 * NI ^ 3 * (S.l : ℝ) ^ 3 * S.eps ^ 3
            = (32 * S.eps ^ 3) * (NI ^ 3 * (S.l : ℝ) ^ 3) := by ring
          _ ≤ (16 ^ 3 * S.eps ^ 2) * (NI ^ 3 * (S.l : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = 16 ^ 3 * NI ^ 3 * (S.l : ℝ) ^ 3 * S.eps ^ 2 := by ring
      calc Real.log (2 * NI * (S.l : ℝ) / η_sub)
          ≤ Real.log ((16 * NI * (S.l : ℝ) / S.eps) ^ 3) := Real.log_le_log (by positivity) harg
        _ = 3 * L := by
            rw [Real.log_pow]
            dsimp only [L]
            ring
    have hlen_eq : (S.stageLen r : ℝ) = S.eps * (M.T : ℝ) * (2 ^ r : ℝ) :=
      S.stageLen_eq_eps_mul r
    have hinside : 2 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η_sub) /
        ((S.stageLen r : ℝ) * lamLow r) ≤
        (1 / 4 : ℝ) * (S.eps / (2 ^ r : ℝ)) := by
      have hwγ : M.wMax * gammaParam M ≤ (M.T : ℝ) * lpssOptVal M := by
        rw [mul_comm]
        exact (le_div_iff₀ hwMax).mp hγ_lam
      have hlog_sub_nn : 0 ≤ Real.log (2 * NI * (S.l : ℝ) / η_sub) := by
        refine Real.log_nonneg ?_
        rw [one_le_div hη_sub0]
        have : η_sub ≤ 1 := hη_sub1.le
        nlinarith [hl1, hNI_ge]
      have hnum : 8 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η_sub) ≤
          S.eps ^ 2 * (M.T : ℝ) * lamLow r := by
        have h13 : 1 + S.eps ≤ 3 / 2 := by linarith only [S.eps_le_half]
        calc 8 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η_sub)
            ≤ 8 * M.wMax * (3 / 2 : ℝ) * (3 * L) := by gcongr
          _ = M.wMax * (36 * L) := by ring
          _ ≤ M.wMax * (128 * L) := by
              gcongr
              linarith only [hL_pos]
          _ ≤ M.wMax * (S.eps ^ 2 * gammaParam M / 2) := by
              have : 128 * L ≤ S.eps ^ 2 * gammaParam M / 2 := by linarith only [h128L]
              gcongr
          _ = S.eps ^ 2 * (M.wMax * gammaParam M / 2) := by ring
          _ ≤ S.eps ^ 2 * ((M.T : ℝ) * lpssOptVal M / 2) := by gcongr
          _ = S.eps ^ 2 * (M.T : ℝ) * (lpssOptVal M / 2) := by ring
          _ ≤ S.eps ^ 2 * (M.T : ℝ) * lamLow r := by gcongr; exact hlamLow_ge_half r
      have hlen_pos : (0 : ℝ) < (S.stageLen r : ℝ) := Nat.cast_pos.mpr (S.stageLen_pos r)
      have hden_pos : 0 < (S.stageLen r : ℝ) * lamLow r := mul_pos hlen_pos hll_pos
      have hrhs_eq : (1 / 4 : ℝ) * (S.eps / (2 ^ r : ℝ)) = S.eps / (4 * (2 ^ r : ℝ)) := by ring
      rw [hrhs_eq, div_le_div_iff₀ hden_pos (by positivity), hlen_eq]
      calc 2 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η_sub) * (4 * (2 ^ r : ℝ))
          = (8 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η_sub)) * (2 ^ r : ℝ) := by
            ring
        _ ≤ (S.eps ^ 2 * (M.T : ℝ) * lamLow r) * (2 ^ r : ℝ) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = S.eps * (S.eps * (M.T : ℝ) * (2 ^ r : ℝ) * lamLow r) := by ring
    calc Real.sqrt (2 * M.wMax * (1 + S.eps) * Real.log (2 * NI * (S.l : ℝ) / η_sub) /
          ((S.stageLen r : ℝ) * lamLow r))
        ≤ Real.sqrt ((1 / 4 : ℝ) * (S.eps / (2 ^ r : ℝ))) := Real.sqrt_le_sqrt hinside
      _ = Real.sqrt ((1 / 2 : ℝ) ^ 2 * (S.eps / (2 ^ r : ℝ))) := by norm_num
      _ = (1 / 2 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hepsZ_le_half : ∀ r : ℕ, epsZ M S η_sub r (lamLow r) ≤ 1 / 2 := by
    intro r
    have hbd : S.eps / (2 ^ r : ℝ) ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ (2 ^ r : ℝ) := one_le_pow₀ (by norm_num)
      calc S.eps / (2 ^ r : ℝ)
          ≤ S.eps / 1 := div_le_div_of_nonneg_left heps_pos.le (by positivity) h1
        _ = S.eps := div_one _
        _ ≤ 1 / 2 := S.eps_le_half
    have hsq : Real.sqrt (S.eps / (2 ^ r : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      linarith only [hbd]
    calc epsZ M S η_sub r (lamLow r) ≤ (1 / 2 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) := hepsZ_le r
      _ ≤ (1 / 2 : ℝ) * 1 := by gcongr
      _ = 1 / 2 := mul_one _
  let BadLP : ∀ (r : ℕ), r < S.l → Set Ω := fun r hr ↦
    {ω | ¬ (lpssOptVal M * (1 - 3 * epsX M S η_lp r) ≤
        stageLambda M S η_lp r (stageEmpiricalProb inst S hr ω) ∧
      stageLambda M S η_lp r (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M)}
  let BadRes : ∀ (r : ℕ), r < S.l → Set Ω := fun r hr ↦
    {ω | ∃ (t₀ : Fin (S.stageLen r)) (i : Ic),
      M.c i < ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
        (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
          inst.usage τ i (inst.arrival τ ω) k ω *
          (staticPolicy inst pIndep S dBar xStar).X τ ω k}
  let BadRew : ∀ (r : ℕ), r < S.l → Set Ω := fun r hr ↦
    {ω | ∃ i : Ir,
      (∑ τ : Fin (S.stageLen r),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) <
      ((S.stageLen r - dBar : ℕ) : ℝ) * lamLow r *
        (1 - epsZ M S η_sub r (lamLow r)) / (1 + S.eps)}
  let BadStage : ℕ → Set Ω := fun r ↦
    if hr : r < S.l then BadLP r hr ∪ BadRes r hr ∪ BadRew r hr else ∅
  let AllBad : Set Ω := ⋃ r ∈ Finset.range S.l, BadStage r
  have hAllBad_meas : MeasurableSet AllBad := by
    refine Finset.measurableSet_biUnion _ fun r _ ↦ ?_
    dsimp only [BadStage]
    split_ifs with hr
    · refine (((measurable_stageEmpiricalProb_good inst S η_lp hr).compl).union
        (measurable_staticBadRes inst pIndep S dBar xStar hr)).union
        (measurable_staticBadRew inst pIndep S dBar xStar hr _)
    · exact MeasurableSet.empty
  have hAllBad_prob : P.real AllBad ≤ S.eps * (1 + S.eps) ^ δ := by
    have hstage_le : ∀ r ∈ Finset.range S.l,
        P.real (BadStage r) ≤
          2 * η_lp + ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps +
            (Fintype.card Ir : ℝ) *
              (η_sub / (2 * NI * (S.l : ℝ))) ^ ((1 / 2 : ℝ)) := by
      intro r hr_mem
      have hr : r < S.l := Finset.mem_range.mp hr_mem
      dsimp only [BadStage]
      simp only [hr, ↓reduceDIte]
      have hdBar_1 : dBar ≤ S.tBase := by omega
      have hdT : ∀ i : Ic, M.d i ≤ (M.T : ℝ) := mean_duration_le_T_of_tailBound S htail hdBar_1
      have hγ_lp : 3 * Real.log (1 / η_lp) / S.eps ≤ gammaParam M := by
        rw [div_le_iff₀ S.eps_pos]
        have h3eps : 3 * S.eps ≤ 256 := by linarith only [S.eps_le_half]
        calc 3 * Real.log (1 / η_lp)
            ≤ 3 * (S.eps ^ 2 * gammaParam M / 256) := by linarith only [hlog_lp_le]
          _ = (3 * S.eps / 256) * (gammaParam M * S.eps) := by ring
          _ ≤ 1 * (gammaParam M * S.eps) :=
              mul_le_mul_of_nonneg_right ((div_le_one (by norm_num)).mpr h3eps)
                (mul_nonneg hγ_pos.le S.eps_pos.le)
          _ = gammaParam M * S.eps := one_mul _
      have hlp : P.real (BadLP r hr) ≤ 2 * η_lp := by
        have hconc := stageLambda_concentration inst S hη_lp0 hη_lp1 hr hdT hγ_lp
        let GoodLP : Set Ω := {ω | lpssOptVal M * (1 - 3 * epsX M S η_lp r) ≤
            stageLambda M S η_lp r (stageEmpiricalProb inst S hr ω) ∧
          stageLambda M S η_lp r (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M}
        have hBadLP_sub : BadLP r hr ⊆ GoodLPᶜ := fun _ hω ↦ hω
        have hGoodLP_meas : MeasurableSet GoodLP :=
          measurable_stageEmpiricalProb_good inst S η_lp hr
        calc P.real (BadLP r hr) ≤ P.real GoodLPᶜ := measureReal_mono hBadLP_sub
          _ = 1 - P.real GoodLP := by rw [measureReal_compl hGoodLP_meas, probReal_univ]
          _ ≤ 2 * η_lp := by linarith only [hconc]
      have hlam_pos_r : 0 < lamLow r := lt_of_lt_of_le (by positivity) (hlamLow_ge_half r)
      have hlam_le_r : lamLow r ≤ lpssOptVal M := by
        dsimp only [lamLow]
        have := epsX_nonneg M S η_lp r
        nlinarith only [this, hlamStar_pos]
      have hstage := stage_static_feasibility_and_reward inst pIndep S hx_feas htail hdBar_le
        hγ0 hγ_cap hγ_scale hη_sub0 hη_sub1 hlam_pos_r hlam_le_r hr (hepsZ_le_half r)
      have hres := hstage.1
      have hrew := hstage.2
      calc P.real (BadLP r hr ∪ BadRes r hr ∪ BadRew r hr)
          ≤ P.real (BadLP r hr ∪ BadRes r hr) + P.real (BadRew r hr) :=
            measureReal_union_le (μ := P) _ _
        _ ≤ (P.real (BadLP r hr) + P.real (BadRes r hr)) + P.real (BadRew r hr) :=
            add_le_add (measureReal_union_le (μ := P) (BadLP r hr) (BadRes r hr)) le_rfl
        _ ≤ 2 * η_lp + ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps +
              (Fintype.card Ir : ℝ) *
                (η_sub / (2 * NI * (S.l : ℝ))) ^ ((1 / 2 : ℝ)) := by
            dsimp only [NI] at *
            exact add_le_add (add_le_add hlp hres) hrew
    have hsum1 : ∑ _r ∈ Finset.range S.l, (2 * η_lp) = S.eps / 4 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [η_lp]
      field_simp [hl_pos.ne']
      norm_num
    have hsum2 : ∑ r ∈ Finset.range S.l, ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps ≤
        S.eps / 2 := by
      have hlen_sum : ∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) ≤ (M.T : ℝ) := by
        rw [stageLen_sum_eq S]
        nlinarith only [S.eps_pos, hT_pos]
      calc ∑ r ∈ Finset.range S.l, ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps
          = (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ)) * (S.eps / (2 * (M.T : ℝ))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ (M.T : ℝ) * (S.eps / (2 * (M.T : ℝ))) :=
            mul_le_mul_of_nonneg_right hlen_sum (div_nonneg S.eps_pos.le (by positivity))
        _ = S.eps / 2 := by field_simp [hT_pos.ne']
    have hsum3 : ∑ _r ∈ Finset.range S.l,
        (Fintype.card Ir : ℝ) * (η_sub / (2 * NI * (S.l : ℝ))) ^ ((1 / 2 : ℝ)) ≤
        S.eps / 4 := by
      have hterm_le : (Fintype.card Ir : ℝ) *
          (η_sub / (2 * NI * (S.l : ℝ))) ^ ((1 / 2 : ℝ)) ≤ S.eps / (4 * (S.l : ℝ)) := by
        have hsub_le : η_sub / (2 * NI * (S.l : ℝ)) ≤ (S.eps / (4 * NI * (S.l : ℝ))) ^ 2 := by
          dsimp only [η_sub]
          have hden1 : (1 : ℝ) ≤ 2 * NI * (S.l : ℝ) := by
            nlinarith only [hNI_ge, hl1]
          exact div_le_self (by positivity) hden1
        have hrpow_le : (η_sub / (2 * NI * (S.l : ℝ))) ^ ((1 / 2 : ℝ)) ≤
            S.eps / (4 * NI * (S.l : ℝ)) := by
          calc (η_sub / (2 * NI * (S.l : ℝ))) ^ ((1 / 2 : ℝ))
              ≤ ((S.eps / (4 * NI * (S.l : ℝ))) ^ 2) ^ ((1 / 2 : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hsub_le (by norm_num)
            _ = ((S.eps / (4 * NI * (S.l : ℝ))) ^ (2 : ℝ)) ^ ((1 / 2 : ℝ)) := by norm_cast
            _ = (S.eps / (4 * NI * (S.l : ℝ))) ^ ((2 : ℝ) * (1 / 2 : ℝ)) := by
                rw [← Real.rpow_mul (by positivity)]
            _ = S.eps / (4 * NI * (S.l : ℝ)) := by norm_num
        have hcard_le : (Fintype.card Ir : ℝ) ≤ NI := by
          dsimp only [NI]
          exact_mod_cast Nat.le_add_right (Fintype.card Ir) (Fintype.card Ic)
        calc (Fintype.card Ir : ℝ) * (η_sub / (2 * NI * (S.l : ℝ))) ^ ((1 / 2 : ℝ))
            ≤ NI * (S.eps / (4 * NI * (S.l : ℝ))) :=
              mul_le_mul hcard_le hrpow_le (by positivity) hNI_pos.le
          _ = S.eps / (4 * (S.l : ℝ)) := by
              dsimp only [NI]; field_simp [hNI_pos.ne', hl_pos.ne']
      calc ∑ _r ∈ Finset.range S.l,
              (Fintype.card Ir : ℝ) * (η_sub / (2 * NI * (S.l : ℝ))) ^ ((1 / 2 : ℝ))
          ≤ ∑ _r ∈ Finset.range S.l, (S.eps / (4 * (S.l : ℝ))) :=
            Finset.sum_le_sum fun _ _ ↦ hterm_le
        _ = S.eps / 4 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hl_pos.ne']
    have hrpow_ge1 : (1 : ℝ) ≤ (1 + S.eps) ^ δ :=
      Real.one_le_rpow (by linarith only [S.eps_pos]) hδ0
    calc P.real AllBad
        ≤ ∑ r ∈ Finset.range S.l, P.real (BadStage r) := finset_measureReal_biUnion_le _ _
      _ ≤ ∑ r ∈ Finset.range S.l,
            (2 * η_lp + ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps +
              (Fintype.card Ir : ℝ) * (η_sub / (2 * NI * (S.l : ℝ))) ^ ((1 / 2 : ℝ))) :=
          Finset.sum_le_sum hstage_le
      _ = (∑ _r ∈ Finset.range S.l, (2 * η_lp)) +
            (∑ r ∈ Finset.range S.l, ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps) +
            (∑ _r ∈ Finset.range S.l,
              (Fintype.card Ir : ℝ) * (η_sub / (2 * NI * (S.l : ℝ))) ^ ((1 / 2 : ℝ))) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ S.eps / 4 + S.eps / 2 + S.eps / 4 := by linarith only [hsum1, hsum2, hsum3]
      _ = S.eps * 1 := by ring
      _ ≤ S.eps * (1 + S.eps) ^ δ := mul_le_mul_of_nonneg_left hrpow_ge1 S.eps_pos.le
  have hgood_sub : AllBadᶜ ⊆ {ω |
      (∀ (r : ℕ) (hr : r < S.l) (t₀ : Fin (S.stageLen r)) (i : Ic),
        ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
          (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
            inst.usage τ i (inst.arrival τ ω) k ω *
            (staticPolicy inst pIndep S dBar xStar).X τ ω k ≤ M.c i) ∧
      (∀ i : Ir,
        (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) - (dBar : ℝ) * M.wMax * (S.l : ℝ) ≤
          ∑ r ∈ Finset.range S.l,
            if hr : r < S.l then
              ∑ τ : Fin (S.stageLen r),
                stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω
            else 0)} := by
    intro ω hω
    simp only [AllBad, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range, exists_prop,
      not_exists, not_and] at hω
    refine ⟨?_, ?_⟩
    · intro r hr t₀ i
      have hnot := hω r hr
      dsimp only [BadStage] at hnot
      simp only [hr, ↓reduceDIte, Set.mem_union, not_or] at hnot
      have hres := hnot.1.2
      simp only [BadRes, Set.mem_ofPred_eq, not_exists, not_lt] at hres
      exact hres t₀ i
    · intro i
      have hstage_rew : ∀ r ∈ Finset.range S.l,
          (S.stageLen r : ℝ) * lpssOptVal M *
              (1 - (5 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) - S.eps) -
            (dBar : ℝ) * M.wMax ≤
          if hr : r < S.l then
            ∑ τ : Fin (S.stageLen r),
              stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω
          else 0 := by
        intro r hr_mem
        have hr : r < S.l := Finset.mem_range.mp hr_mem
        simp only [hr, ↓reduceDIte]
        have hnot := hω r hr
        dsimp only [BadStage] at hnot
        simp only [hr, ↓reduceDIte, Set.mem_union, not_or] at hnot
        have hrew := hnot.2
        simp only [BadRew, Set.mem_ofPred_eq, not_exists, not_lt] at hrew
        have hrew_i := hrew i
        have ht : dBar ≤ S.stageLen r := by
          have : S.tBase ≤ S.stageLen r := by
            simp only [StageSchedule.stageLen_def]
            exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
          omega
        have hdBar_sub : ((S.stageLen r - dBar : ℕ) : ℝ) = (S.stageLen r : ℝ) - (dBar : ℝ) :=
          Nat.cast_sub ht
        have hineq := static_stage_rew_ineq (by exact_mod_cast ht : (dBar : ℝ) ≤ (S.stageLen r : ℝ))
          hlamStar_pos.le hlamStar_le S.eps_pos (epsX_nonneg M S η_lp r) (hepsX_le r)
          (epsZ_nonneg M S η_sub r (lamLow r)) (hepsZ_le r)
          (hepsZ_le_half r) (Nat.cast_nonneg dBar)
        rw [← hdBar_sub] at hineq
        exact hineq.trans hrew_i
      have hlen_exact : ∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) =
          (M.T : ℝ) * (1 - S.eps) := stageLen_sum_eq S
      have hsqrt_sum : ∑ r ∈ Finset.range S.l,
          (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) ≤ 4 * S.eps * (M.T : ℝ) := by
        have hterm_eq : ∀ r : ℕ,
            (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) =
            S.eps * (M.T : ℝ) * Real.sqrt S.eps * Real.sqrt 2 ^ r := by
          intro r
          rw [S.stageLen_eq_eps_mul r, Real.sqrt_div S.eps_pos.le, sqrt_two_pow_eq r]
          have h2 : (2 ^ r : ℝ) = (Real.sqrt 2 ^ r) ^ 2 := by
            rw [← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by norm_num)]
          have hpos : 0 < Real.sqrt 2 ^ r := pow_pos (Real.sqrt_pos.mpr (by norm_num)) r
          rw [h2]
          field_simp [hpos.ne']
        have hsq_prod : Real.sqrt S.eps * Real.sqrt 2 ^ S.l = 1 := by
          rw [← sqrt_two_pow_eq S.l, ← Real.sqrt_mul S.eps_pos.le, S.eps_mul_pow, Real.sqrt_one]
        calc ∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ))
            = S.eps * (M.T : ℝ) * Real.sqrt S.eps * ∑ r ∈ Finset.range S.l, Real.sqrt 2 ^ r := by
              simp_rw [hterm_eq, ← Finset.mul_sum]
          _ ≤ S.eps * (M.T : ℝ) * Real.sqrt S.eps * (4 * Real.sqrt 2 ^ S.l) :=
              mul_le_mul_of_nonneg_left (geom_sqrt_two_sum_le S.l) (by positivity)
          _ = 4 * S.eps * (M.T : ℝ) * (Real.sqrt S.eps * Real.sqrt 2 ^ S.l) := by ring
          _ = 4 * S.eps * (M.T : ℝ) := by rw [hsq_prod, mul_one]
      have htot_lb : (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) -
            (dBar : ℝ) * M.wMax * (S.l : ℝ) ≤
          ∑ r ∈ Finset.range S.l,
            ((S.stageLen r : ℝ) * lpssOptVal M *
                (1 - (5 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) - S.eps) -
              (dBar : ℝ) * M.wMax) := by
        have hsum_decomp : ∑ r ∈ Finset.range S.l,
            ((S.stageLen r : ℝ) * lpssOptVal M *
                (1 - (5 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) - S.eps) -
              (dBar : ℝ) * M.wMax) =
            (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ)) * lpssOptVal M * (1 - S.eps) -
            (5 / 4 : ℝ) * lpssOptVal M *
              (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ))) -
            (dBar : ℝ) * M.wMax * (S.l : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h1 : ∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) * lpssOptVal M *
                (1 - (5 / 4 : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ)) - S.eps) =
              (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ)) * lpssOptVal M * (1 - S.eps) -
              (5 / 4 : ℝ) * lpssOptVal M *
                (∑ r ∈ Finset.range S.l,
                  (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ))) := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [h1]; ring
        rw [hsum_decomp, hlen_exact]
        have h54 : (5 / 4 : ℝ) * lpssOptVal M *
            (∑ r ∈ Finset.range S.l, (S.stageLen r : ℝ) * Real.sqrt (S.eps / (2 ^ r : ℝ))) ≤
            (5 / 4 : ℝ) * lpssOptVal M * (4 * S.eps * (M.T : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_sum (by positivity)
        have hcoef1 : 1 - 36 * S.eps ≤ (1 - S.eps) * (1 - S.eps) - 5 * S.eps := by
          nlinarith only [S.eps_pos]
        have hcoef : (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) ≤
            (M.T : ℝ) * (1 - S.eps) * lpssOptVal M * (1 - S.eps) -
            (5 / 4 : ℝ) * lpssOptVal M * (4 * S.eps * (M.T : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hcoef1 (mul_nonneg hT_pos.le hlamStar_pos.le)
          linarith only [hmul]
        linarith only [h54, hcoef]
      exact htot_lb.trans (Finset.sum_le_sum hstage_rew)
  calc 1 - S.eps * (1 + S.eps) ^ δ
      ≤ 1 - P.real AllBad := by linarith only [hAllBad_prob]
    _ = P.real AllBadᶜ := by rw [measureReal_compl hAllBad_meas, probReal_univ]
    _ ≤ P.real {ω |
          (∀ (r : ℕ) (hr : r < S.l) (t₀ : Fin (S.stageLen r)) (i : Ic),
            ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
              (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
                inst.usage τ i (inst.arrival τ ω) k ω *
                (staticPolicy inst pIndep S dBar xStar).X τ ω k ≤ M.c i) ∧
          (∀ i : Ir,
            (M.T : ℝ) * lpssOptVal M * (1 - 36 * S.eps) - (dBar : ℝ) * M.wMax * (S.l : ℝ) ≤
              ∑ r ∈ Finset.range S.l,
                if hr : r < S.l then
                  ∑ τ : Fin (S.stageLen r),
                    stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω
                else 0)} :=
        measureReal_mono hgood_sub

end StaticMultiStageAnalysis

end Papers.arxiv_2308_00281
