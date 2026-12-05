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

public import Papers.arxiv_2308_00281.StaticPotential

/-!
# Stage-`r` Offline Static Policy Guarantee (Lemma A.2)

Formalizes Lemma A.2 of Zhang and Cheung (`arXiv:2308.00281`), bounding the
single-stage resource violation and reward shortfall probabilities of the auxiliary offline static
policy `S`.

## Main declarations

- `stage_static_feasibility_and_reward`: Lemma A.2, bounding the stage-`r`
  resource and reward failure probabilities of Algorithm `S` by `(t^{(r)} / (2 T)) \epsilon` and
  `|\mathcal{I}_r| (\eta_{\mathrm{sub}} / (2 |\mathcal{I}| l))^{1/2}` respectively.

## Source correspondence

- `ieee_revision.tex`:
  - Appendix C (`\label{olem:A.2}`, lines 743–774): `stage_static_feasibility_and_reward`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section StaticStageAnalysis

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

private lemma blockSigma_atom_le
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (hcoin : ∀ t : Fin M.T, Measurable (coin t)) (S : Set (Fin M.T × AtomKind)) :
    blockSigma (atomBlock inst coin) S ≤ ‹MeasurableSpace Ω› :=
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

private lemma stage_static_res_violation_le [Nonempty Ir] [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ γ : ℝ} {dBar : ℕ}
    {xStar : J → K → ℝ} {lamStar : ℝ}
    (hx_feas : IsLPSSFeasible M xStar lamStar)
    (htail : HasTailBound M δ dBar)
    (hγ0 : 0 ≤ γ) (hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax)
    (hγ_scale : 5 * (1 + S.eps) *
        Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 + 5 * (1 + S.eps) * δ / S.eps ≤ γ)
    {r : ℕ} (hr : r < S.l) :
    P.real {ω | ∃ (t₀ : Fin (S.stageLen r)) (i : Ic),
      M.c i < ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
        (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
          inst.usage τ i (inst.arrival τ ω) k ω *
          (staticPolicy inst pIndep S dBar xStar).X τ ω k} ≤
      ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps := by
  have _ : IsProbabilityMeasure P := inst.hP
  rw [hasTailBound_def] at htail
  have heps_pos : 0 < S.eps := S.eps_pos
  have h1eps : 0 < 1 + S.eps := by linarith
  have hδ0 : 0 ≤ δ := htail.1
  have hT_pos : (0 : ℝ) < (M.T : ℝ) := by exact_mod_cast M.hT
  have hNI_ge : (2 : ℝ) ≤ ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic :=
      Nat.add_le_add Fintype.card_pos Fintype.card_pos
    exact_mod_cast this
  have hNI_pos : (0 : ℝ) < ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by linarith
  have hγ_pos : 0 < γ := by
    have hlog_pos : 0 < Real.log
        (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) := by
      refine Real.log_pos ?_
      rw [one_lt_div heps_pos]
      have hT1 : (1 : ℝ) ≤ (M.T : ℝ) := by exact_mod_cast M.hT
      nlinarith [S.eps_le_half]
    have h1 : 0 < 5 * (1 + S.eps) *
        Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 := by positivity
    have h2 : 0 ≤ 5 * (1 + S.eps) * δ / S.eps := by positivity
    linarith
  let πS := staticPolicy inst pIndep S dBar xStar
  let badRes : Fin (S.stageLen r) → Ic → Set Ω := fun t₀ i ↦
    {ω | M.c i < ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
      (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
        inst.usage τ i (inst.arrival τ ω) k ω * πS.X τ ω k}
  have hunion_eq : {ω | ∃ (t₀ : Fin (S.stageLen r)) (i : Ic),
      M.c i < ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
        (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
          inst.usage τ i (inst.arrival τ ω) k ω * πS.X τ ω k} =
      ⋃ t₀ ∈ (Finset.univ : Finset (Fin (S.stageLen r))),
        ⋃ i ∈ (Finset.univ : Finset Ic), badRes t₀ i := by
    ext ω; simp [badRes]
  rw [hunion_eq]
  have hbad_le : ∀ (t₀ : Fin (S.stageLen r)) (i : Ic),
      P.real (badRes t₀ i) ≤
        S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ)) := by
    intro t₀ i
    have hci : 0 < M.c i := M.hc_pos i
    have hdi : 0 < M.d i := M.hd_pos i
    let Yhat : Ω → ℝ := fun ω ↦
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r),
        ∑ k : K,
          (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
            inst.usage τ i (inst.arrival τ ω) k ω * πS.X τ ω k
    let Yin : Ω → ℝ := fun ω ↦
      ∑ s ∈ Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < t₀.val + 1),
        stageY inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i s t₀ ω
    have hocc_split : ∀ ω,
        (∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
          (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
            inst.usage τ i (inst.arrival τ ω) k ω * πS.X τ ω k) =
        Yhat ω + Yin ω := by
      intro ω
      have hpart : Finset.univ.filter (· ≤ S.stageTime hr t₀) =
          (Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r)) ∪
          ((Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < t₀.val + 1)).image
            (S.stageTime hr)) := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Fin.le_def, StageSchedule.stageTime_val]
        constructor
        · intro hle
          by_cases hlt : τ.val < S.stageLen r
          · exact Or.inl hlt
          · right
            have ht0_lt := t₀.2
            have hs_lt : τ.val - S.stageLen r < S.stageLen r := by
              simp only [StageSchedule.stageLen_def] at hle hlt ht0_lt ⊢; omega
            refine ⟨⟨τ.val - S.stageLen r, hs_lt⟩,
              by simp only [StageSchedule.stageLen_def] at hle hlt ⊢; omega,
              Fin.ext (by
                simp only [StageSchedule.stageTime_val, StageSchedule.stageLen_def] at hlt ⊢
                omega)⟩
        · rintro (hlt | ⟨s, hs, hτ_eq⟩)
          · omega
          · have := congrArg Fin.val hτ_eq
            simp only [StageSchedule.stageTime_val] at this
            omega
      have hdisj : Disjoint
          (Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r))
          ((Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < t₀.val + 1)).image
            (S.stageTime hr)) := by
        rw [Finset.disjoint_left]
        intro τ h1 h2
        rcases Finset.mem_image.mp h2 with ⟨s, _, rfl⟩
        have := (Finset.mem_filter.mp h1).2
        simp only [StageSchedule.stageTime_val] at this
        omega
      rw [hpart, Finset.sum_union hdisj]
      congr 1
      rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by
        have := congrArg Fin.val hab
        simp only [StageSchedule.stageTime_val] at this
        omega))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [stageY_def]
      rw [Finset.sum_eq_single (staticStageActions inst pIndep S dBar xStar hr ω s)]
      · have hx1 : πS.X (S.stageTime hr s) ω
            (staticStageActions inst pIndep S dBar xStar hr ω s) = 1 := by
          simp only [πS, staticPolicy_X_eq, staticStageActions_eq_staticActionAt]
          simp
        have hdiff : (S.stageTime hr t₀).val - (S.stageTime hr s).val + 1 = t₀.val - s.val + 1 := by
          simp only [StageSchedule.stageTime_val]
          omega
        rw [hx1, mul_one, hdiff]
        split_ifs <;> ring
      · intro k _ hk
        have hx0 : πS.X (S.stageTime hr s) ω k = 0 := by
          simp only [πS, staticPolicy_X_eq, staticStageActions_eq_staticActionAt] at hk ⊢
          simp [Ne.symm hk]
        rw [hx0, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hhat_meas : Measurable[blockSigma (atomBlock inst pIndep.coin)
        (strictPastBlockSet M.T (S.stageTime hr ⟨0, S.stageLen_pos r⟩))] Yhat := by
      refine Finset.measurable_sum _ fun τ hτ ↦ Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      have hτ_lt : τ < S.stageTime hr ⟨0, S.stageLen_pos r⟩ := by
        rw [Fin.lt_def, StageSchedule.stageTime_val]
        simpa using (Finset.mem_filter.mp hτ).2
      have hmem_s : ∀ kind : AtomKind,
          (τ, kind) ∈ strictPastBlockSet M.T (S.stageTime hr ⟨0, S.stageLen_pos r⟩) :=
        fun kind ↦ by rw [mem_strictPastBlockSet]; exact hτ_lt
      have hdur := measurable_duration_blockSigma inst pIndep.coin (hmem_s .duration) i
      have hm_arr := measurable_arrival_blockSigma inst pIndep.coin (hmem_s .arrival)
      have hX := (measurable_staticPolicy_X inst pIndep S dBar xStar τ k).mono
        (blockSigma_mono (histBlockSet_subset_strictPastBlockSet_of_lt hτ_lt)) le_rfl
      have husage : Measurable[blockSigma (atomBlock inst pIndep.coin)
          (strictPastBlockSet M.T (S.stageTime hr ⟨0, S.stageLen_pos r⟩))]
          (fun ω ↦ inst.usage τ i (inst.arrival τ ω) k ω) := by
        have heq : (fun ω ↦ inst.usage τ i (inst.arrival τ ω) k ω) =
            fun ω ↦ ∑ j : J, if inst.arrival τ ω = j then inst.usage τ i j k ω else 0 := by
          ext ω
          rw [Finset.sum_eq_single (inst.arrival τ ω)]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact Measurable.ite (hm_arr (measurableSet_singleton j))
          (measurable_usage_blockSigma inst pIndep.coin (hmem_s .payoff) i j k)
          measurable_const
      exact ((Measurable.ite (measurableSet_Ici.preimage hdur)
        measurable_const measurable_const).mul husage).mul hX
    have hhat_bd : ∀ ω, 0 ≤ Yhat ω ∧ Yhat ω ≤ (S.stageLen r : ℝ) * M.aMax := by
      intro ω
      refine ⟨Finset.sum_nonneg fun τ _ ↦ Finset.sum_nonneg fun k _ ↦ ?_, ?_⟩
      · refine mul_nonneg (mul_nonneg ?_ (inst.usage_bounds τ i _ k ω).1)
          (policy_X_nonneg πS τ ω k)
        split_ifs <;> norm_num
      · have hterm_aMax : ∀ τ : Fin M.T,
            ∑ k : K, (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω
              then (1 : ℝ) else 0) * inst.usage τ i (inst.arrival τ ω) k ω * πS.X τ ω k ≤
            M.aMax := by
          intro τ
          calc ∑ k : K, (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω
                  then (1 : ℝ) else 0) * inst.usage τ i (inst.arrival τ ω) k ω * πS.X τ ω k
              ≤ ∑ k : K, M.aMax * πS.X τ ω k := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have h1 : (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω
                    then (1 : ℝ) else 0) * inst.usage τ i (inst.arrival τ ω) k ω ≤ M.aMax := by
                  split_ifs
                  · simpa using (inst.usage_bounds τ i _ k ω).2
                  · simpa using M.haMax.le
                exact mul_le_mul_of_nonneg_right h1 (policy_X_nonneg πS τ ω k)
            _ = M.aMax * ∑ k : K, πS.X τ ω k := by rw [← Finset.mul_sum]
            _ = M.aMax := by rw [πS.X_sum_one, mul_one]
        calc Yhat ω ≤ ∑ _τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r),
              M.aMax := Finset.sum_le_sum fun τ _ ↦ hterm_aMax τ
          _ ≤ (S.stageLen r : ℝ) * M.aMax := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ M.haMax.le
              have hcard : (Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r)).card ≤
                  S.stageLen r := by
                have hsub : (Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r)).image
                    Fin.val ⊆ Finset.range (S.stageLen r) := by
                  intro x hx
                  rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hτ).2
                calc _ = ((Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < S.stageLen r)).image
                        Fin.val).card :=
                      (Finset.card_image_of_injective _ Fin.val_injective).symm
                  _ ≤ (Finset.range (S.stageLen r)).card := Finset.card_le_card hsub
                  _ = S.stageLen r := Finset.card_range _
              exact_mod_cast hcard
    have hstage_mgf : ∀ (m : ℕ) (hm : m ≤ t₀.val + 1),
        ∫ ω, (1 + S.eps) ^ ((γ / M.c i) * (Yhat ω +
          ∑ s ∈ Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < m),
            stageY inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i s t₀ ω)) ∂P ≤
        Real.exp (S.eps * δ) *
          ∏ s ∈ Finset.Ico 0 m,
            (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hemp : Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < 0) = ∅ := by
          ext s; simp
        simp only [hemp, Finset.sum_empty, add_zero, Finset.Ico_self, Finset.prod_empty, mul_one]
        calc ∫ ω, (1 + S.eps) ^ ((γ / M.c i) * Yhat ω) ∂P
            ≤ Real.exp (S.eps * ∑ u ∈ Finset.Icc (dBar + 1) M.dMax, M.tailProb i u) :=
              carryover_mgf_le_exp inst pIndep S hγ0 hγ_cap hr πS.X
                (measurable_staticPolicy_X inst pIndep S dBar xStar)
                (policy_X_nonneg πS) πS.X_sum_one
                (staticPolicy_idle_on_buffer inst pIndep S dBar xStar) i t₀
          _ ≤ Real.exp (S.eps * δ) := by
              rw [Real.exp_le_exp]
              exact mul_le_mul_of_nonneg_left (htail.2.2.2 i) S.eps_pos.le
      | succ m ih =>
        intro hm
        have hm_lt : m < S.stageLen r := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hm.trans t₀.2)
        let curS : Fin (S.stageLen r) := ⟨m, hm_lt⟩
        have hfilt_split : Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < m + 1) =
            insert curS (Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < m)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, curS]
          omega
        have hnot_mem : curS ∉ Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < m) := by
          simp [curS]
        let prevExp : Ω → ℝ := fun ω ↦
          (1 + S.eps) ^ ((γ / M.c i) * (Yhat ω +
            ∑ s ∈ Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < m),
              stageY inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i s t₀ ω))
        let curFactor : Ω → ℝ := fun ω ↦
          (1 + S.eps) ^ ((γ / M.c i) *
            stageY inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i curS t₀ ω)
        have hsplit_fn : (fun ω ↦ (1 + S.eps) ^ ((γ / M.c i) * (Yhat ω +
              ∑ s ∈ Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < m + 1),
                stageY inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i s t₀ ω))) =
            prevExp * curFactor := by
          ext ω
          dsimp only [Pi.mul_apply, prevExp, curFactor]
          rw [hfilt_split, Finset.sum_insert hnot_mem]
          have : (γ / M.c i) * (Yhat ω + (stageY inst S hr
              (staticStageActions inst pIndep S dBar xStar hr ω) i curS t₀ ω +
              ∑ s ∈ Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < m),
                stageY inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i s t₀ ω)) =
              (γ / M.c i) * (Yhat ω +
                ∑ s ∈ Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < m),
                  stageY inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i s t₀ ω) +
              (γ / M.c i) * stageY inst S hr
                (staticStageActions inst pIndep S dBar xStar hr ω) i curS t₀ ω := by ring
          rw [this, Real.rpow_add h1eps]
        have hprev_meas : Measurable[blockSigma (atomBlock inst pIndep.coin)
            (strictPastBlockSet M.T (S.stageTime hr curS))] prevExp := by
          refine measurable_const.pow (measurable_const.mul (Measurable.add ?_ ?_))
          · refine hhat_meas.mono (blockSigma_mono fun idx hidx ↦ ?_) le_rfl
            rw [mem_strictPastBlockSet] at hidx ⊢
            refine lt_of_lt_of_le hidx ?_
            rw [Fin.le_def, StageSchedule.stageTime_val, StageSchedule.stageTime_val]
            dsimp only [curS]
            omega
          · refine Finset.measurable_sum _ fun s hs ↦ ?_
            have hs_lt : s.val < m := (Finset.mem_filter.mp hs).2
            have ht_lt : S.stageTime hr s < S.stageTime hr curS := by
              rw [Fin.lt_def, StageSchedule.stageTime_val, StageSchedule.stageTime_val]
              dsimp only [curS]
              omega
            have hmem_s : ∀ kind : AtomKind,
                (S.stageTime hr s, kind) ∈ strictPastBlockSet M.T (S.stageTime hr curS) :=
              fun kind ↦ by rw [mem_strictPastBlockSet]; exact ht_lt
            have hact_s : ∀ k : K, Measurable[blockSigma (atomBlock inst pIndep.coin)
                (strictPastBlockSet M.T (S.stageTime hr curS))]
                (fun ω ↦ if staticStageActions inst pIndep S dBar xStar hr ω s = k
                  then (1 : ℝ) else 0) := by
              intro k
              have heq_x : (fun ω ↦ if staticStageActions inst pIndep S dBar xStar hr ω s = k
                    then (1 : ℝ) else 0) =
                  fun ω ↦ (staticPolicy inst pIndep S dBar xStar).X (S.stageTime hr s) ω k := by
                ext ω
                rw [staticPolicy_X_eq, staticStageActions_apply, staticActionAt_def]
                by_cases hbuf' : s.val + dBar < S.stageLen r
                · have hex : ∃ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
                      S.stageTime hr' s' = S.stageTime hr s ∧ s'.val + dBar < S.stageLen r' :=
                    ⟨r, hr, s, rfl, hbuf'⟩
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hex),
                    ite_eq_left_of_eq_true _ _ (eq_true hbuf')]
                · have hnot : ¬ ∃ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
                      S.stageTime hr' s' = S.stageTime hr s ∧ s'.val + dBar < S.stageLen r' := by
                    rintro ⟨r', hr', s', heq, hbuf''⟩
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
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
                    ite_eq_right_of_eq_false _ _ (eq_false hbuf')]
              rw [heq_x]
              exact (measurable_staticPolicy_X inst pIndep S dBar xStar (S.stageTime hr s) k).mono
                (blockSigma_mono (histBlockSet_subset_strictPastBlockSet_of_lt ht_lt)) le_rfl
            have heq_y : (fun ω ↦ stageY inst S hr
                  (staticStageActions inst pIndep S dBar xStar hr ω) i s t₀ ω) =
                fun ω ↦ ∑ j : J, ∑ k : K,
                  ((if t₀.val - s.val + 1 ≤ inst.duration (S.stageTime hr s) i ω
                    then (1 : ℝ) else 0) * inst.usage (S.stageTime hr s) i j k ω) *
                  ((if inst.arrival (S.stageTime hr s) ω = j then (1 : ℝ) else 0) *
                    (if staticStageActions inst pIndep S dBar xStar hr ω s = k
                     then (1 : ℝ) else 0)) := by
              ext ω
              rw [stageY_def, Finset.sum_eq_single (inst.arrival (S.stageTime hr s) ω)]
              · rw [Finset.sum_eq_single (staticStageActions inst pIndep S dBar xStar hr ω s)]
                · simp
                · intro k _ hk; simp [Ne.symm hk]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [heq_y]
            refine Finset.measurable_sum Finset.univ fun j _ ↦
              Finset.measurable_sum Finset.univ fun k _ ↦ ?_
            have hm1 : Measurable[blockSigma (atomBlock inst pIndep.coin)
                (strictPastBlockSet M.T (S.stageTime hr curS))]
                (fun ω ↦ (if t₀.val - s.val + 1 ≤ inst.duration (S.stageTime hr s) i ω
                  then (1 : ℝ) else 0) * inst.usage (S.stageTime hr s) i j k ω) :=
              (Measurable.ite (measurableSet_Ici.preimage
                (measurable_duration_blockSigma inst pIndep.coin (hmem_s .duration) i))
                measurable_const measurable_const).mul
                (measurable_usage_blockSigma inst pIndep.coin (hmem_s .payoff) i j k)
            exact hm1.mul ((Measurable.ite ((measurable_arrival_blockSigma inst pIndep.coin
              (hmem_s .arrival)) (measurableSet_singleton j))
              measurable_const measurable_const).mul (hact_s k))
        let curSet : Set (Fin M.T × AtomKind) :=
          {(S.stageTime hr curS, AtomKind.arrival), (S.stageTime hr curS, AtomKind.payoff),
           (S.stageTime hr curS, AtomKind.duration), (S.stageTime hr curS, AtomKind.coin)}
        have hcur_meas : Measurable[blockSigma (atomBlock inst pIndep.coin) curSet] curFactor := by
          refine measurable_const.pow (measurable_const.mul ?_)
          have hmem_c : ∀ kind : AtomKind,
              (S.stageTime hr curS, kind) ∈ curSet :=
            fun kind ↦ by cases kind <;> simp [curSet]
          have heq_y : (fun ω ↦ stageY inst S hr
                (staticStageActions inst pIndep S dBar xStar hr ω) i curS t₀ ω) =
              fun ω ↦ ∑ j : J, ∑ k : K,
                ((if t₀.val - curS.val + 1 ≤ inst.duration (S.stageTime hr curS) i ω
                  then (1 : ℝ) else 0) * inst.usage (S.stageTime hr curS) i j k ω) *
                ((if inst.arrival (S.stageTime hr curS) ω = j then (1 : ℝ) else 0) *
                  (if staticStageActions inst pIndep S dBar xStar hr ω curS = k
                   then (1 : ℝ) else 0)) := by
            ext ω
            rw [stageY_def, Finset.sum_eq_single (inst.arrival (S.stageTime hr curS) ω)]
            · rw [Finset.sum_eq_single (staticStageActions inst pIndep S dBar xStar hr ω curS)]
              · simp
              · intro k _ hk; simp [Ne.symm hk]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [heq_y]
          refine Finset.measurable_sum Finset.univ fun j _ ↦
            Finset.measurable_sum Finset.univ fun k _ ↦ ?_
          have hm1 : Measurable[blockSigma (atomBlock inst pIndep.coin) curSet]
              (fun ω ↦ (if t₀.val - curS.val + 1 ≤ inst.duration (S.stageTime hr curS) i ω
                then (1 : ℝ) else 0) * inst.usage (S.stageTime hr curS) i j k ω) :=
            (Measurable.ite (measurableSet_Ici.preimage
              (measurable_duration_blockSigma inst pIndep.coin (hmem_c .duration) i))
              measurable_const measurable_const).mul
              (measurable_usage_blockSigma inst pIndep.coin (hmem_c .payoff) i j k)
          have hact_c : Measurable[blockSigma (atomBlock inst pIndep.coin) curSet]
              (fun ω ↦ if staticStageActions inst pIndep S dBar xStar hr ω curS = k
                then (1 : ℝ) else 0) := by
            have heq_a : (fun ω ↦ if staticStageActions inst pIndep S dBar xStar hr ω curS = k
                  then (1 : ℝ) else 0) =
                fun ω ↦ if curS.val + dBar < S.stageLen r then
                  if staticAction M (staticDist M xStar S.eps
                      (inst.arrival (S.stageTime hr curS) ω))
                    (pIndep.coin (S.stageTime hr curS) ω) = k then (1 : ℝ) else 0
                else if M.kNull = k then (1 : ℝ) else 0 := by
              ext ω; rw [staticStageActions_apply]; split_ifs <;> rfl
            rw [heq_a]
            by_cases hb : curS.val + dBar < S.stageLen r
            · simp only [hb, ↓reduceIte]
              have heq2 : (fun ω ↦ if staticAction M (staticDist M xStar S.eps
                    (inst.arrival (S.stageTime hr curS) ω))
                    (pIndep.coin (S.stageTime hr curS) ω) = k then (1 : ℝ) else 0) =
                  fun ω ↦ ∑ j' : J, if inst.arrival (S.stageTime hr curS) ω = j' then
                    (if staticAction M (staticDist M xStar S.eps j')
                        (pIndep.coin (S.stageTime hr curS) ω) = k then (1 : ℝ) else 0) else 0 := by
                ext ω
                rw [Finset.sum_eq_single (inst.arrival (S.stageTime hr curS) ω)]
                · simp
                · intro j' _ hj'; simp [Ne.symm hj']
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              rw [heq2]
              refine Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
              exact Measurable.ite ((measurable_arrival_blockSigma inst pIndep.coin
                (hmem_c .arrival)) (measurableSet_singleton j'))
                ((measurable_staticAction_eq_ind M (staticDist M xStar S.eps j') k).comp
                  (measurable_coin_blockSigma inst pIndep.coin (hmem_c .coin)))
                measurable_const
            · simp only [hb, ↓reduceIte]; exact measurable_const
          exact hm1.mul ((Measurable.ite ((measurable_arrival_blockSigma inst pIndep.coin
            (hmem_c .arrival)) (measurableSet_singleton j))
            measurable_const measurable_const).mul hact_c)
        have hdisj_sc : Disjoint
            (strictPastBlockSet M.T (S.stageTime hr curS)) curSet := by
          rw [Set.disjoint_left]
          intro idx h1 h2
          simp only [mem_strictPastBlockSet, curSet, Set.mem_insert_iff,
            Set.mem_singleton_iff] at h1 h2
          rcases h2 with rfl | rfl | rfl | rfl <;> exact lt_irrefl _ h1
        have hind_sc := indepFun_of_disjoint_blocks inst pIndep hdisj_sc hprev_meas hcur_meas
        rw [hsplit_fn, hind_sc.integral_mul_eq_mul_integral
          (hprev_meas.mono
            (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).aestronglyMeasurable
          (hcur_meas.mono
            (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).aestronglyMeasurable]
        have hcur_le := static_step_res_mgf_le inst pIndep S hγ0 hγ_cap hx_feas dBar hr curS t₀ i
        have hico_split : Finset.Ico 0 (m + 1) = insert m (Finset.Ico 0 m) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico_split, Finset.prod_insert (by simp)]
        calc (∫ ω, prevExp ω ∂P) * (∫ ω, curFactor ω ∂P)
            ≤ (Real.exp (S.eps * δ) *
                ∏ s ∈ Finset.Ico 0 m,
                  (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps))))) *
              (1 + S.eps * (γ * M.tailProb i (t₀.val - curS.val + 1) / (M.d i * (1 + S.eps)))) :=
              mul_le_mul (ih (Nat.le_of_succ_le hm)) hcur_le
                (integral_nonneg fun _ ↦ Real.rpow_nonneg h1eps.le _)
                (mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun s _ ↦ by
                  have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps))) :=
                    mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
                      (mul_nonneg hdi.le h1eps.le))
                  linarith))
          _ = Real.exp (S.eps * δ) *
                ((1 + S.eps * (γ * M.tailProb i (t₀.val - m + 1) / (M.d i * (1 + S.eps)))) *
                  ∏ s ∈ Finset.Ico 0 m,
                    (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps))))) := by
              dsimp only [curS]; ring
    have htot_mgf :
        ∫ ω, (1 + S.eps) ^ ((γ / M.c i) * (Yhat ω + Yin ω)) ∂P ≤
        Real.exp (S.eps * δ) *
          ∏ s ∈ Finset.Ico 0 (t₀.val + 1),
            (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) :=
      hstage_mgf (t₀.val + 1) le_rfl
    have hmarkov : P.real (badRes t₀ i) ≤
        (1 + S.eps) ^ (-γ) *
          ∫ ω, (1 + S.eps) ^ ((γ / M.c i) * (Yhat ω + Yin ω)) ∂P := by
      have hsub : badRes t₀ i ⊆
          {ω | (1 + S.eps) ^ γ ≤ (1 + S.eps) ^ ((γ / M.c i) * (Yhat ω + Yin ω))} := by
        intro ω hω
        simp only [badRes, Set.mem_ofPred_eq] at hω ⊢
        rw [hocc_split] at hω
        have hexp_ge : γ ≤ (γ / M.c i) * (Yhat ω + Yin ω) := by
          calc γ = (γ / M.c i) * M.c i := by field_simp [hci.ne']
            _ ≤ (γ / M.c i) * (Yhat ω + Yin ω) :=
                mul_le_mul_of_nonneg_left hω.le (div_nonneg hγ0 hci.le)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [S.eps_pos]) hexp_ge
      have hmgf_int : Integrable (fun ω ↦ (1 + S.eps) ^ ((γ / M.c i) * (Yhat ω + Yin ω))) P := by
        let hb_hi := (1 + S.eps) ^ ((γ / M.c i) *
          ((S.stageLen r : ℝ) * M.aMax + (S.stageLen r : ℝ) * M.aMax))
        refine Integrable.of_mem_Icc 0 hb_hi ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
        · have hm_in : Measurable Yin := by
            refine Finset.measurable_sum _ fun s _ ↦ ?_
            have heq_y : (fun ω ↦ stageY inst S hr
                  (staticStageActions inst pIndep S dBar xStar hr ω) i s t₀ ω) =
                fun ω ↦ ∑ j : J, ∑ k : K,
                  ((if t₀.val - s.val + 1 ≤ inst.duration (S.stageTime hr s) i ω
                    then (1 : ℝ) else 0) * inst.usage (S.stageTime hr s) i j k ω) *
                  ((if inst.arrival (S.stageTime hr s) ω = j then (1 : ℝ) else 0) *
                    (if staticStageActions inst pIndep S dBar xStar hr ω s = k
                     then (1 : ℝ) else 0)) := by
              ext ω
              rw [stageY_def, Finset.sum_eq_single (inst.arrival (S.stageTime hr s) ω)]
              · rw [Finset.sum_eq_single (staticStageActions inst pIndep S dBar xStar hr ω s)]
                · simp
                · intro k _ hk; simp [Ne.symm hk]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [heq_y]
            refine Finset.measurable_sum Finset.univ fun j _ ↦
              Finset.measurable_sum Finset.univ fun k _ ↦ ?_
            have hact_m : Measurable (fun ω ↦
                if staticStageActions inst pIndep S dBar xStar hr ω s = k
                then (1 : ℝ) else 0) := by
              have heq_a : (fun ω ↦ if staticStageActions inst pIndep S dBar xStar hr ω s = k
                    then (1 : ℝ) else 0) =
                  fun ω ↦ if s.val + dBar < S.stageLen r then
                    if staticAction M (staticDist M xStar S.eps
                        (inst.arrival (S.stageTime hr s) ω))
                      (pIndep.coin (S.stageTime hr s) ω) = k then (1 : ℝ) else 0
                  else if M.kNull = k then (1 : ℝ) else 0 := by
                ext ω; rw [staticStageActions_apply]; split_ifs <;> rfl
              rw [heq_a]
              by_cases hb : s.val + dBar < S.stageLen r
              · simp only [hb, ↓reduceIte]
                have heq2 : (fun ω ↦ if staticAction M (staticDist M xStar S.eps
                      (inst.arrival (S.stageTime hr s) ω))
                      (pIndep.coin (S.stageTime hr s) ω) = k then (1 : ℝ) else 0) =
                    fun ω ↦ ∑ j' : J, if inst.arrival (S.stageTime hr s) ω = j' then
                      (if staticAction M (staticDist M xStar S.eps j')
                          (pIndep.coin (S.stageTime hr s) ω) = k then (1 : ℝ) else 0) else 0 := by
                  ext ω
                  rw [Finset.sum_eq_single (inst.arrival (S.stageTime hr s) ω)]
                  · simp
                  · intro j' _ hj'; simp [Ne.symm hj']
                  · intro hmem; exact absurd (Finset.mem_univ _) hmem
                rw [heq2]
                refine Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
                exact Measurable.ite ((inst.arrival_meas _) (measurableSet_singleton j'))
                  ((measurable_staticAction_eq_ind M (staticDist M xStar S.eps j') k).comp
                    (pIndep.coin_meas _))
                  measurable_const
              · simp only [hb, ↓reduceIte]; exact measurable_const
            exact ((Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas _ i))
              measurable_const measurable_const).mul (inst.usage_meas _ i j k)).mul
              ((Measurable.ite ((inst.arrival_meas _) (measurableSet_singleton j))
                measurable_const measurable_const).mul hact_m)
          exact (measurable_const.pow (measurable_const.mul
            ((hhat_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).add
              hm_in))).aemeasurable
        · refine ⟨Real.rpow_nonneg h1eps.le _, Real.rpow_le_rpow_of_exponent_le
            (by linarith [S.eps_pos]) ?_⟩
          refine mul_le_mul_of_nonneg_left (add_le_add (hhat_bd ω).2 ?_) (div_nonneg hγ0 hci.le)
          calc Yin ω
              ≤ ∑ _s ∈ Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < t₀.val + 1),
                  M.aMax := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [stageY_def]
                split_ifs
                · exact (inst.usage_bounds _ i _ _ ω).2
                · exact M.haMax.le
            _ ≤ (S.stageLen r : ℝ) * M.aMax := by
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ M.haMax.le
                have hcard :
                    (Finset.univ.filter (fun s : Fin (S.stageLen r) ↦ s.val < t₀.val + 1)).card ≤
                    S.stageLen r := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
                exact_mod_cast hcard
      have hm1 := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg h1eps.le _) hmgf_int
        ((1 + S.eps) ^ γ)
      have hpos_pow : 0 < (1 + S.eps) ^ γ := Real.rpow_pos_of_pos h1eps γ
      have hm2 : P.real {ω | (1 + S.eps) ^ γ ≤ (1 + S.eps) ^ ((γ / M.c i) * (Yhat ω + Yin ω))} ≤
          (1 + S.eps) ^ (-γ) *
            ∫ ω, (1 + S.eps) ^ ((γ / M.c i) * (Yhat ω + Yin ω)) ∂P := by
        rw [Real.rpow_neg h1eps.le, inv_mul_eq_div, le_div_iff₀' hpos_pow]
        exact hm1
      exact (measureReal_mono hsub).trans hm2
    have hprod_le :
        (∏ s ∈ Finset.Ico 0 (t₀.val + 1),
          (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps))))) ≤
        Real.exp (S.eps * γ / (1 + S.eps)) := by
      calc (∏ s ∈ Finset.Ico 0 (t₀.val + 1),
              (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))))
          ≤ ∏ s ∈ Finset.Ico 0 (t₀.val + 1),
              Real.exp (S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) := by
            have hprod_aux : ∀ (S_fin : Finset ℕ),
                (∏ s ∈ S_fin,
                  (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps))))) ≤
                ∏ s ∈ S_fin,
                  Real.exp (S.eps *
                    (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) := by
              intro S_fin
              induction S_fin using Finset.induction_on with
              | empty => simp
              | insert a S_fin ha ih_p =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                have ha_nn : 0 ≤ 1 + S.eps *
                    (γ * M.tailProb i (t₀.val - a + 1) / (M.d i * (1 + S.eps))) := by
                  have : 0 ≤ S.eps *
                      (γ * M.tailProb i (t₀.val - a + 1) / (M.d i * (1 + S.eps))) :=
                    mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
                      (mul_nonneg hdi.le h1eps.le))
                  linarith
                have ha_le : 1 + S.eps *
                    (γ * M.tailProb i (t₀.val - a + 1) / (M.d i * (1 + S.eps))) ≤
                    Real.exp (S.eps *
                      (γ * M.tailProb i (t₀.val - a + 1) / (M.d i * (1 + S.eps)))) := by
                  linarith [Real.add_one_le_exp
                    (S.eps * (γ * M.tailProb i (t₀.val - a + 1) / (M.d i * (1 + S.eps))))]
                exact mul_le_mul ha_le ih_p
                  (Finset.prod_nonneg fun s _ ↦ by
                    have : 0 ≤ S.eps *
                        (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps))) :=
                      mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
                        (mul_nonneg hdi.le h1eps.le))
                    linarith)
                  (ha_nn.trans ha_le)
            exact hprod_aux _
        _ = Real.exp (∑ s ∈ Finset.Ico 0 (t₀.val + 1),
              S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (S.eps * γ / (1 + S.eps)) := by
            rw [Real.exp_le_exp]
            have hsum_eq : ∑ s ∈ Finset.Ico 0 (t₀.val + 1),
                S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps))) =
                (S.eps * γ / (M.d i * (1 + S.eps))) *
                  ∑ s ∈ Finset.Ico 0 (t₀.val + 1), M.tailProb i (t₀.val - s + 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hsum_eq]
            have htail_sum : ∑ s ∈ Finset.Ico 0 (t₀.val + 1), M.tailProb i (t₀.val - s + 1) ≤
                M.d i := by
              rw [M.hd_eq i]
              let f : ℕ → ℕ := fun s ↦ t₀.val - s + 1
              have hinj : Set.InjOn f (Finset.Ico 0 (t₀.val + 1)) := by
                intro a ha b hb hab
                simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
                dsimp only [f] at hab
                omega
              rw [← Finset.sum_image hinj]
              have hsplit : ∑ u ∈ (Finset.Ico 0 (t₀.val + 1)).image f, M.tailProb i u =
                  (∑ u ∈ ((Finset.Ico 0 (t₀.val + 1)).image f).filter (· ≤ M.dMax),
                    M.tailProb i u) +
                  (∑ u ∈ ((Finset.Ico 0 (t₀.val + 1)).image f).filter (fun u ↦ ¬ u ≤ M.dMax),
                    M.tailProb i u) :=
                (Finset.sum_filter_add_sum_filter_not _ _ _).symm
              rw [hsplit]
              have hz : ∑ u ∈ ((Finset.Ico 0 (t₀.val + 1)).image f).filter (fun u ↦ ¬ u ≤ M.dMax),
                  M.tailProb i u = 0 :=
                Finset.sum_eq_zero fun u hu ↦ M.htail_zero i u
                  (Nat.lt_of_not_le (Finset.mem_filter.mp hu).2)
              rw [hz, add_zero]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ ↦ M.htail_nonneg i u
              intro u hu
              rw [Finset.mem_filter, Finset.mem_image] at hu
              rcases hu with ⟨⟨s, hs, rfl⟩, hle_d⟩
              rw [Finset.mem_Ico] at hs
              rw [Finset.mem_Icc]
              exact ⟨by dsimp only [f]; omega, hle_d⟩
            calc (S.eps * γ / (M.d i * (1 + S.eps))) *
                  ∑ s ∈ Finset.Ico 0 (t₀.val + 1), M.tailProb i (t₀.val - s + 1)
                ≤ (S.eps * γ / (M.d i * (1 + S.eps))) * M.d i :=
                  mul_le_mul_of_nonneg_left htail_sum
                    (div_nonneg (mul_nonneg S.eps_pos.le hγ0) (mul_nonneg hdi.le h1eps.le))
              _ = S.eps * γ / (1 + S.eps) := by field_simp [hdi.ne']
    have hexp_le : S.eps * δ - γ * Real.log (1 + S.eps) + S.eps * γ / (1 + S.eps) ≤
        -Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) := by
      have hlog_bd := eps_div_add_sq_le_log_one_add S.eps_pos.le S.eps_le_half
      have h1 : S.eps * δ - γ * Real.log (1 + S.eps) + S.eps * γ / (1 + S.eps) =
          S.eps * δ - γ * (Real.log (1 + S.eps) - S.eps / (1 + S.eps)) := by ring
      rw [h1]
      have h2 : S.eps ^ 2 / (5 * (1 + S.eps)) ≤ Real.log (1 + S.eps) - S.eps / (1 + S.eps) := by
        linarith
      have h3 : γ * (S.eps ^ 2 / (5 * (1 + S.eps))) ≤
          γ * (Real.log (1 + S.eps) - S.eps / (1 + S.eps)) :=
        mul_le_mul_of_nonneg_left h2 hγ0
      have h4 : Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) +
          S.eps * δ ≤ γ * (S.eps ^ 2 / (5 * (1 + S.eps))) := by
        have hsq_nn : 0 ≤ S.eps ^ 2 / (5 * (1 + S.eps)) :=
          div_nonneg (sq_nonneg S.eps) (mul_nonneg (by norm_num) h1eps.le)
        have hmul := mul_le_mul_of_nonneg_right hγ_scale hsq_nn
        have hcancel : (5 * (1 + S.eps) *
            Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
            S.eps ^ 2 + 5 * (1 + S.eps) * δ / S.eps) * (S.eps ^ 2 / (5 * (1 + S.eps))) =
            Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) +
            S.eps * δ := by
          field_simp [S.eps_pos.ne', h1eps.ne']
        linarith
      linarith
    calc P.real (badRes t₀ i)
        ≤ (1 + S.eps) ^ (-γ) *
            ∫ ω, (1 + S.eps) ^ ((γ / M.c i) * (Yhat ω + Yin ω)) ∂P := hmarkov
      _ ≤ (1 + S.eps) ^ (-γ) *
            (Real.exp (S.eps * δ) *
              ∏ s ∈ Finset.Ico 0 (t₀.val + 1),
                (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps))))) :=
            mul_le_mul_of_nonneg_left htot_mgf (Real.rpow_nonneg h1eps.le _)
      _ ≤ (1 + S.eps) ^ (-γ) * (Real.exp (S.eps * δ) * Real.exp (S.eps * γ / (1 + S.eps))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _))
              (Real.rpow_nonneg h1eps.le _)
      _ = Real.exp (S.eps * δ - γ * Real.log (1 + S.eps) + S.eps * γ / (1 + S.eps)) := by
            rw [Real.rpow_def_of_pos h1eps, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
      _ ≤ Real.exp (-Real.log
            (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps)) :=
            Real.exp_le_exp.mpr hexp_le
      _ = S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ)) := by
            have harg_pos : 0 < 2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) *
                (M.T : ℝ) / S.eps :=
              div_pos (mul_pos (mul_pos (by norm_num) hNI_pos) hT_pos) S.eps_pos
            rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
  calc P.real (⋃ t₀ ∈ (Finset.univ : Finset (Fin (S.stageLen r))),
          ⋃ i ∈ (Finset.univ : Finset Ic), badRes t₀ i)
      ≤ ∑ t₀ : Fin (S.stageLen r), P.real (⋃ i ∈ (Finset.univ : Finset Ic), badRes t₀ i) :=
        finset_measureReal_biUnion_le _ _
    _ ≤ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, P.real (badRes t₀ i) :=
        Finset.sum_le_sum fun _ _ ↦ finset_measureReal_biUnion_le _ _
    _ ≤ ∑ _t₀ : Fin (S.stageLen r), ∑ _i : Ic,
          S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ)) :=
        Finset.sum_le_sum fun t₀ _ ↦ Finset.sum_le_sum fun i _ ↦ hbad_le t₀ i
    _ = (S.stageLen r : ℝ) * (Fintype.card Ic : ℝ) *
          (S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (S.stageLen r : ℝ) * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) *
          (S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ))) := by
        have hcard_le : (Fintype.card Ic : ℝ) ≤ ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_left (Fintype.card Ic) (Fintype.card Ir)
        have hfrac_nn : 0 ≤ S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) *
            (M.T : ℝ)) :=
          div_nonneg S.eps_pos.le (mul_nonneg (mul_nonneg (by norm_num) hNI_pos.le) hT_pos.le)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _)) hfrac_nn
    _ = ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps := by
        field_simp [hNI_pos.ne', hT_pos.ne']

private lemma integral_arrival_mul_staticAction_stage [DecidableEq J] [DecidableEq K]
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

private lemma measurable_pi_of {ι Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {f : Ω → ι → α} (hf : ∀ i, Measurable[mΩ] (fun ω ↦ f ω i)) :
    Measurable[mΩ] f :=
  let := mΩ
  measurable_pi_iff.mpr hf

private lemma static_step_rew_blockMeas [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (xStar : J → K → ℝ) (dBar : ℕ)
    {r : ℕ} (hr : r < S.l) (τ : Fin (S.stageLen r)) (hbuf : τ.val + dBar < S.stageLen r)
    (i : Ir) :
    Measurable[blockSigma (atomBlock inst pIndep.coin)
        {(S.stageTime hr τ, AtomKind.arrival), (S.stageTime hr τ, AtomKind.coin),
         (S.stageTime hr τ, AtomKind.payoff)}]
      (fun ω ↦ stageZ inst S hr
        (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) := by
  classical
  let t := S.stageTime hr τ
  let stepSet : Set (Fin M.T × AtomKind) :=
    {(t, AtomKind.arrival), (t, AtomKind.coin), (t, AtomKind.payoff)}
  have hmem_arr : (t, AtomKind.arrival) ∈ stepSet := by simp [stepSet]
  have hmem_coin : (t, AtomKind.coin) ∈ stepSet := by simp [stepSet]
  have hmem_pay : (t, AtomKind.payoff) ∈ stepSet := by simp [stepSet]
  have heq : (fun ω ↦ stageZ inst S hr
        (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) =
      fun ω ↦ ∑ j : J, ∑ k : K,
        inst.reward t i j k ω *
        ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
          (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
           then (1 : ℝ) else 0)) := by
    ext ω
    rw [stageZ_def, staticStageActions_apply, ite_eq_left_of_eq_true _ _ (eq_true hbuf)]
    rw [Finset.sum_eq_single (inst.arrival t ω)]
    · rw [Finset.sum_eq_single
          (staticAction M (staticDist M xStar S.eps (inst.arrival t ω)) (pIndep.coin t ω))]
      · simp [t]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hrew : Measurable[blockSigma (atomBlock inst pIndep.coin) stepSet]
      (inst.reward t i j k) :=
    measurable_reward_blockSigma inst pIndep.coin hmem_pay i j k
  have harr : Measurable[blockSigma (atomBlock inst pIndep.coin) stepSet]
      (fun ω ↦ if inst.arrival t ω = j then (1 : ℝ) else 0) :=
    Measurable.ite
      ((measurable_arrival_blockSigma inst pIndep.coin hmem_arr) (measurableSet_singleton j))
      measurable_const measurable_const
  have hcoin : Measurable[blockSigma (atomBlock inst pIndep.coin) stepSet] (fun ω ↦
      if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
      then (1 : ℝ) else 0) :=
    (measurable_staticAction_eq_ind M (staticDist M xStar S.eps j) k).comp
      (measurable_coin_blockSigma inst pIndep.coin hmem_coin)
  exact hrew.mul (harr.mul hcoin)

private lemma static_step_rew_mean_ge [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {xStar : J → K → ℝ} {lamStar lam : ℝ}
    (hx_feas : IsLPSSFeasible M xStar lamStar) (hlam_le : lam ≤ lamStar)
    (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (τ : Fin (S.stageLen r)) (hbuf : τ.val + dBar < S.stageLen r) (i : Ir) :
    lam / (1 + S.eps) ≤
      ∫ ω, stageZ inst S hr
        (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω ∂P := by
  classical
  have _ : IsProbabilityMeasure P := inst.hP
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hwMax : 0 < M.wMax := M.hwMax
  have hq_dist : ∀ j : J, IsProbDist (staticDist M xStar S.eps j) :=
    fun j ↦ staticDist_isProbDist M hx_feas.nonneg hx_feas.sum_le_one S.eps_pos j
  set t := S.stageTime hr τ
  let Zcur : Ω → ℝ := fun ω ↦
    stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω
  have hZcur_eq : Zcur = fun ω ↦
      ∑ j : J, ∑ k : K,
        inst.reward t i j k ω *
        ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
          (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
           then (1 : ℝ) else 0)) := by
    ext ω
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
  have hterm_int : ∀ (j : J) (k : K), Integrable (fun ω ↦
      inst.reward t i j k ω *
      ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
        (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
         then (1 : ℝ) else 0))) P := by
    intro j k
    refine Integrable.of_mem_Icc 0 M.wMax ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · have hm2 : Measurable (fun ω ↦
          (if inst.arrival t ω = j then (1 : ℝ) else 0) *
            (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
             then (1 : ℝ) else 0)) :=
        (Measurable.ite ((inst.arrival_meas t) (measurableSet_singleton j))
          measurable_const measurable_const).mul
          ((measurable_staticAction_eq_ind M (staticDist M xStar S.eps j) k).comp
            (pIndep.coin_meas t))
      exact ((inst.reward_meas t i j k).mul hm2).aemeasurable
    · constructor
      · exact mul_nonneg (inst.reward_bounds t i j k ω).1
          (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      · have hb : (if inst.arrival t ω = j then (1 : ℝ) else 0) *
            (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
             then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        have hnn1 : 0 ≤ (if inst.arrival t ω = j then (1 : ℝ) else 0) *
            (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
             then (1 : ℝ) else 0) :=
          mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
        calc inst.reward t i j k ω * ((if inst.arrival t ω = j then (1 : ℝ) else 0) *
              if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
              then (1 : ℝ) else 0) ≤ M.wMax * 1 :=
              mul_le_mul (inst.reward_bounds t i j k ω).2 hb hnn1 hwMax.le
          _ = M.wMax := mul_one _
  have hZcur_mean : ∫ ω, Zcur ω ∂P =
      ∑ j : J, ∑ k : K, M.w i j k * (M.p j * staticDist M xStar S.eps j k) := by
    rw [hZcur_eq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int j k]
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
      (Measurable.ite
        ((measurable_arrival_blockSigma inst pIndep.coin
          (by simp : (t, AtomKind.arrival) ∈ histBlockSet M.T t)) (measurableSet_singleton j))
        measurable_const measurable_const).mul
        ((measurable_staticAction_eq_ind M (staticDist M xStar S.eps j) k).comp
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
      integral_arrival_mul_staticAction_stage inst pIndep (hq_dist j) t j k]
  change lam / (1 + S.eps) ≤ ∫ ω, Zcur ω ∂P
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

private lemma stage_static_rew_shortfall_le [Nonempty Ir] [Nonempty Ic]
    [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {η_sub : ℝ}
    {xStar : J → K → ℝ} {lamStar lam : ℝ}
    (hx_feas : IsLPSSFeasible M xStar lamStar)
    {dBar : ℕ} (hdBar_le : 2 * dBar ≤ S.tBase)
    (hη0 : 0 < η_sub) (_hη1 : η_sub < 1)
    (hlam0 : 0 < lam) (hlam_le : lam ≤ lamStar)
    {r : ℕ} (hr : r < S.l)
    (hez_le : epsZ M S η_sub r lam ≤ 1 / 2) :
    P.real {ω | ∃ i : Ir,
      (∑ τ : Fin (S.stageLen r),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) <
      ((S.stageLen r - dBar : ℕ) : ℝ) * lam * (1 - epsZ M S η_sub r lam) / (1 + S.eps)} ≤
      (Fintype.card Ir : ℝ) *
        (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
          ((1 / 2 : ℝ)) := by
  classical
  have _ : IsProbabilityMeasure P := inst.hP
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hwMax : 0 < M.wMax := M.hwMax
  set ez := epsZ M S η_sub r lam
  have hez0 : 0 ≤ ez := epsZ_nonneg M S η_sub r lam
  have h1ez : 0 < 1 - ez := by linarith
  have hNI_pos : (0 : ℝ) < ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic :=
      Nat.add_le_add Fintype.card_pos Fintype.card_pos
    have : (2 : ℝ) ≤ ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hl_pos : (0 : ℝ) < (S.l : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.hl
  let n := S.stageLen r - dBar
  let sτ : Fin n → Fin (S.stageLen r) := fun τ ↦
    ⟨τ.val, Nat.lt_of_lt_of_le τ.2 (Nat.sub_le _ _)⟩
  have hsτ_inj : Function.Injective sτ := fun a b h ↦
    Fin.ext (by simpa [sτ] using congrArg (Fin.val : Fin (S.stageLen r) → ℕ) h)
  have hbuf : ∀ τ : Fin n, (sτ τ).val + dBar < S.stageLen r := fun τ ↦ by
    have := τ.2
    dsimp only [sτ, n] at this ⊢
    omega
  let badRew : Ir → Set Ω := fun i ↦
    {ω | (∑ τ : Fin (S.stageLen r),
      stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) <
      (n : ℝ) * lam * (1 - ez) / (1 + S.eps)}
  have hunion_eq : {ω | ∃ i : Ir,
      (∑ τ : Fin (S.stageLen r),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) <
      ((S.stageLen r - dBar : ℕ) : ℝ) * lam * (1 - epsZ M S η_sub r lam) / (1 + S.eps)} =
      ⋃ i ∈ (Finset.univ : Finset Ir), badRew i := by
    ext ω; simp [badRew, ez, n]
  rw [hunion_eq]
  have hbad_le : ∀ i : Ir, P.real (badRew i) ≤
      (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
        ((1 / 2 : ℝ)) := by
    intro i
    let X : Fin n → Ω → ℝ := fun τ ω ↦
      stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i (sτ τ) ω
    let stepBlock : Fin n → Set (Fin M.T × AtomKind) := fun τ ↦
      {(S.stageTime hr (sτ τ), AtomKind.arrival), (S.stageTime hr (sτ τ), AtomKind.coin),
       (S.stageTime hr (sτ τ), AtomKind.payoff)}
    have hX_bmeas : ∀ τ : Fin n,
        Measurable[blockSigma (atomBlock inst pIndep.coin) (stepBlock τ)] (X τ) := fun τ ↦
      static_step_rew_blockMeas inst pIndep S xStar dBar hr (sτ τ) (hbuf τ) i
    have hX_indep : iIndepFun X P := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S_fin sets hsets
      induction S_fin using Finset.induction_on with
      | empty => simp [measure_univ]
      | @insert a S_fin ha ih =>
        rw [Finset.set_biInter_insert, Finset.prod_insert ha]
        have hdisj : Disjoint (stepBlock a) (⋃ τ ∈ S_fin, stepBlock τ) := by
          rw [Set.disjoint_left]
          intro idx h1 h2
          simp only [Set.mem_iUnion, exists_prop] at h2
          rcases h2 with ⟨τ, hτ, h2⟩
          have h1_fst : idx.1 = S.stageTime hr (sτ a) := by
            simp only [stepBlock, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
            rcases h1 with rfl | rfl | rfl <;> rfl
          have h2_fst : idx.1 = S.stageTime hr (sτ τ) := by
            simp only [stepBlock, Set.mem_insert_iff, Set.mem_singleton_iff] at h2
            rcases h2 with rfl | rfl | rfl <;> rfl
          have hval : (S.stageTime hr (sτ a)).val = (S.stageTime hr (sτ τ)).val :=
            congrArg Fin.val (h1_fst.symm.trans h2_fst)
          simp only [StageSchedule.stageTime_val, sτ] at hval
          have ha_eq : a = τ := Fin.ext (by omega)
          exact ha (ha_eq ▸ hτ)
        let V : Ω → (↥S_fin → ℝ) := fun ω τ ↦ X τ.1 ω
        have hV_meas : Measurable[blockSigma (atomBlock inst pIndep.coin)
            (⋃ τ ∈ S_fin, stepBlock τ)] V :=
          measurable_pi_of fun τ ↦
            (hX_bmeas τ.1).mono
              (blockSigma_mono (Set.subset_biUnion_of_mem (u := stepBlock) τ.2)) le_rfl
        have hind := indepFun_of_disjoint_blocks inst pIndep hdisj (hX_bmeas a) hV_meas
        have ht_meas : MeasurableSet (Set.univ.pi fun τ : ↥S_fin ↦ sets τ.1) :=
          MeasurableSet.univ_pi fun τ ↦ hsets τ.1 (Finset.mem_insert_of_mem τ.2)
        have hpre_eq : V ⁻¹' (Set.univ.pi fun τ : ↥S_fin ↦ sets τ.1) =
            ⋂ τ ∈ S_fin, X τ ⁻¹' sets τ := by
          ext ω; simp [V]
        have hm := hind.measure_inter_preimage_eq_mul (sets a)
          (Set.univ.pi fun τ : ↥S_fin ↦ sets τ.1)
          (hsets a (Finset.mem_insert_self a S_fin)) ht_meas
        rw [hpre_eq] at hm
        rw [hm, ih (fun τ hτ ↦ hsets τ (Finset.mem_insert_of_mem hτ))]
    have hX_meas : ∀ τ ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X τ) P := fun τ _ ↦
      ((hX_bmeas τ).mono
        (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).aemeasurable
    have hX_bounds : ∀ τ ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, X τ ω ∈ Set.Icc 0 M.wMax :=
      fun τ _ ↦ Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [X]; rw [stageZ_def]; exact inst.reward_bounds _ i _ _ ω
    set μ : ℝ := ∑ τ : Fin n, P[X τ]
    have hμ_ge : (n : ℝ) * lam / (1 + S.eps) ≤ μ := by
      have hterm : ∀ τ : Fin n, lam / (1 + S.eps) ≤ P[X τ] := fun τ ↦
        static_step_rew_mean_ge inst pIndep S hx_feas hlam_le dBar hr (sτ τ) (hbuf τ) i
      calc (n : ℝ) * lam / (1 + S.eps)
          = ∑ _τ : Fin n, lam / (1 + S.eps) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ τ : Fin n, P[X τ] := Finset.sum_le_sum fun τ _ ↦ hterm τ
    have hbad_sub : badRew i ⊆ {ω | ∑ τ : Fin n, X τ ω ≤ (1 - ez) * μ} := by
      intro ω hω
      simp only [badRew, Set.mem_ofPred_eq] at hω ⊢
      have hX_sum_le : ∑ τ : Fin n, X τ ω ≤ ∑ τ : Fin (S.stageLen r),
          stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω := by
        dsimp only [X]
        have himg : (∑ τ : Fin n, stageZ inst S hr
              (staticStageActions inst pIndep S dBar xStar hr ω) i (sτ τ) ω) =
            ∑ τ' ∈ Finset.univ.image sτ,
              stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ' ω :=
          (Finset.sum_image (s := (Finset.univ : Finset (Fin n)))
            (f := fun τ' ↦ stageZ inst S hr
              (staticStageActions inst pIndep S dBar xStar hr ω) i τ' ω)
            fun a _ b _ hab ↦ hsτ_inj hab).symm
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun τ' _ _ ↦ ?_
        rw [stageZ_def]
        exact (inst.reward_bounds _ i _ _ ω).1
      have hrhs_le : (n : ℝ) * lam * (1 - ez) / (1 + S.eps) ≤ (1 - ez) * μ := by
        have heq_mul : (n : ℝ) * lam * (1 - ez) / (1 + S.eps) =
            (1 - ez) * ((n : ℝ) * lam / (1 + S.eps)) := by ring
        rw [heq_mul]
        exact mul_le_mul_of_nonneg_left hμ_ge h1ez.le
      linarith
    have hchernoff := chernoff_lower_tail_of_mem_Icc hX_indep hwMax hez0 hX_meas hX_bounds
      (s := Finset.univ)
    set L_sub := Real.log
      (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η_sub)
    have hM0_gt : 1 < 2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η_sub := by
      rw [one_lt_div hη0]
      have hl1 : (1 : ℝ) ≤ (S.l : ℝ) := by exact_mod_cast S.hl
      have hNI_ge : (2 : ℝ) ≤ ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by
        have : 2 ≤ Fintype.card Ir + Fintype.card Ic :=
          Nat.add_le_add Fintype.card_pos Fintype.card_pos
        exact_mod_cast this
      nlinarith
    have hL_sub_pos : 0 < L_sub := Real.log_pos hM0_gt
    have hez_sq : ez ^ 2 =
        2 * M.wMax * (1 + S.eps) * L_sub / ((S.stageLen r : ℝ) * lam) := by
      dsimp only [ez, L_sub]
      rw [epsZ_def, ite_eq_left_of_eq_true _ _ (eq_true hlam0)]
      exact Real.sq_sqrt (by positivity)
    have hactive_ge : (S.stageLen r : ℝ) / 2 ≤ (n : ℝ) := by
      have h1 : S.stageLen r ≤ 2 * n := by
        have ht : S.tBase ≤ S.stageLen r := by
          simp only [StageSchedule.stageLen_def]
          exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
        have hd : 2 * dBar ≤ S.stageLen r := hdBar_le.trans ht
        dsimp only [n]
        omega
      have h2 : (S.stageLen r : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
      linarith
    have hlen_pos : (0 : ℝ) < (S.stageLen r : ℝ) := by exact_mod_cast S.stageLen_pos r
    have hexp_bound : -(ez ^ 2 * μ) / (2 * M.wMax) ≤ -((1 / 2 : ℝ) * L_sub) := by
      have hμ_lb : ((S.stageLen r : ℝ) / 2) * lam / (1 + S.eps) ≤ μ := by
        calc ((S.stageLen r : ℝ) / 2) * lam / (1 + S.eps)
            ≤ (n : ℝ) * lam / (1 + S.eps) := by gcongr
          _ ≤ μ := hμ_ge
      have hmul_lb : ez ^ 2 * (((S.stageLen r : ℝ) / 2) * lam / (1 + S.eps)) / (2 * M.wMax) ≤
          ez ^ 2 * μ / (2 * M.wMax) := by
        gcongr
      have heval : ez ^ 2 * (((S.stageLen r : ℝ) / 2) * lam / (1 + S.eps)) / (2 * M.wMax) =
          (1 / 2 : ℝ) * L_sub := by
        rw [hez_sq]
        field_simp [hwMax.ne', h1eps.ne', hlen_pos.ne', hlam0.ne']
      rw [neg_div]
      linarith
    have harg_pos :
        0 < η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ)) := by
      positivity
    have hlog_inv : -L_sub = Real.log
        (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) := by
      dsimp only [L_sub]
      rw [← Real.log_inv, inv_div]
    calc P.real (badRew i)
        ≤ P.real {ω | ∑ τ : Fin n, X τ ω ≤ (1 - ez) * μ} := measureReal_mono hbad_sub
      _ ≤ Real.exp (-(ez ^ 2 * μ) / (2 * M.wMax)) := hchernoff
      _ ≤ Real.exp (-((1 / 2 : ℝ) * L_sub)) := Real.exp_le_exp.mpr hexp_bound
      _ = (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
            ((1 / 2 : ℝ)) := by
          rw [Real.rpow_def_of_pos harg_pos]
          congr 1
          linarith [hlog_inv]
  calc P.real (⋃ i ∈ (Finset.univ : Finset Ir), badRew i)
      ≤ ∑ i : Ir, P.real (badRew i) := finset_measureReal_biUnion_le _ _
    _ ≤ ∑ _i : Ir,
          (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
            ((1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hbad_le i
    _ = (Fintype.card Ir : ℝ) *
          (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
            ((1 / 2 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Lemma A.2 (`\label{olem:A.2}`, lines 743–774): in active stage `r < S.l`, the offline static
policy `S` satisfies all resource capacity constraints with failure probability at most
`(t^{(r)} / (2 T)) \epsilon`, and achieves total stage-`r` reward at least
`(t^{(r)} - \bar{d}) \lambda (1 - \epsilon^{(r)}_z) / (1 + \epsilon)` for every reward type
`i \in \mathcal{I}_r` with failure probability at most
`|\mathcal{I}_r| (\eta_{\mathrm{sub}} / (2 |\mathcal{I}| l))^{1/2}`. -/
theorem stage_static_feasibility_and_reward [Nonempty Ir] [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ γ η_sub : ℝ} {dBar : ℕ}
    {xStar : J → K → ℝ} {lamStar lam : ℝ}
    (hx_feas : IsLPSSFeasible M xStar lamStar)
    (htail : HasTailBound M δ dBar) (hdBar_le : 2 * dBar ≤ S.tBase)
    (hγ0 : 0 ≤ γ) (hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax)
    (hγ_scale : 5 * (1 + S.eps) *
        Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 + 5 * (1 + S.eps) * δ / S.eps ≤ γ)
    (hη0 : 0 < η_sub) (hη1 : η_sub < 1)
    (hlam0 : 0 < lam) (hlam_le : lam ≤ lamStar)
    {r : ℕ} (hr : r < S.l)
    (hez_le : epsZ M S η_sub r lam ≤ 1 / 2) :
    P.real {ω | ∃ (t₀ : Fin (S.stageLen r)) (i : Ic),
      M.c i < ∑ τ ∈ Finset.univ.filter (· ≤ S.stageTime hr t₀), ∑ k : K,
        (if (S.stageTime hr t₀).val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
          inst.usage τ i (inst.arrival τ ω) k ω *
          (staticPolicy inst pIndep S dBar xStar).X τ ω k} ≤
      ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps ∧
    P.real {ω | ∃ i : Ir,
      (∑ τ : Fin (S.stageLen r),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) i τ ω) <
      ((S.stageLen r - dBar : ℕ) : ℝ) * lam * (1 - epsZ M S η_sub r lam) / (1 + S.eps)} ≤
      (Fintype.card Ir : ℝ) *
        (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
          ((1 / 2 : ℝ)) :=
  ⟨stage_static_res_violation_le inst pIndep S hx_feas htail hγ0 hγ_cap hγ_scale hr,
   stage_static_rew_shortfall_le inst pIndep S hx_feas hdBar_le hη0 hη1 hlam0 hlam_le hr hez_le⟩

end StaticStageAnalysis

end Papers.arxiv_2308_00281
