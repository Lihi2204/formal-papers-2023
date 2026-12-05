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

public import Papers.arxiv_2308_00281.AdaptiveDrift

/-!
# Single-Step Monotonicity of the Adaptive Hybrid Potential (Lemma 3.5)

Formalizes the inductive potential monotonicity step of Lemma 3.5 (`\label{olem:3.5}`, lines
821–834) of Zhang and Cheung (`arXiv:2308.00281`): at each step `s` of stage `r`, greedy
minimization (`chooseMinAction_le`) over the adaptive action score ensures that the restricted
stage-`r` causal hybrid MGF potential `causalRestrictedHybridPotential` does not increase, and
marginalizing unobserved durations at the stage end yields `restrictedHybridPotential_end_le_zero`.

## Main declarations

- `adaptiveStepMeanDrift_greedy_le`: pointwise greedy dominance of the adaptive algorithm action
  over any alternative action at active steps `s + dBar < S.stageLen r`.
- `adaptiveStepMeanDrift_static_integral_nonpos`: non-positivity of the expected linearized drift
  of the offline static policy `S` on any stage-initial `goodSet`.
- `causalRestrictedHybridPotential_step_le`, `causalRestrictedHybridPotential_end_le_zero`:
  single-step and inductive monotonicity for `causalRestrictedHybridPotential`.
- `restrictedHybridPotential_end_eq_causal`, `restrictedHybridPotential_end_le_zero`: equivalence
  at `s = S.stageLen r` and inductive bound
  `restrictedHybridPotential ... (S.stageLen r) ≤ restrictedHybridPotential ... 0`.

## Source correspondence

- `ieee_revision.tex`:
  - Appendix C (`\label{olem:3.5}`, lines 821–834): `adaptiveStepMeanDrift_greedy_le`,
    `adaptiveStepMeanDrift_static_integral_nonpos`, `causalRestrictedHybridPotential_step_le`,
    `restrictedHybridPotential_end_eq_causal`, `restrictedHybridPotential_end_le_zero`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section AdaptivePotentialStep

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

private lemma measurable_add_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω + g ω) := let := mΩ; hf.add hg

private lemma measurable_sub_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω - g ω) := let := mΩ; hf.sub hg

private lemma measurable_mul_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω * g ω) := let := mΩ; hf.mul hg

private lemma measurable_rpow_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω ^ g ω) := let := mΩ; hf.pow hg

private lemma measurable_finset_sum_of {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[mΩ] (f i)) :
    Measurable[mΩ] (fun ω ↦ ∑ i ∈ s, f i ω) := let := mΩ; Finset.measurable_sum s hf

private lemma measurable_finset_prod_of {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[mΩ] (f i)) :
    Measurable[mΩ] (fun ω ↦ ∏ i ∈ s, f i ω) := let := mΩ; Finset.measurable_prod s hf

private lemma measurable_ite_of {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Ω → Prop} [DecidablePred P] {f g : Ω → ℝ} (hs : MeasurableSet[mΩ] {ω | P ω})
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ if P ω then f ω else g ω) := let := mΩ; Measurable.ite hs hf hg

private lemma measurable_const_of {Ω : Type*} (mΩ : MeasurableSpace Ω) (c : ℝ) :
    Measurable[mΩ] (fun _ : Ω ↦ c) := let := mΩ; measurable_const

private lemma measurable_indicator_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {s : Set Ω}
    (hs : MeasurableSet[mΩ] s) {f : Ω → ℝ} (hf : Measurable[mΩ] f) :
    Measurable[mΩ] (s.indicator f) := let := mΩ; hf.indicator hs

private lemma measurable_div_const_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[mΩ] f) (c : ℝ) : Measurable[mΩ] (fun ω ↦ f ω / c) :=
  let := mΩ; hf.div_const c

private lemma rpow_finset_sum {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 < a) (f : ι → ℝ) :
    a ^ (∑ x ∈ s, f x) = ∏ x ∈ s, a ^ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, Real.rpow_add ha, ih]

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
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

private lemma staticDist_sum_usage_le [DecidableEq K]
    (M : ReusableResourceModel Ir Ic J K) (eps : ℝ) (heps : 0 < eps)
    {xStar : J → K → ℝ} {lamStar : ℝ} (hx_feas : IsLPSSFeasible M xStar lamStar) (i : Ic) :
    ∑ j : J, ∑ k : K, M.p j * M.a i j k * staticDist M xStar eps j k ≤
      M.c i / (M.d i * (1 + eps)) := by
  have h1eps : 0 < 1 + eps := by linarith only [heps]
  have hterm : ∀ j k, M.p j * M.a i j k * staticDist M xStar eps j k =
      (M.p j * M.a i j k * xStar j k) / (1 + eps) := by
    intro j k
    rw [staticDist_def]
    split_ifs with hk
    · subst hk; simp [M.ha_kNull i j]
    · ring
  simp_rw [hterm, ← Finset.sum_div]
  rw [div_le_div_iff₀ h1eps (mul_pos (M.hd_pos i) h1eps)]
  have hfeas : (∑ j : J, ∑ k : K, M.p j * M.a i j k * xStar j k) * M.d i ≤ M.c i := by
    have hsum : (∑ j : J, ∑ k : K, M.p j * M.a i j k * xStar j k) * M.d i =
        ∑ j : J, ∑ k : K, M.p j * M.a i j k * M.d i * xStar j k := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    exact hx_feas.usage_le i
  nlinarith only [hfeas, heps, M.hd_pos i]

private lemma staticDist_sum_reward_ge [DecidableEq K]
    (M : ReusableResourceModel Ir Ic J K) (eps : ℝ) (heps : 0 < eps)
    {xStar : J → K → ℝ} {lamStar : ℝ} (hx_feas : IsLPSSFeasible M xStar lamStar) (i : Ir) :
    lamStar / (1 + eps) ≤
      ∑ j : J, ∑ k : K, M.p j * M.w i j k * staticDist M xStar eps j k := by
  have h1eps : 0 < 1 + eps := by linarith only [heps]
  have hterm : ∀ j k, M.p j * M.w i j k * staticDist M xStar eps j k =
      (M.p j * M.w i j k * xStar j k) / (1 + eps) := by
    intro j k
    rw [staticDist_def]
    split_ifs with hk
    · subst hk; simp [M.hw_kNull i j]
    · ring
  simp_rw [hterm, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hx_feas.reward_le i) h1eps.le

/-- Pointwise greedy dominance at active step `s` (`s + dBar < S.stageLen r`): Algorithm 1's
action `adaptiveStageActions ... ⟨s, hs⟩` minimizes `adaptiveStepMeanDrift` over `K`. -/
lemma adaptiveStepMeanDrift_greedy_le [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    {s : ℕ} (hs : s < S.stageLen r) (hbuf : s + dBar < S.stageLen r)
    (kAlt : K) (ω : Ω) :
    let actA := adaptiveStageActions inst S δ γ η dBar hr ω
    let lam := stageLambda M S η r (stageEmpiricalProb inst S hr ω)
    let histProd : Ic → ℕ → ℝ := fun i t₀ ↦ stageHistProd inst S γ hr actA s i t₀ ω
    let cumZ : Ir → ℝ := fun i ↦
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s),
        stageZ inst S hr actA i τ ω
    adaptiveStepMeanDrift inst S δ γ η dBar r s (S.stageTime hr ⟨s, hs⟩)
        lam histProd cumZ (actA ⟨s, hs⟩) ω ≤
      adaptiveStepMeanDrift inst S δ γ η dBar r s (S.stageTime hr ⟨s, hs⟩)
        lam histProd cumZ kAlt ω := by
  intro actA lam histProd cumZ
  have hact_eq : actA ⟨s, hs⟩ =
      chooseMinAction M (actionScore M S δ γ η dBar r lam s histProd cumZ
        (inst.arrival (S.stageTime hr ⟨s, hs⟩) ω)) := by
    dsimp only [actA]
    rw [adaptiveStageActions_unfold]
    simp only [hbuf, ↓reduceIte]
    rfl
  have hscore_le :
      actionScore M S δ γ η dBar r lam s histProd cumZ
        (inst.arrival (S.stageTime hr ⟨s, hs⟩) ω) (actA ⟨s, hs⟩) ≤
      actionScore M S δ γ η dBar r lam s histProd cumZ
        (inst.arrival (S.stageTime hr ⟨s, hs⟩) ω) kAlt := by
    rw [hact_eq]
    exact chooseMinAction_le M _ kAlt
  have hdiff : ∀ k : K,
      adaptiveStepMeanDrift inst S δ γ η dBar r s (S.stageTime hr ⟨s, hs⟩)
          lam histProd cumZ k ω =
        actionScore M S δ γ η dBar r lam s histProd cumZ
            (inst.arrival (S.stageTime hr ⟨s, hs⟩) ω) k -
          ((∑ t₀ ∈ Finset.Ico s (S.stageLen r), ∑ i : Ic,
              (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀ - s + 1) *
              phiWeight M S δ γ i s t₀ (histProd i t₀)) +
           ∑ i : Ir,
              (lam / (1 + S.eps)) *
              psiWeight M S dBar r (epsZEff M S η r lam) lam s (cumZ i)) := by
    intro k
    rw [adaptiveStepMeanDrift_def, actionScore_def]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hdiff (actA ⟨s, hs⟩), hdiff kAlt]
  exact sub_le_sub_right hscore_le _

/-- Expected linearized drift of the offline static policy `S` on a stage-initial `goodSet` is
non-positive (`\label{olem:3.5}`, lines 828–831). -/
lemma adaptiveStepMeanDrift_static_integral_nonpos
    [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ γ η : ℝ} (hγ0 : 0 ≤ γ) (dBar : ℕ)
    {xStar : J → K → ℝ} {lamStar : ℝ} (hx_feas : IsLPSSFeasible M xStar lamStar)
    {r : ℕ} (hr : r < S.l) {s : ℕ} (hs : s < S.stageLen r)
    {goodSet : Set Ω}
    (hgood_past : MeasurableSet[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T (S.stageTime hr ⟨s, hs⟩))] goodSet)
    {lamFn : Ω → ℝ}
    (hlam_past : Measurable[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T (S.stageTime hr ⟨s, hs⟩))] lamFn)
    {histProd : Ω → Ic → ℕ → ℝ}
    (hhist_past : ∀ i t₀, Measurable[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T (S.stageTime hr ⟨s, hs⟩))] (fun ω ↦ histProd ω i t₀))
    (hhist_bd : ∀ ω ∈ goodSet, ∀ (t₀ : Fin (S.stageLen r)) (i : Ic),
      0 ≤ histProd ω i t₀.val ∧ histProd ω i t₀.val ≤ (1 + S.eps) ^ (S.stageLen r))
    {cumZ : Ω → Ir → ℝ}
    (hcumZ_past : ∀ i, Measurable[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T (S.stageTime hr ⟨s, hs⟩))] (fun ω ↦ cumZ ω i))
    (hcumZ_nn : ∀ ω ∈ goodSet, ∀ i : Ir, 0 ≤ cumZ ω i)
    (hgood_lam : ∀ ω ∈ goodSet, 0 ≤ lamFn ω ∧ lamFn ω ≤ lamStar ∧ lamFn ω ≤ M.wMax) :
    let t := S.stageTime hr ⟨s, hs⟩
    let actS := fun ω ↦ staticAction M (staticDist M xStar S.eps (inst.arrival t ω))
      (pIndep.coin t ω)
    Integrable (goodSet.indicator (fun ω ↦
      adaptiveStepMeanDrift inst S δ γ η dBar r s t
        (lamFn ω) (histProd ω) (cumZ ω) (actS ω) ω)) P ∧
    ∫ ω, goodSet.indicator (fun ω ↦
      adaptiveStepMeanDrift inst S δ γ η dBar r s t
        (lamFn ω) (histProd ω) (cumZ ω) (actS ω) ω) ω ∂P ≤ 0 := by
  classical
  let _ : IsProbabilityMeasure P := inst.hP
  let t := S.stageTime hr ⟨s, hs⟩
  let actS : Ω → K := fun ω ↦
    staticAction M (staticDist M xStar S.eps (inst.arrival t ω)) (pIndep.coin t ω)
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  have hgood_amb : MeasurableSet goodSet :=
    blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _ _ hgood_past
  let C_phi : ℕ → Ic → ℝ := fun t₀ i ↦
    (S.eps * γ / (M.c i * (1 + S.eps) ^ (γ - δ))) *
      (1 + S.eps) ^ (S.stageLen r) *
      ∏ τ ∈ Finset.Ico (s + 1) (t₀ + 1),
        (1 + S.eps * (γ * M.tailProb i (t₀ - τ + 1) / (M.d i * (1 + S.eps))))
  let C_psi : ℝ :=
    (1 / 2) / (M.wMax * (1 / 2 : ℝ) ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps)))
  have hCpsi_nn : 0 ≤ C_psi := div_nonneg (by norm_num)
    (mul_nonneg M.hwMax.le (Real.rpow_nonneg (by norm_num) _))
  have hCphi_nn : ∀ t₀ i, 0 ≤ C_phi t₀ i := fun t₀ i ↦ by
    dsimp only [C_phi]
    refine mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg S.eps_pos.le hγ0)
      (mul_nonneg (M.hc_pos i).le (Real.rpow_nonneg h1eps.le _))) (pow_nonneg h1eps.le _))
      (Finset.prod_nonneg fun τ _ ↦ ?_)
    have : 0 ≤ S.eps * (γ * M.tailProb i (t₀ - τ + 1) / (M.d i * (1 + S.eps))) :=
      mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
        (mul_nonneg (M.hd_pos i).le h1eps.le))
    linarith only [this]
  let stepAtoms : Set (Fin M.T × AtomKind) := {(t, AtomKind.arrival), (t, AtomKind.coin)}
  have hdisj_step : Disjoint (strictPastBlockSet M.T t) stepAtoms := by
    rw [Set.disjoint_left]
    rintro idx h1 (rfl | rfl) <;> simp at h1
  let indJK : J → K → Ω → ℝ := fun j k ω ↦
    (if inst.arrival t ω = j then (1 : ℝ) else 0) *
      (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k then (1 : ℝ) else 0)
  have hindJK_meas : ∀ j k, Measurable[blockSigma (atomBlock inst pIndep.coin)
      stepAtoms] (indJK j k) := fun j k ↦ by
    refine measurable_mul_of ?_ ?_
    · exact measurable_ite_of ((measurable_arrival_blockSigma inst pIndep.coin
        (Set.mem_insert _ _)) (measurableSet_singleton j))
        (measurable_const_of _ 1) (measurable_const_of _ 0)
    · exact (measurable_staticAction_eq_ind M (staticDist M xStar S.eps j) k).comp
        (measurable_coin_blockSigma inst pIndep.coin
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hindJK_Icc : ∀ j k ω, indJK j k ω ∈ Set.Icc (0 : ℝ) 1 := fun j k ω ↦ by
    dsimp only [indJK]; split_ifs <;> constructor <;> norm_num
  have hindJK_int_eq : ∀ j k, ∫ ω, indJK j k ω ∂P = M.p j * staticDist M xStar S.eps j k :=
    fun j k ↦ integral_arrival_staticAction_eq inst pIndep
      (staticDist_isProbDist M hx_feas.nonneg hx_feas.sum_le_one S.eps_pos j) t j k
  have htermY : ∀ (t₀ : Fin (S.stageLen r)) (i : Ic),
      Integrable (goodSet.indicator (fun ω ↦
        (M.a i (inst.arrival t ω) (actS ω) * M.tailProb i (t₀.val - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val))) P ∧
      ∫ ω, goodSet.indicator (fun ω ↦
        (M.a i (inst.arrival t ω) (actS ω) * M.tailProb i (t₀.val - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) ω ∂P ≤ 0 := by
    intro t₀ i
    let WY : Ω → ℝ := goodSet.indicator (fun ω ↦
      phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val))
    have hWY_meas : Measurable[blockSigma (atomBlock inst pIndep.coin)
        (strictPastBlockSet M.T t)] WY :=
      measurable_indicator_of hgood_past (measurable_phiWeight_of M S δ γ i s t₀.val
        (hhist_past i t₀.val))
    have hWY_bd : ∀ ω, WY ω ∈ Set.Icc 0 (C_phi t₀.val i) := fun ω ↦ by
      dsimp only [WY]
      by_cases hω : ω ∈ goodSet
      · rw [Set.indicator_of_mem hω]
        exact phiWeight_bound M S δ γ hγ0 i r s t₀.val (hhist_bd ω hω t₀ i)
      · rw [Set.indicator_of_notMem hω]; exact ⟨le_rfl, hCphi_nn t₀.val i⟩
    have hWY_int : Integrable WY P :=
      Integrable.of_mem_Icc 0 (C_phi t₀.val i)
        (hWY_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).aemeasurable
        (Filter.Eventually.of_forall hWY_bd)
    have hWY_ind_int : ∀ j k, Integrable (fun ω ↦ WY ω * indJK j k ω) P := fun j k ↦
      Integrable.of_mem_Icc 0 (C_phi t₀.val i)
        ((hWY_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).mul
          ((hindJK_meas j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
            le_rfl)).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦
          ⟨mul_nonneg (hWY_bd ω).1 (hindJK_Icc j k ω).1,
            by nlinarith only [(hWY_bd ω).1, (hWY_bd ω).2,
              (hindJK_Icc j k ω).1, (hindJK_Icc j k ω).2]⟩)
    have hsplit : goodSet.indicator (fun ω ↦
        (M.a i (inst.arrival t ω) (actS ω) * M.tailProb i (t₀.val - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) =
        fun ω ↦ (∑ j : J, ∑ k : K,
          (M.a i j k * M.tailProb i (t₀.val - s + 1)) * (WY ω * indJK j k ω)) -
          ((M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) * WY ω := by
      ext ω
      by_cases hω : ω ∈ goodSet
      · rw [Set.indicator_of_mem hω, sub_mul]
        have hWY_val : WY ω = phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val) :=
          Set.indicator_of_mem hω _
        have hj_eq : ∑ j : J, ∑ k : K,
            (M.a i j k * M.tailProb i (t₀.val - s + 1)) * (WY ω * indJK j k ω) =
            M.a i (inst.arrival t ω) (actS ω) * M.tailProb i (t₀.val - s + 1) * WY ω := by
          rw [Finset.sum_eq_single (inst.arrival t ω)]
          · rw [Finset.sum_eq_single (actS ω)]
            · simp only [indJK, actS, ↓reduceIte, mul_one]
            · intro k _ hk; simp [indJK, actS, Ne.symm hk]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [indJK, Ne.symm hj]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hj_eq, hWY_val]
      · rw [Set.indicator_of_notMem hω]
        have hWY0 : WY ω = 0 := Set.indicator_of_notMem hω _
        simp [hWY0]
    have hsum_int : Integrable (fun ω ↦ ∑ j : J, ∑ k : K,
        (M.a i j k * M.tailProb i (t₀.val - s + 1)) * (WY ω * indJK j k ω)) P :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (hWY_ind_int j k).const_mul _
    have hsub_int : Integrable (fun ω ↦
        ((M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) * WY ω) P :=
      hWY_int.const_mul _
    refine ⟨by rw [hsplit]; exact hsum_int.sub hsub_int, ?_⟩
    rw [hsplit]
    change ∫ ω, (∑ j : J, ∑ k : K,
        (M.a i j k * M.tailProb i (t₀.val - s + 1)) * (WY ω * indJK j k ω)) -
        ((M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) * WY ω ∂P ≤ 0
    rw [integral_sub hsum_int hsub_int,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (hWY_ind_int j k).const_mul _,
      integral_const_mul]
    have hterm_eq : ∀ j : J, ∫ ω, (∑ k : K,
        (M.a i j k * M.tailProb i (t₀.val - s + 1)) * (WY ω * indJK j k ω)) ∂P =
        ∑ k : K, (M.a i j k * M.tailProb i (t₀.val - s + 1)) *
          ((∫ ω, WY ω ∂P) * (M.p j * staticDist M xStar S.eps j k)) := by
      intro j
      rw [integral_finsetSum _ fun k _ ↦ (hWY_ind_int j k).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]
      have hind := (indepFun_of_disjoint_blocks inst pIndep
        hdisj_step hWY_meas (hindJK_meas j k)).integral_mul_eq_mul_integral
        (hWY_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
          le_rfl).aestronglyMeasurable
        ((hindJK_meas j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
          le_rfl).aestronglyMeasurable
      change _ * ∫ ω, (WY * indJK j k) ω ∂P = _
      rw [hind, hindJK_int_eq j k]
    simp_rw [hterm_eq]
    have hfactor : (∑ j : J, ∑ k : K, (M.a i j k * M.tailProb i (t₀.val - s + 1)) *
          ((∫ ω, WY ω ∂P) * (M.p j * staticDist M xStar S.eps j k))) -
        ((M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) * ∫ ω, WY ω ∂P =
        (∫ ω, WY ω ∂P) * M.tailProb i (t₀.val - s + 1) *
          ((∑ j : J, ∑ k : K, M.p j * M.a i j k * staticDist M xStar S.eps j k) -
            M.c i / (M.d i * (1 + S.eps))) := by
      have h1 : ∑ x : J, ∑ x_1 : K,
            (M.a i x x_1 * M.tailProb i (t₀.val - s + 1)) *
              ((∫ ω, WY ω ∂P) * (M.p x * staticDist M xStar S.eps x x_1)) =
          (∫ ω, WY ω ∂P) * M.tailProb i (t₀.val - s + 1) *
            ∑ j : J, ∑ k : K, M.p j * M.a i j k * staticDist M xStar S.eps j k := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1]
      ring
    rw [hfactor]
    have hWY_int_nn : 0 ≤ ∫ ω, WY ω ∂P := integral_nonneg fun ω ↦ (hWY_bd ω).1
    have hdiff_np : (∑ j : J, ∑ k : K, M.p j * M.a i j k * staticDist M xStar S.eps j k) -
        M.c i / (M.d i * (1 + S.eps)) ≤ 0 :=
      sub_nonpos.mpr (staticDist_sum_usage_le M S.eps S.eps_pos hx_feas i)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hWY_int_nn (M.htail_nonneg i _)) hdiff_np
  have htermZ : ∀ i : Ir,
      Integrable (goodSet.indicator (fun ω ↦
        (M.w i (inst.arrival t ω) (actS ω) - lamFn ω / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))) P ∧
      ∫ ω, goodSet.indicator (fun ω ↦
        (M.w i (inst.arrival t ω) (actS ω) - lamFn ω / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)) ω ∂P ≤ 0 := by
    intro i
    let WZ : Ω → ℝ := goodSet.indicator (fun ω ↦
      psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))
    have hWZ_meas : Measurable[blockSigma (atomBlock inst pIndep.coin)
        (strictPastBlockSet M.T t)] WZ :=
      measurable_indicator_of hgood_past
        (measurable_psiWeight_of M S η dBar r s hlam_past (hcumZ_past i))
    have hWZ_bd : ∀ ω, WZ ω ∈ Set.Icc (-C_psi) 0 := fun ω ↦ by
      dsimp only [WZ]
      by_cases hω : ω ∈ goodSet
      · rw [Set.indicator_of_mem hω]
        obtain ⟨hlam0, _, hlam_le⟩ := hgood_lam ω hω
        have hnp := psiWeight_nonpos M S dBar r (epsZEff_nonneg M S η r (lamFn ω))
          (epsZEff_le_half M S η r (lamFn ω)) hlam0 hlam_le s (cumZ ω i)
        have habs := abs_le.mp (psiWeight_abs_le M S dBar r (epsZEff_nonneg M S η r (lamFn ω))
          (epsZEff_le_half M S η r (lamFn ω)) hlam0 hlam_le s (hcumZ_nn ω hω i))
        exact ⟨habs.1, hnp⟩
      · rw [Set.indicator_of_notMem hω]; exact ⟨by linarith only [hCpsi_nn], le_rfl⟩
    have hWZ_int : Integrable WZ P :=
      Integrable.of_mem_Icc (-C_psi) 0
        (hWZ_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).aemeasurable
        (Filter.Eventually.of_forall hWZ_bd)
    have hWZ_ind_int : ∀ j k, Integrable (fun ω ↦ WZ ω * indJK j k ω) P := fun j k ↦
      Integrable.of_mem_Icc (-C_psi) 0
        ((hWZ_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).mul
          ((hindJK_meas j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
            le_rfl)).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦
          ⟨by nlinarith only [(hWZ_bd ω).1, (hWZ_bd ω).2,
              (hindJK_Icc j k ω).1, (hindJK_Icc j k ω).2],
            mul_nonpos_of_nonpos_of_nonneg (hWZ_bd ω).2 (hindJK_Icc j k ω).1⟩)
    let lamWZ : Ω → ℝ := fun ω ↦ (lamFn ω / (1 + S.eps)) * WZ ω
    have hlamWZ_int : Integrable lamWZ P := by
      refine Integrable.of_mem_Icc (-((M.wMax / (1 + S.eps)) * C_psi)) 0 ?_
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact (((measurable_div_const_of hlam_past (1 + S.eps)).mul hWZ_meas).mono
          (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).aemeasurable
      · dsimp only [lamWZ]
        by_cases hω : ω ∈ goodSet
        · obtain ⟨hlam0, _, hlam_le⟩ := hgood_lam ω hω
          have hq0 : 0 ≤ lamFn ω / (1 + S.eps) := div_nonneg hlam0 h1eps.le
          have hq_le : lamFn ω / (1 + S.eps) ≤ M.wMax / (1 + S.eps) :=
            div_le_div_of_nonneg_right hlam_le h1eps.le
          exact ⟨by nlinarith only [hq0, hq_le, (hWZ_bd ω).1, (hWZ_bd ω).2],
            mul_nonpos_of_nonneg_of_nonpos hq0 (hWZ_bd ω).2⟩
        · have hWZ0 : WZ ω = 0 := Set.indicator_of_notMem hω _
          rw [hWZ0, mul_zero]
          exact ⟨by linarith only [mul_nonneg (div_nonneg M.hwMax.le h1eps.le) hCpsi_nn], le_rfl⟩
    have hsplit : goodSet.indicator (fun ω ↦
        (M.w i (inst.arrival t ω) (actS ω) - lamFn ω / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)) =
        fun ω ↦ (∑ j : J, ∑ k : K, M.w i j k * (WZ ω * indJK j k ω)) - lamWZ ω := by
      ext ω
      by_cases hω : ω ∈ goodSet
      · rw [Set.indicator_of_mem hω, sub_mul]
        have hWZ_val : WZ ω =
            psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i) :=
          Set.indicator_of_mem hω _
        have hj_eq : ∑ j : J, ∑ k : K, M.w i j k * (WZ ω * indJK j k ω) =
            M.w i (inst.arrival t ω) (actS ω) * WZ ω := by
          rw [Finset.sum_eq_single (inst.arrival t ω)]
          · rw [Finset.sum_eq_single (actS ω)]
            · simp only [indJK, actS, ↓reduceIte, mul_one]
            · intro k _ hk; simp [indJK, actS, Ne.symm hk]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [indJK, Ne.symm hj]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hj_eq]; dsimp only [lamWZ]; rw [hWZ_val]
      · rw [Set.indicator_of_notMem hω]
        have hWZ0 : WZ ω = 0 := Set.indicator_of_notMem hω _
        simp [lamWZ, hWZ0]
    have hsum_int : Integrable (fun ω ↦ ∑ j : J, ∑ k : K, M.w i j k * (WZ ω * indJK j k ω)) P :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (hWZ_ind_int j k).const_mul _
    refine ⟨by rw [hsplit]; exact hsum_int.sub hlamWZ_int, ?_⟩
    rw [hsplit]
    change ∫ ω, (∑ j : J, ∑ k : K, M.w i j k * (WZ ω * indJK j k ω)) - lamWZ ω ∂P ≤ 0
    rw [integral_sub hsum_int hlamWZ_int,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (hWZ_ind_int j k).const_mul _]
    have hterm_eq : ∀ j : J, ∫ ω, (∑ k : K, M.w i j k * (WZ ω * indJK j k ω)) ∂P =
        ∑ k : K, M.w i j k * ((∫ ω, WZ ω ∂P) * (M.p j * staticDist M xStar S.eps j k)) := by
      intro j
      rw [integral_finsetSum _ fun k _ ↦ (hWZ_ind_int j k).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]
      have hind := (indepFun_of_disjoint_blocks inst pIndep
        hdisj_step hWZ_meas (hindJK_meas j k)).integral_mul_eq_mul_integral
        (hWZ_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
          le_rfl).aestronglyMeasurable
        ((hindJK_meas j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
          le_rfl).aestronglyMeasurable
      change _ * ∫ ω, (WZ * indJK j k) ω ∂P = _
      rw [hind, hindJK_int_eq j k]
    simp_rw [hterm_eq]
    have hsum_factor : ∑ j : J, ∑ k : K,
          M.w i j k * ((∫ ω, WZ ω ∂P) * (M.p j * staticDist M xStar S.eps j k)) =
        (∫ ω, WZ ω ∂P) * (∑ j : J, ∑ k : K, M.p j * M.w i j k * staticDist M xStar S.eps j k) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_factor]
    have hWZ_int_np : ∫ ω, WZ ω ∂P ≤ 0 := integral_nonpos fun ω ↦ (hWZ_bd ω).2
    have hrew_step : (∫ ω, WZ ω ∂P) *
          (∑ j : J, ∑ k : K, M.p j * M.w i j k * staticDist M xStar S.eps j k) ≤
        ∫ ω, (lamStar / (1 + S.eps)) * WZ ω ∂P := by
      rw [integral_const_mul, mul_comm (lamStar / (1 + S.eps))]
      exact mul_le_mul_of_nonpos_left
        (staticDist_sum_reward_ge M S.eps S.eps_pos hx_feas i) hWZ_int_np
    have hdiff_le : ∫ ω, (lamStar / (1 + S.eps)) * WZ ω ∂P - ∫ ω, lamWZ ω ∂P ≤ 0 := by
      rw [← integral_sub (hWZ_int.const_mul _) hlamWZ_int]
      refine integral_nonpos fun ω ↦ ?_
      dsimp only [lamWZ]
      by_cases hω : ω ∈ goodSet
      · have hle := (hgood_lam ω hω).2.1
        have hfac : 0 ≤ (lamStar - lamFn ω) / (1 + S.eps) :=
          div_nonneg (sub_nonneg.mpr hle) h1eps.le
        have halg : (lamStar / (1 + S.eps)) * WZ ω - (lamFn ω / (1 + S.eps)) * WZ ω =
            ((lamStar - lamFn ω) / (1 + S.eps)) * WZ ω := by ring
        rw [halg]
        exact mul_nonpos_of_nonneg_of_nonpos hfac (hWZ_bd ω).2
      · have hWZ0 : WZ ω = 0 := Set.indicator_of_notMem hω _
        simp [hWZ0]
    linarith only [hrew_step, hdiff_le]
  let fY : Fin (S.stageLen r) → Ic → Ω → ℝ := fun t₀ i ↦
    if s ≤ t₀.val then goodSet.indicator (fun ω ↦
      (M.a i (inst.arrival t ω) (actS ω) * M.tailProb i (t₀.val - s + 1) -
        (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
      phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val))
    else 0
  let fZ : Ir → Ω → ℝ := fun i ↦ goodSet.indicator (fun ω ↦
    (M.w i (inst.arrival t ω) (actS ω) - lamFn ω / (1 + S.eps)) *
    psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))
  have hdrift_eq : goodSet.indicator (fun ω ↦
        adaptiveStepMeanDrift inst S δ γ η dBar r s t
          (lamFn ω) (histProd ω) (cumZ ω) (actS ω) ω) =
      (fun ω ↦ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, fY t₀ i ω) +
      (fun ω ↦ ∑ i : Ir, fZ i ω) := by
    ext ω
    by_cases hω : ω ∈ goodSet
    · rw [Set.indicator_of_mem hω, Pi.add_apply, adaptiveStepMeanDrift_def]
      refine congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) ?_ ?_
      · rw [← Finset.sum_bij (fun (t₀ : Fin (S.stageLen r)) _ ↦ t₀.val)
            (fun t₀ ht₀ ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht₀).2, t₀.2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun u hu ↦ ⟨⟨u, (Finset.mem_Ico.mp hu).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hu).1⟩, rfl⟩)
            (fun _ _ ↦ rfl),
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
        by_cases hst : s ≤ t₀.val
        · simp only [hst, ↓reduceIte, fY, Set.indicator_of_mem hω]
        · simp [hst, fY]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [fZ, Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, Pi.add_apply]
      have h1 : ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, fY t₀ i ω = 0 :=
        Finset.sum_eq_zero fun t₀ _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          dsimp only [fY]; split_ifs <;> simp [Set.indicator_of_notMem hω]
      have h2 : ∑ i : Ir, fZ i ω = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [fZ, Set.indicator_of_notMem hω]
      rw [h1, h2, add_zero]
  have hfY_int : ∀ t₀ i, Integrable (fY t₀ i) P := fun t₀ i ↦ by
    dsimp only [fY]; split_ifs
    · exact (htermY t₀ i).1
    · exact integrable_zero _ _ _
  have hfZ_int : ∀ i, Integrable (fZ i) P := fun i ↦ (htermZ i).1
  have hY_sum_int : Integrable (fun ω ↦ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, fY t₀ i ω) P :=
    integrable_finsetSum _ fun t₀ _ ↦ integrable_finsetSum _ fun i _ ↦ hfY_int t₀ i
  have hZ_sum_int : Integrable (fun ω ↦ ∑ i : Ir, fZ i ω) P :=
    integrable_finsetSum _ fun i _ ↦ hfZ_int i
  refine ⟨by rw [hdrift_eq]; exact hY_sum_int.add hZ_sum_int, ?_⟩
  change ∫ ω, goodSet.indicator (fun ω ↦
        adaptiveStepMeanDrift inst S δ γ η dBar r s t
          (lamFn ω) (histProd ω) (cumZ ω) (actS ω) ω) ω ∂P ≤ 0
  rw [hdrift_eq]
  simp only [Pi.add_apply]
  rw [integral_add hY_sum_int hZ_sum_int,
    integral_finsetSum _ fun t₀ _ ↦ integrable_finsetSum _ fun i _ ↦ hfY_int t₀ i,
    integral_finsetSum _ fun i _ ↦ hfZ_int i]
  have hinner_eq : ∀ t₀ : Fin (S.stageLen r),
      ∫ ω, ∑ i : Ic, fY t₀ i ω ∂P = ∑ i : Ic, ∫ ω, fY t₀ i ω ∂P :=
    fun t₀ ↦ integral_finsetSum _ fun i _ ↦ hfY_int t₀ i
  simp_rw [hinner_eq]
  have hsumY_np : ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, ∫ ω, fY t₀ i ω ∂P ≤ 0 := by
    refine Finset.sum_nonpos fun t₀ _ ↦ Finset.sum_nonpos fun i _ ↦ ?_
    dsimp only [fY]
    split_ifs
    · exact (htermY t₀ i).2
    · simp
  have hsumZ_np : ∑ i : Ir, ∫ ω, fZ i ω ∂P ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ (htermZ i).2
  exact add_nonpos hsumY_np hsumZ_np

/-- **Single-Step Causal Potential Monotonicity** (`\label{olem:3.5}`, lines 821–833):
`causalRestrictedHybridPotential ... (s + 1) ≤ causalRestrictedHybridPotential ... s` at every
step `s < S.stageLen r`. -/
theorem causalRestrictedHybridPotential_step_le [Nonempty Ic]
    [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ γ η : ℝ} (hγ0 : 0 ≤ γ)
    (hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax)
    {dBar : ℕ}
    {xStar : J → K → ℝ} {lamStar : ℝ}
    (hx_feas : IsLPSSFeasible M xStar lamStar)
    {r : ℕ} (hr : r < S.l)
    {goodSet : Set Ω}
    (hgood_meas : MeasurableSet[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T (S.stageTime hr ⟨0, S.stageLen_pos r⟩))] goodSet)
    (hgood_lam : ∀ ω ∈ goodSet,
      0 ≤ stageLambda M S η r (stageEmpiricalProb inst S hr ω) ∧
      stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ lamStar ∧
      stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ M.wMax)
    {s : ℕ} (hs : s < S.stageLen r) :
    causalRestrictedHybridPotential inst S δ γ η dBar hr goodSet
        (adaptiveStageActions inst S δ γ η dBar hr)
        (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)) (s + 1) ≤
      causalRestrictedHybridPotential inst S δ γ η dBar hr goodSet
        (adaptiveStageActions inst S δ γ η dBar hr)
        (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)) s := by
  classical
  let _ : IsProbabilityMeasure P := inst.hP
  let curS : Fin (S.stageLen r) := ⟨s, hs⟩
  let t := S.stageTime hr curS
  let actA := adaptiveStageActions inst S δ γ η dBar hr
  let lamFn : Ω → ℝ := fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)
  let pot : ℕ → Ω → ℝ := fun step ω ↦
    (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
      causalResPotentialTerm inst S δ γ hr (actA ω) step i t₀ ω) +
    (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actA ω) step (lamFn ω) i ω)
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  have h0_le_t : S.stageTime hr ⟨0, S.stageLen_pos r⟩ ≤ t := by
    simp only [Fin.le_def, StageSchedule.stageTime_val, t, curS]
    omega
  have hgood_past : MeasurableSet[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T t)] goodSet :=
    blockSigma_mono (strictPastBlockSet_mono h0_le_t) goodSet hgood_meas
  have hgood_amb : MeasurableSet goodSet :=
    blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _ _ hgood_past
  have hlam_past : Measurable[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T t)] lamFn :=
    measurable_stageLambda_strictPast inst pIndep S η hr t (by simp [t, curS])
  have hlam_amb : Measurable lamFn :=
    hlam_past.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl
  have hact_amb : ∀ (τ : Fin (S.stageLen r)) (k : K),
      Measurable (fun ω ↦ if actA ω τ = k then (1 : ℝ) else 0) := fun τ k ↦
    (measurable_adaptiveStageActions_noDur inst pIndep S δ γ η dBar hr τ.val τ.2 k).mono
      (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl
  have hpot_int : ∀ step : ℕ, Integrable (goodSet.indicator (pot step)) P := fun step ↦
    integrable_causalRestrictedHybridPotential inst S hγ0 hγ_cap dBar hr hgood_amb hact_amb
      hlam_amb (fun ω hω ↦ ⟨(hgood_lam ω hω).1, (hgood_lam ω hω).2.2⟩) step
  rw [causalRestrictedHybridPotential_def, causalRestrictedHybridPotential_def]
  change ∫ ω, goodSet.indicator (pot (s + 1)) ω ∂P ≤ ∫ ω, goodSet.indicator (pot s) ω ∂P
  by_cases hbuf : s + dBar < S.stageLen r
  · let histProd : Ω → Ic → ℕ → ℝ := fun ω i t₀ ↦
      stageHistProd inst S γ hr (actA ω) s i t₀ ω
    let cumZ : Ω → Ir → ℝ := fun ω i ↦
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s),
        stageZ inst S hr (actA ω) i τ ω
    have hact_past : ∀ (τ : Fin (S.stageLen r)), τ.val < s → ∀ k : K,
        Measurable[blockSigma (atomBlock inst pIndep.coin) (strictPastBlockSet M.T t)]
          (fun ω ↦ if actA ω τ = k then (1 : ℝ) else 0) := by
      intro τ hτ k
      have hlt : S.stageTime hr τ < t := by
        simp only [Fin.lt_def, StageSchedule.stageTime_val, t, curS]
        omega
      exact (measurable_adaptiveStageActions_noDur inst pIndep S δ γ η dBar hr τ.val τ.2 k).mono
        (blockSigma_mono ((noDurHistBlockSet_subset_noDurStrictPastBlockSet_of_lt hlt).trans
          (noDurStrictPastBlockSet_subset_strictPastBlockSet M.T t))) le_rfl
    have hhist_past : ∀ i t₀, Measurable[blockSigma (atomBlock inst pIndep.coin)
        (strictPastBlockSet M.T t)] (fun ω ↦ histProd ω i t₀) := by
      intro i t₀
      dsimp only [histProd]
      simp only [stageHistProd_def, mgfFactor_def]
      refine measurable_finset_prod_of _ fun τ hτ ↦ ?_
      have hτ_lt : τ.val < s := (Finset.mem_filter.mp hτ).2.1
      have hlt : S.stageTime hr τ < t := by
        simp only [Fin.lt_def, StageSchedule.stageTime_val, t, curS]; omega
      have harr : (S.stageTime hr τ, AtomKind.arrival) ∈ strictPastBlockSet M.T t :=
        (mem_strictPastBlockSet M.T t _).mpr hlt
      have hpay : (S.stageTime hr τ, AtomKind.payoff) ∈ strictPastBlockSet M.T t :=
        (mem_strictPastBlockSet M.T t _).mpr hlt
      have hA := measurable_stageA_blockSigma inst pIndep.coin S hr i τ harr hpay
        (hact_past τ hτ_lt)
      exact measurable_add_of (measurable_const_of _ _) (measurable_mul_of (measurable_const_of _ _)
        (measurable_sub_of (measurable_rpow_of (measurable_const_of _ _)
          (measurable_mul_of (measurable_const_of _ _) hA)) (measurable_const_of _ _)))
    have hcumZ_past : ∀ i, Measurable[blockSigma (atomBlock inst pIndep.coin)
        (strictPastBlockSet M.T t)] (fun ω ↦ cumZ ω i) := by
      intro i
      refine measurable_finset_sum_of _ fun τ hτ ↦ ?_
      have hτ_lt : τ.val < s := (Finset.mem_filter.mp hτ).2
      have hlt : S.stageTime hr τ < t := by
        simp only [Fin.lt_def, StageSchedule.stageTime_val, t, curS]; omega
      have harr : (S.stageTime hr τ, AtomKind.arrival) ∈ strictPastBlockSet M.T t :=
        (mem_strictPastBlockSet M.T t _).mpr hlt
      have hpay : (S.stageTime hr τ, AtomKind.payoff) ∈ strictPastBlockSet M.T t :=
        (mem_strictPastBlockSet M.T t _).mpr hlt
      exact measurable_stageZ_blockSigma inst pIndep.coin S hr i τ harr hpay (hact_past τ hτ_lt)
    have hhist_bd : ∀ ω ∈ goodSet, ∀ (t₀ : Fin (S.stageLen r)) (i : Ic),
        0 ≤ histProd ω i t₀.val ∧ histProd ω i t₀.val ≤ (1 + S.eps) ^ (S.stageLen r) :=
      fun ω _ t₀ i ↦ ⟨stageHistProd_nonneg inst S hγ0 hr (actA ω) s i t₀.val ω,
        stageHistProd_le inst S hγ0 hγ_cap hr (actA ω) s i t₀.val ω⟩
    have hcumZ_nn : ∀ ω ∈ goodSet, ∀ i : Ir, 0 ≤ cumZ ω i := by
      intro ω _ i
      refine Finset.sum_nonneg fun τ _ ↦ ?_
      rw [stageZ_def]; exact (inst.reward_bounds _ i _ _ ω).1
    have hact_hist : ∀ k : K, Measurable[blockSigma (atomBlock inst pIndep.coin)
        (histBlockSet M.T t)] (fun ω ↦ if actA ω curS = k then (1 : ℝ) else 0) :=
      fun k ↦ (measurable_adaptiveStageActions_noDur inst pIndep S δ γ η dBar hr s hs k).mono
        (blockSigma_mono (noDurHistBlockSet_subset_histBlockSet M.T t)) le_rfl
    obtain ⟨hint_drift_A, hint_mean_A, hint_outcome⟩ := adaptiveStepDrift_integral_eq_mean
      (δ := δ) (η := η) inst pIndep S hγ0 dBar hr hs hgood_past hlam_past hhist_past hhist_bd
      hcumZ_past hcumZ_nn (fun ω hω ↦ ⟨(hgood_lam ω hω).1, (hgood_lam ω hω).2.2⟩) hact_hist
    let actS : Ω → K := fun ω ↦
      staticAction M (staticDist M xStar S.eps (inst.arrival t ω)) (pIndep.coin t ω)
    obtain ⟨hint_mean_S, hstatic_np⟩ := adaptiveStepMeanDrift_static_integral_nonpos
      (δ := δ) (η := η) inst pIndep S hγ0 dBar hx_feas hr hs hgood_past hlam_past hhist_past
      hhist_bd hcumZ_past hcumZ_nn hgood_lam
    have hpt_step : ∀ ω ∈ goodSet, pot (s + 1) ω ≤ pot s ω +
        adaptiveStepDrift inst S δ γ η dBar r s t
          (lamFn ω) (histProd ω) (cumZ ω) (actA ω curS) ω := by
      intro ω hω
      obtain ⟨hlam0, _, hlam_le⟩ := hgood_lam ω hω
      dsimp only [pot]
      rw [adaptiveStepDrift_def]
      have hres_sum : ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
            causalResPotentialTerm inst S δ γ hr (actA ω) (s + 1) i t₀ ω ≤
          (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
            causalResPotentialTerm inst S δ γ hr (actA ω) s i t₀ ω) +
          ∑ t₀ ∈ Finset.Ico s (S.stageLen r), ∑ i : Ic,
            (inst.usage t i (inst.arrival t ω) (actA ω curS) ω * M.tailProb i (t₀ - s + 1) -
              (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀ - s + 1)) *
            phiWeight M S δ γ i s t₀ (histProd ω i t₀) := by
        have hterm_pt : ∀ (t₀ : Fin (S.stageLen r)) (i : Ic),
            causalResPotentialTerm inst S δ γ hr (actA ω) (s + 1) i t₀ ω ≤
            causalResPotentialTerm inst S δ γ hr (actA ω) s i t₀ ω +
            if s ≤ t₀.val then
              (inst.usage t i (inst.arrival t ω) (actA ω curS) ω * M.tailProb i (t₀.val - s + 1) -
                (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
              phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)
            else 0 := by
          intro t₀ i
          have h1 := pointwise_causalResPotentialTerm_step_le (δ := δ) inst S hγ0 hγ_cap hr
            (actA ω) hs i t₀ ω
          by_cases hst : s ≤ t₀.val
          · simp only [hst, ↓reduceIte] at h1 ⊢
            rwa [stageA_def] at h1
          · simpa only [hst, ↓reduceIte, add_zero] using h1
        have hsum_le := Finset.sum_le_sum fun t₀ (_ : t₀ ∈ Finset.univ) ↦
          Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_pt t₀ i
        simp_rw [Finset.sum_add_distrib] at hsum_le
        have hbij : (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
              if s ≤ t₀.val then
                (inst.usage t i (inst.arrival t ω) (actA ω curS) ω * M.tailProb i (t₀.val - s + 1) -
                  (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
                phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)
              else 0) =
            ∑ t₀ ∈ Finset.Ico s (S.stageLen r), ∑ i : Ic,
              (inst.usage t i (inst.arrival t ω) (actA ω curS) ω * M.tailProb i (t₀ - s + 1) -
                (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀ - s + 1)) *
              phiWeight M S δ γ i s t₀ (histProd ω i t₀) := by
          have hzero : ∀ t₀ : Fin (S.stageLen r), ¬ s ≤ t₀.val →
              (∑ i : Ic, if s ≤ t₀.val then
                (inst.usage t i (inst.arrival t ω) (actA ω curS) ω * M.tailProb i (t₀.val - s + 1) -
                  (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
                phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)
              else 0) = 0 := fun t₀ hnt ↦ by
            simp [hnt]
          rw [← Finset.sum_filter_of_ne (p := fun t₀ : Fin (S.stageLen r) ↦ s ≤ t₀.val)
            (fun t₀ _ hne ↦ by by_contra hnt; exact hne (hzero t₀ hnt))]
          refine Finset.sum_bij (fun (t₀ : Fin (S.stageLen r)) _ ↦ t₀.val)
            (fun t₀ ht₀ ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht₀).2, t₀.2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun u hu ↦ ⟨⟨u, (Finset.mem_Ico.mp hu).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hu).1⟩, rfl⟩)
            (fun t₀ ht₀ ↦ ?_)
          have hst : s ≤ t₀.val := (Finset.mem_filter.mp ht₀).2
          exact Finset.sum_congr rfl fun i _ ↦ by simp [hst]
        linarith only [hsum_le, hbij]
      have hrew_sum : ∑ i : Ir, rewPotentialTerm inst S η dBar hr (actA ω) (s + 1) (lamFn ω) i ω ≤
          (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actA ω) s (lamFn ω) i ω) +
          ∑ i : Ir, (inst.reward t i (inst.arrival t ω) (actA ω curS) ω - lamFn ω / (1 + S.eps)) *
            psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i) := by
        have hterm_pt : ∀ i : Ir,
            rewPotentialTerm inst S η dBar hr (actA ω) (s + 1) (lamFn ω) i ω ≤
            rewPotentialTerm inst S η dBar hr (actA ω) s (lamFn ω) i ω +
            (inst.reward t i (inst.arrival t ω) (actA ω curS) ω - lamFn ω / (1 + S.eps)) *
              psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i) := by
          intro i
          have h1 := pointwise_rewPotentialTerm_step_le inst S η hr (actA ω) hs hbuf
            hlam0 hlam_le i ω
          have hz_eq : stageZ inst S hr (actA ω) i curS ω =
              inst.reward t i (inst.arrival t ω) (actA ω curS) ω := by
            rw [stageZ_def]
          rwa [hz_eq] at h1
        have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_pt i
        rwa [Finset.sum_add_distrib] at hsum_le
      linarith only [hres_sum, hrew_sum]
    have hpt_ind : ∀ ω, goodSet.indicator (pot (s + 1)) ω ≤
        goodSet.indicator (pot s) ω + goodSet.indicator (fun ω ↦
          adaptiveStepDrift inst S δ γ η dBar r s t
            (lamFn ω) (histProd ω) (cumZ ω) (actA ω curS) ω) ω := by
      intro ω
      by_cases hω : ω ∈ goodSet
      · simp only [Set.indicator_of_mem hω]; exact hpt_step ω hω
      · simp only [Set.indicator_of_notMem hω, add_zero, le_rfl]
    have hgreedy_pt : ∀ ω,
        goodSet.indicator (fun ω ↦ adaptiveStepMeanDrift inst S δ γ η dBar r s t
          (lamFn ω) (histProd ω) (cumZ ω) (actA ω curS) ω) ω ≤
        goodSet.indicator (fun ω ↦ adaptiveStepMeanDrift inst S δ γ η dBar r s t
          (lamFn ω) (histProd ω) (cumZ ω) (actS ω) ω) ω := by
      intro ω
      by_cases hω : ω ∈ goodSet
      · simp only [Set.indicator_of_mem hω]
        exact adaptiveStepMeanDrift_greedy_le inst S δ γ η dBar hr hs hbuf (actS ω) ω
      · simp only [Set.indicator_of_notMem hω, le_rfl]
    calc ∫ ω, goodSet.indicator (pot (s + 1)) ω ∂P
        ≤ ∫ ω, (goodSet.indicator (pot s) ω + goodSet.indicator (fun ω ↦
            adaptiveStepDrift inst S δ γ η dBar r s t
              (lamFn ω) (histProd ω) (cumZ ω) (actA ω curS) ω) ω) ∂P :=
          integral_mono (hpot_int (s + 1)) ((hpot_int s).add hint_drift_A) hpt_ind
      _ = (∫ ω, goodSet.indicator (pot s) ω ∂P) +
            ∫ ω, goodSet.indicator (fun ω ↦
              adaptiveStepDrift inst S δ γ η dBar r s t
                (lamFn ω) (histProd ω) (cumZ ω) (actA ω curS) ω) ω ∂P :=
          integral_add (hpot_int s) hint_drift_A
      _ = (∫ ω, goodSet.indicator (pot s) ω ∂P) +
            ∫ ω, goodSet.indicator (fun ω ↦
              adaptiveStepMeanDrift inst S δ γ η dBar r s t
                (lamFn ω) (histProd ω) (cumZ ω) (actA ω curS) ω) ω ∂P := by
          rw [hint_outcome]
      _ ≤ (∫ ω, goodSet.indicator (pot s) ω ∂P) +
            ∫ ω, goodSet.indicator (fun ω ↦
              adaptiveStepMeanDrift inst S δ γ η dBar r s t
                (lamFn ω) (histProd ω) (cumZ ω) (actS ω) ω) ω ∂P :=
          add_le_add le_rfl (integral_mono hint_mean_A hint_mean_S hgreedy_pt)
      _ ≤ ∫ ω, goodSet.indicator (pot s) ω ∂P := by linarith only [hstatic_np]
  · have hknull_ae : ∀ᵐ ω ∂P, ∀ (i : Ic) (j : J), inst.usage t i j M.kNull ω = 0 := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      have hint : ∫ ω, inst.usage t i j M.kNull ω ∂P = 0 := by
        rw [inst.usage_mean, M.ha_kNull]
      have hnonneg : 0 ≤ᵐ[P] inst.usage t i j M.kNull :=
        Filter.Eventually.of_forall fun ω ↦ (inst.usage_bounds t i j M.kNull ω).1
      have hint_able : Integrable (inst.usage t i j M.kNull) P :=
        Integrable.of_mem_Icc 0 M.aMax (inst.usage_meas t i j M.kNull).aemeasurable
          (Filter.Eventually.of_forall fun ω ↦ inst.usage_bounds t i j M.kNull ω)
      exact (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_able).mp hint
    have hae_le : goodSet.indicator (pot (s + 1)) ≤ᵐ[P] goodSet.indicator (pot s) := by
      filter_upwards [hknull_ae] with ω hknull
      by_cases hω : ω ∈ goodSet
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        have hact_null : actA ω curS = M.kNull := by
          dsimp only [actA]
          rw [adaptiveStageActions_unfold]
          dsimp only [curS]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hbuf
        dsimp only [pot]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun t₀ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          have hstep := pointwise_causalResPotentialTerm_step_le (δ := δ) inst S hγ0 hγ_cap hr
            (actA ω) hs i t₀ ω
          by_cases hst : s ≤ t₀.val
          · simp only [hst, ↓reduceIte] at hstep
            have ha_zero : stageA inst S hr (actA ω) i curS ω = 0 := by
              rw [stageA_def, hact_null]; exact hknull i _
            rw [ha_zero, zero_mul, zero_sub] at hstep
            have hdrift_nn : 0 ≤ ((M.c i / (M.d i * (1 + S.eps))) *
                  M.tailProb i (t₀.val - s + 1)) *
                phiWeight M S δ γ i s t₀.val
                  (stageHistProd inst S γ hr (actA ω) s i t₀.val ω) :=
              mul_nonneg (mul_nonneg (div_nonneg (M.hc_pos i).le
                (mul_nonneg (M.hd_pos i).le h1eps.le)) (M.htail_nonneg _ _))
                (phiWeight_nonneg M S δ γ hγ0 i s t₀.val
                  (stageHistProd_nonneg inst S hγ0 hr (actA ω) s i t₀.val ω))
            linarith only [hstep, hdrift_nn]
          · simp only [hst, ↓reduceIte, add_zero] at hstep
            exact hstep
        · refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [rewPotentialTerm_def, rewPotentialTerm_def]
          dsimp only
          set ez := epsZEff M S η r (lamFn ω)
          have hez0 : 0 ≤ ez := epsZEff_nonneg M S η r (lamFn ω)
          have hez1 : ez ≤ 1 / 2 := epsZEff_le_half M S η r (lamFn ω)
          have h1ez : 0 < 1 - ez := by linarith only [hez1]
          have h1ez_le : 1 - ez ≤ 1 := by linarith only [hez0]
          have hico1 : Finset.Ico (s + 1) (S.stageLen r - dBar) = ∅ := by
            ext u; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
          have hico0 : Finset.Ico s (S.stageLen r - dBar) = ∅ := by
            ext u; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
          simp only [hico1, hico0, Finset.prod_empty, mul_one]
          have hfilt_split : Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s + 1) =
              insert curS (Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s)) := by
            ext τ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, curS]
            omega
          have hnot_mem : curS ∉ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s) := by
            simp [curS]
          rw [hfilt_split, Finset.sum_insert hnot_mem, mul_add (1 / M.wMax), Real.rpow_add h1ez]
          have hz_nn : 0 ≤ (1 / M.wMax) * stageZ inst S hr (actA ω) i curS ω :=
            mul_nonneg (div_nonneg zero_le_one M.hwMax.le)
              (by rw [stageZ_def]; exact (inst.reward_bounds _ i _ _ ω).1)
          have hrpow_le1 : (1 - ez) ^ ((1 / M.wMax) * stageZ inst S hr (actA ω) i curS ω) ≤ 1 :=
            Real.rpow_le_one h1ez.le h1ez_le hz_nn
          have hpref_nn : 0 ≤ (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) *
              lamFn ω / (M.wMax * (1 + S.eps)))) *
              (1 - ez) ^ ((1 / M.wMax) *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s),
                  stageZ inst S hr (actA ω) i τ ω) :=
            mul_nonneg (Real.rpow_nonneg h1ez.le _) (Real.rpow_nonneg h1ez.le _)
          rw [← mul_assoc, mul_right_comm]
          exact (mul_le_mul_of_nonneg_left hrpow_le1 hpref_nn).trans_eq (mul_one _)
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    exact integral_mono_ae (hpot_int (s + 1)) (hpot_int s) hae_le

/-- Inductive monotonicity of `causalRestrictedHybridPotential` over stage `r`. -/
theorem causalRestrictedHybridPotential_end_le_zero [Nonempty Ic]
    [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ γ η : ℝ} (hγ0 : 0 ≤ γ)
    (hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax)
    {dBar : ℕ}
    {xStar : J → K → ℝ} {lamStar : ℝ}
    (hx_feas : IsLPSSFeasible M xStar lamStar)
    {r : ℕ} (hr : r < S.l)
    {goodSet : Set Ω}
    (hgood_meas : MeasurableSet[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T (S.stageTime hr ⟨0, S.stageLen_pos r⟩))] goodSet)
    (hgood_lam : ∀ ω ∈ goodSet,
      0 ≤ stageLambda M S η r (stageEmpiricalProb inst S hr ω) ∧
      stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ lamStar ∧
      stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ M.wMax) :
    causalRestrictedHybridPotential inst S δ γ η dBar hr goodSet
        (adaptiveStageActions inst S δ γ η dBar hr)
        (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)) (S.stageLen r) ≤
      causalRestrictedHybridPotential inst S δ γ η dBar hr goodSet
        (adaptiveStageActions inst S δ γ η dBar hr)
        (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)) 0 := by
  have hind : ∀ (m : ℕ) (hm : m ≤ S.stageLen r),
      causalRestrictedHybridPotential inst S δ γ η dBar hr goodSet
          (adaptiveStageActions inst S δ γ η dBar hr)
          (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)) m ≤
        causalRestrictedHybridPotential inst S δ γ η dBar hr goodSet
          (adaptiveStageActions inst S δ γ η dBar hr)
          (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)) 0 := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      have hm_lt : m < S.stageLen r := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      exact (causalRestrictedHybridPotential_step_le inst pIndep S hγ0 hγ_cap hx_feas hr hgood_meas
        hgood_lam hm_lt).trans (ih hm_lt.le)
  exact hind (S.stageLen r) le_rfl

/-- Marginalizing independent usage durations one step at a time equates the realized and causal
stage-end hybrid potentials on any stage-initial event `goodSet`. -/
theorem restrictedHybridPotential_end_eq_causal [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ γ η : ℝ} (hγ0 : 0 ≤ γ)
    (hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax)
    {dBar : ℕ} {r : ℕ} (hr : r < S.l)
    {goodSet : Set Ω}
    (hgood_meas : MeasurableSet[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T (S.stageTime hr ⟨0, S.stageLen_pos r⟩))] goodSet)
    {lamFn : Ω → ℝ}
    (hlam_meas : Measurable[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T (S.stageTime hr ⟨0, S.stageLen_pos r⟩))] lamFn)
    (hgood_lam : ∀ ω ∈ goodSet, 0 ≤ lamFn ω ∧ lamFn ω ≤ M.wMax) :
    restrictedHybridPotential inst S δ γ η dBar hr goodSet
        (adaptiveStageActions inst S δ γ η dBar hr) lamFn (S.stageLen r) =
      causalRestrictedHybridPotential inst S δ γ η dBar hr goodSet
        (adaptiveStageActions inst S δ γ η dBar hr) lamFn (S.stageLen r) := by
  classical
  let _ : IsProbabilityMeasure P := inst.hP
  let actA := adaptiveStageActions inst S δ γ η dBar hr
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  have hgood_amb : MeasurableSet goodSet :=
    blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _ goodSet hgood_meas
  have hlam_amb : Measurable lamFn :=
    hlam_meas.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl
  have hact_amb : ∀ (τ : Fin (S.stageLen r)) (k : K),
      Measurable (fun ω ↦ if actA ω τ = k then (1 : ℝ) else 0) := fun τ k ↦
    (measurable_adaptiveStageActions_noDur inst pIndep S δ γ η dBar hr τ.val τ.2 k).mono
      (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl
  let resF : Fin (S.stageLen r) → Ic → Ω → ℝ := fun t₀ i ↦
    goodSet.indicator (fun ω ↦ resPotentialTerm inst S δ γ hr (actA ω) (S.stageLen r) i t₀ ω)
  let cResF : Fin (S.stageLen r) → Ic → Ω → ℝ := fun t₀ i ↦
    goodSet.indicator
      (fun ω ↦ causalResPotentialTerm inst S δ γ hr (actA ω) (S.stageLen r) i t₀ ω)
  let rewF : Ir → Ω → ℝ := fun i ↦
    goodSet.indicator (fun ω ↦ rewPotentialTerm inst S η dBar hr (actA ω) (S.stageLen r)
      (lamFn ω) i ω)
  have hresF_int : ∀ t₀ i, Integrable (resF t₀ i) P := fun t₀ i ↦ by
    let B := (1 + S.eps) ^ (δ - γ) *
      (1 + S.eps) ^ ((γ / M.c i) * ((S.stageLen r : ℝ) * M.aMax)) *
      ∏ τ ∈ Finset.Ico (S.stageLen r) (t₀.val + 1),
        (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))
    have hB0 : 0 ≤ B := mul_nonneg
      (mul_nonneg (Real.rpow_nonneg h1eps.le _) (Real.rpow_nonneg h1eps.le _))
      (Finset.prod_nonneg fun τ _ ↦ by
        have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) :=
          mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
            (mul_nonneg (M.hd_pos i).le h1eps.le))
        linarith only [this])
    refine Integrable.of_mem_Icc 0 B ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · have hm : Measurable (fun ω ↦
          resPotentialTerm inst S δ γ hr (actA ω) (S.stageLen r) i t₀ ω) := by
        simp only [resPotentialTerm_def]
        exact (measurable_const.mul (measurable_const.pow (measurable_const.mul
          (Finset.measurable_sum _ fun τ _ ↦ measurable_stageY inst S hr i τ t₀
            (hact_amb τ))))).mul_const _
      exact (hm.indicator hgood_amb).aemeasurable
    · dsimp only [resF]
      by_cases hω : ω ∈ goodSet
      · rw [Set.indicator_of_mem hω]
        exact resPotentialTerm_bound inst S δ γ hγ0 hr (actA ω) (S.stageLen r) i t₀ ω
      · rw [Set.indicator_of_notMem hω]; exact ⟨le_rfl, hB0⟩
  have hcResF_int : ∀ t₀ i, Integrable (cResF t₀ i) P := fun t₀ i ↦ by
    let B := (1 + S.eps) ^ (δ - γ) * (1 + S.eps) ^ (S.stageLen r) *
      ∏ τ ∈ Finset.Ico (S.stageLen r) (t₀.val + 1),
        (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))
    have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (Real.rpow_nonneg h1eps.le _)
      (pow_nonneg h1eps.le _)) (Finset.prod_nonneg fun τ _ ↦ by
        have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) :=
          mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
            (mul_nonneg (M.hd_pos i).le h1eps.le))
        linarith only [this])
    refine Integrable.of_mem_Icc 0 B ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · have hm : Measurable (fun ω ↦
          causalResPotentialTerm inst S δ γ hr (actA ω) (S.stageLen r) i t₀ ω) := by
        simp only [causalResPotentialTerm_def, stageHistProd_def, mgfFactor_def]
        refine (measurable_const.mul (Finset.measurable_prod _ fun τ _ ↦ ?_)).mul_const _
        exact measurable_const.add (measurable_const.mul ((measurable_const.pow
          (measurable_const.mul (measurable_stageA inst S hr i τ (hact_amb τ)))).sub
          measurable_const))
      exact (hm.indicator hgood_amb).aemeasurable
    · dsimp only [cResF]
      by_cases hω : ω ∈ goodSet
      · rw [Set.indicator_of_mem hω]
        exact causalResPotentialTerm_bound inst S δ γ hγ0 hγ_cap hr (actA ω) (S.stageLen r) i t₀ ω
      · rw [Set.indicator_of_notMem hω]; exact ⟨le_rfl, hB0⟩
  have hrewF_int : ∀ i, Integrable (rewF i) P := fun i ↦ by
    let B := (2 : ℝ) ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps))
    refine Integrable.of_mem_Icc 0 B ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · have hm : Measurable (fun ω ↦
          rewPotentialTerm inst S η dBar hr (actA ω) (S.stageLen r) (lamFn ω) i ω) := by
        simp only [rewPotentialTerm_def]
        have hez := measurable_epsZEff_of M S η r hlam_amb
        have hZ : Measurable (fun ω ↦ ∑ τ ∈ Finset.univ.filter
            (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r),
            stageZ inst S hr (actA ω) i τ ω) :=
          Finset.measurable_sum _ fun τ _ ↦ measurable_stageZ inst S hr i τ (hact_amb τ)
        refine Measurable.mul ?_ ?_
        · refine Measurable.mul ?_ ((measurable_const.sub hez).pow (measurable_const.mul hZ))
          exact (measurable_const.sub hez).pow
            ((((measurable_const.sub hez).mul_const _).mul hlam_amb).div_const _).neg
        · refine Finset.measurable_prod _ fun _ _ ↦ ?_
          exact measurable_const.sub (hez.mul (hlam_amb.div_const _))
      exact (hm.indicator hgood_amb).aemeasurable
    · dsimp only [rewF]
      by_cases hω : ω ∈ goodSet
      · rw [Set.indicator_of_mem hω]
        obtain ⟨hlam0, hlam_le⟩ := hgood_lam ω hω
        exact rewPotentialTerm_bound inst S η dBar hr (actA ω) (S.stageLen r) hlam0 hlam_le i ω
      · rw [Set.indicator_of_notMem hω]
        exact ⟨le_rfl, Real.rpow_nonneg (by norm_num) _⟩
  have hterm_eq : ∀ (t₀ : Fin (S.stageLen r)) (i : Ic),
      ∫ ω, resF t₀ i ω ∂P = ∫ ω, cResF t₀ i ω ∂P := by
    intro t₀ i
    let causalPrefix : ℕ → Ω → ℝ := fun m ω ↦
      ∏ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m),
        mgfFactor M S γ i (t₀.val - τ.val + 1) (stageA inst S hr (actA ω) i τ ω)
    let realizedSuffix : ℕ → Ω → ℝ := fun m ω ↦
      ∏ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ m ≤ τ.val ∧ τ.val ≤ t₀.val),
        (1 + S.eps) ^ ((γ / M.c i) * stageY inst S hr (actA ω) i τ t₀ ω)
    let H : ℕ → Ω → ℝ := fun m ω ↦
      goodSet.indicator (fun ω ↦ causalPrefix m ω * realizedSuffix m ω) ω
    have hico_empty : Finset.Ico (S.stageLen r) (t₀.val + 1) = ∅ := by
      ext u; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    have hres_eq_H0 : resF t₀ i = fun ω ↦ (1 + S.eps) ^ (δ - γ) * H 0 ω := by
      ext ω
      by_cases hω : ω ∈ goodSet
      · simp only [resF, H, Set.indicator_of_mem hω]
        rw [resPotentialTerm_def, hico_empty, Finset.prod_empty, mul_one]
        have hfilt : Finset.univ.filter
              (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r ∧ τ.val ≤ t₀.val) =
            Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ 0 ≤ τ.val ∧ τ.val ≤ t₀.val) := by
          ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨Nat.zero_le _, h.2⟩, fun h ↦ ⟨τ.2, h.2⟩⟩
        have hpref0 : causalPrefix 0 ω = 1 := by
          dsimp only [causalPrefix]
          have h0 : Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < 0) = ∅ := by
            ext τ; simp
          rw [h0, Finset.prod_empty]
        rw [hfilt, Finset.mul_sum, rpow_finset_sum _ h1eps, hpref0, one_mul]
      · simp [resF, H, Set.indicator_of_notMem hω]
    have hcRes_eq_Hend : cResF t₀ i = fun ω ↦ (1 + S.eps) ^ (δ - γ) * H (t₀.val + 1) ω := by
      ext ω
      by_cases hω : ω ∈ goodSet
      · simp only [cResF, H, Set.indicator_of_mem hω]
        rw [causalResPotentialTerm_def, stageHistProd_def, hico_empty, Finset.prod_empty, mul_one]
        have hfilt : Finset.univ.filter
              (fun τ : Fin (S.stageLen r) ↦ τ.val < S.stageLen r ∧ τ.val ≤ t₀.val) =
            Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < t₀.val + 1) := by
          ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ Nat.lt_succ_of_le h.2, fun h ↦ ⟨τ.2, Nat.lt_succ_iff.mp h⟩⟩
        have hsuf_end : realizedSuffix (t₀.val + 1) ω = 1 := by
          dsimp only [realizedSuffix]
          have h0 : Finset.univ.filter
              (fun τ : Fin (S.stageLen r) ↦ t₀.val + 1 ≤ τ.val ∧ τ.val ≤ t₀.val) = ∅ := by
            ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [h0, Finset.prod_empty]
        rw [hfilt, hsuf_end, mul_one]
      · simp [cResF, H, Set.indicator_of_notMem hω]
    have hstep_H : ∀ (m : ℕ), m ≤ t₀.val → ∫ ω, H m ω ∂P = ∫ ω, H (m + 1) ω ∂P := by
      intro m hm_le
      have hm_len : m < S.stageLen r := lt_of_le_of_lt hm_le t₀.2
      let cur : Fin (S.stageLen r) := ⟨m, hm_len⟩
      let tCur := S.stageTime hr cur
      let S_dur : Set (Fin M.T × AtomKind) := {(tCur, AtomKind.duration)}
      let B : Set (Fin M.T × AtomKind) := S_durᶜ
      let rest : Ω → ℝ := goodSet.indicator (fun ω ↦ causalPrefix m ω * realizedSuffix (m + 1) ω)
      let diff : Ω → ℝ := fun ω ↦
        (1 + S.eps) ^ ((γ / M.c i) * stageA inst S hr (actA ω) i cur ω) - 1
      let indDur : Ω → ℝ := fun ω ↦
        if t₀.val - m + 1 ≤ inst.duration tCur i ω then (1 : ℝ) else 0
      have hHm_eq : H m = fun ω ↦ rest ω + (rest ω * diff ω) * indDur ω := by
        ext ω
        by_cases hω : ω ∈ goodSet
        · simp only [H, rest, Set.indicator_of_mem hω]
          have hfilt_s : Finset.univ.filter
                (fun τ : Fin (S.stageLen r) ↦ m ≤ τ.val ∧ τ.val ≤ t₀.val) =
              insert cur (Finset.univ.filter
                (fun τ : Fin (S.stageLen r) ↦ m + 1 ≤ τ.val ∧ τ.val ≤ t₀.val)) := by
            ext τ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, cur]
            omega
          have hnot_s : cur ∉ Finset.univ.filter
              (fun τ : Fin (S.stageLen r) ↦ m + 1 ≤ τ.val ∧ τ.val ≤ t₀.val) := by
            simp [cur]
          have hsuf_m : realizedSuffix m ω =
              (1 + S.eps) ^ ((γ / M.c i) * stageY inst S hr (actA ω) i cur t₀ ω) *
                realizedSuffix (m + 1) ω := by
            dsimp only [realizedSuffix]
            rw [hfilt_s, Finset.prod_insert hnot_s]
          have hy_eq : (1 + S.eps) ^ ((γ / M.c i) * stageY inst S hr (actA ω) i cur t₀ ω) =
              1 + diff ω * indDur ω := by
            rw [stageY_def]
            dsimp only [diff, indDur]
            rw [stageA_def]
            have hcur_val : cur.val = m := rfl
            have hcur_t : S.stageTime hr cur = tCur := rfl
            rw [hcur_val, hcur_t]
            split_ifs with hdur
            · ring
            · simp
          rw [hsuf_m, hy_eq]; ring
        · simp [H, rest, Set.indicator_of_notMem hω]
      have hHsucc_eq : H (m + 1) =
          fun ω ↦ rest ω + (rest ω * diff ω) * M.tailProb i (t₀.val - m + 1) := by
        ext ω
        by_cases hω : ω ∈ goodSet
        · simp only [H, rest, Set.indicator_of_mem hω]
          have hfilt_p : Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m + 1) =
              insert cur (Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m)) := by
            ext τ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, cur]
            omega
          have hnot_p : cur ∉ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m) := by
            simp [cur]
          have hpref_succ : causalPrefix (m + 1) ω =
              mgfFactor M S γ i (t₀.val - m + 1) (stageA inst S hr (actA ω) i cur ω) *
                causalPrefix m ω := by
            dsimp only [causalPrefix]
            rw [hfilt_p, Finset.prod_insert hnot_p]
          have hmgf_eq : mgfFactor M S γ i (t₀.val - m + 1) (stageA inst S hr (actA ω) i cur ω) =
              1 + M.tailProb i (t₀.val - m + 1) * diff ω := by
            rw [mgfFactor_def]
          rw [hpref_succ, hmgf_eq]; ring
        · simp [H, rest, Set.indicator_of_notMem hω]
      have hgood_B : MeasurableSet[blockSigma (atomBlock inst pIndep.coin) B] goodSet := by
        have hsub : strictPastBlockSet M.T (S.stageTime hr ⟨0, S.stageLen_pos r⟩) ⊆ B := by
          intro idx hidx hmem
          rw [Set.mem_singleton_iff] at hmem
          rw [mem_strictPastBlockSet] at hidx
          have hidx1 : idx.1 = tCur := congrArg Prod.fst hmem
          have h0_le : S.stageTime hr ⟨0, S.stageLen_pos r⟩ ≤ tCur := by
            simp only [Fin.le_def, StageSchedule.stageTime_val, tCur, cur]; omega
          exact lt_irrefl tCur (by simpa [hidx1] using hidx.trans_le h0_le)
        exact blockSigma_mono hsub goodSet hgood_meas
      have hact_B : ∀ (τ : Fin (S.stageLen r)) (k : K),
          Measurable[blockSigma (atomBlock inst pIndep.coin) B]
            (fun ω ↦ if actA ω τ = k then (1 : ℝ) else 0) := by
        intro τ k
        have hnonDur_sub_B : nonDurBlockSet M.T ⊆ B := by
          intro idx hidx hmem
          rw [Set.mem_singleton_iff] at hmem
          rw [mem_nonDurBlockSet] at hidx
          exact hidx (congrArg Prod.snd hmem)
        exact (measurable_adaptiveStageActions_noDur inst pIndep S δ γ η dBar hr τ.val τ.2 k).mono
          (blockSigma_mono ((noDurHistBlockSet_subset_nonDurBlockSet _ _).trans hnonDur_sub_B))
          le_rfl
      have hstageA_B : ∀ τ : Fin (S.stageLen r),
          Measurable[blockSigma (atomBlock inst pIndep.coin) B]
            (fun ω ↦ stageA inst S hr (actA ω) i τ ω) := fun τ ↦
        measurable_stageA_blockSigma inst pIndep.coin S hr i τ
          (by simp [B, S_dur]) (by simp [B, S_dur]) (hact_B τ)
      have hcausal_B : Measurable[blockSigma (atomBlock inst pIndep.coin) B] (causalPrefix m) := by
        dsimp only [causalPrefix]
        refine measurable_finset_prod_of _ fun τ _ ↦ ?_
        simp only [mgfFactor_def]
        exact measurable_add_of (measurable_const_of _ _)
          (measurable_mul_of (measurable_const_of _ _)
            (measurable_sub_of (measurable_rpow_of (measurable_const_of _ _)
              (measurable_mul_of (measurable_const_of _ _) (hstageA_B τ)))
              (measurable_const_of _ _)))
      have hsuffix_B : Measurable[blockSigma (atomBlock inst pIndep.coin) B]
          (realizedSuffix (m + 1)) := by
        dsimp only [realizedSuffix]
        refine measurable_finset_prod_of _ fun τ hτ ↦ ?_
        have hτ_ge : m + 1 ≤ τ.val := (Finset.mem_filter.mp hτ).2.1
        have hdur_mem : (S.stageTime hr τ, AtomKind.duration) ∈ B := by
          intro hmem
          simp only [S_dur, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          have hval := congrArg Fin.val hmem.1
          simp only [StageSchedule.stageTime_val, tCur, cur] at hval
          omega
        have hY_B := measurable_stageY_blockSigma inst pIndep.coin S hr i τ t₀
          (by simp [B, S_dur]) hdur_mem (by simp [B, S_dur]) (hact_B τ)
        exact measurable_rpow_of (measurable_const_of _ _)
          (measurable_mul_of (measurable_const_of _ _) hY_B)
      have hrest_B : Measurable[blockSigma (atomBlock inst pIndep.coin) B] rest :=
        measurable_indicator_of hgood_B (measurable_mul_of hcausal_B hsuffix_B)
      have hdiff_B : Measurable[blockSigma (atomBlock inst pIndep.coin) B] diff :=
        measurable_sub_of (measurable_rpow_of (measurable_const_of _ _)
          (measurable_mul_of (measurable_const_of _ _) (hstageA_B cur))) (measurable_const_of _ _)
      have hindDur_S : Measurable[blockSigma (atomBlock inst pIndep.coin) S_dur] indDur :=
        measurable_ite_of
          ((measurable_duration_blockSigma inst pIndep.coin (Set.mem_singleton _) i)
            measurableSet_Ici)
          (measurable_const_of _ 1) (measurable_const_of _ 0)
      have hcausal_bd : ∀ ω, 0 ≤ causalPrefix m ω ∧
          causalPrefix m ω ≤ (1 + S.eps) ^ (S.stageLen r) := fun ω ↦ by
        have hfilt_eq : Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m) =
            Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m ∧ τ.val ≤ t₀.val) := by
          ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hc_eq : causalPrefix m ω = stageHistProd inst S γ hr (actA ω) m i t₀.val ω := by
          dsimp only [causalPrefix]; rw [stageHistProd_def, hfilt_eq]
        rw [hc_eq]
        exact ⟨stageHistProd_nonneg inst S hγ0 hr (actA ω) m i t₀.val ω,
          stageHistProd_le inst S hγ0 hγ_cap hr (actA ω) m i t₀.val ω⟩
      have hsuffix_bd : ∀ ω, 0 ≤ realizedSuffix (m + 1) ω ∧
          realizedSuffix (m + 1) ω ≤ (1 + S.eps) ^ (S.stageLen r) := fun ω ↦ by
        dsimp only [realizedSuffix]
        have hfac_nn : ∀ τ : Fin (S.stageLen r),
            0 ≤ (1 + S.eps) ^ ((γ / M.c i) * stageY inst S hr (actA ω) i τ t₀ ω) :=
          fun _ ↦ Real.rpow_nonneg h1eps.le _
        have hfac_le : ∀ τ : Fin (S.stageLen r),
            (1 + S.eps) ^ ((γ / M.c i) * stageY inst S hr (actA ω) i τ t₀ ω) ≤ 1 + S.eps := by
          intro τ
          have hy0 : 0 ≤ stageY inst S hr (actA ω) i τ t₀ ω := by
            rw [stageY_def]; split_ifs
            · exact (inst.usage_bounds _ i _ _ ω).1
            · exact le_rfl
          have hy_le : stageY inst S hr (actA ω) i τ t₀ ω ≤ M.aMax := by
            rw [stageY_def]; split_ifs
            · exact (inst.usage_bounds _ i _ _ ω).2
            · exact M.haMax.le
          have hexp : (γ / M.c i) * stageY inst S hr (actA ω) i τ t₀ ω ≤ 1 := by
            have hci := M.hc_pos i
            calc (γ / M.c i) * stageY inst S hr (actA ω) i τ t₀ ω
                ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
                  mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le) hy_le hy0
                    (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
              _ = 1 := by field_simp [hci.ne', M.haMax.ne']
          calc (1 + S.eps) ^ ((γ / M.c i) * stageY inst S hr (actA ω) i τ t₀ ω)
              ≤ (1 + S.eps) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [S.eps_pos]) hexp
            _ = 1 + S.eps := Real.rpow_one _
        refine ⟨Finset.prod_nonneg fun τ _ ↦ hfac_nn τ, ?_⟩
        have hcard : (Finset.univ.filter
            (fun τ : Fin (S.stageLen r) ↦ m + 1 ≤ τ.val ∧ τ.val ≤ t₀.val)).card ≤
            S.stageLen r :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
        calc ∏ τ ∈ Finset.univ.filter
                (fun τ : Fin (S.stageLen r) ↦ m + 1 ≤ τ.val ∧ τ.val ≤ t₀.val),
                (1 + S.eps) ^ ((γ / M.c i) * stageY inst S hr (actA ω) i τ t₀ ω)
            ≤ ∏ _τ ∈ Finset.univ.filter
                (fun τ : Fin (S.stageLen r) ↦ m + 1 ≤ τ.val ∧ τ.val ≤ t₀.val), (1 + S.eps) :=
              finset_prod_le_prod_of_nonneg _ _ _ (fun τ _ ↦ hfac_nn τ) (fun τ _ ↦ hfac_le τ)
          _ = (1 + S.eps) ^ (Finset.univ.filter
                (fun τ : Fin (S.stageLen r) ↦ m + 1 ≤ τ.val ∧ τ.val ≤ t₀.val)).card := by simp
          _ ≤ (1 + S.eps) ^ (S.stageLen r) := pow_le_pow_right₀ (by linarith [S.eps_pos]) hcard
      let C_rest : ℝ := (1 + S.eps) ^ (S.stageLen r) * (1 + S.eps) ^ (S.stageLen r)
      have hC_rest_nn : 0 ≤ C_rest := mul_nonneg (pow_nonneg h1eps.le _) (pow_nonneg h1eps.le _)
      have hrest_bd : ∀ ω, rest ω ∈ Set.Icc 0 C_rest := fun ω ↦ by
        dsimp only [rest]
        by_cases hω : ω ∈ goodSet
        · rw [Set.indicator_of_mem hω]
          have hc := hcausal_bd ω
          have hs := hsuffix_bd ω
          exact ⟨mul_nonneg hc.1 hs.1,
            mul_le_mul hc.2 hs.2 hs.1 (pow_nonneg h1eps.le _)⟩
        · rw [Set.indicator_of_notMem hω]; exact ⟨le_rfl, hC_rest_nn⟩
      have hdiff_bd : ∀ ω, diff ω ∈ Set.Icc 0 S.eps := fun ω ↦ by
        have ha0 : 0 ≤ stageA inst S hr (actA ω) i cur ω := by
          rw [stageA_def]; exact (inst.usage_bounds _ i _ _ ω).1
        have ha_le : stageA inst S hr (actA ω) i cur ω ≤ M.aMax := by
          rw [stageA_def]; exact (inst.usage_bounds _ i _ _ ω).2
        have hci := M.hc_pos i
        have hexp0 : 0 ≤ (γ / M.c i) * stageA inst S hr (actA ω) i cur ω :=
          mul_nonneg (div_nonneg hγ0 hci.le) ha0
        have hexp1 : (γ / M.c i) * stageA inst S hr (actA ω) i cur ω ≤ 1 := by
          calc (γ / M.c i) * stageA inst S hr (actA ω) i cur ω
              ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
                mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le) ha_le ha0
                  (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
            _ = 1 := by field_simp [hci.ne', M.haMax.ne']
        have hlo : 1 ≤ (1 + S.eps) ^ ((γ / M.c i) * stageA inst S hr (actA ω) i cur ω) :=
          Real.one_le_rpow (by linarith [S.eps_pos]) hexp0
        have hhi : (1 + S.eps) ^ ((γ / M.c i) * stageA inst S hr (actA ω) i cur ω) ≤ 1 + S.eps :=
          calc _ ≤ (1 + S.eps) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [S.eps_pos]) hexp1
            _ = 1 + S.eps := Real.rpow_one _
        dsimp only [diff]
        exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
      have hind_bd : ∀ ω, indDur ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦ by
        dsimp only [indDur]; split_ifs <;> constructor <;> norm_num
      have hrest_int : Integrable rest P :=
        Integrable.of_mem_Icc 0 C_rest
          (hrest_B.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
            le_rfl).aemeasurable
          (Filter.Eventually.of_forall hrest_bd)
      have hprod_int : Integrable (fun ω ↦ rest ω * diff ω) P :=
        Integrable.of_mem_Icc 0 (C_rest * S.eps)
          ((hrest_B.mul hdiff_B).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
            le_rfl).aemeasurable
          (Filter.Eventually.of_forall fun ω ↦
            ⟨mul_nonneg (hrest_bd ω).1 (hdiff_bd ω).1,
              mul_le_mul (hrest_bd ω).2 (hdiff_bd ω).2 (hdiff_bd ω).1 hC_rest_nn⟩)
      have hprod_ind_int : Integrable (fun ω ↦ (rest ω * diff ω) * indDur ω) P :=
        Integrable.of_mem_Icc 0 (C_rest * S.eps * 1)
          (((hrest_B.mul hdiff_B).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
            le_rfl).mul (hindDur_S.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
            le_rfl)).aemeasurable
          (Filter.Eventually.of_forall fun ω ↦
            ⟨mul_nonneg (mul_nonneg (hrest_bd ω).1 (hdiff_bd ω).1) (hind_bd ω).1,
              mul_le_mul (mul_le_mul (hrest_bd ω).2 (hdiff_bd ω).2 (hdiff_bd ω).1 hC_rest_nn)
                (hind_bd ω).2 (hind_bd ω).1 (mul_nonneg hC_rest_nn S.eps_pos.le)⟩)
      have hind := (indepFun_of_disjoint_blocks inst pIndep disjoint_compl_left
        (measurable_mul_of hrest_B hdiff_B) hindDur_S).integral_mul_eq_mul_integral
        ((measurable_mul_of hrest_B hdiff_B).mono
          (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).aestronglyMeasurable
        (hindDur_S.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
          le_rfl).aestronglyMeasurable
      have hindDur_int : ∫ ω, indDur ω ∂P = M.tailProb i (t₀.val - m + 1) := by
        have hms : MeasurableSet {ω | t₀.val - m + 1 ≤ inst.duration tCur i ω} :=
          measurableSet_Ici.preimage (inst.duration_meas tCur i)
        rw [show (∫ ω, indDur ω ∂P) =
            ∫ ω, {ω | t₀.val - m + 1 ≤ inst.duration tCur i ω}.indicator
              (fun _ ↦ (1 : ℝ)) ω ∂P by
              congr 1; ext ω; simp [indDur, Set.indicator],
          integral_indicator_const (1 : ℝ) hms, smul_eq_mul, mul_one, inst.duration_tail]
      calc ∫ ω, H m ω ∂P
          = ∫ ω, (rest ω + (rest ω * diff ω) * indDur ω) ∂P := by rw [hHm_eq]
        _ = (∫ ω, rest ω ∂P) + ∫ ω, (rest ω * diff ω) * indDur ω ∂P :=
            integral_add hrest_int hprod_ind_int
        _ = (∫ ω, rest ω ∂P) + (∫ ω, rest ω * diff ω ∂P) * ∫ ω, indDur ω ∂P :=
            congrArg ((∫ ω, rest ω ∂P) + ·) hind
        _ = (∫ ω, rest ω ∂P) + (∫ ω, rest ω * diff ω ∂P) * M.tailProb i (t₀.val - m + 1) := by
            rw [hindDur_int]
        _ = (∫ ω, rest ω ∂P) + ∫ ω, (rest ω * diff ω) * M.tailProb i (t₀.val - m + 1) ∂P := by
            rw [← integral_mul_const]
        _ = ∫ ω, (rest ω + (rest ω * diff ω) * M.tailProb i (t₀.val - m + 1)) ∂P :=
            (integral_add hrest_int (hprod_int.mul_const _)).symm
        _ = ∫ ω, H (m + 1) ω ∂P := by rw [← hHsucc_eq]
    have hH0_eq : ∀ m ≤ t₀.val + 1, ∫ ω, H 0 ω ∂P = ∫ ω, H m ω ∂P := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans (hstep_H m (by omega))
    rw [hres_eq_H0, hcRes_eq_Hend, integral_const_mul, integral_const_mul,
      hH0_eq (t₀.val + 1) le_rfl]
  have hres_sum_int : Integrable (fun ω ↦ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, resF t₀ i ω) P :=
    integrable_finsetSum _ fun t₀ _ ↦ integrable_finsetSum _ fun i _ ↦ hresF_int t₀ i
  have hcRes_sum_int : Integrable (fun ω ↦ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, cResF t₀ i ω) P :=
    integrable_finsetSum _ fun t₀ _ ↦ integrable_finsetSum _ fun i _ ↦ hcResF_int t₀ i
  have hrew_sum_int : Integrable (fun ω ↦ ∑ i : Ir, rewF i ω) P :=
    integrable_finsetSum _ fun i _ ↦ hrewF_int i
  have hsplit_res : goodSet.indicator (fun ω ↦
        (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
          resPotentialTerm inst S δ γ hr (actA ω) (S.stageLen r) i t₀ ω) +
        (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actA ω) (S.stageLen r) (lamFn ω) i ω)) =
      (fun ω ↦ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, resF t₀ i ω) +
      (fun ω ↦ ∑ i : Ir, rewF i ω) := by
    ext ω
    by_cases hω : ω ∈ goodSet <;> simp [resF, rewF, hω]
  have hsplit_cRes : goodSet.indicator (fun ω ↦
        (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
          causalResPotentialTerm inst S δ γ hr (actA ω) (S.stageLen r) i t₀ ω) +
        (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actA ω) (S.stageLen r) (lamFn ω) i ω)) =
      (fun ω ↦ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, cResF t₀ i ω) +
      (fun ω ↦ ∑ i : Ir, rewF i ω) := by
    ext ω
    by_cases hω : ω ∈ goodSet <;> simp [cResF, rewF, hω]
  rw [restrictedHybridPotential_def, causalRestrictedHybridPotential_def, hsplit_res, hsplit_cRes]
  simp only [Pi.add_apply]
  rw [integral_add hres_sum_int hrew_sum_int, integral_add hcRes_sum_int hrew_sum_int]
  congr 1
  rw [integral_finsetSum _ fun t₀ _ ↦ integrable_finsetSum _ fun i _ ↦ hresF_int t₀ i,
    integral_finsetSum _ fun t₀ _ ↦ integrable_finsetSum _ fun i _ ↦ hcResF_int t₀ i]
  refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ hresF_int t₀ i,
    integral_finsetSum _ fun i _ ↦ hcResF_int t₀ i]
  exact Finset.sum_congr rfl fun i _ ↦ hterm_eq t₀ i

/-- **Inductive Stage-`r` Potential Monotonicity** (`\label{olem:3.5}`, line 834):
`restrictedHybridPotential` at the end of stage `r` (`s = S.stageLen r`) is at most its value at
`s = 0`. -/
theorem restrictedHybridPotential_end_le_zero [Nonempty Ic]
    [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ γ η : ℝ} (hγ0 : 0 ≤ γ)
    (hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax)
    {dBar : ℕ}
    {xStar : J → K → ℝ} {lamStar : ℝ}
    (hx_feas : IsLPSSFeasible M xStar lamStar)
    {r : ℕ} (hr : r < S.l)
    {goodSet : Set Ω}
    (hgood_meas : MeasurableSet[blockSigma (atomBlock inst pIndep.coin)
      (strictPastBlockSet M.T (S.stageTime hr ⟨0, S.stageLen_pos r⟩))] goodSet)
    (hgood_lam : ∀ ω ∈ goodSet,
      0 ≤ stageLambda M S η r (stageEmpiricalProb inst S hr ω) ∧
      stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ lamStar ∧
      stageLambda M S η r (stageEmpiricalProb inst S hr ω) ≤ M.wMax) :
    restrictedHybridPotential inst S δ γ η dBar hr goodSet
        (adaptiveStageActions inst S δ γ η dBar hr)
        (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)) (S.stageLen r) ≤
      restrictedHybridPotential inst S δ γ η dBar hr goodSet
        (adaptiveStageActions inst S δ γ η dBar hr)
        (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)) 0 := by
  have hlam_meas := measurable_stageLambda_strictPast inst pIndep S η hr
    (S.stageTime hr ⟨0, S.stageLen_pos r⟩) le_rfl
  have heq_end := restrictedHybridPotential_end_eq_causal (δ := δ) (η := η) (dBar := dBar)
    inst pIndep S hγ0 hγ_cap hr hgood_meas hlam_meas
    (fun ω hω ↦ ⟨(hgood_lam ω hω).1, (hgood_lam ω hω).2.2⟩)
  have hle := causalRestrictedHybridPotential_end_le_zero (δ := δ) (η := η) (dBar := dBar)
    inst pIndep S hγ0 hγ_cap hx_feas hr hgood_meas hgood_lam
  have heq_zero := causalRestrictedHybridPotential_zero_eq inst S δ γ η dBar hr goodSet
    (adaptiveStageActions inst S δ γ η dBar hr)
    (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω))
  linarith only [heq_end, hle, heq_zero]

end AdaptivePotentialStep

end Papers.arxiv_2308_00281
