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

public import Papers.arxiv_2308_00281.Policies

/-!
# Online Adaptive Weighing Algorithm `A`, Capacity-Guarded Execution & Hybrid Potential

Formalizes the multi-stage online adaptive weighing algorithm `A` (`\label{alg:one}`, lines
277–319), its certainty-feasible `(IP-C)` execution (`\label{sec:model}`, `\eqref{oeq:res_cons}`),
and the stage-`r` hybrid MGF potentials (`\label{olem:3.5}`, lines 810–833) of Zhang and Cheung
(`arXiv:2308.00281`).

## Main declarations

- `stageA`, `stageHistProd`, `adaptiveStageActions`, `adaptiveActionAt`, `adaptivePolicy`: causal
  online adaptive weighing algorithm `A`, solving `(LP-RSS)^{(r)}` at the
  start of stage `r` and greedily minimizing `actionScore` with causal conditional-MGF weights
  while leaving the final `\bar{d}` buffer steps unserved.
- `adaptiveSafeActions`, `adaptiveSafePolicy`, `adaptiveSafePolicy_isIPCFeasible`,
  `adaptiveSafePolicy_eq_of_no_overflow`: capacity-guarded execution of `A` satisfying `(IP-C)`
  almost surely and agreeing identically with `A` whenever no stage overflows capacity.
- `resPotentialTerm`, `causalResPotentialTerm`, `rewPotentialTerm`, `hybridPotential`: hybrid
  potentials `\mathcal{F}_r(s)` interpolating between the offline static benchmark `S` (`s = 0`)
  and the adaptive algorithm `A` (`s = t^{(r)}`).

## Source correspondence

- `ieee_revision.tex`:
  - Algorithm 1 (`\label{alg:one}`, lines 277–319): `stageA`, `stageHistProd`,
    `adaptiveStageActions`, `adaptiveActionAt`, `adaptivePolicy`.
  - Section 2 (`\label{sec:model}`, lines 117, 134–156): `adaptiveSafePolicy`,
    `adaptiveSafePolicy_isIPCFeasible`.
  - Lemma 3.5 (`\label{olem:3.5}`, lines 810–833): `resPotentialTerm`,
    `causalResPotentialTerm`, `rewPotentialTerm`, `hybridPotential`.

## Formalization Notes

- Algorithm 1 Line 307 (`\label{alg:one}`, line 307) updates `Y^{(r)}_{ist}` and `Z^{(r)}_{is}`
  using deterministic means `a_{ijk} \Pr(D_i \ge t - s + 1)` and `w_{ijk}`, whereas line 240
  and the potential analysis (`\label{olem:3.5}`, lines 798–832) invoke realized outcomes.
  However, realized future indicators `1(D_i(\tau) \ge t_0 - \tau + 1)` for `t_0 > s` depend on
  unobserved durations before resource return (`\label{sec:model}`, line 117). We formalize
  `adaptiveStageActions` using causal conditional-MGF products `stageHistProd` over realized step
  usages `stageA` and deterministic survival probabilities `M.tailProb`, keeping decisions strictly
  adapted to `noDurHistBlockSet`.
- `oeq:unionZ` (line 817) omits `1 / (1 + \epsilon)` in the reward threshold
  `(1 - \epsilon^{(r)}_z) t^{(r)} \lambda^{(r)} / (1 + \epsilon)` required by Lemma A.2;
  `rewPotentialTerm` includes the `1 / (1 + \epsilon)` factor.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section OnlineAlgorithm

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

private lemma measurable_const_of {Ω : Type*} (mΩ : MeasurableSpace Ω) (c : ℝ) :
    Measurable[mΩ] (fun _ : Ω ↦ c) :=
  let := mΩ
  measurable_const

private lemma measurable_add_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω + g ω) :=
  let := mΩ
  hf.add hg

private lemma measurable_sub_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω - g ω) :=
  let := mΩ
  hf.sub hg

private lemma measurable_mul_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω * g ω) :=
  let := mΩ
  hf.mul hg

private lemma measurable_div_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω / g ω) :=
  let := mΩ
  hf.div hg

private lemma measurable_neg_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[mΩ] f) : Measurable[mΩ] (fun ω ↦ -f ω) :=
  let := mΩ
  hf.neg

private lemma measurable_min_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ min (f ω) (g ω)) :=
  let := mΩ
  hf.min hg

private lemma measurable_sqrt_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[mΩ] f) : Measurable[mΩ] (fun ω ↦ Real.sqrt (f ω)) :=
  let := mΩ
  hf.sqrt

private lemma measurable_rpow_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω ^ g ω) :=
  let := mΩ
  hf.pow hg

private lemma measurable_finset_sum_of {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[mΩ] (f i)) :
    Measurable[mΩ] (fun ω ↦ ∑ i ∈ s, f i ω) :=
  let := mΩ
  Finset.measurable_sum s hf

private lemma measurable_finset_prod_of {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[mΩ] (f i)) :
    Measurable[mΩ] (fun ω ↦ ∏ i ∈ s, f i ω) :=
  let := mΩ
  Finset.measurable_prod s hf

private lemma measurable_ite_of {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Ω → Prop} [DecidablePred P] {f g : Ω → ℝ}
    (hs : MeasurableSet[mΩ] {ω | P ω}) (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ if P ω then f ω else g ω) :=
  let := mΩ
  Measurable.ite hs hf hg

private lemma measurableSet_mono_of {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    (hle : m₁ ≤ m₂) {s : Set Ω} (hs : MeasurableSet[m₁] s) : MeasurableSet[m₂] s :=
  hle s hs

private lemma causalWithCoin_mono {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    {τ t : Fin M.T} (hle : τ ≤ t) :
    causalObsSigma inst τ ⊔ blockSigma (atomBlock inst coin) (pastCoinBlockSet M.T τ) ≤
      causalObsSigma inst t ⊔ blockSigma (atomBlock inst coin) (pastCoinBlockSet M.T t) := by
  refine sup_le_sup (causalObsSigma_mono inst hle) (blockSigma_mono ?_)
  intro idx hidx
  rw [mem_pastCoinBlockSet] at hidx ⊢
  exact ⟨hidx.1.trans hle, hidx.2⟩

lemma measurable_chooseMinAction_eq_ind [DecidableEq K]
    (M : ReusableResourceModel Ir Ic J K) {α : Type*} [MeasurableSpace α]
    {score : α → K → ℝ} (hscore : ∀ k : K, Measurable (fun a ↦ score a k)) (k : K) :
    Measurable (fun a ↦ if chooseMinAction M (score a) = k then (1 : ℝ) else 0) := by
  have hfold : ∀ (L : List K) (init : α → K),
      (∀ k' : K, Measurable (fun a ↦ if init a = k' then (1 : ℝ) else 0)) →
      ∀ k' : K, Measurable (fun a ↦
        if L.foldl (fun best y ↦ if score a y < score a best then y else best) (init a) = k'
        then (1 : ℝ) else 0) := by
    intro L
    induction L with
    | nil => intro init hinit k'; exact hinit k'
    | cons hd tl ih =>
      intro init hinit k'
      simp only [List.foldl_cons]
      refine ih (fun a ↦ if score a hd < score a (init a) then hd else init a) (fun y ↦ ?_) k'
      have hlt_set : MeasurableSet {a | score a hd < score a (init a)} := by
        have heq : {a | score a hd < score a (init a)} =
            ⋃ b : K, {a | init a = b} ∩ {a | score a hd < score a b} := by
          ext a
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left']
        rw [heq]
        refine MeasurableSet.iUnion fun b ↦
          MeasurableSet.inter ?_ (measurableSet_lt (hscore hd) (hscore b))
        have h1 := hinit b
        have heq2 : {a | init a = b} = {a | (if init a = b then (1 : ℝ) else 0) = 1} := by
          ext a; simp
        rw [heq2]
        exact h1 (measurableSet_singleton 1)
      have heq_ind : (fun a ↦ if (if score a hd < score a (init a) then hd else init a) = y
          then (1 : ℝ) else 0) =
          fun a ↦ if a ∈ {a | score a hd < score a (init a)} then
            (if hd = y then (1 : ℝ) else 0)
          else
            (if init a = y then (1 : ℝ) else 0) := by
        ext a
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> rfl
      rw [heq_ind]
      exact Measurable.ite hlt_set measurable_const (hinit y)
  exact hfold _ (fun _ ↦ M.kNull)
    (fun k' ↦ (measurable_const : Measurable (fun _ : α ↦ if M.kNull = k' then (1 : ℝ) else 0))) k
    |> fun h ↦ by simpa [chooseMinAction_def] using h

private lemma measurable_chooseMinAction_eq_ind_of [DecidableEq K]
    (M : ReusableResourceModel Ir Ic J K) {α : Type*} (mα : MeasurableSpace α)
    {score : α → K → ℝ} (hscore : ∀ k : K, Measurable[mα] (fun a ↦ score a k)) (k : K) :
    Measurable[mα] (fun a ↦ if chooseMinAction M (score a) = k then (1 : ℝ) else 0) :=
  let := mα
  measurable_chooseMinAction_eq_ind M hscore k

/-- Realized non-duration resource consumption `A_{i, j^{(r)}(\tau), k(\tau)}(\tau)` at stage
step `\tau` of stage `r`. -/
noncomputable def stageA {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (i : Ic) (τ : Fin (S.stageLen r)) (ω : Ω) : ℝ :=
  inst.usage (S.stageTime hr τ) i (inst.arrival (S.stageTime hr τ) ω) (actHist τ) ω

theorem stageA_def {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (i : Ic) (τ : Fin (S.stageLen r)) (ω : Ω) :
    stageA inst S hr actHist i τ ω =
      inst.usage (S.stageTime hr τ) i (inst.arrival (S.stageTime hr τ) ω) (actHist τ) ω := by
  rfl

/-- Causal conditional-MGF product
`\prod_{\tau < s,\, \tau \le t_0} \mathrm{mgfFactor}(M, S, \gamma, i, t_0 - \tau + 1, A_{i,\tau})`
depending only on past arrivals, choices, and realized usages (never on unobserved durations). -/
noncomputable def stageHistProd {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (γ : ℝ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (i : Ic) (t₀ : ℕ) (ω : Ω) : ℝ :=
  ∏ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀),
    mgfFactor M S γ i (t₀ - τ.val + 1) (stageA inst S hr actHist i τ ω)

theorem stageHistProd_def {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (γ : ℝ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (i : Ic) (t₀ : ℕ) (ω : Ω) :
    stageHistProd inst S γ hr actHist s i t₀ ω =
      ∏ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀),
        mgfFactor M S γ i (t₀ - τ.val + 1) (stageA inst S hr actHist i τ ω) := by rfl

@[simp]
lemma stageHistProd_zero {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (γ : ℝ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (i : Ic) (t₀ : ℕ) (ω : Ω) :
    stageHistProd inst S γ hr actHist 0 i t₀ ω = 1 := by
  simp [stageHistProd]

lemma stageHistProd_ge_one {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {γ : ℝ} (hγ0 : 0 ≤ γ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (i : Ic) (t₀ : ℕ) (ω : Ω) :
    1 ≤ stageHistProd inst S γ hr actHist s i t₀ ω := by
  rw [stageHistProd_def]
  induction (Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀))
      using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le
      (mgfFactor_ge_one M S hγ0 i _ (inst.usage_bounds _ i _ _ ω).1) ih

lemma stageHistProd_nonneg {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {γ : ℝ} (hγ0 : 0 ≤ γ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (i : Ic) (t₀ : ℕ) (ω : Ω) :
    0 ≤ stageHistProd inst S γ hr actHist s i t₀ ω :=
  zero_le_one.trans (stageHistProd_ge_one inst S hγ0 hr actHist s i t₀ ω)

lemma stageHistProd_le {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_cap : ∀ i' : Ic, γ ≤ M.c i' / M.aMax)
    {r : ℕ} (hr : r < S.l) (actHist : Fin (S.stageLen r) → K)
    (s : ℕ) (i : Ic) (t₀ : ℕ) (ω : Ω) :
    stageHistProd inst S γ hr actHist s i t₀ ω ≤ (1 + S.eps) ^ (S.stageLen r) := by
  have h1eps : 1 ≤ 1 + S.eps := by linarith [S.eps_pos]
  rw [stageHistProd_def]
  have hle : ∀ τ : Fin (S.stageLen r),
      mgfFactor M S γ i (t₀ - τ.val + 1) (stageA inst S hr actHist i τ ω) ≤ 1 + S.eps := by
    intro τ
    have ha0 : 0 ≤ stageA inst S hr actHist i τ ω := (inst.usage_bounds _ i _ _ ω).1
    have hcap : (γ / M.c i) * stageA inst S hr actHist i τ ω ≤ 1 := by
      have hle_aMax : stageA inst S hr actHist i τ ω ≤ M.aMax := (inst.usage_bounds _ i _ _ ω).2
      have hci : 0 < M.c i := M.hc_pos i
      calc (γ / M.c i) * stageA inst S hr actHist i τ ω
          ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
            mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le) hle_aMax ha0
              (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
        _ = 1 := by field_simp [hci.ne', M.haMax.ne']
    exact mgfFactor_le_rpow_one M S hγ0 i _ ha0 hcap
  have hprod : ∏ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀),
      mgfFactor M S γ i (t₀ - τ.val + 1) (stageA inst S hr actHist i τ ω) ≤
      (1 + S.eps) ^ (Finset.univ.filter
        (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀)).card := by
    induction (Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀))
        using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hle a) ih
        (Finset.prod_nonneg fun τ _ ↦
          mgfFactor_nonneg M S hγ0 i _ (inst.usage_bounds _ i _ _ ω).1)
        (by linarith)
  have hcard : (Finset.univ.filter
      (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀)).card ≤ S.stageLen r :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
  exact hprod.trans (pow_le_pow_right₀ h1eps hcard)

/-- Step-by-step action sequence `k^{(r)}(0), \dots, k^{(r)}(t^{(r)} - 1)` generated by the
causal conditional-MGF formulation of Algorithm 1 in stage `r`, leaving the
final `dBar` buffer steps unserved (`M.kNull`) as in line 796. -/
noncomputable def adaptiveStageActions [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l) (ω : Ω) :
    Fin (S.stageLen r) → K :=
  fun s ↦ Nat.strongRecOn (motive := fun m ↦ m < S.stageLen r → K) s.val
    (fun m ih hm ↦
      if m + dBar < S.stageLen r then
        let prevAct : Fin (S.stageLen r) → K := fun τ ↦
          if hτ : τ.val < m then ih τ.val hτ τ.2 else M.kNull
        let lam : ℝ := stageLambda M S η r (stageEmpiricalProb inst S hr ω)
        let histProd : Ic → ℕ → ℝ := fun i t₀ ↦
          stageHistProd inst S γ hr prevAct m i t₀ ω
        let cumZ : Ir → ℝ := fun i ↦
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m),
            stageZ inst S hr prevAct i τ ω
        chooseMinAction M (actionScore M S δ γ η dBar r lam m histProd cumZ
          (inst.arrival (S.stageTime hr ⟨m, hm⟩) ω))
      else
        M.kNull)
    s.2

lemma adaptiveStageActions_unfold [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l) (ω : Ω)
    (s : Fin (S.stageLen r)) :
    adaptiveStageActions inst S δ γ η dBar hr ω s =
      if s.val + dBar < S.stageLen r then
        let lam : ℝ := stageLambda M S η r (stageEmpiricalProb inst S hr ω)
        let histProd : Ic → ℕ → ℝ := fun i t₀ ↦
          stageHistProd inst S γ hr (adaptiveStageActions inst S δ γ η dBar hr ω) s.val i t₀ ω
        let cumZ : Ir → ℝ := fun i ↦
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s.val),
            stageZ inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω
        chooseMinAction M (actionScore M S δ γ η dBar r lam s.val histProd cumZ
          (inst.arrival (S.stageTime hr s) ω))
      else
        M.kNull := by
  dsimp only [adaptiveStageActions]
  rw [Nat.strongRecOn_eq]
  split_ifs with hbuf
  · congr 1
    ext k
    rw [actionScore_def, actionScore_def]
    refine congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) ?_ ?_
    · refine Finset.sum_congr rfl fun t₀ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      rw [stageHistProd_def, stageHistProd_def]
      refine Finset.prod_congr rfl fun τ hτ ↦ ?_
      have hτ_lt : τ.val < s.val := (Finset.mem_filter.mp hτ).2.1
      rw [stageA_def, stageA_def]
      congr 2
      exact dite_eq_left_iff.mpr fun hnot ↦ absurd hτ_lt hnot
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hτ_lt : τ.val < s.val := (Finset.mem_filter.mp hτ).2
      rw [stageZ_def, stageZ_def]
      congr 1
      exact dite_eq_left_iff.mpr fun hnot ↦ absurd hτ_lt hnot
  · rfl

lemma measurable_adaptiveStageActions_noDur [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l) :
    ∀ (m : ℕ) (hm : m < S.stageLen r) (k : K),
      Measurable[blockSigma (atomBlock inst pIndep.coin)
        (noDurHistBlockSet M.T (S.stageTime hr ⟨m, hm⟩))]
        (fun ω ↦ if adaptiveStageActions inst S δ γ η dBar hr ω ⟨m, hm⟩ = k
          then (1 : ℝ) else 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm k
    let t := S.stageTime hr ⟨m, hm⟩
    let bNoDur := noDurHistBlockSet M.T t
    have hact_eq : (fun ω ↦ if adaptiveStageActions inst S δ γ η dBar hr ω ⟨m, hm⟩ = k
        then (1 : ℝ) else 0) =
        fun ω ↦ if m + dBar < S.stageLen r then
          if chooseMinAction M (actionScore M S δ γ η dBar r
              (stageLambda M S η r (stageEmpiricalProb inst S hr ω)) m
              (fun i t₀ ↦ stageHistProd inst S γ hr
                (adaptiveStageActions inst S δ γ η dBar hr ω) m i t₀ ω)
              (fun i : Ir ↦ ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m),
                stageZ inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω)
              (inst.arrival t ω)) = k then (1 : ℝ) else 0
        else if M.kNull = k then (1 : ℝ) else 0 := by
      ext ω
      rw [adaptiveStageActions_unfold]
      split_ifs <;> rfl
    rw [hact_eq]
    by_cases hbuf : m + dBar < S.stageLen r
    · simp only [hbuf, ↓reduceIte]
      have hlam_meas : Measurable[blockSigma (atomBlock inst pIndep.coin) bNoDur]
          (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)) := by
        let empOfTuple : (Fin (S.prevLen r) → J) → J → ℝ := fun tup j ↦
          (∑ τ : Fin (S.prevLen r), if tup τ = j then (1 : ℝ) else 0) / (S.prevLen r : ℝ)
        have heq_tup : (fun ω ↦ stageLambda M S η r (stageEmpiricalProb inst S hr ω)) =
            fun ω ↦ ∑ tup : Fin (S.prevLen r) → J,
              if ∀ τ : Fin (S.prevLen r), inst.arrival (S.prevTime hr τ) ω = tup τ then
                stageLambda M S η r (empOfTuple tup)
              else 0 := by
          ext ω
          rw [Finset.sum_eq_single (fun τ : Fin (S.prevLen r) ↦ inst.arrival (S.prevTime hr τ) ω)]
          · simp only [forall_true_iff, ↓reduceIte]
            congr 2
            ext j
            rw [stageEmpiricalProb_def]
          · intro tup _ htup
            have hnot : ¬ ∀ τ : Fin (S.prevLen r), inst.arrival (S.prevTime hr τ) ω = tup τ :=
              fun hall ↦ htup (funext fun τ ↦ (hall τ).symm)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [heq_tup]
        refine measurable_finset_sum_of Finset.univ fun tup _ ↦ ?_
        have hset : MeasurableSet[blockSigma (atomBlock inst pIndep.coin) bNoDur]
            {ω | ∀ τ : Fin (S.prevLen r), inst.arrival (S.prevTime hr τ) ω = tup τ} := by
          rw [Set.ofPred_forall]
          refine MeasurableSet.iInter fun τ ↦ ?_
          have hmem : (S.prevTime hr τ, AtomKind.arrival) ∈ bNoDur := by
            apply noDurStrictPastBlockSet_subset_noDurHistBlockSet
            rw [mem_noDurStrictPastBlockSet]
            refine ⟨?_, by simp⟩
            change (S.prevTime hr τ).val < t.val
            have hbound := S.prevOffset_add_prevLen r
            simp only [StageSchedule.prevTime_val, StageSchedule.stageTime_val, t]
            omega
          exact measurable_arrival_blockSigma inst pIndep.coin hmem
            (measurableSet_singleton (tup τ))
        exact measurable_ite_of hset (measurable_const_of _ _) (measurable_const_of _ 0)
      have hpast_act_meas : ∀ (τ : Fin (S.stageLen r)), τ.val < m → ∀ k' : K,
          Measurable[blockSigma (atomBlock inst pIndep.coin) bNoDur]
            (fun ω ↦ if adaptiveStageActions inst S δ γ η dBar hr ω τ = k'
              then (1 : ℝ) else 0) := by
        intro τ hτ k'
        have hlt_t : S.stageTime hr τ < t := by
          simp only [Fin.lt_def, StageSchedule.stageTime_val, t]
          omega
        exact (ih τ.val hτ τ.2 k').mono
          (blockSigma_mono (noDurHistBlockSet_subset_noDurStrictPastBlockSet_of_lt hlt_t |>.trans
            (noDurStrictPastBlockSet_subset_noDurHistBlockSet M.T t))) le_rfl
      have hhist_meas : ∀ (i : Ic) (t₀ : ℕ),
          Measurable[blockSigma (atomBlock inst pIndep.coin) bNoDur]
            (fun ω ↦ stageHistProd inst S γ hr
              (adaptiveStageActions inst S δ γ η dBar hr ω) m i t₀ ω) := by
        intro i t₀
        simp only [stageHistProd_def]
        refine measurable_finset_prod_of _ fun τ hτ ↦ ?_
        have hτ_lt : τ.val < m := (Finset.mem_filter.mp hτ).2.1
        have hlt_t : S.stageTime hr τ < t := by
          simp only [Fin.lt_def, StageSchedule.stageTime_val, t]; omega
        have hmem_pay : (S.stageTime hr τ, AtomKind.payoff) ∈ bNoDur :=
          noDurStrictPastBlockSet_subset_noDurHistBlockSet M.T t
            ((mem_noDurStrictPastBlockSet M.T t _).mpr ⟨hlt_t, by simp⟩)
        have hmem_arr : (S.stageTime hr τ, AtomKind.arrival) ∈ bNoDur :=
          noDurStrictPastBlockSet_subset_noDurHistBlockSet M.T t
            ((mem_noDurStrictPastBlockSet M.T t _).mpr ⟨hlt_t, by simp⟩)
        have hm_arr := measurable_arrival_blockSigma inst pIndep.coin hmem_arr
        have hstageA_eq : (fun ω ↦ stageA inst S hr
            (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω) =
            fun ω ↦ ∑ j : J, ∑ k' : K,
              if inst.arrival (S.stageTime hr τ) ω = j then
                if adaptiveStageActions inst S δ γ η dBar hr ω τ = k' then
                  inst.usage (S.stageTime hr τ) i j k' ω
                else 0
              else 0 := by
          ext ω
          rw [stageA_def, Finset.sum_eq_single (inst.arrival (S.stageTime hr τ) ω)]
          · rw [Finset.sum_eq_single (adaptiveStageActions inst S δ γ η dBar hr ω τ)]
            · simp
            · intro k' _ hk'; simp [Ne.symm hk']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro j _ hj; simp [Ne.symm hj]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hstageA_meas : Measurable[blockSigma (atomBlock inst pIndep.coin) bNoDur]
            (fun ω ↦ stageA inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω) := by
          rw [hstageA_eq]
          refine measurable_finset_sum_of Finset.univ fun j _ ↦
            measurable_finset_sum_of Finset.univ fun k' _ ↦ ?_
          have husage := measurable_usage_blockSigma inst pIndep.coin hmem_pay i j k'
          have hact_set : MeasurableSet[blockSigma (atomBlock inst pIndep.coin) bNoDur]
              {ω | adaptiveStageActions inst S δ γ η dBar hr ω τ = k'} := by
            have h1 := hpast_act_meas τ hτ_lt k'
            have heq_set : {ω | adaptiveStageActions inst S δ γ η dBar hr ω τ = k'} =
                {ω | (if adaptiveStageActions inst S δ γ η dBar hr ω τ = k'
                  then (1 : ℝ) else 0) = 1} := by
              ext ω; simp
            rw [heq_set]
            exact h1 (measurableSet_singleton 1)
          exact measurable_ite_of (hm_arr (measurableSet_singleton j))
            (measurable_ite_of hact_set husage (measurable_const_of _ 0))
            (measurable_const_of _ 0)
        simp only [mgfFactor_def]
        exact measurable_add_of (measurable_const_of _ 1)
          (measurable_mul_of (measurable_const_of _ _)
            (measurable_sub_of
              (measurable_rpow_of (measurable_const_of _ (1 + S.eps))
                (measurable_mul_of (measurable_const_of _ (γ / M.c i)) hstageA_meas))
              (measurable_const_of _ 1)))
      have hcumZ_meas : ∀ i : Ir,
          Measurable[blockSigma (atomBlock inst pIndep.coin) bNoDur]
            (fun ω ↦ ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m),
              stageZ inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω) := by
        intro i
        refine measurable_finset_sum_of _ fun τ hτ ↦ ?_
        have hτ_lt : τ.val < m := (Finset.mem_filter.mp hτ).2
        have hlt_t : S.stageTime hr τ < t := by
          simp only [Fin.lt_def, StageSchedule.stageTime_val, t]; omega
        have hmem_pay : (S.stageTime hr τ, AtomKind.payoff) ∈ bNoDur :=
          noDurStrictPastBlockSet_subset_noDurHistBlockSet M.T t
            ((mem_noDurStrictPastBlockSet M.T t _).mpr ⟨hlt_t, by simp⟩)
        have hmem_arr : (S.stageTime hr τ, AtomKind.arrival) ∈ bNoDur :=
          noDurStrictPastBlockSet_subset_noDurHistBlockSet M.T t
            ((mem_noDurStrictPastBlockSet M.T t _).mpr ⟨hlt_t, by simp⟩)
        have hm_arr := measurable_arrival_blockSigma inst pIndep.coin hmem_arr
        have heqZ : (fun ω ↦ stageZ inst S hr
            (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω) =
            fun ω ↦ ∑ j : J, ∑ k' : K,
              if inst.arrival (S.stageTime hr τ) ω = j then
                if adaptiveStageActions inst S δ γ η dBar hr ω τ = k' then
                  inst.reward (S.stageTime hr τ) i j k' ω
                else 0
              else 0 := by
          ext ω
          rw [Finset.sum_eq_single (inst.arrival (S.stageTime hr τ) ω)]
          · rw [Finset.sum_eq_single (adaptiveStageActions inst S δ γ η dBar hr ω τ)]
            · simp only [↓reduceIte, stageZ_def]
            · intro k' _ hk'; simp [Ne.symm hk']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro j _ hj; simp [Ne.symm hj]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [heqZ]
        refine measurable_finset_sum_of Finset.univ fun j _ ↦
          measurable_finset_sum_of Finset.univ fun k' _ ↦ ?_
        have hrew_meas := measurable_reward_blockSigma inst pIndep.coin hmem_pay i j k'
        have hact_set : MeasurableSet[blockSigma (atomBlock inst pIndep.coin) bNoDur]
            {ω | adaptiveStageActions inst S δ γ η dBar hr ω τ = k'} := by
          have h1 := hpast_act_meas τ hτ_lt k'
          have heq_set : {ω | adaptiveStageActions inst S δ γ η dBar hr ω τ = k'} =
              {ω | (if adaptiveStageActions inst S δ γ η dBar hr ω τ = k'
                then (1 : ℝ) else 0) = 1} := by
            ext ω; simp
          rw [heq_set]
          exact h1 (measurableSet_singleton 1)
        exact measurable_ite_of (hm_arr (measurableSet_singleton j))
          (measurable_ite_of hact_set hrew_meas (measurable_const_of _ 0))
          (measurable_const_of _ 0)
      have hscore_meas : ∀ (j : J) (k' : K),
          Measurable[blockSigma (atomBlock inst pIndep.coin) bNoDur]
            (fun ω ↦ actionScore M S δ γ η dBar r
              (stageLambda M S η r (stageEmpiricalProb inst S hr ω)) m
              (fun i t₀ ↦ stageHistProd inst S γ hr
                (adaptiveStageActions inst S δ γ η dBar hr ω) m i t₀ ω)
              (fun i : Ir ↦ ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m),
                stageZ inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω)
              j k') := by
        intro j k'
        simp only [actionScore_def, phiWeight_def, psiWeight_def, epsZEff_def, epsZ_def]
        refine measurable_add_of ?_ ?_
        · refine measurable_finset_sum_of _ fun t₀ _ ↦ measurable_finset_sum_of _ fun i _ ↦ ?_
          exact measurable_mul_of (measurable_const_of _ _)
            (measurable_mul_of
              (measurable_mul_of (measurable_const_of _ _) (hhist_meas i t₀))
              (measurable_const_of _ _))
        · refine measurable_finset_sum_of _ fun i _ ↦ measurable_mul_of (measurable_const_of _ _) ?_
          have hez_meas : Measurable[blockSigma (atomBlock inst pIndep.coin) bNoDur]
              (fun ω ↦ min (1 / 2)
                (if 0 < stageLambda M S η r (stageEmpiricalProb inst S hr ω) then
                  Real.sqrt (2 * M.wMax * (1 + S.eps) *
                    Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η) /
                    ((S.stageLen r : ℝ) * stageLambda M S η r (stageEmpiricalProb inst S hr ω)))
                else 0)) :=
            measurable_min_of (measurable_const_of _ _)
              (measurable_ite_of (measurableSet_Ioi.preimage hlam_meas)
                (measurable_sqrt_of (measurable_div_of (measurable_const_of _ _)
                  (measurable_mul_of (measurable_const_of _ _) hlam_meas)))
                (measurable_const_of _ 0))
          refine measurable_mul_of (measurable_mul_of ?_
              (measurable_rpow_of (measurable_sub_of (measurable_const_of _ 1) hez_meas)
                (measurable_div_of (hcumZ_meas i) (measurable_const_of _ _)))) ?_
          · exact measurable_neg_of (measurable_div_of hez_meas
              (measurable_mul_of (measurable_const_of _ _)
                (measurable_rpow_of (measurable_sub_of (measurable_const_of _ 1) hez_meas)
                  (measurable_div_of
                    (measurable_mul_of
                      (measurable_mul_of (measurable_sub_of (measurable_const_of _ 1) hez_meas)
                        (measurable_const_of _ _))
                      hlam_meas)
                    (measurable_const_of _ _)))))
          · refine measurable_finset_prod_of _ fun _ _ ↦ ?_
            exact measurable_sub_of (measurable_const_of _ 1)
              (measurable_mul_of hez_meas (measurable_div_of hlam_meas (measurable_const_of _ _)))
      have hm_arr_t := measurable_arrival_blockSigma inst pIndep.coin
        (by simp [bNoDur] : (t, AtomKind.arrival) ∈ bNoDur)
      have heq_final : (fun ω ↦ if chooseMinAction M (actionScore M S δ γ η dBar r
            (stageLambda M S η r (stageEmpiricalProb inst S hr ω)) m
            (fun i t₀ ↦ stageHistProd inst S γ hr
              (adaptiveStageActions inst S δ γ η dBar hr ω) m i t₀ ω)
            (fun i : Ir ↦ ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m),
              stageZ inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω)
            (inst.arrival t ω)) = k then (1 : ℝ) else 0) =
          fun ω ↦ ∑ j : J, if inst.arrival t ω = j then
            (if chooseMinAction M (actionScore M S δ γ η dBar r
              (stageLambda M S η r (stageEmpiricalProb inst S hr ω)) m
              (fun i t₀ ↦ stageHistProd inst S γ hr
                (adaptiveStageActions inst S δ γ η dBar hr ω) m i t₀ ω)
              (fun i : Ir ↦ ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < m),
                stageZ inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ ω) j) = k
             then (1 : ℝ) else 0) else 0 := by
        ext ω
        rw [Finset.sum_eq_single (inst.arrival t ω)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [heq_final]
      refine measurable_finset_sum_of Finset.univ fun j _ ↦ ?_
      exact measurable_ite_of (hm_arr_t (measurableSet_singleton j))
        (measurable_chooseMinAction_eq_ind_of M (blockSigma (atomBlock inst pIndep.coin) bNoDur)
          (hscore_meas j) k)
        (measurable_const_of _ 0)
    · simp only [hbuf, ↓reduceIte]
      exact measurable_const_of _ _

/-- Global action chosen by the causal Algorithm 1 at time `t : Fin M.T`. -/
noncomputable def adaptiveActionAt [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar : ℕ) (t : Fin M.T) (ω : Ω) : K :=
  by
    classical
    exact if h : ∃ (r : ℕ) (hr : r < S.l) (s : Fin (S.stageLen r)), S.stageTime hr s = t then
      let r := Classical.choose h
      let hr : r < S.l := Classical.choose (Classical.choose_spec h)
      let s : Fin (S.stageLen r) :=
        Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      adaptiveStageActions inst S δ γ η dBar hr ω s
    else
      M.kNull

lemma adaptiveActionAt_stageTime [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l) (s : Fin (S.stageLen r)) (ω : Ω) :
    adaptiveActionAt inst S δ γ η dBar (S.stageTime hr s) ω =
      adaptiveStageActions inst S δ γ η dBar hr ω s := by
  classical
  have hex : ∃ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
      S.stageTime hr' s' = S.stageTime hr s := ⟨r, hr, s, rfl⟩
  dsimp only [adaptiveActionAt]
  simp only [hex, ↓reduceDIte]
  have hr_eq : Classical.choose hex = r := by
    obtain ⟨hr', s', heq⟩ := Classical.choose_spec hex
    have hval : S.stageLen (Classical.choose hex) + s'.val = S.stageLen r + s.val := by
      simpa [StageSchedule.stageTime_val] using congrArg Fin.val heq
    by_contra hne
    rcases lt_trichotomy (Classical.choose hex) r with hlt | heq' | hgt
    · have hp : S.stageLen (Classical.choose hex) * 2 ≤ S.stageLen r := by
        simp only [StageSchedule.stageLen_def]
        have : 2 ^ (Classical.choose hex + 1) ≤ 2 ^ r :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ] at this
        nlinarith [S.htBase]
      omega
    · exact hne heq'
    · have hp : S.stageLen r * 2 ≤ S.stageLen (Classical.choose hex) := by
        simp only [StageSchedule.stageLen_def]
        have : 2 ^ (r + 1) ≤ 2 ^ (Classical.choose hex) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ] at this
        nlinarith [S.htBase]
      omega
  generalize_proofs hr'_pf hs'_pf
  have heq : S.stageTime hr'_pf (Classical.choose hs'_pf) = S.stageTime hr s :=
    Classical.choose_spec hs'_pf
  revert hr'_pf hs'_pf heq
  rw [hr_eq]
  intro hr'_pf hs'_pf heq
  have hs_eq : Classical.choose hs'_pf = s := Fin.ext (by
    have hval := congrArg Fin.val heq
    simp only [StageSchedule.stageTime_val] at hval
    omega)
  rw [hs_eq]

lemma adaptiveActionAt_eq_kNull [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar : ℕ) (t : Fin M.T) (ω : Ω)
    (hnot : ¬ ∃ (r : ℕ) (hr : r < S.l) (s : Fin (S.stageLen r)), S.stageTime hr s = t) :
    adaptiveActionAt inst S δ γ η dBar t ω = M.kNull := by
  classical
  dsimp only [adaptiveActionAt]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot

lemma measurable_adaptiveActionAt_noDur [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ) (t : Fin M.T) (k : K) :
    Measurable[blockSigma (atomBlock inst pIndep.coin) (noDurHistBlockSet M.T t)]
      (fun ω ↦ if adaptiveActionAt inst S δ γ η dBar t ω = k then (1 : ℝ) else 0) := by
  by_cases hex : ∃ (r : ℕ) (hr : r < S.l) (s : Fin (S.stageLen r)), S.stageTime hr s = t
  · obtain ⟨r, hr, s, rfl⟩ := hex
    have heq : (fun ω ↦ if adaptiveActionAt inst S δ γ η dBar (S.stageTime hr s) ω = k
        then (1 : ℝ) else 0) =
        fun ω ↦ if adaptiveStageActions inst S δ γ η dBar hr ω s = k
          then (1 : ℝ) else 0 := by
      ext ω; rw [adaptiveActionAt_stageTime]
    rw [heq]
    exact measurable_adaptiveStageActions_noDur inst pIndep S δ γ η dBar hr s.val s.2 k
  · have heq : (fun ω ↦ if adaptiveActionAt inst S δ γ η dBar t ω = k
        then (1 : ℝ) else 0) = fun _ ↦ if M.kNull = k then (1 : ℝ) else 0 := by
      ext ω
      rw [adaptiveActionAt_eq_kNull inst S δ γ η dBar t ω hex]
    rw [heq]
    exact measurable_const_of _ _

/-- Online adaptive weighing policy `A` as a causal `NonAnticipatoryPolicy`.
-/
noncomputable def adaptivePolicy [Nonempty Ic] [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ) :
    NonAnticipatoryPolicy inst :=
  nonAnticipatoryPolicyOfNoDurHist inst pIndep
    (fun t ω k ↦ if adaptiveActionAt inst S δ γ η dBar t ω = k then (1 : ℝ) else 0)
    (measurable_adaptiveActionAt_noDur inst pIndep S δ γ η dBar)
    (fun t ω k ↦ by split_ifs <;> simp)
    (fun t ω ↦ by
      rw [Finset.sum_eq_single (adaptiveActionAt inst S δ γ η dBar t ω)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem)

lemma adaptivePolicy_X_eq [Nonempty Ic] [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ)
    (t : Fin M.T) (ω : Ω) (k : K) :
    (adaptivePolicy inst pIndep S δ γ η dBar).X t ω k =
      if adaptiveActionAt inst S δ γ η dBar t ω = k then (1 : ℝ) else 0 := by
  simp [adaptivePolicy]

/-- Capacity-guarded `(IP-C)`-feasible action sequence constructed inductively over `t : Fin M.T`:
executes `adaptiveActionAt` whenever `prevOccupied + aMax ≤ c_i` for all `i ∈ Ic`, and falls
back to `M.kNull` otherwise so resource capacities are never exceeded (`\eqref{oeq:res_cons}`). -/
noncomputable def adaptiveSafeActions [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar : ℕ) (ω : Ω) : Fin M.T → K :=
  fun t ↦ Nat.strongRecOn (motive := fun m ↦ m < M.T → K) t.val
    (fun m ih hm ↦
      let prevAct : Fin M.T → K := fun τ ↦
        if hτ : τ.val < m then ih τ.val hτ τ.2 else M.kNull
      let prevOcc : Ic → ℝ := fun i ↦
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m),
          if m - τ.val + 1 ≤ inst.duration τ i ω then
            inst.usage τ i (inst.arrival τ ω) (prevAct τ) ω
          else 0
      if ∀ i : Ic, prevOcc i + M.aMax ≤ M.c i then
        adaptiveActionAt inst S δ γ η dBar ⟨m, hm⟩ ω
      else
        M.kNull)
    t.2

lemma adaptiveSafeActions_unfold [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar : ℕ) (ω : Ω) (t : Fin M.T) :
    adaptiveSafeActions inst S δ γ η dBar ω t =
      if ∀ i : Ic,
          (∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < t.val),
            if t.val - τ.val + 1 ≤ inst.duration τ i ω then
              inst.usage τ i (inst.arrival τ ω) (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
            else 0) + M.aMax ≤ M.c i then
        adaptiveActionAt inst S δ γ η dBar t ω
      else
        M.kNull := by
  dsimp only [adaptiveSafeActions]
  rw [Nat.strongRecOn_eq]
  dsimp only
  congr 1
  refine propext (forall_congr' fun i ↦ ?_)
  refine iff_of_eq (congrArg (fun x : ℝ ↦ x + M.aMax ≤ M.c i) ?_)
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hτ_lt : τ.val < t.val := (Finset.mem_filter.mp hτ).2
  split_ifs with hdur <;> rfl

lemma measurable_adaptiveSafeActions_causal [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ) (t : Fin M.T) (k : K) :
    Measurable[causalObsSigma inst t ⊔
        blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t)]
      (fun ω ↦ if adaptiveSafeActions inst S δ γ η dBar ω t = k then (1 : ℝ) else 0) := by
  have hstrong : ∀ (m : ℕ) (hm : m < M.T) (k' : K),
      Measurable[causalObsSigma inst ⟨m, hm⟩ ⊔
          blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T ⟨m, hm⟩)]
        (fun ω ↦ if adaptiveSafeActions inst S δ γ η dBar ω ⟨m, hm⟩ = k'
          then (1 : ℝ) else 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm k'
      let t' : Fin M.T := ⟨m, hm⟩
      have heq : (fun ω ↦ if adaptiveSafeActions inst S δ γ η dBar ω t' = k'
          then (1 : ℝ) else 0) =
          fun ω ↦ if ∀ i : Ic,
              (∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m),
                if m - τ.val + 1 ≤ inst.duration τ i ω then
                  inst.usage τ i (inst.arrival τ ω)
                    (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
                else 0) + M.aMax ≤ M.c i then
            if adaptiveActionAt inst S δ γ η dBar t' ω = k' then (1 : ℝ) else 0
          else if M.kNull = k' then (1 : ℝ) else 0 := by
        ext ω
        rw [adaptiveSafeActions_unfold]
        split_ifs <;> rfl
      rw [heq]
      have hocc_meas : ∀ i : Ic,
          Measurable[causalObsSigma inst t' ⊔
              blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t')]
            (fun ω ↦ ∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m),
              if m - τ.val + 1 ≤ inst.duration τ i ω then
                inst.usage τ i (inst.arrival τ ω)
                  (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
              else 0) := by
        intro i
        refine measurable_finset_sum_of _ fun τ hτ ↦ ?_
        have hτ_lt : τ.val < m := (Finset.mem_filter.mp hτ).2
        have hlt_t : τ < t' := hτ_lt
        have hdur_set :
            MeasurableSet[causalObsSigma inst t' ⊔
                blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t')]
              {ω | t'.val - τ.val + 1 ≤ inst.duration τ i ω} :=
          measurableSet_mono_of le_sup_left (measurableSet_duration_le_causalObs inst hlt_t i)
        have hm_arr :
            Measurable[causalObsSigma inst t' ⊔
                blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t')]
              (inst.arrival τ) :=
          (measurable_arrival_causalObs inst hlt_t.le).mono le_sup_left le_rfl
        have hterm_eq : (fun ω ↦ if m - τ.val + 1 ≤ inst.duration τ i ω then
              inst.usage τ i (inst.arrival τ ω) (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
              else 0) =
            fun ω ↦ ∑ j : J, ∑ y : K,
              if inst.arrival τ ω = j then
                if adaptiveSafeActions inst S δ γ η dBar ω τ = y then
                  if t'.val - τ.val + 1 ≤ inst.duration τ i ω then
                    inst.usage τ i j y ω
                  else 0
                else 0
              else 0 := by
          ext ω
          rw [Finset.sum_eq_single (inst.arrival τ ω)]
          · rw [Finset.sum_eq_single (adaptiveSafeActions inst S δ γ η dBar ω τ)]
            · simp [t']
            · intro y _ hy; simp [Ne.symm hy]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro j _ hj; simp [Ne.symm hj]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hterm_eq]
        refine measurable_finset_sum_of Finset.univ fun j _ ↦
          measurable_finset_sum_of Finset.univ fun y _ ↦ ?_
        have husage :
            Measurable[causalObsSigma inst t' ⊔
                blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t')]
              (inst.usage τ i j y) :=
          (measurable_usage_causalObs inst hlt_t i j y).mono le_sup_left le_rfl
        have hact_set :
            MeasurableSet[causalObsSigma inst t' ⊔
                blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t')]
              {ω | adaptiveSafeActions inst S δ γ η dBar ω τ = y} := by
          have h1 := (ih τ.val hτ_lt τ.2 y).mono
            (causalWithCoin_mono inst pIndep.coin hlt_t.le) le_rfl
          have heq_set : {ω | adaptiveSafeActions inst S δ γ η dBar ω τ = y} =
              {ω | (if adaptiveSafeActions inst S δ γ η dBar ω τ = y
                then (1 : ℝ) else 0) = 1} := by
            ext ω; simp
          rw [heq_set]
          exact h1 (measurableSet_singleton 1)
        exact measurable_ite_of (hm_arr (measurableSet_singleton j))
          (measurable_ite_of hact_set
            (measurable_ite_of hdur_set husage (measurable_const_of _ 0))
            (measurable_const_of _ 0))
          (measurable_const_of _ 0)
      have hguard_set :
          MeasurableSet[causalObsSigma inst t' ⊔
              blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t')]
            {ω | ∀ i : Ic,
              (∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m),
                if m - τ.val + 1 ≤ inst.duration τ i ω then
                  inst.usage τ i (inst.arrival τ ω)
                    (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
                else 0) + M.aMax ≤ M.c i} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i : Ic ↦
          measurableSet_Iic.preimage (measurable_add_of (hocc_meas i) (measurable_const_of _ _))
      have hact_t :
          Measurable[causalObsSigma inst t' ⊔
              blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t')]
            (fun ω ↦ if adaptiveActionAt inst S δ γ η dBar t' ω = k' then (1 : ℝ) else 0) :=
        (measurable_adaptiveActionAt_noDur inst pIndep S δ γ η dBar t' k').mono
          (noDurHistBlockSigma_le_causalObs inst pIndep.coin t') le_rfl
      exact measurable_ite_of hguard_set hact_t (measurable_const_of _ _)
  exact hstrong t.val t.2 k

/-- Certainty-feasible causal `(IP-C)` execution of Algorithm `A`. -/
noncomputable def adaptiveSafePolicy [Nonempty Ic] [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ) :
    NonAnticipatoryPolicy inst :=
  nonAnticipatoryPolicyOfMeasurableHist inst pIndep
    (fun t ω k ↦ if adaptiveSafeActions inst S δ γ η dBar ω t = k then (1 : ℝ) else 0)
    (measurable_adaptiveSafeActions_causal inst pIndep S δ γ η dBar)
    (fun t ω k ↦ by split_ifs <;> simp)
    (fun t ω ↦ by
      rw [Finset.sum_eq_single (adaptiveSafeActions inst S δ γ η dBar ω t)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem)

lemma adaptiveSafePolicy_X_eq [Nonempty Ic] [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ)
    (t : Fin M.T) (ω : Ω) (k : K) :
    (adaptiveSafePolicy inst pIndep S δ γ η dBar).X t ω k =
      if adaptiveSafeActions inst S δ γ η dBar ω t = k then (1 : ℝ) else 0 := by
  simp [adaptiveSafePolicy]

/-- `adaptiveSafePolicy` satisfies all `(IP-C)` resource capacity constraints
(`\eqref{oeq:res_cons}`) almost surely at every time step. -/
theorem adaptiveSafePolicy_isIPCFeasible [Nonempty Ic]
    [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ) :
    IsIPCFeasible inst (adaptiveSafePolicy inst pIndep S δ γ η dBar) := by
  have _ : IsProbabilityMeasure P := inst.hP
  have hknull_ae : ∀ᵐ ω ∂P, ∀ (t : Fin M.T) (i : Ic) (j : J),
      inst.usage t i j M.kNull ω = 0 := by
    rw [ae_all_iff]
    intro t
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have hint : ∫ ω, inst.usage t i j M.kNull ω ∂P = 0 := by
      rw [inst.usage_mean, M.ha_kNull]
    have hnonneg : 0 ≤ᵐ[P] inst.usage t i j M.kNull :=
      Filter.Eventually.of_forall fun ω ↦ (inst.usage_bounds t i j M.kNull ω).1
    have hint_able : Integrable (inst.usage t i j M.kNull) P :=
      Integrable.of_mem_Icc 0 M.aMax (inst.usage_meas t i j M.kNull).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ inst.usage_bounds t i j M.kNull ω)
    exact (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_able).mp hint
  rw [isIPCFeasible_iff]
  intro i t
  filter_upwards [hknull_ae] with ω hknull
  have hsum_eq : ∀ t' : Fin M.T,
      ∑ τ ∈ Finset.univ.filter (· ≤ t'), ∑ k : K,
        (if t'.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
          inst.usage τ i (inst.arrival τ ω) k ω *
          (adaptiveSafePolicy inst pIndep S δ γ η dBar).X τ ω k =
      ∑ τ ∈ Finset.univ.filter (· ≤ t'),
        if t'.val - τ.val + 1 ≤ inst.duration τ i ω then
          inst.usage τ i (inst.arrival τ ω) (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
        else 0 := by
    intro t'
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_eq_single (adaptiveSafeActions inst S δ γ η dBar ω τ)]
    · dsimp only [adaptiveSafePolicy]
      simp only [nonAnticipatoryPolicyOfMeasurableHist_X, ↓reduceIte, mul_one]
      split_ifs <;> simp
    · intro k _ hk
      dsimp only [adaptiveSafePolicy]
      rw [nonAnticipatoryPolicyOfMeasurableHist_X,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hk)]
      ring
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum_eq t]
  have hind : ∀ (m : ℕ) (hm : m < M.T) (i' : Ic),
      ∑ τ ∈ Finset.univ.filter (· ≤ (⟨m, hm⟩ : Fin M.T)),
        (if m - τ.val + 1 ≤ inst.duration τ i' ω then
          inst.usage τ i' (inst.arrival τ ω) (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
        else 0) ≤ M.c i' := by
    intro m
    induction m with
    | zero =>
      intro hm i'
      have hfilt : Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin M.T)) = {⟨0, hm⟩} := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
      have hunf := adaptiveSafeActions_unfold inst S δ γ η dBar ω ⟨0, hm⟩
      have hemp : Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < 0) = ∅ := by
        ext τ; simp
      simp only [hemp, Finset.sum_empty, zero_add] at hunf
      by_cases hguard : ∀ i'' : Ic, M.aMax ≤ M.c i''
      · have hcur : (if 0 - 0 + 1 ≤ inst.duration ⟨0, hm⟩ i' ω then
            inst.usage ⟨0, hm⟩ i' (inst.arrival ⟨0, hm⟩ ω)
              (adaptiveSafeActions inst S δ γ η dBar ω ⟨0, hm⟩) ω
            else 0) ≤ M.aMax := by
          split_ifs
          · exact (inst.usage_bounds ⟨0, hm⟩ i' _ _ ω).2
          · exact M.haMax.le
        exact hcur.trans (hguard i')
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hguard] at hunf
        rw [hunf]
        split_ifs
        · rw [hknull]; exact (M.hc_pos i').le
        · exact (M.hc_pos i').le
    | succ m' ih =>
      intro hm i'
      let cur : Fin M.T := ⟨m' + 1, hm⟩
      let prev : Fin M.T := ⟨m', by omega⟩
      have hsplit : Finset.univ.filter (· ≤ cur) =
          insert cur (Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m' + 1)) := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff, cur]
        omega
      have hnot : cur ∉ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m' + 1) := by
        simp [cur]
      rw [hsplit, Finset.sum_insert hnot]
      have hunf := adaptiveSafeActions_unfold inst S δ γ η dBar ω cur
      by_cases hguard : ∀ i'' : Ic,
          (∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m' + 1),
            if (m' + 1) - τ.val + 1 ≤ inst.duration τ i'' ω then
              inst.usage τ i'' (inst.arrival τ ω) (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
            else 0) + M.aMax ≤ M.c i''
      · have hcur : (if cur.val - cur.val + 1 ≤ inst.duration cur i' ω then
            inst.usage cur i' (inst.arrival cur ω) (adaptiveSafeActions inst S δ γ η dBar ω cur) ω
            else 0) ≤ M.aMax := by
          split_ifs
          · exact (inst.usage_bounds cur i' _ _ ω).2
          · exact M.haMax.le
        linarith [hguard i']
      · have hguard' : ¬ ∀ i'' : Ic,
            (∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < cur.val),
              if cur.val - τ.val + 1 ≤ inst.duration τ i'' ω then
                inst.usage τ i'' (inst.arrival τ ω) (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
              else 0) + M.aMax ≤ M.c i'' := hguard
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hguard'] at hunf
        rw [hunf]
        have hcur_zero : (if cur.val - cur.val + 1 ≤ inst.duration cur i' ω then
            inst.usage cur i' (inst.arrival cur ω) M.kNull ω else 0) = 0 := by
          split_ifs
          · exact hknull cur i' (inst.arrival cur ω)
          · rfl
        rw [hcur_zero, zero_add]
        have hfilt_eq : Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < m' + 1) =
            Finset.univ.filter (· ≤ prev) := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, prev]
          omega
        rw [hfilt_eq]
        refine (Finset.sum_le_sum fun τ hτ ↦ ?_).trans (ih (by omega) i')
        have hτ_le : τ.val ≤ m' := by
          simpa [Fin.le_def, prev] using (Finset.mem_filter.mp hτ).2
        split_ifs with h1 h2
        · exact le_rfl
        · omega
        · exact (inst.usage_bounds τ i' _ _ ω).1
        · exact le_rfl
  exact hind t.val t.2 i

/-- On any sample path where `inst.usage _ _ _ M.kNull ω = 0`, `M.dMax ≤ dBar`, and the
unconstrained adaptive stage occupation never exceeds `c_i - aMax` during active windows,
`adaptiveSafeActions` agrees identically with `adaptiveActionAt` at every time `t : Fin M.T`. -/
theorem adaptiveSafePolicy_eq_of_no_overflow [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar : ℕ) (hdBar : M.dMax ≤ dBar) (ω : Ω)
    (hknull : ∀ (t : Fin M.T) (i : Ic) (j : J), inst.usage t i j M.kNull ω = 0)
    (hcap : ∀ (r : ℕ) (hr : r < S.l) (s : Fin (S.stageLen r)) (_ : s.val + dBar < S.stageLen r)
      (i : Ic),
      (∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s.val),
        stageY inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ s ω) +
        M.aMax ≤ M.c i) :
    ∀ t : Fin M.T,
      adaptiveSafeActions inst S δ γ η dBar ω t = adaptiveActionAt inst S δ γ η dBar t ω := by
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
                inst.usage τ i (inst.arrival τ ω) (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
              else 0) + M.aMax ≤ M.c i := by
          intro i
          have hsum_le :
              (∑ τ ∈ Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < (S.stageTime hr s).val),
                if (S.stageTime hr s).val - τ.val + 1 ≤ inst.duration τ i ω then
                  inst.usage τ i (inst.arrival τ ω) (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
                else 0) ≤
              ∑ τ' ∈ Finset.univ.filter (fun τ' : Fin (S.stageLen r) ↦ τ'.val < s.val),
                stageY inst S hr (adaptiveStageActions inst S δ γ η dBar hr ω) i τ' s ω := by
            let pastStage := Finset.univ.filter (fun τ' : Fin (S.stageLen r) ↦ τ'.val < s.val)
            have hmap_sub : pastStage.image (S.stageTime hr) ⊆
                Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < (S.stageTime hr s).val) := by
              intro τ hτ
              rcases Finset.mem_image.mp hτ with ⟨τ', hτ', rfl⟩
              have hτ'_lt : τ'.val < s.val := (Finset.mem_filter.mp hτ').2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, StageSchedule.stageTime_val]
              omega
            have hsum_other :
                ∑ τ ∈ (Finset.univ.filter (fun τ : Fin M.T ↦ τ.val < (S.stageTime hr s).val)) \
                  pastStage.image (S.stageTime hr),
                  (if (S.stageTime hr s).val - τ.val + 1 ≤ inst.duration τ i ω then
                    inst.usage τ i (inst.arrival τ ω)
                      (adaptiveSafeActions inst S δ γ η dBar ω τ) ω
                  else 0) = 0 := by
              refine Finset.sum_eq_zero fun τ hτ ↦ ?_
              rcases Finset.mem_sdiff.mp hτ with ⟨hτ_lt_m, hnot_img⟩
              have hτ_lt : τ.val < m := by
                have := (Finset.mem_filter.mp hτ_lt_m).2
                have hcur_eq : (S.stageTime hr s).val = m := congrArg Fin.val hs
                omega
              rw [ih τ.val hτ_lt τ.2]
              by_cases hex' : ∃ (r' : ℕ) (hr' : r' < S.l) (s' : Fin (S.stageLen r')),
                  S.stageTime hr' s' = τ
              · obtain ⟨r', hr', s', rfl⟩ := hex'
                rw [adaptiveActionAt_stageTime, adaptiveStageActions_unfold]
                by_cases hbuf' : s'.val + dBar < S.stageLen r'
                · simp only [hbuf', ↓reduceIte]
                  have hr'_lt : r' < r := by
                    by_contra hge
                    have hr_le : r ≤ r' := by omega
                    rcases eq_or_lt_of_le hr_le with rfl | hr_lt
                    · have hs'_lt : s'.val < s.val := by
                        have := (Finset.mem_filter.mp hτ_lt_m).2
                        simp only [StageSchedule.stageTime_val] at this
                        omega
                      exact hnot_img (Finset.mem_image.mpr
                        ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'_lt⟩, rfl⟩)
                    · have hp : S.stageLen r * 2 ≤ S.stageLen r' := by
                        simp only [StageSchedule.stageLen_def]
                        have : 2 ^ (r + 1) ≤ 2 ^ r' := Nat.pow_le_pow_right (by omega) (by omega)
                        rw [pow_succ] at this
                        nlinarith [S.htBase]
                      have := (Finset.mem_filter.mp hτ_lt_m).2
                      simp only [StageSchedule.stageTime_val] at this
                      omega
                  have hnot_dur : ¬ ((S.stageTime hr s).val - (S.stageTime hr' s').val + 1 ≤
                      inst.duration (S.stageTime hr' s') i ω) := by
                    have hdur_le := inst.duration_bound (S.stageTime hr' s') i ω
                    have hp : S.stageLen r' * 2 ≤ S.stageLen r := by
                      simp only [StageSchedule.stageLen_def]
                      have : 2 ^ (r' + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
                      rw [pow_succ] at this
                      nlinarith [S.htBase]
                    simp only [StageSchedule.stageTime_val]
                    omega
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_dur]
                · simp only [hbuf', ↓reduceIte]
                  split_ifs
                  · exact hknull _ _ _
                  · rfl
              · have hact_null : adaptiveActionAt inst S δ γ η dBar τ ω = M.kNull := by
                  dsimp only [adaptiveActionAt]
                  rw [dite_eq_right_iff.mpr fun h ↦ absurd h hex']
                rw [hact_null]
                split_ifs
                · exact hknull _ _ _
                · rfl
            rw [← Finset.sum_sdiff hmap_sub, hsum_other, zero_add]
            rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by
              have := congrArg Fin.val hab
              simp only [StageSchedule.stageTime_val] at this
              omega))]
            refine Finset.sum_le_sum fun τ' hτ' ↦ ?_
            have hτ'_lt : τ'.val < s.val := (Finset.mem_filter.mp hτ').2
            have htau_lt_m : (S.stageTime hr τ').val < m := by
              have hcur_eq : (S.stageTime hr s).val = m := congrArg Fin.val hs
              simp only [StageSchedule.stageTime_val] at hcur_eq ⊢
              omega
            rw [ih (S.stageTime hr τ').val htau_lt_m (S.stageTime hr τ').2,
              adaptiveActionAt_stageTime]
            have hdiff_eq : (S.stageTime hr s).val - (S.stageTime hr τ').val + 1 =
                s.val - τ'.val + 1 := by
              simp only [StageSchedule.stageTime_val]
              omega
            rw [stageY_def, hdiff_eq]
          linarith [hcap r hr s hbuf i]
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hguard hnot]
      · simp only [hbuf, ↓reduceIte]
        split_ifs <;> rfl
    · have hact_null : adaptiveActionAt inst S δ γ η dBar cur ω = M.kNull := by
        dsimp only [adaptiveActionAt]
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h hex]
      rw [hact_null]
      simp

/-! ### Hybrid MGF Potential `\mathcal{F}_r(s)` (`\label{olem:3.5}`, lines 810–833) -/

/-- Resource component of the stage-`r` hybrid potential at step `s` (`\eqref{oeq:unionY}`, line
811), interpolating between static drift (`\tau \ge s`) and realized adaptive occupation
(`\tau < s`). -/
noncomputable def resPotentialTerm {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ : ℝ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (i : Ic) (t₀ : Fin (S.stageLen r))
    (ω : Ω) : ℝ :=
  (1 + S.eps) ^ (δ - γ) *
    (1 + S.eps) ^ ((γ / M.c i) *
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val),
        stageY inst S hr actHist i τ t₀ ω) *
    ∏ τ ∈ Finset.Ico s (t₀.val + 1),
      (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))

/-- Reward component of the stage-`r` hybrid potential at step `s` (`\eqref{oeq:unionZ}`, line
817, with corrected `1 / (1 + \epsilon)` future drift factor over the `t^{(r)} - \bar{d}`
active stage steps). -/
noncomputable def rewPotentialTerm
    {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (lam : ℝ) (i : Ir) (ω : Ω) : ℝ :=
  let ez := epsZEff M S η r lam
  (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam / (M.wMax * (1 + S.eps)))) *
    (1 - ez) ^ ((1 / M.wMax) *
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s),
        stageZ inst S hr actHist i τ ω) *
    ∏ _τ ∈ Finset.Ico s (S.stageLen r - dBar),
      (1 - ez * (lam / (M.wMax * (1 + S.eps))))

/-- Expected stage-`r` hybrid potential `\mathcal{F}_r(s)` (`\label{olem:3.5}`, lines 810–819)
evaluated on action sequence `actHist` and stage LP threshold `lamFn : Ω → ℝ`. -/
noncomputable def hybridPotential
    {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (actHist : Ω → Fin (S.stageLen r) → K) (lamFn : Ω → ℝ) (s : ℕ) : ℝ :=
  ∫ ω,
    ((∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        resPotentialTerm inst S δ γ hr (actHist ω) s i t₀ ω) +
     (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actHist ω) s (lamFn ω) i ω)) ∂P

theorem resPotentialTerm_def {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ : ℝ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (i : Ic) (t₀ : Fin (S.stageLen r))
    (ω : Ω) :
    resPotentialTerm inst S δ γ hr actHist s i t₀ ω =
      (1 + S.eps) ^ (δ - γ) *
        (1 + S.eps) ^ ((γ / M.c i) *
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val),
            stageY inst S hr actHist i τ t₀ ω) *
        ∏ τ ∈ Finset.Ico s (t₀.val + 1),
          (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps)))) := by rfl

theorem rewPotentialTerm_def
    {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (lam : ℝ) (i : Ir) (ω : Ω) :
    rewPotentialTerm inst S η dBar hr actHist s lam i ω =
      let ez := epsZEff M S η r lam
      (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
          (M.wMax * (1 + S.eps)))) *
        (1 - ez) ^ ((1 / M.wMax) *
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s),
            stageZ inst S hr actHist i τ ω) *
        ∏ _τ ∈ Finset.Ico s (S.stageLen r - dBar),
          (1 - ez * (lam / (M.wMax * (1 + S.eps)))) := by rfl

theorem hybridPotential_def
    {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (actHist : Ω → Fin (S.stageLen r) → K) (lamFn : Ω → ℝ) (s : ℕ) :
    hybridPotential inst S δ γ η dBar hr actHist lamFn s =
      ∫ ω,
        ((∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
            resPotentialTerm inst S δ γ hr (actHist ω) s i t₀ ω) +
         (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actHist ω) s (lamFn ω) i ω)) ∂P := by rfl

/-- Causal conditional-MGF resource component of the stage-`r` hybrid potential at step `s`,
replacing `(1 + \epsilon)^{(\gamma / c_i) Y_{i,\tau,t_0}}` for `\tau < s` with its duration-free
conditional MGF `stageHistProd`. -/
noncomputable def causalResPotentialTerm {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ : ℝ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (i : Ic) (t₀ : Fin (S.stageLen r))
    (ω : Ω) : ℝ :=
  (1 + S.eps) ^ (δ - γ) *
    stageHistProd inst S γ hr actHist s i t₀.val ω *
    ∏ τ ∈ Finset.Ico s (t₀.val + 1),
      (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))

theorem causalResPotentialTerm_def {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ : ℝ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (i : Ic) (t₀ : Fin (S.stageLen r))
    (ω : Ω) :
    causalResPotentialTerm inst S δ γ hr actHist s i t₀ ω =
      (1 + S.eps) ^ (δ - γ) *
        stageHistProd inst S γ hr actHist s i t₀.val ω *
        ∏ τ ∈ Finset.Ico s (t₀.val + 1),
          (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps)))) := by
  rfl

lemma causalResPotentialTerm_zero_eq {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ : ℝ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (i : Ic) (t₀ : Fin (S.stageLen r)) (ω : Ω) :
    causalResPotentialTerm inst S δ γ hr actHist 0 i t₀ ω =
      resPotentialTerm inst S δ γ hr actHist 0 i t₀ ω := by
  rw [causalResPotentialTerm_def, resPotentialTerm_def, stageHistProd_zero]
  have hemp : Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < 0 ∧ τ.val ≤ t₀.val) = ∅ := by
    ext τ; simp
  simp only [hemp, Finset.sum_empty, mul_zero, Real.rpow_zero, mul_one]

end OnlineAlgorithm

end Papers.arxiv_2308_00281
