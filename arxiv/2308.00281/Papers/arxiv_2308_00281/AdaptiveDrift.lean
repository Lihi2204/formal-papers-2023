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

public import Papers.arxiv_2308_00281.AdaptivePotential

/-!
# Adaptive Potential Drift, Measurability & Static Comparison (Lemma 3.5)

Provides shared block-sigma measurability, MGF potential bounds and integrability, and the
single-step outcome-averaging drift identity for Lemma 3.5 (`\label{olem:3.5}`, lines 821–833)
of Zhang and Cheung (`arXiv:2308.00281`).

## Main declarations

- `blockSigma_atom_le`, `indepFun_of_disjoint_blocks`, `strictPastBlockSet_mono`,
  `measurable_stageLambda_strictPast`: atom-block measurability and disjoint-block independence.
- `measurable_epsZEff_of`, `measurable_phiWeight_of`, `measurable_psiWeight_of`,
  `measurable_stageY`, `measurable_stageY_blockSigma`, `measurable_stageZ`,
  `measurable_stageZ_blockSigma`: factored measurability helpers for stage potentials and actions.
- `phiWeight_bound`, `psiWeight_abs_le`, `resPotentialTerm_bound`, `rewPotentialTerm_bound`,
  `integrable_restrictedHybridPotential`: uniform bounds and integrability of hybrid MGF terms.
- `adaptiveStepDrift`, `adaptiveStepMeanDrift`, `integral_arrival_staticAction_eq`,
  `adaptiveStepDrift_integral_eq_mean`: linearized drift, outcome-averaging identity, and static
  sampling expectation identity.

## Source correspondence

- `ieee_revision.tex`:
  - Appendix C (`\label{olem:3.5}`, lines 821–833): `adaptiveStepDrift`,
    `adaptiveStepMeanDrift`, `adaptiveStepDrift_integral_eq_mean`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section AdaptivePotentialDrift

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-! ### Block-Filtration Measurability & Potential Bounds -/

private lemma measurable_const_of {Ω : Type*} (mΩ : MeasurableSpace Ω) (c : ℝ) :
    Measurable[mΩ] (fun _ : Ω ↦ c) :=
  let := mΩ
  measurable_const

private lemma measurable_mul_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ f ω * g ω) :=
  let := mΩ
  hf.mul hg

private lemma measurable_finset_sum_of {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[mΩ] (f i)) :
    Measurable[mΩ] (fun ω ↦ ∑ i ∈ s, f i ω) :=
  let := mΩ
  Finset.measurable_sum s hf

private lemma measurable_ite_of {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Ω → Prop} [DecidablePred P] {f g : Ω → ℝ}
    (hs : MeasurableSet[mΩ] {ω | P ω}) (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ if P ω then f ω else g ω) :=
  let := mΩ
  Measurable.ite hs hf hg

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc f a * ∏ i ∈ s, f i
        ≤ f a * 1 := mul_le_mul_of_nonneg_left
            (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
              (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)))
            (hf0 a (Finset.mem_insert_self _ _))
      _ = f a := mul_one _
      _ ≤ 1 := hf1 a (Finset.mem_insert_self _ _)

lemma blockSigma_atom_le
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (hcoin : ∀ t : Fin M.T, Measurable (coin t)) (S : Set (Fin M.T × AtomKind)) :
    blockSigma (atomBlock inst coin) S ≤ ‹MeasurableSpace Ω› :=
  blockSigma_le S (fun idx _ ↦ measurable_atomBlock inst hcoin idx)

lemma indepFun_of_disjoint_blocks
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

lemma strictPastBlockSet_mono {T : ℕ} {t₁ t₂ : Fin T} (hle : t₁ ≤ t₂) :
    strictPastBlockSet T t₁ ⊆ strictPastBlockSet T t₂ :=
  fun _ h ↦ (mem_strictPastBlockSet T t₂ _).mpr
    (lt_of_lt_of_le ((mem_strictPastBlockSet T t₁ _).mp h) hle)

lemma measurable_stageLambda_strictPast [Nonempty Ic] [DecidableEq J]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (η : ℝ) {r : ℕ} (hr : r < S.l)
    (t : Fin M.T) (ht_ge : (S.stageTime hr ⟨0, S.stageLen_pos r⟩).val ≤ t.val) :
    Measurable[blockSigma (atomBlock inst pIndep.coin) (strictPastBlockSet M.T t)]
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
  refine Finset.measurable_sum Finset.univ fun tup _ ↦ ?_
  have hset : MeasurableSet[blockSigma (atomBlock inst pIndep.coin) (strictPastBlockSet M.T t)]
      {ω | ∀ τ : Fin (S.prevLen r), inst.arrival (S.prevTime hr τ) ω = tup τ} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun τ ↦ ?_
    have hmem : (S.prevTime hr τ, AtomKind.arrival) ∈ strictPastBlockSet M.T t := by
      rw [mem_strictPastBlockSet]
      change (S.prevTime hr τ).val < t.val
      have hbound := S.prevOffset_add_prevLen r
      simp only [StageSchedule.prevTime_val, StageSchedule.stageTime_val] at ht_ge ⊢
      omega
    exact measurable_arrival_blockSigma inst pIndep.coin hmem (measurableSet_singleton (tup τ))
  exact measurable_ite_of hset measurable_const measurable_const

lemma measurable_epsZEff_of
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (η : ℝ) (r : ℕ) {Ω : Type*} {m : MeasurableSpace Ω}
    {lamFn : Ω → ℝ} (hlam : Measurable[m] lamFn) :
    Measurable[m] (fun ω ↦ epsZEff M S η r (lamFn ω)) := by
  let _ := m
  simp only [epsZEff_def, epsZ_def]
  exact measurable_const.min (measurable_ite_of (measurableSet_Ioi.preimage hlam)
    (measurable_const.div (measurable_const.mul hlam)).sqrt measurable_const)

lemma measurable_phiWeight_of (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (δ γ : ℝ) (i : Ic) (s t₀ : ℕ) {Ω : Type*} {m : MeasurableSpace Ω}
    {histProd : Ω → ℝ} (hhist : Measurable[m] histProd) :
    Measurable[m] (fun ω ↦ phiWeight M S δ γ i s t₀ (histProd ω)) := by
  let _ := m
  simp only [phiWeight_def]
  exact (measurable_const.mul hhist).mul_const _

lemma measurable_psiWeight_of
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (η : ℝ) (dBar r s : ℕ) {Ω : Type*} {m : MeasurableSpace Ω}
    {lamFn cumZ : Ω → ℝ} (hlam : Measurable[m] lamFn) (hcumZ : Measurable[m] cumZ) :
    Measurable[m] (fun ω ↦ psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s
      (cumZ ω)) := by
  let _ := m
  have hez := measurable_epsZEff_of M S η r hlam
  simp only [psiWeight_def]
  refine Measurable.mul ?_ ?_
  · refine Measurable.mul ?_ ((measurable_const.sub hez).pow (hcumZ.div_const _))
    exact (hez.div (measurable_const.mul ((measurable_const.sub hez).pow
      ((((measurable_const.sub hez).mul_const _).mul hlam).div_const _)))).neg
  · refine Finset.measurable_prod _ fun _ _ ↦ ?_
    exact measurable_const.sub (hez.mul (hlam.div_const _))

private lemma stageY_eq_sum [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {r : ℕ} (hr : r < S.l) (actHist : Ω → Fin (S.stageLen r) → K)
    (i : Ic) (τ t₀ : Fin (S.stageLen r)) :
    (fun ω ↦ stageY inst S hr (actHist ω) i τ t₀ ω) =
      let _ : DecidableEq J := Classical.decEq J
      fun ω ↦ ∑ j : J, ∑ k : K,
        ((if t₀.val - τ.val + 1 ≤ inst.duration (S.stageTime hr τ) i ω
          then (1 : ℝ) else 0) * inst.usage (S.stageTime hr τ) i j k ω) *
        ((if inst.arrival (S.stageTime hr τ) ω = j then (1 : ℝ) else 0) *
          (if actHist ω τ = k then (1 : ℝ) else 0)) := by
  classical
  ext ω
  rw [stageY_def, Finset.sum_eq_single (inst.arrival (S.stageTime hr τ) ω)]
  · rw [Finset.sum_eq_single (actHist ω τ)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma measurable_stageY [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {r : ℕ} (hr : r < S.l) {actHist : Ω → Fin (S.stageLen r) → K}
    (i : Ic) (τ t₀ : Fin (S.stageLen r))
    (hact : ∀ k : K, Measurable (fun ω ↦ if actHist ω τ = k then (1 : ℝ) else 0)) :
    Measurable (fun ω ↦ stageY inst S hr (actHist ω) i τ t₀ ω) := by
  classical
  rw [stageY_eq_sum]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact ((Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas _ i))
      measurable_const measurable_const).mul (inst.usage_meas _ i j k)).mul
    ((Measurable.ite ((inst.arrival_meas _) (measurableSet_singleton j))
      measurable_const measurable_const).mul (hact k))

lemma measurable_stageY_blockSigma [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l)
    {B : Set (Fin M.T × AtomKind)} {actHist : Ω → Fin (S.stageLen r) → K}
    (i : Ic) (τ t₀ : Fin (S.stageLen r))
    (harr_mem : (S.stageTime hr τ, AtomKind.arrival) ∈ B)
    (hdur_mem : (S.stageTime hr τ, AtomKind.duration) ∈ B)
    (hpay_mem : (S.stageTime hr τ, AtomKind.payoff) ∈ B)
    (hact : ∀ k : K, Measurable[blockSigma (atomBlock inst coin) B]
      (fun ω ↦ if actHist ω τ = k then (1 : ℝ) else 0)) :
    Measurable[blockSigma (atomBlock inst coin) B]
      (fun ω ↦ stageY inst S hr (actHist ω) i τ t₀ ω) := by
  classical
  rw [stageY_eq_sum]
  refine measurable_finset_sum_of Finset.univ fun j _ ↦
    measurable_finset_sum_of Finset.univ fun k _ ↦ ?_
  exact measurable_mul_of
    (measurable_mul_of
      (measurable_ite_of
        ((measurable_duration_blockSigma inst coin hdur_mem i) measurableSet_Ici)
        (measurable_const_of _ 1) (measurable_const_of _ 0))
      (measurable_usage_blockSigma inst coin hpay_mem i j k))
    (measurable_mul_of
      (measurable_ite_of
        ((measurable_arrival_blockSigma inst coin harr_mem) (measurableSet_singleton j))
        (measurable_const_of _ 1) (measurable_const_of _ 0))
      (hact k))

private lemma stageA_eq_sum [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {r : ℕ} (hr : r < S.l) (actHist : Ω → Fin (S.stageLen r) → K)
    (i : Ic) (τ : Fin (S.stageLen r)) :
    (fun ω ↦ stageA inst S hr (actHist ω) i τ ω) =
      let _ : DecidableEq J := Classical.decEq J
      fun ω ↦ ∑ j : J, ∑ k : K,
        inst.usage (S.stageTime hr τ) i j k ω *
        ((if inst.arrival (S.stageTime hr τ) ω = j then (1 : ℝ) else 0) *
          (if actHist ω τ = k then (1 : ℝ) else 0)) := by
  classical
  ext ω
  rw [stageA_def, Finset.sum_eq_single (inst.arrival (S.stageTime hr τ) ω)]
  · rw [Finset.sum_eq_single (actHist ω τ)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma measurable_stageA [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {r : ℕ} (hr : r < S.l) {actHist : Ω → Fin (S.stageLen r) → K}
    (i : Ic) (τ : Fin (S.stageLen r))
    (hact : ∀ k : K, Measurable (fun ω ↦ if actHist ω τ = k then (1 : ℝ) else 0)) :
    Measurable (fun ω ↦ stageA inst S hr (actHist ω) i τ ω) := by
  classical
  rw [stageA_eq_sum]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact (inst.usage_meas _ i j k).mul
    ((Measurable.ite ((inst.arrival_meas _) (measurableSet_singleton j))
      measurable_const measurable_const).mul (hact k))

lemma measurable_stageA_blockSigma [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l)
    {B : Set (Fin M.T × AtomKind)} {actHist : Ω → Fin (S.stageLen r) → K}
    (i : Ic) (τ : Fin (S.stageLen r))
    (harr_mem : (S.stageTime hr τ, AtomKind.arrival) ∈ B)
    (hpay_mem : (S.stageTime hr τ, AtomKind.payoff) ∈ B)
    (hact : ∀ k : K, Measurable[blockSigma (atomBlock inst coin) B]
      (fun ω ↦ if actHist ω τ = k then (1 : ℝ) else 0)) :
    Measurable[blockSigma (atomBlock inst coin) B]
      (fun ω ↦ stageA inst S hr (actHist ω) i τ ω) := by
  classical
  rw [stageA_eq_sum]
  refine measurable_finset_sum_of Finset.univ fun j _ ↦
    measurable_finset_sum_of Finset.univ fun k _ ↦ ?_
  exact measurable_mul_of
    (measurable_usage_blockSigma inst coin hpay_mem i j k)
    (measurable_mul_of
      (measurable_ite_of
        ((measurable_arrival_blockSigma inst coin harr_mem) (measurableSet_singleton j))
        (measurable_const_of _ 1) (measurable_const_of _ 0))
      (hact k))

private lemma stageZ_eq_sum [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {r : ℕ} (hr : r < S.l) (actHist : Ω → Fin (S.stageLen r) → K)
    (i : Ir) (τ : Fin (S.stageLen r)) :
    (fun ω ↦ stageZ inst S hr (actHist ω) i τ ω) =
      let _ : DecidableEq J := Classical.decEq J
      fun ω ↦ ∑ j : J, ∑ k : K,
        inst.reward (S.stageTime hr τ) i j k ω *
        ((if inst.arrival (S.stageTime hr τ) ω = j then (1 : ℝ) else 0) *
          (if actHist ω τ = k then (1 : ℝ) else 0)) := by
  classical
  ext ω
  rw [stageZ_def, Finset.sum_eq_single (inst.arrival (S.stageTime hr τ) ω)]
  · rw [Finset.sum_eq_single (actHist ω τ)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Ne.symm hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma measurable_stageZ [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {r : ℕ} (hr : r < S.l) {actHist : Ω → Fin (S.stageLen r) → K}
    (i : Ir) (τ : Fin (S.stageLen r))
    (hact : ∀ k : K, Measurable (fun ω ↦ if actHist ω τ = k then (1 : ℝ) else 0)) :
    Measurable (fun ω ↦ stageZ inst S hr (actHist ω) i τ ω) := by
  classical
  rw [stageZ_eq_sum]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact (inst.reward_meas _ i j k).mul
    ((Measurable.ite ((inst.arrival_meas _) (measurableSet_singleton j))
      measurable_const measurable_const).mul (hact k))

lemma measurable_stageZ_blockSigma [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l)
    {B : Set (Fin M.T × AtomKind)} {actHist : Ω → Fin (S.stageLen r) → K}
    (i : Ir) (τ : Fin (S.stageLen r))
    (harr_mem : (S.stageTime hr τ, AtomKind.arrival) ∈ B)
    (hpay_mem : (S.stageTime hr τ, AtomKind.payoff) ∈ B)
    (hact : ∀ k : K, Measurable[blockSigma (atomBlock inst coin) B]
      (fun ω ↦ if actHist ω τ = k then (1 : ℝ) else 0)) :
    Measurable[blockSigma (atomBlock inst coin) B]
      (fun ω ↦ stageZ inst S hr (actHist ω) i τ ω) := by
  classical
  rw [stageZ_eq_sum]
  refine measurable_finset_sum_of Finset.univ fun j _ ↦
    measurable_finset_sum_of Finset.univ fun k _ ↦ ?_
  exact measurable_mul_of
    (measurable_reward_blockSigma inst coin hpay_mem i j k)
    (measurable_mul_of
      (measurable_ite_of
        ((measurable_arrival_blockSigma inst coin harr_mem) (measurableSet_singleton j))
        (measurable_const_of _ 1) (measurable_const_of _ 0))
      (hact k))

lemma phiWeight_bound (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (δ γ : ℝ) (hγ0 : 0 ≤ γ) (i : Ic) (r s t₀ : ℕ) {histProd : ℝ}
    (hhist : 0 ≤ histProd ∧ histProd ≤ (1 + S.eps) ^ (S.stageLen r)) :
    0 ≤ phiWeight M S δ γ i s t₀ histProd ∧
    phiWeight M S δ γ i s t₀ histProd ≤
      (S.eps * γ / (M.c i * (1 + S.eps) ^ (γ - δ))) *
        (1 + S.eps) ^ (S.stageLen r) *
        ∏ τ ∈ Finset.Ico (s + 1) (t₀ + 1),
          (1 + S.eps * (γ * M.tailProb i (t₀ - τ + 1) / (M.d i * (1 + S.eps)))) := by
  refine ⟨phiWeight_nonneg M S δ γ hγ0 i s t₀ hhist.1, ?_⟩
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  have hci : 0 < M.c i := M.hc_pos i
  rw [phiWeight_def]
  have h1 : 0 ≤ S.eps * γ / (M.c i * (1 + S.eps) ^ (γ - δ)) :=
    div_nonneg (mul_nonneg S.eps_pos.le hγ0) (mul_nonneg hci.le (Real.rpow_nonneg h1eps.le _))
  have h3 : 0 ≤ ∏ τ ∈ Finset.Ico (s + 1) (t₀ + 1),
      (1 + S.eps * (γ * M.tailProb i (t₀ - τ + 1) / (M.d i * (1 + S.eps)))) := by
    refine Finset.prod_nonneg fun τ _ ↦ ?_
    have : 0 ≤ S.eps * (γ * M.tailProb i (t₀ - τ + 1) / (M.d i * (1 + S.eps))) :=
      mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
        (mul_nonneg (M.hd_pos i).le h1eps.le))
    linarith only [this]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhist.2 h1) h3

lemma psiWeight_abs_le (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (dBar r : ℕ) {ez lam : ℝ} (hez0 : 0 ≤ ez) (hez1 : ez ≤ 1 / 2)
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ M.wMax) (s : ℕ) {cumZ : ℝ}
    (hcumZ0 : 0 ≤ cumZ) :
    |psiWeight M S dBar r ez lam s cumZ| ≤
      (1 / 2) / (M.wMax * (1 / 2 : ℝ) ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps))) := by
  have h1ez : 0 < 1 - ez := by linarith only [hez1]
  have h1ez_ge : (1 / 2 : ℝ) ≤ 1 - ez := by linarith only [hez1]
  have h1ez_le : 1 - ez ≤ 1 := by linarith only [hez0]
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  have hwMax : 0 < M.wMax := M.hwMax
  rw [abs_of_nonpos (psiWeight_nonpos M S dBar r hez0 hez1 hlam0 hlam_le s cumZ), psiWeight_def]
  have hneg : -( -(ez / (M.wMax * (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
      (M.wMax * (1 + S.eps))))) *
      (1 - ez) ^ (cumZ / M.wMax) *
      ∏ _τ ∈ Finset.Ico (s + 1) (S.stageLen r - dBar),
        (1 - ez * (lam / (M.wMax * (1 + S.eps))))) =
      (ez / (M.wMax * (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
        (M.wMax * (1 + S.eps))))) *
      (1 - ez) ^ (cumZ / M.wMax) *
      ∏ _τ ∈ Finset.Ico (s + 1) (S.stageLen r - dBar),
        (1 - ez * (lam / (M.wMax * (1 + S.eps)))) := by ring
  rw [hneg]
  have hsec_le1 : (1 - ez) ^ (cumZ / M.wMax) ≤ 1 :=
    Real.rpow_le_one h1ez.le h1ez_le (div_nonneg hcumZ0 hwMax.le)
  have hfrac : lam / (M.wMax * (1 + S.eps)) ≤ 1 := by
    rw [div_le_one (mul_pos hwMax h1eps)]
    nlinarith only [S.eps_pos, hlam_le, hwMax]
  have hhmul : ez * (lam / (M.wMax * (1 + S.eps))) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hfrac hez0).trans (by linarith only [hez1])
  have hprod_nn : 0 ≤ ∏ _τ ∈ Finset.Ico (s + 1) (S.stageLen r - dBar),
      (1 - ez * (lam / (M.wMax * (1 + S.eps)))) :=
    Finset.prod_nonneg fun _ _ ↦ by linarith only [hhmul]
  have hthird_le1 : ∏ _τ ∈ Finset.Ico (s + 1) (S.stageLen r - dBar),
      (1 - ez * (lam / (M.wMax * (1 + S.eps)))) ≤ 1 :=
    finset_prod_le_one_of_nonneg _
      (fun _ _ ↦ by linarith only [hhmul])
      (fun _ _ ↦ by
        have : 0 ≤ ez * (lam / (M.wMax * (1 + S.eps))) :=
          mul_nonneg hez0 (div_nonneg hlam0 (mul_nonneg hwMax.le h1eps.le))
        linarith only [this])
  have hexp_le : (1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
      (M.wMax * (1 + S.eps)) ≤ ((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps) := by
    rw [div_le_div_iff₀ (mul_pos hwMax h1eps) h1eps]
    have h1 : (1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam ≤
        1 * ((S.stageLen r - dBar : ℕ) : ℝ) * M.wMax := by
      gcongr
    nlinarith only [S.eps_pos, h1]
  have hrpow_ge : (1 / 2 : ℝ) ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps)) ≤
      (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
        (M.wMax * (1 + S.eps))) :=
    (Real.rpow_le_rpow (by norm_num) h1ez_ge (div_nonneg (Nat.cast_nonneg _) h1eps.le)).trans
      (Real.rpow_le_rpow_of_exponent_ge h1ez h1ez_le hexp_le)
  have hfirst_le : ez / (M.wMax * (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
      (M.wMax * (1 + S.eps)))) ≤
      (1 / 2) / (M.wMax * (1 / 2 : ℝ) ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps))) :=
    div_le_div₀ (by norm_num) hez1
      (mul_pos hwMax (Real.rpow_pos_of_pos (by norm_num) _))
      (mul_le_mul_of_nonneg_left hrpow_ge hwMax.le)
  have hfirst_nn : 0 ≤ ez / (M.wMax * (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) *
      lam / (M.wMax * (1 + S.eps)))) :=
    div_nonneg hez0 (mul_nonneg hwMax.le (Real.rpow_nonneg h1ez.le _))
  calc (ez / (M.wMax * (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
        (M.wMax * (1 + S.eps))))) *
        (1 - ez) ^ (cumZ / M.wMax) *
        ∏ _τ ∈ Finset.Ico (s + 1) (S.stageLen r - dBar),
          (1 - ez * (lam / (M.wMax * (1 + S.eps))))
      ≤ (ez / (M.wMax * (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
          (M.wMax * (1 + S.eps))))) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsec_le1 hfirst_nn) hthird_le1 hprod_nn
          (mul_nonneg hfirst_nn zero_le_one)
    _ ≤ (1 / 2) / (M.wMax * (1 / 2 : ℝ) ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps))) := by
        linarith only [hfirst_le]

lemma resPotentialTerm_bound
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ : ℝ) (hγ0 : 0 ≤ γ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (i : Ic) (t₀ : Fin (S.stageLen r)) (ω : Ω) :
    0 ≤ resPotentialTerm inst S δ γ hr actHist s i t₀ ω ∧
    resPotentialTerm inst S δ γ hr actHist s i t₀ ω ≤
      (1 + S.eps) ^ (δ - γ) *
        (1 + S.eps) ^ ((γ / M.c i) * ((S.stageLen r : ℝ) * M.aMax)) *
        ∏ τ ∈ Finset.Ico s (t₀.val + 1),
          (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps)))) := by
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  have hci : 0 < M.c i := M.hc_pos i
  rw [resPotentialTerm_def]
  have hprod_nn : 0 ≤ ∏ τ ∈ Finset.Ico s (t₀.val + 1),
      (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps)))) := by
    refine Finset.prod_nonneg fun τ _ ↦ ?_
    have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) :=
      mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
        (mul_nonneg (M.hd_pos i).le h1eps.le))
    linarith only [this]
  refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg h1eps.le _) (Real.rpow_nonneg h1eps.le _))
    hprod_nn, ?_⟩
  have hsum_le :
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val),
        stageY inst S hr actHist i τ t₀ ω ≤ (S.stageLen r : ℝ) * M.aMax := by
    calc _ ≤ ∑ _τ ∈ Finset.univ.filter
            (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val), M.aMax := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          rw [stageY_def]; split_ifs
          · exact (inst.usage_bounds _ i _ _ ω).2
          · exact M.haMax.le
      _ ≤ (S.stageLen r : ℝ) * M.aMax := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ M.haMax.le
          have hcard : (Finset.univ.filter
              (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val)).card ≤
              S.stageLen r := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
          exact_mod_cast hcard
  have hrpow_le : (1 + S.eps) ^ ((γ / M.c i) *
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val),
        stageY inst S hr actHist i τ t₀ ω) ≤
      (1 + S.eps) ^ ((γ / M.c i) * ((S.stageLen r : ℝ) * M.aMax)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [S.eps_pos])
      (mul_le_mul_of_nonneg_left hsum_le (div_nonneg hγ0 hci.le))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg h1eps.le _)) hprod_nn

lemma causalResPotentialTerm_bound
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ : ℝ) (hγ0 : 0 ≤ γ) (hγ_cap : ∀ i' : Ic, γ ≤ M.c i' / M.aMax)
    {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) (i : Ic) (t₀ : Fin (S.stageLen r)) (ω : Ω) :
    0 ≤ causalResPotentialTerm inst S δ γ hr actHist s i t₀ ω ∧
    causalResPotentialTerm inst S δ γ hr actHist s i t₀ ω ≤
      (1 + S.eps) ^ (δ - γ) * (1 + S.eps) ^ (S.stageLen r) *
        ∏ τ ∈ Finset.Ico s (t₀.val + 1),
          (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps)))) := by
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  rw [causalResPotentialTerm_def]
  have hprod_nn : 0 ≤ ∏ τ ∈ Finset.Ico s (t₀.val + 1),
      (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps)))) := by
    refine Finset.prod_nonneg fun τ _ ↦ ?_
    have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) :=
      mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
        (mul_nonneg (M.hd_pos i).le h1eps.le))
    linarith only [this]
  have hhist_nn := stageHistProd_nonneg inst S hγ0 hr actHist s i t₀.val ω
  have hhist_le := stageHistProd_le inst S hγ0 hγ_cap hr actHist s i t₀.val ω
  refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg h1eps.le _) hhist_nn) hprod_nn, ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hhist_le (Real.rpow_nonneg h1eps.le _)) hprod_nn

lemma rewPotentialTerm_bound
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (η : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (s : ℕ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ M.wMax) (i : Ir) (ω : Ω) :
    0 ≤ rewPotentialTerm inst S η dBar hr actHist s lam i ω ∧
    rewPotentialTerm inst S η dBar hr actHist s lam i ω ≤
      2 ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps)) := by
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  have hwMax : 0 < M.wMax := M.hwMax
  rw [rewPotentialTerm_def]
  dsimp only
  set ez := epsZEff M S η r lam
  have hez0 : 0 ≤ ez := epsZEff_nonneg M S η r lam
  have hez1 : ez ≤ 1 / 2 := epsZEff_le_half M S η r lam
  have h1ez : 0 < 1 - ez := by linarith only [hez1]
  have h1ez_ge : (1 / 2 : ℝ) ≤ 1 - ez := by linarith only [hez1]
  have h1ez_le : 1 - ez ≤ 1 := by linarith only [hez0]
  have hsum_nn : 0 ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s),
      stageZ inst S hr actHist i τ ω :=
    Finset.sum_nonneg fun τ _ ↦ by rw [stageZ_def]; exact (inst.reward_bounds _ i _ _ ω).1
  have hfrac : lam / (M.wMax * (1 + S.eps)) ≤ 1 := by
    rw [div_le_one (mul_pos hwMax h1eps)]
    nlinarith only [S.eps_pos, hlam_le, hwMax]
  have hhmul : ez * (lam / (M.wMax * (1 + S.eps))) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hfrac hez0).trans (by linarith only [hez1])
  have hprod_nn : 0 ≤ ∏ _τ ∈ Finset.Ico s (S.stageLen r - dBar),
      (1 - ez * (lam / (M.wMax * (1 + S.eps)))) :=
    Finset.prod_nonneg fun _ _ ↦ by linarith only [hhmul]
  refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg h1ez.le _) (Real.rpow_nonneg h1ez.le _))
    hprod_nn, ?_⟩
  have hsec_le1 : (1 - ez) ^ ((1 / M.wMax) *
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s),
        stageZ inst S hr actHist i τ ω) ≤ 1 :=
    Real.rpow_le_one h1ez.le h1ez_le (mul_nonneg (div_nonneg zero_le_one hwMax.le) hsum_nn)
  have hthird_le1 : ∏ _τ ∈ Finset.Ico s (S.stageLen r - dBar),
      (1 - ez * (lam / (M.wMax * (1 + S.eps)))) ≤ 1 :=
    finset_prod_le_one_of_nonneg _
      (fun _ _ ↦ by linarith only [hhmul])
      (fun _ _ ↦ by
        have : 0 ≤ ez * (lam / (M.wMax * (1 + S.eps))) :=
          mul_nonneg hez0 (div_nonneg hlam0 (mul_nonneg hwMax.le h1eps.le))
        linarith only [this])
  have hexp_le : (1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
      (M.wMax * (1 + S.eps)) ≤ ((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps) := by
    rw [div_le_div_iff₀ (mul_pos hwMax h1eps) h1eps]
    have h1 : (1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam ≤
        1 * ((S.stageLen r - dBar : ℕ) : ℝ) * M.wMax := by
      gcongr
    nlinarith only [S.eps_pos, h1]
  have hfirst_le : (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
      (M.wMax * (1 + S.eps)))) ≤
      2 ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps)) := by
    rw [Real.rpow_neg h1ez.le]
    have hlow : (1 / 2 : ℝ) ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps)) ≤
        (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
          (M.wMax * (1 + S.eps))) :=
      (Real.rpow_le_rpow (by norm_num) h1ez_ge (div_nonneg (Nat.cast_nonneg _) h1eps.le)).trans
        (Real.rpow_le_rpow_of_exponent_ge h1ez h1ez_le hexp_le)
    have hpos_low : 0 < (1 / 2 : ℝ) ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hinv_le := inv_anti₀ hpos_low hlow
    have htwo : ((1 / 2 : ℝ) ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps)))⁻¹ =
        2 ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps)) := by
      rw [one_div, Real.inv_rpow (by norm_num), inv_inv]
    linarith only [hinv_le, htwo]
  calc (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
        (M.wMax * (1 + S.eps)))) *
        (1 - ez) ^ ((1 / M.wMax) *
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s),
            stageZ inst S hr actHist i τ ω) *
        ∏ _τ ∈ Finset.Ico s (S.stageLen r - dBar),
          (1 - ez * (lam / (M.wMax * (1 + S.eps))))
      ≤ (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
          (M.wMax * (1 + S.eps)))) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsec_le1 (Real.rpow_nonneg h1ez.le _))
          hthird_le1 hprod_nn (mul_nonneg (Real.rpow_nonneg h1ez.le _) zero_le_one)
    _ ≤ 2 ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps)) := by linarith only [hfirst_le]

lemma integrable_restrictedHybridPotential [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {δ γ η : ℝ} (hγ0 : 0 ≤ γ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    {goodSet : Set Ω} (hgood_meas : MeasurableSet goodSet)
    {actHist : Ω → Fin (S.stageLen r) → K}
    (hact : ∀ (τ : Fin (S.stageLen r)) (k : K),
      Measurable (fun ω ↦ if actHist ω τ = k then (1 : ℝ) else 0))
    {lamFn : Ω → ℝ} (hlam : Measurable lamFn)
    (hgood_lam : ∀ ω ∈ goodSet, 0 ≤ lamFn ω ∧ lamFn ω ≤ M.wMax) (step : ℕ) :
    Integrable (goodSet.indicator (fun ω ↦
      (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        resPotentialTerm inst S δ γ hr (actHist ω) step i t₀ ω) +
      (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actHist ω) step (lamFn ω) i ω))) P := by
  have _ : IsProbabilityMeasure P := inst.hP
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  let B_res : ℝ := ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
    (1 + S.eps) ^ (δ - γ) *
      (1 + S.eps) ^ ((γ / M.c i) * ((S.stageLen r : ℝ) * M.aMax)) *
      ∏ τ ∈ Finset.Ico step (t₀.val + 1),
        (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))
  let B_rew : ℝ := ∑ _i : Ir, 2 ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps))
  refine Integrable.of_mem_Icc 0 (B_res + B_rew) ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
  · have hmeas : Measurable (fun ω ↦
        (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
          resPotentialTerm inst S δ γ hr (actHist ω) step i t₀ ω) +
        (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actHist ω) step (lamFn ω) i ω)) := by
      refine Measurable.add ?_ ?_
      · refine Finset.measurable_sum _ fun t₀ _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
        simp only [resPotentialTerm_def]
        refine (measurable_const.mul (measurable_const.pow (measurable_const.mul
          (Finset.measurable_sum _ fun τ _ ↦ ?_)))).mul_const _
        exact measurable_stageY inst S hr i τ t₀ (hact τ)
      · refine Finset.measurable_sum _ fun i _ ↦ ?_
        simp only [rewPotentialTerm_def]
        have hez := measurable_epsZEff_of M S η r hlam
        have hZ : Measurable (fun ω ↦ ∑ τ ∈ Finset.univ.filter
            (fun τ : Fin (S.stageLen r) ↦ τ.val < step), stageZ inst S hr (actHist ω) i τ ω) :=
          Finset.measurable_sum _ fun τ _ ↦ measurable_stageZ inst S hr i τ (hact τ)
        refine Measurable.mul ?_ ?_
        · refine Measurable.mul ?_ ((measurable_const.sub hez).pow (measurable_const.mul hZ))
          exact (measurable_const.sub hez).pow
            ((((measurable_const.sub hez).mul_const _).mul hlam).div_const _).neg
        · refine Finset.measurable_prod _ fun _ _ ↦ ?_
          exact measurable_const.sub (hez.mul (hlam.div_const _))
    exact (hmeas.indicator hgood_meas).aemeasurable
  · by_cases hω : ω ∈ goodSet
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hlam0, hlam_le⟩ := hgood_lam ω hω
      have hres := fun t₀ i ↦ resPotentialTerm_bound inst S δ γ hγ0 hr (actHist ω) step i t₀ ω
      have hrew := fun i ↦
        rewPotentialTerm_bound inst S η dBar hr (actHist ω) step hlam0 hlam_le i ω
      exact ⟨add_nonneg (Finset.sum_nonneg fun t₀ _ ↦ Finset.sum_nonneg fun i _ ↦ (hres t₀ i).1)
          (Finset.sum_nonneg fun i _ ↦ (hrew i).1),
        add_le_add (Finset.sum_le_sum fun t₀ _ ↦ Finset.sum_le_sum fun i _ ↦ (hres t₀ i).2)
          (Finset.sum_le_sum fun i _ ↦ (hrew i).2)⟩
    · rw [Set.indicator_of_notMem hω]
      have hB_nn : 0 ≤ B_res + B_rew := by
        dsimp only [B_res, B_rew]
        refine add_nonneg (Finset.sum_nonneg fun t₀ _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by norm_num) _)
        refine mul_nonneg (mul_nonneg (Real.rpow_nonneg h1eps.le _) (Real.rpow_nonneg h1eps.le _))
          (Finset.prod_nonneg fun τ _ ↦ ?_)
        have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) :=
          mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
            (mul_nonneg (M.hd_pos i).le h1eps.le))
        linarith only [this]
      exact ⟨le_rfl, hB_nn⟩

lemma integrable_causalRestrictedHybridPotential [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {δ γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ_cap : ∀ i' : Ic, γ ≤ M.c i' / M.aMax)
    (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    {goodSet : Set Ω} (hgood_meas : MeasurableSet goodSet)
    {actHist : Ω → Fin (S.stageLen r) → K}
    (hact : ∀ (τ : Fin (S.stageLen r)) (k : K),
      Measurable (fun ω ↦ if actHist ω τ = k then (1 : ℝ) else 0))
    {lamFn : Ω → ℝ} (hlam : Measurable lamFn)
    (hgood_lam : ∀ ω ∈ goodSet, 0 ≤ lamFn ω ∧ lamFn ω ≤ M.wMax) (step : ℕ) :
    Integrable (goodSet.indicator (fun ω ↦
      (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        causalResPotentialTerm inst S δ γ hr (actHist ω) step i t₀ ω) +
      (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actHist ω) step (lamFn ω) i ω))) P := by
  have _ : IsProbabilityMeasure P := inst.hP
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  let B_res : ℝ := ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
    (1 + S.eps) ^ (δ - γ) * (1 + S.eps) ^ (S.stageLen r) *
      ∏ τ ∈ Finset.Ico step (t₀.val + 1),
        (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))
  let B_rew : ℝ := ∑ _i : Ir, 2 ^ (((S.stageLen r - dBar : ℕ) : ℝ) / (1 + S.eps))
  refine Integrable.of_mem_Icc 0 (B_res + B_rew) ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
  · have hmeas : Measurable (fun ω ↦
        (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
          causalResPotentialTerm inst S δ γ hr (actHist ω) step i t₀ ω) +
        (∑ i : Ir, rewPotentialTerm inst S η dBar hr (actHist ω) step (lamFn ω) i ω)) := by
      refine Measurable.add ?_ ?_
      · refine Finset.measurable_sum _ fun t₀ _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
        simp only [causalResPotentialTerm_def, stageHistProd_def, mgfFactor_def]
        refine (measurable_const.mul (Finset.measurable_prod _ fun τ _ ↦ ?_)).mul_const _
        exact measurable_const.add (measurable_const.mul
          ((measurable_const.pow (measurable_const.mul
            (measurable_stageA inst S hr i τ (hact τ)))).sub measurable_const))
      · refine Finset.measurable_sum _ fun i _ ↦ ?_
        simp only [rewPotentialTerm_def]
        have hez := measurable_epsZEff_of M S η r hlam
        have hZ : Measurable (fun ω ↦ ∑ τ ∈ Finset.univ.filter
            (fun τ : Fin (S.stageLen r) ↦ τ.val < step), stageZ inst S hr (actHist ω) i τ ω) :=
          Finset.measurable_sum _ fun τ _ ↦ measurable_stageZ inst S hr i τ (hact τ)
        refine Measurable.mul ?_ ?_
        · refine Measurable.mul ?_ ((measurable_const.sub hez).pow (measurable_const.mul hZ))
          exact (measurable_const.sub hez).pow
            ((((measurable_const.sub hez).mul_const _).mul hlam).div_const _).neg
        · refine Finset.measurable_prod _ fun _ _ ↦ ?_
          exact measurable_const.sub (hez.mul (hlam.div_const _))
    exact (hmeas.indicator hgood_meas).aemeasurable
  · by_cases hω : ω ∈ goodSet
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hlam0, hlam_le⟩ := hgood_lam ω hω
      have hres := fun t₀ i ↦
        causalResPotentialTerm_bound inst S δ γ hγ0 hγ_cap hr (actHist ω) step i t₀ ω
      have hrew := fun i ↦
        rewPotentialTerm_bound inst S η dBar hr (actHist ω) step hlam0 hlam_le i ω
      exact ⟨add_nonneg (Finset.sum_nonneg fun t₀ _ ↦ Finset.sum_nonneg fun i _ ↦ (hres t₀ i).1)
          (Finset.sum_nonneg fun i _ ↦ (hrew i).1),
        add_le_add (Finset.sum_le_sum fun t₀ _ ↦ Finset.sum_le_sum fun i _ ↦ (hres t₀ i).2)
          (Finset.sum_le_sum fun i _ ↦ (hrew i).2)⟩
    · rw [Set.indicator_of_notMem hω]
      have hB_nn : 0 ≤ B_res + B_rew := by
        dsimp only [B_res, B_rew]
        refine add_nonneg (Finset.sum_nonneg fun t₀ _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by norm_num) _)
        refine mul_nonneg (mul_nonneg (Real.rpow_nonneg h1eps.le _) (pow_nonneg h1eps.le _))
          (Finset.prod_nonneg fun τ _ ↦ ?_)
        have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) :=
          mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
            (mul_nonneg (M.hd_pos i).le h1eps.le))
        linarith only [this]
      exact ⟨le_rfl, hB_nn⟩

/-! ### Single-Step Drift Definitions & Conditional Expectation Comparison -/

/-- Realized single-step linearized potential drift for stage `r`, step `s`, action `k`,
given historical conditional-MGF products `histProd` and cumulative rewards `cumZ`. -/
noncomputable def adaptiveStepDrift
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar r s : ℕ) (t : Fin M.T)
    (lam : ℝ) (histProd : Ic → ℕ → ℝ) (cumZ : Ir → ℝ) (k : K) (ω : Ω) : ℝ :=
  (∑ t₀ ∈ Finset.Ico s (S.stageLen r), ∑ i : Ic,
    (inst.usage t i (inst.arrival t ω) k ω * M.tailProb i (t₀ - s + 1) -
      (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀ - s + 1)) *
    phiWeight M S δ γ i s t₀ (histProd i t₀)) +
  (∑ i : Ir,
    (inst.reward t i (inst.arrival t ω) k ω - lam / (1 + S.eps)) *
    psiWeight M S dBar r (epsZEff M S η r lam) lam s (cumZ i))

theorem adaptiveStepDrift_def
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar r s : ℕ) (t : Fin M.T)
    (lam : ℝ) (histProd : Ic → ℕ → ℝ) (cumZ : Ir → ℝ) (k : K) (ω : Ω) :
    adaptiveStepDrift inst S δ γ η dBar r s t lam histProd cumZ k ω =
      (∑ t₀ ∈ Finset.Ico s (S.stageLen r), ∑ i : Ic,
        (inst.usage t i (inst.arrival t ω) k ω * M.tailProb i (t₀ - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀ - s + 1)) *
        phiWeight M S δ γ i s t₀ (histProd i t₀)) +
      (∑ i : Ir,
        (inst.reward t i (inst.arrival t ω) k ω - lam / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r lam) lam s (cumZ i)) := by rfl

/-- Outcome-averaged single-step linearized potential drift at stage `r`, step `s`, action `k`. -/
noncomputable def adaptiveStepMeanDrift
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar r s : ℕ) (t : Fin M.T)
    (lam : ℝ) (histProd : Ic → ℕ → ℝ) (cumZ : Ir → ℝ) (k : K) (ω : Ω) : ℝ :=
  (∑ t₀ ∈ Finset.Ico s (S.stageLen r), ∑ i : Ic,
    (M.a i (inst.arrival t ω) k * M.tailProb i (t₀ - s + 1) -
      (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀ - s + 1)) *
    phiWeight M S δ γ i s t₀ (histProd i t₀)) +
  (∑ i : Ir,
    (M.w i (inst.arrival t ω) k - lam / (1 + S.eps)) *
    psiWeight M S dBar r (epsZEff M S η r lam) lam s (cumZ i))

theorem adaptiveStepMeanDrift_def
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar r s : ℕ) (t : Fin M.T)
    (lam : ℝ) (histProd : Ic → ℕ → ℝ) (cumZ : Ir → ℝ) (k : K) (ω : Ω) :
    adaptiveStepMeanDrift inst S δ γ η dBar r s t lam histProd cumZ k ω =
      (∑ t₀ ∈ Finset.Ico s (S.stageLen r), ∑ i : Ic,
        (M.a i (inst.arrival t ω) k * M.tailProb i (t₀ - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀ - s + 1)) *
        phiWeight M S δ γ i s t₀ (histProd i t₀)) +
      (∑ i : Ir,
        (M.w i (inst.arrival t ω) k - lam / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r lam) lam s (cumZ i)) := by rfl

private lemma indicator_mul_eq_sum_jk [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (goodSet : Set Ω)
    (t : Fin M.T) (act : Ω → K) (f : J → K → Ω → ℝ) (w : Ω → ℝ) (ω : Ω) :
    goodSet.indicator (fun ω ↦ f (inst.arrival t ω) (act ω) ω * w ω) ω =
      ∑ j : J, ∑ k : K,
        goodSet.indicator (fun ω ↦
          (if inst.arrival t ω = j then (1 : ℝ) else 0) *
          (if act ω = k then (1 : ℝ) else 0) * w ω) ω * f j k ω := by
  by_cases hω : ω ∈ goodSet
  · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (inst.arrival t ω)]
    · rw [Finset.sum_eq_single (act ω)]
      · rw [Set.indicator_of_mem hω]; simp [mul_comm]
      · intro k _ hk; rw [Set.indicator_of_mem hω, ite_eq_right_of_eq_false _ _ (eq_false hk.symm)]
        ring
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Set.indicator_of_mem hω, ite_eq_right_of_eq_false _ _ (eq_false hj.symm)]
      ring
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Set.indicator_of_notMem hω]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Set.indicator_of_notMem hω, zero_mul]


lemma integral_arrival_staticAction_eq [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    {q : K → ℝ} (hq : IsProbDist q) (t : Fin M.T) (j : J) (k : K) :
    ∫ ω, (if inst.arrival t ω = j then (1 : ℝ) else 0) *
      (if staticAction M q (pIndep.coin t ω) = k then (1 : ℝ) else 0) ∂P = M.p j * q k := by
  let _ : IsProbabilityMeasure P := inst.hP
  have hm_a : Measurable[blockSigma (atomBlock inst pIndep.coin) ({(t, AtomKind.arrival)})]
      (fun ω ↦ if inst.arrival t ω = j then (1 : ℝ) else 0) :=
    Measurable.ite ((measurable_arrival_blockSigma inst pIndep.coin (Set.mem_singleton _))
      (measurableSet_singleton j)) measurable_const measurable_const
  have hm_c : Measurable[blockSigma (atomBlock inst pIndep.coin) ({(t, AtomKind.coin)})]
      (fun ω ↦ if staticAction M q (pIndep.coin t ω) = k then (1 : ℝ) else 0) :=
    (measurable_staticAction_eq_ind M q k).comp
      (measurable_coin_blockSigma inst pIndep.coin (Set.mem_singleton _))
  have hind := (indepFun_of_disjoint_blocks inst pIndep
    (by rw [Set.disjoint_singleton]; simp) hm_a hm_c).integral_mul_eq_mul_integral
    (hm_a.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).aestronglyMeasurable
    (hm_c.mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).aestronglyMeasurable
  rw [show (∫ ω, (if inst.arrival t ω = j then (1 : ℝ) else 0) *
      (if staticAction M q (pIndep.coin t ω) = k then (1 : ℝ) else 0) ∂P) =
      ∫ ω, ((fun ω ↦ if inst.arrival t ω = j then (1 : ℝ) else 0) *
        (fun ω ↦ if staticAction M q (pIndep.coin t ω) = k then (1 : ℝ) else 0)) ω ∂P from rfl,
    hind]
  have hms_a : MeasurableSet {ω | inst.arrival t ω = j} :=
    (inst.arrival_meas t) (measurableSet_singleton j)
  have ha_val : ∫ ω, (if inst.arrival t ω = j then (1 : ℝ) else 0) ∂P = M.p j := by
    rw [show (∫ ω, (if inst.arrival t ω = j then (1 : ℝ) else 0) ∂P) =
        ∫ ω, {ω | inst.arrival t ω = j}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
          simp [Set.indicator],
      integral_indicator_const (1 : ℝ) hms_a, smul_eq_mul, mul_one, inst.arrival_law t j]
  have hms_c : MeasurableSet {ω | staticAction M q (pIndep.coin t ω) = k} := by
    have heq : {ω | staticAction M q (pIndep.coin t ω) = k} =
        {ω | (if staticAction M q (pIndep.coin t ω) = k then (1 : ℝ) else 0) = 1} := by
      ext ω; simp
    rw [heq]
    exact ((measurable_staticAction_eq_ind M q k).comp (pIndep.coin_meas t))
      (measurableSet_singleton 1)
  have hc_val : ∫ ω, (if staticAction M q (pIndep.coin t ω) = k then (1 : ℝ) else 0) ∂P = q k := by
    rw [show (∫ ω, (if staticAction M q (pIndep.coin t ω) = k then (1 : ℝ) else 0) ∂P) =
        ∫ ω, {ω | staticAction M q (pIndep.coin t ω) = k}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
          simp [Set.indicator],
      integral_indicator_const (1 : ℝ) hms_c, smul_eq_mul, mul_one, prob_staticAction_eq pIndep hq]
  rw [ha_val, hc_val]

/-- Outcome-averaging identity on `goodSet`: integrating `adaptiveStepDrift` over `P` equals
integrating `adaptiveStepMeanDrift` when `act` is history-adapted. -/
lemma adaptiveStepDrift_integral_eq_mean [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) {δ γ η : ℝ} (hγ0 : 0 ≤ γ) (dBar : ℕ)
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
    (hgood_lam : ∀ ω ∈ goodSet, 0 ≤ lamFn ω ∧ lamFn ω ≤ M.wMax)
    {act : Ω → K}
    (hact_hist : ∀ k : K, Measurable[blockSigma (atomBlock inst pIndep.coin)
      (histBlockSet M.T (S.stageTime hr ⟨s, hs⟩))] (fun ω ↦ if act ω = k then (1 : ℝ) else 0)) :
    Integrable (goodSet.indicator (fun ω ↦
      adaptiveStepDrift inst S δ γ η dBar r s (S.stageTime hr ⟨s, hs⟩)
        (lamFn ω) (histProd ω) (cumZ ω) (act ω) ω)) P ∧
    Integrable (goodSet.indicator (fun ω ↦
      adaptiveStepMeanDrift inst S δ γ η dBar r s (S.stageTime hr ⟨s, hs⟩)
        (lamFn ω) (histProd ω) (cumZ ω) (act ω) ω)) P ∧
    ∫ ω, goodSet.indicator (fun ω ↦
      adaptiveStepDrift inst S δ γ η dBar r s (S.stageTime hr ⟨s, hs⟩)
        (lamFn ω) (histProd ω) (cumZ ω) (act ω) ω) ω ∂P =
    ∫ ω, goodSet.indicator (fun ω ↦
      adaptiveStepMeanDrift inst S δ γ η dBar r s (S.stageTime hr ⟨s, hs⟩)
        (lamFn ω) (histProd ω) (cumZ ω) (act ω) ω) ω ∂P := by
  classical
  let _ : IsProbabilityMeasure P := inst.hP
  let t := S.stageTime hr ⟨s, hs⟩
  have h1eps : 0 < 1 + S.eps := by linarith only [S.eps_pos]
  have hsub_hist := strictPastBlockSet_subset_histBlockSet M.T t
  have hgood_hist : MeasurableSet[blockSigma (atomBlock inst pIndep.coin)
      (histBlockSet M.T t)] goodSet := blockSigma_mono hsub_hist goodSet hgood_past
  have hm_arr : ∀ j : J, Measurable[blockSigma (atomBlock inst pIndep.coin)
      (histBlockSet M.T t)] (fun ω ↦ if inst.arrival t ω = j then (1 : ℝ) else 0) := fun j ↦
    Measurable.ite ((measurable_arrival_blockSigma inst pIndep.coin
      (by simp : (t, AtomKind.arrival) ∈ histBlockSet M.T t)) (measurableSet_singleton j))
      measurable_const measurable_const
  let coeffY : ℕ → Ic → J → K → Ω → ℝ := fun t₀ i j k ↦
    goodSet.indicator (fun ω ↦
      (if inst.arrival t ω = j then (1 : ℝ) else 0) * (if act ω = k then (1 : ℝ) else 0) *
      phiWeight M S δ γ i s t₀ (histProd ω i t₀))
  let coeffZ : Ir → J → K → Ω → ℝ := fun i j k ↦
    goodSet.indicator (fun ω ↦
      (if inst.arrival t ω = j then (1 : ℝ) else 0) * (if act ω = k then (1 : ℝ) else 0) *
      psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))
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
  have hcoeffY_meas : ∀ t₀ i j k, Measurable[blockSigma (atomBlock inst pIndep.coin)
      (histBlockSet M.T t)] (coeffY t₀ i j k) := fun t₀ i j k ↦
    (((hm_arr j).mul (hact_hist k)).mul (measurable_phiWeight_of M S δ γ i s t₀
      ((hhist_past i t₀).mono (blockSigma_mono hsub_hist) le_rfl))).indicator hgood_hist
  have hcoeffZ_meas : ∀ i j k, Measurable[blockSigma (atomBlock inst pIndep.coin)
      (histBlockSet M.T t)] (coeffZ i j k) := fun i j k ↦
    (((hm_arr j).mul (hact_hist k)).mul (measurable_psiWeight_of M S η dBar r s
      (hlam_past.mono (blockSigma_mono hsub_hist) le_rfl)
      ((hcumZ_past i).mono (blockSigma_mono hsub_hist) le_rfl))).indicator hgood_hist
  have hcoeffY_bd : ∀ (t₀ : Fin (S.stageLen r)) (i : Ic) (j : J) (k : K) (ω : Ω),
      coeffY t₀.val i j k ω ∈ Set.Icc 0 (C_phi t₀.val i) := by
    intro t₀ i j k ω
    dsimp only [coeffY]
    by_cases hω : ω ∈ goodSet
    · rw [Set.indicator_of_mem hω]
      have hphi := phiWeight_bound M S δ γ hγ0 i r s t₀.val (hhist_bd ω hω t₀ i)
      split_ifs
      · simp only [mul_one, one_mul]
        dsimp only [C_phi]
        exact hphi
      all_goals
        simp only [mul_zero, zero_mul]
        exact ⟨le_rfl, hCphi_nn t₀.val i⟩
    · rw [Set.indicator_of_notMem hω]; exact ⟨le_rfl, hCphi_nn t₀.val i⟩
  have hcoeffZ_bd : ∀ i j k ω, coeffZ i j k ω ∈ Set.Icc (-C_psi) C_psi := by
    intro i j k ω
    dsimp only [coeffZ]
    by_cases hω : ω ∈ goodSet
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hlam0, hlam_le⟩ := hgood_lam ω hω
      have habs := abs_le.mp (psiWeight_abs_le M S dBar r (epsZEff_nonneg M S η r (lamFn ω))
        (epsZEff_le_half M S η r (lamFn ω)) hlam0 hlam_le s (hcumZ_nn ω hω i))
      split_ifs
      · simp only [mul_one, one_mul]
        dsimp only [C_psi]
        exact habs
      all_goals
        simp only [mul_zero, zero_mul]
        exact ⟨by linarith only [hCpsi_nn], hCpsi_nn⟩
    · rw [Set.indicator_of_notMem hω]; exact ⟨by linarith only [hCpsi_nn], hCpsi_nn⟩
  have hcoeffY_int : ∀ (t₀ : Fin (S.stageLen r)) (i : Ic) (j : J) (k : K),
      Integrable (coeffY t₀.val i j k) P := fun t₀ i j k ↦
    Integrable.of_mem_Icc 0 (C_phi t₀.val i)
      ((hcoeffY_meas t₀.val i j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
        le_rfl).aemeasurable
      (Filter.Eventually.of_forall (hcoeffY_bd t₀ i j k))
  have hcoeffZ_int : ∀ i j k, Integrable (coeffZ i j k) P := fun i j k ↦
    Integrable.of_mem_Icc (-C_psi) C_psi
      ((hcoeffZ_meas i j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
        le_rfl).aemeasurable
      (Filter.Eventually.of_forall (hcoeffZ_bd i j k))
  have htermY_eq : ∀ (t₀ : Fin (S.stageLen r)) (i : Ic),
      Integrable (goodSet.indicator (fun ω ↦
        (inst.usage t i (inst.arrival t ω) (act ω) ω * M.tailProb i (t₀.val - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val))) P ∧
      Integrable (goodSet.indicator (fun ω ↦
        (M.a i (inst.arrival t ω) (act ω) * M.tailProb i (t₀.val - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val))) P ∧
      ∫ ω, goodSet.indicator (fun ω ↦
        (inst.usage t i (inst.arrival t ω) (act ω) ω * M.tailProb i (t₀.val - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) ω ∂P =
      ∫ ω, goodSet.indicator (fun ω ↦
        (M.a i (inst.arrival t ω) (act ω) * M.tailProb i (t₀.val - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) ω ∂P := by
    intro t₀ i
    let baseY : Ω → ℝ := goodSet.indicator (fun ω ↦
      ((M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
      phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val))
    have hbaseY_int : Integrable baseY P := by
      have heq : baseY = fun ω ↦ ((M.c i / (M.d i * (1 + S.eps))) *
          M.tailProb i (t₀.val - s + 1)) * ∑ j : J, ∑ k : K, coeffY t₀.val i j k ω := by
        ext ω
        simpa [baseY, coeffY, mul_assoc, mul_comm, mul_left_comm, ← Finset.sum_mul,
          ← Finset.mul_sum] using indicator_mul_eq_sum_jk inst goodSet t act (fun _ _ _ ↦
            (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1))
            (fun ω ↦ phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) ω
      rw [heq]
      exact (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        hcoeffY_int t₀ i j k).const_mul _
    have hreal_eq' : goodSet.indicator (fun ω ↦
        (inst.usage t i (inst.arrival t ω) (act ω) ω * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) =
        fun ω ↦ ∑ j : J, ∑ k : K, coeffY t₀.val i j k ω *
          (inst.usage t i j k ω * M.tailProb i (t₀.val - s + 1)) :=
      funext (indicator_mul_eq_sum_jk inst goodSet t act
        (fun j k ω ↦ inst.usage t i j k ω * M.tailProb i (t₀.val - s + 1))
        (fun ω ↦ phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)))
    have hmean_eq' : goodSet.indicator (fun ω ↦
        (M.a i (inst.arrival t ω) (act ω) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) =
        fun ω ↦ ∑ j : J, ∑ k : K, coeffY t₀.val i j k ω *
          (M.a i j k * M.tailProb i (t₀.val - s + 1)) :=
      funext (indicator_mul_eq_sum_jk inst goodSet t act
        (fun j k _ ↦ M.a i j k * M.tailProb i (t₀.val - s + 1))
        (fun ω ↦ phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)))
    have hpay_use : ∀ j k, Measurable[blockSigma (atomBlock inst pIndep.coin)
        ({(t, AtomKind.payoff)})]
        (fun ω ↦ inst.usage t i j k ω * M.tailProb i (t₀.val - s + 1)) :=
      fun j k ↦ (measurable_usage_blockSigma inst pIndep.coin (Set.mem_singleton _) i j k).mul
        (measurable_const_of _ _)
    have hprod_int : ∀ j k, Integrable (fun ω ↦ coeffY t₀.val i j k ω *
        (inst.usage t i j k ω * M.tailProb i (t₀.val - s + 1))) P :=
      fun j k ↦ Integrable.of_mem_Icc 0 (C_phi t₀.val i * M.aMax)
        (((hcoeffY_meas t₀.val i j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
          le_rfl).mul ((hpay_use j k).mono
          (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl)).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          have hc := hcoeffY_bd t₀ i j k ω
          have hu_b := inst.usage_bounds t i j k ω
          have htail_nn := M.htail_nonneg i (t₀.val - s + 1)
          have htail_le := M.htail_le_one i (t₀.val - s + 1)
          have hu : inst.usage t i j k ω * M.tailProb i (t₀.val - s + 1) ∈ Set.Icc 0 M.aMax :=
            ⟨mul_nonneg hu_b.1 htail_nn,
              (mul_le_mul hu_b.2 htail_le htail_nn M.haMax.le).trans_eq (mul_one _)⟩
          exact ⟨mul_nonneg hc.1 hu.1, mul_le_mul hc.2 hu.2 hu.1 (hCphi_nn t₀.val i)⟩)
    have h1_int : Integrable (goodSet.indicator (fun ω ↦
        (inst.usage t i (inst.arrival t ω) (act ω) ω * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val))) P := by
      rw [hreal_eq']
      exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k
    have h2_int : Integrable (goodSet.indicator (fun ω ↦
        (M.a i (inst.arrival t ω) (act ω) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val))) P := by
      rw [hmean_eq']
      exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (hcoeffY_int t₀ i j k).mul_const _
    have hsub1 : goodSet.indicator (fun ω ↦
        (inst.usage t i (inst.arrival t ω) (act ω) ω * M.tailProb i (t₀.val - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) =
        goodSet.indicator (fun ω ↦
          (inst.usage t i (inst.arrival t ω) (act ω) ω * M.tailProb i (t₀.val - s + 1)) *
          phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) - baseY := by
      ext ω; by_cases hω : ω ∈ goodSet <;> simp [baseY, hω, sub_mul]
    have hsub2 : goodSet.indicator (fun ω ↦
        (M.a i (inst.arrival t ω) (act ω) * M.tailProb i (t₀.val - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) =
        goodSet.indicator (fun ω ↦
          (M.a i (inst.arrival t ω) (act ω) * M.tailProb i (t₀.val - s + 1)) *
          phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val)) - baseY := by
      ext ω; by_cases hω : ω ∈ goodSet <;> simp [baseY, hω, sub_mul]
    refine ⟨by rw [hsub1]; exact h1_int.sub hbaseY_int,
      by rw [hsub2]; exact h2_int.sub hbaseY_int, ?_⟩
    rw [hsub1, hsub2]
    simp only [Pi.sub_apply]
    rw [integral_sub h1_int hbaseY_int, integral_sub h2_int hbaseY_int]
    congr 1
    rw [hreal_eq', hmean_eq',
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (hcoeffY_int t₀ i j k).mul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hprod_int j k,
      integral_finsetSum _ fun k _ ↦ (hcoeffY_int t₀ i j k).mul_const _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hind := (indepFun_of_disjoint_blocks inst pIndep
      (disjoint_payoff_histBlockSet M.T t).symm (hcoeffY_meas t₀.val i j k)
      (hpay_use j k)).integral_mul_eq_mul_integral
      ((hcoeffY_meas t₀.val i j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
        le_rfl).aestronglyMeasurable
      ((hpay_use j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
        le_rfl).aestronglyMeasurable
    rw [show (∫ ω, coeffY t₀.val i j k ω *
        (inst.usage t i j k ω * M.tailProb i (t₀.val - s + 1)) ∂P) =
        ∫ ω, (coeffY t₀.val i j k * fun ω ↦
          inst.usage t i j k ω * M.tailProb i (t₀.val - s + 1)) ω ∂P from rfl,
      hind, integral_mul_const, inst.usage_mean, integral_mul_const]
  have htermZ_eq : ∀ i : Ir,
      Integrable (goodSet.indicator (fun ω ↦
        (inst.reward t i (inst.arrival t ω) (act ω) ω - lamFn ω / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))) P ∧
      Integrable (goodSet.indicator (fun ω ↦
        (M.w i (inst.arrival t ω) (act ω) - lamFn ω / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))) P ∧
      ∫ ω, goodSet.indicator (fun ω ↦
        (inst.reward t i (inst.arrival t ω) (act ω) ω - lamFn ω / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)) ω ∂P =
      ∫ ω, goodSet.indicator (fun ω ↦
        (M.w i (inst.arrival t ω) (act ω) - lamFn ω / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)) ω ∂P := by
    intro i
    let baseZ : Ω → ℝ := goodSet.indicator (fun ω ↦
      (lamFn ω / (1 + S.eps)) *
      psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))
    have hbaseZ_int : Integrable baseZ P := by
      refine Integrable.of_mem_Icc (-((M.wMax / (1 + S.eps)) * C_psi))
        ((M.wMax / (1 + S.eps)) * C_psi) ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((((hlam_past.div_const _).mul (measurable_psiWeight_of M S η dBar r s hlam_past
          (hcumZ_past i))).indicator hgood_past).mono
          (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _) le_rfl).aemeasurable
      · dsimp only [baseZ]
        by_cases hω : ω ∈ goodSet
        · rw [Set.indicator_of_mem hω]
          obtain ⟨hlam0, hlam_le⟩ := hgood_lam ω hω
          have habs := abs_le.mp (psiWeight_abs_le M S dBar r
            (epsZEff_nonneg M S η r (lamFn ω)) (epsZEff_le_half M S η r (lamFn ω))
            hlam0 hlam_le s (hcumZ_nn ω hω i))
          have hq0 : 0 ≤ lamFn ω / (1 + S.eps) := div_nonneg hlam0 h1eps.le
          have hq_le : lamFn ω / (1 + S.eps) ≤ M.wMax / (1 + S.eps) :=
            div_le_div_of_nonneg_right hlam_le h1eps.le
          exact ⟨by nlinarith only [hq0, hq_le, habs.1, habs.2],
            by nlinarith only [hq0, hq_le, habs.1, habs.2]⟩
        · rw [Set.indicator_of_notMem hω]
          have hnn : 0 ≤ (M.wMax / (1 + S.eps)) * C_psi :=
            mul_nonneg (div_nonneg M.hwMax.le h1eps.le) hCpsi_nn
          exact ⟨by linarith only [hnn], hnn⟩
    have hreal_eq' : goodSet.indicator (fun ω ↦
        inst.reward t i (inst.arrival t ω) (act ω) ω *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)) =
        fun ω ↦ ∑ j : J, ∑ k : K, coeffZ i j k ω * inst.reward t i j k ω := by
      ext ω
      by_cases hω : ω ∈ goodSet
      · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (inst.arrival t ω)]
        · rw [Finset.sum_eq_single (act ω)]
          · simp [coeffZ, hω, mul_comm]
          · intro k _ hk; simp [coeffZ, hω, Ne.symm hk]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [coeffZ, hω, Ne.symm hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Set.indicator_of_notMem hω]
        exact (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [coeffZ, hω]).symm
    have hmean_eq' : goodSet.indicator (fun ω ↦
        M.w i (inst.arrival t ω) (act ω) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)) =
        fun ω ↦ ∑ j : J, ∑ k : K, coeffZ i j k ω * M.w i j k :=
      funext (indicator_mul_eq_sum_jk inst goodSet t act (fun j k _ ↦ M.w i j k)
        (fun ω ↦ psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)))
    have hprod_int : ∀ j k, Integrable (fun ω ↦ coeffZ i j k ω * inst.reward t i j k ω) P :=
      fun j k ↦ Integrable.of_mem_Icc (-(C_psi * M.wMax)) (C_psi * M.wMax)
        (((hcoeffZ_meas i j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
          le_rfl).mul (inst.reward_meas t i j k)).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          have hc := hcoeffZ_bd i j k ω
          have hrw := inst.reward_bounds t i j k ω
          exact ⟨by nlinarith only [hc.1, hc.2, hrw.1, hrw.2],
            by nlinarith only [hc.1, hc.2, hrw.1, hrw.2]⟩)
    have h1_int : Integrable (goodSet.indicator (fun ω ↦
        inst.reward t i (inst.arrival t ω) (act ω) ω *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))) P := by
      rw [hreal_eq']
      exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k
    have h2_int : Integrable (goodSet.indicator (fun ω ↦
        M.w i (inst.arrival t ω) (act ω) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))) P := by
      rw [hmean_eq']
      exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (hcoeffZ_int i j k).mul_const _
    have hsub1 : goodSet.indicator (fun ω ↦
        (inst.reward t i (inst.arrival t ω) (act ω) ω - lamFn ω / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)) =
        goodSet.indicator (fun ω ↦
          inst.reward t i (inst.arrival t ω) (act ω) ω *
          psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)) - baseZ := by
      ext ω; by_cases hω : ω ∈ goodSet <;> simp [baseZ, hω, sub_mul]
    have hsub2 : goodSet.indicator (fun ω ↦
        (M.w i (inst.arrival t ω) (act ω) - lamFn ω / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)) =
        goodSet.indicator (fun ω ↦
          M.w i (inst.arrival t ω) (act ω) *
          psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i)) - baseZ := by
      ext ω; by_cases hω : ω ∈ goodSet <;> simp [baseZ, hω, sub_mul]
    refine ⟨by rw [hsub1]; exact h1_int.sub hbaseZ_int,
      by rw [hsub2]; exact h2_int.sub hbaseZ_int, ?_⟩
    rw [hsub1, hsub2]
    simp only [Pi.sub_apply]
    rw [integral_sub h1_int hbaseZ_int, integral_sub h2_int hbaseZ_int]
    congr 1
    rw [hreal_eq', hmean_eq',
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (hcoeffZ_int i j k).mul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hprod_int j k,
      integral_finsetSum _ fun k _ ↦ (hcoeffZ_int i j k).mul_const _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpay_rew : Measurable[blockSigma (atomBlock inst pIndep.coin) ({(t, AtomKind.payoff)})]
        (inst.reward t i j k) :=
      measurable_reward_blockSigma inst pIndep.coin (Set.mem_singleton _) i j k
    have hind := (indepFun_of_disjoint_blocks inst pIndep
      (disjoint_payoff_histBlockSet M.T t).symm (hcoeffZ_meas i j k)
      hpay_rew).integral_mul_eq_mul_integral
      ((hcoeffZ_meas i j k).mono (blockSigma_atom_le inst pIndep.coin pIndep.coin_meas _)
        le_rfl).aestronglyMeasurable
      (inst.reward_meas t i j k).aestronglyMeasurable
    rw [show (∫ ω, coeffZ i j k ω * inst.reward t i j k ω ∂P) =
        ∫ ω, (coeffZ i j k * inst.reward t i j k) ω ∂P from rfl,
      hind, inst.reward_mean, integral_mul_const]
  let fY1 : Fin (S.stageLen r) → Ic → Ω → ℝ := fun t₀ i ↦
    if s ≤ t₀.val then goodSet.indicator (fun ω ↦
      (inst.usage t i (inst.arrival t ω) (act ω) ω * M.tailProb i (t₀.val - s + 1) -
        (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
      phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val))
    else 0
  let fY2 : Fin (S.stageLen r) → Ic → Ω → ℝ := fun t₀ i ↦
    if s ≤ t₀.val then goodSet.indicator (fun ω ↦
      (M.a i (inst.arrival t ω) (act ω) * M.tailProb i (t₀.val - s + 1) -
        (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
      phiWeight M S δ γ i s t₀.val (histProd ω i t₀.val))
    else 0
  let fZ1 : Ir → Ω → ℝ := fun i ↦ goodSet.indicator (fun ω ↦
    (inst.reward t i (inst.arrival t ω) (act ω) ω - lamFn ω / (1 + S.eps)) *
    psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))
  let fZ2 : Ir → Ω → ℝ := fun i ↦ goodSet.indicator (fun ω ↦
    (M.w i (inst.arrival t ω) (act ω) - lamFn ω / (1 + S.eps)) *
    psiWeight M S dBar r (epsZEff M S η r (lamFn ω)) (lamFn ω) s (cumZ ω i))
  have hf1_eq : goodSet.indicator (fun ω ↦
        adaptiveStepDrift inst S δ γ η dBar r s t
          (lamFn ω) (histProd ω) (cumZ ω) (act ω) ω) =
      (fun ω ↦ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, fY1 t₀ i ω) +
      (fun ω ↦ ∑ i : Ir, fZ1 i ω) := by
    ext ω
    by_cases hω : ω ∈ goodSet
    · rw [Set.indicator_of_mem hω, Pi.add_apply, adaptiveStepDrift]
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
        · simp only [hst, ↓reduceIte, fY1, Set.indicator_of_mem hω]
        · simp [hst, fY1]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [fZ1, Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, Pi.add_apply]
      have h1 : ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, fY1 t₀ i ω = 0 :=
        Finset.sum_eq_zero fun t₀ _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          dsimp only [fY1]; split_ifs <;> simp [Set.indicator_of_notMem hω]
      have h2 : ∑ i : Ir, fZ1 i ω = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [fZ1, Set.indicator_of_notMem hω]
      rw [h1, h2, add_zero]
  have hf2_eq : goodSet.indicator (fun ω ↦
        adaptiveStepMeanDrift inst S δ γ η dBar r s t
          (lamFn ω) (histProd ω) (cumZ ω) (act ω) ω) =
      (fun ω ↦ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, fY2 t₀ i ω) +
      (fun ω ↦ ∑ i : Ir, fZ2 i ω) := by
    ext ω
    by_cases hω : ω ∈ goodSet
    · rw [Set.indicator_of_mem hω, Pi.add_apply, adaptiveStepMeanDrift]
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
        · simp only [hst, ↓reduceIte, fY2, Set.indicator_of_mem hω]
        · simp [hst, fY2]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [fZ2, Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, Pi.add_apply]
      have h1 : ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, fY2 t₀ i ω = 0 :=
        Finset.sum_eq_zero fun t₀ _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          dsimp only [fY2]; split_ifs <;> simp [Set.indicator_of_notMem hω]
      have h2 : ∑ i : Ir, fZ2 i ω = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [fZ2, Set.indicator_of_notMem hω]
      rw [h1, h2, add_zero]
  have hfY1_int : ∀ t₀ i, Integrable (fY1 t₀ i) P := fun t₀ i ↦ by
    dsimp only [fY1]; split_ifs
    · exact (htermY_eq t₀ i).1
    · exact integrable_zero _ _ _
  have hfY2_int : ∀ t₀ i, Integrable (fY2 t₀ i) P := fun t₀ i ↦ by
    dsimp only [fY2]; split_ifs
    · exact (htermY_eq t₀ i).2.1
    · exact integrable_zero _ _ _
  have hY1_sum_int : Integrable (fun ω ↦ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, fY1 t₀ i ω) P :=
    integrable_finsetSum _ fun t₀ _ ↦ integrable_finsetSum _ fun i _ ↦ hfY1_int t₀ i
  have hY2_sum_int : Integrable (fun ω ↦ ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic, fY2 t₀ i ω) P :=
    integrable_finsetSum _ fun t₀ _ ↦ integrable_finsetSum _ fun i _ ↦ hfY2_int t₀ i
  have hZ1_sum_int : Integrable (fun ω ↦ ∑ i : Ir, fZ1 i ω) P :=
    integrable_finsetSum _ fun i _ ↦ (htermZ_eq i).1
  have hZ2_sum_int : Integrable (fun ω ↦ ∑ i : Ir, fZ2 i ω) P :=
    integrable_finsetSum _ fun i _ ↦ (htermZ_eq i).2.1
  have hint1 : Integrable (goodSet.indicator (fun ω ↦
      adaptiveStepDrift inst S δ γ η dBar r s t (lamFn ω) (histProd ω) (cumZ ω) (act ω) ω)) P := by
    rw [hf1_eq]; exact hY1_sum_int.add hZ1_sum_int
  have hint2 : Integrable (goodSet.indicator (fun ω ↦
      adaptiveStepMeanDrift inst S δ γ η dBar r s t
        (lamFn ω) (histProd ω) (cumZ ω) (act ω) ω)) P := by
    rw [hf2_eq]; exact hY2_sum_int.add hZ2_sum_int
  refine ⟨hint1, hint2, ?_⟩
  change ∫ ω, goodSet.indicator (fun ω ↦
        adaptiveStepDrift inst S δ γ η dBar r s t (lamFn ω) (histProd ω) (cumZ ω) (act ω) ω) ω ∂P =
      ∫ ω, goodSet.indicator (fun ω ↦
        adaptiveStepMeanDrift inst S δ γ η dBar r s t
          (lamFn ω) (histProd ω) (cumZ ω) (act ω) ω) ω ∂P
  rw [hf1_eq, hf2_eq]
  simp only [Pi.add_apply]
  rw [integral_add hY1_sum_int hZ1_sum_int, integral_add hY2_sum_int hZ2_sum_int]
  refine congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) ?_ ?_
  · rw [integral_finsetSum _ fun t₀ _ ↦ integrable_finsetSum _ fun i _ ↦ hfY1_int t₀ i,
      integral_finsetSum _ fun t₀ _ ↦ integrable_finsetSum _ fun i _ ↦ hfY2_int t₀ i]
    refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ hfY1_int t₀ i,
      integral_finsetSum _ fun i _ ↦ hfY2_int t₀ i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [fY1, fY2]
    split_ifs
    · exact (htermY_eq t₀ i).2.2
    · rfl
  · rw [integral_finsetSum _ fun i _ ↦ (htermZ_eq i).1,
      integral_finsetSum _ fun i _ ↦ (htermZ_eq i).2.1]
    exact Finset.sum_congr rfl fun i _ ↦ (htermZ_eq i).2.2

end AdaptivePotentialDrift

end Papers.arxiv_2308_00281
