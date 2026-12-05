module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Zhihui Yu, Peter W. Glynn, "On the
   Maximization of Long-Run Reward CVaR for Markov Decision Processes", arXiv:2312.01586,
   https://arxiv.org/abs/2312.01586. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01586.MDPModel
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import TauCeti.Probability.Kernel.PMF

/-!
# Ionescu–Tulcea Trajectory Measure and Step Marginals

Section 2.2 (`\label{sec:mdp}`) trajectory law construction for Xia–Yu–Glynn (*On the Maximization
of Long-Run Reward CVaR for Markov Decision Processes*, `arXiv:2312.01586v1`):

* `trajMeasureOfPolicy`: canonical Ionescu–Tulcea probability measure $\mathbb{P}_s^u$ on
  $\prod_{t=0}^\infty (\mathcal{S} \times \mathcal{A})$ for any initial state $s$ and
  history-dependent randomized policy $u \in \mathbb{U}$.
* `stepDist`: $t$-step state–action marginal distribution $\mathbb{P}_s^{u, t}(i, a)$.
* Support, one-step Markov transition identity (`stepDist_fst_succ`), Markov-policy factorization
  (`stepDist_succ_of_markov`), and `mdpStrategyTransitionOp` bridge
  (`sum_stepDist_mul_eq_mdpStrategyTransitionOp`).

## Main declarations

* `Papers.«arxiv-2312.01586».extKernelPMF`,
  `Papers.«arxiv-2312.01586».trajMeasureOfPolicy`,
  `Papers.«arxiv-2312.01586».instIsProbabilityMeasureTrajMeasureOfPolicy`,
  `Papers.«arxiv-2312.01586».stepDist`,
  `Papers.«arxiv-2312.01586».trajMeasureOfPolicy_eval_eq_stepDist`,
  `Papers.«arxiv-2312.01586».isProbDist_stepDist`.
* `Papers.«arxiv-2312.01586».stepDist_zero`,
  `Papers.«arxiv-2312.01586».stepDist_zero_of_notMem`,
  `Papers.«arxiv-2312.01586».stepDist_fst_succ`,
  `Papers.«arxiv-2312.01586».stepDist_succ_of_markov`,
  `Papers.«arxiv-2312.01586».sum_stepDist_mul_eq_mdpStrategyTransitionOp`.
* `Papers.«arxiv-2312.01586».HistoryPolicy.toMDPHistoryPolicy`,
  `Papers.«arxiv-2312.01586».trajMeasureOfPolicy_eq_mdpTrajMeasure`,
  `Papers.«arxiv-2312.01586».trajMeasureOfPolicy_markov_eq_mdpTrajMeasure`,
  `Papers.«arxiv-2312.01586».trajMeasureOfPolicy_map_trajToHistory_eq_prefixPMF`,
  `Papers.«arxiv-2312.01586».stepDist_eq_prefixPMF_bind`,
  `Papers.«arxiv-2312.01586».stepDist_markov_eq_prefixPMF_bind`,
  `Papers.«arxiv-2312.01586».stepDist_zero_eq_prefixPMF_bind`.

## Source correspondence

* Section 2.2 (`\label{sec:mdp}`): Ionescu–Tulcea measure $\mathbb{P}_s^u$ and $t$-step marginals
  $\mathbb{P}_s^{u, t}(i, a)$.

-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2312_01586

section

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Transition kernel `M.extKernel` packaged as a `PMF S`-valued kernel `S → A → PMF S`. -/
noncomputable def extKernelPMF (M : FiniteAdmMDP S A) (s : S) (a : A) : PMF S :=
  (isProbDist_iff.mpr ⟨M.isMDPTransitionKernel_extKernel.nonneg s a,
    M.isMDPTransitionKernel_extKernel.sum_eq_one s a⟩).toPMF

/-- Definitional equality for `extKernelPMF`. -/
lemma extKernelPMF_def (M : FiniteAdmMDP S A) (s : S) (a : A) :
    extKernelPMF M s a = (isProbDist_iff.mpr ⟨M.isMDPTransitionKernel_extKernel.nonneg s a,
      M.isMDPTransitionKernel_extKernel.sum_eq_one s a⟩).toPMF := by
  rfl

/-- Pointwise evaluation of `extKernelPMF`. -/
@[simp, grind =]
lemma extKernelPMF_apply (M : FiniteAdmMDP S A) (s : S) (a : A) (s' : S) :
    extKernelPMF M s a s' = ENNReal.ofReal (M.extKernel s a s') := by
  dsimp only [extKernelPMF]
  rw [IsProbDist.toPMF_apply]

private noncomputable def historyStepPMF {M : FiniteAdmMDP S A} (u : HistoryPolicy M)
    (t : ℕ) (hist : Fin t → S × A) (s : S) : PMF A :=
  (u.isProbDist t hist s).toPMF

private noncomputable def initialStateActionPMF (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) : PMF (S × A) :=
  (historyStepPMF u 0 Fin.elim0 s).map fun a ↦ (s, a)

private noncomputable def nextStateActionPMF (M : FiniteAdmMDP S A) (u : HistoryPolicy M)
    (n : ℕ) (hist : Π _ : Finset.Iic n, S × A) : PMF (S × A) :=
  let sa := hist ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  let hfin : Fin (n + 1) → S × A :=
    fun k ↦ hist ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.2)⟩
  (extKernelPMF M sa.1 sa.2).bind fun s' ↦ (historyStepPMF u (n + 1) hfin s').map fun a' ↦ (s', a')

private noncomputable def stepMarkovKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] (M : FiniteAdmMDP S A)
    (u : HistoryPolicy M) (n : ℕ) : Kernel (Π _ : Finset.Iic n, S × A) (S × A) :=
  Kernel.ofPMF (nextStateActionPMF M u n)

private instance instIsMarkovKernelStepMarkovKernel [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (M : FiniteAdmMDP S A) (u : HistoryPolicy M) (n : ℕ) :
    IsMarkovKernel (stepMarkovKernel M u n) := by
  dsimp only [stepMarkovKernel]
  infer_instance

/-- Canonical Ionescu–Tulcea trajectory probability measure `P_s^u` on `(Π t : ℕ, S × A)`
generated by initial state `s` and history-dependent policy `u ∈ U`. -/
noncomputable def trajMeasureOfPolicy [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) : Measure (Π _ : ℕ, S × A) :=
  Kernel.trajMeasure (initialStateActionPMF M s u).toMeasure (stepMarkovKernel M u)

/-- `trajMeasureOfPolicy M s u` is a probability measure. -/
instance instIsProbabilityMeasureTrajMeasureOfPolicy [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) :
    IsProbabilityMeasure (trajMeasureOfPolicy M s u) := by
  rw [trajMeasureOfPolicy]
  infer_instance

/-- $t$-step state–action marginal distribution `P_s^{u, t}(i, a) = P_s^u(s_t = i, a_t = a)`. -/
noncomputable def stepDist (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (t : ℕ)
    (sa : S × A) : ℝ :=
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  (trajMeasureOfPolicy M s u).real {ω : Π _ : ℕ, S × A | ω t = sa}

private lemma measurableSpace_eq_top_of_finite_singleton {α : Type*} [Finite α]
    (ms : MeasurableSpace α) [MeasurableSingletonClass α] : ms = ⊤ := by
  ext s
  simp only [MeasurableSpace.measurableSet_top, iff_true]
  exact (Set.toFinite s).measurableSet

/-- Bridge connecting `stepDist M s u t sa` to `trajMeasureOfPolicy M s u` for arbitrary
measurable structures with measurable singletons. -/
theorem trajMeasureOfPolicy_eval_eq_stepDist [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) (t : ℕ) (sa : S × A) :
    (trajMeasureOfPolicy M s u).real {ω : Π _ : ℕ, S × A | ω t = sa} = stepDist M s u t sa := by
  have hS : ‹MeasurableSpace S› = ⊤ := measurableSpace_eq_top_of_finite_singleton _
  have hA : ‹MeasurableSpace A› = ⊤ := measurableSpace_eq_top_of_finite_singleton _
  subst hS hA
  rfl

/-- `stepDist M s u t` is a probability distribution on `S × A`. -/
theorem isProbDist_stepDist (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (t : ℕ) :
    IsProbDist (stepDist M s u t) := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  rw [isProbDist_iff]
  refine ⟨fun sa ↦ measureReal_nonneg, ?_⟩
  simp only [stepDist, Measure.real_def]
  have hne : ∀ sa ∈ (Finset.univ : Finset (S × A)),
      trajMeasureOfPolicy M s u {ω : Π _ : ℕ, S × A | ω t = sa} ≠ ⊤ :=
    fun sa _ ↦ measure_ne_top _ _
  rw [← ENNReal.toReal_sum hne]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (S × A)) : Set (S × A))
      fun sa ↦ {ω : Π _ : ℕ, S × A | ω t = sa} := by
    intro sa₁ _ sa₂ _ hne_sa
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne_sa (h1.symm.trans h2)
  have hmeas : ∀ sa ∈ (Finset.univ : Finset (S × A)),
      MeasurableSet {ω : Π _ : ℕ, S × A | ω t = sa} := fun sa _ ↦
    show MeasurableSet ((fun ω : Π _ : ℕ, S × A ↦ ω t) ⁻¹' {sa}) from
      (measurable_pi_apply t) (measurableSet_singleton sa)
  rw [← measure_biUnion_finset hdisj hmeas]
  have huniv : (⋃ sa ∈ (Finset.univ : Finset (S × A)), {ω : Π _ : ℕ, S × A | ω t = sa}) =
      Set.univ := by
    ext ω
    simp
  rw [huniv, measure_univ, ENNReal.toReal_one]

private lemma initialStateActionPMF_apply [DecidableEq S] (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) (sa : S × A) :
    initialStateActionPMF M s u sa =
      if sa.1 = s then (historyStepPMF u 0 Fin.elim0 s) sa.2 else 0 := by
  classical
  dsimp only [initialStateActionPMF]
  rw [PMF.map_apply, tsum_eq_single sa.2]
  · by_cases h1 : sa.1 = s
    · subst h1; simp
    · have hneq : sa ≠ (s, sa.2) := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, hneq]
  · intro b hb
    have hneq : sa ≠ (s, b) := fun h ↦ hb (congrArg Prod.snd h).symm
    simp [hneq]

private lemma nextStateActionPMF_apply (M : FiniteAdmMDP S A) (u : HistoryPolicy M) (n : ℕ)
    (hist : Π _ : Finset.Iic n, S × A) (sa' : S × A) :
    nextStateActionPMF M u n hist sa' =
      extKernelPMF M (hist ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
        (hist ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 sa'.1 *
      historyStepPMF u (n + 1)
        (fun k ↦ hist ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.2)⟩) sa'.1 sa'.2 := by
  classical
  dsimp only [nextStateActionPMF]
  rw [PMF.bind_apply, tsum_eq_single sa'.1]
  · rw [PMF.map_apply, tsum_eq_single sa'.2]
    · simp
    · intro b hb
      have hneq : sa' ≠ (sa'.1, b) := fun h ↦ hb (congrArg Prod.snd h).symm
      simp [hneq]
  · intro s₁ hs₁
    suffices ((historyStepPMF u (n + 1)
        (fun k ↦ hist ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.2)⟩) s₁).map
        fun a' ↦ (s₁, a')) sa' = 0 by
      simp [this]
    rw [PMF.map_apply]
    have hz : ∀ a₁ : A, sa' ≠ (s₁, a₁) := fun a₁ h ↦ hs₁ (congrArg Prod.fst h).symm
    simp [hz]

/-- Initial-time formula for `stepDist`: `P_s^{u, 0}(i, a) = δ_s(i) u_0(a | s)`. -/
theorem stepDist_zero [DecidableEq S] (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M)
    (i : S) (a : A) :
    stepDist M s u 0 (i, a) = if i = s then u.act 0 Fin.elim0 s a else 0 := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  dsimp only [stepDist, trajMeasureOfPolicy]
  rw [Measure.real_def]
  have hpre : {ω : Π _ : ℕ, S × A | ω 0 = (i, a)} =
      (fun ω : Π _ : ℕ, S × A ↦ ω 0) ⁻¹' {(i, a)} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _)]
  have hmap0 : (Kernel.trajMeasure (X := fun _ ↦ S × A)
      (initialStateActionPMF M s u).toMeasure (stepMarkovKernel M u)).map (fun ω ↦ ω 0) =
      (initialStateActionPMF M s u).toMeasure := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_pi_apply 0)]
    have htraj0 : (Kernel.traj (X := fun _ ↦ S × A) (stepMarkovKernel M u) 0).map (fun ω ↦ ω 0) =
        Kernel.deterministic (fun x : Π _ : Finset.Iic 0, S × A ↦
            x ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
          (@measurable_pi_apply _ (fun _ ↦ S × A) _ _) := by
      ext x s' hs'
      rw [Kernel.map_apply' _ (measurable_pi_apply 0) _ hs',
        Kernel.deterministic_apply' (@measurable_pi_apply _ (fun _ ↦ S × A) _ _) _ hs']
      have heq : (fun ω : Π _ : ℕ, S × A ↦ ω 0) ⁻¹' s' =
          frestrictLe 0 ⁻¹' ((fun x : Π _ : Finset.Iic 0, S × A ↦
            x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' s') := rfl
      rw [heq, ← Kernel.map_apply' _ (measurable_frestrictLe 0) _
          ((@measurable_pi_apply _ (fun _ ↦ S × A) _ _) hs'), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Kernel.id_apply,
        Measure.dirac_apply' _ ((@measurable_pi_apply _ (fun _ ↦ S × A) _ _) hs')]
      rfl
    rw [htraj0, Measure.deterministic_comp_eq_map,
      Measure.map_map (@measurable_pi_apply _ (fun _ ↦ S × A) _ _)
        (MeasurableEquiv.piUnique _).symm.measurable]
    have hid : ((fun x : Π _ : Finset.Iic 0, S × A ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ S × A).symm) = id := by
      funext x; simp [MeasurableEquiv.piUnique]
    rw [hid, Measure.map_id]
  rw [hmap0, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    initialStateActionPMF_apply]
  split_ifs with h
  · dsimp only [historyStepPMF]
    rw [IsProbDist.toReal_toPMF_apply]
  · simp

/-- `stepDist` vanishes outside admissible state–action pairs `a ∉ M.adm i`. -/
theorem stepDist_zero_of_notMem (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (t : ℕ)
    {i : S} {a : A} (ha : a ∉ M.adm i) :
    stepDist M s u t (i, a) = 0 := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  cases t with
  | zero =>
    rw [stepDist_zero]
    split_ifs with his
    · subst his; exact u.zero_of_notMem 0 Fin.elim0 i a ha
    · rfl
  | succ n =>
    let μ := trajMeasureOfPolicy M s u
    let ν := μ.map (frestrictLe n)
    have hcomp : μ.map (fun ω ↦ (frestrictLe n ω, ω (n + 1))) =
        ν ⊗ₘ stepMarkovKernel M u n :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    have hpre : {ω : Π _ : ℕ, S × A | ω (n + 1) = (i, a)} =
        (fun ω : Π _ : ℕ, S × A ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹'
          (Prod.snd ⁻¹' {(i, a)}) := rfl
    dsimp only [stepDist]
    change μ.real {ω : Π _ : ℕ, S × A | ω (n + 1) = (i, a)} = 0
    rw [Measure.real_def, hpre,
      ← Measure.map_apply ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
        (measurable_snd (measurableSet_singleton _)),
      hcomp, Measure.compProd_apply (measurable_snd (measurableSet_singleton _))]
    suffices ∀ hist : Π _ : Finset.Iic n, S × A,
        stepMarkovKernel M u n hist (Prod.mk hist ⁻¹' (Prod.snd ⁻¹' {(i, a)})) = 0 by
      simp [this]
    intro hist
    have hsec : Prod.mk hist ⁻¹' (Prod.snd ⁻¹' {(i, a)}) = {(i, a)} := by ext p; simp
    rw [hsec]
    dsimp only [stepMarkovKernel]
    rw [Kernel.ofPMF_apply_singleton, nextStateActionPMF_apply]
    have hz : historyStepPMF u (n + 1)
        (fun k ↦ hist ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.2)⟩) i a = 0 := by
      dsimp only [historyStepPMF]
      rw [IsProbDist.toPMF_apply, u.zero_of_notMem _ _ i a ha, ENNReal.ofReal_zero]
    rw [hz, mul_zero]

/-- One-step state marginal law under any history-dependent policy `u`:
`P_s^u(s_{t+1} = j) = ∑ p, P_s^{u, t}(p) * M.extKernel p.1 p.2 j`. -/
theorem stepDist_fst_succ (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (t : ℕ) (j : S) :
    ∑ a' : A, stepDist M s u (t + 1) (j, a') =
      ∑ p : S × A, stepDist M s u t p * M.extKernel p.1 p.2 j := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  let μ := trajMeasureOfPolicy M s u
  let ν := μ.map (frestrictLe t)
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe t).aemeasurable).mpr
      inferInstance
  have hcomp : μ.map (fun ω ↦ (frestrictLe t ω, ω (t + 1))) =
      ν ⊗ₘ stepMarkovKernel M u t :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hlhs : ∑ a' : A, stepDist M s u (t + 1) (j, a') =
      μ.real {ω : Π _ : ℕ, S × A | (ω (t + 1)).1 = j} := by
    simp only [stepDist, Measure.real_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset A) : Set A)
        fun a' ↦ {ω : Π _ : ℕ, S × A | ω (t + 1) = (j, a')} := by
      intro a₁ _ a₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (congrArg Prod.snd (h1.symm.trans h2))
    have hmeas : ∀ a' ∈ (Finset.univ : Finset A),
        MeasurableSet {ω : Π _ : ℕ, S × A | ω (t + 1) = (j, a')} := fun _ _ ↦
      show MeasurableSet ((fun ω : Π _ : ℕ, S × A ↦ ω (t + 1)) ⁻¹' {(j, _)}) from
        (measurable_pi_apply (t + 1)) (measurableSet_singleton _)
    rw [← measure_biUnion_finset hdisj hmeas]
    congr 2
    ext ω
    simp [Prod.ext_iff]
  have hμ_set : μ.real {ω : Π _ : ℕ, S × A | (ω (t + 1)).1 = j} =
      ∫ hist, M.extKernel (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
        (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2 j ∂ν := by
    have hpre : {ω : Π _ : ℕ, S × A | (ω (t + 1)).1 = j} =
        (fun ω : Π _ : ℕ, S × A ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹'
          ((fun q : (Π _ : Finset.Iic t, S × A) × (S × A) ↦ q.2.1) ⁻¹' {j}) := rfl
    rw [Measure.real_def, hpre,
      ← Measure.map_apply ((measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1)))
        (measurable_snd.fst (measurableSet_singleton j)),
      hcomp, Measure.compProd_apply (measurable_snd.fst (measurableSet_singleton j))]
    have hfib : ∀ hist : Π _ : Finset.Iic t, S × A,
        stepMarkovKernel M u t hist (Prod.mk hist ⁻¹'
          ((fun q : (Π _ : Finset.Iic t, S × A) × (S × A) ↦ q.2.1) ⁻¹' {j})) =
          ENNReal.ofReal (M.extKernel (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
            (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2 j) := by
      intro hist
      have hsec : Prod.mk hist ⁻¹'
          ((fun q : (Π _ : Finset.Iic t, S × A) × (S × A) ↦ q.2.1) ⁻¹' {j}) =
          ⋃ a' : A, {(j, a')} := by
        ext p; simp [Prod.ext_iff, eq_comm]
      rw [hsec, measure_iUnion (fun a₁ a₂ hne ↦ Set.disjoint_singleton.mpr fun h ↦
          hne (congrArg Prod.snd h)) (fun _ ↦ measurableSet_singleton _)]
      have hterm : ∀ a' : A, stepMarkovKernel M u t hist {(j, a')} =
          extKernelPMF M (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
            (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2 j *
          historyStepPMF u (t + 1)
            (fun k ↦ hist ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.2)⟩) j a' :=
        fun a' ↦ by
          dsimp only [stepMarkovKernel]
          rw [Kernel.ofPMF_apply_singleton, nextStateActionPMF_apply]
      simp_rw [hterm, tsum_fintype, ← Finset.mul_sum]
      have hsum1 : ∑ a' : A, historyStepPMF u (t + 1)
          (fun k ↦ hist ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.2)⟩) j a' = 1 := by
        dsimp only [historyStepPMF]
        simp_rw [IsProbDist.toPMF_apply]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a' _ ↦ u.nonneg _ _ _ _),
          u.sum_univ_eq_one, ENNReal.ofReal_one]
      rw [hsum1, mul_one]
      dsimp only [extKernelPMF]
      rw [IsProbDist.toPMF_apply]
    simp_rw [hfib]
    rw [lintegral_fintype, ENNReal.toReal_sum (fun _ _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun hist _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.isMDPTransitionKernel_extKernel.nonneg _ _ _),
      Measure.real_def, smul_eq_mul, mul_comm]
  rw [hlhs, hμ_set, integral_fintype Integrable.of_finite]
  have hfib_sum : ∑ p : S × A, stepDist M s u t p * M.extKernel p.1 p.2 j =
      ∑ p : S × A, ∑ hist ∈ Finset.univ.filter (fun h : Π _ : Finset.Iic t, S × A ↦
          h ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = p),
        ν.real {hist} * M.extKernel p.1 p.2 j := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    simp_rw [stepDist, Measure.real_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun h : Π _ : Finset.Iic t, S × A ↦
        h ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = p)) : Set (Π _ : Finset.Iic t, S × A))
        fun h ↦ ({h} : Set (Π _ : Finset.Iic t, S × A)) :=
      fun h₁ _ h₂ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    have hνp : ν (⋃ hist ∈ Finset.univ.filter (fun h : Π _ : Finset.Iic t, S × A ↦
        h ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = p), ({hist} : Set (Π _ : Finset.Iic t, S × A))) =
        μ {ω : Π _ : ℕ, S × A | ω t = p} := by
      have hun : (⋃ hist ∈ Finset.univ.filter (fun h : Π _ : Finset.Iic t, S × A ↦
          h ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = p), ({hist} : Set (Π _ : Finset.Iic t, S × A))) =
          (fun h : Π _ : Finset.Iic t, S × A ↦ h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' {p} := by
        ext h; simp
      rw [hun]
      dsimp only [ν]
      rw [Measure.map_apply (measurable_frestrictLe t)
          ((@measurable_pi_apply (Finset.Iic t) (fun _ ↦ S × A) _
            ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (measurableSet_singleton p))]
      rfl
    rw [hνp]
  rw [hfib_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun hist : Π _ : Finset.Iic t, S × A ↦
      hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun hist hhist ↦ ?_
  rw [Finset.mem_filter] at hhist
  rw [hhist.2, smul_eq_mul]

/-- Next-step marginal factorization for Markov randomized policies `u ∈ U^{MR}`:
`P_s^{u, t+1}(j, a') = P_s^u(s_{t+1} = j) * u_{t+1}(a' | j)`. -/
theorem stepDist_succ_of_markov (M : FiniteAdmMDP S A) (s : S)
    (u : MarkovPolicy M) (t : ℕ) (j : S) (a' : A) :
    stepDist M s u.toHistoryPolicy (t + 1) (j, a') =
      (∑ b : A, stepDist M s u.toHistoryPolicy (t + 1) (j, b)) * u.act (t + 1) j a' := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  let μ := trajMeasureOfPolicy M s u.toHistoryPolicy
  let ν := μ.map (frestrictLe t)
  have hcomp : μ.map (fun ω ↦ (frestrictLe t ω, ω (t + 1))) =
      ν ⊗ₘ stepMarkovKernel M u.toHistoryPolicy t :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hstep_eq : ∀ b : A, stepDist M s u.toHistoryPolicy (t + 1) (j, b) =
      (∫ hist, M.extKernel (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
        (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2 j ∂ν) * u.act (t + 1) j b := by
    intro b
    have hpre : {ω : Π _ : ℕ, S × A | ω (t + 1) = (j, b)} =
        (fun ω : Π _ : ℕ, S × A ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹'
          (Prod.snd ⁻¹' {(j, b)}) := rfl
    dsimp only [stepDist]
    change μ.real {ω : Π _ : ℕ, S × A | ω (t + 1) = (j, b)} = _
    rw [Measure.real_def, hpre,
      ← Measure.map_apply ((measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1)))
        (measurable_snd (measurableSet_singleton (j, b))),
      hcomp, Measure.compProd_apply (measurable_snd (measurableSet_singleton (j, b)))]
    have hfib : ∀ hist : Π _ : Finset.Iic t, S × A,
        stepMarkovKernel M u.toHistoryPolicy t hist (Prod.mk hist ⁻¹' (Prod.snd ⁻¹' {(j, b)})) =
          ENNReal.ofReal (M.extKernel (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
            (hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2 j * u.act (t + 1) j b) := fun hist ↦ by
      have hsec : Prod.mk hist ⁻¹' (Prod.snd ⁻¹' {(j, b)}) = {(j, b)} := by ext p; simp
      rw [hsec]
      dsimp only [stepMarkovKernel]
      rw [Kernel.ofPMF_apply_singleton, nextStateActionPMF_apply, extKernelPMF, historyStepPMF,
        IsProbDist.toPMF_apply, IsProbDist.toPMF_apply,
        ENNReal.ofReal_mul (M.isMDPTransitionKernel_extKernel.nonneg _ _ _)]
      simp
    simp_rw [hfib]
    rw [lintegral_fintype, ENNReal.toReal_sum (fun _ _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      integral_fintype Integrable.of_finite, Finset.sum_mul]
    refine Finset.sum_congr rfl fun hist _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (mul_nonneg (M.isMDPTransitionKernel_extKernel.nonneg _ _ _) (u.nonneg _ _ _)),
      Measure.real_def, smul_eq_mul]
    ring
  simp_rw [hstep_eq, ← Finset.mul_sum, u.sum_univ_eq_one, mul_one]

/-- Markov strategy `stepDist` evolution in terms of `mdpStrategyTransitionOp` on `M.extKernel`. -/
theorem sum_stepDist_mul_eq_mdpStrategyTransitionOp (M : FiniteAdmMDP S A) (s : S)
    (u : MarkovPolicy M) (f : S → A → ℝ) (t : ℕ) :
    ∑ p : S × A, stepDist M s u.toHistoryPolicy t p * f p.1 p.2 =
      mdpStrategyTransitionOp M.extKernel u.toMatrix t (mdpPolicyCost f (u.toMatrix t)) s := by
  classical
  have hfac_zero : ∀ k : S, ∀ b : A,
      stepDist M s u.toHistoryPolicy 0 (k, b) =
        (∑ c : A, stepDist M s u.toHistoryPolicy 0 (k, c)) * u.act 0 k b := by
    intro k b
    rw [stepDist_zero]
    by_cases hk : k = s
    · subst hk
      have hsum1 : ∑ c : A, stepDist M k u.toHistoryPolicy 0 (k, c) = 1 := by
        simp [stepDist_zero, u.sum_univ_eq_one 0 k]
      simp [hsum1]
    · have hsum0 : ∑ c : A, stepDist M s u.toHistoryPolicy 0 (k, c) = 0 := by
        simp [stepDist_zero, hk]
      simp [hsum0, hk]
  have hfac_all : ∀ k : ℕ, ∀ j : S, ∀ a : A,
      stepDist M s u.toHistoryPolicy k (j, a) =
        (∑ b : A, stepDist M s u.toHistoryPolicy k (j, b)) * u.act k j a := fun k ↦ by
    cases k with
    | zero => exact hfac_zero
    | succ m => exact fun j a ↦ stepDist_succ_of_markov M s u m j a
  have hind : ∀ k : ℕ, ∀ g : S → ℝ,
      (∑ i : S, (∑ a : A, stepDist M s u.toHistoryPolicy k (i, a)) * g i) =
        mdpStrategyTransitionOp M.extKernel u.toMatrix k g s := by
    intro k
    induction k with
    | zero =>
      intro g
      rw [mdpStrategyTransitionOp_zero]
      have h0 : ∀ i : S, ∑ a : A, stepDist M s u.toHistoryPolicy 0 (i, a) =
          if i = s then 1 else 0 := fun i ↦ by
        simp_rw [stepDist_zero]
        by_cases hi : i = s
        · subst hi; simp [u.sum_univ_eq_one 0 i]
        · simp [hi]
      simp_rw [h0]
      simp
    | succ k ih =>
      intro g
      rw [mdpStrategyTransitionOp_succ, ← ih]
      have hleft : ∀ i : S, ∑ a : A, stepDist M s u.toHistoryPolicy (k + 1) (i, a) =
          ∑ p : S × A, stepDist M s u.toHistoryPolicy k p * M.extKernel p.1 p.2 i :=
        fun i ↦ stepDist_fst_succ M s u.toHistoryPolicy k i
      simp_rw [hleft]
      have hstep : ∀ i : S,
          (∑ p : S × A, stepDist M s u.toHistoryPolicy k p * M.extKernel p.1 p.2 i) * g i =
            ∑ p : S × A, stepDist M s u.toHistoryPolicy k p * (M.extKernel p.1 p.2 i * g i) :=
        fun i ↦ by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ by ring
      simp_rw [hstep]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mdpPolicyTransitionMatrix_apply, Matrix.mulVec, dotProduct,
        MarkovPolicy.toMatrix_apply]
      calc ∑ y : A, ∑ x : S,
              stepDist M s u.toHistoryPolicy k (j, y) * (M.extKernel j y x * g x)
          = ∑ x : S, ∑ y : A, (∑ b : A, stepDist M s u.toHistoryPolicy k (j, b)) *
              (M.extKernel j y x * u.act k j y * g x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hfac_all k j y]; ring
        _ = ∑ x : S, (∑ b : A, stepDist M s u.toHistoryPolicy k (j, b)) *
              ((∑ y : A, M.extKernel j y x * u.act k j y) * g x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [← Finset.sum_mul]
        _ = (∑ a : A, stepDist M s u.toHistoryPolicy k (j, a)) *
              ∑ x : S, (∑ y : A, M.extKernel j y x * u.act k j y) * g x := by
            rw [← Finset.mul_sum]
  rw [← hind t (mdpPolicyCost f (u.toMatrix t)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mdpPolicyCost_apply, MarkovPolicy.toMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hfac_all t i a]
  ring

end

section MDPBridge

open PaperLib.ProbabilityTheory

universe u

/-- Extract the `t` past state–action pairs `(s_0, a_0), ..., (s_{t-1}, a_{t-1})` from a `t`-step
`ProbabilityTheory.MDP.History`. -/
def HistoryPolicy.mdpHistoryToFin {S A : Type u} :
    ∀ {t : ℕ}, MDP.History S A t → Fin t → S × A
  | 0, _ => Fin.elim0
  | t + 1, p =>
      let h : MDP.History S A t := p.1
      Fin.snoc (α := fun _ ↦ S × A) (HistoryPolicy.mdpHistoryToFin h) (h.lastState, p.2.1)

@[simp, grind =] lemma HistoryPolicy.mdpHistoryToFin_zero {S A : Type u} (s : S) :
    HistoryPolicy.mdpHistoryToFin (S := S) (A := A) (t := 0) s = Fin.elim0 := by rfl

@[simp, grind =] lemma HistoryPolicy.mdpHistoryToFin_succ {S A : Type u} {t : ℕ}
    (h : MDP.History S A t) (a : A) (s : S) :
    HistoryPolicy.mdpHistoryToFin (S := S) (A := A) (t := t + 1) (h, a, s) =
      Fin.snoc (α := fun _ ↦ S × A) (HistoryPolicy.mdpHistoryToFin h) (h.lastState, a) := by rfl

private lemma mdpHistoryToFin_prefixToHistory {S A : Type u} :
    ∀ (n : ℕ) (hist : (i : Finset.Iic n) → S × A),
      HistoryPolicy.mdpHistoryToFin (MDP.prefixToHistory n hist) =
        fun k : Fin n ↦ hist ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt k.2)⟩
  | 0, _ => by funext k; exact Fin.elim0 k
  | n + 1, hist => by
    let histSub : (i : Finset.Iic n) → S × A :=
      fun i ↦ hist ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans n.le_succ)⟩
    have ih := mdpHistoryToFin_prefixToHistory n histSub
    change HistoryPolicy.mdpHistoryToFin (S := S) (A := A) (t := n + 1)
      (MDP.prefixToHistory n histSub, (hist ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩).2,
        (hist ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩).1) = _
    rw [HistoryPolicy.mdpHistoryToFin_succ, ih, MDP.lastState_prefixToHistory]
    funext k; induction k using Fin.lastCases with
    | last => rw [@Fin.snoc_last n (fun _ ↦ S × A)]; rfl
    | cast j => rw [@Fin.snoc_castSucc n (fun _ ↦ S × A)]; rfl

/-- Canonical `ProbabilityTheory.MDP.HistoryPolicy` associated to `u : HistoryPolicy M`. -/
noncomputable def HistoryPolicy.toMDPHistoryPolicy {S A : Type u} [Fintype S] [Fintype A]
    {M : FiniteAdmMDP S A} (u : HistoryPolicy M) : MDP.HistoryPolicy S A :=
  fun t h ↦ historyStepPMF u t (HistoryPolicy.mdpHistoryToFin h) h.lastState

/-- Pointwise evaluation of `HistoryPolicy.toMDPHistoryPolicy`. -/
@[simp, grind =] lemma HistoryPolicy.toMDPHistoryPolicy_apply {S A : Type u} [Fintype S] [Fintype A]
    {M : FiniteAdmMDP S A} (u : HistoryPolicy M) (t : ℕ) (h : MDP.History S A t) (a : A) :
    u.toMDPHistoryPolicy t h a =
      ENNReal.ofReal (u.act t (HistoryPolicy.mdpHistoryToFin h) h.lastState a) := by
  dsimp only [HistoryPolicy.toMDPHistoryPolicy, historyStepPMF]; rw [IsProbDist.toPMF_apply]

/-- Every `u : HistoryPolicy M` induces an admissible `MDP.HistoryPolicy` for `M.adm`. -/
lemma HistoryPolicy.isAdmissibleHistoryPolicy_toMDPHistoryPolicy {S A : Type u}
    [Fintype S] [Fintype A] {M : FiniteAdmMDP S A} (u : HistoryPolicy M) :
    MDP.IsAdmissibleHistoryPolicy (fun s ↦ (M.adm s : Set A)) u.toMDPHistoryPolicy := by
  rw [MDP.isAdmissibleHistoryPolicy_iff]; intro t h a hpos; by_contra ha
  have h0 : u.act t (HistoryPolicy.mdpHistoryToFin h) h.lastState a = 0 :=
    u.zero_of_notMem t _ _ a (by simpa using ha)
  rw [HistoryPolicy.toMDPHistoryPolicy_apply, h0, ENNReal.ofReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- At stage `0`, `u.toMDPHistoryPolicy` agrees with `u.toMdpHistoryPolicy.toMDP`. -/
lemma HistoryPolicy.toMDPHistoryPolicy_zero_eq {S A : Type u} [Fintype S] [Fintype A]
    {M : FiniteAdmMDP S A} (u : HistoryPolicy M) (h : MDP.History S A 0) :
    u.toMDPHistoryPolicy 0 h = u.toMdpHistoryPolicy.toMDP 0 h := by
  ext a; rw [HistoryPolicy.toMDPHistoryPolicy_apply, MdpHistoryPolicy.toMDP_apply]
  exact congrArg ENNReal.ofReal (u.toMdpHistoryPolicy_actDist_init h a).symm

/-- For every Markov randomized policy `u`, `u.toHistoryPolicy.toMDPHistoryPolicy` agrees at every
stage with `u.toHistoryPolicy.toMdpHistoryPolicy.toMDP`. -/
lemma MarkovPolicy.toHistoryPolicy_toMDPHistoryPolicy_eq {S A : Type u} [Fintype S] [Fintype A]
    {M : FiniteAdmMDP S A} (u : MarkovPolicy M) :
    u.toHistoryPolicy.toMDPHistoryPolicy = u.toHistoryPolicy.toMdpHistoryPolicy.toMDP := by
  funext t h; ext a
  rw [HistoryPolicy.toMDPHistoryPolicy_apply, MdpHistoryPolicy.toMDP_apply,
    MarkovPolicy.toHistoryPolicy_act, MarkovPolicy.toHistoryPolicy_toMdpHistoryPolicy_actDist,
    MdpHistory.last_ofMDPHistory]

/-- Exact equality between `trajMeasureOfPolicy` and the canonical `PaperLib` Ionescu–Tulcea
measure `ProbabilityTheory.MDP.trajMeasure`. -/
theorem trajMeasureOfPolicy_eq_mdpTrajMeasure {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) :
    trajMeasureOfPolicy M s u = MDP.trajMeasure (extKernelPMF M) u.toMDPHistoryPolicy s := by
  rw [trajMeasureOfPolicy, MDP.trajMeasure_def]
  have hinit : (initialStateActionPMF M s u).toMeasure =
      MDP.initTrajMeasure u.toMDPHistoryPolicy s := by rw [MDP.initTrajMeasure_def]; rfl
  have hkern : stepMarkovKernel M u = MDP.stepKernel (extKernelPMF M) u.toMDPHistoryPolicy := by
    funext n; ext1 hist; rw [stepMarkovKernel, Kernel.ofPMF_apply, MDP.stepKernel_apply]
    congr 1; rw [MDP.stepPMF_apply]; dsimp only [nextStateActionPMF,
      HistoryPolicy.toMDPHistoryPolicy]
    congr 1; funext s'; congr 1
    have hfin : HistoryPolicy.mdpHistoryToFin (S := S) (A := A) (t := n + 1)
        (MDP.prefixToHistory n hist, (hist ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2, s') =
        fun k : Fin (n + 1) ↦ hist ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.2)⟩ := by
      rw [HistoryPolicy.mdpHistoryToFin_succ, mdpHistoryToFin_prefixToHistory,
        MDP.lastState_prefixToHistory]
      funext k; induction k using Fin.lastCases with
      | last => rw [@Fin.snoc_last n (fun _ ↦ S × A)]; rfl
      | cast j => rw [@Fin.snoc_castSucc n (fun _ ↦ S × A)]; rfl
    rw [hfin]; rfl
  have htraj : ∀ {μ₁ μ₂ : Measure (S × A)}
      {κ₁ κ₂ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, S × A) (S × A)}
      [∀ n, IsMarkovKernel (κ₁ n)] [∀ n, IsMarkovKernel (κ₂ n)],
      μ₁ = μ₂ → κ₁ = κ₂ →
      Kernel.trajMeasure (X := fun _ ↦ S × A) μ₁ κ₁ =
        Kernel.trajMeasure (X := fun _ ↦ S × A) μ₂ κ₂ := by
    intro _ _ _ _ _ _ hμ hκ; subst hμ hκ; rfl
  exact htraj hinit hkern

/-- Exact trajectory-measure bridge for Markov randomized policies directly via
`u.toHistoryPolicy.toMdpHistoryPolicy.toMDP`. -/
theorem trajMeasureOfPolicy_markov_eq_mdpTrajMeasure {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (M : FiniteAdmMDP S A) (s : S) (u : MarkovPolicy M) :
    trajMeasureOfPolicy M s u.toHistoryPolicy =
      MDP.trajMeasure (extKernelPMF M) u.toHistoryPolicy.toMdpHistoryPolicy.toMDP s := by
  rw [trajMeasureOfPolicy_eq_mdpTrajMeasure, u.toHistoryPolicy_toMDPHistoryPolicy_eq]

/-- Prefix-projection consistency connecting `trajMeasureOfPolicy` with `MDP.prefixPMF`. -/
theorem trajMeasureOfPolicy_map_trajToHistory_eq_prefixPMF {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (t : ℕ) :
    (trajMeasureOfPolicy M s u).map (MDP.trajToHistory t) =
      (MDP.prefixPMF (extKernelPMF M) u.toMDPHistoryPolicy s t).toMeasure := by
  rw [trajMeasureOfPolicy_eq_mdpTrajMeasure]
  exact MDP.map_trajMeasure_eq_prefixPMF (extKernelPMF M) u.toMDPHistoryPolicy s t

private lemma lastState_trajToHistory {S A : Type u} :
    ∀ (t : ℕ) (ω : ℕ → S × A), (MDP.trajToHistory t ω).lastState = (ω t).1
  | 0, _ => rfl | _ + 1, _ => rfl

private lemma map_prefixPMF_succ_proj {S A : Type u} (P : S → A → PMF S)
    (π : MDP.HistoryPolicy S A) (s : S) (t : ℕ) :
    @PMF.map (MDP.History S A (t + 1)) (S × A)
      (fun p : MDP.History S A t × A × S ↦ (p.1.lastState, p.2.1))
      (MDP.prefixPMF P π s (t + 1)) =
      (MDP.prefixPMF P π s t).bind fun h ↦ (π t h).map fun a' ↦ (h.lastState, a') := by
  let proj : MDP.History S A t × A × S → S × A := fun p ↦ (p.1.lastState, p.2.1)
  change (MDP.prefixPMF P π s (t + 1)).map proj = _
  rw [MDP.prefixPMF_succ, @PMF.map_bind (MDP.History S A t) (MDP.History S A t × A × S) (S × A)]
  refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
  rw [@PMF.map_bind A (MDP.History S A t × A × S) (S × A)]
  refine congrArg (PMF.bind _) (funext fun a' ↦ ?_)
  rw [@PMF.map_comp S (MDP.History S A t × A × S) (S × A)]
  have hconst : proj ∘ (fun x' : S ↦ (h, a', x')) = fun _ ↦ (h.lastState, a') := rfl
  rw [hconst, ← PMF.bind_pure_comp]; simp only [Function.comp_def, PMF.bind_const]

/-- Exact agreement between `stepDist M s u t sa` and the stage-`t` state–action marginal of
`ProbabilityTheory.MDP.prefixPMF`. -/
theorem stepDist_eq_prefixPMF_bind {S A : Type u} [Fintype S] [Fintype A]
    (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (t : ℕ) (sa : S × A) :
    stepDist M s u t sa =
      (((MDP.prefixPMF (extKernelPMF M) u.toMDPHistoryPolicy s t).bind fun h ↦
        (u.toMDPHistoryPolicy t h).map fun a' ↦ (h.lastState, a')) sa).toReal := by
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace A := ⊤; have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  let proj : MDP.History S A (t + 1) → S × A :=
    fun p : MDP.History S A t × A × S ↦ (p.1.lastState, p.2.1)
  have hproj : Measurable proj := measurable_of_countable proj
  have hcomp : proj ∘ MDP.trajToHistory (S := S) (A := A) (t + 1) = fun ω ↦ ω t := by
    funext ω; change ((MDP.trajToHistory t ω).lastState, (ω t).2) = ω t
    rw [lastState_trajToHistory]
  have hmap : (trajMeasureOfPolicy M s u).map (fun ω ↦ ω t) =
      ((MDP.prefixPMF (extKernelPMF M) u.toMDPHistoryPolicy s t).bind fun h ↦
        (u.toMDPHistoryPolicy t h).map fun a' ↦ (h.lastState, a')).toMeasure := by
    rw [← hcomp, ← Measure.map_map hproj (MDP.measurable_trajToHistory (t + 1)),
      trajMeasureOfPolicy_map_trajToHistory_eq_prefixPMF,
      PMF.toMeasure_map proj _ hproj, map_prefixPMF_succ_proj]
  rw [stepDist, Measure.real_def]
  have hpre : {ω : ℕ → S × A | ω t = sa} = (fun ω : ℕ → S × A ↦ ω t) ⁻¹' {sa} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton sa),
    hmap, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton sa)]

/-- Exact `MDP.prefixPMF` marginal agreement for every Markov randomized policy directly via
`u.toHistoryPolicy.toMdpHistoryPolicy.toMDP`. -/
theorem stepDist_markov_eq_prefixPMF_bind {S A : Type u} [Fintype S] [Fintype A]
    (M : FiniteAdmMDP S A) (s : S) (u : MarkovPolicy M) (t : ℕ) (sa : S × A) :
    stepDist M s u.toHistoryPolicy t sa =
      (((MDP.prefixPMF (extKernelPMF M) u.toHistoryPolicy.toMdpHistoryPolicy.toMDP s t).bind
        fun h ↦ (u.toHistoryPolicy.toMdpHistoryPolicy.toMDP t h).map
          fun a' ↦ (h.lastState, a')) sa).toReal := by
  rw [stepDist_eq_prefixPMF_bind, u.toHistoryPolicy_toMDPHistoryPolicy_eq]

/-- Stage-`0` `MDP.prefixPMF` marginal agreement for every history-dependent policy directly via
`u.toMdpHistoryPolicy.toMDP`. -/
theorem stepDist_zero_eq_prefixPMF_bind {S A : Type u} [Fintype S] [Fintype A]
    (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (sa : S × A) :
    stepDist M s u 0 sa =
      (((MDP.prefixPMF (extKernelPMF M) u.toMdpHistoryPolicy.toMDP s 0).bind fun h ↦
        (u.toMdpHistoryPolicy.toMDP 0 h).map fun a' ↦ (h.lastState, a')) sa).toReal := by
  rw [stepDist_eq_prefixPMF_bind]; congr 1
  refine congrArg (fun p : PMF (S × A) ↦ p sa) ?_
  rw [MDP.prefixPMF_zero, MDP.prefixPMF_zero]
  exact congrArg (PMF.bind _) (funext fun h ↦ by rw [u.toMDPHistoryPolicy_zero_eq h])

end MDPBridge

end Papers.arxiv_2312_01586
