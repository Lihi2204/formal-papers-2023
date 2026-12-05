module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.Stopping

import TauCeti.Probability.Process.StoppedValue

/-!
# Covert Online Decision Making: Causal Policies and Trajectory Measures

This module formalizes the causal online decision-making policy model and Ionescu–Tulcea
trajectory probability measures of Section 3 of Chang–Bloch (`arXiv:2311.12176v1`, *Covert
Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits*), together with
the coupling to the non-stopping dummy policy `π̃` and post-stopping null-action laws.

## Main declarations

* `Papers.«arxiv-2311.12176».Policy`: causal online decision-making policy `π = (φ, ψ, decision)`
  over action alphabet `Fin (K + 1)` (`0` denoting the null action), Alice observation space `𝒴`,
  and terminal decision space `Dec`.
* `Papers.«arxiv-2311.12176».trajLaw`: Ionescu–Tulcea trajectory probability measure
  `ℙ_{𝒱,𝒬,π}` on `ℕ → Fin (K + 1) × 𝒴 × 𝒵` built via `ProbabilityTheory.Kernel.trajMeasure`,
  together with `zLaw` (`P_{Z^n}`), `Policy.dummyPolicy` (`π̃`), `nullPolicy` (`π₀`),
  `Policy.stopIdx`, `Policy.stopTime`, `armCount` (`T_x(t)`), `activePulls` (`T_{𝒳 \ {0}}(t)`),
  and `Policy.stoppedArmPulls`.
* `Papers.«arxiv-2311.12176».trajLaw_map_frestrictLe_restrict_notStoppedBefore_eq_dummy`:
  exact prefix measure coupling between `π` and `π̃` on histories prior to stopping.
* `Papers.«arxiv-2311.12176».trajLaw_ae_stopped_eq_zero`: post-stopping null-action property
  `X_m = 0` almost surely for all `m > stopIdx`.
* `Papers.«arxiv-2311.12176».zLaw_nullPolicy_eq_nullProdZ`: equality `zLaw π₀ ν q n = (q 0)^{⊗ n}`.

## Source correspondence

* `\label{sec:model}` (`arXiv:2311.12176v1`): `Policy`, `trajLaw`, `Policy.dummyPolicy`,
  `nullPolicy`, `zLaw`, `nullProdZ`, `Policy.stopTime`, `armCount`, `activePulls`.
-/

@[expose] public section

open Filter Finset Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section CausalPolicy

/-- Step coordinate `Fin (K + 1) × 𝒴 × 𝒵` at round `t : ℕ` (representing paper round `t + 1`),
encoding Alice's action `X`, Alice's observation `Y`, and Willie's observation `Z`. -/
abbrev StepCoord (K : ℕ) (𝒴 𝒵 : Type*) :=
  Fin (K + 1) × 𝒴 × 𝒵

/-- Causal online decision-making policy `π = (φ, ψ, decision)` indexed by `0`-based round `n : ℕ`.
At round `0` (paper time `1`), action `X_0` follows `initCtrl`. For round `n + 1`, before stopping,
action `X_{n+1}` follows `ctrlStep n` given Alice's history `(X^n, Y^n)`; once `stopRule` fires,
null action `0` is taken thereafter. -/
structure Policy (K : ℕ) (𝒴 Dec : Type*) [MeasurableSpace 𝒴] [MeasurableSpace Dec] where
  /-- Initial action probability distribution at round `0`. -/
  initCtrl : Measure (Fin (K + 1))
  /-- `initCtrl` is a probability measure. -/
  initCtrl_isProb : IsProbabilityMeasure initCtrl
  /-- Causal Markov action kernel from Alice's history up to round `n` to the action at `n + 1`. -/
  ctrlStep : (n : ℕ) → Kernel (Iic n → Fin (K + 1) × 𝒴) (Fin (K + 1))
  /-- Each step kernel is Markov. -/
  ctrlStep_isMarkov : ∀ n, IsMarkovKernel (ctrlStep n)
  /-- Causal stopping indicator `stopRule n` (`true` = stop at end of round `n`). -/
  stopRule : (n : ℕ) → (Iic n → Fin (K + 1) × 𝒴) → Bool
  /-- Measurability of each stopping indicator. -/
  stopRule_measurable : ∀ n, Measurable (stopRule n)
  /-- Terminal decision rule `ψ` evaluated at the stopping round `n`. -/
  decision : (n : ℕ) → (Iic n → Fin (K + 1) × 𝒴) → Dec
  /-- Measurability of each decision map. -/
  decision_measurable : ∀ n, Measurable (decision n)

scoped[Papers.arxiv_2311_12176] attribute [instance]
  Policy.initCtrl_isProb Policy.ctrlStep_isMarkov

variable {K : ℕ} {𝒴 𝒵 Dec : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
  [MeasurableSpace Dec]

/-- Prefix restriction on constant-fiber sequence histories. -/
abbrev restrictPrefix {α : Type*} {m n : ℕ} (hmn : m ≤ n) :
    (Iic n → α) → (Iic m → α) :=
  frestrictLe₂ (π := fun _ : ℕ ↦ α) hmn

lemma restrictPrefix_apply {α : Type*} {m n : ℕ} (hmn : m ≤ n) (h : Iic n → α) (i : Iic m) :
    restrictPrefix hmn h i =
      h ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans hmn)⟩ :=
  rfl

/-- Alice's prefix `(X^n, Y^n)` extracted from a joint `(X, Y, Z)` prefix up to `n`. -/
def alicePrefix (n : ℕ) (h : Iic n → StepCoord K 𝒴 𝒵) :
    Iic n → Fin (K + 1) × 𝒴 :=
  fun i ↦ ((h i).1, (h i).2.1)

omit [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] in
lemma alicePrefix_def (n : ℕ) (h : Iic n → StepCoord K 𝒴 𝒵) :
    alicePrefix n h = fun i ↦ ((h i).1, (h i).2.1) :=
  rfl

/-- Measurability of `alicePrefix`. -/
@[fun_prop]
lemma measurable_alicePrefix (n : ℕ) :
    Measurable (alicePrefix (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) n) :=
  Measurable.of_eval fun i ↦
    ((measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))))

/-- Alice's prefix `(X^n, Y^n)` extracted from an infinite trajectory `ω`. -/
def aliceHist (n : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) : Iic n → Fin (K + 1) × 𝒴 :=
  alicePrefix n (frestrictLe (π := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵) n ω)

omit [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] in
lemma aliceHist_def (n : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    aliceHist n ω = alicePrefix n (frestrictLe (π := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵) n ω) :=
  rfl

/-- Measurability of `aliceHist n` with respect to the prefix `σ`-algebra `piLE n`. -/
lemma measurable_aliceHist_piLE (n : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵) n]
      (aliceHist (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) n) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_alicePrefix n).comp (comap_measurable _)

/-- Measurability of `aliceHist n`. -/
@[fun_prop]
lemma measurable_aliceHist (n : ℕ) :
    Measurable (aliceHist (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) n) :=
  (measurable_aliceHist_piLE n).mono (Filtration.piLE.le n) le_rfl

namespace Policy

/-- Cumulative stopping status `S_{n+1}` on Alice's history up to `n`: `true` iff `stopRule k`
fired at some `k ≤ n`. -/
def hasStopped (π : Policy K 𝒴 Dec) (n : ℕ) (h : Iic n → Fin (K + 1) × 𝒴) : Bool :=
  (List.range (n + 1)).any fun k ↦
    if hk : k ≤ n then π.stopRule k (restrictPrefix hk h) else false

lemma hasStopped_eq_true_iff (π : Policy K 𝒴 Dec) (n : ℕ)
    (h : Iic n → Fin (K + 1) × 𝒴) :
    π.hasStopped n h = true ↔
      ∃ (k : ℕ) (hk : k ≤ n), π.stopRule k (restrictPrefix hk h) = true := by
  simp only [hasStopped, List.any_eq_true, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, hdt⟩
    simp only [hk, ↓reduceDIte] at hdt
    exact ⟨k, hk, hdt⟩
  · rintro ⟨k, hk, hdt⟩
    exact ⟨k, hk, by simp [hk, hdt]⟩

/-- Measurability of `{h | π.hasStopped n h = true}`. -/
lemma measurableSet_hasStopped (π : Policy K 𝒴 Dec) (n : ℕ) :
    MeasurableSet {h : Iic n → Fin (K + 1) × 𝒴 | π.hasStopped n h = true} := by
  have heq : {h : Iic n → Fin (K + 1) × 𝒴 | π.hasStopped n h = true} =
      ⋃ k ∈ Finset.range (n + 1),
        {h : Iic n → Fin (K + 1) × 𝒴 |
          ∃ hk : k ≤ n, π.stopRule k (restrictPrefix hk h) = true} := by
    ext h
    simp only [Set.mem_ofPred_eq, hasStopped_eq_true_iff, Finset.mem_range, Nat.lt_succ_iff,
      Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨k, hk, hdt⟩ ↦ ⟨k, hk, hk, hdt⟩, fun ⟨k, hk, _, hdt⟩ ↦ ⟨k, hk, hdt⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
  by_cases hkn : k ≤ n
  · have : {h : Iic n → Fin (K + 1) × 𝒴 |
        ∃ hk : k ≤ n, π.stopRule k (restrictPrefix hk h) = true} =
        (fun h ↦ π.stopRule k (restrictPrefix hkn h)) ⁻¹' {true} := by
      ext h; simp [hkn]
    rw [this]
    exact ((π.stopRule_measurable k).comp
      (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ Fin (K + 1) × 𝒴) hkn))
      (measurableSet_singleton true)
  · simp [hkn]

/-- Measurability of `hasStopped`. -/
@[fun_prop]
lemma measurable_hasStopped (π : Policy K 𝒴 Dec) (n : ℕ) :
    Measurable (π.hasStopped n) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have : π.hasStopped n ⁻¹' s = Set.univ := by
      ext h; cases hval : π.hasStopped n h <;> simp [hval, ht, hf]
    rw [this]; exact MeasurableSet.univ
  · have : π.hasStopped n ⁻¹' s = {h | π.hasStopped n h = true} := by
      ext h; cases hval : π.hasStopped n h <;> simp [hval, ht, hf]
    rw [this]; exact π.measurableSet_hasStopped n
  · have : π.hasStopped n ⁻¹' s = {h | π.hasStopped n h = true}ᶜ := by
      ext h; cases hval : π.hasStopped n h <;> simp [hval, ht, hf]
    rw [this]; exact (π.measurableSet_hasStopped n).compl
  · have : π.hasStopped n ⁻¹' s = ∅ := by
      ext h; cases hval : π.hasStopped n h <;> simp [hval, ht, hf]
    rw [this]; exact MeasurableSet.empty

/-- Monotonicity of `hasStopped` along prefixes. -/
lemma hasStopped_mono (π : Policy K 𝒴 Dec) {m n : ℕ} (hmn : m ≤ n)
    {h : Iic n → Fin (K + 1) × 𝒴} (hm : π.hasStopped m (restrictPrefix hmn h) = true) :
    π.hasStopped n h = true := by
  rw [hasStopped_eq_true_iff] at hm ⊢
  obtain ⟨k, hkm, hdt⟩ := hm
  have hcomp : restrictPrefix hkm (restrictPrefix hmn h) = restrictPrefix (hkm.trans hmn) h := by
    funext ⟨i, hi⟩; rfl
  rw [hcomp] at hdt
  exact ⟨k, hkm.trans hmn, hdt⟩

/-- The `0`-indexed stopping round `stopIdx ω : WithTop ℕ`, namely
`sInf {n | π.stopRule n (aliceHist n ω) = true}`.
Thus `n ≤ stopIdx ω` means the policy has NOT yet stopped prior to step `n` (`S_n ≠ stop`). -/
noncomputable def stopIdx (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | π.stopRule n (aliceHist n ω) = true})

omit [MeasurableSpace 𝒵] in
lemma stopIdx_def (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    π.stopIdx ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | π.stopRule n (aliceHist n ω) = true}) :=
  rfl

/-- Paper stopping time `τ = stopIdx + 1 : WithTop ℕ` (taking values in `{1, 2, ...} ∪ {∞}`). -/
noncomputable def stopTime (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) : WithTop ℕ :=
  π.stopIdx ω + 1

omit [MeasurableSpace 𝒵] in
lemma stopTime_def (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    π.stopTime ω = π.stopIdx ω + 1 :=
  rfl

omit [MeasurableSpace 𝒵] in
/-- Characterization of `stopIdx ≤ n`. -/
lemma stopIdx_le_iff (π : Policy K 𝒴 Dec) {n : ℕ} {ω : ℕ → StepCoord K 𝒴 𝒵} :
    π.stopIdx ω ≤ n ↔ ∃ k ≤ n, π.stopRule k (aliceHist k ω) = true := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hkn, hk⟩ ↦
    (sInf_le (Set.mem_image_of_mem _ hk)).trans (WithTop.coe_le_coe.mpr hkn)⟩
  by_contra! hall
  have hgt : ((n + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω := by
    refine le_sInf ?_
    rintro _ ⟨m, hm, rfl⟩
    exact WithTop.coe_le_coe.mpr
      (Nat.succ_le_of_lt (lt_of_not_ge fun hmn ↦ hall m hmn hm))
  exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))) (hgt.trans h)

omit [MeasurableSpace 𝒵] in
/-- Equivalence between `stopIdx ω ≤ n` and `π.hasStopped n (aliceHist n ω) = true`. -/
lemma stopIdx_le_iff_hasStopped (π : Policy K 𝒴 Dec) {n : ℕ} {ω : ℕ → StepCoord K 𝒴 𝒵} :
    π.stopIdx ω ≤ n ↔ π.hasStopped n (aliceHist n ω) = true := by
  rw [stopIdx_le_iff, hasStopped_eq_true_iff]
  have halice (k : ℕ) (hk : k ≤ n) :
      restrictPrefix hk (aliceHist n ω) = aliceHist k ω := by
    funext ⟨i, hi⟩; rfl
  constructor
  · rintro ⟨k, hk, hdt⟩
    exact ⟨k, hk, by rwa [halice k hk]⟩
  · rintro ⟨k, hk, hdt⟩
    exact ⟨k, hk, by rwa [halice k hk] at hdt⟩

omit [MeasurableSpace 𝒵] in
/-- Paper event `τ > n` coincides with `(n : WithTop ℕ) ≤ stopIdx ω`. -/
lemma stopTime_gt_iff (π : Policy K 𝒴 Dec) {n : ℕ} {ω : ℕ → StepCoord K 𝒴 𝒵} :
    (n : WithTop ℕ) < π.stopTime ω ↔ (n : WithTop ℕ) ≤ π.stopIdx ω := by
  unfold stopTime
  cases h : π.stopIdx ω with
  | top => simp
  | coe m =>
    change (n : WithTop ℕ) < (m : WithTop ℕ) + ((1 : ℕ) : WithTop ℕ) ↔
      (n : WithTop ℕ) ≤ (m : WithTop ℕ)
    rw [← Nat.cast_add, Nat.cast_lt, Nat.cast_le]
    omega

omit [MeasurableSpace 𝒵] in
/-- `1 ≤ stopTime ω` unconditionally. -/
lemma one_le_stopTime (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    1 ≤ π.stopTime ω := by
  unfold stopTime
  cases π.stopIdx ω <;> simp

/-- `stopIdx` is a stopping time with respect to `Filtration.piLE`. -/
theorem isStoppingTime_stopIdx (π : Policy K 𝒴 Dec) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵))
      (π.stopIdx (𝒵 := 𝒵)) := by
  intro n
  convert ((π.measurable_hasStopped n).comp (measurable_aliceHist_piLE n))
    (measurableSet_singleton true) using 1
  ext ω
  exact π.stopIdx_le_iff_hasStopped

/-- Stopped terminal decision `ψ(X^τ, Y^τ)` on trajectories where `stopIdx ω ≠ ⊤`. -/
noncomputable def terminalDecision (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) : Dec :=
  stoppedValue (fun n ω' ↦ π.decision n (aliceHist n ω')) π.stopIdx ω

omit [MeasurableSpace 𝒵] in
lemma terminalDecision_def (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    π.terminalDecision ω =
      stoppedValue (fun n ω' ↦ π.decision n (aliceHist n ω')) π.stopIdx ω :=
  rfl

/-- `terminalDecision` is measurable. -/
@[fun_prop]
lemma measurable_terminalDecision (π : Policy K 𝒴 Dec) :
    Measurable (π.terminalDecision (𝒵 := 𝒵)) := by
  refine measurable_stoppedValue_of_countable (fun n ↦ ?_)
    (π.isStoppingTime_stopIdx (𝒵 := 𝒵)).measurable'
  exact (π.decision_measurable n).comp (measurable_aliceHist n)

/-- Effective control kernel at round `n + 1`: returns `dirac 0` once `hasStopped π n h = true`,
and `π.ctrlStep n h` while continuing. -/
noncomputable def effectiveCtrl (π : Policy K 𝒴 Dec) (n : ℕ) :
    Kernel (Iic n → Fin (K + 1) × 𝒴) (Fin (K + 1)) :=
  Kernel.piecewise (π.measurableSet_hasStopped n)
    (Kernel.const _ (Measure.dirac 0)) (π.ctrlStep n)

lemma effectiveCtrl_def (π : Policy K 𝒴 Dec) (n : ℕ) :
    π.effectiveCtrl n =
      Kernel.piecewise (π.measurableSet_hasStopped n)
        (Kernel.const _ (Measure.dirac 0)) (π.ctrlStep n) :=
  rfl

lemma effectiveCtrl_apply_of_hasStopped (π : Policy K 𝒴 Dec) {n : ℕ}
    {h : Iic n → Fin (K + 1) × 𝒴} (hh : π.hasStopped n h = true) :
    π.effectiveCtrl n h = Measure.dirac 0 := by
  rw [effectiveCtrl_def, Kernel.piecewise_apply]
  have hmem : h ∈ {h' | π.hasStopped n h' = true} := hh
  simp [hmem]

lemma effectiveCtrl_apply_of_not_hasStopped (π : Policy K 𝒴 Dec) {n : ℕ}
    {h : Iic n → Fin (K + 1) × 𝒴} (hh : π.hasStopped n h = false) :
    π.effectiveCtrl n h = π.ctrlStep n h := by
  rw [effectiveCtrl_def, Kernel.piecewise_apply]
  exact ite_eq_right (by simp [Set.mem_ofPred_eq, hh])

instance instIsMarkovKernelEffectiveCtrl (π : Policy K 𝒴 Dec) (n : ℕ) :
    IsMarkovKernel (π.effectiveCtrl n) := by
  refine ⟨fun h ↦ ?_⟩
  rw [effectiveCtrl, Kernel.piecewise_apply]
  split_ifs <;> infer_instance

/-- Dummy non-stopping policy `π̃` sharing `initCtrl`, `ctrlStep`, `decision` with
`stopRule ≡ false`. -/
def dummyPolicy (π : Policy K 𝒴 Dec) : Policy K 𝒴 Dec where
  initCtrl := π.initCtrl
  initCtrl_isProb := π.initCtrl_isProb
  ctrlStep := π.ctrlStep
  ctrlStep_isMarkov := π.ctrlStep_isMarkov
  stopRule _ _ := false
  stopRule_measurable _ := measurable_const
  decision := π.decision
  decision_measurable := π.decision_measurable

@[simp]
lemma dummyPolicy_initCtrl (π : Policy K 𝒴 Dec) : π.dummyPolicy.initCtrl = π.initCtrl := rfl

@[simp]
lemma dummyPolicy_ctrlStep (π : Policy K 𝒴 Dec) (n : ℕ) :
    π.dummyPolicy.ctrlStep n = π.ctrlStep n := rfl

@[simp]
lemma dummyPolicy_stopRule (π : Policy K 𝒴 Dec) (n : ℕ) (h : Iic n → Fin (K + 1) × 𝒴) :
    π.dummyPolicy.stopRule n h = false := rfl

@[simp]
lemma dummyPolicy_decision (π : Policy K 𝒴 Dec) (n : ℕ) (h : Iic n → Fin (K + 1) × 𝒴) :
    π.dummyPolicy.decision n h = π.decision n h := rfl

@[simp]
lemma hasStopped_dummyPolicy (π : Policy K 𝒴 Dec) (n : ℕ)
    (h : Iic n → Fin (K + 1) × 𝒴) :
    π.dummyPolicy.hasStopped n h = false := by
  simp [hasStopped, dummyPolicy]

@[simp]
lemma effectiveCtrl_dummyPolicy (π : Policy K 𝒴 Dec) (n : ℕ) :
    π.dummyPolicy.effectiveCtrl n = π.ctrlStep n := by
  ext h s hs
  rw [effectiveCtrl, Kernel.piecewise_apply]
  split_ifs with hh
  · simp [hasStopped_dummyPolicy] at hh
  · rfl

/-- Effective pulls `T_x(τ)` prior to stopping (`i ≤ stopIdx ω`), matching `(466)`. -/
noncomputable def stoppedArmPulls (π : Policy K 𝒴 Dec) (x : Fin (K + 1))
    (ω : ℕ → StepCoord K 𝒴 𝒵) : ℝ≥0∞ :=
  ∑' i : ℕ, if (ω i).1 = x ∧ (i : WithTop ℕ) ≤ π.stopIdx ω then 1 else 0

omit [MeasurableSpace 𝒵] in
lemma stoppedArmPulls_def (π : Policy K 𝒴 Dec) (x : Fin (K + 1))
    (ω : ℕ → StepCoord K 𝒴 𝒵) :
    π.stoppedArmPulls x ω =
      ∑' i : ℕ, if (ω i).1 = x ∧ (i : WithTop ℕ) ≤ π.stopIdx ω then 1 else 0 :=
  rfl

/-- Prefix history `h` up to round `n` has not triggered stopping strictly prior to round `n`
(`stopRule k = false` for all `k < n`). -/
def notStoppedBefore (π : Policy K 𝒴 Dec) (n : ℕ) (h : Iic n → StepCoord K 𝒴 𝒵) : Prop :=
  ∀ k (hk : k < n), π.stopRule k (restrictPrefix hk.le (alicePrefix n h)) = false

omit [MeasurableSpace 𝒵] in
lemma notStoppedBefore_def (π : Policy K 𝒴 Dec) (n : ℕ) (h : Iic n → StepCoord K 𝒴 𝒵) :
    π.notStoppedBefore n h ↔
      ∀ k (hk : k < n), π.stopRule k (restrictPrefix hk.le (alicePrefix n h)) = false :=
  Iff.rfl

omit [MeasurableSpace 𝒵] in
lemma notStoppedBefore_zero (π : Policy K 𝒴 Dec) (h : Iic 0 → StepCoord K 𝒴 𝒵) :
    π.notStoppedBefore 0 h :=
  fun k hk ↦ absurd hk (Nat.not_lt_zero k)

omit [MeasurableSpace 𝒵] in
lemma notStoppedBefore_succ_iff (π : Policy K 𝒴 Dec) (n : ℕ)
    (h : Iic (n + 1) → StepCoord K 𝒴 𝒵) :
    π.notStoppedBefore (n + 1) h ↔
      π.hasStopped n (alicePrefix n (restrictPrefix (Nat.le_succ n) h)) = false := by
  have halice : ∀ k (hk : k ≤ n),
      restrictPrefix hk (alicePrefix n (restrictPrefix (Nat.le_succ n) h)) =
        restrictPrefix (hk.trans (Nat.le_succ n)) (alicePrefix (n + 1) h) := by
    intro k hk; funext ⟨i, hi⟩; simp [alicePrefix, restrictPrefix]
  simp only [notStoppedBefore, Bool.eq_false_iff, ne_eq, hasStopped_eq_true_iff, not_exists]
  constructor
  · rintro H k hk hdt
    rw [halice k hk] at hdt
    exact H k (Nat.lt_succ_of_le hk) hdt
  · intro H k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    intro hdt
    exact H k hkn (by rwa [halice k hkn])

lemma measurableSet_notStoppedBefore (π : Policy K 𝒴 Dec) (n : ℕ) :
    MeasurableSet {h : Iic n → StepCoord K 𝒴 𝒵 | π.notStoppedBefore n h} := by
  cases n with
  | zero =>
    have : {h : Iic 0 → StepCoord K 𝒴 𝒵 | π.notStoppedBefore 0 h} = Set.univ := by
      ext h; simp [notStoppedBefore_zero]
    rw [this]; exact MeasurableSet.univ
  | succ m =>
    have heq : {h : Iic (m + 1) → StepCoord K 𝒴 𝒵 | π.notStoppedBefore (m + 1) h} =
        (fun h : Iic (m + 1) → StepCoord K 𝒴 𝒵 ↦
          π.hasStopped m (alicePrefix m (restrictPrefix (Nat.le_succ m) h))) ⁻¹' {false} := by
      ext h
      exact π.notStoppedBefore_succ_iff m h
    rw [heq]
    exact (((π.measurable_hasStopped m).comp (measurable_alicePrefix m)).comp
      (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵) (Nat.le_succ m)))
      (measurableSet_singleton false)

omit [MeasurableSpace 𝒵] in
lemma notStoppedBefore_frestrictLe_iff (π : Policy K 𝒴 Dec) (n : ℕ)
    (ω : ℕ → StepCoord K 𝒴 𝒵) :
    π.notStoppedBefore n (frestrictLe n ω) ↔ (n : WithTop ℕ) ≤ π.stopIdx ω := by
  rw [← not_iff_not]
  have hlt : ¬ ((n : WithTop ℕ) ≤ π.stopIdx ω) ↔
      ∃ k < n, π.stopRule k (aliceHist k ω) = true := by
    cases n with
    | zero => simp
    | succ m =>
      rw [not_le]
      have hsucc : π.stopIdx ω < ((m + 1 : ℕ) : WithTop ℕ) ↔ π.stopIdx ω ≤ (m : WithTop ℕ) := by
        cases π.stopIdx ω with
        | top => simp
        | coe r =>
          change (r : WithTop ℕ) < ((m + 1 : ℕ) : WithTop ℕ) ↔
            (r : WithTop ℕ) ≤ (m : WithTop ℕ)
          rw [Nat.cast_lt, Nat.cast_le, Nat.lt_succ_iff]
      rw [hsucc, π.stopIdx_le_iff]
      exact ⟨fun ⟨k, hk, hst⟩ ↦ ⟨k, Nat.lt_succ_of_le hk, hst⟩,
        fun ⟨k, hk, hst⟩ ↦ ⟨k, Nat.lt_succ_iff.mp hk, hst⟩⟩
  rw [hlt]
  have halice (k : ℕ) (hk : k ≤ n) :
      restrictPrefix hk (alicePrefix n (frestrictLe n ω)) = aliceHist k ω := by
    funext ⟨i, hi⟩; rfl
  simp only [notStoppedBefore, not_forall, Bool.not_eq_false]
  constructor
  · rintro ⟨k, hk, hst⟩
    exact ⟨k, hk, by rwa [halice k hk.le] at hst⟩
  · rintro ⟨k, hk, hst⟩
    exact ⟨k, hk, by rwa [halice k hk.le]⟩

end Policy

/-- Observation kernel `x ↦ ν x ×ₘ q x` on `Fin (K + 1) ⇝ 𝒴 × 𝒵`. -/
noncomputable def obsKernel (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵) :
    Kernel (Fin (K + 1)) (𝒴 × 𝒵) :=
  Kernel.ofFunOfCountable fun x ↦ (ν x).prod (q x)

@[simp]
lemma obsKernel_apply (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    (x : Fin (K + 1)) :
    obsKernel ν q x = (ν x).prod (q x) :=
  rfl

instance instIsMarkovKernelObsKernel (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] :
    IsMarkovKernel (obsKernel ν q) :=
  ⟨fun x ↦ by rw [obsKernel_apply]; infer_instance⟩

/-- One-step joint transition kernel `(Iic n → StepCoord) ⇝ StepCoord` at round `n + 1`. -/
noncomputable def stepKernel (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) (n : ℕ) :
    Kernel (Iic n → StepCoord K 𝒴 𝒵) (StepCoord K 𝒴 𝒵) :=
  ((π.effectiveCtrl n).comap (alicePrefix n) (measurable_alicePrefix n)) ⊗ₖ
    ((obsKernel ν q).comap Prod.snd measurable_snd)

lemma stepKernel_def (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) (n : ℕ) :
    stepKernel π ν q n =
      ((π.effectiveCtrl n).comap (alicePrefix n) (measurable_alicePrefix n)) ⊗ₖ
        ((obsKernel ν q).comap Prod.snd measurable_snd) :=
  rfl

instance instIsMarkovKernelStepKernel (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (n : ℕ) :
    IsMarkovKernel (stepKernel π ν q n) := by
  unfold stepKernel
  infer_instance

lemma stepKernel_apply_of_hasStopped (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] {n : ℕ} {h : Iic n → StepCoord K 𝒴 𝒵}
    (hh : π.hasStopped n (alicePrefix n h) = true) :
    stepKernel π ν q n h = (Measure.dirac (0 : Fin (K + 1))) ⊗ₘ obsKernel ν q := by
  ext s hs
  rw [stepKernel_def, Kernel.compProd_apply hs, Kernel.comap_apply,
    π.effectiveCtrl_apply_of_hasStopped hh, lintegral_dirac,
    Measure.compProd_apply hs, lintegral_dirac]
  simp only [Kernel.comap_apply, obsKernel_apply]

/-- Initial step measure `initCtrl ⊗ₘ obsKernel ν q` on `StepCoord K 𝒴 𝒵` at round `0`. -/
noncomputable def initStepMeasure (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) : Measure (StepCoord K 𝒴 𝒵) :=
  π.initCtrl ⊗ₘ (obsKernel ν q)

lemma initStepMeasure_def (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) :
    initStepMeasure π ν q = π.initCtrl ⊗ₘ (obsKernel ν q) :=
  rfl

instance instIsProbabilityMeasureInitStepMeasure (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] :
    IsProbabilityMeasure (initStepMeasure π ν q) := by
  unfold initStepMeasure
  infer_instance

/-- Trajectory probability measure `ℙ_{𝒱,𝒬,π}` on `ℕ → StepCoord K 𝒴 𝒵` via Ionescu–Tulcea. -/
noncomputable def trajLaw (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] : Measure (ℕ → StepCoord K 𝒴 𝒵) :=
  Kernel.trajMeasure (X := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵)
    (initStepMeasure π ν q) (stepKernel π ν q)

lemma trajLaw_def (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] :
    trajLaw π ν q =
      Kernel.trajMeasure (X := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵)
        (initStepMeasure π ν q) (stepKernel π ν q) :=
  rfl

instance instIsProbabilityMeasureTrajLaw (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] :
    IsProbabilityMeasure (trajLaw π ν q) := by
  unfold trajLaw
  infer_instance

/-- Null-action idle policy `π₀` choosing `0` identically at every round. -/
noncomputable def nullPolicy (d₀ : Dec) : Policy K 𝒴 Dec where
  initCtrl := Measure.dirac 0
  initCtrl_isProb := inferInstance
  ctrlStep _ := Kernel.const _ (Measure.dirac 0)
  ctrlStep_isMarkov _ := inferInstance
  stopRule _ _ := false
  stopRule_measurable _ := measurable_const
  decision _ _ := d₀
  decision_measurable _ := measurable_const

@[simp]
lemma nullPolicy_initCtrl (d₀ : Dec) :
    (nullPolicy d₀ : Policy K 𝒴 Dec).initCtrl = Measure.dirac 0 :=
  rfl

@[simp]
lemma nullPolicy_ctrlStep (d₀ : Dec) (n : ℕ) :
    (nullPolicy d₀ : Policy K 𝒴 Dec).ctrlStep n = Kernel.const _ (Measure.dirac 0) :=
  rfl

@[simp]
lemma nullPolicy_stopRule (d₀ : Dec) (n : ℕ) (h : Iic n → Fin (K + 1) × 𝒴) :
    (nullPolicy d₀ : Policy K 𝒴 Dec).stopRule n h = false :=
  rfl

@[simp]
lemma nullPolicy_decision (d₀ : Dec) (n : ℕ) (h : Iic n → Fin (K + 1) × 𝒴) :
    (nullPolicy d₀ : Policy K 𝒴 Dec).decision n h = d₀ :=
  rfl

/-- Projection extracting Willie's length-`n` observation tuple `Z^n : Fin n → 𝒵`. -/
def zProj (n : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) : Fin n → 𝒵 :=
  fun j ↦ (ω j.1).2.2

omit [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] in
lemma zProj_def (n : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    zProj n ω = fun j ↦ (ω j.1).2.2 :=
  rfl

@[fun_prop]
lemma measurable_zProj (n : ℕ) : Measurable (zProj (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) n) :=
  Measurable.of_eval fun j ↦
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j.1))

/-- Law `P_{Z^n}` of Willie's first `n` observations under `(ν, q, π)`. -/
noncomputable def zLaw (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (n : ℕ) : Measure (Fin n → 𝒵) :=
  (trajLaw π ν q).map (zProj n)

lemma zLaw_def (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (n : ℕ) :
    zLaw π ν q n = (trajLaw π ν q).map (zProj n) :=
  rfl

instance instIsProbabilityMeasureZLaw (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] (n : ℕ) :
    IsProbabilityMeasure (zLaw π ν q n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_zProj n).aemeasurable).mpr inferInstance

/-- Product null measure `(q₀)^{\otimes n}` on `Fin n → 𝒵`. -/
noncomputable def nullProdZ (q₀ : Measure 𝒵) (n : ℕ) : Measure (Fin n → 𝒵) :=
  Measure.pi fun _ : Fin n ↦ q₀

lemma nullProdZ_def (q₀ : Measure 𝒵) (n : ℕ) :
    nullProdZ q₀ n = Measure.pi fun _ : Fin n ↦ q₀ :=
  rfl

instance instIsProbabilityMeasureNullProdZ (q₀ : Measure 𝒵) [IsProbabilityMeasure q₀] (n : ℕ) :
    IsProbabilityMeasure (nullProdZ q₀ n) := by
  unfold nullProdZ
  infer_instance

/-- Number of pulls `T_x(t)` of arm `x` during the first `t` rounds `{0, ..., t - 1}`. -/
def armCount (x : Fin (K + 1)) (t : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) : ℕ :=
  ∑ i ∈ Finset.range t, if (ω i).1 = x then 1 else 0

omit [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] in
lemma armCount_def (x : Fin (K + 1)) (t : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    armCount x t ω = ∑ i ∈ Finset.range t, if (ω i).1 = x then 1 else 0 :=
  rfl

/-- Total effective (non-null) pulls `T_{𝒳 \ {0}}(t)` during the first `t` rounds. -/
def activePulls (t : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) : ℕ :=
  ∑ i ∈ Finset.range t, if (ω i).1 ≠ 0 then 1 else 0

omit [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] in
lemma activePulls_def (t : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    activePulls t ω = ∑ i ∈ Finset.range t, if (ω i).1 ≠ 0 then 1 else 0 :=
  rfl

/-- Measurable equivalence appending one coordinate `(Iic r → α) × α ≃ᵐ (Iic (r + 1) → α)`. -/
def prefixStepEquiv (r : ℕ) (α : Type*) [MeasurableSpace α] :
    (Iic r → α) × α ≃ᵐ (Iic (r + 1) → α) where
  toFun p i := if hi : i.1 ≤ r then p.1 ⟨i.1, Finset.mem_Iic.mpr hi⟩ else p.2
  invFun h := (restrictPrefix (Nat.le_succ r) h, h ⟨r + 1, Finset.mem_Iic.mpr le_rfl⟩)
  left_inv p := by
    refine Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) ?_
    · have hir : i ≤ r := Finset.mem_Iic.mp hi
      simp [restrictPrefix, hir]
    · simp
  right_inv h := by
    funext ⟨i, hi⟩
    have hir : i ≤ r + 1 := Finset.mem_Iic.mp hi
    by_cases hle : i ≤ r
    · simp [restrictPrefix, hle]
    · have hieq : i = r + 1 := by omega
      subst hieq
      simp
  measurable_toFun := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i.1 ≤ r
    · have hfun : (fun p : (Iic r → α) × α ↦
          if hi' : i.1 ≤ r then p.1 ⟨i.1, Finset.mem_Iic.mpr hi'⟩ else p.2) =
          fun p ↦ p.1 ⟨i.1, Finset.mem_Iic.mpr hi⟩ :=
        funext fun p ↦ dite_eq_left hi
      change Measurable (fun p : (Iic r → α) × α ↦
        if hi' : i.1 ≤ r then p.1 ⟨i.1, Finset.mem_Iic.mpr hi'⟩ else p.2)
      rw [hfun]
      exact (measurable_pi_apply (⟨i.1, Finset.mem_Iic.mpr hi⟩ : Iic r)).comp measurable_fst
    · have hfun : (fun p : (Iic r → α) × α ↦
          if hi' : i.1 ≤ r then p.1 ⟨i.1, Finset.mem_Iic.mpr hi'⟩ else p.2) =
          fun p ↦ p.2 :=
        funext fun p ↦ dite_eq_right hi
      change Measurable (fun p : (Iic r → α) × α ↦
        if hi' : i.1 ≤ r then p.1 ⟨i.1, Finset.mem_Iic.mpr hi'⟩ else p.2)
      rw [hfun]
      exact measurable_snd
  measurable_invFun := by
    refine Measurable.prodMk (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ α) (Nat.le_succ r)) ?_
    exact measurable_pi_apply _

lemma prefixStepEquiv_apply_of_le {r : ℕ} {α : Type*} [MeasurableSpace α]
    (p : (Iic r → α) × α) {i : Iic (r + 1)} (hi : i.1 ≤ r) :
    prefixStepEquiv r α p i = p.1 ⟨i.1, Finset.mem_Iic.mpr hi⟩ :=
  dite_eq_left hi

lemma prefixStepEquiv_apply_last {r : ℕ} {α : Type*} [MeasurableSpace α]
    (p : (Iic r → α) × α) :
    prefixStepEquiv r α p ⟨r + 1, Finset.mem_Iic.mpr le_rfl⟩ = p.2 :=
  dite_eq_right (Nat.not_succ_le_self r)

lemma restrictPrefix_prefixStepEquiv {r m : ℕ} {α : Type*} [MeasurableSpace α]
    (hmr : m ≤ r) (p : (Iic r → α) × α) :
    restrictPrefix (hmr.trans (Nat.le_succ r)) (prefixStepEquiv r α p) =
      restrictPrefix hmr p.1 := by
  funext ⟨i, hi⟩
  have hir : i ≤ r := (Finset.mem_Iic.mp hi).trans hmr
  rw [restrictPrefix_apply, restrictPrefix_apply, prefixStepEquiv_apply_of_le p hir]

lemma trajLaw_map_frestrictLe_zero (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] :
    (trajLaw π ν q).map (frestrictLe 0) =
      (initStepMeasure π ν q).map
        (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ StepCoord K 𝒴 𝒵)).symm := by
  rw [trajLaw_def, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]

lemma trajLaw_map_frestrictLe_succ (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (r : ℕ) :
    (trajLaw π ν q).map (frestrictLe (r + 1)) =
      (((trajLaw π ν q).map (frestrictLe r)) ⊗ₘ stepKernel π ν q r).map
        (prefixStepEquiv r (StepCoord K 𝒴 𝒵)) := by
  have hfac : frestrictLe (π := fun _ : ℕ ↦ StepCoord K 𝒴 𝒵) (r + 1) =
      (prefixStepEquiv r (StepCoord K 𝒴 𝒵)) ∘
        (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (frestrictLe r ω, ω (r + 1))) := by
    funext ω ⟨i, hi⟩
    rw [Finset.mem_Iic] at hi
    by_cases hir : i ≤ r
    · exact (prefixStepEquiv_apply_of_le (frestrictLe r ω, ω (r + 1))
        (i := ⟨i, Finset.mem_Iic.mpr hi⟩) hir).symm
    · have hieq : i = r + 1 := by omega
      subst hieq
      exact (prefixStepEquiv_apply_last (frestrictLe r ω, ω (r + 1))).symm
  rw [trajLaw_def, hfac, ← Measure.map_map (prefixStepEquiv r _).measurable
      ((measurable_frestrictLe r).prodMk (measurable_pi_apply (r + 1))),
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]

lemma stepKernel_eq_dummyPolicy_of_not_hasStopped (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] (n : ℕ)
    {h : Iic n → StepCoord K 𝒴 𝒵} (hh : π.hasStopped n (alicePrefix n h) = false) :
    stepKernel π ν q n h = stepKernel π.dummyPolicy ν q n h := by
  have hctrl : ((π.effectiveCtrl n).comap (alicePrefix n) (measurable_alicePrefix n)) h =
      ((π.dummyPolicy.effectiveCtrl n).comap (alicePrefix n) (measurable_alicePrefix n)) h := by
    rw [Kernel.comap_apply, Kernel.comap_apply, Policy.effectiveCtrl_apply_of_not_hasStopped π hh,
      Policy.effectiveCtrl_dummyPolicy]
  ext s hs
  simp only [stepKernel]
  rw [Kernel.compProd_apply hs, Kernel.compProd_apply hs, hctrl]

/-- Exact prefix law coupling between `π` and its non-stopping dummy policy `π̃` on histories
that have not stopped before round `n`. -/
theorem trajLaw_map_frestrictLe_restrict_notStoppedBefore_eq_dummy (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] (n : ℕ) :
    ((trajLaw π ν q).map (frestrictLe n)).restrict {h | π.notStoppedBefore n h} =
      ((trajLaw π.dummyPolicy ν q).map (frestrictLe n)).restrict
        {h | π.notStoppedBefore n h} := by
  induction n with
  | zero =>
    have hmap (π' : Policy K 𝒴 Dec) :
        (trajLaw π' ν q).map (frestrictLe 0) =
          (initStepMeasure π' ν q).map
            (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ StepCoord K 𝒴 𝒵)).symm := by
      rw [trajLaw, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    have hinit : initStepMeasure π ν q = initStepMeasure π.dummyPolicy ν q := rfl
    rw [hmap π, hmap π.dummyPolicy, hinit]
  | succ m ih =>
    let g : (Iic m → StepCoord K 𝒴 𝒵) × StepCoord K 𝒴 𝒵 →
        (Iic (m + 1) → StepCoord K 𝒴 𝒵) :=
      fun p i ↦ if hi : i.1 ≤ m then p.1 ⟨i.1, Finset.mem_Iic.mpr hi⟩ else p.2
    have hg_meas : Measurable g := by
      refine Measurable.of_eval fun i ↦ ?_
      dsimp only [g]
      split_ifs <;> fun_prop
    have hfac (ω : ℕ → StepCoord K 𝒴 𝒵) :
        frestrictLe (m + 1) ω = g (frestrictLe m ω, ω (m + 1)) := by
      funext ⟨i, hi⟩
      rw [Finset.mem_Iic] at hi
      by_cases him : i ≤ m
      · simp [g, him]
      · have hieq : i = m + 1 := by omega
        simp [g, hieq]
    have hmap_eq (π' : Policy K 𝒴 Dec) :
        (trajLaw π' ν q).map (frestrictLe (m + 1)) =
          (((trajLaw π' ν q).map (frestrictLe m)) ⊗ₘ stepKernel π' ν q m).map g := by
      rw [trajLaw, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.map_map hg_meas (by fun_prop)]
      congr 1
      exact funext hfac
    ext s hs
    have hns_m := π.measurableSet_notStoppedBefore (𝒵 := 𝒵) m
    have hns_succ := π.measurableSet_notStoppedBefore (𝒵 := 𝒵) (m + 1)
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, hmap_eq π, hmap_eq π.dummyPolicy,
      Measure.map_apply hg_meas (hs.inter hns_succ),
      Measure.map_apply hg_meas (hs.inter hns_succ),
      Measure.compProd_apply (hg_meas (hs.inter hns_succ)),
      Measure.compProd_apply (hg_meas (hs.inter hns_succ))]
    have hp_eq (h : Iic m → StepCoord K 𝒴 𝒵) (z : StepCoord K 𝒴 𝒵) :
        restrictPrefix (Nat.le_succ m) (g (h, z)) = h := by
      funext ⟨i, hi⟩
      simp [g, Finset.mem_Iic.mp hi, restrictPrefix]
    have hset_eq (h : Iic m → StepCoord K 𝒴 𝒵) (y : StepCoord K 𝒴 𝒵) :
        π.notStoppedBefore (m + 1) (g (h, y)) ↔
          π.notStoppedBefore m h ∧ π.hasStopped m (alicePrefix m h) = false := by
      rw [π.notStoppedBefore_succ_iff m, hp_eq]
      constructor
      · intro hfalse
        refine ⟨fun k hk ↦ ?_, hfalse⟩
        rw [Bool.eq_false_iff, ne_eq, Policy.hasStopped_eq_true_iff] at hfalse
        by_contra hne
        have htrue : π.stopRule k (restrictPrefix hk.le (alicePrefix m h)) = true := by
          cases hval : π.stopRule k (restrictPrefix hk.le (alicePrefix m h)) <;> simp_all
        exact hfalse ⟨k, hk.le, htrue⟩
      · exact And.right
    have hkern_eq (π' : Policy K 𝒴 Dec)
        (hπ' : ∀ h, π.hasStopped m (alicePrefix m h) = false →
          stepKernel π' ν q m h = stepKernel π.dummyPolicy ν q m h) :
        (fun h : Iic m → StepCoord K 𝒴 𝒵 ↦
          (stepKernel π' ν q m h)
            (Prod.mk h ⁻¹' (g ⁻¹' (s ∩ {h' | π.notStoppedBefore (m + 1) h'})))) =
          Set.indicator {h | π.notStoppedBefore m h} (fun h ↦
            if π.hasStopped m (alicePrefix m h) = false then
              (stepKernel π.dummyPolicy ν q m h)
                (Prod.mk h ⁻¹' (g ⁻¹' (s ∩ {h' | π.notStoppedBefore (m + 1) h'})))
            else 0) := by
      funext h
      by_cases hm : π.notStoppedBefore m h
      · have hm' : h ∈ {h' | π.notStoppedBefore m h'} := hm
        simp only [Set.indicator_of_mem hm']
        split_ifs with hh
        · rw [hπ' h hh]
        · have hemp :
              Prod.mk h ⁻¹' (g ⁻¹' (s ∩ {h' | π.notStoppedBefore (m + 1) h'})) = ∅ := by
            ext y; simp [hset_eq h y, hh]
          rw [hemp, measure_empty]
      · have hm' : h ∉ {h' | π.notStoppedBefore m h'} := hm
        simp only [Set.indicator_of_notMem hm']
        have hemp :
            Prod.mk h ⁻¹' (g ⁻¹' (s ∩ {h' | π.notStoppedBefore (m + 1) h'})) = ∅ := by
          ext y; simp [hset_eq h y, hm]
        rw [hemp, measure_empty]
    rw [hkern_eq π (fun h hh ↦ stepKernel_eq_dummyPolicy_of_not_hasStopped π ν q m hh),
      hkern_eq π.dummyPolicy (fun _ _ ↦ rfl)]
    rw [lintegral_indicator hns_m, lintegral_indicator hns_m, ih]

/-- For any event `A` measurable up to round `n` that lies inside `{n ≤ stopIdx}`, `π` and `π̃`
assign `A` the exact same probability. -/
theorem trajLaw_eq_dummyPolicy_of_le_stopIdx (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] {n : ℕ}
    {B : Set (Iic n → StepCoord K 𝒴 𝒵)} (hB : MeasurableSet B)
    (hsub : B ⊆ {h | π.notStoppedBefore n h}) :
    (trajLaw π ν q) (frestrictLe n ⁻¹' B) =
      (trajLaw π.dummyPolicy ν q) (frestrictLe n ⁻¹' B) := by
  have h1 : (trajLaw π ν q) (frestrictLe n ⁻¹' B) =
      (((trajLaw π ν q).map (frestrictLe n)).restrict {h | π.notStoppedBefore n h}) B := by
    rw [Measure.restrict_apply hB, Set.inter_eq_left.mpr hsub,
      Measure.map_apply (measurable_frestrictLe n) hB]
  have h2 : (trajLaw π.dummyPolicy ν q) (frestrictLe n ⁻¹' B) =
      (((trajLaw π.dummyPolicy ν q).map (frestrictLe n)).restrict
        {h | π.notStoppedBefore n h}) B := by
    rw [Measure.restrict_apply hB, Set.inter_eq_left.mpr hsub,
      Measure.map_apply (measurable_frestrictLe n) hB]
  rw [h1, h2, trajLaw_map_frestrictLe_restrict_notStoppedBefore_eq_dummy]

/-- Post-stopping actions under `trajLaw π ν q` are almost surely equal to `0` at every round
strictly after `stopIdx`. -/
theorem trajLaw_ae_stopped_eq_zero (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] :
    ∀ᵐ ω ∂(trajLaw π ν q), ∀ m : ℕ, π.stopIdx ω < m → (ω m).1 = 0 := by
  have hnull (n : ℕ) :
      (trajLaw π ν q) {ω | π.stopIdx ω ≤ n ∧ (ω (n + 1)).1 ≠ 0} = 0 := by
    let S : Set ((Iic n → StepCoord K 𝒴 𝒵) × StepCoord K 𝒴 𝒵) :=
      {p | π.hasStopped n (alicePrefix n p.1) = true ∧ p.2.1 ≠ 0}
    have hS : MeasurableSet S :=
      ((((π.measurable_hasStopped n).comp (measurable_alicePrefix n)).comp measurable_fst)
        (measurableSet_singleton true)).inter
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton 0).compl)
    have hpre : {ω : ℕ → StepCoord K 𝒴 𝒵 | π.stopIdx ω ≤ n ∧ (ω (n + 1)).1 ≠ 0} =
        (fun ω ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹' S := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, π.stopIdx_le_iff_hasStopped]
      rfl
    have hmeas_pair :
        Measurable (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (frestrictLe n ω, ω (n + 1))) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    rw [hpre, ← Measure.map_apply hmeas_pair hS, trajLaw,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, Measure.compProd_apply hS]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun h ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hh : π.hasStopped n (alicePrefix n h) = true
    · have hemp : Prod.mk h ⁻¹' S =
          (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin (K + 1)))) := by
        ext x; simp [S, hh]
      rw [hemp, stepKernel,
        Kernel.compProd_apply (measurable_fst (measurableSet_singleton 0).compl),
        Kernel.comap_apply, Policy.effectiveCtrl, Kernel.piecewise_apply]
      have hmem : alicePrefix n h ∈ {h' | π.hasStopped n h' = true} := hh
      simp only [hmem, ↓reduceIte, Kernel.const_apply]
      rw [lintegral_dirac]
      have hemp0 : (Prod.mk (0 : Fin (K + 1)) : 𝒴 × 𝒵 → Fin (K + 1) × 𝒴 × 𝒵) ⁻¹'
          (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin (K + 1)))) = ∅ := by
        ext ⟨y, z⟩; simp
      rw [hemp0, measure_empty]
    · have hemp : Prod.mk h ⁻¹' S = ∅ := by ext x; simp [S, hh]
      simp [hemp]
  have hsub : {ω : ℕ → StepCoord K 𝒴 𝒵 | ¬ ∀ m : ℕ, π.stopIdx ω < m → (ω m).1 = 0} ⊆
      ⋃ n : ℕ, {ω | π.stopIdx ω ≤ n ∧ (ω (n + 1)).1 ≠ 0} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨m, hm⟩ := hω
    push Not at hm
    obtain ⟨hm_lt, hne⟩ := hm
    cases m with
    | zero =>
      exfalso
      cases hidx : π.stopIdx ω with
      | top => simp [hidx] at hm_lt
      | coe r => simp [hidx] at hm_lt
    | succ n =>
      refine Set.mem_iUnion.mpr ⟨n, ?_, hne⟩
      cases hidx : π.stopIdx ω with
      | top => simp [hidx] at hm_lt
      | coe r =>
        rw [hidx] at hm_lt
        change (r : WithTop ℕ) < ((n + 1 : ℕ) : WithTop ℕ) at hm_lt
        exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hm_lt))
  exact measure_mono_null hsub (measure_iUnion_null hnull)

/-- Almost surely under `trajLaw π ν q`, once `stopIdx ω ≤ n`, `armCount x (n + 1) ω` equals
`stoppedArmPulls x ω` for every non-null arm `x ≠ 0`. -/
theorem trajLaw_ae_armCount_eq_stoppedArmPulls (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] :
    ∀ᵐ ω ∂(trajLaw π ν q), ∀ (x : Fin (K + 1)) (n : ℕ),
      x ≠ 0 → π.stopIdx ω ≤ n → (armCount x (n + 1) ω : ℝ≥0∞) = π.stoppedArmPulls x ω := by
  filter_upwards [trajLaw_ae_stopped_eq_zero π ν q] with ω hω x n hx hn
  unfold armCount Policy.stoppedArmPulls
  have hsum :
      ∑' i : ℕ, (if (ω i).1 = x ∧ (i : WithTop ℕ) ≤ π.stopIdx ω then (1 : ℝ≥0∞) else 0) =
        ∑ i ∈ Finset.range (n + 1), if (ω i).1 = x then 1 else 0 := by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases le_or_gt (i : WithTop ℕ) (π.stopIdx ω) with hle | hgt
      · simp [hle]
      · have hzero := hω i hgt
        simp [hzero, hx.symm]
    · intro i hi
      have hgt : π.stopIdx ω < i :=
        lt_of_le_of_lt hn (WithTop.coe_lt_coe.mpr (by simpa [Finset.mem_range] using hi))
      have hzero := hω i hgt
      simp [hzero, hx.symm]
  rw [hsum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Under the null policy `π₀`, Willie's length-`n` observation law is `(q 0)^{\otimes n}`. -/
theorem zLaw_nullPolicy_eq_nullProdZ (d₀ : Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (n : ℕ) :
    zLaw (nullPolicy d₀) ν q n = nullProdZ (q 0) n := by
  have hz_obs (s : Set 𝒵) (hs : MeasurableSet s) :
      ((Measure.dirac (0 : Fin (K + 1))) ⊗ₘ obsKernel ν q)
        ((fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) ⁻¹' s) = q 0 s := by
    rw [Measure.compProd_apply ((by fun_prop : Measurable fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) hs),
      lintegral_dirac]
    have hpre : Prod.mk (0 : Fin (K + 1)) ⁻¹' ((fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) ⁻¹' s) =
        Prod.snd ⁻¹' s := rfl
    rw [hpre, obsKernel_apply, Measure.prod_apply (measurable_snd hs)]
    simp_rw [show ∀ x : 𝒴, Prod.mk x ⁻¹' (Prod.snd ⁻¹' s) = s from fun _ ↦ rfl]
    simp [lintegral_const]
  have hz_step (m : ℕ) (h : Iic m → StepCoord K 𝒴 𝒵) :
      (stepKernel (nullPolicy d₀) ν q m h).map (fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2) = q 0 := by
    ext s hs
    have heff : ((nullPolicy d₀ : Policy K 𝒴 Dec).effectiveCtrl m).comap (alicePrefix m)
        (measurable_alicePrefix m) h = Measure.dirac 0 := by
      rw [Kernel.comap_apply, Policy.effectiveCtrl, Kernel.piecewise_apply]
      split_ifs <;> rfl
    rw [Measure.map_apply (by fun_prop) hs, stepKernel,
      Kernel.compProd_apply ((by fun_prop : Measurable fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2) hs),
      heff, lintegral_dirac]
    have hpre : Prod.mk (0 : Fin (K + 1)) ⁻¹' ((fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) ⁻¹' s) =
        Prod.snd ⁻¹' s := rfl
    rw [Kernel.comap_apply, hpre, obsKernel_apply, Measure.prod_apply (measurable_snd hs)]
    simp_rw [show ∀ x : 𝒴, Prod.mk x ⁻¹' (Prod.snd ⁻¹' s) = s from fun _ ↦ rfl]
    simp [lintegral_const]
  have hz_init :
      (initStepMeasure (nullPolicy d₀) ν q).map (fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2) = q 0 := by
    ext s hs
    rw [initStepMeasure, Measure.map_apply (by fun_prop) hs]
    exact hz_obs s hs
  have hpi : ∀ (k : ℕ) (s : Fin k → Set 𝒵), (∀ i, MeasurableSet (s i)) →
      (zLaw (nullPolicy d₀) ν q k) (Set.univ.pi s) = ∏ i : Fin k, (q 0) (s i) := by
    intro k
    induction k with
    | zero =>
      intro s _
      have huniv : Set.univ.pi s = Set.univ := by ext f; simp
      simp [huniv, measure_univ]
    | succ m ih =>
      intro s hs
      cases m with
      | zero =>
        have hmap0 : (trajLaw (nullPolicy d₀) ν q).map (frestrictLe 0) =
            (initStepMeasure (nullPolicy d₀) ν q).map
              (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ StepCoord K 𝒴 𝒵)).symm := by
          rw [trajLaw, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
            Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
        have hmeas_eval :
            Measurable (fun h : Iic 0 → StepCoord K 𝒴 𝒵 ↦
              (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).2.2) :=
          measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
        have hbox : (zLaw (nullPolicy d₀) ν q 1) (Set.univ.pi s) =
            ((initStepMeasure (nullPolicy d₀) ν q).map (fun p ↦ p.2.2)) (s 0) := by
          rw [zLaw, Measure.map_apply (measurable_zProj 1) (MeasurableSet.univ_pi hs),
            Measure.map_apply (by fun_prop) (hs 0)]
          have hpre : zProj 1 ⁻¹' Set.univ.pi s =
              frestrictLe 0 ⁻¹'
                ((fun h : Iic 0 → StepCoord K 𝒴 𝒵 ↦
                  (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).2.2) ⁻¹' s 0) := by
            ext ω; simp [zProj, Fin.forall_fin_one]
          rw [hpre, ← Measure.map_apply (measurable_frestrictLe 0) (hmeas_eval (hs 0)), hmap0,
            Measure.map_apply (MeasurableEquiv.piUnique _).symm.measurable (hmeas_eval (hs 0))]
          rfl
        rw [hbox, hz_init, Fin.prod_univ_one]
      | succ r =>
        let sInit : Fin (r + 1) → Set 𝒵 := fun j ↦ s j.castSucc
        have hsInit : ∀ j, MeasurableSet (sInit j) := fun j ↦ hs j.castSucc
        let A : Set (Iic r → StepCoord K 𝒴 𝒵) :=
          {h | (fun j : Fin (r + 1) ↦
            (h ⟨j.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)⟩).2.2) ∈ Set.univ.pi sInit}
        have hproj_meas :
            Measurable (fun h : Iic r → StepCoord K 𝒴 𝒵 ↦
              fun j : Fin (r + 1) ↦
                (h ⟨j.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)⟩).2.2) :=
          Measurable.of_eval fun j ↦
            measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
        have hA : MeasurableSet A := hproj_meas (MeasurableSet.univ_pi hsInit)
        let B : Set ((Iic r → StepCoord K 𝒴 𝒵) × StepCoord K 𝒴 𝒵) :=
          {p | p.1 ∈ A ∧ p.2.2.2 ∈ s (Fin.last (r + 1))}
        have hB : MeasurableSet B :=
          (measurable_fst hA).inter
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)) (hs (Fin.last (r + 1))))
        have hpre : zProj (r + 2) ⁻¹' Set.univ.pi s =
            (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (frestrictLe r ω, ω (r + 1))) ⁻¹' B := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, B, A, zProj, sInit]
          exact ⟨fun H ↦ ⟨fun j ↦ H j.castSucc, H (Fin.last (r + 1))⟩,
            fun ⟨H₁, H₂⟩ j ↦ Fin.lastCases H₂ (fun k ↦ H₁ k) j⟩
        have hmeas_pair :
            Measurable (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (frestrictLe r ω, ω (r + 1))) :=
          (measurable_frestrictLe r).prodMk (measurable_pi_apply (r + 1))
        have hbox_init :
            ((trajLaw (nullPolicy d₀) ν q).map (frestrictLe r)) A =
              (zLaw (nullPolicy d₀) ν q (r + 1)) (Set.univ.pi sInit) := by
          rw [Measure.map_apply (measurable_frestrictLe r) hA, zLaw,
            Measure.map_apply (measurable_zProj (r + 1)) (MeasurableSet.univ_pi hsInit)]
          rfl
        have hlint :
            (fun h : Iic r → StepCoord K 𝒴 𝒵 ↦
              (stepKernel (nullPolicy d₀) ν q r h) (Prod.mk h ⁻¹' B)) =
                A.indicator (fun _ ↦ q 0 (s (Fin.last (r + 1)))) := by
          ext h
          by_cases hh : h ∈ A
          · simp only [Set.indicator_of_mem hh]
            have hslice : Prod.mk h ⁻¹' B =
                (fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) ⁻¹' s (Fin.last (r + 1)) := by
              ext p; simp [B, hh]
            rw [hslice, ← Measure.map_apply (by fun_prop) (hs (Fin.last (r + 1))), hz_step r h]
          · simp only [Set.indicator_of_notMem hh]
            have hemp : Prod.mk h ⁻¹' B = ∅ := by ext p; simp [B, hh]
            simp [hemp]
        rw [zLaw, Measure.map_apply (measurable_zProj (r + 2)) (MeasurableSet.univ_pi hs),
          hpre, ← Measure.map_apply hmeas_pair hB, trajLaw,
          ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
          Measure.compProd_apply hB, hlint, lintegral_indicator hA, setLIntegral_const, ← trajLaw,
          hbox_init, ih sInit hsInit, mul_comm, Fin.prod_univ_castSucc (n := r + 1)]
  rw [nullProdZ]
  exact (Measure.pi_eq fun s hs ↦ hpi n s hs).symm

end CausalPolicy

end Papers.arxiv_2311_12176
