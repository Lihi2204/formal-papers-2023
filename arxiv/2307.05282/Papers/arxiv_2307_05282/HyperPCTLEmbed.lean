module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05282.SyntaxSemantics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Embedding HyperPCTL into AHyperPCTL (Lemma 1, Part 1)

This module formalizes the first half of Lemma 1 (`main.tex:995-1006`): for every finite MDP `M`
and every HyperPCTL formula `φ`, there is a finite MDP `M'` (the bipartite double cover
`M.bipartiteCover` on `S × Bool`, which has zero self-loops while preserving exact step counts
across all parallel runs) and an AHyperPCTL formula `φ'` such that
`M ⊨_{HyperPCTL} φ ↔ M' ⊨_{AHyperPCTL} φ'`.

## Main definitions

* `BipartiteAP`: extended atomic propositions `AP ⊕ (S × Bool) ⊕ Unit` adding unique state labels
  `a_u` and a parity label `even`.
* `MDP.bipartiteCover`: bipartite double cover `M'` on `S × Bool` with zero self-loops.
* `translateHyperPCTLWith`, `translateHyperPCTL`, `translateRatHyperPCTLWith`: formula translations
  from HyperPCTL (and its rational-arithmetic fragment) to AHyperPCTL.
* `SchedFormula.mapAP`: atomic-proposition renaming for closed AHyperPCTL formulas.

## Main results

* `hyperPCTL_iff_translate_aHyperPCTL`: `M.SatisfiesHyperPCTL φ ↔ M.bipartiteCover.Satisfies φ'`.
* `ratHyperPCTL_iff_translate_ratAHyperPCTLWith`: computable rational-fragment specialization used
  in the undecidability proof (Theorem 1).
* `MDP.satisfies_mapAP_iff`: invariance of AHyperPCTL satisfaction under injective AP renaming.
-/

public section

namespace Papers.arxiv_2307_05282

open scoped BigOperators ENNReal

/-! ### Atomic-Proposition Renaming on Closed AHyperPCTL Formulas -/

/-- Rename atomic propositions in a `StutterFormula`. -/
def StutterFormula.mapAP {AP₁ AP₂ : Type*} {nState nStut : ℕ} (g : AP₁ → AP₂) :
    StutterFormula AP₁ nState nStut → StutterFormula AP₂ nState nStut
  | .forallStut v φ => .forallStut v (φ.mapAP g)
  | .existsStut v φ => .existsStut v (φ.mapAP g)
  | .ofNQ φ => .ofNQ (φ.mapAP g)

/-- Rename atomic propositions in a `StateFormula`. -/
def StateFormula.mapAP {AP₁ AP₂ : Type*} {nSched nState : ℕ} (g : AP₁ → AP₂) :
    StateFormula AP₁ nSched nState → StateFormula AP₂ nSched nState
  | .forallState v φ => .forallState v (φ.mapAP g)
  | .existsState v φ => .existsState v (φ.mapAP g)
  | .ofStut φ => .ofStut (φ.mapAP g)

/-- Rename atomic propositions in a `SchedFormula`. -/
def SchedFormula.mapAP {AP₁ AP₂ : Type*} {nSched : ℕ} (g : AP₁ → AP₂) :
    SchedFormula AP₁ nSched → SchedFormula AP₂ nSched
  | .forallSched φ => .forallSched (φ.mapAP g)
  | .existsSched φ => .existsSched (φ.mapAP g)
  | .ofState φ => .ofState (φ.mapAP g)

/-- Rename atomic propositions in a `RatStutterFormula`. -/
@[expose] def RatStutterFormula.mapAP {AP₁ AP₂ : Type*} {nState nStut : ℕ} (g : AP₁ → AP₂) :
    RatStutterFormula AP₁ nState nStut → RatStutterFormula AP₂ nState nStut
  | .forallStut v φ => .forallStut v (φ.mapAP g)
  | .existsStut v φ => .existsStut v (φ.mapAP g)
  | .ofNQ φ => .ofNQ (φ.mapAP g)

/-- Rename atomic propositions in a `RatStateFormula`. -/
@[expose] def RatStateFormula.mapAP {AP₁ AP₂ : Type*} {nSched nState : ℕ} (g : AP₁ → AP₂) :
    RatStateFormula AP₁ nSched nState → RatStateFormula AP₂ nSched nState
  | .forallState v φ => .forallState v (φ.mapAP g)
  | .existsState v φ => .existsState v (φ.mapAP g)
  | .ofStut φ => .ofStut (φ.mapAP g)

/-- Rename atomic propositions in a `RatSchedFormula`. -/
@[expose] def RatSchedFormula.mapAP {AP₁ AP₂ : Type*} {nSched : ℕ} (g : AP₁ → AP₂) :
    RatSchedFormula AP₁ nSched → RatSchedFormula AP₂ nSched
  | .forallSched φ => .forallSched (φ.mapAP g)
  | .existsSched φ => .existsSched (φ.mapAP g)
  | .ofState φ => .ofState (φ.mapAP g)

theorem RatStutterFormula.toStutter_mapAP {AP₁ AP₂ : Type*} {nState nStut : ℕ} (g : AP₁ → AP₂)
    (φ : RatStutterFormula AP₁ nState nStut) : (φ.mapAP g).toStutter = φ.toStutter.mapAP g := by
  induction φ with
  | forallStut v φ ih => simp [RatStutterFormula.mapAP, StutterFormula.mapAP, ih]
  | existsStut v φ ih => simp [RatStutterFormula.mapAP, StutterFormula.mapAP, ih]
  | ofNQ φ => simp [RatStutterFormula.mapAP, StutterFormula.mapAP, RatNQFormula.toNQ_mapAP]

theorem RatStateFormula.toState_mapAP {AP₁ AP₂ : Type*} {nSched nState : ℕ} (g : AP₁ → AP₂)
    (φ : RatStateFormula AP₁ nSched nState) : (φ.mapAP g).toState = φ.toState.mapAP g := by
  induction φ with
  | forallState v φ ih => simp [RatStateFormula.mapAP, StateFormula.mapAP, ih]
  | existsState v φ ih => simp [RatStateFormula.mapAP, StateFormula.mapAP, ih]
  | ofStut φ => simp [RatStateFormula.mapAP, StateFormula.mapAP, RatStutterFormula.toStutter_mapAP]

theorem RatSchedFormula.toSched_mapAP {AP₁ AP₂ : Type*} {nSched : ℕ} (g : AP₁ → AP₂)
    (φ : RatSchedFormula AP₁ nSched) : (φ.mapAP g).toSched = φ.toSched.mapAP g := by
  induction φ with
  | forallSched φ ih => simp [RatSchedFormula.mapAP, SchedFormula.mapAP, ih]
  | existsSched φ ih => simp [RatSchedFormula.mapAP, SchedFormula.mapAP, ih]
  | ofState φ => simp [RatSchedFormula.mapAP, SchedFormula.mapAP, RatStateFormula.toState_mapAP]

namespace MDP

variable {S AP₁ AP₂ Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]

/-- Map atomic propositions of an MDP along `g : AP₁ → AP₂` without changing transitions. -/
def mapAP (M : MDP S AP₁ Act) (g : AP₁ → AP₂) : MDP S AP₂ Act where
  label s := g '' M.label s
  trans := M.trans
  trans_nonneg := M.trans_nonneg
  enabled_nonempty := M.enabled_nonempty
  sum_eq_one_or_zero := M.sum_eq_one_or_zero

@[simp] theorem mapAP_label (M : MDP S AP₁ Act) (g : AP₁ → AP₂) (s : S) :
    (M.mapAP g).label s = g '' M.label s := by unfold mapAP; rfl

@[simp] theorem mapAP_trans (M : MDP S AP₁ Act) (g : AP₁ → AP₂) (s : S) (α : Act) (s' : S) :
    (M.mapAP g).trans s α s' = M.trans s α s' := by unfold mapAP; rfl

/-- Transport a scheduler across `MDP.mapAP` (identical transition structure). -/
@[expose]
def castSchedulerMapAP {M : MDP S AP₁ Act} (g : AP₁ → AP₂) (σ : Scheduler.{0} M) :
    Scheduler.{0} (M.mapAP g) where
  Mode := σ.Mode
  mode_nonempty := σ.mode_nonempty
  mode_countable := σ.mode_countable
  modef := σ.modef
  init := σ.init
  act := σ.act
  act_nonneg := σ.act_nonneg
  act_eq_zero_of_not_enabled q s α hnot := by
    apply σ.act_eq_zero_of_not_enabled q s α
    intro hen
    exact hnot ((mem_enabledActions_iff (M.mapAP g) s α).2 ((mem_enabledActions_iff M s α).1 hen))
  sum_act_eq_one := σ.sum_act_eq_one

/-- Transport a scheduler back from `MDP.mapAP`. -/
@[expose]
def uncastSchedulerMapAP {M : MDP S AP₁ Act} (g : AP₁ → AP₂) (σ : Scheduler.{0} (M.mapAP g)) :
    Scheduler.{0} M where
  Mode := σ.Mode
  mode_nonempty := σ.mode_nonempty
  mode_countable := σ.mode_countable
  modef := σ.modef
  init := σ.init
  act := σ.act
  act_nonneg := σ.act_nonneg
  act_eq_zero_of_not_enabled q s α hnot := by
    apply σ.act_eq_zero_of_not_enabled q s α
    intro hen
    exact hnot ((mem_enabledActions_iff M s α).2 ((mem_enabledActions_iff (M.mapAP g) s α).1 hen))
  sum_act_eq_one := σ.sum_act_eq_one

/-- Transport a stutter-scheduler across `MDP.mapAP`. -/
@[expose]
def castStutterMapAP {M : MDP S AP₁ Act} (g : AP₁ → AP₂) (τ : StutterScheduler.{0} M) :
    StutterScheduler.{0} (M.mapAP g) where
  Mode := τ.Mode
  mode_nonempty := τ.mode_nonempty
  mode_countable := τ.mode_countable
  modef := τ.modef
  init := τ.init
  act := τ.act
  act_nonneg := τ.act_nonneg
  act_stutter_add_proceed := τ.act_stutter_add_proceed

/-- Transport a stutter-scheduler back from `MDP.mapAP`. -/
@[expose]
def uncastStutterMapAP {M : MDP S AP₁ Act} (g : AP₁ → AP₂) (τ : StutterScheduler.{0} (M.mapAP g)) :
    StutterScheduler.{0} M where
  Mode := τ.Mode
  mode_nonempty := τ.mode_nonempty
  mode_countable := τ.mode_countable
  modef := τ.modef
  init := τ.init
  act := τ.act
  act_nonneg := τ.act_nonneg
  act_stutter_add_proceed := τ.act_stutter_add_proceed

private theorem mapAP_isFairStutter_iff (M : MDP S AP₁ Act) (g : AP₁ → AP₂)
    (σ : Scheduler.{0} M) (τ : StutterScheduler.{0} M) :
    (M.mapAP g).isFairStutter (castSchedulerMapAP g σ) (castStutterMapAP g τ) ↔
      M.isFairStutter σ τ := by
  rw [isFairStutter_iff, isFairStutter_iff]
  refine forall_congr' fun s => ?_
  let f : (castSchedulerMapAP g σ).Mode × (castStutterMapAP g τ).Mode × S × StutterDecision →
      σ.Mode × τ.Mode × S × StutterDecision := fun y => (y.1, y.2.1, y.2.2)
  let _ : MeasurableSpace ((castSchedulerMapAP g σ).Mode ×
      (castStutterMapAP g τ).Mode × S × StutterDecision) := ⊤
  let _ : MeasurableSpace (σ.Mode × τ.Mode × S × StutterDecision) := ⊤
  have hmap := DTMC.pathMeasure_map_comp
    ((M.mapAP g).stutterStepDTMC (castSchedulerMapAP g σ) (castStutterMapAP g τ))
    (M.stutterStepDTMC σ τ) f
    (fun y => MDP.stutterStepDTMC_chain_map_of_trans_eq (M.mapAP g) M rfl
      (castSchedulerMapAP g σ) σ (castStutterMapAP g τ) τ id id
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) y)
    ((castSchedulerMapAP g σ).init s, (castStutterMapAP g τ).init s, s, .proceed)
  let E : Set (ℕ → σ.Mode × τ.Mode × S × StutterDecision) :=
    {π | ∃ k : ℕ, ∀ t ≥ k, (π (t + 1)).2.2.2 = .stutter}
  have hmeasE : MeasurableSet E := by
    have heq : E = ⋃ k : ℕ, ⋂ t : ℕ, ⋂ (_ : t ≥ k),
        (fun π : ℕ → σ.Mode × τ.Mode × S × StutterDecision => π (t + 1)) ⁻¹'
          {y | y.2.2.2 = .stutter} := by
      ext π; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun t =>
      MeasurableSet.iInter fun _ => MeasurableSet.preimage trivial (measurable_pi_apply (t + 1))
  have hm : Measurable (fun (π : ℕ → (castSchedulerMapAP g σ).Mode ×
      (castStutterMapAP g τ).Mode × S × StutterDecision) (n : ℕ) => f (π n)) :=
    measurable_pi_iff.2 fun n => (Measurable.of_discrete (f := f)).comp (measurable_pi_apply n)
  have hval := congrArg (fun μ => μ E) hmap
  rw [MeasureTheory.Measure.map_apply hm hmeasE] at hval
  change ((M.mapAP g).stutterStepDTMC (castSchedulerMapAP g σ) (castStutterMapAP g τ)).pathMeasure
      ((castSchedulerMapAP g σ).init s, (castStutterMapAP g τ).init s, s, .proceed)
      ((fun π n => f (π n)) ⁻¹' E) = 0 ↔
    (M.stutterStepDTMC σ τ).pathMeasure (σ.init s, τ.init s, s, .proceed) E = 0
  rw [hval]
  rfl

private def castExpMapAP {M : MDP S AP₁ Act} (g : AP₁ → AP₂) (e : Experiment M) :
    Experiment (M.mapAP g) :=
  ⟨castSchedulerMapAP g e.sched, castStutterMapAP g e.stut, e.state⟩

private theorem snoc_castExpMapAP {M : MDP S AP₁ Act} (g : AP₁ → AP₂) {k : ℕ}
    (exps : Fin k → Experiment M) (e : Experiment M) :
    @Fin.snoc _ (fun _ => Experiment (M.mapAP g)) (fun i => castExpMapAP g (exps i))
      (castExpMapAP g e) =
    fun i => castExpMapAP g (@Fin.snoc _ (fun _ => Experiment M) exps e i) := by
  funext i; refine Fin.lastCases ?_ ?_ i <;> simp

private theorem mapAP_satStutter_iff (M : MDP S AP₁ Act) (g : AP₁ → AP₂) (hg : Function.Injective g)
    {nState nStut : ℕ} (sEnv : Fin nState → Scheduler.{0} M × S)
    (exps : Fin nStut → Experiment M) (φ : StutterFormula AP₁ nState nStut) :
    (M.mapAP g).satStutter (fun i => (castSchedulerMapAP g (sEnv i).1, (sEnv i).2))
        (fun i => castExpMapAP g (exps i)) (φ.mapAP g) ↔
      M.satStutter sEnv exps φ := by
  induction φ with
  | forallStut v φ ih =>
    rw [StutterFormula.mapAP, satStutter_forallStut, satStutter_forallStut]
    have hstep : ∀ τ : StutterScheduler.{0} M,
        (M.mapAP g).satStutter (fun i => (castSchedulerMapAP g (sEnv i).1, (sEnv i).2))
          (@Fin.snoc _ (fun _ => Experiment (M.mapAP g)) (fun i => castExpMapAP g (exps i))
            ⟨castSchedulerMapAP g (sEnv v).1, castStutterMapAP g τ,
              ((castSchedulerMapAP g (sEnv v).1).init (sEnv v).2,
                (castStutterMapAP g τ).init (sEnv v).2, (sEnv v).2)⟩) (φ.mapAP g) ↔
        M.satStutter sEnv (@Fin.snoc _ (fun _ => Experiment M) exps
          ⟨(sEnv v).1, τ, ((sEnv v).1.init (sEnv v).2, τ.init (sEnv v).2, (sEnv v).2)⟩) φ := by
      intro τ
      have harg : (⟨castSchedulerMapAP g (sEnv v).1, castStutterMapAP g τ,
          ((castSchedulerMapAP g (sEnv v).1).init (sEnv v).2,
            (castStutterMapAP g τ).init (sEnv v).2, (sEnv v).2)⟩ : Experiment (M.mapAP g)) =
          castExpMapAP g
            ⟨(sEnv v).1, τ, ((sEnv v).1.init (sEnv v).2, τ.init (sEnv v).2, (sEnv v).2)⟩ := rfl
      rw [harg, snoc_castExpMapAP]
      exact ih _
    constructor
    · intro h τ hfair
      exact (hstep τ).1 (h (castStutterMapAP g τ) ((mapAP_isFairStutter_iff M g _ _).2 hfair))
    · intro h τ' hfair'
      let τ : StutterScheduler.{0} M := uncastStutterMapAP g τ'
      have hτeq : castStutterMapAP g τ = τ' := by cases τ'; rfl
      rw [← hτeq] at hfair' ⊢
      exact (hstep τ).2 (h τ ((mapAP_isFairStutter_iff M g _ _).1 hfair'))
  | existsStut v φ ih =>
    rw [StutterFormula.mapAP, satStutter_existsStut, satStutter_existsStut]
    have hstep : ∀ τ : StutterScheduler.{0} M,
        (M.mapAP g).satStutter (fun i => (castSchedulerMapAP g (sEnv i).1, (sEnv i).2))
          (@Fin.snoc _ (fun _ => Experiment (M.mapAP g)) (fun i => castExpMapAP g (exps i))
            ⟨castSchedulerMapAP g (sEnv v).1, castStutterMapAP g τ,
              ((castSchedulerMapAP g (sEnv v).1).init (sEnv v).2,
                (castStutterMapAP g τ).init (sEnv v).2, (sEnv v).2)⟩) (φ.mapAP g) ↔
        M.satStutter sEnv (@Fin.snoc _ (fun _ => Experiment M) exps
          ⟨(sEnv v).1, τ, ((sEnv v).1.init (sEnv v).2, τ.init (sEnv v).2, (sEnv v).2)⟩) φ := by
      intro τ
      have harg : (⟨castSchedulerMapAP g (sEnv v).1, castStutterMapAP g τ,
          ((castSchedulerMapAP g (sEnv v).1).init (sEnv v).2,
            (castStutterMapAP g τ).init (sEnv v).2, (sEnv v).2)⟩ : Experiment (M.mapAP g)) =
          castExpMapAP g
            ⟨(sEnv v).1, τ, ((sEnv v).1.init (sEnv v).2, τ.init (sEnv v).2, (sEnv v).2)⟩ := rfl
      rw [harg, snoc_castExpMapAP]
      exact ih _
    constructor
    · rintro ⟨τ', hfair', hspec⟩
      let τ : StutterScheduler.{0} M := uncastStutterMapAP g τ'
      have hτeq : castStutterMapAP g τ = τ' := by cases τ'; rfl
      rw [← hτeq] at hfair' hspec
      exact ⟨τ, (mapAP_isFairStutter_iff M g _ _).1 hfair', (hstep τ).1 hspec⟩
    · rintro ⟨τ, hfair, hspec⟩
      exact ⟨castStutterMapAP g τ, (mapAP_isFairStutter_iff M g _ _).2 hfair, (hstep τ).2 hspec⟩
  | ofNQ φ =>
    rw [StutterFormula.mapAP, satStutter_ofNQ, satStutter_ofNQ]
    let D₁ := M.inducedProductDTMC (fun i => (exps i).sched) (fun i => (exps i).stut)
    let D₂ := (M.mapAP g).inducedProductDTMC
      (fun i => (castExpMapAP g (exps i)).sched) (fun i => (castExpMapAP g (exps i)).stut)
    let D₁g : DTMC (∀ i, (exps i).sched.Mode × (exps i).stut.Mode × S) (Σ _ : Fin _, AP₂) :=
      { chain := D₁.chain
        label := fun x => {p | p.2 ∈ g '' M.label (x p.1).2.2} }
    have h1 : D₁g.satNQ (fun i => (exps i).state) (φ.mapAP g) ↔
        D₁.satNQ (fun i => (exps i).state) φ := by
      refine (DTMC.satNQ_mapAP_iff D₁ D₁g g rfl ?_).1 φ (fun i => (exps i).state)
      intro x i a
      change g a ∈ g '' M.label (x i).2.2 ↔ (⟨i, a⟩ : Σ _ : Fin _, AP₁) ∈ D₁.label x
      rw [inducedProductDTMC_label_iff]
      exact hg.mem_set_image
    let fi : ∀ i, (castExpMapAP g (exps i)).sched.Mode × (castExpMapAP g (exps i)).stut.Mode × S →
        (exps i).sched.Mode × (exps i).stut.Mode × S := fun _ w => (w.1, w.2.1, w.2.2)
    let F : (∀ i, (castExpMapAP g (exps i)).sched.Mode × (castExpMapAP g (exps i)).stut.Mode × S) →
        (∀ i, (exps i).sched.Mode × (exps i).stut.Mode × S) := fun x i => fi i (x i)
    have h2 : D₂.satNQ (fun i => (castExpMapAP g (exps i)).state) (φ.mapAP g) ↔
        D₁g.satNQ (F fun i => (castExpMapAP g (exps i)).state) (φ.mapAP g) := by
      refine DTMC.satNQ_of_map_comp D₂ D₁g F ?_ ?_ (φ.mapAP g) _
      · intro x
        ext ⟨i, a⟩
        change (⟨i, a⟩ : Σ _ : Fin _, AP₂) ∈ D₂.label x ↔ a ∈ g '' M.label (F x i).2.2
        rw [inducedProductDTMC_label_iff]
        rfl
      · intro x
        change (D₂.chain x).map (fun z i => fi i (z i)) = D₁.chain (F x)
        rw [inducedProductDTMC_chain_step, inducedProductDTMC_chain_step, pmfPi_map_comp]
        congr 1
        funext i
        rw [← stutterStepDTMC_chain_map_proj _ _ _ ((x i).1, (x i).2.1, (x i).2.2, .proceed),
          ← stutterStepDTMC_chain_map_proj _ _ _
            ((F x i).1, (F x i).2.1, (F x i).2.2, .proceed), PMF.map_comp]
        have hstep := MDP.stutterStepDTMC_chain_map_of_trans_eq (M.mapAP g) M rfl
          (castExpMapAP g (exps i)).sched (exps i).sched
          (castExpMapAP g (exps i)).stut (exps i).stut id id
          (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
          ((x i).1, (x i).2.1, (x i).2.2, .proceed)
        dsimp only [id_eq] at hstep
        change PMF.map (fi i ∘ fun y => (y.1, y.2.1, y.2.2.1))
            (((M.mapAP g).stutterStepDTMC (castExpMapAP g (exps i)).sched
              (castExpMapAP g (exps i)).stut).chain ((x i).1, (x i).2.1, (x i).2.2, .proceed)) =
          PMF.map (fun y => (y.1, y.2.1, y.2.2.1))
            ((M.stutterStepDTMC (exps i).sched (exps i).stut).chain
              ((x i).1, (x i).2.1, (x i).2.2, .proceed))
        rw [← hstep, PMF.map_comp]
        rfl
    exact h2.trans h1

private theorem snoc_castSEnv {M : MDP S AP₁ Act} (g : AP₁ → AP₂) {k : ℕ}
    (sEnv : Fin k → Scheduler.{0} M × S) (p : Scheduler.{0} M × S) :
    @Fin.snoc _ (fun _ => Scheduler.{0} (M.mapAP g) × S)
      (fun i => (castSchedulerMapAP g (sEnv i).1, (sEnv i).2))
      (castSchedulerMapAP g p.1, p.2) =
    fun i => (castSchedulerMapAP g (@Fin.snoc _ (fun _ => Scheduler.{0} M × S) sEnv p i).1,
      (@Fin.snoc _ (fun _ => Scheduler.{0} M × S) sEnv p i).2) := by
  funext i; refine Fin.lastCases ?_ ?_ i <;> simp

private theorem mapAP_satState_iff (M : MDP S AP₁ Act) (g : AP₁ → AP₂) (hg : Function.Injective g)
    {nSched nState : ℕ} (σEnv : Fin nSched → Scheduler.{0} M)
    (sEnv : Fin nState → Scheduler.{0} M × S) (φ : StateFormula AP₁ nSched nState) :
    (M.mapAP g).satState (fun i => castSchedulerMapAP g (σEnv i))
        (fun i => (castSchedulerMapAP g (sEnv i).1, (sEnv i).2)) (φ.mapAP g) ↔
      M.satState σEnv sEnv φ := by
  induction φ with
  | forallState v φ ih =>
    rw [StateFormula.mapAP, satState_forallState, satState_forallState]
    refine forall_congr' fun s => ?_
    rw [snoc_castSEnv g sEnv (σEnv v, s)]; exact ih _
  | existsState v φ ih =>
    rw [StateFormula.mapAP, satState_existsState, satState_existsState]
    refine exists_congr fun s => ?_
    rw [snoc_castSEnv g sEnv (σEnv v, s)]; exact ih _
  | ofStut φ =>
    rw [StateFormula.mapAP, satState_ofStut, satState_ofStut]
    have h0 : (Fin.elim0 : Fin 0 → Experiment (M.mapAP g)) =
        fun i => castExpMapAP g (Fin.elim0 i) := by
      funext i; exact Fin.elim0 i
    rw [h0]
    exact mapAP_satStutter_iff M g hg sEnv Fin.elim0 φ

private theorem snoc_castSched {M : MDP S AP₁ Act} (g : AP₁ → AP₂) {k : ℕ}
    (σEnv : Fin k → Scheduler.{0} M) (σ : Scheduler.{0} M) :
    @Fin.snoc _ (fun _ => Scheduler.{0} (M.mapAP g))
      (fun i => castSchedulerMapAP g (σEnv i)) (castSchedulerMapAP g σ) =
    fun i => castSchedulerMapAP g (@Fin.snoc _ (fun _ => Scheduler.{0} M) σEnv σ i) := by
  funext i; refine Fin.lastCases ?_ ?_ i <;> simp

private theorem mapAP_satSched_iff (M : MDP S AP₁ Act) (g : AP₁ → AP₂) (hg : Function.Injective g)
    {nSched : ℕ} (σEnv : Fin nSched → Scheduler.{0} M) (φ : SchedFormula AP₁ nSched) :
    (M.mapAP g).satSched (fun i => castSchedulerMapAP g (σEnv i)) (φ.mapAP g) ↔
      M.satSched σEnv φ := by
  induction φ with
  | forallSched φ ih =>
    rw [SchedFormula.mapAP, satSched_forallSched, satSched_forallSched]
    constructor
    · intro h σ
      have hspec := h (castSchedulerMapAP g σ)
      rw [snoc_castSched] at hspec; exact (ih _).1 hspec
    · intro h σ'
      let σ : Scheduler.{0} M := uncastSchedulerMapAP g σ'
      have hσeq : castSchedulerMapAP g σ = σ' := by cases σ'; rfl
      rw [← hσeq, snoc_castSched]; exact (ih _).2 (h σ)
  | existsSched φ ih =>
    rw [SchedFormula.mapAP, satSched_existsSched, satSched_existsSched]
    constructor
    · rintro ⟨σ', hspec⟩
      let σ : Scheduler.{0} M := uncastSchedulerMapAP g σ'
      have hσeq : castSchedulerMapAP g σ = σ' := by cases σ'; rfl
      rw [← hσeq, snoc_castSched] at hspec; exact ⟨σ, (ih _).1 hspec⟩
    · rintro ⟨σ, hspec⟩
      refine ⟨castSchedulerMapAP g σ, ?_⟩
      rw [snoc_castSched]; exact (ih _).2 hspec
  | ofState φ =>
    rw [SchedFormula.mapAP, satSched_ofState, satSched_ofState]
    have h0 : (Fin.elim0 : Fin 0 → Scheduler.{0} (M.mapAP g) × S) =
        fun i => (castSchedulerMapAP g ((Fin.elim0 : Fin 0 → Scheduler.{0} M × S) i).1,
          ((Fin.elim0 : Fin 0 → Scheduler.{0} M × S) i).2) := by
      funext i; exact Fin.elim0 i
    rw [h0]
    exact mapAP_satState_iff M g hg σEnv Fin.elim0 φ

/-- **Injective AP-renaming invariance**: renaming atomic propositions along an injective map
`g : AP₁ → AP₂` preserves AHyperPCTL satisfaction. -/
theorem satisfies_mapAP_iff (M : MDP S AP₁ Act) (g : AP₁ → AP₂) (hg : Function.Injective g)
    (φ : AHyperPCTLFormula AP₁) :
    (M.mapAP g).Satisfies (φ.mapAP g) ↔ M.Satisfies φ := by
  rw [satisfies_iff, satisfies_iff]
  have h0 : (Fin.elim0 : Fin 0 → Scheduler.{0} (M.mapAP g)) =
      fun i => castSchedulerMapAP g (Fin.elim0 i) := by
    funext i; exact Fin.elim0 i
  rw [h0]
  exact mapAP_satSched_iff M g hg Fin.elim0 φ

end MDP

/-! ### Bipartite Double Cover `M.bipartiteCover` (Self-Loop-Free Step-Preserving Lift) -/

/-- Extended atomic propositions for the bipartite double cover of an MDP `M`:
original propositions `Sum.inl a`, unique state labels `Sum.inr (Sum.inl (s, b))`, and the
even-layer parity label `Sum.inr (Sum.inr ())`. -/
abbrev BipartiteAP (S AP : Type*) := AP ⊕ (S × Bool) ⊕ Unit

namespace MDP

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]

/-- Bipartite double cover `M'` of `M` on `S × Bool`: every transition flips the parity bit
`b ↦ !b`, so `M'` has zero self-loops while preserving exact step counts along all paths. -/
def bipartiteCover (M : MDP S AP Act) : MDP (S × Bool) (BipartiteAP S AP) Act where
  label u :=
    (Sum.inl '' M.label u.1) ∪ {Sum.inr (Sum.inl u)} ∪
      (if u.2 = false then {Sum.inr (Sum.inr ())} else ∅)
  trans u α v := if v.2 = !u.2 then M.trans u.1 α v.1 else 0
  trans_nonneg u α v := by
    split_ifs
    · exact M.trans_nonneg u.1 α v.1
    · exact le_rfl
  enabled_nonempty u := by
    rcases M.enabled_nonempty u.1 with ⟨α, hα⟩
    refine ⟨α, ?_⟩
    rw [Fintype.sum_prod_type]
    simpa [Fintype.sum_bool, Bool.not_eq_true'] using
      (Finset.sum_congr rfl fun s' _ => by cases u.2 <;> simp).trans hα
  sum_eq_one_or_zero u α := by
    rw [Fintype.sum_prod_type]
    have hsum : (∑ s' : S, ∑ b : Bool, if b = !u.2 then M.trans u.1 α s' else 0) =
        ∑ s' : S, M.trans u.1 α s' :=
      Finset.sum_congr rfl fun s' _ => by cases u.2 <;> simp
    rw [hsum]; exact M.sum_eq_one_or_zero u.1 α

@[simp] theorem bipartiteCover_label (M : MDP S AP Act) (u : S × Bool) :
    M.bipartiteCover.label u =
      (Sum.inl '' M.label u.1) ∪ {Sum.inr (Sum.inl u)} ∪
        (if u.2 = false then {Sum.inr (Sum.inr ())} else ∅) := by unfold bipartiteCover; rfl

theorem bipartiteCover_trans (M : MDP S AP Act) (u : S × Bool) (α : Act) (v : S × Bool) :
    M.bipartiteCover.trans u α v = if v.2 = !u.2 then M.trans u.1 α v.1 else 0 := by
  unfold bipartiteCover; rfl

theorem bipartiteCover_trans_self (M : MDP S AP Act) (u : S × Bool) (α : Act) :
    M.bipartiteCover.trans u α u = 0 := by
  rw [bipartiteCover_trans]
  have hne : u.2 ≠ !u.2 := by cases u.2 <;> decide
  simp [hne]

theorem bipartiteCover_enabledActions (M : MDP S AP Act) (u : S × Bool) :
    M.bipartiteCover.enabledActions u = M.enabledActions u.1 := by
  ext α
  rw [mem_enabledActions_iff, mem_enabledActions_iff]
  have hsum : (∑ v : S × Bool, M.bipartiteCover.trans u α v) = ∑ s' : S, M.trans u.1 α s' := by
    simp_rw [bipartiteCover_trans]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Fintype.sum_bool]
    cases u.2 <;> simp
  rw [hsum]

theorem bipartiteCover_label_inl_iff (M : MDP S AP Act) (u : S × Bool) (a : AP) :
    (Sum.inl a : BipartiteAP S AP) ∈ M.bipartiteCover.label u ↔ a ∈ M.label u.1 := by
  change Sum.inl a ∈ (Sum.inl '' M.label u.1) ∪ {Sum.inr (Sum.inl u)} ∪
      (if u.2 = false then {Sum.inr (Sum.inr ())} else ∅) ↔ a ∈ M.label u.1
  split_ifs <;> simp

theorem bipartiteCover_label_state_iff (M : MDP S AP Act) (u v : S × Bool) :
    (Sum.inr (Sum.inl v) : BipartiteAP S AP) ∈ M.bipartiteCover.label u ↔ v = u := by
  change Sum.inr (Sum.inl v) ∈ (Sum.inl '' M.label u.1) ∪ {Sum.inr (Sum.inl u)} ∪
      (if u.2 = false then {Sum.inr (Sum.inr ())} else ∅) ↔ v = u
  split_ifs <;> simp

theorem bipartiteCover_label_even_iff (M : MDP S AP Act) (u : S × Bool) :
    (Sum.inr (Sum.inr ()) : BipartiteAP S AP) ∈ M.bipartiteCover.label u ↔ u.2 = false := by
  change Sum.inr (Sum.inr ()) ∈ (Sum.inl '' M.label u.1) ∪ {Sum.inr (Sum.inl u)} ∪
      (if u.2 = false then {Sum.inr (Sum.inr ())} else ∅) ↔ u.2 = false
  split_ifs with hb <;> simp [hb]

end MDP

/-! ### Scheduler Correspondence on the Bipartite Double Cover -/

section BipartiteSched

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]

/-- Lift a scheduler `σ` on `M` to `M.bipartiteCover` by ignoring the parity bit. -/
@[expose]
def Scheduler.liftBipartite {M : MDP S AP Act} (σ : Scheduler.{0} M) :
    Scheduler.{0} M.bipartiteCover where
  Mode := σ.Mode
  mode_nonempty := σ.mode_nonempty
  mode_countable := σ.mode_countable
  modef q u := σ.modef q u.1
  init u := σ.init u.1
  act q u α := σ.act q u.1 α
  act_nonneg q u α := σ.act_nonneg q u.1 α
  act_eq_zero_of_not_enabled q u α hnot := by
    rw [M.bipartiteCover_enabledActions] at hnot
    exact σ.act_eq_zero_of_not_enabled q u.1 α hnot
  sum_act_eq_one q u := σ.sum_act_eq_one q u.1

/-- Project a scheduler `σ'` on `M.bipartiteCover` to `M` by tracking the alternating parity bit
in its mode `σ'.Mode × Bool`, starting from `b = false`. -/
@[expose]
def Scheduler.projBipartite {M : MDP S AP Act} (σ' : Scheduler.{0} M.bipartiteCover) :
    Scheduler.{0} M where
  Mode := σ'.Mode × Bool
  mode_nonempty := ⟨(Classical.arbitrary σ'.Mode, false)⟩
  mode_countable := inferInstance
  modef q s := (σ'.modef q.1 (s, q.2), !q.2)
  init s := (σ'.init (s, false), false)
  act q s α := σ'.act q.1 (s, q.2) α
  act_nonneg q s α := σ'.act_nonneg q.1 (s, q.2) α
  act_eq_zero_of_not_enabled q s α hnot := by
    apply σ'.act_eq_zero_of_not_enabled q.1 (s, q.2) α
    rw [M.bipartiteCover_enabledActions]
    exact hnot
  sum_act_eq_one q s := σ'.sum_act_eq_one q.1 (s, q.2)

/-- Bisimulation relation linking a scheduler `σ` on `M` and a scheduler `σ'` on `M.bipartiteCover`
via a state-preserving, initial-state-preserving transition-pushforward map `f`. -/
def BipartiteSchedRel (M : MDP S AP Act) (σ : Scheduler.{0} M)
    (σ' : Scheduler.{0} M.bipartiteCover) : Prop :=
  ∃ f : σ'.Mode × (S × Bool) → σ.Mode × S,
    (∀ x, (f x).2 = x.2.1) ∧
    (∀ s : S, f (σ'.init (s, false), (s, false)) = (σ.init s, s)) ∧
    (∀ x, ((M.bipartiteCover.inducedDTMC σ').chain x).map f = (M.inducedDTMC σ).chain (f x))

theorem bipartiteSchedRel_lift (M : MDP S AP Act) (σ : Scheduler.{0} M) :
    BipartiteSchedRel M σ σ.liftBipartite := by
  refine ⟨fun x => (x.1, x.2.1), fun _ => rfl, fun _ => rfl, fun ⟨q, s, b⟩ => ?_⟩
  ext ⟨q', s'⟩
  let qM : σ.Mode := q
  let q'L : σ.liftBipartite.Mode := q'
  have hreal : (M.bipartiteCover.inducedDTMC σ.liftBipartite).prob (q, (s, b)) (q'L, (s', !b)) =
      (M.inducedDTMC σ).prob (qM, s) (q', s') := by
    classical
    rw [MDP.inducedDTMC_prob, MDP.inducedDTMC_prob]
    simp only [Scheduler.liftBipartite, MDP.bipartiteCover_trans, ↓reduceIte, q'L, qM]
  have hmap : (((M.bipartiteCover.inducedDTMC σ.liftBipartite).chain (q, (s, b))).map
      fun x : σ.liftBipartite.Mode × (S × Bool) => ((x.1 : σ.Mode), x.2.1)) (q', s') =
      (M.bipartiteCover.inducedDTMC σ.liftBipartite).chain (q, (s, b)) (q'L, (s', !b)) := by
    rw [PMF.map_apply, tsum_eq_single (q'L, (s', !b))]
    · simp [q'L]
    · intro ⟨q₁, s₁, b₁⟩ hne
      split_ifs with heq
      · rcases Prod.mk.inj heq with ⟨hq1, hs1⟩
        have hb : b₁ ≠ !b := fun h => hne (Prod.ext hq1.symm (Prod.ext hs1.symm h))
        have hzero : (M.bipartiteCover.inducedDTMC σ.liftBipartite).prob (q, (s, b))
            (q₁, (s₁, b₁)) = 0 := by
          classical
          rw [MDP.inducedDTMC_prob]
          simp [MDP.bipartiteCover_trans, hb]
        rw [← DTMC.ofReal_prob, hzero, ENNReal.ofReal_zero]
      · rfl
  change (((M.bipartiteCover.inducedDTMC σ.liftBipartite).chain (q, (s, b))).map
      fun x : σ.liftBipartite.Mode × (S × Bool) => ((x.1 : σ.Mode), x.2.1)) (q', s') =
      (M.inducedDTMC σ).chain (qM, s) (q', s')
  rw [hmap, ← DTMC.ofReal_prob, ← DTMC.ofReal_prob, hreal]

theorem bipartiteSchedRel_proj (M : MDP S AP Act) (σ' : Scheduler.{0} M.bipartiteCover) :
    BipartiteSchedRel M σ'.projBipartite σ' := by
  refine ⟨fun x => ((x.1, x.2.2), x.2.1), fun _ => rfl, fun _ => rfl, fun ⟨q, s, b⟩ => ?_⟩
  ext ⟨⟨q', b'⟩, s'⟩
  let qb : σ'.projBipartite.Mode := (q, b)
  let qb' : σ'.projBipartite.Mode := (q', b')
  have hmap : (((M.bipartiteCover.inducedDTMC σ').chain (q, (s, b))).map
      fun x : σ'.Mode × (S × Bool) => (((x.1, x.2.2) : σ'.projBipartite.Mode), x.2.1)) (qb', s') =
      (M.bipartiteCover.inducedDTMC σ').chain (q, (s, b)) (q', (s', b')) := by
    rw [PMF.map_apply, tsum_eq_single (q', (s', b'))]
    · simp [qb']
    · intro ⟨q₁, s₁, b₁⟩ hne
      split_ifs with heq
      · rcases Prod.mk.inj heq with ⟨h1, rfl⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        exact (hne rfl).elim
      · rfl
  change (((M.bipartiteCover.inducedDTMC σ').chain (q, (s, b))).map
      fun x : σ'.Mode × (S × Bool) => (((x.1, x.2.2) : σ'.projBipartite.Mode), x.2.1)) (qb', s') =
      (M.inducedDTMC σ'.projBipartite).chain (qb, s) (qb', s')
  rw [hmap, ← DTMC.ofReal_prob, ← DTMC.ofReal_prob]
  congr 1
  classical
  rw [MDP.inducedDTMC_prob, MDP.inducedDTMC_prob]
  simp only [Scheduler.projBipartite, MDP.bipartiteCover_trans, qb, qb']
  by_cases hq : q' = σ'.modef q (s, b) <;> by_cases hb : b' = !b
  · subst hq hb; simp
  · subst hq; simp [hb]
  · subst hb; simp [hq]
  · simp [hq, hb]

end BipartiteSched

/-! ### Triviality Formula & Reachable Stutter Collapse -/

section TrivialFormulaDefs

variable {S AP : Type*}

/-- For a list `states` covering `S × Bool`, `noStutAt states i` asserts that experiment `i`
has zero probability of observing its current unique state label again in the next step
(`main.tex:1002`). -/
def noStutAt (states : List (S × Bool)) {n : ℕ} (i : Fin n) :
    NQFormula (BipartiteAP S AP) n :=
  NQFormula.listAnd (states.map fun u =>
    .imp (.atom (.inr (.inl u)) i)
      (.rel .eq (.prob (.next (.atom (.inr (.inl u)) i))) (.const 0)))

/-- `trivialFormula states n` asserts that along all paths, every experiment `i : Fin n` satisfies
`noStutAt states i` with probability `1` (`main.tex:1002`). -/
def trivialFormula (states : List (S × Bool)) (n : ℕ) :
    NQFormula (BipartiteAP S AP) n :=
  NQFormula.listAnd ((List.finRange n).map fun i =>
    .rel .eq (ProbExpr.globally (noStutAt states i)) (.const 1))

/-- Rational-arithmetic counterpart of `noStutAt`. -/
@[expose] def ratNoStutAt (states : List (S × Bool)) {n : ℕ} (i : Fin n) :
    RatNQFormula (BipartiteAP S AP) n :=
  RatNQFormula.listAnd (states.map fun u =>
    .imp (.atom (.inr (.inl u)) i)
      (.rel .eq (.prob (.next (.atom (.inr (.inl u)) i))) (.const 0)))

/-- Rational-arithmetic counterpart of `trivialFormula`. -/
@[expose] def ratTrivialFormula (states : List (S × Bool)) (n : ℕ) :
    RatNQFormula (BipartiteAP S AP) n :=
  RatNQFormula.listAnd ((List.finRange n).map fun i =>
    .rel .eq (RatNQFormula.probGlobally (ratNoStutAt states i)) (.const 1))

theorem toNQ_ratNoStutAt (states : List (S × Bool)) {n : ℕ} (i : Fin n) :
    (ratNoStutAt (AP := AP) states i).toNQ = noStutAt states i := by
  unfold ratNoStutAt noStutAt
  rw [RatNQFormula.toNQ_listAnd, List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  simp

theorem toNQ_ratTrivialFormula (states : List (S × Bool)) (n : ℕ) :
    (ratTrivialFormula (AP := AP) states n).toNQ = trivialFormula states n := by
  unfold ratTrivialFormula trivialFormula
  rw [RatNQFormula.toNQ_listAnd, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [toNQ_ratNoStutAt]

end TrivialFormulaDefs

section TrivialFormulaProofs

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]

/-- When all stutter-schedulers are `StutterScheduler.trivial`, `trivialFormula` holds on the
self-loop-free bipartite cover `M.bipartiteCover`. -/
theorem satNQ_trivialFormula_of_trivial (M : MDP S AP Act) (states : List (S × Bool))
    {n : ℕ} (σ' : Fin n → Scheduler.{0} M.bipartiteCover)
    (x₀ : ∀ i : Fin n, (σ' i).Mode × (StutterScheduler.trivial.{0} M.bipartiteCover).Mode ×
      (S × Bool)) :
    (M.bipartiteCover.inducedProductDTMC σ'
      (fun _ => StutterScheduler.trivial.{0} M.bipartiteCover)).satNQ x₀
      (trivialFormula states n) := by
  rw [trivialFormula, DTMC.satNQ_listAnd]
  intro ψ hψ
  rw [List.mem_map] at hψ
  rcases hψ with ⟨i, _, rfl⟩
  rw [DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const, DTMC.evalProbExpr_globally_eq_one_iff]
  intro y _
  rw [noStutAt, DTMC.satNQ_listAnd]
  intro χ hχ
  rw [List.mem_map] at hχ
  rcases hχ with ⟨u, _, rfl⟩
  rw [DTMC.satNQ_imp, DTMC.satNQ_atom, MDP.inducedProductDTMC_label_iff,
    MDP.bipartiteCover_label_state_iff]
  intro hu
  subst hu
  rw [DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const, DTMC.evalProbExpr_next_eq_zero_iff]
  intro y' hy' hsat
  rw [DTMC.satNQ_atom, MDP.inducedProductDTMC_label_iff,
    MDP.bipartiteCover_label_state_iff] at hsat
  have hi_pos : 0 < (M.bipartiteCover.stutterInducedDTMC (σ' i)
      (StutterScheduler.trivial.{0} M.bipartiteCover)).prob (y i) (y' i) := by
    rw [MDP.inducedProductDTMC_prob] at hy'
    by_contra hle
    push Not at hle
    have hz : (M.bipartiteCover.stutterInducedDTMC (σ' i)
        (StutterScheduler.trivial.{0} M.bipartiteCover)).prob (y i) (y' i) = 0 :=
      le_antisymm hle (DTMC.prob_nonneg _ _ _)
    have hprod0 : ∏ j : Fin n, (M.bipartiteCover.stutterInducedDTMC (σ' j)
        (StutterScheduler.trivial.{0} M.bipartiteCover)).prob (y j) (y' j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    linarith
  -- Project `stutterInducedDTMC` with `trivial` onto `inducedDTMC`: self-loop prob is `0`.
  have hproj := MDP.stutterInducedDTMC_chain_map_of_no_stutter M.bipartiteCover (σ' i)
    (StutterScheduler.trivial.{0} M.bipartiteCover) (y i).1 (y i).2.1 (y i).2.2 (fun _ _ => rfl)
  have hzero_ind : (M.bipartiteCover.inducedDTMC (σ' i)).prob
      ((y i).1, (y i).2.2) ((y' i).1, (y' i).2.2) = 0 := by
    classical
    rw [MDP.inducedDTMC_prob, ← hsat]
    simp [M.bipartiteCover_trans_self]
  have hmap_val := congrArg (fun p : PMF ((σ' i).Mode × (S × Bool)) =>
      p ((y' i).1, (y' i).2.2)) hproj
  rw [← DTMC.ofReal_prob, hzero_ind, ENNReal.ofReal_zero, PMF.map_apply] at hmap_val
  have hle : (M.bipartiteCover.stutterInducedDTMC (σ' i)
      (StutterScheduler.trivial.{0} M.bipartiteCover)).chain (y i) (y' i) ≤ 0 := by
    rw [← hmap_val]
    have hterm := le_tsum (fun z : (σ' i).Mode ×
        (StutterScheduler.trivial.{0} M.bipartiteCover).Mode × (S × Bool) =>
      @ite ℝ≥0∞ (((y' i).1, (y' i).2.2) = (z.1, z.2.2)) (Classical.propDecidable _)
        ((M.bipartiteCover.stutterInducedDTMC (σ' i)
          (StutterScheduler.trivial.{0} M.bipartiteCover)).chain (y i) z) 0) (y' i)
    simpa using hterm
  have hcz : (M.bipartiteCover.stutterInducedDTMC (σ' i)
      (StutterScheduler.trivial.{0} M.bipartiteCover)).chain (y i) (y' i) = 0 :=
    nonpos_iff_eq_zero.1 hle
  rw [DTMC.prob_eq_toReal, hcz] at hi_pos
  simp at hi_pos

/-- If `trivialFormula` holds at `x₀` for a complete state list `states`, then at every reachable
product state `y`, no experiment `i` ever takes a stuttering step with positive probability. -/
theorem no_stutter_of_satNQ_trivialFormula (M : MDP S AP Act) (states : List (S × Bool))
    (hstates : ∀ u : S × Bool, u ∈ states)
    {n : ℕ} (σ' : Fin n → Scheduler.{0} M.bipartiteCover)
    (τ' : Fin n → StutterScheduler.{0} M.bipartiteCover)
    (x₀ : ∀ i : Fin n, (σ' i).Mode × (τ' i).Mode × (S × Bool))
    (htriv : (M.bipartiteCover.inducedProductDTMC σ' τ').satNQ x₀ (trivialFormula states n))
    (y : ∀ i : Fin n, (σ' i).Mode × (τ' i).Mode × (S × Bool))
    (hreach : (M.bipartiteCover.inducedProductDTMC σ' τ').Reachable x₀ y)
    (i : Fin n) (α : Act) (hσ : 0 < (σ' i).act (y i).1 (y i).2.2 α) :
    (τ' i).act (y i).2.1 (y i).2.2 α .stutter = 0 := by
  by_contra hne
  have hτpos : 0 < (τ' i).act (y i).2.1 (y i).2.2 α .stutter :=
    lt_of_le_of_ne ((τ' i).act_nonneg _ _ _ _) (Ne.symm hne)
  rw [trivialFormula, DTMC.satNQ_listAnd] at htriv
  have hi_glob := htriv _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  rw [DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const,
    DTMC.evalProbExpr_globally_eq_one_iff] at hi_glob
  have hno := hi_glob y hreach
  rw [noStutAt, DTMC.satNQ_listAnd] at hno
  have hu := hno _ (List.mem_map.2 ⟨(y i).2.2, hstates (y i).2.2, rfl⟩)
  rw [DTMC.satNQ_imp, DTMC.satNQ_atom, MDP.inducedProductDTMC_label_iff,
    MDP.bipartiteCover_label_state_iff] at hu
  have hnext0 := hu rfl
  rw [DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const,
    DTMC.evalProbExpr_next_eq_zero_iff] at hnext0
  have hex : ∀ j : Fin n, ∃ z : (σ' j).Mode × (τ' j).Mode × (S × Bool),
      0 < (M.bipartiteCover.stutterInducedDTMC (σ' j) (τ' j)).prob (y j) z := by
    intro j
    obtain ⟨z, hz⟩ := ((M.bipartiteCover.stutterInducedDTMC (σ' j) (τ' j)).chain
      (y j)).support_nonempty
    rw [PMF.mem_support_iff] at hz
    refine ⟨z, ?_⟩
    rw [DTMC.prob_eq_toReal]
    exact ENNReal.toReal_pos hz (((M.bipartiteCover.stutterInducedDTMC (σ' j) (τ' j)).chain
      (y j)).apply_ne_top z)
  choose zbase hzbase using hex
  let zstut : (σ' i).Mode × (τ' i).Mode × (S × Bool) :=
    ((y i).1, (τ' i).modef (y i).2.1 (y i).2.2 α, (y i).2.2)
  have hstut_pos : 0 < (M.bipartiteCover.stutterInducedDTMC (σ' i) (τ' i)).prob (y i) zstut := by
    classical
    rw [MDP.stutterInducedDTMC_prob_add]
    simp only [and_self, ↓reduceIte]
    have hsp := MDP.stutProb_pos_of_act_pos (σ' i) (τ' i) (y i).1 (y i).2.1 (y i).2.2 α hσ hτpos
    have hcn : 0 ≤ if (y i).1 = (σ' i).modef (y i).1 (y i).2.2 then
        M.bipartiteCover.contProb (σ' i) (τ' i) (y i).1 (y i).2.1
          ((τ' i).modef (y i).2.1 (y i).2.2 α) (y i).2.2 (y i).2.2 else 0 := by
      split_ifs
      · exact MDP.contProb_nonneg _ _ _ _ _ _ _ _
      · exact le_rfl
    linarith
  let y' : ∀ j : Fin n, (σ' j).Mode × (τ' j).Mode × (S × Bool) :=
    fun j => if h : j = i then h ▸ zstut else zbase j
  have hy'_pos : 0 < (M.bipartiteCover.inducedProductDTMC σ' τ').prob y y' := by
    rw [MDP.inducedProductDTMC_prob]
    refine Finset.prod_pos fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simpa [y'] using hstut_pos
    · simpa [y', hji] using hzbase j
  have hnot := hnext0 y' hy'_pos
  rw [DTMC.satNQ_atom, MDP.inducedProductDTMC_label_iff,
    MDP.bipartiteCover_label_state_iff] at hnot
  exact hnot (by simp [y', zstut])

/-- Under `trivialFormula` and `BipartiteSchedRel`, evaluating `φ.mapAP Sum.inl` on the
bipartite stutter-product DTMC is equivalent to evaluating `φ` on the synchronous HyperPCTL
product DTMC of `M`. -/
theorem satNQ_mapAP_of_trivialFormula (M : MDP S AP Act) (states : List (S × Bool))
    (hstates : ∀ u : S × Bool, u ∈ states)
    {n : ℕ} (σ : Fin n → Scheduler.{0} M) (σ' : Fin n → Scheduler.{0} M.bipartiteCover)
    (hrel : ∀ i, BipartiteSchedRel M (σ i) (σ' i))
    (s : Fin n → S)
    (τ' : Fin n → StutterScheduler.{0} M.bipartiteCover)
    (htriv : (M.bipartiteCover.inducedProductDTMC σ' τ').satNQ
      (fun i => ((σ' i).init (s i, false), (τ' i).init (s i, false), (s i, false)))
      (trivialFormula states n))
    (φ : NQFormula AP n) :
    (M.bipartiteCover.inducedProductDTMC σ' τ').satNQ
        (fun i => ((σ' i).init (s i, false), (τ' i).init (s i, false), (s i, false)))
        (φ.mapAP Sum.inl) ↔
      (M.hyperInducedProductDTMC σ).satNQ (fun i => ((σ i).init (s i), s i)) φ := by
  choose f hf_state hf_init hf_chain using hrel
  let x₀ : ∀ i : Fin n, (σ' i).Mode × (τ' i).Mode × (S × Bool) :=
    fun i => ((σ' i).init (s i, false), (τ' i).init (s i, false), (s i, false))
  let D₁ := M.bipartiteCover.inducedProductDTMC σ' τ'
  let D₁' : DTMC (∀ i : Fin n, (σ' i).Mode × (τ' i).Mode × (S × Bool)) (Σ _ : Fin n, AP) :=
    { chain := D₁.chain
      label := fun y => {p | (⟨p.1, Sum.inl p.2⟩ : Σ _ : Fin n, BipartiteAP S AP) ∈ D₁.label y} }
  have hmapAP : D₁.satNQ x₀ (φ.mapAP Sum.inl) ↔ D₁'.satNQ x₀ φ :=
    (DTMC.satNQ_mapAP_iff D₁' D₁ Sum.inl rfl (fun _ _ _ => Iff.rfl)).1 φ x₀
  rw [hmapAP]
  let F : (∀ i : Fin n, (σ' i).Mode × (τ' i).Mode × (S × Bool)) →
      (∀ i : Fin n, (σ i).Mode × S) :=
    fun y i => f i ((y i).1, (y i).2.2)
  have hFx₀ : F x₀ = fun i => ((σ i).init (s i), s i) := by
    funext i; exact hf_init i (s i)
  rw [← hFx₀]
  refine DTMC.satNQ_of_closed_map_comp D₁' (M.hyperInducedProductDTMC σ)
    (R := fun y => D₁.Reachable x₀ y)
    (fun y z hy hz => DTMC.reachable_step hy (by simpa [DTMC.prob_eq_toReal, D₁'] using hz))
    F ?_ ?_ φ (DTMC.reachable_refl D₁ x₀)
  · intro y _
    ext ⟨i, a⟩
    change (⟨i, Sum.inl a⟩ : Σ _ : Fin n, BipartiteAP S AP) ∈ D₁.label y ↔
      (⟨i, a⟩ : Σ _ : Fin n, AP) ∈ (M.hyperInducedProductDTMC σ).label (F y)
    rw [MDP.inducedProductDTMC_label_iff, MDP.bipartiteCover_label_inl_iff,
      MDP.hyperInducedProductDTMC_label_iff]
    simp only [F, hf_state]
  · intro y hy
    change (D₁.chain y).map F = (M.hyperInducedProductDTMC σ).chain (F y)
    rw [MDP.inducedProductDTMC_chain_step, MDP.hyperInducedProductDTMC_chain_step]
    have hF : F = fun z i => (f i ∘ fun w : (σ' i).Mode × (τ' i).Mode × (S × Bool) =>
        (w.1, w.2.2)) (z i) := rfl
    rw [hF, pmfPi_map_comp]
    congr 1
    funext i
    rw [← PMF.map_comp]
    have hns : ∀ α : Act, 0 < (σ' i).act (y i).1 (y i).2.2 α →
        (τ' i).act (y i).2.1 (y i).2.2 α .stutter = 0 :=
      no_stutter_of_satNQ_trivialFormula M states hstates σ' τ' x₀ htriv y hy i
    rw [MDP.stutterInducedDTMC_chain_map_of_no_stutter M.bipartiteCover (σ' i) (τ' i)
      (y i).1 (y i).2.1 (y i).2.2 hns, hf_chain i]
    rfl

end TrivialFormulaProofs

/-! ### Translation from HyperPCTL to AHyperPCTL (`main.tex:999-1005`) -/

section Translation

variable {S AP : Type*}

/-- Wrap a non-quantified formula `body` with `∀ τ_k(s_k) ... ∀ τ_{l-1}(s_{l-1})` using an
explicit remaining count `d` (`k + d = l`). -/
def addAllForallStut {l : ℕ} :
    ∀ (d k : ℕ), k + d = l → NQFormula AP l → StutterFormula AP l k
  | 0, k, h, body => Eq.rec (motive := fun m _ => StutterFormula AP l m) (.ofNQ body) (by omega)
  | d + 1, k, h, body =>
    StutterFormula.forallStut ⟨k, by omega⟩
      (addAllForallStut d (k + 1) (by omega) body)

/-- Rational-arithmetic counterpart of `addAllForallStut`. -/
@[expose] def addAllRatForallStut {l : ℕ} :
    ∀ (d k : ℕ), k + d = l → RatNQFormula AP l → RatStutterFormula AP l k
  | 0, k, h, body =>
    Eq.rec (motive := fun m _ => RatStutterFormula AP l m) (.ofNQ body) (by omega)
  | d + 1, k, h, body =>
    RatStutterFormula.forallStut ⟨k, by omega⟩
      (addAllRatForallStut d (k + 1) (by omega) body)

theorem toStutter_addAllRatForallStut {l : ℕ} (d k : ℕ) (h : k + d = l)
    (body : RatNQFormula AP l) :
    (addAllRatForallStut d k h body).toStutter = addAllForallStut d k h body.toNQ := by
  induction d generalizing k with
  | zero =>
    have hkl : l = k := by omega
    subst hkl
    simp [addAllRatForallStut, addAllForallStut]
  | succ d ih =>
    simp [addAllRatForallStut, addAllForallStut, ih]

/-- Guard each state quantifier `i < l` by the even-layer proposition `even_i`:
`even_i → ·` for universal quantifiers (`quants i = true`) and `even_i ∧ ·` for existential
quantifiers (`quants i = false`). -/
def applyEvenGuards {l : ℕ} (quants : Fin l → Bool) :
    ∀ (d k : ℕ), k + d = l → NQFormula (BipartiteAP S AP) l → NQFormula (BipartiteAP S AP) l
  | 0, _, _, body => body
  | d + 1, k, h, body =>
    if quants ⟨k, by omega⟩ then
      .imp (.atom (.inr (.inr ())) ⟨k, by omega⟩) (applyEvenGuards quants d (k + 1) (by omega) body)
    else
      .and (.atom (.inr (.inr ())) ⟨k, by omega⟩) (applyEvenGuards quants d (k + 1) (by omega) body)

/-- Rational-arithmetic counterpart of `applyEvenGuards`. -/
@[expose] def applyRatEvenGuards {l : ℕ} (quants : Fin l → Bool) :
    ∀ (d k : ℕ), k + d = l → RatNQFormula (BipartiteAP S AP) l → RatNQFormula (BipartiteAP S AP) l
  | 0, _, _, body => body
  | d + 1, k, h, body =>
    if quants ⟨k, by omega⟩ then
      .imp (.atom (.inr (.inr ())) ⟨k, by omega⟩)
        (applyRatEvenGuards quants d (k + 1) (by omega) body)
    else
      .and (.atom (.inr (.inr ())) ⟨k, by omega⟩)
        (applyRatEvenGuards quants d (k + 1) (by omega) body)

theorem toNQ_applyRatEvenGuards {l : ℕ} (quants : Fin l → Bool) (d k : ℕ) (h : k + d = l)
    (body : RatNQFormula (BipartiteAP S AP) l) :
    (applyRatEvenGuards quants d k h body).toNQ = applyEvenGuards quants d k h body.toNQ := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    unfold applyRatEvenGuards applyEvenGuards
    split_ifs <;> simp [ih]

/-- Translate a `HyperStateFormula` into an AHyperPCTL `StateFormula` over `BipartiteAP S AP`. -/
def translateHyperStateWith (states : List (S × Bool)) {nSched : ℕ} :
    ∀ {nState : ℕ}, (Fin nState → Bool) → HyperStateFormula AP nSched nState →
      StateFormula (BipartiteAP S AP) nSched nState
  | _, quants, .forallState v φ =>
    .forallState v (translateHyperStateWith states (Fin.snoc quants true) φ)
  | _, quants, .existsState v φ =>
    .existsState v (translateHyperStateWith states (Fin.snoc quants false) φ)
  | nState, quants, .ofNQ φ =>
    .ofStut (addAllForallStut nState 0 (Nat.zero_add nState)
      (applyEvenGuards quants nState 0 (Nat.zero_add nState)
        (.imp (trivialFormula states nState) (φ.mapAP Sum.inl))))

/-- Translate a `HyperSchedFormula` into an AHyperPCTL `SchedFormula` over `BipartiteAP S AP`. -/
def translateHyperSchedWith (states : List (S × Bool)) :
    ∀ {nSched : ℕ}, HyperSchedFormula AP nSched → SchedFormula (BipartiteAP S AP) nSched
  | _, .forallSched φ => .forallSched (translateHyperSchedWith states φ)
  | _, .existsSched φ => .existsSched (translateHyperSchedWith states φ)
  | _, .ofState φ => .ofState (translateHyperStateWith states Fin.elim0 φ)

/-- Translate a closed HyperPCTL formula into an AHyperPCTL formula over `BipartiteAP S AP`
using an explicit complete state list `states`. -/
def translateHyperPCTLWith (states : List (S × Bool)) (φ : HyperPCTLFormula AP) :
    AHyperPCTLFormula (BipartiteAP S AP) :=
  translateHyperSchedWith states φ

/-- Canonical translation from HyperPCTL to AHyperPCTL for any `[Fintype S]`. -/
noncomputable def translateHyperPCTL [Fintype S] (φ : HyperPCTLFormula AP) :
    AHyperPCTLFormula (BipartiteAP S AP) :=
  translateHyperPCTLWith (Finset.univ : Finset (S × Bool)).toList φ

/-- Computable translation from `RatHyperStateFormula` to `RatStateFormula`. -/
@[expose] def translateRatHyperStateWith (states : List (S × Bool)) {nSched : ℕ} :
    ∀ {nState : ℕ}, (Fin nState → Bool) → RatHyperStateFormula AP nSched nState →
      RatStateFormula (BipartiteAP S AP) nSched nState
  | _, quants, .forallState v φ =>
    .forallState v (translateRatHyperStateWith states (Fin.snoc quants true) φ)
  | _, quants, .existsState v φ =>
    .existsState v (translateRatHyperStateWith states (Fin.snoc quants false) φ)
  | nState, quants, .ofNQ φ =>
    .ofStut (addAllRatForallStut nState 0 (Nat.zero_add nState)
      (applyRatEvenGuards quants nState 0 (Nat.zero_add nState)
        (.imp (ratTrivialFormula states nState) (φ.mapAP Sum.inl))))

/-- Computable translation from `RatHyperSchedFormula` to `RatSchedFormula`. -/
@[expose] def translateRatHyperSchedWith (states : List (S × Bool)) :
    ∀ {nSched : ℕ}, RatHyperSchedFormula AP nSched → RatSchedFormula (BipartiteAP S AP) nSched
  | _, .forallSched φ => .forallSched (translateRatHyperSchedWith states φ)
  | _, .existsSched φ => .existsSched (translateRatHyperSchedWith states φ)
  | _, .ofState φ => .ofState (translateRatHyperStateWith states Fin.elim0 φ)

/-- Computable translation from `RatHyperPCTLFormula` to `RatAHyperPCTLFormula`. -/
@[expose] def translateRatHyperPCTLWith (states : List (S × Bool)) (φ : RatHyperPCTLFormula AP) :
    RatAHyperPCTLFormula (BipartiteAP S AP) :=
  translateRatHyperSchedWith states φ

theorem toState_translateRatHyperStateWith (states : List (S × Bool)) {nSched nState : ℕ}
    (quants : Fin nState → Bool) (φ : RatHyperStateFormula AP nSched nState) :
    (translateRatHyperStateWith states quants φ).toState =
      translateHyperStateWith states quants φ.toHyperState := by
  induction φ with
  | forallState v φ ih => simp [translateRatHyperStateWith, translateHyperStateWith, ih]
  | existsState v φ ih => simp [translateRatHyperStateWith, translateHyperStateWith, ih]
  | ofNQ φ =>
    simp only [translateRatHyperStateWith, translateHyperStateWith, RatStateFormula.toState_ofStut,
      RatHyperStateFormula.toHyperState_ofNQ, toStutter_addAllRatForallStut,
      toNQ_applyRatEvenGuards, RatNQFormula.toNQ_imp, toNQ_ratTrivialFormula,
      RatNQFormula.toNQ_mapAP]

theorem toSched_translateRatHyperSchedWith (states : List (S × Bool)) {nSched : ℕ}
    (φ : RatHyperSchedFormula AP nSched) :
    (translateRatHyperSchedWith states φ).toSched =
      translateHyperSchedWith states φ.toHyperSched := by
  induction φ with
  | forallSched φ ih => simp [translateRatHyperSchedWith, translateHyperSchedWith, ih]
  | existsSched φ ih => simp [translateRatHyperSchedWith, translateHyperSchedWith, ih]
  | ofState φ =>
    simp [translateRatHyperSchedWith, translateHyperSchedWith, toState_translateRatHyperStateWith]

theorem toAHyperPCTL_translateRatHyperPCTLWith (states : List (S × Bool))
    (φ : RatHyperPCTLFormula AP) :
    (translateRatHyperPCTLWith states φ).toAHyperPCTL =
      translateHyperPCTLWith states φ.toHyperPCTL :=
  toSched_translateRatHyperSchedWith states φ

end Translation

/-! ### Correctness of the HyperPCTL → AHyperPCTL Embedding -/

section EmbeddingProof

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]

private def extendExps (M : MDP S AP Act) {l k : ℕ}
    (sEnv : Fin l → Scheduler.{0} M × S) (exps : Fin k → MDP.Experiment M)
    (τs : Fin l → StutterScheduler.{0} M) : Fin l → MDP.Experiment M :=
  fun i => if hi : i.1 < k then exps ⟨i.1, hi⟩ else
    ⟨(sEnv i).1, τs i, ((sEnv i).1.init (sEnv i).2, (τs i).init (sEnv i).2, (sEnv i).2)⟩

/-- Evaluating `addAllForallStut` starting from prefix `exps` amounts to universally quantifying
over fair stutter-schedulers for the remaining indices `k, ..., l - 1`. -/
private theorem satStutter_addAllForallStut (M : MDP S AP Act) {l : ℕ}
    (sEnv : Fin l → Scheduler.{0} M × S) (d k : ℕ) (h : k + d = l)
    (exps : Fin k → MDP.Experiment M) (body : NQFormula AP l) :
    M.satStutter sEnv exps (addAllForallStut d k h body) ↔
      ∀ (τs : Fin l → StutterScheduler.{0} M),
        (∀ i, k ≤ i.1 → M.isFairStutter (sEnv i).1 (τs i)) →
        let all := extendExps M sEnv exps τs
        (M.inducedProductDTMC (fun i => (all i).sched) (fun i => (all i).stut)).satNQ
          (fun i => (all i).state) body := by
  induction d generalizing k with
  | zero =>
    have hkl : l = k := by omega
    subst hkl
    simp only [addAllForallStut, MDP.satStutter_ofNQ]
    have hall : ∀ τs, extendExps M sEnv exps τs = exps := fun τs => by
      funext i; simp [extendExps, i.2]
    constructor
    · intro h τs _
      rw [hall]; exact h
    · intro h
      have hspec := h (fun _ => StutterScheduler.trivial.{0} M)
        (fun i hi => absurd hi (not_le_of_gt i.2))
      rw [hall] at hspec; exact hspec
  | succ d ih =>
    simp only [addAllForallStut, MDP.satStutter_forallStut]
    have hk : k < l := by omega
    let idx : Fin l := ⟨k, hk⟩
    constructor
    · intro hall τs hfair
      let eNew : MDP.Experiment M :=
        ⟨(sEnv idx).1, τs idx,
          ((sEnv idx).1.init (sEnv idx).2, (τs idx).init (sEnv idx).2, (sEnv idx).2)⟩
      have hsub := (ih (k + 1) (by omega)
        (@Fin.snoc _ (fun _ => MDP.Experiment M) exps eNew)).1
        (hall (τs idx) (hfair idx le_rfl)) τs (fun i hi => hfair i (Nat.le_of_succ_le hi))
      have heq : extendExps M sEnv (@Fin.snoc _ (fun _ => MDP.Experiment M) exps eNew) τs =
          extendExps M sEnv exps τs := by
        funext i
        unfold extendExps
        by_cases h1 : i.1 < k
        · have h2 : i.1 < k + 1 := Nat.lt_succ_of_lt h1
          simp only [h1, h2, ↓reduceDIte]
          exact Fin.snoc_castSucc (α := fun _ => MDP.Experiment M) eNew exps ⟨i.1, h1⟩
        · by_cases h2 : i.1 < k + 1
          · have hkeq : i.1 = k := by omega
            have hieq : i = idx := Fin.ext hkeq
            have hlast : (⟨i.1, h2⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hkeq
            simp only [eq_true h2, eq_false h1, ↓reduceDIte, hlast, Fin.snoc_last]
            subst hieq
            rfl
          · simp [h1, h2]
      dsimp only at hsub ⊢
      rw [heq] at hsub
      exact hsub
    · intro hall τ hτ
      let eNew : MDP.Experiment M :=
        ⟨(sEnv idx).1, τ, ((sEnv idx).1.init (sEnv idx).2, τ.init (sEnv idx).2, (sEnv idx).2)⟩
      rw [ih (k + 1) (by omega) (@Fin.snoc _ (fun _ => MDP.Experiment M) exps eNew)]
      intro τs hfair
      let τs' : Fin l → StutterScheduler.{0} M := fun i => if i = idx then τ else τs i
      have hfair' : ∀ i : Fin l, k ≤ i.1 → M.isFairStutter (sEnv i).1 (τs' i) := by
        intro i hi
        by_cases heq : i = idx
        · subst heq; simpa [τs'] using hτ
        · have hgt : k + 1 ≤ i.1 := by
            have hne : i.1 ≠ k := fun h => heq (Fin.ext h)
            omega
          simpa [τs', heq] using hfair i hgt
      have hsub := hall τs' hfair'
      have heq : extendExps M sEnv (@Fin.snoc _ (fun _ => MDP.Experiment M) exps eNew) τs =
          extendExps M sEnv exps τs' := by
        funext i
        unfold extendExps
        by_cases h1 : i.1 < k
        · have h2 : i.1 < k + 1 := Nat.lt_succ_of_lt h1
          simp only [h1, h2, ↓reduceDIte]
          exact Fin.snoc_castSucc (α := fun _ => MDP.Experiment M) eNew exps ⟨i.1, h1⟩
        · by_cases h2 : i.1 < k + 1
          · have hkeq : i.1 = k := by omega
            have hieq : i = idx := Fin.ext hkeq
            have hlast : (⟨i.1, h2⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hkeq
            simp only [eq_true h2, eq_false h1, ↓reduceDIte, hlast, Fin.snoc_last]
            subst hieq
            have hτ' : τs' idx = τ := by simp [τs']
            rw [hτ']
          · have hne : i ≠ idx := fun h => h2 (by rw [h]; exact Nat.lt_succ_self k)
            have hτ' : τs' i = τs i := by simp [τs', hne]
            simp only [eq_false h1, eq_false h2, ↓reduceDIte]
            rw [hτ']
      dsimp only at hsub ⊢
      rw [heq]
      exact hsub

/-- Specialization of `satStutter_addAllForallStut` at `k = 0`. -/
private theorem satStutter_addAllForallStut_zero (M : MDP S AP Act) {l : ℕ}
    (sEnv : Fin l → Scheduler.{0} M × S) (body : NQFormula AP l) :
    M.satStutter sEnv Fin.elim0 (addAllForallStut l 0 (Nat.zero_add l) body) ↔
      ∀ (τs : Fin l → StutterScheduler.{0} M),
        (∀ i, M.isFairStutter (sEnv i).1 (τs i)) →
        (M.inducedProductDTMC (fun i => (sEnv i).1) τs).satNQ
          (fun i => ((sEnv i).1.init (sEnv i).2, (τs i).init (sEnv i).2, (sEnv i).2)) body := by
  rw [satStutter_addAllForallStut]
  have heq : ∀ τs, extendExps M sEnv Fin.elim0 τs = fun i =>
      ⟨(sEnv i).1, τs i, ((sEnv i).1.init (sEnv i).2, (τs i).init (sEnv i).2, (sEnv i).2)⟩ :=
    fun τs => by funext i; simp [extendExps]
  constructor
  · intro h τs hf
    have hspec := h τs (fun i _ => hf i)
    dsimp only at hspec
    rw [heq] at hspec
    exact hspec
  · intro h τs hf
    dsimp only
    rw [heq]
    exact h τs (fun i => hf i (Nat.zero_le _))

/-- Satisfaction of `applyEvenGuards` when all coordinates `≥ k` are even (`false`). -/
private theorem satNQ_applyEvenGuards_of_all_even (M : MDP S AP Act) {l : ℕ}
    (σ' : Fin l → Scheduler.{0} M.bipartiteCover)
    (τ' : Fin l → StutterScheduler.{0} M.bipartiteCover)
    (x : ∀ i : Fin l, (σ' i).Mode × (τ' i).Mode × (S × Bool))
    (quants : Fin l → Bool) (d k : ℕ) (h : k + d = l)
    (hall : ∀ i : Fin l, k ≤ i.1 → (x i).2.2.2 = false)
    (body : NQFormula (BipartiteAP S AP) l) :
    (M.bipartiteCover.inducedProductDTMC σ' τ').satNQ x
        (applyEvenGuards quants d k h body) ↔
      (M.bipartiteCover.inducedProductDTMC σ' τ').satNQ x body := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    unfold applyEvenGuards
    have hev : (M.bipartiteCover.inducedProductDTMC σ' τ').satNQ x
        (.atom (.inr (.inr ())) ⟨k, by omega⟩) := by
      rw [DTMC.satNQ_atom, MDP.inducedProductDTMC_label_iff, MDP.bipartiteCover_label_even_iff]
      exact hall ⟨k, by omega⟩ le_rfl
    have hih := ih (k + 1) (by omega) (fun i hi => hall i (Nat.le_of_succ_le hi))
    split_ifs
    · rw [DTMC.satNQ_imp, hih]
      exact ⟨fun f => f hev, fun hb _ => hb⟩
    · rw [DTMC.satNQ_and, hih]
      exact ⟨fun p => p.2, fun hb => ⟨hev, hb⟩⟩

/-- When all coordinates in `[k, j)` are even and coordinate `j` is odd (`true`), `applyEvenGuards`
short-circuits to `quants j = true`. -/
private theorem satNQ_applyEvenGuards_of_odd (M : MDP S AP Act) {l : ℕ}
    (σ' : Fin l → Scheduler.{0} M.bipartiteCover)
    (τ' : Fin l → StutterScheduler.{0} M.bipartiteCover)
    (x : ∀ i : Fin l, (σ' i).Mode × (τ' i).Mode × (S × Bool))
    (quants : Fin l → Bool) (d k : ℕ) (h : k + d = l) (j : Fin l) (hkj : k ≤ j.1)
    (hbefore : ∀ i : Fin l, k ≤ i.1 → i.1 < j.1 → (x i).2.2.2 = false)
    (hodd : (x j).2.2.2 = true)
    (body : NQFormula (BipartiteAP S AP) l) :
    (M.bipartiteCover.inducedProductDTMC σ' τ').satNQ x
        (applyEvenGuards quants d k h body) ↔ (quants j = true) := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    unfold applyEvenGuards
    by_cases hkj_eq : k = j.1
    · have hidx : (⟨k, by omega⟩ : Fin l) = j := Fin.ext hkj_eq
      have hnev : ¬ (M.bipartiteCover.inducedProductDTMC σ' τ').satNQ x
          (.atom (.inr (.inr ())) j) := by
        rw [DTMC.satNQ_atom, MDP.inducedProductDTMC_label_iff, MDP.bipartiteCover_label_even_iff,
          hodd]
        decide
      rw [hidx]
      cases hqj : quants j
      · simp [hnev]
      · simp [hnev]
    · have hlt : k < j.1 := lt_of_le_of_ne hkj hkj_eq
      have hev : (M.bipartiteCover.inducedProductDTMC σ' τ').satNQ x
          (.atom (.inr (.inr ())) ⟨k, by omega⟩) := by
        rw [DTMC.satNQ_atom, MDP.inducedProductDTMC_label_iff, MDP.bipartiteCover_label_even_iff]
        exact hbefore ⟨k, by omega⟩ le_rfl hlt
      have hih := ih (k + 1) (by omega) hlt
        (fun i hi1 hi2 => hbefore i (Nat.le_of_succ_le hi1) hi2)
      split_ifs
      · rw [DTMC.satNQ_imp, hih]
        exact ⟨fun f => f hev, fun hb _ => hb⟩
      · rw [DTMC.satNQ_and, hih]
        exact ⟨fun p => p.2, fun hb => ⟨hev, hb⟩⟩

/-- When an earlier state quantifier `j < nState` is odd (`true`) while all `< j` are even, the
entire translated suffix evaluates deterministically to `quants j = true`. -/
private theorem satState_translate_of_odd (M : MDP S AP Act) (states : List (S × Bool))
    {nSched nState : ℕ} (σEnv' : Fin nSched → Scheduler.{0} M.bipartiteCover)
    (sEnv' : Fin nState → Scheduler.{0} M.bipartiteCover × (S × Bool))
    (quants : Fin nState → Bool) (φ : HyperStateFormula AP nSched nState)
    (j : Fin nState) (hbefore : ∀ i : Fin nState, i.1 < j.1 → (sEnv' i).2.2 = false)
    (hodd : (sEnv' j).2.2 = true) :
    M.bipartiteCover.satState σEnv' sEnv' (translateHyperStateWith states quants φ) ↔
      (quants j = true) := by
  induction φ with
  | forallState v φ ih =>
    rw [translateHyperStateWith, MDP.satState_forallState]
    have hstep : ∀ u : S × Bool,
        M.bipartiteCover.satState σEnv'
          (@Fin.snoc _ (fun _ => Scheduler.{0} M.bipartiteCover × (S × Bool)) sEnv' (σEnv' v, u))
          (translateHyperStateWith states (Fin.snoc quants true) φ) ↔ (quants j = true) := by
      intro u
      have hres := ih
        (@Fin.snoc _ (fun _ => Scheduler.{0} M.bipartiteCover × (S × Bool)) sEnv' (σEnv' v, u))
        (Fin.snoc quants true) j.castSucc
        (fun i hi => by
          have hi' : i.1 < _ := lt_trans hi j.2
          have : i = Fin.castSucc ⟨i.1, hi'⟩ := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
          exact hbefore ⟨i.1, hi'⟩ hi)
        (by rw [Fin.snoc_castSucc]; exact hodd)
      simpa [Fin.snoc_castSucc] using hres
    simp only [hstep]
    exact ⟨fun h => h (Classical.arbitrary (S × Bool)), fun h _ => h⟩
  | existsState v φ ih =>
    rw [translateHyperStateWith, MDP.satState_existsState]
    have hstep : ∀ u : S × Bool,
        M.bipartiteCover.satState σEnv'
          (@Fin.snoc _ (fun _ => Scheduler.{0} M.bipartiteCover × (S × Bool)) sEnv' (σEnv' v, u))
          (translateHyperStateWith states (Fin.snoc quants false) φ) ↔ (quants j = true) := by
      intro u
      have hres := ih
        (@Fin.snoc _ (fun _ => Scheduler.{0} M.bipartiteCover × (S × Bool)) sEnv' (σEnv' v, u))
        (Fin.snoc quants false) j.castSucc
        (fun i hi => by
          have hi' : i.1 < _ := lt_trans hi j.2
          have : i = Fin.castSucc ⟨i.1, hi'⟩ := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
          exact hbefore ⟨i.1, hi'⟩ hi)
        (by rw [Fin.snoc_castSucc]; exact hodd)
      simpa [Fin.snoc_castSucc] using hres
    simp only [hstep]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Classical.arbitrary (S × Bool), h⟩⟩
  | ofNQ φ =>
    rw [translateHyperStateWith, MDP.satState_ofStut, satStutter_addAllForallStut_zero]
    have hstep : ∀ (τs : Fin _ → StutterScheduler.{0} M.bipartiteCover),
        (M.bipartiteCover.inducedProductDTMC (fun i => (sEnv' i).1) τs).satNQ
          (fun i => ((sEnv' i).1.init (sEnv' i).2, (τs i).init (sEnv' i).2, (sEnv' i).2))
          (applyEvenGuards quants _ 0 (Nat.zero_add _)
            (.imp (trivialFormula states _) (φ.mapAP Sum.inl))) ↔ (quants j = true) :=
      fun τs => satNQ_applyEvenGuards_of_odd M (fun i => (sEnv' i).1) τs _ quants _ 0
        (Nat.zero_add _) j (Nat.zero_le _) (fun i _ hi => hbefore i hi) hodd _
    simp_rw [hstep]
    exact ⟨fun h => h (fun _ => StutterScheduler.trivial.{0} M.bipartiteCover)
        (fun i => M.bipartiteCover.isFairStutter_trivial _),
      fun h _ _ => h⟩

private theorem snoc_hyperExp (M : MDP S AP Act) {nSched nState : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (sIdx : Fin nState → Fin nSched)
    (sVal : Fin nState → S) (v : Fin nSched) (s : S) :
    @Fin.snoc _ (fun _ => MDP.HyperExperiment M)
      (fun i => ⟨σEnv (sIdx i), ((σEnv (sIdx i)).init (sVal i), sVal i)⟩)
      ⟨σEnv v, ((σEnv v).init s, s)⟩ =
    fun i => ⟨σEnv (@Fin.snoc _ (fun _ => Fin nSched) sIdx v i),
      ((σEnv (@Fin.snoc _ (fun _ => Fin nSched) sIdx v i)).init
        (@Fin.snoc _ (fun _ => S) sVal s i),
        @Fin.snoc _ (fun _ => S) sVal s i)⟩ := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have h1 : @Fin.snoc _ (fun _ => Fin nSched) sIdx v (Fin.last nState) = v := Fin.snoc_last _ _
    have h2 : @Fin.snoc _ (fun _ => S) sVal s (Fin.last nState) = s := Fin.snoc_last _ _
    rw [Fin.snoc_last, h1, h2]
  · intro j
    have h1 : @Fin.snoc _ (fun _ => Fin nSched) sIdx v j.castSucc = sIdx j :=
      Fin.snoc_castSucc _ _ _
    have h2 : @Fin.snoc _ (fun _ => S) sVal s j.castSucc = sVal j :=
      Fin.snoc_castSucc _ _ _
    rw [Fin.snoc_castSucc, h1, h2]

private theorem snoc_bipartiteSEnv (M : MDP S AP Act) {nSched nState : ℕ}
    (σEnv' : Fin nSched → Scheduler.{0} M.bipartiteCover) (sIdx : Fin nState → Fin nSched)
    (sVal : Fin nState → S) (v : Fin nSched) (s : S) :
    @Fin.snoc _ (fun _ => Scheduler.{0} M.bipartiteCover × (S × Bool))
      (fun i => (σEnv' (sIdx i), (sVal i, false))) (σEnv' v, (s, false)) =
    fun i => (σEnv' (@Fin.snoc _ (fun _ => Fin nSched) sIdx v i),
      (@Fin.snoc _ (fun _ => S) sVal s i, false)) := by
  funext i; refine Fin.lastCases ?_ ?_ i <;> simp

/-- State-level induction for the HyperPCTL → AHyperPCTL embedding. -/
private theorem satHyperState_iff_translate (M : MDP S AP Act) (states : List (S × Bool))
    (hstates : ∀ u : S × Bool, u ∈ states)
    {nSched nState : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (σEnv' : Fin nSched → Scheduler.{0} M.bipartiteCover)
    (hrel : ∀ k, BipartiteSchedRel M (σEnv k) (σEnv' k))
    (sIdx : Fin nState → Fin nSched) (sVal : Fin nState → S)
    (quants : Fin nState → Bool) (φ : HyperStateFormula AP nSched nState) :
    M.satHyperState σEnv
        (fun i => ⟨σEnv (sIdx i), ((σEnv (sIdx i)).init (sVal i), sVal i)⟩) φ ↔
      M.bipartiteCover.satState σEnv'
        (fun i => (σEnv' (sIdx i), (sVal i, false)))
        (translateHyperStateWith states quants φ) := by
  induction φ with
  | forallState v φ ih =>
    rw [MDP.satHyperState_forallState, translateHyperStateWith, MDP.satState_forallState]
    constructor
    · intro h ⟨s, b⟩
      cases b with
      | false =>
        have hs := h s
        rw [snoc_hyperExp] at hs
        rw [snoc_bipartiteSEnv]
        exact (ih (Fin.snoc sIdx v) (Fin.snoc sVal s) (Fin.snoc quants true)).1 hs
      | true =>
        have hodd := satState_translate_of_odd M states σEnv'
          (@Fin.snoc _ (fun _ => Scheduler.{0} M.bipartiteCover × (S × Bool))
            (fun i => (σEnv' (sIdx i), (sVal i, false))) (σEnv' v, (s, true)))
          (Fin.snoc quants true) φ (Fin.last _)
          (fun i hi => by
            have hi' : i.1 < _ := hi
            have : i = Fin.castSucc ⟨i.1, hi'⟩ := Fin.ext rfl
            rw [this, Fin.snoc_castSucc])
          (by rw [Fin.snoc_last])
        rw [hodd, Fin.snoc_last]
    · intro h s
      have hs := h (s, false)
      rw [snoc_hyperExp]
      rw [snoc_bipartiteSEnv] at hs
      exact (ih (Fin.snoc sIdx v) (Fin.snoc sVal s) (Fin.snoc quants true)).2 hs
  | existsState v φ ih =>
    rw [MDP.satHyperState_existsState, translateHyperStateWith, MDP.satState_existsState]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨(s, false), ?_⟩
      rw [snoc_hyperExp] at hs
      rw [snoc_bipartiteSEnv]
      exact (ih (Fin.snoc sIdx v) (Fin.snoc sVal s) (Fin.snoc quants false)).1 hs
    · rintro ⟨⟨s, b⟩, hs⟩
      cases b with
      | false =>
        refine ⟨s, ?_⟩
        rw [snoc_hyperExp]
        rw [snoc_bipartiteSEnv] at hs
        exact (ih (Fin.snoc sIdx v) (Fin.snoc sVal s) (Fin.snoc quants false)).2 hs
      | true =>
        have hodd := satState_translate_of_odd M states σEnv'
          (@Fin.snoc _ (fun _ => Scheduler.{0} M.bipartiteCover × (S × Bool))
            (fun i => (σEnv' (sIdx i), (sVal i, false))) (σEnv' v, (s, true)))
          (Fin.snoc quants false) φ (Fin.last _)
          (fun i hi => by
            have hi' : i.1 < _ := hi
            have : i = Fin.castSucc ⟨i.1, hi'⟩ := Fin.ext rfl
            rw [this, Fin.snoc_castSucc])
          (by rw [Fin.snoc_last])
        rw [hodd, Fin.snoc_last] at hs
        exact Bool.noConfusion hs
  | ofNQ φ =>
    rw [MDP.satHyperState_ofNQ, translateHyperStateWith, MDP.satState_ofStut,
      satStutter_addAllForallStut_zero]
    constructor
    · intro hsat τs _
      rw [satNQ_applyEvenGuards_of_all_even M _ _ _ _ _ _ _ (fun _ _ => rfl), DTMC.satNQ_imp]
      intro htriv
      exact (satNQ_mapAP_of_trivialFormula M states hstates (fun i => σEnv (sIdx i))
        (fun i => σEnv' (sIdx i)) (fun i => hrel (sIdx i)) sVal τs htriv φ).2 hsat
    · intro hall
      have hspec := hall (fun _ => StutterScheduler.trivial.{0} M.bipartiteCover)
        (fun i => M.bipartiteCover.isFairStutter_trivial _)
      rw [satNQ_applyEvenGuards_of_all_even M _ _ _ _ _ _ _ (fun _ _ => rfl), DTMC.satNQ_imp]
        at hspec
      have htriv := satNQ_trivialFormula_of_trivial M states (fun i => σEnv' (sIdx i))
        (fun i => ((σEnv' (sIdx i)).init (sVal i, false),
          (StutterScheduler.trivial.{0} M.bipartiteCover).init (sVal i, false), (sVal i, false)))
      exact (satNQ_mapAP_of_trivialFormula M states hstates (fun i => σEnv (sIdx i))
        (fun i => σEnv' (sIdx i)) (fun i => hrel (sIdx i)) sVal
        (fun _ => StutterScheduler.trivial.{0} M.bipartiteCover) htriv φ).1 (hspec htriv)

private theorem snoc_bipartiteSchedRel (M : MDP S AP Act) {nSched : ℕ}
    {σEnv : Fin nSched → Scheduler.{0} M} {σEnv' : Fin nSched → Scheduler.{0} M.bipartiteCover}
    (hrel : ∀ k, BipartiteSchedRel M (σEnv k) (σEnv' k))
    {σ : Scheduler.{0} M} {σ' : Scheduler.{0} M.bipartiteCover}
    (hnew : BipartiteSchedRel M σ σ') :
    ∀ k, BipartiteSchedRel M (@Fin.snoc _ (fun _ => Scheduler.{0} M) σEnv σ k)
      (@Fin.snoc _ (fun _ => Scheduler.{0} M.bipartiteCover) σEnv' σ' k) := fun k =>
  Fin.lastCases (by simp only [Fin.snoc_last]; exact hnew)
    (fun j => by simp only [Fin.snoc_castSucc]; exact hrel j) k

/-- Scheduler-level induction for the HyperPCTL → AHyperPCTL embedding. -/
private theorem satHyperSched_iff_translate (M : MDP S AP Act) (states : List (S × Bool))
    (hstates : ∀ u : S × Bool, u ∈ states)
    {nSched : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (σEnv' : Fin nSched → Scheduler.{0} M.bipartiteCover)
    (hrel : ∀ k, BipartiteSchedRel M (σEnv k) (σEnv' k))
    (φ : HyperSchedFormula AP nSched) :
    M.satHyperSched σEnv φ ↔
      M.bipartiteCover.satSched σEnv' (translateHyperSchedWith states φ) := by
  induction φ with
  | forallSched φ ih =>
    rw [MDP.satHyperSched_forallSched, translateHyperSchedWith, MDP.satSched_forallSched]
    exact ⟨fun h σ' => (ih _ _ (snoc_bipartiteSchedRel M hrel (bipartiteSchedRel_proj M σ'))).1
        (h σ'.projBipartite),
      fun h σ => (ih _ _ (snoc_bipartiteSchedRel M hrel (bipartiteSchedRel_lift M σ))).2
        (h σ.liftBipartite)⟩
  | existsSched φ ih =>
    rw [MDP.satHyperSched_existsSched, translateHyperSchedWith, MDP.satSched_existsSched]
    exact ⟨fun ⟨σ, h⟩ => ⟨σ.liftBipartite,
        (ih _ _ (snoc_bipartiteSchedRel M hrel (bipartiteSchedRel_lift M σ))).1 h⟩,
      fun ⟨σ', h⟩ => ⟨σ'.projBipartite,
        (ih _ _ (snoc_bipartiteSchedRel M hrel (bipartiteSchedRel_proj M σ'))).2 h⟩⟩
  | ofState φ =>
    rw [MDP.satHyperSched_ofState, translateHyperSchedWith, MDP.satSched_ofState]
    have h0 : (Fin.elim0 : Fin 0 → MDP.HyperExperiment M) =
        fun i => ⟨σEnv (Fin.elim0 i),
          ((σEnv (Fin.elim0 i)).init (Fin.elim0 i), Fin.elim0 i)⟩ := by
      funext i; exact Fin.elim0 i
    have h0' : (Fin.elim0 : Fin 0 → Scheduler.{0} M.bipartiteCover × (S × Bool)) =
        fun i => (σEnv' (Fin.elim0 i), (Fin.elim0 i, false)) := by
      funext i; exact Fin.elim0 i
    rw [h0, h0']
    exact satHyperState_iff_translate M states hstates σEnv σEnv' hrel Fin.elim0 Fin.elim0
      Fin.elim0 φ

/-- **Lemma 1 (Part 1, explicit state list)**: AHyperPCTL is at least as expressive as HyperPCTL
via the self-loop-free bipartite double cover `M.bipartiteCover` (`main.tex:1000-1005`). -/
theorem hyperPCTL_iff_translate_aHyperPCTLWith (M : MDP S AP Act) (states : List (S × Bool))
    (hstates : ∀ u : S × Bool, u ∈ states) (φ : HyperPCTLFormula AP) :
    M.SatisfiesHyperPCTL φ ↔ M.bipartiteCover.Satisfies (translateHyperPCTLWith states φ) := by
  rw [MDP.satisfiesHyperPCTL_iff, MDP.satisfies_iff, translateHyperPCTLWith]
  exact satHyperSched_iff_translate M states hstates Fin.elim0 Fin.elim0 (fun k => Fin.elim0 k) φ

/-- **Lemma 1 (Part 1)**: For every finite MDP `M` and every HyperPCTL formula `φ`,
`M ⊨_{HyperPCTL} φ ↔ M.bipartiteCover ⊨_{AHyperPCTL} translateHyperPCTL φ`
(`main.tex:1000-1005`). -/
theorem hyperPCTL_iff_translate_aHyperPCTL (M : MDP S AP Act) (φ : HyperPCTLFormula AP) :
    M.SatisfiesHyperPCTL φ ↔ M.bipartiteCover.Satisfies (translateHyperPCTL (S := S) φ) :=
  hyperPCTL_iff_translate_aHyperPCTLWith M (Finset.univ : Finset (S × Bool)).toList
    (fun u => Finset.mem_toList.2 (Finset.mem_univ u)) φ

/-- Computable rational-fragment specialization of `hyperPCTL_iff_translate_aHyperPCTLWith`
for the undecidability reduction (Theorem 1). -/
theorem ratHyperPCTL_iff_translate_ratAHyperPCTLWith (M : MDP S AP Act)
    (states : List (S × Bool)) (hstates : ∀ u : S × Bool, u ∈ states)
    (φ : RatHyperPCTLFormula AP) :
    M.SatisfiesHyperPCTL φ.toHyperPCTL ↔
      M.bipartiteCover.Satisfies (translateRatHyperPCTLWith states φ).toAHyperPCTL := by
  rw [toAHyperPCTL_translateRatHyperPCTLWith]
  exact hyperPCTL_iff_translate_aHyperPCTLWith M states hstates φ.toHyperPCTL

end EmbeddingProof

end Papers.arxiv_2307_05282

end
