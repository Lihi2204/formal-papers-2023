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

public import Papers.arxiv_2307_05282.DTMC
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# MDPs, Schedulers, Stutter-Schedulers, and Induced DTMCs

This module formalizes Markov decision processes (Definition 2, `def:mdp`), schedulers
(Definition 3, `def:scheduler`), stutter-schedulers (Definition 4, `def:stutterscheduler`),
stutter-induced DTMCs and fairness (Definition 5, `def:stutterinduceddtmc`), product induced DTMCs
(Definition 7, `main.tex:710-715`), and `m`-bounded counting stutter-schedulers (Definition 8,
`def:continhstutterscheduler`) for `arXiv:2307.05282`.

## Main definitions

* `Papers.arxiv_2307_05282.MDP`: Finite Markov decision processes (`def:mdp`).
* `Papers.arxiv_2307_05282.Scheduler`: Countable-mode probabilistic schedulers (`def:scheduler`).
* `Papers.arxiv_2307_05282.StutterDecision`, `Papers.arxiv_2307_05282.StutterScheduler`:
  Stutter-schedulers (`def:stutterscheduler`).
* `Papers.arxiv_2307_05282.MDP.inducedDTMC`, `MDP.stutterInducedDTMC`, `MDP.isFairStutter`:
  Synchronous and stutter-induced DTMCs (`def:stutterinduceddtmc`) and fairness (`main.tex:702`).
* `Papers.arxiv_2307_05282.MDP.inducedProductDTMC`, `MDP.hyperInducedProductDTMC`:
  Product induced DTMCs (Definition 7).
* `Papers.arxiv_2307_05282.CountingStutterScheduler`: `m`-bounded counting stutter-schedulers
  (Definition 8, `def:continhstutterscheduler`).

## Main results

* `Papers.arxiv_2307_05282.MDP.stutterInducedDTMC_prob`: Exact 4-case transition probability
  formula of Definition 5 (`def:stutterinduceddtmc`).
* `Papers.arxiv_2307_05282.MDP.isFairStutter_trivial`: The trivial stutter-scheduler is fair.
* `Papers.arxiv_2307_05282.CountingStutterScheduler.toStutterScheduler_isFair`: Every
  `m`-bounded counting stutter-scheduler is fair for every scheduler.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_05282

universe u

/-! ### Definition 2: Markov Decision Processes (`def:mdp`) -/

/-- A Markov decision process (MDP) `M = (S, AP, L, Act, P)` (Definition 2, `def:mdp`,
`main.tex:601-615`). -/
@[ext]
structure MDP (S : Type*) (AP : Type*) (Act : Type*) [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] where
  /-- Labeling function `L : S → 2^AP`. -/
  label : S → Set AP
  /-- Transition probability function `P : S × Act × S → [0, 1]`. -/
  trans : S → Act → S → ℝ
  /-- Transition probabilities are nonnegative. -/
  trans_nonneg : ∀ s α s', 0 ≤ trans s α s'
  /-- Every state has at least one enabled action (whose outgoing probabilities sum to `1`). -/
  enabled_nonempty : ∀ s, ∃ α : Act, ∑ s' : S, trans s α s' = 1
  /-- Every action is either enabled (sum `= 1`) or disabled (sum `= 0`). -/
  sum_eq_one_or_zero : ∀ s α, ∑ s' : S, trans s α s' = 1 ∨ ∑ s' : S, trans s α s' = 0

namespace MDP

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]

/-- The set `Act(s)` of enabled actions at state `s` (`main.tex:610-611`). -/
def enabledActions (M : MDP S AP Act) (s : S) : Set Act :=
  {α | ∑ s' : S, M.trans s α s' = 1}

theorem mem_enabledActions_iff (M : MDP S AP Act) (s : S) (α : Act) :
    α ∈ M.enabledActions s ↔ ∑ s' : S, M.trans s α s' = 1 := Iff.rfl

theorem enabledActions_nonempty (M : MDP S AP Act) (s : S) :
    (M.enabledActions s).Nonempty :=
  M.enabled_nonempty s

theorem sum_trans_eq_zero_of_not_enabled (M : MDP S AP Act) {s : S} {α : Act}
    (h : α ∉ M.enabledActions s) : ∑ s' : S, M.trans s α s' = 0 :=
  (M.sum_eq_one_or_zero s α).resolve_left h

theorem trans_eq_zero_of_not_enabled (M : MDP S AP Act) {s : S} {α : Act}
    (h : α ∉ M.enabledActions s) (s' : S) : M.trans s α s' = 0 := by
  have hsum := M.sum_trans_eq_zero_of_not_enabled h
  have hle : M.trans s α s' ≤ ∑ t : S, M.trans s α t :=
    Finset.single_le_sum (fun t _ => M.trans_nonneg s α t) (Finset.mem_univ s')
  linarith [M.trans_nonneg s α s']

theorem trans_le_one (M : MDP S AP Act) (s : S) (α : Act) (s' : S) : M.trans s α s' ≤ 1 := by
  have hle : M.trans s α s' ≤ ∑ t : S, M.trans s α t :=
    Finset.single_le_sum (fun t _ => M.trans_nonneg s α t) (Finset.mem_univ s')
  rcases M.sum_eq_one_or_zero s α with h | h <;> linarith

/-- Enabled actions as a `Finset`, using classical decidability. -/
def enabledActionsFinset (M : MDP S AP Act) (s : S) : Finset Act := by
  classical
  exact Finset.univ.filter fun α => ∑ s' : S, M.trans s α s' = 1

/-- Disabled actions as a `Finset`, using classical decidability. -/
def disabledActionsFinset (M : MDP S AP Act) (s : S) : Finset Act := by
  classical
  exact Finset.univ.filter fun α => ∑ s' : S, M.trans s α s' ≠ 1

theorem mem_enabledActionsFinset_iff (M : MDP S AP Act) (s : S) (α : Act) :
    α ∈ M.enabledActionsFinset s ↔ α ∈ M.enabledActions s := by
  classical
  simp [enabledActionsFinset, enabledActions]

theorem mem_disabledActionsFinset_iff (M : MDP S AP Act) (s : S) (α : Act) :
    α ∈ M.disabledActionsFinset s ↔ α ∉ M.enabledActions s := by
  classical
  simp [disabledActionsFinset, enabledActions]

theorem enabledActionsFinset_nonempty (M : MDP S AP Act) (s : S) :
    (M.enabledActionsFinset s).Nonempty := by
  obtain ⟨α, hα⟩ := M.enabled_nonempty s
  exact ⟨α, (M.mem_enabledActionsFinset_iff s α).2 hα⟩

/-- Next-state distribution `PMF S` for `(s, α)` (returning `PMF.pure s` on disabled actions,
which receive probability `0` under every scheduler). -/
def transPMF (M : MDP S AP Act) (s : S) (α : Act) : PMF S := by
  classical
  exact if h : α ∈ M.enabledActions s then
    pmfOfReal (M.trans s α) (M.trans_nonneg s α) h
  else
    PMF.pure s

theorem transPMF_apply_of_enabled (M : MDP S AP Act) {s : S} {α : Act}
    (h : α ∈ M.enabledActions s) (s' : S) :
    M.transPMF s α s' = ENNReal.ofReal (M.trans s α s') := by
  unfold transPMF
  split_ifs
  exact pmfOfReal_apply _ _ _ s'

end MDP

/-! ### Definition 3: Schedulers (`def:scheduler`) -/

/-- A scheduler `σ = (Q, mode, init, act)` for an MDP `M` (Definition 3, `def:scheduler`,
`main.tex:621-630`). The mode set `Mode` is a non-empty countable type in universe `v`. -/
structure Scheduler.{v} {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]
    (M : MDP S AP Act) where
  /-- Non-empty countable set of modes `Q`. -/
  Mode : Type v
  [mode_nonempty : Nonempty Mode]
  [mode_countable : Countable Mode]
  /-- Mode transition function `mode : Q × S → Q`. -/
  modef : Mode → S → Mode
  /-- Starting mode selector `init : S → Q`. -/
  init : S → Mode
  /-- Probabilistic action selector `act : Q × S × Act → [0, 1]`. -/
  act : Mode → S → Act → ℝ
  /-- Action probabilities are nonnegative. -/
  act_nonneg : ∀ q s α, 0 ≤ act q s α
  /-- Action probabilities sum to `1` over all actions (supported on `Act(s)`). -/
  sum_act_eq_one : ∀ q s, ∑ α : Act, act q s α = 1
  /-- Disabled actions receive probability `0`. -/
  act_eq_zero_of_not_enabled : ∀ q s α, α ∉ M.enabledActions s → act q s α = 0

namespace Scheduler

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]
variable {M : MDP S AP Act}

instance instNonemptyMode (σ : Scheduler M) : Nonempty σ.Mode := σ.mode_nonempty
instance instCountableMode (σ : Scheduler M) : Countable σ.Mode := σ.mode_countable

theorem act_le_one (σ : Scheduler M) (q : σ.Mode) (s : S) (α : Act) : σ.act q s α ≤ 1 := by
  have hle : σ.act q s α ≤ ∑ β : Act, σ.act q s β :=
    Finset.single_le_sum (fun β _ => σ.act_nonneg q s β) (Finset.mem_univ α)
  linarith [σ.sum_act_eq_one q s]

/-- Sum of `act` over the enabled actions `Act(s)` equals `1` (`main.tex:628`). -/
theorem sum_act_enabled (σ : Scheduler M) (q : σ.Mode) (s : S) :
    ∑ α ∈ M.enabledActionsFinset s, σ.act q s α = 1 := by
  rw [← σ.sum_act_eq_one q s]
  refine Finset.sum_subset (Finset.subset_univ _) fun α _ hα => ?_
  rw [M.mem_enabledActionsFinset_iff] at hα
  exact σ.act_eq_zero_of_not_enabled q s α hα

/-- Sum of `act` over disabled actions `Act \ Act(s)` equals `0` (`main.tex:628`). -/
theorem sum_act_disabled (σ : Scheduler M) (q : σ.Mode) (s : S) :
    ∑ α ∈ M.disabledActionsFinset s, σ.act q s α = 0 := by
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [M.mem_disabledActionsFinset_iff] at hα
  exact σ.act_eq_zero_of_not_enabled q s α hα

/-- A scheduler is *finite-memory* if its mode set is finite (`main.tex:633`). -/
def IsFiniteMemory (σ : Scheduler M) : Prop := Finite σ.Mode

/-- A scheduler is *memoryless* if its mode set is a singleton (`main.tex:633`). -/
def IsMemoryless (σ : Scheduler M) : Prop := Subsingleton σ.Mode

theorem isMemoryless_iff (σ : Scheduler M) : σ.IsMemoryless ↔ Subsingleton σ.Mode := by
  unfold IsMemoryless; rfl

/-- A scheduler is *deterministic* if every action probability is `0` or `1` (`main.tex:634`). -/
def IsDeterministic (σ : Scheduler M) : Prop :=
  ∀ q s α, σ.act q s α = 0 ∨ σ.act q s α = 1

/-- Section 5 restriction (`main.tex:1106-1108`): a probabilistic memoryless scheduler that makes
identical decisions in states with identical enabled action sets. -/
def IsActionSetUniform (σ : Scheduler M) : Prop :=
  σ.IsMemoryless ∧ ∀ q₁ q₂ s₁ s₂, M.enabledActions s₁ = M.enabledActions s₂ →
    ∀ α, σ.act q₁ s₁ α = σ.act q₂ s₂ α

theorem isActionSetUniform_iff (σ : Scheduler M) :
    σ.IsActionSetUniform ↔
      σ.IsMemoryless ∧ ∀ q₁ q₂ s₁ s₂, M.enabledActions s₁ = M.enabledActions s₂ →
        ∀ α, σ.act q₁ s₁ α = σ.act q₂ s₂ α := by
  unfold IsActionSetUniform; rfl

/-- Construct a memoryless scheduler (with `Mode = PUnit`) from a per-state action distribution. -/
@[expose]
def mkMemoryless (M : MDP S AP Act) (act : S → Act → ℝ)
    (hnonneg : ∀ s α, 0 ≤ act s α) (hsum : ∀ s, ∑ α, act s α = 1)
    (hdis : ∀ s α, α ∉ M.enabledActions s → act s α = 0) : Scheduler.{u} M where
  Mode := PUnit.{u + 1}
  modef _ _ := PUnit.unit
  init _ := PUnit.unit
  act _ s α := act s α
  act_nonneg _ := hnonneg
  sum_act_eq_one _ := hsum
  act_eq_zero_of_not_enabled _ := hdis

@[simp]
theorem mkMemoryless_init (M : MDP S AP Act) (act : S → Act → ℝ)
    (hnonneg : ∀ s α, 0 ≤ act s α) (hsum : ∀ s, ∑ α, act s α = 1)
    (hdis : ∀ s α, α ∉ M.enabledActions s → act s α = 0) (s : S) :
    (mkMemoryless.{u} M act hnonneg hsum hdis).init s = PUnit.unit := rfl

@[simp]
theorem mkMemoryless_modef (M : MDP S AP Act) (act : S → Act → ℝ)
    (hnonneg : ∀ s α, 0 ≤ act s α) (hsum : ∀ s, ∑ α, act s α = 1)
    (hdis : ∀ s α, α ∉ M.enabledActions s → act s α = 0)
    (q : (mkMemoryless.{u} M act hnonneg hsum hdis).Mode) (s : S) :
    (mkMemoryless.{u} M act hnonneg hsum hdis).modef q s = PUnit.unit := rfl

@[simp]
theorem mkMemoryless_act (M : MDP S AP Act) (act : S → Act → ℝ)
    (hnonneg : ∀ s α, 0 ≤ act s α) (hsum : ∀ s, ∑ α, act s α = 1)
    (hdis : ∀ s α, α ∉ M.enabledActions s → act s α = 0)
    (q : (mkMemoryless.{u} M act hnonneg hsum hdis).Mode) (s : S) (α : Act) :
    (mkMemoryless.{u} M act hnonneg hsum hdis).act q s α = act s α := rfl

theorem mkMemoryless_isMemoryless (M : MDP S AP Act) (act : S → Act → ℝ)
    (hnonneg : ∀ s α, 0 ≤ act s α) (hsum : ∀ s, ∑ α, act s α = 1)
    (hdis : ∀ s α, α ∉ M.enabledActions s → act s α = 0) :
    (mkMemoryless.{u} M act hnonneg hsum hdis).IsMemoryless :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- Every MDP admits at least one deterministic memoryless scheduler (picking an arbitrary
enabled action at each state). -/
def canonicalDeterministic (M : MDP S AP Act) : Scheduler.{u} M := by
  classical
  let pick : S → Act := fun s => (M.enabled_nonempty s).choose
  refine mkMemoryless.{u} M (fun s α => if α = pick s then 1 else 0)
    (fun s α => by split_ifs <;> norm_num)
    (fun s => by simp)
    (fun s α hα => ?_)
  have hp : pick s ∈ M.enabledActions s := (M.enabled_nonempty s).choose_spec
  rw [ite_eq_right_iff]
  intro heq
  exact (hα (heq ▸ hp)).elim

instance nonempty_scheduler (M : MDP S AP Act) : Nonempty (Scheduler.{u} M) :=
  ⟨canonicalDeterministic.{u} M⟩

end Scheduler

/-! ### Definition 4: Stutter-Schedulers (`def:stutterscheduler`) -/

/-- Stutter-scheduler decision: either stutter (`ε`) or proceed (`ε̄`) (`main.tex:654`). -/
inductive StutterDecision where
  /-- Stutter (`ε`): remain in the current MDP state and scheduler mode. -/
  | stutter
  /-- Proceed (`ε̄`): execute the action chosen by the scheduler. -/
  | proceed
  deriving DecidableEq, Repr

instance : Fintype StutterDecision where
  elems := {.stutter, .proceed}
  complete := fun d => by cases d <;> simp

theorem sum_stutterDecision {α : Type*} [AddCommMonoid α] (f : StutterDecision → α) :
    ∑ d : StutterDecision, f d = f .stutter + f .proceed := by
  change ({.stutter, .proceed} : Finset StutterDecision).sum f = _
  rw [Finset.sum_pair StutterDecision.noConfusion]

/-- A stutter-scheduler `τ = (Q^ε, mode^ε, init^ε, act^ε)` for an MDP `M`
(Definition 4, `def:stutterscheduler`, `main.tex:656-664`). -/
structure StutterScheduler.{v} {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) where
  /-- Non-empty countable set of stutter-scheduler modes `Q^ε`. -/
  Mode : Type v
  [mode_nonempty : Nonempty Mode]
  [mode_countable : Countable Mode]
  /-- Mode transition function `mode^ε : Q^ε × S × Act → Q^ε`. -/
  modef : Mode → S → Act → Mode
  /-- Starting mode selector `init^ε : S → Q^ε`. -/
  init : S → Mode
  /-- Stutter decision probability `act^ε : Q^ε × S × Act × {ε, ε̄} → [0, 1]`. -/
  act : Mode → S → Act → StutterDecision → ℝ
  /-- Decision probabilities are nonnegative. -/
  act_nonneg : ∀ q s α d, 0 ≤ act q s α d
  /-- Stutter and proceed probabilities sum to `1` (`main.tex:661`). -/
  act_stutter_add_proceed :
    ∀ q s α, act q s α .stutter + act q s α .proceed = 1

namespace StutterScheduler

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]
variable {M : MDP S AP Act}

instance instNonemptyMode (τ : StutterScheduler M) : Nonempty τ.Mode := τ.mode_nonempty
instance instCountableMode (τ : StutterScheduler M) : Countable τ.Mode := τ.mode_countable

theorem act_le_one (τ : StutterScheduler M) (q : τ.Mode) (s : S) (α : Act)
    (d : StutterDecision) : τ.act q s α d ≤ 1 := by
  cases d
  · linarith [τ.act_stutter_add_proceed q s α, τ.act_nonneg q s α .proceed]
  · linarith [τ.act_stutter_add_proceed q s α, τ.act_nonneg q s α .stutter]

/-- A stutter-scheduler is *finite-memory* if its mode set is finite (`main.tex:701`). -/
def IsFiniteMemory (τ : StutterScheduler M) : Prop := Finite τ.Mode

/-- A stutter-scheduler is *memoryless* if its mode set is a singleton (`main.tex:701`). -/
def IsMemoryless (τ : StutterScheduler M) : Prop := Subsingleton τ.Mode

/-- A stutter-scheduler is *deterministic* if all decision probabilities lie in `{0, 1}`
(`main.tex:701`). -/
def IsDeterministic (τ : StutterScheduler M) : Prop :=
  ∀ q s α d, τ.act q s α d = 0 ∨ τ.act q s α d = 1

/-- The trivial stutter-scheduler that always proceeds (`act^ε(·, ε̄) = 1`, `act^ε(·, ε) = 0`). -/
@[expose]
def trivial (M : MDP S AP Act) : StutterScheduler.{u} M where
  Mode := PUnit.{u + 1}
  modef _ _ _ := PUnit.unit
  init _ := PUnit.unit
  act _ _ _ d := match d with | .stutter => 0 | .proceed => 1
  act_nonneg _ _ _ d := by cases d <;> norm_num
  act_stutter_add_proceed _ _ _ := by norm_num

@[simp]
theorem trivial_act_stutter (M : MDP S AP Act) (q : (trivial.{u} M).Mode) (s : S) (α : Act) :
    (trivial.{u} M).act q s α .stutter = 0 := rfl

@[simp]
theorem trivial_act_proceed (M : MDP S AP Act) (q : (trivial.{u} M).Mode) (s : S) (α : Act) :
    (trivial.{u} M).act q s α .proceed = 1 := rfl

instance nonempty_stutterScheduler (M : MDP S AP Act) : Nonempty (StutterScheduler.{u} M) :=
  ⟨trivial.{u} M⟩

end StutterScheduler

/-! ### Definition 5: Induced DTMCs (`def:stutterinduceddtmc`) & Fairness -/

namespace MDP

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]

/-- Synchronous (non-stuttering) DTMC `M^σ` induced by a scheduler `σ` on `M` (HyperPCTL). -/
def inducedDTMC (M : MDP S AP Act) (σ : Scheduler M) : DTMC (σ.Mode × S) AP where
  chain := ⟨fun x =>
    let q := x.1
    let s := x.2
    (pmfOfReal (σ.act q s) (σ.act_nonneg q s) (σ.sum_act_eq_one q s)).bind fun α =>
      (M.transPMF s α).map fun s' => (σ.modef q s, s')⟩
  label := fun x => M.label x.2

/-- Exact transition probability of the synchronous induced DTMC `M^σ`. -/
theorem inducedDTMC_prob (M : MDP S AP Act) (σ : Scheduler M) (q q' : σ.Mode) (s s' : S) :
    (M.inducedDTMC σ).prob (q, s) (q', s') =
      by classical
         exact if q' = σ.modef q s then ∑ α : Act, σ.act q s α * M.trans s α s' else 0 := by
  classical
  rw [DTMC.prob_eq_toReal]
  unfold inducedDTMC
  simp only [PMF.bind_apply, PMF.map_apply, pmfOfReal_apply]
  rw [tsum_fintype]
  have hsum_eq :
      (∑ α : Act, ENNReal.ofReal (σ.act q s α) *
        ∑' t : S, @ite ℝ≥0∞ ((q', s') = (σ.modef q s, t)) (Classical.propDecidable _)
          (M.transPMF s α t) 0) =
      ∑ α : Act, ENNReal.ofReal (if q' = σ.modef q s then σ.act q s α * M.trans s α s' else 0) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hen : α ∈ M.enabledActions s
    · by_cases hq : q' = σ.modef q s
      · subst hq
        simp only [↓reduceIte]
        rw [tsum_eq_single s']
        · simp only [↓reduceIte, M.transPMF_apply_of_enabled hen s',
            ← ENNReal.ofReal_mul (σ.act_nonneg q s α)]
        · intro t ht
          split_ifs with heq
          · exact (ht (Prod.mk.inj heq).2.symm).elim
          · rfl
      · simp only [hq, ↓reduceIte, ENNReal.ofReal_zero]
        have hz : (∑' t : S, @ite ℝ≥0∞ ((q', s') = (σ.modef q s, t)) (Classical.propDecidable _)
            (M.transPMF s α t) 0) = 0 := by
          refine tsum_eq_zero_iff.2 fun t => ?_
          split_ifs with heq
          · exact (hq (Prod.mk.inj heq).1).elim
          · rfl
        rw [hz, mul_zero]
    · have h0 : σ.act q s α = 0 := σ.act_eq_zero_of_not_enabled q s α hen
      rw [h0, ENNReal.ofReal_zero, zero_mul, zero_mul, ite_self, ENNReal.ofReal_zero]
  rw [hsum_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => by
      split_ifs
      · exact mul_nonneg (σ.act_nonneg q s α) (M.trans_nonneg s α s')
      · exact le_rfl),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun α _ => by
      split_ifs
      · exact mul_nonneg (σ.act_nonneg q s α) (M.trans_nonneg s α s')
      · exact le_rfl)]
  by_cases hq : q' = σ.modef q s <;> simp [hq]

/-- Auxiliary decision-tracking Markov chain on `Q × Q^ε × S × StutterDecision` for `σ` and `τ`:
at each step, samples an action `α` from `σ`, a decision `d ∈ {ε, ε̄}` from `τ`, and records `d`
in the fourth component. Projecting away `d` gives `M^{σ, τ}` exactly, and tracking `d` gives the
exact fairness event (`main.tex:702`). -/
def stutterStepDTMC (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M) :
    DTMC (σ.Mode × τ.Mode × S × StutterDecision) AP where
  chain := ⟨fun x =>
    let q := x.1
    let qε := x.2.1
    let s := x.2.2.1
    (pmfOfReal (σ.act q s) (σ.act_nonneg q s) (σ.sum_act_eq_one q s)).bind fun α =>
      let pDec : PMF StutterDecision :=
        pmfOfReal (τ.act qε s α) (τ.act_nonneg qε s α) (by
          rw [sum_stutterDecision]
          exact τ.act_stutter_add_proceed qε s α)
      pDec.bind fun d =>
        match d with
        | .stutter => PMF.pure (q, τ.modef qε s α, s, .stutter)
        | .proceed =>
          (M.transPMF s α).map fun s' => (σ.modef q s, τ.modef qε s α, s', .proceed)⟩
  label := fun x => M.label x.2.2.1

/-- The `stut` contribution in Definition 5 (`main.tex:695`). -/
def stutProb {M : MDP S AP Act} (σ : Scheduler M) (τ : StutterScheduler M)
    (q : σ.Mode) (qε qε' : τ.Mode) (s : S) : ℝ := by
  classical
  exact ∑ α ∈ Finset.univ.filter (fun α => τ.modef qε s α = qε'),
    σ.act q s α * τ.act qε s α .stutter

theorem stutProb_eq {M : MDP S AP Act} (σ : Scheduler M) (τ : StutterScheduler M)
    (q : σ.Mode) (qε qε' : τ.Mode) (s : S) :
    stutProb σ τ q qε qε' s =
      by classical
         exact ∑ α : Act, if τ.modef qε s α = qε' then
           σ.act q s α * τ.act qε s α .stutter else 0 := by
  classical
  unfold stutProb
  rw [Finset.sum_filter]

/-- The `cont` contribution in Definition 5 (`main.tex:697`). -/
def contProb (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M)
    (q : σ.Mode) (qε qε' : τ.Mode) (s s' : S) : ℝ := by
  classical
  exact ∑ α ∈ Finset.univ.filter (fun α => τ.modef qε s α = qε'),
    σ.act q s α * τ.act qε s α .proceed * M.trans s α s'

theorem contProb_eq (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M)
    (q : σ.Mode) (qε qε' : τ.Mode) (s s' : S) :
    M.contProb σ τ q qε qε' s s' =
      by classical
         exact ∑ α : Act, if τ.modef qε s α = qε' then
           σ.act q s α * τ.act qε s α .proceed * M.trans s α s' else 0 := by
  classical
  unfold contProb
  rw [Finset.sum_filter]

/-- The DTMC `M^{σ, τ}` induced by a scheduler `σ` and stutter-scheduler `τ`
(Definition 5, `def:stutterinduceddtmc`, `main.tex:673-699`). -/
def stutterInducedDTMC (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M) :
    DTMC (σ.Mode × τ.Mode × S) AP where
  chain := ⟨fun x =>
    ((M.stutterStepDTMC σ τ).chain (x.1, x.2.1, x.2.2, .proceed)).map
      fun y => (y.1, y.2.1, y.2.2.1)⟩
  label := fun x => M.label x.2.2

theorem stutterInducedDTMC_chain_step (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M)
    (x : σ.Mode × τ.Mode × S) :
    (M.stutterInducedDTMC σ τ).chain x =
      ((M.stutterStepDTMC σ τ).chain (x.1, x.2.1, x.2.2, .proceed)).map
        fun y => (y.1, y.2.1, y.2.2.1) := by
  unfold stutterInducedDTMC; rfl

/-- Exact transition probability of `M^{σ, τ}` in indicator-sum form. -/
theorem stutterInducedDTMC_prob_add (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M)
    (q q' : σ.Mode) (qε qε' : τ.Mode) (s s' : S) :
    (M.stutterInducedDTMC σ τ).prob (q, qε, s) (q', qε', s') =
      by classical
         exact (if q' = q ∧ s' = s then stutProb σ τ q qε qε' s else 0) +
           (if q' = σ.modef q s then M.contProb σ τ q qε qε' s s' else 0) := by
  classical
  rw [DTMC.prob_eq_toReal]
  unfold stutterInducedDTMC stutterStepDTMC
  simp only [PMF.map_bind, PMF.bind_apply, pmfOfReal_apply]
  rw [tsum_fintype]
  have hterm : ∀ α : Act,
      ENNReal.ofReal (σ.act q s α) *
        (∑' d : StutterDecision,
          ENNReal.ofReal (τ.act qε s α d) *
            (PMF.map (fun y : σ.Mode × τ.Mode × S × StutterDecision => (y.1, y.2.1, y.2.2.1))
              (match d with
                | .stutter => PMF.pure (q, τ.modef qε s α, s, .stutter)
                | .proceed =>
                  (M.transPMF s α).map fun t =>
                    (σ.modef q s, τ.modef qε s α, t, .proceed))) (q', qε', s')) =
      ENNReal.ofReal (if τ.modef qε s α = qε' then
        (if q' = q ∧ s' = s then σ.act q s α * τ.act qε s α .stutter else 0) +
        (if q' = σ.modef q s then
          σ.act q s α * τ.act qε s α .proceed * M.trans s α s' else 0)
        else 0) := by
    intro α
    by_cases hen : α ∈ M.enabledActions s
    · rw [tsum_fintype, sum_stutterDecision]
      simp only [PMF.map_comp]
      have hstut :
          (PMF.map (fun y : σ.Mode × τ.Mode × S × StutterDecision => (y.1, y.2.1, y.2.2.1))
              (PMF.pure (q, τ.modef qε s α, s, .stutter))) (q', qε', s') =
            ENNReal.ofReal (if τ.modef qε s α = qε' ∧ q' = q ∧ s' = s then 1 else 0) := by
        rw [PMF.map_apply, tsum_eq_single (q, τ.modef qε s α, s, StutterDecision.stutter)]
        · rw [PMF.pure_apply_self]
          by_cases h : (q', qε', s') = (q, τ.modef qε s α, s)
          · rcases Prod.mk.inj h with ⟨hq', hrest⟩
            rcases Prod.mk.inj hrest with ⟨hqε', hs'⟩
            simp [hqε'.symm, hq', hs']
          · have hnot : ¬ (τ.modef qε s α = qε' ∧ q' = q ∧ s' = s) := by
              rintro ⟨hqε', hq', hs'⟩
              exact h (by rw [hq', hqε', hs'])
            simp [h, hnot]
        · intro y hy
          simp [PMF.pure_apply_of_ne _ _ hy]
      have hcont :
          ((M.transPMF s α).map (fun t => (σ.modef q s, τ.modef qε s α, t)) (q', qε', s')) =
            ENNReal.ofReal (if τ.modef qε s α = qε' ∧ q' = σ.modef q s then
              M.trans s α s' else 0) := by
        rw [PMF.map_apply]
        by_cases hcond : τ.modef qε s α = qε' ∧ q' = σ.modef q s
        · rcases hcond with ⟨hqε', hq'⟩
          simp only [hqε', hq', and_self, ↓reduceIte]
          rw [tsum_eq_single s']
          · simp [M.transPMF_apply_of_enabled hen s']
          · intro t ht
            split_ifs with heq
            · exact (ht (Prod.mk.inj (Prod.mk.inj heq).2).2.symm).elim
            · rfl
        · simp only [hcond, ↓reduceIte, ENNReal.ofReal_zero]
          refine tsum_eq_zero_iff.2 fun t => ?_
          split_ifs with heq
          · rcases Prod.mk.inj heq with ⟨hq', hrest⟩
            rcases Prod.mk.inj hrest with ⟨hqε', _⟩
            exact (hcond ⟨hqε'.symm, hq'⟩).elim
          · rfl
      have hcomp_eq :
          ((fun y : σ.Mode × τ.Mode × S × StutterDecision => (y.1, y.2.1, y.2.2.1)) ∘
            fun t => (σ.modef q s, τ.modef qε s α, t, StutterDecision.proceed)) =
          fun t => (σ.modef q s, τ.modef qε s α, t) := rfl
      rw [hcomp_eq, hstut, hcont,
        ← ENNReal.ofReal_mul (τ.act_nonneg qε s α .stutter),
        ← ENNReal.ofReal_mul (τ.act_nonneg qε s α .proceed),
        ← ENNReal.ofReal_add
          (mul_nonneg (τ.act_nonneg qε s α .stutter) (by split_ifs <;> norm_num))
          (mul_nonneg (τ.act_nonneg qε s α .proceed)
            (by have := M.trans_nonneg s α s'; split_ifs <;> linarith)),
        ← ENNReal.ofReal_mul (σ.act_nonneg q s α)]
      congr 1
      by_cases hε : τ.modef qε s α = qε'
      · by_cases h1 : q' = q ∧ s' = s <;> by_cases h2 : q' = σ.modef q s <;>
          simp [hε, h1, h2, mul_add, mul_assoc]
      · simp [hε]
    · have h0 : σ.act q s α = 0 := σ.act_eq_zero_of_not_enabled q s α hen
      rw [h0, ENNReal.ofReal_zero, zero_mul]
      simp only [zero_mul, ite_self, add_zero, ENNReal.ofReal_zero]
  simp_rw [hterm]
  have hnn : ∀ α : Act, 0 ≤ (if τ.modef qε s α = qε' then
      (if q' = q ∧ s' = s then σ.act q s α * τ.act qε s α .stutter else 0) +
      (if q' = σ.modef q s then
        σ.act q s α * τ.act qε s α .proceed * M.trans s α s' else 0)
      else 0) := by
    intro α
    have h1 := σ.act_nonneg q s α
    have h2 := τ.act_nonneg qε s α .stutter
    have h3 := τ.act_nonneg qε s α .proceed
    have h4 := M.trans_nonneg s α s'
    have h13 := mul_nonneg h1 h3
    split_ifs <;> nlinarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => hnn α),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun α _ => hnn α)]
  simp only [stutProb, contProb, Finset.sum_filter]
  have hsplit_sum :
      (∑ x : Act, if τ.modef qε s x = qε' then
          (if q' = q ∧ s' = s then σ.act q s x * τ.act qε s x .stutter else 0) +
          (if q' = σ.modef q s then
            σ.act q s x * τ.act qε s x .proceed * M.trans s x s' else 0)
        else 0) =
      (∑ x : Act, if q' = q ∧ s' = s then
          if τ.modef qε s x = qε' then σ.act q s x * τ.act qε s x .stutter else 0
        else 0) +
      (∑ x : Act, if q' = σ.modef q s then
          if τ.modef qε s x = qε' then
            σ.act q s x * τ.act qε s x .proceed * M.trans s x s' else 0
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hε : τ.modef qε s α = qε' <;> by_cases h1 : q' = q ∧ s' = s <;>
      by_cases h2 : q' = σ.modef q s <;> simp [hε, h1, h2]
  rw [hsplit_sum]
  by_cases h1 : q' = q ∧ s' = s <;> by_cases h2 : q' = σ.modef q s <;> simp [h1, h2]

/-- **Definition 5 (`def:stutterinduceddtmc`, `main.tex:678-698`)**: Exact 4-case transition
probability formula for `M^{σ, τ}`. -/
theorem stutterInducedDTMC_prob (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M)
    (q q' : σ.Mode) (qε qε' : τ.Mode) (s s' : S) :
    (M.stutterInducedDTMC σ τ).prob (q, qε, s) (q', qε', s') =
      by classical
         exact if q' = q ∧ q ≠ σ.modef q s ∧ s' = s then
           stutProb σ τ q qε qε' s
         else if q' = σ.modef q s ∧ (q' ≠ q ∨ s' ≠ s) then
           M.contProb σ τ q qε qε' s s'
         else if q' = q ∧ q = σ.modef q s ∧ s' = s then
           stutProb σ τ q qε qε' s + M.contProb σ τ q qε qε' s s'
         else 0 := by
  classical
  rw [stutterInducedDTMC_prob_add]
  generalize σ.modef q s = r
  by_cases hq : q' = q <;> by_cases hm : q' = r <;> by_cases hs : s' = s
  · subst hq hm hs; simp
  · subst hq hm; simp [hs]
  · subst hq hs; simp [hm]
  · subst hq; simp [hm, hs]
  · subst hm hs; simp [hq, Ne.symm hq]
  · subst hm; simp [hq, hs]
  · subst hs; simp [hq, hm]
  · simp [hq, hm, hs]

/-- Projecting `stutterStepDTMC` onto its first three coordinates yields `stutterInducedDTMC`. -/
theorem stutterStepDTMC_map_proj (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M)
    (q : σ.Mode) (qε : τ.Mode) (s : S) (d : StutterDecision) :
    let _ : MeasurableSpace (σ.Mode × τ.Mode × S × StutterDecision) := ⊤
    let _ : MeasurableSpace (σ.Mode × τ.Mode × S) := ⊤
    ((M.stutterStepDTMC σ τ).pathMeasure (q, qε, s, d)).map
        (fun π n => ((π n).1, (π n).2.1, (π n).2.2.1)) =
      (M.stutterInducedDTMC σ τ).pathMeasure (q, qε, s) := by
  let _ : MeasurableSpace (σ.Mode × τ.Mode × S × StutterDecision) := ⊤
  let _ : MeasurableSpace (σ.Mode × τ.Mode × S) := ⊤
  exact DTMC.pathMeasure_map_comp (M.stutterStepDTMC σ τ) (M.stutterInducedDTMC σ τ)
    (fun x => (x.1, x.2.1, x.2.2.1))
    (fun _ => rfl) (q, qε, s, d)

/-- The event of taking infinitely many consecutive stuttering steps (`main.tex:702`):
there exists a time `k` from which every step `t ≥ k` is a stuttering step. -/
def infConsecStutterEvent {Q Qε : Type*} :
    Set (ℕ → Q × Qε × S × StutterDecision) :=
  {π | ∃ k : ℕ, ∀ t ≥ k, (π (t + 1)).2.2.2 = .stutter}

/-- **Fairness of a stutter-scheduler** (`main.tex:702`): `τ` is fair for `σ` on `M` if from
every initial state `(init(s), init^ε(s), s)`, the probability of taking infinitely many
consecutive stuttering steps is `0`. -/
def isFairStutter (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M) : Prop :=
  ∀ s : S,
    (M.stutterStepDTMC σ τ).pathMeasure (σ.init s, τ.init s, s, .proceed)
      (infConsecStutterEvent (S := S)) = 0

/-- The trivial stutter-scheduler is fair for every scheduler `σ`. -/
theorem isFairStutter_trivial (M : MDP S AP Act) (σ : Scheduler M) :
    M.isFairStutter σ (StutterScheduler.trivial.{u} M) := by
  intro s
  let τ := StutterScheduler.trivial.{u} M
  let _ : MeasurableSpace (σ.Mode × τ.Mode × S × StutterDecision) := ⊤
  have hle : (M.stutterStepDTMC σ τ).pathMeasure
      (σ.init s, τ.init s, s, .proceed) (infConsecStutterEvent (S := S)) ≤
      ∑' k : ℕ, (M.stutterStepDTMC σ τ).pathMeasure
        (σ.init s, τ.init s, s, .proceed) {π | (π (k + 1)).2.2.2 = .stutter} := by
    calc _ ≤ (M.stutterStepDTMC σ τ).pathMeasure
            (σ.init s, τ.init s, s, .proceed)
            (⋃ k : ℕ, {π | (π (k + 1)).2.2.2 = .stutter}) := by
          refine measure_mono fun π ⟨k, hk⟩ => Set.mem_iUnion.2 ⟨k, hk k le_rfl⟩
      _ ≤ _ := measure_iUnion_le _
  refine nonpos_iff_eq_zero.1 (hle.trans ?_)
  suffices hzero : ∀ k : ℕ,
      (M.stutterStepDTMC σ τ).pathMeasure
        (σ.init s, τ.init s, s, .proceed) {π | (π (k + 1)).2.2.2 = .stutter} = 0 by
    rw [tsum_eq_zero_iff.2 hzero]
  intro k
  refine DTMC.pathMeasure_eval_succ_eq_zero_of_step_zero (M.stutterStepDTMC σ τ)
    (σ.init s, τ.init s, s, .proceed) (fun y => y.2.2.2 = .stutter) (fun ⟨q, qε, u, d⟩ => ?_) k
  rw [Set.eq_empty_iff_forall_notMem]
  rintro y ⟨hy, hst⟩
  unfold stutterStepDTMC at hy
  rw [PMF.mem_support_bind_iff] at hy
  rcases hy with ⟨α, _, hy⟩
  rw [PMF.mem_support_bind_iff] at hy
  rcases hy with ⟨dec, hdec, hy⟩
  cases dec with
  | stutter =>
    rw [PMF.mem_support_iff, pmfOfReal_apply] at hdec
    simp [τ] at hdec
  | proceed =>
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨s', _, rfl⟩
    exact StutterDecision.noConfusion hst

/-! ### Definition 7: Product Induced DTMC (`main.tex:710-715`) -/

/-- The product DTMC `M^{σ_tup, τ_tup} = M^{σ₁, τ₁} × ... × M^{σₙ, τₙ}`
(Definition 7, `main.tex:710-715`). -/
def inducedProductDTMC (M : MDP S AP Act) {n : ℕ}
    (σs : Fin n → Scheduler M) (τs : Fin n → StutterScheduler M) :
    DTMC (∀ i : Fin n, (σs i).Mode × (τs i).Mode × S) (Σ _ : Fin n, AP) :=
  DTMC.compose fun i => M.stutterInducedDTMC (σs i) (τs i)

/-- The synchronous product DTMC `M^{σ_tup} = M^{σ₁} × ... × M^{σₙ}` (HyperPCTL). -/
def hyperInducedProductDTMC (M : MDP S AP Act) {n : ℕ} (σs : Fin n → Scheduler M) :
    DTMC (∀ i : Fin n, (σs i).Mode × S) (Σ _ : Fin n, AP) :=
  DTMC.compose fun i => M.inducedDTMC (σs i)

/-- Projecting `M^{σ, trivial}` onto `M^σ` (forgetting the dummy stutter mode `PUnit`) is a
measure-preserving isomorphism of DTMCs. -/
theorem stutterInducedDTMC_trivial_map (M : MDP S AP Act) (σ : Scheduler M)
    (q : σ.Mode) (s : S) :
    let _ : MeasurableSpace (σ.Mode × (StutterScheduler.trivial.{u} M).Mode × S) := ⊤
    let _ : MeasurableSpace (σ.Mode × S) := ⊤
    ((M.stutterInducedDTMC σ (StutterScheduler.trivial.{u} M)).pathMeasure
      (q, (StutterScheduler.trivial.{u} M).init s, s)).map (fun π n => ((π n).1, (π n).2.2)) =
      (M.inducedDTMC σ).pathMeasure (q, s) := by
  let τ := StutterScheduler.trivial.{u} M
  let _ : MeasurableSpace (σ.Mode × τ.Mode × S) := ⊤
  let _ : MeasurableSpace (σ.Mode × S) := ⊤
  refine DTMC.pathMeasure_map_comp (M.stutterInducedDTMC σ τ)
    (M.inducedDTMC σ) (fun x => (x.1, x.2.2)) (fun ⟨q₁, qε, s₁⟩ => ?_) (q, τ.init s, s)
  ext ⟨q', s'⟩
  have h1 : (((M.stutterInducedDTMC σ τ).chain (q₁, qε, s₁)).map
      fun x => (x.1, x.2.2)) (q', s') =
      (M.stutterInducedDTMC σ τ).chain (q₁, qε, s₁) (q', τ.init s₁, s') := by
    classical
    rw [PMF.map_apply, tsum_eq_single (q', τ.init s₁, s')]
    · simp
    · intro ⟨a, b, c⟩ habc
      split_ifs with heq
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hb : b = τ.init s₁ := Subsingleton.elim (α := PUnit.{u + 1}) b (τ.init s₁)
        exact (habc (by rw [hb])).elim
      · rfl
  rw [h1]
  have hreal : (M.stutterInducedDTMC σ τ).prob (q₁, qε, s₁) (q', τ.init s₁, s') =
      (M.inducedDTMC σ).prob (q₁, s₁) (q', s') := by
    classical
    rw [stutterInducedDTMC_prob_add, inducedDTMC_prob]
    have hst : stutProb σ τ q₁ qε (τ.init s₁) s₁ = 0 := by
      unfold stutProb
      simp [τ]
    have hct : M.contProb σ τ q₁ qε (τ.init s₁) s₁ s' =
        ∑ α : Act, σ.act q₁ s₁ α * M.trans s₁ α s' := by
      unfold contProb
      have hfilt : ∀ α : Act, τ.modef qε s₁ α = τ.init s₁ :=
        fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _
      simp [τ, hfilt]
    rw [hst, hct]
    split_ifs <;> simp
  rw [← DTMC.ofReal_prob, ← DTMC.ofReal_prob, hreal]

@[simp]
theorem inducedDTMC_label (M : MDP S AP Act) (σ : Scheduler M) (x : σ.Mode × S) :
    (M.inducedDTMC σ).label x = M.label x.2 := by
  unfold inducedDTMC; rfl

@[simp]
theorem stutterInducedDTMC_label (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M)
    (x : σ.Mode × τ.Mode × S) :
    (M.stutterInducedDTMC σ τ).label x = M.label x.2.2 := by
  unfold stutterInducedDTMC; rfl

@[simp]
theorem stutterStepDTMC_label (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M)
    (x : σ.Mode × τ.Mode × S × StutterDecision) :
    (M.stutterStepDTMC σ τ).label x = M.label x.2.2.1 := by
  unfold stutterStepDTMC; rfl

theorem stutterStepDTMC_chain_map_proj (M : MDP S AP Act) (σ : Scheduler M)
    (τ : StutterScheduler M) (x : σ.Mode × τ.Mode × S × StutterDecision) :
    ((M.stutterStepDTMC σ τ).chain x).map (fun y => (y.1, y.2.1, y.2.2.1)) =
      (M.stutterInducedDTMC σ τ).chain (x.1, x.2.1, x.2.2.1) := by
  unfold stutterInducedDTMC stutterStepDTMC; rfl

/-- If two MDPs on the same state/action types have identical transition probabilities, and maps
`fσ : σ₁.Mode → σ₂.Mode`, `fτ : τ₁.Mode → τ₂.Mode` intertwine `modef` and preserve `act`, then
`stutterStepDTMC` transition distributions commute with `(fσ, fτ, id, id)`. -/
theorem stutterStepDTMC_chain_map_of_trans_eq {AP₁ AP₂ : Type*}
    (M₁ : MDP S AP₁ Act) (M₂ : MDP S AP₂ Act) (htrans : M₁.trans = M₂.trans)
    (σ₁ : Scheduler M₁) (σ₂ : Scheduler M₂) (τ₁ : StutterScheduler M₁) (τ₂ : StutterScheduler M₂)
    (fσ : σ₁.Mode → σ₂.Mode) (fτ : τ₁.Mode → τ₂.Mode)
    (hσact : ∀ q s α, σ₁.act q s α = σ₂.act (fσ q) s α)
    (hσmodef : ∀ q s, fσ (σ₁.modef q s) = σ₂.modef (fσ q) s)
    (hτact : ∀ q s α d, τ₁.act q s α d = τ₂.act (fτ q) s α d)
    (hτmodef : ∀ q s α, fτ (τ₁.modef q s α) = τ₂.modef (fτ q) s α)
    (x : σ₁.Mode × τ₁.Mode × S × StutterDecision) :
    ((M₁.stutterStepDTMC σ₁ τ₁).chain x).map (fun y => (fσ y.1, fτ y.2.1, y.2.2)) =
      (M₂.stutterStepDTMC σ₂ τ₂).chain (fσ x.1, fτ x.2.1, x.2.2) := by
  unfold stutterStepDTMC
  simp only [PMF.map_bind]
  ext y
  simp only [PMF.bind_apply, pmfOfReal_apply]
  refine tsum_congr fun α => ?_
  rw [hσact x.1 x.2.2.1 α]
  by_cases hen : α ∈ M₁.enabledActions x.2.2.1
  · have hen₂ : α ∈ M₂.enabledActions x.2.2.1 := by
      rw [mem_enabledActions_iff, ← htrans]
      exact (mem_enabledActions_iff M₁ _ _).1 hen
    have hpmf : M₁.transPMF x.2.2.1 α = M₂.transPMF x.2.2.1 α := by
      ext s'
      rw [M₁.transPMF_apply_of_enabled hen, M₂.transPMF_apply_of_enabled hen₂, htrans]
    congr 1
    refine tsum_congr fun d => ?_
    rw [hτact x.2.1 x.2.2.1 α d]
    cases d
    · simp only [PMF.map_apply]
      congr 1
      rw [tsum_eq_single (x.1, τ₁.modef x.2.1 x.2.2.1 α, x.2.2.1, StutterDecision.stutter)]
      · simp only [PMF.pure_apply, ↓reduceIte]
        rw [hτmodef]
      · intro w hw
        split_ifs
        · simp [PMF.pure_apply, hw]
        · rfl
    · simp only [PMF.map_comp, hpmf]
      congr 1
      have hfn : ((fun y : σ₁.Mode × τ₁.Mode × S × StutterDecision => (fσ y.1, fτ y.2.1, y.2.2)) ∘
          fun s' : S => (σ₁.modef x.1 x.2.2.1, τ₁.modef x.2.1 x.2.2.1 α, s',
            StutterDecision.proceed)) =
          fun s' : S => (σ₂.modef (fσ x.1) x.2.2.1, τ₂.modef (fτ x.2.1) x.2.2.1 α, s',
            StutterDecision.proceed) := by
        funext s'
        simp [hσmodef, hτmodef]
      rw [hfn]
  · have hen₂ : α ∉ M₂.enabledActions x.2.2.1 := by
      rw [mem_enabledActions_iff, ← htrans]
      exact hen
    simp [σ₂.act_eq_zero_of_not_enabled (fσ x.1) x.2.2.1 α hen₂]

/-- State-equivalence version of `stutterStepDTMC_chain_map_of_trans_eq`: transports
`stutterStepDTMC` transition distributions across a bijection `e : S₁ ≃ S₂` preserving
transition probabilities. -/
theorem stutterStepDTMC_chain_map_of_equiv {S₁ S₂ AP₁ AP₂ : Type*}
    [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂]
    (M₁ : MDP S₁ AP₁ Act) (M₂ : MDP S₂ AP₂ Act) (e : S₁ ≃ S₂)
    (htrans : ∀ s α s', M₁.trans s α s' = M₂.trans (e s) α (e s'))
    (σ₁ : Scheduler M₁) (σ₂ : Scheduler M₂) (τ₁ : StutterScheduler M₁) (τ₂ : StutterScheduler M₂)
    (fσ : σ₁.Mode → σ₂.Mode) (fτ : τ₁.Mode → τ₂.Mode)
    (hσact : ∀ q s α, σ₁.act q s α = σ₂.act (fσ q) (e s) α)
    (hσmodef : ∀ q s, fσ (σ₁.modef q s) = σ₂.modef (fσ q) (e s))
    (hτact : ∀ q s α d, τ₁.act q s α d = τ₂.act (fτ q) (e s) α d)
    (hτmodef : ∀ q s α, fτ (τ₁.modef q s α) = τ₂.modef (fτ q) (e s) α)
    (x : σ₁.Mode × τ₁.Mode × S₁ × StutterDecision) :
    ((M₁.stutterStepDTMC σ₁ τ₁).chain x).map (fun y => (fσ y.1, fτ y.2.1, e y.2.2.1, y.2.2.2)) =
      (M₂.stutterStepDTMC σ₂ τ₂).chain (fσ x.1, fτ x.2.1, e x.2.2.1, x.2.2.2) := by
  unfold stutterStepDTMC
  simp only [PMF.map_bind]
  ext y
  simp only [PMF.bind_apply, pmfOfReal_apply]
  refine tsum_congr fun α => ?_
  rw [hσact x.1 x.2.2.1 α]
  have hen_iff : α ∈ M₁.enabledActions x.2.2.1 ↔ α ∈ M₂.enabledActions (e x.2.2.1) := by
    rw [mem_enabledActions_iff, mem_enabledActions_iff, ← Equiv.sum_comp e]
    simp_rw [htrans]
  by_cases hen : α ∈ M₁.enabledActions x.2.2.1
  · have hen₂ : α ∈ M₂.enabledActions (e x.2.2.1) := hen_iff.1 hen
    have hpmf : (M₁.transPMF x.2.2.1 α).map e = M₂.transPMF (e x.2.2.1) α := by
      ext t
      rw [PMF.map_apply, tsum_eq_single (e.symm t)]
      · simp [M₁.transPMF_apply_of_enabled hen, M₂.transPMF_apply_of_enabled hen₂, htrans]
      · intro s' hs'
        split_ifs with heq
        · exact (hs' (e.symm_apply_eq.2 heq).symm).elim
        · rfl
    congr 1
    refine tsum_congr fun d => ?_
    rw [hτact x.2.1 x.2.2.1 α d]
    cases d
    · simp only [PMF.map_apply]
      congr 1
      rw [tsum_eq_single (x.1, τ₁.modef x.2.1 x.2.2.1 α, x.2.2.1, StutterDecision.stutter)]
      · simp only [PMF.pure_apply, ↓reduceIte]
        rw [hτmodef]
      · intro w hw
        split_ifs
        · simp [PMF.pure_apply, hw]
        · rfl
    · simp only [PMF.map_comp]
      have hfn : ((fun y : σ₁.Mode × τ₁.Mode × S₁ × StutterDecision =>
            (fσ y.1, fτ y.2.1, e y.2.2.1, y.2.2.2)) ∘
          fun s' : S₁ => (σ₁.modef x.1 x.2.2.1, τ₁.modef x.2.1 x.2.2.1 α, s',
            StutterDecision.proceed)) =
          (fun t : S₂ => (σ₂.modef (fσ x.1) (e x.2.2.1), τ₂.modef (fτ x.2.1) (e x.2.2.1) α, t,
            StutterDecision.proceed)) ∘ e := by
        funext s'
        simp [hσmodef, hτmodef]
      rw [hfn, ← PMF.map_comp, hpmf]
  · have hen₂ : α ∉ M₂.enabledActions (e x.2.2.1) := fun h => hen (hen_iff.2 h)
    simp [σ₂.act_eq_zero_of_not_enabled (fσ x.1) (e x.2.2.1) α hen₂]

theorem stutProb_nonneg {M : MDP S AP Act} (σ : Scheduler M) (τ : StutterScheduler M)
    (q : σ.Mode) (qε qε' : τ.Mode) (s : S) :
    0 ≤ stutProb σ τ q qε qε' s := by
  classical
  unfold stutProb
  exact Finset.sum_nonneg fun α _ => mul_nonneg (σ.act_nonneg q s α) (τ.act_nonneg qε s α .stutter)

theorem contProb_nonneg (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M)
    (q : σ.Mode) (qε qε' : τ.Mode) (s s' : S) :
    0 ≤ M.contProb σ τ q qε qε' s s' := by
  classical
  unfold contProb
  exact Finset.sum_nonneg fun α _ =>
    mul_nonneg (mul_nonneg (σ.act_nonneg q s α) (τ.act_nonneg qε s α .proceed))
      (M.trans_nonneg s α s')

theorem stutProb_pos_of_act_pos {M : MDP S AP Act} (σ : Scheduler M) (τ : StutterScheduler M)
    (q : σ.Mode) (qε : τ.Mode) (s : S) (α : Act)
    (hσ : 0 < σ.act q s α) (hτ : 0 < τ.act qε s α .stutter) :
    0 < stutProb σ τ q qε (τ.modef qε s α) s := by
  classical
  unfold stutProb
  have hmem : α ∈ Finset.univ.filter (fun β => τ.modef qε s β = τ.modef qε s α) := by simp
  have hle : σ.act q s α * τ.act qε s α .stutter ≤
      ∑ β ∈ Finset.univ.filter (fun β => τ.modef qε s β = τ.modef qε s α),
        σ.act q s β * τ.act qε s β .stutter :=
    Finset.single_le_sum (fun β _ => mul_nonneg (σ.act_nonneg q s β) (τ.act_nonneg qε s β .stutter))
      hmem
  exact lt_of_lt_of_le (mul_pos hσ hτ) hle

theorem stutterStepDTMC_step_spec (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M)
    (x y : σ.Mode × τ.Mode × S × StutterDecision)
    (hpos : 0 < (M.stutterStepDTMC σ τ).prob x y) :
    (y.2.2.2 = .stutter → ∃ α : Act, 0 < σ.act x.1 x.2.2.1 α ∧
      0 < τ.act x.2.1 x.2.2.1 α .stutter ∧ y.1 = x.1 ∧
      y.2.1 = τ.modef x.2.1 x.2.2.1 α ∧ y.2.2.1 = x.2.2.1) ∧
    (y.2.2.2 = .proceed → ∃ α : Act, 0 < σ.act x.1 x.2.2.1 α ∧
      0 < τ.act x.2.1 x.2.2.1 α .proceed ∧ 0 < M.trans x.2.2.1 α y.2.2.1 ∧
      y.1 = σ.modef x.1 x.2.2.1 ∧ y.2.1 = τ.modef x.2.1 x.2.2.1 α) := by
  have hsupp : y ∈ ((M.stutterStepDTMC σ τ).chain x).support := by
    rw [PMF.mem_support_iff]
    rw [DTMC.prob_eq_toReal] at hpos
    intro hz
    simp [hz] at hpos
  unfold stutterStepDTMC at hsupp
  rw [PMF.mem_support_bind_iff] at hsupp
  rcases hsupp with ⟨α, hα, hsupp⟩
  rw [PMF.mem_support_iff, pmfOfReal_apply] at hα
  have hαpos : 0 < σ.act x.1 x.2.2.1 α := by
    by_contra hle
    push Not at hle
    exact hα (ENNReal.ofReal_eq_zero.2 hle)
  have hen : α ∈ M.enabledActions x.2.2.1 := by
    by_contra hnot
    exact absurd (σ.act_eq_zero_of_not_enabled x.1 x.2.2.1 α hnot) (ne_of_gt hαpos)
  rw [PMF.mem_support_bind_iff] at hsupp
  rcases hsupp with ⟨d, hd, hsupp⟩
  rw [PMF.mem_support_iff, pmfOfReal_apply] at hd
  have hdpos : 0 < τ.act x.2.1 x.2.2.1 α d := by
    by_contra hle
    push Not at hle
    exact hd (ENNReal.ofReal_eq_zero.2 hle)
  cases d with
  | stutter =>
    rw [PMF.mem_support_pure_iff] at hsupp
    subst hsupp
    exact ⟨fun _ => ⟨α, hαpos, hdpos, rfl, rfl, rfl⟩, fun h => StutterDecision.noConfusion h⟩
  | proceed =>
    rw [PMF.mem_support_map_iff] at hsupp
    rcases hsupp with ⟨s', hs', rfl⟩
    rw [PMF.mem_support_iff, M.transPMF_apply_of_enabled hen s'] at hs'
    have hs'pos : 0 < M.trans x.2.2.1 α s' := by
      by_contra hle
      push Not at hle
      exact hs' (ENNReal.ofReal_eq_zero.2 hle)
    exact ⟨fun h => StutterDecision.noConfusion h, fun _ => ⟨α, hαpos, hdpos, hs'pos, rfl, rfl⟩⟩

/-- If at `(q, qε, s)`, every action chosen with positive probability by `σ` has zero stutter
probability under `τ`, then the one-step transition of `M^{σ, τ}` projected onto `σ.Mode × S`
matches `M^σ`. -/
theorem stutterInducedDTMC_chain_map_of_no_stutter (M : MDP S AP Act) (σ : Scheduler M)
    (τ : StutterScheduler M) (q : σ.Mode) (qε : τ.Mode) (s : S)
    (hnostut : ∀ α : Act, 0 < σ.act q s α → τ.act qε s α .stutter = 0) :
    ((M.stutterInducedDTMC σ τ).chain (q, qε, s)).map (fun y => (y.1, y.2.2)) =
      (M.inducedDTMC σ).chain (q, s) := by
  unfold stutterInducedDTMC stutterStepDTMC inducedDTMC
  simp only [PMF.map_comp, PMF.map_bind]
  ext ⟨q', s'⟩
  simp only [PMF.bind_apply, pmfOfReal_apply]
  refine tsum_congr fun α => ?_
  by_cases hσ : σ.act q s α = 0
  · simp [hσ]
  · have hσpos : 0 < σ.act q s α := lt_of_le_of_ne (σ.act_nonneg q s α) (Ne.symm hσ)
    have hst : τ.act qε s α .stutter = 0 := hnostut α hσpos
    have hpr : τ.act qε s α .proceed = 1 := by
      linarith [τ.act_stutter_add_proceed qε s α]
    congr 1
    rw [tsum_fintype, sum_stutterDecision]
    simp only [hst, ENNReal.ofReal_zero, zero_mul, zero_add, hpr,
      ENNReal.ofReal_one, one_mul, PMF.map_comp]
    rfl

theorem isFairStutter_iff (M : MDP S AP Act) (σ : Scheduler M) (τ : StutterScheduler M) :
    M.isFairStutter σ τ ↔
      ∀ s : S,
        (M.stutterStepDTMC σ τ).pathMeasure (σ.init s, τ.init s, s, .proceed)
          {π | ∃ k : ℕ, ∀ t ≥ k, (π (t + 1)).2.2.2 = .stutter} = 0 := by
  unfold isFairStutter infConsecStutterEvent; rfl

@[simp]
theorem inducedProductDTMC_prob (M : MDP S AP Act) {n : ℕ}
    (σs : Fin n → Scheduler M) (τs : Fin n → StutterScheduler M)
    (x y : ∀ i : Fin n, (σs i).Mode × (τs i).Mode × S) :
    (M.inducedProductDTMC σs τs).prob x y =
      ∏ i : Fin n, (M.stutterInducedDTMC (σs i) (τs i)).prob (x i) (y i) := by
  unfold inducedProductDTMC
  exact DTMC.compose_prob _ x y

@[simp]
theorem inducedProductDTMC_label_iff (M : MDP S AP Act) {n : ℕ}
    (σs : Fin n → Scheduler M) (τs : Fin n → StutterScheduler M)
    (x : ∀ i : Fin n, (σs i).Mode × (τs i).Mode × S) (i : Fin n) (a : AP) :
    (⟨i, a⟩ : Σ _ : Fin n, AP) ∈ (M.inducedProductDTMC σs τs).label x ↔ a ∈ M.label (x i).2.2 := by
  unfold inducedProductDTMC
  rw [DTMC.compose_label_iff, stutterInducedDTMC_label]

theorem inducedProductDTMC_chain_step (M : MDP S AP Act) {n : ℕ}
    (σs : Fin n → Scheduler M) (τs : Fin n → StutterScheduler M)
    (x : ∀ i : Fin n, (σs i).Mode × (τs i).Mode × S) :
    (M.inducedProductDTMC σs τs).chain x =
      pmfPi (fun i => (M.stutterInducedDTMC (σs i) (τs i)).chain (x i)) := by
  unfold inducedProductDTMC
  exact DTMC.compose_chain_step _ x

@[simp]
theorem hyperInducedProductDTMC_prob (M : MDP S AP Act) {n : ℕ}
    (σs : Fin n → Scheduler M) (x y : ∀ i : Fin n, (σs i).Mode × S) :
    (M.hyperInducedProductDTMC σs).prob x y =
      ∏ i : Fin n, (M.inducedDTMC (σs i)).prob (x i) (y i) := by
  unfold hyperInducedProductDTMC
  exact DTMC.compose_prob _ x y

@[simp]
theorem hyperInducedProductDTMC_label_iff (M : MDP S AP Act) {n : ℕ}
    (σs : Fin n → Scheduler M) (x : ∀ i : Fin n, (σs i).Mode × S) (i : Fin n) (a : AP) :
    (⟨i, a⟩ : Σ _ : Fin n, AP) ∈ (M.hyperInducedProductDTMC σs).label x ↔ a ∈ M.label (x i).2 := by
  unfold hyperInducedProductDTMC
  rw [DTMC.compose_label_iff, inducedDTMC_label]

theorem hyperInducedProductDTMC_chain_step (M : MDP S AP Act) {n : ℕ}
    (σs : Fin n → Scheduler M) (x : ∀ i : Fin n, (σs i).Mode × S) :
    (M.hyperInducedProductDTMC σs).chain x =
      pmfPi (fun i => (M.inducedDTMC (σs i)).chain (x i)) := by
  unfold hyperInducedProductDTMC
  exact DTMC.compose_chain_step _ x

end MDP

/-! ### Definition 8: `m`-Bounded Counting Stutter-Schedulers (`def:continhstutterscheduler`) -/

/-- An `m`-bounded counting stutter-scheduler for an MDP `M` and `m > 0`
(Definition 8, `def:continhstutterscheduler`, `main.tex:720-724`), determined by its stuttering
durations `dur s α ∈ [m] = Fin m`. -/
@[ext]
structure CountingStutterScheduler {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (m : ℕ) (hm : 0 < m) where
  /-- Stuttering duration `j_{s, α} ∈ [m]` for each state `s` and action `α`. -/
  dur : S → Act → Fin m

namespace CountingStutterScheduler

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]
variable {M : MDP S AP Act} {m : ℕ} {hm : 0 < m}

/-- Convert an `m`-bounded counting stutter-scheduler into a `StutterScheduler M` with mode set
`Fin m`, starting mode `0`, and exact transition and action rules of Definition 8
(`main.tex:722-724`). -/
@[expose]
def toStutterScheduler (c : CountingStutterScheduler M m hm) : StutterScheduler.{0} M where
  Mode := Fin m
  mode_nonempty := ⟨⟨0, hm⟩⟩
  modef j s α := if h : j.1 < (c.dur s α).1 then ⟨j.1 + 1, lt_of_le_of_lt h (c.dur s α).2⟩ else
    ⟨0, hm⟩
  init _ := ⟨0, hm⟩
  act j s α d :=
    if j.1 < (c.dur s α).1 then
      match d with | .stutter => 1 | .proceed => 0
    else
      match d with | .stutter => 0 | .proceed => 1
  act_nonneg j s α d := by
    split_ifs <;> cases d <;> norm_num
  act_stutter_add_proceed j s α := by
    split_ifs <;> norm_num

@[simp]
theorem toStutterScheduler_init (c : CountingStutterScheduler M m hm) (s : S) :
    c.toStutterScheduler.init s = ⟨0, hm⟩ := rfl

@[simp]
theorem toStutterScheduler_modef (c : CountingStutterScheduler M m hm) (j : Fin m) (s : S)
    (α : Act) :
    c.toStutterScheduler.modef j s α =
      if h : j.1 < (c.dur s α).1 then ⟨j.1 + 1, lt_of_le_of_lt h (c.dur s α).2⟩ else ⟨0, hm⟩ :=
  rfl

@[simp]
theorem toStutterScheduler_act_stutter (c : CountingStutterScheduler M m hm) (j : Fin m) (s : S)
    (α : Act) :
    c.toStutterScheduler.act j s α .stutter = if j.1 < (c.dur s α).1 then 1 else 0 := by
  change (if j.1 < (c.dur s α).1 then (1 : ℝ) else 0) = _
  rfl

@[simp]
theorem toStutterScheduler_act_proceed (c : CountingStutterScheduler M m hm) (j : Fin m) (s : S)
    (α : Act) :
    c.toStutterScheduler.act j s α .proceed = if j.1 < (c.dur s α).1 then 0 else 1 := by
  change (if j.1 < (c.dur s α).1 then (0 : ℝ) else 1) = _
  rfl

/-- Predicate characterizing when a `StutterScheduler M` (on mode set `Fin m`) satisfies the
exact `m`-bounded counting axioms of Definition 8 (`main.tex:720-724`). -/
def IsCounting (τ : StutterScheduler.{0} M) (m : ℕ) (hm : 0 < m) : Prop :=
  ∃ e : τ.Mode ≃ Fin m,
    (∀ s, e (τ.init s) = ⟨0, hm⟩) ∧
    ∀ s, ∀ α ∈ M.enabledActions s, ∃ j_sa : Fin m, ∀ q : τ.Mode,
      if (e q).1 < j_sa.1 then
        (e (τ.modef q s α)).1 = (e q).1 + 1 ∧ τ.act q s α .stutter = 1
      else
        e (τ.modef q s α) = ⟨0, hm⟩ ∧ τ.act q s α .proceed = 1

theorem toStutterScheduler_isCounting (c : CountingStutterScheduler M m hm) :
    IsCounting c.toStutterScheduler m hm := by
  refine ⟨Equiv.refl (Fin m), fun _ => rfl, fun s α _ => ⟨c.dur s α, fun q => ?_⟩⟩
  change if q.1 < (c.dur s α).1 then
      (if h : q.1 < (c.dur s α).1 then (⟨q.1 + 1, lt_of_le_of_lt h (c.dur s α).2⟩ : Fin m)
        else ⟨0, hm⟩).1 = q.1 + 1 ∧
      (if q.1 < (c.dur s α).1 then (1 : ℝ) else 0) = 1
    else
      (if h : q.1 < (c.dur s α).1 then (⟨q.1 + 1, lt_of_le_of_lt h (c.dur s α).2⟩ : Fin m)
        else ⟨0, hm⟩) = ⟨0, hm⟩ ∧
      (if q.1 < (c.dur s α).1 then (0 : ℝ) else 1) = 1
  by_cases h : q.1 < (c.dur s α).1 <;> simp [h]

theorem toStutterScheduler_isFiniteMemory (c : CountingStutterScheduler M m hm) :
    c.toStutterScheduler.IsFiniteMemory :=
  inferInstanceAs (Finite (Fin m))

theorem toStutterScheduler_isDeterministic (c : CountingStutterScheduler M m hm) :
    c.toStutterScheduler.IsDeterministic := by
  intro q s α d
  dsimp [toStutterScheduler]
  split_ifs <;> cases d <;> simp

/-- Every `m`-bounded counting stutter-scheduler is fair for every scheduler `σ`:
stuttering strictly increases the mode counter `j ∈ Fin m`, so at most `m - 1` consecutive
stuttering steps can ever occur along any positive-probability path. -/
theorem toStutterScheduler_isFair (c : CountingStutterScheduler M m hm) (σ : Scheduler M) :
    M.isFairStutter σ c.toStutterScheduler := by
  intro s
  let τ := c.toStutterScheduler
  let D := M.stutterStepDTMC σ τ
  let _ : MeasurableSpace (σ.Mode × τ.Mode × S × StutterDecision) := ⊤
  have _ : IsProbabilityMeasure (D.pathMeasure (σ.init s, τ.init s, s, .proceed)) :=
    DTMC.isProbabilityMeasure_pathMeasure D _
  have hinc : ∀ x y : σ.Mode × τ.Mode × S × StutterDecision,
      0 < D.prob x y → y.2.2.2 = .stutter → (y.2.1 : Fin m).1 = (x.2.1 : Fin m).1 + 1 := by
    intro ⟨q, j, u, dec⟩ ⟨q', j', u', dec'⟩ hpos hst
    rw [DTMC.prob_pos_iff] at hpos
    have hmem : (q', j', u', dec') ∈ (D.chain (q, j, u, dec)).support :=
      (PMF.mem_support_iff _ _).2 hpos
    unfold D MDP.stutterStepDTMC at hmem
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨α, _, hmem⟩
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨d, hd, hmem⟩
    cases d with
    | stutter =>
      rw [PMF.mem_support_pure_iff] at hmem
      rcases Prod.mk.inj hmem with ⟨_, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hj', _⟩
      rw [PMF.mem_support_iff, pmfOfReal_apply] at hd
      have hlt : (j : Fin m).1 < (c.dur u α).1 := by
        by_contra hge
        have hz : τ.act j u α .stutter = 0 := by
          change (if (j : Fin m).1 < (c.dur u α).1 then (1 : ℝ) else 0) = 0
          simp [hge]
        exact hd (by simp [hz])
      have hmode : (τ.modef j u α : Fin m).1 = (j : Fin m).1 + 1 := by
        change (if h : (j : Fin m).1 < (c.dur u α).1 then
          (⟨(j : Fin m).1 + 1, lt_of_le_of_lt h (c.dur u α).2⟩ : Fin m) else ⟨0, hm⟩).1 = _
        simp [hlt]
      dsimp only at hj' ⊢
      rw [hj']
      exact hmode
    | proceed =>
      rw [PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨s', _, heq⟩
      have hdec : StutterDecision.proceed = dec' :=
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
      rw [← hdec] at hst
      exact StutterDecision.noConfusion hst
  have hdisj : Disjoint (MDP.infConsecStutterEvent (S := S))
      (D.Paths (σ.init s, τ.init s, s, .proceed)) := by
    rw [Set.disjoint_left]
    intro π ⟨k, hk⟩ hpath
    rw [DTMC.mem_paths_iff] at hpath
    rcases hpath with ⟨_, hsteps⟩
    have hcount : ∀ r : ℕ, ((π (k + r)).2.1 : Fin m).1 = ((π k).2.1 : Fin m).1 + r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep := hinc (π (k + r)) (π (k + r + 1)) (hsteps (k + r))
          (hk (k + r) (Nat.le_add_right k r))
        rw [← Nat.add_assoc]
        omega
    have hlt := ((π (k + m)).2.1 : Fin m).2
    rw [hcount m] at hlt
    omega
  have hsub : MDP.infConsecStutterEvent (S := S) ⊆
      (D.Paths (σ.init s, τ.init s, s, .proceed))ᶜ :=
    hdisj.subset_compl_right
  have hmeasP := DTMC.measurableSet_paths D (σ.init s, τ.init s, s, .proceed)
  have hcz : D.pathMeasure (σ.init s, τ.init s, s, .proceed)
      (D.Paths (σ.init s, τ.init s, s, .proceed))ᶜ = 0 := by
    rw [measure_compl hmeasP (measure_ne_top _ _), measure_univ,
      DTMC.pathMeasure_paths_eq_one, tsub_self]
  exact measure_mono_null hsub hcz

end CountingStutterScheduler

end Papers.arxiv_2307_05282

end

end
