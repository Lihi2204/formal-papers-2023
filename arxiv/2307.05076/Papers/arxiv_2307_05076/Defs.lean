module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Concurrent Games, LTL Goals, and Taxation Schemes

Core definitions and foundational lemmas for David Hyland, Julian Gutierrez, and Michael
Wooldridge, *Incentive Engineering for Concurrent Games* (`arXiv:2307.05076`, TARK 2023).

## Main definitions

* `Papers.arxiv_2307_05076.LTL`: syntax and semantics of Linear Temporal Logic over a vocabulary
  of Boolean variables, together with derived connectives and temporal operators `eventually` (`F`)
  and `always` (`G`).
* `Papers.arxiv_2307_05076.ArenaStructure`, `Papers.arxiv_2307_05076.ConcurrentArena`,
  `Papers.arxiv_2307_05076.ConcurrentGame`: concurrent game arenas with non-negative real action
  costs and LTL agent goals, plus the cost-free game `ConcurrentGame.costFree` (`𝒢⁰`).
* `Papers.arxiv_2307_05076.Strategy`, `Papers.arxiv_2307_05076.StrategyProfile`,
  `Papers.arxiv_2307_05076.Run`: finite-state strategies with output, strategy profiles, and
  uniquely induced infinite runs.
* `Papers.arxiv_2307_05076.StaticTax`, `Papers.arxiv_2307_05076.DynamicTax`: static and
  finite-state dynamic taxation schemes, taxed limit-average costs, utilities, lexicographic
  preferences, and Nash equilibria `NashEq`, `NashEqGoal`.
* `Papers.arxiv_2307_05076.ENI`, `Papers.arxiv_2307_05076.StaticENI`,
  `Papers.arxiv_2307_05076.ANI`, `Papers.arxiv_2307_05076.StaticANI`: E-Nash and A-Nash
  implementation sets (both general dynamic and static-restricted).
* `Papers.arxiv_2307_05076.InitialDeviation`, `Papers.arxiv_2307_05076.DeviationGraph`,
  `Papers.arxiv_2307_05076.DeviationPath`, `Papers.arxiv_2307_05076.ObservedDeviationPath`,
  `Papers.arxiv_2307_05076.Eliminates`, `Papers.arxiv_2307_05076.Eliminable`: deviation graph
  and eliminability definitions from Section 4.

## Main results

* `Papers.arxiv_2307_05076.cesaroLiminf_bounds`: limit-average cost bounds `[m, M]`.
* `Papers.arxiv_2307_05076.cesaroLiminf_add_eventually_eq`: prefix independence and constant
  additive shift for limit-average costs.
* `Papers.arxiv_2307_05076.cesaroLiminf_shift`: finite prefix shift invariance of limit-average
  costs.
* `Papers.arxiv_2307_05076.ConcurrentGame.nashEq_subset_costFree`: `NE(𝒢^T) ⊆ NE(𝒢⁰)` for every
  dynamic taxation scheme `T`.
* `Papers.arxiv_2307_05076.ConcurrentGame.nashEq_flatStaticTax`: flattening costs with a static
  taxation scheme recovers `NE(𝒢⁰)`.
* `Papers.arxiv_2307_05076.ConcurrentGame.eni_nonempty_iff_costFree`: E-Nash implementability
  (dynamic or static) is equivalent to `NE_Υ(𝒢⁰) ≠ ∅`.
-/

public section

namespace Papers.arxiv_2307_05076

open Filter

/-! ### Linear Temporal Logic (LTL) -/

/-- Linear Temporal Logic formulae over a vocabulary `Φ` of atomic propositions
(`main.tex:249-257`). -/
inductive LTL (Φ : Type*) : Type _
  | top : LTL Φ
  | var : Φ → LTL Φ
  | neg : LTL Φ → LTL Φ
  | or : LTL Φ → LTL Φ → LTL Φ
  | next : LTL Φ → LTL Φ
  | unt : LTL Φ → LTL Φ → LTL Φ
  deriving DecidableEq

namespace LTL

variable {Φ : Type*}

/-- Derived falsum `⊥ := ¬⊤`. -/
@[expose] def bot : LTL Φ := .neg .top

/-- Derived conjunction `φ ∧ ψ := ¬(¬φ ∨ ¬ψ)`. -/
@[expose] def and (φ ψ : LTL Φ) : LTL Φ := .neg (.or (.neg φ) (.neg ψ))

/-- Derived implication `φ → ψ := ¬φ ∨ ψ`. -/
@[expose] def imp (φ ψ : LTL Φ) : LTL Φ := .or (.neg φ) ψ

/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def iff (φ ψ : LTL Φ) : LTL Φ := .and (.imp φ ψ) (.imp ψ φ)

/-- Derived eventually operator `F φ := ⊤ U φ` (`main.tex:298`). -/
@[expose] def eventually (φ : LTL Φ) : LTL Φ := .unt .top φ

/-- Derived always operator `G φ := ¬ F ¬ φ` (`main.tex:298`). -/
@[expose] def always (φ : LTL Φ) : LTL Φ := .neg (.eventually (.neg φ))

theorem and_eq (φ ψ : LTL Φ) : LTL.and φ ψ = .neg (.or (.neg φ) (.neg ψ)) := rfl
theorem imp_eq (φ ψ : LTL Φ) : LTL.imp φ ψ = .or (.neg φ) ψ := rfl
theorem iff_eq (φ ψ : LTL Φ) : LTL.iff φ ψ = LTL.and (LTL.imp φ ψ) (LTL.imp ψ φ) := rfl
theorem eventually_eq (φ : LTL Φ) : LTL.eventually φ = .unt .top φ := rfl
theorem always_eq (φ : LTL Φ) : LTL.always φ = .neg (LTL.eventually (.neg φ)) := rfl

/-- Iterated next operator `X^k φ`. -/
def nextPow : ℕ → LTL Φ → LTL Φ
  | 0, φ => φ
  | k + 1, φ => .next (nextPow k φ)

@[simp] theorem nextPow_zero (φ : LTL Φ) : nextPow 0 φ = φ := by rfl
@[simp] theorem nextPow_succ (k : ℕ) (φ : LTL Φ) :
    nextPow (k + 1) φ = .next (nextPow k φ) := by rfl

/-- Finite conjunction of a list of LTL formulae. -/
def bigAnd : List (LTL Φ) → LTL Φ
  | [] => .top
  | φ :: rest => .and φ (bigAnd rest)

@[simp] theorem bigAnd_nil : bigAnd ([] : List (LTL Φ)) = .top := by rfl
@[simp] theorem bigAnd_cons (φ : LTL Φ) (rest : List (LTL Φ)) :
    bigAnd (φ :: rest) = .and φ (bigAnd rest) := by rfl

/-- Finite disjunction of a list of LTL formulae. -/
def bigOr : List (LTL Φ) → LTL Φ
  | [] => .bot
  | φ :: rest => .or φ (bigOr rest)

/-- Satisfaction `(w, t) ⊨ φ` of an LTL formula on an infinite valuation trace `w : ℕ → Set Φ`
at time index `t : ℕ` (`main.tex:275-291`). -/
def Sat (w : ℕ → Set Φ) : ℕ → LTL Φ → Prop
  | _, .top => True
  | t, .var p => p ∈ w t
  | t, .neg φ => ¬ Sat w t φ
  | t, .or φ ψ => Sat w t φ ∨ Sat w t ψ
  | t, .next φ => Sat w (t + 1) φ
  | t, .unt φ ψ => ∃ t' ≥ t, Sat w t' ψ ∧ ∀ t'', t ≤ t'' → t'' < t' → Sat w t'' φ

@[simp] theorem sat_top (w : ℕ → Set Φ) (t : ℕ) : Sat w t .top ↔ True := by rfl
@[simp] theorem sat_var (w : ℕ → Set Φ) (t : ℕ) (p : Φ) : Sat w t (.var p) ↔ p ∈ w t := by rfl
@[simp] theorem sat_neg (w : ℕ → Set Φ) (t : ℕ) (φ : LTL Φ) :
    Sat w t (.neg φ) ↔ ¬ Sat w t φ := by rfl
@[simp] theorem sat_or (w : ℕ → Set Φ) (t : ℕ) (φ ψ : LTL Φ) :
    Sat w t (.or φ ψ) ↔ Sat w t φ ∨ Sat w t ψ := by rfl
@[simp] theorem sat_next (w : ℕ → Set Φ) (t : ℕ) (φ : LTL Φ) :
    Sat w t (.next φ) ↔ Sat w (t + 1) φ := by rfl
theorem sat_unt_iff (w : ℕ → Set Φ) (t : ℕ) (φ ψ : LTL Φ) :
    Sat w t (.unt φ ψ) ↔
      ∃ t' ≥ t, Sat w t' ψ ∧ ∀ t'', t ≤ t'' → t'' < t' → Sat w t'' φ := by rfl

/-- Trace satisfaction `w ⊨ φ` at time `0` (`main.tex:294`). -/
def Holds (w : ℕ → Set Φ) (φ : LTL Φ) : Prop :=
  Sat w 0 φ

@[simp]
theorem sat_bot (w : ℕ → Set Φ) (t : ℕ) : Sat w t .bot ↔ False := by
  simp [bot]

@[simp]
theorem sat_and (w : ℕ → Set Φ) (t : ℕ) (φ ψ : LTL Φ) :
    Sat w t (.and φ ψ) ↔ Sat w t φ ∧ Sat w t ψ := by
  simp [and]

@[simp]
theorem sat_imp (w : ℕ → Set Φ) (t : ℕ) (φ ψ : LTL Φ) :
    Sat w t (.imp φ ψ) ↔ (Sat w t φ → Sat w t ψ) := by
  simp [imp, imp_iff_not_or]

@[simp]
theorem sat_iff (w : ℕ → Set Φ) (t : ℕ) (φ ψ : LTL Φ) :
    Sat w t (.iff φ ψ) ↔ (Sat w t φ ↔ Sat w t ψ) := by
  simp [LTL.iff, iff_iff_implies_and_implies]

theorem sat_eventually_iff (w : ℕ → Set Φ) (t : ℕ) (φ : LTL Φ) :
    Sat w t (.eventually φ) ↔ ∃ t' ≥ t, Sat w t' φ := by
  simp [eventually, sat_unt_iff]

theorem sat_always_iff (w : ℕ → Set Φ) (t : ℕ) (φ : LTL Φ) :
    Sat w t (.always φ) ↔ ∀ t' ≥ t, Sat w t' φ := by
  simp [always, eventually, sat_unt_iff]

theorem sat_nextPow_iff (w : ℕ → Set Φ) (k t : ℕ) (φ : LTL Φ) :
    Sat w t (nextPow k φ) ↔ Sat w (t + k) φ := by
  induction k generalizing t with
  | zero => simp [nextPow]
  | succ k ih =>
    simp only [nextPow, sat_next, ih]
    rw [show t + 1 + k = t + (k + 1) by omega]

theorem sat_bigAnd_iff (w : ℕ → Set Φ) (t : ℕ) (fs : List (LTL Φ)) :
    Sat w t (bigAnd fs) ↔ ∀ φ ∈ fs, Sat w t φ := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ rest ih => simp [bigAnd, ih]

theorem sat_bigOr_iff (w : ℕ → Set Φ) (t : ℕ) (fs : List (LTL Φ)) :
    Sat w t (bigOr fs) ↔ ∃ φ ∈ fs, Sat w t φ := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ rest ih => simp [bigOr, ih]

theorem sat_shift (w : ℕ → Set Φ) (d t : ℕ) (φ : LTL Φ) :
    Sat (fun k => w (k + d)) t φ ↔ Sat w (t + d) φ := by
  induction φ generalizing t with
  | top => simp
  | var p => simp
  | neg φ ih => simp [ih]
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | next φ ih =>
    simp only [sat_next, ih]
    rw [show t + 1 + d = t + d + 1 by omega]
  | unt φ ψ ih₁ ih₂ =>
    simp only [sat_unt_iff]
    constructor
    · rintro ⟨t', ht', hψ, hφ⟩
      refine ⟨t' + d, by omega, (ih₂ t').mp hψ, fun t'' ht₁ ht₂ => ?_⟩
      have h := hφ (t'' - d) (by omega) (by omega)
      have heq : t'' - d + d = t'' := by omega
      rwa [ih₁, heq] at h
    · rintro ⟨t', ht', hψ, hφ⟩
      refine ⟨t' - d, by omega, (ih₂ (t' - d)).mpr (by rwa [show t' - d + d = t' by omega]),
        fun t'' ht₁ ht₂ => (ih₁ t'').mpr (hφ (t'' + d) (by omega) (by omega))⟩

theorem holds_always_eventually_shift (w₁ w₂ : ℕ → Set Φ) (d : ℕ)
    (hshift : ∀ t, w₂ (t + d) = w₁ t) (φ : LTL Φ) :
    Holds w₂ (.always (.eventually φ)) ↔ Holds w₁ (.always (.eventually φ)) := by
  have hsat : ∀ t, Sat w₂ (t + d) φ ↔ Sat w₁ t φ := by
    intro t
    have hfun : (fun k => w₂ (k + d)) = w₁ := funext hshift
    rw [← sat_shift, hfun]
  simp only [Holds, sat_always_iff, sat_eventually_iff, Nat.zero_le, forall_const]
  constructor
  · intro h t
    obtain ⟨t', ht', hφ⟩ := h (t + d)
    refine ⟨t' - d, by omega, (hsat (t' - d)).mp ?_⟩
    rwa [show t' - d + d = t' by omega]
  · intro h t
    obtain ⟨t', ht', hφ⟩ := h t
    exact ⟨t' + d, by omega, (hsat t').mpr hφ⟩

theorem sat_always_eventually_shift (w₁ w₂ : ℕ → Set Φ) (d : ℕ)
    (hshift : ∀ t, w₂ (t + d) = w₁ t) (φ : LTL Φ) :
    Sat w₂ 0 (.always (.eventually φ)) ↔ Sat w₁ 0 (.always (.eventually φ)) :=
  holds_always_eventually_shift w₁ w₂ d hshift φ

end LTL

/-! ### Concurrent Game Arenas, Runs, and Limit-Average Costs -/

/-- Underlying cost-independent concurrent arena structure `(𝒮, 𝒩, Ac₁, …, Acₙ, 𝒯, ℒ, s₀)`.
Separating the transition structure from the cost function allows runs, strategies, and taxation
schemes to share the exact same type across `𝒢`, `𝒢⁰`, and `𝒢^τ`. -/
structure ArenaStructure (Φ : Type*) where
  /-- Finite, non-empty set of arena states `𝒮`. -/
  S : Type*
  /-- Finiteness witness for the arena state space `𝒮`. -/
  fintypeS : Fintype S
  /-- Non-emptiness witness for the arena state space `𝒮`. -/
  nonemptyS : Nonempty S
  /-- Finite set of agents `𝒩`. -/
  Agent : Type*
  /-- Finiteness witness for the agent set `𝒩`. -/
  fintypeAgent : Fintype Agent
  /-- Finite, non-empty action set `Ac_i` for each agent `i`. -/
  Ac : Agent → Type*
  /-- Finiteness witness for each agent's action set `Ac_i`. -/
  fintypeAc : ∀ i, Fintype (Ac i)
  /-- Non-emptiness witness for each agent's action set `Ac_i`. -/
  nonemptyAc : ∀ i, Nonempty (Ac i)
  /-- Deterministic state transformer function `𝒯 : 𝒮 × ∏_i Ac_i → 𝒮`. -/
  trans : S → (∀ i, Ac i) → S
  /-- State labelling function `ℒ : 𝒮 → 2^Φ`. -/
  label : S → Set Φ
  /-- Initial arena state `s₀ ∈ 𝒮`. -/
  s₀ : S

/-- Action profiles `∏_{i ∈ 𝒩} Ac_i` in arena structure `A`. -/
abbrev ArenaStructure.ActionProfile {Φ : Type*} (A : ArenaStructure Φ) : Type _ :=
  ∀ i : A.Agent, A.Ac i

/-- A concurrent game arena `𝒜 = (𝒮, 𝒩, Ac₁, …, Acₙ, 𝒯, 𝒞, ℒ, s₀)` (`main.tex:230`). -/
structure ConcurrentArena (Φ : Type*) extends ArenaStructure Φ where
  /-- Non-negative real cost function `𝒞 : 𝒮 × ∏_i Ac_i → ℝ₊^𝒩`. -/
  cost : S → (∀ i, Ac i) → Agent → NNReal

namespace ConcurrentArena

variable {Φ : Type*}

/-- Maximum single-step cost `c_i^* = max { 𝒞_i(s, α) | s ∈ 𝒮, α ∈ ∏ Ac_j }`
(`main.tex:230`). -/
noncomputable def maxCost (A : ConcurrentArena Φ) (i : A.Agent) : NNReal :=
  let _ := Classical.decEq A.Agent
  let _ := A.fintypeS
  let _ := A.fintypeAgent
  let _ := A.fintypeAc
  Finset.univ.sup fun p : A.S × A.ActionProfile => A.cost p.1 p.2 i

theorem cost_le_maxCost (A : ConcurrentArena Φ) (s : A.S) (α : A.ActionProfile) (i : A.Agent) :
    A.cost s α i ≤ A.maxCost i := by
  let _ := Classical.decEq A.Agent
  let _ := A.fintypeS
  let _ := A.fintypeAgent
  let _ := A.fintypeAc
  exact Finset.le_sup (f := fun p : A.S × A.ActionProfile => A.cost p.1 p.2 i)
    (Finset.mem_univ (s, α))

/-- Cost-free arena `𝒜⁰` obtained by setting all costs to `0` (`main.tex:340`). -/
abbrev costFree (A : ConcurrentArena Φ) : ConcurrentArena Φ :=
  { A.toArenaStructure with cost := fun _ _ _ => 0 }

@[simp]
theorem costFree_cost (A : ConcurrentArena Φ) (s : A.S) (α : A.ActionProfile) (i : A.Agent) :
    A.costFree.cost s α i = 0 := rfl

@[simp]
theorem costFree_maxCost (A : ConcurrentArena Φ) (i : A.Agent) :
    A.costFree.maxCost i = 0 := by
  let _ := Classical.decEq A.Agent
  let _ := A.fintypeS
  let _ := A.fintypeAgent
  let _ := A.fintypeAc
  unfold maxCost costFree
  simp

end ConcurrentArena

/-- An infinite run `ρ : s₀ →[α₀] s₁ →[α₁] ⋯` in arena structure `A` (`main.tex:233-238`). -/
@[ext]
structure Run {Φ : Type*} (A : ArenaStructure Φ) where
  /-- Arena state sequence `s(ρ, k)`. -/
  states : ℕ → A.S
  /-- Action profile sequence `α(ρ, k)`. -/
  actions : ℕ → A.ActionProfile
  /-- Initial state condition `s(ρ, 0) = s₀`. -/
  state_zero : states 0 = A.s₀
  /-- Transition consistency `s(ρ, k + 1) = 𝒯(s(ρ, k), α(ρ, k))`. -/
  state_succ : ∀ k, states (k + 1) = A.trans (states k) (actions k)

namespace Run

variable {Φ : Type*} {A : ArenaStructure Φ}

/-- Construct the unique run determined by an infinite sequence of action profiles. -/
def ofActions (A : ArenaStructure Φ) (acts : ℕ → A.ActionProfile) : Run A where
  states := Nat.rec A.s₀ (fun k s => A.trans s (acts k))
  actions := acts
  state_zero := rfl
  state_succ := fun _ => rfl

@[simp]
theorem ofActions_actions (A : ArenaStructure Φ) (acts : ℕ → A.ActionProfile) :
    (ofActions A acts).actions = acts := by
  unfold ofActions; rfl

@[simp]
theorem ofActions_states_zero (A : ArenaStructure Φ) (acts : ℕ → A.ActionProfile) :
    (ofActions A acts).states 0 = A.s₀ := by
  unfold ofActions; rfl

@[simp]
theorem ofActions_states_succ (A : ArenaStructure Φ) (acts : ℕ → A.ActionProfile) (k : ℕ) :
    (ofActions A acts).states (k + 1) = A.trans ((ofActions A acts).states k) (acts k) := by
  unfold ofActions; rfl

/-- Two runs in the same arena coincide iff their action-profile sequences coincide. -/
theorem ext_actions {ρ₁ ρ₂ : Run A} (h : ρ₁.actions = ρ₂.actions) : ρ₁ = ρ₂ := by
  ext k
  · induction k with
    | zero => rw [ρ₁.state_zero, ρ₂.state_zero]
    | succ k ih => rw [ρ₁.state_succ, ρ₂.state_succ, ih, congrFun h k]
  · exact congrFun (congrFun h k) _

/-- The propositional trace `k ↦ ℒ(s(ρ, k))` induced by a run `ρ`. -/
def trace (ρ : Run A) : ℕ → Set Φ :=
  fun k => A.label (ρ.states k)

@[simp]
theorem trace_apply (ρ : Run A) (k : ℕ) : ρ.trace k = A.label (ρ.states k) := by
  unfold trace; rfl

/-- Satisfaction `ρ ⊨ φ` of an LTL formula on run `ρ` (`main.tex:294`). -/
def Satisfies (ρ : Run A) (φ : LTL Φ) : Prop :=
  φ.Holds ρ.trace

theorem satisfies_iff (ρ : Run A) (φ : LTL Φ) : ρ.Satisfies φ ↔ LTL.Sat ρ.trace 0 φ := by
  unfold Satisfies LTL.Holds; rfl

end Run

/-! ### Limit-Average Cost Utilities -/

/-- Cesàro average `(1 / (t + 1)) ∑_{j=0}^t f(j)` of a real sequence `f`. -/
noncomputable def cesaroAvg (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (t + 1), f j) / (t + 1 : ℝ)

theorem cesaroAvg_eq (f : ℕ → ℝ) (t : ℕ) :
    cesaroAvg f t = (∑ j ∈ Finset.range (t + 1), f j) / (t + 1 : ℝ) := by
  unfold cesaroAvg; rfl

/-- Inferior limit of Cesàro means `liminf_{t → ∞} (1 / (t + 1)) ∑_{j=0}^t f(j)`. -/
noncomputable def cesaroLiminf (f : ℕ → ℝ) : ℝ :=
  liminf (cesaroAvg f) atTop

theorem cesaroLiminf_le_of_frequently {f : ℕ → ℝ} {M : ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hfreq : ∀ t : ℕ, ∃ u ≥ t, cesaroAvg f u ≤ M) :
    cesaroLiminf f ≤ M := by
  unfold cesaroLiminf
  refine Filter.liminf_le_of_le (⟨0, eventually_map.mpr (Eventually.of_forall fun t =>
    div_nonneg (Finset.sum_nonneg fun j _ => hf0 j) (by positivity))⟩) ?_
  intro b hb
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
  obtain ⟨u, huN, huM⟩ := hfreq N
  exact (hN u huN).trans huM

theorem cesaroAvg_nonneg {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (t : ℕ) :
    0 ≤ cesaroAvg f t := by
  unfold cesaroAvg
  exact div_nonneg (Finset.sum_nonneg fun j _ => hf j) (by positivity)

theorem cesaroAvg_le {f : ℕ → ℝ} {M : ℝ} (hM : ∀ j, f j ≤ M) (t : ℕ) :
    cesaroAvg f t ≤ M := by
  unfold cesaroAvg
  have hpos : (0 : ℝ) < (t + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  calc ∑ j ∈ Finset.range (t + 1), f j
      ≤ ∑ _j ∈ Finset.range (t + 1), M := Finset.sum_le_sum fun j _ => hM j
    _ = M * (t + 1 : ℝ) := by simp [mul_comm]

theorem cesaroAvg_ge {f : ℕ → ℝ} {m : ℝ} (hm : ∀ j, m ≤ f j) (t : ℕ) :
    m ≤ cesaroAvg f t := by
  unfold cesaroAvg
  have hpos : (0 : ℝ) < (t + 1 : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  calc m * (t + 1 : ℝ)
      = ∑ _j ∈ Finset.range (t + 1), m := by simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range (t + 1), f j := Finset.sum_le_sum fun j _ => hm j

theorem cesaroAvg_const (c : ℝ) (t : ℕ) : cesaroAvg (fun _ => c) t = c := by
  unfold cesaroAvg
  have hne : (t + 1 : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem cesaroLiminf_const (c : ℝ) : cesaroLiminf (fun _ => c) = c := by
  unfold cesaroLiminf
  have h : cesaroAvg (fun _ => c) = fun _ => c := funext (cesaroAvg_const c)
  rw [h]
  exact Filter.liminf_const c

theorem isBoundedUnder_cesaroAvg_ge {f : ℕ → ℝ} {m : ℝ} (hm : ∀ j, m ≤ f j) :
    IsBoundedUnder (· ≥ ·) atTop (cesaroAvg f) :=
  ⟨m, eventually_map.mpr (Eventually.of_forall fun t => cesaroAvg_ge hm t)⟩

theorem isBoundedUnder_cesaroAvg_le {f : ℕ → ℝ} {M : ℝ} (hM : ∀ j, f j ≤ M) :
    IsBoundedUnder (· ≤ ·) atTop (cesaroAvg f) :=
  ⟨M, eventually_map.mpr (Eventually.of_forall fun t => cesaroAvg_le hM t)⟩

theorem isCoboundedUnder_cesaroAvg_ge {f : ℕ → ℝ} {M : ℝ} (hM : ∀ j, f j ≤ M) :
    IsCoboundedUnder (· ≥ ·) atTop (cesaroAvg f) :=
  (isBoundedUnder_cesaroAvg_le hM).isCoboundedUnder_ge

/-- Limit-average cost bounds `m ≤ cesaroLiminf f ≤ M` when `m ≤ f j ≤ M` for all `j`. -/
theorem cesaroLiminf_bounds {f : ℕ → ℝ} {m M : ℝ} (hm : ∀ j, m ≤ f j) (hM : ∀ j, f j ≤ M) :
    m ≤ cesaroLiminf f ∧ cesaroLiminf f ≤ M := by
  constructor
  · exact le_liminf_of_le (isCoboundedUnder_cesaroAvg_ge hM)
      (Eventually.of_forall fun t => cesaroAvg_ge hm t)
  · exact liminf_le_of_le (isBoundedUnder_cesaroAvg_ge hm)
      fun b hb => by
        obtain ⟨t, ht⟩ := hb.exists
        exact ht.trans (cesaroAvg_le hM t)

theorem cesaroLiminf_le_of_eventually {f g : ℕ → ℝ} {M : ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hfM : ∀ j, f j ≤ M)
    (hg0 : ∀ j, 0 ≤ g j) (hgM : ∀ j, g j ≤ M)
    (K : ℕ) (hfg : ∀ j ≥ K, f j ≤ g j) :
    cesaroLiminf f ≤ cesaroLiminf g := by
  have hbound : ∀ ε > 0, ∀ᶠ t in atTop, cesaroAvg f t ≤ cesaroAvg g t + ε := by
    intro ε hε
    have hM0 : 0 ≤ M := (hf0 0).trans (hfM 0)
    obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) * M / ε)
    refine eventually_atTop.mpr ⟨max K N, fun t ht => ?_⟩
    have htK : K ≤ t + 1 := by omega
    have htpos : (0 : ℝ) < (t + 1 : ℝ) := by positivity
    have hsplit : ∀ h : ℕ → ℝ, ∑ j ∈ Finset.range (t + 1), h j =
        (∑ j ∈ Finset.range K, h j) + ∑ j ∈ Finset.Ico K (t + 1), h j := by
      intro h
      rw [← Finset.sum_range_add_sum_Ico h htK]
    unfold cesaroAvg
    rw [hsplit f, hsplit g]
    have htail : ∑ j ∈ Finset.Ico K (t + 1), f j ≤ ∑ j ∈ Finset.Ico K (t + 1), g j :=
      Finset.sum_le_sum fun j hj => hfg j (Finset.mem_Ico.mp hj).1
    have hhead_f : ∑ j ∈ Finset.range K, f j ≤ (K : ℝ) * M := by
      calc ∑ j ∈ Finset.range K, f j
          ≤ ∑ _j ∈ Finset.range K, M := Finset.sum_le_sum fun j _ => hfM j
        _ = (K : ℝ) * M := by simp
    have hhead_g : 0 ≤ ∑ j ∈ Finset.range K, g j := Finset.sum_nonneg fun j _ => hg0 j
    have hKM : (K : ℝ) * M / (t + 1 : ℝ) ≤ ε := by
      rw [div_le_iff₀ htpos]
      have hN' : (K : ℝ) * M < ε * (N : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN
        linarith
      have hNt : (N : ℝ) ≤ (t + 1 : ℝ) := by exact_mod_cast (show N ≤ t + 1 by omega)
      nlinarith
    have hdiv : ((∑ j ∈ Finset.range K, f j) + ∑ j ∈ Finset.Ico K (t + 1), f j) / (t + 1 : ℝ) ≤
        ((∑ j ∈ Finset.range K, g j) + ∑ j ∈ Finset.Ico K (t + 1), g j) / (t + 1 : ℝ) +
          (K : ℝ) * M / (t + 1 : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) htpos.le
    linarith
  have hle_add : ∀ ε > 0, cesaroLiminf f ≤ cesaroLiminf g + ε := by
    intro ε hε
    have h1 : cesaroLiminf f ≤ liminf (fun t => cesaroAvg g t + ε) atTop :=
      liminf_le_liminf (hbound ε hε) (isBoundedUnder_cesaroAvg_ge hf0)
        (IsBoundedUnder.isCoboundedUnder_ge
          ⟨M + ε, eventually_map.mpr
            (Eventually.of_forall fun t => by linarith [cesaroAvg_le hgM t])⟩)
    have h2 : liminf (fun t => cesaroAvg g t + ε) atTop = cesaroLiminf g + ε :=
      liminf_add_const atTop (cesaroAvg g) ε
        (isCoboundedUnder_cesaroAvg_ge hgM) (isBoundedUnder_cesaroAvg_ge hg0)
    linarith
  by_contra hlt
  push Not at hlt
  have h := hle_add ((cesaroLiminf f - cesaroLiminf g) / 2) (by linarith)
  linarith

/-- Prefix independence and constant additive shift of limit-average costs: if `g j = f j + c`
for all `j ≥ K` with `c ≥ 0` and bounded non-negative `f`, `g`, then
`cesaroLiminf g = cesaroLiminf f + c`. -/
theorem cesaroLiminf_add_eventually_eq {f g : ℕ → ℝ} {c M : ℝ} (hc : 0 ≤ c)
    (hf0 : ∀ j, 0 ≤ f j) (hfM : ∀ j, f j ≤ M)
    (hg0 : ∀ j, 0 ≤ g j) (hgM : ∀ j, g j ≤ M)
    (K : ℕ) (hfg : ∀ j ≥ K, g j = f j + c) :
    cesaroLiminf g = cesaroLiminf f + c := by
  let f' : ℕ → ℝ := fun j => f j + c
  have hf'0 : ∀ j, 0 ≤ f' j := fun j => add_nonneg (hf0 j) hc
  have hf'M : ∀ j, f' j ≤ M + c := fun j => by dsimp only [f']; linarith [hfM j]
  have hM' : ∀ j, g j ≤ M + c := fun j => (hgM j).trans (le_add_of_nonneg_right hc)
  have h1 : cesaroLiminf g ≤ cesaroLiminf f' :=
    cesaroLiminf_le_of_eventually hg0 hM' hf'0 hf'M K fun j hj => (hfg j hj).le
  have h2 : cesaroLiminf f' ≤ cesaroLiminf g :=
    cesaroLiminf_le_of_eventually hf'0 hf'M hg0 hM' K fun j hj => (hfg j hj).ge
  have h3 : cesaroLiminf f' = cesaroLiminf f + c := by
    have havg : cesaroAvg f' = fun t => cesaroAvg f t + c := by
      funext t
      unfold cesaroAvg f'
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_div]
      push_cast
      have hne : (t : ℝ) + 1 ≠ 0 := by positivity
      congr 1
      field_simp [hne]
    unfold cesaroLiminf
    rw [havg]
    exact liminf_add_const atTop (cesaroAvg f) c
      (isCoboundedUnder_cesaroAvg_ge hfM) (isBoundedUnder_cesaroAvg_ge hf0)
  linarith

/-- Prefix shift invariance of `cesaroLiminf`: prepending `d` steps to a bounded non-negative
sequence does not change its limit-average cost. -/
theorem cesaroLiminf_shift {f g : ℕ → ℝ} {M : ℝ} (d : ℕ)
    (hf0 : ∀ j, 0 ≤ f j) (hfM : ∀ j, f j ≤ M)
    (hg0 : ∀ j, 0 ≤ g j) (hgM : ∀ j, g j ≤ M)
    (hshift : ∀ j, g (j + d) = f j) :
    cesaroLiminf g = cesaroLiminf f := by
  have hM0 : 0 ≤ M := (hf0 0).trans (hfM 0)
  have hbound : ∀ ε > 0, ∀ᶠ t in atTop,
      |cesaroAvg g (t + d) - cesaroAvg f t| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (d : ℝ) * M / ε)
    refine eventually_atTop.mpr ⟨N, fun t ht => ?_⟩
    have hsum : ∑ j ∈ Finset.range (t + d + 1), g j =
        (∑ j ∈ Finset.range d, g j) + ∑ j ∈ Finset.range (t + 1), f j := by
      have h1 : t + d + 1 = d + (t + 1) := by omega
      rw [h1, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm d j, hshift j]
    set S := ∑ j ∈ Finset.range (t + 1), f j
    set H := ∑ j ∈ Finset.range d, g j
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hf0 j
    have hSM : S ≤ (t + 1 : ℝ) * M := by
      calc S ≤ ∑ _j ∈ Finset.range (t + 1), M := Finset.sum_le_sum fun j _ => hfM j
        _ = (t + 1 : ℝ) * M := by simp
    have hH0 : 0 ≤ H := Finset.sum_nonneg fun j _ => hg0 j
    have hHM : H ≤ (d : ℝ) * M := by
      calc H ≤ ∑ _j ∈ Finset.range d, M := Finset.sum_le_sum fun j _ => hgM j
        _ = (d : ℝ) * M := by simp
    have ht1 : (0 : ℝ) < (t + 1 : ℝ) := by positivity
    have htd1 : (0 : ℝ) < (t + d + 1 : ℝ) := by positivity
    have hdiff : cesaroAvg g (t + d) - cesaroAvg f t =
        (H * (t + 1 : ℝ) - S * (d : ℝ)) / ((t + d + 1 : ℝ) * (t + 1 : ℝ)) := by
      unfold cesaroAvg
      rw [hsum]
      push_cast
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos htd1 ht1), div_le_iff₀ (mul_pos htd1 ht1)]
    have habs : |H * (t + 1 : ℝ) - S * (d : ℝ)| ≤ 2 * (d : ℝ) * M * (t + 1 : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith
    have hN' : 2 * (d : ℝ) * M < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN
      linarith
    have hNt : (N : ℝ) ≤ (t + d + 1 : ℝ) := by exact_mod_cast (show N ≤ t + d + 1 by omega)
    have hstep1 : 2 * (d : ℝ) * M ≤ ε * (t + d + 1 : ℝ) := by nlinarith
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 ht1.le
    linarith
  have hshift_lim : cesaroLiminf g = liminf (fun t => cesaroAvg g (t + d)) atTop :=
    (Filter.liminf_nat_add (cesaroAvg g) d).symm
  rw [hshift_lim]
  have hle : ∀ ε > 0, liminf (fun t => cesaroAvg g (t + d)) atTop ≤ cesaroLiminf f + ε ∧
      cesaroLiminf f ≤ liminf (fun t => cesaroAvg g (t + d)) atTop + ε := by
    intro ε hε
    have hfg := hbound ε hε
    have hgb : IsBoundedUnder (· ≥ ·) atTop (fun t => cesaroAvg g (t + d)) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun t => cesaroAvg_nonneg hg0 (t + d))⟩
    have hgc : IsCoboundedUnder (· ≥ ·) atTop (fun t => cesaroAvg g (t + d)) :=
      IsBoundedUnder.isCoboundedUnder_ge
        ⟨M, eventually_map.mpr (Eventually.of_forall fun t => cesaroAvg_le hgM (t + d))⟩
    constructor
    · have hle_ev : ∀ᶠ t in atTop, cesaroAvg g (t + d) ≤ cesaroAvg f t + ε :=
        hfg.mono fun t ht => by linarith [(abs_le.mp ht).2]
      have h1 : liminf (fun t => cesaroAvg g (t + d)) atTop ≤
          liminf (fun t => cesaroAvg f t + ε) atTop :=
        liminf_le_liminf hle_ev hgb
          (IsBoundedUnder.isCoboundedUnder_ge
            ⟨M + ε, eventually_map.mpr
              (Eventually.of_forall fun t => by linarith [cesaroAvg_le hfM t])⟩)
      rw [liminf_add_const atTop (cesaroAvg f) ε (isCoboundedUnder_cesaroAvg_ge hfM)
        (isBoundedUnder_cesaroAvg_ge hf0)] at h1
      exact h1
    · have hle_ev : ∀ᶠ t in atTop, cesaroAvg f t ≤ cesaroAvg g (t + d) + ε :=
        hfg.mono fun t ht => by linarith [(abs_le.mp ht).1]
      have h1 : cesaroLiminf f ≤ liminf (fun t => cesaroAvg g (t + d) + ε) atTop :=
        liminf_le_liminf hle_ev (isBoundedUnder_cesaroAvg_ge hf0)
          (IsBoundedUnder.isCoboundedUnder_ge
            ⟨M + ε, eventually_map.mpr
              (Eventually.of_forall fun t => by linarith [cesaroAvg_le hgM (t + d)])⟩)
      rw [liminf_add_const atTop (fun t => cesaroAvg g (t + d)) ε hgc hgb] at h1
      exact h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (hle ((cesaroLiminf f - liminf (fun t => cesaroAvg g (t + d)) atTop) / 2)
      (by linarith)).2
    linarith
  · have := (hle ((liminf (fun t => cesaroAvg g (t + d)) atTop - cesaroLiminf f) / 2)
      (by linarith)).1
    linarith

/-- Equivalence of `1 / u` and `1 / (u + 1)` normalization in `liminf` (`main.tex:367`). -/
theorem liminf_div_eq_cesaroLiminf {f : ℕ → ℝ} {M : ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hfM : ∀ j, f j ≤ M) :
    liminf (fun u : ℕ => (∑ j ∈ Finset.range (u + 1), f j) / (u : ℝ)) atTop = cesaroLiminf f := by
  have hM0 : 0 ≤ M := (hf0 0).trans (hfM 0)
  have hdiff : ∀ ε > 0, ∀ᶠ u in atTop,
      cesaroAvg f u ≤ (∑ j ∈ Finset.range (u + 1), f j) / (u : ℝ) ∧
      (∑ j ∈ Finset.range (u + 1), f j) / (u : ℝ) ≤ cesaroAvg f u + ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
    refine eventually_atTop.mpr ⟨max 1 N, fun u hu => ?_⟩
    have hu1 : 1 ≤ u := by omega
    have hupos : (0 : ℝ) < (u : ℝ) := by positivity
    have hu1pos : (0 : ℝ) < (u + 1 : ℝ) := by positivity
    set S := ∑ j ∈ Finset.range (u + 1), f j
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hf0 j
    have hSM : S ≤ (u + 1 : ℝ) * M := by
      calc S ≤ ∑ _j ∈ Finset.range (u + 1), M := Finset.sum_le_sum fun j _ => hfM j
        _ = (u + 1 : ℝ) * M := by simp
    constructor
    · unfold cesaroAvg
      exact div_le_div_of_nonneg_left hS0 hupos (by linarith)
    · unfold cesaroAvg
      have heq : S / (u : ℝ) - S / (u + 1 : ℝ) = S / ((u : ℝ) * (u + 1 : ℝ)) := by
        field_simp
        ring
      have hle1 : S / ((u : ℝ) * (u + 1 : ℝ)) ≤ M / (u : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hupos hu1pos) hupos]
        nlinarith
      have hle2 : M / (u : ℝ) ≤ ε := by
        rw [div_le_iff₀ hupos]
        have hN' : M < ε * (N : ℝ) := by
          have := (div_lt_iff₀ hε).mp hN
          linarith
        have hNu : (N : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show N ≤ u by omega)
        nlinarith
      linarith
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop
      (fun u : ℕ => (∑ j ∈ Finset.range (u + 1), f j) / (u : ℝ)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun u =>
      div_nonneg (Finset.sum_nonneg fun j _ => hf0 j) (Nat.cast_nonneg u))⟩
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop
      (fun u : ℕ => (∑ j ∈ Finset.range (u + 1), f j) / (u : ℝ)) := by
    refine ⟨2 * M, eventually_map.mpr (eventually_atTop.mpr ⟨1, fun u hu => ?_⟩)⟩
    dsimp only
    have hupos : (0 : ℝ) < (u : ℝ) := by positivity
    rw [div_le_iff₀ hupos]
    have hSM : ∑ j ∈ Finset.range (u + 1), f j ≤ (u + 1 : ℝ) * M := by
      calc ∑ j ∈ Finset.range (u + 1), f j
          ≤ ∑ _j ∈ Finset.range (u + 1), M := Finset.sum_le_sum fun j _ => hfM j
        _ = (u + 1 : ℝ) * M := by simp
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    nlinarith
  have hle1 : cesaroLiminf f ≤
      liminf (fun u : ℕ => (∑ j ∈ Finset.range (u + 1), f j) / (u : ℝ)) atTop :=
    liminf_le_liminf ((hdiff 1 zero_lt_one).mono fun u hu => hu.1)
      (isBoundedUnder_cesaroAvg_ge hf0) hbdd_le.isCoboundedUnder_ge
  have hle2 : ∀ ε > 0,
      liminf (fun u : ℕ => (∑ j ∈ Finset.range (u + 1), f j) / (u : ℝ)) atTop ≤
        cesaroLiminf f + ε := by
    intro ε hε
    have h1 : liminf (fun u : ℕ => (∑ j ∈ Finset.range (u + 1), f j) / (u : ℝ)) atTop ≤
        liminf (fun u => cesaroAvg f u + ε) atTop :=
      liminf_le_liminf ((hdiff ε hε).mono fun u hu => hu.2) hbdd_ge
        (IsBoundedUnder.isCoboundedUnder_ge
          ⟨M + ε, eventually_map.mpr
            (Eventually.of_forall fun u => by linarith [cesaroAvg_le hfM u])⟩)
    rw [liminf_add_const atTop (cesaroAvg f) ε (isCoboundedUnder_cesaroAvg_ge hfM)
      (isBoundedUnder_cesaroAvg_ge hf0)] at h1
    exact h1
  by_contra hne
  have hlt : cesaroLiminf f <
      liminf (fun u : ℕ => (∑ j ∈ Finset.range (u + 1), f j) / (u : ℝ)) atTop :=
    lt_of_le_of_ne hle1 (Ne.symm hne)
  have := hle2 ((liminf (fun u : ℕ => (∑ j ∈ Finset.range (u + 1), f j) / (u : ℝ)) atTop -
    cesaroLiminf f) / 2) (by linarith)
  linarith

/-! ### Finite-State Strategies and Induced Runs -/

/-- A finite-state strategy with output `σ_i = (Q_i, next_i, do_i, q_i^0)` for agent `i` in arena
structure `A`, with non-empty finite state set `Fin (stateCount + 1)` (`main.tex:301`). -/
@[ext]
structure Strategy {Φ : Type*} (A : ArenaStructure Φ) (i : A.Agent) where
  /-- One less than the number of machine states (`|Q_i| = stateCount + 1 ≥ 1`). -/
  stateCount : ℕ
  /-- Machine transition function `next_i : Q_i × ∏ Ac_j → Q_i`. -/
  next : Fin (stateCount + 1) → A.ActionProfile → Fin (stateCount + 1)
  /-- Action selection function `do_i : Q_i → Ac_i`. -/
  act : Fin (stateCount + 1) → A.Ac i
  /-- Initial machine state `q_i^0 ∈ Q_i`. -/
  init : Fin (stateCount + 1)

namespace Strategy

variable {Φ : Type*} {A : ArenaStructure Φ}

/-- Construct a `Strategy` from an arbitrary finite non-empty state type `Q`. -/
noncomputable def ofFintype {i : A.Agent} {Q : Type*} [Fintype Q] [Nonempty Q]
    (next : Q → A.ActionProfile → Q) (act : Q → A.Ac i) (init : Q) : Strategy A i :=
  let n := Fintype.card Q - 1
  have hcard : Fintype.card Q = n + 1 := by
    have hpos := Fintype.card_pos (α := Q)
    omega
  let e : Q ≃ Fin (n + 1) := (Fintype.equivFin Q).trans (finCongr hcard)
  { stateCount := n
    next := fun q α => e (next (e.symm q) α)
    act := fun q => act (e.symm q)
    init := e init }

/-- State reached by strategy `σi` after observing the prefix `acts 0, …, acts (k - 1)`. -/
def runStateAt {i : A.Agent} (σi : Strategy A i) (acts : ℕ → A.ActionProfile) :
    ℕ → Fin (σi.stateCount + 1)
  | 0 => σi.init
  | k + 1 => σi.next (σi.runStateAt acts k) (acts k)

@[simp]
theorem runStateAt_zero {i : A.Agent} (σi : Strategy A i) (acts : ℕ → A.ActionProfile) :
    σi.runStateAt acts 0 = σi.init := by
  unfold runStateAt; rfl

@[simp]
theorem runStateAt_succ {i : A.Agent} (σi : Strategy A i) (acts : ℕ → A.ActionProfile) (k : ℕ) :
    σi.runStateAt acts (k + 1) = σi.next (σi.runStateAt acts k) (acts k) := by
  rfl

/-- Behavioral specification of `Strategy.ofFintype`: the action chosen at step `k` along any
action-profile stream `acts` equals `act (f k)` where `f` evolves via `next` from `init`. -/
theorem ofFintype_act_runStateAt {i : A.Agent} {Q : Type*} [Fintype Q] [Nonempty Q]
    (next : Q → A.ActionProfile → Q) (act : Q → A.Ac i) (init : Q)
    (acts : ℕ → A.ActionProfile) (k : ℕ) :
    (ofFintype next act init).act ((ofFintype next act init).runStateAt acts k) =
      act (Nat.rec init (fun t q => next q (acts t)) k) := by
  unfold ofFintype
  set n := Fintype.card Q - 1
  have hcard : Fintype.card Q = n + 1 := by
    have hpos := Fintype.card_pos (α := Q)
    omega
  set e : Q ≃ Fin (n + 1) := (Fintype.equivFin Q).trans (finCongr hcard)
  let σ : Strategy A i :=
    { stateCount := n
      next := fun q α => e (next (e.symm q) α)
      act := fun q => act (e.symm q)
      init := e init }
  have hst : ∀ t, σ.runStateAt acts t = e (Nat.rec init (fun m q => next q (acts m)) t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [runStateAt_succ, ih]
      change e (next (e.symm (e _)) (acts t)) = e (next _ (acts t))
      simp
  change σ.act (σ.runStateAt acts k) = _
  rw [hst k]
  change act (e.symm (e _)) = _
  simp

/-- A memoryless constant strategy that always plays action `a`. -/
def const {i : A.Agent} (a : A.Ac i) : Strategy A i where
  stateCount := 0
  next := fun _ _ => 0
  act := fun _ => a
  init := 0

@[simp]
theorem const_act {i : A.Agent} (a : A.Ac i) (q : Fin ((const a).stateCount + 1)) :
    (const a).act q = a := by
  unfold const; rfl

end Strategy

/-- A strategy profile `σ = (σ_1, …, σ_n)` assigning one finite-state strategy to each agent
(`main.tex:301`). -/
abbrev StrategyProfile {Φ : Type*} (A : ArenaStructure Φ) : Type _ :=
  ∀ i : A.Agent, Strategy A i

/-- Unilateral update `(σ_{-i}, σ_i')` replacing agent `i`'s strategy (`main.tex:303`). -/
noncomputable def updateProfile {Φ : Type*} {A : ArenaStructure Φ}
    (σ : StrategyProfile A) (i : A.Agent) (σi' : Strategy A i) : StrategyProfile A :=
  let _ := Classical.decEq A.Agent
  Function.update σ i σi'

@[simp]
theorem updateProfile_self {Φ : Type*} {A : ArenaStructure Φ}
    (σ : StrategyProfile A) (i : A.Agent) (σi' : Strategy A i) :
    updateProfile σ i σi' i = σi' := by
  unfold updateProfile
  let _ := Classical.decEq A.Agent
  exact Function.update_self i σi' σ

theorem updateProfile_ne {Φ : Type*} {A : ArenaStructure Φ}
    (σ : StrategyProfile A) {i j : A.Agent} (hji : j ≠ i) (σi' : Strategy A i) :
    updateProfile σ i σi' j = σ j := by
  unfold updateProfile
  let _ := Classical.decEq A.Agent
  exact Function.update_of_ne hji σi' σ

/-- Joint machine state of strategy profile `σ` at step `k`. -/
def profileMachineState {Φ : Type*} {A : ArenaStructure Φ} (σ : StrategyProfile A) :
    ℕ → ∀ i : A.Agent, Fin ((σ i).stateCount + 1)
  | 0 => fun i => (σ i).init
  | k + 1 =>
    let q := profileMachineState σ k
    let α : A.ActionProfile := fun i => (σ i).act (q i)
    fun i => (σ i).next (q i) α

/-- Action profile played by `σ` at step `k`. -/
def profileAction {Φ : Type*} {A : ArenaStructure Φ} (σ : StrategyProfile A) (k : ℕ) :
    A.ActionProfile :=
  fun i => (σ i).act (profileMachineState σ k i)

@[simp]
theorem profileMachineState_zero {Φ : Type*} {A : ArenaStructure Φ}
    (σ : StrategyProfile A) (i : A.Agent) :
    profileMachineState σ 0 i = (σ i).init := by
  unfold profileMachineState; rfl

@[simp]
theorem profileMachineState_succ {Φ : Type*} {A : ArenaStructure Φ}
    (σ : StrategyProfile A) (k : ℕ) (i : A.Agent) :
    profileMachineState σ (k + 1) i =
      (σ i).next (profileMachineState σ k i) (profileAction σ k) := by
  rfl

@[simp]
theorem profileAction_apply {Φ : Type*} {A : ArenaStructure Φ}
    (σ : StrategyProfile A) (k : ℕ) (i : A.Agent) :
    profileAction σ k i = (σ i).act (profileMachineState σ k i) := by
  unfold profileAction; rfl

theorem profileMachineState_eq_runStateAt {Φ : Type*} {A : ArenaStructure Φ}
    (σ : StrategyProfile A) (k : ℕ) (i : A.Agent) :
    profileMachineState σ k i = (σ i).runStateAt (profileAction σ) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [profileMachineState_succ, ih, Strategy.runStateAt_succ]

theorem profileAction_eq_runStateAt {Φ : Type*} {A : ArenaStructure Φ}
    (σ : StrategyProfile A) (k : ℕ) (i : A.Agent) :
    profileAction σ k i = (σ i).act ((σ i).runStateAt (profileAction σ) k) := by
  rw [profileAction_apply, profileMachineState_eq_runStateAt]

theorem updateProfile_action_self {Φ : Type*} {A : ArenaStructure Φ}
    (σ : StrategyProfile A) (i : A.Agent) (σi' : Strategy A i) (k : ℕ) :
    profileAction (updateProfile σ i σi') k i =
      σi'.act (σi'.runStateAt (profileAction (updateProfile σ i σi')) k) := by
  rw [profileAction_eq_runStateAt]
  have h : updateProfile σ i σi' i = σi' := updateProfile_self σ i σi'
  generalize updateProfile σ i σi' i = s at h ⊢
  cases h
  rfl

theorem updateProfile_action_ne {Φ : Type*} {A : ArenaStructure Φ}
    (σ : StrategyProfile A) {i j : A.Agent} (hji : j ≠ i) (σi' : Strategy A i) (k : ℕ) :
    profileAction (updateProfile σ i σi') k j =
      (σ j).act ((σ j).runStateAt (profileAction (updateProfile σ i σi')) k) := by
  rw [profileAction_eq_runStateAt]
  have h : updateProfile σ i σi' j = σ j := updateProfile_ne σ hji σi'
  generalize updateProfile σ i σi' j = s at h ⊢
  cases h
  rfl

/-- Unique infinite run `ρ(σ, A)` generated by strategy profile `σ` in arena structure `A`
(`main.tex:301`). -/
def runOf {Φ : Type*} (A : ArenaStructure Φ) (σ : StrategyProfile A) : Run A :=
  Run.ofActions A (profileAction σ)

@[simp]
theorem runOf_actions {Φ : Type*} (A : ArenaStructure Φ) (σ : StrategyProfile A) (k : ℕ) :
    (runOf A σ).actions k = profileAction σ k := by
  unfold runOf; exact Run.ofActions_actions A (profileAction σ) ▸ rfl

@[simp]
theorem runOf_states_zero {Φ : Type*} (A : ArenaStructure Φ) (σ : StrategyProfile A) :
    (runOf A σ).states 0 = A.s₀ := by
  unfold runOf; exact Run.ofActions_states_zero A (profileAction σ)

@[simp]
theorem runOf_states_succ {Φ : Type*} (A : ArenaStructure Φ) (σ : StrategyProfile A) (k : ℕ) :
    (runOf A σ).states (k + 1) = A.trans ((runOf A σ).states k) (profileAction σ k) := by
  unfold runOf; exact Run.ofActions_states_succ A (profileAction σ) k

/-! ### Concurrent Games, Taxation Schemes, Utilities, and Equilibria -/

/-- A concurrent game `𝒢 = (𝒜, γ_1, …, γ_n)` consisting of an arena and one LTL goal per agent
(`main.tex:306`). -/
structure ConcurrentGame (Φ : Type*) extends ConcurrentArena Φ where
  /-- LTL goal `γ_i` for each agent `i`. -/
  goal : Agent → LTL Φ

/-- Static taxation scheme `τ : 𝒮 × ∏ Ac_j → ℝ₊^𝒩` (`main.tex:357`). -/
abbrev StaticTax {Φ : Type*} (A : ArenaStructure Φ) : Type _ :=
  A.S → A.ActionProfile → A.Agent → NNReal

/-- Finite-state dynamic taxation scheme `T = (Q_T, next_T, do_T, q_T^0)` (`main.tex:359`). -/
@[ext]
structure DynamicTax {Φ : Type*} (A : ArenaStructure Φ) where
  /-- One less than the number of taxation machine states (`|Q_T| = stateCount + 1 ≥ 1`). -/
  stateCount : ℕ
  /-- Taxation machine transition function `next_T : Q_T × ∏ Ac_j → Q_T`. -/
  next : Fin (stateCount + 1) → A.ActionProfile → Fin (stateCount + 1)
  /-- Taxation output function `do_T : Q_T → (𝒮 × ∏ Ac_j → ℝ₊^𝒩)`. -/
  output : Fin (stateCount + 1) → StaticTax A
  /-- Initial taxation machine state `q_T^0 ∈ Q_T`. -/
  init : Fin (stateCount + 1)

namespace DynamicTax

variable {Φ : Type*}

/-- Construct a `DynamicTax` from an arbitrary finite non-empty state type `Q`. -/
noncomputable def ofFintype {A : ArenaStructure Φ} {Q : Type*} [Fintype Q] [Nonempty Q]
    (next : Q → A.ActionProfile → Q) (output : Q → StaticTax A) (init : Q) : DynamicTax A :=
  let n := Fintype.card Q - 1
  have hcard : Fintype.card Q = n + 1 := by
    have hpos := Fintype.card_pos (α := Q)
    omega
  let e : Q ≃ Fin (n + 1) := (Fintype.equivFin Q).trans (finCongr hcard)
  { stateCount := n
    next := fun q α => e (next (e.symm q) α)
    output := fun q => output (e.symm q)
    init := e init }

/-- Embed a static taxation scheme `τ` as a 1-state dynamic taxation scheme. -/
def ofStatic {A : ArenaStructure Φ} (τ : StaticTax A) : DynamicTax A where
  stateCount := 0
  next := fun _ _ => 0
  output := fun _ => τ
  init := 0

/-- The zero dynamic taxation scheme (imposing tax `0` everywhere). -/
def zero (A : ArenaStructure Φ) : DynamicTax A :=
  ofStatic (fun _ _ _ => 0)

/-- Taxation machine state along run `ρ` at time step `v`. -/
def runState {A : ArenaStructure Φ} (T : DynamicTax A) (ρ : Run A) :
    ℕ → Fin (T.stateCount + 1)
  | 0 => T.init
  | v + 1 => T.next (T.runState ρ v) (ρ.actions v)

@[simp]
theorem runState_zero {A : ArenaStructure Φ} (T : DynamicTax A) (ρ : Run A) :
    T.runState ρ 0 = T.init := by
  unfold runState; rfl

@[simp]
theorem runState_succ {A : ArenaStructure Φ} (T : DynamicTax A) (ρ : Run A) (v : ℕ) :
    T.runState ρ (v + 1) = T.next (T.runState ρ v) (ρ.actions v) := by
  rfl

/-- Sequence of static taxation schemes `t(ρ, T)(v)` induced by `T` along run `ρ`
(`main.tex:362`). -/
def inducedTax {A : ArenaStructure Φ} (T : DynamicTax A) (ρ : Run A) (v : ℕ) : StaticTax A :=
  T.output (T.runState ρ v)

@[simp]
theorem inducedTax_eq {A : ArenaStructure Φ} (T : DynamicTax A) (ρ : Run A) (v : ℕ) :
    T.inducedTax ρ v = T.output (T.runState ρ v) := by
  unfold inducedTax; rfl

/-- Behavioral specification of `DynamicTax.ofFintype`: the induced tax at step `v` equals
`output (f v)` where `f` evolves via `next` from `init`. -/
theorem ofFintype_inducedTax {A : ArenaStructure Φ} {Q : Type*} [Fintype Q] [Nonempty Q]
    (next : Q → A.ActionProfile → Q) (output : Q → StaticTax A) (init : Q)
    (ρ : Run A) (v : ℕ) :
    (ofFintype next output init).inducedTax ρ v =
      output (Nat.rec init (fun t q => next q (ρ.actions t)) v) := by
  unfold ofFintype
  set n := Fintype.card Q - 1
  have hcard : Fintype.card Q = n + 1 := by
    have hpos := Fintype.card_pos (α := Q)
    omega
  set e : Q ≃ Fin (n + 1) := (Fintype.equivFin Q).trans (finCongr hcard)
  let T : DynamicTax A :=
    { stateCount := n
      next := fun q α => e (next (e.symm q) α)
      output := fun q => output (e.symm q)
      init := e init }
  have hst : ∀ t, T.runState ρ t = e (Nat.rec init (fun m q => next q (ρ.actions m)) t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [runState_succ, ih]
      change e (next (e.symm (e _)) (ρ.actions t)) = e (next _ (ρ.actions t))
      simp
  change T.output (T.runState ρ v) = _
  rw [hst v]
  change output (e.symm (e _)) = _
  simp

/-- Single-step cost plus dynamic tax incurred by agent `i` at step `v` of run `ρ`. -/
def stepCost (A : ConcurrentArena Φ) (T : DynamicTax A.toArenaStructure) (i : A.Agent)
    (ρ : Run A.toArenaStructure) (v : ℕ) : NNReal :=
  A.cost (ρ.states v) (ρ.actions v) i + T.inducedTax ρ v (ρ.states v) (ρ.actions v) i

theorem stepCost_eq (A : ConcurrentArena Φ) (T : DynamicTax A.toArenaStructure) (i : A.Agent)
    (ρ : Run A.toArenaStructure) (v : ℕ) :
    stepCost A T i ρ v =
      A.cost (ρ.states v) (ρ.actions v) i +
        T.output (T.runState ρ v) (ρ.states v) (ρ.actions v) i := by
  unfold stepCost inducedTax; rfl

theorem stepCost_eq_inducedTax (A : ConcurrentArena Φ) (T : DynamicTax A.toArenaStructure)
    (i : A.Agent) (ρ : Run A.toArenaStructure) (v : ℕ) :
    stepCost A T i ρ v =
      A.cost (ρ.states v) (ρ.actions v) i + T.inducedTax ρ v (ρ.states v) (ρ.actions v) i := by
  unfold stepCost; rfl

/-- Maximum single-step taxed cost `c_i^{*,T}` for agent `i` under dynamic scheme `T`. -/
noncomputable def maxTaxedCost (A : ConcurrentArena Φ) (T : DynamicTax A.toArenaStructure)
    (i : A.Agent) : NNReal :=
  let _ := Classical.decEq A.Agent
  let _ := A.fintypeS
  let _ := A.fintypeAgent
  let _ := A.fintypeAc
  Finset.univ.sup fun p : Fin (T.stateCount + 1) × A.S × A.ActionProfile =>
    A.cost p.2.1 p.2.2 i + T.output p.1 p.2.1 p.2.2 i

theorem stepCost_le_maxTaxedCost (A : ConcurrentArena Φ) (T : DynamicTax A.toArenaStructure)
    (i : A.Agent) (ρ : Run A.toArenaStructure) (v : ℕ) :
    stepCost A T i ρ v ≤ maxTaxedCost A T i := by
  let _ := Classical.decEq A.Agent
  let _ := A.fintypeS
  let _ := A.fintypeAgent
  let _ := A.fintypeAc
  exact Finset.le_sup
    (f := fun p : Fin (T.stateCount + 1) × A.S × A.ActionProfile =>
      A.cost p.2.1 p.2.2 i + T.output p.1 p.2.1 p.2.2 i)
    (Finset.mem_univ (T.runState ρ v, ρ.states v, ρ.actions v))

/-- Limit-average cost `𝒞_i^T(ρ)` incurred by agent `i` on run `ρ` under dynamic taxation
scheme `T` (`main.tex:365-370`). -/
noncomputable def runCost (A : ConcurrentArena Φ) (T : DynamicTax A.toArenaStructure)
    (i : A.Agent) (ρ : Run A.toArenaStructure) : ℝ :=
  cesaroLiminf fun v => (stepCost A T i ρ v : ℝ)

theorem runCost_eq (A : ConcurrentArena Φ) (T : DynamicTax A.toArenaStructure)
    (i : A.Agent) (ρ : Run A.toArenaStructure) :
    runCost A T i ρ = cesaroLiminf fun v => (stepCost A T i ρ v : ℝ) := by
  unfold runCost; rfl

theorem runCost_bounds (A : ConcurrentArena Φ) (T : DynamicTax A.toArenaStructure)
    (i : A.Agent) (ρ : Run A.toArenaStructure) :
    0 ≤ runCost A T i ρ ∧ runCost A T i ρ ≤ (maxTaxedCost A T i : ℝ) :=
  cesaroLiminf_bounds (fun v => (stepCost A T i ρ v).coe_nonneg)
    (fun v => by exact_mod_cast stepCost_le_maxTaxedCost A T i ρ v)

@[simp]
theorem ofStatic_stepCost (A : ConcurrentArena Φ) (τ : StaticTax A.toArenaStructure)
    (i : A.Agent) (ρ : Run A.toArenaStructure) (v : ℕ) :
    stepCost A (ofStatic τ) i ρ v =
      A.cost (ρ.states v) (ρ.actions v) i + τ (ρ.states v) (ρ.actions v) i := by
  unfold ofStatic stepCost inducedTax; rfl

@[simp]
theorem zero_stepCost (A : ConcurrentArena Φ) (i : A.Agent)
    (ρ : Run A.toArenaStructure) (v : ℕ) :
    stepCost A (zero A.toArenaStructure) i ρ v = A.cost (ρ.states v) (ρ.actions v) i := by
  simp [zero, ofStatic_stepCost]

end DynamicTax

namespace ConcurrentGame

variable {Φ : Type*}

/-- Cost-free game `𝒢⁰` with identically zero costs (`main.tex:340`). -/
abbrev costFree (G : ConcurrentGame Φ) : ConcurrentGame Φ :=
  { toArenaStructure := G.toArenaStructure
    cost := fun _ _ _ => 0
    goal := G.goal }

/-- Game `𝒢^τ` obtained by applying static taxation scheme `τ` (`main.tex:357`). -/
abbrev withStaticTax (G : ConcurrentGame Φ) (τ : StaticTax G.toArenaStructure) :
    ConcurrentGame Φ :=
  { G.toArenaStructure with
    cost := fun s α i => G.cost s α i + τ s α i
    goal := G.goal }

/-- Set of winners `W(σ) = { i ∈ 𝒩 | ρ(σ) ⊨ γ_i }` (`main.tex:306`). -/
def winners (G : ConcurrentGame Φ) (σ : StrategyProfile G.toArenaStructure) : Set G.Agent :=
  { i | (runOf G.toArenaStructure σ).Satisfies (G.goal i) }

theorem mem_winners_iff (G : ConcurrentGame Φ) (σ : StrategyProfile G.toArenaStructure)
    (i : G.Agent) :
    i ∈ G.winners σ ↔ (runOf G.toArenaStructure σ).Satisfies (G.goal i) := by
  unfold winners; rfl

/-- Utility `u_i^T(ρ)` of agent `i` for run `ρ` under dynamic taxation scheme `T`
(`main.tex:309-314, 357`). -/
noncomputable def utility (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure)
    (i : G.Agent) (ρ : Run G.toArenaStructure) : ℝ :=
  let _ := Classical.dec (ρ.Satisfies (G.goal i))
  if ρ.Satisfies (G.goal i) then
    1 + (DynamicTax.maxTaxedCost G.toConcurrentArena T i : ℝ) -
      DynamicTax.runCost G.toConcurrentArena T i ρ
  else
    -(DynamicTax.runCost G.toConcurrentArena T i ρ)

/-- Weak preference `ρ₁ ⪰_i^T ρ₂` iff `u_i^T(ρ₁) ≥ u_i^T(ρ₂)` (`main.tex:317, 357`). -/
def PrefEq (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure) (i : G.Agent)
    (ρ₁ ρ₂ : Run G.toArenaStructure) : Prop :=
  G.utility T i ρ₁ ≥ G.utility T i ρ₂

/-- Strict preference `ρ₁ ≻_i^T ρ₂` iff `u_i^T(ρ₁) > u_i^T(ρ₂)` (`main.tex:317, 357`). -/
def Pref (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure) (i : G.Agent)
    (ρ₁ ρ₂ : Run G.toArenaStructure) : Prop :=
  G.utility T i ρ₁ > G.utility T i ρ₂

theorem pref_iff_utility_gt (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure)
    (i : G.Agent) (ρ₁ ρ₂ : Run G.toArenaStructure) :
    G.Pref T i ρ₁ ρ₂ ↔ G.utility T i ρ₁ > G.utility T i ρ₂ := by
  unfold Pref; rfl

/-- Lexicographic characterization of strict preference `ρ₁ ≻_i^T ρ₂`: either `ρ₁` satisfies `γ_i`
while `ρ₂` does not, or both have equal goal satisfaction and `𝒞_i^T(ρ₁) < 𝒞_i^T(ρ₂)`. -/
theorem pref_iff (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure) (i : G.Agent)
    (ρ₁ ρ₂ : Run G.toArenaStructure) :
    G.Pref T i ρ₁ ρ₂ ↔
      (ρ₁.Satisfies (G.goal i) ∧ ¬ ρ₂.Satisfies (G.goal i)) ∨
      ((ρ₁.Satisfies (G.goal i) ↔ ρ₂.Satisfies (G.goal i)) ∧
        DynamicTax.runCost G.toConcurrentArena T i ρ₁ <
          DynamicTax.runCost G.toConcurrentArena T i ρ₂) := by
  have hb₁ := DynamicTax.runCost_bounds G.toConcurrentArena T i ρ₁
  have hb₂ := DynamicTax.runCost_bounds G.toConcurrentArena T i ρ₂
  unfold Pref utility
  by_cases h₁ : ρ₁.Satisfies (G.goal i) <;> by_cases h₂ : ρ₂.Satisfies (G.goal i) <;>
    simp only [h₁, h₂, ↓reduceIte, gt_iff_lt, not_true_eq_false, not_false_eq_true, and_true,
      and_false, false_and, true_and, true_iff, false_iff, or_false, false_or]
  · constructor <;> intro h <;> linarith
  · constructor
    · intro _; trivial
    · intro _; linarith
  · constructor
    · intro h; linarith
    · intro h; exact h.elim
  · constructor <;> intro h <;> linarith

/-- In the cost-free game `𝒢⁰` (under zero tax), strict preference is purely goal satisfaction. -/
theorem pref_costFree_iff (G : ConcurrentGame Φ) (i : G.Agent)
    (ρ₁ ρ₂ : Run G.toArenaStructure) :
    G.costFree.Pref (DynamicTax.zero G.toArenaStructure) i ρ₁ ρ₂ ↔
      ρ₁.Satisfies (G.goal i) ∧ ¬ ρ₂.Satisfies (G.goal i) := by
  have hzero : ∀ ρ : Run G.toArenaStructure,
      DynamicTax.runCost G.costFree.toConcurrentArena (DynamicTax.zero G.toArenaStructure) i ρ =
        0 := by
    intro ρ
    unfold DynamicTax.runCost
    have hst : ∀ v, (DynamicTax.stepCost G.costFree.toConcurrentArena
        (DynamicTax.zero G.toArenaStructure) i ρ v : ℝ) = 0 := by
      intro v
      have h0 : DynamicTax.stepCost G.costFree.toConcurrentArena
          (DynamicTax.zero G.costFree.toArenaStructure) i ρ v = 0 := by
        rw [DynamicTax.zero_stepCost]
      exact_mod_cast h0
    simp_rw [hst]
    exact cesaroLiminf_const 0
  have hpref := G.costFree.pref_iff (DynamicTax.zero G.costFree.toArenaStructure) i ρ₁ ρ₂
  change G.costFree.Pref (DynamicTax.zero G.costFree.toArenaStructure) i ρ₁ ρ₂ ↔ _
  rw [hpref]
  simp only [hzero, lt_self_iff_false, and_false, or_false]

/-- Set of pure-strategy Nash equilibria `NE(𝒢^T)` under dynamic taxation scheme `T`
(`main.tex:337-338`). -/
def NashEq (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure) :
    Set (StrategyProfile G.toArenaStructure) :=
  { σ | ∀ (i : G.Agent) (σi' : Strategy G.toArenaStructure i),
      ¬ G.Pref T i (runOf G.toArenaStructure (updateProfile σ i σi'))
          (runOf G.toArenaStructure σ) }

theorem mem_nashEq_iff (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure)
    (σ : StrategyProfile G.toArenaStructure) :
    σ ∈ G.NashEq T ↔
      ∀ (i : G.Agent) (σi' : Strategy G.toArenaStructure i),
        ¬ G.Pref T i (runOf G.toArenaStructure (updateProfile σ i σi'))
            (runOf G.toArenaStructure σ) := by
  unfold NashEq; rfl

/-- Set of Nash equilibria `NE_φ(𝒢^T)` whose run satisfies `φ` (`main.tex:339`). -/
def NashEqGoal (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure) (φ : LTL Φ) :
    Set (StrategyProfile G.toArenaStructure) :=
  { σ ∈ G.NashEq T | (runOf G.toArenaStructure σ).Satisfies φ }

theorem mem_nashEqGoal_iff (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure) (φ : LTL Φ)
    (σ : StrategyProfile G.toArenaStructure) :
    σ ∈ G.NashEqGoal T φ ↔ σ ∈ G.NashEq T ∧ (runOf G.toArenaStructure σ).Satisfies φ := by
  unfold NashEqGoal; rfl

/-- Nash equilibria `NE(𝒢⁰)` of the cost-free game (`main.tex:340`). -/
def NashEqCostFree (G : ConcurrentGame Φ) : Set (StrategyProfile G.toArenaStructure) :=
  G.costFree.NashEq (DynamicTax.zero G.toArenaStructure)

/-- Goal-satisfying Nash equilibria `NE_φ(𝒢⁰)` of the cost-free game (`main.tex:340`). -/
def NashEqCostFreeGoal (G : ConcurrentGame Φ) (φ : LTL Φ) :
    Set (StrategyProfile G.toArenaStructure) :=
  { σ ∈ G.NashEqCostFree | (runOf G.toArenaStructure σ).Satisfies φ }

theorem mem_nashEqCostFreeGoal_iff (G : ConcurrentGame Φ) (φ : LTL Φ)
    (σ : StrategyProfile G.toArenaStructure) :
    σ ∈ G.NashEqCostFreeGoal φ ↔
      σ ∈ G.NashEqCostFree ∧ (runOf G.toArenaStructure σ).Satisfies φ := by
  unfold NashEqCostFreeGoal; rfl

theorem mem_nashEqCostFree_iff (G : ConcurrentGame Φ)
    (σ : StrategyProfile G.toArenaStructure) :
    σ ∈ G.NashEqCostFree ↔
      ∀ (i : G.Agent) (σi' : Strategy G.toArenaStructure i),
        (runOf G.toArenaStructure (updateProfile σ i σi')).Satisfies (G.goal i) →
        (runOf G.toArenaStructure σ).Satisfies (G.goal i) := by
  change (∀ (i : G.Agent) (σi' : Strategy G.toArenaStructure i),
    ¬ G.costFree.Pref (DynamicTax.zero G.toArenaStructure) i
        (runOf G.toArenaStructure (updateProfile σ i σi'))
        (runOf G.toArenaStructure σ)) ↔ _
  constructor
  · intro h i σi' hdev
    by_contra hnot
    exact h i σi' ((pref_costFree_iff G i _ _).mpr ⟨hdev, hnot⟩)
  · intro h i σi' hpref
    obtain ⟨hdev, hnot⟩ := (pref_costFree_iff G i _ _).mp hpref
    exact hnot (h i σi' hdev)

/-- Static taxation scheme `τ_flat` flattening all costs to constant `c_i^*` (`main.tex:403`). -/
noncomputable def flatStaticTax (G : ConcurrentGame Φ) : StaticTax G.toArenaStructure :=
  fun s α i => G.maxCost i - G.cost s α i

/-- Fundamental inclusion `NE(𝒢^T) ⊆ NE(𝒢⁰)` for every dynamic taxation scheme `T`
(`main.tex:403`). -/
theorem nashEq_subset_costFree (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure) :
    G.NashEq T ⊆ G.NashEqCostFree := by
  intro σ hσ
  rw [mem_nashEqCostFree_iff]
  intro i σi' hdev
  by_contra hnot
  exact hσ i σi' ((G.pref_iff T i _ _).mpr (Or.inl ⟨hdev, hnot⟩))

/-- Flattening all costs via `flatStaticTax` recovers `NE(𝒢^τ) = NE(𝒢⁰)` (`main.tex:403, 503`). -/
theorem nashEq_flatStaticTax (G : ConcurrentGame Φ) :
    G.NashEq (DynamicTax.ofStatic G.flatStaticTax) = G.NashEqCostFree := by
  have hcost : ∀ i (ρ : Run G.toArenaStructure),
      DynamicTax.runCost G.toConcurrentArena (DynamicTax.ofStatic G.flatStaticTax) i ρ =
        (G.maxCost i : ℝ) := by
    intro i ρ
    unfold DynamicTax.runCost
    have hstep : ∀ v, (DynamicTax.stepCost G.toConcurrentArena
        (DynamicTax.ofStatic G.flatStaticTax) i ρ v : ℝ) = (G.maxCost i : ℝ) := by
      intro v
      rw [DynamicTax.ofStatic_stepCost]
      unfold flatStaticTax
      have hle := G.cost_le_maxCost (ρ.states v) (ρ.actions v) i
      exact_mod_cast add_tsub_cancel_of_le hle
    simp_rw [hstep]
    exact cesaroLiminf_const _
  ext σ
  constructor
  · exact fun h => G.nashEq_subset_costFree _ h
  · intro hσ i σi' hpref
    rw [G.pref_iff, hcost, hcost] at hpref
    rcases hpref with ⟨hdev, hnot⟩ | ⟨_, hlt⟩
    · exact hnot ((G.mem_nashEqCostFree_iff σ).mp hσ i σi' hdev)
    · exact lt_irrefl _ hlt

/-- Set `ENI(𝒢, Υ)` of dynamic taxation schemes that E-Nash implement `Υ` (`main.tex:386-388`). -/
def ENI (G : ConcurrentGame Φ) (Υ : LTL Φ) : Set (DynamicTax G.toArenaStructure) :=
  { T | (G.NashEqGoal T Υ).Nonempty }

/-- Set of static taxation schemes that E-Nash implement `Υ` (`main.tex:399`). -/
def StaticENI (G : ConcurrentGame Φ) (Υ : LTL Φ) : Set (StaticTax G.toArenaStructure) :=
  { τ | (G.NashEqGoal (DynamicTax.ofStatic τ) Υ).Nonempty }

/-- Set `ANI(𝒢, Υ)` of dynamic taxation schemes that A-Nash implement `Υ` (`main.tex:412-415`). -/
def ANI (G : ConcurrentGame Φ) (Υ : LTL Φ) : Set (DynamicTax G.toArenaStructure) :=
  { T | G.NashEq T = G.NashEqGoal T Υ ∧ (G.NashEqGoal T Υ).Nonempty }

/-- Set of static taxation schemes that A-Nash implement `Υ` (`main.tex:472`). -/
def StaticANI (G : ConcurrentGame Φ) (Υ : LTL Φ) : Set (StaticTax G.toArenaStructure) :=
  { τ | G.NashEq (DynamicTax.ofStatic τ) = G.NashEqGoal (DynamicTax.ofStatic τ) Υ ∧
        (G.NashEqGoal (DynamicTax.ofStatic τ) Υ).Nonempty }

theorem mem_ANI_iff (G : ConcurrentGame Φ) (Υ : LTL Φ) (T : DynamicTax G.toArenaStructure) :
    T ∈ G.ANI Υ ↔
      (G.NashEq T).Nonempty ∧ ∀ σ ∈ G.NashEq T, (runOf G.toArenaStructure σ).Satisfies Υ := by
  constructor
  · rintro ⟨heq, ⟨σ, hσ⟩⟩
    refine ⟨⟨σ, hσ.1⟩, fun τ hτ => ?_⟩
    rw [heq] at hτ
    exact hτ.2
  · rintro ⟨⟨σ, hσ⟩, hall⟩
    refine ⟨?_, ⟨σ, hσ, hall σ hσ⟩⟩
    ext τ
    exact ⟨fun h => ⟨h, hall τ h⟩, fun h => h.1⟩

theorem mem_StaticANI_iff (G : ConcurrentGame Φ) (Υ : LTL Φ) (τ : StaticTax G.toArenaStructure) :
    τ ∈ G.StaticANI Υ ↔
      (G.NashEq (DynamicTax.ofStatic τ)).Nonempty ∧
        ∀ σ ∈ G.NashEq (DynamicTax.ofStatic τ), (runOf G.toArenaStructure σ).Satisfies Υ :=
  G.mem_ANI_iff Υ (DynamicTax.ofStatic τ)

theorem mem_ENI_iff (G : ConcurrentGame Φ) (Υ : LTL Φ) (T : DynamicTax G.toArenaStructure) :
    T ∈ G.ENI Υ ↔ (G.NashEqGoal T Υ).Nonempty := by
  unfold ENI; rfl

theorem mem_StaticENI_iff (G : ConcurrentGame Φ) (Υ : LTL Φ) (τ : StaticTax G.toArenaStructure) :
    τ ∈ G.StaticENI Υ ↔ (G.NashEqGoal (DynamicTax.ofStatic τ) Υ).Nonempty := by
  unfold StaticENI; rfl

/-- E-Nash implementability (under dynamic or static taxation schemes) is equivalent to the
existence of a `Υ`-satisfying Nash equilibrium in the cost-free game `𝒢⁰` (`main.tex:403-405`). -/
theorem eni_nonempty_iff_costFree (G : ConcurrentGame Φ) (Υ : LTL Φ) :
    ((G.ENI Υ).Nonempty ↔ (G.NashEqCostFreeGoal Υ).Nonempty) ∧
    ((G.StaticENI Υ).Nonempty ↔ (G.NashEqCostFreeGoal Υ).Nonempty) := by
  have h1 : (G.StaticENI Υ).Nonempty → (G.ENI Υ).Nonempty := by
    rintro ⟨τ, hτ⟩
    exact ⟨DynamicTax.ofStatic τ, hτ⟩
  have h2 : (G.ENI Υ).Nonempty → (G.NashEqCostFreeGoal Υ).Nonempty := by
    rintro ⟨T, σ, hσne, hσΥ⟩
    exact ⟨σ, G.nashEq_subset_costFree T hσne, hσΥ⟩
  have h3 : (G.NashEqCostFreeGoal Υ).Nonempty → (G.StaticENI Υ).Nonempty := by
    rintro ⟨σ, hσne, hσΥ⟩
    refine ⟨G.flatStaticTax, σ, ?_, hσΥ⟩
    rw [G.nashEq_flatStaticTax]
    exact hσne
  exact ⟨⟨h2, fun h => h1 (h3 h)⟩, ⟨fun h => h2 (h1 h), h3⟩⟩

end ConcurrentGame

end Papers.arxiv_2307_05076
