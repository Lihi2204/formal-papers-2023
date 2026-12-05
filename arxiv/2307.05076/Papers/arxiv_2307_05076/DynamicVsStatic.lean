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

public import Papers.arxiv_2307_05076.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic vs. Static Taxation Schemes (Proposition 1)

Formalizes Proposition 1 (`observation:dynamic>static`, `main.tex:471-473` and
`main.tex:537-546`) using the two-agent concurrent game in Figure 2(a) (`main.tex:424-446`) and
the three-state dynamic taxation scheme in Figure 2(b) (`main.tex:447-465`).

## Main definitions

* `Papers.arxiv_2307_05076.PropVar₂`, `Papers.arxiv_2307_05076.SepState`: Boolean vocabulary
  `{p, q}` and arena state space `{s₀, s₁, s₂, s₃}` of Figure 2(a).
* `Papers.arxiv_2307_05076.sepGame`, `Papers.arxiv_2307_05076.sepGoal`: the concurrent game
  `𝒢` with goals `γ₁ = γ₂ = G F p` and principal's goal `Υ = G (p ↔ q)`.
* `Papers.arxiv_2307_05076.sepDynamicTax`: the three-state dynamic taxation scheme `T` of
  Figure 2(b).

## Main results

* `Papers.arxiv_2307_05076.sepDynamicTax_mem_ANI`: `T ∈ ANI(𝒢, Υ)`.
* `Papers.arxiv_2307_05076.sepGame_staticANI_eq_empty`: no static taxation scheme A-Nash
  implements `Υ` in `𝒢`.
* `Papers.arxiv_2307_05076.exists_ani_not_static_ani`: Proposition 1
  (`observation:dynamic>static`).
-/

public section

namespace Papers.arxiv_2307_05076

/-- Vocabulary `{p, q}` for the Figure 2(a) separation witness (`main.tex:429-432`). -/
inductive PropVar₂ : Type
  | p : PropVar₂
  | q : PropVar₂
  deriving DecidableEq

/-- Four arena states `{s₀, s₁, s₂, s₃}` of Figure 2(a) (`main.tex:429-432`). -/
inductive SepState : Type
  | s0 : SepState
  | s1 : SepState
  | s2 : SepState
  | s3 : SepState
  deriving DecidableEq

instance instFintypePropVar₂ : Fintype PropVar₂ where
  elems := {.p, .q}
  complete := fun x => by cases x <;> simp

instance instFintypeSepState : Fintype SepState where
  elems := {.s0, .s1, .s2, .s3}
  complete := fun x => by cases x <;> simp

/-- Transition function of Figure 2(a): from `s₀`, `(a, c) = (0, 0) ↦ s₂`, `(a, d) = (0, 1) ↦ s₁`,
`(b, c) = (1, 0) ↦ s₁`, `(b, d) = (1, 1) ↦ s₃`; from `s₁, s₂, s₃`, every profile returns to
`s₀` (`main.tex:434-441`). -/
def sepTrans (s : SepState) (α : Fin 2 → Fin 2) : SepState :=
  match s with
  | .s0 =>
    if α 0 = 0 then
      if α 1 = 0 then .s2 else .s1
    else
      if α 1 = 0 then .s1 else .s3
  | .s1 | .s2 | .s3 => .s0

/-- Cost function of Figure 2(a) (`main.tex:434-441`). -/
def sepCost (s : SepState) (α : Fin 2 → Fin 2) (i : Fin 2) : NNReal :=
  match s with
  | .s0 =>
    if α 0 = 0 then
      if α 1 = 0 then 0
      else if i = 0 then 2 else 0
    else
      if α 1 = 0 then (if i = 0 then 0 else 2)
      else 2
  | .s1 | .s2 | .s3 => 0

/-- State labelling of Figure 2(a): `ℒ(s₀) = ∅`, `ℒ(s₁) = {p, q}`, `ℒ(s₂) = {p}`, `ℒ(s₃) = {q}`
(`main.tex:429-432`). -/
def sepLabel : SepState → Set PropVar₂
  | .s0 => ∅
  | .s1 => {.p, .q}
  | .s2 => {.p}
  | .s3 => {.q}

/-- The two-agent concurrent game `𝒢` of Figure 2(a) with goals `γ₁ = γ₂ = G F p`
(`main.tex:466`). -/
abbrev sepGame : ConcurrentGame PropVar₂ where
  S := SepState
  fintypeS := instFintypeSepState
  nonemptyS := ⟨.s0⟩
  Agent := Fin 2
  fintypeAgent := inferInstance
  Ac := fun _ => Fin 2
  fintypeAc := fun _ => inferInstance
  nonemptyAc := fun _ => ⟨0⟩
  trans := sepTrans
  cost := sepCost
  label := sepLabel
  s₀ := .s0
  goal := fun _ => LTL.always (LTL.eventually (.var .p))

/-- Principal's LTL objective `Υ = G (p ↔ q)` (`main.tex:469, 542`). -/
def sepGoal : LTL PropVar₂ :=
  LTL.always (LTL.iff (.var .p) (.var .q))

/-- Three-state dynamic taxation scheme `T` of Figure 2(b) (`main.tex:450-460`). State `0` is
`q_T^0`, state `1` is `q_T^1`, and state `2` is the absorbing penalty state `q_T^2` imposing tax
`(3, 3)` everywhere. -/
abbrev sepDynamicTax : DynamicTax sepGame.toArenaStructure where
  stateCount := 2
  next := fun q α =>
    match q.val with
    | 0 => if α 0 ≠ α 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
    | 1 => ⟨0, by omega⟩
    | _ => ⟨2, by omega⟩
  output := fun q _ _ _ => if q.val = 2 then 3 else 0
  init := ⟨0, by omega⟩

/-! ### Structural properties of runs in `sepGame` -/

private theorem sepGame_state_even_odd (ρ : Run sepGame.toArenaStructure) :
    ∀ k, ρ.states (2 * k) = .s0 ∧
      (ρ.states (2 * k + 1) =
        if ρ.actions (2 * k) 0 ≠ ρ.actions (2 * k) 1 then .s1
        else if ρ.actions (2 * k) 0 = 0 then .s2 else .s3) := by
  intro k
  induction k with
  | zero =>
    have h0 : ρ.states 0 = .s0 := ρ.state_zero
    refine ⟨h0, ?_⟩
    rw [ρ.state_succ 0, h0]
    change sepTrans .s0 (ρ.actions 0) = _
    unfold sepTrans
    generalize ρ.actions 0 0 = a0
    generalize ρ.actions 0 1 = a1
    fin_cases a0 <;> fin_cases a1 <;> decide
  | succ k ih =>
    have heven : ρ.states (2 * (k + 1)) = .s0 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ρ.state_succ]
      rcases ih with ⟨_, hodd⟩
      rw [hodd]
      split_ifs <;> rfl
    refine ⟨heven, ?_⟩
    rw [ρ.state_succ (2 * (k + 1)), heven]
    change sepTrans .s0 (ρ.actions (2 * (k + 1))) = _
    unfold sepTrans
    generalize ρ.actions (2 * (k + 1)) 0 = a0
    generalize ρ.actions (2 * (k + 1)) 1 = a1
    fin_cases a0 <;> fin_cases a1 <;> decide

private theorem sepGoal_iff_forall_ne (ρ : Run sepGame.toArenaStructure) :
    ρ.Satisfies sepGoal ↔ ∀ k, ρ.actions (2 * k) 0 ≠ ρ.actions (2 * k) 1 := by
  rw [Run.satisfies_iff]
  unfold sepGoal
  rw [LTL.sat_always_iff]
  simp only [Nat.zero_le, forall_const, LTL.sat_iff, LTL.sat_var, Run.trace_apply]
  constructor
  · intro h k
    have hodd := (sepGame_state_even_odd ρ k).2
    have hstep := h (2 * k + 1)
    change (.p ∈ sepLabel (ρ.states (2 * k + 1)) ↔ .q ∈ sepLabel (ρ.states (2 * k + 1))) at hstep
    rw [hodd] at hstep
    intro heq
    simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hstep
    split_ifs at hstep <;> simp [sepLabel] at hstep
  · intro h t
    change (.p ∈ sepLabel (ρ.states t) ↔ .q ∈ sepLabel (ρ.states t))
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, (sepGame_state_even_odd ρ k).1]
      simp [sepLabel]
    · rw [(sepGame_state_even_odd ρ k).2]
      simp [h k, sepLabel]

private theorem sepDynamicTax_runState_of_good (ρ : Run sepGame.toArenaStructure) {k : ℕ}
    (hgood : ∀ m < k, ρ.actions (2 * m) 0 ≠ ρ.actions (2 * m) 1) :
    sepDynamicTax.runState ρ (2 * k) = (0 : Fin 3) := by
  induction k with
  | zero => simp [sepDynamicTax]
  | succ k ih =>
    have hprev := ih fun m hm => hgood m (by omega)
    have h1 : sepDynamicTax.runState ρ (2 * k + 1) = (1 : Fin 3) := by
      rw [DynamicTax.runState_succ, hprev]
      simp [sepDynamicTax, hgood k (by omega)]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, DynamicTax.runState_succ, h1]
    rfl

private theorem sepDynamicTax_runState_trap (ρ : Run sepGame.toArenaStructure)
    {t : ℕ} (ht : sepDynamicTax.runState ρ t = (2 : Fin 3)) :
    ∀ v ≥ t, sepDynamicTax.runState ρ v = (2 : Fin 3) := by
  intro v hv
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hv
  clear hv
  induction d with
  | zero => exact ht
  | succ d ih =>
    rw [show t + (d + 1) = (t + d) + 1 by omega, DynamicTax.runState_succ, ih]
    rfl

private theorem sepDynamicTax_runCost_ge_three_of_bad (ρ : Run sepGame.toArenaStructure)
    (hbad : ¬ ρ.Satisfies sepGoal) (i : Fin 2) :
    3 ≤ DynamicTax.runCost sepGame.toConcurrentArena sepDynamicTax i ρ := by
  classical
  rw [sepGoal_iff_forall_ne] at hbad
  push Not at hbad
  let k := Nat.find hbad
  have hk : ρ.actions (2 * k) 0 = ρ.actions (2 * k) 1 := Nat.find_spec hbad
  have hlt : ∀ m < k, ρ.actions (2 * m) 0 ≠ ρ.actions (2 * m) 1 :=
    fun m hm => Nat.find_min hbad hm
  have hst2k : sepDynamicTax.runState ρ (2 * k) = (0 : Fin 3) :=
    sepDynamicTax_runState_of_good ρ hlt
  have htrap0 : sepDynamicTax.runState ρ (2 * k + 1) = (2 : Fin 3) := by
    rw [DynamicTax.runState_succ, hst2k]
    simp [sepDynamicTax, hk]
  have htrap : ∀ v ≥ 2 * k + 1, sepDynamicTax.runState ρ v = (2 : Fin 3) :=
    sepDynamicTax_runState_trap ρ htrap0
  have hge3 : ∀ v ≥ 2 * k + 1,
      (3 : ℝ) ≤ (DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax i ρ v : ℝ) := by
    intro v hv
    rw [DynamicTax.stepCost_eq, htrap v hv]
    have htax : sepDynamicTax.output (2 : Fin 3) (ρ.states v) (ρ.actions v) i = 3 := rfl
    rw [htax, NNReal.coe_add, NNReal.coe_ofNat]
    linarith [(sepGame.cost (ρ.states v) (ρ.actions v) i).coe_nonneg]
  rw [DynamicTax.runCost_eq]
  have hle : cesaroLiminf (fun _ => (3 : ℝ)) ≤
      cesaroLiminf fun v =>
        (DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax i ρ v : ℝ) :=
    cesaroLiminf_le_of_eventually
      (M := max 3 (DynamicTax.maxTaxedCost sepGame.toConcurrentArena sepDynamicTax i : ℝ))
      (fun _ => by norm_num) (fun _ => le_max_left _ _)
      (fun v => (DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax i ρ v).coe_nonneg)
      (fun v => (by exact_mod_cast
        DynamicTax.stepCost_le_maxTaxedCost sepGame.toConcurrentArena sepDynamicTax i ρ v :
        (DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax i ρ v : ℝ) ≤ _).trans
          (le_max_right _ _))
      (2 * k + 1) hge3
  rwa [cesaroLiminf_const] at hle

private theorem sepDynamicTax_runCost_le_one_of_good (ρ : Run sepGame.toArenaStructure)
    (hgood : ρ.Satisfies sepGoal) (i : Fin 2) :
    DynamicTax.runCost sepGame.toConcurrentArena sepDynamicTax i ρ ≤ 1 := by
  have hall := (sepGoal_iff_forall_ne ρ).mp hgood
  have hstep : ∀ v, (DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax i ρ v : ℝ) ≤
      if Even v then 2 else 0 := by
    intro v
    rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, ite_eq_left (even_two_mul k), DynamicTax.stepCost_eq,
        sepDynamicTax_runState_of_good ρ (fun m _ => hall m), (sepGame_state_even_odd ρ k).1]
      have htax : sepDynamicTax.output (0 : Fin 3) .s0 (ρ.actions (2 * k)) i = 0 := rfl
      rw [htax, add_zero]
      change (sepCost .s0 (ρ.actions (2 * k)) i : ℝ) ≤ 2
      unfold sepCost
      generalize ρ.actions (2 * k) 0 = a0
      generalize ρ.actions (2 * k) 1 = a1
      fin_cases a0 <;> fin_cases a1 <;> fin_cases i <;> norm_num
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩),
        DynamicTax.stepCost_eq]
      have hst : sepDynamicTax.runState ρ (2 * k + 1) = (1 : Fin 3) := by
        rw [DynamicTax.runState_succ, sepDynamicTax_runState_of_good ρ (fun m _ => hall m)]
        simp [sepDynamicTax, hall k]
      rw [hst]
      have htax : sepDynamicTax.output (1 : Fin 3) (ρ.states (2 * k + 1))
          (ρ.actions (2 * k + 1)) i = 0 := rfl
      rw [htax, add_zero]
      have hodd := (sepGame_state_even_odd ρ k).2
      rw [ite_eq_left (hall k)] at hodd
      rw [hodd]
      change (sepCost .s1 (ρ.actions (2 * k + 1)) i : ℝ) ≤ 0
      simp [sepCost]
  have heven_sum : ∀ m : ℕ,
      ∑ v ∈ Finset.range (2 * m), (if Even v then (2 : ℝ) else 0) = 2 * (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have h1 : Even (2 * m) := even_two_mul m
      have h2 : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      simp only [h1, h2, ↓reduceIte]
      push_cast
      ring
  have hfreq : ∀ t : ℕ, ∃ u ≥ t,
      cesaroAvg (fun v => (DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax i ρ v : ℝ))
        u ≤ 1 := by
    intro t
    refine ⟨2 * (t + 1) - 1, by omega, ?_⟩
    have hidx : 2 * (t + 1) - 1 + 1 = 2 * (t + 1) := by omega
    have hsum : ∑ v ∈ Finset.range (2 * (t + 1)),
        (DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax i ρ v : ℝ) ≤
        2 * ((t + 1 : ℕ) : ℝ) := by
      calc ∑ v ∈ Finset.range (2 * (t + 1)),
            (DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax i ρ v : ℝ)
          ≤ ∑ v ∈ Finset.range (2 * (t + 1)), (if Even v then (2 : ℝ) else 0) :=
            Finset.sum_le_sum fun v _ => hstep v
        _ = 2 * ((t + 1 : ℕ) : ℝ) := heven_sum (t + 1)
    have hpos : (0 : ℝ) < (2 * (t + 1) : ℕ) := by positivity
    rw [cesaroAvg_eq]
    have hcast : (((2 * (t + 1) - 1 : ℕ) : ℝ) + 1) = ((2 * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hidx
    rw [hidx, hcast, div_le_one hpos]
    push_cast at hsum ⊢
    linarith
  rw [DynamicTax.runCost_eq]
  exact cesaroLiminf_le_of_frequently
    (fun v => (DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax i ρ v).coe_nonneg) hfreq

private theorem sepGame_satisfies_goal_of_good (ρ : Run sepGame.toArenaStructure)
    (hgood : ρ.Satisfies sepGoal) (i : Fin 2) :
    ρ.Satisfies (sepGame.goal i) := by
  have hall := (sepGoal_iff_forall_ne ρ).mp hgood
  rw [Run.satisfies_iff]
  change LTL.Sat ρ.trace 0 (LTL.always (LTL.eventually (.var .p)))
  rw [LTL.sat_always_iff]
  intro t _
  rw [LTL.sat_eventually_iff]
  refine ⟨2 * t + 1, by omega, ?_⟩
  simp only [LTL.sat_var, Run.trace_apply]
  have hodd := (sepGame_state_even_odd ρ t).2
  rw [ite_eq_left (hall t)] at hodd
  rw [hodd]
  simp [sepLabel]

/-! ### Part 1: `sepDynamicTax ∈ sepGame.ANI sepGoal` -/

/-- Counter-strategy for agent `0` that tracks agent `1`'s finite-state machine and always plays
the opposite action at even steps, avoiding `s₂`, `s₃`, and the penalty state `q_T^2`. -/
private noncomputable def counterStrat0 (σ₁ : Strategy sepGame.toArenaStructure 1) :
    Strategy sepGame.toArenaStructure 0 :=
  Strategy.ofFintype (Q := Fin (σ₁.stateCount + 1) × Bool)
    (next := fun st α => (σ₁.next st.1 α, !st.2))
    (act := fun st => if st.2 then (if σ₁.act st.1 = 0 then 1 else 0) else 0)
    (init := (σ₁.init, true))

private theorem counterStrat0_good (σ : StrategyProfile sepGame.toArenaStructure) :
    (runOf sepGame.toArenaStructure (updateProfile σ 0 (counterStrat0 (σ 1)))).Satisfies
      sepGoal := by
  let σ' := updateProfile σ 0 (counterStrat0 (σ 1))
  let acts := profileAction σ'
  let f : ℕ → Fin ((σ 1).stateCount + 1) × Bool :=
    Nat.rec ((σ 1).init, true) (fun t st => ((σ 1).next st.1 (acts t), !st.2))
  have hf : ∀ t, f t = ((σ 1).runStateAt acts t, decide (Even t)) := by
    intro t
    induction t with
    | zero => simp [f]
    | succ t ih =>
      have hdec : (!decide (Even t)) = decide (Even (t + 1)) := by
        by_cases he : Even t
        · obtain ⟨k, rfl⟩ := he
          have hodd : ¬ Even (k + k + 1) := Nat.not_even_iff_odd.mpr ⟨k, by omega⟩
          have hev : Even (k + k) := ⟨k, rfl⟩
          simp [hev, hodd]
        · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
          have hev : Even (t + 1) := ⟨k + 1, by omega⟩
          simp [he, hev]
      change ((σ 1).next (f t).1 (acts t), !(f t).2) = _
      rw [ih, Strategy.runStateAt_succ, hdec]
  rw [sepGoal_iff_forall_ne]
  intro k
  simp only [runOf_actions]
  change acts (2 * k) 0 ≠ acts (2 * k) 1
  have h0 : acts (2 * k) 0 =
      (if (σ 1).act ((σ 1).runStateAt acts (2 * k)) = 0 then 1 else 0) := by
    have hact0 := updateProfile_action_self σ 0 (counterStrat0 (σ 1)) (2 * k)
    change acts (2 * k) 0 = _ at hact0
    rw [hact0]
    unfold counterStrat0
    rw [Strategy.ofFintype_act_runStateAt]
    change (if (f (2 * k)).2 then (if (σ 1).act (f (2 * k)).1 = 0 then 1 else 0) else 0) = _
    rw [hf (2 * k)]
    simp
  have h1 : acts (2 * k) 1 = (σ 1).act ((σ 1).runStateAt acts (2 * k)) :=
    updateProfile_action_ne σ (by decide : (1 : Fin 2) ≠ 0) (counterStrat0 (σ 1)) (2 * k)
  rw [h0, h1]
  split_ifs with h
  · simp [h]
  · exact Ne.symm h

/-- Witness Nash equilibrium `σ* = (const 0, const 1)` playing `(a, d) = α₂` at every step. -/
private def sepWitnessProfile : StrategyProfile sepGame.toArenaStructure :=
  fun i => if i = 0 then Strategy.const 0 else Strategy.const 1

private theorem sepWitnessProfile_actions (k : ℕ) :
    (runOf sepGame.toArenaStructure sepWitnessProfile).actions k 0 = 0 ∧
    (runOf sepGame.toArenaStructure sepWitnessProfile).actions k 1 = 1 := by
  constructor
  · rw [runOf_actions, profileAction_apply]
    change (Strategy.const (A := sepGame.toArenaStructure) (i := (0 : Fin 2)) 0).act _ = 0
    exact Strategy.const_act (A := sepGame.toArenaStructure) (i := (0 : Fin 2)) 0 _
  · rw [runOf_actions, profileAction_apply]
    change (Strategy.const (A := sepGame.toArenaStructure) (i := (1 : Fin 2)) 1).act _ = 1
    exact Strategy.const_act (A := sepGame.toArenaStructure) (i := (1 : Fin 2)) 1 _

private theorem sepWitnessProfile_mem_NashEq :
    sepWitnessProfile ∈ sepGame.NashEq sepDynamicTax := by
  have hgood : (runOf sepGame.toArenaStructure sepWitnessProfile).Satisfies sepGoal := by
    rw [sepGoal_iff_forall_ne]
    intro k
    obtain ⟨h0, h1⟩ := sepWitnessProfile_actions (2 * k)
    rw [h0, h1]
    decide
  rw [sepGame.mem_nashEq_iff]
  intro i σi' hpref
  rcases (show i = 0 ∨ i = 1 by
    rcases i with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]) with rfl | rfl
  · let ρ' := runOf sepGame.toArenaStructure (updateProfile sepWitnessProfile 0 σi')
    have hwin : (runOf sepGame.toArenaStructure sepWitnessProfile).Satisfies (sepGame.goal 0) :=
      sepGame_satisfies_goal_of_good _ hgood 0
    have hcost_le : DynamicTax.runCost sepGame.toConcurrentArena sepDynamicTax 0
        (runOf sepGame.toArenaStructure sepWitnessProfile) ≤ 1 :=
      sepDynamicTax_runCost_le_one_of_good _ hgood 0
    rw [sepGame.pref_iff] at hpref
    rcases hpref with ⟨_, hnot⟩ | ⟨_, hlt⟩
    · exact hnot hwin
    · by_cases hgood' : ρ'.Satisfies sepGoal
      · have hact1 : ∀ t, ρ'.actions t 1 = 1 := by
          intro t
          rw [runOf_actions,
            updateProfile_action_ne sepWitnessProfile (by decide : (1 : Fin 2) ≠ 0)]
          change (Strategy.const (A := sepGame.toArenaStructure) (i := (1 : Fin 2)) 1).act _ = 1
          exact Strategy.const_act (A := sepGame.toArenaStructure) (i := (1 : Fin 2)) 1 _
        have hall' := (sepGoal_iff_forall_ne ρ').mp hgood'
        have hact0_even : ∀ k, ρ'.actions (2 * k) 0 = 0 := by
          intro k
          have hne := hall' k
          rw [hact1 (2 * k)] at hne
          generalize ρ'.actions (2 * k) 0 = a0 at hne ⊢
          fin_cases a0
          · rfl
          · exact absurd rfl hne
        have hstep_eq : ∀ v,
            DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax 0 ρ' v =
            DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax 0
              (runOf sepGame.toArenaStructure sepWitnessProfile) v := by
          intro v
          rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [← two_mul, DynamicTax.stepCost_eq, DynamicTax.stepCost_eq,
              sepDynamicTax_runState_of_good ρ' (fun m _ => hall' m),
              sepDynamicTax_runState_of_good _ (fun m _ => (sepGoal_iff_forall_ne _).mp hgood m),
              (sepGame_state_even_odd ρ' k).1, (sepGame_state_even_odd _ k).1]
            have ha : ρ'.actions (2 * k) =
                (runOf sepGame.toArenaStructure sepWitnessProfile).actions (2 * k) := by
              funext j
              rcases (show j = 0 ∨ j = 1 by
                rcases j with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]) with
                rfl | rfl
              · rw [hact0_even k, (sepWitnessProfile_actions (2 * k)).1]
              · rw [hact1 (2 * k), (sepWitnessProfile_actions (2 * k)).2]
            rw [ha]
          · rw [DynamicTax.stepCost_eq, DynamicTax.stepCost_eq]
            have hst' : sepDynamicTax.runState ρ' (2 * k + 1) = (1 : Fin 3) := by
              rw [DynamicTax.runState_succ, sepDynamicTax_runState_of_good ρ' (fun m _ => hall' m)]
              simp [sepDynamicTax, hall' k]
            have hst : sepDynamicTax.runState
                (runOf sepGame.toArenaStructure sepWitnessProfile) (2 * k + 1) = (1 : Fin 3) := by
              rw [DynamicTax.runState_succ,
                sepDynamicTax_runState_of_good _ (fun m _ => (sepGoal_iff_forall_ne _).mp hgood m)]
              have hne := (sepGoal_iff_forall_ne _).mp hgood k
              change (if _ then (1 : Fin 3) else 2) = 1
              exact ite_eq_left hne
            rw [hst', hst]
            have hodd' := (sepGame_state_even_odd ρ' k).2
            rw [ite_eq_left (hall' k)] at hodd'
            have hodd := (sepGame_state_even_odd
              (runOf sepGame.toArenaStructure sepWitnessProfile) k).2
            rw [ite_eq_left ((sepGoal_iff_forall_ne _).mp hgood k)] at hodd
            rw [hodd', hodd]
            simp [sepCost]
        have hcost_eq : DynamicTax.runCost sepGame.toConcurrentArena sepDynamicTax 0 ρ' =
            DynamicTax.runCost sepGame.toConcurrentArena sepDynamicTax 0
              (runOf sepGame.toArenaStructure sepWitnessProfile) := by
          rw [DynamicTax.runCost_eq, DynamicTax.runCost_eq]
          simp_rw [hstep_eq]
        exact lt_irrefl _ (hcost_eq ▸ hlt)
      · have hge3 := sepDynamicTax_runCost_ge_three_of_bad ρ' hgood' 0
        linarith
  · have hwin : (runOf sepGame.toArenaStructure sepWitnessProfile).Satisfies (sepGame.goal 1) :=
      sepGame_satisfies_goal_of_good _ hgood 1
    have hcost0 : DynamicTax.runCost sepGame.toConcurrentArena sepDynamicTax 1
        (runOf sepGame.toArenaStructure sepWitnessProfile) = 0 := by
      rw [DynamicTax.runCost_eq]
      have hzero : ∀ v, (DynamicTax.stepCost sepGame.toConcurrentArena sepDynamicTax 1
          (runOf sepGame.toArenaStructure sepWitnessProfile) v : ℝ) = 0 := by
        intro v
        rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [← two_mul, DynamicTax.stepCost_eq,
            sepDynamicTax_runState_of_good _ (fun m _ => (sepGoal_iff_forall_ne _).mp hgood m),
            (sepGame_state_even_odd _ k).1]
          have htax : sepDynamicTax.output (0 : Fin 3) .s0
              ((runOf sepGame.toArenaStructure sepWitnessProfile).actions (2 * k)) 1 = 0 := rfl
          rw [htax, add_zero]
          change (sepCost .s0 _ 1 : ℝ) = 0
          obtain ⟨h0, h1⟩ := sepWitnessProfile_actions (2 * k)
          simp [sepCost, h0, h1]
        · rw [DynamicTax.stepCost_eq]
          have hst : sepDynamicTax.runState
              (runOf sepGame.toArenaStructure sepWitnessProfile) (2 * k + 1) = (1 : Fin 3) := by
            rw [DynamicTax.runState_succ,
              sepDynamicTax_runState_of_good _ (fun m _ => (sepGoal_iff_forall_ne _).mp hgood m)]
            have hne := (sepGoal_iff_forall_ne _).mp hgood k
            change (if _ then (1 : Fin 3) else 2) = 1
            exact ite_eq_left hne
          rw [hst]
          have htax : sepDynamicTax.output (1 : Fin 3)
              ((runOf sepGame.toArenaStructure sepWitnessProfile).states (2 * k + 1))
              ((runOf sepGame.toArenaStructure sepWitnessProfile).actions (2 * k + 1)) 1 = 0 := rfl
          rw [htax, add_zero]
          have hodd := (sepGame_state_even_odd
            (runOf sepGame.toArenaStructure sepWitnessProfile) k).2
          rw [ite_eq_left ((sepGoal_iff_forall_ne _).mp hgood k)] at hodd
          rw [hodd]
          simp [sepCost]
      simp_rw [hzero]
      exact cesaroLiminf_const 0
    rw [sepGame.pref_iff] at hpref
    rcases hpref with ⟨_, hnot⟩ | ⟨_, hlt⟩
    · exact hnot hwin
    · linarith [(DynamicTax.runCost_bounds sepGame.toConcurrentArena sepDynamicTax 1
        (runOf sepGame.toArenaStructure (updateProfile sepWitnessProfile 1 σi'))).1]

/-- The dynamic taxation scheme `sepDynamicTax` of Figure 2(b) A-Nash implements `sepGoal` in
`sepGame` (`main.tex:545`). -/
theorem sepDynamicTax_mem_ANI : sepDynamicTax ∈ sepGame.ANI sepGoal := by
  rw [sepGame.mem_ANI_iff]
  refine ⟨⟨sepWitnessProfile, sepWitnessProfile_mem_NashEq⟩, fun σ hσ => ?_⟩
  by_contra hbad
  have hge3 := sepDynamicTax_runCost_ge_three_of_bad _ hbad 0
  let σ₀' := counterStrat0 (σ 1)
  have hgood' := counterStrat0_good σ
  have hwin' := sepGame_satisfies_goal_of_good _ hgood' 0
  have hle1 := sepDynamicTax_runCost_le_one_of_good _ hgood' 0
  have hpref : sepGame.Pref sepDynamicTax 0
      (runOf sepGame.toArenaStructure (updateProfile σ 0 σ₀'))
      (runOf sepGame.toArenaStructure σ) := by
    rw [sepGame.pref_iff]
    by_cases hwin : (runOf sepGame.toArenaStructure σ).Satisfies (sepGame.goal 0)
    · exact Or.inr ⟨⟨fun _ => hwin, fun _ => hwin'⟩, by linarith⟩
    · exact Or.inl ⟨hwin', hwin⟩
  exact (sepGame.mem_nashEq_iff sepDynamicTax σ).mp hσ 0 σ₀' hpref

/-! ### Part 2: No static taxation scheme A-Nash implements `sepGoal` in `sepGame` -/

/-- Prepend two steps playing action `0` (ignoring the first two action profiles) to a strategy
`σᵢ`, then run `σᵢ` from its initial state. -/
private abbrev prependTwo {i : Fin 2} (σi : Strategy sepGame.toArenaStructure i) :
    Strategy sepGame.toArenaStructure i where
  stateCount := σi.stateCount + 2
  next := fun q α =>
    if h0 : q.val = 0 then ⟨1, by omega⟩
    else if h1 : q.val = 1 then ⟨σi.init.val + 2, by omega⟩
    else ⟨(σi.next ⟨q.val - 2, by omega⟩ α).val + 2, by omega⟩
  act := fun q =>
    if h : q.val < 2 then 0
    else σi.act ⟨q.val - 2, by omega⟩
  init := ⟨0, by omega⟩

/-- Shift a strategy `σi` to start at an arbitrary machine state `q`. -/
private abbrev restartAt {i : Fin 2} (σi : Strategy sepGame.toArenaStructure i)
    (q : Fin (σi.stateCount + 1)) : Strategy sepGame.toArenaStructure i :=
  { σi with init := q }

private theorem prependTwo_runStateAt {i : Fin 2} (σi : Strategy sepGame.toArenaStructure i)
    (acts : ℕ → sepGame.ActionProfile) :
    ∀ t, (prependTwo σi).runStateAt acts (t + 2) =
      ⟨(σi.runStateAt (fun k => acts (k + 2)) t).val + 2, by
        change _ < σi.stateCount + 2 + 1; omega⟩ := by
  intro t
  induction t with
  | zero =>
    simp [Strategy.runStateAt_succ, Strategy.runStateAt_zero, prependTwo]
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, Strategy.runStateAt_succ, ih]
    apply Fin.ext
    simp [prependTwo, Strategy.runStateAt_succ]

private theorem restartAt_runStateAt {i : Fin 2} (σi : Strategy sepGame.toArenaStructure i)
    (acts : ℕ → sepGame.ActionProfile) (d : ℕ) :
    ∀ t, (restartAt σi (σi.runStateAt acts d)).runStateAt (fun k => acts (k + d)) t =
      σi.runStateAt acts (t + d) := by
  intro t
  induction t with
  | zero => simp [restartAt]
  | succ t ih =>
    rw [Strategy.runStateAt_succ, ih, show t + 1 + d = (t + d) + 1 by omega,
      Strategy.runStateAt_succ]

private theorem prependTwo_profile_shift (σ : StrategyProfile sepGame.toArenaStructure) :
    let σ' : StrategyProfile sepGame.toArenaStructure := fun i => prependTwo (σ i)
    (runOf sepGame.toArenaStructure σ').states 1 = .s2 ∧
    ∀ t, (runOf sepGame.toArenaStructure σ').states (t + 2) =
      (runOf sepGame.toArenaStructure σ).states t ∧
      (runOf sepGame.toArenaStructure σ').actions (t + 2) =
        (runOf sepGame.toArenaStructure σ).actions t := by
  intro σ'
  have hact0 : ∀ i : Fin 2, profileAction σ' 0 i = 0 := by
    intro i
    simp [profileAction_apply, σ', prependTwo]
  have hs1 : (runOf sepGame.toArenaStructure σ').states 1 = .s2 := by
    rw [runOf_states_succ, runOf_states_zero]
    change sepTrans .s0 (profileAction σ' 0) = .s2
    unfold sepTrans
    rw [hact0 0, hact0 1]
    rfl
  have hact : ∀ t, profileAction σ' (t + 2) = profileAction σ t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      funext i
      rw [profileAction_eq_runStateAt σ' (t + 2) i, profileAction_eq_runStateAt σ t i]
      change (prependTwo (σ i)).act ((prependTwo (σ i)).runStateAt (profileAction σ') (t + 2)) = _
      rw [prependTwo_runStateAt]
      simp only [show ¬ ((σ i).runStateAt (fun k => profileAction σ' (k + 2)) t).val + 2 < 2 by
        omega, ↓reduceDIte]
      have hst : (σ i).runStateAt (fun k => profileAction σ' (k + 2)) t =
          (σ i).runStateAt (profileAction σ) t := by
        clear * - ih
        induction t with
        | zero => simp
        | succ m ihm =>
          rw [Strategy.runStateAt_succ, Strategy.runStateAt_succ,
            ihm (fun r hr => ih r (by omega)), ih m (by omega)]
      exact congrArg (σ i).act
        (Fin.ext (show ((σ i).runStateAt (fun k => profileAction σ' (k + 2)) t).val + 2 - 2 =
          ((σ i).runStateAt (profileAction σ) t).val by rw [hst]; omega))
  have hs2 : (runOf sepGame.toArenaStructure σ').states 2 = .s0 := by
    rw [runOf_states_succ, hs1]; rfl
  have hstates : ∀ t, (runOf sepGame.toArenaStructure σ').states (t + 2) =
      (runOf sepGame.toArenaStructure σ).states t := by
    intro t
    induction t with
    | zero => rw [Nat.zero_add, runOf_states_zero]; exact hs2
    | succ t ih =>
      have h1 : (runOf sepGame.toArenaStructure σ').states (t + 1 + 2) =
          sepGame.trans ((runOf sepGame.toArenaStructure σ').states (t + 2))
            (profileAction σ' (t + 2)) := by
        rw [show t + 1 + 2 = (t + 2) + 1 by omega, runOf_states_succ]
      rw [h1, ih, hact t, runOf_states_succ]
  exact ⟨hs1, fun t => ⟨hstates t, by simp [hact t]⟩⟩

private theorem prependTwo_dev_shift (σ : StrategyProfile sepGame.toArenaStructure)
    (i : Fin 2) (σi_dev : Strategy sepGame.toArenaStructure i) :
    let σ' : StrategyProfile sepGame.toArenaStructure := fun j => prependTwo (σ j)
    let prof₁ := updateProfile σ' i σi_dev
    let q2 := σi_dev.runStateAt (profileAction prof₁) 2
    let prof₂ := updateProfile σ i (restartAt σi_dev q2)
    ∀ t, (runOf sepGame.toArenaStructure prof₁).states (t + 2) =
        (runOf sepGame.toArenaStructure prof₂).states t ∧
      (runOf sepGame.toArenaStructure prof₁).actions (t + 2) =
        (runOf sepGame.toArenaStructure prof₂).actions t := by
  intro σ' prof₁ q2 prof₂
  have hact : ∀ t, profileAction prof₁ (t + 2) = profileAction prof₂ t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      funext j
      by_cases hji : j = i
      · subst hji
        rw [updateProfile_action_self σ' j σi_dev (t + 2),
          updateProfile_action_self σ j (restartAt σi_dev q2) t]
        have hst : (restartAt σi_dev q2).runStateAt (profileAction prof₂) t =
            σi_dev.runStateAt (profileAction prof₁) (t + 2) := by
          have heq : (restartAt σi_dev q2).runStateAt (profileAction prof₂) t =
              (restartAt σi_dev q2).runStateAt (fun k => profileAction prof₁ (k + 2)) t := by
            induction t with
            | zero => simp
            | succ m ihm =>
              rw [Strategy.runStateAt_succ, Strategy.runStateAt_succ,
                ihm (fun r hr => ih r (by omega)), ih m (by omega)]
          rw [heq]
          exact restartAt_runStateAt σi_dev (profileAction prof₁) 2 t
        rw [hst]
      · rw [updateProfile_action_ne σ' hji σi_dev (t + 2),
          updateProfile_action_ne σ hji (restartAt σi_dev q2) t]
        change (prependTwo (σ j)).act
          ((prependTwo (σ j)).runStateAt (profileAction prof₁) (t + 2)) = _
        rw [prependTwo_runStateAt]
        simp only [show ¬ ((σ j).runStateAt (fun k => profileAction prof₁ (k + 2)) t).val + 2 < 2 by
          omega, ↓reduceDIte]
        have hst : (σ j).runStateAt (fun k => profileAction prof₁ (k + 2)) t =
            (σ j).runStateAt (profileAction prof₂) t := by
          clear * - ih
          induction t with
          | zero => simp
          | succ m ihm =>
            rw [Strategy.runStateAt_succ, Strategy.runStateAt_succ,
              ihm (fun r hr => ih r (by omega)), ih m (by omega)]
        exact congrArg (σ j).act
          (Fin.ext (show ((σ j).runStateAt (fun k => profileAction prof₁ (k + 2)) t).val + 2 - 2 =
            ((σ j).runStateAt (profileAction prof₂) t).val by rw [hst]; omega))
  have hs2 : (runOf sepGame.toArenaStructure prof₁).states 2 = .s0 :=
    (sepGame_state_even_odd (runOf sepGame.toArenaStructure prof₁) 1).1
  have hstates : ∀ t, (runOf sepGame.toArenaStructure prof₁).states (t + 2) =
      (runOf sepGame.toArenaStructure prof₂).states t := by
    intro t
    induction t with
    | zero => rw [Nat.zero_add, runOf_states_zero]; exact hs2
    | succ t ih =>
      have h1 : (runOf sepGame.toArenaStructure prof₁).states (t + 1 + 2) =
          sepGame.trans ((runOf sepGame.toArenaStructure prof₁).states (t + 2))
            (profileAction prof₁ (t + 2)) := by
        rw [show t + 1 + 2 = (t + 2) + 1 by omega, runOf_states_succ]
      rw [h1, ih, hact t, runOf_states_succ]
  exact fun t => ⟨hstates t, by simp [hact t]⟩

/-- No static taxation scheme A-Nash implements `sepGoal` in `sepGame` (`main.tex:543`). -/
theorem sepGame_staticANI_eq_empty : sepGame.StaticANI sepGoal = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro τ hτ
  rw [sepGame.mem_StaticANI_iff] at hτ
  obtain ⟨⟨σ, hσne⟩, hall⟩ := hτ
  let σ' : StrategyProfile sepGame.toArenaStructure := fun i => prependTwo (σ i)
  have hshift := prependTwo_profile_shift σ
  have hnot_goal : ¬ (runOf sepGame.toArenaStructure σ').Satisfies sepGoal := by
    intro hsat
    rw [Run.satisfies_iff] at hsat
    unfold sepGoal at hsat
    rw [LTL.sat_always_iff] at hsat
    have h1 := hsat 1 (Nat.zero_le 1)
    simp only [LTL.sat_iff, LTL.sat_var, Run.trace_apply] at h1
    change (.p ∈ sepLabel ((runOf sepGame.toArenaStructure σ').states 1) ↔
      .q ∈ sepLabel ((runOf sepGame.toArenaStructure σ').states 1)) at h1
    rw [hshift.1] at h1
    simp [sepLabel] at h1
  have hσ'_ne : σ' ∈ sepGame.NashEq (DynamicTax.ofStatic τ) := by
    rw [sepGame.mem_nashEq_iff]
    intro i σi_dev hpref
    let q2 := σi_dev.runStateAt (profileAction (updateProfile σ' i σi_dev)) 2
    let σi_sh := restartAt σi_dev q2
    have hdev_shift := prependTwo_dev_shift σ i σi_dev
    have hgoal_eq1 : (runOf sepGame.toArenaStructure σ').Satisfies (sepGame.goal i) ↔
        (runOf sepGame.toArenaStructure σ).Satisfies (sepGame.goal i) := by
      rw [Run.satisfies_iff, Run.satisfies_iff]
      exact LTL.sat_always_eventually_shift _ _ 2
        (fun t => by rw [Run.trace_apply, Run.trace_apply, (hshift.2 t).1]) (.var PropVar₂.p)
    have hgoal_eq2 :
        (runOf sepGame.toArenaStructure (updateProfile σ' i σi_dev)).Satisfies (sepGame.goal i) ↔
        (runOf sepGame.toArenaStructure (updateProfile σ i σi_sh)).Satisfies (sepGame.goal i) := by
      rw [Run.satisfies_iff, Run.satisfies_iff]
      exact LTL.sat_always_eventually_shift _ _ 2
        (fun t => by rw [Run.trace_apply, Run.trace_apply, (hdev_shift t).1]) (.var PropVar₂.p)
    let Tτ := DynamicTax.ofStatic τ
    have hcost_eq1 :
        DynamicTax.runCost sepGame.toConcurrentArena Tτ i (runOf sepGame.toArenaStructure σ') =
        DynamicTax.runCost sepGame.toConcurrentArena Tτ i (runOf sepGame.toArenaStructure σ) := by
      rw [DynamicTax.runCost_eq, DynamicTax.runCost_eq]
      exact cesaroLiminf_shift (M := (DynamicTax.maxTaxedCost sepGame.toConcurrentArena Tτ i : ℝ)) 2
        (fun v => (DynamicTax.stepCost sepGame.toConcurrentArena Tτ i _ v).coe_nonneg)
        (fun v => by
          exact_mod_cast DynamicTax.stepCost_le_maxTaxedCost sepGame.toConcurrentArena Tτ i _ v)
        (fun v => (DynamicTax.stepCost sepGame.toConcurrentArena Tτ i _ v).coe_nonneg)
        (fun v => by
          exact_mod_cast DynamicTax.stepCost_le_maxTaxedCost sepGame.toConcurrentArena Tτ i _ v)
        (fun v => by
          rw [DynamicTax.ofStatic_stepCost, DynamicTax.ofStatic_stepCost,
            (hshift.2 v).1, (hshift.2 v).2])
    have hcost_eq2 :
        DynamicTax.runCost sepGame.toConcurrentArena Tτ i
          (runOf sepGame.toArenaStructure (updateProfile σ' i σi_dev)) =
        DynamicTax.runCost sepGame.toConcurrentArena Tτ i
          (runOf sepGame.toArenaStructure (updateProfile σ i σi_sh)) := by
      rw [DynamicTax.runCost_eq, DynamicTax.runCost_eq]
      exact cesaroLiminf_shift (M := (DynamicTax.maxTaxedCost sepGame.toConcurrentArena Tτ i : ℝ)) 2
        (fun v => (DynamicTax.stepCost sepGame.toConcurrentArena Tτ i _ v).coe_nonneg)
        (fun v => by
          exact_mod_cast DynamicTax.stepCost_le_maxTaxedCost sepGame.toConcurrentArena Tτ i _ v)
        (fun v => (DynamicTax.stepCost sepGame.toConcurrentArena Tτ i _ v).coe_nonneg)
        (fun v => by
          exact_mod_cast DynamicTax.stepCost_le_maxTaxedCost sepGame.toConcurrentArena Tτ i _ v)
        (fun v => by
          rw [DynamicTax.ofStatic_stepCost, DynamicTax.ofStatic_stepCost,
            (hdev_shift v).1, (hdev_shift v).2])
    have hpref_sh : sepGame.Pref Tτ i
        (runOf sepGame.toArenaStructure (updateProfile σ i σi_sh))
        (runOf sepGame.toArenaStructure σ) := by
      rw [sepGame.pref_iff] at hpref ⊢
      rwa [hgoal_eq1, hgoal_eq2, hcost_eq1, hcost_eq2] at hpref
    exact (sepGame.mem_nashEq_iff Tτ σ).mp hσne i σi_sh hpref_sh
  exact hnot_goal (hall σ' hσ'_ne)

/-- **Proposition 1 (`observation:dynamic>static`, `main.tex:471-473, 537-546`)**: There exists a
concurrent game `𝒢` (over a finite non-empty vocabulary `Φ`) and an LTL goal `Υ` such that
`ANI(𝒢, Υ) ≠ ∅`, whereas no static taxation scheme A-Nash implements `Υ` in `𝒢`. -/
theorem exists_ani_not_static_ani :
    ∃ (Φ : Type) (_ : Fintype Φ) (_ : Nonempty Φ) (G : ConcurrentGame.{0, 0, 0, 0} Φ)
      (Υ : LTL Φ), (G.ANI Υ).Nonempty ∧ G.StaticANI Υ = ∅ :=
  ⟨PropVar₂, instFintypePropVar₂, ⟨.p⟩, sepGame, sepGoal,
    ⟨sepDynamicTax, sepDynamicTax_mem_ANI⟩, sepGame_staticANI_eq_empty⟩

end Papers.arxiv_2307_05076
