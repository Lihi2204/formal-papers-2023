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

public import Papers.arxiv_2307_05282.ModelChecking
public import Papers.arxiv_2307_05282.Undecidability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paper Examples, Case-Study Formulas, and Non-Vacuity Witnesses

This module formalizes the concrete examples and application formulas from `arXiv:2307.05282`
together with unconditional non-degenerate joint non-vacuity witnesses for the main theorems:

* **Example 1 (`ex:ssched`, Figure 1, `main.tex:726-833`)**: 4-state MDP `example1MDP`,
  memoryless scheduler `example1Sched p`, and 3-counting stutter-scheduler `example1Stutter`,
  with exact verification of all 7 induced DTMC transition probabilities
  (`example1_inducedDTMC_probs`).
* **Example 2 (`main.tex:895-900`)**: well-formed `AHyperPCTLFormula` (`example2Formula`) and a
  non-degenerate witness MDP satisfying it (`example2_witness_satisfies`).
* **Introductory SSPOD multi-threaded program (`main.tex:477-498, 544-553`)**: parameterized MDP
  `sspodMDP H`, exact `AHyperPCTLFormula` (`sspodFormula`), proof that synchronous HyperPCTL
  SSPOD fails under any non-degenerate probabilistic scheduler `0 < p < 1`
  (`sspod_synchronous_prob`, `sspod_synchronous_fails`), and proof that `(H + 1)`-bounded
  counting stuttering equalizes the final `l = 1` and `l = 2` probabilities for all secret pairs
  (`sspod_asynchronous_equalizes`).
* **Section 4 application formulas (`main.tex:1055-1059, 1090-1098`)**: `acdbFormula` and
  `timingLeakFormula`.
* **Non-degenerate joint non-vacuity witnesses**: explicit multi-state, multi-action witnesses
  for `restricted_modelChecking_mem_ETR`, `alg1_repaired_mem_ETR`, and the PCP reduction
  `solvable_iff_pcpRatMDP_satisfies_hyperPCTL`.
-/

public section

namespace Papers.arxiv_2307_05282

open scoped BigOperators
open Cslib.Logic.RealArithmetic Cslib.Complexity Cslib.PostCorrespondence

/-! ### Private Memoryless / Counting-Stutter Probability Helpers -/

private theorem inducedDTMC_prob_mkMemoryless {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (act : S → Act → ℝ)
    (hnonneg : ∀ s α, 0 ≤ act s α) (hsum : ∀ s, ∑ α, act s α = 1)
    (hdis : ∀ s α, α ∉ M.enabledActions s → act s α = 0)
    (q q' : PUnit.{1}) (s s' : S) :
    (M.inducedDTMC (Scheduler.mkMemoryless.{0} M act hnonneg hsum hdis)).prob (q, s) (q', s') =
      ∑ α : Act, act s α * M.trans s α s' := by
  let σ := Scheduler.mkMemoryless.{0} M act hnonneg hsum hdis
  have h := MDP.inducedDTMC_prob M σ q q' s s'
  refine h.trans ?_
  have hmode : (@Eq σ.Mode q' (σ.modef q s)) := rfl
  rw [ite_eq_left hmode]
  rfl

private theorem stutterInducedDTMC_prob_counting {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (act : S → Act → ℝ)
    (hnonneg : ∀ s α, 0 ≤ act s α) (hsum : ∀ s, ∑ α, act s α = 1)
    (hdis : ∀ s α, α ∉ M.enabledActions s → act s α = 0)
    {m : ℕ} (hm : 0 < m) (c : CountingStutterScheduler M m hm)
    (q q' : PUnit.{1}) (j j' : Fin m) (s s' : S) :
    (M.stutterInducedDTMC (Scheduler.mkMemoryless.{0} M act hnonneg hsum hdis)
        c.toStutterScheduler).prob (q, j, s) (q', j', s') =
      by classical
         exact
           (if s' = s then
              ∑ α : Act, if (if h : j.1 < (c.dur s α).1 then
                  ⟨j.1 + 1, lt_of_le_of_lt h (c.dur s α).2⟩ else (⟨0, hm⟩ : Fin m)) = j'
                then act s α * (if j.1 < (c.dur s α).1 then 1 else 0) else 0
            else 0) +
           (∑ α : Act, if (if h : j.1 < (c.dur s α).1 then
                ⟨j.1 + 1, lt_of_le_of_lt h (c.dur s α).2⟩ else (⟨0, hm⟩ : Fin m)) = j'
              then act s α * (if j.1 < (c.dur s α).1 then 0 else 1) * M.trans s α s' else 0) := by
  classical
  let σ := Scheduler.mkMemoryless.{0} M act hnonneg hsum hdis
  have hbase := MDP.stutterInducedDTMC_prob_add M σ c.toStutterScheduler q q' j j' s s'
  have hst := MDP.stutProb_eq σ c.toStutterScheduler q j j' s
  have hco := MDP.contProb_eq M σ c.toStutterScheduler q j j' s s'
  refine hbase.trans ?_
  rw [hst, hco]
  have hqq : (@Eq σ.Mode q' q) ↔ True := iff_true_intro rfl
  have hqm : (@Eq σ.Mode q' (σ.modef q s)) ↔ True := iff_true_intro rfl
  have hact : ∀ α, σ.act q s α = act s α := fun _ => rfl
  have hcm : ∀ α, (@Eq c.toStutterScheduler.Mode (c.toStutterScheduler.modef j s α) j') ↔
      ((if h : j.1 < (c.dur s α).1 then ⟨j.1 + 1, lt_of_le_of_lt h (c.dur s α).2⟩
        else (⟨0, hm⟩ : Fin m)) = j') := fun _ => Iff.rfl
  have hcs : ∀ α, c.toStutterScheduler.act j s α .stutter =
      if j.1 < (c.dur s α).1 then 1 else 0 := fun α =>
    CountingStutterScheduler.toStutterScheduler_act_stutter c j s α
  have hcp : ∀ α, c.toStutterScheduler.act j s α .proceed =
      if j.1 < (c.dur s α).1 then 0 else 1 := fun α =>
    CountingStutterScheduler.toStutterScheduler_act_proceed c j s α
  simp only [hqq, hqm, true_and, ↓reduceIte, hact, hcm, hcs, hcp]

/-! ### Example 1 (`ex:ssched`, Figure 1, `main.tex:726-833`) -/

/-- The 4-state, 2-action MDP from Example 1 / Figure 1 (`main.tex:728-776`):
`s₀ = 0`, `s₁ = 1`, `s₂ = 2`, `s₃ = 3`; actions `α = false`, `β = true`.
At `s₀`, `α` transitions uniformly (`1/2, 1/2`) to `s₁, s₂` and `β` transitions w.p. `1` to `s₃`. -/
noncomputable def example1MDP : MDP (Fin 4) (Fin 4) Bool where
  label s := {s}
  trans s a s' :=
    if s = 0 then
      if a = false then (if s' = 1 ∨ s' = 2 then (1 / 2 : ℝ) else 0)
      else (if s' = 3 then 1 else 0)
    else
      if s' = s then 1 else 0
  trans_nonneg s a s' := by split_ifs <;> norm_num
  enabled_nonempty s := by
    refine ⟨false, ?_⟩
    fin_cases s <;> norm_num [Fin.sum_univ_four]
  sum_eq_one_or_zero s a := by
    left
    fin_cases s <;> cases a <;> norm_num [Fin.sum_univ_four]

/-- Memoryless scheduler `σ(p)` for Example 1 (`main.tex:728`) choosing `α = false` with
probability `p` and `β = true` with probability `1 - p`. -/
@[expose]
noncomputable def example1Sched (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Scheduler.{0} example1MDP :=
  Scheduler.mkMemoryless.{0} example1MDP (fun _ a => if a = false then p else 1 - p)
    (fun _ a => by cases a <;> dsimp <;> linarith)
    (fun _ => by simp)
    (fun s a hnot => by
      exfalso; apply hnot
      rw [MDP.mem_enabledActions_iff]
      fin_cases s <;> cases a <;> norm_num [example1MDP, Fin.sum_univ_four])

/-- 3-counting stutter-scheduler `τ` for Example 1 (`main.tex:729`) with `j_{s₀, α} = 2` and
`j_{s₀, β} = 0`. -/
def example1Stutter : CountingStutterScheduler example1MDP 3 (by norm_num) where
  dur s a := if s = 0 ∧ a = false then ⟨2, by norm_num⟩ else ⟨0, by norm_num⟩

/-- **Example 1 (`ex:ssched`, Figure 1, `main.tex:726-833`)**: exact verification of all seven
transition probabilities in the induced DTMC `M^{σ, τ}` at `(s₀, 0)`, `(s₀, 1)`, and `(s₀, 2)`. -/
theorem example1_inducedDTMC_probs (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let D := example1MDP.stutterInducedDTMC (example1Sched p hp0 hp1)
      example1Stutter.toStutterScheduler
    D.prob (PUnit.unit, (⟨0, by norm_num⟩ : Fin 3), (0 : Fin 4))
        (PUnit.unit, ⟨1, by norm_num⟩, 0) = p ∧
    D.prob (PUnit.unit, (⟨0, by norm_num⟩ : Fin 3), (0 : Fin 4))
        (PUnit.unit, ⟨0, by norm_num⟩, 3) = 1 - p ∧
    D.prob (PUnit.unit, (⟨1, by norm_num⟩ : Fin 3), (0 : Fin 4))
        (PUnit.unit, ⟨2, by norm_num⟩, 0) = p ∧
    D.prob (PUnit.unit, (⟨1, by norm_num⟩ : Fin 3), (0 : Fin 4))
        (PUnit.unit, ⟨0, by norm_num⟩, 3) = 1 - p ∧
    D.prob (PUnit.unit, (⟨2, by norm_num⟩ : Fin 3), (0 : Fin 4))
        (PUnit.unit, ⟨0, by norm_num⟩, 1) = (1 / 2 : ℝ) * p ∧
    D.prob (PUnit.unit, (⟨2, by norm_num⟩ : Fin 3), (0 : Fin 4))
        (PUnit.unit, ⟨0, by norm_num⟩, 2) = (1 / 2 : ℝ) * p ∧
    D.prob (PUnit.unit, (⟨2, by norm_num⟩ : Fin 3), (0 : Fin 4))
        (PUnit.unit, ⟨0, by norm_num⟩, 3) = 1 - p := by
  intro D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine (stutterInducedDTMC_prob_counting example1MDP _ _ _ _ _ example1Stutter
      PUnit.unit PUnit.unit _ _ _ _).trans ?_
    simp only [Fintype.sum_bool]
    simp [example1Stutter, example1MDP, mul_comm]

/-! ### Example 2 (`main.tex:895-900`) -/

/-- Well-formed AHyperPCTL formula from Example 2 (`main.tex:897`):
`∃ σ, ∀ s(σ), ∀ s'(σ), ∃ τ(s), ∃ τ'(s'), (init_τ ∧ init_{τ'}) → (P(F a_τ) = P(F a_{τ'}))`,
with `init = 0` and `a = 1`. -/
def example2Formula : AHyperPCTLFormula ℕ :=
  .existsSched (.ofState (.forallState 0 (.forallState 0 (.ofStut
    (.existsStut 0 (.existsStut 1 (.ofNQ
      (NQFormula.imp (.and (.atom 0 0) (.atom 0 1))
        (.rel .eq
          (.prob (PathFormula.eventually (.atom 1 0)))
          (.prob (PathFormula.eventually (.atom 1 1))))))))))))

/-- Non-degenerate 3-state, 2-action witness MDP satisfying `example2Formula`:
initial states `0` and `1` (both labeled `init = 0`) can both reach target state `2` (labeled
`a = 1`) with probability `1` under action `0`, while action `1` traps state `0` and reaches `2`
from state `1`. -/
def example2WitnessMDP : MDP (Fin 3) ℕ (Fin 2) where
  label s := if s = 2 then {1} else {0}
  trans s a s' :=
    if a = 0 then (if s' = 2 then 1 else 0)
    else if s = 0 then (if s' = 0 then 1 else 0)
    else (if s' = 2 then 1 else 0)
  trans_nonneg s a s' := by split_ifs <;> norm_num
  enabled_nonempty s := ⟨0, by simp⟩
  sum_eq_one_or_zero s a := by
    left; fin_cases s <;> fin_cases a <;> simp

/-- `example2WitnessMDP` satisfies `example2Formula` (`main.tex:897`). -/
theorem example2_witness_satisfies : example2WitnessMDP.Satisfies example2Formula := by
  let σ : Scheduler.{0} example2WitnessMDP :=
    Scheduler.mkMemoryless.{0} example2WitnessMDP (fun _ a => if a = 0 then 1 else 0)
      (fun _ a => by split_ifs <;> norm_num)
      (fun _ => by simp)
      (fun s a hnot => by
        exfalso; apply hnot
        rw [MDP.mem_enabledActions_iff]
        fin_cases s <;> fin_cases a <;> simp [example2WitnessMDP])
  rw [MDP.satisfies_iff]
  simp only [example2Formula, MDP.satSched_existsSched, MDP.satSched_ofState,
    MDP.satState_forallState, MDP.satState_ofStut, MDP.satStutter_existsStut,
    MDP.satStutter_ofNQ]
  let τ : StutterScheduler.{0} example2WitnessMDP :=
    StutterScheduler.trivial.{0} example2WitnessMDP
  refine ⟨σ, fun s₀ s₁ => ?_⟩
  refine ⟨τ, example2WitnessMDP.isFairStutter_trivial σ,
    τ, example2WitnessMDP.isFairStutter_trivial σ, ?_⟩
  let σEnv : Fin 1 → Scheduler.{0} example2WitnessMDP := Fin.snoc Fin.elim0 σ
  let sEnv : Fin 2 → Scheduler.{0} example2WitnessMDP × Fin 3 :=
    Fin.snoc (Fin.snoc Fin.elim0 (σEnv 0, s₀)) (σEnv 0, s₁)
  have hs0 : sEnv 0 = (σ, s₀) := by simp [sEnv, σEnv, Fin.snoc]
  have hs1 : sEnv 1 = (σ, s₁) := by simp [sEnv, σEnv, Fin.snoc]
  let exps : Fin 2 → MDP.Experiment example2WitnessMDP :=
    Fin.snoc (Fin.snoc Fin.elim0
      ⟨(sEnv 0).1, τ, ((sEnv 0).1.init (sEnv 0).2, τ.init (sEnv 0).2, (sEnv 0).2)⟩)
      ⟨(sEnv 1).1, τ, ((sEnv 1).1.init (sEnv 1).2, τ.init (sEnv 1).2, (sEnv 1).2)⟩
  have hexps : exps = fun i : Fin 2 =>
      (⟨σ, τ, (σ.init (![s₀, s₁] i), τ.init (![s₀, s₁] i), ![s₀, s₁] i)⟩ :
        MDP.Experiment example2WitnessMDP) := by
    funext i
    fin_cases i
    · have h0 : exps (Fin.last 0).castSucc =
          ⟨(sEnv 0).1, τ, ((sEnv 0).1.init (sEnv 0).2, τ.init (sEnv 0).2, (sEnv 0).2)⟩ := by
        dsimp only [exps]
        rw [Fin.snoc_castSucc, Fin.snoc_last]
      refine h0.trans ?_
      rw [hs0]; rfl
    · have h1 : exps (Fin.last 1) =
          ⟨(sEnv 1).1, τ, ((sEnv 1).1.init (sEnv 1).2, τ.init (sEnv 1).2, (sEnv 1).2)⟩ := by
        dsimp only [exps]
        rw [Fin.snoc_last]
      refine h1.trans ?_
      rw [hs1]; rfl
  change (example2WitnessMDP.inducedProductDTMC
      (fun i => (exps i).sched) (fun i => (exps i).stut)).satNQ
      (fun i => (exps i).state) _
  rw [hexps]
  simp only [DTMC.satNQ_imp, DTMC.satNQ_and, DTMC.satNQ_atom, DTMC.satNQ_rel, RelOp.eval_eq,
    DTMC.evalProbExpr_prob, DTMC.satPath_eventually_eq_untilEvent]
  intro _
  let D : DTMC (∀ _ : Fin 2, PUnit.{1} × PUnit.{1} × Fin 3) ((_ : Fin 2) × ℕ) :=
    example2WitnessMDP.inducedProductDTMC (fun _ : Fin 2 => σ) (fun _ : Fin 2 => τ)
  have hreach1 : ∀ (idx : Fin 2) (x : ∀ _ : Fin 2, PUnit.{1} × PUnit.{1} × Fin 3),
      D.pathProb x (DTMC.untilEvent (fun _ => True)
        (fun y => (⟨idx, 1⟩ : Σ _ : Fin 2, ℕ) ∈ D.label y)) = 1 := by
    intro idx x
    have hlab : ∀ y : ∀ _ : Fin 2, PUnit.{1} × PUnit.{1} × Fin 3,
        (⟨idx, 1⟩ : Σ _ : Fin 2, ℕ) ∈ D.label y ↔ (y idx).2.2 = 2 := fun y =>
      (MDP.inducedProductDTMC_label_iff example2WitnessMDP (fun _ => σ) (fun _ => τ) y idx 1).trans
        (by simp [example2WitnessMDP]; by_cases h : (y idx).2.2 = 2 <;> simp [h])
    by_cases h2 : (x idx).2.2 = 2
    · exact D.pathProb_until_of_pos _ _ ((hlab x).2 h2)
    · have hstep := D.pathProb_until_step_fintype (fun _ => True)
        (fun y => (⟨idx, 1⟩ : Σ _ : Fin 2, ℕ) ∈ D.label y) (s := x) trivial
        (fun h => h2 ((hlab x).1 h))
      rw [hstep]
      have hall2 : ∀ y : ∀ _ : Fin 2, PUnit.{1} × PUnit.{1} × Fin 3,
          0 < D.prob x y → (y idx).2.2 = 2 := by
        intro y hy
        have hprod := MDP.inducedProductDTMC_prob example2WitnessMDP (fun _ => σ) (fun _ => τ) x y
        change 0 < (example2WitnessMDP.inducedProductDTMC (fun _ => σ) (fun _ => τ)).prob x y at hy
        rw [hprod] at hy
        have hidx : 0 < (example2WitnessMDP.stutterInducedDTMC σ τ).prob (x idx) (y idx) := by
          by_contra hle; push Not at hle
          have hz := le_antisymm hle (DTMC.prob_nonneg _ _ _)
          have hp0 :
              ∏ i : Fin 2, (example2WitnessMDP.stutterInducedDTMC σ τ).prob (x i) (y i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ idx) hz
          linarith
        have hbase := MDP.stutterInducedDTMC_prob_add example2WitnessMDP σ τ
          (x idx).1 (y idx).1 (x idx).2.1 (y idx).2.1 (x idx).2.2 (y idx).2.2
        have hst := MDP.stutProb_eq σ τ (x idx).1 (x idx).2.1 (y idx).2.1 (x idx).2.2
        have hco := MDP.contProb_eq example2WitnessMDP σ τ (x idx).1 (x idx).2.1 (y idx).2.1
          (x idx).2.2 (y idx).2.2
        have hval : (example2WitnessMDP.stutterInducedDTMC σ τ).prob (x idx) (y idx) =
            if (y idx).2.2 = 2 then 1 else 0 := by
          have htr : example2WitnessMDP.trans (x idx).2.2 0 (y idx).2.2 =
              if (y idx).2.2 = 2 then 1 else 0 := by simp [example2WitnessMDP]
          have hqq : (@Eq σ.Mode (y idx).1 (x idx).1) ↔ True := iff_true_intro rfl
          have hqm : (@Eq σ.Mode (y idx).1 (σ.modef (x idx).1 (x idx).2.2)) ↔ True :=
            iff_true_intro rfl
          have hact : ∀ α, σ.act (x idx).1 (x idx).2.2 α = if α = 0 then 1 else 0 := fun _ => rfl
          have hm : (τ.modef (x idx).2.1 (x idx).2.2 0 = (y idx).2.1) ↔ True := iff_true_intro rfl
          have ha0 : τ.act (x idx).2.1 (x idx).2.2 0 .stutter = 0 := rfl
          have ha1 : τ.act (x idx).2.1 (x idx).2.2 0 .proceed = 1 := rfl
          refine hbase.trans ?_
          rw [hst, hco]
          simp [hqq, hqm, hact, Fin.sum_univ_two, htr, hm, ha0, ha1]
        rw [hval] at hidx
        split_ifs at hidx with h
        · exact h
        · linarith
      have hterm : ∀ y : ∀ _ : Fin 2, PUnit.{1} × PUnit.{1} × Fin 3,
          D.prob x y * D.pathProb y (DTMC.untilEvent (fun _ => True)
            (fun z => (⟨idx, 1⟩ : Σ _ : Fin 2, ℕ) ∈ D.label z)) = D.prob x y := by
        intro y
        by_cases hp : D.prob x y = 0
        · simp [hp]
        · have hpos : 0 < D.prob x y := lt_of_le_of_ne (D.prob_nonneg x y) (Ne.symm hp)
          rw [D.pathProb_until_of_pos _ _ ((hlab y).2 (hall2 y hpos)), mul_one]
      simp_rw [hterm]
      exact D.sum_prob_eq_one x
  have heq0 := hreach1 0 (fun i => (PUnit.unit, PUnit.unit, ![s₀, s₁] i))
  have heq1 := hreach1 1 (fun i => (PUnit.unit, PUnit.unit, ![s₀, s₁] i))
  exact heq0.trans heq1.symm

/-! ### Introductory Multi-Threaded SSPOD Program (`main.tex:477-498, 544-553`) -/

/-- State space of the introductory two-thread program
`th : while h > 0 do { h ← h - 1 }; l ← 2  ‖  th' : l ← 1` (`main.tex:477-483`),
parameterized by maximum initial secret `H`:
* `run k`: both threads active with `k : Fin (H + 1)` loop iterations remaining in `th`,
* `done1`: `th` finished first (`l ← 2`) so `th'` runs last and sets final `l = 1`,
* `done2`: `th'` ran while `th` was active so `th` runs last and sets final `l = 2`. -/
inductive SSPODState (H : ℕ) where
  /-- Both threads active with `k` remaining iterations in `th`. -/
  | run : Fin (H + 1) → SSPODState H
  /-- Absorbing terminal state with final public output `l = 1`. -/
  | done1 : SSPODState H
  /-- Absorbing terminal state with final public output `l = 2`. -/
  | done2 : SSPODState H
  deriving DecidableEq

/-- Equivalence identifying `SSPODState H` with `Fin (H + 1) ⊕ Bool`. -/
def sspodStateEquiv (H : ℕ) : SSPODState H ≃ Fin (H + 1) ⊕ Bool where
  toFun
    | .run k => .inl k
    | .done1 => .inr false
    | .done2 => .inr true
  invFun
    | .inl k => .run k
    | .inr false => .done1
    | .inr true => .done2
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with k | b <;> (try cases b) <;> rfl

instance (H : ℕ) : Fintype (SSPODState H) :=
  Fintype.ofEquiv _ (sspodStateEquiv H).symm

instance (H : ℕ) : Nonempty (SSPODState H) := ⟨.done1⟩

/-- Atomic propositions for the introductory SSPOD program (`main.tex:544-553`). -/
inductive SSPODAP (H : ℕ) where
  /-- Initial state indicator `init`. -/
  | init
  /-- Secret value indicator `h = k`. -/
  | secret : Fin (H + 1) → SSPODAP H
  /-- Public output `l = 1`. -/
  | l1
  /-- Public output `l = 2`. -/
  | l2
  deriving DecidableEq

/-- MDP model of `th : while h > 0 do { h ← h - 1 }; l ← 2 ‖ th' : l ← 1` (`main.tex:477-485`),
with actions `false = th` and `true = th'`. -/
def sspodMDP (H : ℕ) : MDP (SSPODState H) (SSPODAP H) Bool where
  label
    | .run k => {.init, .secret k}
    | .done1 => {.l1}
    | .done2 => {.l2}
  trans s a s' :=
    match s with
    | .run k =>
      if a = false then
        if hk : k.1 = 0 then (if s' = .done1 then 1 else 0)
        else (if s' = .run ⟨k.1 - 1, by omega⟩ then 1 else 0)
      else
        if s' = .done2 then 1 else 0
    | .done1 => if s' = .done1 then 1 else 0
    | .done2 => if s' = .done2 then 1 else 0
  trans_nonneg s a s' := by cases s <;> dsimp only <;> split_ifs <;> norm_num
  enabled_nonempty s := by
    refine ⟨true, ?_⟩
    cases s <;> simp
  sum_eq_one_or_zero s a := by
    left
    cases s with
    | run k =>
      cases a
      · by_cases hk : k.1 = 0 <;> simp [hk]
      · simp
    | done1 => simp
    | done2 => simp

/-- Exact AHyperPCTL SSPOD formula from the Introduction (`main.tex:544-553`):
`∀ σ, ∀ s(σ), ∀ s'(σ), ∃ τ(s), ∃ τ'(s'), (h_τ ≠ h_{τ'} ∧ init_τ ∧ init_{τ'}) →
(P(F (l=1)_τ) = P(F (l=1)_{τ'}) ∧ P(F (l=2)_τ) = P(F (l=2)_{τ'}))`. -/
def sspodFormula (H : ℕ) : AHyperPCTLFormula (SSPODAP H) :=
  let hDiff : NQFormula (SSPODAP H) 2 :=
    .not (NQFormula.listOr ((List.finRange (H + 1)).map fun k =>
      .and (.atom (.secret k) 0) (.atom (.secret k) 1)))
  .forallSched (.ofState (.forallState 0 (.forallState 0 (.ofStut
    (.existsStut 0 (.existsStut 1 (.ofNQ
      (NQFormula.imp (.and hDiff (.and (.atom .init 0) (.atom .init 1)))
        (.and
          (.rel .eq (.prob (PathFormula.eventually (.atom .l1 0)))
            (.prob (PathFormula.eventually (.atom .l1 1))))
          (.rel .eq (.prob (PathFormula.eventually (.atom .l2 0)))
            (.prob (PathFormula.eventually (.atom .l2 1)))))))))))))

/-- Probabilistic memoryless coin-flip scheduler choosing thread `th` w.p. `p` and `th'` w.p.
`1 - p` at every state (`main.tex:485`). -/
@[expose]
def sspodSched (H : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Scheduler.{0} (sspodMDP H) :=
  Scheduler.mkMemoryless.{0} (sspodMDP H) (fun _ a => if a = false then p else 1 - p)
    (fun _ a => by cases a <;> dsimp <;> linarith)
    (fun _ => by simp)
    (fun s a hnot => by
      exfalso; apply hnot
      rw [MDP.mem_enabledActions_iff]
      cases s with
      | run k =>
        cases a
        · by_cases hk : k.1 = 0 <;> simp [sspodMDP, hk]
        · simp [sspodMDP]
      | done1 => simp [sspodMDP]
      | done2 => simp [sspodMDP])

private theorem sspod_done2_until_done1_zero (H : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} (hm : 0 < m) (c : CountingStutterScheduler (sspodMDP H) m hm) (j : Fin m) :
    ((sspodMDP H).stutterInducedDTMC (sspodSched H p hp0 hp1) c.toStutterScheduler).pathProb
        (PUnit.unit, j, SSPODState.done2)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2.2 = .done1)) = 0 := by
  let D : DTMC (PUnit.{1} × Fin m × SSPODState H) (SSPODAP H) :=
    (sspodMDP H).stutterInducedDTMC (sspodSched H p hp0 hp1) c.toStutterScheduler
  have hle : D.pathProb (PUnit.unit, j, SSPODState.done2)
      (DTMC.untilEvent (fun _ => True) (fun x => x.2.2 = .done1)) ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨w, hlast, _⟩ := (D.pathProb_until_pos_iff _ _ _).1 hpos
    have hall : ∀ t : Fin (w.len + 1), (w.states t).2.2 = .done2 := by
      intro ⟨t, ht⟩
      induction t with
      | zero => exact congrArg (fun x => x.2.2) w.start_eq
      | succ t ih =>
        have hprev := ih (by omega)
        have hstep := w.step_pos ⟨t, by omega⟩
        have hcast : (⟨t, by omega⟩ : Fin w.len).castSucc = ⟨t, by omega⟩ := rfl
        have hsucc : (⟨t, by omega⟩ : Fin w.len).succ = ⟨t + 1, by omega⟩ := rfl
        rw [hcast, hsucc] at hstep
        by_contra hne
        have h0 : D.prob (w.states ⟨t, by omega⟩) (w.states ⟨t + 1, by omega⟩) = 0 := by
          have htr : ∀ α, (sspodMDP H).trans .done2 α (w.states ⟨t + 1, by omega⟩).2.2 = 0 :=
            fun _ => by simp [sspodMDP, hne]
          refine (stutterInducedDTMC_prob_counting (sspodMDP H) _ _ _ _ _ c
            (w.states ⟨t, by omega⟩).1 (w.states ⟨t + 1, by omega⟩).1
            (w.states ⟨t, by omega⟩).2.1 (w.states ⟨t + 1, by omega⟩).2.1
            (w.states ⟨t, by omega⟩).2.2 (w.states ⟨t + 1, by omega⟩).2.2).trans ?_
          rw [hprev]
          simp [hne, htr]
        linarith
    have h2 := hall (Fin.last w.len)
    rw [hlast] at h2
    cases h2
  exact le_antisymm hle (DTMC.pathProb_nonneg _ _ _)

/-- Exact probability of reaching `l = 1` from `run k` under synchronous execution (`m = 1`, no
stuttering) with coin-flip scheduler `sspodSched H p`: `Pr(F (l = 1)) = p^(k + 1)`
(`main.tex:485`). -/
theorem sspod_synchronous_prob (H : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin (H + 1)) :
    ((sspodMDP H).inducedDTMC (sspodSched H p hp0 hp1)).pathProb (PUnit.unit, SSPODState.run k)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2 = .done1)) = p ^ (k.1 + 1) := by
  let D : DTMC (PUnit.{1} × SSPODState H) (SSPODAP H) :=
    (sspodMDP H).inducedDTMC (sspodSched H p hp0 hp1)
  have hdone2 : D.pathProb (PUnit.unit, SSPODState.done2)
      (DTMC.untilEvent (fun _ => True) (fun x => x.2 = .done1)) = 0 := by
    have hle : D.pathProb (PUnit.unit, SSPODState.done2)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2 = .done1)) ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨w, hlast, _⟩ := (D.pathProb_until_pos_iff _ _ _).1 hpos
      have hall : ∀ t : Fin (w.len + 1), (w.states t).2 = .done2 := by
        intro ⟨t, ht⟩
        induction t with
        | zero => exact congrArg Prod.snd w.start_eq
        | succ t ih =>
          have hprev := ih (by omega)
          have hstep := w.step_pos ⟨t, by omega⟩
          have hcast : (⟨t, by omega⟩ : Fin w.len).castSucc = ⟨t, by omega⟩ := rfl
          have hsucc : (⟨t, by omega⟩ : Fin w.len).succ = ⟨t + 1, by omega⟩ := rfl
          rw [hcast, hsucc] at hstep
          by_contra hne
          have h0 : D.prob (w.states ⟨t, by omega⟩) (w.states ⟨t + 1, by omega⟩) = 0 := by
            refine (inducedDTMC_prob_mkMemoryless (sspodMDP H) _ _ _ _
              (w.states ⟨t, by omega⟩).1 (w.states ⟨t + 1, by omega⟩).1
              (w.states ⟨t, by omega⟩).2 (w.states ⟨t + 1, by omega⟩).2).trans ?_
            rw [hprev]
            simp [sspodMDP, hne]
          linarith
      have h2 := hall (Fin.last w.len)
      rw [hlast] at h2
      cases h2
    exact le_antisymm hle (DTMC.pathProb_nonneg _ _ _)
  change D.pathProb (PUnit.unit, SSPODState.run k) _ = _
  rcases k with ⟨n, hn⟩
  induction n with
  | zero =>
    have hstep := D.pathProb_until_step_fintype (fun _ => True) (fun x => x.2 = .done1)
      (s := (PUnit.unit, SSPODState.run ⟨0, hn⟩)) trivial (by simp)
    refine hstep.trans ?_
    have hprob : ∀ y : PUnit.{1} × SSPODState H,
        D.prob (PUnit.unit, SSPODState.run ⟨0, hn⟩) y =
          if y.2 = .done1 then p else if y.2 = .done2 then 1 - p else 0 := by
      intro ⟨u, s'⟩
      refine (inducedDTMC_prob_mkMemoryless (sspodMDP H) _ _ _ _ PUnit.unit u
        (.run ⟨0, hn⟩) s').trans ?_
      cases s' <;> simp [sspodMDP]
    refine (Finset.sum_congr rfl fun y _ => congrArg (· * _) (hprob y)).trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    simp only [PUnit.default_eq_unit]
    rw [Fintype.sum_eq_add (a := SSPODState.done1) (b := SSPODState.done2) (by intro h; cases h)]
    · rw [D.pathProb_until_of_pos (fun _ => True) (fun x => x.2 = .done1) rfl, hdone2]; simp
    · rintro s ⟨hs1, hs2⟩; simp [hs1, hs2]
  | succ n ih =>
    have hstep := D.pathProb_until_step_fintype (fun _ => True) (fun x => x.2 = .done1)
      (s := (PUnit.unit, SSPODState.run ⟨n + 1, hn⟩)) trivial (by simp)
    refine hstep.trans ?_
    have hprob : ∀ y : PUnit.{1} × SSPODState H,
        D.prob (PUnit.unit, SSPODState.run ⟨n + 1, hn⟩) y =
          if y.2 = .run ⟨n, by omega⟩ then p else if y.2 = .done2 then 1 - p else 0 := by
      intro ⟨u, s'⟩
      refine (inducedDTMC_prob_mkMemoryless (sspodMDP H) _ _ _ _ PUnit.unit u
        (.run ⟨n + 1, hn⟩) s').trans ?_
      cases s' with
      | run r =>
        by_cases hr : r = ⟨n, by omega⟩
        · subst hr; simp [sspodMDP]
        · simp [sspodMDP, hr]
      | done1 => simp [sspodMDP]
      | done2 => simp [sspodMDP]
    refine (Finset.sum_congr rfl fun y _ => congrArg (· * _) (hprob y)).trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    simp only [PUnit.default_eq_unit]
    rw [Fintype.sum_eq_add (a := SSPODState.run ⟨n, by omega⟩) (b := SSPODState.done2)
      (by intro h; cases h)]
    · simp only [↓reduceIte, reduceCtorEq, hdone2, mul_zero, add_zero]
      exact (congrArg (p * ·) (ih (by omega))).trans (by rw [← pow_succ'])
    · rintro s ⟨hs1, hs2⟩; simp [hs1, hs2]

/-- **Synchronous SSPOD fails (`main.tex:485-487`)**: for any `0 < p < 1` and distinct secrets
`h₁ < h₂`, the synchronous probabilities of observing `l = 1` strictly differ
(`p^(h₂ + 1) < p^(h₁ + 1)`). -/
theorem sspod_synchronous_fails (H : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {h₁ h₂ : Fin (H + 1)} (hlt : h₁.1 < h₂.1) :
    ((sspodMDP H).inducedDTMC (sspodSched H p (le_of_lt hp0) (le_of_lt hp1))).pathProb
        (PUnit.unit, SSPODState.run h₂)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2 = .done1)) <
      ((sspodMDP H).inducedDTMC (sspodSched H p (le_of_lt hp0) (le_of_lt hp1))).pathProb
        (PUnit.unit, SSPODState.run h₁)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2 = .done1)) := by
  rw [sspod_synchronous_prob, sspod_synchronous_prob]
  exact pow_lt_pow_right_of_lt_one₀ hp0 hp1 (by omega)

/-- Counting stutter-scheduler that stutters `d` times on thread `th = false` at `run k₀`
and proceeds immediately everywhere else (`main.tex:497`). -/
def sspodPadStutter (H : ℕ) (k₀ : Fin (H + 1)) (d : Fin (H + 1)) :
    CountingStutterScheduler (sspodMDP H) (H + 1) (Nat.succ_pos H) where
  dur s a := if s = .run k₀ ∧ a = false then d else ⟨0, Nat.succ_pos H⟩

/-- Exact probability of reaching `l = 1` under `sspodPadStutter H k₀ d`: padding `k₀` by `d`
stutters on thread `th` multiplies the probability of observing `l = 1` by `p^d`, yielding
`p^(k₀ + d + 1)` (`main.tex:495-497`). -/
theorem sspod_padded_prob (H : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k₀ d : Fin (H + 1)) :
    ((sspodMDP H).stutterInducedDTMC (sspodSched H p hp0 hp1)
        (sspodPadStutter H k₀ d).toStutterScheduler).pathProb
        (PUnit.unit, (⟨0, Nat.succ_pos H⟩ : Fin (H + 1)), SSPODState.run k₀)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2.2 = .done1)) =
      p ^ (k₀.1 + d.1 + 1) := by
  let c := sspodPadStutter H k₀ d
  let D : DTMC (PUnit.{1} × Fin (H + 1) × SSPODState H) (SSPODAP H) :=
    (sspodMDP H).stutterInducedDTMC (sspodSched H p hp0 hp1) c.toStutterScheduler
  have hdone2 : ∀ j : Fin (H + 1),
      D.pathProb (PUnit.unit, j, SSPODState.done2)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2.2 = .done1)) = 0 :=
    fun j => sspod_done2_until_done1_zero H p hp0 hp1 (Nat.succ_pos H) c j
  have hbelow : ∀ (r : ℕ) (hr : r < k₀.1),
      D.pathProb (PUnit.unit, (⟨0, Nat.succ_pos H⟩ : Fin (H + 1)), SSPODState.run ⟨r, by omega⟩)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2.2 = .done1)) = p ^ (r + 1) := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hne : (SSPODState.run ⟨0, by omega⟩ : SSPODState H) ≠ .run k₀ := by
        intro h; injection h with h'; have hv := congrArg Fin.val h'; dsimp at hv; omega
      have hstep := D.pathProb_until_step_fintype (fun _ => True) (fun x => x.2.2 = .done1)
        (s := (PUnit.unit, (⟨0, Nat.succ_pos H⟩ : Fin (H + 1)), SSPODState.run ⟨0, by omega⟩))
        trivial (by simp)
      rw [hstep]
      have hprob : ∀ y : PUnit.{1} × Fin (H + 1) × SSPODState H,
          D.prob (PUnit.unit, (⟨0, Nat.succ_pos H⟩ : Fin (H + 1)),
            SSPODState.run ⟨0, by omega⟩) y =
            if y.2.1 = ⟨0, Nat.succ_pos H⟩ ∧ y.2.2 = .done1 then p
            else if y.2.1 = ⟨0, Nat.succ_pos H⟩ ∧ y.2.2 = .done2 then 1 - p else 0 := by
        intro ⟨_, j', s'⟩
        refine (stutterInducedDTMC_prob_counting (sspodMDP H) _ _ _ _ _ c PUnit.unit PUnit.unit
          (⟨0, Nat.succ_pos H⟩ : Fin (H + 1)) j' (.run ⟨0, by omega⟩) s').trans ?_
        have hne0 : (0 : Fin (H + 1)) ≠ k₀ := fun h => hne (congrArg SSPODState.run h)
        cases s' <;> by_cases hj : j' = 0
        · simp [c, sspodPadStutter, sspodMDP, hne0, hj]
        · simp [c, sspodPadStutter, sspodMDP, hne0, hj, Ne.symm hj]
        · simp [c, sspodPadStutter, sspodMDP, hne0, hj]
        · simp [c, sspodPadStutter, sspodMDP, hne0, hj, Ne.symm hj]
        · simp [c, sspodPadStutter, sspodMDP, hne0, hj]
        · simp [c, sspodPadStutter, sspodMDP, hne0, hj, Ne.symm hj]
      refine (Finset.sum_congr rfl fun y _ => congrArg (· * _) (hprob y)).trans ?_
      rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
      simp only [PUnit.default_eq_unit]
      rw [Fintype.sum_eq_single (0 : Fin (H + 1))]
      · rw [Fintype.sum_eq_add (a := SSPODState.done1) (b := SSPODState.done2)
          (by intro h; cases h)]
        · rw [D.pathProb_until_of_pos (fun _ => True) (fun x => x.2.2 = .done1) rfl, hdone2]; simp
        · rintro s ⟨hs1, hs2⟩; simp [hs1, hs2]
      · intro j hj; simp [hj]
    | succ r ih =>
      intro hr
      have hne : (⟨r + 1, by omega⟩ : Fin (H + 1)) ≠ k₀ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hstep := D.pathProb_until_step_fintype (fun _ => True) (fun x => x.2.2 = .done1)
        (s := (PUnit.unit, (⟨0, Nat.succ_pos H⟩ : Fin (H + 1)), SSPODState.run ⟨r + 1, by omega⟩))
        trivial (by simp)
      rw [hstep]
      have hprob : ∀ y : PUnit.{1} × Fin (H + 1) × SSPODState H,
          D.prob (PUnit.unit, (⟨0, Nat.succ_pos H⟩ : Fin (H + 1)),
            SSPODState.run ⟨r + 1, by omega⟩) y =
            if y.2.1 = ⟨0, Nat.succ_pos H⟩ ∧ y.2.2 = .run ⟨r, by omega⟩ then p
            else if y.2.1 = ⟨0, Nat.succ_pos H⟩ ∧ y.2.2 = .done2 then 1 - p else 0 := by
        intro ⟨_, j', s'⟩
        refine (stutterInducedDTMC_prob_counting (sspodMDP H) _ _ _ _ _ c PUnit.unit PUnit.unit
          (⟨0, Nat.succ_pos H⟩ : Fin (H + 1)) j' (.run ⟨r + 1, by omega⟩) s').trans ?_
        cases s' with
        | run r' =>
          by_cases hj : j' = 0
          · by_cases hr' : r' = ⟨r, by omega⟩ <;>
              simp [c, sspodPadStutter, sspodMDP, hne, hj, hr']
          · by_cases hr' : r' = ⟨r, by omega⟩ <;>
              simp [c, sspodPadStutter, sspodMDP, hne, hj, hr', Ne.symm hj]
        | done1 =>
          by_cases hj : j' = 0
          · simp [c, sspodPadStutter, sspodMDP, hne, hj]
          · simp [c, sspodPadStutter, sspodMDP, hne, hj, Ne.symm hj]
        | done2 =>
          by_cases hj : j' = 0
          · simp [c, sspodPadStutter, sspodMDP, hne, hj]
          · simp [c, sspodPadStutter, sspodMDP, hne, hj, Ne.symm hj]
      refine (Finset.sum_congr rfl fun y _ => congrArg (· * _) (hprob y)).trans ?_
      rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
      simp only [PUnit.default_eq_unit]
      rw [Fintype.sum_eq_single (0 : Fin (H + 1))]
      · rw [Fintype.sum_eq_add (a := SSPODState.run ⟨r, by omega⟩) (b := SSPODState.done2)
          (by intro h; cases h)]
        · simp only [↓reduceIte, reduceCtorEq, and_false, hdone2, mul_zero, add_zero]
          change p * D.pathProb (PUnit.unit, (⟨0, Nat.succ_pos H⟩ : Fin (H + 1)),
            SSPODState.run ⟨r, by omega⟩) _ = _
          rw [ih (by omega), ← pow_succ']
        · rintro s ⟨hs1, hs2⟩; simp [hs1, hs2]
      · intro j hj; simp [hj]
  have hat_d :
      D.pathProb (PUnit.unit, d, SSPODState.run k₀)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2.2 = .done1)) = p ^ (k₀.1 + 1) := by
    have hstep := D.pathProb_until_step_fintype (fun _ => True) (fun x => x.2.2 = .done1)
      (s := (PUnit.unit, d, SSPODState.run k₀)) trivial (by simp)
    rw [hstep]
    by_cases hk0 : k₀.1 = 0
    · have hk0' : k₀ = 0 := Fin.ext hk0
      have hprob : ∀ y : PUnit.{1} × Fin (H + 1) × SSPODState H,
          D.prob (PUnit.unit, d, SSPODState.run k₀) y =
            if y.2.1 = ⟨0, Nat.succ_pos H⟩ ∧ y.2.2 = .done1 then p
            else if y.2.1 = ⟨0, Nat.succ_pos H⟩ ∧ y.2.2 = .done2 then 1 - p else 0 := by
        intro ⟨_, j', s'⟩
        refine (stutterInducedDTMC_prob_counting (sspodMDP H) _ _ _ _ _ c PUnit.unit PUnit.unit
          d j' (.run k₀) s').trans ?_
        cases s' <;> by_cases hj : j' = 0
        · simp [c, sspodPadStutter, sspodMDP, hk0', hj]
        · simp [c, sspodPadStutter, sspodMDP, hk0', hj, Ne.symm hj]
        · simp [c, sspodPadStutter, sspodMDP, hk0', hj]
        · simp [c, sspodPadStutter, sspodMDP, hk0', hj, Ne.symm hj]
        · simp [c, sspodPadStutter, sspodMDP, hk0', hj]
        · simp [c, sspodPadStutter, sspodMDP, hk0', hj, Ne.symm hj]
      refine (Finset.sum_congr rfl fun y _ => congrArg (· * _) (hprob y)).trans ?_
      rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
      simp only [PUnit.default_eq_unit]
      rw [Fintype.sum_eq_single (0 : Fin (H + 1))]
      · rw [Fintype.sum_eq_add (a := SSPODState.done1) (b := SSPODState.done2)
          (by intro h; cases h)]
        · rw [D.pathProb_until_of_pos (fun _ => True) (fun x => x.2.2 = .done1) rfl, hdone2]
          simp [hk0]
        · rintro s ⟨hs1, hs2⟩; simp [hs1, hs2]
      · intro j hj; simp [hj]
    · have hkne0 : k₀ ≠ 0 := fun h => hk0 (congrArg Fin.val h)
      have hprob : ∀ y : PUnit.{1} × Fin (H + 1) × SSPODState H,
          D.prob (PUnit.unit, d, SSPODState.run k₀) y =
            if y.2.1 = ⟨0, Nat.succ_pos H⟩ ∧ y.2.2 = .run ⟨k₀.1 - 1, by omega⟩ then p
            else if y.2.1 = ⟨0, Nat.succ_pos H⟩ ∧ y.2.2 = .done2 then 1 - p else 0 := by
        intro ⟨_, j', s'⟩
        refine (stutterInducedDTMC_prob_counting (sspodMDP H) _ _ _ _ _ c PUnit.unit PUnit.unit
          d j' (.run k₀) s').trans ?_
        cases s' with
        | run r' =>
          by_cases hj : j' = 0
          · by_cases hr' : r' = ⟨k₀.1 - 1, by omega⟩ <;>
              simp [c, sspodPadStutter, sspodMDP, hkne0, hj, hr']
          · by_cases hr' : r' = ⟨k₀.1 - 1, by omega⟩ <;>
              simp [c, sspodPadStutter, sspodMDP, hkne0, hj, hr', Ne.symm hj]
        | done1 =>
          by_cases hj : j' = 0
          · simp [c, sspodPadStutter, sspodMDP, hkne0, hj]
          · simp [c, sspodPadStutter, sspodMDP, hkne0, hj]
        | done2 =>
          by_cases hj : j' = 0
          · simp [c, sspodPadStutter, sspodMDP, hkne0, hj]
          · simp [c, sspodPadStutter, sspodMDP, hkne0, hj, Ne.symm hj]
      refine (Finset.sum_congr rfl fun y _ => congrArg (· * _) (hprob y)).trans ?_
      rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
      simp only [PUnit.default_eq_unit]
      rw [Fintype.sum_eq_single (0 : Fin (H + 1))]
      · rw [Fintype.sum_eq_add (a := SSPODState.run ⟨k₀.1 - 1, by omega⟩) (b := SSPODState.done2)
          (by intro h; cases h)]
        · simp only [↓reduceIte, reduceCtorEq, and_false, hdone2, mul_zero, add_zero]
          change p * D.pathProb (PUnit.unit, (⟨0, Nat.succ_pos H⟩ : Fin (H + 1)),
            SSPODState.run ⟨k₀.1 - 1, by omega⟩) _ = _
          rw [hbelow (k₀.1 - 1) (by omega), ← pow_succ']
          congr 1; omega
        · rintro s ⟨hs1, hs2⟩; simp [hs1, hs2]
      · intro j hj; simp [hj]
  have hcount : ∀ (rem : ℕ) (hrem : rem ≤ d.1),
      D.pathProb (PUnit.unit, (⟨d.1 - rem, by omega⟩ : Fin (H + 1)), SSPODState.run k₀)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2.2 = .done1)) =
      p ^ (k₀.1 + rem + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      have heq : (⟨d.1 - 0, by omega⟩ : Fin (H + 1)) = d := Fin.ext (by simp)
      rw [heq]; simpa using hat_d
    | succ rem ih =>
      intro hrem
      let jCur : Fin (H + 1) := ⟨d.1 - (rem + 1), by omega⟩
      let jNxt : Fin (H + 1) := ⟨d.1 - rem, by omega⟩
      have hjlt : jCur.1 < d.1 := by dsimp [jCur]; omega
      have hjsucc : jCur.1 + 1 = jNxt.1 := by dsimp [jCur, jNxt]; omega
      have hstep := D.pathProb_until_step_fintype (fun _ => True) (fun x => x.2.2 = .done1)
        (s := (PUnit.unit, jCur, SSPODState.run k₀)) trivial (by simp)
      rw [hstep]
      have hprob : ∀ y : PUnit.{1} × Fin (H + 1) × SSPODState H,
          D.prob (PUnit.unit, jCur, SSPODState.run k₀) y =
            if y.2.1 = jNxt ∧ y.2.2 = .run k₀ then p
            else if y.2.1 = ⟨0, Nat.succ_pos H⟩ ∧ y.2.2 = .done2 then 1 - p else 0 := by
        intro ⟨_, j', s'⟩
        refine (stutterInducedDTMC_prob_counting (sspodMDP H) _ _ _ _ _ c PUnit.unit PUnit.unit
          jCur j' (.run k₀) s').trans ?_
        have hmode_eq : (⟨jCur.1 + 1, lt_of_le_of_lt hjlt d.2⟩ : Fin (H + 1)) = jNxt :=
          Fin.ext hjsucc
        have hlt_fin : jCur < d := Fin.lt_def.2 hjlt
        cases s' with
        | run r' =>
          by_cases hj : j' = jNxt
          · by_cases hr' : r' = k₀ <;>
              simp [c, sspodPadStutter, sspodMDP, hlt_fin, hmode_eq, hj, hr']
          · by_cases hr' : r' = k₀ <;>
              simp [c, sspodPadStutter, sspodMDP, hlt_fin, hmode_eq, hj, hr', Ne.symm hj]
        | done1 =>
          simp [c, sspodPadStutter, sspodMDP, hlt_fin, hmode_eq]
        | done2 =>
          by_cases hj : j' = 0
          · simp [c, sspodPadStutter, sspodMDP, hlt_fin, hmode_eq, hj]
          · simp [c, sspodPadStutter, sspodMDP, hlt_fin, hmode_eq, hj, Ne.symm hj]
      refine (Finset.sum_congr rfl fun y _ => congrArg (· * _) (hprob y)).trans ?_
      rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
      simp only [PUnit.default_eq_unit]
      have hne_pair : (jNxt, SSPODState.run k₀) ≠ (⟨0, Nat.succ_pos H⟩, SSPODState.done2) := by
        intro h; injection h with _ h2; cases h2
      have hsplit_sum :
          (∑ x : Fin (H + 1), ∑ s : SSPODState H,
            (if x = jNxt ∧ s = .run k₀ then p
             else if x = ⟨0, Nat.succ_pos H⟩ ∧ s = .done2 then 1 - p else 0) *
              D.pathProb (PUnit.unit, x, s)
                (DTMC.untilEvent (fun _ => True) (fun z => z.2.2 = .done1))) =
          p * D.pathProb (PUnit.unit, jNxt, SSPODState.run k₀)
            (DTMC.untilEvent (fun _ => True) (fun z => z.2.2 = .done1)) := by
        rw [← Fintype.sum_prod_type']
        rw [Fintype.sum_eq_add (a := (jNxt, SSPODState.run k₀))
          (b := (⟨0, Nat.succ_pos H⟩, SSPODState.done2)) hne_pair]
        · simp [hdone2]
        · rintro ⟨x, s⟩ ⟨h1, h2⟩
          have h1' : ¬ (x = jNxt ∧ s = .run k₀) := fun hc => h1 (Prod.ext hc.1 hc.2)
          have h2' : ¬ (x = 0 ∧ s = .done2) := fun hc => h2 (Prod.ext hc.1 hc.2)
          simp [h1', h2']
      rw [hsplit_sum, ih (by omega), ← pow_succ']
      rfl
  have hfin := hcount d.1 le_rfl
  have hz : (⟨d.1 - d.1, by omega⟩ : Fin (H + 1)) = ⟨0, Nat.succ_pos H⟩ := Fin.ext (by simp)
  rw [hz] at hfin
  exact hfin

/-- **Asynchronous SSPOD mitigation (`main.tex:495-498`)**: for any coin-flip scheduler `p ∈ [0, 1]`
and any pair of initial secrets `h₁, h₂ : Fin (H + 1)`, there exist `(H + 1)`-bounded counting
stutter-schedulers `c₁, c₂` equalizing the probability of observing `l = 1`. -/
theorem sspod_asynchronous_equalizes (H : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h₁ h₂ : Fin (H + 1)) :
    ∃ c₁ c₂ : CountingStutterScheduler (sspodMDP H) (H + 1) (Nat.succ_pos H),
      ((sspodMDP H).stutterInducedDTMC (sspodSched H p hp0 hp1) c₁.toStutterScheduler).pathProb
          (PUnit.unit, ⟨0, Nat.succ_pos H⟩, SSPODState.run h₁)
          (DTMC.untilEvent (fun _ => True) (fun x => x.2.2 = .done1)) =
        ((sspodMDP H).stutterInducedDTMC (sspodSched H p hp0 hp1) c₂.toStutterScheduler).pathProb
          (PUnit.unit, ⟨0, Nat.succ_pos H⟩, SSPODState.run h₂)
          (DTMC.untilEvent (fun _ => True) (fun x => x.2.2 = .done1)) := by
  by_cases hle : h₁.1 ≤ h₂.1
  · refine ⟨sspodPadStutter H h₁ ⟨h₂.1 - h₁.1, by omega⟩,
      sspodPadStutter H h₂ ⟨0, Nat.succ_pos H⟩, ?_⟩
    rw [sspod_padded_prob, sspod_padded_prob]
    congr 1; dsimp only; omega
  · refine ⟨sspodPadStutter H h₁ ⟨0, Nat.succ_pos H⟩,
      sspodPadStutter H h₂ ⟨h₁.1 - h₂.1, by omega⟩, ?_⟩
    rw [sspod_padded_prob, sspod_padded_prob]
    congr 1; dsimp only; omega

/-! ### Section 4 Application Formulas (`main.tex:1055-1059, 1090-1098`) -/

/-- Exact AHyperPCTL formula for the ACDB output-sequence information-leak application
(`main.tex:1055-1059`), parameterized by secret propositions `secrets`, `init`, and observable
output propositions `obs`. -/
def acdbFormula {AP : Type*} (secrets : List AP) (init : AP) (obs : List AP) :
    AHyperPCTLFormula AP :=
  let hDiff : NQFormula AP 2 :=
    .not (NQFormula.listOr (secrets.map fun h => .and (.atom h 0) (.atom h 1)))
  let obsEq : NQFormula AP 2 :=
    NQFormula.listAnd (obs.map fun a =>
      .rel .eq (.prob (.next (.atom a 0))) (.prob (.next (.atom a 1))))
  .forallSched (.ofState (.forallState 0 (.forallState 0 (.ofStut
    (.existsStut 0 (.existsStut 1 (.ofNQ
      (NQFormula.imp (.and hDiff (.and (.atom init 0) (.atom init 1)))
        (.rel .eq (ProbExpr.globally obsEq) (.const 1))))))))))

/-- Exact AHyperPCTL formula for the modular-exponentiation side-channel timing-leak application
(`main.tex:1090-1098`), parameterized by secret propositions `secrets`, `init`, and counter
propositions `jEq : Fin (m + 1) → AP`. -/
def timingLeakFormula {AP : Type*} (m : ℕ) (secrets : List AP) (init : AP)
    (jEq : Fin (m + 1) → AP) : AHyperPCTLFormula AP :=
  let hDiff : NQFormula AP 2 :=
    .not (NQFormula.listOr (secrets.map fun h => .and (.atom h 0) (.atom h 1)))
  let timeEq : NQFormula AP 2 :=
    NQFormula.listAnd ((List.finRange (m + 1)).map fun l =>
      .rel .eq (.prob (PathFormula.eventually (.atom (jEq l) 0)))
        (.prob (PathFormula.eventually (.atom (jEq l) 1))))
  .forallSched (.ofState (.forallState 0 (.forallState 0 (.ofStut
    (.existsStut 0 (.existsStut 1 (.ofNQ
      (NQFormula.imp (.and hDiff (.and (.atom init 0) (.atom init 1))) timeEq))))))))

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate 2-state, 2-action `RatMDP` witnessing joint satisfiability of the ETR model
checking reductions (`skolemized_encoding_sound_complete`,
`alg1_repaired_sound_complete_uniform`). -/
abbrev nonVacuityRatMDP : RatMDP where
  nStates := 2
  nStates_pos := by norm_num
  nActs := 2
  nActs_pos := by norm_num
  labels s := if s = 0 then [0] else [1]
  trans _ a s' :=
    if a = 0 then (if s' = 1 then 1 else 0)
    else (if s' = 0 then 1 / 2 else 1 / 2)
  trans_nonneg _ a s' := by split_ifs <;> norm_num
  enabled_nonempty _ := ⟨0, by simp⟩
  sum_eq_one_or_zero _ a := by
    left; fin_cases a <;> simp

/-- Non-trivial query `∃ σ, ∀ s₀(σ), ∃ τ₀(s₀), P(X b_{τ₀}) = 1` over `nonVacuityRatMDP`. -/
abbrev nonVacuityQuery : RestrictedQuery ℕ where
  l := 1
  stateQuants := ![.forallQ]
  n := 1
  bindState := ![0]
  body := .rel .eq (.prob (.next (.atom 1 0))) (.const 1)

/-- **Joint non-vacuity witness for Section 5 / Skolemized ETR model checking**:
there exists a non-degenerate `RatMDP` (`nStates = 2 ≥ 2`, `nActs = 2 ≥ 2`) and bound `m = 2 ≥ 2`
jointly satisfying `M.toMDP.SatisfiesUniformRestricted`, `M.toMDP.SatisfiesRestricted`,
`encFormula _ (alg1RepairedFormula ...) ∈ ETR`, and
`encFormula _ (skolemizedFormula ...) ∈ ETR`. -/
theorem witness_restricted_modelChecking_nonvacuous :
    nonVacuityRatMDP.nStates = 2 ∧
    nonVacuityRatMDP.nActs = 2 ∧
    nonVacuityRatMDP.toMDP.SatisfiesUniformRestricted 2 (by norm_num) nonVacuityQuery ∧
    nonVacuityRatMDP.toMDP.SatisfiesRestricted 2 (by norm_num) nonVacuityQuery ∧
    encFormula _ (alg1RepairedFormula nonVacuityRatMDP 2 (by norm_num) nonVacuityQuery) ∈ ETR ∧
    encFormula _ (skolemizedFormula nonVacuityRatMDP 2 (by norm_num) nonVacuityQuery) ∈ ETR := by
  have hunif :
      nonVacuityRatMDP.toMDP.SatisfiesUniformRestricted 2 (by norm_num) nonVacuityQuery := by
    classical
    let σ : Scheduler.{0} nonVacuityRatMDP.toMDP :=
      Scheduler.mkMemoryless.{0} nonVacuityRatMDP.toMDP (fun _ a => if a = 0 then 1 else 0)
        (fun _ a => by split_ifs <;> norm_num)
        (fun _ => by simp [nonVacuityRatMDP])
        (fun s a hnot => by
          exfalso; apply hnot
          rw [MDP.mem_enabledActions_iff]
          fin_cases a <;> simp [nonVacuityRatMDP])
    let c : CountingStutterScheduler nonVacuityRatMDP.toMDP 2 (by norm_num) := ⟨fun _ _ => 0⟩
    refine ⟨σ, (Scheduler.isActionSetUniform_iff σ).2
      ⟨Scheduler.mkMemoryless_isMemoryless _ _ _ _ _, fun _ _ _ _ _ _ => rfl⟩,
      fun _ => c, fun s => ?_⟩
    simp only [evalStateQuants_zero, nonVacuityQuery, RatNQFormula.toNQ_rel,
      RatProbExpr.toProbExpr_prob, RatPathFormula.toPathFormula_next, RatNQFormula.toNQ_atom,
      RatProbExpr.toProbExpr_const, DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const,
      Rat.cast_one]
    rw [DTMC.evalProbExpr_next_eq_one_iff]
    intro y hpos
    rw [MDP.inducedProductDTMC_prob, Fin.prod_univ_one] at hpos
    have hy0 : (nonVacuityRatMDP.toMDP.stutterInducedDTMC σ c.toStutterScheduler).prob
        (PUnit.unit, (⟨0, by norm_num⟩ : Fin 2), s) (y 0) =
      if (⟨0, by norm_num⟩ : Fin 2) = (y 0).2.1 then
        if (y 0).2.2 = 1 then 1 else 0 else 0 := by
      rcases hy : y 0 with ⟨u0, j0, s0⟩
      refine (stutterInducedDTMC_prob_counting nonVacuityRatMDP.toMDP _ _ _ _ _ c
        PUnit.unit u0 (⟨0, by norm_num⟩ : Fin 2) j0 s s0).trans ?_
      by_cases hs0 : s0 = 1 <;> simp [c, RatMDP.toMDP_trans, nonVacuityRatMDP, hs0]
    have hpos' : 0 < (nonVacuityRatMDP.toMDP.stutterInducedDTMC σ c.toStutterScheduler).prob
        (PUnit.unit, (⟨0, by norm_num⟩ : Fin 2), s) (y 0) := hpos
    rw [hy0] at hpos'
    have hs1 : (y 0).2.2 = 1 := by
      split_ifs at hpos' with _ hs
      · exact hs
      · linarith
      · linarith
    simp [nonVacuityRatMDP, hs1]
  have hrest : nonVacuityRatMDP.toMDP.SatisfiesRestricted 2 (by norm_num) nonVacuityQuery := by
    rcases hunif with ⟨σ, hu, cs, hall⟩
    exact ⟨σ, hu, fun s => ⟨cs, hall s⟩⟩
  refine ⟨rfl, rfl, hunif, hrest,
    (alg1_repaired_mem_ETR _ _ _ _).2 hunif,
    (restricted_modelChecking_mem_ETR _ _ _ _).2 hrest⟩

/-- **Joint non-vacuity witness for Theorem 1 (`solvable_iff_pcpRatMDP_satisfies_hyperPCTL`)**:
the concrete 2-domino PCP instance `[([true], [true, false]), ([false], [])]` (solved by `[0, 1]`)
satisfies both `Cslib.PostCorrespondence.Solvable P` and
`HyperPCTLModelChecking (pcpToRatMDP P, pcpHyperPCTLFormula)`. -/
theorem witness_pcp_reduction_nonvacuous :
    let P : List (Domino Bool) :=
      [⟨[true], [true, false]⟩, ⟨[false], []⟩]
    P.length = 2 ∧
    Solvable P ∧
    HyperPCTLModelChecking (pcpToRatMDP P, pcpHyperPCTLFormula) := by
  intro P
  have hsolv : Solvable P := ⟨P, by decide, fun _ h => h, by decide⟩
  exact ⟨rfl, hsolv, (solvable_iff_pcpRatMDP_satisfies_hyperPCTL P).1 hsolv⟩

end Papers.arxiv_2307_05282

end
