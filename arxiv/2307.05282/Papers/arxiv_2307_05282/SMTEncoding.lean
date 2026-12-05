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

public import Papers.arxiv_2307_05282.UntilSystem
public import Papers.arxiv_2307_05282.RatMDP
public import CslibFrontier.Logics.RealArithmetic.Basic
public import CslibFrontier.Computability.Complexity.Problems.RealArithmetic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 & Appendix SMT Encoding for Restricted AHyperPCTL Model Checking

This module formalizes the SMT encoding of Section 5 and the Appendix (`main.tex:1101-1315`,
`1431-1570`, Algorithms 1–4) into integer-polynomial real arithmetic
(`Cslib.Logic.RealArithmetic.Formula`) and the existential theory of the reals
(`Cslib.Complexity.ETR`).

## Main definitions

* `RestrictedQuery`, `MDP.SatisfiesRestricted`, `MDP.SatisfiesUniformRestricted`: restricted
  AHyperPCTL model checking over action-set-uniform memoryless schedulers and `m`-bounded
  counting stutter-schedulers (`main.tex:1106-1120`), contrasting exact AHyperPCTL quantifier
  order (`∃ σ, Q₁ s₁ … Qₗ sₗ, ∃ τ`) with the uniform order (`∃ σ, ∃ τ, Q₁ s₁ … Qₗ sₗ`) encoded
  by literal Algorithm 1 (`main.tex:1139, 1160-1164`).
* `ExpVar`, `phiSingleSched`: reusable real-arithmetic variable types and scheduler constraints
  for Section 5 and Appendix Algorithms 1–4.

## Main results

* `alg1_literal_universal_state_counterexample`: concrete 2-state, 1-action MDP disproving the
  literal soundness/completeness claim of Algorithm 1 (`main.tex:1139, 1160-1164, 1246`) in the
  presence of universal state quantifiers (Finding 1).
* `satisfiesRestricted_iff_uniform_of_exists`: for purely existential state quantifiers, exact
  and uniform restricted semantics coincide.
* `card_expVar`, `subNQs_card_add_subProbs_card_le_size`: exact variable-count formulas for the
  experiment block (`main.tex:1310`).
-/

public section

namespace Papers.arxiv_2307_05282

open scoped BigOperators
open Cslib.Logic.RealArithmetic Cslib.Complexity

/-! ### Restricted Model Checking Queries (`main.tex:1104-1120`) -/

/-- Quantifier polarity (`∀` or `∃`) for state quantifiers in Algorithm 1. -/
inductive QuantKind where
  /-- Universal quantifier `∀`. -/
  | forallQ
  /-- Existential quantifier `∃`. -/
  | existsQ
  deriving DecidableEq, Repr

/-- Input query to the Section 5 existential-scheduler, existential-stutter SMT algorithm
(`main.tex:1106-1167`): a single `∃ σ` over action-set-uniform memoryless schedulers, `l` state
quantifiers `stateQuants`, `n` existential `m`-bounded counting stutter-scheduler quantifiers
bound via `bindState`, and a quantifier-free rational-arithmetic body `body`. -/
@[ext]
structure RestrictedQuery (AP : Type*) where
  /-- Number `l` of state quantifiers. -/
  l : ℕ
  /-- Polarity (`∀` or `∃`) of each state quantifier `Q₁, …, Qₗ`. -/
  stateQuants : Fin l → QuantKind
  /-- Number `n` of existential stutter-scheduler quantifiers. -/
  n : ℕ
  /-- State variable index `k_i ∈ Fin l` bound by the `i`-th stutter quantifier. -/
  bindState : Fin n → Fin l
  /-- Quantifier-free body `φ^{nq}` over `n` experiments. -/
  body : RatNQFormula AP n

/-- Evaluate a finite prefix of `∀`/`∃` state quantifiers over a state space `S`. -/
@[expose]
def evalStateQuants {S : Type*} :
    ∀ {l : ℕ}, (Fin l → QuantKind) → ((Fin l → S) → Prop) → Prop
  | 0, _, P => P Fin.elim0
  | _ + 1, qs, P =>
    match qs 0 with
    | .forallQ => ∀ s : S, evalStateQuants (fun i => qs i.succ) (fun rest => P (Fin.cons s rest))
    | .existsQ => ∃ s : S, evalStateQuants (fun i => qs i.succ) (fun rest => P (Fin.cons s rest))

@[simp]
theorem evalStateQuants_zero {S : Type*} (qs : Fin 0 → QuantKind) (P : (Fin 0 → S) → Prop) :
    evalStateQuants qs P ↔ P Fin.elim0 := Iff.rfl

theorem evalStateQuants_succ {S : Type*} {l : ℕ} (qs : Fin (l + 1) → QuantKind)
    (P : (Fin (l + 1) → S) → Prop) :
    evalStateQuants qs P ↔
      match qs 0 with
      | .forallQ =>
        ∀ s : S, evalStateQuants (fun i => qs i.succ) (fun rest => P (Fin.cons s rest))
      | .existsQ =>
        ∃ s : S, evalStateQuants (fun i => qs i.succ) (fun rest => P (Fin.cons s rest)) :=
  Iff.rfl

theorem evalStateQuants_congr {S : Type*} {l : ℕ} (qs : Fin l → QuantKind)
    {P Q : (Fin l → S) → Prop} (h : ∀ sVec, P sVec ↔ Q sVec) :
    evalStateQuants qs P ↔ evalStateQuants qs Q := by
  induction l with
  | zero => exact h Fin.elim0
  | succ l ih =>
    unfold evalStateQuants
    cases qs 0
    · exact forall_congr' fun s => ih _ fun rest => h (Fin.cons s rest)
    · exact exists_congr fun s => ih _ fun rest => h (Fin.cons s rest)

/-- Build the corresponding `RatStutterFormula` with `n` existential stutter quantifiers. -/
private def buildExistsStuts {AP : Type*} {l : ℕ} :
    ∀ {n k : ℕ}, (Fin n → Fin l) → RatNQFormula AP (k + n) → RatStutterFormula AP l k
  | 0, _, _, body => .ofNQ body
  | n + 1, k, bindS, body =>
    .existsStut (bindS 0)
      (buildExistsStuts (fun i => bindS i.succ)
        (cast (by congr 1; omega) body))

/-- Build the corresponding `RatStateFormula` with `l` state quantifiers bound to scheduler `0`. -/
private def buildStateQuants {AP : Type*} :
    ∀ {l k : ℕ}, (Fin l → QuantKind) → RatStutterFormula AP (k + l) 0 →
      RatStateFormula AP 1 k
  | 0, _, _, stut => .ofStut stut
  | l + 1, k, qs, stut =>
    let tail := buildStateQuants (fun i => qs i.succ) (cast (by congr 1; omega) stut)
    match qs 0 with
    | .forallQ => .forallState 0 tail
    | .existsQ => .existsState 0 tail

/-- Canonical embedding of a `RestrictedQuery AP` as a closed `RatAHyperPCTLFormula AP`
with a single `∃ σ` prefix, state quantifiers `q.stateQuants`, and `q.n` existential stutter
quantifiers. -/
def RestrictedQuery.toRatAHyperPCTL {AP : Type*} (q : RestrictedQuery AP) :
    RatAHyperPCTLFormula AP :=
  let stut : RatStutterFormula AP q.l 0 :=
    buildExistsStuts (k := 0) q.bindState (cast (by rw [Nat.zero_add]) q.body)
  let st : RatStateFormula AP 1 0 :=
    buildStateQuants (k := 0) q.stateQuants (cast (by rw [Nat.zero_add]) stut)
  .existsSched (.ofState st)

/-- Exact restricted AHyperPCTL semantics (`main.tex:1106-1110`):
`∃ σ` (action-set-uniform memoryless), `Q₁ s₁ … Qₗ sₗ`, `∃ τ₁ … τₙ` (`m`-bounded counting). -/
@[expose]
def MDP.SatisfiesRestricted {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (m : ℕ) (hm : 0 < m)
    (q : RestrictedQuery AP) : Prop :=
  ∃ σ : Scheduler.{0} M, σ.IsActionSetUniform ∧
    evalStateQuants q.stateQuants fun sVec =>
      ∃ cs : Fin q.n → CountingStutterScheduler M m hm,
        (M.inducedProductDTMC (fun _ => σ) (fun i => (cs i).toStutterScheduler)).satNQ
          (fun i => (σ.init (sVec (q.bindState i)),
            (cs i).toStutterScheduler.init (sVec (q.bindState i)), sVec (q.bindState i)))
          q.body.toNQ

/-- Uniform-stutter restricted semantics encoded by literal Algorithm 1
(`main.tex:1139, 1160-1164`): `∃ σ`, `∃ τ₁ … τₙ`, `Q₁ s₁ … Qₗ sₗ`, where a single tuple of
counting stutter-schedulers `τ₁, …, τₙ` is chosen once outside all state quantifiers. -/
@[expose]
def MDP.SatisfiesUniformRestricted {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (m : ℕ) (hm : 0 < m)
    (q : RestrictedQuery AP) : Prop :=
  ∃ σ : Scheduler.{0} M, σ.IsActionSetUniform ∧
    ∃ cs : Fin q.n → CountingStutterScheduler M m hm,
      evalStateQuants q.stateQuants fun sVec =>
        (M.inducedProductDTMC (fun _ => σ) (fun i => (cs i).toStutterScheduler)).satNQ
          (fun i => (σ.init (sVec (q.bindState i)),
            (cs i).toStutterScheduler.init (sVec (q.bindState i)), sVec (q.bindState i)))
          q.body.toNQ

private theorem evalStateQuants_exists_comm_of_existsQ {S Y : Type*} {l : ℕ}
    (qs : Fin l → QuantKind) (hq : ∀ i, qs i = .existsQ) (P : (Fin l → S) → Y → Prop) :
    evalStateQuants qs (fun sVec => ∃ y, P sVec y) ↔
      ∃ y, evalStateQuants qs (fun sVec => P sVec y) := by
  induction l with
  | zero => simp [evalStateQuants]
  | succ l ih =>
    unfold evalStateQuants
    rw [hq 0]
    simp only
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨y, hy⟩ := (ih (fun i => qs i.succ) (fun i => hq i.succ)
        (fun rest y => P (Fin.cons s rest) y)).1 hs
      exact ⟨y, s, hy⟩
    · rintro ⟨y, s, hs⟩
      exact ⟨s, (ih (fun i => qs i.succ) (fun i => hq i.succ)
        (fun rest y => P (Fin.cons s rest) y)).2 ⟨y, hs⟩⟩

/-- When every state quantifier in `q` is existential, exact AHyperPCTL restricted semantics
and uniform Algorithm 1 semantics coincide. -/
theorem satisfiesRestricted_iff_uniform_of_exists {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (m : ℕ) (hm : 0 < m)
    (q : RestrictedQuery AP) (hex : ∀ i, q.stateQuants i = .existsQ) :
    M.SatisfiesRestricted m hm q ↔ M.SatisfiesUniformRestricted m hm q := by
  unfold MDP.SatisfiesRestricted MDP.SatisfiesUniformRestricted
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  exact evalStateQuants_exists_comm_of_existsQ q.stateQuants hex _

/-! ### Finding 1 Counterexample: Literal Algorithm 1 with Universal State Quantifiers -/

/-- A 2-state, 1-action deterministic MDP (`s₀` labeled `0` transitioning to `s₁` labeled `1`,
and `s₁` self-looping) used to refute the literal soundness/completeness of Algorithm 1 under
universal state quantifiers (`main.tex:1139, 1160-1164, 1246`). -/
abbrev finding1MDP : RatMDP where
  nStates := 2
  nStates_pos := by norm_num
  nActs := 1
  nActs_pos := by norm_num
  labels s := if s = 0 then [0] else [1]
  trans _ _ s' := if s' = 1 then 1 else 0
  trans_nonneg _ _ s' := by split_ifs <;> norm_num
  enabled_nonempty _ := ⟨0, by simp⟩
  sum_eq_one_or_zero _ _ := Or.inl (by simp)

/-- Query `∃ σ, ∀ s₀(σ), ∀ s₁(σ), ∃ τ₀(s₀), ∃ τ₁(s₁), a_{τ₀} → ((b_{τ₁} → P(X b_{τ₀}) = 1) ∧
(a_{τ₁} → P(X a_{τ₀}) = 1))` witnessing Finding 1 for `m = 2`. -/
abbrev finding1Query : RestrictedQuery ℕ where
  l := 2
  stateQuants := ![.forallQ, .forallQ]
  n := 2
  bindState := ![0, 1]
  body :=
    RatNQFormula.imp (.atom 0 0)
      (.and
        (RatNQFormula.imp (.atom 1 1)
          (.rel .eq (.prob (.next (.atom 1 0))) (.const 1)))
        (RatNQFormula.imp (.atom 0 1)
          (.rel .eq (.prob (.next (.atom 0 0))) (.const 1))))

private theorem finding1MDP_stutter_prob (σ : Scheduler.{0} finding1MDP.toMDP)
    (c : CountingStutterScheduler finding1MDP.toMDP 2 (by norm_num))
    (q q' : σ.Mode) (j' : Fin 2) (s' : Fin 2) :
    (finding1MDP.toMDP.stutterInducedDTMC σ c.toStutterScheduler).prob
        (q, (⟨0, by norm_num⟩ : Fin 2), (0 : Fin 2)) (q', j', s') =
      by classical
         exact
           if c.dur 0 0 = 0 then
             if q' = σ.modef q 0 ∧ j' = 0 ∧ s' = 1 then 1 else 0
           else
             if q' = q ∧ j' = 1 ∧ s' = 0 then 1 else 0 := by
  classical
  have hact0 : σ.act q 0 0 = 1 := by
    have hsum := σ.sum_act_eq_one q 0
    simpa [Fin.sum_univ_one] using hsum
  have hbase := MDP.stutterInducedDTMC_prob_add finding1MDP.toMDP σ c.toStutterScheduler
    q q' (⟨0, by norm_num⟩ : Fin 2) j' 0 s'
  have hst := MDP.stutProb_eq σ c.toStutterScheduler q (⟨0, by norm_num⟩ : Fin 2) j' 0
  have hco := MDP.contProb_eq finding1MDP.toMDP σ c.toStutterScheduler q
    (⟨0, by norm_num⟩ : Fin 2) j' 0 s'
  refine hbase.trans ?_
  rw [hst, hco]
  simp only [Fin.sum_univ_one, hact0, one_mul, RatMDP.toMDP_trans]
  have hd : c.dur 0 0 = 0 ∨ c.dur 0 0 = 1 := by
    rcases c.dur 0 0 with ⟨v, hv⟩
    interval_cases v
    · left; rfl
    · right; rfl
  rcases hd with h0 | h1
  · have hm0 : (c.toStutterScheduler.modef (⟨0, by norm_num⟩ : Fin 2) 0 0 = j') ↔ j' = 0 := by
      rw [show (c.toStutterScheduler.modef (⟨0, by norm_num⟩ : Fin 2) 0 0 = j') ↔
          ((if h : (0 : ℕ) < (c.dur 0 0).1 then ⟨0 + 1, lt_of_le_of_lt h (c.dur 0 0).2⟩ else
            (⟨0, by norm_num⟩ : Fin 2)) = j') from Iff.rfl]
      have hnot : ¬ ((0 : ℕ) < (c.dur 0 0).1) := by rw [h0]; simp
      simp only [hnot, ↓reduceDIte]
      change (0 : Fin 2) = j' ↔ j' = 0; exact eq_comm
    have ha0s : c.toStutterScheduler.act (⟨0, by norm_num⟩ : Fin 2) 0 0 .stutter = 0 := by
      rw [CountingStutterScheduler.toStutterScheduler_act_stutter]; simp [h0]
    have ha0p : c.toStutterScheduler.act (⟨0, by norm_num⟩ : Fin 2) 0 0 .proceed = 1 := by
      rw [CountingStutterScheduler.toStutterScheduler_act_proceed]; simp [h0]
    simp only [h0, ↓reduceIte, hm0, ha0s, ha0p, ite_self, zero_add, finding1MDP]
    by_cases hq' : q' = σ.modef q 0 <;> by_cases hj' : j' = 0 <;> by_cases hs' : s' = 1 <;>
      simp [hq', hj', hs']
  · have hm1 : (c.toStutterScheduler.modef (⟨0, by norm_num⟩ : Fin 2) 0 0 = j') ↔ j' = 1 := by
      rw [show (c.toStutterScheduler.modef (⟨0, by norm_num⟩ : Fin 2) 0 0 = j') ↔
          ((if h : (0 : ℕ) < (c.dur 0 0).1 then ⟨0 + 1, lt_of_le_of_lt h (c.dur 0 0).2⟩ else
            (⟨0, by norm_num⟩ : Fin 2)) = j') from Iff.rfl]
      have hpos : (0 : ℕ) < (c.dur 0 0).1 := by rw [h1]; exact Nat.zero_lt_one
      simp only [hpos, ↓reduceDIte]
      change (1 : Fin 2) = j' ↔ j' = 1; exact eq_comm
    have ha1s : c.toStutterScheduler.act (⟨0, by norm_num⟩ : Fin 2) 0 0 .stutter = 1 := by
      rw [CountingStutterScheduler.toStutterScheduler_act_stutter]; simp [h1]
    have ha1p : c.toStutterScheduler.act (⟨0, by norm_num⟩ : Fin 2) 0 0 .proceed = 0 := by
      rw [CountingStutterScheduler.toStutterScheduler_act_proceed]; simp [h1]
    simp only [h1, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, hm1, ha1s, ha1p,
      zero_mul, ite_self, add_zero]
    by_cases hq' : q' = q <;> by_cases hj' : j' = 1 <;> by_cases hs' : s' = 0 <;>
      simp [hq', hj', hs']

private theorem finding1MDP_next_prob_eq_one
    (σ : Scheduler.{0} finding1MDP.toMDP)
    (c₀ c₁ : CountingStutterScheduler finding1MDP.toMDP 2 (by norm_num))
    (s₁ : Fin 2) (a : ℕ) (hd : (a = 1 ∧ c₀.dur 0 0 = 0) ∨ (a = 0 ∧ c₀.dur 0 0 = 1)) :
    let D := finding1MDP.toMDP.inducedProductDTMC (fun _ : Fin 2 => σ)
      (fun i => (![c₀, c₁] i).toStutterScheduler)
    D.evalProbExpr (fun i => (σ.init (![(0 : Fin 2), s₁] i),
      (![c₀, c₁] i).toStutterScheduler.init (![(0 : Fin 2), s₁] i),
      ![(0 : Fin 2), s₁] i)) (.prob (.next (.atom a 0))) = 1 := by
  intro D
  rw [DTMC.evalProbExpr_next_eq_one_iff]
  intro y hpos
  rw [MDP.inducedProductDTMC_prob, Fin.prod_univ_two] at hpos
  rcases hy0 : y 0 with ⟨q', j', s'⟩
  have hp0 : 0 < (finding1MDP.toMDP.stutterInducedDTMC σ c₀.toStutterScheduler).prob
      (σ.init 0, (⟨0, by norm_num⟩ : Fin 2), (0 : Fin 2)) (q', j', s') := by
    by_contra hle; push Not at hle
    have hz := le_antisymm hle (DTMC.prob_nonneg _ _ _)
    have hpos' : 0 < (finding1MDP.toMDP.stutterInducedDTMC σ c₀.toStutterScheduler).prob
        (σ.init 0, (⟨0, by norm_num⟩ : Fin 2), (0 : Fin 2)) (q', j', s') *
        (finding1MDP.toMDP.stutterInducedDTMC σ c₁.toStutterScheduler).prob
          (σ.init s₁, (⟨0, by norm_num⟩ : Fin 2), s₁) (y 1) := by
      simpa [hy0, CountingStutterScheduler.toStutterScheduler_init] using hpos
    rw [hz, zero_mul] at hpos'
    exact lt_irrefl 0 hpos'
  have hst := finding1MDP_stutter_prob σ c₀ (σ.init 0) q' j' s'
  rcases hd with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
  · rw [h0] at hst; simp only [↓reduceIte] at hst; rw [hst] at hp0
    have hs'1 : s' = 1 := by
      split_ifs at hp0 with hcond
      · exact hcond.2.2
      · linarith
    simp [D, hy0, hs'1, finding1MDP]
  · have hne0 : c₀.dur 0 0 ≠ 0 := by rw [h1]; decide
    rw [ite_eq_right hne0] at hst; rw [hst] at hp0
    have hs'0 : s' = 0 := by
      split_ifs at hp0 with hcond
      · exact hcond.2.2
      · linarith
    simp [D, hy0, hs'0, finding1MDP]

/-- **Finding 1 Counterexample (`main.tex:1139, 1160-1164, 1246`)**: Algorithm 1 allocates a single
global stutter-scheduler tuple outside all state quantifiers, encoding `SatisfiesUniformRestricted`
rather than `SatisfiesRestricted`. On `finding1MDP` with `m = 2`, `finding1Query` holds under exact
AHyperPCTL semantics (`SatisfiesRestricted`) but fails under literal Algorithm 1 semantics
(`SatisfiesUniformRestricted`). -/
theorem alg1_literal_universal_state_counterexample :
    finding1MDP.toMDP.SatisfiesRestricted 2 (by norm_num) finding1Query ∧
    ¬ finding1MDP.toMDP.SatisfiesUniformRestricted 2 (by norm_num) finding1Query := by
  constructor
  · let σ : Scheduler.{0} finding1MDP.toMDP :=
      Scheduler.mkMemoryless.{0} finding1MDP.toMDP (fun _ _ => 1)
        (fun _ _ => by norm_num) (fun _ => by simp)
        (fun s α hnot => by
          exfalso; apply hnot
          rw [MDP.mem_enabledActions_iff]
          simp [finding1MDP, Fin.sum_univ_two])
    refine ⟨σ, (Scheduler.isActionSetUniform_iff σ).2
      ⟨Scheduler.mkMemoryless_isMemoryless _ _ _ _ _, fun _ _ _ _ _ _ => rfl⟩, ?_⟩
    intro s₀ s₁
    let c0 : CountingStutterScheduler finding1MDP.toMDP 2 (by norm_num) := ⟨fun _ _ => 0⟩
    let c1 : CountingStutterScheduler finding1MDP.toMDP 2 (by norm_num) := ⟨fun _ _ => 1⟩
    by_cases hs₀ : s₀ = 0
    · subst hs₀
      by_cases hs₁ : s₁ = 0
      · subst hs₁
        refine ⟨![c1, c0], ?_⟩
        have h1 := finding1MDP_next_prob_eq_one σ c1 c0 0 0 (Or.inr ⟨rfl, rfl⟩)
        have hinit : (fun i : Fin 2 =>
            (σ.init ((Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
              (![(0 : Fin 2), 1] i)),
            (![c1, c0] i).toStutterScheduler.init
              ((Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
                (![(0 : Fin 2), 1] i)),
            (Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
              (![(0 : Fin 2), 1] i))) =
            (fun i : Fin 2 => (σ.init (![(0 : Fin 2), 0] i),
              (![c1, c0] i).toStutterScheduler.init (![(0 : Fin 2), 0] i),
              ![(0 : Fin 2), 0] i)) := by
          funext i; fin_cases i <;> rfl
        simp only [finding1Query, RatNQFormula.toNQ_imp, RatNQFormula.toNQ_and,
          RatNQFormula.toNQ_atom, RatNQFormula.toNQ_rel, RatProbExpr.toProbExpr_prob,
          RatPathFormula.toPathFormula_next, RatProbExpr.toProbExpr_const, DTMC.satNQ_imp,
          DTMC.satNQ_and, DTMC.satNQ_atom, DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const,
          Rat.cast_one]
        rw [hinit]
        intro _
        refine ⟨fun h => by simp [finding1MDP] at h, fun _ => ?_⟩
        simpa using h1
      · have hs₁1 : s₁ = 1 := by
          rcases s₁ with ⟨v, hv⟩; interval_cases v
          · exact (hs₁ rfl).elim
          · rfl
        subst hs₁1
        refine ⟨![c0, c0], ?_⟩
        have h0 := finding1MDP_next_prob_eq_one σ c0 c0 1 1 (Or.inl ⟨rfl, rfl⟩)
        have hinit : (fun i : Fin 2 =>
            (σ.init ((Fin.cons (0 : Fin 2) (Fin.cons (1 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
              (![(0 : Fin 2), 1] i)),
            (![c0, c0] i).toStutterScheduler.init
              ((Fin.cons (0 : Fin 2) (Fin.cons (1 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
                (![(0 : Fin 2), 1] i)),
            (Fin.cons (0 : Fin 2) (Fin.cons (1 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
              (![(0 : Fin 2), 1] i))) =
            (fun i : Fin 2 => (σ.init (![(0 : Fin 2), 1] i),
              (![c0, c0] i).toStutterScheduler.init (![(0 : Fin 2), 1] i),
              ![(0 : Fin 2), 1] i)) := by
          funext i; fin_cases i <;> rfl
        simp only [finding1Query, RatNQFormula.toNQ_imp, RatNQFormula.toNQ_and,
          RatNQFormula.toNQ_atom, RatNQFormula.toNQ_rel, RatProbExpr.toProbExpr_prob,
          RatPathFormula.toPathFormula_next, RatProbExpr.toProbExpr_const, DTMC.satNQ_imp,
          DTMC.satNQ_and, DTMC.satNQ_atom, DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const,
          Rat.cast_one]
        rw [hinit]
        intro _
        refine ⟨fun _ => by simpa using h0, fun h => by simp [finding1MDP] at h⟩
    · refine ⟨![c0, c0], ?_⟩
      simp only [finding1Query, RatNQFormula.toNQ_imp, RatNQFormula.toNQ_atom, DTMC.satNQ_imp,
        DTMC.satNQ_atom, MDP.inducedProductDTMC_label_iff, RatMDP.toMDP_label, finding1MDP]
      intro ha
      simp [hs₀] at ha
  · rintro ⟨σ, _, cs, hall⟩
    have hd : (cs 0).dur 0 0 = 0 ∨ (cs 0).dur 0 0 = 1 := by
      rcases (cs 0).dur 0 0 with ⟨v, hv⟩
      interval_cases v
      · left; rfl
      · right; rfl
    rcases hd with h0 | h1
    · have h00 := hall 0 0
      simp only [finding1Query, RatNQFormula.toNQ_imp, RatNQFormula.toNQ_and,
        RatNQFormula.toNQ_atom, RatNQFormula.toNQ_rel, RatProbExpr.toProbExpr_prob,
        RatPathFormula.toPathFormula_next, RatProbExpr.toProbExpr_const, DTMC.satNQ_imp,
        DTMC.satNQ_and, DTMC.satNQ_atom, DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const,
        Rat.cast_one, MDP.inducedProductDTMC_label_iff, RatMDP.toMDP_label] at h00
      have hprob := (h00 (by simp)).2 (by simp)
      rw [DTMC.evalProbExpr_next_eq_one_iff] at hprob
      let y0 : σ.Mode × (cs 0).toStutterScheduler.Mode × Fin 2 :=
        (σ.modef (σ.init 0) 0, (0 : Fin 2), (1 : Fin 2))
      let y1 : σ.Mode × (cs 1).toStutterScheduler.Mode × Fin 2 :=
        if (cs 1).dur 0 0 = 0 then (σ.modef (σ.init 0) 0, (0 : Fin 2), (1 : Fin 2))
        else (σ.init 0, (1 : Fin 2), (0 : Fin 2))
      let y : ∀ i : Fin 2, σ.Mode × (cs i).toStutterScheduler.Mode × Fin 2 := fun i =>
        match i with
        | ⟨0, _⟩ => y0
        | ⟨1, _⟩ => y1
      have hpos : 0 < (finding1MDP.toMDP.inducedProductDTMC (fun _ => σ)
          (fun i => (cs i).toStutterScheduler)).prob
            (fun i => (σ.init 0, (cs i).toStutterScheduler.init 0, (0 : Fin 2))) y := by
        rw [MDP.inducedProductDTMC_prob, Fin.prod_univ_two]
        refine mul_pos ?_ ?_
        · have hst := finding1MDP_stutter_prob σ (cs 0) (σ.init 0)
            (σ.modef (σ.init 0) 0) (0 : Fin 2) (1 : Fin 2)
          rw [h0] at hst
          simp only [↓reduceIte, and_self] at hst
          change 0 < (finding1MDP.toMDP.stutterInducedDTMC σ (cs 0).toStutterScheduler).prob
            (σ.init 0, (⟨0, by norm_num⟩ : Fin 2), (0 : Fin 2))
            (σ.modef (σ.init 0) 0, (0 : Fin 2), (1 : Fin 2))
          linarith
        · by_cases hc1 : (cs 1).dur 0 0 = 0
          · have hst := finding1MDP_stutter_prob σ (cs 1) (σ.init 0)
              (σ.modef (σ.init 0) 0) (0 : Fin 2) (1 : Fin 2)
            rw [hc1] at hst
            simp only [↓reduceIte, and_self] at hst
            have hy1 : y 1 = (σ.modef (σ.init 0) 0, (0 : Fin 2), (1 : Fin 2)) := by
              change (if (cs 1).dur 0 0 = 0 then (σ.modef (σ.init 0) 0, (0 : Fin 2), (1 : Fin 2))
                else (σ.init 0, (1 : Fin 2), (0 : Fin 2))) = _
              rw [ite_eq_left hc1]
            change 0 < (finding1MDP.toMDP.stutterInducedDTMC σ (cs 1).toStutterScheduler).prob
              (σ.init 0, (⟨0, by norm_num⟩ : Fin 2), (0 : Fin 2)) (y 1)
            rw [hy1]; exact hst.symm ▸ zero_lt_one
          · have hst := finding1MDP_stutter_prob σ (cs 1) (σ.init 0)
              (σ.init 0) (1 : Fin 2) (0 : Fin 2)
            rw [ite_eq_right hc1] at hst
            simp only [↓reduceIte, and_self] at hst
            have hy1 : y 1 = (σ.init 0, (1 : Fin 2), (0 : Fin 2)) := by
              change (if (cs 1).dur 0 0 = 0 then (σ.modef (σ.init 0) 0, (0 : Fin 2), (1 : Fin 2))
                else (σ.init 0, (1 : Fin 2), (0 : Fin 2))) = _
              rw [ite_eq_right hc1]
            change 0 < (finding1MDP.toMDP.stutterInducedDTMC σ (cs 1).toStutterScheduler).prob
              (σ.init 0, (⟨0, by norm_num⟩ : Fin 2), (0 : Fin 2)) (y 1)
            rw [hy1]; exact hst.symm ▸ zero_lt_one
      have hinit : (fun i : Fin 2 =>
          (σ.init ((Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
            (![(0 : Fin 2), 1] i)),
          (cs i).toStutterScheduler.init
            ((Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
              (![(0 : Fin 2), 1] i)),
          (Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
            (![(0 : Fin 2), 1] i))) =
          (fun i : Fin 2 => (σ.init 0, (cs i).toStutterScheduler.init 0, (0 : Fin 2))) := by
        funext i; fin_cases i <;> rfl
      rw [hinit] at hprob
      have hsat := hprob y hpos
      simp [y, y0, finding1MDP] at hsat
    · have h01 := hall 0 1
      simp only [finding1Query, RatNQFormula.toNQ_imp, RatNQFormula.toNQ_and,
        RatNQFormula.toNQ_atom, RatNQFormula.toNQ_rel, RatProbExpr.toProbExpr_prob,
        RatPathFormula.toPathFormula_next, RatProbExpr.toProbExpr_const, DTMC.satNQ_imp,
        DTMC.satNQ_and, DTMC.satNQ_atom, DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const,
        Rat.cast_one, MDP.inducedProductDTMC_label_iff, RatMDP.toMDP_label] at h01
      have hprob := (h01 (by simp)).1 (by simp)
      rw [DTMC.evalProbExpr_next_eq_one_iff] at hprob
      have hstep1 : ∃ z : σ.Mode × (cs 1).toStutterScheduler.Mode × Fin 2,
          0 < (finding1MDP.toMDP.stutterInducedDTMC σ (cs 1).toStutterScheduler).prob
            (σ.init 1, (cs 1).toStutterScheduler.init 1, 1) z := by
        by_contra hno; push Not at hno
        have hsum := ((finding1MDP.toMDP.stutterInducedDTMC σ
          (cs 1).toStutterScheduler).chain
            (σ.init 1, (cs 1).toStutterScheduler.init 1, 1)).tsum_coe
        have hz : ∀ z, (finding1MDP.toMDP.stutterInducedDTMC σ
            (cs 1).toStutterScheduler).chain
              (σ.init 1, (cs 1).toStutterScheduler.init 1, 1) z = 0 := by
          intro z
          have h0 : (finding1MDP.toMDP.stutterInducedDTMC σ
              (cs 1).toStutterScheduler).prob
                (σ.init 1, (cs 1).toStutterScheduler.init 1, 1) z = 0 :=
            le_antisymm (hno z) (DTMC.prob_nonneg _ _ _)
          rw [DTMC.prob_eq_toReal, ENNReal.toReal_eq_zero_iff] at h0
          exact h0.resolve_right (PMF.apply_ne_top _ _)
        rw [tsum_congr hz, tsum_zero] at hsum
        exact zero_ne_one hsum
      obtain ⟨z1, hz1⟩ := hstep1
      let y0 : σ.Mode × (cs 0).toStutterScheduler.Mode × Fin 2 :=
        (σ.init 0, (1 : Fin 2), (0 : Fin 2))
      let y : ∀ i : Fin 2, σ.Mode × (cs i).toStutterScheduler.Mode × Fin 2 := fun i =>
        match i with
        | ⟨0, _⟩ => y0
        | ⟨1, _⟩ => z1
      have hpos : 0 < (finding1MDP.toMDP.inducedProductDTMC (fun _ => σ)
          (fun i => (cs i).toStutterScheduler)).prob
            (fun i => (σ.init (![(0 : Fin 2), 1] i),
              (cs i).toStutterScheduler.init (![(0 : Fin 2), 1] i),
              ![(0 : Fin 2), 1] i)) y := by
        rw [MDP.inducedProductDTMC_prob, Fin.prod_univ_two]
        refine mul_pos ?_ ?_
        · have hst := finding1MDP_stutter_prob σ (cs 0) (σ.init 0)
            (σ.init 0) (1 : Fin 2) (0 : Fin 2)
          have hne0 : (cs 0).dur 0 0 ≠ 0 := by rw [h1]; decide
          rw [ite_eq_right hne0] at hst
          simp only [↓reduceIte, and_self] at hst
          change 0 < (finding1MDP.toMDP.stutterInducedDTMC σ (cs 0).toStutterScheduler).prob
            (σ.init 0, (⟨0, by norm_num⟩ : Fin 2), (0 : Fin 2))
            (σ.init 0, (1 : Fin 2), (0 : Fin 2))
          linarith
        · exact hz1
      have hinit : (fun i : Fin 2 =>
          (σ.init ((Fin.cons (0 : Fin 2) (Fin.cons (1 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
            (![(0 : Fin 2), 1] i)),
          (cs i).toStutterScheduler.init
            ((Fin.cons (0 : Fin 2) (Fin.cons (1 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
              (![(0 : Fin 2), 1] i)),
          (Fin.cons (0 : Fin 2) (Fin.cons (1 : Fin 2) Fin.elim0) : Fin 2 → Fin 2)
            (![(0 : Fin 2), 1] i))) =
          (fun i : Fin 2 => (σ.init (![(0 : Fin 2), 1] i),
            (cs i).toStutterScheduler.init (![(0 : Fin 2), 1] i),
            ![(0 : Fin 2), 1] i)) := by
        funext i; fin_cases i <;> rfl
      rw [hinit] at hprob
      have hsat := hprob y hpos
      simp [y, y0, finding1MDP] at hsat

/-! ### `Cslib.Logic.RealArithmetic` Formula and Term Combinators -/

section RACombinators

variable {N : ℕ}

/-- Polynomial subtraction `a - b` in `Cslib.Logic.RealArithmetic.Term`. -/
def raSub (a b : Term N) : Term N := .add a (.mul (.const (-1)) b)

@[simp]
theorem raSub_eval (x : Fin N → ℝ) (a b : Term N) :
    (raSub a b).eval x = a.eval x - b.eval x := by
  simp [raSub, Term.eval]; ring

/-- Truth constant `⊤` in `Cslib.Logic.RealArithmetic.Formula`. -/
def raTrue : Formula N := .not .false

@[simp]
theorem mem_raTrue (x : Fin N → ℝ) : x ∈ (raTrue (N := N)).solutionSet := by
  simp [raTrue, Formula.solutionSet]

/-- Implication `p → q` in `Cslib.Logic.RealArithmetic.Formula`. -/
def raImp (p q : Formula N) : Formula N := .or (.not p) q

@[simp]
theorem mem_raImp (x : Fin N → ℝ) (p q : Formula N) :
    x ∈ (raImp p q).solutionSet ↔ (x ∈ p.solutionSet → x ∈ q.solutionSet) := by
  simp [raImp, Formula.solutionSet, imp_iff_not_or]

/-- Biconditional `p ↔ q` in `Cslib.Logic.RealArithmetic.Formula`. -/
def raIff (p q : Formula N) : Formula N := .and (raImp p q) (raImp q p)

@[simp]
theorem mem_raIff (x : Fin N → ℝ) (p q : Formula N) :
    x ∈ (raIff p q).solutionSet ↔ (x ∈ p.solutionSet ↔ x ∈ q.solutionSet) := by
  simp [raIff, Formula.solutionSet, iff_iff_implies_and_implies]

/-- Equality `a = b` in `Cslib.Logic.RealArithmetic.Formula`. -/
def raEq (a b : Term N) : Formula N := .eqZero (raSub a b)

@[simp]
theorem mem_raEq (x : Fin N → ℝ) (a b : Term N) :
    x ∈ (raEq a b).solutionSet ↔ a.eval x = b.eval x := by
  simp [raEq, Formula.solutionSet, sub_eq_zero]

/-- Strict inequality `a < b` in `Cslib.Logic.RealArithmetic.Formula`. -/
def raLt (a b : Term N) : Formula N := .ltZero (raSub a b)

@[simp]
theorem mem_raLt (x : Fin N → ℝ) (a b : Term N) :
    x ∈ (raLt a b).solutionSet ↔ a.eval x < b.eval x := by
  simp [raLt, Formula.solutionSet]

/-- Weak inequality `a ≤ b` in `Cslib.Logic.RealArithmetic.Formula`. -/
def raLe (a b : Term N) : Formula N := .or (raLt a b) (raEq a b)

@[simp]
theorem mem_raLe (x : Fin N → ℝ) (a b : Term N) :
    x ∈ (raLe a b).solutionSet ↔ a.eval x ≤ b.eval x := by
  simp [raLe, Formula.solutionSet, le_iff_lt_or_eq]

/-- Strict greater-than `a > b`. -/
def raGt (a b : Term N) : Formula N := raLt b a

@[simp]
theorem mem_raGt (x : Fin N → ℝ) (a b : Term N) :
    x ∈ (raGt a b).solutionSet ↔ b.eval x < a.eval x := mem_raLt x b a

/-- Weak greater-or-equal `a ≥ b`. -/
def raGe (a b : Term N) : Formula N := raLe b a

@[simp]
theorem mem_raGe (x : Fin N → ℝ) (a b : Term N) :
    x ∈ (raGe a b).solutionSet ↔ b.eval x ≤ a.eval x := mem_raLe x b a

/-- Exact equality `t = (r : ℝ)` for a rational `r : ℚ` cleared by `r.den > 0`. -/
def raEqRat (t : Term N) (r : ℚ) : Formula N :=
  raEq (.mul (.const (r.den : ℤ)) t) (.const r.num)

@[simp]
theorem mem_raEqRat (x : Fin N → ℝ) (t : Term N) (r : ℚ) :
    x ∈ (raEqRat t r).solutionSet ↔ t.eval x = (r : ℝ) := by
  simp only [raEqRat, mem_raEq, Term.eval, Int.cast_natCast]
  have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  rw [Rat.cast_def]
  constructor
  · intro h
    exact (eq_div_iff hden).2 (by linarith)
  · intro h
    rw [h, mul_div_cancel₀ _ hden]

/-- Relational operator `a ⋈ b` for `op : RelOp`. -/
def raRel (op : RelOp) (a b : Term N) : Formula N :=
  match op with
  | .eq => raEq a b
  | .ne => .not (raEq a b)
  | .lt => raLt a b
  | .le => raLe a b
  | .gt => raGt a b
  | .ge => raGe a b

@[simp]
theorem mem_raRel (x : Fin N → ℝ) (op : RelOp) (a b : Term N) :
    x ∈ (raRel op a b).solutionSet ↔ op.eval (a.eval x) (b.eval x) := by
  cases op <;> simp [raRel, Formula.solutionSet]

/-- List conjunction in `Cslib.Logic.RealArithmetic.Formula`. -/
def raAndList : List (Formula N) → Formula N
  | [] => raTrue
  | p :: ps => .and p (raAndList ps)

theorem mem_raAndList (x : Fin N → ℝ) (ps : List (Formula N)) :
    x ∈ (raAndList ps).solutionSet ↔ ∀ p ∈ ps, x ∈ p.solutionSet := by
  induction ps with
  | nil => simp [raAndList]
  | cons p ps ih => simp [raAndList, Formula.solutionSet, ih]

/-- List disjunction in `Cslib.Logic.RealArithmetic.Formula`. -/
def raOrList : List (Formula N) → Formula N
  | [] => .false
  | p :: ps => .or p (raOrList ps)

theorem mem_raOrList (x : Fin N → ℝ) (ps : List (Formula N)) :
    x ∈ (raOrList ps).solutionSet ↔ ∃ p ∈ ps, x ∈ p.solutionSet := by
  induction ps with
  | nil => simp [raOrList, Formula.solutionSet]
  | cons p ps ih => simp [raOrList, Formula.solutionSet, ih]

/-- List sum of terms. -/
def raSumList : List (Term N) → Term N
  | [] => .const 0
  | t :: ts => .add t (raSumList ts)

theorem raSumList_eval (x : Fin N → ℝ) (ts : List (Term N)) :
    (raSumList ts).eval x = (ts.map (Term.eval x)).sum := by
  induction ts with
  | nil => simp [raSumList, Term.eval]
  | cons t ts ih => simp [raSumList, Term.eval, ih]

/-- List product of terms. -/
def raProdList : List (Term N) → Term N
  | [] => .const 1
  | t :: ts => .mul t (raProdList ts)

theorem raProdList_eval (x : Fin N → ℝ) (ts : List (Term N)) :
    (raProdList ts).eval x = (ts.map (Term.eval x)).prod := by
  induction ts with
  | nil => simp [raProdList, Term.eval]
  | cons t ts ih => simp [raProdList, Term.eval, ih]

/-- Conjunction over an arbitrary finite type `ι`. -/
noncomputable def raAndFintype {ι : Type*} [Fintype ι] (f : ι → Formula N) : Formula N :=
  raAndList ((List.finRange (Fintype.card ι)).map fun k => f ((Fintype.equivFin ι).symm k))

theorem mem_raAndFintype {ι : Type*} [Fintype ι] (x : Fin N → ℝ) (f : ι → Formula N) :
    x ∈ (raAndFintype f).solutionSet ↔ ∀ i : ι, x ∈ (f i).solutionSet := by
  unfold raAndFintype
  rw [mem_raAndList]
  constructor
  · intro h i
    have hmem : f ((Fintype.equivFin ι).symm (Fintype.equivFin ι i)) ∈
        (List.finRange (Fintype.card ι)).map fun k => f ((Fintype.equivFin ι).symm k) :=
      List.mem_map.2 ⟨Fintype.equivFin ι i, List.mem_finRange _, rfl⟩
    simpa using h _ hmem
  · intro h p hp
    rcases List.mem_map.1 hp with ⟨k, _, rfl⟩
    exact h _

/-- Disjunction over an arbitrary finite type `ι`. -/
noncomputable def raOrFintype {ι : Type*} [Fintype ι] (f : ι → Formula N) : Formula N :=
  raOrList ((List.finRange (Fintype.card ι)).map fun k => f ((Fintype.equivFin ι).symm k))

theorem mem_raOrFintype {ι : Type*} [Fintype ι] (x : Fin N → ℝ) (f : ι → Formula N) :
    x ∈ (raOrFintype f).solutionSet ↔ ∃ i : ι, x ∈ (f i).solutionSet := by
  unfold raOrFintype
  rw [mem_raOrList]
  constructor
  · rintro ⟨p, hp, hsat⟩
    rcases List.mem_map.1 hp with ⟨k, _, rfl⟩
    exact ⟨_, hsat⟩
  · rintro ⟨i, hi⟩
    refine ⟨f ((Fintype.equivFin ι).symm (Fintype.equivFin ι i)),
      List.mem_map.2 ⟨Fintype.equivFin ι i, List.mem_finRange _, rfl⟩, by simpa using hi⟩

/-- Sum of terms over an arbitrary finite type `ι`. -/
noncomputable def raSumFintype {ι : Type*} [Fintype ι] (f : ι → Term N) : Term N :=
  raSumList ((List.finRange (Fintype.card ι)).map fun k => f ((Fintype.equivFin ι).symm k))

theorem raSumFintype_eval {ι : Type*} [Fintype ι] (x : Fin N → ℝ) (f : ι → Term N) :
    (raSumFintype f).eval x = ∑ i : ι, (f i).eval x := by
  unfold raSumFintype
  rw [raSumList_eval, List.map_map, ← Fintype.sum_equiv (Fintype.equivFin ι).symm
    (fun k => (f ((Fintype.equivFin ι).symm k)).eval x) (fun i => (f i).eval x) (fun _ => rfl)]
  simp [Fin.sum_univ_def, Function.comp_def]

/-- Product of terms over an arbitrary finite type `ι`. -/
noncomputable def raProdFintype {ι : Type*} [Fintype ι] (f : ι → Term N) : Term N :=
  raProdList ((List.finRange (Fintype.card ι)).map fun k => f ((Fintype.equivFin ι).symm k))

theorem raProdFintype_eval {ι : Type*} [Fintype ι] (x : Fin N → ℝ) (f : ι → Term N) :
    (raProdFintype f).eval x = ∏ i : ι, (f i).eval x := by
  unfold raProdFintype
  rw [raProdList_eval, List.map_map, ← Fintype.prod_equiv (Fintype.equivFin ι).symm
    (fun k => (f ((Fintype.equivFin ι).symm k)).eval x) (fun i => (f i).eval x) (fun _ => rfl)]
  simp [Fin.prod_univ_def, Function.comp_def]

/-- Encode a finite prefix of `∀`/`∃` state quantifiers as finite conjunctions/disjunctions in
`Cslib.Logic.RealArithmetic.Formula` (Lines 6–9 of Algorithm 1, `main.tex:1153-1164`). -/
noncomputable def evalStateQuantsFormula {S : Type*} [Fintype S] :
    ∀ {l : ℕ}, (Fin l → QuantKind) → ((Fin l → S) → Formula N) → Formula N
  | 0, _, F => F Fin.elim0
  | _ + 1, qs, F =>
    match qs 0 with
    | .forallQ => raAndFintype fun s : S =>
        evalStateQuantsFormula (fun i => qs i.succ) (fun rest => F (Fin.cons s rest))
    | .existsQ => raOrFintype fun s : S =>
        evalStateQuantsFormula (fun i => qs i.succ) (fun rest => F (Fin.cons s rest))

theorem mem_evalStateQuantsFormula {S : Type*} [Fintype S] {l : ℕ}
    (qs : Fin l → QuantKind) (F : (Fin l → S) → Formula N) (x : Fin N → ℝ) :
    x ∈ (evalStateQuantsFormula qs F).solutionSet ↔
      evalStateQuants qs (fun sVec => x ∈ (F sVec).solutionSet) := by
  induction l with
  | zero => simp [evalStateQuantsFormula, evalStateQuants]
  | succ l ih =>
    unfold evalStateQuantsFormula evalStateQuants
    cases qs 0
    · simp only [mem_raAndFintype]
      exact forall_congr' fun s => ih _ _
    · simp only [mem_raOrFintype]
      exact exists_congr fun s => ih _ _

end RACombinators

/-! ### Subformula Enumeration and Size Bounds -/

section Subformulas

variable {AP : Type*} [DecidableEq AP] {n : ℕ}

mutual
  /-- Finite set of all `RatNQFormula` subformulas of `φ`. -/
  def RatNQFormula.subNQs : RatNQFormula AP n → Finset (RatNQFormula AP n)
    | .tt => {.tt}
    | .atom a i => {.atom a i}
    | .and φ₁ φ₂ => insert (.and φ₁ φ₂) (φ₁.subNQs ∪ φ₂.subNQs)
    | .not φ => insert (.not φ) φ.subNQs
    | .rel op e₁ e₂ => insert (.rel op e₁ e₂) (e₁.subNQs ∪ e₂.subNQs)

  /-- Finite set of all `RatNQFormula` subformulas appearing inside `e`. -/
  def RatProbExpr.subNQs : RatProbExpr AP n → Finset (RatNQFormula AP n)
    | .prob ψ => ψ.subNQs
    | .const _ => ∅
    | .add e₁ e₂ => e₁.subNQs ∪ e₂.subNQs
    | .sub e₁ e₂ => e₁.subNQs ∪ e₂.subNQs
    | .mul e₁ e₂ => e₁.subNQs ∪ e₂.subNQs

  /-- Finite set of all `RatNQFormula` subformulas appearing inside `ψ`. -/
  def RatPathFormula.subNQs : RatPathFormula AP n → Finset (RatNQFormula AP n)
    | .next φ => φ.subNQs
    | .until φ₁ φ₂ => φ₁.subNQs ∪ φ₂.subNQs
end

mutual
  /-- Finite set of all `RatProbExpr` subexpressions appearing inside `φ`. -/
  def RatNQFormula.subProbs : RatNQFormula AP n → Finset (RatProbExpr AP n)
    | .tt => ∅
    | .atom _ _ => ∅
    | .and φ₁ φ₂ => φ₁.subProbs ∪ φ₂.subProbs
    | .not φ => φ.subProbs
    | .rel _ e₁ e₂ => e₁.subProbs ∪ e₂.subProbs

  /-- Finite set of all `RatProbExpr` subexpressions of `e`. -/
  def RatProbExpr.subProbs : RatProbExpr AP n → Finset (RatProbExpr AP n)
    | .prob ψ => insert (.prob ψ) ψ.subProbs
    | .const q => {.const q}
    | .add e₁ e₂ => insert (.add e₁ e₂) (e₁.subProbs ∪ e₂.subProbs)
    | .sub e₁ e₂ => insert (.sub e₁ e₂) (e₁.subProbs ∪ e₂.subProbs)
    | .mul e₁ e₂ => insert (.mul e₁ e₂) (e₁.subProbs ∪ e₂.subProbs)

  /-- Finite set of all `RatProbExpr` subexpressions appearing inside `ψ`. -/
  def RatPathFormula.subProbs : RatPathFormula AP n → Finset (RatProbExpr AP n)
    | .next φ => φ.subProbs
    | .until φ₁ φ₂ => φ₁.subProbs ∪ φ₂.subProbs
end

mutual
  /-- Syntactic AST node count of a `RatNQFormula`. -/
  def RatNQFormula.size : RatNQFormula AP n → ℕ
    | .tt => 1
    | .atom _ _ => 1
    | .and φ₁ φ₂ => 1 + φ₁.size + φ₂.size
    | .not φ => 1 + φ.size
    | .rel _ e₁ e₂ => 1 + e₁.size + e₂.size

  /-- Syntactic AST node count of a `RatProbExpr`. -/
  def RatProbExpr.size : RatProbExpr AP n → ℕ
    | .prob ψ => 1 + ψ.size
    | .const _ => 1
    | .add e₁ e₂ => 1 + e₁.size + e₂.size
    | .sub e₁ e₂ => 1 + e₁.size + e₂.size
    | .mul e₁ e₂ => 1 + e₁.size + e₂.size

  /-- Syntactic AST node count of a `RatPathFormula`. -/
  def RatPathFormula.size : RatPathFormula AP n → ℕ
    | .next φ => 1 + φ.size
    | .until φ₁ φ₂ => 1 + φ₁.size + φ₂.size
end

theorem RatNQFormula.mem_subNQs_self (φ : RatNQFormula AP n) : φ ∈ φ.subNQs := by
  cases φ <;> simp [RatNQFormula.subNQs]

theorem RatProbExpr.mem_subProbs_self (e : RatProbExpr AP n) : e ∈ e.subProbs := by
  cases e <;> simp [RatProbExpr.subProbs]

private theorem sub_closed_nq (body : RatNQFormula AP n) :
    (∀ ψ ∈ body.subNQs, ψ.subNQs ⊆ body.subNQs ∧ ψ.subProbs ⊆ body.subProbs) ∧
    (∀ e ∈ body.subProbs, e.subNQs ⊆ body.subNQs ∧ e.subProbs ⊆ body.subProbs) := by
  exact @RatNQFormula.recOn AP n
    (fun f => (∀ ψ ∈ f.subNQs, ψ.subNQs ⊆ f.subNQs ∧ ψ.subProbs ⊆ f.subProbs) ∧
      (∀ e ∈ f.subProbs, e.subNQs ⊆ f.subNQs ∧ e.subProbs ⊆ f.subProbs))
    (fun e => (∀ ψ ∈ e.subNQs, ψ.subNQs ⊆ e.subNQs ∧ ψ.subProbs ⊆ e.subProbs) ∧
      (∀ e' ∈ e.subProbs, e'.subNQs ⊆ e.subNQs ∧ e'.subProbs ⊆ e.subProbs))
    (fun χ => (∀ ψ ∈ χ.subNQs, ψ.subNQs ⊆ χ.subNQs ∧ ψ.subProbs ⊆ χ.subProbs) ∧
      (∀ e' ∈ χ.subProbs, e'.subNQs ⊆ χ.subNQs ∧ e'.subProbs ⊆ χ.subProbs)) body
    ⟨fun ψ h => by
      simp only [RatNQFormula.subNQs, Finset.mem_singleton] at h
      subst h; exact ⟨subset_rfl, subset_rfl⟩,
     fun _ h => by simp [RatNQFormula.subProbs] at h⟩
    (fun _ _ =>
      ⟨fun ψ h => by
        simp only [RatNQFormula.subNQs, Finset.mem_singleton] at h
        subst h; exact ⟨subset_rfl, subset_rfl⟩,
       fun _ h => by simp [RatNQFormula.subProbs] at h⟩)
    (fun _ _ i₁ i₂ =>
      ⟨fun ψ h => by
        simp only [RatNQFormula.subNQs, Finset.mem_insert, Finset.mem_union] at h
        rcases h with rfl | h1 | h2
        · exact ⟨subset_rfl, subset_rfl⟩
        · rcases i₁.1 ψ h1 with ⟨a, b⟩
          exact ⟨a.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _)),
            b.trans Finset.subset_union_left⟩
        · rcases i₂.1 ψ h2 with ⟨a, b⟩
          exact ⟨a.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _)),
            b.trans Finset.subset_union_right⟩,
       fun e h => by
        simp only [RatNQFormula.subProbs, Finset.mem_union] at h
        rcases h with h1 | h2
        · rcases i₁.2 e h1 with ⟨a, b⟩
          exact ⟨a.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _)),
            b.trans Finset.subset_union_left⟩
        · rcases i₂.2 e h2 with ⟨a, b⟩
          exact ⟨a.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _)),
            b.trans Finset.subset_union_right⟩⟩)
    (fun _ i =>
      ⟨fun ψ h => by
        simp only [RatNQFormula.subNQs, Finset.mem_insert] at h
        rcases h with rfl | h1
        · exact ⟨subset_rfl, subset_rfl⟩
        · rcases i.1 ψ h1 with ⟨a, b⟩
          exact ⟨a.trans (Finset.subset_insert _ _), b⟩,
       fun e h => by
        rcases i.2 e h with ⟨a, b⟩
        exact ⟨a.trans (Finset.subset_insert _ _), b⟩⟩)
    (fun _ _ _ i₁ i₂ =>
      ⟨fun ψ h => by
        simp only [RatNQFormula.subNQs, Finset.mem_insert, Finset.mem_union] at h
        rcases h with rfl | h1 | h2
        · exact ⟨subset_rfl, subset_rfl⟩
        · rcases i₁.1 ψ h1 with ⟨a, b⟩
          exact ⟨a.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _)),
            b.trans Finset.subset_union_left⟩
        · rcases i₂.1 ψ h2 with ⟨a, b⟩
          exact ⟨a.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _)),
            b.trans Finset.subset_union_right⟩,
       fun e h => by
        simp only [RatNQFormula.subProbs, Finset.mem_union] at h
        rcases h with h1 | h2
        · rcases i₁.2 e h1 with ⟨a, b⟩
          exact ⟨a.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _)),
            b.trans Finset.subset_union_left⟩
        · rcases i₂.2 e h2 with ⟨a, b⟩
          exact ⟨a.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _)),
            b.trans Finset.subset_union_right⟩⟩)
    (fun _ i =>
      ⟨fun ψ h => by
        rcases i.1 ψ h with ⟨a, b⟩
        exact ⟨a, b.trans (Finset.subset_insert _ _)⟩,
       fun e h => by
        simp only [RatProbExpr.subProbs, Finset.mem_insert] at h
        rcases h with rfl | h1
        · exact ⟨subset_rfl, subset_rfl⟩
        · rcases i.2 e h1 with ⟨a, b⟩
          exact ⟨a, b.trans (Finset.subset_insert _ _)⟩⟩)
    (fun _ =>
      ⟨fun _ h => by simp [RatProbExpr.subNQs] at h,
       fun e h => by
         simp only [RatProbExpr.subProbs, Finset.mem_singleton] at h
         subst h; exact ⟨subset_rfl, subset_rfl⟩⟩)
    (fun _ _ i₁ i₂ =>
      ⟨fun ψ h => by
        simp only [RatProbExpr.subNQs, Finset.mem_union] at h
        rcases h with h1 | h2
        · rcases i₁.1 ψ h1 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_left,
            b.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))⟩
        · rcases i₂.1 ψ h2 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_right,
            b.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))⟩,
       fun e h => by
        simp only [RatProbExpr.subProbs, Finset.mem_insert, Finset.mem_union] at h
        rcases h with rfl | h1 | h2
        · exact ⟨subset_rfl, subset_rfl⟩
        · rcases i₁.2 e h1 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_left,
            b.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))⟩
        · rcases i₂.2 e h2 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_right,
            b.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))⟩⟩)
    (fun _ _ i₁ i₂ =>
      ⟨fun ψ h => by
        simp only [RatProbExpr.subNQs, Finset.mem_union] at h
        rcases h with h1 | h2
        · rcases i₁.1 ψ h1 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_left,
            b.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))⟩
        · rcases i₂.1 ψ h2 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_right,
            b.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))⟩,
       fun e h => by
        simp only [RatProbExpr.subProbs, Finset.mem_insert, Finset.mem_union] at h
        rcases h with rfl | h1 | h2
        · exact ⟨subset_rfl, subset_rfl⟩
        · rcases i₁.2 e h1 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_left,
            b.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))⟩
        · rcases i₂.2 e h2 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_right,
            b.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))⟩⟩)
    (fun _ _ i₁ i₂ =>
      ⟨fun ψ h => by
        simp only [RatProbExpr.subNQs, Finset.mem_union] at h
        rcases h with h1 | h2
        · rcases i₁.1 ψ h1 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_left,
            b.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))⟩
        · rcases i₂.1 ψ h2 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_right,
            b.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))⟩,
       fun e h => by
        simp only [RatProbExpr.subProbs, Finset.mem_insert, Finset.mem_union] at h
        rcases h with rfl | h1 | h2
        · exact ⟨subset_rfl, subset_rfl⟩
        · rcases i₁.2 e h1 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_left,
            b.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))⟩
        · rcases i₂.2 e h2 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_right,
            b.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))⟩⟩)
    (fun _ i => i)
    (fun _ _ i₁ i₂ =>
      ⟨fun ψ h => by
        simp only [RatPathFormula.subNQs, Finset.mem_union] at h
        rcases h with h1 | h2
        · rcases i₁.1 ψ h1 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_left, b.trans Finset.subset_union_left⟩
        · rcases i₂.1 ψ h2 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_right, b.trans Finset.subset_union_right⟩,
       fun e h => by
        simp only [RatPathFormula.subProbs, Finset.mem_union] at h
        rcases h with h1 | h2
        · rcases i₁.2 e h1 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_left, b.trans Finset.subset_union_left⟩
        · rcases i₂.2 e h2 with ⟨a, b⟩
          exact ⟨a.trans Finset.subset_union_right, b.trans Finset.subset_union_right⟩⟩)

theorem subNQs_closed {body φ : RatNQFormula AP n} (hφ : φ ∈ body.subNQs) :
    φ.subNQs ⊆ body.subNQs ∧ φ.subProbs ⊆ body.subProbs :=
  (sub_closed_nq body).1 φ hφ

theorem subProbs_closed {body : RatNQFormula AP n} {e : RatProbExpr AP n}
    (he : e ∈ body.subProbs) :
    e.subNQs ⊆ body.subNQs ∧ e.subProbs ⊆ body.subProbs :=
  (sub_closed_nq body).2 e he

theorem mem_subNQs_of_prob_next {body φ' : RatNQFormula AP n}
    (he : RatProbExpr.prob (.next φ') ∈ body.subProbs) : φ' ∈ body.subNQs :=
  (subProbs_closed he).1 (by simp [RatProbExpr.subNQs, RatPathFormula.subNQs, φ'.mem_subNQs_self])

theorem mem_subNQs_and_left {body φ₁ φ₂ : RatNQFormula AP n}
    (h : RatNQFormula.and φ₁ φ₂ ∈ body.subNQs) : φ₁ ∈ body.subNQs :=
  (subNQs_closed h).1 (by simp [RatNQFormula.subNQs, φ₁.mem_subNQs_self])

theorem mem_subNQs_and_right {body φ₁ φ₂ : RatNQFormula AP n}
    (h : RatNQFormula.and φ₁ φ₂ ∈ body.subNQs) : φ₂ ∈ body.subNQs :=
  (subNQs_closed h).1 (by simp [RatNQFormula.subNQs, φ₂.mem_subNQs_self])

theorem mem_subNQs_not {body φ' : RatNQFormula AP n}
    (h : RatNQFormula.not φ' ∈ body.subNQs) : φ' ∈ body.subNQs :=
  (subNQs_closed h).1 (by simp [RatNQFormula.subNQs, φ'.mem_subNQs_self])

theorem mem_subProbs_rel_left {body : RatNQFormula AP n} {op : RelOp} {e₁ e₂ : RatProbExpr AP n}
    (h : RatNQFormula.rel op e₁ e₂ ∈ body.subNQs) : e₁ ∈ body.subProbs :=
  (subNQs_closed h).2 (by simp [RatNQFormula.subProbs, e₁.mem_subProbs_self])

theorem mem_subProbs_rel_right {body : RatNQFormula AP n} {op : RelOp} {e₁ e₂ : RatProbExpr AP n}
    (h : RatNQFormula.rel op e₁ e₂ ∈ body.subNQs) : e₂ ∈ body.subProbs :=
  (subNQs_closed h).2 (by simp [RatNQFormula.subProbs, e₂.mem_subProbs_self])

theorem mem_subProbs_add_left {body : RatNQFormula AP n} {e₁ e₂ : RatProbExpr AP n}
    (h : RatProbExpr.add e₁ e₂ ∈ body.subProbs) : e₁ ∈ body.subProbs :=
  (subProbs_closed h).2 (by simp [RatProbExpr.subProbs, e₁.mem_subProbs_self])

theorem mem_subProbs_add_right {body : RatNQFormula AP n} {e₁ e₂ : RatProbExpr AP n}
    (h : RatProbExpr.add e₁ e₂ ∈ body.subProbs) : e₂ ∈ body.subProbs :=
  (subProbs_closed h).2 (by simp [RatProbExpr.subProbs, e₂.mem_subProbs_self])

theorem mem_subProbs_sub_left {body : RatNQFormula AP n} {e₁ e₂ : RatProbExpr AP n}
    (h : RatProbExpr.sub e₁ e₂ ∈ body.subProbs) : e₁ ∈ body.subProbs :=
  (subProbs_closed h).2 (by simp [RatProbExpr.subProbs, e₁.mem_subProbs_self])

theorem mem_subProbs_sub_right {body : RatNQFormula AP n} {e₁ e₂ : RatProbExpr AP n}
    (h : RatProbExpr.sub e₁ e₂ ∈ body.subProbs) : e₂ ∈ body.subProbs :=
  (subProbs_closed h).2 (by simp [RatProbExpr.subProbs, e₂.mem_subProbs_self])

theorem mem_subProbs_mul_left {body : RatNQFormula AP n} {e₁ e₂ : RatProbExpr AP n}
    (h : RatProbExpr.mul e₁ e₂ ∈ body.subProbs) : e₁ ∈ body.subProbs :=
  (subProbs_closed h).2 (by simp [RatProbExpr.subProbs, e₁.mem_subProbs_self])

theorem mem_subProbs_mul_right {body : RatNQFormula AP n} {e₁ e₂ : RatProbExpr AP n}
    (h : RatProbExpr.mul e₁ e₂ ∈ body.subProbs) : e₂ ∈ body.subProbs :=
  (subProbs_closed h).2 (by simp [RatProbExpr.subProbs, e₂.mem_subProbs_self])

theorem mem_subNQs_until_left {body φ₁ φ₂ : RatNQFormula AP n}
    (h : RatProbExpr.prob (.until φ₁ φ₂) ∈ body.subProbs) : φ₁ ∈ body.subNQs :=
  (subProbs_closed h).1 (by simp [RatProbExpr.subNQs, RatPathFormula.subNQs, φ₁.mem_subNQs_self])

theorem mem_subNQs_until_right {body φ₁ φ₂ : RatNQFormula AP n}
    (h : RatProbExpr.prob (.until φ₁ φ₂) ∈ body.subProbs) : φ₂ ∈ body.subNQs :=
  (subProbs_closed h).1 (by simp [RatProbExpr.subNQs, RatPathFormula.subNQs, φ₂.mem_subNQs_self])

theorem subNQs_card_add_subProbs_card_le_size (φ : RatNQFormula AP n) :
    φ.subNQs.card + φ.subProbs.card ≤ φ.size := by
  exact @RatNQFormula.recOn AP n
    (fun f => f.subNQs.card + f.subProbs.card ≤ f.size)
    (fun e => e.subNQs.card + e.subProbs.card ≤ e.size)
    (fun χ => χ.subNQs.card + χ.subProbs.card ≤ χ.size) φ
    (by simp [RatNQFormula.subNQs, RatNQFormula.subProbs, RatNQFormula.size])
    (fun _ _ => by simp [RatNQFormula.subNQs, RatNQFormula.subProbs, RatNQFormula.size])
    (fun f₁ f₂ i₁ i₂ => by
      simp only [RatNQFormula.subNQs, RatNQFormula.subProbs, RatNQFormula.size]
      have h1 := Finset.card_insert_le (RatNQFormula.and f₁ f₂) (f₁.subNQs ∪ f₂.subNQs)
      have h2 := Finset.card_union_le f₁.subNQs f₂.subNQs
      have h3 := Finset.card_union_le f₁.subProbs f₂.subProbs
      omega)
    (fun f i => by
      simp only [RatNQFormula.subNQs, RatNQFormula.subProbs, RatNQFormula.size]
      have h1 := Finset.card_insert_le (RatNQFormula.not f) f.subNQs
      omega)
    (fun op e₁ e₂ i₁ i₂ => by
      simp only [RatNQFormula.subNQs, RatNQFormula.subProbs, RatNQFormula.size]
      have h1 := Finset.card_insert_le (RatNQFormula.rel op e₁ e₂) (e₁.subNQs ∪ e₂.subNQs)
      have h2 := Finset.card_union_le e₁.subNQs e₂.subNQs
      have h3 := Finset.card_union_le e₁.subProbs e₂.subProbs
      omega)
    (fun χ i => by
      simp only [RatProbExpr.subNQs, RatProbExpr.subProbs, RatProbExpr.size]
      have h1 := Finset.card_insert_le (RatProbExpr.prob χ) χ.subProbs
      omega)
    (fun _ => by simp [RatProbExpr.subNQs, RatProbExpr.subProbs, RatProbExpr.size])
    (fun e₁ e₂ i₁ i₂ => by
      simp only [RatProbExpr.subNQs, RatProbExpr.subProbs, RatProbExpr.size]
      have h1 := Finset.card_insert_le (RatProbExpr.add e₁ e₂) (e₁.subProbs ∪ e₂.subProbs)
      have h2 := Finset.card_union_le e₁.subNQs e₂.subNQs
      have h3 := Finset.card_union_le e₁.subProbs e₂.subProbs
      omega)
    (fun e₁ e₂ i₁ i₂ => by
      simp only [RatProbExpr.subNQs, RatProbExpr.subProbs, RatProbExpr.size]
      have h1 := Finset.card_insert_le (RatProbExpr.sub e₁ e₂) (e₁.subProbs ∪ e₂.subProbs)
      have h2 := Finset.card_union_le e₁.subNQs e₂.subNQs
      have h3 := Finset.card_union_le e₁.subProbs e₂.subProbs
      omega)
    (fun e₁ e₂ i₁ i₂ => by
      simp only [RatProbExpr.subNQs, RatProbExpr.subProbs, RatProbExpr.size]
      have h1 := Finset.card_insert_le (RatProbExpr.mul e₁ e₂) (e₁.subProbs ∪ e₂.subProbs)
      have h2 := Finset.card_union_le e₁.subNQs e₂.subNQs
      have h3 := Finset.card_union_le e₁.subProbs e₂.subProbs
      omega)
    (fun f i => by
      simp only [RatPathFormula.subNQs, RatPathFormula.subProbs, RatPathFormula.size]
      omega)
    (fun f₁ f₂ i₁ i₂ => by
      simp only [RatPathFormula.subNQs, RatPathFormula.subProbs, RatPathFormula.size]
      have h2 := Finset.card_union_le f₁.subNQs f₂.subNQs
      have h3 := Finset.card_union_le f₁.subProbs f₂.subProbs
      omega)

end Subformulas

/-! ### Action-Set-Uniform Memoryless Scheduler Tables & Bisimulation -/

/-- Decidable check whether action `α` is enabled at state `s` in a `RatMDP`. -/
def RatMDP.isEnabled (M : RatMDP) (s : Fin M.nStates) (α : Fin M.nActs) : Bool :=
  decide (∑ s' : Fin M.nStates, M.trans s α s' = 1)

theorem RatMDP.isEnabled_iff_mem_enabledActions (M : RatMDP) (s : Fin M.nStates)
    (α : Fin M.nActs) :
    M.isEnabled s α = true ↔ α ∈ M.toMDP.enabledActions s := by
  rw [RatMDP.isEnabled, decide_eq_true_eq, MDP.mem_enabledActions_iff]
  simp only [RatMDP.toMDP_trans, ← Rat.cast_sum]
  exact_mod_cast Iff.rfl

/-- Validity predicate for a real-valued action-set-uniform memoryless scheduler table
`tbl : Fin M.nStates → Fin M.nActs → ℝ` (`main.tex:1106-1108, 1137`). -/
@[expose]
def IsValidSchedTable (M : RatMDP) (tbl : Fin M.nStates → Fin M.nActs → ℝ) : Prop :=
  (∀ s α, 0 ≤ tbl s α) ∧
  (∀ s, ∑ α : Fin M.nActs, tbl s α = 1) ∧
  (∀ s α, M.isEnabled s α = false → tbl s α = 0) ∧
  (∀ s₁ s₂, (∀ α, M.isEnabled s₁ α = M.isEnabled s₂ α) → ∀ α, tbl s₁ α = tbl s₂ α)

/-- Build the action-set-uniform memoryless scheduler (`Mode = PUnit`) from a valid table. -/
@[expose]
def mkUniformMemoryless (M : RatMDP) (tbl : Fin M.nStates → Fin M.nActs → ℝ)
    (h : IsValidSchedTable M tbl) : Scheduler.{0} M.toMDP :=
  Scheduler.mkMemoryless.{0} M.toMDP tbl h.1 h.2.1 fun s α hnot =>
    h.2.2.1 s α (Bool.eq_false_iff.2 fun he => hnot ((M.isEnabled_iff_mem_enabledActions s α).1 he))

@[simp]
theorem mkUniformMemoryless_init (M : RatMDP) (tbl : Fin M.nStates → Fin M.nActs → ℝ)
    (h : IsValidSchedTable M tbl) (s : Fin M.nStates) :
    (mkUniformMemoryless M tbl h).init s = PUnit.unit := rfl

@[simp]
theorem mkUniformMemoryless_modef (M : RatMDP) (tbl : Fin M.nStates → Fin M.nActs → ℝ)
    (h : IsValidSchedTable M tbl) (q : (mkUniformMemoryless M tbl h).Mode) (s : Fin M.nStates) :
    (mkUniformMemoryless M tbl h).modef q s = PUnit.unit := rfl

@[simp]
theorem mkUniformMemoryless_act (M : RatMDP) (tbl : Fin M.nStates → Fin M.nActs → ℝ)
    (h : IsValidSchedTable M tbl) (q : (mkUniformMemoryless M tbl h).Mode)
    (s : Fin M.nStates) (α : Fin M.nActs) :
    (mkUniformMemoryless M tbl h).act q s α = tbl s α := rfl

theorem mkUniformMemoryless_congr (M : RatMDP) {t₁ t₂ : Fin M.nStates → Fin M.nActs → ℝ}
    (h₁ : IsValidSchedTable M t₁) (h₂ : IsValidSchedTable M t₂)
    (heq : ∀ s α, t₁ s α = t₂ s α) :
    mkUniformMemoryless M t₁ h₁ = mkUniformMemoryless M t₂ h₂ := by
  have ht : t₁ = t₂ := funext fun s => funext fun α => heq s α
  subst ht; rfl

theorem mkUniformMemoryless_isActionSetUniform (M : RatMDP)
    (tbl : Fin M.nStates → Fin M.nActs → ℝ) (h : IsValidSchedTable M tbl) :
    (mkUniformMemoryless M tbl h).IsActionSetUniform := by
  rw [Scheduler.isActionSetUniform_iff]
  refine ⟨Scheduler.mkMemoryless_isMemoryless _ _ _ _ _, fun _ _ s₁ s₂ hact α => ?_⟩
  refine h.2.2.2 s₁ s₂ (fun β => ?_) α
  rw [Bool.eq_iff_iff, M.isEnabled_iff_mem_enabledActions, M.isEnabled_iff_mem_enabledActions, hact]

/-- Every action-set-uniform memoryless scheduler `σ` yields a valid table `tbl` with identical
action distributions. -/
theorem isValidSchedTable_of_isActionSetUniform (M : RatMDP) (σ : Scheduler.{0} M.toMDP)
    (hu : σ.IsActionSetUniform) :
    IsValidSchedTable M (fun s α => σ.act (Classical.arbitrary σ.Mode) s α) := by
  rw [Scheduler.isActionSetUniform_iff] at hu
  refine ⟨fun s α => σ.act_nonneg _ s α, fun s => σ.sum_act_eq_one _ s,
    fun s α hf => σ.act_eq_zero_of_not_enabled _ s α (fun hen => by
      have ht := (M.isEnabled_iff_mem_enabledActions s α).2 hen
      simp [ht] at hf),
    fun s₁ s₂ hact α => hu.2 _ _ s₁ s₂ (by
      ext β
      rw [← M.isEnabled_iff_mem_enabledActions, ← M.isEnabled_iff_mem_enabledActions, hact β]) α⟩

/-- Bisimulation collapsing arbitrary memoryless schedulers `σs` (`Subsingleton (σs i).Mode`)
to `mkMemoryless` schedulers on `PUnit` with identical action probabilities. -/
theorem inducedProductDTMC_satNQ_of_isMemoryless {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) {n : ℕ}
    (σs : Fin n → Scheduler.{0} M) (_hml : ∀ i, (σs i).IsMemoryless)
    (σs' : Fin n → Scheduler.{0} M) (hml' : ∀ i, (σs' i).IsMemoryless)
    (hact : ∀ i q q' s α, (σs i).act q s α = (σs' i).act q' s α)
    (τs : Fin n → StutterScheduler.{0} M)
    (φ : NQFormula AP n)
    (x : ∀ i : Fin n, (σs i).Mode × (τs i).Mode × S)
    (x' : ∀ i : Fin n, (σs' i).Mode × (τs i).Mode × S)
    (hx : ∀ i, (x i).2 = (x' i).2) :
    (M.inducedProductDTMC σs τs).satNQ x φ ↔ (M.inducedProductDTMC σs' τs).satNQ x' φ := by
  let fσ : ∀ i, (σs i).Mode → (σs' i).Mode := fun i _ => Classical.arbitrary (σs' i).Mode
  let f : (∀ i, (σs i).Mode × (τs i).Mode × S) → (∀ i, (σs' i).Mode × (τs i).Mode × S) :=
    fun y i => (fσ i (y i).1, (y i).2.1, (y i).2.2)
  have hchain : ∀ y, ((M.inducedProductDTMC σs τs).chain y).map f =
      (M.inducedProductDTMC σs' τs).chain (f y) := by
    intro y
    rw [MDP.inducedProductDTMC_chain_step, MDP.inducedProductDTMC_chain_step]
    have hmap := pmfPi_map_comp
      (fun i => (M.stutterInducedDTMC (σs i) (τs i)).chain (y i))
      (fun i (p : (σs i).Mode × (τs i).Mode × S) => (fσ i p.1, p.2.1, p.2.2))
    change (pmfPi fun i => (M.stutterInducedDTMC (σs i) (τs i)).chain (y i)).map
        (fun z i => (fσ i (z i).1, (z i).2.1, (z i).2.2)) = _
    rw [hmap]
    congr 1; funext i
    have hstep := M.stutterStepDTMC_chain_map_of_equiv M (Equiv.refl S) (fun _ _ _ => rfl)
      (σs i) (σs' i) (τs i) (τs i) (fσ i) id
      (fun q s α => hact i q (fσ i q) s α)
      (fun q s => by
        have _ : Subsingleton (σs' i).Mode := (Scheduler.isMemoryless_iff _).1 (hml' i)
        exact Subsingleton.elim _ _)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) ((y i).1, (y i).2.1, (y i).2.2, .proceed)
    rw [MDP.stutterInducedDTMC_chain_step, MDP.stutterInducedDTMC_chain_step, PMF.map_comp]
    have hcomp :
        ((fun p : (σs i).Mode × (τs i).Mode × S => (fσ i p.1, p.2.1, p.2.2)) ∘
          fun p : (σs i).Mode × (τs i).Mode × S × StutterDecision => (p.1, p.2.1, p.2.2.1)) =
        (fun p : (σs' i).Mode × (τs i).Mode × S × StutterDecision => (p.1, p.2.1, p.2.2.1)) ∘
          (fun p : (σs i).Mode × (τs i).Mode × S × StutterDecision =>
            (fσ i p.1, p.2.1, p.2.2.1, p.2.2.2)) := rfl
    dsimp only [id, Equiv.refl_apply] at hstep
    rw [hcomp, ← PMF.map_comp, hstep]
  have hbisim := DTMC.satNQ_and_evalProbExpr_of_map_comp
    (M.inducedProductDTMC σs τs) (M.inducedProductDTMC σs' τs) f
    (fun y => by ext ⟨i, a⟩; simp [f]) hchain
  have hfx : f x = x' := by
    funext i
    have _ : Subsingleton (σs' i).Mode := (Scheduler.isMemoryless_iff _).1 (hml' i)
    exact Prod.ext (Subsingleton.elim _ _) (hx i)
  simpa [hfx] using hbisim.1 φ x

/-! ### Possible Successors `fsucc` and Experiment Variable Type `ExpVar` -/

/-- Single-experiment potential successor relation `fsucc((s, j), α)` (`main.tex:1260-1263`):
`(s', j')` can be reached from `(s, j)` under action `α` for some `m`-bounded counting
stutter-scheduler. -/
@[expose]
def fsucc (M : RatMDP) (m : ℕ) (sj : Fin M.nStates × Fin m) (α : Fin M.nActs)
    (sj' : Fin M.nStates × Fin m) : Prop :=
  (sj.2.1 + 1 < m ∧ sj'.1 = sj.1 ∧ sj'.2.1 = sj.2.1 + 1) ∨
  (0 < M.trans sj.1 α sj'.1 ∧ sj'.2.1 = 0)

instance (M : RatMDP) (m : ℕ) (sj : Fin M.nStates × Fin m) (α : Fin M.nActs)
    (sj' : Fin M.nStates × Fin m) : Decidable (fsucc M m sj α sj') :=
  inferInstanceAs (Decidable
    ((sj.2.1 + 1 < m ∧ sj'.1 = sj.1 ∧ sj'.2.1 = sj.2.1 + 1) ∨
      (0 < M.trans sj.1 α sj'.1 ∧ sj'.2.1 = 0)))

/-- Product potential successor relation `fsucc(u, αVec)` (`main.tex:1258-1263`). -/
def fsuccTuple (M : RatMDP) (m : ℕ) {n : ℕ}
    (u : Fin n → Fin M.nStates × Fin m) (αVec : Fin n → Fin M.nActs)
    (u' : Fin n → Fin M.nStates × Fin m) : Prop :=
  ∀ i : Fin n, fsucc M m (u i) (αVec i) (u' i)

instance (M : RatMDP) (m : ℕ) {n : ℕ}
    (u : Fin n → Fin M.nStates × Fin m) (αVec : Fin n → Fin M.nActs)
    (u' : Fin n → Fin M.nStates × Fin m) : Decidable (fsuccTuple M m u αVec u') :=
  inferInstanceAs (Decidable (∀ i : Fin n, fsucc M m (u i) (αVec i) (u' i)))

/-- Experiment-level SMT variables for Algorithms 1–4 (`main.tex:1139-1297`):
counting stutter durations `stut`, pseudo-Boolean successor indicators `go`, transition weights
`tr`, subformula truth indicators `holds` (`h`/`H`), probability values `prob` (`pr`), and
Until ranking distances `dist` (`d`). -/
inductive ExpVar (M : RatMDP) (m : ℕ) {n : ℕ} (body : RatNQFormula ℕ n) where
  /-- Counting stutter duration `τ_{i, s, α} ∈ [m]`. -/
  | stut : Fin n → Fin M.nStates → Fin M.nActs → ExpVar M m body
  /-- Pseudo-Boolean indicator `go_{i, (s, j), α, (s', j')} ∈ {0, 1}`. -/
  | go : Fin n → (Fin M.nStates × Fin m) → Fin M.nActs → (Fin M.nStates × Fin m) →
      ExpVar M m body
  /-- Transition weight `Tr_{i, (s, j), α, (s', j')}`. -/
  | tr : Fin n → (Fin M.nStates × Fin m) → Fin M.nActs → (Fin M.nStates × Fin m) →
      ExpVar M m body
  /-- Pseudo-Boolean subformula truth variable `h`/`H_{u, φ} ∈ {0, 1}`. -/
  | holds : (Fin n → Fin M.nStates × Fin m) → { φ // φ ∈ body.subNQs } → ExpVar M m body
  /-- Probability expression value `pr_{u, e}`. -/
  | prob : (Fin n → Fin M.nStates × Fin m) → { e // e ∈ body.subProbs } → ExpVar M m body
  /-- Unbounded-Until ranking variable `d_{u, e}`. -/
  | dist : (Fin n → Fin M.nStates × Fin m) → { e // e ∈ body.subProbs } → ExpVar M m body
  deriving DecidableEq

/-- Explicit finite-sum equivalence for `ExpVar M m body`. -/
def expVarEquiv (M : RatMDP) (m : ℕ) {n : ℕ} (body : RatNQFormula ℕ n) :
    ExpVar M m body ≃
      ((Fin n × Fin M.nStates × Fin M.nActs) ⊕
        ((Fin n × (Fin M.nStates × Fin m) × Fin M.nActs × (Fin M.nStates × Fin m)) ⊕
         (Fin n × (Fin M.nStates × Fin m) × Fin M.nActs × (Fin M.nStates × Fin m)))) ⊕
      (((Fin n → Fin M.nStates × Fin m) × { φ // φ ∈ body.subNQs }) ⊕
        (((Fin n → Fin M.nStates × Fin m) × { e // e ∈ body.subProbs }) ⊕
         ((Fin n → Fin M.nStates × Fin m) × { e // e ∈ body.subProbs }))) where
  toFun
    | .stut i s α => .inl (.inl (i, s, α))
    | .go i sj α sj' => .inl (.inr (.inl (i, sj, α, sj')))
    | .tr i sj α sj' => .inl (.inr (.inr (i, sj, α, sj')))
    | .holds u φ => .inr (.inl (u, φ))
    | .prob u e => .inr (.inr (.inl (u, e)))
    | .dist u e => .inr (.inr (.inr (u, e)))
  invFun
    | .inl (.inl (i, s, α)) => .stut i s α
    | .inl (.inr (.inl (i, sj, α, sj'))) => .go i sj α sj'
    | .inl (.inr (.inr (i, sj, α, sj'))) => .tr i sj α sj'
    | .inr (.inl (u, φ)) => .holds u φ
    | .inr (.inr (.inl (u, e))) => .prob u e
    | .inr (.inr (.inr (u, e))) => .dist u e
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (⟨i, s, α⟩ | ⟨i, sj, α, sj'⟩ | ⟨i, sj, α, sj'⟩) |
      (⟨u, φ⟩ | ⟨u, e⟩ | ⟨u, e⟩) <;> rfl

instance (M : RatMDP) (m : ℕ) {n : ℕ} (body : RatNQFormula ℕ n) : Fintype (ExpVar M m body) :=
  Fintype.ofEquiv _ (expVarEquiv M m body).symm

theorem card_expVar (M : RatMDP) (m : ℕ) {n : ℕ} (body : RatNQFormula ℕ n) :
    Fintype.card (ExpVar M m body) =
      n * M.nStates * M.nActs +
      2 * n * (M.nStates * m) ^ 2 * M.nActs +
      (M.nStates * m) ^ n * (body.subNQs.card + 2 * body.subProbs.card) := by
  rw [Fintype.card_congr (expVarEquiv M m body)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  ring

/-! ### Reusable SMT Constraint Blocks (Algorithms 1–4 with Finding 2 Repair) -/

section ConstraintBlocks

variable {N : ℕ}

/-- Real-arithmetic constraint encoding a single action-set-uniform memoryless scheduler
(Line 1 of Algorithm 1, `main.tex:1137`). -/
noncomputable def phiSingleSched (M : RatMDP) (v : Fin M.nStates → Fin M.nActs → Fin N) :
    Formula N :=
  .and
    (raAndFintype fun p : Fin M.nStates × Fin M.nActs =>
      .and (raGe (.var (v p.1 p.2)) (.const 0))
        (if M.isEnabled p.1 p.2 then raTrue else raEq (.var (v p.1 p.2)) (.const 0)))
    (.and
      (raAndFintype fun s : Fin M.nStates =>
        raEq (raSumFintype fun α : Fin M.nActs => .var (v s α)) (.const 1))
      (raAndFintype fun p : Fin M.nStates × Fin M.nStates =>
        if ∀ α, M.isEnabled p.1 α = M.isEnabled p.2 α then
          raAndFintype fun α : Fin M.nActs => raEq (.var (v p.1 α)) (.var (v p.2 α))
        else raTrue))

theorem mem_phiSingleSched (M : RatMDP) (v : Fin M.nStates → Fin M.nActs → Fin N)
    (x : Fin N → ℝ) :
    x ∈ (phiSingleSched M v).solutionSet ↔ IsValidSchedTable M (fun s α => x (v s α)) := by
  unfold phiSingleSched IsValidSchedTable
  simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raAndFintype, mem_raGe, mem_raEq,
    raSumFintype_eval, Term.eval, Int.cast_zero, Int.cast_one]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun s α => (h1 (s, α)).1, h2, fun s α hf => ?_, fun s₁ s₂ hact α => ?_⟩
    · simpa [hf, Term.eval] using (h1 (s, α)).2
    · have := h3 (s₁, s₂)
      rw [ite_eq_left hact, mem_raAndFintype] at this
      simpa [mem_raEq, Term.eval] using this α
  · rintro ⟨hnn, hsum, hdis, hunif⟩
    refine ⟨fun ⟨s, α⟩ => ⟨hnn s α, ?_⟩, hsum, fun ⟨s₁, s₂⟩ => ?_⟩
    · cases he : M.isEnabled s α
      · simpa [Term.eval] using hdis s α he
      · exact mem_raTrue x
    · by_cases hact : ∀ α, M.isEnabled s₁ α = M.isEnabled s₂ α
      · rw [ite_eq_left hact, mem_raAndFintype]
        intro α
        simpa [mem_raEq, Term.eval] using hunif s₁ s₂ hact α
      · rw [ite_eq_right hact]
        exact mem_raTrue x

end ConstraintBlocks

end Papers.arxiv_2307_05282

end
