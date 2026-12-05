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

public import Papers.arxiv_2307_05282.SMTSoundness
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.ModelTheory.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Repaired Skolemized ETR Model Checking and Section 6 Quantifier Elimination

This module establishes two main model-checking results for the restricted fragment of AHyperPCTL
(action-set-uniform probabilistic memoryless schedulers and `m`-bounded counting
stutter-schedulers, `main.tex:1104-1120, 1338-1347, 1418`):

1. **Sharp repair of Finding 1 (Skolemized Existential Encoding into `Cslib.Complexity.ETR`)**:
   By allocating a separate experiment block `ExpVar M m q.body` per state-quantifier tuple
   `sVec : Fin q.l → Fin M.nStates`, we eliminate the quantifier-order bug of literal Algorithm 1
   (`alg1_literal_universal_state_counterexample`) while staying purely existential (`∈ ETR`).
2. **Section 6 Arbitrary Quantifier Alternation & Quantifier Elimination (`main.tex:1338-1347`)**:
   Using `TauCeti.IsSemialgebraic`, Tarski–Seidenberg projection closure
   (`TauCeti.Geometry.RealAlgebraic.CAD.Existence`), and quantifier elimination
   (`TauCeti.isSemialgebraic_iff_exists_isQF`), we prove that for *every* alternating
   `RatSchedFormula ℕ nSched`, the set of satisfying action-set-uniform memoryless scheduler
   tuples is semialgebraic and admits an equivalent quantifier-free ordered-ring formula over `ℝ`.

## Main definitions

* `SkolemVar`, `skolemizedFormula`: Skolemized real-arithmetic encoding repairing Finding 1.
* `MDP.satRestrictedStut`, `MDP.satRestrictedState`, `MDP.satRestrictedSched`,
  `MDP.SatisfiesRestrictedFull`: full alternating restricted AHyperPCTL semantics.
* `schedSatSet`: set of `nSched`-tuples of valid scheduler tables satisfying a
  `RatSchedFormula ℕ nSched`.

## Main results

* `skolemized_encoding_sound_complete`, `restricted_modelChecking_mem_ETR`: exact soundness,
  completeness, and `Cslib.Complexity.ETR` reduction for ALL `∀`/`∃` state quantifiers.
* `restricted_alternating_isSemialgebraic`: semialgebraicity of `schedSatSet M m hm φ` for
  arbitrary alternating scheduler, state, and stutter quantifiers (`main.tex:1338-1347`).
* `restricted_alternating_exists_isQF`, `restricted_closed_exists_isQF`: quantifier elimination
  into a quantifier-free first-order formula over `(ℝ, +, *, ≤)` (`main.tex:1347, 1418`).
-/

public section

namespace Papers.arxiv_2307_05282

open scoped BigOperators
open Cslib.Logic.RealArithmetic Cslib.Complexity FirstOrder FirstOrder.Language MvPolynomial
open TauCeti

/-! ### Part 1: Repaired Skolemized Existential Encoding (Repair of Finding 1) -/

/-- Variable type for the Skolemized existential encoding repairing Finding 1: one shared
scheduler table `Fin M.nStates × Fin M.nActs`, plus one independent experiment block
`ExpVar M m q.body` per state-quantifier assignment `sVec : Fin q.l → Fin M.nStates`. -/
abbrev SkolemVar (M : RatMDP) (m : ℕ) (q : RestrictedQuery ℕ) : Type :=
  (Fin M.nStates × Fin M.nActs) ⊕ ((Fin q.l → Fin M.nStates) × ExpVar M m q.body)

/-- Skolemized real-arithmetic formula repairing both Finding 1 (per-state-tuple stutter
witnesses) and Finding 2 (`0 ≤ pr` on unbounded Until). -/
noncomputable def skolemizedFormula (M : RatMDP) (m : ℕ) (hm : 0 < m)
    (q : RestrictedQuery ℕ) : Formula (Fintype.card (SkolemVar M m q)) :=
  let e := Fintype.equivFin (SkolemVar M m q)
  let vSched : Fin 1 → Fin M.nStates → Fin M.nActs → Fin (Fintype.card (SkolemVar M m q)) :=
    fun _ s α => e (.inl (s, α))
  let vExp : (Fin q.l → Fin M.nStates) → ExpVar M m q.body →
      Fin (Fintype.card (SkolemVar M m q)) :=
    fun sVec v => e (.inr (sVec, v))
  .and (phiSingleSched M (vSched 0))
    (.and
      (raAndFintype fun sVec : Fin q.l → Fin M.nStates =>
        .and (phiStutBlock M m q.body (vExp sVec))
          (phiSemBlock M m (fun _ => (0 : Fin 1)) q.body vSched (vExp sVec)))
      (evalStateQuantsFormula q.stateQuants fun sVec =>
        raEq (.var (vExp sVec (.holds (fun i => (sVec (q.bindState i), ⟨0, hm⟩))
          ⟨q.body, q.body.mem_subNQs_self⟩))) (.const 1)))

/-- Finite-prefix Skolemization: commuting an inner existential quantifier past any prefix of
`∀`/`∃` state quantifiers by introducing a choice function `Yf : (Fin l → S) → Y`. -/
theorem evalStateQuants_exists_iff {S Y : Type*} {l : ℕ}
    (qs : Fin l → QuantKind) (P : (Fin l → S) → Y → Prop) :
    evalStateQuants qs (fun sVec => ∃ y, P sVec y) ↔
      ∃ Yf : (Fin l → S) → Y, evalStateQuants qs (fun sVec => P sVec (Yf sVec)) := by
  induction l with
  | zero =>
    simp only [evalStateQuants_zero]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨fun _ => y, hy⟩
    · rintro ⟨Yf, hYf⟩; exact ⟨Yf Fin.elim0, hYf⟩
  | succ l ih =>
    rw [evalStateQuants_succ]
    simp_rw [evalStateQuants_succ]
    cases qs 0
    · simp only
      constructor
      · intro hall
        have hsk : ∀ s : S, ∃ g : (Fin l → S) → Y,
            evalStateQuants (fun i => qs i.succ) (fun rest => P (Fin.cons s rest) (g rest)) :=
          fun s => (ih (fun i => qs i.succ) (fun rest y => P (Fin.cons s rest) y)).1 (hall s)
        obtain ⟨G, hG⟩ := Classical.skolem.1 hsk
        refine ⟨fun v => G (v 0) (Fin.tail v), fun s => ?_⟩
        refine (evalStateQuants_congr (fun i => qs i.succ) fun rest => ?_).1 (hG s)
        simp
      · rintro ⟨Yf, hYf⟩ s
        exact (ih (fun i => qs i.succ) (fun rest y => P (Fin.cons s rest) y)).2
          ⟨fun rest => Yf (Fin.cons s rest), hYf s⟩
    · simp only
      constructor
      · rintro ⟨s, hs⟩
        obtain ⟨g, hg⟩ :=
          (ih (fun i => qs i.succ) (fun rest y => P (Fin.cons s rest) y)).1 hs
        refine ⟨fun v => g (Fin.tail v), s, ?_⟩
        refine (evalStateQuants_congr (fun i => qs i.succ) fun rest => ?_).1 hg
        simp
      · rintro ⟨Yf, s, hs⟩
        exact ⟨s, (ih (fun i => qs i.succ) (fun rest y => P (Fin.cons s rest) y)).2
          ⟨fun rest => Yf (Fin.cons s rest), hs⟩⟩

/-- **Soundness and completeness of the Skolemized existential encoding (Repair of Finding 1)**:
`skolemizedFormula M m hm q` is satisfiable over `ℝ` if and only if
`M.toMDP.SatisfiesRestricted m hm q`, for *all* combinations of `∀` and `∃` state quantifiers. -/
theorem skolemized_encoding_sound_complete (M : RatMDP) (m : ℕ) (hm : 0 < m)
    (q : RestrictedQuery ℕ) :
    (skolemizedFormula M m hm q).solutionSet.Nonempty ↔
      M.toMDP.SatisfiesRestricted m hm q := by
  let e := Fintype.equivFin (SkolemVar M m q)
  let vSched : Fin 1 → Fin M.nStates → Fin M.nActs → Fin (Fintype.card (SkolemVar M m q)) :=
    fun _ s α => e (.inl (s, α))
  let vExp : (Fin q.l → Fin M.nStates) → ExpVar M m q.body →
      Fin (Fintype.card (SkolemVar M m q)) :=
    fun sVec v => e (.inr (sVec, v))
  constructor
  · rintro ⟨x, hx⟩
    unfold skolemizedFormula at hx
    simp only [Formula.solutionSet, Set.mem_inter_iff, mem_phiSingleSched, mem_raAndFintype,
      mem_evalStateQuantsFormula, mem_raEq, Term.eval, Int.cast_one] at hx
    rcases hx with ⟨hsched, hblocks, htru⟩
    have hsched1 : ∀ r : Fin 1, IsValidSchedTable M (fun s α => x (vSched r s α)) := fun r => by
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr; exact hsched
    let σ := mkUniformMemoryless M (fun s α => x (vSched 0 s α)) hsched
    refine ⟨σ, mkUniformMemoryless_isActionSetUniform M _ hsched, ?_⟩
    have hstep : ∀ sVec : Fin q.l → Fin M.nStates,
        ∃ cs : Fin q.n → CountingStutterScheduler M.toMDP m hm,
          x (vExp sVec (.holds (fun i => (sVec (q.bindState i), ⟨0, hm⟩))
            ⟨q.body, q.body.mem_subNQs_self⟩)) = 1 ↔
          (M.toMDP.inducedProductDTMC (fun _ => σ) (fun i => (cs i).toStutterScheduler)).satNQ
            (embedProdState (fun i => (sVec (q.bindState i), ⟨0, hm⟩))) q.body.toNQ := by
      intro sVec
      obtain ⟨cs, _, hnq, _⟩ := phiExpBlock_sound M hm (fun _ => (0 : Fin 1)) q.body vSched
        (vExp sVec) x hsched1 (hblocks sVec).1 (hblocks sVec).2
      exact ⟨cs, (hnq q.body q.body.mem_subNQs_self
        (fun i => (sVec (q.bindState i), ⟨0, hm⟩))).2⟩
    obtain ⟨csF, hcsF⟩ := Classical.skolem.1 hstep
    refine (evalStateQuants_exists_iff q.stateQuants _).2 ⟨csF, ?_⟩
    refine (evalStateQuants_congr q.stateQuants fun sVec => ?_).1 htru
    exact hcsF sVec
  · rintro ⟨σ, hu, hsat⟩
    obtain ⟨csF, hcsF⟩ := (evalStateQuants_exists_iff q.stateQuants _).1 hsat
    let tbl : Fin M.nStates → Fin M.nActs → ℝ := fun s α => σ.act (Classical.arbitrary σ.Mode) s α
    have htbl : IsValidSchedTable M tbl := isValidSchedTable_of_isActionSetUniform M σ hu
    let tbls : Fin 1 → Fin M.nStates → Fin M.nActs → ℝ := fun _ => tbl
    have htbls : ∀ r, IsValidSchedTable M (tbls r) := fun _ => htbl
    let σ' : Scheduler.{0} M.toMDP := mkUniformMemoryless M tbl htbl
    let x : Fin (Fintype.card (SkolemVar M m q)) → ℝ := fun k =>
      match e.symm k with
      | .inl (s, α) => tbl s α
      | .inr (sVec, v) =>
        canonicalExpVal M hm (fun _ => (0 : Fin 1)) q.body tbls htbls (csF sVec) v
    have hxSched : ∀ r s α, x (vSched r s α) = tbls r s α := fun _ s α => by
      simp [x, vSched, tbls]
    have hxExp : ∀ sVec v, x (vExp sVec v) =
        canonicalExpVal M hm (fun _ => (0 : Fin 1)) q.body tbls htbls (csF sVec) v :=
      fun sVec v => by simp [x, vExp]
    refine ⟨x, ?_⟩
    unfold skolemizedFormula
    simp only [Formula.solutionSet, Set.mem_inter_iff, mem_phiSingleSched, mem_raAndFintype,
      mem_evalStateQuantsFormula, mem_raEq, Term.eval, Int.cast_one]
    refine ⟨?_, fun sVec => phiExpBlock_complete M hm (fun _ => (0 : Fin 1)) q.body vSched
      (vExp sVec) x tbls htbls (csF sVec) hxSched (hxExp sVec), ?_⟩
    · have hfun : (fun s α => x (vSched 0 s α)) = tbl :=
        funext fun s => funext fun α => hxSched 0 s α
      rw [hfun]; exact htbl
    · refine (evalStateQuants_congr q.stateQuants fun sVec => ?_).1 hcsF
      rw [hxExp, canonicalExpVal_holds_eq_one_iff]
      have hml_σ : σ.IsMemoryless := ((Scheduler.isActionSetUniform_iff σ).1 hu).1
      have hbisim := inducedProductDTMC_satNQ_of_isMemoryless M.toMDP
        (fun _ : Fin q.n => σ) (fun _ => hml_σ)
        (fun _ : Fin q.n => σ') (fun _ => Scheduler.mkMemoryless_isMemoryless _ _ _ _ _)
        (fun _ q1 _ s α => by
          have _ : Subsingleton σ.Mode := (Scheduler.isMemoryless_iff σ).1 hml_σ
          change σ.act q1 s α = σ.act (Classical.arbitrary σ.Mode) s α
          rw [Subsingleton.elim q1 (Classical.arbitrary σ.Mode)])
        (fun i => (csF sVec i).toStutterScheduler) q.body.toNQ
        (fun i => (σ.init (sVec (q.bindState i)),
          (csF sVec i).toStutterScheduler.init (sVec (q.bindState i)), sVec (q.bindState i)))
        (embedProdState (fun i => (sVec (q.bindState i), ⟨0, hm⟩)))
        (fun _ => rfl)
      exact hbisim

/-- **ETR Membership of Restricted AHyperPCTL Model Checking (Full Existential Fragment)**:
encoding `skolemizedFormula M m hm q` into `Cslib.Complexity.ETR` decides
`M.toMDP.SatisfiesRestricted m hm q` for all `∀`/`∃` state quantifiers. -/
theorem restricted_modelChecking_mem_ETR (M : RatMDP) (m : ℕ) (hm : 0 < m)
    (q : RestrictedQuery ℕ) :
    encFormula _ (skolemizedFormula M m hm q) ∈ ETR ↔
      M.toMDP.SatisfiesRestricted m hm q := by
  rw [encFormula_mem_ETR, skolemized_encoding_sound_complete]

/-! ### Part 2: Section 6 Arbitrary Quantifier Alternation & Quantifier Elimination -/

/-- Equivalence identifying `CountingStutterScheduler M m hm` with duration tables
`S → Act → Fin m`. -/
def countingStutterEquiv {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (m : ℕ) (hm : 0 < m) :
    CountingStutterScheduler M m hm ≃ (S → Act → Fin m) where
  toFun c := c.dur
  invFun d := ⟨d⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]
    [DecidableEq S] [DecidableEq Act] (M : MDP S AP Act) (m : ℕ) (hm : 0 < m) :
    Fintype (CountingStutterScheduler M m hm) :=
  Fintype.ofEquiv _ (countingStutterEquiv M m hm).symm

namespace MDP

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]

/-- Restricted semantics of stutter-quantified formulas (`main.tex:1110, 1338-1345`) quantifying
over `m`-bounded counting stutter-schedulers. -/
def satRestrictedStut (M : MDP S AP Act) (m : ℕ) (hm : 0 < m)
    {nSched nState : ℕ} (σs : Fin nSched → Scheduler.{0} M)
    (stateScheds : Fin nState → Fin nSched) (sVec : Fin nState → S) :
    ∀ {nStut : ℕ}, (Fin nStut → Fin nState) →
      (Fin nStut → CountingStutterScheduler M m hm) →
      RatStutterFormula AP nState nStut → Prop
  | _, stutStates, cs, .forallStut v φ =>
    ∀ c : CountingStutterScheduler M m hm,
      M.satRestrictedStut m hm σs stateScheds sVec (Fin.snoc stutStates v) (Fin.snoc cs c) φ
  | _, stutStates, cs, .existsStut v φ =>
    ∃ c : CountingStutterScheduler M m hm,
      M.satRestrictedStut m hm σs stateScheds sVec (Fin.snoc stutStates v) (Fin.snoc cs c) φ
  | _, stutStates, cs, .ofNQ φ =>
    (M.inducedProductDTMC (fun i => σs (stateScheds (stutStates i)))
      (fun i => (cs i).toStutterScheduler)).satNQ
      (fun i => ((σs (stateScheds (stutStates i))).init (sVec (stutStates i)),
        (cs i).toStutterScheduler.init (sVec (stutStates i)), sVec (stutStates i))) φ.toNQ

/-- Restricted semantics of state-quantified formulas (`main.tex:1106-1110, 1338-1345`). -/
def satRestrictedState (M : MDP S AP Act) (m : ℕ) (hm : 0 < m)
    {nSched : ℕ} (σs : Fin nSched → Scheduler.{0} M) :
    ∀ {nState : ℕ}, (Fin nState → Fin nSched) → (Fin nState → S) →
      RatStateFormula AP nSched nState → Prop
  | _, stateScheds, sVec, .forallState v φ =>
    ∀ s : S, M.satRestrictedState m hm σs (Fin.snoc stateScheds v) (Fin.snoc sVec s) φ
  | _, stateScheds, sVec, .existsState v φ =>
    ∃ s : S, M.satRestrictedState m hm σs (Fin.snoc stateScheds v) (Fin.snoc sVec s) φ
  | _, stateScheds, sVec, .ofStut φ =>
    M.satRestrictedStut m hm σs stateScheds sVec Fin.elim0 Fin.elim0 φ

/-- Restricted semantics of scheduler-quantified formulas (`main.tex:1106-1110, 1338-1345`)
with arbitrary quantifier alternation over action-set-uniform memoryless schedulers. -/
def satRestrictedSched (M : MDP S AP Act) (m : ℕ) (hm : 0 < m) :
    ∀ {nSched : ℕ}, (Fin nSched → Scheduler.{0} M) → RatSchedFormula AP nSched → Prop
  | _, σs, .forallSched φ =>
    ∀ σ : Scheduler.{0} M, σ.IsActionSetUniform → M.satRestrictedSched m hm (Fin.snoc σs σ) φ
  | _, σs, .existsSched φ =>
    ∃ σ : Scheduler.{0} M, σ.IsActionSetUniform ∧ M.satRestrictedSched m hm (Fin.snoc σs σ) φ
  | _, σs, .ofState φ =>
    M.satRestrictedState m hm σs Fin.elim0 Fin.elim0 φ

/-- Full alternating restricted AHyperPCTL satisfaction on `M` (`main.tex:1338-1347, 1418`). -/
def SatisfiesRestrictedFull (M : MDP S AP Act) (m : ℕ) (hm : 0 < m)
    (φ : RatAHyperPCTLFormula AP) : Prop :=
  M.satRestrictedSched m hm Fin.elim0 φ

end MDP

private theorem satRestrictedStut_of_isMemoryless {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (m : ℕ) (hm : 0 < m)
    {nSched nState nStut : ℕ}
    (σs σs' : Fin nSched → Scheduler.{0} M)
    (hml : ∀ r, (σs r).IsMemoryless) (hml' : ∀ r, (σs' r).IsMemoryless)
    (hact : ∀ r q q' s α, (σs r).act q s α = (σs' r).act q' s α)
    (stateScheds : Fin nState → Fin nSched) (sVec : Fin nState → S)
    (stutStates : Fin nStut → Fin nState) (cs : Fin nStut → CountingStutterScheduler M m hm)
    (φ : RatStutterFormula AP nState nStut) :
    M.satRestrictedStut m hm σs stateScheds sVec stutStates cs φ ↔
      M.satRestrictedStut m hm σs' stateScheds sVec stutStates cs φ := by
  induction φ with
  | forallStut v φ ih =>
    exact forall_congr' fun c => ih (Fin.snoc stutStates v) (Fin.snoc cs c)
  | existsStut v φ ih =>
    exact exists_congr fun c => ih (Fin.snoc stutStates v) (Fin.snoc cs c)
  | ofNQ φ =>
    exact inducedProductDTMC_satNQ_of_isMemoryless M
      (fun i => σs (stateScheds (stutStates i))) (fun i => hml _)
      (fun i => σs' (stateScheds (stutStates i))) (fun i => hml' _)
      (fun i q q' s α => hact _ q q' s α)
      (fun i => (cs i).toStutterScheduler) φ.toNQ _ _ (fun _ => rfl)

private theorem satRestrictedState_of_isMemoryless {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (m : ℕ) (hm : 0 < m)
    {nSched nState : ℕ} (σs σs' : Fin nSched → Scheduler.{0} M)
    (hml : ∀ r, (σs r).IsMemoryless) (hml' : ∀ r, (σs' r).IsMemoryless)
    (hact : ∀ r q q' s α, (σs r).act q s α = (σs' r).act q' s α)
    (stateScheds : Fin nState → Fin nSched) (sVec : Fin nState → S)
    (φ : RatStateFormula AP nSched nState) :
    M.satRestrictedState m hm σs stateScheds sVec φ ↔
      M.satRestrictedState m hm σs' stateScheds sVec φ := by
  induction φ with
  | forallState v φ ih =>
    exact forall_congr' fun s => ih (Fin.snoc stateScheds v) (Fin.snoc sVec s)
  | existsState v φ ih =>
    exact exists_congr fun s => ih (Fin.snoc stateScheds v) (Fin.snoc sVec s)
  | ofStut φ =>
    exact satRestrictedStut_of_isMemoryless M m hm σs σs' hml hml' hact stateScheds sVec
      Fin.elim0 Fin.elim0 φ

private theorem satRestrictedSched_of_isMemoryless {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (m : ℕ) (hm : 0 < m)
    {nSched : ℕ} (σs σs' : Fin nSched → Scheduler.{0} M)
    (hml : ∀ r, (σs r).IsMemoryless) (hml' : ∀ r, (σs' r).IsMemoryless)
    (hact : ∀ r q q' s α, (σs r).act q s α = (σs' r).act q' s α)
    (φ : RatSchedFormula AP nSched) :
    M.satRestrictedSched m hm σs φ ↔ M.satRestrictedSched m hm σs' φ := by
  induction φ with
  | forallSched φ ih =>
    refine forall_congr' fun σ => imp_congr_right fun hu => ?_
    have hmlσ : σ.IsMemoryless := ((Scheduler.isActionSetUniform_iff σ).1 hu).1
    refine ih (Fin.snoc σs σ) (Fin.snoc σs' σ)
      (fun r => Fin.lastCases (by rw [Fin.snoc_last]; exact hmlσ)
        (fun j => by rw [Fin.snoc_castSucc]; exact hml j) r)
      (fun r => Fin.lastCases (by rw [Fin.snoc_last]; exact hmlσ)
        (fun j => by rw [Fin.snoc_castSucc]; exact hml' j) r)
      (fun r => Fin.lastCases (by
        rw [Fin.snoc_last, Fin.snoc_last]
        intro q q' s α
        have _ : Subsingleton σ.Mode := (Scheduler.isMemoryless_iff σ).1 hmlσ
        rw [Subsingleton.elim q q'])
        (fun j => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hact j) r)
  | existsSched φ ih =>
    refine exists_congr fun σ => and_congr_right fun hu => ?_
    have hmlσ : σ.IsMemoryless := ((Scheduler.isActionSetUniform_iff σ).1 hu).1
    refine ih (Fin.snoc σs σ) (Fin.snoc σs' σ)
      (fun r => Fin.lastCases (by rw [Fin.snoc_last]; exact hmlσ)
        (fun j => by rw [Fin.snoc_castSucc]; exact hml j) r)
      (fun r => Fin.lastCases (by rw [Fin.snoc_last]; exact hmlσ)
        (fun j => by rw [Fin.snoc_castSucc]; exact hml' j) r)
      (fun r => Fin.lastCases (by
        rw [Fin.snoc_last, Fin.snoc_last]
        intro q q' s α
        have _ : Subsingleton σ.Mode := (Scheduler.isMemoryless_iff σ).1 hmlσ
        rw [Subsingleton.elim q q'])
        (fun j => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hact j) r)
  | ofState φ =>
    exact satRestrictedState_of_isMemoryless M m hm σs σs' hml hml' hact Fin.elim0 Fin.elim0 φ

/-! ### Semialgebraic Bridge & Finite-Block Projection -/

/-- Every integer-polynomial real-arithmetic formula defines a semialgebraic subset of `ℝ^N`. -/
theorem isSemialgebraic_solutionSet {N : ℕ} (p : Formula N) :
    IsSemialgebraic p.solutionSet := by
  induction p with
  | false => exact isSemialgebraic_empty
  | eqZero t =>
    have heq : (Formula.eqZero t).solutionSet =
        {x : Fin N → ℝ | MvPolynomial.eval x (t.toPolynomial.map (Int.castRingHom ℝ)) = 0} := by
      ext x
      simp only [Formula.solutionSet, Set.mem_ofPred_eq, MvPolynomial.eval_map,
        Term.eval_toPolynomial]
    rw [heq]
    exact isSemialgebraic_eval_eq_zero _
  | ltZero t =>
    have heq : (Formula.ltZero t).solutionSet =
        {x : Fin N → ℝ | 0 < MvPolynomial.eval x (-(t.toPolynomial.map (Int.castRingHom ℝ)))} := by
      ext x
      simp only [Formula.solutionSet, Set.mem_ofPred_eq, map_neg, MvPolynomial.eval_map,
        Term.eval_toPolynomial, Left.neg_pos_iff]
    rw [heq]
    exact isSemialgebraic_eval_pos _
  | not p ih => exact ih.compl
  | and p q ihp ihq => exact ihp.inter ihq
  | or p q ihp ihq => exact ihp.union ihq

private theorem isSemialgebraic_project_fin {α : Type*} :
    ∀ (k : ℕ) {S : Set (α ⊕ Fin k → ℝ)}, IsSemialgebraic S →
      IsSemialgebraic {x : α → ℝ | ∃ y : Fin k → ℝ, Sum.elim x y ∈ S}
  | 0, S, hS => by
    have heq : {x : α → ℝ | ∃ y : Fin 0 → ℝ, Sum.elim x y ∈ S} =
        (fun x : α → ℝ => x ∘ Sum.elim id Fin.elim0) ⁻¹' S := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy⟩
        have hfun : x ∘ Sum.elim id Fin.elim0 = Sum.elim x y := by
          ext (a | i)
          · rfl
          · exact i.elim0
        rwa [hfun]
      · intro hx
        refine ⟨Fin.elim0, ?_⟩
        have hfun : Sum.elim x Fin.elim0 = x ∘ Sum.elim id Fin.elim0 := by
          ext (a | i)
          · rfl
          · exact i.elim0
        rwa [hfun]
    rw [heq]
    exact hS.preimage_comp _
  | k + 1, S, hS => by
    let g : α ⊕ Fin (k + 1) → Option (α ⊕ Fin k) :=
      Sum.elim (some ∘ Sum.inl) (Fin.snoc (some ∘ Sum.inr) none)
    have hstep : IsSemialgebraic
        {z : α ⊕ Fin k → ℝ | ∃ a : ℝ, Sum.elim (z ∘ Sum.inl) (Fin.snoc (z ∘ Sum.inr) a) ∈ S} := by
      have hproj := (hS.preimage_comp g).image_comp_some
      convert hproj using 1
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨fun o => o.elim a z, ?_, rfl⟩
        have hfun : (fun o => o.elim a z) ∘ g =
            Sum.elim (z ∘ Sum.inl) (Fin.snoc (z ∘ Sum.inr) a) := by
          ext (u | i)
          · rfl
          · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [g]
        rwa [hfun]
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w none, ?_⟩
        have hfun : Sum.elim ((w ∘ some) ∘ Sum.inl) (Fin.snoc ((w ∘ some) ∘ Sum.inr) (w none)) =
            w ∘ g := by
          ext (u | i)
          · rfl
          · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [g]
        rwa [hfun]
    have hrec := isSemialgebraic_project_fin k hstep
    convert hrec using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, y (Fin.last k), ?_⟩
      have hfun : Sum.elim (Sum.elim x (Fin.init y) ∘ Sum.inl)
          (Fin.snoc (Sum.elim x (Fin.init y) ∘ Sum.inr) (y (Fin.last k))) = Sum.elim x y := by
        ext (u | i)
        · rfl
        · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rwa [hfun]
    · rintro ⟨y, a, hya⟩
      refine ⟨Fin.snoc y a, ?_⟩
      have hfun : Sum.elim x (Fin.snoc y a) =
          Sum.elim (Sum.elim x y ∘ Sum.inl) (Fin.snoc (Sum.elim x y ∘ Sum.inr) a) := by
        ext (u | i)
        · rfl
        · rfl
      rwa [hfun]

/-- Projecting out any finite block of real variables `β → ℝ` preserves semialgebraicity over `ℝ`
(via Tarski–Seidenberg projection closure from `TauCeti.Geometry.RealAlgebraic.CAD.Existence`). -/
theorem isSemialgebraic_project_fintype {α β : Type*} [Finite β]
    {S : Set (α ⊕ β → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic {x : α → ℝ | ∃ y : β → ℝ, Sum.elim x y ∈ S} := by
  let _ : Fintype β := Fintype.ofFinite β
  let e := Fintype.equivFin β
  let g : α ⊕ β → α ⊕ Fin (Fintype.card β) := Sum.map id e
  have hS' : IsSemialgebraic ((fun z : α ⊕ Fin (Fintype.card β) → ℝ => z ∘ g) ⁻¹' S) :=
    hS.preimage_comp g
  have hproj := isSemialgebraic_project_fin (Fintype.card β) hS'
  convert hproj using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ e.symm, ?_⟩
    have hfun : Sum.elim x (y ∘ e.symm) ∘ g = Sum.elim x y := by
      ext (a | b) <;> simp [g]
    rwa [hfun]
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ e, ?_⟩
    have hfun : Sum.elim x (y ∘ e) = Sum.elim x y ∘ g := by
      ext (a | b) <;> simp [g]
    rwa [hfun]

/-! ### Semialgebraicity & Quantifier Elimination for Arbitrary Quantifier Alternation -/

/-- Set of valid `nSched`-tuples of action-set-uniform memoryless scheduler tables for `M`. -/
def validAllScheds (M : RatMDP) (nSched : ℕ) :
    Set (Fin nSched × Fin M.nStates × Fin M.nActs → ℝ) :=
  {v | ∀ r : Fin nSched, IsValidSchedTable M (fun s α => v (r, s, α))}

private theorem isSemialgebraic_validAllScheds (M : RatMDP) (nSched : ℕ) :
    IsSemialgebraic (validAllScheds M nSched) := by
  let α := Fin nSched × Fin M.nStates × Fin M.nActs
  let e := Fintype.equivFin α
  let F : Formula (Fintype.card α) :=
    raAndFintype fun r : Fin nSched => phiSingleSched M (fun s α => e (r, s, α))
  have heq : validAllScheds M nSched = (fun v : α → ℝ => v ∘ e.symm) ⁻¹' F.solutionSet := by
    ext v
    simp only [validAllScheds, Set.mem_ofPred_eq, Set.mem_preimage, F, mem_raAndFintype,
      mem_phiSingleSched, Function.comp_apply, Equiv.symm_apply_apply]
  rw [heq]
  exact (isSemialgebraic_solutionSet F).preimage_comp e.symm

/-- The set of `nSched`-tuples of valid action-set-uniform memoryless scheduler tables
satisfying a `RatSchedFormula ℕ nSched` under `m`-bounded counting stutter-schedulers. -/
def schedSatSet (M : RatMDP) (m : ℕ) (hm : 0 < m) {nSched : ℕ}
    (φ : RatSchedFormula ℕ nSched) : Set (Fin nSched × Fin M.nStates × Fin M.nActs → ℝ) :=
  {v | ∃ h : ∀ r : Fin nSched, IsValidSchedTable M (fun s α => v (r, s, α)),
    M.toMDP.satRestrictedSched m hm
      (fun r => mkUniformMemoryless M (fun s α => v (r, s, α)) (h r)) φ}

private theorem isSemialgebraic_ofNQ (M : RatMDP) (m : ℕ) (hm : 0 < m)
    {nSched nState nStut : ℕ}
    (stateScheds : Fin nState → Fin nSched) (sVec : Fin nState → Fin M.nStates)
    (stutStates : Fin nStut → Fin nState)
    (cs : Fin nStut → CountingStutterScheduler M.toMDP m hm)
    (body : RatNQFormula ℕ nStut) :
    IsSemialgebraic
      {v : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
        ∃ h : ∀ r : Fin nSched, IsValidSchedTable M (fun s α => v (r, s, α)),
          (M.toMDP.inducedProductDTMC
            (fun i => mkUniformMemoryless M (fun s α => v (stateScheds (stutStates i), s, α))
              (h (stateScheds (stutStates i))))
            (fun i => (cs i).toStutterScheduler)).satNQ
            (embedProdState (fun i => (sVec (stutStates i), ⟨0, hm⟩))) body.toNQ} := by
  let α := Fin nSched × Fin M.nStates × Fin M.nActs
  let β := ExpVar M m body
  let e := Fintype.equivFin (α ⊕ β)
  let vSched : Fin nSched → Fin M.nStates → Fin M.nActs → Fin (Fintype.card (α ⊕ β)) :=
    fun r s a => e (.inl (r, s, a))
  let vExp : β → Fin (Fintype.card (α ⊕ β)) := fun b => e (.inr b)
  let F : Formula (Fintype.card (α ⊕ β)) :=
    .and (raAndFintype fun r : Fin nSched => phiSingleSched M (vSched r))
      (.and (phiStutBlock M m body vExp)
        (.and
          (raAndFintype fun p : Fin nStut × Fin M.nStates × Fin M.nActs =>
            raEq (.var (vExp (.stut p.1 p.2.1 p.2.2)))
              (.const (((cs p.1).dur p.2.1 p.2.2).1 : ℤ)))
          (.and (phiSemBlock M m (fun i => stateScheds (stutStates i)) body vSched vExp)
            (raEq (.var (vExp (.holds (fun i => (sVec (stutStates i), ⟨0, hm⟩))
              ⟨body, body.mem_subNQs_self⟩))) (.const 1)))))
  have hS : IsSemialgebraic ((fun z : α ⊕ β → ℝ => z ∘ e.symm) ⁻¹' F.solutionSet) :=
    (isSemialgebraic_solutionSet F).preimage_comp e.symm
  have hproj := isSemialgebraic_project_fintype hS
  convert hproj using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨h, hsat⟩
    let tbls : Fin nSched → Fin M.nStates → Fin M.nActs → ℝ := fun r s a => v (r, s, a)
    refine ⟨canonicalExpVal M hm (fun i => stateScheds (stutStates i)) body tbls h cs, ?_⟩
    let x : Fin (Fintype.card (α ⊕ β)) → ℝ :=
      Sum.elim v (canonicalExpVal M hm (fun i => stateScheds (stutStates i)) body tbls h cs) ∘
        e.symm
    have hxSched : ∀ r s a, x (vSched r s a) = tbls r s a := fun r s a => by
      simp [x, vSched, tbls]
    have hxExp : ∀ b, x (vExp b) =
        canonicalExpVal M hm (fun i => stateScheds (stutStates i)) body tbls h cs b := fun b => by
      simp [x, vExp]
    have hblk := phiExpBlock_complete M hm (fun i => stateScheds (stutStates i)) body vSched vExp
      x tbls h cs hxSched hxExp
    change x ∈ F.solutionSet
    unfold F
    simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raAndFintype, mem_phiSingleSched,
      mem_raEq, Term.eval, Int.cast_natCast, Int.cast_one]
    refine ⟨fun r => ?_, hblk.1, fun ⟨i, s, a⟩ => by rw [hxExp]; rfl, hblk.2, ?_⟩
    · have hfun : (fun s a => x (vSched r s a)) = tbls r :=
        funext fun s => funext fun a => hxSched r s a
      rw [hfun]; exact h r
    · rw [hxExp, canonicalExpVal_holds_eq_one_iff]
      exact hsat
  · rintro ⟨y, hy⟩
    let x : Fin (Fintype.card (α ⊕ β)) → ℝ := Sum.elim v y ∘ e.symm
    have hxSched : ∀ r s a, x (vSched r s a) = v (r, s, a) := fun r s a => by simp [x, vSched]
    have hxExp : ∀ b, x (vExp b) = y b := fun b => by simp [x, vExp]
    change x ∈ F.solutionSet at hy
    unfold F at hy
    simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raAndFintype, mem_phiSingleSched,
      mem_raEq, Term.eval, Int.cast_natCast, Int.cast_one] at hy
    rcases hy with ⟨hsched, hstut, hcs_pin, hsem, hhold⟩
    obtain ⟨cs', hcs'_eq, hnq, _⟩ :=
      phiExpBlock_sound M hm (fun i => stateScheds (stutStates i)) body vSched vExp x
        hsched hstut hsem
    have hcs_eq : cs' = cs := by
      funext i; ext s a
      have h1 := hcs'_eq i s a
      have h2 := hcs_pin (i, s, a)
      exact Nat.cast_injective (R := ℝ) (h1.symm.trans h2)
    subst hcs_eq
    have hv : ∀ r : Fin nSched, IsValidSchedTable M (fun s a => v (r, s, a)) := fun r => by
      have hfun : (fun s a => v (r, s, a)) = (fun s a => x (vSched r s a)) :=
        funext fun s => funext fun a => (hxSched r s a).symm
      rw [hfun]; exact hsched r
    refine ⟨hv, ?_⟩
    have hsat := (hnq body body.mem_subNQs_self
      (fun i => (sVec (stutStates i), ⟨0, hm⟩))).2.1 hhold
    have hD_eq : M.toMDP.inducedProductDTMC
        (fun i => mkUniformMemoryless M (fun s a => x (vSched (stateScheds (stutStates i)) s a))
          (hsched (stateScheds (stutStates i))))
        (fun i => (cs' i).toStutterScheduler) =
      M.toMDP.inducedProductDTMC
        (fun i => mkUniformMemoryless M (fun s a => v (stateScheds (stutStates i), s, a))
          (hv (stateScheds (stutStates i))))
        (fun i => (cs' i).toStutterScheduler) := by
      congr 1; funext i
      exact mkUniformMemoryless_congr M _ _ fun s a => hxSched _ s a
    rwa [hD_eq] at hsat

private theorem isSemialgebraic_satRestrictedStut (M : RatMDP) (m : ℕ) (hm : 0 < m)
    {nSched nState nStut : ℕ}
    (stateScheds : Fin nState → Fin nSched) (sVec : Fin nState → Fin M.nStates)
    (stutStates : Fin nStut → Fin nState)
    (cs : Fin nStut → CountingStutterScheduler M.toMDP m hm)
    (φ : RatStutterFormula ℕ nState nStut) :
    IsSemialgebraic
      {v : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
        ∃ h : ∀ r : Fin nSched, IsValidSchedTable M (fun s α => v (r, s, α)),
          M.toMDP.satRestrictedStut m hm
            (fun r => mkUniformMemoryless M (fun s α => v (r, s, α)) (h r))
            stateScheds sVec stutStates cs φ} := by
  induction φ with
  | forallStut v φ ih =>
    have hset :
        {w : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
          ∃ h : ∀ r, IsValidSchedTable M (fun s α => w (r, s, α)),
            M.toMDP.satRestrictedStut m hm
              (fun r => mkUniformMemoryless M (fun s α => w (r, s, α)) (h r))
              stateScheds sVec stutStates cs (.forallStut v φ)} =
        validAllScheds M nSched ∩
          ⋂ c : CountingStutterScheduler M.toMDP m hm,
            {w : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
              ∃ h : ∀ r, IsValidSchedTable M (fun s α => w (r, s, α)),
                M.toMDP.satRestrictedStut m hm
                  (fun r => mkUniformMemoryless M (fun s α => w (r, s, α)) (h r))
                  stateScheds sVec (Fin.snoc stutStates v) (Fin.snoc cs c) φ} := by
      ext w
      simp only [validAllScheds, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨h, hall⟩ => ⟨h, fun c => ⟨h, hall c⟩⟩,
        fun ⟨h, hall⟩ => ⟨h, fun c => let ⟨_, hc⟩ := hall c; hc⟩⟩
    rw [hset]
    exact (isSemialgebraic_validAllScheds M nSched).inter
      (IsSemialgebraic.iInter fun c => ih (Fin.snoc stutStates v) (Fin.snoc cs c))
  | existsStut v φ ih =>
    have hset :
        {w : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
          ∃ h : ∀ r, IsValidSchedTable M (fun s α => w (r, s, α)),
            M.toMDP.satRestrictedStut m hm
              (fun r => mkUniformMemoryless M (fun s α => w (r, s, α)) (h r))
              stateScheds sVec stutStates cs (.existsStut v φ)} =
        ⋃ c : CountingStutterScheduler M.toMDP m hm,
          {w : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
            ∃ h : ∀ r, IsValidSchedTable M (fun s α => w (r, s, α)),
              M.toMDP.satRestrictedStut m hm
                (fun r => mkUniformMemoryless M (fun s α => w (r, s, α)) (h r))
                stateScheds sVec (Fin.snoc stutStates v) (Fin.snoc cs c) φ} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨h, c, hc⟩ => ⟨c, h, hc⟩, fun ⟨c, h, hc⟩ => ⟨h, c, hc⟩⟩
    rw [hset]
    exact IsSemialgebraic.iUnion fun c => ih (Fin.snoc stutStates v) (Fin.snoc cs c)
  | ofNQ body =>
    convert isSemialgebraic_ofNQ M m hm stateScheds sVec stutStates cs body using 1
    rfl

private theorem isSemialgebraic_satRestrictedState (M : RatMDP) (m : ℕ) (hm : 0 < m)
    {nSched nState : ℕ}
    (stateScheds : Fin nState → Fin nSched) (sVec : Fin nState → Fin M.nStates)
    (φ : RatStateFormula ℕ nSched nState) :
    IsSemialgebraic
      {v : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
        ∃ h : ∀ r : Fin nSched, IsValidSchedTable M (fun s α => v (r, s, α)),
          M.toMDP.satRestrictedState m hm
            (fun r => mkUniformMemoryless M (fun s α => v (r, s, α)) (h r))
            stateScheds sVec φ} := by
  induction φ with
  | forallState v φ ih =>
    have hset :
        {w : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
          ∃ h : ∀ r, IsValidSchedTable M (fun s α => w (r, s, α)),
            M.toMDP.satRestrictedState m hm
              (fun r => mkUniformMemoryless M (fun s α => w (r, s, α)) (h r))
              stateScheds sVec (.forallState v φ)} =
        validAllScheds M nSched ∩
          ⋂ s : Fin M.nStates,
            {w : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
              ∃ h : ∀ r, IsValidSchedTable M (fun s α => w (r, s, α)),
                M.toMDP.satRestrictedState m hm
                  (fun r => mkUniformMemoryless M (fun s α => w (r, s, α)) (h r))
                  (Fin.snoc stateScheds v) (Fin.snoc sVec s) φ} := by
      ext w
      simp only [validAllScheds, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨h, hall⟩ => ⟨h, fun s => ⟨h, hall s⟩⟩,
        fun ⟨h, hall⟩ => ⟨h, fun s => let ⟨_, hs⟩ := hall s; hs⟩⟩
    rw [hset]
    exact (isSemialgebraic_validAllScheds M nSched).inter
      (IsSemialgebraic.iInter fun s => ih (Fin.snoc stateScheds v) (Fin.snoc sVec s))
  | existsState v φ ih =>
    have hset :
        {w : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
          ∃ h : ∀ r, IsValidSchedTable M (fun s α => w (r, s, α)),
            M.toMDP.satRestrictedState m hm
              (fun r => mkUniformMemoryless M (fun s α => w (r, s, α)) (h r))
              stateScheds sVec (.existsState v φ)} =
        ⋃ s : Fin M.nStates,
          {w : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ |
            ∃ h : ∀ r, IsValidSchedTable M (fun s α => w (r, s, α)),
              M.toMDP.satRestrictedState m hm
                (fun r => mkUniformMemoryless M (fun s α => w (r, s, α)) (h r))
                (Fin.snoc stateScheds v) (Fin.snoc sVec s) φ} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨h, s, hs⟩ => ⟨s, h, hs⟩, fun ⟨s, h, hs⟩ => ⟨h, s, hs⟩⟩
    rw [hset]
    exact IsSemialgebraic.iUnion fun s => ih (Fin.snoc stateScheds v) (Fin.snoc sVec s)
  | ofStut φ =>
    exact isSemialgebraic_satRestrictedStut M m hm stateScheds sVec Fin.elim0 Fin.elim0 φ

private def snocSchedEquiv (M : RatMDP) (nSched : ℕ) :
    Fin (nSched + 1) × Fin M.nStates × Fin M.nActs ≃
      (Fin nSched × Fin M.nStates × Fin M.nActs) ⊕ (Fin M.nStates × Fin M.nActs) where
  toFun p :=
    Fin.lastCases (.inr p.2) (fun j => .inl (j, p.2)) p.1
  invFun
    | .inl (j, sa) => (j.castSucc, sa)
    | .inr sa => (Fin.last nSched, sa)
  left_inv p := by
    rcases p with ⟨r, sa⟩
    refine Fin.lastCases ?_ (fun j => ?_) r <;> simp
  right_inv x := by
    rcases x with ⟨j, sa⟩ | sa <;> simp

private theorem snocSched_mkUniform_eq (M : RatMDP) {nSched : ℕ}
    (v : Fin nSched × Fin M.nStates × Fin M.nActs → ℝ)
    (y : Fin M.nStates × Fin M.nActs → ℝ)
    (hv : ∀ r : Fin nSched, IsValidSchedTable M (fun s α => v (r, s, α)))
    (hy : IsValidSchedTable M (fun s α => y (s, α)))
    (hsnoc : ∀ r : Fin (nSched + 1),
      IsValidSchedTable M (fun s α => (Sum.elim v y ∘ snocSchedEquiv M nSched) (r, s, α))) :
    Fin.snoc (fun r => mkUniformMemoryless M (fun s α => v (r, s, α)) (hv r))
      (mkUniformMemoryless M (fun s α => y (s, α)) hy) =
    fun r => mkUniformMemoryless M
      (fun s α => (Sum.elim v y ∘ snocSchedEquiv M nSched) (r, s, α)) (hsnoc r) := by
  funext r
  refine Fin.lastCases ?_ (fun j => ?_) r
  · rw [Fin.snoc_last]
    exact mkUniformMemoryless_congr M _ _ fun s α => by simp [snocSchedEquiv]
  · rw [Fin.snoc_castSucc]
    exact mkUniformMemoryless_congr M _ _ fun s α => by simp [snocSchedEquiv]

/-- **Section 6 Semialgebraicity Theorem (`main.tex:1338-1347`)**: for *every* alternating
scheduler-quantified AHyperPCTL formula `φ : RatSchedFormula ℕ nSched`, the set
`schedSatSet M m hm φ` of satisfying action-set-uniform memoryless scheduler tuples is a
semialgebraic subset of `ℝ^(nSched · |S| · |Act|)`. -/
theorem restricted_alternating_isSemialgebraic (M : RatMDP) (m : ℕ) (hm : 0 < m)
    {nSched : ℕ} (φ : RatSchedFormula ℕ nSched) :
    IsSemialgebraic (schedSatSet M m hm φ) := by
  induction φ with
  | ofState φ => exact isSemialgebraic_satRestrictedState M m hm Fin.elim0 Fin.elim0 φ
  | @existsSched k φ ih =>
    let e := snocSchedEquiv M k
    have hpre : IsSemialgebraic ((fun z => z ∘ e) ⁻¹' schedSatSet M m hm φ) :=
      ih.preimage_comp e
    have hproj := isSemialgebraic_project_fintype hpre
    convert hproj using 1
    ext v
    simp only [schedSatSet, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hv, σ, hu, hsat⟩
      let y : Fin M.nStates × Fin M.nActs → ℝ :=
        fun sa => σ.act (Classical.arbitrary σ.Mode) sa.1 sa.2
      have hy : IsValidSchedTable M (fun s α => y (s, α)) :=
        isValidSchedTable_of_isActionSetUniform M σ hu
      have hsnoc : ∀ r : Fin (k + 1),
          IsValidSchedTable M (fun s α => (Sum.elim v y ∘ e) (r, s, α)) := fun r =>
        Fin.lastCases (by simpa [e, snocSchedEquiv] using hy)
          (fun j => by simpa [e, snocSchedEquiv] using hv j) r
      refine ⟨y, hsnoc, ?_⟩
      rw [← snocSched_mkUniform_eq M v y hv hy hsnoc]
      have hmlσ : σ.IsMemoryless := ((Scheduler.isActionSetUniform_iff σ).1 hu).1
      refine (satRestrictedSched_of_isMemoryless M.toMDP m hm
        (Fin.snoc (fun r => mkUniformMemoryless M (fun s α => v (r, s, α)) (hv r)) σ)
        (Fin.snoc (fun r => mkUniformMemoryless M (fun s α => v (r, s, α)) (hv r))
          (mkUniformMemoryless M (fun s α => y (s, α)) hy))
        (fun r => Fin.lastCases (by rw [Fin.snoc_last]; exact hmlσ)
          (fun _ => by
            rw [Fin.snoc_castSucc]; exact Scheduler.mkMemoryless_isMemoryless _ _ _ _ _) r)
        (fun r => Fin.lastCases
          (by rw [Fin.snoc_last]; exact Scheduler.mkMemoryless_isMemoryless _ _ _ _ _)
          (fun _ => by
            rw [Fin.snoc_castSucc]; exact Scheduler.mkMemoryless_isMemoryless _ _ _ _ _) r)
        (fun r => Fin.lastCases (by
          rw [Fin.snoc_last, Fin.snoc_last]
          intro q _ s α
          have _ : Subsingleton σ.Mode := (Scheduler.isMemoryless_iff σ).1 hmlσ
          change σ.act q s α = σ.act (Classical.arbitrary σ.Mode) s α
          rw [Subsingleton.elim q (Classical.arbitrary σ.Mode)])
          (fun j => by
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            intro _ _ _ _; rfl) r) φ).1 hsat
    · rintro ⟨y, hsnoc, hsat⟩
      have hv : ∀ r : Fin k, IsValidSchedTable M (fun s α => v (r, s, α)) := fun r => by
        simpa [e, snocSchedEquiv] using hsnoc r.castSucc
      have hy : IsValidSchedTable M (fun s α => y (s, α)) := by
        simpa [e, snocSchedEquiv] using hsnoc (Fin.last k)
      refine ⟨hv, mkUniformMemoryless M (fun s α => y (s, α)) hy,
        mkUniformMemoryless_isActionSetUniform M _ hy, ?_⟩
      rwa [snocSched_mkUniform_eq M v y hv hy hsnoc]
  | @forallSched k φ ih =>
    let e := snocSchedEquiv M k
    let bad : Set (Fin (k + 1) × Fin M.nStates × Fin M.nActs → ℝ) :=
      validAllScheds M (k + 1) \ schedSatSet M m hm φ
    have hbad : IsSemialgebraic bad := (isSemialgebraic_validAllScheds M (k + 1)).sdiff ih
    have hpre : IsSemialgebraic ((fun z => z ∘ e) ⁻¹' bad) := hbad.preimage_comp e
    have hproj := (isSemialgebraic_project_fintype hpre).compl
    have hres := (isSemialgebraic_validAllScheds M k).inter hproj
    convert hres using 1
    ext v
    simp only [schedSatSet, validAllScheds, bad, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff, not_exists, not_and]
    constructor
    · rintro ⟨hv, hall⟩
      refine ⟨hv, fun y hsnoc hnot => hnot hsnoc ?_⟩
      have hy : IsValidSchedTable M (fun s α => y (s, α)) := by
        simpa [e, snocSchedEquiv] using hsnoc (Fin.last k)
      have hsat := hall (mkUniformMemoryless M (fun s α => y (s, α)) hy)
        (mkUniformMemoryless_isActionSetUniform M _ hy)
      rwa [snocSched_mkUniform_eq M v y hv hy hsnoc] at hsat
    · rintro ⟨hv, hall⟩
      refine ⟨hv, fun σ hu => ?_⟩
      let y : Fin M.nStates × Fin M.nActs → ℝ :=
        fun sa => σ.act (Classical.arbitrary σ.Mode) sa.1 sa.2
      have hy : IsValidSchedTable M (fun s α => y (s, α)) :=
        isValidSchedTable_of_isActionSetUniform M σ hu
      have hsnoc : ∀ r : Fin (k + 1),
          IsValidSchedTable M (fun s α => (Sum.elim v y ∘ e) (r, s, α)) := fun r =>
        Fin.lastCases (by simpa [e, snocSchedEquiv] using hy)
          (fun j => by simpa [e, snocSchedEquiv] using hv j) r
      have hsat : M.toMDP.satRestrictedSched m hm
          (fun r => mkUniformMemoryless M (fun s α => (Sum.elim v y ∘ e) (r, s, α)) (hsnoc r))
          φ := by
        by_contra hnot
        exact hall y hsnoc (fun _ => hnot)
      rw [← snocSched_mkUniform_eq M v y hv hy hsnoc] at hsat
      have hmlσ : σ.IsMemoryless := ((Scheduler.isActionSetUniform_iff σ).1 hu).1
      exact (satRestrictedSched_of_isMemoryless M.toMDP m hm
        (Fin.snoc (fun r => mkUniformMemoryless M (fun s α => v (r, s, α)) (hv r)) σ)
        (Fin.snoc (fun r => mkUniformMemoryless M (fun s α => v (r, s, α)) (hv r))
          (mkUniformMemoryless M (fun s α => y (s, α)) hy))
        (fun r => Fin.lastCases (by rw [Fin.snoc_last]; exact hmlσ)
          (fun _ => by
            rw [Fin.snoc_castSucc]; exact Scheduler.mkMemoryless_isMemoryless _ _ _ _ _) r)
        (fun r => Fin.lastCases
          (by rw [Fin.snoc_last]; exact Scheduler.mkMemoryless_isMemoryless _ _ _ _ _)
          (fun _ => by
            rw [Fin.snoc_castSucc]; exact Scheduler.mkMemoryless_isMemoryless _ _ _ _ _) r)
        (fun r => Fin.lastCases (by
          rw [Fin.snoc_last, Fin.snoc_last]
          intro q _ s α
          have _ : Subsingleton σ.Mode := (Scheduler.isMemoryless_iff σ).1 hmlσ
          change σ.act q s α = σ.act (Classical.arbitrary σ.Mode) s α
          rw [Subsingleton.elim q (Classical.arbitrary σ.Mode)])
          (fun j => by
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            intro _ _ _ _; rfl) r) φ).2 hsat

/-- **Section 6 Quantifier Elimination Theorem (`main.tex:1338-1347`)**: for every alternating
`RatSchedFormula ℕ nSched`, there exists a quantifier-free first-order formula `ψ` in the
language of ordered rings with real parameters that characterizes the exact set
`schedSatSet M m hm φ` of satisfying action-set-uniform memoryless scheduler tuples. -/
theorem restricted_alternating_exists_isQF (M : RatMDP) (m : ℕ) (hm : 0 < m)
    {nSched : ℕ} (φ : RatSchedFormula ℕ nSched) :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ := FirstOrder.Language.orderStructure ℝ
    ∃ ψ : (Language.ring.sum Language.order).Formula
        (ℝ ⊕ (Fin nSched × Fin M.nStates × Fin M.nActs)),
      ψ.IsQF ∧ schedSatSet M m hm φ = {v | ψ.Realize (Sum.elim id v)} := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  exact isSemialgebraic_iff_exists_isQF.1 (restricted_alternating_isSemialgebraic M m hm φ)

/-- **Closed Quantifier-Free Equivalence (`main.tex:1418`)**: for every closed alternating
AHyperPCTL formula `φ : RatAHyperPCTLFormula ℕ`, `M.toMDP.SatisfiesRestrictedFull m hm φ` is
equivalent to the realization over `ℝ` of a quantifier-free ordered-ring sentence with real
parameters. -/
theorem restricted_closed_exists_isQF (M : RatMDP) (m : ℕ) (hm : 0 < m)
    (φ : RatAHyperPCTLFormula ℕ) :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ := FirstOrder.Language.orderStructure ℝ
    ∃ ψ : (Language.ring.sum Language.order).Formula
        (ℝ ⊕ (Fin 0 × Fin M.nStates × Fin M.nActs)),
      ψ.IsQF ∧
      (M.toMDP.SatisfiesRestrictedFull m hm φ ↔
        ψ.Realize (Sum.elim id (fun p => p.1.elim0))) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  obtain ⟨ψ, hqf, hset⟩ := restricted_alternating_exists_isQF M m hm φ
  refine ⟨ψ, hqf, ?_⟩
  have hmem : (fun p : Fin 0 × Fin M.nStates × Fin M.nActs => p.1.elim0) ∈
      schedSatSet M m hm φ ↔ ψ.Realize (Sum.elim id (fun p => p.1.elim0)) := by
    rw [hset]; rfl
  rw [← hmem]
  unfold schedSatSet MDP.SatisfiesRestrictedFull
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hsat
    refine ⟨fun r => r.elim0, ?_⟩
    have hfun : (fun r : Fin 0 => mkUniformMemoryless M
        (fun s α => (r.elim0 : ℝ)) (r.elim0)) = Fin.elim0 := funext fun r => r.elim0
    rwa [hfun]
  · rintro ⟨_, hsat⟩
    have hfun : (fun r : Fin 0 => mkUniformMemoryless M
        (fun s α => (r.elim0 : ℝ)) (r.elim0)) = Fin.elim0 := funext fun r => r.elim0
    rwa [hfun] at hsat

end Papers.arxiv_2307_05282

end
