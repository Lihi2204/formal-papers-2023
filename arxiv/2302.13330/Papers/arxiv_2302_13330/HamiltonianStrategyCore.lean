module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.DifferentialEquationStrategy
public import Papers.arxiv_2302_13330.PathCleanup

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Section 5.1 Adaptive Hamiltonian Strategy and Deferred-Decision Analysis

Five-case adaptive strategy `hamAdaptiveStrategy`, deterministic path/matching/red-green-useless
state invariants, deferred-decision equivalence filtration `hamDeferredFiltration`, PMF constancy
on equivalence classes, Chernoff step-boundedness for `R(t + 1) - R(t)`, and exact conditional
trend formulas matching ODE `(12)` under standard Lean axioms for *Power of $k$ Choices in the
Semi-Random Graph Process* by Paweł Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `HamState`, `hamStateOfHist`, `hamValidHist`, `hamX`, `hamY`, `hamR`: deterministic state
  tracking the path $P_t$, matching pairs, and red edges.
* `hamAdaptiveStrategy`, `hamState_invariant`, `hasPathOrderGe_hamX`, `six_part_counts`:
  five-case adaptive strategy and structural invariants (`IsPathList`, disjointness, red
  separation `≥ 3`, `5R ≤ X + 6`, and six-set vertex partition counts).
* `hamProfile`, `hamDeferredEquiv`, `hamDeferredFiltration`,
  `historyPMF_hamAdaptiveStrategy_eq_of_equiv`: deferred-decision equivalence relation, finite
  quotient filtration, fiber bijection, and exact PMF constancy.

## Source correspondence

Source file: `main.tex`:
* Section 5.1 (`\label{sec:ham_upperbound}`, lines 565--640): five-case strategy, deferred
  exposure $H_t$, difference equations `(\ref{diff-X})`--`(\ref{diff-R})`, and Chernoff
  boundedness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: State Representation, Partition, and Five-Case Transition -/

section StateDefs

/-- Adaptive Hamiltonian state on `Fin n`: current simple path `path`, vertex-disjoint matching
pairs `pairs` outside `path`, and active red edges `redEdge x = some (z, s)`. -/
@[ext]
structure HamState (n : ℕ) where
  /-- Current vertex list of the path `P_t`. -/
  path : List (Fin n)
  /-- Disjoint matching pairs outside `path`. -/
  pairs : List (Fin n × Fin n)
  /-- Active red edge `(target, creationRound)` for each red vertex on `path`. -/
  redEdge : Fin n → Option (Fin n × ℕ)

/-- Initial Hamiltonian state at round `0`: singleton path `[0]`, empty matching, no red edges. -/
def hamInitState (n : ℕ) [NeZero n] : HamState n where
  path := [0]
  pairs := []
  redEdge := fun _ ↦ none

@[simp] theorem hamInitState_path (n : ℕ) [NeZero n] : (hamInitState n).path = [0] := (rfl)
@[simp] theorem hamInitState_pairs (n : ℕ) [NeZero n] : (hamInitState n).pairs = [] := (rfl)
@[simp] theorem hamInitState_redEdge (n : ℕ) [NeZero n] (x : Fin n) :
    (hamInitState n).redEdge x = none := (rfl)

/-- Flat list of vertices belonging to matching pairs in `st.pairs`. -/
def HamState.matchedList {n : ℕ} (st : HamState n) : List (Fin n) :=
  st.pairs.map Prod.fst ++ st.pairs.map Prod.snd

theorem HamState.matchedList_def {n : ℕ} (st : HamState n) :
    st.matchedList = st.pairs.map Prod.fst ++ st.pairs.map Prod.snd := (rfl)

/-- Boolean indicator of whether vertex `x` is currently red in `st`. -/
def HamState.isRed {n : ℕ} (st : HamState n) (x : Fin n) : Bool := (st.redEdge x).isSome

theorem HamState.isRed_eq {n : ℕ} (st : HamState n) (x : Fin n) :
    st.isRed x = (st.redEdge x).isSome := (rfl)

theorem HamState.isRed_def {n : ℕ} (st : HamState n) (x : Fin n) :
    st.isRed x = (st.redEdge x).isSome := (rfl)

/-- Whether vertex `x` currently holds an active red edge created at round `r`. -/
def HamState.hasActiveRound {n : ℕ} (st : HamState n) (x : Fin n) (r : ℕ) : Bool :=
  match st.redEdge x with | some (_, s) => decide (s = r) | none => false

@[simp] theorem HamState.hasActiveRound_def {n : ℕ} (st : HamState n) (x : Fin n) (r : ℕ) :
    st.hasActiveRound x r =
      (match st.redEdge x with | some (_, s) => decide (s = r) | none => false) := (rfl)

/-- Number of active red edges in `st` whose outside endpoint equals `v`. -/
def HamState.redLoad {n : ℕ} (st : HamState n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun x : Fin n ↦ ((st.redEdge x).map Prod.fst == some v : Bool)).card

theorem HamState.redLoad_def {n : ℕ} (st : HamState n) (v : Fin n) :
    st.redLoad v =
      (Finset.univ.filter fun x : Fin n ↦ ((st.redEdge x).map Prod.fst == some v : Bool)).card :=
  (rfl)

/-- Path index predicate: whether index `i` is valid and `st.path[i]` is red. -/
def HamState.isRedAt {n : ℕ} (st : HamState n) (i : ℕ) : Bool :=
  if h : i < st.path.length then st.isRed st.path[i] else false

/-- Path index predicate: whether index `i` is green (non-red path neighbor of red). -/
def HamState.isGreenAt {n : ℕ} (st : HamState n) (i : ℕ) : Bool :=
  i < st.path.length && !st.isRedAt i && ((0 < i && st.isRedAt (i - 1)) || st.isRedAt (i + 1))

/-- Path index predicate: whether index `i` is at path distance `2` from red (non-red/green). -/
def HamState.isDist2At {n : ℕ} (st : HamState n) (i : ℕ) : Bool :=
  i < st.path.length && !st.isRedAt i && !st.isGreenAt i &&
    ((1 < i && st.isRedAt (i - 2)) || st.isRedAt (i + 2))

/-- Number of red vertices on `st.path`. -/
def HamState.numRed {n : ℕ} (st : HamState n) : ℕ := (st.path.filter st.isRed).length

/-- Boolean indicator of whether vertex `u` is green in `st`. -/
def HamState.isGreen {n : ℕ} (st : HamState n) (u : Fin n) : Bool :=
  (List.range st.path.length).any fun i ↦ st.isGreenAt i && decide (st.path[i]? = some u)

/-- Boolean indicator of whether vertex `u` is at distance `2` from red (not red/green). -/
def HamState.isDist2 {n : ℕ} (st : HamState n) (u : Fin n) : Bool :=
  (List.range st.path.length).any fun i ↦ st.isDist2At i && decide (st.path[i]? = some u)

/-- Non-red, non-green vertices on `st.path` in canonical path order. -/
def HamState.nonRGList {n : ℕ} (st : HamState n) : List (Fin n) :=
  st.path.filter fun u ↦ !st.isRed u && !st.isGreen u

/-- Canonical list of useless vertices on `st.path`: all `dist = 2` vertices plus canonical
padding to `min (2 * R) nonRGList.length`. -/
def HamState.uselessList {n : ℕ} (st : HamState n) : List (Fin n) :=
  let d2 := st.path.filter st.isDist2
  let pad := (st.nonRGList.filter fun u ↦ !st.isDist2 u).take
    (min (2 * st.numRed) st.nonRGList.length - d2.length)
  d2 ++ pad

/-- Boolean indicator of whether vertex `u` is useless in `st`. -/
def HamState.isUseless {n : ℕ} (st : HamState n) (u : Fin n) : Bool :=
  decide (u ∈ st.uselessList)

/-- Boolean indicator of whether vertex `u` is permissible on `st.path`. -/
def HamState.isPermissible {n : ℕ} (st : HamState n) (u : Fin n) : Bool :=
  decide (u ∈ st.path) && !st.isRed u && !st.isGreen u && !st.isUseless u

/-- Boolean indicator of whether vertex `u` is matched in `st.pairs`. -/
def HamState.isMatched {n : ℕ} (st : HamState n) (u : Fin n) : Bool :=
  decide (u ∈ st.matchedList)

/-- Boolean indicator of whether vertex `u` is unsaturated (`∉ path` and `∉ matchedList`). -/
def HamState.isUnsat {n : ℕ} (st : HamState n) (u : Fin n) : Bool :=
  !decide (u ∈ st.path) && !st.isMatched u

/-- Partner of vertex `u` in matching list `pairs` (`none` if `u` is not matched). -/
def findPartner {n : ℕ} : List (Fin n × Fin n) → Fin n → Option (Fin n)
  | [], _ => none
  | (a, b) :: rest, u => if a = u then some b else if b = u then some a else findPartner rest u

/-- Remove all matching pairs containing vertex `u`. -/
def erasePairOf {n : ℕ} (pairs : List (Fin n × Fin n)) (u : Fin n) :
    List (Fin n × Fin n) :=
  pairs.filter fun p ↦ decide (p.1 ≠ u ∧ p.2 ≠ u)

/-- Splice vertex list `ins` between adjacent `u` and `y` in `L`. -/
def splicePair {n : ℕ} : List (Fin n) → Fin n → Fin n → List (Fin n) → List (Fin n)
  | [], _, _, _ => []
  | [x], _, _, _ => [x]
  | a :: b :: rest, u, y, ins =>
    if a = u ∧ b = y then a :: ins ++ b :: rest
    else if a = y ∧ b = u then a :: ins.reverse ++ b :: rest
    else a :: splicePair (b :: rest) u y ins

/-- Red neighbor of green vertex `u` along `st.path`. -/
def HamState.redNeighbor {n : ℕ} (st : HamState n) (u : Fin n) : Option (Fin n) :=
  (List.range st.path.length).findSome? fun i ↦
    if h : i < st.path.length then
      if st.path[i] = u then
        if _ : 0 < i ∧ st.isRedAt (i - 1) then some (st.path[i - 1]'(by omega))
        else if _ : i + 1 < st.path.length ∧ st.isRedAt (i + 1) then some st.path[i + 1]
        else none
      else none
    else none

/-- Active target vertex for a Case (c) step from green vertex `u`. -/
def HamState.caseCTarget {n : ℕ} (st : HamState n) (u : Fin n) : Option (Fin n) :=
  match st.redNeighbor u with
  | none => none
  | some y =>
    match st.redEdge y with
    | none => none
    | some (z, _) => if st.isUnsat z then some z else findPartner st.pairs z

/-- Whether `(u, v)` is a legal realized edge from `st`. -/
def HamState.isLegalEdge {n : ℕ} (st : HamState n) (u v : Fin n) : Bool :=
  if st.isUnsat u then st.isUnsat v
  else if st.isMatched u then
    match st.path with | [] => false | h :: _ => decide (v = h)
  else if st.isGreen u then st.caseCTarget u == some v
  else if st.isPermissible u && decide (st.path.length < n) then !decide (v ∈ st.path)
  else decide (v = u)

/-- Deterministic one-step state update at round `t` upon observing edge `(u, v)`. -/
def stepHamState {n : ℕ} (t : ℕ) (st : HamState n) (u v : Fin n) : HamState n :=
  if st.isUnsat u then
    if u = v then st else { st with pairs := (u, v) :: st.pairs }
  else if st.isMatched u then
    match findPartner st.pairs u with
    | none => st
    | some w =>
      { path := w :: u :: st.path, pairs := erasePairOf st.pairs u
        redEdge := fun x ↦ match st.redEdge x with
          | none => none | some (z, s) => if z = u ∨ z = w then none else some (z, s) }
  else if st.isGreen u then
    match st.redNeighbor u with
    | none => st
    | some y => match st.redEdge y with
      | none => st
      | some (z, _) =>
        if st.isUnsat z then
          { path := splicePair st.path u y [z], pairs := st.pairs
            redEdge := fun x ↦ if x = y then none else match st.redEdge x with
              | none => none | some (z', s) => if z' = z then none else some (z', s) }
        else match findPartner st.pairs z with
          | none => st
          | some q =>
            { path := splicePair st.path u y [q, z], pairs := erasePairOf st.pairs z
              redEdge := fun x ↦ if x = y then none else match st.redEdge x with
                | none => none | some (z', s) => if z' = z ∨ z' = q then none else some (z', s) }
  else if st.isPermissible u && decide (st.path.length < n) then
    { st with redEdge := fun x ↦ if x = u then some (v, t) else st.redEdge x }
  else st

/-- State after `t` rounds of `hist : Fin t → Fin n × Fin n` together with validity flag. -/
def hamStateValidAux {n : ℕ} [NeZero n] :
    ∀ t : ℕ, (Fin t → Fin n × Fin n) → HamState n × Bool
  | 0, _ => (hamInitState n, true)
  | t + 1, hist =>
    let prev := hamStateValidAux t (fun s : Fin t ↦ hist s.castSucc)
    let uv := hist (Fin.last t)
    (stepHamState t prev.1 uv.1 uv.2, prev.2 && prev.1.isLegalEdge uv.1 uv.2)

/-- State `HamState n` induced by `t`-round edge history `hist`. -/
def hamStateOfHist {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) : HamState n :=
  (hamStateValidAux t hist).1

/-- Whether every step of `hist : Fin t → Fin n × Fin n` is legal under `hamAdaptiveStrategy`. -/
def hamValidHist {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) : Prop :=
  (hamStateValidAux t hist).2 = true

instance instDecidableHamValidHist {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) :
    Decidable (hamValidHist hist) :=
  inferInstanceAs (Decidable ((hamStateValidAux t hist).2 = true))

/-- Path order `X(t)` along `t`-round history `hist`. -/
noncomputable def hamX {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) : ℝ :=
  ((hamStateOfHist hist).path.length : ℝ)

/-- Number of matched outside vertices `Y(t)` along `t`-round history `hist`. -/
noncomputable def hamY {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) : ℝ :=
  ((2 * (hamStateOfHist hist).pairs.length : ℕ) : ℝ)

/-- Number of active red vertices `R(t)` along `t`-round history `hist`. -/
noncomputable def hamR {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) : ℝ :=
  ((hamStateOfHist hist).numRed : ℝ)

theorem hamInitState_def (n : ℕ) [NeZero n] :
    hamInitState n = { path := [0], pairs := [], redEdge := fun _ ↦ none } := (rfl)
theorem hamX_def {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) :
    hamX hist = ((hamStateOfHist hist).path.length : ℝ) := (rfl)
theorem hamY_def {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) :
    hamY hist = ((2 * (hamStateOfHist hist).pairs.length : ℕ) : ℝ) := (rfl)
theorem hamR_def {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) :
    hamR hist = ((hamStateOfHist hist).numRed : ℝ) := (rfl)
theorem HamState.isRedAt_def {n : ℕ} (st : HamState n) (i : ℕ) :
    st.isRedAt i = if h : i < st.path.length then st.isRed st.path[i] else false := (rfl)
theorem HamState.isGreenAt_def {n : ℕ} (st : HamState n) (i : ℕ) :
    st.isGreenAt i =
      (i < st.path.length && !st.isRedAt i &&
        ((0 < i && st.isRedAt (i - 1)) || st.isRedAt (i + 1))) := (rfl)
theorem HamState.isDist2At_def {n : ℕ} (st : HamState n) (i : ℕ) :
    st.isDist2At i =
      (i < st.path.length && !st.isRedAt i && !st.isGreenAt i &&
        ((1 < i && st.isRedAt (i - 2)) || st.isRedAt (i + 2))) := (rfl)
theorem HamState.numRed_def {n : ℕ} (st : HamState n) :
    st.numRed = (st.path.filter st.isRed).length := (rfl)
theorem HamState.isGreen_def {n : ℕ} (st : HamState n) (u : Fin n) :
    st.isGreen u =
      (List.range st.path.length).any fun i ↦ st.isGreenAt i && decide (st.path[i]? = some u) :=
  (rfl)
theorem HamState.isDist2_def {n : ℕ} (st : HamState n) (u : Fin n) :
    st.isDist2 u =
      (List.range st.path.length).any fun i ↦ st.isDist2At i && decide (st.path[i]? = some u) :=
  (rfl)
theorem HamState.nonRGList_def {n : ℕ} (st : HamState n) :
    st.nonRGList = st.path.filter fun u ↦ !st.isRed u && !st.isGreen u := (rfl)
theorem HamState.uselessList_def {n : ℕ} (st : HamState n) :
    st.uselessList =
      let d2 := st.path.filter st.isDist2
      let pad := (st.nonRGList.filter fun u ↦ !st.isDist2 u).take
        (min (2 * st.numRed) st.nonRGList.length - d2.length)
      d2 ++ pad := (rfl)
theorem HamState.isUseless_def {n : ℕ} (st : HamState n) (u : Fin n) :
    st.isUseless u = decide (u ∈ st.uselessList) := (rfl)
theorem HamState.isPermissible_def {n : ℕ} (st : HamState n) (u : Fin n) :
    st.isPermissible u =
      (decide (u ∈ st.path) && !st.isRed u && !st.isGreen u && !st.isUseless u) := (rfl)
theorem HamState.isMatched_def {n : ℕ} (st : HamState n) (u : Fin n) :
    st.isMatched u = decide (u ∈ st.matchedList) := (rfl)
theorem HamState.isUnsat_def {n : ℕ} (st : HamState n) (u : Fin n) :
    st.isUnsat u = (!decide (u ∈ st.path) && !st.isMatched u) := (rfl)
theorem HamState.redNeighbor_def {n : ℕ} (st : HamState n) (u : Fin n) :
    st.redNeighbor u =
      (List.range st.path.length).findSome? fun i ↦
        if h : i < st.path.length then
          if st.path[i] = u then
            if _ : 0 < i ∧ st.isRedAt (i - 1) then some (st.path[i - 1]'(by omega))
            else if _ : i + 1 < st.path.length ∧ st.isRedAt (i + 1) then some st.path[i + 1]
            else none
          else none
        else none := (rfl)
theorem HamState.caseCTarget_def {n : ℕ} (st : HamState n) (u : Fin n) :
    st.caseCTarget u =
      match st.redNeighbor u with
      | none => none
      | some y =>
        match st.redEdge y with
        | none => none
        | some (z, _) => if st.isUnsat z then some z else findPartner st.pairs z := (rfl)
theorem HamState.isLegalEdge_def {n : ℕ} (st : HamState n) (u v : Fin n) :
    st.isLegalEdge u v =
      if st.isUnsat u then st.isUnsat v
      else if st.isMatched u then
        match st.path with | [] => false | h :: _ => decide (v = h)
      else if st.isGreen u then st.caseCTarget u == some v
      else if st.isPermissible u && decide (st.path.length < n) then !decide (v ∈ st.path)
      else decide (v = u) := (rfl)
theorem stepHamState_def {n : ℕ} (t : ℕ) (st : HamState n) (u v : Fin n) :
    stepHamState t st u v =
      if st.isUnsat u then
        if u = v then st else { st with pairs := (u, v) :: st.pairs }
      else if st.isMatched u then
        match findPartner st.pairs u with
        | none => st
        | some w =>
          { path := w :: u :: st.path, pairs := erasePairOf st.pairs u
            redEdge := fun x ↦ match st.redEdge x with
              | none => none | some (z, s) => if z = u ∨ z = w then none else some (z, s) }
      else if st.isGreen u then
        match st.redNeighbor u with
        | none => st
        | some y => match st.redEdge y with
          | none => st
          | some (z, _) =>
            if st.isUnsat z then
              { path := splicePair st.path u y [z], pairs := st.pairs
                redEdge := fun x ↦ if x = y then none else match st.redEdge x with
                  | none => none | some (z', s) => if z' = z then none else some (z', s) }
            else match findPartner st.pairs z with
              | none => st
              | some q =>
                { path := splicePair st.path u y [q, z], pairs := erasePairOf st.pairs z
                  redEdge := fun x ↦ if x = y then none else match st.redEdge x with
                    | none => none
                    | some (z', s) => if z' = z ∨ z' = q then none else some (z', s) }
      else if st.isPermissible u && decide (st.path.length < n) then
        { st with redEdge := fun x ↦ if x = u then some (v, t) else st.redEdge x }
      else st := (rfl)
theorem hamStateValidAux_zero {n : ℕ} [NeZero n] (h : Fin 0 → Fin n × Fin n) :
    hamStateValidAux 0 h = (hamInitState n, true) := (rfl)
theorem hamStateValidAux_succ {n t : ℕ} [NeZero n] (h : Fin (t + 1) → Fin n × Fin n) :
    hamStateValidAux (t + 1) h =
      let prev := hamStateValidAux t (fun s : Fin t ↦ h s.castSucc)
      let uv := h (Fin.last t)
      (stepHamState t prev.1 uv.1 uv.2, prev.2 && prev.1.isLegalEdge uv.1 uv.2) := (rfl)
theorem hamStateOfHist_def {n t : ℕ} [NeZero n] (h : Fin t → Fin n × Fin n) :
    hamStateOfHist h = (hamStateValidAux t h).1 := (rfl)
theorem hamValidHist_def {n t : ℕ} [NeZero n] (h : Fin t → Fin n × Fin n) :
    hamValidHist h ↔ (hamStateValidAux t h).2 = true := (Iff.rfl)
theorem hamStateOfHist_zero (n : ℕ) [NeZero n] (h : Fin 0 → Fin n × Fin n) :
    hamStateOfHist h = hamInitState n := (rfl)
theorem hamStateOfHist_succ {n t : ℕ} [NeZero n] (h : Fin (t + 1) → Fin n × Fin n) :
    hamStateOfHist h =
      stepHamState t (hamStateOfHist (h ∘ Fin.castSucc)) (h (Fin.last t)).1 (h (Fin.last t)).2 :=
  (rfl)
theorem hamStateOfHist_snoc {n t : ℕ} [NeZero n] (h : Fin t → Fin n × Fin n) (uv : Fin n × Fin n) :
    hamStateOfHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) =
      stepHamState t (hamStateOfHist h) uv.1 uv.2 := by
  simp only [hamStateOfHist_succ, Fin.snoc_last]
  rw [show (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) ∘ Fin.castSucc = h from
    funext fun s ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv h s]
@[simp] theorem hamValidHist_zero (n : ℕ) [NeZero n] (h : Fin 0 → Fin n × Fin n) :
    hamValidHist h := (rfl)
theorem hamValidHist_snoc {n t : ℕ} [NeZero n] (h : Fin t → Fin n × Fin n) (uv : Fin n × Fin n) :
    hamValidHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) ↔
      hamValidHist h ∧ (hamStateOfHist h).isLegalEdge uv.1 uv.2 = true := by
  simp only [hamValidHist, hamStateValidAux, hamStateOfHist, Fin.snoc_last, Bool.and_eq_true]
  rw [show (fun s : Fin t ↦ (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) s.castSucc) = h from
    funext fun s ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv h s]
theorem hamValidHist_castSucc {n t : ℕ} [NeZero n] {h : Fin (t + 1) → Fin n × Fin n}
    (hv : hamValidHist h) : hamValidHist (h ∘ Fin.castSucc) :=
  (Bool.and_eq_true _ _ |>.mp hv).1
theorem hamValidHist_castLE {n t₁ t₂ : ℕ} [NeZero n] (hle : t₁ ≤ t₂)
    {h : Fin t₂ → Fin n × Fin n} (hv : hamValidHist h) : hamValidHist (h ∘ Fin.castLE hle) := by
  induction t₂, hle using Nat.le_induction with
  | base => simpa using hv
  | succ _ _ ih => exact ih (hamValidHist_castSucc hv)
@[simp] theorem hamX_zero (n : ℕ) [NeZero n] (h : Fin 0 → Fin n × Fin n) : hamX h = 1 := by
  simp [hamX_def, hamStateOfHist_zero]
@[simp] theorem hamY_zero (n : ℕ) [NeZero n] (h : Fin 0 → Fin n × Fin n) : hamY h = 0 := by
  simp [hamY_def, hamStateOfHist_zero]
@[simp] theorem hamR_zero (n : ℕ) [NeZero n] (h : Fin 0 → Fin n × Fin n) : hamR h = 0 := by
  simp [hamR_def, hamStateOfHist_zero, HamState.numRed, HamState.isRed]

end StateDefs

/-! ### Section 2: Adaptive Strategy and Combinatorial List/Color APIs -/

section StrategyAndCombinatorics

/-- Uniform PMF over a nonempty finite set `S : Finset α`. -/
noncomputable def uniformFinsetPMF {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) : PMF α :=
  PMF.ofFintype (fun a ↦ if a ∈ S then ((S.card : ℝ≥0∞)⁻¹) else 0) (by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)])

@[simp, grind =] theorem uniformFinsetPMF_apply {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (a : α) :
    uniformFinsetPMF S hS a = if a ∈ S then ((S.card : ℝ≥0∞)⁻¹) else 0 := (rfl)

/-- Probability mass evaluation of `uniformFinsetPMF` on `Finset`. -/
theorem uniformFinsetPMF_apply_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (a : α) :
    (uniformFinsetPMF S hS a).toReal = if a ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [uniformFinsetPMF_apply]; split_ifs <;> simp

/-- One-step five-case choice distribution from state `st` and square tuple `sq`. -/
noncomputable def hamStepPMF {n k : ℕ} [NeZero k] (st : HamState n)
    (sq : Fin k → Fin n) : PMF (Fin k × Fin n) :=
  match (List.finRange k).find? (fun i ↦ st.isUnsat (sq i)) with
  | some i₀ =>
    let U := Finset.univ.filter fun v : Fin n ↦ st.isUnsat v
    if hU : U.Nonempty then (uniformFinsetPMF U hU).map (fun v ↦ (i₀, v))
    else PMF.pure (i₀, sq i₀)
  | none =>
    match (List.finRange k).find? (fun i ↦ st.isMatched (sq i)) with
    | some i₀ =>
      match st.path with | [] => PMF.pure (i₀, sq i₀) | hd :: _ => PMF.pure (i₀, hd)
    | none =>
      match (List.finRange k).find? (fun i ↦ st.isGreen (sq i)) with
      | some i₀ =>
        match st.caseCTarget (sq i₀) with
        | some target => PMF.pure (i₀, target) | none => PMF.pure (i₀, sq i₀)
      | none =>
        match (List.finRange k).find?
            (fun i ↦ st.isPermissible (sq i) && decide (st.path.length < n)) with
        | some i₀ =>
          let Out := Finset.univ.filter fun v : Fin n ↦ !(v ∈ st.path)
          if hOut : Out.Nonempty then (uniformFinsetPMF Out hOut).map (fun v ↦ (i₀, v))
          else PMF.pure (i₀, sq i₀)
        | none => PMF.pure (⟨0, NeZero.pos k⟩, sq ⟨0, NeZero.pos k⟩)

theorem hamStepPMF_def {n k : ℕ} [NeZero k] (st : HamState n)
    (sq : Fin k → Fin n) :
    hamStepPMF st sq =
      match (List.finRange k).find? (fun i ↦ st.isUnsat (sq i)) with
      | some i₀ =>
        let U := Finset.univ.filter fun v : Fin n ↦ st.isUnsat v
        if hU : U.Nonempty then (uniformFinsetPMF U hU).map (fun v ↦ (i₀, v))
        else PMF.pure (i₀, sq i₀)
      | none =>
        match (List.finRange k).find? (fun i ↦ st.isMatched (sq i)) with
        | some i₀ =>
          match st.path with | [] => PMF.pure (i₀, sq i₀) | hd :: _ => PMF.pure (i₀, hd)
        | none =>
          match (List.finRange k).find? (fun i ↦ st.isGreen (sq i)) with
          | some i₀ =>
            match st.caseCTarget (sq i₀) with
            | some target => PMF.pure (i₀, target) | none => PMF.pure (i₀, sq i₀)
          | none =>
            match (List.finRange k).find?
                (fun i ↦ st.isPermissible (sq i) && decide (st.path.length < n)) with
            | some i₀ =>
              let Out := Finset.univ.filter fun v : Fin n ↦ !(v ∈ st.path)
              if hOut : Out.Nonempty then (uniformFinsetPMF Out hOut).map (fun v ↦ (i₀, v))
              else PMF.pure (i₀, sq i₀)
            | none => PMF.pure (⟨0, NeZero.pos k⟩, sq ⟨0, NeZero.pos k⟩) := (rfl)

/-- Five-case choice distribution for the Section 5.1 adaptive Hamiltonian strategy. -/
noncomputable def hamChoicePMF (n k : ℕ) [NeZero n] [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) : PMF (Fin k × Fin n) :=
  if hamValidHist hist then hamStepPMF (hamStateOfHist hist) sq
  else PMF.pure (⟨0, NeZero.pos k⟩, 0)

theorem hamChoicePMF_def (n k : ℕ) [NeZero n] [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) :
    hamChoicePMF n k t hist sq =
      if hamValidHist hist then hamStepPMF (hamStateOfHist hist) sq
      else PMF.pure (⟨0, NeZero.pos k⟩, 0) := (rfl)

/-- Section 5.1 five-case adaptive Hamiltonian cycle strategy on `Fin n` with `k` choices. -/
noncomputable def hamAdaptiveStrategy (n k : ℕ) [NeZero n] [NeZero k] :
    SemiRandomStrategy n k where
  choose := hamChoicePMF n k

@[simp] theorem hamAdaptiveStrategy_choose (n k : ℕ) [NeZero n] [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) :
    (hamAdaptiveStrategy n k).choose t hist sq = hamChoicePMF n k t hist sq := (rfl)

private lemma mem_matchedList_iff {n : ℕ} {pairs : List (Fin n × Fin n)} {u : Fin n} :
    u ∈ (pairs.map Prod.fst ++ pairs.map Prod.snd) ↔ ∃ p ∈ pairs, p.1 = u ∨ p.2 = u := by
  simp only [List.mem_append, List.mem_map]
  exact ⟨by rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> exact ⟨p, hp, by tauto⟩,
    by rintro ⟨p, hp, rfl | rfl⟩; exacts [Or.inl ⟨p, hp, rfl⟩, Or.inr ⟨p, hp, rfl⟩]⟩

private lemma length_matchedList {n : ℕ} (pairs : List (Fin n × Fin n)) :
    (pairs.map Prod.fst ++ pairs.map Prod.snd).length = 2 * pairs.length := by simp; ring

/-- Length of `st.matchedList` equals `2 * st.pairs.length`. -/
theorem HamState.matchedList_length {n : ℕ} (st : HamState n) :
    st.matchedList.length = 2 * st.pairs.length := length_matchedList st.pairs

private lemma nodup_matchedList_cons {n : ℕ} {a b : Fin n} {rest : List (Fin n × Fin n)}
    (hnd : (((a, b) :: rest).map Prod.fst ++ ((a, b) :: rest).map Prod.snd).Nodup) :
    a ≠ b ∧ a ∉ rest.map Prod.fst ++ rest.map Prod.snd ∧
      b ∉ rest.map Prod.fst ++ rest.map Prod.snd ∧
      (rest.map Prod.fst ++ rest.map Prod.snd).Nodup := by
  rw [List.map_cons, List.map_cons, List.cons_append, List.nodup_cons, List.nodup_append] at hnd
  rcases hnd with ⟨ha, h1, h2, hdisj⟩; rw [List.nodup_cons] at h2
  simp only [List.mem_append, List.mem_cons, not_or] at ha
  exact ⟨ha.2.1, fun h ↦ (List.mem_append.mp h).elim ha.1 ha.2.2,
    fun h ↦ (List.mem_append.mp h).elim (fun hb ↦ hdisj b hb b List.mem_cons_self rfl) h2.1,
    List.nodup_append.mpr ⟨h1, h2.2, fun x hx y hy hxy ↦
      hdisj x hx y (List.mem_cons_of_mem b hy) hxy⟩⟩

private lemma mem_pair_unique_of_nodup {n : ℕ} {pairs : List (Fin n × Fin n)}
    (hnd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup) {p q : Fin n × Fin n}
    (hp : p ∈ pairs) (hq : q ∈ pairs) {w : Fin n}
    (hw1 : p.1 = w ∨ p.2 = w) (hw2 : q.1 = w ∨ q.2 = w) : p = q := by
  induction pairs with
  | nil => simp at hp
  | cons a rest ih =>
    obtain ⟨_, ha, hb, hnd_r⟩ := nodup_matchedList_cons hnd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (mem_matchedList_iff.mpr ⟨q, hq', hw2⟩) (hw1.elim (· ▸ ha) (· ▸ hb))
    · exact absurd (mem_matchedList_iff.mpr ⟨p, hp', hw1⟩) (hw2.elim (· ▸ ha) (· ▸ hb))
    · exact ih hnd_r hp' hq'

/-- Lookup specification for `findPartner` on duplicate-free matching lists. -/
theorem findPartner_some_of_mem {n : ℕ} :
    ∀ {pairs : List (Fin n × Fin n)} {u : Fin n},
      (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup →
      u ∈ pairs.map Prod.fst ++ pairs.map Prod.snd →
      ∃ w : Fin n, findPartner pairs u = some w ∧ w ≠ u ∧
        ((u, w) ∈ pairs ∨ (w, u) ∈ pairs) ∧ w ∈ pairs.map Prod.fst ++ pairs.map Prod.snd
  | [], _, _, hu => by simp at hu
  | (a, b) :: rest, u, hnd, hu => by
    obtain ⟨hab, _, _, hnd_r⟩ := nodup_matchedList_cons hnd
    by_cases hau : a = u
    · exact ⟨b, by simp [findPartner, hau], hau ▸ hab.symm, Or.inl (by simp [hau]), by simp⟩
    · by_cases hbu : b = u
      · exact ⟨a, by simp [findPartner, hau, hbu], hbu ▸ hab, Or.inr (by simp [hbu]), by simp⟩
      · have hu' : u ∈ rest.map Prod.fst ++ rest.map Prod.snd := by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hu
          rcases hu with rfl | h | rfl | h
          exacts [(hau rfl).elim, List.mem_append_left _ h,
            (hbu rfl).elim, List.mem_append_right _ h]
        obtain ⟨w, hfp, hwu, hmem, hw_m⟩ := findPartner_some_of_mem hnd_r hu'
        refine ⟨w, by simp [findPartner, hau, hbu, hfp], hwu,
          hmem.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _), ?_⟩
        simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hw_m ⊢
        rcases hw_m with hw | hw; exacts [Or.inr (Or.inl hw), Or.inr (Or.inr (Or.inr hw))]

/-- Specification of `erasePairOf` on duplicate-free matching lists. -/
theorem erasePairOf_spec {n : ℕ} {pairs : List (Fin n × Fin n)} {u w : Fin n}
    (hnd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup)
    (hmem : (u, w) ∈ pairs ∨ (w, u) ∈ pairs) :
    ((erasePairOf pairs u).map Prod.fst ++ (erasePairOf pairs u).map Prod.snd).Nodup ∧
      (erasePairOf pairs u).length + 1 = pairs.length ∧
      (∀ x : Fin n, x ∈ (erasePairOf pairs u).map Prod.fst ++
          (erasePairOf pairs u).map Prod.snd ↔
        x ∈ pairs.map Prod.fst ++ pairs.map Prod.snd ∧ x ≠ u ∧ x ≠ w) ∧
      (∀ p ∈ erasePairOf pairs u, p ∈ pairs) := by
  have hnd' : ((erasePairOf pairs u).map Prod.fst ++
      (erasePairOf pairs u).map Prod.snd).Nodup :=
    ((List.filter_sublist.map Prod.fst).append (List.filter_sublist.map Prod.snd)).nodup hnd
  have hq_pair : ∀ {q : Fin n × Fin n} {v : Fin n}, q ∈ pairs → (v = u ∨ v = w) →
      (q.1 = v ∨ q.2 = v) → q = (u, w) ∨ q = (w, u) := fun {q v} hq hv hqv ↦ by
    rcases hv with rfl | rfl <;> rcases hmem with hm | hm
    exacts [Or.inl (mem_pair_unique_of_nodup hnd hq hm hqv (Or.inl rfl)),
      Or.inr (mem_pair_unique_of_nodup hnd hq hm hqv (Or.inr rfl)),
      Or.inl (mem_pair_unique_of_nodup hnd hq hm hqv (Or.inr rfl)),
      Or.inr (mem_pair_unique_of_nodup hnd hq hm hqv (Or.inl rfl))]
  have hmem_x : ∀ x : Fin n, x ∈ (erasePairOf pairs u).map Prod.fst ++
      (erasePairOf pairs u).map Prod.snd ↔
      x ∈ pairs.map Prod.fst ++ pairs.map Prod.snd ∧ x ≠ u ∧ x ≠ w := fun x ↦ by
    simp only [mem_matchedList_iff, erasePairOf, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun ⟨q, ⟨hq, h1, h2⟩, hqx⟩ ↦ ⟨⟨q, hq, hqx⟩, hqx.elim (· ▸ h1) (· ▸ h2), fun hxw ↦
      by rcases hq_pair hq (Or.inr hxw) hqx with rfl | rfl <;> simp_all⟩,
      fun ⟨⟨q, hq, hqx⟩, hxu, hxw⟩ ↦ ⟨q, ⟨hq, fun h ↦ ?_, fun h ↦ ?_⟩, hqx⟩⟩
    · rcases hq_pair hq (Or.inl rfl) (Or.inl h) with rfl | rfl <;>
        exact hqx.elim (fun _ ↦ by simp_all) (fun _ ↦ by simp_all)
    · rcases hq_pair hq (Or.inl rfl) (Or.inr h) with rfl | rfl <;>
        exact hqx.elim (fun _ ↦ by simp_all) (fun _ ↦ by simp_all)
  have hlen : ∀ (ps : List (Fin n × Fin n)),
      (ps.map Prod.fst ++ ps.map Prod.snd).Nodup → ((u, w) ∈ ps ∨ (w, u) ∈ ps) →
      (erasePairOf ps u).length + 1 = ps.length := fun ps ↦ by
    induction ps with
    | nil => rintro _ (h | h) <;> simp at h
    | cons p rest ih =>
      rcases p with ⟨a, b⟩; intro hnd_p hp
      obtain ⟨_, ha, hb, hnd_r⟩ := nodup_matchedList_cons hnd_p
      have hsplit : ((a = u ∧ b = w) ∨ (a = w ∧ b = u)) ∨ ((u, w) ∈ rest ∨ (w, u) ∈ rest) := by
        rcases hp with h | h <;> rcases List.mem_cons.mp h with heq | hr
        exacts [Or.inl (Or.inl ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩),
          Or.inr (Or.inl hr),
          Or.inl (Or.inr ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩),
          Or.inr (Or.inr hr)]
      rcases hsplit with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hr
      · have hflt : erasePairOf rest a = rest := List.filter_eq_self.mpr fun q hq ↦ by
          simp only [decide_eq_true_eq]
          exact ⟨fun h ↦ ha (mem_matchedList_iff.mpr ⟨q, hq, Or.inl h⟩),
            fun h ↦ ha (mem_matchedList_iff.mpr ⟨q, hq, Or.inr h⟩)⟩
        rw [erasePairOf, List.filter_cons]; split_ifs with hc
        · simp at hc
        · rw [← erasePairOf, hflt]; simp
      · have hflt : erasePairOf rest b = rest := List.filter_eq_self.mpr fun q hq ↦ by
          simp only [decide_eq_true_eq]
          exact ⟨fun h ↦ hb (mem_matchedList_iff.mpr ⟨q, hq, Or.inl h⟩),
            fun h ↦ hb (mem_matchedList_iff.mpr ⟨q, hq, Or.inr h⟩)⟩
        rw [erasePairOf, List.filter_cons]; split_ifs with hc
        · simp at hc
        · rw [← erasePairOf, hflt]; simp
      · have hu_in : u ∈ rest.map Prod.fst ++ rest.map Prod.snd :=
          mem_matchedList_iff.mpr (hr.elim (fun h ↦ ⟨(u, w), h, Or.inl rfl⟩)
            (fun h ↦ ⟨(w, u), h, Or.inr rfl⟩))
        have hau : a ≠ u := fun h ↦ ha (h ▸ hu_in)
        have hbu : b ≠ u := fun h ↦ hb (h ▸ hu_in)
        have ih' := ih hnd_r hr; simp [erasePairOf, hau, hbu] at ih' ⊢; omega
  exact ⟨hnd', hlen pairs hnd hmem, hmem_x, fun p hp ↦ (List.mem_filter.mp hp).1⟩

private lemma splicePair_base_spec {n : ℕ} {R : Fin n → Fin n → Prop}
    {a b : Fin n} {mid tail : List (Fin n)} (hndL : (a :: b :: tail).Nodup)
    (hndM : mid.Nodup) (hm_ne : mid ≠ []) (hdisj : ∀ w ∈ mid, w ∉ a :: b :: tail)
    (hchM : mid.IsChain R) (h1 : R a (mid.head hm_ne)) (h2 : R (mid.getLast hm_ne) b)
    (hch_bt : (b :: tail).IsChain R) :
    (a :: mid ++ b :: tail).Nodup ∧
      (a :: mid ++ b :: tail).length = (a :: b :: tail).length + mid.length ∧
      (∀ w : Fin n, w ∈ a :: mid ++ b :: tail ↔ w ∈ a :: b :: tail ∨ w ∈ mid) ∧
      (a :: mid ++ b :: tail).IsChain R ∧ (a :: mid ++ b :: tail) ≠ [] ∧
      ∃ φ : ℕ → ℕ, (∀ i : ℕ, (hi : i < (a :: b :: tail).length) →
          ∃ hφ : φ i < (a :: mid ++ b :: tail).length,
            (a :: mid ++ b :: tail)[φ i]'hφ = (a :: b :: tail)[i]'hi) ∧
        (∀ i j : ℕ, i ≤ j → j < (a :: b :: tail).length → φ i + (j - i) ≤ φ j) := by
  have hnd_res : (a :: mid ++ b :: tail).Nodup := by
    rw [List.cons_append, List.nodup_cons, List.nodup_append]
    exact ⟨fun h ↦ (List.mem_append.mp h).elim (fun hm ↦ hdisj a hm List.mem_cons_self)
        (List.nodup_cons.mp hndL).1, hndM, (List.nodup_cons.mp hndL).2,
      fun w hw₁ _ hw₂ hwz ↦ hdisj w hw₁ (hwz ▸ List.mem_cons_of_mem a hw₂)⟩
  have hch_res : (a :: mid ++ b :: tail).IsChain R := by
    cases mid with
    | nil => exact (hm_ne rfl).elim
    | cons _ _ =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      refine ⟨h1, List.IsChain.append hchM hch_bt fun c hc d hd ↦ ?_⟩
      exact (Option.some.inj (hc.symm.trans (List.getLast?_eq_some_getLast hm_ne))) ▸
        (Option.some.inj (by simpa using hd)).symm ▸ h2
  let φ : ℕ → ℕ := fun i ↦ if i = 0 then 0 else mid.length + i
  refine ⟨hnd_res, by simp; omega, fun _ ↦ by simp [or_comm, or_left_comm], hch_res, by simp, φ,
    fun i hi ↦ ?_, fun _ _ _ _ ↦ by dsimp only [φ]; split_ifs <;> omega⟩
  cases i with
  | zero => exact ⟨by simp [φ], by simp [φ]⟩
  | succ k =>
    refine ⟨by simp [φ] at hi ⊢; omega, ?_⟩
    simp only [φ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      List.cons_append]
    have hlen : (mid.length + k) + 1 < (a :: (mid ++ b :: tail)).length := by
      simp at hi ⊢; omega
    change (a :: (mid ++ b :: tail))[(mid.length + k) + 1]'hlen = (a :: b :: tail)[k + 1]
    rw [List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_append_right (by omega)]
    simp

/-- Structural path and red-separation invariant under `splicePair`. -/
theorem splicePair_spec {n : ℕ} {L ins : List (Fin n)} {u y : Fin n}
    (hndL : L.Nodup) (hndI : ins.Nodup) (hins_ne : ins ≠ []) (hdisj : ∀ w ∈ ins, w ∉ L)
    (hadj : ∃ i : ℕ, ∃ hi : i + 1 < L.length,
      (L[i] = u ∧ L[i + 1] = y) ∨ (L[i] = y ∧ L[i + 1] = u))
    {R : Fin n → Fin n → Prop} (hR_symm : ∀ a b, R a b → R b a)
    (hchainL : L.IsChain R) (hchainI : ins.IsChain R)
    (hlink1 : R u (ins.head hins_ne)) (hlink2 : R (ins.getLast hins_ne) y) :
    (splicePair L u y ins).Nodup ∧ (splicePair L u y ins).length = L.length + ins.length ∧
      (∀ w : Fin n, w ∈ splicePair L u y ins ↔ w ∈ L ∨ w ∈ ins) ∧
      (splicePair L u y ins).IsChain R ∧ (splicePair L u y ins) ≠ [] ∧
      ∃ φ : ℕ → ℕ, (∀ i : ℕ, (hi : i < L.length) →
          ∃ hφ : φ i < (splicePair L u y ins).length, (splicePair L u y ins)[φ i]'hφ = L[i]'hi) ∧
        (∀ i j : ℕ, i ≤ j → j < L.length → φ i + (j - i) ≤ φ j) := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := hadj; simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => obtain ⟨i, hi, _⟩ := hadj; simp at hi
    | cons b tail =>
      have hnd_ab := (List.nodup_cons.mp hndL).1; have hch_ab := List.isChain_cons_cons.mp hchainL
      by_cases h1 : a = u ∧ b = y
      · rcases h1 with ⟨rfl, rfl⟩
        rw [show splicePair (a :: b :: tail) a b ins = a :: ins ++ b :: tail by simp [splicePair]]
        exact splicePair_base_spec hndL hndI hins_ne hdisj hchainI hlink1 hlink2 hch_ab.2
      · by_cases h2 : a = y ∧ b = u
        · rcases h2 with ⟨rfl, rfl⟩
          rw [show splicePair (a :: b :: tail) b a ins = a :: ins.reverse ++ b :: tail by
            simp [splicePair, h1]]
          simpa [List.length_reverse, List.mem_reverse] using splicePair_base_spec hndL
            (List.nodup_reverse.mpr hndI) (List.reverse_ne_nil_iff.mpr hins_ne)
            (fun w hw ↦ hdisj w (List.mem_reverse.mp hw))
            (List.isChain_reverse.mpr (hchainI.imp fun _ _ h ↦ hR_symm _ _ h))
            (by rw [List.head_reverse]; exact hR_symm _ _ hlink2)
            (by rw [List.getLast_reverse]; exact hR_symm _ _ hlink1) hch_ab.2
        · rw [show splicePair (a :: b :: tail) u y ins = a :: splicePair (b :: tail) u y ins by
            simp [splicePair, h1, h2]]
          have hadj' : ∃ i : ℕ, ∃ hi : i + 1 < (b :: tail).length,
              ((b :: tail)[i] = u ∧ (b :: tail)[i + 1] = y) ∨
              ((b :: tail)[i] = y ∧ (b :: tail)[i + 1] = u) := by
            obtain ⟨i, hi, hp⟩ := hadj; cases i with
            | zero => exact hp.elim (fun h ↦ (h1 h).elim) (fun h ↦ (h2 h).elim)
            | succ j => exact ⟨j, by simpa using hi, by simpa using hp⟩
          obtain ⟨hnd_r, hlen_r, hmem_r, hch_r, _, φ_r, hget_r, hsep_r⟩ :=
            ih (List.nodup_cons.mp hndL).2
              (fun w hw hm ↦ hdisj w hw (List.mem_cons_of_mem a hm)) hadj' hch_ab.2
          obtain ⟨xs, hxs⟩ : ∃ xs, splicePair (b :: tail) u y ins = b :: xs := by
            cases tail with | nil => exact ⟨[], rfl⟩ | cons c r' =>
              rw [splicePair]; split_ifs
              exacts [⟨ins ++ c :: r', rfl⟩, ⟨ins.reverse ++ c :: r', rfl⟩,
                ⟨splicePair (c :: r') u y ins, rfl⟩]
          let φ : ℕ → ℕ := fun i ↦ if i = 0 then 0 else φ_r (i - 1) + 1
          refine ⟨List.nodup_cons.mpr ⟨fun h ↦ ((hmem_r a).mp h).elim hnd_ab
              (fun ha ↦ hdisj a ha List.mem_cons_self), hnd_r⟩, by simp [hlen_r]; omega,
            fun _ ↦ by simp only [List.mem_cons, hmem_r, or_assoc],
            by rw [hxs, List.isChain_cons_cons]; exact ⟨hch_ab.1, hxs ▸ hch_r⟩, by simp, φ,
            fun i hi ↦ ?_, fun i j hij hj ↦ ?_⟩
          · cases i with
            | zero => exact ⟨by simp [φ], by simp [φ]⟩
            | succ k => obtain ⟨_, hgr⟩ := hget_r k (by simpa using hi)
                        exact ⟨by simp [φ]; omega, by simpa [φ] using hgr⟩
          · dsimp only [φ]; split_ifs with hi0 hj0
            · simp [hi0, hj0]
            · have := hsep_r 0 (j - 1) (Nat.zero_le _) (by simp at hj ⊢; omega); omega
            · omega
            · have := hsep_r (i - 1) (j - 1) (by omega) (by simp at hj ⊢; omega); omega

/-- Length update law for `splicePair`. -/
theorem splicePair_length {n : ℕ} {L ins : List (Fin n)} {u y : Fin n}
    (hadj : ∃ i : ℕ, ∃ hi : i + 1 < L.length,
      (L[i] = u ∧ L[i + 1] = y) ∨ (L[i] = y ∧ L[i + 1] = u)) :
    (splicePair L u y ins).length = L.length + ins.length := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := hadj; simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => obtain ⟨i, hi, _⟩ := hadj; simp at hi
    | cons b tail =>
      rw [splicePair]; split_ifs with h1 h2
      · simp; omega
      · simp; omega
      · obtain ⟨i, hi, hp⟩ := hadj
        cases i with
        | zero => exact hp.elim (fun h ↦ (h1 h).elim) (fun h ↦ (h2 h).elim)
        | succ j => simp [ih ⟨j, by simpa using hi, by simpa using hp⟩]; omega

end StrategyAndCombinatorics


end Papers.arxiv_2302_13330
