module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pelc, "Explorable families of
   graphs", arXiv:2303.10394, https://arxiv.org/abs/2303.10394. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10394.OracleModel

/-!
# Universal Exploration with a Yes/No Oracle (`arXiv:2303.10394`, Section 3 Part 1)

Formalization of the positive universality theorem from Section 3 of Andrzej Pelc,
*"Explorable families of graphs"* (`arXiv:2303.10394`, `main.tex:303-355`):

* **Yes/No query oracle (`YesNoQuery`, `yesNoOracle`, `main.tex:304-311`)**: an oracle answering
  any predicate `Φ : Set CanonGraph → Prop` truthfully for the input infinite family `F`.
* **Algorithm `Universal Exploration` (`universalExplorationMachine`, `universalExplorationAlg`,
  `main.tex:314-348`)**: implements `Find i-th graph`, `Find the depth witness of (v, i)`,
  `Find the range witness of (v, i)`, `Universal Find Success`, computing
  `M = max_{t ≤ m(v, i)} |G_t|`, and running `R(M)`.
* **Theorem 3.1 (`universalExplorationAlg_correct`, `main.tex:353-355`)**:
  `universalExplorationAlg` correctly explores every graph of every infinite explorable family
  `F` from every starting vertex when paired with `yesNoOracle F`.
-/

public section

namespace Papers.arxiv_2303_10394

open Cslib.Distributed.LocalGraph

/-- A yes/no query about an infinite family `F : Set CanonGraph` is any predicate
`Φ : Set CanonGraph → Prop` (`main.tex:306-307`). -/
@[expose] def YesNoQuery : Type := Set CanonGraph → Prop

/-- Truthful yes/no oracle answering every predicate `Φ` for the input family `F`
(`main.tex:306-307`). -/
noncomputable def yesNoOracle (F : Set CanonGraph) : YesNoQuery → Bool :=
  fun Φ => @decide (Φ F) (Classical.propDecidable (Φ F))

/-- `yesNoOracle F Φ = true` iff `Φ F`. -/
theorem yesNoOracle_eq_true (F : Set CanonGraph) (Φ : YesNoQuery) :
    yesNoOracle F Φ = true ↔ Φ F := by
  dsimp only [yesNoOracle]
  exact Iff.of_eq (@decide_eq_true_eq (Φ F) (Classical.propDecidable (Φ F)))

/-- `yesNoOracle F Φ = false` iff `¬ Φ F`. -/
theorem yesNoOracle_eq_false (F : Set CanonGraph) (Φ : YesNoQuery) :
    yesNoOracle F Φ = false ↔ ¬ Φ F := by
  dsimp only [yesNoOracle]
  exact @decide_eq_false_iff_not (Φ F) (Classical.propDecidable (Φ F))

/-- Query: "Is the `i`-th graph in the canonical enumeration of `F` equal to `allGraphsEnum j`?"
(`main.tex:316`). -/
def queryNthGraph (i j : ℕ) : YesNoQuery :=
  fun F => canonEnum F i = allGraphsEnum j

/-- Query: "Is the depth witness `k(v, i)` equal to `k`?" (`main.tex:320-321`). -/
def queryDepthWitness (i vIdx k : ℕ) : YesNoQuery :=
  fun F => ∃ hC : SatisfiesConditionC F, ∃ hv : vIdx < (canonEnum F i).1.size,
    depthWitness F hC i ⟨vIdx, hv⟩ = k

/-- Query: "Is the range witness `m(v, i)` equal to `m`?" (`main.tex:322-323`). -/
def queryRangeWitness (i vIdx m : ℕ) : YesNoQuery :=
  fun F => ∃ hC : SatisfiesConditionC F, ∃ hv : vIdx < (canonEnum F i).1.size,
    rangeWitness F hC i ⟨vIdx, hv⟩ = m

/-- Phase of Algorithm `Universal Exploration` (`main.tex:314-348`). -/
inductive UnivPhase where
  /-- Procedure `Find i-th graph`: testing `canonEnum F i = allGraphsEnum j`. -/
  | findGraph (i j : ℕ) : UnivPhase
  /-- Procedure `Find the depth witness of (vIdx, i)`: testing `depthWitness = k`. -/
  | findDepth (i : ℕ) (Gi : CanonGraph) (vIdx k : ℕ) : UnivPhase
  /-- Procedure `Check(vIdx, i)` using `ViewCheckState`. -/
  | checkView (i : ℕ) (Gi : CanonGraph) (vIdx : ℕ) (vc : ViewCheckState) : UnivPhase
  /-- Procedure `Find the range witness of (vIdx, i)`: testing `rangeWitness = m`. -/
  | findRange (i vIdx m : ℕ) : UnivPhase
  /-- Loop `for t = 0 to m do Find t-th graph` computing `M = max_{t ≤ m} |G_t|`. -/
  | collectMaxSize (m t j accM : ℕ) : UnivPhase
  /-- Executing Procedure `R(M)` via `boundedDFSMachine M`. -/
  | explore (M : ℕ) (dfs : BoundedDFSState) : UnivPhase

/-- Complete internal state of Algorithm `Universal Exploration`. -/
structure UnivState where
  /-- Degree of the starting vertex (invariant across all phases returning to the start node). -/
  startDeg : ℕ
  /-- Active execution phase. -/
  phase : UnivPhase

/-- Advance from a completed or in-progress `ViewCheckState` for `(i, Gi, vIdx)`. -/
def univAdvanceCheck (startDeg i : ℕ) (Gi : CanonGraph) (vIdx : ℕ)
    (vc : ViewCheckState) : UnivState :=
  if vc.isDone then
    if vc.matched then
      ⟨startDeg, .findRange i vIdx 0⟩
    else if vIdx + 1 < Gi.1.size then
      ⟨startDeg, .findDepth i Gi (vIdx + 1) 0⟩
    else
      ⟨startDeg, .findGraph (i + 1) 0⟩
  else
    ⟨startDeg, .checkView i Gi vIdx vc⟩

/-- Stateful oracle machine implementing Algorithm `Universal Exploration` (`main.tex:314-348`). -/
noncomputable def universalExplorationMachine : OracleMachine YesNoQuery Bool UnivState where
  init d := ⟨d, .findGraph 0 0⟩
  step d s :=
    match s.phase with
    | .findGraph i j => .ask (queryNthGraph i j)
    | .findDepth i _ vIdx k => .ask (queryDepthWitness i vIdx k)
    | .checkView _ _ _ vc =>
      match vc.step d with
      | none => .halt
      | some p => .move p
    | .findRange i vIdx m => .ask (queryRangeWitness i vIdx m)
    | .collectMaxSize _ t j _ => .ask (queryNthGraph t j)
    | .explore M dfs =>
      match (boundedDFSMachine M).step d dfs with
      | none => .halt
      | some p => .move p
  onMove s entryPort newDeg :=
    match s.phase with
    | .checkView i Gi vIdx vc =>
      univAdvanceCheck s.startDeg i Gi vIdx (vc.update entryPort newDeg)
    | .explore M dfs =>
      ⟨s.startDeg, .explore M ((boundedDFSMachine M).update dfs entryPort newDeg)⟩
    | _ => s
  onAnswer s ans :=
    match s.phase with
    | .findGraph i j =>
      if ans then ⟨s.startDeg, .findDepth i (allGraphsEnum j) 0 0⟩
      else ⟨s.startDeg, .findGraph i (j + 1)⟩
    | .findDepth i Gi vIdx k =>
      if ans then
        let vc := ViewCheckState.init Gi.1 vIdx k s.startDeg
        univAdvanceCheck s.startDeg i Gi vIdx vc
      else ⟨s.startDeg, .findDepth i Gi vIdx (k + 1)⟩
    | .findRange i vIdx m =>
      if ans then ⟨s.startDeg, .collectMaxSize m 0 0 0⟩
      else ⟨s.startDeg, .findRange i vIdx (m + 1)⟩
    | .collectMaxSize m t j accM =>
      if ans then
        let accM' := max accM (allGraphsEnum j).1.size
        if t < m then ⟨s.startDeg, .collectMaxSize m (t + 1) 0 accM'⟩
        else ⟨s.startDeg, .explore accM' ((boundedDFSMachine accM').init s.startDeg)⟩
      else ⟨s.startDeg, .collectMaxSize m t (j + 1) accM⟩
    | _ => s

/-- Algorithm `Universal Exploration` (`main.tex:333-345`). -/
@[expose] noncomputable def universalExplorationAlg : OracleAlg YesNoQuery Bool :=
  universalExplorationMachine.toAlg

private theorem univ_step_findGraph (d sd i j : ℕ) :
    universalExplorationMachine.step d ⟨sd, .findGraph i j⟩ = .ask (queryNthGraph i j) := rfl

private theorem univ_step_findDepth (d sd i : ℕ) (Gi : CanonGraph) (vIdx k : ℕ) :
    universalExplorationMachine.step d ⟨sd, .findDepth i Gi vIdx k⟩ =
      .ask (queryDepthWitness i vIdx k) := rfl

private theorem univ_step_checkView (d sd i : ℕ) (Gi : CanonGraph) (vIdx : ℕ)
    (vc : ViewCheckState) :
    universalExplorationMachine.step d ⟨sd, .checkView i Gi vIdx vc⟩ =
      match vc.step d with | none => .halt | some p => .move p := rfl

private theorem univ_step_findRange (d sd i vIdx m : ℕ) :
    universalExplorationMachine.step d ⟨sd, .findRange i vIdx m⟩ =
      .ask (queryRangeWitness i vIdx m) := rfl

private theorem univ_step_collectMaxSize (d sd m t j accM : ℕ) :
    universalExplorationMachine.step d ⟨sd, .collectMaxSize m t j accM⟩ =
      .ask (queryNthGraph t j) := rfl

private theorem univ_step_explore (d sd M : ℕ) (dfs : BoundedDFSState) :
    universalExplorationMachine.step d ⟨sd, .explore M dfs⟩ =
      match (boundedDFSMachine M).step d dfs with | none => .halt | some p => .move p := rfl

private theorem univ_onAnswer_findGraph (sd i j : ℕ) (ans : Bool) :
    universalExplorationMachine.onAnswer ⟨sd, .findGraph i j⟩ ans =
      if ans then ⟨sd, .findDepth i (allGraphsEnum j) 0 0⟩
      else ⟨sd, .findGraph i (j + 1)⟩ := rfl

private theorem univ_onAnswer_findDepth (sd i : ℕ) (Gi : CanonGraph) (vIdx k : ℕ) (ans : Bool) :
    universalExplorationMachine.onAnswer ⟨sd, .findDepth i Gi vIdx k⟩ ans =
      if ans then univAdvanceCheck sd i Gi vIdx (ViewCheckState.init Gi.1 vIdx k sd)
      else ⟨sd, .findDepth i Gi vIdx (k + 1)⟩ := rfl

private theorem univ_onAnswer_findRange (sd i vIdx m : ℕ) (ans : Bool) :
    universalExplorationMachine.onAnswer ⟨sd, .findRange i vIdx m⟩ ans =
      if ans then ⟨sd, .collectMaxSize m 0 0 0⟩
      else ⟨sd, .findRange i vIdx (m + 1)⟩ := rfl

private theorem univ_onAnswer_collectMaxSize (sd m t j accM : ℕ) (ans : Bool) :
    universalExplorationMachine.onAnswer ⟨sd, .collectMaxSize m t j accM⟩ ans =
      if ans then
        let accM' := max accM (allGraphsEnum j).1.size
        if t < m then ⟨sd, .collectMaxSize m (t + 1) 0 accM'⟩
        else ⟨sd, .explore accM' ((boundedDFSMachine accM').init sd)⟩
      else ⟨sd, .collectMaxSize m t (j + 1) accM⟩ := rfl

private theorem univ_onMove_checkView (sd i : ℕ) (Gi : CanonGraph) (vIdx : ℕ)
    (vc : ViewCheckState) (q d : ℕ) :
    universalExplorationMachine.onMove ⟨sd, .checkView i Gi vIdx vc⟩ q d =
      univAdvanceCheck sd i Gi vIdx (vc.update q d) := rfl

private theorem univ_onMove_explore (sd M : ℕ) (dfs : BoundedDFSState) (q d : ℕ) :
    universalExplorationMachine.onMove ⟨sd, .explore M dfs⟩ q d =
      ⟨sd, .explore M ((boundedDFSMachine M).update dfs q d)⟩ := rfl

/-! ### Correctness lemmas for each phase of `Universal Exploration` -/

private theorem univ_run_findGraph {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (F : Set CanonGraph) (v₀ : V) (sd i t₀ : ℕ)
    (hpos₀ : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).pos = v₀)
    (hh₀ : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).halted = false)
    (hst₀ : universalExplorationMachine.stateOf
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).history =
      ⟨sd, .findGraph i 0⟩) :
    ∃ t₁ ≥ t₀,
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
        ⟨sd, .findDepth i (canonEnum F i) 0 0⟩ := by
  let j₀ : ℕ := allGraphsEnum.symm (canonEnum F i)
  have hj₀ : allGraphsEnum j₀ = canonEnum F i := allGraphsEnum.apply_symm_apply _
  have hloop : ∀ k j t, j + k = j₀ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).pos = v₀ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).halted = false →
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).history =
        ⟨sd, .findGraph i j⟩ →
      ∃ t₁ ≥ t,
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
        universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
          ⟨sd, .findDepth i (canonEnum F i) 0 0⟩ := by
    intro k
    induction k with
    | zero =>
      intro j t hjk hpos hh hst
      have hjEq : j = j₀ := by omega
      subst j
      have hact := hst ▸ univ_step_findGraph
        (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).pos) sd i j₀
      have h1 := OracleMachine.runOracle_succ_of_ask N (yesNoOracle F) universalExplorationMachine
        v₀ t hh hact
      have hans : yesNoOracle F (queryNthGraph i j₀) = true :=
        (yesNoOracle_eq_true F _).2 hj₀.symm
      refine ⟨t + 1, by omega, h1.1.trans hpos, h1.2.1, ?_⟩
      rw [h1.2.2.1, hst, univ_onAnswer_findGraph, hans]
      simpa using congrArg (fun x => (⟨sd, .findDepth i x 0 0⟩ : UnivState)) hj₀
    | succ k ih =>
      intro j t hjk hpos hh hst
      have hact := hst ▸ univ_step_findGraph
        (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).pos) sd i j
      have h1 := OracleMachine.runOracle_succ_of_ask N (yesNoOracle F) universalExplorationMachine
        v₀ t hh hact
      have hans : yesNoOracle F (queryNthGraph i j) = false := by
        rw [yesNoOracle_eq_false]
        intro heq
        have hjj0 : j = j₀ := allGraphsEnum.injective (heq.symm.trans hj₀.symm)
        omega
      have hst1 : universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t + 1)).history =
          ⟨sd, .findGraph i (j + 1)⟩ := by
        rw [h1.2.2.1, hst, univ_onAnswer_findGraph, hans]
        rfl
      obtain ⟨t₁, ht₁, hpos₁, hh₁, hst₁⟩ :=
        ih (j + 1) (t + 1) (by omega) (h1.1.trans hpos) h1.2.1 hst1
      exact ⟨t₁, by omega, hpos₁, hh₁, hst₁⟩
  exact hloop j₀ 0 t₀ (Nat.zero_add j₀) hpos₀ hh₀ hst₀

private theorem univ_run_findDepth {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (F : Set CanonGraph) (hC : SatisfiesConditionC F) (v₀ : V)
    (sd i vIdx t₀ : ℕ) (hv : vIdx < (canonEnum F i).1.size)
    (hpos₀ : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).pos = v₀)
    (hh₀ : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).halted = false)
    (hst₀ : universalExplorationMachine.stateOf
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).history =
      ⟨sd, .findDepth i (canonEnum F i) vIdx 0⟩) :
    ∃ t₁ ≥ t₀,
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
        univAdvanceCheck sd i (canonEnum F i) vIdx
          (ViewCheckState.init (canonEnum F i).1 vIdx (depthWitness F hC i ⟨vIdx, hv⟩) sd) := by
  let k₀ : ℕ := depthWitness F hC i ⟨vIdx, hv⟩
  have hloop : ∀ r k t, k + r = k₀ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).pos = v₀ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).halted = false →
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).history =
        ⟨sd, .findDepth i (canonEnum F i) vIdx k⟩ →
      ∃ t₁ ≥ t,
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
        universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
          univAdvanceCheck sd i (canonEnum F i) vIdx
            (ViewCheckState.init (canonEnum F i).1 vIdx k₀ sd) := by
    intro r
    induction r with
    | zero =>
      intro k t hkr hpos hh hst
      have hkEq : k = k₀ := by omega
      subst k
      have hact := hst ▸ univ_step_findDepth
        (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).pos)
        sd i (canonEnum F i) vIdx k₀
      have h1 := OracleMachine.runOracle_succ_of_ask N (yesNoOracle F) universalExplorationMachine
        v₀ t hh hact
      have hans : yesNoOracle F (queryDepthWitness i vIdx k₀) = true :=
        (yesNoOracle_eq_true F _).2 ⟨hC, hv, rfl⟩
      refine ⟨t + 1, by omega, h1.1.trans hpos, h1.2.1, ?_⟩
      rw [h1.2.2.1, hst, univ_onAnswer_findDepth, hans]
      rfl
    | succ r ih =>
      intro k t hkr hpos hh hst
      have hact := hst ▸ univ_step_findDepth
        (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).pos)
        sd i (canonEnum F i) vIdx k
      have h1 := OracleMachine.runOracle_succ_of_ask N (yesNoOracle F) universalExplorationMachine
        v₀ t hh hact
      have hans : yesNoOracle F (queryDepthWitness i vIdx k) = false := by
        rw [yesNoOracle_eq_false]
        rintro ⟨hC', hv', heq⟩
        have hkk0 : k = k₀ := heq.symm
        omega
      have hst1 : universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t + 1)).history =
          ⟨sd, .findDepth i (canonEnum F i) vIdx (k + 1)⟩ := by
        rw [h1.2.2.1, hst, univ_onAnswer_findDepth, hans]
        rfl
      obtain ⟨t₁, ht₁, hpos₁, hh₁, hst₁⟩ :=
        ih (k + 1) (t + 1) (by omega) (h1.1.trans hpos) h1.2.1 hst1
      exact ⟨t₁, by omega, hpos₁, hh₁, hst₁⟩
  exact hloop k₀ 0 t₀ (Nat.zero_add k₀) hpos₀ hh₀ hst₀

private theorem univ_run_findRange {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (F : Set CanonGraph) (hC : SatisfiesConditionC F) (v₀ : V)
    (sd i vIdx t₀ : ℕ) (hv : vIdx < (canonEnum F i).1.size)
    (hpos₀ : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).pos = v₀)
    (hh₀ : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).halted = false)
    (hst₀ : universalExplorationMachine.stateOf
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).history =
      ⟨sd, .findRange i vIdx 0⟩) :
    ∃ t₁ ≥ t₀,
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
        ⟨sd, .collectMaxSize (rangeWitness F hC i ⟨vIdx, hv⟩) 0 0 0⟩ := by
  let m₀ : ℕ := rangeWitness F hC i ⟨vIdx, hv⟩
  have hloop : ∀ r m t, m + r = m₀ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).pos = v₀ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).halted = false →
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).history =
        ⟨sd, .findRange i vIdx m⟩ →
      ∃ t₁ ≥ t,
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
        universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
          ⟨sd, .collectMaxSize m₀ 0 0 0⟩ := by
    intro r
    induction r with
    | zero =>
      intro m t hmr hpos hh hst
      have hmEq : m = m₀ := by omega
      subst m
      have hact := hst ▸ univ_step_findRange
        (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).pos)
        sd i vIdx m₀
      have h1 := OracleMachine.runOracle_succ_of_ask N (yesNoOracle F) universalExplorationMachine
        v₀ t hh hact
      have hans : yesNoOracle F (queryRangeWitness i vIdx m₀) = true :=
        (yesNoOracle_eq_true F _).2 ⟨hC, hv, rfl⟩
      refine ⟨t + 1, by omega, h1.1.trans hpos, h1.2.1, ?_⟩
      rw [h1.2.2.1, hst, univ_onAnswer_findRange, hans]
      rfl
    | succ r ih =>
      intro m t hmr hpos hh hst
      have hact := hst ▸ univ_step_findRange
        (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t).pos)
        sd i vIdx m
      have h1 := OracleMachine.runOracle_succ_of_ask N (yesNoOracle F) universalExplorationMachine
        v₀ t hh hact
      have hans : yesNoOracle F (queryRangeWitness i vIdx m) = false := by
        rw [yesNoOracle_eq_false]
        rintro ⟨hC', hv', heq⟩
        have hmm0 : m = m₀ := heq.symm
        omega
      have hst1 : universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t + 1)).history =
          ⟨sd, .findRange i vIdx (m + 1)⟩ := by
        rw [h1.2.2.1, hst, univ_onAnswer_findRange, hans]
        rfl
      obtain ⟨t₁, ht₁, hpos₁, hh₁, hst₁⟩ :=
        ih (m + 1) (t + 1) (by omega) (h1.1.trans hpos) h1.2.1 hst1
      exact ⟨t₁, by omega, hpos₁, hh₁, hst₁⟩
  exact hloop m₀ 0 t₀ (Nat.zero_add m₀) hpos₀ hh₀ hst₀

private theorem univ_run_collectMaxSize {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (F : Set CanonGraph) (v₀ : V) (sd m : ℕ) :
    ∀ (rem t accM t₀ : ℕ),
      t + rem = m →
      (∀ s < t, (canonEnum F s).1.size ≤ accM) →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).pos = v₀ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).halted = false →
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).history =
        ⟨sd, .collectMaxSize m t 0 accM⟩ →
      ∃ t₁ ≥ t₀, ∃ M : ℕ,
        (∀ s ≤ m, (canonEnum F s).1.size ≤ M) ∧
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
        universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
          ⟨sd, .explore M ((boundedDFSMachine M).init sd)⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro t accM t₀ htm hle hpos₀ hh₀ hst₀
    have htEq : t = m := by omega
    subst t
    let j₀ : ℕ := allGraphsEnum.symm (canonEnum F m)
    have hj₀ : allGraphsEnum j₀ = canonEnum F m := allGraphsEnum.apply_symm_apply _
    have hloop : ∀ k j cur, j + k = j₀ →
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ cur).pos = v₀ →
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ cur).halted = false →
        universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ cur).history =
          ⟨sd, .collectMaxSize m m j accM⟩ →
        ∃ t₁ ≥ cur, ∃ M : ℕ,
          (∀ s ≤ m, (canonEnum F s).1.size ≤ M) ∧
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
          universalExplorationMachine.stateOf
              (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
            ⟨sd, .explore M ((boundedDFSMachine M).init sd)⟩ := by
      intro k
      induction k with
      | zero =>
        intro j cur hjk hpos hh hst
        have hjEq : j = j₀ := by omega
        subst j
        have hact := hst ▸ univ_step_collectMaxSize
          (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ cur).pos)
          sd m m j₀ accM
        have h1 := OracleMachine.runOracle_succ_of_ask N (yesNoOracle F)
          universalExplorationMachine v₀ cur hh hact
        have hans : yesNoOracle F (queryNthGraph m j₀) = true :=
          (yesNoOracle_eq_true F _).2 hj₀.symm
        let M := max accM (allGraphsEnum j₀).1.size
        refine ⟨cur + 1, by omega, M, ?_, h1.1.trans hpos, h1.2.1, ?_⟩
        · intro s hs
          rcases Nat.lt_or_eq_of_le hs with hlt | rfl
          · exact (hle s hlt).trans (le_max_left _ _)
          · rw [← hj₀]; exact le_max_right _ _
        · rw [h1.2.2.1, hst, univ_onAnswer_collectMaxSize, hans]
          simp [M]
      | succ k ihk =>
        intro j cur hjk hpos hh hst
        have hact := hst ▸ univ_step_collectMaxSize
          (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ cur).pos)
          sd m m j accM
        have h1 := OracleMachine.runOracle_succ_of_ask N (yesNoOracle F)
          universalExplorationMachine v₀ cur hh hact
        have hans : yesNoOracle F (queryNthGraph m j) = false := by
          rw [yesNoOracle_eq_false]
          intro heq
          have hjj0 : j = j₀ := allGraphsEnum.injective (heq.symm.trans hj₀.symm)
          omega
        have hst1 : universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (cur + 1)).history =
            ⟨sd, .collectMaxSize m m (j + 1) accM⟩ := by
          rw [h1.2.2.1, hst, univ_onAnswer_collectMaxSize, hans]
          rfl
        obtain ⟨t₁, ht₁, M, hM, hpos₁, hh₁, hst₁⟩ :=
          ihk (j + 1) (cur + 1) (by omega) (h1.1.trans hpos) h1.2.1 hst1
        exact ⟨t₁, by omega, M, hM, hpos₁, hh₁, hst₁⟩
    exact hloop j₀ 0 t₀ (Nat.zero_add j₀) hpos₀ hh₀ hst₀
  | succ rem ih =>
    intro t accM t₀ htm hle hpos₀ hh₀ hst₀
    have htLt : t < m := by omega
    let j₀ : ℕ := allGraphsEnum.symm (canonEnum F t)
    have hj₀ : allGraphsEnum j₀ = canonEnum F t := allGraphsEnum.apply_symm_apply _
    have hloop : ∀ k j cur, j + k = j₀ →
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ cur).pos = v₀ →
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ cur).halted = false →
        universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ cur).history =
          ⟨sd, .collectMaxSize m t j accM⟩ →
        ∃ t₁ ≥ cur,
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
          universalExplorationMachine.stateOf
              (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
            ⟨sd, .collectMaxSize m (t + 1) 0 (max accM (canonEnum F t).1.size)⟩ := by
      intro k
      induction k with
      | zero =>
        intro j cur hjk hpos hh hst
        have hjEq : j = j₀ := by omega
        subst j
        have hact := hst ▸ univ_step_collectMaxSize
          (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ cur).pos)
          sd m t j₀ accM
        have h1 := OracleMachine.runOracle_succ_of_ask N (yesNoOracle F)
          universalExplorationMachine v₀ cur hh hact
        have hans : yesNoOracle F (queryNthGraph t j₀) = true :=
          (yesNoOracle_eq_true F _).2 hj₀.symm
        refine ⟨cur + 1, by omega, h1.1.trans hpos, h1.2.1, ?_⟩
        rw [h1.2.2.1, hst, univ_onAnswer_collectMaxSize, hans]
        simp [htLt, hj₀]
      | succ k ihk =>
        intro j cur hjk hpos hh hst
        have hact := hst ▸ univ_step_collectMaxSize
          (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ cur).pos)
          sd m t j accM
        have h1 := OracleMachine.runOracle_succ_of_ask N (yesNoOracle F)
          universalExplorationMachine v₀ cur hh hact
        have hans : yesNoOracle F (queryNthGraph t j) = false := by
          rw [yesNoOracle_eq_false]
          intro heq
          have hjj0 : j = j₀ := allGraphsEnum.injective (heq.symm.trans hj₀.symm)
          omega
        have hst1 : universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (cur + 1)).history =
            ⟨sd, .collectMaxSize m t (j + 1) accM⟩ := by
          rw [h1.2.2.1, hst, univ_onAnswer_collectMaxSize, hans]
          rfl
        obtain ⟨t₁, ht₁, hpos₁, hh₁, hst₁⟩ :=
          ihk (j + 1) (cur + 1) (by omega) (h1.1.trans hpos) h1.2.1 hst1
        exact ⟨t₁, by omega, hpos₁, hh₁, hst₁⟩
    obtain ⟨t₁, ht₁, hpos₁, hh₁, hst₁⟩ := hloop j₀ 0 t₀ (Nat.zero_add j₀) hpos₀ hh₀ hst₀
    have hle' : ∀ s < t + 1, (canonEnum F s).1.size ≤ max accM (canonEnum F t).1.size := by
      intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hs) with hlt | rfl
      · exact (hle s hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
    obtain ⟨t₂, ht₂, M, hM, hpos₂, hh₂, hst₂⟩ :=
      ih (t + 1) (max accM (canonEnum F t).1.size) t₁ (by omega) hle' hpos₁ hh₁ hst₁
    exact ⟨t₂, by omega, M, hM, hpos₂, hh₂, hst₂⟩

private theorem univ_from_explore {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hConn : G.Connected) (N : PortNumbering G) (F : Set CanonGraph) (v₀ : V) (t₀ M : ℕ)
    (hSize : Fintype.card V ≤ M)
    (hpos₀ : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).pos = v₀)
    (hh₀ : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).halted = false)
    (hst₀ : universalExplorationMachine.stateOf
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).history =
      ⟨G.degree v₀, .explore M ((boundedDFSMachine M).init (G.degree v₀))⟩) :
    ExploresGraphOracle universalExplorationAlg (yesNoOracle F) N v₀ := by
  dsimp only [universalExplorationAlg]
  have hsim : ∀ k,
      let st1 := runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + k)
      let st2 := runState N (boundedDFSMachine M).toAlg v₀ k
      st1.pos = st2.pos ∧
      st1.halted = st2.halted ∧
      universalExplorationMachine.stateOf st1.history =
        ⟨G.degree v₀, .explore M ((boundedDFSMachine M).stateOf st2.history)⟩ ∧
      ∀ w ∈ st2.visited, w ∈ st1.visited := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, runState_zero, AgentMachine.stateOf_init, List.mem_singleton]
      refine ⟨hpos₀, hh₀, hst₀, fun w hw => ?_⟩
      have h := runOracle_pos_mem_visited N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀
      rw [hpos₀] at h
      exact hw.symm ▸ h
    | succ k ih =>
      rcases ih with ⟨hpos, hhalt, hst, hvis⟩
      rw [← Nat.add_assoc]
      cases hh2 : (runState N (boundedDFSMachine M).toAlg v₀ k).halted
      · have hh1 : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀
            (t₀ + k)).halted = false := hhalt.trans hh2
        cases hact2 : (boundedDFSMachine M).step
            (G.degree (runState N (boundedDFSMachine M).toAlg v₀ k).pos)
            ((boundedDFSMachine M).stateOf
              (runState N (boundedDFSMachine M).toAlg v₀ k).history) with
        | none =>
          have hact1 : universalExplorationMachine.step
              (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀
                (t₀ + k)).pos)
              (universalExplorationMachine.stateOf
                (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀
                  (t₀ + k)).history) = .halt := by
            rw [hst, univ_step_explore, congrArg (fun x => G.degree x) hpos, hact2]
          have h1 := OracleMachine.runOracle_succ_of_halt N (yesNoOracle F)
            universalExplorationMachine v₀ (t₀ + k) hh1 hact1
          have h2 := AgentMachine.runState_succ_of_step_none N (boundedDFSMachine M) v₀ k hh2 hact2
          have ha2 : (boundedDFSMachine M).toAlg
              (runState N (boundedDFSMachine M).toAlg v₀ k).history = none := by
            rw [AgentMachine.toAlg_apply, runState_currentDeg]; exact hact2
          have hpos2 : (runState N (boundedDFSMachine M).toAlg v₀ (k + 1)).pos =
              (runState N (boundedDFSMachine M).toAlg v₀ k).pos := by
            rw [runState_succ, runStep_of_none N _ hh2 ha2]
          have hst2 : (boundedDFSMachine M).stateOf
              (runState N (boundedDFSMachine M).toAlg v₀ (k + 1)).history =
              (boundedDFSMachine M).stateOf
                (runState N (boundedDFSMachine M).toAlg v₀ k).history := by
            rw [runState_succ, runStep_of_none N _ hh2 ha2]
          refine ⟨h1.1.trans (hpos.trans hpos2.symm), h1.2.1.trans h2.1.symm,
            h1.2.2.1.trans (hst.trans (by rw [hst2])), fun w hw => ?_⟩
          rw [h1.2.2.2]
          exact hvis w (h2.2 ▸ hw)
        | some p =>
          have hact1 : universalExplorationMachine.step
              (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀
                (t₀ + k)).pos)
              (universalExplorationMachine.stateOf
                (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀
                  (t₀ + k)).history) = .move ⟨p.val, hpos.symm ▸ p.isLt⟩ := by
            rw [hst]
            have hcast : ∀ (x₁ : V) (hx : x₁ = (runState N (boundedDFSMachine M).toAlg v₀ k).pos),
                universalExplorationMachine.step (G.degree x₁)
                  ⟨G.degree v₀, .explore M ((boundedDFSMachine M).stateOf
                    (runState N (boundedDFSMachine M).toAlg v₀ k).history)⟩ =
                  .move ⟨p.val, hx.symm ▸ p.isLt⟩ := by
              rintro _ rfl
              rw [univ_step_explore, hact2]
            exact hcast _ hpos
          have h1 := OracleMachine.runOracle_succ_of_move N (yesNoOracle F)
            universalExplorationMachine v₀ (t₀ + k) hh1 hact1
          have h2 := AgentMachine.runState_succ_of_step_some N (boundedDFSMachine M) v₀ k hh2 hact2
          have hpos_eq : stepVertex N (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg
              v₀ (t₀ + k)).pos ⟨p.val, hpos.symm ▸ p.isLt⟩ =
              stepVertex N (runState N (boundedDFSMachine M).toAlg v₀ k).pos p := by
            have hcast : ∀ (x₁ : V) (hx : x₁ = (runState N (boundedDFSMachine M).toAlg v₀ k).pos),
                stepVertex N x₁ ⟨p.val, hx.symm ▸ p.isLt⟩ =
                  stepVertex N (runState N (boundedDFSMachine M).toAlg v₀ k).pos p := by
              rintro _ rfl; rfl
            exact hcast _ hpos
          have hq_eq : (entryPort N (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg
              v₀ (t₀ + k)).pos ⟨p.val, hpos.symm ▸ p.isLt⟩).val =
              (entryPort N (runState N (boundedDFSMachine M).toAlg v₀ k).pos p).val := by
            have hcast : ∀ (x₁ : V) (hx : x₁ = (runState N (boundedDFSMachine M).toAlg v₀ k).pos),
                (entryPort N x₁ ⟨p.val, hx.symm ▸ p.isLt⟩).val =
                  (entryPort N (runState N (boundedDFSMachine M).toAlg v₀ k).pos p).val := by
              rintro _ rfl; rfl
            exact hcast _ hpos
          refine ⟨h1.1.trans (hpos_eq.trans h2.1.symm), h1.2.1.trans h2.2.1.symm,
            ?_, fun w hw => ?_⟩
          · rw [h1.2.2.1, hst, h2.2.2.1, univ_onMove_explore, hq_eq,
              congrArg (fun x => G.degree x) hpos_eq]
          · rw [h1.2.2.2, hpos_eq]
            rw [h2.2.2.2] at hw
            rcases List.mem_cons.1 hw with rfl | hwt
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hvis w hwt)
      · have hh1 : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀
            (t₀ + k)).halted = true := hhalt.trans hh2
        rw [runOracle_succ, runState_succ, runOracleStep_of_halted N _ _ hh1,
            runStep_of_halted N _ hh2]
        exact ⟨hpos, hhalt, hst, hvis⟩
  obtain ⟨k, hkHalt, hkAll⟩ := boundedSizeExplore_explores hConn N hSize v₀
  have hs := hsim k
  exact ⟨t₀ + k, hs.2.1.trans hkHalt, fun w => hs.2.2.2 w (hkAll w)⟩

private theorem univ_finish_checkView {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (F : Set CanonGraph) (hC : SatisfiesConditionC F)
    (v₀ : V) (i vIdx t₀ : ℕ) (hv : vIdx < (canonEnum F i).1.size)
    (hpos₀ : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).pos = v₀)
    (hh₀ : (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).halted = false)
    (hst₀ : universalExplorationMachine.stateOf
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).history =
      ⟨G.degree v₀, .checkView i (canonEnum F i) vIdx
        (ViewCheckState.init (canonEnum F i).1 vIdx (depthWitness F hC i ⟨vIdx, hv⟩)
          (G.degree v₀))⟩)
    (hnotDone₀ : (ViewCheckState.init (canonEnum F i).1 vIdx (depthWitness F hC i ⟨vIdx, hv⟩)
        (G.degree v₀)).isDone = false) :
    ∃ t₁ > t₀,
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
      ((truncatedView N v₀ (depthWitness F hC i ⟨vIdx, hv⟩) =
          truncatedView (canonEnum F i).1.toPortNumbering ⟨vIdx, hv⟩
            (depthWitness F hC i ⟨vIdx, hv⟩) ∧
        universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
          ⟨G.degree v₀, .findRange i vIdx 0⟩) ∨
       (truncatedView N v₀ (depthWitness F hC i ⟨vIdx, hv⟩) ≠
          truncatedView (canonEnum F i).1.toPortNumbering ⟨vIdx, hv⟩
            (depthWitness F hC i ⟨vIdx, hv⟩) ∧
        universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
          if vIdx + 1 < (canonEnum F i).1.size then
            ⟨G.degree v₀, .findDepth i (canonEnum F i) (vIdx + 1) 0⟩
          else
            ⟨G.degree v₀, .findGraph (i + 1) 0⟩)) := by
  let target := (canonEnum F i).1
  let depth := depthWitness F hC i ⟨vIdx, hv⟩
  let M_vc := ViewCheckState.toMachine target vIdx depth
  let posVC : ℕ → V := fun k => (runState N M_vc.toAlg v₀ k).pos
  let stVC : ℕ → ViewCheckState := fun k => M_vc.stateOf (runState N M_vc.toAlg v₀ k).history
  obtain ⟨hpos0, hst0, K₀, hK0_pos, matched, hposK0, hK0_done, hK0_mat, hmatch_iff, hBefore⟩ :=
    viewCheck_first_done N target vIdx depth hv v₀ hnotDone₀
  have hstepLock : ∀ k < K₀,
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + k)).pos = posVC k →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + k)).halted = false →
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + k)).history =
        ⟨G.degree v₀, .checkView i (canonEnum F i) vIdx (stVC k)⟩ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + (k + 1))).pos =
        posVC (k + 1) ∧
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + (k + 1))).halted =
        false ∧
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀
            (t₀ + (k + 1))).history =
        univAdvanceCheck (G.degree v₀) i (canonEnum F i) vIdx (stVC (k + 1)) := by
    intro k hk hposk hhk hstk
    rcases hBefore k hk with ⟨_, p, hp, hposNext, hstNext⟩
    have hact1 : universalExplorationMachine.step
        (G.degree (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + k)).pos)
        (universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + k)).history) =
        .move ⟨p.val, hposk.symm ▸ p.isLt⟩ := by
      rw [hstk]
      have hcast : ∀ (x₁ : V) (hx : x₁ = posVC k),
          universalExplorationMachine.step (G.degree x₁)
            ⟨G.degree v₀, .checkView i (canonEnum F i) vIdx (stVC k)⟩ =
            .move ⟨p.val, hx.symm ▸ p.isLt⟩ := by
        rintro _ rfl
        rw [univ_step_checkView, hp]
      exact hcast _ hposk
    rw [← Nat.add_assoc]
    have h1 := OracleMachine.runOracle_succ_of_move N (yesNoOracle F) universalExplorationMachine
      v₀ (t₀ + k) hhk hact1
    have hpos_eq : stepVertex N (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg
        v₀ (t₀ + k)).pos ⟨p.val, hposk.symm ▸ p.isLt⟩ = stepVertex N (posVC k) p := by
      have hcast : ∀ (x₁ : V) (hx : x₁ = posVC k),
          stepVertex N x₁ ⟨p.val, hx.symm ▸ p.isLt⟩ = stepVertex N (posVC k) p := by
        rintro _ rfl; rfl
      exact hcast _ hposk
    have hq_eq : (entryPort N (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg
        v₀ (t₀ + k)).pos ⟨p.val, hposk.symm ▸ p.isLt⟩).val = (entryPort N (posVC k) p).val := by
      have hcast : ∀ (x₁ : V) (hx : x₁ = posVC k),
          (entryPort N x₁ ⟨p.val, hx.symm ▸ p.isLt⟩).val = (entryPort N (posVC k) p).val := by
        rintro _ rfl; rfl
      exact hcast _ hposk
    refine ⟨h1.1.trans (hpos_eq.trans hposNext.symm), h1.2.1, ?_⟩
    rw [h1.2.2.1, hstk, univ_onMove_checkView, hq_eq,
      congrArg (fun x => G.degree x) hpos_eq, ← hstNext]
  have hsync : ∀ k < K₀,
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + k)).pos = posVC k ∧
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + k)).halted = false ∧
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ (t₀ + k)).history =
        ⟨G.degree v₀, .checkView i (canonEnum F i) vIdx (stVC k)⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by dsimp only [posVC]; rw [Nat.add_zero, hpos0]; exact hpos₀, hh₀,
        by dsimp only [stVC]; rw [Nat.add_zero, hst0]; exact hst₀⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨hposk, hhk, hstk⟩
      rcases hstepLock k (by omega) hposk hhk hstk with ⟨hpos1, hh1, hst1⟩
      have hnd := (hBefore (k + 1) hk).1
      dsimp only [univAdvanceCheck] at hst1
      rw [hnd] at hst1
      exact ⟨hpos1, hh1, by simpa using hst1⟩
  have hlast := hsync (K₀ - 1) (by omega)
  have hfin := hstepLock (K₀ - 1) (by omega) hlast.1 hlast.2.1 hlast.2.2
  have hK0_rw : K₀ - 1 + 1 = K₀ := by omega
  rw [hK0_rw] at hfin
  refine ⟨t₀ + K₀, by omega, hfin.1.trans hposK0, hfin.2.1, ?_⟩
  have hstFin := hfin.2.2
  dsimp only [univAdvanceCheck] at hstFin
  rw [hK0_done, hK0_mat] at hstFin
  cases matched with
  | true =>
    left
    exact ⟨hmatch_iff.1 rfl, by simpa using hstFin⟩
  | false =>
    right
    exact ⟨fun heq => by simpa using hmatch_iff.2 heq, by simpa using hstFin⟩

/-- **Theorem 3.1 (`main.tex:353-355`)**: Algorithm `Universal Exploration` correctly explores
every graph of every infinite explorable family `F`, starting at any vertex of the graph, when
`F` is given via a truthful yes/no oracle. -/
theorem universalExplorationAlg_correct {F : Set CanonGraph} (hInf : F.Infinite)
    (hExp : IsExplorable F) :
    ∀ G ∈ F, ∀ v : Fin G.1.size,
      ExploresGraphOracle universalExplorationAlg (yesNoOracle F) G.1.toPortNumbering v := by
  have hC : SatisfiesConditionC F := (isExplorable_iff_conditionC hInf).1 hExp
  intro G hG v₀
  obtain ⟨i₀, hi₀⟩ := exists_canonEnum_eq hInf hG
  subst hi₀
  let N := (canonEnum F i₀).1.toPortNumbering
  let d := (canonEnum F i₀).1.toSimpleGraph.degree v₀
  have hfromRange : ∀ i vIdx t₀ (hv : vIdx < (canonEnum F i).1.size),
      truncatedView N v₀ (depthWitness F hC i ⟨vIdx, hv⟩) =
        truncatedView (canonEnum F i).1.toPortNumbering ⟨vIdx, hv⟩
          (depthWitness F hC i ⟨vIdx, hv⟩) →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).pos = v₀ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).halted = false →
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).history =
        ⟨d, .findRange i vIdx 0⟩ →
      ExploresGraphOracle universalExplorationAlg (yesNoOracle F) N v₀ := by
    intro i vIdx t₀ hv htvEq hpos₀ hh₀ hst₀
    have hi0_le : i₀ ≤ rangeWitness F hC i ⟨vIdx, hv⟩ := by
      by_contra hgt
      exact depthWitness_rangeWitness_spec hC i ⟨vIdx, hv⟩ (by omega) v₀ htvEq.symm
    obtain ⟨t₁, _, hpos₁, hh₁, hst₁⟩ :=
      univ_run_findRange N F hC v₀ d i vIdx t₀ hv hpos₀ hh₀ hst₀
    obtain ⟨t₂, _, M, hM, hpos₂, hh₂, hst₂⟩ :=
      univ_run_collectMaxSize N F v₀ d (rangeWitness F hC i ⟨vIdx, hv⟩)
        (rangeWitness F hC i ⟨vIdx, hv⟩) 0 0 t₁ (by omega) (fun _ hs => by omega) hpos₁ hh₁ hst₁
    have hSize : Fintype.card (Fin (canonEnum F i₀).1.size) ≤ M := by
      rw [Fintype.card_fin]
      exact hM i₀ hi0_le
    exact univ_from_explore (canonEnum F i₀).1.valid.connected N F v₀ t₂ M hSize hpos₂ hh₂ hst₂
  have hfromDepth : ∀ (i : ℕ), i ≤ i₀ →
      ∀ (remV vIdx t₀ : ℕ) (hv : vIdx < (canonEnum F i).1.size),
        (canonEnum F i).1.size - vIdx = remV →
        (i = i₀ → vIdx ≤ v₀.val) →
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).pos = v₀ →
        (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).halted = false →
        universalExplorationMachine.stateOf
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).history =
          ⟨d, .findDepth i (canonEnum F i) vIdx 0⟩ →
        ExploresGraphOracle universalExplorationAlg (yesNoOracle F) N v₀ ∨
        (i < i₀ ∧ ∃ t₁ ≥ t₀,
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).pos = v₀ ∧
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).halted = false ∧
          universalExplorationMachine.stateOf
              (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₁).history =
            ⟨d, .findGraph (i + 1) 0⟩) := by
    intro i hi_le remV
    induction remV with
    | zero => intro vIdx _ hv hrem; omega
    | succ remV ihV =>
      intro vIdx t₀ hv hrem hi0_v hpos₀ hh₀ hst₀
      obtain ⟨t₁, ht₁, hpos₁, hh₁, hst₁⟩ :=
        univ_run_findDepth N F hC v₀ d i vIdx t₀ hv hpos₀ hh₀ hst₀
      let vc := ViewCheckState.init (canonEnum F i).1 vIdx (depthWitness F hC i ⟨vIdx, hv⟩) d
      have hproceed : ∀ t₂ ≥ t₁,
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₂).pos = v₀ →
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₂).halted = false →
          truncatedView N v₀ (depthWitness F hC i ⟨vIdx, hv⟩) ≠
            truncatedView (canonEnum F i).1.toPortNumbering ⟨vIdx, hv⟩
              (depthWitness F hC i ⟨vIdx, hv⟩) →
          universalExplorationMachine.stateOf
              (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₂).history =
            (if vIdx + 1 < (canonEnum F i).1.size then
              ⟨d, .findDepth i (canonEnum F i) (vIdx + 1) 0⟩
            else
              ⟨d, .findGraph (i + 1) 0⟩) →
          ExploresGraphOracle universalExplorationAlg (yesNoOracle F) N v₀ ∨
          (i < i₀ ∧ ∃ t₃ ≥ t₀,
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₃).pos = v₀ ∧
            (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₃).halted = false ∧
            universalExplorationMachine.stateOf
                (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₃).history =
              ⟨d, .findGraph (i + 1) 0⟩) := by
        intro t₂ ht₂ hpos₂ hh₂ htvNe hst₂
        have hnotSelf : ¬ (i = i₀ ∧ vIdx = v₀.val) := by
          rintro ⟨rfl, hvEq⟩
          have hfin : (⟨vIdx, hv⟩ : Fin (canonEnum F i).1.size) = v₀ := Fin.ext hvEq
          exact htvNe (by rw [hfin])
        by_cases hnext : vIdx + 1 < (canonEnum F i).1.size
        · simp only [hnext, ↓reduceIte] at hst₂
          have hi0_v' : i = i₀ → vIdx + 1 ≤ v₀.val := by
            intro heq
            have hle := hi0_v heq
            have hne : vIdx ≠ v₀.val := fun hvEq => hnotSelf ⟨heq, hvEq⟩
            omega
          rcases ihV (vIdx + 1) t₂ hnext (by omega) hi0_v' hpos₂ hh₂ hst₂ with hExpOk | hAdv
          · exact Or.inl hExpOk
          · rcases hAdv with ⟨hlt, t₃, ht₃, hpos₃, hh₃, hst₃⟩
            exact Or.inr ⟨hlt, t₃, by omega, hpos₃, hh₃, hst₃⟩
        · simp only [hnext, ↓reduceIte] at hst₂
          have hiLt : i < i₀ := by
            by_contra hge
            have hiEq : i = i₀ := by omega
            subst i
            have := hi0_v rfl
            have := v₀.isLt
            have hne : vIdx ≠ v₀.val := fun hvEq => hnotSelf ⟨rfl, hvEq⟩
            omega
          exact Or.inr ⟨hiLt, t₂, by omega, hpos₂, hh₂, hst₂⟩
      cases hdone : vc.isDone
      · dsimp only [univAdvanceCheck] at hst₁
        rw [hdone] at hst₁
        simp only [Bool.false_eq_true, ↓reduceIte] at hst₁
        obtain ⟨t₂, ht₂, hpos₂, hh₂, hMatch | hMiss⟩ :=
          univ_finish_checkView N F hC v₀ i vIdx t₁ hv hpos₁ hh₁ hst₁ hdone
        · exact Or.inl (hfromRange i vIdx t₂ hv hMatch.1 hpos₂ hh₂ hMatch.2)
        · exact hproceed t₂ (by omega) hpos₂ hh₂ hMiss.1 hMiss.2
      · dsimp only [univAdvanceCheck] at hst₁
        rw [hdone] at hst₁
        simp only [↓reduceIte] at hst₁
        have hd_pos : 0 < depthWitness F hC i ⟨vIdx, hv⟩ := depthWitness_pos hC i ⟨vIdx, hv⟩
        cases hmat : vc.matched
        · change (ViewCheckState.init _ _ _ _).matched = false at hmat
          simp only [hmat, Bool.false_eq_true, ↓reduceIte] at hst₁
          have hdegNe : (canonEnum F i).1.toSimpleGraph.degree ⟨vIdx, hv⟩ ≠ d := by
            intro heq
            have htrue := (ViewCheckState.init_matched_iff (canonEnum F i).1 vIdx
              (depthWitness F hC i ⟨vIdx, hv⟩) d hd_pos hv).2 heq
            exact Bool.false_ne_true (hmat.symm.trans htrue)
          have htvNe : truncatedView N v₀ (depthWitness F hC i ⟨vIdx, hv⟩) ≠
              truncatedView (canonEnum F i).1.toPortNumbering ⟨vIdx, hv⟩
                (depthWitness F hC i ⟨vIdx, hv⟩) := by
            intro htvEq
            have htv1 := truncatedView_eq_of_le (Nat.succ_le_of_lt hd_pos) htvEq
            have hdeg := (degree_and_entryPort_eq_of_truncatedView_eq htv1 (w := [])
              (by simp) (followWalk_nil _ _) (followWalk_nil _ _)).1
            exact hdegNe hdeg.symm
          exact hproceed t₁ le_rfl hpos₁ hh₁ htvNe hst₁
        · change (ViewCheckState.init _ _ _ _).matched = true at hmat
          simp only [hmat, ↓reduceIte] at hst₁
          have hdeg0 : d = 0 := by
            rcases (ViewCheckState.init_isDone_iff (canonEnum F i).1 vIdx
              (depthWitness F hC i ⟨vIdx, hv⟩) d hd_pos).1 hdone with hmFalse | hd0
            · exact absurd (hmFalse.symm.trans hmat) Bool.false_ne_true
            · exact hd0
          have hdegTarget : (canonEnum F i).1.toSimpleGraph.degree ⟨vIdx, hv⟩ = 0 :=
            ((ViewCheckState.init_matched_iff (canonEnum F i).1 vIdx
              (depthWitness F hC i ⟨vIdx, hv⟩) d hd_pos hv).1 hmat).trans hdeg0
          have htvEq : truncatedView N v₀ (depthWitness F hC i ⟨vIdx, hv⟩) =
              truncatedView (canonEnum F i).1.toPortNumbering ⟨vIdx, hv⟩
                (depthWitness F hC i ⟨vIdx, hv⟩) := by
            ext w
            simp only [mem_truncatedView_iff]
            cases w with
            | nil => simp
            | cons s rest =>
              rcases s with ⟨p, q⟩
              have h1 : followWalk N v₀ ((p, q) :: rest) = none := by
                rw [followWalk_cons]
                have hnot : ¬ p < (canonEnum F i₀).1.toSimpleGraph.degree v₀ := by
                  change ¬ p < d; omega
                rw [dite_eq_right_of_eq_false (eq_false hnot)]
              have h2 : followWalk (canonEnum F i).1.toPortNumbering ⟨vIdx, hv⟩
                  ((p, q) :: rest) = none := by
                rw [followWalk_cons]
                have hnot : ¬ p < (canonEnum F i).1.toSimpleGraph.degree ⟨vIdx, hv⟩ := by omega
                rw [dite_eq_right_of_eq_false (eq_false hnot)]
              simp [h1, h2]
          exact Or.inl (hfromRange i vIdx t₁ hv htvEq hpos₁ hh₁ hst₁)
  have hfromGraph : ∀ (remI i t₀ : ℕ),
      i + remI = i₀ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).pos = v₀ →
      (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).halted = false →
      universalExplorationMachine.stateOf
          (runOracle N (yesNoOracle F) universalExplorationMachine.toAlg v₀ t₀).history =
        ⟨d, .findGraph i 0⟩ →
      ExploresGraphOracle universalExplorationAlg (yesNoOracle F) N v₀ := by
    intro remI
    induction remI with
    | zero =>
      intro i t₀ hiEq hpos₀ hh₀ hst₀
      have hi : i = i₀ := by omega
      subst i
      obtain ⟨t₁, _, hpos₁, hh₁, hst₁⟩ := univ_run_findGraph N F v₀ d i₀ t₀ hpos₀ hh₀ hst₀
      have hposSize : 0 < (canonEnum F i₀).1.size := (canonEnum F i₀).1.valid.nonempty
      rcases hfromDepth i₀ le_rfl (canonEnum F i₀).1.size 0 t₁ hposSize (by omega)
        (fun _ => Nat.zero_le _) hpos₁ hh₁ hst₁ with hExpOk | ⟨hlt, _⟩
      · exact hExpOk
      · omega
    | succ remI ihI =>
      intro i t₀ hiEq hpos₀ hh₀ hst₀
      obtain ⟨t₁, _, hpos₁, hh₁, hst₁⟩ := univ_run_findGraph N F v₀ d i t₀ hpos₀ hh₀ hst₀
      have hposSize : 0 < (canonEnum F i).1.size := (canonEnum F i).1.valid.nonempty
      rcases hfromDepth i (by omega) (canonEnum F i).1.size 0 t₁ hposSize (by omega)
        (fun heq => by omega) hpos₁ hh₁ hst₁ with hExpOk | ⟨_, t₂, _, hpos₂, hh₂, hst₂⟩
      · exact hExpOk
      · exact ihI (i + 1) t₂ (by omega) hpos₂ hh₂ hst₂
  exact hfromGraph i₀ 0 0 (Nat.zero_add i₀)
    (by simp [runOracle_zero]) (by simp [runOracle_zero])
    (by simp [runOracle_zero, universalExplorationMachine, d])

end Papers.arxiv_2303_10394

end
