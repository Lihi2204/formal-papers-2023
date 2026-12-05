module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mendes Oulamara, Alex Auvolat, "An
   algorithm for geo-distributed and redundant storage in Garage", arXiv:2302.13798,
   https://arxiv.org/abs/2302.13798. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Dinitz
public import Papers.arxiv_2302_13798.PathLength
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Executable Garage Layout Algorithms (`arXiv:2302.13798`, Section 2)

This module formalizes and proves the correctness of all four algorithms in Section 2 of
Mendes Oulamara and Alex Auvolat, *"An algorithm for geo-distributed and redundant storage in
Garage"* (`arXiv:2302.13798`), reusing Dinitz's blocking-flow algorithm
(`Cslib.Algorithms.Lean.MaxFlow.dinitzLoop`) and the minimum-cost flow primitives
(`Cslib.Algorithms.Lean.MaxFlow.CostNetwork`):

1. **Dinitz from an arbitrary initial flow** (`dinitzFromFlow`, Section 2.2, lines 227 and 233):
   extends `Cslib.Algorithms.Lean.MaxFlow.dinitzLoop` to start from any feasible flow `f₀`,
   with `dinitzFromFlow N (Flow.zero N) = dinitzDense N`.
2. **Algorithm 1 (`Cluster.computePartitionSize`, `main.tex`, lines 179–204)**:
   determines the exact optimal integer partition size `s*` by binary search (dichotomy) on
   `[1, 1 + (∑ n, c_n) / ρ_N]` using Dinitz's algorithm.
3. **Algorithm 2 (`Cluster.computeCandidateFlow`, `main.tex`, lines 223–230)**:
   computes a maximum flow `f̃` on the restricted network `G_{|α'}`, embeds `f̃` into `G(s*)`, and
   completes it to a maximum flow `f` on `G(s*)` via `dinitzFromFlow`.
4. **Algorithm 3 (`Cluster.findNegCycleOrPotentialBounded`, `Cluster.minimizeTransferLoad`,
   `main.tex`, lines 303–335)**:
   runs Bellman–Ford relaxation DP for **only `6N + 4` rounds** (independent of `P` and `Z`,
   justified by the repaired Proposition 4 bound `residualSimplePath_length_le_six_mul_add_four`,
   or `4N + 2` rounds when `ρ_Z = ρ_N`) to detect a negative simple residual cycle or certify
   complementary-slackness optimality, and cancels negative cycles in at most `d(f₀, α')`
   iterations (`≤ 2 · ρ_N · P`).
5. **Main Algorithm (`Cluster.computeLayout`, `main.tex`, lines 124–133)**:
   composes Steps 1–3 and proves end-to-end optimality for both partition size `s*` and transfer
   load `d(α*, α')`.
6. **Non-vacuity witness (`garage_nonvacuity_witness`)**:
   a concrete 5-node, 2-zone, 4-partition cluster (`ρ_N = 3`, `ρ_Z = 2`, matching Figure 1)
   jointly witnessing Propositions 1–4 and `computeLayout_correct`.

## Main results

* `dinitzFromFlow_zero_eq_dinitzDense`, `dinitzFromFlow_correct`: correctness of Dinitz's
  algorithm started from an arbitrary feasible flow `f₀`.
* `Cluster.computePartitionSize_correct`: exactness of binary-search partition-size optimization.
* `Cluster.computeCandidateFlow_isMaxFlow`: correctness of the two-phase candidate flow heuristic.
* `Cluster.findNegCycleOrPotentialBounded_spec`, `Cluster.minimizeTransferLoad_correct`: soundness,
  completeness, and termination of `(6N + 4)`-round Bellman–Ford cycle canceling.
* `Cluster.computeLayout_correct`: end-to-end correctness of `Compute Layout`.
* `garage_nonvacuity_witness`: concrete non-degenerate witness of joint satisfiability.
-/

public section

namespace Papers.arxiv_2302_13798

open Finset
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Network Transport and Dinitz's Algorithm From an Arbitrary Flow -/

section NetworkEquivAndDinitz

/-- Transport a `Network V` along a vertex equivalence `e : V ≃ W`. -/
def networkEquiv {V W : Type*} (e : V ≃ W) (N : Network V) : Network W where
  cap u v := N.cap (e.symm u) (e.symm v)
  s := e N.s
  t := e N.t

/-- Transport a feasible flow forward along `e : V ≃ W`. -/
def flowToEquiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) {N : Network V}
    (f : N.Flow) : (networkEquiv e N).Flow where
  toFun u v := f (e.symm u) (e.symm v)
  le_cap u v := f.le_cap (e.symm u) (e.symm v)
  conserve v hvs hvt := by
    have hvs' : e.symm v ≠ N.s := fun h ↦ hvs (by simpa [networkEquiv] using congrArg e h)
    have hvt' : e.symm v ≠ N.t := fun h ↦ hvt (by simpa [networkEquiv] using congrArg e h)
    rw [e.symm.sum_comp (fun u ↦ f u (e.symm v)), e.symm.sum_comp (fun w ↦ f (e.symm v) w)]
    exact f.conserve (e.symm v) hvs' hvt'

/-- Transport a feasible flow backward along `e : V ≃ W`. -/
def flowOfEquiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) {N : Network V}
    (g : (networkEquiv e N).Flow) : N.Flow where
  toFun u v := g (e u) (e v)
  le_cap u v := by simpa [networkEquiv] using g.le_cap (e u) (e v)
  conserve v hvs hvt := by
    have hvs' : e v ≠ (networkEquiv e N).s := fun h ↦ hvs (e.injective h)
    have hvt' : e v ≠ (networkEquiv e N).t := fun h ↦ hvt (e.injective h)
    rw [e.sum_comp (fun u ↦ g u (e v)), e.sum_comp (fun w ↦ g (e v) w)]
    exact g.conserve (e v) hvs' hvt'

theorem flowToEquiv_value {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) {N : Network V}
    (f : N.Flow) : (flowToEquiv e f).value = f.value := by
  change (∑ w : W, (f (e.symm (e N.s)) (e.symm w) : ℤ)) -
      (∑ u : W, (f (e.symm u) (e.symm (e N.s)) : ℤ)) =
    (∑ w : V, (f N.s w : ℤ)) - (∑ u : V, (f u N.s : ℤ))
  simp only [Equiv.symm_apply_apply]
  rw [e.symm.sum_comp (fun w ↦ (f N.s w : ℤ)), e.symm.sum_comp (fun u ↦ (f u N.s : ℤ))]

theorem flowOfEquiv_value {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) {N : Network V}
    (g : (networkEquiv e N).Flow) : (flowOfEquiv e g).value = g.value := by
  change (∑ w : V, (g (e N.s) (e w) : ℤ)) - (∑ u : V, (g (e u) (e N.s) : ℤ)) =
    (∑ w : W, (g (e N.s) w : ℤ)) - (∑ u : W, (g u (e N.s) : ℤ))
  rw [e.sum_comp (fun w ↦ (g (e N.s) w : ℤ)), e.sum_comp (fun u ↦ (g u (e N.s) : ℤ))]

theorem flowOfEquiv_isMaxFlow {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) {N : Network V}
    {g : (networkEquiv e N).Flow} (hg : g.IsMaxFlow) :
    (flowOfEquiv e g).IsMaxFlow := by
  intro f
  rw [flowOfEquiv_value, ← flowToEquiv_value e f]
  exact hg (flowToEquiv e f)

/-- **Dinitz's algorithm started from an arbitrary feasible flow `f₀`** (`main.tex`, Section 2.2,
lines 227 and 233). -/
def dinitzFromFlow {n : ℕ} (N : Network (Fin n)) (f₀ : N.Flow) : DinitzOutput N :=
  if N.s = N.t then
    { flow := f₀, cut := ∅, phases := 0, augmentations := 0 }
  else
    dinitzLoop N (defaultAdj n) (n - 1) (FlowMatrix.ofFlow f₀) 0 0

/-- Remark (`main.tex`, line 233): calling `dinitzFromFlow` on the zero flow coincides with
`dinitzDense`. -/
theorem dinitzFromFlow_zero_eq_dinitzDense {n : ℕ} (N : Network (Fin n)) :
    dinitzFromFlow N (Network.Flow.zero N) = dinitzDense N := by rfl

private theorem filter_bfsDistVec_eq_reachableCut' {n : ℕ} {N : Network (Fin n)} (f : N.Flow) :
    (Finset.univ.filter fun v ↦ vget (bfsDistVec f) v < n) = f.reachableCut := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, vget_bfsDistVec, f.mem_reachableCut_iff,
    ← f.resDist_lt_card_iff_resReachable, Fintype.card_fin]

private theorem dinitzLoop_from_flow_spec {n : ℕ} {N : Network (Fin n)}
    {adj : Fin n → List (Fin n)} (hadj : AdjValid N adj) (hst : N.s ≠ N.t) :
    ∀ (fuel : ℕ) (M : FlowMatrix N) (ph k : ℕ) (flows : ℕ → N.Flow),
      n ≤ fuel + ph + 1 → N.IsDinitzRun ph flows → flows ph = M.toFlow →
      k ≤ ph * N.posArcs.card →
      let out := dinitzLoop N adj fuel M ph k
      ¬ out.flow.ResReachable N.s N.t ∧ out.cut = out.flow.reachableCut ∧
        (∃ flows' : ℕ → N.Flow, N.IsDinitzRun out.phases flows' ∧ flows' 0 = flows 0 ∧
          flows' out.phases = out.flow) ∧
        out.augmentations ≤ out.phases * N.posArcs.card
  | 0, M, ph, k, flows, hfuel, hrun, hph, hk => by
    simp only [dinitzLoop]
    refine ⟨fun hreach ↦ ?_, filter_bfsDistVec_eq_reachableCut' _, ⟨flows, hrun, rfl, hph⟩, hk⟩
    have hlt := (M.toFlow.resDist_lt_card_iff_resReachable N.t).mpr hreach
    have hadd := hrun.resDist_add_le
    have hpos : 0 < (flows 0).resDist N.t :=
      Nat.pos_of_ne_zero fun h0 ↦ hst ((flows 0).eq_source_of_resDist_eq_zero h0).symm
    rw [hph, Fintype.card_fin] at *
    omega
  | fuel + 1, M, ph, k, flows, hfuel, hrun, hph, hk => by
    simp only [dinitzLoop]
    split_ifs with hge
    · refine ⟨fun hreach ↦ ?_, filter_bfsDistVec_eq_reachableCut' _, ⟨flows, hrun, rfl, hph⟩, hk⟩
      have hlt := (M.toFlow.resDist_lt_card_iff_resReachable N.t).mpr hreach
      rw [vget_bfsDistVec] at hge
      rw [Fintype.card_fin] at hlt
      omega
    · let lv := vget (bfsDistVec M.toFlow)
      have hreach : M.toFlow.ResReachable N.s N.t :=
        (M.toFlow.resDist_lt_card_iff_resReachable N.t).mp (by simpa [Fintype.card_fin] using hge)
      have hadjL : AdjValid (M.toFlow.levelNet lv) adj := fun u v huv hpos ↦ hadj u v huv (by
        have h₁ := M.toFlow.levelNet_cap_le_resCap lv u v
        have h₂ := M.toFlow.levelNet_cap_le_resCap lv v u
        have h₃ := M.toFlow.resCap_le_cap_add_cap u v
        have h₄ := M.toFlow.resCap_le_cap_add_cap v u
        omega)
      have hcardL := Network.Flow.card_unsatArcs_zero_levelNet_le M.toFlow lv
      have hfuelL :
          (FlowMatrix.ofFlow (Network.Flow.zero (M.toFlow.levelNet lv))).toFlow.unsatArcs.card <
            n * n + 1 := by
        simpa [Fintype.card_fin] using
          Nat.lt_succ_of_le (hcardL.trans (Finset.card_le_univ N.posArcs))
      obtain ⟨hblk, hpush⟩ := greedyBlockingFlow_spec hadjL
        (fun u v h ↦ M.toFlow.levelNet_cap_eq_zero_of_pos _ h) hst (n * n + 1)
        (FlowMatrix.ofFlow (Network.Flow.zero _)) 0 hfuelL
      rw [FlowMatrix.toFlow_ofFlow] at hpush
      set B := greedyBlockingFlow (M.toFlow.levelNet lv) adj (n * n + 1)
        (FlowMatrix.ofFlow (Network.Flow.zero _)) 0
      have hstep : N.IsDinitzStep M.toFlow (M.toFlow.augmentLevel B.flow.toFlow) :=
        Network.isDinitzStep_of_isBlocking (vget_bfsDistVec _) hreach B.flow.toFlow hblk
      let flows' : ℕ → N.Flow := fun i ↦
        if i ≤ ph then flows i else M.toFlow.augmentLevel B.flow.toFlow
      have hrun' : N.IsDinitzRun (ph + 1) flows' := fun i hi ↦ by
        rcases Nat.lt_or_ge i ph with hlt' | hge'
        · simpa only [flows', hlt'.le, Nat.add_one_le_of_lt hlt', ↓reduceIte] using hrun i hlt'
        · obtain rfl : i = ph := by omega
          simpa [flows', hph, Nat.not_succ_le_self] using hstep
      obtain ⟨h₁, h₂, ⟨flows'', hrun'', h0, hlast⟩, h₄⟩ := dinitzLoop_from_flow_spec hadj hst fuel
        (FlowMatrix.ofFlow (M.toFlow.augmentLevel B.flow.toFlow)) (ph + 1) (k + B.pushes) flows'
        (by omega) hrun' (by simp [flows'])
        (by rw [Nat.succ_mul]; omega)
      exact ⟨h₁, h₂, ⟨flows'', hrun'', by simp [h0, flows'], hlast⟩, h₄⟩

/-- Correctness of `dinitzFromFlow`: starting from any feasible flow `f₀` on `N` with `N.s ≠ N.t`,
`dinitzFromFlow N f₀` returns a maximum flow and minimum cut of equal value. -/
theorem dinitzFromFlow_correct {n : ℕ} {N : Network (Fin n)} (hst : N.s ≠ N.t) (f₀ : N.Flow) :
    let out := dinitzFromFlow N f₀
    out.flow.IsMaxFlow ∧ N.IsMinCut out.cut ∧ out.flow.value = (N.cutCapacity out.cut : ℤ) ∧
      out.cut = out.flow.reachableCut ∧ out.phases ≤ n - 1 ∧
      out.augmentations ≤ (n - 1) * N.posArcs.card := by
  have hn : 0 < n := Nat.zero_lt_of_lt N.s.isLt
  obtain ⟨hno, hcut, ⟨flows, hrun, _, _⟩, hk⟩ := dinitzLoop_from_flow_spec
    (adjValid_defaultAdj N) hst (n - 1) (FlowMatrix.ofFlow f₀) 0 0 (fun _ ↦ f₀) (by omega)
    (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) (by simp) (by simp)
  have hphases := Fintype.card_fin n ▸ hrun.length_le
  simp only [dinitzFromFlow, hst, ↓reduceIte]
  set out := dinitzLoop N (defaultAdj n) (n - 1) (FlowMatrix.ofFlow f₀) 0 0
  have hno' : ¬ ∃ p, out.flow.IsAugmentingPath p :=
    mt out.flow.exists_augmentingPath_iff_resReachable.mp hno
  have hval := out.flow.value_eq_cutCapacity_reachableCut hno'
  exact ⟨(out.flow.isMaxFlow_iff_not_exists_augmentingPath hst).mpr hno',
    hcut ▸ out.flow.isMinCut_of_value_eq_cutCapacity (out.flow.reachableCut_isCut hno') hval,
    hcut ▸ hval, hcut, hphases, hk.trans (Nat.mul_le_mul_right _ hphases)⟩

/-- Compute a maximum flow on any finite network `N` starting from feasible flow `f₀`, via an
enumeration `e : V ≃ Fin n`. -/
def maxFlowFromFlow {V : Type*} [Fintype V] {n : ℕ} (e : V ≃ Fin n)
    (N : Network V) (f₀ : N.Flow) : N.Flow :=
  flowOfEquiv e (dinitzFromFlow (networkEquiv e N) (flowToEquiv e f₀)).flow

/-- Compute a maximum flow on any finite network `N` starting from the zero flow. -/
def maxFlowOn {V : Type*} [Fintype V] {n : ℕ} (e : V ≃ Fin n) (N : Network V) : N.Flow :=
  maxFlowFromFlow e N (Network.Flow.zero N)

theorem maxFlowFromFlow_isMaxFlow {V : Type*} [Fintype V] {n : ℕ} (e : V ≃ Fin n)
    {N : Network V} (hst : N.s ≠ N.t) (f₀ : N.Flow) :
    (maxFlowFromFlow e N f₀).IsMaxFlow := by
  have hst' : (networkEquiv e N).s ≠ (networkEquiv e N).t := fun h ↦ hst (e.injective h)
  exact flowOfEquiv_isMaxFlow e (dinitzFromFlow_correct hst' (flowToEquiv e f₀)).1

theorem maxFlowOn_isMaxFlow {V : Type*} [Fintype V] {n : ℕ} (e : V ≃ Fin n)
    {N : Network V} (hst : N.s ≠ N.t) :
    (maxFlowOn e N).IsMaxFlow :=
  maxFlowFromFlow_isMaxFlow e hst (Network.Flow.zero N)

end NetworkEquivAndDinitz

/-! ### Algorithm 1: `Compute Partition Size` (`main.tex`, lines 179–204) -/

section Algorithm1

/-- Binary-search loop maintaining `check lo = true` and `check hi = false` until `lo + 1 = hi`.
-/
def dichotomyLoop (check : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if check mid then dichotomyLoop check fuel mid hi
      else dichotomyLoop check fuel lo mid
    else lo

private theorem dichotomyLoop_spec (check : ℕ → Bool) :
    ∀ (fuel lo hi : ℕ),
      lo < hi → hi - lo ≤ fuel + 1 →
      check lo = true → check hi = false →
      let r := dichotomyLoop check fuel lo hi
      lo ≤ r ∧ r < hi ∧ check r = true ∧ check (r + 1) = false
  | 0, lo, hi, hlt, hfuel, hlo, hhi => by
    have heq : lo + 1 = hi := by omega
    simp only [dichotomyLoop]
    exact ⟨le_rfl, hlt, hlo, heq ▸ hhi⟩
  | fuel + 1, lo, hi, hlt, hfuel, hlo, hhi => by
    simp only [dichotomyLoop]
    by_cases hgap : lo + 1 < hi
    · simp only [hgap, ↓reduceIte]
      set mid := (lo + hi) / 2
      have hlo_mid : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      cases hmid : check mid with
      | true =>
        simp only [↓reduceIte]
        have ih := dichotomyLoop_spec check fuel mid hi hmid_hi (by omega) hmid hhi
        exact ⟨le_trans (le_of_lt hlo_mid) ih.1, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ih := dichotomyLoop_spec check fuel lo mid hlo_mid (by omega) hlo hmid
        exact ⟨ih.1, lt_trans ih.2.1 hmid_hi, ih.2.2.1, ih.2.2.2⟩
    · simp only [hgap, ↓reduceIte]
      have heq : lo + 1 = hi := by omega
      exact ⟨le_rfl, hlt, hlo, heq ▸ hhi⟩

variable {Node Zone Part : Type*} [Fintype Node] [Fintype Zone] [Fintype Part]
variable [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]

/-- **Algorithm 1 (`Compute Partition Size`, `main.tex`, lines 179–204)**: tests feasibility at
`s = 1` via Dinitz's algorithm and, if feasible, finds the exact maximum realizable partition size
`s*` by binary search on `[1, 1 + (∑ n, c_n) / ρ_N]`. -/
def Cluster.computePartitionSize (C : Cluster Node Zone Part) {n : ℕ}
    (e : Vertex Node Zone Part ≃ Fin n) : Option ℕ :=
  let target : ℤ := (C.rhoN * Fintype.card Part : ℤ)
  let feasible : ℕ → Bool := fun s ↦ decide (target ≤ (maxFlowOn e (C.flowNetwork s)).value)
  if !feasible 1 then
    none
  else
    let hi := 1 + (∑ nd : Node, C.cap nd) / C.rhoN
    some (dichotomyLoop feasible hi 1 hi)

/-- Correctness of **Algorithm 1 (`Compute Partition Size`)**: when `Part` is nonempty,
`computePartitionSize` returns `none` iff no assignment is realizable at `s = 1`, and returns
`some s*` iff `s*` is the exact optimal positive integer partition size. -/
theorem Cluster.computePartitionSize_correct (C : Cluster Node Zone Part) [Nonempty Part]
    {n : ℕ} (e : Vertex Node Zone Part ≃ Fin n) :
    (C.computePartitionSize e = none ↔ ¬ ∃ α : Part → Finset Node, C.IsRealizable 1 α) ∧
      (∀ s : ℕ, C.computePartitionSize e = some s → C.IsOptimalPartitionSize s) ∧
      ((∃ α : Part → Finset Node, C.IsRealizable 1 α) →
        ∃ s : ℕ, C.computePartitionSize e = some s ∧ C.IsOptimalPartitionSize s) := by
  let target : ℤ := (C.rhoN * Fintype.card Part : ℤ)
  let feasible : ℕ → Bool := fun s ↦ decide (target ≤ (maxFlowOn e (C.flowNetwork s)).value)
  have hfeas_iff : ∀ s : ℕ, 0 < s →
      (feasible s = true ↔ ∃ α : Part → Finset Node, C.IsRealizable s α) := by
    intro s hs
    have hmax : (maxFlowOn e (C.flowNetwork s)).IsMaxFlow :=
      maxFlowOn_isMaxFlow e (by simp)
    rw [C.exists_isRealizable_iff_exists_maxFlow hs]
    simp only [feasible, decide_eq_true_eq]
    constructor
    · intro hge
      have hle := C.flow_value_le (maxFlowOn e (C.flowNetwork s))
      exact ⟨maxFlowOn e (C.flowNetwork s), hmax, le_antisymm hle hge⟩
    · rintro ⟨f, _, hval⟩
      have hmaxf := hmax f
      rw [hval] at hmaxf
      exact hmaxf
  have hhi_false : feasible (1 + (∑ nd : Node, C.cap nd) / C.rhoN) = false := by
    cases h : feasible (1 + (∑ nd : Node, C.cap nd) / C.rhoN) with
    | false => rfl
    | true =>
      exact absurd ((hfeas_iff _ (Nat.add_pos_left Nat.one_pos _)).mp h)
        C.not_isRealizable_upper_bound
  have hnone : C.computePartitionSize e = none ↔ ¬ ∃ α, C.IsRealizable 1 α := by
    let hi := 1 + (∑ nd : Node, C.cap nd) / C.rhoN
    change (if !feasible 1 then none else some (dichotomyLoop feasible hi 1 hi)) = none ↔ _
    rw [← hfeas_iff 1 (by omega)]
    cases feasible 1 <;> simp
  have hsome_opt : ∀ s, C.computePartitionSize e = some s → C.IsOptimalPartitionSize s := by
    intro s hs
    let hi := 1 + (∑ nd : Node, C.cap nd) / C.rhoN
    change (if !feasible 1 then none else some (dichotomyLoop feasible hi 1 hi)) = some s at hs
    cases h1 : feasible 1 with
    | false => simp [h1] at hs
    | true =>
      simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
      have hhi_gt : 1 < hi := by
        by_contra hle
        have hhi_eq : hi = 1 := le_antisymm (not_lt.mp hle) (Nat.le_add_right 1 _)
        have : feasible 1 = false := hhi_eq ▸ hhi_false
        rw [h1] at this
        exact Bool.noConfusion this
      have hdich := dichotomyLoop_spec feasible hi 1 hi hhi_gt
        ((Nat.sub_le hi 1).trans (Nat.le_succ hi)) h1 hhi_false
      rw [hs] at hdich
      obtain ⟨h1s, _, hs_true, hs1_false⟩ := hdich
      have hs_pos : 0 < s := by omega
      have hs_real : ∃ α, C.IsRealizable s α := (hfeas_iff s hs_pos).mp hs_true
      rw [C.isOptimalPartitionSize_iff]
      refine ⟨hs_pos, hs_real, fun s' hs' ↦ ?_⟩
      by_contra hgt
      have hle' : s + 1 ≤ s' := by omega
      obtain ⟨α', hα'⟩ := hs'
      have hreal1 : ∃ α, C.IsRealizable (s + 1) α := ⟨α', C.isRealizable_of_le hle' hα'⟩
      have htrue1 : feasible (s + 1) = true := (hfeas_iff (s + 1) (by omega)).mpr hreal1
      rw [hs1_false] at htrue1
      exact Bool.noConfusion htrue1
  refine ⟨hnone, hsome_opt, fun hex ↦ ?_⟩
  cases hres : C.computePartitionSize e with
  | none => exact absurd hex (hnone.mp hres)
  | some s => exact ⟨s, rfl, hsome_opt s hres⟩

end Algorithm1

/-! ### Algorithm 2: `Compute Candidate Assignment` (`main.tex`, lines 223–230) -/

section Algorithm2

variable {Node Zone Part : Type*} [Fintype Node] [Fintype Zone] [Fintype Part]
variable [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]

/-- **Algorithm 2 (`Compute Candidate Assignment`, `main.tex`, lines 223–230)**: computes a maximum
flow `f̃` on `G_{|α'}`, embeds `f̃` into `G(s)`, and runs `dinitzFromFlow` on `G(s)` starting from
`f̃`. -/
def Cluster.computeCandidateFlow (C : Cluster Node Zone Part) {n : ℕ}
    (e : Vertex Node Zone Part ≃ Fin n) (s : ℕ) (α' : Part → Finset Node) :
    (C.flowNetwork s).Flow :=
  let fTilde := maxFlowOn e (C.restrictedNetwork s α')
  maxFlowFromFlow e (C.flowNetwork s) (C.embedRestrictedFlow α' fTilde)

/-- `computeCandidateFlow` always returns a maximum flow on `G(s)`. -/
theorem Cluster.computeCandidateFlow_isMaxFlow (C : Cluster Node Zone Part) {n : ℕ}
    (e : Vertex Node Zone Part ≃ Fin n) (s : ℕ) (α' : Part → Finset Node) :
    (C.computeCandidateFlow e s α').IsMaxFlow :=
  maxFlowFromFlow_isMaxFlow e (by simp) _

/-- Whenever a realizable assignment exists at `s > 0`, `computeCandidateFlow` returns a maximum
flow of full value `ρ_N · P`. -/
theorem Cluster.computeCandidateFlow_value (C : Cluster Node Zone Part) {n : ℕ}
    (e : Vertex Node Zone Part ≃ Fin n) {s : ℕ} (hs : 0 < s) (α' : Part → Finset Node)
    (hreal : ∃ α : Part → Finset Node, C.IsRealizable s α) :
    (C.computeCandidateFlow e s α').value = (C.rhoN * Fintype.card Part : ℤ) := by
  obtain ⟨g, _, hval⟩ := (C.exists_isRealizable_iff_exists_maxFlow hs).mp hreal
  have hmax := C.computeCandidateFlow_isMaxFlow e s α'
  exact le_antisymm (C.flow_value_le _) (hval ▸ hmax g)

end Algorithm2

/-! ### Algorithm 3: `(6N + 4)`-Round Bellman–Ford and `Minimize Transfer Load` -/

section Algorithm3

section BoundedBellmanFord

private theorem isResWalk_append_singleton {V : Type*} [Fintype V] {M : CostNetwork V ℤ}
    {f : M.Flow} {u w : V} :
    ∀ {as : List (ResArc V)} {b : ResArc V},
      f.IsResWalk u w (as ++ [b]) ↔ f.IsResWalk u b.src as ∧ 0 < f.resCap b ∧ b.dst = w
  | [], b => by
    simp only [List.nil_append, CostNetwork.Flow.IsResWalk, eq_comm]
  | a :: as, b => by
    simp only [List.cons_append, CostNetwork.Flow.IsResWalk, isResWalk_append_singleton]
    tauto

private theorem isResWalk_append_iff' {V : Type*} [Fintype V] {M : CostNetwork V ℤ}
    {f : M.Flow} {u v : V} :
    ∀ {as bs : List (ResArc V)},
      f.IsResWalk u v (as ++ bs) ↔ ∃ w, f.IsResWalk u w as ∧ f.IsResWalk w v bs
  | [], bs => by
    simp only [List.nil_append, CostNetwork.Flow.IsResWalk]
    exact ⟨fun h ↦ ⟨u, rfl, h⟩, fun ⟨_, hu, hb⟩ ↦ hu ▸ hb⟩
  | a :: as, bs => by
    simp only [List.cons_append, CostNetwork.Flow.IsResWalk] at *
    rw [isResWalk_append_iff']
    constructor
    · rintro ⟨hsrc, hpos, w, h1, h2⟩; exact ⟨w, ⟨hsrc, hpos, h1⟩, h2⟩
    · rintro ⟨w, ⟨hsrc, hpos, h1⟩, h2⟩; exact ⟨hsrc, hpos, w, h1, h2⟩

private theorem mem_allResArcs' {V : Type*} [Fintype V] {M : CostNetwork V ℤ} {vs : List V}
    {f : M.Flow} {a : ResArc V} :
    a ∈ CostNetwork.allResArcs M vs f ↔ a.src ∈ vs ∧ a.dst ∈ vs ∧ 0 < f.resCap a := by
  rcases a with ⟨u, v, b⟩
  cases b <;> simp [CostNetwork.allResArcs, CostNetwork.Flow.resCap, Nat.sub_pos_iff_lt]

private theorem foldl_inv' {α β : Type*} {P : β → Prop} {g : β → α → β} :
    ∀ (l : List α) {init : β}, P init → (∀ b, P b → ∀ a ∈ l, P (g b a)) →
      P (l.foldl g init)
  | [], _, hinit, _ => hinit
  | a :: rest, _, hinit, hg =>
    foldl_inv' rest (hg _ hinit a List.mem_cons_self)
      fun b hb x hx ↦ hg b hb x (List.mem_cons_of_mem a hx)

private theorem dpStep_foldl_le_init' {V : Type*} [DecidableEq V] (M : CostNetwork V ℤ)
    (prev : V → ℤ × List (ResArc V)) (v : V)
    (l : List (ResArc V)) (init : ℤ × List (ResArc V)) :
    (l.foldl
      (fun best a ↦
        if a.dst = v ∧ (prev a.src).1 + M.resCost a < best.1 then
          ((prev a.src).1 + M.resCost a, (prev a.src).2 ++ [a])
        else best)
      init).1 ≤ init.1 :=
  foldl_inv' (P := fun best : ℤ × List (ResArc V) ↦ best.1 ≤ init.1) l le_rfl
    fun _ hb _ _ ↦ by
      split_ifs with h
      · exact h.2.le.trans hb
      · exact hb

private theorem dpStep_foldl_le_of_mem' {V : Type*} [DecidableEq V] (M : CostNetwork V ℤ)
    (prev : V → ℤ × List (ResArc V)) {v : V} {a : ResArc V} (ha_dst : a.dst = v) :
    ∀ (l : List (ResArc V)) (init : ℤ × List (ResArc V)), a ∈ l →
      (l.foldl
        (fun best b ↦
          if b.dst = v ∧ (prev b.src).1 + M.resCost b < best.1 then
            ((prev b.src).1 + M.resCost b, (prev b.src).2 ++ [b])
          else best)
        init).1 ≤ (prev a.src).1 + M.resCost a
  | [], _, ha => by simp at ha
  | b :: bs, init, ha => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · refine (dpStep_foldl_le_init' M prev v bs _).trans ?_
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp fun hc ↦ h ⟨ha_dst, hc⟩
    · exact dpStep_foldl_le_of_mem' M prev ha_dst bs _ ha'

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem dpRelax_inv' {M : CostNetwork V ℤ} {arcs : List (ResArc V)} {f : M.Flow}
    (harcs : ∀ a ∈ arcs, 0 < f.resCap a) :
    ∀ (k : ℕ) (v : V),
      (∃ u, f.IsResWalk u v (CostNetwork.dpRelax M arcs k v).2) ∧
        M.walkCost (CostNetwork.dpRelax M arcs k v).2 = (CostNetwork.dpRelax M arcs k v).1 ∧
        (CostNetwork.dpRelax M arcs k v).2.length ≤ k
  | 0, v => ⟨⟨v, by simp [CostNetwork.dpRelax, CostNetwork.Flow.IsResWalk]⟩, rfl, le_rfl⟩
  | k + 1, v => by
    have ih := dpRelax_inv' harcs k
    have hstep : CostNetwork.dpRelax M arcs (k + 1) v =
        CostNetwork.dpStep M arcs (CostNetwork.dpRelax M arcs k) v :=
      congrFun (Function.iterate_succ_apply' (CostNetwork.dpStep M arcs) k (fun _ ↦ (0, []))) v
    rw [hstep]
    unfold CostNetwork.dpStep
    refine foldl_inv' (P := fun best : ℤ × List (ResArc V) ↦
        (∃ u, f.IsResWalk u v best.2) ∧ M.walkCost best.2 = best.1 ∧ best.2.length ≤ k + 1)
      arcs ?_ ?_
    · obtain ⟨⟨u, hw⟩, hc, hl⟩ := ih v
      exact ⟨⟨u, hw⟩, hc, Nat.le_succ_of_le hl⟩
    · intro best hbest a ha
      split_ifs with h
      · obtain ⟨hdst, _⟩ := h
        obtain ⟨⟨u, hw⟩, hc, hl⟩ := ih a.src
        refine ⟨⟨u, isResWalk_append_singleton.mpr ⟨hw, harcs a ha, hdst⟩⟩, ?_, ?_⟩
        · simp [hc]
        · simp only [List.length_append, List.length_singleton]
          exact Nat.succ_le_succ hl
      · exact hbest

private theorem dpRelax_le_walkCost' {M : CostNetwork V ℤ} {arcs : List (ResArc V)} {f : M.Flow}
    (harcs : ∀ a ∈ arcs, 0 < f.resCap a) (hall : ∀ a, 0 < f.resCap a → a ∈ arcs) :
    ∀ (k : ℕ) {u v : V} (l : List (ResArc V)),
      f.IsResWalk u v l → l.length ≤ k → (CostNetwork.dpRelax M arcs k v).1 ≤ M.walkCost l
  | 0, u, v, l, _, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    rfl
  | k + 1, u, v, l, hw, hlen => by
    rcases List.eq_nil_or_concat l with rfl | ⟨l₀, a, rfl⟩
    · have hk : ∀ m, (CostNetwork.dpRelax M arcs m v).1 ≤ 0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [CostNetwork.dpRelax, Function.iterate_succ_apply']
          exact (dpStep_foldl_le_init' M (CostNetwork.dpRelax M arcs m) v arcs _).trans ihm
      exact hk (k + 1)
    · rw [List.concat_eq_append] at hw hlen ⊢
      obtain ⟨hw₀, ha_pos, ha_dst⟩ := isResWalk_append_singleton.mp hw
      have hl₀ : l₀.length ≤ k := by simpa using hlen
      have ih := dpRelax_le_walkCost' harcs hall k l₀ hw₀ hl₀
      have hstep : (CostNetwork.dpRelax M arcs (k + 1) v).1 ≤
          (CostNetwork.dpRelax M arcs k a.src).1 + M.resCost a := by
        rw [CostNetwork.dpRelax, Function.iterate_succ_apply']
        exact dpStep_foldl_le_of_mem' M (CostNetwork.dpRelax M arcs k) ha_dst arcs _
          (hall a ha_pos)
      rw [CostNetwork.walkCost_append, CostNetwork.walkCost_cons, CostNetwork.walkCost_nil,
        add_zero]
      exact hstep.trans (add_le_add ih le_rfl)

private theorem splitAtDst_spec' {M : CostNetwork V ℤ} {f : M.Flow} {target u₀ v : V} :
    ∀ {arcs : List (ResArc V)},
      f.IsResWalk u₀ v arcs → u₀ ≠ target → (arcs.map ResArc.src ++ [v]).Nodup →
      target ∈ arcs.map ResArc.src ++ [v] →
        let q := CostNetwork.splitAtDst target arcs
        q.1 ≠ [] ∧ q.1 ++ q.2 = arcs ∧ f.IsResWalk u₀ target q.1 ∧
          f.IsResWalk target v q.2 ∧ target ∉ q.1.map ResArc.src
  | [], huv, hne, _, hmem => by
    simp only [CostNetwork.Flow.IsResWalk, List.map_nil, List.nil_append,
      List.mem_singleton] at huv hmem
    exact absurd (huv.trans hmem.symm) hne
  | b :: rest, ⟨hsrc, hpb, hrest⟩, hne, hnodup, hmem => by
    simp only [CostNetwork.splitAtDst]
    by_cases hbd : b.dst = target
    · simp only [hbd, ↓reduceIte]
      refine ⟨List.cons_ne_nil b [], rfl, ⟨hsrc, hpb, hbd⟩, hbd ▸ hrest, ?_⟩
      simp [hsrc, Ne.symm hne]
    · simp only [hbd, ↓reduceIte]
      simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_cons, hsrc]
        at hnodup hmem
      have ih := splitAtDst_spec' hrest hbd hnodup.2 (hmem.resolve_left (Ne.symm hne))
      dsimp only at ih ⊢
      refine ⟨List.cons_ne_nil b _, congrArg (b :: ·) ih.2.1, ⟨hsrc, hpb, ih.2.2.1⟩,
        ih.2.2.2.1, ?_⟩
      simp [hsrc, Ne.symm hne, ih.2.2.2.2]

private theorem extractSimpleCycleTo_none' {M : CostNetwork V ℤ} {f : M.Flow} {u v : V} :
    ∀ {arcs : List (ResArc V)},
      f.IsResWalk u v arcs → CostNetwork.extractSimpleCycleTo v arcs = none →
        (arcs.map ResArc.src ++ [v]).Nodup
  | [], _, _ => by simp
  | a :: rest, ⟨hsrc, _, hrest⟩, hres => by
    simp only [CostNetwork.extractSimpleCycleTo] at hres
    cases hex : CostNetwork.extractSimpleCycleTo v rest with
    | some r => rw [hex] at hres; cases hres
    | none =>
      rw [hex] at hres
      dsimp only at hres
      split_ifs at hres with hm
      · simpa [List.nodup_cons, hm] using extractSimpleCycleTo_none' hrest hex

private theorem extractSimpleCycleTo_some' {M : CostNetwork V ℤ} {f : M.Flow} {u v : V} :
    ∀ {arcs : List (ResArc V)} {r : CostNetwork.CycleSplit V},
      f.IsResWalk u v arcs → CostNetwork.extractSimpleCycleTo v arcs = some r →
        r.cyc ≠ [] ∧ r.pre ++ r.cyc ++ r.post = arcs ∧
          (∃ x, f.IsResWalk x x r.cyc ∧ (r.cyc.map ResArc.src).Nodup) ∧
          f.IsResWalk u v (r.pre ++ r.post) ∧ (r.pre ++ r.post).length < arcs.length
  | [], r, _, hres => by simp [CostNetwork.extractSimpleCycleTo] at hres
  | a :: rest, r, ⟨hsrc, hpa, hrest⟩, hres => by
    simp only [CostNetwork.extractSimpleCycleTo] at hres
    cases hex : CostNetwork.extractSimpleCycleTo v rest with
    | some r' =>
      rw [hex] at hres
      obtain ⟨rfl⟩ := Option.some.inj hres
      obtain ⟨hne', heq', ⟨x, hwx, hnd'⟩, hw', hlt'⟩ := extractSimpleCycleTo_some' hrest hex
      refine ⟨hne', by simp [← heq'], ⟨x, hwx, hnd'⟩, ⟨hsrc, hpa, hw'⟩, by simpa using hlt'⟩
    | none =>
      rw [hex] at hres
      dsimp only at hres
      have hnd_rest := extractSimpleCycleTo_none' hrest hex
      split_ifs at hres with hmem had
      · obtain ⟨rfl⟩ := Option.some.inj hres
        refine ⟨List.cons_ne_nil a [], rfl, ⟨a.src, ⟨rfl, hpa, had.symm⟩, by simp⟩, ?_, by simp⟩
        rwa [List.nil_append, ← hsrc, had]
      · obtain ⟨rfl⟩ := Option.some.inj hres
        obtain ⟨hq_ne, hq_eq, hw_q1, hw_q2, hnotin⟩ :=
          splitAtDst_spec' hrest (Ne.symm had) hnd_rest hmem
        rw [← hq_eq, List.map_append, List.append_assoc] at hnd_rest
        refine ⟨List.cons_ne_nil a _, by simp [hq_eq], ⟨a.src, ⟨rfl, hpa, hw_q1⟩,
          List.nodup_cons.mpr ⟨hnotin, (List.nodup_append.mp hnd_rest).1⟩⟩, hsrc ▸ hw_q2, ?_⟩
        have hlen := congrArg List.length hq_eq
        have hpos := List.length_pos_iff_ne_nil.mpr hq_ne
        simp only [List.nil_append, List.length_cons, List.length_append] at hlen ⊢
        omega

private theorem peelNegCycleAux_spec' (M : CostNetwork V ℤ) {f : M.Flow} {u v : V} {bound : ℤ}
    (hbound : ∀ w arcs, f.IsResWalk w v arcs → (arcs.map ResArc.src ++ [v]).Nodup →
      bound ≤ M.walkCost arcs) :
    ∀ (fuel : ℕ) {arcs : List (ResArc V)},
      arcs.length ≤ fuel → f.IsResWalk u v arcs → M.walkCost arcs < bound →
        let cyc := CostNetwork.peelNegCycleAux M v fuel arcs
        cyc ≠ [] ∧ (∃ x, f.IsResWalk x x cyc ∧ (cyc.map ResArc.src).Nodup) ∧ M.walkCost cyc < 0
  | 0, arcs, hlen, hw, hlt => by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact absurd hlt (not_lt.mpr (hbound u [] hw (by simp)))
  | fuel + 1, arcs, hlen, hw, hlt => by
    unfold CostNetwork.peelNegCycleAux
    cases h : CostNetwork.extractSimpleCycleTo v arcs with
    | none =>
      dsimp only
      exact absurd hlt (not_lt.mpr (hbound u arcs hw (extractSimpleCycleTo_none' hw h)))
    | some r =>
      dsimp only
      obtain ⟨hne, heq, ⟨x, hx, hnd⟩, hw', hlt_len⟩ := extractSimpleCycleTo_some' hw h
      split_ifs with hneg
      · exact ⟨hne, ⟨x, hx, hnd⟩, hneg⟩
      · have hsplit_cost : M.walkCost arcs = M.walkCost r.cyc + M.walkCost (r.pre ++ r.post) := by
          rw [← heq, CostNetwork.walkCost_append, CostNetwork.walkCost_append,
            CostNetwork.walkCost_append]
          abel
        have hge : 0 ≤ M.walkCost r.cyc := not_lt.mp hneg
        have hlt' : M.walkCost (r.pre ++ r.post) < bound := by omega
        exact peelNegCycleAux_spec' M hbound fuel (by omega) hw' hlt'

/-- General bounded-round Bellman–Ford negative-cycle / potential finder: runs `rounds` relaxation
steps instead of `|V| - 1`, valid whenever every simple residual path has length `≤ rounds`. -/
def findNegCycleOrPotentialWithRounds (M : CostNetwork V ℤ) (vs : List V) (rounds : ℕ)
    (f : M.Flow) : List (ResArc V) ⊕ (V → ℤ) :=
  let arcs := CostNetwork.allResArcs M vs f
  let d := CostNetwork.dpRelax M arcs rounds
  match arcs.find? fun a ↦ decide ((d a.src).1 + M.resCost a < (d a.dst).1) with
  | none => Sum.inr fun v ↦ (d v).1
  | some a => Sum.inl (CostNetwork.peelNegCycle M a.dst ((d a.src).2 ++ [a]))

theorem findNegCycleOrPotentialWithRounds_spec {M : CostNetwork V ℤ} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {rounds : ℕ} (f : M.Flow)
    (hsimple : ∀ u v arcs, f.IsResWalk u v arcs → (arcs.map ResArc.src ++ [v]).Nodup →
      arcs.length ≤ rounds) :
    match findNegCycleOrPotentialWithRounds M vs rounds f with
    | Sum.inl cyc => f.IsResCycle cyc ∧ M.walkCost cyc < 0
    | Sum.inr π => M.CompSlackness f π := by
  have harcs : ∀ a ∈ CostNetwork.allResArcs M vs f, 0 < f.resCap a := fun a ha ↦
    (mem_allResArcs'.mp ha).2.2
  have hall : ∀ a, 0 < f.resCap a → a ∈ CostNetwork.allResArcs M vs f := fun a ha ↦
    mem_allResArcs'.mpr ⟨hvs a.src, hvs a.dst, ha⟩
  unfold findNegCycleOrPotentialWithRounds
  dsimp only
  set arcs := CostNetwork.allResArcs M vs f
  set d := CostNetwork.dpRelax M arcs rounds
  cases hfind : arcs.find? (fun a ↦ decide ((d a.src).1 + M.resCost a < (d a.dst).1)) with
  | none =>
    dsimp only
    have hnone : ∀ a ∈ arcs, (d a.dst).1 ≤ (d a.src).1 + M.resCost a := fun a ha ↦
      not_lt.mp (by simpa only [decide_eq_true_eq] using List.find?_eq_none.mp hfind a ha)
    refine ⟨fun u v hlt ↦ ?_, fun u v hpos ↦ ?_⟩
    · have hle := hnone ⟨u, v, true⟩ (hall _ (by simp [CostNetwork.Flow.resCap]; omega))
      simp only [CostNetwork.resCost, ↓reduceIte] at hle
      dsimp only
      omega
    · have hle := hnone ⟨v, u, false⟩ (hall _ (by simpa [CostNetwork.Flow.resCap] using hpos))
      simp only [CostNetwork.resCost, Bool.false_eq_true, ↓reduceIte] at hle
      dsimp only
      omega
  | some a =>
    have ha_mem : a ∈ arcs := List.mem_of_find?_eq_some hfind
    have ha_lt : (d a.src).1 + M.resCost a < (d a.dst).1 := by
      simpa only [decide_eq_true_eq] using List.find?_some hfind
    obtain ⟨⟨u, hw_src⟩, hcost_src, _⟩ := dpRelax_inv' harcs rounds a.src
    have htrail : f.IsResWalk u a.dst ((d a.src).2 ++ [a]) :=
      isResWalk_append_singleton.mpr ⟨hw_src, harcs a ha_mem, rfl⟩
    have htrail_cost : M.walkCost ((d a.src).2 ++ [a]) < (d a.dst).1 := by
      rwa [CostNetwork.walkCost_append, CostNetwork.walkCost_cons, CostNetwork.walkCost_nil,
        add_zero, hcost_src]
    have hbound : ∀ w q, f.IsResWalk w a.dst q → (q.map ResArc.src ++ [a.dst]).Nodup →
        (d a.dst).1 ≤ M.walkCost q := fun w q hwq hnd ↦
      dpRelax_le_walkCost' harcs hall rounds q hwq (hsimple w a.dst q hwq hnd)
    obtain ⟨hne, ⟨x, hx, hnd⟩, hwc⟩ :=
      peelNegCycleAux_spec' M hbound _ le_rfl htrail htrail_cost
    obtain ⟨c, cs, hcyc⟩ := List.exists_cons_of_ne_nil hne
    dsimp only [CostNetwork.peelNegCycle]
    rw [hcyc] at hx hnd hwc ⊢
    exact ⟨⟨hx.1 ▸ hx, hnd⟩, hwc⟩

end BoundedBellmanFord

variable {Node Zone Part : Type*} [Fintype Node] [Fintype Zone] [Fintype Part]
variable [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]

/-- Number of Bellman–Ford relaxation rounds on `G_f` justified by the sharp repaired Proposition 4
bounds: `4N + 2` when `ρ_Z = ρ_N` and `6N + 4` in general (both `O(N)`, independent of `P` and
`Z`). -/
def Cluster.bellmanFordRounds (C : Cluster Node Zone Part) : ℕ :=
  if C.rhoZ = C.rhoN then 4 * Fintype.card Node + 2 else 6 * Fintype.card Node + 4

/-- Adapted `O(N)`-round Bellman–Ford negative-cycle / potential finder on `G_f`
(`main.tex`, Section 2.3, lines 323–334). -/
def Cluster.findNegCycleOrPotentialBounded (C : Cluster Node Zone Part) {s : ℕ}
    (α' : Part → Finset Node) (vs : List (Vertex Node Zone Part))
    (f : (C.flowNetwork s).Flow) :
    List (ResArc (Vertex Node Zone Part)) ⊕ (Vertex Node Zone Part → ℤ) :=
  findNegCycleOrPotentialWithRounds
    (CostNetwork.ofNetwork (C.flowNetwork s) (C.transferCost α') f.value) vs
    C.bellmanFordRounds (f.toCostFlow (C.transferCost α'))

/-- Soundness and completeness of the `O(N)`-round Bellman–Ford adaptation on `G_f` for any
full-value flow `f` (`f.value = ρ_N · P`). -/
theorem Cluster.findNegCycleOrPotentialBounded_spec (C : Cluster Node Zone Part) {s : ℕ}
    (α' : Part → Finset Node) {vs : List (Vertex Node Zone Part)} (hvs : ∀ v, v ∈ vs)
    {f : (C.flowNetwork s).Flow} (hval : f.value = (C.rhoN * Fintype.card Part : ℤ)) :
    match C.findNegCycleOrPotentialBounded α' vs f with
    | Sum.inl cyc => C.IsResidualSimpleCycle f cyc ∧ C.cycleWeight f α' cyc < 0
    | Sum.inr π =>
        (CostNetwork.ofNetwork (C.flowNetwork s) (C.transferCost α') f.value).CompSlackness
          (f.toCostFlow (C.transferCost α')) π := by
  have hsimple : ∀ u v arcs, (f.toCostFlow (C.transferCost α')).IsResWalk u v arcs →
      (arcs.map ResArc.src ++ [v]).Nodup → arcs.length ≤ C.bellmanFordRounds := by
    intro u v arcs hw hnd
    have hp : C.IsResidualSimplePath f u v arcs :=
      (C.isResidualSimplePath_iff f u v arcs).mpr
        ⟨(C.isResidualWalk_iff_toCostFlow f (C.transferCost α')).mpr hw, hnd⟩
    unfold Cluster.bellmanFordRounds
    split_ifs with heq
    · exact C.residualSimplePath_length_le_four_mul_add_two_of_eq heq hval hp
    · exact C.residualSimplePath_length_le_six_mul_add_four hval hp
  have hspec := findNegCycleOrPotentialWithRounds_spec hvs (f.toCostFlow (C.transferCost α'))
    hsimple
  unfold Cluster.findNegCycleOrPotentialBounded
  cases hres : findNegCycleOrPotentialWithRounds
      (CostNetwork.ofNetwork (C.flowNetwork s) (C.transferCost α') f.value) vs
      C.bellmanFordRounds (f.toCostFlow (C.transferCost α')) with
  | inr π =>
    rw [hres] at hspec
    exact hspec
  | inl cyc =>
    rw [hres] at hspec
    obtain ⟨hcyc', hcost⟩ := hspec
    have hcyc : C.IsResidualSimpleCycle f cyc :=
      (C.isResidualSimpleCycle_iff_toCostFlow f (C.transferCost α')).mpr hcyc'
    have hpos : ∀ a ∈ cyc, 0 < (f.toCostFlow (C.transferCost α')).resCap a :=
      fun a ha ↦ CostNetwork.Flow.pos_resCap_of_mem_isResCycle hcyc' ha
    have hcw := C.cycleWeight_eq_walkCost f α' hpos
    rw [C.transferCostNetwork_eq] at hcw
    exact ⟨hcyc, hcw.symm ▸ hcost⟩

/-- Iterative negative-cycle canceling loop using `C.findNegCycleOrPotentialBounded`. -/
def Cluster.minimizeTransferLoadLoop (C : Cluster Node Zone Part) {s : ℕ}
    (α' : Part → Finset Node) (vs : List (Vertex Node Zone Part)) :
    ℕ → (C.flowNetwork s).Flow → ℕ → TransferMinOutput C s
  | 0, f, count =>
    match C.findNegCycleOrPotentialBounded α' vs f with
    | Sum.inl _ => ⟨f, fun _ ↦ 0, count⟩
    | Sum.inr π => ⟨f, π, count⟩
  | fuel + 1, f, count =>
    match C.findNegCycleOrPotentialBounded α' vs f with
    | Sum.inr π => ⟨f, π, count⟩
    | Sum.inl cyc =>
      if hc : (f.toCostFlow (fun _ _ ↦ (0 : ℤ))).IsResCycle cyc then
        C.minimizeTransferLoadLoop α' vs fuel
          (C.pushCycle f cyc ((C.isResidualSimpleCycle_iff_toCostFlow f (fun _ _ ↦ 0)).mpr hc))
          (count + 1)
      else ⟨f, fun _ ↦ 0, count⟩

/-- **Algorithm 3 (`Minimize Transfer Load`, `main.tex`, lines 303–335)**: iteratively detects and
cancels negative cycles in `G_f` via `(6N + 4)`-round Bellman–Ford until none remain, terminating
in at most `d(f₀, α')` iterations. -/
def Cluster.minimizeTransferLoad (C : Cluster Node Zone Part) {s : ℕ}
    (α' : Part → Finset Node) (vs : List (Vertex Node Zone Part))
    (f₀ : (C.flowNetwork s).Flow) : TransferMinOutput C s :=
  C.minimizeTransferLoadLoop α' vs (C.flowDist f₀ α') f₀ 0

private theorem Cluster.minimizeTransferLoadLoop_spec (C : Cluster Node Zone Part) {s : ℕ}
    (α' : Part → Finset Node) {vs : List (Vertex Node Zone Part)} (hvs : ∀ v, v ∈ vs) :
    ∀ (fuel : ℕ) (f : (C.flowNetwork s).Flow) (count : ℕ),
      f.value = (C.rhoN * Fintype.card Part : ℤ) →
      C.flowDist f α' ≤ fuel →
      let out := C.minimizeTransferLoadLoop α' vs fuel f count
      out.flow.value = (C.rhoN * Fintype.card Part : ℤ) ∧
        out.flow.IsMaxFlow ∧
        (∀ g : (C.flowNetwork s).Flow, g.IsMaxFlow → C.flowDist out.flow α' ≤ C.flowDist g α') ∧
        (CostNetwork.ofNetwork (C.flowNetwork s) (C.transferCost α') out.flow.value).CompSlackness
          (out.flow.toCostFlow (C.transferCost α')) out.potential ∧
        out.cancellations + C.flowDist out.flow α' ≤ count + C.flowDist f α'
  | 0, f, count, hval, hfuel => by
    have hd0 : C.flowDist f α' = 0 := Nat.eq_zero_of_le_zero hfuel
    have hmax : f.IsMaxFlow := C.isMaxFlow_of_value_eq hval
    have hspec := C.findNegCycleOrPotentialBounded_spec α' hvs hval
    unfold Cluster.minimizeTransferLoadLoop
    cases hres : C.findNegCycleOrPotentialBounded α' vs f with
    | inl cyc =>
      rw [hres] at hspec
      obtain ⟨hcyc, hneg⟩ := hspec
      have hdiff := C.proposition_two f α' cyc hcyc
      omega
    | inr π =>
      rw [hres] at hspec
      dsimp only
      exact ⟨hval, hmax, fun g _ ↦ by omega, hspec, le_rfl⟩
  | fuel + 1, f, count, hval, hfuel => by
    have hmax : f.IsMaxFlow := C.isMaxFlow_of_value_eq hval
    have hspec := C.findNegCycleOrPotentialBounded_spec α' hvs hval
    cases hres : C.findNegCycleOrPotentialBounded α' vs f with
    | inr π =>
      rw [hres] at hspec
      have hout : C.minimizeTransferLoadLoop α' vs (fuel + 1) f count = ⟨f, π, count⟩ := by
        unfold Cluster.minimizeTransferLoadLoop
        rw [hres]
      dsimp only
      rw [hout]
      dsimp only
      have hmin : f.IsMinCostOfValue (C.transferCost α') :=
        (f.isMinCostOfValue_iff_exists_compSlackness (C.transferCost α')).mpr ⟨π, hspec⟩
      refine ⟨hval, hmax, fun g hg ↦ ?_, hspec, le_rfl⟩
      have hle_cost := hmin g (le_antisymm (hmax g) (hg f))
      have hdf := C.flowDist_eq_flowCost_add f α'
      have hdg := C.flowDist_eq_flowCost_add g α'
      omega
    | inl cyc =>
      rw [hres] at hspec
      obtain ⟨hcyc, hneg⟩ := hspec
      have hc' : (f.toCostFlow (fun _ _ ↦ (0 : ℤ))).IsResCycle cyc :=
        (C.isResidualSimpleCycle_iff_toCostFlow f (fun _ _ ↦ 0)).mp hcyc
      have hout : C.minimizeTransferLoadLoop α' vs (fuel + 1) f count =
          C.minimizeTransferLoadLoop α' vs fuel (C.pushCycle f cyc hcyc) (count + 1) := by
        conv_lhs => unfold Cluster.minimizeTransferLoadLoop
        rw [hres]
        simp only [hc', ↓reduceDIte]
      dsimp only
      rw [hout]
      have hdiff := C.proposition_two f α' cyc hcyc
      have hlt : C.flowDist (C.pushCycle f cyc hcyc) α' < C.flowDist f α' := by omega
      have hval' : (C.pushCycle f cyc hcyc).value = (C.rhoN * Fintype.card Part : ℤ) := by
        rw [C.pushCycle_value, hval]
      obtain ⟨hv, hm, hopt, hcs, hcnt⟩ :=
        C.minimizeTransferLoadLoop_spec α' hvs fuel (C.pushCycle f cyc hcyc) (count + 1)
          hval' (by omega)
      exact ⟨hv, hm, hopt, hcs, by omega⟩

/-- **Correctness and iteration bound of Algorithm 3 (`Minimize Transfer Load`)**: starting from
any full-value flow `f₀` in `G(s)` (`s > 0`), `minimizeTransferLoad` terminates in at most
`d(f₀, α')` negative-cycle cancellations (and hence at most `2 · ρ_N · P` whenever
`∀ p, #(α' p) = ρ_N`), returning a maximum flow `f*` that minimizes transfer distance `d(·, α')`
over all maximum flows and yields an assignment minimizing `assignmentDist · α'` over all
realizable assignments at size `s`. -/
theorem Cluster.minimizeTransferLoad_correct (C : Cluster Node Zone Part) {s : ℕ} (hs : 0 < s)
    (α' : Part → Finset Node) {vs : List (Vertex Node Zone Part)} (hvs : ∀ v, v ∈ vs)
    {f₀ : (C.flowNetwork s).Flow} (hval : f₀.value = (C.rhoN * Fintype.card Part : ℤ)) :
    let out := C.minimizeTransferLoad α' vs f₀
    out.flow.value = (C.rhoN * Fintype.card Part : ℤ) ∧
      out.flow.IsMaxFlow ∧
      C.IsRealizable s (C.assignmentOfFlow out.flow) ∧
      (∀ g : (C.flowNetwork s).Flow, g.IsMaxFlow → C.flowDist out.flow α' ≤ C.flowDist g α') ∧
      (∀ β : Part → Finset Node, C.IsRealizable s β →
        assignmentDist (C.assignmentOfFlow out.flow) α' ≤ assignmentDist β α') ∧
      (CostNetwork.ofNetwork (C.flowNetwork s) (C.transferCost α') out.flow.value).CompSlackness
        (out.flow.toCostFlow (C.transferCost α')) out.potential ∧
      out.cancellations ≤ C.flowDist f₀ α' := by
  obtain ⟨hv, hm, hopt, hcs, hcnt⟩ :=
    C.minimizeTransferLoadLoop_spec α' hvs (C.flowDist f₀ α') f₀ 0 hval le_rfl
  dsimp only [Cluster.minimizeTransferLoad]
  refine ⟨hv, hm, C.isRealizable_assignmentOfFlow hs hv, hopt, fun β hβ ↦ ?_, hcs, by omega⟩
  obtain ⟨g, hg_max, _, hg_match⟩ := (C.proposition_one hs β).mp hβ
  have hβ_eq : C.assignmentOfFlow g = β :=
    (C.matchesAssignment_iff_assignmentOfFlow_eq g β).mp hg_match
  calc assignmentDist (C.assignmentOfFlow (C.minimizeTransferLoadLoop α' vs
          (C.flowDist f₀ α') f₀ 0).flow) α'
      = C.flowDist (C.minimizeTransferLoadLoop α' vs (C.flowDist f₀ α') f₀ 0).flow α' :=
        (C.flowDist_eq_assignmentDist _ _).symm
    _ ≤ C.flowDist g α' := hopt g hg_max
    _ = assignmentDist β α' := by rw [C.flowDist_eq_assignmentDist, hβ_eq]

end Algorithm3

/-! ### Main Algorithm: `Compute Layout` (`main.tex`, lines 124–133) -/

section MainAlgorithm

variable {Node Zone Part : Type*} [Fintype Node] [Fintype Zone] [Fintype Part]
variable [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]

/-- **Main Algorithm (`Compute Layout`, `main.tex`, lines 124–133)**:
1. computes optimal partition size `s*` via `computePartitionSize`,
2. computes an initial maximum flow `f` on `G(s*)` via `computeCandidateFlow`,
3. minimizes transfer load via `minimizeTransferLoad` using `O(N)`-round Bellman–Ford, and
4. reconstructs the optimal assignment `α* = assignmentOfFlow f*`. -/
def Cluster.computeLayout (C : Cluster Node Zone Part) {n : ℕ}
    (e : Vertex Node Zone Part ≃ Fin n) (vs : List (Vertex Node Zone Part))
    (α' : Part → Finset Node) : Option (ℕ × (Part → Finset Node)) :=
  match C.computePartitionSize e with
  | none => none
  | some sStar =>
    let f := C.computeCandidateFlow e sStar α'
    let out := C.minimizeTransferLoad α' vs f
    some (sStar, C.assignmentOfFlow out.flow)

/-- **End-to-end correctness of `Compute Layout`**: when `Part` is nonempty and `vs` covers all
vertices of `G`:
* `computeLayout` returns `none` iff no positive integer partition size admits a realizable
  assignment;
* whenever it returns `some (s*, α*)`, `s*` is the exact optimal partition size, `α*` is realizable
  at `s*`, and `α*` minimizes `assignmentDist · α'` among all assignments realizable at `s*`. -/
theorem Cluster.computeLayout_correct (C : Cluster Node Zone Part) [Nonempty Part]
    {n : ℕ} (e : Vertex Node Zone Part ≃ Fin n)
    {vs : List (Vertex Node Zone Part)} (hvs : ∀ v, v ∈ vs)
    (α' : Part → Finset Node) :
    (C.computeLayout e vs α' = none ↔
      ¬ ∃ s : ℕ, 0 < s ∧ ∃ α : Part → Finset Node, C.IsRealizable s α) ∧
    (∀ sStar αStar, C.computeLayout e vs α' = some (sStar, αStar) →
      C.IsOptimalPartitionSize sStar ∧
        C.IsRealizable sStar αStar ∧
        ∀ β : Part → Finset Node, C.IsRealizable sStar β →
          assignmentDist αStar α' ≤ assignmentDist β α') := by
  obtain ⟨hnone1, hsome1, _⟩ := C.computePartitionSize_correct e
  have hfeas_iff : (∃ s : ℕ, 0 < s ∧ ∃ α : Part → Finset Node, C.IsRealizable s α) ↔
      (∃ α : Part → Finset Node, C.IsRealizable 1 α) := by
    constructor
    · rintro ⟨s, hs, α, hα⟩
      exact ⟨α, C.isRealizable_of_le hs hα⟩
    · rintro ⟨α, hα⟩
      exact ⟨1, by omega, α, hα⟩
  constructor
  · unfold Cluster.computeLayout
    rw [hfeas_iff, ← hnone1]
    cases C.computePartitionSize e <;> simp
  · intro sStar αStar hres
    unfold Cluster.computeLayout at hres
    cases hps : C.computePartitionSize e with
    | none => simp [hps] at hres
    | some s0 =>
      simp only [hps, Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have hopt : C.IsOptimalPartitionSize s0 := hsome1 s0 hps
      obtain ⟨hs_pos, hreal0, _⟩ := (C.isOptimalPartitionSize_iff s0).mp hopt
      have hval := C.computeCandidateFlow_value e hs_pos α' hreal0
      obtain ⟨_, _, hreal, _, hmin, _, _⟩ :=
        C.minimizeTransferLoad_correct hs_pos α' hvs hval
      exact ⟨hopt, hreal, hmin⟩

end MainAlgorithm

/-! ### Non-Degenerate Intended-Domain Non-Vacuity Witness (Figure 1 Topology) -/

section NonVacuityWitness

/-- Concrete 5-node, 2-zone, 4-partition Garage cluster matching the Figure 1 topology
(`main.tex`, lines 157–162: nodes `0, 1, 2` in zone `0`, nodes `3, 4` in zone `1`), with
`ρ_N = 3`, `ρ_Z = 2`, and heterogeneous capacities `[5, 6, 7, 8, 9]`. -/
def figureOneCluster : Cluster (Fin 5) (Fin 2) (Fin 4) where
  cap
    | 0 => 5
    | 1 => 6
    | 2 => 7
    | 3 => 8
    | 4 => 9
  zone
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 1
    | 4 => 1
  rhoN := 3
  rhoZ := 2
  one_le_rhoZ := by decide
  rhoZ_le_rhoN := by decide

/-- A realizable assignment on `figureOneCluster` at `s = 2`. -/
def figureOneAssignment : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1, 3}
  | 1 => {0, 2, 4}
  | 2 => {1, 2, 3}
  | 3 => {1, 3, 4}

/-- A distinct former assignment `α'` on `figureOneCluster` (also realizable at `s = 2`, at
distance `4` from `figureOneAssignment` via a swap of nodes `3` and `4` on partitions `0` and `1`).
-/
def figureOneFormerAssignment : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1, 4}
  | 1 => {0, 2, 3}
  | 2 => {1, 2, 3}
  | 3 => {1, 3, 4}

/-- Joint non-vacuity witness on a non-degenerate intended-domain Garage cluster (`N = 5`, `Z = 2`,
`P = 4`, `1 < ρ_Z = 2 < ρ_N = 3`, heterogeneous capacities, optimal partition size `s* = 2 > 1`):
jointly inhabits `IsOptimalPartitionSize`, Proposition 1 (full-value maximal flow), Proposition 2
and Proposition 3 (strictly improving negative cycle reducing transfer distance from `4` to `0`),
and the repaired Proposition 4 simple-path bound. -/
theorem garage_nonvacuity_witness :
    Function.Surjective figureOneCluster.zone ∧
    figureOneCluster.IsOptimalPartitionSize 2 ∧
    figureOneCluster.IsRealizable 2 figureOneAssignment ∧
    figureOneCluster.IsRealizable 2 figureOneFormerAssignment ∧
    assignmentDist figureOneAssignment figureOneFormerAssignment = 4 ∧
    (∃ f : (figureOneCluster.flowNetwork 2).Flow,
      f.IsMaxFlow ∧
      f.value = (figureOneCluster.rhoN * Fintype.card (Fin 4) : ℤ) ∧
      figureOneCluster.MatchesAssignment f figureOneAssignment ∧
      (∃ γ : List (ResArc (Vertex (Fin 5) (Fin 2) (Fin 4))),
        figureOneCluster.IsResidualSimpleCycle f γ ∧
        figureOneCluster.cycleWeight f figureOneFormerAssignment γ < 0) ∧
      (∀ u v arcs, figureOneCluster.IsResidualSimplePath f u v arcs →
        arcs.length ≤ 6 * Fintype.card (Fin 5) + 4)) := by
  have hsurj : Function.Surjective figureOneCluster.zone := fun z ↦ by
    fin_cases z
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
  have hreal : figureOneCluster.IsRealizable 2 figureOneAssignment := by
    rw [figureOneCluster.isRealizable_iff]
    refine ⟨fun p ↦ by fin_cases p <;> decide,
      fun p ↦ by fin_cases p <;> decide,
      fun n ↦ by fin_cases n <;> simp only [nodeLoad_eq_sum] <;> decide⟩
  have hreal' : figureOneCluster.IsRealizable 2 figureOneFormerAssignment := by
    rw [figureOneCluster.isRealizable_iff]
    refine ⟨fun p ↦ by fin_cases p <;> decide,
      fun p ↦ by fin_cases p <;> decide,
      fun n ↦ by fin_cases n <;> simp only [nodeLoad_eq_sum] <;> decide⟩
  have hopt : figureOneCluster.IsOptimalPartitionSize 2 := by
    rw [figureOneCluster.isOptimalPartitionSize_iff]
    refine ⟨by decide, ⟨figureOneAssignment, hreal⟩, fun s' ⟨α, hα⟩ ↦ ?_⟩
    by_contra hgt
    have hs3 : 3 ≤ s' := by omega
    have hdiv := ((figureOneCluster.isRealizable_iff_div (by omega : 0 < s') α).mp hα).2.2
    have hrep := ((figureOneCluster.isRealizable_iff s' α).mp hα).1
    have hsum_le : ∑ n : Fin 5, nodeLoad α n ≤ ∑ n : Fin 5, figureOneCluster.cap n / 3 :=
      Finset.sum_le_sum fun n _ ↦ (hdiv n).trans (Nat.div_le_div_left hs3 (by decide))
    have hloads : ∑ n : Fin 5, nodeLoad α n = 12 := by
      rw [sum_nodeLoad]
      simp [hrep, figureOneCluster]
    have hcaps : ∑ n : Fin 5, figureOneCluster.cap n / 3 = 10 := by decide
    omega
  have hdist : assignmentDist figureOneAssignment figureOneFormerAssignment = 4 := by
    rw [assignmentDist_eq_sum]
    decide
  obtain ⟨f, hmax, hval, hmatch⟩ := (figureOneCluster.proposition_one (by decide) _).mp hreal
  obtain ⟨f', hmax', _, hmatch'⟩ := (figureOneCluster.proposition_one (by decide) _).mp hreal'
  have hdf : figureOneCluster.flowDist f figureOneFormerAssignment = 4 := by
    have heq := (figureOneCluster.matchesAssignment_iff_assignmentOfFlow_eq f _).mp hmatch
    rw [figureOneCluster.flowDist_eq_assignmentDist, heq]
    exact hdist
  have hdf' : figureOneCluster.flowDist f' figureOneFormerAssignment = 0 := by
    have heq := (figureOneCluster.matchesAssignment_iff_assignmentOfFlow_eq f' _).mp hmatch'
    rw [figureOneCluster.flowDist_eq_assignmentDist, heq]
    exact assignmentDist_self _
  have hneg : ∃ γ, figureOneCluster.IsResidualSimpleCycle f γ ∧
      figureOneCluster.cycleWeight f figureOneFormerAssignment γ < 0 :=
    (figureOneCluster.proposition_three hmax figureOneFormerAssignment).mpr
      ⟨f', hmax', by omega⟩
  refine ⟨hsurj, hopt, hreal, hreal', hdist, f, hmax, hval, hmatch, hneg,
    fun u v arcs hp ↦ figureOneCluster.residualSimplePath_length_le_six_mul_add_four hval hp⟩

end NonVacuityWitness

end Papers.arxiv_2302_13798
