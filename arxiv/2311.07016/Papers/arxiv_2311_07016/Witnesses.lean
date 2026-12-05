module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Luo, Scott Sallinen, Matei Ripeanu,
   "Maximum Flow on Highly Dynamic Graphs", arXiv:2311.07016, https://arxiv.org/abs/2311.07016.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07016.AsyncProtocol
public import Papers.arxiv_2311_07016.GlobalRelabel

import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate Witnesses and Algorithm Disambiguation

This module provides concrete, non-degenerate intended-domain witnesses (on 3- and 4-vertex
networks) demonstrating joint satisfiability of the main structures and theorems in
`Papers.arxiv_2311_07016`:

- `Papers.arxiv_2311_07016.witness_vertexLocalInvariants_diamond`: 4-vertex diamond network
  with an internal cross-edge, witnessing `VertexLocalInvariants` and a maximum flow of value `5`.
- `Papers.arxiv_2311_07016.witness_disconnected_globalRelabelNeg`: 4-vertex network with a
  disconnected 2-vertex component carrying balanced `+2` / `-2` excess, witnessing
  `globalRelabelNeg = ⊤` on the disconnected component (`main.tex:258-260`).
- `Papers.arxiv_2311_07016.witness_async_dynamic_maxFlow`: concrete multi-step asynchronous
  dynamic execution on `Fin 3` exercising edge additions, an ignored sink-to-source edge,
  positive push/lift, a dynamic capacity decrease triggering forced reverse flow, negative-height
  lift and negative push, and FIFO message delivery to a quiescent maximum flow of value `1`.
- `Papers.arxiv_2311_07016.alg10_send_to_source_breaks_asyncInv`: 3-vertex witness showing
  that the printed `v.send(s, flow)` at `main.tex:459` breaks cross-vertex residual consistency
  when `m.SenderId ≠ s`, whereas sending to `m.SenderId` (`main.tex:252`) preserves `AsyncInv`.
- `Papers.arxiv_2311_07016.alg10_unguarded_zero_height_breaks_asyncInv`: 3-vertex witness
  showing that resetting `v.HeightPos = 0` on `v.Excess < 0` without guarding `v.Type == Normal`
  (`main.tex:463-464`) breaks Invariant 2a at the source after an outgoing capacity decrease.
-/

public section

namespace Papers.arxiv_2311_07016

open Cslib.Algorithms.Lean.MaxFlow

section DiamondWitness

/-- Four-vertex diamond network (`s = 0`, `t = 3`, normal vertices `1, 2`) with capacities
`(0,1) ↦ 3`, `(0,2) ↦ 2`, `(1,2) ↦ 1`, `(1,3) ↦ 2`, `(2,3) ↦ 3`. -/
def diamondNetwork : Network (Fin 4) where
  cap u v :=
    match u.val, v.val with
    | 0, 1 => 3
    | 0, 2 => 2
    | 1, 2 => 1
    | 1, 3 => 2
    | 2, 3 => 3
    | _, _ => 0
  s := 0
  t := 3

/-- Skew-symmetric maximum flow of value `5` on `diamondNetwork` utilizing the internal cross-edge
`(1, 2)`. -/
def diamondPreflow : DynamicPreflow diamondNetwork where
  toFun u v :=
    match u.val, v.val with
    | 0, 1 => 3
    | 1, 0 => -3
    | 0, 2 => 2
    | 2, 0 => -2
    | 1, 2 => 1
    | 2, 1 => -1
    | 1, 3 => 2
    | 3, 1 => -2
    | 2, 3 => 3
    | 3, 2 => -3
    | _, _ => 0
  skew_symm u v := by
    fin_cases u <;> fin_cases v <;> decide

/-- Valid positive height labeling `[4, 2, 1, 0]` for `diamondPreflow`. -/
def diamondHeight : Fin 4 → ℕ∞
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0

/-- **Non-Degenerate Joint Witness for Section 4.1 (`VertexLocalInvariants` and Max Flow)**:
`diamondPreflow` and `diamondHeight` jointly satisfy `VertexLocalInvariants` on the 4-vertex
diamond network, yielding a `Cslib` maximum flow of value `5`. -/
theorem witness_vertexLocalInvariants_diamond :
    ∃ H : VertexLocalInvariants diamondPreflow diamondHeight,
      (diamondPreflow.toFlow H.invar1a H.invar1b).IsMaxFlow ∧
        (diamondPreflow.toFlow H.invar1a H.invar1b).value = 5 := by
  have h1a : Invariant1a diamondPreflow := by
    refine invariant1a_iff.mpr fun u v => ?_
    rw [DynamicPreflow.resCap_eq]
    fin_cases u <;> fin_cases v <;> decide
  have h1b : Invariant1b diamondPreflow := by
    refine invariant1b_iff.mpr fun v hv => ?_
    rw [DynamicPreflow.excess_eq_sum_in]
    fin_cases v
    · exact absurd rfl hv.ne_source
    · decide
    · decide
    · exact absurd rfl hv.ne_sink
  have h2a : Invariant2a diamondNetwork diamondHeight := by
    refine invariant2a_iff.mpr ⟨rfl, ?_⟩
    simp [diamondNetwork, diamondHeight]
  have h2b : Invariant2b diamondPreflow diamondHeight := by
    refine invariant2b_iff.mpr fun v w hpos => ?_
    rw [DynamicPreflow.resCap_eq] at hpos
    fin_cases v <;> fin_cases w <;>
      first | (exfalso; exact absurd hpos (by decide)) | decide
  have H : VertexLocalInvariants diamondPreflow diamondHeight := ⟨h1a, h1b, h2a, h2b⟩
  refine ⟨H, isMaxFlow_of_vertexLocalInvariants H, ?_⟩
  rw [diamondPreflow.value_toFlow_eq_excess_sink h1a h1b (by decide),
    DynamicPreflow.excess_eq_sum_in]
  decide

end DiamondWitness

section DisconnectedWitness

/-- Four-vertex network (`s = 0`, `t = 1`) containing an isolated 2-vertex component `{2, 3}`
connected by edge `(2, 3)` of capacity `2`. -/
def disconnectedNetwork : Network (Fin 4) where
  cap u v := if u = 2 ∧ v = 3 then 2 else 0
  s := 0
  t := 1

/-- Dynamic preflow on `disconnectedNetwork` sending `2` units across `(2, 3)`, giving balanced
excesses `e(2) = -2` and `e(3) = +2` inside the disconnected component `{2, 3}`. -/
def disconnectedPreflow : DynamicPreflow disconnectedNetwork where
  toFun u v := if u = 2 ∧ v = 3 then 2 else if u = 3 ∧ v = 2 then -2 else 0
  skew_symm u v := by
    fin_cases u <;> fin_cases v <;> decide

/-- **Non-Degenerate Witness for Disconnected Subgraphs & Global Relabeling (`main.tex:258-260`)**:
In the disconnected component `C = {2, 3}` of `disconnectedNetwork`, total excess vanishes,
positive excess (`2` at vertex `3`) equals negative excess (`2` at vertex `2`), vertex `3`
residually reaches vertex `2` inside `C`, and `globalRelabelNeg` assigns `⊤` (`∞`) to both
vertices `2` and `3`. -/
theorem witness_disconnected_globalRelabelNeg :
    let C : Finset (Fin 4) := {2, 3}
    Invariant1a disconnectedPreflow ∧
      disconnectedPreflow.excess 3 = 2 ∧
      disconnectedPreflow.excess 2 = -2 ∧
      (∑ v ∈ C, disconnectedPreflow.excess v = 0) ∧
      ResReachableIn disconnectedPreflow C 3 2 ∧
      globalRelabelNeg disconnectedPreflow 2 = ⊤ ∧
      globalRelabelNeg disconnectedPreflow 3 = ⊤ := by
  let C : Finset (Fin 4) := {2, 3}
  have h1a : Invariant1a disconnectedPreflow := by
    refine invariant1a_iff.mpr fun u v => ?_
    rw [DynamicPreflow.resCap_eq]
    fin_cases u <;> fin_cases v <;> decide
  have he3 : disconnectedPreflow.excess 3 = 2 := by
    rw [DynamicPreflow.excess_eq_sum_in]; decide
  have he2 : disconnectedPreflow.excess 2 = -2 := by
    rw [DynamicPreflow.excess_eq_sum_in]; decide
  have hdisc : ∀ u ∈ C, ∀ w ∉ C, disconnectedPreflow u w = 0 := by
    intro u hu w hw
    fin_cases u <;> fin_cases w <;> simp_all [C, disconnectedPreflow]
  have hsum := (sum_excess_eq_zero_of_disconnected disconnectedPreflow C hdisc).1
  have hreach : ResReachableIn disconnectedPreflow C 3 2 := by
    refine resReachableIn_single (by decide) (by decide) ?_
    rw [DynamicPreflow.resCap_eq]; decide
  have hnoIn : ∀ u ∉ C, ∀ v ∈ C, disconnectedPreflow.resCap u v ≤ 0 := by
    intro u hu v hv
    rw [DynamicPreflow.resCap_eq]
    fin_cases u <;> fin_cases v <;> simp_all [C, disconnectedNetwork, disconnectedPreflow]
  have htop2 : globalRelabelNeg disconnectedPreflow 2 = ⊤ :=
    globalRelabelNeg_eq_top_of_disconnected disconnectedPreflow C
      (by decide) (by decide) hnoIn (by decide)
  have htop3 : globalRelabelNeg disconnectedPreflow 3 = ⊤ :=
    globalRelabelNeg_eq_top_of_disconnected disconnectedPreflow C
      (by decide) (by decide) hnoIn (by decide)
  exact ⟨h1a, he3, he2, hsum, hreach, htop2, htop3⟩

end DisconnectedWitness

section AsyncDynamicWitness

private theorem execReceiveMessage_terminal_eq {V : Type*} [DecidableEq V]
    (cfg : AsyncConfig V) (w v : V)
    (hres : 0 ≤ ((execDeliverHead cfg w v).verts v).resCapIn w)
    (hpush : execPush (execDeliverHead cfg w v) v w = execDeliverHead cfg w v)
    (hnn : ((execDeliverHead cfg w v).verts v).vType ≠ .normal) :
    execReceiveMessage cfg w v = execDeliverHead cfg w v := by
  rw [execReceiveMessage_eq, execForceReturn_of_nonneg _ v w hres,
    execRestoreHeight_nonnormal _ v w (by rwa [hpush]), hpush,
    execZeroHeightIfDeficit_of_not _ v (fun h => hnn h.1)]

/-- Helper: verify equality of two `AsyncConfig (Fin 3)` values componentwise. -/
private theorem asyncConfig3_eq_of_all {c₁ c₂ : AsyncConfig (Fin 3)}
    (h : c₁.s = c₂.s ∧ c₁.t = c₂.t ∧
      (∀ u v, c₁.cap u v = c₂.cap u v) ∧
      (∀ v, (c₁.verts v).vType = (c₂.verts v).vType) ∧
      (∀ v, (c₁.verts v).excess = (c₂.verts v).excess) ∧
      (∀ v, (c₁.verts v).heightPos = (c₂.verts v).heightPos) ∧
      (∀ v, (c₁.verts v).heightNeg = (c₂.verts v).heightNeg) ∧
      (∀ v w, (c₁.verts v).resCapOut w = (c₂.verts v).resCapOut w) ∧
      (∀ v w, (c₁.verts v).nbrHeightPos w = (c₂.verts v).nbrHeightPos w) ∧
      (∀ v w, (c₁.verts v).nbrHeightNeg w = (c₂.verts v).nbrHeightNeg w) ∧
      (∀ v w, (c₁.verts v).resCapIn w = (c₂.verts v).resCapIn w))
    (hq : ∀ u v, c₁.queues u v = c₂.queues u v) : c₁ = c₂ := by
  obtain ⟨hs, ht, hcap, hvt, hexc, hhp, hhn, hrco, hnp, hnn, hrci⟩ := h
  refine AsyncConfig.ext hs ht (funext fun u => funext fun v => hcap u v) ?_
    (funext fun u => funext fun v => hq u v)
  funext v
  exact VertexState.ext (hvt v) (hexc v) (hhp v) (hhn v)
    (funext (hrco v)) (funext (hnp v)) (funext (hnn v)) (funext (hrci v))

/-- Compact lookup helper on `Fin 3`. -/
private def fn3 {α : Type*} (a0 a1 a2 : α) : Fin 3 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2

/-- Phase 1 trace (`c0` through `c6`): edge additions `(0,1):2`, `(1,2):2`, ignored `(2,0):5`,
source push `0 → 1`, and delivery of the two messages at `1`. -/
private def dynC0 : AsyncConfig (Fin 3) := AsyncConfig.initConfig (0 : Fin 3) 2 0
private def dynC1 : AsyncConfig (Fin 3) := execEdgeChanged dynC0 0 1 2
private def dynC2 : AsyncConfig (Fin 3) := execEdgeChanged dynC1 1 2 2
private def dynC3 : AsyncConfig (Fin 3) := execEdgeChanged dynC2 2 0 5
private def dynC4 : AsyncConfig (Fin 3) := execSendFlow dynC3 0 1 2
private def dynC5 : AsyncConfig (Fin 3) := (execDeliverHead dynC4 0 1).broadcastHeights 1
private def dynC6 : AsyncConfig (Fin 3) := (execDeliverHead dynC5 0 1).broadcastHeights 1

/-- Flat normal form of `dynC6` keeping closure depth small for fast kernel reduction. -/
private def dynC6Flat : AsyncConfig (Fin 3) where
  s := 0
  t := 2
  cap u v := match u.val, v.val with | 0, 1 => 2 | 1, 2 => 2 | 2, 0 => 5 | _, _ => 0
  verts := fn3
    ⟨.source, 0, 3, 0, fn3 0 0 0, fn3 3 0 0, fn3 0 0 3, fn3 0 2 0⟩
    ⟨.normal, 2, 0, 0, fn3 2 0 2, fn3 3 0 0, fn3 0 0 3, fn3 0 0 0⟩
    ⟨.sink, 0, 0, 3, fn3 0 0 0, fn3 3 0 0, fn3 0 0 3, fn3 0 0 0⟩
  queues u v :=
    match u.val, v.val with
    | 1, 0 => [⟨1, .flow 0, 0, 0⟩, ⟨1, .flow 0, 0, 0⟩]
    | 1, 2 => [⟨1, .capOffset 2, 0, 0⟩, ⟨1, .flow 0, 0, 0⟩, ⟨1, .flow 0, 0, 0⟩]
    | _, _ => []

private theorem dynC6_eq_flat : dynC6 = dynC6Flat :=
  asyncConfig3_eq_of_all (by decide) (fun u v => by fin_cases u <;> fin_cases v <;> rfl)

/-- Phase 2 trace starting from `dynC6Flat`: positive lift at `1`, push `1 → 2`, dynamic capacity
decrease on `(0,1)` from `2` to `1`, delivery at `1` triggering forced reverse flow and height-0
reset, negative-height lift at `1`, and negative-excess push `1 → 2`. -/
private def dynC7 : AsyncConfig (Fin 3) :=
  (dynC6Flat.updateVert 1 { dynC6Flat.verts 1 with heightPos := 1 }).broadcastHeights 1
private def dynC8 : AsyncConfig (Fin 3) := execSendFlow dynC7 1 2 2
private def dynC9 : AsyncConfig (Fin 3) := execEdgeChanged dynC8 0 1 1
private def dynC10 : AsyncConfig (Fin 3) :=
  let c := (execForceReturn (execDeliverHead dynC9 0 1) 1 0).broadcastHeights 1
  (c.updateVert 1 { c.verts 1 with heightPos := 0 }).broadcastHeights 1
private def dynC11 : AsyncConfig (Fin 3) :=
  (dynC10.updateVert 1 { dynC10.verts 1 with heightNeg := 4 }).broadcastHeights 1
private def dynC12 : AsyncConfig (Fin 3) := execSendFlow dynC11 1 2 (-1)

/-- Flat normal form of `dynC12`. -/
private def dynC12Flat : AsyncConfig (Fin 3) where
  s := 0
  t := 2
  cap u v := match u.val, v.val with | 0, 1 => 1 | 1, 2 => 2 | 2, 0 => 5 | _, _ => 0
  verts := fn3
    ⟨.source, -1, 3, 0, fn3 0 (-1) 0, fn3 3 0 0, fn3 0 0 3, fn3 0 2 0⟩
    ⟨.normal, 0, 0, 4, fn3 1 0 1, fn3 3 0 0, fn3 0 0 3, fn3 0 0 1⟩
    ⟨.sink, 0, 0, 3, fn3 0 0 0, fn3 3 0 0, fn3 0 0 3, fn3 0 0 0⟩
  queues u v :=
    match u.val, v.val with
    | 1, 0 => [⟨1, .flow 0, 0, 0⟩, ⟨1, .flow 0, 0, 0⟩, ⟨1, .flow 0, 1, 0⟩, ⟨1, .flow 1, 1, 0⟩,
        ⟨1, .flow 0, 1, 0⟩, ⟨1, .flow 0, 0, 0⟩, ⟨1, .flow 0, 0, 4⟩]
    | 1, 2 => [⟨1, .capOffset 2, 0, 0⟩, ⟨1, .flow 0, 0, 0⟩, ⟨1, .flow 0, 0, 0⟩,
        ⟨1, .flow 0, 1, 0⟩, ⟨1, .flow 2, 1, 0⟩, ⟨1, .flow 0, 1, 0⟩, ⟨1, .flow 0, 0, 0⟩,
        ⟨1, .flow 0, 0, 4⟩, ⟨1, .flow (-1), 0, 4⟩]
    | _, _ => []

private theorem dynC12_eq_flat : dynC12 = dynC12Flat :=
  asyncConfig3_eq_of_all (by decide) (fun u v => by fin_cases u <;> fin_cases v <;> rfl)

/-- Flat normal form after draining the 7 messages on channel `(1, 0)`. -/
private def dynC13Flat : AsyncConfig (Fin 3) where
  s := 0
  t := 2
  cap u v := match u.val, v.val with | 0, 1 => 1 | 1, 2 => 2 | 2, 0 => 5 | _, _ => 0
  verts := fn3
    ⟨.source, 0, 3, 0, fn3 0 0 0, fn3 3 0 0, fn3 0 4 3, fn3 0 1 0⟩
    ⟨.normal, 0, 0, 4, fn3 1 0 1, fn3 3 0 0, fn3 0 0 3, fn3 0 0 1⟩
    ⟨.sink, 0, 0, 3, fn3 0 0 0, fn3 3 0 0, fn3 0 0 3, fn3 0 0 0⟩
  queues u v :=
    match u.val, v.val with
    | 1, 2 => [⟨1, .capOffset 2, 0, 0⟩, ⟨1, .flow 0, 0, 0⟩, ⟨1, .flow 0, 0, 0⟩,
        ⟨1, .flow 0, 1, 0⟩, ⟨1, .flow 2, 1, 0⟩, ⟨1, .flow 0, 1, 0⟩, ⟨1, .flow 0, 0, 0⟩,
        ⟨1, .flow 0, 0, 4⟩, ⟨1, .flow (-1), 0, 4⟩]
    | _, _ => []

private theorem dynC13_eq_flat :
    (fun c => execDeliverHead c 1 0)^[7] dynC12Flat = dynC13Flat :=
  asyncConfig3_eq_of_all (by decide) (fun u v => by fin_cases u <;> fin_cases v <;> rfl)

/-- Final quiescent configuration after draining the 9 messages on channel `(1, 2)`. -/
private def dynFinalFlat : AsyncConfig (Fin 3) where
  s := 0
  t := 2
  cap u v := match u.val, v.val with | 0, 1 => 1 | 1, 2 => 2 | 2, 0 => 5 | _, _ => 0
  verts := fn3
    ⟨.source, 0, 3, 0, fn3 0 0 0, fn3 3 0 0, fn3 0 4 3, fn3 0 1 0⟩
    ⟨.normal, 0, 0, 4, fn3 1 0 1, fn3 3 0 0, fn3 0 0 3, fn3 0 0 1⟩
    ⟨.sink, 1, 0, 3, fn3 0 1 0, fn3 3 0 0, fn3 0 4 3, fn3 0 1 0⟩
  queues _ _ := []

private theorem dynFinal_eq_flat :
    (fun c => execDeliverHead c 1 2)^[9] dynC13Flat = dynFinalFlat :=
  asyncConfig3_eq_of_all (by decide) (fun u v => by fin_cases u <;> fin_cases v <;> rfl)

private theorem step_c3_c4 : AsyncStep dynC3 dynC4 := by
  have h : execPush dynC3 0 1 = dynC4 := by
    rw [execPush_pos_eq dynC3 0 1 (by decide) (by decide)]; rfl
  exact h ▸ .push dynC3 0 1

private theorem step_c4_c5 : AsyncStep dynC4 dynC5 := by
  have h : execReceiveMessage dynC4 0 1 = dynC5 := by
    rw [execReceiveMessage_eq, execForceReturn_of_nonneg _ 1 0 (by decide)]
    have hp : execPush (execDeliverHead dynC4 0 1) 1 0 = execDeliverHead dynC4 0 1 :=
      execPush_noop _ 1 0 (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide))
    rw [execRestoreHeight_normal_noop _ 1 0 hp rfl
      (fun h => by exfalso; exact absurd h (by decide)) (fun _ => by decide),
      execZeroHeightIfDeficit_of_not _ 1 (by decide)]
    rfl
  exact h ▸ .receiveMessage dynC4 0 1

private theorem step_c5_c6 : AsyncStep dynC5 dynC6 := by
  have h : execReceiveMessage dynC5 0 1 = dynC6 := by
    rw [execReceiveMessage_eq, execForceReturn_of_nonneg _ 1 0 (by decide)]
    have hp : execPush (execDeliverHead dynC5 0 1) 1 0 = execDeliverHead dynC5 0 1 :=
      execPush_noop _ 1 0 (fun _ => by decide)
        (fun h => by exfalso; exact absurd h (by decide))
    rw [execRestoreHeight_normal_noop _ 1 0 hp rfl (fun _ => by decide)
      (fun h => by exfalso; exact absurd h (by decide)),
      execZeroHeightIfDeficit_of_not _ 1 (by decide)]
    rfl
  exact h ▸ .receiveMessage dynC5 0 1

private theorem step_c6_c7 : AsyncStep dynC6Flat dynC7 := by
  have hinf : (Finset.univ.filter (fun w => 0 < (dynC6Flat.verts 1).resCapOut w)).inf
      (dynC6Flat.verts 1).nbrHeightPos = 0 := by
    refine le_antisymm ?_ zero_le
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ (2 : Fin 3), by decide⟩)
  have h : execLiftPos dynC6Flat 1 = dynC7 := by
    rw [execLiftPos_eq dynC6Flat 1 0 rfl (by decide) hinf]
    have h01 : (0 : ℕ∞) + 1 = 1 := zero_add 1
    rw [h01]; rfl
  exact h ▸ .liftPos dynC6Flat 1

private theorem step_c7_c8 : AsyncStep dynC7 dynC8 := by
  have h : execPush dynC7 1 2 = dynC8 := by
    rw [execPush_pos_eq dynC7 1 2 (by decide) (by decide)]; rfl
  exact h ▸ .push dynC7 1 2

private theorem step_c9_c10 : AsyncStep dynC9 dynC10 := by
  have h : execReceiveMessage dynC9 0 1 = dynC10 := by
    rw [execReceiveMessage_eq]
    let c2 := execForceReturn (execDeliverHead dynC9 0 1) 1 0
    have hp : execPush c2 1 0 = c2 :=
      execPush_noop c2 1 0 (fun h => by exfalso; exact absurd h (by decide))
        (fun _ => by decide)
    change execZeroHeightIfDeficit (execRestoreHeight c2 1 0) 1 = dynC10
    rw [execRestoreHeight_normal_noop c2 1 0 hp rfl (fun _ => by decide)
      (fun h => by exfalso; exact absurd h (by decide)),
      execZeroHeightIfDeficit_of_cond _ 1 rfl (by decide)]
    rfl
  exact h ▸ .receiveMessage dynC9 0 1

private theorem step_c10_c11 : AsyncStep dynC10 dynC11 := by
  have hinf : (Finset.univ.filter (fun w => 0 < (dynC10.verts 1).resCapIn w)).inf
      (dynC10.verts 1).nbrHeightNeg = 3 := by
    refine le_antisymm ?_ ?_
    · exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ 2, by decide⟩)
    · refine Finset.le_inf fun w hw => ?_
      have hrc : 0 < (dynC10.verts 1).resCapIn w := (Finset.mem_filter.mp hw).2
      fin_cases w
      · exfalso; exact absurd hrc (by decide)
      · exfalso; exact absurd hrc (by decide)
      · exact le_rfl
  have h : execLiftNeg dynC10 1 = dynC11 := by
    rw [execLiftNeg_eq dynC10 1 3 rfl (by decide) hinf]
    have h31 : (3 : ℕ∞) + 1 = (4 : ℕ∞) := by norm_cast
    rw [h31]; rfl
  exact h ▸ .liftNeg dynC10 1

private theorem step_c11_c12 : AsyncStep dynC11 dynC12 := by
  have h : execPush dynC11 1 2 = dynC12 := by
    rw [execPush_neg_eq dynC11 1 2 (by decide) (by decide)]; rfl
  exact h ▸ .push dynC11 1 2

private theorem drain10_step (cfg : AsyncConfig (Fin 3))
    (hres : 0 ≤ ((execDeliverHead cfg 1 0).verts 0).resCapIn 1)
    (hpos : 0 < ((execDeliverHead cfg 1 0).verts 0).excess →
      ¬ ((execDeliverHead cfg 1 0).verts 0).nbrHeightPos 1 <
        ((execDeliverHead cfg 1 0).verts 0).heightPos)
    (hneg : ((execDeliverHead cfg 1 0).verts 0).excess < 0 →
      ¬ ((execDeliverHead cfg 1 0).verts 0).nbrHeightNeg 1 <
        ((execDeliverHead cfg 1 0).verts 0).heightNeg)
    (hnn : ((execDeliverHead cfg 1 0).verts 0).vType ≠ .normal) :
    AsyncStep cfg (execDeliverHead cfg 1 0) := by
  have h : execReceiveMessage cfg 1 0 = execDeliverHead cfg 1 0 :=
    execReceiveMessage_terminal_eq cfg 1 0 hres (execPush_noop _ 0 1 hpos hneg) hnn
  exact h ▸ .receiveMessage cfg 1 0

private theorem drain12_step (cfg : AsyncConfig (Fin 3))
    (hres : 0 ≤ ((execDeliverHead cfg 1 2).verts 2).resCapIn 1)
    (hpos : 0 < ((execDeliverHead cfg 1 2).verts 2).excess →
      ¬ ((execDeliverHead cfg 1 2).verts 2).nbrHeightPos 1 <
        ((execDeliverHead cfg 1 2).verts 2).heightPos)
    (hneg : ((execDeliverHead cfg 1 2).verts 2).excess < 0 →
      ¬ ((execDeliverHead cfg 1 2).verts 2).nbrHeightNeg 1 <
        ((execDeliverHead cfg 1 2).verts 2).heightNeg)
    (hnn : ((execDeliverHead cfg 1 2).verts 2).vType ≠ .normal) :
    AsyncStep cfg (execDeliverHead cfg 1 2) := by
  have h : execReceiveMessage cfg 1 2 = execDeliverHead cfg 1 2 :=
    execReceiveMessage_terminal_eq cfg 1 2 hres (execPush_noop _ 2 1 hpos hneg) hnn
  exact h ▸ .receiveMessage cfg 1 2

private theorem reach_c0_c8 : AsyncReachable dynC0 dynC8 := by
  have r1 : AsyncReachable dynC0 dynC1 := AsyncReachable.single (.edgeChanged dynC0 0 1 2)
  have r2 : AsyncReachable dynC0 dynC2 := r1.tail (.edgeChanged dynC1 1 2 2)
  have r3 : AsyncReachable dynC0 dynC3 := r2.tail (.edgeChanged dynC2 2 0 5)
  have r4 : AsyncReachable dynC0 dynC4 := r3.tail step_c3_c4
  have r5 : AsyncReachable dynC0 dynC5 := r4.tail step_c4_c5
  have r6 : AsyncReachable dynC0 dynC6Flat := dynC6_eq_flat ▸ r5.tail step_c5_c6
  have r7 : AsyncReachable dynC0 dynC7 := r6.tail step_c6_c7
  exact r7.tail step_c7_c8

/-- **Non-Degenerate End-to-End Witness for `AsyncReachable`, `IsQuiescent`, and
`quiescent_isMaxFlow`** (`main.tex:235-240,397,468`):
Starting from the empty 3-vertex graph `initConfig 0 2 0`, a concrete asynchronous execution
performs dynamic edge additions (`(0, 1)` cap `2`, `(1, 2)` cap `2`, plus an ignored sink-to-source
edge `(2, 0)` cap `5`), positive push/lift, a dynamic capacity decrease on `(0, 1)` from `2` to
`1` triggering forced reverse flow (`execForceReturn`), negative-height lift (`execLiftNeg`) and
negative-excess push (`execPush`), and FIFO message delivery, terminating in a quiescent
configuration whose extracted flow is a certified `Cslib` maximum flow of value `1` on the
updated dynamic network. -/
theorem witness_async_dynamic_maxFlow :
    ∃ (cfg : AsyncConfig (Fin 3))
      (hreach : AsyncReachable (AsyncConfig.initConfig (0 : Fin 3) 2 0) cfg)
      (hQ : IsQuiescent cfg),
      let hInv := asyncInv_reachable (asyncInv_init (by decide) 0) hreach
      cfg.cap 0 1 = 1 ∧ cfg.cap 1 2 = 2 ∧ cfg.cap 2 0 = 5 ∧
        (cfg.toFlow hInv hQ).IsMaxFlow ∧
        (cfg.toFlow hInv hQ).value = 1 := by
  have hreach12 : AsyncReachable dynC0 dynC12Flat := by
    have r9 : AsyncReachable dynC0 dynC9 := reach_c0_c8.tail (.edgeChanged dynC8 0 1 1)
    have r10 : AsyncReachable dynC0 dynC10 := r9.tail step_c9_c10
    have r11 : AsyncReachable dynC0 dynC11 := r10.tail step_c10_c11
    exact dynC12_eq_flat ▸ r11.tail step_c11_c12
  have hreach13 : AsyncReachable dynC12Flat dynC13Flat := by
    let d10 := fun c : AsyncConfig (Fin 3) => execDeliverHead c 1 0
    have s1 : AsyncStep dynC12Flat (d10 dynC12Flat) :=
      drain10_step dynC12Flat (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun _ => by decide) (by decide)
    have s2 : AsyncStep (d10 dynC12Flat) (d10^[2] dynC12Flat) :=
      drain10_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun _ => by decide) (by decide)
    have s3 : AsyncStep (d10^[2] dynC12Flat) (d10^[3] dynC12Flat) :=
      drain10_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun _ => by decide) (by decide)
    have s4 : AsyncStep (d10^[3] dynC12Flat) (d10^[4] dynC12Flat) :=
      drain10_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s5 : AsyncStep (d10^[4] dynC12Flat) (d10^[5] dynC12Flat) :=
      drain10_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s6 : AsyncStep (d10^[5] dynC12Flat) (d10^[6] dynC12Flat) :=
      drain10_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s7 : AsyncStep (d10^[6] dynC12Flat) (d10^[7] dynC12Flat) :=
      drain10_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    exact dynC13_eq_flat ▸
      ((((((AsyncReachable.single s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail s7
  have hreachF : AsyncReachable dynC13Flat dynFinalFlat := by
    let d12 := fun c : AsyncConfig (Fin 3) => execDeliverHead c 1 2
    have s1 : AsyncStep dynC13Flat (d12 dynC13Flat) :=
      drain12_step dynC13Flat (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s2 : AsyncStep (d12 dynC13Flat) (d12^[2] dynC13Flat) :=
      drain12_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s3 : AsyncStep (d12^[2] dynC13Flat) (d12^[3] dynC13Flat) :=
      drain12_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s4 : AsyncStep (d12^[3] dynC13Flat) (d12^[4] dynC13Flat) :=
      drain12_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s5 : AsyncStep (d12^[4] dynC13Flat) (d12^[5] dynC13Flat) :=
      drain12_step _ (by decide) (fun _ => by decide)
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s6 : AsyncStep (d12^[5] dynC13Flat) (d12^[6] dynC13Flat) :=
      drain12_step _ (by decide) (fun _ => by decide)
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s7 : AsyncStep (d12^[6] dynC13Flat) (d12^[7] dynC13Flat) :=
      drain12_step _ (by decide) (fun _ => by decide)
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s8 : AsyncStep (d12^[7] dynC13Flat) (d12^[8] dynC13Flat) :=
      drain12_step _ (by decide) (fun _ => by decide)
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s9 : AsyncStep (d12^[8] dynC13Flat) (d12^[9] dynC13Flat) :=
      drain12_step _ (by decide) (fun _ => by decide)
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    exact dynFinal_eq_flat ▸
      ((((((((AsyncReachable.single s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail
        s7).tail s8).tail s9
  have hreach : AsyncReachable (AsyncConfig.initConfig (0 : Fin 3) 2 0) dynFinalFlat :=
    (hreach12.trans hreach13).trans hreachF
  have hQ : IsQuiescent dynFinalFlat := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v; fin_cases u <;> fin_cases v <;> rfl
    · intro u v; fin_cases u <;> fin_cases v <;> decide
    · intro v hv
      fin_cases v
      · exfalso; exact absurd hv (by decide)
      · decide
      · exfalso; exact absurd hv (by decide)
    · intro v w hpos
      fin_cases v <;> fin_cases w <;>
        first | (exfalso; exact absurd hpos (by decide)) | decide
  refine ⟨dynFinalFlat, hreach, hQ, by decide, by decide, by decide, ?_, ?_⟩
  · exact (quiescent_isMaxFlow (by decide) 0 hreach hQ).1
  · rw [AsyncConfig.value_toFlow_eq_excess_sink]
    rfl

end AsyncDynamicWitness

section Algorithm10Disambiguation

/-- Variant of `execForceReturn` implementing the literal printed pseudocode line
`v.send(s, flow)` at `main.tex:459` (sending forced reverse flow to the source `cfg.s` instead
of the sender `w = m.SenderId`, while updating `v.resCapOut[w]` and `v.resCapIn[w]`). -/
def execForceReturnLiteralSource {V : Type*} [DecidableEq V] (cfg : AsyncConfig V)
    (v w : V) : AsyncConfig V :=
  let r := (cfg.verts v).resCapIn w
  if r < 0 then
    let flow := -r
    let st := cfg.verts v
    let st' : VertexState V :=
      { st with
        excess := st.excess - flow
        resCapOut := Function.update st.resCapOut w (st.resCapOut w - flow)
        resCapIn := Function.update st.resCapIn w (st.resCapIn w + flow) }
    (cfg.updateVert v st').sendMsg v cfg.s (.flow flow)
  else cfg

/-- **Algorithm 10 Forced-Return Target Witness (`main.tex:252,459`)**:
On a 3-vertex network (`s = 0`, normal `1`, `t = 2`), after sending `2` units along `(1, 2)` and
decreasing `cap(1, 2)` from `2` to `1` (`m.SenderId = 1 ≠ s`), delivering the capacity-offset
message at `v = 2` produces `2.resCapIn[1] = -1 < 0`. Executing `execForceReturn` to
`m.SenderId = 1` (matching prose `main.tex:252`) preserves `AsyncInv`, whereas the printed
`v.send(s, flow)` at `main.tex:459` breaks `AsyncInv` (specifically cross-vertex residual
capacity consistency on `(1, 2)`). -/
theorem alg10_send_to_source_breaks_asyncInv :
    ∃ cfg : AsyncConfig (Fin 3),
      AsyncInv cfg ∧
      (cfg.verts 2).resCapIn 1 < 0 ∧
      AsyncInv (execForceReturn cfg 2 1) ∧
      ¬ AsyncInv (execForceReturnLiteralSource cfg 2 1) := by
  let cA := execEdgeChanged dynC8 1 2 1
  let d12 := fun c : AsyncConfig (Fin 3) => execDeliverHead c 1 2
  let cfg := d12^[6] cA
  have hInv8 : AsyncInv dynC8 := asyncInv_reachable (asyncInv_init (by decide) 0) reach_c0_c8
  have hInvA : AsyncInv cA := asyncInv_step hInv8 (.edgeChanged dynC8 1 2 1)
  have hInv5 : AsyncInv (d12^[5] cA) := by
    have s1 : AsyncStep cA (d12 cA) :=
      drain12_step cA (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s2 : AsyncStep (d12 cA) (d12^[2] cA) :=
      drain12_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s3 : AsyncStep (d12^[2] cA) (d12^[3] cA) :=
      drain12_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s4 : AsyncStep (d12^[3] cA) (d12^[4] cA) :=
      drain12_step _ (by decide) (fun h => by exfalso; exact absurd h (by decide))
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    have s5 : AsyncStep (d12^[4] cA) (d12^[5] cA) :=
      drain12_step _ (by decide) (fun _ => by decide)
        (fun h => by exfalso; exact absurd h (by decide)) (by decide)
    exact asyncInv_reachable hInvA
      (((((AsyncReachable.single s1).tail s2).tail s3).tail s4).tail s5)
  have hInvCfg : AsyncInv cfg := execDeliverHead_preserves_asyncInv hInv5 1 2
  have hInvGood : AsyncInv (execForceReturn cfg 2 1) := by
    have hstep : execReceiveMessage (d12^[5] cA) 1 2 = execForceReturn cfg 2 1 := by
      rw [execReceiveMessage_eq]
      have hcfg : execDeliverHead (d12^[5] cA) 1 2 = cfg := rfl
      rw [hcfg]
      have hpush : execPush (execForceReturn cfg 2 1) 2 1 = execForceReturn cfg 2 1 :=
        execPush_noop _ 2 1 (fun _ => by decide)
          (fun h => by exfalso; exact absurd h (by decide))
      rw [execRestoreHeight_nonnormal _ 2 1 (by rw [hpush]; decide), hpush,
        execZeroHeightIfDeficit_of_not _ 2 (by decide)]
    exact hstep ▸ asyncInv_step hInv5 (.receiveMessage (d12^[5] cA) 1 2)
  refine ⟨cfg, hInvCfg, by decide, hInvGood, ?_⟩
  intro hBad
  have hcross := hBad.cross_resCap 1 2 (by decide)
  rw [AsyncConfig.inFlightCap_eq, AsyncConfig.inFlightFlow_eq,
    AsyncConfig.inFlightFlow_eq] at hcross
  exact absurd hcross (by decide)

/-- Variant of `execZeroHeightIfDeficit` implementing the literal printed pseudocode lines
`if v.Excess < 0 and v.HeightPos > 0: v.HeightPos = 0` at `main.tex:463-464` without guarding
`v.Type == Normal`. -/
def execZeroHeightIfDeficitUnguarded {V : Type*} [DecidableEq V] (cfg : AsyncConfig V)
    (v : V) : AsyncConfig V :=
  let st := cfg.verts v
  if st.excess < 0 ∧ 0 < st.heightPos then
    cfg.updateVert v { st with heightPos := 0 }
  else cfg

/-- **Algorithm 10 Source-Height-Reset Guard Witness (`main.tex:417-418,463-464`)**:
After adding edge `(s, 1)` with capacity `2`, pushing `2` units from `s = 0` to `1`, and
decreasing `cap(s, 1)` to `1`, the source `s = 0` reaches a valid `AsyncInv` configuration with
`s.excess = -1 < 0` and `s.heightPos = 3 > 0`. Guarding the deficit height reset with
`v.vType = .normal` (`execZeroHeightIfDeficit`, consistent with fixed terminal heights at
`main.tex:166,230,358,493`) preserves `AsyncInv`, whereas the unguarded literal lines
`main.tex:463-464` (`execZeroHeightIfDeficitUnguarded`) set `s.heightPos = 0`, violating
Invariant 2a (`h(s) ≥ |V|`) and `AsyncInv`. -/
theorem alg10_unguarded_zero_height_breaks_asyncInv :
    ∃ cfg : AsyncConfig (Fin 3),
      AsyncReachable (AsyncConfig.initConfig 0 2 0) cfg ∧
      AsyncInv cfg ∧
      (cfg.verts 0).excess < 0 ∧
      0 < (cfg.verts 0).heightPos ∧
      AsyncInv (execZeroHeightIfDeficit cfg 0) ∧
      ¬ AsyncInv (execZeroHeightIfDeficitUnguarded cfg 0) := by
  let c0 : AsyncConfig (Fin 3) := AsyncConfig.initConfig 0 2 0
  let c1 := execEdgeChanged c0 0 1 2
  let c2 := execPush c1 0 1
  let c3 := execEdgeChanged c2 0 1 1
  have hreach : AsyncReachable c0 c3 :=
    ((AsyncReachable.single (.edgeChanged c0 0 1 2)).tail (.push c1 0 1)).tail
      (.edgeChanged c2 0 1 1)
  have hInv3 : AsyncInv c3 := asyncInv_reachable (asyncInv_init (by decide) 0) hreach
  have hGood : execZeroHeightIfDeficit c3 0 = c3 :=
    execZeroHeightIfDeficit_of_not c3 0 (by decide)
  refine ⟨c3, hreach, hInv3, by decide, by decide, hGood.symm ▸ hInv3, ?_⟩
  intro hBad
  have hsrc := hBad.source_heightPos
  exact absurd hsrc (by decide)

end Algorithm10Disambiguation

end Papers.arxiv_2311_07016
