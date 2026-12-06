module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Webster, "The Recursive Arrival
   Problem", arXiv:2310.01004, https://arxiv.org/abs/2310.01004, DOI:
   https://doi.org/10.4204/EPTCS.390.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01004.CompSwitchingFlow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 1b): Recursive Switching Flows, Run-Like Flows, and Lemma 4.1

Formalizes recursive switching flows `ℛ` (`IsRecSwitchingFlow`), completed-component sets `K_X`,
call-pending component sets `J_X`, pending/completed call graphs `C^Pen_X` and `C^Com_X`, the
Figure 3 example (`fig:non-term`), run-like recursive switching flows `𝒳` (`IsRunLikeRSF`), and
**Lemma 4.1** (`lem:unique-inc-rsf`, `unique_inc_rsf`) of `arXiv:2310.01004`.
-/

public section

namespace Papers.arxiv_2310_01004

open PaperLib

private theorem rsf_indicator_eq {V : Type*} [DecidableEq V] (a b : V) :
    SwitchGraph.indicator a b = if a = b then 1 else 0 := rfl

universe u

namespace RecArrivalGraph

section Flows

variable {k : ℕ} (G : RecArrivalGraph.{u} k)

/-! ### 4. Recursive Switching Flows `ℛ`, Pending/Completed Call Graphs, and Run-Like Flows `𝒳` -/

/-- Completed component set `K_X = {i ∈ [k] | d^i_X ∈ Ex_i}` (`local-rec-arrival.tex:186`). -/
noncomputable def completeComps (X : G.RecFlow) : Finset (Fin k) :=
  Finset.univ.filter fun l => (G.currVertex l (X l)).IsExit

/-- Call-pending component set `J_X = {i ∈ [k] | d^i_X ∈ Call_i}` (`local-rec-arrival.tex:223`). -/
noncomputable def pendingComps (X : G.RecFlow) : Finset (Fin k) :=
  Finset.univ.filter fun l => (G.currVertex l (X l)).IsCall

theorem mem_completeComps_iff {X : G.RecFlow} {l : Fin k} :
    l ∈ G.completeComps X ↔ (G.currVertex l (X l)).IsExit :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ l))

theorem mem_pendingComps_iff {X : G.RecFlow} {l : Fin k} :
    l ∈ G.pendingComps X ↔ (G.currVertex l (X l)).IsCall :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ l))

theorem disjoint_pendingComps_completeComps (X : G.RecFlow) :
    Disjoint (G.pendingComps X) (G.completeComps X) := by
  rw [Finset.disjoint_left]
  intro l hp hc
  exact CompVertex.not_isExit_of_isCall (G.mem_pendingComps_iff.mp hp)
    (G.mem_completeComps_iff.mp hc)

/-- A **recursive switching flow** `X = (x¹, …, xᵏ) ∈ ℛ` (`local-rec-arrival.tex:187-195`): every
`x^l` is a component switching flow, and every positive box edge `f = ((b, o_{Y_l(b)}), (b, d)) ∈
F_{b, l}` agrees with the complete current exit vertex `d^{Y_l(b)}_X = d ∈ Ex_{Y_l(b)}`. -/
structure IsRecSwitchingFlow (X : G.RecFlow) : Prop where
  /-- Each coordinate vector `x^l` is a component switching flow on `G^l`. -/
  comp : ∀ l : Fin k, G.IsCompSwitchingFlow l (X l)
  /-- Consistency across box calls (`local-rec-arrival.tex:192-194`): if `x^l_f > 0` for
  `f = ((b, o), (b, d)) ∈ F_{b, l}`, then `Y_l(b) ∈ K_X` with `d^{Y_l(b)}_X = d`. -/
  boxConsistent : ∀ (l : Fin k) (b : G.Box l) (d : G.ExitNode (G.boxLabel l b)),
    0 < X l (.callPort b, .retPort b d) →
      G.currVertex (G.boxLabel l b) (X (G.boxLabel l b)) = .node d.1

theorem zeroFlow_isRecSwitchingFlow : G.IsRecSwitchingFlow G.zeroFlow where
  comp l := ⟨G.entryVertex l, G.zeroCompFlow_isCompSwitchingFlowTo l⟩
  boxConsistent _ _ _ hp := (lt_irrefl 0 hp).elim

theorem IsRecSwitchingFlow.mem_completeComps_of_boxPos {G : RecArrivalGraph.{u} k} {X : G.RecFlow}
    (hX : G.IsRecSwitchingFlow X) {l : Fin k} {b : G.Box l} {f : G.Vertex l × G.Vertex l}
    (hf : f ∈ G.boxEdges l b) (hp : 0 < X l f) :
    G.boxLabel l b ∈ G.completeComps X := by
  obtain ⟨d, rfl⟩ := G.mem_boxEdges_iff.mp hf
  rw [G.mem_completeComps_iff, hX.boxConsistent l b d hp]
  exact d.2

theorem IsRecSwitchingFlow.mem_completeComps_of_cc_pos {G : RecArrivalGraph.{u} k} {X : G.RecFlow}
    (hX : G.IsRecSwitchingFlow X) {l : Fin k} (hcc : 0 < G.completedCallCount X l) :
    l ∈ G.completeComps X := by
  obtain ⟨i, b, rfl, f, hf, hp⟩ := G.completedCallCount_pos_iff.mp hcc
  exact hX.mem_completeComps_of_boxPos hf hp

/-- Functional successor of the pending-call graph `C^Pen_X = ([k], E^Pen_X)`
(`local-rec-arrival.tex:223`). -/
@[expose] noncomputable def pendingNext (X : G.RecFlow) (i : Fin k) : Option (Fin k) :=
  match G.currVertex i (X i) with
  | .callPort b => some (G.boxLabel i b)
  | _ => none

theorem pendingNext_apply (X : G.RecFlow) (i : Fin k) :
    G.pendingNext X i = match G.currVertex i (X i) with
      | .callPort b => some (G.boxLabel i b)
      | _ => none := rfl

/-- Edge relation `(i, j) ∈ E^Pen_X` of the pending-call graph `C^Pen_X`
(`local-rec-arrival.tex:223`). -/
@[expose] def pendingEdge (X : G.RecFlow) (i j : Fin k) : Prop :=
  G.pendingNext X i = some j

theorem pendingEdge_iff (X : G.RecFlow) (i j : Fin k) :
    G.pendingEdge X i j ↔ G.pendingNext X i = some j := Iff.rfl

/-- Edge relation `(i, j) ∈ E^Com_X` of the completed-call graph `C^Com_X`
(`local-rec-arrival.tex:224`). -/
@[expose] def completedEdge (X : G.RecFlow) (i j : Fin k) : Prop :=
  ∃ b : G.Box i, G.boxLabel i b = j ∧ ∃ f ∈ G.boxEdges i b, 0 < X i f

theorem completedEdge_iff (X : G.RecFlow) (i j : Fin k) :
    G.completedEdge X i j ↔
      ∃ b : G.Box i, G.boxLabel i b = j ∧ ∃ f ∈ G.boxEdges i b, 0 < X i f := Iff.rfl

/-- Combined call-dependency edge relation `E^Pen_X ∪ E^Com_X` (`local-rec-arrival.tex:279-280`). -/
@[expose] def callDepEdge (X : G.RecFlow) (i j : Fin k) : Prop :=
  G.pendingEdge X i j ∨ G.completedEdge X i j

theorem callDepEdge_iff (X : G.RecFlow) (i j : Fin k) :
    G.callDepEdge X i j ↔ G.pendingEdge X i j ∨ G.completedEdge X i j := Iff.rfl

theorem pendingNext_isSome_iff {X : G.RecFlow} {i : Fin k} :
    (G.pendingNext X i).isSome = true ↔ i ∈ G.pendingComps X := by
  rw [mem_pendingComps_iff]
  unfold pendingNext
  cases G.currVertex i (X i) <;> simp only [Option.isSome_none, Option.isSome_some,
    CompVertex.isCall_callPort, CompVertex.not_isCall_node, CompVertex.not_isCall_retPort,
      Bool.false_eq_true]

theorem IsRecSwitchingFlow.mem_completeComps_of_completedEdge {G : RecArrivalGraph.{u} k}
    {X : G.RecFlow} (hX : G.IsRecSwitchingFlow X) {i j : Fin k} (h : G.completedEdge X i j) :
    j ∈ G.completeComps X := by
  obtain ⟨b, rfl, f, hf, hp⟩ := h
  exact hX.mem_completeComps_of_boxPos hf hp

theorem completedCallCount_pos_iff_exists_completedEdge {X : G.RecFlow} {j : Fin k} :
    0 < G.completedCallCount X j ↔ ∃ i : Fin k, G.completedEdge X i j :=
  G.completedCallCount_pos_iff

/-- A valid pending-call ordering `j : Fin (r + 1) → Fin k` (`r = |J_X|`,
`local-rec-arrival.tex:270-272`): `j 0 = 0` (component `1`), `j 0, …, j (r - 1)` enumerates `J_X`
injectively, and `E^Pen_X = {(j_m, j_{m+1}) | m < r}`. -/
@[expose] def IsPendingChain [NeZero k] (X : G.RecFlow) {r : ℕ} (j : Fin (r + 1) → Fin k) : Prop :=
  r = (G.pendingComps X).card ∧
    j 0 = 0 ∧
    Function.Injective (fun m : Fin r => j m.castSucc) ∧
    (∀ l : Fin k, l ∈ G.pendingComps X ↔ ∃ m : Fin r, j m.castSucc = l) ∧
    ∀ a b : Fin k, G.pendingEdge X a b ↔ ∃ m : Fin r, a = j m.castSucc ∧ b = j m.succ

theorem IsPendingChain.step_eq {G : RecArrivalGraph.{u} k} [NeZero k] {X : G.RecFlow} {r : ℕ}
    {j : Fin (r + 1) → Fin k} (hj : G.IsPendingChain X j) (m : Fin r) :
    G.pendingNext X (j m.castSucc) = some (j m.succ) :=
  (hj.2.2.2.2 _ _).mpr ⟨m, rfl, rfl⟩

theorem IsPendingChain.iter_eq {G : RecArrivalGraph.{u} k} [NeZero k] {X : G.RecFlow} {r : ℕ}
    {j : Fin (r + 1) → Fin k} (hj : G.IsPendingChain X j) (n : ℕ) (hn : n ≤ r) :
    FuncDigraph.iter (G.pendingNext X) n 0 = some (j ⟨n, by omega⟩) := by
  induction n with
  | zero => simp only [FuncDigraph.iter_zero, ← hj.2.1]; rfl
  | succ n ih =>
    rw [FuncDigraph.iter_succ, ih (by omega), Option.bind_some]
    exact hj.step_eq ⟨n, by omega⟩

theorem IsPendingChain.reaches_all {G : RecArrivalGraph.{u} k} [NeZero k] {X : G.RecFlow} {r : ℕ}
    {j : Fin (r + 1) → Fin k} (hj : G.IsPendingChain X j) (m : Fin (r + 1)) :
    Relation.ReflTransGen (G.pendingEdge X) 0 (j m) :=
  FuncDigraph.reflTransGen_iff_exists_iter.mpr ⟨m.val, hj.iter_eq m.val (by omega)⟩

/-- Active component `j_{(r_X + 1)} ∈ [k]` determined by iterating `pendingNext X` `|J_X|` times
from component `0` (`local-rec-arrival.tex:270-272`). -/
@[expose] noncomputable def activeComp [NeZero k] (X : G.RecFlow) : Fin k :=
  (FuncDigraph.iter (G.pendingNext X) (G.pendingComps X).card 0).getD 0

theorem activeComp_apply [NeZero k] (X : G.RecFlow) :
    G.activeComp X =
      (FuncDigraph.iter (G.pendingNext X) (G.pendingComps X).card 0).getD 0 := rfl

theorem IsPendingChain.activeComp_eq {G : RecArrivalGraph.{u} k} [NeZero k] {X : G.RecFlow} {r : ℕ}
    {j : Fin (r + 1) → Fin k} (hj : G.IsPendingChain X j) :
    G.activeComp X = j (Fin.last r) := by
  unfold activeComp
  have hit := hj.iter_eq r le_rfl
  rw [← hj.1, hit, Option.getD_some]
  rfl

/-- A **run-like recursive switching flow** `X ∈ 𝒳 ⊂ ℛ` (`local-rec-arrival.tex:263-286`),
formalizing all five defining conditions verbatim:
1. every component last-used-edge graph `G*_{l, x^l}` is either acyclic or has a unique cycle
   containing `d^l_X`;
2. the pending-call graph `C^Pen_X` is ordered by a single chain `j_1 = 1, …, j_{r_X}, j_{r_X + 1}`
   with `J_X = {j_1, …, j_{r_X}}` (a line or a lasso);
3. every `l ∈ [k]` satisfies `l ∈ J_X ∪ K_X`, `x^l = 0^l`, or `l = j_{r_X + 1}`;
4. the completed-call graph `C^Com_X = ([k], E^Com_X)` is acyclic;
5. every `l ∈ [k]` with `x^l ≠ 0^l` is reachable from `1` in `([k], E^Pen_X ∪ E^Com_X)`. -/
structure IsRunLikeRSF [NeZero k] (X : G.RecFlow) : Prop where
  /-- `X ∈ ℛ` is a recursive switching flow. -/
  rsf : G.IsRecSwitchingFlow X
  /-- Condition 1 (`local-rec-arrival.tex:265-269`): each `G*_{l, x^l}` satisfies `IsLueValid` at
  `d^l_X`. -/
  compLue : ∀ l : Fin k, FuncDigraph.IsLueValid (G.compLueNext l (X l)) (G.currVertex l (X l))
  /-- Condition 2 (`local-rec-arrival.tex:270-272`): `C^Pen_X` forms a chain `j_1, …, j_{r_X + 1}`
  from component `1`. -/
  pendingChain : ∃ j : Fin ((G.pendingComps X).card + 1) → Fin k, G.IsPendingChain X j
  /-- Condition 3 (`local-rec-arrival.tex:273`): each component is pending, complete, zero, or
  `j_{r_X + 1}`. -/
  compStatus : ∀ l : Fin k, l ∈ G.pendingComps X ∨ l ∈ G.completeComps X ∨
    X l = G.zeroCompFlow l ∨ l = G.activeComp X
  /-- Condition 4 (`local-rec-arrival.tex:274`): `C^Com_X = ([k], E^Com_X)` is acyclic. -/
  comAcyclic : ∀ l : Fin k, ¬Relation.TransGen (G.completedEdge X) l l
  /-- Condition 5 (`local-rec-arrival.tex:278-283`): every non-zero component is reachable from `1`
  in `([k], E^Pen_X ∪ E^Com_X)`. -/
  reachable : ∀ l : Fin k, X l ≠ G.zeroCompFlow l → Relation.ReflTransGen (G.callDepEdge X) 0 l

/-- The all-zero tuple `0` is always a run-like recursive switching flow (`0 ∈ 𝒳`,
`local-rec-arrival.tex:286`). -/
theorem zeroFlow_isRunLikeRSF [NeZero k] : G.IsRunLikeRSF G.zeroFlow where
  rsf := G.zeroFlow_isRecSwitchingFlow
  compLue l := .inl fun v hv => by
    rw [zeroFlow_apply, compLueNext_zeroCompFlow] at hv
    obtain ⟨m, hm1, hm⟩ := FuncDigraph.transGen_iff_exists_iter.mp hv
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [FuncDigraph.iter_succ'] at hm
    cases hm
  pendingChain := by
    have hJ : G.pendingComps G.zeroFlow = ∅ := by
      ext l
      simp only [mem_pendingComps_iff, zeroFlow_apply, currVertex_zeroCompFlow, entryVertex_eq_node,
        CompVertex.not_isCall_node,
          Finset.notMem_empty]
    have hJ0 : (G.pendingComps G.zeroFlow).card = 0 := Finset.card_eq_zero.mpr hJ
    have hempty : ∀ m : Fin (G.pendingComps G.zeroFlow).card, False :=
      fun m => Nat.not_lt_zero m.val (hJ0 ▸ m.isLt)
    refine ⟨fun _ => 0, rfl, rfl, fun m => (hempty m).elim, fun l => ?_, fun a b => ?_⟩
    · exact ⟨fun h => (by rw [hJ] at h; cases h), fun ⟨m, _⟩ => (hempty m).elim⟩
    · refine ⟨fun h => ?_, fun ⟨m, _⟩ => (hempty m).elim⟩
      have ha : a ∈ G.pendingComps G.zeroFlow := G.pendingNext_isSome_iff.mp (by rw [h]; rfl)
      rw [hJ] at ha; cases ha
  compStatus _ := .inr (.inr (.inl rfl))
  comAcyclic l hl := by
    obtain ⟨z, ⟨b, -, f, -, hp⟩, -⟩ := Relation.TransGen.head'_iff.mp hl
    exact lt_irrefl 0 hp
  reachable _ hne := (hne rfl).elim

/-- A run-like flow `X` is *complete* if `1 ∈ K_X` (`local-rec-arrival.tex:293`). -/
@[expose] def IsCompleteRSF [NeZero k] (X : G.RecFlow) : Prop :=
  (0 : Fin k) ∈ G.completeComps X

theorem isCompleteRSF_iff [NeZero k] (X : G.RecFlow) :
    G.IsCompleteRSF X ↔ (0 : Fin k) ∈ G.completeComps X := Iff.rfl

/-- A run-like flow `X` is *lassoed* if `j_{(r_X + 1)} ∈ J_X`, i.e., `E^Pen_X` ends in a directed
cycle (`local-rec-arrival.tex:293, 339`). -/
@[expose] def IsLassoedRSF [NeZero k] (X : G.RecFlow) : Prop :=
  G.activeComp X ∈ G.pendingComps X

theorem isLassoedRSF_iff [NeZero k] (X : G.RecFlow) :
    G.IsLassoedRSF X ↔ G.activeComp X ∈ G.pendingComps X := Iff.rfl

/-- Complete and lassoed are mutually exclusive on `𝒳` (`local-rec-arrival.tex:293`). -/
theorem IsRunLikeRSF.not_complete_and_lassoed {G : RecArrivalGraph.{u} k} [NeZero k]
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) :
    ¬(G.IsCompleteRSF X ∧ G.IsLassoedRSF X) := by
  rintro ⟨hcomp, hlasso⟩
  obtain ⟨j, hj⟩ := hX.pendingChain
  obtain ⟨m, -⟩ := (hj.2.2.2.1 _).mp hlasso
  have h0_pen : (0 : Fin k) ∈ G.pendingComps X :=
    (hj.2.2.2.1 0).mpr ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) m.isLt⟩, hj.2.1⟩
  exact Finset.disjoint_left.mp (G.disjoint_pendingComps_completeComps X) h0_pen hcomp

/-- Monotonicity of `Relation.ReflTransGen` in the step relation. -/
theorem rtMono {α : Type*} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b)
    {x y : α} (hxy : Relation.ReflTransGen r x y) : Relation.ReflTransGen s x y := by
  induction hxy with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail (h _ _ hab)

/-- Re-index an `IsPendingChain` from `Fin (s + 1)` to `Fin ((G.pendingComps X).card + 1)`. -/
theorem exists_pendingChain_of_chain [NeZero k] {X : G.RecFlow} {s : ℕ}
    {f : Fin (s + 1) → Fin k} (hf : G.IsPendingChain X f) :
    ∃ j' : Fin ((G.pendingComps X).card + 1) → Fin k,
      G.IsPendingChain X j' ∧ j' (Fin.last (G.pendingComps X).card) = f (Fin.last s) := by
  have hc : s = (G.pendingComps X).card := hf.1
  subst hc
  exact ⟨f, hf, rfl⟩

/-- Extending a non-lassoed pending chain by setting `pendingNext (j r) = some c`. -/
theorem isPendingChain_extend [NeZero k] {X X' : G.RecFlow} {r : ℕ}
    {j : Fin (r + 1) → Fin k} (hj : G.IsPendingChain X j)
    (hnlasso : j (Fin.last r) ∉ G.pendingComps X) (c : Fin k)
    (hnext : G.pendingNext X' = Function.update (G.pendingNext X) (j (Fin.last r)) (some c)) :
    G.pendingComps X' = insert (j (Fin.last r)) (G.pendingComps X) ∧
      ∃ j' : Fin ((G.pendingComps X').card + 1) → Fin k,
        G.IsPendingChain X' j' ∧ j' (Fin.last (G.pendingComps X').card) = c := by
  have hJ' : G.pendingComps X' = insert (j (Fin.last r)) (G.pendingComps X) := by
    ext l
    rw [← G.pendingNext_isSome_iff, hnext, Finset.mem_insert, ← G.pendingNext_isSome_iff]
    by_cases hl : l = j (Fin.last r)
    · subst hl; simp only [Function.update_self, Option.isSome_some, true_or]
    · simp only [Function.update_of_ne hl, hl, false_or]
  have hcard : (G.pendingComps X').card = r + 1 := by
    rw [hJ', Finset.card_insert_of_notMem hnlasso, hj.1]
  let f : Fin (r + 2) → Fin k := Fin.snoc j c
  have hf_cast : ∀ m : Fin (r + 1), f m.castSucc = j m :=
    fun m => Fin.snoc_castSucc (α := fun _ => Fin k) c j m
  have hf_last : f (Fin.last (r + 1)) = c := Fin.snoc_last (α := fun _ => Fin k) c j
  have hinj : Function.Injective (fun m : Fin (r + 1) => f m.castSucc) := by
    intro a b hab
    simp only [hf_cast] at hab
    by_cases ha : a = Fin.last r
    · by_cases hb : b = Fin.last r
      · exact ha.trans hb.symm
      · subst ha
        obtain ⟨mb, rfl⟩ := Fin.eq_castSucc_of_ne_last hb
        exact (hnlasso ((hj.2.2.2.1 _).mpr ⟨mb, hab.symm⟩)).elim
    · obtain ⟨ma, rfl⟩ := Fin.eq_castSucc_of_ne_last ha
      by_cases hb : b = Fin.last r
      · subst hb
        exact (hnlasso ((hj.2.2.2.1 _).mpr ⟨ma, hab⟩)).elim
      · obtain ⟨mb, rfl⟩ := Fin.eq_castSucc_of_ne_last hb
        exact congrArg Fin.castSucc (hj.2.2.1 hab)
  have hchain : G.IsPendingChain X' f := by
    refine ⟨hcard.symm, by rw [show (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc from rfl,
      hf_cast, hj.2.1], hinj, fun l => ?_, fun a b => ?_⟩
    · rw [hJ', Finset.mem_insert, hj.2.2.2.1]
      constructor
      · rintro (rfl | ⟨m, rfl⟩)
        · exact ⟨Fin.last r, hf_cast _⟩
        · exact ⟨m.castSucc, hf_cast _⟩
      · rintro ⟨m, rfl⟩
        rw [hf_cast]
        by_cases hm : m = Fin.last r
        · exact .inl (hm ▸ rfl)
        · obtain ⟨m₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hm
          exact .inr ⟨m₀, rfl⟩
    · change G.pendingNext X' a = some b ↔ _
      rw [hnext]
      constructor
      · intro hab
        by_cases ha : a = j (Fin.last r)
        · subst ha
          rw [Function.update_self, Option.some.injEq] at hab
          refine ⟨Fin.last r, (hf_cast _).symm, ?_⟩
          rw [show (Fin.last r).succ = Fin.last (r + 1) from rfl, hf_last, hab]
        · rw [Function.update_of_ne ha] at hab
          obtain ⟨m, rfl, rfl⟩ := (hj.2.2.2.2 _ _).mp hab
          refine ⟨m.castSucc, (hf_cast _).symm, ?_⟩
          rw [← Fin.castSucc_succ, hf_cast]
      · rintro ⟨m, rfl, rfl⟩
        rw [hf_cast]
        by_cases hm : m = Fin.last r
        · subst hm
          rw [Function.update_self, show (Fin.last r).succ = Fin.last (r + 1) from rfl, hf_last]
        · obtain ⟨m₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hm
          have hne : j m₀.castSucc ≠ j (Fin.last r) := fun h =>
            hnlasso ((hj.2.2.2.1 _).mpr ⟨m₀, h⟩)
          rw [Function.update_of_ne hne, ← Fin.castSucc_succ, hf_cast]
          exact hj.step_eq m₀
  obtain ⟨j', hj', hlast'⟩ := G.exists_pendingChain_of_chain hchain
  exact ⟨hJ', j', hj', hlast'.trans hf_last⟩

/-- Shortening a pending chain (`r = r₀ + 1`) by setting `pendingNext (j r₀) = none`. -/
theorem isPendingChain_shrink [NeZero k] {X X' : G.RecFlow} {r₀ : ℕ}
    {j : Fin (r₀ + 2) → Fin k} (hj : G.IsPendingChain X j)
    (hnext : G.pendingNext X' =
      Function.update (G.pendingNext X) (j (Fin.last r₀).castSucc) none) :
    G.pendingComps X' = (G.pendingComps X).erase (j (Fin.last r₀).castSucc) ∧
      ∃ j' : Fin ((G.pendingComps X').card + 1) → Fin k,
        G.IsPendingChain X' j' ∧
          j' (Fin.last (G.pendingComps X').card) = j (Fin.last r₀).castSucc := by
  set i := j (Fin.last r₀).castSucc
  have hi_mem : i ∈ G.pendingComps X := (hj.2.2.2.1 i).mpr ⟨Fin.last r₀, rfl⟩
  have hJ' : G.pendingComps X' = (G.pendingComps X).erase i := by
    ext l
    rw [← G.pendingNext_isSome_iff, hnext, Finset.mem_erase, ← G.pendingNext_isSome_iff]
    by_cases hl : l = i
    · subst hl; simp only [Function.update_self, Option.isSome_none, Bool.false_eq_true, ne_eq,
        not_true_eq_false, false_and]
    · simp only [Function.update_of_ne hl, ne_eq, hl, not_false_eq_true, true_and]
  have hcard : (G.pendingComps X').card = r₀ := by
    rw [hJ', Finset.card_erase_of_mem hi_mem, ← hj.1]; omega
  let f : Fin (r₀ + 1) → Fin k := fun m => j m.castSucc
  have hchain : G.IsPendingChain X' f := by
    refine ⟨hcard.symm, hj.2.1, fun a b hab => ?_, fun l => ?_, fun a b => ?_⟩
    · exact Fin.castSucc_inj.mp (hj.2.2.1 hab)
    · rw [hJ', Finset.mem_erase, hj.2.2.2.1]
      constructor
      · rintro ⟨hne, m, rfl⟩
        have hm : m ≠ Fin.last r₀ := fun h => hne (h ▸ rfl)
        obtain ⟨m₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hm
        exact ⟨m₀, rfl⟩
      · rintro ⟨m₀, rfl⟩
        refine ⟨fun h => ?_, m₀.castSucc, rfl⟩
        have := hj.2.2.1 h
        exact Fin.castSucc_ne_last m₀ this
    · change G.pendingNext X' a = some b ↔ _
      rw [hnext]
      constructor
      · intro hab
        by_cases ha : a = i
        · subst ha; rw [Function.update_self] at hab; cases hab
        · rw [Function.update_of_ne ha] at hab
          obtain ⟨m, rfl, rfl⟩ := (hj.2.2.2.2 _ _).mp hab
          have hm : m ≠ Fin.last r₀ := fun h => ha (h ▸ rfl)
          obtain ⟨m₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hm
          exact ⟨m₀, rfl, by simp only [f, Fin.castSucc_succ]⟩
      · rintro ⟨m₀, rfl, rfl⟩
        have hne : f m₀.castSucc ≠ i := fun h =>
          Fin.castSucc_ne_last m₀ (hj.2.2.1 h)
        rw [Function.update_of_ne hne]
        simpa only [f, Fin.castSucc_succ] using hj.step_eq m₀.castSucc
  refine ⟨hJ', ?_⟩
  cases hcard.symm
  exact ⟨f, hchain, rfl⟩

/-! ### 5. Lemma 4.1 (`lem:unique-inc-rsf`) and Lemma 4.2 (`lem:unique-dec-rsf`) -/

/-- Helper: every complete non-zero component other than `activeComp X` has a positive incoming
completed-call count `CC(X, l) > 0`. -/
theorem IsRunLikeRSF.cc_pos_of_complete_ne_active {G : RecArrivalGraph.{u} k} [NeZero k]
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) {l : Fin k} (hc : l ∈ G.completeComps X)
    (hnz : X l ≠ G.zeroCompFlow l) (hna : l ≠ G.activeComp X) :
    0 < G.completedCallCount X l := by
  obtain ⟨j, hj⟩ := hX.pendingChain
  have hna' : l ≠ j (Fin.last _) := by rwa [hj.activeComp_eq] at hna
  have hnp : l ∉ G.pendingComps X :=
    Finset.disjoint_right.mp (G.disjoint_pendingComps_completeComps X) hc
  have hl0 : l ≠ 0 := by
    rintro rfl
    rcases Nat.eq_zero_or_pos (G.pendingComps X).card with h0 | hpos
    · apply hna'
      rw [← hj.2.1]
      congr 1; exact Fin.ext (by dsimp [Fin.last]; omega)
    · exact hnp ((hj.2.2.2.1 0).mpr ⟨⟨0, hpos⟩, hj.2.1⟩)
  have hreach := hX.reachable l hnz
  cases hreach with
  | refl => exact (hl0 rfl).elim
  | @tail a _ _ hal =>
    rcases hal with hpen | hcom
    · obtain ⟨m, rfl, rfl⟩ := (hj.2.2.2.2 _ _).mp hpen
      by_cases hm : m.succ = Fin.last _
      · exact (hna' (hm ▸ rfl)).elim
      · obtain ⟨m', hm'⟩ := Fin.eq_castSucc_of_ne_last hm
        exact (hnp ((hj.2.2.2.1 _).mpr ⟨m', hm' ▸ rfl⟩)).elim
    · exact G.completedCallCount_pos_iff_exists_completedEdge.mpr ⟨a, hcom⟩

/-- **Existence half of Lemma 4.1 (`lem:unique-inc-rsf`):** for `X ∈ 𝒳` neither complete nor
lassoed, explicitly constructs `(i, e)` with `e ∈ E_i ∪ F_i` and `X + U_{i, e} ∈ 𝒳`. -/
private theorem inc_exists [NeZero k] {X : G.RecFlow} (hX : G.IsRunLikeRSF X)
    (hncomp : ¬G.IsCompleteRSF X) (hnlasso : ¬G.IsLassoedRSF X) :
    ∃ p : Σ i : Fin k, G.Vertex i × G.Vertex i,
      p.2 ∈ G.flowEdges p.1 ∧ G.IsRunLikeRSF (G.addFlow X (G.unitFlow p.1 p.2)) := by
  obtain ⟨j, hj⟩ := hX.pendingChain
  generalize hr_def : (G.pendingComps X).card = r at j hj
  set c := j (Fin.last r)
  have hact_c : G.activeComp X = c := hj.activeComp_eq
  have hc_npen : c ∉ G.pendingComps X := hact_c ▸ hnlasso
  rcases CompVertex.trichotomy (G.currVertex c (X c)) with hsrc | hcall | hexit
  · -- Case 1: `d^c_X ∈ Sor_c`; step inside `c` along `nextSwitchDest`.
    let u : G.Source c := ⟨G.currVertex c (X c), hsrc⟩
    let w := G.nextSwitchDest c (X c) u
    let e : G.Vertex c × G.Vertex c := (u.1, w)
    let X' := G.addFlow X (G.unitFlow c e)
    have hmem : e ∈ G.flowEdges c := G.nextSwitchEdge_mem_flowEdges c (X c) u
    obtain ⟨hsf', hlue'⟩ :=
      IsCompSwitchingFlowTo.inc_source (u := u) (hX.rsf.comp c).spec (hX.compLue c)
    have hcurr_c : G.currVertex c (X' c) = w := by
      simpa only [X', addFlow_apply, unitFlow_self] using hsf'.currVertex_eq
    have hother : ∀ l ≠ c, X' l = X l := fun l hl => by
      funext e'; simp only [X', addFlow_apply, G.unitFlow_of_ne _ hl, addCompFlow_apply,
        zeroCompFlow_apply, add_zero]
    have hc_ncomp : c ∉ G.completeComps X := fun hc =>
      CompVertex.not_isExit_of_isSource hsrc (G.mem_completeComps_iff.mp hc)
    have hrsf' : G.IsRecSwitchingFlow X' := by
      refine ⟨fun l => ?_, fun l b d hp => ?_⟩
      · by_cases hl : l = c
        · subst hl; exact ⟨w, by simpa only [X', addFlow_apply, unitFlow_self] using hsf'⟩
        · rw [hother l hl]; exact hX.rsf.comp l
      · have hp_old : 0 < X l (.callPort b, .retPort b d) := by
          by_cases hl : l = c
          · subst hl
            have hne : (CompVertex.callPort b, CompVertex.retPort b d) ≠ e := fun h =>
              CompVertex.not_isCall_of_isSource u.2 (by rw [← (Prod.mk.inj h).1]; trivial)
            simpa only [X', addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
              hne, ↓reduceIte,
              add_zero] using hp
          · rwa [hother l hl] at hp
        have hbc := hX.rsf.boxConsistent l b d hp_old
        have hne_c : G.boxLabel l b ≠ c := fun h =>
          hc_ncomp (h ▸ G.mem_completeComps_iff.mpr (hbc ▸ d.2))
        rw [hother _ hne_c]; exact hbc
    have hcom_eq : G.completedEdge X' = G.completedEdge X := by
      funext a b'
      apply propext
      simp only [completedEdge]
      refine exists_congr fun b => and_congr_right fun _ => exists_congr fun f =>
        and_congr_right fun hf => ?_
      by_cases ha : a = c
      · subst ha
        obtain ⟨d', rfl⟩ := G.mem_boxEdges_iff.mp hf
        have hne : (CompVertex.callPort b, CompVertex.retPort b d') ≠ e := fun h =>
          CompVertex.not_isCall_of_isSource u.2 (by rw [← (Prod.mk.inj h).1]; trivial)
        simp only [X', addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply, hne,
          ↓reduceIte,
          add_zero]
      · rw [hother a ha]
    have hpen_sub : ∀ a b', G.pendingEdge X a b' → G.pendingEdge X' a b' := by
      intro a b' h
      have ha_pen : a ∈ G.pendingComps X := G.pendingNext_isSome_iff.mp (by rw [h]; rfl)
      have hac : a ≠ c := fun heq => hc_npen (heq ▸ ha_pen)
      change G.pendingNext X' a = some b'
      simp only [pendingNext, hother a hac]; exact h
    have hreach_c : Relation.ReflTransGen (G.callDepEdge X') 0 c :=
      rtMono (fun a b' h => Or.inl (hpen_sub a b' h)) (hj.reaches_all (Fin.last r))
    have hchain_and_status :
        (∃ j' : Fin ((G.pendingComps X').card + 1) → Fin k, G.IsPendingChain X' j') ∧
          ∀ l, l ∈ G.pendingComps X' ∨ l ∈ G.completeComps X' ∨
            X' l = G.zeroCompFlow l ∨ l = G.activeComp X' := by
      cases hw_eq : w with
      | callPort b =>
        have hupd_p : G.pendingNext X' =
            Function.update (G.pendingNext X) c (some (G.boxLabel c b)) := by
          funext l
          by_cases hl : l = c
          · subst hl; simp only [Function.update_self, pendingNext, hcurr_c, hw_eq]
          · simp only [Function.update_of_ne hl, pendingNext, hother l hl]
        obtain ⟨hJ', j', hj', -⟩ := G.isPendingChain_extend hj hc_npen (G.boxLabel c b) hupd_p
        refine ⟨⟨j', hj'⟩, fun l => ?_⟩
        by_cases hl : l = c
        · subst hl; exact .inl (hJ' ▸ Finset.mem_insert_self c _)
        · rcases hX.compStatus l with hp | hc' | hz | ha
          · exact .inl (hJ' ▸ Finset.mem_insert_of_mem hp)
          · exact .inr (.inl (by
              rw [mem_completeComps_iff, hother l hl]
              exact G.mem_completeComps_iff.mp hc'))
          · exact .inr (.inr (.inl (by rw [hother l hl, hz])))
          · exact (hl (ha.trans hact_c)).elim
      | node n =>
        have hnext_eq : G.pendingNext X' = G.pendingNext X := by
          funext l
          by_cases hl : l = c
          · subst hl
            have hnone : G.pendingNext X c = none :=
              Option.not_isSome_iff_eq_none.mp (mt G.pendingNext_isSome_iff.mp hc_npen)
            rw [hnone]; simp only [pendingNext, hcurr_c, hw_eq]
          · simp only [pendingNext, hother l hl]
        have hJ' : G.pendingComps X' = G.pendingComps X := by
          ext l; simp only [← G.pendingNext_isSome_iff, hnext_eq]
        have hcard' : (G.pendingComps X').card = r := by rw [hJ', hr_def]
        have hj' : G.IsPendingChain X' j :=
          ⟨hcard'.symm, hj.2.1, hj.2.2.1, fun l => hJ' ▸ hj.2.2.2.1 l,
            fun a b' => by change G.pendingNext X' a = _ ↔ _; rw [hnext_eq]; exact hj.2.2.2.2 a b'⟩
        obtain ⟨j', hj', hlast'⟩ := G.exists_pendingChain_of_chain hj'
        refine ⟨⟨j', hj'⟩, fun l => ?_⟩
        by_cases hl : l = c
        · subst hl; exact .inr (.inr (.inr (hlast'.symm.trans hj'.activeComp_eq.symm)))
        · rcases hX.compStatus l with hp | hc' | hz | ha
          · exact .inl (hJ' ▸ hp)
          · exact .inr (.inl (by
              rw [mem_completeComps_iff, hother l hl]
              exact G.mem_completeComps_iff.mp hc'))
          · exact .inr (.inr (.inl (by rw [hother l hl, hz])))
          · exact (hl (ha.trans hact_c)).elim
      | retPort b d =>
        have hdest : (CompVertex.retPort b d : G.Vertex c).IsDest (G.entry c) := by
          unfold w at hw_eq; simp only [nextSwitchDest_apply] at hw_eq; split_ifs at hw_eq with hq
          · exact hw_eq ▸ (G.s0 c u).2
          · exact hw_eq ▸ (G.s1 c u).2
        exact (CompVertex.not_isReturn_of_isDest hdest trivial).elim
    refine ⟨⟨c, e⟩, hmem, show G.IsRunLikeRSF X' from
      ⟨hrsf', fun l => ?_, hchain_and_status.1, hchain_and_status.2,
        by rw [hcom_eq]; exact hX.comAcyclic, fun l hnz => ?_⟩⟩
    · by_cases hl : l = c
      · subst hl; rw [hcurr_c]; simpa only [X', addFlow_apply, unitFlow_self] using hlue'
      · rw [hother l hl]; exact hX.compLue l
    · by_cases hl : l = c
      · exact hl ▸ hreach_c
      · rw [hother l hl] at hnz
        refine rtMono (fun a b' h => ?_) (hX.reachable l hnz)
        rcases h with hp | hc'
        · exact .inl (hpen_sub a b' hp)
        · exact .inr (hcom_eq ▸ hc')
  · exact (hc_npen (G.mem_pendingComps_iff.mpr hcall)).elim
  · -- Case 2: `d^c_X ∈ Ex_c` (`c ∈ K_X`); since `0 ∉ K_X`, `r ≥ 1`, return to `i = j (r - 1)`.
    have hc_comp : c ∈ G.completeComps X := G.mem_completeComps_iff.mpr hexit
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | hp
      · exfalso; apply hncomp
        have hc0 : c = 0 := by
          rw [← hj.2.1]; exact congrArg j (Fin.ext h0)
        exact show (0 : Fin k) ∈ G.completeComps X from hc0 ▸ hc_comp
      · exact hp
    obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
    let j₀ : Fin (r₀ + 2) → Fin k := j
    have hj₀ : G.IsPendingChain X j₀ := hj
    have hc_eq : c = j₀ (Fin.last (r₀ + 1)) := rfl
    set i := j₀ (Fin.last r₀).castSucc
    have hi_step : G.pendingNext X i = some c := by
      rw [hc_eq]; exact hj₀.step_eq (Fin.last r₀)
    unfold pendingNext at hi_step
    rcases hcurr_i : G.currVertex i (X i) with n | b | ⟨b, d'⟩ <;> rw [hcurr_i] at hi_step
    · cases hi_step
    · simp only [Option.some.injEq] at hi_step
      rcases hcurr_c : G.currVertex (G.boxLabel i b) (X (G.boxLabel i b)) with d | _ | _
      · have hd_ex : d ∈ G.exits (G.boxLabel i b) := by
          rw [← hi_step, hcurr_c] at hexit; exact hexit
        let dNode : G.ExitNode (G.boxLabel i b) := ⟨d, hd_ex⟩
        let e : G.Vertex i × G.Vertex i := (.callPort b, .retPort b dNode)
        let X' := G.addFlow X (G.unitFlow i e)
        have hsf_i : G.IsCompSwitchingFlowTo i (X i) (.callPort b) :=
          hcurr_i ▸ (hX.rsf.comp i).spec
        have hbox_agree : ∀ f ∈ G.boxEdges i b, 0 < X i f → f = e := by
          intro f hf hp
          obtain ⟨d₂, rfl⟩ := G.mem_boxEdges_iff.mp hf
          have hbc := hX.rsf.boxConsistent i b d₂ hp
          rw [hcurr_c] at hbc
          have hd_eq : d₂ = dNode := Subtype.ext (CompVertex.node.inj hbc).symm
          rw [hd_eq]
        obtain ⟨hsf', hlue'⟩ := hsf_i.inc_box dNode (hcurr_i ▸ hX.compLue i) hbox_agree
        have hcurr_i' : G.currVertex i (X' i) = .retPort b dNode := by
          simpa only [X', addFlow_apply, unitFlow_self] using hsf'.currVertex_eq
        have hother : ∀ l ≠ i, X' l = X l := fun l hl => by
          funext e'; simp only [X', addFlow_apply, G.unitFlow_of_ne _ hl, addCompFlow_apply,
            zeroCompFlow_apply,
            add_zero]
        have hi_pen : i ∈ G.pendingComps X := G.mem_pendingComps_iff.mpr (by rw [hcurr_i]; trivial)
        have hi_ncomp : i ∉ G.completeComps X :=
          Finset.disjoint_left.mp (G.disjoint_pendingComps_completeComps X) hi_pen
        have hic : G.boxLabel i b ≠ i := fun h => hi_ncomp (h ▸ hi_step ▸ hc_comp)
        have hrsf' : G.IsRecSwitchingFlow X' := by
          refine ⟨fun l => ?_, fun l b' d' hp => ?_⟩
          · by_cases hl : l = i
            · subst hl; exact ⟨_, by simpa only [X', addFlow_apply, unitFlow_self] using hsf'⟩
            · rw [hother l hl]; exact hX.rsf.comp l
          · by_cases hsame : ∃ hl : l = i, hl ▸ (CompVertex.callPort b', CompVertex.retPort b' d') =
            e
            · obtain ⟨rfl, heq⟩ := hsame
              injection heq with h1 h2
              cases CompVertex.callPort.inj h1
              have hd' : d' = dNode := by injection h2
              subst hd'
              rw [hother _ hic, hcurr_c]
            · have hp_old : 0 < X l (.callPort b', .retPort b' d') := by
                by_cases hl : l = i
                · subst hl
                  have hne : (CompVertex.callPort b', CompVertex.retPort b' d') ≠ e :=
                    fun h => hsame ⟨rfl, h⟩
                  simpa only [X', addFlow_apply, unitFlow_self, addCompFlow_apply,
                    unitCompFlow_apply, hne,
                    ↓reduceIte, add_zero] using hp
                · rwa [hother l hl] at hp
              have hbc := hX.rsf.boxConsistent l b' d' hp_old
              have hne_i : G.boxLabel l b' ≠ i := fun h =>
                hi_ncomp (h ▸ G.mem_completeComps_iff.mpr (hbc ▸ d'.2))
              rw [hother _ hne_i]; exact hbc
        have hupd_p : G.pendingNext X' = Function.update (G.pendingNext X) i none := by
          funext l
          by_cases hl : l = i
          · subst hl; simp only [Function.update_self, pendingNext, hcurr_i']
          · simp only [Function.update_of_ne hl, pendingNext, hother l hl]
        obtain ⟨hJ', j', hj', hlast'⟩ := G.isPendingChain_shrink hj₀ hupd_p
        have hact' : G.activeComp X' = i := hj'.activeComp_eq.trans hlast'
        have hcom_iff : ∀ a z, G.completedEdge X' a z ↔
            G.completedEdge X a z ∨ (a = i ∧ z = c) := by
          intro a z
          constructor
          · rintro ⟨b', rfl, f, hf, hp⟩
            by_cases ha : a = i
            · cases ha
              by_cases hfe : f = e
              · subst hfe
                have hbb : b' = b := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (G.disjoint_boxEdges i hne) hf
                    (G.boxEdge_mem_boxEdges i b dNode)
                exact .inr ⟨rfl, hbb ▸ hi_step⟩
              · simp only [X', addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
                hfe, ↓reduceIte,
                  add_zero] at hp
                exact .inl ⟨b', rfl, f, hf, hp⟩
            · rw [hother a ha] at hp
              exact .inl ⟨b', rfl, f, hf, hp⟩
          · rintro (⟨b', rfl, f, hf, hp⟩ | ⟨rfl, rfl⟩)
            · refine ⟨b', rfl, f, hf, ?_⟩
              by_cases ha : a = i
              · subst ha
                simp only [X', addFlow_apply, unitFlow_self, addCompFlow_apply]
                exact lt_of_lt_of_le hp (Nat.le_add_right _ _)
              · rwa [hother a ha]
            · refine ⟨b, hi_step, e, G.boxEdge_mem_boxEdges i b dNode, ?_⟩
              simp only [X', addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
                ↓reduceIte]; omega
        have hac' : ∀ l, ¬Relation.TransGen (G.completedEdge X') l l := by
          have hno_in_i : ∀ a, ¬G.completedEdge X' a i := by
            intro a hai
            rcases (hcom_iff a i).mp hai with hci | ⟨-, hic'⟩
            · exact hi_ncomp (hX.rsf.mem_completeComps_of_completedEdge hci)
            · exact hic (hi_step.trans hic'.symm)
          have hstay : ∀ a z, Relation.TransGen (G.completedEdge X') a z → a ≠ i →
              Relation.TransGen (G.completedEdge X) a z := by
            intro a z haz
            induction haz with
            | @single z' haz' =>
              intro hai
              rcases (hcom_iff a z').mp haz' with h | ⟨rfl, -⟩
              · exact .single h
              · exact (hai rfl).elim
            | @tail y z' hay hyz' ih =>
              intro hai
              have hyi : y ≠ i := by
                rintro rfl
                obtain ⟨w, -, hwi⟩ := Relation.TransGen.tail'_iff.mp hay
                exact hno_in_i w hwi
              rcases (hcom_iff y z').mp hyz' with h | ⟨rfl, -⟩
              · exact (ih hai).tail h
              · exact (hyi rfl).elim
          intro l hll
          by_cases hl : l = i
          · cases hl
            obtain ⟨w, -, hwi⟩ := Relation.TransGen.tail'_iff.mp hll
            exact hno_in_i w hwi
          · exact hX.comAcyclic l (hstay l l hll hl)
        have hdep_sub : ∀ a z, G.callDepEdge X a z → G.callDepEdge X' a z := by
          intro a z h
          rcases h with hpen | hcom
          · by_cases ha : a = i
            · cases ha
              have hzc : z = c := Option.some_injective _ (hpen.symm.trans (by
                rw [hc_eq]; exact hj₀.step_eq (Fin.last r₀)))
              exact .inr ((hcom_iff i z).mpr (.inr ⟨rfl, hzc⟩))
            · refine .inl ?_
              change G.pendingNext X' a = some z
              rw [hupd_p, Function.update_of_ne ha]; exact hpen
          · exact .inr ((hcom_iff a z).mpr (.inl hcom))
        refine ⟨⟨i, e⟩, G.boxEdge_mem_flowEdges i b dNode, show G.IsRunLikeRSF X' from
          ⟨hrsf', fun l => ?_, ⟨j', hj'⟩, fun l => ?_, hac', fun l hnz => ?_⟩⟩
        · by_cases hl : l = i
          · subst hl; rw [hcurr_i']; simpa only [X', addFlow_apply, unitFlow_self] using hlue'
          · rw [hother l hl]; exact hX.compLue l
        · by_cases hl : l = i
          · exact .inr (.inr (.inr (hl.trans hact'.symm)))
          · rcases hX.compStatus l with hp | hc' | hz | ha
            · exact .inl (hJ' ▸ Finset.mem_erase.mpr ⟨hl, hp⟩)
            · exact .inr (.inl (by
                rw [mem_completeComps_iff, hother l hl]
                exact G.mem_completeComps_iff.mp hc'))
            · exact .inr (.inr (.inl (by rw [hother l hl, hz])))
            · exact .inr (.inl (by
                rw [ha, hact_c, mem_completeComps_iff, hother c (hi_step ▸ hic)]
                exact hexit))
        · by_cases hl : l = i
          · subst hl
            have hri := hj'.reaches_all (Fin.last _)
            rw [hlast'] at hri
            exact rtMono (fun _ _ h => Or.inl h) hri
          · rw [hother l hl] at hnz
            exact rtMono hdep_sub (hX.reachable l hnz)
      · rw [← hi_step, hcurr_c] at hexit; exact hexit.elim
      · rw [← hi_step, hcurr_c] at hexit; exact hexit.elim
    · cases hi_step

/-- **Uniqueness & obstruction half of Lemma 4.1 (`lem:unique-inc-rsf`):** characterizes every valid
single-unit increment `X + U_{i, e} ∈ 𝒳` of `X ∈ 𝒳`. -/
theorem inc_inversion_rsf [NeZero k] {X : G.RecFlow} (hX : G.IsRunLikeRSF X)
    {i : Fin k} {e : G.Vertex i × G.Vertex i} (he : e ∈ G.flowEdges i)
    (hX' : G.IsRunLikeRSF (G.addFlow X (G.unitFlow i e))) :
    ¬G.IsCompleteRSF X ∧ ¬G.IsLassoedRSF X ∧
      ((∃ (hs : (G.currVertex (G.activeComp X) (X (G.activeComp X))).IsSource)
          (hi : i = G.activeComp X),
            e = (G.currVertex i (X i),
              G.nextSwitchDest i (X i) ⟨G.currVertex i (X i), hi.symm ▸ hs⟩)) ∨
       (G.activeComp X ∈ G.completeComps X ∧
          G.pendingEdge X i (G.activeComp X) ∧
          ∃ (b : G.Box i) (d : G.ExitNode (G.boxLabel i b)),
            G.currVertex i (X i) = .callPort b ∧
            G.currVertex (G.boxLabel i b) (X (G.boxLabel i b)) = .node d.1 ∧
            e = (.callPort b, .retPort b d))) := by
  set X' := G.addFlow X (G.unitFlow i e)
  have hother : ∀ l ≠ i, X' l = X l := fun l hl => by
    funext e'; simp only [X', addFlow_apply, G.unitFlow_of_ne _ hl, addCompFlow_apply,
      zeroCompFlow_apply, add_zero]
  have hsf_i : G.IsCompSwitchingFlowTo i (X i) (G.currVertex i (X i)) := (hX.rsf.comp i).spec
  have hsf_i' : G.IsCompSwitchingFlowTo i (G.addCompFlow (X i) (G.unitCompFlow i e))
      (G.currVertex i (X' i)) := by
    simpa only [X', addFlow_apply, unitFlow_self] using (hX'.rsf.comp i).spec
  have hlue_i' : FuncDigraph.IsLueValid
      (G.compLueNext i (G.addCompFlow (X i) (G.unitCompFlow i e))) (G.currVertex i (X' i)) := by
    simpa only [X', addFlow_apply, unitFlow_self] using hX'.compLue i
  obtain ⟨he1, he2, -, hnext_src⟩ := hsf_i.inc_inversion he hsf_i' hlue_i'
  have hi_ncomp : i ∉ G.completeComps X := fun hc =>
    G.not_isExit_fst_of_mem_flowEdges he (he1 ▸ G.mem_completeComps_iff.mp hc)
  have hi_nz' : X' i ≠ G.zeroCompFlow i := by
    intro hz
    have := congrFun hz e
    simp only [X', addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply, ↓reduceIte,
      zeroCompFlow_apply] at this
    omega
  obtain ⟨j, hj⟩ := hX.pendingChain
  generalize hr_def : (G.pendingComps X).card = r at j hj
  have hact : G.activeComp X = j (Fin.last r) := hj.activeComp_eq
  by_cases hi_pen : i ∈ G.pendingComps X
  · obtain ⟨m, hm_eq⟩ := (hj.2.2.2.1 i).mp hi_pen
    have hcall : (G.currVertex i (X i)).IsCall := G.mem_pendingComps_iff.mp hi_pen
    obtain ⟨b, hci⟩ : ∃ b, G.currVertex i (X i) = .callPort b := by
      cases h : G.currVertex i (X i) with
      | callPort b => exact ⟨b, rfl⟩
      | node _ => rw [h] at hcall; exact hcall.elim
      | retPort _ _ => rw [h] at hcall; exact hcall.elim
    have heb : e ∈ G.boxEdges i b := G.mem_boxEdges_of_fst_eq_callPort he (he1.trans hci)
    obtain ⟨d, rfl⟩ := G.mem_boxEdges_iff.mp heb
    have hpos' : 0 < X' i (.callPort b, .retPort b d) := by
      simp only [X', addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
        ↓reduceIte]; omega
    have hbc' := hX'.rsf.boxConsistent i b d hpos'
    have hne_i : G.boxLabel i b ≠ i := by
      intro h
      have h1 : (G.currVertex (G.boxLabel i b) (X' (G.boxLabel i b))).IsExit := by
        rw [hbc']; exact d.2
      have h2 : ¬(G.currVertex i (X' i)).IsExit := by rw [← he2]; exact id
      exact h2 (h ▸ h1)
    rw [hother _ hne_i] at hbc'
    have hcal_comp : G.boxLabel i b ∈ G.completeComps X :=
      G.mem_completeComps_iff.mpr (hbc' ▸ d.2)
    have hcal_npen : G.boxLabel i b ∉ G.pendingComps X :=
      Finset.disjoint_right.mp (G.disjoint_pendingComps_completeComps X) hcal_comp
    have hpen_ib : G.pendingEdge X i (G.boxLabel i b) := by
      simp only [pendingEdge, pendingNext, hci]
    have hsucc_eq : j m.succ = G.boxLabel i b := by
      have hst := hj.step_eq m
      rw [hm_eq] at hst
      exact Option.some_injective _ (hst.symm.trans hpen_ib)
    have hm_last : m.succ = Fin.last r := by
      by_contra hne
      obtain ⟨m', hm'⟩ := Fin.eq_castSucc_of_ne_last hne
      exact hcal_npen ((hj.2.2.2.1 _).mpr ⟨m', (congrArg j hm').trans hsucc_eq⟩)
    have hact_cal : G.activeComp X = G.boxLabel i b := by rw [hact, ← hm_last, hsucc_eq]
    have h0_pen : (0 : Fin k) ∈ G.pendingComps X :=
      (hj.2.2.2.1 0).mpr ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) m.isLt⟩, hj.2.1⟩
    have hncomp : ¬G.IsCompleteRSF X :=
      Finset.disjoint_left.mp (G.disjoint_pendingComps_completeComps X) h0_pen
    have hnlasso : ¬G.IsLassoedRSF X := by rw [IsLassoedRSF, hact_cal]; exact hcal_npen
    exact ⟨hncomp, hnlasso, .inr ⟨hact_cal.symm ▸ hcal_comp, hact_cal.symm ▸ hpen_ib,
      b, d, hci, hbc', rfl⟩⟩
  · -- `i ∉ J_X` and `i ∉ K_X`, so `d^i_X ∈ Sor_i` and `e ∈ internalEdges i`.
    have hi_src : (G.currVertex i (X i)).IsSource := by
      rcases CompVertex.trichotomy (G.currVertex i (X i)) with hs | hc | hx
      · exact hs
      · exact (hi_pen (G.mem_pendingComps_iff.mpr hc)).elim
      · exact (hi_ncomp (G.mem_completeComps_iff.mpr hx)).elim
    have he_int : e ∈ G.internalEdges i := G.mem_internalEdges_of_isSource he (he1 ▸ hi_src)
    have hcom_eq : G.completedEdge X' = G.completedEdge X := by
      funext a z; apply propext; simp only [completedEdge]
      refine exists_congr fun b => and_congr_right fun _ => exists_congr fun f =>
        and_congr_right fun hf => ?_
      by_cases ha : a = i
      · cases ha
        have hne : f ≠ e := fun h => by
          obtain ⟨d', hd'⟩ := G.mem_boxEdges_iff.mp hf
          exact Finset.disjoint_left.mp (G.disjoint_internalEdges_potentialEdges i) he_int
            (h ▸ G.mem_potentialEdges_iff.mpr ⟨b, d', hd'⟩)
        simp only [X', addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply, hne,
          ↓reduceIte,
          add_zero]
      · rw [hother a ha]
    have hclosed_K : ∀ a z, a ∈ G.completeComps X → G.callDepEdge X' a z →
        z ∈ G.completeComps X := by
      intro a z ha haz
      have hai : a ≠ i := fun h => hi_ncomp (h ▸ ha)
      rcases haz with hp | hc
      · have hap : a ∈ G.pendingComps X := by
          rw [← G.pendingNext_isSome_iff]
          have hpn : G.pendingNext X a = some z := by
            change G.pendingNext X' a = some z at hp
            rwa [pendingNext, hother a hai] at hp
          rw [hpn]; rfl
        exact (Finset.disjoint_right.mp (G.disjoint_pendingComps_completeComps X) ha hap).elim
      · exact hX.rsf.mem_completeComps_of_completedEdge (hcom_eq ▸ hc)
    have hncomp : ¬G.IsCompleteRSF X := by
      intro h0c
      have hreach := hX'.reachable i hi_nz'
      have : ∀ z, Relation.ReflTransGen (G.callDepEdge X') 0 z → z ∈ G.completeComps X := by
        intro z hz
        induction hz with
        | refl => exact h0c
        | @tail a b _ hab ih => exact hclosed_K a b ih hab
      exact hi_ncomp (this i hreach)
    have hnlasso : ¬G.IsLassoedRSF X := by
      intro hlasso
      let S : Set (Fin k) := {z | z ∈ G.pendingComps X ∨ z ∈ G.completeComps X}
      have h0S : (0 : Fin k) ∈ S := by
        obtain ⟨m, -⟩ := (hj.2.2.2.1 _).mp hlasso
        exact .inl ((hj.2.2.2.1 0).mpr ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) m.isLt⟩, hj.2.1⟩)
      have hcl : ∀ a z, a ∈ S → G.callDepEdge X' a z → z ∈ S := by
        intro a z ha haz
        rcases ha with hap | hac
        · have hai : a ≠ i := fun h => hi_pen (h ▸ hap)
          rcases haz with hp | hc
          · have hp_old : G.pendingEdge X a z := by
              change G.pendingNext X' a = some z at hp
              rwa [pendingNext, hother a hai] at hp
            obtain ⟨m, -, rfl⟩ := (hj.2.2.2.2 _ _).mp hp_old
            by_cases hm : m.succ = Fin.last r
            · exact .inl (hm ▸ hact ▸ hlasso)
            · obtain ⟨m', hm'⟩ := Fin.eq_castSucc_of_ne_last hm
              exact .inl ((hj.2.2.2.1 _).mpr ⟨m', congrArg j hm'⟩)
          · exact .inr (hX.rsf.mem_completeComps_of_completedEdge (hcom_eq ▸ hc))
        · exact .inr (hclosed_K a z hac haz)
      have hmem : ∀ z, Relation.ReflTransGen (G.callDepEdge X') 0 z → z ∈ S := by
        intro z hz
        induction hz with
        | refl => exact h0S
        | @tail a b _ hab ih => exact hcl a b ih hab
      rcases hmem i (hX'.reachable i hi_nz') with hp | hc
      · exact hi_pen hp
      · exact hi_ncomp hc
    have hi_act : i = G.activeComp X := by
      by_contra hne_act
      by_cases hw_call : (G.currVertex i (X' i)).IsCall
      · have hJ' : G.pendingComps X' = insert i (G.pendingComps X) := by
          ext l
          rw [mem_pendingComps_iff, Finset.mem_insert, mem_pendingComps_iff]
          by_cases hl : l = i
          · subst hl; simp only [hw_call, true_or]
          · simp only [hother l hl, hl, false_or]
        have hcard' : (G.pendingComps X').card = r + 1 := by
          rw [hJ', Finset.card_insert_of_notMem hi_pen, hr_def]
        obtain ⟨j', hj'⟩ := hX'.pendingChain
        have hiter_same : ∀ (n : ℕ) (hn : n ≤ r), FuncDigraph.iter (G.pendingNext X') n 0 =
            some (j ⟨n, Nat.lt_succ_of_le hn⟩) := by
          intro n hn
          induction n with
          | zero => simp only [FuncDigraph.iter_zero, ← hj.2.1]; rfl
          | succ n ih =>
            rw [FuncDigraph.iter_succ, ih (Nat.le_of_succ_le hn), Option.bind_some]
            have hne_i : j ⟨n, Nat.lt_succ_of_lt hn⟩ ≠ i := fun h =>
              hi_pen ((hj.2.2.2.1 i).mpr ⟨⟨n, hn⟩, h⟩)
            simp only [pendingNext, hother _ hne_i]
            exact hj.step_eq ⟨n, hn⟩
        have hr_eq : j' ⟨r, by omega⟩ = j (Fin.last r) :=
          Option.some_injective _
            ((hj'.iter_eq r (by omega)).symm.trans (hiter_same r le_rfl))
        obtain ⟨mi, hmi⟩ := (hj'.2.2.2.1 i).mp (hJ' ▸ Finset.mem_insert_self i _)
        have hmi_le : mi.val ≤ r := by have := mi.isLt; omega
        rcases lt_or_eq_of_le hmi_le with hlt | heq
        · have hji : j' mi.castSucc = j ⟨mi.val, Nat.lt_succ_of_le hmi_le⟩ :=
            Option.some_injective _
              ((hj'.iter_eq mi.val (by have := mi.isLt; omega)).symm.trans
                (hiter_same mi.val hmi_le))
          exact hi_pen ((hj.2.2.2.1 i).mpr ⟨⟨mi.val, hlt⟩, hji.symm.trans hmi⟩)
        · have : mi.castSucc = ⟨r, by omega⟩ := Fin.ext heq
          rw [this, hr_eq, ← hact] at hmi
          exact hne_act hmi.symm
      · let S : Set (Fin k) :=
          {z | z ∈ G.pendingComps X ∨ z ∈ G.completeComps X ∨ z = G.activeComp X}
        have h0S : (0 : Fin k) ∈ S := by
          rcases Nat.eq_zero_or_pos r with h0 | hp
          · exact .inr (.inr (by
              rw [hact, ← hj.2.1]; congr 1
              exact Fin.ext (by dsimp [Fin.last]; omega)))
          · exact .inl ((hj.2.2.2.1 0).mpr ⟨⟨0, hp⟩, hj.2.1⟩)
        have hnext_eq : G.pendingNext X' = G.pendingNext X := by
          funext l
          by_cases hl : l = i
          · subst hl
            have hn1 : G.pendingNext X' l = none :=
              Option.not_isSome_iff_eq_none.mp (mt G.pendingNext_isSome_iff.mp
                (mt G.mem_pendingComps_iff.mp hw_call))
            have hn2 : G.pendingNext X l = none :=
              Option.not_isSome_iff_eq_none.mp (mt G.pendingNext_isSome_iff.mp hi_pen)
            exact hn1.trans hn2.symm
          · simp only [pendingNext, hother l hl]
        have hcl : ∀ a z, a ∈ S → G.callDepEdge X' a z → z ∈ S := by
          intro a z ha haz
          rcases haz with hp | hc
          · rw [pendingEdge, hnext_eq] at hp
            obtain ⟨m, -, rfl⟩ := (hj.2.2.2.2 _ _).mp hp
            by_cases hm : m.succ = Fin.last r
            · exact .inr (.inr (by rw [hm, ← hact]))
            · obtain ⟨m', hm'⟩ := Fin.eq_castSucc_of_ne_last hm
              exact .inl ((hj.2.2.2.1 _).mpr ⟨m', congrArg j hm'⟩)
          · exact .inr (.inl (hX.rsf.mem_completeComps_of_completedEdge (hcom_eq ▸ hc)))
        have hmem : ∀ z, Relation.ReflTransGen (G.callDepEdge X') 0 z → z ∈ S := by
          intro z hz
          induction hz with
          | refl => exact h0S
          | @tail a b _ hab ih => exact hcl a b ih hab
        rcases hmem i (hX'.reachable i hi_nz') with hp | hc | ha
        · exact hi_pen hp
        · exact hi_ncomp hc
        · exact hne_act ha
    refine ⟨hncomp, hnlasso, .inl ⟨hi_act ▸ hi_src, hi_act, ?_⟩⟩
    exact Prod.ext he1 (hnext_src hi_src)

/-- **Lemma 4.1 (`lem:unique-inc-rsf`, `local-rec-arrival.tex:295-297`):** let `X ∈ 𝒳` be a
run-like recursive switching flow on `G`.
1. If `X` is neither complete nor lassoed, there exists a unique `(i, e)` with `e ∈ E_i ∪ F_i` such
   that `X + U_{i, e} ∈ 𝒳`.
2. If `X` is complete or lassoed, no such `(i, e)` exists. -/
theorem unique_inc_rsf [NeZero k] {X : G.RecFlow} (hX : G.IsRunLikeRSF X) :
    ((¬G.IsCompleteRSF X ∧ ¬G.IsLassoedRSF X) →
      ∃! p : Σ i : Fin k, G.Vertex i × G.Vertex i,
        p.2 ∈ G.flowEdges p.1 ∧ G.IsRunLikeRSF (G.addFlow X (G.unitFlow p.1 p.2))) ∧
    ((G.IsCompleteRSF X ∨ G.IsLassoedRSF X) →
      ¬∃ p : Σ i : Fin k, G.Vertex i × G.Vertex i,
        p.2 ∈ G.flowEdges p.1 ∧ G.IsRunLikeRSF (G.addFlow X (G.unitFlow p.1 p.2))) := by
  refine ⟨fun ⟨hnc, hnl⟩ => ?_, fun hcl ⟨⟨i, e⟩, he, hX'⟩ => ?_⟩
  · obtain ⟨p₀, hp₀_mem, hp₀_rl⟩ := G.inc_exists hX hnc hnl
    refine ⟨p₀, ⟨hp₀_mem, hp₀_rl⟩, fun p₁ ⟨hp₁_mem, hp₁_rl⟩ => ?_⟩
    rcases p₀ with ⟨i₀, e₀⟩; rcases p₁ with ⟨i₁, e₁⟩
    obtain ⟨-, -, h₀⟩ := G.inc_inversion_rsf hX hp₀_mem hp₀_rl
    obtain ⟨-, -, h₁⟩ := G.inc_inversion_rsf hX hp₁_mem hp₁_rl
    rcases h₀ with ⟨hs₀, hi₀, he₀⟩ | ⟨hc₀, hp₀, b₀, d₀, hci₀, hcd₀, he₀⟩ <;>
    rcases h₁ with ⟨hs₁, hi₁, he₁⟩ | ⟨hc₁, hp₁, b₁, d₁, hci₁, hcd₁, he₁⟩
    · cases hi₀; cases hi₁; exact Sigma.ext rfl (heq_of_eq (he₁.trans he₀.symm))
    · exact (CompVertex.not_isExit_of_isSource hs₀ (G.mem_completeComps_iff.mp hc₁)).elim
    · exact (CompVertex.not_isExit_of_isSource hs₁ (G.mem_completeComps_iff.mp hc₀)).elim
    · obtain ⟨j, hj⟩ := hX.pendingChain
      obtain ⟨m₀, rfl, hm₀s⟩ := (hj.2.2.2.2 _ _).mp hp₀
      obtain ⟨m₁, rfl, hm₁s⟩ := (hj.2.2.2.2 _ _).mp hp₁
      have hact := hj.activeComp_eq
      have hcn : G.activeComp X ∉ G.pendingComps X :=
        Finset.disjoint_right.mp (G.disjoint_pendingComps_completeComps X) hc₀
      have hl₀ : m₀.succ = Fin.last _ := by
        by_contra hne
        obtain ⟨m', hm'⟩ := Fin.eq_castSucc_of_ne_last hne
        exact hcn ((hj.2.2.2.1 _).mpr ⟨m', (congrArg j hm').trans hm₀s.symm⟩)
      have hl₁ : m₁.succ = Fin.last _ := by
        by_contra hne
        obtain ⟨m', hm'⟩ := Fin.eq_castSucc_of_ne_last hne
        exact hcn ((hj.2.2.2.1 _).mpr ⟨m', (congrArg j hm').trans hm₁s.symm⟩)
      have hm_eq : m₁ = m₀ := Fin.succ_inj.mp (hl₁.trans hl₀.symm)
      subst hm_eq
      have hb_eq : b₁ = b₀ := CompVertex.callPort.inj (hci₁.symm.trans hci₀)
      subst hb_eq
      have hd_eq : d₁ = d₀ := Subtype.ext (CompVertex.node.inj (hcd₁.symm.trans hcd₀))
      subst hd_eq
      exact Sigma.ext rfl (heq_of_eq (he₁.trans he₀.symm))
  · obtain ⟨hnc, hnl, -⟩ := G.inc_inversion_rsf hX he hX'
    exact hcl.elim hnc hnl


end Flows

attribute [nolint defsWithUnderscore] completeComps pendingComps pendingNext pendingEdge
  completedEdge callDepEdge IsPendingChain activeComp IsCompleteRSF IsLassoedRSF

end RecArrivalGraph

end Papers.arxiv_2310_01004
