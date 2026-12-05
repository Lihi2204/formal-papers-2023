module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.FilterCpHom
public import Papers.arxiv_2301_01696.FineGrainedClique
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Universal Materialization of Beneš Routing Plans into `⊕cp-Hom` Instances

This module implements Phase 2 of the two-phase Beneš embedding:
- `RoutingPlan`: a compact, polynomial-size specification of local equality/clause bit constraints
  per vertex of a pattern graph `Q` and bit-propagation round indices per edge of `Q`.
- `materializePlan plan pad`: expands a `RoutingPlan` into a surjectively `Q`-coloured
  `CpHomInstance` whose vertex states range over `0, ..., pad - 1` (plus one isolated dummy vertex
  per pattern vertex to guarantee surjectivity).
- `colHomCount_materializePlan_pos_iff`: when `Q` has no isolated vertices, the materialized
  `CpHomInstance` admits a colour-preserving homomorphism from `(Q, id)` iff `plan.Satisfiable pad`.
- `exists_computableInO_materializePlan_pow`: a SINGLE universal `(C, D)` runtime/output bound
  for `plan ↦ materializePlan plan (2 ^ plan.rounds)`, independent of the Beneš dimension `d`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem mul_add_div_eq {a b s : ℕ} (hb : b < s) : (a * s + b) / s = a := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem mul_add_mod_eq {a b s : ℕ} (hb : b < s) : (a * s + b) % s = b := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

/-- A compact polynomial-size routing plan over a pattern graph `pattern` with `rounds` bit slots
per pattern vertex, local equality and CNF clause constraints at each vertex index, and propagated
round indices along each undirected edge of `pattern`. -/
@[ext]
structure RoutingPlan where
  /-- Pattern graph `Q`. -/
  pattern : Graph
  /-- Number of routing rounds (bits per pattern vertex). -/
  rounds : ℕ
  /-- For each vertex index `qi`, pairs `(t₁, t₂)` of rounds whose bits must agree. -/
  eqConstraints : List (List (ℕ × ℕ))
  /-- For each vertex index `qi`, CNF clauses of `(round, polarity)` literals. -/
  clauseConstraints : List (List (List (ℕ × Bool)))
  /-- For each edge index `ei` in `pattern.edgeList`, round indices propagated across `ei`. -/
  edgeRounds : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `RoutingPlan` (with all small round indices encoded in unary). -/
enc_structure encRoutingPlan : RoutingPlan where
  pattern : encGraph,
  rounds : encUnary,
  eqConstraints : (encList (encList (encPair encUnary encUnary))),
  clauseConstraints : (encList (encList (encList (encPair encUnary encBool)))),
  edgeRounds : (encList (encList encUnary))

attribute [local fun_prop] encRoutingPlan_pattern_polyTime encRoutingPlan_rounds_polyTime
  encRoutingPlan_eqConstraints_polyTime encRoutingPlan_clauseConstraints_polyTime
  encRoutingPlan_edgeRounds_polyTime encRoutingPlan_mk_polyTime

/-- Local validity of bit-vector state `x` at pattern vertex index `qi`. -/
@[expose]
def RoutingPlan.stateValid (plan : RoutingPlan) (qi x : ℕ) : Bool :=
  (plan.eqConstraints.getD qi []).all (fun p => x.testBit p.1 == x.testBit p.2) &&
  (plan.clauseConstraints.getD qi []).all (fun c =>
    c.any fun lit => x.testBit lit.1 == lit.2)

theorem RoutingPlan.stateValid_def (plan : RoutingPlan) (qi x : ℕ) :
    RoutingPlan.stateValid plan qi x = (
      (plan.eqConstraints.getD qi []).all (fun p => x.testBit p.1 == x.testBit p.2) &&
      (plan.clauseConstraints.getD qi []).all (fun c =>
        c.any fun lit => x.testBit lit.1 == lit.2)) := rfl

/-- Compatibility of states `x` and `y` across edge index `ei` of `plan.pattern.edgeList`. -/
@[expose]
def RoutingPlan.edgeCompat (plan : RoutingPlan) (ei x y : ℕ) : Bool :=
  (plan.edgeRounds.getD ei []).all fun t => x.testBit t == y.testBit t

theorem RoutingPlan.edgeCompat_def (plan : RoutingPlan) (ei x y : ℕ) :
    RoutingPlan.edgeCompat plan ei x y = (
      (plan.edgeRounds.getD ei []).all fun t => x.testBit t == y.testBit t) := rfl

theorem RoutingPlan.edgeCompat_symm (plan : RoutingPlan) (ei x y : ℕ) :
    plan.edgeCompat ei x y = plan.edgeCompat ei y x := by
  unfold RoutingPlan.edgeCompat
  congr 1; funext t
  cases x.testBit t <;> cases y.testBit t <;> rfl

/-- A `RoutingPlan` is satisfiable within state bound `pad` if there is an assignment of a state
`< pad` to each vertex of `plan.pattern` satisfying all local and edge constraints. -/
@[expose]
def RoutingPlan.Satisfiable (plan : RoutingPlan) (pad : ℕ) : Prop :=
  ∃ assign : Fin plan.pattern.distinctVertices.length → ℕ,
    (∀ i, assign i < pad) ∧
    (∀ i, plan.stateValid i.1 (assign i) = true) ∧
    (∀ ei : Fin plan.pattern.edgeList.length,
      let e := plan.pattern.edgeList.getD ei.1 (0, 0)
      plan.edgeCompat ei.1
        (assign ⟨plan.pattern.distinctVertices.idxOf e.1,
          List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr
            (plan.pattern.of_mem_edgeList (plan.pattern.getD_edgeList_mem ei.2)).2.2.1)⟩)
        (assign ⟨plan.pattern.distinctVertices.idxOf e.2,
          List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr
            (plan.pattern.of_mem_edgeList (plan.pattern.getD_edgeList_mem ei.2)).2.2.2)⟩) = true)

/-- Materialize a `RoutingPlan` with state domain `0, ..., pad - 1` into a `CpHomInstance`.
Each vertex index `qi < |V(Q)|` gets valid vertices `qi * (pad + 1) + x` (`x < pad`,
`plan.stateValid qi x = true`) plus one isolated dummy vertex `qi * (pad + 1) + pad`. -/
@[expose]
def materializePlan (plan : RoutingPlan) (pad : ℕ) : CpHomInstance :=
  let qvs := plan.pattern.distinctVertices
  let n := qvs.length
  let es := plan.pattern.edgeList
  let stride := pad + 1
  let validVerts := (List.range n).flatMap fun qi =>
    ((List.range pad).filter fun x => plan.stateValid qi x).map fun x => qi * stride + x
  let dummyVerts := (List.range n).map fun qi => qi * stride + pad
  let validCols := (List.range n).flatMap fun qi =>
    ((List.range pad).filter fun x => plan.stateValid qi x).map fun _ => qvs.getD qi 0
  let hostEdges := (List.range es.length).flatMap fun ei =>
    let e := es.getD ei (0, 0)
    let qi := qvs.idxOf e.1
    let qj := qvs.idxOf e.2
    let xs := (List.range pad).filter fun x => plan.stateValid qi x
    let ys := (List.range pad).filter fun y => plan.stateValid qj y
    xs.flatMap fun x =>
      (ys.filter fun y => plan.edgeCompat ei x y).map fun y =>
        (qi * stride + x, qj * stride + y)
  { pattern := plan.pattern
    host := { vertices := validVerts ++ dummyVerts, edges := hostEdges }
    colList := validCols ++ qvs }

private theorem validVerts_nodup (plan : RoutingPlan) (pad : ℕ) :
    ((List.range plan.pattern.distinctVertices.length).flatMap fun qi =>
      ((List.range pad).filter fun x => plan.stateValid qi x).map
        fun x => qi * (pad + 1) + x).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun qi _ =>
    (List.nodup_range.filter _).map fun _ _ h => Nat.add_left_cancel h, ?_⟩
  refine List.nodup_range.imp_of_mem fun {qi qj} _ _ hne => ?_
  intro v hv1 hv2
  simp only [List.mem_map, List.mem_filter, List.mem_range] at hv1 hv2
  rcases hv1 with ⟨x, ⟨hx, _⟩, rfl⟩
  rcases hv2 with ⟨y, ⟨hy, _⟩, hEq⟩
  have hdiv := congrArg (· / (pad + 1)) hEq
  rw [mul_add_div_eq (by omega : x < pad + 1), mul_add_div_eq (by omega : y < pad + 1)] at hdiv
  exact hne hdiv.symm

theorem materializePlan_vertices_nodup (plan : RoutingPlan) (pad : ℕ) :
    (materializePlan plan pad).host.vertices.Nodup := by
  unfold materializePlan
  dsimp only
  rw [List.nodup_append]
  refine ⟨validVerts_nodup plan pad,
    List.nodup_range.map (fun qi qj h => by
      have hdiv := congrArg (· / (pad + 1)) h
      rw [mul_add_div_eq (by omega : pad < pad + 1),
        mul_add_div_eq (by omega : pad < pad + 1)] at hdiv
      exact hdiv), ?_⟩
  intro a ha b hb hEq
  subst hEq
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at ha hb
  rcases ha with ⟨qi, _, x, ⟨hx, _⟩, rfl⟩
  rcases hb with ⟨qj, _, hEq⟩
  have hmod := congrArg (· % (pad + 1)) hEq
  rw [mul_add_mod_eq (by omega : pad < pad + 1), mul_add_mod_eq (by omega : x < pad + 1)] at hmod
  omega

private theorem validVerts_length_eq_validCols (plan : RoutingPlan) (pad : ℕ) :
    ((List.range plan.pattern.distinctVertices.length).flatMap fun qi =>
      ((List.range pad).filter fun x => plan.stateValid qi x).map
        fun x => qi * (pad + 1) + x).length =
    ((List.range plan.pattern.distinctVertices.length).flatMap fun qi =>
      ((List.range pad).filter fun x => plan.stateValid qi x).map
        fun _ => plan.pattern.distinctVertices.getD qi 0).length := by
  simp only [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun qi _ => by simp

private theorem flatMap_getElem_parallel {α β γ : Type*} (ls : List α)
    (f : α → List β) (g : α → List γ) (hlen : ∀ a ∈ ls, (f a).length = (g a).length)
    (P : α → β → γ → Prop)
    (hP : ∀ a ∈ ls, ∀ j (hj1 : j < (f a).length) (hj2 : j < (g a).length),
      P a (f a)[j] (g a)[j]) :
    ∀ k (hk1 : k < (ls.flatMap f).length) (hk2 : k < (ls.flatMap g).length),
      ∃ a ∈ ls, P a (ls.flatMap f)[k] (ls.flatMap g)[k] := by
  induction ls with
  | nil => intro k hk1 _; simp at hk1
  | cons a t ih =>
    intro k hk1 hk2
    simp only [List.flatMap_cons] at hk1 hk2 ⊢
    have ha_len : (f a).length = (g a).length := hlen a List.mem_cons_self
    by_cases hk : k < (f a).length
    · have hk' : k < (g a).length := by omega
      rw [List.getElem_append_left hk, List.getElem_append_left hk']
      exact ⟨a, List.mem_cons_self, hP a List.mem_cons_self k hk hk'⟩
    · have hk' : ¬(k < (g a).length) := by omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [ha_len]
      have hsub1 : k - (g a).length < (t.flatMap f).length := by
        rw [List.length_append] at hk1; omega
      have hsub2 : k - (g a).length < (t.flatMap g).length := by
        rw [List.length_append] at hk2; omega
      obtain ⟨b, hb, hPb⟩ := ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
        (fun x hx => hP x (List.mem_cons_of_mem _ hx)) (k - (g a).length) hsub1 hsub2
      exact ⟨b, List.mem_cons_of_mem _ hb, hPb⟩

theorem lookupCol_materializePlan_valid (plan : RoutingPlan) (pad : ℕ)
    {qi x : ℕ} (hqi : qi < plan.pattern.distinctVertices.length) (hx : x < pad)
    (hval : plan.stateValid qi x = true) :
    lookupCol (materializePlan plan pad).host (materializePlan plan pad).colList
      (qi * (pad + 1) + x) = plan.pattern.distinctVertices[qi] := by
  simp only [lookupCol_def]; unfold materializePlan
  dsimp only
  set qvs := plan.pattern.distinctVertices
  set validVerts := (List.range qvs.length).flatMap fun qi =>
    ((List.range pad).filter fun x => plan.stateValid qi x).map fun x => qi * (pad + 1) + x
  set dummyVerts := (List.range qvs.length).map fun qi => qi * (pad + 1) + pad
  set validCols := (List.range qvs.length).flatMap fun qi =>
    ((List.range pad).filter fun x => plan.stateValid qi x).map fun _ => qvs.getD qi 0
  have hv_mem : qi * (pad + 1) + x ∈ validVerts :=
    List.mem_flatMap.mpr ⟨qi, List.mem_range.mpr hqi,
      List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_range.mpr hx, hval⟩, rfl⟩⟩
  have hidx_eq : (validVerts ++ dummyVerts).idxOf (qi * (pad + 1) + x) =
      validVerts.idxOf (qi * (pad + 1) + x) := List.idxOf_append_of_mem hv_mem
  have hidx_lt : validVerts.idxOf (qi * (pad + 1) + x) < validVerts.length :=
    List.idxOf_lt_length_of_mem hv_mem
  have hlen_eq : validVerts.length = validCols.length := validVerts_length_eq_validCols plan pad
  have hidx_lt_c : validVerts.idxOf (qi * (pad + 1) + x) < validCols.length := by omega
  rw [hidx_eq, getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hidx_lt_c (by simp)),
    List.getElem_append_left hidx_lt_c]
  obtain ⟨qj, hqj_mem, hpair⟩ := flatMap_getElem_parallel (List.range qvs.length)
    (fun q => ((List.range pad).filter fun y => plan.stateValid q y).map fun y => q * (pad + 1) + y)
    (fun q => ((List.range pad).filter fun y => plan.stateValid q y).map fun _ => qvs.getD q 0)
    (fun q _ => by simp)
    (fun q v c => v / (pad + 1) = q ∧ c = qvs.getD q 0)
    (fun q _ j hj1 hj2 => by
      simp only [List.getElem_map]
      have hylt : (((List.range pad).filter fun y => plan.stateValid q y)[j]'(by
          simpa using hj1)) < pad :=
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem (by simpa using hj1))).1
      exact ⟨mul_add_div_eq (by omega), trivial⟩)
    (validVerts.idxOf (qi * (pad + 1) + x)) hidx_lt hidx_lt_c
  rw [List.getElem_idxOf hidx_lt, mul_add_div_eq (by omega : x < pad + 1)] at hpair
  rw [hpair.2, ← hpair.1, getD_eq_getElem _ _ hqi]

theorem lookupCol_materializePlan_dummy (plan : RoutingPlan) (pad : ℕ)
    {qi : ℕ} (hqi : qi < plan.pattern.distinctVertices.length) :
    lookupCol (materializePlan plan pad).host (materializePlan plan pad).colList
      (qi * (pad + 1) + pad) = plan.pattern.distinctVertices[qi] := by
  simp only [lookupCol_def]; unfold materializePlan
  dsimp only
  set qvs := plan.pattern.distinctVertices
  set validVerts := (List.range qvs.length).flatMap fun qi =>
    ((List.range pad).filter fun x => plan.stateValid qi x).map fun x => qi * (pad + 1) + x
  set dummyVerts := (List.range qvs.length).map fun qi => qi * (pad + 1) + pad
  set validCols := (List.range qvs.length).flatMap fun qi =>
    ((List.range pad).filter fun x => plan.stateValid qi x).map fun _ => qvs.getD qi 0
  have hnot : qi * (pad + 1) + pad ∉ validVerts := by
    intro hmem
    simp only [validVerts, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hmem
    rcases hmem with ⟨qj, _, x, ⟨hx, _⟩, hEq⟩
    have hmod := congrArg (· % (pad + 1)) hEq
    rw [mul_add_mod_eq (by omega : x < pad + 1), mul_add_mod_eq (by omega : pad < pad + 1)] at hmod
    omega
  have hidx_eq : (validVerts ++ dummyVerts).idxOf (qi * (pad + 1) + pad) =
      validVerts.length + dummyVerts.idxOf (qi * (pad + 1) + pad) :=
    List.idxOf_append_of_notMem hnot
  have hdum_idx : dummyVerts.idxOf (qi * (pad + 1) + pad) = qi := by
    have hnod : dummyVerts.Nodup := List.nodup_range.map fun a b h => by
      have hdiv := congrArg (· / (pad + 1)) h
      rw [mul_add_div_eq (by omega : pad < pad + 1),
        mul_add_div_eq (by omega : pad < pad + 1)] at hdiv
      exact hdiv
    have hlt : qi < dummyVerts.length := by simp [dummyVerts, hqi]
    have hget : dummyVerts[qi]'hlt = qi * (pad + 1) + pad := by simp [dummyVerts]
    rw [← hget]
    exact List.Nodup.idxOf_getElem hnod qi hlt
  have hlen_eq : validVerts.length = validCols.length := validVerts_length_eq_validCols plan pad
  rw [hidx_eq, hdum_idx, hlen_eq]
  have hlt : validCols.length + qi < (validCols ++ qvs).length := by
    rw [List.length_append]; omega
  rw [getD_eq_getElem _ _ hlt, List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]; rfl

/-- Every materialized `RoutingPlan` is a valid surjectively `plan.pattern`-coloured instance. -/
theorem materializePlan_validSurjective (plan : RoutingPlan) (pad : ℕ) :
    (materializePlan plan pad).IsValidSurjective := by
  set qvs := plan.pattern.distinctVertices
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    unfold materializePlan at hv
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter] at hv
    rcases hv with ⟨qi, hqi, x, ⟨hx, hval⟩, rfl⟩ | ⟨qi, hqi, rfl⟩
    · rw [lookupCol_materializePlan_valid plan pad hqi hx hval]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hqi)
    · rw [lookupCol_materializePlan_dummy plan pad hqi]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hqi)
  · intro u v _ _ huv
    have hraw := Graph.toSimpleGraph_adj.mp huv
    have hmem : ∀ a b, (a, b) ∈ (materializePlan plan pad).host.edges →
        plan.pattern.toSimpleGraph.Adj
          (lookupCol (materializePlan plan pad).host (materializePlan plan pad).colList a)
          (lookupCol (materializePlan plan pad).host (materializePlan plan pad).colList b) := by
      intro a b hab
      unfold materializePlan at hab
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        Prod.mk.injEq] at hab
      rcases hab with ⟨ei, hei, x, ⟨hx, hval_x⟩, y, ⟨⟨hy, hval_y⟩, _⟩, rfl, rfl⟩
      have he := plan.pattern.of_mem_edgeList (plan.pattern.getD_edgeList_mem hei)
      have hqi : qvs.idxOf (plan.pattern.edgeList.getD ei (0, 0)).1 < qvs.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr he.2.2.1)
      have hqj : qvs.idxOf (plan.pattern.edgeList.getD ei (0, 0)).2 < qvs.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr he.2.2.2)
      rw [lookupCol_materializePlan_valid plan pad hqi hx hval_x,
        lookupCol_materializePlan_valid plan pad hqj hy hval_y,
        List.getElem_idxOf hqi, List.getElem_idxOf hqj]
      exact Graph.toSimpleGraph_adj.mpr ⟨he.2.1, Or.inl he.1⟩
    rcases hraw.2 with h1 | h2
    · exact hmem u v h1
    · exact (hmem v u h2).symm
  · intro w hw
    obtain ⟨qi, hqi, rfl⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr hw)
    refine ⟨qi * (pad + 1) + pad, ?_, lookupCol_materializePlan_dummy plan pad hqi⟩
    unfold materializePlan
    exact List.mem_append_right _ (List.mem_map.mpr ⟨qi, List.mem_range.mpr hqi, rfl⟩)

theorem materializePlan_distinctVertices_length_le (plan : RoutingPlan) (pad : ℕ) :
    (materializePlan plan pad).host.distinctVertices.length ≤
      plan.pattern.distinctVertices.length * (pad + 1) := by
  have hlen : (materializePlan plan pad).host.distinctVertices.length ≤
      (materializePlan plan pad).host.vertices.length := by
    rw [Graph.length_distinctVertices]; exact List.toFinset_card_le _
  refine hlen.trans ?_
  unfold materializePlan
  dsimp only
  rw [List.length_append, List.length_flatMap, List.length_map, List.length_range]
  have hsum : ((List.range plan.pattern.distinctVertices.length).map fun qi =>
      (((List.range pad).filter fun x => plan.stateValid qi x).map
        fun x => qi * (pad + 1) + x).length).sum ≤
      plan.pattern.distinctVertices.length * pad := by
    have hle : ∀ qi ∈ List.range plan.pattern.distinctVertices.length,
        (((List.range pad).filter fun x => plan.stateValid qi x).map
          fun x => qi * (pad + 1) + x).length ≤ pad := fun qi _ => by
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hgen : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ a ∈ l, f a ≤ pad) →
      (l.map f).sum ≤ l.length * pad := by
      intro l f hf
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hf a List.mem_cons_self
        have h2 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
        omega
    simpa [List.length_range] using hgen _ _ hle
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem graphSize_materializePlan_le (plan : RoutingPlan) (pad : ℕ) :
    let N := plan.pattern.distinctVertices.length * (pad + 1)
    graphSize (materializePlan plan pad).host ≤ N + N ^ 2 := by
  intro N
  have hV := materializePlan_distinctVertices_length_le plan pad
  have h1 := graphSize_le_distinctVertices_sq (materializePlan plan pad).host
  have h2 : (materializePlan plan pad).host.distinctVertices.length ^ 2 ≤ N ^ 2 :=
    Nat.pow_le_pow_left hV 2
  omega

/-- When `plan.pattern` has no isolated vertices, the materialized `CpHomInstance` admits a
colour-preserving homomorphism from `(plan.pattern, id)` iff `plan.Satisfiable pad`. -/
theorem colHomCount_materializePlan_pos_iff (plan : RoutingPlan) (pad : ℕ)
    (hNoIso : NoIsolated plan.pattern.induced) :
    0 < colHomCount (QColouredGraph.id plan.pattern.induced)
        ((materializePlan plan pad).toQColoured (materializePlan_validSurjective plan pad)) ↔
      plan.Satisfiable pad := by
  have hFin : Finite (ColHom (QColouredGraph.id plan.pattern.induced)
      ((materializePlan plan pad).toQColoured (materializePlan_validSurjective plan pad))) :=
    Finite.of_injective (fun f => (f.toHom : _ → _)) fun f₁ f₂ hEq => by
      ext w; exact congrArg Subtype.val (congrFun hEq w)
  change 0 < Nat.card (ColHom (QColouredGraph.id plan.pattern.induced)
      ((materializePlan plan pad).toQColoured (materializePlan_validSurjective plan pad))) ↔ _
  rw [Nat.card_pos_iff]
  refine ⟨fun ⟨⟨f⟩, _⟩ => ?_, fun hsat => ⟨?_, hFin⟩⟩
  · set qvs := plan.pattern.distinctVertices
    have hf_valid : ∀ q : {u // u ∈ plan.pattern.vertices},
        ∃ qi < qvs.length, ∃ x < pad, plan.stateValid qi x = true ∧
          (f.toHom q).1 = qi * (pad + 1) + x := fun q => by
      obtain ⟨q', hqq'⟩ := hNoIso q
      have hadj := f.toHom.map_rel hqq'
      have hraw := Graph.toSimpleGraph_adj.mp hadj
      rcases hraw.2 with h1 | h2
      · unfold materializePlan at h1
        simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
          Prod.mk.injEq] at h1
        rcases h1 with ⟨ei, hei, x, ⟨hx, hvalx⟩, _, _, hEq, _⟩
        have he := plan.pattern.of_mem_edgeList (plan.pattern.getD_edgeList_mem hei)
        have hqi : qvs.idxOf (plan.pattern.edgeList.getD ei (0, 0)).1 < qvs.length :=
          List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr he.2.2.1)
        exact ⟨_, hqi, x, hx, hvalx, hEq.symm⟩
      · unfold materializePlan at h2
        simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
          Prod.mk.injEq] at h2
        rcases h2 with ⟨ei, hei, _, _, y, ⟨⟨hy, hvaly⟩, _⟩, _, hEq⟩
        have he := plan.pattern.of_mem_edgeList (plan.pattern.getD_edgeList_mem hei)
        have hqj : qvs.idxOf (plan.pattern.edgeList.getD ei (0, 0)).2 < qvs.length :=
          List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr he.2.2.2)
        exact ⟨_, hqj, y, hy, hvaly, hEq.symm⟩
    have hf_exact : ∀ i : Fin qvs.length,
        ∃ x < pad, plan.stateValid i.1 x = true ∧
          (f.toHom ⟨qvs[i.1], Graph.mem_distinctVertices.mp (List.getElem_mem i.2)⟩).1 =
            i.1 * (pad + 1) + x := fun i => by
      obtain ⟨qi, hqi, x, hx, hval, hEq⟩ :=
        hf_valid ⟨qvs[i.1], Graph.mem_distinctVertices.mp (List.getElem_mem i.2)⟩
      have hcol : lookupCol (materializePlan plan pad).host (materializePlan plan pad).colList
          (f.toHom ⟨qvs[i.1], Graph.mem_distinctVertices.mp (List.getElem_mem i.2)⟩).1 =
          qvs[i.1] := congrArg Subtype.val
        (f.col_comp ⟨qvs[i.1], Graph.mem_distinctVertices.mp (List.getElem_mem i.2)⟩)
      rw [hEq, lookupCol_materializePlan_valid plan pad hqi hx hval] at hcol
      have hqi_eq : qi = i.1 :=
        (List.Nodup.getElem_inj_iff plan.pattern.nodup_distinctVertices).mp hcol
      subst hqi_eq
      exact ⟨x, hx, hval, hEq⟩
    let assign : Fin qvs.length → ℕ := fun i => (hf_exact i).choose
    refine ⟨assign, fun i => (hf_exact i).choose_spec.1, fun i => (hf_exact i).choose_spec.2.1, ?_⟩
    intro ei
    set e := plan.pattern.edgeList.getD ei.1 (0, 0)
    have he := plan.pattern.of_mem_edgeList (plan.pattern.getD_edgeList_mem ei.2)
    have hqi : qvs.idxOf e.1 < qvs.length :=
      List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr he.2.2.1)
    have hqj : qvs.idxOf e.2 < qvs.length :=
      List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr he.2.2.2)
    let i : Fin qvs.length := ⟨qvs.idxOf e.1, hqi⟩
    let j : Fin qvs.length := ⟨qvs.idxOf e.2, hqj⟩
    have hfi := (hf_exact i).choose_spec.2.2
    have hfj := (hf_exact j).choose_spec.2.2
    have hxi : assign i < pad := (hf_exact i).choose_spec.1
    have hxj : assign j < pad := (hf_exact j).choose_spec.1
    have hqi_val : qvs[i.1] = e.1 := List.getElem_idxOf hqi
    have hqj_val : qvs[j.1] = e.2 := List.getElem_idxOf hqj
    have hadjQ : plan.pattern.induced.Adj
        ⟨qvs[i.1], Graph.mem_distinctVertices.mp (List.getElem_mem i.2)⟩
        ⟨qvs[j.1], Graph.mem_distinctVertices.mp (List.getElem_mem j.2)⟩ := by
      refine (plan.pattern.induced_adj.trans plan.pattern.toSimpleGraph_adj).mpr ?_
      dsimp only
      rw [hqi_val, hqj_val]
      exact ⟨he.2.1, Or.inl he.1⟩
    have hadjH := Graph.toSimpleGraph_adj.mp
      ((materializePlan plan pad).host.induced_adj.mp (f.toHom.map_rel hadjQ))
    rw [hfi, hfj] at hadjH
    have extract : ∀ a b : Fin qvs.length, ∀ xa xb : ℕ, xa < pad → xb < pad →
        (a.1 * (pad + 1) + xa, b.1 * (pad + 1) + xb) ∈ (materializePlan plan pad).host.edges →
        ∃ ej : Fin plan.pattern.edgeList.length,
          (plan.pattern.edgeList.getD ej.1 (0, 0) = (qvs[a.1], qvs[b.1])) ∧
          plan.edgeCompat ej.1 xa xb = true := fun a b xa xb hxa hxb hmem => by
      unfold materializePlan at hmem
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨ej, hej, x', ⟨hx', _⟩, y', ⟨⟨hy', _⟩, hcomp⟩, hEq1, hEq2⟩
      have hdiv1 := congrArg (· / (pad + 1)) hEq1
      have hmod1 := congrArg (· % (pad + 1)) hEq1
      have hdiv2 := congrArg (· / (pad + 1)) hEq2
      have hmod2 := congrArg (· % (pad + 1)) hEq2
      rw [mul_add_div_eq (by omega : x' < pad + 1),
        mul_add_div_eq (by omega : xa < pad + 1)] at hdiv1
      rw [mul_add_mod_eq (by omega : x' < pad + 1),
        mul_add_mod_eq (by omega : xa < pad + 1)] at hmod1
      rw [mul_add_div_eq (by omega : y' < pad + 1),
        mul_add_div_eq (by omega : xb < pad + 1)] at hdiv2
      rw [mul_add_mod_eq (by omega : y' < pad + 1),
        mul_add_mod_eq (by omega : xb < pad + 1)] at hmod2
      subst hmod1; subst hmod2
      have hej_mem := plan.pattern.of_mem_edgeList (plan.pattern.getD_edgeList_mem hej)
      have h1_lt : qvs.idxOf (plan.pattern.edgeList.getD ej (0, 0)).1 < qvs.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hej_mem.2.2.1)
      have h2_lt : qvs.idxOf (plan.pattern.edgeList.getD ej (0, 0)).2 < qvs.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hej_mem.2.2.2)
      refine ⟨⟨ej, hej⟩, Prod.ext ?_ ?_, hcomp⟩
      · exact (List.getElem_idxOf h1_lt).symm.trans (by congr 1)
      · exact (List.getElem_idxOf h2_lt).symm.trans (by congr 1)
    rcases hadjH.2 with h1 | h2
    · obtain ⟨ej, hej_eq, hcomp⟩ := extract i j (assign i) (assign j) hxi hxj h1
      rw [hqi_val, hqj_val] at hej_eq
      have hej_idx : ej.1 = ei.1 :=
        plan.pattern.eq_of_getD_edgeList ej.2 ei.2 (Or.inl hej_eq)
      rwa [hej_idx] at hcomp
    · obtain ⟨ej, hej_eq, hcomp⟩ := extract j i (assign j) (assign i) hxj hxi h2
      rw [hqi_val, hqj_val] at hej_eq
      have hej_idx : ej.1 = ei.1 :=
        plan.pattern.eq_of_getD_edgeList ej.2 ei.2 (Or.inr hej_eq)
      rw [hej_idx, RoutingPlan.edgeCompat_symm] at hcomp
      exact hcomp
  · set qvs := plan.pattern.distinctVertices
    rcases hsat with ⟨assign, hlt, hval, hedge⟩
    let idxOfQ : {u // u ∈ plan.pattern.vertices} → Fin qvs.length := fun q =>
      ⟨qvs.idxOf q.1, List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr q.2)⟩
    refine ⟨{
      toHom :=
        { toFun := fun q =>
            let i := idxOfQ q
            ⟨i.1 * (pad + 1) + assign i, by
              unfold materializePlan
              refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
                List.mem_map.mpr ⟨assign i, List.mem_filter.mpr
                  ⟨List.mem_range.mpr (hlt i), hval i⟩, rfl⟩⟩)⟩
          map_rel' := fun {q₁ q₂} hq => by
            set i₁ := idxOfQ q₁
            set i₂ := idxOfQ q₂
            have hne_q : q₁.1 ≠ q₂.1 := (Graph.toSimpleGraph_adj.mp hq).1
            have hne_i : i₁.1 ≠ i₂.1 := fun h => by
              have h1 : qvs[i₁.1] = q₁.1 := List.getElem_idxOf i₁.2
              have h2 : qvs[i₂.1] = q₂.1 := List.getElem_idxOf i₂.2
              exact hne_q (by rw [← h1, ← h2]; simp [h])
            have hlt1 := hlt i₁
            have hlt2 := hlt i₂
            have hne_v : i₁.1 * (pad + 1) + assign i₁ ≠ i₂.1 * (pad + 1) + assign i₂ := fun h => by
              have hdiv := congrArg (· / (pad + 1)) h
              rw [mul_add_div_eq (by omega : assign i₁ < pad + 1),
                mul_add_div_eq (by omega : assign i₂ < pad + 1)] at hdiv
              exact hne_i hdiv
            refine Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne_v, ?_⟩)
            rcases plan.pattern.exists_mem_edgeList hq with hmem1 | hmem2
            · obtain ⟨ei, hei, hget⟩ := plan.pattern.exists_getD_edgeList hmem1
              left
              unfold materializePlan
              refine List.mem_flatMap.mpr ⟨ei, List.mem_range.mpr hei, ?_⟩
              have hc := hedge ⟨ei, hei⟩
              simp only [hget] at hc ⊢
              exact List.mem_flatMap.mpr ⟨assign i₁,
                List.mem_filter.mpr ⟨List.mem_range.mpr (hlt i₁), hval i₁⟩,
                List.mem_map.mpr ⟨assign i₂,
                  List.mem_filter.mpr ⟨List.mem_filter.mpr
                    ⟨List.mem_range.mpr (hlt i₂), hval i₂⟩, hc⟩, rfl⟩⟩
            · obtain ⟨ei, hei, hget⟩ := plan.pattern.exists_getD_edgeList hmem2
              right
              unfold materializePlan
              refine List.mem_flatMap.mpr ⟨ei, List.mem_range.mpr hei, ?_⟩
              have hc := hedge ⟨ei, hei⟩
              simp only [hget] at hc ⊢
              exact List.mem_flatMap.mpr ⟨assign i₂,
                List.mem_filter.mpr ⟨List.mem_range.mpr (hlt i₂), hval i₂⟩,
                List.mem_map.mpr ⟨assign i₁,
                  List.mem_filter.mpr ⟨List.mem_filter.mpr
                    ⟨List.mem_range.mpr (hlt i₁), hval i₁⟩, hc⟩, rfl⟩⟩ }
      col_comp := fun q => by
        apply Subtype.ext
        change lookupCol (materializePlan plan pad).host (materializePlan plan pad).colList
          ((idxOfQ q).1 * (pad + 1) + assign (idxOfQ q)) = q.1
        rw [lookupCol_materializePlan_valid plan pad (idxOfQ q).2 (hlt _) (hval _)]
        exact List.getElem_idxOf (idxOfQ q).2 }⟩

/-! ### Polynomial-Time Computability & Universal Exponential Materialization Bound -/

private theorem computableInPolyTime_boolBeq {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f enc encBool)
    (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun a => f a == g a) enc encBool :=
  (ComputableInPolyTime.of_finite fun p : Bool × Bool => p.1 == p.2).comp (hf.prod hg)

private theorem computableInPolyTime_stateValid :
    ComputableInPolyTime (fun q : (RoutingPlan × ℕ) × ℕ => q.1.1.stateValid q.1.2 q.2)
      (encPair (encPair encRoutingPlan encUnary) encUnary) encBool := by
  let encA := encPair encRoutingPlan encUnary
  let encQ := encPair encA encUnary
  have hplan := (ComputableInPolyTime.fst encRoutingPlan encUnary).comp
    (ComputableInPolyTime.fst encA encUnary)
  have hqi := (ComputableInPolyTime.snd encRoutingPlan encUnary).comp
    (ComputableInPolyTime.fst encA encUnary)
  have hx := ComputableInPolyTime.snd encA encUnary
  have heqs : ComputableInPolyTime
      (fun q : (RoutingPlan × ℕ) × ℕ => q.1.1.eqConstraints.getD q.1.2 [])
      encQ (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.listGetDWithInput (encRoutingPlan_eqConstraints_polyTime hplan) hqi []
  have hpart1 : ComputableInPolyTime
      (fun q : (RoutingPlan × ℕ) × ℕ =>
        (q.1.1.eqConstraints.getD q.1.2 []).all fun p => q.2.testBit p.1 == q.2.testBit p.2)
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput
      (test := fun (q : (RoutingPlan × ℕ) × ℕ) (p : ℕ × ℕ) =>
        q.2.testBit p.1 == q.2.testBit p.2) heqs ?_
    have hx' := hx.comp (ComputableInPolyTime.fst encQ (encPair encUnary encUnary))
    have hp1 := (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.snd encQ (encPair encUnary encUnary))
    have hp2 := (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encQ (encPair encUnary encUnary))
    exact computableInPolyTime_boolBeq
      (ComputableInPolyTime.unary_testBit' hx' hp1)
      (ComputableInPolyTime.unary_testBit' hx' hp2)
  have hcls : ComputableInPolyTime
      (fun q : (RoutingPlan × ℕ) × ℕ => q.1.1.clauseConstraints.getD q.1.2 [])
      encQ (encList (encList (encPair encUnary encBool))) :=
    ComputableInPolyTime.listGetDWithInput (encRoutingPlan_clauseConstraints_polyTime hplan) hqi []
  have hpart2 : ComputableInPolyTime
      (fun q : (RoutingPlan × ℕ) × ℕ =>
        (q.1.1.clauseConstraints.getD q.1.2 []).all fun c =>
          c.any fun lit => q.2.testBit lit.1 == lit.2)
      encQ encBool := by
    let encC := encList (encPair encUnary encBool)
    refine ComputableInPolyTime.allWithInput
      (test := fun (q : (RoutingPlan × ℕ) × ℕ) (c : List (ℕ × Bool)) =>
        c.any fun lit => q.2.testBit lit.1 == lit.2) hcls ?_
    refine ComputableInPolyTime.anyWithInput
      (test := fun (r : ((RoutingPlan × ℕ) × ℕ) × List (ℕ × Bool)) (lit : ℕ × Bool) =>
        r.1.2.testBit lit.1 == lit.2) (ComputableInPolyTime.snd encQ encC) ?_
    let encR := encPair encQ encC
    have hx'' := hx.comp
      ((ComputableInPolyTime.fst encQ encC).comp
        (ComputableInPolyTime.fst encR (encPair encUnary encBool)))
    have hlit1 := (ComputableInPolyTime.fst encUnary encBool).comp
      (ComputableInPolyTime.snd encR (encPair encUnary encBool))
    have hlit2 := (ComputableInPolyTime.snd encUnary encBool).comp
      (ComputableInPolyTime.snd encR (encPair encUnary encBool))
    exact computableInPolyTime_boolBeq
      (ComputableInPolyTime.unary_testBit' hx'' hlit1) hlit2
  exact ComputableInPolyTime.bool_and' hpart1 hpart2

private theorem computableInPolyTime_edgeCompat :
    ComputableInPolyTime
      (fun q : ((RoutingPlan × ℕ) × ℕ) × ℕ => q.1.1.1.edgeCompat q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encRoutingPlan encUnary) encUnary) encUnary) encBool := by
  let encA := encPair encRoutingPlan encUnary
  let encB := encPair encA encUnary
  let encQ := encPair encB encUnary
  have hplan := (ComputableInPolyTime.fst encRoutingPlan encUnary).comp
    ((ComputableInPolyTime.fst encA encUnary).comp (ComputableInPolyTime.fst encB encUnary))
  have hei := (ComputableInPolyTime.snd encRoutingPlan encUnary).comp
    ((ComputableInPolyTime.fst encA encUnary).comp (ComputableInPolyTime.fst encB encUnary))
  have hx := (ComputableInPolyTime.snd encA encUnary).comp (ComputableInPolyTime.fst encB encUnary)
  have hy := ComputableInPolyTime.snd encB encUnary
  have hrds : ComputableInPolyTime
      (fun q : ((RoutingPlan × ℕ) × ℕ) × ℕ => q.1.1.1.edgeRounds.getD q.1.1.2 [])
      encQ (encList encUnary) :=
    ComputableInPolyTime.listGetDWithInput (encRoutingPlan_edgeRounds_polyTime hplan) hei []
  refine ComputableInPolyTime.allWithInput
    (test := fun (q : ((RoutingPlan × ℕ) × ℕ) × ℕ) (t : ℕ) => q.1.2.testBit t == q.2.testBit t)
    hrds ?_
  have hx' := hx.comp (ComputableInPolyTime.fst encQ encUnary)
  have hy' := hy.comp (ComputableInPolyTime.fst encQ encUnary)
  have ht := ComputableInPolyTime.snd encQ encUnary
  exact computableInPolyTime_boolBeq
    (ComputableInPolyTime.unary_testBit' hx' ht)
    (ComputableInPolyTime.unary_testBit' hy' ht)

/-- Polynomial-time computability of `materializePlan` in `(plan, pad)` (with `pad` in unary). -/
theorem computableInPolyTime_materializePlan :
    ComputableInPolyTime (fun p : RoutingPlan × ℕ => materializePlan p.1 p.2)
      (encPair encRoutingPlan encUnary) encCpHomInstance := by
  let encP := encPair encRoutingPlan encUnary
  have hplan := ComputableInPolyTime.fst encRoutingPlan encUnary
  have hpad := ComputableInPolyTime.snd encRoutingPlan encUnary
  have hpat := encRoutingPlan_pattern_polyTime hplan
  have hqvs := Graph.computableInPolyTime_distinctVertices.comp hpat
  have hn := (ComputableInPolyTime.length (enc := encNat)).comp hqvs
  have hnrange := ComputableInPolyTime.range.comp hn
  have hes := Graph.computableInPolyTime_edgeList.comp hpat
  have hstride := ComputableInPolyTime.unary_add' hpad (ComputableInPolyTime.const 1)
  have hvalidStates : ComputableInPolyTime
      (fun q : (RoutingPlan × ℕ) × ℕ =>
        (List.range q.1.2).filter fun x => q.1.1.stateValid q.2 x)
      (encPair encP encUnary) (encList encUnary) := by
    let encQ := encPair encP encUnary
    have hprange := ComputableInPolyTime.range.comp
      (hpad.comp (ComputableInPolyTime.fst encP encUnary))
    refine ComputableInPolyTime.filterWithInput
      (test := fun (q : (RoutingPlan × ℕ) × ℕ) (x : ℕ) => q.1.1.stateValid q.2 x) hprange ?_
    let encR := encPair encQ encUnary
    have hpl := (hplan.comp (ComputableInPolyTime.fst encP encUnary)).comp
      (ComputableInPolyTime.fst encQ encUnary)
    have hqi := (ComputableInPolyTime.snd encP encUnary).comp
      (ComputableInPolyTime.fst encQ encUnary)
    have hx := ComputableInPolyTime.snd encQ encUnary
    exact computableInPolyTime_stateValid.comp ((hpl.prod hqi).prod hx)
  have hvalidVerts : ComputableInPolyTime
      (fun p : RoutingPlan × ℕ =>
        (List.range p.1.pattern.distinctVertices.length).flatMap fun qi =>
          ((List.range p.2).filter fun x => p.1.stateValid qi x).map
            fun x => qi * (p.2 + 1) + x)
      encP (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput
      (f := fun (p : RoutingPlan × ℕ) (qi : ℕ) =>
        ((List.range p.2).filter fun x => p.1.stateValid qi x).map
          fun x => qi * (p.2 + 1) + x) hnrange ?_
    let encQ := encPair encP encUnary
    refine ComputableInPolyTime.mapWithInput
      (f := fun (q : (RoutingPlan × ℕ) × ℕ) (x : ℕ) => q.2 * (q.1.2 + 1) + x) hvalidStates ?_
    have hqi := (ComputableInPolyTime.snd encP encUnary).comp
      (ComputableInPolyTime.fst encQ encUnary)
    have hstr := (hstride.comp (ComputableInPolyTime.fst encP encUnary)).comp
      (ComputableInPolyTime.fst encQ encUnary)
    have hx := ComputableInPolyTime.snd encQ encUnary
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hqi hstr) hx)
  have hdummyVerts : ComputableInPolyTime
      (fun p : RoutingPlan × ℕ =>
        (List.range p.1.pattern.distinctVertices.length).map fun qi => qi * (p.2 + 1) + p.2)
      encP (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput
      (f := fun (p : RoutingPlan × ℕ) (qi : ℕ) => qi * (p.2 + 1) + p.2) hnrange ?_
    have hqi := ComputableInPolyTime.snd encP encUnary
    have hstr := hstride.comp (ComputableInPolyTime.fst encP encUnary)
    have hp := hpad.comp (ComputableInPolyTime.fst encP encUnary)
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hqi hstr) hp)
  have hverts := ComputableInPolyTime.listAppend' hvalidVerts hdummyVerts
  have hvalidCols : ComputableInPolyTime
      (fun p : RoutingPlan × ℕ =>
        (List.range p.1.pattern.distinctVertices.length).flatMap fun qi =>
          ((List.range p.2).filter fun x => p.1.stateValid qi x).map
            fun _ => p.1.pattern.distinctVertices.getD qi 0)
      encP (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput
      (f := fun (p : RoutingPlan × ℕ) (qi : ℕ) =>
        ((List.range p.2).filter fun x => p.1.stateValid qi x).map
          fun _ => p.1.pattern.distinctVertices.getD qi 0) hnrange ?_
    let encQ := encPair encP encUnary
    refine ComputableInPolyTime.mapWithInput
      (f := fun (q : (RoutingPlan × ℕ) × ℕ) (_ : ℕ) =>
        q.1.1.pattern.distinctVertices.getD q.2 0) hvalidStates ?_
    have hqvsR := (hqvs.comp (ComputableInPolyTime.fst encP encUnary)).comp
      (ComputableInPolyTime.fst encQ encUnary)
    have hqiR := (ComputableInPolyTime.snd encP encUnary).comp
      (ComputableInPolyTime.fst encQ encUnary)
    exact ComputableInPolyTime.listGetDWithInput hqvsR hqiR 0
  have hcols := ComputableInPolyTime.listAppend' hvalidCols hqvs
  have herange := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hes)
  have hedges : ComputableInPolyTime
      (fun p : RoutingPlan × ℕ =>
        let qvs := p.1.pattern.distinctVertices
        let es := p.1.pattern.edgeList
        let stride := p.2 + 1
        (List.range es.length).flatMap fun ei =>
          let e := es.getD ei (0, 0)
          let qi := qvs.idxOf e.1
          let qj := qvs.idxOf e.2
          let xs := (List.range p.2).filter fun x => p.1.stateValid qi x
          let ys := (List.range p.2).filter fun y => p.1.stateValid qj y
          xs.flatMap fun x =>
            (ys.filter fun y => p.1.edgeCompat ei x y).map fun y =>
              (qi * stride + x, qj * stride + y))
      encP (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput
      (f := fun (p : RoutingPlan × ℕ) (ei : ℕ) =>
        let qvs := p.1.pattern.distinctVertices
        let e := p.1.pattern.edgeList.getD ei (0, 0)
        let qi := qvs.idxOf e.1
        let qj := qvs.idxOf e.2
        let xs := (List.range p.2).filter fun x => p.1.stateValid qi x
        let ys := (List.range p.2).filter fun y => p.1.stateValid qj y
        xs.flatMap fun x =>
          (ys.filter fun y => p.1.edgeCompat ei x y).map fun y =>
            (qi * (p.2 + 1) + x, qj * (p.2 + 1) + y)) herange ?_
    let encQ := encPair encP encUnary
    have hpQ := ComputableInPolyTime.fst encP encUnary
    have heiQ := ComputableInPolyTime.snd encP encUnary
    have hqvsQ := hqvs.comp hpQ
    have hesQ := hes.comp hpQ
    have heQ := ComputableInPolyTime.listGetDWithInput hesQ heiQ (0, 0)
    have hqiQ : ComputableInPolyTime
        (fun q : (RoutingPlan × ℕ) × ℕ =>
          q.1.1.pattern.distinctVertices.idxOf (q.1.1.pattern.edgeList.getD q.2 (0, 0)).1)
        encQ encUnary :=
      ComputableInPolyTime.idxOfWithInput hqvsQ
        ((ComputableInPolyTime.fst encNat encNat).comp heQ)
    have hqjQ : ComputableInPolyTime
        (fun q : (RoutingPlan × ℕ) × ℕ =>
          q.1.1.pattern.distinctVertices.idxOf (q.1.1.pattern.edgeList.getD q.2 (0, 0)).2)
        encQ encUnary :=
      ComputableInPolyTime.idxOfWithInput hqvsQ
        ((ComputableInPolyTime.snd encNat encNat).comp heQ)
    have hxsQ := hvalidStates.comp (hpQ.prod hqiQ)
    have hysQ := hvalidStates.comp (hpQ.prod hqjQ)
    refine ComputableInPolyTime.flatMapWithInput
      (f := fun (q : (RoutingPlan × ℕ) × ℕ) (x : ℕ) =>
        let qvs := q.1.1.pattern.distinctVertices
        let e := q.1.1.pattern.edgeList.getD q.2 (0, 0)
        let qi := qvs.idxOf e.1
        let qj := qvs.idxOf e.2
        let ys := (List.range q.1.2).filter fun y => q.1.1.stateValid qj y
        (ys.filter fun y => q.1.1.edgeCompat q.2 x y).map fun y =>
          (qi * (q.1.2 + 1) + x, qj * (q.1.2 + 1) + y)) hxsQ ?_
    let encR := encPair encQ encUnary
    have hqR := ComputableInPolyTime.fst encQ encUnary
    have hxR := ComputableInPolyTime.snd encQ encUnary
    have hysR := hysQ.comp hqR
    have hfiltY : ComputableInPolyTime
        (fun r : ((RoutingPlan × ℕ) × ℕ) × ℕ =>
          let qvs := r.1.1.1.pattern.distinctVertices
          let e := r.1.1.1.pattern.edgeList.getD r.1.2 (0, 0)
          let qj := qvs.idxOf e.2
          ((List.range r.1.1.2).filter fun y => r.1.1.1.stateValid qj y).filter
            fun y => r.1.1.1.edgeCompat r.1.2 r.2 y)
        encR (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (test := fun (r : ((RoutingPlan × ℕ) × ℕ) × ℕ) (y : ℕ) =>
          r.1.1.1.edgeCompat r.1.2 r.2 y) hysR ?_
      have hplS := ((hplan.comp hpQ).comp hqR).comp (ComputableInPolyTime.fst encR encUnary)
      have heiS := (heiQ.comp hqR).comp (ComputableInPolyTime.fst encR encUnary)
      have hxS := hxR.comp (ComputableInPolyTime.fst encR encUnary)
      have hyS := ComputableInPolyTime.snd encR encUnary
      exact computableInPolyTime_edgeCompat.comp (((hplS.prod heiS).prod hxS).prod hyS)
    refine ComputableInPolyTime.mapWithInput
      (f := fun (r : ((RoutingPlan × ℕ) × ℕ) × ℕ) (y : ℕ) =>
        let qvs := r.1.1.1.pattern.distinctVertices
        let e := r.1.1.1.pattern.edgeList.getD r.1.2 (0, 0)
        (qvs.idxOf e.1 * (r.1.1.2 + 1) + r.2, qvs.idxOf e.2 * (r.1.1.2 + 1) + y)) hfiltY ?_
    have hqiS := (hqiQ.comp hqR).comp (ComputableInPolyTime.fst encR encUnary)
    have hqjS := (hqjQ.comp hqR).comp (ComputableInPolyTime.fst encR encUnary)
    have hstrS := ((hstride.comp hpQ).comp hqR).comp (ComputableInPolyTime.fst encR encUnary)
    have hxS := hxR.comp (ComputableInPolyTime.fst encR encUnary)
    have hyS := ComputableInPolyTime.snd encR encUnary
    have hu := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hqiS hstrS) hxS)
    have hv := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hqjS hstrS) hyS)
    exact hu.prod hv
  exact encCpHomInstance_mk_polyTime hpat (encGraph_mk_polyTime hverts hedges) hcols

/-- **Universal Exponential Materialization Bound**: there exist absolute constants `C, D : ℕ`
(independent of the pattern graph `Q` or Beneš dimension `d`) such that
`plan ↦ materializePlan plan (2 ^ plan.rounds)` is computable in time and output length
`O(2 ^ (D * plan.rounds) * (|encRoutingPlan plan| + 1) ^ D)`. -/
theorem exists_computableInO_materializePlan_pow :
    ∃ C D : ℕ,
      ComputableInO (fun plan : RoutingPlan => materializePlan plan (2 ^ plan.rounds))
        encRoutingPlan encCpHomInstance
        (fun plan => C * 2 ^ (D * plan.rounds) * ((encRoutingPlan plan).length + 1) ^ D)
        (fun plan => C * 2 ^ (D * plan.rounds) * ((encRoutingPlan plan).length + 1) ^ D) :=
  ComputableInPolyTime.exists_computableInO_pad computableInPolyTime_materializePlan
    (encRoutingPlan_rounds_polyTime (ComputableInPolyTime.id' (encIn := encRoutingPlan)))

end Papers.arxiv_2301_01696
