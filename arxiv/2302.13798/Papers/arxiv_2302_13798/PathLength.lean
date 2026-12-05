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

public import Papers.arxiv_2302_13798.TransferLoad
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Simple Path Length Bounds in `G` and `G_f` (`arXiv:2302.13798`, Proposition 4)

This module formalizes **Proposition 4** (`main.tex`, lines 325–330) on the maximum length of
simple paths in `G` and in the residual graph `G_f`:

1. **In `G(s)` itself**, every simple forward path has length at most `4` (hence `≤ 4N` whenever
   `N ≥ 1`), because `G(s)` is a 5-layer directed acyclic graph.
2. **In `G_f`**, the literal `≤ 4N` bound stated in Proposition 4 of `arXiv:2302.13798` does not
   hold in general, even when `f` is a maximal flow of value `ρ_N · P` with no outgoing arcs from
   `s` in `G_f` (see `Papers/arxiv_2302_13798/README.md`, `## Formalization Notes`):
   * When `ρ_Z < ρ_N`, a simple path can traverse both `p+` and `p-` within a single partition,
     placing up to `6` arcs between successive node vertices `n` and up to `5` arcs before the
     first and after the last node vertex (`6N + 4` in total; counterexample with `N = 3`,
     `Z = 3`, `P = 4`, `ρ_N = 2`, `ρ_Z = 1`, path length `22 > 12 = 4N`).
   * Even when `ρ_Z = ρ_N` (so `p-` has no incident arcs), boundary segments before the first and
     after the last node vertex add `+2` arcs (`4N + 2` in total; counterexample with `N = 2`,
     `Z = 2`, `P = 4`, `ρ_N = ρ_Z = 1`, path length `10 > 8 = 4N`).
3. **Sharp repaired bounds**: for every flow `f` in `G(s)` with `f.value = ρ_N · P`, every simple
   path in `G_f` has length at most `6N + 4` (and at most `4N + 2` when `ρ_Z = ρ_N`), and every
   negative simple cycle has length at most `6N` (and at most `4N` when `ρ_Z = ρ_N`). Thus
   `6N + 4` Bellman–Ford relaxation rounds (still `O(N)`) suffice for exact negative-cycle
   detection, preserving the `O(N · #E) = O(N² P)` and `O(N² P²)` complexity bounds.

## Main results

* `Cluster.forwardSimplePath_length_le_four`, `Cluster.forwardSimplePath_length_le_four_mul_card`:
  simple paths in `G(s)` have length `≤ 4` (and `≤ 4N` when `Nonempty Node`).
* `Cluster.residualSimplePath_length_le_six_mul_add_four`: sharp general bound `≤ 6N + 4` for
  simple paths in `G_f`.
* `Cluster.residualSimplePath_length_le_four_mul_add_two_of_eq`: sharp bound `≤ 4N + 2` for simple
  paths in `G_f` when `ρ_Z = ρ_N`.
* `Cluster.neg_residualSimpleCycle_length_le_six_mul`: sharp bounds `≤ 6N` (resp. `≤ 4N` when
  `ρ_Z = ρ_N`) for negative simple cycles in `G_f`.
* `counterexample_prop4_general`, `counterexample_prop4_equal_factors`,
  `proposition_four_literal_false`, `proposition_four_literal_false_of_rhoZ_eq_rhoN`: concrete
  compiling counterexamples to the literal `≤ 4N` bound on `G_f` under all standing hypotheses.
-/

public section

namespace Papers.arxiv_2302_13798

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Simple Forward Paths in `G(s)` -/

section ForwardPaths

variable {Node Zone Part : Type*} [DecidableEq Zone] [DecidableEq Part]

/-- A simple directed path in `G(s)` represented as a nonempty `Nodup` list of vertices whose
consecutive pairs carry positive capacity in `G(s)`. -/
def Cluster.IsForwardSimplePath (C : Cluster Node Zone Part) (s : ℕ)
    (vs : List (Vertex Node Zone Part)) : Prop :=
  vs ≠ [] ∧ vs.Nodup ∧ vs.IsChain fun u v ↦ 0 < (C.flowNetwork s).cap u v

private theorem length_sub_one_add_layer_eq {C : Cluster Node Zone Part} {s : ℕ} :
    ∀ {vs : List (Vertex Node Zone Part)} {u v : Vertex Node Zone Part},
      vs.head? = some u → vs.getLast? = some v →
      vs.IsChain (fun x y ↦ 0 < (C.flowNetwork s).cap x y) →
      (vs.length - 1) + vertexLayer u = vertexLayer v
  | [], _, _, hu, _, _ => by simp at hu
  | [x], u, v, hu, hv, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu; subst hv; simp
  | x :: y :: rest, u, v, hu, hv, hch => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    have hxy : 0 < (C.flowNetwork s).cap x y := (List.isChain_cons_cons.mp hch).1
    have htail : (y :: rest).IsChain (fun a b ↦ 0 < (C.flowNetwork s).cap a b) :=
      (List.isChain_cons_cons.mp hch).2
    have hv' : (y :: rest).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hv
    have ih := length_sub_one_add_layer_eq (u := y) (v := v) rfl hv' htail
    have hstep := C.vertexLayer_step_of_cap_pos s hxy
    simp only [List.length_cons] at ih ⊢
    omega

/-- **Proposition 4 (for `G`)**: Every simple directed path in `G(s)` has length (number of arcs)
at most `4`. -/
theorem Cluster.forwardSimplePath_length_le_four (C : Cluster Node Zone Part) (s : ℕ)
    {vs : List (Vertex Node Zone Part)} (h : C.IsForwardSimplePath s vs) :
    vs.length - 1 ≤ 4 := by
  obtain ⟨hne, _, hch⟩ := h
  obtain ⟨u, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hv := List.getLast?_eq_some_getLast (List.cons_ne_nil u rest)
  have heq := length_sub_one_add_layer_eq rfl hv hch
  have hle := vertexLayer_le_four ((u :: rest).getLast (List.cons_ne_nil u rest))
  omega

/-- Corollary of Proposition 4 for `G`: when `Node` is nonempty, every simple path in `G(s)` has
length at most `4N`. -/
theorem Cluster.forwardSimplePath_length_le_four_mul_card [Fintype Node] [Nonempty Node]
    (C : Cluster Node Zone Part) (s : ℕ) {vs : List (Vertex Node Zone Part)}
    (h : C.IsForwardSimplePath s vs) :
    vs.length - 1 ≤ 4 * Fintype.card Node := by
  have h4 := C.forwardSimplePath_length_le_four s h
  have hN : 1 ≤ Fintype.card Node := Fintype.card_pos
  omega

end ForwardPaths

/-! ### Generic List-Chain Helpers for Residual Path Bounds -/

section ChainHelpers

private def isNodeVertex {Node Zone Part : Type*} : Vertex Node Zone Part → Bool
  | .node _ => true
  | _ => false

private def isPartSignVertex {Node Zone Part : Type*} : Vertex Node Zone Part → Bool
  | .partPos _ => true
  | .partNeg _ => true
  | _ => false

private def vertexPart {Node Zone Part : Type*} : Vertex Node Zone Part → Option Part
  | .partPos p => some p
  | .partNeg p => some p
  | .partZone p _ => some p
  | _ => none

private theorem isChain_imp_of_mem {α : Type*} {R S : α → α → Prop} :
    ∀ {l : List α}, (∀ {x y}, x ∈ l → y ∈ l → R x y → S x y) → l.IsChain R → l.IsChain S
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: rest, himp, hch => by
    rw [List.isChain_cons_cons] at hch ⊢
    refine ⟨himp List.mem_cons_self (List.mem_cons_of_mem x List.mem_cons_self) hch.1,
      isChain_imp_of_mem (fun ha hb h ↦ himp (List.mem_cons_of_mem x ha)
        (List.mem_cons_of_mem x hb) h) hch.2⟩

/-- In any list where no two consecutive elements both fail predicate `p`, the total length is at
most `2 * (l.filter p).length + 1`. -/
private theorem length_le_two_mul_filter_add_one {α : Type*} (p : α → Bool) :
    ∀ {l : List α}, l.IsChain (fun x y ↦ p x = true ∨ p y = true) →
      l.length ≤ 2 * (l.filter p).length + 1
  | [], _ => by simp
  | [_], _ => by simp
  | x :: y :: rest, hch => by
    have hxy := (List.isChain_cons_cons.mp hch).1
    have htail := (List.isChain_cons_cons.mp hch).2
    cases hx : p x with
    | true =>
      have ih := length_le_two_mul_filter_add_one p htail
      simp only [List.length_cons, List.filter_cons, hx, ↓reduceIte] at ih ⊢
      omega
    | false =>
      have hy : p y = true := hxy.resolve_left (by simp [hx])
      have hrest : rest.IsChain (fun a b ↦ p a = true ∨ p b = true) := by
        cases rest with
        | nil => exact List.isChain_nil
        | cons _ _ => exact (List.isChain_cons_cons.mp htail).2
      have ih := length_le_two_mul_filter_add_one p hrest
      simp only [List.length_cons, List.filter_cons, hx, hy, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Splitting a list at its first `.node` element yields a node-free prefix and a suffix. -/
private theorem split_at_first_node {α : Type*} (p : α → Bool) :
    ∀ (l : List α),
      (∀ x ∈ l, p x = false) ∨
        ∃ pre x suf, l = pre ++ x :: suf ∧ (∀ y ∈ pre, p y = false) ∧ p x = true
  | [] => Or.inl (by simp)
  | a :: rest => by
    cases ha : p a with
    | true => exact Or.inr ⟨[], a, rest, rfl, by simp, ha⟩
    | false =>
      rcases split_at_first_node p rest with hnf | ⟨pre, x, suf, heq, hpre, hx⟩
      · left
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ha
        · exact hnf y hy'
      · right
        refine ⟨a :: pre, x, suf, by simp [heq], fun y hy ↦ ?_, hx⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ha
        · exact hpre y hy'

/-- General chain-length bound from a uniform upper bound `B` on node-free subchains:
`l.length ≤ (B + 1) * (l.filter isNodeVertex).length + B`. -/
private theorem chain_length_le_of_nodeFree_bound {Node Zone Part : Type*}
    {R : Vertex Node Zone Part → Vertex Node Zone Part → Prop} {B : ℕ}
    (hB : ∀ m : List (Vertex Node Zone Part), m.Nodup → m.IsChain R →
      (∀ x ∈ m, isNodeVertex x = false) → m.length ≤ B) :
    ∀ (k : ℕ) (l : List (Vertex Node Zone Part)),
      l.length ≤ k → l.Nodup → l.IsChain R →
      l.length ≤ (B + 1) * (l.filter isNodeVertex).length + B
  | 0, l, hlen, _, _ => by
    have hl0 : l.length = 0 := Nat.eq_zero_of_le_zero hlen
    omega
  | k + 1, l, hlen, hnd, hch => by
    rcases split_at_first_node isNodeVertex l with hnf | ⟨pre, x, suf, rfl, hpre, hx⟩
    · have hle := hB l hnd hch hnf
      omega
    · have hnd_pre : pre.Nodup := (List.nodup_append.mp hnd).1
      have hnd_suf : suf.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
      have hch_pre : pre.IsChain R := (List.isChain_append.mp hch).1
      have hch_xsuf : (x :: suf).IsChain R := (List.isChain_append.mp hch).2.1
      have hch_suf : suf.IsChain R := by
        cases suf with
        | nil => exact List.isChain_nil
        | cons _ _ => exact (List.isChain_cons_cons.mp hch_xsuf).2
      have hpre_le := hB pre hnd_pre hch_pre hpre
      have hsuf_len : suf.length ≤ k := by
        simp only [List.length_append, List.length_cons] at hlen
        omega
      have ih := chain_length_le_of_nodeFree_bound hB k suf hsuf_len hnd_suf hch_suf
      have hfilt_pre : pre.filter isNodeVertex = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hpre y hy]
      have hfilt : ((pre ++ x :: suf).filter isNodeVertex).length =
          1 + (suf.filter isNodeVertex).length := by
        simp [List.filter_append, hfilt_pre, hx, Nat.add_comm]
      simp only [List.length_append, List.length_cons, hfilt] at ih ⊢
      have hmul : (B + 1) * (1 + (suf.filter isNodeVertex).length) =
          (B + 1) + (B + 1) * (suf.filter isNodeVertex).length := by
        rw [Nat.mul_add, Nat.mul_one]
      omega

/-- The number of distinct `.node` vertices in a `Nodup` vertex list is at most `N`. -/
private theorem count_nodes_le_card {Node Zone Part : Type*} [Fintype Node]
    {l : List (Vertex Node Zone Part)} (hnd : l.Nodup) :
    (l.filter isNodeVertex).length ≤ Fintype.card Node := by
  let extract : Vertex Node Zone Part → Option Node
    | .node n => some n
    | _ => none
  have hmap : ∀ fl : List (Vertex Node Zone Part),
      (∀ v ∈ fl, (extract v).isSome = true) → (fl.filterMap extract).length = fl.length := by
    intro fl
    induction fl with
    | nil => intro _; simp
    | cons v vs ih =>
      intro hall
      have hv := hall v List.mem_cons_self
      cases hex : extract v with
      | none => simp [hex] at hv
      | some n =>
        simp only [List.filterMap_cons, hex, List.length_cons]
        exact congrArg (· + 1) (ih fun w hw ↦ hall w (List.mem_cons_of_mem v hw))
  have hall : ∀ v ∈ l.filter isNodeVertex, (extract v).isSome = true := by
    intro v hv
    have hnode := (List.mem_filter.mp hv).2
    cases v <;> simp [isNodeVertex, extract] at hnode ⊢
  have hnd_filt : (l.filter isNodeVertex).Nodup := hnd.filter _
  have hnd_map : ((l.filter isNodeVertex).filterMap extract).Nodup := by
    refine List.Nodup.filterMap (fun a b x ha hb ↦ ?_) hnd_filt
    cases a with
    | node n₁ =>
      cases b with
      | node n₂ =>
        have h₁ : some n₁ = some x := Option.mem_def.mp ha
        have h₂ : some n₂ = some x := Option.mem_def.mp hb
        exact congrArg Vertex.node ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
      | _ => exact absurd (Option.mem_def.mp hb) (by simp [extract])
    | _ => exact absurd (Option.mem_def.mp ha) (by simp [extract])
  rw [← hmap _ hall]
  exact hnd_map.length_le_card

end ChainHelpers

/-! ### Sharp Repaired Bounds for Simple Paths and Cycles in `G_f` -/

section ResidualPathBounds

variable {Node Zone Part : Type*} [Fintype Node] [Fintype Zone] [Fintype Part]
variable [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]

/-- When `f` saturates the source cut (`f.value = ρ_N · P`), no residual arc in `G_f` leaves
`.source` (`main.tex`, line 329). -/
theorem Cluster.no_resArc_from_source_of_value_eq (C : Cluster Node Zone Part) {s : ℕ}
    {f : (C.flowNetwork s).Flow} (hval : f.value = (C.rhoN * Fintype.card Part : ℤ))
    {a : ResArc (Vertex Node Zone Part)}
    (ha : 0 < (f.toCostFlow (fun _ _ ↦ (0 : ℤ))).resCap a) :
    a.src ≠ .source := by
  obtain ⟨hpos_sat, hneg_sat⟩ := C.source_arcs_saturated_of_value_eq hval
  rcases a with ⟨u, v, b⟩
  intro hu
  dsimp only at hu
  subst hu
  cases b with
  | true =>
    have hlt : f .source v < (C.flowNetwork s).cap .source v := by
      simp only [CostNetwork.Flow.resCap, Network.Flow.toCostFlow,
        Network.Flow.toCostFlowOfVal_apply, CostNetwork.ofNetwork, ↓reduceIte] at ha
      omega
    have hcap_pos : 0 < (C.flowNetwork s).cap .source v := by omega
    rcases C.flowNetwork_cap_pos_cases s hcap_pos with
      ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
    · rw [hpos_sat p, Cluster.flowNetwork_cap_source_partPos] at hlt
      exact lt_irrefl _ hlt
    · rw [hneg_sat p, Cluster.flowNetwork_cap_source_partNeg] at hlt
      exact lt_irrefl _ hlt
    all_goals exact absurd h (by simp)
  | false =>
    have hpos : 0 < f v .source := by
      simpa [CostNetwork.Flow.resCap, Network.Flow.toCostFlow] using ha
    have hle := (f.le_cap v .source).trans_eq (C.flowNetwork_cap_eq_zero_into_source s v)
    omega

/-- When `ρ_Z = ρ_N`, no residual arc in `G_f` is incident to any `partNeg p` vertex. -/
private theorem no_resArc_incident_partNeg_of_eq (C : Cluster Node Zone Part) {s : ℕ}
    (heq : C.rhoZ = C.rhoN) (f : (C.flowNetwork s).Flow)
    {a : ResArc (Vertex Node Zone Part)}
    (ha : 0 < (f.toCostFlow (fun _ _ ↦ (0 : ℤ))).resCap a) (p : Part) :
    a.src ≠ .partNeg p ∧ a.dst ≠ .partNeg p := by
  obtain ⟨hcap0_out, hcap0_in⟩ := C.flowNetwork_cap_partNeg_eq_zero_of_eq s heq p
  rcases a with ⟨u, v, b⟩
  cases b with
  | true =>
    have hlt : f u v < (C.flowNetwork s).cap u v := by
      simp only [CostNetwork.Flow.resCap, Network.Flow.toCostFlow,
        Network.Flow.toCostFlowOfVal_apply, CostNetwork.ofNetwork, ↓reduceIte] at ha
      omega
    constructor
    · rintro rfl; rw [hcap0_out] at hlt; omega
    · rintro rfl; rw [hcap0_in] at hlt; omega
  | false =>
    have hpos : 0 < f v u := by
      simpa [CostNetwork.Flow.resCap, Network.Flow.toCostFlow] using ha
    constructor
    · rintro rfl
      have hle := (f.le_cap v (.partNeg p)).trans_eq (hcap0_in v)
      omega
    · rintro rfl
      have hle := (f.le_cap (.partNeg p) u).trans_eq (hcap0_out u)
      omega

/-- Residual edge relation `ResEdge C s f x y`: there is a forward or backward residual arc
from `x` to `y` in `G_f`. -/
private def ResEdge (C : Cluster Node Zone Part) (s : ℕ) (f : (C.flowNetwork s).Flow)
    (x y : Vertex Node Zone Part) : Prop :=
  ∃ b : Bool, 0 < (f.toCostFlow (fun _ _ ↦ (0 : ℤ))).resCap ⟨x, y, b⟩

private theorem cap_pos_or_symm_of_resEdge {C : Cluster Node Zone Part} {s : ℕ}
    {f : (C.flowNetwork s).Flow} {x y : Vertex Node Zone Part} (h : ResEdge C s f x y) :
    0 < (C.flowNetwork s).cap x y ∨ 0 < (C.flowNetwork s).cap y x := by
  rcases h with ⟨b, hb⟩
  cases b with
  | true =>
    left
    simp only [CostNetwork.Flow.resCap, Network.Flow.toCostFlow,
      Network.Flow.toCostFlowOfVal_apply, CostNetwork.ofNetwork, ↓reduceIte] at hb
    omega
  | false =>
    right
    have hpos : 0 < f y x := by
      simpa [CostNetwork.Flow.resCap, Network.Flow.toCostFlow] using hb
    exact lt_of_lt_of_le hpos (f.le_cap y x)

private theorem isChain_resEdge_of_isResidualWalk {C : Cluster Node Zone Part} {s : ℕ}
    {f : (C.flowNetwork s).Flow} :
    ∀ {u v : Vertex Node Zone Part} {arcs : List (ResArc (Vertex Node Zone Part))},
      C.IsResidualWalk f u v arcs →
      (arcs.map ResArc.src ++ [v]).IsChain (ResEdge C s f)
  | u, v, [], hw => by
    rw [C.isResidualWalk_nil_iff] at hw
    simp
  | u, v, a :: rest, hw => by
    obtain ⟨hsrc, hpos, hrest⟩ := (C.isResidualWalk_cons_iff f u v a rest).mp hw
    have ih := isChain_resEdge_of_isResidualWalk hrest
    cases rest with
    | nil =>
      rw [C.isResidualWalk_nil_iff] at hrest
      subst hrest
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨a.isFwd, hpos⟩
    | cons b rest' =>
      have hbsrc : b.src = a.dst := ((C.isResidualWalk_cons_iff f a.dst v b rest').mp hrest).1
      simp only [List.map_cons, List.cons_append, List.isChain_cons_cons] at ih ⊢
      exact ⟨⟨a.isFwd, hbsrc.symm ▸ hpos⟩, ih⟩

/-- Structural properties of any node-free residual edge `(x, y)` when `.source` has no outgoing
residual arcs: `x ≠ .source`, neither endpoint is `.sink`, at least one endpoint is a `partPos` or
`partNeg` vertex, and if `y ≠ .source` then both endpoints belong to the same partition. -/
private theorem nodeFree_resEdge_props {C : Cluster Node Zone Part} {s : ℕ}
    {f : (C.flowNetwork s).Flow} (hval : f.value = (C.rhoN * Fintype.card Part : ℤ))
    {x y : Vertex Node Zone Part} (hxy : ResEdge C s f x y)
    (hx : isNodeVertex x = false) (hy : isNodeVertex y = false) :
    x ≠ .source ∧
      (isPartSignVertex x = true ∨ isPartSignVertex y = true) ∧
      (∃ p : Part, vertexPart x = some p ∧ (y = .source ∨ vertexPart y = some p)) := by
  have hx_ne : x ≠ .source := by
    rcases hxy with ⟨b, hb⟩
    exact C.no_resArc_from_source_of_value_eq hval hb
  rcases cap_pos_or_symm_of_resEdge hxy with hcap | hcap
  · rcases C.flowNetwork_cap_pos_cases s hcap with
      ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨p, z, rfl, rfl⟩ |
      ⟨p, z, rfl, rfl⟩ | ⟨p, n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · exact absurd rfl hx_ne
    · exact absurd rfl hx_ne
    · exact ⟨by simp, Or.inl rfl, ⟨p, rfl, Or.inr rfl⟩⟩
    · exact ⟨by simp, Or.inl rfl, ⟨p, rfl, Or.inr rfl⟩⟩
    · simp [isNodeVertex] at hy
    · simp [isNodeVertex] at hx
  · rcases C.flowNetwork_cap_pos_cases s hcap with
      ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨p, z, rfl, rfl⟩ |
      ⟨p, z, rfl, rfl⟩ | ⟨p, n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · exact ⟨by simp, Or.inl rfl, ⟨p, rfl, Or.inl rfl⟩⟩
    · exact ⟨by simp, Or.inl rfl, ⟨p, rfl, Or.inl rfl⟩⟩
    · exact ⟨by simp, Or.inr rfl, ⟨p, rfl, Or.inr rfl⟩⟩
    · exact ⟨by simp, Or.inr rfl, ⟨p, rfl, Or.inr rfl⟩⟩
    · simp [isNodeVertex] at hx
    · simp [isNodeVertex] at hy

/-- In a node-free residual chain (when `.source` has no outgoing arcs), all non-`.source`
vertices share a single partition `p`. -/
private theorem nodeFree_chain_same_part {C : Cluster Node Zone Part} {s : ℕ}
    {f : (C.flowNetwork s).Flow} (hval : f.value = (C.rhoN * Fintype.card Part : ℤ)) :
    ∀ {m : List (Vertex Node Zone Part)} {p : Part},
      m.IsChain (ResEdge C s f) →
      (∀ x ∈ m, isNodeVertex x = false) →
      (∀ x, m.head? = some x → vertexPart x = some p) →
      ∀ x ∈ m, x ≠ .source → vertexPart x = some p
  | [], _, _, _, _, _, hx, _ => by simp at hx
  | [a], p, _, _, hhead, x, hx, _ => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact hhead x rfl
  | a :: b :: rest, p, hch, hnf, hhead, x, hx, hxs => by
    have hab := (List.isChain_cons_cons.mp hch).1
    have htail := (List.isChain_cons_cons.mp hch).2
    have hnf_a := hnf a List.mem_cons_self
    have hnf_b := hnf b (List.mem_cons_of_mem a List.mem_cons_self)
    obtain ⟨_, _, ⟨q, hqa, hqb⟩⟩ := nodeFree_resEdge_props hval hab hnf_a hnf_b
    have hpa : vertexPart a = some p := hhead a rfl
    have hqp : q = p := Option.some.inj (hqa.symm.trans hpa)
    subst hqp
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hpa
    · rcases hqb with rfl | hpb
      · cases rest with
        | nil =>
          simp only [List.mem_singleton] at hx'
          exact absurd hx' hxs
        | cons c rest' =>
          have hbc := (List.isChain_cons_cons.mp htail).1
          rcases hbc with ⟨dir, hdir⟩
          exact absurd rfl (C.no_resArc_from_source_of_value_eq hval hdir)
      · exact nodeFree_chain_same_part hval htail
          (fun z hz ↦ hnf z (List.mem_cons_of_mem a hz))
          (fun z hz ↦ by simp only [List.head?_cons, Option.some.injEq] at hz; exact hz ▸ hpb)
          x hx' hxs

/-- Every node-free `Nodup` residual chain has length at most `5` (and at most `3` when
`ρ_Z = ρ_N`). -/
private theorem nodeFree_chain_length_le {C : Cluster Node Zone Part} {s : ℕ}
    {f : (C.flowNetwork s).Flow} (hval : f.value = (C.rhoN * Fintype.card Part : ℤ))
    {m : List (Vertex Node Zone Part)} (hnd : m.Nodup)
    (hch : m.IsChain (ResEdge C s f)) (hnf : ∀ x ∈ m, isNodeVertex x = false) :
    m.length ≤ 5 ∧ (C.rhoZ = C.rhoN → m.length ≤ 3) := by
  cases m with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      have hab := (List.isChain_cons_cons.mp hch).1
      obtain ⟨_, _, ⟨p, hpa, _⟩⟩ := nodeFree_resEdge_props hval hab
        (hnf a List.mem_cons_self) (hnf b (List.mem_cons_of_mem a List.mem_cons_self))
      have halt : (a :: b :: rest').IsChain
          (fun x y ↦ isPartSignVertex x = true ∨ isPartSignVertex y = true) :=
        isChain_imp_of_mem (fun {x y} hx hy hxy ↦
          (nodeFree_resEdge_props hval hxy (hnf x hx) (hnf y hy)).2.1) hch
      have hlen := length_le_two_mul_filter_add_one isPartSignVertex halt
      have hsame := nodeFree_chain_same_part hval hch hnf
        (fun x hx ↦ by simp only [List.head?_cons, Option.some.injEq] at hx; exact hx ▸ hpa)
      have hfilt_nd : ((a :: b :: rest').filter isPartSignVertex).Nodup := hnd.filter _
      have hsub2 : ((a :: b :: rest').filter isPartSignVertex).toFinset ⊆
          ({.partPos p, .partNeg p} : Finset (Vertex Node Zone Part)) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
        have hpart : vertexPart x = some p := hsame x hx1 (by
          cases x <;> simp [isPartSignVertex] at hx2 ⊢)
        cases x with
        | partPos q =>
          have hqp : q = p := Option.some.inj hpart
          simp [hqp]
        | partNeg q =>
          have hqp : q = p := Option.some.inj hpart
          simp [hqp]
        | source => simp [isPartSignVertex] at hx2
        | sink => simp [isPartSignVertex] at hx2
        | partZone _ _ => simp [isPartSignVertex] at hx2
        | node _ => simp [isPartSignVertex] at hx2
      have hcard2 : ((a :: b :: rest').filter isPartSignVertex).length ≤ 2 := by
        rw [← List.toFinset_card_of_nodup hfilt_nd]
        exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      refine ⟨by omega, fun heq ↦ ?_⟩
      have hnoNeg : ∀ x ∈ (a :: b :: rest'), ∀ q, x ≠ .partNeg q := by
        have hmem_edge : ∀ {l : List (Vertex Node Zone Part)},
            l.IsChain (ResEdge C s f) → 2 ≤ l.length →
            ∀ x ∈ l, ∃ y, ResEdge C s f x y ∨ ResEdge C s f y x := by
          intro l hl h2 x hx
          cases l with
          | nil => simp at h2
          | cons u tl =>
            cases tl with
            | nil => simp at h2
            | cons v tl' =>
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact ⟨v, Or.inl (List.isChain_cons_cons.mp hl).1⟩
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact ⟨u, Or.inr (List.isChain_cons_cons.mp hl).1⟩
                · have htail := (List.isChain_cons_cons.mp hl).2
                  clear hl h2 hx hx1 u
                  induction tl' generalizing v with
                  | nil => simp at hx2
                  | cons w rest'' ih =>
                    rcases List.mem_cons.mp hx2 with rfl | hx3
                    · exact ⟨v, Or.inr (List.isChain_cons_cons.mp htail).1⟩
                    · exact ih w hx3 (List.isChain_cons_cons.mp htail).2
        intro x hx q hxq
        subst hxq
        obtain ⟨y, ⟨dir, hdir⟩ | ⟨dir, hdir⟩⟩ := hmem_edge hch (by simp) _ hx
        · exact (no_resArc_incident_partNeg_of_eq C heq f hdir q).1 rfl
        · exact (no_resArc_incident_partNeg_of_eq C heq f hdir q).2 rfl
      have hsub1 : ((a :: b :: rest').filter isPartSignVertex).toFinset ⊆
          ({.partPos p} : Finset (Vertex Node Zone Part)) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
        have hpart : vertexPart x = some p := hsame x hx1 (by
          cases x <;> simp [isPartSignVertex] at hx2 ⊢)
        cases x with
        | partPos q =>
          have hqp : q = p := Option.some.inj hpart
          simp [hqp]
        | partNeg q => exact absurd rfl (hnoNeg _ hx1 q)
        | source => simp [isPartSignVertex] at hx2
        | sink => simp [isPartSignVertex] at hx2
        | partZone _ _ => simp [isPartSignVertex] at hx2
        | node _ => simp [isPartSignVertex] at hx2
      have hcard1 : ((a :: b :: rest').filter isPartSignVertex).length ≤ 1 := by
        rw [← List.toFinset_card_of_nodup hfilt_nd]
        exact (Finset.card_le_card hsub1).trans (by simp)
      omega

/-- **Repaired Proposition 4 (general sharp bound for `G_f`)**: For any flow `f` in `G(s)` of value
`ρ_N · P` (so `.source` has no outgoing arcs in `G_f`), every simple directed path in `G_f` has
length at most `6N + 4`. -/
theorem Cluster.residualSimplePath_length_le_six_mul_add_four (C : Cluster Node Zone Part)
    {s : ℕ} {f : (C.flowNetwork s).Flow}
    (hval : f.value = (C.rhoN * Fintype.card Part : ℤ))
    {u v : Vertex Node Zone Part} {arcs : List (ResArc (Vertex Node Zone Part))}
    (hp : C.IsResidualSimplePath f u v arcs) :
    arcs.length ≤ 6 * Fintype.card Node + 4 := by
  obtain ⟨hw, hnd⟩ := (C.isResidualSimplePath_iff f u v arcs).mp hp
  set l := arcs.map ResArc.src ++ [v]
  have hch : l.IsChain (ResEdge C s f) := isChain_resEdge_of_isResidualWalk hw
  have hbound := chain_length_le_of_nodeFree_bound
    (fun m hm_nd hm_ch hm_nf ↦ (nodeFree_chain_length_le hval hm_nd hm_ch hm_nf).1)
    l.length l le_rfl hnd hch
  have hcnt := count_nodes_le_card hnd
  have hlen : l.length = arcs.length + 1 := by simp [l]
  omega

/-- **Repaired Proposition 4 (sharp bound when `ρ_Z = ρ_N`)**: When `ρ_Z = ρ_N`, every simple
directed path in `G_f` (for `f` of value `ρ_N · P`) has length at most `4N + 2`. -/
theorem Cluster.residualSimplePath_length_le_four_mul_add_two_of_eq (C : Cluster Node Zone Part)
    (heq : C.rhoZ = C.rhoN) {s : ℕ} {f : (C.flowNetwork s).Flow}
    (hval : f.value = (C.rhoN * Fintype.card Part : ℤ))
    {u v : Vertex Node Zone Part} {arcs : List (ResArc (Vertex Node Zone Part))}
    (hp : C.IsResidualSimplePath f u v arcs) :
    arcs.length ≤ 4 * Fintype.card Node + 2 := by
  obtain ⟨hw, hnd⟩ := (C.isResidualSimplePath_iff f u v arcs).mp hp
  set l := arcs.map ResArc.src ++ [v]
  have hch : l.IsChain (ResEdge C s f) := isChain_resEdge_of_isResidualWalk hw
  have hbound := chain_length_le_of_nodeFree_bound
    (fun m hm_nd hm_ch hm_nf ↦ (nodeFree_chain_length_le hval hm_nd hm_ch hm_nf).2 heq)
    l.length l le_rfl hnd hch
  have hcnt := count_nodes_le_card hnd
  have hlen : l.length = arcs.length + 1 := by simp [l]
  omega

private theorem isResidualWalk_append_iff {C : Cluster Node Zone Part} {s : ℕ}
    {f : (C.flowNetwork s).Flow} {u v : Vertex Node Zone Part} :
    ∀ {as bs : List (ResArc (Vertex Node Zone Part))},
      C.IsResidualWalk f u v (as ++ bs) ↔
        ∃ w, C.IsResidualWalk f u w as ∧ C.IsResidualWalk f w v bs
  | [], bs => by
    simp only [List.nil_append, Cluster.isResidualWalk_nil_iff]
    exact ⟨fun h ↦ ⟨u, rfl, h⟩, fun ⟨_, hu, hb⟩ ↦ hu ▸ hb⟩
  | a :: as, bs => by
    simp only [List.cons_append, C.isResidualWalk_cons_iff, isResidualWalk_append_iff]
    constructor
    · rintro ⟨hsrc, hpos, w, h1, h2⟩
      exact ⟨w, ⟨hsrc, hpos, h1⟩, h2⟩
    · rintro ⟨w, ⟨hsrc, hpos, h1⟩, h2⟩
      exact ⟨hsrc, hpos, w, h1, h2⟩

/-- Any simple cycle `γ` in `G_f` (for `f` of value `ρ_N · P`) visiting at least one node vertex
has length at most `6N` (and at most `4N` when `ρ_Z = ρ_N`). -/
theorem Cluster.residualSimpleCycle_length_le_of_mem_node (C : Cluster Node Zone Part) {s : ℕ}
    {f : (C.flowNetwork s).Flow} (hval : f.value = (C.rhoN * Fintype.card Part : ℤ))
    {γ : List (ResArc (Vertex Node Zone Part))} (hγ : C.IsResidualSimpleCycle f γ)
    {n : Node} (hn : Vertex.node n ∈ γ.map ResArc.src) :
    γ.length ≤ 6 * Fintype.card Node ∧ (C.rhoZ = C.rhoN → γ.length ≤ 4 * Fintype.card Node) := by
  cases γ with
  | nil => exact ((C.isResidualSimpleCycle_nil_iff f).mp hγ).elim
  | cons a rest =>
    obtain ⟨hw, hnd⟩ := (C.isResidualSimpleCycle_cons_iff f a rest).mp hγ
    obtain ⟨b, hb_mem, hb_src⟩ := List.mem_map.mp hn
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hb_mem
    let γ' : List (ResArc (Vertex Node Zone Part)) := b :: (suf ++ pre)
    have hsplit' : a :: rest = pre ++ (b :: suf) := hsplit
    rw [hsplit'] at hw hnd
    obtain ⟨w, hw_pre, hw_bsuf⟩ := (isResidualWalk_append_iff (C := C) (f := f)).mp hw
    have hw_bsuf_src : b.src = w := ((C.isResidualWalk_cons_iff f w a.src b suf).mp hw_bsuf).1
    have hw' : C.IsResidualWalk f b.src b.src γ' := by
      have hwalk_concat : C.IsResidualWalk f b.src b.src ((b :: suf) ++ pre) :=
        (isResidualWalk_append_iff (C := C) (f := f)).mpr
          ⟨a.src, hw_bsuf_src ▸ hw_bsuf, hw_bsuf_src ▸ hw_pre⟩
      simpa [γ'] using hwalk_concat
    have hnd' : (γ'.map ResArc.src).Nodup := by
      have hperm : (γ'.map ResArc.src).Perm ((pre ++ b :: suf).map ResArc.src) := by
        simp only [γ', List.map_cons, List.map_append]
        have h1 : (b.src :: (suf.map ResArc.src ++ pre.map ResArc.src)) =
            (b.src :: suf.map ResArc.src) ++ pre.map ResArc.src := rfl
        rw [h1]
        exact List.perm_append_comm
      exact hperm.nodup_iff.mpr hnd
    have hlen' : γ'.length = (a :: rest).length := by
      rw [hsplit']
      simp [γ']
      omega
    have hch_all : (γ'.map ResArc.src ++ [b.src]).IsChain (ResEdge C s f) :=
      isChain_resEdge_of_isResidualWalk hw'
    have hch_src : (γ'.map ResArc.src).IsChain (ResEdge C s f) :=
      (List.isChain_append.mp hch_all).1
    have htail_ch : ((suf ++ pre).map ResArc.src).IsChain (ResEdge C s f) := by
      simp only [γ', List.map_cons] at hch_src
      cases hsp : (suf ++ pre).map ResArc.src with
      | nil => exact List.isChain_nil
      | cons _ _ =>
        rw [hsp] at hch_src
        exact (List.isChain_cons_cons.mp hch_src).2
    have htail_nd : ((suf ++ pre).map ResArc.src).Nodup := by
      simp only [γ', List.map_cons] at hnd'
      exact (List.nodup_cons.mp hnd').2
    have hcnt_all : ((γ'.map ResArc.src).filter isNodeVertex).length ≤ Fintype.card Node :=
      count_nodes_le_card hnd'
    have hcnt_split : ((γ'.map ResArc.src).filter isNodeVertex).length =
        1 + (((suf ++ pre).map ResArc.src).filter isNodeVertex).length := by
      simp only [γ', List.map_cons, hb_src, List.filter_cons, isNodeVertex, ↓reduceIte,
        List.length_cons]
      omega
    have hbound6 := chain_length_le_of_nodeFree_bound
      (fun m hm_nd hm_ch hm_nf ↦ (nodeFree_chain_length_le hval hm_nd hm_ch hm_nf).1)
      ((suf ++ pre).map ResArc.src).length ((suf ++ pre).map ResArc.src) le_rfl htail_nd htail_ch
    have hlen_tail : ((suf ++ pre).map ResArc.src).length + 1 = (a :: rest).length := by
      rw [← hlen']
      simp [γ']
    constructor
    · omega
    · intro heq
      have hbound4 := chain_length_le_of_nodeFree_bound
        (fun m hm_nd hm_ch hm_nf ↦ (nodeFree_chain_length_le hval hm_nd hm_ch hm_nf).2 heq)
        ((suf ++ pre).map ResArc.src).length ((suf ++ pre).map ResArc.src) le_rfl htail_nd htail_ch
      omega

/-- Every negative-weight simple cycle `γ` in `G_f` (for `f` of value `ρ_N · P`) uses at least one
`(x_{p,z}, n)` or `(n, x_{p,z})` arc and therefore has length at most `6N` (and at most `4N` when
`ρ_Z = ρ_N`). -/
theorem Cluster.neg_residualSimpleCycle_length_le_six_mul (C : Cluster Node Zone Part) {s : ℕ}
    {f : (C.flowNetwork s).Flow} (hval : f.value = (C.rhoN * Fintype.card Part : ℤ))
    (α' : Part → Finset Node) {γ : List (ResArc (Vertex Node Zone Part))}
    (hγ : C.IsResidualSimpleCycle f γ) (hneg : C.cycleWeight f α' γ < 0) :
    γ.length ≤ 6 * Fintype.card Node ∧ (C.rhoZ = C.rhoN → γ.length ≤ 4 * Fintype.card Node) := by
  have hex_nz : ∃ a ∈ γ, C.resGraphWeight f α' a ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero := C.cycleWeight_eq_zero_of_forall_zero f α' hall
    omega
  obtain ⟨a, ha_mem, ha_nz⟩ := hex_nz
  have hdst_mem : ∀ e ∈ γ, e.dst ∈ γ.map ResArc.src := by
    cases γ with
    | nil => exact ((C.isResidualSimpleCycle_nil_iff f).mp hγ).elim
    | cons c rest =>
      intro e he
      have hw : C.IsResidualWalk f c.src c.src (c :: rest) :=
        ((C.isResidualSimpleCycle_cons_iff f c rest).mp hγ).1
      have aux : ∀ {u v : Vertex Node Zone Part} {l : List (ResArc (Vertex Node Zone Part))},
          C.IsResidualWalk f u v l → ∀ e ∈ l, e.dst = v ∨ e.dst ∈ l.map ResArc.src := by
        intro u v l hl
        induction l generalizing u with
        | nil => intro _ he'; simp at he'
        | cons x xs ih =>
          intro e he'
          obtain ⟨_, _, hxs⟩ := (C.isResidualWalk_cons_iff f u v x xs).mp hl
          rcases List.mem_cons.mp he' with rfl | he''
          · cases xs with
            | nil =>
              rw [C.isResidualWalk_nil_iff] at hxs
              exact Or.inl hxs
            | cons y ys =>
              have hy := ((C.isResidualWalk_cons_iff f e.dst v y ys).mp hxs).1
              exact Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, List.mem_cons_self, hy⟩))
          · rcases ih hxs e he'' with hlast | hin
            · exact Or.inl hlast
            · exact Or.inr (List.mem_cons_of_mem _ hin)
      rcases aux hw e he with hlast | hin
      · rw [hlast]
        exact List.mem_cons_self
      · exact hin
  have hnode : ∃ n : Node, Vertex.node n ∈ γ.map ResArc.src := by
    rcases C.exists_node_of_resGraphWeight_ne_zero f α' ha_nz with ⟨n, hsrc⟩ | ⟨n, hdst⟩
    · exact ⟨n, List.mem_map.mpr ⟨a, ha_mem, hsrc⟩⟩
    · exact ⟨n, hdst ▸ hdst_mem a ha_mem⟩
  obtain ⟨n, hn⟩ := hnode
  exact C.residualSimpleCycle_length_le_of_mem_node hval hγ hn

end ResidualPathBounds

/-! ### Compiling Counterexamples to the Literal `≤ 4N` Bound on `G_f` (Proposition 4) -/

section Counterexamples

/-- Concrete cluster witnessing the general counterexample (`N = 3`, `Z = 3`, `P = 4 = 2^2`,
`ρ_N = 2`, `ρ_Z = 1`, uniform capacity `3`): optimal partition size `s* = 1`, yet `G_f` has a
simple path of length `22 = 6·3 + 4 > 12 = 4·3`. -/
def counterexampleClusterGeneral : Cluster (Fin 3) (Fin 3) (Fin 4) where
  cap _ := 3
  zone n := n
  rhoN := 2
  rhoZ := 1
  one_le_rhoZ := le_rfl
  rhoZ_le_rhoN := by decide

private def ceGenPosZone : Fin 4 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 2

private def ceGenNegZone : Fin 4 → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 0
  | 3 => 0

private def ceGenLoad : Fin 3 → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 3

/-- Concrete maximal flow `f` of value `ρ_N · P = 8` on `counterexampleClusterGeneral.flowNetwork 1`
(zero outgoing arcs from `.source` in `G_f`). -/
def counterexampleFlowGeneral : (counterexampleClusterGeneral.flowNetwork 1).Flow :=
  counterexampleClusterGeneral.mkFlow 1
    (fun _ ↦ 1) (fun _ ↦ 1)
    (fun p z ↦ if z = ceGenPosZone p then 1 else 0)
    (fun p z ↦ if z = ceGenNegZone p then 1 else 0)
    (fun p n ↦ if n = ceGenPosZone p ∨ n = ceGenNegZone p then 1 else 0)
    ceGenLoad
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun p z ↦ by split_ifs <;> decide)
    (fun p z ↦ by split_ifs <;> decide)
    (fun p n ↦ by split_ifs <;> decide)
    (fun n ↦ by fin_cases n <;> decide)
    (fun p ↦ by fin_cases p <;> decide)
    (fun p ↦ by fin_cases p <;> decide)
    (fun p z ↦ by fin_cases p <;> fin_cases z <;> decide)
    (fun n ↦ by fin_cases n <;> decide)

private theorem counterexampleFlowGeneral_source_partPos (p : Fin 4) :
    counterexampleFlowGeneral .source (.partPos p) = 1 :=
  Cluster.mkFlow_source_partPos ..

private theorem counterexampleFlowGeneral_source_partNeg (p : Fin 4) :
    counterexampleFlowGeneral .source (.partNeg p) = 1 :=
  Cluster.mkFlow_source_partNeg ..

private theorem counterexampleFlowGeneral_partPos_partZone (p p' : Fin 4) (z : Fin 3) :
    counterexampleFlowGeneral (.partPos p) (.partZone p' z) =
      if p = p' then (if z = ceGenPosZone p then 1 else 0) else 0 :=
  Cluster.mkFlow_partPos_partZone ..

private theorem counterexampleFlowGeneral_partNeg_partZone (p p' : Fin 4) (z : Fin 3) :
    counterexampleFlowGeneral (.partNeg p) (.partZone p' z) =
      if p = p' then (if z = ceGenNegZone p then 1 else 0) else 0 :=
  Cluster.mkFlow_partNeg_partZone ..

private theorem counterexampleFlowGeneral_partZone_node (p : Fin 4) (z n : Fin 3) :
    counterexampleFlowGeneral (.partZone p z) (.node n) =
      if n = z then (if n = ceGenPosZone p ∨ n = ceGenNegZone p then 1 else 0) else 0 :=
  Cluster.mkFlow_partZone_node ..

/-- Explicit 22-arc simple directed path in `G_f` for `counterexampleFlowGeneral` (`22 > 12 = 4N`).
-/
def counterexamplePathGeneral : List (ResArc (Vertex (Fin 3) (Fin 3) (Fin 4))) :=
  [ ⟨.partZone 0 1, .partPos 0, false⟩,
    ⟨.partPos 0, .partZone 0 2, true⟩,
    ⟨.partZone 0 2, .partNeg 0, false⟩,
    ⟨.partNeg 0, .partZone 0 0, true⟩,
    ⟨.partZone 0 0, .node 0, true⟩,
    ⟨.node 0, .partZone 1 0, false⟩,
    ⟨.partZone 1 0, .partPos 1, false⟩,
    ⟨.partPos 1, .partZone 1 2, true⟩,
    ⟨.partZone 1 2, .partNeg 1, false⟩,
    ⟨.partNeg 1, .partZone 1 1, true⟩,
    ⟨.partZone 1 1, .node 1, true⟩,
    ⟨.node 1, .partZone 2 1, false⟩,
    ⟨.partZone 2 1, .partPos 2, false⟩,
    ⟨.partPos 2, .partZone 2 0, true⟩,
    ⟨.partZone 2 0, .partNeg 2, false⟩,
    ⟨.partNeg 2, .partZone 2 2, true⟩,
    ⟨.partZone 2 2, .node 2, true⟩,
    ⟨.node 2, .partZone 3 2, false⟩,
    ⟨.partZone 3 2, .partPos 3, false⟩,
    ⟨.partPos 3, .partZone 3 0, true⟩,
    ⟨.partZone 3 0, .partNeg 3, false⟩,
    ⟨.partNeg 3, .partZone 3 1, true⟩ ]

/-- **Counterexample to Proposition 4 (`ρ_Z < ρ_N`, attaining `6N + 4 = 22 > 12 = 4N`)**:
satisfies every standing hypothesis (`P = 4 = 2^2`, `1 ≤ ρ_Z ≤ ρ_N`, surjective `zone`, positive
capacities, optimal partition size `s* = 1`, maximal flow of value `ρ_N · P = 8`). -/
theorem counterexample_prop4_general :
    Function.Surjective counterexampleClusterGeneral.zone ∧
    (∀ n, 0 < counterexampleClusterGeneral.cap n) ∧
    counterexampleClusterGeneral.IsOptimalPartitionSize 1 ∧
    counterexampleFlowGeneral.IsMaxFlow ∧
    counterexampleFlowGeneral.value =
      (counterexampleClusterGeneral.rhoN * Fintype.card (Fin 4) : ℤ) ∧
    counterexampleClusterGeneral.IsResidualSimplePath counterexampleFlowGeneral
      (.partZone 0 1) (.partZone 3 1) counterexamplePathGeneral ∧
    counterexamplePathGeneral.length = 22 ∧
    4 * Fintype.card (Fin 3) < counterexamplePathGeneral.length := by
  have hval : counterexampleFlowGeneral.value =
      (counterexampleClusterGeneral.rhoN * Fintype.card (Fin 4) : ℤ) := by
    rw [counterexampleClusterGeneral.flow_value_eq_sum_source counterexampleFlowGeneral]
    simp_rw [counterexampleFlowGeneral_source_partPos, counterexampleFlowGeneral_source_partNeg]
    decide
  have hmax : counterexampleFlowGeneral.IsMaxFlow :=
    counterexampleClusterGeneral.isMaxFlow_of_value_eq hval
  have hopt : counterexampleClusterGeneral.IsOptimalPartitionSize 1 := by
    rw [counterexampleClusterGeneral.isOptimalPartitionSize_iff]
    refine ⟨by omega, ⟨counterexampleClusterGeneral.assignmentOfFlow counterexampleFlowGeneral,
      counterexampleClusterGeneral.isRealizable_assignmentOfFlow (by omega) hval⟩, fun s' hs' ↦ ?_⟩
    obtain ⟨α, hα⟩ := hs'
    obtain ⟨hrep, _, hcap⟩ := (counterexampleClusterGeneral.isRealizable_iff s' α).mp hα
    by_contra hgt
    have hs2 : 2 ≤ s' := by omega
    have hsum : (∑ n : Fin 3, nodeLoad α n) * s' ≤
        ∑ n : Fin 3, counterexampleClusterGeneral.cap n := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun n _ ↦ hcap n
    have hloads : ∑ n : Fin 3, nodeLoad α n = 8 := by
      rw [sum_nodeLoad]
      simp [hrep, counterexampleClusterGeneral]
    have hcaps : ∑ n : Fin 3, counterexampleClusterGeneral.cap n = 9 := by decide
    rw [hloads, hcaps] at hsum
    omega
  have hwalk : counterexampleClusterGeneral.IsResidualWalk counterexampleFlowGeneral
      (.partZone 0 1) (.partZone 3 1) counterexamplePathGeneral := by
    unfold counterexamplePathGeneral
    repeat (first
      | refine counterexampleClusterGeneral.isResidualWalk_bwd_cons counterexampleFlowGeneral
          (by rw [counterexampleFlowGeneral_partPos_partZone]; decide) ?_
      | refine counterexampleClusterGeneral.isResidualWalk_bwd_cons counterexampleFlowGeneral
          (by rw [counterexampleFlowGeneral_partNeg_partZone]; decide) ?_
      | refine counterexampleClusterGeneral.isResidualWalk_bwd_cons counterexampleFlowGeneral
          (by rw [counterexampleFlowGeneral_partZone_node]; decide) ?_
      | refine counterexampleClusterGeneral.isResidualWalk_fwd_cons counterexampleFlowGeneral
          (by rw [counterexampleFlowGeneral_partPos_partZone,
            Cluster.flowNetwork_cap_partPos_partZone]; decide) ?_
      | refine counterexampleClusterGeneral.isResidualWalk_fwd_cons counterexampleFlowGeneral
          (by rw [counterexampleFlowGeneral_partNeg_partZone,
            Cluster.flowNetwork_cap_partNeg_partZone]; decide) ?_
      | refine counterexampleClusterGeneral.isResidualWalk_fwd_cons counterexampleFlowGeneral
          (by rw [counterexampleFlowGeneral_partZone_node,
            Cluster.flowNetwork_cap_partZone_node]; decide) ?_
      | exact (counterexampleClusterGeneral.isResidualWalk_nil_iff _ _ _).mpr rfl)
  refine ⟨Function.surjective_id, fun n ↦ by fin_cases n <;> decide, hopt, hmax, hval,
    (counterexampleClusterGeneral.isResidualSimplePath_iff _ _ _ _).mpr ⟨hwalk, by decide⟩,
    rfl, by decide⟩

/-- Concrete cluster witnessing the equal-factor counterexample (`N = 2`, `Z = 2`, `P = 4 = 2^2`,
`ρ_N = ρ_Z = 1`, uniform capacity `2`): optimal partition size `s* = 1`, yet `G_f` has a simple
path of length `10 = 4·2 + 2 > 8 = 4·2`. -/
def counterexampleClusterEqual : Cluster (Fin 2) (Fin 2) (Fin 4) where
  cap _ := 2
  zone n := n
  rhoN := 1
  rhoZ := 1
  one_le_rhoZ := le_rfl
  rhoZ_le_rhoN := le_rfl

private def ceEqNode : Fin 4 → Fin 2
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0

/-- Concrete maximal flow `f` of value `ρ_N · P = 4` on `counterexampleClusterEqual.flowNetwork 1`.
-/
def counterexampleFlowEqual : (counterexampleClusterEqual.flowNetwork 1).Flow :=
  counterexampleClusterEqual.mkFlow 1
    (fun _ ↦ 1) (fun _ ↦ 0)
    (fun p z ↦ if z = ceEqNode p then 1 else 0)
    (fun _ _ ↦ 0)
    (fun p n ↦ if n = ceEqNode p then 1 else 0)
    (fun _ ↦ 2)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun p z ↦ by split_ifs <;> decide)
    (fun _ _ ↦ le_rfl)
    (fun p n ↦ by split_ifs <;> decide)
    (fun n ↦ by fin_cases n <;> decide)
    (fun p ↦ by fin_cases p <;> decide)
    (fun _ ↦ by decide)
    (fun p z ↦ by fin_cases p <;> fin_cases z <;> decide)
    (fun n ↦ by fin_cases n <;> decide)

private theorem counterexampleFlowEqual_source_partPos (p : Fin 4) :
    counterexampleFlowEqual .source (.partPos p) = 1 :=
  Cluster.mkFlow_source_partPos ..

private theorem counterexampleFlowEqual_source_partNeg (p : Fin 4) :
    counterexampleFlowEqual .source (.partNeg p) = 0 :=
  Cluster.mkFlow_source_partNeg ..

private theorem counterexampleFlowEqual_partPos_partZone (p p' : Fin 4) (z : Fin 2) :
    counterexampleFlowEqual (.partPos p) (.partZone p' z) =
      if p = p' then (if z = ceEqNode p then 1 else 0) else 0 :=
  Cluster.mkFlow_partPos_partZone ..

private theorem counterexampleFlowEqual_partZone_node (p : Fin 4) (z n : Fin 2) :
    counterexampleFlowEqual (.partZone p z) (.node n) =
      if n = z then (if n = ceEqNode p then 1 else 0) else 0 :=
  Cluster.mkFlow_partZone_node ..

/-- Explicit 10-arc simple directed path in `G_f` for `counterexampleFlowEqual` (`10 > 8 = 4N`). -/
def counterexamplePathEqual : List (ResArc (Vertex (Fin 2) (Fin 2) (Fin 4))) :=
  [ ⟨.partZone 0 1, .partPos 0, false⟩,
    ⟨.partPos 0, .partZone 0 0, true⟩,
    ⟨.partZone 0 0, .node 0, true⟩,
    ⟨.node 0, .partZone 1 0, false⟩,
    ⟨.partZone 1 0, .partPos 1, false⟩,
    ⟨.partPos 1, .partZone 1 1, true⟩,
    ⟨.partZone 1 1, .node 1, true⟩,
    ⟨.node 1, .partZone 2 1, false⟩,
    ⟨.partZone 2 1, .partPos 2, false⟩,
    ⟨.partPos 2, .partZone 2 0, true⟩ ]

/-- **Counterexample to Proposition 4 even when `ρ_Z = ρ_N` (attaining `4N + 2 = 10 > 8 = 4N`)**:
satisfies every standing hypothesis (`P = 4 = 2^2`, `1 ≤ ρ_Z = ρ_N`, surjective `zone`, positive
capacities, optimal partition size `s* = 1`, maximal flow of value `ρ_N · P = 4`). -/
theorem counterexample_prop4_equal_factors :
    counterexampleClusterEqual.rhoZ = counterexampleClusterEqual.rhoN ∧
    Function.Surjective counterexampleClusterEqual.zone ∧
    (∀ n, 0 < counterexampleClusterEqual.cap n) ∧
    counterexampleClusterEqual.IsOptimalPartitionSize 1 ∧
    counterexampleFlowEqual.IsMaxFlow ∧
    counterexampleFlowEqual.value =
      (counterexampleClusterEqual.rhoN * Fintype.card (Fin 4) : ℤ) ∧
    counterexampleClusterEqual.IsResidualSimplePath counterexampleFlowEqual
      (.partZone 0 1) (.partZone 2 0) counterexamplePathEqual ∧
    counterexamplePathEqual.length = 10 ∧
    4 * Fintype.card (Fin 2) < counterexamplePathEqual.length := by
  have hval : counterexampleFlowEqual.value =
      (counterexampleClusterEqual.rhoN * Fintype.card (Fin 4) : ℤ) := by
    rw [counterexampleClusterEqual.flow_value_eq_sum_source counterexampleFlowEqual]
    simp_rw [counterexampleFlowEqual_source_partPos, counterexampleFlowEqual_source_partNeg]
    decide
  have hmax : counterexampleFlowEqual.IsMaxFlow :=
    counterexampleClusterEqual.isMaxFlow_of_value_eq hval
  have hopt : counterexampleClusterEqual.IsOptimalPartitionSize 1 := by
    rw [counterexampleClusterEqual.isOptimalPartitionSize_iff]
    refine ⟨by omega, ⟨counterexampleClusterEqual.assignmentOfFlow counterexampleFlowEqual,
      counterexampleClusterEqual.isRealizable_assignmentOfFlow (by omega) hval⟩, fun s' hs' ↦ ?_⟩
    obtain ⟨α, hα⟩ := hs'
    obtain ⟨hrep, _, hcap⟩ := (counterexampleClusterEqual.isRealizable_iff s' α).mp hα
    by_contra hgt
    have hs2 : 2 ≤ s' := by omega
    have hsum : (∑ n : Fin 2, nodeLoad α n) * s' ≤
        ∑ n : Fin 2, counterexampleClusterEqual.cap n := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun n _ ↦ hcap n
    have hloads : ∑ n : Fin 2, nodeLoad α n = 4 := by
      rw [sum_nodeLoad]
      simp [hrep, counterexampleClusterEqual]
    have hcaps : ∑ n : Fin 2, counterexampleClusterEqual.cap n = 4 := by decide
    rw [hloads, hcaps] at hsum
    omega
  have hwalk : counterexampleClusterEqual.IsResidualWalk counterexampleFlowEqual
      (.partZone 0 1) (.partZone 2 0) counterexamplePathEqual := by
    unfold counterexamplePathEqual
    repeat (first
      | refine counterexampleClusterEqual.isResidualWalk_bwd_cons counterexampleFlowEqual
          (by rw [counterexampleFlowEqual_partPos_partZone]; decide) ?_
      | refine counterexampleClusterEqual.isResidualWalk_bwd_cons counterexampleFlowEqual
          (by rw [counterexampleFlowEqual_partZone_node]; decide) ?_
      | refine counterexampleClusterEqual.isResidualWalk_fwd_cons counterexampleFlowEqual
          (by rw [counterexampleFlowEqual_partPos_partZone,
            Cluster.flowNetwork_cap_partPos_partZone]; decide) ?_
      | refine counterexampleClusterEqual.isResidualWalk_fwd_cons counterexampleFlowEqual
          (by rw [counterexampleFlowEqual_partZone_node,
            Cluster.flowNetwork_cap_partZone_node]; decide) ?_
      | exact (counterexampleClusterEqual.isResidualWalk_nil_iff _ _ _).mpr rfl)
  refine ⟨rfl, Function.surjective_id, fun n ↦ by fin_cases n <;> decide, hopt, hmax, hval,
    (counterexampleClusterEqual.isResidualSimplePath_iff _ _ _ _).mpr ⟨hwalk, by decide⟩,
    rfl, by decide⟩

/-- Formal refutation of the literal `≤ 4N` claim in Proposition 4 (`main.tex`, lines 325–327) on
`G_f`, under all standing paper assumptions (`P = 2^k`, surjective `zone`, positive capacities,
optimal `s*`, and maximal flow of value `ρ_N · P`). -/
theorem proposition_four_literal_false :
    ¬ ∀ (N Z k : ℕ) (C : Cluster (Fin N) (Fin Z) (Fin (2 ^ k))),
        Function.Surjective C.zone →
        (∀ n, 0 < C.cap n) →
        ∀ (s : ℕ), C.IsOptimalPartitionSize s →
        ∀ (f : (C.flowNetwork s).Flow),
          f.IsMaxFlow →
          f.value = (C.rhoN * 2 ^ k : ℤ) →
          ∀ (u v : Vertex (Fin N) (Fin Z) (Fin (2 ^ k)))
            (arcs : List (ResArc (Vertex (Fin N) (Fin Z) (Fin (2 ^ k))))),
            C.IsResidualSimplePath f u v arcs → arcs.length ≤ 4 * N := by
  intro hall
  obtain ⟨hsurj, hpos, hopt, hmax, hval, hpath, _, hgt⟩ := counterexample_prop4_general
  have hle := hall 3 3 2 counterexampleClusterGeneral hsurj hpos 1 hopt
    counterexampleFlowGeneral hmax (by simpa using hval) _ _ _ hpath
  have hgt' : 4 * 3 < counterexamplePathGeneral.length := by simpa using hgt
  omega

/-- The literal `≤ 4N` bound on `G_f` fails even when `ρ_Z = ρ_N` (the paper's typical setting). -/
theorem proposition_four_literal_false_of_rhoZ_eq_rhoN :
    ¬ ∀ (N Z k : ℕ) (C : Cluster (Fin N) (Fin Z) (Fin (2 ^ k))),
        C.rhoZ = C.rhoN →
        Function.Surjective C.zone →
        (∀ n, 0 < C.cap n) →
        ∀ (s : ℕ), C.IsOptimalPartitionSize s →
        ∀ (f : (C.flowNetwork s).Flow),
          f.IsMaxFlow →
          f.value = (C.rhoN * 2 ^ k : ℤ) →
          ∀ (u v : Vertex (Fin N) (Fin Z) (Fin (2 ^ k)))
            (arcs : List (ResArc (Vertex (Fin N) (Fin Z) (Fin (2 ^ k))))),
            C.IsResidualSimplePath f u v arcs → arcs.length ≤ 4 * N := by
  intro hall
  obtain ⟨heq, hsurj, hpos, hopt, hmax, hval, hpath, _, hgt⟩ := counterexample_prop4_equal_factors
  have hle := hall 2 2 2 counterexampleClusterEqual heq hsurj hpos 1 hopt
    counterexampleFlowEqual hmax (by simpa using hval) _ _ _ hpath
  have hgt' : 4 * 2 < counterexamplePathEqual.length := by simpa using hgt
  omega

end Counterexamples

end Papers.arxiv_2302_13798
