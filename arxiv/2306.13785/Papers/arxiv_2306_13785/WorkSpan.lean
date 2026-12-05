module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Fork-Join DAG Work-Span Complexity Model

This module formalizes the fork-join directed acyclic graph (DAG) complexity model from
Section 2.3 of Kokorin, Aksenov, and Martsenyuk,
*Parallel-batched Interpolation Search Tree* (`arXiv:2306.13785`).

## Main definitions

* `DirPath`: directed paths in a `Digraph V` counted by number of vertices.
* `ForkJoinDAG`: finite acyclic directed graph with unique source, unique sink, and in-degree
  and out-degree at most two, equipped with `work` (vertex count) and `span` (maximum vertex
  count on a path from source to sink).
* `ForkJoin`: inductive fork-join computation algebra (`atomic`, `seq`, `par`) with a faithful
  compilation `ForkJoin.toDAG` to `ForkJoinDAG`.
* `ForkJoin.pfor` and `ForkJoin.pforList`: balanced binary fork-join parallel loops (`pfor`).
* `Timed`: a computed value bundled with its `ForkJoin` execution DAG.

## Main results

* `ForkJoin.toDAG_work` and `ForkJoin.toDAG_span`: the compiled `ForkJoinDAG` has exact work
  `e.work` and exact span `e.span`.
* `ForkJoin.work_pfor` and `ForkJoin.span_pfor_le`: exact work `∑ w_i + 2 * (n - 1)` and span
  `≤ sup s_i + 2 * Nat.clog 2 n` for `pfor`.
-/

public section

namespace Papers.arxiv_2306_13785

/-- A directed path in a `Digraph V` from `u` to `w` passing through `k` vertices (so a
single-vertex path has `k = 1`). -/
inductive DirPath {V : Type*} (G : Digraph V) : V → V → ℕ → Prop where
  /-- The trivial one-vertex path from `v` to `v`. -/
  | nil (v : V) : DirPath G v v 1
  /-- Extending a directed path by one directed edge `G.Adj u v`. -/
  | cons {u v w : V} {k : ℕ} (h : G.Adj u v) (p : DirPath G v w k) :
      DirPath G u w (k + 1)

/-- The vertex count of any directed path is positive. -/
theorem DirPath.pos {V : Type*} {G : Digraph V} {u v : V} {k : ℕ}
    (p : DirPath G u v k) : 0 < k := by
  cases p with
  | nil _ => exact Nat.zero_lt_one
  | cons _ _ => exact Nat.succ_pos _

/-- Concatenation of two directed paths sharing an intermediate vertex. -/
theorem DirPath.trans {V : Type*} {G : Digraph V} {u v w : V} {k₁ k₂ : ℕ}
    (p₁ : DirPath G u v k₁) (p₂ : DirPath G v w k₂) :
    DirPath G u w (k₁ + k₂ - 1) := by
  induction p₁ with
  | nil _ => simpa using p₂
  | @cons a b c m h pbc ih =>
    have hq := ih p₂
    have hpos : 0 < m + k₂ - 1 := hq.pos
    have heq : m + 1 + k₂ - 1 = (m + k₂ - 1) + 1 := by omega
    rw [heq]
    exact .cons h hq

/-- A directed path from `u` to `v` implies reflexive-transitive reachability. -/
theorem DirPath.reflTransGen {V : Type*} {G : Digraph V} {u v : V} {k : ℕ}
    (p : DirPath G u v k) : Relation.ReflTransGen G.Adj u v := by
  induction p with
  | nil _ => exact Relation.ReflTransGen.refl
  | cons h _ ih => exact Relation.ReflTransGen.head h ih

/-- Every directed path in a finite acyclic digraph visits at most `Fintype.card V` vertices. -/
theorem DirPath.le_card_of_acyclic {V : Type*} [Fintype V] {G : Digraph V}
    (hacyc : Relation.Acyclic G.Adj) {u v : V} {k : ℕ}
    (p : DirPath G u v k) : k ≤ Fintype.card V := by
  classical
  have hex : ∃ l : List V, l.length = k ∧ l.Nodup ∧
      ∀ x ∈ l, Relation.ReflTransGen G.Adj u x := by
    induction p with
    | nil x =>
      exact ⟨[x], rfl, List.nodup_singleton x, fun y hy ↦ by
        rw [List.mem_singleton.mp hy]⟩
    | @cons a b c m hab _ ih =>
      rcases ih with ⟨l, hlen, hnodup, hreach⟩
      have ha_not_mem : a ∉ l := by
        intro ha
        have hba : Relation.ReflTransGen G.Adj b a := hreach a ha
        have haa : Relation.TransGen G.Adj a a :=
          Relation.TransGen.head' hab hba
        exact hacyc.irrefl a haa
      refine ⟨a :: l, by simp [hlen], List.nodup_cons.mpr ⟨ha_not_mem, hnodup⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head hab (hreach x hxl)
  rcases hex with ⟨l, hlen, hnodup, _⟩
  calc k = l.length := hlen.symm
    _ = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- A fork-join execution DAG (Section 2.3): a finite acyclic `Digraph V` with a unique source
node (in-degree 0), a unique sink node (out-degree 0), and in-degree and out-degree at most 2
at every node. -/
@[ext]
structure ForkJoinDAG (V : Type*) [Fintype V] where
  /-- The underlying directed dependency graph. -/
  graph : Digraph V
  /-- The unique start (source) operation with no incoming edges. -/
  source : V
  /-- The unique end (sink) operation with no outgoing edges. -/
  sink : V
  /-- Acyclicity of the dependency relation. -/
  acyclic : Relation.Acyclic graph.Adj
  /-- Uniqueness of the source node (zero incoming edges). -/
  source_unique : ∀ v : V, (∀ u : V, ¬ graph.Adj u v) ↔ v = source
  /-- Uniqueness of the sink node (zero outgoing edges). -/
  sink_unique : ∀ v : V, (∀ w : V, ¬ graph.Adj v w) ↔ v = sink
  /-- Every node has at most two outgoing edges (fork nodes have two). -/
  out_le_two : ∀ v : V, ∃ w₁ w₂ : V, ∀ w : V, graph.Adj v w → w = w₁ ∨ w = w₂
  /-- Every node has at most two incoming edges (join nodes have two). -/
  in_le_two : ∀ v : V, ∃ u₁ u₂ : V, ∀ u : V, graph.Adj u v → u = u₁ ∨ u = u₂

/-- The work of a fork-join DAG: total number of operation nodes in the graph. -/
def ForkJoinDAG.work {V : Type*} [Fintype V] (_ : ForkJoinDAG V) : ℕ :=
  Fintype.card V

/-- The span of a fork-join DAG: maximum number of nodes on a directed path from `source`
to `sink`. -/
noncomputable def ForkJoinDAG.span {V : Type*} [Fintype V] (D : ForkJoinDAG V) : ℕ :=
  sSup {k : ℕ | DirPath D.graph D.source D.sink k}

/-- Every `source`-to-`sink` path length in a `ForkJoinDAG` is bounded above by `D.work`. -/
theorem ForkJoinDAG.bddAbove_paths {V : Type*} [Fintype V] (D : ForkJoinDAG V) :
    BddAbove {k : ℕ | DirPath D.graph D.source D.sink k} :=
  ⟨Fintype.card V, fun _ hk ↦ hk.le_card_of_acyclic D.acyclic⟩

/-- The span of a `ForkJoinDAG` never exceeds its work. -/
theorem ForkJoinDAG.span_le_work {V : Type*} [Fintype V] (D : ForkJoinDAG V) :
    D.span ≤ D.work := by
  unfold ForkJoinDAG.span ForkJoinDAG.work
  by_cases hne : {k : ℕ | DirPath D.graph D.source D.sink k}.Nonempty
  · exact csSup_le hne (fun _ hk ↦ hk.le_card_of_acyclic D.acyclic)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- Structured fork-join parallel computations corresponding to series-parallel fork-join DAGs. -/
inductive ForkJoin : Type where
  /-- A single unit-cost atomic operation. -/
  | atomic : ForkJoin
  /-- Sequential composition `seq a b`: executes `a` completely before `b`. -/
  | seq (a b : ForkJoin) : ForkJoin
  /-- Parallel fork-join composition `par a b`: forks `a` and `b` in parallel and joins them. -/
  | par (a b : ForkJoin) : ForkJoin
  deriving DecidableEq, Repr

/-- Work (total number of DAG nodes) of a `ForkJoin` computation. -/
@[expose] def ForkJoin.work : ForkJoin → ℕ
  | .atomic => 1
  | .seq a b => a.work + b.work
  | .par a b => a.work + b.work + 2

/-- Span (critical-path node count) of a `ForkJoin` computation. -/
@[expose] def ForkJoin.span : ForkJoin → ℕ
  | .atomic => 1
  | .seq a b => a.span + b.span
  | .par a b => max a.span b.span + 2

/-- Work of an atomic operation is `1`. -/
@[simp] theorem ForkJoin.work_atomic : ForkJoin.atomic.work = 1 := rfl

/-- Work of sequential composition is the sum of component works. -/
@[simp] theorem ForkJoin.work_seq (a b : ForkJoin) :
    (ForkJoin.seq a b).work = a.work + b.work := rfl

/-- Work of parallel composition adds `2` for the fork and join nodes. -/
@[simp] theorem ForkJoin.work_par (a b : ForkJoin) :
    (ForkJoin.par a b).work = a.work + b.work + 2 := rfl

/-- Span of an atomic operation is `1`. -/
@[simp] theorem ForkJoin.span_atomic : ForkJoin.atomic.span = 1 := rfl

/-- Span of sequential composition is the sum of component spans. -/
@[simp] theorem ForkJoin.span_seq (a b : ForkJoin) :
    (ForkJoin.seq a b).span = a.span + b.span := rfl

/-- Span of parallel composition adds `2` to the maximum branch span. -/
@[simp] theorem ForkJoin.span_par (a b : ForkJoin) :
    (ForkJoin.par a b).span = max a.span b.span + 2 := rfl

/-- Every `ForkJoin` computation has positive work. -/
theorem ForkJoin.work_pos (e : ForkJoin) : 0 < e.work := by
  induction e with
  | atomic => exact Nat.zero_lt_one
  | seq _ _ iha _ => simp only [work]; omega
  | par _ _ _ _ => simp only [work]; omega

/-- Every `ForkJoin` computation has positive span. -/
theorem ForkJoin.span_pos (e : ForkJoin) : 0 < e.span := by
  induction e with
  | atomic => exact Nat.zero_lt_one
  | seq _ _ iha _ => simp only [span]; omega
  | par _ _ _ _ => simp only [span]; omega

/-- Span of a `ForkJoin` computation never exceeds its work. -/
theorem ForkJoin.span_le_work (e : ForkJoin) : e.span ≤ e.work := by
  induction e with
  | atomic => exact le_rfl
  | seq _ _ iha ihb => simp only [span, work]; omega
  | par a b iha ihb =>
    simp only [span, work]
    have ha := a.work_pos
    have hb := b.work_pos
    omega

/-- Sequential repetition of `k` atomic steps (`1` step when `k = 0`). -/
@[expose] def ForkJoin.steps : ℕ → ForkJoin
  | 0 => .atomic
  | 1 => .atomic
  | k + 2 => .seq .atomic (.steps (k + 1))

/-- Work of `ForkJoin.steps k`. -/
@[simp] theorem ForkJoin.work_steps (k : ℕ) : (ForkJoin.steps k).work = max k 1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [steps, work, ih]
      omega

/-- Span of `ForkJoin.steps k`. -/
@[simp] theorem ForkJoin.span_steps (k : ℕ) : (ForkJoin.steps k).span = max k 1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [steps, span, ih]
      omega

/-- Vertex type of the fork-join DAG compiled from `e : ForkJoin`. -/
@[expose] def ForkJoin.Node : ForkJoin → Type
  | .atomic => Unit
  | .seq a b => a.Node ⊕ b.Node
  | .par a b => Option (Option (a.Node ⊕ b.Node))

/-- `Fintype` instance for the compiled vertex type `e.Node`. -/
instance ForkJoin.instFintypeNode : (e : ForkJoin) → Fintype e.Node
  | .atomic => inferInstanceAs (Fintype Unit)
  | .seq a b => @instFintypeSum a.Node b.Node (instFintypeNode a) (instFintypeNode b)
  | .par a b =>
    @instFintypeOption (Option (a.Node ⊕ b.Node))
      (@instFintypeOption (a.Node ⊕ b.Node)
        (@instFintypeSum a.Node b.Node (instFintypeNode a) (instFintypeNode b)))

/-- Source vertex of the compiled DAG for `e : ForkJoin`. -/
@[expose] def ForkJoin.srcNode : (e : ForkJoin) → e.Node
  | .atomic => ()
  | .seq a _ => Sum.inl a.srcNode
  | .par _ _ => none

/-- Sink vertex of the compiled DAG for `e : ForkJoin`. -/
@[expose] def ForkJoin.snkNode : (e : ForkJoin) → e.Node
  | .atomic => ()
  | .seq _ b => Sum.inr b.snkNode
  | .par _ _ => some none

/-- Edge relation of the compiled DAG for `e : ForkJoin`. -/
def ForkJoin.dagAdj : (e : ForkJoin) → e.Node → e.Node → Prop
  | .atomic, _, _ => False
  | .seq a b, u, v =>
    match u, v with
    | Sum.inl u₁, Sum.inl v₁ => a.dagAdj u₁ v₁
    | Sum.inr u₂, Sum.inr v₂ => b.dagAdj u₂ v₂
    | Sum.inl u₁, Sum.inr v₂ => u₁ = a.snkNode ∧ v₂ = b.srcNode
    | Sum.inr _, Sum.inl _ => False
  | .par a b, u, v =>
    match u, v with
    | none, some (some (Sum.inl v₁)) => v₁ = a.srcNode
    | none, some (some (Sum.inr v₂)) => v₂ = b.srcNode
    | some (some (Sum.inl u₁)), some none => u₁ = a.snkNode
    | some (some (Sum.inr u₂)), some none => u₂ = b.snkNode
    | some (some (Sum.inl u₁)), some (some (Sum.inl v₁)) => a.dagAdj u₁ v₁
    | some (some (Sum.inr u₂)), some (some (Sum.inr v₂)) => b.dagAdj u₂ v₂
    | _, _ => False

private theorem ForkJoin.card_node (e : ForkJoin) : Fintype.card e.Node = e.work := by
  induction e with
  | atomic =>
    change Fintype.card Unit = 1
    exact Fintype.card_unit
  | seq a b iha ihb =>
    have h : @Fintype.card (a.seq b).Node (a.seq b).instFintypeNode =
        @Fintype.card (a.Node ⊕ b.Node) (@instFintypeSum a.Node b.Node a.instFintypeNode
          b.instFintypeNode) := rfl
    rw [h, Fintype.card_sum, iha, ihb]
    rfl
  | par a b iha ihb =>
    let _ := a.instFintypeNode
    let _ := b.instFintypeNode
    have h : @Fintype.card (a.par b).Node (a.par b).instFintypeNode =
        Fintype.card (Option (Option (a.Node ⊕ b.Node))) := rfl
    rw [h, Fintype.card_option, Fintype.card_option, Fintype.card_sum, iha, ihb]
    rfl

private theorem ForkJoin.dagAdj_acyclic (e : ForkJoin) : Relation.Acyclic e.dagAdj := by
  induction e with
  | atomic =>
    refine ⟨fun x hx ↦ ?_⟩
    cases hx with
    | single h => exact h
    | tail _ h => exact h
  | seq a b iha ihb =>
    have hno_rl : ∀ (u : b.Node) (v : a.Node),
        ¬ Relation.TransGen (ForkJoin.seq a b).dagAdj (Sum.inr u) (Sum.inl v) := by
      intro u v h
      generalize h2 : (Sum.inl v : (a.seq b).Node) = t at h
      induction h generalizing v with
      | single hab =>
        subst h2; exact hab
      | @tail y z _ hyz ih =>
        subst h2
        rcases y with y₁ | y₂
        · exact ih y₁ rfl
        · exact hyz
    have hll : ∀ (u v : a.Node),
        Relation.TransGen (ForkJoin.seq a b).dagAdj (Sum.inl u) (Sum.inl v) →
        Relation.TransGen a.dagAdj u v := by
      intro u v h
      generalize h2 : (Sum.inl v : (a.seq b).Node) = t at h
      induction h generalizing v with
      | single hab =>
        subst h2; exact Relation.TransGen.single hab
      | @tail y z _ hyz ih =>
        subst h2
        rcases y with y₁ | y₂
        · exact Relation.TransGen.tail (ih y₁ rfl) hyz
        · exact False.elim hyz
    have hrr : ∀ (u v : b.Node),
        Relation.TransGen (ForkJoin.seq a b).dagAdj (Sum.inr u) (Sum.inr v) →
        Relation.TransGen b.dagAdj u v := by
      intro u v h
      generalize h2 : (Sum.inr v : (a.seq b).Node) = t at h
      induction h generalizing v with
      | single hab =>
        subst h2; exact Relation.TransGen.single hab
      | @tail y z hxy hyz ih =>
        subst h2
        rcases y with y₁ | y₂
        · exact False.elim (hno_rl u y₁ hxy)
        · exact Relation.TransGen.tail (ih y₂ rfl) hyz
    refine ⟨fun x hx ↦ ?_⟩
    rcases x with u | u
    · exact iha.irrefl u (hll u u hx)
    · exact ihb.irrefl u (hrr u u hx)
  | par a b iha ihb =>
    have hno_to_src : ∀ x, ¬ Relation.TransGen (ForkJoin.par a b).dagAdj x none := by
      intro x h
      generalize h2 : (none : (a.par b).Node) = t at h
      induction h with
      | single hab =>
        subst h2
        rcases x with _ | (_ | (_ | _)) <;> exact hab
      | @tail y _ _ hyz _ =>
        subst h2
        rcases y with _ | (_ | (_ | _)) <;> exact hyz
    have hno_from_snk : ∀ y,
        ¬ Relation.TransGen (ForkJoin.par a b).dagAdj (some none) y := by
      intro y h
      induction h with
      | single hab =>
        rcases y with _ | (_ | (_ | _)) <;> exact hab
      | tail _ _ ih => exact ih
    have hll : ∀ u v : a.Node,
        Relation.TransGen (ForkJoin.par a b).dagAdj
          (some (some (Sum.inl u))) (some (some (Sum.inl v))) →
        Relation.TransGen a.dagAdj u v := by
      intro u v h
      generalize h2 : (some (some (Sum.inl v)) : (a.par b).Node) = t at h
      induction h generalizing v with
      | single hab =>
        subst h2; exact Relation.TransGen.single hab
      | @tail y _ hxy hyz ih =>
        subst h2
        rcases y with _ | (_ | (y₁ | y₂))
        · exact False.elim (hno_to_src _ hxy)
        · exact False.elim hyz
        · exact Relation.TransGen.tail (ih y₁ rfl) hyz
        · exact False.elim hyz
    have hrr : ∀ u v : b.Node,
        Relation.TransGen (ForkJoin.par a b).dagAdj
          (some (some (Sum.inr u))) (some (some (Sum.inr v))) →
        Relation.TransGen b.dagAdj u v := by
      intro u v h
      generalize h2 : (some (some (Sum.inr v)) : (a.par b).Node) = t at h
      induction h generalizing v with
      | single hab =>
        subst h2; exact Relation.TransGen.single hab
      | @tail y _ hxy hyz ih =>
        subst h2
        rcases y with _ | (_ | (y₁ | y₂))
        · exact False.elim (hno_to_src _ hxy)
        · exact False.elim hyz
        · exact False.elim hyz
        · exact Relation.TransGen.tail (ih y₂ rfl) hyz
    refine ⟨fun x hx ↦ ?_⟩
    rcases x with _ | (_ | (u | u))
    · exact hno_to_src none hx
    · exact hno_from_snk (some none) hx
    · exact iha.irrefl u (hll u u hx)
    · exact ihb.irrefl u (hrr u u hx)

private theorem ForkJoin.dagAdj_source_unique (e : ForkJoin) :
    ∀ v : e.Node, (∀ u : e.Node, ¬ e.dagAdj u v) ↔ v = e.srcNode := by
  induction e with
  | atomic =>
    intro v
    constructor
    · intro _; cases v; rfl
    · intro _ _ h; exact h
  | seq a b iha ihb =>
    intro v
    rcases v with v₁ | v₂
    · constructor
      · intro h
        have hv : v₁ = a.srcNode := (iha v₁).mp (fun u₁ hu ↦ h (Sum.inl u₁) hu)
        exact congrArg Sum.inl hv
      · intro h u hu
        have hv : v₁ = a.srcNode := Sum.inl.inj h
        rcases u with u₁ | u₂
        · exact (iha v₁).mpr hv u₁ hu
        · exact hu
    · constructor
      · intro h
        exfalso
        have hv₂ : v₂ = b.srcNode := (ihb v₂).mp (fun u₂ hu ↦ h (Sum.inr u₂) hu)
        exact h (Sum.inl a.snkNode) ⟨rfl, hv₂⟩
      · intro h; cases h
  | par a b iha ihb =>
    intro v
    rcases v with _ | (_ | (v₁ | v₂))
    · constructor
      · intro _; rfl
      · intro _ u hu
        rcases u with _ | (_ | (_ | _)) <;> exact hu
    · constructor
      · intro h
        exfalso
        exact h (some (some (Sum.inl a.snkNode))) rfl
      · intro h; cases h
    · constructor
      · intro h
        exfalso
        have hv₁ : v₁ = a.srcNode := (iha v₁).mp
          (fun u₁ hu ↦ h (some (some (Sum.inl u₁))) hu)
        exact h none hv₁
      · intro h; cases h
    · constructor
      · intro h
        exfalso
        have hv₂ : v₂ = b.srcNode := (ihb v₂).mp
          (fun u₂ hu ↦ h (some (some (Sum.inr u₂))) hu)
        exact h none hv₂
      · intro h; cases h

private theorem ForkJoin.dagAdj_sink_unique (e : ForkJoin) :
    ∀ v : e.Node, (∀ w : e.Node, ¬ e.dagAdj v w) ↔ v = e.snkNode := by
  induction e with
  | atomic =>
    intro v
    constructor
    · intro _; cases v; rfl
    · intro _ _ h; exact h
  | seq a b iha ihb =>
    intro v
    rcases v with v₁ | v₂
    · constructor
      · intro h
        exfalso
        have hv₁ : v₁ = a.snkNode := (iha v₁).mp (fun w₁ hw ↦ h (Sum.inl w₁) hw)
        exact h (Sum.inr b.srcNode) ⟨hv₁, rfl⟩
      · intro h; cases h
    · constructor
      · intro h
        have hv₂ : v₂ = b.snkNode := (ihb v₂).mp (fun w₂ hw ↦ h (Sum.inr w₂) hw)
        exact congrArg Sum.inr hv₂
      · intro h w hw
        have hv₂ : v₂ = b.snkNode := Sum.inr.inj h
        rcases w with w₁ | w₂
        · exact hw
        · exact (ihb v₂).mpr hv₂ w₂ hw
  | par a b iha ihb =>
    intro v
    rcases v with _ | (_ | (v₁ | v₂))
    · constructor
      · intro h
        exfalso
        exact h (some (some (Sum.inl a.srcNode))) rfl
      · intro h; cases h
    · constructor
      · intro _; rfl
      · intro _ w hw
        rcases w with _ | (_ | (_ | _)) <;> exact hw
    · constructor
      · intro h
        exfalso
        have hv₁ : v₁ = a.snkNode := (iha v₁).mp (fun w₁ hw ↦ h (some (some (Sum.inl w₁))) hw)
        exact h (some none) hv₁
      · intro h; cases h
    · constructor
      · intro h
        exfalso
        have hv₂ : v₂ = b.snkNode := (ihb v₂).mp (fun w₂ hw ↦ h (some (some (Sum.inr w₂))) hw)
        exact h (some none) hv₂
      · intro h; cases h

private theorem ForkJoin.dagAdj_out_le_two (e : ForkJoin) :
    ∀ v : e.Node, ∃ w₁ w₂ : e.Node, ∀ w : e.Node, e.dagAdj v w → w = w₁ ∨ w = w₂ := by
  induction e with
  | atomic =>
    intro _; exact ⟨(), (), fun _ h ↦ False.elim h⟩
  | seq a b iha ihb =>
    intro v
    rcases v with v₁ | v₂
    · by_cases hv : v₁ = a.snkNode
      · refine ⟨Sum.inr b.srcNode, Sum.inr b.srcNode, fun w hw ↦ ?_⟩
        rcases w with w₁ | w₂
        · exact False.elim ((a.dagAdj_sink_unique v₁).mpr hv w₁ hw)
        · exact Or.inl (congrArg Sum.inr hw.2)
      · rcases iha v₁ with ⟨w₁, w₂, hw⟩
        refine ⟨Sum.inl w₁, Sum.inl w₂, fun w h ↦ ?_⟩
        rcases w with w' | w'
        · rcases hw w' h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact False.elim (hv h.1)
    · rcases ihb v₂ with ⟨w₁, w₂, hw⟩
      refine ⟨Sum.inr w₁, Sum.inr w₂, fun w h ↦ ?_⟩
      rcases w with w' | w'
      · exact False.elim h
      · rcases hw w' h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  | par a b iha ihb =>
    intro v
    rcases v with _ | (_ | (v₁ | v₂))
    · refine ⟨some (some (Sum.inl a.srcNode)), some (some (Sum.inr b.srcNode)), fun w hw ↦ ?_⟩
      rcases w with _ | (_ | (w₁ | w₂))
      · exact False.elim hw
      · exact False.elim hw
      · have h : w₁ = a.srcNode := hw
        subst h; exact Or.inl rfl
      · have h : w₂ = b.srcNode := hw
        subst h; exact Or.inr rfl
    · refine ⟨none, none, fun w hw ↦ ?_⟩
      rcases w with _ | (_ | (_ | _)) <;> exact False.elim hw
    · by_cases hv : v₁ = a.snkNode
      · refine ⟨some none, some none, fun w hw ↦ ?_⟩
        rcases w with _ | (_ | (w₁ | w₂))
        · exact False.elim hw
        · exact Or.inl rfl
        · exact False.elim ((a.dagAdj_sink_unique v₁).mpr hv w₁ hw)
        · exact False.elim hw
      · rcases iha v₁ with ⟨w₁, w₂, hw⟩
        refine ⟨some (some (Sum.inl w₁)), some (some (Sum.inl w₂)), fun w h ↦ ?_⟩
        rcases w with _ | (_ | (w' | w'))
        · exact False.elim h
        · exact False.elim (hv h)
        · rcases hw w' h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact False.elim h
    · by_cases hv : v₂ = b.snkNode
      · refine ⟨some none, some none, fun w hw ↦ ?_⟩
        rcases w with _ | (_ | (w₁ | w₂))
        · exact False.elim hw
        · exact Or.inl rfl
        · exact False.elim hw
        · exact False.elim ((b.dagAdj_sink_unique v₂).mpr hv w₂ hw)
      · rcases ihb v₂ with ⟨w₁, w₂, hw⟩
        refine ⟨some (some (Sum.inr w₁)), some (some (Sum.inr w₂)), fun w h ↦ ?_⟩
        rcases w with _ | (_ | (w' | w'))
        · exact False.elim h
        · exact False.elim (hv h)
        · exact False.elim h
        · rcases hw w' h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl

private theorem ForkJoin.dagAdj_in_le_two (e : ForkJoin) :
    ∀ v : e.Node, ∃ u₁ u₂ : e.Node, ∀ u : e.Node, e.dagAdj u v → u = u₁ ∨ u = u₂ := by
  induction e with
  | atomic =>
    intro _; exact ⟨(), (), fun _ h ↦ False.elim h⟩
  | seq a b iha ihb =>
    intro v
    rcases v with v₁ | v₂
    · rcases iha v₁ with ⟨u₁, u₂, hu⟩
      refine ⟨Sum.inl u₁, Sum.inl u₂, fun u h ↦ ?_⟩
      rcases u with u' | u'
      · rcases hu u' h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact False.elim h
    · by_cases hv : v₂ = b.srcNode
      · refine ⟨Sum.inl a.snkNode, Sum.inl a.snkNode, fun u hu ↦ ?_⟩
        rcases u with u₁ | u₂
        · exact Or.inl (congrArg Sum.inl hu.1)
        · exact False.elim ((b.dagAdj_source_unique v₂).mpr hv u₂ hu)
      · rcases ihb v₂ with ⟨u₁, u₂, hu⟩
        refine ⟨Sum.inr u₁, Sum.inr u₂, fun u h ↦ ?_⟩
        rcases u with u' | u'
        · exact False.elim (hv h.2)
        · rcases hu u' h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
  | par a b iha ihb =>
    intro v
    rcases v with _ | (_ | (v₁ | v₂))
    · refine ⟨none, none, fun u hu ↦ ?_⟩
      rcases u with _ | (_ | (_ | _)) <;> exact False.elim hu
    · refine ⟨some (some (Sum.inl a.snkNode)), some (some (Sum.inr b.snkNode)), fun u hu ↦ ?_⟩
      rcases u with _ | (_ | (u₁ | u₂))
      · exact False.elim hu
      · exact False.elim hu
      · have h : u₁ = a.snkNode := hu
        subst h; exact Or.inl rfl
      · have h : u₂ = b.snkNode := hu
        subst h; exact Or.inr rfl
    · by_cases hv : v₁ = a.srcNode
      · refine ⟨none, none, fun u hu ↦ ?_⟩
        rcases u with _ | (_ | (u₁ | u₂))
        · exact Or.inl rfl
        · exact False.elim hu
        · exact False.elim ((a.dagAdj_source_unique v₁).mpr hv u₁ hu)
        · exact False.elim hu
      · rcases iha v₁ with ⟨u₁, u₂, hu⟩
        refine ⟨some (some (Sum.inl u₁)), some (some (Sum.inl u₂)), fun u h ↦ ?_⟩
        rcases u with _ | (_ | (u' | u'))
        · exact False.elim (hv h)
        · exact False.elim h
        · rcases hu u' h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact False.elim h
    · by_cases hv : v₂ = b.srcNode
      · refine ⟨none, none, fun u hu ↦ ?_⟩
        rcases u with _ | (_ | (u₁ | u₂))
        · exact Or.inl rfl
        · exact False.elim hu
        · exact False.elim hu
        · exact False.elim ((b.dagAdj_source_unique v₂).mpr hv u₂ hu)
      · rcases ihb v₂ with ⟨u₁, u₂, hu⟩
        refine ⟨some (some (Sum.inr u₁)), some (some (Sum.inr u₂)), fun u h ↦ ?_⟩
        rcases u with _ | (_ | (u' | u'))
        · exact False.elim (hv h)
        · exact False.elim h
        · exact False.elim h
        · rcases hu u' h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl

/-- Compile a structured `ForkJoin` computation into its genuine `ForkJoinDAG`. -/
def ForkJoin.toDAG (e : ForkJoin) : ForkJoinDAG e.Node where
  graph := ⟨e.dagAdj⟩
  source := e.srcNode
  sink := e.snkNode
  acyclic := e.dagAdj_acyclic
  source_unique := e.dagAdj_source_unique
  sink_unique := e.dagAdj_sink_unique
  out_le_two := e.dagAdj_out_le_two
  in_le_two := e.dagAdj_in_le_two

/-- The work of the compiled DAG `e.toDAG` equals `e.work`. -/
theorem ForkJoin.toDAG_work (e : ForkJoin) : e.toDAG.work = e.work :=
  e.card_node

private theorem ForkJoin.dirPath_map {V W : Type*} {G : Digraph V} {H : Digraph W}
    (f : V → W) (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    {u v : V} {k : ℕ} (p : DirPath G u v k) : DirPath H (f u) (f v) k := by
  induction p with
  | nil x => exact .nil (f x)
  | cons h _ ih => exact .cons (hf _ _ h) ih

private theorem ForkJoin.exists_dirPath_span (e : ForkJoin) :
    DirPath e.toDAG.graph e.toDAG.source e.toDAG.sink e.span := by
  induction e with
  | atomic => exact .nil ()
  | seq a b iha ihb =>
    have ha : DirPath (ForkJoin.seq a b).toDAG.graph (Sum.inl a.srcNode) (Sum.inl a.snkNode)
        a.span :=
      dirPath_map Sum.inl (fun _ _ h ↦ h) iha
    have hb : DirPath (ForkJoin.seq a b).toDAG.graph (Sum.inr b.srcNode) (Sum.inr b.snkNode)
        b.span :=
      dirPath_map Sum.inr (fun _ _ h ↦ h) ihb
    have hedge : (ForkJoin.seq a b).toDAG.graph.Adj (Sum.inl a.snkNode) (Sum.inr b.srcNode) :=
      ⟨rfl, rfl⟩
    have hlink : DirPath (ForkJoin.seq a b).toDAG.graph (Sum.inl a.snkNode) (Sum.inr b.snkNode)
        (b.span + 1) :=
      .cons hedge hb
    have hcat := ha.trans hlink
    have heq : a.span + (b.span + 1) - 1 = (ForkJoin.seq a b).span := by
      simp [span]
    rwa [heq] at hcat
  | par a b iha ihb =>
    rcases le_total a.span b.span with hab | hba
    · have hb : DirPath (ForkJoin.par a b).toDAG.graph
          (some (some (Sum.inr b.srcNode))) (some (some (Sum.inr b.snkNode))) b.span :=
        dirPath_map (fun x ↦ some (some (Sum.inr x))) (fun _ _ h ↦ h) ihb
      have hje : (ForkJoin.par a b).toDAG.graph.Adj (some (some (Sum.inr b.snkNode)))
          (some none) := rfl
      have hfe : (ForkJoin.par a b).toDAG.graph.Adj none (some (some (Sum.inr b.srcNode))) := rfl
      have hjoin : DirPath (ForkJoin.par a b).toDAG.graph
          (some (some (Sum.inr b.snkNode))) (some none) 2 :=
        .cons hje (.nil (some none))
      have hmid := hb.trans hjoin
      have hfull : DirPath (ForkJoin.par a b).toDAG.graph none (some none) (b.span + 2 - 1 + 1) :=
        .cons hfe hmid
      have heq : b.span + 2 - 1 + 1 = (ForkJoin.par a b).span := by
        simp [span, max_eq_right hab]
      rwa [heq] at hfull
    · have ha : DirPath (ForkJoin.par a b).toDAG.graph
          (some (some (Sum.inl a.srcNode))) (some (some (Sum.inl a.snkNode))) a.span :=
        dirPath_map (fun x ↦ some (some (Sum.inl x))) (fun _ _ h ↦ h) iha
      have hje : (ForkJoin.par a b).toDAG.graph.Adj (some (some (Sum.inl a.snkNode)))
          (some none) := rfl
      have hfe : (ForkJoin.par a b).toDAG.graph.Adj none (some (some (Sum.inl a.srcNode))) := rfl
      have hjoin : DirPath (ForkJoin.par a b).toDAG.graph
          (some (some (Sum.inl a.snkNode))) (some none) 2 :=
        .cons hje (.nil (some none))
      have hmid := ha.trans hjoin
      have hfull : DirPath (ForkJoin.par a b).toDAG.graph none (some none) (a.span + 2 - 1 + 1) :=
        .cons hfe hmid
      have heq : a.span + 2 - 1 + 1 = (ForkJoin.par a b).span := by
        simp [span, max_eq_left hba]
      rwa [heq] at hfull

private theorem ForkJoin.dirPath_le_span (e : ForkJoin) :
    ∀ {k : ℕ}, DirPath e.toDAG.graph e.toDAG.source e.toDAG.sink k → k ≤ e.span := by
  induction e with
  | atomic =>
    intro k p
    cases p with
    | nil _ => exact le_rfl
    | cons h _ => exact False.elim h
  | seq a b iha ihb =>
    have hsplit : ∀ (u : a.Node) (k : ℕ),
        DirPath (ForkJoin.seq a b).toDAG.graph (Sum.inl u) (Sum.inr b.snkNode) k →
        ∃ k₁ k₂, k = k₁ + k₂ ∧
          DirPath a.toDAG.graph u a.snkNode k₁ ∧
          DirPath b.toDAG.graph b.srcNode b.snkNode k₂ := by
      intro u k p
      generalize h1 : (Sum.inl u : (a.seq b).Node) = s at p
      generalize h2 : (Sum.inr b.snkNode : (a.seq b).Node) = t at p
      induction p generalizing u with
      | nil _ => subst h1; cases h2
      | @cons x y z m hxy pyz ih =>
        subst h1; subst h2
        rcases y with y₁ | y₂
        · rcases ih y₁ rfl rfl with ⟨k₁, k₂, hkm, p₁, p₂⟩
          exact ⟨k₁ + 1, k₂, by omega, .cons hxy p₁, p₂⟩
        · rcases hxy with ⟨rfl, rfl⟩
          have hpure : ∀ (v : b.Node) (n : ℕ),
              DirPath (ForkJoin.seq a b).toDAG.graph (Sum.inr v) (Sum.inr b.snkNode) n →
              DirPath b.toDAG.graph v b.snkNode n := by
            intro v n q
            generalize hs : (Sum.inr v : (a.seq b).Node) = s' at q
            generalize ht : (Sum.inr b.snkNode : (a.seq b).Node) = t' at q
            induction q generalizing v with
            | nil _ =>
              subst hs
              have hv : v = b.snkNode := (Sum.inr.inj ht).symm
              subst hv; exact .nil _
            | @cons x' y' z' m' hx'y' _ ih' =>
              subst hs; subst ht
              rcases y' with y₁' | y₂'
              · exact False.elim hx'y'
              · exact .cons hx'y' (ih' y₂' rfl rfl)
          exact ⟨1, m, by omega, .nil a.snkNode, hpure b.srcNode m pyz⟩
    intro k p
    rcases hsplit a.srcNode k p with ⟨k₁, k₂, rfl, p₁, p₂⟩
    have h₁ := iha p₁
    have h₂ := ihb p₂
    simp only [span]
    omega
  | par a b iha ihb =>
    have hleft : ∀ (u : a.Node) (m : ℕ),
        DirPath (ForkJoin.par a b).toDAG.graph (some (some (Sum.inl u))) (some none) m →
        ∃ k₁, m = k₁ + 1 ∧ DirPath a.toDAG.graph u a.snkNode k₁ := by
      intro u m q
      generalize hs : (some (some (Sum.inl u)) : (a.par b).Node) = s at q
      generalize ht : (some none : (a.par b).Node) = t at q
      induction q generalizing u with
      | nil _ => subst hs; cases ht
      | @cons x y z n hxy qyz ih =>
        subst hs; subst ht
        rcases y with _ | (_ | (y₁ | y₂))
        · exact False.elim hxy
        · have hu : u = a.snkNode := hxy
          subst hu
          cases qyz with
          | nil _ => exact ⟨1, rfl, .nil a.snkNode⟩
          | @cons _ y' _ _ h' _ =>
            rcases y' with _ | (_ | (_ | _)) <;> exact False.elim h'
        · rcases ih y₁ rfl rfl with ⟨k₁, hkn, p₁⟩
          exact ⟨k₁ + 1, by omega, .cons hxy p₁⟩
        · exact False.elim hxy
    have hright : ∀ (u : b.Node) (m : ℕ),
        DirPath (ForkJoin.par a b).toDAG.graph (some (some (Sum.inr u))) (some none) m →
        ∃ k₂, m = k₂ + 1 ∧ DirPath b.toDAG.graph u b.snkNode k₂ := by
      intro u m q
      generalize hs : (some (some (Sum.inr u)) : (a.par b).Node) = s at q
      generalize ht : (some none : (a.par b).Node) = t at q
      induction q generalizing u with
      | nil _ => subst hs; cases ht
      | @cons x y z n hxy qyz ih =>
        subst hs; subst ht
        rcases y with _ | (_ | (y₁ | y₂))
        · exact False.elim hxy
        · have hu : u = b.snkNode := hxy
          subst hu
          cases qyz with
          | nil _ => exact ⟨1, rfl, .nil b.snkNode⟩
          | @cons _ y' _ _ h' _ =>
            rcases y' with _ | (_ | (_ | _)) <;> exact False.elim h'
        · exact False.elim hxy
        · rcases ih y₂ rfl rfl with ⟨k₂, hkn, p₂⟩
          exact ⟨k₂ + 1, by omega, .cons hxy p₂⟩
    intro k p
    cases p with
    | @cons _ y _ m hxy pyz =>
      rcases y with _ | (_ | (y₁ | y₂))
      · exact False.elim hxy
      · exact False.elim hxy
      · have hy : y₁ = a.srcNode := hxy
        subst hy
        rcases hleft a.srcNode m pyz with ⟨k₁, rfl, p₁⟩
        have h₁ := iha p₁
        simp only [span]
        omega
      · have hy : y₂ = b.srcNode := hxy
        subst hy
        rcases hright b.srcNode m pyz with ⟨k₂, rfl, p₂⟩
        have h₂ := ihb p₂
        simp only [span]
        omega

/-- The span of the compiled DAG `e.toDAG` equals `e.span`. -/
theorem ForkJoin.toDAG_span (e : ForkJoin) : e.toDAG.span = e.span := by
  unfold ForkJoinDAG.span
  apply le_antisymm
  · exact csSup_le ⟨e.span, e.exists_dirPath_span⟩ (fun _ hk ↦ e.dirPath_le_span hk)
  · exact le_csSup e.toDAG.bddAbove_paths e.exists_dirPath_span

/-- Balanced binary fork-join parallel loop (`pfor`, Section 2.4) over `Fin n`. -/
def ForkJoin.pfor : ∀ {n : ℕ}, (Fin n → ForkJoin) → ForkJoin
  | 0, _ => .atomic
  | 1, f => f 0
  | n + 2, f =>
    let mid := (n + 2) / 2
    .par
      (pfor (fun i : Fin mid ↦ f ⟨i.1, by omega⟩))
      (pfor (fun i : Fin (n + 2 - mid) ↦ f ⟨mid + i.1, by omega⟩))

/-- Exact work of `ForkJoin.pfor` on a nonempty index range (`n ≥ 1`): sum of body works plus
`2 * (n - 1)` fork/join overhead nodes. -/
theorem ForkJoin.work_pfor {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ForkJoin) :
    (ForkJoin.pfor f).work = (∑ i : Fin n, (f i).work) + 2 * (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      simp [pfor]
    | m + 2 =>
      set mid := (m + 2) / 2
      have hmid_pos : 1 ≤ mid := by omega
      have hmid_lt : mid < m + 2 := by omega
      have hrem_pos : 1 ≤ m + 2 - mid := by omega
      have hrem_lt : m + 2 - mid < m + 2 := by omega
      have ihL := ih mid hmid_lt hmid_pos (fun i : Fin mid ↦ f ⟨i.1, by omega⟩)
      have ihR := ih (m + 2 - mid) hrem_lt hrem_pos
        (fun i : Fin (m + 2 - mid) ↦ f ⟨mid + i.1, by omega⟩)
      have hsum : ∑ i : Fin (m + 2), (f i).work =
          (∑ i : Fin mid, (f ⟨i.1, by omega⟩).work) +
          (∑ i : Fin (m + 2 - mid), (f ⟨mid + i.1, by omega⟩).work) := by
        have hcast : mid + (m + 2 - mid) = m + 2 := by omega
        let g : Fin (mid + (m + 2 - mid)) → ℕ := fun i ↦ (f (Fin.cast hcast i)).work
        have h1 : ∑ i : Fin (m + 2), (f i).work = ∑ i : Fin (mid + (m + 2 - mid)), g i := by
          refine Fintype.sum_equiv (finCongr hcast.symm) _ _ ?_
          intro i
          simp [g]
        rw [h1, Fin.sum_univ_add]
        congr 1
      have hpfor : (pfor f).work =
          (pfor (fun i : Fin mid ↦ f ⟨i.1, by omega⟩)).work +
          (pfor (fun i : Fin (m + 2 - mid) ↦ f ⟨mid + i.1, by omega⟩)).work + 2 := by
        simp only [pfor, work, mid]
      rw [hpfor, ihL, ihR, hsum]
      omega

/-- General work upper bound for `ForkJoin.pfor` valid for all `n` (including `n = 0`). -/
theorem ForkJoin.work_pfor_le {n : ℕ} (f : Fin n → ForkJoin) :
    (ForkJoin.pfor f).work ≤ (∑ i : Fin n, (f i).work) + 2 * n + 1 := by
  rcases n with _ | m
  · simp [pfor]
  · rw [work_pfor (by omega)]
    omega

/-- Span upper bound for `ForkJoin.pfor` on a nonempty range: maximum body span plus
`2 * Nat.clog 2 n` fork/join overhead. -/
theorem ForkJoin.span_pfor_le {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ForkJoin) :
    (ForkJoin.pfor f).span ≤ (Finset.univ.sup fun i : Fin n ↦ (f i).span) + 2 * Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      simp only [pfor, Nat.clog_one_right, mul_zero, add_zero]
      exact Finset.le_sup (f := fun i : Fin 1 ↦ (f i).span) (Finset.mem_univ 0)
    | m + 2 =>
      set mid := (m + 2) / 2
      have hmid_pos : 1 ≤ mid := by omega
      have hmid_lt : mid < m + 2 := by omega
      have hrem_pos : 1 ≤ m + 2 - mid := by omega
      have hrem_lt : m + 2 - mid < m + 2 := by omega
      have ihL := ih mid hmid_lt hmid_pos (fun i : Fin mid ↦ f ⟨i.1, by omega⟩)
      have ihR := ih (m + 2 - mid) hrem_lt hrem_pos
        (fun i : Fin (m + 2 - mid) ↦ f ⟨mid + i.1, by omega⟩)
      have hsupL : (Finset.univ.sup fun i : Fin mid ↦ (f ⟨i.1, by omega⟩).span) ≤
          Finset.univ.sup fun i : Fin (m + 2) ↦ (f i).span := by
        refine Finset.sup_le fun i _ ↦ ?_
        let j : Fin (m + 2) := ⟨i.1, by omega⟩
        exact Finset.le_sup (f := fun k : Fin (m + 2) ↦ (f k).span) (Finset.mem_univ j)
      have hsupR : (Finset.univ.sup fun i : Fin (m + 2 - mid) ↦ (f ⟨mid + i.1, by omega⟩).span) ≤
          Finset.univ.sup fun i : Fin (m + 2) ↦ (f i).span := by
        refine Finset.sup_le fun i _ ↦ ?_
        let j : Fin (m + 2) := ⟨mid + i.1, by omega⟩
        exact Finset.le_sup (f := fun k : Fin (m + 2) ↦ (f k).span) (Finset.mem_univ j)
      have hclog : Nat.clog 2 (m + 2) = Nat.clog 2 ((m + 2 + 1) / 2) + 1 :=
        Nat.clog_of_two_le (by omega) (by omega)
      have hclogL : Nat.clog 2 mid ≤ Nat.clog 2 ((m + 2 + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hclogR : Nat.clog 2 (m + 2 - mid) ≤ Nat.clog 2 ((m + 2 + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hpfor : (pfor f).span =
          max (pfor (fun i : Fin mid ↦ f ⟨i.1, by omega⟩)).span
            (pfor (fun i : Fin (m + 2 - mid) ↦ f ⟨mid + i.1, by omega⟩)).span + 2 := by
        simp only [pfor, span, mid]
      rw [hpfor]
      omega

/-- Span bound for `ForkJoin.pfor` when every task has span at most `B` (valid for all `n`). -/
theorem ForkJoin.span_pfor_le_of_forall {n : ℕ} {B : ℕ} (hB : 1 ≤ B) (f : Fin n → ForkJoin)
    (hf : ∀ i : Fin n, (f i).span ≤ B) :
    (ForkJoin.pfor f).span ≤ B + 2 * Nat.clog 2 n := by
  rcases n with _ | m
  · simp only [pfor, span, Nat.clog_zero_right, mul_zero, add_zero]
    exact hB
  · calc (ForkJoin.pfor f).span
        ≤ (Finset.univ.sup fun i : Fin (m + 1) ↦ (f i).span) + 2 * Nat.clog 2 (m + 1) :=
          span_pfor_le (by omega) f
      _ ≤ B + 2 * Nat.clog 2 (m + 1) := by
          gcongr
          exact Finset.sup_le fun i _ ↦ hf i

/-- Parallel loop over a list of `ForkJoin` tasks. -/
def ForkJoin.pforList (l : List ForkJoin) : ForkJoin :=
  ForkJoin.pfor (fun i : Fin l.length ↦ l[i])

private theorem sum_fin_getElem_eq_list_sum (l : List ForkJoin) :
    (∑ i : Fin l.length, l[i].work) = (l.map ForkJoin.work).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    change ∑ i : Fin (tl.length + 1), (a :: tl)[i].work = a.work + ∑ i : Fin tl.length, tl[i].work
    rw [Fin.sum_univ_succ]
    rfl

/-- Work bound for `ForkJoin.pforList`. -/
theorem ForkJoin.work_pforList_le (l : List ForkJoin) :
    (ForkJoin.pforList l).work ≤ (l.map ForkJoin.work).sum + 2 * l.length + 1 := by
  unfold pforList
  have hsum := sum_fin_getElem_eq_list_sum l
  have h := work_pfor_le (fun i : Fin l.length ↦ l[i])
  omega

/-- Span bound for `ForkJoin.pforList` when every task in `l` has span at most `B`. -/
theorem ForkJoin.span_pforList_le_of_forall {B : ℕ} (hB : 1 ≤ B) (l : List ForkJoin)
    (hl : ∀ d ∈ l, d.span ≤ B) :
    (ForkJoin.pforList l).span ≤ B + 2 * Nat.clog 2 l.length := by
  unfold pforList
  exact span_pfor_le_of_forall hB (fun i : Fin l.length ↦ l[i])
    (fun i ↦ hl l[i] (List.getElem_mem i.2))

/-- Lower bound on `ForkJoin.pfor` span: a binary fork-join tree over `n` tasks has span at least
`2 * Nat.log 2 n`. -/
theorem ForkJoin.span_pfor_ge : ∀ {n : ℕ} (f : Fin n → ForkJoin),
    2 * Nat.log 2 n ≤ (ForkJoin.pfor f).span := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f
    match n with
    | 0 => simp [pfor]
    | 1 => simp [pfor]
    | m + 2 =>
      have hrem_lt : m + 2 - (m + 2) / 2 < m + 2 := by omega
      have h2rem : m + 2 ≤ 2 * (m + 2 - (m + 2) / 2) := by omega
      have hlog : Nat.log 2 (m + 2) ≤ Nat.log 2 (m + 2 - (m + 2) / 2) + 1 := by
        have h1 := Nat.log_mono_right (b := 2) h2rem
        rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)] at h1
        exact h1
      have ihR := ih (m + 2 - (m + 2) / 2) hrem_lt (fun i ↦ f ⟨(m + 2) / 2 + i.1, by omega⟩)
      unfold pfor
      simp only [span]
      omega

/-- Lower bound on `ForkJoin.pforList` span:
`2 * Nat.log 2 l.length ≤ (ForkJoin.pforList l).span`. -/
theorem ForkJoin.span_pforList_ge (l : List ForkJoin) :
    2 * Nat.log 2 l.length ≤ (ForkJoin.pforList l).span := by
  unfold pforList
  exact span_pfor_ge _

/-- Parallel loop of `n` constant-work (`O(1)`) iterations: `O(n)` work and `O(log n)` span
(Section 2.4). -/
theorem ForkJoin.pfor_const_bounds (n c : ℕ) (hc : 1 ≤ c) :
    let d := ForkJoin.pfor (fun _ : Fin n ↦ ForkJoin.steps c)
    d.work ≤ (c + 2) * n + 1 ∧ d.span ≤ c + 2 * Nat.clog 2 n := by
  dsimp only
  constructor
  · have h := work_pfor_le (fun _ : Fin n ↦ ForkJoin.steps c)
    have hsum : (∑ _ : Fin n, (ForkJoin.steps c).work) = n * c := by
      simp [work_steps, max_eq_left hc]
    rw [hsum] at h
    nlinarith
  · exact span_pfor_le_of_forall hc _ (fun _ ↦ by rw [span_steps, max_eq_left hc])

/-- A computed value of type `α` bundled with its fork-join execution DAG. -/
@[ext]
structure Timed (α : Type*) where
  /-- The computed output value. -/
  val : α
  /-- The fork-join execution DAG that produced `val`. -/
  dag : ForkJoin

/-- Return a value in a single atomic operation (`work = 1`, `span = 1`). -/
@[expose, simps]
def Timed.pure {α : Type*} (a : α) : Timed α :=
  ⟨a, .atomic⟩

/-- Sequential composition of two `Timed` computations. -/
@[expose, simps]
def Timed.bind {α β : Type*} (t : Timed α) (f : α → Timed β) : Timed β :=
  let r := f t.val
  ⟨r.val, .seq t.dag r.dag⟩

/-- Map a function over a `Timed` value with `c` additional sequential atomic steps. -/
@[expose, simps]
def Timed.mapSteps {α β : Type*} (t : Timed α) (f : α → β) (c : ℕ := 1) : Timed β :=
  ⟨f t.val, .seq t.dag (.steps c)⟩

/-- Parallel composition of two independent `Timed` computations combined by `f`. -/
@[expose, simps]
def Timed.par2 {α β γ : Type*} (t₁ : Timed α) (t₂ : Timed β) (f : α → β → γ) : Timed γ :=
  ⟨f t₁.val t₂.val, .par t₁.dag t₂.dag⟩

/-- Parallel map (`pfor`) over a list, returning the list of values and the `pforList` DAG. -/
@[expose] def Timed.pforMap {α β : Type*} (l : List α) (f : α → Timed β) : Timed (List β) :=
  ⟨l.map (fun x ↦ (f x).val), ForkJoin.pforList (l.map (fun x ↦ (f x).dag))⟩

/-- Output value of `Timed.pforMap`. -/
@[simp]
theorem Timed.pforMap_val {α β : Type*} (l : List α) (f : α → Timed β) :
    (Timed.pforMap l f).val = l.map (fun x ↦ (f x).val) := rfl

/-- Work bound for `Timed.pforMap`. -/
theorem Timed.work_pforMap_le {α β : Type*} (l : List α) (f : α → Timed β) :
    (Timed.pforMap l f).dag.work ≤
      (l.map fun x ↦ (f x).dag.work).sum + 2 * l.length + 1 := by
  unfold pforMap
  have h := ForkJoin.work_pforList_le (l.map fun x ↦ (f x).dag)
  rw [List.map_map, List.length_map] at h
  exact h

/-- Span bound for `Timed.pforMap` when every element computation has span at most `B`. -/
theorem Timed.span_pforMap_le {α β : Type*} {B : ℕ} (hB : 1 ≤ B) (l : List α) (f : α → Timed β)
    (hf : ∀ x ∈ l, (f x).dag.span ≤ B) :
    (Timed.pforMap l f).dag.span ≤ B + 2 * Nat.clog 2 l.length := by
  unfold pforMap
  have h := ForkJoin.span_pforList_le_of_forall hB (l.map fun x ↦ (f x).dag) (by
    intro d hd
    rcases List.mem_map.mp hd with ⟨x, hx, rfl⟩
    exact hf x hx)
  rw [List.length_map] at h
  exact h

/-- Span lower bound for `Timed.pforMap`. -/
theorem Timed.span_pforMap_ge {α β : Type*} (l : List α) (f : α → Timed β) :
    2 * Nat.log 2 l.length ≤ (Timed.pforMap l f).dag.span := by
  unfold pforMap
  simpa [List.length_map] using ForkJoin.span_pforList_ge (l.map fun x ↦ (f x).dag)

/-- Concrete Figure 1 fork-join execution DAG witness (`main.tex:170-184`):
a structured fork-join computation whose compiled `ForkJoinDAG` has `work = 10` and `span = 7`. -/
theorem fig1_forkJoin_witness :
    ∃ e : ForkJoin, e.toDAG.work = 10 ∧ e.toDAG.span = 7 := by
  refine ⟨.seq .atomic (.par (.seq .atomic (.seq .atomic (.seq .atomic .atomic)))
    (.seq .atomic (.seq .atomic .atomic))), ?_, ?_⟩
  · rw [ForkJoin.toDAG_work]; rfl
  · rw [ForkJoin.toDAG_span]; rfl

end Papers.arxiv_2306_13785
