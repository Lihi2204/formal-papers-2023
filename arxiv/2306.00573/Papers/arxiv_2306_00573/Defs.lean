module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Helmut Seidl, "Checking
   in Polynomial Time whether or not a Regular Tree Language is Deterministic Top-Down",
   arXiv:2306.00573, https://arxiv.org/abs/2306.00573. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Ranked Trees, Tree Automata, Exchange Property, and Conflicts

Core definitions and foundational properties for the Lean 4 formalization of
Sebastian Maneth and Helmut Seidl, *"Checking in Polynomial Time whether or not a Regular Tree
Language is Deterministic Top-Down"* (`arXiv:2306.00573`).

## Main definitions

* `Papers.arxiv_2306_00573.RankedAlphabet`: ranked alphabet `(Sym, arity)` (Section 2).
* `Papers.arxiv_2306_00573.Tree`, `Tree.nodes`, `Tree.replace`, `Tree.labelAt`: finite ordered
  ranked trees `T_Σ`, their node sets `N(t)`, labels, and subtree replacement `t[u ← s]`.
* `Papers.arxiv_2306_00573.Context`, `Context.plug`, `Context.comp`, `Context.holePos`:
  one-hole tree contexts `ℂ_Σ` and their correspondence with node positions.
* `Papers.arxiv_2306_00573.DBA`, `DBA.eval`, `DBA.evalContext`, `DBA.language`, `DBA.IsRun`,
  `DBA.Reachable`, `DBA.IsReduced`, `DBA.reduce`, `DBA.IsComplete`, `DBA.IsTrapState`,
  `DBA.complete`, `DBA.IsReducedUpToTrap`: deterministic bottom-up tree automata
  (Definition 1, completion, trap states, and reduction).
* `Papers.arxiv_2306_00573.DTA`, `DTA.IsRun`, `DTA.acceptsFrom`, `DTA.language`,
  `IsDeterministicTopDown`: deterministic top-down tree automata (Definition 2).
* `Papers.arxiv_2306_00573.HasExchangeProperty`: the subtree exchange property
  (Definition 3).
* `Papers.arxiv_2306_00573.DBA.IsConflict`, `DBA.HasConflict`: conflicts in a DBA
  (Definition 4).
* `Papers.arxiv_2306_00573.DBA.associatedDTA`: the powerset DTA `A'` associated to a DBA `A`
  (Section 3).

## Main results

* `Papers.arxiv_2306_00573.DBA.eval_eq_some_iff_exists_run`,
  `Papers.arxiv_2306_00573.DTA.acceptsFrom_iff_exists_run`: equivalence between recursive
  evaluation and node-labeled automaton runs.
* `Papers.arxiv_2306_00573.DBA.complete_language`,
  `Papers.arxiv_2306_00573.DBA.reduce_language`: language preservation under completion and
  reachability reduction.
* `Papers.arxiv_2306_00573.IsDeterministicTopDown.hasExchangeProperty`: every deterministic
  top-down tree language satisfies the exchange property.
* `Papers.arxiv_2306_00573.DBA.IsConflict.ne_left`, `DBA.IsConflict.ne_right`: in any conflict
  `(q, q', q'')`, we have `q ≠ q''` and `q' ≠ q''`.
-/

public section

namespace Papers.arxiv_2306_00573

universe u v w

/-! ### Sequencing `Option`-valued finite families -/

/-- Sequence a family of `Option` values indexed by `Fin k` into an `Option` family. -/
def optionSeq : ∀ {k : ℕ} {α : Type*}, (Fin k → Option α) → Option (Fin k → α)
  | 0, _, _ => some Fin.elim0
  | _ + 1, _, f =>
      match f 0, optionSeq (fun i => f i.succ) with
      | some a, some g => some (Fin.cons a g)
      | _, _ => none

/-- `optionSeq f = some g` iff every coordinate `f i` evaluates to `some (g i)`. -/
theorem optionSeq_eq_some_iff {k : ℕ} {α : Type*} {f : Fin k → Option α} {g : Fin k → α} :
    optionSeq f = some g ↔ ∀ i : Fin k, f i = some (g i) := by
  induction k with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _
      simp only [optionSeq, Option.some.injEq]
      funext i
      exact Fin.elim0 i
  | succ k ih =>
    constructor
    · intro h
      simp only [optionSeq] at h
      cases h0 : f 0 with
      | none => simp [h0] at h
      | some a =>
        cases hrest : optionSeq (fun i => f i.succ) with
        | none => simp [h0, hrest] at h
        | some gs =>
          simp only [h0, hrest, Option.some.injEq] at h
          subst h
          intro i
          refine Fin.cases ?_ ?_ i
          · simp [h0]
          · intro j
            simpa using (ih.mp hrest) j
    · intro h
      have h0 : f 0 = some (g 0) := h 0
      have hrest : optionSeq (fun i => f i.succ) = some (fun i => g i.succ) :=
        ih.mpr (fun i => h i.succ)
      simp only [optionSeq, h0, hrest, Option.some.injEq]
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

/-- `optionSeq` of constant-`some` values recovers the underlying family. -/
@[simp]
theorem optionSeq_some {k : ℕ} {α : Type*} (g : Fin k → α) :
    optionSeq (fun i => some (g i)) = some g :=
  optionSeq_eq_some_iff.mpr (fun _ => rfl)

/-- `optionSeq f = none` iff some coordinate is `none`. -/
theorem optionSeq_eq_none_iff {k : ℕ} {α : Type*} {f : Fin k → Option α} :
    optionSeq f = none ↔ ∃ i : Fin k, f i = none := by
  induction k with
  | zero =>
    simp [optionSeq]
  | succ k ih =>
    simp only [optionSeq]
    cases h0 : f 0 with
    | none =>
      exact ⟨fun _ => ⟨0, h0⟩, fun _ => rfl⟩
    | some a =>
      cases hrest : optionSeq (fun i => f i.succ) with
      | none =>
        obtain ⟨j, hj⟩ := ih.mp hrest
        exact ⟨fun _ => ⟨j.succ, hj⟩, fun _ => rfl⟩
      | some gs =>
        constructor
        · intro h; simp at h
        · rintro ⟨i, hi⟩
          refine Fin.cases ?_ ?_ i hi
          · intro h0'; simp [h0] at h0'
          · intro j hj
            have : optionSeq (fun l => f l.succ) = none := ih.mpr ⟨j, hj⟩
            simp [hrest] at this

/-! ### Ranked alphabets, trees, nodes, and contexts -/

/-- A ranked alphabet `Σ` consists of a carrier of symbols together with a nonnegative arity
for each symbol (Section 2 of `arXiv:2306.00573`). -/
structure RankedAlphabet where
  /-- The underlying type of symbols. -/
  Sym : Type u
  /-- The arity (rank) of each symbol. -/
  arity : Sym → ℕ

/-- The type `T_Σ` of finite, ordered, ranked trees over a ranked alphabet `R`
(Section 2 of `arXiv:2306.00573`). -/
inductive Tree (R : RankedAlphabet.{u}) : Type u
  /-- A tree node labeled by `f` with `R.arity f` ordered child subtrees. -/
  | node (f : R.Sym) (children : Fin (R.arity f) → Tree R) : Tree R

namespace Tree

variable {R : RankedAlphabet.{u}}

/-- The set `N(t)` of tree positions (nodes) of `t`, represented as 0-based child-index paths
from the root `[]` (`ε`). -/
def nodes : Tree R → Set (List ℕ)
  | .node _ cs => {[]} ∪ {u | ∃ (i : Fin _) (v : List ℕ), v ∈ (cs i).nodes ∧ u = i.val :: v}

/-- The root position `[]` belongs to `t.nodes` for every tree `t`. -/
@[simp]
theorem nil_mem_nodes (t : Tree R) : [] ∈ t.nodes := by
  cases t with
  | node f cs => exact Or.inl rfl

/-- Characterization of non-root positions in `(node f cs).nodes`. -/
theorem cons_mem_nodes_iff {f : R.Sym} {cs : Fin (R.arity f) → Tree R} {k : ℕ} {u : List ℕ} :
    (k :: u) ∈ (Tree.node f cs).nodes ↔ ∃ h : k < R.arity f, u ∈ (cs ⟨k, h⟩).nodes := by
  simp only [nodes, Set.mem_union, Set.mem_singleton_iff, List.cons_ne_nil, false_or,
    Set.mem_ofPred_eq, List.cons.injEq]
  constructor
  · rintro ⟨i, v, hv, rfl, rfl⟩
    exact ⟨i.isLt, hv⟩
  · rintro ⟨hk, hu⟩
    exact ⟨⟨k, hk⟩, u, hu, rfl, rfl⟩

/-- Child position `i.val :: u` is in `(node f cs).nodes` iff `u` is in `(cs i).nodes`. -/
@[simp]
theorem fin_cons_mem_nodes_iff {f : R.Sym} {cs : Fin (R.arity f) → Tree R}
    {i : Fin (R.arity f)} {u : List ℕ} :
    (i.val :: u) ∈ (Tree.node f cs).nodes ↔ u ∈ (cs i).nodes := by
  rw [cons_mem_nodes_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩

/-- Every valid node `u` of `t` has a well-defined symbol label `t.labelAt u hu`. -/
def labelAt : (t : Tree R) → (u : List ℕ) → u ∈ t.nodes → R.Sym
  | .node f _, [], _ => f
  | .node _ cs, k :: u, hu =>
      let h := cons_mem_nodes_iff.mp hu
      (cs ⟨k, h.1⟩).labelAt u h.2

/-- The label at the root of `node f cs` is `f`. -/
@[simp]
theorem labelAt_nil (f : R.Sym) (cs : Fin (R.arity f) → Tree R)
    (hu : [] ∈ (Tree.node f cs).nodes) :
    (Tree.node f cs).labelAt [] hu = f := by rfl

/-- The label at `i.val :: u` in `node f cs` equals the label at `u` in `cs i`. -/
@[simp]
theorem labelAt_cons (f : R.Sym) (cs : Fin (R.arity f) → Tree R)
    (i : Fin (R.arity f)) (u : List ℕ) (hu : (i.val :: u) ∈ (Tree.node f cs).nodes) :
    (Tree.node f cs).labelAt (i.val :: u) hu =
      (cs i).labelAt u (fin_cons_mem_nodes_iff.mp hu) := by rfl

/-- Subtree replacement `t[u ← s]`: replace the subtree rooted at position `u` in `t` with `s`
(leaves `t` unchanged if `u` is outside `t.nodes`). -/
def replace : Tree R → List ℕ → Tree R → Tree R
  | _, [], s => s
  | .node f cs, k :: u, s =>
      .node f fun i => if i.val = k then (cs i).replace u s else cs i

/-- Replacing at the root `[]` returns `s`. -/
@[simp]
theorem replace_nil (t s : Tree R) : t.replace [] s = s := by
  cases t; rfl

/-- Replacing at `i.val :: u` updates only the `i`-th child subtree. -/
theorem replace_cons_fin (f : R.Sym) (cs : Fin (R.arity f) → Tree R)
    (i : Fin (R.arity f)) (u : List ℕ) (s : Tree R) :
    (Tree.node f cs).replace (i.val :: u) s =
      .node f (Function.update cs i ((cs i).replace u s)) := by
  simp only [replace, node.injEq, heq_eq_eq, true_and]
  funext j
  by_cases hji : j = i
  · subst hji
    simp
  · have hne : j.val ≠ i.val := fun hv => hji (Fin.ext hv)
    simp [hne, Function.update_of_ne hji]

/-- The subtree of `t` rooted at a valid position `u ∈ t.nodes`. -/
def subtreeAt : (t : Tree R) → (u : List ℕ) → u ∈ t.nodes → Tree R
  | t, [], _ => t
  | .node _ cs, k :: u, hu =>
      let h := cons_mem_nodes_iff.mp hu
      (cs ⟨k, h.1⟩).subtreeAt u h.2

/-- The subtree at the root is the whole tree. -/
@[simp]
theorem subtreeAt_nil (t : Tree R) (hu : [] ∈ t.nodes) : t.subtreeAt [] hu = t := by
  cases t; rfl

/-- Replacing at `u` by the subtree already at `u` leaves `t` unchanged. -/
theorem replace_subtreeAt (t : Tree R) (u : List ℕ) (hu : u ∈ t.nodes) :
    t.replace u (t.subtreeAt u hu) = t := by
  induction t generalizing u with
  | node f cs ih =>
    cases u with
    | nil => rfl
    | cons k v =>
      have h := cons_mem_nodes_iff.mp hu
      have hsub : (Tree.node f cs).subtreeAt (k :: v) hu =
          (cs ⟨k, h.1⟩).subtreeAt v h.2 := rfl
      rw [hsub]
      simp only [replace, node.injEq, heq_eq_eq, true_and]
      funext i
      by_cases hik : i.val = k
      · have hi : i = ⟨k, h.1⟩ := Fin.ext hik
        subst hi
        simp [ih ⟨k, h.1⟩ v h.2]
      · simp [hik]

end Tree

/-- The type `ℂ_Σ` of one-hole tree contexts over a ranked alphabet `R`
(Section 2 of `arXiv:2306.00573`): either the variable hole `x`, or a symbol `f` with a
distinguished child position `pos` containing an inner context and all other positions filled
by trees. -/
inductive Context (R : RankedAlphabet.{u}) : Type u
  /-- The trivial context consisting solely of the hole `x`. -/
  | hole : Context R
  /-- A context `f(t₁, …, sub, …, tₖ)` with hole inside child `pos`. -/
  | node (f : R.Sym) (pos : Fin (R.arity f)) (sub : Context R)
      (siblings : {j : Fin (R.arity f) // j ≠ pos} → Tree R) : Context R

namespace Context

variable {R : RankedAlphabet.{u}}

/-- Plug a tree `t` into the unique hole of context `c`, producing `c[t]`. -/
def plug : Context R → Tree R → Tree R
  | .hole, t => t
  | .node f pos sub sibs, t =>
      .node f fun j => if h : j = pos then sub.plug t else sibs ⟨j, h⟩

/-- Plugging into the hole context returns `t`. -/
@[simp]
theorem plug_hole (t : Tree R) : (Context.hole : Context R).plug t = t := by rfl

/-- Plugging into a compound context plugs into the inner context at `pos`. -/
@[simp]
theorem plug_node (f : R.Sym) (pos : Fin (R.arity f)) (sub : Context R)
    (sibs : {j : Fin (R.arity f) // j ≠ pos} → Tree R) (t : Tree R) :
    (Context.node f pos sub sibs).plug t =
      .node f (fun j => if h : j = pos then sub.plug t else sibs ⟨j, h⟩) := by rfl

/-- Compose two contexts `c₁` (outer) and `c₂` (inner), representing `c₁[c₂]`. -/
def comp : Context R → Context R → Context R
  | .hole, c₂ => c₂
  | .node f pos sub sibs, c₂ => .node f pos (sub.comp c₂) sibs

/-- Left identity for context composition. -/
@[simp]
theorem comp_hole_left (c : Context R) : Context.hole.comp c = c := by rfl

/-- Composition on a compound context composes into the inner context. -/
@[simp]
theorem comp_node (f : R.Sym) (pos : Fin (R.arity f)) (sub : Context R)
    (sibs : {j : Fin (R.arity f) // j ≠ pos} → Tree R) (c₂ : Context R) :
    (Context.node f pos sub sibs).comp c₂ = .node f pos (sub.comp c₂) sibs := by rfl

/-- Right identity for context composition. -/
@[simp]
theorem comp_hole_right (c : Context R) : c.comp .hole = c := by
  induction c with
  | hole => rfl
  | node f pos sub sibs ih => simp [comp, ih]

/-- Plugging into a composed context equals nested plugging: `(c₁.comp c₂)[t] = c₁[c₂[t]]`. -/
@[simp]
theorem plug_comp (c₁ c₂ : Context R) (t : Tree R) :
    (c₁.comp c₂).plug t = c₁.plug (c₂.plug t) := by
  induction c₁ with
  | hole => rfl
  | node f pos sub sibs ih =>
    simp only [comp, plug_node, Tree.node.injEq, heq_eq_eq, true_and]
    funext j
    by_cases hj : j = pos
    · simp [hj, ih]
    · simp [hj]

/-- The node position of the hole `x` inside `c`. -/
def holePos : Context R → List ℕ
  | .hole => []
  | .node _ pos sub _ => pos.val :: sub.holePos

/-- The hole position of `Context.hole` is `[]`. -/
@[simp]
theorem holePos_hole : (Context.hole : Context R).holePos = [] := by rfl

/-- The hole position is always a valid node of `c.plug t`. -/
theorem holePos_mem_nodes_plug (c : Context R) (t : Tree R) :
    c.holePos ∈ (c.plug t).nodes := by
  induction c with
  | hole => exact Tree.nil_mem_nodes t
  | node f pos sub sibs ih =>
    simp only [holePos, plug_node, Tree.fin_cons_mem_nodes_iff, ↓reduceDIte]
    exact ih

/-- Replacing the subtree at `c.holePos` in `c.plug t` with `s` yields `c.plug s`. -/
theorem replace_holePos_plug (c : Context R) (t s : Tree R) :
    (c.plug t).replace c.holePos s = c.plug s := by
  induction c with
  | hole =>
    simp [plug_hole, holePos_hole]
  | node f pos sub sibs ih =>
    simp only [holePos, plug_node, Tree.replace_cons_fin, Tree.node.injEq, heq_eq_eq, true_and]
    funext j
    by_cases hj : j = pos
    · subst hj
      simp [ih]
    · simp [hj]

end Context

/-- Extract the context obtained by removing the subtree at valid position `u ∈ t.nodes`. -/
def Tree.contextAt {R : RankedAlphabet.{u}} :
    (t : Tree R) → (u : List ℕ) → u ∈ t.nodes → Context R
  | _, [], _ => .hole
  | .node f cs, k :: v, hu =>
      let h := Tree.cons_mem_nodes_iff.mp hu
      .node f ⟨k, h.1⟩ ((cs ⟨k, h.1⟩).contextAt v h.2) (fun j => cs j.1)

/-- Plugging any tree `s` into `t.contextAt u hu` equals `t.replace u s`. -/
theorem Tree.plug_contextAt {R : RankedAlphabet.{u}} (t : Tree R) (u : List ℕ)
    (hu : u ∈ t.nodes) (s : Tree R) :
    (t.contextAt u hu).plug s = t.replace u s := by
  induction t generalizing u with
  | node f cs ih =>
    cases u with
    | nil => rfl
    | cons k v =>
      have h := Tree.cons_mem_nodes_iff.mp hu
      simp only [contextAt, Context.plug_node, replace, Tree.node.injEq, heq_eq_eq, true_and]
      funext j
      by_cases hj : j = ⟨k, h.1⟩
      · subst hj
        simp [ih ⟨k, h.1⟩ v h.2]
      · have hne : j.val ≠ k := fun hv => hj (Fin.ext hv)
        simp [hj, hne]

/-! ### Deterministic bottom-up tree automata (Definition 1) -/

/-- A deterministic bottom-up tree automaton (DBA) `A = (Q, Σ, δ, F)` over ranked alphabet `R`
with partial deterministic transition function `delta` and final states `final`
(Definition 1, `\label{DBA}` in `arXiv:2306.00573`). -/
structure DBA (R : RankedAlphabet.{u}) (Q : Type v) where
  /-- Partial bottom-up transition function `δ(f, q₁…qₖ)`. -/
  delta : (f : R.Sym) → (Fin (R.arity f) → Q) → Option Q
  /-- Accepting (final) state set `F ⊆ Q`. -/
  final : Set Q

namespace DBA

variable {R : RankedAlphabet.{u}} {Q : Type v}

/-- The DBA `A_F'` obtained from `A` by replacing its final state set with `F'`. -/
def withFinal (A : DBA R Q) (F' : Set Q) : DBA R Q :=
  { A with final := F' }

/-- `withFinal` preserves `delta`. -/
@[simp]
theorem withFinal_delta (A : DBA R Q) (F' : Set Q) :
    (A.withFinal F').delta = A.delta := by rfl

/-- `withFinal` sets `final` to `F'`. -/
@[simp]
theorem withFinal_final (A : DBA R Q) (F' : Set Q) :
    (A.withFinal F').final = F' := by rfl

/-- Extended transition function `δ* : T_Σ → Option Q` evaluating a DBA bottom-up on a tree. -/
def eval (A : DBA R Q) : Tree R → Option Q
  | .node f cs => (optionSeq fun i => A.eval (cs i)).bind (A.delta f)

/-- Equation lemma for `DBA.eval` on a tree node. -/
theorem eval_node (A : DBA R Q) (f : R.Sym) (cs : Fin (R.arity f) → Tree R) :
    A.eval (.node f cs) = (optionSeq fun i => A.eval (cs i)).bind (A.delta f) := by rfl

/-- `withFinal` preserves `eval`. -/
@[simp]
theorem withFinal_eval (A : DBA R Q) (F' : Set Q) (t : Tree R) :
    (A.withFinal F').eval t = A.eval t := by
  induction t with
  | node f cs ih =>
    simp only [eval_node, withFinal_delta, ih]

/-- Characterization of `A.eval (node f cs) = some q`. -/
theorem eval_node_eq_some_iff (A : DBA R Q) (f : R.Sym) (cs : Fin (R.arity f) → Tree R) (q : Q) :
    A.eval (.node f cs) = some q ↔
      ∃ qs : Fin (R.arity f) → Q,
        (∀ i, A.eval (cs i) = some (qs i)) ∧ A.delta f qs = some q := by
  rw [eval_node, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨qs, hseq, hδ⟩
    exact ⟨qs, optionSeq_eq_some_iff.mp hseq, hδ⟩
  · rintro ⟨qs, hcs, hδ⟩
    exact ⟨qs, optionSeq_eq_some_iff.mpr hcs, hδ⟩

/-- Extended transition function `δ*(q, c)` evaluating a DBA on a context `c` starting from
state `q` at the hole. -/
def evalContext (A : DBA R Q) (q : Q) : Context R → Option Q
  | .hole => some q
  | .node f pos sub sibs =>
      (optionSeq fun j =>
        if h : j = pos then A.evalContext q sub else A.eval (sibs ⟨j, h⟩)).bind (A.delta f)

/-- Evaluating the trivial hole context yields `some q`. -/
@[simp]
theorem evalContext_hole (A : DBA R Q) (q : Q) : A.evalContext q .hole = some q := by rfl

/-- Evaluating a compound context evaluates the inner context at `pos` and siblings elsewhere. -/
theorem evalContext_node (A : DBA R Q) (q : Q) (f : R.Sym) (pos : Fin (R.arity f))
    (sub : Context R) (sibs : {j : Fin (R.arity f) // j ≠ pos} → Tree R) :
    A.evalContext q (.node f pos sub sibs) =
      (optionSeq fun j =>
        if h : j = pos then A.evalContext q sub else A.eval (sibs ⟨j, h⟩)).bind (A.delta f) := by
  rfl

/-- Bottom-up evaluation commutes with plugging a tree into a context:
`δ*(c[t]) = δ*(δ*(t), c)`. -/
theorem eval_plug (A : DBA R Q) (c : Context R) (t : Tree R) :
    A.eval (c.plug t) = (A.eval t).bind (fun q => A.evalContext q c) := by
  induction c with
  | hole =>
    cases h : A.eval t <;> simp [h]
  | node f pos sub sibs ih =>
    cases ht : A.eval t with
    | none =>
      simp only [Context.plug_node, eval_node]
      have hsub : A.eval (sub.plug t) = none := by simpa [ht] using ih
      have hnone :
          optionSeq (fun j => A.eval (if h : j = pos then sub.plug t else sibs ⟨j, h⟩)) = none :=
        optionSeq_eq_none_iff.mpr ⟨pos, by simp [hsub]⟩
      simp [hnone]
    | some q =>
      simp only [Context.plug_node, eval_node, evalContext_node, Option.bind_some]
      congr 1
      congr 1
      funext j
      by_cases hj : j = pos
      · simp [hj, ih, ht]
      · simp [hj]

/-- Bottom-up context evaluation commutes with context composition:
`δ*(q, c₁[c₂]) = δ*(δ*(q, c₂), c₁)`. -/
theorem evalContext_comp (A : DBA R Q) (q : Q) (c₁ c₂ : Context R) :
    A.evalContext q (c₁.comp c₂) = (A.evalContext q c₂).bind (fun r => A.evalContext r c₁) := by
  induction c₁ with
  | hole =>
    cases h : A.evalContext q c₂ <;> simp [h]
  | node f pos sub sibs ih =>
    cases h2 : A.evalContext q c₂ with
    | none =>
      simp only [Context.comp, evalContext_node]
      have hsub : A.evalContext q (sub.comp c₂) = none := by simpa [h2] using ih
      have hnone : optionSeq (fun j =>
          if h : j = pos then A.evalContext q (sub.comp c₂) else A.eval (sibs ⟨j, h⟩)) = none :=
        optionSeq_eq_none_iff.mpr ⟨pos, by simp [hsub]⟩
      simp [hnone]
    | some r =>
      simp only [Context.comp, evalContext_node, Option.bind_some]
      congr 1
      congr 1
      funext j
      by_cases hj : j = pos
      · simp [hj, ih, h2]
      · simp [hj]

/-- The tree language `L(A) = {t ∈ T_Σ | δ*(t) ∈ F}` recognized by DBA `A`. -/
def language (A : DBA R Q) : Set (Tree R) :=
  {t | ∃ q ∈ A.final, A.eval t = some q}

/-- Membership characterization for `DBA.language`. -/
theorem mem_language_iff (A : DBA R Q) (t : Tree R) :
    t ∈ A.language ↔ ∃ q ∈ A.final, A.eval t = some q := by rfl

/-- An `A`-run `ρ` on a tree `t` (Section 2, `main.tex:422-426`): a state assignment to nodes of
`t` respecting `δ` at every node `u ∈ N(t)`. -/
def IsRun (A : DBA R Q) (t : Tree R) (ρ : List ℕ → Q) : Prop :=
  ∀ (u : List ℕ) (hu : u ∈ t.nodes),
    A.delta (t.labelAt u hu) (fun i => ρ (u ++ [i.val])) = some (ρ u)

/-- Structural characterization of `DBA.IsRun` on a tree node `node f cs`. -/
theorem isRun_node_iff (A : DBA R Q) (f : R.Sym) (cs : Fin (R.arity f) → Tree R)
    (ρ : List ℕ → Q) :
    A.IsRun (.node f cs) ρ ↔
      A.delta f (fun i => ρ [i.val]) = some (ρ []) ∧
        ∀ i : Fin (R.arity f), A.IsRun (cs i) (fun v => ρ (i.val :: v)) := by
  constructor
  · intro hρ
    refine ⟨?_, ?_⟩
    · exact hρ [] (Tree.nil_mem_nodes _)
    · intro i v hv
      have h := hρ (i.val :: v) (Tree.fin_cons_mem_nodes_iff.mpr hv)
      exact h
  · rintro ⟨hroot, hsub⟩ u hu
    cases u with
    | nil => exact hroot
    | cons k v =>
      have h := Tree.cons_mem_nodes_iff.mp hu
      exact hsub ⟨k, h.1⟩ v h.2

/-- Recursive evaluation agrees with the existence of a DBA run on `t`. -/
theorem eval_eq_some_iff_exists_run (A : DBA R Q) (t : Tree R) (q : Q) :
    A.eval t = some q ↔ ∃ ρ : List ℕ → Q, A.IsRun t ρ ∧ ρ [] = q := by
  induction t generalizing q with
  | node f cs ih =>
    rw [eval_node_eq_some_iff]
    constructor
    · rintro ⟨qs, hcs, hδ⟩
      have hruns : ∀ i, ∃ ρ : List ℕ → Q, A.IsRun (cs i) ρ ∧ ρ [] = qs i :=
        fun i => (ih i (qs i)).mp (hcs i)
      choose ρs hρs hroot using hruns
      let ρ : List ℕ → Q := fun u =>
        match u with
        | [] => q
        | k :: v => if h : k < R.arity f then ρs ⟨k, h⟩ v else q
      refine ⟨ρ, (A.isRun_node_iff f cs ρ).mpr ⟨?_, ?_⟩, rfl⟩
      · have hch : (fun i : Fin (R.arity f) => ρ [i.val]) = qs := by
          funext i
          simp [ρ, i.isLt, hroot i]
        rw [hch]
        exact hδ
      · intro i
        have hfun : (fun v => ρ (i.val :: v)) = ρs i := by
          funext v
          simp [ρ, i.isLt]
        rw [hfun]
        exact hρs i
    · rintro ⟨ρ, hρ, hroot⟩
      obtain ⟨hδ, hsub⟩ := (A.isRun_node_iff f cs ρ).mp hρ
      refine ⟨fun i => ρ [i.val], fun i => (ih i (ρ [i.val])).mpr ⟨_, hsub i, rfl⟩, ?_⟩
      simpa [hroot] using hδ

/-- A state `q` of DBA `A` is *reachable* if there exists a tree `t ∈ T_Σ` with `δ*(t) = q`
(Section 3, `main.tex:462-463`). -/
def Reachable (A : DBA R Q) (q : Q) : Prop :=
  ∃ t : Tree R, A.eval t = some q

/-- Characterization of `DBA.Reachable`. -/
theorem reachable_iff (A : DBA R Q) (q : Q) :
    A.Reachable q ↔ ∃ t : Tree R, A.eval t = some q := by rfl

/-- A DBA `A` is *reduced* if every state is reachable (Section 3, `main.tex:464`). -/
def IsReduced (A : DBA R Q) : Prop :=
  ∀ q : Q, A.Reachable q

/-- Characterization of `DBA.IsReduced`. -/
theorem isReduced_iff (A : DBA R Q) : A.IsReduced ↔ ∀ q : Q, A.Reachable q := by rfl

/-- A DBA `A` is *complete* (total) if `δ(f, w)` is defined for every symbol `f` and state tuple
`w`. -/
def IsComplete (A : DBA R Q) : Prop :=
  ∀ (f : R.Sym) (w : Fin (R.arity f) → Q), (A.delta f w).isSome

/-- Every `(f, w)` has a transition target in a complete DBA. -/
theorem IsComplete.exists_delta {A : DBA R Q} (hcomp : A.IsComplete)
    (f : R.Sym) (w : Fin (R.arity f) → Q) : ∃ q : Q, A.delta f w = some q :=
  Option.isSome_iff_exists.mp (hcomp f w)

/-- Every tree evaluates to `some _` in a complete DBA. -/
theorem eval_isSome_of_isComplete {A : DBA R Q} (hcomp : A.IsComplete) (t : Tree R) :
    (A.eval t).isSome := by
  induction t with
  | node f cs ih =>
    have hq : ∀ i, ∃ q, A.eval (cs i) = some q := fun i => Option.isSome_iff_exists.mp (ih i)
    choose qs hqs using hq
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hcomp f qs)
    rw [Option.isSome_iff_exists]
    exact ⟨r, (A.eval_node_eq_some_iff f cs r).mpr ⟨qs, hqs, hr⟩⟩

/-- Every context evaluates to `some _` in a complete DBA. -/
theorem evalContext_isSome_of_isComplete {A : DBA R Q} (hcomp : A.IsComplete)
    (q : Q) (c : Context R) : (A.evalContext q c).isSome := by
  induction c with
  | hole => simp
  | node f pos sub sibs ih =>
    have hargs : ∀ j, ∃ r,
        (if h : j = pos then A.evalContext q sub else A.eval (sibs ⟨j, h⟩)) = some r := by
      intro j
      by_cases hj : j = pos
      · subst hj
        simpa using Option.isSome_iff_exists.mp ih
      · simpa [hj] using
          Option.isSome_iff_exists.mp (eval_isSome_of_isComplete hcomp (sibs ⟨j, hj⟩))
    choose rs hrs using hargs
    have hseq : optionSeq (fun j =>
        if h : j = pos then A.evalContext q sub else A.eval (sibs ⟨j, h⟩)) = some rs :=
      optionSeq_eq_some_iff.mpr hrs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hcomp f rs)
    rw [evalContext_node, hseq, Option.bind_some, hr]
    rfl

/-- A state `q_t` of DBA `A` is a *trap state* if `q_t ∉ F` and every transition whose input
tuple contains `q_t` goes to `q_t` (Section 3, `main.tex:727-729`). -/
def IsTrapState (A : DBA R Q) (q_t : Q) : Prop :=
  q_t ∉ A.final ∧
    ∀ (f : R.Sym) (w : Fin (R.arity f) → Q), (∃ i, w i = q_t) → A.delta f w = some q_t

/-- Trap states are non-final. -/
theorem IsTrapState.not_mem_final {A : DBA R Q} {q_t : Q} (h : A.IsTrapState q_t) :
    q_t ∉ A.final := h.1

/-- Any transition whose input tuple contains a trap state maps to that trap state. -/
theorem IsTrapState.delta_eq {A : DBA R Q} {q_t : Q} (h : A.IsTrapState q_t)
    (f : R.Sym) (w : Fin (R.arity f) → Q) (hw : ∃ i, w i = q_t) :
    A.delta f w = some q_t := h.2 f w hw

/-- Evaluating any context from a trap state either stays at the trap state or is undefined
(never reaching a final state). -/
theorem evalContext_trap_not_final {A : DBA R Q} {q_t : Q} (htrap : A.IsTrapState q_t)
    (c : Context R) : ∀ r ∈ A.final, A.evalContext q_t c ≠ some r := by
  have hstay : ∀ c' : Context R, A.evalContext q_t c' = some q_t ∨ A.evalContext q_t c' = none := by
    intro c'
    induction c' with
    | hole => exact Or.inl rfl
    | node f pos sub sibs ih =>
      rw [evalContext_node]
      rcases ih with hsub | hsub
      · cases hseq : optionSeq (fun j =>
            if h : j = pos then A.evalContext q_t sub else A.eval (sibs ⟨j, h⟩)) with
        | none => exact Or.inr rfl
        | some ws =>
          have hpos : ws pos = q_t := by
            have := (optionSeq_eq_some_iff.mp hseq) pos
            simp only [↓reduceDIte, hsub, Option.some.injEq] at this
            exact this.symm
          exact Or.inl (htrap.2 f ws ⟨pos, hpos⟩)
      · have hnone : optionSeq (fun j =>
            if h : j = pos then A.evalContext q_t sub else A.eval (sibs ⟨j, h⟩)) = none :=
          optionSeq_eq_none_iff.mpr ⟨pos, by simp [hsub]⟩
        simp [hnone]
  intro r hr hEq
  rcases hstay c with h1 | h2
  · rw [h1] at hEq
    cases hEq
    exact htrap.1 hr
  · simp [h2] at hEq

/-- A DBA is *reduced up to trap states* if every non-trap state is reachable. This holds both
for every reduced DBA and for the completion of every reduced DBA. -/
def IsReducedUpToTrap (A : DBA R Q) : Prop :=
  ∀ q : Q, ¬ A.IsTrapState q → A.Reachable q

/-- Every reduced DBA is reduced up to trap states. -/
theorem IsReduced.isReducedUpToTrap {A : DBA R Q} (hred : A.IsReduced) :
    A.IsReducedUpToTrap :=
  fun q _ => hred q

/-- In a DBA reduced up to trap states, if `δ(f, w) = some q` and `δ*(q, c) ∈ F`, then every
argument `w i` is reachable. -/
theorem reachable_of_delta_evalContext_mem_final {A : DBA R Q} (hred : A.IsReducedUpToTrap)
    {f : R.Sym} {w : Fin (R.arity f) → Q} {q r : Q} {c : Context R}
    (hδ : A.delta f w = some q) (hr : r ∈ A.final) (hc : A.evalContext q c = some r) :
    ∀ i : Fin (R.arity f), A.Reachable (w i) := by
  intro i
  apply hred (w i)
  intro htrap
  have hq : q = w i := by
    have := htrap.2 f w ⟨i, rfl⟩
    rw [hδ] at this
    exact Option.some.inj this
  subst hq
  exact evalContext_trap_not_final htrap c r hr hc

/-- The *completion* of a DBA `A` (Section 3, `main.tex:648-653`): adjoins a fresh non-final
trap state `none` (`q_trap`) and directs all undefined transitions (and transitions containing
`none`) to `none`. -/
def complete (A : DBA R Q) : DBA R (Option Q) where
  delta f w := some ((optionSeq w).bind (A.delta f))
  final := some '' A.final

/-- Transition function of `A.complete`. -/
@[simp]
theorem complete_delta (A : DBA R Q) (f : R.Sym) (w : Fin (R.arity f) → Option Q) :
    A.complete.delta f w = some ((optionSeq w).bind (A.delta f)) := by rfl

/-- Final states of `A.complete`. -/
@[simp]
theorem complete_final (A : DBA R Q) : A.complete.final = some '' A.final := by rfl

/-- The completion of any DBA is complete. -/
theorem complete_isComplete (A : DBA R Q) : A.complete.IsComplete :=
  fun _ _ => by simp

/-- The added state `none` is a trap state of `A.complete`. -/
theorem complete_isTrapState_none (A : DBA R Q) : A.complete.IsTrapState none := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, _, hq⟩; cases hq
  · intro f w ⟨i, hi⟩
    have hnone : optionSeq w = none := optionSeq_eq_none_iff.mpr ⟨i, hi⟩
    simp [hnone]

/-- Evaluation of `A.complete` on any tree `t` is exact: `A.complete.eval t = some (A.eval t)`. -/
@[simp]
theorem complete_eval (A : DBA R Q) (t : Tree R) :
    A.complete.eval t = some (A.eval t) := by
  induction t with
  | node f cs ih =>
    rw [eval_node, eval_node]
    have hseq : optionSeq (fun i => A.complete.eval (cs i)) = some (fun i => A.eval (cs i)) :=
      optionSeq_eq_some_iff.mpr ih
    rw [hseq, Option.bind_some, complete_delta]

/-- Evaluation of `A.complete` on a context from `some q` matches `A.evalContext q c`. -/
@[simp]
theorem complete_evalContext_some (A : DBA R Q) (q : Q) (c : Context R) :
    A.complete.evalContext (some q) c = some (A.evalContext q c) := by
  induction c with
  | hole => rfl
  | node f pos sub sibs ih =>
    rw [evalContext_node, evalContext_node]
    have hseq : optionSeq (fun j =>
          if h : j = pos then A.complete.evalContext (some q) sub
          else A.complete.eval (sibs ⟨j, h⟩)) =
        some (fun j =>
          if h : j = pos then A.evalContext q sub else A.eval (sibs ⟨j, h⟩)) := by
      rw [optionSeq_eq_some_iff]
      intro j
      by_cases hj : j = pos
      · simp [hj, ih]
      · simp [hj]
    rw [hseq, Option.bind_some, complete_delta]

/-- Completion preserves the recognized tree language: `L(A.complete) = L(A)`. -/
@[simp]
theorem complete_language (A : DBA R Q) : A.complete.language = A.language := by
  ext t
  simp only [mem_language_iff, complete_final, complete_eval, Set.mem_image, Option.some.injEq]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, ht⟩
    exact ⟨q, hq, ht⟩
  · rintro ⟨q, hq, ht⟩
    exact ⟨some q, ⟨q, hq, rfl⟩, ht⟩

/-- Completion of a reduced DBA is reduced up to trap states. -/
theorem IsReduced.complete_isReducedUpToTrap {A : DBA R Q} (hred : A.IsReduced) :
    A.complete.IsReducedUpToTrap := by
  intro q hnottrap
  cases q with
  | none => exact False.elim (hnottrap A.complete_isTrapState_none)
  | some q =>
    obtain ⟨t, ht⟩ := hred q
    exact ⟨t, by rw [complete_eval, ht]⟩

/-- The *reduction* of a DBA `A` to its subtype of reachable states (Section 3, `main.tex:464-467`).
If all argument states are reachable and `A.delta f w = some q`, then `q` is reachable as well. -/
def reduce (A : DBA R Q) : DBA R {q : Q // A.Reachable q} where
  delta f w :=
    match h : A.delta f (fun i => (w i).1) with
    | none => none
    | some q =>
        some ⟨q, by
          have ht : ∀ i, ∃ t : Tree R, A.eval t = some (w i).1 := fun i => (w i).2
          choose ts hts using ht
          exact ⟨.node f ts, (A.eval_node_eq_some_iff f ts q).mpr ⟨fun i => (w i).1, hts, h⟩⟩⟩
  final := {q | q.1 ∈ A.final}

/-- Final states of `A.reduce`. -/
@[simp]
theorem reduce_final (A : DBA R Q) : A.reduce.final = {q | q.1 ∈ A.final} := by rfl

/-- Characterization of `A.reduce.delta f w = some q`. -/
theorem reduce_delta_eq_some_iff (A : DBA R Q) (f : R.Sym)
    (w : Fin (R.arity f) → {q : Q // A.Reachable q}) (q : {q : Q // A.Reachable q}) :
    A.reduce.delta f w = some q ↔ A.delta f (fun i => (w i).1) = some q.1 := by
  simp only [reduce]
  split
  · rename_i hnone
    simp [hnone]
  · rename_i r hr
    simp only [hr, Option.some.injEq]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Characterization of `A.reduce.delta f w = none`. -/
theorem reduce_delta_eq_none_iff (A : DBA R Q) (f : R.Sym)
    (w : Fin (R.arity f) → {q : Q // A.Reachable q}) :
    A.reduce.delta f w = none ↔ A.delta f (fun i => (w i).1) = none := by
  simp only [reduce]
  split
  · rename_i hnone
    simp [hnone]
  · rename_i r hr
    simp [hr]

/-- Evaluation of `A.reduce` agrees with `A.eval` on underlying states. -/
theorem reduce_eval (A : DBA R Q) (t : Tree R) :
    (A.reduce.eval t).map Subtype.val = A.eval t := by
  induction t with
  | node f cs ih =>
    cases h : A.eval (.node f cs) with
    | none =>
      cases hr : A.reduce.eval (.node f cs) with
      | none => rfl
      | some q =>
        obtain ⟨qs, hqs, hδ⟩ := (A.reduce.eval_node_eq_some_iff f cs q).mp hr
        have hcs : ∀ i, A.eval (cs i) = some (qs i).1 := by
          intro i
          rw [← ih i, hqs i]
          rfl
        simp only [reduce] at hδ
        split at hδ
        · cases hδ
        · rename_i r hr'
          have : A.eval (.node f cs) = some r :=
            (A.eval_node_eq_some_iff f cs r).mpr ⟨fun i => (qs i).1, hcs, hr'⟩
          rw [h] at this
          cases this
    | some q =>
      obtain ⟨qs, hqs, hδ⟩ := (A.eval_node_eq_some_iff f cs q).mp h
      have hred_cs : ∀ i, A.reduce.eval (cs i) = some ⟨qs i, ⟨cs i, hqs i⟩⟩ := by
        intro i
        have hi := ih i
        rw [hqs i] at hi
        cases hri : A.reduce.eval (cs i) with
        | none => simp [hri] at hi
        | some ri =>
          simp only [hri, Option.map_some, Option.some.injEq] at hi
          exact congrArg some (Subtype.ext hi)
      have hδ' : A.reduce.delta f (fun i => ⟨qs i, ⟨cs i, hqs i⟩⟩) =
          some ⟨q, ⟨.node f cs, h⟩⟩ := by
        simp only [reduce]
        split
        · rename_i hnone
          rw [hδ] at hnone
          cases hnone
        · rename_i r hr'
          rw [hδ] at hr'
          cases hr'
          rfl
      have hred_t : A.reduce.eval (.node f cs) = some ⟨q, ⟨.node f cs, h⟩⟩ :=
        (A.reduce.eval_node_eq_some_iff f cs _).mpr ⟨fun i => ⟨qs i, ⟨cs i, hqs i⟩⟩, hred_cs, hδ'⟩
      simp [hred_t]

/-- `A.reduce` is reduced. -/
theorem reduce_isReduced (A : DBA R Q) : A.reduce.IsReduced := by
  rintro ⟨q, t, ht⟩
  refine ⟨t, ?_⟩
  have h := A.reduce_eval t
  rw [ht] at h
  cases hr : A.reduce.eval t with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    exact congrArg some (Subtype.ext h)

/-- Reduction preserves the recognized tree language: `L(A.reduce) = L(A)`. -/
@[simp]
theorem reduce_language (A : DBA R Q) : A.reduce.language = A.language := by
  ext t
  simp only [mem_language_iff, reduce_final, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, ht⟩
    refine ⟨q.1, hq, ?_⟩
    rw [← A.reduce_eval t, ht]
    rfl
  · rintro ⟨q, hq, ht⟩
    have h := A.reduce_eval t
    rw [ht] at h
    cases hr : A.reduce.eval t with
    | none => simp [hr] at h
    | some r =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      exact ⟨r, h.symm ▸ hq, rfl⟩

end DBA

/-! ### Deterministic top-down tree automata (Definition 2) -/

/-- A deterministic top-down tree automaton (DTA) `A = (Q, Σ, q₀, δ)` over ranked alphabet `R`
with initial state `init` and partial transition function `delta`
(Definition 2, `\label{DTA}` in `arXiv:2306.00573`). -/
structure DTA (R : RankedAlphabet.{u}) (Q : Type v) where
  /-- Initial state `q₀ ∈ Q`. -/
  init : Q
  /-- Partial top-down transition function `δ(q, f) ∈ Option (Fin (arity f) → Q)`. -/
  delta : Q → (f : R.Sym) → Option (Fin (R.arity f) → Q)

namespace DTA

variable {R : RankedAlphabet.{u}} {Q : Type v}

/-- The DTA `A_q` obtained from `A` by changing the initial state to `q` (`main.tex:439-440`). -/
def withInit (D : DTA R Q) (q : Q) : DTA R Q :=
  { D with init := q }

/-- `withInit` sets `init` to `q`. -/
@[simp]
theorem withInit_init (D : DTA R Q) (q : Q) : (D.withInit q).init = q := by rfl

/-- `withInit` preserves `delta`. -/
@[simp]
theorem withInit_delta (D : DTA R Q) (q : Q) : (D.withInit q).delta = D.delta := by rfl

/-- Recursive top-down acceptance from a starting state `q`. -/
def acceptsFrom (D : DTA R Q) (q : Q) : Tree R → Prop
  | .node f cs => ∃ qs : Fin (R.arity f) → Q, D.delta q f = some qs ∧
      ∀ i, D.acceptsFrom (qs i) (cs i)

/-- Unfolding lemma for `DTA.acceptsFrom` on a node. -/
theorem acceptsFrom_node_iff (D : DTA R Q) (q : Q) (f : R.Sym)
    (cs : Fin (R.arity f) → Tree R) :
    D.acceptsFrom q (.node f cs) ↔
      ∃ qs : Fin (R.arity f) → Q, D.delta q f = some qs ∧ ∀ i, D.acceptsFrom (qs i) (cs i) := by
  rfl

/-- `withInit` preserves `acceptsFrom`. -/
@[simp]
theorem withInit_acceptsFrom (D : DTA R Q) (q₀ q : Q) (t : Tree R) :
    (D.withInit q₀).acceptsFrom q t ↔ D.acceptsFrom q t := by
  induction t generalizing q with
  | node f cs ih =>
    simp only [acceptsFrom_node_iff, withInit_delta, ih]

/-- The tree language `L(D)` recognized by DTA `D`. -/
def language (D : DTA R Q) : Set (Tree R) :=
  {t | D.acceptsFrom D.init t}

/-- Membership characterization for `DTA.language`. -/
theorem mem_language_iff (D : DTA R Q) (t : Tree R) :
    t ∈ D.language ↔ D.acceptsFrom D.init t := by rfl

/-- A `D`-run `ρ` on a tree `t` (Section 2, `main.tex:441-445`): a state assignment to nodes of
`t` respecting `δ` at every node `u ∈ N(t)`. -/
def IsRun (D : DTA R Q) (t : Tree R) (ρ : List ℕ → Q) : Prop :=
  ∀ (u : List ℕ) (hu : u ∈ t.nodes),
    D.delta (ρ u) (t.labelAt u hu) = some (fun i => ρ (u ++ [i.val]))

/-- Structural characterization of `DTA.IsRun` on a tree node `node f cs`. -/
theorem isRun_node_iff (D : DTA R Q) (f : R.Sym) (cs : Fin (R.arity f) → Tree R)
    (ρ : List ℕ → Q) :
    D.IsRun (.node f cs) ρ ↔
      D.delta (ρ []) f = some (fun i => ρ [i.val]) ∧
        ∀ i : Fin (R.arity f), D.IsRun (cs i) (fun v => ρ (i.val :: v)) := by
  constructor
  · intro hρ
    refine ⟨?_, ?_⟩
    · exact hρ [] (Tree.nil_mem_nodes _)
    · intro i v hv
      exact hρ (i.val :: v) (Tree.fin_cons_mem_nodes_iff.mpr hv)
  · rintro ⟨hroot, hsub⟩ u hu
    cases u with
    | nil => exact hroot
    | cons k v =>
      have h := Tree.cons_mem_nodes_iff.mp hu
      exact hsub ⟨k, h.1⟩ v h.2

/-- Top-down acceptance from `q` holds iff there exists a `D`-run on `t` starting at `q`. -/
theorem acceptsFrom_iff_exists_run (D : DTA R Q) (q : Q) (t : Tree R) :
    D.acceptsFrom q t ↔ ∃ ρ : List ℕ → Q, D.IsRun t ρ ∧ ρ [] = q := by
  induction t generalizing q with
  | node f cs ih =>
    rw [acceptsFrom_node_iff]
    constructor
    · rintro ⟨qs, hδ, hcs⟩
      have hruns : ∀ i, ∃ ρ : List ℕ → Q, D.IsRun (cs i) ρ ∧ ρ [] = qs i :=
        fun i => (ih i (qs i)).mp (hcs i)
      choose ρs hρs hroot using hruns
      let ρ : List ℕ → Q := fun u =>
        match u with
        | [] => q
        | k :: v => if h : k < R.arity f then ρs ⟨k, h⟩ v else q
      refine ⟨ρ, (D.isRun_node_iff f cs ρ).mpr ⟨?_, ?_⟩, rfl⟩
      · have hch : (fun i : Fin (R.arity f) => ρ [i.val]) = qs := by
          funext i
          simp [ρ, i.isLt, hroot i]
        rw [hch]
        exact hδ
      · intro i
        have hfun : (fun v => ρ (i.val :: v)) = ρs i := by
          funext v
          simp [ρ, i.isLt]
        rw [hfun]
        exact hρs i
    · rintro ⟨ρ, hρ, hroot⟩
      obtain ⟨hδ, hsub⟩ := (D.isRun_node_iff f cs ρ).mp hρ
      refine ⟨fun i => ρ [i.val], ?_, fun i => (ih i (ρ [i.val])).mpr ⟨_, hsub i, rfl⟩⟩
      simpa [hroot] using hδ

/-- Reindex a DTA along a bijection `e : Q ≃ Q'`, preserving its recognized language. -/
def reindex (D : DTA R Q) {Q' : Type w} (e : Q ≃ Q') : DTA R Q' where
  init := e D.init
  delta q' f := (D.delta (e.symm q') f).map (fun qs i => e (qs i))

/-- Reindexing preserves `acceptsFrom`. -/
theorem reindex_acceptsFrom (D : DTA R Q) {Q' : Type w} (e : Q ≃ Q') (q : Q) (t : Tree R) :
    (D.reindex e).acceptsFrom (e q) t ↔ D.acceptsFrom q t := by
  induction t generalizing q with
  | node f cs ih =>
    simp only [acceptsFrom_node_iff, reindex, Equiv.symm_apply_apply, Option.map_eq_some_iff]
    constructor
    · rintro ⟨qs', ⟨qs, hδ, rfl⟩, hcs⟩
      exact ⟨qs, hδ, fun i => (ih i (qs i)).mp (hcs i)⟩
    · rintro ⟨qs, hδ, hcs⟩
      exact ⟨fun i => e (qs i), ⟨qs, hδ, rfl⟩, fun i => (ih i (qs i)).mpr (hcs i)⟩

/-- Reindexing preserves the recognized language. -/
@[simp]
theorem reindex_language (D : DTA R Q) {Q' : Type w} (e : Q ≃ Q') :
    (D.reindex e).language = D.language := by
  ext t
  exact D.reindex_acceptsFrom e D.init t

/-- Top-down evaluation of a context `c` from starting state `q` yields the unique state reached
at the hole of `c` (if all sibling subtrees are accepted). -/
def evalContext (D : DTA R Q) (q : Q) : Context R → Option Q
  | .hole => some q
  | .node f pos sub _ =>
      (D.delta q f).bind fun qs => D.evalContext (qs pos) sub

/-- Acceptance of `c.plug t` decomposes into accepting all siblings along `c`, reaching a unique
hole state `r = D.evalContext q c`, and accepting `t` from `r`. -/
theorem acceptsFrom_plug_iff (D : DTA R Q) (q : Q) (c : Context R) (t : Tree R) :
    D.acceptsFrom q (c.plug t) ↔
      ∃ r : Q, D.evalContext q c = some r ∧
        (∀ s : Tree R, D.acceptsFrom r s → D.acceptsFrom q (c.plug s)) ∧
        D.acceptsFrom r t := by
  induction c generalizing q with
  | hole =>
    simp only [Context.plug_hole, evalContext, Option.some.injEq]
    exact ⟨fun ht => ⟨q, rfl, fun _ hs => hs, ht⟩, fun ⟨_, hq, _, ht⟩ => hq ▸ ht⟩
  | node f pos sub sibs ih =>
    constructor
    · intro h
      obtain ⟨qs, hδ, hch⟩ := (D.acceptsFrom_node_iff q f _).mp h
      have hpos : D.acceptsFrom (qs pos) (sub.plug t) := by
        simpa using hch pos
      obtain ⟨r, hr_eval, hr_plug, hr_t⟩ := (ih (qs pos)).mp hpos
      refine ⟨r, ?_, ?_, hr_t⟩
      · simp [evalContext, hδ, hr_eval]
      · intro s hs
        rw [Context.plug_node, acceptsFrom_node_iff]
        refine ⟨qs, hδ, fun j => ?_⟩
        by_cases hj : j = pos
        · subst hj
          simpa using hr_plug s hs
        · have hj_ch := hch j
          simpa [hj] using hj_ch
    · rintro ⟨r, _, hplug, ht⟩
      exact hplug t ht

end DTA

/-- A tree language `L ⊆ T_Σ` is *deterministic top-down* if there exists a finite-state DTA
recognizing `L` (Section 3, `main.tex:458-459`). -/
def IsDeterministicTopDown {R : RankedAlphabet.{u}} (L : Set (Tree R)) : Prop :=
  ∃ (n : ℕ) (D : DTA R (Fin n)), D.language = L

/-- Universe-polymorphic characterization of `IsDeterministicTopDown`: a language is
deterministic top-down iff it is recognized by a DTA with any `Fintype` state set in any
universe `v`. -/
theorem isDeterministicTopDown_iff_exists_fintype {R : RankedAlphabet.{u}} (L : Set (Tree R)) :
    IsDeterministicTopDown L ↔
      ∃ (Q : Type v) (_ : Fintype Q) (D : DTA R Q), D.language = L := by
  constructor
  · rintro ⟨n, D, hD⟩
    refine ⟨ULift (Fin n), inferInstance, D.reindex Equiv.ulift.symm, ?_⟩
    simpa [DTA.reindex_language] using hD
  · rintro ⟨Q, hQ, D, hD⟩
    let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    exact ⟨Fintype.card Q, D.reindex e, by simpa [DTA.reindex_language] using hD⟩

/-- Convenience constructor: any DTA with a `Finite` state space witnesses
`IsDeterministicTopDown`. -/
theorem isDeterministicTopDown_of_finite {R : RankedAlphabet.{u}} {Q : Type v} [Finite Q]
    (D : DTA R Q) : IsDeterministicTopDown D.language := by
  have : Fintype Q := Fintype.ofFinite Q
  exact (isDeterministicTopDown_iff_exists_fintype.{u, v} D.language).mpr
    ⟨Q, inferInstance, D, rfl⟩

/-! ### Subtree exchange property (Definition 3) -/

/-- A tree language `L` fulfills the *exchange property* if whenever `t ∈ L`, `u ∈ N(t)`,
`t[u ← f(t₁,…,tₖ)] ∈ L`, and `t[u ← f(s₁,…,sₖ)] ∈ L`, then
`t[u ← f(t₁,…,t_{i-1},s_i,t_{i+1},…,tₖ)] ∈ L` for every `i`
(Definition 3, `\label{bExchange}` in `arXiv:2306.00573`). -/
def HasExchangeProperty {R : RankedAlphabet.{u}} (L : Set (Tree R)) : Prop :=
  ∀ (t : Tree R), t ∈ L → ∀ (u : List ℕ), u ∈ t.nodes →
    ∀ (f : R.Sym) (ts ss : Fin (R.arity f) → Tree R),
      t.replace u (.node f ts) ∈ L →
      t.replace u (.node f ss) ∈ L →
      ∀ i : Fin (R.arity f), t.replace u (.node f (Function.update ts i (ss i))) ∈ L

/-- Context-form consequence of the exchange property: if `c[f(t₁,…,tₖ)] ∈ L` and
`c[f(s₁,…,sₖ)] ∈ L`, then `c[f(t₁,…,s_i,…,tₖ)] ∈ L`. -/
theorem HasExchangeProperty.plug_exchange {R : RankedAlphabet.{u}} {L : Set (Tree R)}
    (hex : HasExchangeProperty L) (c : Context R) (f : R.Sym)
    (ts ss : Fin (R.arity f) → Tree R)
    (ht : c.plug (.node f ts) ∈ L) (hs : c.plug (.node f ss) ∈ L)
    (i : Fin (R.arity f)) :
    c.plug (.node f (Function.update ts i (ss i))) ∈ L := by
  have h1 : (c.plug (.node f ts)).replace c.holePos (.node f ts) ∈ L := by
    rwa [Context.replace_holePos_plug]
  have h2 : (c.plug (.node f ts)).replace c.holePos (.node f ss) ∈ L := by
    rwa [Context.replace_holePos_plug]
  have h3 := hex (c.plug (.node f ts)) ht c.holePos (Context.holePos_mem_nodes_plug c _) f ts ss
    h1 h2 i
  rwa [Context.replace_holePos_plug] at h3

/-- Every deterministic top-down tree language fulfills the exchange property. -/
theorem IsDeterministicTopDown.hasExchangeProperty {R : RankedAlphabet.{u}} {L : Set (Tree R)}
    (hdtd : IsDeterministicTopDown L) : HasExchangeProperty L := by
  obtain ⟨n, D, rfl⟩ := hdtd
  intro t _ u hu f ts ss ht hs i
  let c := t.contextAt u hu
  rw [← Tree.plug_contextAt t u hu] at ht hs ⊢
  obtain ⟨r₁, hev₁, hplug₁, hts⟩ := (D.acceptsFrom_plug_iff D.init c (.node f ts)).mp ht
  obtain ⟨r₂, hev₂, _, hss⟩ := (D.acceptsFrom_plug_iff D.init c (.node f ss)).mp hs
  have hr : r₁ = r₂ := Option.some.inj (hev₁.symm.trans hev₂)
  subst hr
  obtain ⟨qs₁, hδ₁, hch₁⟩ := (D.acceptsFrom_node_iff r₁ f ts).mp hts
  obtain ⟨qs₂, hδ₂, hch₂⟩ := (D.acceptsFrom_node_iff r₁ f ss).mp hss
  have hqs : qs₁ = qs₂ := Option.some.inj (hδ₁.symm.trans hδ₂)
  subst hqs
  apply hplug₁
  refine ⟨qs₁, hδ₁, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using hch₂ j
  · simp [Function.update_of_ne hj, hch₁ j]

/-! ### Conflicts and the associated DTA (Section 3) -/

namespace DBA

variable {R : RankedAlphabet.{u}} {Q : Type v}

/-- A state triple `(q, q', q'')` is a *conflict* of DBA `A` if there exist a symbol `f` of
arity `k ≥ 2`, a context `c`, state tuples `p, p' ∈ Q^k`, and an index `j ∈ Fin k` such that
(1) `δ(f, p) = q`, (2) `δ(f, p') = q'`, (3) `δ(f, p[j ↦ p'_j]) = q''`,
(4) `δ*(q, c) ∈ F` and `δ*(q', c) ∈ F`, and (5) `δ*(q'', c) ∉ F`
(Definition 4, `\label{df:conflict}` in `arXiv:2306.00573`). -/
def IsConflict (A : DBA R Q) (q q' q'' : Q) : Prop :=
  ∃ (f : R.Sym) (_ : 2 ≤ R.arity f) (c : Context R)
    (p p' : Fin (R.arity f) → Q) (j : Fin (R.arity f)),
    A.delta f p = some q ∧
    A.delta f p' = some q' ∧
    A.delta f (Function.update p j (p' j)) = some q'' ∧
    (∃ r ∈ A.final, A.evalContext q c = some r) ∧
    (∃ r' ∈ A.final, A.evalContext q' c = some r') ∧
    (∀ r'' ∈ A.final, A.evalContext q'' c ≠ some r'')

/-- Characterization of `DBA.IsConflict`. -/
theorem isConflict_iff (A : DBA R Q) (q q' q'' : Q) :
    A.IsConflict q q' q'' ↔
      ∃ (f : R.Sym) (_ : 2 ≤ R.arity f) (c : Context R)
        (p p' : Fin (R.arity f) → Q) (j : Fin (R.arity f)),
        A.delta f p = some q ∧
        A.delta f p' = some q' ∧
        A.delta f (Function.update p j (p' j)) = some q'' ∧
        (∃ r ∈ A.final, A.evalContext q c = some r) ∧
        (∃ r' ∈ A.final, A.evalContext q' c = some r') ∧
        (∀ r'' ∈ A.final, A.evalContext q'' c ≠ some r'') := by rfl

/-- A DBA `A` *has a conflict* if some triple `(q, q', q'')` is a conflict of `A`. -/
def HasConflict (A : DBA R Q) : Prop :=
  ∃ q q' q'' : Q, A.IsConflict q q' q''

/-- Characterization of `DBA.HasConflict`. -/
theorem hasConflict_iff (A : DBA R Q) :
    A.HasConflict ↔ ∃ q q' q'' : Q, A.IsConflict q q' q'' := by rfl

/-- In any conflict `(q, q', q'')`, we have `q ≠ q''` (`main.tex:489-490`). -/
theorem IsConflict.ne_left {A : DBA R Q} {q q' q'' : Q} (h : A.IsConflict q q' q'') :
    q ≠ q'' := by
  intro heq
  subst heq
  obtain ⟨_, _, c, _, _, _, _, _, _, ⟨r, hr, hrc⟩, _, hnot⟩ := h
  exact hnot r hr hrc

/-- In any conflict `(q, q', q'')`, we have `q' ≠ q''` (`main.tex:489-490`). -/
theorem IsConflict.ne_right {A : DBA R Q} {q q' q'' : Q} (h : A.IsConflict q q' q'') :
    q' ≠ q'' := by
  intro heq
  subst heq
  obtain ⟨_, _, c, _, _, _, _, _, _, _, ⟨r', hr', hr'c⟩, hnot⟩ := h
  exact hnot r' hr' hr'c

/-- Canonical empty tuple `Fin (R.arity f) → α` when `R.arity f = 0`. -/
def elimZeroArity {α : Type*} {f : R.Sym} (h0 : R.arity f = 0) : Fin (R.arity f) → α :=
  fun i => False.elim (Nat.not_lt_zero i.val (h0 ▸ i.isLt))

/-- The *associated DTA* `A' = (2^Q, Σ, F, δ')` of a DBA `A = (Q, Σ, δ, F)`
(Section 3, `main.tex:520-542`). For non-empty `Q₀ ⊆ Q`:
- if `arity f = 0`, `δ'(Q₀, f)` is defined iff some `f`-transition of `A` lands in `Q₀`;
- if `arity f ≥ 1`, `δ'(Q₀, f) = some (Q₁, …, Qₖ)` where `Qᵢ` collects all `i`-th input states
  of `f`-transitions of `A` landing in `Q₀` (empty if no such transition exists).
For `Q₀ = ∅`, `δ'(∅, f) = none`. -/
noncomputable def associatedDTA (A : DBA R Q) : DTA R (Set Q) := by
  classical
  exact
    { init := A.final
      delta := fun Q₀ f =>
        if _hQ₀ : Q₀.Nonempty then
          if h0 : R.arity f = 0 then
            if ∃ q ∈ Q₀, A.delta f (elimZeroArity h0) = some q then
              some (elimZeroArity h0)
            else
              none
          else
            some fun i =>
              {p : Q | ∃ w : Fin (R.arity f) → Q, w i = p ∧ ∃ q ∈ Q₀, A.delta f w = some q}
        else
          none }

/-- The initial state of `A.associatedDTA` is `A.final`. -/
@[simp]
theorem associatedDTA_init (A : DBA R Q) : A.associatedDTA.init = A.final := by rfl

/-- For the empty subset, `associatedDTA.delta ∅ f = none`. -/
@[simp]
theorem associatedDTA_delta_empty (A : DBA R Q) (f : R.Sym) :
    A.associatedDTA.delta ∅ f = none := by
  simp [associatedDTA]

/-- For a nullary symbol `a` (`R.arity a = 0`), `associatedDTA.delta Q₀ a` is defined iff
some `a`-transition of `A` lands in `Q₀`. -/
theorem associatedDTA_delta_zero_iff (A : DBA R Q) (Q₀ : Set Q) (f : R.Sym) (h0 : R.arity f = 0) :
    (∃ qs, A.associatedDTA.delta Q₀ f = some qs) ↔
      ∃ q ∈ Q₀, A.delta f (elimZeroArity h0) = some q := by
  classical
  simp only [associatedDTA, h0, ↓reduceDIte]
  split_ifs with hne hex
  · exact ⟨fun _ => hex, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ => h.elim, fun h => absurd h hex⟩
  · constructor
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨q, hq, _⟩; exact absurd ⟨q, hq⟩ hne

/-- For a symbol `f` of arity `k ≥ 1` and nonempty `Q₀`, `associatedDTA.delta Q₀ f` is always
defined and projects the `i`-th components of `f`-transitions landing in `Q₀`. -/
theorem associatedDTA_delta_pos (A : DBA R Q) {Q₀ : Set Q} (hQ₀ : Q₀.Nonempty)
    {f : R.Sym} (hk : R.arity f ≠ 0) :
    A.associatedDTA.delta Q₀ f =
      some (fun i =>
        {p : Q | ∃ w : Fin (R.arity f) → Q, w i = p ∧ ∃ q ∈ Q₀, A.delta f w = some q}) := by
  classical
  simp [associatedDTA, hQ₀, hk]

/-- No tree is accepted by `A.associatedDTA` starting from the empty subset `∅`. -/
theorem not_associatedDTA_acceptsFrom_empty (A : DBA R Q) (t : Tree R) :
    ¬ A.associatedDTA.acceptsFrom ∅ t := by
  cases t with
  | node f cs =>
    rintro ⟨qs, hδ, _⟩
    simp at hδ

/-- If `A.associatedDTA` accepts a tree from `Q₀`, then `Q₀` is nonempty. -/
theorem nonempty_of_associatedDTA_acceptsFrom {A : DBA R Q} {Q₀ : Set Q} {t : Tree R}
    (h : A.associatedDTA.acceptsFrom Q₀ t) : Q₀.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  exact A.not_associatedDTA_acceptsFrom_empty t h

end DBA

end Papers.arxiv_2306_00573

end
