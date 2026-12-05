module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Oriented
   spanning trees and stationary distribution of digraphs", arXiv:2307.01962,
   https://arxiv.org/abs/2307.01962, DOI: https://doi.org/10.1016/j.aam.2023.102576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01962.Defs
public import Papers.arxiv_2307_01962.MatrixPrelims
public import PaperLib.Combinatorics.Digraph.Eulerian
public import Mathlib.Data.List.Rotate

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Eulerian Circuits and the BEST Theorem for `arXiv:2307.01962`

Formalizes Eulerian digraphs, closed spanning Eulerian trails, Eulerian circuits (equivalence
classes of closed spanning Eulerian trails up to cyclic rotation of their arrow sequence), and the
bijective proof of the van Aardenne-Ehrenfest–de Bruijn–Smith–Tutte (BEST) formula counting
Eulerian circuits in terms of oriented spanning trees and outgoing vertex degrees.

## Main declarations

- `Papers.arxiv_2307_01962.IsEulerianDigraph`, `isEulerianDigraph_def`,
  `isEulerianDigraph_iff`, `isEulerianDigraph_of_nontrivial`
- `Papers.arxiv_2307_01962.ClosedEulerianTrail`, `closedEulerianTrailSetoid`, `EulerianCircuit`,
  `instFintypeClosedEulerianTrail`, `instFintypeEulerianCircuit`, `eulerianCircuitCount`
- `Papers.arxiv_2307_01962.eulerianCircuitCount_eq_spanningTreeCount_mul_prod_factorial`,
  `lemma2_2_best_theorem`, `lemma2_2_best_theorem_of_nontrivial`,
  `eulerianCircuitCount_pos_of_isEulerianDigraph`

## Source correspondence

- `arXiv:2307.01962`
  `Oriented_spanning_trees_and_stationary_distribution_of_digraphs.tex`:
  Section 1 (`\mathcal{E}(G)`: `EulerianCircuit`, `eulerianCircuitCount`) and Lemma 2.2
  (`\label{lem2.2}`: `IsEulerianDigraph`,
  `eulerianCircuitCount_eq_spanningTreeCount_mul_prod_factorial`, `lemma2_2_best_theorem`,
  `lemma2_2_best_theorem_of_nontrivial`).

## Formalization Notes

None. For `|V| = 1`, `IsEulerianDigraph` explicitly includes positive outdegree (`d_v^+(G) ≥ 1`);
for `2 ≤ |V|`, positive outdegree follows automatically via `isEulerianDigraph_of_nontrivial`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2307_01962

/-! ### Eulerian Digraphs, Closed Spanning Trails, and Eulerian Circuits -/

section Definitions
variable {V : Type*}

/-- A finite digraph `D` is Eulerian if it is strongly connected, balanced (`d⁻ = d⁺` at every
vertex), and every vertex has positive outdegree. -/
def IsEulerianDigraph [Fintype V] (D : Digraph V) : Prop :=
  D.IsStronglyConnected ∧ D.IsBalanced ∧ ∀ v : V, 0 < D.outDegree v

/-- Definitional expansion of `IsEulerianDigraph`. -/
theorem isEulerianDigraph_def [Fintype V] (D : Digraph V) :
    IsEulerianDigraph D ↔ D.IsStronglyConnected ∧ D.IsBalanced ∧ ∀ v : V, 0 < D.outDegree v := by
  unfold IsEulerianDigraph; rfl

@[simp, grind =] theorem isEulerianDigraph_iff [Fintype V] (D : Digraph V) :
    IsEulerianDigraph D ↔ D.IsStronglyConnected ∧ D.IsBalanced ∧ ∀ v : V, 0 < D.outDegree v :=
  isEulerianDigraph_def D

/-- Strong connectivity extracted from `IsEulerianDigraph`. -/
theorem IsEulerianDigraph.isStronglyConnected [Fintype V] {D : Digraph V}
    (h : IsEulerianDigraph D) : D.IsStronglyConnected := h.1
/-- Degree balance extracted from `IsEulerianDigraph`. -/
theorem IsEulerianDigraph.isBalanced [Fintype V] {D : Digraph V}
    (h : IsEulerianDigraph D) : D.IsBalanced := h.2.1
/-- Positive outdegree at every vertex of an Eulerian digraph. -/
theorem IsEulerianDigraph.outDegree_pos [Fintype V] {D : Digraph V}
    (h : IsEulerianDigraph D) (v : V) : 0 < D.outDegree v := h.2.2 v
/-- Positive indegree at every vertex of an Eulerian digraph. -/
theorem IsEulerianDigraph.inDegree_pos [Fintype V] {D : Digraph V}
    (h : IsEulerianDigraph D) (v : V) : 0 < D.inDegree v :=
  h.isBalanced.inDegree_eq_outDegree v ▸ h.outDegree_pos v

/-- On a finite vertex type with at least two vertices, strong connectivity and degree balance
suffice for `IsEulerianDigraph`. -/
theorem isEulerianDigraph_of_nontrivial [Fintype V] [Nontrivial V] {D : Digraph V}
    (hconn : D.IsStronglyConnected) (hbal : D.IsBalanced) : IsEulerianDigraph D :=
  ⟨hconn, hbal, outDegree_pos_of_isStronglyConnected hconn⟩

/-- A closed spanning Eulerian trail in `D`: a closed directed walk `p` at a basepoint `v` that
traverses every arc of `D` exactly once and reaches every vertex of `D` from `v`. -/
@[expose] def ClosedEulerianTrail (D : Digraph V) : Type _ :=
  { x : Σ v : V, TauCeti.ArrowWalk D.AdjHom v v //
      D.IsEulerianTrail x.2 ∧ ∀ u : V, Relation.ReflTransGen D.Adj x.1 u }
/-- Definitional expansion of `ClosedEulerianTrail`. -/
theorem closedEulerianTrail_def (D : Digraph V) :
    ClosedEulerianTrail D = { x : Σ v : V, TauCeti.ArrowWalk D.AdjHom v v //
      D.IsEulerianTrail x.2 ∧ ∀ u : V, Relation.ReflTransGen D.Adj x.1 u } := rfl

/-- Cyclic-rotation equivalence relation on closed spanning Eulerian trails of `D`. -/
def closedEulerianTrailSetoid (D : Digraph V) : Setoid (ClosedEulerianTrail D) where
  r x y := List.IsRotated x.1.2.arrows y.1.2.arrows
  iseqv := ⟨fun x ↦ List.IsRotated.refl x.1.2.arrows, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
@[simp, grind =] theorem closedEulerianTrailSetoid_r_iff {D : Digraph V}
    (x y : ClosedEulerianTrail D) :
    (closedEulerianTrailSetoid D).r x y ↔ List.IsRotated x.1.2.arrows y.1.2.arrows := by
  unfold closedEulerianTrailSetoid; rfl

/-- An Eulerian circuit of `D` is an equivalence class of closed spanning Eulerian trails modulo
cyclic rotation of their traversed arrow sequences. -/
@[expose] def EulerianCircuit (D : Digraph V) : Type _ := Quotient (closedEulerianTrailSetoid D)
/-- Definitional expansion of `EulerianCircuit`. -/
theorem eulerianCircuit_def (D : Digraph V) :
    EulerianCircuit D = Quotient (closedEulerianTrailSetoid D) := rfl

/-- Finiteness of closed spanning Eulerian trails on a finite digraph. -/
noncomputable instance instFintypeClosedEulerianTrail [Fintype V] (D : Digraph V) :
    Fintype (ClosedEulerianTrail D) :=
  have hlen : ∀ x : ClosedEulerianTrail D, x.1.2.vertices.length = D.arcCount + 1 := fun x ↦ by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
      List.length_map, TauCeti.ArrowWalk.length_arrows, x.2.1.length_eq_arcCount]
  let f : ClosedEulerianTrail D → V × (Fin (D.arcCount + 1) → V) :=
    fun x ↦ (x.1.1, fun i ↦ x.1.2.vertices[i.1]'(by rw [hlen x]; exact i.2))
  let _ : Finite (ClosedEulerianTrail D) := Finite.of_injective f <| by
    rintro ⟨⟨v₁, p₁⟩, hp₁⟩ ⟨⟨v₂, p₂⟩, hp₂⟩ h
    obtain ⟨hv, hfn⟩ := Prod.mk.inj h; subst hv
    have hverts : p₁.vertices = p₂.vertices := List.ext_getElem
      ((hlen ⟨⟨v₁, p₁⟩, hp₁⟩).trans (hlen ⟨⟨v₁, p₂⟩, hp₂⟩).symm)
      fun i hi₁ _ ↦ congrFun hfn ⟨i, (hlen ⟨⟨v₁, p₁⟩, hp₁⟩) ▸ hi₁⟩
    obtain rfl : p₁ = p₂ := TauCeti.ArrowWalk.vertices_injective hverts; rfl
  Fintype.ofFinite (ClosedEulerianTrail D)

/-- Finiteness of Eulerian circuits on a finite digraph. -/
noncomputable instance instFintypeEulerianCircuit [Fintype V] (D : Digraph V) :
    Fintype (EulerianCircuit D) :=
  let _ : Finite (EulerianCircuit D) :=
    Finite.of_surjective (Quotient.mk (closedEulerianTrailSetoid D)) Quotient.exists_rep
  Fintype.ofFinite (EulerianCircuit D)

/-- Number `ℰ(D)` of Eulerian circuits of a finite digraph `D`. -/
noncomputable def eulerianCircuitCount [Fintype V] (D : Digraph V) : ℕ :=
  Fintype.card (EulerianCircuit D)
/-- Definitional expansion of `eulerianCircuitCount`. -/
theorem eulerianCircuitCount_def [Fintype V] (D : Digraph V) :
    eulerianCircuitCount D = Fintype.card (EulerianCircuit D) := by
  unfold eulerianCircuitCount; rfl

end Definitions

/-! ### Non-Dependent Arc Walks and Anchored Trail Rotation Bijection -/

section ArcWalksAndRotation
variable {V : Type*} {D : Digraph V}

private def IsArcWalk (D : Digraph V) : V → V → List (DigraphArc D) → Prop
  | s, t, [] => s = t
  | s, t, e :: es => e.tail = s ∧ IsArcWalk D e.head t es
private theorem isArcWalk_append {s m t : V} {es₁ es₂ : List (DigraphArc D)}
    (h₁ : IsArcWalk D s m es₁) (h₂ : IsArcWalk D m t es₂) : IsArcWalk D s t (es₁ ++ es₂) := by
  induction es₁ generalizing s with
  | nil => obtain rfl : s = m := h₁; exact h₂
  | cons _ _ ih => exact ⟨h₁.1, ih h₁.2⟩
private theorem isArcWalk_of_append {s t : V} {es₁ es₂ : List (DigraphArc D)}
    (h : IsArcWalk D s t (es₁ ++ es₂)) : ∃ m : V, IsArcWalk D s m es₁ ∧ IsArcWalk D m t es₂ := by
  induction es₁ generalizing s with
  | nil => exact ⟨s, rfl, h⟩
  | cons _ _ ih => obtain ⟨m, hm₁, hm₂⟩ := ih h.2; exact ⟨m, ⟨h.1, hm₁⟩, hm₂⟩
private theorem isArcWalk_rotate {v : V} {es : List (DigraphArc D)} (hw : IsArcWalk D v v es)
    {n : ℕ} (hn : n < es.length) : IsArcWalk D es[n].tail es[n].tail (es.rotate n) := by
  have hdrop : es.drop n = es[n] :: es.drop (n + 1) := List.drop_eq_getElem_cons hn
  have hsplit : es = es.take n ++ (es[n] :: es.drop (n + 1)) := by
    rw [← hdrop, List.take_append_drop]
  obtain ⟨_, htake, hcons⟩ := isArcWalk_of_append (hsplit ▸ hw)
  rw [List.rotate_eq_drop_append_take hn.le, hdrop]
  exact isArcWalk_append (hcons.1 ▸ hcons) (hcons.1.symm ▸ htake)
private theorem isArcWalk_getLast_head {s t : V} {es : List (DigraphArc D)}
    (hw : IsArcWalk D s t es) (hne : es ≠ []) : (es.getLast hne).head = t := by
  induction es generalizing s with
  | nil => exact absurd rfl hne
  | cons _ rest ih =>
    rcases rest with _ | ⟨f, fs⟩ <;> [exact hw.2; skip]
    rw [List.getLast_cons (List.cons_ne_nil f fs)]; exact ih hw.2 (List.cons_ne_nil f fs)
private theorem isArcWalk_consec {s t : V} {es : List (DigraphArc D)} (hw : IsArcWalk D s t es)
    {k : ℕ} (hk : k + 1 < es.length) : es[k].head = es[k + 1].tail := by
  induction es generalizing s k with
  | nil => simp at hk
  | cons _ rest ih =>
    rcases k with _ | k
    · rcases rest with _ | ⟨_, _⟩ <;> [simp at hk; exact hw.2.1.symm]
    · exact ih hw.2 (Nat.lt_of_succ_lt_succ hk)
private theorem isArcWalk_degree_balance [DecidableEq V] {x y : V} {es : List (DigraphArc D)}
    (hw : IsArcWalk D x y es) (z : V) :
    (es.filter (fun e ↦ decide (e.head = z))).length + (if x = z then 1 else 0) =
      (es.filter (fun e ↦ decide (e.tail = z))).length + (if y = z then 1 else 0) := by
  induction es generalizing x with
  | nil => obtain rfl : x = y := hw; simp
  | cons e _ ih =>
    obtain ⟨rfl, hrest⟩ := hw; have := ih hrest; simp only [List.filter_cons]
    by_cases hh : e.head = z <;> by_cases ht : e.tail = z <;> simp_all <;> omega
private def walkOfArcs : ∀ {s t : V} (es : List (DigraphArc D)),
    IsArcWalk D s t es → TauCeti.ArrowWalk D.AdjHom s t
  | s, _, [], h => h ▸ TauCeti.ArrowWalk.nil s
  | _, _, e :: es, ⟨hs, hes⟩ =>
    hs ▸ (((TauCeti.ArrowWalk.nil e.tail).cons ⟨e.adj⟩).comp (walkOfArcs es hes))
private theorem arrows_walkOfArcs {s t : V} (es : List (DigraphArc D)) (hw : IsArcWalk D s t es) :
    (walkOfArcs es hw).arrows = es.map (digraphArcEquivSigmaAdjHom D) := by
  induction es generalizing s with
  | nil => obtain rfl : s = t := hw; simp [walkOfArcs]
  | cons _ _ ih => obtain ⟨rfl, _⟩ := hw; simp [walkOfArcs, TauCeti.ArrowWalk.arrows_comp, ih]
private def arcList {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) : List (DigraphArc D) :=
  p.arrows.map (digraphArcEquivSigmaAdjHom D).symm
private theorem isArcWalk_arcList {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    IsArcWalk D s t (arcList p) := by
  induction p with
  | nil => simp [arcList, IsArcWalk]
  | @cons m w p e ih =>
    have hmap : arcList (TauCeti.ArrowWalk.cons p e) = arcList p ++ [⟨m, w, e.down⟩] := by
      rw [arcList, TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton]
      congr 2; ext <;> simp
    rw [hmap]; exact isArcWalk_append ih ⟨rfl, rfl⟩
private abbrev AnchoredTrail (D : Digraph V) (e₀ : DigraphArc D) : Type _ :=
  { es : List (DigraphArc D) // IsArcWalk D e₀.tail e₀.tail es ∧ es.Nodup ∧
      (∀ e : DigraphArc D, e ∈ es) ∧ es.head? = some e₀ }
private noncomputable def eulerianCircuitEquivAnchoredTrail
    (hconn : D.IsStronglyConnected) (e₀ : DigraphArc D) :
    EulerianCircuit D ≃ AnchoredTrail D e₀ := by
  classical
  let toTrail : AnchoredTrail D e₀ → ClosedEulerianTrail D := fun es ↦
    ⟨⟨e₀.tail, walkOfArcs es.1 es.2.1⟩, ⟨Digraph.isEulerianTrail_iff.mpr <| by
      rw [arrows_walkOfArcs]
      exact ⟨es.2.2.1.map (digraphArcEquivSigmaAdjHom D).injective, fun a ↦ List.mem_map.mpr
        ⟨(digraphArcEquivSigmaAdjHom D).symm a, es.2.2.2.1 _,
          (digraphArcEquivSigmaAdjHom D).apply_symm_apply a⟩⟩,
      fun z ↦ hconn.reflTransGen e₀.tail z⟩⟩
  refine (Equiv.ofBijective (fun es ↦ Quotient.mk (closedEulerianTrailSetoid D) (toTrail es))
    ⟨?_, ?_⟩).symm
  · intro es₁ es₂ hq
    obtain ⟨n, hn⟩ : List.IsRotated es₁.1 es₂.1 := by
      simpa [toTrail, arrows_walkOfArcs, List.map_map] using
        (Quotient.exact hq).map (digraphArcEquivSigmaAdjHom D).symm
    have hpos : 0 < es₁.1.length := List.length_pos_of_mem (es₁.2.2.2.1 e₀)
    let k := n % es₁.1.length; have hk_lt : k < es₁.1.length := Nat.mod_lt n hpos
    have hk_rot : es₁.1.rotate k = es₂.1 := by rwa [List.rotate_mod]
    have hhead₁ : es₁.1[0]? = some e₀ := by rw [← List.head?_eq_getElem?, es₁.2.2.2.2]
    have hhead₂ : es₁.1[k]? = some e₀ := by rw [← List.head?_rotate hk_lt, hk_rot, es₂.2.2.2.2]
    have hget : es₁.1[k]'hk_lt = es₁.1[0]'hpos := Option.some.inj <| by
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hhead₂, hhead₁]
    exact Subtype.ext (by rw [← hk_rot, es₁.2.2.1.getElem_inj_iff.mp hget, List.rotate_zero])
  · intro c; obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have hl_nodup : (arcList x.1.2).Nodup :=
      x.2.1.nodup_arrows.map (digraphArcEquivSigmaAdjHom D).symm.injective
    have hl_mem : ∀ e : DigraphArc D, e ∈ arcList x.1.2 := fun e ↦ List.mem_map.mpr
      ⟨digraphArcEquivSigmaAdjHom D e, x.2.1.mem_arrows _,
        (digraphArcEquivSigmaAdjHom D).symm_apply_apply e⟩
    obtain ⟨n, hn_lt, hn_eq⟩ := List.mem_iff_getElem.mp (hl_mem e₀)
    let es' := (arcList x.1.2).rotate n
    have hes'_walk : IsArcWalk D e₀.tail e₀.tail es' := by
      simpa [es', hn_eq] using isArcWalk_rotate (isArcWalk_arcList x.1.2) hn_lt
    refine ⟨⟨es', hes'_walk, List.nodup_rotate.mpr hl_nodup,
        fun e ↦ List.mem_rotate.mpr (hl_mem e), by
          rw [List.head?_rotate hn_lt, List.getElem?_eq_getElem hn_lt, hn_eq]⟩,
      Quotient.sound ?_⟩
    change List.IsRotated (walkOfArcs es' hes'_walk).arrows x.1.2.arrows
    rw [arrows_walkOfArcs, show x.1.2.arrows = (arcList x.1.2).map (digraphArcEquivSigmaAdjHom D)
      by simp [arcList, List.map_map]]
    exact (List.IsRotated.forall (arcList x.1.2) n).map (digraphArcEquivSigmaAdjHom D)
end ArcWalksAndRotation

/-! ### Rotor Systems, Last-Exit Arborescences, and the BEST Formula -/

section BestBijection
variable {V : Type*}
private def IsRotorSystem (D : Digraph V) (e₀ : DigraphArc D)
    (L : V → List (DigraphArc D)) : Prop :=
  (∀ v : V, (L v).Nodup) ∧ (∀ v : V, ∀ e : DigraphArc D, e ∈ L v ↔ e.tail = v) ∧
    (L e₀.tail).head? = some e₀ ∧ ∃ hne : ∀ v : V, L v ≠ [],
      (toDirectedMultigraph D).IsAcyclicChoice e₀.tail
        (fun v : {v : V // v ≠ e₀.tail} ↦ (L v.1).getLast (hne v.1))
private abbrev RotorSystem (D : Digraph V) (e₀ : DigraphArc D) : Type _ :=
  { L : V → List (DigraphArc D) // IsRotorSystem D e₀ L }
private theorem idxOf_le_idxOf_getLast_filter {α : Type*} [DecidableEq α] {es : List α}
    (hnodup : es.Nodup) (p : α → Bool) (hne : es.filter p ≠ []) {a : α} (ha : a ∈ es.filter p) :
    es.idxOf a ≤ es.idxOf ((es.filter p).getLast hne) := by
  induction es with
  | nil => simp at hne
  | cons x xs ih =>
    obtain ⟨hx_not_mem, hxs_nodup⟩ := List.nodup_cons.mp hnodup
    by_cases hax : a = x
    · subst hax; simp
    · have ha_xs : a ∈ xs.filter p := by
        rw [List.filter_cons] at ha
        split_ifs at ha <;> [exact (List.mem_cons.mp ha).resolve_left hax; exact ha]
      have hxs_ne : xs.filter p ≠ [] := List.ne_nil_of_mem ha_xs
      have hlast_eq : (List.filter p (x :: xs)).getLast hne = (xs.filter p).getLast hxs_ne := by
        simp only [List.filter_cons]; split_ifs <;> [exact List.getLast_cons hxs_ne; rfl]
      have hlast_ne_x : (xs.filter p).getLast hxs_ne ≠ x := fun heq ↦
        hx_not_mem (heq ▸ List.mem_of_mem_filter (List.getLast_mem hxs_ne))
      rw [hlast_eq, List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_ne _ (Ne.symm hlast_ne_x)]
      exact Nat.succ_le_succ (ih hxs_nodup hxs_ne ha_xs)
private def outSchedule [DecidableEq V] {D : Digraph V} (es : List (DigraphArc D)) (v : V) :
    List (DigraphArc D) := es.filter (fun e ↦ decide (e.tail = v))
private theorem isRotorSystem_outSchedule [Fintype V] [DecidableEq V] {D : Digraph V}
    (hd : ∀ v : V, 0 < D.outDegree v) (e₀ : DigraphArc D) (es : AnchoredTrail D e₀) :
    IsRotorSystem D e₀ (outSchedule es.1) := by
  have hmem : ∀ v : V, ∀ e : DigraphArc D, e ∈ outSchedule es.1 v ↔ e.tail = v :=
    fun v e ↦ by simp [outSchedule, es.2.2.2.1 e]
  have hhead : (outSchedule es.1 e₀.tail).head? = some e₀ := by
    rcases heq : es.1 with _ | ⟨f, _⟩ <;> [exact absurd (heq ▸ es.2.2.2.2) (by simp); skip]
    obtain rfl : f = e₀ := by simpa [heq] using es.2.2.2.2
    simp [outSchedule]
  have hne : ∀ v : V, outSchedule es.1 v ≠ [] := fun v ↦
    let ⟨w, hvw⟩ := Digraph.outDegree_pos_iff.mp (hd v)
    List.ne_nil_of_mem ((hmem v ⟨v, w, hvw⟩).mpr rfl)
  refine ⟨fun _ ↦ es.2.2.1.filter _, hmem, hhead, hne, ?_⟩
  let φ : {v : V // v ≠ e₀.tail} → DigraphArc D :=
    fun v ↦ (outSchedule es.1 v.1).getLast (hne v.1)
  have hφ_src : ∀ v, (toDirectedMultigraph D).src (φ v) = v.1 := fun v ↦ by
    rw [toDirectedMultigraph_src]; exact (hmem v.1 (φ v)).mp (List.getLast_mem (hne v.1))
  let step : V → V → Prop :=
    fun x y ↦ ∃ hx : x ≠ e₀.tail, (toDirectedMultigraph D).tgt (φ ⟨x, hx⟩) = y
  have hinc : ∀ (x : V) (hx : x ≠ e₀.tail) (hy : (φ ⟨x, hx⟩).head ≠ e₀.tail),
      es.1.idxOf (φ ⟨x, hx⟩) < es.1.idxOf (φ ⟨(φ ⟨x, hx⟩).head, hy⟩) := by
    intro x hx hy; set k := es.1.idxOf (φ ⟨x, hx⟩)
    have hk_lt : k < es.1.length := List.idxOf_lt_length_of_mem (es.2.2.2.1 _)
    have hk_eq : es.1[k] = φ ⟨x, hx⟩ := List.getElem_idxOf hk_lt
    have hk1_lt : k + 1 < es.1.length := by
      by_contra hge
      have hes_ne : es.1 ≠ [] := List.ne_nil_of_length_pos (Nat.zero_le k |>.trans_lt hk_lt)
      have hlast_eq : es.1[k] = es.1.getLast hes_ne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      exact hy (by rw [← hk_eq, hlast_eq, isArcWalk_getLast_head es.2.1 hes_ne])
    have hf_tail : es.1[k + 1].tail = (φ ⟨x, hx⟩).head := by
      simpa [hk_eq] using (isArcWalk_consec es.2.1 hk1_lt).symm
    have hle : es.1.idxOf es.1[k + 1] ≤ es.1.idxOf (φ ⟨(φ ⟨x, hx⟩).head, hy⟩) :=
      idxOf_le_idxOf_getLast_filter es.2.2.1
        (fun e ↦ decide (e.tail = (φ ⟨x, hx⟩).head)) (hne _) ((hmem _ _).mpr hf_tail)
    have hf_idx : es.1.idxOf es.1[k + 1] = k + 1 := es.2.2.1.idxOf_getElem (k + 1) hk1_lt
    omega
  have hreach_bound : ∀ n : ℕ, ∀ x : V,
      (∀ hx : x ≠ e₀.tail, es.1.length - es.1.idxOf (φ ⟨x, hx⟩) ≤ n) →
      Relation.ReflTransGen step x e₀.tail := fun n ↦ by
    induction n with
    | zero =>
      intro x hle; by_cases hx : x = e₀.tail <;> [exact hx ▸ .refl; skip]
      have := List.idxOf_lt_length_of_mem (es.2.2.2.1 (φ ⟨x, hx⟩)); have := hle hx; omega
    | succ n ih =>
      intro x hle; by_cases hx : x = e₀.tail <;> [exact hx ▸ .refl; skip]
      have hstep_xy : step x (φ ⟨x, hx⟩).head := ⟨hx, toDirectedMultigraph_tgt D _⟩
      by_cases hy : (φ ⟨x, hx⟩).head = e₀.tail <;> [exact hy ▸ .single hstep_xy; skip]
      have := hinc x hx hy; have := hle hx
      have := List.idxOf_lt_length_of_mem (es.2.2.2.1 (φ ⟨(φ ⟨x, hx⟩).head, hy⟩))
      exact .head hstep_xy (ih _ fun _ ↦ by
        change es.1.length - es.1.idxOf (φ ⟨_, hy⟩) ≤ n; omega)
  exact ⟨hφ_src, fun v ↦ hreach_bound es.1.length v.1 fun _ ↦ Nat.sub_le _ _⟩
private def rotorRun [DecidableEq V] {D : Digraph V} :
    ℕ → V → (V → List (DigraphArc D)) → V × List (DigraphArc D) × (V → List (DigraphArc D))
  | 0, x, rem => (x, [], rem)
  | n + 1, x, rem => match rem x with
    | [] => (x, [], rem)
    | e :: tl => let r := rotorRun n e.head (Function.update rem x tl); (r.1, e :: r.2.1, r.2.2)
private theorem rotorRun_invariants [DecidableEq V] {D : Digraph V} (n : ℕ) (x : V)
    (rem : V → List (DigraphArc D)) (hsrc : ∀ z : V, ∀ e ∈ rem z, e.tail = z)
    (hnodup : ∀ z : V, (rem z).Nodup) :
    IsArcWalk D x (rotorRun n x rem).1 (rotorRun n x rem).2.1 ∧
      (∀ z : V, rem z = outSchedule (rotorRun n x rem).2.1 z ++ (rotorRun n x rem).2.2 z) ∧
      (rotorRun n x rem).2.1.Nodup := by
  induction n generalizing x rem with
  | zero => exact ⟨rfl, fun _ ↦ rfl, List.nodup_nil⟩
  | succ n ih =>
    simp only [rotorRun]; rcases hrem : rem x with _ | ⟨e, tl⟩
    · exact ⟨rfl, fun _ ↦ rfl, List.nodup_nil⟩
    · have he : e.tail = x := hsrc x e (by simp [hrem])
      obtain ⟨he_not_tl, htl_nodup⟩ := List.nodup_cons.mp (hrem ▸ hnodup x)
      have hsrc' : ∀ z : V, ∀ f ∈ Function.update rem x tl z, f.tail = z := fun z f hf ↦ by
        rw [Function.update_apply] at hf; split_ifs at hf with hzx
        · exact hzx ▸ hsrc x f (by simp [hrem, hf])
        · exact hsrc z f hf
      have hnodup' : ∀ z : V, (Function.update rem x tl z).Nodup := fun z ↦ by
        rw [Function.update_apply]; split_ifs <;> [exact htl_nodup; exact hnodup z]
      obtain ⟨hw, hdec, hnd⟩ := ih e.head (Function.update rem x tl) hsrc' hnodup'
      refine ⟨⟨he, hw⟩, fun z ↦ ?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
      · by_cases hzx : z = x
        · subst hzx; have hdec_x := hdec z; rw [Function.update_self] at hdec_x
          exact hrem.trans ((congrArg (e :: ·) hdec_x).trans (by simp [outSchedule, he]))
        · have hdec_z := hdec z; rw [Function.update_of_ne hzx] at hdec_z
          exact hdec_z.trans (by simp [outSchedule, show e.tail ≠ z from he ▸ Ne.symm hzx])
      · intro he_mem; have hdec_x := hdec x; rw [Function.update_self] at hdec_x
        have he_out : e ∈ outSchedule (rotorRun n e.head (Function.update rem x tl)).2.1 x := by
          simp [outSchedule, he_mem, he]
        exact he_not_tl (hdec_x ▸ List.mem_append_left _ he_out)
private theorem rotorRun_exhaust_at_end [Fintype V] [DecidableEq V] {D : Digraph V} (n : ℕ)
    (x : V) (rem : V → List (DigraphArc D)) (hsum : (∑ z : V, (rem z).length) ≤ n) :
    (rotorRun n x rem).2.2 (rotorRun n x rem).1 = [] := by
  induction n generalizing x rem with
  | zero =>
    exact List.eq_nil_of_length_eq_zero
      (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hsum) x (Finset.mem_univ x))
  | succ n ih =>
    simp only [rotorRun]; rcases hrem : rem x with _ | ⟨e, tl⟩
    · exact hrem
    · refine ih e.head (Function.update rem x tl) ?_
      have hupd : ∑ z : V, (Function.update rem x tl z).length + 1 = ∑ z : V, (rem z).length := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ (fun z ↦ (rem z).length) (Finset.mem_univ x),
          Function.update_self, hrem, List.length_cons]
        have heq : ∑ z ∈ Finset.univ.erase x, (Function.update rem x tl z).length =
            ∑ z ∈ Finset.univ.erase x, (rem z).length := Finset.sum_congr rfl fun z hz ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
        rw [heq]; omega
      omega
private theorem rotorRun_of_isArcWalk [DecidableEq V] {D : Digraph V} {y : V}
    (es : List (DigraphArc D)) {n : ℕ} {x : V} {rem : V → List (DigraphArc D)}
    (hw : IsArcWalk D x y es) (hrem : ∀ z : V, rem z = outSchedule es z) (hlen : es.length ≤ n) :
    (rotorRun n x rem).2.1 = es := by
  induction es generalizing n x rem with
  | nil => rcases n with _ | _ <;> [rfl; simp [rotorRun, hrem x, outSchedule]]
  | cons e rest ih =>
    rcases n with _ | m <;> [simp at hlen; skip]
    obtain ⟨rfl, hrest⟩ := hw
    have hrem_x : rem e.tail = e :: outSchedule rest e.tail := by
      simpa [outSchedule] using hrem e.tail
    simp only [rotorRun, hrem_x]; congr 1
    refine ih hrest (fun z ↦ ?_) (Nat.le_of_succ_le_succ hlen)
    by_cases hze : z = e.tail <;> [subst hze; rw [Function.update_of_ne hze, hrem z]]
    · simp
    · simp [outSchedule, Ne.symm hze]
private theorem getLast_of_eq_append {α : Type*} {l l₁ l₂ : List α} (h : l = l₁ ++ l₂)
    (hne : l ≠ []) (hne₂ : l₂ ≠ []) : l.getLast hne = l₂.getLast hne₂ := by
  subst h; exact List.getLast_append_of_ne_nil hne hne₂
private theorem rotorRun_complete [Fintype V] [DecidableEq V] {D : Digraph V}
    (hbal : D.IsBalanced) (e₀ : DigraphArc D) (L : RotorSystem D e₀) :
    let es := (rotorRun D.arcCount e₀.tail L.1).2.1
    IsArcWalk D e₀.tail e₀.tail es ∧ es.Nodup ∧ (∀ z : V, outSchedule es z = L.1 z) ∧
      es.head? = some e₀ := by
  obtain ⟨hnodup, hmem, hhead, hne, hacyc⟩ := L.2
  have hsrc : ∀ z : V, ∀ e ∈ L.1 z, e.tail = z := fun z e he ↦ (hmem z e).mp he
  set res := rotorRun D.arcCount e₀.tail L.1 with hres_def
  have hlen_L : ∀ z : V, (L.1 z).length = D.outDegree z := fun z ↦ by
    rw [← List.toFinset_card_of_nodup (hnodup z),
      show (L.1 z).toFinset = (toDirectedMultigraph D).outEdges z by ext e; simp [hmem z e],
      ← DirectedMultigraph.outdeg_def, outdeg_toDirectedMultigraph]
  have hsum_L : ∑ z : V, (L.1 z).length = D.arcCount := by
    simp_rw [hlen_L, ← outdeg_toDirectedMultigraph]
    rw [DirectedMultigraph.sum_outdeg_eq_card, card_digraphArc_eq_arcCount]
  obtain ⟨hwalk, hdec, hes_nodup⟩ := rotorRun_invariants D.arcCount e₀.tail L.1 hsrc hnodup
  rw [← hres_def] at hwalk hdec hes_nodup
  have hrem_end : res.2.2 res.1 = [] := rotorRun_exhaust_at_end D.arcCount e₀.tail L.1 hsum_L.le
  have hin_sub : ∀ z : V, (res.2.1.filter (fun e ↦ decide (e.head = z))).toFinset ⊆
      (toDirectedMultigraph D).inEdges z := fun z e he ↦ by
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he; simp [he.2]
  have hend_eq : res.1 = e₀.tail := by
    by_contra hne_u; have hbal_y := isArcWalk_degree_balance hwalk res.1
    have hout_y : (outSchedule res.2.1 res.1).length = D.outDegree res.1 := by
      have hy := hdec res.1; rw [hrem_end, List.append_nil] at hy; rw [← hy, hlen_L]
    have hin_le : (res.2.1.filter (fun e ↦ decide (e.head = res.1))).length ≤
        D.outDegree res.1 := by
      rw [← hbal.inDegree_eq_outDegree, ← indeg_toDirectedMultigraph,
        DirectedMultigraph.indeg_def, ← List.toFinset_card_of_nodup (hes_nodup.filter _)]
      exact Finset.card_le_card (hin_sub res.1)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne_u,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hbal_y
    dsimp only [outSchedule] at hout_y; omega
  have hwalk_u : IsArcWalk D e₀.tail e₀.tail res.2.1 := by rwa [hend_eq] at hwalk
  have hrem_u : res.2.2 e₀.tail = [] := by rwa [hend_eq] at hrem_end
  have hin_eq_out : ∀ z : V, (res.2.1.filter (fun e ↦ decide (e.head = z))).length =
      (outSchedule res.2.1 z).length := fun z ↦ by
    have hb := isArcWalk_degree_balance hwalk_u z; simp only [outSchedule] at hb ⊢; omega
  let φ : {v : V // v ≠ e₀.tail} → DigraphArc D := fun v ↦ (L.1 v.1).getLast (hne v.1)
  let step : V → V → Prop :=
    fun x z ↦ ∃ hx : x ≠ e₀.tail, (toDirectedMultigraph D).tgt (φ ⟨x, hx⟩) = z
  have hback : ∀ {x z : V}, step x z → res.2.2 z = [] → res.2.2 x = [] := by
    rintro x z ⟨hx, hφ_tgt⟩ hz_emp
    have hout_z : (outSchedule res.2.1 z).length = D.inDegree z := by
      have hz := hdec z; rw [hz_emp, List.append_nil] at hz
      rw [← hz, hlen_L, hbal.inDegree_eq_outDegree]
    have hin_card : (res.2.1.filter (fun e ↦ decide (e.head = z))).toFinset.card =
        ((toDirectedMultigraph D).inEdges z).card := by
      rw [List.toFinset_card_of_nodup (hes_nodup.filter _), hin_eq_out z, hout_z,
        ← indeg_toDirectedMultigraph, DirectedMultigraph.indeg_def]
    have hin_all := Finset.eq_of_subset_of_card_le (hin_sub z) hin_card.ge
    have hφ_in : φ ⟨x, hx⟩ ∈ (toDirectedMultigraph D).inEdges z :=
      (DirectedMultigraph.mem_inEdges _ _ _).mpr hφ_tgt
    have hφ_es : φ ⟨x, hx⟩ ∈ res.2.1 := by
      rw [← hin_all, List.mem_toFinset, List.mem_filter] at hφ_in; exact hφ_in.1
    have hφ_tail : (φ ⟨x, hx⟩).tail = x := (hmem x _).mp (List.getLast_mem (hne x))
    have hφ_out : φ ⟨x, hx⟩ ∈ outSchedule res.2.1 x := by simp [outSchedule, hφ_es, hφ_tail]
    by_contra hrem_x_ne
    have hlast_rem : φ ⟨x, hx⟩ = (res.2.2 x).getLast hrem_x_ne :=
      getLast_of_eq_append (hdec x) (hne x) hrem_x_ne
    exact (List.nodup_append.mp (hdec x ▸ hnodup x)).2.2 _ hφ_out _
      (hlast_rem ▸ List.getLast_mem hrem_x_ne) rfl
  have hrem_all : ∀ v : V, res.2.2 v = [] := fun v ↦ by
    by_cases hv : v = e₀.tail <;> [exact hv ▸ hrem_u; skip]
    have hreach : Relation.ReflTransGen step v e₀.tail := hacyc.2 ⟨v, hv⟩
    clear hv; induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact hrem_u
    | @head _ _ hab _ ih => exact hback hab ih
  have hes_head : res.2.1.head? = some e₀ := by
    have harc_pos : 0 < D.arcCount :=
      card_digraphArc_eq_arcCount D ▸ Fintype.card_pos_iff.mpr ⟨e₀⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero harc_pos.ne'
    rcases hLu : L.1 e₀.tail with _ | ⟨f, _⟩ <;> [simp [hLu] at hhead; skip]
    obtain rfl : f = e₀ := by simpa [hLu] using hhead
    rw [hres_def, hm]; simp [rotorRun, hLu]
  exact ⟨hwalk_u, hes_nodup,
    fun z ↦ ((hdec z).trans (by rw [hrem_all z, List.append_nil])).symm, hes_head⟩
private noncomputable def anchoredTrailEquivRotorSystem [Fintype V] [DecidableEq V]
    {D : Digraph V} (hbal : D.IsBalanced) (hd : ∀ v : V, 0 < D.outDegree v)
    (e₀ : DigraphArc D) : AnchoredTrail D e₀ ≃ RotorSystem D e₀ where
  toFun es := ⟨outSchedule es.1, isRotorSystem_outSchedule hd e₀ es⟩
  invFun L := let hc := rotorRun_complete hbal e₀ L
    ⟨(rotorRun D.arcCount e₀.tail L.1).2.1, hc.1, hc.2.1,
      fun e ↦ List.mem_of_mem_filter (hc.2.2.1 e.tail ▸ (L.2.2.1 e.tail e).mpr rfl), hc.2.2.2⟩
  left_inv es := Subtype.ext <| by
    have hcard : es.1.length = D.arcCount := by
      rw [← List.toFinset_card_of_nodup es.2.2.1, show es.1.toFinset = Finset.univ by
        ext e; simp [es.2.2.2.1 e], Finset.card_univ, card_digraphArc_eq_arcCount]
    exact rotorRun_of_isArcWalk es.1 es.2.1 (fun _ ↦ rfl) hcard.le
  right_inv L := Subtype.ext (funext (rotorRun_complete hbal e₀ L).2.2.1)
private noncomputable def nonTreeOutArcs [Fintype V] [DecidableEq V] (D : Digraph V)
    (e₀ : DigraphArc D) (φ : {v : V // v ≠ e₀.tail} → DigraphArc D) (v : V) :
    Finset (DigraphArc D) :=
  if hv : v = e₀.tail then ((toDirectedMultigraph D).outEdges e₀.tail).erase e₀
  else ((toDirectedMultigraph D).outEdges v).erase (φ ⟨v, hv⟩)
private theorem mem_nonTreeOutArcs [Fintype V] [DecidableEq V] {D : Digraph V} {e₀ : DigraphArc D}
    {φ : {v : V // v ≠ e₀.tail} → DigraphArc D} {v : V} {e : DigraphArc D} :
    e ∈ nonTreeOutArcs D e₀ φ v ↔
      e.tail = v ∧ (if hv : v = e₀.tail then e ≠ e₀ else e ≠ φ ⟨v, hv⟩) := by
  unfold nonTreeOutArcs; split_ifs with hv <;> [subst hv; skip] <;> simp [and_comm]
private theorem card_nonTreeOutArcs [Fintype V] [DecidableEq V] {D : Digraph V}
    (e₀ : DigraphArc D) {φ : {v : V // v ≠ e₀.tail} → DigraphArc D}
    (hsrc : ∀ v, (toDirectedMultigraph D).src (φ v) = v.1) (v : V) :
    (nonTreeOutArcs D e₀ φ v).card = D.outDegree v - 1 := by
  unfold nonTreeOutArcs; split_ifs with hv
  · subst hv; rw [Finset.card_erase_of_mem (by simp), ← DirectedMultigraph.outdeg_def,
      outdeg_toDirectedMultigraph]
  · rw [Finset.card_erase_of_mem ((DirectedMultigraph.mem_outEdges _ v _).mpr (hsrc ⟨v, hv⟩)),
      ← DirectedMultigraph.outdeg_def, outdeg_toDirectedMultigraph]
private noncomputable def nodupListEquivPerm {α : Type*} [DecidableEq α] (S : Finset α) {k : ℕ}
    (hk : S.card = k) :
    { l : List α // l.Nodup ∧ ∀ x : α, x ∈ l ↔ x ∈ S } ≃ Equiv.Perm (Fin k) := by
  let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hk)).symm
  have hlen : ∀ l : { l : List α // l.Nodup ∧ ∀ x : α, x ∈ l ↔ x ∈ S }, l.1.length = k :=
    fun l ↦ (List.toFinset_card_of_nodup l.2.1).symm.trans
      ((congrArg Finset.card (by ext x; simp [l.2.2])).trans hk)
  let fwd : { l : List α // l.Nodup ∧ ∀ x : α, x ∈ l ↔ x ∈ S } → Equiv.Perm (Fin k) := fun l ↦
    let g : Fin k → S := fun i ↦
      ⟨l.1[i.1]'(by rw [hlen l]; exact i.2), (l.2.2 _).mp (List.getElem_mem _)⟩
    have hg : Function.Injective g := fun _ _ h ↦
      Fin.ext (l.2.1.getElem_inj_iff.mp (congrArg Subtype.val h))
    (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg, by rw [Fintype.card_fin, Fintype.card_coe, hk]⟩)).trans eS.symm
  let bwd : Equiv.Perm (Fin k) → { l : List α // l.Nodup ∧ ∀ x : α, x ∈ l ↔ x ∈ S } := fun σ ↦
    let f := σ.trans eS
    ⟨List.ofFn fun i : Fin k ↦ (f i).1,
      List.nodup_ofFn.mpr (Subtype.val_injective.comp f.injective),
      fun x ↦ List.mem_ofFn.trans
        ⟨fun ⟨i, hi⟩ ↦ hi ▸ (f i).2, fun hx ↦ ⟨f.symm ⟨x, hx⟩, by simp⟩⟩⟩
  exact ⟨fwd, bwd, fun l ↦ Subtype.ext (List.ext_getElem (by simp [bwd, hlen l])
      fun i _ _ ↦ by simp [bwd, fwd]),
    fun σ ↦ Equiv.ext fun i ↦ eS.injective (by simp [fwd, bwd])⟩
private noncomputable def rotorSystemEquivAcyclicProdPerm [Fintype V] [DecidableEq V]
    (D : Digraph V) (e₀ : DigraphArc D) :
    RotorSystem D e₀ ≃ { φ : {v : V // v ≠ e₀.tail} → DigraphArc D //
        (toDirectedMultigraph D).IsAcyclicChoice e₀.tail φ } ×
      ((v : V) → Equiv.Perm (Fin (D.outDegree v - 1))) := by
  let Acyc := { φ : {v : V // v ≠ e₀.tail} → DigraphArc D //
    (toDirectedMultigraph D).IsAcyclicChoice e₀.tail φ }
  let Target := Σ φ : Acyc, ∀ v : V, { l : List (DigraphArc D) //
    l.Nodup ∧ ∀ e : DigraphArc D, e ∈ l ↔ e ∈ nonTreeOutArcs D e₀ φ.1 v }
  let fwd : RotorSystem D e₀ → Target := fun L ↦
    let hne := L.2.2.2.2.choose
    ⟨⟨fun v ↦ (L.1 v.1).getLast (hne v.1), L.2.2.2.2.choose_spec⟩,
      fun v ↦ if hv : v = e₀.tail then
      ⟨(L.1 e₀.tail).tail, (L.2.1 e₀.tail).tail, fun e ↦ by
        subst hv; rw [mem_nonTreeOutArcs]; simp only [↓reduceDIte]
        rcases hLu : L.1 e₀.tail with _ | ⟨f, _⟩ <;> [exact absurd hLu (hne e₀.tail); skip]
        obtain rfl : f = e₀ := by simpa [hLu] using L.2.2.2.1
        have hnd := List.nodup_cons.mp (hLu ▸ L.2.1 f.tail)
        have hmu := L.2.2.1 f.tail e; rw [hLu, List.mem_cons] at hmu; grind⟩
    else ⟨(L.1 v).dropLast, (L.2.1 v).sublist (List.dropLast_sublist _), fun e ↦ by
      have hsplit := (List.dropLast_append_getLast (hne v)).symm
      have hnd := List.nodup_append.mp (hsplit ▸ L.2.1 v)
      have hmv := L.2.2.1 v e; rw [hsplit, List.mem_append, List.mem_singleton] at hmv
      simp only [mem_nonTreeOutArcs, hv, ↓reduceDIte]; grind⟩⟩
  let bwd : Target → RotorSystem D e₀ := fun ⟨φ, ls⟩ ↦
    let L : V → List (DigraphArc D) := fun v ↦
      if hv : v = e₀.tail then e₀ :: (ls v).1 else (ls v).1 ++ [φ.1 ⟨v, hv⟩]
    have hnodup : ∀ v : V, (L v).Nodup := fun v ↦ by
      dsimp only [L]; split_ifs with hv
      · subst hv; refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, (ls e₀.tail).2.1⟩
        have := (mem_nonTreeOutArcs.mp (((ls e₀.tail).2.2 e₀).mp hm)).2; simp at this
      · refine List.nodup_append.mpr ⟨(ls v).2.1, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
        rw [List.mem_singleton] at hb; subst hb hab
        have := (mem_nonTreeOutArcs.mp (((ls v).2.2 _).mp ha)).2; simp [hv] at this
    have hmem : ∀ v : V, ∀ e : DigraphArc D, e ∈ L v ↔ e.tail = v := fun v e ↦ by
      dsimp only [L]; split_ifs with hv
      · subst hv
        simp only [List.mem_cons, (ls e₀.tail).2.2, mem_nonTreeOutArcs, ↓reduceDIte]; grind
      · simp only [List.mem_append, List.mem_singleton, (ls v).2.2, mem_nonTreeOutArcs, hv,
          ↓reduceDIte]
        have : (φ.1 ⟨v, hv⟩).tail = v := by simpa using φ.2.1 ⟨v, hv⟩
        grind
    have hne : ∀ v : V, L v ≠ [] := fun v ↦ by dsimp only [L]; split_ifs <;> simp
    have hlast_eq : (fun v : {v : V // v ≠ e₀.tail} ↦ (L v.1).getLast (hne v.1)) = φ.1 := by
      funext ⟨v, hv⟩; simp [show L v = (ls v).1 ++ [φ.1 ⟨v, hv⟩] by simp [L, hv]]
    ⟨L, hnodup, hmem, by simp [L], hne, hlast_eq ▸ φ.2⟩
  let step1 : RotorSystem D e₀ ≃ Target := ⟨fwd, bwd, fun L ↦ Subtype.ext <| funext fun v ↦ by
      by_cases hv : v = e₀.tail
      · subst hv; simp only [fwd, bwd, ↓reduceDIte]
        rcases hLu : L.1 e₀.tail with _ | ⟨f, _⟩ <;> [have := L.2.2.2.1; skip]
        · simp [hLu] at this
        · obtain rfl : f = e₀ := by simpa [hLu] using L.2.2.2.1
          rfl
      · simp [fwd, bwd, hv, List.dropLast_append_getLast],
    fun ⟨φ, ls⟩ ↦ by
      rcases hfb : fwd (bwd ⟨φ, ls⟩) with ⟨φ', ls'⟩
      have hφ' : φ' = φ := (congrArg Sigma.fst hfb.symm).trans
        (Subtype.ext (funext fun ⟨v, hv⟩ ↦ by simp [fwd, bwd, hv]))
      have hls_val : ∀ v : V, (ls' v).1 = ((fwd (bwd ⟨φ, ls⟩)).2 v).1 :=
        fun v ↦ congrArg (fun p : Target ↦ (p.2 v).1) hfb.symm
      subst hφ'; congr 1; funext v; apply Subtype.ext; rw [hls_val v]
      by_cases hv : v = e₀.tail <;> [subst hv; skip] <;> [simp [fwd, bwd]; simp [fwd, bwd, hv]]⟩
  exact step1.trans ((Equiv.sigmaCongrRight fun (φ : Acyc) ↦ Equiv.piCongrRight fun v ↦
    nodupListEquivPerm (nonTreeOutArcs D e₀ φ.1 v) (card_nonTreeOutArcs e₀ φ.2.1 v)).trans
      (Equiv.sigmaEquivProd _ _))

/-- For any finite balanced digraph `D` in which every vertex has positive outdegree, the number
of Eulerian circuits equals `spanningTreeCount D u * ∏ v, (D.outDegree v - 1)!` for every root
vertex `u` (both sides vanish when `D` is not strongly connected). -/
theorem eulerianCircuitCount_eq_spanningTreeCount_mul_prod_factorial [Fintype V]
    (D : Digraph V) (hbal : D.IsBalanced) (hd : ∀ v : V, 0 < D.outDegree v) (u : V) :
    eulerianCircuitCount D =
      spanningTreeCount D u * ∏ v : V, (D.outDegree v - 1).factorial := by
  classical
  by_cases hconn : D.IsStronglyConnected
  · obtain ⟨w, huw⟩ := Digraph.outDegree_pos_iff.mp (hd u)
    let e₀ : DigraphArc D := ⟨u, w, huw⟩
    let E₄ := (toDirectedMultigraph D).inArborescenceEquivAcyclicChoice e₀.tail
    let E := ((eulerianCircuitEquivAnchoredTrail hconn e₀).trans
      (anchoredTrailEquivRotorSystem hbal hd e₀)).trans
      ((rotorSystemEquivAcyclicProdPerm D e₀).trans (Equiv.prodCongr E₄.symm (Equiv.refl _)))
    rw [eulerianCircuitCount_def, Fintype.card_congr E, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_subtype, spanningTreeCount_def, show e₀.tail = u from rfl]
    congr 1; exact Finset.prod_congr rfl fun v _ ↦ by rw [Fintype.card_perm, Fintype.card_fin]
  · have hempty : IsEmpty (EulerianCircuit D) := ⟨fun c ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      exact hconn (Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun a b ↦
        (hbal.reflTransGen_comm.mp (x.2.2 a)).trans (x.2.2 b))⟩
    have htree_zero : spanningTreeCount D u = 0 := by
      rw [spanningTreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T _ hT; apply hconn; rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
      have hreach_T : ∀ v : V, Relation.ReflTransGen D.Adj v u := fun v ↦ by
        have hr := ((DirectedMultigraph.isInArborescence_def _ u T).mp hT).2.2 v
        rw [DirectedMultigraph.reachesIn_def] at hr
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact .refl
        | @head _ _ hxy _ ih =>
          obtain ⟨e, _, hs, ht⟩ := hxy
          rw [toDirectedMultigraph_src] at hs; rw [toDirectedMultigraph_tgt] at ht
          subst hs ht; exact .head e.adj ih
      exact fun a b ↦ (hreach_T a).trans (hbal.reflTransGen_comm.mp (hreach_T b))
    rw [eulerianCircuitCount_def, @Fintype.card_eq_zero _ _ hempty, htree_zero, zero_mul]

/-- The BEST theorem: for any finite Eulerian digraph `D` and any vertex `u`, the number of
Eulerian circuits of `D` equals `spanningTreeCount D u * ∏ v, (D.outDegree v - 1)!`. -/
theorem lemma2_2_best_theorem [Fintype V] (D : Digraph V) (hE : IsEulerianDigraph D) (u : V) :
    eulerianCircuitCount D =
      spanningTreeCount D u * ∏ v : V, (D.outDegree v - 1).factorial :=
  eulerianCircuitCount_eq_spanningTreeCount_mul_prod_factorial D hE.isBalanced hE.outDegree_pos u

/-- On a finite vertex type with at least two vertices, strong connectivity and degree balance
give the BEST formula `eulerianCircuitCount D = spanningTreeCount D u * ∏ v, (D.outDegree v - 1)!`
for every root vertex `u`. -/
theorem lemma2_2_best_theorem_of_nontrivial [Fintype V] [Nontrivial V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hbal : D.IsBalanced) (u : V) :
    eulerianCircuitCount D =
      spanningTreeCount D u * ∏ v : V, (D.outDegree v - 1).factorial :=
  lemma2_2_best_theorem D (isEulerianDigraph_of_nontrivial hconn hbal) u

/-- Every nonempty finite Eulerian digraph admits at least one Eulerian circuit
(`0 < eulerianCircuitCount D`). -/
theorem eulerianCircuitCount_pos_of_isEulerianDigraph [Fintype V] [Nonempty V] {D : Digraph V}
    (hE : IsEulerianDigraph D) : 0 < eulerianCircuitCount D :=
  let ⟨u⟩ := ‹Nonempty V›
  lemma2_2_best_theorem D hE u ▸ Nat.mul_pos
    (spanningTreeCount_pos_of_isStronglyConnected hE.isStronglyConnected u)
    (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
end BestBijection
end Papers.arxiv_2307_01962
