module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Bérczi-Kovács, András Frank, "A
   network flow approach to a common generalization of Clar and Fries numbers",
   arXiv:2307.03285, https://arxiv.org/abs/2307.03285, DOI:
   https://doi.org/10.1016/j.disc.2024.114145. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2307_03285.AuxiliaryNetwork

/-!
# Non-Resonant Three-Element Set and Single-Circuit Characterization Counterexample

This module formalizes under standard Lean axioms the seven-vertex, eight-arc counterexample
digraph and its circuit-theoretic consequences from E. Bérczi-Kovács and A. Frank, *A network flow
approach to a common generalization of Clar and Fries numbers* (`arXiv:2307.03285`):

1. **Counterexample digraph**: the loopless weakly connected digraph `(Fig2Node, Fig2Hom)` formed by
   two 4-cycles `{x, a1, a2, a3}` and `{x, b1, b2, b3}` sharing `x` (`7` vertices, `8` arcs).
2. **Resonant four-set and non-resonant three-set**: resonance of `{a2, a3, b1, b2}`, construction
   of the `{0, 1}`-valued cost-`2` circular cover `(fig2OutCover, fig2InCover)` of
   `U = {a1, b1, x}`, weak-duality proof of `¬ IsResonant Fig2Hom fig2TargetSet`, and proof that a
   subset `Y ⊆ U` is resonant iff `#Y ≤ 2` (maximum cardinality `2`).
3. **Two-circuit classification and impossibility**: induced-subdigraph heredity (`induceHom`),
   2-regularity of circuit arc sets, exact two-circuit classification of `Fig2Hom`, circuitwise
   resonance of `U`, and impossibility (`no_circuit_only_resonant_characterization`) of single
   circuit-only characterizations of resonant sets.

## Main declarations

* `Papers.arxiv_2307_03285.induceHom`, `Papers.arxiv_2307_03285.IsSoSiPair.induceHom`,
  `Papers.arxiv_2307_03285.IsResonant.induceHom`, `Papers.arxiv_2307_03285.IsResonant.mono`,
  `Papers.arxiv_2307_03285.isResonant_induceHom_of_isResonant_inter`,
  `Papers.arxiv_2307_03285.card_incident_underlyingArcs_of_isCircuitWalk`.
* `Papers.arxiv_2307_03285.Fig2Node`, `Papers.arxiv_2307_03285.Fig2Hom`,
  `Papers.arxiv_2307_03285.isLoopless_fig2Hom`,
  `Papers.arxiv_2307_03285.isWeaklyConnected_fig2Hom`,
  `Papers.arxiv_2307_03285.two_le_card_fig2Node`, `Papers.arxiv_2307_03285.card_arc_fig2Hom`.
* `Papers.arxiv_2307_03285.fig2ResonantFour`, `Papers.arxiv_2307_03285.fig2TargetSet`,
  `Papers.arxiv_2307_03285.isResonant_fig2ResonantFour`,
  `Papers.arxiv_2307_03285.fig2OutCover`, `Papers.arxiv_2307_03285.fig2InCover`,
  `Papers.arxiv_2307_03285.isCircularCover_fig2Covers`,
  `Papers.arxiv_2307_03285.fig2OutCover_add_fig2InCover_eq_zero_or_one`,
  `Papers.arxiv_2307_03285.assignmentCost_fig2OutCover`,
  `Papers.arxiv_2307_03285.assignmentCost_fig2InCover`,
  `Papers.arxiv_2307_03285.circularCoverCost_fig2Covers`,
  `Papers.arxiv_2307_03285.not_isResonant_fig2TargetSet`,
  `Papers.arxiv_2307_03285.isResonant_subset_fig2TargetSet_iff`,
  `Papers.arxiv_2307_03285.isGreatest_card_resonant_subset_fig2TargetSet`.
* `Papers.arxiv_2307_03285.fig2LeftCircuitVerts`,
  `Papers.arxiv_2307_03285.fig2RightCircuitVerts`,
  `Papers.arxiv_2307_03285.fig2LeftCircuitArcs`, `Papers.arxiv_2307_03285.fig2RightCircuitArcs`,
  `Papers.arxiv_2307_03285.fig2LeftCircuitWalk`, `Papers.arxiv_2307_03285.fig2RightCircuitWalk`,
  `Papers.arxiv_2307_03285.isCircuitWalk_fig2LeftCircuitWalk`,
  `Papers.arxiv_2307_03285.isCircuitWalk_fig2RightCircuitWalk`,
  `Papers.arxiv_2307_03285.circuitWalk_fig2Hom_eq_left_or_right`,
  `Papers.arxiv_2307_03285.isResonant_fig2TargetSet_inter_of_isCircuitWalk`,
  `Papers.arxiv_2307_03285.isResonant_induceHom_fig2TargetSet_of_isCircuitWalk`,
  `Papers.arxiv_2307_03285.no_circuit_only_resonant_characterization_on_fig2Hom`,
  `Papers.arxiv_2307_03285.no_circuit_only_resonant_characterization`.

## Source correspondence

* Figure `\label{fig:example}` and accompanying analysis after `\label{cor:U}` (Section 5.4,
  lines 1777–1824): construction of the 7-node, 8-arc digraph, resonance of $\{a_2, a_3, b_1,
  b_2\}$, circular cover $(z_{\mathrm{o}}, z_{\mathrm{i}})$ of $U = \{a_1, b_1, x\}$ with
  $c z_{\mathrm{o}} = 1$, $c z_{\mathrm{i}} = 1$, and $c(z_{\mathrm{o}} + z_{\mathrm{i}}) = 2$, and
  non-resonance of $U$.
* `\label{kornemeleg}` (Section 5.4, lines 1826–1839): exact two-circuit structure of the digraph,
  resonance of $U$ when restricted to either circuit, and impossibility of characterizing resonant
  sets via single circuit inequalities alone.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_03285

open Finset

/-! ### Induced subdigraphs and 2-regularity of circuit arc sets -/

section InducedSubdigraph
/-- Induced subdigraph arrow family on the vertex subtype `{w : V // w ∈ S}` of $S \subseteq V$. -/
def induceHom {V : Type*} (Q : V → V → Type*) (S : Finset V) (u v : {w : V // w ∈ S}) : Type _ :=
  Q u.1 v.1
theorem induceHom_def {V : Type*} (Q : V → V → Type*) (S : Finset V) (u v : {w : V // w ∈ S}) :
    induceHom Q S u v = Q u.1 v.1 := rfl
instance instFintypeInduceHom {V : Type*} (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (S : Finset V) (u v : {w : V // w ∈ S}) : Fintype (induceHom Q S u v) :=
  inferInstanceAs (Fintype (Q u.1 v.1))
instance instDecidableEqInduceHom {V : Type*} (Q : V → V → Type*) [∀ u v, DecidableEq (Q u v)]
    (S : Finset V) (u v : {w : V // w ∈ S}) : DecidableEq (induceHom Q S u v) :=
  inferInstanceAs (DecidableEq (Q u.1 v.1))

/-- Every induced subdigraph of a loopless digraph is loopless. -/
theorem IsLoopless.induceHom {V : Type*} {Q : V → V → Type*} (hloop : IsLoopless Q)
    (S : Finset V) : IsLoopless (Papers.arxiv_2307_03285.induceHom Q S) := fun w ↦ hloop w.1
/-- Restricting a small-dropping potential to an induced subdigraph yields a small-dropping
potential. -/
theorem IsSmallDropping.induceHom {V : Type*} {Q : V → V → Type*} {π : V → ℤ}
    (hπ : IsSmallDropping Q π) (S : Finset V) :
    IsSmallDropping (Papers.arxiv_2307_03285.induceHom Q S) (fun w ↦ π w.1) := fun _ _ e ↦ hπ e
/-- Restricting a stable set $Y$ to $S \subseteq V$ yields a stable set of `induceHom Q S`. -/
theorem IsStableSet.induceHom {V : Type*} [DecidableEq V] {Q : V → V → Type*} {Y : Finset V}
    (hY : IsStableSet Q Y) (S : Finset V) :
    IsStableSet (Papers.arxiv_2307_03285.induceHom Q S)
      (univ.filter fun w : {v : V // v ∈ S} ↦ w.1 ∈ Y) := by
  intro u v hu hv; rw [mem_filter] at hu hv; exact hY hu.2 hv.2

/-- Restricting a source-sink pair $(Y_{\mathrm{o}}, Y_{\mathrm{i}})$ of `Q` to $S \subseteq V$
yields a source-sink pair of `induceHom Q S`. -/
theorem IsSoSiPair.induceHom {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {Y_o Y_i : Finset V}
    (hsosi : IsSoSiPair Q Y_o Y_i) (S : Finset V) :
    IsSoSiPair (Papers.arxiv_2307_03285.induceHom Q S)
      (univ.filter fun w : {v : V // v ∈ S} ↦ w.1 ∈ Y_o)
      (univ.filter fun w : {v : V // v ∈ S} ↦ w.1 ∈ Y_i) := by
  let Q_S := Papers.arxiv_2307_03285.induceHom Q S
  have hdisj_sub : Disjoint (univ.filter fun w : {v : V // v ∈ S} ↦ w.1 ∈ Y_o)
      (univ.filter fun w : {v : V // v ∈ S} ↦ w.1 ∈ Y_i) := by
    rw [Finset.disjoint_left]; intro w hwo hwi; rw [mem_filter] at hwo hwi
    exact Finset.disjoint_left.mp hsosi.1 hwo.2 hwi.2
  obtain ⟨π, hdrop, hinc, hcor⟩ := (isSoSiPair_iff_exists_smallDropping Q hsosi.1).mp hsosi
  rw [isSoSiPair_iff_exists_smallDropping Q_S hdisj_sub]
  refine ⟨fun w ↦ π w.1, hdrop.induceHom S, fun u v e h ↦ hinc e ?_, fun u v e h ↦ hcor e ?_⟩
  · exact h.elim (fun hv ↦ .inl (mem_filter.mp hv).2) (fun hu ↦ .inr (mem_filter.mp hu).2)
  · exact h.elim (fun hu ↦ .inl (mem_filter.mp hu).2) (fun hv ↦ .inr (mem_filter.mp hv).2)

/-- Resonance is hereditary under passing to induced subdigraphs `induceHom Q S`. -/
theorem IsResonant.induceHom {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {Y : Finset V}
    (hres : IsResonant Q Y) (S : Finset V) :
    IsResonant (Papers.arxiv_2307_03285.induceHom Q S)
      (univ.filter fun w : {v : V // v ∈ S} ↦ w.1 ∈ Y) := by
  obtain ⟨Y_o, Y_i, rfl, hsosi⟩ := hres
  refine ⟨univ.filter fun w ↦ w.1 ∈ Y_o, univ.filter fun w ↦ w.1 ∈ Y_i, ?_, hsosi.induceHom S⟩
  ext w; simp [mem_union]

/-- If $U \cap S$ is resonant in the ambient digraph `Q`, then the restriction of $U$ to $S$ is
resonant in the induced subdigraph `induceHom Q S`. -/
theorem isResonant_induceHom_of_isResonant_inter {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {U S : Finset V} (hres : IsResonant Q (U ∩ S)) :
    IsResonant (induceHom Q S) (univ.filter fun w : {v : V // v ∈ S} ↦ w.1 ∈ U) := by
  have heq : (univ.filter fun w : {v : V // v ∈ S} ↦ w.1 ∈ U) =
      univ.filter fun w : {v : V // v ∈ S} ↦ w.1 ∈ U ∩ S := by ext w; simp
  rw [heq]; exact hres.induceHom S

/-- Every subset of a resonant vertex set in `Q` is resonant in `Q`. -/
theorem IsResonant.mono {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {Y Z : Finset V}
    (hY : IsResonant Q Y) (hZY : Z ⊆ Y) : IsResonant Q Z := by
  obtain ⟨Y_o, Y_i, rfl, hdisj, σ, hσ, hsrc, hsink⟩ := hY
  exact ⟨Y_o ∩ Z, Y_i ∩ Z, by rw [← union_inter_distrib_right, inter_eq_right.mpr hZY],
    hdisj.mono inter_subset_left inter_subset_left, σ, hσ,
    fun v hv ↦ hsrc v (mem_of_mem_inter_left hv), fun v hv ↦ hsink v (mem_of_mem_inter_left hv)⟩
end InducedSubdigraph

section CircuitDegree
private lemma map_fst_arrows_append_target {V : Type*} {R : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk R s t) : (p.arrows.map fun a ↦ a.1) ++ [t] = p.vertices := by
  induction p with
  | nil =>
    change ((TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk R s s).arrows.map fun a ↦ a.1) ++ [s] =
      (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk R s s).vertices
    rw [TauCeti.ArrowWalk.arrows_nil, TauCeti.ArrowWalk.vertices_nil]; rfl
  | @cons u y p e ih =>
    change ((TauCeti.ArrowWalk.cons p e).arrows.map fun a ↦ a.1) ++ [y] =
      (TauCeti.ArrowWalk.cons p e).vertices
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    exact congrArg (· ++ [y]) ih

private lemma vertices_toFinset_eq_tail_toFinset_of_isCycle {V : Type*} [DecidableEq V]
    {R : V → V → Type*} {v : V} {γ : TauCeti.ArrowWalk R v v} (hγ : γ.IsCycle) :
    γ.vertices.toFinset = γ.vertices.tail.toFinset := by
  obtain ⟨hlen, _⟩ := (TauCeti.ArrowWalk.isCycle_def _).mp hγ
  cases γ with
  | nil => simp at hlen
  | @cons w _ q a =>
    change TauCeti.ArrowWalk R v w at q; change R w v at a
    have hne : q.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨R⟩ v w q
    have hhead : q.vertices = v :: q.vertices.tail :=
      List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨R⟩ v w q)
    change (TauCeti.ArrowWalk.cons q a).vertices.toFinset =
      (TauCeti.ArrowWalk.cons q a).vertices.tail.toFinset
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hne,
      hhead]
    ext z
    simp only [List.toFinset_cons, List.toFinset_append, List.toFinset_nil, insert_empty_eq,
      mem_insert, mem_union, mem_singleton]; tauto

private lemma sum_toFinset_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → ℕ) : (∑ a ∈ l.toFinset, f a) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp hl.1), List.map_cons,
      List.sum_cons, ih hl.2]

private lemma sum_map_add_nat {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun a ↦ f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma sum_map_ite_eq_count {α : Type*} [DecidableEq α] (l : List α) (z : α) :
    (l.map fun a ↦ if a = z then (1 : ℕ) else 0).sum = l.count z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, ih]; split_ifs <;> omega

private lemma count_eq_ite_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (z : α) : l.count z = if z ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl; simp only [List.count_cons, beq_iff_eq, ih hl.2, List.mem_cons]
    by_cases h : a = z
    · subst h; simp [hl.1]
    · simp [h, Ne.symm h]

/-- The underlying arc set of any circuit walk in a digraph is nonempty. -/
theorem underlyingArcs_toFinset_nonempty_of_isCircuitWalk {V : Type*} [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, DecidableEq (Q u v)] {v : V}
    {γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v} (hγ : IsCircuitWalk Q γ) :
    ((γ.arrows.map fun a ↦ underlyingArc a.2.2).toFinset).Nonempty := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hγ.1.arrows_ne_nil
  exact ⟨underlyingArc s.2.2, List.mem_toFinset.mpr (List.mem_map_of_mem hs)⟩

/-- In a loopless digraph `Q`, the set of underlying arcs traversed by any circuit `γ` is
2-regular on `γ.vertices.toFinset` and has degree `0` at every vertex outside `γ`. -/
theorem card_incident_underlyingArcs_of_isCircuitWalk {V : Type*} [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, DecidableEq (Q u v)] (hloop : IsLoopless Q) {v : V}
    {γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v} (hγ : IsCircuitWalk Q γ) (z : V) :
    #{e ∈ (γ.arrows.map fun a ↦ underlyingArc a.2.2).toFinset | e.1 = z ∨ e.2.1 = z} =
      if z ∈ γ.vertices.toFinset then 2 else 0 := by
  let L := γ.arrows.map fun a ↦ underlyingArc a.2.2
  let f : Arc Q → ℕ := fun e ↦ if e.1 = z ∨ e.2.1 = z then 1 else 0
  have hcard : #{e ∈ L.toFinset | e.1 = z ∨ e.2.1 = z} = ∑ e ∈ L.toFinset, f e := by
    simp [f, sum_boole]
  rw [hcard, sum_toFinset_of_nodup hγ.2 f]
  have hmap : L.map f =
      γ.arrows.map (fun s ↦ (if s.1 = z then 1 else 0) + (if s.2.1 = z then 1 else 0)) := by
    rw [List.map_map]; refine List.map_congr_left fun ⟨u, w, a⟩ _ ↦ ?_
    rcases a with e | e
    · have hne : u ≠ w := ne_of_arc hloop e
      simp only [Function.comp_apply, underlyingArc_inl, f]
      by_cases hu : u = z <;> by_cases hw : w = z <;> simp_all
    · have hne : w ≠ u := ne_of_arc hloop e
      simp only [Function.comp_apply, underlyingArc_inr, f]
      by_cases hu : u = z <;> by_cases hw : w = z <;> simp_all
  rw [hmap, sum_map_add_nat]
  have hfst_sum : (γ.arrows.map fun s ↦ if s.1 = z then (1 : ℕ) else 0).sum =
      (γ.arrows.map fun s ↦ s.1).count z := by rw [← sum_map_ite_eq_count, List.map_map]; rfl
  have hsnd_sum : (γ.arrows.map fun s ↦ if s.2.1 = z then (1 : ℕ) else 0).sum =
      (γ.arrows.map fun s ↦ s.2.1).count z := by rw [← sum_map_ite_eq_count, List.map_map]; rfl
  have hhead : γ.vertices = v :: γ.vertices.tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨TauCeti.ResidualHom Q⟩ v v γ)
  have hfst_cnt : (γ.arrows.map fun s ↦ s.1).count z = γ.vertices.tail.count z := by
    have heq := congrArg (List.count z) (map_fst_arrows_append_target γ |>.trans hhead)
    simp only [List.count_append, List.count_cons, List.count_nil] at heq; omega
  have hsnd_cnt : (γ.arrows.map fun s ↦ s.2.1).count z = γ.vertices.tail.count z := by
    rw [TauCeti.ArrowWalk.map_target_arrows]
  obtain ⟨_, hnd_tail⟩ := (TauCeti.ArrowWalk.isCycle_def _).mp hγ.1
  have hmem_iff : z ∈ γ.vertices.tail ↔ z ∈ γ.vertices.toFinset := by
    rw [← List.mem_toFinset, vertices_toFinset_eq_tail_toFinset_of_isCycle hγ.1]
  rw [hfst_sum, hsnd_sum, hfst_cnt, hsnd_cnt, count_eq_ite_of_nodup hnd_tail z]
  by_cases hz : z ∈ γ.vertices.tail
  · simp [hz, hmem_iff.mp hz]
  · simp [hz, mt hmem_iff.mpr hz]
end CircuitDegree

/-! ### Seven-vertex, eight-arc counterexample digraph -/

section Fig2Digraph
/-- The seven vertices $a_1, a_2, a_3, x, b_1, b_2, b_3$ of the two-circuit counterexample
digraph. -/
inductive Fig2Node : Type
  | a1 | a2 | a3 | x | b1 | b2 | b3
  deriving DecidableEq

instance instInhabitedFig2Node : Inhabited Fig2Node := ⟨.x⟩
instance instFintypeFig2Node : Fintype Fig2Node where
  elems := {.a1, .a2, .a3, .x, .b1, .b2, .b3}
  complete := fun v ↦ by cases v <;> decide

/-- The vertex set `Fig2Node` has cardinality `7`. -/
@[simp, grind =] theorem card_fig2Node : Fintype.card Fig2Node = 7 := by decide
/-- Standing cardinality bound `2 ≤ Fintype.card Fig2Node`. -/
theorem two_le_card_fig2Node : 2 ≤ Fintype.card Fig2Node := by decide

/-- Explicit arrow family of the eight directed arcs `x → a1`, `a2 → a1`, `a3 → a2`, `x → a3`,
`b1 → x`, `b1 → b2`, `b2 → b3`, and `b3 → x` on `Fig2Node`. -/
def Fig2Hom : Fig2Node → Fig2Node → Type
  | .x, .a1 | .a2, .a1 | .a3, .a2 | .x, .a3
  | .b1, .x | .b1, .b2 | .b2, .b3 | .b3, .x => Unit
  | _, _ => Empty

theorem fig2Hom_def (u v : Fig2Node) :
    Fig2Hom u v = match u, v with
      | .x, .a1 | .a2, .a1 | .a3, .a2 | .x, .a3
      | .b1, .x | .b1, .b2 | .b2, .b3 | .b3, .x => Unit
      | _, _ => Empty := by cases u <;> cases v <;> rfl

instance instFintypeFig2Hom : (u v : Fig2Node) → Fintype (Fig2Hom u v)
  | .x, .a1 | .a2, .a1 | .a3, .a2 | .x, .a3
  | .b1, .x | .b1, .b2 | .b2, .b3 | .b3, .x => inferInstanceAs (Fintype Unit)
  | .a1, _ | .x, .a2 | .x, .x | .x, .b1 | .x, .b2 | .x, .b3
  | .a2, .a2 | .a2, .a3 | .a2, .x | .a2, .b1 | .a2, .b2 | .a2, .b3
  | .a3, .a1 | .a3, .a3 | .a3, .x | .a3, .b1 | .a3, .b2 | .a3, .b3
  | .b1, .a1 | .b1, .a2 | .b1, .a3 | .b1, .b1 | .b1, .b3
  | .b2, .a1 | .b2, .a2 | .b2, .a3 | .b2, .x | .b2, .b1 | .b2, .b2
  | .b3, .a1 | .b3, .a2 | .b3, .a3 | .b3, .b1 | .b3, .b2 | .b3, .b3 =>
    inferInstanceAs (Fintype Empty)

instance instDecidableEqFig2Hom : (u v : Fig2Node) → DecidableEq (Fig2Hom u v)
  | .x, .a1 | .a2, .a1 | .a3, .a2 | .x, .a3
  | .b1, .x | .b1, .b2 | .b2, .b3 | .b3, .x => inferInstanceAs (DecidableEq Unit)
  | .a1, _ | .x, .a2 | .x, .x | .x, .b1 | .x, .b2 | .x, .b3
  | .a2, .a2 | .a2, .a3 | .a2, .x | .a2, .b1 | .a2, .b2 | .a2, .b3
  | .a3, .a1 | .a3, .a3 | .a3, .x | .a3, .b1 | .a3, .b2 | .a3, .b3
  | .b1, .a1 | .b1, .a2 | .b1, .a3 | .b1, .b1 | .b1, .b3
  | .b2, .a1 | .b2, .a2 | .b2, .a3 | .b2, .x | .b2, .b1 | .b2, .b2
  | .b3, .a1 | .b3, .a2 | .b3, .a3 | .b3, .b1 | .b3, .b2 | .b3, .b3 =>
    inferInstanceAs (DecidableEq Empty)

instance instSubsingletonFig2Hom : (u v : Fig2Node) → Subsingleton (Fig2Hom u v)
  | .x, .a1 | .a2, .a1 | .a3, .a2 | .x, .a3
  | .b1, .x | .b1, .b2 | .b2, .b3 | .b3, .x => inferInstanceAs (Subsingleton Unit)
  | .a1, _ | .x, .a2 | .x, .x | .x, .b1 | .x, .b2 | .x, .b3
  | .a2, .a2 | .a2, .a3 | .a2, .x | .a2, .b1 | .a2, .b2 | .a2, .b3
  | .a3, .a1 | .a3, .a3 | .a3, .x | .a3, .b1 | .a3, .b2 | .a3, .b3
  | .b1, .a1 | .b1, .a2 | .b1, .a3 | .b1, .b1 | .b1, .b3
  | .b2, .a1 | .b2, .a2 | .b2, .a3 | .b2, .x | .b2, .b1 | .b2, .b2
  | .b3, .a1 | .b3, .a2 | .b3, .a3 | .b3, .b1 | .b3, .b2 | .b3, .b3 =>
    inferInstanceAs (Subsingleton Empty)

/-- The digraph `Fig2Hom` has no self-loop arcs. -/
theorem isLoopless_fig2Hom : IsLoopless Fig2Hom :=
  fun v ↦ by cases v <;> exact inferInstanceAs (IsEmpty Empty)

/-- The digraph `Fig2Hom` is weakly connected. -/
theorem isWeaklyConnected_fig2Hom : IsWeaklyConnected Fig2Hom := by
  have h_x_a1 : (underlyingSimpleGraph Fig2Hom).Adj .x .a1 := ⟨by decide, .inl ⟨()⟩⟩
  have h_x_a3 : (underlyingSimpleGraph Fig2Hom).Adj .x .a3 := ⟨by decide, .inl ⟨()⟩⟩
  have h_a3_a2 : (underlyingSimpleGraph Fig2Hom).Adj .a3 .a2 := ⟨by decide, .inl ⟨()⟩⟩
  have h_x_b1 : (underlyingSimpleGraph Fig2Hom).Adj .x .b1 := ⟨by decide, .inr ⟨()⟩⟩
  have h_b1_b2 : (underlyingSimpleGraph Fig2Hom).Adj .b1 .b2 := ⟨by decide, .inl ⟨()⟩⟩
  have h_x_b3 : (underlyingSimpleGraph Fig2Hom).Adj .x .b3 := ⟨by decide, .inr ⟨()⟩⟩
  have hreach : ∀ v : Fig2Node, (underlyingSimpleGraph Fig2Hom).Reachable .x v := fun v ↦ by
    cases v
    exacts [h_x_a1.reachable, h_x_a3.reachable.trans h_a3_a2.reachable, h_x_a3.reachable,
      SimpleGraph.Reachable.refl Fig2Node.x, h_x_b1.reachable,
      h_x_b1.reachable.trans h_b1_b2.reachable, h_x_b3.reachable]
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- The digraph `Fig2Hom` has exactly `8` directed arcs. -/
@[grind =] theorem card_arc_fig2Hom : Fintype.card (Arc Fig2Hom) = 8 := by decide
/-- Exhaustive enumeration of the `8` bundled arcs of `Fig2Hom`. -/
theorem mem_arcs_fig2Hom (e : Arc Fig2Hom) :
    e = ⟨.x, .a1, ()⟩ ∨ e = ⟨.a2, .a1, ()⟩ ∨ e = ⟨.a3, .a2, ()⟩ ∨ e = ⟨.x, .a3, ()⟩ ∨
      e = ⟨.b1, .x, ()⟩ ∨ e = ⟨.b1, .b2, ()⟩ ∨ e = ⟨.b2, .b3, ()⟩ ∨ e = ⟨.b3, .x, ()⟩ := by
  rcases e with ⟨u, v, a⟩; cases u <;> cases v <;> cases a <;> simp
end Fig2Digraph

/-! ### Resonance of $\{a_2, a_3, b_1, b_2\}$ and resonant proper subsets of $U$ -/

section Fig2ResonantSubsets
private lemma isSoSiPair_fig2_of_potential {Y_o Y_i : Finset Fig2Node} (π : Fig2Node → ℤ)
    (hdisj : Disjoint Y_o Y_i)
    (harc : ∀ ⦃u v : Fig2Node⦄, Fig2Hom u v →
      (π v - π u = 0 ∨ π v - π u = 1) ∧
      ((v ∈ Y_o ∨ u ∈ Y_i) → π v - π u = 1) ∧
      ((u ∈ Y_o ∨ v ∈ Y_i) → π v - π u = 0)) :
    IsSoSiPair Fig2Hom Y_o Y_i :=
  (isSoSiPair_iff_exists_smallDropping Fig2Hom hdisj).mpr
    ⟨π, fun _ _ e ↦ (harc e).1, fun _ _ e ↦ (harc e).2.1, fun _ _ e ↦ (harc e).2.2⟩

/-- The four-element resonant vertex subset $\{a_2, a_3, b_1, b_2\}$ of `Fig2Hom`. -/
def fig2ResonantFour : Finset Fig2Node := {.a2, .a3, .b1, .b2}
theorem fig2ResonantFour_def : fig2ResonantFour = {.a2, .a3, .b1, .b2} := rfl
@[simp, grind =] theorem card_fig2ResonantFour : #fig2ResonantFour = 4 := by decide

/-- Source component $Y_{\mathrm{o}} = \{a_2, b_2\}$ witnessing resonance of `fig2ResonantFour`. -/
def fig2ResonantFourOut : Finset Fig2Node := {.a2, .b2}
theorem fig2ResonantFourOut_def : fig2ResonantFourOut = {.a2, .b2} := rfl
/-- Sink component $Y_{\mathrm{i}} = \{a_3, b_1\}$ witnessing resonance of `fig2ResonantFour`. -/
def fig2ResonantFourIn : Finset Fig2Node := {.a3, .b1}
theorem fig2ResonantFourIn_def : fig2ResonantFourIn = {.a3, .b1} := rfl

/-- Small-dropping node potential witnessing that `({a2, b2}, {a3, b1})` is a source-sink pair in
`Fig2Hom`. -/
def fig2ResonantFourPotential : Fig2Node → ℤ
  | .a1 | .a2 => 2
  | .a3 | .x | .b2 | .b3 => 1
  | .b1 => 0
theorem fig2ResonantFourPotential_def (v : Fig2Node) :
    fig2ResonantFourPotential v = match v with
      | .a1 | .a2 => 2 | .a3 | .x | .b2 | .b3 => 1 | .b1 => 0 := rfl

/-- The potential `fig2ResonantFourPotential` is small-dropping on `Fig2Hom`. -/
theorem isSmallDropping_fig2ResonantFourPotential :
    IsSmallDropping Fig2Hom fig2ResonantFourPotential := by
  intro u v e; cases u <;> cases v <;> cases e <;> decide

/-- The pair `({a2, b2}, {a3, b1})` is a source-sink pair of `Fig2Hom`. -/
theorem isSoSiPair_fig2ResonantFourOut_fig2ResonantFourIn :
    IsSoSiPair Fig2Hom fig2ResonantFourOut fig2ResonantFourIn :=
  isSoSiPair_fig2_of_potential fig2ResonantFourPotential (by decide)
    fun u v e ↦ by cases u <;> cases v <;> cases e <;> decide

/-- The four-element vertex subset `{a2, a3, b1, b2}` is resonant in `Fig2Hom`. -/
theorem isResonant_fig2ResonantFour : IsResonant Fig2Hom fig2ResonantFour :=
  ⟨fig2ResonantFourOut, fig2ResonantFourIn, by decide,
    isSoSiPair_fig2ResonantFourOut_fig2ResonantFourIn⟩

/-- The two-element subset `{a1, x}` is resonant in `Fig2Hom` (`Y_o = {x}`, `Y_i = {a1}`). -/
theorem isResonant_fig2_a1_x : IsResonant Fig2Hom {.a1, .x} :=
  ⟨{.x}, {.a1}, by decide, isSoSiPair_fig2_of_potential
    (fun | .a1 | .a2 | .a3 | .x => 1 | .b1 | .b2 | .b3 => 0) (by decide)
    fun u v e ↦ by cases u <;> cases v <;> cases e <;> decide⟩

/-- The two-element subset `{b1, x}` is resonant in `Fig2Hom` (`Y_o = {b1}`, `Y_i = {x}`). -/
theorem isResonant_fig2_b1_x : IsResonant Fig2Hom {.b1, .x} :=
  ⟨{.b1}, {.x}, by decide, isSoSiPair_fig2_of_potential
    (fun | .a1 | .a2 | .a3 => 1 | .x | .b1 | .b2 | .b3 => 0) (by decide)
    fun u v e ↦ by cases u <;> cases v <;> cases e <;> decide⟩

/-- The two-element subset `{a1, b1}` is resonant in `Fig2Hom` (`Y_o = {b1}`, `Y_i = {a1}`). -/
theorem isResonant_fig2_a1_b1 : IsResonant Fig2Hom {.a1, .b1} :=
  ⟨{.b1}, {.a1}, by decide, isSoSiPair_fig2_of_potential (fun _ ↦ 0) (by decide)
    fun u v e ↦ by cases u <;> cases v <;> cases e <;> decide⟩
end Fig2ResonantSubsets

/-! ### Circular cover of $U = \{a_1, b_1, x\}$ and non-resonance proof -/

section Fig2NonResonance
/-- The three-element non-resonant target set $U = \{a_1, b_1, x\}$ of `Fig2Hom`. -/
def fig2TargetSet : Finset Fig2Node := {.a1, .b1, .x}
theorem fig2TargetSet_def : fig2TargetSet = {.a1, .b1, .x} := rfl
@[simp, grind =] theorem card_fig2TargetSet : #fig2TargetSet = 3 := by decide

/-- $(0, 1)$-valued out-cover $z_{\mathrm{o}}$ on $\overleftrightarrow{A}$ (`1` on `a1 → a2`,
`a2 → a3`, `b1 → x`, `x → b3`, and `0` elsewhere). -/
def fig2OutCover : TauCeti.Assignment (TauCeti.ResidualHom Fig2Hom) ℤ :=
  fun u v a ↦ match u, v, a with
    | .a1, .a2, .inr () | .a2, .a3, .inr () | .b1, .x, .inl () | .x, .b3, .inr () => 1
    | _, _, _ => 0
theorem fig2OutCover_def :
    fig2OutCover = fun u v a ↦ match u, v, a with
      | .a1, .a2, .inr () | .a2, .a3, .inr () | .b1, .x, .inl () | .x, .b3, .inr () => 1
      | _, _, _ => 0 := rfl

/-- $(0, 1)$-valued in-cover $z_{\mathrm{i}}$ on $\overleftrightarrow{A}$ (`1` on `b3 → b2`,
`b2 → b1`, `a3 → x`, `x → a1`, and `0` elsewhere). -/
def fig2InCover : TauCeti.Assignment (TauCeti.ResidualHom Fig2Hom) ℤ :=
  fun u v a ↦ match u, v, a with
    | .b3, .b2, .inr () | .b2, .b1, .inr () | .a3, .x, .inr () | .x, .a1, .inl () => 1
    | _, _, _ => 0
theorem fig2InCover_def :
    fig2InCover = fun u v a ↦ match u, v, a with
      | .b3, .b2, .inr () | .b2, .b1, .inr () | .a3, .x, .inr () | .x, .a1, .inl () => 1
      | _, _, _ => 0 := rfl

/-- Arrowwise nonnegativity of `fig2OutCover`. -/
theorem fig2OutCover_nonneg : 0 ≤ fig2OutCover := by
  intro u v a; cases u <;> cases v <;> rcases a with e | e <;> cases e <;> decide
/-- Arrowwise nonnegativity of `fig2InCover`. -/
theorem fig2InCover_nonneg : 0 ≤ fig2InCover := by
  intro u v a; cases u <;> cases v <;> rcases a with e | e <;> cases e <;> decide
/-- The assignment `fig2OutCover` is `{0, 1}`-valued on every residual arc. -/
theorem fig2OutCover_eq_zero_or_one :
    ∀ ⦃u v : Fig2Node⦄ (a : TauCeti.ResidualHom Fig2Hom u v),
      fig2OutCover a = 0 ∨ fig2OutCover a = 1 := by
  intro u v a; cases u <;> cases v <;> rcases a with e | e <;> cases e <;> decide
/-- The assignment `fig2InCover` is `{0, 1}`-valued on every residual arc. -/
theorem fig2InCover_eq_zero_or_one :
    ∀ ⦃u v : Fig2Node⦄ (a : TauCeti.ResidualHom Fig2Hom u v),
      fig2InCover a = 0 ∨ fig2InCover a = 1 := by
  intro u v a; cases u <;> cases v <;> rcases a with e | e <;> cases e <;> decide
/-- The sum $z = z_{\mathrm{o}} + z_{\mathrm{i}}$ is `{0, 1}`-valued on every residual arc. -/
theorem fig2OutCover_add_fig2InCover_eq_zero_or_one :
    ∀ ⦃u v : Fig2Node⦄ (a : TauCeti.ResidualHom Fig2Hom u v),
      (fig2OutCover + fig2InCover) a = 0 ∨ (fig2OutCover + fig2InCover) a = 1 := by
  intro u v a; change fig2OutCover a + fig2InCover a = 0 ∨ fig2OutCover a + fig2InCover a = 1
  cases u <;> cases v <;> rcases a with e | e <;> cases e <;> decide

/-- `fig2OutCover` is an out-cover of the characteristic weight of `fig2TargetSet`. -/
theorem isOutCover_fig2OutCover :
    IsOutCover Fig2Hom (fun v ↦ if v ∈ fig2TargetSet then (1 : ℤ) else 0) fig2OutCover :=
  ⟨fig2OutCover_nonneg, fun v ↦ by cases v <;> decide⟩
/-- `fig2InCover` is an in-cover of the characteristic weight of `fig2TargetSet`. -/
theorem isInCover_fig2InCover :
    IsInCover Fig2Hom (fun v ↦ if v ∈ fig2TargetSet then (1 : ℤ) else 0) fig2InCover :=
  ⟨fig2InCover_nonneg, fun v ↦ by cases v <;> decide⟩
/-- The sum `fig2OutCover + fig2InCover` is a circulation in `TauCeti.ResidualHom Fig2Hom`. -/
theorem isCirculation_fig2OutCover_add_fig2InCover :
    TauCeti.IsCirculation (fig2OutCover + fig2InCover) :=
  isCirculation_iff_inWeightNode_eq_outWeightNode _ |>.mpr fun v ↦ by cases v <;> decide
/-- `(fig2OutCover, fig2InCover)` is a circular cover of `(U, U)` for `U = fig2TargetSet`. -/
theorem isCircularCover_fig2Covers :
    IsCircularCover Fig2Hom
      (fun v ↦ if v ∈ fig2TargetSet then (1 : ℤ) else 0)
      (fun v ↦ if v ∈ fig2TargetSet then (1 : ℤ) else 0)
      fig2OutCover fig2InCover :=
  (isCircularCover_iff_isCover_and_isCirculation Fig2Hom).mpr
    ⟨⟨isOutCover_fig2OutCover, isInCover_fig2InCover⟩,
      isCirculation_fig2OutCover_add_fig2InCover⟩

/-- Forward-arc cost $c z_{\mathrm{o}} = 1$ of `fig2OutCover` (using only `b1 → x` from $A$). -/
@[simp, grind =] theorem assignmentCost_fig2OutCover :
    TauCeti.assignmentCost (arcCost Fig2Hom ℤ) fig2OutCover = 1 := by decide
/-- Forward-arc cost $c z_{\mathrm{i}} = 1$ of `fig2InCover` (using only `x → a1` from $A$). -/
@[simp, grind =] theorem assignmentCost_fig2InCover :
    TauCeti.assignmentCost (arcCost Fig2Hom ℤ) fig2InCover = 1 := by decide
/-- Total circular cover cost $c(z_{\mathrm{o}} + z_{\mathrm{i}}) = 2$ of the cover. -/
@[simp, grind =] theorem circularCoverCost_fig2Covers :
    circularCoverCost fig2OutCover fig2InCover = 2 := by
  rw [circularCoverCost_eq_add, assignmentCost_fig2OutCover, assignmentCost_fig2InCover]; rfl

/-- By weak duality (`soSiWeight_le_circularCoverCost`) against `(fig2OutCover, fig2InCover)`,
every resonant subset of `fig2TargetSet` has cardinality at most `2`. -/
theorem card_le_two_of_subset_fig2TargetSet_of_isResonant {Y : Finset Fig2Node}
    (hY : Y ⊆ fig2TargetSet) (hres : IsResonant Fig2Hom Y) : #Y ≤ 2 := by
  obtain ⟨Y_o, Y_i, rfl, hsosi⟩ := hres
  let w : Fig2Node → ℤ := fun v ↦ if v ∈ fig2TargetSet then 1 else 0
  have hle := soSiWeight_le_circularCoverCost hsosi isCircularCover_fig2Covers
  rw [circularCoverCost_fig2Covers, ← setWeight_union_disjoint w hsosi.1] at hle
  have hw_eq : setWeight w (Y_o ∪ Y_i) = (#(Y_o ∪ Y_i) : ℤ) := by
    rw [setWeight_def]
    have hcongr : ∑ v ∈ Y_o ∪ Y_i, w v = ∑ _ ∈ Y_o ∪ Y_i, (1 : ℤ) :=
      sum_congr rfl fun v hv ↦ by simp [w, hY hv]
    rw [hcongr]; simp
  rw [hw_eq] at hle; omega

/-- The three-element vertex set `fig2TargetSet = {a1, b1, x}` is not resonant in `Fig2Hom`. -/
theorem not_isResonant_fig2TargetSet : ¬ IsResonant Fig2Hom fig2TargetSet :=
  fun hres ↦ absurd (card_le_two_of_subset_fig2TargetSet_of_isResonant Subset.rfl hres) (by decide)

/-- Exact characterization of resonant subsets of `fig2TargetSet`: a subset $Y \subseteq U$ is
resonant in `Fig2Hom` if and only if $\#Y \le 2$ (equivalently, $Y \neq U$). -/
theorem isResonant_subset_fig2TargetSet_iff {Y : Finset Fig2Node} (hY : Y ⊆ fig2TargetSet) :
    IsResonant Fig2Hom Y ↔ #Y ≤ 2 := by
  refine ⟨card_le_two_of_subset_fig2TargetSet_of_isResonant hY, fun hcard ↦ ?_⟩
  have hmem : ∀ v ∈ Y, v = .a1 ∨ v = .b1 ∨ v = .x := fun v hv ↦ by
    simpa [fig2TargetSet] using hY hv
  by_cases ha1 : Fig2Node.a1 ∈ Y
  · by_cases hb1 : Fig2Node.b1 ∈ Y
    · by_cases hx : Fig2Node.x ∈ Y
      · have hEq : Y = fig2TargetSet := Subset.antisymm hY fun v hv ↦ by
          simp only [fig2TargetSet, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        rw [hEq, card_fig2TargetSet] at hcard; omega
      · exact isResonant_fig2_a1_b1.mono fun v hv ↦ by
          simp only [mem_insert, mem_singleton]
          exact (hmem v hv).elim .inl fun h ↦ h.elim .inr fun hvx ↦ absurd (hvx ▸ hv) hx
    · exact isResonant_fig2_a1_x.mono fun v hv ↦ by
        simp only [mem_insert, mem_singleton]
        exact (hmem v hv).elim .inl fun h ↦ h.elim (fun hvb ↦ absurd (hvb ▸ hv) hb1) .inr
  · exact isResonant_fig2_b1_x.mono fun v hv ↦ by
      simp only [mem_insert, mem_singleton]
      exact (hmem v hv).elim (fun hva ↦ absurd (hva ▸ hv) ha1) id

/-- `2` is the greatest cardinality achieved by a resonant subset of `fig2TargetSet`. -/
theorem isGreatest_card_resonant_subset_fig2TargetSet :
    IsGreatest {k : ℕ | ∃ Y ⊆ fig2TargetSet, IsResonant Fig2Hom Y ∧ #Y = k} 2 :=
  ⟨⟨{.a1, .x}, by decide, isResonant_fig2_a1_x, by decide⟩,
    fun _ ⟨_, hY, hres, hk⟩ ↦ hk ▸ card_le_two_of_subset_fig2TargetSet_of_isResonant hY hres⟩
end Fig2NonResonance

/-! ### Exact two-circuit classification and impossibility of single-circuit characterizations -/

section CircuitClassificationAndCounterexample
/-- Vertex set $\{x, a_1, a_2, a_3\}$ of the left 4-cycle circuit of `Fig2Hom`. -/
def fig2LeftCircuitVerts : Finset Fig2Node := {.x, .a1, .a2, .a3}
theorem fig2LeftCircuitVerts_def : fig2LeftCircuitVerts = {.x, .a1, .a2, .a3} := rfl
@[simp, grind =] theorem card_fig2LeftCircuitVerts : #fig2LeftCircuitVerts = 4 := by decide
/-- Vertex set $\{x, b_1, b_2, b_3\}$ of the right 4-cycle circuit of `Fig2Hom`. -/
def fig2RightCircuitVerts : Finset Fig2Node := {.x, .b1, .b2, .b3}
theorem fig2RightCircuitVerts_def : fig2RightCircuitVerts = {.x, .b1, .b2, .b3} := rfl
@[simp, grind =] theorem card_fig2RightCircuitVerts : #fig2RightCircuitVerts = 4 := by decide
/-- Underlying arc set of the left 4-cycle circuit of `Fig2Hom`. -/
def fig2LeftCircuitArcs : Finset (Arc Fig2Hom) :=
  {⟨.x, .a1, ()⟩, ⟨.a2, .a1, ()⟩, ⟨.a3, .a2, ()⟩, ⟨.x, .a3, ()⟩}
theorem fig2LeftCircuitArcs_def :
    fig2LeftCircuitArcs = {⟨.x, .a1, ()⟩, ⟨.a2, .a1, ()⟩, ⟨.a3, .a2, ()⟩, ⟨.x, .a3, ()⟩} := rfl
@[simp, grind =] theorem card_fig2LeftCircuitArcs : #fig2LeftCircuitArcs = 4 := by decide
/-- Underlying arc set of the right 4-cycle circuit of `Fig2Hom`. -/
def fig2RightCircuitArcs : Finset (Arc Fig2Hom) :=
  {⟨.b1, .x, ()⟩, ⟨.b1, .b2, ()⟩, ⟨.b2, .b3, ()⟩, ⟨.b3, .x, ()⟩}
theorem fig2RightCircuitArcs_def :
    fig2RightCircuitArcs = {⟨.b1, .x, ()⟩, ⟨.b1, .b2, ()⟩, ⟨.b2, .b3, ()⟩, ⟨.b3, .x, ()⟩} := rfl
@[simp, grind =] theorem card_fig2RightCircuitArcs : #fig2RightCircuitArcs = 4 := by decide

/-- Canonical closed residual walk `x → a1 → a2 → a3 → x` of the left circuit of `Fig2Hom`. -/
def fig2LeftCircuitWalk : TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) .x .x :=
  ((((TauCeti.ArrowWalk.nil Fig2Node.x :
      TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) .x .x).cons
    (Sum.inl () : TauCeti.ResidualHom Fig2Hom .x .a1)).cons
    (Sum.inr () : TauCeti.ResidualHom Fig2Hom .a1 .a2)).cons
    (Sum.inr () : TauCeti.ResidualHom Fig2Hom .a2 .a3)).cons
    (Sum.inr () : TauCeti.ResidualHom Fig2Hom .a3 .x)
theorem fig2LeftCircuitWalk_def :
    fig2LeftCircuitWalk =
      ((((TauCeti.ArrowWalk.nil Fig2Node.x :
          TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) .x .x).cons
        (Sum.inl () : TauCeti.ResidualHom Fig2Hom .x .a1)).cons
        (Sum.inr () : TauCeti.ResidualHom Fig2Hom .a1 .a2)).cons
        (Sum.inr () : TauCeti.ResidualHom Fig2Hom .a2 .a3)).cons
        (Sum.inr () : TauCeti.ResidualHom Fig2Hom .a3 .x) := rfl
/-- Canonical closed residual walk `x → b1 → b2 → b3 → x` of the right circuit of `Fig2Hom`. -/
def fig2RightCircuitWalk : TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) .x .x :=
  ((((TauCeti.ArrowWalk.nil Fig2Node.x :
      TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) .x .x).cons
    (Sum.inr () : TauCeti.ResidualHom Fig2Hom .x .b1)).cons
    (Sum.inl () : TauCeti.ResidualHom Fig2Hom .b1 .b2)).cons
    (Sum.inl () : TauCeti.ResidualHom Fig2Hom .b2 .b3)).cons
    (Sum.inl () : TauCeti.ResidualHom Fig2Hom .b3 .x)
theorem fig2RightCircuitWalk_def :
    fig2RightCircuitWalk =
      ((((TauCeti.ArrowWalk.nil Fig2Node.x :
          TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) .x .x).cons
        (Sum.inr () : TauCeti.ResidualHom Fig2Hom .x .b1)).cons
        (Sum.inl () : TauCeti.ResidualHom Fig2Hom .b1 .b2)).cons
        (Sum.inl () : TauCeti.ResidualHom Fig2Hom .b2 .b3)).cons
        (Sum.inl () : TauCeti.ResidualHom Fig2Hom .b3 .x) := rfl

/-- `fig2LeftCircuitWalk` is a valid circuit walk of `Fig2Hom`. -/
theorem isCircuitWalk_fig2LeftCircuitWalk : IsCircuitWalk Fig2Hom fig2LeftCircuitWalk := by
  refine ⟨(TauCeti.ArrowWalk.isCycle_def _).mpr ⟨by decide, ?_⟩, ?_⟩
  · simp only [fig2LeftCircuitWalk, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil, List.concat_eq_append]; decide
  · simp only [fig2LeftCircuitWalk, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
      List.map_append, List.map_nil, List.map_singleton]; decide
/-- Vertex set of `fig2LeftCircuitWalk` equals `fig2LeftCircuitVerts`. -/
@[simp, grind =] theorem fig2LeftCircuitWalk_vertices_toFinset :
    fig2LeftCircuitWalk.vertices.toFinset = fig2LeftCircuitVerts := by
  simp only [fig2LeftCircuitWalk, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
    List.concat_eq_append]; decide
/-- Underlying arc set of `fig2LeftCircuitWalk` equals `fig2LeftCircuitArcs`. -/
@[simp, grind =] theorem fig2LeftCircuitWalk_underlyingArcs_toFinset :
    (fig2LeftCircuitWalk.arrows.map fun a ↦ underlyingArc a.2.2).toFinset =
      fig2LeftCircuitArcs := by
  simp only [fig2LeftCircuitWalk, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
    List.map_append, List.map_nil, List.map_singleton]; decide

/-- `fig2RightCircuitWalk` is a valid circuit walk of `Fig2Hom`. -/
theorem isCircuitWalk_fig2RightCircuitWalk : IsCircuitWalk Fig2Hom fig2RightCircuitWalk := by
  refine ⟨(TauCeti.ArrowWalk.isCycle_def _).mpr ⟨by decide, ?_⟩, ?_⟩
  · simp only [fig2RightCircuitWalk, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil, List.concat_eq_append]; decide
  · simp only [fig2RightCircuitWalk, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
      List.map_append, List.map_nil, List.map_singleton]; decide
/-- Vertex set of `fig2RightCircuitWalk` equals `fig2RightCircuitVerts`. -/
@[simp, grind =] theorem fig2RightCircuitWalk_vertices_toFinset :
    fig2RightCircuitWalk.vertices.toFinset = fig2RightCircuitVerts := by
  simp only [fig2RightCircuitWalk, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
    List.concat_eq_append]; decide
/-- Underlying arc set of `fig2RightCircuitWalk` equals `fig2RightCircuitArcs`. -/
@[simp, grind =] theorem fig2RightCircuitWalk_underlyingArcs_toFinset :
    (fig2RightCircuitWalk.arrows.map fun a ↦ underlyingArc a.2.2).toFinset =
      fig2RightCircuitArcs := by
  simp only [fig2RightCircuitWalk, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
    List.map_append, List.map_nil, List.map_singleton]; decide

private lemma card_filter_incident_pair {S : Finset (Arc Fig2Hom)} {z : Fig2Node}
    {e₁ e₂ : Arc Fig2Hom} (hne : e₁ ≠ e₂)
    (hinc : ∀ e : Arc Fig2Hom, (e.1 = z ∨ e.2.1 = z) ↔ (e = e₁ ∨ e = e₂)) :
    #{e ∈ S | e.1 = z ∨ e.2.1 = z} = (if e₁ ∈ S then 1 else 0) + (if e₂ ∈ S then 1 else 0) := by
  have hfilter : S.filter (fun e ↦ e.1 = z ∨ e.2.1 = z) =
      ({e₁, e₂} : Finset (Arc Fig2Hom)).filter (· ∈ S) := by
    ext e; simp only [mem_filter, mem_insert, mem_singleton, hinc e]; exact and_comm
  rw [hfilter, filter_insert, filter_singleton]
  by_cases h1 : e₁ ∈ S <;> by_cases h2 : e₂ ∈ S <;> simp [h1, h2, hne]

private lemma mem_iff_of_deg_zero_or_two {S : Finset (Arc Fig2Hom)} {z : Fig2Node}
    {e₁ e₂ : Arc Fig2Hom} (hne : e₁ ≠ e₂)
    (hinc : ∀ e : Arc Fig2Hom, (e.1 = z ∨ e.2.1 = z) ↔ (e = e₁ ∨ e = e₂))
    (hdeg : #{e ∈ S | e.1 = z ∨ e.2.1 = z} = 0 ∨ #{e ∈ S | e.1 = z ∨ e.2.1 = z} = 2) :
    e₁ ∈ S ↔ e₂ ∈ S := by
  rw [card_filter_incident_pair hne hinc] at hdeg
  by_cases h1 : e₁ ∈ S <;> by_cases h2 : e₂ ∈ S <;> simp_all

/-- **Exhaustive two-circuit classification of `Fig2Hom`.** Every circuit walk `γ` of `Fig2Hom`
has vertex and underlying-arc sets equal either to `(fig2LeftCircuitVerts, fig2LeftCircuitArcs)`
or to `(fig2RightCircuitVerts, fig2RightCircuitArcs)`. -/
theorem circuitWalk_fig2Hom_eq_left_or_right (v : Fig2Node)
    (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) v v) (hγ : IsCircuitWalk Fig2Hom γ) :
    (γ.vertices.toFinset = fig2LeftCircuitVerts ∧
      (γ.arrows.map fun a ↦ underlyingArc a.2.2).toFinset = fig2LeftCircuitArcs) ∨
    (γ.vertices.toFinset = fig2RightCircuitVerts ∧
      (γ.arrows.map fun a ↦ underlyingArc a.2.2).toFinset = fig2RightCircuitArcs) := by
  let S : Finset (Arc Fig2Hom) := (γ.arrows.map fun a ↦ underlyingArc a.2.2).toFinset
  let W : Finset Fig2Node := γ.vertices.toFinset
  have hdeg_eq := card_incident_underlyingArcs_of_isCircuitWalk isLoopless_fig2Hom hγ
  have hdeg : ∀ z : Fig2Node,
      #{e ∈ S | e.1 = z ∨ e.2.1 = z} = 0 ∨ #{e ∈ S | e.1 = z ∨ e.2.1 = z} = 2 := fun z ↦ by
    rw [hdeg_eq z]; split_ifs <;> simp
  let ea1 : Arc Fig2Hom := ⟨.x, .a1, ()⟩; let ea2 : Arc Fig2Hom := ⟨.a2, .a1, ()⟩
  let ea3 : Arc Fig2Hom := ⟨.a3, .a2, ()⟩; let ea4 : Arc Fig2Hom := ⟨.x, .a3, ()⟩
  let eb1 : Arc Fig2Hom := ⟨.b1, .x, ()⟩; let eb2 : Arc Fig2Hom := ⟨.b1, .b2, ()⟩
  let eb3 : Arc Fig2Hom := ⟨.b2, .b3, ()⟩; let eb4 : Arc Fig2Hom := ⟨.b3, .x, ()⟩
  have hpair : ∀ (z : Fig2Node) (e₁ e₂ : Arc Fig2Hom), e₁ ≠ e₂ →
      (∀ e : Arc Fig2Hom,
        decide ((e.1 = z ∨ e.2.1 = z) ↔ (e = e₁ ∨ e = e₂)) = true) → (e₁ ∈ S ↔ e₂ ∈ S) :=
    fun z e₁ e₂ hne hdec ↦ mem_iff_of_deg_zero_or_two hne
      (fun e ↦ of_decide_eq_true (hdec e)) (hdeg z)
  have ha12 : ea1 ∈ S ↔ ea2 ∈ S := hpair .a1 ea1 ea2 (by decide)
    fun e ↦ by rcases mem_arcs_fig2Hom e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have ha23 : ea2 ∈ S ↔ ea3 ∈ S := hpair .a2 ea2 ea3 (by decide)
    fun e ↦ by rcases mem_arcs_fig2Hom e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have ha34 : ea3 ∈ S ↔ ea4 ∈ S := hpair .a3 ea3 ea4 (by decide)
    fun e ↦ by rcases mem_arcs_fig2Hom e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hb12 : eb1 ∈ S ↔ eb2 ∈ S := hpair .b1 eb1 eb2 (by decide)
    fun e ↦ by rcases mem_arcs_fig2Hom e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hb23 : eb2 ∈ S ↔ eb3 ∈ S := hpair .b2 eb2 eb3 (by decide)
    fun e ↦ by rcases mem_arcs_fig2Hom e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hb34 : eb3 ∈ S ↔ eb4 ∈ S := hpair .b3 eb3 eb4 (by decide)
    fun e ↦ by rcases mem_arcs_fig2Hom e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hx_not_both : ¬ (ea1 ∈ S ∧ eb1 ∈ S) := by
    rintro ⟨ha, hb⟩
    have ha4 : ea4 ∈ S := ha34.mp (ha23.mp (ha12.mp ha))
    have hb4 : eb4 ∈ S := hb34.mp (hb23.mp (hb12.mp hb))
    have hsub : ({ea1, ea4, eb1, eb4} : Finset (Arc Fig2Hom)) ⊆
        S.filter (fun e ↦ e.1 = .x ∨ e.2.1 = .x) := fun e he ↦ by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [ha, ha4, hb, hb4, ea1, ea4, eb1, eb4]
    have hcard4 : 4 ≤ #{e ∈ S | e.1 = .x ∨ e.2.1 = .x} :=
      le_trans (by decide : 4 ≤ #({ea1, ea4, eb1, eb4} : Finset (Arc Fig2Hom))) (card_le_card hsub)
    rcases hdeg .x with hx0 | hx2 <;> omega
  obtain ⟨e₀, he₀⟩ := underlyingArcs_toFinset_nonempty_of_isCircuitWalk hγ
  have hor : ea1 ∈ S ∨ eb1 ∈ S := by
    rcases mem_arcs_fig2Hom e₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [.inl he₀, .inl (ha12.mpr he₀), .inl (ha12.mpr (ha23.mpr he₀)),
      .inl (ha12.mpr (ha23.mpr (ha34.mpr he₀))), .inr he₀, .inr (hb12.mpr he₀),
      .inr (hb12.mpr (hb23.mpr he₀)), .inr (hb12.mpr (hb23.mpr (hb34.mpr he₀)))]
  rcases hor with ha | hb
  · have hnb : eb1 ∉ S := fun hb ↦ hx_not_both ⟨ha, hb⟩
    have hS : S = fig2LeftCircuitArcs := by
      ext e; rcases mem_arcs_fig2Hom e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [iff_of_true ha (by decide), iff_of_true (ha12.mp ha) (by decide),
        iff_of_true (ha23.mp (ha12.mp ha)) (by decide),
        iff_of_true (ha34.mp (ha23.mp (ha12.mp ha))) (by decide),
        iff_of_false hnb (by decide), iff_of_false (mt hb12.mpr hnb) (by decide),
        iff_of_false (mt (hb12.trans hb23).mpr hnb) (by decide),
        iff_of_false (mt ((hb12.trans hb23).trans hb34).mpr hnb) (by decide)]
    refine .inl ⟨?_, hS⟩; ext z
    have hz := hdeg_eq z; change #{e ∈ S | e.1 = z ∨ e.2.1 = z} = if z ∈ W then 2 else 0 at hz
    rw [hS] at hz
    have hmemW : z ∈ W ↔ #{e ∈ fig2LeftCircuitArcs | e.1 = z ∨ e.2.1 = z} = 2 := by
      split_ifs at hz with hW <;> simp [hW, hz]
    rw [hmemW]; cases z <;> decide
  · have hna : ea1 ∉ S := fun ha ↦ hx_not_both ⟨ha, hb⟩
    have hS : S = fig2RightCircuitArcs := by
      ext e; rcases mem_arcs_fig2Hom e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [iff_of_false hna (by decide), iff_of_false (mt ha12.mpr hna) (by decide),
        iff_of_false (mt (ha12.trans ha23).mpr hna) (by decide),
        iff_of_false (mt ((ha12.trans ha23).trans ha34).mpr hna) (by decide),
        iff_of_true hb (by decide), iff_of_true (hb12.mp hb) (by decide),
        iff_of_true (hb23.mp (hb12.mp hb)) (by decide),
        iff_of_true (hb34.mp (hb23.mp (hb12.mp hb))) (by decide)]
    refine .inr ⟨?_, hS⟩; ext z
    have hz := hdeg_eq z; change #{e ∈ S | e.1 = z ∨ e.2.1 = z} = if z ∈ W then 2 else 0 at hz
    rw [hS] at hz
    have hmemW : z ∈ W ↔ #{e ∈ fig2RightCircuitArcs | e.1 = z ∨ e.2.1 = z} = 2 := by
      split_ifs at hz with hW <;> simp [hW, hz]
    rw [hmemW]; cases z <;> decide

/-- The left 4-cycle induced subdigraph is loopless, weakly connected, and has `4` vertices. -/
theorem standing_induceHom_fig2LeftCircuitVerts :
    IsLoopless (induceHom Fig2Hom fig2LeftCircuitVerts) ∧
      IsWeaklyConnected (induceHom Fig2Hom fig2LeftCircuitVerts) ∧
      Fintype.card {w : Fig2Node // w ∈ fig2LeftCircuitVerts} = 4 := by
  let V_L := {w : Fig2Node // w ∈ fig2LeftCircuitVerts}
  let G := underlyingSimpleGraph (induceHom Fig2Hom fig2LeftCircuitVerts)
  let vx : V_L := ⟨.x, by decide⟩; let va1 : V_L := ⟨.a1, by decide⟩
  let va2 : V_L := ⟨.a2, by decide⟩; let va3 : V_L := ⟨.a3, by decide⟩
  have _ : Nonempty V_L := ⟨vx⟩
  have h1 : G.Adj vx va1 := ⟨by decide, .inl ⟨()⟩⟩
  have h2 : G.Adj vx va3 := ⟨by decide, .inl ⟨()⟩⟩
  have h3 : G.Adj va3 va2 := ⟨by decide, .inl ⟨()⟩⟩
  have hreach : ∀ u, G.Reachable vx u := by
    rintro ⟨u, hu⟩; cases u <;> simp [fig2LeftCircuitVerts] at hu
    exacts [h1.reachable, h2.reachable.trans h3.reachable, h2.reachable, .refl vx]
  exact ⟨isLoopless_fig2Hom.induceHom fig2LeftCircuitVerts,
    ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, by decide⟩

/-- The right 4-cycle induced subdigraph is loopless, weakly connected, and has `4` vertices. -/
theorem standing_induceHom_fig2RightCircuitVerts :
    IsLoopless (induceHom Fig2Hom fig2RightCircuitVerts) ∧
      IsWeaklyConnected (induceHom Fig2Hom fig2RightCircuitVerts) ∧
      Fintype.card {w : Fig2Node // w ∈ fig2RightCircuitVerts} = 4 := by
  let V_R := {w : Fig2Node // w ∈ fig2RightCircuitVerts}
  let G := underlyingSimpleGraph (induceHom Fig2Hom fig2RightCircuitVerts)
  let vx : V_R := ⟨.x, by decide⟩; let vb1 : V_R := ⟨.b1, by decide⟩
  let vb2 : V_R := ⟨.b2, by decide⟩; let vb3 : V_R := ⟨.b3, by decide⟩
  have _ : Nonempty V_R := ⟨vx⟩
  have h1 : G.Adj vx vb1 := ⟨by decide, .inr ⟨()⟩⟩
  have h2 : G.Adj vb1 vb2 := ⟨by decide, .inl ⟨()⟩⟩
  have h3 : G.Adj vx vb3 := ⟨by decide, .inr ⟨()⟩⟩
  have hreach : ∀ u, G.Reachable vx u := by
    rintro ⟨u, hu⟩; cases u <;> simp [fig2RightCircuitVerts] at hu
    exacts [.refl vx, h1.reachable, h1.reachable.trans h2.reachable, h3.reachable]
  exact ⟨isLoopless_fig2Hom.induceHom fig2RightCircuitVerts,
    ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, by decide⟩

/-- On every circuit `γ` of `Fig2Hom`, the intersection `fig2TargetSet ∩ γ.vertices.toFinset` is a
resonant set in `Fig2Hom` itself. -/
theorem isResonant_fig2TargetSet_inter_of_isCircuitWalk (v : Fig2Node)
    (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) v v) (hγ : IsCircuitWalk Fig2Hom γ) :
    IsResonant Fig2Hom (fig2TargetSet ∩ γ.vertices.toFinset) := by
  rcases circuitWalk_fig2Hom_eq_left_or_right v γ hγ with ⟨hV, -⟩ | ⟨hV, -⟩
  · rw [hV, (by decide : fig2TargetSet ∩ fig2LeftCircuitVerts = {.a1, .x})]
    exact isResonant_fig2_a1_x
  · rw [hV, (by decide : fig2TargetSet ∩ fig2RightCircuitVerts = {.b1, .x})]
    exact isResonant_fig2_b1_x

/-- On every circuit `γ` of `Fig2Hom`, the restriction of `fig2TargetSet` is resonant in the
induced circuit subdigraph `induceHom Fig2Hom γ.vertices.toFinset`. -/
theorem isResonant_induceHom_fig2TargetSet_of_isCircuitWalk (v : Fig2Node)
    (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) v v) (hγ : IsCircuitWalk Fig2Hom γ) :
    IsResonant (induceHom Fig2Hom γ.vertices.toFinset)
      (univ.filter fun w : {z : Fig2Node // z ∈ γ.vertices.toFinset} ↦ w.1 ∈ fig2TargetSet) :=
  isResonant_induceHom_of_isResonant_inter (isResonant_fig2TargetSet_inter_of_isCircuitWalk v γ hγ)

/-- Combined circuitwise-resonant yet globally non-resonant counterexample witness on `Fig2Hom`. -/
theorem fig2_circuitwise_resonant_not_isResonant :
    IsLoopless Fig2Hom ∧ IsWeaklyConnected Fig2Hom ∧ 2 ≤ Fintype.card Fig2Node ∧
      (∀ (v : Fig2Node) (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) v v),
        IsCircuitWalk Fig2Hom γ →
        IsResonant (induceHom Fig2Hom γ.vertices.toFinset)
          (univ.filter fun w : {z : Fig2Node // z ∈ γ.vertices.toFinset} ↦ w.1 ∈ fig2TargetSet) ∧
        IsResonant Fig2Hom (fig2TargetSet ∩ γ.vertices.toFinset)) ∧
      ¬ IsResonant Fig2Hom fig2TargetSet :=
  ⟨isLoopless_fig2Hom, isWeaklyConnected_fig2Hom, two_le_card_fig2Node,
    fun v γ hγ ↦ ⟨isResonant_induceHom_fig2TargetSet_of_isCircuitWalk v γ hγ,
      isResonant_fig2TargetSet_inter_of_isCircuitWalk v γ hγ⟩, not_isResonant_fig2TargetSet⟩

/-- Even on `Fig2Hom` alone, no circuit-indexed subset predicate `P` on `S = γ.vertices.toFinset`
and `{w : {z // z ∈ S} | w.1 ∈ U}` can characterize `IsResonant Fig2Hom U` for all `U`. -/
theorem no_circuit_only_resonant_characterization_on_fig2Hom :
    ¬ ∃ P : ∀ S : Finset Fig2Node, Finset {w : Fig2Node // w ∈ S} → Prop,
      ∀ U : Finset Fig2Node, (IsResonant Fig2Hom U ↔
        ∀ (v : Fig2Node) (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Fig2Hom) v v),
          IsCircuitWalk Fig2Hom γ → P γ.vertices.toFinset
            (univ.filter fun w : {z : Fig2Node // z ∈ γ.vertices.toFinset} ↦ w.1 ∈ U)) := by
  rintro ⟨P, hchar⟩
  have hL := (hchar {.a1, .x}).mp isResonant_fig2_a1_x
  have hR := (hchar {.b1, .x}).mp isResonant_fig2_b1_x
  refine not_isResonant_fig2TargetSet ((hchar fig2TargetSet).mpr fun v γ hγ ↦ ?_)
  rcases circuitWalk_fig2Hom_eq_left_or_right v γ hγ with ⟨hV, -⟩ | ⟨hV, -⟩
  · rw [filter_congr (q := fun w ↦ w.1 ∈ ({.a1, .x} : Finset Fig2Node)) fun ⟨w, hw⟩ _ ↦ by
      rw [hV] at hw; cases w <;> simp [fig2TargetSet, fig2LeftCircuitVerts] at hw ⊢]
    exact hL v γ hγ
  · rw [filter_congr (q := fun w ↦ w.1 ∈ ({.b1, .x} : Finset Fig2Node)) fun ⟨w, hw⟩ _ ↦ by
      rw [hV] at hw; cases w <;> simp [fig2TargetSet, fig2RightCircuitVerts] at hw ⊢]
    exact hR v γ hγ

/-- **Impossibility of a single-circuit characterization of resonant sets.** There exists no
circuit-level predicate `P` (depending only on the induced subdigraph `induceHom Q C` of each
circuit `C = γ.vertices.toFinset` and the restricted subset `{w // w ∈ C | w.1 ∈ U}`) such that
for every finite loopless weakly connected digraph `(V, Q)` with `2 ≤ Fintype.card V` and every
`U : Finset V`, `IsResonant Q U` holds if and only if `P` holds on every circuit of `Q`. -/
theorem no_circuit_only_resonant_characterization :
    ¬ ∃ P : ∀ {W : Type} [Fintype W] [DecidableEq W] (R : W → W → Type)
        [∀ u v, Fintype (R u v)] [∀ u v, DecidableEq (R u v)], Finset W → Prop,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (Q : V → V → Type)
        [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)],
        IsLoopless Q → IsWeaklyConnected Q → 2 ≤ Fintype.card V →
        ∀ U : Finset V,
          (IsResonant Q U ↔
            ∀ (v : V) (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v),
              IsCircuitWalk Q γ →
              P (induceHom Q γ.vertices.toFinset)
                (univ.filter fun w : {z : V // z ∈ γ.vertices.toFinset} ↦ w.1 ∈ U)) := by
  rintro ⟨P, hchar⟩
  exact no_circuit_only_resonant_characterization_on_fig2Hom
    ⟨fun S X ↦ P (induceHom Fig2Hom S) X,
      hchar Fig2Node Fig2Hom isLoopless_fig2Hom isWeaklyConnected_fig2Hom two_le_card_fig2Node⟩
end CircuitClassificationAndCounterexample

end Papers.arxiv_2307_03285
