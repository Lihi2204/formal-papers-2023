module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.PolylineDetour

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 2-Core Pruning and Forest Path Partition for Feedback Edge Kernelization

Formalizes the structural graph decomposition of Section 4 of arXiv:2308.10600 (`main.tex:359-384`):

* **Iterated degree-`≤ 1` pruning** (`twoCoreVerts`): exhaustively deletes vertices of degree at
  most `1`, preserving `HasBRACDrawing G b β` via Observation 1 (`obs:fenleaves`).
* **Special vertex bound** (`card_specialVerts_le`): in any 2-core graph `G'` with nonempty
  feedback edge set `F'`, the special vertices (endpoints of `F'` plus vertices of degree `≥ 3`
  in the forest `T = G' \ F'`) satisfy `|special| ≤ 4 * |F'| - 2`.
* **Forest path partition** (`ForestPathDecomp`, `exists_forestPathDecomp`,
  `ForestPathDecomp.sort`): unique partition of `E(T)` into `ℓ ≤ |special| - 1 ≤ 4 * |F'| - 3`
  edge-disjoint paths whose endpoints lie in `special` and whose interior vertices partition
  `V' \ special`, sorted in nondecreasing order of edge length.

## Main definitions

* `twoCoreStep`, `twoCoreVerts`: one-step and fixed-point 2-core vertex sets.
* `fEndpts`, `specialVerts`: feedback-edge endpoints and special vertices in the forest `T`.
* `ForestPathDecomp`: path partition of a forest `T` relative to a special vertex set `S`.

## Main results

* `hasBRACDrawing_twoCore_iff`: 2-core pruning preserves `HasBRACDrawing`.
* `twoCoreVerts_eq_empty_of_isAcyclic`: every acyclic graph has empty 2-core.
* `card_specialVerts_le`: `|specialVerts G' F'| ≤ 4 * F'.card - 2` when `F'.Nonempty`.
* `exists_forestPathDecomp`: existence of a sorted `ForestPathDecomp` of size `≤ S.card - 1`.
-/

public section

namespace Papers.arxiv_2308_10600

open scoped BigOperators

/-! ### 1. Iterated 2-Core Pruning -/

/-- One round of 2-core pruning: keep vertices of `S` having at least `2` neighbors in `S`. -/
def twoCoreStep {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.filter fun v => 2 ≤ (S.filter (G.Adj v)).card

/-- The 2-core vertex set obtained by iterating `twoCoreStep` `|V|` times. -/
def twoCoreVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (twoCoreStep G)^[Fintype.card V] Finset.univ

/-- Membership characterization for `twoCoreStep`. -/
theorem mem_twoCoreStep_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    v ∈ twoCoreStep G S ↔ v ∈ S ∧ 2 ≤ (S.filter (G.Adj v)).card := by
  simp [twoCoreStep]

/-- Iterative definition of `twoCoreVerts`. -/
theorem twoCoreVerts_eq_iterate {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    twoCoreVerts G = (twoCoreStep G)^[Fintype.card V] Finset.univ := by rfl

/-- `twoCoreStep G S ⊆ S`. -/
theorem twoCoreStep_subset {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    twoCoreStep G S ⊆ S :=
  Finset.filter_subset _ _

/-- `twoCoreStep` is monotone under set inclusion. -/
theorem twoCoreStep_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (h : S ⊆ T) : twoCoreStep G S ⊆ twoCoreStep G T := by
  intro v hv
  simp only [twoCoreStep, Finset.mem_filter] at hv ⊢
  exact ⟨h hv.1, hv.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ h))⟩

private theorem iterate_twoCoreStep_subset {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (n : ℕ) : (twoCoreStep G)^[n] S ⊆ S := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (twoCoreStep_subset G _).trans ih

/-- After `|S|` steps, `twoCoreStep G` reaches a fixed point. -/
theorem twoCoreStep_iterate_fixed {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    twoCoreStep G ((twoCoreStep G)^[S.card] S) = (twoCoreStep G)^[S.card] S := by
  suffices h : ∀ (n : ℕ) (A : Finset V), A.card ≤ n →
      twoCoreStep G ((twoCoreStep G)^[n] A) = (twoCoreStep G)^[n] A from h S.card S le_rfl
  intro n
  induction n with
  | zero =>
    intro A hA
    have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
    subst hAe; simp [twoCoreStep]
  | succ n ih =>
    intro A hA
    by_cases heq : twoCoreStep G A = A
    · have hfix : ∀ m, (twoCoreStep G)^[m] A = A := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, heq]
      rw [hfix, heq]
    · have hlt : (twoCoreStep G A).card < A.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨twoCoreStep_subset G A, heq⟩)
      rw [Function.iterate_succ_apply]
      exact ih (twoCoreStep G A) (by omega)

/-- `twoCoreVerts G` is a fixed point of `twoCoreStep G`. -/
theorem twoCoreStep_twoCoreVerts_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    twoCoreStep G (twoCoreVerts G) = twoCoreVerts G := by
  simpa [twoCoreVerts, Finset.card_univ] using twoCoreStep_iterate_fixed G Finset.univ

/-- Every vertex in `twoCoreVerts G` has degree at least `2` in `G.induce (twoCoreVerts G)`. -/
theorem two_le_degree_twoCore {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : (twoCoreVerts G : Set V)) :
    2 ≤ (G.induce (twoCoreVerts G : Set V)).degree v := by
  classical
  have hv : v.1 ∈ twoCoreStep G (twoCoreVerts G) := by
    rw [twoCoreStep_twoCoreVerts_eq]; exact v.2
  have h2 : 2 ≤ ((twoCoreVerts G).filter (G.Adj v.1)).card := (Finset.mem_filter.mp hv).2
  have hcard : ((twoCoreVerts G).filter (G.Adj v.1)).card =
      (G.induce (twoCoreVerts G : Set V)).degree v := by
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
      exact (Finset.mem_filter.mp hw).2
    · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
    · intro w hw
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
      exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw⟩, Subtype.eta w w.2⟩
  omega

private theorem hasBRACDrawing_iso_push {A B : Type*} [Finite A] [Finite B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (f : GA ≃g GB)
    {b : ℕ} {βB : Sym2 B → Fin 4} :
    HasBRACDrawing GB b βB → HasBRACDrawing GA b (fun x => βB (Sym2.map f x)) := by
  intro hGB
  obtain ⟨D, hD⟩ := (hasBRACDrawing_iff GB b βB).mp hGB
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let D' : PolylineDrawing GA :=
    { vertex := fun a => D.vertex (f a)
      route := fun _ _ h => D.route (f.map_rel_iff.mpr h)
      vertex_injective := D.vertex_injective.comp f.injective
      route_start := fun _ _ h => D.route_start (f.map_rel_iff.mpr h)
      route_finish := fun _ _ h => D.route_finish (f.map_rel_iff.mpr h)
      route_symm := fun _ _ h => D.route_symm (f.map_rel_iff.mpr h)
      route_simple := fun _ _ h => D.route_simple (f.map_rel_iff.mpr h)
      route_noCollinear := fun _ _ h => D.route_noCollinear (f.map_rel_iff.mpr h)
      vertex_notMem_interior := fun _ _ h w =>
        D.vertex_notMem_interior (f.map_rel_iff.mpr h) (f w) }
  refine (hasBRACDrawing_iff GA b _).mpr ⟨D', ?_, ?_, ?_⟩
  · rw [D'.isRAC_iff]
    intro u v u' v' h h' hne i j s t hs ht heq hi hj
    exact (D.isRAC_iff.mp hD.rac) (f.map_rel_iff.mpr h) (f.map_rel_iff.mpr h')
      (fun hm => hne (Sym2.map.injective f.injective hm)) i j s t hs ht heq hi hj
  · intro u v h
    simpa [D'] using hD.edge_le (f.map_rel_iff.mpr h)
  · have htot : D'.totalBends = D.totalBends := by
      rw [D'.totalBends_eq_sum, D.totalBends_eq_sum]
      refine Finset.sum_bij (fun x _ => ⟨Sym2.map f x.1, by
          rcases x with ⟨x, hx⟩; induction x using Sym2.ind with
          | _ u v => exact f.map_rel_iff.mpr hx⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro x₁ _ x₂ _ h
        exact Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val h))
      · intro y _
        rcases y with ⟨y, hy⟩
        induction y using Sym2.ind with
        | _ u v =>
          refine ⟨⟨s(f.symm u, f.symm v), by
            have : GB.Adj (f (f.symm u)) (f (f.symm v)) := by simpa using hy
            exact f.map_rel_iff.mp this⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩
      · intro x _
        rcases x with ⟨x, hx⟩
        induction x using Sym2.ind with
        | _ u v =>
          have h1 : GA.Adj u v := hx
          have h2 : GB.Adj (f u) (f v) := f.map_rel_iff.mpr h1
          change D'.edgeBends ⟨s(u, v), h1⟩ = D.edgeBends ⟨s(f u, f v), h2⟩
          rw [D'.edgeBends_mk h1, D.edgeBends_mk h2]
    exact htot.le.trans hD.total_le

/-- Graph isomorphisms preserve `HasBRACDrawing`. -/
theorem hasBRACDrawing_iso_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {b : ℕ} {β : Sym2 W → Fin 4} :
    HasBRACDrawing G b (fun x => β (Sym2.map e x)) ↔ HasBRACDrawing H b β := by
  constructor
  · intro hG
    have h := hasBRACDrawing_iso_push e.symm hG
    convert h using 1
    funext x; induction x using Sym2.ind with | _ u v => simp
  · exact hasBRACDrawing_iso_push e

/-- Removing a vertex of degree at most `1` from an induced subgraph `G.induce S` preserves
`HasBRACDrawing`. -/
private theorem hasBRACDrawing_induce_erase_iff {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} {β : Sym2 V → Fin 4}
    {S : Finset V} {v : V} (hv : v ∈ S) (hdeg : (S.filter (G.Adj v)).card ≤ 1) :
    HasBRACDrawing (G.induce ((S.erase v : Finset V) : Set V)) b
        (fun e => β (Sym2.map Subtype.val e)) ↔
      HasBRACDrawing (G.induce (S : Set V)) b (fun e => β (Sym2.map Subtype.val e)) := by
  let v' : (S : Set V) := ⟨v, hv⟩
  let eIso : G.induce ((S.erase v : Finset V) : Set V) ≃g
      (G.induce (S : Set V)).induce ({v'}ᶜ : Set (S : Set V)) :=
    { toFun := fun x => ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩, fun h =>
        (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro _ _; rfl }
  have hiso_iff : HasBRACDrawing (G.induce ((S.erase v : Finset V) : Set V)) b
        (fun e => β (Sym2.map Subtype.val e)) ↔
      HasBRACDrawing ((G.induce (S : Set V)).induce ({v'}ᶜ : Set (S : Set V))) b
        (fun e => β (Sym2.map Subtype.val (Sym2.map Subtype.val e))) := by
    have h := hasBRACDrawing_iso_iff eIso (b := b)
      (β := fun e => β (Sym2.map Subtype.val (Sym2.map Subtype.val e)))
    convert h using 2
    funext e; induction e using Sym2.ind with | _ x y => rfl
  rw [hiso_iff]
  by_cases h0 : (S.filter (G.Adj v)).card = 0
  · exact hasBRACDrawing_induce_compl_singleton_iff_of_degree_eq_zero
      (G := G.induce (S : Set V)) (b := b) (β := fun e => β (Sym2.map Subtype.val e)) v'
      (fun w hadj => by
        have hpos : 0 < (S.filter (G.Adj v)).card :=
          Finset.card_pos.mpr ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hadj⟩⟩
        omega)
  · have h1 : (S.filter (G.Adj v)).card = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
    have hu_mem : u ∈ S.filter (G.Adj v) := by rw [hu_eq]; exact Finset.mem_singleton_self u
    have huS : u ∈ S := (Finset.mem_filter.mp hu_mem).1
    exact hasBRACDrawing_induce_compl_singleton_iff_of_degree_eq_one
      (G := G.induce (S : Set V)) (b := b) (β := fun e => β (Sym2.map Subtype.val e)) v' ⟨u, huS⟩
      (fun w => ⟨fun hadj => by
          have hw : w.1 ∈ S.filter (G.Adj v) := Finset.mem_filter.mpr ⟨w.2, hadj⟩
          rw [hu_eq, Finset.mem_singleton] at hw
          exact Subtype.ext hw,
        fun hwu => by subst hwu; exact (Finset.mem_filter.mp hu_mem).2⟩)

/-- One round of `twoCoreStep` preserves `HasBRACDrawing`. -/
private theorem hasBRACDrawing_twoCoreStep_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} {β : Sym2 V → Fin 4} (S : Finset V) :
    HasBRACDrawing (G.induce (twoCoreStep G S : Set V)) b (fun e => β (e.map Subtype.val)) ↔
      HasBRACDrawing (G.induce (S : Set V)) b (fun e => β (e.map Subtype.val)) := by
  classical
  suffices h : ∀ (n : ℕ) (R : Finset V), twoCoreStep G S ⊆ R → R ⊆ S →
      (R \ twoCoreStep G S).card = n →
      (HasBRACDrawing (G.induce (twoCoreStep G S : Set V)) b (fun e => β (e.map Subtype.val)) ↔
        HasBRACDrawing (G.induce (R : Set V)) b (fun e => β (e.map Subtype.val))) from
    h _ S (twoCoreStep_subset G S) Finset.Subset.rfl rfl
  intro n
  induction n with
  | zero =>
    intro R hsub _ hcard
    have heq : R = twoCoreStep G S :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
        hsub
    subst heq; rfl
  | succ n ih =>
    intro R hsub hRS hcard
    have hne : (R \ twoCoreStep G S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hvR, hvnot⟩ := Finset.mem_sdiff.mp hv
    have hdegS : (S.filter (G.Adj v)).card ≤ 1 := by
      have : ¬ 2 ≤ (S.filter (G.Adj v)).card := fun h2 =>
        hvnot (Finset.mem_filter.mpr ⟨hRS hvR, h2⟩)
      omega
    have hdegR : (R.filter (G.Adj v)).card ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hRS)).trans hdegS
    have hsub' : twoCoreStep G S ⊆ R.erase v := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), hsub hx⟩
    have hcard' : (R.erase v \ twoCoreStep G S).card = n := by
      have : R.erase v \ twoCoreStep G S = (R \ twoCoreStep G S).erase v := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hv, hcard]; simp
    exact (ih (R.erase v) hsub' ((Finset.erase_subset v R).trans hRS) hcard').trans
      (hasBRACDrawing_induce_erase_iff hvR hdegR)

/-- Iterated 2-core pruning preserves `HasBRACDrawing G b β` (`main.tex:359`). -/
theorem hasBRACDrawing_twoCore_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} {β : Sym2 V → Fin 4} :
    HasBRACDrawing (G.induce (twoCoreVerts G : Set V)) b (fun e => β (e.map Subtype.val)) ↔
      HasBRACDrawing G b β := by
  have hiter : ∀ n : ℕ,
      HasBRACDrawing (G.induce (((twoCoreStep G)^[n] Finset.univ : Finset V) : Set V)) b
          (fun e => β (e.map Subtype.val)) ↔
        HasBRACDrawing (G.induce ((Finset.univ : Finset V) : Set V)) b
          (fun e => β (e.map Subtype.val)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hasBRACDrawing_twoCoreStep_iff _).trans ih
  have huniv : HasBRACDrawing (G.induce ((Finset.univ : Finset V) : Set V)) b
      (fun e => β (e.map Subtype.val)) ↔ HasBRACDrawing G b β := by
    let eIso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, Finset.mem_univ v⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro _ _; rfl }
    have h := hasBRACDrawing_iso_iff eIso (b := b) (β := β)
    convert h using 2
  exact (hiter (Fintype.card V)).trans huniv

/-! ### 2. Acyclic Edge-Count and Special Vertex Bound -/

/-- Edge-count identity for any finite acyclic graph `T`:
`T.edgeFinset.card + Nat.card T.ConnectedComponent = Fintype.card V`. -/
theorem card_edgeFinset_add_card_cc_of_isAcyclic {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsAcyclic) :
    T.edgeFinset.card + Nat.card T.ConnectedComponent = Fintype.card V := by
  have h := hT.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card (α := V), Set.ncard_eq_toFinset_card' T.edgeSet] at h
  simpa [SimpleGraph.edgeFinset] using h

/-- Every finite acyclic graph has empty 2-core. -/
theorem twoCoreVerts_eq_empty_of_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    twoCoreVerts G = ∅ := by
  classical
  by_contra hne
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let G' := G.induce (twoCoreVerts G : Set V)
  have hG' : G'.IsAcyclic := fun u c hc =>
    hG (c.map (SimpleGraph.Embedding.induce _).toHom) (hc.map Subtype.val_injective)
  have hcc : 1 ≤ Nat.card G'.ConnectedComponent := by
    have : Nonempty G'.ConnectedComponent := ⟨G'.connectedComponentMk ⟨v₀, hv₀⟩⟩
    exact Nat.card_pos
  have hec := card_edgeFinset_add_card_cc_of_isAcyclic hG'
  have hsum : 2 * Fintype.card (twoCoreVerts G : Set V) ≤ ∑ v, G'.degree v := by
    calc 2 * Fintype.card (twoCoreVerts G : Set V)
        = ∑ _v : (twoCoreVerts G : Set V), 2 := by simp [mul_comm]
      _ ≤ ∑ v : (twoCoreVerts G : Set V), G'.degree v :=
          Finset.sum_le_sum fun v _ => two_le_degree_twoCore G v
  have hhand := G'.sum_degrees_eq_twice_card_edges
  omega

/-- Set of endpoints of edges in `F`. -/
def fEndpts {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ F, v ∈ e

/-- Membership characterization for `fEndpts`. -/
theorem mem_fEndpts_iff {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) (v : V) :
    v ∈ fEndpts F ↔ ∃ e ∈ F, v ∈ e := by
  simp [fEndpts]

/-- The set of special vertices of `G'` relative to feedback edge set `F'` (`main.tex:360`):
endpoints of `F'` together with vertices of degree at least `3` in `G'.deleteEdges F'`. -/
def specialVerts {V : Type*} [Fintype V] [DecidableEq V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (F' : Finset (Sym2 V)) : Finset V :=
  fEndpts F' ∪ Finset.univ.filter fun v => 3 ≤ (G'.deleteEdges (F' : Set (Sym2 V))).degree v

/-- Membership characterization for `specialVerts`. -/
theorem mem_specialVerts_iff {V : Type*} [Fintype V] [DecidableEq V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (F' : Finset (Sym2 V)) (v : V) :
    v ∈ specialVerts G' F' ↔
      v ∈ fEndpts F' ∨ 3 ≤ (G'.deleteEdges (F' : Set (Sym2 V))).degree v := by
  simp [specialVerts]

/-- `fEndpts F` has cardinality at most `2 * F.card`. -/
theorem card_fEndpts_le {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) :
    (fEndpts F).card ≤ 2 * F.card := by
  induction F using Finset.induction_on with
  | empty => simp [fEndpts]
  | insert e s he ih =>
    induction e using Sym2.ind with
    | _ u v =>
      have hsub : fEndpts (insert s(u, v) s) ⊆ fEndpts s ∪ {u, v} := by
        intro x hx
        obtain ⟨e', he', hxe'⟩ := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_insert.mp he' with rfl | hs
        · rcases Sym2.mem_iff.mp hxe' with rfl | rfl <;> simp
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', hs, hxe'⟩)
      have h1 : (fEndpts (insert s(u, v) s)).card ≤ (fEndpts s ∪ {u, v}).card :=
        Finset.card_le_card hsub
      have h2 : (fEndpts s ∪ {u, v}).card ≤ (fEndpts s).card + ({u, v} : Finset V).card :=
        Finset.card_union_le _ _
      have h3 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_insert_of_notMem he]; omega

/-- Every non-special vertex in a 2-core graph `G'` has degree exactly `2` in `G' \ F'`. -/
theorem degree_eq_two_of_not_mem_specialVerts {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {F' : Finset (Sym2 V)}
    (hmin : ∀ v : V, 2 ≤ G'.degree v) {v : V} (hv : v ∉ specialVerts G' F') :
    (G'.deleteEdges (F' : Set (Sym2 V))).degree v = 2 := by
  have hnotF : v ∉ fEndpts F' := fun h => hv (Finset.mem_union_left _ h)
  have hnot3 : ¬ 3 ≤ (G'.deleteEdges (F' : Set (Sym2 V))).degree v := fun h =>
    hv (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hdeg_eq : (G'.deleteEdges (F' : Set (Sym2 V))).degree v = G'.degree v := by
    simp only [SimpleGraph.degree]
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, SetLike.mem_coe]
    constructor
    · exact fun h => h.1
    · intro hadj
      refine ⟨hadj, fun hmem => hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(v, w), hmem,
        Sym2.mem_mk_left v w⟩)⟩
  have h2 := hmin v
  omega

/-- Special vertex bound (`main.tex:361-362`): in a 2-core graph `G'` with nonempty feedback edge
set `F'`, `(specialVerts G' F').card ≤ 4 * F'.card - 2`. -/
theorem card_specialVerts_le {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {F' : Finset (Sym2 V)}
    (hmin : ∀ v : V, 2 ≤ G'.degree v) (hF' : IsFeedbackEdgeSet G' (F' : Set (Sym2 V)))
    (hne : F'.Nonempty) :
    (specialVerts G' F').card ≤ 4 * F'.card - 2 := by
  classical
  set T := G'.deleteEdges (F' : Set (Sym2 V))
  set I : Finset V := Finset.univ.filter fun v => T.degree v = 0
  set L : Finset V := Finset.univ.filter fun v => T.degree v = 1
  set D₂ : Finset V := Finset.univ.filter fun v => T.degree v = 2
  set D₃ : Finset V := Finset.univ.filter fun v => 3 ≤ T.degree v
  have hF_pos : 1 ≤ F'.card := Finset.card_pos.mpr hne
  have hf_le : (fEndpts F').card ≤ 2 * F'.card := card_fEndpts_le F'
  by_cases hD3 : D₃ = ∅
  · have hsp : specialVerts G' F' = fEndpts F' := by
      unfold specialVerts; rw [show (Finset.univ.filter fun v => 3 ≤ T.degree v) = ∅ from hD3]
      exact Finset.union_empty _
    rw [hsp]; omega
  · obtain ⟨v₃, hv₃⟩ := Finset.nonempty_iff_ne_empty.mpr hD3
    have hv3_deg : 3 ≤ T.degree v₃ := (Finset.mem_filter.mp hv₃).2
    have hL_sub : L ⊆ fEndpts F' := by
      intro v hv
      have hdeg1 : T.degree v = 1 := (Finset.mem_filter.mp hv).2
      by_contra hnot
      have hdeg_eq : T.degree v = G'.degree v := by
        simp only [SimpleGraph.degree]; congr 1; ext w
        simp only [SimpleGraph.mem_neighborFinset, T, SimpleGraph.deleteEdges_adj, SetLike.mem_coe]
        exact ⟨fun h => h.1, fun hadj => ⟨hadj, fun hm =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(v, w), hm, Sym2.mem_mk_left v w⟩)⟩⟩
      have := hmin v; omega
    have hI_inj : ∀ x ∈ I, ∀ y : V, T.Reachable x y → y = x := by
      intro x hx y hr
      obtain ⟨p⟩ := hr
      cases p with
      | nil => rfl
      | cons hadj _ =>
        have h0 : T.degree x = 0 := (Finset.mem_filter.mp hx).2
        have hpos : 0 < T.degree x :=
          Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset T x _).mpr hadj⟩
        omega
    have hcc_ge : I.card + 1 ≤ Nat.card T.ConnectedComponent := by
      let f : Finset V := insert v₃ I
      have hv3_notI : v₃ ∉ I := fun h => by
        have := (Finset.mem_filter.mp h).2; omega
      have hcard_f : f.card = I.card + 1 := Finset.card_insert_of_notMem hv3_notI
      have hf_inj : Set.InjOn T.connectedComponentMk (f : Set V) := by
        intro x hx y hy hxy
        have hr : T.Reachable x y := SimpleGraph.ConnectedComponent.exact hxy
        simp only [Finset.mem_coe, f, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · rfl
        · exact hI_inj y hyI x hr.symm
        · exact (hI_inj x hxI y hr).symm
        · exact (hI_inj x hxI y hr).symm
      let _ : Fintype T.ConnectedComponent := Fintype.ofFinite _
      rw [← hcard_f, ← Finset.card_image_of_injOn hf_inj, Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    have hcard_part : Fintype.card V = I.card + L.card + D₂.card + D₃.card := by
      have hdisj : (I ∪ L ∪ D₂ ∪ D₃ : Finset V) = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true, I, L, D₂, D₃,
          Finset.mem_filter, true_and]; omega
      rw [← Finset.card_univ, ← hdisj, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, I, L, D₂, Finset.mem_filter] at hx1 hx2; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, I, L, D₂, D₃, Finset.mem_filter] at hx1 hx2; omega
    have hsum_deg : ∑ v : V, T.degree v = L.card + 2 * D₂.card + ∑ v ∈ D₃, T.degree v := by
      have hdisj : (I ∪ L ∪ D₂ ∪ D₃ : Finset V) = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true, I, L, D₂, D₃,
          Finset.mem_filter, true_and]; omega
      rw [← hdisj, Finset.sum_union, Finset.sum_union, Finset.sum_union]
      · have hI0 : ∑ v ∈ I, T.degree v = 0 :=
          Finset.sum_eq_zero fun v hv => (Finset.mem_filter.mp hv).2
        have hL1 : ∑ v ∈ L, T.degree v = L.card := by
          calc ∑ v ∈ L, T.degree v = ∑ _v ∈ L, 1 :=
                Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
            _ = L.card := by simp
        have hD2 : ∑ v ∈ D₂, T.degree v = 2 * D₂.card := by
          calc ∑ v ∈ D₂, T.degree v = ∑ _v ∈ D₂, 2 :=
                Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
            _ = 2 * D₂.card := by simp [mul_comm]
        rw [hI0, hL1, hD2, zero_add]
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, I, L, D₂, Finset.mem_filter] at hx1 hx2; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, I, L, D₂, D₃, Finset.mem_filter] at hx1 hx2; omega
    have hD3_sum : 3 * D₃.card ≤ ∑ v ∈ D₃, T.degree v := by
      calc 3 * D₃.card = ∑ _v ∈ D₃, 3 := by simp [mul_comm]
        _ ≤ ∑ v ∈ D₃, T.degree v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    have hhand := T.sum_degrees_eq_twice_card_edges
    have hec : T.edgeFinset.card + Nat.card T.ConnectedComponent = Fintype.card V :=
      card_edgeFinset_add_card_cc_of_isAcyclic ((isFeedbackEdgeSet_iff _ _).mp hF').2
    have hL_le : L.card ≤ (fEndpts F').card := Finset.card_le_card hL_sub
    have hsp_le : (specialVerts G' F').card ≤ (fEndpts F').card + D₃.card :=
      Finset.card_union_le _ _
    omega

/-! ### 3. Forest Path Partition -/

/-- A path partition of a forest `T` relative to a set of special vertices `S` (`main.tex:366-370`):
`numPaths` pairwise edge-disjoint simple paths in `T` whose endpoints lie in `S`, whose interior
vertices partition `Sᶜ`, and whose endpoint pairs form an acyclic skeleton of size `≤ |S| - 1`. -/
structure ForestPathDecomp {V : Type*} [Fintype V] (T : SimpleGraph V) (S : Finset V) where
  /-- Number of paths `ℓ` in the partition. -/
  numPaths : ℕ
  /-- Edge length `p_i ≥ 1` of path `i`. -/
  len : Fin numPaths → ℕ
  /-- Every path has length at least `1`. -/
  len_pos : ∀ i, 1 ≤ len i
  /-- Vertex sequence of path `i`. -/
  verts : ∀ i, Fin (len i + 1) → V
  /-- First vertex of each path lies in `S`. -/
  start_mem : ∀ i, verts i 0 ∈ S
  /-- Last vertex of each path lies in `S`. -/
  end_mem : ∀ i, verts i (Fin.last (len i)) ∈ S
  /-- Endpoints of each path are distinct. -/
  start_ne_end : ∀ i, verts i 0 ≠ verts i (Fin.last (len i))
  /-- Interior vertices of each path lie outside `S`. -/
  interior_not_mem : ∀ i (k : Fin (len i + 1)), 0 < k.val → k.val < len i → verts i k ∉ S
  /-- Consecutive vertices on each path are adjacent in `T`. -/
  step_adj : ∀ i (k : Fin (len i)), T.Adj (verts i k.castSucc) (verts i k.succ)
  /-- Interior vertices are pairwise distinct across all paths and positions. -/
  interior_inj : ∀ i₁ i₂ (k₁ : Fin (len i₁ + 1)) (k₂ : Fin (len i₂ + 1)),
    0 < k₁.val → k₁.val < len i₁ → 0 < k₂.val → k₂.val < len i₂ →
    verts i₁ k₁ = verts i₂ k₂ → i₁ = i₂ ∧ k₁.val = k₂.val
  /-- Every non-special vertex appears as an interior vertex of some path. -/
  interior_surj : ∀ v, v ∉ S →
    ∃ (i : Fin numPaths) (k : Fin (len i + 1)), 0 < k.val ∧ k.val < len i ∧ verts i k = v
  /-- Edges across all paths and steps are pairwise distinct. -/
  edge_inj : ∀ i₁ i₂ (k₁ : Fin (len i₁)) (k₂ : Fin (len i₂)),
    s(verts i₁ k₁.castSucc, verts i₁ k₁.succ) = s(verts i₂ k₂.castSucc, verts i₂ k₂.succ) →
    i₁ = i₂ ∧ k₁.val = k₂.val
  /-- Every edge of `T` belongs to some path. -/
  edge_surj : ∀ e ∈ T.edgeSet, ∃ (i : Fin numPaths) (k : Fin (len i)),
    s(verts i k.castSucc, verts i k.succ) = e
  /-- Distinct paths have distinct endpoint pairs. -/
  ends_inj : ∀ i₁ i₂,
    s(verts i₁ 0, verts i₁ (Fin.last (len i₁))) = s(verts i₂ 0, verts i₂ (Fin.last (len i₂))) →
    i₁ = i₂
  /-- Path count bound when `S` is nonempty: `numPaths ≤ S.card - 1`. -/
  numPaths_le : S.Nonempty → numPaths ≤ S.card - 1
  /-- Empty special set yields zero paths. -/
  numPaths_eq_zero : S = ∅ → numPaths = 0

/-- Permuting the path indices of a `ForestPathDecomp` yields a `ForestPathDecomp`. -/
def ForestPathDecomp.reindex {V : Type*} [Fintype V] {T : SimpleGraph V} {S : Finset V}
    (D : ForestPathDecomp T S) (σ : Equiv.Perm (Fin D.numPaths)) : ForestPathDecomp T S where
  numPaths := D.numPaths
  len i := D.len (σ i)
  len_pos i := D.len_pos (σ i)
  verts i := D.verts (σ i)
  start_mem i := D.start_mem (σ i)
  end_mem i := D.end_mem (σ i)
  start_ne_end i := D.start_ne_end (σ i)
  interior_not_mem i := D.interior_not_mem (σ i)
  step_adj i := D.step_adj (σ i)
  interior_inj i₁ i₂ k₁ k₂ h1 h2 h3 h4 heq := by
    obtain ⟨hi, hk⟩ := D.interior_inj (σ i₁) (σ i₂) k₁ k₂ h1 h2 h3 h4 heq
    exact ⟨σ.injective hi, hk⟩
  interior_surj v hv := by
    obtain ⟨i, k, h1, h2, h3⟩ := D.interior_surj v hv
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact ⟨j, k, h1, h2, h3⟩
  edge_inj i₁ i₂ k₁ k₂ heq := by
    obtain ⟨hi, hk⟩ := D.edge_inj (σ i₁) (σ i₂) k₁ k₂ heq
    exact ⟨σ.injective hi, hk⟩
  edge_surj e he := by
    obtain ⟨i, k, hk⟩ := D.edge_surj e he
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact ⟨j, k, hk⟩
  ends_inj i₁ i₂ heq := σ.injective (D.ends_inj (σ i₁) (σ i₂) heq)
  numPaths_le := D.numPaths_le
  numPaths_eq_zero := D.numPaths_eq_zero

/-- Sort a `ForestPathDecomp` in nondecreasing order of path length (`main.tex:382`). -/
noncomputable def ForestPathDecomp.sort {V : Type*} [Fintype V] {T : SimpleGraph V} {S : Finset V}
    (D : ForestPathDecomp T S) : ForestPathDecomp T S :=
  D.reindex (Tuple.sort D.len)

/-- `D.sort.numPaths = D.numPaths`. -/
theorem ForestPathDecomp.sort_numPaths {V : Type*} [Fintype V] {T : SimpleGraph V} {S : Finset V}
    (D : ForestPathDecomp T S) : D.sort.numPaths = D.numPaths := by rfl

/-- `D.sort.len` is monotone nondecreasing. -/
theorem ForestPathDecomp.monotone_sort_len {V : Type*} [Fintype V] {T : SimpleGraph V}
    {S : Finset V} (D : ForestPathDecomp T S) : Monotone D.sort.len :=
  Tuple.monotone_sort D.len

/-- Clean direct proof that adding one edge `s(a, b)` between distinct components of an acyclic
graph `T₀` keeps it acyclic. -/
private theorem isAcyclic_sup_single_edge {W : Type*} {T₀ : SimpleGraph W}
    (hT₀ : T₀.IsAcyclic) {a b : W} (hnot : ¬ T₀.Reachable a b) :
    (T₀ ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsAcyclic := by
  set T' := T₀ ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hwalk0 : ∀ {x y : W} (w : T'.Walk x y), (∀ e ∈ w.edges, e ≠ s(a, b)) →
      ∃ w₀ : T₀.Walk x y, w₀.support = w.support ∧ w₀.edges = w.edges := by
    intro x y w hw
    induction w with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | @cons x z y hadj tail ih =>
      have hne' : s(x, z) ≠ s(a, b) := hw _ (by simp)
      have hadj0 : T₀.Adj x z := by
        rcases hadj with h0 | ⟨hm', _⟩
        · exact h0
        · exact absurd hm' hne'
      obtain ⟨w₀, hsup, hed⟩ := ih fun e he => hw e (List.mem_cons_of_mem _ he)
      exact ⟨.cons hadj0 w₀, by simp [hsup], by simp [hed]⟩
  have hsplit : ∀ {x y : W} (w : T'.Walk x y), w.edges.Nodup → s(a, b) ∈ w.edges →
      (T₀.Reachable x a ∧ T₀.Reachable b y) ∨ (T₀.Reachable x b ∧ T₀.Reachable a y) := by
    intro x y w hnd hm
    induction w with
    | nil => simp at hm
    | @cons x z y hadj tail ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, List.nodup_cons] at hm hnd
      rcases hm with hxz | htail
      · obtain ⟨t₀, _, _⟩ := hwalk0 tail (fun e he heq => by
          have : s(x, z) = e := hxz.symm.trans heq.symm
          exact hnd.1 (this ▸ he))
        rcases Sym2.eq_iff.mp hxz.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨SimpleGraph.Reachable.refl _, ⟨t₀⟩⟩
        · exact Or.inr ⟨SimpleGraph.Reachable.refl _, ⟨t₀⟩⟩
      · have hne' : s(x, z) ≠ s(a, b) := fun heq => hnd.1 (heq ▸ htail)
        have hadj0 : T₀.Adj x z := by
          rcases hadj with h0 | ⟨hm', _⟩
          · exact h0
          · exact absurd hm' hne'
        rcases ih hnd.2 htail with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(SimpleGraph.Adj.reachable hadj0).trans h1, h2⟩
        · exact Or.inr ⟨(SimpleGraph.Adj.reachable hadj0).trans h1, h2⟩
  intro u c hc
  by_cases hmem : s(a, b) ∈ c.edges
  · rcases hsplit c hc.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (h1.symm.trans h2.symm)
    · exact hnot (h2.trans h1)
  · obtain ⟨c₀, hsup, hed⟩ := hwalk0 c (fun e he heq => hmem (heq ▸ he))
    have hc₀ : c₀.IsCycle :=
      { edges_nodup := by rw [hed]; exact hc.edges_nodup
        ne_nil := fun hnil => by
          have : c.edges = [] := by rw [← hed, hnil]; rfl
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ => simp at this
        support_nodup := by rw [hsup]; exact hc.support_nodup }
    exact hT₀ c₀ hc₀

/-- Every finite forest `T` with special vertex set `S` satisfying `∀ v ∉ S, T.degree v = 2`
admits a `ForestPathDecomp T S` (`main.tex:366-373`). -/
theorem exists_forestPathDecomp.{u} {V : Type u} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (S : Finset V) (hdeg2 : ∀ v, v ∉ S → T.degree v = 2) :
    Nonempty (ForestPathDecomp T S) := by
  classical
  suffices h : ∀ (n : ℕ) {U : Type u} [Fintype U] [DecidableEq U]
      (T : SimpleGraph U) [DecidableRel T.Adj], T.IsAcyclic →
      ∀ (S : Finset U), (∀ v, v ∉ S → T.degree v = 2) → (Finset.univ \ S).card = n →
      Nonempty (ForestPathDecomp T S) from h (Finset.univ \ S).card T hT S hdeg2 rfl
  intro n
  induction n with
  | zero =>
    intro U _ _ T _ hT S _ hcard
    have hSuniv : S = Finset.univ := by
      have hem : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hcard
      exact Finset.Subset.antisymm (Finset.subset_univ S) (Finset.sdiff_eq_empty_iff_subset.mp hem)
    let E := T.edgeFinset.equivFin
    let pick : Fin T.edgeFinset.card → U × U := fun i =>
      let e := (E.symm i).1
      (Quot.out e).1 |> fun a => (a, (Quot.out e).2)
    have hpick_eq : ∀ i, s((pick i).1, (pick i).2) = (E.symm i).1 := fun i => by
      dsimp only [pick]
      exact Quot.out_eq (E.symm i).1
    have hpick_adj : ∀ i, T.Adj (pick i).1 (pick i).2 := fun i => by
      have hm : (E.symm i).1 ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (E.symm i).2
      rw [← hpick_eq i] at hm; exact hm
    refine ⟨{
      numPaths := T.edgeFinset.card
      len := fun _ => 1
      len_pos := fun _ => le_rfl
      verts := fun i k => if k.val = 0 then (pick i).1 else (pick i).2
      start_mem := fun _ => by rw [hSuniv]; exact Finset.mem_univ _
      end_mem := fun _ => by rw [hSuniv]; exact Finset.mem_univ _
      start_ne_end := fun i => by simp only [Fin.val_zero, Fin.val_last, ↓reduceIte, one_ne_zero]
                                  exact (hpick_adj i).ne
      interior_not_mem := fun _ k hk0 hk1 => by omega
      step_adj := fun i k => by
        have hk0 : k.val = 0 := by omega
        simp [Fin.val_castSucc, Fin.val_succ, hpick_adj i]
      interior_inj := fun _ _ k₁ _ hk10 hk11 => by omega
      interior_surj := fun v hv => absurd (by rw [hSuniv]; exact Finset.mem_univ v) hv
      edge_inj := fun i₁ i₂ k₁ k₂ heq => by
        have hk1 : k₁.val = 0 := by omega
        have hk2 : k₂.val = 0 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hk1, hk2, ↓reduceIte, zero_add, one_ne_zero]
          at heq
        rw [hpick_eq i₁, hpick_eq i₂] at heq
        exact ⟨E.symm.injective (Subtype.ext heq), hk1.trans hk2.symm⟩
      edge_surj := fun e he => by
        let i := E ⟨e, SimpleGraph.mem_edgeFinset.mpr he⟩
        refine ⟨i, ⟨0, by omega⟩, ?_⟩
        simp only [Fin.val_castSucc, Fin.val_succ, ↓reduceIte, zero_add, one_ne_zero]
        rw [hpick_eq i]; simp [i]
      ends_inj := fun i₁ i₂ heq => by
        simp only [Fin.val_zero, Fin.val_last, ↓reduceIte, one_ne_zero] at heq
        rw [hpick_eq i₁, hpick_eq i₂] at heq
        exact E.symm.injective (Subtype.ext heq)
      numPaths_le := fun hSne => by
        obtain ⟨u₀, _⟩ := hSne
        have : Nonempty T.ConnectedComponent := ⟨T.connectedComponentMk u₀⟩
        have hcc : 1 ≤ Nat.card T.ConnectedComponent := Nat.card_pos
        have hec := card_edgeFinset_add_card_cc_of_isAcyclic hT
        rw [hSuniv, Finset.card_univ]; omega
      numPaths_eq_zero := fun hSe => by
        have : IsEmpty U := ⟨fun u => by
          have : u ∈ S := by rw [hSuniv]; exact Finset.mem_univ u
          rw [hSe] at this; exact Finset.notMem_empty u this⟩
        exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    }⟩
  | succ n ih =>
    intro U _ _ T _ hT S hdeg2 hcard
    have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw_mem⟩ := hne
    have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hw_mem).2
    have hw_deg : T.degree w = 2 := hdeg2 w hw_notS
    obtain ⟨a, b, hab, hnbr_eq⟩ := Finset.card_eq_two.mp hw_deg
    have hwa : T.Adj w a := (SimpleGraph.mem_neighborFinset T w a).mp (by rw [hnbr_eq]; simp)
    have hwb : T.Adj w b := (SimpleGraph.mem_neighborFinset T w b).mp (by rw [hnbr_eq]; simp)
    have haw : a ≠ w := hwa.ne.symm
    have hbw : b ≠ w := hwb.ne.symm
    have hnab : ¬ T.Adj a b := by
      intro hadj
      let c : T.Walk w w := .cons hwa (.cons hadj (.cons hwb.symm .nil))
      have hc : c.IsCycle :=
        { edges_nodup := by
            simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, Sym2.eq_iff]
            tauto
          ne_nil := by simp [c]
          support_nodup := by
            simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              List.nodup_nil, and_true]
            tauto }
      exact hT c hc
    let W := (({w}ᶜ : Set U) : Type u)
    let a' : W := ⟨a, haw⟩
    let b' : W := ⟨b, hbw⟩
    let T₀ : SimpleGraph W := T.induce ({w}ᶜ : Set U)
    have hT₀ : T₀.IsAcyclic := fun u c hc =>
      hT (c.map (SimpleGraph.Embedding.induce _).toHom) (hc.map Subtype.val_injective)
    have hnot_reach : ¬ T₀.Reachable a' b' := by
      rintro ⟨p⟩
      let q := p.toPath
      have hq_path : q.1.IsPath := q.2
      let qU : T.Walk a b :=
        (q.1.map (SimpleGraph.Embedding.induce ({w}ᶜ : Set U)).toHom).copy rfl rfl
      have hqU_sup : qU.support = q.1.support.map Subtype.val :=
        (SimpleGraph.Walk.support_copy _ _ _).trans (SimpleGraph.Walk.support_map _ _)
      have hqU_path : qU.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, hqU_sup]
        exact hq_path.support_nodup.map Subtype.val_injective
      have hw_not_sup : w ∉ qU.support := by
        rw [hqU_sup, List.mem_map]
        rintro ⟨x, _, hxw⟩; exact x.2 hxw
      let c : T.Walk w w := .cons hwa (qU.concat hwb.symm)
      have hc : c.IsCycle :=
        { edges_nodup := by
            have hq_nd : qU.edges.Nodup := hqU_path.edges_nodup
            have hno_w : ∀ e ∈ qU.edges, w ∉ e := by
              intro e he hwe
              induction e using Sym2.ind with
              | _ x y =>
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact hw_not_sup (qU.fst_mem_support_of_mem_edges he)
                · exact hw_not_sup (qU.snd_mem_support_of_mem_edges he)
            simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
              List.concat_eq_append, List.nodup_cons, List.mem_append, List.mem_singleton,
              List.nodup_append]
            refine ⟨?_, hq_nd, by simp, fun e₁ he₁ e₂ he₂ heq => ?_⟩
            · rintro (hm | heq)
              · exact hno_w _ hm (Sym2.mem_mk_left w a)
              · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
                · exact hbw rfl
                · exact hab h2
            · subst he₂; subst heq
              exact hno_w _ he₁ (Sym2.mem_mk_right b w)
          ne_nil := by simp [c]
          support_nodup := by
            simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
              List.tail_cons]
            have hnd : qU.support.Nodup := hqU_path.support_nodup
            rw [List.nodup_append]
            exact ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy => by
              rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hw_not_sup hx⟩ }
      exact hT c hc
    let T' : SimpleGraph W := T₀ ⊔ SimpleGraph.fromEdgeSet {s(a', b')}
    have hT' : T'.IsAcyclic := isAcyclic_sup_single_edge hT₀ hnot_reach
    let S' : Finset W := Finset.univ.filter fun x => x.1 ∈ S
    have hcardS' : S'.card = S.card := by
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, fun h => hw_notS (h ▸ hv)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    have hcard_compl : (Finset.univ \ S').card = n := by
      have hW_card : Fintype.card W + 1 = Fintype.card U := by
        have h1 := Fintype.card_subtype_compl (fun u : U => u = w)
        have h2 : Fintype.card {u : U // u = w} = 1 := Fintype.card_unique
        have h3 : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨w⟩
        change Fintype.card {u : U // ¬ u = w} + 1 = Fintype.card U
        omega
      have h1 : (Finset.univ \ S').card + S'.card = Fintype.card W := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      have h2 : (Finset.univ \ S).card + S.card = Fintype.card U := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      omega
    have hdeg2' : ∀ x : W, x ∉ S' → T'.degree x = 2 := by
      intro x hx
      have hx_notS : x.1 ∉ S := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hdeg_x : T.degree x.1 = 2 := hdeg2 x.1 hx_notS
      have hT'_adj : ∀ y : W, T'.Adj x y ↔ T.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a, b) := by
        intro y
        constructor
        · rintro (h | ⟨heq, _⟩)
          · exact Or.inl h
          · right
            have hsym : s(x, y) = s(a', b') := Set.mem_singleton_iff.mp heq
            rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, Sym2.eq_swap]
        · rintro (h | heq)
          · exact Or.inl h
          · right
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hx1 : x = a' := Subtype.ext h1
              have hy2 : y = b' := Subtype.ext h2
              exact ⟨Set.mem_singleton_iff.mpr (by rw [hx1, hy2]),
                fun hxy => hab (h1 ▸ h2 ▸ congrArg Subtype.val hxy)⟩
            · have hx1 : x = b' := Subtype.ext h1
              have hy2 : y = a' := Subtype.ext h2
              exact ⟨Set.mem_singleton_iff.mpr (by rw [hx1, hy2, Sym2.eq_swap]),
                fun hxy => hab (h1 ▸ h2 ▸ (congrArg Subtype.val hxy).symm)⟩
      by_cases hxa : x = a'
      · subst hxa
        have hcard_eq : (T'.neighborFinset a').card = (T.neighborFinset a).card := by
          refine Finset.card_bij (fun y _ => if y = b' then w else y.1) ?_ ?_ ?_
          · intro y hy
            rw [SimpleGraph.mem_neighborFinset, hT'_adj] at hy
            rw [SimpleGraph.mem_neighborFinset]
            split_ifs with hyb
            · exact hwa.symm
            · rcases hy with h | heq
              · exact h
              · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact absurd (Subtype.ext h2) hyb
                · exact absurd h1 hab
          · intro y₁ _ y₂ _ heq
            split_ifs at heq with h1 h2
            · exact h1.trans h2.symm
            · exact absurd heq.symm y₂.2
            · exact absurd heq y₁.2
            · exact Subtype.ext heq
          · intro u hu
            rw [SimpleGraph.mem_neighborFinset] at hu
            by_cases huw : u = w
            · refine ⟨b', ?_, by simp [huw]⟩
              rw [SimpleGraph.mem_neighborFinset, hT'_adj]; exact Or.inr rfl
            · have hub : u ≠ b := fun h => hnab (h ▸ hu)
              have hne_b' : (⟨u, huw⟩ : W) ≠ b' := fun h => hub (congrArg Subtype.val h)
              refine ⟨⟨u, huw⟩, ?_, by simp [hne_b']⟩
              rw [SimpleGraph.mem_neighborFinset, hT'_adj]; exact Or.inl hu
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg_x ⊢
        exact hcard_eq.trans hdeg_x
      · by_cases hxb : x = b'
        · subst hxb
          have hcard_eq : (T'.neighborFinset b').card = (T.neighborFinset b).card := by
            refine Finset.card_bij (fun y _ => if y = a' then w else y.1) ?_ ?_ ?_
            · intro y hy
              rw [SimpleGraph.mem_neighborFinset, hT'_adj] at hy
              rw [SimpleGraph.mem_neighborFinset]
              split_ifs with hya
              · exact hwb.symm
              · rcases hy with h | heq
                · exact h
                · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact absurd h1.symm hab
                  · exact absurd (Subtype.ext h2) hya
            · intro y₁ _ y₂ _ heq
              split_ifs at heq with h1 h2
              · exact h1.trans h2.symm
              · exact absurd heq.symm y₂.2
              · exact absurd heq y₁.2
              · exact Subtype.ext heq
            · intro u hu
              rw [SimpleGraph.mem_neighborFinset] at hu
              by_cases huw : u = w
              · refine ⟨a', ?_, by simp [huw]⟩
                rw [SimpleGraph.mem_neighborFinset, hT'_adj]; exact Or.inr (Sym2.eq_swap)
              · have hua : u ≠ a := fun h => hnab (h ▸ hu.symm)
                have hne_a' : (⟨u, huw⟩ : W) ≠ a' := fun h => hua (congrArg Subtype.val h)
                refine ⟨⟨u, huw⟩, ?_, by simp [hne_a']⟩
                rw [SimpleGraph.mem_neighborFinset, hT'_adj]; exact Or.inl hu
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg_x ⊢
          exact hcard_eq.trans hdeg_x
        · have hx_ne_a : x.1 ≠ a := fun h => hxa (Subtype.ext h)
          have hx_ne_b : x.1 ≠ b := fun h => hxb (Subtype.ext h)
          have hnw : ¬ T.Adj x.1 w := by
            intro hadj
            have hmem : x.1 ∈ T.neighborFinset w :=
              (SimpleGraph.mem_neighborFinset T w x.1).mpr hadj.symm
            rw [hnbr_eq] at hmem
            rcases Finset.mem_insert.mp hmem with h | h
            · exact hx_ne_a h
            · exact hx_ne_b (Finset.mem_singleton.mp h)
          have hcard_eq : (T'.neighborFinset x).card = (T.neighborFinset x.1).card := by
            refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
            · intro y hy
              rw [SimpleGraph.mem_neighborFinset, hT'_adj] at hy
              rw [SimpleGraph.mem_neighborFinset]
              rcases hy with h | heq
              · exact h
              · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1 hx_ne_a
                · exact absurd h1 hx_ne_b
            · intro u hu
              rw [SimpleGraph.mem_neighborFinset] at hu
              have huw : u ≠ w := fun h => hnw (h ▸ hu)
              refine ⟨⟨u, huw⟩, ?_, rfl⟩
              rw [SimpleGraph.mem_neighborFinset, hT'_adj]; exact Or.inl hu
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg_x ⊢
          exact hcard_eq.trans hdeg_x
    obtain ⟨D'⟩ := ih T' hT' S' hdeg2' hcard_compl
    have hab_edge : s(a', b') ∈ T'.edgeSet :=
      Or.inr ⟨rfl, fun h => hab (congrArg Subtype.val h)⟩
    obtain ⟨i₀, k₀, hik₀⟩ := D'.edge_surj s(a', b') hab_edge
    let hlen_fn : Fin D'.numPaths → ℕ := fun i => if i = i₀ then D'.len i + 1 else D'.len i
    let newVerts : ∀ i, Fin (hlen_fn i + 1) → U := fun i r =>
      if hi : i = i₀ then
        if hle : r.val ≤ k₀.val then (D'.verts i₀ ⟨r.val, by omega⟩).1
        else if r.val = k₀.val + 1 then w
        else (D'.verts i₀ ⟨r.val - 1, by
          have hr := r.isLt; simp only [hlen_fn, hi, ↓reduceIte] at hr; omega⟩).1
      else (D'.verts i ⟨r.val, by
        have hr := r.isLt; simp only [hlen_fn, hi, ↓reduceIte] at hr; exact hr⟩).1
    have hverts_0 : ∀ i, newVerts i 0 = (D'.verts i 0).1 := by
      intro i; by_cases hi : i = i₀
      · subst hi; simp [newVerts]
      · simp [newVerts, hi]
    have hverts_last : ∀ i, newVerts i (Fin.last (hlen_fn i)) =
        (D'.verts i (Fin.last (D'.len i))).1 := by
      intro i; dsimp only [newVerts]; split_ifs with hi hle heq
      · exfalso; simp only [Fin.val_last, hlen_fn, hi, ↓reduceIte] at hle; omega
      · exfalso; simp only [Fin.val_last, hlen_fn, hi, ↓reduceIte] at heq; omega
      · subst hi; exact congrArg (fun k => (D'.verts i k).1) (Fin.ext (by simp [hlen_fn]))
      · exact congrArg (fun k => (D'.verts i k).1) (Fin.ext (by simp [hlen_fn, hi]))
    have hstep_T : ∀ i (k : Fin (D'.len i)), (i ≠ i₀ ∨ k.val ≠ k₀.val) →
        T.Adj (D'.verts i k.castSucc).1 (D'.verts i k.succ).1 := by
      intro i k hne
      have hadj' := D'.step_adj i k
      rcases hadj' with h0 | ⟨hm', _⟩
      · exact h0
      · exfalso
        have heq : s(D'.verts i k.castSucc, D'.verts i k.succ) =
            s(D'.verts i₀ k₀.castSucc, D'.verts i₀ k₀.succ) := hm'.trans hik₀.symm
        obtain ⟨hi, hk⟩ := D'.edge_inj i i₀ k k₀ heq
        rcases hne with h1 | h2
        · exact h1 hi
        · exact h2 hk
    have hik0_adj_w : T.Adj (D'.verts i₀ k₀.castSucc).1 w ∧ T.Adj w (D'.verts i₀ k₀.succ).1 := by
      rcases Sym2.eq_iff.mp hik₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨hwa.symm, hwb⟩
      · rw [h1, h2]; exact ⟨hwb.symm, hwa⟩
    have hverts_ne_w : ∀ i (r : Fin (hlen_fn i + 1)),
        newVerts i r = w ↔ i = i₀ ∧ r.val = k₀.val + 1 := by
      intro i r
      dsimp only [newVerts]
      constructor
      · intro h
        split_ifs at h with hi hle heq
        · exact absurd h (D'.verts i₀ _).2
        · exact ⟨hi, heq⟩
        · exact absurd h (D'.verts i₀ _).2
        · exact absurd h (D'.verts i _).2
      · rintro ⟨hi, hr⟩
        simp [hi, hr]
    refine ⟨{
      numPaths := D'.numPaths
      len := hlen_fn
      len_pos := fun i => by dsimp only [hlen_fn]; split_ifs <;> have := D'.len_pos i <;> omega
      verts := newVerts
      start_mem := fun i => by rw [hverts_0]; exact (Finset.mem_filter.mp (D'.start_mem i)).2
      end_mem := fun i => by rw [hverts_last]; exact (Finset.mem_filter.mp (D'.end_mem i)).2
      start_ne_end := fun i => by
        rw [hverts_0, hverts_last]; exact fun h => D'.start_ne_end i (Subtype.ext h)
      interior_not_mem := fun i r hr0 hrl => by
        by_cases hi : i = i₀
        · subst hi
          simp only [hlen_fn, ↓reduceIte] at hrl
          dsimp only [newVerts]; simp only [↓reduceDIte]
          by_cases hle : r.val ≤ k₀.val
          · simp only [hle, ↓reduceDIte]
            intro hmem
            exact D'.interior_not_mem i ⟨r.val, by omega⟩ hr0 (by simp; omega)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          · simp only [hle, ↓reduceDIte]
            by_cases heq : r.val = k₀.val + 1
            · simp only [heq, ↓reduceIte]; exact hw_notS
            · simp only [heq, ↓reduceIte]
              intro hmem
              exact D'.interior_not_mem i ⟨r.val - 1, by omega⟩ (by simp; omega) (by simp; omega)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        · simp only [hlen_fn, hi, ↓reduceIte] at hrl
          dsimp only [newVerts]; simp only [hi, ↓reduceDIte]
          intro hmem
          exact D'.interior_not_mem i ⟨r.val, by omega⟩ hr0 hrl
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      step_adj := fun i r => by
        by_cases hi : i = i₀
        · subst hi
          have hr_lt : r.val < D'.len i + 1 := by simpa [hlen_fn] using r.isLt
          rcases lt_trichotomy r.val k₀.val with hlt | heq | hgt
          · have h1 : newVerts i r.castSucc = (D'.verts i ⟨r.val, by omega⟩).1 := by
              simp [newVerts, hlt.le]
            have h2 : newVerts i r.succ = (D'.verts i ⟨r.val + 1, by omega⟩).1 := by
              simp [newVerts, Nat.succ_le_of_lt hlt]
            rw [h1, h2]
            exact hstep_T i ⟨r.val, by omega⟩ (Or.inr (by simp; omega))
          · have h1 : newVerts i r.castSucc = (D'.verts i k₀.castSucc).1 := by
              simp only [newVerts, ↓reduceDIte, Fin.val_castSucc, heq, le_rfl]; rfl
            have h2 : newVerts i r.succ = w := by simp [newVerts, heq]
            rw [h1, h2]; exact hik0_adj_w.1
          · by_cases h1eq : r.val = k₀.val + 1
            · have h1 : newVerts i r.castSucc = w := by simp [newVerts, h1eq]
              have h2 : newVerts i r.succ = (D'.verts i k₀.succ).1 := by
                have hnl : ¬ r.val + 1 ≤ k₀.val := by omega
                have hne1 : r.val + 1 ≠ k₀.val + 1 := by omega
                simp only [newVerts, ↓reduceDIte, Fin.val_succ, hnl, hne1, ↓reduceIte]
                exact congrArg (fun k => (D'.verts i k).1) (Fin.ext (by simp [h1eq]))
              rw [h1, h2]; exact hik0_adj_w.2
            · have h1 : newVerts i r.castSucc = (D'.verts i ⟨r.val - 1, by omega⟩).1 := by
                have hnl : ¬ r.val ≤ k₀.val := by omega
                simp [newVerts, hnl, h1eq]
              have h2 : newVerts i r.succ = (D'.verts i ⟨r.val, by omega⟩).1 := by
                have hnl : ¬ r.val + 1 ≤ k₀.val := by omega
                have hne1 : r.val + 1 ≠ k₀.val + 1 := by omega
                simp only [newVerts, ↓reduceDIte, Fin.val_succ, hnl, hne1, ↓reduceIte]
                exact congrArg (fun k => (D'.verts i k).1) (Fin.ext (by simp))
              rw [h1, h2]
              have hr1 : r.val - 1 + 1 = r.val := by omega
              have hstep := hstep_T i ⟨r.val - 1, by omega⟩ (Or.inr (by simp; omega))
              have h2eq : (D'.verts i ⟨r.val, by omega⟩).1 =
                  (D'.verts i (⟨r.val - 1, by omega⟩ : Fin (D'.len i)).succ).1 :=
                congrArg (fun k => (D'.verts i k).1) (Fin.ext (by simp [hr1]))
              rw [h2eq]; exact hstep
        · have h1 : newVerts i r.castSucc = (D'.verts i ⟨r.val, by
              have := r.isLt; simp only [hlen_fn, hi, ↓reduceIte] at this; omega⟩).1 := by
            simp [newVerts, hi]
          have h2 : newVerts i r.succ = (D'.verts i ⟨r.val + 1, by
              have := r.isLt; simp only [hlen_fn, hi, ↓reduceIte] at this; omega⟩).1 := by
            simp [newVerts, hi]
          rw [h1, h2]
          exact hstep_T i ⟨r.val, by
            have := r.isLt; simp only [hlen_fn, hi, ↓reduceIte] at this; exact this⟩ (Or.inl hi)
      interior_inj := fun i₁ i₂ r₁ r₂ hr10 hr1l hr20 hr2l heq => by
        by_cases hw1 : newVerts i₁ r₁ = w
        · have hw2 : newVerts i₂ r₂ = w := heq.symm.trans hw1
          obtain ⟨hi1, hr1⟩ := (hverts_ne_w i₁ r₁).mp hw1
          obtain ⟨hi2, hr2⟩ := (hverts_ne_w i₂ r₂).mp hw2
          exact ⟨hi1.trans hi2.symm, hr1.trans hr2.symm⟩
        · have hw2 : newVerts i₂ r₂ ≠ w := fun h => hw1 (heq.trans h)
          have hback : ∀ i (r : Fin (hlen_fn i + 1)), 0 < r.val → r.val < hlen_fn i →
              newVerts i r ≠ w →
              ∃ k : Fin (D'.len i + 1), 0 < k.val ∧ k.val < D'.len i ∧
                newVerts i r = (D'.verts i k).1 ∧
                (if i = i₀ ∧ k₀.val < r.val then r.val = k.val + 1 else r.val = k.val) := by
            intro i r h0 hl hnw
            by_cases hi : i = i₀
            · subst hi
              simp only [hlen_fn, ↓reduceIte] at hl
              have hne1 : r.val ≠ k₀.val + 1 := fun h => hnw ((hverts_ne_w i r).mpr ⟨rfl, h⟩)
              by_cases hle : r.val ≤ k₀.val
              · refine ⟨⟨r.val, by omega⟩, h0, by simp; omega, by simp [newVerts, hle], ?_⟩
                simp [show ¬ k₀.val < r.val by omega]
              · refine ⟨⟨r.val - 1, by omega⟩, by simp; omega, by simp; omega,
                  by simp [newVerts, hle, hne1], ?_⟩
                simp [show k₀.val < r.val by omega]; omega
            · simp only [hlen_fn, hi, ↓reduceIte] at hl
              refine ⟨⟨r.val, by omega⟩, h0, hl, by simp [newVerts, hi], by simp [hi]⟩
          obtain ⟨k₁, hk10, hk1l, he1, hm1⟩ := hback i₁ r₁ hr10 hr1l hw1
          obtain ⟨k₂, hk20, hk2l, he2, hm2⟩ := hback i₂ r₂ hr20 hr2l hw2
          obtain ⟨hi, hk⟩ := D'.interior_inj i₁ i₂ k₁ k₂ hk10 hk1l hk20 hk2l
            (Subtype.ext (he1.symm.trans (heq.trans he2)))
          refine ⟨hi, ?_⟩
          subst hi
          by_cases hi0 : i₁ = i₀
          · subst hi0
            have hne1 : r₁.val ≠ k₀.val + 1 := fun h => hw1 ((hverts_ne_w i₁ r₁).mpr ⟨rfl, h⟩)
            have hne2 : r₂.val ≠ k₀.val + 1 := fun h => hw2 ((hverts_ne_w i₁ r₂).mpr ⟨rfl, h⟩)
            by_cases h1 : k₀.val < r₁.val <;> by_cases h2 : k₀.val < r₂.val <;>
              simp only [true_and, h1, h2, ↓reduceIte] at hm1 hm2 <;> omega
          · simp only [hi0, false_and, ↓reduceIte] at hm1 hm2; omega
      interior_surj := fun v hv => by
        by_cases hvw : v = w
        · subst hvw
          refine ⟨i₀, ⟨k₀.val + 1, by simp [hlen_fn]⟩, by simp,
            by simp [hlen_fn], ?_⟩
          exact (hverts_ne_w _ _).mpr ⟨rfl, rfl⟩
        · have hvS' : (⟨v, hvw⟩ : W) ∉ S' := fun h => hv (Finset.mem_filter.mp h).2
          obtain ⟨i, k, hk0, hkl, hkv⟩ := D'.interior_surj ⟨v, hvw⟩ hvS'
          by_cases hi : i = i₀
          · subst hi
            by_cases hle : k.val ≤ k₀.val
            · refine ⟨i, ⟨k.val, by simp [hlen_fn]⟩, hk0, by simp [hlen_fn]; omega, ?_⟩
              simp [newVerts, hle, hkv]
            · refine ⟨i, ⟨k.val + 1, by simp [hlen_fn]; omega⟩, by simp,
                by simp only [hlen_fn, ↓reduceIte]; omega, ?_⟩
              have hnl : ¬ k.val + 1 ≤ k₀.val := by omega
              have hne0 : k.val ≠ k₀.val := by omega
              simp [newVerts, hnl, hne0, hkv]
          · refine ⟨i, ⟨k.val, by simp [hlen_fn, hi]; omega⟩, hk0,
              by simp only [hlen_fn, hi, ↓reduceIte]; exact hkl, ?_⟩
            simp [newVerts, hi, hkv]
      edge_inj := fun i₁ i₂ r₁ r₂ heq => by
        have hw_edge : ∀ i (r : Fin (hlen_fn i)),
            w ∈ s(newVerts i r.castSucc, newVerts i r.succ) ↔
              i = i₀ ∧ (r.val = k₀.val ∨ r.val = k₀.val + 1) := by
          intro i r
          rw [Sym2.mem_iff, eq_comm (a := w), eq_comm (a := w), hverts_ne_w, hverts_ne_w]
          simp only [Fin.val_castSucc, Fin.val_succ]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, Or.inr h2⟩
            · exact ⟨h1, Or.inl (by omega)⟩
          · rintro ⟨h1, h2 | h2⟩
            · exact Or.inr ⟨h1, by omega⟩
            · exact Or.inl ⟨h1, h2⟩
        by_cases hw1 : w ∈ s(newVerts i₁ r₁.castSucc, newVerts i₁ r₁.succ)
        · have hw2 : w ∈ s(newVerts i₂ r₂.castSucc, newVerts i₂ r₂.succ) := heq ▸ hw1
          obtain ⟨hi1, hr1⟩ := (hw_edge i₁ r₁).mp hw1
          obtain ⟨hi2, hr2⟩ := (hw_edge i₂ r₂).mp hw2
          subst hi1; subst hi2
          refine ⟨rfl, ?_⟩
          rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
          · omega
          · exfalso
            have e1 : s(newVerts i₂ r₁.castSucc, newVerts i₂ r₁.succ) =
                s((D'.verts i₂ k₀.castSucc).1, w) := by
              have ha1 : newVerts i₂ r₁.castSucc = (D'.verts i₂ k₀.castSucc).1 := by
                simp only [newVerts, ↓reduceDIte, Fin.val_castSucc, h1, le_rfl]; rfl
              have hb1 : newVerts i₂ r₁.succ = w :=
                (hverts_ne_w _ _).mpr ⟨rfl, by simp [h1]⟩
              rw [ha1, hb1]
            have e2 : s(newVerts i₂ r₂.castSucc, newVerts i₂ r₂.succ) =
                s(w, (D'.verts i₂ k₀.succ).1) := by
              have ha2 : newVerts i₂ r₂.castSucc = w :=
                (hverts_ne_w _ _).mpr ⟨rfl, by simp [h2]⟩
              have hb2 : newVerts i₂ r₂.succ = (D'.verts i₂ k₀.succ).1 := by
                have hnl : ¬ r₂.val + 1 ≤ k₀.val := by omega
                have hne1 : r₂.val + 1 ≠ k₀.val + 1 := by omega
                simp only [newVerts, ↓reduceDIte, Fin.val_succ, hnl, hne1, ↓reduceIte]
                exact congrArg (fun k => (D'.verts i₂ k).1) (Fin.ext (by simp [h2]))
              rw [ha2, hb2]
            rw [e1, e2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact (D'.verts i₂ k₀.castSucc).2 h
            · exact (D'.step_adj i₂ k₀).ne (Subtype.ext h)
          · exfalso
            have e1 : s(newVerts i₂ r₁.castSucc, newVerts i₂ r₁.succ) =
                s(w, (D'.verts i₂ k₀.succ).1) := by
              have ha1 : newVerts i₂ r₁.castSucc = w :=
                (hverts_ne_w _ _).mpr ⟨rfl, by simp [h1]⟩
              have hb1 : newVerts i₂ r₁.succ = (D'.verts i₂ k₀.succ).1 := by
                have hnl : ¬ r₁.val + 1 ≤ k₀.val := by omega
                have hne1 : r₁.val + 1 ≠ k₀.val + 1 := by omega
                simp only [newVerts, ↓reduceDIte, Fin.val_succ, hnl, hne1, ↓reduceIte]
                exact congrArg (fun k => (D'.verts i₂ k).1) (Fin.ext (by simp [h1]))
              rw [ha1, hb1]
            have e2 : s(newVerts i₂ r₂.castSucc, newVerts i₂ r₂.succ) =
                s((D'.verts i₂ k₀.castSucc).1, w) := by
              have ha2 : newVerts i₂ r₂.castSucc = (D'.verts i₂ k₀.castSucc).1 := by
                simp only [newVerts, ↓reduceDIte, Fin.val_castSucc, h2, le_rfl]; rfl
              have hb2 : newVerts i₂ r₂.succ = w :=
                (hverts_ne_w _ _).mpr ⟨rfl, by simp [h2]⟩
              rw [ha2, hb2]
            rw [e1, e2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact (D'.verts i₂ k₀.castSucc).2 h.symm
            · exact (D'.step_adj i₂ k₀).ne (Subtype.ext h.symm)
          · omega
        · have hw2 : w ∉ s(newVerts i₂ r₂.castSucc, newVerts i₂ r₂.succ) := fun h => hw1 (heq ▸ h)
          have hback_e : ∀ i (r : Fin (hlen_fn i)),
              w ∉ s(newVerts i r.castSucc, newVerts i r.succ) →
              ∃ k : Fin (D'.len i),
                s(newVerts i r.castSucc, newVerts i r.succ) =
                  Sym2.map Subtype.val s(D'.verts i k.castSucc, D'.verts i k.succ) ∧
                (if i = i₀ ∧ k₀.val + 1 < r.val then r.val = k.val + 1 else r.val = k.val) := by
            intro i r hnw
            by_cases hi : i = i₀
            · subst hi
              have hnr : r.val ≠ k₀.val ∧ r.val ≠ k₀.val + 1 :=
                ⟨fun h => hnw ((hw_edge i r).mpr ⟨rfl, Or.inl h⟩),
                 fun h => hnw ((hw_edge i r).mpr ⟨rfl, Or.inr h⟩)⟩
              have hr_lt : r.val < D'.len i + 1 := by simpa [hlen_fn] using r.isLt
              by_cases hlt : r.val < k₀.val
              · refine ⟨⟨r.val, by omega⟩, ?_, by simp [show ¬ k₀.val + 1 < r.val by omega]⟩
                simp [newVerts, hlt.le, Nat.succ_le_of_lt hlt]
              · have hgt : k₀.val + 1 < r.val := by omega
                refine ⟨⟨r.val - 1, by omega⟩, ?_, by simp [hgt]; omega⟩
                have hnl1 : ¬ r.val ≤ k₀.val := by omega
                have hne1 : r.val ≠ k₀.val + 1 := by omega
                have hnl2 : ¬ r.val + 1 ≤ k₀.val := by omega
                have hne2 : r.val + 1 ≠ k₀.val + 1 := by omega
                have hr1 : r.val - 1 + 1 = r.val := by omega
                have ha' : newVerts i r.castSucc =
                    (D'.verts i (⟨r.val - 1, by omega⟩ : Fin (D'.len i)).castSucc).1 := by
                  simp [newVerts, hnl1, hne1]
                have hb' : newVerts i r.succ =
                    (D'.verts i (⟨r.val - 1, by omega⟩ : Fin (D'.len i)).succ).1 := by
                  simp only [newVerts, ↓reduceDIte, Fin.val_succ, hnl2, hne2, ↓reduceIte]
                  exact congrArg (fun k => (D'.verts i k).1) (Fin.ext (by simp [hr1]))
                rw [ha', hb']; rfl
            · have hr_lt : r.val < D'.len i := by simpa [hlen_fn, hi] using r.isLt
              refine ⟨⟨r.val, hr_lt⟩, ?_, by simp [hi]⟩
              simp [newVerts, hi]
          obtain ⟨k₁, he1, hm1⟩ := hback_e i₁ r₁ hw1
          obtain ⟨k₂, he2, hm2⟩ := hback_e i₂ r₂ hw2
          have hsym_eq : s(D'.verts i₁ k₁.castSucc, D'.verts i₁ k₁.succ) =
              s(D'.verts i₂ k₂.castSucc, D'.verts i₂ k₂.succ) :=
            Sym2.map.injective Subtype.val_injective (he1.symm.trans (heq.trans he2))
          obtain ⟨hi, hk⟩ := D'.edge_inj i₁ i₂ k₁ k₂ hsym_eq
          refine ⟨hi, ?_⟩
          subst hi
          by_cases hi0 : i₁ = i₀
          · subst hi0
            have hnr1 : r₁.val ≠ k₀.val ∧ r₁.val ≠ k₀.val + 1 :=
              ⟨fun h => hw1 ((hw_edge i₁ r₁).mpr ⟨rfl, Or.inl h⟩),
               fun h => hw1 ((hw_edge i₁ r₁).mpr ⟨rfl, Or.inr h⟩)⟩
            have hnr2 : r₂.val ≠ k₀.val ∧ r₂.val ≠ k₀.val + 1 :=
              ⟨fun h => hw2 ((hw_edge i₁ r₂).mpr ⟨rfl, Or.inl h⟩),
               fun h => hw2 ((hw_edge i₁ r₂).mpr ⟨rfl, Or.inr h⟩)⟩
            by_cases h1 : k₀.val + 1 < r₁.val <;> by_cases h2 : k₀.val + 1 < r₂.val <;>
              simp only [true_and, h1, h2, ↓reduceIte] at hm1 hm2 <;> omega
          · simp only [hi0, false_and, ↓reduceIte] at hm1 hm2; omega
      edge_surj := fun e he => by
        induction e using Sym2.ind with
        | _ u v =>
          have huv : T.Adj u v := he
          by_cases hwu : u = w
          · rw [hwu] at huv ⊢
            have hv_mem : v ∈ T.neighborFinset w :=
              (SimpleGraph.mem_neighborFinset T w v).mpr huv
            rw [hnbr_eq] at hv_mem
            have hv_ab : v = a ∨ v = b := by simpa using hv_mem
            have h12 : (D'.verts i₀ k₀.castSucc).1 = v ∨ (D'.verts i₀ k₀.succ).1 = v := by
              rcases Sym2.eq_iff.mp hik₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases hv_ab with rfl | rfl
                · exact Or.inl (by rw [h1])
                · exact Or.inr (by rw [h2])
              · rcases hv_ab with rfl | rfl
                · exact Or.inr (by rw [h2])
                · exact Or.inl (by rw [h1])
            rcases h12 with h1 | h2
            · let rk : Fin (hlen_fn i₀) := ⟨k₀.val, by simp [hlen_fn]⟩
              refine ⟨i₀, rk, ?_⟩
              have ha : newVerts i₀ rk.castSucc = v := by
                simp only [newVerts, rk, ↓reduceDIte, Fin.val_castSucc, le_rfl]; exact h1
              have hb : newVerts i₀ rk.succ = w := (hverts_ne_w _ _).mpr ⟨rfl, by simp [rk]⟩
              rw [ha, hb, Sym2.eq_swap]
            · let rk : Fin (hlen_fn i₀) := ⟨k₀.val + 1, by simp [hlen_fn]⟩
              refine ⟨i₀, rk, ?_⟩
              have ha : newVerts i₀ rk.castSucc = w := (hverts_ne_w _ _).mpr ⟨rfl, by simp [rk]⟩
              have hb : newVerts i₀ rk.succ = v := by
                have hnl : ¬ k₀.val + 1 + 1 ≤ k₀.val := by omega
                have hne1 : k₀.val + 1 + 1 ≠ k₀.val + 1 := by omega
                simp only [newVerts, rk, ↓reduceDIte, Fin.val_succ, hnl, hne1, ↓reduceIte]
                exact (congrArg (fun x => (D'.verts i₀ x).1) (Fin.ext (by simp))).trans h2
              rw [ha, hb]
          · by_cases hwv : v = w
            · rw [hwv] at huv ⊢
              have hu_mem : u ∈ T.neighborFinset w :=
                (SimpleGraph.mem_neighborFinset T w u).mpr huv.symm
              rw [hnbr_eq] at hu_mem
              have hu_ab : u = a ∨ u = b := by simpa using hu_mem
              have h12 : (D'.verts i₀ k₀.castSucc).1 = u ∨ (D'.verts i₀ k₀.succ).1 = u := by
                rcases Sym2.eq_iff.mp hik₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hu_ab with rfl | rfl
                  · exact Or.inl (by rw [h1])
                  · exact Or.inr (by rw [h2])
                · rcases hu_ab with rfl | rfl
                  · exact Or.inr (by rw [h2])
                  · exact Or.inl (by rw [h1])
              rcases h12 with h1 | h2
              · let rk : Fin (hlen_fn i₀) := ⟨k₀.val, by simp [hlen_fn]⟩
                refine ⟨i₀, rk, ?_⟩
                have ha : newVerts i₀ rk.castSucc = u := by
                  simp only [newVerts, rk, ↓reduceDIte, Fin.val_castSucc, le_rfl]; exact h1
                have hb : newVerts i₀ rk.succ = w := (hverts_ne_w _ _).mpr ⟨rfl, by simp [rk]⟩
                rw [ha, hb]
              · let rk : Fin (hlen_fn i₀) := ⟨k₀.val + 1, by simp [hlen_fn]⟩
                refine ⟨i₀, rk, ?_⟩
                have ha : newVerts i₀ rk.castSucc = w := (hverts_ne_w _ _).mpr ⟨rfl, by simp [rk]⟩
                have hb : newVerts i₀ rk.succ = u := by
                  have hnl : ¬ k₀.val + 1 + 1 ≤ k₀.val := by omega
                  have hne1 : k₀.val + 1 + 1 ≠ k₀.val + 1 := by omega
                  simp only [newVerts, rk, ↓reduceDIte, Fin.val_succ, hnl, hne1, ↓reduceIte]
                  exact (congrArg (fun x => (D'.verts i₀ x).1) (Fin.ext (by simp))).trans h2
                rw [ha, hb, Sym2.eq_swap]
            · have he' : s(⟨u, hwu⟩, ⟨v, hwv⟩) ∈ T'.edgeSet := Or.inl huv
              obtain ⟨i, k, hk⟩ := D'.edge_surj _ he'
              have hne_ik : i ≠ i₀ ∨ k.val ≠ k₀.val := by
                by_contra hnot; push Not at hnot
                obtain ⟨rfl, hkv⟩ := hnot
                have : k = k₀ := Fin.ext hkv
                subst this
                have : s(⟨u, hwu⟩, ⟨v, hwv⟩) = s(a', b') := hk.symm.trans hik₀
                rcases Sym2.eq_iff.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have h1' : u = a := congrArg Subtype.val h1
                  have h2' : v = b := congrArg Subtype.val h2
                  exact hnab (h1' ▸ h2' ▸ huv)
                · have h1' : u = b := congrArg Subtype.val h1
                  have h2' : v = a := congrArg Subtype.val h2
                  exact hnab (h1' ▸ h2' ▸ huv.symm)
              by_cases hi : i = i₀
              · subst hi
                have hkne : k.val ≠ k₀.val := hne_ik.resolve_left (not_not.mpr rfl)
                rcases lt_or_gt_of_ne hkne with hlt | hgt
                · let rk : Fin (hlen_fn i) := ⟨k.val, by simp [hlen_fn]⟩
                  refine ⟨i, rk, ?_⟩
                  have h1 : newVerts i rk.castSucc = (D'.verts i k.castSucc).1 := by
                    simp only [newVerts, rk, ↓reduceDIte, Fin.val_castSucc, hlt.le]; rfl
                  have h2 : newVerts i rk.succ = (D'.verts i k.succ).1 := by
                    simp only [newVerts, rk, ↓reduceDIte, Fin.val_succ, Nat.succ_le_of_lt hlt]; rfl
                  rw [h1, h2]; simpa using congrArg (Sym2.map Subtype.val) hk
                · let rk : Fin (hlen_fn i) := ⟨k.val + 1, by simp [hlen_fn]⟩
                  refine ⟨i, rk, ?_⟩
                  have hnl1 : ¬ k.val + 1 ≤ k₀.val := by omega
                  have hne1 : k.val + 1 ≠ k₀.val + 1 := by omega
                  have hnl2 : ¬ k.val + 1 + 1 ≤ k₀.val := by omega
                  have hne2 : k.val + 1 + 1 ≠ k₀.val + 1 := by omega
                  have h1 : newVerts i rk.castSucc = (D'.verts i k.castSucc).1 := by
                    simp only [newVerts, rk, ↓reduceDIte, Fin.val_castSucc, hnl1, hne1, ↓reduceIte]
                    exact congrArg (fun x => (D'.verts i x).1) (Fin.ext (by simp))
                  have h2 : newVerts i rk.succ = (D'.verts i k.succ).1 := by
                    simp only [newVerts, rk, ↓reduceDIte, Fin.val_succ, hnl2, hne2, ↓reduceIte]
                    exact congrArg (fun x => (D'.verts i x).1) (Fin.ext (by simp))
                  rw [h1, h2]; simpa using congrArg (Sym2.map Subtype.val) hk
              · let rk : Fin (hlen_fn i) := ⟨k.val, by simp [hlen_fn, hi]⟩
                refine ⟨i, rk, ?_⟩
                have h1 : newVerts i rk.castSucc = (D'.verts i k.castSucc).1 := by
                  simp only [newVerts, rk, hi, ↓reduceDIte]; rfl
                have h2 : newVerts i rk.succ = (D'.verts i k.succ).1 := by
                  simp only [newVerts, rk, hi, ↓reduceDIte]; rfl
                rw [h1, h2]; simpa using congrArg (Sym2.map Subtype.val) hk
      ends_inj := fun i₁ i₂ heq => by
        rw [hverts_0, hverts_last, hverts_0, hverts_last] at heq
        exact D'.ends_inj i₁ i₂ (Sym2.map.injective Subtype.val_injective (by simpa using heq))
      numPaths_le := fun hSne => by
        obtain ⟨s₀, hs₀⟩ := hSne
        have hS'ne : S'.Nonempty :=
          ⟨⟨s₀, fun h => hw_notS (h ▸ hs₀)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
        rw [← hcardS']; exact D'.numPaths_le hS'ne
      numPaths_eq_zero := fun hSe => by
        have hS'e : S' = ∅ := Finset.card_eq_zero.mp (hcardS'.trans (by rw [hSe]; rfl))
        exact D'.numPaths_eq_zero hS'e
    }⟩

/-- Restricting a `b`-bend `β`-restricted RAC drawing of `G` to any induced subgraph `G.induce S`
preserves `HasBRACDrawing`. -/
theorem hasBRACDrawing_induce {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {b : ℕ} {β : Sym2 V → Fin 4} (h : HasBRACDrawing G b β) :
    HasBRACDrawing (G.induce S) b (fun e => β (Sym2.map Subtype.val e)) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite S
  obtain ⟨D, hD⟩ := (hasBRACDrawing_iff G b β).mp h
  let D' : PolylineDrawing (G.induce S) :=
    { vertex := fun v => D.vertex v.1
      route := fun _ _ hadj => D.route hadj
      vertex_injective := fun _ _ heq => Subtype.ext (D.vertex_injective heq)
      route_start := fun _ _ hadj => D.route_start hadj
      route_finish := fun _ _ hadj => D.route_finish hadj
      route_symm := fun _ _ hadj => D.route_symm hadj
      route_simple := fun _ _ hadj => D.route_simple hadj
      route_noCollinear := fun _ _ hadj => D.route_noCollinear hadj
      vertex_notMem_interior := fun _ _ hadj w => D.vertex_notMem_interior hadj w.1 }
  refine (hasBRACDrawing_iff (G.induce S) b _).mpr ⟨D', ?_, ?_, ?_⟩
  · rw [D'.isRAC_iff]
    intro u v u' v' h1 h2 hne i j s t hs ht heq hi hj
    exact (D.isRAC_iff.mp hD.rac) h1 h2
      (fun hm => hne (Sym2.map.injective Subtype.val_injective hm)) i j s t hs ht heq hi hj
  · intro u v hadj; exact hD.edge_le hadj
  · have htot : D'.totalBends ≤ D.totalBends := by
      rw [D'.totalBends_eq_sum, D.totalBends_eq_sum]
      let f : (G.induce S).edgeSet → G.edgeSet := fun e =>
        ⟨Sym2.map Subtype.val e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v => exact he⟩
      have hf_inj : Function.Injective f := fun e₁ e₂ h =>
        Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
      have hval : ∀ e : (G.induce S).edgeSet, D'.edgeBends e = D.edgeBends (f e) := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have h1 : (G.induce S).Adj u v := he
          have h2 : G.Adj u.1 v.1 := he
          change D'.edgeBends ⟨s(u, v), h1⟩ = D.edgeBends ⟨s(u.1, v.1), h2⟩
          rw [D'.edgeBends_mk h1, D.edgeBends_mk h2]
          rfl
      calc ∑ e : (G.induce S).edgeSet, D'.edgeBends e
          = ∑ e : (G.induce S).edgeSet, D.edgeBends (f e) := Finset.sum_congr rfl fun e _ => hval e
        _ = ∑ e ∈ Finset.univ.image f, D.edgeBends e :=
            (Finset.sum_image fun _ _ _ _ h => hf_inj h).symm
        _ ≤ ∑ e : G.edgeSet, D.edgeBends e :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact htot.trans hD.total_le

end Papers.arxiv_2308_10600
