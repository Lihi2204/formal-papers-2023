module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import Papers.arxiv_2308_13342.ChipFiringDigraph

/-!
# Undirected Dollar Game and Symmetric Bidirection

Formalizes the undirected dollar-game chip-firing model on finite connected loopless multigraphs,
its symmetric bidirection equivalence with Eulerian digraph chip firing, equivalence with
once-per-vertex firing criticality, existence and uniqueness of a critical state per zero-sum
Laplacian coset, and canonical group isomorphisms between `CriticalGraphGroup` and
`GraphZeroSumCokernel`, `GraphCriticalGroup`, and `DigraphCriticalGroup (bidirectGraph G)` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.13342».graphAdjMatrix`, `Papers.«arxiv-2308.13342».GraphChipState`,
  `Papers.«arxiv-2308.13342».CanFireGraphVertex`, `Papers.«arxiv-2308.13342».fireGraphVertex`,
  `Papers.«arxiv-2308.13342».fireGraphState`, `Papers.«arxiv-2308.13342».ValidGraphFiring`.
- `Papers.«arxiv-2308.13342».bidirectGraph`,
  `Papers.«arxiv-2308.13342».isEulerianDigraph_bidirectGraph`,
  `Papers.«arxiv-2308.13342».isStronglyConnectedDigraph_bidirectGraph`,
  `Papers.«arxiv-2308.13342».digraphLaplacian_bidirectGraph`.
- `Papers.«arxiv-2308.13342».IsCriticalGraphState`,
  `Papers.«arxiv-2308.13342».IsOnceFiringCriticalGraphState`,
  `Papers.«arxiv-2308.13342».isCriticalGraphState_iff_onceFiring`,
  `Papers.«arxiv-2308.13342».existsUnique_criticalGraphState_mod_rowSpan`,
  `Papers.«arxiv-2308.13342».existsUnique_criticalGraphState_in_coset`,
  `Papers.«arxiv-2308.13342».CriticalGraphGroup`,
  `Papers.«arxiv-2308.13342».criticalGraphGroupEquivZeroSumCokernel`,
  `Papers.«arxiv-2308.13342».criticalGraphGroupEquivReducedCokernel`,
  `Papers.«arxiv-2308.13342».criticalGraphGroupEquivDigraphCriticalGroup`.

## Source correspondence

- Merino, Moffatt, and Noble, *The critical group of a combinatorial map*
  (`arXiv:2308.13342v2`), Section 8 (`\label{sec:chip}`), undirected dollar-game critical-state
  theorem (`\label{ajkw}`).
-/

public section

namespace Papers.arxiv_2308_13342

open Matrix
open scoped Graph

/-! ### Undirected Dollar Game & Symmetric Bidirection -/

section UndirectedDollarGame

variable {α β : Type*}

/-- Undirected adjacency matrix `Θ(G)` counting edges linking `v` and `u`. -/
noncomputable def graphAdjMatrix (G : Graph α β) : Matrix V(G) V(G) ℤ :=
  Matrix.of fun v u ↦ ({e : β | G.IsLink e v.1 u.1}.ncard : ℤ)

/-- Entrywise formula for `graphAdjMatrix`. -/
@[simp, grind =] theorem graphAdjMatrix_apply (G : Graph α β) (v u : V(G)) :
    graphAdjMatrix G v u = ({e : β | G.IsLink e v.1 u.1}.ncard : ℤ) := by rfl

/-- Diagonal entries of `graphAdjMatrix G` vanish when `G` is loopless. -/
theorem graphAdjMatrix_self_of_loopless (G : Graph α β) [G.Loopless] (v : V(G)) :
    graphAdjMatrix G v v = 0 := by
  have hemp : {e : β | G.IsLink e v.1 v.1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he ↦ G.not_isLoopAt e v.1 (G.isLink_self_iff.mp he)
  rw [graphAdjMatrix_apply, hemp, Set.ncard_empty, Nat.cast_zero]

/-- Dollar-game chip-firing state on an undirected multigraph `G` with distinguished vertex `q`. -/
abbrev GraphChipState (G : Graph α β) [Fintype V(G)] (q : V(G)) : Type _ :=
  DollarGameState V(G) q

/-- Legal firing condition on `GraphChipState G q`: `v ≠ q` fires when `deg(v) ≤ s(v)`, and `q`
fires iff no other vertex can fire. -/
def CanFireGraphVertex [DecidableEq α] (G : Graph α β) [Fintype V(G)] (q : V(G))
    (s : GraphChipState G q) (v : V(G)) : Prop :=
  if v = q then ∀ u : V(G), u ≠ q → s.val u < (G.degree u.1 : ℤ) else (G.degree v.1 : ℤ) ≤ s.val v

/-- Definitional characterization of `CanFireGraphVertex`. -/
@[simp, grind =] theorem canFireGraphVertex_iff [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    (q : V(G)) (s : GraphChipState G q) (v : V(G)) :
    CanFireGraphVertex G q s v ↔
      if v = q then ∀ u : V(G), u ≠ q → s.val u < (G.degree u.1 : ℤ)
      else (G.degree v.1 : ℤ) ≤ s.val v := by rfl

/-- Configuration obtained by firing vertex `v` in the undirected dollar game on `G`. -/
noncomputable def fireGraphVertex [DecidableEq α] (G : Graph α β) (s : V(G) → ℤ) (v : V(G)) :
    V(G) → ℤ :=
  fun u ↦ if u = v then s u - (G.degree u.1 : ℤ) else s u + graphAdjMatrix G v u

/-- Entrywise formula for `fireGraphVertex`. -/
@[simp, grind =] theorem fireGraphVertex_apply [DecidableEq α] (G : Graph α β) (s : V(G) → ℤ)
    (v u : V(G)) :
    fireGraphVertex G s v u =
      if u = v then s u - (G.degree u.1 : ℤ) else s u + graphAdjMatrix G v u := by rfl

private noncomputable def edgeEndpoints (G : Graph α β) (e : E(G)) : V(G) × V(G) :=
  let h := (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec
  (⟨_, h.left_mem⟩, ⟨_, h.right_mem⟩)

private theorem edgeEndpoints_isLink (G : Graph α β) (e : E(G)) :
    G.IsLink e.1 (edgeEndpoints G e).1.1 (edgeEndpoints G e).2.1 :=
  (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec

/-- Symmetric bidirection of an undirected multigraph `G`, replacing each `e ∈ E(G)` by two
oppositely oriented directed edges `(e, true)` and `(e, false)`. -/
noncomputable def bidirectGraph (G : Graph α β) : DirectedMultigraph V(G) (E(G) × Bool) where
  src eb := if eb.2 then (edgeEndpoints G eb.1).1 else (edgeEndpoints G eb.1).2
  tgt eb := if eb.2 then (edgeEndpoints G eb.1).2 else (edgeEndpoints G eb.1).1

private theorem bidirectGraph_outEdges_inj [DecidableEq α] (G : Graph α β) [Fintype E(G)]
    [G.Loopless] {v : V(G)} {a b : E(G) × Bool} (ha : a ∈ (bidirectGraph G).outEdges v)
    (hb : b ∈ (bidirectGraph G).outEdges v) (heq : a.1 = b.1) : a = b := by
  rw [(bidirectGraph G).mem_outEdges] at ha hb
  have hneq : (edgeEndpoints G a.1).1 ≠ (edgeEndpoints G a.1).2 := fun h ↦
    G.not_isLoopAt a.1.1 _
      (G.isLink_self_iff.mp (congrArg Subtype.val h ▸ edgeEndpoints_isLink G a.1))
  rcases a with ⟨ea, _ | _⟩ <;> rcases b with ⟨eb, _ | _⟩ <;> simp only at heq <;> subst heq <;>
    simp only [bidirectGraph] at ha hb
  · rfl
  · exact False.elim (hneq (hb.trans ha.symm))
  · exact False.elim (hneq (ha.trans hb.symm))
  · rfl

/-- The symmetric bidirection of any finite-edge undirected multigraph is Eulerian. -/
theorem isEulerianDigraph_bidirectGraph [DecidableEq α] (G : Graph α β) [Fintype E(G)] :
    IsEulerianDigraph (bidirectGraph G) := (isEulerianDigraph_iff (bidirectGraph G)).mpr fun v ↦ by
  rw [(bidirectGraph G).indeg_def, (bidirectGraph G).outdeg_def]
  refine Finset.card_bij (fun eb _ ↦ (eb.1, !eb.2)) (fun eb heb ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Bool.not_inj (Prod.mk.inj h).2))
    (fun eb heb ↦ ⟨(eb.1, !eb.2), ?_, by simp⟩)
  · rcases eb with ⟨e, _ | _⟩
    · rw [(bidirectGraph G).mem_inEdges] at heb; rw [(bidirectGraph G).mem_outEdges]; exact heb
    · rw [(bidirectGraph G).mem_inEdges] at heb; rw [(bidirectGraph G).mem_outEdges]; exact heb
  · rcases eb with ⟨e, _ | _⟩
    · rw [(bidirectGraph G).mem_outEdges] at heb; rw [(bidirectGraph G).mem_inEdges]; exact heb
    · rw [(bidirectGraph G).mem_outEdges] at heb; rw [(bidirectGraph G).mem_inEdges]; exact heb

/-- The symmetric bidirection of a connected finite-edge undirected multigraph is strongly
connected. -/
theorem isStronglyConnectedDigraph_bidirectGraph (G : Graph α β) [Fintype E(G)]
    (hConn : G.Connected) : IsStronglyConnectedDigraph (bidirectGraph G) :=
  (isStronglyConnectedDigraph_iff (bidirectGraph G)).mpr fun u v ↦ by
  obtain ⟨-, ⟨p⟩⟩ := G.reachable_def.mp (hConn.reachable u.2 v.2)
  have hwalk : ∀ {x y : α} (q : G.Walk x y) (hx : x ∈ V(G)) (hy : y ∈ V(G)),
      (bidirectGraph G).ReachesIn Finset.univ ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q; induction q with
    | nil => intro _ _; exact .refl _ _ _
    | @cons a b c e hlk _ ih =>
      intro ha hc; let eSub : E(G) := ⟨e, hlk.edge_mem⟩
      have hstep : (bidirectGraph G).ReachesIn Finset.univ ⟨a, ha⟩ ⟨b, hlk.right_mem⟩ := by
        rcases (edgeEndpoints_isLink G eSub).eq_and_eq_or_eq_and_eq hlk with
          ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
        · exact (show (bidirectGraph G).src (eSub, true) = ⟨a, ha⟩ from Subtype.ext hx1) ▸
            (show (bidirectGraph G).tgt (eSub, true) = ⟨b, hlk.right_mem⟩ from Subtype.ext hy1) ▸
            .single (Finset.mem_univ (eSub, true))
        · exact (show (bidirectGraph G).src (eSub, false) = ⟨a, ha⟩ from Subtype.ext hy1) ▸
            (show (bidirectGraph G).tgt (eSub, false) = ⟨b, hlk.right_mem⟩ from Subtype.ext hx1) ▸
            .single (Finset.mem_univ (eSub, false))
      exact hstep.trans (ih hlk.right_mem hc)
  exact hwalk p u.2 v.2

private theorem card_filter_edgeSet_eq_ncard_and_finsum (G : Graph α β) [Fintype E(G)]
    (P : β → Prop) (hP : ∀ e, P e → e ∈ E(G)) :
    ((@Finset.filter E(G) (fun e ↦ P e.1) (Classical.decPred _) Finset.univ).card : ℤ) =
      ({e : β | P e}.ncard : ℤ) ∧
    (∑ᶠ e ∈ E(G), @ite ℤ (P e) (Classical.propDecidable _) 1 0) = ({e : β | P e}.ncard : ℤ) := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hncard : {e : β | P e}.ncard = (hEfin.toFinset.filter P).card := by
    rw [Set.ncard_eq_toFinset_card _ (hEfin.subset hP)]; congr 1; ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨hP x hx, hx⟩, fun hx ↦ hx.2⟩
  have hbij : (Finset.univ.filter fun e : E(G) ↦ P e.1).card = (hEfin.toFinset.filter P).card :=
    Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ Finset.mem_filter.mpr ⟨hEfin.mem_toFinset.mpr e.2, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, hEfin.mem_toFinset.mp (Finset.mem_filter.mp hb).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
  exact ⟨hncard ▸ congrArg Nat.cast (by convert hbij), by
    rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, hncard]; simp [Finset.sum_boole]⟩

private theorem card_bidirect_filter [DecidableEq α] (G : Graph α β) [Fintype E(G)] [G.Loopless]
    {v : V(G)} {S : Finset (E(G) × Bool)} (hS : S ⊆ (bidirectGraph G).outEdges v)
    (P : β → Prop) (hfwd : ∀ eb ∈ S, P eb.1.1)
    (hbwd : ∀ e : E(G), P e.1 → ∃ b : Bool, (e, b) ∈ S) :
    S.card = (@Finset.filter E(G) (fun e ↦ P e.1) (Classical.decPred _) Finset.univ).card := by
  classical
  refine Finset.card_bij (fun eb _ ↦ eb.1)
    (fun eb heb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwd eb heb⟩)
    (fun _ ha _ hb ↦ bidirectGraph_outEdges_inj G (hS ha) (hS hb))
    (fun e he ↦ let ⟨b, hb⟩ := hbwd e (Finset.mem_filter.mp he).2; ⟨(e, b), hb, rfl⟩)

/-- For a loopless finite-edge undirected multigraph, `digraphAdjMatrix (bidirectGraph G)` equals
`graphAdjMatrix G`. -/
theorem digraphAdjMatrix_bidirectGraph [DecidableEq α] (G : Graph α β) [Fintype E(G)]
    [G.Loopless] : digraphAdjMatrix (bidirectGraph G) = graphAdjMatrix G := by
  classical
  ext v u
  rw [digraphAdjMatrix_apply, graphAdjMatrix_apply,
    ← (card_filter_edgeSet_eq_ncard_and_finsum G (fun e ↦ G.IsLink e v.1 u.1)
      (fun _ h ↦ h.edge_mem)).1]
  refine congrArg Nat.cast
    (card_bidirect_filter G (Finset.filter_subset _ _) (fun e ↦ G.IsLink e v.1 u.1) ?_ ?_)
  · intro eb heb
    obtain ⟨hsrc, htgt⟩ := Finset.mem_filter.mp heb; rw [(bidirectGraph G).mem_outEdges] at hsrc
    rcases eb with ⟨e, _ | _⟩ <;> simp only [bidirectGraph] at hsrc htgt <;> rw [← hsrc, ← htgt]
    · exact (edgeEndpoints_isLink G e).symm
    · exact edgeEndpoints_isLink G e
  · intro e he
    rcases (edgeEndpoints_isLink G e).eq_and_eq_or_eq_and_eq he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨true, Finset.mem_filter.mpr
        ⟨((bidirectGraph G).mem_outEdges _ _).mpr (Subtype.ext hx), Subtype.ext hy⟩⟩
    · exact ⟨false, Finset.mem_filter.mpr
        ⟨((bidirectGraph G).mem_outEdges _ _).mpr (Subtype.ext hy), Subtype.ext hx⟩⟩

/-- Outdegree in `bidirectGraph G` equals undirected vertex degree when `G` is loopless. -/
theorem outdeg_bidirectGraph [DecidableEq α] (G : Graph α β) [Fintype E(G)] [G.Loopless]
    (v : V(G)) : (bidirectGraph G).outdeg v = G.degree v.1 := by
  classical
  have hloop : G.loopSet v.1 = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he ↦ G.not_isLoopAt e v.1 ((G.mem_loopSet v.1 e).mp he)
  have hinc := (card_filter_edgeSet_eq_ncard_and_finsum G (fun e ↦ G.Inc e v.1)
    (fun _ h ↦ h.edge_mem)).1
  rw [show {e : β | G.Inc e v.1} = G.incidenceSet v.1 from
      Set.ext fun e ↦ (G.mem_incidenceSet v.1 e).symm,
    ← show G.degree v.1 = (G.incidenceSet v.1).ncard by
      rw [G.degree_eq_ncard_add_ncard_of_finite v.1, hloop, Set.ncard_empty, add_zero]] at hinc
  have hout : ((bidirectGraph G).outdeg v : ℤ) =
      ((Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v.1).card : ℤ) := by
    rw [(bidirectGraph G).outdeg_def]
    refine congrArg Nat.cast
      (card_bidirect_filter G (Finset.Subset.refl _) (fun e ↦ G.Inc e v.1) ?_ ?_)
    · intro eb heb; rw [(bidirectGraph G).mem_outEdges] at heb
      rcases eb with ⟨e, _ | _⟩ <;> simp only [bidirectGraph] at heb <;> rw [← heb]
      · exact (edgeEndpoints_isLink G e).inc_right
      · exact (edgeEndpoints_isLink G e).inc_left
    · intro e he
      rcases he.eq_or_eq_of_isLink (edgeEndpoints_isLink G e) with hx | hy
      · exact ⟨true, ((bidirectGraph G).mem_outEdges _ _).mpr (Subtype.ext hx.symm)⟩
      · exact ⟨false, ((bidirectGraph G).mem_outEdges _ _).mpr (Subtype.ext hy.symm)⟩
  exact Nat.cast_injective (hout.trans (by convert hinc))

/-- For a loopless finite undirected multigraph, `digraphLaplacian (bidirectGraph G)` coincides
with `G.weightedLaplacian (fun _ ↦ (1 : ℤ))`. -/
theorem digraphLaplacian_bidirectGraph [DecidableEq α] (G : Graph α β) [Fintype E(G)]
    [G.Loopless] :
    digraphLaplacian (bidirectGraph G) = G.weightedLaplacian (fun _ ↦ (1 : ℤ)) := by
  ext v u; rw [digraphLaplacian_apply, outdeg_bidirectGraph, digraphAdjMatrix_bidirectGraph]
  by_cases hvu : v = u
  · subst hvu
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, graphAdjMatrix_self_of_loopless, sub_zero,
      G.weightedLaplacian_apply_self, (card_filter_edgeSet_eq_ncard_and_finsum G
        (fun e ↦ G.IsNonloopAt e v.1) (fun _ h ↦ h.edge_mem)).2]
    have hset : {e : β | G.IsNonloopAt e v.1} = G.incidenceSet v.1 :=
      Set.ext fun e ↦ (G.isNonloopAt_iff_inc_not_isLoopAt.trans
        (and_iff_left (G.not_isLoopAt e v.1))).trans (G.mem_incidenceSet v.1 e).symm
    have hloop : G.loopSet v.1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he ↦ G.not_isLoopAt e v.1 ((G.mem_loopSet v.1 e).mp he)
    rw [hset, G.degree_eq_ncard_add_ncard_of_finite v.1, hloop, Set.ncard_empty, add_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvu, zero_sub,
      G.weightedLaplacian_apply_of_ne _ hvu, (card_filter_edgeSet_eq_ncard_and_finsum G
        (fun e ↦ G.IsLink e v.1 u.1) (fun _ h ↦ h.edge_mem)).2, graphAdjMatrix_apply]

/-- Entrywise formula for `G.weightedLaplacian (fun _ ↦ (1 : ℤ))` on a loopless finite graph. -/
theorem weightedLaplacian_one_apply [DecidableEq α] (G : Graph α β) [Finite E(G)] [G.Loopless]
    (v u : V(G)) :
    G.weightedLaplacian (fun _ ↦ (1 : ℤ)) v u =
      (if v = u then (G.degree v.1 : ℤ) else 0) - graphAdjMatrix G v u := by
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  rw [← digraphLaplacian_bidirectGraph G, digraphLaplacian_apply, outdeg_bidirectGraph,
    digraphAdjMatrix_bidirectGraph]

/-- Firing vertex `v` in a loopless finite undirected graph subtracts row `v` of the Laplacian. -/
theorem fireGraphVertex_eq_sub_laplacianRow [DecidableEq α] (G : Graph α β) [Finite E(G)]
    [G.Loopless] (s : V(G) → ℤ) (v : V(G)) :
    fireGraphVertex G s v = s - G.weightedLaplacian (fun _ ↦ (1 : ℤ)) v := by
  ext u; rw [fireGraphVertex_apply, Pi.sub_apply, weightedLaplacian_one_apply]
  by_cases huv : u = v
  · subst huv; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, graphAdjMatrix_self_of_loopless, sub_zero]
  · simp [huv, Ne.symm huv]

/-- Firing a legally firable vertex preserves the `GraphChipState` invariants. -/
noncomputable def fireGraphState [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    [G.Loopless] (q : V(G)) (s : GraphChipState G q) (v : V(G))
    (h : CanFireGraphVertex G q s v) : GraphChipState G q where
  val := fireGraphVertex G s.val v
  nonneg_of_ne u hu := by
    rw [fireGraphVertex_apply]; split_ifs with huv
    · subst huv; simp only [CanFireGraphVertex, hu, ↓reduceIte] at h; linarith
    · exact add_nonneg (s.nonneg_of_ne u hu) (Nat.cast_nonneg _)
  sum_eq_zero := by
    let _ : Fintype E(G) := Fintype.ofFinite E(G)
    rw [fireGraphVertex_eq_sub_laplacianRow, ← digraphLaplacian_bidirectGraph G]
    change ∑ u : V(G), (s.val u - digraphLaplacian (bidirectGraph G) v u) = 0
    rw [Finset.sum_sub_distrib, s.sum_eq_zero, sum_row_digraphLaplacian, sub_zero]

/-- Underlying vector of `fireGraphState`. -/
@[simp, grind =] theorem val_fireGraphState [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    [Finite E(G)] [G.Loopless] (q : V(G)) (s : GraphChipState G q) (v : V(G))
    (h : CanFireGraphVertex G q s v) :
    (fireGraphState G q s v h).val = fireGraphVertex G s.val v := by rfl

/-- Legal firing sequence of vertices in the undirected dollar game on `G`. -/
inductive ValidGraphFiring [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    [G.Loopless] (q : V(G)) : GraphChipState G q → List V(G) → GraphChipState G q → Prop
  | nil (s : GraphChipState G q) : ValidGraphFiring G q s [] s
  | cons {s s' : GraphChipState G q} {v : V(G)} {vs : List V(G)} (hv : CanFireGraphVertex G q s v)
      (hvs : ValidGraphFiring G q (fireGraphState G q s v hv) vs s') :
      ValidGraphFiring G q s (v :: vs) s'

/-- Critical state of the undirected dollar game on `G`: `s(v) < deg(v)` for `v ≠ q` and a
nonempty legal firing sequence returns `s` to itself. -/
def IsCriticalGraphState [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)] [G.Loopless]
    (q : V(G)) (s : GraphChipState G q) : Prop :=
  (∀ v : V(G), v ≠ q → s.val v < (G.degree v.1 : ℤ)) ∧
    ∃ seq : List V(G), seq ≠ [] ∧ ValidGraphFiring G q s seq s

/-- Definitional characterization of `IsCriticalGraphState`. -/
@[simp, grind =] theorem isCriticalGraphState_iff [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    [Finite E(G)] [G.Loopless] (q : V(G)) (s : GraphChipState G q) :
    IsCriticalGraphState G q s ↔
      (∀ v : V(G), v ≠ q → s.val v < (G.degree v.1 : ℤ)) ∧
        ∃ seq : List V(G), seq ≠ [] ∧ ValidGraphFiring G q s seq s := by rfl

/-- Once-per-vertex critical state of the undirected dollar game on `G`. -/
def IsOnceFiringCriticalGraphState [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    [G.Loopless] (q : V(G)) (s : GraphChipState G q) : Prop :=
  (∀ v : V(G), v ≠ q → s.val v < (G.degree v.1 : ℤ)) ∧
    ∃ seq : List V(G), (∀ v : V(G), seq.count v = 1) ∧ ValidGraphFiring G q s seq s

/-- Definitional characterization of `IsOnceFiringCriticalGraphState`. -/
@[simp, grind =] theorem isOnceFiringCriticalGraphState_iff [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] [G.Loopless] (q : V(G)) (s : GraphChipState G q) :
    IsOnceFiringCriticalGraphState G q s ↔
      (∀ v : V(G), v ≠ q → s.val v < (G.degree v.1 : ℤ)) ∧
        ∃ seq : List V(G), (∀ v : V(G), seq.count v = 1) ∧ ValidGraphFiring G q s seq s := by rfl

/-- Zero-sum Laplacian cokernel `(ℤ^{V(G)} ∩ 1^⊥) / ⟨Δ(G)⟩` of an undirected multigraph. -/
abbrev GraphZeroSumCokernel (G : Graph α β) [Fintype V(G)] : Type _ :=
  zeroSumCokernel (G.weightedLaplacian (fun _ ↦ (1 : ℤ)))

/-- Classical critical group `K(G) = ℤ^{V(G) \ {q}} / ⟨Δ^q(G)⟩` of an undirected multigraph. -/
abbrev GraphCriticalGroup [DecidableEq α] (G : Graph α β) [Fintype V(G)] (q : V(G)) : Type _ :=
  rowCokernel (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q)

private theorem validGraphFiring_iff_bidirect [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    [Fintype E(G)] [G.Loopless] (q : V(G)) (s t : GraphChipState G q) (seq : List V(G)) :
    ValidGraphFiring G q s seq t ↔ ValidDigraphFiring (bidirectGraph G) q s seq t := by
  have hcan : ∀ (a : GraphChipState G q) (v : V(G)),
      CanFireGraphVertex G q a v ↔ CanFireDigraphVertex (bidirectGraph G) q a v := fun a v ↦ by
    by_cases hvq : v = q
    · subst hvq; rw [canFireGraphVertex_iff, canFireDigraphVertex_self]
      simp only [↓reduceIte, outdeg_bidirectGraph]
    · rw [canFireGraphVertex_iff, canFireDigraphVertex_of_ne _ _ _ hvq]
      simp only [hvq, ↓reduceIte, outdeg_bidirectGraph]
  have hfire_eq : ∀ (a : GraphChipState G q) (v : V(G)) (h : CanFireGraphVertex G q a v)
      (h' : CanFireDigraphVertex (bidirectGraph G) q a v),
      fireGraphState G q a v h = fireDigraphState (bidirectGraph G) q a v h' := fun a v _ _ ↦ by
    ext u; rw [val_fireGraphState, val_fireDigraphState, fireGraphVertex_eq_sub_laplacianRow,
      fireDigraphVertex_eq_sub_laplacianRow, digraphLaplacian_bidirectGraph]
  constructor
  · intro h; induction h with
    | nil _ => exact .nil _
    | @cons a _ v _ hv _ ih =>
      exact .cons ((hcan a v).mp hv) (hfire_eq a v hv ((hcan a v).mp hv) ▸ ih)
  · intro h; induction h with
    | nil _ => exact .nil _
    | @cons a _ v _ hv' _ ih =>
      exact .cons ((hcan a v).mpr hv') ((hfire_eq a v ((hcan a v).mpr hv') hv').symm ▸ ih)

private theorem isCriticalGraphState_iff_bidirect [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    [Fintype E(G)] (hConn : G.Connected) [G.Loopless] (q : V(G)) (s : GraphChipState G q) :
    IsCriticalGraphState G q s ↔ IsCriticalDigraphState (bidirectGraph G) q s := by
  rw [isCriticalDigraphState_iff_loop (bidirectGraph G) (isEulerianDigraph_bidirectGraph G)
    (isStronglyConnectedDigraph_bidirectGraph G hConn) q, isCriticalGraphState_iff,
    isLoopCriticalDigraphState_iff, isStableDigraphState_iff]
  simp_rw [← validGraphFiring_iff_bidirect, outdeg_bidirectGraph]

/-- On a finite connected loopless undirected multigraph, criticality is equivalent to stability
together with returning to itself after a legal sequence firing each vertex once. -/
theorem isCriticalGraphState_iff_onceFiring [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    [Finite E(G)] (hConn : G.Connected) [G.Loopless] (q : V(G)) (s : GraphChipState G q) :
    IsCriticalGraphState G q s ↔ IsOnceFiringCriticalGraphState G q s := by
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  rw [isCriticalGraphState_iff_bidirect G hConn q s,
    isCriticalDigraphState_iff_onceFiring (bidirectGraph G) (isEulerianDigraph_bidirectGraph G)
      (isStronglyConnectedDigraph_bidirectGraph G hConn) q,
    isOnceFiringCriticalGraphState_iff, isOnceFiringCriticalDigraphState_iff,
    isStableDigraphState_iff]
  simp_rw [← validGraphFiring_iff_bidirect, outdeg_bidirectGraph]
  exact and_congr_right fun _ ↦ exists_congr fun seq ↦ and_congr_left fun _ ↦
    forall_congr' fun v ↦ by simp only [List.count_eq_countP, beq_eq_decide]

/-- Every coset of `rowSpan (G.weightedLaplacian (fun _ ↦ 1))` in `zeroSumSubmodule V(G)`
contains a unique critical dollar-game state. -/
theorem existsUnique_criticalGraphState_mod_rowSpan [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    [Finite E(G)] (hConn : G.Connected) [G.Loopless] (q : V(G)) (z : zeroSumSubmodule V(G)) :
    ∃! s : GraphChipState G q,
      IsCriticalGraphState G q s ∧
        s.val - z.1 ∈ rowSpan (G.weightedLaplacian (fun _ ↦ (1 : ℤ))) := by
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  simpa only [isCriticalGraphState_iff_bidirect G hConn q, ← digraphLaplacian_bidirectGraph G]
    using existsUnique_criticalDigraphState_mod_rowSpan (bidirectGraph G)
      (isEulerianDigraph_bidirectGraph G) (isStronglyConnectedDigraph_bidirectGraph G hConn) q z

/-- Every coset in `GraphZeroSumCokernel G` contains a unique critical dollar-game state. -/
theorem existsUnique_criticalGraphState_in_coset [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    [Finite E(G)] (hConn : G.Connected) [G.Loopless] (q : V(G)) (c : GraphZeroSumCokernel G) :
    ∃! s : GraphChipState G q,
      IsCriticalGraphState G q s ∧ Submodule.Quotient.mk s.toZeroSum = c :=
  existsUnique_coset_of_mod_rowSpan (existsUnique_criticalGraphState_mod_rowSpan G hConn q) c

/-- Group of critical states of a finite connected loopless undirected multigraph `G` with
distinguished vertex `q`, with coset-representative addition. -/
abbrev CriticalGraphGroup [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (_hConn : G.Connected) [G.Loopless] (q : V(G)) : Type _ :=
  CriticalCosetGroup (G.weightedLaplacian (fun _ ↦ (1 : ℤ))) q (IsCriticalGraphState G q)

noncomputable instance instAddCommGroupCriticalGraphGroup [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (hConn : G.Connected) [G.Loopless] (q : V(G)) :
    AddCommGroup (CriticalGraphGroup G hConn q) :=
  CriticalCosetGroup.addCommGroup (existsUnique_criticalGraphState_in_coset G hConn q)

/-- Zero element in `CriticalGraphGroup G hConn q` represents the zero coset. -/
@[simp] theorem coset_zero_criticalGraphGroup [DecidableEq α] {G : Graph α β} [Fintype V(G)]
    [Finite E(G)] {hConn : G.Connected} [G.Loopless] {q : V(G)} :
    (Submodule.Quotient.mk (0 : CriticalGraphGroup G hConn q).state.toZeroSum :
      GraphZeroSumCokernel G) = 0 :=
  CriticalCosetGroup.mk_zero (existsUnique_criticalGraphState_in_coset G hConn q)

/-- Addition in `CriticalGraphGroup G hConn q` takes the coset of `s₁.state + s₂.state`. -/
@[simp] theorem coset_add_criticalGraphGroup [DecidableEq α] {G : Graph α β} [Fintype V(G)]
    [Finite E(G)] {hConn : G.Connected} [G.Loopless] {q : V(G)}
    (s₁ s₂ : CriticalGraphGroup G hConn q) :
    (Submodule.Quotient.mk (s₁ + s₂).state.toZeroSum : GraphZeroSumCokernel G) =
      Submodule.Quotient.mk s₁.state.toZeroSum + Submodule.Quotient.mk s₂.state.toZeroSum :=
  CriticalCosetGroup.mk_add (existsUnique_criticalGraphState_in_coset G hConn q) s₁ s₂

/-- Negation in `CriticalGraphGroup G hConn q` negates the coset. -/
@[simp] theorem coset_neg_criticalGraphGroup [DecidableEq α] {G : Graph α β} [Fintype V(G)]
    [Finite E(G)] {hConn : G.Connected} [G.Loopless] {q : V(G)}
    (s : CriticalGraphGroup G hConn q) :
    (Submodule.Quotient.mk (-s).state.toZeroSum : GraphZeroSumCokernel G) =
      -Submodule.Quotient.mk s.state.toZeroSum :=
  CriticalCosetGroup.mk_neg (existsUnique_criticalGraphState_in_coset G hConn q) s

/-- Two elements of `CriticalGraphGroup` with the same coset are equal. -/
theorem CriticalGraphGroup.ext_coset [DecidableEq α] {G : Graph α β} [Fintype V(G)] [Finite E(G)]
    {hConn : G.Connected} [G.Loopless] {q : V(G)} {s₁ s₂ : CriticalGraphGroup G hConn q}
    (h : (Submodule.Quotient.mk s₁.state.toZeroSum : GraphZeroSumCokernel G) =
      Submodule.Quotient.mk s₂.state.toZeroSum) : s₁ = s₂ :=
  CriticalCosetGroup.ext_coset_of (existsUnique_criticalGraphState_in_coset G hConn q) h

/-- Canonical additive isomorphism between `CriticalGraphGroup G hConn q` and
`GraphZeroSumCokernel G`. -/
noncomputable def criticalGraphGroupEquivZeroSumCokernel [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (hConn : G.Connected) [G.Loopless] (q : V(G)) :
    CriticalGraphGroup G hConn q ≃+ GraphZeroSumCokernel G :=
  CriticalCosetGroup.equivZeroSumCokernel (existsUnique_criticalGraphState_in_coset G hConn q)

/-- Evaluation of `criticalGraphGroupEquivZeroSumCokernel`. -/
@[simp] theorem criticalGraphGroupEquivZeroSumCokernel_apply [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (hConn : G.Connected) [G.Loopless] (q : V(G))
    (s : CriticalGraphGroup G hConn q) :
    criticalGraphGroupEquivZeroSumCokernel G hConn q s =
      Submodule.Quotient.mk s.state.toZeroSum :=
  CriticalCosetGroup.equivZeroSumCokernel_apply _ s

/-- Canonical additive isomorphism between `CriticalGraphGroup G hConn q` and the classical
reduced-Laplacian critical group `GraphCriticalGroup G q`. -/
noncomputable def criticalGraphGroupEquivReducedCokernel [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (hConn : G.Connected) [G.Loopless] (q : V(G)) :
    CriticalGraphGroup G hConn q ≃+ GraphCriticalGroup G q := by
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hRow : ∀ u : V(G), ∑ v : V(G), G.weightedLaplacian (fun _ ↦ (1 : ℤ)) u v = 0 := fun u ↦ by
    rw [← digraphLaplacian_bidirectGraph G]; exact sum_row_digraphLaplacian _ u
  have hCol : ∀ v : V(G), ∑ u : V(G), G.weightedLaplacian (fun _ ↦ (1 : ℤ)) u v = 0 := fun v ↦ by
    rw [← digraphLaplacian_bidirectGraph G]
    exact sum_col_digraphLaplacian_of_eulerian _ (isEulerianDigraph_bidirectGraph G) v
  exact (criticalGraphGroupEquivZeroSumCokernel G hConn q).trans
    (zeroSumCokernelEquivReduced hRow hCol q q)

/-- Canonical additive isomorphism between `CriticalGraphGroup G hConn q` and the reduced
Laplacian critical group `DigraphCriticalGroup (bidirectGraph G) q` of the symmetric
bidirection. -/
noncomputable def criticalGraphGroupEquivDigraphCriticalGroup [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Fintype E(G)] (hConn : G.Connected) [G.Loopless] (q : V(G)) :
    CriticalGraphGroup G hConn q ≃+ DigraphCriticalGroup (bidirectGraph G) q :=
  (criticalGraphGroupEquivReducedCokernel G hConn q).trans
    (QuotientAddGroup.quotientAddEquivOfEq (by
      rw [Graph.reducedLaplacian_def, digraphReducedLaplacian_def,
        digraphLaplacian_bidirectGraph G]))

end UndirectedDollarGame

end Papers.arxiv_2308_13342
