module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Arcs, Geodesic Loaded Cycles, and Cycle Vertices

This module establishes the foundational simple-cycle vertex, arc, and geodesic-cycle API for
Eli Berger and Paul Seymour's *Bounded diameter tree-decompositions* (`arXiv:2306.13282`),
alongside loaded cycles, geodesic loaded cycles, and $\mathrm{glc}(G)$:

1. **Cycle vertices, arcs, two-arc decomposition, and geodesic cycles (`main.tex:125–145`,
   `381–384`)**:
   - `Papers.arxiv_2306_13282.cycleVerts`: vertex set $V(C)$ of an unoriented simple cycle $C$,
     with membership characterization on `SimpleCycle.ofWalk`, finiteness,
     $|V(C)| = |E(C)| \ge 3$, and pairwise reachability.
   - `Papers.arxiv_2306_13282.IsCycleArc`, `Papers.arxiv_2306_13282.exists_compl_arc`,
     `Papers.arxiv_2306_13282.IsCycleArc.exists_compl`: simple arcs $P : u \to v$ along $C$ and
     the canonical decomposition of any cycle $C$ at distinct $u, v \in V(C)$ into two
     edge-disjoint, internally vertex-disjoint arcs $P \neq Q$ partitioning $E(C)$ and exhausting
     all arcs of $C$ between $u$ and $v$.
   - `Papers.arxiv_2306_13282.cycleDist`, `Papers.arxiv_2306_13282.IsGeodesicCycle`,
     `Papers.arxiv_2306_13282.IsGeodesicCycle.adj_iff_mem_edges`,
     `Papers.arxiv_2306_13282.isGeodesicCycle_of_length_eq_three`: intrinsic cycle distance
     $d_C(u, v)$, geodesic cycles ($d_G(u, v) = d_C(u, v)$ on $V(C)$), inducedness of geodesic
     cycles, and geodesicity of every triangle.
2. **Loaded cycles, geodesic loaded cycles, and $\mathrm{glc}(G)$ (`main.tex:165–183`)**:
   - `Papers.arxiv_2306_13282.IsLoadedCycle`, `Papers.arxiv_2306_13282.loadedCycleDist`,
     `Papers.arxiv_2306_13282.IsGeodesicLoadedCycle`, `Papers.arxiv_2306_13282.glc`: loaded
     cycle distance $d_{C, F}(u, v) = \min(|E(P) \cap F|, |E(Q) \cap F|)$, geodesic loaded cycles
     $(C, F)$, and the supremum $\mathrm{glc}(G) \in \mathbb{N}_\infty$, including
     `Papers.arxiv_2306_13282.glc_eq_zero_iff_isAcyclic` and
     `Papers.arxiv_2306_13282.three_le_glc_of_not_isAcyclic`.
3. **Concrete `[Nontrivial]` witnesses**: positive and negative witnesses on `Fin 3` and `Fin 4`
   for `Papers.arxiv_2306_13282.IsGeodesicCycle` and
   `Papers.arxiv_2306_13282.IsGeodesicLoadedCycle`.

## Main declarations

- `Papers.arxiv_2306_13282.walk_isPath_append_of_inter_eq`,
  `Papers.arxiv_2306_13282.walk_isPath_exists_subwalk_of_mem_support`.
- `Papers.arxiv_2306_13282.cycleVerts`, `Papers.arxiv_2306_13282.IsCycleArc`,
  `Papers.arxiv_2306_13282.exists_compl_arc`,
  `Papers.arxiv_2306_13282.IsCycleArc.exists_compl`,
  `Papers.arxiv_2306_13282.cycleDist`, `Papers.arxiv_2306_13282.IsGeodesicCycle`,
  `Papers.arxiv_2306_13282.IsGeodesicCycle.adj_iff_mem_edges`,
  `Papers.arxiv_2306_13282.isGeodesicCycle_of_length_eq_three`.
- `Papers.arxiv_2306_13282.IsLoadedCycle`, `Papers.arxiv_2306_13282.loadedCycleDist`,
  `Papers.arxiv_2306_13282.IsGeodesicLoadedCycle`, `Papers.arxiv_2306_13282.glc`,
  `Papers.arxiv_2306_13282.glc_eq_zero_iff_isAcyclic`,
  `Papers.arxiv_2306_13282.three_le_glc_of_not_isAcyclic`.
- `Papers.arxiv_2306_13282.isGeodesicCycle_triangleSimpleCycle`,
  `Papers.arxiv_2306_13282.not_isGeodesicCycle_chordedFourCycle`.

## Source correspondence

- `main.tex` (lines 125–145, `\label{geodesic}` lines 381–384):
  `Papers.arxiv_2306_13282.cycleVerts`, `Papers.arxiv_2306_13282.IsCycleArc`,
  `Papers.arxiv_2306_13282.exists_compl_arc`, `Papers.arxiv_2306_13282.cycleDist`,
  `Papers.arxiv_2306_13282.IsGeodesicCycle`,
  `Papers.arxiv_2306_13282.IsGeodesicCycle.adj_iff_mem_edges`,
  `Papers.arxiv_2306_13282.isGeodesicCycle_of_length_eq_three`.
- `main.tex` (Section 1, lines 165–183):
  `Papers.arxiv_2306_13282.IsLoadedCycle`, `Papers.arxiv_2306_13282.loadedCycleDist`,
  `Papers.arxiv_2306_13282.IsGeodesicLoadedCycle`, `Papers.arxiv_2306_13282.glc`,
  `Papers.arxiv_2306_13282.glc_eq_zero_of_isAcyclic`,
  `Papers.arxiv_2306_13282.three_le_glc_of_not_isAcyclic`,
  `Papers.arxiv_2306_13282.glc_eq_zero_iff_isAcyclic`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_13282

open SimpleGraph

/-! ### 1. Cycle Vertices, Arcs, Two-Arc Decomposition, and Geodesic Cycles -/

section CycleArcsAndGeodesicCycles

variable {V : Type*} {G : SimpleGraph V}

/-- Appending two simple paths `A : G.Walk x y` and `B : G.Walk y z` whose supports intersect
only at `y` yields a simple path `A.append B`. -/
theorem walk_isPath_append_of_inter_eq {x y z : V} {A : G.Walk x y} {B : G.Walk y z}
    (hA : A.IsPath) (hB : B.IsPath) (hAB : ∀ w ∈ A.support, w ∈ B.support → w = y) :
    (A.append B).IsPath := by
  refine (Walk.isPath_append A B).mpr ⟨hA, hB.tail, fun w hwA hwB ↦ ?_⟩
  have hwy := hAB w hwA (List.mem_of_mem_tail hwB)
  cases B with
  | nil => simp at hwB
  | cons hadj B' => exact ((Walk.cons_isPath_iff hadj B').mp hB).2 (hwy ▸ hwB)

/-- Any two vertices `a, b` on the support of a simple path `P` are connected by a simple subwalk
of `P` in one of the two orientations `a → b` or `b → a`. -/
theorem walk_isPath_exists_subwalk_of_mem_support {x y a b : V} {P : G.Walk x y}
    (hP : P.IsPath) (ha : a ∈ P.support) (hb : b ∈ P.support) :
    (∃ T : G.Walk a b, T.IsPath ∧ T.IsSubwalk P) ∨
      (∃ T' : G.Walk b a, T'.IsPath ∧ T'.IsSubwalk P) := by
  classical
  by_cases ha_take : a ∈ (P.takeUntil b hb).support
  · exact Or.inl ⟨(P.takeUntil b hb).dropUntil a ha_take, (hP.takeUntil hb).dropUntil ha_take,
      (Walk.isSubwalk_dropUntil _ _).trans (Walk.isSubwalk_takeUntil _ _)⟩
  · have ha_drop : a ∈ (P.dropUntil b hb).support := by
      have haP := ha
      rw [← P.take_spec hb, Walk.mem_support_append_iff] at haP
      exact haP.resolve_left ha_take
    exact Or.inr ⟨(P.dropUntil b hb).takeUntil a ha_drop, (hP.dropUntil hb).takeUntil ha_drop,
      (Walk.isSubwalk_takeUntil _ _).trans (Walk.isSubwalk_dropUntil _ _)⟩

private lemma exists_mem_edges_of_mem_support_of_not_nil {a b v : V} {p : G.Walk a b}
    (hp : ¬ p.Nil) (hv : v ∈ p.support) : ∃ e ∈ p.edges, v ∈ e := by
  induction p with
  | nil => exact (hp Walk.Nil.nil).elim
  | @cons x y z h r ih =>
    simp only [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hvr
    · exact ⟨s(v, y), by simp, Sym2.mem_mk_left v y⟩
    · cases r with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hvr
        exact ⟨s(x, y), by simp, hvr ▸ Sym2.mem_mk_right x y⟩
      | cons h' r' =>
        obtain ⟨e, he, hve⟩ := ih (by simp) hvr
        exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

private lemma eq_of_isPath_edges_subset_or {a v u₀ : V} {P' : G.Walk a v} (Q : G.Walk u₀ v)
    (hP' : P'.IsPath) (hPQ : ∀ w ∈ P'.support, w ∈ Q.support → w = v) :
    ∀ {R' : G.Walk a v}, R'.IsPath →
      (∀ e ∈ R'.edges, e ∈ P'.edges ∨ e ∈ Q.edges) → R' = P' := by
  induction P' with
  | @nil w =>
    intro R' hR' _
    cases R' with
    | nil => rfl
    | cons h rest =>
      exfalso
      have hnd := hR'.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 rest.end_mem_support
  | @cons x y v' hxy P'' ih =>
    intro R' hR' hR'_edges
    rcases (Walk.cons_isPath_iff hxy P'').mp hP' with ⟨hP'', hx_not_P''⟩
    have hxv : x ≠ v' := fun h ↦ hx_not_P'' (h ▸ P''.end_mem_support)
    cases R' with
    | nil => exact (hxv rfl).elim
    | @cons _ z _ hxz R'' =>
      have hmem_xz : s(x, z) ∈ (Walk.cons hxy P'').edges ∨ s(x, z) ∈ Q.edges :=
        hR'_edges s(x, z) (by simp)
      have hnotQ : s(x, z) ∉ Q.edges := fun hQ ↦
        hxv (hPQ x (Walk.start_mem_support _) (Q.fst_mem_support_of_mem_edges hQ))
      have hmem_P' : s(x, z) ∈ (Walk.cons hxy P'').edges := hmem_xz.resolve_right hnotQ
      have hzy : z = y := by simpa using hP'.eq_snd_of_mem_edges hmem_P'
      subst hzy
      rcases (Walk.cons_isPath_iff hxz R'').mp hR' with ⟨hR'', hx_not_R''⟩
      have hnot_xy_R'' : s(x, z) ∉ R''.edges := fun hm ↦
        hx_not_R'' (R''.fst_mem_support_of_mem_edges hm)
      congr 1
      refine ih Q hP'' (fun w hw hQw ↦ hPQ w (List.mem_cons_of_mem x hw) hQw) hR'' fun e he ↦ ?_
      have hor := hR'_edges e (List.mem_cons_of_mem _ he)
      simp only [Walk.edges_cons, List.mem_cons] at hor
      rcases hor with (rfl | heP'') | heQ
      · exact (hnot_xy_R'' he).elim
      · exact Or.inl heP''
      · exact Or.inr heQ

/-- Vertex set $V(C)$ of an unoriented simple cycle $C$, consisting of all vertices incident to at
least one edge of $C$. -/
def cycleVerts (C : SimpleCycle G) : Set V :=
  {v : V | ∃ e ∈ C.edges, v ∈ e}

/-- Definitional expansion of `Papers.arxiv_2306_13282.cycleVerts`. -/
theorem cycleVerts_def (C : SimpleCycle G) : cycleVerts C = {v : V | ∃ e ∈ C.edges, v ∈ e} := by
  unfold cycleVerts
  rfl

/-- Membership in `cycleVerts C` holds iff some edge of `C` contains `v`. -/
theorem mem_cycleVerts_iff {C : SimpleCycle G} {v : V} :
    v ∈ cycleVerts C ↔ ∃ e ∈ C.edges, v ∈ e := Iff.rfl

/-- For a cycle walk `c`, `cycleVerts` of `SimpleCycle.ofWalk c hc` coincides with
`c.support`. -/
theorem mem_cycleVerts_ofWalk_iff {u : V} (c : G.Walk u u) (hc : c.IsCycle) {v : V} :
    v ∈ cycleVerts (SimpleCycle.ofWalk c hc) ↔ v ∈ c.support := by
  refine ⟨fun ⟨e, he, hve⟩ ↦ ?_, fun hv ↦ ?_⟩
  · rw [SimpleCycle.mem_edges_ofWalk_iff] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact c.fst_mem_support_of_mem_edges he
      · exact c.snd_mem_support_of_mem_edges he
  · obtain ⟨e, he, hve⟩ := exists_mem_edges_of_mem_support_of_not_nil hc.not_nil hv
    exact ⟨e, (SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he, hve⟩

/-- Left endpoint membership for any edge in `C.edges`. -/
theorem fst_mem_cycleVerts_of_mem_edges (C : SimpleCycle G) {u v : V} (h : s(u, v) ∈ C.edges) :
    u ∈ cycleVerts C :=
  ⟨s(u, v), h, Sym2.mem_mk_left u v⟩

/-- Right endpoint membership for any edge in `C.edges`. -/
theorem snd_mem_cycleVerts_of_mem_edges (C : SimpleCycle G) {u v : V} (h : s(u, v) ∈ C.edges) :
    v ∈ cycleVerts C :=
  ⟨s(u, v), h, Sym2.mem_mk_right u v⟩

/-- The vertex set of every unoriented simple cycle is finite. -/
theorem cycleVerts_finite (C : SimpleCycle G) : (cycleVerts C).Finite := by
  obtain ⟨_, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hsub : cycleVerts (SimpleCycle.ofWalk c hc) = {v : V | v ∈ c.support} := by
    ext v
    exact mem_cycleVerts_ofWalk_iff c hc
  rw [hsub]
  exact c.support.finite_toSet

/-- The number of vertices of an unoriented simple cycle equals its length $|E(C)|$. -/
theorem ncard_cycleVerts (C : SimpleCycle G) : (cycleVerts C).ncard = C.length := by
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hset : cycleVerts (SimpleCycle.ofWalk c hc) = {v : V | v ∈ c.support.tail} := by
    ext v
    rw [mem_cycleVerts_ofWalk_iff, ← c.cons_tail_support, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun hvu ↦ hvu ▸ c.end_mem_tail_support hc.not_nil) id, Or.inr⟩
  rw [hset, SimpleCycle.length_ofWalk]
  classical
  have heq : ({v : V | v ∈ c.support.tail} : Set V) = (c.support.tail.toFinset : Set V) := by
    ext v; simp
  rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.support_nodup,
    List.length_tail, c.length_support, Nat.add_sub_cancel]

/-- Every unoriented simple cycle has at least $3$ vertices. -/
theorem three_le_ncard_cycleVerts (C : SimpleCycle G) : 3 ≤ (cycleVerts C).ncard := by
  rw [ncard_cycleVerts C]
  exact C.three_le_length

/-- The vertex set of every unoriented simple cycle is nonempty. -/
theorem cycleVerts_nonempty (C : SimpleCycle G) : (cycleVerts C).Nonempty := by
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  exact ⟨u, (mem_cycleVerts_ofWalk_iff c hc).mpr c.start_mem_support⟩

/-- Any two vertices on an unoriented simple cycle are reachable from one another in `G`. -/
theorem reachable_of_mem_cycleVerts {C : SimpleCycle G} {u v : V} (hu : u ∈ cycleVerts C)
    (hv : v ∈ cycleVerts C) : G.Reachable u v := by
  classical
  obtain ⟨w, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [mem_cycleVerts_ofWalk_iff] at hu hv
  exact ⟨(c.takeUntil u hu).reverse.append (c.takeUntil v hv)⟩

/-- A walk $P : u \to v$ in $G$ is an *arc* (simple cycle path) of an unoriented simple cycle $C$
if $P$ is a simple path between distinct endpoints $u \neq v$ whose edges all belong to $C$. -/
def IsCycleArc (C : SimpleCycle G) {u v : V} (P : G.Walk u v) : Prop :=
  P.IsPath ∧ u ≠ v ∧ ∀ e ∈ P.edges, e ∈ C.edges

/-- Definitional expansion of `Papers.arxiv_2306_13282.IsCycleArc`. -/
theorem isCycleArc_def (C : SimpleCycle G) {u v : V} (P : G.Walk u v) :
    IsCycleArc C P = (P.IsPath ∧ u ≠ v ∧ ∀ e ∈ P.edges, e ∈ C.edges) := by
  unfold IsCycleArc
  rfl

/-- Characterization of `Papers.arxiv_2306_13282.IsCycleArc`. -/
@[simp, grind =]
theorem isCycleArc_iff {C : SimpleCycle G} {u v : V} {P : G.Walk u v} :
    IsCycleArc C P ↔ P.IsPath ∧ u ≠ v ∧ ∀ e ∈ P.edges, e ∈ C.edges := Iff.rfl

/-- Every arc of `C` is a simple path in `G`. -/
theorem IsCycleArc.isPath {C : SimpleCycle G} {u v : V} {P : G.Walk u v} (hP : IsCycleArc C P) :
    P.IsPath := hP.1

/-- An arc of `C` joins distinct endpoints. -/
theorem IsCycleArc.ne {C : SimpleCycle G} {u v : V} {P : G.Walk u v} (hP : IsCycleArc C P) :
    u ≠ v :=
  hP.2.1

/-- Every edge of an arc of `C` belongs to `C.edges`. -/
theorem IsCycleArc.mem_edges {C : SimpleCycle G} {u v : V} {P : G.Walk u v}
    (hP : IsCycleArc C P) {e : Sym2 V} (he : e ∈ P.edges) : e ∈ C.edges :=
  hP.2.2 e he

/-- Every arc of `C` is non-nil. -/
theorem IsCycleArc.not_nil {C : SimpleCycle G} {u v : V} {P : G.Walk u v}
    (hP : IsCycleArc C P) : ¬ P.Nil :=
  fun h ↦ hP.ne h.eq

/-- Every arc of `C` has positive length. -/
theorem IsCycleArc.length_pos {C : SimpleCycle G} {u v : V} {P : G.Walk u v}
    (hP : IsCycleArc C P) : 0 < P.length :=
  Walk.not_nil_iff_lt_length.mp hP.not_nil

/-- Every vertex on the support of an arc of `C` belongs to `cycleVerts C`. -/
theorem IsCycleArc.support_subset_cycleVerts {C : SimpleCycle G} {u v : V} {P : G.Walk u v}
    (hP : IsCycleArc C P) {w : V} (hw : w ∈ P.support) : w ∈ cycleVerts C := by
  obtain ⟨e, he, hwe⟩ := exists_mem_edges_of_mem_support_of_not_nil hP.not_nil hw
  exact ⟨e, hP.mem_edges he, hwe⟩

/-- The start vertex of an arc of `C` belongs to `cycleVerts C`. -/
theorem IsCycleArc.start_mem_cycleVerts {C : SimpleCycle G} {u v : V} {P : G.Walk u v}
    (hP : IsCycleArc C P) : u ∈ cycleVerts C :=
  hP.support_subset_cycleVerts P.start_mem_support

/-- The end vertex of an arc of `C` belongs to `cycleVerts C`. -/
theorem IsCycleArc.end_mem_cycleVerts {C : SimpleCycle G} {u v : V} {P : G.Walk u v}
    (hP : IsCycleArc C P) : v ∈ cycleVerts C :=
  hP.support_subset_cycleVerts P.end_mem_support

/-- Reversing an arc of `C` yields an arc of `C` with swapped endpoints. -/
theorem IsCycleArc.reverse {C : SimpleCycle G} {u v : V} {P : G.Walk u v}
    (hP : IsCycleArc C P) : IsCycleArc C P.reverse :=
  ⟨hP.isPath.reverse, hP.ne.symm, fun e he ↦ hP.mem_edges (by simpa using he)⟩

/-- **Two-Arc Decomposition of an Unoriented Simple Cycle**: for any distinct vertices
$u, v \in V(C)$, there exist two distinct arcs $P, Q : u \to v$ of $C$ whose edge sets partition
$E(C)$, whose vertex sets have intersection $\{u, v\}$ and union $V(C)$, and which are the only
arcs of $C$ from $u$ to $v$. -/
theorem exists_compl_arc (C : SimpleCycle G) {u v : V} (hu : u ∈ cycleVerts C)
    (hv : v ∈ cycleVerts C) (huv : u ≠ v) :
    ∃ P Q : G.Walk u v, IsCycleArc C P ∧ IsCycleArc C Q ∧ P ≠ Q ∧
      Disjoint {e : Sym2 V | e ∈ P.edges} {e : Sym2 V | e ∈ Q.edges} ∧
      {e : Sym2 V | e ∈ P.edges} ∪ {e : Sym2 V | e ∈ Q.edges} = (C.edges : Set (Sym2 V)) ∧
      {w : V | w ∈ P.support} ∩ {w : V | w ∈ Q.support} = {u, v} ∧
      {w : V | w ∈ P.support} ∪ {w : V | w ∈ Q.support} = cycleVerts C ∧
      ∀ R : G.Walk u v, IsCycleArc C R → R = P ∨ R = Q := by
  classical
  obtain ⟨w₀, c₀, hc₀, rfl⟩ := C.exists_ofWalk_eq
  have hu₀ : u ∈ c₀.support := (mem_cycleVerts_ofWalk_iff c₀ hc₀).mp hu
  rw [← SimpleCycle.ofWalk_rotate c₀ hc₀ hu₀] at hv ⊢
  set c : G.Walk u u := c₀.rotate u hu₀
  set hc : c.IsCycle := hc₀.rotate hu₀
  have hv_supp : v ∈ c.support := (mem_cycleVerts_ofWalk_iff c hc).mp hv
  let P : G.Walk u v := c.takeUntil v hv_supp
  let D : G.Walk v u := c.dropUntil v hv_supp
  let Q : G.Walk u v := D.reverse
  have hPD : P.append D = c := c.take_spec hv_supp
  have hP_not_nil : ¬ P.Nil := fun h ↦ huv h.eq
  have hD_not_nil : ¬ D.Nil := fun h ↦ huv h.eq.symm
  have hcyc_PD : (P.append D).IsCycle := hPD ▸ hc
  have hP_path : P.IsPath := hcyc_PD.isPath_of_append_left hD_not_nil
  have hD_path : D.IsPath := hcyc_PD.isPath_of_append_right hP_not_nil
  have hQ_path : Q.IsPath := hD_path.reverse
  have hedges_union : ∀ e : Sym2 V, e ∈ P.edges ∨ e ∈ Q.edges ↔ e ∈ c.edges := fun e ↦ by
    rw [← hPD, Walk.edges_append, List.mem_append]
    simp [Q]
  have hP_arc : IsCycleArc (SimpleCycle.ofWalk c hc) P :=
    ⟨hP_path, huv, fun e he ↦
      (SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr ((hedges_union e).mp (Or.inl he))⟩
  have hQ_arc : IsCycleArc (SimpleCycle.ofWalk c hc) Q :=
    ⟨hQ_path, huv, fun e he ↦
      (SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr ((hedges_union e).mp (Or.inr he))⟩
  have hdisj_edges : Disjoint {e : Sym2 V | e ∈ P.edges} {e : Sym2 V | e ∈ Q.edges} := by
    have hnd : (P.edges ++ D.edges).Nodup := by
      rw [← Walk.edges_append, hPD]
      exact hc.isTrail.edges_nodup
    rw [Set.disjoint_left]
    intro e heP heQ
    exact (List.nodup_append.mp hnd).2.2 e heP e (by simpa [Q] using heQ) rfl
  have hPQ_ne : P ≠ Q := by
    rintro hPQ
    obtain ⟨e, he⟩ := exists_mem_edges_of_mem_support_of_not_nil hP_not_nil P.start_mem_support
    have heP : e ∈ {e : Sym2 V | e ∈ P.edges} := he.1
    have heQ : e ∈ {e : Sym2 V | e ∈ Q.edges} := hPQ ▸ he.1
    exact Set.disjoint_left.mp hdisj_edges heP heQ
  have hinter_verts : {w : V | w ∈ P.support} ∩ {w : V | w ∈ Q.support} = {u, v} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hwP, hwQ⟩ ↦ ?_, ?_⟩
    · by_contra! hne
      rcases hne with ⟨hwu, hwv⟩
      have hwP_tail : w ∈ P.support.tail := by
        rw [← P.cons_tail_support, List.mem_cons] at hwP
        exact hwP.resolve_left hwu
      have hwD_tail : w ∈ D.support.tail := by
        have hwD : w ∈ D.support := by simpa [Q] using hwQ
        rw [← D.cons_tail_support, List.mem_cons] at hwD
        exact hwD.resolve_left hwv
      have hnd_supp : (P.support.tail ++ D.support.tail).Nodup := by
        rw [← Walk.tail_support_append, hPD]
        exact hc.support_nodup
      exact (List.disjoint_of_nodup_append hnd_supp) hwP_tail hwD_tail
    · rintro (rfl | rfl)
      · exact ⟨P.start_mem_support, Q.start_mem_support⟩
      · exact ⟨P.end_mem_support, Q.end_mem_support⟩
  have hunion_verts :
      {w : V | w ∈ P.support} ∪ {w : V | w ∈ Q.support} =
        cycleVerts (SimpleCycle.ofWalk c hc) := by
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_cycleVerts_ofWalk_iff]
    rw [← hPD, Walk.mem_support_append_iff]
    simp [Q]
  have huniq_step : ∀ {A B : G.Walk u v}, A.IsPath →
      ({w : V | w ∈ A.support} ∩ {w : V | w ∈ B.support} = {u, v}) →
      ∀ {x : V} (hux : G.Adj u x) (R' : G.Walk x v),
        (Walk.cons hux R').IsPath →
        (∀ e ∈ (Walk.cons hux R').edges, e ∈ A.edges ∨ e ∈ B.edges) →
        s(u, x) ∈ A.edges → Walk.cons hux R' = A := by
    intro A B hA hAB x hux R' hR hRedges hxA
    cases A with
    | nil => simp at hxA
    | @cons _ y _ huy A' =>
      have hxy : x = y := by simpa using hA.eq_snd_of_mem_edges hxA
      subst hxy
      rcases (Walk.cons_isPath_iff huy A').mp hA with ⟨hA', hu_not_A'⟩
      rcases (Walk.cons_isPath_iff hux R').mp hR with ⟨hR', hu_not_R'⟩
      have hnot_ux_R' : s(u, x) ∉ R'.edges := fun hm ↦
        hu_not_R' (R'.fst_mem_support_of_mem_edges hm)
      congr 1
      refine eq_of_isPath_edges_subset_or B hA' (fun w hwA' hwB ↦ ?_) hR' fun e he ↦ ?_
      · have hmem : w ∈ ({u, v} : Set V) :=
          hAB ▸ ⟨List.mem_cons_of_mem u hwA', hwB⟩
        exact (Set.mem_insert_iff.mp hmem).resolve_left fun hwu ↦ hu_not_A' (hwu ▸ hwA')
      · have hor := hRedges e (List.mem_cons_of_mem _ he)
        simp only [Walk.edges_cons, List.mem_cons] at hor
        rcases hor with (rfl | heA') | heB
        · exact (hnot_ux_R' he).elim
        · exact Or.inl heA'
        · exact Or.inr heB
  refine ⟨P, Q, hP_arc, hQ_arc, hPQ_ne, hdisj_edges, ?_, hinter_verts, hunion_verts, ?_⟩
  · ext e
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Finset.mem_coe,
      SimpleCycle.mem_edges_ofWalk_iff]
    exact hedges_union e
  · intro R hR
    cases R with
    | nil => exact (huv rfl).elim
    | @cons _ x _ hux R' =>
      have hRedges : ∀ e ∈ (Walk.cons hux R').edges, e ∈ P.edges ∨ e ∈ Q.edges := fun e he ↦
        (hedges_union e).mpr ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mp (hR.mem_edges he))
      have hfirst : s(u, x) ∈ P.edges ∨ s(u, x) ∈ Q.edges := hRedges s(u, x) (by simp)
      rcases hfirst with hxP | hxQ
      · exact Or.inl (huniq_step hP_path hinter_verts hux R' hR.isPath hRedges hxP)
      · have hinter_QP : {w : V | w ∈ Q.support} ∩ {w : V | w ∈ P.support} = {u, v} := by
          rw [Set.inter_comm, hinter_verts]
        have hRedges' : ∀ e ∈ (Walk.cons hux R').edges, e ∈ Q.edges ∨ e ∈ P.edges := fun e he ↦
          (hRedges e he).symm
        exact Or.inr (huniq_step hQ_path hinter_QP hux R' hR.isPath hRedges' hxQ)

/-- Every arc $P : u \to v$ of $C$ has a unique complementary arc $Q : u \to v$ in $C$. -/
theorem IsCycleArc.exists_compl {C : SimpleCycle G} {u v : V} {P : G.Walk u v}
    (hP : IsCycleArc C P) :
    ∃ Q : G.Walk u v, IsCycleArc C Q ∧ P ≠ Q ∧
      Disjoint {e : Sym2 V | e ∈ P.edges} {e : Sym2 V | e ∈ Q.edges} ∧
      {e : Sym2 V | e ∈ P.edges} ∪ {e : Sym2 V | e ∈ Q.edges} = (C.edges : Set (Sym2 V)) ∧
      {w : V | w ∈ P.support} ∩ {w : V | w ∈ Q.support} = {u, v} ∧
      {w : V | w ∈ P.support} ∪ {w : V | w ∈ Q.support} = cycleVerts C ∧
      ∀ R : G.Walk u v, IsCycleArc C R → R = P ∨ R = Q := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hne, hdisj, hunionE, hinterV, hunionV, huniq⟩ :=
    exists_compl_arc C hP.start_mem_cycleVerts hP.end_mem_cycleVerts hP.ne
  rcases huniq P hP with rfl | rfl
  · exact ⟨Q₁, hQ₁, hne, hdisj, hunionE, hinterV, hunionV, huniq⟩
  · exact ⟨P₁, hP₁, hne.symm, hdisj.symm, by rw [Set.union_comm, hunionE],
      by rw [Set.inter_comm, hinterV], by rw [Set.union_comm, hunionV],
      fun R hR ↦ (huniq R hR).symm⟩

/-- For any edge subset $F \subseteq E(C)$ and complementary arcs $P, Q$ partitioning $E(C)$, the
loads $|E(P) \cap F|$ and $|E(Q) \cap F|$ sum to $|F|$. -/
theorem add_ncard_inter_of_compl_arcs (C : SimpleCycle G) {F : Finset (Sym2 V)}
    (hF : F ⊆ C.edges) {u v : V} {P Q : G.Walk u v}
    (hdisj : Disjoint {e : Sym2 V | e ∈ P.edges} {e : Sym2 V | e ∈ Q.edges})
    (hunion : {e : Sym2 V | e ∈ P.edges} ∪ {e : Sym2 V | e ∈ Q.edges} = (C.edges : Set (Sym2 V))) :
    ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard +
      ({e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V))).ncard = F.card := by
  set A : Set (Sym2 V) := {e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))
  set B : Set (Sym2 V) := {e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V))
  have hA_fin : A.Finite := F.finite_toSet.subset Set.inter_subset_right
  have hB_fin : B.Finite := F.finite_toSet.subset Set.inter_subset_right
  have hAB_disj : Disjoint A B :=
    hdisj.mono Set.inter_subset_left Set.inter_subset_left
  have hAB_union : A ∪ B = (F : Set (Sym2 V)) := by
    rw [← Set.union_inter_distrib_right, hunion, Set.inter_eq_right.mpr]
    exact Finset.coe_subset.mpr hF
  rw [← Set.ncard_union_eq hAB_disj hA_fin hB_fin, hAB_union, Set.ncard_coe_finset]

private lemma ncard_edges_set_of_isPath {a b : V} {P : G.Walk a b} (hP : P.IsPath) :
    {e : Sym2 V | e ∈ P.edges}.ncard = P.length := by
  classical
  have heq : ({e : Sym2 V | e ∈ P.edges} : Set (Sym2 V)) = (P.edges.toFinset : Set (Sym2 V)) := by
    ext e; simp
  rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hP.isTrail.edges_nodup, P.length_edges]

/-- Complementary arcs $P, Q : u \to v$ of $C$ have lengths summing to `C.length`. -/
theorem add_length_of_compl_arcs (C : SimpleCycle G) {u v : V} {P Q : G.Walk u v}
    (hP : IsCycleArc C P) (hQ : IsCycleArc C Q)
    (hdisj : Disjoint {e : Sym2 V | e ∈ P.edges} {e : Sym2 V | e ∈ Q.edges})
    (hunion : {e : Sym2 V | e ∈ P.edges} ∪ {e : Sym2 V | e ∈ Q.edges} = (C.edges : Set (Sym2 V))) :
    P.length + Q.length = C.length := by
  have hsum := add_ncard_inter_of_compl_arcs C Finset.Subset.rfl hdisj hunion
  have hP_inter : {e : Sym2 V | e ∈ P.edges} ∩ (C.edges : Set (Sym2 V)) =
      {e : Sym2 V | e ∈ P.edges} :=
    Set.inter_eq_left.mpr fun _ he ↦ hP.mem_edges he
  have hQ_inter : {e : Sym2 V | e ∈ Q.edges} ∩ (C.edges : Set (Sym2 V)) =
      {e : Sym2 V | e ∈ Q.edges} :=
    Set.inter_eq_left.mpr fun _ he ↦ hQ.mem_edges he
  rw [hP_inter, hQ_inter, ncard_edges_set_of_isPath hP.isPath,
    ncard_edges_set_of_isPath hQ.isPath] at hsum
  exact hsum

/-- Every arc of `C` has length strictly less than `C.length`. -/
theorem IsCycleArc.length_lt {C : SimpleCycle G} {u v : V} {P : G.Walk u v}
    (hP : IsCycleArc C P) : P.length < C.length := by
  obtain ⟨Q, hQ, _, hdisj, hunion, _, _, _⟩ := hP.exists_compl
  have hsum := add_length_of_compl_arcs C hP hQ hdisj hunion
  have hpos := hQ.length_pos
  omega

/-- Intrinsic shortest-path distance $d_C(u, v)$ along an unoriented simple cycle $C$: equal to $0$
when $u = v$, and when $u, v \in V(C)$ are distinct, equal to $\min(|E(P)|, |E(Q)|)$ over the two
arcs $P, Q$ of $C$ between $u$ and $v$. -/
noncomputable def cycleDist (C : SimpleCycle G) (u v : V) : ℕ :=
  sInf {n : ℕ | (u = v ∧ n = 0) ∨ ∃ P : G.Walk u v, IsCycleArc C P ∧ P.length = n}

/-- Definitional expansion of `Papers.arxiv_2306_13282.cycleDist`. -/
theorem cycleDist_def (C : SimpleCycle G) (u v : V) :
    cycleDist C u v =
      sInf {n : ℕ | (u = v ∧ n = 0) ∨ ∃ P : G.Walk u v, IsCycleArc C P ∧ P.length = n} := by
  unfold cycleDist
  rfl

/-- Intrinsic cycle distance from a vertex to itself is `0`. -/
@[simp, grind =]
theorem cycleDist_self (C : SimpleCycle G) (u : V) : cycleDist C u u = 0 := by
  rw [cycleDist_def]
  have hset :
      {n : ℕ | (u = u ∧ n = 0) ∨ ∃ P : G.Walk u u, IsCycleArc C P ∧ P.length = n} = {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, true_and, Set.mem_singleton_iff, or_iff_left_iff_imp]
    rintro ⟨P, hP, _⟩
    exact (hP.ne rfl).elim
  rw [hset, csInf_singleton]

/-- Intrinsic cycle distance is symmetric. -/
theorem cycleDist_comm (C : SimpleCycle G) (u v : V) : cycleDist C u v = cycleDist C v u := by
  rw [cycleDist_def, cycleDist_def]
  congr 1
  ext n
  refine ⟨?_, ?_⟩ <;> rintro (⟨huv, hn⟩ | ⟨P, hP, hlen⟩)
  · exact Or.inl ⟨huv.symm, hn⟩
  · exact Or.inr ⟨P.reverse, hP.reverse, by simpa using hlen⟩
  · exact Or.inl ⟨huv.symm, hn⟩
  · exact Or.inr ⟨P.reverse, hP.reverse, by simpa using hlen⟩

/-- For complementary arcs $P, Q : u \to v$ of $C$ exhausting all arcs between $u$ and $v$,
`cycleDist C u v = min P.length Q.length`. -/
theorem cycleDist_eq_min_of_arcs (C : SimpleCycle G) {u v : V} {P Q : G.Walk u v}
    (hP : IsCycleArc C P) (hQ : IsCycleArc C Q)
    (huniq : ∀ R : G.Walk u v, IsCycleArc C R → R = P ∨ R = Q) :
    cycleDist C u v = min P.length Q.length := by
  rw [cycleDist_def]
  have hset : {n : ℕ | (u = v ∧ n = 0) ∨ ∃ R : G.Walk u v, IsCycleArc C R ∧ R.length = n} =
      {P.length, Q.length} := by
    ext n
    simp only [Set.mem_ofPred_eq, hP.ne, false_and, false_or, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨R, hR, hlen⟩ ↦ ?_, ?_⟩
    · rcases huniq R hR with rfl | rfl
      · exact Or.inl hlen.symm
      · exact Or.inr hlen.symm
    · rintro (rfl | rfl)
      · exact ⟨P, hP, rfl⟩
      · exact ⟨Q, hQ, rfl⟩
  rw [hset]
  exact le_antisymm
    (le_min (Nat.sInf_le (Set.mem_insert _ _))
      (Nat.sInf_le (Set.mem_insert_of_mem _ rfl)))
    (by
      have hmem : sInf ({P.length, Q.length} : Set ℕ) ∈ ({P.length, Q.length} : Set ℕ) :=
        Nat.sInf_mem ⟨P.length, Set.mem_insert _ _⟩
      rcases hmem with h | h <;> simp [h])

/-- Every arc $P : u \to v$ of $C$ has length at least `cycleDist C u v`. -/
theorem cycleDist_le_length_of_isCycleArc {C : SimpleCycle G} {u v : V} {P : G.Walk u v}
    (hP : IsCycleArc C P) : cycleDist C u v ≤ P.length := by
  rw [cycleDist_def]
  exact Nat.sInf_le (Or.inr ⟨P, hP, rfl⟩)

/-- For distinct $u, v \in V(C)$, `0 < cycleDist C u v`. -/
theorem cycleDist_pos_of_ne {C : SimpleCycle G} {u v : V} (hu : u ∈ cycleVerts C)
    (hv : v ∈ cycleVerts C) (huv : u ≠ v) : 0 < cycleDist C u v := by
  obtain ⟨P, Q, hP, hQ, _, _, _, _, _, huniq⟩ := exists_compl_arc C hu hv huv
  rw [cycleDist_eq_min_of_arcs C hP hQ huniq, lt_min_iff]
  exact ⟨hP.length_pos, hQ.length_pos⟩

/-- Extended graph distance is bounded above by intrinsic cycle distance on `cycleVerts C`. -/
theorem edist_le_cycleDist {C : SimpleCycle G} {u v : V} (hu : u ∈ cycleVerts C)
    (hv : v ∈ cycleVerts C) : G.edist u v ≤ cycleDist C u v := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · obtain ⟨P, Q, hP, hQ, _, _, _, _, _, huniq⟩ := exists_compl_arc C hu hv huv
    rw [cycleDist_eq_min_of_arcs C hP hQ huniq]
    rcases min_cases P.length Q.length with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; exact edist_le P
    · rw [hmin]; exact edist_le Q

/-- Graph distance is bounded above by intrinsic cycle distance on `cycleVerts C`. -/
theorem dist_le_cycleDist {C : SimpleCycle G} {u v : V} (hu : u ∈ cycleVerts C)
    (hv : v ∈ cycleVerts C) : G.dist u v ≤ cycleDist C u v := by
  have hreach := reachable_of_mem_cycleVerts hu hv
  have hed := edist_le_cycleDist hu hv
  rwa [← hreach.coe_dist_eq_edist, Nat.cast_le] at hed

/-- Twice the cycle distance between any two vertices of `C` is at most `C.length`. -/
theorem two_mul_cycleDist_le_length {C : SimpleCycle G} {u v : V} (hu : u ∈ cycleVerts C)
    (hv : v ∈ cycleVerts C) : 2 * cycleDist C u v ≤ C.length := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · obtain ⟨P, Q, hP, hQ, _, hdisj, hunion, _, _, huniq⟩ := exists_compl_arc C hu hv huv
    rw [cycleDist_eq_min_of_arcs C hP hQ huniq, ← add_length_of_compl_arcs C hP hQ hdisj hunion]
    omega

/-- An unoriented simple cycle $C$ of $G$ is *geodesic* in $G$ (`main.tex:125–126`) if for all
$u, v \in V(C)$, their shortest-walk distance in $G$ equals their intrinsic cycle distance
$d_C(u, v)$. -/
def IsGeodesicCycle (C : SimpleCycle G) : Prop :=
  ∀ u ∈ cycleVerts C, ∀ v ∈ cycleVerts C, G.dist u v = cycleDist C u v

/-- Definitional expansion of `Papers.arxiv_2306_13282.IsGeodesicCycle`. -/
theorem isGeodesicCycle_def (C : SimpleCycle G) :
    IsGeodesicCycle C =
      ∀ u ∈ cycleVerts C, ∀ v ∈ cycleVerts C, G.dist u v = cycleDist C u v := by
  unfold IsGeodesicCycle
  rfl

/-- Characterization of `Papers.arxiv_2306_13282.IsGeodesicCycle`. -/
@[simp, grind =]
theorem isGeodesicCycle_iff {C : SimpleCycle G} :
    IsGeodesicCycle C ↔
      ∀ u ∈ cycleVerts C, ∀ v ∈ cycleVerts C, G.dist u v = cycleDist C u v := Iff.rfl

/-- `ℕ∞`-distance characterization of `Papers.arxiv_2306_13282.IsGeodesicCycle`. -/
theorem isGeodesicCycle_iff_edist {C : SimpleCycle G} :
    IsGeodesicCycle C ↔
      ∀ u ∈ cycleVerts C, ∀ v ∈ cycleVerts C, G.edist u v = cycleDist C u v := by
  rw [isGeodesicCycle_iff]
  refine ⟨fun h u hu v hv ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · rw [← (reachable_of_mem_cycleVerts hu hv).coe_dist_eq_edist, h u hu v hv]
  · have heq := h u hu v hv
    rw [← (reachable_of_mem_cycleVerts hu hv).coe_dist_eq_edist] at heq
    exact Nat.cast_injective heq

/-- Every geodesic cycle in `G` is an induced subgraph (`main.tex:144`): two vertices of `C` are
adjacent in `G` if and only if the edge joining them belongs to `C.edges`. -/
theorem IsGeodesicCycle.adj_iff_mem_edges {C : SimpleCycle G} (hC : IsGeodesicCycle C) {u v : V}
    (hu : u ∈ cycleVerts C) (hv : v ∈ cycleVerts C) : G.Adj u v ↔ s(u, v) ∈ C.edges := by
  refine ⟨fun hadj ↦ ?_, fun hmem ↦ C.edges_subset_edgeSet hmem⟩
  obtain ⟨P, Q, hP, hQ, _, _, _, _, _, huniq⟩ := exists_compl_arc C hu hv hadj.ne
  have hdist1 : cycleDist C u v = 1 := by
    rw [← hC u hu v hv]
    exact dist_eq_one_iff_adj.mpr hadj
  rw [cycleDist_eq_min_of_arcs C hP hQ huniq] at hdist1
  have hor : P.length = 1 ∨ Q.length = 1 := by omega
  have hlen_one_mem : ∀ {R : G.Walk u v}, IsCycleArc C R → R.length = 1 → s(u, v) ∈ C.edges := by
    intro R hR hlen
    cases R with
    | nil => simp at hlen
    | cons h rest =>
      simp only [Walk.length_cons, Nat.add_eq_right, Walk.length_eq_zero_iff] at hlen
      obtain ⟨rfl, _⟩ := hlen
      exact hR.mem_edges (by simp)
  rcases hor with hP1 | hQ1
  · exact hlen_one_mem hP hP1
  · exact hlen_one_mem hQ hQ1

/-- Every simple cycle of length $3$ (triangle) in any simple graph is geodesic. -/
theorem isGeodesicCycle_of_length_eq_three {C : SimpleCycle G} (hlen : C.length = 3) :
    IsGeodesicCycle C := by
  intro u hu v hv
  rcases eq_or_ne u v with rfl | huv
  · simp
  · have hpos : 0 < G.dist u v := (reachable_of_mem_cycleVerts hu hv).pos_dist_of_ne huv
    have hle1 : G.dist u v ≤ cycleDist C u v := dist_le_cycleDist hu hv
    have hle2 : 2 * cycleDist C u v ≤ 3 := hlen ▸ two_mul_cycleDist_le_length hu hv
    omega

end CycleArcsAndGeodesicCycles

/-! ### 2. Loaded Cycles, Geodesic Loaded Cycles, and `glc(G)` -/

section LoadedCyclesAndGlc

variable {V : Type*} {G : SimpleGraph V}

/-- A pair $(C, F)$ is a *loaded cycle* of $G$ (`main.tex:165–166`) if $C$ is an unoriented simple
cycle of $G$ and $F \subseteq E(C)$. -/
def IsLoadedCycle (C : SimpleCycle G) (F : Finset (Sym2 V)) : Prop :=
  F ⊆ C.edges

/-- Definitional expansion of `Papers.arxiv_2306_13282.IsLoadedCycle`. -/
theorem isLoadedCycle_def (C : SimpleCycle G) (F : Finset (Sym2 V)) :
    IsLoadedCycle C F = (F ⊆ C.edges) := by
  unfold IsLoadedCycle
  rfl

/-- Characterization of `Papers.arxiv_2306_13282.IsLoadedCycle`. -/
@[simp, grind =]
theorem isLoadedCycle_iff {C : SimpleCycle G} {F : Finset (Sym2 V)} :
    IsLoadedCycle C F ↔ F ⊆ C.edges := Iff.rfl

/-- Loaded cycle distance $d_{C, F}(u, v)$ (`main.tex:166–168`): equal to $0$ when $u = v$, and
equal to $\min(|E(P) \cap F|, |E(Q) \cap F|)$ over the two arcs $P, Q$ of $C$ between $u$ and $v$
when $u, v \in V(C)$ are distinct. -/
noncomputable def loadedCycleDist (C : SimpleCycle G) (F : Finset (Sym2 V)) (u v : V) : ℕ :=
  sInf {k : ℕ | (u = v ∧ k = 0) ∨
    ∃ P : G.Walk u v, IsCycleArc C P ∧ ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard = k}

/-- Definitional expansion of `Papers.arxiv_2306_13282.loadedCycleDist`. -/
theorem loadedCycleDist_def (C : SimpleCycle G) (F : Finset (Sym2 V)) (u v : V) :
    loadedCycleDist C F u v = sInf {k : ℕ | (u = v ∧ k = 0) ∨
      ∃ P : G.Walk u v, IsCycleArc C P ∧
        ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard = k} := by
  unfold loadedCycleDist
  rfl

/-- Loaded cycle distance from any vertex to itself is `0`. -/
@[simp, grind =]
theorem loadedCycleDist_self (C : SimpleCycle G) (F : Finset (Sym2 V)) (u : V) :
    loadedCycleDist C F u u = 0 := by
  rw [loadedCycleDist_def]
  have hset : {k : ℕ | (u = u ∧ k = 0) ∨
      ∃ P : G.Walk u u, IsCycleArc C P ∧
        ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard = k} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, true_and, Set.mem_singleton_iff, or_iff_left_iff_imp]
    rintro ⟨P, hP, _⟩
    exact (hP.ne rfl).elim
  rw [hset, csInf_singleton]

/-- Loaded cycle distance is symmetric in `u` and `v`. -/
theorem loadedCycleDist_comm (C : SimpleCycle G) (F : Finset (Sym2 V)) (u v : V) :
    loadedCycleDist C F u v = loadedCycleDist C F v u := by
  rw [loadedCycleDist_def, loadedCycleDist_def]
  congr 1
  ext k
  refine ⟨?_, ?_⟩ <;> rintro (⟨huv, hk⟩ | ⟨P, hP, hcard⟩)
  · exact Or.inl ⟨huv.symm, hk⟩
  · refine Or.inr ⟨P.reverse, hP.reverse, ?_⟩
    have heq : {e : Sym2 V | e ∈ P.reverse.edges} = {e : Sym2 V | e ∈ P.edges} := by ext e; simp
    rwa [heq]
  · exact Or.inl ⟨huv.symm, hk⟩
  · refine Or.inr ⟨P.reverse, hP.reverse, ?_⟩
    have heq : {e : Sym2 V | e ∈ P.reverse.edges} = {e : Sym2 V | e ∈ P.edges} := by ext e; simp
    rwa [heq]

/-- On complementary arcs $P, Q : u \to v$ of $C$, `loadedCycleDist C F u v` equals the minimum of
their edge-load cardinalities $|E(P) \cap F|$ and $|E(Q) \cap F|$. -/
theorem loadedCycleDist_eq_min_of_arcs (C : SimpleCycle G) (F : Finset (Sym2 V)) {u v : V}
    {P Q : G.Walk u v} (hP : IsCycleArc C P) (hQ : IsCycleArc C Q)
    (huniq : ∀ R : G.Walk u v, IsCycleArc C R → R = P ∨ R = Q) :
    loadedCycleDist C F u v =
      min ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard
        ({e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V))).ncard := by
  rw [loadedCycleDist_def]
  set a := ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard
  set b := ({e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V))).ncard
  have hset : {k : ℕ | (u = v ∧ k = 0) ∨
      ∃ R : G.Walk u v, IsCycleArc C R ∧
        ({e : Sym2 V | e ∈ R.edges} ∩ (F : Set (Sym2 V))).ncard = k} = {a, b} := by
    ext k
    simp only [Set.mem_ofPred_eq, hP.ne, false_and, false_or, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨R, hR, hk⟩ ↦ ?_, ?_⟩
    · rcases huniq R hR with rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr hk.symm
    · rintro (rfl | rfl)
      · exact ⟨P, hP, rfl⟩
      · exact ⟨Q, hQ, rfl⟩
  rw [hset]
  exact le_antisymm
    (le_min (Nat.sInf_le (Set.mem_insert _ _))
      (Nat.sInf_le (Set.mem_insert_of_mem _ rfl)))
    (by
      have hmem : sInf ({a, b} : Set ℕ) ∈ ({a, b} : Set ℕ) :=
        Nat.sInf_mem ⟨a, Set.mem_insert _ _⟩
      rcases hmem with h | h <;> simp [h])

/-- Every arc $P : u \to v$ of $C$ upper-bounds `loadedCycleDist C F u v` by $|E(P) \cap F|$. -/
theorem loadedCycleDist_le_ncard_of_isCycleArc {C : SimpleCycle G} (F : Finset (Sym2 V)) {u v : V}
    {P : G.Walk u v} (hP : IsCycleArc C P) :
    loadedCycleDist C F u v ≤ ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard := by
  rw [loadedCycleDist_def]
  exact Nat.sInf_le (Or.inr ⟨P, hP, rfl⟩)

/-- With empty load $F = \emptyset$, `loadedCycleDist C ∅ u v = 0` for all $u, v$. -/
@[simp, grind =]
theorem loadedCycleDist_empty (C : SimpleCycle G) (u v : V) :
    loadedCycleDist C ∅ u v = 0 := by
  rw [loadedCycleDist_def]
  by_cases hne : ({k : ℕ | (u = v ∧ k = 0) ∨
      ∃ P : G.Walk u v, IsCycleArc C P ∧
        ({e : Sym2 V | e ∈ P.edges} ∩ ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).ncard = k}).Nonempty
  · have hsub : {k : ℕ | (u = v ∧ k = 0) ∨
        ∃ P : G.Walk u v, IsCycleArc C P ∧
          ({e : Sym2 V | e ∈ P.edges} ∩ ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).ncard = k} ⊆
        {0} := by
      rintro k (⟨_, rfl⟩ | ⟨_, _, rfl⟩) <;> simp
    have hmem : sInf {k : ℕ | (u = v ∧ k = 0) ∨
        ∃ P : G.Walk u v, IsCycleArc C P ∧
          ({e : Sym2 V | e ∈ P.edges} ∩ ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).ncard = k} ∈
        ({0} : Set ℕ) :=
      hsub (Nat.sInf_mem hne)
    exact Set.mem_singleton_iff.mp hmem
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]

/-- With full load $F = E(C)$, `loadedCycleDist C C.edges u v` coincides with `cycleDist C u v`. -/
@[simp, grind =]
theorem loadedCycleDist_edges_eq_cycleDist (C : SimpleCycle G) (u v : V) :
    loadedCycleDist C C.edges u v = cycleDist C u v := by
  rw [loadedCycleDist_def, cycleDist_def]
  congr 1
  ext k
  refine or_congr_right ⟨fun ⟨P, hP, hk⟩ ↦ ⟨P, hP, ?_⟩, fun ⟨P, hP, hk⟩ ↦ ⟨P, hP, ?_⟩⟩
  · have hinter : {e : Sym2 V | e ∈ P.edges} ∩ (C.edges : Set (Sym2 V)) =
        {e : Sym2 V | e ∈ P.edges} :=
      Set.inter_eq_left.mpr fun _ he ↦ hP.mem_edges he
    rw [hinter] at hk
    classical
    have heq : ({e : Sym2 V | e ∈ P.edges} : Set (Sym2 V)) = (P.edges.toFinset : Set (Sym2 V)) := by
      ext e; simp
    rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hP.isPath.isTrail.edges_nodup,
      P.length_edges] at hk
    exact hk
  · have hinter : {e : Sym2 V | e ∈ P.edges} ∩ (C.edges : Set (Sym2 V)) =
        {e : Sym2 V | e ∈ P.edges} :=
      Set.inter_eq_left.mpr fun _ he ↦ hP.mem_edges he
    rw [hinter]
    classical
    have heq : ({e : Sym2 V | e ∈ P.edges} : Set (Sym2 V)) = (P.edges.toFinset : Set (Sym2 V)) := by
      ext e; simp
    rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hP.isPath.isTrail.edges_nodup,
      P.length_edges]
    exact hk

/-- Monotonicity of `loadedCycleDist` in the load $F$ on `cycleVerts C`. -/
theorem loadedCycleDist_mono {C : SimpleCycle G} {F₁ F₂ : Finset (Sym2 V)} (hF : F₁ ⊆ F₂)
    {u v : V} (hu : u ∈ cycleVerts C) (hv : v ∈ cycleVerts C) :
    loadedCycleDist C F₁ u v ≤ loadedCycleDist C F₂ u v := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · obtain ⟨P, Q, hP, hQ, _, _, _, _, _, huniq⟩ := exists_compl_arc C hu hv huv
    rw [loadedCycleDist_eq_min_of_arcs C F₁ hP hQ huniq,
      loadedCycleDist_eq_min_of_arcs C F₂ hP hQ huniq]
    have hleP : ({e : Sym2 V | e ∈ P.edges} ∩ (F₁ : Set (Sym2 V))).ncard ≤
        ({e : Sym2 V | e ∈ P.edges} ∩ (F₂ : Set (Sym2 V))).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hF))
        (F₂.finite_toSet.subset Set.inter_subset_right)
    have hleQ : ({e : Sym2 V | e ∈ Q.edges} ∩ (F₁ : Set (Sym2 V))).ncard ≤
        ({e : Sym2 V | e ∈ Q.edges} ∩ (F₂ : Set (Sym2 V))).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hF))
        (F₂.finite_toSet.subset Set.inter_subset_right)
    omega

/-- For any loaded cycle $(C, F)$ and $u, v \in V(C)$, $2 d_{C, F}(u, v) \le |F|$. -/
theorem two_mul_loadedCycleDist_le_card {C : SimpleCycle G} {F : Finset (Sym2 V)}
    (hF : F ⊆ C.edges) {u v : V} (hu : u ∈ cycleVerts C) (hv : v ∈ cycleVerts C) :
    2 * loadedCycleDist C F u v ≤ F.card := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · obtain ⟨P, Q, hP, hQ, _, hdisj, hunion, _, _, huniq⟩ := exists_compl_arc C hu hv huv
    rw [loadedCycleDist_eq_min_of_arcs C F hP hQ huniq,
      ← add_ncard_inter_of_compl_arcs C hF hdisj hunion]
    omega

/-- A pair $(C, F)$ is a *geodesic loaded cycle* in $G$ (`main.tex:165–169`) if $F \subseteq E(C)$
and $d_{C, F}(u, v) \le d_G(u, v)$ for all $u, v \in V(C)$. -/
def IsGeodesicLoadedCycle (G : SimpleGraph V) (C : SimpleCycle G) (F : Finset (Sym2 V)) : Prop :=
  F ⊆ C.edges ∧
    ∀ u ∈ cycleVerts C, ∀ v ∈ cycleVerts C, (loadedCycleDist C F u v : ℕ∞) ≤ G.edist u v

/-- Definitional expansion of `Papers.arxiv_2306_13282.IsGeodesicLoadedCycle`. -/
theorem isGeodesicLoadedCycle_def (G : SimpleGraph V) (C : SimpleCycle G)
    (F : Finset (Sym2 V)) :
    IsGeodesicLoadedCycle G C F =
      (F ⊆ C.edges ∧
        ∀ u ∈ cycleVerts C, ∀ v ∈ cycleVerts C, (loadedCycleDist C F u v : ℕ∞) ≤ G.edist u v) := by
  unfold IsGeodesicLoadedCycle
  rfl

/-- Characterization of `Papers.arxiv_2306_13282.IsGeodesicLoadedCycle`. -/
@[simp, grind =]
theorem isGeodesicLoadedCycle_iff {C : SimpleCycle G} {F : Finset (Sym2 V)} :
    IsGeodesicLoadedCycle G C F ↔
      F ⊆ C.edges ∧
        ∀ u ∈ cycleVerts C, ∀ v ∈ cycleVerts C, (loadedCycleDist C F u v : ℕ∞) ≤ G.edist u v :=
  Iff.rfl

/-- Finite `ℕ`-distance characterization of `Papers.arxiv_2306_13282.IsGeodesicLoadedCycle`. -/
theorem isGeodesicLoadedCycle_iff_dist {C : SimpleCycle G} {F : Finset (Sym2 V)} :
    IsGeodesicLoadedCycle G C F ↔
      F ⊆ C.edges ∧
        ∀ u ∈ cycleVerts C, ∀ v ∈ cycleVerts C, loadedCycleDist C F u v ≤ G.dist u v := by
  rw [isGeodesicLoadedCycle_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · have hed := h u hu v hv
    rwa [← (reachable_of_mem_cycleVerts hu hv).coe_dist_eq_edist, Nat.cast_le] at hed
  · rw [← (reachable_of_mem_cycleVerts hu hv).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (h u hu v hv)

/-- Every geodesic loaded cycle $(C, F)$ is a loaded cycle ($F \subseteq E(C)$). -/
theorem IsGeodesicLoadedCycle.subset_edges {C : SimpleCycle G} {F : Finset (Sym2 V)}
    (h : IsGeodesicLoadedCycle G C F) : F ⊆ C.edges := h.1

/-- Passing to a subset of the load preserves being a geodesic loaded cycle. -/
theorem IsGeodesicLoadedCycle.mono_subset {C : SimpleCycle G} {F₁ F₂ : Finset (Sym2 V)}
    (h : IsGeodesicLoadedCycle G C F₂) (hsub : F₁ ⊆ F₂) : IsGeodesicLoadedCycle G C F₁ := by
  rw [isGeodesicLoadedCycle_iff_dist] at h ⊢
  exact ⟨hsub.trans h.1, fun u hu v hv ↦ (loadedCycleDist_mono hsub hu hv).trans (h.2 u hu v hv)⟩

/-- Every cycle $C$ with empty load $\emptyset$ is a geodesic loaded cycle. -/
theorem isGeodesicLoadedCycle_empty (C : SimpleCycle G) : IsGeodesicLoadedCycle G C ∅ :=
  ⟨Finset.empty_subset _, fun _ _ _ _ ↦ by simp⟩

/-- A cycle $C$ with full load $F = E(C)$ is a geodesic loaded cycle iff $C$ is a geodesic cycle
(`main.tex:169`). -/
theorem isGeodesicLoadedCycle_edges_iff (C : SimpleCycle G) :
    IsGeodesicLoadedCycle G C C.edges ↔ IsGeodesicCycle C := by
  rw [isGeodesicLoadedCycle_iff_dist, isGeodesicCycle_iff]
  simp only [Finset.Subset.rfl, true_and, loadedCycleDist_edges_eq_cycleDist]
  refine ⟨fun h u hu v hv ↦ le_antisymm (dist_le_cycleDist hu hv) (h u hu v hv),
    fun h u hu v hv ↦ (h u hu v hv).ge⟩

/-- Every simple cycle $C$ of $G$ admits a geodesic loaded cycle $(C, F)$ with $|F| = 3$. -/
theorem exists_isGeodesicLoadedCycle_card_three (C : SimpleCycle G) :
    ∃ F : Finset (Sym2 V), IsGeodesicLoadedCycle G C F ∧ F.card = 3 := by
  obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq C.three_le_length
  refine ⟨F, isGeodesicLoadedCycle_iff_dist.mpr ⟨hF_sub, fun u hu v hv ↦ ?_⟩, hF_card⟩
  rcases eq_or_ne u v with rfl | huv
  · simp
  · have hpos : 0 < G.dist u v := (reachable_of_mem_cycleVerts hu hv).pos_dist_of_ne huv
    have h2 : 2 * loadedCycleDist C F u v ≤ 3 :=
      hF_card ▸ two_mul_loadedCycleDist_le_card hF_sub hu hv
    omega

/-- Maximum load $\mathrm{glc}(G) \in \mathbb{N}_\infty$ over all geodesic loaded cycles $(C, F)$
of $G$, equal to $0$ when $G$ is acyclic (`main.tex:181–183`). -/
noncomputable def glc (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (C : SimpleCycle G) (F : {F : Finset (Sym2 V) // IsGeodesicLoadedCycle G C F}),
    (F.1.card : ℕ∞)

/-- Definitional expansion of `Papers.arxiv_2306_13282.glc`. -/
theorem glc_def (G : SimpleGraph V) :
    glc G = ⨆ (C : SimpleCycle G) (F : {F : Finset (Sym2 V) // IsGeodesicLoadedCycle G C F}),
      (F.1.card : ℕ∞) := by
  unfold glc
  rfl

/-- Every geodesic loaded cycle $(C, F)$ has load $|F| \le \mathrm{glc}(G)$. -/
theorem le_glc_of_isGeodesicLoadedCycle {C : SimpleCycle G} {F : Finset (Sym2 V)}
    (h : IsGeodesicLoadedCycle G C F) : (F.card : ℕ∞) ≤ glc G := by
  rw [glc_def]
  exact le_iSup₂_of_le C ⟨F, h⟩ le_rfl

/-- Upper-bound characterization of `glc G`. -/
theorem glc_le_iff (G : SimpleGraph V) (k : ℕ∞) :
    glc G ≤ k ↔ ∀ (C : SimpleCycle G) (F : Finset (Sym2 V)),
      IsGeodesicLoadedCycle G C F → (F.card : ℕ∞) ≤ k := by
  rw [glc_def, iSup₂_le_iff]
  exact ⟨fun h C F hF ↦ h C ⟨F, hF⟩, fun h C ⟨F, hF⟩ ↦ h C F hF⟩

/-- An acyclic simple graph has $\mathrm{glc}(G) = 0$ (`main.tex:182`). -/
theorem glc_eq_zero_of_isAcyclic (hG : G.IsAcyclic) : glc G = 0 := by
  refine le_antisymm ((glc_le_iff G 0).mpr fun C _ _ ↦ ?_) (bot_le : 0 ≤ glc G)
  obtain ⟨_, c, hc, _⟩ := C.exists_ofWalk_eq
  exact (hG c hc).elim

/-- Any simple cycle $C$ in $G$ witnesses $3 \le \mathrm{glc}(G)$. -/
theorem three_le_glc_of_simpleCycle (C : SimpleCycle G) : (3 : ℕ∞) ≤ glc G := by
  obtain ⟨F, hF, hcard⟩ := exists_isGeodesicLoadedCycle_card_three C
  have hle : (F.card : ℕ∞) ≤ glc G := le_glc_of_isGeodesicLoadedCycle hF
  rwa [hcard] at hle

/-- Every non-acyclic simple graph satisfies $3 \le \mathrm{glc}(G)$. -/
theorem three_le_glc_of_not_isAcyclic (hG : ¬ G.IsAcyclic) : (3 : ℕ∞) ≤ glc G := by
  rw [IsAcyclic] at hG
  push Not at hG
  obtain ⟨_, c, hc⟩ := hG
  exact three_le_glc_of_simpleCycle (SimpleCycle.ofWalk c hc)

/-- A simple graph has $\mathrm{glc}(G) = 0$ if and only if it is acyclic. -/
theorem glc_eq_zero_iff_isAcyclic (G : SimpleGraph V) : glc G = 0 ↔ G.IsAcyclic := by
  refine ⟨fun h0 ↦ by_contra fun hnot ↦ ?_, glc_eq_zero_of_isAcyclic⟩
  have h3 := three_le_glc_of_not_isAcyclic hnot
  rw [h0] at h3
  exact absurd h3 (by decide)

end LoadedCyclesAndGlc

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section CycleWitnesses

/-- Positive witness on `Fin 3`: the canonical triangle `SimpleCycle.ofWalk` in `cycleGraph 3`
is a geodesic cycle, and with its full edge set forms a geodesic loaded cycle of load `3`. -/
theorem isGeodesicCycle_triangleSimpleCycle :
    ∃ C : SimpleCycle (cycleGraph 3),
      IsGeodesicCycle C ∧ IsGeodesicLoadedCycle (cycleGraph 3) C C.edges ∧ C.edges.card = 3 := by
  let c : (cycleGraph 3).Walk 0 0 :=
    Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide) 0)
      (Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide) 1)
        (Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide) 2) Walk.nil))
  have hc : c.IsCycle := by
    dsimp [c]
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, by decide⟩
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.of_adj _, by decide⟩
  let C : SimpleCycle (cycleGraph 3) := SimpleCycle.ofWalk c hc
  have hlen : C.length = 3 := by
    rw [SimpleCycle.length_ofWalk]
    rfl
  have hgeo : IsGeodesicCycle C := isGeodesicCycle_of_length_eq_three hlen
  exact ⟨C, hgeo, (isGeodesicLoadedCycle_edges_iff C).mpr hgeo, hlen⟩

/-- Negative witness on `Fin 4`: the chorded $4$-cycle `0 - 1 - 2 - 3 - 0` in $K_4$ is neither a
geodesic cycle nor a geodesic loaded cycle with full load, because the chord `s(0, 2)` is present
in $K_4$ outside the cycle. -/
theorem not_isGeodesicCycle_chordedFourCycle :
    ∃ C : SimpleCycle (⊤ : SimpleGraph (Fin 4)),
      ¬ IsGeodesicCycle C ∧ ¬ IsGeodesicLoadedCycle (⊤ : SimpleGraph (Fin 4)) C C.edges := by
  let c : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
    Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
        (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
          (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0) Walk.nil)))
  have hc : c.IsCycle := by
    dsimp [c]
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, by decide⟩
    rw [Walk.cons_isPath_iff]
    refine ⟨?_, by decide⟩
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.of_adj _, by decide⟩
  let C : SimpleCycle (⊤ : SimpleGraph (Fin 4)) := SimpleCycle.ofWalk c hc
  have hnot_geo : ¬ IsGeodesicCycle C := by
    intro hgeo
    have h0 : (0 : Fin 4) ∈ cycleVerts C := by
      rw [mem_cycleVerts_ofWalk_iff]
      decide
    have h2 : (2 : Fin 4) ∈ cycleVerts C := by
      rw [mem_cycleVerts_ofWalk_iff]
      decide
    have hmem : s((0 : Fin 4), 2) ∈ C.edges :=
      (hgeo.adj_iff_mem_edges h0 h2).mp (by decide)
    rw [SimpleCycle.mem_edges_ofWalk_iff] at hmem
    exact absurd hmem (by decide)
  exact ⟨C, hnot_geo, mt (isGeodesicLoadedCycle_edges_iff C).mp hnot_geo⟩

end CycleWitnesses

end Papers.arxiv_2306_13282
