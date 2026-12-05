module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine W. Bang, Vanessa Didelez, "Do we
   become wiser with time? On causal equivalence with tiered background knowledge",
   arXiv:2306.01638 (v1), https://arxiv.org/abs/2306.01638. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01638.Comparison

/-!
# Illustrative Examples and Cohort Study Graph (`arXiv:2306.01638v1`, Sections 2 and 4)

Formalizes all illustrative examples from Bang and Didelez (`arXiv:2306.01638v1`):

- **Example 1**: two-node tiered ordering on `Fin 2`, empty vs adjacent
  CPDAG orientation.
- **Example 2 (`\label{example:constructTMPDAG}`, Figures `\ref{fig.dag1}`–`\ref{fig.est1}`)**:
  7-node DAG `ex2Dag` on `Fin 7` (`A..G`), CPDAG `ex2Cpdag` (2 directed, 5 undirected), and tiered
  MPDAG `ex2Mpdag` (6 directed, 1 undirected) under `τ = (1, 1, 2, 2, 2, 3, 3)`.
- **Example 3 (`\label{example:mainthm}`, Figure `\ref{fig:cu}`)**: equivalence and redundancy of
  `τ` relative to `τ' = (1, 1, 2, 2, 2, 2, 2)`, verifying the two earliest unshielded paths and
  absence of fully shielded edges.
- **Example 4**: comparison of `τ₁ = (1, 1, 2, 3, 3, 4, 5)` and
  `τ₂ = (1, 1, 1, 2, 2, 3, 4)`, showing early tiers yield strict informativeness despite fewer
  total tiers (`τ, τ'` vs `τ₂`).
- **Example 5**: complete 3-node undirected CPDAG on `Fin 3` (`K_3`), where all
  edges are fully shielded, with four distinct MPDAGs, incomparability of `τ_γ, τ_δ`, and strict
  ordering under `τ_α` and over `τ_β`.
- **Practical example (Section 4.4, Figure `\ref{fig:practicalexample}`)**: 9-node cohort study
  graph on `Fin 9` (`A..I`), verifying that wave 1–2 ordering adds exactly two directed edges
  (`A → E`, `E → G`) and that splitting `A < B < {C..I}` orients every edge of the graph.

## Main declarations

- Example 1: `ex1EmptyCpdag_mpdag`, `ex1AdjCpdag_mpdag`
- Example 2: `ex2Cpdag_eq_essentialGraph`, `ex2Mpdag_eq_essentialMPDAG`
- Example 3: `ex3_earliest_paths`, `ex3_no_fullyShielded`, `ex3_knowledgeEquiv_and_redundant`
- Example 4: `ex4_mpdag_diff`, `ex4_strictlyMoreInformative`
- Example 5: `ex5_distinct_and_informative`
- Practical example: `pracCpdag_eq_essentialGraph`, `pracMpdagWave_eq_essentialMPDAG`,
  `prac_early_split_orients_all`

## Source correspondence

Compiled source `main.tex` (`arXiv:2306.01638v1`):
- Section 2.2: Example 1 (`\label{smallexample}`, lines 168–170), Example 2
  (`\label{example:constructTMPDAG}`, `\ref{fig.dag1}`, `\ref{fig.est1}`, lines 184–276)
- Section 4.1: Example 3 (`\label{example:mainthm}`, `\ref{fig:cu}`, lines 376–411)
- Section 4.2: Example 4 (`\label{example:unshielded}`, lines 436–455), Example 5
  (`\label{fig:ex3}`, lines 459–518)
- Section 4.4: Practical example (`\label{fig:practicalexample}`, lines 537–604)
-/

public section

namespace Papers.arxiv_2306_01638

section Helpers

private lemma isAcyclic_of_lt {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ u v : V, D.Adj u v → f u < f v) : D.IsAcyclic := by
  have htr : ∀ {u v : V}, Relation.TransGen D.Adj u v → f u < f v := by
    intro u v h; induction h with
    | single hadj => exact hf _ _ hadj
    | tail _ hadj ih => exact lt_trans ih (hf _ _ hadj)
  rw [Digraph.isAcyclic_iff]; exact fun v hvv ↦ Nat.lt_irrefl (f v) (htr hvv)

private lemma toSimpleGraphInclusive_adj_iff {V : Type*} (D : Digraph V) (u v : V) :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

private lemma isMeek1Step_orientArc {V : Type*} {G : MixedGraph V} {b c : V}
    (h : G.MeekRule1 b c) : G.Meek1Step (G.orientArc b c) :=
  MixedGraph.meek1Step_iff.mpr ⟨b, c, h, rfl⟩

private lemma isMeek13Step_orientArc_meek1 {V : Type*} {G : MixedGraph V} {b c : V}
    (h : G.MeekRule1 b c) : G.Meek13Step (G.orientArc b c) :=
  (MixedGraph.meek13Step_iff).mpr (.inl (isMeek1Step_orientArc h))

private lemma isMeek13Step_orientArc_meek2 {V : Type*} {G : MixedGraph V} {a c : V}
    (h : G.MeekRule2 a c) : G.Meek13Step (G.orientArc a c) :=
  (MixedGraph.meek13Step_iff).mpr (.inr (.inl ⟨a, c, h, rfl⟩))

private lemma orient_step_of_eq {V : Type*} {G₁ G₂ : MixedGraph V} {b c : V}
    (hr : G₁.MeekRule1 b c) (heq : G₁.orientArc b c = G₂) : G₁.Meek1Step G₂ :=
  heq ▸ isMeek1Step_orientArc hr

private def digraphOfList {n : ℕ} (arcs : List (Fin n × Fin n)) : Digraph (Fin n) :=
  ⟨fun u v ↦ arcs.elem (u, v) = true⟩

private lemma digraphOfList_adj {n : ℕ} (arcs : List (Fin n × Fin n)) (u v : Fin n) :
    (digraphOfList arcs).Adj u v ↔ arcs.elem (u, v) = true := by
  with_unfolding_all exact Iff.rfl

private def mixedOfLists {n : ℕ} (undir arcs : List (Fin n × Fin n))
    (hsym : ∀ u v : Fin n, undir.elem (u, v) = true → undir.elem (v, u) = true)
    (hloopless : ∀ u : Fin n, undir.elem (u, u) ≠ true)
    (hasymm : ∀ u v : Fin n, arcs.elem (u, v) = true → arcs.elem (v, u) ≠ true)
    (hdisj : ∀ u v : Fin n, undir.elem (u, v) = true → arcs.elem (u, v) ≠ true) :
    MixedGraph (Fin n) where
  digon := ⟨fun u v ↦ undir.elem (u, v) = true, ⟨hsym⟩, ⟨hloopless⟩⟩
  arc u v := arcs.elem (u, v) = true
  arc_asymm := hasymm
  disjoint_digon_arc := hdisj

private lemma mixedOfLists_digon_adj {n : ℕ} {undir arcs : List (Fin n × Fin n)}
    {hsym hloop hasymm hdisj} (u v : Fin n) :
    (mixedOfLists undir arcs hsym hloop hasymm hdisj).digon.Adj u v ↔
      undir.elem (u, v) = true := by
  with_unfolding_all exact Iff.rfl

private lemma mixedOfLists_arc {n : ℕ} {undir arcs : List (Fin n × Fin n)}
    {hsym hloop hasymm hdisj} (u v : Fin n) :
    (mixedOfLists undir arcs hsym hloop hasymm hdisj).arc u v ↔
      arcs.elem (u, v) = true := by
  with_unfolding_all exact Iff.rfl

private lemma isMeek1Closed_of_disjoint_targets {V : Type*} {G : MixedGraph V}
    (hdisj : ∀ a b c : V, G.arc a b → ¬ G.digon.Adj b c) : G.IsMeek1Closed := by
  rw [MixedGraph.isMeek1Closed_iff]; intro b c h
  obtain ⟨hd, a, ha, _⟩ := MixedGraph.meekRule1_iff.mp h
  exact hdisj a b c ha hd

private lemma isMeek13Closed_of_disjoint_targets {V : Type*} {G : MixedGraph V}
    (hdisj : ∀ a b c : V, G.arc a b → ¬ G.digon.Adj b c) : G.IsMeek13Closed := by
  rw [MixedGraph.isMeek13Closed_iff, MixedGraph.isMeek1Closed_iff,
    MixedGraph.isMeek2Closed_iff, MixedGraph.isMeek3Closed_iff]
  refine ⟨fun b c h ↦ ?_, fun a c h ↦ ?_, fun a d h ↦ ?_⟩
  · obtain ⟨hd, a, ha, _⟩ := MixedGraph.meekRule1_iff.mp h
    exact hdisj a b c ha hd
  · obtain ⟨hd, b, _, hbc⟩ := MixedGraph.meekRule2_iff.mp h
    exact hdisj b c a hbc hd.symm
  · obtain ⟨hd, b, _, _, _, _, _, hbd, _⟩ := MixedGraph.meekRule3_iff.mp h
    exact hdisj b d a hbd hd.symm

private lemma isFullyShieldedEdge_iff_forall {V : Type*} {G : MixedGraph V} {u v : V} :
    IsFullyShieldedEdge G u v ↔ G.underlyingGraph.Adj u v ∧
      ∀ w : V, (G.underlyingGraph.Adj u w ∧ w ≠ v) ↔ (G.underlyingGraph.Adj v w ∧ w ≠ u) := by
  simp only [isFullyShieldedEdge_iff, Set.ext_iff, Set.mem_sdiff, SimpleGraph.mem_neighborSet,
    Set.mem_singleton_iff]

end Helpers

section Example1

/-- Empty 2-node CPDAG on `Fin 2`. -/
def ex1EmptyCpdag : MixedGraph (Fin 2) := MixedGraph.ofSimpleGraph ⊥

/-- Complete 2-node undirected CPDAG `0 - 1` on `Fin 2`. -/
def ex1AdjCpdag : MixedGraph (Fin 2) := MixedGraph.ofSimpleGraph ⊤

/-- Tiered ordering on `Fin 2`: `τ(0) = 1 < 2 = τ(1)`. -/
def ex1Tau : TieredOrdering (Fin 2) := ![1, 2]

/-- Pointwise evaluation of `ex1Tau`. -/
@[simp] theorem ex1Tau_apply (v : Fin 2) : ex1Tau v = ![1, 2] v := by with_unfolding_all rfl

/-- **Example 1 (`\label{smallexample}`, empty graph)**: `tieredKnowledge ex1Tau` forbids only
`1 → 0`, requires nothing, is consistent with `ex1EmptyCpdag`, and leaves it empty. -/
theorem ex1EmptyCpdag_mpdag :
    (∀ u v : Fin 2, ¬ (tieredKnowledge ex1Tau).req u v) ∧
    (∀ u v : Fin 2, (tieredKnowledge ex1Tau).forb u v ↔ u = 1 ∧ v = 0) ∧
    ex1EmptyCpdag.IsCPDAG ∧
    ConsistentWith ex1EmptyCpdag (tieredKnowledge ex1Tau) ∧
    essentialMPDAG ex1EmptyCpdag (tieredKnowledge ex1Tau) = ex1EmptyCpdag := by
  let D : Digraph (Fin 2) := ⟨fun _ _ ↦ False⟩
  have hD : D.IsAcyclic := isAcyclic_of_lt Fin.val fun _ _ h ↦ False.elim h
  have hpat : D.patternGraph = ex1EmptyCpdag := by
    ext u v
    · simp [Digraph.patternGraph_digon_adj, Digraph.patternGraph_arc, ex1EmptyCpdag, D]
    · simp [Digraph.patternGraph_arc, ex1EmptyCpdag, D]
  have h13 : ex1EmptyCpdag.IsMeek13Closed :=
    isMeek13Closed_of_disjoint_targets fun _ _ _ ha ↦ by simp [ex1EmptyCpdag] at ha
  have hC_eq : ex1EmptyCpdag = D.essentialGraph :=
    hD.eq_essentialGraph_of_meek13Reach_patternGraph
      (hpat ▸ (MixedGraph.meek13Reach_iff).mpr .refl) h13
  have hC : ex1EmptyCpdag.IsCPDAG := MixedGraph.isCPDAG_iff.mpr ⟨D, hD, hC_eq⟩
  have hc : ConsistentWith ex1EmptyCpdag (tieredKnowledge ex1Tau) := by
    refine consistentWith_iff.mpr ⟨D, ?_, (digraphEncodes_tieredKnowledge_iff D ex1Tau).mpr
      fun _ _ h ↦ False.elim h⟩
    rw [hC_eq]; exact hD.essentialGraph_represents_self
  refine ⟨fun _ _ ↦ by simp, fun u v ↦ by simp only [tieredKnowledge_forb]; revert u v; decide,
    hC, hc, ?_⟩
  refine (meek1Closure_eq_essentialMPDAG hC hc
    (isMeek1ClosureOf_iff.mpr ⟨(MixedGraph.meek1Reach_iff).mpr .refl, ?_⟩)).symm.trans ?_
  · exact isMeek1Closed_of_disjoint_targets fun _ _ _ ha ↦ by simp [ex1EmptyCpdag] at ha
  · ext u v <;> simp [ex1EmptyCpdag]

/-- **Example 1 (`\label{smallexample}`, adjacent nodes)**: when `0` and `1` are adjacent,
`ex1AdjCpdag` is a CPDAG consistent with `ex1Tau` and `essentialMPDAG` directs `0 → 1`. -/
theorem ex1AdjCpdag_mpdag :
    ex1AdjCpdag.IsCPDAG ∧
    ConsistentWith ex1AdjCpdag (tieredKnowledge ex1Tau) ∧
    (essentialMPDAG ex1AdjCpdag (tieredKnowledge ex1Tau)).arc 0 1 ∧
    ¬ (essentialMPDAG ex1AdjCpdag (tieredKnowledge ex1Tau)).digon.Adj 0 1 ∧
    (∀ u v : Fin 2, ¬ (essentialMPDAG ex1AdjCpdag (tieredKnowledge ex1Tau)).digon.Adj u v) := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  have hD : D.IsAcyclic := isAcyclic_of_lt Fin.val fun u v ⟨hu, hv⟩ ↦ by subst hu hv; decide
  have himm : ∀ a b c : Fin 2, ¬ D.IsImmorality a b c := fun a b c h ↦ by
    rw [Digraph.isImmorality_iff] at h; revert a b c h; decide
  have hpat : D.patternGraph = ex1AdjCpdag := by
    ext u v
    · simp only [Digraph.patternGraph_digon_adj, Digraph.patternGraph_arc, himm, exists_false,
        and_false, not_false_eq_true, and_true, ex1AdjCpdag, MixedGraph.ofSimpleGraph_digon,
        SimpleGraph.top_adj, D]
      revert u v; decide
    · simp only [Digraph.patternGraph_arc, himm, exists_false, and_false, ex1AdjCpdag,
        MixedGraph.ofSimpleGraph_arc]
  have h13 : ex1AdjCpdag.IsMeek13Closed :=
    isMeek13Closed_of_disjoint_targets fun a b c ha ↦ by simp [ex1AdjCpdag] at ha
  have hC_eq : ex1AdjCpdag = D.essentialGraph :=
    hD.eq_essentialGraph_of_meek13Reach_patternGraph
      (hpat ▸ (MixedGraph.meek13Reach_iff).mpr .refl) h13
  have hC : ex1AdjCpdag.IsCPDAG := MixedGraph.isCPDAG_iff.mpr ⟨D, hD, hC_eq⟩
  have hc : ConsistentWith ex1AdjCpdag (tieredKnowledge ex1Tau) := by
    refine consistentWith_iff.mpr ⟨D, hC_eq ▸ hD.essentialGraph_represents_self, ?_⟩
    rw [digraphEncodes_tieredKnowledge_iff]; rintro u v ⟨rfl, rfl⟩; decide
  have harc : (essentialMPDAG ex1AdjCpdag (tieredKnowledge ex1Tau)).arc 0 1 := by
    refine arc_essentialMPDAG_of_tieredUndirected hc ?_
    rw [tieredUndirected_arc]; simp [ex1AdjCpdag]
  refine ⟨hC, hc, harc,
    fun h ↦ (essentialMPDAG ex1AdjCpdag _).disjoint_digon_arc h harc, ?_⟩
  intro u v hd
  have hadj := (essentialMPDAG_digon_adj ex1AdjCpdag (tieredKnowledge ex1Tau) u v).mp hd
  rcases (by fin_cases u <;> fin_cases v <;> first | exact .inl rfl | exact .inr (by simp) :
      u = v ∨ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) with rfl | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact hadj.1.ne rfl
  · exact hadj.2.1 harc
  · exact hadj.2.2 harc

end Example1

section Examples2To4

/-- 7-node DAG `D` (`A=0..G=6`) from Example 2. -/
def ex2Dag : Digraph (Fin 7) :=
  digraphOfList [(0, 1), (0, 2), (1, 4), (2, 3), (3, 4), (2, 5), (5, 6)]

private lemma ex2Dag_elem (u v : Fin 7) :
    ex2Dag.Adj u v ↔
      ([(0, 1), (0, 2), (1, 4), (2, 3), (3, 4), (2, 5), (5, 6)] :
        List (Fin 7 × Fin 7)).elem (u, v) = true :=
  digraphOfList_adj _ u v

/-- Adjacency characterization of `ex2Dag`. -/
@[simp] theorem ex2Dag_adj (u v : Fin 7) :
    ex2Dag.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 6) := by
  rw [ex2Dag_elem]; simp [Prod.ext_iff]

/-- Acyclicity of `ex2Dag`. -/
theorem isAcyclic_ex2Dag : ex2Dag.IsAcyclic :=
  isAcyclic_of_lt Fin.val fun u v h ↦ by
    rw [ex2Dag_elem] at h; revert u v h; decide

/-- CPDAG `C` of `ex2Dag` (`\label{fig.est1}`, top): arcs `1→4, 3→4` and 5 undirected edges. -/
def ex2Cpdag : MixedGraph (Fin 7) :=
  mixedOfLists
    [(0, 1), (1, 0), (0, 2), (2, 0), (2, 3), (3, 2), (2, 5), (5, 2), (5, 6), (6, 5)]
    [(1, 4), (3, 4)]
    (by decide) (by decide) (by decide) (by decide)

private lemma ex2Cpdag_digon_elem (u v : Fin 7) :
    ex2Cpdag.digon.Adj u v ↔
      ([(0, 1), (1, 0), (0, 2), (2, 0), (2, 3), (3, 2), (2, 5), (5, 2), (5, 6), (6, 5)] :
        List (Fin 7 × Fin 7)).elem (u, v) = true :=
  mixedOfLists_digon_adj u v

/-- Digon adjacency of `ex2Cpdag`. -/
@[simp] theorem ex2Cpdag_digon_adj (u v : Fin 7) :
    ex2Cpdag.digon.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨
      (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨
      (u = 5 ∧ v = 2) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) := by
  rw [ex2Cpdag_digon_elem]; simp [Prod.ext_iff]

private lemma ex2Cpdag_arc_elem (u v : Fin 7) :
    ex2Cpdag.arc u v ↔
      ([(1, 4), (3, 4)] : List (Fin 7 × Fin 7)).elem (u, v) = true :=
  mixedOfLists_arc u v

/-- Directed arcs of `ex2Cpdag`. -/
@[simp] theorem ex2Cpdag_arc (u v : Fin 7) :
    ex2Cpdag.arc u v ↔ (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 4) := by
  rw [ex2Cpdag_arc_elem]; simp [Prod.ext_iff]

/-- Tiered MPDAG `G` (`\label{fig.est1}`, bottom): all edges except `0 - 1` directed. -/
def ex2Mpdag : MixedGraph (Fin 7) :=
  mixedOfLists
    [(0, 1), (1, 0)]
    [(1, 4), (3, 4), (0, 2), (2, 5), (2, 3), (5, 6)]
    (by decide) (by decide) (by decide) (by decide)

private lemma ex2Mpdag_digon_elem (u v : Fin 7) :
    ex2Mpdag.digon.Adj u v ↔
      ([(0, 1), (1, 0)] : List (Fin 7 × Fin 7)).elem (u, v) = true :=
  mixedOfLists_digon_adj u v

/-- Digon adjacency of `ex2Mpdag`. -/
@[simp] theorem ex2Mpdag_digon_adj (u v : Fin 7) :
    ex2Mpdag.digon.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  rw [ex2Mpdag_digon_elem]; simp [Prod.ext_iff]

private lemma ex2Mpdag_arc_elem (u v : Fin 7) :
    ex2Mpdag.arc u v ↔
      ([(1, 4), (3, 4), (0, 2), (2, 5), (2, 3), (5, 6)] :
        List (Fin 7 × Fin 7)).elem (u, v) = true :=
  mixedOfLists_arc u v

/-- Directed arcs of `ex2Mpdag`. -/
@[simp] theorem ex2Mpdag_arc (u v : Fin 7) :
    ex2Mpdag.arc u v ↔ (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 0 ∧ v = 2) ∨
      (u = 2 ∧ v = 5) ∨ (u = 2 ∧ v = 3) ∨ (u = 5 ∧ v = 6) := by
  rw [ex2Mpdag_arc_elem]; simp [Prod.ext_iff]

/-- Tiered MPDAG `G'` for `ex4Tau2`: differs from `ex2Mpdag` only by
leaving `0 - 2` undirected. -/
def ex4Mpdag2 : MixedGraph (Fin 7) :=
  mixedOfLists
    [(0, 1), (1, 0), (0, 2), (2, 0)]
    [(1, 4), (3, 4), (2, 3), (2, 5), (5, 6)]
    (by decide) (by decide) (by decide) (by decide)

private lemma ex4Mpdag2_digon_elem (u v : Fin 7) :
    ex4Mpdag2.digon.Adj u v ↔
      ([(0, 1), (1, 0), (0, 2), (2, 0)] : List (Fin 7 × Fin 7)).elem (u, v) = true :=
  mixedOfLists_digon_adj u v

/-- Digon adjacency of `ex4Mpdag2`. -/
@[simp] theorem ex4Mpdag2_digon_adj (u v : Fin 7) :
    ex4Mpdag2.digon.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  rw [ex4Mpdag2_digon_elem]; simp [Prod.ext_iff]

private lemma ex4Mpdag2_arc_elem (u v : Fin 7) :
    ex4Mpdag2.arc u v ↔
      ([(1, 4), (3, 4), (2, 3), (2, 5), (5, 6)] :
        List (Fin 7 × Fin 7)).elem (u, v) = true :=
  mixedOfLists_arc u v

/-- Directed arcs of `ex4Mpdag2`. -/
@[simp] theorem ex4Mpdag2_arc (u v : Fin 7) :
    ex4Mpdag2.arc u v ↔ (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨
      (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 6) := by
  rw [ex4Mpdag2_arc_elem]; simp [Prod.ext_iff]

/-- Tiered ordering `τ = (1, 1, 2, 2, 2, 3, 3)` from Example 2. -/
def ex2Tau : TieredOrdering (Fin 7) := ![1, 1, 2, 2, 2, 3, 3]

/-- Pointwise evaluation of `ex2Tau`. -/
@[simp] theorem ex2Tau_apply (v : Fin 7) :
    ex2Tau v = ![1, 1, 2, 2, 2, 3, 3] v := by with_unfolding_all rfl

/-- Tiered ordering `τ' = (1, 1, 2, 2, 2, 2, 2)` from Example 3. -/
def ex3Tau' : TieredOrdering (Fin 7) := ![1, 1, 2, 2, 2, 2, 2]

/-- Pointwise evaluation of `ex3Tau'`. -/
@[simp] theorem ex3Tau'_apply (v : Fin 7) :
    ex3Tau' v = ![1, 1, 2, 2, 2, 2, 2] v := by with_unfolding_all rfl

/-- Tiered ordering `τ₁ = (1, 1, 2, 3, 3, 4, 5)` from Example 4. -/
def ex4Tau1 : TieredOrdering (Fin 7) := ![1, 1, 2, 3, 3, 4, 5]

/-- Pointwise evaluation of `ex4Tau1`. -/
@[simp] theorem ex4Tau1_apply (v : Fin 7) :
    ex4Tau1 v = ![1, 1, 2, 3, 3, 4, 5] v := by with_unfolding_all rfl

/-- Tiered ordering `τ₂ = (1, 1, 1, 2, 2, 3, 4)` from Example 4. -/
def ex4Tau2 : TieredOrdering (Fin 7) := ![1, 1, 1, 2, 2, 3, 4]

/-- Pointwise evaluation of `ex4Tau2`. -/
@[simp] theorem ex4Tau2_apply (v : Fin 7) :
    ex4Tau2 v = ![1, 1, 1, 2, 2, 3, 4] v := by with_unfolding_all rfl

private lemma ex2Dag_immorality_iff (u v w : Fin 7) :
    ex2Dag.IsImmorality u v w ↔ (u = 1 ∧ v = 4 ∧ w = 3) ∨ (u = 3 ∧ v = 4 ∧ w = 1) := by
  rw [Digraph.isImmorality_iff]; simp only [ex2Dag_elem]
  fin_cases v <;> (revert u w; decide)

/-- **Example 2**: `ex2Cpdag` equals `ex2Dag.essentialGraph`
and is a CPDAG. -/
theorem ex2Cpdag_eq_essentialGraph :
    ex2Cpdag = ex2Dag.essentialGraph ∧ ex2Cpdag.IsCPDAG := by
  have himm_ex : ∀ u v : Fin 7, (∃ w : Fin 7, ex2Dag.IsImmorality u v w) ↔
      (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 4) := fun u v ↦ by
    simp only [ex2Dag_immorality_iff]
    constructor
    · rintro ⟨w, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨3, .inl ⟨rfl, rfl, rfl⟩⟩, ⟨1, .inr ⟨rfl, rfl, rfl⟩⟩]
  have hpat : ex2Dag.patternGraph = ex2Cpdag := by
    ext u v
    · simp only [Digraph.patternGraph_digon_adj, Digraph.patternGraph_arc, himm_ex, ex2Dag_elem,
        ex2Cpdag_digon_elem]
      revert u v; decide
    · simp only [isAcyclic_ex2Dag.patternGraph_arc_iff, himm_ex, ex2Dag_elem, ex2Cpdag_arc_elem]
      revert u v; decide
  have h13 : ex2Cpdag.IsMeek13Closed := isMeek13Closed_of_disjoint_targets fun a b c ha hd ↦ by
    rw [ex2Cpdag_arc_elem] at ha; rw [ex2Cpdag_digon_elem] at hd
    revert a b c ha hd; decide
  have heq := isAcyclic_ex2Dag.eq_essentialGraph_of_meek13Reach_patternGraph
    (hpat ▸ (MixedGraph.meek13Reach_iff).mpr .refl) h13
  exact ⟨heq, MixedGraph.isCPDAG_iff.mpr ⟨ex2Dag, isAcyclic_ex2Dag, heq⟩⟩

private lemma ex2Dag_encodes (τ : TieredOrdering (Fin 7))
    (h : ∀ u v : Fin 7, ex2Dag.Adj u v → τ u ≤ τ v) :
    ConsistentWith ex2Cpdag (tieredKnowledge τ) := by
  refine consistentWith_iff.mpr ⟨ex2Dag, ?_, (digraphEncodes_tieredKnowledge_iff ex2Dag τ).mpr
    fun u v huv ↦ h u v huv⟩
  rw [ex2Cpdag_eq_essentialGraph.1]; exact isAcyclic_ex2Dag.essentialGraph_represents_self

private lemma ex2Mpdag_isMeek1Closed : ex2Mpdag.IsMeek1Closed :=
  isMeek1Closed_of_disjoint_targets fun a b c ha hd ↦ by
    rw [ex2Mpdag_arc_elem] at ha; rw [ex2Mpdag_digon_elem] at hd
    revert a b c ha hd; decide

/-- **Example 2**: `ex2Mpdag` equals
`essentialMPDAG ex2Cpdag (tieredKnowledge ex2Tau)` and has 6 directed edges and 1 undirected edge.
-/
theorem ex2Mpdag_eq_essentialMPDAG :
    ConsistentWith ex2Cpdag (tieredKnowledge ex2Tau) ∧
    essentialMPDAG ex2Cpdag (tieredKnowledge ex2Tau) = ex2Mpdag ∧
    ex2Mpdag.arc 0 2 ∧ ex2Mpdag.arc 2 5 ∧ ex2Mpdag.arc 2 3 ∧ ex2Mpdag.arc 5 6 ∧
    ex2Mpdag.arc 1 4 ∧ ex2Mpdag.arc 3 4 ∧ ex2Mpdag.digon.Adj 0 1 := by
  have hc := ex2Dag_encodes ex2Tau fun u v h ↦ by
    simp only [ex2Dag_elem, ex2Tau_apply] at h ⊢; revert u v h; decide
  let G₁ := (applyTiered ex2Cpdag ex2Tau).orientArc 2 3
  have hr₁ : (applyTiered ex2Cpdag ex2Tau).MeekRule1 2 3 := by
    rw [MixedGraph.meekRule1_iff]; refine ⟨?_, 0, ?_, ?_⟩
    · simp only [applyTiered_digon_adj, ex2Cpdag_digon_elem, ex2Tau_apply]; decide
    · simp only [applyTiered_arc, ex2Cpdag_arc_elem, ex2Cpdag_digon_elem, ex2Tau_apply]; decide
    · simp only [applyTiered_underlyingGraph, MixedGraph.underlyingGraph_adj,
        ex2Cpdag_digon_elem, ex2Cpdag_arc_elem]; decide
  have hr₂ : G₁.MeekRule1 5 6 := by
    rw [MixedGraph.meekRule1_iff]; refine ⟨?_, 2, ?_, ?_⟩
    · simp only [G₁, MixedGraph.orientArc_digon_adj, applyTiered_digon_adj, ex2Cpdag_digon_elem,
        ex2Tau_apply]; decide
    · simp only [G₁, MixedGraph.orientArc_arc, applyTiered_arc, applyTiered_digon_adj,
        ex2Cpdag_arc_elem, ex2Cpdag_digon_elem, ex2Tau_apply]; decide
    · simp only [G₁, MixedGraph.orientArc_underlyingGraph, applyTiered_underlyingGraph,
        MixedGraph.underlyingGraph_adj, ex2Cpdag_digon_elem, ex2Cpdag_arc_elem]; decide
  have hG₂ : G₁.orientArc 5 6 = ex2Mpdag := by
    ext u v
    · simp only [G₁, MixedGraph.orientArc_digon_adj, applyTiered_digon_adj, ex2Cpdag_digon_elem,
        ex2Tau_apply, ex2Mpdag_digon_elem]; revert u v; decide
    · simp only [G₁, MixedGraph.orientArc_arc, MixedGraph.orientArc_digon_adj, applyTiered_arc,
        applyTiered_digon_adj, ex2Cpdag_arc_elem, ex2Cpdag_digon_elem, ex2Tau_apply,
        ex2Mpdag_arc_elem]
      revert u v; decide
  have hreach : (applyTiered ex2Cpdag ex2Tau).Meek1Reach ex2Mpdag :=
    (MixedGraph.meek1Reach_iff).mpr
      ((Relation.ReflTransGen.single (isMeek1Step_orientArc hr₁)).tail
        (orient_step_of_eq hr₂ hG₂))
  have heq := (meek1Closure_eq_essentialMPDAG ex2Cpdag_eq_essentialGraph.2 hc
    (isMeek1ClosureOf_iff.mpr ⟨hreach, ex2Mpdag_isMeek1Closed⟩)).symm
  refine ⟨hc, heq, ?_⟩
  simp only [ex2Mpdag_arc_elem, ex2Mpdag_digon_elem]; decide

/-- **Example 3 MPDAG**: `ex3Tau'` yields the exact same MPDAG
`ex2Mpdag` as `ex2Tau`. -/
theorem ex3Tau'_mpdag_eq :
    ConsistentWith ex2Cpdag (tieredKnowledge ex3Tau') ∧
    essentialMPDAG ex2Cpdag (tieredKnowledge ex3Tau') = ex2Mpdag := by
  have hc := ex2Dag_encodes ex3Tau' fun u v h ↦ by
    simp only [ex2Dag_elem, ex3Tau'_apply] at h ⊢; revert u v h; decide
  let G₁ := (applyTiered ex2Cpdag ex3Tau').orientArc 2 3
  let G₂ := G₁.orientArc 2 5
  have hr₁ : (applyTiered ex2Cpdag ex3Tau').MeekRule1 2 3 := by
    rw [MixedGraph.meekRule1_iff]; refine ⟨?_, 0, ?_, ?_⟩
    · simp only [applyTiered_digon_adj, ex2Cpdag_digon_elem, ex3Tau'_apply]; decide
    · simp only [applyTiered_arc, ex2Cpdag_arc_elem, ex2Cpdag_digon_elem, ex3Tau'_apply]; decide
    · simp only [applyTiered_underlyingGraph, MixedGraph.underlyingGraph_adj,
        ex2Cpdag_digon_elem, ex2Cpdag_arc_elem]; decide
  have hr₂ : G₁.MeekRule1 2 5 := by
    rw [MixedGraph.meekRule1_iff]; refine ⟨?_, 0, ?_, ?_⟩
    · simp only [G₁, MixedGraph.orientArc_digon_adj, applyTiered_digon_adj, ex2Cpdag_digon_elem,
        ex3Tau'_apply]; decide
    · simp only [G₁, MixedGraph.orientArc_arc, applyTiered_arc, applyTiered_digon_adj,
        ex2Cpdag_arc_elem, ex2Cpdag_digon_elem, ex3Tau'_apply]; decide
    · simp only [G₁, MixedGraph.orientArc_underlyingGraph, applyTiered_underlyingGraph,
        MixedGraph.underlyingGraph_adj, ex2Cpdag_digon_elem, ex2Cpdag_arc_elem]; decide
  have hr₃ : G₂.MeekRule1 5 6 := by
    rw [MixedGraph.meekRule1_iff]; refine ⟨?_, 2, ?_, ?_⟩
    · simp only [G₂, G₁, MixedGraph.orientArc_digon_adj, applyTiered_digon_adj, ex2Cpdag_digon_elem,
        ex3Tau'_apply]; decide
    · simp only [G₂, G₁, MixedGraph.orientArc_arc, MixedGraph.orientArc_digon_adj, applyTiered_arc,
        applyTiered_digon_adj, ex2Cpdag_arc_elem, ex2Cpdag_digon_elem, ex3Tau'_apply]; decide
    · simp only [G₂, G₁, MixedGraph.orientArc_underlyingGraph, applyTiered_underlyingGraph,
        MixedGraph.underlyingGraph_adj, ex2Cpdag_digon_elem, ex2Cpdag_arc_elem]; decide
  have hG₃ : G₂.orientArc 5 6 = ex2Mpdag := by
    ext u v
    · simp only [G₂, G₁, MixedGraph.orientArc_digon_adj, applyTiered_digon_adj, ex2Cpdag_digon_elem,
        ex3Tau'_apply, ex2Mpdag_digon_elem]; revert u v; decide
    · simp only [G₂, G₁, MixedGraph.orientArc_arc, MixedGraph.orientArc_digon_adj, applyTiered_arc,
        applyTiered_digon_adj, ex2Cpdag_arc_elem, ex2Cpdag_digon_elem, ex3Tau'_apply,
        ex2Mpdag_arc_elem]
      revert u v; decide
  have hreach : (applyTiered ex2Cpdag ex3Tau').Meek1Reach ex2Mpdag :=
    (MixedGraph.meek1Reach_iff).mpr
      (((Relation.ReflTransGen.single (isMeek1Step_orientArc hr₁)).tail
        (isMeek1Step_orientArc hr₂)).tail (orient_step_of_eq hr₃ hG₃))
  exact ⟨hc, (meek1Closure_eq_essentialMPDAG ex2Cpdag_eq_essentialGraph.2 hc
    (isMeek1ClosureOf_iff.mpr ⟨hreach, ex2Mpdag_isMeek1Closed⟩)).symm⟩

private lemma ex2Digon_unsh_paths :
    IsUnshieldedPath (MixedGraph.ofSimpleGraph ex2Cpdag.digon) ([1, 0, 2, 5, 6] : List (Fin 7)) ∧
    IsUnshieldedPath (MixedGraph.ofSimpleGraph ex2Cpdag.digon) ([1, 0, 2, 3] : List (Fin 7)) := by
  refine ⟨?_, ?_⟩ <;> rw [isUnshieldedPath_iff, isSimplePath_iff]
  · refine ⟨⟨by simp, by decide, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph, ex2Cpdag_digon_elem]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [List.length_cons, List.length_nil] at hi
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph, ex2Cpdag_digon_elem]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
  · refine ⟨⟨by simp, by decide, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph, ex2Cpdag_digon_elem]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [List.length_cons, List.length_nil] at hi
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph, ex2Cpdag_digon_elem]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide

private lemma earliest_of_global_min {G : MixedGraph (Fin 7)} (τ : TieredOrdering (Fin 7))
    {π : List (Fin 7)} (hsp : IsSimplePath G π) {m : Fin 7} (hm : m ∈ π)
    (hmin : ∀ x : Fin 7, τ m ≤ τ x) : IsEarliestPath G τ π := by
  rw [isEarliestPath_iff]; refine ⟨hsp, fun ⟨_, _, _, hearl, _⟩ ↦ ?_⟩
  obtain ⟨v, _, hv⟩ := isEarlierPath_iff.mp hearl
  exact Nat.not_lt_of_ge (hmin v) (hv m hm)

private lemma firstCrossTierOnPath_10256 (τ : TieredOrdering (Fin 7))
    (h10 : ¬ τ 1 < τ 0) (h02 : τ 0 < τ 2) (h25 : ¬ τ 5 < τ 2) (h56 : ¬ τ 6 < τ 5)
    (h20 : ¬ τ 2 < τ 0) (h01 : ¬ τ 0 < τ 1) :
    ∀ u v : Fin 7,
      IsFirstCrossTierOnPath ex2Cpdag τ [1, 0, 2, 5, 6] u v ↔ u = 0 ∧ v = 2 := by
  intro u v
  rw [isFirstCrossTierOnPath_iff, isFirstCrossTierForward_iff, isFirstCrossTierForward_iff]
  constructor
  · rintro (⟨i, hi, hu, hv, harc, hmin⟩ | ⟨i, hi, hu, hv, harc, hmin⟩)
    · simp only [List.length_cons, List.length_nil] at hi
      rw [tieredUndirected_arc, ex2Cpdag_digon_elem] at harc
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · simp only [List.getElem_cons_zero] at hu; simp only [List.getElem_cons_succ,
          List.getElem_cons_zero] at hv
        exact absurd harc.2 (hu ▸ hv ▸ h10)
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hu hv
        exact ⟨hu.symm, hv.symm⟩
      · exact absurd ((tieredUndirected_arc ex2Cpdag τ _ _).mpr
          ⟨(ex2Cpdag_digon_elem 0 2).mpr (by decide), h02⟩) (hmin 1 (by omega))
      · exact absurd ((tieredUndirected_arc ex2Cpdag τ _ _).mpr
          ⟨(ex2Cpdag_digon_elem 0 2).mpr (by decide), h02⟩) (hmin 1 (by omega))
    · simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.length_cons, List.length_nil] at hi hu hv
      rw [tieredUndirected_arc, ex2Cpdag_digon_elem] at harc
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hu hv <;> subst hu hv
      exacts [(h56 harc.2).elim, (h25 harc.2).elim, (h20 harc.2).elim, (h01 harc.2).elim]
  · rintro ⟨rfl, rfl⟩; refine .inl ⟨1, by simp, rfl, rfl, ?_, fun k hk harc ↦ ?_⟩
    · rw [tieredUndirected_arc, ex2Cpdag_digon_elem]; exact ⟨by decide, h02⟩
    · obtain rfl : k = 0 := by omega
      rw [tieredUndirected_arc] at harc; exact h10 harc.2

private lemma firstCrossTierOnPath_1023 (τ : TieredOrdering (Fin 7))
    (h10 : ¬ τ 1 < τ 0) (h02 : τ 0 < τ 2) (h23 : ¬ τ 3 < τ 2)
    (h20 : ¬ τ 2 < τ 0) (h01 : ¬ τ 0 < τ 1) :
    ∀ u v : Fin 7,
      IsFirstCrossTierOnPath ex2Cpdag τ [1, 0, 2, 3] u v ↔ u = 0 ∧ v = 2 := by
  intro u v
  rw [isFirstCrossTierOnPath_iff, isFirstCrossTierForward_iff, isFirstCrossTierForward_iff]
  constructor
  · rintro (⟨i, hi, hu, hv, harc, hmin⟩ | ⟨i, hi, hu, hv, harc, hmin⟩)
    · simp only [List.length_cons, List.length_nil] at hi
      rw [tieredUndirected_arc, ex2Cpdag_digon_elem] at harc
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [List.getElem_cons_zero] at hu; simp only [List.getElem_cons_succ,
          List.getElem_cons_zero] at hv
        exact absurd harc.2 (hu ▸ hv ▸ h10)
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hu hv
        exact ⟨hu.symm, hv.symm⟩
      · exact absurd ((tieredUndirected_arc ex2Cpdag τ _ _).mpr
          ⟨(ex2Cpdag_digon_elem 0 2).mpr (by decide), h02⟩) (hmin 1 (by omega))
    · simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.length_cons, List.length_nil] at hi hu hv
      rw [tieredUndirected_arc, ex2Cpdag_digon_elem] at harc
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hu hv <;> subst hu hv
      exacts [(h23 harc.2).elim, (h20 harc.2).elim, (h01 harc.2).elim]
  · rintro ⟨rfl, rfl⟩; refine .inl ⟨1, by simp, rfl, rfl, ?_, fun k hk harc ↦ ?_⟩
    · rw [tieredUndirected_arc, ex2Cpdag_digon_elem]; exact ⟨by decide, h02⟩
    · obtain rfl : k = 0 := by omega
      rw [tieredUndirected_arc] at harc; exact h10 harc.2

/-- **Example 3**: `[1, 0, 2, 5, 6]` (`B-A-C-F-G`)
and `[1, 0, 2, 3]` (`B-A-C-D`) are unshielded and earliest in `ex2Cpdag.digon` for both `ex2Tau`
and `ex3Tau'`, and both share `0 → 2` (`A → C`) as their unique first cross-tier edge. -/
theorem ex3_earliest_paths :
    IsUnshieldedPath (MixedGraph.ofSimpleGraph ex2Cpdag.digon) ([1, 0, 2, 5, 6] : List (Fin 7)) ∧
    IsUnshieldedPath (MixedGraph.ofSimpleGraph ex2Cpdag.digon) ([1, 0, 2, 3] : List (Fin 7)) ∧
    IsEarliestPath (MixedGraph.ofSimpleGraph ex2Cpdag.digon) ex2Tau [1, 0, 2, 5, 6] ∧
    IsEarliestPath (MixedGraph.ofSimpleGraph ex2Cpdag.digon) ex2Tau [1, 0, 2, 3] ∧
    IsEarliestPath (MixedGraph.ofSimpleGraph ex2Cpdag.digon) ex3Tau' [1, 0, 2, 5, 6] ∧
    IsEarliestPath (MixedGraph.ofSimpleGraph ex2Cpdag.digon) ex3Tau' [1, 0, 2, 3] ∧
    (∀ u v : Fin 7, IsFirstCrossTierOnPath ex2Cpdag ex2Tau [1, 0, 2, 5, 6] u v ↔
      u = 0 ∧ v = 2) ∧
    (∀ u v : Fin 7, IsFirstCrossTierOnPath ex2Cpdag ex2Tau [1, 0, 2, 3] u v ↔
      u = 0 ∧ v = 2) ∧
    (∀ u v : Fin 7, IsFirstCrossTierOnPath ex2Cpdag ex3Tau' [1, 0, 2, 5, 6] u v ↔
      u = 0 ∧ v = 2) ∧
    (∀ u v : Fin 7, IsFirstCrossTierOnPath ex2Cpdag ex3Tau' [1, 0, 2, 3] u v ↔
      u = 0 ∧ v = 2) := by
  have ⟨hu1, hu2⟩ := ex2Digon_unsh_paths
  have hs1 := (isUnshieldedPath_iff.mp hu1).1
  have hs2 := (isUnshieldedPath_iff.mp hu2).1
  refine ⟨hu1, hu2,
    earliest_of_global_min ex2Tau hs1 (m := 0) (by simp) (by simp only [ex2Tau_apply]; decide),
    earliest_of_global_min ex2Tau hs2 (m := 0) (by simp) (by simp only [ex2Tau_apply]; decide),
    earliest_of_global_min ex3Tau' hs1 (m := 0) (by simp) (by simp only [ex3Tau'_apply]; decide),
    earliest_of_global_min ex3Tau' hs2 (m := 0) (by simp) (by simp only [ex3Tau'_apply]; decide),
    firstCrossTierOnPath_10256 ex2Tau (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
    firstCrossTierOnPath_1023 ex2Tau (by decide) (by decide) (by decide) (by decide) (by decide),
    firstCrossTierOnPath_10256 ex3Tau' (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
    firstCrossTierOnPath_1023 ex3Tau' (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- **Example 3**: neither `ex2Cpdag` nor `ex2Cpdag.digon` contains any
fully shielded edge. -/
theorem ex3_no_fullyShielded :
    (∀ u v : Fin 7, ¬ IsFullyShieldedEdge ex2Cpdag u v) ∧
    (∀ u v : Fin 7, ¬ IsFullyShieldedEdge (MixedGraph.ofSimpleGraph ex2Cpdag.digon) u v) := by
  have h1 : ∀ u v : Fin 7, ¬ IsFullyShieldedEdge ex2Cpdag u v := fun u v hfs ↦ by
    rw [isFullyShieldedEdge_iff_forall] at hfs
    simp only [MixedGraph.underlyingGraph_adj, ex2Cpdag_digon_elem, ex2Cpdag_arc_elem] at hfs
    revert u v hfs; decide
  refine ⟨h1, fun u v hfs ↦ ?_⟩
  rw [isFullyShieldedEdge_iff_forall] at hfs
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph, ex2Cpdag_digon_elem] at hfs
  revert u v hfs; decide

/-- **Example 3**: `ex2Tau` and `ex3Tau'` are equivalent given
`ex2Cpdag`, and `ex2Tau` is redundant relative to `ex3Tau'` (`τ'` is coarser than `τ`). -/
theorem ex3_knowledgeEquiv_and_redundant :
    KnowledgeEquiv ex2Cpdag (tieredKnowledge ex2Tau) (tieredKnowledge ex3Tau') ∧
    IsFinerTiered ex2Tau ex3Tau' ∧
    IsRedundantKnowledge ex2Cpdag (tieredKnowledge ex3Tau') (tieredKnowledge ex2Tau) := by
  have heq : KnowledgeEquiv ex2Cpdag (tieredKnowledge ex2Tau) (tieredKnowledge ex3Tau') := by
    rw [knowledgeEquiv_iff, ex2Mpdag_eq_essentialMPDAG.2.1, ex3Tau'_mpdag_eq.2]
  have hfin : IsFinerTiered ex2Tau ex3Tau' := by
    rw [isFinerTiered_iff]; simp only [ex2Tau_apply, ex3Tau'_apply]; decide
  refine ⟨heq, hfin, isRedundantKnowledge_iff.mpr
    ⟨?_, knowledgeEquiv_iff.mpr (knowledgeEquiv_iff.mp heq).symm⟩⟩
  rw [BackgroundKnowledge.subKnowledge_iff]
  refine ⟨fun _ _ h ↦ by simp only [tieredKnowledge_req] at h, fun u v h ↦ ?_⟩
  simp only [tieredKnowledge_forb] at h ⊢; exact (isFinerTiered_iff.mp hfin) v u h

/-- **Example 4 (`\label{example:unshielded}`, MPDAGs)**: `ex4Tau1` yields `ex2Mpdag`, while
`ex4Tau2` yields `ex4Mpdag2`, which coincides with `ex2Mpdag` on every edge except `(0, 2)`
(`A → C`). -/
theorem ex4_mpdag_diff :
    ConsistentWith ex2Cpdag (tieredKnowledge ex4Tau1) ∧
    ConsistentWith ex2Cpdag (tieredKnowledge ex4Tau2) ∧
    essentialMPDAG ex2Cpdag (tieredKnowledge ex4Tau1) = ex2Mpdag ∧
    essentialMPDAG ex2Cpdag (tieredKnowledge ex4Tau2) = ex4Mpdag2 ∧
    (∀ u v : Fin 7, (u, v) ≠ (0, 2) → (ex2Mpdag.arc u v ↔ ex4Mpdag2.arc u v)) ∧
    ex2Mpdag.arc 0 2 ∧ ¬ ex4Mpdag2.arc 0 2 ∧ ex4Mpdag2.digon.Adj 0 2 := by
  have hc1 := ex2Dag_encodes ex4Tau1 fun u v h ↦ by
    simp only [ex2Dag_elem, ex4Tau1_apply] at h ⊢; revert u v h; decide
  have hc2 := ex2Dag_encodes ex4Tau2 fun u v h ↦ by
    simp only [ex2Dag_elem, ex4Tau2_apply] at h ⊢; revert u v h; decide
  have h1_eq : applyTiered ex2Cpdag ex4Tau1 = ex2Mpdag := by
    ext u v
    · simp only [applyTiered_digon_adj, ex2Cpdag_digon_elem, ex4Tau1_apply, ex2Mpdag_digon_elem]
      revert u v; decide
    · simp only [applyTiered_arc, ex2Cpdag_arc_elem, ex2Cpdag_digon_elem, ex4Tau1_apply,
        ex2Mpdag_arc_elem]
      revert u v; decide
  have h2_eq : applyTiered ex2Cpdag ex4Tau2 = ex4Mpdag2 := by
    ext u v
    · simp only [applyTiered_digon_adj, ex2Cpdag_digon_elem, ex4Tau2_apply, ex4Mpdag2_digon_elem]
      revert u v; decide
    · simp only [applyTiered_arc, ex2Cpdag_arc_elem, ex2Cpdag_digon_elem, ex4Tau2_apply,
        ex4Mpdag2_arc_elem]
      revert u v; decide
  have hm2 : ex4Mpdag2.IsMeek1Closed := isMeek1Closed_of_disjoint_targets fun a b c ha hd ↦ by
    rw [ex4Mpdag2_arc_elem] at ha; rw [ex4Mpdag2_digon_elem] at hd
    revert a b c ha hd; decide
  have heq1 := (meek1Closure_eq_essentialMPDAG ex2Cpdag_eq_essentialGraph.2 hc1
    (isMeek1ClosureOf_iff.mpr ⟨h1_eq ▸ (MixedGraph.meek1Reach_iff).mpr .refl,
      ex2Mpdag_isMeek1Closed⟩)).symm
  have heq2 := (meek1Closure_eq_essentialMPDAG ex2Cpdag_eq_essentialGraph.2 hc2
    (isMeek1ClosureOf_iff.mpr ⟨h2_eq ▸ (MixedGraph.meek1Reach_iff).mpr .refl, hm2⟩)).symm
  refine ⟨hc1, hc2, heq1, heq2, fun u v hne ↦ ?_,
    by rw [ex2Mpdag_arc_elem]; decide, by rw [ex4Mpdag2_arc_elem]; decide,
    by rw [ex4Mpdag2_digon_elem]; decide⟩
  simp only [ex2Mpdag_arc_elem, ex4Mpdag2_arc_elem]; revert u v hne; decide

/-- **Example 4 (`\label{example:unshielded}`, informativeness)**: `ex4Tau1` is finer and strictly
more informative than `ex4Tau2`; moreover `ex2Tau` (3 tiers) and `ex3Tau'` (2 tiers) are also
strictly more informative than `ex4Tau2` (4 tiers) despite assigning fewer tiers. -/
theorem ex4_strictlyMoreInformative :
    IsFinerTiered ex4Tau1 ex4Tau2 ∧
    IsNormalizedTiered ex4Tau1 5 ∧ IsNormalizedTiered ex4Tau2 4 ∧
    IsStrictlyMoreInformative ex2Cpdag (tieredKnowledge ex4Tau1) (tieredKnowledge ex4Tau2) ∧
    IsStrictlyMoreInformative ex2Cpdag (tieredKnowledge ex2Tau) (tieredKnowledge ex4Tau2) ∧
    IsStrictlyMoreInformative ex2Cpdag (tieredKnowledge ex3Tau') (tieredKnowledge ex4Tau2) ∧
    IsRedundantKnowledge ex2Cpdag (tieredKnowledge ex2Tau) (tieredKnowledge ex4Tau1) ∧
    IsRedundantKnowledge ex2Cpdag (tieredKnowledge ex3Tau') (tieredKnowledge ex4Tau1) := by
  have hstrict : IsStrictlyMoreInformative ex2Cpdag
      (tieredKnowledge ex4Tau1) (tieredKnowledge ex4Tau2) := by
    rw [isStrictlyMoreInformative_iff, isMoreInformative_iff, isContainedIn_iff,
      ex4_mpdag_diff.2.2.1, ex4_mpdag_diff.2.2.2.1]
    refine ⟨⟨by ext u v; simp only [MixedGraph.underlyingGraph_adj, ex2Mpdag_digon_elem,
        ex2Mpdag_arc_elem, ex4Mpdag2_digon_elem, ex4Mpdag2_arc_elem]; revert u v; decide,
      fun u v h ↦ by
        simp only [ex2Mpdag_arc_elem, ex4Mpdag2_arc_elem] at h ⊢; revert u v h; decide⟩, ?_⟩
    intro heq
    exact ex4_mpdag_diff.2.2.2.2.2.2.1 (heq ▸ ex4_mpdag_diff.2.2.2.2.2.1)
  have h2_eq : KnowledgeEquiv ex2Cpdag (tieredKnowledge ex2Tau) (tieredKnowledge ex4Tau1) := by
    rw [knowledgeEquiv_iff, ex2Mpdag_eq_essentialMPDAG.2.1, ex4_mpdag_diff.2.2.1]
  have h3_eq : KnowledgeEquiv ex2Cpdag (tieredKnowledge ex3Tau') (tieredKnowledge ex4Tau1) := by
    rw [knowledgeEquiv_iff, ex3Tau'_mpdag_eq.2, ex4_mpdag_diff.2.2.1]
  refine ⟨by rw [isFinerTiered_iff]; simp only [ex4Tau1_apply, ex4Tau2_apply]; decide, ?_, ?_,
    hstrict, ?_, ?_, ?_, ?_⟩
  · rw [isNormalizedTiered_iff]; simp only [ex4Tau1_apply]
    refine ⟨by decide, by decide, fun t ht1 ht5 ↦ ?_⟩
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]
  · rw [isNormalizedTiered_iff]; simp only [ex4Tau2_apply]
    refine ⟨by decide, by decide, fun t ht1 ht4 ↦ ?_⟩
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl
    exacts [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]
  · simpa only [isStrictlyMoreInformative_iff, isMoreInformative_iff,
      knowledgeEquiv_iff.mp h2_eq] using hstrict
  · simpa only [isStrictlyMoreInformative_iff, isMoreInformative_iff,
      knowledgeEquiv_iff.mp h3_eq] using hstrict
  · refine isRedundantKnowledge_iff.mpr ⟨?_, h2_eq⟩
    rw [BackgroundKnowledge.subKnowledge_iff]
    refine ⟨fun _ _ h ↦ by simp only [tieredKnowledge_req] at h, fun u v h ↦ ?_⟩
    simp only [tieredKnowledge_forb, ex2Tau_apply, ex4Tau1_apply] at h ⊢; revert u v h; decide
  · refine isRedundantKnowledge_iff.mpr ⟨?_, h3_eq⟩
    rw [BackgroundKnowledge.subKnowledge_iff]
    refine ⟨fun _ _ h ↦ by simp only [tieredKnowledge_req] at h, fun u v h ↦ ?_⟩
    simp only [tieredKnowledge_forb, ex3Tau'_apply, ex4Tau1_apply] at h ⊢; revert u v h; decide

end Examples2To4

section Example5

/-- Complete undirected 3-node CPDAG `C` on `Fin 3` from Example 5. -/
def ex5Cpdag : MixedGraph (Fin 3) := MixedGraph.ofSimpleGraph ⊤

/-- Ordering `τ_α = (1, 2, 3)` on `Fin 3`. -/
def ex5TauAlpha : TieredOrdering (Fin 3) := ![1, 2, 3]

/-- Pointwise evaluation of `ex5TauAlpha`. -/
@[simp] theorem ex5TauAlpha_apply (v : Fin 3) :
    ex5TauAlpha v = ![1, 2, 3] v := by with_unfolding_all rfl

/-- Ordering `τ_β = (1, 1, 1)` on `Fin 3`. -/
def ex5TauBeta : TieredOrdering (Fin 3) := ![1, 1, 1]

/-- Pointwise evaluation of `ex5TauBeta`. -/
@[simp] theorem ex5TauBeta_apply (v : Fin 3) :
    ex5TauBeta v = ![1, 1, 1] v := by with_unfolding_all rfl

/-- Ordering `τ_γ = (1, 2, 2)` on `Fin 3`. -/
def ex5TauGamma : TieredOrdering (Fin 3) := ![1, 2, 2]

/-- Pointwise evaluation of `ex5TauGamma`. -/
@[simp] theorem ex5TauGamma_apply (v : Fin 3) :
    ex5TauGamma v = ![1, 2, 2] v := by with_unfolding_all rfl

/-- Ordering `τ_δ = (1, 1, 2)` on `Fin 3`. -/
def ex5TauDelta : TieredOrdering (Fin 3) := ![1, 1, 2]

/-- Pointwise evaluation of `ex5TauDelta`. -/
@[simp] theorem ex5TauDelta_apply (v : Fin 3) :
    ex5TauDelta v = ![1, 1, 2] v := by with_unfolding_all rfl

private lemma ex5Cpdag_isCPDAG_and_consistent (τ : TieredOrdering (Fin 3))
    (hmono : τ 0 ≤ τ 1 ∧ τ 1 ≤ τ 2) :
    ex5Cpdag.IsCPDAG ∧ ConsistentWith ex5Cpdag (tieredKnowledge τ) ∧
    essentialMPDAG ex5Cpdag (tieredKnowledge τ) = applyTiered ex5Cpdag τ := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u.val < v.val⟩
  have hD : D.IsAcyclic := isAcyclic_of_lt Fin.val fun _ _ h ↦ h
  have hpat : D.patternGraph = ex5Cpdag := by
    ext u v
    · simp only [Digraph.patternGraph_digon_adj, Digraph.patternGraph_arc, ex5Cpdag,
        MixedGraph.ofSimpleGraph_digon, SimpleGraph.top_adj, D]
      constructor
      · exact fun h ↦ h.1
      · intro hne
        refine ⟨hne, Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne), ?_, ?_⟩
        · rintro ⟨_, _, w, hw⟩; rw [Digraph.isImmorality_iff] at hw
          revert u v w hw; decide
        · rintro ⟨_, _, w, hw⟩; rw [Digraph.isImmorality_iff] at hw
          revert u v w hw; decide
    · rw [hD.patternGraph_arc_iff]
      simp only [ex5Cpdag, MixedGraph.ofSimpleGraph_arc, iff_false]
      rintro ⟨_, w, hw⟩; rw [Digraph.isImmorality_iff] at hw; revert u v w hw; decide
  have h13 : ex5Cpdag.IsMeek13Closed :=
    isMeek13Closed_of_disjoint_targets fun a b c ha ↦ by simp [ex5Cpdag] at ha
  have hC_eq : ex5Cpdag = D.essentialGraph :=
    hD.eq_essentialGraph_of_meek13Reach_patternGraph
      (hpat ▸ (MixedGraph.meek13Reach_iff).mpr .refl) h13
  have hC : ex5Cpdag.IsCPDAG := MixedGraph.isCPDAG_iff.mpr ⟨D, hD, hC_eq⟩
  have hc : ConsistentWith ex5Cpdag (tieredKnowledge τ) := by
    refine consistentWith_iff.mpr ⟨D, hC_eq ▸ hD.essentialGraph_represents_self, ?_⟩
    rw [digraphEncodes_tieredKnowledge_iff]; intro u v huv
    change u.val < v.val at huv
    rcases (by revert u v huv; decide :
        (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hmono.1, hmono.1.trans hmono.2, hmono.2]
  have hm1 : (applyTiered ex5Cpdag τ).IsMeek1Closed := by
    rw [MixedGraph.isMeek1Closed_iff]; intro b c hr
    obtain ⟨hd, a, ha, hna⟩ := MixedGraph.meekRule1_iff.mp hr
    simp only [applyTiered_underlyingGraph, ex5Cpdag, MixedGraph.underlyingGraph_ofSimpleGraph,
      SimpleGraph.top_adj] at hna
    rw [not_not] at hna
    subst hna
    exact (applyTiered ex5Cpdag τ).disjoint_digon_arc hd.symm ha
  exact ⟨hC, hc, (meek1Closure_eq_essentialMPDAG hC hc
    (isMeek1ClosureOf_iff.mpr ⟨(MixedGraph.meek1Reach_iff).mpr .refl, hm1⟩)).symm⟩

/-- **Example 5**: in the complete 3-node undirected CPDAG `ex5Cpdag`, every
edge is fully shielded, the four tiered MPDAGs `G_α, G_β, G_γ, G_δ` are pairwise distinct,
`τ_γ` and `τ_δ` are incomparable, both are strictly more informative than `τ_β`, and `τ_α` is
strictly more informative than all three. -/
theorem ex5_distinct_and_informative :
    ex5Cpdag.IsCPDAG ∧
    (∀ u v : Fin 3, u ≠ v → IsFullyShieldedEdge ex5Cpdag u v) ∧
    (essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauAlpha) ≠
      essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauBeta)) ∧
    (essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauAlpha) ≠
      essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauGamma)) ∧
    (essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauAlpha) ≠
      essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauDelta)) ∧
    (essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauBeta) ≠
      essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauGamma)) ∧
    (essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauBeta) ≠
      essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauDelta)) ∧
    (essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauGamma) ≠
      essentialMPDAG ex5Cpdag (tieredKnowledge ex5TauDelta)) ∧
    ¬ IsMoreInformative ex5Cpdag (tieredKnowledge ex5TauGamma) (tieredKnowledge ex5TauDelta) ∧
    ¬ IsMoreInformative ex5Cpdag (tieredKnowledge ex5TauDelta) (tieredKnowledge ex5TauGamma) ∧
    IsStrictlyMoreInformative ex5Cpdag
      (tieredKnowledge ex5TauGamma) (tieredKnowledge ex5TauBeta) ∧
    IsStrictlyMoreInformative ex5Cpdag
      (tieredKnowledge ex5TauDelta) (tieredKnowledge ex5TauBeta) ∧
    IsStrictlyMoreInformative ex5Cpdag
      (tieredKnowledge ex5TauAlpha) (tieredKnowledge ex5TauBeta) ∧
    IsStrictlyMoreInformative ex5Cpdag
      (tieredKnowledge ex5TauAlpha) (tieredKnowledge ex5TauGamma) ∧
    IsStrictlyMoreInformative ex5Cpdag
      (tieredKnowledge ex5TauAlpha) (tieredKnowledge ex5TauDelta) := by
  have ha := ex5Cpdag_isCPDAG_and_consistent ex5TauAlpha (by simp [ex5TauAlpha_apply])
  have hb := ex5Cpdag_isCPDAG_and_consistent ex5TauBeta (by simp [ex5TauBeta_apply])
  have hg := ex5Cpdag_isCPDAG_and_consistent ex5TauGamma (by simp [ex5TauGamma_apply])
  have hd := ex5Cpdag_isCPDAG_and_consistent ex5TauDelta (by simp [ex5TauDelta_apply])
  have hfs : ∀ u v : Fin 3, u ≠ v → IsFullyShieldedEdge ex5Cpdag u v := fun u v hne ↦ by
    rw [isFullyShieldedEdge_iff]
    refine ⟨(MixedGraph.underlyingGraph_ofSimpleGraph _).symm ▸
      (@SimpleGraph.top_adj (Fin 3) u v).mpr hne, ?_⟩
    ext w; simp only [ex5Cpdag, MixedGraph.underlyingGraph_ofSimpleGraph, Set.mem_sdiff,
      SimpleGraph.mem_neighborSet, SimpleGraph.top_adj, Set.mem_singleton_iff]
    revert u v w hne; decide
  have hne_arc : ∀ {τ₁ τ₂ : TieredOrdering (Fin 3)} (u v : Fin 3),
      (applyTiered ex5Cpdag τ₁).arc u v → ¬ (applyTiered ex5Cpdag τ₂).arc u v →
      applyTiered ex5Cpdag τ₁ ≠ applyTiered ex5Cpdag τ₂ := fun _ _ h1 h2 heq ↦ h2 (heq ▸ h1)
  have hstrict_of : ∀ {τ₁ τ₂ : TieredOrdering (Fin 3)},
      essentialMPDAG ex5Cpdag (tieredKnowledge τ₁) = applyTiered ex5Cpdag τ₁ →
      essentialMPDAG ex5Cpdag (tieredKnowledge τ₂) = applyTiered ex5Cpdag τ₂ →
      (∀ u v : Fin 3, (applyTiered ex5Cpdag τ₂).arc u v → (applyTiered ex5Cpdag τ₁).arc u v) →
      (∃ u v : Fin 3, (applyTiered ex5Cpdag τ₁).arc u v ∧ ¬ (applyTiered ex5Cpdag τ₂).arc u v) →
      IsStrictlyMoreInformative ex5Cpdag (tieredKnowledge τ₁) (tieredKnowledge τ₂) := by
    intro τ₁ τ₂ e₁ e₂ hsub ⟨u, v, hu, hnu⟩
    rw [isStrictlyMoreInformative_iff, isMoreInformative_iff, isContainedIn_iff, e₁, e₂]
    exact ⟨⟨by simp, hsub⟩, hne_arc u v hu hnu⟩
  refine ⟨ha.1, hfs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha.2.2, hb.2.2]
    exact hne_arc 0 1 (by simp [ex5Cpdag, ex5TauAlpha_apply])
      (by simp [ex5Cpdag, ex5TauBeta_apply])
  · rw [ha.2.2, hg.2.2]
    exact hne_arc 1 2 (by simp [ex5Cpdag, ex5TauAlpha_apply])
      (by simp [ex5Cpdag, ex5TauGamma_apply])
  · rw [ha.2.2, hd.2.2]
    exact hne_arc 0 1 (by simp [ex5Cpdag, ex5TauAlpha_apply])
      (by simp [ex5Cpdag, ex5TauDelta_apply])
  · rw [hb.2.2, hg.2.2]
    exact (hne_arc 0 1 (by simp [ex5Cpdag, ex5TauGamma_apply])
      (by simp [ex5Cpdag, ex5TauBeta_apply])).symm
  · rw [hb.2.2, hd.2.2]
    exact (hne_arc 0 2 (by simp [ex5Cpdag, ex5TauDelta_apply])
      (by simp [ex5Cpdag, ex5TauBeta_apply])).symm
  · rw [hg.2.2, hd.2.2]
    exact hne_arc 0 1 (by simp [ex5Cpdag, ex5TauGamma_apply])
      (by simp [ex5Cpdag, ex5TauDelta_apply])
  · rw [isMoreInformative_iff, isContainedIn_iff, hg.2.2, hd.2.2]
    intro ⟨_, hle⟩
    have := hle 1 2 (by simp [ex5Cpdag, ex5TauDelta_apply])
    simp only [applyTiered_arc, ex5Cpdag, MixedGraph.ofSimpleGraph_arc,
      MixedGraph.ofSimpleGraph_digon, SimpleGraph.top_adj, false_or, ex5TauGamma_apply] at this
    revert this; decide
  · rw [isMoreInformative_iff, isContainedIn_iff, hg.2.2, hd.2.2]
    intro ⟨_, hle⟩
    have := hle 0 1 (by simp [ex5Cpdag, ex5TauGamma_apply])
    simp only [applyTiered_arc, ex5Cpdag, MixedGraph.ofSimpleGraph_arc,
      MixedGraph.ofSimpleGraph_digon, SimpleGraph.top_adj, false_or, ex5TauDelta_apply] at this
    revert this; decide
  · exact hstrict_of hg.2.2 hb.2.2
      (fun u v h ↦ by
        simp only [applyTiered_arc, ex5Cpdag, MixedGraph.ofSimpleGraph_arc,
          MixedGraph.ofSimpleGraph_digon, SimpleGraph.top_adj, false_or, ex5TauBeta_apply] at h
        exfalso; revert u v h; decide)
      ⟨0, 1, by simp [ex5Cpdag, ex5TauGamma_apply], by simp [ex5Cpdag, ex5TauBeta_apply]⟩
  · exact hstrict_of hd.2.2 hb.2.2
      (fun u v h ↦ by
        simp only [applyTiered_arc, ex5Cpdag, MixedGraph.ofSimpleGraph_arc,
          MixedGraph.ofSimpleGraph_digon, SimpleGraph.top_adj, false_or, ex5TauBeta_apply] at h
        exfalso; revert u v h; decide)
      ⟨0, 2, by simp [ex5Cpdag, ex5TauDelta_apply], by simp [ex5Cpdag, ex5TauBeta_apply]⟩
  · exact hstrict_of ha.2.2 hb.2.2
      (fun u v h ↦ by
        simp only [applyTiered_arc, ex5Cpdag, MixedGraph.ofSimpleGraph_arc,
          MixedGraph.ofSimpleGraph_digon, SimpleGraph.top_adj, false_or, ex5TauBeta_apply] at h
        exfalso; revert u v h; decide)
      ⟨0, 1, by simp [ex5Cpdag, ex5TauAlpha_apply], by simp [ex5Cpdag, ex5TauBeta_apply]⟩
  · exact hstrict_of ha.2.2 hg.2.2
      (fun u v h ↦ by
        simp only [applyTiered_arc, ex5Cpdag, MixedGraph.ofSimpleGraph_arc,
          MixedGraph.ofSimpleGraph_digon, SimpleGraph.top_adj, false_or,
          ex5TauGamma_apply, ex5TauAlpha_apply] at h ⊢
        revert u v h; decide)
      ⟨1, 2, by simp [ex5Cpdag, ex5TauAlpha_apply], by simp [ex5Cpdag, ex5TauGamma_apply]⟩
  · exact hstrict_of ha.2.2 hd.2.2
      (fun u v h ↦ by
        simp only [applyTiered_arc, ex5Cpdag, MixedGraph.ofSimpleGraph_arc,
          MixedGraph.ofSimpleGraph_digon, SimpleGraph.top_adj, false_or,
          ex5TauDelta_apply, ex5TauAlpha_apply] at h ⊢
        revert u v h; decide)
      ⟨0, 1, by simp [ex5Cpdag, ex5TauAlpha_apply], by simp [ex5Cpdag, ex5TauDelta_apply]⟩

end Example5

section PracticalExample

/-- Underlying 9-node cohort-study DAG on `Fin 9` (`A=0..I=8`, Section 4.4). -/
def pracDag : Digraph (Fin 9) :=
  digraphOfList
    [(0, 1), (0, 2), (0, 4), (1, 2), (2, 3), (3, 5), (4, 5), (4, 6), (4, 7),
      (5, 7), (5, 8), (6, 7), (7, 8)]

private lemma pracDag_elem (u v : Fin 9) :
    pracDag.Adj u v ↔
      ([(0, 1), (0, 2), (0, 4), (1, 2), (2, 3), (3, 5), (4, 5), (4, 6),
        (4, 7), (5, 7), (5, 8), (6, 7), (7, 8)] : List (Fin 9 × Fin 9)).elem (u, v) = true :=
  digraphOfList_adj _ u v

/-- Adjacency characterization of `pracDag`. -/
@[simp] theorem pracDag_adj (u v : Fin 9) :
    pracDag.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) ∨
      (u = 4 ∧ v = 6) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 7) ∨ (u = 5 ∧ v = 8) ∨
      (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 8) := by
  rw [pracDag_elem]; simp [Prod.ext_iff]

/-- Acyclicity of `pracDag`. -/
theorem isAcyclic_pracDag : pracDag.IsAcyclic :=
  isAcyclic_of_lt Fin.val fun u v h ↦ by
    rw [pracDag_elem] at h; revert u v h; decide

/-- CPDAG `C` of `pracDag` (`\label{fig:practicalexample}` with dashed `A → E` and dotted
`E → G` undirected). -/
def pracCpdag : MixedGraph (Fin 9) :=
  mixedOfLists
    [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (2, 3), (3, 2), (0, 4), (4, 0),
      (4, 6), (6, 4)]
    [(3, 5), (4, 5), (4, 7), (5, 7), (5, 8), (6, 7), (7, 8)]
    (by decide) (by decide) (by decide) (by decide)

private lemma pracCpdag_digon_elem (u v : Fin 9) :
    pracCpdag.digon.Adj u v ↔
      ([(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (2, 3), (3, 2),
        (0, 4), (4, 0), (4, 6), (6, 4)] : List (Fin 9 × Fin 9)).elem (u, v) = true :=
  mixedOfLists_digon_adj u v

/-- Digon adjacency of `pracCpdag`. -/
@[simp] theorem pracCpdag_digon_adj (u v : Fin 9) :
    pracCpdag.digon.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨
      (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 6) ∨
      (u = 6 ∧ v = 4) := by
  rw [pracCpdag_digon_elem]; simp [Prod.ext_iff]

private lemma pracCpdag_arc_elem (u v : Fin 9) :
    pracCpdag.arc u v ↔
      ([(3, 5), (4, 5), (4, 7), (5, 7), (5, 8), (6, 7), (7, 8)] :
        List (Fin 9 × Fin 9)).elem (u, v) = true :=
  mixedOfLists_arc u v

/-- Directed arcs of `pracCpdag`. -/
@[simp] theorem pracCpdag_arc (u v : Fin 9) :
    pracCpdag.arc u v ↔ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) ∨ (u = 4 ∧ v = 7) ∨
      (u = 5 ∧ v = 7) ∨ (u = 5 ∧ v = 8) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 8) := by
  rw [pracCpdag_arc_elem]; simp [Prod.ext_iff]

/-- Wave 1–2 MPDAG shown in Figure `\ref{fig:practicalexample}`: adds `A → E` (`0 → 4`) and
`E → G` (`4 → 6`) while wave 1 `{A, B, C, D}` remains undirected. -/
def pracMpdagWave : MixedGraph (Fin 9) :=
  mixedOfLists
    [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (2, 3), (3, 2)]
    [(0, 4), (4, 6), (3, 5), (4, 5), (4, 7), (5, 7), (5, 8), (6, 7), (7, 8)]
    (by decide) (by decide) (by decide) (by decide)

private lemma pracMpdagWave_digon_elem (u v : Fin 9) :
    pracMpdagWave.digon.Adj u v ↔
      ([(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (2, 3), (3, 2)] :
        List (Fin 9 × Fin 9)).elem (u, v) = true :=
  mixedOfLists_digon_adj u v

/-- Digon adjacency of `pracMpdagWave`. -/
@[simp] theorem pracMpdagWave_digon_adj (u v : Fin 9) :
    pracMpdagWave.digon.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨
      (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 2) := by
  rw [pracMpdagWave_digon_elem]; simp [Prod.ext_iff]

private lemma pracMpdagWave_arc_elem (u v : Fin 9) :
    pracMpdagWave.arc u v ↔
      ([(0, 4), (4, 6), (3, 5), (4, 5), (4, 7), (5, 7), (5, 8), (6, 7),
        (7, 8)] : List (Fin 9 × Fin 9)).elem (u, v) = true :=
  mixedOfLists_arc u v

/-- Directed arcs of `pracMpdagWave`. -/
@[simp] theorem pracMpdagWave_arc (u v : Fin 9) :
    pracMpdagWave.arc u v ↔ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 6) ∨ (u = 3 ∧ v = 5) ∨
      (u = 4 ∧ v = 5) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 7) ∨ (u = 5 ∧ v = 8) ∨
      (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 8) := by
  rw [pracMpdagWave_arc_elem]; simp [Prod.ext_iff]

/-- Wave 1–2 tiered ordering on `Fin 9`: wave 1 `{A..D} ↦ 1`, wave 2 `{E..I} ↦ 2`. -/
def pracTauWave : TieredOrdering (Fin 9) := ![1, 1, 1, 1, 2, 2, 2, 2, 2]

/-- Pointwise evaluation of `pracTauWave`. -/
@[simp] theorem pracTauWave_apply (v : Fin 9) :
    pracTauWave v = ![1, 1, 1, 1, 2, 2, 2, 2, 2] v := by with_unfolding_all rfl

private lemma pracDag_immorality_iff (u v w : Fin 9) :
    pracDag.IsImmorality u v w ↔
      (u = 3 ∧ v = 5 ∧ w = 4) ∨ (u = 4 ∧ v = 5 ∧ w = 3) ∨
      (u = 5 ∧ v = 7 ∧ w = 6) ∨ (u = 6 ∧ v = 7 ∧ w = 5) := by
  rw [Digraph.isImmorality_iff]; simp only [pracDag_elem]
  fin_cases v <;> (revert u w; decide)

/-- **Practical example (Section 4.4)**: `pracCpdag` equals
`pracDag.essentialGraph` and is a CPDAG. -/
theorem pracCpdag_eq_essentialGraph :
    pracCpdag = pracDag.essentialGraph ∧ pracCpdag.IsCPDAG := by
  have harc_pat : ∀ u v : Fin 9,
      pracDag.patternGraph.arc u v ↔
        (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7) := by
    intro u v; rw [isAcyclic_pracDag.patternGraph_arc_iff]
    simp only [pracDag_elem, pracDag_immorality_iff]
    constructor
    · rintro ⟨h, w, hw⟩
      rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by decide, 4, .inl ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨by decide, 3, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨by decide, 6, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩
      · exact ⟨by decide, 5, .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩
  have hdig_pat : ∀ u v : Fin 9,
      pracDag.patternGraph.digon.Adj u v ↔
        u ≠ v ∧ (pracDag.Adj u v ∨ pracDag.Adj v u) ∧
          ¬ ((u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7)) ∧
          ¬ ((v = 3 ∧ u = 5) ∨ (v = 4 ∧ u = 5) ∨ (v = 5 ∧ u = 7) ∨ (v = 6 ∧ u = 7)) := by
    intro u v; rw [Digraph.patternGraph_digon_adj, harc_pat, harc_pat]
  have hund_pat : pracDag.patternGraph.underlyingGraph = pracDag.toSimpleGraphInclusive :=
    Digraph.patternGraph_underlyingGraph pracDag
  let G₁ := pracDag.patternGraph.orientArc 4 7
  let G₂ := G₁.orientArc 5 8
  have hr₁ : pracDag.patternGraph.MeekRule2 4 7 := by
    rw [MixedGraph.meekRule2_iff]
    refine ⟨(hdig_pat 4 7).mpr ?_, 5, (harc_pat 4 5).mpr (by simp), (harc_pat 5 7).mpr (by simp)⟩
    simp only [pracDag_elem]; decide
  have hr₂ : G₁.MeekRule1 5 8 := by
    rw [MixedGraph.meekRule1_iff]; refine ⟨?_, 3, ?_, ?_⟩
    · simp only [G₁, MixedGraph.orientArc_digon_adj, hdig_pat, pracDag_elem]; decide
    · simp only [G₁, MixedGraph.orientArc_arc, harc_pat]; simp
    · simp only [G₁, MixedGraph.orientArc_underlyingGraph, hund_pat,
        toSimpleGraphInclusive_adj_iff, pracDag_elem]; decide
  have hr₃ : G₂.MeekRule1 7 8 := by
    rw [MixedGraph.meekRule1_iff]; refine ⟨?_, 6, ?_, ?_⟩
    · simp only [G₂, G₁, MixedGraph.orientArc_digon_adj, hdig_pat, pracDag_elem]; decide
    · simp only [G₂, G₁, MixedGraph.orientArc_arc, harc_pat]; simp
    · simp only [G₂, G₁, MixedGraph.orientArc_underlyingGraph, hund_pat,
        toSimpleGraphInclusive_adj_iff, pracDag_elem]; decide
  have hd47 : pracDag.patternGraph.digon.Adj 4 7 := by
    rw [hdig_pat]; simp only [pracDag_elem]; decide
  have hd58 : G₁.digon.Adj 5 8 := by
    simp only [G₁, MixedGraph.orientArc_digon_adj, hdig_pat, pracDag_elem]; decide
  have hd78 : G₂.digon.Adj 7 8 := by
    simp only [G₂, G₁, MixedGraph.orientArc_digon_adj, hdig_pat, pracDag_elem]; decide
  have hG₃ : G₂.orientArc 7 8 = pracCpdag := by
    ext u v
    · simp only [G₂, G₁, MixedGraph.orientArc_digon_adj, hdig_pat, pracDag_elem,
        pracCpdag_digon_elem]
      fin_cases u <;> (revert v; decide)
    · simp only [G₂, G₁, MixedGraph.orientArc_arc, hd47, hd58, hd78, harc_pat,
        pracCpdag_arc_elem, true_and]
      fin_cases u <;> (revert v; decide)
  have hreach : pracDag.patternGraph.Meek13Reach pracCpdag :=
    (MixedGraph.meek13Reach_iff).mpr
      (((Relation.ReflTransGen.single (isMeek13Step_orientArc_meek2 hr₁)).tail
        (isMeek13Step_orientArc_meek1 hr₂)).tail (hG₃ ▸ isMeek13Step_orientArc_meek1 hr₃))
  have h13 : pracCpdag.IsMeek13Closed := isMeek13Closed_of_disjoint_targets fun a b c ha hd ↦ by
    rw [pracCpdag_arc_elem] at ha; rw [pracCpdag_digon_elem] at hd
    revert a b c ha hd; decide
  have heq := isAcyclic_pracDag.eq_essentialGraph_of_meek13Reach_patternGraph hreach h13
  exact ⟨heq, MixedGraph.isCPDAG_iff.mpr ⟨pracDag, isAcyclic_pracDag, heq⟩⟩

/-- **Practical example (Section 4.4)**: wave 1–2 background
knowledge yields `pracMpdagWave`, adding `0 → 4` (`A → E`) and `4 → 6` (`E → G`) to `pracCpdag`
while leaving wave 1 `{0, 1, 2, 3}` undirected. -/
theorem pracMpdagWave_eq_essentialMPDAG :
    ConsistentWith pracCpdag (tieredKnowledge pracTauWave) ∧
    essentialMPDAG pracCpdag (tieredKnowledge pracTauWave) = pracMpdagWave ∧
    (∀ u v : Fin 9, (u, v) ≠ (0, 4) → (u, v) ≠ (4, 6) →
      (pracMpdagWave.arc u v ↔ pracCpdag.arc u v)) ∧
    pracMpdagWave.arc 0 4 ∧ ¬ pracCpdag.arc 0 4 ∧
    pracMpdagWave.arc 4 6 ∧ ¬ pracCpdag.arc 4 6 := by
  have hc : ConsistentWith pracCpdag (tieredKnowledge pracTauWave) := by
    refine consistentWith_iff.mpr ⟨pracDag, ?_,
      (digraphEncodes_tieredKnowledge_iff pracDag pracTauWave).mpr fun u v h ↦ ?_⟩
    · rw [pracCpdag_eq_essentialGraph.1]; exact isAcyclic_pracDag.essentialGraph_represents_self
    · rw [pracDag_elem] at h; revert u v h; decide
  have hr : (applyTiered pracCpdag pracTauWave).MeekRule1 4 6 := by
    rw [MixedGraph.meekRule1_iff]; refine ⟨?_, 0, ?_, ?_⟩
    · simp only [applyTiered_digon_adj, pracCpdag_digon_elem, pracTauWave_apply]; decide
    · simp only [applyTiered_arc, pracCpdag_arc_elem, pracCpdag_digon_elem, pracTauWave_apply]
      decide
    · simp only [applyTiered_underlyingGraph, MixedGraph.underlyingGraph_adj,
        pracCpdag_digon_elem, pracCpdag_arc_elem]; decide
  have hG₁ : (applyTiered pracCpdag pracTauWave).orientArc 4 6 = pracMpdagWave := by
    ext u v
    · simp only [MixedGraph.orientArc_digon_adj, applyTiered_digon_adj, pracCpdag_digon_elem,
        pracTauWave_apply, pracMpdagWave_digon_elem]
      fin_cases u <;> (revert v; decide)
    · simp only [MixedGraph.orientArc_arc, applyTiered_arc, applyTiered_digon_adj,
        pracCpdag_arc_elem, pracCpdag_digon_elem, pracTauWave_apply, pracMpdagWave_arc_elem]
      fin_cases u <;> (revert v; decide)
  have hm1 : pracMpdagWave.IsMeek1Closed := isMeek1Closed_of_disjoint_targets fun a b c ha hd ↦ by
    rw [pracMpdagWave_arc_elem] at ha; rw [pracMpdagWave_digon_elem] at hd
    revert a b c ha hd; decide
  have heq := (meek1Closure_eq_essentialMPDAG pracCpdag_eq_essentialGraph.2 hc
    (isMeek1ClosureOf_iff.mpr ⟨(MixedGraph.meek1Reach_iff).mpr
      (.single (orient_step_of_eq hr hG₁)), hm1⟩)).symm
  refine ⟨hc, heq, fun u v h1 h2 ↦ ?_,
    by rw [pracMpdagWave_arc_elem]; decide, by rw [pracCpdag_arc_elem]; decide,
    by rw [pracMpdagWave_arc_elem]; decide, by rw [pracCpdag_arc_elem]; decide⟩
  simp only [pracMpdagWave_arc_elem, pracCpdag_arc_elem]; revert u v h1 h2; decide

/-- **Practical example (Section 4.4, full orientation)**: any consistent tiered ordering `τ` with
`τ(A) < τ(B) < τ(x)` for all `x ∈ {C..I}` (regardless of how `C` and `D` are ordered) orients
every edge of `pracCpdag`. -/
theorem prac_early_split_orients_all {τ : TieredOrdering (Fin 9)}
    (hc : ConsistentWith pracCpdag (tieredKnowledge τ))
    (h01 : τ 0 < τ 1) (h1r : ∀ x : Fin 9, x ≠ 0 → x ≠ 1 → τ 1 < τ x) :
    (essentialMPDAG pracCpdag (tieredKnowledge τ)).digon = ⊥ := by
  have harc : ∀ u v : Fin 9,
      ([(0, 1), (0, 2), (1, 2), (0, 4)] : List (Fin 9 × Fin 9)).elem (u, v) = true →
      (essentialMPDAG pracCpdag (tieredKnowledge τ)).arc u v := fun u v h ↦ by
    refine arc_essentialMPDAG_of_tieredUndirected hc ((tieredUndirected_arc _ _ _ _).mpr ⟨?_, ?_⟩)
    · rw [pracCpdag_digon_elem]; revert u v h; decide
    · rcases (by revert u v h; decide :
          (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 4)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h01
      · exact lt_trans h01 (h1r 2 (by decide) (by decide))
      · exact h1r 2 (by decide) (by decide)
      · exact lt_trans h01 (h1r 4 (by decide) (by decide))
  have h123 : IsForcedByTieredPath pracCpdag τ 2 3 := by
    rw [isForcedByTieredPath_iff]
    refine ⟨[1, 2, 3], isUnshieldedPath_iff.mpr ⟨isSimplePath_iff.mpr
        ⟨by simp, by decide, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩,
      by simp, ⟨by simp, h1r 2 (by decide) (by decide)⟩, ⟨by simp, rfl, rfl⟩⟩
    · simp only [List.length_cons, List.length_nil] at hi
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph, pracCpdag_digon_elem]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [List.length_cons, List.length_nil] at hi
      obtain rfl : i = 0 := by omega
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph, Nat.zero_add,
        List.getElem_cons_zero, List.getElem_cons_succ, pracCpdag_digon_elem]
      decide
  have h046 : IsForcedByTieredPath pracCpdag τ 4 6 := by
    rw [isForcedByTieredPath_iff]
    refine ⟨[0, 4, 6], isUnshieldedPath_iff.mpr ⟨isSimplePath_iff.mpr
        ⟨by simp, by decide, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩,
      by simp, ⟨by simp, lt_trans h01 (h1r 4 (by decide) (by decide))⟩, ⟨by simp, rfl, rfl⟩⟩
    · simp only [List.length_cons, List.length_nil] at hi
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph, pracCpdag_digon_elem]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [List.length_cons, List.length_nil] at hi
      obtain rfl : i = 0 := by omega
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph, Nat.zero_add,
        List.getElem_cons_zero, List.getElem_cons_succ, pracCpdag_digon_elem]
      decide
  have h23 : (essentialMPDAG pracCpdag (tieredKnowledge τ)).arc 2 3 :=
    (essentialMPDAG_tiered_arc_iff_isForcedByTieredPath pracCpdag_eq_essentialGraph.2 hc 2 3).mpr
      (.inr h123)
  have h46 : (essentialMPDAG pracCpdag (tieredKnowledge τ)).arc 4 6 :=
    (essentialMPDAG_tiered_arc_iff_isForcedByTieredPath pracCpdag_eq_essentialGraph.2 hc 4 6).mpr
      (.inr h046)
  have hlist : ∀ x y : Fin 9,
      ([(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (2, 3), (3, 2),
        (0, 4), (4, 0), (4, 6), (6, 4)] : List (Fin 9 × Fin 9)).elem (x, y) = true →
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
      (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
      (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0) ∨ (x = 4 ∧ y = 6) ∨ (x = 6 ∧ y = 4) := by
    decide
  ext u v; simp only [SimpleGraph.bot_adj, iff_false]
  intro hd
  have he := (essentialMPDAG_digon_adj pracCpdag (tieredKnowledge τ) u v).mp hd
  rcases (pracCpdag.underlyingGraph_adj u v).mp he.1 with hd' | ha | ha
  · rw [pracCpdag_digon_elem] at hd'
    rcases hlist u v hd' with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he.2.1 (harc 0 1 (by decide))
    · exact he.2.2 (harc 0 1 (by decide))
    · exact he.2.1 (harc 0 2 (by decide))
    · exact he.2.2 (harc 0 2 (by decide))
    · exact he.2.1 (harc 1 2 (by decide))
    · exact he.2.2 (harc 1 2 (by decide))
    · exact he.2.1 h23
    · exact he.2.2 h23
    · exact he.2.1 (harc 0 4 (by decide))
    · exact he.2.2 (harc 0 4 (by decide))
    · exact he.2.1 h46
    · exact he.2.2 h46
  · exact he.2.1 ((essentialMPDAG_arc pracCpdag (tieredKnowledge τ) u v).mpr
      ⟨pracCpdag.adj_underlyingGraph_of_arc ha, hc, fun _ hrep _ ↦ hrep.adj_of_arc ha⟩)
  · exact he.2.2 ((essentialMPDAG_arc pracCpdag (tieredKnowledge τ) v u).mpr
      ⟨pracCpdag.adj_underlyingGraph_of_arc ha, hc, fun _ hrep _ ↦ hrep.adj_of_arc ha⟩)

end PracticalExample

end Papers.arxiv_2306_01638
