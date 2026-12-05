module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v1), https://arxiv.org/abs/2303.16700v1.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2303_16700.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Plotnikov's Hamiltonicity Criterion and Separator Bounds

Formalization of the graph-theoretic definitions, separator-cardinality criterion, and $2$-connected
sufficiency theorem from Section 3 (`\label{s:plotnikov}`, `Hamiltonicity.tex`, lines 464–484) of
J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs of segments in
$\mathbb{R}^2$ are almost all hamiltonian* (`arXiv:2303.16700v1`).

## Main declarations

- **Plotnikov separators, vertex cuts, and boundary sharpness**:
  - `pathEndpointsVertexSet`, `IsPlotnikovSeparator`: the vertex set $\mathbf{P}(X)$ of all
    simple paths with both endpoints in $X$ and subsets $U \subseteq \mathbf{P}(X) \setminus X$
    separating all distinct pairs of vertices in $X$.
  - `isPlotnikovSeparator_sdiff_pathEndpointsVertexSet`,
    `exists_isPlotnikovSeparator_of_isIndepSet`: for every independent set $X$,
    $\mathbf{P}(X) \setminus X$ itself is a Plotnikov separator of $X$, ensuring that the family
    of separators is always nonempty.
  - `isVertexCut_of_isPlotnikovSeparator`, `two_le_ncard_of_isPlotnikovSeparator`: when $H$ is
    connected and $|X| \ge 2$, every Plotnikov separator $U$ of $X$ is a nonempty vertex cut of
    $H$, and $|U| \ge 2$ when $H$ is $2$-vertex-connected on a finite vertex set.
  - `hasSpanningCycle_cycleGraph_three`,
    `not_card_le_plotnikovSeparator_cycleGraph_three_singleton`: singleton boundary witness on
    $C_3$ showing that $|X| \ge 2$ is required in the separator vertex-cut claim and the forward
    direction of Plotnikov's criterion.
- **Plotnikov's bound, claimed criterion, and sufficiency criterion**:
  - `SatisfiesPlotnikovBound`, `satisfiesPlotnikovBound_iff_ncard`,
    `satisfiesPlotnikovBound_iff_le_sInf`, `satisfiesPlotnikovBound_iff_le_sInf_ncard`,
    `PlotnikovCriterion`, `plotnikovCriterion_iff_isHamiltonian`: Plotnikov's separator bound and
    claimed Hamiltonicity characterization.
  - `satisfiesPlotnikovBound_of_twoConnected_indepNum_lt_four`: any finite $2$-vertex-connected
    graph $H$ with $\alpha(H) < 4$ whose $2$-vertex deletions leave at most $2$ connected
    components satisfies Plotnikov's bound.

## Source correspondence

- Section 3 (`Hamiltonicity.tex`, lines 465–472, Statement 12 `\label{th:wrong}`):
  - `pathEndpointsVertexSet`, `IsPlotnikovSeparator`,
    `exists_isPlotnikovSeparator_of_isIndepSet`, `isVertexCut_of_isPlotnikovSeparator`,
    `two_le_ncard_of_isPlotnikovSeparator`, `SatisfiesPlotnikovBound`,
    `satisfiesPlotnikovBound_iff_ncard`, `satisfiesPlotnikovBound_iff_le_sInf`,
    `satisfiesPlotnikovBound_iff_le_sInf_ncard`, `PlotnikovCriterion`,
    `plotnikovCriterion_iff_isHamiltonian`.
- Section 3 (`Hamiltonicity.tex`, lines 474–484, Theorem 13 `\label{thm2}`):
  - `satisfiesPlotnikovBound_of_twoConnected_indepNum_lt_four`.
- See `PlotnikovCounterexample` for the explicit $9$-vertex counterexample `plotnikovGraph` and its
  realization as a canonical `SimpleGraph.IsMinor` / `SimpleGraph.IsStepMinor` of $D(C_6)$.

## Formalization Notes

- **Singleton independent sets ($|X| = 1$) in Section 3 (`Hamiltonicity.tex`, lines 465–471,
  `arXiv:2303.16700v1`)**: Lines 465–467 introduce separators for any nonempty independent set
  $X \neq \emptyset$ and state that every separator of $X$ is a vertex cut of $H$, while
  Statement 12 (`\label{th:wrong}`, reproduced from Plotnikov (1998)) quantifies over arbitrary
  independent sets $X \subset V(H)$. When $|X| = 1$ (for instance $X = \{0\}$ in the connected
  Hamiltonian cycle graph $C_3$), every simple path with both endpoints in $X$ has support $X$, so
  $\mathbf{P}(X) \setminus X = \emptyset$; thus $U = \emptyset$ is the unique separator of $X$,
  $C_3 \setminus U \cong C_3$ remains connected ($U$ is not a vertex cut), and
  $\min_U |U| = 0 < 1 = |X|$
  (`not_card_le_plotnikovSeparator_cycleGraph_three_singleton`). Notice that the paper's own proof
  of Theorem 13 (`\label{thm2}`, lines 481–482) implicitly treats only independent sets separated
  by nonempty cuts ($|X| \ge 2$). Imposing $2 \le |X|$ in `isVertexCut_of_isPlotnikovSeparator`
  and `SatisfiesPlotnikovBound` resolves the $|X| \le 1$ degeneracy while preserving Theorem 13
  in full, since the $9$-vertex graph $H$ in `PlotnikovCounterexample` refutes
  the sufficiency direction ("Plotnikov bound implies Hamiltonian") even for $|X| \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2303_16700

open SimpleGraph

/-! ### 1. Plotnikov Separators, Vertex Cuts, and Boundary Sharpness -/

section PlotnikovSeparators

variable {V : Type*}

/-- Vertex set of $\mathbf{P}(X)$: the set of all vertices lying on at least one simple path in `H`
whose endpoints both belong to `X`. -/
def pathEndpointsVertexSet (H : SimpleGraph V) (X : Set V) : Set V :=
  {v : V | ∃ x ∈ X, ∃ y ∈ X, ∃ p : H.Walk x y, p.IsPath ∧ v ∈ p.support}

/-- Definitional unfolding of `pathEndpointsVertexSet`. -/
theorem pathEndpointsVertexSet_def (H : SimpleGraph V) (X : Set V) :
    pathEndpointsVertexSet H X =
      {v : V | ∃ x ∈ X, ∃ y ∈ X, ∃ p : H.Walk x y, p.IsPath ∧ v ∈ p.support} := rfl

@[simp, grind =]
theorem mem_pathEndpointsVertexSet_iff {H : SimpleGraph V} {X : Set V} {v : V} :
    v ∈ pathEndpointsVertexSet H X ↔
      ∃ x ∈ X, ∃ y ∈ X, ∃ p : H.Walk x y, p.IsPath ∧ v ∈ p.support := Iff.rfl

/-- Every vertex of `X` belongs to `pathEndpointsVertexSet H X` via the trivial length-zero path. -/
theorem subset_pathEndpointsVertexSet {H : SimpleGraph V} {X : Set V} :
    X ⊆ pathEndpointsVertexSet H X :=
  fun x hx ↦ ⟨x, hx, x, hx, .nil, .nil, by simp⟩

/-- For a singleton `{x}`, the only simple path with both endpoints in `{x}` is the trivial walk at
`x`, so `pathEndpointsVertexSet H {x} = {x}`. -/
@[simp]
theorem pathEndpointsVertexSet_singleton (H : SimpleGraph V) (x : V) :
    pathEndpointsVertexSet H {x} = {x} := by
  refine Set.Subset.antisymm ?_ subset_pathEndpointsVertexSet
  rintro v ⟨a, rfl, b, hb, p, hp, hv⟩
  rw [Set.mem_singleton_iff] at hb
  subst hb
  cases p with
  | nil => simpa using hv
  | @cons _ w _ hadj p' =>
    rw [Walk.cons_isPath_iff] at hp
    exact False.elim (hp.2 p'.end_mem_support)

/-- A vertex subset `U` is a Plotnikov separator of `X` in `H` if
`U ⊆ pathEndpointsVertexSet H X \ X` and no two distinct vertices of `X` lie in the same connected
component of `H.induce Uᶜ`. -/
def IsPlotnikovSeparator (H : SimpleGraph V) (X U : Set V) : Prop :=
  U ⊆ pathEndpointsVertexSet H X \ X ∧
    ∀ ⦃x y : V⦄, x ∈ X → y ∈ X → x ≠ y → ∀ hx : x ∈ Uᶜ, ∀ hy : y ∈ Uᶜ,
      ¬ (H.induce Uᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩

/-- Definitional unfolding of `IsPlotnikovSeparator`. -/
theorem isPlotnikovSeparator_def (H : SimpleGraph V) (X U : Set V) :
    IsPlotnikovSeparator H X U =
      (U ⊆ pathEndpointsVertexSet H X \ X ∧
        ∀ ⦃x y : V⦄, x ∈ X → y ∈ X → x ≠ y → ∀ hx : x ∈ Uᶜ, ∀ hy : y ∈ Uᶜ,
          ¬ (H.induce Uᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩) := rfl

/-- Every Plotnikov separator of `X` is contained in `pathEndpointsVertexSet H X \ X`. -/
theorem IsPlotnikovSeparator.subset {H : SimpleGraph V} {X U : Set V}
    (hU : IsPlotnikovSeparator H X U) : U ⊆ pathEndpointsVertexSet H X \ X :=
  hU.1

/-- Every Plotnikov separator `U` of `X` is disjoint from `X`. -/
theorem IsPlotnikovSeparator.disjoint {H : SimpleGraph V} {X U : Set V}
    (hU : IsPlotnikovSeparator H X U) : Disjoint X U :=
  Set.disjoint_left.mpr fun _ hxX hxU ↦ (hU.1 hxU).2 hxX

/-- Every element of `X` lies in the complement `Uᶜ` of any Plotnikov separator `U` of `X`. -/
theorem IsPlotnikovSeparator.mem_compl_of_mem {H : SimpleGraph V} {X U : Set V}
    (hU : IsPlotnikovSeparator H X U) {x : V} (hx : x ∈ X) : x ∈ Uᶜ :=
  fun hxU ↦ (hU.1 hxU).2 hx

private lemma no_path_avoiding_sdiff_of_isIndepSet {H : SimpleGraph V} {X : Set V}
    (hX : H.IsIndepSet X) :
    ∀ (n : ℕ) {x y : V}, x ∈ X → y ∈ X → x ≠ y → ∀ p : H.Walk x y,
      p.length = n → p.IsPath → (∀ z ∈ p.support, z ∉ pathEndpointsVertexSet H X \ X) → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hx hy hxy p hlen hp havoid
    cases p with
    | nil => exact hxy rfl
    | @cons _ w _ hadj p' =>
      have hp_orig := hp
      rw [Walk.cons_isPath_iff] at hp
      rcases hp with ⟨hp', _⟩
      have hw_supp : w ∈ (Walk.cons hadj p').support :=
        Walk.support_cons _ _ ▸ List.mem_cons_of_mem x p'.start_mem_support
      have hw_in_path : w ∈ pathEndpointsVertexSet H X :=
        ⟨x, hx, y, hy, Walk.cons hadj p', hp_orig, hw_supp⟩
      have hwX : w ∈ X := by
        by_contra hwNotX
        exact havoid w hw_supp ⟨hw_in_path, hwNotX⟩
      by_cases hwy : w = y
      · subst hwy
        exact hX hx hy hxy hadj
      · refine ih p'.length ?_ hwX hy hwy p' rfl hp' fun z hz ↦
          havoid z (Walk.support_cons _ _ ▸ List.mem_cons_of_mem x hz)
        rw [← hlen, Walk.length_cons]
        omega

/-- For any independent set `X` of `H`, the full internal-vertex set
`pathEndpointsVertexSet H X \ X` is a Plotnikov separator of `X`. -/
theorem isPlotnikovSeparator_sdiff_pathEndpointsVertexSet {H : SimpleGraph V} {X : Set V}
    (hX : H.IsIndepSet X) :
    IsPlotnikovSeparator H X (pathEndpointsVertexSet H X \ X) := by
  refine ⟨Set.Subset.rfl, fun x y hx hy hxy hxU hyU hreach ↦ ?_⟩
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  let emb : H.induce (pathEndpointsVertexSet H X \ X)ᶜ ↪g H := Embedding.induce _
  have hp : (q.map emb.toHom).IsPath := hq.map emb.injective
  refine no_path_avoiding_sdiff_of_isIndepSet hX (q.map emb.toHom).length
    (x := emb.toHom ⟨x, hxU⟩) (y := emb.toHom ⟨y, hyU⟩) hx hy hxy
    (q.map emb.toHom) rfl hp fun z hz ↦ ?_
  rw [Walk.support_map, List.mem_map] at hz
  rcases hz with ⟨⟨w, hw⟩, _, rfl⟩
  exact hw

/-- For any independent set `X` of `H`, the set of Plotnikov separators of `X` is nonempty. -/
theorem exists_isPlotnikovSeparator_of_isIndepSet {H : SimpleGraph V} {X : Set V}
    (hX : H.IsIndepSet X) :
    ∃ U : Set V, IsPlotnikovSeparator H X U :=
  ⟨pathEndpointsVertexSet H X \ X, isPlotnikovSeparator_sdiff_pathEndpointsVertexSet hX⟩

/-- Whenever `2 ≤ X.ncard`, every Plotnikov separator `U` of `X` leaves `H.induce Uᶜ` not
preconnected. -/
theorem not_preconnected_induce_compl_of_isPlotnikovSeparator {H : SimpleGraph V} {X U : Set V}
    (hX : 2 ≤ X.ncard) (hU : IsPlotnikovSeparator H X U) :
    ¬ (H.induce Uᶜ).Preconnected := by
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega : 1 < X.ncard)).1
  intro hpre
  exact hU.2 hx hy hxy (hU.mem_compl_of_mem hx) (hU.mem_compl_of_mem hy)
    (hpre ⟨x, hU.mem_compl_of_mem hx⟩ ⟨y, hU.mem_compl_of_mem hy⟩)

/-- When `H` is connected and `2 ≤ X.ncard`, every Plotnikov separator `U` of `X` is a nonempty
vertex cut of `H` (`U.Nonempty` and `¬ (H.induce Uᶜ).Preconnected`). -/
theorem isVertexCut_of_isPlotnikovSeparator {H : SimpleGraph V} {X U : Set V}
    (hH : H.Connected) (hX : 2 ≤ X.ncard) (hU : IsPlotnikovSeparator H X U) :
    U.Nonempty ∧ ¬ (H.induce Uᶜ).Preconnected := by
  have hnotpre := not_preconnected_induce_compl_of_isPlotnikovSeparator hX hU
  refine ⟨Set.nonempty_iff_ne_empty.mpr fun hEmpty ↦ hnotpre ?_, hnotpre⟩
  subst hEmpty
  intro u v
  obtain ⟨p⟩ := hH.preconnected u.1 v.1
  exact ⟨p.induce _ fun _ _ ↦ Set.notMem_empty _⟩

/-- On a finite `2`-vertex-connected graph `H`, every Plotnikov separator `U` of a vertex subset
`X` with `2 ≤ X.ncard` has cardinality at least `2`. -/
theorem two_le_ncard_of_isPlotnikovSeparator [Finite V] {H : SimpleGraph V} {X U : Set V}
    (hH : H.IsVertexConnected 2) (hX : 2 ≤ X.ncard) (hU : IsPlotnikovSeparator H X U) :
    2 ≤ U.ncard := by
  by_contra! hlt
  have hencard : U.encard < 2 := by
    rw [(Set.toFinite U).encard_eq_coe]
    exact_mod_cast hlt
  exact not_preconnected_induce_compl_of_isPlotnikovSeparator hX hU
    ((isVertexConnected_iff.mp hH).2 hencard)

/-- The triangle `cycleGraph 3` admits a spanning cycle. -/
theorem hasSpanningCycle_cycleGraph_three : HasSpanningCycle (cycleGraph 3) :=
  hasSpanningCycle_of_isHamiltonianCycle (Walk.IsHamiltonianCycle.cycleGraph_cycle 0)

/-- On `cycleGraph 3`, the empty set is the unique Plotnikov separator of the singleton independent
set `{(0 : Fin 3)}`. -/
@[simp]
theorem isPlotnikovSeparator_cycleGraph_three_singleton_iff {U : Set (Fin 3)} :
    IsPlotnikovSeparator (cycleGraph 3) {(0 : Fin 3)} U ↔ U = ∅ := by
  constructor
  · intro hU
    have hsub := hU.subset
    rw [pathEndpointsVertexSet_singleton, sdiff_self, Set.bot_eq_empty,
      Set.subset_empty_iff] at hsub
    exact hsub
  · rintro rfl
    refine ⟨Set.empty_subset _, ?_⟩
    intro x y hx hy hxy
    rw [Set.mem_singleton_iff] at hx hy
    exact False.elim (hxy (hx.trans hy.symm))

/-- Singleton boundary witness on `cycleGraph 3`: `cycleGraph 3` is connected and Hamiltonian with
a spanning cycle, `X = {(0 : Fin 3)}` is a nonempty independent set of cardinality `1`, and `U = ∅`
is the unique Plotnikov separator of `X`, leaving `(cycleGraph 3).induce ∅ᶜ` connected with
`U.ncard = 0 < 1 = X.ncard`. -/
theorem not_card_le_plotnikovSeparator_cycleGraph_three_singleton :
    (cycleGraph 3).Connected ∧
      HasSpanningCycle (cycleGraph 3) ∧
      (cycleGraph 3).IsHamiltonian ∧
      ({(0 : Fin 3)} : Set (Fin 3)).Nonempty ∧
      (cycleGraph 3).IsIndepSet {(0 : Fin 3)} ∧
      ({(0 : Fin 3)} : Set (Fin 3)).ncard = 1 ∧
      IsPlotnikovSeparator (cycleGraph 3) {(0 : Fin 3)} ∅ ∧
      ((cycleGraph 3).induce (∅ : Set (Fin 3))ᶜ).Connected ∧
      ¬ (({(0 : Fin 3)} : Set (Fin 3)).ncard ≤ (∅ : Set (Fin 3)).ncard) ∧
      sInf (Set.ncard '' {U : Set (Fin 3) |
          IsPlotnikovSeparator (cycleGraph 3) {(0 : Fin 3)} U}) <
        ({(0 : Fin 3)} : Set (Fin 3)).ncard := by
  have hspan : HasSpanningCycle (cycleGraph 3) := hasSpanningCycle_cycleGraph_three
  have hsep_set :
      {U : Set (Fin 3) | IsPlotnikovSeparator (cycleGraph 3) {(0 : Fin 3)} U} = {∅} := by
    ext U; simp
  have hind_conn : ((cycleGraph 3).induce (∅ : Set (Fin 3))ᶜ).Connected := by
    rw [Set.compl_empty]
    let isoUniv : cycleGraph 3 ≃g (cycleGraph 3).induce Set.univ :=
      { toEquiv := (Equiv.Set.univ (Fin 3)).symm, map_rel_iff' := Iff.rfl }
    exact isoUniv.connected_iff.mp connected_cycleGraph_add_one
  have hindep0 : (cycleGraph 3).IsIndepSet {(0 : Fin 3)} :=
    fun _ ha _ hb hne ↦ False.elim (hne (ha.trans hb.symm))
  refine ⟨connected_cycleGraph_add_one, hspan, hspan.isHamiltonian, Set.singleton_nonempty 0,
    hindep0, Set.ncard_singleton 0,
    isPlotnikovSeparator_cycleGraph_three_singleton_iff.mpr rfl, hind_conn, ?_, ?_⟩
  · simp
  · rw [hsep_set]
    simp

/-- Plotnikov's separator cardinality bound (with `2 ≤ X.ncard`): for every independent set `X` of
`H` with at least `2` vertices and every Plotnikov separator `U` of `X`,
`(X.ncard : ℕ∞) ≤ U.encard` (comparing against `U.encard` so infinite separators have infinite
cardinality rather than totalized `0`). -/
def SatisfiesPlotnikovBound (H : SimpleGraph V) : Prop :=
  ∀ ⦃X U : Set V⦄, H.IsIndepSet X → 2 ≤ X.ncard → IsPlotnikovSeparator H X U →
    (X.ncard : ℕ∞) ≤ U.encard

/-- Definitional unfolding of `SatisfiesPlotnikovBound`. -/
theorem satisfiesPlotnikovBound_def (H : SimpleGraph V) :
    SatisfiesPlotnikovBound H =
      ∀ ⦃X U : Set V⦄, H.IsIndepSet X → 2 ≤ X.ncard → IsPlotnikovSeparator H X U →
        (X.ncard : ℕ∞) ≤ U.encard := rfl

/-- On a finite vertex type, `SatisfiesPlotnikovBound` is equivalent to `X.ncard ≤ U.ncard` for
every independent set `X` with `2 ≤ X.ncard` and every Plotnikov separator `U` of `X`. -/
theorem satisfiesPlotnikovBound_iff_ncard [Finite V] {H : SimpleGraph V} :
    SatisfiesPlotnikovBound H ↔
      ∀ ⦃X U : Set V⦄, H.IsIndepSet X → 2 ≤ X.ncard → IsPlotnikovSeparator H X U →
        X.ncard ≤ U.ncard := by
  rw [satisfiesPlotnikovBound_def]
  refine forall_congr' fun X ↦ forall_congr' fun U ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← (Set.toFinite U).cast_ncard_eq, Nat.cast_le]

/-- Equivalence between the universal formulation of `SatisfiesPlotnikovBound` and the infimum
formulation `(X.ncard : ℕ∞) ≤ sInf (Set.encard '' {U | IsPlotnikovSeparator H X U})`. -/
theorem satisfiesPlotnikovBound_iff_le_sInf {H : SimpleGraph V} :
    SatisfiesPlotnikovBound H ↔
      ∀ ⦃X : Set V⦄, H.IsIndepSet X → 2 ≤ X.ncard →
        (X.ncard : ℕ∞) ≤ sInf (Set.encard '' {U : Set V | IsPlotnikovSeparator H X U}) := by
  rw [satisfiesPlotnikovBound_def]
  constructor
  · intro h X hX hX2
    refine le_sInf ?_
    rintro _ ⟨U, hU, rfl⟩
    exact h hX hX2 hU
  · intro h X U hX hX2 hU
    exact (h hX hX2).trans (sInf_le ⟨U, hU, rfl⟩)

/-- On a finite vertex type, `SatisfiesPlotnikovBound` is equivalent to the `ℕ`-valued infimum
bound `X.ncard ≤ sInf (Set.ncard '' {U | IsPlotnikovSeparator H X U})`, justified by nonemptiness
of the separator family (`exists_isPlotnikovSeparator_of_isIndepSet`). -/
theorem satisfiesPlotnikovBound_iff_le_sInf_ncard [Finite V] {H : SimpleGraph V} :
    SatisfiesPlotnikovBound H ↔
      ∀ ⦃X : Set V⦄, H.IsIndepSet X → 2 ≤ X.ncard →
        X.ncard ≤ sInf (Set.ncard '' {U : Set V | IsPlotnikovSeparator H X U}) := by
  rw [satisfiesPlotnikovBound_iff_ncard]
  constructor
  · intro h X hX hX2
    obtain ⟨U₀, hU₀⟩ := exists_isPlotnikovSeparator_of_isIndepSet hX
    refine le_csInf ⟨U₀.ncard, U₀, hU₀, rfl⟩ ?_
    rintro _ ⟨U, hU, rfl⟩
    exact h hX hX2 hU
  · intro h X U hX hX2 hU
    exact (h hX hX2).trans (Nat.sInf_le ⟨U, hU, rfl⟩)

/-- Plotnikov's claimed Hamiltonicity criterion on vertex type `V`: every connected simple graph `H`
on `V` has a spanning cycle if and only if `SatisfiesPlotnikovBound H`. -/
def PlotnikovCriterion (V : Type*) : Prop :=
  ∀ H : SimpleGraph V, H.Connected → (HasSpanningCycle H ↔ SatisfiesPlotnikovBound H)

/-- Definitional unfolding of `PlotnikovCriterion`. -/
theorem plotnikovCriterion_def (V : Type*) :
    PlotnikovCriterion V =
      ∀ H : SimpleGraph V, H.Connected → (HasSpanningCycle H ↔ SatisfiesPlotnikovBound H) := rfl

/-- On any finite vertex type with at least `2` vertices, `PlotnikovCriterion V` is equivalent to
the corresponding characterization using `SimpleGraph.IsHamiltonian`. -/
theorem plotnikovCriterion_iff_isHamiltonian [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) :
    PlotnikovCriterion V ↔
      ∀ H : SimpleGraph V, H.Connected → (H.IsHamiltonian ↔ SatisfiesPlotnikovBound H) := by
  rw [plotnikovCriterion_def]
  refine forall_congr' fun H ↦ imp_congr_right fun _ ↦ ?_
  rw [hasSpanningCycle_iff_isHamiltonian_of_two_le_card hV]

/-! ### 2. General $2$-Connected Sufficiency Criterion and Contraction Minors -/

/-- General sufficiency criterion for `SatisfiesPlotnikovBound`: if `H` is a finite
`2`-vertex-connected simple graph with independence number `H.indepNum < 4` such that deleting any
`2`-element vertex set leaves at most `2` connected components, then `SatisfiesPlotnikovBound H`. -/
theorem satisfiesPlotnikovBound_of_twoConnected_indepNum_lt_four [Finite V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) (hindep : H.indepNum < 4)
    (hcomp : ∀ U : Set V, U.ncard = 2 → Nat.card (H.induce Uᶜ).ConnectedComponent ≤ 2) :
    SatisfiesPlotnikovBound H := by
  rw [satisfiesPlotnikovBound_iff_ncard]
  intro X U hX hX2 hU
  have hU2 : 2 ≤ U.ncard := two_le_ncard_of_isPlotnikovSeparator h2 hX2 hU
  have hXfin : X.Finite := Set.toFinite X
  have hXcard_le : X.ncard ≤ 3 := by
    have hindF : H.IsIndepSet (hXfin.toFinset : Set V) := by
      rwa [hXfin.coe_toFinset]
    have hle := hindF.card_le_indepNum
    rw [Set.ncard_eq_toFinset_card X hXfin]
    omega
  by_contra! hlt
  have hX3 : X.ncard = 3 := by omega
  have hU_eq : U.ncard = 2 := by omega
  let f : ↥X → (H.induce Uᶜ).ConnectedComponent :=
    fun x ↦ (H.induce Uᶜ).connectedComponentMk ⟨x.1, hU.mem_compl_of_mem x.2⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hreach : (H.induce Uᶜ).Reachable ⟨x.1, hU.mem_compl_of_mem x.2⟩
        ⟨y.1, hU.mem_compl_of_mem y.2⟩ := ConnectedComponent.eq.mp hxy
    exact hU.2 x.2 y.2 (Subtype.coe_ne_coe.mpr hne) (hU.mem_compl_of_mem x.2)
      (hU.mem_compl_of_mem y.2) hreach
  have hfin_cc : Finite (H.induce Uᶜ).ConnectedComponent :=
    Finite.of_surjective _ Quot.exists_rep
  have hcard_inj : Nat.card ↥X ≤ Nat.card (H.induce Uᶜ).ConnectedComponent :=
    Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_coe_set_eq] at hcard_inj
  have hcc_le := hcomp U hU_eq
  omega

end PlotnikovSeparators

end Papers.arxiv_2303_16700
