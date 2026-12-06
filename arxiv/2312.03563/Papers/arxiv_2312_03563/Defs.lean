module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "A note on the
   chromatic number of the square of a sparse random graph", arXiv:2312.03563,
   https://arxiv.org/abs/2312.03563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
public import PaperLib.Probability.Independence.DependencyGraph

/-!
# Canonical Definitions, Asymptotic Parameters, and Deterministic List-Coloring Engine

This module establishes the foundational definitions, asymptotic parameter regimes, induced
edge-counting decompositions, and deterministic list-coloring theorems in Lean with standard axioms
for the formalization of Frieze and Raut's result on the chromatic and list chromatic numbers of
the square of a sparse binomial random graph $G_{n, c / n}$.

## Main declarations

- **Sparse random graph law & w.h.p. predicate**:
  - `sparseProb`, `sparseGnp`: edge probability $\mathrm{proj}_{[0, 1]}(c / n)$ and binomial random
    graph measure $G(\mathrm{Fin}\,n, p)$ on `SimpleGraph (Fin n)`.
  - `HoldsWhp`: with-high-probability predicate $\mathbb{P}(P_n(G)) \to 1$ as $n \to \infty$,
    with monotonicity, eventual implication, finite conjunction, and complement-zero equivalence.
  - `graphSquare`: square $G^2 = G^{(2)}$ via `SimpleGraph.graphPower G 2`, with explicit two-step
    adjacency characterization and closed-neighborhood clique lemmas.
- **Decidability-free finite graph invariants & asymptotic parameters**:
  - `deg`, `maxDeg`, `degIn`, `squareNbrCountIn`, `inducedEdgeCount`, `totalEdgeCount`:
    classical-free-signature wrappers matching `SimpleGraph.degree`, `SimpleGraph.maxDegree`, and
    induced edge counts without leaking `[DecidableRel G.Adj]` binders into random-graph theorems.
  - `thetaParam`, `epsParam`, `deltaOneBound`, `targetListSize`, `kZeroParam`, `sZeroThreshold`:
    asymptotic scales $\theta(n) = 4 \log\log\log n / \log\log n$, $\varepsilon(n) = \sqrt{\theta}$,
    $\Delta_1 = (1 + 2\theta^{1/3})\Delta$, $q = (1 + 3\theta^{1/3})\Delta$,
    $k_0 = 2/\varepsilon^2$, and $s_0 = n / (10 c k_0)$, together with `tendsto_log_log_atTop`,
    `tendsto_log_log_log_atTop`, positivity, and `Tendsto ... (nhds 0)` limits.
  - `highDegSet`, `vEpsSet`, `closedHighDegSet`, `wEpsSet`, `IsGoodDegreeTuple`: high-degree vertex
    loci $V_\alpha$, closed neighborhoods $W_\alpha$, and good degree $m$-tuples $L_m$.
  - `maxSquareEdgesOfCard`, `extCommonNbrCount`, `typeOneSum`, `typeTwoPathCount`, `typeTwoWeight`:
    extremal induced $G^2$-edge count $\nu_s$, external common-neighbor counts $a_{k, S}$ (with the
    explicit $(v, T)$ pair bijection), and Type-1 ($2 \le k \le \varepsilon\Delta$) / Type-2
    square-edge decompositions.
- **Deterministic chromatic & list-coloring engine**:
  - `maxDeg_add_one_le_chromaticNumber_graphSquare`,
    `chromaticNumber_graphSquare_le_listChromaticNumber`: clique lower bound
    $\Delta(G) + 1 \le \chi(G^2) \le \chi_\ell(G^2)$ for nonempty finite graphs.
  - `isChoosable_of_hereditary_edge_bound`: sharp hereditary edge-density list-coloring theorem
    showing that $e_H(S) \le r |S|$ for all $S$ implies $(\lfloor 2r \rfloor + 1)$-choosability,
    paired with the $K_3$ sharpness counterexample `hereditary_edge_bound_completeGraph_fin3` and
    `not_isChoosable_two_completeGraph_fin3` refuting raw $(r + 1)$-choosability at $r = 1$.
  - `isChoosable_of_three_step_partition`, `isChoosable_graphSquare_of_three_step`: three-stage
    greedy list-coloring engine along $A \subseteq B \subseteq V$ and its specialization to
    $V_\varepsilon \subseteq W_\varepsilon \subseteq \mathrm{Fin}\,n$.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (Introduction & Overview, Figure 1): `sparseProb`, `sparseGnp`, `HoldsWhp`,
  `graphSquare`, `targetListSize`, `maxDeg_add_one_le_chromaticNumber_graphSquare`,
  `isChoosable_of_three_step_partition`, `isChoosable_graphSquare_of_three_step`.
- Section 2 (Asymptotic parameters, $V_\alpha$, $W_\alpha$, $L_m$, Figure 3, Type-1/Type-2 split,
  and hereditary density coloring): `thetaParam`, `epsParam`, `deltaOneBound`, `kZeroParam`,
  `sZeroThreshold`, `highDegSet`, `vEpsSet`, `closedHighDegSet`, `wEpsSet`, `IsGoodDegreeTuple`,
  `maxSquareEdgesOfCard`, `extCommonNbrCount`, `typeOneSum`, `typeTwoPathCount`, `typeTwoWeight`,
  `inducedEdgeCount_graphSquare_le_add_typeOne_typeTwo`, `isChoosable_of_hereditary_edge_bound`.
- Section 3 (Greedy three-step list coloring): `isChoosable_of_three_step_partition`,
  `isChoosable_graphSquare_of_three_step`.

## Formalization Notes

In the proof of the hereditary edge-density list-coloring corollary in Section 2 of
`arXiv:2312.03563v1`, a set $S$ of size $t + 1$ with at most $r(t + 1)$ edges has degree sum
$2 e(S) \le 2 r (t + 1)$, guaranteeing a vertex of degree at most $\lfloor 2r \rfloor$ rather than
$\lfloor r \rfloor$ (for $K_3$ with $r = 1$, every $S \subseteq V(K_3)$ satisfies $e(S) \le |S|$,
yet $\chi_\ell(K_3) = 3 > 2$; see `hereditary_edge_bound_completeGraph_fin3` and
`not_isChoosable_two_completeGraph_fin3`). While `isChoosable_of_hereditary_edge_bound`
establishes the sharp general bound $\lfloor 2r \rfloor + 1$, Corollary 9 itself still holds
verbatim with $(\lfloor (6 + 2c)\varepsilon \Delta \rfloor + 1)$-choosability in
`LowDegreeColoring.lean` by tightening the induced $G^2$-edge bound on subsets disjoint from
$W_\varepsilon(G)$ to $3 \varepsilon \Delta |S|$.
-/

public section

namespace Papers.arxiv_2312_03563

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Sparse Random Graph Law, `HoldsWhp`, and Graph Square -/

/-- Clamped sparse edge probability $\mathrm{proj}_{[0, 1]}(c / n) \in [0, 1]$. -/
noncomputable def sparseProb (c : ℝ) (n : ℕ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (c / (n : ℝ))

/-- Definitional expansion of `sparseProb`. -/
theorem sparseProb_def (c : ℝ) (n : ℕ) :
    sparseProb c n = Set.projIcc (0 : ℝ) 1 zero_le_one (c / (n : ℝ)) := by rfl

/-- When $0 \le c \le n$, `(sparseProb c n : ℝ)` equals $c / n$ without clamping. -/
@[simp, grind =]
theorem sparseProb_coe_eq {c : ℝ} {n : ℕ} (hc : 0 ≤ c) (hcn : c ≤ n) :
    (sparseProb c n : ℝ) = c / (n : ℝ) := by
  rw [sparseProb_def, Set.coe_projIcc]
  have h0 : 0 ≤ c / (n : ℝ) := div_nonneg hc (Nat.cast_nonneg n)
  have h1 : c / (n : ℝ) ≤ 1 := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr hcn
  rw [min_eq_right h1, max_eq_right h0]

/-- For any $c > 0$, `(sparseProb c n : ℝ) = c / n` holds for all sufficiently large $n$. -/
theorem eventually_sparseProb_coe_eq {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (sparseProb c n : ℝ) = c / (n : ℝ) := by
  filter_upwards [eventually_ge_atTop ⌈c⌉₊] with n hn
  exact sparseProb_coe_eq hc.le ((Nat.le_ceil c).trans (by exact_mod_cast hn))

/-- The sparse Erdős–Rényi binomial random graph law $G(\mathrm{Fin}\,n, \mathrm{sparseProb}\,c\,n)$
on `SimpleGraph (Fin n)`. -/
noncomputable def sparseGnp (c : ℝ) (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) (sparseProb c n)

/-- Definitional expansion of `sparseGnp`. -/
theorem sparseGnp_def (c : ℝ) (n : ℕ) :
    sparseGnp c n = SimpleGraph.binomialRandom (Fin n) (sparseProb c n) := by rfl

/-- `sparseGnp c n` is a probability measure for every $c \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
instance instIsProbabilityMeasureSparseGnp (c : ℝ) (n : ℕ) :
    IsProbabilityMeasure (sparseGnp c n) := by
  rw [sparseGnp_def]
  infer_instance

/-- A sequence of graph properties $P_n$ on `SimpleGraph (Fin n)` holds *with high probability*
(`HoldsWhp c P`) if $\mathbb{P}_{G \sim G(n, c/n)}(P_n(G)) \to 1$ as $n \to \infty$. -/
def HoldsWhp (c : ℝ) (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  Tendsto (fun n : ℕ ↦ (sparseGnp c n).real {G : SimpleGraph (Fin n) | P n G}) atTop (nhds 1)

/-- Definitional expansion of `HoldsWhp`. -/
theorem holdsWhp_def (c : ℝ) (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) :
    HoldsWhp c P =
      Tendsto (fun n : ℕ ↦ (sparseGnp c n).real {G : SimpleGraph (Fin n) | P n G})
        atTop (nhds 1) := by rfl

/-- Logical characterization of `HoldsWhp`. -/
@[simp, grind =]
theorem holdsWhp_iff {c : ℝ} {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} :
    HoldsWhp c P ↔
      Tendsto (fun n : ℕ ↦ (sparseGnp c n).real {G : SimpleGraph (Fin n) | P n G})
        atTop (nhds 1) := Iff.rfl

/-- Characterization of `HoldsWhp` via failure probability tending to $0$. -/
theorem holdsWhp_iff_tendsto_compl_zero {c : ℝ} {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} :
    HoldsWhp c P ↔
      Tendsto (fun n : ℕ ↦ (sparseGnp c n).real {G : SimpleGraph (Fin n) | ¬ P n G})
        atTop (nhds 0) := by
  have hcompl : ∀ n : ℕ,
      (sparseGnp c n).real {G : SimpleGraph (Fin n) | ¬ P n G} =
        1 - (sparseGnp c n).real {G : SimpleGraph (Fin n) | P n G} := fun n ↦ by
    have hm : MeasurableSet {G : SimpleGraph (Fin n) | P n G} := (Set.toFinite _).measurableSet
    change (sparseGnp c n).real ({G : SimpleGraph (Fin n) | P n G}ᶜ) = _
    rw [probReal_compl_eq_one_sub hm]
  simp_rw [holdsWhp_iff, hcompl]
  constructor
  · intro h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · intro h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- Eventual deterministic truth implies `HoldsWhp`. -/
theorem holdsWhp_of_eventually {c : ℝ} {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), P n G) : HoldsWhp c P := by
  rw [holdsWhp_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hP] with n hn
  have heq : {G : SimpleGraph (Fin n) | P n G} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hn
  rw [heq, probReal_univ]

/-- Eventual constant proposition lifting to `HoldsWhp`. -/
theorem holdsWhp_const_eventually {c : ℝ} {Q : ℕ → Prop} (hQ : ∀ᶠ n : ℕ in atTop, Q n) :
    HoldsWhp c (fun n _ ↦ Q n) :=
  holdsWhp_of_eventually (hQ.mono fun _ hn _ ↦ hn)

/-- Eventual monotonicity of `HoldsWhp`: if $P_n$ holds w.h.p. and eventually
$P_n(G) \Rightarrow Q_n(G)$ for all $G$, then $Q_n$ holds w.h.p. -/
theorem HoldsWhp.mono_eventually {c : ℝ} {P Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : HoldsWhp c P)
    (himp : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), P n G → Q n G) :
    HoldsWhp c Q := by
  rw [holdsWhp_iff_tendsto_compl_zero] at hP ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hP
  filter_upwards [himp] with n hn
  exact measureReal_mono (fun G hG hPG ↦ hG (hn G hPG)) (measure_ne_top _ _)

/-- Pointwise monotonicity of `HoldsWhp`. -/
theorem HoldsWhp.mono {c : ℝ} {P Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : HoldsWhp c P) (himp : ∀ n G, P n G → Q n G) : HoldsWhp c Q :=
  hP.mono_eventually (Eventually.of_forall himp)

/-- Binary conjunction closure of `HoldsWhp`. -/
theorem HoldsWhp.and {c : ℝ} {P Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : HoldsWhp c P) (hQ : HoldsWhp c Q) :
    HoldsWhp c (fun n G ↦ P n G ∧ Q n G) := by
  rw [holdsWhp_iff_tendsto_compl_zero] at hP hQ ⊢
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using hP.add hQ)
  have hsub : {G : SimpleGraph (Fin n) | ¬ (P n G ∧ Q n G)} ⊆
      {G : SimpleGraph (Fin n) | ¬ P n G} ∪ {G : SimpleGraph (Fin n) | ¬ Q n G} := by
    intro G hG
    rw [Set.mem_ofPred_eq, not_and_or] at hG
    exact hG
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- The square $G^2$ of a simple graph $G$, defined as `SimpleGraph.graphPower G 2`. -/
def graphSquare {V : Type*} (G : SimpleGraph V) : SimpleGraph V :=
  G.graphPower 2

/-- Definitional expansion of `graphSquare`. -/
theorem graphSquare_def {V : Type*} (G : SimpleGraph V) :
    graphSquare G = G.graphPower 2 := by rfl

private lemma edist_le_two_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    G.edist u v ≤ 2 ↔ u = v ∨ G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  constructor
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (by norm_num : ((2 : ℕ) : ℕ∞) ≠ ⊤) h)
      have hlen : p.length ≤ 2 := by
        have hp' : (p.length : ℕ∞) ≤ (2 : ℕ) := hp ▸ h
        exact Nat.cast_le.mp hp'
      cases p with
      | nil => exact Or.inl rfl
      | @cons _ w _ hadj₁ q =>
        cases q with
        | nil => exact Or.inr (Or.inl hadj₁)
        | @cons _ x _ hadj₂ r =>
          cases r with
          | nil => exact Or.inr (Or.inr ⟨w, hadj₁, hadj₂⟩)
          | @cons _ _ _ _ s =>
            simp only [Walk.length_cons] at hlen
            omega
  · rintro (rfl | hadj | ⟨w, h1, h2⟩)
    · simp
    · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by norm_num)
    · exact (edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by norm_num)

/-- Two distinct vertices are adjacent in `graphSquare G` if and only if they are adjacent in $G$
or share a common $G$-neighbor. -/
@[simp, grind =]
theorem graphSquare_adj {V : Type*} {G : SimpleGraph V} {u v : V} :
    (graphSquare G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v) := by
  rw [graphSquare_def, graphPower_adj]
  change (u ≠ v ∧ G.edist u v ≤ 2) ↔ _
  rw [edist_le_two_iff]
  constructor
  · rintro ⟨hne, rfl | hadj | h2⟩
    · exact (hne rfl).elim
    · exact ⟨hne, Or.inl hadj⟩
    · exact ⟨hne, Or.inr h2⟩
  · rintro ⟨hne, hadj | h2⟩
    · exact ⟨hne, Or.inr (Or.inl hadj)⟩
    · exact ⟨hne, Or.inr (Or.inr h2)⟩

/-- Every edge of $G$ is an edge of `graphSquare G`. -/
theorem le_graphSquare {V : Type*} (G : SimpleGraph V) : G ≤ graphSquare G :=
  fun _ _ hadj ↦ graphSquare_adj.mpr ⟨hadj.ne, Or.inl hadj⟩

/-- Monotonicity of `graphSquare` with respect to spanning subgraphs. -/
theorem graphSquare_mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H) :
    graphSquare G ≤ graphSquare H :=
  graphPower_mono hGH le_rfl

/-- The open neighborhood `G.neighborSet v` forms a clique in `graphSquare G`. -/
theorem isClique_neighborSet_graphSquare {V : Type*} (G : SimpleGraph V) (v : V) :
    (graphSquare G).IsClique (G.neighborSet v) :=
  fun _ hu _ hw hne ↦ graphSquare_adj.mpr ⟨hne, Or.inr ⟨v, hu.symm, hw⟩⟩

/-- The closed neighborhood `insert v (G.neighborSet v)` forms a clique in `graphSquare G`. -/
theorem isClique_insert_neighborSet_graphSquare {V : Type*} (G : SimpleGraph V) (v : V) :
    (graphSquare G).IsClique (insert v (G.neighborSet v)) := by
  intro a ha b hb hne
  rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
    rcases Set.mem_insert_iff.mp hb with rfl | hb'
  · exact (hne rfl).elim
  · exact le_graphSquare G hb'
  · exact le_graphSquare G ha'.symm
  · exact isClique_neighborSet_graphSquare G v ha' hb' hne

/-! ### 2. Decidability-Free Finite Graph Invariants -/

/-- Classical-decidability-free vertex degree on a finite vertex type, avoiding leaked
`[DecidableRel G.Adj]` binders in random-graph statements. -/
noncomputable def deg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical exact G.degree v

/-- Definitional expansion of `deg` as `(G.neighborSet v).ncard`. -/
theorem deg_eq_ncard_neighborSet {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    deg G v = (G.neighborSet v).ncard := by
  classical simp [deg]

/-- Bridge from `deg G v` to `G.degree v` when `[DecidableRel G.Adj]` is available. -/
@[simp, grind =]
theorem deg_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    deg G v = G.degree v := by
  rw [deg_eq_ncard_neighborSet, G.ncard_neighborSet v]

/-- Classical-decidability-free maximum degree on a finite vertex type. -/
noncomputable def maxDeg {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact G.maxDegree

/-- Bridge from `maxDeg G` to `G.maxDegree` when `[DecidableRel G.Adj]` is available. -/
@[simp, grind =]
theorem maxDeg_eq_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDeg G = G.maxDegree := by
  unfold maxDeg
  congr!

/-- Every vertex degree is bounded above by `maxDeg G`. -/
theorem deg_le_maxDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    deg G v ≤ maxDeg G := by
  classical simpa using G.degree_le_maxDegree v

/-- On a nonempty finite graph, `maxDeg G` is attained at some vertex. -/
theorem exists_deg_eq_maxDeg {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, deg G v = maxDeg G := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact ⟨v, by simpa using hv.symm⟩

/-- Upper bound criterion for `maxDeg G`. -/
theorem maxDeg_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    maxDeg G ≤ k ↔ ∀ v : V, deg G v ≤ k := by
  classical
  simp only [maxDeg_eq_maxDegree, deg_eq_degree]
  exact ⟨fun h v ↦ (G.degree_le_maxDegree v).trans h, G.maxDegree_le_of_forall_degree_le k⟩

/-- Number of $G$-neighbors of `v` lying inside a finite vertex subset `S`. -/
noncomputable def degIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ := by
  classical exact (S.filter fun u ↦ G.Adj v u).card

/-- Definitional characterization of `degIn` via `Set.ncard`. -/
theorem degIn_eq_ncard_inter {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    degIn G S v = (G.neighborSet v ∩ (S : Set V)).ncard := by
  classical
  unfold degIn
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [and_comm]

/-- `degIn G S v` is at most `deg G v`. -/
theorem degIn_le_deg {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) (v : V) :
    degIn G S v ≤ deg G v := by
  rw [degIn_eq_ncard_inter, deg_eq_ncard_neighborSet]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

/-- On `Finset.univ`, `degIn G Finset.univ v` equals `deg G v`. -/
@[simp, grind =]
theorem degIn_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    degIn G Finset.univ v = deg G v := by
  rw [degIn_eq_ncard_inter, deg_eq_ncard_neighborSet, Finset.coe_univ, Set.inter_univ]

/-- Number of `(graphSquare G)`-neighbors of `v` lying inside `U`. -/
noncomputable def squareNbrCountIn {V : Type*}
    (G : SimpleGraph V) (U : Finset V) (v : V) : ℕ :=
  degIn (graphSquare G) U v

/-- Definitional expansion of `squareNbrCountIn`. -/
theorem squareNbrCountIn_def {V : Type*}
    (G : SimpleGraph V) (U : Finset V) (v : V) :
    squareNbrCountIn G U v = degIn (graphSquare G) U v := by rfl

/-- Filter-cardinality characterization of `squareNbrCountIn`. -/
theorem squareNbrCountIn_eq_card_filter {V : Type*}
    (G : SimpleGraph V) (U : Finset V) (v : V)
    [DecidablePred fun u ↦ (graphSquare G).Adj v u] :
    squareNbrCountIn G U v = (U.filter fun u ↦ (graphSquare G).Adj v u).card := by
  rw [squareNbrCountIn_def]
  unfold degIn
  congr!

/-- Number of edges of `G` with both endpoints in `S : Finset V`. -/
noncomputable def inducedEdgeCount {V : Type*}
    (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical exact (G.induce (S : Set V)).edgeFinset.card

/-- Definitional characterization of `inducedEdgeCount` via `edgeSet.ncard`. -/
theorem inducedEdgeCount_eq_ncard_edgeSet {V : Type*}
    (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeCount G S = (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  unfold inducedEdgeCount
  rw [← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]

/-- Bridge from `inducedEdgeCount G S` to `(G.induce (S : Set V)).edgeFinset.card`. -/
@[simp, grind =]
theorem inducedEdgeCount_eq_card_edgeFinset {V : Type*}
    (G : SimpleGraph V) (S : Finset V) [DecidableRel (G.induce (S : Set V)).Adj] :
    inducedEdgeCount G S = (G.induce (S : Set V)).edgeFinset.card := by
  rw [inducedEdgeCount_eq_ncard_edgeSet, ← (G.induce (S : Set V)).coe_edgeFinset,
    Set.ncard_coe_finset]

/-- Total number of edges in a finite simple graph `G`. -/
noncomputable def totalEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact G.edgeFinset.card

/-- Definitional characterization of `totalEdgeCount` via `G.edgeSet.ncard`. -/
theorem totalEdgeCount_eq_ncard_edgeSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    totalEdgeCount G = G.edgeSet.ncard := by
  classical
  unfold totalEdgeCount
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- Bridge from `totalEdgeCount G` to `G.edgeFinset.card` when `[DecidableRel G.Adj]` holds. -/
@[simp, grind =]
theorem totalEdgeCount_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalEdgeCount G = G.edgeFinset.card := by
  rw [totalEdgeCount_eq_ncard_edgeSet, ← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- On `Finset.univ`, `inducedEdgeCount G Finset.univ` equals `totalEdgeCount G`. -/
@[simp, grind =]
theorem inducedEdgeCount_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    inducedEdgeCount G Finset.univ = totalEdgeCount G := by
  rw [inducedEdgeCount_eq_ncard_edgeSet, totalEdgeCount_eq_ncard_edgeSet, Finset.coe_univ]
  let e : G.induce (Set.univ : Set V) ≃g G := ⟨_root_.Equiv.Set.univ V, Iff.rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

/-- Subset monotonicity of `inducedEdgeCount`. -/
theorem inducedEdgeCount_mono_set {V : Type*} (G : SimpleGraph V)
    {S T : Finset V} (hST : S ⊆ T) :
    inducedEdgeCount G S ≤ inducedEdgeCount G T := by
  classical
  rw [inducedEdgeCount_eq_ncard_edgeSet, inducedEdgeCount_eq_ncard_edgeSet]
  let f : G.induce (S : Set V) ↪g G.induce (T : Set V) :=
    ⟨⟨fun x ↦ ⟨x.1, hST x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : T ↦ (z : V)) h)⟩,
      Iff.rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f.mapEdgeSet f.mapEdgeSet.injective

/-- Every induced edge count is bounded by `totalEdgeCount G`. -/
theorem inducedEdgeCount_le_totalEdgeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeCount G S ≤ totalEdgeCount G := by
  rw [← inducedEdgeCount_univ G]
  exact inducedEdgeCount_mono_set G (Finset.subset_univ S)

/-- Induced handshaking identity: $2 e_G(S) = \sum_{v \in S} d_S(v)$. -/
theorem two_mul_inducedEdgeCount_eq_sum_degIn {V : Type*}
    (G : SimpleGraph V) (S : Finset V) :
    2 * inducedEdgeCount G S = ∑ v ∈ S, degIn G S v := by
  classical
  unfold inducedEdgeCount degIn
  rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← (G.induce (S : Set V)).card_neighborFinset_eq_degree v]
  refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · exact Finset.mem_filter.mpr
      ⟨u.2, (SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) v u).mp hu⟩
  · intro w hw
    obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w, hwS⟩,
      (SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) v ⟨w, hwS⟩).mpr hadj, rfl⟩

/-! ### 3. Asymptotic Parameters and High-Degree Vertex Sets -/

/-- Asymptotic parameter $\theta(n) = \frac{4 \log\log\log n}{\log\log n}$ (Equation (1)). -/
noncomputable def thetaParam (n : ℕ) : ℝ :=
  4 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))

/-- Definitional expansion of `thetaParam`. -/
theorem thetaParam_def (n : ℕ) :
    thetaParam n =
      4 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) := by rfl

/-- Asymptotic high-degree threshold $\varepsilon(n) = \sqrt{\theta(n)}$. -/
noncomputable def epsParam (n : ℕ) : ℝ :=
  Real.sqrt (thetaParam n)

/-- Definitional expansion of `epsParam`. -/
theorem epsParam_def (n : ℕ) : epsParam n = Real.sqrt (thetaParam n) := by rfl

/-- Fractional-power representation $\varepsilon(n) = \theta(n)^{1/2}$. -/
theorem epsParam_eq_rpow (n : ℕ) : epsParam n = (thetaParam n) ^ ((1 : ℝ) / 2) :=
  Real.sqrt_eq_rpow (thetaParam n)

/-- Whenever $\theta(n) \ge 0$, $\varepsilon(n)^2 = \theta(n)$. -/
theorem epsParam_sq {n : ℕ} (h : 0 ≤ thetaParam n) : (epsParam n) ^ 2 = thetaParam n :=
  Real.sq_sqrt h

/-- Iterated logarithm divergence: $\log\log\log n \to +\infty$ as $n \to \infty$. -/
theorem tendsto_log_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- Iterated logarithm divergence: $\log\log n \to +\infty$ as $n \to \infty$. -/
theorem tendsto_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Eventually $\log\log n > 0$. -/
theorem eventually_log_log_pos :
    ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (n : ℝ)) :=
  tendsto_log_log_atTop.eventually_gt_atTop 0

/-- Eventually $\log\log\log n > 0$. -/
theorem eventually_log_log_log_pos :
    ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (Real.log (n : ℝ))) :=
  tendsto_log_log_log_atTop.eventually_gt_atTop 0

/-- Eventually $\theta(n) > 0$. -/
theorem eventually_thetaParam_pos : ∀ᶠ n : ℕ in atTop, 0 < thetaParam n := by
  filter_upwards [eventually_log_log_pos, eventually_log_log_log_pos] with n hll hlll
  rw [thetaParam_def]
  positivity

/-- Eventually $\varepsilon(n) > 0$. -/
theorem eventually_epsParam_pos : ∀ᶠ n : ℕ in atTop, 0 < epsParam n :=
  eventually_thetaParam_pos.mono fun _ h ↦ Real.sqrt_pos.mpr h

/-- $\theta(n) \to 0$ as $n \to \infty$. -/
theorem tendsto_thetaParam_zero : Tendsto thetaParam atTop (nhds 0) := by
  have hdiv : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) atTop (nhds 0) :=
    hdiv.comp tendsto_log_log_atTop
  have hmul : Tendsto (fun n : ℕ ↦
      4 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))))
      atTop (nhds 0) := by
    simpa using hcomp.const_mul (4 : ℝ)
  refine hmul.congr fun n ↦ ?_
  rw [thetaParam_def, mul_div_assoc]

/-- $\varepsilon(n) \to 0$ as $n \to \infty$. -/
theorem tendsto_epsParam_zero : Tendsto epsParam atTop (nhds 0) := by
  have hsqrt : Tendsto (Real.sqrt ∘ thetaParam) atTop (nhds 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).comp tendsto_thetaParam_zero
  exact hsqrt.congr fun n ↦ (epsParam_def n).symm

/-- Intermediate square-degree bound $\Delta_1(n, G) = (1 + 2\theta(n)^{1/3}) \Delta(G)$. -/
noncomputable def deltaOneBound (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (1 + 2 * (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ)

/-- Definitional expansion of `deltaOneBound`. -/
theorem deltaOneBound_def (n : ℕ) (G : SimpleGraph (Fin n)) :
    deltaOneBound n G = (1 + 2 * (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ) := by rfl

/-- Target list-size scale $q(n, G) = (1 + 3\theta(n)^{1/3}) \Delta(G)$. -/
noncomputable def targetListSize (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (1 + 3 * (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ)

/-- Definitional expansion of `targetListSize`. -/
theorem targetListSize_def (n : ℕ) (G : SimpleGraph (Fin n)) :
    targetListSize n G = (1 + 3 * (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ) := by rfl

/-- Threshold parameter $k_0(n) = 2 / \varepsilon(n)^2$. -/
noncomputable def kZeroParam (n : ℕ) : ℝ :=
  2 / (epsParam n) ^ 2

/-- Definitional expansion of `kZeroParam`. -/
theorem kZeroParam_def (n : ℕ) : kZeroParam n = 2 / (epsParam n) ^ 2 := by rfl

/-- Small-set cardinality threshold $s_0(c, n) = n / (10 c k_0(n))$. -/
noncomputable def sZeroThreshold (c : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / (10 * c * kZeroParam n)

/-- Definitional expansion of `sZeroThreshold`. -/
theorem sZeroThreshold_def (c : ℝ) (n : ℕ) :
    sZeroThreshold c n = (n : ℝ) / (10 * c * kZeroParam n) := by rfl

/-- Algebraic simplification $s_0(c, n) = n \varepsilon(n)^2 / (20 c)$ whenever
$\varepsilon(n) \ne 0$. -/
theorem sZeroThreshold_eq_mul_epsParam_sq {c : ℝ} {n : ℕ} (heps : epsParam n ≠ 0) :
    sZeroThreshold c n = (n : ℝ) * (epsParam n) ^ 2 / (20 * c) := by
  rw [sZeroThreshold_def, kZeroParam_def]
  have hsq : (epsParam n) ^ 2 ≠ 0 := pow_ne_zero 2 heps
  by_cases hc : c = 0
  · subst hc; simp
  · field_simp [hc, hsq]; ring

/-- High-degree vertex set
$V_\alpha(G) = \{v \in \mathrm{Fin}\,n : d_G(v) \ge \alpha \Delta(G)\}$. -/
noncomputable def highDegSet {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun v ↦ α * (maxDeg G : ℝ) ≤ (deg G v : ℝ)

/-- Membership characterization for `highDegSet`:
$v \in V_\alpha(G) \iff \alpha \Delta(G) \le d_G(v)$. -/
@[simp, grind =]
theorem mem_highDegSet_iff {n : ℕ} {G : SimpleGraph (Fin n)} {α : ℝ} {v : Fin n} :
    v ∈ highDegSet G α ↔ α * (maxDeg G : ℝ) ≤ (deg G v : ℝ) := by
  classical simp [highDegSet]

/-- Every vertex outside `highDegSet G α` has degree strictly less than $\alpha \Delta(G)$. -/
theorem deg_lt_of_notMem_highDegSet {n : ℕ} {G : SimpleGraph (Fin n)} {α : ℝ} {v : Fin n}
    (hv : v ∉ highDegSet G α) : (deg G v : ℝ) < α * (maxDeg G : ℝ) :=
  lt_of_not_ge (mt mem_highDegSet_iff.mpr hv)

/-- Antitonicity of `highDegSet` in $\alpha$:
$\alpha \le \beta \implies V_\beta \subseteq V_\alpha$. -/
theorem highDegSet_anti {n : ℕ} (G : SimpleGraph (Fin n)) {α β : ℝ} (hαβ : α ≤ β) :
    highDegSet G β ⊆ highDegSet G α := fun _ hv ↦
  mem_highDegSet_iff.mpr
    ((mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _)).trans (mem_highDegSet_iff.mp hv))

/-- High-degree set $V_\varepsilon(G) = V_{\varepsilon(n)}(G)$. -/
noncomputable def vEpsSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  highDegSet G (epsParam n)

/-- Definitional expansion of `vEpsSet`. -/
theorem vEpsSet_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    vEpsSet G = highDegSet G (epsParam n) := by rfl

/-- Membership characterization of `vEpsSet`. -/
@[simp, grind =]
theorem mem_vEpsSet_iff {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} :
    v ∈ vEpsSet G ↔ epsParam n * (maxDeg G : ℝ) ≤ (deg G v : ℝ) :=
  mem_highDegSet_iff

/-- Closed neighborhood $W_\alpha(G) = V_\alpha(G) \cup N_G(V_\alpha(G))$ of $V_\alpha(G)$. -/
noncomputable def closedHighDegSet {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun u ↦ u ∈ highDegSet G α ∨ ∃ v ∈ highDegSet G α, G.Adj u v

/-- Membership characterization for `closedHighDegSet`. -/
@[simp, grind =]
theorem mem_closedHighDegSet_iff {n : ℕ} {G : SimpleGraph (Fin n)} {α : ℝ} {u : Fin n} :
    u ∈ closedHighDegSet G α ↔ u ∈ highDegSet G α ∨ ∃ v ∈ highDegSet G α, G.Adj u v := by
  classical simp [closedHighDegSet]

/-- Inclusion $V_\alpha(G) \subseteq W_\alpha(G)$. -/
theorem highDegSet_subset_closedHighDegSet {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) :
    highDegSet G α ⊆ closedHighDegSet G α :=
  fun _ hu ↦ mem_closedHighDegSet_iff.mpr (Or.inl hu)

/-- Closed high-degree neighborhood $W_\varepsilon(G) = W_{\varepsilon(n)}(G)$. -/
noncomputable def wEpsSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  closedHighDegSet G (epsParam n)

/-- Definitional expansion of `wEpsSet`. -/
theorem wEpsSet_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    wEpsSet G = closedHighDegSet G (epsParam n) := by rfl

/-- Membership characterization of `wEpsSet`. -/
@[simp, grind =]
theorem mem_wEpsSet_iff {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} :
    u ∈ wEpsSet G ↔ u ∈ vEpsSet G ∨ ∃ v ∈ vEpsSet G, G.Adj u v := by
  rw [wEpsSet_def, vEpsSet_def, mem_closedHighDegSet_iff]

/-- Inclusion $V_\varepsilon(G) \subseteq W_\varepsilon(G)$. -/
theorem vEpsSet_subset_wEpsSet {n : ℕ} (G : SimpleGraph (Fin n)) :
    vEpsSet G ⊆ wEpsSet G :=
  highDegSet_subset_closedHighDegSet G (epsParam n)

/-- If $S$ is disjoint from $W_\varepsilon(G)$ and $v$ has a $G$-neighbor in $S$, then
$v \notin V_\varepsilon(G)$. -/
theorem notMem_vEpsSet_of_disjoint_wEpsSet_of_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (hdisj : Disjoint S (wEpsSet G)) {u v : Fin n}
    (hu : u ∈ S) (hadj : G.Adj v u) : v ∉ vEpsSet G :=
  fun hv ↦ Finset.disjoint_left.mp hdisj hu (mem_wEpsSet_iff.mpr (Or.inr ⟨v, hv, hadj.symm⟩))

/-- Good degree $m$-tuple predicate $L_m(G)$: every coordinate lies in
$[\varepsilon \Delta, \Delta]$ and $\sum_{i = 1}^m \ell_i \ge (1 + \theta^{1/3}) \Delta$. -/
def IsGoodDegreeTuple {n m : ℕ} (G : SimpleGraph (Fin n)) (ℓ : Fin m → ℕ) : Prop :=
  (∀ i : Fin m, epsParam n * (maxDeg G : ℝ) ≤ (ℓ i : ℝ) ∧ ℓ i ≤ maxDeg G) ∧
    (1 + (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ) ≤ ∑ i : Fin m, (ℓ i : ℝ)

/-- Definitional expansion of `IsGoodDegreeTuple`. -/
theorem isGoodDegreeTuple_def {n m : ℕ} (G : SimpleGraph (Fin n)) (ℓ : Fin m → ℕ) :
    IsGoodDegreeTuple G ℓ =
      ((∀ i : Fin m, epsParam n * (maxDeg G : ℝ) ≤ (ℓ i : ℝ) ∧ ℓ i ≤ maxDeg G) ∧
        (1 + (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ) ≤ ∑ i : Fin m, (ℓ i : ℝ)) := by rfl

/-- Logical characterization of `IsGoodDegreeTuple`. -/
@[simp, grind =]
theorem isGoodDegreeTuple_iff {n m : ℕ} {G : SimpleGraph (Fin n)} {ℓ : Fin m → ℕ} :
    IsGoodDegreeTuple G ℓ ↔
      (∀ i : Fin m, epsParam n * (maxDeg G : ℝ) ≤ (ℓ i : ℝ) ∧ ℓ i ≤ maxDeg G) ∧
        (1 + (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ) ≤ ∑ i : Fin m, (ℓ i : ℝ) :=
  Iff.rfl

/-! ### 4. Induced Square-Edge Counts and Type-1 / Type-2 Decomposition (Figure 3) -/

/-- Maximum number $\nu_s(G)$ of `graphSquare G`-edges induced on any $s$-element subset of `Fin n`
(taking the value $0$ when $s > n$). -/
noncomputable def maxSquareEdgesOfCard {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ :=
  (Finset.powersetCard s (Finset.univ : Finset (Fin n))).sup (inducedEdgeCount (graphSquare G))

/-- Definitional expansion of `maxSquareEdgesOfCard`. -/
theorem maxSquareEdgesOfCard_def {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) :
    maxSquareEdgesOfCard G s =
      (Finset.powersetCard s (Finset.univ : Finset (Fin n))).sup
        (inducedEdgeCount (graphSquare G)) := by rfl

/-- Every subset $S \subseteq \mathrm{Fin}\,n$ has induced `graphSquare G`-edge count at most
`maxSquareEdgesOfCard G S.card`. -/
theorem inducedEdgeCount_graphSquare_le_maxSquareEdgesOfCard {n : ℕ}
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    inducedEdgeCount (graphSquare G) S ≤ maxSquareEdgesOfCard G S.card :=
  Finset.le_sup (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩)

/-- Upper-bound characterization of `maxSquareEdgesOfCard`. -/
@[simp, grind =]
theorem maxSquareEdgesOfCard_le_iff {n : ℕ} {G : SimpleGraph (Fin n)} {s B : ℕ} :
    maxSquareEdgesOfCard G s ≤ B ↔
      ∀ S : Finset (Fin n), S.card = s → inducedEdgeCount (graphSquare G) S ≤ B := by
  rw [maxSquareEdgesOfCard_def, Finset.sup_le_iff]
  constructor
  · intro h S hS
    exact h S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)
  · intro h S hS
    exact h S (Finset.mem_powersetCard.mp hS).2

/-- External common-neighbor count $a_{k, S}(G)$: number of vertices $v \notin S$ having exactly $k$
$G$-neighbors in $S$. -/
noncomputable def extCommonNbrCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (k : ℕ) : ℕ := by
  classical exact ((Finset.univ \ S).filter fun v ↦ degIn G S v = k).card

/-- Definitional characterization of `extCommonNbrCount` via `Set.ncard`. -/
theorem extCommonNbrCount_eq_ncard {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    extCommonNbrCount G S k = {v : V | v ∉ S ∧ degIn G S v = k}.ncard := by
  classical
  unfold extCommonNbrCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

/-- Explicit bijection between vertex-subset pairs $(v, T)$ with $v \notin S$, $T = N_G(v) \cap S$,
and $|T| = k$ (the paper's pair formulation of $a_{k, S}$) and vertices $v \notin S$ with
`degIn G S v = k`. -/
noncomputable def extCommonNbrPairEquiv {V : Type*}
    (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    {p : V × Finset V // p.1 ∉ S ∧ (∀ u : V, u ∈ p.2 ↔ u ∈ S ∧ G.Adj p.1 u) ∧ p.2.card = k} ≃
      {v : V // v ∉ S ∧ degIn G S v = k} where
  toFun p := ⟨p.1.1, p.2.1, by
    classical
    have hcard : p.1.2.card = k := p.2.2.2
    have heq : (S.filter fun u ↦ G.Adj p.1.1 u) = p.1.2 := by
      ext u; simp [p.2.2.1 u]
    unfold degIn
    exact (congrArg Finset.card heq).trans hcard⟩
  invFun v := by
    classical
    refine ⟨(v.1, S.filter fun u ↦ G.Adj v.1 u), v.2.1, fun u ↦ by simp, ?_⟩
    have hv2 := v.2.2
    unfold degIn at hv2
    convert hv2
  left_inv p := by
    classical
    rcases p with ⟨⟨v, T⟩, hv, hT, hcard⟩
    ext1
    refine Prod.ext rfl ?_
    ext u
    simp [hT u]
  right_inv _ := Subtype.ext rfl

/-- Cardinality of the $(v, T)$ pair formulation equals `extCommonNbrCount G S k`. -/
theorem natCard_extCommonNbrPair_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    Nat.card {p : V × Finset V //
      p.1 ∉ S ∧ (∀ u : V, u ∈ p.2 ↔ u ∈ S ∧ G.Adj p.1 u) ∧ p.2.card = k} =
      extCommonNbrCount G S k := by
  rw [Nat.card_congr (extCommonNbrPairEquiv G S k), extCommonNbrCount_eq_ncard]
  exact Nat.card_coe_set_eq {v : V | v ∉ S ∧ degIn G S v = k}

/-- Type-1 external wedge upper-bound sum
$A_1(S) = \sum_{2 \le k \le \lfloor \varepsilon \Delta \rfloor} a_{k, S} k^2$. -/
noncomputable def typeOneSum {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ k ∈ Finset.Icc 2 ⌊epsParam n * (maxDeg G : ℝ)⌋₊, extCommonNbrCount G S k * k ^ 2

/-- Definitional expansion of `typeOneSum`. -/
theorem typeOneSum_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    typeOneSum G S =
      ∑ k ∈ Finset.Icc 2 ⌊epsParam n * (maxDeg G : ℝ)⌋₊, extCommonNbrCount G S k * k ^ 2 := by rfl

/-- Inclusion `2 ≤ k` holds on every summand of `typeOneSum` (and `k = 1` creates zero edges). -/
theorem typeOneSum_le_sum_Icc_one {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    typeOneSum G S ≤
      ∑ k ∈ Finset.Icc 1 ⌊epsParam n * (maxDeg G : ℝ)⌋₊, extCommonNbrCount G S k * k ^ 2 := by
  rw [typeOneSum_def]
  refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk ⊢
  omega

/-- Exact Type-1 unordered-pair upper-bound sum
$\sum_{2 \le k \le \lfloor \varepsilon \Delta \rfloor} a_{k, S} \binom{k}{2}$. -/
noncomputable def typeOnePairSum {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ k ∈ Finset.Icc 2 ⌊epsParam n * (maxDeg G : ℝ)⌋₊, extCommonNbrCount G S k * k.choose 2

/-- Definitional expansion of `typeOnePairSum`. -/
theorem typeOnePairSum_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    typeOnePairSum G S =
      ∑ k ∈ Finset.Icc 2 ⌊epsParam n * (maxDeg G : ℝ)⌋₊,
        extCommonNbrCount G S k * k.choose 2 := by rfl

/-- `typeOnePairSum G S ≤ typeOneSum G S`. -/
theorem typeOnePairSum_le_typeOneSum {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    typeOnePairSum G S ≤ typeOneSum G S := by
  rw [typeOnePairSum_def, typeOneSum_def]
  refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ ?_
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ 2).trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- Number of unordered length-$2$ paths inside $S$: $\sum_{v \in S} \binom{d_S(v)}{2}$. -/
noncomputable def typeTwoPathCount {V : Type*}
    (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ v ∈ S, (degIn G S v).choose 2

/-- Definitional expansion of `typeTwoPathCount`. -/
theorem typeTwoPathCount_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    typeTwoPathCount G S = ∑ v ∈ S, (degIn G S v).choose 2 := by rfl

/-- Paper's Type-2 quadratic weight $A_2(S) = \sum_{v \in S} d_S(v)(d_S(v) + 1) / 2$. -/
noncomputable def typeTwoWeight {V : Type*}
    (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ v ∈ S, degIn G S v * (degIn G S v + 1) / 2

/-- Definitional expansion of `typeTwoWeight`. -/
theorem typeTwoWeight_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    typeTwoWeight G S = ∑ v ∈ S, degIn G S v * (degIn G S v + 1) / 2 := by rfl

/-- Exact algebraic relation
`typeTwoWeight G S = typeTwoPathCount G S + 2 * inducedEdgeCount G S`. -/
theorem typeTwoWeight_eq_typeTwoPathCount_add_two_mul_inducedEdgeCount {V : Type*}
    (G : SimpleGraph V) (S : Finset V) :
    typeTwoWeight G S = typeTwoPathCount G S + 2 * inducedEdgeCount G S := by
  have hterm : ∀ d : ℕ, 2 * (d * (d + 1) / 2) = 2 * d.choose 2 + 2 * d := fun d ↦ by
    have heven1 : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
    rcases d with _ | m
    · simp
    · have heven2 : 2 ∣ (m + 1) * m := by
        simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
      rw [Nat.choose_two_right, Nat.add_sub_cancel_right]
      rw [Nat.mul_div_cancel' heven1, Nat.mul_div_cancel' heven2]
      ring
  have h2 : 2 * typeTwoWeight G S = 2 * (typeTwoPathCount G S + 2 * inducedEdgeCount G S) := by
    calc 2 * typeTwoWeight G S
        = ∑ v ∈ S, 2 * (degIn G S v * (degIn G S v + 1) / 2) := by
            rw [typeTwoWeight_def, Finset.mul_sum]
      _ = ∑ v ∈ S, (2 * (degIn G S v).choose 2 + 2 * degIn G S v) :=
            Finset.sum_congr rfl fun v _ ↦ hterm (degIn G S v)
      _ = 2 * typeTwoPathCount G S + 2 * (2 * inducedEdgeCount G S) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              two_mul_inducedEdgeCount_eq_sum_degIn, typeTwoPathCount_def]
      _ = 2 * (typeTwoPathCount G S + 2 * inducedEdgeCount G S) := by ring
  omega

/-- Pointwise dominance `typeTwoPathCount G S ≤ typeTwoWeight G S`. -/
theorem typeTwoPathCount_le_typeTwoWeight {V : Type*}
    (G : SimpleGraph V) (S : Finset V) :
    typeTwoPathCount G S ≤ typeTwoWeight G S := by
  rw [typeTwoWeight_eq_typeTwoPathCount_add_two_mul_inducedEdgeCount]
  exact Nat.le_add_right _ _

/-- Quadratic Type-2 bound from the paper (Equation (9)): if every $v \in S$ satisfies
$d_S(v) \le B$, then $A_2(S) \le B (e_G(S) + |S| / 2)$. -/
theorem typeTwoWeight_le_of_forall_degIn_le {V : Type*}
    (G : SimpleGraph V) (S : Finset V) {B : ℝ}
    (hB : ∀ v ∈ S, (degIn G S v : ℝ) ≤ B) :
    (typeTwoWeight G S : ℝ) ≤ B * ((inducedEdgeCount G S : ℝ) + (S.card : ℝ) / 2) := by
  rw [typeTwoWeight_def, Nat.cast_sum]
  have hstep : ∀ v ∈ S, ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ) ≤
      B * (((degIn G S v : ℝ) + 1) / 2) := by
    intro v hv
    have hd : 2 ∣ degIn G S v * (degIn G S v + 1) :=
      (Nat.even_mul_succ_self (degIn G S v)).two_dvd
    rw [Nat.cast_div hd (by norm_num)]
    push_cast
    have hnonneg : (0 : ℝ) ≤ ((degIn G S v : ℝ) + 1) / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right (hB v hv) hnonneg
    linarith
  calc ∑ v ∈ S, ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ)
      ≤ ∑ v ∈ S, B * (((degIn G S v : ℝ) + 1) / 2) := Finset.sum_le_sum hstep
    _ = B * ((∑ v ∈ S, (degIn G S v : ℝ)) / 2 + (S.card : ℝ) / 2) := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [add_div]
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
        ring
    _ = B * ((inducedEdgeCount G S : ℝ) + (S.card : ℝ) / 2) := by
        have hhand : (∑ v ∈ S, (degIn G S v : ℝ)) = 2 * (inducedEdgeCount G S : ℝ) := by
          exact_mod_cast (two_mul_inducedEdgeCount_eq_sum_degIn G S).symm
        rw [hhand]
        ring

private lemma card_offDiag_le_choose_two {V : Type*} (A : Finset V) :
    A.offDiag.card = 2 * A.card.choose 2 := by
  rw [Finset.offDiag_card, Nat.choose_two_right]
  rcases A.card with _ | m
  · simp
  · have hd : 2 ∣ (m + 1) * m := by
      simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    rw [Nat.add_sub_cancel_right, Nat.mul_div_cancel' hd]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

private lemma card_unorderedPairs_le_choose_two {V : Type*} [DecidableEq V] (A : Finset V) :
    (A.offDiag.image fun p ↦ s(p.1, p.2)).card ≤ A.card.choose 2 := by
  classical
  have h2 : 2 * (A.offDiag.image fun p ↦ s(p.1, p.2)).card ≤ A.offDiag.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ s(p.1, p.2))
      (t := A.offDiag.image fun p ↦ s(p.1, p.2))
      (fun _ hp ↦ Finset.mem_image_of_mem _ hp)]
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_offDiag] at hab
    have hba : (b, a) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨hab.2.1, hab.1, hab.2.2.symm⟩
    have hsub : {(a, b), (b, a)} ⊆ A.offDiag.filter (fun p ↦ s(p.1, p.2) = s(a, b)) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr hab, rfl⟩
      · obtain rfl := Finset.mem_singleton.mp hx'
        exact Finset.mem_filter.mpr ⟨hba, Sym2.eq_swap⟩
    have hne : (a, b) ≠ (b, a) := fun h ↦ hab.2.2 (Prod.ext_iff.mp h).1
    exact (by simp [Finset.card_pair hne] : 2 ≤ ({(a, b), (b, a)} : Finset (V × V)).card).trans
      (Finset.card_le_card hsub)
  rw [card_offDiag_le_choose_two] at h2
  omega

/-- **Tight Figure 3 Square-Edge Decomposition**: for any subset $S \subseteq \mathrm{Fin}\,n$
disjoint from $W_\varepsilon(G)$, every induced edge of `graphSquare G` on $S$ is either an
induced edge of $G$ on $S$, a Type-1 pair counted in `typeOnePairSum G S`, or a Type-2 path
counted in `typeTwoPathCount G S`. -/
theorem inducedEdgeCount_graphSquare_le_add_typeOnePair_typeTwoPathCount {n : ℕ}
    (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hdisj : Disjoint S (wEpsSet G)) :
    inducedEdgeCount (graphSquare G) S ≤
      inducedEdgeCount G S + typeOnePairSum G S + typeTwoPathCount G S := by
  classical
  let mapSub : Sym2 (S : Set (Fin n)) → Sym2 (Fin n) := Sym2.map Subtype.val
  have hmap_inj : Function.Injective mapSub := Sym2.map.injective Subtype.val_injective
  let E2 : Finset (Sym2 (Fin n)) :=
    ((graphSquare G).induce (S : Set (Fin n))).edgeFinset.image mapSub
  let E1 : Finset (Sym2 (Fin n)) :=
    (G.induce (S : Set (Fin n))).edgeFinset.image mapSub
  let pairsOf : Fin n → Finset (Sym2 (Fin n)) := fun v ↦
    ((S.filter fun u ↦ G.Adj v u).offDiag).image fun p ↦ s(p.1, p.2)
  let extVerts : Finset (Fin n) :=
    (Finset.univ \ S).filter fun v ↦ 2 ≤ degIn G S v
  have hE2_card : inducedEdgeCount (graphSquare G) S = E2.card := by
    rw [inducedEdgeCount_eq_card_edgeFinset]
    exact (Finset.card_image_of_injective _ hmap_inj).symm
  have hE1_card : inducedEdgeCount G S = E1.card := by
    rw [inducedEdgeCount_eq_card_edgeFinset]
    exact (Finset.card_image_of_injective _ hmap_inj).symm
  have hcov : E2 ⊆ E1 ∪ extVerts.biUnion pairsOf ∪ S.biUnion pairsOf := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet] at he₀
    change (graphSquare G).Adj a.1 b.1 at he₀
    obtain ⟨hne, hadj | ⟨v, hva, hvb⟩⟩ := graphSquare_adj.mp he₀
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_image.mpr ⟨s(a, b), (mem_edgeFinset).mpr hadj, rfl⟩
    · by_cases hvS : v ∈ S
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvS, ?_⟩)
        exact Finset.mem_image.mpr ⟨(a.1, b.1),
          Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨a.2, hva.symm⟩,
            Finset.mem_filter.mpr ⟨b.2, hvb⟩, hne⟩, rfl⟩
      · refine Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, ?_, ?_⟩))
        · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩, ?_⟩
          have ha_mem : a.1 ∈ S.filter (fun u ↦ G.Adj v u) :=
            Finset.mem_filter.mpr ⟨a.2, hva.symm⟩
          have hb_mem : b.1 ∈ S.filter (fun u ↦ G.Adj v u) :=
            Finset.mem_filter.mpr ⟨b.2, hvb⟩
          have hpair : {a.1, b.1} ⊆ S.filter (fun u ↦ G.Adj v u) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ha_mem
            · obtain rfl := Finset.mem_singleton.mp hx'
              exact hb_mem
          have hcard2 : 2 ≤ degIn G S v := by
            unfold degIn
            simpa [Finset.card_pair hne] using Finset.card_le_card hpair
          exact hcard2
        · exact Finset.mem_image.mpr ⟨(a.1, b.1),
            Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨a.2, hva.symm⟩,
              Finset.mem_filter.mpr ⟨b.2, hvb⟩, hne⟩, rfl⟩
  have hpairs_le : ∀ v : Fin n, (pairsOf v).card ≤ (degIn G S v).choose 2 := fun v ↦ by
    dsimp only [pairsOf]
    unfold degIn
    convert card_unorderedPairs_le_choose_two (S.filter fun u ↦ G.Adj v u)
  have hext_bound : (extVerts.biUnion pairsOf).card ≤ typeOnePairSum G S := by
    have hdeg_ub : ∀ v ∈ extVerts, degIn G S v ≤ ⌊epsParam n * (maxDeg G : ℝ)⌋₊ := by
      intro v hv
      obtain ⟨hvS, hpos⟩ := Finset.mem_filter.mp hv
      have hne_filt : (S.filter fun u ↦ G.Adj v u).Nonempty :=
        Finset.card_pos.mp (by simpa [degIn] using (by omega : 0 < degIn G S v))
      obtain ⟨u, hu⟩ := hne_filt
      obtain ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
      have hv_not : v ∉ vEpsSet G :=
        notMem_vEpsSet_of_disjoint_wEpsSet_of_adj hdisj huS hadj
      have hlt : (deg G v : ℝ) < epsParam n * (maxDeg G : ℝ) :=
        deg_lt_of_notMem_highDegSet hv_not
      have hle_deg : (degIn G S v : ℝ) ≤ (deg G v : ℝ) :=
        Nat.cast_le.mpr (degIn_le_deg G S v)
      exact Nat.le_floor (hle_deg.trans hlt.le)
    calc (extVerts.biUnion pairsOf).card
        ≤ ∑ v ∈ extVerts, (pairsOf v).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ extVerts, (degIn G S v).choose 2 := Finset.sum_le_sum fun v _ ↦ hpairs_le v
      _ = ∑ k ∈ Finset.Icc 2 ⌊epsParam n * (maxDeg G : ℝ)⌋₊,
            ∑ v ∈ extVerts.filter (fun v ↦ degIn G S v = k), (degIn G S v).choose 2 := by
          symm
          exact Finset.sum_fiberwise_of_maps_to
            (fun v hv ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hv).2, hdeg_ub v hv⟩)
            (fun v ↦ (degIn G S v).choose 2)
      _ = typeOnePairSum G S := by
          rw [typeOnePairSum_def]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          have hfilt_eq : extVerts.filter (fun v ↦ degIn G S v = k) =
              (Finset.univ \ S).filter (fun v ↦ degIn G S v = k) := by
            ext v
            simp only [extVerts, Finset.mem_filter]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3 ▸ hk2⟩, h3⟩⟩
          rw [Finset.sum_congr hfilt_eq (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]),
            Finset.sum_const, smul_eq_mul]
          congr 1
          unfold extCommonNbrCount
          congr!
  have hint_bound : (S.biUnion pairsOf).card ≤ typeTwoPathCount G S :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ ↦ hpairs_le v)
  rw [hE2_card, hE1_card]
  calc E2.card
      ≤ (E1 ∪ extVerts.biUnion pairsOf ∪ S.biUnion pairsOf).card := Finset.card_le_card hcov
    _ ≤ (E1 ∪ extVerts.biUnion pairsOf).card + (S.biUnion pairsOf).card := Finset.card_union_le _ _
    _ ≤ E1.card + (extVerts.biUnion pairsOf).card + (S.biUnion pairsOf).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ E1.card + typeOnePairSum G S + typeTwoPathCount G S :=
        Nat.add_le_add (Nat.add_le_add_left hext_bound _) hint_bound

/-- **Figure 3 Square-Edge Decomposition**: for any vertex subset $S \subseteq \mathrm{Fin}\,n$
disjoint from $W_\varepsilon(G)$ (with $\varepsilon(n) \ge 0$), every induced edge of
`graphSquare G` on $S$ is either an induced edge of $G$ on $S$, a Type-1 wedge through a vertex
$v \notin S$ (which necessarily lies outside $V_\varepsilon(G)$ and thus has at most
$\lfloor \varepsilon \Delta \rfloor$ neighbors in $S$), or a Type-2 path inside $S$; hence
$e_{G^2}(S) \le e_G(S) + A_1(S) + \sum_{v \in S} \binom{d_S(v)}{2}$. -/
theorem inducedEdgeCount_graphSquare_le_add_typeOne_typeTwoPathCount {n : ℕ}
    (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hdisj : Disjoint S (wEpsSet G)) :
    inducedEdgeCount (graphSquare G) S ≤
      inducedEdgeCount G S + typeOneSum G S + typeTwoPathCount G S :=
  (inducedEdgeCount_graphSquare_le_add_typeOnePair_typeTwoPathCount G hdisj).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (typeOnePairSum_le_typeOneSum G S) _) _)

/-- Figure 3 Square-Edge Decomposition in terms of the paper's `typeTwoWeight` $A_2(S)$:
for $S \cap W_\varepsilon(G) = \emptyset$, $e_{G^2}(S) \le e_G(S) + A_1(S) + A_2(S)$. -/
theorem inducedEdgeCount_graphSquare_le_add_typeOne_typeTwo {n : ℕ}
    (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hdisj : Disjoint S (wEpsSet G)) :
    inducedEdgeCount (graphSquare G) S ≤
      inducedEdgeCount G S + typeOneSum G S + typeTwoWeight G S :=
  (inducedEdgeCount_graphSquare_le_add_typeOne_typeTwoPathCount G hdisj).trans
    (Nat.add_le_add_left (typeTwoPathCount_le_typeTwoWeight G S) _)

/-- Total edges in `graphSquare G` never exceed $\sum_v d_G(v)(d_G(v) + 1) / 2$, the observable
$W = f(X)$ analyzed via Warnke's inequality in Section 3.3. -/
theorem totalEdgeCount_graphSquare_le_sum_deg_weight {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    totalEdgeCount (graphSquare G) ≤ ∑ v : V, deg G v * (deg G v + 1) / 2 := by
  classical
  have hcov : (graphSquare G).edgeFinset ⊆
      G.edgeFinset ∪ Finset.univ.biUnion (fun v : V ↦
        ((Finset.univ.filter fun u ↦ G.Adj v u).offDiag).image fun p ↦ s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet, graphSquare_adj] at he
    obtain ⟨hne, hadj | ⟨v, hva, hvb⟩⟩ := he
    · exact Finset.mem_union_left _ (mem_edgeFinset.mpr hadj)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ?_⟩)
      exact Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, hva.symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hvb⟩, hne⟩, rfl⟩
  calc totalEdgeCount (graphSquare G)
      = (graphSquare G).edgeFinset.card := totalEdgeCount_eq_card_edgeFinset (graphSquare G)
    _ ≤ G.edgeFinset.card + ∑ v : V, (degIn G Finset.univ v).choose 2 := by
        refine (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans ?_)
        refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ ↦ ?_)) _
        simpa [degIn] using card_unorderedPairs_le_choose_two (Finset.univ.filter fun u ↦ G.Adj v u)
    _ = inducedEdgeCount G Finset.univ + typeTwoPathCount G Finset.univ := by
        rw [inducedEdgeCount_univ, totalEdgeCount_eq_card_edgeFinset, typeTwoPathCount_def]
    _ ≤ 2 * inducedEdgeCount G Finset.univ + typeTwoPathCount G Finset.univ := by omega
    _ = typeTwoWeight G Finset.univ := by
        rw [typeTwoWeight_eq_typeTwoPathCount_add_two_mul_inducedEdgeCount, add_comm]
    _ = ∑ v : V, deg G v * (deg G v + 1) / 2 := by
        simp [typeTwoWeight_def]

/-! ### 5. Deterministic Chromatic & List-Coloring Engine -/

/-- Clique lower bound for the square of any nonempty finite graph:
$\Delta(G) + 1 \le \chi(G^2)$ (via `.toNat`). -/
theorem maxDeg_add_one_le_chromaticNumber_graphSquare {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    maxDeg G + 1 ≤ (graphSquare G).chromaticNumber.toNat := by
  classical
  obtain ⟨v, hv⟩ := exists_deg_eq_maxDeg G
  let C : Finset V := insert v (G.neighborFinset v)
  have hcard : C.card = maxDeg G + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree v, ← deg_eq_degree, hv]
  have hclq : (graphSquare G).IsNClique (maxDeg G + 1) C := by
    refine ⟨?_, hcard⟩
    simpa [C, G.coe_neighborFinset v] using isClique_insert_neighborSet_graphSquare G v
  have hchr_le : ((maxDeg G + 1 : ℕ) : ℕ∞) ≤ (graphSquare G).chromaticNumber :=
    le_chromaticNumber_of_pairwise_adj (by simp [hcard]) Subtype.val fun x y hxy ↦
      hclq.1 x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
  have htop : (graphSquare G).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, (graphSquare G).colorable_of_fintype⟩
  rw [← ENat.natCast_toNat htop, Nat.cast_le] at hchr_le
  exact hchr_le

/-- Standard comparison $\chi(G^2) \le \chi_\ell(G^2)$ on any finite vertex type. -/
theorem chromaticNumber_graphSquare_le_listChromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    (graphSquare G).chromaticNumber.toNat ≤ (graphSquare G).listChromaticNumber :=
  (graphSquare G).toNat_chromaticNumber_le_listChromaticNumber

/-- Combined deterministic lower bound $\Delta(G) + 1 \le \chi_\ell(G^2)$ on any nonempty finite
graph. -/
theorem maxDeg_add_one_le_listChromaticNumber_graphSquare {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    maxDeg G + 1 ≤ (graphSquare G).listChromaticNumber :=
  (maxDeg_add_one_le_chromaticNumber_graphSquare G).trans
    (chromaticNumber_graphSquare_le_listChromaticNumber G)

/-- **Hereditary Edge-Density List-Coloring Theorem**: for any finite simple graph $H$ and
$r \in \mathbb{R}$, if every vertex subset $S$ induces at most $r |S|$ edges in $H$, then $H$ is
$(\lfloor 2r \rfloor + 1)$-choosable (since $2 e_H(S) \le 2 r |S|$ forces a vertex of degree at
most $\lfloor 2r \rfloor$ in every nonempty induced subgraph). -/
theorem isChoosable_of_hereditary_edge_bound {V : Type*} [Finite V]
    {H : SimpleGraph V} {r : ℝ}
    (hedge : ∀ S : Finset V, (inducedEdgeCount H S : ℝ) ≤ r * (S.card : ℝ)) :
    H.IsChoosable (⌊2 * r⌋₊ + 1) := by
  classical
  cases nonempty_fintype V
  suffices hind : ∀ m : ℕ, ∀ U : Finset V, U.card = m →
      (H.induce (U : Set V)).IsChoosable (⌊2 * r⌋₊ + 1) by
    have huniv := hind (Fintype.card V) Finset.univ Finset.card_univ
    let e : H.induce ((Finset.univ : Finset V) : Set V) ≃g H :=
      ⟨{ toFun := Subtype.val
         invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl }, Iff.rfl⟩
    exact e.isChoosable_iff.mp huniv
  intro m
  induction m with
  | zero =>
    intro U hU L _
    have hemp : IsEmpty (U : Set V) := ⟨fun x ↦ by
      have := Finset.card_eq_zero.mp hU
      subst this; exact Finset.notMem_empty x.1 x.2⟩
    exact ⟨isEmptyElim, fun x ↦ isEmptyElim x, fun {x _} _ ↦ isEmptyElim x⟩
  | succ t ih =>
    intro U hU
    have hUne : U.Nonempty := Finset.card_pos.mp (hU ▸ Nat.succ_pos t)
    have hex_deg : ∃ v ∈ U, degIn H U v ≤ ⌊2 * r⌋₊ := by
      by_contra! hgt
      have hsum_nat : U.card * (⌊2 * r⌋₊ + 1) ≤ ∑ v ∈ U, degIn H U v := by
        simpa [Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_sum fun v hv ↦ Nat.succ_le_of_lt (hgt v hv)
      rw [← two_mul_inducedEdgeCount_eq_sum_degIn] at hsum_nat
      have hsum_real : (U.card : ℝ) * ((⌊2 * r⌋₊ : ℝ) + 1) ≤ 2 * (inducedEdgeCount H U : ℝ) := by
        exact_mod_cast hsum_nat
      have hlt_floor : 2 * r < (⌊2 * r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * r)
      have hpos_card : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
      have hstrict : 2 * r * (U.card : ℝ) < (U.card : ℝ) * ((⌊2 * r⌋₊ : ℝ) + 1) := by
        nlinarith
      have hub : 2 * (inducedEdgeCount H U : ℝ) ≤ 2 * r * (U.card : ℝ) := by
        have := hedge U; linarith
      linarith
    obtain ⟨v₀, hv₀U, hv₀_deg⟩ := hex_deg
    let x₀ : (U : Set V) := ⟨v₀, hv₀U⟩
    have hx₀_deg : (H.induce (U : Set V)).degree x₀ ≤ ⌊2 * r⌋₊ := by
      have heq : (H.induce (U : Set V)).degree x₀ = degIn H U v₀ := by
        rw [← (H.induce (U : Set V)).card_neighborFinset_eq_degree x₀]
        unfold degIn
        refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · exact Finset.mem_filter.mpr
            ⟨y.2, (SimpleGraph.mem_neighborFinset (H.induce (U : Set V)) x₀ y).mp hy⟩
        · intro w hw
          obtain ⟨hwU, hadj⟩ := Finset.mem_filter.mp hw
          exact ⟨⟨w, hwU⟩,
            (SimpleGraph.mem_neighborFinset (H.induce (U : Set V)) x₀ ⟨w, hwU⟩).mpr hadj, rfl⟩
      exact heq.trans_le hv₀_deg
    have hcard_erase : (U.erase v₀).card = t := by
      rw [Finset.card_erase_of_mem hv₀U, hU]; rfl
    have hiso_compl : (H.induce ((U.erase v₀ : Finset V) : Set V)) ≃g
        (H.induce (U : Set V)).induce ({x₀}ᶜ : Set (U : Set V)) :=
      { toFun := fun y ↦ ⟨⟨y.1, Finset.erase_subset v₀ U y.2⟩,
          fun h ↦ (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
        invFun := fun z ↦ ⟨z.1.1, Finset.mem_erase.mpr
          ⟨fun h ↦ z.2 (Subtype.ext h), z.1.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact isChoosable_succ_of_degree_le hx₀_deg
      (hiso_compl.isChoosable_iff.mp (ih (U.erase v₀) hcard_erase))

/-- Sharpness witness for `isChoosable_of_hereditary_edge_bound` (Part 1): on $K_3$
(`completeGraph (Fin 3)`), every subset $S \subseteq \mathrm{Fin}\,3$ satisfies
$e_{K_3}(S) \le 1 \cdot |S|$. -/
theorem hereditary_edge_bound_completeGraph_fin3 (S : Finset (Fin 3)) :
    (inducedEdgeCount (completeGraph (Fin 3)) S : ℝ) ≤ 1 * (S.card : ℝ) := by
  classical
  have hle_choose : inducedEdgeCount (completeGraph (Fin 3)) S ≤ S.card.choose 2 := by
    rw [inducedEdgeCount_eq_card_edgeFinset]
    have hcard_sub : Fintype.card (S : Set (Fin 3)) = S.card := Fintype.card_coe S
    have htop :=
      ((completeGraph (Fin 3)).induce (S : Set (Fin 3))).card_edgeFinset_le_card_choose_two
    rwa [hcard_sub] at htop
  have hcard3 : S.card ≤ 3 := S.card_le_univ.trans (by simp)
  have hnat : S.card.choose 2 ≤ S.card := by
    interval_cases S.card <;> decide
  have hfinal : inducedEdgeCount (completeGraph (Fin 3)) S ≤ S.card := hle_choose.trans hnat
  simpa using (Nat.cast_le (α := ℝ)).mpr hfinal

/-- Sharpness witness for `isChoosable_of_hereditary_edge_bound` (Part 2): $K_3$ is **not**
$2$-choosable (refuting the un-doubled $(r + 1)$-choosability bound at $r = 1$). -/
theorem not_isChoosable_two_completeGraph_fin3 :
    ¬ (completeGraph (Fin 3)).IsChoosable 2 := by
  intro hch
  have hcol : (completeGraph (Fin 3)).Colorable 2 := hch.colorable
  obtain ⟨c⟩ := hcol
  have hinj : Function.Injective c := fun u v heq ↦ by
    by_contra hne
    exact c.valid hne heq
  have hle := Fintype.card_le_of_injective c hinj
  simp at hle

/-- Greedy list-coloring extension across a finite subset: if an induced coloring already properly
list-colors $U \subseteq V$, and every vertex in $W \setminus U$ (for $U \subseteq W$) has at most
$d < q$ $H$-neighbors in $W$, then any list assignment of size $\ge q$ extends from $U$ to $W$. -/
private lemma extend_listColoring_finset {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {q : ℕ} {L : V → Finset ℕ} (hL : ∀ v : V, q ≤ (L v).card) :
    ∀ (m : ℕ) {U W : Finset V}, U ⊆ W → (W \ U).card = m →
      (∀ v ∈ W \ U, degIn H W v < q) →
      ∀ c₀ : V → ℕ, (∀ v ∈ U, c₀ v ∈ L v) →
        (∀ u ∈ U, ∀ v ∈ U, H.Adj u v → c₀ u ≠ c₀ v) →
        ∃ c : V → ℕ, (∀ v ∈ U, c v = c₀ v) ∧ (∀ v ∈ W, c v ∈ L v) ∧
          (∀ u ∈ W, ∀ v ∈ W, H.Adj u v → c u ≠ c v)
  | 0, U, W, hUW, hcard, _, c₀, hc₀L, hc₀adj => by
    have hWU : W = U := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hcard)) hUW
    subst hWU
    exact ⟨c₀, fun _ _ ↦ rfl, hc₀L, hc₀adj⟩
  | m + 1, U, W, hUW, hcard, hdeg, c₀, hc₀L, hc₀adj => by
    classical
    have hne : (W \ U).Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
    obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨hw₀W, hw₀notU⟩ := Finset.mem_sdiff.mp hw₀
    let U' : Finset V := insert w₀ U
    have hU'W : U' ⊆ W := Finset.insert_subset hw₀W hUW
    have hsdiff_eq : W \ U' = (W \ U).erase w₀ := by
      ext x; simp only [U', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    have hcard' : (W \ U').card = m := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hw₀, hcard]; rfl
    let used : Finset ℕ := (U.filter fun u ↦ H.Adj w₀ u).image c₀
    have hsub_nbr : U.filter (fun u ↦ H.Adj w₀ u) ⊆ W.filter (fun u ↦ H.Adj w₀ u) :=
      Finset.filter_subset_filter _ hUW
    have hused_lt : used.card < q := by
      refine (Finset.card_image_le.trans (Finset.card_le_card hsub_nbr)).trans_lt ?_
      simpa [degIn] using hdeg w₀ hw₀
    have havail : (L w₀ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have := hL w₀; omega
    obtain ⟨col₀, hcol₀⟩ := havail
    rw [Finset.mem_sdiff] at hcol₀
    let c₁ : V → ℕ := Function.update c₀ w₀ col₀
    have hc₁U : ∀ v ∈ U, c₁ v = c₀ v := fun v hv ↦
      Function.update_of_ne (by rintro rfl; exact hw₀notU hv) col₀ c₀
    have hc₁L : ∀ v ∈ U', c₁ v ∈ L v := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvU
      · simpa [c₁] using hcol₀.1
      · rw [hc₁U v hvU]; exact hc₀L v hvU
    have hc₁adj : ∀ u ∈ U', ∀ v ∈ U', H.Adj u v → c₁ u ≠ c₁ v := by
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | huU <;>
        rcases Finset.mem_insert.mp hv with rfl | hvU
      · exact (H.ne_of_adj hadj rfl).elim
      · rw [hc₁U v hvU]
        dsimp only [c₁]
        rw [Function.update_self]
        exact fun heq ↦ hcol₀.2 (Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨hvU, hadj⟩, heq.symm⟩)
      · rw [hc₁U u huU]
        dsimp only [c₁]
        rw [Function.update_self]
        exact fun heq ↦ hcol₀.2 (Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨huU, hadj.symm⟩, heq⟩)
      · rw [hc₁U u huU, hc₁U v hvU]
        exact hc₀adj u huU v hvU hadj
    obtain ⟨c, hc_ext, hcW, hcadj⟩ :=
      extend_listColoring_finset hL m hU'W hcard'
        (fun v hv ↦ hdeg v (Finset.erase_subset _ _ (hsdiff_eq ▸ hv))) c₁ hc₁L hc₁adj
    exact ⟨c, fun v hv ↦ (hc_ext v (Finset.mem_insert_of_mem hv)).trans (hc₁U v hv), hcW, hcadj⟩

/-- **Three-Step Greedy List-Coloring Theorem** (Figure 1 & Section 3): given a simple graph $H$
and nested finite subsets $A \subseteq B$ together with parameters $d_1, c_3, q \in \mathbb{N}$
such that:
1. every vertex $v \in A$ has strictly fewer than $q$ $H$-neighbors in $A$,
2. every vertex $v \notin A$ has at most $d_1$ $H$-neighbors in $B$ (with $d_1 < q$), and
3. the induced subgraph $H[B^c]$ is $c_3$-choosable with $d_1 + c_3 \le q$,
the whole graph $H$ is $q$-choosable. -/
theorem isChoosable_of_three_step_partition {V : Type*}
    {H : SimpleGraph V} {A B : Finset V} (hAB : A ⊆ B)
    {q d₁ c₃ : ℕ} (hd₁q : d₁ < q) (hsum : d₁ + c₃ ≤ q)
    (hstep1 : ∀ v ∈ A, degIn H A v < q)
    (hstep2 : ∀ v : V, v ∉ A → degIn H B v ≤ d₁)
    (hstep3 : (H.induce ((B : Set V)ᶜ)).IsChoosable c₃) :
    H.IsChoosable q := by
  classical
  intro L hL
  -- Step 1: greedily list-color `A` starting from `∅`
  obtain ⟨cA, -, hcA_L, hcA_adj⟩ :=
    extend_listColoring_finset (H := H) hL A.card (Finset.empty_subset A)
      (by simp) (fun v hv ↦ hstep1 v (by simpa using hv))
      (fun _ ↦ 0) (fun _ hv ↦ (Finset.notMem_empty _ hv).elim)
      (fun _ hu _ _ _ ↦ (Finset.notMem_empty _ hu).elim)
  -- Step 2: greedily extend the coloring from `A` to `B`
  obtain ⟨cB, -, hcB_L, hcB_adj⟩ :=
    extend_listColoring_finset (H := H) hL (B \ A).card hAB rfl
      (fun v hv ↦ (hstep2 v (Finset.mem_sdiff.mp hv).2).trans_lt hd₁q)
      cA hcA_L hcA_adj
  -- Step 3: shrink each list on `Bᶜ` by deleting colors used on its `H`-neighbors in `B`
  let Bc : Set V := (B : Set V)ᶜ
  let Lrem : Bc → Finset ℕ := fun x ↦
    L x.1 \ (B.filter fun b ↦ H.Adj x.1 b).image cB
  have hLrem_card : ∀ x : Bc, c₃ ≤ (Lrem x).card := by
    intro x
    have hxnotA : x.1 ∉ A := fun hxA ↦ x.2 (hAB hxA)
    have hforb : ((B.filter fun b ↦ H.Adj x.1 b).image cB).card ≤ d₁ :=
      Finset.card_image_le.trans (by simpa [degIn] using hstep2 x.1 hxnotA)
    have hcard_sdiff := Finset.le_card_sdiff ((B.filter fun b ↦ H.Adj x.1 b).image cB) (L x.1)
    have hLx := hL x.1
    dsimp only [Lrem]
    omega
  obtain ⟨cC, hcC_L, hcC_adj⟩ := hstep3 Lrem hLrem_card
  refine ⟨fun v ↦ if hv : v ∈ B then cB v else cC ⟨v, hv⟩,
    fun v ↦ ?_, fun {u v} hadj ↦ ?_⟩
  · by_cases hv : v ∈ B
    · simp only [hv, ↓reduceDIte]; exact hcB_L v hv
    · simp only [hv, ↓reduceDIte]
      exact (Finset.mem_sdiff.mp (hcC_L ⟨v, hv⟩)).1
  · by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
    · simp only [hu, hv, ↓reduceDIte]
      exact hcB_adj u hu v hv hadj
    · simp only [hu, hv, ↓reduceDIte]
      have hmem := (Finset.mem_sdiff.mp (hcC_L ⟨v, hv⟩)).2
      exact fun heq ↦ hmem (Finset.mem_image.mpr
        ⟨u, Finset.mem_filter.mpr ⟨hu, hadj.symm⟩, heq⟩)
    · simp only [hu, hv, ↓reduceDIte]
      have hmem := (Finset.mem_sdiff.mp (hcC_L ⟨u, hu⟩)).2
      exact fun heq ↦ hmem (Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨hv, hadj⟩, heq.symm⟩)
    · simp only [hu, hv, ↓reduceDIte]
      exact hcC_adj hadj

/-- Specialization of `isChoosable_of_three_step_partition` + `isChoosable_of_hereditary_edge_bound`
to `graphSquare G` with the paper's partition $V_\varepsilon(G) \subseteq W_\varepsilon(G)$: if
1. every $v \in V_\varepsilon(G)$ has at most $d_1$ $G^2$-neighbors in $V_\varepsilon(G)$,
2. every $v \notin V_\varepsilon(G)$ has at most $d_1$ $G^2$-neighbors in $W_\varepsilon(G)$,
3. every subset $S$ disjoint from $W_\varepsilon(G)$ spans at most $r |S|$ edges in $G^2$,
and $d_1 + (\lfloor 2r \rfloor + 1) \le q$, then `graphSquare G` is $q$-choosable (and hence
$\chi_\ell(G^2) \le q$). -/
theorem isChoosable_graphSquare_of_three_step {n : ℕ} {G : SimpleGraph (Fin n)}
    {q d₁ : ℕ} {r : ℝ}
    (hsum : d₁ + (⌊2 * r⌋₊ + 1) ≤ q)
    (hcor1 : ∀ v ∈ vEpsSet G, squareNbrCountIn G (vEpsSet G) v ≤ d₁)
    (hcor2 : ∀ v : Fin n, v ∉ vEpsSet G → squareNbrCountIn G (wEpsSet G) v ≤ d₁)
    (hdens : ∀ S : Finset (Fin n), Disjoint S (wEpsSet G) →
      (inducedEdgeCount (graphSquare G) S : ℝ) ≤ r * (S.card : ℝ)) :
    (graphSquare G).IsChoosable q := by
  have hd₁q : d₁ < q := by omega
  refine isChoosable_of_three_step_partition (vEpsSet_subset_wEpsSet G) hd₁q hsum
    (fun v hv ↦ (hcor1 v hv).trans_lt hd₁q) hcor2 ?_
  refine isChoosable_of_hereditary_edge_bound fun T ↦ ?_
  classical
  let S : Finset (Fin n) := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_card : S.card = T.card := Finset.card_map _
  have hS_disj : Disjoint S (wEpsSet G) := by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  let subCompl : Set (Fin n) := (wEpsSet G : Set (Fin n))ᶜ
  let hiso : ((graphSquare G).induce subCompl).induce (T : Set subCompl) ≃g
      (graphSquare G).induce (S : Set (Fin n)) :=
    { toFun := fun z ↦ ⟨z.1.1, Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
      invFun := fun w ↦
        have hw_not : w.1 ∉ (wEpsSet G : Set (Fin n)) :=
          Finset.disjoint_left.mp hS_disj w.2
        have hw_mem : (⟨w.1, hw_not⟩ : subCompl) ∈ T := by
          obtain ⟨y, hyT, hyw⟩ := Finset.mem_map.mp w.2
          have : (⟨w.1, hw_not⟩ : subCompl) = y := Subtype.ext hyw.symm
          exact this ▸ hyT
        ⟨⟨w.1, hw_not⟩, hw_mem⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hedge_eq :
      inducedEdgeCount ((graphSquare G).induce subCompl) T =
        inducedEdgeCount (graphSquare G) S := by
    rw [inducedEdgeCount_eq_ncard_edgeSet, inducedEdgeCount_eq_ncard_edgeSet,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr hiso.mapEdgeSet
  rw [hedge_eq, ← hS_card]
  exact hdens S hS_disj

end Papers.arxiv_2312_03563
