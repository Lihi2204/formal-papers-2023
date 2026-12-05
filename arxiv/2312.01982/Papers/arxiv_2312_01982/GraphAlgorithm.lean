module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Washington Mio, Tom Needham,
   Osman Berat Okutan, Florian Russold, "Stability and Approximations for Decorated Reeb
   Spaces", arXiv:2312.01982, https://arxiv.org/abs/2312.01982. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_01982/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Tactic

/-!
# Discrete Graph Reeb Radius, Graph Reeb Space, and Reeb Radius Algorithm

This module formalizes the discrete combinatorial Reeb radius, Reeb space, and symmetrized Reeb
metric on connected graphs together with the modified-Dijkstra Reeb radius algorithm and its exact
correctness and worst-case complexity analysis in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2312_01982.walkReebCost`: maximum distance $\max_{u \in p} d_M(g(v), g(u))$
  attained along a graph walk $p$ from $v$ to $w$.
* `Papers.arxiv_2312_01982.graphReebRadius`: discrete Reeb radius $\rho_g(v, w)$ on a simple
  graph $G$, together with path attainment (`exists_walk_walkReebCost_eq_graphReebRadius`), the
  directed triangle inequality (`graphReebRadius_triangle`), fiber symmetry
  (`graphReebRadius_symm_of_eq`), and uniform perturbation stability
  (`abs_graphReebRadius_sub_le`).
* `Papers.arxiv_2312_01982.GraphReebSpace`: discrete Reeb quotient space $V / {\sim}$ under
  $\rho_g(v, w) = 0$, equipped with `graphReebQuotientMap`, `graphReebInducedMap`, and its
  symmetrized `MetricSpace` instance (`instMetricSpaceGraphReebSpace`,
  `dist_graphReebQuotientMap`).
* `Papers.arxiv_2312_01982.AlgState`, `algInit`, `IsArgminSelector`, `defaultArgminSelector`,
  `algProcessNeighbor`, `algStep`, `algRun`: state, step, neighbor-loop equivalence, and full
  execution of the discrete Reeb radius algorithm.
* `Papers.arxiv_2312_01982.algPredWalk`, `algRun_rad_eq_graphReebRadius`,
  `algRun_popped_length`, `algRun_neighborChecks_eq`, `algComplexity_bound`: predecessor spanning
  tree walk, exact correctness $\mathrm{rad}(v) = \rho_g(x, v)$, exact $|V|$ queue extractions and
  $2|E|$ neighbor checks, and concrete $O(|E| + |V| \log |V|)$ operation bound.
* `Papers.arxiv_2312_01982.examplePathGraph3`, `exampleHeight3`: concrete three-vertex path graph
  witnessing asymmetry of `graphReebRadius` and exact `algRun` evaluation.

## Source correspondence

* Section 4 introduction (`arXiv:2312.01982`, lines 515–518): discrete graph Reeb radius
  $\rho_g$, discrete Reeb space $R_g$, and symmetrized metric $d_g$ (discrete counterpart of
  Proposition 4, , and Definition ).
* Section 4.1 (`arXiv:2312.01982`, lines 520–561): Algorithm 1 and
  predecessor spanning tree realization (Figure 3, ).
* Section 4.3 (`arXiv:2312.01982`, line 662): uniform perturbation bound
  $|\rho_g(v, w) - \rho_h(v, w)| \le 2\delta$ used in Proposition 31.
* Appendix (`arXiv:2312.01982`, lines 720–748): Proposition 32,
  correctness and $O(|E| + |V| \log |V|)$ complexity of Algorithm 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_01982

universe u v

/-! ### Walk Reeb Cost and Discrete Graph Reeb Radius -/

section WalkReebCost

private lemma foldr_max_zero_nonneg (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact le_max_of_le_right ih

private lemma le_foldr_max_zero_of_mem {l : List ℝ} {x : ℝ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hx)

private lemma foldr_max_zero_le_iff {l : List ℝ} {r : ℝ} :
    l.foldr max 0 ≤ r ↔ 0 ≤ r ∧ ∀ x ∈ l, x ≤ r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]; tauto

variable {V : Type u} {G : SimpleGraph V} {M : Type v} [PseudoMetricSpace M]

/-- The Reeb cost of a walk `p : G.Walk v w` under `g : V → M`, defined as the maximum distance
`dist (g v) (g u)` over all vertices `u` in the support of `p`. -/
def walkReebCost (g : V → M) {v w : V} (p : G.Walk v w) : ℝ :=
  (p.support.map fun u ↦ dist (g v) (g u)).foldr max 0

/-- Unfolding equation for `walkReebCost`. -/
theorem walkReebCost_def (g : V → M) {v w : V} (p : G.Walk v w) :
    walkReebCost g p = (p.support.map fun u ↦ dist (g v) (g u)).foldr max 0 := by rfl

/-- The Reeb cost of the trivial nil walk at `v` is `0`. -/
@[simp, grind =]
theorem walkReebCost_nil (g : V → M) (v : V) :
    walkReebCost g (SimpleGraph.Walk.nil : G.Walk v v) = 0 := by simp [walkReebCost]

/-- Transporting walk endpoints along equalities preserves `walkReebCost`. -/
@[simp, grind =]
theorem walkReebCost_copy (g : V → M) {v w v' w' : V} (p : G.Walk v w)
    (hv : v = v') (hw : w = w') :
    walkReebCost g (p.copy hv hw) = walkReebCost g p := by subst hv hw; rfl

/-- The Reeb cost of any walk is nonnegative. -/
theorem walkReebCost_nonneg (g : V → M) {v w : V} (p : G.Walk v w) :
    0 ≤ walkReebCost g p := foldr_max_zero_nonneg _

/-- Every vertex `u` visited by a walk `p : G.Walk v w` has `dist (g v) (g u)` bounded by
`walkReebCost g p`. -/
theorem dist_le_walkReebCost_of_mem_support (g : V → M) {v w u : V} (p : G.Walk v w)
    (hu : u ∈ p.support) : dist (g v) (g u) ≤ walkReebCost g p :=
  le_foldr_max_zero_of_mem (List.mem_map_of_mem hu)

/-- The endpoint distance `dist (g v) (g w)` is bounded by `walkReebCost g p` for every walk
`p : G.Walk v w`. -/
theorem dist_le_walkReebCost (g : V → M) {v w : V} (p : G.Walk v w) :
    dist (g v) (g w) ≤ walkReebCost g p :=
  dist_le_walkReebCost_of_mem_support g p p.end_mem_support

/-- Upper-bound characterization of `walkReebCost` in terms of all vertices in `p.support`. -/
theorem walkReebCost_le_iff (g : V → M) {v w : V} (p : G.Walk v w) {r : ℝ} :
    walkReebCost g p ≤ r ↔ 0 ≤ r ∧ ∀ u ∈ p.support, dist (g v) (g u) ≤ r := by
  rw [walkReebCost, foldr_max_zero_le_iff]; simp

/-- Appending a single edge `w ~ z` at the end of `p : G.Walk v w` updates `walkReebCost` by taking
the maximum with `dist (g v) (g z)`. -/
@[simp, grind =]
theorem walkReebCost_concat (g : V → M) {v w z : V} (p : G.Walk v w) (hadj : G.Adj w z) :
    walkReebCost g (p.concat hadj) = max (walkReebCost g p) (dist (g v) (g z)) := by
  apply le_antisymm
  · rw [walkReebCost_le_iff]
    refine ⟨le_max_of_le_left (walkReebCost_nonneg g p), fun u hu ↦ ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact le_max_of_le_left (dist_le_walkReebCost_of_mem_support g p hu)
    · exact le_max_right _ _
  · refine max_le ?_ (dist_le_walkReebCost g (p.concat hadj))
    rw [walkReebCost_le_iff]
    exact ⟨walkReebCost_nonneg g (p.concat hadj), fun u hu ↦
      dist_le_walkReebCost_of_mem_support g (p.concat hadj)
        (SimpleGraph.Walk.support_subset_support_concat p hadj hu)⟩

/-- Exact formula for `walkReebCost` on a concatenated walk `p.append q`. -/
theorem walkReebCost_append (g : V → M) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkReebCost g (p.append q) =
      max (walkReebCost g p) ((q.support.map fun z ↦ dist (g u) (g z)).foldr max 0) := by
  apply le_antisymm
  · rw [walkReebCost_le_iff]
    refine ⟨le_max_of_le_left (walkReebCost_nonneg g p), fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact le_max_of_le_left (dist_le_walkReebCost_of_mem_support g p hz)
    · exact le_max_of_le_right (le_foldr_max_zero_of_mem (List.mem_map_of_mem hz))
  · refine max_le ?_ ?_
    · rw [walkReebCost_le_iff]
      exact ⟨walkReebCost_nonneg g (p.append q), fun z hz ↦
        dist_le_walkReebCost_of_mem_support g (p.append q)
          (SimpleGraph.Walk.support_subset_support_append_left p q hz)⟩
    · rw [foldr_max_zero_le_iff]
      refine ⟨walkReebCost_nonneg g (p.append q), ?_⟩
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun z hz ↦ dist_le_walkReebCost_of_mem_support g (p.append q)
        (SimpleGraph.Walk.support_subset_support_append_right p q hz)

/-- When `g u = g v`, the Reeb cost of `p.append q` is the maximum of the two walk costs. -/
theorem walkReebCost_append_eq_max_of_eq (g : V → M) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (huv : g u = g v) :
    walkReebCost g (p.append q) = max (walkReebCost g p) (walkReebCost g q) := by
  rw [walkReebCost_append, huv]; rfl

/-- Subadditivity of `walkReebCost` under walk concatenation. -/
theorem walkReebCost_append_le (g : V → M) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkReebCost g (p.append q) ≤ walkReebCost g p + walkReebCost g q := by
  rw [walkReebCost_le_iff]
  refine ⟨add_nonneg (walkReebCost_nonneg g p) (walkReebCost_nonneg g q), fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · linarith [dist_le_walkReebCost_of_mem_support g p hz, walkReebCost_nonneg g q]
  · calc dist (g u) (g z) ≤ dist (g u) (g v) + dist (g v) (g z) := dist_triangle _ _ _
      _ ≤ walkReebCost g p + walkReebCost g q :=
        add_le_add (dist_le_walkReebCost g p) (dist_le_walkReebCost_of_mem_support g q hz)

/-- Reversing a walk between vertices in the same fiber `g v = g w` preserves `walkReebCost`. -/
theorem walkReebCost_reverse_eq_of_eq (g : V → M) {v w : V} (p : G.Walk v w) (hvw : g v = g w) :
    walkReebCost g p.reverse = walkReebCost g p := by
  apply le_antisymm
  · rw [walkReebCost_le_iff]
    refine ⟨walkReebCost_nonneg g p, fun u hu ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
    exact hvw ▸ dist_le_walkReebCost_of_mem_support g p hu
  · rw [walkReebCost_le_iff]
    refine ⟨walkReebCost_nonneg g p.reverse, fun u hu ↦ ?_⟩
    rw [hvw]
    apply dist_le_walkReebCost_of_mem_support g p.reverse
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]

/-- Simplifying a walk `p` to a simple path `p.toPath` cannot increase `walkReebCost`. -/
theorem walkReebCost_toPath_le [DecidableEq V] (g : V → M) {v w : V} (p : G.Walk v w) :
    walkReebCost g (p.toPath : G.Walk v w) ≤ walkReebCost g p := by
  rw [walkReebCost_le_iff]
  exact ⟨walkReebCost_nonneg g p, fun u hu ↦
    dist_le_walkReebCost_of_mem_support g p (p.support_toPath_subset_support hu)⟩

/-- Uniform perturbation of `g` by at most `δ` changes `walkReebCost` by at most `2 * δ`. -/
theorem walkReebCost_le_add_two_mul {g h : V → M} {δ : ℝ} (hδ : ∀ u : V, dist (g u) (h u) ≤ δ)
    {v w : V} (p : G.Walk v w) :
    walkReebCost g p ≤ walkReebCost h p + 2 * δ := by
  have hδ0 : 0 ≤ δ := le_trans dist_nonneg (hδ v)
  rw [walkReebCost_le_iff]
  refine ⟨by linarith [walkReebCost_nonneg h p], fun u hu ↦ ?_⟩
  have h1 := dist_triangle4 (g v) (h v) (h u) (g u)
  have h2 : dist (h u) (g u) ≤ δ := by simpa [dist_comm] using hδ u
  linarith [hδ v, dist_le_walkReebCost_of_mem_support h p hu]

end WalkReebCost

section GraphReebRadius

variable {V : Type u} {M : Type v} [PseudoMetricSpace M]

/-- The discrete Reeb radius $\rho_g(v, w)$ on a simple graph `G`, defined as the infimum of
`walkReebCost g p` over all walks `p : G.Walk v w`. -/
noncomputable def graphReebRadius (G : SimpleGraph V) (g : V → M) (v w : V) : ℝ :=
  sInf (Set.range (walkReebCost (G := G) g (v := v) (w := w)))

/-- Unfolding equation for `graphReebRadius`. -/
theorem graphReebRadius_def (G : SimpleGraph V) (g : V → M) (v w : V) :
    graphReebRadius G g v w = sInf (Set.range (walkReebCost (G := G) g (v := v) (w := w))) := by
  rfl

private lemma bddBelow_range_walkReebCost (G : SimpleGraph V) (g : V → M) (v w : V) :
    BddBelow (Set.range (walkReebCost (G := G) g (v := v) (w := w))) := by
  refine ⟨0, ?_⟩; rintro _ ⟨p, rfl⟩; exact walkReebCost_nonneg g p

/-- The discrete graph Reeb radius is always nonnegative. -/
theorem graphReebRadius_nonneg (G : SimpleGraph V) (g : V → M) (v w : V) :
    0 ≤ graphReebRadius G g v w := by
  apply Real.sInf_nonneg; rintro _ ⟨p, rfl⟩; exact walkReebCost_nonneg g p

/-- Every walk `p : G.Walk v w` upper-bounds `graphReebRadius G g v w`. -/
theorem graphReebRadius_le_walkReebCost {G : SimpleGraph V} (g : V → M) {v w : V}
    (p : G.Walk v w) : graphReebRadius G g v w ≤ walkReebCost g p :=
  csInf_le (bddBelow_range_walkReebCost G g v w) ⟨p, rfl⟩

/-- The discrete Reeb radius from any vertex to itself is `0`. -/
@[simp, grind =]
theorem graphReebRadius_self (G : SimpleGraph V) (g : V → M) (v : V) :
    graphReebRadius G g v v = 0 := by
  apply le_antisymm _ (graphReebRadius_nonneg G g v v)
  simpa using graphReebRadius_le_walkReebCost g (SimpleGraph.Walk.nil : G.Walk v v)

/-- On a connected graph, `r ≤ graphReebRadius G g v w` holds if and only if `r` lower-bounds
`walkReebCost g p` for every walk `p : G.Walk v w`. -/
theorem le_graphReebRadius_iff {G : SimpleGraph V} (hG : G.Connected) (g : V → M)
    {v w : V} {r : ℝ} :
    r ≤ graphReebRadius G g v w ↔ ∀ p : G.Walk v w, r ≤ walkReebCost g p := by
  obtain ⟨p₀⟩ := hG v w
  rw [graphReebRadius, le_csInf_iff (bddBelow_range_walkReebCost G g v w) ⟨_, ⟨p₀, rfl⟩⟩]; simp

/-- On a connected graph, the target distance `dist (g v) (g w)` is bounded by
`graphReebRadius G g v w`. -/
theorem dist_le_graphReebRadius {G : SimpleGraph V} (hG : G.Connected) (g : V → M) (v w : V) :
    dist (g v) (g w) ≤ graphReebRadius G g v w := by
  rw [le_graphReebRadius_iff hG]
  exact fun p ↦ dist_le_walkReebCost g p

/-- On a finite connected graph, `graphReebRadius G g v w` is attained by a simple path from `v`
to `w`. -/
theorem exists_isPath_walkReebCost_eq_graphReebRadius [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (g : V → M) (v w : V) :
    ∃ p : G.Walk v w, p.IsPath ∧ walkReebCost g p = graphReebRadius G g v w := by
  classical
  cases nonempty_fintype V
  obtain ⟨p₀, hp₀⟩ := hG.exists_isPath v w
  have hne : (Finset.univ : Finset (G.Path v w)).Nonempty := ⟨⟨p₀, hp₀⟩, Finset.mem_univ _⟩
  obtain ⟨q, -, hqmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (G.Path v w))
      (fun q : G.Path v w ↦ walkReebCost g (q : G.Walk v w)) hne
  refine ⟨q.1, q.2, le_antisymm ?_ (graphReebRadius_le_walkReebCost g q.1)⟩
  rw [le_graphReebRadius_iff hG]
  intro p
  exact le_trans (hqmin p.toPath (Finset.mem_univ _)) (walkReebCost_toPath_le g p)

/-- On a finite connected graph, `graphReebRadius G g v w` is attained by a walk from `v` to `w`. -/
theorem exists_walk_walkReebCost_eq_graphReebRadius [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (g : V → M) (v w : V) :
    ∃ p : G.Walk v w, walkReebCost g p = graphReebRadius G g v w := by
  obtain ⟨p, -, hp⟩ := exists_isPath_walkReebCost_eq_graphReebRadius hG g v w
  exact ⟨p, hp⟩

/-- Directed triangle inequality for `graphReebRadius` on a connected graph. -/
theorem graphReebRadius_triangle {G : SimpleGraph V} (hG : G.Connected) (g : V → M)
    (u v w : V) :
    graphReebRadius G g u w ≤ graphReebRadius G g u v + graphReebRadius G g v w := by
  have h1 : ∀ q : G.Walk v w,
      graphReebRadius G g u w - walkReebCost g q ≤ graphReebRadius G g u v := by
    intro q
    rw [le_graphReebRadius_iff hG]
    intro p
    linarith [graphReebRadius_le_walkReebCost g (p.append q), walkReebCost_append_le g p q]
  have h2 : graphReebRadius G g u w - graphReebRadius G g u v ≤ graphReebRadius G g v w := by
    rw [le_graphReebRadius_iff hG]
    intro q
    linarith [h1 q]
  linarith

/-- Symmetry of `graphReebRadius` between vertices lying in the same fiber `g v = g w`. -/
theorem graphReebRadius_symm_of_eq {G : SimpleGraph V} (g : V → M) {v w : V}
    (hvw : g v = g w) :
    graphReebRadius G g w v = graphReebRadius G g v w := by
  unfold graphReebRadius
  congr 1
  ext r
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.reverse, walkReebCost_reverse_eq_of_eq g p hvw.symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.reverse, walkReebCost_reverse_eq_of_eq g p hvw⟩

/-- Uniform perturbation stability of `graphReebRadius`: if `dist (g u) (h u) ≤ δ` for every
vertex `u`, then `|graphReebRadius G g v w - graphReebRadius G h v w| ≤ 2 * δ`. -/
theorem abs_graphReebRadius_sub_le (G : SimpleGraph V) {g h : V → M} {δ : ℝ}
    (hδ : ∀ u : V, dist (g u) (h u) ≤ δ) (v w : V) :
    |graphReebRadius G g v w - graphReebRadius G h v w| ≤ 2 * δ := by
  have hδ0 : 0 ≤ δ := le_trans dist_nonneg (hδ v)
  have aux : ∀ {g₁ g₂ : V → M}, (∀ u : V, dist (g₁ u) (g₂ u) ≤ δ) →
      graphReebRadius G g₁ v w - graphReebRadius G g₂ v w ≤ 2 * δ := by
    intro g₁ g₂ hg
    by_cases hne : Nonempty (G.Walk v w)
    · obtain ⟨p₀⟩ := hne
      have hle : graphReebRadius G g₁ v w - 2 * δ ≤ graphReebRadius G g₂ v w := by
        refine le_csInf ⟨_, ⟨p₀, rfl⟩⟩ ?_
        rintro _ ⟨p, rfl⟩
        linarith [graphReebRadius_le_walkReebCost g₁ p, walkReebCost_le_add_two_mul hg p]
      linarith
    · have hempty₁ : Set.range (walkReebCost (G := G) g₁ (v := v) (w := w)) = ∅ := by
        ext r
        exact ⟨fun ⟨p, _⟩ ↦ (hne ⟨p⟩).elim, False.elim⟩
      have hempty₂ : Set.range (walkReebCost (G := G) g₂ (v := v) (w := w)) = ∅ := by
        ext r
        exact ⟨fun ⟨p, _⟩ ↦ (hne ⟨p⟩).elim, False.elim⟩
      simp only [graphReebRadius, hempty₁, hempty₂, Real.sInf_empty, sub_self]
      linarith
  rw [abs_sub_le_iff]
  exact ⟨aux hδ, aux fun u ↦ by simpa [dist_comm] using hδ u⟩

end GraphReebRadius

/-! ### Discrete Graph Reeb Space and Symmetrized Metric -/

section GraphReebSpace

variable {V : Type u} {M : Type v} [MetricSpace M]

/-- The discrete Reeb equivalence relation on vertices of a connected graph `G`, identifying `v`
and `w` when `graphReebRadius G g v w = 0`. -/
def graphReebSetoid (G : SimpleGraph V) (hG : G.Connected) (g : V → M) : Setoid V where
  r v w := graphReebRadius G g v w = 0
  iseqv := by
    refine ⟨fun v ↦ graphReebRadius_self G g v, ?_, ?_⟩
    · intro v w hvw
      have hdist : dist (g v) (g w) ≤ 0 := hvw ▸ dist_le_graphReebRadius hG g v w
      have hfg : g v = g w := dist_eq_zero.mp (le_antisymm hdist dist_nonneg)
      rw [graphReebRadius_symm_of_eq g hfg, hvw]
    · intro u v w huv hvw
      apply le_antisymm _ (graphReebRadius_nonneg G g u w)
      calc
        graphReebRadius G g u w ≤ graphReebRadius G g u v + graphReebRadius G g v w :=
          graphReebRadius_triangle hG g u v w
        _ = 0 := by rw [huv, hvw, add_zero]

/-- Unfolding characterization of `graphReebSetoid`. -/
@[simp]
theorem graphReebSetoid_rel_iff {G : SimpleGraph V} {hG : G.Connected} {g : V → M} {v w : V} :
    (graphReebSetoid G hG g).r v w ↔ graphReebRadius G g v w = 0 :=
  Iff.rfl

/-- Equivalent vertices under `graphReebSetoid` lie in the same fiber of `g`. -/
theorem eq_of_graphReebSetoid {G : SimpleGraph V} (hG : G.Connected) {g : V → M} {v w : V}
    (h : (graphReebSetoid G hG g).r v w) :
    g v = g w := by
  have hdist : dist (g v) (g w) ≤ 0 := h ▸ dist_le_graphReebRadius hG g v w
  exact dist_eq_zero.mp (le_antisymm hdist dist_nonneg)

/-- On a finite connected graph, two vertices are Reeb-equivalent if and only if they share the
same `g`-value and are joined by a walk constant in that fiber. -/
theorem graphReebSetoid_iff_walk [Finite V] {G : SimpleGraph V} {hG : G.Connected} {g : V → M}
    {v w : V} :
    (graphReebSetoid G hG g).r v w ↔
      g v = g w ∧ ∃ p : G.Walk v w, ∀ u ∈ p.support, g u = g v := by
  rw [graphReebSetoid_rel_iff]
  constructor
  · intro h0
    have hvw : g v = g w := eq_of_graphReebSetoid hG h0
    obtain ⟨p, hp⟩ := exists_walk_walkReebCost_eq_graphReebRadius hG g v w
    rw [h0] at hp
    refine ⟨hvw, p, fun u hu ↦ ?_⟩
    have hdu : dist (g v) (g u) ≤ 0 := hp ▸ dist_le_walkReebCost_of_mem_support g p hu
    exact (dist_eq_zero.mp (le_antisymm hdu dist_nonneg)).symm
  · rintro ⟨-, p, hp⟩
    apply le_antisymm _ (graphReebRadius_nonneg G g v w)
    refine le_trans (graphReebRadius_le_walkReebCost g p) ?_
    rw [walkReebCost_le_iff]
    refine ⟨le_rfl, fun u hu ↦ ?_⟩
    rw [hp u hu, dist_self]

/-- The discrete Reeb space of a function `g : V → M` on a connected graph `G`, defined as the
quotient of `V` by `graphReebSetoid G hG g`. -/
def GraphReebSpace (G : SimpleGraph V) (hG : G.Connected) (g : V → M) : Type u :=
  Quotient (graphReebSetoid G hG g)

/-- Canonical quotient projection from `V` onto `GraphReebSpace G hG g`. -/
def graphReebQuotientMap (G : SimpleGraph V) (hG : G.Connected) (g : V → M) (v : V) :
    GraphReebSpace G hG g :=
  Quotient.mk (graphReebSetoid G hG g) v

/-- Surjectivity of `graphReebQuotientMap`. -/
theorem surjective_graphReebQuotientMap (G : SimpleGraph V) (hG : G.Connected) (g : V → M) :
    Function.Surjective (graphReebQuotientMap G hG g) :=
  Quotient.mk_surjective

/-- Equality in `GraphReebSpace G hG g` holds if and only if `graphReebRadius G g v w = 0`. -/
@[simp, grind =]
theorem graphReebQuotientMap_eq_iff {G : SimpleGraph V} {hG : G.Connected} {g : V → M}
    {v w : V} :
    graphReebQuotientMap G hG g v = graphReebQuotientMap G hG g w ↔
      graphReebRadius G g v w = 0 := by
  exact Quotient.eq

/-- Level-set walk characterization of equality in `GraphReebSpace G hG g` on a finite graph. -/
theorem graphReebQuotientMap_eq_iff_walk [Finite V] {G : SimpleGraph V} {hG : G.Connected}
    {g : V → M} {v w : V} :
    graphReebQuotientMap G hG g v = graphReebQuotientMap G hG g w ↔
      g v = g w ∧ ∃ p : G.Walk v w, ∀ u ∈ p.support, g u = g v := by
  rw [graphReebQuotientMap_eq_iff, ← graphReebSetoid_rel_iff (hG := hG), graphReebSetoid_iff_walk]

/-- The map `GraphReebSpace G hG g → M` induced by `g : V → M` through `graphReebQuotientMap`. -/
def graphReebInducedMap (G : SimpleGraph V) (hG : G.Connected) (g : V → M) :
    GraphReebSpace G hG g → M :=
  Quotient.lift g fun _ _ h ↦ eq_of_graphReebSetoid hG h

/-- Evaluating `graphReebInducedMap` on `[v]` recovers `g v`. -/
@[simp, grind =]
theorem graphReebInducedMap_quotientMap (G : SimpleGraph V) (hG : G.Connected) (g : V → M)
    (v : V) :
    graphReebInducedMap G hG g (graphReebQuotientMap G hG g v) = g v := by
  rfl

/-- Well-definedness of `graphReebRadius` across equivalence classes in `GraphReebSpace`. -/
theorem graphReebRadius_congr {G : SimpleGraph V} (hG : G.Connected) (g : V → M)
    {v v' w w' : V}
    (hv : graphReebQuotientMap G hG g v = graphReebQuotientMap G hG g v')
    (hw : graphReebQuotientMap G hG g w = graphReebQuotientMap G hG g w') :
    graphReebRadius G g v w = graphReebRadius G g v' w' := by
  have hv₁ : graphReebRadius G g v v' = 0 := graphReebQuotientMap_eq_iff.mp hv
  have hv₂ : graphReebRadius G g v' v = 0 := graphReebQuotientMap_eq_iff.mp hv.symm
  have hw₁ : graphReebRadius G g w w' = 0 := graphReebQuotientMap_eq_iff.mp hw
  have hw₂ : graphReebRadius G g w' w = 0 := graphReebQuotientMap_eq_iff.mp hw.symm
  apply le_antisymm
  · calc
      graphReebRadius G g v w ≤
          graphReebRadius G g v v' + graphReebRadius G g v' w :=
        graphReebRadius_triangle hG g v v' w
      _ ≤ graphReebRadius G g v v' +
          (graphReebRadius G g v' w' + graphReebRadius G g w' w) :=
        add_le_add le_rfl (graphReebRadius_triangle hG g v' w' w)
      _ = graphReebRadius G g v' w' := by rw [hv₁, hw₂, zero_add, add_zero]
  · calc
      graphReebRadius G g v' w' ≤
          graphReebRadius G g v' v + graphReebRadius G g v w' :=
        graphReebRadius_triangle hG g v' v w'
      _ ≤ graphReebRadius G g v' v +
          (graphReebRadius G g v w + graphReebRadius G g w w') :=
        add_le_add le_rfl (graphReebRadius_triangle hG g v w w')
      _ = graphReebRadius G g v w := by rw [hv₂, hw₁, zero_add, add_zero]

/-- Nonemptiness of `GraphReebSpace G hG g` inherited from `hG.nonempty`. -/
instance instNonemptyGraphReebSpace (G : SimpleGraph V) (hG : G.Connected) (g : V → M) :
    Nonempty (GraphReebSpace G hG g) :=
  hG.nonempty.map (graphReebQuotientMap G hG g)

/-- Finiteness of `GraphReebSpace G hG g` when the vertex type `V` is finite. -/
instance instFiniteGraphReebSpace [Finite V] (G : SimpleGraph V) (hG : G.Connected) (g : V → M) :
    Finite (GraphReebSpace G hG g) :=
  Quotient.finite (graphReebSetoid G hG g)

/-- Symmetrized Reeb distance function $d_g([v], [w]) = 2 \max(\rho_g(v, w), \rho_g(w, v))$ on
`GraphReebSpace G hG g`. -/
noncomputable def graphReebDist (G : SimpleGraph V) (hG : G.Connected) (g : V → M) :
    GraphReebSpace G hG g → GraphReebSpace G hG g → ℝ :=
  Quotient.lift₂ (fun v w ↦ 2 * max (graphReebRadius G g v w) (graphReebRadius G g w v))
    fun v w v' w' hv hw ↦ by
      rw [graphReebRadius_congr hG g (Quotient.sound hv) (Quotient.sound hw),
        graphReebRadius_congr hG g (Quotient.sound hw) (Quotient.sound hv)]

/-- Symmetrized Reeb `MetricSpace` structure on `GraphReebSpace G hG g`, with distance
$d_g([v], [w]) = 2 \max(\rho_g(v, w), \rho_g(w, v))$. -/
noncomputable instance instMetricSpaceGraphReebSpace (G : SimpleGraph V) (hG : G.Connected)
    (g : V → M) : MetricSpace (GraphReebSpace G hG g) where
  dist := graphReebDist G hG g
  dist_self := by
    intro q; refine Quotient.inductionOn q fun v ↦ ?_; simp [graphReebDist]
  dist_comm := by
    intro q₁ q₂; refine Quotient.inductionOn₂ q₁ q₂ fun v w ↦ ?_; simp [graphReebDist, max_comm]
  dist_triangle := by
    intro q₁ q₂ q₃; refine Quotient.inductionOn₃ q₁ q₂ q₃ fun u v w ↦ ?_
    simp only [graphReebDist, Quotient.lift₂_mk]
    have h1 := graphReebRadius_triangle hG g u v w
    have h2 := graphReebRadius_triangle hG g w v u
    have hmax : max (graphReebRadius G g u w) (graphReebRadius G g w u) ≤
        max (graphReebRadius G g u v) (graphReebRadius G g v u) +
          max (graphReebRadius G g v w) (graphReebRadius G g w v) :=
      max_le
        (by linarith [le_max_left (graphReebRadius G g u v) (graphReebRadius G g v u),
          le_max_left (graphReebRadius G g v w) (graphReebRadius G g w v)])
        (by linarith [le_max_right (graphReebRadius G g u v) (graphReebRadius G g v u),
          le_max_right (graphReebRadius G g v w) (graphReebRadius G g w v)])
    linarith
  eq_of_dist_eq_zero := by
    intro q₁ q₂; refine Quotient.inductionOn₂ q₁ q₂ fun v w h0 ↦ ?_
    simp only [graphReebDist, Quotient.lift₂_mk] at h0
    have hle := le_max_left (graphReebRadius G g v w) (graphReebRadius G g w v)
    exact Quotient.sound (le_antisymm (by linarith) (graphReebRadius_nonneg G g v w))

/-- Distance formula on `GraphReebSpace G hG g` in terms of `graphReebRadius`. -/
@[simp, grind =]
theorem dist_graphReebQuotientMap {G : SimpleGraph V} {hG : G.Connected} {g : V → M} (v w : V) :
    dist (graphReebQuotientMap G hG g v) (graphReebQuotientMap G hG g w) =
      2 * max (graphReebRadius G g v w) (graphReebRadius G g w v) := by rfl

end GraphReebSpace

/-! ### Modified-Dijkstra Reeb Radius Algorithm and Complexity Analysis -/

/-- Execution state of the discrete Reeb radius algorithm: current tentative Reeb radii `rad`,
active priority queue `queue`, predecessor dictionary `pred`, popped vertex sequence `popped`, and
cumulative count `neighborChecks` of inner-loop neighbor inspections. -/
@[ext]
structure AlgState (V : Type u) where
  /-- Current tentative Reeb radius $R(v) \in \mathbb{R} \cup \{\infty\}$. -/
  rad : V → WithTop ℝ
  /-- Active frontier queue $Q \subseteq V$. -/
  queue : Finset V
  /-- Predecessor tree dictionary $p(w)$ recording the vertex from which $w$ entered $Q$. -/
  pred : V → Option V
  /-- Sequence of vertices extracted from `queue` in extraction order. -/
  popped : List V
  /-- Total number of neighbor inspections executed in the inner loop so far. -/
  neighborChecks : ℕ

section Algorithm

variable {V : Type u}

/-- Initial state of the Reeb radius algorithm rooted at `x : V`. -/
def algInit [DecidableEq V] (x : V) : AlgState V where
  rad v := if v = x then ((0 : ℝ) : WithTop ℝ) else ⊤
  queue := {x}
  pred _ := none
  popped := []
  neighborChecks := 0

/-- Initial tentative radius in `algInit x`. -/
@[simp, grind =]
theorem algInit_rad [DecidableEq V] (x v : V) :
    (algInit x).rad v = if v = x then ((0 : ℝ) : WithTop ℝ) else ⊤ := by rfl

/-- Initial priority queue in `algInit x`. -/
@[simp, grind =]
theorem algInit_queue [DecidableEq V] (x : V) : (algInit x).queue = {x} := by rfl

/-- Initial predecessor dictionary in `algInit x`. -/
@[simp, grind =]
theorem algInit_pred [DecidableEq V] (x v : V) : (algInit x).pred v = none := by rfl

/-- Initial popped list in `algInit x`. -/
@[simp, grind =]
theorem algInit_popped [DecidableEq V] (x : V) : (algInit x).popped = [] := by rfl

/-- Initial neighbor-check count in `algInit x`. -/
@[simp, grind =]
theorem algInit_neighborChecks [DecidableEq V] (x : V) : (algInit x).neighborChecks = 0 := by rfl

/-- Predicate characterizing a valid `argmin` queue selector: for every state `st` with nonempty
`st.queue`, `sel st hne` belongs to `st.queue` and minimizes `st.rad` over `st.queue`. -/
def IsArgminSelector (sel : ∀ st : AlgState V, st.queue.Nonempty → V) : Prop :=
  ∀ st hne, sel st hne ∈ st.queue ∧ ∀ w ∈ st.queue, st.rad (sel st hne) ≤ st.rad w

/-- Unfolding characterization of `IsArgminSelector`. -/
theorem isArgminSelector_iff {sel : ∀ st : AlgState V, st.queue.Nonempty → V} :
    IsArgminSelector sel ↔
      ∀ st hne, sel st hne ∈ st.queue ∧ ∀ w ∈ st.queue, st.rad (sel st hne) ≤ st.rad w :=
  Iff.rfl

/-- Canonical `argmin` selector obtained via `Finset.exists_min_image`. -/
noncomputable def defaultArgminSelector (st : AlgState V) (hne : st.queue.Nonempty) : V :=
  (st.queue.exists_min_image st.rad hne).choose

/-- The canonical selector `defaultArgminSelector` satisfies `IsArgminSelector`. -/
theorem isArgminSelector_defaultArgminSelector :
    IsArgminSelector (defaultArgminSelector (V := V)) :=
  fun st hne ↦ (st.queue.exists_min_image st.rad hne).choose_spec

/-- Single inner-loop neighbor step: when `cur.rad w = ⊤`, updates `rad w`, inserts `w` into
`queue`, and sets `pred w := some v`; in all cases increments `neighborChecks` by `1`. -/
noncomputable def algProcessNeighbor [DecidableEq V] {M : Type v} [PseudoMetricSpace M]
    (g : V → M) (x v : V) (cur : AlgState V) (w : V) : AlgState V :=
  if cur.rad w = ⊤ then
    { cur with
      rad := Function.update cur.rad w (max (cur.rad v) ((dist (g x) (g w) : ℝ) : WithTop ℝ))
      queue := insert w cur.queue
      pred := Function.update cur.pred w (some v)
      neighborChecks := cur.neighborChecks + 1 }
  else
    { cur with neighborChecks := cur.neighborChecks + 1 }

/-- One outer `while`-loop iteration of the discrete Reeb radius algorithm: pops
`v := sel st hne` from `st.queue`, updates all unvisited neighbors of `v`, records `v` in
`popped`, and adds `(G.neighborFinset v).card` neighbor checks. -/
noncomputable def algStep [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    (sel : ∀ st : AlgState V, st.queue.Nonempty → V)
    (st : AlgState V) (hne : st.queue.Nonempty) : AlgState V :=
  let v := sel st hne
  let unvisited := (G.neighborFinset v).filter fun w ↦ st.rad w = ⊤
  { rad := fun w ↦
      if w ∈ unvisited then max (st.rad v) ((dist (g x) (g w) : ℝ) : WithTop ℝ) else st.rad w
    queue := st.queue.erase v ∪ unvisited
    pred := fun w ↦ if w ∈ unvisited then some v else st.pred w
    popped := st.popped ++ [v]
    neighborChecks := st.neighborChecks + (G.neighborFinset v).card }

/-- Simultaneous neighbor update in `algStep` agrees with sequentially folding `algProcessNeighbor`
over any duplicate-free list `l` enumerating `G.neighborFinset (sel st hne)`. -/
theorem algStep_eq_foldl_neighbors [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    (sel : ∀ st : AlgState V, st.queue.Nonempty → V)
    (st : AlgState V) (hne : st.queue.Nonempty)
    (l : List V) (hl_nodup : l.Nodup)
    (hl_mem : ∀ w, w ∈ l ↔ w ∈ G.neighborFinset (sel st hne)) :
    l.foldl (algProcessNeighbor g x (sel st hne))
      { st with
        queue := st.queue.erase (sel st hne)
        popped := st.popped ++ [sel st hne] } =
      algStep G g x sel st hne := by
  set v := sel st hne
  have hnotv : ∀ w ∈ l, w ≠ v := fun w hw ↦
    (G.ne_of_adj ((G.mem_neighborFinset v w).mp ((hl_mem w).mp hw))).symm
  have hfold : ∀ (m : List V), m.Nodup → (∀ w ∈ m, w ≠ v) →
      m.foldl (algProcessNeighbor g x v)
        { st with queue := st.queue.erase v, popped := st.popped ++ [v] } =
      { rad := fun w ↦
          if w ∈ m ∧ st.rad w = ⊤ then max (st.rad v) ((dist (g x) (g w) : ℝ) : WithTop ℝ)
          else st.rad w
        queue := st.queue.erase v ∪ m.toFinset.filter (fun w ↦ st.rad w = ⊤)
        pred := fun w ↦ if w ∈ m ∧ st.rad w = ⊤ then some v else st.pred w
        popped := st.popped ++ [v]
        neighborChecks := st.neighborChecks + m.length } := by
    intro m
    induction m using List.reverseRecOn with
    | nil => intro _ _; simp
    | append_singleton m u ih =>
      intro hm_nodup hm_nev
      obtain ⟨hm_nd, -, hdisj⟩ := List.nodup_append.mp hm_nodup
      have hu_not_mem : u ∉ m := fun hu ↦ hdisj u hu u (List.mem_singleton_self u) rfl
      have hm_nev' : ∀ w ∈ m, w ≠ v := fun w hw ↦ hm_nev w (List.mem_append_left _ hw)
      have hv_not_mem : v ∉ m := fun hv ↦ hm_nev' v hv rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hm_nd hm_nev']
      dsimp only [algProcessNeighbor]
      simp only [hu_not_mem, hv_not_mem, false_and, ↓reduceIte]
      split_ifs with htop
      · refine AlgState.ext (funext fun w ↦ ?_) (Finset.ext fun w ↦ ?_) (funext fun w ↦ ?_) rfl
          (by simp [Nat.add_assoc])
        · by_cases hwu : w = u <;> simp [Function.update, hwu, htop]
        · by_cases hwu : w = u <;> simp [hwu, htop]
        · by_cases hwu : w = u <;> simp [Function.update, hwu, htop]
      · refine AlgState.ext (funext fun w ↦ ?_) (Finset.ext fun w ↦ ?_) (funext fun w ↦ ?_) rfl
          (by simp [Nat.add_assoc]) <;>
          (by_cases hwu : w = u <;> simp [hwu, htop])
  rw [hfold l hl_nodup hnotv]
  have htoFinset : l.toFinset = G.neighborFinset v := by ext w; simp [hl_mem]
  have hcard : l.length = (G.neighborFinset v).card := by
    rw [← htoFinset, List.toFinset_card_of_nodup hl_nodup]
  change _ =
    ({ rad := fun w ↦ if w ∈ (G.neighborFinset v).filter (fun w ↦ st.rad w = ⊤) then
        max (st.rad v) ((dist (g x) (g w) : ℝ) : WithTop ℝ) else st.rad w
       queue := st.queue.erase v ∪ (G.neighborFinset v).filter (fun w ↦ st.rad w = ⊤)
       pred := fun w ↦ if w ∈ (G.neighborFinset v).filter (fun w ↦ st.rad w = ⊤) then some v
        else st.pred w
       popped := st.popped ++ [v]
       neighborChecks := st.neighborChecks + (G.neighborFinset v).card } : AlgState V)
  ext w <;> simp [htoFinset, hcard, hl_mem]

/-- Specialization of `algStep_eq_foldl_neighbors` to `(G.neighborFinset (sel st hne)).toList`. -/
theorem algStep_eq_foldl_toList [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    (sel : ∀ st : AlgState V, st.queue.Nonempty → V)
    (st : AlgState V) (hne : st.queue.Nonempty) :
    (G.neighborFinset (sel st hne)).toList.foldl (algProcessNeighbor g x (sel st hne))
      { st with
        queue := st.queue.erase (sel st hne)
        popped := st.popped ++ [sel st hne] } =
      algStep G g x sel st hne :=
  algStep_eq_foldl_neighbors G g x sel st hne _ (Finset.nodup_toList _) (fun _ ↦ Finset.mem_toList)

private noncomputable def algMeasure [Fintype V] (st : AlgState V) : ℕ :=
  2 * (Finset.univ.filter fun w ↦ st.rad w = ⊤).card + st.queue.card

private lemma algMeasure_algStep_lt [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    (sel : ∀ st : AlgState V, st.queue.Nonempty → V)
    (st : AlgState V) (hne : st.queue.Nonempty)
    (hv_mem : sel st hne ∈ st.queue) (hv_top : st.rad (sel st hne) ≠ ⊤) :
    algMeasure (algStep G g x sel st hne) < algMeasure st := by
  set v := sel st hne
  set unvisited := (G.neighborFinset v).filter fun w ↦ st.rad w = ⊤
  have hmax_ne_top : ∀ w, max (st.rad v) ((dist (g x) (g w) : ℝ) : WithTop ℝ) ≠ ⊤ := by
    intro w htop
    rcases max_eq_iff.mp htop with ⟨h1, -⟩ | ⟨h2, -⟩
    · exact hv_top h1
    · exact WithTop.coe_ne_top h2
  have hfilter :
      (Finset.univ.filter fun w ↦ (algStep G g x sel st hne).rad w = ⊤) =
        (Finset.univ.filter fun w ↦ st.rad w = ⊤) \ unvisited := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    change (if w ∈ unvisited then max (st.rad v) ((dist (g x) (g w) : ℝ) : WithTop ℝ)
      else st.rad w) = ⊤ ↔ st.rad w = ⊤ ∧ w ∉ unvisited
    by_cases hw : w ∈ unvisited
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      exact ⟨fun h ↦ absurd h (hmax_ne_top w), fun h ↦ absurd hw h.2⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      exact ⟨fun h ↦ ⟨h, hw⟩, fun h ↦ h.1⟩
  have hsub : unvisited ⊆ Finset.univ.filter fun w ↦ st.rad w = ⊤ := fun w hw ↦ by
    simp only [unvisited, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2
  have htop_card :
      (Finset.univ.filter fun w ↦ (algStep G g x sel st hne).rad w = ⊤).card + unvisited.card =
        (Finset.univ.filter fun w ↦ st.rad w = ⊤).card :=
    hfilter ▸ Finset.card_sdiff_add_card_eq_card hsub
  have herase_card := Finset.card_erase_add_one hv_mem
  have hqueue_card :
      (algStep G g x sel st hne).queue.card ≤ (st.queue.erase v).card + unvisited.card :=
    Finset.card_union_le _ _
  unfold algMeasure; omega

private noncomputable def algStepChecked [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    (sel : ∀ st : AlgState V, st.queue.Nonempty → V)
    (st : AlgState V) (hne : st.queue.Nonempty)
    (hv : sel st hne ∈ st.queue ∧ st.rad (sel st hne) ≠ ⊤) :
    { st' : AlgState V // algMeasure st' < algMeasure st } :=
  ⟨algStep G g x sel st hne, algMeasure_algStep_lt G g x sel st hne hv.1 hv.2⟩

private noncomputable def algLoop [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    (sel : ∀ st : AlgState V, st.queue.Nonempty → V) (st : AlgState V) : AlgState V :=
  if hne : st.queue.Nonempty then
    if hv : sel st hne ∈ st.queue ∧ st.rad (sel st hne) ≠ ⊤ then
      let next := algStepChecked G g x sel st hne hv
      algLoop G g x sel next.1
    else st
  else st
termination_by algMeasure st
decreasing_by exact next.2

/-- Full `while`-loop execution of the discrete Reeb radius algorithm starting from `algInit x`. -/
noncomputable def algRun [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    (sel : ∀ st : AlgState V, st.queue.Nonempty → V) : AlgState V :=
  algLoop G g x sel (algInit x)

/-! #### Inductive Loop Invariants -/

private structure AlgInv [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V) (st : AlgState V) : Prop where
  popped_nodup : st.popped.Nodup
  disjoint_popped_queue : ∀ u, u ∈ st.popped → u ∉ st.queue
  rad_ne_top_iff : ∀ u, st.rad u ≠ ⊤ ↔ u ∈ st.popped ∨ u ∈ st.queue
  rad_x : st.rad x = ((0 : ℝ) : WithTop ℝ)
  pred_x : st.pred x = none
  pred_none_iff : ∀ u, st.rad u ≠ ⊤ → (st.pred u = none ↔ u = x)
  pred_some_spec : ∀ u pu, st.pred u = some pu →
    pu ∈ st.popped ∧ st.popped.idxOf pu < st.popped.idxOf u ∧ G.Adj pu u ∧
      st.rad u = max (st.rad pu) ((dist (g x) (g u) : ℝ) : WithTop ℝ)
  frontier_closed : ∀ u ∈ st.popped, ∀ w, G.Adj u w → st.rad w ≠ ⊤
  neighborChecks_eq : st.neighborChecks = (st.popped.map fun u ↦ G.degree u).sum
  popped_sorted : st.popped.Pairwise fun a b ↦ st.rad a ≤ st.rad b
  popped_le_queue : ∀ a ∈ st.popped, ∀ b ∈ st.queue, st.rad a ≤ st.rad b
  adj_pred_idx_le : ∀ v ∈ st.popped, ∀ w, G.Adj v w → ∀ pw, st.pred w = some pw →
    st.popped.idxOf pw ≤ st.popped.idxOf v

private lemma algInv_init [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V) :
    AlgInv G g x (algInit x) where
  popped_nodup := List.nodup_nil
  disjoint_popped_queue _ hu := by cases hu
  rad_ne_top_iff u := by by_cases hux : u = x <;> simp [algInit, hux]
  rad_x := by simp [algInit]
  pred_x := rfl
  pred_none_iff u hu := by by_cases hux : u = x <;> simp [algInit, hux] at hu ⊢
  pred_some_spec _ _ h := by simp [algInit] at h
  frontier_closed _ hu := by cases hu
  neighborChecks_eq := rfl
  popped_sorted := List.Pairwise.nil
  popped_le_queue _ ha := by cases ha
  adj_pred_idx_le _ hv := by cases hv

private lemma algInv_step_pred [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    {sel : ∀ st : AlgState V, st.queue.Nonempty → V} (hsel : IsArgminSelector sel)
    {st : AlgState V} (hinv : AlgInv G g x st) (hne : st.queue.Nonempty) :
    let st' := algStep G g x sel st hne
    (∀ u pu, st'.pred u = some pu →
      pu ∈ st'.popped ∧ st'.popped.idxOf pu < st'.popped.idxOf u ∧ G.Adj pu u ∧
        st'.rad u = max (st'.rad pu) ((dist (g x) (g u) : ℝ) : WithTop ℝ)) ∧
    (∀ u ∈ st'.popped, ∀ w, G.Adj u w → ∀ pw, st'.pred w = some pw →
      st'.popped.idxOf pw ≤ st'.popped.idxOf u) := by
  set v := sel st hne
  set unvisited := (G.neighborFinset v).filter fun w ↦ st.rad w = ⊤
  set st' := algStep G g x sel st hne
  obtain ⟨hv_mem, -⟩ := hsel st hne
  have hv_not_pop : v ∉ st.popped := fun hp ↦ hinv.disjoint_popped_queue v hp hv_mem
  have hv_ne_top : st.rad v ≠ ⊤ := (hinv.rad_ne_top_iff v).mpr (Or.inr hv_mem)
  have hunv_top : ∀ {w}, w ∈ unvisited → st.rad w = ⊤ := fun hw ↦ (Finset.mem_filter.mp hw).2
  have hunv_adj : ∀ {w}, w ∈ unvisited → G.Adj v w :=
    fun hw ↦ (G.mem_neighborFinset v _).mp (Finset.mem_filter.mp hw).1
  have hrad_eq_of_ne_top : ∀ {u}, st.rad u ≠ ⊤ → st'.rad u = st.rad u := fun hu ↦
    ite_eq_right_iff.mpr fun hunv ↦ absurd (hunv_top hunv) hu
  have hpop_idx_eq : ∀ {u}, u ∈ st.popped → st'.popped.idxOf u = st.popped.idxOf u :=
    fun hu ↦ List.idxOf_append_of_mem hu
  have hv_idx : st'.popped.idxOf v = st.popped.length := by
    change (st.popped ++ [v]).idxOf v = st.popped.length
    rw [List.idxOf_append_of_notMem hv_not_pop, List.idxOf_cons_self, Nat.add_zero]
  refine ⟨fun u pu hpu ↦ ?_, fun u hu w hadj pw hpw ↦ ?_⟩
  · by_cases hunv : u ∈ unvisited
    · have hpred' : st'.pred u = some v := ite_eq_left_iff.mpr fun h ↦ absurd hunv h
      rw [hpred', Option.some.injEq] at hpu; subst hpu
      have hu_not_pop' : u ∉ st'.popped := by
        change u ∉ st.popped ++ [v]; rw [List.mem_append, List.mem_singleton]
        rintro (hp | rfl)
        · exact (hinv.rad_ne_top_iff u).mpr (Or.inl hp) (hunv_top hunv)
        · exact hv_ne_top (hunv_top hunv)
      have hu_idx : st'.popped.idxOf u = st.popped.length + 1 := by
        rw [List.idxOf_of_notMem hu_not_pop']
        change (st.popped ++ [v]).length = st.popped.length + 1; simp
      have hrad_u : st'.rad u = max (st.rad v) ((dist (g x) (g u) : ℝ) : WithTop ℝ) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hunv h
      exact ⟨by simp [st', algStep, v], by rw [hv_idx, hu_idx]; omega, hunv_adj hunv,
        by rw [hrad_u, hrad_eq_of_ne_top hv_ne_top]⟩
    · have hpred' : st'.pred u = st.pred u := ite_eq_right_iff.mpr fun h ↦ absurd h hunv
      rw [hpred'] at hpu
      obtain ⟨hpu_pop, hidx, hadj, hrad_eq⟩ := hinv.pred_some_spec u pu hpu
      have hpu_ne_top : st.rad pu ≠ ⊤ := (hinv.rad_ne_top_iff pu).mpr (Or.inl hpu_pop)
      have hu_ne_top : st.rad u ≠ ⊤ := by
        rw [hrad_eq]; intro htop
        rcases max_eq_iff.mp htop with ⟨h1, -⟩ | ⟨h2, -⟩
        · exact hpu_ne_top h1
        · exact WithTop.coe_ne_top h2
      refine ⟨List.mem_append_left _ hpu_pop, ?_, hadj,
        by rw [hrad_eq_of_ne_top hu_ne_top, hrad_eq_of_ne_top hpu_ne_top, hrad_eq]⟩
      rw [hpop_idx_eq hpu_pop]
      by_cases hu_pop : u ∈ st.popped
      · rwa [hpop_idx_eq hu_pop]
      · have hpu_lt_len := List.idxOf_lt_length_of_mem hpu_pop
        by_cases huv : u = v
        · subst huv; rwa [hv_idx]
        · have hu_not_pop' : u ∉ st'.popped := by
            change u ∉ st.popped ++ [v]; simp [hu_pop, huv]
          rw [List.idxOf_of_notMem hu_not_pop']
          change st.popped.idxOf pu < (st.popped ++ [v]).length; simp; omega
  · change u ∈ st.popped ++ [v] at hu
    rw [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · have hw_not_unv : w ∉ unvisited := fun hw ↦ hinv.frontier_closed u hu w hadj (hunv_top hw)
      have hpred' : st'.pred w = st.pred w := ite_eq_right_iff.mpr fun h ↦ absurd h hw_not_unv
      rw [hpred'] at hpw
      obtain ⟨hpw_pop, -, -, -⟩ := hinv.pred_some_spec w pw hpw
      rw [hpop_idx_eq hpw_pop, hpop_idx_eq hu]
      exact hinv.adj_pred_idx_le u hu w hadj pw hpw
    · by_cases hw_unv : w ∈ unvisited
      · have hpred' : st'.pred w = some v := ite_eq_left_iff.mpr fun h ↦ absurd hw_unv h
        rw [hpred', Option.some.injEq] at hpw; subst hpw; exact le_rfl
      · have hpred' : st'.pred w = st.pred w := ite_eq_right_iff.mpr fun h ↦ absurd h hw_unv
        rw [hpred'] at hpw
        obtain ⟨hpw_pop, -, -, -⟩ := hinv.pred_some_spec w pw hpw
        rw [hpop_idx_eq hpw_pop, hv_idx]
        exact le_of_lt (List.idxOf_lt_length_of_mem hpw_pop)

private lemma algInv_step [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    {sel : ∀ st : AlgState V, st.queue.Nonempty → V} (hsel : IsArgminSelector sel)
    {st : AlgState V} (hinv : AlgInv G g x st) (hne : st.queue.Nonempty) :
    AlgInv G g x (algStep G g x sel st hne) := by
  set v := sel st hne
  set unvisited := (G.neighborFinset v).filter fun w ↦ st.rad w = ⊤
  set st' := algStep G g x sel st hne
  obtain ⟨hv_mem, hv_min⟩ := hsel st hne
  obtain ⟨hpred_some, hadj_idx⟩ := algInv_step_pred G g x hsel hinv hne
  have hv_not_pop : v ∉ st.popped := fun hp ↦ hinv.disjoint_popped_queue v hp hv_mem
  have hv_ne_top : st.rad v ≠ ⊤ := (hinv.rad_ne_top_iff v).mpr (Or.inr hv_mem)
  have hmax_ne_top : ∀ w, max (st.rad v) ((dist (g x) (g w) : ℝ) : WithTop ℝ) ≠ ⊤ := by
    intro w htop
    rcases max_eq_iff.mp htop with ⟨h1, -⟩ | ⟨h2, -⟩
    · exact hv_ne_top h1
    · exact WithTop.coe_ne_top h2
  have hunv_top : ∀ {w}, w ∈ unvisited → st.rad w = ⊤ := fun hw ↦ (Finset.mem_filter.mp hw).2
  have hrad_eq_of_ne_top : ∀ {u}, st.rad u ≠ ⊤ → st'.rad u = st.rad u := fun hu ↦
    ite_eq_right_iff.mpr fun hunv ↦ absurd (hunv_top hunv) hu
  have hx_ne_top : st.rad x ≠ ⊤ := by rw [hinv.rad_x]; exact WithTop.coe_ne_top
  refine { popped_nodup := ?_, disjoint_popped_queue := ?_, rad_ne_top_iff := ?_, rad_x := ?_,
           pred_x := ?_, pred_none_iff := ?_, pred_some_spec := hpred_some, frontier_closed := ?_,
           neighborChecks_eq := ?_, popped_sorted := ?_, popped_le_queue := ?_,
           adj_pred_idx_le := hadj_idx }
  · change (st.popped ++ [v]).Nodup; rw [List.nodup_append]
    refine ⟨hinv.popped_nodup, List.nodup_singleton v, fun a ha b hb hab ↦ ?_⟩
    exact hv_not_pop ((List.mem_singleton.mp hb) ▸ hab ▸ ha)
  · intro u hu hq
    change u ∈ st.popped ++ [v] at hu; change u ∈ st.queue.erase v ∪ unvisited at hq
    rw [List.mem_append, List.mem_singleton] at hu; rw [Finset.mem_union, Finset.mem_erase] at hq
    rcases hu with hu | rfl
    · rcases hq with ⟨-, hq⟩ | hunv
      · exact hinv.disjoint_popped_queue u hu hq
      · exact (hinv.rad_ne_top_iff u).mpr (Or.inl hu) (hunv_top hunv)
    · rcases hq with ⟨hne_v, -⟩ | hunv
      · exact hne_v rfl
      · exact hv_ne_top (hunv_top hunv)
  · intro u
    by_cases hunv : u ∈ unvisited
    · have hrad' : st'.rad u ≠ ⊤ := by
        change (if u ∈ unvisited then _ else _) ≠ ⊤
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hunv h]; exact hmax_ne_top u
      exact ⟨fun _ ↦ Or.inr (Finset.mem_union_right _ hunv), fun _ ↦ hrad'⟩
    · rw [show st'.rad u = st.rad u from ite_eq_right_iff.mpr fun h ↦ absurd h hunv,
        hinv.rad_ne_top_iff u]
      change u ∈ st.popped ∨ u ∈ st.queue ↔
        u ∈ st.popped ++ [v] ∨ u ∈ st.queue.erase v ∪ unvisited
      simp only [List.mem_append, List.mem_singleton, Finset.mem_union, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro (hp | hq)
        · exact Or.inl (Or.inl hp)
        · exact if huv : u = v then Or.inl (Or.inr huv) else Or.inr (Or.inl ⟨huv, hq⟩)
      · rintro ((hp | rfl) | (⟨-, hq⟩ | hbad))
        · exact Or.inl hp
        · exact Or.inr hv_mem
        · exact Or.inr hq
        · exact absurd hbad hunv
  · rw [hrad_eq_of_ne_top hx_ne_top, hinv.rad_x]
  · change (if x ∈ unvisited then some v else st.pred x) = none
    rw [ite_eq_right_iff.mpr fun hx ↦ absurd (hunv_top hx) hx_ne_top, hinv.pred_x]
  · intro u hu_ne_top
    by_cases hunv : u ∈ unvisited
    · have hpred' : st'.pred u = some v := ite_eq_left_iff.mpr fun h ↦ absurd hunv h
      have hux : u ≠ x := fun hux ↦ hx_ne_top (hux ▸ hunv_top hunv)
      simp [hpred', hux]
    · have hrad' : st'.rad u = st.rad u := ite_eq_right_iff.mpr fun h ↦ absurd h hunv
      have hpred' : st'.pred u = st.pred u := ite_eq_right_iff.mpr fun h ↦ absurd h hunv
      rw [hpred']; exact hinv.pred_none_iff u (hrad' ▸ hu_ne_top)
  · intro u hu w hadj
    change u ∈ st.popped ++ [v] at hu; rw [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact (hrad_eq_of_ne_top (hinv.frontier_closed u hu w hadj)) ▸
        hinv.frontier_closed u hu w hadj
    · by_cases hw_top : st.rad w = ⊤
      · have hw_unv : w ∈ unvisited :=
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr hadj, hw_top⟩
        change (if w ∈ unvisited then _ else _) ≠ ⊤
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hw_unv h]; exact hmax_ne_top w
      · rwa [hrad_eq_of_ne_top hw_top]
  · change st.neighborChecks + (G.neighborFinset v).card =
      ((st.popped ++ [v]).map fun u ↦ G.degree u).sum
    rw [hinv.neighborChecks_eq, G.card_neighborFinset_eq_degree, List.map_append, List.sum_append]
    simp
  · change (st.popped ++ [v]).Pairwise fun a b ↦ st'.rad a ≤ st'.rad b
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.imp_of_mem (fun {a b} ha hb hab ↦ ?_) hinv.popped_sorted,
      List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    · rwa [hrad_eq_of_ne_top ((hinv.rad_ne_top_iff a).mpr (Or.inl ha)),
        hrad_eq_of_ne_top ((hinv.rad_ne_top_iff b).mpr (Or.inl hb))]
    · rw [List.mem_singleton] at hb; subst hb
      rw [hrad_eq_of_ne_top ((hinv.rad_ne_top_iff a).mpr (Or.inl ha)),
        hrad_eq_of_ne_top hv_ne_top]
      exact hinv.popped_le_queue a ha v hv_mem
  · intro a ha b hb
    change a ∈ st.popped ++ [v] at ha; change b ∈ st.queue.erase v ∪ unvisited at hb
    rw [List.mem_append, List.mem_singleton] at ha; rw [Finset.mem_union, Finset.mem_erase] at hb
    have hv_le_b : st'.rad v ≤ st'.rad b := by
      rw [hrad_eq_of_ne_top hv_ne_top]
      rcases hb with ⟨-, hb_q⟩ | hb_unv
      · rw [hrad_eq_of_ne_top ((hinv.rad_ne_top_iff b).mpr (Or.inr hb_q))]; exact hv_min b hb_q
      · change st.rad v ≤ if b ∈ unvisited then _ else _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hb_unv h]; exact le_max_left _ _
    rcases ha with ha | rfl
    · refine le_trans ?_ hv_le_b
      rw [hrad_eq_of_ne_top ((hinv.rad_ne_top_iff a).mpr (Or.inl ha)),
        hrad_eq_of_ne_top hv_ne_top]
      exact hinv.popped_le_queue a ha v hv_mem
    · exact hv_le_b

private lemma algInv_algLoop [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    {sel : ∀ st : AlgState V, st.queue.Nonempty → V} (hsel : IsArgminSelector sel) :
    ∀ (st : AlgState V), AlgInv G g x st →
      AlgInv G g x (algLoop G g x sel st) ∧ (algLoop G g x sel st).queue = ∅ := by
  intro st
  refine WellFounded.induction
    (C := fun st ↦ AlgInv G g x st →
      AlgInv G g x (algLoop G g x sel st) ∧ (algLoop G g x sel st).queue = ∅)
    (measure (algMeasure (V := V))).wf st ?_
  intro st ih hinv
  unfold algLoop
  split_ifs with hne hv
  · exact ih (algStep G g x sel st hne)
      (algMeasure_algStep_lt G g x sel st hne hv.1 hv.2)
      (algInv_step G g x hsel hinv hne)
  · exfalso
    have hv_mem := (hsel st hne).1
    exact hv ⟨hv_mem, (hinv.rad_ne_top_iff _).mpr (Or.inr hv_mem)⟩
  · exact ⟨hinv, Finset.not_nonempty_iff_eq_empty.mp hne⟩

private lemma algInv_algRun [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    {sel : ∀ st : AlgState V, st.queue.Nonempty → V} (hsel : IsArgminSelector sel) :
    AlgInv G g x (algRun G g x sel) ∧ (algRun G g x sel).queue = ∅ :=
  algInv_algLoop G g x hsel (algInit x) (algInv_init G g x)

/-! #### Public Invariants, Predecessor Spanning Tree, Correctness, and Complexity -/

section Correctness

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
variable {sel : ∀ st : AlgState V, st.queue.Nonempty → V}

/-- Upon termination of `algRun`, the priority queue is empty. -/
@[simp, grind =]
theorem algRun_queue_eq_empty (hsel : IsArgminSelector sel) :
    (algRun G g x sel).queue = ∅ :=
  (algInv_algRun G g x hsel).2

/-- Every vertex is extracted from `queue` at most once during `algRun`. -/
theorem algRun_popped_nodup (hsel : IsArgminSelector sel) :
    (algRun G g x sel).popped.Nodup :=
  (algInv_algRun G g x hsel).1.popped_nodup

/-- On a connected graph, every vertex `v : V` enters and leaves `queue` during `algRun`. -/
theorem mem_algRun_popped (hG : G.Connected) (hsel : IsArgminSelector sel) (v : V) :
    v ∈ (algRun G g x sel).popped := by
  obtain ⟨hinv, hq⟩ := algInv_algRun G g x hsel
  have hmem_of_ne_top : ∀ {u}, (algRun G g x sel).rad u ≠ ⊤ → u ∈ (algRun G g x sel).popped := by
    intro u hu
    rcases (hinv.rad_ne_top_iff u).mp hu with hp | hqu
    · exact hp
    · simp [hq] at hqu
  have hx_pop : x ∈ (algRun G g x sel).popped :=
    hmem_of_ne_top (by rw [hinv.rad_x]; exact WithTop.coe_ne_top)
  obtain ⟨p⟩ := hG x v
  have hwalk : ∀ {u w : V} (q : G.Walk u w),
      u ∈ (algRun G g x sel).popped → w ∈ (algRun G g x sel).popped := by
    intro u w q
    induction q with
    | nil => exact id
    | @cons a b c hadj q ih =>
      intro ha
      exact ih (hmem_of_ne_top (hinv.frontier_closed a ha b hadj))
  exact hwalk p hx_pop

/-- On a connected graph, the `while` loop of `algRun` executes `Fintype.card V` iterations. -/
theorem algRun_popped_length (hG : G.Connected) (hsel : IsArgminSelector sel) :
    (algRun G g x sel).popped.length = Fintype.card V := by
  have hnodup := algRun_popped_nodup G g x hsel
  have htoFinset : (algRun G g x sel).popped.toFinset = Finset.univ := by
    ext v
    simp [mem_algRun_popped G g x hG hsel v]
  rw [← List.toFinset_card_of_nodup hnodup, htoFinset, Finset.card_univ]

/-- At the end of `algRun` on a connected graph, every vertex has a finite tentative Reeb radius. -/
theorem algRun_rad_ne_top (hG : G.Connected) (hsel : IsArgminSelector sel) (v : V) :
    (algRun G g x sel).rad v ≠ ⊤ :=
  ((algInv_algRun G g x hsel).1.rad_ne_top_iff v).mpr (Or.inl (mem_algRun_popped G g x hG hsel v))

/-- Predecessor spanning-tree walk from `x` to `v` obtained by recursively following
`(algRun G g x sel).pred` from `v` back to the root `x`. -/
noncomputable def algPredWalk (hG : G.Connected) (hsel : IsArgminSelector sel) (v : V) :
    G.Walk x v :=
  match hp : (algRun G g x sel).pred v with
  | none =>
    have hvx : v = x :=
      ((algInv_algRun G g x hsel).1.pred_none_iff v (algRun_rad_ne_top G g x hG hsel v)).mp hp
    SimpleGraph.Walk.nil.copy rfl hvx.symm
  | some pv =>
    have hspec := (algInv_algRun G g x hsel).1.pred_some_spec v pv hp
    (algPredWalk hG hsel pv).concat hspec.2.2.1
termination_by (algRun G g x sel).popped.idxOf v
decreasing_by
  exact ((algInv_algRun G g x hsel).1.pred_some_spec v pv hp).2.1

private lemma idxOf_le_of_mem_algPredWalk (hG : G.Connected) (hsel : IsArgminSelector sel) :
    ∀ (v : V) {u : V}, u ∈ (algPredWalk G g x hG hsel v).support →
      (algRun G g x sel).popped.idxOf u ≤ (algRun G g x sel).popped.idxOf v := by
  intro v
  refine WellFounded.induction
    (C := fun v ↦ ∀ {u : V}, u ∈ (algPredWalk G g x hG hsel v).support →
      (algRun G g x sel).popped.idxOf u ≤ (algRun G g x sel).popped.idxOf v)
    (measure fun w : V ↦ (algRun G g x sel).popped.idxOf w).wf v ?_
  intro v ih u hu
  unfold algPredWalk at hu
  split at hu
  · rename_i hp
    have hvx : v = x :=
      ((algInv_algRun G g x hsel).1.pred_none_iff v (algRun_rad_ne_top G g x hG hsel v)).mp hp
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hu
    rw [hu, hvx]
  · rename_i pv hp
    have hspec := (algInv_algRun G g x hsel).1.pred_some_spec v pv hp
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact le_trans (ih pv hspec.2.1 hu) (le_of_lt hspec.2.1)
    · exact le_rfl

/-- Every predecessor walk `algPredWalk G g x hG hsel v` has no repeated vertices (it is a simple
path in `G`). -/
theorem algPredWalk_isPath (hG : G.Connected) (hsel : IsArgminSelector sel) (v : V) :
    (algPredWalk G g x hG hsel v).IsPath := by
  refine WellFounded.induction
    (C := fun v ↦ (algPredWalk G g x hG hsel v).IsPath)
    (measure fun w : V ↦ (algRun G g x sel).popped.idxOf w).wf v ?_
  intro v ih
  unfold algPredWalk
  split
  · simp
  · rename_i pv hp
    have hspec := (algInv_algRun G g x hsel).1.pred_some_spec v pv hp
    have hpv_path : (algPredWalk G g x hG hsel pv).IsPath := ih pv hspec.2.1
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
    refine ⟨hpv_path.support_nodup, List.nodup_singleton v, fun u hu b hb hub ↦ ?_⟩
    have hbv : b = v := List.mem_singleton.mp hb
    have hv_mem : v ∈ (algPredWalk G g x hG hsel pv).support := hbv ▸ hub ▸ hu
    have hle := idxOf_le_of_mem_algPredWalk G g x hG hsel pv hv_mem
    exact absurd (lt_of_lt_of_le hspec.2.1 hle) (lt_irrefl _)

/-- The Reeb cost of `algPredWalk G g x hG hsel v` equals the tentative radius `(algRun ...).rad v`
assigned by the algorithm. -/
theorem walkReebCost_algPredWalk (hG : G.Connected) (hsel : IsArgminSelector sel) (v : V) :
    ((walkReebCost g (algPredWalk G g x hG hsel v) : ℝ) : WithTop ℝ) =
      (algRun G g x sel).rad v := by
  refine WellFounded.induction
    (C := fun v ↦ ((walkReebCost g (algPredWalk G g x hG hsel v) : ℝ) : WithTop ℝ) =
      (algRun G g x sel).rad v)
    (measure fun w : V ↦ (algRun G g x sel).popped.idxOf w).wf v ?_
  intro v ih
  unfold algPredWalk
  split
  · rename_i hp
    have hvx : v = x :=
      ((algInv_algRun G g x hsel).1.pred_none_iff v (algRun_rad_ne_top G g x hG hsel v)).mp hp
    rw [walkReebCost_copy, walkReebCost_nil, hvx, (algInv_algRun G g x hsel).1.rad_x]
  · rename_i pv hp
    have hspec := (algInv_algRun G g x hsel).1.pred_some_spec v pv hp
    rw [walkReebCost_concat, WithTop.coe_max, ih pv hspec.2.1, ← hspec.2.2.2]

/-- The true discrete Reeb radius `graphReebRadius G g x v` is bounded above by the algorithm's
output `(algRun G g x sel).rad v`. -/
theorem graphReebRadius_le_algRun_rad (hG : G.Connected) (hsel : IsArgminSelector sel) (v : V) :
    ((graphReebRadius G g x v : ℝ) : WithTop ℝ) ≤ (algRun G g x sel).rad v := by
  rw [← walkReebCost_algPredWalk G g x hG hsel v, WithTop.coe_le_coe]
  exact graphReebRadius_le_walkReebCost g (algPredWalk G g x hG hsel v)

/-- Vertices are extracted from `queue` in monotone nondecreasing order of their final `rad`
values. -/
theorem algRun_popped_pairwise_rad_le (hsel : IsArgminSelector sel) :
    (algRun G g x sel).popped.Pairwise fun a b ↦
      (algRun G g x sel).rad a ≤ (algRun G g x sel).rad b :=
  (algInv_algRun G g x hsel).1.popped_sorted

/-- Predecessor monotonicity claim: for every edge `G.Adj v w` with `w ≠ x`, `w` has a predecessor
`pw` whose final `rad` value satisfies `rad pw ≤ rad v`. -/
theorem algRun_adj_pred_rad_le (hG : G.Connected) (hsel : IsArgminSelector sel)
    {v w : V} (hadj : G.Adj v w) (hw : w ≠ x) :
    ∃ pw, (algRun G g x sel).pred w = some pw ∧
      (algRun G g x sel).rad pw ≤ (algRun G g x sel).rad v := by
  obtain ⟨hinv, -⟩ := algInv_algRun G g x hsel
  have hv_pop : v ∈ (algRun G g x sel).popped := mem_algRun_popped G g x hG hsel v
  have hw_ne_top : (algRun G g x sel).rad w ≠ ⊤ := algRun_rad_ne_top G g x hG hsel w
  have hpred_ne_none : (algRun G g x sel).pred w ≠ none :=
    fun hn ↦ hw ((hinv.pred_none_iff w hw_ne_top).mp hn)
  obtain ⟨pw, hpw⟩ := Option.ne_none_iff_exists'.mp hpred_ne_none
  obtain ⟨hpw_pop, -, -, -⟩ := hinv.pred_some_spec w pw hpw
  have hidx_le : (algRun G g x sel).popped.idxOf pw ≤ (algRun G g x sel).popped.idxOf v :=
    hinv.adj_pred_idx_le v hv_pop w hadj pw hpw
  refine ⟨pw, hpw, ?_⟩
  let l := (algRun G g x sel).popped
  have hi : l.idxOf pw < l.length := List.idxOf_lt_length_of_mem hpw_pop
  have hj : l.idxOf v < l.length := List.idxOf_lt_length_of_mem hv_pop
  rcases lt_or_eq_of_le hidx_le with hlt | heq
  · have hpair := List.pairwise_iff_getElem.mp hinv.popped_sorted (l.idxOf pw) (l.idxOf v) hi hj hlt
    have hpw_get : l[l.idxOf pw] = pw := List.getElem_idxOf hi
    have hv_get : l[l.idxOf v] = v := List.getElem_idxOf hj
    change (algRun G g x sel).rad l[l.idxOf pw] ≤ (algRun G g x sel).rad l[l.idxOf v] at hpair
    rwa [hpw_get, hv_get] at hpair
  · have heq' : l.idxOf pw = l.idxOf v := heq
    have hpv_eq : pw = v := by
      calc
        pw = l[l.idxOf pw] := (List.getElem_idxOf hi).symm
        _ = l[l.idxOf v] := by simp only [heq']
        _ = v := List.getElem_idxOf hj
    rw [hpv_eq]

private lemma algRun_rad_le_walkReebCost (hG : G.Connected) (hsel : IsArgminSelector sel)
    {v : V} (p : G.Walk x v) :
    (algRun G g x sel).rad v ≤ ((walkReebCost g p : ℝ) : WithTop ℝ) := by
  have hrec : ∀ {u w : V} (q : G.Walk u w), x = u →
      (algRun G g x sel).rad w ≤ ((walkReebCost g q : ℝ) : WithTop ℝ) := by
    intro u w q
    refine SimpleGraph.Walk.concatRec
      (motive := fun u w (q : G.Walk u w) ↦ x = u →
        (algRun G g x sel).rad w ≤ ((walkReebCost g q : ℝ) : WithTop ℝ))
      (fun hu ↦ ?_) (fun {a b c} q' hadj ih hu ↦ ?_) q
    · rw [← hu, (algInv_algRun G g x hsel).1.rad_x, walkReebCost_nil]
    · subst hu
      by_cases hcx : c = x
      · have hradc : (algRun G g x sel).rad c = ((0 : ℝ) : WithTop ℝ) :=
          hcx ▸ (algInv_algRun G g x hsel).1.rad_x
        rw [hradc, WithTop.coe_le_coe]
        exact walkReebCost_nonneg g (q'.concat hadj)
      · obtain ⟨pc, hpc, hrad_le⟩ := algRun_adj_pred_rad_le G g x hG hsel hadj hcx
        have hspec := (algInv_algRun G g x hsel).1.pred_some_spec c pc hpc
        rw [hspec.2.2.2, walkReebCost_concat, WithTop.coe_max]
        exact max_le_max (le_trans hrad_le (ih rfl)) le_rfl
  exact hrec p rfl

/-- Exact correctness of the discrete Reeb radius algorithm: for every valid `argmin` selector
`sel` and every vertex `v : V`, `(algRun G g x sel).rad v` equals `graphReebRadius G g x v`. -/
theorem algRun_rad_eq_graphReebRadius (hG : G.Connected) (hsel : IsArgminSelector sel) (v : V) :
    (algRun G g x sel).rad v = ((graphReebRadius G g x v : ℝ) : WithTop ℝ) := by
  apply le_antisymm _ (graphReebRadius_le_algRun_rad G g x hG hsel v)
  obtain ⟨p, hp⟩ := exists_walk_walkReebCost_eq_graphReebRadius hG g x v
  rw [← hp]
  exact algRun_rad_le_walkReebCost G g x hG hsel p

/-- Specialization of `algRun_rad_eq_graphReebRadius` to `defaultArgminSelector`. -/
@[simp, grind =]
theorem algRun_default_rad_eq_graphReebRadius (hG : G.Connected) (v : V) :
    (algRun G g x defaultArgminSelector).rad v = ((graphReebRadius G g x v : ℝ) : WithTop ℝ) :=
  algRun_rad_eq_graphReebRadius G g x hG isArgminSelector_defaultArgminSelector v

/-- Exact inner-loop count: across the entire execution of `algRun` on a connected graph, the
number of neighbor checks equals `2 * G.edgeFinset.card`. -/
theorem algRun_neighborChecks_eq (hG : G.Connected) (hsel : IsArgminSelector sel) :
    (algRun G g x sel).neighborChecks = 2 * G.edgeFinset.card := by
  rw [(algInv_algRun G g x hsel).1.neighborChecks_eq]
  have hnodup := algRun_popped_nodup G g x hsel
  have htoFinset : (algRun G g x sel).popped.toFinset = Finset.univ := by
    ext v; simp [mem_algRun_popped G g x hG hsel v]
  rw [← List.sum_toFinset _ hnodup, htoFinset, G.sum_degrees_eq_twice_card_edges]

end Correctness

/-- Total operation cost of an algorithm trace `st`, charging `qCost` per priority-queue `argmin`
extraction and `nCost` per inner-loop neighbor check. -/
def algTotalCost (st : AlgState V) (qCost nCost : ℕ) : ℕ :=
  st.popped.length * qCost + st.neighborChecks * nCost

/-- Unfolding equation for `algTotalCost`. -/
theorem algTotalCost_def (st : AlgState V) (qCost nCost : ℕ) :
    algTotalCost st qCost nCost = st.popped.length * qCost + st.neighborChecks * nCost := by
  rfl

/-- Exact operation count of `algRun` on a connected graph in terms of `Fintype.card V` and
`G.edgeFinset.card`. -/
theorem algTotalCost_algRun [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    {sel : ∀ st : AlgState V, st.queue.Nonempty → V}
    (hG : G.Connected) (hsel : IsArgminSelector sel) (qCost nCost : ℕ) :
    algTotalCost (algRun G g x sel) qCost nCost =
      Fintype.card V * qCost + 2 * G.edgeFinset.card * nCost := by
  rw [algTotalCost, algRun_popped_length G g x hG hsel, algRun_neighborChecks_eq G g x hG hsel]

/-- Worst-case $O(|E| + |V| \log |V|)$ complexity bound for `algRun`: when each priority-queue
extraction costs `qCost ≤ cQueue * Nat.clog 2 (Fintype.card V + 1)` and each neighbor check costs
`nCost ≤ cStep`, the total operation count is bounded by
`max (2 * cStep) cQueue * (G.edgeFinset.card + Fintype.card V * Nat.clog 2 (Fintype.card V + 1))`.
-/
theorem algComplexity_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type v} [PseudoMetricSpace M] (g : V → M) (x : V)
    {sel : ∀ st : AlgState V, st.queue.Nonempty → V}
    (hG : G.Connected) (hsel : IsArgminSelector sel)
    {qCost nCost cQueue cStep : ℕ}
    (hq : qCost ≤ cQueue * Nat.clog 2 (Fintype.card V + 1))
    (hn : nCost ≤ cStep) :
    algTotalCost (algRun G g x sel) qCost nCost ≤
      max (2 * cStep) cQueue *
        (G.edgeFinset.card + Fintype.card V * Nat.clog 2 (Fintype.card V + 1)) := by
  rw [algTotalCost_algRun G g x hG hsel]
  set C := max (2 * cStep) cQueue
  have h1 : Fintype.card V * qCost ≤
      C * (Fintype.card V * Nat.clog 2 (Fintype.card V + 1)) := by
    calc
      Fintype.card V * qCost ≤
          Fintype.card V * (cQueue * Nat.clog 2 (Fintype.card V + 1)) :=
        Nat.mul_le_mul_left _ hq
      _ = cQueue * (Fintype.card V * Nat.clog 2 (Fintype.card V + 1)) := by ring
      _ ≤ C * (Fintype.card V * Nat.clog 2 (Fintype.card V + 1)) :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
  have h2 : 2 * G.edgeFinset.card * nCost ≤ C * G.edgeFinset.card := by
    calc
      2 * G.edgeFinset.card * nCost ≤ 2 * G.edgeFinset.card * cStep :=
        Nat.mul_le_mul_left _ hn
      _ = (2 * cStep) * G.edgeFinset.card := by ring
      _ ≤ C * G.edgeFinset.card := Nat.mul_le_mul_right _ (le_max_left _ _)
  linarith

end Algorithm

/-! ### Concrete Asymmetric Multi-Vertex Connected Graph Example -/

section Example

/-- Three-vertex path graph `0 — 1 — 2` on `Fin 3`. -/
def examplePathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization for `examplePathGraph3`. -/
@[simp, grind =]
theorem examplePathGraph3_adj_iff (i j : Fin 3) :
    examplePathGraph3.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rfl

/-- Decidability of adjacency in `examplePathGraph3`. -/
instance instDecidableRelExamplePathGraph3Adj : DecidableRel examplePathGraph3.Adj :=
  fun i j ↦ decidable_of_iff' _ (examplePathGraph3_adj_iff i j)

private lemma examplePathGraph3_adj_zero_one : examplePathGraph3.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
private lemma examplePathGraph3_adj_one_two : examplePathGraph3.Adj 1 2 :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- The three-vertex path graph `examplePathGraph3` is connected. -/
theorem examplePathGraph3_connected : examplePathGraph3.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun w ↦ ?_⟩
  fin_cases w
  · exact examplePathGraph3_adj_zero_one.symm.reachable
  · exact SimpleGraph.Reachable.refl 1
  · exact examplePathGraph3_adj_one_two.reachable

/-- Height function `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 1` on `Fin 3` witnessing asymmetry of
`graphReebRadius`. -/
def exampleHeight3 : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

/-- Exact Reeb radius from vertex `0` to vertex `2` on `(examplePathGraph3, exampleHeight3)`. -/
theorem graphReebRadius_example_zero_two :
    graphReebRadius examplePathGraph3 exampleHeight3 0 2 = 2 := by
  apply le_antisymm
  · let p02 : examplePathGraph3.Walk 0 2 :=
      (SimpleGraph.Walk.nil.concat examplePathGraph3_adj_zero_one).concat
        examplePathGraph3_adj_one_two
    refine le_trans (graphReebRadius_le_walkReebCost exampleHeight3 p02) ?_
    simp only [p02, walkReebCost_concat, walkReebCost_nil, exampleHeight3, Real.dist_eq]
    norm_num
  · rw [le_graphReebRadius_iff examplePathGraph3_connected]
    intro p
    cases p with
    | @cons _ u _ hadj q =>
      have hu1 : u = 1 := by
        rcases (examplePathGraph3_adj_iff 0 u).mp hadj with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rfl
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      subst hu1
      have hle := dist_le_walkReebCost_of_mem_support exampleHeight3 (u := 1)
        (SimpleGraph.Walk.cons hadj q) (by simp)
      have hd : dist (exampleHeight3 0) (exampleHeight3 1) = 2 := by
        simp only [exampleHeight3, Real.dist_eq]; norm_num
      linarith

/-- Exact Reeb radius from vertex `2` to vertex `0` on `(examplePathGraph3, exampleHeight3)`. -/
theorem graphReebRadius_example_two_zero :
    graphReebRadius examplePathGraph3 exampleHeight3 2 0 = 1 := by
  apply le_antisymm
  · let p20 : examplePathGraph3.Walk 2 0 :=
      (SimpleGraph.Walk.nil.concat examplePathGraph3_adj_one_two.symm).concat
        examplePathGraph3_adj_zero_one.symm
    refine le_trans (graphReebRadius_le_walkReebCost exampleHeight3 p20) ?_
    simp only [p20, walkReebCost_concat, walkReebCost_nil, exampleHeight3, Real.dist_eq]
    norm_num
  · have hle := dist_le_graphReebRadius examplePathGraph3_connected exampleHeight3 2 0
    have hd : dist (exampleHeight3 2) (exampleHeight3 0) = 1 := by
      simp only [exampleHeight3, Real.dist_eq]; norm_num
    linarith

/-- Concrete witness that `graphReebRadius` is asymmetric (`2 ≠ 1`). -/
theorem graphReebRadius_example_asymmetric :
    graphReebRadius examplePathGraph3 exampleHeight3 0 2 ≠
      graphReebRadius examplePathGraph3 exampleHeight3 2 0 := by
  rw [graphReebRadius_example_zero_two, graphReebRadius_example_two_zero]; norm_num

/-- Exact symmetrized Reeb distance between `[0]` and `[2]` in `GraphReebSpace`. -/
theorem dist_graphReebSpace_example :
    dist (graphReebQuotientMap examplePathGraph3 examplePathGraph3_connected exampleHeight3 0)
      (graphReebQuotientMap examplePathGraph3 examplePathGraph3_connected exampleHeight3 2) =
        4 := by
  rw [dist_graphReebQuotientMap, graphReebRadius_example_zero_two, graphReebRadius_example_two_zero]
  norm_num

/-- `algRun` on `examplePathGraph3` from root `0` outputs radius `2` at `2`, whereas from root `2`
it outputs radius `1` at `0`. -/
theorem algRun_example_asymmetric :
    (algRun examplePathGraph3 exampleHeight3 0 defaultArgminSelector).rad 2 =
        ((2 : ℝ) : WithTop ℝ) ∧
      (algRun examplePathGraph3 exampleHeight3 2 defaultArgminSelector).rad 0 =
        ((1 : ℝ) : WithTop ℝ) := by
  rw [algRun_default_rad_eq_graphReebRadius examplePathGraph3 exampleHeight3 0
      examplePathGraph3_connected 2,
    algRun_default_rad_eq_graphReebRadius examplePathGraph3 exampleHeight3 2
      examplePathGraph3_connected 0,
    graphReebRadius_example_zero_two, graphReebRadius_example_two_zero]
  exact ⟨rfl, rfl⟩

end Example

end Papers.arxiv_2312_01982
