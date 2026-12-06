module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2305_01570.Defs
public import Papers.arxiv_2305_01570.FlexImpliesAP

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Walk-Independence, Edge Cuts, Multi-Parameter Flexes, and the Main Theorem

This file formalizes Lemma 1.5, Proposition 1.6, Definition 1.7, and Theorem 1.8 of Grasegger and
Legerský's *Flexibility and rigidity of frameworks consisting of triangles and parallelograms*
(`arXiv:2305.01570v2`):

* `apClassEdges` and `lem_APclassesAreEdgeCuts` (Lemma 1.5): in a walk-independent connected
  framework, every two distinct vertices are separated by some angle-preserving class, and each
  angle-preserving class separates the endpoints of every edge in that class.
* `classPotential`, `multiParamFlex`, `classInfFlex`, and `prop_twoAPclassesImplyFlex`
  (Proposition 1.6): every walk-independent connected framework with at least two angle-preserving
  classes is both continuously and infinitesimally flexible; moreover, when `APClass G` is finite
  with cardinality $\ell \ge 2$, the multi-parameter family `multiParamFlex` parameterized by
  $\ell - 1$ angles produces pairwise non-congruent equivalent placements on a small neighborhood
  of $0$.
* `GraphCartesianProduct` and `IsNontrivialSubgraphOfBoxProd` (Definition 1.7): finite Cartesian
  products of graphs and non-trivial subgraphs thereof.
* `apQuotientGraph` and `thm_main` (Theorem 1.8): equivalence of continuous flexibility,
  infinitesimal flexibility (when 3-cycles are non-degenerate), and having at least two
  angle-preserving classes; and embedding into a Cartesian product of $\ell$ quotient graphs.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_01570

universe u

/-! ### Lemma 1.5: Angle-Preserving Classes Are Edge Cuts -/

section EdgeCuts

variable {V : Type*}

/-- The set of edges of $G$ belonging to angle-preserving class $r$. -/
@[nolint defsWithUnderscore]
def apClassEdges (G : SimpleGraph V) (r : APClass G) : Set (Sym2 V) :=
  {e | ∃ h : e ∈ G.edgeSet, apClassOf G ⟨e, h⟩ = r}

theorem apClassEdges_def (G : SimpleGraph V) (r : APClass G) :
    apClassEdges G r = {e | ∃ h : e ∈ G.edgeSet, apClassOf G ⟨e, h⟩ = r} := by rfl

theorem mem_apClassEdges_iff {G : SimpleGraph V} {r : APClass G} {u v : V} :
    s(u, v) ∈ apClassEdges G r ↔ ∃ h : G.Adj u v, apClassOfAdj G h = r := by
  rw [apClassEdges_def]
  change (∃ h : s(u, v) ∈ G.edgeSet, apClassOf G ⟨s(u, v), h⟩ = r) ↔ _
  simp only [SimpleGraph.mem_edgeSet, apClassOfAdj_def]

/-- A walk in $G \setminus r$ maps to a walk in $G$ whose walk sum over class $r$ vanishes. -/
private theorem walkClassSum_map_deleteEdges_eq_zero {G : SimpleGraph V}
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (r : APClass G) {u v : V}
    (W : (G.deleteEdges (apClassEdges G r)).Walk u v) :
    walkClassSum G ρ r (W.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le (apClassEdges G r)))) =
      0 := by
  induction W with
  | nil => simp
  | @cons a b c hab W ih =>
    have hab' := SimpleGraph.deleteEdges_adj.mp hab
    have hne : apClassOfAdj G hab'.1 ≠ r := by
      intro heq
      exact hab'.2 (mem_apClassEdges_iff.mpr ⟨hab'.1, heq⟩)
    rw [SimpleGraph.Walk.map_cons, walkClassSum_cons_of_ne G ρ hab'.1 hne, ih]

/-- In a walk-independent connected framework $(G, \rho)$, every two distinct vertices $u \neq v$
are separated by some angle-preserving class $r$ (i.e., $u$ and $v$ are not reachable in
$G \setminus r$). -/
theorem lem_APclassesAreEdgeCuts {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    {u v : V} (huv : u ≠ v) :
    ∃ r : APClass G, ¬(G.deleteEdges (apClassEdges G r)).Reachable u v := by
  rw [isWalkIndependent_def, isParallelogramPlacement_def, hasZeroAPWalkSum_def] at hwi
  obtain ⟨W⟩ := hconn u v
  have hsum : ∑ r ∈ walkAPClasses G W, walkClassSum G ρ r W = ρ v - ρ u :=
    sum_walkClassSum_eq_sub G ρ W (Finset.Subset.refl _)
  have hne_diff : ρ v - ρ u ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (hwi.1.1 h).symm)
  have hex : ∃ r ∈ walkAPClasses G W, walkClassSum G ρ r W ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ r ∈ walkAPClasses G W, walkClassSum G ρ r W = 0 :=
      Finset.sum_eq_zero hall
    exact hne_diff (hsum.symm.trans hzero)
  rcases hex with ⟨r, _, hr_ne⟩
  refine ⟨r, fun hreach ↦ ?_⟩
  obtain ⟨Wdel⟩ := hreach.symm
  let Wback : G.Walk v u :=
    Wdel.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le (apClassEdges G r)))
  have hback : walkClassSum G ρ r Wback = 0 := walkClassSum_map_deleteEdges_eq_zero ρ r Wdel
  have hclosed := hwi.2 r u (W.append Wback)
  rw [walkClassSum_append, hback, add_zero] at hclosed
  exact hr_ne hclosed

/-- In a walk-independent framework $(G, \rho)$, every angle-preserving class $r$ separates the
endpoints of every edge in $r$. -/
theorem lem_APclassSeparatesEndpoints {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    {u v : V} (huv : G.Adj u v) :
    ¬(G.deleteEdges (apClassEdges G (apClassOfAdj G huv))).Reachable u v := by
  rw [isWalkIndependent_def, isParallelogramPlacement_def, hasZeroAPWalkSum_def] at hwi
  intro hreach
  obtain ⟨Wdel⟩ := hreach.symm
  let r := apClassOfAdj G huv
  let Wback : G.Walk v u :=
    Wdel.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le (apClassEdges G r)))
  have hback : walkClassSum G ρ r Wback = 0 := walkClassSum_map_deleteEdges_eq_zero ρ r Wdel
  have hclosed := hwi.2 r u (SimpleGraph.Walk.cons huv Wback)
  rw [walkClassSum_cons_of_eq G ρ huv rfl, hback, add_zero] at hclosed
  exact G.ne_of_adj huv (hwi.1.1 (sub_eq_zero.mp hclosed).symm)

end EdgeCuts

/-! ### Proposition 1.6: Two AP-Classes Imply Flexibility -/

section TwoAPClassesImplyFlex

variable {V : Type*}

/-- The class potential $\rho_r(v) = \sum_{(w_1, w_2) \in W \cap r} (\rho(w_2) - \rho(w_1))$
computed along any walk $W$ from basepoint $u_0$ to $v$. By walk-independence, this is
independent of the choice of $W$. -/
@[nolint defsWithUnderscore]
noncomputable def classPotential (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (hconn : G.Connected) (u₀ : V) (r : APClass G) (v : V) : EuclideanSpace ℝ (Fin 2) :=
  walkClassSum G ρ r (hconn u₀ v).some

theorem classPotential_eq_walkClassSum {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) (r : APClass G) {v : V} (W : G.Walk u₀ v) :
    classPotential G ρ hconn u₀ r v = walkClassSum G ρ r W := by
  rw [isWalkIndependent_def, hasZeroAPWalkSum_iff_walk_indep] at hwi
  exact hwi.2 r u₀ v (hconn u₀ v).some W

@[simp] theorem classPotential_self {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) (r : APClass G) :
    classPotential G ρ hconn u₀ r u₀ = 0 := by
  rw [classPotential_eq_walkClassSum hconn hwi u₀ r SimpleGraph.Walk.nil, walkClassSum_nil]

/-- Difference of `classPotential` along an edge belonging to class $r$. -/
theorem classPotential_sub_of_eq {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) {r : APClass G} {u v : V} (huv : G.Adj u v) (hr : apClassOfAdj G huv = r) :
    classPotential G ρ hconn u₀ r v - classPotential G ρ hconn u₀ r u = ρ v - ρ u := by
  obtain ⟨W⟩ := hconn u₀ u
  rw [classPotential_eq_walkClassSum hconn hwi u₀ r (W.append (SimpleGraph.Walk.cons huv .nil)),
    classPotential_eq_walkClassSum hconn hwi u₀ r W, walkClassSum_append,
    walkClassSum_cons_of_eq G ρ huv hr, walkClassSum_nil, add_zero, add_sub_cancel_left]

/-- Difference of `classPotential` along an edge not belonging to class $r$ is zero. -/
theorem classPotential_sub_of_ne {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) {r : APClass G} {u v : V} (huv : G.Adj u v) (hr : apClassOfAdj G huv ≠ r) :
    classPotential G ρ hconn u₀ r v - classPotential G ρ hconn u₀ r u = 0 := by
  obtain ⟨W⟩ := hconn u₀ u
  rw [classPotential_eq_walkClassSum hconn hwi u₀ r (W.append (SimpleGraph.Walk.cons huv .nil)),
    classPotential_eq_walkClassSum hconn hwi u₀ r W, walkClassSum_append,
    walkClassSum_cons_of_ne G ρ huv hr, walkClassSum_nil, add_zero, sub_self]

/-- For each vertex $v$, `classPotential` vanishes outside the finite set of classes met by a walk
from $u_0$ to $v$. -/
theorem classPotential_eq_zero_of_notMem {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) {v : V} (W : G.Walk u₀ v) {r : APClass G} (hr : r ∉ walkAPClasses G W) :
    classPotential G ρ hconn u₀ r v = 0 := by
  rw [classPotential_eq_walkClassSum hconn hwi u₀ r W]
  exact walkClassSum_eq_zero_of_notMem G ρ W hr

/-- Multi-parameter placement $\rho_{\mathbf{t}}(v) = \rho(u_0) + \sum_r \Theta(t_r)\,\rho_r(v)$
defined via the finite set `walkAPClasses G (hconn u₀ v).some` (valid for both finite and infinite
sets of angle-preserving classes). -/
@[nolint defsWithUnderscore]
noncomputable def multiParamFlex (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (hconn : G.Connected) (u₀ : V) (t : APClass G → ℝ) (v : V) : EuclideanSpace ℝ (Fin 2) :=
  ρ u₀ + ∑ r ∈ walkAPClasses G (hconn u₀ v).some, rot2D (t r) (classPotential G ρ hconn u₀ r v)

/-- `multiParamFlex` agrees with summing over any finite set `s` containing `walkAPClasses G W`
for any walk `W : G.Walk u₀ v`. -/
theorem multiParamFlex_eq_sum {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) (t : APClass G → ℝ) {v : V} {s : Finset (APClass G)}
    (hs : ∀ r : APClass G, classPotential G ρ hconn u₀ r v ≠ 0 → r ∈ s) :
    multiParamFlex G ρ hconn u₀ t v =
      ρ u₀ + ∑ r ∈ s, rot2D (t r) (classPotential G ρ hconn u₀ r v) := by
  classical
  let s₀ := walkAPClasses G (hconn u₀ v).some
  have h1 : ∑ r ∈ s₀, rot2D (t r) (classPotential G ρ hconn u₀ r v) =
      ∑ r ∈ s₀ ∪ s, rot2D (t r) (classPotential G ρ hconn u₀ r v) := by
    refine Finset.sum_subset Finset.subset_union_left (fun r _ hr ↦ ?_)
    have h0 : classPotential G ρ hconn u₀ r v = 0 :=
      classPotential_eq_zero_of_notMem hconn hwi u₀ (hconn u₀ v).some hr
    rw [h0, map_zero]
  have h2 : ∑ r ∈ s, rot2D (t r) (classPotential G ρ hconn u₀ r v) =
      ∑ r ∈ s₀ ∪ s, rot2D (t r) (classPotential G ρ hconn u₀ r v) := by
    refine Finset.sum_subset Finset.subset_union_right (fun r _ hr ↦ ?_)
    have h0 : classPotential G ρ hconn u₀ r v = 0 := by
      by_contra hne
      exact hr (hs r hne)
    rw [h0, map_zero]
  rw [multiParamFlex, h1, ← h2]

/-- At parameter $\mathbf{t} = 0$, `multiParamFlex` recovers $\rho$. -/
@[simp] theorem multiParamFlex_zero {G : SimpleGraph V} (hconn : G.Connected)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (u₀ : V) :
    multiParamFlex G ρ hconn u₀ 0 = ρ := by
  ext v : 1
  simp only [multiParamFlex, Pi.zero_apply, rot2D_zero]
  have hsum : ∑ r ∈ walkAPClasses G (hconn u₀ v).some, classPotential G ρ hconn u₀ r v =
      ρ v - ρ u₀ := by
    have heq : ∀ r ∈ walkAPClasses G (hconn u₀ v).some,
        classPotential G ρ hconn u₀ r v = walkClassSum G ρ r (hconn u₀ v).some := fun r _ ↦ rfl
    rw [Finset.sum_congr rfl heq]
    exact sum_walkClassSum_eq_sub G ρ (hconn u₀ v).some (Finset.Subset.refl _)
  rw [hsum, add_sub_cancel]

/-- Along any edge $uv$ of class $r_j$, the displaced edge vector under `multiParamFlex` is simply
$\Theta(t_{r_j})(\rho(v) - \rho(u))$. -/
theorem multiParamFlex_sub_of_adj {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) (t : APClass G → ℝ) {u v : V} (huv : G.Adj u v) :
    multiParamFlex G ρ hconn u₀ t v - multiParamFlex G ρ hconn u₀ t u =
      rot2D (t (apClassOfAdj G huv)) (ρ v - ρ u) := by
  classical
  let s : Finset (APClass G) :=
    insert (apClassOfAdj G huv)
      (walkAPClasses G (hconn u₀ u).some ∪ walkAPClasses G (hconn u₀ v).some)
  have hu : multiParamFlex G ρ hconn u₀ t u =
      ρ u₀ + ∑ r ∈ s, rot2D (t r) (classPotential G ρ hconn u₀ r u) := by
    apply multiParamFlex_eq_sum hconn hwi u₀ t
    intro r hr
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    by_contra hnot
    exact hr (classPotential_eq_zero_of_notMem hconn hwi u₀ (hconn u₀ u).some hnot)
  have hv : multiParamFlex G ρ hconn u₀ t v =
      ρ u₀ + ∑ r ∈ s, rot2D (t r) (classPotential G ρ hconn u₀ r v) := by
    apply multiParamFlex_eq_sum hconn hwi u₀ t
    intro r hr
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    by_contra hnot
    exact hr (classPotential_eq_zero_of_notMem hconn hwi u₀ (hconn u₀ v).some hnot)
  rw [hv, hu, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ r ∈ s,
      rot2D (t r) (classPotential G ρ hconn u₀ r v) -
        rot2D (t r) (classPotential G ρ hconn u₀ r u) =
      rot2D (t r) (classPotential G ρ hconn u₀ r v - classPotential G ρ hconn u₀ r u) :=
    fun r _ ↦ (map_sub (rot2D (t r)) _ _).symm
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_eq_single (apClassOfAdj G huv)]
  · rw [classPotential_sub_of_eq hconn hwi u₀ huv rfl]
  · intro r _ hr
    rw [classPotential_sub_of_ne hconn hwi u₀ huv hr.symm, map_zero]
  · intro hnot
    exact (hnot (Finset.mem_insert_self _ _)).elim

/-- Every parameter choice $\mathbf{t}$ yields a placement equivalent to $(G, \rho)$. -/
theorem multiParamFlex_equivalent {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) (t : APClass G → ℝ) :
    EuclideanGeometry.AreFrameworkEquivalent G ρ (multiParamFlex G ρ hconn u₀ t) := by
  intro u v huv
  have hsub := multiParamFlex_sub_of_adj hconn hwi u₀ t huv.symm
  rw [hsub, (rot2D _).norm_map]

/-- Every parameter choice $\mathbf{t}$ yields a valid placement of $G$ (adjacent vertices remain
distinct). -/
theorem multiParamFlex_isPlacement {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) (t : APClass G → ℝ) :
    IsPlacement G (multiParamFlex G ρ hconn u₀ t) := by
  rw [isPlacement_def]
  intro u v huv hEq
  have hnorm := multiParamFlex_equivalent hconn hwi u₀ t huv
  rw [hEq, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at hnorm
  rw [isWalkIndependent_def, isParallelogramPlacement_def] at hwi
  exact G.ne_of_adj huv (hwi.1.1 hnorm)

/-- Continuity of `multiParamFlex` in the parameter vector
$\mathbf{t} : \mathrm{APClass}(G) \to \mathbb{R}$ (product topology on domain and codomain). -/
theorem continuous_multiParamFlex {G : SimpleGraph V} (hconn : G.Connected)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (u₀ : V) :
    Continuous (fun t : APClass G → ℝ ↦ multiParamFlex G ρ hconn u₀ t) := by
  classical
  rw [continuous_pi_iff]
  intro v
  simp only [multiParamFlex]
  refine continuous_const.add ?_
  induction walkAPClasses G (hconn u₀ v).some using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert r s hr ih =>
    simp only [Finset.sum_insert hr]
    exact continuous_add.comp
      (((continuous_rot2D_apply (classPotential G ρ hconn u₀ r v)).comp
        (continuous_apply r)).prodMk ih)

/-- For any two nonzero vectors $v_0, v_1 \in \mathbb{R}^2$, rotating $v_1$ by any sufficiently
small nonzero angle $\theta$ strictly changes $\langle v_0, \Theta(\theta)\,v_1 \rangle$. -/
private theorem inner_rot2D_ne_self_of_small {v₀ v₁ : EuclideanSpace ℝ (Fin 2)}
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ θ : ℝ, |θ| < δ → θ ≠ 0 →
      ⟪v₀, rot2D θ v₁⟫_ℝ ≠ ⟪v₀, v₁⟫_ℝ := by
  have hinner_rot : ∀ θ : ℝ,
      ⟪v₀, rot2D θ v₁⟫_ℝ - ⟪v₀, v₁⟫_ℝ =
        (Real.cos θ - 1) * ⟪v₀, v₁⟫_ℝ - Real.sin θ * det2 v₀ v₁ := by
    intro θ
    rw [rot2D_eq_cos_smul_add_sin_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_planarRotationMotion_right]
    ring
  by_cases hdet : det2 v₀ v₁ = 0
  · -- Collinear nonzero vectors: `⟪v₀, v₁⟫ ≠ 0`, and `cos θ ≠ 1` for `0 < |θ| < π`.
    have hin_ne : ⟪v₀, v₁⟫_ℝ ≠ 0 := by
      rcases (det2_eq_zero_iff_exists_smul hv₁).mp hdet with ⟨c, rfl⟩
      have hc : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hv₀; exact hv₀ rfl
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_ne_zero hc (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₁))
    refine ⟨Real.pi, Real.pi_pos, fun θ hθ_lt hθ_ne hEq ↦ ?_⟩
    have hsub := hinner_rot θ
    rw [hEq, sub_self, hdet, mul_zero, sub_zero] at hsub
    have hcos1 : Real.cos θ = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub.symm).resolve_right hin_ne)
    have hcos_lt : Real.cos θ < 1 := by
      have habs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
      have h0 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨habs_pos.le, hθ_lt.le⟩ habs_pos
      rw [Real.cos_abs, Real.cos_zero] at h0
      exact h0
    linarith
  · -- Non-collinear vectors: `|det2 v₀ v₁| > 0`.
    let M : ℝ := |⟪v₀, v₁⟫_ℝ| + 1
    have hM_pos : 0 < M := by positivity
    have hdet_pos : 0 < |det2 v₀ v₁| := abs_pos.mpr hdet
    let δ : ℝ := min (Real.pi / 2) (|det2 v₀ v₁| / (2 * M))
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hdet_pos (by positivity))
    refine ⟨δ, hδ_pos, fun θ hθ_lt hθ_ne hEq ↦ ?_⟩
    have hsub := hinner_rot θ
    rw [hEq, sub_self] at hsub
    have hθ_pi2 : |θ| < Real.pi / 2 := lt_of_lt_of_le hθ_lt (min_le_left _ _)
    have hθ_bound : |θ| < |det2 v₀ v₁| / (2 * M) := lt_of_lt_of_le hθ_lt (min_le_right _ _)
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_lt.mp hθ_pi2).1],
        by linarith [(abs_lt.mp hθ_pi2).2]⟩
    have hsin_ne : Real.sin θ ≠ 0 := by
      have habs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
      have hsin_abs_pos : 0 < Real.sin |θ| :=
        Real.sin_pos_of_pos_of_lt_pi habs_pos (by linarith [Real.pi_pos])
      intro h0
      rcases le_or_gt 0 θ with hge | hlt
      · rw [abs_of_nonneg hge] at hsin_abs_pos; linarith
      · rw [abs_of_neg hlt, Real.sin_neg] at hsin_abs_pos; linarith
    have hsin_pos : 0 < |Real.sin θ| := abs_pos.mpr hsin_ne
    have hsin_le : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
    -- From `(cos θ - 1) * ⟪v₀, v₁⟫ = sin θ * det2 v₀ v₁` and `1 - cos θ ≤ sin²θ`:
    have h1mcos : |Real.cos θ - 1| ≤ |Real.sin θ| ^ 2 := by
      have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      rw [abs_of_nonpos (sub_nonpos.mpr hcos_le1), neg_sub, sq_abs]
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hEq_abs : |Real.sin θ| * |det2 v₀ v₁| = |Real.cos θ - 1| * |⟪v₀, v₁⟫_ℝ| := by
      have h : Real.sin θ * det2 v₀ v₁ = (Real.cos θ - 1) * ⟪v₀, v₁⟫_ℝ := by linarith
      simpa only [abs_mul] using congrArg abs h
    have hlt_strict : |Real.cos θ - 1| * |⟪v₀, v₁⟫_ℝ| < |Real.sin θ| * |det2 v₀ v₁| := by
      have h1 : |Real.cos θ - 1| * |⟪v₀, v₁⟫_ℝ| ≤ |Real.sin θ| ^ 2 * M := by
        have hleM : |⟪v₀, v₁⟫_ℝ| ≤ M := by simp only [M]; linarith
        exact mul_le_mul h1mcos hleM (abs_nonneg _) (sq_nonneg _)
      have h2 : |Real.sin θ| * M < |det2 v₀ v₁| := by
        have h3 : |θ| * (2 * M) < |det2 v₀ v₁| := (lt_div_iff₀ (by positivity)).mp hθ_bound
        nlinarith
      calc |Real.cos θ - 1| * |⟪v₀, v₁⟫_ℝ|
          ≤ |Real.sin θ| ^ 2 * M := h1
        _ = |Real.sin θ| * (|Real.sin θ| * M) := by ring
        _ < |Real.sin θ| * |det2 v₀ v₁| := mul_lt_mul_of_pos_left h2 hsin_pos
    linarith

/-- Helper: congruence of two configurations preserves inner products of arbitrary pairs of vertex
differences `⟪p a - p b, p c - p d⟫`. -/
private theorem inner_sub_eq_of_areFrameworkCongruent {p q : V → EuclideanSpace ℝ (Fin 2)}
    (hcong : EuclideanGeometry.AreFrameworkCongruent p q) (a b c d : V) :
    ⟪p a - p b, p c - p d⟫_ℝ = ⟪q a - q b, q c - q d⟫_ℝ := by
  have hpol := (EuclideanGeometry.areFrameworkCongruent_iff_inner_sub_eq b).mp hcong
  have hsplit1 : p c - p d = (p c - p b) - (p d - p b) := by abel
  have hsplit2 : q c - q d = (q c - q b) - (q d - q b) := by abel
  rw [hsplit1, hsplit2, inner_sub_right (p a - p b) (p c - p b),
    inner_sub_right (q a - q b) (q c - q b), hpol a c, hpol a d]

/-- **Single-parameter flex from two distinct AP-classes**: rotating a single class $r_1$ relative
to $r_0 \neq r_1$ produces a non-trivial continuous flex of $(G, \rho)$. -/
theorem prop_twoAPclassesImplyFlex {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (hnt : Nontrivial (APClass G)) :
    IsFlexible G ρ := by
  classical
  rcases hnt with ⟨⟨r₀, r₁, hrne⟩⟩
  obtain ⟨e₀, he₀⟩ := apClassOf_surjective G r₀
  obtain ⟨e₁, he₁⟩ := apClassOf_surjective G r₁
  rcases e₀ with ⟨e₀_val, he₀_mem⟩
  rcases e₁ with ⟨e₁_val, he₁_mem⟩
  induction e₀_val using Sym2.ind with
  | _ a₀ b₀ =>
    induction e₁_val using Sym2.ind with
    | _ a₁ b₁ =>
      have hadj₀ : G.Adj a₀ b₀ := G.mem_edgeSet.mp he₀_mem
      have hadj₁ : G.Adj a₁ b₁ := G.mem_edgeSet.mp he₁_mem
      have hr₀ : apClassOfAdj G hadj₀ = r₀ := by rw [apClassOfAdj_def]; exact he₀
      have hr₁ : apClassOfAdj G hadj₁ = r₁ := by rw [apClassOfAdj_def]; exact he₁
      have hv₀ : ρ b₀ - ρ a₀ ≠ 0 := by
        rw [isWalkIndependent_def, isParallelogramPlacement_def] at hwi
        exact sub_ne_zero.mpr (fun h ↦ G.ne_of_adj hadj₀ (hwi.1.1 h).symm)
      have hv₁ : ρ b₁ - ρ a₁ ≠ 0 := by
        rw [isWalkIndependent_def, isParallelogramPlacement_def] at hwi
        exact sub_ne_zero.mpr (fun h ↦ G.ne_of_adj hadj₁ (hwi.1.1 h).symm)
      rcases inner_rot2D_ne_self_of_small hv₀ hv₁ with ⟨δ, hδ_pos, hδ⟩
      let param : ℝ → APClass G → ℝ := fun s r ↦ if r = r₁ then s else 0
      let f : ContinuousFlex G ρ :=
        { ε := δ
          ε_pos := hδ_pos
          path := fun s ↦ multiParamFlex G ρ hconn a₀ (param s)
          continuousOn_path := by
            refine ((continuous_multiParamFlex hconn ρ a₀).comp ?_).continuousOn
            rw [continuous_pi_iff]
            intro r
            by_cases hr : r = r₁
            · simp only [param, hr, ↓reduceIte]; exact continuous_id
            · simp only [param, hr, ↓reduceIte]; exact continuous_const
          path_zero := by
            have h0 : param 0 = 0 := by ext r; simp [param]
            rw [h0, multiParamFlex_zero hconn ρ a₀]
          isPlacement := fun s _ ↦ multiParamFlex_isPlacement hconn hwi a₀ (param s)
          equivalent := fun s _ ↦ multiParamFlex_equivalent hconn hwi a₀ (param s) }
      rw [isFlexible_def]
      refine ⟨f, ?_⟩
      rw [ContinuousFlex.isNontrivial_def]
      intro s hs hcong
      have hin := inner_sub_eq_of_areFrameworkCongruent hcong b₀ a₀ b₁ a₁
      have h0 : f.path s b₀ - f.path s a₀ = ρ b₀ - ρ a₀ := by
        change multiParamFlex G ρ hconn a₀ (param s) b₀ -
            multiParamFlex G ρ hconn a₀ (param s) a₀ = ρ b₀ - ρ a₀
        rw [multiParamFlex_sub_of_adj hconn hwi a₀ (param s) hadj₀, hr₀]
        simp only [param, hrne, ↓reduceIte, rot2D_zero]
      have h1 : f.path s b₁ - f.path s a₁ = rot2D s (ρ b₁ - ρ a₁) := by
        change multiParamFlex G ρ hconn a₀ (param s) b₁ -
            multiParamFlex G ρ hconn a₀ (param s) a₁ = rot2D s (ρ b₁ - ρ a₁)
        rw [multiParamFlex_sub_of_adj hconn hwi a₀ (param s) hadj₁, hr₁]
        simp only [param, ↓reduceIte]
      rw [h0, h1] at hin
      exact hδ s (by rw [abs_of_pos hs.1]; exact hs.2) hs.1.ne' hin.symm

/-- For any two nonzero vectors $v_0, v_1 \in \mathbb{R}^2$, there exists $\delta > 0$ such that
the map $\theta \mapsto \langle v_0, \Theta(\theta)\,v_1 \rangle$ is injective on $[0, \delta)$. -/
private theorem exists_injOn_inner_rot2D_Ico {v₀ v₁ : EuclideanSpace ℝ (Fin 2)}
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) :
    ∃ δ > (0 : ℝ), Set.InjOn (fun θ : ℝ ↦ ⟪v₀, rot2D θ v₁⟫_ℝ) (Set.Ico 0 δ) := by
  have hinner_rot : ∀ θ : ℝ,
      ⟪v₀, rot2D θ v₁⟫_ℝ = Real.cos θ * ⟪v₀, v₁⟫_ℝ - Real.sin θ * det2 v₀ v₁ := by
    intro θ
    rw [rot2D_eq_cos_smul_add_sin_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_planarRotationMotion_right]
    ring
  have hdiff : ∀ θ₁ θ₂ : ℝ,
      ⟪v₀, rot2D θ₂ v₁⟫_ℝ - ⟪v₀, rot2D θ₁ v₁⟫_ℝ =
        -2 * Real.sin ((θ₂ - θ₁) / 2) *
          (Real.sin ((θ₁ + θ₂) / 2) * ⟪v₀, v₁⟫_ℝ + Real.cos ((θ₁ + θ₂) / 2) * det2 v₀ v₁) := by
    intro θ₁ θ₂
    rw [hinner_rot θ₂, hinner_rot θ₁]
    have hcos : Real.cos θ₂ - Real.cos θ₁ =
        -2 * Real.sin ((θ₂ + θ₁) / 2) * Real.sin ((θ₂ - θ₁) / 2) := by
      have h1 := Real.cos_add ((θ₁ + θ₂) / 2) ((θ₂ - θ₁) / 2)
      have h2 := Real.cos_sub ((θ₁ + θ₂) / 2) ((θ₂ - θ₁) / 2)
      have ha : (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 = θ₂ := by ring
      have hb : (θ₁ + θ₂) / 2 - (θ₂ - θ₁) / 2 = θ₁ := by ring
      rw [ha] at h1
      rw [hb] at h2
      have hc : (θ₂ + θ₁) / 2 = (θ₁ + θ₂) / 2 := by ring
      rw [hc]
      linarith
    have hsin : Real.sin θ₂ - Real.sin θ₁ =
        2 * Real.cos ((θ₁ + θ₂) / 2) * Real.sin ((θ₂ - θ₁) / 2) := by
      have h1 := Real.sin_add ((θ₁ + θ₂) / 2) ((θ₂ - θ₁) / 2)
      have h2 := Real.sin_sub ((θ₁ + θ₂) / 2) ((θ₂ - θ₁) / 2)
      have ha : (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 = θ₂ := by ring
      have hb : (θ₁ + θ₂) / 2 - (θ₂ - θ₁) / 2 = θ₁ := by ring
      rw [ha] at h1
      rw [hb] at h2
      linarith
    have hc : (θ₂ + θ₁) / 2 = (θ₁ + θ₂) / 2 := by ring
    rw [hc] at hcos
    linear_combination hcos * ⟪v₀, v₁⟫_ℝ - hsin * det2 v₀ v₁
  by_cases hdet : det2 v₀ v₁ = 0
  · have hin_ne : ⟪v₀, v₁⟫_ℝ ≠ 0 := by
      rcases (det2_eq_zero_iff_exists_smul hv₁).mp hdet with ⟨c, rfl⟩
      have hc : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hv₀; exact hv₀ rfl
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_ne_zero hc (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₁))
    refine ⟨Real.pi, Real.pi_pos, fun θ₁ h₁ θ₂ h₂ hEq ↦ ?_⟩
    have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
      have hsub := hinner_rot θ₁
      have hsub2 := hinner_rot θ₂
      rw [hdet, mul_zero, sub_zero] at hsub hsub2
      have hmul : (Real.cos θ₁ - Real.cos θ₂) * ⟪v₀, v₁⟫_ℝ = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hin_ne)
    exact Real.injOn_cos ⟨h₁.1, h₁.2.le⟩ ⟨h₂.1, h₂.2.le⟩ hcos_eq
  · let M : ℝ := |⟪v₀, v₁⟫_ℝ| + 1
    have hdet_pos : 0 < |det2 v₀ v₁| := abs_pos.mpr hdet
    let δ : ℝ := min (Real.pi / 4) (|det2 v₀ v₁| / (2 * M))
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hdet_pos (by positivity))
    refine ⟨δ, hδ_pos, fun θ₁ h₁ θ₂ h₂ hEq ↦ ?_⟩
    by_contra hne
    have hd := hdiff θ₁ θ₂
    dsimp only at hEq
    rw [hEq, sub_self] at hd
    have hmid_pos : 0 ≤ (θ₁ + θ₂) / 2 := by linarith [h₁.1, h₂.1]
    have hmid_lt : (θ₁ + θ₂) / 2 < δ := by linarith [h₁.2, h₂.2]
    have hmid_pi4 : (θ₁ + θ₂) / 2 < Real.pi / 4 := lt_of_lt_of_le hmid_lt (min_le_left _ _)
    have hmid_bd : (θ₁ + θ₂) / 2 < |det2 v₀ v₁| / (2 * M) :=
      lt_of_lt_of_le hmid_lt (min_le_right _ _)
    have hsin_ne : Real.sin ((θ₂ - θ₁) / 2) ≠ 0 := by
      have habs_pos : 0 < |(θ₂ - θ₁) / 2| := abs_pos.mpr (by
        intro h0; exact hne (by linarith))
      have habs_lt : |(θ₂ - θ₁) / 2| < Real.pi := by
        have h1' : θ₁ < Real.pi / 4 := lt_of_lt_of_le h₁.2 (min_le_left _ _)
        have h2' : θ₂ < Real.pi / 4 := lt_of_lt_of_le h₂.2 (min_le_left _ _)
        rw [abs_lt]; constructor <;> linarith [h₁.1, h₂.1, Real.pi_pos]
      have hpos := Real.sin_pos_of_pos_of_lt_pi habs_pos habs_lt
      intro h0
      rcases le_or_gt 0 ((θ₂ - θ₁) / 2) with hge | hlt
      · rw [abs_of_nonneg hge] at hpos; linarith
      · rw [abs_of_neg hlt, Real.sin_neg] at hpos; linarith
    have hfac_zero : Real.sin ((θ₁ + θ₂) / 2) * ⟪v₀, v₁⟫_ℝ +
        Real.cos ((θ₁ + θ₂) / 2) * det2 v₀ v₁ = 0 := by
      have hmul : (-2 * Real.sin ((θ₂ - θ₁) / 2)) *
          (Real.sin ((θ₁ + θ₂) / 2) * ⟪v₀, v₁⟫_ℝ + Real.cos ((θ₁ + θ₂) / 2) * det2 v₀ v₁) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hsin_ne)
    -- Bound: `|sin mid * ⟪v₀, v₁⟫| < |det2| / 2 < cos(π/4) * |det2| ≤ |cos mid * det2|`.
    have hsin_mid_le : |Real.sin ((θ₁ + θ₂) / 2)| ≤ (θ₁ + θ₂) / 2 := by
      have h := Real.abs_sin_le_abs (x := (θ₁ + θ₂) / 2)
      rwa [abs_of_nonneg hmid_pos] at h
    have hcos_mid_ge : (1 : ℝ) / 2 ≤ Real.cos ((θ₁ + θ₂) / 2) := by
      have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
      have hle : (θ₁ + θ₂) / 2 ≤ Real.pi / 3 := by linarith [Real.pi_pos]
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨hmid_pos, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
      linarith
    have hEq_abs : |Real.cos ((θ₁ + θ₂) / 2)| * |det2 v₀ v₁| =
        |Real.sin ((θ₁ + θ₂) / 2)| * |⟪v₀, v₁⟫_ℝ| := by
      have h : Real.cos ((θ₁ + θ₂) / 2) * det2 v₀ v₁ =
          -(Real.sin ((θ₁ + θ₂) / 2) * ⟪v₀, v₁⟫_ℝ) := by linarith
      have h2 := congrArg abs h
      simpa only [abs_mul, abs_neg] using h2
    have h1_lt : |Real.sin ((θ₁ + θ₂) / 2)| * |⟪v₀, v₁⟫_ℝ| < |det2 v₀ v₁| / 2 := by
      have hM : |⟪v₀, v₁⟫_ℝ| ≤ M := by simp only [M]; linarith
      have hA : |Real.sin ((θ₁ + θ₂) / 2)| * |⟪v₀, v₁⟫_ℝ| ≤ ((θ₁ + θ₂) / 2) * M :=
        mul_le_mul hsin_mid_le hM (abs_nonneg _) hmid_pos
      have hB : ((θ₁ + θ₂) / 2) * M < |det2 v₀ v₁| / 2 := by
        have h3 : ((θ₁ + θ₂) / 2) * (2 * M) < |det2 v₀ v₁| :=
          (lt_div_iff₀ (by positivity)).mp hmid_bd
        linarith
      linarith
    have h2_ge : |det2 v₀ v₁| / 2 ≤ |Real.cos ((θ₁ + θ₂) / 2)| * |det2 v₀ v₁| := by
      have hcos_abs : |Real.cos ((θ₁ + θ₂) / 2)| = Real.cos ((θ₁ + θ₂) / 2) :=
        abs_of_nonneg (by linarith)
      rw [hcos_abs]
      nlinarith
    linarith

/-- Multi-parameter independence of `multiParamFlex`: if `APClass G` is finite and base class
$r_0 \in \mathrm{APClass}(G)$ is fixed ($t_{r_0} = 0$), there exists $\delta > 0$ such that
distinct parameter vectors $\mathbf{t} \neq \mathbf{t}'$ in
$\{t \mid t_{r_0} = 0 \land \forall r,\, t_r \in [0, \delta)\}$ yield pairwise non-congruent
equivalent placements `multiParamFlex G ρ hconn u₀ t` and `multiParamFlex G ρ hconn u₀ t'`.
This formalizes the $\ell - 1$ independent continuous flex parameters when
$\ell = |\mathrm{APClass}(G)| \ge 2$. -/
theorem prop_twoAPclassesImplyFlex_independent_params {G : SimpleGraph V}
    (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hwi : IsWalkIndependent G ρ) (u₀ : V) (r₀ : APClass G) [Finite (APClass G)] :
    ∃ δ > (0 : ℝ), ∀ t t' : APClass G → ℝ,
      t r₀ = 0 → t' r₀ = 0 →
      (∀ r, t r ∈ Set.Ico 0 δ) → (∀ r, t' r ∈ Set.Ico 0 δ) →
      t ≠ t' →
      ¬EuclideanGeometry.AreFrameworkCongruent
        (multiParamFlex G ρ hconn u₀ t) (multiParamFlex G ρ hconn u₀ t') := by
  classical
  have : Fintype (APClass G) := Fintype.ofFinite (APClass G)
  have hrep : ∀ r : APClass G, ∃ p : V × V, ∃ h : G.Adj p.1 p.2, apClassOfAdj G h = r := by
    intro r
    obtain ⟨⟨e, he⟩, hr⟩ := apClassOf_surjective G r
    induction e using Sym2.ind with
    | _ a b => exact ⟨(a, b), G.mem_edgeSet.mp he, by rw [apClassOfAdj_def]; exact hr⟩
  choose rep rep_adj rep_class using hrep
  have hvec_ne : ∀ r : APClass G, ρ (rep r).2 - ρ (rep r).1 ≠ 0 := by
    intro r
    rw [isWalkIndependent_def, isParallelogramPlacement_def] at hwi
    exact sub_ne_zero.mpr (fun h ↦ G.ne_of_adj (rep_adj r) (hwi.1.1 h).symm)
  have hinj_each : ∀ r : APClass G, ∃ δ > (0 : ℝ),
      Set.InjOn (fun θ : ℝ ↦ ⟪ρ (rep r₀).2 - ρ (rep r₀).1,
        rot2D θ (ρ (rep r).2 - ρ (rep r).1)⟫_ℝ) (Set.Ico 0 δ) :=
    fun r ↦ exists_injOn_inner_rot2D_Ico (hvec_ne r₀) (hvec_ne r)
  choose δ_r hδ_pos hinj_r using hinj_each
  have hne : (Finset.univ : Finset (APClass G)).Nonempty := ⟨r₀, Finset.mem_univ r₀⟩
  refine ⟨Finset.univ.inf' hne δ_r, ?_, ?_⟩
  · change 0 < Finset.univ.inf' hne δ_r
    rw [Finset.lt_inf'_iff]
    intro r _
    exact hδ_pos r
  · intro t t' ht₀ ht'₀ ht ht' hne_t hcong
    have hex : ∃ r : APClass G, t r ≠ t' r := by
      by_contra hall
      push Not at hall
      exact hne_t (funext hall)
    rcases hex with ⟨r, hr_ne⟩
    have hδ_le : Finset.univ.inf' hne δ_r ≤ δ_r r := Finset.inf'_le δ_r (Finset.mem_univ r)
    have htr : t r ∈ Set.Ico 0 (δ_r r) := ⟨(ht r).1, lt_of_lt_of_le (ht r).2 hδ_le⟩
    have ht'r : t' r ∈ Set.Ico 0 (δ_r r) := ⟨(ht' r).1, lt_of_lt_of_le (ht' r).2 hδ_le⟩
    have hin := inner_sub_eq_of_areFrameworkCongruent hcong
      (rep r₀).2 (rep r₀).1 (rep r).2 (rep r).1
    rw [multiParamFlex_sub_of_adj hconn hwi u₀ t (rep_adj r₀),
      multiParamFlex_sub_of_adj hconn hwi u₀ t (rep_adj r),
      multiParamFlex_sub_of_adj hconn hwi u₀ t' (rep_adj r₀),
      multiParamFlex_sub_of_adj hconn hwi u₀ t' (rep_adj r),
      rep_class r₀, rep_class r, ht₀, ht'₀, rot2D_zero] at hin
    exact hr_ne (hinj_r r htr ht'r hin)

/-- Explicit infinitesimal flex $\varphi(w) = R \cdot \rho_r(w)$ associated with a fixed
angle-preserving class $r$. -/
@[nolint defsWithUnderscore]
noncomputable def classInfFlex (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (hconn : G.Connected) (u₀ : V) (r : APClass G) (w : V) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarRotationMotion (classPotential G ρ hconn u₀ r w)

/-- `classInfFlex` is an infinitesimal flex of $(G, \rho)$. -/
theorem classInfFlex_mem_infinitesimalFlexSubmodule {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) (r : APClass G) :
    classInfFlex G ρ hconn u₀ r ∈ EuclideanGeometry.infinitesimalFlexSubmodule G ρ := by
  rw [EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
  intro u v huv
  simp only [classInfFlex, ← planarRotationMotion_sub]
  by_cases hr : apClassOfAdj G huv.symm = r
  · rw [classPotential_sub_of_eq hconn hwi u₀ huv.symm hr, inner_planarRotationMotion_right,
      det2_self, neg_zero]
  · rw [classPotential_sub_of_ne hconn hwi u₀ huv.symm hr, planarRotationMotion_zero,
      inner_zero_right]

/-- If $G$ has at least two angle-preserving classes, then `classInfFlex` is a non-trivial
infinitesimal flex of $(G, \rho)$. -/
theorem classInfFlex_not_mem_trivialFlexSubmodule {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (u₀ : V) (r : APClass G) (hother : ∃ r' : APClass G, r' ≠ r) :
    classInfFlex G ρ hconn u₀ r ∉ EuclideanGeometry.trivialFlexSubmodule ρ := by
  rcases hother with ⟨r', hrne⟩
  obtain ⟨⟨e₁, he₁⟩, hr1⟩ := apClassOf_surjective G r
  obtain ⟨⟨e₂, he₂⟩, hr2⟩ := apClassOf_surjective G r'
  rw [mem_trivialFlexSubmodule_plane_iff]
  rintro ⟨α, b, htriv⟩
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have h1 : G.Adj u₁ v₁ := G.mem_edgeSet.mp he₁
      have h2 : G.Adj u₂ v₂ := G.mem_edgeSet.mp he₂
      have hc1 : apClassOfAdj G h1 = r := by rw [apClassOfAdj_def]; exact hr1
      have hc2 : apClassOfAdj G h2 = r' := by rw [apClassOfAdj_def]; exact hr2
      have hne1 : ρ v₁ - ρ u₁ ≠ 0 := by
        rw [isWalkIndependent_def, isParallelogramPlacement_def] at hwi
        exact sub_ne_zero.mpr (fun h ↦ G.ne_of_adj h1 (hwi.1.1 h).symm)
      have hne2 : ρ v₂ - ρ u₂ ≠ 0 := by
        rw [isWalkIndependent_def, isParallelogramPlacement_def] at hwi
        exact sub_ne_zero.mpr (fun h ↦ G.ne_of_adj h2 (hwi.1.1 h).symm)
      -- On edge `u₁ v₁ ∈ r`: `φ(v₁) - φ(u₁) = R(ρ(v₁) - ρ(u₁))` AND `= α R(ρ(v₁) - ρ(u₁))`,
      -- forcing `α = 1`.
      have hdiff1 : classInfFlex G ρ hconn u₀ r v₁ - classInfFlex G ρ hconn u₀ r u₁ =
          EuclideanGeometry.planarRotationMotion (ρ v₁ - ρ u₁) := by
        simp only [classInfFlex, ← planarRotationMotion_sub]
        rw [classPotential_sub_of_eq hconn hwi u₀ h1 hc1]
      have htriv1 : classInfFlex G ρ hconn u₀ r v₁ - classInfFlex G ρ hconn u₀ r u₁ =
          α • EuclideanGeometry.planarRotationMotion (ρ v₁ - ρ u₁) := by
        rw [htriv v₁, htriv u₁, add_sub_add_right_eq_sub, ← smul_sub, ← planarRotationMotion_sub]
      have hα1 : α = 1 := by
        have hsub : (α - 1) • EuclideanGeometry.planarRotationMotion (ρ v₁ - ρ u₁) = 0 := by
          rw [sub_smul, one_smul, ← htriv1, ← hdiff1, sub_self]
        have hRne : EuclideanGeometry.planarRotationMotion (ρ v₁ - ρ u₁) ≠ 0 := fun h0 ↦
          hne1 ((planarRotationMotion_eq_zero_iff _).mp h0)
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hRne)
      -- On edge `u₂ v₂ ∈ r' ≠ r`: `φ(v₂) - φ(u₂) = 0` AND `= α R(ρ(v₂) - ρ(u₂))`, forcing `α = 0`.
      have hdiff2 : classInfFlex G ρ hconn u₀ r v₂ - classInfFlex G ρ hconn u₀ r u₂ = 0 := by
        simp only [classInfFlex, ← planarRotationMotion_sub]
        rw [classPotential_sub_of_ne hconn hwi u₀ h2 (hc2.symm ▸ hrne), planarRotationMotion_zero]
      have htriv2 : classInfFlex G ρ hconn u₀ r v₂ - classInfFlex G ρ hconn u₀ r u₂ =
          α • EuclideanGeometry.planarRotationMotion (ρ v₂ - ρ u₂) := by
        rw [htriv v₂, htriv u₂, add_sub_add_right_eq_sub, ← smul_sub, ← planarRotationMotion_sub]
      rw [hdiff2, hα1, one_smul] at htriv2
      exact hne2 ((planarRotationMotion_eq_zero_iff _).mp htriv2.symm)

/-- In a walk-independent connected framework, at least two angle-preserving classes imply
infinitesimal flexibility. -/
theorem prop_twoAPclassesImplyInfFlex {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (hnt : Nontrivial (APClass G)) :
    IsInfinitesimallyFlexible G ρ := by
  rw [isInfinitesimallyFlexible_iff_exists]
  obtain ⟨u₀⟩ := hconn.nonempty
  rcases hnt with ⟨⟨r, r', hrne⟩⟩
  exact ⟨classInfFlex G ρ hconn u₀ r,
    classInfFlex_mem_infinitesimalFlexSubmodule hconn hwi u₀ r,
    classInfFlex_not_mem_trivialFlexSubmodule hconn hwi u₀ r ⟨r', hrne.symm⟩⟩

end TwoAPClassesImplyFlex

/-! ### Definition 1.7: Cartesian Product of Graphs and Non-Trivial Subgraphs -/

section CartesianProduct

/-- The Cartesian product $\square_{i \in \iota} Q_i$ of a family of simple graphs $Q_i$ on vertex
sets $W_i$. Two tuples $u, v : \forall i, W_i$ are adjacent iff there exists a coordinate
$j \in \iota$ such that $Q_j.\mathrm{Adj}\ (u\,j)\ (v\,j)$ and $u\,i = v\,i$ for all $i \neq j$. -/
@[nolint defsWithUnderscore]
def GraphCartesianProduct {ι : Type*} {W : ι → Type*} (Q : ∀ i : ι, SimpleGraph (W i)) :
    SimpleGraph (∀ i : ι, W i) where
  Adj u v := ∃ j : ι, (Q j).Adj (u j) (v j) ∧ ∀ i : ι, i ≠ j → u i = v i
  symm := ⟨by
    rintro u v ⟨j, hj, hrest⟩
    exact ⟨j, hj.symm, fun i hi ↦ (hrest i hi).symm⟩⟩
  loopless := ⟨by
    rintro u ⟨j, hj, _⟩
    exact (Q j).loopless.irrefl (u j) hj⟩

theorem graphCartesianProduct_adj {ι : Type*} {W : ι → Type*}
    (Q : ∀ i : ι, SimpleGraph (W i)) {u v : ∀ i : ι, W i} :
    (GraphCartesianProduct Q).Adj u v ↔
      ∃ j : ι, (Q j).Adj (u j) (v j) ∧ ∀ i : ι, i ≠ j → u i = v i := by
  rfl

/-- A graph $G$ on vertex type $V$ is a *non-trivial subgraph of the Cartesian product of $\ell$
graphs* if there exist graphs $Q_1, \dots, Q_\ell$ (with vertex types $W_i$ in the same universe as
$V$) and an injective graph homomorphism $h : G \to \square_{i : \mathrm{Fin}\,\ell} Q_i$ such that
every coordinate projection $v \mapsto h(v)_i$ takes at least two distinct values. -/
@[nolint defsWithUnderscore]
def IsNontrivialSubgraphOfBoxProd {V : Type u} (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ (W : Fin ℓ → Type u) (Q : ∀ i : Fin ℓ, SimpleGraph (W i))
    (h : G →g GraphCartesianProduct Q),
    Function.Injective h ∧ ∀ i : Fin ℓ, ∃ u v : V, h u i ≠ h v i

theorem isNontrivialSubgraphOfBoxProd_def {V : Type u} (G : SimpleGraph V) (ℓ : ℕ) :
    IsNontrivialSubgraphOfBoxProd G ℓ =
      (∃ (W : Fin ℓ → Type u) (Q : ∀ i : Fin ℓ, SimpleGraph (W i))
        (h : G →g GraphCartesianProduct Q),
        Function.Injective h ∧ ∀ i : Fin ℓ, ∃ u v : V, h u i ≠ h v i) := by rfl

/-- The quotient graph $Q_r$ associated with an angle-preserving class $r$: its vertices are the
connected components of $G \setminus r$, and two distinct components are adjacent iff some edge in
$r$ links a vertex in one component to a vertex in the other. -/
@[nolint defsWithUnderscore]
def apQuotientGraph {V : Type*} (G : SimpleGraph V) (r : APClass G) :
    SimpleGraph (G.deleteEdges (apClassEdges G r)).ConnectedComponent where
  Adj C₁ C₂ :=
    C₁ ≠ C₂ ∧ ∃ u v : V, ∃ h : G.Adj u v, apClassOfAdj G h = r ∧
      (G.deleteEdges (apClassEdges G r)).connectedComponentMk u = C₁ ∧
      (G.deleteEdges (apClassEdges G r)).connectedComponentMk v = C₂
  symm := ⟨by
    rintro C₁ C₂ ⟨hne, u, v, huv, hr, hu, hv⟩
    exact ⟨hne.symm, v, u, huv.symm, (apClassOfAdj_symm G huv).trans hr, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem apQuotientGraph_adj {V : Type*} (G : SimpleGraph V) (r : APClass G)
    {C₁ C₂ : (G.deleteEdges (apClassEdges G r)).ConnectedComponent} :
    (apQuotientGraph G r).Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u v : V, ∃ h : G.Adj u v, apClassOfAdj G h = r ∧
        (G.deleteEdges (apClassEdges G r)).connectedComponentMk u = C₁ ∧
        (G.deleteEdges (apClassEdges G r)).connectedComponentMk v = C₂ := by
  rfl

/-- Construction of the injective Cartesian-product homomorphism from a walk-independent connected
framework with finitely many ($\ell$) angle-preserving classes. -/
theorem isNontrivialSubgraphOfBoxProd_of_walkIndependent {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hwi : IsWalkIndependent G ρ) [Finite (APClass G)] :
    IsNontrivialSubgraphOfBoxProd G (Nat.card (APClass G)) := by
  have hfin : Fintype (APClass G) := Fintype.ofFinite (APClass G)
  let e : Fin (Nat.card (APClass G)) ≃ APClass G :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := APClass G)).symm).symm
  let W : Fin (Nat.card (APClass G)) → Type u :=
    fun i ↦ (G.deleteEdges (apClassEdges G (e i))).ConnectedComponent
  let Q : ∀ i : Fin (Nat.card (APClass G)), SimpleGraph (W i) :=
    fun i ↦ apQuotientGraph G (e i)
  let h : G →g GraphCartesianProduct Q :=
    { toFun := fun v i ↦ (G.deleteEdges (apClassEdges G (e i))).connectedComponentMk v
      map_rel' := by
        intro u v huv
        rw [graphCartesianProduct_adj]
        let j : Fin (Nat.card (APClass G)) := e.symm (apClassOfAdj G huv)
        have hej : e j = apClassOfAdj G huv := e.apply_symm_apply _
        refine ⟨j, ?_, ?_⟩
        · rw [apQuotientGraph_adj]
          refine ⟨?_, u, v, huv, hej.symm, rfl, rfl⟩
          intro hEq
          have hreach := SimpleGraph.ConnectedComponent.eq.mp hEq
          rw [hej] at hreach
          exact lem_APclassSeparatesEndpoints hwi huv hreach
        · intro i hij
          have hne_class : apClassOfAdj G huv ≠ e i := by
            intro hEq
            exact hij (e.injective (hEq.symm.trans hej.symm))
          have hadj_del : (G.deleteEdges (apClassEdges G (e i))).Adj u v := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨huv, fun hmem ↦ ?_⟩
            rcases mem_apClassEdges_iff.mp hmem with ⟨_, hr⟩
            exact hne_class hr
          exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj_del }
  rw [isNontrivialSubgraphOfBoxProd_def]
  refine ⟨W, Q, h, ?_, ?_⟩
  · -- Injectivity of `h` from separation of distinct vertices by an AP-class.
    intro u v hEq
    by_contra huv
    rcases lem_APclassesAreEdgeCuts hconn hwi huv with ⟨r, hnotreach⟩
    have hi : (G.deleteEdges (apClassEdges G (e (e.symm r)))).connectedComponentMk u =
        (G.deleteEdges (apClassEdges G (e (e.symm r)))).connectedComponentMk v :=
      congrFun hEq (e.symm r)
    rw [Equiv.apply_symm_apply] at hi
    exact hnotreach (SimpleGraph.ConnectedComponent.eq.mp hi)
  · -- Non-triviality of each coordinate projection from edge-cut separation of endpoints.
    intro i
    obtain ⟨⟨edge_val, hedge⟩, hr⟩ := apClassOf_surjective G (e i)
    induction edge_val using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp hedge
      refine ⟨u, v, fun hEq ↦ ?_⟩
      have hreach := SimpleGraph.ConnectedComponent.eq.mp hEq
      have hri : apClassOfAdj G huv = e i := by rw [apClassOfAdj_def]; exact hr
      rw [← hri] at hreach
      exact lem_APclassSeparatesEndpoints hwi huv hreach

end CartesianProduct

/-! ### Theorem 1.8: Main Characterization Theorem -/

section MainTheorem

variable {V : Type u}

/-- For a walk-independent finite connected framework $(G, \rho)$, continuous flexibility is
equivalent to having at least two angle-preserving classes. -/
theorem thm_main_flex_iff [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ) :
    IsFlexible G ρ ↔ Nontrivial (APClass G) :=
  ⟨fun hflex ↦ prop_flexImpliesTwoAPclasses hconn hflex
      ((isParallelogramPlacement_def G ρ ▸ (isWalkIndependent_def G ρ ▸ hwi).1).2),
   fun hnt ↦ prop_twoAPclassesImplyFlex hconn hwi hnt⟩

/-- For a walk-independent connected framework $(G, \rho)$ (finite or infinite) in which all
3-cycles form non-degenerate triangles, infinitesimal flexibility is equivalent to having at least
two angle-preserving classes. -/
theorem thm_main_infFlex_iff {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ)
    (htri : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w) :
    IsInfinitesimallyFlexible G ρ ↔ Nontrivial (APClass G) := by
  have hpp : IsParallelogramPlacement G ρ := (isWalkIndependent_def G ρ ▸ hwi).1
  exact ⟨fun hinf ↦ prop_infFlexImpliesTwoAPclasses hconn hpp.isPlacement hinf
      ((isParallelogramPlacement_def G ρ ▸ hpp).2) htri,
    fun hnt ↦ prop_twoAPclassesImplyInfFlex hconn hwi hnt⟩

/-- Main characterization for a walk-independent finite connected framework $(G, \rho)$:
1. `(G, ρ)` is continuously flexible iff `G` has at least two angle-preserving classes;
2. If all 3-cycles in `G` form non-degenerate triangles under `ρ`, then `(G, ρ)` is infinitesimally
   flexible iff `G` has at least two angle-preserving classes (and hence iff `(G, ρ)` is flexible);
3. If `2 ≤ Nat.card (APClass G)`, then `G` is a non-trivial subgraph of the Cartesian product of
   `Nat.card (APClass G)` graphs. -/
theorem thm_main [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ) :
    (IsFlexible G ρ ↔ Nontrivial (APClass G)) ∧
    ((∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w) →
      (IsInfinitesimallyFlexible G ρ ↔ Nontrivial (APClass G)) ∧
      (IsInfinitesimallyFlexible G ρ ↔ IsFlexible G ρ)) ∧
    (2 ≤ Nat.card (APClass G) → IsNontrivialSubgraphOfBoxProd G (Nat.card (APClass G))) := by
  have hfin_ap : Finite (APClass G) := Finite.of_surjective _ (apClassOf_surjective G)
  have hflex := thm_main_flex_iff hconn hwi
  refine ⟨hflex, fun htri ↦ ?_, fun _ ↦ isNontrivialSubgraphOfBoxProd_of_walkIndependent hconn hwi⟩
  have hinf := thm_main_infFlex_iff hconn hwi htri
  exact ⟨hinf, hinf.trans hflex.symm⟩

end MainTheorem

end Papers.arxiv_2305_01570
