module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Michael T. Schaub,
   "Non-isotropic Persistent Homology: Leveraging the Metric Dependency of PH",
   arXiv:2310.16437v1, https://arxiv.org/abs/2310.16437v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Vietoris--Rips Filtrations, $0$-Dimensional Persistent Homology, and Multiplicative Death Shifts

This module formalizes the topological data analysis and optimal transport foundations from
Sections 2 and 3.2 of *Non-isotropic Persistent Homology: Leveraging the Metric Dependency of PH*
(`arXiv:2310.16437v1`):
- the Vietoris--Rips simplicial complex $\mathrm{VR}_r(X)$ as an `AbstractSimplicialComplex X`,
  its monotonicity in $r$, and the exact identification of its $1$-skeleton (`oneSkeleton`) with
  the threshold graph `vrThresholdGraph d r`,
- $0$-dimensional persistent homology of $\mathrm{VR}_r(X)$ on a finite point cloud via the
  Betti-$0$ jump identity $\beta_0(\mathrm{VR}_r(X)) = 1 + \#\{e \in T \mid r < c(e)\}$ for any
  minimum spanning tree $T$ of the complete distance graph, existence via Kruskal's algorithm, and
  uniqueness of the sorted death-time vector,
- $1$-dimensional optimal transport between sorted death-time distributions—characterizing discrete
  bistochastic matrices (`doublyStochastic ℝ (Fin m)` and `MeasureTheory.IsDiscreteCoupling`),
  proving block-diagonality across strict gaps for every quadratic optimal plan, and bridging to
  `TauCeti.IsOptimalCoupling` and `TauCeti.wassersteinEDist` on `MeasureTheory.uniformProbMeasure`,
- the multiplicative death shift $\mathbf{ms}_i^{\mathbf{u},\alpha}(X)$, its reduction to
  $\death'_{t(i)} / \death_i$ under a $1:1$ matching, the weighted multiplicative shift diagram
  $\mshift_{\mathbf{u},\alpha}(X)$, and peak selection.

## Main declarations

- `Papers.arxiv_2310_16437.vietorisRipsComplex`: Vietoris--Rips complex $\mathrm{VR}_r(X)$ as an
  `AbstractSimplicialComplex X`.
- `Papers.arxiv_2310_16437.vietorisRipsComplex_mono`: filtration inclusion
  $\mathrm{VR}_r(X) \le \mathrm{VR}_{r'}(X)$ for $r \le r'$.
- `Papers.arxiv_2310_16437.oneSkeleton_vietorisRipsComplex`,
  `Papers.arxiv_2310_16437.vrBettiZero_eq_card_connectedComponent_oneSkeleton`: $1$-skeleton
  identification `(vietorisRipsComplex d hd_refl hr).oneSkeleton = vrThresholdGraph d r` and
  expression of $\beta_0(\mathrm{VR}_r(X))$ directly via the connected components of the
  $1$-skeleton of `vietorisRipsComplex`.
- `Papers.arxiv_2310_16437.vrBettiZero`: $0$-th Betti number $\beta_0(\mathrm{VR}_r(X))$.
- `Papers.arxiv_2310_16437.vrBettiZero_eq_one_add_card_gt_of_isMinSpanningTree`: exact
  Elder-rule identity linking $\beta_0(\mathrm{VR}_r(X))$ to the edge weights of any minimum
  spanning tree.
- `Papers.arxiv_2310_16437.IsZeroDeathSpectrum`,
  `Papers.arxiv_2310_16437.exists_isZeroDeathSpectrum`,
  `Papers.arxiv_2310_16437.IsZeroDeathSpectrum.eq`: existence, characterization, and uniqueness
  of the sorted $0$-dimensional VR persistence death spectrum.
- `Papers.arxiv_2310_16437.IsOptimalBistochasticPlan`,
  `Papers.arxiv_2310_16437.isOptimalBistochastic_id_of_monotone`,
  `Papers.arxiv_2310_16437.isOptimalBistochasticPlan_block_zero`,
  `Papers.arxiv_2310_16437.isOptimalCoupling_discreteCouplingMeasure`,
  `Papers.arxiv_2310_16437.wassersteinEDist_two_uniformProbMeasure_eq`: optimality of the
  monotone $1:1$ matching, block-diagonality across strict spectral gaps, and exact bridge to
  `TauCeti.IsOptimalCoupling` and `TauCeti.wassersteinEDist`.
- `Papers.arxiv_2310_16437.multDeathShift`,
  `Papers.arxiv_2310_16437.multDeathShift_permTransportPlan`: multiplicative death shift
  $\mathbf{ms}_i$ and its $1:1$ matching formula.
- `Papers.arxiv_2310_16437.shiftDiagramWeight`, `Papers.arxiv_2310_16437.IsUnweightedPeak`:
  weighted multiplicative shift diagram mass function and peak predicate.

## Source correspondence

- Section 2 (, Definitions 2.1, 2.2, 2.3): `vietorisRipsComplex`,
  `metricVietorisRipsComplex`, `vietorisRipsComplex_mono`, `oneSkeleton_vietorisRipsComplex`,
  `vrThresholdGraph`, `vrBettiZero`, `vrBettiZero_eq_card_connectedComponent_oneSkeleton`,
  `vrBettiZero_eq_one_add_card_gt_of_isMinSpanningTree`, `exists_isMinSpanningTree`,
  `IsZeroDeathSpectrum`, `exists_isZeroDeathSpectrum`, `IsBistochasticPlan`,
  `isBistochasticPlan_iff_mem_doublyStochastic`, `isBistochasticPlan_iff_isDiscreteCoupling`,
  `IsOptimalBistochasticPlan`, `isOptimalBistochastic_id_of_monotone`,
  `isOptimalBistochasticPlan_block_zero`, `isOptimalCoupling_discreteCouplingMeasure`,
  `wassersteinEDist_two_uniformProbMeasure_eq`.
- Section 3.2 (Definition 3.4): `multDeathShift`, `multDeathShift_permTransportPlan`,
  `shiftDiagramWeight`, `unweightedShiftMass`, `unweightedShiftIntervalMass`, `IsUnweightedPeak`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_16437

open SimpleGraph

/-! ### Section 2: Vietoris--Rips Complex and $0$-Dimensional Persistent Homology -/

section VietorisRips

variable {X : Type*}

/-- Vietoris--Rips abstract simplicial complex $\mathrm{VR}_r(X)$ at scale $r \ge 0$ for a
distance function $d : X \to X \to \mathbb{R}$ satisfying $d(x, x) = 0$. -/
def vietorisRipsComplex (d : X → X → ℝ) (hd_refl : ∀ x, d x x = 0) {r : ℝ} (hr : 0 ≤ r) :
    AbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, d x y ≤ r}
  isRelLowerSet_faces := fun {_} ⟨hne, hd⟩ ↦
    ⟨hne, fun _ hτσ hτne ↦ ⟨hτne, fun x hx y hy ↦ hd x (hτσ hx) y (hτσ hy)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp [hd_refl, hr]⟩

/-- Membership characterization for faces of `vietorisRipsComplex`. -/
@[simp, grind =]
lemma mem_vietorisRipsComplex_iff (d : X → X → ℝ) (hd_refl : ∀ x, d x x = 0) {r : ℝ}
    (hr : 0 ≤ r) (σ : Finset X) :
    σ ∈ vietorisRipsComplex d hd_refl hr ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, d x y ≤ r := Iff.rfl

/-- Vietoris--Rips complex specialized to a `PseudoMetricSpace`. -/
def metricVietorisRipsComplex (X : Type*) [PseudoMetricSpace X] {r : ℝ} (hr : 0 ≤ r) :
    AbstractSimplicialComplex X :=
  vietorisRipsComplex dist dist_self hr

/-- Filtration monotonicity of the Vietoris--Rips complex: for $0 \le r \le r'$,
$\mathrm{VR}_r(X) \le \mathrm{VR}_{r'}(X)$. -/
theorem vietorisRipsComplex_mono (d : X → X → ℝ) (hd_refl : ∀ x, d x x = 0)
    {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r ≤ r') :
    vietorisRipsComplex d hd_refl hr ≤ vietorisRipsComplex d hd_refl (hr.trans hrr') :=
  fun _ ⟨hne, hd⟩ ↦ ⟨hne, fun x hx y hy ↦ (hd x hx y hy).trans hrr'⟩

/-- The $1$-skeleton threshold graph of $\mathrm{VR}_r(X)$: distinct vertices $x \ne y$ are
adjacent iff $d(x, y) \le r$ and $d(y, x) \le r$. -/
def vrThresholdGraph (d : X → X → ℝ) (r : ℝ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ d x y ≤ r ∧ d y x ≤ r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `vrThresholdGraph`. -/
@[simp, grind =]
lemma vrThresholdGraph_adj_iff (d : X → X → ℝ) (r : ℝ) (x y : X) :
    (vrThresholdGraph d r).Adj x y ↔ x ≠ y ∧ d x y ≤ r ∧ d y x ≤ r := Iff.rfl

/-- For `r ≥ 0` and any reflexive distance `d`, the $1$-skeleton of `vietorisRipsComplex` equals
`vrThresholdGraph d r`. -/
theorem oneSkeleton_vietorisRipsComplex (d : X → X → ℝ) (hd_refl : ∀ x, d x x = 0)
    {r : ℝ} (hr : 0 ≤ r) :
    (vietorisRipsComplex d hd_refl hr).oneSkeleton = vrThresholdGraph d r := by
  classical
  ext x y
  rw [AbstractSimplicialComplex.oneSkeleton_adj, mem_vietorisRipsComplex_iff,
    vrThresholdGraph_adj_iff]
  constructor
  · rintro ⟨hne, _, hd⟩
    exact ⟨hne, hd x (Finset.mem_insert_self x {y}) y (Finset.mem_insert_of_mem (by simp)),
      hd y (Finset.mem_insert_of_mem (by simp)) x (Finset.mem_insert_self x {y})⟩
  · rintro ⟨hne, hxy, hyx⟩
    refine ⟨hne, Finset.insert_nonempty x {y}, fun a ha b hb ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [hd_refl, hr]
    · exact hxy
    · exact hyx
    · simp [hd_refl, hr]

/-- Indeed, for `r ≥ 0` and any reflexive distance `d`, `vietorisRipsComplex d hd_refl hr` is the
Whitney clique complex of `vrThresholdGraph d r`. -/
theorem vietorisRipsComplex_eq_cliqueComplex (d : X → X → ℝ) (hd_refl : ∀ x, d x x = 0)
    {r : ℝ} (hr : 0 ≤ r) :
    vietorisRipsComplex d hd_refl hr = (vrThresholdGraph d r).cliqueComplex := by
  ext σ
  change σ ∈ vietorisRipsComplex d hd_refl hr ↔ σ ∈ (vrThresholdGraph d r).cliqueComplex
  rw [mem_vietorisRipsComplex_iff, SimpleGraph.mem_cliqueComplex_iff]
  refine and_congr_right fun _ ↦ ⟨fun hd x hx y hy hne ↦ ⟨hne, hd x hx y hy, hd y hy x hx⟩,
    fun hcl x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · simp [hd_refl, hr]
  · exact (hcl hx hy hne).2.1

/-- Monotonicity of `vrThresholdGraph` in the filtration parameter $r$. -/
theorem vrThresholdGraph_mono (d : X → X → ℝ) {r r' : ℝ} (hrr' : r ≤ r') :
    vrThresholdGraph d r ≤ vrThresholdGraph d r' :=
  fun _ _ h ↦ ⟨h.1, h.2.1.trans hrr', h.2.2.trans hrr'⟩

/-- The $0$-th Betti number $\beta_0(\mathrm{VR}_r(X))$, defined as the number of connected
components of the $r$-threshold graph on a point cloud. -/
noncomputable def vrBettiZero (d : X → X → ℝ) (r : ℝ) : ℕ := by
  classical exact Nat.card (vrThresholdGraph d r).ConnectedComponent

/-- Definitional formula for `vrBettiZero`. -/
theorem vrBettiZero_def (d : X → X → ℝ) (r : ℝ) :
    vrBettiZero d r = Nat.card (vrThresholdGraph d r).ConnectedComponent := by
  dsimp only [vrBettiZero]

/-- For every `r ≥ 0`, `vrBettiZero d r` equals the number of connected components of the
$1$-skeleton of `vietorisRipsComplex d hd_refl hr`. -/
theorem vrBettiZero_eq_card_connectedComponent_oneSkeleton (d : X → X → ℝ)
    (hd_refl : ∀ x, d x x = 0) {r : ℝ} (hr : 0 ≤ r) :
    vrBettiZero d r =
      Nat.card (vietorisRipsComplex d hd_refl hr).oneSkeleton.ConnectedComponent := by
  rw [vrBettiZero_def, oneSkeleton_vietorisRipsComplex]

/-- At $r = 0$, if $d(x, y) \le 0 \implies x = y$, every vertex is an isolated connected component
so $\beta_0(\mathrm{VR}_0(X)) = |X|$. -/
theorem vrBettiZero_zero [Fintype X] {d : X → X → ℝ} (hd_def : ∀ x y, d x y ≤ 0 → x = y) :
    vrBettiZero d 0 = Fintype.card X := by
  rw [vrBettiZero_def]
  have hbot : vrThresholdGraph d 0 = ⊥ := by
    ext x y
    simp only [vrThresholdGraph_adj_iff, bot_adj, iff_false, not_and]
    intro hne hxy _
    exact hne (hd_def x y hxy)
  rw [hbot, ← Nat.card_eq_fintype_card]
  let f : X → (⊥ : SimpleGraph X).ConnectedComponent :=
    fun x ↦ (⊥ : SimpleGraph X).connectedComponentMk x
  have hbij : Function.Bijective f :=
    ⟨fun _ _ hab ↦ reachable_bot.mp (ConnectedComponent.eq.mp hab), fun c ↦ c.exists_rep⟩
  exact Nat.card_congr (Equiv.ofBijective f hbij).symm

/-- Symmetric edge cost on `Sym2 X` induced by a symmetric distance function `d`. -/
def symEdgeCost {d : X → X → ℝ} (hd_symm : ∀ x y, d x y = d y x) : Sym2 X → ℝ :=
  Sym2.lift ⟨d, hd_symm⟩

/-- Evaluation of `symEdgeCost` on an unordered pair `s(x, y)`. -/
@[simp, grind =]
lemma symEdgeCost_mk {d : X → X → ℝ} (hd_symm : ∀ x y, d x y = d y x) (x y : X) :
    symEdgeCost hd_symm s(x, y) = d x y := rfl

/-- Predicate stating that `T : Finset (Sym2 X)` is a minimum-cost spanning tree of the complete
graph `⊤ : SimpleGraph X` with respect to edge cost `c`. -/
def IsMinSpanningTree (c : Sym2 X → ℝ) (T : Finset (Sym2 X)) : Prop :=
  (⊤ : SimpleGraph X).IsSpanningTree (T : Set (Sym2 X)) ∧
    ∀ T' : Finset (Sym2 X), (⊤ : SimpleGraph X).IsSpanningTree (T' : Set (Sym2 X)) →
      ∑ e ∈ T, c e ≤ ∑ e ∈ T', c e

/-- Definitional unfolding of `IsMinSpanningTree`. -/
theorem isMinSpanningTree_def (c : Sym2 X → ℝ) (T : Finset (Sym2 X)) :
    IsMinSpanningTree c T =
      ((⊤ : SimpleGraph X).IsSpanningTree (T : Set (Sym2 X)) ∧
        ∀ T' : Finset (Sym2 X), (⊤ : SimpleGraph X).IsSpanningTree (T' : Set (Sym2 X)) →
          ∑ e ∈ T, c e ≤ ∑ e ∈ T', c e) := rfl

/-- Existence of a minimum spanning tree on the complete graph `⊤ : SimpleGraph X` via Kruskal's
algorithm (`SimpleGraph.Connected.kruskal_minimum_spanning_tree`). -/
theorem exists_isMinSpanningTree [Finite X] [Nonempty X] (c : Sym2 X → ℝ) :
    ∃ T : Finset (Sym2 X), IsMinSpanningTree c T := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let G : SimpleGraph X := ⊤
  let m := G.edgeFinset.card
  let e0 : Fin m ≃ ↥G.edgeFinset :=
    (finCongr (Fintype.card_coe G.edgeFinset).symm).trans (Fintype.equivFin ↥G.edgeFinset).symm
  let f : Fin m → ℝ := fun i ↦ c (e0 i).1
  let σ : Equiv.Perm (Fin m) := Tuple.sort f
  let τ : Fin m ≃ ↥G.edgeFinset := σ.trans e0
  have hmono : Monotone (fun i : Fin m ↦ c (τ i).1) := Tuple.monotone_sort f
  have hconn : G.Connected := SimpleGraph.connected_top
  obtain ⟨hT, _, hmin⟩ := hconn.kruskal_minimum_spanning_tree (c := c) hmono
  exact ⟨G.kruskalFinset τ, hT, hmin.2⟩

/-- Cycle-optimality characterization of `IsMinSpanningTree` on `⊤ : SimpleGraph X`. -/
theorem IsMinSpanningTree.cycle_optimal [Finite X] {c : Sym2 X → ℝ} {T : Finset (Sym2 X)}
    (hT : IsMinSpanningTree c T) ⦃u v : X⦄
    (huv : s(u, v) ∈ (⊤ : SimpleGraph X).edgeSet \ (T : Set _))
    (p : (fromEdgeSet (T : Set (Sym2 X))).Walk u v) (hp : p.IsPath) {f : Sym2 X}
    (hf : f ∈ p.edges) :
    c f ≤ c s(u, v) :=
  ((⊤ : SimpleGraph X).spanning_tree_min_cost_iff_cycle_optimality c hT.1.1 hT.1.2).mp
    hT.2 huv p hp f hf

/-- **Elder-rule / MST formula for $0$-dimensional VR persistent homology**: for any finite
nonempty point cloud $(X, d)$ and any minimum spanning tree $T$ of $(K_X, d)$, the $0$-th Betti
number at scale $r$ equals $1$ plus the number of tree edges strictly longer than $r$. -/
theorem vrBettiZero_eq_one_add_card_gt_of_isMinSpanningTree [Finite X]
    {d : X → X → ℝ} (hd_symm : ∀ x y, d x y = d y x)
    {T : Finset (Sym2 X)} (hT : IsMinSpanningTree (symEdgeCost hd_symm) T) (r : ℝ) :
    vrBettiZero d r = 1 + (T.filter fun e ↦ r < symEdgeCost hd_symm e).card := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let Tr := T.filter fun e ↦ symEdgeCost hd_symm e ≤ r
  have hTr_sub : Tr ⊆ T := Finset.filter_subset _ T
  have hTr_edge : (Tr : Set (Sym2 X)) ⊆ (⊤ : SimpleGraph X).edgeSet :=
    (Finset.coe_subset.mpr hTr_sub).trans hT.1.1
  have hTr_acyc : (fromEdgeSet (Tr : Set (Sym2 X))).IsAcyclic :=
    hT.1.2.isAcyclic.anti (fromEdgeSet_mono (Finset.coe_subset.mpr hTr_sub))
  have hreach : (fromEdgeSet (Tr : Set (Sym2 X))).Reachable = (vrThresholdGraph d r).Reachable := by
    ext u v
    constructor
    · refine fun h ↦ h.mono fun a b hab ↦ ?_
      rw [fromEdgeSet_adj] at hab
      obtain ⟨hmem, hne⟩ := hab
      have hc : symEdgeCost hd_symm s(a, b) ≤ r :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
      exact ⟨hne, hc, hd_symm b a ▸ hc⟩
    · rintro ⟨w⟩
      induction w with
      | nil => rfl
      | @cons a b c hab _ ih =>
        refine Reachable.trans ?_ ih
        obtain ⟨hne, hdab, _⟩ := hab
        by_cases hmemT : s(a, b) ∈ T
        · have hmemTr : s(a, b) ∈ Tr := Finset.mem_filter.mpr ⟨hmemT, hdab⟩
          exact Adj.reachable ((fromEdgeSet_adj (s := (Tr : Set (Sym2 X)))).mpr
            ⟨Finset.mem_coe.mpr hmemTr, hne⟩)
        · have hdiff : s(a, b) ∈ (⊤ : SimpleGraph X).edgeSet \ (T : Set _) :=
            ⟨(top_adj a b).mpr hne, Finset.mem_coe.not.mpr hmemT⟩
          obtain ⟨wT⟩ := hT.1.2.connected.preconnected a b
          have hp := wT.toPath
          have hwalk_Tr : ∀ x y : X,
              ∀ q : (fromEdgeSet (T : Set (Sym2 X))).Walk x y,
                (∀ f ∈ q.edges, f ∈ Tr) → (fromEdgeSet (Tr : Set (Sym2 X))).Reachable x y := by
            intro x y q hq
            induction q with
            | nil => rfl
            | @cons x1 x2 x3 hadj _ ihq =>
              rw [fromEdgeSet_adj] at hadj
              have hfTr : s(x1, x2) ∈ Tr := hq _ (List.mem_cons_self ..)
              exact (Adj.reachable ((fromEdgeSet_adj (s := (Tr : Set (Sym2 X)))).mpr
                ⟨Finset.mem_coe.mpr hfTr, hadj.2⟩)).trans
                (ihq fun f hf ↦ hq f (List.mem_cons_of_mem _ hf))
          refine hwalk_Tr a b hp.1 fun f hf ↦ Finset.mem_filter.mpr ⟨?_, ?_⟩
          · have hf_edge := hp.1.edges_subset_edgeSet hf
            rw [edgeSet_fromEdgeSet] at hf_edge
            exact Finset.mem_coe.mp hf_edge.1
          · exact (hT.cycle_optimal hdiff hp.1 hp.2 hf).trans hdab
  have hcomp_eq : Nat.card (vrThresholdGraph d r).ConnectedComponent =
      Nat.card (fromEdgeSet (Tr : Set (Sym2 X))).ConnectedComponent :=
    congrArg (fun R : X → X → Prop ↦ Nat.card (Quot R)) hreach.symm
  have hforest := SimpleGraph.card_add_card_connectedComponent_of_subset_edgeSet_fintype
    hTr_edge hTr_acyc
  have hcardT : T.card + 1 = Fintype.card X := hT.1.card_add_one
  have hpart : Tr.card + (T.filter fun e ↦ ¬ symEdgeCost hd_symm e ≤ r).card = T.card :=
    Finset.card_filter_add_card_filter_not (p := fun e ↦ symEdgeCost hd_symm e ≤ r) (s := T)
  have hnot : (T.filter fun e ↦ ¬ symEdgeCost hd_symm e ≤ r) =
      (T.filter fun e ↦ r < symEdgeCost hd_symm e) := by
    ext e; simp [not_le]
  rw [hnot] at hpart
  rw [vrBettiZero_def, hcomp_eq]
  omega

/-- Sorted $0$-dimensional VR persistence finite death spectrum: a nonnegative nondecreasing
tuple $\delta : \mathrm{Fin}(|X| - 1) \to \mathbb{R}$ matching $\beta_0(\mathrm{VR}_r(X))$ at every
scale $r \ge 0$. -/
def IsZeroDeathSpectrum [Fintype X] (d : X → X → ℝ) (δ : Fin (Fintype.card X - 1) → ℝ) :
    Prop :=
  (∀ i, 0 ≤ δ i) ∧ Monotone δ ∧
    ∀ r : ℝ, 0 ≤ r → vrBettiZero d r = 1 + (Finset.univ.filter fun i ↦ r < δ i).card

/-- Definitional unfolding of `IsZeroDeathSpectrum`. -/
theorem isZeroDeathSpectrum_def [Fintype X] (d : X → X → ℝ) (δ : Fin (Fintype.card X - 1) → ℝ) :
    IsZeroDeathSpectrum d δ =
      ((∀ i, 0 ≤ δ i) ∧ Monotone δ ∧
        ∀ r : ℝ, 0 ≤ r → vrBettiZero d r = 1 + (Finset.univ.filter fun i ↦ r < δ i).card) :=
  rfl

/-- Existence of a sorted $0$-dimensional VR persistence death spectrum for any finite nonempty
point cloud with nonnegative symmetric distance `d`, constructed by sorting the edge costs of a
minimum spanning tree. -/
theorem exists_isZeroDeathSpectrum [Fintype X] [Nonempty X]
    {d : X → X → ℝ} (hd_symm : ∀ x y, d x y = d y x) (hd_nn : ∀ x y, 0 ≤ d x y) :
    ∃ δ : Fin (Fintype.card X - 1) → ℝ, IsZeroDeathSpectrum d δ := by
  classical
  obtain ⟨T, hT⟩ := exists_isMinSpanningTree (symEdgeCost hd_symm)
  have hcardT : T.card = Fintype.card X - 1 := hT.1.card_eq
  let eFin : Fin (Fintype.card X - 1) ≃ ↥T :=
    (finCongr (by rw [Fintype.card_coe]; exact hcardT.symm)).trans (Fintype.equivFin ↥T).symm
  let f : Fin (Fintype.card X - 1) → ℝ := fun i ↦ symEdgeCost hd_symm (eFin i).1
  let σ := Tuple.sort f
  have hnn : ∀ i, 0 ≤ (f ∘ σ) i := fun i ↦ by
    change 0 ≤ symEdgeCost hd_symm (eFin (σ i)).1
    rcases (eFin (σ i)).1 with ⟨x, y⟩
    exact hd_nn x y
  refine ⟨f ∘ σ, hnn, Tuple.monotone_sort f, fun r _ ↦ ?_⟩
  rw [vrBettiZero_eq_one_add_card_gt_of_isMinSpanningTree hd_symm hT r]
  congr 1
  symm
  refine Finset.card_bij (fun i _ ↦ (eFin (σ i)).1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
    (fun e he ↦ ?_)
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨(eFin (σ i)).2, hi.2⟩
  · exact σ.injective (eFin.injective (Subtype.ext h))
  · rw [Finset.mem_filter] at he
    refine ⟨σ.symm (eFin.symm ⟨e, he.1⟩), ?_, by simp⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [f] using he.2⟩

/-- Uniqueness of the sorted $0$-dimensional VR persistence death spectrum for any finite point
cloud with symmetric distance `d`. -/
theorem IsZeroDeathSpectrum.eq [Fintype X] {d : X → X → ℝ}
    {δ₁ δ₂ : Fin (Fintype.card X - 1) → ℝ}
    (h₁ : IsZeroDeathSpectrum d δ₁) (h₂ : IsZeroDeathSpectrum d δ₂) :
    δ₁ = δ₂ := by
  classical
  let m := Fintype.card X - 1
  have hcount : ∀ r : ℝ, 0 ≤ r →
      (Finset.univ.filter fun i : Fin m ↦ r < δ₁ i).card =
        (Finset.univ.filter fun i : Fin m ↦ r < δ₂ i).card := fun r hr ↦ by
    have e1 := h₁.2.2 r hr
    have e2 := h₂.2.2 r hr
    have heq : 1 + (Finset.univ.filter fun i : Fin m ↦ r < δ₁ i).card =
        1 + (Finset.univ.filter fun i : Fin m ↦ r < δ₂ i).card := by
      convert e1.symm.trans e2
    exact Nat.add_left_cancel heq
  have hle : ∀ (f g : Fin m → ℝ), (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) →
      Monotone f → Monotone g →
      (∀ r : ℝ, 0 ≤ r →
        (Finset.univ.filter fun i ↦ r < f i).card = (Finset.univ.filter fun i ↦ r < g i).card) →
      ∀ i, f i ≤ g i := by
    intro f g hfnn hgnn hf hg hc i
    by_contra hlt
    push Not at hlt
    have hgi0 : 0 ≤ g i := hgnn i
    have hsub1 : (Finset.univ.filter fun j : Fin m ↦ g i < g j) ⊆ Finset.Ioi i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ioi]
      by_contra hij
      push Not at hij
      linarith [hg hij, hj.2]
    have hcard1 : (Finset.univ.filter fun j : Fin m ↦ g i < g j).card ≤ m - 1 - i.1 := by
      calc _ ≤ (Finset.Ioi i).card := Finset.card_le_card hsub1
        _ = m - 1 - i.1 := Fin.card_Ioi i
    have hsub2 : Finset.Ici i ⊆ Finset.univ.filter fun j : Fin m ↦ g i < f j := by
      intro j hj
      rw [Finset.mem_Ici] at hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ j, lt_of_lt_of_le hlt (hf hj)⟩
    have hcard2 : m - i.1 ≤ (Finset.univ.filter fun j : Fin m ↦ g i < f j).card := by
      calc m - i.1 = (Finset.Ici i).card := by rw [Fin.card_Ici]
        _ ≤ _ := Finset.card_le_card hsub2
    have heq := hc (g i) hgi0
    have hi_lt : i.1 < m := i.2
    omega
  ext i
  exact le_antisymm (hle δ₁ δ₂ h₁.1 h₂.1 h₁.2.1 h₂.2.1 hcount i)
    (hle δ₂ δ₁ h₂.1 h₁.1 h₂.2.1 h₁.2.1 (fun r hr ↦ (hcount r hr).symm) i)

/-- Every finite death time in a `IsZeroDeathSpectrum` is strictly positive whenever `d` is
positive off the diagonal. -/
theorem IsZeroDeathSpectrum.pos [Fintype X] {d : X → X → ℝ}
    (hd_pos : ∀ x y, x ≠ y → 0 < d x y) {δ : Fin (Fintype.card X - 1) → ℝ}
    (hδ : IsZeroDeathSpectrum d δ) (i : Fin (Fintype.card X - 1)) :
    0 < δ i := by
  classical
  have hd_def : ∀ x y, d x y ≤ 0 → x = y := fun x y h ↦ by
    by_contra hne
    linarith [hd_pos x y hne]
  have h0 := hδ.2.2 0 le_rfl
  rw [vrBettiZero_zero hd_def] at h0
  have hcard : (Finset.univ.filter fun j : Fin (Fintype.card X - 1) ↦ 0 < δ j).card =
      Fintype.card X - 1 := by
    have h0' : Fintype.card X =
        1 + (Finset.univ.filter fun j : Fin (Fintype.card X - 1) ↦ 0 < δ j).card := by
      convert h0
    have hi : i.1 < Fintype.card X - 1 := i.2
    omega
  have hall : (Finset.univ.filter fun j : Fin (Fintype.card X - 1) ↦ 0 < δ j) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  have hmem : i ∈ Finset.univ.filter (fun j : Fin (Fintype.card X - 1) ↦ 0 < δ j) := by
    rw [hall]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hmem).2

end VietorisRips

/-! ### Optimal Transport and Multiplicative Death Shifts (Definitions 2.3 & 3.4) -/

section OptimalTransportAndShift

/-- Row-stochastic / bistochastic transport matrix
$T : \mathrm{Fin}\,m \times \mathrm{Fin}\,m \to \mathbb{R}$ between equal-size unweighted death
distributions. -/
def IsBistochasticPlan {m : ℕ} (T : Fin m → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ (∀ i, ∑ j : Fin m, T i j = 1) ∧ (∀ j, ∑ i : Fin m, T i j = 1)

/-- Definitional unfolding of `IsBistochasticPlan`. -/
theorem isBistochasticPlan_def {m : ℕ} (T : Fin m → Fin m → ℝ) :
    IsBistochasticPlan T =
      ((∀ i j, 0 ≤ T i j) ∧ (∀ i, ∑ j : Fin m, T i j = 1) ∧ (∀ j, ∑ i : Fin m, T i j = 1)) := rfl

/-- Quadratic-cost optimal bistochastic transport plan between equal-size death distributions `a`
and `b`. -/
def IsOptimalBistochasticPlan {m : ℕ} (a b : Fin m → ℝ) (T : Fin m → Fin m → ℝ) : Prop :=
  IsBistochasticPlan T ∧
    ∀ T' : Fin m → Fin m → ℝ, IsBistochasticPlan T' →
      ∑ i : Fin m, ∑ j : Fin m, T i j * (a i - b j) ^ 2 ≤
        ∑ i : Fin m, ∑ j : Fin m, T' i j * (a i - b j) ^ 2

/-- Definitional unfolding of `IsOptimalBistochasticPlan`. -/
theorem isOptimalBistochasticPlan_def {m : ℕ} (a b : Fin m → ℝ) (T : Fin m → Fin m → ℝ) :
    IsOptimalBistochasticPlan a b T =
      (IsBistochasticPlan T ∧
        ∀ T' : Fin m → Fin m → ℝ, IsBistochasticPlan T' →
          ∑ i : Fin m, ∑ j : Fin m, T i j * (a i - b j) ^ 2 ≤
            ∑ i : Fin m, ∑ j : Fin m, T' i j * (a i - b j) ^ 2) := rfl

/-- Permutation transport matrix $T_{i,j} = \mathbf{1}_{j = t(i)}$ induced by a bijection
$t : \mathrm{Fin}\,m \simeq \mathrm{Fin}\,m$. -/
def permTransportPlan {m : ℕ} (t : Equiv.Perm (Fin m)) (i j : Fin m) : ℝ :=
  if j = t i then 1 else 0

/-- Every bijection $t : \mathrm{Fin}\,m \simeq \mathrm{Fin}\,m$ induces a bistochastic transport
plan. -/
theorem isBistochasticPlan_permTransportPlan {m : ℕ} (t : Equiv.Perm (Fin m)) :
    IsBistochasticPlan (permTransportPlan t) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [permTransportPlan]; split_ifs <;> norm_num
  · simp [permTransportPlan]
  · have hfilter : (Finset.univ.filter fun i : Fin m ↦ j = t i) = {t.symm j} := by
      ext i; simp [eq_comm, Equiv.eq_symm_apply]
    simp [permTransportPlan, hfilter]

private lemma bistochastic_quadCost_sub_id {m : ℕ} (hm : 0 < m) (a b : Fin m → ℝ)
    {T : Fin m → Fin m → ℝ} (hT : IsBistochasticPlan T) :
    (∑ i : Fin m, ∑ j : Fin m, T i j * (a i - b j) ^ 2) - ∑ i : Fin m, (a i - b i) ^ 2 =
      2 * ∑ k : Fin (m - 1), ∑ l : Fin (m - 1),
        (a ⟨k.1 + 1, by omega⟩ - a ⟨k.1, by omega⟩) *
        (b ⟨l.1 + 1, by omega⟩ - b ⟨l.1, by omega⟩) *
        (((Finset.univ.filter fun i : Fin m ↦ max k.1 l.1 < i.1).card : ℝ) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.1 < i.1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), T i j) := by
  obtain ⟨_, hrow, hcol⟩ := hT
  have hsum_ai2 : ∑ i : Fin m, ∑ j : Fin m, T i j * a i ^ 2 = ∑ i : Fin m, a i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hrow i, one_mul]
  have hsum_bj2 : ∑ i : Fin m, ∑ j : Fin m, T i j * b j ^ 2 = ∑ j : Fin m, b j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, hcol j, one_mul]
  have hexp_T : ∑ i : Fin m, ∑ j : Fin m, T i j * (a i - b j) ^ 2 =
      (∑ i : Fin m, a i ^ 2) + (∑ j : Fin m, b j ^ 2) -
        2 * ∑ i : Fin m, ∑ j : Fin m, T i j * (a i * b j) := by
    have h1 : ∀ i j : Fin m, T i j * (a i - b j) ^ 2 =
        T i j * a i ^ 2 + T i j * b j ^ 2 - 2 * (T i j * (a i * b j)) := fun i j ↦ by ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_ai2, hsum_bj2]
  have hexp_id : ∑ i : Fin m, (a i - b i) ^ 2 =
      (∑ i : Fin m, a i ^ 2) + (∑ i : Fin m, b i ^ 2) - 2 * ∑ i : Fin m, a i * b i := by
    have h1 : ∀ i : Fin m, (a i - b i) ^ 2 = a i ^ 2 + b i ^ 2 - 2 * (a i * b i) := fun i ↦ by ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  let i0 : Fin m := ⟨0, hm⟩
  have htele : ∀ (u : Fin m → ℝ) (x : Fin m),
      u x - u i0 = ∑ k : Fin (m - 1),
        if k.1 < x.1 then u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩ else 0 := by
    intro u x
    rcases x with ⟨n, hn⟩
    induction n with
    | zero => simp [i0]
    | succ n ih =>
      have ih' := ih (by omega)
      have hkn : n < m - 1 := by omega
      let kn : Fin (m - 1) := ⟨n, hkn⟩
      have hsplit : (Finset.univ : Finset (Fin (m - 1))) =
          insert kn ((Finset.univ : Finset (Fin (m - 1))).erase kn) :=
        (Finset.insert_erase (Finset.mem_univ kn)).symm
      conv_rhs => rw [hsplit]
      rw [Finset.sum_insert (Finset.notMem_erase kn _)]
      have hkn_lt : kn.1 < n + 1 := Nat.lt_succ_self n
      simp only [hkn_lt, ↓reduceIte]
      have herase : ∑ k ∈ (Finset.univ : Finset (Fin (m - 1))).erase kn,
          (if k.1 < n + 1 then u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩ else 0) =
          ∑ k : Fin (m - 1),
            if k.1 < n then u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩ else 0 := by
        conv_rhs => rw [hsplit]
        rw [Finset.sum_insert (Finset.notMem_erase kn _)]
        simp only [kn, lt_irrefl, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k.1 ≠ n := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hiff : k.1 < n + 1 ↔ k.1 < n := by omega
        simp [hiff]
      rw [herase, ← ih']
      change u ⟨n + 1, hn⟩ - u i0 = (u ⟨n + 1, hn⟩ - u ⟨n, by omega⟩) + (u ⟨n, by omega⟩ - u i0)
      ring
  have hshift_T : ∑ i : Fin m, ∑ j : Fin m, T i j * (a i * b j) =
      (∑ i : Fin m, ∑ j : Fin m, T i j * ((a i - a i0) * (b j - b i0))) +
        a i0 * (∑ j : Fin m, b j) + b i0 * (∑ i : Fin m, a i) -
          (m : ℝ) * (a i0 * b i0) := by
    have hexp : ∀ i j : Fin m, T i j * (a i * b j) =
        T i j * ((a i - a i0) * (b j - b i0)) + a i0 * (T i j * b j) +
          b i0 * (T i j * a i) - (a i0 * b i0) * T i j := fun i j ↦ by ring
    have hb : ∑ i : Fin m, ∑ j : Fin m, T i j * b j = ∑ j : Fin m, b j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, hcol j, one_mul]
    have ha' : ∑ i : Fin m, ∑ j : Fin m, T i j * a i = ∑ i : Fin m, a i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, hrow i, one_mul]
    have h1 : ∑ i : Fin m, ∑ j : Fin m, T i j = (m : ℝ) := by simp [hrow]
    calc ∑ i : Fin m, ∑ j : Fin m, T i j * (a i * b j)
        = ∑ i : Fin m, ∑ j : Fin m, (T i j * ((a i - a i0) * (b j - b i0)) +
            a i0 * (T i j * b j) + b i0 * (T i j * a i) - (a i0 * b i0) * T i j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hexp i j
      _ = (∑ i : Fin m, ∑ j : Fin m, T i j * ((a i - a i0) * (b j - b i0))) +
            a i0 * (∑ i : Fin m, ∑ j : Fin m, T i j * b j) +
            b i0 * (∑ i : Fin m, ∑ j : Fin m, T i j * a i) -
            (a i0 * b i0) * (∑ i : Fin m, ∑ j : Fin m, T i j) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hb, ha', h1]; ring
  have hshift_id : ∑ i : Fin m, a i * b i =
      (∑ i : Fin m, (a i - a i0) * (b i - b i0)) +
        a i0 * (∑ j : Fin m, b j) + b i0 * (∑ i : Fin m, a i) -
          (m : ℝ) * (a i0 * b i0) := by
    have hexp : ∀ i : Fin m, a i * b i =
        (a i - a i0) * (b i - b i0) + a i0 * b i + b i0 * a i - a i0 * b i0 := fun i ↦ by ring
    have hconst : ∑ _ : Fin m, a i0 * b i0 = (m : ℝ) * (a i0 * b i0) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ i : Fin m, a i * b i
        = ∑ i : Fin m, ((a i - a i0) * (b i - b i0) + a i0 * b i + b i0 * a i - a i0 * b i0) :=
          Finset.sum_congr rfl fun i _ ↦ hexp i
      _ = (∑ i : Fin m, (a i - a i0) * (b i - b i0)) +
            a i0 * (∑ i : Fin m, b i) + b i0 * (∑ i : Fin m, a i) -
            ∑ _ : Fin m, a i0 * b i0 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hconst]
  let da : Fin (m - 1) → ℝ := fun k ↦ a ⟨k.1 + 1, by omega⟩ - a ⟨k.1, by omega⟩
  let db : Fin (m - 1) → ℝ := fun k ↦ b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩
  have hexpand_T : ∑ i : Fin m, ∑ j : Fin m, T i j * ((a i - a i0) * (b j - b i0)) =
      ∑ k : Fin (m - 1), ∑ l : Fin (m - 1), da k * db l *
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.1 < i.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), T i j := by
    have hterm : ∀ i j : Fin m, T i j * ((a i - a i0) * (b j - b i0)) =
        ∑ k : Fin (m - 1), ∑ l : Fin (m - 1),
          (if k.1 < i.1 then da k else 0) * (if l.1 < j.1 then db l else 0) * T i j := by
      intro i j
      rw [htele a i, htele b j, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [da, db]
      ring
    calc ∑ i : Fin m, ∑ j : Fin m, T i j * ((a i - a i0) * (b j - b i0))
        = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin (m - 1), ∑ l : Fin (m - 1),
            (if k.1 < i.1 then da k else 0) * (if l.1 < j.1 then db l else 0) * T i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = ∑ i : Fin m, ∑ k : Fin (m - 1), ∑ j : Fin m, ∑ l : Fin (m - 1),
            (if k.1 < i.1 then da k else 0) * (if l.1 < j.1 then db l else 0) * T i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin (m - 1), ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin (m - 1),
            (if k.1 < i.1 then da k else 0) * (if l.1 < j.1 then db l else 0) * T i j :=
          Finset.sum_comm
      _ = ∑ k : Fin (m - 1), ∑ i : Fin m, ∑ l : Fin (m - 1), ∑ j : Fin m,
            (if k.1 < i.1 then da k else 0) * (if l.1 < j.1 then db l else 0) * T i j :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin (m - 1), ∑ l : Fin (m - 1), ∑ i : Fin m, ∑ j : Fin m,
            (if k.1 < i.1 then da k else 0) * (if l.1 < j.1 then db l else 0) * T i j :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ k : Fin (m - 1), ∑ l : Fin (m - 1), da k * db l *
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.1 < i.1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), T i j := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
          by_cases hki : k.1 < i.1
          · simp only [hki, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hli : l.1 < j.1 <;> simp [hli]
          · simp [hki]
  have hexpand_id : ∑ i : Fin m, (a i - a i0) * (b i - b i0) =
      ∑ k : Fin (m - 1), ∑ l : Fin (m - 1), da k * db l *
        ((Finset.univ.filter fun i : Fin m ↦ max k.1 l.1 < i.1).card : ℝ) := by
    have hterm : ∀ i : Fin m, (a i - a i0) * (b i - b i0) =
        ∑ k : Fin (m - 1), ∑ l : Fin (m - 1),
          (if k.1 < i.1 then da k else 0) * (if l.1 < i.1 then db l else 0) := by
      intro i
      rw [htele a i, htele b i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hki : k.1 < i.1 <;> by_cases hli : l.1 < i.1 <;>
      simp [hki, hli, max_lt_iff]
  rw [hexp_T, hexp_id]
  have hdiff : (∑ i : Fin m, a i * b i) - (∑ i : Fin m, ∑ j : Fin m, T i j * (a i * b j)) =
      ∑ k : Fin (m - 1), ∑ l : Fin (m - 1), da k * db l *
        (((Finset.univ.filter fun i : Fin m ↦ max k.1 l.1 < i.1).card : ℝ) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.1 < i.1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), T i j) := by
    rw [hshift_T, hshift_id]
    have hcancel :
        (∑ i : Fin m, (a i - a i0) * (b i - b i0) + a i0 * ∑ j : Fin m, b j +
            b i0 * ∑ i : Fin m, a i - ↑m * (a i0 * b i0)) -
        (∑ i : Fin m, ∑ j : Fin m, T i j * ((a i - a i0) * (b j - b i0)) +
            a i0 * ∑ j : Fin m, b j + b i0 * ∑ i : Fin m, a i - ↑m * (a i0 * b i0)) =
        (∑ i : Fin m, (a i - a i0) * (b i - b i0)) -
          ∑ i : Fin m, ∑ j : Fin m, T i j * ((a i - a i0) * (b j - b i0)) := by ring
    rw [hcancel, hexpand_id, hexpand_T, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  linarith

private lemma bistochastic_tail_sum_le {m : ℕ} {T : Fin m → Fin m → ℝ}
    (hT : IsBistochasticPlan T) (k l : Fin (m - 1)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.1 < i.1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), T i j ≤
      ((Finset.univ.filter fun i : Fin m ↦ max k.1 l.1 < i.1).card : ℝ) := by
  obtain ⟨hnonneg, hrow, hcol⟩ := hT
  have hle1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.1 < i.1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), T i j ≤
      ((Finset.univ.filter fun i : Fin m ↦ k.1 < i.1).card : ℝ) := by
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.1 < i.1), ∑ j : Fin m, T i j :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_univ_sum_of_nonneg fun j ↦ hnonneg i j
      _ = _ := by simp [hrow]
  have hle2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.1 < i.1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), T i j ≤
      ((Finset.univ.filter fun j : Fin m ↦ l.1 < j.1).card : ℝ) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), ∑ i : Fin m, T i j :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_univ_sum_of_nonneg fun i ↦ hnonneg i j
      _ = _ := by simp [hcol]
  rcases le_total k.1 l.1 with hkl | hlk
  · have hmax : max k.1 l.1 = l.1 := max_eq_right hkl
    simpa [hmax] using hle2
  · have hmax : max k.1 l.1 = k.1 := max_eq_left hlk
    simpa [hmax] using hle1

/-- For two nondecreasing sequences $a_0 \le \dots \le a_{m-1}$ and $b_0 \le \dots \le b_{m-1}$, the
identity $1:1$ matching $t = \mathrm{id}$ minimizes the quadratic transport cost
$\sum_{i,j} T_{i,j} (a_i - b_j)^2$ among all bistochastic transport plans $T$. -/
theorem isOptimalBistochastic_id_of_monotone {m : ℕ} {a b : Fin m → ℝ}
    (ha : Monotone a) (hb : Monotone b) {T : Fin m → Fin m → ℝ}
    (hT : IsBistochasticPlan T) :
    ∑ i : Fin m, (a i - b i) ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, T i j * (a i - b j) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hdiff := bistochastic_quadCost_sub_id hm a b hT
    have hnonneg : 0 ≤ ∑ k : Fin (m - 1), ∑ l : Fin (m - 1),
        (a ⟨k.1 + 1, by omega⟩ - a ⟨k.1, by omega⟩) *
        (b ⟨l.1 + 1, by omega⟩ - b ⟨l.1, by omega⟩) *
        (((Finset.univ.filter fun i : Fin m ↦ max k.1 l.1 < i.1).card : ℝ) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.1 < i.1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), T i j) := by
      refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
      refine mul_nonneg (mul_nonneg ?_ ?_) (sub_nonneg.mpr (bistochastic_tail_sum_le hT k l))
      · exact sub_nonneg.mpr (ha (Fin.mk_le_mk.mpr (by omega)))
      · exact sub_nonneg.mpr (hb (Fin.mk_le_mk.mpr (by omega)))
    linarith

private lemma quadCost_permTransportPlan_one {m : ℕ} (a b : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, permTransportPlan 1 i j * (a i - b j) ^ 2 =
      ∑ i : Fin m, (a i - b i) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [permTransportPlan]
  · intro j _ hji
    simp [permTransportPlan, hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- For nondecreasing sequences `a, b : Fin m → ℝ`, the identity $1:1$ plan `permTransportPlan 1`
is an optimal quadratic bistochastic transport plan. -/
theorem isOptimalBistochasticPlan_id_of_monotone {m : ℕ} {a b : Fin m → ℝ}
    (ha : Monotone a) (hb : Monotone b) :
    IsOptimalBistochasticPlan a b (permTransportPlan 1) := by
  refine ⟨isBistochasticPlan_permTransportPlan 1, fun T' hT' ↦ ?_⟩
  rw [quadCost_permTransportPlan_one]
  exact isOptimalBistochastic_id_of_monotone ha hb hT'

/-- **Block-diagonality of every optimal 1D quadratic transport plan**: if nondecreasing sequences
`a, b : Fin m → ℝ` both have a strict jump between indices `k - 1` and `k` ($0 < k < m$), then
every optimal quadratic bistochastic plan `T` places zero mass across the cut
($T_{i,j} = 0$ whenever $i < k \le j$ or $j < k \le i$). -/
theorem isOptimalBistochasticPlan_block_zero {m k : ℕ} (hk0 : 0 < k) (hkm : k < m)
    {a b : Fin m → ℝ} (ha : Monotone a) (hb : Monotone b)
    (ha_gap : a ⟨k - 1, by omega⟩ < a ⟨k, hkm⟩) (hb_gap : b ⟨k - 1, by omega⟩ < b ⟨k, hkm⟩)
    {T : Fin m → Fin m → ℝ} (hT : IsOptimalBistochasticPlan a b T) :
    (∀ i j : Fin m, i.1 < k → k ≤ j.1 → T i j = 0) ∧
      (∀ i j : Fin m, k ≤ i.1 → j.1 < k → T i j = 0) := by
  have hm : 0 < m := by omega
  have hcost_le : ∑ i : Fin m, ∑ j : Fin m, T i j * (a i - b j) ^ 2 ≤
      ∑ i : Fin m, (a i - b i) ^ 2 := by
    have h1 := hT.2 (permTransportPlan 1) (isBistochasticPlan_permTransportPlan 1)
    rw [quadCost_permTransportPlan_one] at h1
    exact h1
  have hcost_ge := isOptimalBistochastic_id_of_monotone ha hb hT.1
  have hdiff := bistochastic_quadCost_sub_id hm a b hT.1
  have hsum_zero : ∑ r : Fin (m - 1), ∑ l : Fin (m - 1),
      (a ⟨r.1 + 1, by omega⟩ - a ⟨r.1, by omega⟩) *
      (b ⟨l.1 + 1, by omega⟩ - b ⟨l.1, by omega⟩) *
      (((Finset.univ.filter fun i : Fin m ↦ max r.1 l.1 < i.1).card : ℝ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ r.1 < i.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), T i j) = 0 := by
    linarith
  have hterm_nonneg : ∀ r l : Fin (m - 1), 0 ≤
      (a ⟨r.1 + 1, by omega⟩ - a ⟨r.1, by omega⟩) *
      (b ⟨l.1 + 1, by omega⟩ - b ⟨l.1, by omega⟩) *
      (((Finset.univ.filter fun i : Fin m ↦ max r.1 l.1 < i.1).card : ℝ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ r.1 < i.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.1 < j.1), T i j) := fun r l ↦
    mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (ha (Fin.mk_le_mk.mpr (by omega))))
        (sub_nonneg.mpr (hb (Fin.mk_le_mk.mpr (by omega)))))
      (sub_nonneg.mpr (bistochastic_tail_sum_le hT.1 r l))
  let r0 : Fin (m - 1) := ⟨k - 1, by omega⟩
  have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦
    Finset.sum_nonneg fun l _ ↦ hterm_nonneg r l)).mp hsum_zero r0 (Finset.mem_univ r0)
  have hdiag0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ hterm_nonneg r0 l)).mp hrow0 r0
    (Finset.mem_univ r0)
  have hgap_pos : 0 < (a ⟨r0.1 + 1, by omega⟩ - a ⟨r0.1, by omega⟩) *
      (b ⟨r0.1 + 1, by omega⟩ - b ⟨r0.1, by omega⟩) := by
    have h1 : (⟨r0.1 + 1, by omega⟩ : Fin m) = ⟨k, hkm⟩ := Fin.ext (by dsimp [r0]; omega)
    have h2 : (⟨r0.1, by omega⟩ : Fin m) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp [r0])
    rw [h1, h2]
    exact mul_pos (sub_pos.mpr ha_gap) (sub_pos.mpr hb_gap)
  have htail_eq :
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ r0.1 < i.1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r0.1 < j.1), T i j =
      ((Finset.univ.filter fun i : Fin m ↦ r0.1 < i.1).card : ℝ) := by
    have h0 := (mul_eq_zero.mp hdiag0).resolve_left hgap_pos.ne'
    simp only [max_self] at h0
    linarith
  have hfilt_eq : (Finset.univ.filter fun i : Fin m ↦ r0.1 < i.1) =
      (Finset.univ.filter fun i : Fin m ↦ k ≤ i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r0]; omega
  rw [hfilt_eq] at htail_eq
  obtain ⟨hnonneg, hrow, hcol⟩ := hT.1
  constructor
  · intro i j hik hkj
    have hcol_split :
        ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ k ≤ i'.1),
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ k ≤ j'.1), T i' j' +
        ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ ¬ k ≤ i'.1),
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ k ≤ j'.1), T i' j' =
        ((Finset.univ.filter fun j' : Fin m ↦ k ≤ j'.1).card : ℝ) := by
      rw [Finset.sum_comm (s := Finset.univ.filter (fun i' : Fin m ↦ k ≤ i'.1)),
        Finset.sum_comm (s := Finset.univ.filter (fun i' : Fin m ↦ ¬ k ≤ i'.1)),
        ← Finset.sum_add_distrib]
      have h1 : ∀ j' : Fin m,
          (∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ k ≤ i'.1), T i' j' +
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ ¬ k ≤ i'.1), T i' j') = 1 := fun j' ↦ by
        rw [Finset.sum_filter_add_sum_filter_not, hcol j']
      calc ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ k ≤ j'.1),
            (∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ k ≤ i'.1), T i' j' +
              ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ ¬ k ≤ i'.1), T i' j')
          = ∑ _j' ∈ Finset.univ.filter (fun j' : Fin m ↦ k ≤ j'.1), (1 : ℝ) :=
            Finset.sum_congr rfl fun j' _ ↦ h1 j'
        _ = ((Finset.univ.filter fun j' : Fin m ↦ k ≤ j'.1).card : ℝ) := by simp
    have hoff_zero :
        ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ ¬ k ≤ i'.1),
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ k ≤ j'.1), T i' j' = 0 := by linarith
    have hi_mem : i ∈ Finset.univ.filter (fun i' : Fin m ↦ ¬ k ≤ i'.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hj_mem : j ∈ Finset.univ.filter (fun j' : Fin m ↦ k ≤ j'.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hkj
    have hrow_i := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ hnonneg i' j')).mp hoff_zero i hi_mem
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hnonneg i j')).mp hrow_i j hj_mem
  · intro i j hki hjk
    have hrow_split :
        ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ k ≤ i'.1),
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ k ≤ j'.1), T i' j' +
        ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ k ≤ i'.1),
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ ¬ k ≤ j'.1), T i' j' =
        ((Finset.univ.filter fun i' : Fin m ↦ k ≤ i'.1).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i' : Fin m,
          (∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ k ≤ j'.1), T i' j' +
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ ¬ k ≤ j'.1), T i' j') = 1 := fun i' ↦ by
        rw [Finset.sum_filter_add_sum_filter_not, hrow i']
      calc ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ k ≤ i'.1),
            (∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ k ≤ j'.1), T i' j' +
              ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ ¬ k ≤ j'.1), T i' j')
          = ∑ _i' ∈ Finset.univ.filter (fun i' : Fin m ↦ k ≤ i'.1), (1 : ℝ) :=
            Finset.sum_congr rfl fun i' _ ↦ h1 i'
        _ = ((Finset.univ.filter fun i' : Fin m ↦ k ≤ i'.1).card : ℝ) := by simp
    have hoff_zero :
        ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ k ≤ i'.1),
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ ¬ k ≤ j'.1), T i' j' = 0 := by linarith
    have hi_mem : i ∈ Finset.univ.filter (fun i' : Fin m ↦ k ≤ i'.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hki
    have hj_mem : j ∈ Finset.univ.filter (fun j' : Fin m ↦ ¬ k ≤ j'.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hrow_i := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ hnonneg i' j')).mp hoff_zero i hi_mem
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hnonneg i j')).mp hrow_i j hj_mem

/-- Equivalence between `IsBistochasticPlan T` and membership of `Matrix.of T` in `Mathlib`'s
canonical submonoid `doublyStochastic ℝ (Fin m)`. -/
theorem isBistochasticPlan_iff_mem_doublyStochastic {m : ℕ} (T : Fin m → Fin m → ℝ) :
    IsBistochasticPlan T ↔ Matrix.of T ∈ doublyStochastic ℝ (Fin m) := by
  rw [isBistochasticPlan_def, mem_doublyStochastic_iff_sum]
  rfl

/-- Equivalence between `IsBistochasticPlan T` (for $m > 0$) and `MeasureTheory.IsDiscreteCoupling`
between the uniform weight vectors on `Fin m` via rescaling by `(m : ℝ)⁻¹`. -/
theorem isBistochasticPlan_iff_isDiscreteCoupling {m : ℕ} (hm : 0 < m) (T : Fin m → Fin m → ℝ) :
    IsBistochasticPlan T ↔
      MeasureTheory.IsDiscreteCoupling (fun _ : Fin m ↦ (m : ℝ)⁻¹) (fun _ : Fin m ↦ (m : ℝ)⁻¹)
        (fun i j ↦ (m : ℝ)⁻¹ * T i j) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [isBistochasticPlan_def, MeasureTheory.isDiscreteCoupling_iff]
  constructor
  · rintro ⟨hnn, hrow, hcol⟩
    refine ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr hmpos.le) (hnn i j),
      fun i ↦ by rw [← Finset.mul_sum, hrow i, mul_one],
      fun j ↦ by rw [← Finset.mul_sum, hcol j, mul_one]⟩
  · rintro ⟨hnn, hrow, hcol⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have := mul_nonneg hmpos.le (hnn i j)
      simpa [hmpos.ne'] using this
    · have h := congrArg (fun x : ℝ ↦ (m : ℝ) * x) (hrow i)
      rw [Finset.mul_sum] at h
      simpa [← mul_assoc, mul_inv_cancel₀ hmpos.ne'] using h
    · have h := congrArg (fun x : ℝ ↦ (m : ℝ) * x) (hcol j)
      rw [Finset.mul_sum] at h
      simpa [← mul_assoc, mul_inv_cancel₀ hmpos.ne'] using h

/-- For $m > 0$, any quadratic-optimal bistochastic transport plan $T$ between
$a, b : \mathrm{Fin}\,m \to \mathbb{R}$ induces a genuine `TauCeti.IsOptimalCoupling` for the
squared Euclidean cost on `uniformProbMeasure a` and `uniformProbMeasure b`. -/
theorem isOptimalCoupling_discreteCouplingMeasure {m : ℕ}
    (hm : 0 < m) {a b : Fin m → ℝ} {T : Fin m → Fin m → ℝ}
    (hT : IsOptimalBistochasticPlan a b T) :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      (MeasureTheory.discreteCouplingMeasure a b (fun i j ↦ (m : ℝ)⁻¹ * T i j))
      (MeasureTheory.uniformProbMeasure a) (MeasureTheory.uniformProbMeasure b) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hdisc := (isBistochasticPlan_iff_isDiscreteCoupling hm T).mp hT.1
  have hcoup : TauCeti.IsCoupling
      (MeasureTheory.discreteCouplingMeasure a b (fun i j ↦ (m : ℝ)⁻¹ * T i j))
      (MeasureTheory.uniformProbMeasure a) (MeasureTheory.uniformProbMeasure b) := by
    simpa [MeasureTheory.uniformProbMeasure_def, Fintype.card_fin] using
      MeasureTheory.isCoupling_discreteCouplingMeasure a b hdisc
  rw [TauCeti.isOptimalCoupling_iff]
  refine ⟨hcoup, fun σ hσ ↦ ?_⟩
  have hw : MeasureTheory.IsWeightVec (fun _ : Fin m ↦ (m : ℝ)⁻¹) := by
    simpa [Fintype.card_fin] using (MeasureTheory.isWeightVec_uniform (ι := Fin m))
  have hσ' : TauCeti.IsCoupling σ
      (MeasureTheory.finiteProbMeasure a (fun _ ↦ (m : ℝ)⁻¹))
      (MeasureTheory.finiteProbMeasure b (fun _ ↦ (m : ℝ)⁻¹)) := by
    simpa [MeasureTheory.uniformProbMeasure_def, Fintype.card_fin] using hσ
  obtain ⟨W, hW_disc, rfl⟩ :=
    MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq a b hw hw hσ'
  rw [MeasureTheory.lintegral_discreteCouplingMeasure,
    MeasureTheory.lintegral_discreteCouplingMeasure]
  let T' : Fin m → Fin m → ℝ := fun i j ↦ (m : ℝ) * W i j
  have hW_eq : ∀ i j, W i j = (m : ℝ)⁻¹ * T' i j := fun i j ↦ by
    dsimp only [T']
    rw [← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul]
  have hT'_disc : MeasureTheory.IsDiscreteCoupling
      (fun _ : Fin m ↦ (m : ℝ)⁻¹) (fun _ : Fin m ↦ (m : ℝ)⁻¹)
      (fun i j ↦ (m : ℝ)⁻¹ * T' i j) := by
    simpa [← hW_eq] using hW_disc
  have hT'_bi : IsBistochasticPlan T' :=
    (isBistochasticPlan_iff_isDiscreteCoupling hm T').mpr hT'_disc
  have hcost_le : ∑ i : Fin m, ∑ j : Fin m, T i j * (a i - b j) ^ 2 ≤
      ∑ i : Fin m, ∑ j : Fin m, T' i j * (a i - b j) ^ 2 := hT.2 T' hT'_bi
  have hsum_eq : ∀ (M : Fin m → Fin m → ℝ), (∀ i j, 0 ≤ M i j) →
      (∑ i : Fin m, ∑ j : Fin m,
        ENNReal.ofReal ((m : ℝ)⁻¹ * M i j) * edist (a i) (b j) ^ (2 : ℝ)) =
      ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, M i j * (a i - b j) ^ 2) := by
    intro M hM
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      mul_nonneg (inv_nonneg.mpr hmpos.le) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hM i j) (sq_nonneg _)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
      mul_nonneg (inv_nonneg.mpr hmpos.le) (mul_nonneg (hM i j) (sq_nonneg _)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [edist_dist, Real.dist_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hmpos.le) (hM i j))]
    congr 1
    ring
  rw [hsum_eq T hT.1.1]
  have hW_sum : (∑ i : Fin m, ∑ j : Fin m,
      ENNReal.ofReal (W i j) * edist (a i) (b j) ^ (2 : ℝ)) =
      ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, T' i j * (a i - b j) ^ 2) := by
    rw [← hsum_eq T' hT'_bi.1]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hW_eq i j]
  rw [hW_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcost_le (inv_nonneg.mpr hmpos.le))

/-- Exact quadratic $2$-Wasserstein distance between the uniform empirical distributions of two
nondecreasing $m$-tuples `a, b : Fin m → ℝ` ($m > 0$):
$W_2(\mu_a, \mu_b)^2 = \frac{1}{m} \sum_{i=0}^{m-1} (a_i - b_i)^2$. -/
theorem wassersteinEDist_two_uniformProbMeasure_eq {m : ℕ} (hm : 0 < m)
    {a b : Fin m → ℝ} (ha : Monotone a) (hb : Monotone b) :
    TauCeti.wassersteinEDist 2
        (MeasureTheory.uniformProbMeasure a) (MeasureTheory.uniformProbMeasure b) ^ 2 =
      ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ i : Fin m, (a i - b i) ^ 2) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hopt := isOptimalCoupling_discreteCouplingMeasure hm
    (isOptimalBistochasticPlan_id_of_monotone ha hb)
  have hmeas_edist : Measurable (fun z : ℝ × ℝ ↦ edist z.1 z.2) := continuous_edist.measurable
  have hw_eq := TauCeti.wassersteinEDist_rpow_eq_transportCost hmeas_edist
    two_ne_zero ENNReal.ofNat_ne_top
    (MeasureTheory.uniformProbMeasure a) (MeasureTheory.uniformProbMeasure b)
  simp only [ENNReal.toReal_ofNat] at hw_eq
  rw [← ENNReal.rpow_two, hw_eq]
  have hcost_eq : TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      (MeasureTheory.uniformProbMeasure a) (MeasureTheory.uniformProbMeasure b) =
      ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
        ∂MeasureTheory.discreteCouplingMeasure a b
          (fun i j ↦ (m : ℝ)⁻¹ * permTransportPlan 1 i j) :=
    hopt.lintegral_eq.symm
  rw [hcost_eq, MeasureTheory.lintegral_discreteCouplingMeasure]
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
    mul_nonneg (inv_nonneg.mpr hmpos.le) (sq_nonneg _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [permTransportPlan, Equiv.Perm.coe_one, id_eq, ↓reduceIte, mul_one,
      edist_dist, Real.dist_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hmpos.le)]
  · intro j _ hji
    simp [permTransportPlan, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Multiplicative death shift:
$$\mathbf{ms}_i = \exp\left(\sum_{j=0}^{m-1} T_{i,j} \ln(\death'_j / \death_i)\right).$$ -/
noncomputable def multDeathShift {m : ℕ} (T : Fin m → Fin m → ℝ) (d d' : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  Real.exp (∑ j : Fin m, T i j * Real.log (d' j / d i))

/-- Definitional formula for `multDeathShift`. -/
theorem multDeathShift_def {m : ℕ} (T : Fin m → Fin m → ℝ) (d d' : Fin m → ℝ) (i : Fin m) :
    multDeathShift T d d' i = Real.exp (∑ j : Fin m, T i j * Real.log (d' j / d i)) := rfl

/-- Reduction of `multDeathShift` for a bijection $t : \mathrm{Fin}\,m \simeq \mathrm{Fin}\,m$:
when $\death_i > 0$ and $\death'_{t(i)} > 0$, $\mathbf{ms}_i = \death'_{t(i)} / \death_i$. -/
@[simp, grind =]
theorem multDeathShift_permTransportPlan {m : ℕ} (t : Equiv.Perm (Fin m)) {d d' : Fin m → ℝ}
    {i : Fin m} (hdi : 0 < d i) (hd'ti : 0 < d' (t i)) :
    multDeathShift (permTransportPlan t) d d' i = d' (t i) / d i := by
  rw [multDeathShift_def]
  have hsum : (∑ j : Fin m, permTransportPlan t i j * Real.log (d' j / d i)) =
      Real.log (d' (t i) / d i) := by
    simp [permTransportPlan]
  rw [hsum, Real.exp_log (div_pos hd'ti hdi)]

/-- Total weight (density mass) assigned to shift value $x \in \mathbb{R}$ by the weighted
multiplicative death shift diagram $\{(\mathbf{ms}_i, w_i)\}_{i=0}^{m-1}$. -/
noncomputable def shiftDiagramWeight {m : ℕ} (ms w : Fin m → ℝ) (x : ℝ) : ℝ := by
  classical exact ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ms i = x), w i

/-- Definitional formula for `shiftDiagramWeight`. -/
theorem shiftDiagramWeight_def {m : ℕ} (ms w : Fin m → ℝ) (x : ℝ) :
    shiftDiagramWeight ms w x =
      @Finset.sum (Fin m) ℝ _ (Finset.univ.filter (fun i : Fin m ↦ ms i = x)) w := rfl

/-- Unweighted multiplicative shift multiplicity (mass) at shift value $x \in \mathbb{R}$:
the number of persistence classes with $\mathbf{ms}_i = x$. -/
noncomputable def unweightedShiftMass {m : ℕ} (ms : Fin m → ℝ) (x : ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin m ↦ ms i = x).card

/-- Definitional formula for `unweightedShiftMass`. -/
theorem unweightedShiftMass_def {m : ℕ} (ms : Fin m → ℝ) (x : ℝ) :
    unweightedShiftMass ms x =
      (@Finset.filter (Fin m) (fun i : Fin m ↦ ms i = x) (Classical.decPred _) Finset.univ).card :=
  rfl

/-- Unweighted mass in an interval $I \subseteq \mathbb{R}$: the number of persistence classes
whose multiplicative death shift $\mathbf{ms}_i$ lies in $I$. -/
noncomputable def unweightedShiftIntervalMass {m : ℕ} (ms : Fin m → ℝ) (I : Set ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin m ↦ ms i ∈ I).card

/-- Definitional formula for `unweightedShiftIntervalMass`. -/
theorem unweightedShiftIntervalMass_def {m : ℕ} (ms : Fin m → ℝ) (I : Set ℝ) :
    unweightedShiftIntervalMass ms I =
      (@Finset.filter (Fin m) (fun i : Fin m ↦ ms i ∈ I) (Classical.decPred _) Finset.univ).card :=
  rfl

/-- `x` is a global maximum peak of an unweighted multiplicative shift diagram if its multiplicity
is at least the multiplicity of every real value `y`. -/
def IsUnweightedPeak {m : ℕ} (ms : Fin m → ℝ) (x : ℝ) : Prop :=
  ∀ y : ℝ, unweightedShiftMass ms y ≤ unweightedShiftMass ms x

end OptimalTransportAndShift

end Papers.arxiv_2310_16437
