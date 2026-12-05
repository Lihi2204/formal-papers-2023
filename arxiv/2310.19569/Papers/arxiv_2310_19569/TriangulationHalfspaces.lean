/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.CycleAdaptedTriangulation

import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Boundary Half-Space Cuts, Dimension-One Counterexamples, and Cycle-Multiplicity Bounds

Re-exports **Lemma 4.1 (`\label{lem:tri}`)** from `CycleAdaptedTriangulation`, establishes the
equivalence between literal and dimension-uniform boundary half-space cuts for $n \ge 2$ together
with $n = 1$ source-erratum counterexamples on the 1-dimensional undirected integer line
(Subsection 4.1.2), and proves **Lemma 4.5 (`\label{lem:r}`)** constructing
$\mathrm{cpx}_\sigma(v), r^F_{\sigma, v}, s^F_{\sigma, v}$ satisfying conditions `(R)` and `(S)` in
Inoue–Nakamura (`arXiv:2310.19569`, Section 4.1.1–4.1.3) under standard Lean axioms.

## Main declarations

- `WeightedDirectedGraph.exists_rational_cycleAdapted_triangulation` (re-exported from
  `CycleAdaptedTriangulation`)
- `WeightedDirectedGraph.range_cycleNormMap_inter_affineSpan_eq`,
  `WeightedDirectedGraph.literalFacetHalfspaceCuts_eq_facetHalfspaceCuts_of_two_le`
- `IntLineEdge`, `undirectedIntLine`, `growthPolytope_undirectedIntLine`,
  `isFacet_singleton_pos_undirectedIntLine`,
  `literalBoundaryHalfspaces_undirectedIntLine_eq_empty`,
  `literalFacetHalfspaceCuts_undirectedIntLine_eq_empty`,
  `exists_counterexample_dim_one_literal_lem_H`,
  `exists_counterexample_dim_one_literal_lem_r`,
  `exists_counterexample_dim_one_lem_sep`
- `WeightedDirectedGraph.exists_isCpxScale`,
  `WeightedDirectedGraph.satisfiesCondR_constructed`,
  `WeightedDirectedGraph.satisfiesCondS_constructed`,
  `WeightedDirectedGraph.exists_satisfiesCondR_and_satisfiesCondS`

## Source correspondence

- `bound_v12.tex` Section 4.1.1, Lemma 4.1 (`\label{lem:tri}`, lines 793–833): re-exported from
  `CycleAdaptedTriangulation`.
- `bound_v12.tex` Subsection 4.1.2 (lines 835–874): `range_cycleNormMap_inter_affineSpan_eq` and
  `literalFacetHalfspaceCuts_eq_facetHalfspaceCuts_of_two_le`.
- `bound_v12.tex` Section 4.1.3, Lemma 4.5 (`\label{lem:r}`, lines 960–1136): `exists_isCpxScale`,
  `satisfiesCondR_constructed`, `satisfiesCondS_constructed`, and
  `exists_satisfiesCondR_and_satisfiesCondS`.

## Formalization notes

At periodicity dimension $n = 1$, every facet $\sigma = \{v\}$ of $P_\Gamma$ is $0$-dimensional, so
$\overline{\sigma} = \{v\}$ admits no closed half-space $H$ with
$v \in H \setminus \mathrm{relint}(H)$. On `undirectedIntLine` ($n = 1$), literal
$\mathcal{H}^{\mathrm{lit}}_{\sigma, v} = \mathcal{H}'^{\mathrm{lit}}_{\sigma, v} = \emptyset$,
refuting literal Lemma 4.3 (`exists_counterexample_dim_one_literal_lem_H`), literal Lemma 4.5
(`exists_counterexample_dim_one_literal_lem_r`), and literal Lemma 4.7
(`exists_counterexample_dim_one_lem_sep`). Using `facetHalfspaceCuts` coincides identically with
`literalFacetHalfspaceCuts` for all $n \ge 2$ while restoring validity at $n = 1$.
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal RealInnerProductSpace

/-! ### 1. Equivalence of Literal and Dimension-Uniform Boundary Half-Space Cuts for `n ≥ 2` -/

namespace WeightedDirectedGraph

section FacetHalfspaceEquivalence

variable {V E L : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
  (G : WeightedDirectedGraph V E) {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

/-- Intersecting `Set.range (G.cycleNormMap L)` with the affine span `affineSpan ℝ σ` of a facet `σ`
of `G.growthPolytope L` yields `Set.range (G.cycleNormMap L) ∩ σ`. -/
theorem range_cycleNormMap_inter_affineSpan_eq (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) :
    Set.range (G.cycleNormMap L) ∩ (affineSpan ℝ σ : Set (LatticeReal L)) =
      Set.range (G.cycleNormMap L) ∩ σ := by
  have _ : Module.Free ℤ L := hG_per.free_lattice
  have _ : Module.Finite ℤ L := hG_per.finite_lattice
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  refine Set.Subset.antisymm ?_
    (Set.inter_subset_inter_right _ (subset_affineSpan ℝ σ))
  rintro z ⟨⟨q, rfl⟩, hz_aff⟩
  refine ⟨⟨q, rfl⟩, ?_⟩
  have h1 : facetFunctional (G.growthPolytope L) hP h0 σ hσ (G.cycleNormMap L q) = 1 := by
    rw [affineSpan_eq_of_facetFunctional hP h0 hσ] at hz_aff
    exact hz_aff
  rw [eq_inter_eq_one_of_facetFunctional hP h0 hσ]
  exact ⟨G.cycleNormMap_mem_growthPolytope q, h1⟩

/-- For periodicity dimension `n ≥ 2`, the literal boundary half-space cut family
`G.literalFacetHalfspaceCuts L σ v` coincides identically with `G.facetHalfspaceCuts L σ v`. -/
theorem literalFacetHalfspaceCuts_eq_facetHalfspaceCuts_of_two_le (hn : 2 ≤ n)
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) {v : LatticeReal L} (hv : v ∈ σ) :
    G.literalFacetHalfspaceCuts L σ v = G.facetHalfspaceCuts L σ v := by
  have _ : Module.Free ℤ L := hG_per.free_lattice
  have _ : Module.Finite ℤ L := hG_per.finite_lattice
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  have hdim_P : Module.finrank ℝ (vectorSpan ℝ (G.growthPolytope L)) = n := by
    rw [← affineDim_def, affineDim_eq_finrank_of_zero_mem_interior h0,
      G.finrank_latticeReal (L := L)]
  have hdim_dir : 0 < Module.finrank ℝ (affineSpan ℝ σ).direction := by
    rw [direction_affineSpan]
    have h1 := hσ.finrank_vectorSpan
    omega
  have hnt : Nontrivial (affineSpan ℝ σ).direction := Module.nontrivial_of_finrank_pos hdim_dir
  ext F
  rw [G.mem_literalFacetHalfspaceCuts_iff L, G.mem_facetHalfspaceCuts_iff L]
  constructor
  · rintro ⟨H, hH_lit, rfl⟩
    rw [mem_literalBoundaryHalfspaces_iff L, isClosedSubspaceHalfspace_def] at hH_lit
    obtain ⟨⟨φ, c, hφ_dir, rfl⟩, ⟨hv_aff, hc_le⟩, hv_not_int⟩ := hH_lit
    have hc_eq : c = φ v := by
      refine le_antisymm hc_le ?_
      by_contra hlt
      push Not at hlt
      let H₀ : Set (LatticeReal L) := {z ∈ (affineSpan ℝ σ : Set (LatticeReal L)) | c ≤ φ z}
      have hH₀_sub : H₀ ⊆ (affineSpan ℝ σ : Set (LatticeReal L)) := fun _ hz ↦ hz.1
      refine hv_not_int (TauCeti.mem_intrinsicInterior_iff_eventually.mpr
        ⟨subset_affineSpan ℝ H₀ ⟨hv_aff, hc_le⟩, ?_⟩)
      have hopen : IsOpen {y : LatticeReal L | c < φ y} :=
        isOpen_lt continuous_const (IsModuleTopology.continuous_of_linearMap φ)
      filter_upwards [hopen.mem_nhds hlt] with y hy hy_aff
      have hy_σ_aff : y ∈ (affineSpan ℝ σ : Set (LatticeReal L)) := by
        have hy' := affineSpan_mono ℝ hH₀_sub hy_aff
        rwa [AffineSubspace.affineSpan_coe] at hy'
      have hcy : c < φ y := hy
      exact ⟨hy_σ_aff, hcy.le⟩
    subst hc_eq
    refine ⟨φ, fun _ ↦ hφ_dir, ?_⟩
    calc Set.range (G.cycleNormMap L) ∩ {z ∈ (affineSpan ℝ σ : Set (LatticeReal L)) | φ v ≤ φ z}
        = (Set.range (G.cycleNormMap L) ∩ (affineSpan ℝ σ : Set (LatticeReal L))) ∩
            {z | φ v ≤ φ z} := by
          ext z; simp [and_assoc]
      _ = (Set.range (G.cycleNormMap L) ∩ σ) ∩ {z | φ v ≤ φ z} := by
          rw [G.range_cycleNormMap_inter_affineSpan_eq hG hσ]
  · rintro ⟨φ, hφ_nt, rfl⟩
    obtain ⟨d, hd_dir, hφd_ne⟩ := hφ_nt hnt
    let d' : LatticeReal L := if 0 < φ d then d else -d
    have hd'_dir : d' ∈ (affineSpan ℝ σ).direction := by
      dsimp only [d']; split_ifs
      · exact hd_dir
      · exact (affineSpan ℝ σ).direction.neg_mem hd_dir
    have hφd'_pos : 0 < φ d' := by
      dsimp only [d']; split_ifs with hpos
      · exact hpos
      · rw [map_neg]
        rcases lt_or_gt_of_ne hφd_ne with hneg | hpos'
        · linarith
        · exact False.elim (hpos hpos')
    let H : Set (LatticeReal L) := {z ∈ (affineSpan ℝ σ : Set (LatticeReal L)) | φ v ≤ φ z}
    have hv_aff : v ∈ affineSpan ℝ σ := subset_affineSpan ℝ σ hv
    have hv_H : v ∈ H := ⟨hv_aff, le_rfl⟩
    have hv_not_int : v ∉ intrinsicInterior ℝ H := by
      intro hv_int
      have h_ev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hv_int).2
      have hvd_aff : d' + v ∈ affineSpan ℝ σ :=
        AffineSubspace.vadd_mem_of_mem_direction hd'_dir hv_aff
      have hvd_H : v + d' ∈ H := by
        refine ⟨by simpa [add_comm] using hvd_aff, ?_⟩
        rw [map_add]; linarith
      have hnd_H_dir : -d' ∈ (affineSpan ℝ H).direction := by
        rw [direction_affineSpan]
        simpa using vsub_mem_vectorSpan ℝ hv_H hvd_H
      have _ : ContinuousAdd (LatticeReal L) := IsModuleTopology.toContinuousAdd ℝ (LatticeReal L)
      let g : ℝ → LatticeReal L := fun t ↦ v + LinearMap.toSpanSingleton ℝ (LatticeReal L) (-d') t
      have hg_cont : Continuous g :=
        continuous_const.add
          (IsModuleTopology.continuous_of_linearMap
            (LinearMap.toSpanSingleton ℝ (LatticeReal L) (-d')))
      have hg0 : g 0 = v := by simp [g]
      have h_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ affineSpan ℝ H → g t ∈ H :=
        hg_cont.continuousAt.eventually (hg0 ▸ h_ev)
      obtain ⟨ε, hε_mem, hε_pos⟩ :=
        ((h_nhds.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      have hε_gt : 0 < ε := hε_pos
      have hgε_aff : g ε ∈ affineSpan ℝ H := by
        have hmem_dir : ε • (-d') ∈ (affineSpan ℝ H).direction :=
          (affineSpan ℝ H).direction.smul_mem ε hnd_H_dir
        have hvadd := AffineSubspace.vadd_mem_of_mem_direction hmem_dir (subset_affineSpan ℝ H hv_H)
        simpa [g, LinearMap.toSpanSingleton_apply, add_comm] using hvadd
      have hφ_le : φ v ≤ φ (g ε) := (hε_mem hgε_aff).2
      change φ v ≤ φ (v + ε • (-d')) at hφ_le
      rw [map_add, map_smul, map_neg, smul_eq_mul] at hφ_le
      nlinarith [mul_pos hε_gt hφd'_pos]
    have hH_lit : H ∈ literalBoundaryHalfspaces L σ v := by
      rw [mem_literalBoundaryHalfspaces_iff L, isClosedSubspaceHalfspace_def]
      exact ⟨⟨φ, φ v, ⟨d, hd_dir, hφd_ne⟩, rfl⟩, hv_H, hv_not_int⟩
    refine ⟨H, hH_lit, ?_⟩
    calc Set.range (G.cycleNormMap L) ∩ H
        = (Set.range (G.cycleNormMap L) ∩ (affineSpan ℝ σ : Set (LatticeReal L))) ∩
            {z | φ v ≤ φ z} := by
          ext z; simp [H, and_assoc]
      _ = (Set.range (G.cycleNormMap L) ∩ σ) ∩ {z | φ v ≤ φ z} := by
          rw [G.range_cycleNormMap_inter_affineSpan_eq hG hσ]

end FacetHalfspaceEquivalence

end WeightedDirectedGraph

/-! ### 2. Dimension-One Periodic Graph and Subsection 4.1.2 Source-Erratum Counterexamples -/

/-- Directed edges of the 1-dimensional undirected integer line: `pos` is the source vertex in `ℤ`
and `dir` selects `+1` (`true`) or `-1` (`false`). -/
structure IntLineEdge where
  /-- Source integer vertex of the directed edge. -/
  pos : ℤ
  /-- Step direction: `true` for `pos → pos + 1`, `false` for `pos → pos - 1`. -/
  dir : Bool
  deriving DecidableEq

instance instVAddIntIntLineEdge : VAdd ℤ IntLineEdge where
  vadd u e := ⟨u + e.pos, e.dir⟩

@[simp]
private lemma vadd_intLineEdge (u : ℤ) (e : IntLineEdge) :
    u +ᵥ e = ⟨u + e.pos, e.dir⟩ := rfl

instance instAddActionIntIntLineEdge : AddAction ℤ IntLineEdge where
  zero_vadd e := by cases e; simp
  add_vadd u₁ u₂ e := by cases e; simp [add_assoc]

/-- The 1-dimensional strongly connected unweighted undirected periodic graph on `ℤ` with unit
steps `x → x + 1` and `x → x - 1`. -/
def undirectedIntLine : WeightedDirectedGraph ℤ IntLineEdge where
  src e := e.pos
  tgt e := if e.dir then e.pos + 1 else e.pos - 1
  weight _ := 1

instance instIsPeriodicGraphUndirectedIntLine : undirectedIntLine.IsPeriodicGraph ℤ 1 where
  pos_dim := zero_lt_one
  free_lattice := inferInstance
  finite_lattice := inferInstance
  finrank_lattice := Module.finrank_self ℤ
  free_vadd_vertex u x h := by change u + x = x at h; omega
  free_vadd_edge u e h := by
    have hp := congrArg IntLineEdge.pos h
    simp only [vadd_intLineEdge] at hp; omega
  finite_quotient_vertex := by
    refine Finite.of_surjective (fun _ : Unit ↦ WeightedDirectedGraph.quotVertexMk ℤ (0 : ℤ))
      fun q ↦ ⟨(), ?_⟩
    obtain ⟨x, rfl⟩ := WeightedDirectedGraph.quotVertexMk_surjective ℤ q
    simpa using (WeightedDirectedGraph.quotVertexMk_vadd ℤ x (0 : ℤ)).symm
  finite_quotient_edge := by
    refine Finite.of_surjective
      (fun b : Bool ↦ WeightedDirectedGraph.quotEdgeMk ℤ (⟨0, b⟩ : IntLineEdge)) fun qe ↦ ?_
    obtain ⟨⟨x, b⟩, rfl⟩ := WeightedDirectedGraph.quotEdgeMk_surjective ℤ qe
    refine ⟨b, ?_⟩
    have hx : (⟨x, b⟩ : IntLineEdge) = x +ᵥ (⟨0, b⟩ : IntLineEdge) := by simp
    rw [hx, WeightedDirectedGraph.quotEdgeMk_vadd]
  src_vadd _ _ := rfl
  tgt_vadd u e := by
    simp only [undirectedIntLine, vadd_intLineEdge]
    split_ifs <;> change _ = u + _ <;> omega
  weight_vadd _ _ := rfl

/-- Every edge of `undirectedIntLine` has unit weight `1`. -/
theorem undirectedIntLine_isUnweighted : undirectedIntLine.IsUnweighted := fun _ ↦ rfl

/-- `undirectedIntLine` is undirected via the edge-reversal involution `(x, b) ↦ (tgt, !b)`. -/
theorem undirectedIntLine_isUndirected : undirectedIntLine.IsUndirected := by
  refine ⟨fun e ↦ ⟨if e.dir then e.pos + 1 else e.pos - 1, !e.dir⟩, ?_, ?_, ?_, fun _ ↦ rfl⟩
  · rintro ⟨x, (_ | _)⟩ <;> simp
  · rintro ⟨x, (_ | _)⟩ <;> rfl
  · rintro ⟨x, (_ | _)⟩ <;> simp [undirectedIntLine]

/-- `undirectedIntLine` is strongly connected. -/
theorem undirectedIntLine_isStronglyConnected : undirectedIntLine.IsStronglyConnected := by
  rw [WeightedDirectedGraph.isStronglyConnected_iff_exists_walk]
  have hpos : ∀ (k : ℕ) (x : ℤ), ∃ p : undirectedIntLine.Walk, p.src = x ∧ p.tgt = x + k := by
    intro k
    induction k with
    | zero => exact fun x ↦ ⟨WeightedDirectedGraph.Walk.nil _ x, rfl, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨p, hps, hpt⟩ := ih (x + 1)
      refine ⟨WeightedDirectedGraph.Walk.cons ⟨x, true⟩ p
        (by simpa [undirectedIntLine] using hps.symm), rfl, ?_⟩
      rw [WeightedDirectedGraph.Walk.cons_tgt, hpt]; omega
  have hneg : ∀ (k : ℕ) (x : ℤ), ∃ p : undirectedIntLine.Walk, p.src = x ∧ p.tgt = x - k := by
    intro k
    induction k with
    | zero => exact fun x ↦ ⟨WeightedDirectedGraph.Walk.nil _ x, rfl, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨p, hps, hpt⟩ := ih (x - 1)
      refine ⟨WeightedDirectedGraph.Walk.cons ⟨x, false⟩ p
        (by simpa [undirectedIntLine] using hps.symm), rfl, ?_⟩
      rw [WeightedDirectedGraph.Walk.cons_tgt, hpt]; omega
  intro x y
  by_cases hxy : x ≤ y
  · obtain ⟨p, hps, hpt⟩ := hpos (y - x).toNat x
    exact ⟨p, hps, by omega⟩
  · obtain ⟨p, hps, hpt⟩ := hneg (x - y).toNat x
    exact ⟨p, hps, by omega⟩

section DimOneCounterexamples

private noncomputable def coordIntReal : LatticeReal ℤ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LatticeReal.basisCoordCLE (Module.Basis.singleton (Fin 1) ℤ)

private noncomputable def evalIntReal : LatticeReal ℤ →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).toLinearMap.comp coordIntReal.toLinearMap

private lemma evalIntReal_coeLattice (k : ℤ) :
    evalIntReal (LatticeReal.coeLattice ℤ k) = (k : ℝ) := by
  change coordIntReal (LatticeReal.coeLattice ℤ k) 0 = (k : ℝ)
  rw [coordIntReal, LatticeReal.basisCoordCLE_coeLattice_apply]
  have hrepr : (Module.Basis.singleton (Fin 1) ℤ).repr k 0 = k := by
    have hsum := (Module.Basis.singleton (Fin 1) ℤ).sum_repr k
    rw [Fin.sum_univ_one, Module.Basis.singleton_apply, zsmul_eq_mul, mul_one] at hsum
    exact hsum
  rw [hrepr]

private lemma eq_smul_coeLattice_one (z : LatticeReal ℤ) :
    z = evalIntReal z • LatticeReal.coeLattice ℤ 1 := by
  apply coordIntReal.injective
  ext i
  fin_cases i
  have h1 : coordIntReal (LatticeReal.coeLattice ℤ 1) 0 = 1 := by
    simpa [evalIntReal] using evalIntReal_coeLattice 1
  change coordIntReal z 0 = coordIntReal (evalIntReal z • LatticeReal.coeLattice ℤ 1) 0
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, h1, mul_one]
  rfl

private lemma walk_abs_disp_le_weight (p : undirectedIntLine.Walk) :
    |p.tgt - p.src| ≤ (p.weight : ℤ) := by
  rcases p with ⟨s, es, hchain, hhead⟩
  induction es generalizing s with
  | nil =>
    change |(WeightedDirectedGraph.Walk.nil undirectedIntLine s).tgt -
      (WeightedDirectedGraph.Walk.nil undirectedIntLine s).src| ≤
      ((WeightedDirectedGraph.Walk.nil undirectedIntLine s).weight : ℤ)
    simp
  | cons e es ih =>
    have hs : undirectedIntLine.src e = s := hhead e rfl
    subst hs
    have hstep : |undirectedIntLine.tgt e - undirectedIntLine.src e| = 1 := by
      rcases e with ⟨x, (_ | _)⟩ <;> simp [undirectedIntLine]
    cases es with
    | nil =>
      have hsingle : (⟨undirectedIntLine.src e, [e], hchain, hhead⟩ : undirectedIntLine.Walk) =
          WeightedDirectedGraph.Walk.single undirectedIntLine e := rfl
      rw [hsingle, WeightedDirectedGraph.Walk.single_src, WeightedDirectedGraph.Walk.single_tgt,
        WeightedDirectedGraph.Walk.single_weight]
      change |undirectedIntLine.tgt e - undirectedIntLine.src e| ≤ (1 : ℤ)
      omega
    | cons e₂ es' =>
      have hlink : undirectedIntLine.tgt e = undirectedIntLine.src e₂ :=
        (List.isChain_cons_cons.mp hchain).1
      let tailWalk : undirectedIntLine.Walk :=
        ⟨undirectedIntLine.src e₂, e₂ :: es', (List.isChain_cons_cons.mp hchain).2,
          fun _ h ↦ by simp only [List.head?_cons, Option.some.injEq] at h; subst h; rfl⟩
      have hlink' : undirectedIntLine.tgt e = tailWalk.src := hlink
      have hcons : (⟨undirectedIntLine.src e, e :: e₂ :: es', hchain, hhead⟩ :
          undirectedIntLine.Walk) = WeightedDirectedGraph.Walk.cons e tailWalk hlink' := rfl
      rw [hcons, WeightedDirectedGraph.Walk.cons_src, WeightedDirectedGraph.Walk.cons_tgt,
        WeightedDirectedGraph.Walk.cons_weight]
      have htail : |tailWalk.tgt - tailWalk.src| ≤ (tailWalk.weight : ℤ) :=
        ih tailWalk.start tailWalk.valid.1 tailWalk.valid.2
      have hsrc_tail : tailWalk.src = undirectedIntLine.tgt e := hlink.symm
      have hew : undirectedIntLine.edgeWeight e = 1 := rfl
      rw [hew, Nat.cast_add, Nat.cast_one]
      have htri : |tailWalk.tgt - undirectedIntLine.src e| ≤
          |tailWalk.tgt - tailWalk.src| + |undirectedIntLine.tgt e - undirectedIntLine.src e| := by
        rw [hsrc_tail]
        simpa [sub_add_sub_cancel] using
          abs_add_le (tailWalk.tgt - undirectedIntLine.tgt e)
            (undirectedIntLine.tgt e - undirectedIntLine.src e)
      omega

private lemma cycleNorm_undirectedIntLine_pos_neg :
    LatticeReal.coeLattice ℤ 1 ∈ Set.range (undirectedIntLine.cycleNormMap ℤ) ∧
      -LatticeReal.coeLattice ℤ 1 ∈ Set.range (undirectedIntLine.cycleNormMap ℤ) := by
  have hmk : ∀ (b : Bool),
      ∃ q : (undirectedIntLine.quotientGraph ℤ).cycles,
        undirectedIntLine.cycleNormMap ℤ q =
          LatticeReal.coeLattice ℤ (if b then 1 else -1) := by
    intro b
    let p : undirectedIntLine.Walk := WeightedDirectedGraph.Walk.single undirectedIntLine ⟨0, b⟩
    let q : (undirectedIntLine.quotientGraph ℤ).Walk := p.toQuotient ℤ
    have hsub : Subsingleton (WeightedDirectedGraph.QuotVertex ℤ ℤ) :=
      ⟨fun a c ↦ by
        obtain ⟨x, rfl⟩ := WeightedDirectedGraph.quotVertexMk_surjective ℤ a
        obtain ⟨y, rfl⟩ := WeightedDirectedGraph.quotVertexMk_surjective ℤ c
        have hx : WeightedDirectedGraph.quotVertexMk ℤ x =
            WeightedDirectedGraph.quotVertexMk ℤ 0 := by
          simpa using WeightedDirectedGraph.quotVertexMk_vadd ℤ x (0 : ℤ)
        have hy : WeightedDirectedGraph.quotVertexMk ℤ y =
            WeightedDirectedGraph.quotVertexMk ℤ 0 := by
          simpa using WeightedDirectedGraph.quotVertexMk_vadd ℤ y (0 : ℤ)
        exact hx.trans hy.symm⟩
    have hq_cyc : q.IsCycle := by
      rw [WeightedDirectedGraph.Walk.isCycle_def]
      refine ⟨?_, Subsingleton.elim _ _, ?_⟩ <;> simp [q, p]
    let Φ : ℤ → LatticeReal ℤ := LatticeReal.coeLattice ℤ
    have hΦ : WeightedDirectedGraph.IsPeriodicRealization ℤ Φ := fun u x ↦ map_add _ u x
    have hdisp : LatticeReal.coeLattice ℤ (undirectedIntLine.cycleDisplacement ℤ q hq_cyc) =
        LatticeReal.coeLattice ℤ (if b then 1 else -1) := by
      rw [undirectedIntLine.cycleDisplacement_def,
        undirectedIntLine.coeLattice_homologyMap Φ hΦ]
      change undirectedIntLine.chainRealizationMap ℤ Φ hΦ (p.toQuotient ℤ).toChain = _
      rw [undirectedIntLine.chainRealizationMap_toChain Φ hΦ p,
        WeightedDirectedGraph.walkVec_def]
      cases b <;> simp [p, Φ, undirectedIntLine]
    have hw1 : q.weight = 1 := by
      rw [WeightedDirectedGraph.Walk.toQuotient_weight ℤ p]
      rfl
    refine ⟨⟨q, hq_cyc⟩, ?_⟩
    rw [undirectedIntLine.cycleNormMap_def ℤ]
    change (q.weight : ℝ)⁻¹ •
      LatticeReal.coeLattice ℤ (undirectedIntLine.cycleDisplacement ℤ q hq_cyc) = _
    rw [hw1, hdisp]
    simp
  obtain ⟨q_pos, hq_pos⟩ := hmk true
  obtain ⟨q_neg, hq_neg⟩ := hmk false
  exact ⟨⟨q_pos, by simpa using hq_pos⟩, ⟨q_neg, by simpa using hq_neg⟩⟩

/-- Growth polytope of `undirectedIntLine`: the symmetric unit segment
`[-e₁, e₁] = {z | -1 ≤ evalIntReal z ∧ evalIntReal z ≤ 1}` where `e₁ = coeLattice ℤ 1`. -/
theorem growthPolytope_undirectedIntLine :
    undirectedIntLine.growthPolytope ℤ =
      segment ℝ (-LatticeReal.coeLattice ℤ 1) (LatticeReal.coeLattice ℤ 1) := by
  let e₁ := LatticeReal.coeLattice ℤ 1
  obtain ⟨he₁_mem, hne₁_mem⟩ := cycleNorm_undirectedIntLine_pos_neg
  refine Set.Subset.antisymm ?_ ?_
  · rw [undirectedIntLine.growthPolytope_def ℤ]
    refine convexHull_min ?_ (convex_segment (-e₁) e₁)
    rintro z (⟨⟨q_walk, hq_mem⟩, rfl⟩ | rfl)
    · have hq_cyc : q_walk.IsCycle := hq_mem
      obtain ⟨x, hx⟩ := WeightedDirectedGraph.quotVertexMk_surjective ℤ q_walk.src
      let p := undirectedIntLine.liftWalk ℤ q_walk x hx.symm
      let Φ : ℤ → LatticeReal ℤ := LatticeReal.coeLattice ℤ
      have hΦ : WeightedDirectedGraph.IsPeriodicRealization ℤ Φ := fun u y ↦ map_add _ u y
      have hdisp : LatticeReal.coeLattice ℤ
          (undirectedIntLine.cycleDisplacement ℤ q_walk hq_cyc) =
          LatticeReal.coeLattice ℤ (p.tgt - p.src) := by
        rw [undirectedIntLine.cycleDisplacement_def,
          undirectedIntLine.coeLattice_homologyMap Φ hΦ]
        change undirectedIntLine.chainRealizationMap ℤ Φ hΦ q_walk.toChain = _
        rw [← undirectedIntLine.toQuotient_liftWalk q_walk x hx.symm,
          undirectedIntLine.chainRealizationMap_toChain Φ hΦ p,
          WeightedDirectedGraph.walkVec_def, map_sub]
      have hw_eq : p.weight = q_walk.weight := undirectedIntLine.weight_liftWalk q_walk x hx.symm
      have habs : |p.tgt - p.src| ≤ (q_walk.weight : ℤ) := hw_eq ▸ walk_abs_disp_le_weight p
      have hw_pos : (0 : ℝ) < (q_walk.weight : ℝ) :=
        Nat.cast_pos.mpr (undirectedIntLine.cycle_weight_pos ⟨q_walk, hq_mem⟩)
      let c : ℝ := ((p.tgt - p.src : ℤ) : ℝ) / (q_walk.weight : ℝ)
      have hc_le : |c| ≤ 1 := by
        dsimp only [c]
        rw [abs_div, abs_of_pos hw_pos, div_le_one hw_pos]
        exact_mod_cast habs
      have hc_bounds := abs_le.mp hc_le
      have hnorm_eq : undirectedIntLine.cycleNormMap ℤ ⟨q_walk, hq_mem⟩ = c • e₁ := by
        rw [eq_smul_coeLattice_one (undirectedIntLine.cycleNormMap ℤ ⟨q_walk, hq_mem⟩)]
        congr 1
        rw [undirectedIntLine.cycleNormMap_def ℤ, map_smul]
        change (q_walk.weight : ℝ)⁻¹ •
          evalIntReal (LatticeReal.coeLattice ℤ
            (undirectedIntLine.cycleDisplacement ℤ q_walk hq_cyc)) = c
        rw [hdisp, evalIntReal_coeLattice, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
      rw [hnorm_eq, segment_eq_image]
      refine ⟨(1 + c) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only [e₁]
      module
    · rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only [e₁]
      module
  · rw [undirectedIntLine.growthPolytope_def ℤ, ← convexHull_pair]
    refine convexHull_mono ?_
    rintro z (rfl | rfl)
    · exact Set.mem_union_left _ hne₁_mem
    · exact Set.mem_union_left _ he₁_mem

/-- `{LatticeReal.coeLattice ℤ 1}` is a facet of `undirectedIntLine.growthPolytope ℤ`. -/
theorem isFacet_singleton_pos_undirectedIntLine :
    IsFacet (undirectedIntLine.growthPolytope ℤ) {LatticeReal.coeLattice ℤ 1} := by
  let e₁ := LatticeReal.coeLattice ℤ 1
  have hP_poly : IsPolytope (undirectedIntLine.growthPolytope ℤ) :=
    undirectedIntLine.isPolytope_growthPolytope
  have hP_le : ∀ x ∈ undirectedIntLine.growthPolytope ℤ, evalIntReal x ≤ 1 := by
    intro x hx
    rw [growthPolytope_undirectedIntLine, segment_eq_image] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    change evalIntReal ((1 - t) • (-e₁) + t • e₁) ≤ 1
    rw [map_add, map_smul, map_neg, map_smul, evalIntReal_coeLattice]
    simp only [Int.cast_one, smul_eq_mul]
    linarith
  have he₁_mem : e₁ ∈ undirectedIntLine.growthPolytope ℤ := by
    rw [growthPolytope_undirectedIntLine]
    exact right_mem_segment ℝ (-e₁) e₁
  have hface : IsFace (undirectedIntLine.growthPolytope ℤ) {e₁} := by
    rw [← isFace_image_continuousLinearEquiv coordIntReal]
    have hPe : IsPolytope ((coordIntReal : _ → _) '' undirectedIntLine.growthPolytope ℤ) :=
      hP_poly.image_linearMap coordIntReal.toLinearMap
    rw [Set.image_singleton, hPe.isFace_iff_convex_and_isExtreme]
    refine ⟨convex_singleton (coordIntReal e₁),
      ⟨Set.singleton_subset_iff.mpr ⟨e₁, he₁_mem, rfl⟩, ?_⟩⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ y hy hseg
    rw [Set.mem_singleton_iff] at hy ⊢
    subst hy
    obtain ⟨a, b, ha, hb, hab, heq_coord⟩ := hseg
    rw [← map_smul, ← map_smul, ← map_add] at heq_coord
    have heq : a • x₁ + b • x₂ = e₁ := coordIntReal.injective heq_coord
    have h1 := hP_le x₁ hx₁
    have h2 := hP_le x₂ hx₂
    have hev := congrArg evalIntReal heq
    rw [map_add, map_smul, map_smul, evalIntReal_coeLattice] at hev
    simp only [Int.cast_one, smul_eq_mul] at hev
    have hx₁_1 : evalIntReal x₁ = 1 := by nlinarith
    exact congrArg coordIntReal (by rw [eq_smul_coeLattice_one x₁, hx₁_1, one_smul])
  have hne_P : ({e₁} : Set (LatticeReal ℤ)) ≠ undirectedIntLine.growthPolytope ℤ := by
    intro hEq
    have hneg_mem : -e₁ ∈ ({e₁} : Set (LatticeReal ℤ)) := by
      rw [hEq, growthPolytope_undirectedIntLine]
      exact left_mem_segment ℝ (-e₁) e₁
    have hev := congrArg evalIntReal (Set.mem_singleton_iff.mp hneg_mem)
    rw [map_neg, evalIntReal_coeLattice] at hev
    norm_num at hev
  have hdim_P : affineDim (undirectedIntLine.growthPolytope ℤ) = 1 := by
    rw [affineDim_eq_finrank_of_zero_mem_interior
      (undirectedIntLine.zero_mem_interior_growthPolytope undirectedIntLine_isStronglyConnected)]
    exact undirectedIntLine.finrank_latticeReal
  have hdim_e₁ : affineDim ({LatticeReal.coeLattice ℤ 1} : Set (LatticeReal ℤ)) = 0 := by
    rw [affineDim_def, vectorSpan_singleton, finrank_bot]
  exact Convex.isFacet_iff.mpr ⟨hface, Set.singleton_nonempty e₁, hne_P, by omega⟩

/-- At `n = 1`, `literalBoundaryHalfspaces ℤ {v} v = ∅` because `(affineSpan ℝ {v}).direction = ⊥`
admits no non-constant linear functional. -/
theorem literalBoundaryHalfspaces_undirectedIntLine_eq_empty :
    WeightedDirectedGraph.literalBoundaryHalfspaces ℤ
      ({LatticeReal.coeLattice ℤ 1} : Set (LatticeReal ℤ)) (LatticeReal.coeLattice ℤ 1) = ∅ := by
  ext H
  simp only [WeightedDirectedGraph.mem_literalBoundaryHalfspaces_iff ℤ,
    WeightedDirectedGraph.isClosedSubspaceHalfspace_def, Set.mem_empty_iff_false, iff_false,
    not_and]
  rintro ⟨φ, _, ⟨d, hd, hφd⟩, _⟩ _
  rw [direction_affineSpan, vectorSpan_singleton, Submodule.mem_bot] at hd
  exact hφd (by rw [hd, map_zero])

/-- At `n = 1`, `undirectedIntLine.literalFacetHalfspaceCuts ℤ {e₁} e₁ = ∅`. -/
theorem literalFacetHalfspaceCuts_undirectedIntLine_eq_empty :
    undirectedIntLine.literalFacetHalfspaceCuts ℤ
      ({LatticeReal.coeLattice ℤ 1} : Set (LatticeReal ℤ)) (LatticeReal.coeLattice ℤ 1) = ∅ := by
  rw [undirectedIntLine.literalFacetHalfspaceCuts_def ℤ,
    literalBoundaryHalfspaces_undirectedIntLine_eq_empty, Set.image_empty]

/-- **Counterexample (`n = 1`, literal Lemma 4.3 `\label{lem:H}`)** — On the strongly connected
unweighted undirected 1-dimensional periodic graph `undirectedIntLine`, the facet
`σPos = {coeLattice ℤ 1}` and vertex `v = coeLattice ℤ 1 ∈ σPos` have empty literal minimal cut
family `H''_lit = ∅`, so `v ∉ convexHull ℝ (u '' H''_lit) = ∅`. -/
theorem exists_counterexample_dim_one_literal_lem_H :
    let σPos : Set (LatticeReal ℤ) := {LatticeReal.coeLattice ℤ 1}
    let v : LatticeReal ℤ := LatticeReal.coeLattice ℤ 1
    let minLit := {F ∈ undirectedIntLine.literalFacetHalfspaceCuts ℤ σPos v |
      ∀ F' ∈ undirectedIntLine.literalFacetHalfspaceCuts ℤ σPos v, F' ⊆ F → F ⊆ F'}
    undirectedIntLine.IsStronglyConnected ∧ undirectedIntLine.IsUnweighted ∧
      undirectedIntLine.IsUndirected ∧ IsFacet (undirectedIntLine.growthPolytope ℤ) σPos ∧
      v ∈ σPos ∧ ∃ u : Set (LatticeReal ℤ) → LatticeReal ℤ,
        (∀ F ∈ minLit, u F ∈ F) ∧ v ∉ convexHull ℝ (u '' minLit) := by
  refine ⟨undirectedIntLine_isStronglyConnected, undirectedIntLine_isUnweighted,
    undirectedIntLine_isUndirected, isFacet_singleton_pos_undirectedIntLine, rfl, fun _ ↦ 0, ?_, ?_⟩
  · intro F hF
    rw [literalFacetHalfspaceCuts_undirectedIntLine_eq_empty] at hF
    exact False.elim hF.1
  · have hemp : {F ∈ undirectedIntLine.literalFacetHalfspaceCuts ℤ
        ({LatticeReal.coeLattice ℤ 1} : Set (LatticeReal ℤ)) (LatticeReal.coeLattice ℤ 1) |
        ∀ F' ∈ undirectedIntLine.literalFacetHalfspaceCuts ℤ
          ({LatticeReal.coeLattice ℤ 1} : Set (LatticeReal ℤ)) (LatticeReal.coeLattice ℤ 1),
          F' ⊆ F → F ⊆ F'} = ∅ := by
      ext F; simp [literalFacetHalfspaceCuts_undirectedIntLine_eq_empty]
    rw [hemp, Set.image_empty, convexHull_empty]
    exact Set.notMem_empty _

/-- **Counterexample (`n = 1`, literal Lemma 4.5 `\label{lem:r}`)** — On `undirectedIntLine` with
facet `σPos = {coeLattice ℤ 1}`, rational cycle-adapted triangulation `T = {σPos}`, `Δ = σPos ∈ T`,
and `v = coeLattice ℤ 1 ∈ Δ.extremePoints ℝ`, replacing `minFacetHalfspaceCuts` by literal minimal
cuts makes the threshold hypothesis vacuously true for `a = 0`, refuting both literal Condition
`(R)` and literal Condition `(S)` for every `cpx_v > 0` and every `r, s`. -/
theorem exists_counterexample_dim_one_literal_lem_r :
    let σPos : Set (LatticeReal ℤ) := {LatticeReal.coeLattice ℤ 1}
    let v : LatticeReal ℤ := LatticeReal.coeLattice ℤ 1
    let T : Set (Set (LatticeReal ℤ)) := {σPos}
    let minLit := {F ∈ undirectedIntLine.literalFacetHalfspaceCuts ℤ σPos v |
      ∀ F' ∈ undirectedIntLine.literalFacetHalfspaceCuts ℤ σPos v, F' ⊆ F → F ⊆ F'}
    WeightedDirectedGraph.IsRationalTriangulation ℤ σPos T ∧
      undirectedIntLine.IsCycleAdaptedTriangulation ℤ σPos T ∧
      v ∈ σPos.extremePoints ℝ ∧
      (¬ ∃ (cpx_v : ℕ) (r : Set (LatticeReal ℤ) → ℕ), 0 < cpx_v ∧
        ∀ a : (undirectedIntLine.quotientGraph ℤ).cycles → ℕ,
          (∀ F ∈ minLit, r F < ∑ q ∈ undirectedIntLine.cyclesInFinset ℤ F, a q * q.1.weight) →
          ∃ b : (undirectedIntLine.quotientGraph ℤ).cycles → ℕ,
            (∀ q, 0 < b q → q ∈ undirectedIntLine.cyclesIn ℤ σPos ∧ 0 < a q) ∧
            LatticeReal.coeLattice ℤ
              (∑ q ∈ undirectedIntLine.cyclesInFinset ℤ σPos,
                b q • undirectedIntLine.cycleDisplacement ℤ q.1 q.2) = (cpx_v : ℝ) • v) ∧
      (¬ ∃ (cpx_v : ℕ) (s : Set (LatticeReal ℤ) → ℕ), 0 < cpx_v ∧
        ∀ a : (undirectedIntLine.quotientGraph ℤ).cycles → ℕ,
          (∀ F ∈ minLit, s F < ∑ q ∈ undirectedIntLine.cyclesInFinset ℤ F, a q * q.1.weight) →
          ∃ b : (undirectedIntLine.quotientGraph ℤ).cycles → ℕ,
            (∀ q, 0 < b q → q ∈ undirectedIntLine.cyclesIn ℤ σPos) ∧
            (∀ q ∈ undirectedIntLine.cyclesIn ℤ σPos, b q ≤ a q) ∧
            LatticeReal.coeLattice ℤ
              (∑ q ∈ undirectedIntLine.cyclesInFinset ℤ σPos,
                b q • undirectedIntLine.cycleDisplacement ℤ q.1 q.2) = (cpx_v : ℝ) • v) := by
  let v : LatticeReal ℤ := LatticeReal.coeLattice ℤ 1
  let σPos : Set (LatticeReal ℤ) := {v}
  have hdim0 : affineDim σPos = 0 := by rw [affineDim_def, vectorSpan_singleton, finrank_bot]
  have hsimp0 : IsAffineSimplexOfDim (affineDim σPos) σPos := by
    rw [hdim0]
    have _ : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨⟨fun _ : Fin (0 + 1) ↦ v, affineIndependent_of_subsingleton ℝ _⟩, ?_⟩
    ext z; simp [Affine.Simplex.closedSimplex_def, σPos]
  have hT_poly : IsPolytopeTriangulation σPos {σPos} := isPolytopeTriangulation_singleton hsimp0
  have hT_rat : WeightedDirectedGraph.IsRationalTriangulation ℤ σPos {σPos} :=
    (WeightedDirectedGraph.isRationalTriangulation_def ℤ σPos {σPos}).mpr
      ⟨hT_poly, fun Δ hΔ x hx ↦ by
        rw [Set.mem_singleton_iff.mp hΔ, extremePoints_singleton, Set.mem_singleton_iff] at hx
        exact hx ▸ LatticeReal.coeLattice_mem_ratSpan 1⟩
  have hT_adapt : undirectedIntLine.IsCycleAdaptedTriangulation ℤ σPos {σPos} :=
    (undirectedIntLine.isCycleAdaptedTriangulation_def ℤ σPos {σPos}).mpr fun Δ hΔ F hF ↦ by
      rw [Set.mem_singleton_iff.mp hΔ]
      rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · rw [convexHull_empty, Set.inter_empty]
        exact Convex.isFace_empty σPos
      · have hxv : x = v := (hF hx).2
        have hsub : σPos ⊆ convexHull ℝ F := by
          intro y hy; rw [Set.mem_singleton_iff.mp hy, ← hxv]; exact subset_convexHull ℝ F hx
        rw [Set.inter_eq_left.mpr hsub]
        exact isFace_self σPos
  have hv_ext : v ∈ σPos.extremePoints ℝ := by simp [σPos]
  have hne_cpx : ∀ cpx_v : ℕ, 0 < cpx_v → (0 : LatticeReal ℤ) ≠ (cpx_v : ℝ) • v := by
    intro cpx_v hcpx hEq
    have hev := congrArg evalIntReal hEq
    rw [map_zero, map_smul, evalIntReal_coeLattice, Int.cast_one, smul_eq_mul, mul_one] at hev
    exact (Nat.cast_pos.mpr hcpx).ne hev
  refine ⟨hT_rat, hT_adapt, hv_ext, ?_, ?_⟩
  · rintro ⟨cpx_v, r, hcpx_pos, hR⟩
    obtain ⟨b, hb_pos, hb_eq⟩ := hR (fun _ ↦ 0) fun F hF ↦ by
      rw [literalFacetHalfspaceCuts_undirectedIntLine_eq_empty] at hF
      exact False.elim hF.1
    have hsum0 : ∑ q ∈ undirectedIntLine.cyclesInFinset ℤ σPos,
        b q • undirectedIntLine.cycleDisplacement ℤ q.1 q.2 = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        have hbq0 : b q = 0 := Nat.eq_zero_of_not_pos fun hp ↦ Nat.not_lt_zero 0 (hb_pos q hp).2
        rw [hbq0, zero_smul]
    rw [hsum0, map_zero] at hb_eq
    exact hne_cpx cpx_v hcpx_pos hb_eq
  · rintro ⟨cpx_v, s, hcpx_pos, hS⟩
    obtain ⟨b, _, hb_le, hb_eq⟩ := hS (fun _ ↦ 0) fun F hF ↦ by
      rw [literalFacetHalfspaceCuts_undirectedIntLine_eq_empty] at hF
      exact False.elim hF.1
    have hsum0 : ∑ q ∈ undirectedIntLine.cyclesInFinset ℤ σPos,
        b q • undirectedIntLine.cycleDisplacement ℤ q.1 q.2 = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        have hbq0 : b q = 0 := Nat.le_zero.mp
          (hb_le q ((undirectedIntLine.mem_cyclesIn_iff ℤ).mpr
            ((undirectedIntLine.mem_cyclesInFinset_iff ℤ).mp hq)))
        rw [hbq0, zero_smul]
    rw [hsum0, map_zero] at hb_eq
    exact hne_cpx cpx_v hcpx_pos hb_eq

/-- **Counterexample (`n = 1`, Lemma 4.7 `\label{lem:sep}`)** — On `undirectedIntLine` with facet
`σPos = {coeLattice ℤ 1}`, rational cycle-adapted triangulation `T = {σPos}`, `Δ = σPos ∈ T`,
`v = coeLattice ℤ 1 ∈ Δ.extremePoints ℝ`, and `F' = ∅ ⊆ Im(ν) ∩ σPos`, one has `v ∉ conv(F')`, yet
`affineSpan ℝ σPos` admits no closed half-space `H'` at all. -/
theorem exists_counterexample_dim_one_lem_sep :
    let σPos : Set (LatticeReal ℤ) := {LatticeReal.coeLattice ℤ 1}
    let v : LatticeReal ℤ := LatticeReal.coeLattice ℤ 1
    let T : Set (Set (LatticeReal ℤ)) := {σPos}
    let F' : Set (LatticeReal ℤ) := ∅
    IsFacet (undirectedIntLine.growthPolytope ℤ) σPos ∧
      WeightedDirectedGraph.IsRationalTriangulation ℤ σPos T ∧
      undirectedIntLine.IsCycleAdaptedTriangulation ℤ σPos T ∧
      v ∈ σPos.extremePoints ℝ ∧ F' ⊆ Set.range (undirectedIntLine.cycleNormMap ℤ) ∩ σPos ∧
      v ∉ convexHull ℝ F' ∧
      ¬ ∃ H' : Set (LatticeReal ℤ),
          WeightedDirectedGraph.IsClosedSubspaceHalfspace (affineSpan ℝ σPos) H' ∧
          v ∉ H' ∧ Disjoint (intrinsicInterior ℝ σPos) H' ∧ F' ⊆ H' := by
  obtain ⟨hT_rat, hT_adapt, hv_ext, _, _⟩ := exists_counterexample_dim_one_literal_lem_r
  refine ⟨isFacet_singleton_pos_undirectedIntLine, hT_rat, hT_adapt, hv_ext, Set.empty_subset _,
    by simp, ?_⟩
  rintro ⟨H', hH'_hs, _, _, _⟩
  rw [WeightedDirectedGraph.isClosedSubspaceHalfspace_def] at hH'_hs
  obtain ⟨φ, _, ⟨d, hd, hφd⟩, _⟩ := hH'_hs
  rw [direction_affineSpan, vectorSpan_singleton, Submodule.mem_bot] at hd
  exact hφd (by rw [hd, map_zero])

end DimOneCounterexamples

/-! ### 3. Cycle-Multiplicity Bounds `(R)` and `(S)` (Lemma 4.5, `\label{lem:r}`) -/

section CycleMultiplicityHelpers

private lemma exists_le_sum_eq {α : Type*} (C : Finset α) (f' : α → ℕ) {c : ℕ}
    (hc : c ≤ ∑ q ∈ C, f' q) :
    ∃ f : α → ℕ, (∀ q, q ∉ C → f q = 0) ∧ (∀ q ∈ C, f q ≤ f' q) ∧ ∑ q ∈ C, f q = c := by
  classical
  induction C using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.sum_empty, Nat.le_zero] at hc
    exact ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h), hc.symm⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx] at hc
    let fx : ℕ := min c (f' x)
    have hrem : c - fx ≤ ∑ q ∈ s, f' q := by dsimp [fx]; omega
    obtain ⟨g, hg_out, hg_le, hg_sum⟩ := ih hrem
    let f : α → ℕ := fun q ↦ if q = x then fx else g q
    refine ⟨f, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_⟩
    · have hqx : q ≠ x := fun hEq ↦ hq (hEq ▸ Finset.mem_insert_self x s)
      have hqs : q ∉ s := fun hs ↦ hq (Finset.mem_insert_of_mem hs)
      simp [f, hqx, hg_out q hqs]
    · rcases Finset.mem_insert.mp hq with rfl | hqs
      · simp [f, fx]
      · have hqx : q ≠ x := fun hEq ↦ hx (hEq ▸ hqs)
        simpa [f, hqx] using hg_le q hqs
    · rw [Finset.sum_insert hx]
      have hsum_s : ∑ q ∈ s, f q = ∑ q ∈ s, g q := Finset.sum_congr rfl fun q hqs ↦ by
        have hqx : q ≠ x := fun hEq ↦ hx (hEq ▸ hqs)
        simp [f, hqx]
      rw [hsum_s, hg_sum]
      simp only [f, ↓reduceIte, fx]
      omega

private lemma exists_sub_multiplicity_preserving_support {α β : Type*}
    (C : Finset α) (supp : α → β) (a : α → ℕ) {c : ℕ}
    (hc : c + (supp '' (C : Set α)).ncard ≤ ∑ q ∈ C, a q) :
    ∃ f : α → ℕ, (∀ q, q ∉ C → f q = 0) ∧ (∀ q ∈ C, f q ≤ a q) ∧ ∑ q ∈ C, f q = c ∧
      ∀ q ∈ C, 0 < f q → ∃ q' ∈ C, f q' < a q' ∧ supp q = supp q' := by
  classical
  let C_pos := C.filter fun q ↦ 0 < a q
  let S_pos : Set β := supp '' (C_pos : Set α)
  have hS_sub : S_pos ⊆ supp '' (C : Set α) :=
    Set.image_mono (Finset.coe_subset.mpr (Finset.filter_subset _ C))
  have hC_img_fin : (supp '' (C : Set α)).Finite := C.finite_toSet.image supp
  have hS_fin : S_pos.Finite := hC_img_fin.subset hS_sub
  let S_fin : Finset β := hS_fin.toFinset
  have hcard_le : S_fin.card ≤ (supp '' (C : Set α)).ncard := by
    rw [← Set.ncard_coe_finset, hS_fin.coe_toFinset]
    exact Set.ncard_le_ncard hS_sub hC_img_fin
  have hex_rep : ∀ s : S_fin, ∃ q ∈ C_pos, supp q = s.1 := fun s ↦ by
    obtain ⟨q, hq, hsq⟩ := hS_fin.mem_toFinset.mp s.2
    exact ⟨q, hq, hsq⟩
  choose rep hrep_mem hrep_supp using hex_rep
  have hrep_inj : Function.Injective rep := fun s₁ s₂ hEq ↦
    Subtype.ext ((hrep_supp s₁).symm.trans ((congrArg supp hEq).trans (hrep_supp s₂)))
  let R : Finset α := S_fin.attach.image rep
  have hRC_pos : R ⊆ C_pos := by
    intro q hq
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hq
    exact hrep_mem s
  have hRC : R ⊆ C := hRC_pos.trans (Finset.filter_subset _ C)
  have hR_card : R.card = S_fin.card := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_attach]
  let f' : α → ℕ := fun q ↦ if q ∈ R then a q - 1 else a q
  have hsum_f' : (∑ q ∈ C, f' q) + R.card = ∑ q ∈ C, a q := by
    rw [← Finset.sum_sdiff hRC, ← Finset.sum_sdiff (s₁ := R) (s₂ := C) hRC]
    have hdiff_eq : ∑ q ∈ C \ R, f' q = ∑ q ∈ C \ R, a q :=
      Finset.sum_congr rfl fun q hq ↦ by simp [f', (Finset.mem_sdiff.mp hq).2]
    have hR_eq : (∑ q ∈ R, f' q) + R.card = ∑ q ∈ R, a q := by
      have h1 : R.card = ∑ _q ∈ R, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hpos : 0 < a q := (Finset.mem_filter.mp (hRC_pos hq)).2
      simp only [f', hq, ↓reduceIte]
      omega
    omega
  have hc_le : c ≤ ∑ q ∈ C, f' q := by omega
  obtain ⟨f, hf_out, hf_le', hf_sum⟩ := exists_le_sum_eq C f' hc_le
  refine ⟨f, hf_out, fun q hq ↦ (hf_le' q hq).trans (by dsimp [f']; split_ifs <;> omega),
    hf_sum, fun q hq hfq_pos ↦ ?_⟩
  have haq_pos : 0 < a q := lt_of_lt_of_le hfq_pos
    ((hf_le' q hq).trans (by dsimp [f']; split_ifs <;> omega))
  have hq_pos : q ∈ C_pos := Finset.mem_filter.mpr ⟨hq, haq_pos⟩
  have hsupp_mem : supp q ∈ S_fin := hS_fin.mem_toFinset.mpr ⟨q, hq_pos, rfl⟩
  let q' := rep ⟨supp q, hsupp_mem⟩
  have hq'_R : q' ∈ R := Finset.mem_image_of_mem rep (Finset.mem_attach _ _)
  have hq'_C : q' ∈ C := hRC hq'_R
  have haq'_pos : 0 < a q' := (Finset.mem_filter.mp (hRC_pos hq'_R)).2
  have hfq'_le : f q' ≤ a q' - 1 := by simpa [f', hq'_R] using hf_le' q' hq'_C
  exact ⟨q', hq'_C, by omega, (hrep_supp ⟨supp q, hsupp_mem⟩).symm⟩

end CycleMultiplicityHelpers

namespace WeightedDirectedGraph

section CycleMultiplicityProofs

variable {V E L : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
  (G : WeightedDirectedGraph V E) {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

/-- Existence of a positive integer scale `k` satisfying `G.IsCpxScale L σ v k` whenever
`v ∈ LatticeReal.ratSpan L` (first step of Lemma 4.5, `\label{lem:r}`). -/
theorem exists_isCpxScale (σ : Set (LatticeReal L)) {v : LatticeReal L}
    (hv_rat : v ∈ LatticeReal.ratSpan L) :
    ∃ k : ℕ, G.IsCpxScale L σ v k := by
  classical
  have _ : Module.Free ℤ L := hG_per.free_lattice
  have _ : Module.Finite ℤ L := hG_per.finite_lattice
  have hex_single : ∀ Gc : Finset (G.quotientGraph L).cycles,
      v ∈ convexHull ℝ ((Gc : Set (G.quotientGraph L).cycles).image (G.cycleNormMap L)) →
      ∃ k_Gc : ℕ, 0 < k_Gc ∧ ∃ c : (G.quotientGraph L).cycles → ℕ,
        LatticeReal.coeLattice L (∑ q ∈ Gc, c q • G.cycleDisplacement L q.1 q.2) =
          (k_Gc : ℝ) • v := by
    intro Gc hv_conv
    let U : Finset (LatticeReal L) := Gc.image (G.cycleNormMap L)
    have hU_coe : (U : Set (LatticeReal L)) =
        (Gc : Set (G.quotientGraph L).cycles).image (G.cycleNormMap L) := Finset.coe_image
    rw [← hU_coe, Finset.mem_convexHull'] at hv_conv
    obtain ⟨w₀, hw₀_nn, hw₀_sum, hw₀_comb⟩ := hv_conv
    obtain ⟨Gu, w, hGu_U, _, hGu_ind, hw_pos, hw_sum, hw_comb⟩ :=
      caratheodory_affineIndependent_finset U hw₀_nn hw₀_sum hw₀_comb
    have hGu_rat : (Gu : Set (LatticeReal L)) ⊆ (LatticeReal.ratSpan L : Set _) := by
      intro u hu
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (hGu_U hu)
      exact G.cycleNormMap_mem_ratSpan q
    have hw_rat := ratSpan_affineIndependent_weights_mem_rat hGu_rat hGu_ind hv_rat hw_sum hw_comb
    choose q_rat hq_rat using fun x : Gu ↦ hw_rat x.1 x.2
    have hex_cyc : ∀ x : Gu, ∃ q ∈ Gc, G.cycleNormMap L q = x.1 :=
      fun x ↦ Finset.mem_image.mp (hGu_U x.2)
    choose cycOf hcyc_mem hcyc_norm using hex_cyc
    have hcyc_inj : Function.Injective cycOf := fun x₁ x₂ hEq ↦
      Subtype.ext ((hcyc_norm x₁).symm.trans ((congrArg (G.cycleNormMap L) hEq).trans
        (hcyc_norm x₂)))
    let factor : Gu → ℕ := fun x ↦ (q_rat x).den * (cycOf x).1.weight
    have hfac_pos : ∀ x : Gu, 0 < factor x := fun x ↦
      Nat.mul_pos (q_rat x).pos (G.cycle_weight_pos (cycOf x))
    let D : ℕ := ∏ x : Gu, factor x
    have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ hfac_pos x
    let mult : Gu → ℕ := fun x ↦ (q_rat x).num.natAbs * (D / factor x)
    let c : (G.quotientGraph L).cycles → ℕ := fun q ↦
      if h : ∃ x : Gu, cycOf x = q then mult h.choose else 0
    have hc_cyc : ∀ x : Gu, c (cycOf x) = mult x := fun x ↦ by
      have hex : ∃ x' : Gu, cycOf x' = cycOf x := ⟨x, rfl⟩
      simp only [c, hex, ↓reduceDIte]
      exact congrArg mult (hcyc_inj hex.choose_spec)
    refine ⟨D, hD_pos, c, ?_⟩
    have hsum_eq : ∑ q ∈ Gc, c q • G.cycleDisplacement L q.1 q.2 =
        ∑ x : Gu, mult x • G.cycleDisplacement L (cycOf x).1 (cycOf x).2 := by
      let Gc_sub : Finset (G.quotientGraph L).cycles := Finset.univ.image cycOf
      have hsub_Gc : Gc_sub ⊆ Gc := fun q hq ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq; exact hcyc_mem x
      rw [← Finset.sum_subset hsub_Gc (fun q _ hnot ↦ by
        have hc0 : c q = 0 := by
          dsimp only [c]
          split_ifs with h
          · obtain ⟨x, rfl⟩ := h
            exact False.elim (hnot (Finset.mem_image_of_mem cycOf (Finset.mem_univ x)))
          · rfl
        rw [hc0, zero_smul])]
      rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ hcyc_inj h)]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hc_cyc x]
    rw [hsum_eq, map_sum]
    have hterm : ∀ x : Gu,
        LatticeReal.coeLattice L (mult x • G.cycleDisplacement L (cycOf x).1 (cycOf x).2) =
          (D : ℝ) • (w x.1 • x.1) := by
      intro x
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← G.weight_smul_cycleNormMap (cycOf x),
        hcyc_norm x, smul_smul, smul_smul]
      congr 1
      have hq_pos : 0 < q_rat x := by
        have hposR : 0 < (q_rat x : ℝ) := hq_rat x ▸ hw_pos x.1 x.2
        exact Rat.cast_pos.mp hposR
      have hnum_nn : 0 ≤ (q_rat x).num := Rat.num_nonneg.mpr hq_pos.le
      have hnum_abs : ((q_rat x).num.natAbs : ℝ) = ((q_rat x).num : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nn]
      have hdvd : factor x ∣ D := Finset.dvd_prod_of_mem factor (Finset.mem_univ x)
      have hD_eq : ((factor x : ℕ) : ℝ) * ((D / factor x : ℕ) : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hden_ne : ((q_rat x).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q_rat x).pos.ne'
      have hw_ne : ((cycOf x).1.weight : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (G.cycle_weight_pos (cycOf x)).ne'
      rw [hq_rat x, Rat.cast_def]
      dsimp only [mult, factor] at hD_eq ⊢
      push_cast at hD_eq ⊢
      rw [hnum_abs]
      calc ((q_rat x).num : ℝ) * ((D / ((q_rat x).den * (cycOf x).1.weight) : ℕ) : ℝ) *
            ((cycOf x).1.weight : ℝ)
          = (((q_rat x).den : ℝ) * ((cycOf x).1.weight : ℝ) *
              ((D / ((q_rat x).den * (cycOf x).1.weight) : ℕ) : ℝ)) *
              (((q_rat x).num : ℝ) / ((q_rat x).den : ℝ)) := by field_simp [hden_ne, hw_ne]
        _ = (D : ℝ) * (((q_rat x).num : ℝ) / ((q_rat x).den : ℝ)) := by rw [hD_eq]
    simp_rw [hterm, ← Finset.smul_sum]
    rw [Finset.univ_eq_attach, Finset.sum_attach Gu (fun u ↦ w u • u), hw_comb]
  let ValidGc : Finset (Finset (G.quotientGraph L).cycles) :=
    (G.cyclesFinset L).powerset.filter fun Gc ↦
      (∀ q ∈ Gc, G.cycleNormMap L q ∈ G.unionMinHalfspaceCuts L σ v) ∧
        v ∈ convexHull ℝ ((Gc : Set (G.quotientGraph L).cycles).image (G.cycleNormMap L))
  choose k_of hk_pos hc_of using fun g : ValidGc ↦ hex_single g.1 (Finset.mem_filter.mp g.2).2.2
  let k : ℕ := natFinsetLcm (Finset.univ.image k_of)
  have hk_all_pos : 0 < k := natFinsetLcm_pos fun m hm ↦ by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hm; exact hk_pos g
  refine ⟨k, (G.isCpxScale_def L σ v k).mpr ⟨hk_all_pos, fun Gc hGc_union hGc_conv ↦ ?_⟩⟩
  have hGc_sub : Gc ⊆ G.cyclesFinset L := fun q _ ↦ G.mem_cyclesFinset L q
  let g : ValidGc := ⟨Gc, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hGc_sub, hGc_union, hGc_conv⟩⟩
  obtain ⟨c₀, hc₀⟩ := hc_of g
  have hdvd : k_of g ∣ k := dvd_natFinsetLcm (Finset.mem_image_of_mem k_of (Finset.mem_univ g))
  let mul : ℕ := k / k_of g
  have hmul_eq : k_of g * mul = k := Nat.mul_div_cancel' hdvd
  refine ⟨fun q ↦ mul * c₀ q, ?_⟩
  have hsmul : ∑ q ∈ Gc, (mul * c₀ q) • G.cycleDisplacement L q.1 q.2 =
      mul • ∑ q ∈ Gc, c₀ q • G.cycleDisplacement L q.1 q.2 := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ mul_nsmul' _ mul (c₀ q)
  rw [hsmul, map_nsmul, hc₀, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hcast : (mul : ℝ) * (k_of g : ℝ) = (k : ℝ) := by
    rw [mul_comm]; exact_mod_cast hmul_eq
  rw [hcast]

/-- **Lemma 4.5 (`\label{lem:r}`, Condition `(R)`)** — For any `v ∈ σ ∩ LatticeReal.ratSpan L`,
`(G.constructedCpx L σ v, G.constructedR L)` satisfies `G.SatisfiesCondR L σ v`. -/
theorem satisfiesCondR_constructed {σ : Set (LatticeReal L)} {v : LatticeReal L}
    (hv_σ : v ∈ σ) (hv_rat : v ∈ LatticeReal.ratSpan L) :
    G.SatisfiesCondR L σ v (G.constructedCpx L σ v) (G.constructedR L) := by
  classical
  refine (G.satisfiesCondR_def L σ v _ _).mpr ⟨G.constructedCpx_pos L σ v, fun a ha ↦ ?_⟩
  let M_fin := (G.finite_minFacetHalfspaceCuts σ v).toFinset
  have hex_q : ∀ F : M_fin, ∃ q : (G.quotientGraph L).cycles,
      G.cycleNormMap L q ∈ F.1 ∧ 0 < a q := by
    intro F
    have hF_mem : F.1 ∈ G.minFacetHalfspaceCuts L σ v :=
      (G.finite_minFacetHalfspaceCuts σ v).mem_toFinset.mp F.2
    have hpos : 0 < ∑ q ∈ G.cyclesInFinset L F.1, a q * q.1.weight := by
      simpa [constructedR_apply] using ha F.1 hF_mem
    by_contra hnone
    push Not at hnone
    have hzero : ∑ q ∈ G.cyclesInFinset L F.1, a q * q.1.weight = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        have ha0 : a q = 0 :=
          Nat.le_zero.mp (hnone q ((G.mem_cyclesInFinset_iff L).mp hq))
        rw [ha0, zero_mul]
    exact hpos.ne' hzero
  choose qOf hqOf_mem hqOf_pos using hex_q
  let Gc : Finset (G.quotientGraph L).cycles := Finset.univ.image qOf
  have hGc_union : ∀ q ∈ Gc, G.cycleNormMap L q ∈ G.unionMinHalfspaceCuts L σ v := by
    intro q hq
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hq
    exact (G.mem_unionMinHalfspaceCuts_iff L).mpr
      ⟨F.1, (G.finite_minFacetHalfspaceCuts σ v).mem_toFinset.mp F.2, hqOf_mem F⟩
  let uFn : Set (LatticeReal L) → LatticeReal L := fun F ↦
    if h : F ∈ M_fin then G.cycleNormMap L (qOf ⟨F, h⟩) else v
  have huFn_mem : ∀ F ∈ G.minFacetHalfspaceCuts L σ v, uFn F ∈ F := fun F hF ↦ by
    have hFm : F ∈ M_fin := (G.finite_minFacetHalfspaceCuts σ v).mem_toFinset.mpr hF
    simpa [uFn, hFm] using hqOf_mem ⟨F, hFm⟩
  have hv_conv_u := G.mem_convexHull_minFacetHalfspaceCuts hv_σ uFn huFn_mem
  have hu_sub_Gc : uFn '' G.minFacetHalfspaceCuts L σ v ⊆
      (Gc : Set (G.quotientGraph L).cycles).image (G.cycleNormMap L) := by
    rintro _ ⟨F, hF, rfl⟩
    have hFm : F ∈ M_fin := (G.finite_minFacetHalfspaceCuts σ v).mem_toFinset.mpr hF
    exact ⟨qOf ⟨F, hFm⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem qOf (Finset.mem_univ _)),
      by simp [uFn, hFm]⟩
  have hv_conv_Gc := convexHull_mono hu_sub_Gc hv_conv_u
  have hcpx_spec := (G.isCpxScale_def L σ v _).mp
    (G.constructedCpx_spec L (G.exists_isCpxScale σ hv_rat))
  obtain ⟨c₀, hc₀⟩ := hcpx_spec.2 Gc hGc_union hv_conv_Gc
  let b : (G.quotientGraph L).cycles → ℕ := fun q ↦ if q ∈ Gc then c₀ q else 0
  have hGc_in_σ : Gc ⊆ G.cyclesInFinset L σ := by
    intro q hq
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hq
    have hF_mem : F.1 ∈ G.minFacetHalfspaceCuts L σ v :=
      (G.finite_minFacetHalfspaceCuts σ v).mem_toFinset.mp F.2
    have hσ_mem : G.cycleNormMap L (qOf F) ∈ σ :=
      (G.facetHalfspaceCuts_subset_powerset (G.minFacetHalfspaceCuts_subset σ v hF_mem)
        (hqOf_mem F)).2
    exact (G.mem_cyclesInFinset_iff L).mpr hσ_mem
  refine ⟨b, fun q hbq ↦ ?_, ?_⟩
  · have hqGc : q ∈ Gc := by by_contra hnot; simp [b, hnot] at hbq
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hqGc
    exact ⟨(G.mem_cyclesIn_iff L).mpr ((G.mem_cyclesInFinset_iff L).mp (hGc_in_σ hqGc)),
      hqOf_pos F⟩
  · have hsum : ∑ q ∈ G.cyclesInFinset L σ, b q • G.cycleDisplacement L q.1 q.2 =
        ∑ q ∈ Gc, c₀ q • G.cycleDisplacement L q.1 q.2 := by
      rw [← Finset.sum_subset hGc_in_σ (fun q _ hnot ↦ by simp [b, hnot])]
      exact Finset.sum_congr rfl fun q hq ↦ by simp [b, hq]
    rw [hsum, hc₀]

/-- **Lemma 4.5 (`\label{lem:r}`, Condition `(S)`)** — On a strongly connected periodic graph with
nonempty vertex set, for every facet `σ` of `G.growthPolytope L` and every
`v ∈ σ ∩ LatticeReal.ratSpan L`, `(G.constructedCpx L σ v, G.constructedS L σ v)` satisfies
`G.SatisfiesCondS L σ v`. -/
theorem satisfiesCondS_constructed (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) {v : LatticeReal L}
    (hv_σ : v ∈ σ) (hv_rat : v ∈ LatticeReal.ratSpan L) :
    G.SatisfiesCondS L σ v (G.constructedCpx L σ v) (G.constructedS L σ v) := by
  classical
  have _ : Module.Free ℤ L := hG_per.free_lattice
  have _ : Module.Finite ℤ L := hG_per.finite_lattice
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let φ_σ := facetFunctional (G.growthPolytope L) hP h0 σ hσ
  refine (G.satisfiesCondS_def L σ v _ _).mpr ⟨G.constructedCpx_pos L σ v, fun a ha ↦ ?_⟩
  let Im_fin : Finset (LatticeReal L) := (G.cyclesFinset L).image (G.cycleNormMap L)
  have hsum_decomp : ∀ F : Set (LatticeReal L),
      ∑ q ∈ G.cyclesInFinset L F, a q * q.1.weight =
        ∑ u ∈ Im_fin.filter (· ∈ F), ∑ d ∈ G.cycleWeightsAt L u,
          d * ∑ q ∈ G.cyclesAtWeight L u d, a q := by
    intro F
    let U_F := Im_fin.filter (· ∈ F)
    have hbi1 : G.cyclesInFinset L F = U_F.biUnion (fun u ↦ G.cyclesInFinset L {u}) := by
      ext q
      simp only [mem_cyclesInFinset_iff, Set.mem_singleton_iff, Finset.mem_biUnion,
        Finset.mem_filter, Im_fin, Finset.mem_image, mem_cyclesFinset, true_and, U_F]
      exact ⟨fun hqF ↦ ⟨G.cycleNormMap L q, ⟨⟨q, rfl⟩, hqF⟩, rfl⟩,
        fun ⟨_, ⟨_, huF⟩, hqu⟩ ↦ hqu ▸ huF⟩
    have hdisj1 : (U_F : Set (LatticeReal L)).PairwiseDisjoint
        (fun u ↦ G.cyclesInFinset L {u}) := fun u₁ _ u₂ _ hne ↦
      Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ hne <|
        ((G.mem_cyclesInFinset_iff L).mp hq₁).symm.trans
          ((G.mem_cyclesInFinset_iff L).mp hq₂)
    rw [hbi1, Finset.sum_biUnion hdisj1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hbi2 : G.cyclesInFinset L {u} =
        (G.cycleWeightsAt L u).biUnion (fun d ↦ G.cyclesAtWeight L u d) := by
      ext q
      simp only [mem_cyclesInFinset_iff, Set.mem_singleton_iff, Finset.mem_biUnion,
        mem_cycleWeightsAt_iff, mem_cyclesAtWeight_iff]
      exact ⟨fun hqu ↦ ⟨q.1.weight, ⟨q, hqu, rfl⟩, hqu, rfl⟩, fun ⟨_, _, hqu, _⟩ ↦ hqu⟩
    have hdisj2 : (G.cycleWeightsAt L u : Set ℕ).PairwiseDisjoint
        (fun d ↦ G.cyclesAtWeight L u d) := fun d₁ _ d₂ _ hne ↦
      Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ hne <|
        ((G.mem_cyclesAtWeight_iff L).mp hq₁).2.symm.trans
          ((G.mem_cyclesAtWeight_iff L).mp hq₂).2
    rw [hbi2, Finset.sum_biUnion hdisj2]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [((G.mem_cyclesAtWeight_iff L).mp hq).2, mul_comm]
  let M_fin := (G.finite_minFacetHalfspaceCuts σ v).toFinset
  have hex_ud : ∀ F : M_fin, ∃ u ∈ F.1, ∃ d ∈ G.cycleWeightsAt L u,
      G.constructedM L σ v u + d * (G.cycleSupportCount L u d - 1) <
        d * ∑ q ∈ G.cyclesAtWeight L u d, a q := by
    intro F
    have hF_mem : F.1 ∈ G.minFacetHalfspaceCuts L σ v :=
      (G.finite_minFacetHalfspaceCuts σ v).mem_toFinset.mp F.2
    have hgt := ha F.1 hF_mem
    rw [G.constructedS_def L σ v F.1, hsum_decomp F.1] at hgt
    by_contra hle_all
    push Not at hle_all
    have hsum_le : ∑ u ∈ Im_fin.filter (· ∈ F.1), ∑ d ∈ G.cycleWeightsAt L u,
          d * ∑ q ∈ G.cyclesAtWeight L u d, a q ≤
        ∑ u ∈ Im_fin.filter (· ∈ F.1), ∑ d ∈ G.cycleWeightsAt L u,
          (G.constructedM L σ v u + d * (G.cycleSupportCount L u d - 1)) :=
      Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun d hd ↦
        hle_all u (Finset.mem_filter.mp hu).2 d hd
    exact not_lt_of_ge hsum_le hgt
  choose uOf huOf_F dOf hdOf_mem hdOf_gt using hex_ud
  let U_fin : Finset (LatticeReal L) := Finset.univ.image uOf
  have hU_union : (U_fin : Set (LatticeReal L)) ⊆ G.unionMinHalfspaceCuts L σ v := by
    intro u hu
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact (G.mem_unionMinHalfspaceCuts_iff L).mpr
      ⟨F.1, (G.finite_minFacetHalfspaceCuts σ v).mem_toFinset.mp F.2, huOf_F F⟩
  let uMap : Set (LatticeReal L) → LatticeReal L := fun F ↦
    if h : F ∈ M_fin then uOf ⟨F, h⟩ else v
  have huMap_mem : ∀ F ∈ G.minFacetHalfspaceCuts L σ v, uMap F ∈ F := fun F hF ↦ by
    have hFm : F ∈ M_fin := (G.finite_minFacetHalfspaceCuts σ v).mem_toFinset.mpr hF
    simpa [uMap, hFm] using huOf_F ⟨F, hFm⟩
  have huMap_sub : uMap '' G.minFacetHalfspaceCuts L σ v ⊆ (U_fin : Set (LatticeReal L)) := by
    rintro _ ⟨F, hF, rfl⟩
    have hFm : F ∈ M_fin := (G.finite_minFacetHalfspaceCuts σ v).mem_toFinset.mpr hF
    simp only [uMap, hFm, ↓reduceDIte]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem uOf (Finset.mem_univ _))
  have hv_in_U : v ∈ convexHull ℝ (U_fin : Set (LatticeReal L)) :=
    convexHull_mono huMap_sub (G.mem_convexHull_minFacetHalfspaceCuts hv_σ uMap huMap_mem)
  obtain ⟨w₀, hw₀_nn, hw₀_sum, hw₀_comb⟩ := Finset.mem_convexHull'.mp hv_in_U
  obtain ⟨Gu, w, hGu_U, _, hGu_aff, hw_pos, hw_sum, hw_comb⟩ :=
    caratheodory_affineIndependent_finset U_fin hw₀_nn hw₀_sum hw₀_comb
  have hGu_union : (Gu : Set (LatticeReal L)) ⊆ G.unionMinHalfspaceCuts L σ v :=
    (Finset.coe_subset.mpr hGu_U).trans hU_union
  have hGu_σ : ∀ u ∈ Gu, u ∈ σ := fun u hu ↦ by
    obtain ⟨F, hF, huF⟩ := (G.mem_unionMinHalfspaceCuts_iff L).mp (hGu_union hu)
    exact (G.facetHalfspaceCuts_subset_powerset (G.minFacetHalfspaceCuts_subset σ v hF) huF).2
  have hGu_lin : LinearIndependent ℝ ((↑) : Gu → LatticeReal L) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have hc_sum : ∑ y : Gu, c y = 0 := by
      have hφ0 : φ_σ (∑ y : Gu, c y • y.1) = 0 := by rw [hc, map_zero]
      rw [map_sum] at hφ0
      have h1 : ∑ y : Gu, φ_σ (c y • y.1) = ∑ y : Gu, c y := Finset.sum_congr rfl fun y _ ↦ by
        rw [map_smul, facetFunctional_apply_of_mem hP h0 hσ (hGu_σ y.1 y.2), smul_eq_mul, mul_one]
      exact h1.symm.trans hφ0
    have hc_vsub : (Finset.univ : Finset Gu).weightedVSub ((↑) : Gu → LatticeReal L) c = 0 := by
      rw [(Finset.univ : Finset Gu).weightedVSub_eq_linear_combination hc_sum]; exact hc
    exact hGu_aff Finset.univ c hc_sum hc_vsub x (Finset.mem_univ x)
  have hex_du : ∀ x : Gu, ∃ d ∈ G.cycleWeightsAt L x.1,
      G.constructedM L σ v x.1 + d * (G.cycleSupportCount L x.1 d - 1) <
        d * ∑ q ∈ G.cyclesAtWeight L x.1 d, a q := by
    intro x
    obtain ⟨F, _, hFx⟩ := Finset.mem_image.mp (hGu_U x.2)
    exact hFx ▸ ⟨dOf F, hdOf_mem F, hdOf_gt F⟩
  choose d_u hd_u_mem hd_u_gt using hex_du
  choose q_u hq_u_norm hq_u_wt using fun x : Gu ↦
    (G.mem_cycleWeightsAt_iff L).mp (hd_u_mem x)
  have hq_u_inj : Function.Injective q_u := fun x₁ x₂ hEq ↦
    Subtype.ext ((hq_u_norm x₁).symm.trans ((congrArg (G.cycleNormMap L) hEq).trans (hq_u_norm x₂)))
  let Gc : Finset (G.quotientGraph L).cycles := Finset.univ.image q_u
  have hGc_union : ∀ q ∈ Gc, G.cycleNormMap L q ∈ G.unionMinHalfspaceCuts L σ v := by
    intro q hq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
    rw [hq_u_norm x]; exact hGu_union x.2
  have hv_conv_Gc : v ∈ convexHull ℝ ((Gc : Set _).image (G.cycleNormMap L)) := by
    have himg : (Gc : Set _).image (G.cycleNormMap L) = (Gu : Set _) := by
      ext y; simp only [Gc, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image,
        Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ hy ▸ hq_u_norm x ▸ x.2,
        fun hy ↦ ⟨q_u ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hq_u_norm ⟨y, hy⟩⟩⟩
    rw [himg]
    exact Finset.mem_convexHull'.mpr ⟨w, fun u hu ↦ (hw_pos u hu).le, hw_sum, hw_comb⟩
  obtain ⟨c₀, hc₀⟩ := ((G.isCpxScale_def L σ v _).mp
    (G.constructedCpx_spec L (G.exists_isCpxScale σ hv_rat))).2 Gc hGc_union hv_conv_Gc
  let c_u : Gu → ℕ := fun x ↦ c₀ (q_u x)
  have hc_u_eq : ∀ x : Gu,
      ((c_u x * d_u x : ℕ) : ℝ) = (G.constructedCpx L σ v : ℝ) * w x.1 := by
    have h1 : LatticeReal.coeLattice L (∑ q ∈ Gc, c₀ q • G.cycleDisplacement L q.1 q.2) =
        ∑ x : Gu, ((c_u x * d_u x : ℕ) : ℝ) • x.1 := by
      rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ hq_u_inj h), map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← G.weight_smul_cycleNormMap (q_u x),
        hq_u_norm x, hq_u_wt x, smul_smul, Nat.cast_mul]
    have h2 : (G.constructedCpx L σ v : ℝ) • v =
        ∑ x : Gu, ((G.constructedCpx L σ v : ℝ) * w x.1) • x.1 := by
      rw [← hw_comb, Finset.smul_sum, Finset.univ_eq_attach, ← Finset.sum_attach Gu]
      exact Finset.sum_congr rfl fun x _ ↦ smul_smul _ _ _
    have hdiff : ∑ x : Gu, (((c_u x * d_u x : ℕ) : ℝ) -
        (G.constructedCpx L σ v : ℝ) * w x.1) • x.1 = 0 := by
      simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, ← h1, ← h2, hc₀, sub_self]
    intro x
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hGu_lin _ hdiff x)
  have hex_fu : ∀ x : Gu, ∃ f : (G.quotientGraph L).cycles → ℕ,
      (∀ q, q ∉ G.cyclesAtWeight L x.1 (d_u x) → f q = 0) ∧
      (∀ q ∈ G.cyclesAtWeight L x.1 (d_u x), f q ≤ a q) ∧
      ∑ q ∈ G.cyclesAtWeight L x.1 (d_u x), f q = c_u x ∧
      ∀ q ∈ G.cyclesAtWeight L x.1 (d_u x), 0 < f q →
        ∃ q' ∈ G.cyclesAtWeight L x.1 (d_u x), f q' < a q' ∧ q.1.support = q'.1.support := by
    intro x
    have hm_le : c_u x * d_u x ≤ G.constructedM L σ v x.1 := by
      have hm_spec := ((G.isMScale_def L σ v x.1 _).mp (G.constructedM_spec L σ v x.1)).2
        Gu w hGu_union hGu_lin x.2 (fun y hy ↦ (hw_pos y hy).le) hw_sum hw_comb
      rw [← hc_u_eq x] at hm_spec
      exact_mod_cast hm_spec
    have hd_pos : 0 < d_u x := hq_u_wt x ▸ G.cycle_weight_pos (q_u x)
    have hnum_pos : 1 ≤ G.cycleSupportCount L x.1 (d_u x) := by
      rw [G.cycleSupportCount_def]
      have hfin : ((fun q : (G.quotientGraph L).cycles ↦ q.1.support) ''
          (G.cyclesAtWeight L x.1 (d_u x) : Set _)).Finite :=
        (G.cyclesAtWeight L x.1 (d_u x)).finite_toSet.image _
      have hne : ((fun q : (G.quotientGraph L).cycles ↦ q.1.support) ''
          (G.cyclesAtWeight L x.1 (d_u x) : Set _)).Nonempty :=
        ⟨(q_u x).1.support, q_u x, (G.mem_cyclesAtWeight_iff L).mpr
          ⟨hq_u_norm x, hq_u_wt x⟩, rfl⟩
      exact (Set.ncard_pos hfin).mpr hne
    have hgt := hd_u_gt x
    have hmul_lt : d_u x * (c_u x + (G.cycleSupportCount L x.1 (d_u x) - 1)) <
        d_u x * ∑ q ∈ G.cyclesAtWeight L x.1 (d_u x), a q := by
      have hcd : d_u x * c_u x ≤ G.constructedM L σ v x.1 := by rw [mul_comm]; exact hm_le
      nlinarith
    have hlt_sum : c_u x + (G.cycleSupportCount L x.1 (d_u x) - 1) <
        ∑ q ∈ G.cyclesAtWeight L x.1 (d_u x), a q :=
      (Nat.mul_lt_mul_left hd_pos).mp hmul_lt
    have hc_num_le : c_u x + G.cycleSupportCount L x.1 (d_u x) ≤
        ∑ q ∈ G.cyclesAtWeight L x.1 (d_u x), a q := by omega
    rw [G.cycleSupportCount_def] at hc_num_le
    exact exists_sub_multiplicity_preserving_support (G.cyclesAtWeight L x.1 (d_u x))
      (fun q ↦ q.1.support) a hc_num_le
  choose f_u hf_u_out hf_u_le hf_u_sum hf_u_supp using hex_fu
  have hC_sub_σ : ∀ x : Gu, G.cyclesAtWeight L x.1 (d_u x) ⊆ G.cyclesInFinset L σ := fun x q hq ↦
    (G.mem_cyclesInFinset_iff L).mpr
      (((G.mem_cyclesAtWeight_iff L).mp hq).1.symm ▸ hGu_σ x.1 x.2)
  let b : (G.quotientGraph L).cycles → ℕ := fun q ↦ ∑ x : Gu, f_u x q
  have hb_at : ∀ (x : Gu) {q : (G.quotientGraph L).cycles},
      q ∈ G.cyclesAtWeight L x.1 (d_u x) → b q = f_u x q := fun x q hq ↦ by
    dsimp only [b]
    refine Finset.sum_eq_single x (fun y _ hne ↦ hf_u_out y q fun hqy ↦ hne (Subtype.ext ?_))
      (fun hx ↦ False.elim (hx (Finset.mem_univ x)))
    exact ((G.mem_cyclesAtWeight_iff L).mp hqy).1.symm.trans
      ((G.mem_cyclesAtWeight_iff L).mp hq).1
  refine ⟨b, fun q hbq ↦ ?_, fun q _ ↦ ?_, ?_, fun q _ hbq ↦ ?_⟩
  · by_contra hnot_σ
    have hb0 : b q = 0 := Finset.sum_eq_zero fun x _ ↦
      hf_u_out x q fun hqx ↦
        hnot_σ ((G.mem_cyclesIn_iff L).mpr ((G.mem_cyclesInFinset_iff L).mp (hC_sub_σ x hqx)))
    exact hbq.ne' hb0
  · by_cases hex : ∃ x : Gu, q ∈ G.cyclesAtWeight L x.1 (d_u x)
    · obtain ⟨x, hqx⟩ := hex
      rw [hb_at x hqx]; exact hf_u_le x q hqx
    · push Not at hex
      have hb0 : b q = 0 := Finset.sum_eq_zero fun x _ ↦ hf_u_out x q (hex x)
      rw [hb0]; exact Nat.zero_le _
  · have hswap : ∑ q ∈ G.cyclesInFinset L σ, b q • G.cycleDisplacement L q.1 q.2 =
        ∑ x : Gu, ∑ q ∈ G.cyclesAtWeight L x.1 (d_u x),
          f_u x q • G.cycleDisplacement L q.1 q.2 := by
      let disp : (G.quotientGraph L).cycles → L := fun q ↦ G.cycleDisplacement L q.1 q.2
      change ∑ q ∈ G.cyclesInFinset L σ, b q • disp q =
        ∑ x : Gu, ∑ q ∈ G.cyclesAtWeight L x.1 (d_u x), f_u x q • disp q
      have hbq : ∀ q : (G.quotientGraph L).cycles,
          b q • disp q = ∑ x : Gu, f_u x q • disp q := fun q ↦ by
        dsimp only [b]
        rw [Finset.sum_smul]
      simp_rw [hbq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (Finset.sum_subset (hC_sub_σ x) fun q _ hnot ↦ by
        rw [hf_u_out x q hnot, zero_smul]).symm
    rw [hswap, map_sum]
    have hx_term : ∀ x : Gu, LatticeReal.coeLattice L
        (∑ q ∈ G.cyclesAtWeight L x.1 (d_u x), f_u x q • G.cycleDisplacement L q.1 q.2) =
        ((G.constructedCpx L σ v : ℝ) * w x.1) • x.1 := fun x ↦ by
      rw [map_sum]
      have hq_term : ∀ q ∈ G.cyclesAtWeight L x.1 (d_u x),
          LatticeReal.coeLattice L (f_u x q • G.cycleDisplacement L q.1 q.2) =
            (f_u x q : ℝ) • ((d_u x : ℝ) • x.1) := fun q hq ↦ by
        obtain ⟨hnorm, hwt⟩ := (G.mem_cyclesAtWeight_iff L).mp hq
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← G.weight_smul_cycleNormMap q, hnorm, hwt]
      rw [Finset.sum_congr rfl hq_term, ← Finset.sum_smul, ← Nat.cast_sum, hf_u_sum x,
        smul_smul, ← Nat.cast_mul, hc_u_eq x]
    simp_rw [hx_term, mul_smul, ← Finset.smul_sum]
    rw [Finset.univ_eq_attach, Finset.sum_attach Gu (fun u ↦ w u • u), hw_comb]
  · have hex_pos : ∃ x : Gu, 0 < f_u x q := by
      by_contra hnone
      push Not at hnone
      have hb0 : b q = 0 := Finset.sum_eq_zero fun x _ ↦ Nat.le_zero.mp (hnone x)
      exact hbq.ne' hb0
    obtain ⟨x, hfx_pos⟩ := hex_pos
    have hqx : q ∈ G.cyclesAtWeight L x.1 (d_u x) := by
      by_contra hnot; exact hfx_pos.ne' (hf_u_out x q hnot)
    obtain ⟨q', hq'x, hfq'_lt, hsupp_eq⟩ := hf_u_supp x q hqx hfx_pos
    exact ⟨q', (G.mem_cyclesIn_iff L).mpr ((G.mem_cyclesInFinset_iff L).mp (hC_sub_σ x hq'x)),
      (hb_at x hq'x) ▸ hfq'_lt, hsupp_eq.le⟩

/-- **Lemma 4.5 (`\label{lem:r}`)** — On a strongly connected periodic graph with nonempty vertex
set, for every facet `σ ∈ Facet(P_Γ)` and every `v ∈ σ ∩ L_ℚ`, there exist
`cpx_v ∈ ℕ_{>0}` and `r, s : Set (LatticeReal L) → ℕ` satisfying both Condition `(R)` and
Condition `(S)`. -/
theorem exists_satisfiesCondR_and_satisfiesCondS (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) {v : LatticeReal L}
    (hv_σ : v ∈ σ) (hv_rat : v ∈ LatticeReal.ratSpan L) :
    ∃ (cpx_v : ℕ) (r s : Set (LatticeReal L) → ℕ),
      G.SatisfiesCondR L σ v cpx_v r ∧ G.SatisfiesCondS L σ v cpx_v s :=
  ⟨G.constructedCpx L σ v, G.constructedR L, G.constructedS L σ v,
    G.satisfiesCondR_constructed hv_σ hv_rat,
    G.satisfiesCondS_constructed hG hσ hv_σ hv_rat⟩

end CycleMultiplicityProofs

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
