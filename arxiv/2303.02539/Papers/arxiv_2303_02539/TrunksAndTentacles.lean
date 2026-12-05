module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Barnhill, Ruriko Yoshida, Keiji
   Miura, "Maximum Inscribed and Minimum Enclosing Tropical Balls of Tropical Polytopes and
   Applications to Volume Estimation and Uniform Sampling", arXiv:2303.02539,
   https://arxiv.org/abs/2303.02539. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02539.HyperplanesAndTrunks
public import TauCeti.Analysis.Convex.Polyhedron.Boundary
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Dimension Characterization, Trunks, Tentacles, and Pseudo-Vertices

This module formalizes the dimension characterization (`tropDim_tconv_eq_sup_covectorDecomp`,
`tropDim_eq_pred_iff_interior_nonempty`), relatively open covector cells, `i`-trunks,
`i`-tentacles, top-dimensional trunks (`topTrunk`, `isTropicalPolytope_topTrunk`),
and pseudo-vertices (`IsPseudoVertex`) from `main.tex` (Section 2
and Section 4.3) under standard Lean axioms. The worked 3D trunk-and-tentacle example is
formalized in `Papers/arxiv_2303_02539/TrunkExamples.lean`.

## Main declarations

* `Papers.arxiv_2303_02539.tropDim_tconv_eq_sup_covectorDecomp`,
  `Papers.arxiv_2303_02539.tropDim_eq_pred_iff_interior_nonempty`
* `Papers.arxiv_2303_02539.relOpenCovectorCells`,
  `Papers.arxiv_2303_02539.IsTentacleElement`,
  `Papers.arxiv_2303_02539.iTrunk`,
  `Papers.arxiv_2303_02539.iTrunk_eq_biUnion_covectorDecomp`,
  `Papers.arxiv_2303_02539.iTrunk_eq_sdiff_tentacles`
* `Papers.arxiv_2303_02539.topTrunk`,
  `Papers.arxiv_2303_02539.iTrunk_pred_eq_topTrunk`,
  `Papers.arxiv_2303_02539.isTropicalPolytope_topTrunk`,
  `Papers.arxiv_2303_02539.IsPseudoVertex`
* `Papers.arxiv_2303_02539.unclosedRelOpenTrunk_not_isClosed_example`

## Source correspondence

* Section 2, dimension and interior characterization: `tropDim_tconv_eq_sup_covectorDecomp`,
  `tropDim_eq_pred_iff_interior_nonempty`.
* `\label{def:trunk}`, `\label{def:pseudovert}`:
  `relOpenCovectorCells`, `IsTentacleElement`, `iTrunk`, `iTrunk_eq_biUnion_covectorDecomp`,
  `iTrunk_eq_sdiff_tentacles`, `topTrunk`, `iTrunk_pred_eq_topTrunk`,
  `isTropicalPolytope_topTrunk`, `IsPseudoVertex`.

## Formalization Notes

* `\label{def:trunk}` (`arXiv:2303.02539`): the text defines the `i`-trunk using `F ⊆ G` for
  relatively open covector cells `F, G` with `dim G ≥ i`, which fails to be closed in general
  (`unclosedRelOpenTrunk_not_isClosed_example`). The intended closed `i`-trunk requires `F ⊆
  closure G` (`iTrunk`), matching `iTrunk_eq_biUnion_covectorDecomp`,
  `iTrunk_eq_sdiff_tentacles`, and `iTrunk_pred_eq_topTrunk`.
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

private theorem interior_nonempty_of_convex_affineSpan_eq_top {e : ℕ} [NeZero e]
    {C : Set (TropProjTorus e)} (hC : Convex ℝ C) (hspan : affineSpan ℝ C = ⊤) :
    (interior C).Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  let φ := chartContinuousLinearEquiv m
  let C' : Set (Fin m → ℝ) := φ '' C
  have hC'_conv : Convex ℝ C' := hC.linear_image φ.toLinearEquiv.toLinearMap
  have hC'_span : affineSpan ℝ C' = ⊤ := by
    have hmap := AffineSubspace.map_span (φ.toLinearEquiv.toAffineEquiv.toAffineMap) C
    rw [hspan, AffineMap.map_top_of_surjective _ φ.surjective] at hmap
    exact hmap.symm
  obtain ⟨y, hy⟩ := hC'_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hC'_span
  refine ⟨φ.symm y, ?_⟩
  have hpre : φ.symm y ∈ interior (φ.toHomeomorph ⁻¹' C') := by
    rw [← φ.toHomeomorph.preimage_interior C']
    simpa [φ.apply_symm_apply] using hy
  have heq_pre : φ.toHomeomorph ⁻¹' C' = C := by
    ext z
    simp [C', φ.injective.eq_iff]
  rwa [heq_pre] at hpre

private theorem closure_interior_eq_closure_of_convex_nonempty_interior {e : ℕ} [NeZero e]
    {C : Set (TropProjTorus e)} (hC : Convex ℝ C) (hint : (interior C).Nonempty) :
    closure (interior C) = closure C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  let φ := chartContinuousLinearEquiv m
  let C' : Set (Fin m → ℝ) := φ '' C
  have hC'_conv : Convex ℝ C' := hC.linear_image φ.toLinearEquiv.toLinearMap
  have hC'_int : (interior C').Nonempty := by
    obtain ⟨x, hx⟩ := hint
    refine ⟨φ x, ?_⟩
    rw [show C' = φ.toHomeomorph '' C from rfl, ← φ.toHomeomorph.image_interior]
    exact ⟨x, hx, rfl⟩
  have hcl := hC'_conv.closure_interior_eq_closure_of_nonempty_interior hC'_int
  rw [show C' = φ.toHomeomorph '' C from rfl, ← φ.toHomeomorph.image_interior,
    ← φ.toHomeomorph.image_closure, ← φ.toHomeomorph.image_closure] at hcl
  exact φ.toHomeomorph.injective.image_injective hcl

private theorem vectorSpan_subset_of_subset_biUnion_closed {e : ℕ} [NeZero e]
    {K : Set (TropProjTorus e)} (hKconv : Convex ℝ K) (hKne : K.Nonempty)
    {ℱ : Finset (Set (TropProjTorus e))} (hℱ : ∀ C ∈ ℱ, IsClosed C)
    (hsub : K ⊆ ⋃ C ∈ ℱ, C) :
    ∃ C ∈ ℱ, Module.finrank ℝ (vectorSpan ℝ K) ≤ Module.finrank ℝ (vectorSpan ℝ C) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  let φ := chartContinuousLinearEquiv m
  let K' : Set (Fin m → ℝ) := φ '' K
  have hK'_conv : Convex ℝ K' := hKconv.linear_image φ.toLinearEquiv.toLinearMap
  have hK'_ne : K'.Nonempty := hKne.image φ
  let A : AffineSubspace ℝ (Fin m → ℝ) := affineSpan ℝ K'
  have hK'_sub : K' ⊆ ⋃ C ∈ ℱ, φ '' C := by
    rintro _ ⟨x, hxK, rfl⟩
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsub hxK)
    exact Set.mem_iUnion₂.mpr ⟨C, hC, ⟨x, hxC, rfl⟩⟩
  have hcov_A : ((↑) ⁻¹' K' : Set A) ⊆ ⋃ C ∈ ℱ, ((↑) ⁻¹' (φ '' C) : Set A) := by
    intro y hy
    have hy' := hK'_sub hy
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop] at hy' ⊢
    exact hy'
  have hint_ne : (interior ((↑) ⁻¹' K' : Set A)).Nonempty := by
    have h := hK'_ne.intrinsicInterior hK'_conv
    rwa [intrinsicInterior, Set.image_nonempty] at h
  obtain ⟨z₀, hz₀⟩ := hint_ne
  let U : Set A := interior ((↑) ⁻¹' K' : Set A)
  have hU_open : IsOpen U := isOpen_interior
  have hA_complete : CompleteSpace A := A.isClosed_of_finiteDimensional.completeSpace_coe
  have _ : BaireSpace A := BaireSpace.of_completelyPseudoMetrizable
  have _ : BaireSpace U := hU_open.baireSpace
  have hnot_all_nd : ∃ C ∈ ℱ, ¬ IsNowhereDense (((↑) : U → A) ⁻¹' ((↑) ⁻¹' (φ '' C))) := by
    by_contra hall
    push Not at hall
    have hU_eq : (Set.univ : Set U) =
        ⋃ C ∈ ℱ, (((↑) : U → A) ⁻¹' ((↑) ⁻¹' (φ '' C))) := by
      ext ⟨z, hzU⟩
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, exists_prop, true_iff]
      obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp (hcov_A (interior_subset hzU))
      exact ⟨C, hC, hzC⟩
    have hemp : interior (Set.univ : Set U) = ∅ := by
      rw [hU_eq]
      refine interior_biUnion_of_isClosed ?_ ℱ.countable_toSet fun C hC ↦ hall C hC
      intro C hC
      have hC_closed : IsClosed (φ '' C) := (φ.toHomeomorph.isClosed_image).mpr (hℱ C hC)
      exact (hC_closed.preimage continuous_subtype_val).preimage continuous_subtype_val
    rw [interior_univ] at hemp
    have : Nonempty U := ⟨⟨z₀, hz₀⟩⟩
    exact Set.univ_nonempty.ne_empty hemp
  obtain ⟨C, hC, hnot_nd⟩ := hnot_all_nd
  have hC_closed : IsClosed (((↑) : U → A) ⁻¹' ((↑) ⁻¹' (φ '' C))) := by
    have hφC : IsClosed (φ '' C) := (φ.toHomeomorph.isClosed_image).mpr (hℱ C hC)
    exact (hφC.preimage continuous_subtype_val).preimage continuous_subtype_val
  rw [hC_closed.isNowhereDense_iff, ← ne_eq, Set.nonempty_iff_ne_empty.symm] at hnot_nd
  obtain ⟨⟨w₀, hw₀U⟩, hw₀_int⟩ := hnot_nd
  have hw₀_int_A : w₀ ∈ interior ((↑) ⁻¹' (φ '' C) : Set A) := by
    have hpre : ((↑) : U → A) '' (interior (((↑) : U → A) ⁻¹' ((↑) ⁻¹' (φ '' C)))) ⊆
        ((↑) ⁻¹' (φ '' C) : Set A) := by
      rintro a ⟨u, hu, rfl⟩
      have hu' : u ∈ ((↑) : U → A) ⁻¹' ((↑) ⁻¹' (φ '' C)) := interior_subset hu
      exact hu'
    have hopen : IsOpen (((↑) : U → A) '' (interior (((↑) : U → A) ⁻¹' ((↑) ⁻¹' (φ '' C))))) :=
      hU_open.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    exact interior_maximal hpre hopen ⟨⟨w₀, hw₀U⟩, hw₀_int, rfl⟩
  let W : Set A := interior ((↑) ⁻¹' (φ '' C) : Set A)
  have hW_ne : W.Nonempty := ⟨w₀, hw₀_int_A⟩
  obtain ⟨q₀, hq₀⟩ := hK'_ne
  let q₀A : A := ⟨q₀, subset_affineSpan ℝ K' hq₀⟩
  let fA : A.direction →ᵃ[ℝ] Fin m → ℝ :=
    { toFun := fun v ↦ (v : Fin m → ℝ) + q₀
      linear := A.direction.subtype
      map_vadd' := fun v w ↦ by simp [vadd_eq_add]; abel }
  let gA : A.direction → A := fun v ↦
    ⟨(v : Fin m → ℝ) + q₀, by
      have hv := AffineSubspace.vadd_mem_of_mem_direction v.2 q₀A.2
      simpa [vadd_eq_add] using hv⟩
  let gA_inv : A → A.direction := fun y ↦
    ⟨(y : Fin m → ℝ) - q₀, by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction y.2 q₀A.2⟩
  let φA : A.direction ≃ₜ A :=
    { toFun := gA
      invFun := gA_inv
      left_inv := fun v ↦ Subtype.ext (by simp [gA, gA_inv])
      right_inv := fun y ↦ Subtype.ext (by simp [gA, gA_inv])
      continuous_toFun := (by fun_prop : Continuous fun v : A.direction ↦
        (v : Fin m → ℝ) + q₀).subtype_mk _
      continuous_invFun := (by fun_prop : Continuous fun y : A ↦
        (y : Fin m → ℝ) - q₀).subtype_mk _ }
  let W₀ : Set A.direction := φA ⁻¹' W
  have hW₀_open : IsOpen W₀ := isOpen_interior.preimage φA.continuous
  have hW₀_ne : W₀.Nonempty := ⟨φA.symm w₀, by simpa [W₀] using hw₀_int_A⟩
  have hspan_W₀ : affineSpan ℝ W₀ = ⊤ := hW₀_open.affineSpan_eq_top hW₀_ne
  have hspan_img : affineSpan ℝ (fA '' W₀) = A := by
    have hmap := AffineSubspace.map_span fA W₀
    rw [hspan_W₀] at hmap
    rw [← hmap]
    ext y
    simp only [AffineSubspace.mem_map, AffineSubspace.mem_top, true_and, fA, AffineMap.coe_mk]
    constructor
    · rintro ⟨v, rfl⟩
      have hv := AffineSubspace.vadd_mem_of_mem_direction v.2 q₀A.2
      simpa [vadd_eq_add] using hv
    · intro hy
      refine ⟨⟨y - q₀, by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy q₀A.2⟩,
        by simp⟩
  have hsub_C : fA '' W₀ ⊆ φ '' C := by
    rintro _ ⟨v, hv, rfl⟩
    have hvW : φA v ∈ ((↑) ⁻¹' (φ '' C) : Set A) := interior_subset hv
    exact hvW
  have hspan_le : A ≤ affineSpan ℝ (φ '' C) := by
    rw [← hspan_img]
    exact affineSpan_mono ℝ hsub_C
  have hdir_le : vectorSpan ℝ K' ≤ vectorSpan ℝ (φ '' C) := by
    rw [← direction_affineSpan, ← direction_affineSpan]
    exact AffineSubspace.direction_le hspan_le
  have hfin_K : Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ (vectorSpan ℝ K') := by
    have hmap : vectorSpan ℝ K' =
        Submodule.map φ.toLinearEquiv.toLinearMap (vectorSpan ℝ K) := by
      dsimp [K']
      exact (AffineMap.map_vectorSpan (f := φ.toLinearEquiv.toAffineEquiv.toAffineMap)).symm
    rw [hmap]
    exact (LinearEquiv.finrank_map_eq φ.toLinearEquiv (vectorSpan ℝ K)).symm
  have hfin_C : Module.finrank ℝ (vectorSpan ℝ C) =
      Module.finrank ℝ (vectorSpan ℝ (φ '' C)) := by
    have hmap : vectorSpan ℝ (φ '' C) =
        Submodule.map φ.toLinearEquiv.toLinearMap (vectorSpan ℝ C) :=
      (AffineMap.map_vectorSpan (f := φ.toLinearEquiv.toAffineEquiv.toAffineMap)).symm
    rw [hmap]
    exact (LinearEquiv.finrank_map_eq φ.toLinearEquiv (vectorSpan ℝ C)).symm
  refine ⟨C, hC, ?_⟩
  rw [hfin_K, hfin_C]
  exact Submodule.finrank_mono hdir_le

/-- In `TropProjTorus e`, `tropDim (tconv V)` equals the maximal affine dimension among cells in
`covectorDecomp V`. -/
theorem tropDim_tconv_eq_sup_covectorDecomp {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) :
    tropDim (tconv V) =
      (covectorDecomp V).sup fun C ↦ Module.finrank ℝ (vectorSpan ℝ C) := by
  apply le_antisymm
  · rw [tropDim_def]
    rcases Set.eq_empty_or_nonempty
        { d : ℕ | ∃ C : Set (TropProjTorus e), Convex ℝ C ∧ C ⊆ tconv V ∧
          d = Module.finrank ℝ (vectorSpan ℝ C) } with hem | hne
    · rw [hem, csSup_empty]; exact Nat.zero_le _
    · refine csSup_le hne ?_
      rintro d ⟨K, hKconv, hKV, rfl⟩
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · rw [vectorSpan_empty, finrank_bot]
        exact Nat.zero_le _
      · have hsub : K ⊆ ⋃ C ∈ covectorDecomp V, C := by
          rw [← boundedSubcomplex_def, ← tconv_eq_boundedSubcomplex hV]
          exact hKV
        obtain ⟨C, hC, hle⟩ := vectorSpan_subset_of_subset_biUnion_closed hKconv hKne
          (fun C hC ↦ isClosed_of_mem_covectorDecomp hC) hsub
        exact hle.trans (Finset.le_sup (f := fun D ↦ Module.finrank ℝ (vectorSpan ℝ D)) hC)
  · rw [Finset.sup_le_iff]
    intro C hC
    exact le_tropDim_of_convex_subset (convex_of_mem_covectorDecomp hC) fun _ hx ↦ by
      rw [tconv_eq_boundedSubcomplex hV, boundedSubcomplex_def]
      exact Set.mem_iUnion₂.mpr ⟨C, hC, hx⟩

/-- A nonempty tropical polytope `tconv V` has dimension `e - 1` if and only if its topological
interior is nonempty. -/
theorem tropDim_eq_pred_iff_interior_nonempty {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) :
    tropDim (tconv V) = e - 1 ↔ (interior (tconv V)).Nonempty := by
  constructor
  · intro hdim
    rw [tropDim_tconv_eq_sup_covectorDecomp hV] at hdim
    have hne_decomp : (covectorDecomp V).Nonempty := by
      have ht : tconv V = boundedSubcomplex V := tconv_eq_boundedSubcomplex hV
      obtain ⟨v, hv⟩ := hV
      have hvt : v ∈ boundedSubcomplex V := ht ▸ mem_tconv_of_mem hv
      rw [boundedSubcomplex_def, Set.mem_iUnion₂] at hvt
      obtain ⟨C, hC, _⟩ := hvt
      exact ⟨C, hC⟩
    obtain ⟨C, hC, hmax⟩ := Finset.exists_mem_eq_sup' hne_decomp
      (fun C ↦ Module.finrank ℝ (vectorSpan ℝ C))
    have hC_dim : Module.finrank ℝ (vectorSpan ℝ C) = e - 1 := by
      have hsup_eq : (covectorDecomp V).sup' hne_decomp
          (fun D ↦ Module.finrank ℝ (vectorSpan ℝ D)) =
          (covectorDecomp V).sup (fun D ↦ Module.finrank ℝ (vectorSpan ℝ D)) := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro D hD
          exact Finset.le_sup (f := fun D ↦ Module.finrank ℝ (vectorSpan ℝ D)) hD
        · rw [Finset.sup_le_iff]
          intro D hD
          exact Finset.le_sup' (fun D ↦ Module.finrank ℝ (vectorSpan ℝ D)) hD
      linarith
    have hC_span : affineSpan ℝ C = ⊤ := by
      obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_covectorDecomp hC
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, subset_affineSpan ℝ C hx₀⟩,
        direction_affineSpan]
      have hfin : FiniteDimensional ℝ (TropProjTorus e) := finiteDimensional_tropProjTorus
      apply Submodule.eq_top_of_finrank_eq
      rw [hC_dim, finrank_tropProjTorus e]
    have hC_int : (interior C).Nonempty :=
      interior_nonempty_of_convex_affineSpan_eq_top (convex_of_mem_covectorDecomp hC) hC_span
    have hCt : C ⊆ tconv V := fun _ hx ↦ by
      rw [tconv_eq_boundedSubcomplex hV, boundedSubcomplex_def]
      exact Set.mem_iUnion₂.mpr ⟨C, hC, hx⟩
    exact hC_int.mono (interior_mono hCt)
  · rintro ⟨x, hx⟩
    apply le_antisymm (tropDim_le_pred (tconv V))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
    let φ := chartContinuousLinearEquiv d
    have hnhds : φ.symm ⁻¹' tconv V ∈ nhds (φ x) :=
      φ.symm.continuous.continuousAt (by
        rw [φ.symm_apply_apply]; exact mem_interior_iff_mem_nhds.mp hx)
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ε, hε, hsub⟩ := hnhds
    let B : Set (TropProjTorus (d + 1)) := φ.symm '' Metric.ball (φ x) ε
    have hB_conv : Convex ℝ B :=
      (convex_ball (φ x) ε).linear_image φ.symm.toLinearEquiv.toLinearMap
    have hB_sub : B ⊆ tconv V := by
      rintro _ ⟨y, hy, rfl⟩
      exact hsub hy
    have hB_open : IsOpen (Metric.ball (φ x) ε) := Metric.isOpen_ball
    have hB_ne : (Metric.ball (φ x) ε).Nonempty := ⟨φ x, Metric.mem_ball_self hε⟩
    have hB_span' : affineSpan ℝ (Metric.ball (φ x) ε) = ⊤ := hB_open.affineSpan_eq_top hB_ne
    have hB_span : affineSpan ℝ B = ⊤ := by
      have hmap := AffineSubspace.map_span φ.symm.toLinearEquiv.toAffineEquiv.toAffineMap
        (Metric.ball (φ x) ε)
      rw [hB_span', AffineMap.map_top_of_surjective _ φ.symm.surjective] at hmap
      exact hmap.symm
    have hfin : FiniteDimensional ℝ (TropProjTorus (d + 1)) := finiteDimensional_tropProjTorus
    have hB_dim : Module.finrank ℝ (vectorSpan ℝ B) = d := by
      rw [← direction_affineSpan, hB_span, AffineSubspace.direction_top, finrank_top,
        finrank_tropProjTorus]
      simp
    have hle := le_tropDim_of_convex_subset hB_conv hB_sub
    simpa [hB_dim] using hle

/-- The finite collection `\mathcal{F}_P` of relatively open covector cells
(`intrinsicInterior ℝ C` for `C ∈ covectorDecomp V`). -/
noncomputable def relOpenCovectorCells {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) :
    Finset (Set (TropProjTorus e)) := by
  classical
  exact (covectorDecomp V).image (intrinsicInterior ℝ)

theorem relOpenCovectorCells_def {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) :
    relOpenCovectorCells V = by
      classical
      exact (covectorDecomp V).image (intrinsicInterior ℝ) := rfl

theorem mem_relOpenCovectorCells_iff {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    {F : Set (TropProjTorus e)} :
    F ∈ relOpenCovectorCells V ↔ ∃ C ∈ covectorDecomp V, intrinsicInterior ℝ C = F := by
  classical
  rw [relOpenCovectorCells_def, Finset.mem_image]

/-- A relatively open cell `T ∈ relOpenCovectorCells V` is an `i`-tentacle element if
`dim(T) ≤ i` and `T` is not contained in the closure of any cell `G ∈ relOpenCovectorCells V` of
dimension at least `i + 1`. -/
def IsTentacleElement {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) (i : ℕ)
    (T : Set (TropProjTorus e)) : Prop :=
  T ∈ relOpenCovectorCells V ∧
    Module.finrank ℝ (vectorSpan ℝ T) ≤ i ∧
    ¬ ∃ G ∈ relOpenCovectorCells V,
      i + 1 ≤ Module.finrank ℝ (vectorSpan ℝ G) ∧ T ⊆ closure G

theorem isTentacleElement_iff {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)} {i : ℕ}
    {T : Set (TropProjTorus e)} :
    IsTentacleElement V i T ↔
      T ∈ relOpenCovectorCells V ∧ Module.finrank ℝ (vectorSpan ℝ T) ≤ i ∧
        ¬ ∃ G ∈ relOpenCovectorCells V,
          i + 1 ≤ Module.finrank ℝ (vectorSpan ℝ G) ∧ T ⊆ closure G := Iff.rfl

/-- The `i`-trunk `Tr_i(P)` of `tconv V` (`\label{def:trunk}`, using `F ⊆ closure G`): union of
all relatively open covector cells `F` contained in the closure of some relatively open cell `G`
of dimension at least `i`. -/
noncomputable def iTrunk {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) (i : ℕ) :
    Set (TropProjTorus e) :=
  ⋃ F ∈ relOpenCovectorCells V,
    {x ∈ F | ∃ G ∈ relOpenCovectorCells V,
      i ≤ Module.finrank ℝ (vectorSpan ℝ G) ∧ F ⊆ closure G}

theorem iTrunk_def {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) (i : ℕ) :
    iTrunk V i = ⋃ F ∈ relOpenCovectorCells V,
      {x ∈ F | ∃ G ∈ relOpenCovectorCells V,
        i ≤ Module.finrank ℝ (vectorSpan ℝ G) ∧ F ⊆ closure G} := rfl

private theorem closure_intrinsicInterior_eq_of_convex_closed {e : ℕ} [NeZero e]
    {C : Set (TropProjTorus e)} (hconv : Convex ℝ C) (hcl : IsClosed C) :
    closure (intrinsicInterior ℝ C) = C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
    let φ := chartContinuousLinearEquiv m
    let C' : Set (Fin m → ℝ) := φ '' C
    have hC'_conv : Convex ℝ C' := hconv.linear_image φ.toLinearEquiv.toLinearMap
    have hC'_cl : IsClosed C' := (φ.toHomeomorph.isClosed_image).mpr hcl
    have hC'_ne : C'.Nonempty := hne.image φ
    let A : AffineSubspace ℝ (Fin m → ℝ) := affineSpan ℝ C'
    have hA_cl : IsClosed (A : Set (Fin m → ℝ)) := A.isClosed_of_finiteDimensional
    have hint_ne : (interior ((↑) ⁻¹' C' : Set A)).Nonempty := by
      have h := hC'_ne.intrinsicInterior hC'_conv
      rwa [intrinsicInterior, Set.image_nonempty] at h
    obtain ⟨p₀, hp₀⟩ := hC'_ne
    let p₀A : A := ⟨p₀, subset_affineSpan ℝ C' hp₀⟩
    let fA : A.direction →ᵃ[ℝ] Fin m → ℝ :=
      { toFun := fun v ↦ (v : Fin m → ℝ) + p₀
        linear := A.direction.subtype
        map_vadd' := fun v w ↦ by simp [vadd_eq_add]; abel }
    let S' : Set A.direction := fA ⁻¹' C'
    have hS'_conv : Convex ℝ S' := hC'_conv.affine_preimage fA
    have hS'_cl : IsClosed S' := hC'_cl.preimage (by
      change Continuous fun v : A.direction ↦ (v : Fin m → ℝ) + p₀
      fun_prop)
    let gA : A.direction → A := fun v ↦
      ⟨(v : Fin m → ℝ) + p₀, by
        have hv := AffineSubspace.vadd_mem_of_mem_direction v.2 p₀A.2
        simpa [vadd_eq_add] using hv⟩
    let gA_inv : A → A.direction := fun y ↦
      ⟨(y : Fin m → ℝ) - p₀, by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction y.2 p₀A.2⟩
    let φA : A.direction ≃ₜ A :=
      { toFun := gA
        invFun := gA_inv
        left_inv := fun v ↦ Subtype.ext (by simp [gA, gA_inv])
        right_inv := fun y ↦ Subtype.ext (by simp [gA, gA_inv])
        continuous_toFun := (by fun_prop : Continuous fun v : A.direction ↦
          (v : Fin m → ℝ) + p₀).subtype_mk _
        continuous_invFun := (by fun_prop : Continuous fun y : A ↦
          (y : Fin m → ℝ) - p₀).subtype_mk _ }
    have hpre_eq : φA ⁻¹' ((↑) ⁻¹' C' : Set A) = S' := by
      ext v
      simp [S', fA, φA, gA]
    have hS'_int : (interior S').Nonempty := by
      rw [← hpre_eq, ← φA.preimage_interior]
      obtain ⟨z, hz⟩ := hint_ne
      exact ⟨φA.symm z, by simpa using hz⟩
    have hclos_S' : closure (interior S') = S' := by
      rw [hS'_conv.closure_interior_eq_closure_of_nonempty_interior hS'_int, hS'_cl.closure_eq]
    have hclos_A : closure (interior ((↑) ⁻¹' C' : Set A)) = ((↑) ⁻¹' C' : Set A) := by
      have himg := congr_arg (fun s : Set A.direction ↦ φA '' s) hclos_S'
      rw [φA.image_closure, φA.image_interior] at himg
      have himg_eq : φA '' (φA ⁻¹' ((↑) ⁻¹' C' : Set A)) = ((↑) ⁻¹' C' : Set A) :=
        φA.toEquiv.image_preimage _
      rwa [← hpre_eq, himg_eq] at himg
    have himg_clos : closure (intrinsicInterior ℝ C') = C' := by
      have heq_cl : closure (intrinsicInterior ℝ C') =
          ((↑) : A → Fin m → ℝ) '' closure (interior ((↑) ⁻¹' C' : Set A)) := by
        rw [intrinsicInterior]
        exact hA_cl.isClosedEmbedding_subtypeVal.closure_image_eq _
      rw [heq_cl, hclos_A]
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨subset_affineSpan ℝ C' hy, hy⟩⟩
    have hφ_int : intrinsicInterior ℝ C' = φ '' intrinsicInterior ℝ C := by
      simpa [C'] using φ.toContinuousAffineEquiv.intrinsicInterior_image C
    rw [hφ_int,
      show (φ '' intrinsicInterior ℝ C) = φ.toHomeomorph '' intrinsicInterior ℝ C from rfl,
      ← φ.toHomeomorph.image_closure, show C' = φ.toHomeomorph '' C from rfl] at himg_clos
    exact φ.toHomeomorph.injective.image_injective himg_clos

private theorem affineSpan_intrinsicInterior_eq {e : ℕ} [NeZero e]
    {C : Set (TropProjTorus e)} (hconv : Convex ℝ C) (hcl : IsClosed C) :
    affineSpan ℝ (intrinsicInterior ℝ C) = affineSpan ℝ C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine le_antisymm (affineSpan_mono ℝ intrinsicInterior_subset) ?_
    have hcl_eq : closure (intrinsicInterior ℝ C) = C :=
      closure_intrinsicInterior_eq_of_convex_closed hconv hcl
    have hspan_cl : IsClosed (affineSpan ℝ (intrinsicInterior ℝ C) : Set (TropProjTorus e)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
      let φ := chartContinuousLinearEquiv m
      have hmap : AffineSubspace.map (φ.toLinearEquiv.toAffineEquiv.toAffineMap)
          (affineSpan ℝ (intrinsicInterior ℝ C)) =
          affineSpan ℝ (φ '' intrinsicInterior ℝ C) :=
        AffineSubspace.map_span _ _
      have hcl_im : IsClosed ((affineSpan ℝ (φ '' intrinsicInterior ℝ C) :
          AffineSubspace ℝ (Fin m → ℝ)) : Set (Fin m → ℝ)) :=
        (affineSpan ℝ (φ '' intrinsicInterior ℝ C)).isClosed_of_finiteDimensional
      rw [← hmap] at hcl_im
      change IsClosed (φ.toHomeomorph '' (affineSpan ℝ (intrinsicInterior ℝ C) :
        Set (TropProjTorus (m + 1)))) at hcl_im
      rwa [φ.toHomeomorph.isClosed_image] at hcl_im
    have hsub : C ⊆ (affineSpan ℝ (intrinsicInterior ℝ C) : Set (TropProjTorus e)) := by
      have hsub_int : intrinsicInterior ℝ C ⊆
          (affineSpan ℝ (intrinsicInterior ℝ C) : Set (TropProjTorus e)) :=
        subset_affineSpan ℝ (intrinsicInterior ℝ C)
      have hcl_sub := closure_minimal hsub_int hspan_cl
      rwa [hcl_eq] at hcl_sub
    exact affineSpan_le.mpr hsub

private theorem finrank_vectorSpan_intrinsicInterior {e : ℕ} [NeZero e]
    {C : Set (TropProjTorus e)} (hconv : Convex ℝ C) (hcl : IsClosed C) :
    Module.finrank ℝ (vectorSpan ℝ (intrinsicInterior ℝ C)) =
      Module.finrank ℝ (vectorSpan ℝ C) := by
  rw [← direction_affineSpan, ← direction_affineSpan,
    affineSpan_intrinsicInterior_eq hconv hcl]

private theorem exists_covectorCell_intrinsicInterior_mem {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {x : TropProjTorus e} {C₀ : Set (TropProjTorus e)}
    (hC₀ : C₀ ∈ covectorDecomp V) (hx : x ∈ C₀) :
    ∃ D ∈ covectorDecomp V, x ∈ intrinsicInterior ℝ D ∧ D ⊆ C₀ := by
  classical
  let 𝒮 : Finset (Set (TropProjTorus e)) :=
    (covectorDecomp V).filter fun D ↦ x ∈ D ∧ D ⊆ C₀
  have h𝒮_ne : 𝒮.Nonempty := ⟨C₀, Finset.mem_filter.mpr ⟨hC₀, hx, Set.Subset.rfl⟩⟩
  obtain ⟨D, hD_mem, hD_min⟩ := 𝒮.exists_min_image
    (fun D ↦ Module.finrank ℝ (vectorSpan ℝ D)) h𝒮_ne
  have hD_f := Finset.mem_filter.mp hD_mem
  have hD_decomp : D ∈ covectorDecomp V := hD_f.1
  have hxD : x ∈ D := hD_f.2.1
  have hDC₀ : D ⊆ C₀ := hD_f.2.2
  refine ⟨D, hD_decomp, ?_, hDC₀⟩
  by_contra hx_nint
  obtain ⟨hcell, R, hR⟩ := mem_covectorDecomp_iff.mp hD_decomp
  obtain ⟨_, S, hS, rfl⟩ := mem_covectorCells_iff.mp hcell
  let coordDiffMap : Fin e → Fin e → ℝ → (TropProjTorus e →ᴬ[ℝ] ℝ) := fun i j c ↦
    { toFun := fun z ↦ normVec z j - normVec z i - c
      linear :=
        { toFun := fun z ↦ normVec z j - normVec z i
          map_add' := fun z₁ z₂ ↦ by simp; ring
          map_smul' := fun a z ↦ by simp; ring }
      map_vadd' := fun v z ↦ by simp; ring
      cont := (((continuous_apply j).comp continuous_normVec).sub
        ((continuous_apply i).comp continuous_normVec)).sub continuous_const }
  have coordDiffMap_apply : ∀ (i j : Fin e) (c : ℝ) (z : TropProjTorus e),
      coordDiffMap i j c z = normVec z j - normVec z i - c := fun _ _ _ _ ↦ rfl
  let g : ({v : TropProjTorus e // v ∈ V} × Fin e) × Fin e → (TropProjTorus e →ᴬ[ℝ] ℝ) :=
    fun p ↦ if p.1.2 ∈ S p.1.1.1 then
      coordDiffMap p.2 p.1.2 (normVec (-p.1.1.1) p.2 - normVec (-p.1.1.1) p.1.2)
    else 0
  have hD_eq : covectorCell V S = {y | ∀ p, g p y ≤ 0} := by
    ext y
    rw [mem_covectorCell_iff]
    constructor
    · intro hy ⟨⟨⟨v, hv⟩, i⟩, j⟩
      dsimp [g]
      split_ifs with hi
      · by_cases hji : j = i
        · subst hji; simp [coordDiffMap_apply]
        · have hsec := mem_closedMinSector_iff.mp (hy v hv i hi) j hji
          rw [coordDiffMap_apply]
          linarith
      · simp
    · intro hy v hv i hi
      rw [mem_closedMinSector_iff]
      intro j _
      have hp := hy ⟨⟨⟨v, hv⟩, i⟩, j⟩
      dsimp [g] at hp
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hi).elim), coordDiffMap_apply] at hp
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  let φ := chartContinuousLinearEquiv m
  let φ_aff : (Fin m → ℝ) →ᴬ[ℝ] TropProjTorus (m + 1) :=
    { toAffineMap := φ.symm.toLinearEquiv.toAffineEquiv.toAffineMap
      cont := φ.symm.continuous }
  let g' : ({v : TropProjTorus (m + 1) // v ∈ V} × Fin (m + 1)) × Fin (m + 1) →
      ((Fin m → ℝ) →ᴬ[ℝ] ℝ) :=
    fun p ↦ (g p).comp φ_aff
  have hφD_eq : φ '' covectorCell V S = {y | ∀ p, g' p y ≤ 0} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩ p
      have hgz : g p z ≤ 0 := by rw [hD_eq] at hz; exact hz p
      simpa [g', φ_aff, φ.symm_apply_apply] using hgz
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [hD_eq]
      intro p
      simpa [g', φ_aff] using hy p
  have hφx_nint : φ x ∉ intrinsicInterior ℝ (φ '' covectorCell V S) := by
    intro hmem
    have himg : φ '' intrinsicInterior ℝ (covectorCell V S) =
        intrinsicInterior ℝ (φ '' covectorCell V S) := by
      simpa using (φ.toContinuousAffineEquiv.intrinsicInterior_image (covectorCell V S)).symm
    rw [← himg] at hmem
    exact hx_nint (φ.injective.mem_set_image.mp hmem)
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt g' hφD_eq] at hφx_nint
  push Not at hφx_nint
  have hφx_mem : φ x ∈ φ '' covectorCell V S := ⟨x, hxD, rfl⟩
  obtain ⟨p_idx, ⟨p₀, hp₀_mem, hp₀_lt⟩, hx_ge⟩ := hφx_nint hφx_mem
  rcases p_idx with ⟨⟨⟨v₀, hv₀⟩, i₀⟩, j₀⟩
  have hx_le : g' ⟨⟨⟨v₀, hv₀⟩, i₀⟩, j₀⟩ (φ x) ≤ 0 := (hφD_eq ▸ hφx_mem) _
  have hx_zero : g ⟨⟨⟨v₀, hv₀⟩, i₀⟩, j₀⟩ x = 0 := by
    have heq : g' ⟨⟨⟨v₀, hv₀⟩, i₀⟩, j₀⟩ (φ x) = g ⟨⟨⟨v₀, hv₀⟩, i₀⟩, j₀⟩ x := by
      simp [g', φ_aff, φ.symm_apply_apply]
    linarith
  have hi₀_mem : i₀ ∈ S v₀ := by
    by_contra hni
    have hp0 : g ⟨⟨⟨v₀, hv₀⟩, i₀⟩, j₀⟩ (φ.symm p₀) = 0 := by simp [g, hni]
    have hp0' : g' ⟨⟨⟨v₀, hv₀⟩, i₀⟩, j₀⟩ p₀ = 0 := by
      change g ⟨⟨⟨v₀, hv₀⟩, i₀⟩, j₀⟩ (φ.symm p₀) = 0
      exact hp0
    linarith
  have hj₀_ne : j₀ ≠ i₀ := by
    rintro hji
    subst hji
    have hp0 : g ⟨⟨⟨v₀, hv₀⟩, j₀⟩, j₀⟩ (φ.symm p₀) = 0 := by
      dsimp [g]
      split_ifs <;> simp [coordDiffMap_apply]
    have hp0' : g' ⟨⟨⟨v₀, hv₀⟩, j₀⟩, j₀⟩ p₀ = 0 := by
      change g ⟨⟨⟨v₀, hv₀⟩, j₀⟩, j₀⟩ (φ.symm p₀) = 0
      exact hp0
    linarith
  let S' : TropProjTorus (m + 1) → Finset (Fin (m + 1)) :=
    fun v ↦ if v = v₀ then insert j₀ (S v₀) else S v
  let D' := covectorCell V S'
  have hxD' : x ∈ D' := by
    rw [mem_covectorCell_iff]
    intro v hv i hi
    dsimp [S'] at hi
    split_ifs at hi with hvv₀
    · rw [hvv₀]
      rcases Finset.mem_insert.mp hi with hij₀ | hiS
      · rw [hij₀, mem_closedMinSector_iff]
        intro k _
        have hx_i0 := mem_closedMinSector_iff.mp
          (mem_covectorCell_iff.mp hxD v₀ hv₀ i₀ hi₀_mem) k
        have hxg : normVec (-v₀) j₀ + normVec x j₀ = normVec (-v₀) i₀ + normVec x i₀ := by
          dsimp [g] at hx_zero
          rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hi₀_mem).elim), coordDiffMap_apply] at hx_zero
          linarith
        by_cases hki0 : k = i₀
        · subst hki0; linarith
        · linarith [hx_i0 hki0]
      · exact mem_covectorCell_iff.mp hxD v₀ hv₀ i hiS
    · exact mem_covectorCell_iff.mp hxD v hv i hi
  have hD'_sub : D' ⊆ covectorCell V S := by
    intro y hy
    rw [mem_covectorCell_iff] at hy ⊢
    intro v hv i hi
    apply hy v hv i
    dsimp [S']
    split_ifs with hvv₀
    · subst hvv₀; exact Finset.mem_insert_of_mem hi
    · exact hi
  have hD'_decomp : D' ∈ covectorDecomp V := by
    refine mem_covectorDecomp_iff.mpr ⟨mem_covectorCells_iff.mpr ⟨⟨x, hxD'⟩, S', ?_, rfl⟩,
      R, hD'_sub.trans hR⟩
    intro v hv
    dsimp [S']
    split_ifs
    · exact Finset.insert_nonempty _ _
    · exact hS v hv
  have hD'_mem_𝒮 : D' ∈ 𝒮 :=
    Finset.mem_filter.mpr ⟨hD'_decomp, hxD', hD'_sub.trans hDC₀⟩
  have hD'_lt_dim : Module.finrank ℝ (vectorSpan ℝ D') <
      Module.finrank ℝ (vectorSpan ℝ (covectorCell V S)) := by
    have hD'_eq_sub : D' ⊆ {y ∈ covectorCell V S | g ⟨⟨⟨v₀, hv₀⟩, i₀⟩, j₀⟩ y = 0} := by
      intro y hy
      refine ⟨hD'_sub hy, ?_⟩
      have hy_j0 := mem_covectorCell_iff.mp hy v₀ hv₀ j₀ (by simp [S'])
      have hy_i0 := mem_covectorCell_iff.mp (hD'_sub hy) v₀ hv₀ i₀ hi₀_mem
      have hle1 := mem_closedMinSector_iff.mp hy_j0 i₀ hj₀_ne.symm
      have hle2 := mem_closedMinSector_iff.mp hy_i0 j₀ hj₀_ne
      dsimp [g]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hi₀_mem).elim), coordDiffMap_apply]
      linarith
    have hfin_torus : FiniteDimensional ℝ (TropProjTorus (m + 1)) := finiteDimensional_tropProjTorus
    have hp0_mem' : φ.symm p₀ ∈ covectorCell V S := by
      obtain ⟨z, hz, hzp⟩ := hp₀_mem
      rwa [← hzp, φ.symm_apply_apply]
    have hlt := (g ⟨⟨⟨v₀, hv₀⟩, i₀⟩, j₀⟩).toAffineMap.finrank_direction_inter_zero_lt
      ⟨x, hxD, hx_zero⟩ ⟨φ.symm p₀, hp0_mem', by
        simpa [g', φ_aff] using hp₀_lt.ne⟩
    have hle_mono := Submodule.finrank_mono (vectorSpan_mono ℝ hD'_eq_sub)
    rw [direction_affineSpan, direction_affineSpan] at hlt
    exact hle_mono.trans_lt hlt
  have hle_min := hD_min D' hD'_mem_𝒮
  omega

private theorem covectorCell_subset_of_mem_intrinsicInterior {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {A B : Set (TropProjTorus e)}
    (hA : A ∈ covectorDecomp V) (hB : B ∈ covectorDecomp V)
    {x : TropProjTorus e} (hxA : x ∈ intrinsicInterior ℝ A) (hxB : x ∈ B) :
    A ⊆ B := by
  obtain ⟨hcA, _⟩ := mem_covectorDecomp_iff.mp hA
  obtain ⟨_, SA, hSA, rfl⟩ := mem_covectorCells_iff.mp hcA
  obtain ⟨hcB, _⟩ := mem_covectorDecomp_iff.mp hB
  obtain ⟨_, SB, _, rfl⟩ := mem_covectorCells_iff.mp hcB
  intro y hy
  rw [mem_covectorCell_iff]
  intro v hv i hi
  obtain ⟨k, hk⟩ := hSA v hv
  have hx_k := mem_covectorCell_iff.mp (intrinsicInterior_subset hxA) v hv k hk
  have hx_i := mem_covectorCell_iff.mp hxB v hv i hi
  let c : ℝ := normVec (-v) k - normVec (-v) i
  let gmap : TropProjTorus e →ᴬ[ℝ] ℝ :=
    { toFun := fun z ↦ normVec z i - normVec z k - c
      linear :=
        { toFun := fun z ↦ normVec z i - normVec z k
          map_add' := fun z₁ z₂ ↦ by simp; ring
          map_smul' := fun a z ↦ by simp; ring }
      map_vadd' := fun w z ↦ by simp; ring
      cont := (((continuous_apply i).comp continuous_normVec).sub
        ((continuous_apply k).comp continuous_normVec)).sub continuous_const }
  have hge : ∀ z ∈ covectorCell V SA, 0 ≤ gmap z := by
    intro z hz
    have hzk := mem_covectorCell_iff.mp hz v hv k hk
    change 0 ≤ normVec z i - normVec z k - c
    by_cases hik : i = k
    · subst hik; simp [c]
    · linarith [mem_closedMinSector_iff.mp hzk i hik]
  have hx_g0 : gmap x = 0 := by
    change normVec x i - normVec x k - c = 0
    have h1 : normVec (-v) k + normVec x k ≤ normVec (-v) i + normVec x i := by
      by_cases hik : i = k
      · subst hik; exact le_rfl
      · exact mem_closedMinSector_iff.mp hx_k i hik
    have h2 : normVec (-v) i + normVec x i ≤ normVec (-v) k + normVec x k := by
      by_cases hki : k = i
      · subst hki; exact le_rfl
      · exact mem_closedMinSector_iff.mp hx_i k hki
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  let φ := chartContinuousLinearEquiv m
  have h0_y := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
    (g := gmap.toAffineMap.comp φ.symm.toLinearEquiv.toAffineEquiv.toAffineMap)
    (C := φ '' covectorCell V SA)
    (fun z ⟨w, hw, hzw⟩ ↦ by
      rw [← hzw]; simpa [φ.symm_apply_apply] using hge w hw)
    (by
      have himg := φ.toContinuousAffineEquiv.intrinsicInterior_image (covectorCell V SA)
      change φ x ∈ intrinsicInterior ℝ (φ.toContinuousAffineEquiv '' covectorCell V SA)
      rw [himg]
      exact ⟨x, hxA, rfl⟩)
    (by simpa [φ.symm_apply_apply] using hx_g0)
    ⟨y, hy, rfl⟩
  have h0_y' : normVec y i - normVec y k - c = 0 := by
    simpa [gmap, φ.symm_apply_apply] using h0_y
  have hy_k := mem_covectorCell_iff.mp hy v hv k hk
  rw [mem_closedMinSector_iff]
  intro j _
  have hy_kj : normVec (-v) k + normVec y k ≤ normVec (-v) j + normVec y j := by
    by_cases hjk : j = k
    · subst hjk; exact le_rfl
    · exact mem_closedMinSector_iff.mp hy_k j hjk
  linarith

private theorem eq_of_mem_intrinsicInterior_covectorCell {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {C₁ C₂ : Set (TropProjTorus e)}
    (hC₁ : C₁ ∈ covectorDecomp V) (hC₂ : C₂ ∈ covectorDecomp V)
    {x : TropProjTorus e} (hx₁ : x ∈ intrinsicInterior ℝ C₁) (hx₂ : x ∈ intrinsicInterior ℝ C₂) :
    intrinsicInterior ℝ C₁ = intrinsicInterior ℝ C₂ := by
  have h12 : C₁ ⊆ C₂ :=
    covectorCell_subset_of_mem_intrinsicInterior hC₁ hC₂ hx₁ (intrinsicInterior_subset hx₂)
  have h21 : C₂ ⊆ C₁ :=
    covectorCell_subset_of_mem_intrinsicInterior hC₂ hC₁ hx₂ (intrinsicInterior_subset hx₁)
  rw [Set.Subset.antisymm h12 h21]

/-- `iTrunk V i` equals the union of all cells `C ∈ covectorDecomp V` of dimension at least `i`. -/
theorem iTrunk_eq_biUnion_covectorDecomp {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e))
    (i : ℕ) :
    iTrunk V i =
      ⋃ C ∈ (covectorDecomp V).filter (fun C ↦ i ≤ Module.finrank ℝ (vectorSpan ℝ C)), C := by
  classical
  apply Set.Subset.antisymm
  · rintro x hx
    rw [iTrunk_def] at hx
    obtain ⟨F, hF, hxF, G, hG, hiG, hFG⟩ := by
      simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hx
    obtain ⟨D, hD, rfl⟩ := mem_relOpenCovectorCells_iff.mp hG
    have hD_cl : closure (intrinsicInterior ℝ D) = D :=
      closure_intrinsicInterior_eq_of_convex_closed
        (convex_of_mem_covectorDecomp hD) (isClosed_of_mem_covectorDecomp hD)
    have hD_dim : Module.finrank ℝ (vectorSpan ℝ (intrinsicInterior ℝ D)) =
        Module.finrank ℝ (vectorSpan ℝ D) :=
      finrank_vectorSpan_intrinsicInterior
        (convex_of_mem_covectorDecomp hD) (isClosed_of_mem_covectorDecomp hD)
    rw [hD_cl] at hFG
    rw [hD_dim] at hiG
    exact Set.mem_iUnion₂.mpr ⟨D, Finset.mem_filter.mpr ⟨hD, hiG⟩, hFG hxF⟩
  · rintro x hx
    obtain ⟨C, hC_f, hxC⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hC, hiC⟩ := Finset.mem_filter.mp hC_f
    obtain ⟨D, hD, hxD, hDC⟩ := exists_covectorCell_intrinsicInterior_mem hC hxC
    have hC_cl : closure (intrinsicInterior ℝ C) = C :=
      closure_intrinsicInterior_eq_of_convex_closed
        (convex_of_mem_covectorDecomp hC) (isClosed_of_mem_covectorDecomp hC)
    have hC_dim : Module.finrank ℝ (vectorSpan ℝ (intrinsicInterior ℝ C)) =
        Module.finrank ℝ (vectorSpan ℝ C) :=
      finrank_vectorSpan_intrinsicInterior
        (convex_of_mem_covectorDecomp hC) (isClosed_of_mem_covectorDecomp hC)
    rw [iTrunk_def]
    refine Set.mem_iUnion₂.mpr ⟨intrinsicInterior ℝ D,
      mem_relOpenCovectorCells_iff.mpr ⟨D, hD, rfl⟩, hxD,
      intrinsicInterior ℝ C, mem_relOpenCovectorCells_iff.mpr ⟨C, hC, rfl⟩,
      hC_dim.symm ▸ hiC, ?_⟩
    rw [hC_cl]
    exact intrinsicInterior_subset.trans hDC

/-- For `1 ≤ i` and `V.Nonempty`, `iTrunk V i` equals `tconv V` minus all `(i - 1)`-tentacles. -/
theorem iTrunk_eq_sdiff_tentacles {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    (hV : V.Nonempty) {i : ℕ} (hi : 1 ≤ i) :
    iTrunk V i =
      tconv V \ ⋃ T ∈ (by
        classical
        exact (relOpenCovectorCells V).filter (IsTentacleElement V (i - 1)) :
          Finset (Set (TropProjTorus e))), T := by
  classical
  have hi_eq : i - 1 + 1 = i := Nat.sub_add_cancel hi
  apply Set.Subset.antisymm
  · rintro x hx
    rw [iTrunk_def] at hx
    obtain ⟨F, hF, hxF, G, hG, hiG, hFG⟩ := by
      simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hx
    refine ⟨?_, ?_⟩
    · have hx_bi : x ∈ iTrunk V i := by
        rw [iTrunk_def]
        exact Set.mem_iUnion₂.mpr ⟨F, hF, hxF, G, hG, hiG, hFG⟩
      rw [iTrunk_eq_biUnion_covectorDecomp] at hx_bi
      obtain ⟨C, hCf, hxC⟩ := Set.mem_iUnion₂.mp hx_bi
      rw [tconv_eq_boundedSubcomplex hV, boundedSubcomplex_def]
      exact Set.mem_iUnion₂.mpr ⟨C, (Finset.mem_filter.mp hCf).1, hxC⟩
    · intro hx_tent
      obtain ⟨T, hTf, hxT⟩ := Set.mem_iUnion₂.mp hx_tent
      obtain ⟨hT_mem, hTent⟩ := Finset.mem_filter.mp hTf
      obtain ⟨CF, hCF, rfl⟩ := mem_relOpenCovectorCells_iff.mp hF
      obtain ⟨CT, hCT, rfl⟩ := mem_relOpenCovectorCells_iff.mp hT_mem
      have heq_FT := eq_of_mem_intrinsicInterior_covectorCell hCF hCT hxF hxT
      rw [← heq_FT] at hTent
      exact hTent.2.2 ⟨G, hG, hi_eq.symm ▸ hiG, hFG⟩
  · rintro x ⟨hx_tconv, hx_ntent⟩
    rw [tconv_eq_boundedSubcomplex hV, mem_boundedSubcomplex_iff] at hx_tconv
    obtain ⟨C, hC, hxC⟩ := hx_tconv
    obtain ⟨D, hD, hxD, _⟩ := exists_covectorCell_intrinsicInterior_mem hC hxC
    let F := intrinsicInterior ℝ D
    have hF_mem : F ∈ relOpenCovectorCells V := mem_relOpenCovectorCells_iff.mpr ⟨D, hD, rfl⟩
    have hxF : x ∈ F := hxD
    by_cases hdim : i ≤ Module.finrank ℝ (vectorSpan ℝ F)
    · rw [iTrunk_def]
      refine Set.mem_iUnion₂.mpr ⟨F, hF_mem, hxF, F, hF_mem, hdim, subset_closure⟩
    · have hdim_le : Module.finrank ℝ (vectorSpan ℝ F) ≤ i - 1 := by omega
      have hntent_F : ¬ IsTentacleElement V (i - 1) F := fun hT ↦
        hx_ntent (Set.mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hF_mem, hT⟩, hxF⟩)
      rw [isTentacleElement_iff] at hntent_F
      push Not at hntent_F
      obtain ⟨G, hG, hiG, hFG⟩ := hntent_F hF_mem hdim_le
      rw [hi_eq] at hiG
      rw [iTrunk_def]
      exact Set.mem_iUnion₂.mpr ⟨F, hF_mem, hxF, G, hG, hiG, hFG⟩

/-- Top-dimensional trunk `Tr_{e-1}(P) = closure (interior P)`. -/
def topTrunk {e : ℕ} (P : Set (TropProjTorus e)) : Set (TropProjTorus e) :=
  closure (interior P)

theorem topTrunk_def {e : ℕ} (P : Set (TropProjTorus e)) :
    topTrunk P = closure (interior P) := rfl

/-- For `V.Nonempty`, `iTrunk V (e - 1)` coincides with `topTrunk (tconv V)`. -/
theorem iTrunk_pred_eq_topTrunk {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    (hV : V.Nonempty) :
    iTrunk V (e - 1) = topTrunk (tconv V) := by
  classical
  rw [iTrunk_eq_biUnion_covectorDecomp, topTrunk_def]
  let ℱ := (covectorDecomp V).filter fun C ↦ e - 1 ≤ Module.finrank ℝ (vectorSpan ℝ C)
  have hcl_C : ∀ C ∈ ℱ, closure (interior C) = C := by
    intro C hCf
    obtain ⟨hC, hdim⟩ := Finset.mem_filter.mp hCf
    have hC_span : affineSpan ℝ C = ⊤ := by
      obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_covectorDecomp hC
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, subset_affineSpan ℝ C hx₀⟩,
        direction_affineSpan]
      have hfin : FiniteDimensional ℝ (TropProjTorus e) := finiteDimensional_tropProjTorus
      apply Submodule.eq_top_of_finrank_eq
      have hle : Module.finrank ℝ (vectorSpan ℝ C) ≤ Module.finrank ℝ (TropProjTorus e) :=
        Submodule.finrank_le _
      rw [finrank_tropProjTorus e] at hle ⊢
      exact le_antisymm hle hdim
    have hC_int : (interior C).Nonempty :=
      interior_nonempty_of_convex_affineSpan_eq_top (convex_of_mem_covectorDecomp hC) hC_span
    rw [closure_interior_eq_closure_of_convex_nonempty_interior (convex_of_mem_covectorDecomp hC)
      hC_int, (isClosed_of_mem_covectorDecomp hC).closure_eq]
  apply Set.Subset.antisymm
  · rintro x hx
    obtain ⟨C, hCf, hxC⟩ := Set.mem_iUnion₂.mp hx
    rw [← hcl_C C hCf] at hxC
    have hCt : C ⊆ tconv V := fun _ hx ↦ by
      rw [tconv_eq_boundedSubcomplex hV, boundedSubcomplex_def]
      exact Set.mem_iUnion₂.mpr ⟨C, (Finset.mem_filter.mp hCf).1, hx⟩
    exact closure_mono (interior_mono hCt) hxC
  · have hsub_int : interior (tconv V) ⊆ ⋃ C ∈ ℱ, C := by
      intro x hx
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
      let φ := chartContinuousLinearEquiv m
      let ℒ := (covectorDecomp V).filter fun C ↦ Module.finrank ℝ (vectorSpan ℝ C) < m
      have hℒ_nd : ∀ C ∈ ℒ, IsNowhereDense (φ '' C) := by
        intro C hCf
        obtain ⟨hC, hlt⟩ := Finset.mem_filter.mp hCf
        have hC_cl : IsClosed (φ '' C) :=
          (φ.toHomeomorph.isClosed_image).mpr (isClosed_of_mem_covectorDecomp hC)
        rw [hC_cl.isNowhereDense_iff]
        by_contra hne
        rw [← ne_eq, Set.nonempty_iff_ne_empty.symm] at hne
        have hspan' : affineSpan ℝ (φ '' C) = ⊤ :=
          top_unique <| (isOpen_interior.affineSpan_eq_top hne) ▸ affineSpan_mono ℝ interior_subset
        have hspan : affineSpan ℝ C = ⊤ := by
          have hmap := AffineSubspace.map_span φ.symm.toLinearEquiv.toAffineEquiv.toAffineMap
            (φ '' C)
          rw [hspan', AffineMap.map_top_of_surjective _ φ.symm.surjective] at hmap
          simpa [Set.image_image, φ.symm_apply_apply] using hmap.symm
        have hfin : FiniteDimensional ℝ (TropProjTorus (m + 1)) := finiteDimensional_tropProjTorus
        have hdim_C : Module.finrank ℝ (vectorSpan ℝ C) = m := by
          rw [← direction_affineSpan, hspan, AffineSubspace.direction_top, finrank_top,
            finrank_tropProjTorus]
          simp
        omega
      have h_int_empty : interior (⋃ C ∈ ℒ, φ '' C) = ∅ := by
        refine interior_biUnion_of_isClosed ?_ ℒ.countable_toSet hℒ_nd
        intro C hCf
        exact (φ.toHomeomorph.isClosed_image).mpr
          (isClosed_of_mem_covectorDecomp (Finset.mem_filter.mp hCf).1)
      have hℱ_closed : IsClosed (⋃ C ∈ ℱ, C) :=
        Set.Finite.isClosed_biUnion ℱ.finite_toSet fun C hCf ↦
          isClosed_of_mem_covectorDecomp (Finset.mem_filter.mp hCf).1
      by_contra hx_not
      let U := interior (tconv V) ∩ (⋃ C ∈ ℱ, C)ᶜ
      have hU_open : IsOpen U := isOpen_interior.inter hℱ_closed.isOpen_compl
      have hxU : x ∈ U := ⟨hx, hx_not⟩
      have hU_sub : φ '' U ⊆ ⋃ C ∈ ℒ, φ '' C := by
        rintro _ ⟨y, ⟨hy_int, hy_nℱ⟩, rfl⟩
        have hy_t : y ∈ boundedSubcomplex V :=
          (tconv_eq_boundedSubcomplex hV) ▸ interior_subset hy_int
        obtain ⟨C, hC, hyC⟩ := mem_boundedSubcomplex_iff.mp hy_t
        refine Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, ?_⟩, ⟨y, hyC, rfl⟩⟩
        by_contra hge
        push Not at hge
        have hCf : C ∈ ℱ := Finset.mem_filter.mpr ⟨hC, by simpa using hge⟩
        exact hy_nℱ (Set.mem_iUnion₂.mpr ⟨C, hCf, hyC⟩)
      have hφU_open : IsOpen (φ '' U) := φ.toHomeomorph.isOpenMap _ hU_open
      have hx_intℒ : φ x ∈ interior (⋃ C ∈ ℒ, φ '' C) :=
        interior_maximal hU_sub hφU_open ⟨x, hxU, rfl⟩
      rw [h_int_empty] at hx_intℒ
      exact hx_intℒ
    have hℱ_closed : IsClosed (⋃ C ∈ ℱ, C) :=
      Set.Finite.isClosed_biUnion ℱ.finite_toSet fun C hCf ↦
        isClosed_of_mem_covectorDecomp (Finset.mem_filter.mp hCf).1
    exact closure_minimal hsub_int hℱ_closed

/-- For any tropical polytope `P`, if `topTrunk P` is nonempty, then `topTrunk P` is itself a
tropical polytope. -/
theorem isTropicalPolytope_topTrunk {e : ℕ} [NeZero e] {P : Set (TropProjTorus e)}
    (hP : IsTropicalPolytope P) (hne : (topTrunk P).Nonempty) :
    IsTropicalPolytope (topTrunk P) := by
  classical
  obtain ⟨V, hV, rfl⟩ := hP
  have htr_trop : IsTropConvex (topTrunk (tconv V)) :=
    (isTropConvex_tconv V).interior.closure
  have htr_eq : topTrunk (tconv V) =
      ⋃ C ∈ (covectorDecomp V).filter (fun C ↦ e - 1 ≤ Module.finrank ℝ (vectorSpan ℝ C)), C := by
    rw [← iTrunk_pred_eq_topTrunk hV, iTrunk_eq_biUnion_covectorDecomp]
  let ℱ := (covectorDecomp V).filter fun C ↦ e - 1 ≤ Module.finrank ℝ (vectorSpan ℝ C)
  have hverts : ∀ C ∈ ℱ, ∃ W : Finset (TropProjTorus e), W.Nonempty ∧ C = tconv W := fun C hCf ↦
    (isPolytrope_of_mem_covectorDecomp (Finset.mem_filter.mp hCf).1).1
  choose W hW using hverts
  let U : Finset (TropProjTorus e) := ℱ.attach.biUnion fun C ↦ W C.1 C.2
  have hU_ne : U.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [htr_eq] at hx
    obtain ⟨C, hCf, _⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨w, hw⟩ := (hW C hCf).1
    exact ⟨w, Finset.mem_biUnion.mpr ⟨⟨C, hCf⟩, Finset.mem_attach _ _, hw⟩⟩
  refine ⟨U, hU_ne, ?_⟩
  apply Set.Subset.antisymm
  · rw [htr_eq]
    intro x hx
    obtain ⟨C, hCf, hxC⟩ := Set.mem_iUnion₂.mp hx
    rw [(hW C hCf).2] at hxC
    have hsub : W C hCf ⊆ U := fun w hw ↦
      Finset.mem_biUnion.mpr ⟨⟨C, hCf⟩, Finset.mem_attach _ _, hw⟩
    exact tconv_mono hsub hxC
  · refine tconv_minimal htr_trop ?_
    intro w hw
    obtain ⟨⟨C, hCf⟩, _, hwW⟩ := Finset.mem_biUnion.mp hw
    rw [htr_eq]
    refine Set.mem_iUnion₂.mpr ⟨C, hCf, ?_⟩
    rw [(hW C hCf).2]
    exact mem_tconv_of_mem hwW

/-- A pseudo-vertex of `tconv V`: a point `x ∈ tconv V` lying in at
least `e - 1` min-tropical hyperplanes of `\mathcal{A}^{\min}(V)`. -/
def IsPseudoVertex {e : ℕ} (V : Finset (TropProjTorus e))
    (x : TropProjTorus e) : Prop :=
  x ∈ tconv V ∧
    e - 1 ≤ (by classical exact ((minHyperplaneArrangement V).filter (fun H ↦ x ∈ H)).card)

theorem isPseudoVertex_iff {e : ℕ} {V : Finset (TropProjTorus e)}
    {x : TropProjTorus e} :
    IsPseudoVertex V x ↔
      x ∈ tconv V ∧
        e - 1 ≤ (by classical exact ((minHyperplaneArrangement V).filter (fun H ↦ x ∈ H)).card) :=
  Iff.rfl

private theorem isOpen_intrinsicInterior_of_affineSpan_eq_top {e : ℕ} [NeZero e]
    {D : Set (TropProjTorus e)} (hspan : affineSpan ℝ D = ⊤) :
    IsOpen (intrinsicInterior ℝ D) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  let φ := chartContinuousLinearEquiv m
  have hmap : AffineSubspace.map φ.toLinearEquiv.toAffineEquiv.toAffineMap (affineSpan ℝ D) =
      affineSpan ℝ (φ '' D) := AffineSubspace.map_span _ D
  rw [hspan, AffineMap.map_top_of_surjective _ φ.surjective] at hmap
  have heq : φ '' intrinsicInterior ℝ D = interior (φ '' D) := by
    have himg : φ '' intrinsicInterior ℝ D = intrinsicInterior ℝ (φ '' D) := by
      simpa using (φ.toContinuousAffineEquiv.intrinsicInterior_image D).symm
    rw [himg, intrinsicInterior, ← hmap]
    let f : (⊤ : AffineSubspace ℝ (Fin m → ℝ)) ≃ₜ (Fin m → ℝ) :=
      { toFun := Subtype.val
        invFun := fun z ↦ ⟨z, trivial⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    change f '' interior (f ⁻¹' (φ '' D)) = interior (φ '' D)
    rw [f.image_interior]
    exact congr_arg interior (f.toEquiv.image_preimage (φ '' D))
  have hopen_im : IsOpen (φ '' intrinsicInterior ℝ D) := heq ▸ isOpen_interior
  change IsOpen (φ.toHomeomorph '' intrinsicInterior ℝ D) at hopen_im
  rwa [φ.toHomeomorph.isOpen_image] at hopen_im

/-- Source erratum witness: replacing `F ⊆ closure G` by unclosed `F ⊆ G`
in the definition of `iTrunk` on `relOpenCovectorCells` produces a non-closed set even when
`(topTrunk (tconv V)).Nonempty` holds. -/
theorem unclosedRelOpenTrunk_not_isClosed_example :
    ∃ (V : Finset (TropProjTorus 3)),
      V.Nonempty ∧
      (topTrunk (tconv V)).Nonempty ∧
      ¬ IsClosed (⋃ F ∈ relOpenCovectorCells V,
        {x ∈ F | ∃ G ∈ relOpenCovectorCells V,
          2 ≤ Module.finrank ℝ (vectorSpan ℝ G) ∧ F ⊆ G}) := by
  classical
  let v₀ : TropProjTorus 3 := mkProj ![0, 0, 0]
  let v₁ : TropProjTorus 3 := mkProj ![1, 0, 0]
  let v₂ : TropProjTorus 3 := mkProj ![0, 1, 0]
  let v₃ : TropProjTorus 3 := mkProj ![0, 0, 1]
  let V : Finset (TropProjTorus 3) := {v₀, v₁, v₂, v₃}
  have hint_ne : (interior (tconv V)).Nonempty := by
    let φ := chartContinuousLinearEquiv 2
    have hball_sub : φ.symm '' {y : Fin 2 → ℝ | 0 < y 0 ∧ y 0 < 1 / 2 ∧ 0 < y 1 ∧ y 1 < 1 / 2} ⊆
        tconv V := by
      rintro _ ⟨y, ⟨hy0_pos, hy0_lt, hy1_pos, hy1_lt⟩, rfl⟩
      let u : Fin 3 → ℝ := ![0, y 0, y 1]
      have hu_eq : φ.symm y = mkProj u := by
        apply φ.injective
        ext i
        rw [φ.apply_symm_apply, chartContinuousLinearEquiv_apply, chartLinearEquiv_apply,
          normVec_mkProj_apply]
        fin_cases i <;> simp [u]
      rw [hu_eq]
      let c : TropProjTorus 3 → ℝ := fun v ↦
        if v = v₀ then 0
        else if v = v₁ then -1
        else if v = v₂ then y 0 - 1
        else y 1 - 1
      have hc0 : c v₀ = 0 := by simp [c]
      have hc1 : c v₁ = -1 := by
        have h10 : v₁ ≠ v₀ := by
          intro h; have := congr_arg (fun z ↦ normVec z 1) h
          simp [v₁, v₀] at this
        simp [c, h10]
      have hc2 : c v₂ = y 0 - 1 := by
        have h20 : v₂ ≠ v₀ := by
          intro h; have := congr_arg (fun z ↦ normVec z 1) h
          simp [v₂, v₀] at this
        have h21 : v₂ ≠ v₁ := by
          intro h; have := congr_arg (fun z ↦ normVec z 1) h
          simp [v₂, v₁] at this; norm_num at this
        simp [c, h20, h21]
      have hc3 : c v₃ = y 1 - 1 := by
        have h30 : v₃ ≠ v₀ := by
          intro h; have := congr_arg (fun z ↦ normVec z 2) h
          simp [v₃, v₀] at this
        have h31 : v₃ ≠ v₁ := by
          intro h; have := congr_arg (fun z ↦ normVec z 2) h
          simp [v₃, v₁] at this; norm_num at this
        have h32 : v₃ ≠ v₂ := by
          intro h; have := congr_arg (fun z ↦ normVec z 2) h
          simp [v₃, v₂] at this
        simp [c, h30, h31, h32]
      have hu_lin : u = tropLinComb V (Finset.insert_nonempty _ _) c normVec := by
        ext j
        rw [tropLinComb_apply]
        apply le_antisymm
        · fin_cases j
          · refine le_trans ?_ (Finset.le_sup' (fun v ↦ c v + normVec v 0)
              (by simp [V] : v₀ ∈ V))
            simp [u, hc0, v₀]
          · refine le_trans ?_ (Finset.le_sup' (fun v ↦ c v + normVec v 1)
              (by simp [V] : v₂ ∈ V))
            simp [u, hc2, v₂]
          · refine le_trans ?_ (Finset.le_sup' (fun v ↦ c v + normVec v 2)
              (by simp [V] : v₃ ∈ V))
            simp [u, hc3, v₃]
        · rw [Finset.sup'_le_iff]
          intro v hv
          simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · fin_cases j <;> simp [u, hc0, v₀] <;> linarith
          · fin_cases j <;> simp [u, hc1, v₁] <;> linarith
          · fin_cases j <;> simp [u, hc2, v₂] <;> linarith
          · fin_cases j <;> simp [u, hc3, v₃] <;> linarith
      rw [hu_lin]
      exact mkProj_tropLinComb_mem_of_isTropConvex (isTropConvex_tconv V) V
        (Finset.insert_nonempty _ _) c normVec fun v hv ↦ by
          simpa only [mkProj_normVec] using mem_tconv_of_mem hv
    let U₀ : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | 0 < y 0 ∧ y 0 < 1 / 2 ∧ 0 < y 1 ∧ y 1 < 1 / 2}
    have hU₀_open : IsOpen U₀ := by
      have hU₀_eq : U₀ =
          ({y : Fin 2 → ℝ | 0 < y 0} ∩ {y : Fin 2 → ℝ | y 0 < 1 / 2}) ∩
          ({y : Fin 2 → ℝ | 0 < y 1} ∩ {y : Fin 2 → ℝ | y 1 < 1 / 2}) := by
        ext y; simp [U₀, and_assoc]
      rw [hU₀_eq]
      exact ((isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt (continuous_apply 1) continuous_const))
    have hU₀_ne : U₀.Nonempty := ⟨fun _ ↦ 1 / 4, by norm_num [U₀]⟩
    obtain ⟨y₀, hy₀⟩ := hU₀_ne
    have him_open : IsOpen (φ.symm '' U₀) := φ.symm.toHomeomorph.isOpenMap _ hU₀_open
    exact ⟨φ.symm y₀, interior_maximal hball_sub him_open ⟨y₀, hy₀, rfl⟩⟩
  refine ⟨V, Finset.insert_nonempty _ _, hint_ne.mono subset_closure, ?_⟩
  let S := ⋃ F ∈ relOpenCovectorCells V,
    {x ∈ F | ∃ G ∈ relOpenCovectorCells V, 2 ≤ Module.finrank ℝ (vectorSpan ℝ G) ∧ F ⊆ G}
  have hS_open : IsOpen S := by
    have hS_eq : S = ⋃ G ∈ (relOpenCovectorCells V).filter
        (fun G ↦ 2 ≤ Module.finrank ℝ (vectorSpan ℝ G)), G := by
      ext x
      simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨F, _, hxF, G, hG, hdim, hFG⟩
        exact ⟨G, ⟨hG, hdim⟩, hFG hxF⟩
      · rintro ⟨G, ⟨hG, hdim⟩, hxG⟩
        exact ⟨G, hG, hxG, G, hG, hdim, Set.Subset.rfl⟩
    rw [hS_eq]
    refine isOpen_biUnion fun G hGf ↦ ?_
    obtain ⟨hG, hdim⟩ := Finset.mem_filter.mp hGf
    obtain ⟨D, hD, rfl⟩ := mem_relOpenCovectorCells_iff.mp hG
    have hD_span : affineSpan ℝ D = ⊤ := by
      have hdim_D : Module.finrank ℝ (vectorSpan ℝ D) = 2 := by
        rw [← finrank_vectorSpan_intrinsicInterior (convex_of_mem_covectorDecomp hD)
          (isClosed_of_mem_covectorDecomp hD)]
        have hle := Submodule.finrank_le (vectorSpan ℝ (intrinsicInterior ℝ D))
        have hfin : FiniteDimensional ℝ (TropProjTorus 3) := finiteDimensional_tropProjTorus
        rw [finrank_tropProjTorus 3] at hle
        omega
      obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_covectorDecomp hD
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, subset_affineSpan ℝ D hx₀⟩,
        direction_affineSpan]
      have hfin : FiniteDimensional ℝ (TropProjTorus 3) := finiteDimensional_tropProjTorus
      apply Submodule.eq_top_of_finrank_eq
      rw [hdim_D, finrank_tropProjTorus 3]
    exact isOpen_intrinsicInterior_of_affineSpan_eq_top hD_span
  have hS_ne : S.Nonempty := by
    have hdim : tropDim (tconv V) = 2 :=
      (tropDim_eq_pred_iff_interior_nonempty (Finset.insert_nonempty _ _)).mpr hint_ne
    rw [tropDim_tconv_eq_sup_covectorDecomp (Finset.insert_nonempty _ _)] at hdim
    have hne_decomp : (covectorDecomp V).Nonempty := by
      have hv_mem : v₀ ∈ boundedSubcomplex V := by
        rw [← tconv_eq_boundedSubcomplex (Finset.insert_nonempty _ _)]
        exact mem_tconv_of_mem (by simp)
      obtain ⟨C, hC, _⟩ := mem_boundedSubcomplex_iff.mp hv_mem
      exact ⟨C, hC⟩
    obtain ⟨C, hC, hmax⟩ := Finset.exists_mem_eq_sup' hne_decomp
      (fun C ↦ Module.finrank ℝ (vectorSpan ℝ C))
    have hC_dim : 2 ≤ Module.finrank ℝ (vectorSpan ℝ C) := by
      have hsup_eq : (covectorDecomp V).sup' hne_decomp
          (fun D ↦ Module.finrank ℝ (vectorSpan ℝ D)) =
          (covectorDecomp V).sup (fun D ↦ Module.finrank ℝ (vectorSpan ℝ D)) := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro D hD
          exact Finset.le_sup (f := fun D : Set (TropProjTorus 3) ↦
            Module.finrank ℝ (vectorSpan ℝ D)) hD
        · rw [Finset.sup_le_iff]; intro D hD
          exact Finset.le_sup' (fun D : Set (TropProjTorus 3) ↦
            Module.finrank ℝ (vectorSpan ℝ D)) hD
      linarith
    have hx_ex : ∃ x : TropProjTorus 3, x ∈ intrinsicInterior ℝ C := by
      let φ := chartContinuousLinearEquiv 2
      have hne_im : (φ '' C).Nonempty := (nonempty_of_mem_covectorDecomp hC).image φ
      have hconv_im : Convex ℝ (φ '' C) :=
        (convex_of_mem_covectorDecomp hC).linear_image φ.toLinearEquiv.toLinearMap
      obtain ⟨y, hy⟩ := hne_im.intrinsicInterior hconv_im
      have himg := φ.toContinuousAffineEquiv.intrinsicInterior_image C
      have hy' : y ∈ intrinsicInterior ℝ (φ.toContinuousAffineEquiv '' C) := hy
      rw [himg] at hy'
      obtain ⟨x, hx, _⟩ := hy'
      exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hx_ex
    have hG_mem : intrinsicInterior ℝ C ∈ relOpenCovectorCells V :=
      mem_relOpenCovectorCells_iff.mpr ⟨C, hC, rfl⟩
    have hG_dim : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (intrinsicInterior ℝ C)) := by
      rwa [finrank_vectorSpan_intrinsicInterior (convex_of_mem_covectorDecomp hC)
        (isClosed_of_mem_covectorDecomp hC)]
    refine ⟨x, Set.mem_iUnion₂.mpr ⟨intrinsicInterior ℝ C, hG_mem, hx,
      intrinsicInterior ℝ C, hG_mem, hG_dim, Set.Subset.rfl⟩⟩
  have hS_ne_univ : S ≠ Set.univ := by
    intro huniv
    have hS_sub : S ⊆ tconv V := by
      rintro x hx
      obtain ⟨F, _, hxF, G, hG, _, hFG⟩ := by
        simpa only [S, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hx
      obtain ⟨D, hD, rfl⟩ := mem_relOpenCovectorCells_iff.mp hG
      have hxD : x ∈ D := intrinsicInterior_subset (hFG hxF)
      rw [tconv_eq_boundedSubcomplex (Finset.insert_nonempty _ _), mem_boundedSubcomplex_iff]
      exact ⟨D, hD, hxD⟩
    have ht_univ : tconv V = Set.univ := Set.eq_univ_of_univ_subset (huniv ▸ hS_sub)
    let R : ℝ := (V ×ˢ V).sup' (Finset.Nonempty.product (Finset.insert_nonempty _ _)
      (Finset.insert_nonempty _ _)) (fun p ↦ tropDist p.1 p.2)
    have hpt : mkProj ![0, R + 1, 0] ∈ tconv V := ht_univ ▸ Set.mem_univ _
    have hv0 : v₀ ∈ tconv V := mem_tconv_of_mem (by simp [V])
    have hdiam := tropDist_le_sup_of_mem_tconv (Finset.insert_nonempty _ _) hv0 hpt
    have hle : tropDist v₀ (mkProj ![0, R + 1, 0]) ≤ R := hdiam
    have h01 : R + 1 ≤ tropDist v₀ (mkProj ![0, R + 1, 0]) := by
      have hraw : rawTropDist (normVec v₀) (normVec (mkProj ![0, R + 1, 0])) ≤
          tropDist v₀ (mkProj ![0, R + 1, 0]) := by rw [tropDist_def]
      rw [rawTropDist_le_iff] at hraw
      have h := hraw 0 1
      simp only [v₀, normVec_mkProj_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        sub_zero, sub_self, zero_sub] at h
      have h' := hraw 1 0
      simp only [v₀, normVec_mkProj_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        sub_zero, sub_self, zero_sub] at h'
      have hdist_symm : tropDist v₀ (mkProj ![0, R + 1, 0]) =
          tropDist (mkProj ![0, R + 1, 0]) v₀ := tropDist_comm _ _
      have hraw' : rawTropDist (normVec (mkProj ![0, R + 1, 0])) (normVec v₀) ≤
          tropDist (mkProj ![0, R + 1, 0]) v₀ := by rw [tropDist_def]
      rw [rawTropDist_le_iff] at hraw'
      have h10 := hraw' 1 0
      simp only [v₀, normVec_mkProj_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        sub_zero, sub_self] at h10
      linarith
    linarith
  intro hS_closed
  have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
  let _ : ConnectedSpace (TropProjTorus 3) :=
    (chartContinuousLinearEquiv 2).symm.toHomeomorph.surjective.connectedSpace
      (chartContinuousLinearEquiv 2).symm.continuous
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact hS_ne.ne_empty hemp
  · exact hS_ne_univ huniv

end Papers.arxiv_2303_02539
