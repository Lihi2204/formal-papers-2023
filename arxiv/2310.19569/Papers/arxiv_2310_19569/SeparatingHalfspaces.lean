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

public import Papers.arxiv_2310_19569.StratifiedDefs

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Basis.SMul
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Separating Basis Half-Spaces, Equation `(H)` Bounds, and Existence of Condition `(A)`

Formalizes Definition 4.6, Equation `(H)`, Lemma 4.7 (`\label{lem:sep}`), and Lemma 4.8
(`\label{lem:a}`) of Inoue–Nakamura (`arXiv:2310.19569`, Section 4.1.4):

- **Definition 4.6 (`\label{defi:ah}`)**: topological interior and relative interior of
  `basisHalfspace (Set.range b)` for a finite `ℝ`-basis `b`, boundary inclusion
  `Set.range b ⊆ basisHalfspace (Set.range b) \ interior (basisHalfspace (Set.range b))`,
  scaled simplex basis `scaledSimplexBasis`, and coordinate characterization
  `mem_basisHalfspace_scaled_iff`.
- **Equation `(H)` (`bound_v12.tex` lines 1158–1163)**: strict bounds
  `0 < halfspaceScaleH L a ≤ a v < 1` and supremum attainment
  `halfspaceScaleH L a • growthPolytope L ⊆ basisHalfspace (...)`.
- **Lemma 4.7 (`\label{lem:sep}`)**: existence of a separating closed half-space `H'` in
  `affineSpan ℝ σ` avoiding `v` and `intrinsicInterior ℝ Δ` while containing `F'` when `2 ≤ n`.
- **Lemma 4.8 (`\label{lem:a}`)**: existence of vertex weights `a : Δ.extremePoints ℝ → ℝ`
  satisfying `SatisfiesCondA L v F a` for all `n ≥ 1`.

## Main declarations

- `interior_basisHalfspace_range_basis`, `intrinsicInterior_basisHalfspace_range_basis`,
  `basis_subset_basisHalfspace_diff_interior`
- `scaledSimplexBasis`, `scaledSimplexBasis_apply`, `coord_scaledSimplexBasis`,
  `mem_basisHalfspace_scaled_iff`
- `WeightedDirectedGraph.halfspaceScaleH_pos`, `WeightedDirectedGraph.halfspaceScaleH_le_a_self`,
  `WeightedDirectedGraph.halfspaceScaleH_lt_one`,
  `WeightedDirectedGraph.halfspaceScaleH_smul_growthPolytope_subset`
- `WeightedDirectedGraph.StratifiedInvariants.hVal_pos`,
  `WeightedDirectedGraph.StratifiedInvariants.hVal_le_aVal`,
  `WeightedDirectedGraph.StratifiedInvariants.hVal_lt_one`,
  `WeightedDirectedGraph.StratifiedInvariants.hVal_smul_growthPolytope_subset`
- `WeightedDirectedGraph.exists_separating_subspaceHalfspace_of_two_le`
- `WeightedDirectedGraph.exists_satisfiesCondA`

## Source correspondence

- `bound_v12.tex` Section 4.1.4, `\label{defi:ah}` (lines 1135–1163), `\label{lem:sep}`
  (lines 1168–1244), and `\label{lem:a}` (lines 1246–1314).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal RealInnerProductSpace

/-! ### 1. Definition 4.6 Boundary Property and Scaled Simplex Basis -/

section BasisHalfspaceBoundary

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsModuleTopology ℝ E] [Fintype ι] [Nonempty ι] (b : Module.Basis ι ℝ E)

/-- For a finite `ℝ`-basis `b` on a nonempty index set, the topological interior of
`basisHalfspace (Set.range b)` is `{z | ∑ i, b.coord i z < 1}` (`bound_v12.tex` Def 4.6). -/
theorem interior_basisHalfspace_range_basis :
    interior (basisHalfspace (Set.range b)) = {z : E | ∑ i : ι, b.coord i z < 1} := by
  have : ContinuousAdd E := IsModuleTopology.toContinuousAdd ℝ E
  let ψ : E →ₗ[ℝ] ℝ := ∑ i : ι, b.coord i
  have hψ_cont : Continuous ψ := IsModuleTopology.continuous_of_linearMap ψ
  have heq : basisHalfspace (Set.range b) = {z : E | ψ z ≤ 1} := by
    ext z
    rw [mem_basisHalfspace_range_basis_iff b]
    simp [ψ]
  rw [heq]
  have hψ_open : IsOpen {z : E | ∑ i : ι, b.coord i z < 1} := by
    simpa only [ψ, LinearMap.sum_apply] using isOpen_lt hψ_cont continuous_const
  refine Set.Subset.antisymm ?_
    (interior_maximal (fun z (hz : ∑ i : ι, b.coord i z < 1) ↦ by
      change ψ z ≤ 1; simp only [ψ, LinearMap.sum_apply]; exact hz.le) hψ_open)
  intro z hz
  have hle1 : ψ z ≤ 1 := interior_subset hz
  change ∑ i : ι, b.coord i z < 1
  refine lt_of_le_of_ne (by simpa [ψ, LinearMap.sum_apply] using hle1) fun h1 ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hψ_b : ψ (b i₀) = 1 := by
    simp only [ψ, LinearMap.sum_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne
      simp [Finsupp.single_eq_of_ne hne]
    · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  have hcont : Continuous fun t : ℝ ↦ z + t • b i₀ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ z + t • b i₀) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    simpa [zero_smul, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (htend.eventually (mem_interior_iff_mem_nhds.mp hz))).exists
  have hval : ψ (z + t • b i₀) = 1 + t := by
    have hψz : ψ z = 1 := by simpa [ψ, LinearMap.sum_apply] using h1
    rw [map_add, map_smul, hψz, hψ_b, smul_eq_mul, mul_one]
  have hle : ψ (z + t • b i₀) ≤ 1 := ht_mem
  linarith [mem_Ioi.mp ht_pos]

omit [IsModuleTopology ℝ E] [Fintype ι] [Nonempty ι] in
/-- Since `basisHalfspace (Set.range b)` has nonempty interior (containing `0`), its affine span is
`⊤` and its `intrinsicInterior` agrees with `interior`. -/
theorem intrinsicInterior_basisHalfspace_range_basis [Finite ι] :
    intrinsicInterior ℝ (basisHalfspace (Set.range b)) =
      interior (basisHalfspace (Set.range b)) := by
  have := Fintype.ofFinite ι
  let S := basisHalfspace (Set.range b)
  have hspan : affineSpan ℝ S = ⊤ := by
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨0, subset_affineSpan ℝ S (zero_mem_basisHalfspace _), trivial⟩
    rw [direction_affineSpan, AffineSubspace.direction_top, eq_top_iff]
    intro x _
    rw [← b.sum_repr x]
    refine (vectorSpan ℝ S).sum_mem fun i _ ↦ ?_
    have hbi : b i ∈ vectorSpan ℝ S := by
      simpa using vsub_mem_vectorSpan ℝ (subset_basisHalfspace (Set.range b) ⟨i, rfl⟩)
        (zero_mem_basisHalfspace _)
    exact (vectorSpan ℝ S).smul_mem (b.repr x i) hbi
  ext x
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds, hspan]
  simp

omit [Fintype ι] in
/-- Every basis vector `b i` lies in the boundary `H(range b) \ interior H(range b)`
(`bound_v12.tex` Definition 4.6, `\label{defi:ah}`). -/
theorem basis_subset_basisHalfspace_diff_interior [Finite ι] :
    Set.range b ⊆ basisHalfspace (Set.range b) \ interior (basisHalfspace (Set.range b)) := by
  have := Fintype.ofFinite ι
  rintro _ ⟨i, rfl⟩
  refine ⟨subset_basisHalfspace (Set.range b) ⟨i, rfl⟩, ?_⟩
  rw [interior_basisHalfspace_range_basis b, Set.mem_ofPred_eq, not_lt]
  have hsum : ∑ j : ι, b.coord j (b i) = 1 := by
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      simp [Finsupp.single_eq_of_ne hne]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  linarith

end BasisHalfspaceBoundary

section ScaledSimplexBasis

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsModuleTopology ℝ E] [FiniteDimensional ℝ E]

/-- Rescaled basis `v' ↦ a v' • v'.1` of `E` obtained from `simplexBasis` when `∀ v', 0 < a v'`
(`bound_v12.tex` Section 4.1.4). -/
noncomputable def scaledSimplexBasis (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (a : Δ.extremePoints ℝ → ℝ)
    (ha_pos : ∀ v' : Δ.extremePoints ℝ, 0 < a v') :
    Module.Basis (Δ.extremePoints ℝ) ℝ E :=
  (simplexBasis P hP h0 hσ hΔsub hΔ).unitsSMul fun v' ↦ Units.mk0 (a v') (ha_pos v').ne'

@[simp, grind =]
theorem scaledSimplexBasis_apply (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (a : Δ.extremePoints ℝ → ℝ)
    (ha_pos : ∀ v' : Δ.extremePoints ℝ, 0 < a v') (v' : Δ.extremePoints ℝ) :
    scaledSimplexBasis P hP h0 hσ hΔsub hΔ a ha_pos v' = a v' • v'.1 := by
  rw [scaledSimplexBasis, Module.Basis.unitsSMul_apply, simplexBasis_apply]
  rfl

/-- Coordinate functional of `scaledSimplexBasis` divides `simplexCoord` by `a v'`. -/
theorem coord_scaledSimplexBasis (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (a : Δ.extremePoints ℝ → ℝ)
    (ha_pos : ∀ v' : Δ.extremePoints ℝ, 0 < a v') (v' : Δ.extremePoints ℝ) (z : E) :
    (scaledSimplexBasis P hP h0 hσ hΔsub hΔ a ha_pos).coord v' z =
      simplexCoord P hP h0 hσ hΔsub hΔ v' z / a v' := by
  rw [scaledSimplexBasis, Module.Basis.coord_unitsSMul, LinearMap.smul_apply, simplexCoord_def,
    Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, div_eq_inv_mul]

/-- Coordinate characterization of `basisHalfspace (Set.range fun v' ↦ a v' • v'.1)`. -/
theorem mem_basisHalfspace_scaled_iff (P : Set E) {σ Δ : Set E} [Fintype (Δ.extremePoints ℝ)]
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {a : Δ.extremePoints ℝ → ℝ}
    (ha_pos : ∀ v' : Δ.extremePoints ℝ, 0 < a v') {z : E} :
    z ∈ basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1) ↔
      ∑ v' : Δ.extremePoints ℝ, simplexCoord P hP h0 hσ hΔsub hΔ v' z / a v' ≤ 1 := by
  let b := scaledSimplexBasis P hP h0 hσ hΔsub hΔ a ha_pos
  have hrange : Set.range b = Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1 := by
    ext x
    simp [b, scaledSimplexBasis_apply]
  rw [← hrange, mem_basisHalfspace_range_basis_iff b]
  simp_rw [b, coord_scaledSimplexBasis]

end ScaledSimplexBasis

/-! ### 2. Equation `(H)` Bounds on `halfspaceScaleH` -/

namespace WeightedDirectedGraph

section HalfspaceScaleHBounds

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

private lemma halfspaceScaleH_spec (hG : G.IsStronglyConnected) [Nonempty V]
    {σ Δ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (v : Δ.extremePoints ℝ)
    {a : Δ.extremePoints ℝ → ℝ} (ha_pos : ∀ v' : Δ.extremePoints ℝ, 0 < a v') (hav_lt : a v < 1) :
    0 < G.halfspaceScaleH L a ∧ G.halfspaceScaleH L a ≤ a v ∧
      G.halfspaceScaleH L a • G.growthPolytope L ⊆
        basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1) := by
  classical
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ.extremePoints_finite.fintype
  let P := G.growthPolytope L
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let H' := basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1)
  let ψ : LatticeReal L →ₗ[ℝ] ℝ :=
    ∑ v' : Δ.extremePoints ℝ, (a v')⁻¹ • simplexCoord P hP h0 hσ hΔsub hΔ v'
  have hψ_apply (z : LatticeReal L) :
      ψ z = ∑ v' : Δ.extremePoints ℝ, simplexCoord P hP h0 hσ hΔsub hΔ v' z / a v' := by
    simp [ψ, LinearMap.sum_apply, div_eq_inv_mul]
  have hmem_H' (z : LatticeReal L) : z ∈ H' ↔ ψ z ≤ 1 := by
    rw [mem_basisHalfspace_scaled_iff P hP h0 hσ hΔsub hΔ ha_pos, hψ_apply]
  have hψ_v : ψ v.1 = (a v)⁻¹ := by
    rw [hψ_apply, Finset.sum_eq_single v]
    · simp
    · intro v' _ hne
      rw [simplexCoord_eq_zero_of_ne P hP h0 hσ hΔsub hΔ hne, zero_div]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))
  have hv_mem_P : v.1 ∈ P := hσ.isFace.subset (hΔsub (extremePoints_subset v.2))
  let e := moduleTopologyEquivEuclidean (LatticeReal L)
  have hP_comp : IsCompact P := by
    have hcomp_e := (hP.image_linearMap e.toLinearMap).isCompact
    simpa [show (e.symm : _ → _) '' ((e : _ → _) '' P) = P by ext; simp] using
      hcomp_e.image e.symm.continuous
  have hψ_cont : Continuous ψ := IsModuleTopology.continuous_of_linearMap ψ
  obtain ⟨p₀, hp₀P, hp₀_max⟩ :=
    hP_comp.exists_isMaxOn ⟨v.1, hv_mem_P⟩ hψ_cont.continuousOn
  set M := ψ p₀
  have hM_ge_v : (a v)⁻¹ ≤ M := by
    rw [← hψ_v]
    exact hp₀_max hv_mem_P
  have hM_gt_one : 1 < M := lt_of_lt_of_le ((one_lt_inv₀ (ha_pos v)).mpr hav_lt) hM_ge_v
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt_one
  have hset_eq : {α : ℝ | 0 ≤ α ∧ α • P ⊆ H'} = Set.Icc (0 : ℝ) M⁻¹ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_congr_right_iff]
    intro hα_nn
    constructor
    · intro hsub
      have hp₀_in : α • p₀ ∈ H' := hsub (Set.smul_mem_smul_set hp₀P)
      rw [hmem_H', map_smul, smul_eq_mul] at hp₀_in
      have hdiv : α ≤ 1 / M := (le_div_iff₀ hM_pos).mpr hp₀_in
      rwa [one_div] at hdiv
    · intro hα_le _ ⟨p, hpP, hpeq⟩
      rw [← hpeq, hmem_H', map_smul, smul_eq_mul]
      have hψp_le : ψ p ≤ M := hp₀_max hpP
      calc
        α * ψ p ≤ α * M := mul_le_mul_of_nonneg_left hψp_le hα_nn
        _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_right hα_le hM_pos.le
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  have hh_eq : G.halfspaceScaleH L a = M⁻¹ := by
    rw [halfspaceScaleH_def, hset_eq, csSup_Icc (inv_nonneg.mpr hM_pos.le)]
  refine ⟨hh_eq ▸ inv_pos.mpr hM_pos, ?_, ?_⟩
  · rw [hh_eq]
    exact inv_le_of_inv_le₀ (ha_pos v) hM_ge_v
  · rw [hh_eq]
    intro _ ⟨p, hpP, hpeq⟩
    rw [← hpeq, hmem_H', map_smul, smul_eq_mul]
    calc
      M⁻¹ * ψ p ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hp₀_max hpP) (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'

/-- Positivity `0 < h^F_{\Delta, v}` (`bound_v12.tex` line 1162). -/
theorem halfspaceScaleH_pos (hG : G.IsStronglyConnected) [Nonempty V]
    {σ Δ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {v : Δ.extremePoints ℝ}
    {F : Set (LatticeReal L)} {a : Δ.extremePoints ℝ → ℝ} (ha : G.SatisfiesCondA L v F a) :
    0 < G.halfspaceScaleH L a := by
  obtain ⟨ha_ioc, ha_ioo, _⟩ := (G.satisfiesCondA_def L v F a).mp ha
  exact (G.halfspaceScaleH_spec L hG hσ hΔsub hΔ v (fun v' ↦ (ha_ioc v').1) ha_ioo.2).1

/-- Upper bound `h^F_{\Delta, v} ≤ a^F_{\Delta, v}(v)` (`bound_v12.tex` line 1162). -/
theorem halfspaceScaleH_le_a_self (hG : G.IsStronglyConnected) [Nonempty V]
    {σ Δ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {v : Δ.extremePoints ℝ}
    {F : Set (LatticeReal L)} {a : Δ.extremePoints ℝ → ℝ} (ha : G.SatisfiesCondA L v F a) :
    G.halfspaceScaleH L a ≤ a v := by
  obtain ⟨ha_ioc, ha_ioo, _⟩ := (G.satisfiesCondA_def L v F a).mp ha
  exact (G.halfspaceScaleH_spec L hG hσ hΔsub hΔ v (fun v' ↦ (ha_ioc v').1) ha_ioo.2).2.1

/-- Strict upper bound `h^F_{\Delta, v} < 1` (`bound_v12.tex` line 1162). -/
theorem halfspaceScaleH_lt_one (hG : G.IsStronglyConnected) [Nonempty V]
    {σ Δ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {v : Δ.extremePoints ℝ}
    {F : Set (LatticeReal L)} {a : Δ.extremePoints ℝ → ℝ} (ha : G.SatisfiesCondA L v F a) :
    G.halfspaceScaleH L a < 1 := by
  obtain ⟨_, ha_ioo, _⟩ := (G.satisfiesCondA_def L v F a).mp ha
  exact lt_of_le_of_lt (G.halfspaceScaleH_le_a_self L hG hσ hΔsub hΔ ha) ha_ioo.2

/-- Supremum attainment `h^F_{\Delta, v} • P_\Gamma ⊆ H({a(v') v' | v' ∈ V(Δ)})`
(`bound_v12.tex` equation `(H)`, line 1158). -/
theorem halfspaceScaleH_smul_growthPolytope_subset (hG : G.IsStronglyConnected) [Nonempty V]
    {σ Δ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {v : Δ.extremePoints ℝ}
    {F : Set (LatticeReal L)} {a : Δ.extremePoints ℝ → ℝ} (ha : G.SatisfiesCondA L v F a) :
    G.halfspaceScaleH L a • G.growthPolytope L ⊆
      basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1) := by
  obtain ⟨ha_ioc, ha_ioo, _⟩ := (G.satisfiesCondA_def L v F a).mp ha
  exact (G.halfspaceScaleH_spec L hG hσ hΔsub hΔ v (fun v' ↦ (ha_ioc v').1) ha_ioo.2).2.2

namespace StratifiedInvariants

variable {G L} {Φ : V → LatticeReal L} {x₀ : V} (inv : G.StratifiedInvariants L Φ x₀)

theorem hVal_pos (hG : G.IsStronglyConnected) [Nonempty V]
    (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    0 < inv.hVal σ hσ hΔ v F := by
  rw [inv.hVal_def]
  have hT := (inv.rational_tri σ hσ).isPolytopeTriangulation
  exact G.halfspaceScaleH_pos L hG hσ (hT.subset hΔ) (hT.isAffineSimplexOfDim hΔ)
    (inv.condA σ hσ Δ hΔ v F hF)

theorem hVal_le_aVal (hG : G.IsStronglyConnected) [Nonempty V]
    (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    inv.hVal σ hσ hΔ v F ≤ inv.aVal σ hσ Δ hΔ v F v := by
  rw [inv.hVal_def]
  have hT := (inv.rational_tri σ hσ).isPolytopeTriangulation
  exact G.halfspaceScaleH_le_a_self L hG hσ (hT.subset hΔ) (hT.isAffineSimplexOfDim hΔ)
    (inv.condA σ hσ Δ hΔ v F hF)

theorem hVal_lt_one (hG : G.IsStronglyConnected) [Nonempty V]
    (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    inv.hVal σ hσ hΔ v F < 1 := by
  rw [inv.hVal_def]
  have hT := (inv.rational_tri σ hσ).isPolytopeTriangulation
  exact G.halfspaceScaleH_lt_one L hG hσ (hT.subset hΔ) (hT.isAffineSimplexOfDim hΔ)
    (inv.condA σ hσ Δ hΔ v F hF)

theorem hVal_smul_growthPolytope_subset (hG : G.IsStronglyConnected) [Nonempty V]
    (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    inv.hVal σ hσ hΔ v F • G.growthPolytope L ⊆
      basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ inv.aVal σ hσ Δ hΔ v F v' • v'.1) := by
  rw [inv.hVal_def]
  have hT := (inv.rational_tri σ hσ).isPolytopeTriangulation
  exact G.halfspaceScaleH_smul_growthPolytope_subset L hG hσ (hT.subset hΔ)
    (hT.isAffineSimplexOfDim hΔ) (inv.condA σ hσ Δ hΔ v F hF)

end StratifiedInvariants

end HalfspaceScaleHBounds

/-! ### 3. Lemma 4.7 (`\label{lem:sep}`): Separating Closed Half-Space in `affineSpan ℝ σ` -/

section SeparatingSubspaceHalfspace

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

private lemma simplexCoord_pos_of_mem_intrinsicInterior [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ Δ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {x : LatticeReal L}
    (hx : x ∈ intrinsicInterior ℝ Δ) (v' : Δ.extremePoints ℝ) :
    0 < simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
      (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v' x := by
  classical
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ.extremePoints_finite.fintype
  let e := moduleTopologyEquivEuclidean (LatticeReal L)
  let p : Δ.extremePoints ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ (LatticeReal L))) :=
    fun u ↦ e u.1
  have hp_aff : AffineIndependent ℝ p := by
    change AffineIndependent ℝ (e.toLinearEquiv ∘ ((↑) : Δ.extremePoints ℝ → LatticeReal L))
    intro s w hw hsum i hi
    rw [s.weightedVSub_eq_linear_combination hw] at hsum
    have hlin :
        e.toLinearEquiv (s.weightedVSub ((↑) : Δ.extremePoints ℝ → LatticeReal L) w) = 0 := by
      rw [s.weightedVSub_eq_linear_combination hw, map_sum]
      simpa [map_smul] using hsum
    exact hΔ.affineIndependent_extremePoints s w hw
      (e.toLinearEquiv.injective (hlin.trans (map_zero _).symm)) i hi
  have hΔ_e_simp : IsAffineSimplexOfDim (affineDim σ) ((e : _ → _) '' Δ) :=
    hΔ.image_linearEquiv e.toLinearEquiv
  have hrange_p : convexHull ℝ (Set.range p) = (e : _ → _) '' Δ := by
    rw [hΔ_e_simp.eq_convexHull_extremePoints]
    congr 1
    rw [← continuousLinearEquiv_image_extremePoints e Δ]
    ext y
    simp [p]
  have hex_int : e x ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range p)) := by
    rw [hrange_p]
    change e x ∈ intrinsicInterior ℝ ((e.toContinuousAffineEquiv : _ → _) '' Δ)
    rw [e.toContinuousAffineEquiv.intrinsicInterior_image Δ]
    exact ⟨x, hx, rfl⟩
  obtain ⟨w, hw_pos, hw_sum, hcomb⟩ := hp_aff.mem_intrinsicInterior_convexHull_iff.mp hex_int
  have haff_L :
      Finset.univ.affineCombination ℝ ((↑) : Δ.extremePoints ℝ → LatticeReal L) w = x := by
    apply e.injective
    have hmap := Finset.map_affineCombination Finset.univ
      ((↑) : Δ.extremePoints ℝ → LatticeReal L) w hw_sum e.toAffineMap
    change e (Finset.univ.affineCombination ℝ ((↑) : Δ.extremePoints ℝ → LatticeReal L) w) =
      Finset.univ.affineCombination ℝ p w at hmap
    exact hmap.trans hcomb
  have hsum_L : ∑ u : Δ.extremePoints ℝ, w u • u.1 = x := by
    have h0 : Finset.univ.affineCombination ℝ ((↑) : Δ.extremePoints ℝ → LatticeReal L) w =
        ∑ u : Δ.extremePoints ℝ, w u • u.1 := by
      rw [Finset.affineCombination_apply, Finset.weightedVSubOfPoint_apply]
      simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum,
        one_smul, vadd_eq_add, sub_add_cancel]
    exact h0.symm.trans haff_L
  rw [← eq_simplexCoord_of_sum_smul_eq (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
    (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ hsum_L v']
  exact hw_pos v'

private lemma mem_convexHull_range_iff_exists_weights {E' ι : Type*} [AddCommGroup E'] [Module ℝ E']
    [Fintype ι] (f : ι → E') {y : E'} :
    y ∈ convexHull ℝ (Set.range f) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • f i = y := by
  classical
  constructor
  · intro hy
    let S : Set E' := {z | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • f i = z}
    have hsub : Set.range f ⊆ S := by
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, fun i ↦ ?_, by simp, by simp⟩
      by_cases hij : i = j <;> simp [hij]
    have hconv : Convex ℝ S := by
      rintro _ ⟨w₁, hw₁_nn, hw₁_sum, rfl⟩ _ ⟨w₂, hw₂_nn, hw₂_sum, rfl⟩ a b ha hb hab
      refine ⟨fun i ↦ a * w₁ i + b * w₂ i, fun i ↦ add_nonneg (mul_nonneg ha (hw₁_nn i))
        (mul_nonneg hb (hw₂_nn i)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one]
        exact hab
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact convexHull_min hsub hconv hy
  · rintro ⟨w, hw_nn, hw_sum, rfl⟩
    exact (convex_convexHull ℝ (Set.range f)).sum_mem (fun i _ ↦ hw_nn i) hw_sum
      fun i _ ↦ subset_convexHull ℝ (Set.range f) ⟨i, rfl⟩

private lemma exists_strictPos_combo_zero_of_mem_intrinsicInterior {E' ι : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [Fintype ι] [Nonempty ι] (f : ι → E')
    (h0 : (0 : E') ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range f))) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i = 1 ∧ ∑ i, c i • f i = 0 := by
  classical
  let Q := convexHull ℝ (Set.range f)
  have hex_ray : ∀ i : ι, ∃ ε : ℝ, 0 < ε ∧ (-ε) • f i ∈ Q := by
    intro i
    have hdir : -f i ∈ (affineSpan ℝ Q).direction := by
      rw [direction_affineSpan]
      simpa using vsub_mem_vectorSpan ℝ (intrinsicInterior_subset h0)
        (subset_convexHull ℝ (Set.range f) ⟨i, rfl⟩)
    obtain ⟨ε, hε_mem, hε_pos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h0 hdir).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨ε, mem_Ioi.mp hε_pos, ?_⟩
    simpa [smul_neg, neg_smul] using hε_mem
  choose ε_i hε_pos hε_mem using hex_ray
  let ε₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty ε_i
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hε_pos i
  have hε₀_mem : ∀ i : ι, (-ε₀) • f i ∈ Q := by
    intro i
    have hle : ε₀ ≤ ε_i i := Finset.inf'_le _ (Finset.mem_univ i)
    have hratio : ε₀ / ε_i i ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hε₀_pos.le (hε_pos i).le, (div_le_one (hε_pos i)).mpr hle⟩
    have hconv := (convex_convexHull ℝ (Set.range f)) (hε_mem i) (intrinsicInterior_subset h0)
      hratio.1 (sub_nonneg.mpr hratio.2) (add_sub_cancel _ _)
    simpa [smul_smul, div_mul_cancel₀ _ (hε_pos i).ne'] using hconv
  choose w hw_nn hw_sum hw_comb using fun i : ι ↦
    (mem_convexHull_range_iff_exists_weights f).mp (hε₀_mem i)
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let D : ℝ := N * (1 + ε₀)
  have hD_pos : 0 < D := mul_pos hN_pos (by linarith)
  refine ⟨fun j ↦ (ε₀ + ∑ i : ι, w i j) / D, fun j ↦ ?_, ?_, ?_⟩
  · exact div_pos (add_pos_of_pos_of_nonneg hε₀_pos (Finset.sum_nonneg fun i _ ↦ hw_nn i j)) hD_pos
  · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.sum_comm]
    simp only [hw_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp only [D, N]
    rw [div_eq_one_iff_eq hD_pos.ne']
    ring
  · simp_rw [div_eq_inv_mul, mul_smul, add_smul, Finset.sum_smul]
    rw [← Finset.smul_sum, Finset.sum_add_distrib]
    conv_lhs =>
      arg 2
      arg 2
      rw [Finset.sum_comm]
    simp_rw [hw_comb, ← Finset.smul_sum]
    have hzero : ε₀ • ∑ j : ι, f j + (-ε₀) • ∑ j : ι, f j = 0 := by
      rw [neg_smul, add_neg_cancel]
    rw [hzero, smul_zero]

private lemma disjoint_intrinsicInterior_convexHull_of_adapted [Module.Free ℤ L] [Module.Finite ℤ L]
    {σ Δ F' : Set (LatticeReal L)} {T : Set (Set (LatticeReal L))}
    (hT_adapt : G.IsCycleAdaptedTriangulation L σ T)
    (hΔ : Δ ∈ T) (v : Δ.extremePoints ℝ) (hF'_sub : F' ⊆ Set.range (G.cycleNormMap L) ∩ σ)
    (hv_not : v.1 ∉ convexHull ℝ F') :
    Disjoint (intrinsicInterior ℝ Δ) (convexHull ℝ F') := by
  rw [Set.disjoint_left]
  intro x hx_int hx_conv
  let e := moduleTopologyEquivEuclidean (LatticeReal L)
  have hface : IsFace Δ (Δ ∩ convexHull ℝ F') :=
    (G.isCycleAdaptedTriangulation_def L σ T).mp hT_adapt Δ hΔ F' hF'_sub
  have hface_e : IsFace ((e : _ → _) '' Δ) ((e : _ → _) '' (Δ ∩ convexHull ℝ F')) :=
    (isFace_image_continuousLinearEquiv e Δ _).mpr hface
  have hex_int_e : e x ∈ intrinsicInterior ℝ ((e : _ → _) '' Δ) := by
    change e x ∈ intrinsicInterior ℝ ((e.toContinuousAffineEquiv : _ → _) '' Δ)
    rw [e.toContinuousAffineEquiv.intrinsicInterior_image Δ]
    exact ⟨x, hx_int, rfl⟩
  have heq_e : (e : _ → _) '' (Δ ∩ convexHull ℝ F') = (e : _ → _) '' Δ :=
    hface_e.eq_of_mem_intrinsicInterior ⟨x, ⟨intrinsicInterior_subset hx_int, hx_conv⟩, rfl⟩
      hex_int_e
  have heq : Δ ∩ convexHull ℝ F' = Δ := Set.image_injective.mpr e.injective heq_e
  have hv_in : v.1 ∈ Δ ∩ convexHull ℝ F' := heq.symm ▸ extremePoints_subset v.2
  exact hv_not hv_in.2

private lemma separating_subspaceHalfspace_case_empty [Module.Free ℤ L] [Module.Finite ℤ L]
    (hn : 2 ≤ n) (hG : G.IsStronglyConnected) [Nonempty V] {σ Δ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (v : Δ.extremePoints ℝ) :
    ∃ H' : Set (LatticeReal L),
      IsClosedSubspaceHalfspace (affineSpan ℝ σ) H' ∧
      v.1 ∉ H' ∧
      Disjoint (intrinsicInterior ℝ Δ) H' ∧
      (∅ : Set (LatticeReal L)) ⊆ H' := by
  let P := G.growthPolytope L
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let φ : LatticeReal L →ₗ[ℝ] ℝ := -simplexCoord P hP h0 hσ hΔsub hΔ v
  have hcard : (Δ.extremePoints ℝ).ncard = n := by
    rw [ncard_extremePoints_of_facet_simplex h0 hσ hΔ, G.finrank_latticeReal (L := L)]
  have _ : Finite (Δ.extremePoints ℝ) := hΔ.extremePoints_finite.to_subtype
  obtain ⟨v', hv'_ne⟩ : ∃ v' : Δ.extremePoints ℝ, v' ≠ v := by
    obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ :=
      (Set.one_lt_ncard_iff_nontrivial (s := Δ.extremePoints ℝ)).mp (by omega)
    by_cases hvw : v.1 = w₁
    · exact ⟨⟨w₂, hw₂⟩, fun h ↦ hw₁₂ (hvw.symm.trans (congrArg Subtype.val h).symm)⟩
    · exact ⟨⟨w₁, hw₁⟩, fun h ↦ hvw (congrArg Subtype.val h).symm⟩
  refine ⟨{z ∈ (affineSpan ℝ σ : Set (LatticeReal L)) | 0 ≤ φ z},
    (isClosedSubspaceHalfspace_def _ _).mpr ⟨φ, 0, ⟨v'.1 - v.1, AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ σ (hΔsub (extremePoints_subset v'.2)))
      (subset_affineSpan ℝ σ (hΔsub (extremePoints_subset v.2))), ?_⟩, rfl⟩, ?_, ?_,
    Set.empty_subset _⟩
  · change -(simplexCoord P hP h0 hσ hΔsub hΔ v (v'.1 - v.1)) ≠ 0
    rw [map_sub, simplexCoord_eq_zero_of_ne P hP h0 hσ hΔsub hΔ hv'_ne.symm, simplexCoord_self]
    norm_num
  · intro hv_mem
    have hle : 0 ≤ φ v.1 := (Set.mem_ofPred_eq.mp hv_mem).2
    change 0 ≤ -(simplexCoord P hP h0 hσ hΔsub hΔ v v.1) at hle
    rw [simplexCoord_self] at hle
    linarith
  · rw [Set.disjoint_left]
    intro x hx_int hx_H
    have hpos := G.simplexCoord_pos_of_mem_intrinsicInterior L hG hσ hΔsub hΔ hx_int v
    have hle : 0 ≤ φ x := (Set.mem_ofPred_eq.mp hx_H).2
    change 0 ≤ -(simplexCoord P hP h0 hσ hΔsub hΔ v x) at hle
    linarith

private lemma separating_subspaceHalfspace_case_disjoint [Module.Free ℤ L] [Module.Finite ℤ L]
    {σ Δ F' : Set (LatticeReal L)}
    (hΔsub : Δ ⊆ σ) (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (v : Δ.extremePoints ℝ)
    (hF'_sub : F' ⊆ Set.range (G.cycleNormMap L) ∩ σ) (hF'_ne : F'.Nonempty)
    (hdisj : Disjoint Δ (convexHull ℝ F')) :
    ∃ H' : Set (LatticeReal L),
      IsClosedSubspaceHalfspace (affineSpan ℝ σ) H' ∧
      v.1 ∉ H' ∧
      Disjoint (intrinsicInterior ℝ Δ) H' ∧
      F' ⊆ H' := by
  let e := moduleTopologyEquivEuclidean (LatticeReal L)
  let E_e := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LatticeReal L)))
  let Δ_e : Set E_e := (e : _ → _) '' Δ
  let K_e : Set E_e := (e : _ → _) '' convexHull ℝ F'
  have hΔ_e_poly : IsPolytope Δ_e := hΔ.isPolytope.image_linearMap e.toLinearMap
  have hF'_fin : F'.Finite :=
    ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).subset hF'_sub
  have hK_e_eq : K_e = convexHull ℝ ((e : _ → _) '' F') := e.toLinearMap.image_convexHull F'
  have hK_e_closed : IsClosed K_e := by
    rw [hK_e_eq]
    exact ((hF'_fin.image e).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hdisj_e : Disjoint Δ_e K_e := Set.disjoint_image_of_injective e.injective hdisj
  obtain ⟨f, u₁, u₂, hf_Δ, hu₁₂, hf_K⟩ := geometric_hahn_banach_compact_closed
    hΔ_e_poly.convex hΔ_e_poly.isCompact (convex_convexHull ℝ _) (hK_e_eq ▸ hK_e_closed)
    (hK_e_eq ▸ hdisj_e)
  let φ : LatticeReal L →ₗ[ℝ] ℝ := f.toLinearMap.comp e.toLinearMap
  obtain ⟨x₀, hx₀F'⟩ := hF'_ne
  refine ⟨{z ∈ (affineSpan ℝ σ : Set (LatticeReal L)) | u₂ ≤ φ z},
    (isClosedSubspaceHalfspace_def _ _).mpr ⟨φ, u₂, ⟨x₀ - v.1, AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ σ (hF'_sub hx₀F').2)
      (subset_affineSpan ℝ σ (hΔsub (extremePoints_subset v.2))), ?_⟩, rfl⟩, ?_, ?_, ?_⟩
  · change f (e (x₀ - v.1)) ≠ 0
    rw [map_sub]
    have h1 := hf_Δ (e v.1) ⟨v.1, extremePoints_subset v.2, rfl⟩
    have h2 := hf_K (e x₀) (subset_convexHull ℝ _ ⟨x₀, hx₀F', rfl⟩)
    intro h0
    rw [map_sub] at h0
    have heq : f (e x₀) = f (e v.1) := sub_eq_zero.mp h0
    linarith
  · intro hv_mem
    have h1 := hf_Δ (e v.1) ⟨v.1, extremePoints_subset v.2, rfl⟩
    have h2 : u₂ ≤ f (e v.1) := (Set.mem_ofPred_eq.mp hv_mem).2
    linarith
  · rw [Set.disjoint_left]
    intro x hx_int hx_H
    have h1 := hf_Δ (e x) ⟨x, intrinsicInterior_subset hx_int, rfl⟩
    have h2 : u₂ ≤ f (e x) := (Set.mem_ofPred_eq.mp hx_H).2
    linarith
  · intro x hxF'
    refine ⟨subset_affineSpan ℝ σ (hF'_sub hxF').2, ?_⟩
    exact (hf_K (e x) (subset_convexHull ℝ _ ⟨x, hxF', rfl⟩)).le

private lemma affineIndependent_subtype_of_subset {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {s t : Finset E'} (ht : AffineIndependent ℝ ((↑) : t → E')) (hst : s ⊆ t) :
    AffineIndependent ℝ ((↑) : s → E') := by
  let emb : s ↪ t := ⟨fun w ↦ ⟨w.1, hst w.2⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : t → E') h)⟩
  exact ht.comp_embedding emb

private lemma zero_notMem_intrinsicInterior_vsub_hull {d : ℕ}
    (V_Δ F'_fin : Finset (EuclideanSpace ℝ (Fin d)))
    (hV_Δ_ne : V_Δ.Nonempty) (hF'_fin_ne : F'_fin.Nonempty)
    (hp_aff : AffineIndependent ℝ ((↑) : V_Δ → EuclideanSpace ℝ (Fin d)))
    (hdisj : Disjoint (intrinsicInterior ℝ (convexHull ℝ (V_Δ : Set (EuclideanSpace ℝ (Fin d)))))
      (convexHull ℝ (F'_fin : Set (EuclideanSpace ℝ (Fin d))))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉
      intrinsicInterior ℝ
        (convexHull ℝ (Set.range fun p : V_Δ ×ˢ F'_fin ↦ p.1.2 - p.1.1)) := by
  classical
  have _ : Nonempty (V_Δ ×ˢ F'_fin) := (hV_Δ_ne.product hF'_fin_ne).to_subtype
  have _ : Nonempty F'_fin := hF'_fin_ne.to_subtype
  intro h0_int
  obtain ⟨c, hc_pos, hc_sum, hc_comb⟩ :=
    exists_strictPos_combo_zero_of_mem_intrinsicInterior
      (fun p : V_Δ ×ˢ F'_fin ↦ p.1.2 - p.1.1) h0_int
  have hsub_eq : ∑ p : V_Δ ×ˢ F'_fin, c p • p.1.2 = ∑ p : V_Δ ×ˢ F'_fin, c p • p.1.1 := by
    have h0 : ∑ p : V_Δ ×ˢ F'_fin, c p • (p.1.2 - p.1.1) = 0 := hc_comb
    simp_rw [smul_sub, Finset.sum_sub_distrib] at h0
    exact sub_eq_zero.mp h0
  let z_e : EuclideanSpace ℝ (Fin d) := ∑ p : V_Δ ×ˢ F'_fin, c p • p.1.1
  have hz_in_F' : z_e ∈ convexHull ℝ (F'_fin : Set (EuclideanSpace ℝ (Fin d))) := by
    dsimp only [z_e]
    rw [← hsub_eq]
    exact (convex_convexHull ℝ (F'_fin : Set (EuclideanSpace ℝ (Fin d)))).sum_mem
      (fun p _ ↦ (hc_pos p).le) hc_sum
      fun p _ ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_product.mp p.2).2)
  let prodEquiv : V_Δ × F'_fin ≃ ↥(V_Δ ×ˢ F'_fin) :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2.1), Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩⟩
      invFun := fun q ↦
        (⟨q.1.1, (Finset.mem_product.mp q.2).1⟩, ⟨q.1.2, (Finset.mem_product.mp q.2).2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let cw : V_Δ → ℝ := fun a ↦ ∑ b : F'_fin, c (prodEquiv (a, b))
  have hcw_pos : ∀ a : V_Δ, 0 < cw a := fun a ↦
    Finset.sum_pos (fun b _ ↦ hc_pos _) Finset.univ_nonempty
  have hcw_sum : ∑ a : V_Δ, cw a = 1 := by
    dsimp only [cw]
    rw [← Fintype.sum_prod_type (f := fun p : V_Δ × F'_fin ↦ c (prodEquiv p)),
      Equiv.sum_comp prodEquiv]
    exact hc_sum
  have hcw_comb : ∑ a : V_Δ, cw a • a.1 = z_e := by
    dsimp only [cw, z_e]
    simp_rw [Finset.sum_smul]
    exact (Fintype.sum_prod_type
      (f := fun p : V_Δ × F'_fin ↦ c (prodEquiv p) • p.1.1)).symm.trans
      (Equiv.sum_comp prodEquiv (fun q : ↥(V_Δ ×ˢ F'_fin) ↦ c q • q.1.1))
  have hrange_V : convexHull ℝ (Set.range ((↑) : V_Δ → EuclideanSpace ℝ (Fin d))) =
      convexHull ℝ (V_Δ : Set (EuclideanSpace ℝ (Fin d))) := by
    congr 1; ext y; simp
  have hz_in_int : z_e ∈ intrinsicInterior ℝ
      (convexHull ℝ (V_Δ : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [← hrange_V, hp_aff.mem_intrinsicInterior_convexHull_iff]
    refine ⟨cw, hcw_pos, hcw_sum, ?_⟩
    rw [Finset.affineCombination_apply, Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcw_sum,
      one_smul, vadd_eq_add, sub_add_cancel]
    exact hcw_comb
  exact Set.disjoint_left.mp hdisj hz_in_int hz_in_F'

private lemma separating_linear_of_minimalFace_vsub {d : ℕ}
    (V_Δ F'_fin : Finset (EuclideanSpace ℝ (Fin d)))
    (hV_Δ_ne : V_Δ.Nonempty) (hF'_fin_ne : F'_fin.Nonempty)
    (hp_aff : AffineIndependent ℝ ((↑) : V_Δ → EuclideanSpace ℝ (Fin d)))
    (hface_F' : IsFace (convexHull ℝ (V_Δ : Set (EuclideanSpace ℝ (Fin d))))
      (convexHull ℝ (V_Δ : Set (EuclideanSpace ℝ (Fin d))) ∩
        convexHull ℝ (F'_fin : Set (EuclideanSpace ℝ (Fin d)))))
    {v_e : EuclideanSpace ℝ (Fin d)} (hv_in_V : v_e ∈ V_Δ)
    (hv_not_F' : v_e ∉ convexHull ℝ (F'_fin : Set (EuclideanSpace ℝ (Fin d))))
    (h0Q : (0 : EuclideanSpace ℝ (Fin d)) ∈
      convexHull ℝ (Set.range fun p : V_Δ ×ˢ F'_fin ↦ p.1.2 - p.1.1))
    (h0_not_int : (0 : EuclideanSpace ℝ (Fin d)) ∉
      intrinsicInterior ℝ
        (convexHull ℝ (Set.range fun p : V_Δ ×ˢ F'_fin ↦ p.1.2 - p.1.1))) :
    ∃ (u : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (α : ℝ),
      (∀ x ∈ F'_fin, α ≤ u x) ∧ (∀ w ∈ V_Δ, u w ≤ α) ∧ u v_e < α := by
  classical
  have : IsModuleTopology ℝ (EuclideanSpace ℝ (Fin d)) := isModuleTopologyOfFiniteDimensional
  let E_e := EuclideanSpace ℝ (Fin d)
  let Δ_e : Set E_e := convexHull ℝ (V_Δ : Set E_e)
  have hΔ_e_poly : IsPolytope Δ_e := ⟨V_Δ, rfl⟩
  let G_gen : Finset E_e := (V_Δ ×ˢ F'_fin).image fun p ↦ p.2 - p.1
  let Q : Set E_e := convexHull ℝ (G_gen : Set E_e)
  have hQ_poly : IsPolytope Q := ⟨G_gen, rfl⟩
  have hQ_range : Q = convexHull ℝ (Set.range fun p : V_Δ ×ˢ F'_fin ↦ p.1.2 - p.1.1) := by
    dsimp only [Q, G_gen]; congr 1; ext y; simp
  rw [← hQ_range] at h0Q h0_not_int
  let M : Set E_e := minimalFace Q 0
  have hM_face : IsFace Q M := isFace_minimalFace hQ_poly h0Q
  have h0M : (0 : E_e) ∈ M := mem_minimalFace Q 0
  have hQ_face : IsFace Q Q := fun _ ↦ ⟨0, by ext x; simp⟩
  have hM_ne_Q : M ≠ Q := fun hMQ ↦
    h0_not_int ((eq_minimalFace_iff_mem_intrinsicInterior hQ_poly hQ_face h0Q).mp hMQ.symm)
  obtain ⟨l, hlM⟩ := hM_face ⟨0, h0M⟩
  have hl0 : l 0 = 0 := map_zero l
  have hl_le0 : ∀ y ∈ Q, l y ≤ 0 := fun y hyQ ↦ by
    have h0_spec : (0 : E_e) ∈ {y ∈ Q | ∀ z ∈ Q, l z ≤ l y} := hlM ▸ h0M
    simpa [hl0] using h0_spec.2 y hyQ
  let u : E_e →ₗ[ℝ] ℝ := -l.toLinearMap
  have hu_ge0 : ∀ y ∈ Q, 0 ≤ u y := fun y hyQ ↦ by
    change 0 ≤ -(l y); linarith [hl_le0 y hyQ]
  have hM_eq : M = {y ∈ Q | u y = 0} := by
    rw [hlM]; ext y; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hyQ
    refine ⟨fun hmax ↦ ?_, fun huy z hzQ ↦ ?_⟩
    · have h1 : l 0 ≤ l y := hmax 0 h0Q
      have h2 := hl_le0 y hyQ
      change -(l y) = 0; linarith [hl0]
    · change -(l y) = 0 at huy; linarith [hl_le0 z hzQ]
  let α : ℝ := (F'_fin.image u).min' (hF'_fin_ne.image u)
  have hα_le : ∀ x ∈ F'_fin, α ≤ u x := fun x hx ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem u hx)
  obtain ⟨x_min, hx_min_mem, hx_min_eq⟩ : ∃ x ∈ F'_fin, u x = α :=
    Finset.mem_image.mp (Finset.min'_mem _ (hF'_fin_ne.image u))
  have h_le_α : ∀ w ∈ V_Δ, u w ≤ α := by
    intro w hw
    have hmemQ : x_min - w ∈ Q := subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(w, x_min), Finset.mem_product.mpr ⟨hw, hx_min_mem⟩, rfl⟩))
    have hge := hu_ge0 (x_min - w) hmemQ
    rw [map_sub, hx_min_eq] at hge; linarith
  refine ⟨u, α, hα_le, h_le_α, lt_of_le_of_ne (h_le_α v_e hv_in_V) fun huv_eq ↦ ?_⟩
  let I : Finset (E_e × E_e) := (V_Δ ×ˢ F'_fin).filter fun p ↦ p.2 - p.1 ∈ M
  have hM_poly : IsPolytope M := hQ_poly.of_isFace hM_face
  have hI_ne : I.Nonempty := by
    have hM_ext_ne : (M.extremePoints ℝ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hMeq := hM_poly.convexHull_extremePoints
      rw [hemp, convexHull_empty] at hMeq
      rw [hMeq] at h0M
      exact Set.notMem_empty _ h0M
    obtain ⟨g₀, hg₀M⟩ := hM_ext_ne
    rw [hM_face.extremePoints_eq] at hg₀M
    have hg₀_gen : g₀ ∈ (G_gen : Set E_e) := extremePoints_convexHull_subset hg₀M.1
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₀_gen)
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hg₀M.2⟩⟩
  have _ : Nonempty I := hI_ne.to_subtype
  have h0_int_M : (0 : E_e) ∈ intrinsicInterior ℝ M := mem_intrinsicInterior_minimalFace hQ_poly h0Q
  have hM_range : M = convexHull ℝ (Set.range fun p : I ↦ p.1.2 - p.1.1) := by
    refine Set.Subset.antisymm ?_
      (convexHull_min (fun _ ⟨p, hp_eq⟩ ↦ hp_eq ▸ (Finset.mem_filter.mp p.2).2)
        (hM_face.convex hQ_poly.convex))
    rw [hM_poly.convexHull_extremePoints, hM_face.extremePoints_eq]
    refine convexHull_mono ?_
    rintro g ⟨hgQ, hgM⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp
      (Finset.mem_coe.mp (extremePoints_convexHull_subset hgQ))
    exact ⟨⟨p, Finset.mem_filter.mpr ⟨hp, hgM⟩⟩, rfl⟩
  obtain ⟨c, hc_pos, hc_sum, hc_comb⟩ :=
    exists_strictPos_combo_zero_of_mem_intrinsicInterior (fun p : I ↦ p.1.2 - p.1.1)
      (hM_range ▸ h0_int_M)
  have hsub_I : ∑ p : I, c p • p.1.2 = ∑ p : I, c p • p.1.1 := by
    have h0 : ∑ p : I, c p • (p.1.2 - p.1.1) = 0 := hc_comb
    simp_rw [smul_sub, Finset.sum_sub_distrib] at h0; exact sub_eq_zero.mp h0
  let z_I : E_e := ∑ p : I, c p • p.1.1
  have hzI_F' : z_I ∈ convexHull ℝ (F'_fin : Set E_e) := by
    dsimp only [z_I]; rw [← hsub_I]
    exact (convex_convexHull ℝ (F'_fin : Set E_e)).sum_mem (fun p _ ↦ (hc_pos p).le) hc_sum
      fun p _ ↦ subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).2)
  let V_I : Finset E_e := I.image Prod.fst
  have hV_I_sub : V_I ⊆ V_Δ := Finset.image_subset_iff.mpr fun p hp ↦
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  let Δ'' : Set E_e := convexHull ℝ (V_I : Set E_e)
  have hΔ''_face : IsFace Δ_e Δ'' := by
    let k := V_Δ.card - 1
    have hk : k + 1 = V_Δ.card := Nat.sub_add_cancel hV_Δ_ne.card_pos
    let embFin : Fin (k + 1) ↪ V_Δ :=
      ((Fin.castOrderIso hk).toEquiv.trans
        (Fintype.equivFinOfCardEq (Fintype.card_coe V_Δ)).symm).toEmbedding
    let s : Affine.Simplex ℝ E_e k :=
      ⟨fun i ↦ (embFin i).1, hp_aff.comp_embedding embFin⟩
    have hs_range : Set.range s.points = (V_Δ : Set E_e) := by
      ext y
      simp only [Set.mem_range, Finset.mem_coe, s, embFin, Equiv.coe_toEmbedding, Equiv.trans_apply,
        RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (embFin i).2, fun hy ↦ ?_⟩
      let idx := Fintype.equivFinOfCardEq (Fintype.card_coe V_Δ) ⟨y, hy⟩
      refine ⟨Fin.cast hk.symm idx, ?_⟩
      simp [idx]
    have hs_closed : s.closedSimplex = Δ_e := by
      rw [Affine.Simplex.closedSimplex_def, hs_range]
    rw [← hs_closed]
    have hVI_img : s.points '' {i : Fin (k + 1) | s.points i ∈ V_I} = (V_I : Set E_e) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
      refine ⟨fun ⟨i, hi, hy⟩ ↦ hy ▸ hi, fun hy ↦ ?_⟩
      obtain ⟨i, rfl⟩ : y ∈ Set.range s.points := hs_range ▸ Finset.mem_coe.mpr (hV_I_sub hy)
      exact ⟨i, hy, rfl⟩
    dsimp only [Δ'']
    rw [← hVI_img]
    exact (isFace_closedSimplex_iff s).mpr ⟨{i : Fin (k + 1) | s.points i ∈ V_I}, rfl⟩
  let filterAt (w : V_I) : Finset I := I.attach.filter fun p : I ↦ p.1.1 = w.1
  let cw : V_I → ℝ := fun w ↦ ∑ p ∈ filterAt w, c p
  have hcw_pos : ∀ w : V_I, 0 < cw w := by
    intro w
    obtain ⟨p₀, hp₀I, hp₀w⟩ := Finset.mem_image.mp w.2
    exact Finset.sum_pos (fun p _ ↦ hc_pos p)
      ⟨⟨p₀, hp₀I⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp₀w⟩⟩
  have hunion : Finset.univ.biUnion filterAt = I.attach := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, filterAt, Finset.mem_filter,
      Finset.mem_attach, Subtype.exists, V_I, Finset.mem_image]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨p.1.1, ⟨p.1, p.2, rfl⟩, rfl⟩⟩
  have hdisj_at : ((Finset.univ : Finset V_I) : Set V_I).PairwiseDisjoint filterAt := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne (Subtype.ext ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2))
  have hcw_sum : ∑ w : V_I, cw w = 1 := by
    dsimp only [cw]
    rw [← Finset.sum_biUnion hdisj_at, hunion]
    exact hc_sum
  have hcw_comb : ∑ w : V_I, cw w • w.1 = z_I := by
    dsimp only [cw, z_I]
    simp_rw [Finset.sum_smul]
    have hcongr : ∀ w ∈ (Finset.univ : Finset V_I),
        ∑ p ∈ filterAt w, c p • w.1 = ∑ p ∈ filterAt w, c p • p.1.1 :=
      fun w _ ↦ Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_biUnion hdisj_at, hunion]
    simp only [Finset.univ_eq_attach]
  have hp_aff_I : AffineIndependent ℝ ((↑) : V_I → E_e) :=
    affineIndependent_subtype_of_subset hp_aff hV_I_sub
  have hrange_I : convexHull ℝ (Set.range ((↑) : V_I → E_e)) = Δ'' := by
    dsimp only [Δ'']; congr 1; ext y; simp
  have hzI_int : z_I ∈ intrinsicInterior ℝ Δ'' := by
    rw [← hrange_I, hp_aff_I.mem_intrinsicInterior_convexHull_iff]
    refine ⟨cw, hcw_pos, hcw_sum, ?_⟩
    rw [Finset.affineCombination_apply, Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcw_sum,
      one_smul, vadd_eq_add, sub_add_cancel]
    exact hcw_comb
  have hface_Δ'' : IsFace Δ'' (Δ'' ∩ convexHull ℝ (F'_fin : Set E_e)) := by
    have heq_set : (Δ_e ∩ convexHull ℝ (F'_fin : Set E_e)) ∩ Δ'' =
        Δ'' ∩ convexHull ℝ (F'_fin : Set E_e) := by
      ext y; simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h3, h2⟩ ↦ ⟨⟨hΔ''_face.subset h3, h2⟩, h3⟩⟩
    rw [← heq_set]
    exact hface_F'.inter_of_subset hΔ''_face.subset
  have hΔ''_sub_F' : Δ'' ⊆ convexHull ℝ (F'_fin : Set E_e) := by
    have heq := hface_Δ''.eq_of_mem_intrinsicInterior
      ⟨intrinsicInterior_subset hzI_int, hzI_F'⟩ hzI_int
    intro y hy; exact (heq ▸ hy).2
  have hv_not_VI : v_e ∉ V_I := fun hvVI ↦
    hv_not_F' (hΔ''_sub_F' (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvVI)))
  have hnot_M : x_min - v_e ∉ M := fun hmemM ↦ by
    have hp_I : (v_e, x_min) ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv_in_V, hx_min_mem⟩, hmemM⟩
    exact hv_not_VI (Finset.mem_image.mpr ⟨(v_e, x_min), hp_I, rfl⟩)
  have hmemQ_vx : x_min - v_e ∈ Q := subset_convexHull ℝ _
    (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(v_e, x_min), Finset.mem_product.mpr ⟨hv_in_V, hx_min_mem⟩, rfl⟩))
  have hu_pos_vx : 0 < u (x_min - v_e) := by
    refine lt_of_le_of_ne (hu_ge0 _ hmemQ_vx) fun h0 ↦ hnot_M ?_
    rw [hM_eq]; exact ⟨hmemQ_vx, h0.symm⟩
  rw [map_sub, hx_min_eq] at hu_pos_vx
  linarith

private lemma separating_subspaceHalfspace_case_inter [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ Δ F' : Set (LatticeReal L)}
    {T : Set (Set (LatticeReal L))} (hσ : IsFacet (G.growthPolytope L) σ)
    (hT_poly : IsPolytopeTriangulation σ T) (hT_adapt : G.IsCycleAdaptedTriangulation L σ T)
    (hΔ : Δ ∈ T) (v : Δ.extremePoints ℝ) (hF'_sub : F' ⊆ Set.range (G.cycleNormMap L) ∩ σ)
    (hF'_ne : F'.Nonempty) (hv_not : v.1 ∉ convexHull ℝ F')
    (hinter_ne : (Δ ∩ convexHull ℝ F').Nonempty) :
    ∃ H' : Set (LatticeReal L),
      IsClosedSubspaceHalfspace (affineSpan ℝ σ) H' ∧
      v.1 ∉ H' ∧
      Disjoint (intrinsicInterior ℝ Δ) H' ∧
      F' ⊆ H' := by
  classical
  let _ : Fintype (Δ.extremePoints ℝ) :=
    (hT_poly.isAffineSimplexOfDim hΔ).extremePoints_finite.fintype
  have hΔsub : Δ ⊆ σ := hT_poly.subset hΔ
  have hΔ_simp := hT_poly.isAffineSimplexOfDim hΔ
  let e := moduleTopologyEquivEuclidean (LatticeReal L)
  let E_e := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LatticeReal L)))
  let Δ_e : Set E_e := (e : _ → _) '' Δ
  let F'_e : Set E_e := (e : _ → _) '' F'
  let v_e : E_e := e v.1
  have hΔ_e_simp : IsAffineSimplexOfDim (affineDim σ) Δ_e :=
    hΔ_simp.image_linearEquiv e.toLinearEquiv
  have hF'_fin : F'.Finite :=
    ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).subset hF'_sub
  let V_Δ : Finset E_e := hΔ_simp.extremePoints_finite.toFinset.image e
  let F'_fin : Finset E_e := hF'_fin.toFinset.image e
  have hV_Δ_coe : (V_Δ : Set E_e) = Δ_e.extremePoints ℝ := by
    rw [← continuousLinearEquiv_image_extremePoints e Δ]
    ext y; simp [V_Δ]
  have hF'_fin_coe : (F'_fin : Set E_e) = F'_e := by
    ext y; simp [F'_fin, F'_e]
  have hΔ_e_hull : convexHull ℝ (V_Δ : Set E_e) = Δ_e := by
    rw [hV_Δ_coe, ← hΔ_e_simp.eq_convexHull_extremePoints]
  have hV_Δ_ne : V_Δ.Nonempty := by
    rw [← Finset.coe_nonempty, hV_Δ_coe, ← continuousLinearEquiv_image_extremePoints e Δ]
    exact ⟨v_e, ⟨v.1, v.2, rfl⟩⟩
  have hF'_fin_ne : F'_fin.Nonempty := (hF'_fin.toFinset_nonempty.mpr hF'_ne).image e
  have hv_in_V : v_e ∈ V_Δ := by
    rw [← Finset.mem_coe, hV_Δ_coe, ← continuousLinearEquiv_image_extremePoints e Δ]
    exact ⟨v.1, v.2, rfl⟩
  have hp_aff : AffineIndependent ℝ ((↑) : V_Δ → E_e) := by
    have h := hΔ_e_simp.affineIndependent_extremePoints
    rw [← hV_Δ_coe] at h
    exact h
  have hdisj_int := G.disjoint_intrinsicInterior_convexHull_of_adapted L hT_adapt hΔ v
    hF'_sub hv_not
  have hdisj_e : Disjoint (intrinsicInterior ℝ (convexHull ℝ (V_Δ : Set E_e)))
      (convexHull ℝ (F'_fin : Set E_e)) := by
    rw [hΔ_e_hull, hF'_fin_coe]
    have himg : (e : _ → _) '' convexHull ℝ F' = convexHull ℝ ((e : _ → _) '' F') :=
      e.toLinearMap.image_convexHull F'
    dsimp only [Δ_e, F'_e]
    rw [← himg]
    change Disjoint (intrinsicInterior ℝ ((e.toContinuousAffineEquiv : _ → _) '' Δ))
      ((e : _ → _) '' convexHull ℝ F')
    rw [e.toContinuousAffineEquiv.intrinsicInterior_image Δ]
    exact Set.disjoint_image_of_injective e.injective hdisj_int
  have h0Q : (0 : E_e) ∈ convexHull ℝ (Set.range fun p : V_Δ ×ˢ F'_fin ↦ p.1.2 - p.1.1) := by
    obtain ⟨z, hzΔ, hzF'⟩ := hinter_ne
    have hzΔ_e : e z ∈ convexHull ℝ (V_Δ : Set E_e) := hΔ_e_hull.symm ▸ ⟨z, hzΔ, rfl⟩
    have hzF'_e : e z ∈ convexHull ℝ (F'_fin : Set E_e) := by
      have himg : (e : _ → _) '' convexHull ℝ F' = convexHull ℝ ((e : _ → _) '' F') :=
        e.toLinearMap.image_convexHull F'
      rw [hF'_fin_coe]
      exact himg ▸ ⟨z, hzF', rfl⟩
    obtain ⟨w₁, hw₁_nn, hw₁_sum, hw₁_comb⟩ := Finset.mem_convexHull'.mp hzΔ_e
    obtain ⟨w₂, hw₂_nn, hw₂_sum, hw₂_comb⟩ := Finset.mem_convexHull'.mp hzF'_e
    have hsum0 : ∑ p ∈ V_Δ ×ˢ F'_fin, (w₁ p.1 * w₂ p.2) • (p.2 - p.1) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_product]
      have hL : ∑ a ∈ V_Δ, ∑ b ∈ F'_fin, (w₁ a * w₂ b) • b = e z := by
        have hinner : ∀ a ∈ V_Δ, ∑ b ∈ F'_fin, (w₁ a * w₂ b) • b = w₁ a • e z := fun a _ ↦ by
          simp_rw [mul_smul]
          rw [← Finset.smul_sum, hw₂_comb]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_smul, hw₁_sum, one_smul]
      have hR : ∑ a ∈ V_Δ, ∑ b ∈ F'_fin, (w₁ a * w₂ b) • a = e z := by
        rw [Finset.sum_comm]
        have hinner : ∀ b ∈ F'_fin, ∑ a ∈ V_Δ, (w₁ a * w₂ b) • a = w₂ b • e z := fun b _ ↦ by
          have hmul_c : ∀ a : E_e, (w₁ a * w₂ b) • a = w₂ b • (w₁ a • a) :=
            fun a ↦ by rw [mul_comm, mul_smul]
          simp_rw [hmul_c]
          rw [← Finset.smul_sum, hw₁_comb]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_smul, hw₂_sum, one_smul]
      rw [hL, hR, sub_self]
    rw [← hsum0]
    refine (convex_convexHull ℝ _).sum_mem
      (fun p hp ↦ mul_nonneg (hw₁_nn p.1 (Finset.mem_product.mp hp).1)
        (hw₂_nn p.2 (Finset.mem_product.mp hp).2)) ?_
      (fun p hp ↦ subset_convexHull ℝ _ ⟨⟨p, hp⟩, rfl⟩)
    rw [Finset.sum_product]
    have hsum2 : ∀ a ∈ V_Δ, ∑ b ∈ F'_fin, w₁ a * w₂ b = w₁ a :=
      fun a _ ↦ by rw [← Finset.mul_sum, hw₂_sum, mul_one]
    rw [Finset.sum_congr rfl hsum2]
    exact hw₁_sum
  have hface_F' : IsFace (convexHull ℝ (V_Δ : Set E_e))
      (convexHull ℝ (V_Δ : Set E_e) ∩ convexHull ℝ (F'_fin : Set E_e)) := by
    rw [hΔ_e_hull, hF'_fin_coe]
    have h1 := (isFace_image_continuousLinearEquiv e Δ (Δ ∩ convexHull ℝ F')).mpr
      ((G.isCycleAdaptedTriangulation_def L σ T).mp hT_adapt Δ hΔ F' hF'_sub)
    have himg : (e : _ → _) '' convexHull ℝ F' = convexHull ℝ ((e : _ → _) '' F') :=
      e.toLinearMap.image_convexHull F'
    rw [Set.image_inter e.injective, himg] at h1
    exact h1
  have hv_not_F' : v_e ∉ convexHull ℝ (F'_fin : Set E_e) := by
    rw [hF'_fin_coe]
    have himg : (e : _ → _) '' convexHull ℝ F' = convexHull ℝ ((e : _ → _) '' F') :=
      e.toLinearMap.image_convexHull F'
    rw [← himg]
    rintro ⟨z, hzF', hzv⟩
    exact hv_not (e.injective hzv ▸ hzF')
  obtain ⟨u, α, hα_le, h_le_α, huv_lt_α⟩ := separating_linear_of_minimalFace_vsub
    V_Δ F'_fin hV_Δ_ne hF'_fin_ne hp_aff hface_F' hv_in_V hv_not_F' h0Q
    (zero_notMem_intrinsicInterior_vsub_hull V_Δ F'_fin hV_Δ_ne hF'_fin_ne hp_aff hdisj_e)
  let φ : LatticeReal L →ₗ[ℝ] ℝ := u.comp e.toLinearMap
  obtain ⟨x_min_e, hx_min_mem, hx_min_eq⟩ :
      ∃ x ∈ F'_fin, u x = (F'_fin.image u).min' (hF'_fin_ne.image u) :=
    Finset.mem_image.mp (Finset.min'_mem _ (hF'_fin_ne.image u))
  obtain ⟨x_min_L', hx_min_F'', hx_min_e'⟩ : ∃ x ∈ F', e x = x_min_e := by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hx_min_mem
    exact ⟨x, hF'_fin.mem_toFinset.mp hx, hxe⟩
  refine ⟨{z ∈ (affineSpan ℝ σ : Set (LatticeReal L)) | α ≤ φ z},
    (isClosedSubspaceHalfspace_def _ _).mpr ⟨φ, α,
      ⟨x_min_L' - v.1, AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ σ (hF'_sub hx_min_F'').2)
        (subset_affineSpan ℝ σ (hΔsub (extremePoints_subset v.2))), ?_⟩, rfl⟩, ?_, ?_, ?_⟩
  · change u (e (x_min_L' - v.1)) ≠ 0
    rw [map_sub e, hx_min_e', map_sub u, hx_min_eq, ← hx_min_eq]
    exact ne_of_gt (sub_pos.mpr (lt_of_lt_of_le huv_lt_α (hα_le x_min_e hx_min_mem)))
  · intro hv_mem
    have hle : α ≤ φ v.1 := (Set.mem_ofPred_eq.mp hv_mem).2
    change α ≤ u v_e at hle
    linarith
  · rw [Set.disjoint_left]
    intro x hx_int hx_H
    have hx_sum : ∑ w : Δ.extremePoints ℝ,
        simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
          (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ_simp w x • w.1 = x :=
      sum_simplexCoord_smul _ _ _ _ _ _ x
    have hcoord_sum : ∑ w : Δ.extremePoints ℝ,
        simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
          (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ_simp w x = 1 := by
      have hφσ := congrArg (facetFunctional (G.growthPolytope L)
        (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG) σ hσ) hx_sum
      rw [map_sum, facetFunctional_apply_of_mem _ _ _ (hΔsub (intrinsicInterior_subset hx_int))]
        at hφσ
      simpa [map_smul, smul_eq_mul, facetFunctional_apply_of_mem _ _ _
        (hΔsub (extremePoints_subset (Subtype.property _)))] using hφσ
    have hφx : φ x = ∑ w : Δ.extremePoints ℝ,
        simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
          (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ_simp w x * φ w.1 := by
      conv_lhs => rw [← hx_sum]
      rw [map_sum]
      simp [map_smul, smul_eq_mul]
    have hlt_α : φ x < α := by
      rw [hφx, ← mul_one α, ← hcoord_sum, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
      · have hpos := G.simplexCoord_pos_of_mem_intrinsicInterior L hG hσ hΔsub hΔ_simp hx_int w
        have hwV : e w.1 ∈ V_Δ := by
          rw [← Finset.mem_coe, hV_Δ_coe, ← continuousLinearEquiv_image_extremePoints e Δ]
          exact ⟨w.1, w.2, rfl⟩
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (h_le_α (e w.1) hwV) hpos.le
      · have hpos := G.simplexCoord_pos_of_mem_intrinsicInterior L hG hσ hΔsub hΔ_simp hx_int v
        rw [mul_comm]
        exact mul_lt_mul_of_pos_right huv_lt_α hpos
    have hle : α ≤ φ x := (Set.mem_ofPred_eq.mp hx_H).2
    linarith
  · intro x hxF'
    refine ⟨subset_affineSpan ℝ σ (hF'_sub hxF').2, ?_⟩
    exact hα_le (e x) (Finset.mem_image_of_mem e (hF'_fin.mem_toFinset.mpr hxF'))

/-- **Lemma 4.7 (`\label{lem:sep}`, `bound_v12.tex` lines 1168–1244)** — For $n \ge 2$,
$\sigma \in \mathrm{Facet}(P_\Gamma)$, $\Delta \in T_\sigma$, $v \in V(\Delta)$, and
$F' \subseteq \mathrm{Im}(\nu) \cap \sigma$ with $v \notin \mathrm{conv}(F')$, there exists a closed
half-space $H'$ of $\overline{\sigma}$ such that $v \notin H'$,
$\mathrm{relint}(\Delta) \cap H' = \emptyset$, and $F' \subseteq H'$. -/
theorem exists_separating_subspaceHalfspace_of_two_le (hn : 2 ≤ n)
    (hG : G.IsStronglyConnected) [Nonempty V] {σ Δ F' : Set (LatticeReal L)}
    {T : Set (Set (LatticeReal L))} (hσ : IsFacet (G.growthPolytope L) σ)
    (hT_poly : IsPolytopeTriangulation σ T) (hT_adapt : G.IsCycleAdaptedTriangulation L σ T)
    (hΔ : Δ ∈ T) (v : Δ.extremePoints ℝ) (hF'_sub : F' ⊆ Set.range (G.cycleNormMap L) ∩ σ)
    (hv_not : v.1 ∉ convexHull ℝ F') :
    ∃ H' : Set (LatticeReal L),
      IsClosedSubspaceHalfspace (affineSpan ℝ σ) H' ∧
      v.1 ∉ H' ∧
      Disjoint (intrinsicInterior ℝ Δ) H' ∧
      F' ⊆ H' := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  rcases F'.eq_empty_or_nonempty with rfl | hF'_ne
  · exact G.separating_subspaceHalfspace_case_empty L hn hG hσ (hT_poly.subset hΔ)
      (hT_poly.isAffineSimplexOfDim hΔ) v
  · rcases (Δ ∩ convexHull ℝ F').eq_empty_or_nonempty with hemp | hinter_ne
    · exact G.separating_subspaceHalfspace_case_disjoint L (hT_poly.subset hΔ)
        (hT_poly.isAffineSimplexOfDim hΔ) v hF'_sub hF'_ne
        (Set.disjoint_iff_inter_eq_empty.mpr hemp)
    · exact G.separating_subspaceHalfspace_case_inter L hG hσ hT_poly hT_adapt hΔ v hF'_sub
        hF'_ne hv_not hinter_ne

end SeparatingSubspaceHalfspace

/-! ### 4. Lemma 4.8 (`\label{lem:a}`): Existence of Condition `(A)` Weights for All `n ≥ 1` -/

section ExistenceCondA

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

private lemma exists_satisfiesCondA_of_one [Module.Free ℤ L] [Module.Finite ℤ L]
    (hn : n = 1) (hG : G.IsStronglyConnected) [Nonempty V]
    {σ Δ : Set (LatticeReal L)} {T : Set (Set (LatticeReal L))}
    (hσ : IsFacet (G.growthPolytope L) σ) (hT_poly : IsPolytopeTriangulation σ T)
    (hΔ : Δ ∈ T) (v : Δ.extremePoints ℝ) {F : Set (LatticeReal L)}
    (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    ∃ a : Δ.extremePoints ℝ → ℝ, G.SatisfiesCondA L v F a := by
  classical
  let _ : Fintype (Δ.extremePoints ℝ) :=
    (hT_poly.isAffineSimplexOfDim hΔ).extremePoints_finite.fintype
  have hΔsub : Δ ⊆ σ := hT_poly.subset hΔ
  have hΔ_simp := hT_poly.isAffineSimplexOfDim hΔ
  let P := G.growthPolytope L
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let φ_σ := facetFunctional P hP h0 σ hσ
  have hdim_σ : affineDim σ = 0 := by
    have h1 := hσ.2.2.2
    rw [affineDim_eq_finrank_of_zero_mem_interior h0, G.finrank_latticeReal (L := L)] at h1
    omega
  have hsub_σ : σ.Subsingleton := affineDim_eq_zero_iff_subsingleton.mp hdim_σ
  have hF_sub_σ : F ⊆ Set.range (G.cycleNormMap L) ∩ σ :=
    G.facetHalfspaceCuts_subset_powerset (G.minFacetHalfspaceCuts_subset σ v.1 hF)
  obtain ⟨u₀, hu₀F⟩ := G.nonempty_of_mem_minFacetHalfspaceCuts hG hσ
    (hΔsub (extremePoints_subset v.2)) hF
  have hu₀_eq_v : u₀ = v.1 := hsub_σ (hF_sub_σ hu₀F).2 (hΔsub (extremePoints_subset v.2))
  have hv_mem_F : v.1 ∈ F := hu₀_eq_v ▸ hu₀F
  let R_off : Finset (LatticeReal L) :=
    (G.finite_range_cycleNormMap (L := L)).toFinset.filter fun z ↦ z ∉ F
  let S_vals : Finset ℝ := insert 0 (R_off.image φ_σ)
  let M_off : ℝ := S_vals.max' (Finset.insert_nonempty _ _)
  have hM_nonneg : 0 ≤ M_off := Finset.le_max' S_vals 0 (Finset.mem_insert_self _ _)
  have hM_lt_one : M_off < 1 := by
    rw [Finset.max'_lt_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp hr_img
      obtain ⟨hz_rng, hz_notF⟩ := Finset.mem_filter.mp hzR
      obtain ⟨q, rfl⟩ := (G.finite_range_cycleNormMap (L := L)).mem_toFinset.mp hz_rng
      have hle1 : φ_σ (G.cycleNormMap L q) ≤ 1 :=
        subset_le_one_of_facetFunctional hP h0 hσ (G.cycleNormMap_mem_growthPolytope (L := L) q)
      refine lt_of_le_of_ne hle1 fun heq1 ↦ hz_notF ?_
      have hmem_σ : G.cycleNormMap L q ∈ σ := by
        rw [eq_inter_eq_one_of_facetFunctional hP h0 hσ]
        exact ⟨G.cycleNormMap_mem_growthPolytope (L := L) q, heq1⟩
      have hqv : G.cycleNormMap L q = v.1 :=
        hsub_σ hmem_σ (hΔsub (extremePoints_subset v.2))
      exact hqv ▸ hv_mem_F
  let c_v : ℝ := (M_off + 1) / 2
  have hc_pos : 0 < c_v := by dsimp only [c_v]; linarith
  have hc_lt_one : c_v < 1 := by dsimp only [c_v]; linarith
  let a : Δ.extremePoints ℝ → ℝ := fun _ ↦ c_v
  refine ⟨a, (G.satisfiesCondA_def L v F a).mpr ⟨fun _ ↦ ⟨hc_pos, hc_lt_one.le⟩,
    ⟨hc_pos, hc_lt_one⟩, fun z hz ↦ ?_⟩⟩
  rw [mem_basisHalfspace_scaled_iff P hP h0 hσ hΔsub hΔ_simp (fun _ ↦ hc_pos)]
  have hzR : z ∈ R_off := Finset.mem_filter.mpr
    ⟨(G.finite_range_cycleNormMap (L := L)).mem_toFinset.mpr hz.1, hz.2⟩
  have hφz_le : φ_σ z ≤ c_v := by
    have h1 : φ_σ z ≤ M_off :=
      Finset.le_max' S_vals (φ_σ z) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ_σ hzR))
    dsimp only [c_v]; linarith
  have hφz_sum : φ_σ z = ∑ v' : Δ.extremePoints ℝ,
      simplexCoord P hP h0 hσ hΔsub hΔ_simp v' z := by
    conv_lhs => rw [← sum_simplexCoord_smul P hP h0 hσ hΔsub hΔ_simp z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v' _ ↦ ?_
    rw [map_smul, smul_eq_mul,
      facetFunctional_apply_of_mem hP h0 hσ (hΔsub (extremePoints_subset v'.2)), mul_one]
  simp only [← Finset.sum_div, ← hφz_sum]
  exact (div_le_one hc_pos).mpr hφz_le

private lemma exists_strict_simplex_separator_of_two_le [Module.Free ℤ L] [Module.Finite ℤ L]
    (hn : 2 ≤ n) (hG : G.IsStronglyConnected) [Nonempty V]
    {σ Δ : Set (LatticeReal L)} {T : Set (Set (LatticeReal L))}
    (hσ : IsFacet (G.growthPolytope L) σ) (hT_poly : IsPolytopeTriangulation σ T)
    (hT_adapt : G.IsCycleAdaptedTriangulation L σ T) (hΔ : Δ ∈ T) (v : Δ.extremePoints ℝ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    ∃ (g : LatticeReal L →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ z ∈ (Set.range (G.cycleNormMap L) ∩ σ) \ F, g z ≤ c) ∧
      c < g v.1 ∧
      ∀ v' : Δ.extremePoints ℝ, c ≤ g v'.1 := by
  classical
  let _ : Fintype (Δ.extremePoints ℝ) :=
    (hT_poly.isAffineSimplexOfDim hΔ).extremePoints_finite.fintype
  have hΔsub : Δ ⊆ σ := hT_poly.subset hΔ
  have hΔ_simp := hT_poly.isAffineSimplexOfDim hΔ
  let F' : Set (LatticeReal L) := (Set.range (G.cycleNormMap L) ∩ σ) \ F
  have hv_not : v.1 ∉ convexHull ℝ F' := by
    obtain ⟨φ₀, _, hFeq⟩ := (G.mem_facetHalfspaceCuts_iff L).mp
      (G.minFacetHalfspaceCuts_subset σ v.1 hF)
    have hsub_lt : F' ⊆ {z : LatticeReal L | φ₀ z < φ₀ v.1} := by
      intro z hz
      change φ₀ z < φ₀ v.1
      by_contra hge
      exact hz.2 (hFeq ▸ ⟨hz.1, not_lt.mp hge⟩)
    have hconv_lt : Convex ℝ {z : LatticeReal L | φ₀ z < φ₀ v.1} := by
      intro x hx y hy a b ha hb hab
      change φ₀ (a • x + b • y) < φ₀ v.1
      have hx' : φ₀ x < φ₀ v.1 := hx
      have hy' : φ₀ y < φ₀ v.1 := hy
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simp only [zero_mul, zero_add, one_mul]; exact hy'
      · calc
          a * φ₀ x + b * φ₀ y < a * φ₀ v.1 + b * φ₀ v.1 :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' ha_pos)
              (mul_le_mul_of_nonneg_left hy'.le hb)
          _ = (a + b) * φ₀ v.1 := by ring
          _ = φ₀ v.1 := by rw [hab, one_mul]
    exact fun hv_in ↦ lt_irrefl (φ₀ v.1) (convexHull_min hsub_lt hconv_lt hv_in)
  obtain ⟨H', hH'_hs, hv_not_H', hdisj_H', hF'_H'⟩ :=
    G.exists_separating_subspaceHalfspace_of_two_le L hn hG hσ hT_poly hT_adapt hΔ v
      Set.sdiff_subset hv_not
  obtain ⟨g₀, c₀, _, hH'_eq⟩ := (isClosedSubspaceHalfspace_def _ _).mp hH'_hs
  let g : LatticeReal L →ₗ[ℝ] ℝ := -g₀
  let c : ℝ := -c₀
  have hH'_iff (z : LatticeReal L) :
      z ∈ H' ↔ z ∈ (affineSpan ℝ σ : Set (LatticeReal L)) ∧ g z ≤ c := by
    rw [hH'_eq]
    simp only [Set.mem_ofPred_eq, g, c, LinearMap.neg_apply, neg_le_neg_iff]
  refine ⟨g, c, fun z hz ↦ ((hH'_iff z).mp (hF'_H' hz)).2, ?_, fun v' ↦ ?_⟩
  · by_contra hle
    exact hv_not_H' ((hH'_iff v.1).mpr
      ⟨subset_affineSpan ℝ σ (hΔsub (extremePoints_subset v.2)), not_lt.mp hle⟩)
  · by_contra hlt
    replace hlt : g v'.1 < c := not_le.mp hlt
    let e := moduleTopologyEquivEuclidean (LatticeReal L)
    let p : Δ.extremePoints ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ (LatticeReal L))) :=
      fun u ↦ e u.1
    have hp_aff : AffineIndependent ℝ p := by
      change AffineIndependent ℝ (e.toLinearEquiv ∘ ((↑) : Δ.extremePoints ℝ → LatticeReal L))
      intro s w hw hsum i hi
      rw [s.weightedVSub_eq_linear_combination hw] at hsum
      have hlin :
          e.toLinearEquiv (s.weightedVSub ((↑) : Δ.extremePoints ℝ → LatticeReal L) w) = 0 := by
        rw [s.weightedVSub_eq_linear_combination hw, map_sum]; simpa [map_smul] using hsum
      exact hΔ_simp.affineIndependent_extremePoints s w hw
        (e.toLinearEquiv.injective (hlin.trans (map_zero _).symm)) i hi
    have _ : Nonempty (Δ.extremePoints ℝ) := ⟨v⟩
    let x₀_e := Finset.univ.centroid ℝ p
    have hx₀_e_int : x₀_e ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range p)) :=
      hp_aff.centroid_mem_intrinsicInterior_convexHull
    have hΔ_e_simp : IsAffineSimplexOfDim (affineDim σ) ((e : _ → _) '' Δ) :=
      hΔ_simp.image_linearEquiv e.toLinearEquiv
    have hrange_p : convexHull ℝ (Set.range p) = (e : _ → _) '' Δ := by
      rw [hΔ_e_simp.eq_convexHull_extremePoints]
      congr 1; rw [← continuousLinearEquiv_image_extremePoints e Δ]; ext y; simp [p]
    let x₀ : LatticeReal L := e.symm x₀_e
    have hx₀_int : x₀ ∈ intrinsicInterior ℝ Δ := by
      have h1 : x₀_e ∈ (e.toContinuousAffineEquiv : _ → _) '' intrinsicInterior ℝ Δ := by
        rw [← e.toContinuousAffineEquiv.intrinsicInterior_image Δ]
        change x₀_e ∈ intrinsicInterior ℝ ((e : _ → _) '' Δ)
        rw [← hrange_p]
        exact hx₀_e_int
      obtain ⟨z, hz, hze⟩ := h1
      simpa [x₀, ← hze] using hz
    let t : ℝ := min (1 / 2) ((c - g v'.1) / (2 * (|g x₀ - g v'.1| + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y : LatticeReal L := (1 - t) • v'.1 + t • x₀
    have hy_int : y ∈ intrinsicInterior ℝ Δ := by
      have hx₀_e : e x₀ ∈ intrinsicInterior ℝ ((e.toContinuousAffineEquiv : _ → _) '' Δ) := by
        rw [e.toContinuousAffineEquiv.intrinsicInterior_image Δ]
        exact ⟨x₀, hx₀_int, rfl⟩
      have hv'_e : e v'.1 ∈ intrinsicClosure ℝ ((e.toContinuousAffineEquiv : _ → _) '' Δ) :=
        subset_intrinsicClosure ⟨v'.1, extremePoints_subset v'.2, rfl⟩
      have hy_e : e y ∈ intrinsicInterior ℝ ((e.toContinuousAffineEquiv : _ → _) '' Δ) := by
        have hconv_e : Convex ℝ ((e : _ → _) '' Δ) := hΔ_simp.convex.linear_image e.toLinearMap
        have hseg := hconv_e.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          hx₀_e hv'_e
        refine hseg ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt1, add_sub_cancel _ _, ?_⟩
        simp only [y, map_add, map_smul]; abel
      rw [e.toContinuousAffineEquiv.intrinsicInterior_image Δ] at hy_e
      obtain ⟨z, hz, hze⟩ := hy_e
      exact e.injective hze ▸ hz
    have hy_H' : y ∈ H' := by
      rw [hH'_iff]
      refine ⟨subset_affineSpan ℝ σ (hΔsub (intrinsicInterior_subset hy_int)), ?_⟩
      have hgy : g y = g v'.1 + t * (g x₀ - g v'.1) := by
        dsimp only [y]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hbound : t * (g x₀ - g v'.1) ≤ (c - g v'.1) / 2 := by
        have ht_le : t ≤ (c - g v'.1) / (2 * (|g x₀ - g v'.1| + 1)) := min_le_right _ _
        have habs : g x₀ - g v'.1 ≤ |g x₀ - g v'.1| + 1 := (le_abs_self _).trans (by linarith)
        calc
          t * (g x₀ - g v'.1) ≤ t * (|g x₀ - g v'.1| + 1) :=
            mul_le_mul_of_nonneg_left habs ht_pos.le
          _ ≤ ((c - g v'.1) / (2 * (|g x₀ - g v'.1| + 1))) * (|g x₀ - g v'.1| + 1) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
          _ = (c - g v'.1) / 2 := by field_simp
      linarith
    exact Set.disjoint_left.mp hdisj_H' hy_int hy_H'

private lemma exists_satisfiesCondA_of_two_le [Module.Free ℤ L] [Module.Finite ℤ L]
    (hn : 2 ≤ n) (hG : G.IsStronglyConnected) [Nonempty V]
    {σ Δ : Set (LatticeReal L)} {T : Set (Set (LatticeReal L))}
    (hσ : IsFacet (G.growthPolytope L) σ) (hT_poly : IsPolytopeTriangulation σ T)
    (hT_adapt : G.IsCycleAdaptedTriangulation L σ T) (hΔ : Δ ∈ T) (v : Δ.extremePoints ℝ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    ∃ a : Δ.extremePoints ℝ → ℝ, G.SatisfiesCondA L v F a := by
  classical
  let _ : Fintype (Δ.extremePoints ℝ) :=
    (hT_poly.isAffineSimplexOfDim hΔ).extremePoints_finite.fintype
  have hΔsub : Δ ⊆ σ := hT_poly.subset hΔ
  have hΔ_simp := hT_poly.isAffineSimplexOfDim hΔ
  let P := G.growthPolytope L
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  obtain ⟨g, c, hg_F', hg_v, hg_verts⟩ :=
    G.exists_strict_simplex_separator_of_two_le L hn hG hσ hT_poly hT_adapt hΔ v hF
  let φ_σ := facetFunctional P hP h0 σ hσ
  let R_off : Finset (LatticeReal L) :=
    (G.finite_range_cycleNormMap (L := L)).toFinset.filter fun z ↦ z ∉ σ
  have hφ_off : ∀ z ∈ R_off, 0 < 1 - φ_σ z := by
    intro z hzR
    obtain ⟨hz_rng, hz_notσ⟩ := Finset.mem_filter.mp hzR
    obtain ⟨q, rfl⟩ := (G.finite_range_cycleNormMap (L := L)).mem_toFinset.mp hz_rng
    have hle1 : φ_σ (G.cycleNormMap L q) ≤ 1 :=
      subset_le_one_of_facetFunctional hP h0 hσ (G.cycleNormMap_mem_growthPolytope (L := L) q)
    have hlt1 : φ_σ (G.cycleNormMap L q) < 1 := lt_of_le_of_ne hle1 fun heq1 ↦ hz_notσ <| by
      rw [eq_inter_eq_one_of_facetFunctional hP h0 hσ]
      exact ⟨G.cycleNormMap_mem_growthPolytope (L := L) q, heq1⟩
    linarith
  let B : ℝ := 1 + ∑ z ∈ R_off, |g z - c * φ_σ z| / (1 - φ_σ z)
  have hterm_nn : ∀ z ∈ R_off, 0 ≤ |g z - c * φ_σ z| / (1 - φ_σ z) := fun z hz ↦
    div_nonneg (abs_nonneg _) (hφ_off z hz).le
  have hB_ge_one : 1 ≤ B := by
    dsimp only [B]; linarith [Finset.sum_nonneg hterm_nn]
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge_one
  let ε : ℝ := B⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hB_pos
  let ψ : LatticeReal L →ₗ[ℝ] ℝ := (1 - ε * c) • φ_σ + ε • g
  have hψ_on_σ (z : LatticeReal L) (hz : z ∈ σ) : ψ z = 1 + ε * (g z - c) := by
    have hφσ : φ_σ z = 1 := facetFunctional_apply_of_mem hP h0 hσ hz
    simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hφσ]
    ring
  have hψ_ge_one : ∀ v' : Δ.extremePoints ℝ, 1 ≤ ψ v'.1 := fun v' ↦ by
    rw [hψ_on_σ v'.1 (hΔsub (extremePoints_subset v'.2))]; nlinarith [hg_verts v']
  have hψ_gt_one : 1 < ψ v.1 := by
    rw [hψ_on_σ v.1 (hΔsub (extremePoints_subset v.2))]; nlinarith
  let a : Δ.extremePoints ℝ → ℝ := fun v' ↦ (ψ v'.1)⁻¹
  have ha_pos : ∀ v' : Δ.extremePoints ℝ, 0 < a v' := fun v' ↦
    inv_pos.mpr (zero_lt_one.trans_le (hψ_ge_one v'))
  refine ⟨a, (G.satisfiesCondA_def L v F a).mpr
    ⟨fun v' ↦ ⟨ha_pos v', inv_le_one_of_one_le₀ (hψ_ge_one v')⟩,
      ⟨ha_pos v, inv_lt_one_of_one_lt₀ hψ_gt_one⟩, fun z hz ↦ ?_⟩⟩
  rw [mem_basisHalfspace_scaled_iff P hP h0 hσ hΔsub hΔ_simp ha_pos]
  have hψ_sum : ψ z = ∑ v' : Δ.extremePoints ℝ,
      simplexCoord P hP h0 hσ hΔsub hΔ_simp v' z / a v' := by
    conv_lhs => rw [← sum_simplexCoord_smul P hP h0 hσ hΔsub hΔ_simp z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v' _ ↦ ?_
    simp [a, map_smul, smul_eq_mul, div_eq_mul_inv]
  rw [← hψ_sum]
  by_cases hzσ : z ∈ σ
  · rw [hψ_on_σ z hzσ]
    nlinarith [hg_F' z ⟨⟨hz.1, hzσ⟩, hz.2⟩]
  · have hzR : z ∈ R_off := Finset.mem_filter.mpr
      ⟨(G.finite_range_cycleNormMap (L := L)).mem_toFinset.mpr hz.1, hzσ⟩
    have hsingle : |g z - c * φ_σ z| / (1 - φ_σ z) ≤ B := by
      have := Finset.single_le_sum hterm_nn hzR
      dsimp only [B]; linarith
    have hmul : ε * |g z - c * φ_σ z| ≤ 1 - φ_σ z := by
      dsimp only [ε]
      rw [inv_mul_le_iff₀ hB_pos]
      rw [div_le_iff₀ (hφ_off z hzR)] at hsingle
      linarith
    have hval : ψ z = φ_σ z + ε * (g z - c * φ_σ z) := by
      simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [hval]
    nlinarith [le_abs_self (g z - c * φ_σ z)]

/-- **Lemma 4.8 (`\label{lem:a}`, `bound_v12.tex` lines 1246–1314)** — For every $n \ge 1$,
$\sigma \in \mathrm{Facet}(P_\Gamma)$, $\Delta \in T_\sigma$, $v \in V(\Delta)$, and
$F \in \mathcal{H}''_{\sigma, v}$, there exists $a \colon V(\Delta) \to (0, 1]$ satisfying
conditions `(A1)` and `(A2)` (`SatisfiesCondA`). -/
theorem exists_satisfiesCondA (hG : G.IsStronglyConnected) [Nonempty V]
    {σ Δ : Set (LatticeReal L)} {T : Set (Set (LatticeReal L))}
    (hσ : IsFacet (G.growthPolytope L) σ) (hT_poly : IsPolytopeTriangulation σ T)
    (hT_adapt : G.IsCycleAdaptedTriangulation L σ T) (hΔ : Δ ∈ T) (v : Δ.extremePoints ℝ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    ∃ a : Δ.extremePoints ℝ → ℝ, G.SatisfiesCondA L v F a := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hG_per.pos_dim) with hn1 | hn2
  · exact G.exists_satisfiesCondA_of_one L hn1.symm hG hσ hT_poly hΔ v hF
  · exact G.exists_satisfiesCondA_of_two_le L hn2 hG hσ hT_poly hT_adapt hΔ v hF

end ExistenceCondA

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
