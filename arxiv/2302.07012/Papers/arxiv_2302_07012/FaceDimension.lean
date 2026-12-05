/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper M Everink, Yiqiu Dong, Martin S
   Andersen, "Sparse Bayesian inference with regularized Gaussian distributions *",
   arXiv:2302.07012, https://arxiv.org/abs/2302.07012, DOI:
   https://doi.org/10.1088/1361-6420/acf9c5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2302_07012.PolyhedralPartition

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Polyhedral Cell Dimensions for Sparse and Total-Variation Regularizers

This module formalizes the intrinsic dimension formulas for polyhedral subdifferential cells from
Section 4 of Jasper M. Everink, Yiqiu Dong, and Martin S. Andersen,
*Sparse Bayesian Inference with Regularized Gaussian Distributions* (`arXiv:2302.07012v1`), under
standard Lean axioms.

Given a functional $f \colon \mathbb{R}^\iota \to \overline{\mathbb{R}}$ with polyhedral epigraph,
the hierarchical Gibbs conditional shape parameter requires the dimension
$\dim(\mathcal{F}(\mathbf{x})) = \mathrm{finrank}_{\mathbb{R}}(\mathrm{vectorSpan}_{\mathbb{R}}\,
\mathcal{F}(\mathbf{x}))$ of the subdifferential cell $\mathcal{F}(\mathbf{x})$ containing
$\mathbf{x} \in \mathrm{dom}(f)$. We establish closed-form combinatorial formulas for:
1. the nonnegative orthant indicator $\chi_{\mathbb{R}_+^n}$ and isotropic $\ell_1$ penalty
   $\gamma \|\mathbf{x}\|_1$ ($\dim(\mathcal{F}(\mathbf{x})) = \|\mathbf{x}\|_0$),
2. full-row-rank synthesis/analysis penalties $\gamma \|D\mathbf{x}\|_1$
   ($\dim(\mathcal{F}(\mathbf{x})) = \|D\mathbf{x}\|_0 + n - \mathrm{rank}(D)$),
3. anisotropic total variation $\gamma \|L\mathbf{x}\|_1$ on arbitrary finite graphs and on
   $d$-dimensional grids ($\dim(\mathcal{F}(\mathbf{x})) = N_{\mathrm{flat}}(\mathbf{x})$),
4. nonnegative anisotropic total variation $\gamma \|L\mathbf{x}\|_1 + \chi_{\mathbb{R}_+^n}$
   ($\dim(\mathcal{F}(\mathbf{x})) = N_{\mathrm{nz\text{-}flat}}(\mathbf{x})$).

## Main declarations

* `Papers.arxiv_2302_07012.polyhedralCellDim`, `Papers.arxiv_2302_07012.l0Count`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_eq_finrank_of_isOpen_inter_submodule`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_eq_finrank_direction_of_isOpen_inter`: intrinsic cell
  dimension, $\ell_0$ support cardinality, and open-slice affine/linear dimension characterizations.
* `Papers.arxiv_2302_07012.nonnegOrthantIndicator`, `Papers.arxiv_2302_07012.scaledL1Reg`,
  `Papers.arxiv_2302_07012.scaledMatrixL1Reg`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_nonnegOrthantIndicator`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_scaledL1Reg`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_scaledMatrixL1Reg`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_nonnegOrthantIndicator`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_scaledL1Reg`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_scaledMatrixL1Reg`: polyhedral epigraphs and exact
  cell
  dimensions for nonnegative orthant, $\ell_1$, and full-row-rank matrix $\ell_1$ regularizers.
* `Papers.arxiv_2302_07012.edgeAbsDiff`, `Papers.arxiv_2302_07012.anisotropicTV`,
  `Papers.arxiv_2302_07012.anisotropicTV_eq_l1_orientedIncidence`,
  `Papers.arxiv_2302_07012.flatSubgraph`,
  `Papers.arxiv_2302_07012.flatRegionCount`, `Papers.arxiv_2302_07012.nonzeroFlatRegionCount`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_anisotropicTV`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_anisotropicTV`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_nonnegAnisotropicTV`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_nonnegAnisotropicTV`: graph anisotropic total
  variation,
  incidence-matrix $\ell_1$ equivalence, flat-component counts, and cell dimension theorems.
* `Papers.arxiv_2302_07012.gridGraph`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_gridAnisotropicTV`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_gridNonnegAnisotropicTV`: $d$-dimensional finite
  lattice grid
  graph and anisotropic total-variation cell dimensions in any finite dimension.

## Source correspondence

Read against `main.tex` (`arXiv:2302.07012v1`, lines 824–855):
* `\label{prop:face_dimension}` (Case 1, line 832):
  `Papers.arxiv_2302_07012.polyhedralCellDim_nonnegOrthantIndicator`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_scaledL1Reg`.
* `\label{prop:face_dimension}` (Case 2, lines 833, 838):
  `Papers.arxiv_2302_07012.polyhedralCellDim_scaledMatrixL1Reg`.
* `\label{prop:face_dimension}` (Case 3, lines 834, 838):
  `Papers.arxiv_2302_07012.polyhedralCellDim_anisotropicTV`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_gridAnisotropicTV`.
* `\label{prop:face_dimension}` (Case 4, lines 835, 838):
  `Papers.arxiv_2302_07012.polyhedralCellDim_nonnegAnisotropicTV`,
  `Papers.arxiv_2302_07012.polyhedralCellDim_gridNonnegAnisotropicTV`.

## Formalization Notes

In `arXiv:2302.07012v1`, line 824 restricts attention to $\mathbf{x} \in \mathrm{dom}(f)$, while the
cases display of `\label{prop:face_dimension}` (lines 830–836) omits repeating $\mathbf{x} \in
\mathbb{R}_+^n$ on the two indicator branches ($\chi_{\mathbb{R}_+^n}$ and $\gamma \|L\mathbf{x}\|_1
+ \chi_{\mathbb{R}_+^n}$), where points outside $\mathbb{R}_+^n$ yield an empty cell of dimension
$0$; we include the effective-domain condition `∀ i, 0 ≤ x i` explicitly on those two branches. In
the proof prose, line 842 writes $\gamma \|\mathbf{x}\|_0$ for $\gamma \|\mathbf{x}\|_1$ and line
852 writes $D$ for $L$.
-/

@[expose] public section
noncomputable section

open Filter Module Set Topology
open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace Sym2

namespace Papers.arxiv_2302_07012

/-! ### 1. Polyhedral Cell Dimension, Open-Slice Characterization, and `ℓ₀` Support Count -/

section CellDimAndL0

/-- Intrinsic affine dimension `finrank ℝ (vectorSpan ℝ F)` of a subset
`F : Set (EuclideanSpace ℝ ι)`. -/
def polyhedralCellDim {ι : Type*} (F : Set (EuclideanSpace ℝ ι)) : ℕ :=
  finrank ℝ (vectorSpan ℝ F)

theorem polyhedralCellDim_def {ι : Type*} (F : Set (EuclideanSpace ℝ ι)) :
    polyhedralCellDim F = finrank ℝ (vectorSpan ℝ F) := rfl

@[simp, grind =] theorem polyhedralCellDim_empty {ι : Type*} :
    polyhedralCellDim (∅ : Set (EuclideanSpace ℝ ι)) = 0 := by
  rw [polyhedralCellDim_def, vectorSpan_empty, finrank_bot]

@[simp, grind =] theorem polyhedralCellDim_singleton {ι : Type*} (x : EuclideanSpace ℝ ι) :
    polyhedralCellDim ({x} : Set (EuclideanSpace ℝ ι)) = 0 := by
  rw [polyhedralCellDim_def, vectorSpan_singleton, finrank_bot]

/-- If `F` is sandwiched between an open slice `U ∩ W` around `x ∈ U ∩ W` and a linear subspace
`W : Submodule ℝ (EuclideanSpace ℝ ι)`, then `polyhedralCellDim F = finrank ℝ W`. -/
theorem polyhedralCellDim_eq_finrank_of_isOpen_inter_submodule {ι : Type*} [Finite ι]
    {F U : Set (EuclideanSpace ℝ ι)} {W : Submodule ℝ (EuclideanSpace ℝ ι)}
    {x : EuclideanSpace ℝ ι} (hU : IsOpen U) (hxU : x ∈ U) (hxW : x ∈ W)
    (hUF : U ∩ (W : Set (EuclideanSpace ℝ ι)) ⊆ F) (hFW : F ⊆ (W : Set (EuclideanSpace ℝ ι))) :
    polyhedralCellDim F = finrank ℝ W := by
  cases nonempty_fintype ι
  have hxF : x ∈ F := hUF ⟨hxU, hxW⟩
  have hvs : vectorSpan ℝ F = W := by
    refine le_antisymm ?_ fun w hw ↦ ?_
    · rw [vectorSpan_eq_span_vsub_set_right ℝ hxF, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩; exact W.sub_mem (hFW hy) hxW
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      let t : ℝ := ε / (2 * (‖w‖ + 1))
      have ht : 0 < t := by positivity
      have hnorm : ‖t • w‖ < ε := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        have hden : 0 < 2 * (‖w‖ + 1) := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg w]
      have hyF : x + t • w ∈ F := hUF ⟨hball (by simpa [dist_eq_norm] using hnorm),
        W.add_mem hxW (W.smul_mem t hw)⟩
      have htw : t • w ∈ vectorSpan ℝ F := by
        simpa only [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hyF hxF
      simpa only [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ F).smul_mem t⁻¹ htw
  rw [polyhedralCellDim_def, hvs]

/-- Affine-subspace open-slice dimension formula: if `U` is open, `x ∈ U`, `x ∈ S`, and
`U ∩ S ⊆ F ⊆ S` for `S : AffineSubspace ℝ (EuclideanSpace ℝ ι)`, then
`polyhedralCellDim F = finrank ℝ S.direction`. -/
theorem polyhedralCellDim_eq_finrank_direction_of_isOpen_inter {ι : Type*} [Finite ι]
    {F U : Set (EuclideanSpace ℝ ι)} {S : AffineSubspace ℝ (EuclideanSpace ℝ ι)}
    {x : EuclideanSpace ℝ ι} (hU : IsOpen U) (hxU : x ∈ U) (hxS : x ∈ S)
    (hUF : U ∩ (S : Set (EuclideanSpace ℝ ι)) ⊆ F) (hFS : F ⊆ (S : Set (EuclideanSpace ℝ ι))) :
    polyhedralCellDim F = finrank ℝ S.direction := by
  cases nonempty_fintype ι
  have hxF : x ∈ F := hUF ⟨hxU, hxS⟩
  have hvs : vectorSpan ℝ F = S.direction := by
    refine le_antisymm ?_ fun w hw ↦ ?_
    · rw [vectorSpan_eq_span_vsub_set_right ℝ hxF, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩; exact AffineSubspace.vsub_mem_direction (hFS hy) hxS
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      let t : ℝ := ε / (2 * (‖w‖ + 1))
      have ht : 0 < t := by positivity
      have hnorm : ‖t • w‖ < ε := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        have hden : 0 < 2 * (‖w‖ + 1) := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg w]
      have hyS : t • w + x ∈ S := by
        simpa only [vadd_eq_add] using
          AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem t hw) hxS
      have hyF : t • w + x ∈ F := hUF ⟨hball (by simpa [dist_eq_norm, add_comm] using hnorm), hyS⟩
      have htw : t • w ∈ vectorSpan ℝ F := by
        simpa only [vsub_eq_sub, add_sub_cancel_right] using vsub_mem_vectorSpan ℝ hyF hxF
      simpa only [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ F).smul_mem t⁻¹ htw
  rw [polyhedralCellDim_def, hvs]

/-- Support cardinality (`ℓ₀` count) `#{j : κ | v j ≠ 0}` of a finite real vector `v : κ → ℝ`. -/
def l0Count {κ : Type*} [Fintype κ] (v : κ → ℝ) : ℕ :=
  @Finset.card κ (@Finset.filter κ (fun j ↦ v j ≠ 0) (Classical.decPred _) Finset.univ)

theorem l0Count_def {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    l0Count v = @Finset.card κ (@Finset.filter κ (fun j ↦ v j ≠ 0)
      (Classical.decPred _) Finset.univ) := rfl

@[simp, grind =] theorem l0Count_zero {κ : Type*} [Fintype κ] : l0Count (0 : κ → ℝ) = 0 := by
  classical simp [l0Count_def]

@[simp, grind =] theorem l0Count_neg {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    l0Count (-v) = l0Count v := by classical simp [l0Count_def]

theorem l0Count_smul {κ : Type*} [Fintype κ] {c : ℝ} (hc : c ≠ 0) (v : κ → ℝ) :
    l0Count (c • v) = l0Count v := by classical simp [l0Count_def, hc]

end CellDimAndL0

/-! ### 2. Unified Subdifferential Cell Identification for Constrained Composite `ℓ₁` Penalties -/

section UnifiedConstrainedL1

private lemma subdifferential_subset_of_linear_on_open_inter {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EReal} {W : Submodule ℝ (EuclideanSpace ℝ ι)}
    {U : Set (EuclideanSpace ℝ ι)} {ℓ : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ} (hU : IsOpen U)
    (hf_lin : ∀ q ∈ U ∩ (W : Set (EuclideanSpace ℝ ι)), f q = ((ℓ q : ℝ) : EReal))
    {u v : EuclideanSpace ℝ ι} (hu : u ∈ U ∩ (W : Set (EuclideanSpace ℝ ι)))
    (hv : v ∈ U ∩ (W : Set (EuclideanSpace ℝ ι))) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f u ⊆
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f v := by
  intro w hw
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU u hu.1
  let t : ℝ := ε / (2 * (‖u - v‖ + 1))
  have ht : 0 < t := by positivity
  have hnorm : ‖t • (u - v)‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have hden : 0 < 2 * (‖u - v‖ + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg (u - v)]
  let u' : EuclideanSpace ℝ ι := u + t • (u - v)
  have hu' : u' ∈ U ∩ (W : Set (EuclideanSpace ℝ ι)) :=
    ⟨hball (by simpa [u', dist_eq_norm] using hnorm),
      W.add_mem hu.2 (W.smul_mem t (W.sub_mem hu.2 hv.2))⟩
  have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ _) hw u'
  have h2 := TauCeti.add_le_of_mem_subdifferential (innerₗ _) hw v
  rw [hf_lin u hu, hf_lin u' hu', ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply] at h1
  rw [hf_lin u hu, hf_lin v hv, ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply] at h2
  rw [show u' - u = t • (u - v) from add_sub_cancel_left u _, real_inner_smul_left,
    show ℓ u' = ℓ u + t * ℓ (u - v) by simp only [u', map_add, map_smul, smul_eq_mul]] at h1
  have hle1 : ⟪u - v, w⟫_ℝ ≤ ℓ (u - v) := le_of_mul_le_mul_left (by linarith) ht
  have hle2 : ℓ (u - v) ≤ ⟪u - v, w⟫_ℝ := by
    rw [show v - u = -(u - v) by abel, inner_neg_left] at h2
    have : ℓ v - ℓ u = -ℓ (u - v) := by rw [map_sub]; ring
    linarith
  have heq : ℓ v - ℓ u = ⟪v - u, w⟫_ℝ := by
    have hsub_ℓ : ℓ (u - v) = ℓ u - ℓ v := map_sub ℓ u v
    rw [show v - u = -(u - v) by abel, inner_neg_left]; linarith
  refine (TauCeti.mem_subdifferential_iff (innerₗ (EuclideanSpace ℝ ι))).mpr
    ⟨by rw [hf_lin v hv]; exact EReal.coe_ne_bot _,
      by rw [hf_lin v hv]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩
  have hz := TauCeti.add_le_of_mem_subdifferential (innerₗ _) hw z
  have hlhs : f v + ((innerₗ (EuclideanSpace ℝ ι) (z - v) w : ℝ) : EReal) =
      f u + ((innerₗ (EuclideanSpace ℝ ι) (z - u) w : ℝ) : EReal) := by
    rw [hf_lin v hv, hf_lin u hu, ← EReal.coe_add, ← EReal.coe_add, innerₗ_apply_apply,
      innerₗ_apply_apply]; congr 1
    have hsplit : ⟪z - v, w⟫_ℝ = ⟪z - u, w⟫_ℝ - ⟪v - u, w⟫_ℝ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  rwa [hlhs]

private lemma inner_sub_eq_zero_of_mem_polyhedralCell {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EReal} {x y v₁ v₂ : EuclideanSpace ℝ ι}
    (hy : y ∈ polyhedralCell f x)
    (hv₁ : v₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x)
    (hv₂ : v₂ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x) :
    ⟪v₁ - v₂, y - x⟫_ℝ = 0 := by
  have heq := (mem_polyhedralCell_iff.mp hy).2
  have h1 := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ _) hv₁ (heq.symm ▸ hv₂)
  have h2 := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ _) hv₂ (heq.symm ▸ hv₁)
  simp only [innerₗ_apply_apply] at h1 h2
  rw [real_inner_comm, inner_sub_right]; linarith

private def rieszVec {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) :
    EuclideanSpace ℝ ι :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm φ.toContinuousLinearMap

private lemma inner_rieszVec {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ)
    (z : EuclideanSpace ℝ ι) : ⟪z, rieszVec φ⟫_ℝ = φ z := by
  rw [real_inner_comm, rieszVec, InnerProductSpace.toDual_symm_apply,
    LinearMap.coe_toContinuousLinearMap']

private def realSgn (r : ℝ) : ℝ := if 0 < r then 1 else if r < 0 then -1 else 0

private lemma realSgn_mul_le_norm (r s : ℝ) : realSgn r * s ≤ ‖s‖ := by
  rw [Real.norm_eq_abs, realSgn]; split_ifs
  · rw [one_mul]; exact le_abs_self s
  · rw [neg_one_mul]; exact neg_le_abs s
  · rw [zero_mul]; exact abs_nonneg s

private def constrainedL1Func {ι κ : Type*} [Fintype κ] (S : Set ι) (γ : ℝ)
    (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ ι) : EReal := by
  classical exact if ∀ i ∈ S, 0 ≤ z i then ((γ * ∑ j : κ, ‖T z j‖ : ℝ) : EReal) else ⊤

private def constrainedZeroSubmodule {ι κ : Type*} (S : Set ι)
    (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {y | (∀ j : κ, T x j = 0 → T y j = 0) ∧ (∀ i ∈ S, x i = 0 → y i = 0)}
  zero_mem' := ⟨fun j _ ↦ by rw [map_zero]; rfl, fun _ _ _ ↦ rfl⟩
  add_mem' ha hb := ⟨fun j hj ↦ by rw [map_add, PiLp.add_apply, ha.1 j hj, hb.1 j hj, add_zero],
    fun i hi h0 ↦ by rw [PiLp.add_apply, ha.2 i hi h0, hb.2 i hi h0, add_zero]⟩
  smul_mem' c a ha := ⟨fun j hj ↦ by rw [map_smul, PiLp.smul_apply, ha.1 j hj, smul_zero],
    fun i hi h0 ↦ by rw [PiLp.smul_apply, ha.2 i hi h0, smul_zero]⟩

private lemma polyhedralCellDim_constrained_l1_comp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Set ι) {γ : ℝ} (hγ : 0 < γ) (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ)
    {x : EuclideanSpace ℝ ι} (hxS : ∀ i ∈ S, 0 ≤ x i) :
    polyhedralCellDim (polyhedralCell (constrainedL1Func S γ T) x) =
      finrank ℝ (constrainedZeroSubmodule S T x) := by
  classical
  let f := constrainedL1Func S γ T
  let W := constrainedZeroSubmodule S T x
  let U : Set (EuclideanSpace ℝ ι) :=
    {y | (∀ j : κ, T x j ≠ 0 → 0 < T x j * T y j) ∧ (∀ i ∈ S, x i ≠ 0 → 0 < y i)}
  have hT_cont : Continuous T := T.continuous_of_finiteDimensional
  have hU_eq : U = (⋂ j : κ, ⋂ (_ : T x j ≠ 0), {y | 0 < T x j * T y j}) ∩
      (⋂ i : ι, ⋂ (_ : i ∈ S ∧ x i ≠ 0), {y | 0 < y i}) := by
    ext y; simp only [U, mem_inter_iff, mem_iInter, mem_ofPred_eq, and_imp]
  have hU_open : IsOpen U := hU_eq ▸ IsOpen.inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt continuous_const
        (continuous_const.mul ((EuclideanSpace.proj j).continuous.comp hT_cont)))
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt continuous_const (EuclideanSpace.proj i).continuous)
  have hxU : x ∈ U := ⟨fun j hj ↦ mul_self_pos.mpr hj,
    fun i hi hne ↦ lt_of_le_of_ne (hxS i hi) hne.symm⟩
  have hxW : x ∈ W := ⟨fun _ h ↦ h, fun _ _ h ↦ h⟩
  let ℓ : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    γ • ∑ j : κ, realSgn (T x j) • ((EuclideanSpace.proj j).toLinearMap.comp T)
  have hℓ_apply (z : EuclideanSpace ℝ ι) : ℓ z = γ * ∑ j : κ, realSgn (T x j) * T z j := by
    simp only [ℓ, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul]; rfl
  have hf_lin : ∀ q ∈ U ∩ (W : Set (EuclideanSpace ℝ ι)), f q = ((ℓ q : ℝ) : EReal) := by
    rintro q ⟨hqU, hqW⟩
    have hqS : ∀ i ∈ S, 0 ≤ q i := fun i hi ↦ by
      by_cases hx0 : x i = 0
      · exact (hqW.2 i hi hx0).ge
      · exact (hqU.2 i hi hx0).le
    change constrainedL1Func S γ T q = _; unfold constrainedL1Func
    split_ifs; rw [hℓ_apply, EReal.coe_eq_coe_iff]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hxj : T x j = 0
    · simp [hxj, hqW.1 j hxj, realSgn]
    · have hprod := hqU.1 j hxj; rw [Real.norm_eq_abs, realSgn]
      split_ifs with h1 h2
      · rw [abs_of_pos (pos_of_mul_pos_right hprod h1.le), one_mul]
      · rw [abs_of_neg (neg_of_mul_pos_right hprod h2.le), neg_one_mul]
      · exact (hxj (le_antisymm (not_lt.mp h1) (not_lt.mp h2))).elim
  have hUF : U ∩ (W : Set (EuclideanSpace ℝ ι)) ⊆ polyhedralCell f x := fun y hy ↦ by
    rw [mem_polyhedralCell_iff, mem_erealDom_iff, hf_lin y hy]
    exact ⟨EReal.coe_ne_top _, Subset.antisymm
      (subdifferential_subset_of_linear_on_open_inter hU_open hf_lin hy ⟨hxU, hxW⟩)
      (subdifferential_subset_of_linear_on_open_inter hU_open hf_lin ⟨hxU, hxW⟩ hy)⟩
  let v₀ : EuclideanSpace ℝ ι := rieszVec ℓ
  have hmem_sub_of_le {v : EuclideanSpace ℝ ι}
      (hle : ∀ z : EuclideanSpace ℝ ι, (∀ i ∈ S, 0 ≤ z i) →
        ℓ x + ⟪z - x, v⟫_ℝ ≤ γ * ∑ j : κ, ‖T z j‖) :
      v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by
    refine (TauCeti.mem_subdifferential_iff (innerₗ (EuclideanSpace ℝ ι))).mpr
      ⟨by rw [hf_lin x ⟨hxU, hxW⟩]; exact EReal.coe_ne_bot _,
        by rw [hf_lin x ⟨hxU, hxW⟩]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩
    change _ ≤ constrainedL1Func S γ T z; unfold constrainedL1Func
    split_ifs with hzS
    · rw [hf_lin x ⟨hxU, hxW⟩, ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]
      exact hle z hzS
    · exact le_top
  have hv₀_sub : v₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x :=
    hmem_sub_of_le fun z _ ↦ by
      rw [inner_rieszVec, map_sub, add_sub_cancel, hℓ_apply]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ realSgn_mul_le_norm _ _) hγ.le
  have hFW : polyhedralCell f x ⊆ (W : Set (EuclideanSpace ℝ ι)) := fun y hy ↦ by
    refine ⟨fun j₀ hj₀ ↦ ?_, fun i₀ hi₀S hi₀0 ↦ ?_⟩
    · let δ := rieszVec (γ • ((EuclideanSpace.proj j₀).toLinearMap.comp T))
      have hδ (z : EuclideanSpace ℝ ι) : ⟪z, δ⟫_ℝ = γ * T z j₀ := by
        rw [inner_rieszVec]; simp only [LinearMap.smul_apply, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, smul_eq_mul]; rfl
      have hv_eps (ε : ℝ) (hε : |ε| = 1) :
          v₀ + ε • δ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x :=
        hmem_sub_of_le fun z _ ↦ by
          rw [inner_add_right, real_inner_smul_right, inner_rieszVec, hδ, map_sub, T.map_sub,
            WithLp.ofLp_sub, Pi.sub_apply, hj₀, sub_zero,
            show ℓ x + (ℓ z - ℓ x + ε * (γ * T z j₀)) = ℓ z + ε * (γ * T z j₀) by ring, hℓ_apply]
          have hrewrite : γ * ∑ j : κ, realSgn (T x j) * T z j + ε * (γ * T z j₀) =
              γ * ∑ j : κ, (if j = j₀ then ε else realSgn (T x j)) * T z j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
              ← Finset.add_sum_erase _ (fun j ↦ (if j = j₀ then ε else realSgn (T x j)) * T z j)
                (Finset.mem_univ j₀)]
            have her : ∑ j ∈ Finset.univ.erase j₀,
                (if j = j₀ then ε else realSgn (T x j)) * T z j =
                ∑ j ∈ Finset.univ.erase j₀, realSgn (T x j) * T z j :=
              Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
            rw [her, hj₀, show realSgn 0 = 0 by simp [realSgn], zero_mul, zero_add]
            simp only [↓reduceIte]; ring
          rw [hrewrite]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hγ.le
          split_ifs
          · rw [Real.norm_eq_abs]; calc
              ε * T z j ≤ |ε * T z j| := le_abs_self _
              _ = |T z j| := by rw [abs_mul, hε, one_mul]
          · exact realSgn_mul_le_norm _ _
      have horth := inner_sub_eq_zero_of_mem_polyhedralCell hy (hv_eps 1 (by norm_num))
        (hv_eps (-1) (by norm_num))
      rw [show (v₀ + (1 : ℝ) • δ) - (v₀ + (-1 : ℝ) • δ) = (2 : ℝ) • δ by module,
        real_inner_smul_left, real_inner_comm, hδ, T.map_sub, WithLp.ofLp_sub, Pi.sub_apply,
        hj₀, sub_zero] at horth
      nlinarith
    · let ei₀ := rieszVec (EuclideanSpace.proj i₀).toLinearMap
      have hei₀ (z : EuclideanSpace ℝ ι) : ⟪z, ei₀⟫_ℝ = z i₀ := inner_rieszVec _ z
      have hsub_ei₀ : v₀ - ei₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x :=
        hmem_sub_of_le fun z hzS ↦ by
          rw [inner_sub_right, inner_rieszVec, hei₀, map_sub, WithLp.ofLp_sub, Pi.sub_apply, hi₀0,
            sub_zero, hℓ_apply x, hℓ_apply z]
          have hzi₀ : 0 ≤ z i₀ := hzS i₀ hi₀S
          have hsum_le : γ * ∑ j : κ, realSgn (T x j) * T z j ≤ γ * ∑ j : κ, ‖T z j‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ realSgn_mul_le_norm _ _) hγ.le
          linarith
      have horth := inner_sub_eq_zero_of_mem_polyhedralCell hy hv₀_sub hsub_ei₀
      rw [sub_sub_cancel, real_inner_comm, hei₀, WithLp.ofLp_sub, Pi.sub_apply, hi₀0, sub_zero]
        at horth
      exact horth
  exact polyhedralCellDim_eq_finrank_of_isOpen_inter_submodule hU_open hxU hxW hUF hFW

private def coordZeroSubmodule {ι : Type*} (v : ι → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {y | ∀ i : ι, v i = 0 → y i = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by rw [PiLp.add_apply, ha i hi, hb i hi, add_zero]
  smul_mem' c _ ha i hi := by rw [PiLp.smul_apply, ha i hi, smul_zero]

private lemma finrank_coordZeroSubmodule {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    finrank ℝ (coordZeroSubmodule v) = l0Count v := by
  classical
  let A : Finset ι := Finset.univ.filter fun i ↦ v i ≠ 0
  let φ : coordZeroSubmodule v ≃ₗ[ℝ] (A → ℝ) :=
    { toFun := fun y j ↦ y.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨WithLp.toLp 2 (fun i ↦ if hi : i ∈ A then u ⟨i, hi⟩ else 0), fun i hv0 ↦ by
        have hnot : i ∉ A := fun hm ↦ (Finset.mem_filter.mp hm).2 hv0
        simp [hnot]⟩
      left_inv := fun y ↦ Subtype.ext <| by
        ext i; change (if hi : i ∈ A then y.1 i else 0) = y.1 i
        by_cases hi : i ∈ A
        · simp [hi]
        · have hv0 : v i = 0 := not_not.mp fun hne ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [hi, y.2 i hv0]
      right_inv := fun u ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  have hcard : A.card = l0Count v := by rw [l0Count_def]; congr 1; ext j; simp [A]
  rw [φ.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]

end UnifiedConstrainedL1

/-! ### 3. Proposition 4.2, Cases 1 & 2: Nonnegative Orthant, `ℓ₁`, and Matrix `ℓ₁` Penalties -/

section CasesOneAndTwo

/-- Extended-real indicator `χ_{ℝ_+^ι}` of the nonnegative orthant `{x | ∀ i, 0 ≤ x i}` on
`EuclideanSpace ℝ ι`. -/
def nonnegOrthantIndicator (ι : Type*) (x : EuclideanSpace ℝ ι) : EReal := by
  classical exact if ∀ i : ι, 0 ≤ x i then 0 else ⊤

theorem nonnegOrthantIndicator_def (ι : Type*) (x : EuclideanSpace ℝ ι) :
    nonnegOrthantIndicator ι x =
      @ite EReal (∀ i : ι, 0 ≤ x i) (Classical.propDecidable _) 0 ⊤ := rfl

@[simp] theorem nonnegOrthantIndicator_of_forall_nonneg {ι : Type*} {x : EuclideanSpace ℝ ι}
    (hx : ∀ i : ι, 0 ≤ x i) : nonnegOrthantIndicator ι x = 0 := by
  simp [nonnegOrthantIndicator_def, hx]

theorem nonnegOrthantIndicator_of_exists_neg {ι : Type*} {x : EuclideanSpace ℝ ι}
    (hx : ∃ i : ι, x i < 0) : nonnegOrthantIndicator ι x = ⊤ := by
  have hnot : ¬ ∀ i : ι, 0 ≤ x i := by push Not; exact hx
  simp [nonnegOrthantIndicator_def, hnot]

@[simp, grind =] theorem nonnegOrthantIndicator_eq_top_iff {ι : Type*}
    {x : EuclideanSpace ℝ ι} :
    nonnegOrthantIndicator ι x = ⊤ ↔ ¬ ∀ i : ι, 0 ≤ x i := by
  rw [nonnegOrthantIndicator_def]; split_ifs with h <;> simp [h]

@[grind =] theorem mem_erealDom_nonnegOrthantIndicator_iff {ι : Type*}
    {x : EuclideanSpace ℝ ι} :
    x ∈ erealDom (nonnegOrthantIndicator ι) ↔ ∀ i : ι, 0 ≤ x i := by
  simp

/-- On any finite index type `ι`, `nonnegOrthantIndicator ι` has a polyhedral epigraph. -/
theorem hasPolyhedralEpigraph_nonnegOrthantIndicator (ι : Type*) [Finite ι] :
    HasPolyhedralEpigraph (nonnegOrthantIndicator ι) := by
  cases nonempty_fintype ι; classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let C : Set (EuclideanSpace ℝ ι) := {x | ∀ i : ι, 0 ≤ x i}
  have hC_poly : TauCeti.IsConvexPolyhedron C := by
    convert TauCeti.isConvexPolyhedron_halfspaceInter
      (fun k : Fin (Fintype.card ι) ↦ -(EuclideanSpace.single (e k) (1 : ℝ))) (fun _ ↦ 0) using 1
    ext x; simp only [C, mem_ofPred_eq, inner_neg_left, EuclideanSpace.inner_single_left, one_mul,
      conj_trivial, neg_nonpos]
    exact ⟨fun h k ↦ h (e k), fun h i ↦ by simpa using h (e.symm i)⟩
  have hfn : nonnegOrthantIndicator ι =
      fun x ↦ @ite EReal (x ∈ C) (Classical.propDecidable _) 0 ⊤ := by
    ext x; rw [nonnegOrthantIndicator_def]; rfl
  rw [hfn]; exact hasPolyhedralEpigraph_indicator_polyhedron hC_poly ⟨0, fun _ ↦ le_rfl⟩

/-- **Nonnegative orthant cell dimension** (`\label{prop:face_dimension}`, Case 1a): for every
`x : EuclideanSpace ℝ ι` with `∀ i, 0 ≤ x i`, the polyhedral cell of `nonnegOrthantIndicator ι` at
`x` has dimension `l0Count x.ofLp`. -/
theorem polyhedralCellDim_nonnegOrthantIndicator {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} (hx : ∀ i : ι, 0 ≤ x i) :
    polyhedralCellDim (polyhedralCell (nonnegOrthantIndicator ι) x) = l0Count x.ofLp := by
  let T0 : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ Empty := 0
  have hmain := polyhedralCellDim_constrained_l1_comp (ι := ι) (κ := Empty) Set.univ zero_lt_one
    T0 (x := x) (fun i _ ↦ hx i)
  have hf_eq : constrainedL1Func Set.univ 1 T0 = nonnegOrthantIndicator ι := by
    ext z; rw [nonnegOrthantIndicator_def]; unfold constrainedL1Func; simp
  have hW_eq : constrainedZeroSubmodule Set.univ T0 x = coordZeroSubmodule x.ofLp := by
    ext y; change _ ↔ ∀ i : ι, x i = 0 → y i = 0; simp [constrainedZeroSubmodule]
  rw [← hf_eq, hmain, hW_eq, finrank_coordZeroSubmodule]

/-- Scaled isotropic `ℓ₁` regularizer `x ↦ (γ * ∑ i, ‖x i‖ : EReal)` on `EuclideanSpace ℝ ι`. -/
def scaledL1Reg {ι : Type*} [Fintype ι] (γ : ℝ) (x : EuclideanSpace ℝ ι) : EReal :=
  ((γ * ∑ i : ι, ‖x i‖ : ℝ) : EReal)

theorem scaledL1Reg_def {ι : Type*} [Fintype ι] (γ : ℝ) (x : EuclideanSpace ℝ ι) :
    scaledL1Reg γ x = ((γ * ∑ i : ι, ‖x i‖ : ℝ) : EReal) := rfl

/-- For `0 ≤ γ`, `scaledL1Reg γ` has a polyhedral epigraph. -/
theorem hasPolyhedralEpigraph_scaledL1Reg {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ) :
    HasPolyhedralEpigraph (scaledL1Reg (ι := ι) γ) :=
  hasPolyhedralEpigraph_l1_comp hγ LinearMap.id

/-- **Isotropic `ℓ₁` cell dimension** (`\label{prop:face_dimension}`, Case 1b): for `0 < γ` and
all `x : EuclideanSpace ℝ ι`, `polyhedralCell (scaledL1Reg γ) x` has dimension `l0Count x.ofLp`. -/
theorem polyhedralCellDim_scaledL1Reg {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ ι) :
    polyhedralCellDim (polyhedralCell (scaledL1Reg γ) x) = l0Count x.ofLp := by
  let Tid : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := LinearMap.id
  have hmain := polyhedralCellDim_constrained_l1_comp (ι := ι) (κ := ι) ∅ hγ Tid (x := x) (by simp)
  have hf_eq : constrainedL1Func ∅ γ Tid = scaledL1Reg γ := by
    ext z; rw [scaledL1Reg_def]; unfold constrainedL1Func; simp [Tid]
  have hW_eq : constrainedZeroSubmodule ∅ Tid x = coordZeroSubmodule x.ofLp := by
    ext y; change _ ↔ ∀ i : ι, x i = 0 → y i = 0; simp [constrainedZeroSubmodule, Tid]
  rw [← hf_eq, hmain, hW_eq, finrank_coordZeroSubmodule]

/-- Scaled synthesis/analysis matrix `ℓ₁` regularizer `x ↦ (γ * ∑ j, ‖(D *ᵥ x) j‖ : EReal)` for
`D : Matrix (Fin k) (Fin n) ℝ`. -/
def scaledMatrixL1Reg {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((γ * ∑ j : Fin k, ‖(D.mulVec x.ofLp) j‖ : ℝ) : EReal)

theorem scaledMatrixL1Reg_def {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledMatrixL1Reg D γ x = ((γ * ∑ j : Fin k, ‖(D.mulVec x.ofLp) j‖ : ℝ) : EReal) := rfl

/-- For any `D : Matrix (Fin k) (Fin n) ℝ` and `0 ≤ γ`, `scaledMatrixL1Reg D γ` has a polyhedral
epigraph. -/
theorem hasPolyhedralEpigraph_scaledMatrixL1Reg {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) : HasPolyhedralEpigraph (scaledMatrixL1Reg D γ) :=
  hasPolyhedralEpigraph_l1_comp hγ D.toEuclideanLin

/-- **Full-row-rank matrix `ℓ₁` cell dimension** (`\label{prop:face_dimension}`, Case 2): for
`D : Matrix (Fin k) (Fin n) ℝ` of full row rank `Matrix.rank D = k`, `0 < γ`, and every
`x : EuclideanSpace ℝ (Fin n)`, `polyhedralCell (scaledMatrixL1Reg D γ) x` has dimension
`l0Count (D.mulVec x.ofLp) + n - Matrix.rank D`. -/
theorem polyhedralCellDim_scaledMatrixL1Reg {k n : ℕ} {D : Matrix (Fin k) (Fin n) ℝ}
    (hD : Matrix.rank D = k) {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin n)) :
    polyhedralCellDim (polyhedralCell (scaledMatrixL1Reg D γ) x) =
      l0Count (D.mulVec x.ofLp) + n - Matrix.rank D := by
  let T := D.toEuclideanLin
  have hmain := polyhedralCellDim_constrained_l1_comp (ι := Fin n) (κ := Fin k) ∅ hγ T
    (x := x) (by simp)
  have hf_eq : constrainedL1Func ∅ γ T = scaledMatrixL1Reg D γ := by
    ext z; rw [scaledMatrixL1Reg_def]; unfold constrainedL1Func
    simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [← hf_eq, hmain]
  let W := constrainedZeroSubmodule ∅ T x
  let V₀ := coordZeroSubmodule (D.mulVec x.ofLp)
  have hfin_Fk : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp [finrank_euclideanSpace]
  have hfin_Fn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp [finrank_euclideanSpace]
  have hrng_top : LinearMap.range T = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hD, hfin_Fk]
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp hrng_top
  let TW : W →ₗ[ℝ] V₀ :=
    { toFun := fun y ↦ ⟨T y.1, fun j hj ↦ y.2.1 j (by simpa [T, Matrix.toEuclideanLin] using hj)⟩
      map_add' := fun a b ↦ Subtype.ext (T.map_add a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (T.map_smul c a.1) }
  have hTW_surj : Function.Surjective TW := fun u ↦ by
    obtain ⟨y, hy⟩ := hsurj u.1
    refine ⟨⟨y, fun j hj ↦ ?_, fun _ h _ ↦ h.elim⟩, Subtype.ext hy⟩
    rw [hy]; exact u.2 j (by simpa [T, Matrix.toEuclideanLin] using hj)
  have hTW_rng : finrank ℝ (LinearMap.range TW) = l0Count (D.mulVec x.ofLp) := by
    rw [LinearMap.range_eq_top.mpr hTW_surj, finrank_top, finrank_coordZeroSubmodule]
  let kerEquiv : LinearMap.ker TW ≃ₗ[ℝ] LinearMap.ker T :=
    { toFun := fun y ↦ ⟨y.1.1,
        LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp y.2))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨⟨z.1, fun j _ ↦ by rw [LinearMap.mem_ker.mp z.2]; rfl,
        fun _ h _ ↦ h.elim⟩, LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp z.2))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdim_T := LinearMap.finrank_range_add_finrank_ker T
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hfin_Fn] at hdim_T
  have hdim_TW := LinearMap.finrank_range_add_finrank_ker TW
  rw [hTW_rng, kerEquiv.finrank_eq] at hdim_TW
  change finrank ℝ W = _; omega
end CasesOneAndTwo

/-! ### 4. Proposition 4.2, Cases 3 & 4: Graph and Multi-Dimensional Grid Anisotropic TV -/

section AnisotropicTotalVariation

/-- Absolute endpoint difference `|x u - x v|` across an unordered pair `e : Sym2 V`. -/
def edgeAbsDiff {V : Type*} (e : Sym2 V) (x : V → ℝ) : ℝ :=
  Sym2.lift ⟨fun u v ↦ |x u - x v|, fun u v ↦ abs_sub_comm (x u) (x v)⟩ e

theorem edgeAbsDiff_def {V : Type*} (e : Sym2 V) (x : V → ℝ) :
    edgeAbsDiff e x = Sym2.lift ⟨fun u v ↦ |x u - x v|, fun u v ↦ abs_sub_comm (x u) (x v)⟩ e := rfl

@[simp, grind =] theorem edgeAbsDiff_mk {V : Type*} (u v : V) (x : V → ℝ) :
    edgeAbsDiff s(u, v) x = |x u - x v| := rfl

/-- Graph-structured anisotropic total variation `γ * ∑ e ∈ G.edgeSet.toFinset, |x u - x v|` on
`EuclideanSpace ℝ V`. -/
def anisotropicTV {V : Type*} [Fintype V] (G : SimpleGraph V) (γ : ℝ)
    (x : EuclideanSpace ℝ V) : EReal := by
  classical exact ((γ * ∑ e ∈ G.edgeSet.toFinset, edgeAbsDiff e x.ofLp : ℝ) : EReal)

theorem anisotropicTV_def {V : Type*} [Fintype V] (G : SimpleGraph V) (γ : ℝ)
    (x : EuclideanSpace ℝ V) :
    anisotropicTV G γ x = by
      classical exact ((γ * ∑ e ∈ G.edgeSet.toFinset, edgeAbsDiff e x.ofLp : ℝ) : EReal) := rfl

@[simp, grind =] theorem anisotropicTV_zero_right {V : Type*} [Fintype V] (G : SimpleGraph V)
    (γ : ℝ) : anisotropicTV G γ 0 = 0 := by
  classical
  rw [anisotropicTV_def]
  have h0 : ∀ e ∈ G.edgeSet.toFinset, edgeAbsDiff e (0 : EuclideanSpace ℝ V).ofLp = 0 := by
    intro e _; refine Sym2.ind (fun u v ↦ ?_) e; simp
  rw [Finset.sum_eq_zero h0, mul_zero, EReal.coe_zero]

/-- Equivalence with `γ * ∑ k, ‖(L *ᵥ x) k‖` for any oriented edge-incidence matrix `L` of `G`. -/
theorem anisotropicTV_eq_l1_orientedIncidence {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] (G : SimpleGraph V) (e : κ ≃ G.edgeSet) (orient : κ → V × V)
    (horient : ∀ k, s((orient k).1, (orient k).2) = (e k).1) (γ : ℝ) (x : EuclideanSpace ℝ V) :
    anisotropicTV G γ x =
      ((γ * ∑ k : κ, ‖((Matrix.of fun k (v : V) ↦
        (if v = (orient k).1 then (1 : ℝ) else 0) -
          (if v = (orient k).2 then 1 else 0)).mulVec x.ofLp) k‖ : ℝ) : EReal) := by
  classical
  rw [anisotropicTV_def, EReal.coe_eq_coe_iff]; congr 1
  rw [Finset.sum_subtype G.edgeSet.toFinset (fun _ ↦ Set.mem_toFinset)
    (fun s ↦ edgeAbsDiff s x.ofLp), ← e.sum_comp (fun a : G.edgeSet ↦ edgeAbsDiff a.1 x.ofLp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← horient k, edgeAbsDiff_mk, Real.norm_eq_abs]; congr 1
  simp [Matrix.mulVec, dotProduct, sub_mul]

/-- Flat-region subgraph of `G` associated with `x : V → ℝ`, retaining edges `u ~ v` along which
`x u = x v`. -/
def flatSubgraph {V : Type*} (G : SimpleGraph V) (x : V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ x u = x v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

theorem flatSubgraph_def {V : Type*} (G : SimpleGraph V) (x : V → ℝ) :
    flatSubgraph G x =
      { Adj := fun u v ↦ G.Adj u v ∧ x u = x v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩ } := rfl

@[simp, grind =] theorem flatSubgraph_adj {V : Type*} (G : SimpleGraph V) (x : V → ℝ) (u v : V) :
    (flatSubgraph G x).Adj u v ↔ G.Adj u v ∧ x u = x v := Iff.rfl

private lemma apply_eq_of_reachable {V : Type*} {H : SimpleGraph V} {y : V → ℝ}
    (hadj : ∀ u v, H.Adj u v → y u = y v) {u v : V} (hr : H.Reachable u v) : y u = y v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

/-- Every signal `x : V → ℝ` is constant across each connected component of `flatSubgraph G x`. -/
theorem apply_eq_of_mem_supp_flatSubgraph {V : Type*} {G : SimpleGraph V} {x : V → ℝ}
    {c : (flatSubgraph G x).ConnectedComponent} {u v : V} (hu : u ∈ c.supp) (hv : v ∈ c.supp) :
    x u = x v := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv
  exact apply_eq_of_reachable (H := flatSubgraph G x) (fun _ _ h ↦ h.2)
    (SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm))

/-- Number of connected flat regions `N_flat(x)` of `x : V → ℝ` on `G`. -/
def flatRegionCount {V : Type*} (G : SimpleGraph V) (x : V → ℝ) : ℕ :=
  Nat.card (flatSubgraph G x).ConnectedComponent

theorem flatRegionCount_def {V : Type*} (G : SimpleGraph V) (x : V → ℝ) :
    flatRegionCount G x = Nat.card (flatSubgraph G x).ConnectedComponent := rfl

/-- Number of nonzero connected flat regions `N_{nz-flat}(x)` of `x : V → ℝ` on `G`. -/
def nonzeroFlatRegionCount {V : Type*} (G : SimpleGraph V) (x : V → ℝ) : ℕ :=
  Nat.card {c : (flatSubgraph G x).ConnectedComponent // ∃ v ∈ c.supp, x v ≠ 0}

theorem nonzeroFlatRegionCount_def {V : Type*} (G : SimpleGraph V) (x : V → ℝ) :
    nonzeroFlatRegionCount G x =
      Nat.card {c : (flatSubgraph G x).ConnectedComponent // ∃ v ∈ c.supp, x v ≠ 0} := rfl

@[simp, grind =] theorem nonzeroFlatRegionCount_zero {V : Type*} (G : SimpleGraph V) :
    nonzeroFlatRegionCount G (0 : V → ℝ) = 0 := by
  rw [nonzeroFlatRegionCount_def]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, _, _, hv⟩ ↦ hv rfl⟩)

@[simp, grind =] theorem flatRegionCount_neg {V : Type*} (G : SimpleGraph V) (x : V → ℝ) :
    flatRegionCount G (-x) = flatRegionCount G x := by
  have hsub : flatSubgraph G (-x) = flatSubgraph G x := by ext u v; simp [neg_inj]
  rw [flatRegionCount_def, flatRegionCount_def, hsub]

@[simp, grind =] theorem nonzeroFlatRegionCount_neg {V : Type*} (G : SimpleGraph V) (x : V → ℝ) :
    nonzeroFlatRegionCount G (-x) = nonzeroFlatRegionCount G x := by
  have hsub : flatSubgraph G (-x) = flatSubgraph G x := by ext u v; simp [neg_inj]
  rw [nonzeroFlatRegionCount_def, nonzeroFlatRegionCount_def, hsub]
  simp only [Pi.neg_apply, neg_ne_zero]

private def edgeDiffLin {V : Type*} (G : SimpleGraph V) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet where
  toFun z := WithLp.toLp 2 fun e : G.edgeSet ↦ z (Quot.out e.1).1 - z (Quot.out e.1).2
  map_add' a b := by ext e; simp; ring
  map_smul' c a := by ext e; simp; ring

private lemma anisotropicTV_eq_edgeDiffLin {V : Type*} [Fintype V] (G : SimpleGraph V)
    (γ : ℝ) (z : EuclideanSpace ℝ V) :
    anisotropicTV G γ z =
      by classical exact ((γ * ∑ e : G.edgeSet, ‖edgeDiffLin G z e‖ : ℝ) : EReal) := by
  classical
  rw [anisotropicTV_def, EReal.coe_eq_coe_iff]; congr 1
  rw [Finset.sum_subtype G.edgeSet.toFinset (fun _ ↦ Set.mem_toFinset)
    (fun s ↦ edgeAbsDiff s z.ofLp)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
  simp only [edgeDiffLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Real.norm_eq_abs]
  conv_lhs => rw [← hout]
  exact edgeAbsDiff_mk _ _ _

private lemma edgeDiffLin_eq_zero_iff_flatSubgraph {V : Type*} (G : SimpleGraph V)
    (x y : EuclideanSpace ℝ V) :
    (∀ e : G.edgeSet, edgeDiffLin G x e = 0 → edgeDiffLin G y e = 0) ↔
      ∀ u v : V, (flatSubgraph G x.ofLp).Adj u v → y u = y v := by
  constructor
  · intro h u v ⟨hadj, hx_eq⟩
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
    have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = s(u, v) := Quot.out_eq e.1
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hye := h e (by simp [edgeDiffLin, h1, h2, hx_eq])
      simp only [edgeDiffLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, h1, h2] at hye
      linarith
    · have hye := h e (by simp [edgeDiffLin, h1, h2, hx_eq])
      simp only [edgeDiffLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, h1, h2] at hye
      linarith
  · intro h e hxe
    have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    have hmem : s((Quot.out e.1).1, (Quot.out e.1).2) ∈ G.edgeSet := by rw [hout]; exact e.2
    have hadj : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := G.mem_edgeSet.mp hmem
    simp only [edgeDiffLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp] at hxe ⊢
    exact sub_eq_zero.mpr (h _ _ ⟨hadj, sub_eq_zero.mp hxe⟩)

/-- For `0 ≤ γ`, `anisotropicTV G γ` has a polyhedral epigraph. -/
theorem hasPolyhedralEpigraph_anisotropicTV {V : Type*} [Fintype V] (G : SimpleGraph V)
    {γ : ℝ} (hγ : 0 ≤ γ) : HasPolyhedralEpigraph (anisotropicTV G γ) := by
  classical
  rw [show anisotropicTV G γ = fun z ↦ ((γ * ∑ e : G.edgeSet, ‖edgeDiffLin G z e‖ : ℝ) : EReal)
    from funext (anisotropicTV_eq_edgeDiffLin G γ)]
  exact hasPolyhedralEpigraph_l1_comp hγ (edgeDiffLin G)

/-- **Anisotropic total-variation cell dimension** (`\label{prop:face_dimension}`, Case 3): for any
finite simple graph `G : SimpleGraph V`, `0 < γ`, and `x : EuclideanSpace ℝ V`,
`polyhedralCellDim (polyhedralCell (anisotropicTV G γ) x) = flatRegionCount G x.ofLp`. -/
theorem polyhedralCellDim_anisotropicTV {V : Type*} [Fintype V] (G : SimpleGraph V)
    {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ V) :
    polyhedralCellDim (polyhedralCell (anisotropicTV G γ) x) = flatRegionCount G x.ofLp := by
  classical
  have hmain := polyhedralCellDim_constrained_l1_comp (ι := V) (κ := G.edgeSet) ∅ hγ
    (edgeDiffLin G) (x := x) (by simp)
  have hf_eq : constrainedL1Func ∅ γ (edgeDiffLin G) = anisotropicTV G γ := by
    ext z; rw [anisotropicTV_eq_edgeDiffLin]; unfold constrainedL1Func; simp
  rw [← hf_eq, hmain]
  let H := flatSubgraph G x.ofLp
  let W := constrainedZeroSubmodule ∅ (edgeDiffLin G) x
  let φ : W ≃ₗ[ℝ] (H.ConnectedComponent → ℝ) :=
    { toFun := fun y ↦ Quot.lift y.1.ofLp fun u v hr ↦
        apply_eq_of_reachable ((edgeDiffLin_eq_zero_iff_flatSubgraph G x y.1).mp y.2.1) hr
      map_add' := fun a b ↦ funext fun c ↦ by induction c using Quot.ind; rfl
      map_smul' := fun r a ↦ funext fun c ↦ by induction c using Quot.ind; rfl
      invFun := fun g ↦ ⟨WithLp.toLp 2 (fun v ↦ g (H.connectedComponentMk v)),
        (edgeDiffLin_eq_zero_iff_flatSubgraph G x _).mpr fun u v hadj ↦
          congrArg g (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj),
        fun _ h _ ↦ h.elim⟩
      left_inv := fun y ↦ Subtype.ext <| by ext v; rfl
      right_inv := fun g ↦ funext fun c ↦ by induction c using Quot.ind; rfl }
  rw [φ.finrank_eq, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, flatRegionCount_def]

/-- For `0 ≤ γ`, nonnegative anisotropic total variation `z ↦ anisotropicTV G γ z +
nonnegOrthantIndicator V z` has a polyhedral epigraph. -/
theorem hasPolyhedralEpigraph_nonnegAnisotropicTV {V : Type*} [Fintype V] (G : SimpleGraph V)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    HasPolyhedralEpigraph (fun z ↦ anisotropicTV G γ z + nonnegOrthantIndicator V z) := by
  refine hasPolyhedralEpigraph_add (hasPolyhedralEpigraph_anisotropicTV G hγ)
    (hasPolyhedralEpigraph_nonnegOrthantIndicator V) ⟨0, ?_, ?_⟩
  · rw [mem_erealDom_iff, anisotropicTV_zero_right]; exact EReal.coe_ne_top 0
  · rw [mem_erealDom_nonnegOrthantIndicator_iff]; exact fun _ ↦ le_rfl

/-- **Nonnegative anisotropic total-variation cell dimension** (`\label{prop:face_dimension}`,
Case 4): for any finite simple graph `G : SimpleGraph V`, `0 < γ`, and `x : EuclideanSpace ℝ V`
with `∀ v, 0 ≤ x v`, `polyhedralCell (fun z ↦ anisotropicTV G γ z + nonnegOrthantIndicator V z) x`
has dimension `nonzeroFlatRegionCount G x.ofLp`. -/
theorem polyhedralCellDim_nonnegAnisotropicTV {V : Type*} [Fintype V] (G : SimpleGraph V)
    {γ : ℝ} (hγ : 0 < γ) {x : EuclideanSpace ℝ V} (hx : ∀ v : V, 0 ≤ x v) :
    polyhedralCellDim
      (polyhedralCell (fun z ↦ anisotropicTV G γ z + nonnegOrthantIndicator V z) x) =
      nonzeroFlatRegionCount G x.ofLp := by
  classical
  have hmain := polyhedralCellDim_constrained_l1_comp (ι := V) (κ := G.edgeSet) Set.univ hγ
    (edgeDiffLin G) (x := x) (fun v _ ↦ hx v)
  have hf_eq : constrainedL1Func Set.univ γ (edgeDiffLin G) =
      (fun z ↦ anisotropicTV G γ z + nonnegOrthantIndicator V z) := by
    ext z; unfold constrainedL1Func; simp only [mem_univ, forall_const]
    split_ifs with hz
    · rw [anisotropicTV_eq_edgeDiffLin, nonnegOrthantIndicator_of_forall_nonneg hz, add_zero]
    · rw [anisotropicTV_eq_edgeDiffLin,
        nonnegOrthantIndicator_of_exists_neg (by push Not at hz; exact hz), EReal.coe_add_top]
  rw [← hf_eq, hmain]
  let H := flatSubgraph G x.ofLp
  let Cnz := {c : H.ConnectedComponent // ∃ v ∈ c.supp, x v ≠ 0}
  let W := constrainedZeroSubmodule Set.univ (edgeDiffLin G) x
  let liftVal (y : W) : H.ConnectedComponent → ℝ :=
    Quot.lift y.1.ofLp fun u v hr ↦
      apply_eq_of_reachable ((edgeDiffLin_eq_zero_iff_flatSubgraph G x y.1).mp y.2.1) hr
  let φ : W ≃ₗ[ℝ] (Cnz → ℝ) :=
    { toFun := fun y c ↦ liftVal y c.1
      map_add' := fun a b ↦ funext fun ⟨c, _⟩ ↦ by
        dsimp only [Pi.add_apply]; induction c using Quot.ind; rfl
      map_smul' := fun r a ↦ funext fun ⟨c, _⟩ ↦ by
        dsimp only [Pi.smul_apply]; induction c using Quot.ind; rfl
      invFun := fun g ↦ ⟨WithLp.toLp 2 (fun v ↦
        if hv : x v ≠ 0 then g ⟨H.connectedComponentMk v, ⟨v, rfl, hv⟩⟩ else 0),
        (edgeDiffLin_eq_zero_iff_flatSubgraph G x _).mpr fun u v hadj ↦ by
          have hc := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
          by_cases hu : x u = 0
          · have hv : x v = 0 := hadj.2.symm.trans hu
            simp only [hu, hv, ne_eq, not_true_eq_false, ↓reduceDIte]
          · have hv : x v ≠ 0 := fun h0 ↦ hu (hadj.2.trans h0)
            simp only [hu, hv, ne_eq, not_false_eq_true, ↓reduceDIte]
            exact congrArg g (Subtype.ext hc),
        fun v _ hxv0 ↦ by simp only [hxv0, ne_eq, not_true_eq_false, ↓reduceDIte]⟩
      left_inv := fun y ↦ Subtype.ext <| by
        ext v; change (if hv : x v ≠ 0 then liftVal y (H.connectedComponentMk v) else 0) = y.1 v
        by_cases hv0 : x v = 0
        · simp only [hv0, ne_eq, not_true_eq_false, ↓reduceDIte]
          exact (y.2.2 v (mem_univ v) hv0).symm
        · simp only [hv0, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl
      right_inv := fun g ↦ funext fun ⟨c, hc⟩ ↦ by
        induction c using Quot.ind with
        | _ v =>
          have ⟨w, hw, hxw⟩ := hc
          have hxv : x v ≠ 0 := fun h0 ↦ hxw ((apply_eq_of_mem_supp_flatSubgraph hw rfl).trans h0)
          change (if h : x v ≠ 0 then g ⟨H.connectedComponentMk v, ⟨v, rfl, h⟩⟩ else 0) =
            g ⟨H.connectedComponentMk v, hc⟩
          simp only [hxv, ne_eq, not_false_eq_true, ↓reduceDIte] }
  rw [φ.finrank_eq, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    nonzeroFlatRegionCount_def]

/-- The `d`-dimensional finite lattice grid graph on `∀ r : Fin d, Fin (dims r)`, where two grid
points `p` and `q` are adjacent iff they agree on all axes except one axis `r₀` with
`|(p r₀ : ℤ) - (q r₀ : ℤ)| = 1`. -/
def gridGraph {d : ℕ} (dims : Fin d → ℕ) : SimpleGraph (∀ r : Fin d, Fin (dims r)) where
  Adj p q := ∃ r₀ : Fin d, (∀ r, r ≠ r₀ → p r = q r) ∧ |((p r₀ : ℕ) : ℤ) - ((q r₀ : ℕ) : ℤ)| = 1
  symm := ⟨fun _ _ ⟨r₀, h, hd⟩ ↦ ⟨r₀, fun r hr ↦ (h r hr).symm, by rw [abs_sub_comm]; exact hd⟩⟩
  loopless := ⟨fun p ⟨_, _, hd⟩ ↦ by simp at hd⟩
theorem gridGraph_def {d : ℕ} (dims : Fin d → ℕ) :
    gridGraph dims =
      { Adj := fun p q ↦
          ∃ r₀ : Fin d, (∀ r, r ≠ r₀ → p r = q r) ∧ |((p r₀ : ℕ) : ℤ) - ((q r₀ : ℕ) : ℤ)| = 1
        symm := ⟨fun _ _ ⟨r₀, h, hd⟩ ↦
          ⟨r₀, fun r hr ↦ (h r hr).symm, by rw [abs_sub_comm]; exact hd⟩⟩
        loopless := ⟨fun _ ⟨_, _, hd⟩ ↦ by simp at hd⟩ } := rfl
@[simp, grind =]
theorem gridGraph_adj {d : ℕ} (dims : Fin d → ℕ) (p q : ∀ r : Fin d, Fin (dims r)) :
    (gridGraph dims).Adj p q ↔ ∃ r₀ : Fin d, (∀ r, r ≠ r₀ → p r = q r) ∧
      |((p r₀ : ℕ) : ℤ) - ((q r₀ : ℕ) : ℤ)| = 1 := Iff.rfl

/-- Polyhedral epigraph of anisotropic total variation on a `d`-dimensional finite grid. -/
theorem hasPolyhedralEpigraph_gridAnisotropicTV {d : ℕ} (dims : Fin d → ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    HasPolyhedralEpigraph (anisotropicTV (gridGraph dims) γ) :=
  hasPolyhedralEpigraph_anisotropicTV (gridGraph dims) hγ

/-- **`d`-dimensional grid anisotropic TV cell dimension** (`\label{prop:face_dimension}`, Case 3 on
finite-dimensional grids). -/
theorem polyhedralCellDim_gridAnisotropicTV {d : ℕ} (dims : Fin d → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (∀ r : Fin d, Fin (dims r))) :
    polyhedralCellDim (polyhedralCell (anisotropicTV (gridGraph dims) γ) x) =
      flatRegionCount (gridGraph dims) x.ofLp :=
  polyhedralCellDim_anisotropicTV (gridGraph dims) hγ x

/-- Polyhedral epigraph of nonnegative anisotropic total variation on a `d`-dimensional grid. -/
theorem hasPolyhedralEpigraph_gridNonnegAnisotropicTV {d : ℕ} (dims : Fin d → ℕ) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    HasPolyhedralEpigraph (fun z ↦ anisotropicTV (gridGraph dims) γ z +
      nonnegOrthantIndicator (∀ r : Fin d, Fin (dims r)) z) :=
  hasPolyhedralEpigraph_nonnegAnisotropicTV (gridGraph dims) hγ

/-- **`d`-dimensional grid nonnegative anisotropic TV cell dimension**
(`\label{prop:face_dimension}`, Case 4 on finite-dimensional grids). -/
theorem polyhedralCellDim_gridNonnegAnisotropicTV {d : ℕ} (dims : Fin d → ℕ) {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (∀ r : Fin d, Fin (dims r))}
    (hx : ∀ p : ∀ r : Fin d, Fin (dims r), 0 ≤ x p) :
    polyhedralCellDim (polyhedralCell (fun z ↦ anisotropicTV (gridGraph dims) γ z +
      nonnegOrthantIndicator (∀ r : Fin d, Fin (dims r)) z) x) =
      nonzeroFlatRegionCount (gridGraph dims) x.ofLp :=
  polyhedralCellDim_nonnegAnisotropicTV (gridGraph dims) hγ hx
end AnisotropicTotalVariation

end Papers.arxiv_2302_07012
end
end
