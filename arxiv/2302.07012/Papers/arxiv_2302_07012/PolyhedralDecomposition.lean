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

public import Papers.arxiv_2302_07012.PolyhedralPartition
public import Papers.arxiv_2302_07012.RegularizedGaussian
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Polyhedral Mixture Decomposition of Regularized Multivariate Gaussian Laws

This module formalizes the polyhedral mixture decomposition and conditional cell densities of
regularized multivariate Gaussian distributions from Section 2.2 of Jasper M. Everink, Yiqiu Dong,
and Martin S. Andersen, *Sparse Bayesian Inference with Regularized Gaussian Distributions*
(`arXiv:2302.07012v1`), under standard Lean axioms.

For $x^\star \sim \mathcal{N}(\mu, S)$ with positive-definite covariance $S$ and a regularizer $f$
with polyhedral epigraph, each cell $F$ in the polyhedral partition of $\mathrm{dom}(f)$ carries a
canonical $\dim(F)$-dimensional Euclidean volume `affineVolume (affineSpan ℝ F) _`, receives
strictly positive probability under `regularizedGaussian μ S f`, and admits a conditional density
on $F$ proportional both to a translated Gaussian with covariance $S$ and to the penalized energy
$\exp(-\frac{1}{2}\|x - \mu\|_{S^{-1}}^2 - f(x))$.

## Main declarations

* `Papers.arxiv_2302_07012.affineVolume`, `Papers.arxiv_2302_07012.affineVolume_def`,
  `Papers.arxiv_2302_07012.affineVolume_eq_map_add`,
  `Papers.arxiv_2302_07012.lintegral_comp_smul_affineVolume`:
  canonical basepoint-independent Euclidean Lebesgue measure on a nonempty affine subspace and its
  homogeneity of degree $-\dim(A)$ on linear subspaces.
* `Papers.arxiv_2302_07012.preimage_variableMetricProx_subset_cell`,
  `Papers.arxiv_2302_07012.isCompl_submodule_map_orthogonal`,
  `Papers.arxiv_2302_07012.isCompl_vectorSpan_map_orthogonal`: exact Minkowski-sum proximal
  preimage
  $(I + S\,\partial f_F)(E)$ for $E \subseteq F$ and direct-sum splitting $W \oplus S(W^\perp)$.
* `Papers.arxiv_2302_07012.fiber_lintegral_pos_and_lt_top`,
  `Papers.arxiv_2302_07012.exists_pos_regularizedGaussian_eq_setLIntegral_affineVolume`:
  positivity and
  finiteness of the orthogonal subdifferential fiber integral and Fubini change-of-variables
  formula for `regularizedGaussian μ S f E` on measurable subsets $E \subseteq F$.
* `Papers.arxiv_2302_07012.regularizedGaussian_cell_pos`,
  `Papers.arxiv_2302_07012.cond_regularizedGaussian_eq_withDensity`,
  `Papers.arxiv_2302_07012.exists_cond_density_proportional_gaussian_and_penalized`: strictly
  positive
  cell probability and conditional density characterization on each polyhedral cell.

## Source correspondence

Read against `arXiv:2302.07012v1` (`main.tex`, lines 445–520, 603):
* Mass-transport preimage $G_i = (\mathrm{Id} + \Sigma\,\partial f)(F_i)$ (`main.tex:481–491, 603`):
  `Papers.arxiv_2302_07012.preimage_variableMetricProx_subset_cell`,
  `Papers.arxiv_2302_07012.isCompl_vectorSpan_map_orthogonal`,
  `Papers.arxiv_2302_07012.fiber_lintegral_pos_and_lt_top`,
  `Papers.arxiv_2302_07012.exists_pos_regularizedGaussian_eq_setLIntegral_affineVolume`.
* `\label{thm:gauss_decomposition}` (`main.tex:445, 472–519`):
  `Papers.arxiv_2302_07012.affineVolume`,
  `Papers.arxiv_2302_07012.regularizedGaussian_cell_pos`,
  `Papers.arxiv_2302_07012.cond_regularizedGaussian_eq_withDensity`,
  `Papers.arxiv_2302_07012.exists_cond_density_proportional_gaussian_and_penalized`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Module Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace Pointwise

namespace Papers.arxiv_2302_07012

open ProbabilityTheory

/-! ### Canonical Euclidean volume on nonempty affine subspaces -/

section AffineVolume
variable {ι : Type*} [Fintype ι]

/-- Canonical `dim(A)`-dimensional Euclidean Lebesgue measure supported on a nonempty affine
subspace `A` of `EuclideanSpace ℝ ι`, defined by pushing forward `volume` on `A.direction` along
translation by `hA.some`. -/
def affineVolume (A : AffineSubspace ℝ (EuclideanSpace ℝ ι))
    (hA : (A : Set (EuclideanSpace ℝ ι)).Nonempty) : Measure (EuclideanSpace ℝ ι) :=
  (volume : Measure A.direction).map (fun w : A.direction ↦ hA.some + (w : EuclideanSpace ℝ ι))

/-- Definitional unfolding of `Papers.arxiv_2302_07012.affineVolume`. -/
theorem affineVolume_def (A : AffineSubspace ℝ (EuclideanSpace ℝ ι))
    (hA : (A : Set (EuclideanSpace ℝ ι)).Nonempty) :
    affineVolume A hA = (volume : Measure A.direction).map
      (fun w : A.direction ↦ hA.some + (w : EuclideanSpace ℝ ι)) := by rfl

/-- Basepoint independence of `affineVolume`: replacing `hA.some` by any `x₀ ∈ A` yields the same
measure on `EuclideanSpace ℝ ι`. -/
theorem affineVolume_eq_map_add (A : AffineSubspace ℝ (EuclideanSpace ℝ ι))
    (hA : (A : Set (EuclideanSpace ℝ ι)).Nonempty) {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ A) :
    affineVolume A hA =
      (volume : Measure A.direction).map (fun w : A.direction ↦ x₀ + (w : EuclideanSpace ℝ ι)) := by
  let u₀ : A.direction := ⟨x₀ - hA.some, by
    simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx₀ hA.some_mem⟩
  have hcomp : (fun w : A.direction ↦ x₀ + (w : EuclideanSpace ℝ ι)) =
      (fun w : A.direction ↦ hA.some + (w : EuclideanSpace ℝ ι)) ∘ (fun w ↦ u₀ + w) := by
    ext w; simp [u₀]; abel
  have hm₁ : Measurable (fun w : A.direction ↦ hA.some + (w : EuclideanSpace ℝ ι)) :=
    (continuous_const.add continuous_subtype_val).measurable
  have hm₂ : Measurable (fun w : A.direction ↦ u₀ + w) := (continuous_const_add u₀).measurable
  rw [hcomp, ← Measure.map_map hm₁ hm₂, map_add_left_eq_self, affineVolume_def]

/-- Scaling identity for `affineVolume` when `0 ∈ A` (`A` is a linear subspace): for `0 < c` and
measurable `g`, dilating the argument by `c` scales the Lebesgue integral by
`c ^ (-(finrank ℝ A.direction : ℝ))`. -/
theorem lintegral_comp_smul_affineVolume (A : AffineSubspace ℝ (EuclideanSpace ℝ ι))
    (hA : (A : Set (EuclideanSpace ℝ ι)).Nonempty) (h0 : (0 : EuclideanSpace ℝ ι) ∈ A)
    {c : ℝ} (hc : 0 < c) {g : EuclideanSpace ℝ ι → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (c • x) ∂affineVolume A hA =
      ENNReal.ofReal (c ^ (-(finrank ℝ A.direction : ℝ))) * ∫⁻ x, g x ∂affineVolume A hA := by
  have hvol : affineVolume A hA = (volume : Measure A.direction).map Subtype.val := by
    simpa only [zero_add] using affineVolume_eq_map_add A hA h0
  have hval : Measurable (Subtype.val : A.direction → EuclideanSpace ℝ ι) :=
    continuous_subtype_val.measurable
  have hsmul : Measurable (fun w : A.direction ↦ c • w) := (continuous_const_smul c).measurable
  have hgc : Measurable (fun x : EuclideanSpace ℝ ι ↦ g (c • x)) :=
    hg.comp (measurable_const_smul c)
  have hgv : Measurable (fun w : A.direction ↦ g (w : EuclideanSpace ℝ ι)) := hg.comp hval
  calc ∫⁻ x, g (c • x) ∂affineVolume A hA
      = ∫⁻ w : A.direction, g ↑(c • w) ∂volume := by
          rw [hvol]; exact lintegral_map hgc hval
    _ = ∫⁻ w : A.direction, g ↑w ∂((volume : Measure A.direction).map (fun w ↦ c • w)) :=
          (lintegral_map hgv hsmul).symm
    _ = ENNReal.ofReal |(c ^ finrank ℝ A.direction)⁻¹| *
          ∫⁻ w : A.direction, g ↑w ∂volume := by
          rw [map_addHaar_smul (volume : Measure A.direction) hc.ne', lintegral_smul_measure,
            smul_eq_mul]
    _ = ENNReal.ofReal (c ^ (-(finrank ℝ A.direction : ℝ))) *
          ∫⁻ x, g x ∂affineVolume A hA := by
          rw [hvol, lintegral_map hg hval, abs_of_pos (inv_pos.mpr (pow_pos hc _)),
            Real.rpow_neg hc.le, Real.rpow_natCast]

end AffineVolume

/-! ### Direct-sum proximal preimage and Fubini change-of-variables formula -/

section DirectSumAndFubini
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mul_inv_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma inv_mul_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma one_toEuclideanLin {x : EuclideanSpace ℝ ι} :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inner_pos_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) {u : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) : 0 < ⟪u, M.toEuclideanLin u⟫_ℝ := by
  have hu' : u.ofLp ≠ 0 := fun h ↦ hu (PiLp.ext fun i ↦ congrFun h i)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hu'
  have hin : ⟪u, M.toEuclideanLin u⟫_ℝ = star u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
    simpa [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M u u
  rwa [hin]

private lemma inner_symm_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x y : EuclideanSpace ℝ ι) : ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  calc ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪Mᴴ.toEuclideanLin x, y⟫_ℝ := by rw [hM.isHermitian.eq]
    _ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma exists_coercive_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ α > 0, ∀ u : EuclideanSpace ℝ ι, α * ‖u‖ ^ 2 ≤ ⟪u, S.toEuclideanLin u⟫_ℝ := by
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hS.posSemidef
  have hAT : Aᵀ * A = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
  have hdet : A.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det A).mp
      ((Matrix.isUnit_iff_posDef_of_transpose_mul_self hAT).mpr hS)).ne_zero
  let e := A.toEuclideanCLE hdet
  let B : ℝ := ‖(e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ + 1
  have hB : 0 < B := by positivity
  refine ⟨(B ^ 2)⁻¹, by positivity, fun u ↦ ?_⟩
  have hnorm_sq : ⟪u, S.toEuclideanLin u⟫_ℝ = ‖e u‖ ^ 2 := by
    have hw := Matrix.weightedNorm_eq_norm_toEuclideanLin hAT u
    have hsq := Matrix.weightedNorm_sq_of_posSemidef hS.posSemidef u
    rw [Matrix.toEuclideanCLE_apply]; linarith [hw ▸ hsq]
  have hu_le : ‖u‖ ≤ B * ‖e u‖ := by
    calc ‖u‖ = ‖(e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (e u)‖ := by simp
      _ ≤ ‖(e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ * ‖e u‖ :=
            ContinuousLinearMap.le_opNorm _ (e u)
      _ ≤ B * ‖e u‖ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
  have hsq_le : ‖u‖ ^ 2 ≤ B ^ 2 * ‖e u‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg u) hu_le 2; rwa [mul_pow] at this
  rw [hnorm_sq]; exact (inv_mul_le_iff₀ (sq_pos_of_pos hB)).mpr hsq_le

/-- **Exact variable-metric proximal preimage on a partition cell.**
For `S.PosDef`, `HasPolyhedralEpigraph f`, `F ∈ polyhedralPartition f`, and any `E ⊆ F`, the
preimage `(variableMetricProx S⁻¹ f) ⁻¹' E` is `{z + S v | z ∈ E, v ∈ cellSubdiff f F}`. -/
theorem preimage_variableMetricProx_subset_cell {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F E : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) (hEF : E ⊆ F) :
    (TauCeti.variableMetricProx S⁻¹ f) ⁻¹' E =
      {x | ∃ z ∈ E, ∃ v ∈ cellSubdiff f F, x = z + S.toEuclideanLin v} := by
  have hγ := hf.inGamma0
  ext x; simp only [mem_preimage, mem_ofPred_eq]; constructor
  · intro hx
    let z := TauCeti.variableMetricProx S⁻¹ f x
    have hv_sub : S⁻¹.toEuclideanLin (x - z) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f z :=
      TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential hS.inv hγ.isProper
        hγ.convex_epigraph hγ.lowerSemicontinuous x
    have hv_cell : S⁻¹.toEuclideanLin (x - z) ∈ cellSubdiff f F := by
      rwa [cellSubdiff_eq_subdifferential hF (hEF hx)]
    refine ⟨z, hx, S⁻¹.toEuclideanLin (x - z), hv_cell, ?_⟩
    rw [← Matrix.mul_toEuclideanLin_apply, mul_inv_posDef hS, one_toEuclideanLin, add_sub_cancel]
  · rintro ⟨z, hzE, v, hv_cell, rfl⟩
    rw [cellSubdiff_eq_subdifferential hF (hEF hzE)] at hv_cell
    have heq : z = TauCeti.variableMetricProx S⁻¹ f (z + S.toEuclideanLin v) := by
      rw [TauCeti.eq_variableMetricProx_iff_mem_subdifferential hS.inv hγ.isProper
        hγ.convex_epigraph hγ.lowerSemicontinuous, add_sub_cancel_left,
        ← Matrix.mul_toEuclideanLin_apply, inv_mul_posDef hS, one_toEuclideanLin]
      exact hv_cell
    exact heq ▸ hzE

/-- For any subspace `W` of `EuclideanSpace ℝ ι` and positive-definite `S`, `W` and
`Wᗮ.map S.toEuclideanLin` are complementary subspaces (`IsCompl`). -/
theorem isCompl_submodule_map_orthogonal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) :
    IsCompl W (Wᗮ.map S.toEuclideanLin) := by
  have hinj : Function.Injective S.toEuclideanLin := fun u₁ u₂ h ↦ by
    have h' := congrArg S⁻¹.toEuclideanLin h
    simpa only [← Matrix.mul_toEuclideanLin_apply, inv_mul_posDef hS, one_toEuclideanLin] using h'
  have hdisj : Disjoint W (Wᗮ.map S.toEuclideanLin) := by
    rw [Submodule.disjoint_def]
    rintro w hwW ⟨u, hu_orth, rfl⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · exfalso
      have h0 : ⟪u, S.toEuclideanLin u⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' W u).mp hu_orth _ hwW
      exact (inner_pos_of_posDef hS hu0).ne' h0
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Wᗮ.map S.toEuclideanLin)
  rw [hdisj.eq_bot, finrank_bot, add_zero,
    ← (Submodule.equivMapOfInjective S.toEuclideanLin hinj Wᗮ).finrank_eq,
    Submodule.finrank_add_finrank_orthogonal W] at h1
  exact h1

/-- For any cell `F` and positive-definite `S`, `vectorSpan ℝ F` and
`(vectorSpan ℝ F)ᗮ.map S.toEuclideanLin` form a direct sum (`IsCompl`). -/
theorem isCompl_vectorSpan_map_orthogonal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (F : Set (EuclideanSpace ℝ ι)) :
    IsCompl (vectorSpan ℝ F) ((vectorSpan ℝ F)ᗮ.map S.toEuclideanLin) :=
  isCompl_submodule_map_orthogonal hS (vectorSpan ℝ F)

omit [DecidableEq ι] in
private lemma isClosed_cellSubdiff {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    IsClosed (cellSubdiff f F) := by
  have hprop := (hasPolyhedralEpigraph_iff.mp hf).1
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_polyhedralPartition hF
  have hx₀_dom : x₀ ∈ erealDom f := by
    obtain ⟨y, -, rfl⟩ := mem_polyhedralPartition_iff.mp hF
    exact polyhedralCell_subset_erealDom f y hx₀
  have hbot : f x₀ ≠ ⊥ := hprop.ne_bot x₀
  have htop : f x₀ ≠ ⊤ := mem_erealDom_iff.mp hx₀_dom
  rw [cellSubdiff_eq_subdifferential hF hx₀]
  have heq : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x₀ =
      ⋂ z : EuclideanSpace ℝ ι, {v | f x₀ + ((⟪z - x₀, v⟫_ℝ : ℝ) : EReal) ≤ f z} := by
    ext v; simp only [TauCeti.mem_subdifferential_iff, innerₗ_apply_apply, mem_iInter,
      mem_ofPred_eq]
    exact ⟨fun h z ↦ h.2.2 z, fun h ↦ ⟨hbot, htop, h⟩⟩
  rw [heq]; refine isClosed_iInter fun z ↦ ?_
  rcases eq_or_ne (f z) ⊤ with hfz | hfz
  · simp [hfz]
  · have hfx₀_coe : f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
    have hfz_coe : f z = ((f z).toReal : EReal) := (EReal.coe_toReal hfz (hprop.ne_bot z)).symm
    have hset : {v : EuclideanSpace ℝ ι | f x₀ + ((⟪z - x₀, v⟫_ℝ : ℝ) : EReal) ≤ f z} =
        {v | (f x₀).toReal + ⟪z - x₀, v⟫_ℝ ≤ (f z).toReal} := by
      ext v; simp only [mem_ofPred_eq]
      conv_lhs => rw [hfx₀_coe, hfz_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [hset]
    exact isClosed_le (continuous_const.add (continuous_const.inner continuous_id)) continuous_const

/-- **Strict positivity and finiteness of the orthogonal subdifferential fiber integral.**
For `S.PosDef`, `HasPolyhedralEpigraph f`, `F ∈ polyhedralPartition f`, `d ∈ cellSubdiff f F`, and
any `q : EuclideanSpace ℝ ι`, the integral of
`u ↦ exp (-⟪q, u⟫ - ⟪u, S u⟫ / 2)` over `{u : (vectorSpan ℝ F)ᗮ | u.1 + d ∈ cellSubdiff f F}` with
respect to `volume` on `(vectorSpan ℝ F)ᗮ` is strictly positive and finite. -/
theorem fiber_lintegral_pos_and_lt_top {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    {d : EuclideanSpace ℝ ι} (hd : d ∈ cellSubdiff f F) (q : EuclideanSpace ℝ ι) :
    let K : Set (vectorSpan ℝ F)ᗮ :=
      {u | (u : EuclideanSpace ℝ ι) + d ∈ cellSubdiff f F}
    0 < ∫⁻ u in K, ENNReal.ofReal
        (Real.exp (-⟪q, (u : EuclideanSpace ℝ ι)⟫_ℝ -
          ⟪(u : EuclideanSpace ℝ ι), S.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ / 2)) ∂volume ∧
      ∫⁻ u in K, ENNReal.ofReal
        (Real.exp (-⟪q, (u : EuclideanSpace ℝ ι)⟫_ℝ -
          ⟪(u : EuclideanSpace ℝ ι), S.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ / 2))
        ∂volume < ⊤ := by
  dsimp only
  let V := (vectorSpan ℝ F)ᗮ
  let K : Set V := {u | (u : EuclideanSpace ℝ ι) + d ∈ cellSubdiff f F}
  let h : V → ℝ := fun u ↦ Real.exp (-⟪q, (u : EuclideanSpace ℝ ι)⟫_ℝ -
    ⟪(u : EuclideanSpace ℝ ι), S.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ / 2)
  obtain ⟨-, -, v₀, hv₀_mem, r, hr_pos, hball_sub⟩ := sub_cellSubdiff_span_and_ball hf hF hd
  let u₀ : V := ⟨v₀, hv₀_mem⟩
  have hcb_sub : closedBall u₀ r ⊆ K := by
    intro u hu
    have hnorm : ‖(u : EuclideanSpace ℝ ι) - v₀‖ ≤ r := by
      change ‖u - u₀‖ ≤ r
      simpa only [dist_eq_norm] using mem_closedBall.mp hu
    obtain ⟨v, hv_mem, hv_eq⟩ := hball_sub ⟨u.2, hnorm⟩
    change (u : EuclideanSpace ℝ ι) + d ∈ cellSubdiff f F
    rwa [← hv_eq, sub_add_cancel]
  constructor
  · let R : ℝ := ‖u₀‖ + r
    let L_S : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) S
    let B : ℝ := ‖q‖ * R + ‖L_S‖ * R ^ 2 / 2
    have hlow : ∀ u ∈ closedBall u₀ r, Real.exp (-B) ≤ h u := fun u hu ↦ by
      have huR : ‖(u : EuclideanSpace ℝ ι)‖ ≤ R := by
        calc ‖(u : EuclideanSpace ℝ ι)‖ = ‖u‖ := rfl
          _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_le_norm_sub_add u u₀
          _ ≤ r + ‖u₀‖ := add_le_add_left (by simpa [dist_eq_norm] using mem_closedBall.mp hu) _
          _ = R := add_comm _ _
      have h1 : -⟪q, (u : EuclideanSpace ℝ ι)⟫_ℝ ≥ -‖q‖ * R := by
        have := abs_real_inner_le_norm q u
        have hle := (le_abs_self _).trans this
        nlinarith [norm_nonneg q]
      have h2 : ⟪(u : EuclideanSpace ℝ ι), S.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ ≤
          ‖L_S‖ * R ^ 2 := by
        calc ⟪(u : EuclideanSpace ℝ ι), S.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ
            ≤ ‖(u : EuclideanSpace ℝ ι)‖ * ‖L_S (u : EuclideanSpace ℝ ι)‖ :=
              real_inner_le_norm _ _
          _ ≤ ‖(u : EuclideanSpace ℝ ι)‖ * (‖L_S‖ * ‖(u : EuclideanSpace ℝ ι)‖) :=
              mul_le_mul_of_nonneg_left (L_S.le_opNorm _) (norm_nonneg _)
          _ = ‖L_S‖ * ‖(u : EuclideanSpace ℝ ι)‖ ^ 2 := by ring
          _ ≤ ‖L_S‖ * R ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) huR 2) (norm_nonneg L_S)
      exact Real.exp_le_exp.mpr (by dsimp [B]; linarith)
    have hpos_ball : 0 < ENNReal.ofReal (Real.exp (-B)) * volume (closedBall u₀ r) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        (measure_closedBall_pos volume u₀ hr_pos).ne'
    refine hpos_ball.trans_le ?_
    calc ENNReal.ofReal (Real.exp (-B)) * volume (closedBall u₀ r)
        = ∫⁻ _ in closedBall u₀ r, ENNReal.ofReal (Real.exp (-B)) ∂volume := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ u in closedBall u₀ r, ENNReal.ofReal (h u) ∂volume :=
            setLIntegral_mono' measurableSet_closedBall fun u hu ↦
              ENNReal.ofReal_le_ofReal (hlow u hu)
      _ ≤ ∫⁻ u in K, ENNReal.ofReal (h u) ∂volume := lintegral_mono_set hcb_sub
  · obtain ⟨α, hα_pos, hcoer⟩ := exists_coercive_of_posDef hS
    let σ : ℝ := Real.sqrt (α / 2)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
    have hσ_sq : σ ^ 2 = α / 2 := Real.sq_sqrt (by positivity)
    let C₀ : ℝ := Real.exp (‖q‖ ^ 2 / α)
    have hbound (u : V) : h u ≤ C₀ * Real.exp (-‖σ • u‖ ^ 2 / 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hq : -⟪q, (u : EuclideanSpace ℝ ι)⟫_ℝ ≤ ‖q‖ * ‖u‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm q u.1)
      have hS_lb : α * ‖u‖ ^ 2 ≤
          ⟪(u : EuclideanSpace ℝ ι), S.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ := hcoer u.1
      have hsmul_sq : ‖σ • u‖ ^ 2 / 2 = (α / 4) * ‖u‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hσ_pos.le, mul_pow, hσ_sq]; ring
      rw [neg_div, hsmul_sq]
      have hsq : 0 ≤ (α * ‖u‖ - 2 * ‖q‖) ^ 2 := sq_nonneg _
      have hα_inv : α * (‖q‖ ^ 2 / α) = ‖q‖ ^ 2 := mul_div_cancel₀ _ hα_pos.ne'
      nlinarith
    have hgauss_fin : ∫⁻ u : V, ENNReal.ofReal (Real.exp (-‖σ • u‖ ^ 2 / 2)) ∂volume < ⊤ := by
      let Z : ℝ := (2 * Real.pi) ^ (-(finrank ℝ V : ℝ) / 2)
      have hZ_pos : 0 < Z := Real.rpow_pos_of_pos (by positivity) _
      have hstd : ∫⁻ v : V, ENNReal.ofReal (Z * Real.exp (-‖v‖ ^ 2 / 2)) ∂volume = 1 := by
        have h1 := congrArg (fun ν : Measure V ↦ ν univ)
          (TauCeti.Probability.stdGaussian_eq_withDensity_norm V)
        simpa only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          using h1.symm
      have hg_meas : Measurable (fun v : V ↦ ENNReal.ofReal (Real.exp (-‖v‖ ^ 2 / 2))) := by
        fun_prop
      calc ∫⁻ u : V, ENNReal.ofReal (Real.exp (-‖σ • u‖ ^ 2 / 2)) ∂volume
          = ∫⁻ v : V, ENNReal.ofReal (Real.exp (-‖v‖ ^ 2 / 2))
              ∂((volume : Measure V).map (fun u ↦ σ • u)) :=
            (lintegral_map hg_meas (continuous_const_smul σ).measurable).symm
        _ = ENNReal.ofReal |(σ ^ finrank ℝ V)⁻¹| *
              ∫⁻ v : V, ENNReal.ofReal (Real.exp (-‖v‖ ^ 2 / 2)) ∂volume := by
            rw [map_addHaar_smul (volume : Measure V) hσ_pos.ne', lintegral_smul_measure,
              smul_eq_mul]
        _ = ENNReal.ofReal |(σ ^ finrank ℝ V)⁻¹| *
              (ENNReal.ofReal Z⁻¹ *
                ∫⁻ v : V, ENNReal.ofReal (Z * Real.exp (-‖v‖ ^ 2 / 2)) ∂volume) := by
            congr 1; rw [← lintegral_const_mul _ (by fun_prop)]
            refine lintegral_congr fun v ↦ ?_
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), inv_mul_cancel_left₀ hZ_pos.ne']
        _ < ⊤ := by
            rw [hstd, mul_one]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    calc ∫⁻ u in K, ENNReal.ofReal (h u) ∂volume
        ≤ ∫⁻ u : V, ENNReal.ofReal (h u) ∂volume := setLIntegral_le_lintegral K _
      _ ≤ ∫⁻ u : V, ENNReal.ofReal (C₀ * Real.exp (-‖σ • u‖ ^ 2 / 2)) ∂volume :=
          lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (hbound u)
      _ = ENNReal.ofReal C₀ * ∫⁻ u : V, ENNReal.ofReal (Real.exp (-‖σ • u‖ ^ 2 / 2)) ∂volume := by
          have hC₀_nn : 0 ≤ C₀ := Real.exp_nonneg _
          simp_rw [ENNReal.ofReal_mul hC₀_nn]
          exact lintegral_const_mul _ (by fun_prop)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgauss_fin

private lemma fiber_lintegral_pos_and_lt_top_of_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    {d : EuclideanSpace ℝ ι} (hd : d ∈ cellSubdiff f F) (q : EuclideanSpace ℝ ι)
    (V : Submodule ℝ (EuclideanSpace ℝ ι)) (hV : V = (vectorSpan ℝ F)ᗮ) :
    0 < ∫⁻ u in {u : V | (u : EuclideanSpace ℝ ι) + d ∈ cellSubdiff f F}, ENNReal.ofReal
        (Real.exp (-⟪q, (u : EuclideanSpace ℝ ι)⟫_ℝ -
          ⟪(u : EuclideanSpace ℝ ι), S.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ / 2)) ∂volume ∧
      ∫⁻ u in {u : V | (u : EuclideanSpace ℝ ι) + d ∈ cellSubdiff f F}, ENNReal.ofReal
        (Real.exp (-⟪q, (u : EuclideanSpace ℝ ι)⟫_ℝ -
          ⟪(u : EuclideanSpace ℝ ι), S.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ / 2))
        ∂volume < ⊤ := by
  subst hV; exact fiber_lintegral_pos_and_lt_top hS hf hF hd q

/-- **Fubini change-of-variables formula for `regularizedGaussian` on a polyhedral cell.**
For `S.PosDef`, `HasPolyhedralEpigraph f`, `F ∈ polyhedralPartition f`, `x_j ∈ F`, and any
`d ∈ cellSubdiff f F`, there exists a constant `c₀ > 0` such that for every measurable subset
`E ⊆ F`, `regularizedGaussian μ S f E` equals the `affineVolume` integral over `E` of
`c₀ * multivariateGaussianPDFReal (μ - S d) S`. -/
theorem exists_pos_regularizedGaussian_eq_setLIntegral_affineVolume
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    {x_j : EuclideanSpace ℝ ι} (hx_j : x_j ∈ F)
    {d : EuclideanSpace ℝ ι} (hd : d ∈ cellSubdiff f F) :
    ∃ c₀ > 0, ∀ {E : Set (EuclideanSpace ℝ ι)}, MeasurableSet E → E ⊆ F →
      regularizedGaussian μ S f E =
        ∫⁻ z in E, ENNReal.ofReal
          (c₀ * TauCeti.Probability.multivariateGaussianPDFReal (μ - S.toEuclideanLin d) S z)
          ∂affineVolume (affineSpan ℝ F) ⟨x_j, subset_affineSpan ℝ F hx_j⟩ := by
  let A_aff := affineSpan ℝ F
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := A_aff.direction
  have hW_vs : W = vectorSpan ℝ F := direction_affineSpan ℝ F
  let V : Submodule ℝ (EuclideanSpace ℝ ι) := Wᗮ
  have hV_vs : V = (vectorSpan ℝ F)ᗮ := congrArg Submodule.orthogonal hW_vs
  have hCompl : IsCompl W (V.map S.toEuclideanLin) := isCompl_submodule_map_orthogonal hS W
  have hinj_S : Function.Injective S.toEuclideanLin := fun u₁ u₂ h ↦ by
    have h' := congrArg S⁻¹.toEuclideanLin h
    simpa only [← Matrix.mul_toEuclideanLin_apply, inv_mul_posDef hS, one_toEuclideanLin] using h'
  let Φ_lin : (W × V) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    W.subtype.comp (LinearMap.fst ℝ W V) +
      (S.toEuclideanLin.comp V.subtype).comp (LinearMap.snd ℝ W V)
  have hΦ_bij : Function.Bijective Φ_lin := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun y ↦ ?_⟩
    · have hp_eq : (p₁.1 : EuclideanSpace ℝ ι) + S.toEuclideanLin (p₁.2 : EuclideanSpace ℝ ι) =
          (p₂.1 : EuclideanSpace ℝ ι) + S.toEuclideanLin (p₂.2 : EuclideanSpace ℝ ι) := hp
      have hsub : (p₁.1 - p₂.1 : W).1 = S.toEuclideanLin (p₂.2 - p₁.2 : V).1 := by
        rw [Submodule.coe_sub, Submodule.coe_sub, map_sub]
        calc (p₁.1 : EuclideanSpace ℝ ι) - p₂.1
            = ((p₁.1 : EuclideanSpace ℝ ι) + S.toEuclideanLin p₁.2) -
                (p₂.1 + S.toEuclideanLin p₁.2) := by abel
          _ = ((p₂.1 : EuclideanSpace ℝ ι) + S.toEuclideanLin p₂.2) -
                (p₂.1 + S.toEuclideanLin p₁.2) := by rw [hp_eq]
          _ = S.toEuclideanLin p₂.2 - S.toEuclideanLin p₁.2 := by abel
      have h0W : (p₁.1 - p₂.1 : W).1 ∈ W ⊓ V.map S.toEuclideanLin :=
        ⟨(p₁.1 - p₂.1).2, ⟨(p₂.2 - p₁.2 : V).1, (p₂.2 - p₁.2).2, hsub.symm⟩⟩
      rw [hCompl.inf_eq_bot, Submodule.mem_bot] at h0W
      have hp1 : p₁.1 = p₂.1 := sub_eq_zero.mp (Subtype.ext h0W)
      have hp2 : p₁.2 = p₂.2 := by
        rw [h0W] at hsub
        exact (sub_eq_zero.mp (Subtype.ext (hinj_S (by simpa using hsub.symm)))).symm
      exact Prod.ext hp1 hp2
    · have hy : y ∈ W ⊔ V.map S.toEuclideanLin := by rw [hCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hy with ⟨w, hw, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨(⟨w, hw⟩, ⟨u, hu⟩), rfl⟩
  let Φ : (W × V) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (LinearEquiv.ofBijective Φ_lin hΦ_bij).toContinuousLinearEquiv
  let c_shift : EuclideanSpace ℝ ι := x_j + S.toEuclideanLin d
  let Ψ : W × V → EuclideanSpace ℝ ι := fun p ↦ c_shift + Φ p
  have hΨ_meas : Measurable Ψ := (continuous_const.add Φ.continuous).measurable
  let μWV : Measure (W × V) := (volume : Measure W).prod (volume : Measure V)
  have : IsAddHaarMeasure (μWV.map Φ) := Measure.MapLinearEquiv.isAddHaarMeasure μWV Φ.toLinearEquiv
  let J : ℝ≥0 := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ ι)) (μWV.map Φ)
  have hJ_pos : 0 < (J : ℝ) :=
    NNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  have hvol_Φ : (volume : Measure (EuclideanSpace ℝ ι)) = (J : ℝ≥0∞) • (μWV.map Φ) :=
    isAddLeftInvariant_eq_smul _ _
  have hvol_Ψ : (volume : Measure (EuclideanSpace ℝ ι)) = (J : ℝ≥0∞) • (μWV.map Ψ) := by
    have hΨ_comp : Ψ = (fun y ↦ c_shift + y) ∘ Φ := rfl
    calc (volume : Measure (EuclideanSpace ℝ ι))
        = ((volume : Measure (EuclideanSpace ℝ ι)).map (fun y ↦ c_shift + y)) :=
            (map_add_left_eq_self _ c_shift).symm
      _ = ((J : ℝ≥0∞) • (μWV.map Φ)).map (fun y ↦ c_shift + y) := by rw [hvol_Φ]
      _ = (J : ℝ≥0∞) • (μWV.map Ψ) := by
            rw [Measure.map_smul _ (measurable_const_add c_shift).aemeasurable,
              Measure.map_map (measurable_const_add c_shift) Φ.continuous.measurable, hΨ_comp]
  let K : Set V := {u | (u : EuclideanSpace ℝ ι) + d ∈ cellSubdiff f F}
  let q : EuclideanSpace ℝ ι := x_j - μ + S.toEuclideanLin d
  let h_fib : V → ℝ := fun u ↦ Real.exp (-⟪q, (u : EuclideanSpace ℝ ι)⟫_ℝ -
    ⟪(u : EuclideanSpace ℝ ι), S.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ / 2)
  have hfib_bounds := fiber_lintegral_pos_and_lt_top_of_eq hS hf hF hd q V hV_vs
  let I_fib : ℝ≥0∞ := ∫⁻ u in K, ENNReal.ofReal (h_fib u) ∂volume
  let c₀ : ℝ := (J : ℝ) * I_fib.toReal
  have hc₀_pos : 0 < c₀ :=
    mul_pos hJ_pos (ENNReal.toReal_pos hfib_bounds.1.ne' hfib_bounds.2.ne)
  have hc₀_ofReal : ENNReal.ofReal c₀ = (J : ℝ≥0∞) * I_fib := by
    rw [ENNReal.ofReal_mul hJ_pos.le, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal hfib_bounds.2.ne]
  refine ⟨c₀, hc₀_pos, fun {E} hE_meas hEF ↦ ?_⟩
  let E_W : Set W := {w | x_j + (w : EuclideanSpace ℝ ι) ∈ E}
  have hEW_meas : MeasurableSet E_W :=
    hE_meas.preimage (continuous_const.add continuous_subtype_val).measurable
  have hpre_eq : Ψ ⁻¹' ((TauCeti.variableMetricProx S⁻¹ f) ⁻¹' E) = E_W ×ˢ K := by
    rw [preimage_variableMetricProx_subset_cell hS hf hF hEF]
    ext ⟨w, u⟩; simp only [mem_preimage, mem_ofPred_eq, mem_prod, E_W, K]; constructor
    · rintro ⟨z, hzE, v, hv_cell, hΨ_eq⟩
      have hw_mem : z - x_j ∈ W := by
        simpa only [vsub_eq_sub] using
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F (hEF hzE))
            (subset_affineSpan ℝ F hx_j)
      have hu_mem : v - d ∈ V := by
        rw [hV_vs]; exact (sub_cellSubdiff_span_and_ball hf hF hd).1 ⟨v, hv_cell, rfl⟩
      have hΦ_eq : Φ (w, u) = Φ (⟨z - x_j, hw_mem⟩, ⟨v - d, hu_mem⟩) := by
        change (w : EuclideanSpace ℝ ι) + S.toEuclideanLin (u : EuclideanSpace ℝ ι) =
          (z - x_j) + S.toEuclideanLin (v - d)
        have h1 : (x_j + S.toEuclideanLin d) +
            ((w : EuclideanSpace ℝ ι) + S.toEuclideanLin (u : EuclideanSpace ℝ ι)) =
            z + S.toEuclideanLin v := hΨ_eq
        rw [map_sub]; exact eq_of_sub_eq_zero (by
          have := sub_eq_zero.mpr h1
          calc ((w : EuclideanSpace ℝ ι) + S.toEuclideanLin u) -
                ((z - x_j) + (S.toEuclideanLin v - S.toEuclideanLin d))
              = ((x_j + S.toEuclideanLin d) + (w + S.toEuclideanLin u)) -
                (z + S.toEuclideanLin v) := by abel
            _ = 0 := this)
      obtain ⟨hw_eq, hu_eq⟩ := Prod.mk.inj (Φ.injective hΦ_eq)
      have hw_val : (w : EuclideanSpace ℝ ι) = z - x_j := congrArg Subtype.val hw_eq
      have hu_val : (u : EuclideanSpace ℝ ι) = v - d := congrArg Subtype.val hu_eq
      exact ⟨by rwa [hw_val, add_sub_cancel], by rwa [hu_val, sub_add_cancel]⟩
    · rintro ⟨hwE, huK⟩
      refine ⟨x_j + (w : EuclideanSpace ℝ ι), hwE, (u : EuclideanSpace ℝ ι) + d, huK, ?_⟩
      change (x_j + S.toEuclideanLin d) + ((w : EuclideanSpace ℝ ι) + S.toEuclideanLin u) = _
      rw [map_add]; abel
  have hpdf_fact (w : W) (u : V) :
      TauCeti.Probability.multivariateGaussianPDFReal μ S (Ψ (w, u)) =
        TauCeti.Probability.multivariateGaussianPDFReal (μ - S.toEuclideanLin d) S
          (x_j + (w : EuclideanSpace ℝ ι)) * h_fib u := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [h_fib]
    rw [mul_assoc (_ * _) (Real.exp _) (Real.exp _), ← Real.exp_add]; congr 2
    let δ : EuclideanSpace ℝ ι := (x_j + (w : EuclideanSpace ℝ ι)) - (μ - S.toEuclideanLin d)
    have hΨ_sub : Ψ (w, u) - μ = δ + S.toEuclideanLin (u : EuclideanSpace ℝ ι) := by
      change (x_j + S.toEuclideanLin d) + ((w : EuclideanSpace ℝ ι) + S.toEuclideanLin u) - μ = _
      dsimp only [δ]; abel
    have hSinv_add : S⁻¹.toEuclideanLin (δ + S.toEuclideanLin u) =
        S⁻¹.toEuclideanLin δ + (u : EuclideanSpace ℝ ι) := by
      rw [map_add, ← Matrix.mul_toEuclideanLin_apply, inv_mul_posDef hS, one_toEuclideanLin]
    have hcross : ⟪S.toEuclideanLin (u : EuclideanSpace ℝ ι), S⁻¹.toEuclideanLin δ⟫_ℝ =
        ⟪δ, (u : EuclideanSpace ℝ ι)⟫_ℝ := by
      rw [inner_symm_posDef hS, ← Matrix.mul_toEuclideanLin_apply, mul_inv_posDef hS,
        one_toEuclideanLin, real_inner_comm]
    have horth_wu : ⟪(w : EuclideanSpace ℝ ι), (u : EuclideanSpace ℝ ι)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal W u.1).mp u.2 w.1 w.2
    have hδ_u : ⟪δ, (u : EuclideanSpace ℝ ι)⟫_ℝ = ⟪q, (u : EuclideanSpace ℝ ι)⟫_ℝ := by
      have hδ_eq : δ = q + (w : EuclideanSpace ℝ ι) := by dsimp [δ, q]; abel
      rw [hδ_eq, inner_add_left, horth_wu, add_zero]
    rw [hΨ_sub, hSinv_add, inner_add_left, inner_add_right, inner_add_right, hcross, hδ_u,
      real_inner_comm (S.toEuclideanLin u) u]
    dsimp only [δ]; ring
  let S_pre := (TauCeti.variableMetricProx S⁻¹ f) ⁻¹' E
  have hSpre_meas : MeasurableSet S_pre :=
    hE_meas.preimage (measurable_variableMetricProx hS.inv hf.inGamma0)
  let g_base : EuclideanSpace ℝ ι → ℝ :=
    TauCeti.Probability.multivariateGaussianPDFReal (μ - S.toEuclideanLin d) S
  have hg_meas : Measurable g_base :=
    TauCeti.Probability.measurable_multivariateGaussianPDFReal _ S
  have hemb_meas : Measurable (fun w : W ↦ x_j + (w : EuclideanSpace ℝ ι)) :=
    (continuous_const.add continuous_subtype_val).measurable
  have hgW_meas :
      Measurable (fun w : W ↦ ENNReal.ofReal (g_base (x_j + (w : EuclideanSpace ℝ ι)))) :=
    (hg_meas.comp hemb_meas).ennreal_ofReal
  have hfib_meas : Measurable (fun u : V ↦ ENNReal.ofReal (h_fib u)) := by fun_prop
  calc regularizedGaussian μ S f E
      = multivariateGaussian μ S S_pre := by
          rw [regularizedGaussian_def,
            Measure.map_apply (measurable_variableMetricProx hS.inv hf.inGamma0) hE_meas]
    _ = ∫⁻ x in S_pre, ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal μ S x) ∂volume := by
          rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
            withDensity_apply _ hSpre_meas, TauCeti.Probability.multivariateGaussianPDF_def]
    _ = (J : ℝ≥0∞) * ∫⁻ p in E_W ×ˢ K, ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal μ S (Ψ p)) ∂μWV := by
          rw [hvol_Ψ, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
          congr 1
          rw [← hpre_eq, Measure.restrict_map hΨ_meas hSpre_meas,
            lintegral_map (by fun_prop) hΨ_meas]
    _ = (J : ℝ≥0∞) * ((∫⁻ w in E_W,
          ENNReal.ofReal (g_base (x_j + (w : EuclideanSpace ℝ ι))) ∂volume) * I_fib) := by
          congr 1
          have hcongr : ∀ p : W × V,
              ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S (Ψ p)) =
                ENNReal.ofReal (g_base (x_j + (p.1 : EuclideanSpace ℝ ι))) *
                  ENNReal.ofReal (h_fib p.2) := fun ⟨w, u⟩ ↦ by
            rw [hpdf_fact w u, ENNReal.ofReal_mul
              (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ S _)]
          simp_rw [hcongr]
          rw [show μWV.restrict (E_W ×ˢ K) =
              ((volume : Measure W).restrict E_W).prod ((volume : Measure V).restrict K) from
            (Measure.prod_restrict E_W K).symm]
          exact lintegral_prod_mul hgW_meas.aemeasurable hfib_meas.aemeasurable
    _ = ∫⁻ w in E_W, ENNReal.ofReal (c₀ * g_base (x_j + (w : EuclideanSpace ℝ ι))) ∂volume := by
          rw [← mul_assoc, mul_comm (J : ℝ≥0∞), mul_assoc, ← hc₀_ofReal,
            mul_comm _ (ENNReal.ofReal c₀), ← lintegral_const_mul _ hgW_meas]
          refine setLIntegral_congr_fun hEW_meas fun w _ ↦ ?_
          rw [ENNReal.ofReal_mul hc₀_pos.le]
    _ = ∫⁻ z in E, ENNReal.ofReal (c₀ * g_base z)
          ∂affineVolume A_aff ⟨x_j, subset_affineSpan ℝ F hx_j⟩ := by
          have hcg_meas : Measurable (fun z ↦ ENNReal.ofReal (c₀ * g_base z)) :=
            (hg_meas.const_mul c₀).ennreal_ofReal
          rw [affineVolume_eq_map_add A_aff ⟨x_j, subset_affineSpan ℝ F hx_j⟩
            (subset_affineSpan ℝ F hx_j), Measure.restrict_map hemb_meas hE_meas,
            lintegral_map hcg_meas hemb_meas]
          rfl

end DirectSumAndFubini

/-! ### Positive cell mass and conditional density decomposition -/

section ConditionalDecomposition
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Strictly positive and finite cell mass.**
Under `S.PosDef` and `HasPolyhedralEpigraph f`, every cell `F ∈ polyhedralPartition f` has strictly
positive, finite probability under `regularizedGaussian μ S f`. -/
theorem regularizedGaussian_cell_pos (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    0 < regularizedGaussian μ S f F ∧ regularizedGaussian μ S f F ≠ ⊤ := by
  have : IsProbabilityMeasure (regularizedGaussian μ S f) :=
    isProbabilityMeasure_regularizedGaussian μ hS hf.inGamma0
  refine ⟨?_, measure_ne_top _ F⟩
  obtain ⟨x_j, hx_j⟩ := nonempty_of_mem_polyhedralPartition hF
  obtain ⟨d, hd, -⟩ := exists_active_grad_orthogonal_on_cell hf hF
  obtain ⟨c₀, hc₀_pos, hform⟩ :=
    exists_pos_regularizedGaussian_eq_setLIntegral_affineVolume μ hS hf hF hx_j hd
  have hF_meas := hf.measurableSet_of_mem_polyhedralPartition hF
  rw [hform hF_meas Subset.rfl]
  obtain ⟨U, hU_open, hFU⟩ := hf.exists_isOpen_inter_affineSpan_of_mem_polyhedralPartition hF
  let A := affineSpan ℝ F
  let W := A.direction
  have hx_j_U : x_j ∈ U := (hFU ▸ hx_j).1
  have hx_j_A : x_j ∈ A := subset_affineSpan ℝ F hx_j
  let U_W : Set W := {w | x_j + (w : EuclideanSpace ℝ ι) ∈ U}
  have hUW_open : IsOpen U_W := hU_open.preimage (continuous_const.add continuous_subtype_val)
  have h0_UW : (0 : W) ∈ U_W := by simpa [U_W] using hx_j_U
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hUW_open 0 h0_UW
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε_pos
  have hcb_UW : closedBall (0 : W) r ⊆ U_W :=
    (closedBall_subset_ball (half_lt_self hε_pos)).trans hball
  have hcb_pre : closedBall (0 : W) r ⊆ (fun w : W ↦ x_j + (w : EuclideanSpace ℝ ι)) ⁻¹' F :=
    fun w hw ↦ by
      rw [mem_preimage, hFU]; refine ⟨hcb_UW hw, ?_⟩
      rw [add_comm]
      exact SetLike.mem_coe.mpr (by
        simpa only [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction w.2 hx_j_A)
  let m' := μ - S.toEuclideanLin d
  let g : EuclideanSpace ℝ ι → ℝ := fun z ↦
    c₀ * TauCeti.Probability.multivariateGaussianPDFReal m' S z
  have hpdf_cont : Continuous (TauCeti.Probability.multivariateGaussianPDFReal m' S) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; fun_prop
  have hg_cont : Continuous (fun w : W ↦ g (x_j + (w : EuclideanSpace ℝ ι))) :=
    (continuous_const.mul hpdf_cont).comp (continuous_const.add continuous_subtype_val)
  obtain ⟨w_min, -, hw_min⟩ :=
    (isCompact_closedBall (0 : W) r).exists_isMinOn (nonempty_closedBall.mpr hr_pos.le)
      hg_cont.continuousOn
  have hg_min_pos : 0 < g (x_j + (w_min : EuclideanSpace ℝ ι)) :=
    mul_pos hc₀_pos (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos m' _)
  have hemb_meas : Measurable (fun w : W ↦ x_j + (w : EuclideanSpace ℝ ι)) :=
    (continuous_const.add continuous_subtype_val).measurable
  have hg_enn_meas : Measurable (fun z ↦ ENNReal.ofReal (g z)) :=
    (continuous_const.mul hpdf_cont).measurable.ennreal_ofReal
  rw [affineVolume_eq_map_add A ⟨x_j, hx_j_A⟩ hx_j_A,
    Measure.restrict_map hemb_meas hF_meas, lintegral_map hg_enn_meas hemb_meas]
  have hpos_ball : 0 < ENNReal.ofReal (g (x_j + (w_min : EuclideanSpace ℝ ι))) *
      volume (closedBall (0 : W) r) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hg_min_pos).ne'
      (measure_closedBall_pos volume (0 : W) hr_pos).ne'
  refine hpos_ball.trans_le ?_
  calc ENNReal.ofReal (g (x_j + (w_min : EuclideanSpace ℝ ι))) * volume (closedBall (0 : W) r)
      = ∫⁻ _ in closedBall (0 : W) r,
          ENNReal.ofReal (g (x_j + (w_min : EuclideanSpace ℝ ι))) ∂volume := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ w in closedBall (0 : W) r,
          ENNReal.ofReal (g (x_j + (w : EuclideanSpace ℝ ι))) ∂volume :=
          setLIntegral_mono' measurableSet_closedBall fun w hw ↦
            ENNReal.ofReal_le_ofReal (hw_min hw)
    _ ≤ ∫⁻ w in (fun w : W ↦ x_j + (w : EuclideanSpace ℝ ι)) ⁻¹' F,
          ENNReal.ofReal (g (x_j + (w : EuclideanSpace ℝ ι))) ∂volume :=
          lintegral_mono_set hcb_pre

/-- **Polyhedral Gaussian decomposition and conditional penalized density.**
Under `S.PosDef` and `HasPolyhedralEpigraph f`, for every cell `F ∈ polyhedralPartition f` there
exist an active subgradient `d ∈ cellSubdiff f F`, positive constants `c_gauss > 0` and
`c_pen > 0`, and a measurable density `piF : EuclideanSpace ℝ ι → ℝ` such that:
1. `cond (regularizedGaussian μ S f) F` equals `((affineVolume (affineSpan ℝ F) _).restrict F)`
   weighted by `ENNReal.ofReal ∘ piF`;
2. on `F`, `piF x = c_gauss * multivariateGaussianPDFReal (μ - S d) S x`;
3. on `F`, `piF x = c_pen * exp (-(1 / 2) * ‖x - μ‖_{S⁻¹} ^ 2 - (f x).toReal)`. -/
theorem exists_cond_density_proportional_gaussian_and_penalized
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    ∃ d ∈ cellSubdiff f F, ∃ c_gauss > 0, ∃ c_pen > 0,
      ∃ piF : EuclideanSpace ℝ ι → ℝ, Measurable piF ∧
        cond (regularizedGaussian μ S f) F =
          ((affineVolume (affineSpan ℝ F)
            ((nonempty_of_mem_polyhedralPartition hF).mono
              (subset_affineSpan ℝ F))).restrict F).withDensity
            (fun x ↦ ENNReal.ofReal (piF x)) ∧
        (∀ x ∈ F, piF x =
          c_gauss * TauCeti.Probability.multivariateGaussianPDFReal (μ - S.toEuclideanLin d) S x) ∧
        (∀ x ∈ F, piF x = c_pen *
          Real.exp (-(1 / 2 : ℝ) * Matrix.weightedNorm S⁻¹ (x - μ) ^ 2 - (f x).toReal)) := by
  obtain ⟨x_j, hx_j⟩ := nonempty_of_mem_polyhedralPartition hF
  obtain ⟨d, hd, b₀, hf_aff, -, -⟩ := exists_active_grad_orthogonal_on_cell hf hF
  obtain ⟨c₀, hc₀_pos, hform⟩ :=
    exists_pos_regularizedGaussian_eq_setLIntegral_affineVolume μ hS hf hF hx_j hd
  obtain ⟨hF_pos, hF_fin⟩ := regularizedGaussian_cell_pos μ hS hf hF
  have hF_meas := hf.measurableSet_of_mem_polyhedralPartition hF
  let p_F : ℝ := (regularizedGaussian μ S f F).toReal
  have hp_pos : 0 < p_F := ENNReal.toReal_pos hF_pos.ne' hF_fin
  have hp_inv : (regularizedGaussian μ S f F)⁻¹ = ENNReal.ofReal p_F⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_toReal hF_fin]
  let c_gauss : ℝ := p_F⁻¹ * c₀
  have hc_gauss_pos : 0 < c_gauss := mul_pos (inv_pos.mpr hp_pos) hc₀_pos
  let Z_S : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hZS_pos : 0 < Z_S :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS.det_pos _)
  let c_pen : ℝ :=
    c_gauss * Z_S * Real.exp (b₀ + ⟪d, μ⟫_ℝ - ⟪S.toEuclideanLin d, d⟫_ℝ / 2)
  have hc_pen_pos : 0 < c_pen :=
    mul_pos (mul_pos hc_gauss_pos hZS_pos) (Real.exp_pos _)
  let π_F : EuclideanSpace ℝ ι → ℝ := fun x ↦
    c_gauss * TauCeti.Probability.multivariateGaussianPDFReal (μ - S.toEuclideanLin d) S x
  have hπ_meas : Measurable π_F :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ S).const_mul c_gauss
  have hcond_eq : cond (regularizedGaussian μ S f) F =
      ((affineVolume (affineSpan ℝ F)
        ((nonempty_of_mem_polyhedralPartition hF).mono
          (subset_affineSpan ℝ F))).restrict F).withDensity
        (fun x ↦ ENNReal.ofReal (π_F x)) := by
    ext B hB
    have hg0_meas : Measurable (fun z ↦ ENNReal.ofReal
        (c₀ * TauCeti.Probability.multivariateGaussianPDFReal (μ - S.toEuclideanLin d) S z)) :=
      ((TauCeti.Probability.measurable_multivariateGaussianPDFReal _ S).const_mul c₀).ennreal_ofReal
    rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply hB, smul_eq_mul, hp_inv,
      hform (hB.inter hF_meas) inter_subset_right, withDensity_apply _ hB,
      Measure.restrict_restrict hB, ← lintegral_const_mul _ hg0_meas]
    refine setLIntegral_congr_fun (hB.inter hF_meas) fun x _ ↦ ?_
    dsimp only [π_F, c_gauss]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le), mul_assoc]
  refine ⟨d, hd, c_gauss, hc_gauss_pos, c_pen, hc_pen_pos, π_F, hπ_meas, hcond_eq,
    fun _ _ ↦ rfl, fun x hxF ↦ ?_⟩
  have hfx_toReal : (f x).toReal = ⟪d, x⟫_ℝ + b₀ := by
    rw [hf_aff x hxF, EReal.toReal_coe]
  dsimp only [π_F, c_pen, Z_S]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [mul_assoc (c_gauss * _) (Real.exp _) (Real.exp _), ← Real.exp_add, ← mul_assoc]
  congr 2
  have hsplit : x - (μ - S.toEuclideanLin d) = (x - μ) + S.toEuclideanLin d := by abel
  have hSinv : S⁻¹.toEuclideanLin ((x - μ) + S.toEuclideanLin d) =
      S⁻¹.toEuclideanLin (x - μ) + d := by
    rw [map_add, ← Matrix.mul_toEuclideanLin_apply, inv_mul_posDef hS, one_toEuclideanLin]
  have hcross : ⟪S.toEuclideanLin d, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ = ⟪d, x - μ⟫_ℝ := by
    rw [inner_symm_posDef hS, ← Matrix.mul_toEuclideanLin_apply, mul_inv_posDef hS,
      one_toEuclideanLin, real_inner_comm]
  have hw_sq : ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ =
      Matrix.weightedNorm S⁻¹ (x - μ) ^ 2 :=
    (Matrix.weightedNorm_sq_of_posSemidef hS.inv.posSemidef (x - μ)).symm
  rw [hsplit, hSinv, inner_add_left, inner_add_right, inner_add_right, hcross, hw_sq,
    real_inner_comm d (x - μ), inner_sub_right, hfx_toReal]
  ring

/-- **Conditional distribution of a regularized Gaussian on a polyhedral cell
(`withDensity` form).** Under `S.PosDef` and `HasPolyhedralEpigraph f`, for every cell
`F ∈ polyhedralPartition f` there exist `d ∈ cellSubdiff f F` and `c_gauss > 0` such that
`cond (regularizedGaussian μ S f) F` has density
`x ↦ c_gauss * multivariateGaussianPDFReal (μ - S d) S x` against `affineVolume` restricted to `F`.
-/
theorem cond_regularizedGaussian_eq_withDensity
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    ∃ d ∈ cellSubdiff f F, ∃ c_gauss > 0,
      cond (regularizedGaussian μ S f) F =
        ((affineVolume (affineSpan ℝ F)
          ((nonempty_of_mem_polyhedralPartition hF).mono
            (subset_affineSpan ℝ F))).restrict F).withDensity
          (fun x ↦ ENNReal.ofReal
            (c_gauss * TauCeti.Probability.multivariateGaussianPDFReal
              (μ - S.toEuclideanLin d) S x)) := by
  obtain ⟨d, hd, c_gauss, hc_gauss, _, _, π_F, -, hcond, hπ_gauss, -⟩ :=
    exists_cond_density_proportional_gaussian_and_penalized μ hS hf hF
  refine ⟨d, hd, c_gauss, hc_gauss, hcond.trans (withDensity_congr_ae ?_)⟩
  filter_upwards [ae_restrict_mem (hf.measurableSet_of_mem_polyhedralPartition hF)] with x hx
  rw [hπ_gauss x hx]

end ConditionalDecomposition

end Papers.arxiv_2302_07012
