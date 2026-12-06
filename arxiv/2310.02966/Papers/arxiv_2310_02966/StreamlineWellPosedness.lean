/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Teresa Chiri, Kenneth D Czuprynski,
   Ludmil T Zikatanov, "Weakly coupled systems of eikonal equations in path-planning problems"
   (arXiv metadata title: "Weakly coupled systems of eikonal equations for autonomous vehicles"),
   arXiv:2310.02966v2, https://arxiv.org/abs/2310.02966v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02966.StreamlineDiffusion
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Green Integration by Parts and Well-Posedness of the Coupled Streamline Diffusion System

This module proves the $P_1$ finite element Green integration-by-parts identities and discrete
well-posedness results for the coupled streamline diffusion formulation of Subsection IV-A of
`arXiv:2310.02966v2`:

1. **Elementwise $P_1$ properties and Green integration by parts**: `p1_grad_const_on_interior`,
   `p1_hessian_eq_zero_on_interior`, `green_viscous_streamline_ibp_element`,
   `green_viscous_streamline_ibp`, and `green_viscous_streamline_ibp_of_const_dir`.
2. **Monolithic coupled weak form**: `coupledStreamlineForm` ($\mathcal{B}$) and
   `coupledStreamlineRHS` ($\mathcal{L}$), together with `coupledStreamlineWeakForm_iff` proving
   equivalence with the two-equation system (Eq. (17)).
3. **Coercivity and unique solvability**: `coupledStreamlineForm_diag_eq`,
   `coupledStreamlineForm_coercive`, `existsUnique_coupledStreamlineSolution` on homogeneous
   subspaces $(V_{\Gamma_1; h}, V_{\Gamma_2; h})$, and
   `existsUnique_coupledStreamlineSolution_affine` on inhomogeneous Dirichlet affine trial spaces
   $(V_{\Gamma_1}(h), V_{\Gamma_2}(h))$.

## Main declarations

* `Papers.arxiv_2310_02966.p1_grad_const_on_interior`,
  `Papers.arxiv_2310_02966.p1_hessian_eq_zero_on_interior`.
* `Papers.arxiv_2310_02966.green_viscous_streamline_ibp_element`,
  `Papers.arxiv_2310_02966.green_viscous_streamline_ibp`,
  `Papers.arxiv_2310_02966.green_viscous_streamline_ibp_of_const_dir`.
* `Papers.arxiv_2310_02966.coupledStreamlineForm`,
  `Papers.arxiv_2310_02966.coupledStreamlineRHS`,
  `Papers.arxiv_2310_02966.coupledStreamlineWeakForm_iff`,
  `Papers.arxiv_2310_02966.coupledStreamlineForm_diag_eq`,
  `Papers.arxiv_2310_02966.coupledStreamlineForm_coercive`,
  `Papers.arxiv_2310_02966.existsUnique_coupledStreamlineSolution`,
  `Papers.arxiv_2310_02966.existsUnique_coupledStreamlineSolution_affine`.

## Source correspondence

Corresponds to Subsection IV-A (Eqs. (15)–(17)) of `arXiv:2310.02966v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02966

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace

/-! ### 1. Elementwise $P_1$ Gradient Constancy and Green Integration by Parts -/

section GreenIBP

private lemma exists_bound_scalarVal' {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Euc2, ‖v x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn v.continuousOn_closure
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ closure Ω
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [v.apply_eq_zero_of_notMem_closure hx, norm_zero]
    exact le_max_right _ _

private lemma exists_bound_scalarGrad' {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Euc2, ‖v.grad x‖ ≤ M := by
  have hbound : ∀ T : {S // S ∈ mesh}, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ T.1.closedInterior,
        ‖gradient (FiniteElement.localPolyRep T.2
          (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x‖ ≤ M := by
    intro T
    have hcont : Continuous (gradient (FiniteElement.localPolyRep T.2
        (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ)) :=
      (InnerProductSpace.toDual ℝ Euc2).symm.continuous.comp
        (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (FiniteElement.localPolyRep T.2
            (FiniteElement.ConformingFE.toSubmoduleLM v)).2).2
    obtain ⟨M, hM⟩ := (FiniteElement.isCompact_closedInterior T.1).exists_bound_of_continuousOn
      hcont.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩
  choose M hM_nn hM using hbound
  refine ⟨∑ T ∈ mesh.attach, M T, Finset.sum_nonneg fun T _ ↦ hM_nn T, fun x ↦ ?_⟩
  have hgrad_def : v.grad x = ∑ T ∈ mesh.attach,
      (interior T.1.closedInterior).indicator
        (gradient (FiniteElement.localPolyRep T.2
          (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ)) x := rfl
  rw [hgrad_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
  by_cases hx : x ∈ interior T.1.closedInterior
  · rw [Set.indicator_of_mem hx]
    exact hM T x (interior_subset hx)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact hM_nn T

private lemma aestronglyMeasurable_scalarGrad' {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    AEStronglyMeasurable v.grad (volume.restrict Ω) :=
  (FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM v)).aestronglyMeasurable

private lemma continuous_streamlineNu' : Continuous (fun z : Euc2 ↦ streamlineNu z) :=
  ((continuous_norm.pow 2).add continuous_const).rpow_const fun z ↦
    Or.inl (by simp only [Pi.add_apply, Pi.pow_apply]; positivity)

private lemma abs_streamlineNu_mul_inner_le' (β g : Euc2) :
    |streamlineNu β * ⟪β, g⟫_ℝ| ≤ ‖g‖ := by
  rw [abs_mul, abs_of_pos (streamlineNu_pos β)]
  calc streamlineNu β * |⟪β, g⟫_ℝ|
      ≤ streamlineNu β * (‖β‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (streamlineNu_pos β).le
    _ = (‖β‖ * streamlineNu β) * ‖g‖ := by ring
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (norm_mul_streamlineNu_le_one β) (norm_nonneg _)
    _ = ‖g‖ := one_mul _

private lemma integrableOn_mul_streamlineTest' {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    {β : Euc2 → Euc2} (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    {g : Euc2 → ℝ} (hg : IntegrableOn g Ω volume)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    IntegrableOn (fun x ↦ g x * streamlineTest hmesh h θ β v x) Ω volume := by
  obtain ⟨Mv, hMv_nn, hMv⟩ := exists_bound_scalarVal' hmesh v
  obtain ⟨Mg, hMg_nn, hMg⟩ := exists_bound_scalarGrad' hmesh v
  have hv_aes : AEStronglyMeasurable (v : Euc2 → ℝ) (volume.restrict Ω) :=
    (v.continuousOn_closure.mono subset_closure).aestronglyMeasurable hmesh.isOpen.measurableSet
  have hst_aes : AEStronglyMeasurable (streamlineTest hmesh h θ β v) (volume.restrict Ω) :=
    hv_aes.add <| (aestronglyMeasurable_const.mul
      (continuous_streamlineNu'.comp_aestronglyMeasurable hβ)).mul
      (hβ.inner (aestronglyMeasurable_scalarGrad' hmesh v))
  refine (hg.norm.const_mul (Mv + |θ * h| * Mg)).mono
    (hg.aestronglyMeasurable.mul hst_aes) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_abs,
    abs_of_nonneg (add_nonneg hMv_nn (mul_nonneg (abs_nonneg _) hMg_nn)),
    mul_comm (Mv + _), streamlineTest_def]
  have hterm : |θ * h * streamlineNu (β x) * ⟪β x, v.grad x⟫_ℝ| ≤ |θ * h| * Mg := by
    rw [mul_assoc (θ * h), abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_streamlineNu_mul_inner_le' (β x) (v.grad x)).trans (hMg x)) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (Real.norm_eq_abs (v x) ▸ hMv x) hterm))
    (abs_nonneg (g x))

private lemma continuous_grad_localPolyRep' {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q}
    {T : Affine.Simplex ℝ Euc2 2} (hT : T ∈ mesh)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    Continuous (∇ (FiniteElement.localPolyRep hT
      (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ)) :=
  (InnerProductSpace.toDual ℝ Euc2).symm.continuous.comp
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM v)).2).2

private lemma gradient_polyFun_one_const {p : Euc2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Euc2 1) :
    ∃ g : Euc2, ∀ x : Euc2, ∇ p x = g := by
  obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  rw [MvPolynomial.mem_restrictTotalDegree] at hr
  set c₀ : ℝ := r.coeff 0
  set c₁ : ℝ := r.coeff (Finsupp.single 0 1)
  set c₂ : ℝ := r.coeff (Finsupp.single 1 1)
  have h01 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) ≠ Finsupp.single 1 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hr_eq : r = MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 0 +
      MvPolynomial.C c₂ * MvPolynomial.X 1 := by
    ext s
    by_cases hs0 : s = 0
    · subst hs0; simp [AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, c₀]
    · by_cases hs1 : s = Finsupp.single 0 1
      · subst hs1; simp [AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X, c₁, Ne.symm hs0, h01.symm]
      · by_cases hs2 : s = Finsupp.single 1 1
        · subst hs2
          simp [AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_X, c₂, Ne.symm hs0, h01]
        · have hdeg : 1 < s.degree := by
            rw [Finsupp.degree_apply,
              Finset.sum_subset (Finset.subset_univ s.support)
                (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
              Fin.sum_univ_two]
            by_contra! hle
            have hcases : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by
              omega
            rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact hs0 (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, h1])
            · exact hs1 (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, h1])
            · exact hs2 (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, h1])
          rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hr hdeg)]
          simp [AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_X, Ne.symm hs0, Ne.symm hs1, Ne.symm hs2]
  let g : Euc2 := WithLp.toLp 2 ![c₁, c₂]
  refine ⟨g, fun x ↦ ?_⟩
  have hp_eq : p = fun y : Euc2 ↦ c₀ + ⟪g, y⟫_ℝ := by
    ext y; rw [hpr y, hr_eq]
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hfd : HasFDerivAt p (innerSL ℝ g) x := by
    convert (hasFDerivAt_const c₀ x).add (innerSL ℝ g).hasFDerivAt using 1
    · exact hp_eq
    · exact (zero_add _).symm
  rw [gradient, hfd.fderiv]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- For any conforming $P_1$ finite element function `v` and mesh simplex `T ∈ mesh`, the
piecewise gradient `v.grad` is constant on `interior T.closedInterior`. -/
theorem p1_grad_const_on_interior {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (v : FiniteElement.ConformingScalarFE hmesh 1)
    {T : Affine.Simplex ℝ Euc2 2} (hT : T ∈ mesh) :
    ∃ g : Euc2, ∀ x ∈ interior T.closedInterior, v.grad x = g := by
  obtain ⟨g, hg⟩ := gradient_polyFun_one_const
    (FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM v)).2
  refine ⟨g, fun x hx ↦ ?_⟩
  change FiniteElement.piecewiseGrad (FiniteElement.ConformingFE.toSubmoduleLM v) x = g
  rw [hmesh.piecewiseGrad_eq_of_mem_interior hT _ hx]
  exact hg x

/-- For any conforming $P_1$ finite element function `v` and mesh simplex `T ∈ mesh`, the
elementwise Hessian `fderiv ℝ v.grad x` vanishes identically on `interior T.closedInterior`. -/
theorem p1_hessian_eq_zero_on_interior {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (v : FiniteElement.ConformingScalarFE hmesh 1)
    {T : Affine.Simplex ℝ Euc2 2} (hT : T ∈ mesh)
    {x : Euc2} (hx : x ∈ interior T.closedInterior) :
    fderiv ℝ v.grad x = 0 := by
  obtain ⟨g, hg⟩ := p1_grad_const_on_interior hmesh v hT
  have hev : v.grad =ᶠ[𝓝 x] fun _ : Euc2 ↦ g :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) hg
  rw [hev.fderiv_eq, fderiv_const_apply]

private lemma setIntegral_simplex_green_first (T : Affine.Simplex ℝ Euc2 2)
    {u w : Euc2 → ℝ} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w) :
    ∫ x in interior T.closedInterior, (w x * Δ u x + ⟪∇ u x, ∇ w x⟫_ℝ) =
      ∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
        w x * ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ ∂μHE[1] := by
  rw [FiniteElement.interior_closedInterior_eq_openPolyhedron,
    TauCeti.setIntegral_openPolyhedron_green_first (FiniteElement.norm_simplexOutwardNormal T)
      (FiniteElement.pairwise_ne_simplexOutwardNormal T) (FiniteElement.simplexFacetThreshold T)
      (FiniteElement.interior_closedInterior_eq_openPolyhedron T ▸
        FiniteElement.isBounded_interior_closedInterior T) hu hw]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← FiniteElement.simplexFace_eq_polyhedronFacet, finrank_euclideanSpace_fin]

private lemma contDiff_inner_euc2 {f g : Euc2 → Euc2} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun y ↦ ⟪f y, g y⟫_ℝ) := by
  have h0 : ContDiff ℝ 1 fun y ↦ (f y).ofLp 0 * (g y).ofLp 0 :=
    ((EuclideanSpace.proj (0 : Fin 2) : Euc2 →L[ℝ] ℝ).contDiff.of_le le_top |>.comp hf).mul
      ((EuclideanSpace.proj (0 : Fin 2) : Euc2 →L[ℝ] ℝ).contDiff.of_le le_top |>.comp hg)
  have h1 : ContDiff ℝ 1 fun y ↦ (f y).ofLp 1 * (g y).ofLp 1 :=
    ((EuclideanSpace.proj (1 : Fin 2) : Euc2 →L[ℝ] ℝ).contDiff.of_le le_top |>.comp hf).mul
      ((EuclideanSpace.proj (1 : Fin 2) : Euc2 →L[ℝ] ℝ).contDiff.of_le le_top |>.comp hg)
  rw [show (fun y ↦ ⟪f y, g y⟫_ℝ) =
      (fun y ↦ (f y).ofLp 0 * (g y).ofLp 0) + (fun y ↦ (f y).ofLp 1 * (g y).ofLp 1) from
    funext fun y ↦ by
      simp only [Pi.add_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two]; ring]
  exact h0.add h1

private lemma contDiff_streamlineNu_comp {β : Euc2 → Euc2} (hβ : ContDiff ℝ 1 β) :
    ContDiff ℝ 1 (fun y : Euc2 ↦ streamlineNu (β y)) := by
  have h1 : ContDiff ℝ 1 (fun y : Euc2 ↦ ⟪β y, β y⟫_ℝ + 1) :=
    (contDiff_inner_euc2 hβ hβ).add contDiff_const
  rw [show (fun y : Euc2 ↦ streamlineNu (β y)) = fun y ↦ (⟪β y, β y⟫_ℝ + 1) ^ (-(1 / 2 : ℝ)) from
    funext fun y ↦ by rw [streamlineNu_def, real_inner_self_eq_norm_sq]]
  refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
  exact (Real.contDiffAt_rpow_const
    (Or.inl (by linarith [real_inner_self_nonneg (x := β y)]))).comp y h1.contDiffAt

private lemma continuous_laplacian_of_contDiff {u : Euc2 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (Δ u) := by
  let b : OrthonormalBasis (Fin 2) ℝ Euc2 :=
    (stdOrthonormalBasis ℝ Euc2).reindex (finCongr finrank_euclideanSpace_fin)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  simp only [Fin.sum_univ_two]
  have h0 : Continuous fun x ↦ iteratedFDeriv ℝ 2 u x ![b 0, b 0] :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc2) ℝ ![b 0, b 0]).continuous.comp
      (hu.continuous_iteratedFDeriv le_rfl)
  have h1 : Continuous fun x ↦ iteratedFDeriv ℝ 2 u x ![b 1, b 1] :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc2) ℝ ![b 1, b 1]).continuous.comp
      (hu.continuous_iteratedFDeriv le_rfl)
  exact h0.add h1

private lemma continuous_gradient_of_contDiff {u : Euc2 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (∇ u) :=
  (InnerProductSpace.toDual ℝ Euc2).symm.continuous.comp (hu.continuous_fderiv (by norm_num))

private lemma continuous_sum_euc2 {ι : Type*} (s : Finset ι) (f : ι → Euc2 → Euc2)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_simplexFace_of_continuousOn (T : Affine.Simplex ℝ Euc2 2) (i : Fin 3)
    {g : Euc2 → ℝ} (hg : ContinuousOn g (FiniteElement.simplexFace T i)) :
    IntegrableOn g (FiniteElement.simplexFace T i) μHE[1] := by
  have _ : IsFiniteMeasure ((μHE[1]).restrict (FiniteElement.simplexFace T i)) :=
    ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  obtain ⟨M, hM⟩ := (FiniteElement.isCompact_simplexFace T i).exists_bound_of_continuousOn hg
  exact (memLp_top_of_bound (hg.aestronglyMeasurable_of_subset_isCompact
    (FiniteElement.isCompact_simplexFace T i) (FiniteElement.measurableSet_simplexFace T i)
    Subset.rfl) M ((ae_restrict_iff' (FiniteElement.measurableSet_simplexFace T i)).mpr
      (.of_forall hM))).integrable le_top

/-- Elementwise Green integration-by-parts identity for `-ε Δu` tested against
`streamlineTest hmesh h θ β v` on a single simplex `T ∈ mesh`. -/
theorem green_viscous_streamline_ibp_element {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    {β : Euc2 → Euc2} (hβ : ContDiff ℝ 1 β) {u : Euc2 → ℝ} (hu : ContDiff ℝ 2 u)
    (v : FiniteElement.ConformingScalarFE hmesh 1)
    {T : Affine.Simplex ℝ Euc2 2} (hT : T ∈ mesh) :
    -eps * (∫ x in interior T.closedInterior, Δ u x * streamlineTest hmesh h θ β v x) =
      eps * (∫ x in interior T.closedInterior, ⟪∇ u x, v.grad x⟫_ℝ) +
      eps * (∫ x in interior T.closedInterior,
        ⟪∇ u x, ∇ (fun y ↦ θ * h * streamlineNu (β y) *
          ⟪β y, ∇ (FiniteElement.localPolyRep hT
            (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) y⟫_ℝ) x⟫_ℝ) -
      eps * ∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
        (v x + θ * h * streamlineNu (β x) *
          ⟪β x, ∇ (FiniteElement.localPolyRep hT
            (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x⟫_ℝ) *
        ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ ∂μHE[1] := by
  let pT : Euc2 → ℝ :=
    FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM v)
  obtain ⟨gT, hgT⟩ := gradient_polyFun_one_const
    (FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM v)).2
  let ψT : Euc2 → ℝ := fun y ↦ θ * h * streamlineNu (β y) * ⟪β y, gT⟫_ℝ
  have hψT_eq : ψT = fun y ↦ θ * h * streamlineNu (β y) * ⟪β y, ∇ pT y⟫_ℝ := by
    ext y; rw [hgT y]
  have hpT_c1 : ContDiff ℝ 1 pT :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule
      (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM v)).2).contDiff.of_le le_top
  have hψT_c1 : ContDiff ℝ 1 ψT :=
    (contDiff_const.mul (contDiff_streamlineNu_comp hβ)).mul
      (contDiff_inner_euc2 hβ contDiff_const)
  have hgreen := setIntegral_simplex_green_first T hu (hpT_c1.add hψT_c1)
  have hcp := FiniteElement.isCompact_closedInterior T
  have hgu := continuous_gradient_of_contDiff hu
  have hgψ : Continuous (∇ ψT) :=
    (InnerProductSpace.toDual ℝ Euc2).symm.continuous.comp (hψT_c1.continuous_fderiv one_ne_zero)
  have hint_w : IntegrableOn (fun x ↦ (pT x + ψT x) * Δ u x) (interior T.closedInterior) volume :=
    ((hpT_c1.add hψT_c1).continuous.mul (continuous_laplacian_of_contDiff hu)).continuousOn
      |>.integrableOn_compact hcp |>.mono_set interior_subset
  have hint_gp : IntegrableOn (fun x ↦ ⟪∇ u x, gT⟫_ℝ) (interior T.closedInterior) volume :=
    (hgu.inner continuous_const).continuousOn.integrableOn_compact hcp |>.mono_set interior_subset
  have hint_gψ : IntegrableOn (fun x ↦ ⟪∇ u x, ∇ ψT x⟫_ℝ) (interior T.closedInterior) volume :=
    (hgu.inner hgψ).continuousOn.integrableOn_compact hcp |>.mono_set interior_subset
  have hgrad_split : (fun x ↦ ⟪∇ u x, ∇ (fun y ↦ pT y + ψT y) x⟫_ℝ) =
      fun x ↦ ⟪∇ u x, gT⟫_ℝ + ⟪∇ u x, ∇ ψT x⟫_ℝ := by
    ext x
    rw [show (fun y ↦ pT y + ψT y) = pT + ψT from rfl,
      TauCeti.gradient_add (hpT_c1.differentiable one_ne_zero x)
      (hψT_c1.differentiable one_ne_zero x), hgT x, inner_add_right]
  simp only at hgreen
  rw [integral_add hint_w (hgrad_split ▸ hint_gp.add hint_gψ), hgrad_split,
    integral_add hint_gp hint_gψ] at hgreen
  have hw_congr : (∫ x in interior T.closedInterior, (pT x + ψT x) * Δ u x) =
      ∫ x in interior T.closedInterior, Δ u x * streamlineTest hmesh h θ β v x :=
    setIntegral_congr_fun measurableSet_interior fun x hx ↦ by
      have hvg : v.grad x = gT := by
        change FiniteElement.piecewiseGrad (FiniteElement.ConformingFE.toSubmoduleLM v) x = gT
        rw [hmesh.piecewiseGrad_eq_of_mem_interior hT _ hx, hgT x]
      have hpT_val : pT x = v x :=
        (FiniteElement.eqOn_localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM v)
          (interior_subset hx)).symm
      simp only [ψT, hpT_val, hvg, streamlineTest_def]; ring
  have hgp_congr : (∫ x in interior T.closedInterior, ⟪∇ u x, gT⟫_ℝ) =
      ∫ x in interior T.closedInterior, ⟪∇ u x, v.grad x⟫_ℝ :=
    setIntegral_congr_fun measurableSet_interior fun x hx ↦ by
      have hvg : v.grad x = gT := by
        change FiniteElement.piecewiseGrad (FiniteElement.ConformingFE.toSubmoduleLM v) x = gT
        rw [hmesh.piecewiseGrad_eq_of_mem_interior hT _ hx, hgT x]
      rw [hvg]
  have hsurf : (∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
        (pT x + ψT x) * ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ ∂μHE[1]) =
      ∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
        (v x + θ * h * streamlineNu (β x) * ⟪β x, ∇ pT x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ ∂μHE[1] :=
    Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun
      (FiniteElement.measurableSet_simplexFace T i) fun x hx ↦ by
      have hpT_val : pT x = v x :=
        (FiniteElement.eqOn_localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM v) hx.1).symm
      rw [hpT_val, hψT_eq]
  rw [hw_congr, hgp_congr, hsurf, hψT_eq] at hgreen
  dsimp only [pT] at hgreen
  calc -eps * (∫ x in interior T.closedInterior, Δ u x * streamlineTest hmesh h θ β v x)
      = -eps * ((∫ x in interior T.closedInterior, Δ u x * streamlineTest hmesh h θ β v x) +
          ((∫ x in interior T.closedInterior, ⟪∇ u x, v.grad x⟫_ℝ) +
            ∫ x in interior T.closedInterior,
              ⟪∇ u x, ∇ (fun y ↦ θ * h * streamlineNu (β y) *
                ⟪β y, ∇ (FiniteElement.localPolyRep hT
                  (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) y⟫_ℝ) x⟫_ℝ)) +
        eps * (∫ x in interior T.closedInterior, ⟪∇ u x, v.grad x⟫_ℝ) +
        eps * (∫ x in interior T.closedInterior,
          ⟪∇ u x, ∇ (fun y ↦ θ * h * streamlineNu (β y) *
            ⟪β y, ∇ (FiniteElement.localPolyRep hT
              (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) y⟫_ℝ) x⟫_ℝ) := by ring
    _ = -eps * (∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
          (v x + θ * h * streamlineNu (β x) *
            ⟪β x, ∇ (FiniteElement.localPolyRep hT
              (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ ∂μHE[1]) +
        eps * (∫ x in interior T.closedInterior, ⟪∇ u x, v.grad x⟫_ℝ) +
        eps * (∫ x in interior T.closedInterior,
          ⟪∇ u x, ∇ (fun y ↦ θ * h * streamlineNu (β y) *
            ⟪β y, ∇ (FiniteElement.localPolyRep hT
              (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) y⟫_ℝ) x⟫_ℝ) := by
        rw [hgreen]
    _ = _ := by ring

/-- **Global Green integration-by-parts identity** for `-ε Δu` tested against
`streamlineTest hmesh h θ β v` on a conforming mesh `Ω`, cancelling interior-facet normal fluxes
of `v ∇u` via `FiniteElement.IsConformingMesh.sum_interiorMeshFacets_inner_normal_eq_zero`. -/
theorem green_viscous_streamline_ibp {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    {β : Euc2 → Euc2} (hβ : ContDiff ℝ 1 β) {u : Euc2 → ℝ} (hu : ContDiff ℝ 2 u)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    -eps * (∫ x in Ω, Δ u x * streamlineTest hmesh h θ β v x) =
      eps * (∫ x in Ω, ⟪∇ u x, v.grad x⟫_ℝ) +
      eps * ∑ T ∈ mesh.attach, (∫ x in interior T.1.closedInterior,
        ⟪∇ u x, ∇ (fun y ↦ θ * h * streamlineNu (β y) *
          ⟪β y, ∇ (FiniteElement.localPolyRep T.2
            (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) y⟫_ℝ) x⟫_ℝ) -
      eps * ∑ b ∈ (FiniteElement.boundaryMeshFacets Ω mesh).attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (v x + θ * h * streamlineNu (β x) *
            ⟪β x, ∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp b.2).1
              (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal b.1.1 b.1.2⟫_ℝ ∂μHE[1] -
      eps * ∑ b ∈ (FiniteElement.interiorMeshFacets Ω mesh).attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (θ * h * streamlineNu (β x) *
            ⟪β x, ∇ (FiniteElement.localPolyRep (FiniteElement.mem_interiorMeshFacets_iff.mp b.2).1
              (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal b.1.1 b.1.2⟫_ℝ ∂μHE[1] := by
  classical
  have hgu := continuous_gradient_of_contDiff hu
  have hint_lhs : IntegrableOn (fun x ↦ Δ u x * streamlineTest hmesh h θ β v x) Ω volume :=
    integrableOn_mul_streamlineTest' hmesh h θ hβ.continuous.aestronglyMeasurable
      ((continuous_laplacian_of_contDiff hu).continuousOn.integrableOn_compact
        hmesh.isCompact_closure |>.mono_set subset_closure) v
  have hint_grad : IntegrableOn (fun x ↦ ⟪∇ u x, v.grad x⟫_ℝ) Ω volume := by
    obtain ⟨Mgu, hMgu⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn hgu.continuousOn
    obtain ⟨Mgv, hMgv_nn, hMgv⟩ := exists_bound_scalarGrad' hmesh v
    have hvol : IntegrableOn (fun _ : Euc2 ↦ (1 : ℝ)) Ω volume :=
      continuousOn_const.integrableOn_compact hmesh.isCompact_closure |>.mono_set subset_closure
    refine (hvol.const_mul (max Mgu 0 * Mgv)).mono
      (hgu.aestronglyMeasurable.inner (aestronglyMeasurable_scalarGrad' hmesh v))
      ((ae_restrict_iff' hmesh.isOpen.measurableSet).mpr (.of_forall fun x hx ↦ ?_))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
      abs_of_nonneg (mul_nonneg (le_max_right _ _) hMgv_nn)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hMgu x (subset_closure hx)).trans
      (le_max_left _ _)) (hMgv x) (norm_nonneg _) (le_max_right _ _))
  have hvol_lhs : (∫ x in Ω, Δ u x * streamlineTest hmesh h θ β v x) =
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        Δ u x * streamlineTest hmesh h θ β v x := by
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_lhs, ← Finset.sum_attach mesh]
    exact Finset.sum_congr rfl fun T _ ↦
      setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T.1).symm
  have hvol_grad : (∫ x in Ω, ⟪∇ u x, v.grad x⟫_ℝ) =
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior, ⟪∇ u x, v.grad x⟫_ℝ := by
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_grad, ← Finset.sum_attach mesh]
    exact Finset.sum_congr rfl fun T _ ↦
      setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T.1).symm
  let gradOn : Affine.Simplex ℝ Euc2 2 → Euc2 → Euc2 := fun T x ↦
    ∑ S ∈ mesh.attach, if S.1 = T then
      ∇ (FiniteElement.localPolyRep S.2
        (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x else 0
  have hgradOn_eq : ∀ {T : Affine.Simplex ℝ Euc2 2} (hT : T ∈ mesh) (x : Euc2),
      gradOn T x = ∇ (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x := fun {T} hT x ↦ by
    dsimp [gradOn]
    rw [Finset.sum_eq_single ⟨T, hT⟩]
    · simp
    · intro S _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hne
    · intro hmem; exact absurd (Finset.mem_attach mesh ⟨T, hT⟩) hmem
  have hsurf_hint : ∀ {T : Affine.Simplex ℝ Euc2 2} (_hT : T ∈ mesh) (i : Fin 3),
      IntegrableOn (fun x ↦ v x * ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ)
        (FiniteElement.simplexFace T i) μHE[1] ∧
      IntegrableOn (fun x ↦ (θ * h * streamlineNu (β x) * ⟪β x, gradOn T x⟫_ℝ) *
        ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ)
        (FiniteElement.simplexFace T i) μHE[1] := by
    intro T hT i
    have hsub : FiniteElement.simplexFace T i ⊆ closure Ω :=
      ((Set.subset_iUnion _ i).trans
        (FiniteElement.frontier_closedInterior_eq_iUnion_simplexFace T).symm.subset |>.trans
        frontier_subset_closure |>.trans
        (FiniteElement.isClosed_closedInterior T).closure_eq.subset).trans
        (hmesh.closedInterior_subset_closure hT)
    have hcont_g : Continuous (gradOn T) := continuous_sum_euc2 Finset.univ _ fun S _ ↦ by
      split_ifs; exacts [continuous_grad_localPolyRep' S.2 v, continuous_const]
    exact ⟨integrableOn_simplexFace_of_continuousOn T i
        ((v.continuousOn_closure.mono hsub).mul (hgu.inner continuous_const).continuousOn),
      integrableOn_simplexFace_of_continuousOn T i
        (((continuous_const.mul (contDiff_streamlineNu_comp hβ).continuous).mul
          (hβ.continuous.inner hcont_g)).mul (hgu.inner continuous_const)).continuousOn⟩
  have hsum_elem : -eps * (∫ x in Ω, Δ u x * streamlineTest hmesh h θ β v x) =
      eps * (∫ x in Ω, ⟪∇ u x, v.grad x⟫_ℝ) +
      eps * ∑ T ∈ mesh.attach, (∫ x in interior T.1.closedInterior,
        ⟪∇ u x, ∇ (fun y ↦ θ * h * streamlineNu (β y) *
          ⟪β y, ∇ (FiniteElement.localPolyRep T.2
            (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) y⟫_ℝ) x⟫_ℝ) -
      eps * ∑ T ∈ mesh, ∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
        (v x + θ * h * streamlineNu (β x) * ⟪β x, gradOn T x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ ∂μHE[1] := by
    rw [hvol_lhs, hvol_grad, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_attach mesh (fun T ↦ ∑ i : Fin 3, _), Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [green_viscous_streamline_ibp_element hmesh eps h θ hβ hu v T.2]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun
      (FiniteElement.measurableSet_simplexFace T.1 i) fun x _ ↦ by rw [hgradOn_eq T.2 x]
  let f1 : Affine.Simplex ℝ Euc2 2 × Fin 3 → ℝ := fun p ↦
    ∫ x in FiniteElement.simplexFace p.1 p.2,
      v x * ⟪∇ u x, FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ ∂μHE[1]
  let f2 : Affine.Simplex ℝ Euc2 2 × Fin 3 → ℝ := fun p ↦
    ∫ x in FiniteElement.simplexFace p.1 p.2,
      (θ * h * streamlineNu (β x) * ⟪β x, gradOn p.1 x⟫_ℝ) *
        ⟪∇ u x, FiniteElement.simplexOutwardNormal p.1 p.2⟫_ℝ ∂μHE[1]
  have hsplit_mesh : (∑ T ∈ mesh, ∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
        (v x + θ * h * streamlineNu (β x) * ⟪β x, gradOn T x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ ∂μHE[1]) =
      (∑ T ∈ mesh, ∑ i : Fin 3, f1 (T, i)) + (∑ T ∈ mesh, ∑ i : Fin 3, f2 (T, i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun x ↦ (v x + θ * h * streamlineNu (β x) * ⟪β x, gradOn T x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ) =
        fun x ↦ v x * ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ +
          (θ * h * streamlineNu (β x) * ⟪β x, gradOn T x⟫_ℝ) *
            ⟪∇ u x, FiniteElement.simplexOutwardNormal T i⟫_ℝ from funext fun x ↦ by ring]
    exact integral_add (hsurf_hint hT i).1 (hsurf_hint hT i).2
  have hint_zero : ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh, f1 p = 0 := by
    refine Eq.trans ?_ (hmesh.sum_interiorMeshFacets_inner_normal_eq_zero
      (v.continuousOn_closure.smul hgu.continuousOn))
    exact Finset.sum_congr rfl fun p _ ↦ setIntegral_congr_fun
      (FiniteElement.measurableSet_simplexFace p.1 p.2) fun x _ ↦
      (real_inner_smul_left (∇ u x) (FiniteElement.simplexOutwardNormal p.1 p.2) (v x)).symm
  have hbnd_comb : (∑ b ∈ FiniteElement.boundaryMeshFacets Ω mesh, f1 b) +
        (∑ b ∈ FiniteElement.boundaryMeshFacets Ω mesh, f2 b) =
      ∑ b ∈ (FiniteElement.boundaryMeshFacets Ω mesh).attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (v x + θ * h * streamlineNu (β x) *
            ⟪β x, ∇ (FiniteElement.localPolyRep
              (FiniteElement.mem_boundaryMeshFacets_iff.mp b.2).1
              (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal b.1.1 b.1.2⟫_ℝ ∂μHE[1] := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_attach (FiniteElement.boundaryMeshFacets Ω mesh)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb := FiniteElement.mem_boundaryMeshFacets_iff.mp b.2
    dsimp only [f1, f2]
    rw [← integral_add (hsurf_hint hb.1 b.1.2).1 (hsurf_hint hb.1 b.1.2).2]
    exact setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace b.1.1 b.1.2)
      fun x _ ↦ by rw [hgradOn_eq hb.1 x]; ring
  have hint_comb : (∑ b ∈ FiniteElement.interiorMeshFacets Ω mesh, f2 b) =
      ∑ b ∈ (FiniteElement.interiorMeshFacets Ω mesh).attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (θ * h * streamlineNu (β x) *
            ⟪β x, ∇ (FiniteElement.localPolyRep
              (FiniteElement.mem_interiorMeshFacets_iff.mp b.2).1
              (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal b.1.1 b.1.2⟫_ℝ ∂μHE[1] := by
    rw [← Finset.sum_attach (FiniteElement.interiorMeshFacets Ω mesh)]
    exact Finset.sum_congr rfl fun b _ ↦ setIntegral_congr_fun
      (FiniteElement.measurableSet_simplexFace b.1.1 b.1.2) fun x _ ↦ by
      rw [hgradOn_eq (FiniteElement.mem_interiorMeshFacets_iff.mp b.2).1 x]
  rw [hsum_elem, hsplit_mesh, FiniteElement.sum_mesh_facets_eq_boundary_add_interior Ω mesh f1,
    FiniteElement.sum_mesh_facets_eq_boundary_add_interior Ω mesh f2, hint_zero, add_zero,
    ← add_assoc, hbnd_comb, hint_comb]
  ring

/-- Special case of `green_viscous_streamline_ibp` when the frozen direction field `β` is
constant (`β = fun _ ↦ β₀`), so the elementwise streamline-weight derivative term vanishes. -/
theorem green_viscous_streamline_ibp_of_const_dir {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (β₀ : Euc2) {u : Euc2 → ℝ} (hu : ContDiff ℝ 2 u)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    -eps * (∫ x in Ω, Δ u x * streamlineTest hmesh h θ (fun _ ↦ β₀) v x) =
      eps * (∫ x in Ω, ⟪∇ u x, v.grad x⟫_ℝ) -
      eps * ∑ b ∈ (FiniteElement.boundaryMeshFacets Ω mesh).attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (v x + θ * h * streamlineNu β₀ *
            ⟪β₀, ∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp b.2).1
              (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal b.1.1 b.1.2⟫_ℝ ∂μHE[1] -
      eps * ∑ b ∈ (FiniteElement.interiorMeshFacets Ω mesh).attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (θ * h * streamlineNu β₀ *
            ⟪β₀, ∇ (FiniteElement.localPolyRep (FiniteElement.mem_interiorMeshFacets_iff.mp b.2).1
              (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x⟫_ℝ) *
          ⟪∇ u x, FiniteElement.simplexOutwardNormal b.1.1 b.1.2⟫_ℝ ∂μHE[1] := by
  have hibp := green_viscous_streamline_ibp hmesh eps h θ (contDiff_const (c := β₀)) hu v
  have hvanish : ∀ T : {S // S ∈ mesh}, (∫ x in interior T.1.closedInterior,
      ⟪∇ u x, ∇ (fun y : Euc2 ↦ θ * h * streamlineNu β₀ *
        ⟪β₀, ∇ (FiniteElement.localPolyRep T.2
          (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) y⟫_ℝ) x⟫_ℝ) = 0 := by
    intro T
    obtain ⟨gT, hgT⟩ := gradient_polyFun_one_const
      (FiniteElement.localPolyRep T.2 (FiniteElement.ConformingFE.toSubmoduleLM v)).2
    have hconst : (fun y : Euc2 ↦ θ * h * streamlineNu β₀ *
        ⟪β₀, ∇ (FiniteElement.localPolyRep T.2
          (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) y⟫_ℝ) =
        fun _ : Euc2 ↦ θ * h * streamlineNu β₀ * ⟪β₀, gT⟫_ℝ := by ext y; rw [hgT y]
    simp_rw [hconst, gradient, fderiv_const_apply, map_zero, inner_zero_right, integral_zero]
  rw [Finset.sum_eq_zero fun T _ ↦ hvanish T, mul_zero, add_zero] at hibp
  exact hibp

end GreenIBP

/-! ### 2. Coupled Streamline Diffusion Weak Form, Coercivity, and Unique Solvability -/

section CoupledWellPosedness

/-- Monolithic coupled bilinear form
`B((u₁, u₂), (v₁, v₂)) = (a₁(u₁, v₁) - b₁(u₂, v₁)) + (a₂(u₂, v₂) - b₂(u₁, v₂))`
for the simultaneous finite element discretization (Eq. (17)). -/
@[expose, nolint defsWithUnderscore]
def coupledStreamlineForm {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (β₁ β₂ : Euc2 → Euc2)
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict Ω))
    (hβ₂ : AEStronglyMeasurable β₂ (volume.restrict Ω))
    (hβ₁b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₁ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (hβ₂b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₂ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (f₁ f₂ : Euc2 → ℝ)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict Ω))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict Ω))
    (hβf₁ : IntegrableOn (fun x ↦ ‖β₁ x‖ * |f₁ x|) Ω volume)
    (hβf₂ : IntegrableOn (fun x ↦ ‖β₂ x‖ * |f₂ x|) Ω volume)
    (φ₁ φ₂ : Euc2 → ℝ)
    (hφ₁ : IntegrableOn φ₁ Ω volume)
    (hφ₂ : IntegrableOn φ₂ Ω volume) :
    (FiniteElement.ConformingScalarFE hmesh 1 × FiniteElement.ConformingScalarFE hmesh 1) →ₗ[ℝ]
      (FiniteElement.ConformingScalarFE hmesh 1 × FiniteElement.ConformingScalarFE hmesh 1) →ₗ[ℝ]
        ℝ where
  toFun u :=
    { toFun := fun v ↦
        (streamlineBilin hmesh eps h θ β₁ hβ₁ hβ₁b f₁ hf₁ hβf₁ φ₁ hφ₁ u.1 v.1 -
          couplingBilin hmesh h θ β₁ hβ₁ φ₁ hφ₁ u.2 v.1) +
        (streamlineBilin hmesh eps h θ β₂ hβ₂ hβ₂b f₂ hf₂ hβf₂ φ₂ hφ₂ u.2 v.2 -
          couplingBilin hmesh h θ β₂ hβ₂ φ₂ hφ₂ u.1 v.2)
      map_add' := fun v₁ v₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun r v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_eq_mul]; ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      map_add]
    ring
  map_smul' r u := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      map_smul, RingHom.id_apply, smul_eq_mul]
    ring

/-- Definitional unfolding of `coupledStreamlineForm`. -/
theorem coupledStreamlineForm_def {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (β₁ β₂ : Euc2 → Euc2)
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict Ω))
    (hβ₂ : AEStronglyMeasurable β₂ (volume.restrict Ω))
    (hβ₁b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₁ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (hβ₂b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₂ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (f₁ f₂ : Euc2 → ℝ)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict Ω))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict Ω))
    (hβf₁ : IntegrableOn (fun x ↦ ‖β₁ x‖ * |f₁ x|) Ω volume)
    (hβf₂ : IntegrableOn (fun x ↦ ‖β₂ x‖ * |f₂ x|) Ω volume)
    (φ₁ φ₂ : Euc2 → ℝ)
    (hφ₁ : IntegrableOn φ₁ Ω volume)
    (hφ₂ : IntegrableOn φ₂ Ω volume)
    (u v : FiniteElement.ConformingScalarFE hmesh 1 × FiniteElement.ConformingScalarFE hmesh 1) :
    coupledStreamlineForm hmesh eps h θ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b f₁ f₂ hf₁ hf₂ hβf₁ hβf₂
        φ₁ φ₂ hφ₁ hφ₂ u v =
      (streamlineBilin hmesh eps h θ β₁ hβ₁ hβ₁b f₁ hf₁ hβf₁ φ₁ hφ₁ u.1 v.1 -
        couplingBilin hmesh h θ β₁ hβ₁ φ₁ hφ₁ u.2 v.1) +
      (streamlineBilin hmesh eps h θ β₂ hβ₂ hβ₂b f₂ hf₂ hβf₂ φ₂ hφ₂ u.2 v.2 -
        couplingBilin hmesh h θ β₂ hβ₂ φ₂ hφ₂ u.1 v.2) := rfl

/-- Monolithic coupled right-hand side linear functional `L(v₁, v₂) = l₁(v₁) + l₂(v₂)`. -/
@[expose, nolint defsWithUnderscore]
def coupledStreamlineRHS {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    (β₁ β₂ : Euc2 → Euc2)
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict Ω))
    (hβ₂ : AEStronglyMeasurable β₂ (volume.restrict Ω))
    (F₁ F₂ : Euc2 → ℝ)
    (hF₁ : IntegrableOn F₁ Ω volume)
    (hF₂ : IntegrableOn F₂ Ω volume) :
    (FiniteElement.ConformingScalarFE hmesh 1 ×
      FiniteElement.ConformingScalarFE hmesh 1) →ₗ[ℝ] ℝ where
  toFun v := streamlineRHS hmesh h θ β₁ hβ₁ F₁ hF₁ v.1 + streamlineRHS hmesh h θ β₂ hβ₂ F₂ hF₂ v.2
  map_add' v₁ v₂ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' r v := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_eq_mul]; ring

/-- Definitional unfolding of `coupledStreamlineRHS`. -/
theorem coupledStreamlineRHS_def {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    (β₁ β₂ : Euc2 → Euc2)
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict Ω))
    (hβ₂ : AEStronglyMeasurable β₂ (volume.restrict Ω))
    (F₁ F₂ : Euc2 → ℝ)
    (hF₁ : IntegrableOn F₁ Ω volume)
    (hF₂ : IntegrableOn F₂ Ω volume)
    (v : FiniteElement.ConformingScalarFE hmesh 1 × FiniteElement.ConformingScalarFE hmesh 1) :
    coupledStreamlineRHS hmesh h θ β₁ β₂ hβ₁ hβ₂ F₁ F₂ hF₁ hF₂ v =
      streamlineRHS hmesh h θ β₁ hβ₁ F₁ hF₁ v.1 + streamlineRHS hmesh h θ β₂ hβ₂ F₂ hF₂ v.2 := rfl

/-- Equivalence between the coupled two-equation streamline diffusion weak form
(`a₁(u₁, v₁) - b₁(u₂, v₁) = l₁(v₁)` for all `v₁ ∈ V_{Γ₁; h}` and
`a₂(u₂, v₂) - b₂(u₁, v₂) = l₂(v₂)` for all `v₂ ∈ V_{Γ₂; h}`) and the single monolithic
variational equation `coupledStreamlineForm u v = coupledStreamlineRHS v` on the product space
`V_{Γ₁; h} × V_{Γ₂; h}`. -/
theorem coupledStreamlineWeakForm_iff {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (Γ₁ Γ₂ : Set Euc2)
    (β₁ β₂ : Euc2 → Euc2)
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict Ω))
    (hβ₂ : AEStronglyMeasurable β₂ (volume.restrict Ω))
    (hβ₁b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₁ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (hβ₂b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₂ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (f₁ f₂ : Euc2 → ℝ)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict Ω))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict Ω))
    (hβf₁ : IntegrableOn (fun x ↦ ‖β₁ x‖ * |f₁ x|) Ω volume)
    (hβf₂ : IntegrableOn (fun x ↦ ‖β₂ x‖ * |f₂ x|) Ω volume)
    (φ₁ φ₂ : Euc2 → ℝ)
    (hφ₁ : IntegrableOn φ₁ Ω volume)
    (hφ₂ : IntegrableOn φ₂ Ω volume)
    (F₁ F₂ : Euc2 → ℝ)
    (hF₁ : IntegrableOn F₁ Ω volume)
    (hF₂ : IntegrableOn F₂ Ω volume)
    (u₁ u₂ : FiniteElement.ConformingScalarFE hmesh 1) :
    ((∀ v₁ ∈ zeroOnSubsetSubmodule hmesh Γ₁,
        streamlineBilin hmesh eps h θ β₁ hβ₁ hβ₁b f₁ hf₁ hβf₁ φ₁ hφ₁ u₁ v₁ -
          couplingBilin hmesh h θ β₁ hβ₁ φ₁ hφ₁ u₂ v₁ =
        streamlineRHS hmesh h θ β₁ hβ₁ F₁ hF₁ v₁) ∧
      (∀ v₂ ∈ zeroOnSubsetSubmodule hmesh Γ₂,
        streamlineBilin hmesh eps h θ β₂ hβ₂ hβ₂b f₂ hf₂ hβf₂ φ₂ hφ₂ u₂ v₂ -
          couplingBilin hmesh h θ β₂ hβ₂ φ₂ hφ₂ u₁ v₂ =
        streamlineRHS hmesh h θ β₂ hβ₂ F₂ hF₂ v₂)) ↔
      ∀ v : zeroOnSubsetSubmodule hmesh Γ₁ × zeroOnSubsetSubmodule hmesh Γ₂,
        coupledStreamlineForm hmesh eps h θ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b f₁ f₂ hf₁ hf₂ hβf₁ hβf₂
          φ₁ φ₂ hφ₁ hφ₂ (u₁, u₂) (v.1.1, v.2.1) =
        coupledStreamlineRHS hmesh h θ β₁ β₂ hβ₁ hβ₂ F₁ F₂ hF₁ hF₂ (v.1.1, v.2.1) := by
  set a₁ := streamlineBilin hmesh eps h θ β₁ hβ₁ hβ₁b f₁ hf₁ hβf₁ φ₁ hφ₁
  set a₂ := streamlineBilin hmesh eps h θ β₂ hβ₂ hβ₂b f₂ hf₂ hβf₂ φ₂ hφ₂
  set b₁ := couplingBilin hmesh h θ β₁ hβ₁ φ₁ hφ₁
  set b₂ := couplingBilin hmesh h θ β₂ hβ₂ φ₂ hφ₂
  set l₁ := streamlineRHS hmesh h θ β₁ hβ₁ F₁ hF₁
  set l₂ := streamlineRHS hmesh h θ β₂ hβ₂ F₂ hF₂
  constructor
  · rintro ⟨h1, h2⟩ ⟨v₁, v₂⟩
    rw [coupledStreamlineForm_def, coupledStreamlineRHS_def]
    linarith [h1 v₁.1 v₁.2, h2 v₂.1 v₂.2]
  · intro hall
    refine ⟨fun v₁ hv₁ ↦ ?_, fun v₂ hv₂ ↦ ?_⟩
    · have h0 := hall ⟨⟨v₁, hv₁⟩, 0⟩
      rw [coupledStreamlineForm_def, coupledStreamlineRHS_def] at h0
      simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, add_zero] at h0
      exact h0
    · have h0 := hall ⟨0, ⟨v₂, hv₂⟩⟩
      rw [coupledStreamlineForm_def, coupledStreamlineRHS_def] at h0
      simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, zero_add] at h0
      exact h0

/-- **Diagonal quadratic form identity** for `coupledStreamlineForm`, decomposing the diagonal
energy `B((v₁, v₂), (v₁, v₂))` into the stabilized diffusion quadratic forms
`∫ ∇v_k · K_k ∇v_k`, the Galerkin coupling-matrix quadratic form
`∫ (φ₁ v₁² - (φ₁ + φ₂) v₁ v₂ + φ₂ v₂²)`, and the convection, streamline-reaction, and boundary
artificial-viscosity terms. -/
theorem coupledStreamlineForm_diag_eq {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (β₁ β₂ : Euc2 → Euc2)
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict Ω))
    (hβ₂ : AEStronglyMeasurable β₂ (volume.restrict Ω))
    (hβ₁b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₁ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (hβ₂b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₂ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (f₁ f₂ : Euc2 → ℝ)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict Ω))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict Ω))
    (hβf₁ : IntegrableOn (fun x ↦ ‖β₁ x‖ * |f₁ x|) Ω volume)
    (hβf₂ : IntegrableOn (fun x ↦ ‖β₂ x‖ * |f₂ x|) Ω volume)
    (φ₁ φ₂ : Euc2 → ℝ)
    (hφ₁ : IntegrableOn φ₁ Ω volume)
    (hφ₂ : IntegrableOn φ₂ Ω volume)
    (v₁ v₂ : FiniteElement.ConformingScalarFE hmesh 1) :
    coupledStreamlineForm hmesh eps h θ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b f₁ f₂ hf₁ hf₂ hβf₁ hβf₂
        φ₁ φ₂ hφ₁ hφ₂ (v₁, v₂) (v₁, v₂) =
      (∫ x in Ω, (v₁.grad x).ofLp ⬝ᵥ
        (stabilizedDiffTensor eps h θ β₁ f₁ x).mulVec (v₁.grad x).ofLp) +
      (∫ x in Ω, (v₂.grad x).ofLp ⬝ᵥ
        (stabilizedDiffTensor eps h θ β₂ f₂ x).mulVec (v₂.grad x).ofLp) +
      (∫ x in Ω, (φ₁ x * v₁ x ^ 2 - (φ₁ x + φ₂ x) * v₁ x * v₂ x + φ₂ x * v₂ x ^ 2)) +
      ((∫ x in Ω, ⟪β₁ x, v₁.grad x⟫_ℝ * f₁ x * v₁ x) +
        (∫ x in Ω, ⟪β₂ x, v₂.grad x⟫_ℝ * f₂ x * v₂ x) +
        (∫ x in Ω, φ₁ x * (v₁ x - v₂ x) *
          (θ * h * streamlineNu (β₁ x) * ⟪β₁ x, v₁.grad x⟫_ℝ)) +
        (∫ x in Ω, φ₂ x * (v₂ x - v₁ x) *
          (θ * h * streamlineNu (β₂ x) * ⟪β₂ x, v₂.grad x⟫_ℝ)) -
        eps * boundaryStreamlineBilin hmesh h θ β₁ hβ₁b v₁ v₁ -
        eps * boundaryStreamlineBilin hmesh h θ β₂ hβ₂b v₂ v₂) := by
  rw [coupledStreamlineForm_def, streamlineBilin_def, streamlineBilin_def,
    couplingBilin_def, couplingBilin_def]
  have hint_c11 := integrableOn_mul_streamlineTest' hmesh h θ hβ₁
    (integrableOn_mul_scalarVal hmesh hφ₁ v₁) v₁
  have hint_c21 := integrableOn_mul_streamlineTest' hmesh h θ hβ₁
    (integrableOn_mul_scalarVal hmesh hφ₁ v₂) v₁
  have hint_c22 := integrableOn_mul_streamlineTest' hmesh h θ hβ₂
    (integrableOn_mul_scalarVal hmesh hφ₂ v₂) v₂
  have hint_c12 := integrableOn_mul_streamlineTest' hmesh h θ hβ₂
    (integrableOn_mul_scalarVal hmesh hφ₂ v₁) v₂
  have hsub1 : (∫ x in Ω, φ₁ x * v₁ x * streamlineTest hmesh h θ β₁ v₁ x) -
      (∫ x in Ω, φ₁ x * v₂ x * streamlineTest hmesh h θ β₁ v₁ x) =
      ∫ x in Ω, φ₁ x * (v₁ x - v₂ x) * streamlineTest hmesh h θ β₁ v₁ x := by
    rw [← integral_sub hint_c11 hint_c21]
    exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by ring
  have hsub2 : (∫ x in Ω, φ₂ x * v₂ x * streamlineTest hmesh h θ β₂ v₂ x) -
      (∫ x in Ω, φ₂ x * v₁ x * streamlineTest hmesh h θ β₂ v₂ x) =
      ∫ x in Ω, φ₂ x * (v₂ x - v₁ x) * streamlineTest hmesh h θ β₂ v₂ x := by
    rw [← integral_sub hint_c22 hint_c12]
    exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by ring
  have hint_gal1 : IntegrableOn (fun x ↦ φ₁ x * (v₁ x - v₂ x) * v₁ x) Ω volume := by
    have hpt : (fun x ↦ φ₁ x * (v₁ x - v₂ x) * v₁ x) =
        fun x ↦ φ₁ x * v₁ x * v₁ x - φ₁ x * v₂ x * v₁ x := by ext x; ring
    rw [hpt]
    exact (integrableOn_mul_scalarVal hmesh (integrableOn_mul_scalarVal hmesh hφ₁ v₁) v₁).sub
      (integrableOn_mul_scalarVal hmesh (integrableOn_mul_scalarVal hmesh hφ₁ v₂) v₁)
  have hint_gal2 : IntegrableOn (fun x ↦ φ₂ x * (v₂ x - v₁ x) * v₂ x) Ω volume := by
    have hpt : (fun x ↦ φ₂ x * (v₂ x - v₁ x) * v₂ x) =
        fun x ↦ φ₂ x * v₂ x * v₂ x - φ₂ x * v₁ x * v₂ x := by ext x; ring
    rw [hpt]
    exact (integrableOn_mul_scalarVal hmesh (integrableOn_mul_scalarVal hmesh hφ₂ v₂) v₂).sub
      (integrableOn_mul_scalarVal hmesh (integrableOn_mul_scalarVal hmesh hφ₂ v₁) v₂)
  have hint_st1 : IntegrableOn (fun x ↦ φ₁ x * (v₁ x - v₂ x) *
      (θ * h * streamlineNu (β₁ x) * ⟪β₁ x, v₁.grad x⟫_ℝ)) Ω volume := by
    have hpt : (fun x ↦ φ₁ x * (v₁ x - v₂ x) *
        (θ * h * streamlineNu (β₁ x) * ⟪β₁ x, v₁.grad x⟫_ℝ)) =
        fun x ↦ φ₁ x * (v₁ x - v₂ x) * streamlineTest hmesh h θ β₁ v₁ x -
          φ₁ x * (v₁ x - v₂ x) * v₁ x := by
      ext x; rw [streamlineTest_def]; ring
    rw [hpt]
    exact (hint_c11.sub hint_c21 |>.congr_fun
      (fun x _ ↦ by simp only [Pi.sub_apply]; ring) hmesh.isOpen.measurableSet).sub hint_gal1
  have hint_st2 : IntegrableOn (fun x ↦ φ₂ x * (v₂ x - v₁ x) *
      (θ * h * streamlineNu (β₂ x) * ⟪β₂ x, v₂.grad x⟫_ℝ)) Ω volume := by
    have hpt : (fun x ↦ φ₂ x * (v₂ x - v₁ x) *
        (θ * h * streamlineNu (β₂ x) * ⟪β₂ x, v₂.grad x⟫_ℝ)) =
        fun x ↦ φ₂ x * (v₂ x - v₁ x) * streamlineTest hmesh h θ β₂ v₂ x -
          φ₂ x * (v₂ x - v₁ x) * v₂ x := by
      ext x; rw [streamlineTest_def]; ring
    rw [hpt]
    exact (hint_c22.sub hint_c12 |>.congr_fun
      (fun x _ ↦ by simp only [Pi.sub_apply]; ring) hmesh.isOpen.measurableSet).sub hint_gal2
  have hsplit1 : (∫ x in Ω, φ₁ x * (v₁ x - v₂ x) * streamlineTest hmesh h θ β₁ v₁ x) =
      (∫ x in Ω, φ₁ x * (v₁ x - v₂ x) * v₁ x) +
      (∫ x in Ω, φ₁ x * (v₁ x - v₂ x) *
        (θ * h * streamlineNu (β₁ x) * ⟪β₁ x, v₁.grad x⟫_ℝ)) := by
    rw [← integral_add hint_gal1 hint_st1]
    exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by
      rw [streamlineTest_def]; ring
  have hsplit2 : (∫ x in Ω, φ₂ x * (v₂ x - v₁ x) * streamlineTest hmesh h θ β₂ v₂ x) =
      (∫ x in Ω, φ₂ x * (v₂ x - v₁ x) * v₂ x) +
      (∫ x in Ω, φ₂ x * (v₂ x - v₁ x) *
        (θ * h * streamlineNu (β₂ x) * ⟪β₂ x, v₂.grad x⟫_ℝ)) := by
    rw [← integral_add hint_gal2 hint_st2]
    exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by
      rw [streamlineTest_def]; ring
  have hcoup_sum : (∫ x in Ω, φ₁ x * (v₁ x - v₂ x) * v₁ x) +
      (∫ x in Ω, φ₂ x * (v₂ x - v₁ x) * v₂ x) =
      ∫ x in Ω, (φ₁ x * v₁ x ^ 2 - (φ₁ x + φ₂ x) * v₁ x * v₂ x + φ₂ x * v₂ x ^ 2) := by
    rw [← integral_add hint_gal1 hint_gal2]
    exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by ring
  change (_ + _ + _ - eps * boundaryStreamlineBilin hmesh h θ β₁ hβ₁b v₁ v₁ - _) +
    (_ + _ + _ - eps * boundaryStreamlineBilin hmesh h θ β₂ hβ₂b v₂ v₂ - _) = _
  linarith [hsub1, hsub2, hsplit1, hsplit2, hcoup_sum]

/-- **Explicit PDE-coefficient coercivity** of `coupledStreamlineForm`: whenever `ε > 0`,
`θ ≥ 0`, `h ≥ 0`, `f₁, f₂ ≥ 0` on `Ω`, and the lower-order coupling-advection-boundary
remainder dominates `μ (‖v₁‖² + ‖v₂‖²)` for some `μ > 0`, the coupled bilinear form is
coercive in the broken `H¹(Ω)` norm with constant `min ε μ > 0`. -/
theorem coupledStreamlineForm_coercive {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {eps h θ μ : ℝ}
    (heps : 0 < eps) (hh : 0 ≤ h) (hθ : 0 ≤ θ) (hμ : 0 < μ)
    (Γ₁ Γ₂ : Set Euc2)
    {β₁ β₂ : Euc2 → Euc2}
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict Ω))
    (hβ₂ : AEStronglyMeasurable β₂ (volume.restrict Ω))
    (hβ₁b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₁ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (hβ₂b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₂ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    {f₁ f₂ : Euc2 → ℝ}
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict Ω))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict Ω))
    (hf₁_nn : ∀ x ∈ Ω, 0 ≤ f₁ x)
    (hf₂_nn : ∀ x ∈ Ω, 0 ≤ f₂ x)
    (hβf₁ : IntegrableOn (fun x ↦ ‖β₁ x‖ * |f₁ x|) Ω volume)
    (hβf₂ : IntegrableOn (fun x ↦ ‖β₂ x‖ * |f₂ x|) Ω volume)
    {φ₁ φ₂ : Euc2 → ℝ}
    (hφ₁ : IntegrableOn φ₁ Ω volume)
    (hφ₂ : IntegrableOn φ₂ Ω volume)
    (hrem : ∀ (v₁ : zeroOnSubsetSubmodule hmesh Γ₁) (v₂ : zeroOnSubsetSubmodule hmesh Γ₂),
      μ * ((∫ x in Ω, (v₁.1 x) ^ 2) + (∫ x in Ω, (v₂.1 x) ^ 2)) ≤
        (∫ x in Ω, (φ₁ x * v₁.1 x ^ 2 - (φ₁ x + φ₂ x) * v₁.1 x * v₂.1 x + φ₂ x * v₂.1 x ^ 2)) +
        ((∫ x in Ω, ⟪β₁ x, v₁.1.grad x⟫_ℝ * f₁ x * v₁.1 x) +
          (∫ x in Ω, ⟪β₂ x, v₂.1.grad x⟫_ℝ * f₂ x * v₂.1 x) +
          (∫ x in Ω, φ₁ x * (v₁.1 x - v₂.1 x) *
            (θ * h * streamlineNu (β₁ x) * ⟪β₁ x, v₁.1.grad x⟫_ℝ)) +
          (∫ x in Ω, φ₂ x * (v₂.1 x - v₁.1 x) *
            (θ * h * streamlineNu (β₂ x) * ⟪β₂ x, v₂.1.grad x⟫_ℝ)) -
          eps * boundaryStreamlineBilin hmesh h θ β₁ hβ₁b v₁.1 v₁.1 -
          eps * boundaryStreamlineBilin hmesh h θ β₂ hβ₂b v₂.1 v₂.1))
    (v₁ : zeroOnSubsetSubmodule hmesh Γ₁) (v₂ : zeroOnSubsetSubmodule hmesh Γ₂) :
    min eps μ * ((∫ x in Ω, ‖v₁.1.grad x‖ ^ 2) + (∫ x in Ω, ‖v₂.1.grad x‖ ^ 2) +
        (∫ x in Ω, (v₁.1 x) ^ 2) + (∫ x in Ω, (v₂.1 x) ^ 2)) ≤
      coupledStreamlineForm hmesh eps h θ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b f₁ f₂ hf₁ hf₂ hβf₁ hβf₂
        φ₁ φ₂ hφ₁ hφ₂ (v₁.1, v₂.1) (v₁.1, v₂.1) := by
  have _ := heps; have _ := hμ
  have hint_g1 : IntegrableOn (fun x ↦ ‖v₁.1.grad x‖ ^ 2) Ω volume :=
    (FiniteElement.memLp_piecewiseGrad hmesh
      (FiniteElement.ConformingFE.toSubmoduleLM v₁.1)).norm.integrable_sq
  have hint_g2 : IntegrableOn (fun x ↦ ‖v₂.1.grad x‖ ^ 2) Ω volume :=
    (FiniteElement.memLp_piecewiseGrad hmesh
      (FiniteElement.ConformingFE.toSubmoduleLM v₂.1)).norm.integrable_sq
  have hint_u1 : IntegrableOn (fun x ↦ (v₁.1 x) ^ 2) Ω volume :=
    (v₁.1.continuousOn_closure.pow 2).integrableOn_compact hmesh.isCompact_closure
      |>.mono_set subset_closure
  have hint_u2 : IntegrableOn (fun x ↦ (v₂.1 x) ^ 2) Ω volume :=
    (v₂.1.continuousOn_closure.pow 2).integrableOn_compact hmesh.isCompact_closure
      |>.mono_set subset_closure
  have hk1_int : IntegrableOn (fun x ↦ (v₁.1.grad x).ofLp ⬝ᵥ
      (stabilizedDiffTensor eps h θ β₁ f₁ x).mulVec (v₁.1.grad x).ofLp) Ω volume := by
    have hpt : (fun x ↦ (v₁.1.grad x).ofLp ⬝ᵥ
        (stabilizedDiffTensor eps h θ β₁ f₁ x).mulVec (v₁.1.grad x).ofLp) =
        fun x ↦ eps * ‖v₁.1.grad x‖ ^ 2 + (θ * h * streamlineNu (β₁ x)) *
          ((v₁.1.grad x).ofLp ⬝ᵥ (streamlineTensor β₁ f₁ x).mulVec (v₁.1.grad x).ofLp) := by
      ext x; rw [dotProduct_stabilizedDiffTensor_mulVec, dotProduct_streamlineTensor_mulVec,
        real_inner_self_eq_norm_sq]
    rw [hpt]
    obtain ⟨M1, _, hM1⟩ := exists_bound_scalarGrad' hmesh v₁.1
    have haes : AEStronglyMeasurable (fun x ↦ (θ * h * streamlineNu (β₁ x)) *
        ((v₁.1.grad x).ofLp ⬝ᵥ (streamlineTensor β₁ f₁ x).mulVec (v₁.1.grad x).ofLp))
        (volume.restrict Ω) := by
      simp_rw [dotProduct_streamlineTensor_mulVec]
      exact (aestronglyMeasurable_const.mul
        (continuous_streamlineNu'.comp_aestronglyMeasurable hβ₁)).mul
        (((hβ₁.inner (aestronglyMeasurable_scalarGrad' hmesh v₁.1)).mul hf₁).mul
          (hβ₁.inner (aestronglyMeasurable_scalarGrad' hmesh v₁.1)))
    have hst_int : IntegrableOn (fun x ↦ (θ * h * streamlineNu (β₁ x)) *
        ((v₁.1.grad x).ofLp ⬝ᵥ (streamlineTensor β₁ f₁ x).mulVec (v₁.1.grad x).ofLp))
        Ω volume := by
      refine (hβf₁.const_mul (|θ * h| * M1 * M1)).mono haes (.of_forall fun x ↦ ?_)
      rw [dotProduct_streamlineTensor_mulVec, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (abs_nonneg _)))]
      have h1 : |streamlineNu (β₁ x) * ⟪β₁ x, v₁.1.grad x⟫_ℝ| ≤ M1 :=
        (abs_streamlineNu_mul_inner_le' (β₁ x) (v₁.1.grad x)).trans (hM1 x)
      have h2 : |⟪β₁ x, v₁.1.grad x⟫_ℝ| ≤ ‖β₁ x‖ * M1 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM1 x) (norm_nonneg _))
      calc |(θ * h * streamlineNu (β₁ x)) *
              ((⟪β₁ x, v₁.1.grad x⟫_ℝ * f₁ x) * ⟪β₁ x, v₁.1.grad x⟫_ℝ)|
          = |θ * h| * |streamlineNu (β₁ x) * ⟪β₁ x, v₁.1.grad x⟫_ℝ| * |f₁ x| *
              |⟪β₁ x, v₁.1.grad x⟫_ℝ| := by simp only [abs_mul]; ring
        _ ≤ |θ * h| * M1 * |f₁ x| * (‖β₁ x‖ * M1) := by gcongr
        _ = |θ * h| * M1 * M1 * (‖β₁ x‖ * |f₁ x|) := by ring
    exact (hint_g1.const_mul eps).add hst_int
  have hk2_int : IntegrableOn (fun x ↦ (v₂.1.grad x).ofLp ⬝ᵥ
      (stabilizedDiffTensor eps h θ β₂ f₂ x).mulVec (v₂.1.grad x).ofLp) Ω volume := by
    have hpt : (fun x ↦ (v₂.1.grad x).ofLp ⬝ᵥ
        (stabilizedDiffTensor eps h θ β₂ f₂ x).mulVec (v₂.1.grad x).ofLp) =
        fun x ↦ eps * ‖v₂.1.grad x‖ ^ 2 + (θ * h * streamlineNu (β₂ x)) *
          ((v₂.1.grad x).ofLp ⬝ᵥ (streamlineTensor β₂ f₂ x).mulVec (v₂.1.grad x).ofLp) := by
      ext x; rw [dotProduct_stabilizedDiffTensor_mulVec, dotProduct_streamlineTensor_mulVec,
        real_inner_self_eq_norm_sq]
    rw [hpt]
    obtain ⟨M2, _, hM2⟩ := exists_bound_scalarGrad' hmesh v₂.1
    have haes : AEStronglyMeasurable (fun x ↦ (θ * h * streamlineNu (β₂ x)) *
        ((v₂.1.grad x).ofLp ⬝ᵥ (streamlineTensor β₂ f₂ x).mulVec (v₂.1.grad x).ofLp))
        (volume.restrict Ω) := by
      simp_rw [dotProduct_streamlineTensor_mulVec]
      exact (aestronglyMeasurable_const.mul
        (continuous_streamlineNu'.comp_aestronglyMeasurable hβ₂)).mul
        (((hβ₂.inner (aestronglyMeasurable_scalarGrad' hmesh v₂.1)).mul hf₂).mul
          (hβ₂.inner (aestronglyMeasurable_scalarGrad' hmesh v₂.1)))
    have hst_int : IntegrableOn (fun x ↦ (θ * h * streamlineNu (β₂ x)) *
        ((v₂.1.grad x).ofLp ⬝ᵥ (streamlineTensor β₂ f₂ x).mulVec (v₂.1.grad x).ofLp))
        Ω volume := by
      refine (hβf₂.const_mul (|θ * h| * M2 * M2)).mono haes (.of_forall fun x ↦ ?_)
      rw [dotProduct_streamlineTensor_mulVec, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (abs_nonneg _)))]
      have h1 : |streamlineNu (β₂ x) * ⟪β₂ x, v₂.1.grad x⟫_ℝ| ≤ M2 :=
        (abs_streamlineNu_mul_inner_le' (β₂ x) (v₂.1.grad x)).trans (hM2 x)
      have h2 : |⟪β₂ x, v₂.1.grad x⟫_ℝ| ≤ ‖β₂ x‖ * M2 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM2 x) (norm_nonneg _))
      calc |(θ * h * streamlineNu (β₂ x)) *
              ((⟪β₂ x, v₂.1.grad x⟫_ℝ * f₂ x) * ⟪β₂ x, v₂.1.grad x⟫_ℝ)|
          = |θ * h| * |streamlineNu (β₂ x) * ⟪β₂ x, v₂.1.grad x⟫_ℝ| * |f₂ x| *
              |⟪β₂ x, v₂.1.grad x⟫_ℝ| := by simp only [abs_mul]; ring
        _ ≤ |θ * h| * M2 * |f₂ x| * (‖β₂ x‖ * M2) := by gcongr
        _ = |θ * h| * M2 * M2 * (‖β₂ x‖ * |f₂ x|) := by ring
    exact (hint_g2.const_mul eps).add hst_int
  have hk1_ge : eps * (∫ x in Ω, ‖v₁.1.grad x‖ ^ 2) ≤
      ∫ x in Ω, (v₁.1.grad x).ofLp ⬝ᵥ
        (stabilizedDiffTensor eps h θ β₁ f₁ x).mulVec (v₁.1.grad x).ofLp := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_g1.const_mul eps) hk1_int hmesh.isOpen.measurableSet
      fun x hx ↦ quadForm_stabilizedDiffTensor_ge hθ hh (hf₁_nn x hx) (v₁.1.grad x)
  have hk2_ge : eps * (∫ x in Ω, ‖v₂.1.grad x‖ ^ 2) ≤
      ∫ x in Ω, (v₂.1.grad x).ofLp ⬝ᵥ
        (stabilizedDiffTensor eps h θ β₂ f₂ x).mulVec (v₂.1.grad x).ofLp := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_g2.const_mul eps) hk2_int hmesh.isOpen.measurableSet
      fun x hx ↦ quadForm_stabilizedDiffTensor_ge hθ hh (hf₂_nn x hx) (v₂.1.grad x)
  have hdiag := coupledStreamlineForm_diag_eq hmesh eps h θ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b
    f₁ f₂ hf₁ hf₂ hβf₁ hβf₂ φ₁ φ₂ hφ₁ hφ₂ v₁.1 v₂.1
  have hrem_v := hrem v₁ v₂
  have hnn_g : 0 ≤ (∫ x in Ω, ‖v₁.1.grad x‖ ^ 2) + (∫ x in Ω, ‖v₂.1.grad x‖ ^ 2) :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hnn_u : 0 ≤ (∫ x in Ω, (v₁.1 x) ^ 2) + (∫ x in Ω, (v₂.1 x) ^ 2) :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hm1 : min eps μ * ((∫ x in Ω, ‖v₁.1.grad x‖ ^ 2) + (∫ x in Ω, ‖v₂.1.grad x‖ ^ 2)) ≤
      eps * ((∫ x in Ω, ‖v₁.1.grad x‖ ^ 2) + (∫ x in Ω, ‖v₂.1.grad x‖ ^ 2)) :=
    mul_le_mul_of_nonneg_right (min_le_left eps μ) hnn_g
  have hm2 : min eps μ * ((∫ x in Ω, (v₁.1 x) ^ 2) + (∫ x in Ω, (v₂.1 x) ^ 2)) ≤
      μ * ((∫ x in Ω, (v₁.1 x) ^ 2) + (∫ x in Ω, (v₂.1 x) ^ 2)) :=
    mul_le_mul_of_nonneg_right (min_le_right eps μ) hnn_u
  linarith

/-- **Unique solvability of the homogeneous coupled streamline diffusion weak form**
on `V_{Γ₁; h} × V_{Γ₂; h}` whenever `coupledStreamlineForm` is strictly positive definite on
non-zero test pairs. -/
theorem existsUnique_coupledStreamlineSolution {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (Γ₁ Γ₂ : Set Euc2)
    (β₁ β₂ : Euc2 → Euc2)
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict Ω))
    (hβ₂ : AEStronglyMeasurable β₂ (volume.restrict Ω))
    (hβ₁b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₁ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (hβ₂b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₂ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (f₁ f₂ : Euc2 → ℝ)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict Ω))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict Ω))
    (hβf₁ : IntegrableOn (fun x ↦ ‖β₁ x‖ * |f₁ x|) Ω volume)
    (hβf₂ : IntegrableOn (fun x ↦ ‖β₂ x‖ * |f₂ x|) Ω volume)
    (φ₁ φ₂ : Euc2 → ℝ)
    (hφ₁ : IntegrableOn φ₁ Ω volume)
    (hφ₂ : IntegrableOn φ₂ Ω volume)
    (hdef : ∀ v : zeroOnSubsetSubmodule hmesh Γ₁ × zeroOnSubsetSubmodule hmesh Γ₂,
      v ≠ 0 →
      coupledStreamlineForm hmesh eps h θ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b f₁ f₂ hf₁ hf₂ hβf₁ hβf₂
        φ₁ φ₂ hφ₁ hφ₂ (v.1.1, v.2.1) (v.1.1, v.2.1) ≠ 0)
    (F₁ F₂ : Euc2 → ℝ)
    (hF₁ : IntegrableOn F₁ Ω volume)
    (hF₂ : IntegrableOn F₂ Ω volume) :
    ∃! u : zeroOnSubsetSubmodule hmesh Γ₁ × zeroOnSubsetSubmodule hmesh Γ₂,
      (∀ v₁ ∈ zeroOnSubsetSubmodule hmesh Γ₁,
        streamlineBilin hmesh eps h θ β₁ hβ₁ hβ₁b f₁ hf₁ hβf₁ φ₁ hφ₁ u.1.1 v₁ -
          couplingBilin hmesh h θ β₁ hβ₁ φ₁ hφ₁ u.2.1 v₁ =
        streamlineRHS hmesh h θ β₁ hβ₁ F₁ hF₁ v₁) ∧
      (∀ v₂ ∈ zeroOnSubsetSubmodule hmesh Γ₂,
        streamlineBilin hmesh eps h θ β₂ hβ₂ hβ₂b f₂ hf₂ hβf₂ φ₂ hφ₂ u.2.1 v₂ -
          couplingBilin hmesh h θ β₂ hβ₂ φ₂ hφ₂ u.1.1 v₂ =
        streamlineRHS hmesh h θ β₂ hβ₂ F₂ hF₂ v₂) := by
  let W := zeroOnSubsetSubmodule hmesh Γ₁ × zeroOnSubsetSubmodule hmesh Γ₂
  let incl : W →ₗ[ℝ]
      FiniteElement.ConformingScalarFE hmesh 1 × FiniteElement.ConformingScalarFE hmesh 1 :=
    (zeroOnSubsetSubmodule hmesh Γ₁).subtype.prodMap (zeroOnSubsetSubmodule hmesh Γ₂).subtype
  let B₀ := coupledStreamlineForm hmesh eps h θ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b f₁ f₂ hf₁ hf₂ hβf₁ hβf₂
    φ₁ φ₂ hφ₁ hφ₂
  let L₀ := coupledStreamlineRHS hmesh h θ β₁ β₂ hβ₁ hβ₂ F₁ F₂ hF₁ hF₂
  let B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (B₀ (incl u)).comp incl
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp [map_add]
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by simp [map_smul] }
  obtain ⟨u, hu, huniq⟩ := FiniteElement.existsUnique_bilinear_eq_of_definite B hdef (L₀.comp incl)
  refine ⟨u, ?_, fun u' hu' ↦ huniq u' fun v ↦ ?_⟩
  · exact (coupledStreamlineWeakForm_iff hmesh eps h θ Γ₁ Γ₂ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b
      f₁ f₂ hf₁ hf₂ hβf₁ hβf₂ φ₁ φ₂ hφ₁ hφ₂ F₁ F₂ hF₁ hF₂ u.1.1 u.2.1).mpr hu
  · exact (coupledStreamlineWeakForm_iff hmesh eps h θ Γ₁ Γ₂ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b
      f₁ f₂ hf₁ hf₂ hβf₁ hβf₂ φ₁ φ₂ hφ₁ hφ₂ F₁ F₂ hF₁ hF₂ u'.1.1 u'.2.1).mp hu' v

/-- **Unique solvability of the inhomogeneous Dirichlet coupled streamline diffusion weak form**
(Eq. (17)) in the affine trial spaces `V_{Γ₁}(h) × V_{Γ₂}(h)` with
prescribed boundary lifts `g₁, g₂ : ConformingScalarFE hmesh 1`. -/
theorem existsUnique_coupledStreamlineSolution_affine {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (Γ₁ Γ₂ : Set Euc2)
    (g₁ g₂ : FiniteElement.ConformingScalarFE hmesh 1)
    (β₁ β₂ : Euc2 → Euc2)
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict Ω))
    (hβ₂ : AEStronglyMeasurable β₂ (volume.restrict Ω))
    (hβ₁b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₁ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (hβ₂b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β₂ ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (f₁ f₂ : Euc2 → ℝ)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict Ω))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict Ω))
    (hβf₁ : IntegrableOn (fun x ↦ ‖β₁ x‖ * |f₁ x|) Ω volume)
    (hβf₂ : IntegrableOn (fun x ↦ ‖β₂ x‖ * |f₂ x|) Ω volume)
    (φ₁ φ₂ : Euc2 → ℝ)
    (hφ₁ : IntegrableOn φ₁ Ω volume)
    (hφ₂ : IntegrableOn φ₂ Ω volume)
    (hdef : ∀ v : zeroOnSubsetSubmodule hmesh Γ₁ × zeroOnSubsetSubmodule hmesh Γ₂,
      v ≠ 0 →
      coupledStreamlineForm hmesh eps h θ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b f₁ f₂ hf₁ hf₂ hβf₁ hβf₂
        φ₁ φ₂ hφ₁ hφ₂ (v.1.1, v.2.1) (v.1.1, v.2.1) ≠ 0)
    (F₁ F₂ : Euc2 → ℝ)
    (hF₁ : IntegrableOn F₁ Ω volume)
    (hF₂ : IntegrableOn F₂ Ω volume) :
    ∃! u : affineTrialSpace hmesh Γ₁ g₁ × affineTrialSpace hmesh Γ₂ g₂,
      (∀ v₁ ∈ zeroOnSubsetSubmodule hmesh Γ₁,
        streamlineBilin hmesh eps h θ β₁ hβ₁ hβ₁b f₁ hf₁ hβf₁ φ₁ hφ₁ u.1.1 v₁ -
          couplingBilin hmesh h θ β₁ hβ₁ φ₁ hφ₁ u.2.1 v₁ =
        streamlineRHS hmesh h θ β₁ hβ₁ F₁ hF₁ v₁) ∧
      (∀ v₂ ∈ zeroOnSubsetSubmodule hmesh Γ₂,
        streamlineBilin hmesh eps h θ β₂ hβ₂ hβ₂b f₂ hf₂ hβf₂ φ₂ hφ₂ u.2.1 v₂ -
          couplingBilin hmesh h θ β₂ hβ₂ φ₂ hφ₂ u.1.1 v₂ =
        streamlineRHS hmesh h θ β₂ hβ₂ F₂ hF₂ v₂) := by
  set a₁ := streamlineBilin hmesh eps h θ β₁ hβ₁ hβ₁b f₁ hf₁ hβf₁ φ₁ hφ₁
  set a₂ := streamlineBilin hmesh eps h θ β₂ hβ₂ hβ₂b f₂ hf₂ hβf₂ φ₂ hφ₂
  set b₁ := couplingBilin hmesh h θ β₁ hβ₁ φ₁ hφ₁
  set b₂ := couplingBilin hmesh h θ β₂ hβ₂ φ₂ hφ₂
  set l₁ := streamlineRHS hmesh h θ β₁ hβ₁ F₁ hF₁
  set l₂ := streamlineRHS hmesh h θ β₂ hβ₂ F₂ hF₂
  let L₁ : FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ] ℝ := l₁ - a₁ g₁ + b₁ g₂
  let L₂ : FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ] ℝ := l₂ - a₂ g₂ + b₂ g₁
  let W := zeroOnSubsetSubmodule hmesh Γ₁ × zeroOnSubsetSubmodule hmesh Γ₂
  let incl : W →ₗ[ℝ]
      FiniteElement.ConformingScalarFE hmesh 1 × FiniteElement.ConformingScalarFE hmesh 1 :=
    (zeroOnSubsetSubmodule hmesh Γ₁).subtype.prodMap (zeroOnSubsetSubmodule hmesh Γ₂).subtype
  let B₀ := coupledStreamlineForm hmesh eps h θ β₁ β₂ hβ₁ hβ₂ hβ₁b hβ₂b f₁ f₂ hf₁ hf₂ hβf₁ hβf₂
    φ₁ φ₂ hφ₁ hφ₂
  let B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (B₀ (incl u)).comp incl
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp [map_add]
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by simp [map_smul] }
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ L₁ v.1.1 + L₂ v.2.1
      map_add' := fun v₁ v₂ ↦ by
        change L₁ (v₁.1.1 + v₂.1.1) + L₂ (v₁.2.1 + v₂.2.1) =
          (L₁ v₁.1.1 + L₂ v₁.2.1) + (L₁ v₂.1.1 + L₂ v₂.2.1)
        rw [map_add, map_add]; ring
      map_smul' := fun r v ↦ by
        change L₁ (r • v.1.1) + L₂ (r • v.2.1) = r • (L₁ v.1.1 + L₂ v.2.1)
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring }
  obtain ⟨w, hw, huniq⟩ := FiniteElement.existsUnique_bilinear_eq_of_definite B hdef L
  have hshift_iff : ∀ u : affineTrialSpace hmesh Γ₁ g₁ × affineTrialSpace hmesh Γ₂ g₂,
      ((∀ v₁ ∈ zeroOnSubsetSubmodule hmesh Γ₁, a₁ u.1.1 v₁ - b₁ u.2.1 v₁ = l₁ v₁) ∧
        (∀ v₂ ∈ zeroOnSubsetSubmodule hmesh Γ₂, a₂ u.2.1 v₂ - b₂ u.1.1 v₂ = l₂ v₂)) ↔
      ∀ v : W, B ⟨⟨u.1.1 - g₁, u.1.2⟩, ⟨u.2.1 - g₂, u.2.2⟩⟩ v = L v := by
    intro u
    have heq1 : u.1.1 = g₁ + (u.1.1 - g₁) := (add_sub_cancel g₁ u.1.1).symm
    have heq2 : u.2.1 = g₂ + (u.2.1 - g₂) := (add_sub_cancel g₂ u.2.1).symm
    have hBL : ∀ (w₁ : zeroOnSubsetSubmodule hmesh Γ₁) (w₂ : zeroOnSubsetSubmodule hmesh Γ₂)
        (v₁ : zeroOnSubsetSubmodule hmesh Γ₁) (v₂ : zeroOnSubsetSubmodule hmesh Γ₂),
        B ⟨w₁, w₂⟩ ⟨v₁, v₂⟩ = L ⟨v₁, v₂⟩ ↔
          (a₁ w₁.1 v₁.1 - b₁ w₂.1 v₁.1) + (a₂ w₂.1 v₂.1 - b₂ w₁.1 v₂.1) =
            (l₁ v₁.1 - a₁ g₁ v₁.1 + b₁ g₂ v₁.1) + (l₂ v₂.1 - a₂ g₂ v₂.1 + b₂ g₁ v₂.1) :=
      fun _ _ _ _ ↦ Iff.rfl
    constructor
    · rintro ⟨h1, h2⟩ ⟨v₁, v₂⟩
      rw [hBL]
      have hv1 := h1 v₁.1 v₁.2
      have hv2 := h2 v₂.1 v₂.2
      rw [heq1, heq2, map_add, map_add] at hv1 hv2
      simp only [LinearMap.add_apply] at hv1 hv2
      linarith
    · intro hall
      refine ⟨fun v₁ hv₁ ↦ ?_, fun v₂ hv₂ ↦ ?_⟩
      · have h0 := (hBL _ _ ⟨v₁, hv₁⟩ 0).mp (hall ⟨⟨v₁, hv₁⟩, 0⟩)
        simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, add_zero] at h0
        rw [heq1, heq2, map_add, map_add]
        simp only [LinearMap.add_apply]
        linarith
      · have h0 := (hBL _ _ 0 ⟨v₂, hv₂⟩).mp (hall ⟨0, ⟨v₂, hv₂⟩⟩)
        simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, zero_add] at h0
        rw [heq1, heq2, map_add, map_add]
        simp only [LinearMap.add_apply]
        linarith
  refine ⟨(affineTrialEquiv hmesh Γ₁ g₁ w.1, affineTrialEquiv hmesh Γ₂ g₂ w.2),
    (hshift_iff _).mpr (by simpa [affineTrialEquiv_apply] using hw), fun u' hu' ↦ ?_⟩
  have hw' := huniq ⟨⟨u'.1.1 - g₁, u'.1.2⟩, ⟨u'.2.1 - g₂, u'.2.2⟩⟩ ((hshift_iff u').mp hu')
  ext x
  · have h1 : (u'.1.1 - g₁) x = w.1.1 x := congrArg (fun p : W ↦ p.1.1 x) hw'
    change u'.1.1 x = (g₁ + w.1.1) x
    simp only [FiniteElement.ConformingFE.coe_sub, FiniteElement.ConformingFE.coe_add,
      Pi.sub_apply, Pi.add_apply] at h1 ⊢
    linarith
  · have h2 : (u'.2.1 - g₂) x = w.2.1 x := congrArg (fun p : W ↦ p.2.1 x) hw'
    change u'.2.1 x = (g₂ + w.2.1) x
    simp only [FiniteElement.ConformingFE.coe_sub, FiniteElement.ConformingFE.coe_add,
      Pi.sub_apply, Pi.add_apply] at h2 ⊢
    linarith

/-- **Single-Equation Strong-to-Weak Streamline Diffusion Identity**
(Eqs. (11)–(16)): if `u₁_cl, u₂_cl` are
classical $C^2$ solutions satisfying the linearized convection-diffusion PDE
`-eps * Δ u₁_cl x + ⟪β₁₀, ∇ u₁_cl x⟫ * f₁ x + φ₁ x * u₁_cl x = F₁ x + φ₁ x * u₂_cl x` on `Ω`
with constant frozen direction `β₁₀`, and `u₁, u₂` are conforming $P_1$ finite element functions
representing `(u₁_cl, u₂_cl)` on `Ω` and on boundary facets, then
`a₁(u₁, v₁) - b₁(u₂, v₁) = l₁(v₁) + eps * J_int(u₁_cl, v₁)`, where `J_int` is the interior-facet
streamline-gradient jump residual (which vanishes identically when `θ = 0` or `eps = 0`). -/
theorem streamlineBilin_sub_couplingBilin_eq_streamlineRHS_of_classical
    {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (β₁₀ : Euc2)
    (hβ₁ : AEStronglyMeasurable (fun _ : Euc2 ↦ β₁₀) (volume.restrict Ω))
    (hβ₁b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable (fun _ : Euc2 ↦ β₁₀)
        ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    {f₁ : Euc2 → ℝ} (hf₁ : AEStronglyMeasurable f₁ (volume.restrict Ω))
    (hβf₁ : IntegrableOn (fun x ↦ ‖(fun _ : Euc2 ↦ β₁₀) x‖ * |f₁ x|) Ω volume)
    {φ₁ : Euc2 → ℝ} (hφ₁ : IntegrableOn φ₁ Ω volume)
    {F₁ : Euc2 → ℝ} (hF₁ : IntegrableOn F₁ Ω volume)
    {u₁_cl u₂_cl : Euc2 → ℝ} (hu₁_cl : ContDiff ℝ 2 u₁_cl)
    (hpde : ∀ x ∈ Ω,
      -eps * Δ u₁_cl x + ⟪β₁₀, ∇ u₁_cl x⟫_ℝ * f₁ x + φ₁ x * u₁_cl x = F₁ x + φ₁ x * u₂_cl x)
    (u₁ u₂ v₁ : FiniteElement.ConformingScalarFE hmesh 1)
    (hu₁_eq : ∀ x ∈ Ω, u₁ x = u₁_cl x)
    (hu₂_eq : ∀ x ∈ Ω, u₂ x = u₂_cl x)
    (hu₁_grad : ∀ x ∈ Ω, u₁.grad x = ∇ u₁_cl x)
    (hu₁_bnd_grad : ∀ b, ∀ hb : b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      ∀ x ∈ FiniteElement.simplexFace b.1 b.2,
        ∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp hb).1
          (FiniteElement.ConformingFE.toSubmoduleLM u₁) : Euc2 → ℝ) x = ∇ u₁_cl x) :
    streamlineBilin hmesh eps h θ (fun _ ↦ β₁₀) hβ₁ hβ₁b f₁ hf₁ hβf₁ φ₁ hφ₁ u₁ v₁ -
        couplingBilin hmesh h θ (fun _ ↦ β₁₀) hβ₁ φ₁ hφ₁ u₂ v₁ =
      streamlineRHS hmesh h θ (fun _ ↦ β₁₀) hβ₁ F₁ hF₁ v₁ +
        eps * ∑ b ∈ (FiniteElement.interiorMeshFacets Ω mesh).attach,
          ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
            (θ * h * streamlineNu β₁₀ *
              ⟪β₁₀, ∇ (FiniteElement.localPolyRep
                (FiniteElement.mem_interiorMeshFacets_iff.mp b.2).1
                (FiniteElement.ConformingFE.toSubmoduleLM v₁) : Euc2 → ℝ) x⟫_ℝ) *
            ⟪∇ u₁_cl x, FiniteElement.simplexOutwardNormal b.1.1 b.1.2⟫_ℝ ∂μHE[1] := by
  have hibp := green_viscous_streamline_ibp_of_const_dir hmesh eps h θ β₁₀ hu₁_cl v₁
  have hconv := convection_streamline_identity hmesh h θ hβ₁ hf₁ hβf₁ hφ₁ u₁ v₁
  have hrhs_split :
      streamlineRHS hmesh h θ (fun _ ↦ β₁₀) hβ₁ F₁ hF₁ v₁ +
        couplingBilin hmesh h θ (fun _ ↦ β₁₀) hβ₁ φ₁ hφ₁ u₂ v₁ =
      ∫ x in Ω, (F₁ x + φ₁ x * u₂_cl x) *
        streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x := by
    have h1 := integrableOn_mul_streamlineTest hmesh h θ hβ₁ hF₁ v₁
    have h2 := integrableOn_mul_streamlineTest hmesh h θ hβ₁
      (integrableOn_mul_scalarVal hmesh hφ₁ u₂) v₁
    rw [streamlineRHS_def, couplingBilin_def, ← integral_add h1 h2]
    exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦ by
      rw [hu₂_eq x hx]; ring
  have hlhs_int :
      ∫ x in Ω, (-eps * Δ u₁_cl x + ⟪β₁₀, ∇ u₁_cl x⟫_ℝ * f₁ x + φ₁ x * u₁_cl x) *
        streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x =
      -eps * (∫ x in Ω, Δ u₁_cl x * streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x) +
        (∫ x in Ω, (⟪β₁₀, u₁.grad x⟫_ℝ * f₁ x + φ₁ x * u₁ x) *
          streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x) := by
    have hint_lap : IntegrableOn (fun x ↦ Δ u₁_cl x *
        streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x) Ω volume :=
      integrableOn_mul_streamlineTest hmesh h θ hβ₁
        ((continuous_laplacian_of_contDiff hu₁_cl).continuousOn.integrableOn_compact
          hmesh.isCompact_closure |>.mono_set subset_closure) v₁
    have hint_conv : IntegrableOn (fun x ↦ (⟪β₁₀, u₁.grad x⟫_ℝ * f₁ x + φ₁ x * u₁ x) *
        streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x) Ω volume := by
      have h1 := integrableOn_streamlineTensor_term hmesh h θ hβ₁ hf₁ hβf₁ u₁ v₁
      have h2 := integrableOn_convection_term hmesh hβ₁ hf₁ hβf₁ u₁ v₁
      have h3 := integrableOn_mul_streamlineTest hmesh h θ hβ₁
        (integrableOn_mul_scalarVal hmesh hφ₁ u₁) v₁
      have heq : (fun x ↦ (⟪β₁₀, u₁.grad x⟫_ℝ * f₁ x + φ₁ x * u₁ x) *
          streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x) =
          fun x ↦ ((θ * h * streamlineNu β₁₀) *
            ((u₁.grad x).ofLp ⬝ᵥ (streamlineTensor (fun _ ↦ β₁₀) f₁ x).mulVec (v₁.grad x).ofLp) +
            ⟪β₁₀, u₁.grad x⟫_ℝ * f₁ x * v₁ x) +
            φ₁ x * u₁ x * streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x := by
        ext x; rw [dotProduct_streamlineTensor_mulVec, streamlineTest_def]; ring
      rw [heq]; exact (h1.add h2).add h3
    have hpt : (fun x ↦ (-eps * Δ u₁_cl x + ⟪β₁₀, ∇ u₁_cl x⟫_ℝ * f₁ x + φ₁ x * u₁_cl x) *
          streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x) =ᵐ[volume.restrict Ω]
        fun x ↦ (-eps) * (Δ u₁_cl x * streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x) +
          (⟪β₁₀, u₁.grad x⟫_ℝ * f₁ x + φ₁ x * u₁ x) *
            streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x := by
      refine (ae_restrict_iff' hmesh.isOpen.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
      dsimp only
      rw [hu₁_eq x hx, hu₁_grad x hx]; ring
    rw [integral_congr_ae hpt, integral_add (hint_lap.const_mul (-eps)) hint_conv,
      integral_const_mul]
  have hpde_int :
      (∫ x in Ω, (-eps * Δ u₁_cl x + ⟪β₁₀, ∇ u₁_cl x⟫_ℝ * f₁ x + φ₁ x * u₁_cl x) *
        streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x) =
      ∫ x in Ω, (F₁ x + φ₁ x * u₂_cl x) *
        streamlineTest hmesh h θ (fun _ ↦ β₁₀) v₁ x :=
    setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦ by rw [hpde x hx]
  have hdiff_split :
      (∫ x in Ω, (u₁.grad x).ofLp ⬝ᵥ
        (stabilizedDiffTensor eps h θ (fun _ ↦ β₁₀) f₁ x).mulVec (v₁.grad x).ofLp) =
      eps * (∫ x in Ω, ⟪∇ u₁_cl x, v₁.grad x⟫_ℝ) +
      (∫ x in Ω, (θ * h * streamlineNu β₁₀) *
        ((u₁.grad x).ofLp ⬝ᵥ (streamlineTensor (fun _ ↦ β₁₀) f₁ x).mulVec (v₁.grad x).ofLp)) := by
    have h1 : IntegrableOn (fun x ↦ eps * ⟪∇ u₁_cl x, v₁.grad x⟫_ℝ) Ω volume := by
      have hbase := integrableOn_stabilizedDiffTensor_term hmesh eps h 0 hβ₁ hf₁ hβf₁ u₁ v₁
      refine hbase.congr_fun (fun x hx ↦ ?_) hmesh.isOpen.measurableSet
      dsimp only
      rw [dotProduct_stabilizedDiffTensor_mulVec, ← hu₁_grad x hx]
      ring
    have h2 := integrableOn_streamlineTensor_term hmesh h θ hβ₁ hf₁ hβf₁ u₁ v₁
    have hpt : (fun x ↦ (u₁.grad x).ofLp ⬝ᵥ
          (stabilizedDiffTensor eps h θ (fun _ ↦ β₁₀) f₁ x).mulVec (v₁.grad x).ofLp)
          =ᵐ[volume.restrict Ω]
        fun x ↦ eps * ⟪∇ u₁_cl x, v₁.grad x⟫_ℝ + (θ * h * streamlineNu β₁₀) *
          ((u₁.grad x).ofLp ⬝ᵥ (streamlineTensor (fun _ ↦ β₁₀) f₁ x).mulVec (v₁.grad x).ofLp) := by
      refine (ae_restrict_iff' hmesh.isOpen.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
      dsimp only
      rw [dotProduct_stabilizedDiffTensor_mulVec, dotProduct_streamlineTensor_mulVec,
        ← hu₁_grad x hx]
    rw [integral_congr_ae hpt, integral_add h1 h2, integral_const_mul]
  have hbnd_congr :
      (∑ b ∈ (FiniteElement.boundaryMeshFacets Ω mesh).attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (v₁ x + θ * h * streamlineNu β₁₀ *
            ⟪β₁₀, ∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp b.2).1
              (FiniteElement.ConformingFE.toSubmoduleLM v₁) : Euc2 → ℝ) x⟫_ℝ) *
          ⟪∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp b.2).1
            (FiniteElement.ConformingFE.toSubmoduleLM u₁) : Euc2 → ℝ) x,
            FiniteElement.simplexOutwardNormal b.1.1 b.1.2⟫_ℝ ∂μHE[1]) =
      ∑ b ∈ (FiniteElement.boundaryMeshFacets Ω mesh).attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (v₁ x + θ * h * streamlineNu β₁₀ *
            ⟪β₁₀, ∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp b.2).1
              (FiniteElement.ConformingFE.toSubmoduleLM v₁) : Euc2 → ℝ) x⟫_ℝ) *
          ⟪∇ u₁_cl x, FiniteElement.simplexOutwardNormal b.1.1 b.1.2⟫_ℝ ∂μHE[1] := by
    refine Finset.sum_congr rfl fun b _ ↦ setIntegral_congr_fun
      (FiniteElement.measurableSet_simplexFace b.1.1 b.1.2) fun x hx ↦ ?_
    rw [hu₁_bnd_grad b.1 b.2 x hx]
  rw [streamlineBilin_def, hdiff_split, hbnd_congr]
  linarith

/-- **Coupled Strong-to-Weak Galerkin Consistency Theorem**
(Eq. (10) → Eq. (17) at `θ = 0`): any
classical $C^2$ solution `(u₁_cl, u₂_cl)` of `IsLinearizedClassicalSolution` on `Ω` with constant
frozen directions `β₁₀, β₂₀` that is represented by conforming $P_1$ functions `(u₁, u₂)`
satisfies the monolithic coupled variational equation
`coupledStreamlineForm ... (u₁, u₂) v = coupledStreamlineRHS ... v` for every test pair `v`. -/
theorem coupledStreamlineWeakForm_of_classical_galerkin
    {Ω G D : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h : ℝ)
    (β₁₀ β₂₀ : Euc2)
    (hβ₁ : AEStronglyMeasurable (fun _ : Euc2 ↦ β₁₀) (volume.restrict Ω))
    (hβ₂ : AEStronglyMeasurable (fun _ : Euc2 ↦ β₂₀) (volume.restrict Ω))
    (hβ₁b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable (fun _ : Euc2 ↦ β₁₀)
        ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (hβ₂b : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable (fun _ : Euc2 ↦ β₂₀)
        ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    {f₁ f₂ : Euc2 → ℝ}
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict Ω))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict Ω))
    (hβf₁ : IntegrableOn (fun x ↦ ‖(fun _ : Euc2 ↦ β₁₀) x‖ * |f₁ x|) Ω volume)
    (hβf₂ : IntegrableOn (fun x ↦ ‖(fun _ : Euc2 ↦ β₂₀) x‖ * |f₂ x|) Ω volume)
    {φ₁ φ₂ K₁ K₂ lam R : Euc2 → ℝ}
    (hφ₁ : IntegrableOn φ₁ Ω volume)
    (hφ₂ : IntegrableOn φ₂ Ω volume)
    (hF₁ : IntegrableOn (fun x ↦ K₁ x + lam x * R x) Ω volume)
    (hF₂ : IntegrableOn (fun x ↦ K₂ x + φ₂ x * R x) Ω volume)
    {u₁_cl u₂_cl : Euc2 → ℝ} (hu₁_cl : ContDiff ℝ 2 u₁_cl) (hu₂_cl : ContDiff ℝ 2 u₂_cl)
    (hlin : IsLinearizedClassicalSolution Ω G D eps φ₁ φ₂ lam R K₁ K₂ f₁ f₂
      (fun _ ↦ β₁₀) (fun _ ↦ β₂₀) u₁_cl u₂_cl)
    (u₁ u₂ : FiniteElement.ConformingScalarFE hmesh 1)
    (hu₁_eq : ∀ x ∈ Ω, u₁ x = u₁_cl x)
    (hu₂_eq : ∀ x ∈ Ω, u₂ x = u₂_cl x)
    (hu₁_grad : ∀ x ∈ Ω, u₁.grad x = ∇ u₁_cl x)
    (hu₂_grad : ∀ x ∈ Ω, u₂.grad x = ∇ u₂_cl x)
    (hu₁_bnd_grad : ∀ b, ∀ hb : b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      ∀ x ∈ FiniteElement.simplexFace b.1 b.2,
        ∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp hb).1
          (FiniteElement.ConformingFE.toSubmoduleLM u₁) : Euc2 → ℝ) x = ∇ u₁_cl x)
    (hu₂_bnd_grad : ∀ b, ∀ hb : b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      ∀ x ∈ FiniteElement.simplexFace b.1 b.2,
        ∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp hb).1
          (FiniteElement.ConformingFE.toSubmoduleLM u₂) : Euc2 → ℝ) x = ∇ u₂_cl x)
    (v : FiniteElement.ConformingScalarFE hmesh 1 × FiniteElement.ConformingScalarFE hmesh 1) :
    coupledStreamlineForm hmesh eps h 0 (fun _ ↦ β₁₀) (fun _ ↦ β₂₀) hβ₁ hβ₂ hβ₁b hβ₂b
        f₁ f₂ hf₁ hf₂ hβf₁ hβf₂ φ₁ φ₂ hφ₁ hφ₂ (u₁, u₂) v =
      coupledStreamlineRHS hmesh h 0 (fun _ ↦ β₁₀) (fun _ ↦ β₂₀) hβ₁ hβ₂
        (fun x ↦ K₁ x + lam x * R x) (fun x ↦ K₂ x + φ₂ x * R x) hF₁ hF₂ v := by
  have heq1 := streamlineBilin_sub_couplingBilin_eq_streamlineRHS_of_classical
    hmesh eps h 0 β₁₀ hβ₁ hβ₁b hf₁ hβf₁ hφ₁ hF₁ hu₁_cl hlin.2.2.1 u₁ u₂ v.1
    hu₁_eq hu₂_eq hu₁_grad hu₁_bnd_grad
  have heq2 := streamlineBilin_sub_couplingBilin_eq_streamlineRHS_of_classical
    hmesh eps h 0 β₂₀ hβ₂ hβ₂b hf₂ hβf₂ hφ₂ hF₂ hu₂_cl hlin.2.2.2.1 u₂ u₁ v.2
    hu₂_eq hu₁_eq hu₂_grad hu₂_bnd_grad
  simp only [zero_mul, integral_zero, Finset.sum_const_zero, mul_zero, add_zero] at heq1 heq2
  rw [coupledStreamlineForm_def, coupledStreamlineRHS_def, heq1, heq2]

end CoupledWellPosedness

end Papers.arxiv_2310_02966

end
