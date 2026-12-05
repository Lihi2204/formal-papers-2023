module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.VariationalRobinBVP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# First Variation Identity and Global Optimality for Least-Squares Robin–Poisson BVPs

Variation expansion, integration-by-parts decomposition, and global optimality sufficiency for
Section 2.1 and Section 2.4 of `arXiv:2303.15459`:

1. `weightedFunctionalJ_variation_identity`: quadratic expansion, exact derivative at `ε = 0`, and
   Gauss–Green residual formula.
2. `isGlobalMin_weightedFunctionalJ_of_isWeightedRobinSolution` and
   `isGlobalMin_functionalJ_of_isConstantRobinSolution`: global optimality over `C²`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open MeasureTheory Set Metric
open scoped Gradient InnerProductSpace Laplacian Matrix Matrix.Norms.Frobenius

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

section VariationAndOptimality

private lemma contDiff_coord {r : WithTop ℕ∞} {f : E2 → E2} (hf : ContDiff ℝ r f) (k : Fin 2) :
    ContDiff ℝ r (fun y ↦ f y k) :=
  (EuclideanSpace.proj k : E2 →L[ℝ] ℝ).contDiff.comp hf

private lemma contDiff_matCol {r : WithTop ℕ∞} {P : E2 → M2} (hP : ContDiff ℝ r P) (k : Fin 2) :
    ContDiff ℝ r (fun y ↦ matCol (P y) k) := by
  let L : M2 →L[ℝ] E2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) j))
  have hL : (fun y ↦ matCol (P y) k) = L ∘ P := by
    ext y j
    simp [matCol_apply, L]
    rfl
  rw [hL]
  exact L.contDiff.comp hP

private lemma gradient_apply_eq_fderiv {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient v x i = fderiv ℝ v x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]

private lemma fderivDivergence_gradient_eq_laplacian {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (gradient v) x = Δ v x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [fderivDivergence_apply,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : (fun y ↦ gradient v y j) =
      fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin n) ℝ j) := by
    funext y; rw [EuclideanSpace.basisFun_apply, gradient_apply_eq_fderiv]
  rw [hcoord, EuclideanSpace.basisFun_apply]

private lemma fderivDivergence_smul_eq {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiff ℝ 1 φ) (hF : ContDiff ℝ 1 F) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ φ y • F y) x =
      ⟪gradient φ x, F x⟫_ℝ + φ x * fderivDivergence F x := by
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ (φ y • F y) j) x (EuclideanSpace.single j 1) =
        fderiv ℝ φ x (EuclideanSpace.single j 1) * F x j +
          φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := by
    intro j
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      (qj.contDiff.comp hF).differentiable one_ne_zero x
    have hfun : (fun y ↦ (φ y • F y) j) =
        fun y ↦ ContinuousLinearMap.mul ℝ ℝ (φ y) (F y j) := rfl
    rw [hfun, (ContinuousLinearMap.mul ℝ ℝ).fderiv_of_bilinear hφd hFj]
    simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.mul_apply']
    ring
  rw [fderivDivergence_apply, fderivDivergence_apply]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [star_trivial]
  change fderiv ℝ φ x (EuclideanSpace.single j 1) * F x j = F x j * gradient φ x j
  rw [gradient_apply_eq_fderiv, mul_comm]

private lemma jacobianMatrix2_add_smul_sub_sq {m η : E2 → E2} {x : E2}
    (hm : DifferentiableAt ℝ m x) (hη : DifferentiableAt ℝ η x) {P : M2} (hP : P.IsSymm)
    (ε : ℝ) :
    ‖jacobianMatrix2 (fun y ↦ m y + ε • η y) x - P‖ ^ 2 =
      ‖jacobianMatrix2 m x - P‖ ^ 2 +
        2 * ε * ∑ k : Fin 2,
          ⟪gradient (fun y ↦ m y k) x - matCol P k, gradient (fun y ↦ η y k) x⟫_ℝ +
        ε ^ 2 * ‖jacobianMatrix2 η x‖ ^ 2 := by
  have hfun_comp : ∀ k : Fin 2, (fun y ↦ (m y + ε • η y) k) =
      (fun y ↦ m y k) + ε • (fun y ↦ η y k) := fun _ ↦ rfl
  rw [frobenius_norm_sq_jacobianMatrix2_sub_eq_sum _ x hP,
    frobenius_norm_sq_jacobianMatrix2_sub_eq_sum _ x hP,
    frobenius_norm_sq_jacobianMatrix2_eq_sum]
  have hterm : ∀ k : Fin 2,
      ‖gradient (fun y ↦ (m y + ε • η y) k) x - matCol P k‖ ^ 2 =
        ‖gradient (fun y ↦ m y k) x - matCol P k‖ ^ 2 +
          2 * ε * ⟪gradient (fun y ↦ m y k) x - matCol P k, gradient (fun y ↦ η y k) x⟫_ℝ +
          ε ^ 2 * ‖gradient (fun y ↦ η y k) x‖ ^ 2 := by
    intro k
    let pk : E2 →L[ℝ] ℝ := EuclideanSpace.proj k
    have hmk : DifferentiableAt ℝ (fun y ↦ m y k) x := pk.differentiableAt.comp x hm
    have hηk : DifferentiableAt ℝ (fun y ↦ η y k) x := pk.differentiableAt.comp x hη
    rw [hfun_comp k, TauCeti.gradient_add hmk (hηk.const_smul ε),
      TauCeti.gradient_const_smul ε, RCLike.conj_to_real, add_sub_right_comm, norm_add_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma fderivDivergence_sub {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    (pj.contDiff.comp hF).differentiable one_ne_zero x
  have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
    (pj.contDiff.comp hG).differentiable one_ne_zero x
  have hfun : (fun y ↦ (F y - G y) j) = fun y ↦ F y j - G y j := rfl
  rw [hfun, fderiv_fun_sub hFj hGj, sub_apply]

private lemma integrableOn_interior_of_continuousOn {Ω : Set E2} (hbdd : Bornology.IsBounded Ω)
    {g : E2 → ℝ} (hg : ContinuousOn g (closure Ω)) : IntegrableOn g Ω volume :=
  (hg.integrableOn_compact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure)).mono_set
    subset_closure

private lemma integrableOn_boundary_of_continuousOn {Ω : Set E2} {D : GaussGreenBundle 2}
    (hbdd : Bornology.IsBounded Ω) (hgg : IsGaussGreenBoundaryDomain Ω D)
    {g : E2 → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    IntegrableOn g (frontier Ω) D.boundaryMeasure := by
  obtain ⟨-, -, -, hfin, -, -, -, -⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  have hfr_cpt : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hbdd.closure.subset frontier_subset_closure)
  obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hg
  refine Integrable.mono' (integrable_const C)
    (hg.aestronglyMeasurable isClosed_frontier.measurableSet) ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  exact hC x hx

private lemma setIntegral_add₃ {μ : Measure E2} {s : Set E2} {f g h : E2 → ℝ}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) (hh : IntegrableOn h s μ) :
    ∫ x in s, (f x + g x + h x) ∂μ =
      (∫ x in s, f x ∂μ) + (∫ x in s, g x ∂μ) + ∫ x in s, h x ∂μ := by
  have hfg : IntegrableOn (fun x ↦ f x + g x) s μ := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

private lemma hasDerivAt_quadratic_eval (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ + ε * c₁ + ε ^ 2 * c₂) c₁ 0 := by
  have hd1 : HasDerivAt (fun ε : ℝ ↦ c₀ + ε * c₁) c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add c₀
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * c₂) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂
  convert hd1.add hd2 using 1; simp

private lemma continuous_jacobianMatrix2 {f : E2 → E2} (hf : ContDiff ℝ 1 f) :
    Continuous (jacobianMatrix2 f) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [jacobianMatrix2_apply]
  exact ((contDiff_coord hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Full variation package for `weightedFunctionalJ`: exact quadratic expansion
`J(m + ε • η) = J(m) + ε δJ(m; η) + ε² Q(η)`, exact derivative `δJ(m; η)` at `ε = 0`, and
Gauss–Green integration-by-parts decomposition into interior and boundary residuals. -/
theorem weightedFunctionalJ_variation_identity
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {α : E2 → ℝ} {m η : E2 → E2} {P : E2 → M2} {b : E2 → E2}
    (hα : ContDiff ℝ 1 α) (hm : ContDiff ℝ 2 m) (hP : ContDiff ℝ 1 P)
    (hPsymm : ∀ x ∈ closure D.interiorSet, (P x).IsSymm)
    (hb : ContinuousOn b D.boundarySet) (hη : ContDiff ℝ 2 η) :
    (∀ ε : ℝ, weightedFunctionalJ D α (fun x ↦ m x + ε • η x) P b =
      weightedFunctionalJ D α m P b + ε * weightedFirstVariation D α m P b η +
        ε ^ 2 * weightedFunctionalJ D α η 0 0) ∧
    HasDerivAt (fun ε : ℝ ↦ weightedFunctionalJ D α (fun x ↦ m x + ε • η x) P b)
      (weightedFirstVariation D α m P b η) 0 ∧
    weightedFirstVariation D α m P b η =
      ∑ k : Fin 2,
        ((∫ x in D.boundarySet,
          η x k * ((1 - α x) * m x k + α x * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ -
            ((1 - α x) * b x k + α x * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ))
            ∂D.boundaryMeasure) -
          ∫ x in D.interiorSet,
            η x k * ((⟪gradient α x, gradient (fun y ↦ m y k) x⟫_ℝ + α x * Δ (fun y ↦ m y k) x) -
              (⟪matCol (P x) k, gradient α x⟫_ℝ +
                α x * fderivDivergence (fun y ↦ matCol (P y) k) x))) := by
  obtain ⟨-, hbd_eq, -, hfin, -, hmeas_ν, hunit_ν, -⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  have hcl : IsCompact (closure D.interiorSet) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hfr_cpt : IsCompact (frontier D.interiorSet) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hbdd.closure.subset frontier_subset_closure)
  have hm1 : ContDiff ℝ 1 m := hm.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hexp : ∀ ε : ℝ, weightedFunctionalJ D α (fun x ↦ m x + ε • η x) P b =
      weightedFunctionalJ D α m P b + ε * weightedFirstVariation D α m P b η +
        ε ^ 2 * weightedFunctionalJ D α η 0 0 := by
    intro ε
    let gI0 : E2 → ℝ := fun x ↦ α x * ‖jacobianMatrix2 m x - P x‖ ^ 2
    let gI1 : E2 → ℝ := fun x ↦
      α x * ∑ k : Fin 2, ⟪gradient (fun y ↦ m y k) x - matCol (P x) k,
        gradient (fun y ↦ η y k) x⟫_ℝ
    let gI2 : E2 → ℝ := fun x ↦ α x * ‖jacobianMatrix2 η x‖ ^ 2
    have hgI0 : IntegrableOn gI0 D.interiorSet volume :=
      integrableOn_interior_of_continuousOn hbdd
        (hα.continuous.mul
          (((continuous_jacobianMatrix2 hm1).sub hP.continuous).norm.pow 2)).continuousOn
    have hgI1 : IntegrableOn gI1 D.interiorSet volume := by
      refine integrableOn_interior_of_continuousOn hbdd
        (hα.continuous.mul (continuous_finsetSum _ fun k _ ↦ ?_)).continuousOn
      have hgm := (contDiff_coord hm1 k).continuous_gradient one_ne_zero
      have hgη := (contDiff_coord hη1 k).continuous_gradient one_ne_zero
      exact (hgm.sub (contDiff_matCol hP k).continuous).inner (𝕜 := ℝ) hgη
    have hgI2 : IntegrableOn gI2 D.interiorSet volume :=
      integrableOn_interior_of_continuousOn hbdd
        (hα.continuous.mul ((continuous_jacobianMatrix2 hη1).norm.pow 2)).continuousOn
    have hI_pt : ∀ x ∈ D.interiorSet,
        α x * ‖jacobianMatrix2 (fun y ↦ m y + ε • η y) x - P x‖ ^ 2 =
          gI0 x + (2 * ε) * gI1 x + ε ^ 2 * gI2 x := fun x hx ↦ by
      rw [jacobianMatrix2_add_smul_sub_sq (hm1.differentiable one_ne_zero x)
        (hη1.differentiable one_ne_zero x) (hPsymm x (subset_closure hx)) ε]
      dsimp only [gI0, gI1, gI2]; ring
    have hI_int :
        ∫ x in D.interiorSet, α x * ‖jacobianMatrix2 (fun x ↦ m x + ε • η x) x - P x‖ ^ 2 =
          (∫ x in D.interiorSet, gI0 x) + (2 * ε) * (∫ x in D.interiorSet, gI1 x) +
            ε ^ 2 * (∫ x in D.interiorSet, gI2 x) := by
      rw [setIntegral_congr_fun hopen.measurableSet hI_pt,
        setIntegral_add₃ hgI0 (hgI1.const_mul (2 * ε)) (hgI2.const_mul (ε ^ 2)),
        integral_const_mul, integral_const_mul]
    let gB0 : E2 → ℝ := fun x ↦ (1 - α x) * ‖m x - b x‖ ^ 2
    let gB1 : E2 → ℝ := fun x ↦ (1 - α x) * ⟪m x - b x, η x⟫_ℝ
    let gB2 : E2 → ℝ := fun x ↦ (1 - α x) * ‖η x‖ ^ 2
    have h1α : ContinuousOn (fun x ↦ 1 - α x) (frontier D.interiorSet) :=
      (continuous_const.sub hα.continuous).continuousOn
    have hm_b : ContinuousOn (fun x ↦ m x - b x) (frontier D.interiorSet) :=
      hm1.continuous.continuousOn.sub (hbd_eq ▸ hb)
    have hgB0 : IntegrableOn gB0 D.boundarySet D.boundaryMeasure :=
      hbd_eq ▸ integrableOn_boundary_of_continuousOn hbdd hgg (h1α.mul (hm_b.norm.pow 2))
    have hgB1 : IntegrableOn gB1 D.boundarySet D.boundaryMeasure :=
      hbd_eq ▸ integrableOn_boundary_of_continuousOn hbdd hgg
        (h1α.mul (hm_b.inner (𝕜 := ℝ) hη1.continuous.continuousOn))
    have hgB2 : IntegrableOn gB2 D.boundarySet D.boundaryMeasure :=
      hbd_eq ▸ integrableOn_boundary_of_continuousOn hbdd hgg
        (h1α.mul (hη1.continuous.continuousOn.norm.pow 2))
    have hB_pt : ∀ x ∈ D.boundarySet,
        (1 - α x) * ‖(m x + ε • η x) - b x‖ ^ 2 = gB0 x + (2 * ε) * gB1 x + ε ^ 2 * gB2 x := by
      intro x _
      rw [show (m x + ε • η x) - b x = (m x - b x) + ε • η x by abel, norm_add_sq_real,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      dsimp only [gB0, gB1, gB2]; ring
    have hB_int :
        ∫ x in D.boundarySet, (1 - α x) * ‖(m x + ε • η x) - b x‖ ^ 2 ∂D.boundaryMeasure =
          (∫ x in D.boundarySet, gB0 x ∂D.boundaryMeasure) +
            (2 * ε) * (∫ x in D.boundarySet, gB1 x ∂D.boundaryMeasure) +
            ε ^ 2 * (∫ x in D.boundarySet, gB2 x ∂D.boundaryMeasure) := by
      rw [setIntegral_congr_fun (hbd_eq ▸ isClosed_frontier.measurableSet) hB_pt,
        setIntegral_add₃ hgB0 (hgB1.const_mul (2 * ε)) (hgB2.const_mul (ε ^ 2)),
        integral_const_mul, integral_const_mul]
    simp_rw [weightedFunctionalJ_apply, weightedFirstVariation_apply, Pi.zero_apply, sub_zero]
    rw [hI_int, hB_int]; dsimp only [gI0, gI1, gI2, gB0, gB1, gB2]; ring
  refine ⟨hexp, ?_, ?_⟩
  · simp_rw [funext hexp]; exact hasDerivAt_quadratic_eval _ _ _
  · have hI_sum :
        (∫ x in D.interiorSet, α x * ∑ k : Fin 2,
            ⟪gradient (fun y ↦ m y k) x - matCol (P x) k, gradient (fun y ↦ η y k) x⟫_ℝ) =
          ∑ k : Fin 2, ∫ x in D.interiorSet,
            ⟪gradient (fun y ↦ η y k) x,
              α x • (gradient (fun y ↦ m y k) x - matCol (P x) k)⟫_ℝ := by
      have hpt : (fun x ↦ α x * ∑ k : Fin 2,
            ⟪gradient (fun y ↦ m y k) x - matCol (P x) k, gradient (fun y ↦ η y k) x⟫_ℝ) =
          fun x ↦ ∑ k : Fin 2,
            ⟪gradient (fun y ↦ η y k) x,
              α x • (gradient (fun y ↦ m y k) x - matCol (P x) k)⟫_ℝ := by
        ext x; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right, real_inner_comm]
      rw [hpt, integral_finsetSum]
      intro k _
      have hgm := (contDiff_coord hm1 k).continuous_gradient one_ne_zero
      have hgη := (contDiff_coord hη1 k).continuous_gradient one_ne_zero
      exact ((hgη.inner (𝕜 := ℝ) (hα.continuous.smul (hgm.sub
        (contDiff_matCol hP k).continuous))).continuousOn.integrableOn_compact hcl).mono_set
        subset_closure
    have hB_sum :
        (∫ x in D.boundarySet, (1 - α x) * ⟪m x - b x, η x⟫_ℝ ∂D.boundaryMeasure) =
          ∑ k : Fin 2, ∫ x in D.boundarySet,
            η x k * ((1 - α x) * (m x k - b x k)) ∂D.boundaryMeasure := by
      have hpt : (fun x ↦ (1 - α x) * ⟪m x - b x, η x⟫_ℝ) =
          fun x ↦ ∑ k : Fin 2, η x k * ((1 - α x) * (m x k - b x k)) := by
        ext x; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by simp only [star_trivial, PiLp.sub_apply]; ring
      rw [hpt, integral_finsetSum]
      intro k _; rw [hbd_eq]
      exact integrableOn_boundary_of_continuousOn hbdd hgg
        ((contDiff_coord hη1 k).continuous.continuousOn.mul
          ((continuous_const.sub hα.continuous).continuousOn.mul
            ((contDiff_coord hm1 k).continuous.continuousOn.sub
              ((EuclideanSpace.proj k).continuous.comp_continuousOn (hbd_eq ▸ hb)))))
    rw [weightedFirstVariation_apply, hI_sum, hB_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmk2 : ContDiff ℝ 2 (fun y ↦ m y k) := contDiff_coord hm k
    have hηk1 : ContDiff ℝ 1 (fun y ↦ η y k) := contDiff_coord hη1 k
    have hpk1 : ContDiff ℝ 1 (fun y ↦ matCol (P y) k) := contDiff_matCol hP k
    have hgrad_m : ContDiff ℝ 1 (gradient (fun y ↦ m y k)) := hmk2.gradient_right (m := 1) le_rfl
    have hVk : ContDiff ℝ 1 (fun y ↦ α y • (gradient (fun z ↦ m z k) y - matCol (P y) k)) :=
      hα.smul (hgrad_m.sub hpk1)
    have hibp := integral_mul_fderivDivergence_add_integral_inner_gradient hbdd hgg hηk1 hVk
    have hdiv_eq : ∀ x,
        fderivDivergence (fun y ↦ α y • (gradient (fun z ↦ m z k) y - matCol (P y) k)) x =
          (⟪gradient α x, gradient (fun y ↦ m y k) x⟫_ℝ + α x * Δ (fun y ↦ m y k) x) -
            (⟪matCol (P x) k, gradient α x⟫_ℝ +
              α x * fderivDivergence (fun y ↦ matCol (P y) k) x) := fun x ↦ by
      rw [fderivDivergence_smul_eq hα (hgrad_m.sub hpk1) x, fderivDivergence_sub hgrad_m hpk1 x,
        fderivDivergence_gradient_eq_laplacian hmk2 x, inner_sub_right,
        real_inner_comm (matCol (P x) k) (gradient α x)]
      ring
    simp_rw [hdiv_eq] at hibp; rw [← hbd_eq] at hibp
    have hint_f1 : IntegrableOn (fun x ↦
        η x k * (α x * ⟪gradient (fun y ↦ m y k) x - matCol (P x) k, D.outwardNormal x⟫_ℝ))
        D.boundarySet D.boundaryMeasure := by
      have hg_cont : Continuous fun x ↦
          η x k * (α x * ‖gradient (fun y ↦ m y k) x - matCol (P x) k‖) :=
        ((contDiff_coord hη1 k).continuous.mul
          (hα.continuous.mul (hgrad_m.continuous.sub hpk1.continuous).norm))
      obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hg_cont.continuousOn
      have hmeas : Measurable fun x ↦
          η x k * (α x * ⟪gradient (fun y ↦ m y k) x - matCol (P x) k, D.outwardNormal x⟫_ℝ) :=
        (contDiff_coord hη1 k).continuous.measurable.mul (hα.continuous.measurable.mul
          ((continuous_inner (𝕜 := ℝ)).measurable.comp
            ((hgrad_m.continuous.sub hpk1.continuous).measurable.prodMk hmeas_ν)))
      rw [hbd_eq]; refine Integrable.mono' (integrable_const C) hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      have hle : |η x k * (α x * ⟪gradient (fun y ↦ m y k) x - matCol (P x) k,
          D.outwardNormal x⟫_ℝ)| ≤
          |η x k * (α x * ‖gradient (fun y ↦ m y k) x - matCol (P x) k‖)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          (abs_nonneg _)
        simpa [hunit_ν x hx, Real.norm_eq_abs] using
          abs_real_inner_le_norm (gradient (fun y ↦ m y k) x - matCol (P x) k) (D.outwardNormal x)
      simpa [Real.norm_eq_abs] using hle.trans (hC x hx)
    have hint_f2 : IntegrableOn (fun x ↦ η x k * ((1 - α x) * (m x k - b x k)))
        D.boundarySet D.boundaryMeasure :=
      hbd_eq ▸ integrableOn_boundary_of_continuousOn hbdd hgg
        ((contDiff_coord hη1 k).continuous.continuousOn.mul
          ((continuous_const.sub hα.continuous).continuousOn.mul
            ((contDiff_coord hm1 k).continuous.continuousOn.sub
              ((EuclideanSpace.proj k).continuous.comp_continuousOn (hbd_eq ▸ hb)))))
    have hbd_inner :
        (∫ y in D.boundarySet,
          η y k * ⟪α y • (gradient (fun z ↦ m z k) y - matCol (P y) k), D.outwardNormal y⟫_ℝ
            ∂D.boundaryMeasure) =
          ∫ x in D.boundarySet,
            η x k * (α x * ⟪gradient (fun y ↦ m y k) x - matCol (P x) k, D.outwardNormal x⟫_ℝ)
              ∂D.boundaryMeasure :=
      setIntegral_congr_fun (hbd_eq ▸ isClosed_frontier.measurableSet) fun x _ ↦ by
        rw [real_inner_smul_left]
    rw [hbd_inner] at hibp
    have hbd_add :
        (∫ x in D.boundarySet,
          η x k * (α x * ⟪gradient (fun y ↦ m y k) x - matCol (P x) k, D.outwardNormal x⟫_ℝ)
            ∂D.boundaryMeasure) +
        (∫ x in D.boundarySet, η x k * ((1 - α x) * (m x k - b x k)) ∂D.boundaryMeasure) =
          ∫ x in D.boundarySet,
            η x k * ((1 - α x) * m x k + α x * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ -
              ((1 - α x) * b x k + α x * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ))
              ∂D.boundaryMeasure := by
      rw [← integral_add hint_f1 hint_f2]
      refine setIntegral_congr_fun (hbd_eq ▸ isClosed_frontier.measurableSet) fun x _ ↦ ?_
      rw [inner_sub_left]; ring
    linarith

/-- Any `IsWeightedRobinSolution` with `0 ≤ α` on `Ω` and `α ≤ 1` on `∂Ω` has vanishing first
variation and is a global minimizer of `weightedFunctionalJ D α · P b` over `C²`. -/
theorem isGlobalMin_weightedFunctionalJ_of_isWeightedRobinSolution
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {α : E2 → ℝ} {m : E2 → E2} {P : E2 → M2} {b : E2 → E2}
    (hα : ContDiff ℝ 1 α) (hα_nn : ∀ x ∈ D.interiorSet, 0 ≤ α x)
    (hα_le : ∀ x ∈ D.boundarySet, α x ≤ 1)
    (hm : ContDiff ℝ 2 m) (hP : ContDiff ℝ 1 P)
    (hPsymm : ∀ x ∈ closure D.interiorSet, (P x).IsSymm)
    (hb : ContinuousOn b D.boundarySet) (hsol : IsWeightedRobinSolution D α P b m)
    (η : E2 → E2) (hη : ContDiff ℝ 2 η) :
    weightedFunctionalJ D α m P b ≤ weightedFunctionalJ D α (fun x ↦ m x + η x) P b ∧
      deriv (fun ε : ℝ ↦ weightedFunctionalJ D α (fun x ↦ m x + ε • η x) P b) 0 = 0 := by
  obtain ⟨-, hbd_eq, -, -, -, -, -, -⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  obtain ⟨hexp, hderiv, hibp⟩ :=
    weightedFunctionalJ_variation_identity hopen hbdd hgg hα hm hP hPsymm hb hη
  have hvar0 : weightedFirstVariation D α m P b η = 0 := by
    rw [hibp]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hI0 : (∫ x in D.interiorSet,
        η x k * ((⟪gradient α x, gradient (fun y ↦ m y k) x⟫_ℝ + α x * Δ (fun y ↦ m y k) x) -
          (⟪matCol (P x) k, gradient α x⟫_ℝ +
            α x * fderivDivergence (fun y ↦ matCol (P y) k) x))) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [hsol.interior_pde k x hx, sub_self, mul_zero]
    have hB0 : (∫ x in D.boundarySet,
        η x k * ((1 - α x) * m x k + α x * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ -
          ((1 - α x) * b x k + α x * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ))
          ∂D.boundaryMeasure) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [hsol.boundary_bc k x hx, sub_self, mul_zero]
    rw [hB0, hI0, sub_self]
  refine ⟨?_, by rw [hderiv.deriv, hvar0]⟩
  have h1 := hexp 1
  simp only [one_smul, one_mul, one_pow, hvar0, mul_zero, add_zero] at h1
  have hq := weightedFunctionalJ_nonneg hopen.measurableSet
    (hbd_eq ▸ isClosed_frontier.measurableSet) hα_nn hα_le η 0 0
  linarith

/-- Global optimality specialization for constant weight `α₀ ∈ [0, 1]` and
`IsConstantRobinSolution D α₀ P b m`. -/
theorem isGlobalMin_functionalJ_of_isConstantRobinSolution
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {α₀ : ℝ} (hα₀_nn : 0 ≤ α₀) (hα₀_le : α₀ ≤ 1)
    {m : E2 → E2} {P : E2 → M2} {b : E2 → E2}
    (hm : ContDiff ℝ 2 m) (hP : ContDiff ℝ 1 P)
    (hPsymm : ∀ x ∈ closure D.interiorSet, (P x).IsSymm)
    (hb : ContinuousOn b D.boundarySet) (hsol : IsConstantRobinSolution D α₀ P b m)
    (η : E2 → E2) (hη : ContDiff ℝ 2 η) :
    functionalJ D α₀ m P b ≤ functionalJ D α₀ (fun x ↦ m x + η x) P b ∧
      deriv (fun ε : ℝ ↦ functionalJ D α₀ (fun x ↦ m x + ε • η x) P b) 0 = 0 := by
  have h := isGlobalMin_weightedFunctionalJ_of_isWeightedRobinSolution hopen hbdd hgg
    contDiff_const (fun _ _ ↦ hα₀_nn) (fun _ _ ↦ hα₀_le) hm hP hPsymm hb
    (isWeightedRobinSolution_const_of_isConstantRobinSolution hsol) η hη
  simpa only [weightedFunctionalJ_const_eq_functionalJ] using h

end VariationAndOptimality

end Papers.arxiv_2303_15459

end
