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

public import Papers.arxiv_2303_15459.VariationalPDE

import Papers.arxiv_2303_15459.VariationalOpenZero
import Papers.arxiv_2303_15459.VariationalBump
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Potential Reconstruction Neumann–Poisson BVP, Compatibility, and Uniqueness

Formalization of the potential-reconstruction step in Section 2.1 (`sec:LSS_approach`) of
`arXiv:2303.15459` (equations (13)–(15); see `Papers.arxiv_2303_15459.VariationalWitness` for
the unit-disk joint non-vacuity witness):

1. **Neumann–Poisson BVP & variational equivalence**: `IsNeumannReconSolution` (with its
   projection API), `reconFunctional_variation_identity`, global optimality sufficiency
   (`isGlobalMin_reconFunctional_of_isNeumannReconSolution`), and the fundamental-lemma
   stationarity converse (`isNeumannReconSolution_of_stationary`).
2. **Compatibility & uniqueness**: `neumann_compatibility_condition`,
   `neumannReconSolution_unique_up_to_const`, `neumannReconSolution_unique_of_eq_zero_at`,
   `neumannReconSolution_unique_of_eq_on_closure`, and
   `neumannReconSolution_unique_of_integral_eq`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open MeasureTheory Set Metric Filter
open scoped Gradient InnerProductSpace Laplacian Matrix Matrix.Norms.Frobenius Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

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
    funext y
    rw [EuclideanSpace.basisFun_apply, gradient_apply_eq_fderiv]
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
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_trivial]
  change fderiv ℝ φ x (EuclideanSpace.single j 1) * F x j = F x j * gradient φ x j
  rw [gradient_apply_eq_fderiv, mul_comm]

private lemma continuous_fderivDivergence_of_contDiff {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hV : ContDiff ℝ 1 V) :
    Continuous (fderivDivergence V) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hV).continuous_fderiv one_ne_zero).clm_apply continuous_const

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
  convert hd1.add hd2 using 1
  simp

/-! ### Potential reconstruction, compatibility, and uniqueness -/

section PotentialReconstruction

/-- Classical solution predicate for the potential-reconstruction Neumann–Poisson BVP on a
bounded open connected Gauss–Green domain: `u ∈ C²(Ω)` with `C¹` boundary regularity,
`m ∈ C¹(Ω) ∩ C⁰(closure Ω)`, `Δ u = div m` on `D.interiorSet`, and `⟨∇ u, n̂⟩ = ⟨m, n̂⟩` on
`D.boundarySet`. -/
def IsNeumannReconSolution (D : GaussGreenBundle 2) (m : E2 → E2) (u : E2 → ℝ) : Prop :=
  IsOpen D.interiorSet ∧
    Bornology.IsBounded D.interiorSet ∧
    IsConnected D.interiorSet ∧
    IsGaussGreenBoundaryDomain D.interiorSet D ∧
    ContDiffOn ℝ 2 u D.interiorSet ∧
    (∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 u x) ∧
    ContDiffOn ℝ 1 m D.interiorSet ∧
    ContinuousOn m (closure D.interiorSet) ∧
    (∀ x ∈ D.interiorSet, Δ u x = fderivDivergence m x) ∧
    (∀ x ∈ D.boundarySet, ⟪gradient u x, D.outwardNormal x⟫_ℝ = ⟪m x, D.outwardNormal x⟫_ℝ)

/-- Unfolding equality for `IsNeumannReconSolution`. -/
theorem isNeumannReconSolution_def :
    IsNeumannReconSolution = fun (D : GaussGreenBundle 2) (m : E2 → E2) (u : E2 → ℝ) ↦
      IsOpen D.interiorSet ∧
        Bornology.IsBounded D.interiorSet ∧
        IsConnected D.interiorSet ∧
        IsGaussGreenBoundaryDomain D.interiorSet D ∧
        ContDiffOn ℝ 2 u D.interiorSet ∧
        (∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 u x) ∧
        ContDiffOn ℝ 1 m D.interiorSet ∧
        ContinuousOn m (closure D.interiorSet) ∧
        (∀ x ∈ D.interiorSet, Δ u x = fderivDivergence m x) ∧
        (∀ x ∈ D.boundarySet,
          ⟪gradient u x, D.outwardNormal x⟫_ℝ = ⟪m x, D.outwardNormal x⟫_ℝ) := by
  funext D m u
  rw [IsNeumannReconSolution]

/-- Logical characterization of `IsNeumannReconSolution`. -/
theorem isNeumannReconSolution_iff {D : GaussGreenBundle 2} {m : E2 → E2} {u : E2 → ℝ} :
    IsNeumannReconSolution D m u ↔
      IsOpen D.interiorSet ∧
        Bornology.IsBounded D.interiorSet ∧
        IsConnected D.interiorSet ∧
        IsGaussGreenBoundaryDomain D.interiorSet D ∧
        ContDiffOn ℝ 2 u D.interiorSet ∧
        (∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 u x) ∧
        ContDiffOn ℝ 1 m D.interiorSet ∧
        ContinuousOn m (closure D.interiorSet) ∧
        (∀ x ∈ D.interiorSet, Δ u x = fderivDivergence m x) ∧
        (∀ x ∈ D.boundarySet,
          ⟪gradient u x, D.outwardNormal x⟫_ℝ = ⟪m x, D.outwardNormal x⟫_ℝ) := by
  rw [IsNeumannReconSolution]

/-- The interior set of a Neumann–Poisson reconstruction solution is open. -/
theorem IsNeumannReconSolution.isOpen {D : GaussGreenBundle 2} {m : E2 → E2} {u : E2 → ℝ}
    (h : IsNeumannReconSolution D m u) : IsOpen D.interiorSet := h.1

/-- The interior set of a Neumann–Poisson reconstruction solution is bounded. -/
theorem IsNeumannReconSolution.isBounded {D : GaussGreenBundle 2} {m : E2 → E2} {u : E2 → ℝ}
    (h : IsNeumannReconSolution D m u) : Bornology.IsBounded D.interiorSet := h.2.1

/-- The interior set of a Neumann–Poisson reconstruction solution is connected. -/
theorem IsNeumannReconSolution.isConnected {D : GaussGreenBundle 2} {m : E2 → E2} {u : E2 → ℝ}
    (h : IsNeumannReconSolution D m u) : IsConnected D.interiorSet := h.2.2.1

/-- The domain of a Neumann–Poisson reconstruction solution satisfies the Gauss–Green boundary
package. -/
theorem IsNeumannReconSolution.isGaussGreen {D : GaussGreenBundle 2} {m : E2 → E2} {u : E2 → ℝ}
    (h : IsNeumannReconSolution D m u) : IsGaussGreenBoundaryDomain D.interiorSet D := h.2.2.2.1

/-- The potential `u` of a Neumann–Poisson reconstruction solution is `C²` on `D.interiorSet`. -/
theorem IsNeumannReconSolution.contDiffOn_u {D : GaussGreenBundle 2} {m : E2 → E2} {u : E2 → ℝ}
    (h : IsNeumannReconSolution D m u) : ContDiffOn ℝ 2 u D.interiorSet := h.2.2.2.2.1

/-- The potential `u` of a Neumann–Poisson reconstruction solution is `C¹` at every boundary
point. -/
theorem IsNeumannReconSolution.contDiffAt_u_boundary {D : GaussGreenBundle 2} {m : E2 → E2}
    {u : E2 → ℝ} (h : IsNeumannReconSolution D m u) :
    ∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 u x := h.2.2.2.2.2.1

/-- The vector field `m` of a Neumann–Poisson reconstruction solution is `C¹` on `D.interiorSet`.
-/
theorem IsNeumannReconSolution.contDiffOn_m {D : GaussGreenBundle 2} {m : E2 → E2} {u : E2 → ℝ}
    (h : IsNeumannReconSolution D m u) : ContDiffOn ℝ 1 m D.interiorSet := h.2.2.2.2.2.2.1

/-- The vector field `m` of a Neumann–Poisson reconstruction solution is continuous on
`closure D.interiorSet`. -/
theorem IsNeumannReconSolution.continuousOn_m {D : GaussGreenBundle 2} {m : E2 → E2} {u : E2 → ℝ}
    (h : IsNeumannReconSolution D m u) : ContinuousOn m (closure D.interiorSet) :=
  h.2.2.2.2.2.2.2.1

/-- Pointwise interior Poisson PDE for a Neumann–Poisson reconstruction solution. -/
theorem IsNeumannReconSolution.interior_pde {D : GaussGreenBundle 2} {m : E2 → E2} {u : E2 → ℝ}
    (h : IsNeumannReconSolution D m u) (x : E2) (hx : x ∈ D.interiorSet) :
    Δ u x = fderivDivergence m x := h.2.2.2.2.2.2.2.2.1 x hx

/-- Pointwise Neumann boundary condition for a Neumann–Poisson reconstruction solution. -/
theorem IsNeumannReconSolution.boundary_bc {D : GaussGreenBundle 2} {m : E2 → E2} {u : E2 → ℝ}
    (h : IsNeumannReconSolution D m u) (x : E2) (hx : x ∈ D.boundarySet) :
    ⟪gradient u x, D.outwardNormal x⟫_ℝ = ⟪m x, D.outwardNormal x⟫_ℝ :=
  h.2.2.2.2.2.2.2.2.2 x hx

/-- Exact quadratic expansion and first-variation identity for `reconFunctional`. -/
theorem reconFunctional_variation_identity
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {m : E2 → E2} {u φ : E2 → ℝ} (hm : ContDiff ℝ 1 m) (hu : ContDiff ℝ 2 u)
    (hφ : ContDiff ℝ 2 φ) :
    let δJ := (∫ x in D.boundarySet,
      φ x * ⟪gradient u x - m x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) -
      ∫ x in D.interiorSet, φ x * (Δ u x - fderivDivergence m x)
    (∀ ε : ℝ, reconFunctional D.interiorSet m (fun x ↦ u x + ε * φ x) =
      reconFunctional D.interiorSet m u + ε * δJ +
        ε ^ 2 * reconFunctional D.interiorSet 0 φ) ∧
    HasDerivAt (fun ε : ℝ ↦ reconFunctional D.interiorSet m (fun x ↦ u x + ε * φ x)) δJ 0 := by
  obtain ⟨-, hbd_eq, -, -, -, -, -, -⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hgrad_u : ContDiff ℝ 1 (gradient u) := hu.gradient_right (m := 1) le_rfl
  have hibp :=
    integral_mul_fderivDivergence_add_integral_inner_gradient hbdd hgg hφ1 (hgrad_u.sub hm)
  have hdiv_V : ∀ x,
      fderivDivergence (fun y ↦ gradient u y - m y) x = Δ u x - fderivDivergence m x := fun x ↦ by
    rw [fderivDivergence_sub hgrad_u hm x, fderivDivergence_gradient_eq_laplacian hu x]
  simp_rw [hdiv_V] at hibp
  rw [← hbd_eq] at hibp
  set δJ : ℝ := (∫ x in D.boundarySet,
    φ x * ⟪gradient u x - m x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) -
    ∫ x in D.interiorSet, φ x * (Δ u x - fderivDivergence m x)
  have hinner_eq : ∫ x in D.interiorSet, ⟪gradient u x - m x, gradient φ x⟫_ℝ = δJ := by
    have hcomm : (fun x ↦ ⟪gradient φ x, gradient u x - m x⟫_ℝ) =
        fun x ↦ ⟪gradient u x - m x, gradient φ x⟫_ℝ := funext fun x ↦ real_inner_comm _ _
    rw [hcomm] at hibp
    linarith
  have hexp : ∀ ε : ℝ, reconFunctional D.interiorSet m (fun x ↦ u x + ε * φ x) =
      reconFunctional D.interiorSet m u + ε * δJ +
        ε ^ 2 * reconFunctional D.interiorSet 0 φ := by
    intro ε
    have h0 : IntegrableOn (fun x ↦ ‖gradient u x - m x‖ ^ 2) D.interiorSet volume :=
      integrableOn_interior_of_continuousOn hbdd
        ((hgrad_u.continuous.sub hm.continuous).norm.pow 2).continuousOn
    have h1 : IntegrableOn (fun x ↦ ⟪gradient u x - m x, gradient φ x⟫_ℝ) D.interiorSet volume :=
      integrableOn_interior_of_continuousOn hbdd
        ((hgrad_u.continuous.sub hm.continuous).inner (𝕜 := ℝ)
          (hφ1.continuous_gradient one_ne_zero)).continuousOn
    have h2 : IntegrableOn (fun x ↦ ‖gradient φ x‖ ^ 2) D.interiorSet volume :=
      integrableOn_interior_of_continuousOn hbdd
        ((hφ1.continuous_gradient one_ne_zero).norm.pow 2).continuousOn
    have hpt : ∀ x ∈ D.interiorSet,
        ‖gradient (fun y ↦ u y + ε * φ y) x - m x‖ ^ 2 =
          ‖gradient u x - m x‖ ^ 2 + 2 * ε * ⟪gradient u x - m x, gradient φ x⟫_ℝ +
            ε ^ 2 * ‖gradient φ x‖ ^ 2 := fun x _ ↦ by
      have hfun : (fun y ↦ u y + ε * φ y) = u + ε • φ := rfl
      rw [hfun, TauCeti.gradient_add (hu1.differentiable one_ne_zero x)
        ((hφ1.differentiable one_ne_zero x).const_smul ε), TauCeti.gradient_const_smul ε,
        RCLike.conj_to_real, add_sub_right_comm, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_smul_right]
      ring
    have hint : ∫ x in D.interiorSet, ‖gradient (fun y ↦ u y + ε * φ y) x - m x‖ ^ 2 =
        (∫ x in D.interiorSet, ‖gradient u x - m x‖ ^ 2) +
          (2 * ε) * (∫ x in D.interiorSet, ⟪gradient u x - m x, gradient φ x⟫_ℝ) +
          ε ^ 2 * (∫ x in D.interiorSet, ‖gradient φ x‖ ^ 2) := by
      rw [setIntegral_congr_fun hopen.measurableSet hpt,
        setIntegral_add₃ h0 (h1.const_mul (2 * ε)) (h2.const_mul (ε ^ 2)),
        integral_const_mul, integral_const_mul]
    simp_rw [reconFunctional_apply, Pi.zero_apply, sub_zero]
    rw [hint, hinner_eq]
    ring
  refine ⟨hexp, ?_⟩
  simp_rw [funext hexp]
  exact hasDerivAt_quadratic_eval _ _ _

/-- Any `IsNeumannReconSolution` has vanishing first variation and globally minimizes
`reconFunctional D.interiorSet m` over `C²`. -/
theorem isGlobalMin_reconFunctional_of_isNeumannReconSolution
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {m : E2 → E2} {u : E2 → ℝ} (hm : ContDiff ℝ 1 m) (hu : ContDiff ℝ 2 u)
    (hsol : IsNeumannReconSolution D m u) (φ : E2 → ℝ) (hφ : ContDiff ℝ 2 φ) :
    reconFunctional D.interiorSet m u ≤ reconFunctional D.interiorSet m (fun x ↦ u x + φ x) ∧
      deriv (fun ε : ℝ ↦ reconFunctional D.interiorSet m (fun x ↦ u x + ε * φ x)) 0 = 0 := by
  obtain ⟨hexp, hderiv⟩ := reconFunctional_variation_identity hopen hbdd hgg hm hu hφ
  have hI0 : (∫ x in D.interiorSet, φ x * (Δ u x - fderivDivergence m x)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [hsol.interior_pde x hx, sub_self, mul_zero]
  have hB0 : (∫ x in D.boundarySet,
      φ x * ⟪gradient u x - m x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [inner_sub_left, hsol.boundary_bc x hx, sub_self, mul_zero]
  have hδ0 : (∫ x in D.boundarySet,
      φ x * ⟪gradient u x - m x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) -
      (∫ x in D.interiorSet, φ x * (Δ u x - fderivDivergence m x)) = 0 := by
    rw [hB0, hI0, sub_self]
  refine ⟨?_, by rw [hderiv.deriv, hδ0]⟩
  have h1 := hexp 1
  simp only [one_mul, one_pow, hδ0, mul_zero, add_zero] at h1
  linarith [reconFunctional_nonneg D.interiorSet 0 φ]

/-- **Fundamental-lemma converse (potential reconstruction)**: when `D.interiorSet` is connected,
`D.outwardNormal` is continuous on `D.boundarySet`, and `D.boundaryMeasure` assigns positive
measure to every open neighborhood in `D.boundarySet`, stationarity of
`reconFunctional D.interiorSet m` over `C²` implies `IsNeumannReconSolution D m u`
(equations (14a)–(14b) of `arXiv:2303.15459`). -/
theorem isNeumannReconSolution_of_stationary
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hconn : IsConnected D.interiorSet)
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hν_cont : ContinuousOn D.outwardNormal D.boundarySet)
    (hμ_pos : ∀ x ∈ D.boundarySet, ∀ r : ℝ, 0 < r →
      0 < D.boundaryMeasure (D.boundarySet ∩ ball x r))
    {m : E2 → E2} {u : E2 → ℝ} (hm : ContDiff ℝ 1 m) (hu : ContDiff ℝ 2 u)
    (hstat : ∀ φ : E2 → ℝ, ContDiff ℝ 2 φ →
      deriv (fun ε : ℝ ↦ reconFunctional D.interiorSet m (fun x ↦ u x + ε * φ x)) 0 = 0) :
    IsNeumannReconSolution D m u := by
  obtain ⟨-, hbd_eq, -, -, -, -, -, -⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hint : ∀ x ∈ D.interiorSet, Δ u x = fderivDivergence m x := by
    have hR_cont : Continuous (fun x ↦ Δ u x - fderivDivergence m x) :=
      hu.continuous_laplacian.sub (continuous_fderivDivergence_of_contDiff hm)
    intro x₀ hx₀
    refine sub_eq_zero.mp (eq_zero_on_interior_of_forall_bump_integral_eq_zero hopen hbdd hR_cont
      (fun φ hφ_cd _ hφ_supp ↦ ?_) x₀ hx₀)
    have hder := hstat φ hφ_cd
    obtain ⟨-, hderiv⟩ := reconFunctional_variation_identity hopen hbdd hgg hm hu hφ_cd
    rw [hderiv.deriv] at hder
    have hB0 : (∫ x in D.boundarySet,
        φ x * ⟪gradient u x - m x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          (hbd_eq ▸ hx).2 (hopen.interior_eq.symm ▸ hφ_supp hmem)
        simp [hφ0]
    rw [hB0, zero_sub] at hder
    linarith
  refine isNeumannReconSolution_iff.mpr ⟨hopen, hbdd, hconn, hgg, hu.contDiffOn,
    fun _ _ ↦ (hu.of_le one_le_two).contDiffAt, hm.contDiffOn, hm.continuous.continuousOn,
    hint, fun x₀ hx₀ ↦ ?_⟩
  have hB_cont :
      ContinuousOn (fun x ↦ ⟪gradient u x - m x, D.outwardNormal x⟫_ℝ) D.boundarySet :=
    (((hu1.continuous_gradient one_ne_zero).sub hm.continuous).continuousOn).inner (𝕜 := ℝ)
      hν_cont
  have hB0 := eq_zero_on_boundary_of_forall_bump_integral_eq_zero hbdd hgg hμ_pos hB_cont
    (fun φ hφ_cd ↦ by
      have hder := hstat φ hφ_cd
      obtain ⟨-, hderiv⟩ := reconFunctional_variation_identity hopen hbdd hgg hm hu hφ_cd
      rw [hderiv.deriv] at hder
      have hI0 : (∫ x in D.interiorSet, φ x * (Δ u x - fderivDivergence m x)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hint x hx, sub_self, mul_zero]
      rw [hI0, sub_zero] at hder
      exact hder) x₀ hx₀
  rw [inner_sub_left] at hB0
  exact sub_eq_zero.mp hB0

/-- Divergence-theorem compatibility condition for a `C¹` vector field `m` on a Gauss–Green
domain `Ω`: `∫_Ω div m dx - ∫_{∂Ω} ⟨m, n̂⟩ ds = 0`. -/
theorem neumann_compatibility_condition {Ω : Set E2} {D : GaussGreenBundle 2}
    (hgg : IsGaussGreenBoundaryDomain Ω D) {m : E2 → E2} (hm : ContDiff ℝ 1 m) :
    (∫ x in Ω, fderivDivergence m x) -
      ∫ y in frontier Ω, ⟪m y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure = 0 :=
  sub_eq_zero.mpr ((isGaussGreenBoundaryDomain_iff.mp hgg).2.2.2.2.2.2.2 m hm).2.2

/-- Uniqueness up to additive constants for the Neumann–Poisson reconstruction BVP: if `Ω` is
open and connected and `u₁, u₂ ∈ C²` both solve `IsNeumannReconSolution D m`, then `u₁ - u₂` is
constant on `Ω`. -/
theorem neumannReconSolution_unique_up_to_const {Ω : Set E2} {D : GaussGreenBundle 2}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) (hgg : IsGaussGreenBoundaryDomain Ω D)
    {m : E2 → E2} {u₁ u₂ : E2 → ℝ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (h₁ : IsNeumannReconSolution D m u₁) (h₂ : IsNeumannReconSolution D m u₂) :
    ∃ c : ℝ, ∀ x ∈ Ω, u₁ x - u₂ x = c := by
  obtain ⟨hint_eq, hbd_eq, -, -, -, -, -, hdiv⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  let w : E2 → ℝ := fun x ↦ u₁ x - u₂ x
  have hw_eq : w = u₁ - u₂ := rfl
  have hw : ContDiff ℝ 2 w := hu₁.sub hu₂
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hgrad_w : ContDiff ℝ 1 (gradient w) := hw.gradient_right (m := 1) le_rfl
  have hΔw : ∀ x ∈ Ω, Δ w x = 0 := fun x hx ↦ by
    rw [hw_eq, hu₁.contDiffAt.laplacian_sub hu₂.contDiffAt, h₁.interior_pde x (hint_eq ▸ hx),
      h₂.interior_pde x (hint_eq ▸ hx), sub_self]
  have hbcw : ∀ x ∈ frontier Ω, ⟪gradient w x, D.outwardNormal x⟫_ℝ = 0 := fun x hx ↦ by
    have hgw : gradient w x = gradient u₁ x - gradient u₂ x :=
      TauCeti.gradient_sub (hu₁.differentiable (by norm_num) x)
        (hu₂.differentiable (by norm_num) x)
    rw [hgw, inner_sub_left, h₁.boundary_bc x (hbd_eq ▸ hx), h₂.boundary_bc x (hbd_eq ▸ hx),
      sub_self]
  let F : E2 → E2 := fun y ↦ w y • gradient w y
  obtain ⟨hint_F, -, hgreen⟩ := hdiv F (hw1.smul hgrad_w)
  have hF0 : ∫ x in Ω, fderivDivergence F x = 0 :=
    hgreen.trans (setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      dsimp only [F]; rw [real_inner_smul_left, hbcw y hy, mul_zero])
  have hae_eq : (fun x ↦ ‖gradient w x‖ ^ 2) =ᵐ[volume.restrict Ω] fderivDivergence F := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    dsimp only [F]
    rw [fderivDivergence_smul_eq hw1 hgrad_w x,
      fderivDivergence_gradient_eq_laplacian hw x,
      hΔw x hx, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have hgrad0 : ∀ x ∈ Ω, gradient w x = 0 := fun x hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    (eq_zero_on_open_of_nonneg_integral_eq_zero hopen (hgrad_w.continuous.norm.pow 2)
      (hint_F.congr_fun_ae hae_eq.symm) (fun _ _ ↦ sq_nonneg _)
      ((integral_congr_ae hae_eq).trans hF0) x hx))
  exact hopen.exists_is_const_of_fderiv_eq_zero hconn.isPreconnected
    (hw1.differentiable one_ne_zero).differentiableOn fun x hx ↦ by
      change fderiv ℝ w x = 0
      rw [← TauCeti.gradient_eq_zero_iff]
      exact hgrad0 x hx

/-- Uniqueness under a prescribed zero value `u₁ x₀ = 0` and `u₂ x₀ = 0` at `x₀ ∈ Ω`. -/
theorem neumannReconSolution_unique_of_eq_zero_at {Ω : Set E2} {D : GaussGreenBundle 2}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) (hgg : IsGaussGreenBoundaryDomain Ω D)
    {m : E2 → E2} {u₁ u₂ : E2 → ℝ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (h₁ : IsNeumannReconSolution D m u₁) (h₂ : IsNeumannReconSolution D m u₂)
    {x₀ : E2} (hx₀ : x₀ ∈ Ω) (hz₁ : u₁ x₀ = 0) (hz₂ : u₂ x₀ = 0) :
    ∀ x ∈ Ω, u₁ x = u₂ x := by
  obtain ⟨c, hc⟩ := neumannReconSolution_unique_up_to_const hopen hconn hgg hu₁ hu₂ h₁ h₂
  have hc0 : c = 0 := by linarith [hc x₀ hx₀]
  exact fun x hx ↦ by linarith [hc x hx]

/-- Uniqueness under point-value equality `u₁ x₀ = u₂ x₀` at `x₀ ∈ closure Ω`. -/
theorem neumannReconSolution_unique_of_eq_on_closure {Ω : Set E2} {D : GaussGreenBundle 2}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) (hgg : IsGaussGreenBoundaryDomain Ω D)
    {m : E2 → E2} {u₁ u₂ : E2 → ℝ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (h₁ : IsNeumannReconSolution D m u₁) (h₂ : IsNeumannReconSolution D m u₂)
    {x₀ : E2} (hx₀ : x₀ ∈ closure Ω) (heq : u₁ x₀ = u₂ x₀) :
    ∀ x ∈ closure Ω, u₁ x = u₂ x := by
  obtain ⟨c, hc⟩ := neumannReconSolution_unique_up_to_const hopen hconn hgg hu₁ hu₂ h₁ h₂
  have hcl : ∀ x ∈ closure Ω, u₁ x - u₂ x = c :=
    Set.EqOn.of_subset_closure hc (hu₁.continuous.sub hu₂.continuous).continuousOn
      continuousOn_const subset_closure subset_rfl
  have hc0 : c = 0 := by linarith [hcl x₀ hx₀]
  exact fun x hx ↦ by linarith [hcl x hx]

/-- Uniqueness under matching domain integrals `∫_Ω u₁ dx = ∫_Ω u₂ dx`. -/
theorem neumannReconSolution_unique_of_integral_eq {Ω : Set E2} {D : GaussGreenBundle 2}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconn : IsConnected Ω)
    (hgg : IsGaussGreenBoundaryDomain Ω D) {m : E2 → E2} {u₁ u₂ : E2 → ℝ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (h₁ : IsNeumannReconSolution D m u₁) (h₂ : IsNeumannReconSolution D m u₂)
    (hint_eq : ∫ x in Ω, u₁ x = ∫ x in Ω, u₂ x) :
    ∀ x ∈ Ω, u₁ x = u₂ x := by
  obtain ⟨c, hc⟩ := neumannReconSolution_unique_up_to_const hopen hconn hgg hu₁ hu₂ h₁ h₂
  have hi1 : IntegrableOn u₁ Ω volume :=
    integrableOn_interior_of_continuousOn hbdd hu₁.continuous.continuousOn
  have hi2 : IntegrableOn u₂ Ω volume :=
    integrableOn_interior_of_continuousOn hbdd hu₂.continuous.continuousOn
  have hsub0 : ∫ x in Ω, c = 0 := by
    have heq : ∫ x in Ω, (u₁ x - u₂ x) = ∫ x in Ω, c :=
      setIntegral_congr_fun hopen.measurableSet hc
    rw [integral_sub hi1 hi2, hint_eq, sub_self] at heq
    exact heq.symm
  rw [setIntegral_const, smul_eq_mul] at hsub0
  have hvol_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hopen.measure_pos volume hconn.nonempty).ne' hbdd.measure_lt_top.ne
  have hc0 : c = 0 := (mul_eq_zero.mp hsub0).resolve_left hvol_pos.ne'
  exact fun x hx ↦ by linarith [hc x hx]

end PotentialReconstruction

end Papers.arxiv_2303_15459

end
