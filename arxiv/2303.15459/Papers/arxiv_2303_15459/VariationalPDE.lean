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

public import Papers.arxiv_2303_15459.VariationalCore
public import Papers.arxiv_2303_15459.VariationalRobinBVP
public import Papers.arxiv_2303_15459.VariationalVariation

import Papers.arxiv_2303_15459.VariationalOpenZero
import Papers.arxiv_2303_15459.VariationalBump
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Least-Squares Functionals and Robin–Poisson Euler–Lagrange BVPs

Formalization of Section 2.1 (`sec:LSS_approach`) and Section 2.4 (`sec:crossing_grid_lines`)
of `arXiv:2303.15459` (see also `Papers.arxiv_2303_15459.PotentialRecon` for potential
reconstruction, compatibility, uniqueness, and the unit-disk non-vacuity witness):

1. **Least-squares functionals & Gauss–Green IBP** (`VariationalCore`): `functionalJI`,
   `functionalJB`, `weightedFunctionalJ`, `functionalJ`, `reconFunctional`, `matCol`,
   Frobenius-norm splitting, and Gauss–Green integration by parts.
2. **Bump-test vanishing** (`VariationalOpenZero`, `VariationalBump`): interior and boundary
   fundamental lemmas.
3. **Weighted & constant-`α` Robin–Poisson BVPs** (`VariationalRobinBVP`, `VariationalVariation`):
   `IsWeightedRobinSolution`, `IsConstantRobinSolution`,
   `weightedFunctionalJ_variation_identity`, and global optimality.
4. **Fundamental-lemma stationarity converses** (below): `isWeightedRobinSolution_of_stationary`
   and `isConstantRobinSolution_of_stationary`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open MeasureTheory Set Metric Filter
open scoped Gradient InnerProductSpace Laplacian Matrix Matrix.Norms.Frobenius Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

section StationaryConverses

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

private lemma continuous_fderivDivergence_of_contDiff {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hV : ContDiff ℝ 1 V) :
    Continuous (fderivDivergence V) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hV).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **Fundamental lemma converse (interior PDE)**: if `D.interiorSet` is bounded open
Gauss–Green and the first variation of `weightedFunctionalJ D α · P b` vanishes at `m` for all
compactly supported `C²` test perturbations `η` with `tsupport η ⊆ D.interiorSet`, then the
weighted Euler–Lagrange interior PDE holds pointwise at every `x ∈ D.interiorSet`. -/
theorem isWeightedRobinSolution_interior_of_stationary
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {α : E2 → ℝ} {m : E2 → E2} {P : E2 → M2} {b : E2 → E2}
    (hα : ContDiff ℝ 1 α) (hm : ContDiff ℝ 2 m) (hP : ContDiff ℝ 1 P)
    (hPsymm : ∀ x ∈ closure D.interiorSet, (P x).IsSymm) (hb : ContinuousOn b D.boundarySet)
    (hstat : ∀ η : E2 → E2, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ D.interiorSet →
      deriv (fun ε : ℝ ↦ weightedFunctionalJ D α (fun x ↦ m x + ε • η x) P b) 0 = 0) :
    ∀ k : Fin 2, ∀ x ∈ D.interiorSet,
      ⟪gradient α x, gradient (fun y ↦ m y k) x⟫_ℝ + α x * Δ (fun y ↦ m y k) x =
        ⟪matCol (P x) k, gradient α x⟫_ℝ +
          α x * fderivDivergence (fun y ↦ matCol (P y) k) x := by
  obtain ⟨-, hbd_eq, -, -, -, -, -, -⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  have hm1 : ContDiff ℝ 1 m := hm.of_le (by norm_num)
  intro k x₀ hx₀
  let R : E2 → ℝ := fun x ↦
    (⟪gradient α x, gradient (fun y ↦ m y k) x⟫_ℝ + α x * Δ (fun y ↦ m y k) x) -
      (⟪matCol (P x) k, gradient α x⟫_ℝ + α x * fderivDivergence (fun y ↦ matCol (P y) k) x)
  have hR_cont : Continuous R :=
    (((hα.continuous_gradient one_ne_zero).inner (𝕜 := ℝ)
      ((contDiff_coord hm1 k).continuous_gradient one_ne_zero)).add
      (hα.continuous.mul (contDiff_coord hm k).continuous_laplacian)).sub
      ((((contDiff_matCol hP k).continuous).inner (𝕜 := ℝ)
        (hα.continuous_gradient one_ne_zero)).add
        (hα.continuous.mul (continuous_fderivDivergence_of_contDiff (contDiff_matCol hP k))))
  refine sub_eq_zero.mp (eq_zero_on_interior_of_forall_bump_integral_eq_zero hopen hbdd hR_cont
    (fun φ hφ_cd hφ_cpt hφ_supp ↦ ?_) x₀ hx₀)
  let e_k : E2 := EuclideanSpace.single k 1
  let η : E2 → E2 := fun x ↦ φ x • e_k
  have hη_cd : ContDiff ℝ 2 η := hφ_cd.smul contDiff_const
  have hη_cpt : HasCompactSupport η := hφ_cpt.smul_right
  have hη_supp : tsupport η ⊆ D.interiorSet := by
    intro x hx
    by_contra hx_not
    have hφ0 : φ =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hx_not (hφ_supp hmem)
    have hη0 : η =ᶠ[𝓝 x] 0 := by
      filter_upwards [hφ0] with y hy
      simp [η, hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hη0) hx
  have hder := hstat η hη_cd hη_cpt hη_supp
  obtain ⟨-, hderiv, hibp⟩ :=
    weightedFunctionalJ_variation_identity hopen hbdd hgg hα hm hP hPsymm hb hη_cd
  rw [hderiv.deriv, hibp] at hder
  have hB0 : ∀ j : Fin 2,
      (∫ x in D.boundarySet,
        η x j * ((1 - α x) * m x j + α x * ⟪gradient (fun y ↦ m y j) x, D.outwardNormal x⟫_ℝ -
          ((1 - α x) * b x j + α x * ⟪matCol (P x) j, D.outwardNormal x⟫_ℝ))
          ∂D.boundaryMeasure) = 0 := fun j ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        (hbd_eq ▸ hx).2 (hopen.interior_eq.symm ▸ hη_supp hmem)
      simp [hη0]
  have hI_j : ∀ j : Fin 2, j ≠ k →
      (∫ x in D.interiorSet,
        η x j * ((⟪gradient α x, gradient (fun y ↦ m y j) x⟫_ℝ + α x * Δ (fun y ↦ m y j) x) -
          (⟪matCol (P x) j, gradient α x⟫_ℝ +
            α x * fderivDivergence (fun y ↦ matCol (P y) j) x))) = 0 := fun j hjk ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
      simp [η, e_k, PiLp.smul_apply, hjk.symm]
  simp_rw [hB0, zero_sub] at hder
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hI_j j hjk, neg_zero])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)] at hder
  have hηk : ∀ x, η x k * R x = φ x * R x := fun x ↦ by
    simp [η, e_k, PiLp.smul_apply]
  have hneg : -(∫ x in D.interiorSet, φ x * R x) = 0 := by
    simpa only [R, hηk] using hder
  linarith

/-- Boundary variational vanishing from unconstrained `C²` stationarity. -/
theorem weightedRobin_boundary_integral_eq_zero_of_stationary
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    {α : E2 → ℝ} {m : E2 → E2} {P : E2 → M2} {b : E2 → E2}
    (hα : ContDiff ℝ 1 α) (hm : ContDiff ℝ 2 m) (hP : ContDiff ℝ 1 P)
    (hPsymm : ∀ x ∈ closure D.interiorSet, (P x).IsSymm) (hb : ContinuousOn b D.boundarySet)
    (hstat : ∀ η : E2 → E2, ContDiff ℝ 2 η →
      deriv (fun ε : ℝ ↦ weightedFunctionalJ D α (fun x ↦ m x + ε • η x) P b) 0 = 0)
    (η : E2 → E2) (hη : ContDiff ℝ 2 η) (k : Fin 2) :
    (∫ x in D.boundarySet,
      η x k * ((1 - α x) * m x k + α x * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ -
        ((1 - α x) * b x k + α x * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ))
        ∂D.boundaryMeasure) = 0 := by
  have hint := isWeightedRobinSolution_interior_of_stationary hopen hbdd hgg hα hm hP hPsymm hb
    (fun η' hη' _ _ ↦ hstat η' hη')
  let e_k : E2 := EuclideanSpace.single k 1
  let ηk : E2 → E2 := fun x ↦ (η x k) • e_k
  have hηk_cd : ContDiff ℝ 2 ηk := (contDiff_coord hη k).smul contDiff_const
  have hder := hstat ηk hηk_cd
  obtain ⟨-, hderiv, hibp⟩ :=
    weightedFunctionalJ_variation_identity hopen hbdd hgg hα hm hP hPsymm hb hηk_cd
  rw [hderiv.deriv, hibp] at hder
  have hI0 : ∀ j : Fin 2,
      (∫ x in D.interiorSet,
        ηk x j * ((⟪gradient α x, gradient (fun y ↦ m y j) x⟫_ℝ + α x * Δ (fun y ↦ m y j) x) -
          (⟪matCol (P x) j, gradient α x⟫_ℝ +
            α x * fderivDivergence (fun y ↦ matCol (P y) j) x))) = 0 := fun j ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hint j x hx, sub_self, mul_zero]
  have hB_j : ∀ j : Fin 2, j ≠ k →
      (∫ x in D.boundarySet,
        ηk x j * ((1 - α x) * m x j + α x * ⟪gradient (fun y ↦ m y j) x, D.outwardNormal x⟫_ℝ -
          ((1 - α x) * b x j + α x * ⟪matCol (P x) j, D.outwardNormal x⟫_ℝ))
          ∂D.boundaryMeasure) = 0 := fun j hjk ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
      simp [ηk, e_k, PiLp.smul_apply, hjk.symm]
  have hsum : (∫ x in D.boundarySet,
      ηk x k * ((1 - α x) * m x k + α x * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ -
        ((1 - α x) * b x k + α x * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ))
        ∂D.boundaryMeasure) = 0 := by
    have hfin := hder.symm
    simp_rw [hI0, sub_zero] at hfin
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ hB_j j hjk)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)] at hfin
    exact hfin.symm
  have hηkk : ∀ x, ηk x k = η x k := fun x ↦ by
    simp [ηk, e_k, PiLp.smul_apply]
  simpa only [hηkk] using hsum

/-- **Full fundamental-lemma converse**: when `D.interiorSet` is connected, `0 < α < 1` on
`closure D.interiorSet`, `D.outwardNormal` is continuous on `D.boundarySet`, and
`D.boundaryMeasure` assigns positive measure to every open neighborhood in `D.boundarySet`,
stationarity of `weightedFunctionalJ D α · P b` over `C²` implies
`IsWeightedRobinSolution D α P b m`. -/
theorem isWeightedRobinSolution_of_stationary
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hconn : IsConnected D.interiorSet)
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hν_cont : ContinuousOn D.outwardNormal D.boundarySet)
    (hμ_pos : ∀ x ∈ D.boundarySet, ∀ r : ℝ, 0 < r →
      0 < D.boundaryMeasure (D.boundarySet ∩ ball x r))
    {α : E2 → ℝ} {m : E2 → E2} {P : E2 → M2} {b : E2 → E2}
    (hα : ContDiff ℝ 1 α) (hα_bounds : ∀ x ∈ closure D.interiorSet, 0 < α x ∧ α x < 1)
    (hm : ContDiff ℝ 2 m) (hP : ContDiff ℝ 1 P)
    (hPsymm : ∀ x ∈ closure D.interiorSet, (P x).IsSymm) (hb : ContinuousOn b D.boundarySet)
    (hstat : ∀ η : E2 → E2, ContDiff ℝ 2 η →
      deriv (fun ε : ℝ ↦ weightedFunctionalJ D α (fun x ↦ m x + ε • η x) P b) 0 = 0) :
    IsWeightedRobinSolution D α P b m := by
  have hm1 : ContDiff ℝ 1 m := hm.of_le (by norm_num)
  have hint := isWeightedRobinSolution_interior_of_stationary hopen hbdd hgg hα hm hP hPsymm hb
    (fun η hη _ _ ↦ hstat η hη)
  refine isWeightedRobinSolution_iff.mpr ⟨hopen, hbdd, hconn, hgg, hm.contDiffOn,
    fun _ _ ↦ (hm.of_le one_le_two).contDiffAt, hP.contDiffOn, hP.continuous.continuousOn,
    hPsymm, hα.contDiffOn, hα.continuous.continuousOn, hα_bounds, hb,
    fun k ↦ ⟨hint k, fun x₀ hx₀ ↦ ?_⟩⟩
  let B : E2 → ℝ := fun x ↦
    (1 - α x) * m x k + α x * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ -
      ((1 - α x) * b x k + α x * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ)
  have hB_cont : ContinuousOn B D.boundarySet := by
    have hgm := (contDiff_coord hm1 k).continuous_gradient one_ne_zero
    have hpk := (contDiff_matCol hP k).continuous
    have h1α : ContinuousOn (fun x ↦ 1 - α x) D.boundarySet :=
      (continuous_const.sub hα.continuous).continuousOn
    exact ((h1α.mul (contDiff_coord hm1 k).continuous.continuousOn).add
      (hα.continuous.continuousOn.mul (hgm.continuousOn.inner (𝕜 := ℝ) hν_cont))).sub
      ((h1α.mul ((EuclideanSpace.proj k).continuous.comp_continuousOn hb)).add
        (hα.continuous.continuousOn.mul (hpk.continuousOn.inner (𝕜 := ℝ) hν_cont)))
  refine sub_eq_zero.mp (eq_zero_on_boundary_of_forall_bump_integral_eq_zero hbdd hgg hμ_pos
    hB_cont (fun φ hφ_cd ↦ ?_) x₀ hx₀)
  let η : E2 → E2 := fun x ↦ φ x • EuclideanSpace.single k 1
  have hη_cd : ContDiff ℝ 2 η := hφ_cd.smul contDiff_const
  have hb_int := weightedRobin_boundary_integral_eq_zero_of_stationary hopen hbdd hgg hα hm hP
    hPsymm hb hstat η hη_cd k
  have hη_eq : (fun x ↦ η x k * B x) = fun x ↦ φ x * B x := funext fun x ↦ by
    simp [η, PiLp.smul_apply]
  rwa [hη_eq] at hb_int

/-- **Constant-`α` fundamental-lemma converse**: when `0 < α₀ < 1`, `D.interiorSet` is
connected, `D.outwardNormal` is continuous on `D.boundarySet`, and `D.boundaryMeasure` assigns
positive measure to every open neighborhood in `D.boundarySet`, stationarity of
`functionalJ D α₀ · P b` over `C²` implies `IsConstantRobinSolution D α₀ P b m`. -/
theorem isConstantRobinSolution_of_stationary
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet) (hconn : IsConnected D.interiorSet)
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hν_cont : ContinuousOn D.outwardNormal D.boundarySet)
    (hμ_pos : ∀ x ∈ D.boundarySet, ∀ r : ℝ, 0 < r →
      0 < D.boundaryMeasure (D.boundarySet ∩ ball x r))
    {α₀ : ℝ} (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < 1) {m : E2 → E2} {P : E2 → M2} {b : E2 → E2}
    (hm : ContDiff ℝ 2 m) (hP : ContDiff ℝ 1 P)
    (hPsymm : ∀ x ∈ closure D.interiorSet, (P x).IsSymm) (hb : ContinuousOn b D.boundarySet)
    (hstat : ∀ η : E2 → E2, ContDiff ℝ 2 η →
      deriv (fun ε : ℝ ↦ functionalJ D α₀ (fun x ↦ m x + ε • η x) P b) 0 = 0) :
    IsConstantRobinSolution D α₀ P b m := by
  refine isWeightedRobinSolution_const_iff.mp ?_
  refine isWeightedRobinSolution_of_stationary hopen hbdd hconn hgg hν_cont hμ_pos
    contDiff_const (fun _ _ ↦ ⟨hα₀_pos, hα₀_lt⟩) hm hP hPsymm hb fun η hη ↦ ?_
  simpa only [weightedFunctionalJ_const_eq_functionalJ] using hstat η hη

end StationaryConverses

end Papers.arxiv_2303_15459

end
