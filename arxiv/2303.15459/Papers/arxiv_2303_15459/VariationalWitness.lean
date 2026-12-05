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

public import Papers.arxiv_2303_15459.HyperbolicMA
public import Papers.arxiv_2303_15459.VariationalPDE
public import Papers.arxiv_2303_15459.PotentialRecon
public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain

import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Joint Non-Vacuity Witness for Variational and Reconstruction PDEs (`arXiv:2303.15459`)

Constructs the unit-disk non-vacuity witness `exists_nonvacuous_variationalPDE_witness` on
`unitBallNeumannDomain 2`, simultaneously realizing `IsHyperbolicMASolution`,
`IsWeightedRobinSolution`, `IsConstantRobinSolution`, and `IsNeumannReconSolution`, together with
boundary measure positivity and vanishing of all three least-squares functionals.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open MeasureTheory Set Metric Filter
open scoped Gradient InnerProductSpace Laplacian Matrix Matrix.Norms.Frobenius Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

section NonVacuityWitness

/-- Joint non-vacuity witness for the variational PDE and reconstruction hypotheses on the
open Euclidean unit disk `D = unitBallNeumannDomain 2`: simultaneously witnesses `IsOpen`,
`IsBounded`, `IsConnected`, `IsGaussGreenBoundaryDomain`, `ContinuousOn D.outwardNormal`,
positivity of `D.boundaryMeasure` on boundary neighborhoods (`hμ_pos`), non-constant
`α(x) = 1 / 4 + x₀² / 4 ∈ (0, 1)`, constant `α₀ = 1 / 2`, `IsHyperbolicMASolution`,
`IsWeightedRobinSolution`, `IsConstantRobinSolution`, `IsNeumannReconSolution`, and vanishing of
all three least-squares functionals (`weightedFunctionalJ`, `functionalJ`, `reconFunctional`). -/
theorem exists_nonvacuous_variationalPDE_witness :
    ∃ (D : GaussGreenBundle 2) (α : E2 → ℝ) (α₀ : ℝ) (P : E2 → M2)
      (b m : E2 → E2) (u : E2 → ℝ),
      IsOpen D.interiorSet ∧ Bornology.IsBounded D.interiorSet ∧ IsConnected D.interiorSet ∧
        IsGaussGreenBoundaryDomain D.interiorSet D ∧
        ContinuousOn D.outwardNormal D.boundarySet ∧
        (∀ x ∈ D.boundarySet, ∀ r : ℝ, 0 < r →
          0 < D.boundaryMeasure (D.boundarySet ∩ ball x r)) ∧
        0 < α₀ ∧ α₀ < 1 ∧ α₀ ≠ 0 ∧ ContDiff ℝ 1 α ∧
        (∀ x ∈ closure D.interiorSet, 0 < α x ∧ α x < 1) ∧
        ContDiff ℝ 2 u ∧ ContDiff ℝ 2 m ∧ ContDiff ℝ 1 P ∧
        (∀ x ∈ closure D.interiorSet, (P x).IsSymm) ∧
        ContinuousOn b D.boundarySet ∧
        IsHyperbolicMASolution D.interiorSet D.interiorSet (fun _ _ ↦ 1) u ∧
        IsWeightedRobinSolution D α P b m ∧
        IsConstantRobinSolution D α₀ P b m ∧
        IsNeumannReconSolution D m u ∧
        weightedFunctionalJ D α m P b = 0 ∧
        functionalJ D α₀ m P b = 0 ∧
        reconFunctional D.interiorSet m u = 0 := by
  let D : GaussGreenBundle 2 := TauCeti.PDE.unitBallNeumannDomain 2
  let α : E2 → ℝ := fun x ↦ (1 / 4 : ℝ) + (1 / 4 : ℝ) * x 0 ^ 2
  let α₀ : ℝ := 1 / 2
  let u : E2 → ℝ := saddlePotential
  let m : E2 → E2 := gradient u
  let P : E2 → M2 := fun _ ↦ !![(1 : ℝ), 0; 0, -1]
  let b : E2 → E2 := m
  have hD : TauCeti.PDE.IsSmoothNeumannDomain (1 / 2) D :=
    TauCeti.PDE.isSmoothNeumannDomain_unitBallNeumannDomain
      (by norm_num) (by norm_num) (by norm_num)
  have hconn : IsConnected D.interiorSet := by
    rw [TauCeti.PDE.unitBallNeumannDomain_interiorSet]
    exact (convex_ball (0 : E2) 1).isConnected (nonempty_ball.mpr zero_lt_one)
  have hμ_pos : ∀ x ∈ D.boundarySet, ∀ r : ℝ, 0 < r →
      0 < D.boundaryMeasure (D.boundarySet ∩ ball x r) := by
    intro x hx r hr
    have hx' : x ∈ sphere (0 : E2) 1 := by
      simpa [D, TauCeti.PDE.unitBallNeumannDomain_boundarySet] using hx
    have hfin : (2 - 1 : ℕ) = Module.finrank ℝ E2 - 1 := by simp
    rw [TauCeti.PDE.unitBallNeumannDomain_boundarySet,
      TauCeti.PDE.unitBallNeumannDomain_boundaryMeasure, hfin,
      TauCeti.euclideanHausdorffMeasure_restrict_sphere,
      Measure.map_apply measurable_subtype_coe
        (isClosed_sphere.measurableSet.inter isOpen_ball.measurableSet)]
    have hpre : (Subtype.val : sphere (0 : E2) 1 → E2) ⁻¹' (sphere (0 : E2) 1 ∩ ball x r) =
        ball (⟨x, hx'⟩ : sphere (0 : E2) 1) r := by
      ext y; simp [Subtype.dist_eq]
    rw [hpre]
    exact isOpen_ball.measure_pos _ (nonempty_ball.mpr hr)
  have hα_cd : ContDiff ℝ 1 α := contDiff_const.add
    (contDiff_const.mul ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).contDiff.pow 2))
  have hα_bd : ∀ x ∈ closure D.interiorSet, 0 < α x ∧ α x < 1 := fun x hx ↦ by
    rw [TauCeti.PDE.unitBallNeumannDomain_interiorSet, closure_ball (0 : E2) one_ne_zero,
      Metric.mem_closedBall, dist_zero_right] at hx
    have hx0_sq : x 0 ^ 2 ≤ 1 := by
      have h1 : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x 1)]
      nlinarith [norm_nonneg x]
    dsimp [α]; exact ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith⟩
  have hu_cd : ContDiff ℝ 2 u := contDiff_saddlePotential.of_le le_top
  have hm_cd : ContDiff ℝ 2 m :=
    TauCeti.PDE.contDiff_gradient (k := 2) (contDiff_saddlePotential.of_le le_top)
  have hP_symm : ∀ x ∈ closure D.interiorSet, (P x).IsSymm := fun _ _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hMA : IsHyperbolicMASolution D.interiorSet D.interiorSet (fun _ _ ↦ 1) u := by
    rw [TauCeti.PDE.unitBallNeumannDomain_interiorSet]; exact isHyperbolicMASolution_saddlePotential
  let L : Fin 2 → E2 →L[ℝ] ℝ := ![EuclideanSpace.proj 0, -(EuclideanSpace.proj 1)]
  have hm_eqL : ∀ k : Fin 2, (fun y ↦ m y k) = L k := fun k ↦ by
    ext y; dsimp only [m, u]; rw [gradient_saddlePotential]; fin_cases k <;> rfl
  have hgrad_eq : ∀ k : Fin 2, ∀ x : E2, gradient (fun y ↦ m y k) x = matCol (P x) k := by
    intro k x; rw [hm_eqL k]
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    convert (L k).hasFDerivAt (x := x) using 1
    ext v; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    fin_cases k <;> simp [L, P, star_trivial]
  have hdiv_const : ∀ (v x : E2), fderivDivergence (fun _ ↦ v) x = 0 := fun v x ↦ by
    rw [fderivDivergence_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp
  have hlap0 : ∀ (k : Fin 2) (x : E2), Δ (fun y ↦ m y k) x = 0 := fun k x ↦ by
    have hm_k : ContDiff ℝ 2 (fun y ↦ m y k) := hm_eqL k ▸ (L k).contDiff
    have hg_fn : gradient (fun y ↦ m y k) = fun _ ↦ matCol (P 0) k := funext (hgrad_eq k)
    rw [← TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hm_k x, hg_fn, hdiv_const]
  have hdivp0 : ∀ (k : Fin 2) (x : E2), fderivDivergence (fun y ↦ matCol (P y) k) x = 0 :=
    fun k x ↦ hdiv_const (matCol (P 0) k) x
  have hW : IsWeightedRobinSolution D α P b m := isWeightedRobinSolution_iff.mpr
    ⟨hD.isOpen, hD.isBounded, hconn, hD.isGaussGreen, hm_cd.contDiffOn,
      fun _ _ ↦ (hm_cd.of_le one_le_two).contDiffAt, contDiff_const.contDiffOn,
      continuousOn_const, hP_symm, hα_cd.contDiffOn, hα_cd.continuous.continuousOn, hα_bd,
      (hm_cd.of_le one_le_two).continuous.continuousOn, fun k ↦
        ⟨fun x _ ↦ by
          rw [hlap0 k x, hdivp0 k x, hgrad_eq k x, mul_zero, add_zero, add_zero]
          exact real_inner_comm _ _,
         fun x _ ↦ by simp [b, hgrad_eq k x]⟩⟩
  have hC : IsConstantRobinSolution D α₀ P b m := isConstantRobinSolution_iff.mpr
    ⟨hD.isOpen, hD.isBounded, hconn, hD.isGaussGreen, hm_cd.contDiffOn,
      fun _ _ ↦ (hm_cd.of_le one_le_two).contDiffAt, contDiff_const.contDiffOn,
      continuousOn_const, hP_symm, by norm_num, by norm_num,
      (hm_cd.of_le one_le_two).continuous.continuousOn, fun k ↦
        ⟨fun x _ ↦ by rw [hlap0 k x, hdivp0 k x], fun x _ ↦ by simp [b, hgrad_eq k x]⟩⟩
  have hN : IsNeumannReconSolution D m u := isNeumannReconSolution_iff.mpr
    ⟨hD.isOpen, hD.isBounded, hconn, hD.isGaussGreen, hu_cd.contDiffOn,
      fun _ _ ↦ (hu_cd.of_le one_le_two).contDiffAt, (hm_cd.of_le one_le_two).contDiffOn,
      (hm_cd.of_le one_le_two).continuous.continuousOn,
      fun x _ ↦ (TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hu_cd x).symm,
      fun _ _ ↦ rfl⟩
  have hDm_sq : ∀ x : E2, ‖jacobianMatrix2 m x - P x‖ ^ 2 = 0 := fun x ↦ by
    have hPx : (P x).IsSymm := hP_symm 0 (subset_closure (by
      dsimp only [D]
      rw [TauCeti.PDE.unitBallNeumannDomain_interiorSet]
      exact Metric.mem_ball_self zero_lt_one))
    rw [frobenius_norm_sq_jacobianMatrix2_sub_eq_sum m x hPx,
      Fin.sum_univ_two, hgrad_eq 0 x, hgrad_eq 1 x]
    simp only [sub_self, norm_zero]
    norm_num
  have hJW : weightedFunctionalJ D α m P b = 0 := by
    rw [weightedFunctionalJ_apply,
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by rw [hDm_sq x, mul_zero],
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [b]]
    ring
  have hJC : functionalJ D α₀ m P b = 0 := by
    rw [← weightedFunctionalJ_const_eq_functionalJ, weightedFunctionalJ_apply,
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by rw [hDm_sq x, mul_zero],
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [b]]
    ring
  have hJR : reconFunctional D.interiorSet m u = 0 := by
    rw [reconFunctional_apply, setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [m],
      mul_zero]
  exact ⟨D, α, α₀, P, b, m, u, hD.isOpen, hD.isBounded, hconn, hD.isGaussGreen,
    hD.continuousOn_outwardNormal, hμ_pos, by norm_num, by norm_num, by norm_num, hα_cd, hα_bd,
    hu_cd, hm_cd, contDiff_const, hP_symm, (hm_cd.of_le one_le_two).continuous.continuousOn, hMA,
    hW, hC, hN, hJW, hJC, hJR⟩

end NonVacuityWitness

end Papers.arxiv_2303_15459

end
