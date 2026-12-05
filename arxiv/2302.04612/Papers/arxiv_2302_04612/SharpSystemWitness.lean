module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Nöldner, Martin Burger, Harald
   Garcke, "Sharp interface analysis of a diffuse interface model for cell blebbing with linker
   dynamics", arXiv:2302.04612, https://arxiv.org/abs/2302.04612. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04612.SharpSystem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Concentric-Spheres Solution Witness and Curvature Counterexample

Provides the concrete curved concentric-spheres solution witness for the complete sharp-interface
free-boundary PDE system (`IsSharpInterfaceSolution`) from Figure 1 (`main_arxive.tex`, L313–368)
together with the counterexample witness `erratum_parallel_curvatures_proj_counterexample` for the
parallel-surface curvature projection mismatch at L1491 and L1529 of Nöldner–Burger–Garcke
(`arXiv:2302.04612v1`) in $\mathbb{R}^3$, proved under standard Lean axioms.

## Main declarations

- **Erratum witness**: `erratum_parallel_curvatures_proj_counterexample`.
- **Concentric-spheres joint witness**: `concentricSpheres_isSharpInterfaceSolution`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`):
- Figure 1 concentric geometry (Section 2, L313–368) and sharp-interface PDE system (Section 2.2,
  L1195–1343): `concentricSpheres_isSharpInterfaceSolution`.
- Section 3.1 parallel-surface curvature projection mismatch (L1491, L1529):
  `erratum_parallel_curvatures_proj_counterexample`.
-/

public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff ENNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "N0" => 𝓝[>] (0 : ℝ)

/-! ### Private geometry, integral, and matrix-divergence helpers -/

section PrivateHelpers

private lemma euclideanDiv_congr_nhds' {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    euclideanDiv F x = euclideanDiv G x := by
  rw [euclideanDiv_def, euclideanDiv_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i :=
      Eventually.mono h fun y hy ↦ congrArg (fun v ↦ v i) hy
    rw [hi.fderiv_eq]

private lemma matrixDiv_congr_nhds' {Q R : E3 → Matrix (Fin 3) (Fin 3) ℝ} {x : E3}
    (h : Q =ᶠ[𝓝 x] R) : matrixDiv Q x = matrixDiv R x := by
  ext i
  rw [matrixDiv_apply, matrixDiv_apply]
  refine euclideanDiv_congr_nhds' ?_
  filter_upwards [h] with y hy
  ext j
  simp [hy]

private lemma integral_sphere_inner_eq_zero (r : ℝ) (hr_fin : μHE[2] (Metric.sphere (0 : E3) r) < ⊤)
    (w : E3) :
    ∫ x in Metric.sphere (0 : E3) r, ⟪x, w⟫ ∂(μHE[2] : Measure E3) = 0 := by
  let e : E3 ≃ᵢ E3 := ⟨Equiv.neg E3, isometry_neg⟩
  have hmp : MeasurePreserving e (μHE[2] : Measure E3) (μHE[2] : Measure E3) :=
    e.measurePreserving_euclideanHausdorffMeasure 2
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have him : e '' Metric.sphere (0 : E3) r = Metric.sphere (0 : E3) r := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr (by
        change ‖-x‖ = r; rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp hx)
    · intro hz
      refine ⟨-z, ?_, by change -(-z) = z; exact neg_neg z⟩
      exact mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp hz)
  have hint : IntegrableOn (fun x : E3 ↦ ⟪x, w⟫) (Metric.sphere (0 : E3) r) μHE[2] := by
    have hc : ContinuousOn (fun x : E3 ↦ ⟪x, w⟫) (Metric.sphere (0 : E3) r) :=
      (continuous_id.inner continuous_const).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E3) r).exists_bound_of_continuousOn hc
    exact (integrableOn_const hr_fin.ne (C := max M 0)).mono'
      (hc.aestronglyMeasurable Metric.isClosed_sphere.measurableSet)
      ((ae_restrict_mem Metric.isClosed_sphere.measurableSet).mono fun x hx ↦
        (hM x hx).trans (le_max_left _ _))
  have hch := hmp.setIntegral_image_emb hemb (fun x : E3 ↦ ⟪x, w⟫) (Metric.sphere (0 : E3) r)
  rw [him] at hch
  have hneg : ∫ x in Metric.sphere (0 : E3) r, ⟪e x, w⟫ ∂(μHE[2] : Measure E3) =
      -∫ x in Metric.sphere (0 : E3) r, ⟪x, w⟫ ∂(μHE[2] : Measure E3) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x _ ↦ ?_
    change ⟪-x, w⟫ = -⟪x, w⟫
    exact inner_neg_left x w
  linarith [hch, hneg]

private lemma integral_sphere_dist_sq (r a : ℝ) (hr_fin : μHE[2] (Metric.sphere (0 : E3) r) < ⊤)
    (w : E3) :
    ∫ x in Metric.sphere (0 : E3) r, a * ‖x - w‖ ^ 2 ∂(μHE[2] : Measure E3) =
      (a * (μHE[2] (Metric.sphere (0 : E3) r)).toReal) * (r ^ 2 + ‖w‖ ^ 2) := by
  have hs : MeasurableSet (Metric.sphere (0 : E3) r) := Metric.isClosed_sphere.measurableSet
  have h1 : IntegrableOn (fun _ : E3 ↦ a * (r ^ 2 + ‖w‖ ^ 2)) (Metric.sphere (0 : E3) r) μHE[2] :=
    integrableOn_const hr_fin.ne
  have h2 : IntegrableOn (fun x : E3 ↦ (2 * a) * ⟪x, w⟫) (Metric.sphere (0 : E3) r) μHE[2] := by
    have hc : ContinuousOn (fun x : E3 ↦ (2 * a) * ⟪x, w⟫) (Metric.sphere (0 : E3) r) :=
      (continuous_const.mul (continuous_id.inner continuous_const)).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E3) r).exists_bound_of_continuousOn hc
    exact (integrableOn_const hr_fin.ne (C := max M 0)).mono' (hc.aestronglyMeasurable hs)
      ((ae_restrict_mem hs).mono fun x hx ↦ (hM x hx).trans (le_max_left _ _))
  have hpt : ∀ x ∈ Metric.sphere (0 : E3) r,
      a * ‖x - w‖ ^ 2 = a * (r ^ 2 + ‖w‖ ^ 2) - (2 * a) * ⟪x, w⟫ := by
    intro x hx
    have hxn : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    rw [norm_sub_sq_real, hxn]; ring
  rw [setIntegral_congr_fun hs hpt, integral_sub h1 h2, setIntegral_const, smul_eq_mul,
    integral_const_mul, integral_sphere_inner_eq_zero r hr_fin w, mul_zero, sub_zero, Measure.real]
  ring

private lemma hasGradientAt_const_mul_add_norm_sq (c₀ r₀ : ℝ) (w : E3) :
    HasGradientAt (fun z : E3 ↦ c₀ * (r₀ ^ 2 + ‖z‖ ^ 2)) ((2 * c₀) • w) w := by
  have hnorm_sq : HasFDerivAt (fun z : E3 ↦ ‖z‖ ^ 2)
      (2 • innerSL ℝ w) w := by
    have h := (hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)
    have hfn : (fun t : E3 ↦ ⟪id t, id t⟫) = fun z : E3 ↦ ‖z‖ ^ 2 :=
      funext fun z ↦ real_inner_self_eq_norm_sq z
    rw [hfn] at h
    refine h.congr_fderiv ?_
    ext v; simp [real_inner_comm, two_smul]
  have hfull := ((hasFDerivAt_const (r₀ ^ 2) w).add hnorm_sq).const_mul c₀
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfull.congr_fderiv ?_
  ext v; simp; ring

end PrivateHelpers

/-! ### Erratum witness and curved concentric-spheres joint solution witness -/

section Witnesses

/-- Counterexample witness (L1491, L1529): evaluating extended curvatures $\bar H, \bar K$ at
$x = \frac{3}{2} e_0$ versus at its closest-point projection $\pi_S(x) = e_0 \in S^2(1)$ gives
strictly different values ($-\frac{4}{3} \ne -2$ and $\frac{4}{9} \ne 1$). -/
theorem erratum_parallel_curvatures_proj_counterexample :
    let d : E3 → ℝ := sphereSignedDist 1
    let x : E3 := (3 / 2 : ℝ) • stdBasisVec 0
    closestPointMap d x = stdBasisVec 0 ∧
      extMeanCurv d x ≠ extMeanCurv d (closestPointMap d x) ∧
      extGaussCurv d x ≠ extGaussCurv d (closestPointMap d x) := by
  dsimp only
  let d : E3 → ℝ := sphereSignedDist 1
  let x : E3 := (3 / 2 : ℝ) • stdBasisVec 0
  have hx_norm : ‖x‖ = (3 / 2 : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, norm_stdBasisVec, mul_one]; norm_num
  have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx_norm; norm_num at hx_norm
  have hcp : closestPointMap d x = stdBasisVec 0 := by
    rw [closestPointMap_def,
      show d x = 1 / 2 by
        rw [show d x = ‖x‖ - 1 from sphereSignedDist_apply 1 x, hx_norm]; norm_num,
      gradient_sphereSignedDist 1 hx0, hx_norm]
    ext i; simp only [x, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hH_x : extMeanCurv d x = -2 / (3 / 2) := by
    rw [extMeanCurv_sphereSignedDist 1 hx0, hx_norm]
  have hK_x : extGaussCurv d x = 1 / (3 / 2) ^ 2 := by
    rw [extGaussCurv_sphereSignedDist 1 hx0, hx_norm]
  have he0 : stdBasisVec (d := 3) 0 ≠ 0 := by
    intro h0; have := norm_stdBasisVec (d := 3) 0; rw [h0, norm_zero] at this; norm_num at this
  have hH_0 : extMeanCurv d (stdBasisVec 0) = -2 / 1 := by
    rw [extMeanCurv_sphereSignedDist 1 he0, norm_stdBasisVec]
  have hK_0 : extGaussCurv d (stdBasisVec 0) = 1 / 1 ^ 2 := by
    rw [extGaussCurv_sphereSignedDist 1 he0, norm_stdBasisVec]
  refine ⟨hcp, ?_, ?_⟩ <;> [rw [hcp, hH_x, hH_0]; rw [hcp, hK_x, hK_0]] <;> norm_num

/-- **Non-degenerate curved concentric-spheres joint witness for `IsSharpInterfaceSolution`**:
on $\Omega = B(0, 3)$ with concentric spheres $\Gamma = S^2(2)$ and $\Sigma = S^2(1)$, static fluid
$v_0 = 0$, linker densities $\rho_{a,0} = 1$, $\rho_{i,0} = 2$ in reaction equilibrium ($k = 1$,
$r_0 = 2$), isotropic Hookean-type coupling $c(x, y, r, \nu) = r \|x - y\|^2$, and piecewise
constant radial hydrostatic pressure $p_0(x)$ balancing the Young–Laplace and coupling stress jumps
on $\Gamma$ and $\Sigma$, all ten conditions of `IsSharpInterfaceSolution` hold simultaneously. -/
theorem concentricSpheres_isSharpInterfaceSolution :
    let Ω : Set E3 := Metric.ball (0 : E3) 3
    let dM : ℝ → E3 → ℝ := fun _ x ↦ sphereSignedDist 2 x
    let dC : ℝ → E3 → ℝ := fun _ x ↦ sphereSignedDist 1 x
    let c : E3 → E3 → ℝ → E3 → ℝ := fun x y r _ ↦ r * ‖x - y‖ ^ 2
    let r₀ : E3 → ℝ := fun _ ↦ 2
    let Z : ℝ := PhaseField.surfaceTensionConst
    let area1 : ℝ := (μHE[2] (Metric.sphere (0 : E3) 1)).toReal
    let area2 : ℝ := (μHE[2] (Metric.sphere (0 : E3) 2)).toReal
    let p_mid : ℝ := 2 * Z + 9 * Z ^ 2 * area1
    let p_in : ℝ := p_mid + 4 * Z + 2 * Z ^ 2 * area2
    let p₀ : ℝ → E3 → ℝ := fun _ x ↦ if ‖x‖ < 1 then p_in else if ‖x‖ < 2 then p_mid else 0
    let pM_plus : ℝ → E3 → ℝ := fun _ _ ↦ 0
    let pM_minus : ℝ → E3 → ℝ := fun _ _ ↦ p_mid
    let pC_plus : ℝ → E3 → ℝ := fun _ _ ↦ p_mid
    let pC_minus : ℝ → E3 → ℝ := fun _ _ ↦ p_in
    IsSharpInterfaceSolution Ω 1 1 1 2 1 2 1 1 1 c r₀ dM dC
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      p₀ pM_plus pM_minus pC_plus pC_minus (fun _ _ ↦ 1) (fun _ _ ↦ 2) 0 := by
  dsimp only
  let Ω : Set E3 := Metric.ball (0 : E3) 3
  let dM : ℝ → E3 → ℝ := fun _ x ↦ sphereSignedDist 2 x
  let dC : ℝ → E3 → ℝ := fun _ x ↦ sphereSignedDist 1 x
  let c : E3 → E3 → ℝ → E3 → ℝ := fun x y r _ ↦ r * ‖x - y‖ ^ 2
  let Z : ℝ := PhaseField.surfaceTensionConst
  let cZ : E3 → E3 → ℝ → E3 → ℝ := fun x y r ν ↦ Z ^ 2 * c x y r ν
  let area1 : ℝ := (μHE[2] (Metric.sphere (0 : E3) 1)).toReal
  let area2 : ℝ := (μHE[2] (Metric.sphere (0 : E3) 2)).toReal
  let p_mid : ℝ := 2 * Z + 9 * Z ^ 2 * area1
  let p_in : ℝ := p_mid + 4 * Z + 2 * Z ^ 2 * area2
  let p₀ : ℝ → E3 → ℝ := fun _ x ↦ if ‖x‖ < 1 then p_in else if ‖x‖ < 2 then p_mid else 0
  have hG_eq : levelSet (dM 0) 0 = Metric.sphere (0 : E3) 2 := levelSet_zero_sphereSignedDist 2
  have hS_eq : levelSet (dC 0) 0 = Metric.sphere (0 : E3) 1 := levelSet_zero_sphereSignedDist 1
  have hS1_fin : μHE[2] (Metric.sphere (0 : E3) 1) < ⊤ := by
    rw [← levelSet_zero_sphereSignedDist (d := 3) 1]
    refine levelSet_zero_hausdorffMeasure_lt_top (δ := (1 / 2 : ℝ)) (by norm_num)
      (continuous_sphereSignedDist 1) (fun x hx ↦ ?_)
      ((isEikonalOn_sphereSignedDist 1).mono fun x hx h0 ↦ ?_)
      (by rw [levelSet_zero_sphereSignedDist]; exact isCompact_sphere 0 1)
    · have hne : x ≠ 0 := fun h0 ↦ by
        simp only [mem_openTube_iff, sphereSignedDist_apply, h0, norm_zero, zero_sub, abs_neg,
          abs_one] at hx
        norm_num at hx
      exact (((contDiffAt_norm ℝ hne).sub contDiffAt_const).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (sphereSignedDist_apply 1 y).symm)).contDiffWithinAt
    · have hx0 : x = 0 := h0
      rw [mem_openTube_iff, sphereSignedDist_apply, hx0, norm_zero] at hx
      norm_num at hx
  have hS2_fin : μHE[2] (Metric.sphere (0 : E3) 2) < ⊤ := by
    rw [← levelSet_zero_sphereSignedDist (d := 3) 2]
    refine levelSet_zero_hausdorffMeasure_lt_top (δ := (1 / 2 : ℝ)) (by norm_num)
      (continuous_sphereSignedDist 2) (fun x hx ↦ ?_)
      ((isEikonalOn_sphereSignedDist 2).mono fun x hx h0 ↦ ?_)
      (by rw [levelSet_zero_sphereSignedDist]; exact isCompact_sphere 0 2)
    · have hne : x ≠ 0 := fun h0 ↦ by
        simp only [mem_openTube_iff, sphereSignedDist_apply, h0, norm_zero, zero_sub, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hx
        norm_num at hx
      exact (((contDiffAt_norm ℝ hne).sub contDiffAt_const).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (sphereSignedDist_apply 2 y).symm)).contDiffWithinAt
    · have hx0 : x = 0 := h0
      rw [mem_openTube_iff, sphereSignedDist_apply, hx0, norm_zero] at hx
      norm_num at hx
  have hCS_eq : sharpCouplingIntCortex (Metric.sphere (0 : E3) 1) cZ (dC 0) (fun _ ↦ 1) =
      fun w : E3 ↦ (Z ^ 2 * area1) * (1 ^ 2 + ‖w‖ ^ 2) := by
    ext w
    rw [sharpCouplingIntCortex_def]
    have hfn : (fun x : E3 ↦ cZ x w 1 (gradient (dC 0) x)) = fun x : E3 ↦ Z ^ 2 * ‖x - w‖ ^ 2 := by
      ext x; simp [cZ, c]
    rw [hfn, integral_sphere_dist_sq 1 (Z ^ 2) hS1_fin w]
  have hCM_eq : sharpCouplingIntMembr (Metric.sphere (0 : E3) 2) cZ (dC 0) (fun _ ↦ 1) =
      fun w : E3 ↦ (Z ^ 2 * area2) * (2 ^ 2 + ‖w‖ ^ 2) := by
    ext w
    rw [sharpCouplingIntMembr_def]
    have hfn : (fun y : E3 ↦ cZ w y 1 (gradient (dC 0) w)) = fun y : E3 ↦ Z ^ 2 * ‖w - y‖ ^ 2 := by
      ext y; simp [cZ, c]
    have hsym : (fun y : E3 ↦ Z ^ 2 * ‖w - y‖ ^ 2) = fun y : E3 ↦ Z ^ 2 * ‖y - w‖ ^ 2 := by
      ext y; rw [norm_sub_rev]
    rw [hfn, hsym, integral_sphere_dist_sq 2 (Z ^ 2) hS2_fin w]
  have hdCM_eq : (fun w : E3 ↦ ∫ y in Metric.sphere (0 : E3) 2,
      deriv (fun r ↦ cZ w y r (gradient (dC 0) w)) 1 ∂(μHE[2] : Measure E3)) =
      fun w : E3 ↦ (Z ^ 2 * area2) * (2 ^ 2 + ‖w‖ ^ 2) := by
    ext w
    have hdv (y : E3) : deriv (fun r ↦ cZ w y r (gradient (dC 0) w)) 1 = Z ^ 2 * ‖y - w‖ ^ 2 := by
      have hd : HasDerivAt (fun r : ℝ ↦ (Z ^ 2 * ‖w - y‖ ^ 2) * r) (Z ^ 2 * ‖w - y‖ ^ 2) 1 := by
        simpa using (hasDerivAt_id' (1 : ℝ)).const_mul (Z ^ 2 * ‖w - y‖ ^ 2)
      rw [show (fun r ↦ cZ w y r (gradient (dC 0) w)) = fun r ↦ (Z ^ 2 * ‖w - y‖ ^ 2) * r from
        funext fun r ↦ by simp only [cZ, c]; ring, hd.deriv, norm_sub_rev]
    simp_rw [hdv]
    exact integral_sphere_dist_sq 2 (Z ^ 2) hS2_fin w
  have hgradν_eq : (fun w : E3 ↦ ∫ y in Metric.sphere (0 : E3) 2,
      gradient (fun ν ↦ cZ w y 1 ν) (gradient (dC 0) w) ∂(μHE[2] : Measure E3)) =
      fun _ ↦ (0 : E3) := by
    ext w
    have h0 (y : E3) : gradient (fun ν : E3 ↦ cZ w y 1 ν) (gradient (dC 0) w) = 0 := by
      simp [cZ, c, gradient]
    simp [h0]
  rw [isSharpInterfaceSolution_iff, hG_eq, hS_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (isSharpBulkNavierStokes_iff _ _ _ _ _ _ _ _).mpr ⟨fun x hx ↦ ?_, fun x _ ↦ by
      simp⟩
    have hca : convectiveAccel (fun _ _ ↦ (0 : E3)) 0 x = 0 := by
      simp [convectiveAccel_def]
    have hdiv_zero : matrixDiv (cauchyStress 1 (fun _ : E3 ↦ (0 : E3)) (p₀ 0)) x = 0 := by
      have hx_mem : ‖x‖ ≠ 1 ∧ ‖x‖ ≠ 2 := by
        have hxU : x ∉ Metric.sphere (0 : E3) 2 ∪ Metric.sphere (0 : E3) 1 := hx.2
        simp only [mem_union, mem_sphere_zero_iff_norm, not_or] at hxU
        exact ⟨hxU.2, hxU.1⟩
      have hconst : ∃ C : ℝ, cauchyStress 1 (fun _ : E3 ↦ (0 : E3)) (p₀ 0) =ᶠ[𝓝 x]
          fun _ ↦ -(C • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
        by_cases h1 : ‖x‖ < 1
        · refine ⟨p_in, ?_⟩
          filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds h1] with y hy
          have hy' : ‖y‖ < 1 := hy
          simp [cauchyStress_def, p₀, hy']
        · by_cases h2 : ‖x‖ < 2
          · refine ⟨p_mid, ?_⟩
            have h1' : 1 < ‖x‖ := lt_of_le_of_ne (not_lt.mp h1) hx_mem.1.symm
            have hopen : IsOpen {y : E3 | ‖y‖ ∈ Ioo (1 : ℝ) 2} :=
              continuous_norm.isOpen_preimage _ isOpen_Ioo
            filter_upwards [hopen.mem_nhds ⟨h1', h2⟩] with y hy
            have hny : ¬‖y‖ < 1 := not_lt.mpr hy.1.le
            simp [cauchyStress_def, p₀, hny, hy.2]
          · refine ⟨0, ?_⟩
            have h2' : 2 < ‖x‖ := lt_of_le_of_ne (not_lt.mp h2) hx_mem.2.symm
            filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Ioi).mem_nhds h2'] with y hy
            have hy' : 2 < ‖y‖ := hy
            have hny1 : ¬‖y‖ < 1 := not_lt.mpr (by linarith)
            have hny2 : ¬‖y‖ < 2 := not_lt.mpr hy'.le
            simp [cauchyStress_def, p₀, hny1, hny2]
      obtain ⟨C, hC⟩ := hconst
      rw [matrixDiv_congr_nhds' hC, matrixDiv_const]
    rw [hca, hdiv_zero, smul_zero, sub_zero]
  · intro x _; rfl
  · rw [hasNoVelocityJump_iff]; intro y _; exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  · rw [hasNoVelocityJump_iff]; intro x _; exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  · intro y hy
    have hy_norm : ‖y‖ = 2 := mem_sphere_zero_iff_norm.mp hy
    have hy0 : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
    have hgdM : gradient (dM 0) y = (2 : ℝ)⁻¹ • y := by
      change gradient (sphereSignedDist 2) y = _
      rw [gradient_sphereSignedDist 2 hy0, hy_norm]
    have hray_norm (s : ℝ) : ‖normalRay (dM 0) y s‖ = |2 + s| := by
      rw [normalRay_def, hgdM, show y + s • ((2 : ℝ)⁻¹ • y) = (1 + s / 2) • y by
        rw [smul_smul]; module, norm_smul, Real.norm_eq_abs, hy_norm, ← abs_two, ← abs_mul]
      congr 1; ring
    have hcs_ev : ∀ᶠ s : ℝ in N0,
        matVecMul (cauchyStress 1 (fun _ : E3 ↦ (0 : E3)) (p₀ 0) (normalRay (dM 0) y s))
          (gradient (dM 0) y) -
        matVecMul (cauchyStress 1 (fun _ : E3 ↦ (0 : E3)) (p₀ 0) (normalRay (dM 0) y (-s)))
          (gradient (dM 0) y) =
        sharpStressJump 1 (dM 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ p_mid) y := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hp1 : 2 < ‖normalRay (dM 0) y s‖ := by
        rw [hray_norm s, abs_of_pos (by linarith [hs.1])]; linarith [hs.1]
      have hp2 : 1 < ‖normalRay (dM 0) y (-s)‖ ∧ ‖normalRay (dM 0) y (-s)‖ < 2 := by
        rw [hray_norm (-s), abs_of_pos (by linarith [hs.2])]; constructor <;> linarith [hs.1, hs.2]
      have hp0_p : p₀ 0 (normalRay (dM 0) y s) = 0 := by
        have ha : ¬‖normalRay (dM 0) y s‖ < 1 := not_lt.mpr (by linarith [hp1])
        have hb : ¬‖normalRay (dM 0) y s‖ < 2 := not_lt.mpr hp1.le
        simp [p₀, ha, hb]
      have hp0_m : p₀ 0 (normalRay (dM 0) y (-s)) = p_mid := by
        have ha : ¬‖normalRay (dM 0) y (-s)‖ < 1 := not_lt.mpr hp2.1.le
        simp [p₀, ha, hp2.2]
      rw [sharpStressJump_def, sub_matVecMul]
      simp [cauchyStress_def, hp0_p, hp0_m]
    refine ⟨tendsto_const_nhds.congr' (hcs_ev.mono fun _ h ↦ h.symm), ?_⟩
    have hlhs : -sharpStressJump 1 (dM 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ p_mid) y =
        (-p_mid) • gradient (dM 0) y := by
      rw [sharpStressJump_def]
      simp [cauchyStress_def, ambientJacobianMat_const, neg_smul]
    have hW0 : sharpWillmoreForce (1 * Z / 2) (dM 0) y = 0 :=
      concentricSpheres_willmoreForce_zero (1 * Z / 2) 2 hy0
    have hST : sharpSurfaceTensionForce (2 * Z) (dM 0) y = (-2 * Z) • gradient (dM 0) y := by
      rw [sharpSurfaceTensionForce_def]
      change (2 * Z * extMeanCurv (sphereSignedDist 2) y) • gradient (dM 0) y = _
      rw [extMeanCurv_sphereSignedDist 2 hy0, hy_norm]
      congr 1; ring
    have hCS_grad : gradient (sharpCouplingIntCortex (Metric.sphere (0 : E3) 1) cZ (dC 0)
        (fun _ ↦ 1)) y = (2 * (Z ^ 2 * area1)) • y := by
      rw [hCS_eq]
      exact (hasGradientAt_const_mul_add_norm_sq (Z ^ 2 * area1) 1 y).gradient
    have hCS_val : sharpCouplingIntCortex (Metric.sphere (0 : E3) 1) cZ (dC 0) (fun _ ↦ 1) y =
        5 * Z ^ 2 * area1 := by
      rw [hCS_eq]; dsimp only; rw [hy_norm]; ring
    have hinner : ⟪gradient (sharpCouplingIntCortex (Metric.sphere (0 : E3) 1) cZ (dC 0)
        (fun _ ↦ 1)) y, gradient (dM 0) y⟫ = 4 * Z ^ 2 * area1 := by
      rw [hCS_grad, hgdM, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hy_norm]
      ring
    have hH_val : extMeanCurv (dM 0) y = -1 := by
      change extMeanCurv (sphereSignedDist 2) y = -1
      rw [extMeanCurv_sphereSignedDist 2 hy0, hy_norm]; norm_num
    change -sharpStressJump 1 (dM 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ p_mid) y =
      sharpMembrJumpRHS (1 * Z / 2) (2 * Z) (Metric.sphere (0 : E3) 1) cZ (dM 0) (dC 0)
        (fun _ ↦ 1) y
    rw [sharpMembrJumpRHS_def, hW0, hST, hinner, hH_val, hCS_val, hlhs, zero_add]
    rw [← sub_smul, ← add_smul]
    congr 1; dsimp only [p_mid]; ring
  · intro x hx
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx_norm; norm_num at hx_norm
    have hgdC : gradient (dC 0) x = x := by
      change gradient (sphereSignedDist 1) x = x
      rw [gradient_sphereSignedDist 1 hx0, hx_norm, inv_one, one_smul]
    have hray_norm (s : ℝ) : ‖normalRay (dC 0) x s‖ = |1 + s| := by
      rw [normalRay_def, hgdC, show x + s • x = (1 + s) • x by module, norm_smul,
        Real.norm_eq_abs, hx_norm, mul_one]
    have hcs_ev : ∀ᶠ s : ℝ in N0,
        matVecMul (cauchyStress 1 (fun _ : E3 ↦ (0 : E3)) (p₀ 0) (normalRay (dC 0) x s))
          (gradient (dC 0) x) -
        matVecMul (cauchyStress 1 (fun _ : E3 ↦ (0 : E3)) (p₀ 0) (normalRay (dC 0) x (-s)))
          (gradient (dC 0) x) =
        sharpStressJump 1 (dC 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ p_mid) (fun _ ↦ p_in) x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hp1 : 1 < ‖normalRay (dC 0) x s‖ ∧ ‖normalRay (dC 0) x s‖ < 2 := by
        rw [hray_norm s, abs_of_pos (by linarith [hs.1])]; constructor <;> linarith [hs.1, hs.2]
      have hp2 : ‖normalRay (dC 0) x (-s)‖ < 1 := by
        rw [hray_norm (-s), abs_of_pos (by linarith [hs.2])]; linarith [hs.1]
      have hp0_p : p₀ 0 (normalRay (dC 0) x s) = p_mid := by
        have ha : ¬‖normalRay (dC 0) x s‖ < 1 := not_lt.mpr hp1.1.le
        simp [p₀, ha, hp1.2]
      have hp0_m : p₀ 0 (normalRay (dC 0) x (-s)) = p_in := by simp [p₀, hp2]
      rw [sharpStressJump_def, sub_matVecMul]
      simp [cauchyStress_def, hp0_p, hp0_m]
    refine ⟨tendsto_const_nhds.congr' (hcs_ev.mono fun _ h ↦ h.symm), ?_⟩
    have hlhs : -sharpStressJump 1 (dC 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ p_mid) (fun _ ↦ p_in) x =
        (p_mid - p_in) • gradient (dC 0) x := by
      rw [sharpStressJump_def]
      simp [cauchyStress_def, ambientJacobianMat_const]
      module
    have hW0 : sharpWillmoreForce (1 * Z / 2) (dC 0) x = 0 :=
      concentricSpheres_willmoreForce_zero (1 * Z / 2) 1 hx0
    have hST : sharpSurfaceTensionForce (2 * Z) (dC 0) x = (-4 * Z) • gradient (dC 0) x := by
      rw [sharpSurfaceTensionForce_def]
      change (2 * Z * extMeanCurv (sphereSignedDist 1) x) • gradient (dC 0) x = _
      rw [extMeanCurv_sphereSignedDist 1 hx0, hx_norm]
      congr 1; ring
    have hCM_grad : gradient (sharpCouplingIntMembr (Metric.sphere (0 : E3) 2) cZ (dC 0)
        (fun _ ↦ 1)) x = (2 * (Z ^ 2 * area2)) • gradient (dC 0) x := by
      rw [hCM_eq, hgdC]
      exact (hasGradientAt_const_mul_add_norm_sq (Z ^ 2 * area2) 2 x).gradient
    have hnorm_gd : ‖gradient (dC 0) x‖ = 1 :=
      (isEikonalOn_sphereSignedDist 1).2 x hx0
    have hCM_inner : ⟪gradient (sharpCouplingIntMembr (Metric.sphere (0 : E3) 2) cZ (dC 0)
        (fun _ ↦ 1)) x, gradient (dC 0) x⟫ = 2 * Z ^ 2 * area2 := by
      rw [hCM_grad, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_gd]
      ring
    have hdCM_val : ∫ y in Metric.sphere (0 : E3) 2,
        deriv (fun r ↦ cZ x y r (gradient (dC 0) x)) 1 ∂(μHE[2] : Measure E3) =
        sharpCouplingIntMembr (Metric.sphere (0 : E3) 2) cZ (dC 0) (fun _ ↦ 1) x := by
      rw [congrFun hdCM_eq x, hCM_eq]
    have htan_zero : tangentialGrad (dC 0) (fun z ↦ ∫ y in Metric.sphere (0 : E3) 2,
        deriv (fun r ↦ cZ z y r (gradient (dC 0) z)) 1 ∂(μHE[2] : Measure E3)) x = 0 := by
      rw [hdCM_eq, tangentialGrad_def]
      have hg : gradient (fun z : E3 ↦ (Z ^ 2 * area2) * (2 ^ 2 + ‖z‖ ^ 2)) x =
          (2 * (Z ^ 2 * area2)) • gradient (dC 0) x := by
        rw [hgdC]
        exact (hasGradientAt_const_mul_add_norm_sq (Z ^ 2 * area2) 2 x).gradient
      rw [hg, matVecMul_smul, matVecMul_tangentProjMatrix_gradient_eq_zero hnorm_gd, smul_zero]
    have hgradν_div : tangentialDiv (dC 0) (fun z ↦ ∫ y in Metric.sphere (0 : E3) 2,
        gradient (fun ν ↦ cZ z y 1 ν) (gradient (dC 0) z) ∂(μHE[2] : Measure E3)) x = 0 := by
      rw [hgradν_eq, tangentialDiv_const]
    have hgradν_pt : ∫ y in Metric.sphere (0 : E3) 2,
        gradient (fun ν ↦ cZ x y 1 ν) (gradient (dC 0) x) ∂(μHE[2] : Measure E3) = 0 :=
      congrFun hgradν_eq x
    change -sharpStressJump 1 (dC 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ p_mid) (fun _ ↦ p_in) x =
      sharpCortexJumpRHS (1 * Z / 2) (2 * Z) (Metric.sphere (0 : E3) 2) cZ (dC 0) (fun _ ↦ 1) x
    rw [sharpCortexJumpRHS_def, hW0, hST, hCM_inner, hdCM_val, htan_zero, hgradν_div, hgradν_pt,
      hlhs]
    simp only [zero_add, mul_one, smul_zero, sub_zero, zero_smul, inner_zero_left, mul_zero]
    rw [mul_comm (extMeanCurv (dC 0) x), ← sub_smul, ← add_smul, ← sub_smul]
    congr 1; dsimp only [p_in, p_mid]; ring
  · rw [isNormalVelocityEvolution_iff]
    intro y _; simp [normalVelocity_def]
  · rw [isNormalVelocityEvolution_iff]
    intro x _; simp [normalVelocity_def]
  · rw [isSharpSpeciesEvolution_iff]
    intro x _
    have hc0 : (fun y : E3 ↦ (1 : ℝ) • gradient (fun _ : E3 ↦ (1 : ℝ)) y) = fun _ ↦ (0 : E3) :=
      funext fun _ ↦ by simp [gradient]
    simp only [deriv_const, inner_zero_left, mul_zero, zero_mul, sub_zero, matVecMul_zero,
      smul_zero, hc0, tangentialDiv_const, linkerReaction_def]
    ring
  · rw [isSharpSpeciesEvolution_iff]
    intro x _
    have hc0 : (fun y : E3 ↦ (1 : ℝ) • gradient (fun _ : E3 ↦ (2 : ℝ)) y) = fun _ ↦ (0 : E3) :=
      funext fun _ ↦ by simp [gradient]
    simp only [deriv_const, inner_zero_left, mul_zero, zero_mul, sub_zero, matVecMul_zero,
      smul_zero, hc0, tangentialDiv_const, linkerReaction_def]
    ring

end Witnesses

end Papers.arxiv_2302_04612
