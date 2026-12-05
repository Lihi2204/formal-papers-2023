module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity and
   deformation of generalized sphere packings on 3-dimensional manifolds with boundary",
   arXiv:2309.01205, https://arxiv.org/abs/2309.01205. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01205.CurvatureFlows

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Boundary Degeneration Counterexample and Packaged Convergence Theorems for Curvature Flows

This module completes the global convergence and boundary-degeneration analysis from Sections 1
and 5 of Xu Xu and Chao Zheng, *Rigidity and deformation of generalized sphere packings on
3-dimensional manifolds with boundary*
(`tangential_sphere_packing.tex`):

1. **Existential-form repaired convergence theorems**: if a forward combinatorial Ricci flow or
   combinatorial Calabi flow trajectory converges to a limit in the admissible space $\Omega$, then
   there exists a generalized sphere packing metric realizing the target combinatorial scalar
   curvature (`exists_metric_of_ricciFlow_converges_in_admissibleSpace`,
   `exists_metric_of_calabiFlow_converges_in_admissibleSpace`).
2. **Boundary-degeneration counterexample for ambient convergence outside $\Omega$**: we establish
   the universal strict upper bound $K_i(r) < 2\pi \chi(\Sigma_i) + d_i \pi$ for all $r \in \Omega$
   (`scalarCurvature_lt_two_pi_eulerChar_add_deg_pi`), deduce that $\overline{K} \equiv 8\pi$ on
   $\partial\Delta^4$ admits no generalized sphere packing metric
   (`not_exists_metric_eight_pi_standardFourSimplexBoundary`), and construct non-degenerate initial
   radii $r_0 \in \Omega(\partial\Delta^4)$ whose global forward combinatorial Ricci and Calabi
   flow trajectories both converge in the ambient space $\mathbb{R}^5$ to $0 \in \partial\Omega$
   (`ricci_and_calabi_ambient_tendsto_counterexample`).
3. **Combined existential packaging of uniform upper bounds and collar global convergence**: we
   package the uniform trajectory upper bound and strict collar interval $(C_1, C_2]$ global
   exponential convergence of the combinatorial Ricci flow into a single existential theorem
   (`exists_upperBound_and_collar_ricciFlow_global_expConv`).

## Main declarations

- `Papers.arxiv_2309_01205.exists_metric_of_ricciFlow_converges_in_admissibleSpace`,
  `Papers.arxiv_2309_01205.exists_metric_of_calabiFlow_converges_in_admissibleSpace`: existential
  metric realization from convergence in `admissibleSpace K` along the combinatorial Ricci and
  Calabi flows.
- `Papers.arxiv_2309_01205.scalarCurvature_lt_two_pi_eulerChar_add_deg_pi`: strict upper bound
  $K_i(r) < 2\pi\chi(\Sigma_i) + d_i\pi$ at every vertex of an ideal 3-manifold triangulation.
- `Papers.arxiv_2309_01205.not_exists_metric_eight_pi_standardFourSimplexBoundary`,
  `Papers.arxiv_2309_01205.ricci_and_calabi_ambient_tendsto_counterexample`: non-realizability of
  $\overline{K} \equiv 8\pi$ on $\partial\Delta^4$ and joint Ricci and Calabi flow trajectories
  staying in $\Omega(\partial\Delta^4)$ for all $t \geq 0$ while converging in $\mathbb{R}^5$ to
  $0 \notin \Omega(\partial\Delta^4)$.
- `Papers.arxiv_2309_01205.exists_upperBound_and_collar_ricciFlow_global_expConv`: combined
  existential packaging of uniform upper bounds and strict collar interval $(C_1, C_2]$ global
  existence, uniqueness, and exponential convergence for the combinatorial Ricci flow.

## Source correspondence

Read against `tangential_sphere_packing.tex`:
- `\label{Thm: result 3}` (first claim, line 225) and `\label{Thm: local convergent}` (first claim,
  lines 813–833): `exists_metric_of_ricciFlow_converges_in_admissibleSpace`,
  `exists_metric_of_calabiFlow_converges_in_admissibleSpace`,
  `scalarCurvature_lt_two_pi_eulerChar_add_deg_pi`,
  `not_exists_metric_eight_pi_standardFourSimplexBoundary`,
  `ricci_and_calabi_ambient_tendsto_counterexample`.
- `\label{Thm: result 2}`(a)–(b) (lines 215–221, 907–978):
  `exists_upperBound_and_collar_ricciFlow_global_expConv`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_01205

/-! ### 1. Existential Repaired Convergence Theorems in the Admissible Space -/

section RepairedConvergence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Existential asymptotic realization for the combinatorial Ricci flow**: if a global forward
combinatorial Ricci flow solution `γ` converges as $t \to +\infty$ to some limit belonging to
`admissibleSpace K`, then there exists a generalized sphere packing metric on `K` realizing the
target combinatorial scalar curvature `Kbar`. -/
theorem exists_metric_of_ricciFlow_converges_in_admissibleSpace
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {Kbar r₀ : V → ℝ} {γ : ℝ → V → ℝ}
    (hsol : IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ)
    (hconv : ∃ r_lim ∈ admissibleSpace K, Filter.Tendsto γ Filter.atTop (nhds r_lim)) :
    ∃ rbar, IsGeneralizedSpherePackingMetric K rbar ∧ scalarCurvature K rbar = Kbar := by
  obtain ⟨r_lim, hr_lim, htend⟩ := hconv
  exact ⟨r_lim, exists_metric_of_ricciFlow_tendsto K hsol hr_lim htend⟩

/-- **Existential asymptotic realization for the combinatorial Calabi flow**: if a global forward
combinatorial Calabi flow solution `γ` converges as $t \to +\infty$ to some limit belonging to
`admissibleSpace K`, then there exists a generalized sphere packing metric on `K` realizing the
target combinatorial scalar curvature `Kbar`. -/
theorem exists_metric_of_calabiFlow_converges_in_admissibleSpace
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {Kbar r₀ : V → ℝ} {γ : ℝ → V → ℝ}
    (hsol : IsCalabiFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ)
    (hconv : ∃ r_lim ∈ admissibleSpace K, Filter.Tendsto γ Filter.atTop (nhds r_lim)) :
    ∃ rbar, IsGeneralizedSpherePackingMetric K rbar ∧ scalarCurvature K rbar = Kbar := by
  obtain ⟨r_lim, hr_lim, htend⟩ := hconv
  exact ⟨r_lim, exists_metric_of_calabiFlow_tendsto K hsol hr_lim htend⟩

end RepairedConvergence

/-! ### 2. Boundary-Degeneration Counterexample for Ambient Convergence Outside $\Omega$ -/

section CurvatureUpperBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_triple_vertexTriangleAreaOnTetra_eq {K : AbstractSimplicialComplex V}
    (r : V → ℝ) {σ : Finset V} (hσ : σ ∈ tetrahedra K) {i : V} (hi : i ∈ σ) :
    ∃ j k h : V,
      vertexTriangleAreaOnTetra r σ i = spVertexTriangleArea (r i) (r j) (r k) (r h) := by
  obtain ⟨j, k, h, hjk, hjh, hkh, herase⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_erase_of_mem hi, (mem_tetrahedra_iff.mp hσ).2])
  have hi_not : i ∉ ({j, k, h} : Finset V) := herase ▸ Finset.notMem_erase i σ
  have hσ_eq : σ = {i, j, k, h} := by rw [← Finset.insert_erase hi, herase]
  exact ⟨j, k, h, vertexTriangleAreaOnTetra_eq_spVertexTriangleArea r hσ_eq
    (fun e ↦ hi_not (e ▸ by simp)) (fun e ↦ hi_not (e ▸ by simp)) (fun e ↦ hi_not (e ▸ by simp))
    hjk hjh hkh⟩

/-- **Universal strict upper bound on combinatorial scalar curvature**: for every generalized sphere
packing metric `r ∈ admissibleSpace K` on an ideal 3-manifold triangulation `K` and every vertex
`i : V`, each incident vertex triangle has area strictly less than `π`, so
$K_i(r) < 2\pi\chi(\Sigma_i) + d_i\pi$. -/
theorem scalarCurvature_lt_two_pi_eulerChar_add_deg_pi
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {r : V → ℝ} (hr : r ∈ admissibleSpace K) (i : V) :
    scalarCurvature K r i <
      2 * Real.pi * (boundaryEulerChar K i : ℝ) + (vertexTetraDegree K i : ℝ) * Real.pi := by
  have hpos := isGeneralizedSpherePackingMetric_iff_forall_pos.mp (mem_admissibleSpace_iff.mp hr)
  have hne : ((tetrahedra K).filter (fun σ ↦ i ∈ σ)).Nonempty :=
    Finset.card_pos.mp (vertexTetraDegree_def K i ▸ vertexTetraDegree_pos K i)
  rw [scalarCurvature_eq_two_pi_eulerChar_add_area, boundaryArea_def]
  refine add_lt_add_right ?_ _
  have hlt : ∀ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
      vertexTriangleAreaOnTetra r σ i < Real.pi := fun σ hσ ↦ by
    obtain ⟨hσt, hiσ⟩ := Finset.mem_filter.mp hσ
    obtain ⟨j, k, h, heq⟩ := exists_triple_vertexTriangleAreaOnTetra_eq r hσt hiσ
    rw [heq, spVertexTriangleArea_def]
    linarith [(spDihedralAngle_mem_Ioo (hpos i) (hpos j) (hpos k) (hpos h)).1,
      (spDihedralAngle_mem_Ioo (hpos i) (hpos k) (hpos j) (hpos h)).1,
      (spDihedralAngle_mem_Ioo (hpos i) (hpos h) (hpos j) (hpos k)).1]
  calc ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), vertexTriangleAreaOnTetra r σ i
      < ∑ _σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), Real.pi :=
        Finset.sum_lt_sum_of_nonempty hne hlt
    _ = (vertexTetraDegree K i : ℝ) * Real.pi := by
        rw [Finset.sum_const, nsmul_eq_mul, ← vertexTetraDegree_def]

end CurvatureUpperBound

section BoundaryCounterexample

/-- On $\partial\Delta^4$ (`Fin 5`), the constant target curvature `Kbar = fun _ ↦ 8 * Real.pi` is
not realized by any non-degenerate generalized sphere packing metric. -/
theorem not_exists_metric_eight_pi_standardFourSimplexBoundary :
    let K₀ := AbstractSimplicialComplex.standardSuccSimplexBoundary 3
    let Kbar : Fin 5 → ℝ := fun _ ↦ 8 * Real.pi
    ¬ ∃ rbar : Fin 5 → ℝ,
      IsGeneralizedSpherePackingMetric K₀ rbar ∧ scalarCurvature K₀ rbar = Kbar := by
  intro K₀ Kbar ⟨rbar, hrbar, hK⟩
  have hlt := scalarCurvature_lt_two_pi_eulerChar_add_deg_pi K₀
    (mem_admissibleSpace_iff.mpr hrbar) 0
  rw [hK, boundaryEulerChar_standardFourSimplexBoundary 0,
    vertexTetraDegree_standardFourSimplexBoundary 0] at hlt
  dsimp [Kbar] at hlt
  push_cast at hlt
  linarith

private noncomputable def symSinArg (u : ℝ) : ℝ :=
  Real.tanh u / Real.sqrt (1 + 3 * Real.tanh u ^ 2)

private noncomputable def symHalfAngle (u : ℝ) : ℝ :=
  Real.arcsin (symSinArg u)

private lemma abs_symSinArg_lt_one (u : ℝ) : |symSinArg u| < 1 := by
  have hden_pos : 0 < 1 + 3 * Real.tanh u ^ 2 := by positivity
  have hsq : symSinArg u ^ 2 < 1 := by
    rw [symSinArg, div_pow, Real.sq_sqrt hden_pos.le, div_lt_one hden_pos]
    nlinarith [Real.tanh_sq_lt_one u, sq_nonneg (Real.tanh u)]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma contDiff_symSinArg : ContDiff ℝ (⊤ : ℕ∞) symSinArg := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hden_pos : 0 < 1 + 3 * Real.tanh u ^ 2 := by positivity
  have ht : ContDiffAt ℝ (⊤ : ℕ∞) Real.tanh u := Real.contDiff_tanh.contDiffAt
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ 1 + 3 * Real.tanh x ^ 2) u :=
    contDiffAt_const.add (contDiffAt_const.mul (ht.pow 2))
  exact ht.div (hd.sqrt hden_pos.ne') (Real.sqrt_pos.mpr hden_pos).ne'

private lemma contDiff_symHalfAngle : ContDiff ℝ (⊤ : ℕ∞) symHalfAngle := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hbnd := abs_lt.mp (abs_symSinArg_lt_one u)
  exact (Real.contDiffAt_arcsin_iff.mpr (Or.inr ⟨hbnd.1.ne', hbnd.2.ne⟩)).comp u
    contDiff_symSinArg.contDiffAt

private lemma symHalfAngle_zero : symHalfAngle 0 = 0 := by
  simp [symHalfAngle, symSinArg]

private lemma hasDerivAt_symHalfAngle_zero : HasDerivAt symHalfAngle 1 0 := by
  have hinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (Real.sqrt (1 + 3 * Real.tanh x ^ 2))⁻¹) 0 := by
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ 1 + 3 * Real.tanh x ^ 2) 0 :=
      contDiffAt_const.add (contDiffAt_const.mul (Real.contDiff_tanh.contDiffAt.pow 2))
    exact (hd.sqrt (by positivity)).inv (by positivity)
  have ht0 : HasDerivAt Real.tanh 1 0 := by
    simpa using Real.hasDerivAt_tanh 0
  have hg0 : HasDerivAt symSinArg 1 0 := by
    rw [funext fun x ↦ show symSinArg x = Real.tanh x * (Real.sqrt (1 + 3 * Real.tanh x ^ 2))⁻¹
      from div_eq_mul_inv _ _]
    exact (ht0.mul (hinv_cd.differentiableAt (by simp)).hasDerivAt).congr_deriv (by simp)
  have harc := Real.hasDerivAt_arcsin (x := symSinArg 0)
    (by simp [symSinArg]) (by simp [symSinArg])
  exact (harc.comp 0 hg0).congr_deriv (by simp [symSinArg])

private lemma areaLowerBoundSharp_eq_pi_sub_six_symHalfAngle {u : ℝ} (hu : 0 ≤ u) :
    areaLowerBoundSharp u = Real.pi - 6 * symHalfAngle u := by
  have hden_pos : 0 < 1 + 3 * Real.tanh u ^ 2 := by positivity
  have hbnd := abs_lt.mp (abs_symSinArg_lt_one u)
  have htanh_nn : 0 ≤ Real.tanh u := by
    simpa only [Real.tanh_zero] using Real.tanh_strictMono.monotone hu
  have hg_nn : 0 ≤ symSinArg u := div_nonneg htanh_nn (Real.sqrt_nonneg _)
  have hθ_nn : 0 ≤ symHalfAngle u := Real.arcsin_nonneg.mpr hg_nn
  have hθ_lt : symHalfAngle u < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hbnd.2
  have hcos : Real.cos (2 * symHalfAngle u) =
      (1 + Real.tanh u ^ 2) / (1 + 3 * Real.tanh u ^ 2) := by
    rw [Real.cos_two_mul, show Real.cos (symHalfAngle u) ^ 2 = 1 - Real.sin (symHalfAngle u) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (symHalfAngle u)],
      symHalfAngle, Real.sin_arcsin hbnd.1.le hbnd.2.le, symSinArg, div_pow,
      Real.sq_sqrt hden_pos.le]
    field_simp [hden_pos.ne']
    ring
  rw [areaLowerBoundSharp_def, ← hcos, Real.arccos_cos (by linarith) (by linarith)]
  ring

private lemma ricciFlowField_const_eight_pi_standardFourSimplexBoundary {u : ℝ} (hu : 0 < u)
    (i : Fin 5) :
    ricciFlowField (AbstractSimplicialComplex.standardSuccSimplexBoundary 3)
      (fun _ ↦ 8 * Real.pi) (fun _ ↦ u) i = -24 * symHalfAngle u := by
  rw [ricciFlowField_apply, scalarCurvature_const _ hu i,
    boundaryEulerChar_standardFourSimplexBoundary i,
    vertexTetraDegree_standardFourSimplexBoundary i,
    areaLowerBoundSharp_eq_pi_sub_six_symHalfAngle hu.le]
  push_cast
  ring

private lemma curvatureJacobian_mulVec_ones_standardFourSimplexBoundary {u : ℝ} (hu : 0 < u)
    (i : Fin 5) :
    (curvatureJacobian (AbstractSimplicialComplex.standardSuccSimplexBoundary 3)
      (fun _ ↦ u) *ᵥ (fun _ ↦ 1)) i = -24 * deriv symHalfAngle u := by
  let K₀ := AbstractSimplicialComplex.standardSuccSimplexBoundary 3
  have hd1 : HasDerivAt (fun x : ℝ ↦ scalarCurvature K₀ (fun _ ↦ x) i)
      ((curvatureJacobian K₀ (fun _ ↦ u) *ᵥ (fun _ ↦ 1)) i) u := by
    have hcurve : HasDerivAt (fun x : ℝ ↦ (fun _ : Fin 5 ↦ x)) (fun _ ↦ 1) u :=
      hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id' u
    have hcomp := (hasFDerivAt_scalarCurvature K₀ (const_mem_admissibleSpace K₀ hu)).comp_hasDerivAt
      u hcurve
    exact hasDerivAt_pi.mp hcomp i
  have hd2 : HasDerivAt (fun x : ℝ ↦ scalarCurvature K₀ (fun _ ↦ x) i)
      (-24 * deriv symHalfAngle u) u := by
    have hsym : HasDerivAt symHalfAngle (deriv symHalfAngle u) u :=
      (contDiff_symHalfAngle.differentiable (by simp) u).hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ ↦ 8 * Real.pi - 24 * symHalfAngle x)
        (-24 * deriv symHalfAngle u) u :=
      ((hasDerivAt_const u (8 * Real.pi)).sub (hsym.const_mul 24)).congr_deriv (by ring)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x)
    rw [scalarCurvature_const K₀ hx i, boundaryEulerChar_standardFourSimplexBoundary i,
      vertexTetraDegree_standardFourSimplexBoundary i,
      areaLowerBoundSharp_eq_pi_sub_six_symHalfAngle hx.le]
    push_cast
    ring
  exact hd1.unique hd2

private lemma calabiFlowField_const_eight_pi_standardFourSimplexBoundary {u : ℝ} (hu : 0 < u)
    (i : Fin 5) :
    calabiFlowField (AbstractSimplicialComplex.standardSuccSimplexBoundary 3)
      (fun _ ↦ 8 * Real.pi) (fun _ ↦ u) i = -576 * deriv symHalfAngle u * symHalfAngle u := by
  let K₀ := AbstractSimplicialComplex.standardSuccSimplexBoundary 3
  have hsub : scalarCurvature K₀ (fun _ ↦ u) - (fun _ : Fin 5 ↦ 8 * Real.pi) =
      (-24 * symHalfAngle u) • (fun _ : Fin 5 ↦ (1 : ℝ)) := by
    ext j
    have hj := ricciFlowField_const_eight_pi_standardFourSimplexBoundary hu j
    rw [ricciFlowField_apply] at hj
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    exact hj
  have hcf := congrFun (calabiFlowField_def K₀ (fun _ ↦ 8 * Real.pi) (fun _ ↦ u)) i
  rw [hsub, Matrix.mulVec_smul] at hcf
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hcf
  rw [hcf, curvatureJacobian_mulVec_ones_standardFourSimplexBoundary hu i]
  ring

private lemma exists_delta_pos_decay_ode {v : ℝ → ℝ} {c : ℝ}
    (hv : ContDiff ℝ 1 v) (hv0 : v 0 = 0) (hvc : HasDerivAt v (-c) 0) (hc : 0 < c) :
    ∃ δ > 0, ∀ u₀ ∈ Set.Ioo 0 δ,
      ∃ u : ℝ → ℝ,
        u 0 = u₀ ∧
        (∀ t ∈ Set.Ici (0 : ℝ), 0 < u t ∧ HasDerivAt u (v (u t)) t) ∧
        Filter.Tendsto u Filter.atTop (nhds 0) := by
  let A : ℝ →L[ℝ] ℝ := (-c) • ContinuousLinearMap.id ℝ ℝ
  have hvA : HasFDerivAt v A 0 :=
    hvc.hasFDerivAt.congr_fderiv (by ext; simp [A])
  have hneg : ∀ h ∈ (⊤ : Submodule ℝ ℝ), ⟪A h, h⟫ ≤ -c * ‖h‖ ^ 2 := fun h _ ↦ by
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs]
    ring_nf; exact le_rfl
  obtain ⟨δ₁, hδ₁, hexp⟩ := ODE.existsUnique_globalForward_expConv_of_hasFDerivAt_negDef
    isOpen_univ hv.contDiffOn (Set.mem_univ (0 : ℝ)) hv0 hvA isClosed_univ
    (fun _ _ ↦ Submodule.mem_top) hc hneg
  have ho := hvA.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (ho (half_pos hc))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u₀ hu₀ ↦ ?_⟩
  have hu₀_pos : 0 < u₀ := hu₀.1
  have hu₀_δ₁ : ‖u₀ - (0 : ℝ)‖ < δ₁ := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos hu₀_pos]
    exact hu₀.2.trans_le (min_le_left _ _)
  obtain ⟨u, hu0, hu_sol, -⟩ := hexp u₀ Submodule.mem_top hu₀_δ₁
  have hu_lt_δ₂ : ∀ t ∈ Set.Ici (0 : ℝ), |u t| < δ₂ := fun t ht ↦ by
    have hle := (hu_sol t ht).2.2.2
    simp only [sub_zero, Real.norm_eq_abs] at hle
    have hexp_le : Real.exp (-(c / 2) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [show 0 ≤ t from ht]
    have h1 : |u t| ≤ u₀ :=
      hle.trans ((mul_le_mul_of_nonneg_left hexp_le (abs_nonneg u₀)).trans_eq
        (by rw [mul_one, abs_of_pos hu₀_pos]))
    exact h1.trans_lt (hu₀.2.trans_le (min_le_right _ _))
  let M : ℝ := 2 * c
  let y : ℝ → ℝ := fun t ↦ u₀ * Real.exp (-M * t) - u t
  let y' : ℝ → ℝ := fun t ↦ -M * (u₀ * Real.exp (-M * t)) - v (u t)
  have hy_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt y (y' s) s := fun s hs ↦ by
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ u₀ * Real.exp (-M * τ))
        (-M * (u₀ * Real.exp (-M * s))) s :=
      ((((hasDerivAt_id' s).const_mul (-M)).exp).const_mul u₀).congr_deriv (by ring)
    exact hexp_d.sub (hu_sol s hs).2.2.1
  have hy_le : ∀ t ∈ Set.Ici (0 : ℝ), y t ≤ 0 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (fun s hs ↦ (hy_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hy_deriv s hs).hasDerivWithinAt)
      (by simp [y, hu0])
      (fun s hs hgt ↦ by
        have hrem : |v (u s) + c * u s| ≤ c / 2 * |u s| := by
          have hb := hball₂ (y := u s) (by simpa [Real.dist_eq] using hu_lt_δ₂ s hs)
          simpa [hv0, A, Real.norm_eq_abs, sub_neg_eq_add] using hb
        have hlower : -(c / 2 * |u s|) ≤ v (u s) + c * u s := (abs_le.mp hrem).1
        have hE_pos : 0 < u₀ * Real.exp (-M * s) := mul_pos hu₀_pos (Real.exp_pos _)
        dsimp [y] at hgt
        dsimp [y', M]
        rcases le_total 0 (u s) with hus_nn | hus_neg
        · rw [abs_of_nonneg hus_nn] at hlower
          nlinarith
        · rw [abs_of_nonpos hus_neg] at hlower
          nlinarith)
  have hu_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < u t := fun t ht ↦ by
    have hE_pos : 0 < u₀ * Real.exp (-M * t) := mul_pos hu₀_pos (Real.exp_pos _)
    have h := hy_le t ht
    dsimp [y] at h
    linarith
  have htend : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hexp_z : Filter.Tendsto (fun t : ℝ ↦ ‖u₀ - (0 : ℝ)‖ * Real.exp (-(c / 2) * t))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_def, id_eq] using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos hc))))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hu_sol t ht).2.2.2) hexp_z
  exact ⟨u, hu0, fun t ht ↦ ⟨hu_pos t ht, (hu_sol t ht).2.2.1⟩, htend⟩

/-- **Boundary-degeneration counterexample for ambient convergence outside $\Omega$**: on
`K₀ = AbstractSimplicialComplex.standardSuccSimplexBoundary 3` ($\partial\Delta^4$ on `Fin 5`) with
target curvature `Kbar = fun _ ↦ 8 * Real.pi`, no generalized sphere packing metric realizes `Kbar`,
yet there exists a non-degenerate initial metric `r₀` whose global forward combinatorial Ricci flow
and combinatorial Calabi flow solutions both converge in `Fin 5 → ℝ` as $t \to +\infty$ (to the
boundary point `0 ∉ admissibleSpace K₀`). -/
theorem ricci_and_calabi_ambient_tendsto_counterexample :
    let K₀ := AbstractSimplicialComplex.standardSuccSimplexBoundary 3
    let Kbar : Fin 5 → ℝ := fun _ ↦ 8 * Real.pi
    (¬ ∃ rbar : Fin 5 → ℝ,
      IsGeneralizedSpherePackingMetric K₀ rbar ∧ scalarCurvature K₀ rbar = Kbar) ∧
    ∃ r₀ : Fin 5 → ℝ, IsGeneralizedSpherePackingMetric K₀ r₀ ∧
      (∃ (γ_R : ℝ → Fin 5 → ℝ) (r_lim : Fin 5 → ℝ),
        IsRicciFlowSolutionOn K₀ Kbar r₀ (Set.Ici 0) γ_R ∧
        Filter.Tendsto γ_R Filter.atTop (nhds r_lim)) ∧
      (∃ (γ_C : ℝ → Fin 5 → ℝ) (r_lim : Fin 5 → ℝ),
        IsCalabiFlowSolutionOn K₀ Kbar r₀ (Set.Ici 0) γ_C ∧
        Filter.Tendsto γ_C Filter.atTop (nhds r_lim)) := by
  intro K₀ Kbar
  refine ⟨not_exists_metric_eight_pi_standardFourSimplexBoundary, ?_⟩
  let vR : ℝ → ℝ := fun u ↦ -24 * symHalfAngle u
  let vC : ℝ → ℝ := fun u ↦ -576 * deriv symHalfAngle u * symHalfAngle u
  have hvR_cd : ContDiff ℝ 1 vR :=
    (contDiff_const.mul contDiff_symHalfAngle).of_le (by simp)
  have hvR_d0 : HasDerivAt vR (-24) 0 :=
    (hasDerivAt_symHalfAngle_zero.const_mul (-24)).congr_deriv (by ring)
  have hderiv_sym_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv symHalfAngle) :=
    (contDiff_infty_iff_deriv.mp contDiff_symHalfAngle).2
  have hvC_cd : ContDiff ℝ 1 vC :=
    ((contDiff_const.mul hderiv_sym_cd).mul contDiff_symHalfAngle).of_le (by simp)
  have hvC_d0 : HasDerivAt vC (-576) 0 := by
    have hf : DifferentiableAt ℝ (fun u ↦ -576 * deriv symHalfAngle u) 0 :=
      (contDiff_const.mul hderiv_sym_cd).differentiable (by simp) 0
    have hd0 : deriv symHalfAngle 0 = 1 := hasDerivAt_symHalfAngle_zero.deriv
    exact (hf.hasDerivAt.mul hasDerivAt_symHalfAngle_zero).congr_deriv
      (by simp [symHalfAngle_zero, hd0])
  obtain ⟨δR, hδR, hodeR⟩ :=
    exists_delta_pos_decay_ode hvR_cd (by simp [vR, symHalfAngle_zero]) hvR_d0 (by norm_num)
  obtain ⟨δC, hδC, hodeC⟩ :=
    exists_delta_pos_decay_ode hvC_cd (by simp [vC, symHalfAngle_zero]) hvC_d0 (by norm_num)
  let u₀ : ℝ := min δR δC / 2
  have hu₀_pos : 0 < u₀ := half_pos (lt_min hδR hδC)
  obtain ⟨uR, huR0, huR, hlimR⟩ := hodeR u₀
    ⟨hu₀_pos, (half_lt_self (lt_min hδR hδC)).trans_le (min_le_left _ _)⟩
  obtain ⟨uC, huC0, huC, hlimC⟩ := hodeC u₀
    ⟨hu₀_pos, (half_lt_self (lt_min hδR hδC)).trans_le (min_le_right _ _)⟩
  refine ⟨fun _ ↦ u₀, isGeneralizedSpherePackingMetric_iff_forall_pos.mpr fun _ ↦ hu₀_pos, ?_, ?_⟩
  · refine ⟨fun t _ ↦ uR t, fun _ ↦ 0, ?_, tendsto_pi_nhds.mpr fun _ ↦ hlimR⟩
    rw [isRicciFlowSolutionOn_iff]
    refine ⟨by ext; exact huR0, fun t ht ↦ ⟨const_mem_admissibleSpace K₀ (huR t ht).1, ?_⟩⟩
    refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    rw [ricciFlowField_const_eight_pi_standardFourSimplexBoundary (huR t ht).1 i]
    exact (huR t ht).2.hasDerivWithinAt
  · refine ⟨fun t _ ↦ uC t, fun _ ↦ 0, ?_, tendsto_pi_nhds.mpr fun _ ↦ hlimC⟩
    rw [isCalabiFlowSolutionOn_iff]
    refine ⟨by ext; exact huC0, fun t ht ↦ ⟨const_mem_admissibleSpace K₀ (huC t ht).1, ?_⟩⟩
    refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    rw [calabiFlowField_const_eight_pi_standardFourSimplexBoundary (huC t ht).1 i]
    exact (huC t ht).2.hasDerivWithinAt

end BoundaryCounterexample

/-! ### 3. Combined Existential Packaging of Uniform Upper Bounds and Collar Convergence -/

section PackagedRicciConvergence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Combined uniform upper bound and strict collar global exponential convergence for the
combinatorial Ricci flow**: if `IsGeneralizedSpherePackingMetric K rbar`,
`scalarCurvature K rbar = Kbar`, and `r₀ ∈ admissibleSpace K`, then there exists `M > 0` such that:
1. every forward combinatorial Ricci flow solution from `r₀` on `[0, T)` (`T > 0`) or `[0, ∞)` is
   uniformly bounded above by `M` in every coordinate; and
2. for every collar parameter `c ∈ (0, M)`, the curvature bounds satisfy `C₁(M) < C₂(M, c)` and
   `C₁(M) < Kbar i` at every vertex `i`, and whenever `Kbar i ∈ (C₁(M), C₂(M, c)]` for all `i`, the
   combinatorial Ricci flow starting at `r₀` exists uniquely for all $t \geq 0$ in a compact
   positive box and converges exponentially fast to `rbar`. -/
theorem exists_upperBound_and_collar_ricciFlow_global_expConv
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {Kbar rbar r₀ : V → ℝ} (hrbar : IsGeneralizedSpherePackingMetric K rbar)
    (hKbar : scalarCurvature K rbar = Kbar) (hr₀ : r₀ ∈ admissibleSpace K) :
    ∃ M > 0,
      ((∀ (T : ℝ) (γ : ℝ → V → ℝ), 0 < T → IsRicciFlowSolutionOn K Kbar r₀ (Set.Ico 0 T) γ →
          ∀ t ∈ Set.Ico 0 T, ∀ i : V, γ t i ≤ M) ∧
        (∀ γ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ →
          ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : V, γ t i ≤ M)) ∧
      ∀ {c : ℝ}, c ∈ Set.Ioo 0 M →
        (∀ i : V,
          ricciLowerCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M <
            ricciUpperCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M c ∧
          ricciLowerCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M < Kbar i) ∧
        ((∀ i : V, Kbar i ∈ Set.Ioc
            (ricciLowerCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M)
            (ricciUpperCurvatureBound (boundaryEulerChar K i) (vertexTetraDegree K i) M c)) →
          ∃ γ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) γ ∧
            (∃ m > 0, ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : V, m ≤ γ t i ∧ γ t i ≤ M) ∧
            (∃ C > 0, ∃ α > 0, ∀ t ∈ Set.Ici (0 : ℝ), ‖γ t - rbar‖ ≤ C * Real.exp (-α * t)) ∧
            Filter.Tendsto γ Filter.atTop (nhds rbar) ∧
            ∀ δγ : ℝ → V → ℝ, IsRicciFlowSolutionOn K Kbar r₀ (Set.Ici 0) δγ →
              Set.EqOn δγ γ (Set.Ici 0)) := by
  obtain ⟨M₀, hM₀_pos, hsub₀, hIco₀, hIci₀⟩ := exists_upperBound_of_ricciFlow K hrbar hKbar r₀
  let M : ℝ := M₀ + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hsub : ∀ r ∈ admissibleSpace K,
      shiftedEnergyPotential K Kbar rbar r ≤ shiftedEnergyPotential K Kbar rbar r₀ →
      ∀ i : V, r i ≤ M :=
    fun r hr hle i ↦ (hsub₀ r hr hle i).trans (by dsimp [M]; linarith)
  have hrbar_mem : rbar ∈ admissibleSpace K := mem_admissibleSpace_iff.mpr hrbar
  have hrbar_pos := isGeneralizedSpherePackingMetric_iff_forall_pos.mp hrbar
  have hrbar_lt : ∀ j : V, rbar j < M := fun j ↦ by
    have hle₀ := hsub₀ rbar hrbar_mem ((shiftedEnergyPotential_self K Kbar rbar).trans_le
      ((shiftedEnergyPotential_nonneg_and_bdd_sublevel K hrbar hKbar).1 r₀ hr₀).1) j
    dsimp [M]; linarith
  refine ⟨M, hM_pos,
    ⟨fun T γ hT hsol t ht i ↦ (hIco₀ T γ hT hsol t ht i).trans (by dsimp [M]; linarith),
     fun γ hsol t ht i ↦ (hIci₀ γ hsol t ht i).trans (by dsimp [M]; linarith)⟩,
    fun {c} hc ↦ ⟨fun i ↦ ⟨ricciLowerCurvatureBound_lt_ricciUpperCurvatureBound_vertex K
        hc.1 hc.2 i, ?_⟩,
      fun hIoc ↦ (ricciFlow_global_expConv_of_curvature_le_collarBound K hrbar hKbar hr₀ hsub hc
        fun i ↦ (hIoc i).2).2⟩⟩
  have hne : ((tetrahedra K).filter (fun σ ↦ i ∈ σ)).Nonempty :=
    Finset.card_pos.mp (vertexTetraDegree_def K i ▸ vertexTetraDegree_pos K i)
  rw [← hKbar, ricciLowerCurvatureBound_def, scalarCurvature_eq_two_pi_eulerChar_add_area,
    boundaryArea_def]
  refine add_lt_add_right ?_ _
  have hlt : ∀ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
      areaLowerBoundSharp M < vertexTriangleAreaOnTetra rbar σ i := fun σ hσ ↦ by
    obtain ⟨hσt, hiσ⟩ := Finset.mem_filter.mp hσ
    obtain ⟨j, k, h, heq⟩ := exists_triple_vertexTriangleAreaOnTetra_eq rbar hσt hiσ
    exact heq ▸ spVertexTriangleArea_gt_areaLowerBoundSharp_of_lt
      (hrbar_pos i) (hrbar_pos j) (hrbar_pos k) (hrbar_pos h)
      (hrbar_lt i).le (hrbar_lt j).le (hrbar_lt k).le (hrbar_lt h).le (Or.inl (hrbar_lt i))
  calc (vertexTetraDegree K i : ℝ) * areaLowerBoundSharp M
      = ∑ _σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), areaLowerBoundSharp M := by
        rw [Finset.sum_const, nsmul_eq_mul, ← vertexTetraDegree_def]
    _ < ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), vertexTriangleAreaOnTetra rbar σ i :=
        Finset.sum_lt_sum_of_nonempty hne hlt

end PackagedRicciConvergence

end Papers.arxiv_2309_01205
