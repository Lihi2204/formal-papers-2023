module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Xu, Shangyou Zhang, "A family of
   stabilizer-free virtual elements on triangular meshes", arXiv:2309.09660,
   https://arxiv.org/abs/2309.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09660.Convergence
public import Papers.arxiv_2309_09660.UnitSquareRegularity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Unconditional Unit-Square $H^2$-Regularity, Uniform-Mesh Convergence, and Section 4 Benchmark

Combines the general convergence estimates of Section 3 (`Convergence.lean`) with the
unconditional unit-square Dirichlet $H^2$-regularity and Fourier sine benchmark of
`UnitSquareRegularity.lean` (`arXiv:2309.09660`, Sections 3–4):

1. **Unconditional dual $H^2$-regularity (`\label{r}`)**:
   `hasDualH2Regularity_unitSquareOpen : HasDualH2Regularity unitSquareOpens 1`.
2. **Explicit $O(N^{-k})$ and $O(N^{-(k+1)})$ convergence on `uniformTriMesh N hN`**:
   `sfVem_h1_error_bound_uniformTriMesh`, `sfVem_h1_error_bound_tilde_uniformTriMesh`,
   `sfVem_l2_error_bound_uniformTriMesh`, `sfVem_l2_error_bound_tilde_uniformTriMesh`, and their
   `Tendsto ... atTop (𝓝 0)` asymptotic convergence corollaries.
3. **Section 4 benchmark `\eqref{s-1}` ($u(x,y) = \sin(\pi x)\sin(\pi y)$)**:
   `sfVem_benchmark_h1_error_bound_uniformTriMesh`,
   `sfVem_benchmark_l2_error_bound_uniformTriMesh`, and the nontrivial-solution witness
   `sfVemSolution_benchmark_ne_zero`.

## Main declarations

* `hasDualH2Regularity_unitSquareOpen`.
* `sfVem_h1_error_bound_uniformTriMesh`, `sfVem_h1_error_bound_tilde_uniformTriMesh`,
  `tendsto_sfVem_h1_error_uniformTriMesh`.
* `sfVem_l2_error_bound_uniformTriMesh`, `sfVem_l2_error_bound_tilde_uniformTriMesh`,
  `tendsto_sfVem_l2_error_uniformTriMesh`.
* `sfVem_benchmark_h1_error_bound_uniformTriMesh`,
  `sfVem_benchmark_l2_error_bound_uniformTriMesh`, `sfVemSolution_benchmark_ne_zero`.

## Source correspondence

`main.tex` (`arXiv:2309.09660`, Sections 3–4):
`\label{h-1}`, `\label{r}`, `\label{d2}`, and `\label{s-1}` (lines 330–400, 605–627).
-/

public section

namespace Papers.arxiv_2309_09660

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement FiniteElement.TaylorHood PaperLib.FiniteElement.TaylorHood
open scoped ContDiff ENNReal Gradient InnerProductSpace Real RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Unconditional Dual $H^2$-Regularity on `(0, 1)^2` (`\label{r}`) -/

section DualH2Regularity

/-- **Unconditional dual $H^2$-regularity on the open unit square `(0, 1)^2` (`\label{r}`)**:
the homogeneous Dirichlet Poisson problem on `unitSquareOpens` satisfies
`HasDualH2Regularity unitSquareOpens 1`. -/
theorem hasDualH2Regularity_unitSquareOpen : HasDualH2Regularity unitSquareOpens 1 := by
  rw [hasDualH2Regularity_iff, unitSquareOpens_def]
  refine ⟨zero_le_one, fun g ↦ ?_⟩
  obtain ⟨w, hw0, hw_sol, hw_reg⟩ := exists_wkp2_isWeakSolutionDirichlet_unitSquareOpen g
  exact ⟨w, hw0, hw_sol, by simpa only [one_mul] using hw_reg⟩

end DualH2Regularity

/-! ### 2. Explicit Uniform-Triangulation Convergence Rates on `(0, 1)^2` -/

section UniformMeshConvergence

/-- **Uniform-mesh $O(N^{-k})$ $H^1$ error estimate on `(0, 1)^2` (`\label{h-1}`)**:
for every `N ≥ 1`, polynomial degree `k ≥ 1`, and weak solution
`u ∈ W^{k+1,2}((0,1)^2) ∩ H^1_0((0,1)^2)` of `-Δ u = f`,
`‖∇(u - u_h)‖_{L^2} ≤ C(k) * N^{-k} * ‖D^{k+1} u‖_{L^2}`. -/
theorem sfVem_h1_error_bound_uniformTriMesh (N : ℕ) (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    {f : Lp ℝ 2 (volume.restrict unitSquareOpen)}
    (u : TauCeti.Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 (k + 1))
    (hu0 : TauCeti.Wkp.firstOrder k u ∈
      TauCeti.w1p0Submodule volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2)
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      ⟨TauCeti.Wkp.firstOrder k u, hu0⟩) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u -
        globalHctZeroToW1p (isConformingMesh_uniformTriMesh N hN) k
          (sfVemSolution (isConformingMesh_uniformTriMesh N hN) k f).1)‖ ≤
      (2 ^ (k + 1) * brambleHilbertRefConst k hk *
          (2 + 2 * Real.sqrt 2) * Real.sqrt 2 ^ k) *
        (N : ℝ)⁻¹ ^ k * ‖TauCeti.Wkp.iteratedGradient k u‖ := by
  have hbound := sfVem_h1_error_bound (isConformingMesh_uniformTriMesh N hN) hk u hu0 hu_sol
  rw [simplexMeshDiam_uniformTriMesh N hN] at hbound
  refine hbound.trans_eq ?_
  rw [div_eq_mul_inv, mul_pow]; ring

/-- Equivalent uniform-mesh $O(N^{-k})$ $H^1$ error estimate for `sfVemTildeSolution`. -/
theorem sfVem_h1_error_bound_tilde_uniformTriMesh (N : ℕ) (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    {f : Lp ℝ 2 (volume.restrict unitSquareOpen)}
    (u : TauCeti.Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 (k + 1))
    (hu0 : TauCeti.Wkp.firstOrder k u ∈
      TauCeti.w1p0Submodule volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2)
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      ⟨TauCeti.Wkp.firstOrder k u, hu0⟩) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u -
        globalHctZeroToW1p (isConformingMesh_uniformTriMesh N hN) k
          (globalHctGradInterp (isConformingMesh_uniformTriMesh N hN) k
            (sfVemTildeSolution (isConformingMesh_uniformTriMesh N hN) k f)))‖ ≤
      (2 ^ (k + 1) * brambleHilbertRefConst k hk *
          (2 + 2 * Real.sqrt 2) * Real.sqrt 2 ^ k) *
        (N : ℝ)⁻¹ ^ k * ‖TauCeti.Wkp.iteratedGradient k u‖ := by
  rw [globalHctGradInterp_sfVemTildeSolution]
  exact sfVem_h1_error_bound_uniformTriMesh N hN hk u hu0 hu_sol

/-- **Unconditional uniform-mesh $O(N^{-(k+1)})$ $L^2$ error estimate on `(0, 1)^2`
(`\label{d2}`)**: using unconditional $H^2$-regularity (`hasDualH2Regularity_unitSquareOpen`),
for every `N ≥ 1`, `k ≥ 1`, and `u ∈ W^{k+1,2}((0,1)^2) ∩ H^1_0((0,1)^2)` solving `-Δ u = f`,
`‖u - u_h‖_{L^2} ≤ C(k) * N^{-(k+1)} * ‖D^{k+1} u‖_{L^2}`. -/
theorem sfVem_l2_error_bound_uniformTriMesh (N : ℕ) (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    {f : Lp ℝ 2 (volume.restrict unitSquareOpen)}
    (u : TauCeti.Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 (k + 1))
    (hu0 : TauCeti.Wkp.firstOrder k u ∈
      TauCeti.w1p0Submodule volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2)
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      ⟨TauCeti.Wkp.firstOrder k u, hu0⟩) :
    ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder k u -
        globalHctZeroToW1p (isConformingMesh_uniformTriMesh N hN) k
          (sfVemSolution (isConformingMesh_uniformTriMesh N hN) k f).1)‖ ≤
      (4 * brambleHilbertRefConst 1 le_rfl *
          (2 ^ (k + 1) * brambleHilbertRefConst k hk) *
          (2 + 2 * Real.sqrt 2) ^ 2 * Real.sqrt 2 ^ (k + 1)) *
        (N : ℝ)⁻¹ ^ (k + 1) * ‖TauCeti.Wkp.iteratedGradient k u‖ := by
  have hreg : HasDualH2Regularity ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 1 := by
    simpa only [unitSquareOpens_def] using hasDualH2Regularity_unitSquareOpen
  have hbound := sfVem_l2_error_bound (isConformingMesh_uniformTriMesh N hN) hreg hk u hu0 hu_sol
  rw [simplexMeshDiam_uniformTriMesh N hN] at hbound
  refine hbound.trans_eq ?_
  rw [div_eq_mul_inv, mul_pow]; ring

/-- Equivalent unconditional uniform-mesh $O(N^{-(k+1)})$ $L^2$ error estimate for
`sfVemTildeSolution`. -/
theorem sfVem_l2_error_bound_tilde_uniformTriMesh (N : ℕ) (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    {f : Lp ℝ 2 (volume.restrict unitSquareOpen)}
    (u : TauCeti.Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 (k + 1))
    (hu0 : TauCeti.Wkp.firstOrder k u ∈
      TauCeti.w1p0Submodule volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2)
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      ⟨TauCeti.Wkp.firstOrder k u, hu0⟩) :
    ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder k u -
        globalHctZeroToW1p (isConformingMesh_uniformTriMesh N hN) k
          (globalHctGradInterp (isConformingMesh_uniformTriMesh N hN) k
            (sfVemTildeSolution (isConformingMesh_uniformTriMesh N hN) k f)))‖ ≤
      (4 * brambleHilbertRefConst 1 le_rfl *
          (2 ^ (k + 1) * brambleHilbertRefConst k hk) *
          (2 + 2 * Real.sqrt 2) ^ 2 * Real.sqrt 2 ^ (k + 1)) *
        (N : ℝ)⁻¹ ^ (k + 1) * ‖TauCeti.Wkp.iteratedGradient k u‖ := by
  rw [globalHctGradInterp_sfVemTildeSolution]
  exact sfVem_l2_error_bound_uniformTriMesh N hN hk u hu0 hu_sol

/-- Asymptotic $H^1$ convergence `‖∇(u - u_{h_N})‖_{L^2((0,1)^2)} → 0` as `N → ∞` (`k ≥ 1`). -/
theorem tendsto_sfVem_h1_error_uniformTriMesh {k : ℕ} (hk : 1 ≤ k)
    {f : Lp ℝ 2 (volume.restrict unitSquareOpen)}
    (u : TauCeti.Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 (k + 1))
    (hu0 : TauCeti.Wkp.firstOrder k u ∈
      TauCeti.w1p0Submodule volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2)
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      ⟨TauCeti.Wkp.firstOrder k u, hu0⟩) :
    Tendsto (fun N : ℕ ↦
      if hN : 0 < N then
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u -
          globalHctZeroToW1p (isConformingMesh_uniformTriMesh N hN) k
            (sfVemSolution (isConformingMesh_uniformTriMesh N hN) k f).1)‖
      else 0) atTop (𝓝 0) := by
  let C : ℝ := 2 ^ (k + 1) * brambleHilbertRefConst k hk *
    (2 + 2 * Real.sqrt 2) * Real.sqrt 2 ^ k * ‖TauCeti.Wkp.iteratedGradient k u‖
  have hlim : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹) ^ k) atTop (𝓝 ((0 : ℝ) ^ k)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow k
    rw [zero_pow (by omega : k ≠ 0)] at hinv
    simpa only [mul_zero] using tendsto_const_nhds.mul hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ by split_ifs <;> positivity)
    (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hpos : 0 < N := Nat.pos_of_ne_zero (by omega)
  rw [dite_eq_left hpos]
  exact (sfVem_h1_error_bound_uniformTriMesh N hpos hk u hu0 hu_sol).trans_eq (by ring)

/-- Unconditional asymptotic $L^2$ convergence `‖u - u_{h_N}‖_{L^2((0,1)^2)} → 0` as `N → ∞`
(`k ≥ 1`). -/
theorem tendsto_sfVem_l2_error_uniformTriMesh {k : ℕ} (hk : 1 ≤ k)
    {f : Lp ℝ 2 (volume.restrict unitSquareOpen)}
    (u : TauCeti.Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 (k + 1))
    (hu0 : TauCeti.Wkp.firstOrder k u ∈
      TauCeti.w1p0Submodule volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2)
    (hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      ⟨TauCeti.Wkp.firstOrder k u, hu0⟩) :
    Tendsto (fun N : ℕ ↦
      if hN : 0 < N then
        ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder k u -
          globalHctZeroToW1p (isConformingMesh_uniformTriMesh N hN) k
            (sfVemSolution (isConformingMesh_uniformTriMesh N hN) k f).1)‖
      else 0) atTop (𝓝 0) := by
  let C : ℝ := 4 * brambleHilbertRefConst 1 le_rfl *
    (2 ^ (k + 1) * brambleHilbertRefConst k hk) * (2 + 2 * Real.sqrt 2) ^ 2 *
    Real.sqrt 2 ^ (k + 1) * ‖TauCeti.Wkp.iteratedGradient k u‖
  have hlim : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹) ^ (k + 1)) atTop (𝓝 ((0 : ℝ) ^ (k + 1))) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow (k + 1)
    rw [zero_pow (Nat.succ_ne_zero k)] at hinv
    simpa only [mul_zero] using tendsto_const_nhds.mul hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ by split_ifs <;> positivity)
    (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hpos : 0 < N := Nat.pos_of_ne_zero (by omega)
  rw [dite_eq_left hpos]
  exact (sfVem_l2_error_bound_uniformTriMesh N hpos hk u hu0 hu_sol).trans_eq (by ring)

end UniformMeshConvergence

/-! ### 3. Section 4 Benchmark Convergence and Nontriviality (`\label{s-1}`) -/

section BenchmarkInstantiation

/-- **Section 4 benchmark $O(N^{-k})$ $H^1$ error bound (`\eqref{s-1}`)**: for
$u(x, y) = \sin(\pi x)\sin(\pi y)$ on `(0, 1)^2` and every `N ≥ 1`, `k ≥ 1`, the SF-VEM
solution for `benchmarkForcingLp` converges at order $O(N^{-k})$ in $H^1((0,1)^2)$. -/
theorem sfVem_benchmark_h1_error_bound_uniformTriMesh (N : ℕ) (hN : 0 < N)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k (benchmarkExactWkp k) -
        globalHctZeroToW1p (isConformingMesh_uniformTriMesh N hN) k
          (sfVemSolution (isConformingMesh_uniformTriMesh N hN) k benchmarkForcingLp).1)‖ ≤
      (2 ^ (k + 1) * brambleHilbertRefConst k hk *
          (2 + 2 * Real.sqrt 2) * Real.sqrt 2 ^ k) *
        (N : ℝ)⁻¹ ^ k * ‖TauCeti.Wkp.iteratedGradient k (benchmarkExactWkp k)‖ :=
  sfVem_h1_error_bound_uniformTriMesh N hN hk (benchmarkExactWkp k)
    (benchmarkExactWkp_firstOrder_mem_w1p0 k) (benchmarkExactWkp_isWeakSolution k)

/-- **Section 4 benchmark $O(N^{-(k+1)})$ $L^2$ error bound (`\eqref{s-1}`)**: for
$u(x, y) = \sin(\pi x)\sin(\pi y)$ on `(0, 1)^2` and every `N ≥ 1`, `k ≥ 1`, the SF-VEM
solution for `benchmarkForcingLp` converges at order $O(N^{-(k+1)})$ in $L^2((0,1)^2)$. -/
theorem sfVem_benchmark_l2_error_bound_uniformTriMesh (N : ℕ) (hN : 0 < N)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder k (benchmarkExactWkp k) -
        globalHctZeroToW1p (isConformingMesh_uniformTriMesh N hN) k
          (sfVemSolution (isConformingMesh_uniformTriMesh N hN) k benchmarkForcingLp).1)‖ ≤
      (4 * brambleHilbertRefConst 1 le_rfl *
          (2 ^ (k + 1) * brambleHilbertRefConst k hk) *
          (2 + 2 * Real.sqrt 2) ^ 2 * Real.sqrt 2 ^ (k + 1)) *
        (N : ℝ)⁻¹ ^ (k + 1) * ‖TauCeti.Wkp.iteratedGradient k (benchmarkExactWkp k)‖ :=
  sfVem_l2_error_bound_uniformTriMesh N hN hk (benchmarkExactWkp k)
    (benchmarkExactWkp_firstOrder_mem_w1p0 k) (benchmarkExactWkp_isWeakSolution k)

/-- Non-degeneracy witness for the discrete SF-VEM solver on the `N = 2` uniform mesh
(`unitSquareOpen`): for every `k ≥ 1`, the discrete SF-VEM solution for the Section 4 forcing
`benchmarkForcingLp` is strictly nonzero. -/
theorem sfVemSolution_benchmark_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    sfVemSolution (isConformingMesh_uniformTriMesh 2 (by norm_num)) k benchmarkForcingLp ≠ 0 := by
  intro h0
  let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
  let cHat : lagrangeZeroSpace hmesh k :=
    ⟨courantHatScalarFE k hk, fun b hb x hx ↦
      courantHatScalarFE_eq_zero_on_frontier k hk ((mem_boundaryMeshFacets_iff.mp hb).2 hx)⟩
  let v_h : vemInterpSpace hmesh k :=
    ⟨lagrangeZeroToGlobalHctZero hmesh k cHat,
      (mem_vemInterpSpace_iff (hmesh := hmesh) (k := k)).mpr
        ⟨lagrangeZeroToVem hmesh k cHat, globalHctGradInterp_lagrangeZero hmesh k cHat⟩⟩
  have heq := inner_gradient_sfVemSolution_eq hmesh k benchmarkForcingLp v_h
  have hzero : ⟪benchmarkForcingLp,
      TauCeti.W1p.value (globalHctZeroToW1p hmesh k v_h.1)⟫ = 0 := by
    rw [← heq, h0]
    have hg0 : TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k (0 : vemInterpSpace hmesh k).1) =
        0 := by
      change TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k 0) = 0
      rw [map_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
    rw [hg0, inner_zero_left]
  have hv_l2 : TauCeti.W1p.value (globalHctZeroToW1p hmesh k v_h.1) =
      globalHctZeroToL2 hmesh k (lagrangeZeroToGlobalHctZero hmesh k cHat) :=
    (globalHctZeroToL2_apply hmesh k _).symm
  rw [hv_l2] at hzero
  have hint0 : ∫ x in unitSquareOpen, benchmarkForcingFun x * courantHatUnitSquare2Fun x = 0 := by
    have hin : ⟪benchmarkForcingLp,
        globalHctZeroToL2 hmesh k (lagrangeZeroToGlobalHctZero hmesh k cHat)⟫ =
        ∫ x in unitSquareOpen, benchmarkForcingFun x * courantHatUnitSquare2Fun x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_benchmarkForcingLp, coeFn_globalHctZeroToL2_ae hmesh k
        (lagrangeZeroToGlobalHctZero hmesh k cHat),
        ae_restrict_mem isOpen_unitSquareOpen.measurableSet] with x hfx hcx hxU
      rw [hfx, hcx, lagrangeZeroToGlobalHctZero_apply]
      change (courantHatScalarFE k hk x) * benchmarkForcingFun x = _
      rw [courantHatScalarFE_apply_of_mem_closure k hk (subset_closure hxU), mul_comm]
    exact hin.symm.trans hzero
  have hcont : ContinuousOn (fun x : Vec2 ↦ benchmarkForcingFun x * courantHatUnitSquare2Fun x)
      unitSquareOpen :=
    ((contDiff_benchmarkExactFun.continuous.const_mul (2 * π ^ 2)).mul
      continuous_courantHatUnitSquare2Fun).continuousOn
  have hnn : ∀ x ∈ unitSquareOpen, 0 ≤ benchmarkForcingFun x * courantHatUnitSquare2Fun x :=
    fun x hx ↦ by
      rw [mem_unitSquareOpen_iff] at hx
      have hs0 : 0 ≤ Real.sin (π * x 0) :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1.1)
          (mul_lt_of_lt_one_right Real.pi_pos hx.1.2)).le
      have hs1 : 0 ≤ Real.sin (π * x 1) :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.2.1)
          (mul_lt_of_lt_one_right Real.pi_pos hx.2.2)).le
      have hf : 0 ≤ benchmarkForcingFun x := by
        rw [benchmarkForcingFun_apply, benchmarkExactFun_apply]
        positivity
      have hc : 0 ≤ courantHatUnitSquare2Fun x := by
        rw [courantHatUnitSquare2Fun_def]; exact le_max_left _ _
      exact mul_nonneg hf hc
  have hmid : vec2 (1 / 2) (1 / 2) ∈ unitSquareOpen := by
    rw [mem_unitSquareOpen_iff, vec2_zero, vec2_one]
    constructor <;> constructor <;> norm_num
  have hpos_mid : 0 < benchmarkForcingFun (vec2 (1 / 2) (1 / 2)) *
      courantHatUnitSquare2Fun (vec2 (1 / 2) (1 / 2)) := by
    have hc1 : courantHatUnitSquare2Fun (vec2 (1 / 2) (1 / 2)) = 1 := by
      rw [← courantHatScalarFE_apply_of_mem_closure k hk (subset_closure hmid)]
      exact courantHatScalarFE_one_half k hk
    rw [benchmarkForcingFun_apply, benchmarkExactFun_center, hc1, mul_one, mul_one]
    positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.eventually_and.mpr ⟨isOpen_unitSquareOpen.mem_nhds hmid,
      ((hcont _ hmid).continuousAt (isOpen_unitSquareOpen.mem_nhds hmid)).eventually
        (Ioi_mem_nhds (half_lt_self hpos_mid))⟩)
  have hsub : Metric.ball (vec2 (1 / 2) (1 / 2)) r ⊆ unitSquareOpen := fun z hz ↦ (hball hz).1
  have hvol_pos : 0 < (volume : Measure Vec2).real (Metric.ball (vec2 (1 / 2) (1 / 2)) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' isBounded_ball.measure_lt_top.ne
  have hint_pos :
      0 < ∫ x in unitSquareOpen, benchmarkForcingFun x * courantHatUnitSquare2Fun x := by
    have _ : IsFiniteMeasure (volume.restrict unitSquareOpen) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen]; exact ENNReal.one_lt_top⟩
    have hfn_int : IntegrableOn (fun x ↦ benchmarkForcingFun x * courantHatUnitSquare2Fun x)
        unitSquareOpen volume :=
      (((contDiff_benchmarkExactFun.continuous.const_mul (2 * π ^ 2)).mul
        continuous_courantHatUnitSquare2Fun).continuousOn.integrableOn_compact
        isCompact_unitSquareClosed).mono_set (closure_unitSquareOpen ▸ subset_closure)
    let _ : IsFiniteMeasure (volume.restrict (Metric.ball (vec2 (1 / 2) (1 / 2)) r)) :=
      ⟨by simpa using isBounded_ball.measure_lt_top⟩
    have hlow : ((benchmarkForcingFun (vec2 (1 / 2) (1 / 2)) *
          courantHatUnitSquare2Fun (vec2 (1 / 2) (1 / 2))) / 2) *
          (volume : Measure Vec2).real (Metric.ball (vec2 (1 / 2) (1 / 2)) r) ≤
        ∫ x in unitSquareOpen, benchmarkForcingFun x * courantHatUnitSquare2Fun x :=
      calc _ = ∫ _x in Metric.ball (vec2 (1 / 2) (1 / 2)) r,
            (benchmarkForcingFun (vec2 (1 / 2) (1 / 2)) *
              courantHatUnitSquare2Fun (vec2 (1 / 2) (1 / 2))) / 2 := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Metric.ball (vec2 (1 / 2) (1 / 2)) r,
            benchmarkForcingFun x * courantHatUnitSquare2Fun x :=
            setIntegral_mono_on (integrable_const _) (hfn_int.mono_set hsub) measurableSet_ball
              fun z hz ↦ (hball hz).2.le
        _ ≤ ∫ x in unitSquareOpen, benchmarkForcingFun x * courantHatUnitSquare2Fun x :=
            setIntegral_mono_set hfn_int
              ((ae_restrict_iff' isOpen_unitSquareOpen.measurableSet).mpr (.of_forall hnn))
              hsub.eventuallySubset
    exact lt_of_lt_of_le (mul_pos (half_pos hpos_mid) hvol_pos) hlow
  exact hint_pos.ne' hint0

end BenchmarkInstantiation

end Papers.arxiv_2309_09660

end
