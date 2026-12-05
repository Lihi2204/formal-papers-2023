module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianci Huang, Charles Naudet, Matthew J.
   Zahr, "High-order implicit shock tracking boundary conditions for flows with parametrized
   shocks", arXiv:2304.11427 (v1), https://arxiv.org/abs/2304.11427v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_11427.CompressibleEuler
public import Papers.arxiv_2304_11427.DiscontinuousGalerkin
public import Papers.arxiv_2304_11427.EulerRiemannSweep
public import Papers.arxiv_2304_11427.HoistContinuation
public import Papers.arxiv_2304_11427.HoistOptimization
public import Papers.arxiv_2304_11427.ShockBoundaryDG
public import Papers.arxiv_2304_11427.TransformedConservation

/-!
# High-Order Implicit Shock Tracking Boundary Conditions for Flows with Parametrized Shocks

This umbrella module exports the Lean 4 formalization of Tianci Huang, Charles Naudet, and
Matthew J. Zahr, *"High-order implicit shock tracking boundary conditions for flows with
parametrized shocks"*, `arXiv:2304.11427v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) only, with zero additional axioms or unproven hypotheses.

## Mathematical scope

* **Continuum governing equations and curvilinear pullbacks (`TransformedConservation`)**:
  steady inviscid conservation laws `∇ · F(U) = S(U)`, steady Rankine–Hugoniot jump conditions,
  `C²` reference-to-physical domain diffeomorphisms, the multidimensional nonlinear Piola identity,
  curved-mesh free-stream preservation, conservation-law pullback equivalence, and Nanson normal
  jump equivalence.
* **High-order DG discretization and shock-boundary theory (`DiscontinuousGalerkin`,
  `ShockBoundaryDG`)**: broken-polynomial $L^2$ DG trial/test spaces $\mathcal{V}_h^p$, continuous
  piecewise-polynomial domain-mapping spaces $\mathcal{W}_h$ and $[\mathcal{W}_h]^d$, exact
  polynomial DoF formulas, consistent and conservative reference numerical fluxes, elemental
  Bochner volume/source/boundary integrals, 1D interval and $d$-dimensional box variational
  consistency, curved-mesh box free-stream preservation, algebraic residuals $r(u, x)$ and
  $R(u, x)$, upstream element removal ($K_{\mathrm{up}} \oplus K_{\mathrm{down}}$ DoF reductions
  and exact downstream residual invariance), stationary-shock boundary flux evaluation vs.
  Lax–Friedrichs dissipation discrepancy, and a 2-cell 2D space-time advection shock-alignment vs.
  misalignment witness.
* **Targeted mesh optimization and continuation solvers (`HoistOptimization`,
  `HoistContinuation`)**: isometric mesh DoF splitting $x = (x_c, (y, x_s))$, boundary-preserving
  and Dirichlet PDE-smoothed mesh parametrization $\phi(y)$, the HOIST nonlinear least-squares
  objective with exact gradient and positive-definite Levenberg–Marquardt Hessian approximations,
  SQP $\ell_1$ merit directional descent, sequential many-query analysis, Q-superlinearly
  convergent fixed-mesh Newton–Raphson flow updates, and early-terminated parameter continuation
  with certified iteration-budget bounds.
* **Compressible Euler benchmarks and Riemann sweep (`CompressibleEuler`, `EulerRiemannSweep`)**:
  steady $d$-dimensional compressible Euler equations, ideal-gas thermodynamic closures,
  first-principles Rankine–Hugoniot derivation of the Rayleigh–Pitot stagnation-pressure formula
  and strict supersonic total-pressure loss, certified rational brackets for the $M_\infty = 3$
  and $M_\infty = 10$ cylinder and sphere benchmarks, 1D unsteady space-time Euler equations,
  exact star-region Riemann pressure uniqueness and Sod-to-blast shock-speed and density-jump
  brackets, and certified supersonic Mach and 125-stage Sod-to-blast schedule properties.
* **Scope boundary on empirical CFD simulations and unstructured remeshing heuristics**: discrete
  Euler CFD solves on the unstructured 2D/3D cylinder, sphere, double-wedge, and 82-triangle
  space-time Riemann meshes, adaptive $\kappa$ parameter-tuning heuristics, empirical SQP
  convergence histories, and the stage-60 triangle remeshing heuristic for the Mach 2.8–6.8
  double-wedge experiment are empirical numerical experiments outside the formalized theorems; all
  continuum equations, jump laws, polynomial DoF reductions, solver positive-definiteness and
  local convergence theorems, and analytical stagnation and Riemann benchmarks in Sections 2–5 are
  proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_11427.directBoundaryRefFlux_eq_transformedFlux_of_rh`: on any nonsingular
  curvilinear deformation gradient `Θ`, `directBoundaryRefFlux` matches the interior transformed
  normal flux across an exact Rankine–Hugoniot jump, whereas `refLaxFriedrichsFlux` incurs the
  exact jump perturbation `(α / 2) • (uPlus - uInf)`.
* `Papers.arxiv_2304_11427.euler_normalShock_curved_boundaryFlux_discrepancy`: across any
  `(d + 1)`-dimensional supersonic compressible Euler normal shock on a curved mesh (`Θ.det ≠ 0`),
  direct physical-flux evaluation matches the downstream transformed normal flux while
  Lax–Friedrichs boundary evaluation strictly disagrees for every nonzero dissipation `α ≠ 0`.
* `Papers.arxiv_2304_11427.euler_dg_hoist_parametrized_shock_synthesis`: end-to-end joint
  synthesis uniting curved-mesh Euler DG box free-stream preservation, upstream-removal benchmark
  DoF reductions, curved-mesh Euler shock-boundary flux exactness vs. Riemann-solver discrepancy,
  Mach 3 and Mach 10 Rayleigh–Pitot normal-shock continuation, and Sod-to-blast exact Riemann
  sweep continuation.

## Source correspondence

* `arXiv:2304.11427v1`, `pap.tex` (`govern.tex`, `opt_form.tex`,
  `bndmov_solve.tex`, `numexp.tex`).

## Formalization Notes

None.
-/

public section

open Matrix Set

namespace Papers.arxiv_2304_11427

/-- Across any stationary Rankine–Hugoniot jump in physical normal direction `Θ⁻¹ᵀ *ᵥ N` on a
nonsingular deformation gradient `Θ`, direct boundary evaluation `directBoundaryRefFlux` matches
the interior transformed normal flux exactly, whereas `refLaxFriedrichsFlux` introduces the
dissipative jump discrepancy `(α / 2) • (uPlus - uInf)`. -/
theorem directBoundaryRefFlux_eq_transformedFlux_of_rh {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {uPlus uInf : Fin m → ℝ}
    {Θ : Matrix (Fin d) (Fin d) ℝ} (hΘ : Θ.det ≠ 0) {N : Fin d → ℝ}
    (hrh : IsSteadyRankineHugoniot F uPlus uInf (Θ⁻¹ᵀ.mulVec N)) (α : ℝ) :
    directBoundaryRefFlux F uInf N Θ = (transformedFlux F uPlus Θ).mulVec N ∧
      refLaxFriedrichsFlux F α uPlus uInf N Θ - (transformedFlux F uPlus Θ).mulVec N =
        (α / 2 : ℝ) • (uPlus - uInf) := by
  have hzero :
      (transformedFlux F uPlus Θ - transformedFlux F uInf Θ).mulVec N = 0 :=
    (isSteadyRankineHugoniot_transformedFlux_iff F uPlus uInf hΘ N).mpr hrh
  have heq : (transformedFlux F uInf Θ).mulVec N = (transformedFlux F uPlus Θ).mulVec N :=
    (sub_eq_zero.mp (by rwa [Matrix.sub_mulVec] at hzero)).symm
  refine ⟨by rw [directBoundaryRefFlux_apply, heq], ?_⟩
  rw [refLaxFriedrichsFlux_apply, Matrix.add_mulVec, heq,
    ← two_smul ℝ ((transformedFlux F uPlus Θ).mulVec N), smul_smul]
  norm_num

/-- Across any `(d + 1)`-dimensional supersonic compressible Euler normal shock (`1 < γ`, `0 < ρ₁`,
`0 < P₁`, `1 < M₁`) pulled back through a nonsingular curvilinear deformation gradient `Θ`,
`directBoundaryRefFlux` enforces exact Rankine–Hugoniot normal-flux balance along the reference
shock normal `Θᵀ *ᵥ e₀`, whereas `refLaxFriedrichsFlux` strictly disagrees for every `α ≠ 0`. -/
theorem euler_normalShock_curved_boundaryFlux_discrepancy (d : ℕ) {γ ρ₁ P₁ M₁ α : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hP₁ : 0 < P₁) (hM₁ : 1 < M₁) (hα : α ≠ 0)
    {Θ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΘ : Θ.det ≠ 0) :
    let uPlus := normalShockDownstreamState d γ ρ₁ P₁ M₁
    let uInf := normalShockUpstreamState d γ ρ₁ P₁ M₁
    let N := Θᵀ.mulVec (Pi.single 0 1)
    directBoundaryRefFlux (eulerSteadyFlux γ) uInf N Θ =
        (transformedFlux (eulerSteadyFlux γ) uPlus Θ).mulVec N ∧
      refLaxFriedrichsFlux (eulerSteadyFlux γ) α uPlus uInf N Θ ≠
        directBoundaryRefFlux (eulerSteadyFlux γ) uInf N Θ := by
  intro uPlus uInf N
  have hshk := isSteadyRankineHugoniot_normalShock d hγ hρ₁ hP₁ hM₁
  have hinvT : Θ⁻¹ᵀ.mulVec N = Pi.single 0 1 := by
    dsimp only [N]
    rw [Matrix.mulVec_mulVec, Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_mul Θᵀ (by simpa using hΘ), Matrix.one_mulVec]
  have hrhN : IsSteadyRankineHugoniot (eulerSteadyFlux γ) uPlus uInf (Θ⁻¹ᵀ.mulVec N) := by
    rw [hinvT]
    exact hshk.1
  have hflux := directBoundaryRefFlux_eq_transformedFlux_of_rh hΘ hrhN α
  refine ⟨hflux.1, fun heq ↦ ?_⟩
  rw [hflux.1] at heq
  have hsub := hflux.2
  rw [heq, sub_self] at hsub
  rcases smul_eq_zero.mp hsub.symm with hα0 | hu0
  · exact hα (by linarith)
  · exact hshk.2 (sub_eq_zero.mp hu0)

/-- End-to-end synthesis of `arXiv:2304.11427v1` uniting:
1. Curved-mesh `C²` box DG free-stream preservation and primitive-variable state recovery for
   positive-density steady `(d + 1)`-dimensional compressible Euler states (`γ = 7 / 5`),
2. Strict DG DoF reductions for every polynomial degree `p : ℕ` from upstream element removal
   across all four benchmark meshes (`229 → 172`, `491 → 159`, `681 → 576`, `82 → 42`),
3. Exact curved-mesh Euler shock-boundary flux balance under `directBoundaryRefFlux` versus strict
   discrepancy under `refLaxFriedrichsFlux` (`α ≠ 0`),
4. Certified Mach 3 (`(12.0609, 12.0610)`) and Mach 10 (`(129.2169, 129.2170)`) Rayleigh–Pitot
   stagnation-pressure ratios across the supersonic/hypersonic Mach benchmarks,
5. Certified Sod (`(1.75, 1.76)`) and blast (`(5.29, 5.31)`) exact 1D space-time Riemann shock
   speeds and Rankine–Hugoniot properties across the 125-stage Sod-to-blast sweep, and
6. Exact HOIST global minimization iff shock alignment (`y = 1 / 2`) for the 2-cell 2D space-time
   advection DG system on the piecewise-bilinear mesh `shearMeshMap y`. -/
theorem euler_dg_hoist_parametrized_shock_synthesis (d p' : ℕ) :
    (∀ {a b : Fin (d + 1) → ℝ}, a ≤ b →
      ∀ {Ω₀ : Set (Fin (d + 1) → ℝ)}, IsOpen Ω₀ → Set.Icc a b ⊆ Ω₀ →
      ∀ {Gmap : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}, ContDiffOn ℝ 2 Gmap Ω₀ →
      (∀ X ∈ Set.Icc a b, jacobianDet Gmap X ≠ 0) →
      ∀ {uInf : Fin (d + 1 + 2) → ℝ}, 0 < eulerDensity uInf →
      ∀ {ψ : (Fin (d + 1) → ℝ) → (Fin (d + 1 + 2) → ℝ)},
      (∀ i, (fun X ↦ ψ X i) ∈ Module.polyFunSubmodule (Fin (d + 1) → ℝ) p') →
      eulerConsState (eulerDensity uInf) (eulerVelocity uInf)
          (eulerSpecificTotalEnergy uInf) = uInf ∧
        IsElemDGWeakSol (eulerSteadyFlux (7 / 5)) 0
          (fun _ ↦ refLaxFriedrichsFlux (eulerSteadyFlux (7 / 5)) 1) (Set.Icc a b)
          (boxFaceMeasure a b) boxFaceNormal (fun _ ↦ uInf) (fun _ _ ↦ uInf) Gmap ψ) ∧
    (∀ p : ℕ,
      Module.finrank ℝ (dgElemPolySpace (Fin 172) 2 4 p) <
          Module.finrank ℝ (dgElemPolySpace (Fin 229) 2 4 p) ∧
        Module.finrank ℝ (dgElemPolySpace (Fin 159) 3 5 p) <
          Module.finrank ℝ (dgElemPolySpace (Fin 491) 3 5 p) ∧
        Module.finrank ℝ (dgElemPolySpace (Fin 576) 2 4 p) <
          Module.finrank ℝ (dgElemPolySpace (Fin 681) 2 4 p) ∧
        Module.finrank ℝ (dgElemPolySpace (Fin 42) 2 3 p) <
          Module.finrank ℝ (dgElemPolySpace (Fin 82) 2 3 p)) ∧
    (∀ {M₁ α : ℝ}, 1 < M₁ → α ≠ 0 →
      ∀ {Θ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}, Θ.det ≠ 0 →
      let uPlus := normalShockDownstreamState d (7 / 5) (7 / 5) 1 M₁
      let uInf := normalShockUpstreamState d (7 / 5) (7 / 5) 1 M₁
      let N := Θᵀ.mulVec (Pi.single 0 1)
      directBoundaryRefFlux (eulerSteadyFlux (7 / 5)) uInf N Θ =
          (transformedFlux (eulerSteadyFlux (7 / 5)) uPlus Θ).mulVec N ∧
        refLaxFriedrichsFlux (eulerSteadyFlux (7 / 5)) α uPlus uInf N Θ ≠
          directBoundaryRefFlux (eulerSteadyFlux (7 / 5)) uInf N Θ) ∧
    ((120609 / 10000 < rayleighPitotRatio (7 / 5) 3 ∧
        rayleighPitotRatio (7 / 5) 3 < 120610 / 10000) ∧
      (1292169 / 10000 < rayleighPitotRatio (7 / 5) 10 ∧
        rayleighPitotRatio (7 / 5) 10 < 1292170 / 10000)) ∧
    (∀ k : Fin (123 + 2),
      let Ξ := sodBlastSchedule 123
      let pStar := eulerRiemannStarPressure (7 / 5) 1 (Ξ k 0) (Ξ k 1) (Ξ k 2)
      let s := eulerRiemannShockSpeed (7 / 5) (Ξ k 1) (Ξ k 2) pStar
      IsSteadyRankineHugoniot (eulerSpaceTimeFlux (7 / 5))
        (eulerRiemannStarRightState (7 / 5) (Ξ k 1) (Ξ k 2) pStar)
        (eulerRiemannRightState (7 / 5) (Ξ k 1) (Ξ k 2)) ![1, -s]) ∧
    (eulerRiemannShockSpeed (7 / 5) (sodBlastRhoR 0) (sodBlastPR 0)
        (eulerRiemannStarPressure (7 / 5) 1 (sodBlastPL 0) (sodBlastRhoR 0) (sodBlastPR 0)) ∈
          Set.Ioo (175 / 100) (176 / 100) ∧
      eulerRiemannShockSpeed (7 / 5) (sodBlastRhoR 1) (sodBlastPR 1)
        (eulerRiemannStarPressure (7 / 5) 1 (sodBlastPL 1) (sodBlastRhoR 1) (sodBlastPR 1)) ∈
          Set.Ioo (529 / 100) (531 / 100)) ∧
    (∀ (u : EuclideanSpace ℝ (Fin 2)) {y : ℝ}, y ∈ Set.Ioo (-1 : ℝ) 1 →
      ((advectDGResidual u y = 0 ∧
        ∀ w : EuclideanSpace ℝ (Fin 2), ∀ y' ∈ Set.Ioo (-1 : ℝ) 1, advectDGResidual w y' = 0 →
          hoistErrObj (fun a (v : EuclideanSpace ℝ (Fin 1)) ↦ advectEnrichedDGResidual a (v 0))
              u (WithLp.toLp 2 ![y]) ≤
            hoistErrObj (fun a (v : EuclideanSpace ℝ (Fin 1)) ↦ advectEnrichedDGResidual a (v 0))
              w (WithLp.toLp 2 ![y'])) ↔ u = advectUniqueFlow (1 / 2) ∧ y = 1 / 2)) := by
  have hdof := upstreamRemoval_benchmark_dof_reductions
  have h125 := sodBlastSchedule_125_starRegion_properties
  refine ⟨fun {a b} hab {Ω₀} hΩ₀ hsub {Gmap} hG hdet {uInf} hρ {ψ} hψ ↦
      ⟨eulerConsState_recover (ne_of_gt hρ),
        isElemDGWeakSol_box_freeStream (eulerSteadyFlux (7 / 5))
          (isConsistentRefNumFlux_refLaxFriedrichsFlux (eulerSteadyFlux (7 / 5)) 1)
          hab hΩ₀ hsub hG hdet rfl hψ⟩,
    fun p ↦ ⟨hdof.1 p, hdof.2.1 p, hdof.2.2.1 p, hdof.2.2.2.1 p⟩,
    fun {M₁ α} hM₁ hα {Θ} hΘ ↦ euler_normalShock_curved_boundaryFlux_discrepancy d
      (by norm_num) (by norm_num) zero_lt_one hM₁ hα hΘ,
    ⟨rayleighPitotRatio_mach3_bounds, rayleighPitotRatio_mach10_bounds⟩,
    fun k ↦ (h125.2.2.1 k).1,
    ⟨sod_eulerRiemannShockSpeed_mem_Ioo, blast_eulerRiemannShockSpeed_mem_Ioo⟩,
    fun u {y} hy ↦ isHoistGlobalMin_advect_iff u hy⟩

end Papers.arxiv_2304_11427
