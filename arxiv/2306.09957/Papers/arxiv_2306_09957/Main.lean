module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Blomquist, Scott R. West, Adam L.
   Binswanger, Maxime Theillard, "Stable nodal projection method on octree grids",
   arXiv:2306.09957 (v1), https://arxiv.org/abs/2306.09957v1, DOI:
   https://doi.org/10.1016/j.jcp.2023.112695. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2306_09957.AdaptiveStability
public import Papers.arxiv_2306_09957.ConcreteQuadtree
public import Papers.arxiv_2306_09957.NavierStokesFormulas
public import Papers.arxiv_2306_09957.NonUniformWitness
public import Papers.arxiv_2306_09957.TemporalDiscretization
public import Papers.arxiv_2306_09957.UniformPeriodic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# End-to-End Integration of Nodal Projection Theory on Uniform and Adaptive Grids

Integrates the abstract projection and stability theory (`ProjectionOperators`,
`GhostEdgeStability`, `AdaptiveStability`), the uniform periodic Cartesian grid construction
(`UniformPeriodic`), the non-graded 2D adaptive quadtree operator factorizations and concrete
instantiations (`AdaptiveQuadtree`, `ConcreteQuadtree`, `NonUniformWitness`), the temporal
discretization formulas (`TemporalDiscretization`), and the continuous differential operators
(`NavierStokesFormulas`) for Matthew Blomquist, Scott R. West, Adam L. Binswanger, and
Maxime Theillard, *Stable nodal projection method on octree grids* (`arXiv:2306.09957`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

* **Uniform periodic integration**:
  `uniformNodalProjection_eq_nodalProjection`, `uniformNodalProjection_eq_staggeredProjection`,
  `uniformNodalProjectionLimit_orthog`, `uniformStaggeredProjection`,
  `uniformStaggeredProjection_def`, `uniformStaggeredProjection_eq_nodalProjection`,
  `isSymm_uniformStaggeredProjection`, `uniformStaggeredProjection_mul_self`,
  `mul_uniformStaggeredProjection_eq_zero`, `mulVec_uniformStaggeredProjection_eq_zero`,
  `uniformStaggeredProjection_orthog`, `uniformStaggeredProjection_norm_sq_eq`,
  `uniformStaggeredProjection_norm_le`, `l2_opNorm_uniformStaggeredProjection_le_one`, and
  `uniformPeriodic_two_iterOp_counterexample`.
* **Concrete Min–Gibou quadtree intertwining and discrete-to-continuous consistency**:
  `concreteAdaptiveGrid_intertwining_collocatedProj`,
  `concreteAdaptiveGrid_hanging_laplacian_eq_laplacian2D`, and
  `concreteAdaptiveGrid_hanging_grad_eq_grad2D`.

## Source correspondence

In `main.tex` (`arXiv:2306.09957`):

* Section `\label{sec:generalstuff}` (`lines 253–273`) and Section 3.2.1 (`lines 368–435`):
  `uniformNodalProjection_eq_nodalProjection`, `uniformStaggeredProjection`, and its symmetry,
  idempotence, orthogonality, Pythagorean identity, and $L^2$-contraction theorems.
* Section `\label{sec:pres_and_gen_prop}` (`lines 329–357`):
  `uniformNodalProjectionLimit_orthog`.
* Section 3.3.4 (`lines 515–596`):
  `uniformPeriodic_two_iterOp_counterexample` and
  `concreteAdaptiveGrid_intertwining_collocatedProj`.
* Section 3.3.1 (`lines 468–480`) and Section `\label{sec:pressure_reconstruction}`:
  `concreteAdaptiveGrid_hanging_laplacian_eq_laplacian2D` and
  `concreteAdaptiveGrid_hanging_grad_eq_grad2D`.

## Formalization notes

* Statement discrepancy in Section 3.3.4 (`lines 574–578`): the
  text states that $\mathcal{M}^k$ converges as $k \to \infty$ if and only if
  $\rho(\epsilon \mathcal{Q}_{\tilde{E}}) < 1$. On the uniform periodic $2 \times 2$ grid with
  $h = 1$ (`uniformPeriodic_two_iterOp_counterexample`), the staggered projection $P_2$ is
  symmetric and idempotent and $M_2 = I$ converges trivially as $k \to \infty$, yet
  $\rho(\varepsilon_2 Q_2) = 1$. See `Papers/arxiv_2306_09957/README.md` for full details.
-/

public section

namespace Papers.arxiv_2306_09957

noncomputable section

open Filter
open scoped BigOperators Matrix NNReal ENNReal Topology

/-! ### 1. Uniform Periodic Grid Integration and $2 \times 2$ Sharpness Witness -/

section UniformPeriodicIntegration

/-- Identification of `uniformNodalProjection N h` with the abstract discrete projection operator
`nodalProjection (nodalGrad N h) (periodicLaplacianSolve N h) (nodalDiv N h)`. -/
theorem uniformNodalProjection_eq_nodalProjection (N : ℕ) [NeZero N] (h : ℝ) :
    uniformNodalProjection N h =
      nodalProjection (nodalGrad N h) (periodicLaplacianSolve N h) (nodalDiv N h) := by
  rw [uniformNodalProjection_def, nodalProjection_def]

/-- Factorization of `uniformNodalProjection N h` as a `staggeredProjection` with trivial
ghost-node extension `1` and uniform linear interpolations `interpEdgeToNode N`,
`interpNodeToEdge N`. -/
theorem uniformNodalProjection_eq_staggeredProjection (N : ℕ) [NeZero N] (h : ℝ) :
    uniformNodalProjection N h =
      staggeredProjection (interpEdgeToNode N) (staggeredGrad N h) 1
        (periodicLaplacianSolve N h) (staggeredDiv N h) (interpNodeToEdge N) := by
  rw [uniformNodalProjection_eq_interp, staggeredProjection_def, Matrix.mul_one]

/-- Orthogonality of the iterated uniform periodic nodal projection limit `P_∞`: for all discrete
velocity fields `u` and `v`, `P_∞ u` is orthogonal to `(1 - P_∞) v`. -/
theorem uniformNodalProjectionLimit_orthog (N : ℕ) [NeZero N] (h : ℝ)
    (u v : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    (uniformNodalProjectionLimit N h *ᵥ u) ⬝ᵥ
      ((1 - uniformNodalProjectionLimit N h) *ᵥ v) = 0 := by
  have hsymm := isSymm_uniformNodalProjection N h
  have hlim := tendsto_uniformNodalProjection_pow N h
  rw [uniformNodalProjection_eq_nodalProjection] at hsymm hlim
  exact nodalProjection_limit_orthog_of_isSymm hsymm hlim u v

/-- The staggered discrete projection operator
`1 - staggeredGrad N h * periodicLaplacianSolve N h * staggeredDiv N h` on the periodic torus
`ZMod N × ZMod N` with grid spacing `h : ℝ`. -/
def uniformStaggeredProjection (N : ℕ) [NeZero N] (h : ℝ) :
    Matrix (Fin 2 × (ZMod N × ZMod N)) (Fin 2 × (ZMod N × ZMod N)) ℝ :=
  nodalProjection (staggeredGrad N h) (periodicLaplacianSolve N h) (staggeredDiv N h)

/-- Definitional expansion of `uniformStaggeredProjection`. -/
theorem uniformStaggeredProjection_def (N : ℕ) [NeZero N] (h : ℝ) :
    uniformStaggeredProjection N h =
      1 - staggeredGrad N h * periodicLaplacianSolve N h * staggeredDiv N h := by
  rw [uniformStaggeredProjection, nodalProjection_def]

/-- Identification of `uniformStaggeredProjection N h` with `nodalProjection`. -/
theorem uniformStaggeredProjection_eq_nodalProjection (N : ℕ) [NeZero N] (h : ℝ) :
    uniformStaggeredProjection N h =
      nodalProjection (staggeredGrad N h) (periodicLaplacianSolve N h) (staggeredDiv N h) := by rfl

private lemma staggeredDiv_eq_neg_grad_transpose (N : ℕ) (h : ℝ) :
    staggeredDiv N h = -(staggeredGrad N h)ᵀ := by
  rw [staggeredGrad_transpose, neg_neg]

private lemma staggered_solver_cond (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0) :
    staggeredDiv N h * staggeredGrad N h * periodicLaplacianSolve N h * staggeredDiv N h =
      staggeredDiv N h := by
  rw [← staggeredLaplacian_def]
  exact staggeredLaplacian_mul_solve_mul_staggeredDiv N hh

/-- Symmetry of `uniformStaggeredProjection N h` on the uniform periodic grid. -/
theorem isSymm_uniformStaggeredProjection (N : ℕ) [NeZero N] (h : ℝ) :
    (uniformStaggeredProjection N h).IsSymm := by
  exact isSymm_nodalProjection (staggeredDiv_eq_neg_grad_transpose N h)
    (isSymm_periodicLaplacianSolve N h)

/-- Idempotence of `uniformStaggeredProjection N h` when `h ≠ 0`. -/
theorem uniformStaggeredProjection_mul_self (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0) :
    uniformStaggeredProjection N h * uniformStaggeredProjection N h =
      uniformStaggeredProjection N h := by
  exact nodalProjection_mul_self (staggered_solver_cond N hh)

/-- Exact matrix divergence-freeness of `uniformStaggeredProjection N h` when `h ≠ 0`. -/
theorem mul_uniformStaggeredProjection_eq_zero (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0) :
    staggeredDiv N h * uniformStaggeredProjection N h = 0 := by
  exact mul_nodalProjection_eq_zero (staggered_solver_cond N hh)

/-- Exact vector divergence-freeness of `uniformStaggeredProjection N h *ᵥ u` when `h ≠ 0`. -/
theorem mulVec_uniformStaggeredProjection_eq_zero (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (u : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    staggeredDiv N h *ᵥ (uniformStaggeredProjection N h *ᵥ u) = 0 := by
  exact mulVec_nodalProjection_eq_zero (staggered_solver_cond N hh) u

/-- Discrete Helmholtz–Hodge orthogonality of `uniformStaggeredProjection N h` when `h ≠ 0`:
the projected staggered velocity is orthogonal to the staggered gradient correction. -/
theorem uniformStaggeredProjection_orthog (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (u : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    (uniformStaggeredProjection N h *ᵥ u) ⬝ᵥ
      (staggeredGrad N h *ᵥ (periodicLaplacianSolve N h *ᵥ (staggeredDiv N h *ᵥ u))) = 0 := by
  exact nodalProjection_orthog (staggeredDiv_eq_neg_grad_transpose N h)
    (staggered_solver_cond N hh) u

/-- Discrete Pythagorean norm identity for `uniformStaggeredProjection N h` on
`EuclideanSpace ℝ (Fin 2 × (ZMod N × ZMod N))` when `h ≠ 0`. -/
theorem uniformStaggeredProjection_norm_sq_eq (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2 × (ZMod N × ZMod N))) :
    ‖(uniformStaggeredProjection N h).toEuclideanLin u‖ ^ 2 =
      ‖u‖ ^ 2 -
        ‖(staggeredGrad N h).toEuclideanLin
          ((periodicLaplacianSolve N h).toEuclideanLin
            ((staggeredDiv N h).toEuclideanLin u))‖ ^ 2 := by
  exact nodalProjection_norm_sq_eq (staggeredDiv_eq_neg_grad_transpose N h)
    (staggered_solver_cond N hh) u

/-- Discrete `L²` contraction of `uniformStaggeredProjection N h` on
`EuclideanSpace ℝ (Fin 2 × (ZMod N × ZMod N))` when `h ≠ 0`. -/
theorem uniformStaggeredProjection_norm_le (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2 × (ZMod N × ZMod N))) :
    ‖(uniformStaggeredProjection N h).toEuclideanLin u‖ ≤ ‖u‖ := by
  exact nodalProjection_norm_le (staggeredDiv_eq_neg_grad_transpose N h)
    (staggered_solver_cond N hh) u

open scoped Matrix.Norms.L2Operator in
/-- Euclidean `L2Operator` norm contraction bound `‖uniformStaggeredProjection N h‖ ≤ 1` when
`h ≠ 0`. -/
theorem l2_opNorm_uniformStaggeredProjection_le_one (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0) :
    ‖uniformStaggeredProjection N h‖ ≤ 1 := by
  exact l2_opNorm_nodalProjection_le_one (staggeredDiv_eq_neg_grad_transpose N h)
    (staggered_solver_cond N hh)

/-- Concrete periodic Cartesian grid counterexample (`N = 2`, `h = 1`) to the unconditional
converse of the spectral-radius convergence criterion: `P_2` is symmetric, idempotent, and
distinct from `1`; `M_2 = 1 - I_p2 * Q_2` equals `1` and its powers converge trivially to `1`;
yet `spectralRadius ℂ ((ε_2 * Q_2).map Complex.ofReal) = 1` (not strictly less than `1`). -/
theorem uniformPeriodic_two_iterOp_counterexample :
    let P_2 := nodalProjection (staggeredGrad 2 1) (periodicLaplacianSolve 2 1) (staggeredDiv 2 1)
    let Q_2 := 1 - P_2
    let I_p2 := interpNodeToEdge 2 * interpEdgeToNode 2
    let ε_2 := 1 - I_p2
    let M_2 := 1 - I_p2 * Q_2
    P_2 * P_2 = P_2 ∧
      P_2.IsSymm ∧
      P_2 ≠ 1 ∧
      M_2 = 1 ∧
      Tendsto (fun k : ℕ ↦ M_2 ^ k) atTop (nhds 1) ∧
      spectralRadius ℂ ((ε_2 * Q_2).map Complex.ofReal) = 1 ∧
      ¬ spectralRadius ℂ ((ε_2 * Q_2).map Complex.ofReal) < 1 := by
  dsimp only
  set P_2 := nodalProjection (staggeredGrad 2 1) (periodicLaplacianSolve 2 1) (staggeredDiv 2 1)
  set Q_2 := 1 - P_2
  set I_p2 := interpNodeToEdge 2 * interpEdgeToNode 2
  set ε_2 := 1 - I_p2
  set M_2 := 1 - I_p2 * Q_2
  have hQ2_eq : Q_2 = staggeredGrad 2 1 * periodicLaplacianSolve 2 1 * staggeredDiv 2 1 := by
    simp only [Q_2, P_2, nodalProjection_def, sub_sub_cancel]
  have hP2_idem : P_2 * P_2 = P_2 := uniformStaggeredProjection_mul_self 2 one_ne_zero
  have hP2_symm : P_2.IsSymm := isSymm_uniformStaggeredProjection 2 1
  obtain ⟨_, hQ_ne, hM_eq, hspec⟩ := staggeredProjResidual_two_spec
  have hP2_ne_one : P_2 ≠ 1 := fun h1 ↦ by
    have hQ0 : Q_2 = 0 := by simp [Q_2, h1]
    rw [hQ2_eq] at hQ0
    exact hQ_ne hQ0
  have hM2_eq : M_2 = 1 := by simpa only [M_2, I_p2, hQ2_eq] using hM_eq
  have hM2_lim : Tendsto (fun k : ℕ ↦ M_2 ^ k) atTop (nhds 1) := by
    simp_rw [hM2_eq, one_pow]
    exact tendsto_const_nhds
  have hspec2 : spectralRadius ℂ ((ε_2 * Q_2).map Complex.ofReal) = 1 := by
    simpa only [ε_2, I_p2, hQ2_eq] using hspec
  exact ⟨hP2_idem, hP2_symm, hP2_ne_one, hM2_eq, hM2_lim, hspec2,
    by rw [hspec2]; exact lt_irrefl 1⟩

end UniformPeriodicIntegration

/-! ### 2. Concrete Min–Gibou Quadtree Bridge to Continuous Differential Operators -/

section ConcreteQuadtreeBridge

/-- Exact intertwining between the collocated nodal projection and the ghosted-edge iteration
operator on `concreteAdaptiveGrid` for any Poisson solver `S`. -/
theorem concreteAdaptiveGrid_intertwining_collocatedProj (S : Matrix (Fin 11) (Fin 11) ℝ) :
    (concreteAdaptiveGrid.interpGhostedNodeToEdge * concreteAdaptiveGrid.ghostNodeVecOp) *
        concreteAdaptiveGrid.collocatedProj S =
      concreteAdaptiveGrid.adaptiveIterOp S *
        (concreteAdaptiveGrid.interpGhostedNodeToEdge * concreteAdaptiveGrid.ghostNodeVecOp) := by
  exact concreteAdaptiveGrid.intertwining_collocatedProj S

private lemma hasDerivAt_poly2 (c₀ c₁ c₂ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) (c₁ + 2 * c₂ * x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t) (0 + c₁ * 1) x :=
    (hasDerivAt_const x c₀).fun_add ((hasDerivAt_id x).const_mul c₁)
  have h2 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2)
      (0 + c₁ * 1 + c₂ * (2 * x ^ (2 - 1))) x :=
    h1.fun_add ((hasDerivAt_pow 2 x).const_mul c₂)
  convert h2 using 1; ring

private lemma partialX_quad (a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ : ℝ) (z : ℝ × ℝ) :
    partialX (fun w : ℝ × ℝ ↦
        a₀ + a₁ * w.1 + a₂ * w.2 + a₁₁ * w.1 ^ 2 + a₁₂ * w.1 * w.2 + a₂₂ * w.2 ^ 2) z =
      a₁ + 2 * a₁₁ * z.1 + a₁₂ * z.2 := by
  rw [partialX_apply]
  have hfun : (fun x : ℝ ↦ a₀ + a₁ * x + a₂ * z.2 + a₁₁ * x ^ 2 + a₁₂ * x * z.2 + a₂₂ * z.2 ^ 2) =
      fun x : ℝ ↦ (a₀ + a₂ * z.2 + a₂₂ * z.2 ^ 2) + (a₁ + a₁₂ * z.2) * x + a₁₁ * x ^ 2 := by
    funext x; ring
  have hd := hasDerivAt_poly2 (a₀ + a₂ * z.2 + a₂₂ * z.2 ^ 2) (a₁ + a₁₂ * z.2) a₁₁ z.1
  change deriv (fun x : ℝ ↦
    a₀ + a₁ * x + a₂ * z.2 + a₁₁ * x ^ 2 + a₁₂ * x * z.2 + a₂₂ * z.2 ^ 2) z.1 = _
  rw [hfun, hd.deriv]; ring

private lemma partialY_quad (a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ : ℝ) (z : ℝ × ℝ) :
    partialY (fun w : ℝ × ℝ ↦
        a₀ + a₁ * w.1 + a₂ * w.2 + a₁₁ * w.1 ^ 2 + a₁₂ * w.1 * w.2 + a₂₂ * w.2 ^ 2) z =
      a₂ + a₁₂ * z.1 + 2 * a₂₂ * z.2 := by
  rw [partialY_apply]
  have hfun : (fun y : ℝ ↦ a₀ + a₁ * z.1 + a₂ * y + a₁₁ * z.1 ^ 2 + a₁₂ * z.1 * y + a₂₂ * y ^ 2) =
      fun y : ℝ ↦ (a₀ + a₁ * z.1 + a₁₁ * z.1 ^ 2) + (a₂ + a₁₂ * z.1) * y + a₂₂ * y ^ 2 := by
    funext y; ring
  have hd := hasDerivAt_poly2 (a₀ + a₁ * z.1 + a₁₁ * z.1 ^ 2) (a₂ + a₁₂ * z.1) a₂₂ z.2
  change deriv (fun y : ℝ ↦
    a₀ + a₁ * z.1 + a₂ * y + a₁₁ * z.1 ^ 2 + a₁₂ * z.1 * y + a₂₂ * y ^ 2) z.2 = _
  rw [hfun, hd.deriv]

/-- Exact discrete-to-continuous Laplacian consistency at the hanging node `9 = (1, 1/2)` of
`concreteAdaptiveGrid`: applying `nodalLaplacianMat` to any bivariate quadratic potential sampled
at the `11` real nodes reproduces the continuous `laplacian2D` value exactly. -/
theorem concreteAdaptiveGrid_hanging_laplacian_eq_laplacian2D (a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ : ℝ) :
    let p : ℝ × ℝ → ℝ :=
      fun z ↦ a₀ + a₁ * z.1 + a₂ * z.2 + a₁₁ * z.1 ^ 2 + a₁₂ * z.1 * z.2 + a₂₂ * z.2 ^ 2
    let φ : Fin 11 → ℝ := fun i ↦ p (concreteNodeX i, concreteNodeY i)
    (concreteAdaptiveGrid.nodalLaplacianMat *ᵥ φ) 9 =
      laplacian2D p (concreteNodeX 9, concreteNodeY 9) := by
  intro p φ
  have hpx : partialX p = fun w : ℝ × ℝ ↦
      a₁ + (2 * a₁₁) * w.1 + a₁₂ * w.2 + 0 * w.1 ^ 2 + 0 * w.1 * w.2 + 0 * w.2 ^ 2 :=
    funext fun w ↦ by rw [partialX_quad]; ring
  have hpy : partialY p = fun w : ℝ × ℝ ↦
      a₂ + a₁₂ * w.1 + (2 * a₂₂) * w.2 + 0 * w.1 ^ 2 + 0 * w.1 * w.2 + 0 * w.2 ^ 2 :=
    funext fun w ↦ by rw [partialY_quad]; ring
  rw [laplacian2D_apply, hpx, hpy, partialX_quad, partialY_quad]
  have hsum : 2 * a₁₁ + 2 * 0 * concreteNodeX 9 + 0 * concreteNodeY 9 +
      (2 * a₂₂ + 0 * concreteNodeX 9 + 2 * 0 * concreteNodeY 9) = 2 * a₁₁ + 2 * a₂₂ := by ring
  rw [hsum]
  exact concreteAdaptiveGrid_hanging_laplacian_quadratic a₀ a₁ a₂ a₁₁ a₁₂ a₂₂

/-- Exact discrete-to-continuous gradient consistency at the hanging node `9 = (1, 1/2)` of
`concreteAdaptiveGrid`: applying `nodalGradMat` to any bivariate quadratic potential sampled at the
`11` real nodes reproduces the continuous `grad2D` vector exactly. -/
theorem concreteAdaptiveGrid_hanging_grad_eq_grad2D (a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ : ℝ) :
    let p : ℝ × ℝ → ℝ :=
      fun z ↦ a₀ + a₁ * z.1 + a₂ * z.2 + a₁₁ * z.1 ^ 2 + a₁₂ * z.1 * z.2 + a₂₂ * z.2 ^ 2
    let φ : Fin 11 → ℝ := fun i ↦ p (concreteNodeX i, concreteNodeY i)
    ((concreteAdaptiveGrid.nodalGradMat *ᵥ φ) (0, 9),
      (concreteAdaptiveGrid.nodalGradMat *ᵥ φ) (1, 9)) =
      grad2D p (concreteNodeX 9, concreteNodeY 9) := by
  intro p φ
  have hx9 : concreteNodeX 9 = 1 := rfl
  have hy9 : concreteNodeY 9 = 1 / 2 := rfl
  rw [grad2D_apply, partialX_quad, partialY_quad, hx9, hy9]
  exact Prod.ext (concreteAdaptiveGrid_hanging_gradX_quadratic a₀ a₁ a₂ a₁₁ a₁₂ a₂₂)
    (concreteAdaptiveGrid_hanging_gradY_quadratic a₀ a₁ a₂ a₁₁ a₁₂ a₂₂)

end ConcreteQuadtreeBridge

end

end Papers.arxiv_2306_09957
