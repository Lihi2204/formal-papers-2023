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
public import Papers.arxiv_2306_09957.AdaptiveQuadtree
public import Papers.arxiv_2306_09957.GhostEdgeStability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive Quadtree Projection Stability and Stochastic Round-Trip Bounds

Formalization of the adaptive quadtree projection operator identities, spectral-radius and
$L^2$-norm stability criteria, compressible eigenvalue bounds, and stochastic round-trip
interpolation spectral bounds from Section 3.3.3–3.3.4 (`main.tex`,
`lines 496–596`) of Matthew Blomquist, Scott R. West, Adam L. Binswanger, and
Maxime Theillard, *Stable nodal projection method on octree grids* (`arXiv:2306.09957`), under
standard Lean axioms:

1. **Adaptive quadtree projection and iteration operators (`AdaptiveOperatorDefs`)**:
   `AdaptiveGrid2D.ghostEdgeProj` ($P_{\tilde{E}}$), `AdaptiveGrid2D.ghostEdgeComp`
   ($Q_{\tilde{E}}$), `AdaptiveGrid2D.collocatedProj` ($P_N$), `AdaptiveGrid2D.interpRoundTrip`
   ($I_p$), `AdaptiveGrid2D.interpErr` ($\varepsilon = I - I_p$), and
   `AdaptiveGrid2D.adaptiveIterOp` ($M = I - I_p Q_{\tilde{E}}$), together with `_def` lemmas,
   complement-sum identities, real-edge staggered projection factorization
   (`AdaptiveGrid2D.staggeredProj_eq`), and additive splitting
   (`AdaptiveGrid2D.adaptiveIterOp_eq_add`).
2. **Idempotence, intertwining, and spectral-radius stability (`AdaptiveStability`)**:
   idempotence and mutual orthogonality of $P_{\tilde{E}}$ and $Q_{\tilde{E}}$, factored form and
   intertwining identity `(I_{\tilde{N}}^{\tilde{E}} I_{N,\mathrm{vec}}^{\tilde{N}}) P_N = M
   (I_{\tilde{N}}^{\tilde{E}} I_{N,\mathrm{vec}}^{\tilde{N}})`, Neumann power expansion of
   $M^{k+1}$, convergence and compressible eigenvalue bounds under
   $\rho(\varepsilon Q_{\tilde{E}}) < 1$ (`AdaptiveGrid2D.stability_of_spectralRadius_lt_one`,
   `AdaptiveGrid2D.stability_inv_of_spectralRadius_lt_one`), and automatic exclusion of $\mu = 1$
   when $\ker G_N = \{0\}$ (`AdaptiveGrid2D.compressible_eigenvalue_norm_lt_one_of_ker_grad`).
3. **Euclidean $L^2$-operator norm sufficient conditions (`L2NormConditions`)**:
   `AdaptiveGrid2D.stability_of_l2_opNorm_lt_one`,
   `AdaptiveGrid2D.stability_of_l2_opNorm_mul_lt_one`, and
   `AdaptiveGrid2D.stability_of_l2_opNorm_lt_inv`.
4. **Averaging/stochastic ghost-node interpolation (`StochasticRoundTrip`)**:
   entrywise nonnegativity (`AdaptiveGrid2D.interpRoundTrip_nonneg`), row-stochasticity
   (`AdaptiveGrid2D.interpRoundTrip_row_sum`), and closed unit-disk eigenvalue localization
   `‖μ‖ ≤ 1` (`AdaptiveGrid2D.interpRoundTrip_eigenvalue_norm_le_one`) when `ghostNodeWeight`
   consists of nonnegative convex combination weights (`main.tex`, line 592).
-/

public section

namespace Papers.arxiv_2306_09957

noncomputable section

open Filter
open scoped BigOperators Matrix NNReal ENNReal Topology

namespace AdaptiveGrid2D

section AdaptiveOperatorDefs

variable {Node GhostedNode Edge GhostedEdge : Type*}
  (G : AdaptiveGrid2D Node GhostedNode Edge GhostedEdge)

/-- Ghosted-edge staggered projection operator `P_{\tilde{E}} = 1 - G * I_N^{\tilde{N}} * S * D`
associated to an adaptive 2D grid `G` and Poisson solver `S`. -/
def ghostEdgeProj [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] (S : Matrix Node Node ℝ) : Matrix GhostedEdge GhostedEdge ℝ :=
  ghostEdgeProjection G.staggeredGradMat G.ghostNodeOp S G.staggeredDivMat

/-- Definitional expansion of `AdaptiveGrid2D.ghostEdgeProj`. -/
theorem ghostEdgeProj_def [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] (S : Matrix Node Node ℝ) :
    G.ghostEdgeProj S =
      ghostEdgeProjection G.staggeredGradMat G.ghostNodeOp S G.staggeredDivMat := by rfl

/-- Ghosted-edge complement operator `Q_{\tilde{E}} = G * I_N^{\tilde{N}} * S * D` associated to
an adaptive 2D grid `G` and Poisson solver `S`. -/
def ghostEdgeComp [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] (S : Matrix Node Node ℝ) : Matrix GhostedEdge GhostedEdge ℝ :=
  ghostEdgeComplement G.staggeredGradMat G.ghostNodeOp S G.staggeredDivMat

/-- Definitional expansion of `AdaptiveGrid2D.ghostEdgeComp`. -/
theorem ghostEdgeComp_def [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] (S : Matrix Node Node ℝ) :
    G.ghostEdgeComp S =
      ghostEdgeComplement G.staggeredGradMat G.ghostNodeOp S G.staggeredDivMat := by rfl

/-- Identification `G.ghostEdgeProj S = 1 - G.ghostEdgeComp S`. -/
theorem ghostEdgeProj_eq_one_sub [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] (S : Matrix Node Node ℝ) :
    G.ghostEdgeProj S = 1 - G.ghostEdgeComp S :=
  ghostEdgeProjection_eq_one_sub G.staggeredGradMat G.ghostNodeOp S G.staggeredDivMat

/-- Identification `G.ghostEdgeComp S = 1 - G.ghostEdgeProj S`. -/
theorem ghostEdgeComp_eq_one_sub [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] (S : Matrix Node Node ℝ) :
    G.ghostEdgeComp S = 1 - G.ghostEdgeProj S :=
  ghostEdgeComplement_eq_one_sub G.staggeredGradMat G.ghostNodeOp S G.staggeredDivMat

/-- Sum identity `G.ghostEdgeProj S + G.ghostEdgeComp S = 1`. -/
@[simp]
theorem ghostEdgeProj_add_ghostEdgeComp [Fintype Node] [Fintype GhostedNode]
    [DecidableEq GhostedNode] [DecidableEq GhostedEdge] (S : Matrix Node Node ℝ) :
    G.ghostEdgeProj S + G.ghostEdgeComp S = 1 :=
  ghostEdgeProjection_add_ghostEdgeComplement G.staggeredGradMat G.ghostNodeOp S G.staggeredDivMat

/-- Collocated nodal projection operator `P_N = 1 - G_N * S * D_N` on `Fin 2 × Node` associated
to an adaptive 2D grid `G` and Poisson solver `S`. -/
def collocatedProj [Fintype Node] [DecidableEq Node] (S : Matrix Node Node ℝ) :
    Matrix (Fin 2 × Node) (Fin 2 × Node) ℝ :=
  nodalProjection G.nodalGradMat S G.nodalDivMat

/-- Definitional expansion of `AdaptiveGrid2D.collocatedProj`. -/
theorem collocatedProj_def [Fintype Node] [DecidableEq Node] (S : Matrix Node Node ℝ) :
    G.collocatedProj S = nodalProjection G.nodalGradMat S G.nodalDivMat := by rfl

/-- Round-trip edge interpolation operator
`I_p = (I_{\tilde{N}}^{\tilde{E}} * I_{N,\mathrm{vec}}^{\tilde{N}}) * I_{\tilde{E}}^N` on
ghosted edges. -/
def interpRoundTrip [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] : Matrix GhostedEdge GhostedEdge ℝ :=
  (G.interpGhostedNodeToEdge * G.ghostNodeVecOp) * G.interpGhostedEdgeToNode

/-- Definitional expansion of `AdaptiveGrid2D.interpRoundTrip`. -/
theorem interpRoundTrip_def [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] :
    G.interpRoundTrip =
      (G.interpGhostedNodeToEdge * G.ghostNodeVecOp) * G.interpGhostedEdgeToNode := by rfl

/-- Round-trip edge interpolation error operator `ε = 1 - I_p` on ghosted edges. -/
def interpErr [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] : Matrix GhostedEdge GhostedEdge ℝ :=
  1 - G.interpRoundTrip

/-- Definitional expansion of `AdaptiveGrid2D.interpErr`. -/
theorem interpErr_def [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] :
    G.interpErr = 1 - G.interpRoundTrip := by rfl

/-- Error-propagation iteration operator `M = 1 - I_p * Q_{\tilde{E}}` on ghosted edges associated
to an adaptive 2D grid `G` and Poisson solver `S`. -/
def adaptiveIterOp [Fintype Node] [Fintype GhostedNode] [Fintype GhostedEdge]
    [DecidableEq GhostedNode] [DecidableEq GhostedEdge] (S : Matrix Node Node ℝ) :
    Matrix GhostedEdge GhostedEdge ℝ :=
  1 - G.interpRoundTrip * G.ghostEdgeComp S

/-- Definitional expansion of `AdaptiveGrid2D.adaptiveIterOp`. -/
theorem adaptiveIterOp_def [Fintype Node] [Fintype GhostedNode] [Fintype GhostedEdge]
    [DecidableEq GhostedNode] [DecidableEq GhostedEdge] (S : Matrix Node Node ℝ) :
    G.adaptiveIterOp S = 1 - G.interpRoundTrip * G.ghostEdgeComp S := by rfl

/-- Factorization of the real-edge staggered projection through `G.ghostEdgeProj S` whenever the
edge-extension matrix `ghostEdgeOp` preserves real edges. -/
theorem staggeredProj_eq [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [Fintype GhostedEdge] [DecidableEq GhostedEdge] [DecidableEq Edge] (S : Matrix Node Node ℝ)
    (ghostEdgeOp : Matrix GhostedEdge Edge ℝ)
    (hpres : ∀ e₁ e₂ : Edge, ghostEdgeOp (G.embedEdge e₁) e₂ = if e₁ = e₂ then 1 else 0) :
    staggeredProjection G.restrictEdgeOp G.staggeredGradMat G.ghostNodeOp S G.staggeredDivMat
        ghostEdgeOp =
      G.restrictEdgeOp * G.ghostEdgeProj S * ghostEdgeOp :=
  staggeredProjection_eq (G.restrictEdgeOp_mul_ghostEdge ghostEdgeOp hpres)

/-- Additive splitting `M = P_{\tilde{E}} + ε * Q_{\tilde{E}}` on any `AdaptiveGrid2D`. -/
theorem adaptiveIterOp_eq_add [Fintype Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [Fintype GhostedEdge] [DecidableEq GhostedEdge] (S : Matrix Node Node ℝ) :
    G.adaptiveIterOp S = G.ghostEdgeProj S + G.interpErr * G.ghostEdgeComp S := by
  rw [adaptiveIterOp_def, interpErr_def, ghostEdgeComp_eq_one_sub]
  exact iterOp_eq_proj_add_err (G.ghostEdgeProj S) G.interpRoundTrip

end AdaptiveOperatorDefs

section AdaptiveStability

variable {Node GhostedNode Edge GhostedEdge : Type*}
  [Fintype Node] [DecidableEq Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
  [Fintype GhostedEdge] [DecidableEq GhostedEdge]
  (G : AdaptiveGrid2D Node GhostedNode Edge GhostedEdge)

private lemma ghost_solver_cond {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat) :
    G.staggeredDivMat * (G.staggeredGradMat * G.ghostNodeOp) * S * G.staggeredDivMat =
      G.staggeredDivMat := by
  rw [← Matrix.mul_assoc, ← G.nodalLaplacianMat_eq]
  exact hS

omit [Fintype GhostedNode] [DecidableEq GhostedNode] [Fintype GhostedEdge] in
private lemma inv_solver_cond (hL : IsUnit G.nodalLaplacianMat) :
    G.nodalLaplacianMat * G.nodalLaplacianMat⁻¹ * G.staggeredDivMat = G.staggeredDivMat := by
  rw [Matrix.mul_nonsing_inv G.nodalLaplacianMat
    (G.nodalLaplacianMat.isUnit_iff_isUnit_det.mp hL), Matrix.one_mul]

/-- Idempotence of the ghosted-edge projection `P_{\tilde{E}}` on any `AdaptiveGrid2D` with a
Poisson solver `S` satisfying `G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat`. -/
theorem ghostEdgeProj_mul_self {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat) :
    G.ghostEdgeProj S * G.ghostEdgeProj S = G.ghostEdgeProj S :=
  ghostEdgeProjection_mul_self (G.ghost_solver_cond hS)

/-- Idempotence of `G.ghostEdgeProj G.nodalLaplacianMat⁻¹` when `G.nodalLaplacianMat` is
invertible. -/
theorem ghostEdgeProj_inv_mul_self (hL : IsUnit G.nodalLaplacianMat) :
    G.ghostEdgeProj G.nodalLaplacianMat⁻¹ * G.ghostEdgeProj G.nodalLaplacianMat⁻¹ =
      G.ghostEdgeProj G.nodalLaplacianMat⁻¹ :=
  G.ghostEdgeProj_mul_self (G.inv_solver_cond hL)

/-- Idempotence of the ghosted-edge complement `Q_{\tilde{E}}` on any `AdaptiveGrid2D`. -/
theorem ghostEdgeComp_mul_self {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat) :
    G.ghostEdgeComp S * G.ghostEdgeComp S = G.ghostEdgeComp S :=
  ghostEdgeComplement_mul_self (G.ghost_solver_cond hS)

/-- Complement-projection orthogonality `Q_{\tilde{E}} * P_{\tilde{E}} = 0` on any
`AdaptiveGrid2D`. -/
theorem ghostEdgeComp_mul_ghostEdgeProj {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat) :
    G.ghostEdgeComp S * G.ghostEdgeProj S = 0 :=
  ghostEdgeComplement_mul_ghostEdgeProjection (G.ghost_solver_cond hS)

/-- Projection-complement orthogonality `P_{\tilde{E}} * Q_{\tilde{E}} = 0` on any
`AdaptiveGrid2D`. -/
theorem ghostEdgeProj_mul_ghostEdgeComp {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat) :
    G.ghostEdgeProj S * G.ghostEdgeComp S = 0 :=
  ghostEdgeProjection_mul_ghostEdgeComplement (G.ghost_solver_cond hS)

/-- Factored form of `G.collocatedProj S` through the staggered gradient, ghost extension,
Poisson solver, staggered divergence, and linear interpolations. -/
theorem collocatedProj_eq_factored (S : Matrix Node Node ℝ) :
    G.collocatedProj S =
      nodalProjection (G.interpGhostedEdgeToNode * G.staggeredGradMat * G.ghostNodeOp) S
        (G.staggeredDivMat * (G.interpGhostedNodeToEdge * G.ghostNodeVecOp)) := by
  rw [collocatedProj_def, G.nodalGradMat_eq, G.nodalDivMat_eq,
    Matrix.mul_assoc G.staggeredDivMat]

/-- Exact intertwining identity between the collocated nodal projection `G.collocatedProj S` and
the ghosted-edge iteration operator `G.adaptiveIterOp S` on any `AdaptiveGrid2D`. -/
theorem intertwining_collocatedProj (S : Matrix Node Node ℝ) :
    (G.interpGhostedNodeToEdge * G.ghostNodeVecOp) * G.collocatedProj S =
      G.adaptiveIterOp S * (G.interpGhostedNodeToEdge * G.ghostNodeVecOp) := by
  rw [G.collocatedProj_eq_factored S, adaptiveIterOp_def, interpRoundTrip_def, ghostEdgeComp_def]
  exact intertwining_nodalProjection (G.interpGhostedNodeToEdge * G.ghostNodeVecOp)
    G.interpGhostedEdgeToNode G.staggeredGradMat G.ghostNodeOp S G.staggeredDivMat

/-- Neumann-series power expansion of `(G.adaptiveIterOp S) ^ (k + 1)` on any `AdaptiveGrid2D`. -/
theorem adaptiveIterOp_pow_succ_eq_sum {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat) (k : ℕ) :
    (G.adaptiveIterOp S) ^ (k + 1) =
      G.ghostEdgeProj S * (∑ i ∈ Finset.range (k + 1), (G.interpErr * G.ghostEdgeComp S) ^ i) +
        (G.interpErr * G.ghostEdgeComp S) ^ (k + 1) := by
  rw [adaptiveIterOp_def, interpErr_def, ghostEdgeComp_eq_one_sub]
  exact iterOp_pow_succ_eq_sum (G.ghostEdgeProj_mul_self hS) G.interpRoundTrip k

/-- Adaptive quadtree spectral-radius stability theorem: for any `AdaptiveGrid2D` and Poisson
solver `S` with `G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat`, if
`spectralRadius ℂ ((G.interpErr * G.ghostEdgeComp S).map Complex.ofReal) < 1`, then:
1. `(G.adaptiveIterOp S) ^ k` converges to
   `G.ghostEdgeProj S * (1 - G.interpErr * G.ghostEdgeComp S)⁻¹` as `k → ∞`, and
2. every complex compressible eigenpair `(μ, X)` of `(G.collocatedProj S).map Complex.ofReal`
   with `(G.nodalDivMat.map Complex.ofReal) *ᵥ X ≠ 0` and `μ ≠ 1` satisfies `‖μ‖ < 1`. -/
theorem stability_of_spectralRadius_lt_one {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat)
    (hrho : spectralRadius ℂ ((G.interpErr * G.ghostEdgeComp S).map Complex.ofReal) < 1) :
    Tendsto (fun k : ℕ ↦ (G.adaptiveIterOp S) ^ k) atTop
        (nhds (G.ghostEdgeProj S * (1 - G.interpErr * G.ghostEdgeComp S)⁻¹)) ∧
      ∀ (X : Fin 2 × Node → ℂ) (μ : ℂ),
        (G.collocatedProj S).map Complex.ofReal *ᵥ X = μ • X →
        G.nodalDivMat.map Complex.ofReal *ᵥ X ≠ 0 →
        μ ≠ 1 → ‖μ‖ < 1 := by
  have hmain := ghostEdge_convergence_and_compressible_eigenvalues
    (A := G.interpGhostedNodeToEdge * G.ghostNodeVecOp)
    (B := G.interpGhostedEdgeToNode)
    (G := G.staggeredGradMat) (I_NNt := G.ghostNodeOp) (S := S) (D := G.staggeredDivMat)
    (G.ghost_solver_cond hS) (by simpa only [interpErr_def, interpRoundTrip_def, ghostEdgeComp_def]
      using hrho)
  dsimp only at hmain
  rw [← G.ghostEdgeProj_def S, ← G.ghostEdgeComp_def S, ← G.interpRoundTrip_def,
    ← G.interpErr_def, ← G.adaptiveIterOp_def S, ← G.collocatedProj_eq_factored S,
    ← Matrix.mul_assoc, ← G.nodalDivMat_eq] at hmain
  exact hmain

/-- Unit-Laplacian specialization of `AdaptiveGrid2D.stability_of_spectralRadius_lt_one` when
`G.nodalLaplacianMat` is invertible. -/
theorem stability_inv_of_spectralRadius_lt_one (hL : IsUnit G.nodalLaplacianMat)
    (hrho : spectralRadius ℂ
      ((G.interpErr * G.ghostEdgeComp G.nodalLaplacianMat⁻¹).map Complex.ofReal) < 1) :
    Tendsto (fun k : ℕ ↦ (G.adaptiveIterOp G.nodalLaplacianMat⁻¹) ^ k) atTop
        (nhds (G.ghostEdgeProj G.nodalLaplacianMat⁻¹ *
          (1 - G.interpErr * G.ghostEdgeComp G.nodalLaplacianMat⁻¹)⁻¹)) ∧
      ∀ (X : Fin 2 × Node → ℂ) (μ : ℂ),
        (G.collocatedProj G.nodalLaplacianMat⁻¹).map Complex.ofReal *ᵥ X = μ • X →
        G.nodalDivMat.map Complex.ofReal *ᵥ X ≠ 0 →
        μ ≠ 1 → ‖μ‖ < 1 :=
  G.stability_of_spectralRadius_lt_one (G.inv_solver_cond hL) hrho

private lemma map_ofReal_mulVec_eq_zero_of_ker {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (hker : ∀ φ : n → ℝ, A *ᵥ φ = 0 → φ = 0) {ψ : n → ℂ}
    (hψ : A.map Complex.ofReal *ᵥ ψ = 0) : ψ = 0 := by
  have hre : A *ᵥ (fun j ↦ (ψ j).re) = 0 := by
    ext i
    have hi := congrArg Complex.re (congrFun hψ i)
    simpa [Matrix.mulVec, dotProduct] using hi
  have him : A *ᵥ (fun j ↦ (ψ j).im) = 0 := by
    ext i
    have hi := congrArg Complex.im (congrFun hψ i)
    simpa [Matrix.mulVec, dotProduct] using hi
  have hre0 := hker _ hre
  have him0 := hker _ him
  ext j
  apply Complex.ext
  · exact congrFun hre0 j
  · exact congrFun him0 j

private lemma map_ofReal_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

/-- Under an injective discrete gradient `ker G.nodalGradMat = {0}`, any complex eigenvector `X`
of `(G.collocatedProj S).map Complex.ofReal` with nonzero discrete divergence automatically has
eigenvalue `μ ≠ 1` and, under the spectral-radius stability condition, satisfies `‖μ‖ < 1`. -/
theorem compressible_eigenvalue_norm_lt_one_of_ker_grad {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat)
    (hker : ∀ φ : Node → ℝ, G.nodalGradMat *ᵥ φ = 0 → φ = 0)
    (hrho : spectralRadius ℂ ((G.interpErr * G.ghostEdgeComp S).map Complex.ofReal) < 1)
    {X : Fin 2 × Node → ℂ} {μ : ℂ}
    (hPX : (G.collocatedProj S).map Complex.ofReal *ᵥ X = μ • X)
    (hcomp : G.nodalDivMat.map Complex.ofReal *ᵥ X ≠ 0) :
    μ ≠ 1 ∧ ‖μ‖ < 1 := by
  have hLSD_nodal : G.nodalLaplacianMat * S * G.nodalDivMat = G.nodalDivMat := by
    rw [G.nodalDivMat_eq, ← Matrix.mul_assoc (G.nodalLaplacianMat * S),
      ← Matrix.mul_assoc (G.nodalLaplacianMat * S), hS]
  have hLSD_C :
      G.nodalLaplacianMat.map Complex.ofReal * S.map Complex.ofReal *
          G.nodalDivMat.map Complex.ofReal =
        G.nodalDivMat.map Complex.ofReal := by
    rw [← map_ofReal_mul, ← map_ofReal_mul, hLSD_nodal]
  have hμ_ne : μ ≠ 1 := fun h1 ↦ by
    rw [h1, one_smul, collocatedProj_def, nodalProjection_map_ofReal] at hPX
    have hD0 := mulVec_eq_zero_of_nodalProjection_mulVec_eq_self_of_ker
      (fun ψ hψ ↦ map_ofReal_mulVec_eq_zero_of_ker hker hψ) hLSD_C hPX
    exact hcomp hD0
  exact ⟨hμ_ne, (G.stability_of_spectralRadius_lt_one hS hrho).2 X μ hPX hcomp hμ_ne⟩

section L2NormConditions

open scoped Matrix.Norms.L2Operator

/-- Operator-norm sufficient condition (`‖ε * Q_{\tilde{E}}‖ < 1`) for stability on any
`AdaptiveGrid2D`. -/
theorem stability_of_l2_opNorm_lt_one {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat)
    (hnorm : ‖G.interpErr * G.ghostEdgeComp S‖ < 1) :
    spectralRadius ℂ ((G.interpErr * G.ghostEdgeComp S).map Complex.ofReal) < 1 ∧
      Tendsto (fun k : ℕ ↦ (G.adaptiveIterOp S) ^ k) atTop
        (nhds (G.ghostEdgeProj S * (1 - G.interpErr * G.ghostEdgeComp S)⁻¹)) ∧
      ∀ (X : Fin 2 × Node → ℂ) (μ : ℂ),
        (G.collocatedProj S).map Complex.ofReal *ᵥ X = μ • X →
        G.nodalDivMat.map Complex.ofReal *ᵥ X ≠ 0 →
        μ ≠ 1 → ‖μ‖ < 1 := by
  have hrho : spectralRadius ℂ ((G.interpErr * G.ghostEdgeComp S).map Complex.ofReal) < 1 :=
    spectralRadius_map_ofReal_lt_one_of_l2_opNorm_lt_one hnorm
  exact ⟨hrho, G.stability_of_spectralRadius_lt_one hS hrho⟩

/-- Product-norm sufficient condition (`‖ε‖ * ‖Q_{\tilde{E}}‖ < 1`) for stability on any
`AdaptiveGrid2D`. -/
theorem stability_of_l2_opNorm_mul_lt_one {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat)
    (hnorm : ‖G.interpErr‖ * ‖G.ghostEdgeComp S‖ < 1) :
    spectralRadius ℂ ((G.interpErr * G.ghostEdgeComp S).map Complex.ofReal) < 1 ∧
      Tendsto (fun k : ℕ ↦ (G.adaptiveIterOp S) ^ k) atTop
        (nhds (G.ghostEdgeProj S * (1 - G.interpErr * G.ghostEdgeComp S)⁻¹)) ∧
      ∀ (X : Fin 2 × Node → ℂ) (μ : ℂ),
        (G.collocatedProj S).map Complex.ofReal *ᵥ X = μ • X →
        G.nodalDivMat.map Complex.ofReal *ᵥ X ≠ 0 →
        μ ≠ 1 → ‖μ‖ < 1 :=
  G.stability_of_l2_opNorm_lt_one hS ((norm_mul_le _ _).trans_lt hnorm)

/-- Reciprocal-norm sufficient condition (`‖ε‖ < 1 / ‖Q_{\tilde{E}}‖`) for stability on any
`AdaptiveGrid2D`. -/
theorem stability_of_l2_opNorm_lt_inv {S : Matrix Node Node ℝ}
    (hS : G.nodalLaplacianMat * S * G.staggeredDivMat = G.staggeredDivMat)
    (hQ : 0 < ‖G.ghostEdgeComp S‖) (hnorm : ‖G.interpErr‖ < 1 / ‖G.ghostEdgeComp S‖) :
    spectralRadius ℂ ((G.interpErr * G.ghostEdgeComp S).map Complex.ofReal) < 1 ∧
      Tendsto (fun k : ℕ ↦ (G.adaptiveIterOp S) ^ k) atTop
        (nhds (G.ghostEdgeProj S * (1 - G.interpErr * G.ghostEdgeComp S)⁻¹)) ∧
      ∀ (X : Fin 2 × Node → ℂ) (μ : ℂ),
        (G.collocatedProj S).map Complex.ofReal *ᵥ X = μ • X →
        G.nodalDivMat.map Complex.ofReal *ᵥ X ≠ 0 →
        μ ≠ 1 → ‖μ‖ < 1 :=
  G.stability_of_l2_opNorm_mul_lt_one hS ((lt_div_iff₀ hQ).mp hnorm)

end L2NormConditions

end AdaptiveStability

section StochasticRoundTrip

variable {Node GhostedNode Edge GhostedEdge : Type*}
  (G : AdaptiveGrid2D Node GhostedNode Edge GhostedEdge)

private lemma matrix_mul_nonneg {α β γ : Type*} [Fintype β]
    {A : Matrix α β ℝ} {B : Matrix β γ ℝ}
    (hA : ∀ i k, 0 ≤ A i k) (hB : ∀ k j, 0 ≤ B k j) (i : α) (j : γ) :
    0 ≤ (A * B) i j :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

private lemma matrix_mul_row_sum {α β γ : Type*} [Fintype β] [Fintype γ]
    {A : Matrix α β ℝ} {B : Matrix β γ ℝ}
    (hA : ∀ i, (∑ k : β, A i k) = 1) (hB : ∀ k, (∑ j : γ, B k j) = 1) (i : α) :
    (∑ j : γ, (A * B) i j) = 1 := by
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hB, mul_one, hA]

private lemma ghostNodeVecOp_nonneg (hnonneg : ∀ ng m, 0 ≤ G.ghostNodeWeight ng m)
    (p : Fin 2 × GhostedNode) (q : Fin 2 × Node) :
    0 ≤ G.ghostNodeVecOp p q := by
  rcases p with ⟨c₁, ng⟩
  rcases q with ⟨c₂, m⟩
  simp only [ghostNodeVecOp_apply]
  split_ifs
  · exact hnonneg ng m
  · exact le_rfl

private lemma ghostNodeVecOp_row_sum [Fintype Node]
    (hsum : ∀ ng, (∑ m : Node, G.ghostNodeWeight ng m) = 1)
    (p : Fin 2 × GhostedNode) :
    (∑ q : Fin 2 × Node, G.ghostNodeVecOp p q) = 1 := by
  rcases p with ⟨c₁, ng⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ghostNodeVecOp_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum ng]

/-- When ghost-node interpolation uses nonnegative weights (`0 ≤ G.ghostNodeWeight ng m`), every
entry of the round-trip edge interpolation matrix `G.interpRoundTrip` is nonnegative
(`main.tex`, line 592). -/
theorem interpRoundTrip_nonneg [Fintype Node] [Fintype GhostedNode]
    [DecidableEq GhostedNode] [DecidableEq GhostedEdge]
    (hnonneg : ∀ ng m, 0 ≤ G.ghostNodeWeight ng m)
    (e₁ e₂ : GhostedEdge) :
    0 ≤ G.interpRoundTrip e₁ e₂ := by
  rw [interpRoundTrip_def]
  exact matrix_mul_nonneg
    (matrix_mul_nonneg G.interpGhostedNodeToEdge_nonneg (G.ghostNodeVecOp_nonneg hnonneg))
    G.interpGhostedEdgeToNode_nonneg e₁ e₂

/-- When ghost-node interpolation preserves constants (`∑ m, G.ghostNodeWeight ng m = 1`), every
row of the round-trip edge interpolation matrix `G.interpRoundTrip` sums to `1`
(`main.tex`, line 592). -/
theorem interpRoundTrip_row_sum [Fintype Node] [Fintype GhostedNode] [Fintype GhostedEdge]
    [DecidableEq GhostedNode] [DecidableEq GhostedEdge]
    (hsum : ∀ ng, (∑ m : Node, G.ghostNodeWeight ng m) = 1)
    (e : GhostedEdge) :
    (∑ e' : GhostedEdge, G.interpRoundTrip e e') = 1 := by
  rw [interpRoundTrip_def]
  exact matrix_mul_row_sum
    (matrix_mul_row_sum G.interpGhostedNodeToEdge_row_sum (G.ghostNodeVecOp_row_sum hsum))
    G.interpGhostedEdgeToNode_row_sum e

/-- For averaging/stochastic ghost-node interpolation (`0 ≤ G.ghostNodeWeight ng m` and
`∑ m, G.ghostNodeWeight ng m = 1`), `G.interpRoundTrip` is a nonnegative row-stochastic matrix
and therefore every complex eigenvalue `μ` of `(G.interpRoundTrip).map Complex.ofReal` lies in
the closed unit disk `‖μ‖ ≤ 1` (`main.tex`, line 592). -/
theorem interpRoundTrip_eigenvalue_norm_le_one [Fintype Node] [Fintype GhostedNode]
    [Fintype GhostedEdge] [DecidableEq GhostedNode] [DecidableEq GhostedEdge]
    (hnonneg : ∀ ng m, 0 ≤ G.ghostNodeWeight ng m)
    (hsum : ∀ ng, (∑ m : Node, G.ghostNodeWeight ng m) = 1)
    {v : GhostedEdge → ℂ} {μ : ℂ}
    (hv_eig : (G.interpRoundTrip).map Complex.ofReal *ᵥ v = μ • v)
    (hv : v ≠ 0) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨e₁, he₁⟩ := Function.ne_iff.mp hv
  have hne : (Finset.univ : Finset GhostedEdge).Nonempty := ⟨e₁, Finset.mem_univ e₁⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : GhostedEdge ↦ ‖v i‖) hne
  have hvi₀_pos : 0 < ‖v i₀‖ := (norm_pos_iff.mpr he₁).trans_le (hi₀_max e₁ (Finset.mem_univ e₁))
  have hcoord : ((G.interpRoundTrip).map Complex.ofReal *ᵥ v) i₀ = μ * v i₀ := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hv_eig i₀
  have hbound : ‖μ‖ * ‖v i₀‖ ≤ 1 * ‖v i₀‖ := by
    calc
      ‖μ‖ * ‖v i₀‖ = ‖μ * v i₀‖ := (norm_mul μ (v i₀)).symm
      _ = ‖((G.interpRoundTrip).map Complex.ofReal *ᵥ v) i₀‖ := by rw [hcoord]
      _ = ‖∑ j : GhostedEdge, (G.interpRoundTrip i₀ j : ℂ) * v j‖ := by
        simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : GhostedEdge, ‖(G.interpRoundTrip i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : GhostedEdge, G.interpRoundTrip i₀ j * ‖v j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (G.interpRoundTrip_nonneg hnonneg i₀ j)]
      _ ≤ ∑ j : GhostedEdge, G.interpRoundTrip i₀ j * ‖v i₀‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j))
          (G.interpRoundTrip_nonneg hnonneg i₀ j)
      _ = (∑ j : GhostedEdge, G.interpRoundTrip i₀ j) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ = 1 * ‖v i₀‖ := by rw [G.interpRoundTrip_row_sum hsum i₀]
  exact le_of_mul_le_mul_right hbound hvi₀_pos

end StochasticRoundTrip

end AdaptiveGrid2D

end

end Papers.arxiv_2306_09957
