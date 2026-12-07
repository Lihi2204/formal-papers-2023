module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kent-Andre Mardal, Jarle Sogn, Marius
   Zeinhofer, "Variational Formulations of the Strong Formulation -- Forward and Inverse
   Modeling using Isogeometric Analysis and Physics-Informed Networks", arXiv:2312.03496,
   https://arxiv.org/abs/2312.03496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2312_03496.InverseProblem

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Conforming Discretizations and Schur-Complement Identities (`arXiv:2312.03496`, §3)

This module formalizes the second half of Section 3 of Mardal–Sogn–Zeinhofer (`arXiv:2312.03496`,
lines 275–350) covering conforming discretizations of the strong-form inverse problem and discrete
Schur-complement elimination:

1. **Conforming subspaces and kernel inclusion (`Z_h ⊂ Z`, `main.tex`, lines 275–289)**:
   - Continuous constraint kernel `continuousKernel Ω Γ β` (`Z`) and discrete constraint kernel
     `discreteKernel Ω Γ β Vh Gh Mh` (`Z_h`) for conforming subspaces `Vh ⊂ V_β`, `Gh ⊂ G_β`, and
     `Mh ⊂ M_β`.
   - Exact characterizations `mem_continuousKernel_iff_mem_ker` and
     `mem_continuousKernel_iff_eq_zero`, and kernel inclusion theorems
     `discreteKernel_subset_continuousKernel_of_laplacian_mem` (`Δ V_{β,h} ⊂ M_{β,h}`) and
     `discreteKernel_subset_continuousKernel_of_neg_laplacian_mem_control`
     (`-Δ V_{β,h} ⊂ G_{β,h}`).
2. **Discrete conforming well-posedness and mesh- and parameter-uniform stability (`main.tex`,
   lines 287–288)**:
   - `IsDiscreteInverseSaddleSolution`, `discreteInversePrimalForm`,
     `discreteInverseConstraintForm`, `discreteInversePrimalForm_coercive_on_ker`,
     `discreteInverseConstraintForm_flip_satisfiesInfSupWith`, `existsUnique_discreteInverseSaddle`,
     `existsUnique_discreteInverseSaddle_of_inv_gamma_lt_beta`,
     `norm_discreteInverseSaddle_le_of_le`, and `not_discreteUniformStability_of_inv_gamma_lt_beta`.
3. **Discrete `3 × 3` saddle-point block system and Schur-complement elimination (Eq. (15),
   `main.tex`, lines 302–335)**:
   - `IsDiscreteBlockSaddleSolution` and `IsDiscreteSchurSystem`, together with the equivalence
     `exists_isDiscreteBlockSaddleSolution_iff_schur` obtained by eliminating
     `λ = γ² (M⁻¹ A u + f)` for symmetric positive definite mass matrix `M`.
4. **Discrete `A^T M⁻¹ A = Δ²` identity under `-Δ V_{β,h} ⊂ G_{β,h}` (`main.tex`,
   lines 341–349)**:
   - `galerkinMassMatrix`, `galerkinStiffnessVec`, `galerkinMassMatrix_posDef`, the Rayleigh
     quotient upper bound `galerkin_rayleigh_upper_bound`, and the exact identity
     `galerkin_schur_laplacian_sq_eq`.

## Main declarations

- `continuousKernel`, `discreteKernel`, `mem_continuousKernel_iff_mem_ker`,
  `mem_continuousKernel_iff_eq_zero`, `discreteKernel_subset_continuousKernel_of_laplacian_mem`,
  `discreteKernel_subset_continuousKernel_of_neg_laplacian_mem_control`.
- `IsDiscreteInverseSaddleSolution`, `DiscreteInversePrimalSpace`, `discreteInversePrimalForm`,
  `discreteInverseConstraintForm`, `discreteInversePrimalRhs`,
  `discreteInversePrimalForm_coercive_on_ker`,
  `discreteInverseConstraintForm_flip_satisfiesInfSupWith`,
  `existsUnique_discreteInverseSaddle`, `existsUnique_discreteInverseSaddle_of_inv_gamma_lt_beta`,
  `norm_discreteInverseSaddle_le_of_le`, `not_discreteUniformStability_of_inv_gamma_lt_beta`.
- `IsDiscreteBlockSaddleSolution`, `IsDiscreteSchurSystem`,
  `exists_isDiscreteBlockSaddleSolution_iff_schur`.
- `galerkinMassMatrix`, `galerkinStiffnessVec`, `galerkinMassMatrix_posDef`,
  `galerkin_rayleigh_upper_bound`, `galerkin_schur_laplacian_sq_eq`.

## Source correspondence

- `main.tex` (Section 3, lines 275–350):
  - Continuous and discrete kernels `Z` and `Z_h` (lines 280–286): `continuousKernel`,
    `discreteKernel`.
  - Discrete well-posedness under `Z_h ⊂ Z` / `Δ V_{β,h} ⊂ M_{β,h}` (lines 287–288):
    `discreteKernel_subset_continuousKernel_of_laplacian_mem`,
    `existsUnique_discreteInverseSaddle`, `existsUnique_discreteInverseSaddle_of_inv_gamma_lt_beta`,
    `norm_discreteInverseSaddle_le_of_le`, `not_discreteUniformStability_of_inv_gamma_lt_beta`.
  - `3 × 3` discrete saddle-point system and Schur-complement system (Eq. (15),
    lines 305–335): `IsDiscreteBlockSaddleSolution`, `IsDiscreteSchurSystem`,
    `exists_isDiscreteBlockSaddleSolution_iff_schur`.
  - Discrete `A M⁻¹ A = Δ²` identity under `-Δ V_{β,h} ⊂ G_{β,h}` (lines 341–349):
    `galerkin_rayleigh_upper_bound`, `galerkin_schur_laplacian_sq_eq`.
-/

public section

noncomputable section

open Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2312_03496

/-! ### 1. Continuous and Discrete Constraint Kernels (`Z` and `Z_h`) -/

section DiscreteKernels

variable {d : ℕ}

/-- Continuous divergence-free / PDE-consistent subspace
`Z = { (u, f) ∈ V_β × G_β | ∀ μ ∈ M_β, ⟪-Δ_w u - f, μ⟫_{L²(Ω)} = 0 }`
(`main.tex`, line 281). -/
def continuousKernel (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)] :
    Set (WeightedH20Space Ω Γ hΓΩ hreg β × ControlSpace Ω β) :=
  { uf | ∀ mu : MultiplierSpace Ω β,
    ⟪-WeightedH20Space.weakLaplacianL uf.1 - uf.2.toLp, mu.toLp⟫_ℝ = 0 }

/-- Membership in `continuousKernel` is equivalent to membership in
`(inverseConstraintForm).ker`. -/
theorem mem_continuousKernel_iff_mem_ker
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ)
    [Fact (0 < β)] [Fact (0 < β⁻¹)]
    {u : WeightedH20Space Ω Γ hΓΩ hreg β} {f : ControlSpace Ω β} :
    (u, f) ∈ continuousKernel Ω Γ hΓΩ hreg β ↔
      (WithLp.toLp 2 (u, f) : InversePrimalSpace Ω Γ hΓΩ hreg β) ∈
        (inverseConstraintForm Ω Γ hΓΩ hreg β).ker := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.ext_iff]
  simp only [continuousKernel, Set.mem_ofPred_eq, zero_apply]
  refine forall_congr' fun mu ↦ ?_
  change _ ↔ inverseConstraintForm Ω Γ hΓΩ hreg β (WithLp.toLp 2 (u, f)) mu = 0
  rw [inverseConstraintForm_apply]

/-- Membership in `continuousKernel` is equivalent to the strong operator identity
`-Δ_w u - f = 0` in `L²(Ω)`. -/
theorem mem_continuousKernel_iff_eq_zero
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β : ℝ} [Fact (0 < β)]
    {u : WeightedH20Space Ω Γ hΓΩ hreg β} {f : ControlSpace Ω β} :
    (u, f) ∈ continuousKernel Ω Γ hΓΩ hreg β ↔
      -WeightedH20Space.weakLaplacianL u - f.toLp = 0 := by
  refine ⟨fun h ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp
    (h ⟨-WeightedH20Space.weakLaplacianL u - f.toLp⟩), fun h mu ↦ ?_⟩
  rw [h, inner_zero_left]

/-- Discrete constraint kernel
`Z_h = { (u_h, f_h) ∈ V_{β,h} × G_{β,h} | ∀ μ_h ∈ M_{β,h}, ⟪-Δ_w u_h - f_h, μ_h⟫_{L²(Ω)} = 0 }`
(`main.tex`, line 285). -/
def discreteKernel (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ) [Fact (0 < β)]
    (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
    (Gh : Submodule ℝ (ControlSpace Ω β))
    (Mh : Submodule ℝ (MultiplierSpace Ω β)) :
    Set (Vh × Gh) :=
  { uf | ∀ mu : Mh,
    ⟪-WeightedH20Space.weakLaplacianL uf.1.1 - uf.2.1.toLp, mu.1.toLp⟫_ℝ = 0 }

/-- **Kernel inclusion `Z_h ⊂ Z` under `Δ V_{β,h} ⊂ M_{β,h}`** (`main.tex`, line 287):
when both `Δ_w u_h` and `f_h` are representable in `M_{β,h}`, every pair in `Z_h` satisfies
`-Δ_w u_h - f_h = 0` identically and hence belongs to `Z`. -/
theorem discreteKernel_subset_continuousKernel_of_laplacian_mem
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β : ℝ} [Fact (0 < β)]
    {Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)}
    {Gh : Submodule ℝ (ControlSpace Ω β)}
    {Mh : Submodule ℝ (MultiplierSpace Ω β)}
    (hlap : ∀ u : Vh, ∃ mu : Mh, mu.1.toLp = WeightedH20Space.weakLaplacianL u.1)
    (hctrl : ∀ g : Gh, ∃ mu : Mh, mu.1.toLp = g.1.toLp)
    {uf : Vh × Gh} (huf : uf ∈ discreteKernel Ω Γ β Vh Gh Mh) :
    (uf.1.1, uf.2.1) ∈ continuousKernel Ω Γ hΓΩ hreg β := by
  obtain ⟨mu₁, hmu₁⟩ := hlap uf.1
  obtain ⟨mu₂, hmu₂⟩ := hctrl uf.2
  have hmem : (-mu₁ - mu₂ : Mh).1.toLp =
      -WeightedH20Space.weakLaplacianL uf.1.1 - uf.2.1.toLp := by
    simp [hmu₁, hmu₂]
  have hself : ⟪-WeightedH20Space.weakLaplacianL uf.1.1 - uf.2.1.toLp,
      -WeightedH20Space.weakLaplacianL uf.1.1 - uf.2.1.toLp⟫_ℝ = 0 := by
    have h1 := huf (-mu₁ - mu₂)
    rwa [hmem] at h1
  exact mem_continuousKernel_iff_eq_zero.mpr ((inner_self_eq_zero (𝕜 := ℝ)).mp hself)

/-- **Kernel inclusion `Z_h ⊂ Z` under `-Δ V_{β,h} ⊂ G_{β,h}`** (`main.tex`, lines 287, 341):
when `-Δ_w u_h ∈ G_{β,h}` and `G_{β,h}` embeds into `M_{β,h}` in `L²(Ω)`, `Z_h ⊂ Z` holds. -/
theorem discreteKernel_subset_continuousKernel_of_neg_laplacian_mem_control
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β : ℝ} [Fact (0 < β)]
    {Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)}
    {Gh : Submodule ℝ (ControlSpace Ω β)}
    {Mh : Submodule ℝ (MultiplierSpace Ω β)}
    (hnegLap : ∀ u : Vh, ∃ g : Gh, g.1.toLp = -WeightedH20Space.weakLaplacianL u.1)
    (hctrl : ∀ g : Gh, ∃ mu : Mh, mu.1.toLp = g.1.toLp)
    {uf : Vh × Gh} (huf : uf ∈ discreteKernel Ω Γ β Vh Gh Mh) :
    (uf.1.1, uf.2.1) ∈ continuousKernel Ω Γ hΓΩ hreg β := by
  refine discreteKernel_subset_continuousKernel_of_laplacian_mem (fun u ↦ ?_) hctrl huf
  obtain ⟨g, hg⟩ := hnegLap u
  obtain ⟨mu, hmu⟩ := hctrl g
  refine ⟨-mu, ?_⟩
  simp [hmu, hg]

end DiscreteKernels

/-! ### 2. Discrete Conforming Saddle-Point Well-Posedness (`main.tex`, lines 275–289) -/

section DiscreteWellPosedness

variable {d : ℕ}

/-- Conforming Galerkin discretization of the penalized Lagrangian saddle-point system
(Eqs. (12)–(14)) on `V_{β,h} × G_{β,h} × M_{β,h}` (`main.tex`, lines 275–288). -/
def IsDiscreteInverseSaddleSolution
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < β)]
    (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
    (Gh : Submodule ℝ (ControlSpace Ω β))
    (Mh : Submodule ℝ (MultiplierSpace Ω β))
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (uh : Vh) (fh : Gh) (lamh : Mh) : Prop :=
  (∀ vh : Vh,
    ⟪WeightedH20Space.restrGammaL uh.1, WeightedH20Space.restrGammaL vh.1⟫_ℝ +
      ⟪lamh.1.toLp, -WeightedH20Space.weakLaplacianL vh.1⟫_ℝ =
      ⟪ud, WeightedH20Space.restrGammaL vh.1⟫_ℝ) ∧
  (∀ gh : Gh,
    β ^ 2 * ⟪fh.1.toLp, gh.1.toLp⟫_ℝ + ⟪lamh.1.toLp, -gh.1.toLp⟫_ℝ =
      β ^ 2 * ⟪fp, gh.1.toLp⟫_ℝ) ∧
  (∀ muh : Mh,
    ⟪-WeightedH20Space.weakLaplacianL uh.1 - fh.1.toLp, muh.1.toLp⟫_ℝ -
      (1 / γ ^ 2) * ⟪lamh.1.toLp, muh.1.toLp⟫_ℝ = 0)

/-- Discrete primal product Hilbert space `V_{β,h} × G_{β,h}`. -/
abbrev DiscreteInversePrimalSpace
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β : ℝ}
    (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
    (Gh : Submodule ℝ (ControlSpace Ω β)) :=
  WithLp 2 (Vh × Gh)

/-- Discrete primal bilinear form restricted to `V_{β,h} × G_{β,h}`. -/
@[expose]
def discreteInversePrimalForm
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ) [Fact (0 < β)]
    (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
    (Gh : Submodule ℝ (ControlSpace Ω β)) :
    DiscreteInversePrimalSpace Vh Gh →L[ℝ] DiscreteInversePrimalSpace Vh Gh →L[ℝ] ℝ :=
  let emb : DiscreteInversePrimalSpace Vh Gh →L[ℝ] InversePrimalSpace Ω Γ hΓΩ hreg β :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)
      (ControlSpace Ω β)).symm.toContinuousLinearMap).comp
      ((Vh.subtypeL.prodMap Gh.subtypeL).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ Vh Gh).toContinuousLinearMap)
  (inversePrimalForm Ω Γ hΓΩ hreg β).bilinearComp emb emb

@[simp]
theorem discreteInversePrimalForm_apply
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ) [Fact (0 < β)]
    (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
    (Gh : Submodule ℝ (ControlSpace Ω β))
    (p q : DiscreteInversePrimalSpace Vh Gh) :
    discreteInversePrimalForm Ω Γ β Vh Gh p q =
      ⟪WeightedH20Space.restrGammaL p.ofLp.1.1, WeightedH20Space.restrGammaL q.ofLp.1.1⟫_ℝ +
        β ^ 2 * ⟪p.ofLp.2.1.toLp, q.ofLp.2.1.toLp⟫_ℝ :=
  rfl

/-- Discrete constraint bilinear form between `V_{β,h} × G_{β,h}` and `M_{β,h}`. -/
@[expose]
def discreteInverseConstraintForm
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ) [Fact (0 < β)] [Fact (0 < β⁻¹)]
    (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
    (Gh : Submodule ℝ (ControlSpace Ω β))
    (Mh : Submodule ℝ (MultiplierSpace Ω β)) :
    DiscreteInversePrimalSpace Vh Gh →L[ℝ] Mh →L[ℝ] ℝ :=
  let emb : DiscreteInversePrimalSpace Vh Gh →L[ℝ] InversePrimalSpace Ω Γ hΓΩ hreg β :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)
      (ControlSpace Ω β)).symm.toContinuousLinearMap).comp
      ((Vh.subtypeL.prodMap Gh.subtypeL).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ Vh Gh).toContinuousLinearMap)
  (inverseConstraintForm Ω Γ hΓΩ hreg β).bilinearComp emb Mh.subtypeL

@[simp]
theorem discreteInverseConstraintForm_apply
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ) [Fact (0 < β)] [Fact (0 < β⁻¹)]
    (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
    (Gh : Submodule ℝ (ControlSpace Ω β))
    (Mh : Submodule ℝ (MultiplierSpace Ω β))
    (p : DiscreteInversePrimalSpace Vh Gh) (muh : Mh) :
    discreteInverseConstraintForm Ω Γ β Vh Gh Mh p muh =
      ⟪-WeightedH20Space.weakLaplacianL p.ofLp.1.1 - p.ofLp.2.1.toLp, muh.1.toLp⟫_ℝ :=
  rfl

/-- Discrete right-hand side functional on `V_{β,h} × G_{β,h}`. -/
@[expose]
def discreteInversePrimalRhs
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ) [Fact (0 < β)]
    (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
    (Gh : Submodule ℝ (ControlSpace Ω β))
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrongDual ℝ (DiscreteInversePrimalSpace Vh Gh) :=
  let emb : DiscreteInversePrimalSpace Vh Gh →L[ℝ] InversePrimalSpace Ω Γ hΓΩ hreg β :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)
      (ControlSpace Ω β)).symm.toContinuousLinearMap).comp
      ((Vh.subtypeL.prodMap Gh.subtypeL).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ Vh Gh).toContinuousLinearMap)
  (inversePrimalRhs Ω Γ hΓΩ hreg β ud fp).comp emb

@[simp]
theorem discreteInversePrimalRhs_apply
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ) [Fact (0 < β)]
    (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
    (Gh : Submodule ℝ (ControlSpace Ω β))
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : DiscreteInversePrimalSpace Vh Gh) :
    discreteInversePrimalRhs Ω Γ β Vh Gh ud fp y =
      ⟪ud, WeightedH20Space.restrGammaL y.ofLp.1.1⟫_ℝ +
        β ^ 2 * ⟪fp, y.ofLp.2.1.toLp⟫_ℝ :=
  rfl

/-- **Discrete kernel coercivity under `Z_h ⊂ Z`** (`main.tex`, line 287):
whenever `discreteKernel Ω Γ β Vh Gh Mh ⊆ continuousKernel`, `discreteInversePrimalForm` is
coercive on `(discreteInverseConstraintForm Ω Γ β Vh Gh Mh).ker` with constant `1 / 2`. -/
theorem discreteInversePrimalForm_coercive_on_ker
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ) [Fact (0 < β)] [Fact (0 < β⁻¹)]
    {Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)}
    {Gh : Submodule ℝ (ControlSpace Ω β)}
    {Mh : Submodule ℝ (MultiplierSpace Ω β)}
    (hZh : ∀ uf ∈ discreteKernel Ω Γ β Vh Gh Mh,
      (uf.1.1, uf.2.1) ∈ continuousKernel Ω Γ hΓΩ hreg β)
    (p : DiscreteInversePrimalSpace Vh Gh)
    (hp : p ∈ (discreteInverseConstraintForm Ω Γ β Vh Gh Mh).ker) :
    (1 / 2) * ‖p‖ ^ 2 ≤ discreteInversePrimalForm Ω Γ β Vh Gh p p := by
  have hmemZh : p.ofLp ∈ discreteKernel Ω Γ β Vh Gh Mh := by
    intro muh
    have hk := congrArg (fun φ : Mh →L[ℝ] ℝ ↦ φ muh) hp
    simpa [discreteInverseConstraintForm_apply] using hk
  have hkerCont :
      (WithLp.toLp 2 (p.ofLp.1.1, p.ofLp.2.1) : InversePrimalSpace Ω Γ hΓΩ hreg β) ∈
        (inverseConstraintForm Ω Γ hΓΩ hreg β).ker :=
    (mem_continuousKernel_iff_mem_ker β).mp (hZh p.ofLp hmemZh)
  have hnorm_eq :
      ‖(WithLp.toLp 2 (p.ofLp.1.1, p.ofLp.2.1) : InversePrimalSpace Ω Γ hΓΩ hreg β)‖ =
        ‖p‖ := by
    have hsq :
        ‖(WithLp.toLp 2 (p.ofLp.1.1, p.ofLp.2.1) : InversePrimalSpace Ω Γ hΓΩ hreg β)‖ ^ 2 =
          ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hcoerc := inversePrimalForm_coercive_on_ker β
    (WithLp.toLp 2 (p.ofLp.1.1, p.ofLp.2.1)) hkerCont
  rw [hnorm_eq] at hcoerc
  exact hcoerc

/-- **Discrete LBB inf–sup condition** (`main.tex`, lines 257–261, 287):
whenever every `μ_h ∈ M_{β,h}` is realized in `L²(Ω)` by some `g_h ∈ G_{β,h}`, the discrete
constraint form satisfies `(discreteInverseConstraintForm).flip.SatisfiesInfSupWith 1`. -/
theorem discreteInverseConstraintForm_flip_satisfiesInfSupWith
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ)
    [hβ : Fact (0 < β)] [Fact (0 < β⁻¹)]
    (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
    (Gh : Submodule ℝ (ControlSpace Ω β))
    (Mh : Submodule ℝ (MultiplierSpace Ω β))
    (hMG : ∀ muh : Mh, ∃ gh : Gh, gh.1.toLp = muh.1.toLp) :
    (discreteInverseConstraintForm Ω Γ β Vh Gh Mh).flip.SatisfiesInfSupWith 1 := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨zero_lt_one, fun muh ↦ ?_⟩
  rw [one_mul]
  obtain ⟨gh, hgh⟩ := hMG muh
  let phat : DiscreteInversePrimalSpace Vh Gh := WithLp.toLp 2 (0, -gh)
  have hphat_norm : ‖phat‖ = β * ‖muh.1.toLp‖ := by
    have hsq : ‖phat‖ ^ 2 = (β * ‖muh.1.toLp‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : Vh)‖ ^ 2 + ‖(-gh : Gh)‖ ^ 2 = _
      rw [norm_zero, norm_neg]
      change 0 ^ 2 + ‖gh.1‖ ^ 2 = _
      rw [WeightedLpSpace.norm_sq_eq, hgh]
      ring
    exact (sq_eq_sq₀ (norm_nonneg phat) (mul_nonneg hβ.out.le (norm_nonneg _))).mp hsq
  have hb_val : (discreteInverseConstraintForm Ω Γ β Vh Gh Mh).flip muh phat =
      ‖muh.1.toLp‖ ^ 2 := by
    change discreteInverseConstraintForm Ω Γ β Vh Gh Mh phat muh = ‖muh.1.toLp‖ ^ 2
    simp [phat, discreteInverseConstraintForm_apply, hgh]
  by_cases hmu0 : muh.1.toLp = 0
  · change ‖muh.1‖ ≤ _
    rw [WeightedLpSpace.norm_eq, hmu0, norm_zero, mul_zero]
    exact norm_nonneg _
  · have hphat_pos : 0 < ‖phat‖ := by
      rw [hphat_norm]; exact mul_pos hβ.out (norm_pos_iff.mpr hmu0)
    refine le_of_mul_le_mul_right ?_ hphat_pos
    calc ‖muh‖ * ‖phat‖ = (β⁻¹ * ‖muh.1.toLp‖) * (β * ‖muh.1.toLp‖) := by
          change ‖muh.1‖ * ‖phat‖ = _
          rw [WeightedLpSpace.norm_eq, hphat_norm]
      _ = ‖muh.1.toLp‖ ^ 2 := by have hβne : β ≠ 0 := hβ.out.ne'; field_simp
      _ = (discreteInverseConstraintForm Ω Γ β Vh Gh Mh).flip muh phat := hb_val.symm
      _ ≤ ‖(discreteInverseConstraintForm Ω Γ β Vh Gh Mh).flip muh phat‖ :=
          Real.le_norm_self _
      _ ≤ ‖(discreteInverseConstraintForm Ω Γ β Vh Gh Mh).flip muh‖ * ‖phat‖ :=
          ((discreteInverseConstraintForm Ω Γ β Vh Gh Mh).flip muh).le_opNorm phat

private lemma isDiscreteInverseSaddleSolution_iff_penalizedSaddle
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β γ : ℝ}
    [hβ : Fact (0 < β)] [Fact (0 < β⁻¹)]
    {Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)}
    {Gh : Submodule ℝ (ControlSpace Ω β)}
    {Mh : Submodule ℝ (MultiplierSpace Ω β)}
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (uh : Vh) (fh : Gh) (lamh : Mh) :
    IsDiscreteInverseSaddleSolution Ω Γ β γ Vh Gh Mh ud fp uh fh lamh ↔
      (∀ y : DiscreteInversePrimalSpace Vh Gh,
        discreteInversePrimalForm Ω Γ β Vh Gh (WithLp.toLp 2 (uh, fh)) y +
          discreteInverseConstraintForm Ω Γ β Vh Gh Mh y lamh =
          discreteInversePrimalRhs Ω Γ β Vh Gh ud fp y) ∧
      (∀ muh : Mh,
        discreteInverseConstraintForm Ω Γ β Vh Gh Mh (WithLp.toLp 2 (uh, fh)) muh -
          (β / γ) ^ 2 * ⟪lamh, muh⟫_ℝ =
          (0 : StrongDual ℝ Mh) muh) := by
  have hβne : β ≠ 0 := hβ.out.ne'
  have hpen (muh : Mh) :
      (β / γ) ^ 2 * ⟪lamh, muh⟫_ℝ = (1 / γ ^ 2) * ⟪lamh.1.toLp, muh.1.toLp⟫_ℝ := by
    change (β / γ) ^ 2 * ⟪lamh.1, muh.1⟫_ℝ = _
    rw [WeightedLpSpace.inner_eq]; field_simp
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun y ↦ ?_, fun muh ↦ ?_⟩
    · simp only [discreteInversePrimalForm_apply, discreteInverseConstraintForm_apply,
        discreteInversePrimalRhs_apply]
      have hv := h1 y.ofLp.1
      have hg := h2 y.ofLp.2
      simp only [inner_neg_right] at hg
      have hcomm : ⟪-WeightedH20Space.weakLaplacianL y.ofLp.1.1 - y.ofLp.2.1.toLp,
          lamh.1.toLp⟫_ℝ =
          ⟪lamh.1.toLp, -WeightedH20Space.weakLaplacianL y.ofLp.1.1 - y.ofLp.2.1.toLp⟫_ℝ :=
        real_inner_comm _ _
      rw [hcomm, inner_sub_right]
      linarith
    · simp only [discreteInverseConstraintForm_apply, zero_apply]; rw [hpen muh]; exact h3 muh
  · rintro ⟨hA, hB⟩
    refine ⟨fun vh ↦ ?_, fun gh ↦ ?_, fun muh ↦ ?_⟩
    · have hy := hA (WithLp.toLp 2 (vh, 0))
      simp only [discreteInversePrimalForm_apply, discreteInverseConstraintForm_apply,
        discreteInversePrimalRhs_apply, ZeroMemClass.coe_zero, WeightedLpSpace.zero_toLp,
        inner_zero_right, mul_zero, add_zero, sub_zero] at hy
      have hcomm : ⟪-WeightedH20Space.weakLaplacianL vh.1, lamh.1.toLp⟫_ℝ =
          ⟪lamh.1.toLp, -WeightedH20Space.weakLaplacianL vh.1⟫_ℝ := real_inner_comm _ _
      rwa [hcomm] at hy
    · have hy := hA (WithLp.toLp 2 (0, gh))
      simp only [discreteInversePrimalForm_apply, discreteInverseConstraintForm_apply,
        discreteInversePrimalRhs_apply, ZeroMemClass.coe_zero, map_zero, inner_zero_right,
        zero_add] at hy
      have h0 : (-0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) -
          gh.1.toLp = -gh.1.toLp := by simp
      have hcomm : ⟪-gh.1.toLp, lamh.1.toLp⟫_ℝ = ⟪lamh.1.toLp, -gh.1.toLp⟫_ℝ :=
        real_inner_comm _ _
      rw [h0, hcomm] at hy
      exact hy
    · have hmu := hB muh; simp only [discreteInverseConstraintForm_apply, zero_apply] at hmu
      rwa [← hpen muh]

/-- **Well-Posedness of Conforming Discretizations (Theorem 2, `main.tex`, lines 287–288)**:
for any closed conforming subspaces `V_{β,h} ⊂ V_β`, `G_{β,h} ⊂ G_β`, and `M_{β,h} ⊂ M_β`
satisfying `Z_h ⊂ Z` and `M_{β,h} ⊂ G_{β,h}`, the discrete saddle-point problem admits a unique
solution `(u_h, f_h, λ_h) ∈ V_{β,h} × G_{β,h} × M_{β,h}` for all `0 < β, 0 < γ`. -/
theorem existsUnique_discreteInverseSaddle
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [hβ : Fact (0 < β)] [Fact (0 < β⁻¹)]
    {Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)}
    {Gh : Submodule ℝ (ControlSpace Ω β)}
    {Mh : Submodule ℝ (MultiplierSpace Ω β)}
    (hVh : IsClosed (Vh : Set (WeightedH20Space Ω Γ hΓΩ hreg β)))
    (hGh : IsClosed (Gh : Set (ControlSpace Ω β)))
    (hMh : IsClosed (Mh : Set (MultiplierSpace Ω β)))
    (hZh : ∀ uf ∈ discreteKernel Ω Γ β Vh Gh Mh,
      (uf.1.1, uf.2.1) ∈ continuousKernel Ω Γ hΓΩ hreg β)
    (hMG : ∀ muh : Mh, ∃ gh : Gh, gh.1.toLp = muh.1.toLp)
    (_hγ : 0 < γ)
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! uflam : Vh × Gh × Mh,
      IsDiscreteInverseSaddleSolution Ω Γ β γ Vh Gh Mh ud fp uflam.1 uflam.2.1 uflam.2.2 := by
  have : CompleteSpace Vh := hVh.completeSpace_coe
  have : CompleteSpace Gh := hGh.completeSpace_coe
  have : CompleteSpace Mh := hMh.completeSpace_coe
  have ha_symm : ∀ x y : DiscreteInversePrimalSpace Vh Gh,
      discreteInversePrimalForm Ω Γ β Vh Gh x y =
        discreteInversePrimalForm Ω Γ β Vh Gh y x := fun x y ↦ by
    simp only [discreteInversePrimalForm_apply, real_inner_comm]
  have ha_nonneg : ∀ x : DiscreteInversePrimalSpace Vh Gh,
      0 ≤ discreteInversePrimalForm Ω Γ β Vh Gh x x := fun x ↦ by
    simp only [discreteInversePrimalForm_apply]
    exact add_nonneg real_inner_self_nonneg (mul_nonneg (sq_nonneg β) real_inner_self_nonneg)
  obtain ⟨⟨p, lamh⟩, hsol, huniq⟩ :=
    ContinuousLinearMap.existsUnique_penalizedSaddlePoint
      (by norm_num : (0 : ℝ) < 1 / 2)
      ha_symm ha_nonneg
      (discreteInversePrimalForm_coercive_on_ker β hZh)
      (discreteInverseConstraintForm_flip_satisfiesInfSupWith Ω Γ β Vh Gh Mh hMG)
      (le_refl |β / γ|)
      (discreteInversePrimalRhs Ω Γ β Vh Gh ud fp)
      (0 : StrongDual ℝ Mh)
  dsimp only at hsol huniq
  have hp_eta : (WithLp.toLp 2 (p.ofLp.1, p.ofLp.2) : DiscreteInversePrimalSpace Vh Gh) = p :=
    WithLp.toLp_ofLp 2 p
  refine ⟨(p.ofLp.1, p.ofLp.2, lamh), ?_, ?_⟩
  · refine (isDiscreteInverseSaddleSolution_iff_penalizedSaddle ud fp
      p.ofLp.1 p.ofLp.2 lamh).mpr ?_
    rw [hp_eta]
    exact hsol
  · rintro ⟨u', f', lam'⟩ h'
    have hpen := (isDiscreteInverseSaddleSolution_iff_penalizedSaddle ud fp u' f' lam').mp h'
    have heq := huniq (WithLp.toLp 2 (u', f'), lam') hpen
    have hp_eq : (WithLp.toLp 2 (u', f') : DiscreteInversePrimalSpace Vh Gh) = p :=
      congrArg Prod.fst heq
    have hlam_eq : lam' = lamh := congrArg Prod.snd heq
    have hpair : (u', f') = p.ofLp := congrArg WithLp.ofLp hp_eq
    have hu_eq : u' = p.ofLp.1 := congrArg Prod.fst hpair
    have hf_eq : f' = p.ofLp.2 := congrArg Prod.snd hpair
    exact Prod.ext hu_eq (Prod.ext hf_eq hlam_eq)

/-- Fixed-parameter discrete well-posedness holds in particular whenever `1 / γ < β`
(`main.tex`, Theorem 2 and lines 287–288), though mesh- and parameter-uniform Braess stability
(`norm_discreteInverseSaddle_le_of_le`) requires `0 < β ≤ γ` (`1 / γ ≤ 1 / β`). -/
theorem existsUnique_discreteInverseSaddle_of_inv_gamma_lt_beta
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [hβ : Fact (0 < β)] [Fact (0 < β⁻¹)]
    {Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)}
    {Gh : Submodule ℝ (ControlSpace Ω β)}
    {Mh : Submodule ℝ (MultiplierSpace Ω β)}
    (hVh : IsClosed (Vh : Set (WeightedH20Space Ω Γ hΓΩ hreg β)))
    (hGh : IsClosed (Gh : Set (ControlSpace Ω β)))
    (hMh : IsClosed (Mh : Set (MultiplierSpace Ω β)))
    (hZh : ∀ uf ∈ discreteKernel Ω Γ β Vh Gh Mh,
      (uf.1.1, uf.2.1) ∈ continuousKernel Ω Γ hΓΩ hreg β)
    (hMG : ∀ muh : Mh, ∃ gh : Gh, gh.1.toLp = muh.1.toLp)
    (hγ : 0 < γ) (_hinv : 1 / γ < β)
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! uflam : Vh × Gh × Mh,
      IsDiscreteInverseSaddleSolution Ω Γ β γ Vh Gh Mh ud fp uflam.1 uflam.2.1 uflam.2.2 :=
  existsUnique_discreteInverseSaddle β γ hVh hGh hMh hZh hMG hγ ud fp

/-- **Mesh- and Parameter-Uniform Discrete Stability Across All `0 < β ≤ γ`** (`main.tex`,
lines 287–288): the discrete solution `(u_h, f_h, λ_h)` satisfies the exact same uniform stability
constant `inverseUniformStabilityConst` independent of the mesh `h`, `β`, and `γ`. -/
theorem norm_discreteInverseSaddle_le_of_le
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [hβ : Fact (0 < β)] [Fact (0 < β⁻¹)]
    {Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)}
    {Gh : Submodule ℝ (ControlSpace Ω β)}
    {Mh : Submodule ℝ (MultiplierSpace Ω β)}
    (hVh : IsClosed (Vh : Set (WeightedH20Space Ω Γ hΓΩ hreg β)))
    (hGh : IsClosed (Gh : Set (ControlSpace Ω β)))
    (hMh : IsClosed (Mh : Set (MultiplierSpace Ω β)))
    (hZh : ∀ uf ∈ discreteKernel Ω Γ β Vh Gh Mh,
      (uf.1.1, uf.2.1) ∈ continuousKernel Ω Γ hΓΩ hreg β)
    (hMG : ∀ muh : Mh, ∃ gh : Gh, gh.1.toLp = muh.1.toLp)
    (hγ : 0 < γ) (hβγ : β ≤ γ)
    {ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d))))}
    {fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {uh : Vh} {fh : Gh} {lamh : Mh}
    (hsol : IsDiscreteInverseSaddleSolution Ω Γ β γ Vh Gh Mh ud fp uh fh lamh) :
    ‖WithLp.toLp 2 ((WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh), lamh)‖ ≤
      (‖ud‖ + β * ‖fp‖) / inverseUniformStabilityConst := by
  have : CompleteSpace Vh := hVh.completeSpace_coe
  have : CompleteSpace Gh := hGh.completeSpace_coe
  have : CompleteSpace Mh := hMh.completeSpace_coe
  have hβpos : 0 < β := hβ.out
  have hε : |β / γ| ≤ 1 := by
    rw [abs_of_pos (div_pos hβpos hγ), div_le_one hγ]; exact hβγ
  let emb : DiscreteInversePrimalSpace Vh Gh →L[ℝ] InversePrimalSpace Ω Γ hΓΩ hreg β :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)
      (ControlSpace Ω β)).symm.toContinuousLinearMap).comp
      ((Vh.subtypeL.prodMap Gh.subtypeL).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ Vh Gh).toContinuousLinearMap)
  have hemb_norm : ∀ x : DiscreteInversePrimalSpace Vh Gh, ‖emb x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖emb x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have ha_symm : ∀ x y : DiscreteInversePrimalSpace Vh Gh,
      discreteInversePrimalForm Ω Γ β Vh Gh x y =
        discreteInversePrimalForm Ω Γ β Vh Gh y x := fun x y ↦ by
    simp only [discreteInversePrimalForm_apply, real_inner_comm]
  have ha_nonneg : ∀ x : DiscreteInversePrimalSpace Vh Gh,
      0 ≤ discreteInversePrimalForm Ω Γ β Vh Gh x x := fun x ↦ by
    simp only [discreteInversePrimalForm_apply]
    exact add_nonneg real_inner_self_nonneg (mul_nonneg (sq_nonneg β) real_inner_self_nonneg)
  have ha_norm : ‖discreteInversePrimalForm Ω Γ β Vh Gh‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg p)) fun q ↦ by
        rw [Real.norm_eq_abs, one_mul, ← hemb_norm p, ← hemb_norm q]
        exact abs_inversePrimalForm_le (emb p) (emb q)
  have hpen := (isDiscreteInverseSaddleSolution_iff_penalizedSaddle ud fp uh fh lamh).mp hsol
  let G0 : StrongDual ℝ Mh := 0
  have heq : (WithLp.toLp 2 (uh, fh), lamh) =
      ContinuousLinearMap.penalizedSaddleSolution
        (discreteInversePrimalForm Ω Γ β Vh Gh)
        (discreteInverseConstraintForm Ω Γ β Vh Gh Mh)
        (by norm_num : (0 : ℝ) < 1 / 2) ha_symm ha_nonneg
        (discreteInversePrimalForm_coercive_on_ker β hZh)
        (discreteInverseConstraintForm_flip_satisfiesInfSupWith Ω Γ β Vh Gh Mh hMG)
        hε (discreteInversePrimalRhs Ω Γ β Vh Gh ud fp) G0 :=
    ContinuousLinearMap.eq_penalizedSaddleSolution
      (by norm_num : (0 : ℝ) < 1 / 2) ha_symm ha_nonneg
      (discreteInversePrimalForm_coercive_on_ker β hZh)
      (discreteInverseConstraintForm_flip_satisfiesInfSupWith Ω Γ β Vh Gh Mh hMG)
      hε hpen.1 hpen.2
  have hnorm := ContinuousLinearMap.norm_penalizedSaddleSolution_le
    (discreteInversePrimalForm Ω Γ β Vh Gh)
    (discreteInverseConstraintForm Ω Γ β Vh Gh Mh)
    (by norm_num : (0 : ℝ) < 1 / 2) ha_symm ha_nonneg
    (discreteInversePrimalForm_coercive_on_ker β hZh)
    (discreteInverseConstraintForm_flip_satisfiesInfSupWith Ω Γ β Vh Gh Mh hMG)
    hε (discreteInversePrimalRhs Ω Γ β Vh Gh ud fp) G0
  rw [heq]
  have h1 : ‖WithLp.toLp 2 (ContinuousLinearMap.penalizedSaddleSolution
        (discreteInversePrimalForm Ω Γ β Vh Gh)
        (discreteInverseConstraintForm Ω Γ β Vh Gh Mh)
        (by norm_num : (0 : ℝ) < 1 / 2) ha_symm ha_nonneg
        (discreteInversePrimalForm_coercive_on_ker β hZh)
        (discreteInverseConstraintForm_flip_satisfiesInfSupWith Ω Γ β Vh Gh Mh hMG)
        hε (discreteInversePrimalRhs Ω Γ β Vh Gh ud fp) G0)‖ ≤
      ‖discreteInversePrimalRhs Ω Γ β Vh Gh ud fp‖ / inverseUniformStabilityConst := by
    have h0 : ‖discreteInversePrimalRhs Ω Γ β Vh Gh ud fp‖ + ‖G0‖ =
        ‖discreteInversePrimalRhs Ω Γ β Vh Gh ud fp‖ := by simp [G0]
    rw [h0] at hnorm
    have hc_pos : 0 < inverseUniformStabilityConst := inverseUniformStabilityConst_pos
    have hc_le : inverseUniformStabilityConst ≤
        ContinuousLinearMap.penalizedSaddleInfSupConst (1 / 2) 1
          ‖discreteInversePrimalForm Ω Γ β Vh Gh‖ 1 := by
      have ha_nn : 0 ≤ ‖discreteInversePrimalForm Ω Γ β Vh Gh‖ := norm_nonneg _
      have hd_le : min 1 ((1 : ℝ) ^ 2 / (1 + 1)) ≤
          min 1 ((1 : ℝ) ^ 2 / (‖discreteInversePrimalForm Ω Γ β Vh Gh‖ + 1)) :=
        min_le_min_left 1 (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith))
      have hK_le : (‖discreteInversePrimalForm Ω Γ β Vh Gh‖ / (1 / 2) + 1) ^ (1 / 2 : ℝ) ≤
          (1 / (1 / 2) + 1) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
      have hc1_le : min ((1 / 2 : ℝ) / 16)
            (1 / (8 * (1 / (1 / 2) + 1) ^ (1 / 2 : ℝ) + 1)) ≤
          min ((1 / 2 : ℝ) / 16)
            (1 / (8 * (‖discreteInversePrimalForm Ω Γ β Vh Gh‖ / (1 / 2) + 1) ^ (1 / 2 : ℝ) +
              1)) :=
        min_le_min_left _ (div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr))
      have hθ_le : min (1 / 2 : ℝ)
            (1 / (8 * (1 / (1 / 2) + 1) ^ (1 / 2 : ℝ) * ((1 : ℝ) ^ 2 + 1) + 1)) ≤
          min (1 / 2 : ℝ)
            (1 / (8 * (‖discreteInversePrimalForm Ω Γ β Vh Gh‖ / (1 / 2) + 1) ^ (1 / 2 : ℝ) *
              ((1 : ℝ) ^ 2 + 1) + 1)) :=
        min_le_min_left _ (div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr))
      rw [inverseUniformStabilityConst_def, ContinuousLinearMap.penalizedSaddleInfSupConst_def,
        ContinuousLinearMap.penalizedSaddleInfSupConst_def]
      dsimp only
      set δ₁ := min 1 ((1 : ℝ) ^ 2 / (‖discreteInversePrimalForm Ω Γ β Vh Gh‖ + 1))
      set δ₂ := min 1 ((1 : ℝ) ^ 2 / (1 + 1))
      set θ₁ := min (1 / 2 : ℝ)
        (1 / (8 * (‖discreteInversePrimalForm Ω Γ β Vh Gh‖ / (1 / 2) + 1) ^ (1 / 2 : ℝ) *
          ((1 : ℝ) ^ 2 + 1) + 1))
      set θ₂ := min (1 / 2 : ℝ)
        (1 / (8 * (1 / (1 / 2) + 1) ^ (1 / 2 : ℝ) * ((1 : ℝ) ^ 2 + 1) + 1))
      have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (by positivity)
      have hθ₂_nn : 0 ≤ θ₂ := le_min (by norm_num) (by positivity)
      have hθ₁_nn : 0 ≤ θ₁ := le_min (by norm_num) (by positivity)
      have hfrac : (δ₂ / 2) * θ₂ ^ 2 / (1 + δ₂ / 1) ≤ (δ₁ / 2) * θ₁ ^ 2 / (1 + δ₁ / 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hθsq : θ₂ ^ 2 ≤ θ₁ ^ 2 := (sq_le_sq₀ hθ₂_nn hθ₁_nn).mpr hθ_le
        have hδprod : δ₂ * (1 + δ₁ / 1) ≤ δ₁ * (1 + δ₂ / 1) := by
          have : δ₂ * (δ₁ / 1) = δ₁ * (δ₂ / 1) := by ring
          linarith
        calc (δ₂ / 2) * θ₂ ^ 2 * (1 + δ₁ / 1)
            = (1 / 2) * θ₂ ^ 2 * (δ₂ * (1 + δ₁ / 1)) := by ring
          _ ≤ (1 / 2) * θ₁ ^ 2 * (δ₁ * (1 + δ₂ / 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hθsq (by norm_num)) hδprod
                (by positivity) (by positivity)
          _ = (δ₁ / 2) * θ₁ ^ 2 * (1 + δ₂ / 1) := by ring
      exact min_le_min hc1_le hfrac
    exact hnorm.trans (div_le_div_of_nonneg_left (norm_nonneg _) hc_pos hc_le)
  have hrhs_le : ‖discreteInversePrimalRhs Ω Γ β Vh Gh ud fp‖ ≤ ‖ud‖ + β * ‖fp‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    calc ‖discreteInversePrimalRhs Ω Γ β Vh Gh ud fp y‖
        = ‖inversePrimalRhs Ω Γ hΓΩ hreg β ud fp (emb y)‖ := rfl
      _ ≤ ‖inversePrimalRhs Ω Γ hΓΩ hreg β ud fp‖ * ‖emb y‖ :=
          (inversePrimalRhs Ω Γ hΓΩ hreg β ud fp).le_opNorm (emb y)
      _ ≤ (‖ud‖ + β * ‖fp‖) * ‖y‖ := by
          rw [hemb_norm y]
          exact mul_le_mul_of_nonneg_right
            (norm_inversePrimalRhs_le Ω Γ hΓΩ hreg β ud fp) (norm_nonneg y)
  exact h1.trans (div_le_div_of_nonneg_right hrhs_le inverseUniformStabilityConst_pos.le)

private lemma discrete_inv_stab_test_algebra {R L : ℝ} (hR : 0 < R) :
    let den := R ^ 2 + L ^ 2
    (R ^ 2 / den) ^ 2 * L ^ 2 + (R ^ 2 / den - 1) ^ 2 * R ^ 2 =
      (Real.sqrt (L ^ 2 / den) * R) ^ 2 := by
  intro den
  have hden : 0 < den := add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg L)
  rw [mul_pow, Real.sq_sqrt (div_nonneg (sq_nonneg L) hden.le)]
  have hden_ne : den ≠ 0 := hden.ne'
  field_simp
  dsimp only [den]
  ring

private lemma discreteInverseSaddle_lower_of_trace_nonzero {d : ℕ}
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    (hreg : ∃ C, EllipticH2Regularity Ω C)
    (u₀ : H2ZeroTraceSpace Ω) (hrestr : wkp2RestrGammaL hΓΩ u₀.1 ≠ 0)
    (β : ℝ) [hβ : Fact (0 < β)] [Fact (0 < β⁻¹)] :
    let ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) :=
      wkp2RestrGammaL hΓΩ u₀.1
    let R₀ : ℝ := ‖ud‖
    let L₀ : ℝ := ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖
    let θ : ℝ := Real.sqrt (L₀ ^ 2 / (R₀ ^ 2 + L₀ ^ 2))
    let K : ℝ := max (‖wkp2RestrGammaL hΓΩ‖ * hreg.choose) 1
    ∃ (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
      (Gh : Submodule ℝ (ControlSpace Ω β))
      (Mh : Submodule ℝ (MultiplierSpace Ω β)),
      IsClosed (Vh : Set (WeightedH20Space Ω Γ hΓΩ hreg β)) ∧
      IsClosed (Gh : Set (ControlSpace Ω β)) ∧
      IsClosed (Mh : Set (MultiplierSpace Ω β)) ∧
      (∀ uf ∈ discreteKernel Ω Γ β Vh Gh Mh,
        (uf.1.1, uf.2.1) ∈ continuousKernel Ω Γ hΓΩ hreg β) ∧
      (∀ muh : Mh, ∃ gh : Gh, gh.1.toLp = muh.1.toLp) ∧
      ∃ (uh : Vh) (fh : Gh) (lamh : Mh),
        IsDiscreteInverseSaddleSolution Ω Γ β 1 Vh Gh Mh ud 0 uh fh lamh ∧
        β * ((1 - θ) * R₀ / K) ≤
          ‖WithLp.toLp 2 ((WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh), lamh)‖ := by
  intro ud R₀ L₀ θ K
  have hC_reg : EllipticH2Regularity Ω hreg.choose := hreg.choose_spec
  have hR0 : 0 < R₀ := norm_pos_iff.mpr hrestr
  have hden : 0 < R₀ ^ 2 + L₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hR0) (sq_nonneg L₀)
  have hθ_nonneg : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ_lt : θ < 1 := by
    have hratio : L₀ ^ 2 / (R₀ ^ 2 + L₀ ^ 2) < 1 :=
      (div_lt_one hden).mpr (lt_add_of_pos_left _ (sq_pos_of_pos hR0))
    exact (Real.sqrt_lt' one_pos).mpr (by simpa using hratio)
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  let u_span : WeightedH20Space Ω Γ hΓΩ hreg β := ⟨u₀⟩
  let g_span : ControlSpace Ω β := ⟨-TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1⟩
  let m_span : MultiplierSpace Ω β := ⟨-TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1⟩
  let Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β) := Submodule.span ℝ {u_span}
  let Gh : Submodule ℝ (ControlSpace Ω β) := Submodule.span ℝ {g_span}
  let Mh : Submodule ℝ (MultiplierSpace Ω β) := Submodule.span ℝ {m_span}
  have : FiniteDimensional ℝ Vh := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton u_span)
  have : FiniteDimensional ℝ Gh := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton g_span)
  have : FiniteDimensional ℝ Mh := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton m_span)
  have hVh : IsClosed (Vh : Set (WeightedH20Space Ω Γ hΓΩ hreg β)) :=
    Submodule.isClosed_of_finiteDimensional Vh
  have hGh : IsClosed (Gh : Set (ControlSpace Ω β)) :=
    Submodule.isClosed_of_finiteDimensional Gh
  have hMh : IsClosed (Mh : Set (MultiplierSpace Ω β)) :=
    Submodule.isClosed_of_finiteDimensional Mh
  have hctrl : ∀ gh : Gh, ∃ muh : Mh, muh.1.toLp = gh.1.toLp := fun gh ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp gh.2
    exact ⟨⟨c • m_span, Submodule.smul_mem Mh c (Submodule.subset_span (Set.mem_singleton m_span))⟩,
      by rw [← hc]; rfl⟩
  have hMG : ∀ muh : Mh, ∃ gh : Gh, gh.1.toLp = muh.1.toLp := fun muh ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp muh.2
    exact ⟨⟨c • g_span, Submodule.smul_mem Gh c (Submodule.subset_span (Set.mem_singleton g_span))⟩,
      by rw [← hc]; rfl⟩
  have hnegLap : ∀ vh : Vh, ∃ gh : Gh, gh.1.toLp = -WeightedH20Space.weakLaplacianL vh.1 :=
    fun vh ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp vh.2
    exact ⟨⟨c • g_span, Submodule.smul_mem Gh c (Submodule.subset_span (Set.mem_singleton g_span))⟩,
      by rw [← hc, map_smul, ← smul_neg]; rfl⟩
  have hZh : ∀ uf ∈ discreteKernel Ω Γ β Vh Gh Mh,
      (uf.1.1, uf.2.1) ∈ continuousKernel Ω Γ hΓΩ hreg β :=
    fun _ huf ↦
      discreteKernel_subset_continuousKernel_of_neg_laplacian_mem_control hnegLap hctrl huf
  obtain ⟨⟨uh, fh, lamh⟩, hsol, _⟩ :=
    existsUnique_discreteInverseSaddle β 1 hVh hGh hMh hZh hMG one_pos ud 0
  obtain ⟨cu, hcu⟩ := Submodule.mem_span_singleton.mp uh.2
  obtain ⟨cf, hcf⟩ := Submodule.mem_span_singleton.mp fh.2
  let m_res : Mh :=
    ⟨(cu - cf) • m_span,
      Submodule.smul_mem Mh (cu - cf) (Submodule.subset_span (Set.mem_singleton m_span))⟩
  have hm_res_lp : m_res.1.toLp = -WeightedH20Space.weakLaplacianL uh.1 - fh.1.toLp := by
    have hu_lp : -WeightedH20Space.weakLaplacianL uh.1 = cu • g_span.toLp := by
      rw [← hcu, map_smul, ← smul_neg]; rfl
    have hf_lp : fh.1.toLp = cf • g_span.toLp := by
      rw [← hcf]; rfl
    change ((cu - cf) • m_span).toLp = _
    rw [WeightedLpSpace.smul_toLp, hu_lp, hf_lp, sub_smul]
  have hlam_eq : lamh.1.toLp = -WeightedH20Space.weakLaplacianL uh.1 - fh.1.toLp := by
    have htest := hsol.2.2 (m_res - lamh)
    have hcoe : (m_res - lamh).1.toLp = m_res.1.toLp - lamh.1.toLp := rfl
    rw [hcoe, one_pow, div_one, one_mul, ← hm_res_lp, ← inner_sub_left,
      inner_self_eq_zero] at htest
    exact (sub_eq_zero.mp htest).symm.trans hm_res_lp
  let t : ℝ := R₀ ^ 2 / (R₀ ^ 2 + L₀ ^ 2)
  let v₀ : WeightedH20Space Ω Γ hΓΩ hreg β := t • u_span
  have hv0_mem : v₀ ∈ Vh :=
    Submodule.smul_mem Vh t (Submodule.subset_span (Set.mem_singleton u_span))
  let dv : Vh := ⟨v₀, hv0_mem⟩ - uh
  let dg : Gh := 0 - fh
  have hexp := inverseFunctional_expansion Ω Γ β 1 ud 0 uh.1 dv.1 fh.1 dg.1
  have hcross1 :
      ⟪WeightedH20Space.restrGammaL uh.1, WeightedH20Space.restrGammaL dv.1⟫_ℝ +
          1 ^ 2 * ⟪-WeightedH20Space.weakLaplacianL uh.1 - fh.1.toLp,
            -WeightedH20Space.weakLaplacianL dv.1⟫_ℝ -
          ⟪ud, WeightedH20Space.restrGammaL dv.1⟫_ℝ = 0 := by
    have h1 := hsol.1 dv
    rw [hlam_eq] at h1
    simpa using sub_eq_zero.mpr h1
  have hcross2 :
      (1 : ℝ) ^ 2 * ⟪-WeightedH20Space.weakLaplacianL uh.1, -dg.1.toLp⟫_ℝ +
          (β ^ 2 + 1 ^ 2) * ⟪fh.1.toLp, dg.1.toLp⟫_ℝ -
          β ^ 2 * ⟪(0 : Lp ℝ 2 _), dg.1.toLp⟫_ℝ = 0 := by
    have h2 := hsol.2.1 dg
    rw [hlam_eq, inner_sub_left, inner_neg_right, inner_neg_right] at h2
    simp only [one_pow, one_mul, inner_neg_right, inner_zero_left, mul_zero] at h2 ⊢
    linarith
  have hnonneg :
      0 ≤ (1 : ℝ) ^ 2 * ‖-WeightedH20Space.weakLaplacianL dv.1 - dg.1.toLp‖ ^ 2 +
        ‖WeightedH20Space.restrGammaL dv.1‖ ^ 2 + β ^ 2 * ‖dg.1.toLp‖ ^ 2 := by
    positivity
  have hsum_u : uh.1 + dv.1 = v₀ := by change uh.1 + (v₀ - uh.1) = v₀; exact add_sub_cancel _ _
  have hsum_f : fh.1 + dg.1 = 0 := by change fh.1 + (0 - fh.1) = 0; exact add_sub_cancel _ _
  have hle : inverseFunctional Ω Γ β 1 ud 0 uh.1 fh.1 ≤
      inverseFunctional Ω Γ β 1 ud 0 v₀ 0 := by
    rw [← hsum_u, ← hsum_f, hexp, hcross1, hcross2, add_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right hnonneg
  have hlap_v0 :
      WeightedH20Space.weakLaplacianL v₀ = t • TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1 := by
    change WeightedH20Space.weakLaplacianL (t • u_span) = _
    rw [map_smul]; rfl
  have hres_v0 : WeightedH20Space.restrGammaL v₀ = t • ud := by
    change WeightedH20Space.restrGammaL (t • u_span) = _
    rw [map_smul]; rfl
  have hval_v0 : inverseFunctional Ω Γ β 1 ud 0 v₀ 0 = (θ * R₀) ^ 2 := by
    rw [inverseFunctional_def, hlap_v0, hres_v0, WeightedLpSpace.zero_toLp, sub_zero,
      sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, one_pow, one_mul,
      norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg (sq_nonneg R₀) hden.le)]
    have hsub : t • ud - ud = (t - 1) • ud := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    exact discrete_inv_stab_test_algebra hR0
  have hres_sq : ‖WeightedH20Space.restrGammaL uh.1 - ud‖ ^ 2 ≤ (θ * R₀) ^ 2 := by
    have h1 : ‖WeightedH20Space.restrGammaL uh.1 - ud‖ ^ 2 ≤
        inverseFunctional Ω Γ β 1 ud 0 uh.1 fh.1 := by
      rw [inverseFunctional_def]
      have hn1 : 0 ≤ (1 : ℝ) ^ 2 * ‖-WeightedH20Space.weakLaplacianL uh.1 - fh.1.toLp‖ ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hn2 : 0 ≤ β ^ 2 * ‖fh.1.toLp - (0 : Lp ℝ 2 _)‖ ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      exact (le_add_of_nonneg_left hn1).trans (le_add_of_nonneg_right hn2)
    exact h1.trans (hle.trans_eq hval_v0)
  have hres_le : ‖WeightedH20Space.restrGammaL uh.1 - ud‖ ≤ θ * R₀ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hθ_nonneg hR0.le)).mp hres_sq
  have htri :
      R₀ ≤ ‖WeightedH20Space.restrGammaL uh.1‖ + ‖WeightedH20Space.restrGammaL uh.1 - ud‖ := by
    have heq : ud = WeightedH20Space.restrGammaL uh.1 + (ud - WeightedH20Space.restrGammaL uh.1) :=
      (add_sub_cancel _ _).symm
    have hadd :
        ‖ud‖ ≤ ‖WeightedH20Space.restrGammaL uh.1‖ + ‖ud - WeightedH20Space.restrGammaL uh.1‖ := by
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    rwa [norm_sub_rev] at hadd
  have hδ_le : (1 - θ) * R₀ ≤ ‖WeightedH20Space.restrGammaL uh.1‖ := by
    rw [sub_mul, one_mul, sub_le_iff_le_add]
    exact htri.trans (add_le_add le_rfl hres_le)
  have hrestr_bound :
      ‖WeightedH20Space.restrGammaL uh.1‖ ≤ K * ‖WeightedH20Space.weakLaplacianL uh.1‖ := by
    have hb1 : ‖WeightedH20Space.restrGammaL uh.1‖ ≤
        ‖wkp2RestrGammaL hΓΩ‖ * ‖(uh.1.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖ :=
      (wkp2RestrGammaL hΓΩ).le_opNorm _
    have hb2 : ‖(uh.1.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖ ≤
        hreg.choose *
          ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 (uh.1.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖ :=
      hC_reg.2 uh.1.toH2ZeroTrace
    have hlap_eq :
        TauCeti.PDE.wkpWeakLaplacianL Ω 2 (uh.1.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2) =
          WeightedH20Space.weakLaplacianL uh.1 := rfl
    rw [hlap_eq] at hb2
    have hb3 : ‖wkp2RestrGammaL hΓΩ‖ * ‖(uh.1.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖ ≤
        (‖wkp2RestrGammaL hΓΩ‖ * hreg.choose) * ‖WeightedH20Space.weakLaplacianL uh.1‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
    have hb4 : (‖wkp2RestrGammaL hΓΩ‖ * hreg.choose) * ‖WeightedH20Space.weakLaplacianL uh.1‖ ≤
        K * ‖WeightedH20Space.weakLaplacianL uh.1‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact hb1.trans (hb3.trans hb4)
  have hlap_low : (1 - θ) * R₀ / K ≤ ‖WeightedH20Space.weakLaplacianL uh.1‖ :=
    (div_le_iff₀' hK).mpr (hδ_le.trans hrestr_bound)
  have hu_low : β * ((1 - θ) * R₀ / K) ≤ ‖uh‖ := by
    have hsq : (β * ‖WeightedH20Space.weakLaplacianL uh.1‖) ^ 2 ≤ ‖uh.1‖ ^ 2 := by
      rw [WeightedH20Space.norm_sq_eq, mul_pow]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hu1 : β * ‖WeightedH20Space.weakLaplacianL uh.1‖ ≤ ‖uh‖ :=
      (sq_le_sq₀ (mul_nonneg hβ.out.le (norm_nonneg _)) (norm_nonneg _)).mp hsq
    exact (mul_le_mul_of_nonneg_left hlap_low hβ.out.le).trans hu1
  have hz_low : ‖uh‖ ≤ ‖WithLp.toLp 2
      ((WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh), lamh)‖ := by
    have h1 : ‖uh‖ ^ 2 ≤ ‖(WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh)‖ ^ 2 := by
      have hp := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (uh, fh))
      change ‖(WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh)‖ ^ 2 =
        ‖uh‖ ^ 2 + ‖fh‖ ^ 2 at hp
      rw [hp]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h2 : ‖(WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh)‖ ^ 2 ≤ ‖WithLp.toLp 2
        ((WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh), lamh)‖ ^ 2 := by
      have hp := WithLp.prod_norm_sq_eq_of_L2
        (WithLp.toLp 2 ((WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh), lamh))
      change ‖WithLp.toLp 2
          ((WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh), lamh)‖ ^ 2 =
        ‖(WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh)‖ ^ 2 + ‖lamh‖ ^ 2 at hp
      rw [hp]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2)
  exact ⟨Vh, Gh, Mh, hVh, hGh, hMh, hZh, hMG, uh, fh, lamh, hsol, hu_low.trans hz_low⟩

/-- **Failure of discrete parameter-uniform stability under `1 / γ < β`** (`main.tex`,
lines 243, 263, 287–288): given any `u₀ ∈ H₀²(Ω)` with `u₀|_Γ ≠ 0`, the conforming 1D Galerkin
subspaces `V_h = span {u₀}`, `G_h = span {-Δ_w u₀}`, `M_h = span {-Δ_w u₀}` satisfy `Z_h ⊂ Z`
and `M_h ⊆ G_h`, yet for any constant `M` there exists `β > 1 = 1 / γ` whose discrete solution
violates `‖((u_h, f_h), λ_h)‖ ≤ M * (‖u_d‖ + β * ‖f_p‖)`. -/
theorem not_discreteUniformStability_of_inv_gamma_lt_beta {d : ℕ}
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    (hreg : ∃ C, EllipticH2Regularity Ω C)
    (u₀ : H2ZeroTraceSpace Ω) (hrestr : wkp2RestrGammaL hΓΩ u₀.1 ≠ 0) (M : ℝ) :
    let ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) :=
      wkp2RestrGammaL hΓΩ u₀.1
    let fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := 0
    ∃ (β : ℝ) (_hβ : Fact (0 < β)) (_hβinv : Fact (0 < β⁻¹)), (1 : ℝ) / 1 < β ∧
      ∃ (Vh : Submodule ℝ (WeightedH20Space Ω Γ hΓΩ hreg β))
        (Gh : Submodule ℝ (ControlSpace Ω β))
        (Mh : Submodule ℝ (MultiplierSpace Ω β)),
        IsClosed (Vh : Set (WeightedH20Space Ω Γ hΓΩ hreg β)) ∧
        IsClosed (Gh : Set (ControlSpace Ω β)) ∧
        IsClosed (Mh : Set (MultiplierSpace Ω β)) ∧
        (∀ uf ∈ discreteKernel Ω Γ β Vh Gh Mh,
          (uf.1.1, uf.2.1) ∈ continuousKernel Ω Γ hΓΩ hreg β) ∧
        (∀ muh : Mh, ∃ gh : Gh, gh.1.toLp = muh.1.toLp) ∧
        ∃ (uh : Vh) (fh : Gh) (lamh : Mh),
          IsDiscreteInverseSaddleSolution Ω Γ β 1 Vh Gh Mh ud fp uh fh lamh ∧
          M * (‖ud‖ + β * ‖fp‖) <
            ‖WithLp.toLp 2 ((WithLp.toLp 2 (uh, fh) : DiscreteInversePrimalSpace Vh Gh), lamh)‖ :=
  by
  intro ud fp
  let R₀ : ℝ := ‖ud‖
  have hR0 : 0 < R₀ := norm_pos_iff.mpr hrestr
  let L₀ : ℝ := ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖
  let den : ℝ := R₀ ^ 2 + L₀ ^ 2
  have hden : 0 < den := add_pos_of_pos_of_nonneg (sq_pos_of_pos hR0) (sq_nonneg L₀)
  let θ : ℝ := Real.sqrt (L₀ ^ 2 / den)
  have hθ_lt : θ < 1 := by
    have hratio : L₀ ^ 2 / den < 1 :=
      (div_lt_one hden).mpr (lt_add_of_pos_left _ (sq_pos_of_pos hR0))
    exact (Real.sqrt_lt' one_pos).mpr (by simpa using hratio)
  let δ : ℝ := (1 - θ) * R₀
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hθ_lt) hR0
  let K : ℝ := max (‖wkp2RestrGammaL hΓΩ‖ * hreg.choose) 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  let β : ℝ := max 2 ((max M 0 + 1) * R₀ * K / δ)
  have hβ2 : 2 ≤ β := le_max_left _ _
  have hβ : 0 < β := by linarith
  have hinv : (1 : ℝ) / 1 < β := by linarith
  have : Fact (0 < β) := ⟨hβ⟩
  have : Fact (0 < β⁻¹) := ⟨inv_pos.mpr hβ⟩
  obtain ⟨Vh, Gh, Mh, hVh, hGh, hMh, hZh, hMG, uh, fh, lamh, hsol, hlow⟩ :=
    discreteInverseSaddle_lower_of_trace_nonzero hreg u₀ hrestr β
  have hβ_bound : (max M 0 + 1) * R₀ * K / δ ≤ β := le_max_right _ _
  have hmain : (max M 0 + 1) * R₀ ≤ β * (δ / K) := by
    have h1 := (div_le_iff₀ hδ).mp hβ_bound
    calc (max M 0 + 1) * R₀
        = ((max M 0 + 1) * R₀ * K) / K := by field_simp
      _ ≤ (β * δ) / K := div_le_div_of_nonneg_right h1 hK.le
      _ = β * (δ / K) := by ring
  have hfp_zero : ‖fp‖ = 0 := norm_zero
  refine ⟨β, ‹Fact (0 < β)›, ‹Fact (0 < β⁻¹)›, hinv, Vh, Gh, Mh, hVh, hGh, hMh, hZh, hMG,
    uh, fh, lamh, hsol, ?_⟩
  rw [hfp_zero, mul_zero, add_zero]
  have hMR : M * R₀ ≤ max M 0 * R₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le
  have hMR_lt : max M 0 * R₀ < (max M 0 + 1) * R₀ := by nlinarith [hR0]
  exact (hMR.trans_lt hMR_lt).trans_le (hmain.trans hlow)

end DiscreteWellPosedness

/-! ### 3. Discrete `3 × 3` Block System and Schur Complement -/

section DiscreteBlockSystem

/-- Invertibility of the determinant of a real symmetric positive definite matrix
`M : Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_det_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    IsUnit M.det := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofInjectiveEndo M.mulVecLin hM.mulVec_injective
  let N : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  refine Matrix.isUnit_det_of_left_inverse (B := N) ?_
  ext i j
  have h1 : N *ᵥ (M *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [LinearMap.toMatrix'_mulVec]
    exact e.symm_apply_apply (Pi.single j 1)
  have h2 := congrFun h1 i
  simpa [N, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
    eq_comm] using h2

/-- Discrete `3 × 3` block saddle-point system (`main.tex`, lines 305–317):
1. `M_Γ u + Aᵀ λ = u_d`,
2. `β² M f + M λ = f_p`,
3. `A u + M f - γ⁻² M λ = 0`. -/
def IsDiscreteBlockSaddleSolution {n_u n_g : ℕ}
    (M_Γ : Matrix (Fin n_u) (Fin n_u) ℝ)
    (A : Matrix (Fin n_g) (Fin n_u) ℝ)
    (M : Matrix (Fin n_g) (Fin n_g) ℝ)
    (β γ : ℝ) (ud : Fin n_u → ℝ) (fp : Fin n_g → ℝ)
    (u : Fin n_u → ℝ) (f lam : Fin n_g → ℝ) : Prop :=
  (M_Γ *ᵥ u + Aᵀ *ᵥ lam = ud) ∧
  ((β ^ 2) • (M *ᵥ f) + M *ᵥ lam = fp) ∧
  (A *ᵥ u + M *ᵥ f - (1 / γ ^ 2) • (M *ᵥ lam) = 0)

/-- Schur-complement `2 × 2` reduced block system (Eq. (15), `main.tex`, lines 322–335):
1. `(M_Γ + γ² Aᵀ M⁻¹ A) u + γ² Aᵀ f = u_d`,
2. `γ² A u + (β² + γ²) M f = f_p`. -/
def IsDiscreteSchurSystem {n_u n_g : ℕ}
    (M_Γ : Matrix (Fin n_u) (Fin n_u) ℝ)
    (A : Matrix (Fin n_g) (Fin n_u) ℝ)
    (M : Matrix (Fin n_g) (Fin n_g) ℝ)
    (β γ : ℝ) (ud : Fin n_u → ℝ) (fp : Fin n_g → ℝ)
    (u : Fin n_u → ℝ) (f : Fin n_g → ℝ) : Prop :=
  ((M_Γ + (γ ^ 2) • (Aᵀ * M⁻¹ * A)) *ᵥ u + ((γ ^ 2) • Aᵀ) *ᵥ f = ud) ∧
  (((γ ^ 2) • A) *ᵥ u + (((β ^ 2 + γ ^ 2) • M)) *ᵥ f = fp)

/-- **Elimination of `λ` from the `3 × 3` discrete saddle-point system yields Eq. (15)**
(`main.tex`, lines 321–335): for positive definite mass matrix `M` and `γ ≠ 0`, `(u, f)` admits a
multiplier `λ` solving `IsDiscreteBlockSaddleSolution` if and only if `(u, f)` solves
`IsDiscreteSchurSystem`, with `λ = γ² (M⁻¹ A u + f)`. -/
theorem exists_isDiscreteBlockSaddleSolution_iff_schur {n_u n_g : ℕ}
    {M_Γ : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A : Matrix (Fin n_g) (Fin n_u) ℝ}
    {M : Matrix (Fin n_g) (Fin n_g) ℝ}
    (hM : M.PosDef) {β γ : ℝ} (hγ : γ ≠ 0)
    (ud : Fin n_u → ℝ) (fp : Fin n_g → ℝ)
    (u : Fin n_u → ℝ) (f : Fin n_g → ℝ) :
    (∃ lam : Fin n_g → ℝ, IsDiscreteBlockSaddleSolution M_Γ A M β γ ud fp u f lam) ↔
      IsDiscreteSchurSystem M_Γ A M β γ ud fp u f := by
  have hunit : IsUnit M.det := isUnit_det_of_posDef hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  constructor
  · rintro ⟨lam, h1, h2, h3⟩
    have hMlam : M *ᵥ lam = (γ ^ 2) • (A *ᵥ u + M *ᵥ f) := by
      have h3' : (1 / γ ^ 2) • (M *ᵥ lam) = A *ᵥ u + M *ᵥ f := (sub_eq_zero.mp h3).symm
      calc M *ᵥ lam = (γ ^ 2 * (1 / γ ^ 2)) • (M *ᵥ lam) := by
            have : γ ^ 2 * (1 / γ ^ 2) = 1 := by field_simp
            rw [this, one_smul]
        _ = (γ ^ 2) • ((1 / γ ^ 2) • (M *ᵥ lam)) := mul_smul _ _ _
        _ = (γ ^ 2) • (A *ᵥ u + M *ᵥ f) := by rw [h3']
    have hlam : lam = (γ ^ 2) • (M⁻¹ *ᵥ (A *ᵥ u) + f) := by
      calc lam = (1 : Matrix (Fin n_g) (Fin n_g) ℝ) *ᵥ lam := (Matrix.one_mulVec lam).symm
        _ = (M⁻¹ * M) *ᵥ lam := by rw [Matrix.nonsing_inv_mul M hunit]
        _ = M⁻¹ *ᵥ (M *ᵥ lam) := (Matrix.mulVec_mulVec lam M⁻¹ M).symm
        _ = M⁻¹ *ᵥ ((γ ^ 2) • (A *ᵥ u + M *ᵥ f)) := by rw [hMlam]
        _ = (γ ^ 2) • (M⁻¹ *ᵥ (A *ᵥ u + M *ᵥ f)) := Matrix.mulVec_smul M⁻¹ _ _
        _ = (γ ^ 2) • (M⁻¹ *ᵥ (A *ᵥ u) + M⁻¹ *ᵥ (M *ᵥ f)) := by rw [Matrix.mulVec_add]
        _ = (γ ^ 2) • (M⁻¹ *ᵥ (A *ᵥ u) + f) := by
            rw [Matrix.mulVec_mulVec f M⁻¹ M, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      have hsub : Aᵀ *ᵥ lam = (γ ^ 2) • (Aᵀ *ᵥ (M⁻¹ *ᵥ (A *ᵥ u))) + (γ ^ 2) • (Aᵀ *ᵥ f) := by
        rw [hlam, Matrix.mulVec_smul, Matrix.mulVec_add, smul_add]
      rw [hsub] at h1
      calc M_Γ *ᵥ u + (γ ^ 2) • (Aᵀ *ᵥ (M⁻¹ *ᵥ (A *ᵥ u))) + (γ ^ 2) • (Aᵀ *ᵥ f)
          = M_Γ *ᵥ u + ((γ ^ 2) • (Aᵀ *ᵥ (M⁻¹ *ᵥ (A *ᵥ u))) + (γ ^ 2) • (Aᵀ *ᵥ f)) := by
              rw [add_assoc]
        _ = ud := h1
    · rw [Matrix.smul_mulVec, Matrix.smul_mulVec]
      rw [hMlam, smul_add] at h2
      ext i
      have hi := congrFun h2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
  · rintro ⟨hS1, hS2⟩
    refine ⟨(γ ^ 2) • (M⁻¹ *ᵥ (A *ᵥ u) + f), ?_, ?_, ?_⟩
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec] at hS1
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, smul_add]
      calc M_Γ *ᵥ u + ((γ ^ 2) • (Aᵀ *ᵥ (M⁻¹ *ᵥ (A *ᵥ u))) + (γ ^ 2) • (Aᵀ *ᵥ f))
          = M_Γ *ᵥ u + (γ ^ 2) • (Aᵀ *ᵥ (M⁻¹ *ᵥ (A *ᵥ u))) + (γ ^ 2) • (Aᵀ *ᵥ f) := by
              rw [add_assoc]
        _ = ud := hS1
    · rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at hS2
      have hMlam : M *ᵥ ((γ ^ 2) • (M⁻¹ *ᵥ (A *ᵥ u) + f)) = (γ ^ 2) • (A *ᵥ u + M *ᵥ f) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
      rw [hMlam, smul_add]
      ext i
      have hi := congrFun hS2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    · have hMlam : M *ᵥ ((γ ^ 2) • (M⁻¹ *ᵥ (A *ᵥ u) + f)) = (γ ^ 2) • (A *ᵥ u + M *ᵥ f) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
      rw [hMlam, ← mul_smul]
      have : (1 / γ ^ 2) * γ ^ 2 = 1 := by field_simp
      rw [this, one_smul, sub_self]

end DiscreteBlockSystem

/-! ### 4. Discrete `A^T M⁻¹ A = Δ²` Identity (`main.tex`, lines 341–349) -/

section DiscreteLaplacianIdentity

variable {d m : ℕ}

/-- Galerkin mass matrix `M_{ij} = ⟪φ i, φ j⟫_{L²(Ω)}` for a discrete basis `φ` in `L²(Ω)`. -/
def galerkinMassMatrix {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ

/-- Galerkin stiffness vector `(A u)_i = ⟪-Δ_w u, φ i⟫_{L²(Ω)}` for `u ∈ V_β`. -/
def galerkinStiffnessVec {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β : ℝ} [Fact (0 < β)]
    (φ : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) : Fin m → ℝ :=
  fun i ↦ ⟪-WeightedH20Space.weakLaplacianL u, φ i⟫_ℝ

private lemma dotProduct_galerkinMassMatrix_mulVec
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : Fin m → ℝ) :
    dotProduct w (galerkinMassMatrix φ *ᵥ w) =
      ‖∑ i : Fin m, w i • φ i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    dotProduct, Matrix.mulVec, galerkinMassMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_galerkinStiffnessVec
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β : ℝ} [Fact (0 < β)]
    (φ : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (w : Fin m → ℝ) :
    dotProduct (galerkinStiffnessVec φ u) w =
      ⟪-WeightedH20Space.weakLaplacianL u, ∑ i : Fin m, w i • φ i⟫_ℝ := by
  rw [inner_sum]
  simp only [dotProduct, galerkinStiffnessVec, inner_smul_right, mul_comm]

/-- Positive definiteness of the Galerkin mass matrix `galerkinMassMatrix φ` whenever the
basis functions `φ : Fin m → L²(Ω)` are linearly independent. -/
theorem galerkinMassMatrix_posDef {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {φ : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hli : LinearIndependent ℝ φ) :
    (galerkinMassMatrix φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
  · ext i j
    simp [galerkinMassMatrix, real_inner_comm]
  · simp only [star_trivial, dotProduct_galerkinMassMatrix_mulVec]
    refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hzero ↦ hw ?_)
    have hcomb := (Fintype.linearIndependent_iff.mp hli) w hzero
    exact funext hcomb

/-- **Rayleigh quotient upper bound** (`main.tex`, line 344): for every discrete coefficient
vector `w : Fin m → ℝ`,
`((A u) · w)² ≤ (w · M w) ‖Δ_w u‖_{L²(Ω)}²`. -/
theorem galerkin_rayleigh_upper_bound
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β : ℝ} [Fact (0 < β)]
    (φ : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (w : Fin m → ℝ) :
    (dotProduct (galerkinStiffnessVec φ u) w) ^ 2 ≤
      dotProduct w (galerkinMassMatrix φ *ᵥ w) *
        ‖WeightedH20Space.weakLaplacianL u‖ ^ 2 := by
  rw [dotProduct_galerkinStiffnessVec, dotProduct_galerkinMassMatrix_mulVec]
  set ψ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := ∑ i : Fin m, w i • φ i
  have hcs : |⟪-WeightedH20Space.weakLaplacianL u, ψ⟫_ℝ| ≤
      ‖WeightedH20Space.weakLaplacianL u‖ * ‖ψ‖ := by
    simpa only [norm_neg] using abs_real_inner_le_norm (-WeightedH20Space.weakLaplacianL u) ψ
  have hsq : |⟪-WeightedH20Space.weakLaplacianL u, ψ⟫_ℝ| ^ 2 ≤
      (‖WeightedH20Space.weakLaplacianL u‖ * ‖ψ‖) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hcs
  rw [sq_abs] at hsq
  calc ⟪-WeightedH20Space.weakLaplacianL u, ψ⟫_ℝ ^ 2
      ≤ (‖WeightedH20Space.weakLaplacianL u‖ * ‖ψ‖) ^ 2 := hsq
    _ = ‖ψ‖ ^ 2 * ‖WeightedH20Space.weakLaplacianL u‖ ^ 2 := by ring

/-- **Discrete `A^T M⁻¹ A = Δ²` identity under `-Δ V_{β,h} ⊂ G_{β,h}`** (`main.tex`,
lines 341–349): when `-Δ_w u` lies in the discrete control space `span(φ)`, the Schur-complement
quadratic form equals `‖Δ_w u‖_{L²(Ω)}²` identically:
`dotProduct (A u) (M⁻¹ (A u)) = ‖Δ_w u‖_{L²(Ω)}²`. -/
theorem galerkin_schur_laplacian_sq_eq
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β : ℝ} [Fact (0 < β)]
    {φ : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hli : LinearIndependent ℝ φ)
    {u : WeightedH20Space Ω Γ hΓΩ hreg β}
    (hmem : -WeightedH20Space.weakLaplacianL u ∈ Submodule.span ℝ (Set.range φ)) :
    dotProduct (galerkinStiffnessVec φ u)
        ((galerkinMassMatrix φ)⁻¹ *ᵥ galerkinStiffnessVec φ u) =
      ‖WeightedH20Space.weakLaplacianL u‖ ^ 2 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hA_eq : galerkinStiffnessVec φ u = galerkinMassMatrix φ *ᵥ c := by
    ext i
    simp only [galerkinStiffnessVec, Matrix.mulVec, galerkinMassMatrix, Matrix.of_apply, dotProduct]
    rw [← hc, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (φ j) (φ i)]
    ring
  have hunit : IsUnit (galerkinMassMatrix φ).det :=
    isUnit_det_of_posDef (galerkinMassMatrix_posDef hli)
  have hinvA : (galerkinMassMatrix φ)⁻¹ *ᵥ galerkinStiffnessVec φ u = c := by
    rw [hA_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [hinvA, dotProduct_galerkinStiffnessVec, hc, real_inner_self_eq_norm_sq, norm_neg]

end DiscreteLaplacianIdentity

end Papers.arxiv_2312_03496

end
