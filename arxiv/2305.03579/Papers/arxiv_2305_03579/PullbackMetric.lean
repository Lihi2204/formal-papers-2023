module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radek Suchánek, Stanislav Hronek,
   "Pseudo-Riemannian and Hessian Geometry Related to Monge-Amp\`ere Structures",
   arXiv:2305.03579, https://arxiv.org/abs/2305.03579, DOI:
   https://doi.org/10.5817/AM2022-5-329. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2305_03579.DarbouxMetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Section Pullback Metric, Hessian Deformations, and Pfaffian Eigenvalues

Formalizes the pullback $(\mathrm{d}f)^* g_\alpha$ of the Lychagin-Rubtsov symmetric bilinear form
along a differential section $\mathrm{d}f \colon \mathbb{R}^2 \to T^* \mathbb{R}^2$ in Sections
3.1, 3.2.2, and 3.2.3 of `main.tex` (`arXiv:2305.03579`): the
coordinate $2 \times 2$ matrix $G^*_\alpha$, its determinant and non-degeneracy criterion, smooth
packaging as a `TauCeti.Manifold.ContMDiffNondegenerateMetric` on open subsets of $\mathbb{R}^2$,
concrete smooth witnesses realizing all four degeneracy/non-degeneracy regimes of the pair
$(g_\alpha, (\mathrm{d}f)^* g_\alpha)$, additive deformations of Hessian structures for
$D = \tfrac{1}{2}$, simplification of $\det G^*_\alpha = 4\,\mathrm{Pf}(\alpha)$ along solutions of
the Monge-Ampère equation $(\mathrm{d}f)^* \alpha = 0$, the characteristic polynomial and exact
eigenvalues of $G^*_\alpha$, and the 2D Laplace equation remark. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_03579.pullbackLRMatrix`,
  `Papers.arxiv_2305_03579.pullbackLRMatrix_isSymm`,
  `Papers.arxiv_2305_03579.pullbackLRBilin_maTwoForm_e2Basis`,
  `Papers.arxiv_2305_03579.pullbackLRBilin_maTwoForm_apply`,
  `Papers.arxiv_2305_03579.det_pullbackLRMatrix`,
  `Papers.arxiv_2305_03579.pullbackLRBilinForm_maTwoForm_nondegenerate_iff`: the $2 \times 2$
  matrix $G^*_\alpha$, agreement with `pullbackLRBilin`, coordinate formula, determinant, and
  algebraic non-degeneracy criterion.
- `Papers.arxiv_2305_03579.contMDiff_pullbackLRBilin_maTwoForm`,
  `Papers.arxiv_2305_03579.pullbackLRMetric`,
  `Papers.arxiv_2305_03579.exists_all_four_pullback_degeneracy_regimes`: smooth metric packaging
  on open subsets $V \subseteq \mathbb{R}^2$ where $\det G^*_\alpha \neq 0$, and smooth witnesses
  for all four degeneracy combinations of $(g_\alpha, (\mathrm{d}f)^* g_\alpha)$.
- `Papers.arxiv_2305_03579.halfMap`,
  `Papers.arxiv_2305_03579.pullbackLRMatrix_halfD`,
  `Papers.arxiv_2305_03579.hessianMatrix2D_add`,
  `Papers.arxiv_2305_03579.hessianMatrix2D_smul`,
  `Papers.arxiv_2305_03579.hessianDeformA`,
  `Papers.arxiv_2305_03579.hessianDeformB`,
  `Papers.arxiv_2305_03579.hessianDeformC`,
  `Papers.arxiv_2305_03579.pullbackLRMatrix_hessianDeform_eq`,
  `Papers.arxiv_2305_03579.pullbackLRBilin_hessianDeform_eq`: deformations of the Hessian
  structure $G^*_\alpha = \mathrm{Hess}(f) + \varepsilon\,\mathrm{Hess}(g) =
  \mathrm{Hess}(f + \varepsilon g)$.
- `Papers.arxiv_2305_03579.det_pullbackLRMatrix_eq_of_satisfiesMA`,
  `Papers.arxiv_2305_03579.det_pullbackLRMatrix_of_satisfiesMA`,
  `Papers.arxiv_2305_03579.pullbackLRBilinForm_nondegenerate_iff_pfaffian_ne_zero`,
  `Papers.arxiv_2305_03579.pullbackLR_nondegenerate_iff_isNonDegenerateMA_of_fiberIndep`,
  `Papers.arxiv_2305_03579.eval_charpoly_pullbackLRMatrix_of_satisfiesMA`,
  `Papers.arxiv_2305_03579.pullbackHalfTrace`,
  `Papers.arxiv_2305_03579.pullbackReducedDiscr`,
  `Papers.arxiv_2305_03579.pullbackReducedDiscr_eq_add_sq_of_satisfiesMA`,
  `Papers.arxiv_2305_03579.hasEigenvalue_pullbackLRMatrix_iff_of_satisfiesMA`,
  `Papers.arxiv_2305_03579.satisfiesMongeAmpereEq_laplace_iff`: Pfaffian determinant identity,
  non-degeneracy equivalences, characteristic polynomial, sum-of-squares discriminant, exact
  eigenvalues, counterexamples, and Laplace equation characterization.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`):
  - Section 3.1: `pullbackLRMatrix`,
    `pullbackLRBilin_maTwoForm_e2Basis`, `det_pullbackLRMatrix`,
    `pullbackLRBilinForm_maTwoForm_nondegenerate_iff`, `pullbackLRMetric`,
    `pullback_regime_both_nondegenerate`, `pullback_regime_ambient_nondeg_pullback_deg`,
    `pullback_regime_ambient_deg_pullback_nondeg`, `pullback_regime_both_degenerate`,
    `exists_all_four_pullback_degeneracy_regimes`.
  - Section 3.2.2 (`\subsubsection{Deformations of the Hessian structure}`): `halfMap`,
    `pullbackLRMatrix_halfD`, `hessianMatrix2D_add`, `hessianMatrix2D_smul`, `hessianDeformA`,
    `hessianDeformB`, `hessianDeformC`, `hessianDeform_matrix_eq`,
    `pullbackLRMatrix_hessianDeform_eq`, `pullbackLRBilin_hessianDeform_eq`.
  - Section 3.2.3 (`\subsubsection{Pfaffian and non-degeneracy}`):
    `det_pullbackLRMatrix_eq_of_satisfiesMA`, `det_pullbackLRMatrix_of_satisfiesMA`,
    `pullbackLRBilinForm_nondegenerate_iff_pfaffian_ne_zero`,
    `pullbackLR_nondegenerate_iff_isNonDegenerateMA_of_fiberIndep`,
    `eval_charpoly_pullbackLRMatrix_of_satisfiesMA`, `pullbackHalfTrace`, `pullbackReducedDiscr`,
    `pullbackReducedDiscr_eq_add_sq_of_satisfiesMA`,
    `hasEigenvalue_pullbackLRMatrix_iff_of_satisfiesMA`,
    `two_mul_D_mul_laplacian_eq_zero_iff`, `satisfiesMongeAmpereEq_laplace_iff`.

## Formalization Notes

In Section 3.2.3, the proposition on Pfaffian non-degeneracy and eigenvalues contains two statement
discrepancies relative to its proof:
1. Because $\det G^*_\alpha(x) = 4\,\mathrm{Pf}(\alpha)(\mathrm{d}f(x))$ evaluates the Pfaffian
   along the section image $\mathrm{d}f(M) \subseteq T^* M$, non-degeneracy of
   $(\mathrm{d}f)^* g_\alpha$ on $M$ holds iff $\mathrm{Pf}(\alpha) \circ \mathrm{d}f \neq 0$ on
   $M$ (`pullbackLRBilinForm_nondegenerate_iff_pfaffian_ne_zero`), which is equivalent to global
   non-degeneracy $\mathrm{Pf}(\alpha) \neq 0$ on all of $T^* M$ when the coefficients are
   fiber-independent (`pullbackLR_nondegenerate_iff_isNonDegenerateMA_of_fiberIndep`), whereas for
   fiber-dependent $A = 1 - p$, $C = 1$, $B = D = E = 0$, $f = 0$ the pullback metric is globally
   non-degenerate on $\mathbb{R}^2$ while $\mathrm{Pf}(\alpha)$ vanishes on the plane $p = 1$
   (`erratum4a_pullback_nondegenerate_not_isNonDegenerateMA`).
2. Solving the characteristic equation `\label{eq: equation for the eqigenvalues}`
   ($\lambda^2 - 2 T \lambda + 4\,\mathrm{Pf}(\alpha) = 0$ where
   $T = C + A + D(f_{xx} + f_{yy})$) by the quadratic formula gives eigenvalues
   $T \pm \sqrt{T^2 - 4\,\mathrm{Pf}(\alpha)}$
   (`hasEigenvalue_pullbackLRMatrix_iff_of_satisfiesMA`), with non-negative reduced discriminant
   $T^2 - 4\,\mathrm{Pf}(\alpha) = (C - A + D(f_{xx} - f_{yy}))^2 + (-2B + 2D f_{xy})^2 \ge 0$,
   rather than the printed `\label{eq: eigenvalues for the special pullback metric}` formula
   $T \pm 2\sqrt{\mathrm{Pf}(\alpha)}$ (for $A = C = 1$, $B = D = E = 0$, $f = 0$, the unique
   eigenvalue of $G^*_\alpha = 2 I_2$ is $2$, whereas $T \pm 2\sqrt{\mathrm{Pf}(\alpha)}$ yields
   $4$ and $0$; see `erratum4b_printed_eigenvalue_formula_counterexample`).
-/

public section

open Bundle Manifold TopologicalSpace
open scoped Bundle ContDiff Manifold

namespace Papers.arxiv_2305_03579

noncomputable section

/-! ### 1. General Coordinate Pullback Matrix, Determinant, and Smooth Metric -/

/-- Coordinate `2 × 2` matrix `G^*_α` of the pullback Lychagin–Rubtsov bilinear form `(df)^* g_α`
on `E2`: `![![2 C(df(x)), -2 B(df(x))], ![-2 B(df(x)), 2 A(df(x))]] + 2 D(df(x)) • Hess(f)(x)`. -/
def pullbackLRMatrix
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * C (dfSection f x), -2 * B (dfSection f x)],
    ![-2 * B (dfSection f x), 2 * A (dfSection f x)]] +
    (2 * D (dfSection f x)) • hessianMatrix2D f x

/-- Definitional unfolding of `pullbackLRMatrix`. -/
theorem pullbackLRMatrix_def
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    pullbackLRMatrix A B C D f x =
      Matrix.of ![![2 * C (dfSection f x), -2 * B (dfSection f x)],
        ![-2 * B (dfSection f x), 2 * A (dfSection f x)]] +
        (2 * D (dfSection f x)) • hessianMatrix2D f x := by rfl

/-- Explicit `2 × 2` entry representation of `pullbackLRMatrix` in `(x, y)` coordinates. -/
theorem pullbackLRMatrix_eq_of
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    pullbackLRMatrix A B C D f x =
      Matrix.of ![
        ![2 * C (dfSection f x) + 2 * D (dfSection f x) * partialXX f x,
          -2 * B (dfSection f x) + 2 * D (dfSection f x) * partialXY f x],
        ![-2 * B (dfSection f x) + 2 * D (dfSection f x) * partialXY f x,
          2 * A (dfSection f x) + 2 * D (dfSection f x) * partialYY f x]] := by
  rw [pullbackLRMatrix_def, hessianMatrix2D_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The pullback Lychagin–Rubtsov matrix `G^*_α` is symmetric. -/
theorem pullbackLRMatrix_isSymm
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    (pullbackLRMatrix A B C D f x).IsSymm := by
  rw [pullbackLRMatrix_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem const_cot_apply (c : ℝ) (z : CotangentE2) :
    (ContMDiffMap.const c :
      C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) z = c :=
  rfl

private theorem e2_eq_smul_basis' (u : E2) :
    u = u.ofLp 0 • e2Basis 0 + u.ofLp 1 • e2Basis 1 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp

private theorem sndFDeriv_apply_e2Basis_zero (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x u : E2) :
    fderiv ℝ (fderiv ℝ f) x u (e2Basis 0) =
      u.ofLp 0 * partialXX f x + u.ofLp 1 * partialXY f x := by
  conv_lhs => rw [e2_eq_smul_basis' u]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← fderiv_apply_fderiv_eq]
  rw [← partialXX_def, ← partialXY_def]

private theorem sndFDeriv_apply_e2Basis_one (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x u : E2) :
    fderiv ℝ (fderiv ℝ f) x u (e2Basis 1) =
      u.ofLp 0 * partialXY f x + u.ofLp 1 * partialYY f x := by
  conv_lhs => rw [e2_eq_smul_basis' u]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← fderiv_apply_fderiv_eq]
  rw [← partialYX_def, ← partialYY_def, partialXY_eq_partialYX]

/-- Explicit coordinate expansion of `pullbackLRBilin` for `maTwoForm A B C D E` on arbitrary
tangent vectors `u, v : TangentSpace 𝓘(ℝ, E2) x` (independent of `E`). -/
theorem pullbackLRBilin_maTwoForm_apply
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) (u v : TangentSpace 𝓘(ℝ, E2) x) :
    pullbackLRBilin finrank_e2 (maTwoForm A B C D E) volXY f x u v =
      (2 * C (dfSection f x) + 2 * D (dfSection f x) * partialXX f x) *
          ((u : E2).ofLp 0 * (v : E2).ofLp 0) +
        (-2 * B (dfSection f x) + 2 * D (dfSection f x) * partialXY f x) *
          ((u : E2).ofLp 0 * (v : E2).ofLp 1 + (u : E2).ofLp 1 * (v : E2).ofLp 0) +
        (2 * A (dfSection f x) + 2 * D (dfSection f x) * partialYY f x) *
          ((u : E2).ofLp 1 * (v : E2).ofLp 1) := by
  let u₀ : E2 := u
  let v₀ : E2 := v
  let U : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f x) :=
    (u₀, fderiv ℝ (fderiv ℝ f) x u₀)
  let V : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f x) :=
    (v₀, fderiv ℝ (fderiv ℝ f) x v₀)
  rw [pullbackLRBilin_apply]
  have hu : mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f) x u = U :=
    mfderiv_dfSection_apply f x u₀
  have hv : mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f) x v = V :=
    mfderiv_dfSection_apply f x v₀
  rw [hu, hv, lychaginRubtsovBilin_maTwoForm_apply]
  have hU0 : U.2 (e2Basis 0) = u₀.ofLp 0 * partialXX f x + u₀.ofLp 1 * partialXY f x :=
    sndFDeriv_apply_e2Basis_zero f x u₀
  have hV0 : V.2 (e2Basis 0) = v₀.ofLp 0 * partialXX f x + v₀.ofLp 1 * partialXY f x :=
    sndFDeriv_apply_e2Basis_zero f x v₀
  have hU1 : U.2 (e2Basis 1) = u₀.ofLp 0 * partialXY f x + u₀.ofLp 1 * partialYY f x :=
    sndFDeriv_apply_e2Basis_one f x u₀
  have hV1 : V.2 (e2Basis 1) = v₀.ofLp 0 * partialXY f x + v₀.ofLp 1 * partialYY f x :=
    sndFDeriv_apply_e2Basis_one f x v₀
  have hUfst : U.1 = u₀ := rfl
  have hVfstd : V.1 = v₀ := rfl
  rw [hU0, hV0, hU1, hV1, hUfst, hVfstd]
  ring

/-- In the standard basis `e2Basis` of `E2`, the intrinsic pullback bilinear form `pullbackLRBilin`
of `maTwoForm A B C D E` evaluates to `pullbackLRMatrix A B C D f x` (independent of `E`). -/
theorem pullbackLRBilin_maTwoForm_e2Basis
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) (i j : Fin 2) :
    pullbackLRBilin finrank_e2 (maTwoForm A B C D E) volXY f x (e2Basis i) (e2Basis j) =
      pullbackLRMatrix A B C D f x i j := by
  let ei : TangentSpace 𝓘(ℝ, E2) x := e2Basis i
  let ej : TangentSpace 𝓘(ℝ, E2) x := e2Basis j
  refine (pullbackLRBilin_maTwoForm_apply A B C D E f x ei ej).trans ?_
  rw [pullbackLRMatrix_eq_of]
  fin_cases i <;> fin_cases j <;> simp [ei, ej]

/-- Standard basis of `TangentSpace 𝓘(ℝ, E2) x` induced by `e2Basis`. -/
def tangentE2Basis (x : E2) : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, E2) x) :=
  e2Basis.toBasis.map
    { toFun := fun v ↦ v
      invFun := fun v ↦ v
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem tangentE2Basis_apply (x : E2) (i : Fin 2) :
    tangentE2Basis x i = (e2Basis i : TangentSpace 𝓘(ℝ, E2) x) := by
  rw [tangentE2Basis, Module.Basis.map_apply]
  rfl

/-- Matrix of `pullbackLRBilinForm` with respect to `tangentE2Basis x` equals
`pullbackLRMatrix A B C D f x`. -/
theorem toMatrix_pullbackLRBilinForm_maTwoForm
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    LinearMap.BilinForm.toMatrix (tangentE2Basis x)
      (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x) =
      pullbackLRMatrix A B C D f x := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, pullbackLRBilinForm_apply, tangentE2Basis_apply,
    tangentE2Basis_apply]
  exact pullbackLRBilin_maTwoForm_e2Basis A B C D E f x i j

/-- Determinant of the pullback matrix `G^*_α`:
`det G^*_α = 4(AC - B^2) + 4D(A f_{xx} + 2B f_{xy} + C f_{yy} + D f_{xx} f_{yy} - D f_{xy}^2)`. -/
theorem det_pullbackLRMatrix
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    (pullbackLRMatrix A B C D f x).det =
      4 * (A (dfSection f x) * C (dfSection f x) - (B (dfSection f x)) ^ 2) +
        4 * D (dfSection f x) * (A (dfSection f x) * partialXX f x +
          2 * B (dfSection f x) * partialXY f x + C (dfSection f x) * partialYY f x +
          D (dfSection f x) * partialXX f x * partialYY f x -
          D (dfSection f x) * (partialXY f x) ^ 2) := by
  rw [pullbackLRMatrix_eq_of, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Non-degeneracy of the pullback bilinear form `(df)^* g_α` at `x` is equivalent to
`(pullbackLRMatrix A B C D f x).det ≠ 0`. -/
theorem pullbackLRBilinForm_maTwoForm_nondegenerate_iff
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x).Nondegenerate ↔
      (pullbackLRMatrix A B C D f x).det ≠ 0 := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (tangentE2Basis x),
    toMatrix_pullbackLRBilinForm_maTwoForm]

private theorem contDiff_hessianMatrix2D_entry (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ hessianMatrix2D f x i j) := by
  simp only [hessianMatrix2D_apply]
  have hf : ContDiff ℝ ∞ (f : E2 → ℝ) := contMDiff_iff_contDiff.mp f.contMDiff
  have hf1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (f : E2 → ℝ) y (e2Basis j)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e2Basis j)).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
  exact (ContinuousLinearMap.apply ℝ ℝ (e2Basis i)).contDiff.comp
    (hf1.fderiv_right (m := ∞) (by simp))

private theorem contDiff_partialXX (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    ContDiff ℝ ∞ (partialXX f) := by
  rw [funext (partialXX_def f)]
  simpa only [hessianMatrix2D_apply] using contDiff_hessianMatrix2D_entry f 0 0

private theorem contDiff_partialXY (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    ContDiff ℝ ∞ (partialXY f) := by
  rw [funext (partialXY_def f)]
  simpa only [hessianMatrix2D_apply] using contDiff_hessianMatrix2D_entry f 1 0

private theorem contDiff_partialYY (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    ContDiff ℝ ∞ (partialYY f) := by
  rw [funext (partialYY_def f)]
  simpa only [hessianMatrix2D_apply] using contDiff_hessianMatrix2D_entry f 1 1

private theorem contMDiff_pullbackLRMatrix_entry
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (i j : Fin 2) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun x ↦ pullbackLRMatrix A B C D f x i j) := by
  have hA : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun x ↦ A (dfSection f x)) :=
    A.contMDiff.comp (contMDiff_dfSection f)
  have hB : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun x ↦ B (dfSection f x)) :=
    B.contMDiff.comp (contMDiff_dfSection f)
  have hC : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun x ↦ C (dfSection f x)) :=
    C.contMDiff.comp (contMDiff_dfSection f)
  have hD : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun x ↦ D (dfSection f x)) :=
    D.contMDiff.comp (contMDiff_dfSection f)
  have hXX : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (partialXX f) :=
    contMDiff_iff_contDiff.mpr (contDiff_partialXX f)
  have hXY : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (partialXY f) :=
    contMDiff_iff_contDiff.mpr (contDiff_partialXY f)
  have hYY : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (partialYY f) :=
    contMDiff_iff_contDiff.mpr (contDiff_partialYY f)
  simp_rw [pullbackLRMatrix_eq_of]
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (contMDiff_const.mul hC).add ((contMDiff_const.mul hD).mul hXX)
  · exact (contMDiff_const.mul hB).add ((contMDiff_const.mul hD).mul hXY)
  · exact (contMDiff_const.mul hB).add ((contMDiff_const.mul hD).mul hXY)
  · exact (contMDiff_const.mul hA).add ((contMDiff_const.mul hD).mul hYY)

private def e2CoordProj : Fin 2 → (E2 →L[ℝ] ℝ) := ![coordXBase, coordYBase]

/-- Total-space topology on the `E2`-modelled dual tangent bundle. -/
scoped instance instTopTangentDualE2 {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) 1 M'] :
    TopologicalSpace (TotalSpace (E2 →L[ℝ] ℝ)
      fun x : M' ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E2 (TangentSpace 𝓘(ℝ, E2)) ℝ (fun _ ↦ ℝ)

/-- Fiber-bundle structure on the `E2`-modelled dual tangent bundle. -/
scoped instance instFiberBundleTangentDualE2 {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) 1 M'] :
    FiberBundle (E2 →L[ℝ] ℝ) (fun x : M' ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E2 (TangentSpace 𝓘(ℝ, E2)) ℝ (fun _ ↦ ℝ)

/-- Vector-bundle structure on the `E2`-modelled dual tangent bundle. -/
scoped instance instVectorBundleTangentDualE2 {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) 1 M'] :
    VectorBundle ℝ (E2 →L[ℝ] ℝ) (fun x : M' ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E2 (TangentSpace 𝓘(ℝ, E2)) ℝ (fun _ ↦ ℝ)

/-- Total-space topology on the `E2`-modelled tangent bilinear-form bundle. -/
scoped instance instTopTangentBilinE2 {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) 1 M'] :
    TopologicalSpace (TotalSpace (E2 →L[ℝ] E2 →L[ℝ] ℝ)
      fun x : M' ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E2 (TangentSpace 𝓘(ℝ, E2)) (E2 →L[ℝ] ℝ) (fun x ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ)

/-- Fiber-bundle structure on the `E2`-modelled tangent bilinear-form bundle. -/
scoped instance instFiberBundleTangentBilinE2 {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) 1 M'] :
    FiberBundle (E2 →L[ℝ] E2 →L[ℝ] ℝ)
      (fun x : M' ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E2 (TangentSpace 𝓘(ℝ, E2)) (E2 →L[ℝ] ℝ) (fun x ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ)

/-- Vector-bundle structure on the `E2`-modelled tangent bilinear-form bundle. -/
scoped instance instVectorBundleTangentBilinE2 {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) 1 M'] :
    VectorBundle ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ)
      (fun x : M' ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E2 (TangentSpace 𝓘(ℝ, E2)) (E2 →L[ℝ] ℝ) (fun x ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ)

private theorem mem_baseSet_trivializationAt_e2 (x₀ x : E2) :
    x ∈ (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x₀).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  simp

private theorem trivializationAt_e2_symm (x₀ x : E2) (v : E2) :
    (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x₀).symm x v = v := by
  rw [← (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x₀).symmL_apply (R := ℝ)
    (mem_baseSet_trivializationAt_e2 x₀ x) v, TangentBundle.symmL_model_space]
  rfl

private theorem trivializationAt_pullbackLRBilin_eq
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x₀ : E2) :
    (fun x : E2 ↦
      (trivializationAt (E2 →L[ℝ] E2 →L[ℝ] ℝ)
        (fun y : E2 ↦ TangentSpace 𝓘(ℝ, E2) y →L[ℝ] TangentSpace 𝓘(ℝ, E2) y →L[ℝ] ℝ) x₀
        (TotalSpace.mk' _ x
          (pullbackLRBilin finrank_e2 (maTwoForm A B C D E) volXY f x))).2) =
      fun x : E2 ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        (pullbackLRMatrix A B C D f x i j) •
          ((e2CoordProj i).smulRight (e2CoordProj j)) := by
  funext x
  rw [hom_trivializationAt_apply, ← TauCeti.Manifold.tangentBilinFormInCoordinates_def]
  dsimp only
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [TauCeti.Manifold.tangentBilinFormInCoordinates_apply x₀
      (mem_baseSet_trivializationAt_e2 x₀ x),
    trivializationAt_e2_symm, trivializationAt_e2_symm]
  let uₜ : TangentSpace 𝓘(ℝ, E2) x := u
  let vₜ : TangentSpace 𝓘(ℝ, E2) x := v
  refine (pullbackLRBilin_maTwoForm_apply A B C D E f x uₜ vₜ).trans ?_
  simp_rw [pullbackLRMatrix_eq_of]
  simp only [Fin.sum_univ_two, Fin.isValue, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, e2CoordProj, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, coordXBase_apply, coordYBase_apply, uₜ, vₜ]
  ring

/-- The ambient pullback bilinear form field `x ↦ pullbackLRBilin ... f x` is smooth on `E2`. -/
theorem contMDiff_pullbackLRBilin_maTwoForm
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    ContMDiff 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E2 →L[ℝ] E2 →L[ℝ] ℝ) x
        (pullbackLRBilin finrank_e2 (maTwoForm A B C D E) volXY f x)) := by
  intro x₀
  rw [Bundle.contMDiffAt_section_iff, trivializationAt_pullbackLRBilin_eq A B C D E f x₀]
  exact ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦
    ((contMDiff_pullbackLRMatrix_entry A B C D f i j).contMDiffAt).smul contMDiffAt_const

/-- The pullback bilinear form `(df)^* g_α` packaged as a smooth non-degenerate metric
`TauCeti.Manifold.ContMDiffNondegenerateMetric` on any open subset `V : Opens E2` where
`(pullbackLRMatrix A B C D f x.1).det ≠ 0`. -/
def pullbackLRMetric
    (V : Opens E2)
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (pullbackLRMatrix A B C D f x.1).det ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E2)) (M := V) where
  toContMDiffSection :=
    ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (pullbackLRBilin finrank_e2 (maTwoForm A B C D E) volXY f) V,
      fun x ↦ TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
        ((contMDiff_pullbackLRBilin_maTwoForm A B C D E f) x.1)⟩
  symm x := by
    have key : (TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (pullbackLRBilin finrank_e2 (maTwoForm A B C D E) volXY f) V x).toBilinForm.IsSymm :=
      ⟨fun u w ↦ by
        simp only [ContinuousLinearMap.toBilinForm_apply,
          TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
        exact pullbackLRBilin_symm finrank_e2 _ _ f x.1 _ _⟩
    exact key
  nondegenerate x := by
    have hnd :
        (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x.1).Nondegenerate :=
      (pullbackLRBilinForm_maTwoForm_nondegenerate_iff A B C D E f x.1).mpr (hdet x)
    have key : (TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (pullbackLRBilin finrank_e2 (maTwoForm A B C D E) volXY f) V
        x).toBilinForm.Nondegenerate := by
      convert hnd.congr
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) x).symm.toLinearEquiv using 1
      ext u w
      simp only [ContinuousLinearMap.toBilinForm_apply,
        TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
        LinearMap.BilinForm.congr_apply, ContinuousLinearEquiv.toLinearEquiv_symm,
        LinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv,
        pullbackLRBilinForm_apply]
    exact key

@[simp]
theorem pullbackLRMetric_apply
    (V : Opens E2)
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (pullbackLRMatrix A B C D f x.1).det ≠ 0)
    (x : V) (u w : TangentSpace 𝓘(ℝ, E2) x) :
    pullbackLRMetric V A B C D E f hdet x u w =
      pullbackLRBilin finrank_e2 (maTwoForm A B C D E) volXY f x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) x u)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) x w) := by
  exact TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply (I := 𝓘(ℝ, E2)) _ V x u w

/-- `pullbackLRMetric` is independent of the Monge–Ampère coefficient `E`. -/
theorem pullbackLRMetric_indep_E
    (V : Opens E2)
    (A B C D E₁ E₂ : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (pullbackLRMatrix A B C D f x.1).det ≠ 0) :
    pullbackLRMetric V A B C D E₁ f hdet = pullbackLRMetric V A B C D E₂ f hdet := by
  ext x u w
  simp only [pullbackLRMetric_apply, pullbackLRBilin_maTwoForm_apply]

/-! ### 2. All Four Degeneracy / Non-Degeneracy Combinations of `(g_α, (df)^* g_α)` -/

/-- Smooth quadratic potential `f(x, y) = (x² + y²) / 2` on `E2`, whose Hessian matrix is `1`. -/
def halfNormSqMap : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯ :=
  ⟨fun x ↦ (1 / 2 : ℝ) * ((coordXBase x) ^ 2 + (coordYBase x) ^ 2),
    contMDiff_iff_contDiff.mpr <|
      contDiff_const.mul ((coordXBase.contDiff.pow 2).add (coordYBase.contDiff.pow 2))⟩

@[simp]
theorem halfNormSqMap_apply (x : E2) :
    halfNormSqMap x = ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) / 2 := by
  change (1 / 2 : ℝ) * ((coordXBase x) ^ 2 + (coordYBase x) ^ 2) = _
  rw [coordXBase_apply, coordYBase_apply]
  ring

private theorem fderiv_halfNormSqMap (x : E2) :
    fderiv ℝ (halfNormSqMap : E2 → ℝ) x =
      coordXBase x • coordXBase + coordYBase x • coordYBase := by
  have hx : HasFDerivAt (fun y : E2 ↦ (coordXBase y) ^ 2)
      ((2 * coordXBase x) • coordXBase) x := by
    simpa [pow_one] using coordXBase.hasFDerivAt.pow 2
  have hy : HasFDerivAt (fun y : E2 ↦ (coordYBase y) ^ 2)
      ((2 * coordYBase x) • coordYBase) x := by
    simpa [pow_one] using coordYBase.hasFDerivAt.pow 2
  have hsum : HasFDerivAt (halfNormSqMap : E2 → ℝ)
      ((1 / 2 : ℝ) • ((2 * coordXBase x) • coordXBase + (2 * coordYBase x) • coordYBase)) x :=
    (hx.add hy).const_mul (1 / 2 : ℝ)
  rw [hsum.fderiv]
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem partialXX_halfNormSqMap (x : E2) : partialXX halfNormSqMap x = 1 := by
  have hfun : (fun y : E2 ↦ fderiv ℝ (halfNormSqMap : E2 → ℝ) y (e2Basis 0)) = coordXBase := by
    funext y
    simp [fderiv_halfNormSqMap]
  rw [partialXX_def, hfun, coordXBase.fderiv]
  simp

private theorem partialXY_halfNormSqMap (x : E2) : partialXY halfNormSqMap x = 0 := by
  have hfun : (fun y : E2 ↦ fderiv ℝ (halfNormSqMap : E2 → ℝ) y (e2Basis 0)) = coordXBase := by
    funext y
    simp [fderiv_halfNormSqMap]
  rw [partialXY_def, hfun, coordXBase.fderiv]
  simp

private theorem partialYY_halfNormSqMap (x : E2) : partialYY halfNormSqMap x = 1 := by
  have hfun : (fun y : E2 ↦ fderiv ℝ (halfNormSqMap : E2 → ℝ) y (e2Basis 1)) = coordYBase := by
    funext y
    simp [fderiv_halfNormSqMap]
  rw [partialYY_def, hfun, coordYBase.fderiv]
  simp

private theorem partialXX_zero (x : E2) : partialXX (0 : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) x = 0 := by
  simp [partialXX_def]

private theorem partialXY_zero (x : E2) : partialXY (0 : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) x = 0 := by
  simp [partialXY_def]

private theorem partialYY_zero (x : E2) : partialYY (0 : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) x = 0 := by
  simp [partialYY_def]

/-- First degeneracy/non-degeneracy regime: for `A = B = C = E = 0`, `D = 1`, and
`f(x, y) = (x² + y²) / 2`, both `g_α` at `df(x)` and `(df)^* g_α` at `x` are non-degenerate for
every `x : E2`. -/
theorem pullback_regime_both_nondegenerate (x : E2) :
    (lychaginRubtsovBilinForm finrank_e2 (maTwoForm 0 0 0 (ContMDiffMap.const 1) 0) volXY
        (dfSection halfNormSqMap x)).Nondegenerate ∧
      (pullbackLRBilinForm finrank_e2 (maTwoForm 0 0 0 (ContMDiffMap.const 1) 0) volXY
        halfNormSqMap x).Nondegenerate := by
  rw [lychaginRubtsovBilinForm_maTwoForm_nondegenerate_iff,
    pullbackLRBilinForm_maTwoForm_nondegenerate_iff, det_pullbackLRMatrix]
  simp [const_cot_apply, partialXX_halfNormSqMap, partialXY_halfNormSqMap, partialYY_halfNormSqMap]

/-- Second degeneracy/non-degeneracy regime: for `A = B = C = E = 0`, `D = 1`, and `f = 0`,
`g_α` is non-degenerate at `df(x)` while `(df)^* g_α` is degenerate at `x` for every `x : E2`. -/
theorem pullback_regime_ambient_nondeg_pullback_deg (x : E2) :
    (lychaginRubtsovBilinForm finrank_e2 (maTwoForm 0 0 0 (ContMDiffMap.const 1) 0) volXY
        (dfSection 0 x)).Nondegenerate ∧
      ¬ (pullbackLRBilinForm finrank_e2 (maTwoForm 0 0 0 (ContMDiffMap.const 1) 0) volXY
        0 x).Nondegenerate := by
  rw [lychaginRubtsovBilinForm_maTwoForm_nondegenerate_iff,
    pullbackLRBilinForm_maTwoForm_nondegenerate_iff, det_pullbackLRMatrix]
  simp [const_cot_apply, partialXX_zero, partialXY_zero, partialYY_zero]

/-- Third degeneracy/non-degeneracy regime: for `A = C = 1`, `B = D = E = 0`, and `f = 0`,
`g_α` is degenerate at `df(x)` while `(df)^* g_α` is non-degenerate at `x` for every `x : E2`. -/
theorem pullback_regime_ambient_deg_pullback_nondeg (x : E2) :
    ¬ (lychaginRubtsovBilinForm finrank_e2
        (maTwoForm (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0) volXY
        (dfSection 0 x)).Nondegenerate ∧
      (pullbackLRBilinForm finrank_e2
        (maTwoForm (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0) volXY
        0 x).Nondegenerate := by
  rw [lychaginRubtsovBilinForm_maTwoForm_nondegenerate_iff,
    pullbackLRBilinForm_maTwoForm_nondegenerate_iff, det_pullbackLRMatrix]
  simp [const_cot_apply]

/-- Fourth degeneracy/non-degeneracy regime: for `A = B = C = D = E = 0` and `f = 0`, both `g_α`
at `df(x)` and `(df)^* g_α` at `x` are degenerate for every `x : E2`. -/
theorem pullback_regime_both_degenerate (x : E2) :
    ¬ (lychaginRubtsovBilinForm finrank_e2 (maTwoForm 0 0 0 0 0) volXY
        (dfSection 0 x)).Nondegenerate ∧
      ¬ (pullbackLRBilinForm finrank_e2 (maTwoForm 0 0 0 0 0) volXY 0 x).Nondegenerate := by
  rw [lychaginRubtsovBilinForm_maTwoForm_nondegenerate_iff,
    pullbackLRBilinForm_maTwoForm_nondegenerate_iff, det_pullbackLRMatrix]
  simp

/-- All four combinations of degeneracy and non-degeneracy of the pair `(g_α, (df)^* g_α)` are
realized by smooth Monge–Ampère data `(A, B, C, D, E, f)` on `E2`. -/
theorem exists_all_four_pullback_degeneracy_regimes :
    (∃ (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
        (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯),
      ∀ x : E2,
        (lychaginRubtsovBilinForm finrank_e2 (maTwoForm A B C D E) volXY
          (dfSection f x)).Nondegenerate ∧
        (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x).Nondegenerate) ∧
    (∃ (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
        (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯),
      ∀ x : E2,
        (lychaginRubtsovBilinForm finrank_e2 (maTwoForm A B C D E) volXY
          (dfSection f x)).Nondegenerate ∧
        ¬ (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x).Nondegenerate) ∧
    (∃ (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
        (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯),
      ∀ x : E2,
        ¬ (lychaginRubtsovBilinForm finrank_e2 (maTwoForm A B C D E) volXY
          (dfSection f x)).Nondegenerate ∧
        (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x).Nondegenerate) ∧
    (∃ (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
        (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯),
      ∀ x : E2,
        ¬ (lychaginRubtsovBilinForm finrank_e2 (maTwoForm A B C D E) volXY
          (dfSection f x)).Nondegenerate ∧
        ¬ (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x).Nondegenerate) := by
  exact ⟨⟨0, 0, 0, ContMDiffMap.const 1, 0, halfNormSqMap, pullback_regime_both_nondegenerate⟩,
    ⟨0, 0, 0, ContMDiffMap.const 1, 0, 0, pullback_regime_ambient_nondeg_pullback_deg⟩,
    ⟨ContMDiffMap.const 1, 0, ContMDiffMap.const 1, 0, 0, 0,
      pullback_regime_ambient_deg_pullback_nondeg⟩,
    ⟨0, 0, 0, 0, 0, 0, pullback_regime_both_degenerate⟩⟩

/-! ### 3. Deformations of the Hessian Structure (`D = 1 / 2`) -/

/-- Constant smooth map `D = 1 / 2` on `CotangentE2` normalizing `2 D = 1` in Hessian geometry. -/
def halfMap : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ :=
  ContMDiffMap.const (1 / 2 : ℝ)

@[simp]
theorem halfMap_apply (z : CotangentE2) : halfMap z = (1 / 2 : ℝ) := by rfl

/-- When `D = halfMap` (`D = 1 / 2`), the pullback matrix simplifies to
`![![2 C(df(x)), -2 B(df(x))], ![-2 B(df(x)), 2 A(df(x))]] + hessianMatrix2D f x`. -/
theorem pullbackLRMatrix_halfD
    (A B C : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    pullbackLRMatrix A B C halfMap f x =
      Matrix.of ![![2 * C (dfSection f x), -2 * B (dfSection f x)],
        ![-2 * B (dfSection f x), 2 * A (dfSection f x)]] +
        hessianMatrix2D f x := by
  rw [pullbackLRMatrix_def, halfMap_apply]
  norm_num

/-- In the pure Hessian case `A = B = C = 0` and `D = 1 / 2`, `pullbackLRMatrix` equals
`hessianMatrix2D f x`. -/
theorem pullbackLRMatrix_hessianStructure (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    pullbackLRMatrix 0 0 0 halfMap f x = hessianMatrix2D f x := by
  rw [pullbackLRMatrix_halfD]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Additivity of the `2 × 2` Hessian matrix: `Hess(f + g) = Hess(f) + Hess(g)`. -/
theorem hessianMatrix2D_add (f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    hessianMatrix2D (f + g) x = hessianMatrix2D f x + hessianMatrix2D g x := by
  have hf : Differentiable ℝ (f : E2 → ℝ) :=
    (contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp)
  have hg : Differentiable ℝ (g : E2 → ℝ) :=
    (contMDiff_iff_contDiff.mp g.contMDiff).differentiable (by simp)
  ext i j
  simp only [hessianMatrix2D_apply, Matrix.add_apply]
  have h1 : (fun y : E2 ↦ fderiv ℝ (⇑(f + g)) y (e2Basis j)) =
      (fun y : E2 ↦ fderiv ℝ (f : E2 → ℝ) y (e2Basis j)) +
        (fun y : E2 ↦ fderiv ℝ (g : E2 → ℝ) y (e2Basis j)) := by
    funext y
    change fderiv ℝ ((f : E2 → ℝ) + (g : E2 → ℝ)) y (e2Basis j) = _
    rw [fderiv_add (hf y) (hg y), add_apply, Pi.add_apply]
  have hdf1 : DifferentiableAt ℝ (fun y : E2 ↦ fderiv ℝ (f : E2 → ℝ) y (e2Basis j)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (e2Basis j)).differentiableAt).comp x
      (((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := 1) (by simp)).differentiable
        (by simp) x)
  have hdg1 : DifferentiableAt ℝ (fun y : E2 ↦ fderiv ℝ (g : E2 → ℝ) y (e2Basis j)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (e2Basis j)).differentiableAt).comp x
      (((contMDiff_iff_contDiff.mp g.contMDiff).fderiv_right (m := 1) (by simp)).differentiable
        (by simp) x)
  rw [h1, fderiv_add hdf1 hdg1, add_apply]

/-- Scalar homogeneity of the `2 × 2` Hessian matrix: `Hess(c • f) = c • Hess(f)`. -/
theorem hessianMatrix2D_smul (c : ℝ) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    hessianMatrix2D (c • f) x = c • hessianMatrix2D f x := by
  have hf : Differentiable ℝ (f : E2 → ℝ) :=
    (contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp)
  ext i j
  simp only [hessianMatrix2D_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : (fun y : E2 ↦ fderiv ℝ (⇑(c • f)) y (e2Basis j)) =
      c • fun y : E2 ↦ fderiv ℝ (f : E2 → ℝ) y (e2Basis j) := by
    funext y
    change fderiv ℝ (c • (f : E2 → ℝ)) y (e2Basis j) = _
    rw [fderiv_const_smul (hf y), smul_apply, Pi.smul_apply]
  have hdf1 : DifferentiableAt ℝ (fun y : E2 ↦ fderiv ℝ (f : E2 → ℝ) y (e2Basis j)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (e2Basis j)).differentiableAt).comp x
      (((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := 1) (by simp)).differentiable
        (by simp) x)
  rw [h1, fderiv_const_smul hdf1, smul_apply, smul_eq_mul]

/-- Smooth basic Monge–Ampère coefficient `A_g(z) = (ε / 2) * g_{yy}(π(z))` inducing an
`ε`-Hessian deformation by `g`. -/
def hessianDeformA (ε : ℝ) (g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ :=
  ⟨fun z ↦ (ε / 2) * partialYY g z.proj,
    contMDiff_const.mul ((contMDiff_iff_contDiff.mpr (contDiff_partialYY g)).comp
      (Bundle.contMDiff_proj _))⟩

/-- Smooth basic Monge–Ampère coefficient `B_g(z) = -(ε / 2) * g_{xy}(π(z))` inducing an
`ε`-Hessian deformation by `g`. -/
def hessianDeformB (ε : ℝ) (g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ :=
  ⟨fun z ↦ -(ε / 2) * partialXY g z.proj,
    contMDiff_const.mul ((contMDiff_iff_contDiff.mpr (contDiff_partialXY g)).comp
      (Bundle.contMDiff_proj _))⟩

/-- Smooth basic Monge–Ampère coefficient `C_g(z) = (ε / 2) * g_{xx}(π(z))` inducing an
`ε`-Hessian deformation by `g`. -/
def hessianDeformC (ε : ℝ) (g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ :=
  ⟨fun z ↦ (ε / 2) * partialXX g z.proj,
    contMDiff_const.mul ((contMDiff_iff_contDiff.mpr (contDiff_partialXX g)).comp
      (Bundle.contMDiff_proj _))⟩

@[simp]
theorem hessianDeformA_apply (ε : ℝ) (g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (z : CotangentE2) :
    hessianDeformA ε g z = (ε / 2) * partialYY g z.proj := by rfl

@[simp]
theorem hessianDeformB_apply (ε : ℝ) (g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (z : CotangentE2) :
    hessianDeformB ε g z = -(ε / 2) * partialXY g z.proj := by rfl

@[simp]
theorem hessianDeformC_apply (ε : ℝ) (g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (z : CotangentE2) :
    hessianDeformC ε g z = (ε / 2) * partialXX g z.proj := by rfl

/-- For the basic coefficients `(hessianDeformA ε g, hessianDeformB ε g, hessianDeformC ε g)`, the
`2 × 2` coefficient block `![![2 C_g, -2 B_g], ![-2 B_g, 2 A_g]]` along `dfSection f` equals both
`ε • Hess(g)` and `Hess(ε • g)`. -/
theorem hessianDeform_matrix_eq
    (ε : ℝ) (f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    Matrix.of ![![2 * hessianDeformC ε g (dfSection f x),
        -2 * hessianDeformB ε g (dfSection f x)],
      ![-2 * hessianDeformB ε g (dfSection f x),
        2 * hessianDeformA ε g (dfSection f x)]] =
      ε • hessianMatrix2D g x ∧
    Matrix.of ![![2 * hessianDeformC ε g (dfSection f x),
        -2 * hessianDeformB ε g (dfSection f x)],
      ![-2 * hessianDeformB ε g (dfSection f x),
        2 * hessianDeformA ε g (dfSection f x)]] =
      hessianMatrix2D (ε • g) x := by
  have h1 : Matrix.of ![![2 * hessianDeformC ε g (dfSection f x),
        -2 * hessianDeformB ε g (dfSection f x)],
      ![-2 * hessianDeformB ε g (dfSection f x),
        2 * hessianDeformA ε g (dfSection f x)]] = ε • hessianMatrix2D g x := by
    rw [hessianMatrix2D_eq_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  exact ⟨h1, h1.trans (hessianMatrix2D_smul ε g x).symm⟩

/-- Deformation identity `G^*_α = Hess(f) + ε • Hess(g) = Hess(f + ε • g)` for `D = 1 / 2` and
`(A, B, C) = (hessianDeformA ε g, hessianDeformB ε g, hessianDeformC ε g)`. -/
theorem pullbackLRMatrix_hessianDeform_eq
    (ε : ℝ) (f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    pullbackLRMatrix (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap f x =
      hessianMatrix2D f x + ε • hessianMatrix2D g x ∧
    pullbackLRMatrix (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap f x =
      hessianMatrix2D (f + ε • g) x := by
  have hsum :
      pullbackLRMatrix (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap f x =
        hessianMatrix2D f x + ε • hessianMatrix2D g x := by
    rw [pullbackLRMatrix_halfD, (hessianDeform_matrix_eq ε f g x).1, add_comm]
  refine ⟨hsum, ?_⟩
  rw [hsum, hessianMatrix2D_add, hessianMatrix2D_smul]

/-- The intrinsic pullback bilinear form `pullbackLRBilin` for a Hessian deformation
`(hessianDeformA ε g, hessianDeformB ε g, hessianDeformC ε g, halfMap, E)` along `df` coincides
with the pure Hessian pullback of `f + ε • g`. -/
theorem pullbackLRBilin_hessianDeform_eq
    (ε : ℝ) (E E' : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    pullbackLRBilin finrank_e2
        (maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E)
        volXY f x =
      pullbackLRBilin finrank_e2 (maTwoForm 0 0 0 halfMap E') volXY (f + ε • g) x := by
  have hmat :
      pullbackLRMatrix (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap f x =
        pullbackLRMatrix 0 0 0 halfMap (f + ε • g) x := by
    rw [(pullbackLRMatrix_hessianDeform_eq ε f g x).2, pullbackLRMatrix_hessianStructure]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmat
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hmat
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmat
  simp only [pullbackLRMatrix_eq_of, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00 h01 h11
  ext u v
  rw [pullbackLRBilin_maTwoForm_apply, pullbackLRBilin_maTwoForm_apply, h00, h01, h11]

/-- For every smooth function `g` on `E2` and scalar `ε : ℝ`, there exist smooth basic functions
`A, B, C` on `CotangentE2` such that the coefficient block equals `Hess(ε • g)` and
`G^*_α = Hess(f) + ε • Hess(g) = Hess(f + ε • g)` for every smooth `f` on `E2`. -/
theorem exists_hessianDeform_coeffs (ε : ℝ) (g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    ∃ A B C : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯,
      ∀ (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2),
        Matrix.of ![![2 * C (dfSection f x), -2 * B (dfSection f x)],
          ![-2 * B (dfSection f x), 2 * A (dfSection f x)]] = hessianMatrix2D (ε • g) x ∧
        pullbackLRMatrix A B C halfMap f x = hessianMatrix2D f x + ε • hessianMatrix2D g x ∧
        pullbackLRMatrix A B C halfMap f x = hessianMatrix2D (f + ε • g) x := by
  refine ⟨hessianDeformA ε g, hessianDeformB ε g, hessianDeformC ε g, fun f x ↦ ?_⟩
  exact ⟨(hessianDeform_matrix_eq ε f g x).2, pullbackLRMatrix_hessianDeform_eq ε f g x⟩

/-- Whenever `0 < ε` and `hessianMatrix2D g x ≠ 0`, the `ε`-Hessian deformation genuinely alters
`hessianMatrix2D f x` at `x`. -/
theorem pullbackLRMatrix_hessianDeform_ne_of_pos
    {ε : ℝ} (hε : 0 < ε) (f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) {x : E2}
    (hg : hessianMatrix2D g x ≠ 0) :
    pullbackLRMatrix (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap f x ≠
      hessianMatrix2D f x := by
  rw [(pullbackLRMatrix_hessianDeform_eq ε f g x).1]
  intro heq
  have hsmul : ε • hessianMatrix2D g x = 0 := by
    simpa only [add_sub_cancel_left, sub_self] using congrArg (· - hessianMatrix2D f x) heq
  exact (smul_eq_zero.mp hsmul).elim (fun h0 ↦ hε.ne' h0) hg

/-! ### 4. Pfaffian Determinant Formula, Non-Degeneracy, Eigenvalues, and Errata -/

/-- Whenever `f` satisfies the Monge–Ampère equation `(df)^* α = 0` for `α = maTwoForm A B C D E`,
the pullback determinant simplifies to `4(AC - B²) - 4 D E` evaluated at `df(x)`. -/
theorem det_pullbackLRMatrix_eq_of_satisfiesMA
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f) (x : E2) :
    (pullbackLRMatrix A B C D f x).det =
      4 * (A (dfSection f x) * C (dfSection f x) - (B (dfSection f x)) ^ 2) -
        4 * D (dfSection f x) * E (dfSection f x) := by
  have hx := (satisfiesMongeAmpereEq_maTwoForm_iff A B C D E f).mp hMA x
  rw [det_pullbackLRMatrix]
  linear_combination 4 * D (dfSection f x) * hx

/-- Whenever `f` satisfies the Monge–Ampère equation `(df)^* α = 0` for `α = maTwoForm A B C D E`,
the pullback determinant equals `4 * pfaffian finrank_e2 α (dfSection f x)`. -/
theorem det_pullbackLRMatrix_of_satisfiesMA
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f) (x : E2) :
    (pullbackLRMatrix A B C D f x).det =
      4 * pfaffian finrank_e2 (maTwoForm A B C D E) (dfSection f x) := by
  rw [det_pullbackLRMatrix_eq_of_satisfiesMA hMA x, pfaffian_maTwoForm, pfaffianExpr_def]
  ring

/-- Coordinate form of `det_pullbackLRMatrix_of_satisfiesMA` in terms of `pfaffianExpr`. -/
theorem det_pullbackLRMatrix_eq_four_mul_pfaffianExpr_of_satisfiesMA
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f) (x : E2) :
    (pullbackLRMatrix A B C D f x).det =
      4 * pfaffianExpr A B C D E (dfSection f x) := by
  rw [det_pullbackLRMatrix_of_satisfiesMA hMA x, pfaffian_maTwoForm]

/-- For a solution `f` of `(df)^* α = 0`, the pullback bilinear form `(df)^* g_α` is non-degenerate
at `x` if and only if the Pfaffian `Pf(α)` is non-zero at `df(x)`. -/
theorem pullbackLRBilinForm_nondegenerate_iff_pfaffian_ne_zero
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f) (x : E2) :
    (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x).Nondegenerate ↔
      pfaffian finrank_e2 (maTwoForm A B C D E) (dfSection f x) ≠ 0 := by
  rw [pullbackLRBilinForm_maTwoForm_nondegenerate_iff, det_pullbackLRMatrix_of_satisfiesMA hMA x,
    mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by norm_num, h⟩⟩

/-- On any open domain `V : Opens E2`, if `f` solves `(df)^* α = 0`, non-degeneracy of `(df)^* g_α`
throughout `V` is equivalent to `Pf(α)(df(x)) ≠ 0` for all `x ∈ V`. -/
theorem forall_open_pullbackLRBilinForm_nondegenerate_iff_pfaffian_ne_zero
    (V : Opens E2)
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f) :
    (∀ x : V, (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x.1).Nondegenerate) ↔
      ∀ x : V, pfaffian finrank_e2 (maTwoForm A B C D E) (dfSection f x.1) ≠ 0 := by
  exact forall_congr' fun x ↦ pullbackLRBilinForm_nondegenerate_iff_pfaffian_ne_zero hMA x.1

/-- Global `IsNonDegenerateMA` of `maTwoForm A B C D E` implies non-degeneracy of `(df)^* g_α`
everywhere on `E2` for every solution `f` of `(df)^* α = 0`. -/
theorem pullbackLRBilinForm_nondegenerate_of_isNonDegenerateMA
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f)
    (hND : IsNonDegenerateMA (maTwoForm A B C D E)
      (pfaffian finrank_e2 (maTwoForm A B C D E))) (x : E2) :
    (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x).Nondegenerate := by
  rw [isNonDegenerateMA_iff] at hND
  exact (pullbackLRBilinForm_nondegenerate_iff_pfaffian_ne_zero hMA x).mpr (hND.2 (dfSection f x))

/-- Predicate expressing that a function on `CotangentE2` depends only on the base point
`TotalSpace.proj z ∈ E2` (independent of the cotangent fiber coordinates `(p, q)`). -/
def IsFiberIndependent (F : CotangentE2 → ℝ) : Prop :=
  ∀ z₁ z₂ : CotangentE2, z₁.proj = z₂.proj → F z₁ = F z₂

/-- Definitional unfolding of `IsFiberIndependent`. -/
theorem isFiberIndependent_def (F : CotangentE2 → ℝ) :
    IsFiberIndependent F = ∀ z₁ z₂ : CotangentE2, z₁.proj = z₂.proj → F z₁ = F z₂ := by rfl

/-- A function `F : CotangentE2 → ℝ` satisfies `IsFiberIndependent F` iff it factors through
`TotalSpace.proj : CotangentE2 → E2`. -/
theorem isFiberIndependent_iff_exists_comp_proj (F : CotangentE2 → ℝ) :
    IsFiberIndependent F ↔ ∃ F₀ : E2 → ℝ, ∀ z : CotangentE2, F z = F₀ z.proj := by
  refine ⟨fun h ↦ ⟨fun x ↦ F (TotalSpace.mk' (E2 →L[ℝ] ℝ) x 0), fun z ↦ h z _ rfl⟩, ?_⟩
  rintro ⟨F₀, hF₀⟩ z₁ z₂ hproj
  rw [hF₀ z₁, hF₀ z₂, hproj]

/-- When `A, B, C, D, E` are fiber-independent (factor through `TotalSpace.proj`) and `f` satisfies
`(df)^* α = 0`, global non-degeneracy of `(df)^* g_α` on `E2` is equivalent to global
non-degeneracy `IsNonDegenerateMA` of the Monge–Ampère structure on `CotangentE2`. -/
theorem pullbackLR_nondegenerate_iff_isNonDegenerateMA_of_fiberIndep
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f)
    (hA : IsFiberIndependent A) (hB : IsFiberIndependent B) (hC : IsFiberIndependent C)
    (hD : IsFiberIndependent D) (hE : IsFiberIndependent E) :
    (∀ x : E2, (pullbackLRBilinForm finrank_e2 (maTwoForm A B C D E) volXY f x).Nondegenerate) ↔
      IsNonDegenerateMA (maTwoForm A B C D E)
        (pfaffian finrank_e2 (maTwoForm A B C D E)) := by
  refine ⟨fun h ↦ ?_, fun h x ↦ pullbackLRBilinForm_nondegenerate_of_isNonDegenerateMA hMA h x⟩
  rw [isNonDegenerateMA_iff]
  refine ⟨hasPfaffian_pfaffian finrank_e2 _, fun z ↦ ?_⟩
  have hnd := (pullbackLRBilinForm_nondegenerate_iff_pfaffian_ne_zero hMA z.proj).mp (h z.proj)
  have hproj : z.proj = (dfSection f z.proj).proj := (dfSection_proj f z.proj).symm
  have hpf : pfaffian finrank_e2 (maTwoForm A B C D E) z =
      pfaffian finrank_e2 (maTwoForm A B C D E) (dfSection f z.proj) := by
    simp only [pfaffian_maTwoForm, pfaffianExpr_def, hA z _ hproj, hB z _ hproj, hC z _ hproj,
      hD z _ hproj, hE z _ hproj]
  rwa [hpf]

/-- Genuine-carrier counterexample showing that without fiber-independence, global non-degeneracy
of `(df)^* g_α` on `E2` for a solution `f` of `(df)^* α = 0` does not imply global
`IsNonDegenerateMA` on `CotangentE2`: for `A = 1 - p`, `C = 1`, `B = D = E = 0`, and `f = 0`,
`(df)^* α = 0` holds and `(df)^* g_α` is non-degenerate at every `x : E2`, whereas `Pf(α)` vanishes
at `cotangentFromFin4 ![0, 0, 1, 0]`. -/
theorem erratum4a_pullback_nondegenerate_not_isNonDegenerateMA :
    let A := ContMDiffMap.const 1 - coordPMap
    let C := ContMDiffMap.const 1
    SatisfiesMongeAmpereEq (maTwoForm A 0 C 0 0) 0 ∧
      (∀ x : E2, (pullbackLRBilinForm finrank_e2 (maTwoForm A 0 C 0 0) volXY 0 x).Nondegenerate) ∧
      pfaffianExpr A 0 C 0 0 (cotangentFromFin4 ![0, 0, 1, 0]) = 0 ∧
      ¬ IsNonDegenerateMA (maTwoForm A 0 C 0 0) (pfaffianExpr A 0 C 0 0) := by
  dsimp only
  have hMA : SatisfiesMongeAmpereEq
      (maTwoForm (ContMDiffMap.const 1 - coordPMap) 0 (ContMDiffMap.const 1) 0 0) 0 := by
    rw [satisfiesMongeAmpereEq_maTwoForm_iff]
    intro x
    simp [partialXX_zero, partialXY_zero, partialYY_zero]
  have hdf0 : ∀ x : E2, coordPMap (dfSection 0 x) = 0 := fun x ↦ by
    rw [coordPMap_apply]
    exact (dfSection_snd_apply (0 : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) x
      (e2Basis 0 : TangentSpace 𝓘(ℝ, E2) x)).trans (by simp [mfderiv_eq_fderiv]; rfl)
  have hpf0 : pfaffianExpr (ContMDiffMap.const 1 - coordPMap) 0 (ContMDiffMap.const 1) 0 0
      (cotangentFromFin4 ![0, 0, 1, 0]) = 0 := by
    have hp1 : coordPMap (cotangentFromFin4 ![0, 0, 1, 0]) = 1 := by
      have h := congrFun (cotangentToFin4_fromFin4 ![0, 0, 1, 0]) 2
      simpa only [cotangentToFin4_apply, Fin.isValue, Matrix.cons_val, ← coordPMap_apply] using h
    simp [pfaffianExpr_def, const_cot_apply, hp1]
  refine ⟨hMA, fun x ↦ ?_, hpf0, fun hND ↦ ?_⟩
  · rw [pullbackLRBilinForm_nondegenerate_iff_pfaffian_ne_zero hMA x, pfaffian_maTwoForm]
    simp [pfaffianExpr_def, const_cot_apply, hdf0 x]
  · rw [isNonDegenerateMA_iff] at hND
    exact hND.2 (cotangentFromFin4 ![0, 0, 1, 0]) hpf0

/-- Characteristic polynomial evaluation for `pullbackLRMatrix` when `f` solves `(df)^* α = 0`:
`eval μ (charpoly G^*_α) = μ² - μ (2C + 2A + 2D f_{yy} + 2D f_{xx}) - 4(B² - AC) - 4DE`. -/
theorem eval_charpoly_pullbackLRMatrix_of_satisfiesMA
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f) (x : E2) (μ : ℝ) :
    Polynomial.eval μ (pullbackLRMatrix A B C D f x).charpoly =
      μ ^ 2 -
        μ * (2 * C (dfSection f x) + 2 * A (dfSection f x) +
          2 * D (dfSection f x) * partialYY f x + 2 * D (dfSection f x) * partialXX f x) -
        4 * ((B (dfSection f x)) ^ 2 - A (dfSection f x) * C (dfSection f x)) -
        4 * D (dfSection f x) * E (dfSection f x) := by
  rw [Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [det_pullbackLRMatrix_eq_of_satisfiesMA hMA x]
  have htr : (pullbackLRMatrix A B C D f x).trace =
      (2 * C (dfSection f x) + 2 * D (dfSection f x) * partialXX f x) +
        (2 * A (dfSection f x) + 2 * D (dfSection f x) * partialYY f x) := by
    rw [pullbackLRMatrix_eq_of, Matrix.trace_fin_two_of]
  rw [htr]
  ring

/-- Half-trace `T(x) = C(df(x)) + A(df(x)) + D(df(x)) (f_{xx}(x) + f_{yy}(x))` of the coordinate
pullback matrix `pullbackLRMatrix`. -/
def pullbackHalfTrace
    (A C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) : ℝ :=
  C (dfSection f x) + A (dfSection f x) +
    D (dfSection f x) * (partialXX f x + partialYY f x)

/-- Definitional unfolding of `pullbackHalfTrace`. -/
theorem pullbackHalfTrace_def
    (A C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    pullbackHalfTrace A C D f x =
      C (dfSection f x) + A (dfSection f x) +
        D (dfSection f x) * (partialXX f x + partialYY f x) := by rfl

/-- Reduced discriminant `T(x)² - 4 Pf(α)(df(x))` governing the eigenvalues of `pullbackLRMatrix`
when `f` solves `(df)^* α = 0`. -/
def pullbackReducedDiscr
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) : ℝ :=
  (pullbackHalfTrace A C D f x) ^ 2 - 4 * pfaffianExpr A B C D E (dfSection f x)

/-- Definitional unfolding of `pullbackReducedDiscr`. -/
theorem pullbackReducedDiscr_def
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    pullbackReducedDiscr A B C D E f x =
      (pullbackHalfTrace A C D f x) ^ 2 - 4 * pfaffianExpr A B C D E (dfSection f x) := by rfl

/-- Sum-of-squares identity for `pullbackReducedDiscr` when `f` solves `(df)^* α = 0`:
`pullbackReducedDiscr = (C - A + D(f_{xx} - f_{yy}))² + (-2B + 2D f_{xy})²`. -/
theorem pullbackReducedDiscr_eq_add_sq_of_satisfiesMA
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f) (x : E2) :
    pullbackReducedDiscr A B C D E f x =
      (C (dfSection f x) - A (dfSection f x) +
          D (dfSection f x) * (partialXX f x - partialYY f x)) ^ 2 +
        (-2 * B (dfSection f x) + 2 * D (dfSection f x) * partialXY f x) ^ 2 := by
  have hx := (satisfiesMongeAmpereEq_maTwoForm_iff A B C D E f).mp hMA x
  rw [pullbackReducedDiscr_def, pullbackHalfTrace_def, pfaffianExpr_def]
  linear_combination 4 * D (dfSection f x) * hx

/-- Non-negativity of `pullbackReducedDiscr` along any solution `f` of `(df)^* α = 0`. -/
theorem pullbackReducedDiscr_nonneg_of_satisfiesMA
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f) (x : E2) :
    0 ≤ pullbackReducedDiscr A B C D E f x := by
  rw [pullbackReducedDiscr_eq_add_sq_of_satisfiesMA hMA x]
  positivity

/-- Roots of the characteristic polynomial of `pullbackLRMatrix` when `f` solves `(df)^* α = 0`:
`eval μ (charpoly G^*_α) = 0` iff `μ = T ± √(T² - 4 Pf(α))`. -/
theorem eval_charpoly_pullbackLRMatrix_eq_zero_iff_of_satisfiesMA
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f) (x : E2) (μ : ℝ) :
    Polynomial.eval μ (pullbackLRMatrix A B C D f x).charpoly = 0 ↔
      μ = pullbackHalfTrace A C D f x + Real.sqrt (pullbackReducedDiscr A B C D E f x) ∨
        μ = pullbackHalfTrace A C D f x - Real.sqrt (pullbackReducedDiscr A B C D E f x) := by
  set T := pullbackHalfTrace A C D f x
  set Δ := pullbackReducedDiscr A B C D E f x
  have hsq : (Real.sqrt Δ) ^ 2 = Δ :=
    Real.sq_sqrt (pullbackReducedDiscr_nonneg_of_satisfiesMA hMA x)
  have hfac : Polynomial.eval μ (pullbackLRMatrix A B C D f x).charpoly =
      (μ - (T + Real.sqrt Δ)) * (μ - (T - Real.sqrt Δ)) := by
    have hrhs : (μ - (T + Real.sqrt Δ)) * (μ - (T - Real.sqrt Δ)) =
        (μ - T) ^ 2 - (Real.sqrt Δ) ^ 2 := by ring
    rw [hrhs, hsq, eval_charpoly_pullbackLRMatrix_of_satisfiesMA hMA x μ]
    simp only [Δ, T, pullbackReducedDiscr_def, pullbackHalfTrace_def, pfaffianExpr_def]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Exact eigenvalues of `Matrix.toLin' (pullbackLRMatrix A B C D f x)` when `f` solves
`(df)^* α = 0`: `μ` is an eigenvalue iff `μ = T ± √(T² - 4 Pf(α))`. -/
theorem hasEigenvalue_pullbackLRMatrix_iff_of_satisfiesMA
    {A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm A B C D E) f) (x : E2) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (pullbackLRMatrix A B C D f x)) μ ↔
      μ = pullbackHalfTrace A C D f x + Real.sqrt (pullbackReducedDiscr A B C D E f x) ∨
        μ = pullbackHalfTrace A C D f x - Real.sqrt (pullbackReducedDiscr A B C D E f x) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', Polynomial.IsRoot.def]
  exact eval_charpoly_pullbackLRMatrix_eq_zero_iff_of_satisfiesMA hMA x μ

/-- Genuine-carrier counterexample to the printed eigenvalue expression `T ± 2 √(Pf(α))`: for
`A = C = 1`, `B = D = E = 0`, and `f = 0`, both `SatisfiesMongeAmpereEq` and `IsNonDegenerateMA`
hold with `Pf(α) = 1 > 0` everywhere and `pullbackLRMatrix = 2 • 1` (unique eigenvalue `2`),
whereas `T + 2 √(Pf(α)) = 4` and `T - 2 √(Pf(α)) = 0` are neither equal to `2` nor eigenvalues. -/
theorem erratum4b_printed_eigenvalue_formula_counterexample (x : E2) :
    let A := ContMDiffMap.const (1 : ℝ)
    let C := ContMDiffMap.const (1 : ℝ)
    let α := maTwoForm A 0 C 0 0
    SatisfiesMongeAmpereEq α 0 ∧
      IsNonDegenerateMA α (pfaffian finrank_e2 α) ∧
      pfaffian finrank_e2 α (dfSection 0 x) = 1 ∧
      pullbackLRMatrix A 0 C 0 0 x = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (pullbackLRMatrix A 0 C 0 0 x)) μ ↔
        μ = 2) ∧
      pullbackHalfTrace A C 0 0 x + 2 * Real.sqrt (pfaffian finrank_e2 α (dfSection 0 x)) = 4 ∧
      pullbackHalfTrace A C 0 0 x - 2 * Real.sqrt (pfaffian finrank_e2 α (dfSection 0 x)) = 0 ∧
      ¬ Module.End.HasEigenvalue (Matrix.toLin' (pullbackLRMatrix A 0 C 0 0 x))
        (pullbackHalfTrace A C 0 0 x + 2 * Real.sqrt (pfaffian finrank_e2 α (dfSection 0 x))) ∧
      ¬ Module.End.HasEigenvalue (Matrix.toLin' (pullbackLRMatrix A 0 C 0 0 x))
        (pullbackHalfTrace A C 0 0 x - 2 * Real.sqrt (pfaffian finrank_e2 α (dfSection 0 x))) := by
  dsimp only
  have hMA : SatisfiesMongeAmpereEq
      (maTwoForm (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0) 0 := by
    rw [satisfiesMongeAmpereEq_maTwoForm_iff]
    intro y
    simp [partialXX_zero, partialXY_zero, partialYY_zero]
  have hND : IsNonDegenerateMA (maTwoForm (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0)
      (pfaffian finrank_e2 (maTwoForm (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0)) := by
    rw [pfaffian_maTwoForm, isNonDegenerateMA_maTwoForm_iff]
    intro z
    simp [const_cot_apply]
  have hpf1 : pfaffian finrank_e2
      (maTwoForm (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0) (dfSection 0 x) = 1 := by
    rw [pfaffian_maTwoForm, pfaffianExpr_def]
    simp [const_cot_apply]
  have hmat : pullbackLRMatrix (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0 x =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [pullbackLRMatrix_eq_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [const_cot_apply]
  have hT : pullbackHalfTrace (ContMDiffMap.const 1) (ContMDiffMap.const 1) 0 0 x = 2 := by
    rw [pullbackHalfTrace_def]
    simp [const_cot_apply]
    norm_num
  have hΔ : pullbackReducedDiscr (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0 0 x = 0 := by
    rw [pullbackReducedDiscr_def, hT, pfaffianExpr_def]
    simp [const_cot_apply]
    norm_num
  have heig : ∀ μ : ℝ, Module.End.HasEigenvalue
      (Matrix.toLin' (pullbackLRMatrix (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0 x)) μ ↔
      μ = 2 := fun μ ↦ by
    rw [hasEigenvalue_pullbackLRMatrix_iff_of_satisfiesMA hMA x μ, hT, hΔ, Real.sqrt_zero,
      add_zero, sub_zero, or_self]
  have hp_plus : pullbackHalfTrace (ContMDiffMap.const 1) (ContMDiffMap.const 1) 0 0 x +
      2 * Real.sqrt (pfaffian finrank_e2
        (maTwoForm (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0) (dfSection 0 x)) = 4 := by
    rw [hT, hpf1, Real.sqrt_one]
    norm_num
  have hp_minus : pullbackHalfTrace (ContMDiffMap.const 1) (ContMDiffMap.const 1) 0 0 x -
      2 * Real.sqrt (pfaffian finrank_e2
        (maTwoForm (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0) (dfSection 0 x)) = 0 := by
    rw [hT, hpf1, Real.sqrt_one]
    norm_num
  refine ⟨hMA, hND, hpf1, hmat, heig, hp_plus, hp_minus, ?_, ?_⟩
  · rw [hp_plus, heig]
    norm_num
  · rw [hp_minus, heig]
    norm_num

/-- Non-degenerate witness with `D = 1 ≠ 0`, `f(x, y) = (x² + y²) / 2`, `A = 1`, `B = C = 0`,
and `E = -2`: both `g_α` and `(df)^* g_α` are non-degenerate, `SatisfiesMongeAmpereEq` and
`IsNonDegenerateMA` hold with `Pf(α) = 2 > 0`, `pullbackReducedDiscr = 1 > 0`, and the eigenvalues
of `pullbackLRMatrix` are the two distinct reals `4` and `2`. -/
theorem nonvacuous_pullback_eigenvalues_witness (x : E2) :
    let A := ContMDiffMap.const (1 : ℝ)
    let D := ContMDiffMap.const (1 : ℝ)
    let E := ContMDiffMap.const (-2 : ℝ)
    let α := maTwoForm A 0 0 D E
    SatisfiesMongeAmpereEq α halfNormSqMap ∧
      IsNonDegenerateMA α (pfaffian finrank_e2 α) ∧
      (lychaginRubtsovBilinForm finrank_e2 α volXY (dfSection halfNormSqMap x)).Nondegenerate ∧
      (pullbackLRBilinForm finrank_e2 α volXY halfNormSqMap x).Nondegenerate ∧
      pullbackReducedDiscr A 0 0 D E halfNormSqMap x = 1 ∧
      (∀ μ : ℝ,
        Module.End.HasEigenvalue (Matrix.toLin' (pullbackLRMatrix A 0 0 D halfNormSqMap x)) μ ↔
          μ = 4 ∨ μ = 2) := by
  dsimp only
  have hMA : SatisfiesMongeAmpereEq
      (maTwoForm (ContMDiffMap.const 1) 0 0 (ContMDiffMap.const 1) (ContMDiffMap.const (-2)))
      halfNormSqMap := by
    rw [satisfiesMongeAmpereEq_maTwoForm_iff]
    intro y
    simp [const_cot_apply, partialXX_halfNormSqMap, partialXY_halfNormSqMap,
      partialYY_halfNormSqMap]
    norm_num
  have hND : IsNonDegenerateMA
      (maTwoForm (ContMDiffMap.const 1) 0 0 (ContMDiffMap.const 1) (ContMDiffMap.const (-2)))
      (pfaffian finrank_e2 (maTwoForm (ContMDiffMap.const 1) 0 0 (ContMDiffMap.const 1)
        (ContMDiffMap.const (-2)))) := by
    rw [pfaffian_maTwoForm, isNonDegenerateMA_maTwoForm_iff]
    intro z
    simp [const_cot_apply]
  have hLR : (lychaginRubtsovBilinForm finrank_e2
      (maTwoForm (ContMDiffMap.const 1) 0 0 (ContMDiffMap.const 1) (ContMDiffMap.const (-2)))
      volXY (dfSection halfNormSqMap x)).Nondegenerate := by
    rw [lychaginRubtsovBilinForm_maTwoForm_nondegenerate_iff]
    simp [const_cot_apply]
  have hPB : (pullbackLRBilinForm finrank_e2
      (maTwoForm (ContMDiffMap.const 1) 0 0 (ContMDiffMap.const 1) (ContMDiffMap.const (-2)))
      volXY halfNormSqMap x).Nondegenerate :=
    pullbackLRBilinForm_nondegenerate_of_isNonDegenerateMA hMA hND x
  have hT : pullbackHalfTrace (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) halfNormSqMap x =
      3 := by
    rw [pullbackHalfTrace_def, partialXX_halfNormSqMap, partialYY_halfNormSqMap]
    simp [const_cot_apply]
    norm_num
  have hΔ : pullbackReducedDiscr (ContMDiffMap.const 1) 0 0 (ContMDiffMap.const 1)
      (ContMDiffMap.const (-2)) halfNormSqMap x = 1 := by
    rw [pullbackReducedDiscr_def, hT, pfaffianExpr_def]
    simp [const_cot_apply]
    norm_num
  refine ⟨hMA, hND, hLR, hPB, hΔ, fun μ ↦ ?_⟩
  rw [hasEigenvalue_pullbackLRMatrix_iff_of_satisfiesMA hMA x μ, hT, hΔ, Real.sqrt_one]
  norm_num

/-! ### 5. Laplace Expression in the Eigenvalue Equation and 2D Laplace Monge-Ampère Equation -/

/-- The Laplacian trace term `2 D(df(x)) (f_{yy}(x) + f_{xx}(x))` in the characteristic polynomial
vanishes iff `D(df(x)) = 0` or `f_{xx}(x) + f_{yy}(x) = 0`. -/
theorem two_mul_D_mul_laplacian_eq_zero_iff
    (D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    2 * D (dfSection f x) * (partialYY f x + partialXX f x) = 0 ↔
      D (dfSection f x) = 0 ∨ partialXX f x + partialYY f x = 0 := by
  rw [mul_eq_zero, mul_eq_zero, add_comm (partialYY f x) (partialXX f x)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (h2 | hD) | hlap
    · norm_num at h2
    · exact Or.inl hD
    · exact Or.inr hlap
  · rcases h with hD | hlap
    · exact Or.inl (Or.inr hD)
    · exact Or.inr hlap

/-- The 2D Laplace equation `f_{xx} + f_{yy} = 0` on `E2` is the Monge–Ampère equation
`SatisfiesMongeAmpereEq (maTwoForm 1 0 1 0 0) f`. -/
theorem satisfiesMongeAmpereEq_laplace_iff (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    SatisfiesMongeAmpereEq (maTwoForm (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0) f ↔
      ∀ x : E2, partialXX f x + partialYY f x = 0 := by
  rw [satisfiesMongeAmpereEq_maTwoForm_iff]
  refine forall_congr' fun x ↦ ?_
  simp [const_cot_apply]

/-- In general, the Monge–Ampère equation `(df)^* α = 0` and the 2D Laplace Monge–Ampère equation
`f_{xx} + f_{yy} = 0` are distinct PDEs: `halfNormSqMap` solves `(df)^* α = 0` for
`α = maTwoForm 0 0 0 1 (-1)` (`det Hess(f) = 1`), whereas `f_{xx} + f_{yy} = 2 ≠ 0`. -/
theorem satisfiesMongeAmpereEq_distinct_from_laplace :
    SatisfiesMongeAmpereEq
        (maTwoForm 0 0 0 (ContMDiffMap.const 1) (ContMDiffMap.const (-1))) halfNormSqMap ∧
      ¬ SatisfiesMongeAmpereEq
        (maTwoForm (ContMDiffMap.const 1) 0 (ContMDiffMap.const 1) 0 0) halfNormSqMap := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesMongeAmpereEq_maTwoForm_iff]
    intro x
    simp [const_cot_apply, partialXX_halfNormSqMap, partialXY_halfNormSqMap,
      partialYY_halfNormSqMap]
  · rw [satisfiesMongeAmpereEq_laplace_iff, not_forall]
    refine ⟨0, ?_⟩
    rw [partialXX_halfNormSqMap, partialYY_halfNormSqMap]
    norm_num

end

end Papers.arxiv_2305_03579
