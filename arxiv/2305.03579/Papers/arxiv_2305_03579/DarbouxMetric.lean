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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Papers.arxiv_2305_03579.DarbouxCoords
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# Coordinate Monge-Ampère Equation and Pseudo-Riemannian Lychagin-Rubtsov Metric

Formalizes the coordinate Monge-Ampère PDE in Section 1 and the pseudo-Riemannian Lychagin-Rubtsov
metric $g_\alpha$ in the Section 2 preamble of `main.tex`
(`arXiv:2305.03579`): the Hessian matrix and coordinate Monge-Ampère PDE on $\mathbb{R}^2$, the
$4 \times 4$ Darboux matrix $G_\alpha$, determinant $\det G_\alpha = D^4$, isotropic vertical
tangent subspace $\mathrm{span}\{\partial_p, \partial_q\}$, signature $(2, 2)$ whenever $D \neq 0$
(Lemma 2.1), and packaging of $g_\alpha$ on any open subset $U \subseteq T^* \mathbb{R}^2$ where
$D \neq 0$ as a `TauCeti.Manifold.ContMDiffNondegenerateMetric`.

## Main declarations

- `Papers.arxiv_2305_03579.partialX`, `Papers.arxiv_2305_03579.partialY`,
  `Papers.arxiv_2305_03579.partialXX`, `Papers.arxiv_2305_03579.partialXY`,
  `Papers.arxiv_2305_03579.partialYY`, `Papers.arxiv_2305_03579.hessianMatrix2D`,
  `Papers.arxiv_2305_03579.det_hessianMatrix2D`,
  `Papers.arxiv_2305_03579.satisfiesMongeAmpereEq_maTwoForm_iff`,
  `Papers.arxiv_2305_03579.satisfiesMongeAmpereEq_zeroABC_iff`: partial derivatives, $2 \times 2$
  Hessian matrix, and coordinate 2D Monge-Ampère PDEs.
- `Papers.arxiv_2305_03579.lychaginRubtsovMatrix`,
  `Papers.arxiv_2305_03579.lychaginRubtsovMatrix_isSymm`,
  `Papers.arxiv_2305_03579.det_lychaginRubtsovMatrix`,
  `Papers.arxiv_2305_03579.det_lychaginRubtsovMatrix_ne_zero_iff`,
  `Papers.arxiv_2305_03579.lychaginRubtsovBilin_maTwoForm_darbouxBasis`: the matrix $G_\alpha$,
  its determinant $D^4$, and agreement with the intrinsic `lychaginRubtsovBilin`.
- `Papers.arxiv_2305_03579.lychaginRubtsovBilinForm_maTwoForm_isotropic_vertical`,
  `Papers.arxiv_2305_03579.lychaginRubtsovBilinForm_maTwoForm_nondegenerate_iff`,
  `Papers.arxiv_2305_03579.signature_lychaginRubtsovBilin_maTwoForm_of_ne_zero`: Lemma 2.1
  establishing signature $(2, 2)$ via the $2$-dimensional totally isotropic vertical subspace.
- `Papers.arxiv_2305_03579.contMDiff_lychaginRubtsovBilin_maTwoForm`,
  `Papers.arxiv_2305_03579.lychaginRubtsovMetric`,
  `Papers.arxiv_2305_03579.lychaginRubtsovMetric_apply`: smooth pseudo-Riemannian metric
  `ContMDiffNondegenerateMetric` on any open set $U \subseteq T^* \mathbb{R}^2$ with $D \neq 0$.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`):
  - Section 1: `hessianMatrix2D`, `det_hessianMatrix2D`,
    `satisfiesMongeAmpereEq_maTwoForm_iff`.
  - Section 2.1 & Section 4: `satisfiesMongeAmpereEq_zeroABC_iff`.
  - Section 2 preamble: `lychaginRubtsovMatrix`,
    `det_lychaginRubtsovMatrix`, `det_lychaginRubtsovMatrix_ne_zero_iff`,
    `lychaginRubtsovBilin_maTwoForm_darbouxBasis`,
    `lychaginRubtsovBilinForm_maTwoForm_isotropic_vertical`,
    `signature_lychaginRubtsovBilin_maTwoForm_of_ne_zero`, `lychaginRubtsovMetric`.

## Formalization Notes

None.
-/

public section

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace Papers.arxiv_2305_03579

noncomputable section

/-! ### 1. Base Partial Derivatives, Hessian Matrix, and Coordinate Monge-Ampère PDE -/

/-- First partial derivative `f_x` on `E2`. -/
def partialX (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) : ℝ := fderiv ℝ f x (e2Basis 0)

/-- First partial derivative `f_y` on `E2`. -/
def partialY (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) : ℝ := fderiv ℝ f x (e2Basis 1)

/-- Second partial derivative `f_{xx}` on `E2`. -/
def partialXX (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis 0)) x (e2Basis 0)

/-- Mixed second partial derivative `f_{xy}` (`∂_y ∂_x f`) on `E2`. -/
def partialXY (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis 0)) x (e2Basis 1)

/-- Mixed second partial derivative `f_{yx}` (`∂_x ∂_y f`) on `E2`. -/
def partialYX (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis 1)) x (e2Basis 0)

/-- Second partial derivative `f_{yy}` on `E2`. -/
def partialYY (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis 1)) x (e2Basis 1)

theorem partialX_def (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    partialX f x = fderiv ℝ f x (e2Basis 0) := by rfl

theorem partialY_def (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    partialY f x = fderiv ℝ f x (e2Basis 1) := by rfl

theorem partialXX_def (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    partialXX f x = fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis 0)) x (e2Basis 0) := by rfl

theorem partialXY_def (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    partialXY f x = fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis 0)) x (e2Basis 1) := by rfl

theorem partialYX_def (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    partialYX f x = fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis 1)) x (e2Basis 0) := by rfl

theorem partialYY_def (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    partialYY f x = fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis 1)) x (e2Basis 1) := by rfl

/-- Hessian matrix `[f_{ij}]` of a smooth function `f` on `E2`. -/
def hessianMatrix2D (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis j)) x (e2Basis i)

theorem hessianMatrix2D_def (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    hessianMatrix2D f x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis j)) x (e2Basis i) := by rfl

@[simp]
theorem hessianMatrix2D_apply (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) (i j : Fin 2) :
    hessianMatrix2D f x i j = fderiv ℝ (fun y ↦ fderiv ℝ f y (e2Basis j)) x (e2Basis i) := by rfl

private theorem differentiableAt_fderiv_smooth (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    DifferentiableAt ℝ (fderiv ℝ (f : E2 → ℝ)) x :=
  ((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := 1) (by simp)).differentiable
    (by simp) x

/-- Directional derivative of `y ↦ fderiv ℝ f y v` along `u` equals the second Fréchet derivative
evaluated on `(u, v)`. -/
theorem fderiv_apply_fderiv_eq (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x u v : E2) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
  exact congrArg (fun L : E2 →L[ℝ] ℝ ↦ L u) ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    (differentiableAt_fderiv_smooth f x).hasFDerivAt).fderiv

/-- Symmetry of mixed second partial derivatives `f_{xy} = f_{yx}` for smooth functions on `E2`. -/
theorem partialXY_eq_partialYX (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    partialXY f x = partialYX f x := by
  have hf : ContDiff ℝ ∞ (f : E2 → ℝ) := contMDiff_iff_contDiff.mp f.contMDiff
  have hsym := ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (e2Basis 1) (e2Basis 0)
  rw [partialXY_def, partialYX_def, fderiv_apply_fderiv_eq, fderiv_apply_fderiv_eq, hsym]

/-- Entries of `hessianMatrix2D f x` in `(x, y)` coordinates. -/
theorem hessianMatrix2D_eq_of (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    hessianMatrix2D f x =
      Matrix.of ![![partialXX f x, partialXY f x], ![partialXY f x, partialYY f x]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.isValue]
  · rfl
  · rw [Fin.zero_eta, Fin.mk_one, hessianMatrix2D_apply, ← partialYX_def]
    exact (partialXY_eq_partialYX f x).symm
  · rfl
  · rfl

/-- Symmetry of `hessianMatrix2D f x`. -/
theorem hessianMatrix2D_isSymm (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    (hessianMatrix2D f x).IsSymm := by
  rw [hessianMatrix2D_eq_of]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of the `2 × 2` Hessian matrix equals `f_{xx} f_{yy} - f_{xy}^2`. -/
theorem det_hessianMatrix2D (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    (hessianMatrix2D f x).det = partialXX f x * partialYY f x - (partialXY f x) ^ 2 := by
  rw [hessianMatrix2D_eq_of, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Manifold derivative of `dfSection f : E2 → CotangentE2` at `x` applied to `v : E2`. -/
theorem mfderiv_dfSection_apply (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x v : E2) :
    mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f) x v =
      (v, fderiv ℝ (fderiv ℝ f) x v) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ (f : E2 → ℝ)) x := differentiableAt_fderiv_smooth f x
  have hchart : writtenInExtChartAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x
      (dfSection f) = fun y ↦ (y, fderiv ℝ f y) := by
    funext y
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [TauCeti.CotangentBundle.extChartAt_apply]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, dfSection_proj]
    refine Prod.ext rfl ?_
    ext w
    dsimp only
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply, TangentBundle.symmL_model_space]
    exact (dfSection_snd_apply f y w).trans (congrArg (fun L : E2 →L[ℝ] ℝ ↦ L w) mfderiv_eq_fderiv)
  have hhas : HasMFDerivAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f) x
      ((ContinuousLinearMap.id ℝ E2).prod (fderiv ℝ (fderiv ℝ f) x)) := by
    refine ⟨((contMDiff_dfSection f) x).continuousAt, ?_⟩
    rw [hchart]
    exact (hasFDerivWithinAt_id x _).prodMk hdf.hasFDerivAt.hasFDerivWithinAt
  rw [hhas.mfderiv]; rfl

private theorem mpullback_dfSection_maTwoForm_apply
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    (TauCeti.SmoothForm.mpullback (dfSection f) (contMDiff_dfSection f)
        (maTwoForm A B C D E)).1 x ![e2Basis 0, e2Basis 1] =
      A (dfSection f x) * partialXX f x + 2 * B (dfSection f x) * partialXY f x +
        C (dfSection f x) * partialYY f x +
        D (dfSection f x) * (partialXX f x * partialYY f x - (partialXY f x) ^ 2) +
        E (dfSection f x) := by
  let b0 : TangentSpace 𝓘(ℝ, E2) x := e2Basis 0
  let b1 : TangentSpace 𝓘(ℝ, E2) x := e2Basis 1
  let u0 : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f x) :=
    (e2Basis 0, fderiv ℝ (fderiv ℝ f) x (e2Basis 0))
  let u1 : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f x) :=
    (e2Basis 1, fderiv ℝ (fderiv ℝ f) x (e2Basis 1))
  change (TauCeti.SmoothForm.mpullback (dfSection f) (contMDiff_dfSection f)
      (maTwoForm A B C D E)).1 x ![b0, b1] = _
  rw [TauCeti.SmoothForm.mpullback_apply]
  have hcomp : (fun i : Fin 2 ↦
      mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f) x (![b0, b1] i)) =
      ![u0, u1] := by
    ext i; fin_cases i <;> exact mfderiv_dfSection_apply f x _
  rw [hcomp, maTwoForm_apply]
  have hxx : u0.2 (e2Basis 0) = partialXX f x :=
    (fderiv_apply_fderiv_eq f x (e2Basis 0) (e2Basis 0)).symm
  have hxy : u1.2 (e2Basis 0) = partialXY f x :=
    (fderiv_apply_fderiv_eq f x (e2Basis 1) (e2Basis 0)).symm
  have hyx : u0.2 (e2Basis 1) = partialXY f x := by
    change fderiv ℝ (fderiv ℝ f) x (e2Basis 0) (e2Basis 1) = _
    rw [← fderiv_apply_fderiv_eq f x (e2Basis 0) (e2Basis 1)]
    exact (partialXY_eq_partialYX f x).symm
  have hyy : u1.2 (e2Basis 1) = partialYY f x :=
    (fderiv_apply_fderiv_eq f x (e2Basis 1) (e2Basis 1)).symm
  have hu0 : u0.1 = e2Basis 0 := rfl
  have hu1 : u1.1 = e2Basis 1 := rfl
  rw [hxx, hxy, hyx, hyy, hu0, hu1]
  simp only [e2Basis_zero_ofLp, e2Basis_one_ofLp]
  norm_num; ring

/-- Coordinate characterization of the Monge–Ampère equation `(df)^* α = 0` for
`α = maTwoForm A B C D E`:
`A f_{xx} + 2 B f_{xy} + C f_{yy} + D (f_{xx} f_{yy} - f_{xy}^2) + E = 0`. -/
theorem satisfiesMongeAmpereEq_maTwoForm_iff
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    SatisfiesMongeAmpereEq (maTwoForm A B C D E) f ↔
      ∀ x : E2,
        A (dfSection f x) * partialXX f x + 2 * B (dfSection f x) * partialXY f x +
          C (dfSection f x) * partialYY f x +
          D (dfSection f x) * (partialXX f x * partialYY f x - (partialXY f x) ^ 2) +
          E (dfSection f x) = 0 := by
  rw [satisfiesMongeAmpereEq_iff, Subtype.ext_iff, funext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [Submodule.coe_zero, Pi.zero_apply, ← mpullback_dfSection_maTwoForm_apply A B C D E f x]
  let ωx : E2 [⋀^Fin 2]→L[ℝ] ℝ := (TauCeti.SmoothForm.mpullback (dfSection f)
    (contMDiff_dfSection f) (maTwoForm A B C D E)).1 x
  have hb : (e2Basis.toBasis : Fin 2 → E2) = ![e2Basis 0, e2Basis 1] := by
    ext i; fin_cases i <;> simp
  change ωx = 0 ↔ ωx ![e2Basis 0, e2Basis 1] = 0
  rw [← ContinuousAlternatingMap.map_basis_eq_zero_iff ωx e2Basis.toBasis]
  exact (congrArg (fun g : Fin 2 → E2 ↦ ωx g = 0) hb).to_iff

/-- When `A = B = C = 0`, the Monge–Ampère equation `(df)^* α = 0` reduces to
`D(df(x)) * det(Hess(f)(x)) = -E(df(x))`. -/
theorem satisfiesMongeAmpereEq_zeroABC_iff
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    SatisfiesMongeAmpereEq (maTwoForm 0 0 0 D E) f ↔
      ∀ x : E2, D (dfSection f x) * (hessianMatrix2D f x).det = -E (dfSection f x) := by
  rw [satisfiesMongeAmpereEq_maTwoForm_iff]
  refine forall_congr' fun x ↦ ?_
  rw [det_hessianMatrix2D]
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul, mul_zero, zero_add]
  constructor <;> intro h <;> linarith

/-! ### 2. Lychagin-Rubtsov Matrix, Determinant, and Signature `(2, 2)` -/

/-- Matrix `G_α` of the Lychagin–Rubtsov metric for `maTwoForm A B C D E` in the Darboux basis
`(∂_x, ∂_y, ∂_p, ∂_q)`. -/
def lychaginRubtsovMatrix
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![2 * C z, -2 * B z, D z, 0], ![-2 * B z, 2 * A z, 0, D z],
    ![D z, 0, 0, 0], ![0, D z, 0, 0]]

/-- Definitional unfolding of `lychaginRubtsovMatrix`. -/
theorem lychaginRubtsovMatrix_def
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2) :
    lychaginRubtsovMatrix A B C D z = Matrix.of ![
      ![2 * C z, -2 * B z, D z, 0], ![-2 * B z, 2 * A z, 0, D z],
      ![D z, 0, 0, 0], ![0, D z, 0, 0]] := by rfl

/-- The Lychagin–Rubtsov matrix `G_α` is symmetric. -/
theorem lychaginRubtsovMatrix_isSymm
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2) : (lychaginRubtsovMatrix A B C D z).IsSymm := by
  rw [lychaginRubtsovMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of the Lychagin–Rubtsov matrix `G_α` equals `D^4`. -/
theorem det_lychaginRubtsovMatrix
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2) : (lychaginRubtsovMatrix A B C D z).det = (D z) ^ 4 := by
  rw [Matrix.det_succ_row _ 2, Fin.sum_univ_four]
  have h0 : lychaginRubtsovMatrix A B C D z 2 0 = D z := rfl
  have h1 : lychaginRubtsovMatrix A B C D z 2 1 = 0 := rfl
  have h2 : lychaginRubtsovMatrix A B C D z 2 2 = 0 := rfl
  have h3 : lychaginRubtsovMatrix A B C D z 2 3 = 0 := rfl
  rw [h1, h2, h3, h0, mul_zero, zero_mul, add_zero, mul_zero, zero_mul, add_zero,
    mul_zero, zero_mul, add_zero, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove, Fin.isValue, lychaginRubtsovMatrix_def,
    Matrix.of_apply]
  norm_num; ring

/-- The Lychagin–Rubtsov matrix `G_α` is invertible (`det G_α ≠ 0`) iff `D z ≠ 0`. -/
theorem det_lychaginRubtsovMatrix_ne_zero_iff
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2) : (lychaginRubtsovMatrix A B C D z).det ≠ 0 ↔ D z ≠ 0 := by
  rw [det_lychaginRubtsovMatrix, ne_eq, pow_eq_zero_iff (by norm_num), ne_eq]

private theorem curryLeft_two_apply {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    [TopologicalSpace E'] (w : E' [⋀^Fin 2]→L[ℝ] ℝ) (u v : E') :
    w.curryLeftTopological u ![v] = w ![u, v] := by
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]

/-- In the Darboux basis `(∂_x, ∂_y, ∂_p, ∂_q)`, the intrinsic bilinear form
`lychaginRubtsovBilin` for `maTwoForm A B C D E` and `volXY` evaluates to the matrix
`lychaginRubtsovMatrix A B C D` (independent of `E`). -/
theorem lychaginRubtsovBilin_maTwoForm_darbouxBasis
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) (z : CotangentE2)
    (i j : Fin 4) : lychaginRubtsovBilin finrank_e2 (maTwoForm A B C D E) volXY z
      (darbouxBasis z i) (darbouxBasis z j) = lychaginRubtsovMatrix A B C D z i j := by
  rw [lychaginRubtsovBilin_apply_eq_div finrank_e2 _ _ z (darbouxBasis z),
    wedge_symplecticForm_self_darbouxBasis, lychaginRubtsovMatrix_def]
  have hpt : lrPointwiseForm (maTwoForm A B C D E) volXY z (darbouxBasis z i) (darbouxBasis z j)
      (darbouxBasis z) = lrPointwiseForm (maTwoForm A B C D E) volXY z (darbouxBasis z i)
      (darbouxBasis z j)
      ![darbouxBasis z 0, darbouxBasis z 1, darbouxBasis z 2, darbouxBasis z 3] :=
    congrArg _ (FinVec.etaExpand_eq _).symm
  rw [hpt, lrPointwiseForm_def, ContinuousAlternatingMap.pairedWedge_mul_apply_two_two _ _
    (darbouxBasis z 0) (darbouxBasis z 1) (darbouxBasis z 2) (darbouxBasis z 3)]
  simp only [piVolXY_darbouxBasis, and_true, ↓reduceIte, mul_one]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.pairedWedge_apply_one_one,
    ContinuousLinearMap.mul_apply', curryLeft_two_apply, symplecticForm_darbouxBasis,
    maTwoForm_darbouxBasis]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit coordinate formula for `lychaginRubtsovBilin` of `maTwoForm A B C D E` on arbitrary
tangent vectors `u, v` at `z : CotangentE2` (independent of `E`). -/
theorem lychaginRubtsovBilin_maTwoForm_apply
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) (z : CotangentE2)
    (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    lychaginRubtsovBilin finrank_e2 (maTwoForm A B C D E) volXY z u v =
      2 * C z * (u.1.ofLp 0 * v.1.ofLp 0) -
        2 * B z * (u.1.ofLp 0 * v.1.ofLp 1 + u.1.ofLp 1 * v.1.ofLp 0) +
        2 * A z * (u.1.ofLp 1 * v.1.ofLp 1) +
        D z * (u.1.ofLp 0 * v.2 (e2Basis 0) + u.2 (e2Basis 0) * v.1.ofLp 0 +
          u.1.ofLp 1 * v.2 (e2Basis 1) + u.2 (e2Basis 1) * v.1.ofLp 1) := by
  rw [lychaginRubtsovBilin_sum_repr finrank_e2 _ _ z (darbouxBasis z) u v]
  simp only [Fin.sum_univ_four, Fin.isValue, darbouxBasis_repr_zero, darbouxBasis_repr_one,
    darbouxBasis_repr_two, darbouxBasis_repr_three, lychaginRubtsovBilin_maTwoForm_darbouxBasis,
    lychaginRubtsovMatrix_def, Matrix.of_apply, Matrix.cons_val]
  ring

/-- The vertical tangent fibre `span {∂_p, ∂_q}` is a `2`-dimensional totally isotropic subspace
for the Lychagin–Rubtsov bilinear form of `maTwoForm A B C D E`. -/
theorem lychaginRubtsovBilinForm_maTwoForm_isotropic_vertical
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2) :
    let V : Submodule ℝ (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :=
      Submodule.span ℝ {darbouxBasis z 2, darbouxBasis z 3}
    Module.finrank ℝ V = 2 ∧
      ∀ u ∈ V, ∀ v ∈ V,
        lychaginRubtsovBilinForm finrank_e2 (maTwoForm A B C D E) volXY z u v = 0 := by
  intro V
  have hli : LinearIndependent ℝ ![darbouxBasis z 2, darbouxBasis z 3] := by
    have hcomp : ![darbouxBasis z 2, darbouxBasis z 3] = (darbouxBasis z) ∘ ![2, 3] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp]; exact (darbouxBasis z).linearIndependent.comp _ (by decide)
  have hrange : ({darbouxBasis z 2, darbouxBasis z 3} :
      Set (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z)) =
      Set.range ![darbouxBasis z 2, darbouxBasis z 3] := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  have hV : V = Submodule.span ℝ (Set.range ![darbouxBasis z 2, darbouxBasis z 3]) :=
    congrArg (Submodule.span ℝ) hrange
  refine ⟨?_, fun u hu v hv ↦ ?_⟩
  · rw [hV, finrank_span_eq_card hli, Fintype.card_fin]
  · rw [Submodule.mem_span_pair] at hu hv
    obtain ⟨a₂, a₃, rfl⟩ := hu; obtain ⟨b₂, b₃, rfl⟩ := hv
    have h22 : lychaginRubtsovMatrix A B C D z 2 2 = 0 := rfl
    have h23 : lychaginRubtsovMatrix A B C D z 2 3 = 0 := rfl
    have h32 : lychaginRubtsovMatrix A B C D z 3 2 = 0 := rfl
    have h33 : lychaginRubtsovMatrix A B C D z 3 3 = 0 := rfl
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      lychaginRubtsovBilinForm_apply, lychaginRubtsovBilin_maTwoForm_darbouxBasis,
      h22, h23, h32, h33, mul_zero, add_zero]

/-- Non-degeneracy of the Lychagin–Rubtsov bilinear form of `maTwoForm A B C D E` holds at `z` iff
`D z ≠ 0`. -/
theorem lychaginRubtsovBilinForm_maTwoForm_nondegenerate_iff
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2) :
    (lychaginRubtsovBilinForm finrank_e2 (maTwoForm A B C D E) volXY z).Nondegenerate ↔
      D z ≠ 0 := by
  set gB := lychaginRubtsovBilinForm finrank_e2 (maTwoForm A B C D E) volXY z
  have hsym := lychaginRubtsovBilinForm_isSymm finrank_e2 (maTwoForm A B C D E) volXY z
  have hsep (hD : D z ≠ 0) : gB.SeparatingLeft := fun u hu ↦ by
    have eval_k (k : Fin 4) :
        ∑ j : Fin 4, (darbouxBasis z).repr u j * lychaginRubtsovMatrix A B C D z j k = 0 := by
      have h := hu (darbouxBasis z k)
      rw [← (darbouxBasis z).sum_repr u] at h
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, gB,
        lychaginRubtsovBilinForm_apply, lychaginRubtsovBilin_maTwoForm_darbouxBasis] using h
    have h0 : (darbouxBasis z).repr u 0 = 0 := by
      simpa [Fin.sum_univ_four, lychaginRubtsovMatrix_def, hD] using eval_k 2
    have h1 : (darbouxBasis z).repr u 1 = 0 := by
      simpa [Fin.sum_univ_four, lychaginRubtsovMatrix_def, hD] using eval_k 3
    have h2 : (darbouxBasis z).repr u 2 = 0 := by
      simpa [Fin.sum_univ_four, lychaginRubtsovMatrix_def, h0, h1, hD] using eval_k 0
    have h3 : (darbouxBasis z).repr u 3 = 0 := by
      simpa [Fin.sum_univ_four, lychaginRubtsovMatrix_def, h0, h1, hD] using eval_k 1
    rw [← (darbouxBasis z).sum_repr u, Fin.sum_univ_four, h0, h1, h2, h3]
    simp only [zero_smul, add_zero]
  refine ⟨fun h hD ↦ ?_,
      fun hD ↦ ⟨hsep hD, fun u hu ↦ hsep hD u fun w ↦ (hsym.eq u w).trans (hu w)⟩⟩
  have hker : ∀ w, gB (darbouxBasis z 2) w = 0 := fun w ↦ by
    rw [← (darbouxBasis z).sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul, gB, lychaginRubtsovBilinForm_apply,
      lychaginRubtsovBilin_maTwoForm_darbouxBasis]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    fin_cases j <;> simp [lychaginRubtsovMatrix_def, hD]
  exact (darbouxBasis z).ne_zero 2 (h.1 (darbouxBasis z 2) hker)

/-- **Lemma 2.1**: whenever `D z ≠ 0`, the Lychagin–Rubtsov metric of `maTwoForm A B C D E` is
non-degenerate with signature `(2, 2)`. -/
theorem signature_lychaginRubtsovBilin_maTwoForm_of_ne_zero
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    {z : CotangentE2} (hD : D z ≠ 0) :
    let Q := (lychaginRubtsovBilinForm finrank_e2 (maTwoForm A B C D E) volXY z).toQuadraticMap
    Q.Nondegenerate ∧ sigPos Q = 2 ∧ sigNeg Q = 2 := by
  intro Q
  have : FiniteDimensional ℝ (E2 →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap : (E2 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E2 →L[ℝ] ℝ).finiteDimensional
  have hdim_cot : Module.finrank ℝ (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) = 4 := by
    change Module.finrank ℝ (E2 × (E2 →L[ℝ] ℝ)) = 4
    rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, finrank_euclideanSpace_fin]
  have hnondegB := (lychaginRubtsovBilinForm_maTwoForm_nondegenerate_iff A B C D E z).mpr hD
  have hsym := lychaginRubtsovBilinForm_isSymm finrank_e2 (maTwoForm A B C D E) volXY z
  have hnondegQ : Q.Nondegenerate := by
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
      Submodule.eq_bot_iff]
    intro x hx; rw [LinearMap.mem_ker] at hx; refine hnondegB.1 x fun y ↦ ?_
    have hp := LinearMap.congr_fun hx y
    rw [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply] at hp
    have hpol : QuadraticMap.polar Q x y =
        2 * lychaginRubtsovBilinForm finrank_e2 (maTwoForm A B C D E) volXY z x y := by
      simp only [Q, QuadraticMap.polar, LinearMap.BilinMap.toQuadraticMap_apply, map_add,
        LinearMap.add_apply, hsym.eq y x]
      ring
    rw [hpol] at hp; exact (mul_eq_zero.mp hp).resolve_left two_ne_zero
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hnondegQ.radical_eq_bot, finrank_bot, add_zero, hdim_cot] at hsum
  obtain ⟨hVdim, hViso⟩ := lychaginRubtsovBilinForm_maTwoForm_isotropic_vertical A B C D E z
  have hle_pos := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) fun v hv ↦ by
    change (lychaginRubtsovBilinForm _ _ _ z).toQuadraticMap v ≤ 0
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hViso v hv v hv]
  have hle_neg := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) fun v hv ↦ by
    change -((lychaginRubtsovBilinForm _ _ _ z).toQuadraticMap v) ≤ 0
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hViso v hv v hv, neg_zero]
  rw [sigPos_neg] at hle_neg; rw [hVdim] at hle_pos hle_neg
  exact ⟨hnondegQ, by omega, by omega⟩

/-! ### 3. Packaging `g_α` as a Smooth Pseudo-Riemannian `ContMDiffNondegenerateMetric` -/

/-- Every point `z : CotangentE2` lies in the base set of the canonical tangent trivialization at
`z₀ : CotangentE2`. -/
theorem mem_baseSet_trivializationAt_cotangentE2 (z₀ z : CotangentE2) :
    z ∈ (trivializationAt (E2 × (E2 →L[ℝ] ℝ))
      (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))) z₀).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  simp [FiberBundle.chartedSpace_chartAt, hom_trivializationAt_source]

/-- The inverse canonical tangent trivialization on `CotangentE2` is the identity on the model
space `E2 × (E2 →L[ℝ] ℝ)`. -/
@[simp]
theorem trivializationAt_cotangentE2_symm (z₀ z : CotangentE2) (v : E2 × (E2 →L[ℝ] ℝ)) :
    (trivializationAt (E2 × (E2 →L[ℝ] ℝ))
      (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))) z₀).symm z v = v := by
  let I_cot := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)
  have hz_base : z ∈ (trivializationAt (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace I_cot) z₀).baseSet :=
    mem_baseSet_trivializationAt_cotangentE2 z₀ z
  rw [← (trivializationAt (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace I_cot) z₀).symmL_apply (R := ℝ)
    hz_base v]
  have hz_chart : z ∈ (chartAt (ModelProd E2 (E2 →L[ℝ] ℝ)) z₀).source := by
    simpa [TangentBundle.trivializationAt_baseSet] using hz_base
  rw [TangentBundle.symmL_trivializationAt (I := I_cot) hz_chart]
  have hrange : Set.range I_cot = Set.univ := ModelWithCorners.range_eq_univ I_cot
  rw [hrange, mfderivWithin_univ]
  have hwritten : writtenInExtChartAt 𝓘(ℝ, E2 × (E2 →L[ℝ] ℝ)) I_cot (extChartAt I_cot z₀ z)
      (extChartAt I_cot z₀).symm = id := by
    funext w
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [TauCeti.CotangentBundle.extChartAt_symm_apply z₀ w.2 (by simp),
      TauCeti.CotangentBundle.extChartAt_apply]
    ext1
    · simp
    · ext u
      simp only [TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
      rfl
  have hcont : ContinuousAt (extChartAt I_cot z₀).symm (extChartAt I_cot z₀ z) :=
    continuousAt_extChartAt_symm'' (I := I_cot) (x := z₀) (by
      rw [← extChartAt_source I_cot] at hz_chart
      exact (extChartAt I_cot z₀).map_source hz_chart)
  have hhas : HasMFDerivAt 𝓘(ℝ, E2 × (E2 →L[ℝ] ℝ)) I_cot (extChartAt I_cot z₀).symm
      (extChartAt I_cot z₀ z) (ContinuousLinearMap.id ℝ (E2 × (E2 →L[ℝ] ℝ))) := by
    refine ⟨hcont, ?_⟩
    rw [hwritten]
    exact hasFDerivWithinAt_id _ _
  rw [hhas.mfderiv]
  rfl

private def darbouxModelProj (i : Fin 4) : (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp darbouxModelEquiv.toContinuousLinearMap

private theorem contMDiff_lychaginRubtsovMatrix_entry
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) (i j : Fin 4) :
    ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun z ↦ lychaginRubtsovMatrix A B C D z i j) := by
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.isValue, lychaginRubtsovMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail]
  · exact contMDiff_const.mul C.contMDiff
  · exact contMDiff_const.mul B.contMDiff
  · exact D.contMDiff
  · exact contMDiff_const
  · exact contMDiff_const.mul B.contMDiff
  · exact contMDiff_const.mul A.contMDiff
  · exact contMDiff_const
  · exact D.contMDiff
  · exact D.contMDiff
  · exact contMDiff_const
  · exact contMDiff_const
  · exact contMDiff_const
  · exact contMDiff_const
  · exact D.contMDiff
  · exact contMDiff_const
  · exact contMDiff_const

/-- Total-space topology on the cotangent-modelled dual tangent bundle. -/
scoped instance instTopTangentDualCotangent {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M']
    [IsManifold (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 1 M'] :
    TopologicalSpace (TotalSpace ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
      fun x : M' ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))) ℝ (fun _ ↦ ℝ)

/-- Fiber-bundle structure on the cotangent-modelled dual tangent bundle. -/
scoped instance instFiberBundleTangentDualCotangent {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M']
    [IsManifold (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 1 M'] :
    FiberBundle ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
      (fun x : M' ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))) ℝ (fun _ ↦ ℝ)

/-- Vector-bundle structure on the cotangent-modelled dual tangent bundle. -/
scoped instance instVectorBundleTangentDualCotangent {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M']
    [IsManifold (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 1 M'] :
    VectorBundle ℝ ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
      (fun x : M' ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))) ℝ (fun _ ↦ ℝ)

/-- Total-space topology on the cotangent-modelled tangent bilinear-form bundle. -/
scoped instance instTopTangentBilinCotangent {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M']
    [IsManifold (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 1 M'] :
    TopologicalSpace (TotalSpace ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
      fun x : M' ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ]
        TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)))
    ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
    (fun x ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ] ℝ)

/-- Fiber-bundle structure on the cotangent-modelled tangent bilinear-form bundle. -/
scoped instance instFiberBundleTangentBilinCotangent {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M']
    [IsManifold (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 1 M'] :
    FiberBundle ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
      (fun x : M' ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ]
        TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)))
    ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
    (fun x ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ] ℝ)

/-- Vector-bundle structure on the cotangent-modelled tangent bilinear-form bundle. -/
scoped instance instVectorBundleTangentBilinCotangent {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M']
    [IsManifold (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 1 M'] :
    VectorBundle ℝ ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
      (fun x : M' ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ]
        TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)))
    ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
    (fun x ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ] ℝ)

private theorem darbouxBasis_repr_eq_darbouxModelProj (z : CotangentE2)
    (w : E2 × (E2 →L[ℝ] ℝ)) (i : Fin 4) :
    (darbouxBasis z).repr (w : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) i =
      darbouxModelProj i w := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      darbouxModelProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearEquiv.coe_coe, darbouxModelEquiv_apply, Matrix.cons_val]
  · exact darbouxBasis_repr_zero z w
  · exact darbouxBasis_repr_one z w
  · exact darbouxBasis_repr_two z w
  · exact darbouxBasis_repr_three z w

private theorem trivializationAt_lychaginRubtsovBilin_eq
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z₀ : CotangentE2) :
    (fun z : CotangentE2 ↦
      (trivializationAt ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
        (fun y : CotangentE2 ↦
          TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) y →L[ℝ]
            TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) y →L[ℝ] ℝ) z₀
        (TotalSpace.mk' _ z
          (lychaginRubtsovBilin finrank_e2 (maTwoForm A B C D E) volXY z))).2) =
      fun z : CotangentE2 ↦ ∑ i : Fin 4, ∑ j : Fin 4,
        (lychaginRubtsovMatrix A B C D z i j) •
          ((darbouxModelProj i).smulRight (darbouxModelProj j)) := by
  funext z
  rw [hom_trivializationAt_apply, ← TauCeti.Manifold.tangentBilinFormInCoordinates_def]
  dsimp only
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [TauCeti.Manifold.tangentBilinFormInCoordinates_apply z₀
      (mem_baseSet_trivializationAt_cotangentE2 z₀ z),
    trivializationAt_cotangentE2_symm, trivializationAt_cotangentE2_symm]
  refine (lychaginRubtsovBilin_sum_repr finrank_e2 _ _ z (darbouxBasis z) u v).trans ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, lychaginRubtsovBilin_maTwoForm_darbouxBasis]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [darbouxBasis_repr_eq_darbouxModelProj z u i, darbouxBasis_repr_eq_darbouxModelProj z v j]
  ring

/-- The ambient Lychagin–Rubtsov bilinear form field `z ↦ lychaginRubtsovBilin ... z` is smooth on
`CotangentE2`. -/
theorem contMDiff_lychaginRubtsovBilin_maTwoForm
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) :
    ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))
      ((𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)).prod
        𝓘(ℝ, (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ) z
        (lychaginRubtsovBilin finrank_e2 (maTwoForm A B C D E) volXY z)) := by
  intro z₀
  rw [Bundle.contMDiffAt_section_iff, trivializationAt_lychaginRubtsovBilin_eq A B C D E z₀]
  exact ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦
    ((contMDiff_lychaginRubtsovMatrix_entry A B C D i j).contMDiffAt).smul contMDiffAt_const

/-- The Lychagin–Rubtsov pseudo-Riemannian metric `g_α` packaged as a smooth nondegenerate metric
`TauCeti.Manifold.ContMDiffNondegenerateMetric` on any open subset `U : Opens CotangentE2` where
`D z ≠ 0`. -/
def lychaginRubtsovMetric
    (U : Opens CotangentE2)
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (hD : ∀ z : U, D z.1 ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (M := U) where
  toContMDiffSection :=
    ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (lychaginRubtsovBilin finrank_e2 (maTwoForm A B C D E) volXY) U,
      fun z ↦ TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
        ((contMDiff_lychaginRubtsovBilin_maTwoForm A B C D E) z.1)⟩
  symm z := by
    have key : (TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (lychaginRubtsovBilin finrank_e2 (maTwoForm A B C D E) volXY) U z).toBilinForm.IsSymm :=
      ⟨fun v w ↦ by
        simp only [ContinuousLinearMap.toBilinForm_apply,
          TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
        exact lychaginRubtsovBilin_symm finrank_e2 _ _ z.1 _ _⟩
    exact key
  nondegenerate z := by
    have hnd :
        (lychaginRubtsovBilinForm finrank_e2 (maTwoForm A B C D E) volXY z.1).Nondegenerate :=
      (lychaginRubtsovBilinForm_maTwoForm_nondegenerate_iff A B C D E z.1).mpr (hD z)
    have key : (TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (lychaginRubtsovBilin finrank_e2 (maTwoForm A B C D E) volXY) U
        z).toBilinForm.Nondegenerate := by
      convert hnd.congr
        (TauCeti.Manifold.tangentSpaceOpenEquiv
          (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z).symm.toLinearEquiv using 1
      ext v w
      simp only [ContinuousLinearMap.toBilinForm_apply,
        TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
        LinearMap.BilinForm.congr_apply, ContinuousLinearEquiv.toLinearEquiv_symm,
        LinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv,
        lychaginRubtsovBilinForm_apply]
    exact key

@[simp]
theorem lychaginRubtsovMetric_apply
    (U : Opens CotangentE2)
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (hD : ∀ z : U, D z.1 ≠ 0) (z : U)
    (v w : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    lychaginRubtsovMetric U A B C D E hD z v w =
      lychaginRubtsovBilin finrank_e2 (maTwoForm A B C D E) volXY z.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv
          (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z v)
        (TauCeti.Manifold.tangentSpaceOpenEquiv
          (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z w) := by
  exact TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply
    (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) _ U z v w

/-- `lychaginRubtsovMetric` is independent of the Monge–Ampère coefficient `E`. -/
theorem lychaginRubtsovMetric_indep_E
    (U : Opens CotangentE2)
    (A B C D E₁ E₂ : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (hD : ∀ z : U, D z.1 ≠ 0) :
    lychaginRubtsovMetric U A B C D E₁ hD = lychaginRubtsovMetric U A B C D E₂ hD := by
  ext z v w
  simp only [lychaginRubtsovMetric_apply, lychaginRubtsovBilin_maTwoForm_apply]

end

end Papers.arxiv_2305_03579
