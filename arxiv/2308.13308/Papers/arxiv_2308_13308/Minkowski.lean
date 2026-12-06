module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Papers.arxiv_2308_13308.Defs
public import Papers.arxiv_2308_13308.Curvature
public import Papers.arxiv_2308_13308.RicciCurvature
public import Papers.arxiv_2308_13308.FieldEquations

/-!
# Anisotropic Conformal Minkowski Spacetime

Formalizes Section 4 (lines 350--415 of `apssamp.tex`) under standard Lean
axioms from *Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime*
(`arXiv:2308.13308v1`). The auxiliary separated ansatz and thermodynamic metric law
(lines 417--443) are formalized in `Papers.arxiv_2308_13308.MinkowskiAnsatz`.

## Main declarations and source correspondence

* **4D Minkowski base metric (`η = diag(1, -1, -1, -1)`, lines 354--360)**: `minkowskiPlusMinus`,
  `minkowskiPlusMinus_isSymm`, `minkowskiPlusMinus_nondegenerate`,
  `metricMatrix_minkowskiPlusMinus`, `metricInv_minkowskiPlusMinus`,
  `baseChristoffel_minkowskiPlusMinus`, `cartanNonlinearConn_minkowskiPlusMinus`,
  `baseRiemannK_minkowskiPlusMinus`, `baseRicci_minkowskiPlusMinus`,
  `baseScalarK_minkowskiPlusMinus`.
* **Curvature, Ricci, and scalar evaluations (lines 362--378)**: `horizCurvR_minkowskiPlusMinus`,
  `mixedCurvR_minkowskiPlusMinus`, `horizCurvS_minkowskiPlusMinus`, `vertCurvS_minkowskiPlusMinus`,
  `horizRicci_minkowskiPlusMinus`, `vertRicci_minkowskiPlusMinus`,
  `horizScalarR_minkowskiPlusMinus`, `vertScalarS_minkowskiPlusMinus`,
  `bundleScalarR_minkowskiPlusMinus`, `paperMinkowskiR`, `paperMinkowskiS`, and the
  direction-only `f(y)` results (`horizCurvR_minkowskiPlusMinus_vertOnly`,
  `horizRicci_minkowskiPlusMinus_vertOnly`, `horizScalarR_minkowskiPlusMinus_vertOnly`,
  `vertOnly_nonflat_witness`).
* **Fluid stress tensors and field equations (lines 380--415)**: `diagFluidStress`,
  `satisfiesBundleFieldEqs_minkowski_offdiag`, `satisfiesBundleFieldEqs_minkowski_diag`,
  `satisfiesBundleFieldEqs_minkowski_spatial_diff`, `paperFlatFieldLHS`, `paperFlatFieldRHS`,
  `paperFlatFieldEquations`, `paperFlatFieldEquations_spatial_diff`.

See `README.md#formalization-notes` for discrepancies in the paper's `4D` Ricci/scalar
formulas and stated diagonal field equations.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology

/-! ### 1. Four-Dimensional Minkowski Metric and Flat Base Geometry -/

section BaseMinkowski

/-- Four-dimensional Minkowski bilinear form with signature `diag(1, -1, -1, -1)`
on `EuclideanSpace ℝ (Fin 4)`, defined as `-TauCeti.Manifold.minkowskiBilin4CLM`. -/
@[nolint defsWithUnderscore]
def minkowskiPlusMinus :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  -TauCeti.Manifold.minkowskiBilin4CLM

/-- Definitional formula for `minkowskiPlusMinus`. -/
theorem minkowskiPlusMinus_def :
    minkowskiPlusMinus = -TauCeti.Manifold.minkowskiBilin4CLM := by rfl

/-- Coordinate evaluation of `minkowskiPlusMinus`. -/
@[simp]
theorem minkowskiPlusMinus_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    minkowskiPlusMinus u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  rw [minkowskiPlusMinus_def, neg_apply, neg_apply, TauCeti.Manifold.minkowskiBilin4CLM_apply]
  ring

/-- Symmetry of `minkowskiPlusMinus.toBilinForm`, derived from
`TauCeti.Manifold.minkowskiBilin4CLM_isSymm`. -/
theorem minkowskiPlusMinus_isSymm : minkowskiPlusMinus.toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  rw [minkowskiPlusMinus_def]
  change -TauCeti.Manifold.minkowskiBilin4CLM.toBilinForm u v =
    -TauCeti.Manifold.minkowskiBilin4CLM.toBilinForm v u
  rw [TauCeti.Manifold.minkowskiBilin4CLM_isSymm.eq u v]

/-- Nondegeneracy of `minkowskiPlusMinus.toBilinForm`, derived from
`TauCeti.Manifold.minkowskiBilin4CLM_nondegenerate`. -/
theorem minkowskiPlusMinus_nondegenerate : minkowskiPlusMinus.toBilinForm.Nondegenerate := by
  have ⟨hL, hR⟩ := TauCeti.Manifold.minkowskiBilin4CLM_nondegenerate
  refine ⟨fun u hu ↦ hL u fun v ↦ ?_, fun v hv ↦ hR v fun u ↦ ?_⟩
  · have h := hu v
    rw [minkowskiPlusMinus_def] at h
    change -TauCeti.Manifold.minkowskiBilin4CLM.toBilinForm u v = 0 at h
    exact neg_eq_zero.mp h
  · have h := hv u
    rw [minkowskiPlusMinus_def] at h
    change -TauCeti.Manifold.minkowskiBilin4CLM.toBilinForm u v = 0 at h
    exact neg_eq_zero.mp h

/-- Coordinate matrix of `fun _ ↦ minkowskiPlusMinus` equals `diag(1, -1, -1, -1)`. -/
theorem metricMatrix_minkowskiPlusMinus (x : EuclideanSpace ℝ (Fin 4)) :
    metricMatrix (fun _ ↦ minkowskiPlusMinus) x = Matrix.diagonal ![1, -1, -1, -1] := by
  ext i j
  simp only [metricMatrix_apply, minkowskiPlusMinus_apply, PiLp.single_apply,
    Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Entrywise coordinate formula for `metricMatrix (fun _ ↦ minkowskiPlusMinus)`. -/
theorem metricMatrix_minkowskiPlusMinus_apply (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    metricMatrix (fun _ ↦ minkowskiPlusMinus) x i j =
      Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) i j := by
  rw [metricMatrix_minkowskiPlusMinus]

/-- Inverse coordinate matrix of `fun _ ↦ minkowskiPlusMinus` equals `diag(1, -1, -1, -1)`. -/
theorem metricInv_minkowskiPlusMinus (x : EuclideanSpace ℝ (Fin 4)) :
    metricInv (fun _ ↦ minkowskiPlusMinus) x = Matrix.diagonal ![1, -1, -1, -1] := by
  rw [metricInv_def, metricMatrix_minkowskiPlusMinus]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Entrywise coordinate formula for `metricInv (fun _ ↦ minkowskiPlusMinus)`. -/
@[simp]
theorem metricInv_minkowskiPlusMinus_apply (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    metricInv (fun _ ↦ minkowskiPlusMinus) x i j =
      Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) i j := by
  rw [metricInv_minkowskiPlusMinus]

/-- Vanishing of the base Christoffel symbols for the constant 4D Minkowski metric. -/
theorem baseChristoffel_minkowskiPlusMinus
    (x : EuclideanSpace ℝ (Fin 4)) (lam mu nu : Fin 4) :
    baseChristoffel (fun _ ↦ minkowskiPlusMinus) x lam mu nu = 0 :=
  baseChristoffel_const minkowskiPlusMinus x lam mu nu

/-- Vanishing of the Cartan nonlinear connection for the constant 4D Minkowski metric. -/
theorem cartanNonlinearConn_minkowskiPlusMinus
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a kappa : Fin 4) :
    cartanNonlinearConn (fun _ ↦ minkowskiPlusMinus) p a kappa = 0 := by
  simp [cartanNonlinearConn_def, baseChristoffel_minkowskiPlusMinus]

/-- Vanishing of the base Riemann curvature tensor for the constant 4D Minkowski metric. -/
theorem baseRiemannK_minkowskiPlusMinus
    (x : EuclideanSpace ℝ (Fin 4)) (nu mu rho sigma : Fin 4) :
    baseRiemannK (fun _ ↦ minkowskiPlusMinus) x nu mu rho sigma = 0 := by
  simp [baseRiemannK_def, FinslerGeometry.partialDeriv_apply, baseChristoffel_minkowskiPlusMinus]

/-- Vanishing of the base Ricci tensor for the constant 4D Minkowski metric. -/
theorem baseRicci_minkowskiPlusMinus (x : EuclideanSpace ℝ (Fin 4)) (nu rho : Fin 4) :
    baseRicci (fun _ ↦ minkowskiPlusMinus) x nu rho = 0 := by
  simp [baseRicci_def, baseRiemannK_minkowskiPlusMinus]

/-- Vanishing of the base scalar curvature for the constant 4D Minkowski metric. -/
theorem baseScalarK_minkowskiPlusMinus (x : EuclideanSpace ℝ (Fin 4)) :
    baseScalarK (fun _ ↦ minkowskiPlusMinus) x = 0 := by
  simp [baseScalarK_def, baseRicci_minkowskiPlusMinus]

end BaseMinkowski

/-! ### 2. Curvature, Ricci, and Scalar Evaluations on Conformal Minkowski Spacetime -/

section ConformalMinkowskiCurvature

private lemma horizPartial_horizPartial_comm {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ p) (a b : Fin n) :
    horizPartial (horizPartial φ a) b p = horizPartial (horizPartial φ b) a p := by
  have h2 : ContDiffAt ℝ 2 (fun z ↦ φ (z, p.2)) p.1 :=
    hφ.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ φ (z, p.2))) p.1 :=
    (h2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcalc (r s : Fin n) : horizPartial (horizPartial φ r) s p =
      fderiv ℝ (fderiv ℝ (fun z ↦ φ (z, p.2))) p.1
        (EuclideanSpace.single s 1) (EuclideanSpace.single r 1) := by
    rw [horizPartial_apply]
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)
    have hcomp : (fun z ↦ horizPartial φ r (z, p.2)) =
        ev ∘ fderiv ℝ (fun z ↦ φ (z, p.2)) := by
      ext z; rw [horizPartial_apply]; rfl
    rw [hcomp, (ev.hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv]; rfl
  rw [hcalc a b, hcalc b a]; exact (h2.isSymmSndFDerivAt (by simp)).eq _ _

private lemma vertPartial_vertPartial_comm_pair {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 (fun w ↦ φ (p.1, w)) p.2) (a b : Fin n) :
    vertPartial (vertPartial φ a) b p = vertPartial (vertPartial φ b) a p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ φ (p.1, w))) p.2 :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcalc (r s : Fin n) : vertPartial (vertPartial φ r) s p =
      fderiv ℝ (fderiv ℝ (fun w ↦ φ (p.1, w))) p.2
        (EuclideanSpace.single s 1) (EuclideanSpace.single r 1) := by
    rw [vertPartial_apply]
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)
    have hcomp : (fun w ↦ vertPartial φ r (p.1, w)) =
        ev ∘ fderiv ℝ (fun w ↦ φ (p.1, w)) := by
      ext w; rw [vertPartial_apply]; rfl
    rw [hcomp, (ev.hasFDerivAt.comp p.2 hd.hasFDerivAt).fderiv]; rfl
  rw [hcalc a b, hcalc b a]; exact (hφ.isSymmSndFDerivAt (by simp)).eq _ _

private lemma contDiffAt_right_of_pair {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ p) : ContDiffAt ℝ 2 (fun w ↦ φ (p.1, w)) p.2 :=
  hφ.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

private lemma partialDeriv_metricMatrix_minkowski (x : EuclideanSpace ℝ (Fin 4)) (a b c : Fin 4) :
    FinslerGeometry.partialDeriv (fun z ↦ metricMatrix (fun _ ↦ minkowskiPlusMinus) z a b)
      x c = 0 := by
  have heq : (fun z ↦ metricMatrix (fun _ ↦ minkowskiPlusMinus) z a b) =
      fun _ ↦ Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) a b := by
    ext z; exact metricMatrix_minkowskiPlusMinus_apply z a b
  rw [heq, FinslerGeometry.partialDeriv_apply, fderiv_const_apply]; rfl

private lemma partialDeriv_metricInv_minkowski (x : EuclideanSpace ℝ (Fin 4)) (a b c : Fin 4) :
    FinslerGeometry.partialDeriv (fun z ↦ metricInv (fun _ ↦ minkowskiPlusMinus) z a b)
      x c = 0 := by
  have heq : (fun z ↦ metricInv (fun _ ↦ minkowskiPlusMinus) z a b) =
      fun _ ↦ Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) a b := by
    ext z; exact metricInv_minkowskiPlusMinus_apply z a b
  rw [heq, FinslerGeometry.partialDeriv_apply, fderiv_const_apply]; rfl

/-- Adapted horizontal covariant Hessian reduces to coordinate second partial derivatives for the
4D Minkowski metric with vanishing nonlinear connection. -/
theorem horizCovDerivF_minkowskiPlusMinus
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (rho nu : Fin 4) :
    horizCovDerivF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p rho nu =
      horizPartial (horizPartial f nu) rho p := by
  simp [horizCovDerivF_def, baseChristoffel_minkowskiPlusMinus]

/-- Coordinate evaluation of the horizontal d'Alembertian `□_H f` on 4D Minkowski spacetime. -/
theorem horizLaplacianF_minkowskiPlusMinus
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p =
      horizPartial (horizPartial f 0) 0 p - horizPartial (horizPartial f 1) 1 p -
        horizPartial (horizPartial f 2) 2 p - horizPartial (horizPartial f 3) 3 p := by
  simp only [horizLaplacianF_def, metricInv_minkowskiPlusMinus_apply,
    horizCovDerivF_minkowskiPlusMinus, Fin.sum_univ_four, Matrix.diagonal_apply]
  norm_num; ring

/-- Coordinate evaluation of the horizontal gradient norm squared `|∇_H f|²` on 4D Minkowski
spacetime. -/
theorem horizGradSqF_minkowskiPlusMinus
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p =
      horizPartial f 0 p ^ 2 - horizPartial f 1 p ^ 2 -
        horizPartial f 2 p ^ 2 - horizPartial f 3 p ^ 2 := by
  simp only [horizGradSqF_def, metricInv_minkowskiPlusMinus_apply, adaptedDeriv_zero,
    Fin.sum_univ_four, Matrix.diagonal_apply]
  norm_num; ring

/-- Coordinate evaluation of the vertical d'Alembertian `□_V f` on 4D Minkowski spacetime. -/
theorem vertLaplacianF_minkowskiPlusMinus
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p =
      vertPartial (vertPartial f 0) 0 p - vertPartial (vertPartial f 1) 1 p -
        vertPartial (vertPartial f 2) 2 p - vertPartial (vertPartial f 3) 3 p := by
  simp only [vertLaplacianF_def, metricInv_minkowskiPlusMinus_apply,
    Fin.sum_univ_four, Matrix.diagonal_apply]
  norm_num; ring

/-- Coordinate evaluation of the vertical gradient norm squared `|∇_V f|²` on 4D Minkowski
spacetime. -/
theorem vertGradSqF_minkowskiPlusMinus
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p =
      vertPartial f 0 p ^ 2 - vertPartial f 1 p ^ 2 -
        vertPartial f 2 p ^ 2 - vertPartial f 3 p ^ 2 := by
  simp only [vertGradSqF_def, metricInv_minkowskiPlusMinus_apply,
    Fin.sum_univ_four, Matrix.diagonal_apply]
  norm_num; ring

/-- Exact horizontal curvature d-tensor `R_ν^μ_{ρσ}` for the conformal 4D Minkowski bundle metric
with vanishing nonlinear connection. -/
theorem horizCurvR_minkowskiPlusMinus
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) (nu mu rho sigma : Fin 4) :
    horizCurvR (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p nu mu rho sigma =
      2⁻¹ * (((if mu = rho then (1 : ℝ) else 0) * horizPartial (horizPartial f nu) sigma p -
            (if mu = sigma then 1 else 0) * horizPartial (horizPartial f nu) rho p) +
          ∑ lam : Fin 4,
            (Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) nu sigma *
                Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) mu lam *
                horizPartial (horizPartial f lam) rho p -
              Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) nu rho *
                Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) mu lam *
                horizPartial (horizPartial f lam) sigma p)) +
        4⁻¹ * (((if mu = sigma then (1 : ℝ) else 0) * horizPartial f rho p -
            (if mu = rho then 1 else 0) * horizPartial f sigma p) * horizPartial f nu p +
          ∑ lam : Fin 4,
            (Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) nu rho * horizPartial f sigma p -
              Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) nu sigma *
                horizPartial f rho p) *
            Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) mu lam * horizPartial f lam p +
          ((if mu = rho then 1 else 0) *
              Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) sigma nu -
            (if mu = sigma then 1 else 0) *
              Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) rho nu) *
            horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p) := by
  have hsymm : ∀ᶠ _ in 𝓝 p.1, minkowskiPlusMinus.toBilinForm.IsSymm :=
    Filter.Eventually.of_forall fun _ ↦ minkowskiPlusMinus_isSymm
  have hN : ∀ _ _ : Fin 4, DifferentiableAt ℝ (fun _ :
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (0 : ℝ)) p :=
    fun _ _ ↦ differentiableAt_const _
  rw [horizCurvR_eq_decomp (fun _ _ _ ↦ 0) contDiffAt_const hsymm minkowskiPlusMinus_nondegenerate
      hf hN, baseRiemannK_minkowskiPlusMinus, zero_add, curvDecompL_def, curvDecompM_def]
  have had : ∀ k : Fin 4, adaptedDeriv (fun _ _ _ ↦ 0) f k = horizPartial f k := fun k ↦ by
    ext q; exact adaptedDeriv_zero f k q
  have hnl (c : Fin 4) : nonlinIntegrability (fun _ _ _ ↦ 0) p c rho sigma = 0 := by
    simp [nonlinIntegrability_def, adaptedDeriv_zero, horizPartial_apply]
  simp_rw [had, adaptedDeriv_zero, partialDeriv_metricMatrix_minkowski,
    partialDeriv_metricInv_minkowski, baseChristoffel_minkowskiPlusMinus, hnl]
  rw [horizPartial_horizPartial_comm hf rho sigma, sub_self, mul_zero]
  simp only [horizGradSqF_def, metricInv_minkowskiPlusMinus_apply,
    metricMatrix_minkowskiPlusMinus_apply, adaptedDeriv_zero, sub_self, zero_mul, mul_zero,
    add_zero, Finset.sum_const_zero]

/-- Vanishing of the mixed horizontal-vertical curvature d-tensor `R_b^a_{ρσ}` for the conformal
4D Minkowski bundle metric with vanishing nonlinear connection. -/
theorem mixedCurvR_minkowskiPlusMinus
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) (b a rho sigma : Fin 4) :
    mixedCurvR (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p b a rho sigma = 0 := by
  have hN : ∀ _ _ : Fin 4, ContDiffAt ℝ 2 (fun _ :
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (0 : ℝ)) p :=
    fun _ _ ↦ contDiffAt_const
  rw [mixedCurvR_eq_decomp (fun _ _ _ ↦ 0) contDiffAt_const minkowskiPlusMinus_isSymm
    minkowskiPlusMinus_nondegenerate hf hN]
  have hTildeL : curvDecompTildeL (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p
      b a rho sigma = 0 := by
    have had : ∀ k : Fin 4, adaptedDeriv (fun _ _ _ ↦ 0) f k = horizPartial f k := fun k ↦ by
      ext q; exact adaptedDeriv_zero f k q
    have hvp (x : Fin 4) (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
        vertPartial (fun _ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (0 : ℝ))
          x q = 0 := by simp [vertPartial_apply]
    have hnl (c : Fin 4) : nonlinIntegrability (fun _ _ _ ↦ 0) p c rho sigma = 0 := by
      simp [nonlinIntegrability_def, adaptedDeriv_zero, horizPartial_apply]
    rw [curvDecompTildeL_def]
    simp_rw [had, adaptedDeriv_zero, partialDeriv_metricMatrix_minkowski,
      partialDeriv_metricInv_minkowski, hvp, hnl]
    rw [horizPartial_horizPartial_comm hf rho sigma]; simp [horizPartial_apply]
  have hTildeM : curvDecompTildeM (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p
      b a rho sigma = 0 := by
    have hvp (x : Fin 4) :
        vertPartial (fun _ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (0 : ℝ))
          x p = 0 := by simp [vertPartial_apply]
    rw [curvDecompTildeM_def]
    simp only [hvp, partialDeriv_metricMatrix_minkowski, mul_zero, zero_mul, sub_self, add_zero,
      Finset.sum_const_zero]
  rw [hTildeL, hTildeM, mul_zero, mul_zero, add_zero]

/-- Vanishing of the mixed vertical-horizontal curvature d-tensor `S_ν^μ_{ab}` for the conformal
4D Minkowski bundle metric. -/
theorem horizCurvS_minkowskiPlusMinus
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) (nu mu a b : Fin 4) :
    horizCurvS f p nu mu a b = 0 :=
  horizCurvS_eq_zero (contDiffAt_right_of_pair hf) nu mu a b

/-- Exact vertical curvature d-tensor `S_b^a_{cd}` for the conformal 4D Minkowski bundle
metric. -/
theorem vertCurvS_minkowskiPlusMinus
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) (b a c d : Fin 4) :
    vertCurvS (fun _ ↦ minkowskiPlusMinus) f p b a c d =
      2⁻¹ * (((if a = c then (1 : ℝ) else 0) * vertPartial (vertPartial f b) d p -
            (if a = d then 1 else 0) * vertPartial (vertPartial f b) c p) +
          ∑ e : Fin 4,
            (Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) b d *
                Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) a e *
                vertPartial (vertPartial f e) c p -
              Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) b c *
                Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) a e *
                vertPartial (vertPartial f e) d p)) +
        4⁻¹ * (((if a = d then (1 : ℝ) else 0) * vertPartial f b p * vertPartial f c p -
            (if a = c then 1 else 0) * vertPartial f b p * vertPartial f d p) +
          ((if a = c then 1 else 0) *
              Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) d b -
            (if a = d then 1 else 0) *
              Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) c b) *
            vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p +
          ∑ e : Fin 4,
            (Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) b c *
                Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) a e *
                vertPartial f d p * vertPartial f e p -
              Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) b d *
                Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) a e *
                vertPartial f c p * vertPartial f e p)) := by
  rw [vertCurvS_eq_decomp minkowskiPlusMinus_isSymm minkowskiPlusMinus_nondegenerate
    (contDiffAt_right_of_pair hf)]
  simp only [metricMatrix_minkowskiPlusMinus_apply, metricInv_minkowskiPlusMinus_apply,
    vertGradSqF_def]

/-- Exact 4D horizontal Ricci curvature tensor `R_{νρ}` for the conformal Minkowski bundle metric
with vanishing nonlinear connection. -/
theorem horizRicci_minkowskiPlusMinus
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) (nu rho : Fin 4) :
    horizRicci (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p nu rho =
      -horizPartial (horizPartial f rho) nu p -
        2⁻¹ * Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) nu rho *
          horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
        2⁻¹ * horizPartial f nu p * horizPartial f rho p -
        2⁻¹ * Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) nu rho *
          horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p := by
  have hsymm : ∀ᶠ _ in 𝓝 p.1, minkowskiPlusMinus.toBilinForm.IsSymm :=
    Filter.Eventually.of_forall fun _ ↦ minkowskiPlusMinus_isSymm
  have hN : ∀ _ _ : Fin 4, DifferentiableAt ℝ (fun _ :
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (0 : ℝ)) p :=
    fun _ _ ↦ differentiableAt_const _
  rw [horizRicci_eq_decomp (fun _ _ _ ↦ 0) contDiffAt_const hsymm
      minkowskiPlusMinus_nondegenerate hf hN,
    repairedRicciL_eq_symmCore (fun _ _ _ ↦ 0) hsymm hf hN, repairedRicciM_def,
    baseRicci_minkowskiPlusMinus, horizCovDerivF_minkowskiPlusMinus,
    metricMatrix_minkowskiPlusMinus_apply, adaptedDeriv_zero, adaptedDeriv_zero,
    horizPartial_horizPartial_comm hf nu rho]
  norm_num; ring

/-- Off-diagonal evaluation (`ν ≠ ρ`) of the horizontal Ricci tensor on conformal 4D Minkowski
spacetime. -/
theorem horizRicci_minkowskiPlusMinus_of_ne
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) {nu rho : Fin 4} (hne : nu ≠ rho) :
    horizRicci (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p nu rho =
      -horizPartial (horizPartial f rho) nu p +
        2⁻¹ * horizPartial f nu p * horizPartial f rho p := by
  rw [horizRicci_minkowskiPlusMinus hf nu rho, Matrix.diagonal_apply_ne _ hne]; ring

/-- Exact 4D vertical Ricci curvature tensor `S_{bc}` for the conformal Minkowski bundle
metric. -/
theorem vertRicci_minkowskiPlusMinus
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) (b c : Fin 4) :
    vertRicci (fun _ ↦ minkowskiPlusMinus) f p b c =
      -vertPartial (vertPartial f c) b p -
        2⁻¹ * Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) b c *
          vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p +
        2⁻¹ * vertPartial f b p * vertPartial f c p -
        2⁻¹ * Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) b c *
          vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p := by
  have hrf := contDiffAt_right_of_pair hf
  rw [vertRicci_eq_decomp minkowskiPlusMinus_isSymm minkowskiPlusMinus_nondegenerate hrf,
    metricMatrix_minkowskiPlusMinus_apply, vertPartial_vertPartial_comm_pair hrf b c]
  norm_num; ring

/-- Off-diagonal evaluation (`b ≠ c`) of the vertical Ricci tensor on conformal 4D Minkowski
spacetime. -/
theorem vertRicci_minkowskiPlusMinus_of_ne
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) {b c : Fin 4} (hne : b ≠ c) :
    vertRicci (fun _ ↦ minkowskiPlusMinus) f p b c =
      -vertPartial (vertPartial f c) b p + 2⁻¹ * vertPartial f b p * vertPartial f c p := by
  rw [vertRicci_minkowskiPlusMinus hf b c, Matrix.diagonal_apply_ne _ hne]; ring

/-- Exact 4D horizontal scalar curvature `R` for the conformal Minkowski bundle metric. -/
theorem horizScalarR_minkowskiPlusMinus
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) :
    horizScalarR (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p =
      Real.exp (-f p) *
        (-3 * horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p -
          (3 / 2 : ℝ) * horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p) := by
  rw [horizScalarR_eq_decomp (fun _ _ _ ↦ 0) contDiffAt_const
      (Filter.Eventually.of_forall fun _ ↦ minkowskiPlusMinus_isSymm)
      minkowskiPlusMinus_nondegenerate hf (fun _ _ ↦ differentiableAt_const _),
    baseScalarK_minkowskiPlusMinus]
  norm_num

/-- Exact 4D vertical scalar curvature `S` for the conformal Minkowski bundle metric. -/
theorem vertScalarS_minkowskiPlusMinus
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) :
    vertScalarS (fun _ ↦ minkowskiPlusMinus) f p =
      Real.exp (-f p) *
        (-3 * vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p -
          (3 / 2 : ℝ) * vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p) := by
  rw [vertScalarS_eq_decomp minkowskiPlusMinus_isSymm minkowskiPlusMinus_nondegenerate
    (contDiffAt_right_of_pair hf)]
  norm_num

/-- Exact 4D total bundle scalar curvature `ℛ = R + S` for the conformal Minkowski bundle
metric. -/
theorem bundleScalarR_minkowskiPlusMinus
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) :
    bundleScalarR (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p =
      Real.exp (-f p) *
        (-3 * (horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
            vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p) -
          (3 / 2 : ℝ) * (horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
            vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p)) := by
  rw [bundleScalarR_def, horizScalarR_minkowskiPlusMinus hf, vertScalarS_minkowskiPlusMinus hf]
  ring

/-- Paper's stated 4D horizontal scalar curvature formula `(3/4) e^{-f} (-2 □_H f + |∇_H f|²)`. -/
@[nolint defsWithUnderscore]
def paperMinkowskiR
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (3 / 4 : ℝ) * Real.exp (-f p) *
    (-2 * horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
      horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p)

/-- Definitional formula for `paperMinkowskiR`. -/
theorem paperMinkowskiR_def
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperMinkowskiR f p =
      (3 / 4 : ℝ) * Real.exp (-f p) *
        (-2 * horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
          horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p) := by rfl

/-- Paper's stated 4D vertical scalar curvature formula `(3/4) e^{-f} (-2 □_V f + |∇_V f|²)`. -/
@[nolint defsWithUnderscore]
def paperMinkowskiS
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (3 / 4 : ℝ) * Real.exp (-f p) *
    (-2 * vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p +
      vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p)

/-- Definitional formula for `paperMinkowskiS`. -/
theorem paperMinkowskiS_def
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperMinkowskiS f p =
      (3 / 4 : ℝ) * Real.exp (-f p) *
        (-2 * vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p +
          vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p) := by rfl

/-- `paperMinkowskiS` coincides with the 4D specialization of `paperVertScalarS`. -/
theorem paperMinkowskiS_eq_paperVertScalarS
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperMinkowskiS f p = paperVertScalarS (fun _ ↦ minkowskiPlusMinus) f p := by
  rw [paperMinkowskiS_def, paperVertScalarS_eq]; norm_num; ring

/-- For a purely direction-dependent conformal factor `f(x, y) = f₁(y)`, the horizontal curvature
tensor vanishes identically. -/
theorem horizCurvR_minkowskiPlusMinus_vertOnly
    (f₁ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (nu mu rho sigma : Fin 4) :
    horizCurvR (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) (fun q ↦ f₁ q.2) p
      nu mu rho sigma = 0 := by
  have had (k : Fin 4) (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      adaptedDeriv (fun _ _ _ ↦ 0) (fun r ↦ f₁ r.2) k q = 0 := by
    simp [adaptedDeriv_zero, horizPartial_apply]
  have hdL (a b c : Fin 4) (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      dConnL (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) (fun r ↦ f₁ r.2) q a b c = 0 := by
    simp [dConnL_def, baseChristoffel_minkowskiPlusMinus, had]
  have hnl (c : Fin 4) : nonlinIntegrability (fun _ _ _ ↦ 0) p c rho sigma = 0 := by
    simp [nonlinIntegrability_def, adaptedDeriv_zero, horizPartial_apply]
  rw [horizCurvR_def]
  simp_rw [hdL, hnl, mul_zero, sub_self, Finset.sum_const_zero]
  simp [adaptedDeriv_zero, horizPartial_apply]

/-- For a purely direction-dependent conformal factor `f(x, y) = f₁(y)`, the horizontal Ricci
tensor vanishes identically. -/
theorem horizRicci_minkowskiPlusMinus_vertOnly
    (f₁ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (nu rho : Fin 4) :
    horizRicci (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) (fun q ↦ f₁ q.2) p nu rho = 0 := by
  rw [horizRicci_def]
  exact Finset.sum_eq_zero fun mu _ ↦ horizCurvR_minkowskiPlusMinus_vertOnly f₁ p nu mu rho mu

/-- For a purely direction-dependent conformal factor `f(x, y) = f₁(y)`, the horizontal scalar
curvature vanishes identically. -/
theorem horizScalarR_minkowskiPlusMinus_vertOnly
    (f₁ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    horizScalarR (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) (fun q ↦ f₁ q.2) p = 0 := by
  rw [horizScalarR_def]
  exact Finset.sum_eq_zero fun nu _ ↦ Finset.sum_eq_zero fun rho _ ↦ by
    rw [horizRicci_minkowskiPlusMinus_vertOnly, mul_zero]

/-- Concrete direction-only non-flat witness `f(x, y) = (y 0)²` at `(0, 0)`: the horizontal
scalar curvature vanishes while the vertical Ricci and scalar curvatures are nonzero. -/
theorem vertOnly_nonflat_witness :
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ (q.2 0) ^ 2
    horizScalarR (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f (0, 0) = 0 ∧
      vertScalarS (fun _ ↦ minkowskiPlusMinus) f (0, 0) = -6 ∧
      vertScalarS (fun _ ↦ minkowskiPlusMinus) f (0, 0) ≠ 0 ∧
      vertRicci (fun _ ↦ minkowskiPlusMinus) f (0, 0) 0 0 = -3 ∧
      vertRicci (fun _ ↦ minkowskiPlusMinus) f (0, 0) 0 0 ≠ 0 := by
  let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ (q.2 0) ^ 2
  have hf : ContDiffAt ℝ 2 f (0, 0) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd).pow 2).contDiffAt
  have hv_all (a : Fin 4) (w : EuclideanSpace ℝ (Fin 4)) :
      vertPartial f a (0, w) = if a = 0 then 2 * w 0 else 0 := by
    have hfd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) ↦ f (0, u))
        ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) w := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w 0) (w 0) := by
        simpa [pow_one] using hasDerivAt_pow 2 (w 0)
      exact hd.comp_hasFDerivAt w (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
    rw [vertPartial_apply, hfd.fderiv]
    simp only [smul_apply, EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
    by_cases ha : a = 0 <;> simp [ha, eq_comm]
  have hv0 (a : Fin 4) : vertPartial f a (0, 0) = 0 := by
    rw [hv_all a 0]; simp
  have hv2 (a b : Fin 4) :
      vertPartial (vertPartial f a) b (0, 0) = if a = 0 ∧ b = 0 then 2 else 0 := by
    rw [vertPartial_apply]
    have hfun : (fun w ↦ vertPartial f a (0, w)) =
        fun w ↦ if a = 0 then 2 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) w else 0 := by
      ext w; exact hv_all a w
    change fderiv ℝ (fun w ↦ vertPartial f a (0, w)) 0 (EuclideanSpace.single b 1) = _
    rw [hfun]
    by_cases ha : a = 0
    · subst ha
      have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦
            2 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) w)
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.const_mul 2
      simp only [↓reduceIte, true_and]
      rw [hfd.fderiv]
      simp only [smul_apply, EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
      by_cases hb : b = 0 <;> simp [hb, eq_comm]
    · simp [ha]
  have hvlap : vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f (0, 0) = 2 := by
    rw [vertLaplacianF_minkowskiPlusMinus]; simp only [hv2]; norm_num
  have hvgrad : vertGradSqF (fun _ ↦ minkowskiPlusMinus) f (0, 0) = 0 := by
    rw [vertGradSqF_minkowskiPlusMinus]; simp only [hv0]; norm_num
  have hS : vertScalarS (fun _ ↦ minkowskiPlusMinus) f (0, 0) = -6 := by
    rw [vertScalarS_minkowskiPlusMinus hf, hvlap, hvgrad]
    change Real.exp (-((0 : ℝ) ^ 2)) * (-3 * 2 - 3 / 2 * 0) = -6; norm_num
  have hR00 : vertRicci (fun _ ↦ minkowskiPlusMinus) f (0, 0) 0 0 = -3 := by
    rw [vertRicci_minkowskiPlusMinus hf 0 0, hv2 0 0, hv0 0, hvlap, hvgrad]; norm_num
  refine ⟨horizScalarR_minkowskiPlusMinus_vertOnly (fun y ↦ (y 0) ^ 2) (0, 0),
    hS, by rw [hS]; norm_num, hR00, by rw [hR00]; norm_num⟩

end ConformalMinkowskiCurvature

/-! ### 3. Fluid Energy-Momentum Tensor and Field Equations -/

section FluidFieldEquations

/-- Diagonal fluid energy-momentum matrix `diag(a, b, b, b)`. -/
@[nolint defsWithUnderscore]
def diagFluidStress (a b : ℝ) : Fin 4 → Fin 4 → ℝ := Matrix.diagonal ![a, b, b, b]

/-- Definitional formula for `diagFluidStress`. -/
theorem diagFluidStress_def (a b : ℝ) :
    diagFluidStress a b = Matrix.diagonal ![a, b, b, b] := by rfl

/-- Temporal diagonal entry of `diagFluidStress`. -/
@[simp]
theorem diagFluidStress_zero_zero (a b : ℝ) : diagFluidStress a b 0 0 = a := by
  simp [diagFluidStress_def]

/-- Spatial diagonal entries (`i ≠ 0`) of `diagFluidStress`. -/
theorem diagFluidStress_spatial_diag (a b : ℝ) {i : Fin 4} (hi : i ≠ 0) :
    diagFluidStress a b i i = b := by
  rw [diagFluidStress_def]
  fin_cases i <;> first | exact absurd rfl hi | simp

/-- Off-diagonal entries (`i ≠ j`) of `diagFluidStress` vanish. -/
@[simp]
theorem diagFluidStress_of_ne (a b : ℝ) {i j : Fin 4} (hne : i ≠ j) :
    diagFluidStress a b i j = 0 := by
  simp [diagFluidStress_def, Matrix.diagonal_apply_ne _ hne]

/-- Off-diagonal horizontal Einstein d-tensor on conformal 4D Minkowski spacetime. -/
theorem horizEinsteinTensor_minkowskiPlusMinus_of_ne
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) {mu nu : Fin 4} (hne : mu ≠ nu) :
    horizEinsteinTensor (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p mu nu =
      -horizPartial (horizPartial f mu) nu p +
        2⁻¹ * horizPartial f mu p * horizPartial f nu p := by
  rw [horizEinsteinTensor_def, horizRicci_minkowskiPlusMinus_of_ne hf hne,
    conformalMetricMatrix_apply, metricMatrix_minkowskiPlusMinus_apply,
    Matrix.diagonal_apply_ne _ hne, horizPartial_horizPartial_comm hf mu nu]
  ring

/-- Off-diagonal vertical Einstein d-tensor on conformal 4D Minkowski spacetime. -/
theorem vertEinsteinTensor_minkowskiPlusMinus_of_ne
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) {a b : Fin 4} (hne : a ≠ b) :
    vertEinsteinTensor (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p a b =
      -vertPartial (vertPartial f a) b p + 2⁻¹ * vertPartial f a p * vertPartial f b p := by
  rw [vertEinsteinTensor_def, vertRicci_minkowskiPlusMinus_of_ne hf hne,
    conformalMetricMatrix_apply, metricMatrix_minkowskiPlusMinus_apply,
    Matrix.diagonal_apply_ne _ hne,
    vertPartial_vertPartial_comm_pair (contDiffAt_right_of_pair hf) a b]
  ring

/-- Exact off-diagonal field equations `2 ∂_μ ∂_ν f = ∂_μ f ∂_ν f` (`μ ≠ ν`) and
`2 ∂̄_a ∂̄_b f = ∂̄_a f ∂̄_b f` (`a ≠ b`) deduced from the bundle Einstein field equations with
diagonal fluid energy-momentum tensors. -/
theorem satisfiesBundleFieldEqs_minkowski_offdiag
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {ρ pH φ pV : ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hfe : SatisfiesBundleFieldEqs (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p
      (diagFluidStress ρ pH) (diagFluidStress φ pV)) :
    (∀ ⦃mu nu : Fin 4⦄, mu ≠ nu →
      2 * horizPartial (horizPartial f mu) nu p = horizPartial f mu p * horizPartial f nu p) ∧
    (∀ ⦃a b : Fin 4⦄, a ≠ b →
      2 * vertPartial (vertPartial f a) b p = vertPartial f a p * vertPartial f b p) := by
  obtain ⟨hH, hV⟩ := (satisfiesBundleFieldEqs_iff _ _ _ _ _ _).mp hfe
  refine ⟨fun mu nu hne ↦ ?_, fun a b hne ↦ ?_⟩
  · have h := hH mu nu
    rw [horizEinsteinTensor_minkowskiPlusMinus_of_ne hf hne, diagFluidStress_of_ne ρ pH hne] at h
    linarith
  · have h := hV a b
    rw [vertEinsteinTensor_minkowskiPlusMinus_of_ne hf hne, diagFluidStress_of_ne φ pV hne] at h
    linarith

private lemma horizEinsteinTensor_minkowskiPlusMinus_diag
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) (mu : Fin 4) :
    horizEinsteinTensor (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p mu mu =
      -horizPartial (horizPartial f mu) mu p + 2⁻¹ * horizPartial f mu p ^ 2 +
        Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) mu mu *
          (horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
            (3 / 2 : ℝ) * vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p +
            (1 / 4 : ℝ) * horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
            (3 / 4 : ℝ) * vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p) := by
  have hexp : Real.exp (-f p) * Real.exp (f p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [horizEinsteinTensor_def, horizRicci_minkowskiPlusMinus hf mu mu,
    bundleScalarR_minkowskiPlusMinus hf, conformalMetricMatrix_apply,
    metricMatrix_minkowskiPlusMinus_apply]
  linear_combination (Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) mu mu *
    ((3 / 2 : ℝ) * (horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
      vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p) +
      (3 / 4 : ℝ) * (horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
        vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p))) * hexp

private lemma vertEinsteinTensor_minkowskiPlusMinus_diag
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f p) (a : Fin 4) :
    vertEinsteinTensor (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p a a =
      -vertPartial (vertPartial f a) a p + 2⁻¹ * vertPartial f a p ^ 2 +
        Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) a a *
          ((3 / 2 : ℝ) * horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
            vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p +
            (3 / 4 : ℝ) * horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
            (1 / 4 : ℝ) * vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p) := by
  have hexp : Real.exp (-f p) * Real.exp (f p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [vertEinsteinTensor_def, vertRicci_minkowskiPlusMinus hf a a,
    bundleScalarR_minkowskiPlusMinus hf, conformalMetricMatrix_apply,
    metricMatrix_minkowskiPlusMinus_apply]
  linear_combination (Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) a a *
    ((3 / 2 : ℝ) * (horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
      vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p) +
      (3 / 4 : ℝ) * (horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
        vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p))) * hexp

private lemma minkowski_spatial_diag_entry (k : Fin 4) (hk : k ≠ 0) :
    Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) k k = -1 := by
  fin_cases k <;> first | exact absurd rfl hk | simp

/-- Exact diagonal field equations for the conformal 4D Minkowski bundle metric with fluid
energy-momentum tensors `diag(ρ, -e^f pr, -e^f pr, -e^f pr)` and
`diag(φ, -e^f ps, -e^f ps, -e^f ps)`. -/
theorem satisfiesBundleFieldEqs_minkowski_diag
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {ρ pr φ ps : ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hfe : SatisfiesBundleFieldEqs (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p
      (diagFluidStress ρ (-Real.exp (f p) * pr))
      (diagFluidStress φ (-Real.exp (f p) * ps))) :
    (-(horizPartial (horizPartial f 1) 1 p + horizPartial (horizPartial f 2) 2 p +
          horizPartial (horizPartial f 3) 3 p) +
        (3 / 4 : ℝ) * horizPartial f 0 p ^ 2 -
        (1 / 4 : ℝ) * (horizPartial f 1 p ^ 2 + horizPartial f 2 p ^ 2 +
          horizPartial f 3 p ^ 2) +
        (3 / 2 : ℝ) * vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p +
        (3 / 4 : ℝ) * vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p = ρ) ∧
    (∀ ⦃i : Fin 4⦄, i ≠ 0 →
      -horizPartial (horizPartial f i) i p + 2⁻¹ * horizPartial f i p ^ 2 -
        (horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
          (3 / 2 : ℝ) * vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p +
          (1 / 4 : ℝ) * horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
          (3 / 4 : ℝ) * vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p) = -Real.exp (f p) * pr) ∧
    (-(vertPartial (vertPartial f 1) 1 p + vertPartial (vertPartial f 2) 2 p +
          vertPartial (vertPartial f 3) 3 p) +
        (3 / 4 : ℝ) * vertPartial f 0 p ^ 2 -
        (1 / 4 : ℝ) * (vertPartial f 1 p ^ 2 + vertPartial f 2 p ^ 2 +
          vertPartial f 3 p ^ 2) +
        (3 / 2 : ℝ) * horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
        (3 / 4 : ℝ) * horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p = φ) ∧
    (∀ ⦃i : Fin 4⦄, i ≠ 0 →
      -vertPartial (vertPartial f i) i p + 2⁻¹ * vertPartial f i p ^ 2 -
        ((3 / 2 : ℝ) * horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
          vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f p +
          (3 / 4 : ℝ) * horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p +
          (1 / 4 : ℝ) * vertGradSqF (fun _ ↦ minkowskiPlusMinus) f p) = -Real.exp (f p) * ps) := by
  obtain ⟨hH, hV⟩ := (satisfiesBundleFieldEqs_iff _ _ _ _ _ _).mp hfe
  refine ⟨?_, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · have h := hH 0 0
    rw [horizEinsteinTensor_minkowskiPlusMinus_diag hf 0, horizLaplacianF_minkowskiPlusMinus,
      horizGradSqF_minkowskiPlusMinus, diagFluidStress_zero_zero] at h
    simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero] at h; linarith
  · have h := hH i i
    rw [horizEinsteinTensor_minkowskiPlusMinus_diag hf i, minkowski_spatial_diag_entry i hi,
      diagFluidStress_spatial_diag ρ (-Real.exp (f p) * pr) hi] at h; linarith
  · have h := hV 0 0
    rw [vertEinsteinTensor_minkowskiPlusMinus_diag hf 0, vertLaplacianF_minkowskiPlusMinus,
      vertGradSqF_minkowskiPlusMinus, diagFluidStress_zero_zero] at h
    simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero] at h; linarith
  · have h := hV i i
    rw [vertEinsteinTensor_minkowskiPlusMinus_diag hf i, minkowski_spatial_diag_entry i hi,
      diagFluidStress_spatial_diag φ (-Real.exp (f p) * ps) hi] at h; linarith

/-- Spatial difference equations `2 (f_{ii} - f_{jj}) = f_i² - f_j²` for `i, j ∈ {1, 2, 3}`
in both the horizontal and vertical sectors, deduced from the bundle Einstein field equations. -/
theorem satisfiesBundleFieldEqs_minkowski_spatial_diff
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {ρ pH φ pV : ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hfe : SatisfiesBundleFieldEqs (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f p
      (diagFluidStress ρ pH) (diagFluidStress φ pV)) :
    (∀ ⦃i j : Fin 4⦄, i ≠ 0 → j ≠ 0 →
      2 * (horizPartial (horizPartial f i) i p - horizPartial (horizPartial f j) j p) =
        horizPartial f i p ^ 2 - horizPartial f j p ^ 2) ∧
    (∀ ⦃i j : Fin 4⦄, i ≠ 0 → j ≠ 0 →
      2 * (vertPartial (vertPartial f i) i p - vertPartial (vertPartial f j) j p) =
        vertPartial f i p ^ 2 - vertPartial f j p ^ 2) := by
  obtain ⟨hH, hV⟩ := (satisfiesBundleFieldEqs_iff _ _ _ _ _ _).mp hfe
  refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
  · have h1 := hH i i
    have h2 := hH j j
    rw [horizEinsteinTensor_minkowskiPlusMinus_diag hf i, minkowski_spatial_diag_entry i hi,
      diagFluidStress_spatial_diag ρ pH hi] at h1
    rw [horizEinsteinTensor_minkowskiPlusMinus_diag hf j, minkowski_spatial_diag_entry j hj,
      diagFluidStress_spatial_diag ρ pH hj] at h2
    linarith
  · have h1 := hV i i
    have h2 := hV j j
    rw [vertEinsteinTensor_minkowskiPlusMinus_diag hf i, minkowski_spatial_diag_entry i hi,
      diagFluidStress_spatial_diag φ pV hi] at h1
    rw [vertEinsteinTensor_minkowskiPlusMinus_diag hf j, minkowski_spatial_diag_entry j hj,
      diagFluidStress_spatial_diag φ pV hj] at h2
    linarith

/-- Left-hand sides of the paper's eight stated diagonal flat-base field equations. -/
@[nolint defsWithUnderscore]
def paperFlatFieldLHS
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : Fin 8 → ℝ
  | 0 => 6 * (horizPartial (horizPartial f 1) 1 p + horizPartial (horizPartial f 2) 2 p +
        horizPartial (horizPartial f 3) 3 p) -
      3 * (horizPartial f 1 p ^ 2 + horizPartial f 2 p ^ 2 + horizPartial f 3 p ^ 2)
  | 1 => 6 * (horizPartial (horizPartial f 0) 0 p - horizPartial (horizPartial f 1) 1 p -
        horizPartial (horizPartial f 2) 2 p) +
      3 * (-(horizPartial f 0 p ^ 2) + horizPartial f 1 p ^ 2 + horizPartial f 2 p ^ 2)
  | 2 => 6 * (horizPartial (horizPartial f 0) 0 p - horizPartial (horizPartial f 2) 2 p -
        horizPartial (horizPartial f 3) 3 p) +
      3 * (-(horizPartial f 0 p ^ 2) + horizPartial f 2 p ^ 2 + horizPartial f 3 p ^ 2)
  | 3 => 6 * (horizPartial (horizPartial f 0) 0 p - horizPartial (horizPartial f 1) 1 p -
        horizPartial (horizPartial f 3) 3 p) +
      3 * (-(horizPartial f 0 p ^ 2) + horizPartial f 1 p ^ 2 + horizPartial f 3 p ^ 2)
  | 4 => 6 * (vertPartial (vertPartial f 1) 1 p + vertPartial (vertPartial f 2) 2 p +
        vertPartial (vertPartial f 3) 3 p) -
      3 * (vertPartial f 1 p ^ 2 + vertPartial f 2 p ^ 2 + vertPartial f 3 p ^ 2)
  | 5 => 6 * (vertPartial (vertPartial f 0) 0 p - vertPartial (vertPartial f 1) 1 p -
        vertPartial (vertPartial f 2) 2 p) +
      3 * (-(vertPartial f 0 p ^ 2) + vertPartial f 1 p ^ 2 + vertPartial f 2 p ^ 2)
  | 6 => 6 * (vertPartial (vertPartial f 0) 0 p - vertPartial (vertPartial f 2) 2 p -
        vertPartial (vertPartial f 3) 3 p) +
      3 * (-(vertPartial f 0 p ^ 2) + vertPartial f 2 p ^ 2 + vertPartial f 3 p ^ 2)
  | 7 => 6 * (vertPartial (vertPartial f 0) 0 p - vertPartial (vertPartial f 1) 1 p -
        vertPartial (vertPartial f 3) 3 p) +
      3 * (-(vertPartial f 0 p ^ 2) + vertPartial f 1 p ^ 2 + vertPartial f 3 p ^ 2)

/-- Coordinate evaluation of `paperFlatFieldLHS`. -/
theorem paperFlatFieldLHS_apply
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (k : Fin 8) :
    paperFlatFieldLHS f p k = match k with
      | 0 => 6 * (horizPartial (horizPartial f 1) 1 p + horizPartial (horizPartial f 2) 2 p +
            horizPartial (horizPartial f 3) 3 p) -
          3 * (horizPartial f 1 p ^ 2 + horizPartial f 2 p ^ 2 + horizPartial f 3 p ^ 2)
      | 1 => 6 * (horizPartial (horizPartial f 0) 0 p - horizPartial (horizPartial f 1) 1 p -
            horizPartial (horizPartial f 2) 2 p) +
          3 * (-(horizPartial f 0 p ^ 2) + horizPartial f 1 p ^ 2 + horizPartial f 2 p ^ 2)
      | 2 => 6 * (horizPartial (horizPartial f 0) 0 p - horizPartial (horizPartial f 2) 2 p -
            horizPartial (horizPartial f 3) 3 p) +
          3 * (-(horizPartial f 0 p ^ 2) + horizPartial f 2 p ^ 2 + horizPartial f 3 p ^ 2)
      | 3 => 6 * (horizPartial (horizPartial f 0) 0 p - horizPartial (horizPartial f 1) 1 p -
            horizPartial (horizPartial f 3) 3 p) +
          3 * (-(horizPartial f 0 p ^ 2) + horizPartial f 1 p ^ 2 + horizPartial f 3 p ^ 2)
      | 4 => 6 * (vertPartial (vertPartial f 1) 1 p + vertPartial (vertPartial f 2) 2 p +
            vertPartial (vertPartial f 3) 3 p) -
          3 * (vertPartial f 1 p ^ 2 + vertPartial f 2 p ^ 2 + vertPartial f 3 p ^ 2)
      | 5 => 6 * (vertPartial (vertPartial f 0) 0 p - vertPartial (vertPartial f 1) 1 p -
            vertPartial (vertPartial f 2) 2 p) +
          3 * (-(vertPartial f 0 p ^ 2) + vertPartial f 1 p ^ 2 + vertPartial f 2 p ^ 2)
      | 6 => 6 * (vertPartial (vertPartial f 0) 0 p - vertPartial (vertPartial f 2) 2 p -
            vertPartial (vertPartial f 3) 3 p) +
          3 * (-(vertPartial f 0 p ^ 2) + vertPartial f 2 p ^ 2 + vertPartial f 3 p ^ 2)
      | 7 => 6 * (vertPartial (vertPartial f 0) 0 p - vertPartial (vertPartial f 1) 1 p -
            vertPartial (vertPartial f 3) 3 p) +
          3 * (-(vertPartial f 0 p ^ 2) + vertPartial f 1 p ^ 2 + vertPartial f 3 p ^ 2) := by
  fin_cases k <;> rfl

/-- Right-hand sides of the paper's eight stated diagonal flat-base field equations. -/
@[nolint defsWithUnderscore]
def paperFlatFieldRHS
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (ρ pH φ pV : ℝ) : Fin 8 → ℝ
  | 0 => 10 * ρ - 2 * φ + 6 * Real.exp (f p) * (pH + pV)
  | 1 | 2 | 3 => 2 * (ρ + φ) - 6 * Real.exp (f p) * (pH - pV)
  | 4 => 10 * φ - 2 * ρ + 6 * Real.exp (f p) * (pH + pV)
  | 5 | 6 | 7 => 2 * (ρ + φ) + 6 * Real.exp (f p) * (pH - pV)

/-- Coordinate evaluation of `paperFlatFieldRHS`. -/
theorem paperFlatFieldRHS_apply
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (ρ pH φ pV : ℝ) (k : Fin 8) :
    paperFlatFieldRHS f p ρ pH φ pV k = match k with
      | 0 => 10 * ρ - 2 * φ + 6 * Real.exp (f p) * (pH + pV)
      | 1 | 2 | 3 => 2 * (ρ + φ) - 6 * Real.exp (f p) * (pH - pV)
      | 4 => 10 * φ - 2 * ρ + 6 * Real.exp (f p) * (pH + pV)
      | 5 | 6 | 7 => 2 * (ρ + φ) + 6 * Real.exp (f p) * (pH - pV) := by
  fin_cases k <;> rfl

/-- Predicate asserting that all eight stated diagonal flat-base field equations hold. -/
@[nolint defsWithUnderscore]
def paperFlatFieldEquations
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (ρ pH φ pV : ℝ) : Prop :=
  ∀ k : Fin 8, paperFlatFieldLHS f p k = paperFlatFieldRHS f p ρ pH φ pV k

/-- Definitional formula for `paperFlatFieldEquations`. -/
theorem paperFlatFieldEquations_def
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (ρ pH φ pV : ℝ) :
    paperFlatFieldEquations f p ρ pH φ pV =
      (∀ k : Fin 8, paperFlatFieldLHS f p k = paperFlatFieldRHS f p ρ pH φ pV k) := by rfl

/-- Unfolding equivalence for `paperFlatFieldEquations`. -/
@[simp]
theorem paperFlatFieldEquations_iff
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (ρ pH φ pV : ℝ) :
    paperFlatFieldEquations f p ρ pH φ pV ↔
      ∀ k : Fin 8, paperFlatFieldLHS f p k = paperFlatFieldRHS f p ρ pH φ pV k := Iff.rfl

/-- The six spatial difference equations also follow directly from `paperFlatFieldEquations`. -/
theorem paperFlatFieldEquations_spatial_diff
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {ρ pH φ pV : ℝ}
    (hfe : paperFlatFieldEquations f p ρ pH φ pV) :
    (∀ ⦃i j : Fin 4⦄, i ≠ 0 → j ≠ 0 →
      2 * (horizPartial (horizPartial f i) i p - horizPartial (horizPartial f j) j p) =
        horizPartial f i p ^ 2 - horizPartial f j p ^ 2) ∧
    (∀ ⦃i j : Fin 4⦄, i ≠ 0 → j ≠ 0 →
      2 * (vertPartial (vertPartial f i) i p - vertPartial (vertPartial f j) j p) =
        vertPartial f i p ^ 2 - vertPartial f j p ^ 2) := by
  have h01 := hfe 1; have h02 := hfe 2; have h03 := hfe 3
  have h05 := hfe 5; have h06 := hfe 6; have h07 := hfe 7
  dsimp only [paperFlatFieldLHS, paperFlatFieldRHS] at h01 h02 h03 h05 h06 h07
  have hne0 : ∀ k : Fin 4, k ≠ 0 → k = 1 ∨ k = 2 ∨ k = 3 := by decide
  refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩ <;>
    rcases hne0 i hi with rfl | rfl | rfl <;>
    rcases hne0 j hj with rfl | rfl | rfl <;> linarith

end FluidFieldEquations

end Papers.arxiv_2308_13308
