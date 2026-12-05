module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Amari, Takeru Matsuda,
   "Information Geometry of Wasserstein Statistics on Shapes and Affine Deformations",
   arXiv:2307.12508, https://arxiv.org/abs/2307.12508v3. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2307_12508.Defs

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Statistics.Whitening.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Elliptically Symmetric Deformation Models and Wasserstein Estimators

Formalization of Section 5 (`\label{sec:ellip}`, `IGWS_v3.tex:563--810`) of Amari and Matsuda
(2023), *Information Geometry of Wasserstein Statistics on Shapes and Affine Deformations*
(`arXiv:2307.12508`).

## Main declarations

- `quadForm`, `gradient_quadForm`, `laplacianVec_quadForm`: gradient and Euclidean Laplacian of
  symmetric quadratic forms.
- `existsUnique_sylvester_posDef`, `sylvesterPosDefSol`, `sylvesterPosDefSol_spec`,
  `sylvesterPosDefSol_isSymm`, `sylvesterPosDefSol_trace`: existence, uniqueness, symmetry, and
  trace formula for `A X + X A = B`.
- `ellipticalDensity`, `ellipticalLambdaScoreMatrix`, `ellipticalLambdaScore`,
  `wassersteinScore_elliptical_mu`, `wassersteinScore_elliptical_lambda`,
  `wassersteinScore_elliptical_lambda_of_sq`: quadratic scores.
- `wassersteinEstimator_elliptical_eq_moment`, `gaussian_mle_eq_wassersteinEstimator`:
  shape-invariant Wasserstein estimator and Gaussian MLE (Theorem 2).
- `ellipticalModel_orthogonal_standardShapes_at_origin`: `L²`-orthogonality of `M_f` and `F_S`
  at `(0, I)` in the Wasserstein metric.
- `oneDim_minWasserstein_loc_eq_sampleMean`: order-statistic moment identities in 1D.
- `ellipticalLambdaScore_asymmetric_counterexample`: concrete `2 × 2` witness for
  `README.md#formalization-notes` §1.

## Source correspondence

- `IGWS_v3.tex`, Section 5 (`\label{sec:ellip}`, lines 563--810).

## Formalization Notes

- For off-diagonal scale coordinates `(i, j)` (`i ≠ j`), the tangent on `Sym⁺(d)` is
  `(1 / 2) • (E_ij + E_ji)` and `Λ E_ij + E_ij Λ` is symmetrized to `(1 / 2) • (L + Lᵀ)` so the
  Sylvester RHS is symmetric and the Poisson equation holds; see `README.md#formalization-notes` §1.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius MatrixOrder
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2307_12508

section QuadraticForms

variable {d : ℕ}

private def mulVecCLM (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
    ((Matrix.mulVecLin A).comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)).toContinuousLinearMap

private lemma mulVecCLM_apply (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mulVecCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

private lemma inner_mulVecCLM_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    inner (𝕜 := ℝ) x (mulVecCLM A y) = inner (𝕜 := ℝ) (mulVecCLM A x) y := by
  simp only [PiLp.inner_apply, mulVecCLM_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have h : A i j = A j i := congrFun (congrFun hA j) i
  rw [h]; ring

/-- Quadratic form `Q(x) = (1 / 2) ⟪x, A x⟫ + ⟪b, x⟫ + c` on `EuclideanSpace ℝ (Fin d)`. -/
def quadForm (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * inner (𝕜 := ℝ) x (WithLp.toLp 2 (A *ᵥ x.ofLp)) + inner (𝕜 := ℝ) b x + c

lemma quadForm_def (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadForm A b c x =
      (1 / 2 : ℝ) * inner (𝕜 := ℝ) x (WithLp.toLp 2 (A *ᵥ x.ofLp)) + inner (𝕜 := ℝ) b x + c :=
  rfl

@[simp]
lemma quadForm_apply (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadForm A b c x =
      (1 / 2 : ℝ) * inner (𝕜 := ℝ) x (WithLp.toLp 2 (A *ᵥ x.ofLp)) + inner (𝕜 := ℝ) b x + c :=
  rfl

private lemma hasFDerivAt_quadForm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadForm A b c) (innerSL ℝ (mulVecCLM A x + b)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ inner (𝕜 := ℝ) y (mulVecCLM A y))
      (innerSL ℝ (mulVecCLM A x) + innerSL ℝ (mulVecCLM A x)) x := by
    refine ((hasFDerivAt_id x).inner ℝ (mulVecCLM A).hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [add_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq]
    rw [inner_mulVecCLM_symm hA x v, real_inner_comm v (mulVecCLM A x)]
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * inner (𝕜 := ℝ) y (mulVecCLM A y)) (innerSL ℝ (mulVecCLM A x)) x := by
    refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp only [smul_apply, add_apply, smul_eq_mul]; ring
  refine ((h2.add (innerSL ℝ b).hasFDerivAt).add_const c).congr_fderiv ?_
  ext v; simp only [add_apply, innerSL_apply_apply, inner_add_left]

/-- Every symmetric quadratic form on `EuclideanSpace ℝ (Fin d)` is differentiable everywhere. -/
theorem differentiable_quadForm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Differentiable ℝ (quadForm A b c) :=
  fun x ↦ (hasFDerivAt_quadForm hA b c x).differentiableAt

/-- **Lemma 1 (Gradient part):** for symmetric `A`, the Euclidean gradient of
`x ↦ (1 / 2) xᵀ A x + bᵀ x + c` at `x` is `A x + b`. -/
theorem gradient_quadForm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (quadForm A b c) x = WithLp.toLp 2 (A *ᵥ x.ofLp) + b := by
  rw [gradient, (hasFDerivAt_quadForm hA b c x).fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_apply _

/-- **Lemma 1 (Laplacian part):** for symmetric `A`, the Euclidean Laplacian of
`x ↦ (1 / 2) xᵀ A x + bᵀ x + c` at `x` is `Matrix.trace A`. -/
theorem laplacianVec_quadForm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    laplacianVec (quadForm A b c) x = Matrix.trace A := by
  rw [laplacianVec_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ gradient (quadForm A b c) y i) =
      fun y ↦ (EuclideanSpace.proj i).comp (mulVecCLM A) y + b i := by
    ext y; rw [gradient_quadForm hA]; rfl
  rw [hfun, (((EuclideanSpace.proj i).comp (mulVecCLM A)).hasFDerivAt.add_const (b i)).fderiv]
  simp [mulVecCLM_apply]

end QuadraticForms

section SylvesterEquation

variable {d : ℕ}

private lemma isSymm_of_posDef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) : A.IsSymm := by
  simpa [Matrix.IsSymm] using hA.isHermitian

private def sylvesterMatrixLin (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun X := A * X + X * A
  map_add' X Y := by rw [mul_add, add_mul]; abel
  map_smul' c X := by simp

private lemma sylvesterMatrixLin_injective {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    Function.Injective (sylvesterMatrixLin A) := by
  rw [injective_iff_map_eq_zero]; intro X hX
  have htr : (Xᵀ * (A * X + X * A)).trace = 0 := by
    change (Xᵀ * sylvesterMatrixLin A X).trace = 0; rw [hX, mul_zero, Matrix.trace_zero]
  rw [mul_add, Matrix.trace_add] at htr
  have ht1 : (Xᵀ * (A * X)).trace = ∑ j : Fin d, (fun k ↦ X k j) ⬝ᵥ (A *ᵥ (fun k ↦ X k j)) := by
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  have ht2 : (Xᵀ * (X * A)).trace = ∑ i : Fin d, X i ⬝ᵥ (A *ᵥ X i) := by
    rw [Matrix.trace_mul_comm Xᵀ (X * A), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [ht1, ht2] at htr
  have hnn2 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ X i ⬝ᵥ (A *ᵥ X i) :=
    fun i _ ↦ hA.posSemidef.dotProduct_mulVec_nonneg _
  have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp (by
    have hs1 : 0 ≤ ∑ j : Fin d, (fun k ↦ X k j) ⬝ᵥ (A *ᵥ (fun k ↦ X k j)) :=
      Finset.sum_nonneg fun j _ ↦ hA.posSemidef.dotProduct_mulVec_nonneg _
    have hs2 := Finset.sum_nonneg hnn2
    linarith)
  ext i j
  have hrow : X i = 0 := by_contra fun hne ↦
    (hA.dotProduct_mulVec_pos hne).ne' (hi_zero i (Finset.mem_univ i))
  simp [hrow]

private lemma sylvesterMatrixLin_symm_eq {A B Y : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hY : A * Y + Y * A = B) :
    A * ((1 / 2 : ℝ) • (Y + Yᵀ)) + ((1 / 2 : ℝ) • (Y + Yᵀ)) * A = B := by
  have hYT : A * Yᵀ + Yᵀ * A = B := by
    have h1 := congrArg Matrix.transpose hY
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hA.eq, hB.eq, add_comm] at h1
    exact h1
  calc A * ((1 / 2 : ℝ) • (Y + Yᵀ)) + ((1 / 2 : ℝ) • (Y + Yᵀ)) * A
      = (1 / 2 : ℝ) • ((A * Y + Y * A) + (A * Yᵀ + Yᵀ * A)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, mul_add, add_mul]; abel_nf
    _ = B := by rw [hY, hYT, ← two_smul ℝ B, smul_smul]; norm_num

/-- **Lemma 2 (Existence and uniqueness):** if `A` is positive definite
and `B` is symmetric, the Sylvester equation `A * X + X * A = B` has a unique solution `X`. -/
theorem existsUnique_sylvester_posDef {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) :
    ∃! X : Matrix (Fin d) (Fin d) ℝ, A * X + X * A = B := by
  have hinj := sylvesterMatrixLin_injective hA
  have hbij : Function.Bijective (sylvesterMatrixLin A) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨Y, hY⟩ := hbij.2 B
  have hsym := sylvesterMatrixLin_symm_eq (isSymm_of_posDef hA) hB hY
  exact ⟨(1 / 2 : ℝ) • (Y + Yᵀ), hsym, fun Z hZ ↦ hbij.1 (hZ.trans hsym.symm)⟩

/-- The unique symmetric solution `X` of `A * X + X * A = B` when `A` is positive definite and
`B` is symmetric (`0` otherwise). -/
def sylvesterPosDefSol (A B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let _ := Classical.propDecidable (A.PosDef ∧ B.IsSymm)
  if h : A.PosDef ∧ B.IsSymm then Classical.choose (existsUnique_sylvester_posDef h.1 h.2).exists
  else 0

lemma sylvesterPosDefSol_def (A B : Matrix (Fin d) (Fin d) ℝ) :
    sylvesterPosDefSol A B =
      let _ := Classical.propDecidable (A.PosDef ∧ B.IsSymm)
      if h : A.PosDef ∧ B.IsSymm then
        Classical.choose (existsUnique_sylvester_posDef h.1 h.2).exists
      else 0 := rfl

/-- `sylvesterPosDefSol A B` solves `A * X + X * A = B` when `A.PosDef` and `B.IsSymm`. -/
theorem sylvesterPosDefSol_spec {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) :
    A * sylvesterPosDefSol A B + sylvesterPosDefSol A B * A = B := by
  rw [sylvesterPosDefSol_def]; split_ifs with h
  · exact Classical.choose_spec (existsUnique_sylvester_posDef h.1 h.2).exists
  · exact absurd ⟨hA, hB⟩ h

/-- Uniqueness characterization of `sylvesterPosDefSol A B`. -/
theorem sylvesterPosDefSol_eq_of_eq {A B X : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) (hX : A * X + X * A = B) :
    X = sylvesterPosDefSol A B :=
  (existsUnique_sylvester_posDef hA hB).unique hX (sylvesterPosDefSol_spec hA hB)

/-- **Lemma 2 (Symmetry):** `sylvesterPosDefSol A B` is symmetric. -/
theorem sylvesterPosDefSol_isSymm {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) :
    (sylvesterPosDefSol A B).IsSymm := by
  set X := sylvesterPosDefSol A B
  have hXT : A * Xᵀ + Xᵀ * A = B := by
    have h1 := congrArg Matrix.transpose (sylvesterPosDefSol_spec hA hB)
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      (isSymm_of_posDef hA).eq, hB.eq, add_comm] at h1
    exact h1
  exact sylvesterPosDefSol_eq_of_eq hA hB hXT

/-- **Lemma 2 (Trace identity):**
`Matrix.trace (sylvesterPosDefSol A B) = Matrix.trace (A⁻¹ * B) / 2`. -/
theorem sylvesterPosDefSol_trace {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) :
    Matrix.trace (sylvesterPosDefSol A B) = Matrix.trace (A⁻¹ * B) / 2 := by
  set X := sylvesterPosDefSol A B
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hmul : A⁻¹ * (A * X + X * A) = A⁻¹ * B :=
    congrArg (A⁻¹ * ·) (sylvesterPosDefSol_spec hA hB)
  rw [mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hunit, one_mul] at hmul
  have htr := congrArg Matrix.trace hmul
  rw [Matrix.trace_add, Matrix.trace_mul_comm A⁻¹ (X * A), Matrix.mul_assoc X A A⁻¹,
    Matrix.mul_nonsing_inv A hunit, mul_one] at htr
  linarith

end SylvesterEquation

section EllipticalWassersteinScores

variable {d : ℕ}

/-- Density of the elliptically symmetric deformation model
`p(x, (μ, Λ)) = |det Λ| g(‖Λ (x - μ)‖)` (`\eqref{eq:am61}`). -/
def ellipticalDensity (g : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |θ.2.det| * g ‖affineDeform θ.1 θ.2 x‖

lemma ellipticalDensity_def (g : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticalDensity g θ x = |θ.2.det| * g ‖affineDeform θ.1 θ.2 x‖ := rfl

@[simp]
lemma ellipticalDensity_apply (g : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticalDensity g θ x = |θ.2.det| * g ‖affineDeform θ.1 θ.2 x‖ := rfl

lemma ellipticalDensity_eq_affineDeformDensity (g : ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticalDensity g (μ, Λ) x = affineDeformDensity (fun z ↦ g ‖z‖) μ Λ x := rfl

/-- Symmetric quadratic-form matrix `A_{ij}` solving
`Λ^2 A_{ij} + A_{ij} Λ^2 = -(1 / 2) (L + Lᵀ)` where `L = Λ E_{ij} + E_{ij} Λ`. Symmetrizing `L`
preserves `vᵀ L v` while ensuring symmetry for
all `(i, j)`. -/
def ellipticalLambdaScoreMatrix (Λ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℝ :=
  let L := Λ * Matrix.single i j (1 : ℝ) + Matrix.single i j (1 : ℝ) * Λ
  sylvesterPosDefSol (Λ ^ 2) (-((1 / 2 : ℝ) • (L + Lᵀ)))

lemma ellipticalLambdaScoreMatrix_def (Λ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ellipticalLambdaScoreMatrix Λ i j =
      let L := Λ * Matrix.single i j (1 : ℝ) + Matrix.single i j (1 : ℝ) * Λ
      sylvesterPosDefSol (Λ ^ 2) (-((1 / 2 : ℝ) • (L + Lᵀ))) := rfl

/-- Centered quadratic Wasserstein score function `S^W_{Λ_{ij}}(x, θ)` for the scale parameter
`Λ_{ij}` in the elliptically symmetric deformation model. -/
def ellipticalLambdaScore (g : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let A := ellipticalLambdaScoreMatrix θ.2 i j
  let b := WithLp.toLp 2 (-(A *ᵥ θ.1.ofLp))
  quadForm A b 0 x -
    ∫ y : EuclideanSpace ℝ (Fin d), quadForm A b 0 y * ellipticalDensity g θ y

lemma ellipticalLambdaScore_def (g : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticalLambdaScore g θ i j x =
      let A := ellipticalLambdaScoreMatrix θ.2 i j
      let b := WithLp.toLp 2 (-(A *ᵥ θ.1.ofLp))
      quadForm A b 0 x -
        ∫ y : EuclideanSpace ℝ (Fin d), quadForm A b 0 y * ellipticalDensity g θ y := rfl

@[simp]
lemma ellipticalLambdaScore_apply (g : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticalLambdaScore g θ i j x =
      let A := ellipticalLambdaScoreMatrix θ.2 i j
      let b := WithLp.toLp 2 (-(A *ᵥ θ.1.ofLp))
      quadForm A b 0 x -
        ∫ y : EuclideanSpace ℝ (Fin d), quadForm A b 0 y * ellipticalDensity g θ y := rfl

private lemma integrable_sum_fun {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hF : ∀ i ∈ s, Integrable (F i) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, F i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from by
      ext x; rw [Finset.sum_insert ha]]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fun {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hF : ∀ i ∈ s, Integrable (F i) volume) :
    (∫ x : EuclideanSpace ℝ (Fin d), ∑ i ∈ s, F i x) =
      ∑ i ∈ s, ∫ x : EuclideanSpace ℝ (Fin d), F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (F i) volume := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha,
      integral_add (hF a (Finset.mem_insert_self a s)) (integrable_sum_fun s hs), ih hs]

private lemma posDef_sq {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) : (Λ ^ 2).PosDef := by
  rw [sq]; have hunit : IsUnit Λ.det := isUnit_iff_ne_zero.mpr hΛ.det_pos.ne'
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hΛ.isHermitian.eq], fun x hx ↦ ?_⟩
  have hLx : Λ *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    have := congrArg (Λ⁻¹ *ᵥ ·) h0
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Λ hunit] using this)
  have hdot : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Λ * Λ) i j * xj) =
      ∑ k : Fin d, ((Λ *ᵥ x) k) ^ 2 := by
    rw [Finsupp.sum_fintype x (fun i xi ↦ x.sum fun j xj ↦ star xi * (Λ * Λ) i j * xj)
      (fun _ ↦ by simp)]
    calc (∑ i : Fin d, x.sum fun j xj ↦ star (x i) * (Λ * Λ) i j * xj)
        = ∑ i : Fin d, ∑ j : Fin d, star (x i) * (Λ * Λ) i j * x j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finsupp.sum_fintype x (fun j xj ↦ star (x i) * (Λ * Λ) i j * xj) (fun _ ↦ by simp)]
      _ = ∑ k : Fin d, ((Λ *ᵥ x) k) ^ 2 := by
          simp only [star_trivial]
          have hlhs : (∑ i : Fin d, ∑ j : Fin d, x i * (Λ * Λ) i j * x j) =
              ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, x i * (Λ i k * Λ k j) * x j := by
            have h1 : (∑ i : Fin d, ∑ j : Fin d, x i * (Λ * Λ) i j * x j) =
                ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, x i * (Λ i k * Λ k j) * x j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            rw [h1, Finset.sum_comm]
          rw [hlhs]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h : Λ i k = Λ k i := congrFun (congrFun (isSymm_of_posDef hΛ) k) i
          rw [h]; ring
  rw [hdot]; obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hLx
  exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩

private lemma neg_symm_L_isSymm (Λ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (-((1 / 2 : ℝ) • ((Λ * Matrix.single i j (1 : ℝ) + Matrix.single i j (1 : ℝ) * Λ) +
      (Λ * Matrix.single i j (1 : ℝ) + Matrix.single i j (1 : ℝ) * Λ)ᵀ))).IsSymm := by
  set M := (Λ * Matrix.single i j (1 : ℝ) + Matrix.single i j (1 : ℝ) * Λ) +
    (Λ * Matrix.single i j (1 : ℝ) + Matrix.single i j (1 : ℝ) * Λ)ᵀ
  have hM : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_smul, hM.eq]

private lemma ellipticalLambdaScoreMatrix_isSymm {Λ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : Λ.PosDef) (i j : Fin d) : (ellipticalLambdaScoreMatrix Λ i j).IsSymm :=
  sylvesterPosDefSol_isSymm (posDef_sq hΛ) (neg_symm_L_isSymm Λ i j)

private lemma ellipticalLambdaScoreMatrix_spec {Λ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : Λ.PosDef) (i j : Fin d) :
    Λ ^ 2 * ellipticalLambdaScoreMatrix Λ i j + ellipticalLambdaScoreMatrix Λ i j * Λ ^ 2 =
      -((1 / 2 : ℝ) • ((Λ * Matrix.single i j (1 : ℝ) + Matrix.single i j (1 : ℝ) * Λ) +
        (Λ * Matrix.single i j (1 : ℝ) + Matrix.single i j (1 : ℝ) * Λ)ᵀ)) :=
  sylvesterPosDefSol_spec (posDef_sq hΛ) (neg_symm_L_isSymm Λ i j)

private lemma trace_mul_single (B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (B * Matrix.single i j (1 : ℝ)).trace = B j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [hli.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hkj; simp [hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma ellipticalLambdaScoreMatrix_trace {Λ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : Λ.PosDef) (i j : Fin d) :
    Matrix.trace (ellipticalLambdaScoreMatrix Λ i j) = -(Λ⁻¹ i j) := by
  rw [ellipticalLambdaScoreMatrix_def,
    sylvesterPosDefSol_trace (posDef_sq hΛ) (neg_symm_L_isSymm Λ i j)]
  have hunit : IsUnit Λ.det := isUnit_iff_ne_zero.mpr hΛ.det_pos.ne'
  have hsq_inv : (Λ ^ 2)⁻¹ = Λ⁻¹ * Λ⁻¹ := by rw [sq, Matrix.mul_inv_rev]
  have hinv_symm : Λ⁻¹.IsSymm := isSymm_of_posDef hΛ.inv
  set E := Matrix.single i j (1 : ℝ)
  have htr1 : ((Λ⁻¹ * Λ⁻¹) * (Λ * E + E * Λ)).trace = 2 * Λ⁻¹ i j := by
    rw [mul_add, Matrix.trace_add]
    have ht1 : ((Λ⁻¹ * Λ⁻¹) * (Λ * E)).trace = Λ⁻¹ i j := by
      have h1 : (Λ⁻¹ * Λ⁻¹) * (Λ * E) = Λ⁻¹ * E := by
        calc (Λ⁻¹ * Λ⁻¹) * (Λ * E) = Λ⁻¹ * ((Λ⁻¹ * Λ) * E) := by simp [Matrix.mul_assoc]
          _ = Λ⁻¹ * E := by rw [Matrix.nonsing_inv_mul Λ hunit, one_mul]
      rw [h1, trace_mul_single]; exact congrFun (congrFun hinv_symm i) j
    have ht2 : ((Λ⁻¹ * Λ⁻¹) * (E * Λ)).trace = Λ⁻¹ i j := by
      rw [Matrix.trace_mul_comm (Λ⁻¹ * Λ⁻¹) (E * Λ), ← Matrix.mul_assoc (E * Λ) Λ⁻¹ Λ⁻¹,
        Matrix.mul_assoc E Λ Λ⁻¹, Matrix.mul_nonsing_inv Λ hunit, mul_one,
        Matrix.trace_mul_comm E Λ⁻¹, trace_mul_single]
      exact congrFun (congrFun hinv_symm i) j
    rw [ht1, ht2]; ring
  have htr2 : ((Λ⁻¹ * Λ⁻¹) * (Λ * E + E * Λ)ᵀ).trace = 2 * Λ⁻¹ i j := by
    have hsym_sq : (Λ⁻¹ * Λ⁻¹)ᵀ = Λ⁻¹ * Λ⁻¹ := by rw [Matrix.transpose_mul, hinv_symm.eq]
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hsym_sq,
      Matrix.trace_mul_comm]; exact htr1
  rw [hsq_inv, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul,
    mul_add, Matrix.trace_add, htr1, htr2]; simp only [smul_eq_mul]; ring

private lemma integral_affineDeformDensity_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.det ≠ 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφf : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ φ z * f z) volume) :
    ∫ x : EuclideanSpace ℝ (Fin d), φ (affineDeform μ Λ x) * affineDeformDensity f μ Λ x =
      ∫ z : EuclideanSpace ℝ (Fin d), φ z * f z := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he : MeasurePreserving e :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)).symm
  have hmul : (fun u : Fin d → ℝ ↦ φ (e u) * (|Λ.det| * f (e u))) =
      fun u ↦ |Λ.det| * (φ (e u) * f (e u)) := by ext u; ring
  have hmap : Measure.map (Matrix.toLin' Λ) volume = ENNReal.ofReal |Λ.det|⁻¹ • volume := by
    simpa [abs_inv] using Real.map_matrix_volume_pi_eq_smul_volume_pi hΛ
  have hshift : (∫ x : EuclideanSpace ℝ (Fin d),
      φ (WithLp.toLp 2 (Λ *ᵥ (x.ofLp - μ.ofLp))) *
        (|Λ.det| * f (WithLp.toLp 2 (Λ *ᵥ (x.ofLp - μ.ofLp))))) =
      ∫ y : EuclideanSpace ℝ (Fin d),
        φ (WithLp.toLp 2 (Λ *ᵥ y.ofLp)) * (|Λ.det| * f (WithLp.toLp 2 (Λ *ᵥ y.ofLp))) :=
    integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦
      φ (WithLp.toLp 2 (Λ *ᵥ y.ofLp)) * (|Λ.det| * f (WithLp.toLp 2 (Λ *ᵥ y.ofLp)))) μ
  change (∫ x : EuclideanSpace ℝ (Fin d),
    φ (WithLp.toLp 2 (Λ *ᵥ (x.ofLp - μ.ofLp))) *
      (|Λ.det| * f (WithLp.toLp 2 (Λ *ᵥ (x.ofLp - μ.ofLp))))) = _
  rw [hshift, ← he.integral_comp']
  have haes : AEStronglyMeasurable (fun u : Fin d → ℝ ↦ φ (e u) * (|Λ.det| * f (e u)))
      (Measure.map (Matrix.toLin' Λ) volume) := by
    rw [hmap, hmul]; exact ((hφf.comp_measurePreserving he).const_mul |Λ.det|).smul_measure _
  have hlim := integral_map (Matrix.toLin' Λ).continuous_of_finiteDimensional.aemeasurable haes
  change (∫ u : Fin d → ℝ,
    φ (e (Matrix.toLin' Λ u)) * (|Λ.det| * f (e (Matrix.toLin' Λ u)))) = _
  rw [← hlim, hmap, integral_smul_measure, hmul, integral_const_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), ← mul_assoc,
    inv_mul_cancel₀ (abs_ne_zero.mpr hΛ), one_mul]
  exact he.integral_comp' (fun z ↦ φ z * f z)

private lemma integrable_affineDeformDensity_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.det ≠ 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφf : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ φ z * f z) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      φ (affineDeform μ Λ x) * affineDeformDensity f μ Λ x) volume := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he : MeasurePreserving e :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)).symm
  have hmul : (fun u : Fin d → ℝ ↦ φ (e u) * (|Λ.det| * f (e u))) =
      fun u ↦ |Λ.det| * (φ (e u) * f (e u)) := by ext u; ring
  change Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
    φ (affineDeform μ Λ x) * (|Λ.det| * f (affineDeform μ Λ x))) volume
  rw [← (MeasureTheory.measurePreserving_add_right volume μ).integrable_comp_emb
    (Homeomorph.addRight μ).measurableEmbedding, ← he.integrable_comp_emb e.measurableEmbedding]
  have hint0 : Integrable (fun u : Fin d → ℝ ↦ φ (e u) * (|Λ.det| * f (e u)))
      (Measure.map (Matrix.toLin' Λ) volume) := by
    rw [show Measure.map (Matrix.toLin' Λ) volume = ENNReal.ofReal |Λ.det|⁻¹ • volume by
      simpa [abs_inv] using Real.map_matrix_volume_pi_eq_smul_volume_pi hΛ, hmul]
    exact (((he.integrable_comp_emb e.measurableEmbedding).mpr hφf).const_mul
      |Λ.det|).smul_measure ENNReal.ofReal_ne_top
  have hcomp : (((fun x : EuclideanSpace ℝ (Fin d) ↦
      φ (affineDeform μ Λ x) * (|Λ.det| * f (affineDeform μ Λ x))) ∘ (· + μ)) ∘ e) =
      (fun u : Fin d → ℝ ↦ φ (e u) * (|Λ.det| * f (e u))) ∘ Matrix.toLin' Λ := by
    ext u; simp only [Function.comp_apply, affineDeform_apply, WithLp.ofLp_add,
      add_sub_cancel_right, Matrix.toLin'_apply, e, MeasurableEquiv.coe_toLp]
  rw [hcomp]
  exact (integrable_map_measure hint0.aestronglyMeasurable
    (Matrix.toLin' Λ).continuous_of_finiteDimensional.aemeasurable).mp hint0

private lemma integrable_one_add_norm_sq_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) * f z) volume := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) * f z) =
      fun z ↦ f z + ‖z‖ ^ 2 * f z := by ext z; ring
  rw [hfun]; exact hf.isProbabilityDensity.integrable.add
    hf.hasFiniteSecondMoment.integrable_norm_sq_mul

private lemma integrable_coord_mul_standardShape {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) (i : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * f z) volume := by
  refine (integrable_one_add_norm_sq_mul hf).mono'
    (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable.mul
      hf.isProbabilityDensity.integrable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have hf_nn := hf.isProbabilityDensity.nonneg z
  have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) hf_nn

private lemma integral_coord_mul_standardShape {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) (i : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), z i * f z = 0 := by
  have hint_norm : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ * f z) volume := by
    refine (integrable_one_add_norm_sq_mul hf).mono'
      (continuous_id.aestronglyMeasurable.norm.mul
        hf.isProbabilityDensity.integrable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hf_nn := hf.isProbabilityDensity.nonneg z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg z), abs_of_nonneg hf_nn]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) hf_nn
  have hint_smul : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ f z • z) volume := by
    refine hint_norm.mono' ((hf.isProbabilityDensity.integrable.aestronglyMeasurable).smul
      continuous_id.aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf.isProbabilityDensity.nonneg z), mul_comm]
  have h0 := congrArg (EuclideanSpace.proj i) hf.firstMoment_eq_zero
  rw [InformationTheory.densityFirstMoment_def,
    ← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint_smul] at h0
  change ∫ z : EuclideanSpace ℝ (Fin d), f z * z i = 0 at h0
  simpa [mul_comm] using h0

private lemma integrable_coord_mul_coord_mul_standardShape {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) (i j : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i * z j) * f z) volume := by
  refine hf.hasFiniteSecondMoment.integrable_norm_sq_mul.mono'
    ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))).aestronglyMeasurable.mul
      hf.isProbabilityDensity.integrable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have hf_nn := hf.isProbabilityDensity.nonneg z
  have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf_nn]
  exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (z i), abs_nonneg (z j)]) hf_nn

private lemma integral_affineDeformDensity_eq_one {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : Λ.det ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin d), affineDeformDensity f μ Λ x = 1 := by
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) * f z) volume := by
    simpa using hf.isProbabilityDensity.integrable
  simpa [hf.isProbabilityDensity.integral_eq_one] using
    integral_affineDeformDensity_mul μ hΛ (φ := fun _ ↦ 1) h1.aestronglyMeasurable

private lemma affineDeform_sub_coord {Λ : Matrix (Fin d) (Fin d) ℝ} (hunit : IsUnit Λ.det)
    (μ x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    x i - μ i = ∑ k : Fin d, Λ⁻¹ i k * (affineDeform μ Λ x) k := by
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
    (affineDeformInv_affineDeform μ hunit x)
  simp only [affineDeformInv_def, WithLp.ofLp_toLp, Pi.add_apply, Matrix.mulVec, dotProduct] at hi
  change x.ofLp i - μ.ofLp i = ∑ k : Fin d, Λ⁻¹ i k * (affineDeform μ Λ x).ofLp k
  linarith

private lemma integral_sub_coord_mul_affineDeformDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : Λ.det ≠ 0) (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), (x i - μ i) * affineDeformDensity f μ Λ x = 0 := by
  have hunit : IsUnit Λ.det := isUnit_iff_ne_zero.mpr hΛ
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ k : Fin d, Λ⁻¹ i k * z k
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ψ z * f z) =
      fun z ↦ ∑ k : Fin d, Λ⁻¹ i k * (z k * f z) := by
    ext z; simp only [ψ, Finset.sum_mul, mul_assoc]
  have hψf_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ψ z * f z) volume := by
    rw [hfun]; exact integrable_sum_fun _ fun k _ ↦
      (integrable_coord_mul_standardShape hf k).const_mul _
  simp_rw [affineDeform_sub_coord hunit μ _ i]
  rw [integral_affineDeformDensity_mul μ hΛ (φ := ψ) hψf_int.aestronglyMeasurable, hfun,
    integral_sum_fun _ fun k _ ↦ (integrable_coord_mul_standardShape hf k).const_mul _]
  simp [integral_const_mul, integral_coord_mul_standardShape hf]

private lemma integral_sub_mul_sub_mul_affineDeformDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : Λ.PosDef) (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((x i - μ i) * (x j - μ j)) * affineDeformDensity f μ Λ x) volume ∧
    ∫ x : EuclideanSpace ℝ (Fin d),
      ((x i - μ i) * (x j - μ j)) * affineDeformDensity f μ Λ x = (Λ⁻¹ * Λ⁻¹) i j := by
  have hunit : IsUnit Λ.det := isUnit_iff_ne_zero.mpr hΛ.det_pos.ne'
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ∑ k : Fin d, ∑ l : Fin d, (Λ⁻¹ i k * Λ⁻¹ j l) * (z k * z l)
  have hcoord (x : EuclideanSpace ℝ (Fin d)) :
      (x i - μ i) * (x j - μ j) = ψ (affineDeform μ Λ x) := by
    rw [affineDeform_sub_coord hunit μ x i, affineDeform_sub_coord hunit μ x j]
    simp only [ψ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ψ z * f z) =
      fun z ↦ ∑ k : Fin d, ∑ l : Fin d, (Λ⁻¹ i k * Λ⁻¹ j l) * ((z k * z l) * f z) := by
    ext z; simp only [ψ, Finset.sum_mul, mul_assoc]
  have hψf_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ψ z * f z) volume := by
    rw [hfun]; exact integrable_sum_fun _ fun k _ ↦ integrable_sum_fun _ fun l _ ↦
      (integrable_coord_mul_coord_mul_standardShape hf k l).const_mul _
  have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((x i - μ i) * (x j - μ j)) * affineDeformDensity f μ Λ x) =
      fun x ↦ ψ (affineDeform μ Λ x) * affineDeformDensity f μ Λ x := by ext x; rw [hcoord]
  refine ⟨hcongr ▸ integrable_affineDeformDensity_mul μ hΛ.det_pos.ne' hψf_int, ?_⟩
  rw [hcongr, integral_affineDeformDensity_mul μ hΛ.det_pos.ne' hψf_int.aestronglyMeasurable,
    hfun, integral_sum_fun _ fun k _ ↦ integrable_sum_fun _ fun l _ ↦
      (integrable_coord_mul_coord_mul_standardShape hf k l).const_mul _]
  have hsec := hf.secondMoment_entry
  simp_rw [integral_sum_fun _ fun l _ ↦
    (integrable_coord_mul_coord_mul_standardShape hf _ l).const_mul _,
    integral_const_mul, hsec]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsym : Λ⁻¹ k j = Λ⁻¹ j k := congrFun (congrFun (isSymm_of_posDef hΛ.inv) j) k
  rw [hsym]

private lemma quadForm_centered_expand {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (μ x : EuclideanSpace ℝ (Fin d)) :
    quadForm A (WithLp.toLp 2 (-(A *ᵥ μ.ofLp))) 0 x =
      (1 / 2 : ℝ) * (∑ k : Fin d, ∑ l : Fin d, A k l * ((x k - μ k) * (x l - μ l))) -
        (1 / 2 : ℝ) * inner (𝕜 := ℝ) μ (WithLp.toLp 2 (A *ᵥ μ.ofLp)) := by
  have h1 : inner (𝕜 := ℝ) x (WithLp.toLp 2 (A *ᵥ x.ofLp)) =
      ∑ k : Fin d, ∑ l : Fin d, A k l * (x k * x l) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (A *ᵥ x.ofLp) k * x k = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : inner (𝕜 := ℝ) (WithLp.toLp 2 (-(A *ᵥ μ.ofLp))) x =
      -(∑ k : Fin d, ∑ l : Fin d, A k l * (x k * μ l)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change x k * (-(A *ᵥ μ.ofLp) k) = _
    rw [Matrix.mulVec, dotProduct, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h3 : inner (𝕜 := ℝ) μ (WithLp.toLp 2 (A *ᵥ μ.ofLp)) =
      ∑ k : Fin d, ∑ l : Fin d, A k l * (μ k * μ l) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (A *ᵥ μ.ofLp) k * μ k = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hdiff : ∑ k : Fin d, ∑ l : Fin d, A k l * ((x k - μ k) * (x l - μ l)) =
      (∑ k : Fin d, ∑ l : Fin d, A k l * (x k * x l)) -
        (∑ k : Fin d, ∑ l : Fin d, A k l * (x k * μ l)) -
        (∑ k : Fin d, ∑ l : Fin d, A k l * (μ k * x l)) +
        (∑ k : Fin d, ∑ l : Fin d, A k l * (μ k * μ l)) := by
    have hterm : ∀ k l : Fin d, A k l * ((x k - μ k) * (x l - μ l)) =
        A k l * (x k * x l) - A k l * (x k * μ l) - A k l * (μ k * x l) +
          A k l * (μ k * μ l) := fun k l ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcr : ∑ k : Fin d, ∑ l : Fin d, A k l * (μ k * x l) =
      ∑ k : Fin d, ∑ l : Fin d, A k l * (x k * μ l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have h : A k l = A l k := congrFun (congrFun hA l) k
    rw [h]; ring
  rw [quadForm_apply, add_zero, h1, h2, h3, hdiff, hcr]; ring

private lemma integral_quadForm_centered_mul_affineDeformDensity
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsStandardShape f)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      quadForm A (WithLp.toLp 2 (-(A *ᵥ μ.ofLp))) 0 x * affineDeformDensity f μ Λ x) volume ∧
    ∫ x : EuclideanSpace ℝ (Fin d),
      quadForm A (WithLp.toLp 2 (-(A *ᵥ μ.ofLp))) 0 x * affineDeformDensity f μ Λ x =
      (1 / 2 : ℝ) * (A * (Λ⁻¹ * Λ⁻¹)).trace -
        (1 / 2 : ℝ) * inner (𝕜 := ℝ) μ (WithLp.toLp 2 (A *ᵥ μ.ofLp)) := by
  let c₀ := (1 / 2 : ℝ) * inner (𝕜 := ℝ) μ (WithLp.toLp 2 (A *ᵥ μ.ofLp))
  have h_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      quadForm A (WithLp.toLp 2 (-(A *ᵥ μ.ofLp))) 0 x * affineDeformDensity f μ Λ x) =
      fun x ↦ (∑ k : Fin d, ∑ l : Fin d, ((1 / 2 : ℝ) * A k l) *
        (((x k - μ k) * (x l - μ l)) * affineDeformDensity f μ Λ x)) -
        c₀ * affineDeformDensity f μ Λ x := by
    ext x; rw [quadForm_centered_expand hA μ x]
    simp only [sub_mul, c₀]; simp_rw [Finset.mul_sum, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_ij (k l : Fin d) := (integral_sub_mul_sub_mul_affineDeformDensity hf μ hΛ k l).1
  have hint_main : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin d, ∑ l : Fin d, ((1 / 2 : ℝ) * A k l) *
        (((x k - μ k) * (x l - μ l)) * affineDeformDensity f μ Λ x)) volume :=
    integrable_sum_fun _ fun k _ ↦ integrable_sum_fun _ fun l _ ↦ (hint_ij k l).const_mul _
  have hint_const : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      c₀ * affineDeformDensity f μ Λ x) volume := by
    simpa using (integrable_affineDeformDensity_mul μ hΛ.det_pos.ne' (φ := fun _ ↦ 1)
      (by simpa using hf.isProbabilityDensity.integrable)).const_mul c₀
  rw [h_eq]; refine ⟨hint_main.sub hint_const, ?_⟩
  rw [integral_sub hint_main hint_const,
    integral_sum_fun _ fun k _ ↦ integrable_sum_fun _ fun l _ ↦ (hint_ij k l).const_mul _]
  simp_rw [integral_sum_fun _ fun l _ ↦ (hint_ij _ l).const_mul _, integral_const_mul,
    (integral_sub_mul_sub_mul_affineDeformDensity hf μ hΛ _ _).2]
  conv_lhs => arg 2; rw [integral_affineDeformDensity_eq_one hf μ hΛ.det_pos.ne', mul_one]
  congr 1; rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : Λ⁻¹ k i = Λ⁻¹ i k := congrFun (congrFun (isSymm_of_posDef hΛ.inv) i) k
  have h2 : Λ⁻¹ i l = Λ⁻¹ l i := congrFun (congrFun (isSymm_of_posDef hΛ.inv) l) i
  rw [h1, h2]; ring

private lemma hasFDerivAt_comp_norm {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hg0 : deriv g 0 = 0) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ g ‖y‖)
      ((deriv g ‖z‖ * ‖z‖⁻¹) • innerSL ℝ z) z := by
  by_cases hz : z = 0
  · subst hz; simp only [norm_zero, hg0, zero_mul, zero_smul]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hg_at0 : HasDerivAt g 0 0 := by simpa [hg0] using (hg_diff 0).hasDerivAt
    have ho : (fun r : ℝ ↦ g r - g 0) =o[𝓝 0] (fun r ↦ r) := by
      simpa using hasDerivAt_iff_isLittleO_nhds_zero.mp hg_at0
    simpa [Function.comp_def, sub_zero] using
      (ho.comp_tendsto (tendsto_norm_zero (E := EuclideanSpace ℝ (Fin d)))).of_norm_right
  · refine (((hg_diff ‖z‖).hasDerivAt.hasFDerivAt).comp z
      (TauCeti.hasFDerivAt_norm_of_ne hz)).congr_fderiv ?_
    ext v; simp [mul_comm, mul_assoc]

private def mulVecRightCLM (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ WithLp.toLp 2 (M *ᵥ v)
      map_add' := fun M N ↦ by ext i; simp [Matrix.add_mulVec]
      map_smul' := fun (c : ℝ) M ↦ by ext i; simp [Matrix.smul_mulVec] }

private lemma mulVecRightCLM_apply (v : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    mulVecRightCLM v M = WithLp.toLp 2 (M *ᵥ v) := rfl

private def mulVecOpCLM :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ mulVecCLM M
      map_add' := fun M N ↦ by ext y i; simp [mulVecCLM_apply, Matrix.add_mulVec]
      map_smul' := fun (c : ℝ) M ↦ by ext y i; simp [mulVecCLM_apply, Matrix.smul_mulVec] }

private lemma hasFDerivAt_affineDeform_prod (μ : EuclideanSpace ℝ (Fin d))
    (Λ : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      affineDeform η.1 η.2 x)
      ((mulVecRightCLM (x.ofLp - μ.ofLp)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) -
        (mulVecCLM Λ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)))
      (μ, Λ) := by
  have heq : (fun η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      affineDeform η.1 η.2 x) = fun η ↦ (mulVecOpCLM η.2) (x - η.1) := by ext η i; rfl
  rw [heq]
  have hc := mulVecOpCLM.hasFDerivAt.comp (μ, Λ) (hasFDerivAt_snd (𝕜 := ℝ) (p := (μ, Λ)))
  have hu := (hasFDerivAt_const x (μ, Λ)).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := (μ, Λ)))
  refine (hc.clm_apply hu).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v, H⟩ ↦ ?_; ext i
  change (Λ *ᵥ (0 - v).ofLp) i + (H *ᵥ (x - μ).ofLp) i =
    (H *ᵥ (x.ofLp - μ.ofLp)) i - (Λ *ᵥ v.ofLp) i
  have hsub : (0 - v).ofLp = -v.ofLp := by ext k; simp
  have hsub2 : (x - μ).ofLp = x.ofLp - μ.ofLp := rfl
  rw [hsub, hsub2, Matrix.mulVec_neg, Pi.neg_apply, add_comm, ← sub_eq_add_neg]

private lemma hasFDerivAt_log_ellipticalDensity_x {g : ℝ → ℝ}
    (hg_pos : ∀ r : ℝ, 0 < g r) (hg_diff : Differentiable ℝ g) (hg0 : deriv g 0 = 0)
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log (ellipticalDensity g (μ, Λ) y))
      (((deriv g ‖affineDeform μ Λ x‖ / g ‖affineDeform μ Λ x‖) *
        ‖affineDeform μ Λ x‖⁻¹) • ((innerSL ℝ (affineDeform μ Λ x)).comp (mulVecCLM Λ))) x := by
  let z := affineDeform μ Λ x
  have haff : HasFDerivAt (affineDeform μ Λ) (mulVecCLM Λ) x := by
    have h1 : affineDeform μ Λ = fun y ↦ mulVecCLM Λ y - mulVecCLM Λ μ := by
      ext y i; simp [affineDeform_apply, mulVecCLM_apply, Matrix.mulVec, dotProduct, mul_sub,
        Finset.sum_sub_distrib]
    rw [h1]; exact (mulVecCLM Λ).hasFDerivAt.sub_const _
  have hgcomp := (hasFDerivAt_comp_norm hg_diff hg0 z).comp x haff
  have hdet_pos : 0 < |Λ.det| := abs_pos.mpr hΛ.det_pos.ne'
  refine ((hgcomp.const_mul |Λ.det|).log
    (mul_pos hdet_pos (hg_pos ‖z‖)).ne').congr_fderiv ?_
  ext v; simp only [z, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, Function.comp_def]
  field_simp [hdet_pos.ne', (hg_pos ‖affineDeform μ Λ x‖).ne']

private lemma gradient_log_ellipticalDensity {g : ℝ → ℝ}
    (hg_pos : ∀ r : ℝ, 0 < g r) (hg_diff : Differentiable ℝ g) (hg0 : deriv g 0 = 0)
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log (ellipticalDensity g (μ, Λ) y)) x =
      ((deriv g ‖affineDeform μ Λ x‖ / g ‖affineDeform μ Λ x‖) * ‖affineDeform μ Λ x‖⁻¹) •
        mulVecCLM Λ (affineDeform μ Λ x) := by
  let z := affineDeform μ Λ x
  let c := (deriv g ‖z‖ / g ‖z‖) * ‖z‖⁻¹
  have hlin : c • ((innerSL ℝ z).comp (mulVecCLM Λ)) = innerSL ℝ (c • mulVecCLM Λ z) := by
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, inner_smul_left]
    rw [inner_mulVecCLM_symm (isSymm_of_posDef hΛ) z v, starRingEnd_apply, star_trivial]
  rw [gradient, (hasFDerivAt_log_ellipticalDensity_x hg_pos hg_diff hg0 μ hΛ x).fderiv, hlin]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_apply _

private lemma hasFDerivAt_log_ellipticalDensity_prod {g : ℝ → ℝ}
    (hg_pos : ∀ r : ℝ, 0 < g r) (hg_diff : Differentiable ℝ g) (hg0 : deriv g 0 = 0)
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      Real.log (ellipticalDensity g η x))
      ((fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Real.log M.det) Λ).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) +
        ((deriv g ‖affineDeform μ Λ x‖ / g ‖affineDeform μ Λ x‖) * ‖affineDeform μ Λ x‖⁻¹) •
          ((innerSL ℝ (affineDeform μ Λ x)).comp
            ((mulVecRightCLM (x.ofLp - μ.ofLp)).comp
                (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
                  (Matrix (Fin d) (Fin d) ℝ)) -
              (mulVecCLM Λ).comp
                (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
                  (Matrix (Fin d) (Fin d) ℝ)))))
      (μ, Λ) := by
  let z := affineDeform μ Λ x
  have hgcomp : HasFDerivAt
      (fun η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
        g ‖affineDeform η.1 η.2 x‖)
      (((deriv g ‖z‖ * ‖z‖⁻¹) • innerSL ℝ z).comp
        ((mulVecRightCLM (x.ofLp - μ.ofLp)).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) -
          (mulVecCLM Λ).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))))
      (μ, Λ) := by
    dsimp only [z]
    exact (hasFDerivAt_comp_norm hg_diff hg0 (affineDeform μ Λ x)).comp
      (μ, Λ) (hasFDerivAt_affineDeform_prod μ Λ x)
  have hlogg : HasFDerivAt
      (fun η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
        Real.log (g ‖affineDeform η.1 η.2 x‖))
      (((deriv g ‖affineDeform μ Λ x‖ / g ‖affineDeform μ Λ x‖) * ‖affineDeform μ Λ x‖⁻¹) •
        ((innerSL ℝ (affineDeform μ Λ x)).comp
          ((mulVecRightCLM (x.ofLp - μ.ofLp)).comp
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
                (Matrix (Fin d) (Fin d) ℝ)) -
            (mulVecCLM Λ).comp
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
                (Matrix (Fin d) (Fin d) ℝ)))))
      (μ, Λ) := by
    refine (hgcomp.log (hg_pos ‖z‖).ne').congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_; dsimp only [z]
    change (g ‖affineDeform μ Λ x‖)⁻¹ *
        ((deriv g ‖affineDeform μ Λ x‖ * ‖affineDeform μ Λ x‖⁻¹) *
          inner (𝕜 := ℝ) (affineDeform μ Λ x) _) =
      (deriv g ‖affineDeform μ Λ x‖ / g ‖affineDeform μ Λ x‖ * ‖affineDeform μ Λ x‖⁻¹) *
        inner (𝕜 := ℝ) (affineDeform μ Λ x) _
    ring
  have hlogdet : HasFDerivAt
      (fun η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦ Real.log η.2.det)
      ((fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Real.log M.det) Λ).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)))
      (μ, Λ) := by
    change HasFDerivAt ((fun M : Matrix (Fin d) (Fin d) ℝ ↦ Real.log M.det) ∘ Prod.snd) _ (μ, Λ)
    exact ((Matrix.hasFDerivAt_log_det_of_posDef hΛ).comp (μ, Λ)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (μ, Λ)))).congr_fderiv
      (congrArg (· ∘SL _) (Matrix.hasFDerivAt_log_det_of_posDef hΛ).fderiv.symm)
  have hev : (fun η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      Real.log (ellipticalDensity g η x)) =ᶠ[𝓝 (μ, Λ)]
      fun η ↦ Real.log η.2.det + Real.log (g ‖affineDeform η.1 η.2 x‖) := by
    have hcont : Continuous
        (fun η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦ η.2.det) :=
      continuous_snd.matrix_det
    filter_upwards [hcont.isOpen_preimage _ isOpen_Ioi |>.mem_nhds hΛ.det_pos] with η hη
    rw [ellipticalDensity_apply, abs_of_pos hη, Real.log_mul hη.ne' (hg_pos _).ne']
  exact (hlogdet.add hlogg).congr_of_eventuallyEq hev

/-- **Theorem 1 (Location Wasserstein score):** in the elliptically
symmetric deformation model `p(x, (μ, Λ)) = |det Λ| g(‖Λ (x - μ)‖)`, the Wasserstein score
function for `μ_i` is `S^W_{μ_i}(x, θ) = x_i - μ_i` (`IsWassersteinScore`). -/
theorem wassersteinScore_elliptical_mu {g : ℝ → ℝ}
    (hg_pos : ∀ r : ℝ, 0 < g r) (hg_diff : Differentiable ℝ g) (hg0 : deriv g 0 = 0)
    (hg_std : IsStandardShape (fun z : EuclideanSpace ℝ (Fin d) ↦ g ‖z‖))
    {θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ} (hΛ : θ.2.PosDef) (i : Fin d) :
    IsWassersteinScore (ellipticalDensity g) θ (EuclideanSpace.single i 1, 0)
      (fun x ↦ x i - θ.1 i) := by
  rcases θ with ⟨μ, Λ⟩; dsimp only at hΛ ⊢
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hscore_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i - μ i) =
        quadForm 0 (EuclideanSpace.single i 1) (-μ i) := by
      ext y; simp [quadForm_apply, sub_eq_add_neg, EuclideanSpace.inner_single_left]
    have hfd_p := congrArg (· (EuclideanSpace.single i (1 : ℝ), (0 : Matrix (Fin d) (Fin d) ℝ)))
      (hasFDerivAt_log_ellipticalDensity_prod hg_pos hg_diff hg0 μ hΛ x).fderiv
    rw [hscore_eq, gradient_quadForm Matrix.isSymm_zero, laplacianVec_quadForm Matrix.isSymm_zero]
    have h1 : inner (𝕜 := ℝ)
        (gradient (fun y ↦ Real.log (ellipticalDensity g (μ, Λ) y)) x)
        (WithLp.toLp 2 ((0 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) + EuclideanSpace.single i 1) =
        (deriv g ‖affineDeform μ Λ x‖ / g ‖affineDeform μ Λ x‖) * ‖affineDeform μ Λ x‖⁻¹ *
          inner (𝕜 := ℝ) (affineDeform μ Λ x) (mulVecCLM Λ (EuclideanSpace.single i 1)) := by
      rw [gradient_log_ellipticalDensity hg_pos hg_diff hg0 μ hΛ x]
      simp [inner_smul_left, inner_mulVecCLM_symm (isSymm_of_posDef hΛ)]
    rw [h1]; refine (congrArg (_ + ·) hfd_p).trans ?_; simp [mulVecRightCLM_apply]
  · simpa [ellipticalDensity_eq_affineDeformDensity] using
      integral_sub_coord_mul_affineDeformDensity hg_std μ hΛ.det_pos.ne' i

private lemma dotProduct_symm_mulVec {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (u v : Fin d → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have h : M l k = M k l := congrFun (congrFun hM k) l
  rw [h]; ring

private lemma dotProduct_transpose_mulVec (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma poisson_lambda_algebra (μ : EuclideanSpace ℝ (Fin d))
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (coeff : ℝ) :
    inner (𝕜 := ℝ) (coeff • mulVecCLM Λ (affineDeform μ Λ x))
        (WithLp.toLp 2 (ellipticalLambdaScoreMatrix Λ i j *ᵥ x.ofLp) +
          WithLp.toLp 2 (-(ellipticalLambdaScoreMatrix Λ i j *ᵥ μ.ofLp))) +
      (-(Λ⁻¹ i j)) +
      ((Λ⁻¹ * ((1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)))).trace +
        coeff * inner (𝕜 := ℝ) (affineDeform μ Λ x)
          (mulVecRightCLM (x.ofLp - μ.ofLp)
            ((1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ))))) = 0 := by
  set A := ellipticalLambdaScoreMatrix Λ i j
  set E := Matrix.single i j (1 : ℝ)
  set y := x.ofLp - μ.ofLp
  have hET : Eᵀ = Matrix.single j i (1 : ℝ) := by
    ext a b; simp [E, Matrix.single_apply, and_comm]
  have htrE : (Λ⁻¹ * ((1 / 2 : ℝ) • (E + Matrix.single j i (1 : ℝ)))).trace = Λ⁻¹ i j := by
    rw [Matrix.mul_smul, mul_add, Matrix.trace_smul, Matrix.trace_add,
      trace_mul_single, trace_mul_single, smul_eq_mul]
    have hsym : Λ⁻¹ j i = Λ⁻¹ i j := congrFun (congrFun (isSymm_of_posDef hΛ.inv) i) j
    rw [hsym]; ring
  have hAx : WithLp.toLp 2 (A *ᵥ x.ofLp) + WithLp.toLp 2 (-(A *ᵥ μ.ofLp)) =
      WithLp.toLp 2 (A *ᵥ y) := by
    ext k; simp only [WithLp.ofLp_add, Pi.add_apply, Pi.neg_apply, y, Matrix.mulVec, dotProduct,
      sub_eq_add_neg, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_neg_distrib]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hLz : (mulVecCLM Λ (affineDeform μ Λ x)).ofLp = (Λ ^ 2) *ᵥ y := by
    simp [mulVecCLM_apply, affineDeform_apply, sq, Matrix.mulVec_mulVec, y]
  have hterm1 : inner (𝕜 := ℝ) (coeff • mulVecCLM Λ (affineDeform μ Λ x))
      (WithLp.toLp 2 (A *ᵥ x.ofLp) + WithLp.toLp 2 (-(A *ᵥ μ.ofLp))) =
      coeff * (((Λ ^ 2) *ᵥ y) ⬝ᵥ (A *ᵥ y)) := by
    rw [hAx, inner_smul_left, starRingEnd_apply, star_trivial, PiLp.inner_apply, hLz]
    simp only [RCLike.inner_apply, conj_trivial]; congr 1; exact dotProduct_comm _ _
  have hquad1 : ((Λ ^ 2) *ᵥ y) ⬝ᵥ (A *ᵥ y) =
      (1 / 2 : ℝ) * (y ⬝ᵥ ((Λ ^ 2 * A + A * Λ ^ 2) *ᵥ y)) := by
    have h1 : ((Λ ^ 2) *ᵥ y) ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ ((Λ ^ 2 * A) *ᵥ y) := by
      rw [dotProduct_symm_mulVec (isSymm_of_posDef (posDef_sq hΛ)), ← Matrix.mulVec_mulVec]
    have h2 : ((Λ ^ 2) *ᵥ y) ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ ((A * Λ ^ 2) *ᵥ y) := by
      rw [dotProduct_comm, dotProduct_symm_mulVec (ellipticalLambdaScoreMatrix_isSymm hΛ i j),
        ← Matrix.mulVec_mulVec]
    rw [Matrix.add_mulVec, dotProduct_add]; linarith
  have hterm2 : inner (𝕜 := ℝ) (affineDeform μ Λ x)
      (mulVecRightCLM y ((1 / 2 : ℝ) • (E + Matrix.single j i (1 : ℝ)))) =
      (1 / 4 : ℝ) * (y ⬝ᵥ (((Λ * E + E * Λ) + (Λ * E + E * Λ)ᵀ) *ᵥ y)) := by
    have hL0 : inner (𝕜 := ℝ) (affineDeform μ Λ x)
        (mulVecRightCLM y ((1 / 2 : ℝ) • (E + Matrix.single j i (1 : ℝ)))) =
        (Λ *ᵥ y) ⬝ᵥ (((1 / 2 : ℝ) • (E + Eᵀ)) *ᵥ y) := by
      rw [← hET]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        mulVecRightCLM_apply, affineDeform_apply, y]; exact dotProduct_comm _ _
    have hL1 : (Λ *ᵥ y) ⬝ᵥ (((1 / 2 : ℝ) • (E + Eᵀ)) *ᵥ y) =
        (1 / 2 : ℝ) * (y ⬝ᵥ ((Λ * E + E * Λ) *ᵥ y)) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul,
        dotProduct_symm_mulVec (isSymm_of_posDef hΛ), Matrix.mulVec_mulVec,
        dotProduct_comm (Λ *ᵥ y) (Eᵀ *ᵥ y), dotProduct_transpose_mulVec,
        Matrix.mulVec_mulVec, Matrix.add_mulVec, dotProduct_add]
    have h2 : y ⬝ᵥ ((Λ * E + E * Λ)ᵀ *ᵥ y) = y ⬝ᵥ ((Λ * E + E * Λ) *ᵥ y) := by
      rw [dotProduct_comm, dotProduct_transpose_mulVec]
    rw [hL0, hL1, Matrix.add_mulVec (Λ * E + E * Λ), dotProduct_add, h2]; ring
  rw [hterm1, hquad1, ellipticalLambdaScoreMatrix_spec hΛ i j, htrE, hterm2]; dsimp only [E]
  simp only [Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  set s := y ⬝ᵥ (((Λ * Matrix.single i j (1 : ℝ) + Matrix.single i j (1 : ℝ) * Λ) +
    (Λ * Matrix.single i j (1 : ℝ) + Matrix.single i j (1 : ℝ) * Λ)ᵀ) *ᵥ y)
  ring

/-- **Theorem 1 (Scale Wasserstein score):**
`ellipticalLambdaScore g θ i j` satisfies the Poisson equation for the symmetric scale tangent
`(0, (1 / 2) • (E_{ij} + E_{ji}))` (which coincides with `(0, E_{ii})` on the diagonal) for
every `x` (including `x = θ.1` since `deriv g 0 = 0`) and has zero expectation under
`ellipticalDensity g θ`. -/
theorem wassersteinScore_elliptical_lambda {g : ℝ → ℝ}
    (hg_pos : ∀ r : ℝ, 0 < g r) (hg_diff : Differentiable ℝ g) (hg0 : deriv g 0 = 0)
    (hg_std : IsStandardShape (fun z : EuclideanSpace ℝ (Fin d) ↦ g ‖z‖))
    {θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ} (hΛ : θ.2.PosDef) (i j : Fin d) :
    IsWassersteinScore (ellipticalDensity g) θ
      (0, (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1))
      (ellipticalLambdaScore g θ i j) := by
  rcases θ with ⟨μ, Λ⟩; dsimp only at hΛ ⊢
  set A := ellipticalLambdaScoreMatrix Λ i j
  set b := WithLp.toLp 2 (-(A *ᵥ μ.ofLp))
  set c := -(∫ y : EuclideanSpace ℝ (Fin d), quadForm A b 0 y * ellipticalDensity g (μ, Λ) y)
  have hA_symm : A.IsSymm := ellipticalLambdaScoreMatrix_isSymm hΛ i j
  have hscore_eq : ellipticalLambdaScore g (μ, Λ) i j = quadForm A b c := by
    ext x; simp only [ellipticalLambdaScore_apply, quadForm_apply, A, b, c]; ring
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hfd_p := congrArg
      (· ((0 : EuclideanSpace ℝ (Fin d)),
        (1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ))))
      (hasFDerivAt_log_ellipticalDensity_prod hg_pos hg_diff hg0 μ hΛ x).fderiv
    rw [hscore_eq, gradient_quadForm hA_symm, laplacianVec_quadForm hA_symm,
      ellipticalLambdaScoreMatrix_trace hΛ i j,
      gradient_log_ellipticalDensity hg_pos hg_diff hg0 μ hΛ x]
    have h2 : (fderiv ℝ (fun η ↦ Real.log (ellipticalDensity g η x)) (μ, Λ))
        (0, (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1)) =
        (Λ⁻¹ * ((1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1))).trace +
          ((deriv g ‖affineDeform μ Λ x‖ / g ‖affineDeform μ Λ x‖) *
            ‖affineDeform μ Λ x‖⁻¹) * inner (𝕜 := ℝ) (affineDeform μ Λ x)
            (mulVecRightCLM (x.ofLp - μ.ofLp)
              ((1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1))) := by
      rw [hfd_p]; simp [Matrix.fderiv_log_det_apply_of_posDef hΛ]
    refine (congrArg (_ + ·) h2).trans ?_
    exact poisson_lambda_algebra μ hΛ i j x
      ((deriv g ‖affineDeform μ Λ x‖ / g ‖affineDeform μ Λ x‖) * ‖affineDeform μ Λ x‖⁻¹)
  · have hint_q := (integral_quadForm_centered_mul_affineDeformDensity hg_std hA_symm μ hΛ).1
    dsimp only [b] at hint_q
    have hint_one : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∫ y : EuclideanSpace ℝ (Fin d), quadForm A b 0 y * ellipticalDensity g (μ, Λ) y) *
          ellipticalDensity g (μ, Λ) x) volume := by
      have h1_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) * g ‖z‖) volume := by
        simpa using hg_std.isProbabilityDensity.integrable
      simpa [ellipticalDensity_eq_affineDeformDensity] using
        (integrable_affineDeformDensity_mul μ hΛ.det_pos.ne' (φ := fun _ ↦ 1) h1_int).const_mul
          (∫ y : EuclideanSpace ℝ (Fin d), quadForm A b 0 y * ellipticalDensity g (μ, Λ) y)
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
        ellipticalLambdaScore g (μ, Λ) i j x * ellipticalDensity g (μ, Λ) x) =
      fun x ↦ quadForm A b 0 x * ellipticalDensity g (μ, Λ) x -
        (∫ y : EuclideanSpace ℝ (Fin d), quadForm A b 0 y * ellipticalDensity g (μ, Λ) y) *
          ellipticalDensity g (μ, Λ) x from by
      ext x; simp only [ellipticalLambdaScore_apply, A, b, sub_mul]]
    refine (integral_sub hint_q hint_one).trans ?_
    conv_lhs => arg 2; rw [integral_const_mul]
    simp only [ellipticalDensity_eq_affineDeformDensity]
    rw [integral_affineDeformDensity_eq_one hg_std μ hΛ.det_pos.ne', mul_one, sub_self]

/-- **Theorem 1 (Quadratic radial profile specialization):** when the
radial profile has the form `g(r) = h(r^2)` for a differentiable function `h : ℝ → ℝ`, `g` is
automatically differentiable with `deriv g 0 = 0`, so `ellipticalLambdaScore g θ i j` is a
Wasserstein score function everywhere (`IsWassersteinScore`). -/
theorem wassersteinScore_elliptical_lambda_of_sq {g h : ℝ → ℝ}
    (hg_eq : ∀ r : ℝ, g r = h (r ^ 2)) (hg_pos : ∀ r : ℝ, 0 < g r) (hh_diff : Differentiable ℝ h)
    (hg_std : IsStandardShape (fun z : EuclideanSpace ℝ (Fin d) ↦ g ‖z‖))
    {θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ} (hΛ : θ.2.PosDef) (i j : Fin d) :
    IsWassersteinScore (ellipticalDensity g) θ
      (0, (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1))
      (ellipticalLambdaScore g θ i j) := by
  have hg_fun : g = fun r ↦ h (r ^ 2) := funext hg_eq
  have hg_diff : Differentiable ℝ g := by rw [hg_fun]; fun_prop
  have hg0 : deriv g 0 = 0 := by
    have hd : HasDerivAt (fun r : ℝ ↦ h (r ^ 2)) (deriv h (0 ^ 2) * (2 * (0 : ℝ))) 0 :=
      (hh_diff (0 ^ 2)).hasDerivAt.comp 0 (by simpa using (hasDerivAt_pow 2 (0 : ℝ)))
    rw [hg_fun, hd.deriv]; ring
  exact wassersteinScore_elliptical_lambda hg_pos hg_diff hg0 hg_std hΛ i j

end EllipticalWassersteinScores

section WassersteinAndGaussianEstimators

variable {d n : ℕ}

private lemma sample_quadForm_centered_avg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, quadForm A (WithLp.toLp 2 (-(A *ᵥ (sampleMean xs).ofLp))) 0 (xs t) =
      (1 / 2 : ℝ) * (A * sampleCovMatrix xs).trace -
        (1 / 2 : ℝ) *
          inner (𝕜 := ℝ) (sampleMean xs) (WithLp.toLp 2 (A *ᵥ (sampleMean xs).ofLp)) := by
  set μhat := sampleMean xs
  have hsum : ∑ t : Fin n, quadForm A (WithLp.toLp 2 (-(A *ᵥ μhat.ofLp))) 0 (xs t) =
      (1 / 2 : ℝ) * (∑ k : Fin d, ∑ l : Fin d,
        A k l * ∑ t : Fin n, (xs t k - μhat k) * (xs t l - μhat l)) -
      (n : ℝ) * ((1 / 2 : ℝ) * inner (𝕜 := ℝ) μhat (WithLp.toLp 2 (A *ᵥ μhat.ofLp))) := by
    simp_rw [quadForm_centered_expand hA μhat]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.mul_sum]
  rw [hsum, mul_sub]
  by_cases hn : n = 0
  · subst hn; simp [μhat, PiLp.inner_apply, sampleMean_apply, sampleCovMatrix_apply,
      Matrix.trace, Matrix.mul_apply]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have htr : (A * sampleCovMatrix xs).trace =
        (n : ℝ)⁻¹ * ∑ k : Fin d, ∑ l : Fin d,
          A k l * ∑ t : Fin n, (xs t k - μhat k) * (xs t l - μhat l) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sampleCovMatrix_apply, μhat,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun t _ ↦ by ring
    rw [htr, ← mul_assoc, ← mul_assoc ((n : ℝ)⁻¹), inv_mul_cancel₀ hn_ne, one_mul]; ring

private lemma trace_ellipticalLambdaScoreMatrix_mul_symm
    {Λ M : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) (hM : M.IsSymm) (i j : Fin d) :
    (ellipticalLambdaScoreMatrix Λ i j * (Λ ^ 2 * M + M * Λ ^ 2)).trace =
      -((M * Λ + Λ * M) i j) := by
  set A := ellipticalLambdaScoreMatrix Λ i j
  set E := Matrix.single i j (1 : ℝ)
  set L := Λ * E + E * Λ
  have hcyc : (A * (Λ ^ 2 * M + M * Λ ^ 2)).trace = ((Λ ^ 2 * A + A * Λ ^ 2) * M).trace := by
    rw [mul_add, Matrix.trace_add, ← Matrix.mul_assoc, Matrix.trace_mul_comm A (M * Λ ^ 2),
      Matrix.mul_assoc M (Λ ^ 2) A, Matrix.trace_mul_comm M (Λ ^ 2 * A), add_comm,
      ← Matrix.trace_add, ← add_mul]
  rw [hcyc, ellipticalLambdaScoreMatrix_spec hΛ i j, Matrix.neg_mul, Matrix.smul_mul,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  have ht3 : ((Lᵀ) * M).trace = (L * M).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq,
      Matrix.trace_mul_comm]
  have hsym_sum : (M * Λ + Λ * M) j i = (M * Λ + Λ * M) i j := by
    have hT : (M * Λ + Λ * M)ᵀ = M * Λ + Λ * M := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        (isSymm_of_posDef hΛ).eq, hM.eq, add_comm]
    exact congrFun (congrFun hT i) j
  rw [add_mul, Matrix.trace_add, ht3]; dsimp only [L]
  rw [add_mul, Matrix.trace_add, Matrix.trace_mul_comm (Λ * E) M, ← Matrix.mul_assoc,
    trace_mul_single, Matrix.mul_assoc, Matrix.trace_mul_comm E (Λ * M), trace_mul_single,
    ← Matrix.add_apply, hsym_sum]; ring

private lemma posDef_cfc_sqrt_inv {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹.PosDef ∧ (CFC.sqrt S)⁻¹⁻¹ * (CFC.sqrt S)⁻¹⁻¹ = S := by
  have hcov : Matrix.covSqrt S = CFC.sqrt S := by rw [Matrix.covSqrt_def]
  have hsqrt_pd : (CFC.sqrt S).PosDef := hcov ▸ hS.posDef_covSqrt
  have hunit : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr hsqrt_pd.det_pos.ne'
  refine ⟨hsqrt_pd.inv, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ hunit, ← hcov]; exact hS.posSemidef.covSqrt_mul_self

private lemma inv_mul_inv_eq_iff_eq_cfc_sqrt_inv {S Λ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hΛ : Λ.PosDef) :
    Λ⁻¹ * Λ⁻¹ = S ↔ Λ = (CFC.sqrt S)⁻¹ := by
  have hcov : Matrix.covSqrt S = CFC.sqrt S := by rw [Matrix.covSqrt_def]
  have hsqrt_pd : (CFC.sqrt S).PosDef := hcov ▸ hS.posDef_covSqrt
  have hunit_sqrt : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr hsqrt_pd.det_pos.ne'
  have hunit_Λ : IsUnit Λ.det := isUnit_iff_ne_zero.mpr hΛ.det_pos.ne'
  rw [← hcov, ← hS.posSemidef.eq_covSqrt_iff hΛ.inv.posSemidef]
  exact ⟨fun h ↦ (Matrix.nonsing_inv_nonsing_inv Λ hunit_Λ).symm.trans (congrArg Inv.inv h),
    fun h ↦ by rw [h, Matrix.nonsing_inv_nonsing_inv _ (hcov ▸ hunit_sqrt)]⟩

/-- **Corollary 1 (Shape-invariance of the Wasserstein estimator):**
given `n ≥ 1` (`[NeZero n]`) observations `xs` with positive-definite sample covariance
`S_n = sampleCovMatrix xs`, `Λhat := (CFC.sqrt S_n)⁻¹` is positive definite with
`Λhat⁻¹ * Λhat⁻¹ = S_n`, and for any `(μ, Λ)` with `Λ.PosDef`, the Wasserstein score estimating
equations vanish iff `μ = sampleMean xs` and `Λ = (CFC.sqrt S_n)⁻¹`, independent of `g`. -/
theorem wassersteinEstimator_elliptical_eq_moment [NeZero n]
    {g : ℝ → ℝ} (hg_std : IsStandardShape (fun z : EuclideanSpace ℝ (Fin d) ↦ g ‖z‖))
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (hS : (sampleCovMatrix xs).PosDef) :
    let μhat := sampleMean xs
    let Λhat := (CFC.sqrt (sampleCovMatrix xs))⁻¹
    Λhat.PosDef ∧ Λhat⁻¹ * Λhat⁻¹ = sampleCovMatrix xs ∧
      ∀ (μ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ), Λ.PosDef →
        (((∀ i : Fin d, (n : ℝ)⁻¹ * ∑ t : Fin n, (xs t i - μ i) = 0) ∧
          (∀ i j : Fin d,
            (n : ℝ)⁻¹ * ∑ t : Fin n, ellipticalLambdaScore g (μ, Λ) i j (xs t) = 0)) ↔
        (μ = μhat ∧ Λ = Λhat)) := by
  dsimp only; obtain ⟨hΛhat_pd, hΛhat_sq⟩ := posDef_cfc_sqrt_inv hS
  refine ⟨hΛhat_pd, hΛhat_sq, fun μ Λ hΛ ↦ ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmu_iff : (∀ i : Fin d, (n : ℝ)⁻¹ * ∑ t : Fin n, (xs t i - μ i) = 0) ↔
      μ = sampleMean xs := by
    constructor
    · intro h; ext i; have hi := h i; rw [mul_eq_zero, inv_eq_zero] at hi
      have hsum := hi.resolve_left hn_ne
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_eq_zero] at hsum
      rw [sampleMean_apply, hsum, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
    · rintro rfl i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sampleMean_apply, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self,
        mul_zero]
  constructor
  · rintro ⟨hmu, hlam⟩
    have hmu_eq : μ = sampleMean xs := hmu_iff.mp hmu; subst hmu_eq; refine ⟨rfl, ?_⟩
    set Δ := sampleCovMatrix xs - Λ⁻¹ * Λ⁻¹
    have hΔ_symm : Δ.IsSymm := by
      have hS_symm : (sampleCovMatrix xs).IsSymm := Matrix.ext fun a b ↦ by
        simp only [Matrix.transpose_apply, sampleCovMatrix_apply]
        exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ mul_comm _ _)
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul,
        (isSymm_of_posDef hΛ.inv).eq, hS_symm.eq]
    set M := sylvesterPosDefSol (Λ ^ 2) Δ
    have hM_spec : Λ ^ 2 * M + M * Λ ^ 2 = Δ := sylvesterPosDefSol_spec (posDef_sq hΛ) hΔ_symm
    have hM_symm : M.IsSymm := sylvesterPosDefSol_isSymm (posDef_sq hΛ) hΔ_symm
    have hM_zero_eq : M * Λ + Λ * M = 0 := by
      ext i j; have hij := hlam i j; set A := ellipticalLambdaScoreMatrix Λ i j
      have hA_symm : A.IsSymm := ellipticalLambdaScoreMatrix_isSymm hΛ i j
      have havg : (n : ℝ)⁻¹ * ∑ t : Fin n, ellipticalLambdaScore g (sampleMean xs, Λ) i j (xs t) =
          (1 / 2 : ℝ) * (A * Δ).trace := by
        simp_rw [ellipticalLambdaScore_apply, ellipticalDensity_eq_affineDeformDensity]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul,
          sample_quadForm_centered_avg hA_symm xs,
          (integral_quadForm_centered_mul_affineDeformDensity hg_std hA_symm
            (sampleMean xs) hΛ).2,
          show A * Δ = A * sampleCovMatrix xs - A * (Λ⁻¹ * Λ⁻¹) from mul_sub A _ _,
          Matrix.trace_sub]; ring
      rw [havg, ← hM_spec, trace_ellipticalLambdaScoreMatrix_mul_symm hΛ hM_symm i j] at hij
      simp only [Matrix.zero_apply]; linarith
    have hM_zero : M = 0 := (existsUnique_sylvester_posDef (B := 0) hΛ Matrix.isSymm_zero).unique
      (by rw [add_comm]; exact hM_zero_eq) (by simp)
    rw [← inv_mul_inv_eq_iff_eq_cfc_sqrt_inv hS hΛ]
    exact (sub_eq_zero.mp (show Δ = 0 from by
      rw [← hM_spec, hM_zero, mul_zero, zero_mul, add_zero])).symm
  · rintro ⟨rfl, rfl⟩; refine ⟨hmu_iff.mpr rfl, fun i j ↦ ?_⟩
    have hA_symm := ellipticalLambdaScoreMatrix_isSymm hΛhat_pd i j
    simp_rw [ellipticalLambdaScore_apply, ellipticalDensity_eq_affineDeformDensity]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul,
      sample_quadForm_centered_avg hA_symm xs, (integral_quadForm_centered_mul_affineDeformDensity
        hg_std hA_symm (sampleMean xs) hΛhat_pd).2, hΛhat_sq, sub_self]

/-- **Theorem 2 (Coincidence of Gaussian `F`-estimator and `W`-estimator):**
under the standard Gaussian shape `f = InformationTheory.isotropicGaussianPDF 1`, a parameter
`(μ, Λ)` with `Λ.PosDef` satisfies the maximum-likelihood (Fisher score) estimating equations
if and only if `(μ, Λ) = (sampleMean xs, (CFC.sqrt (sampleCovMatrix xs))⁻¹)`, coinciding with
the Wasserstein estimator. -/
theorem gaussian_mle_eq_wassersteinEstimator [NeZero n]
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (hS : (sampleCovMatrix xs).PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ) (hΛ : Λ.PosDef) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := InformationTheory.isotropicGaussianPDF (1 : ℝ)
    ((∀ i : Fin d, (n : ℝ)⁻¹ * ∑ t : Fin n,
        fderiv ℝ (fun η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
          Real.log (affineDeformDensity f η.1 η.2 (xs t))) (μ, Λ)
          (EuclideanSpace.single i 1, 0) = 0) ∧
      (∀ i j : Fin d, (n : ℝ)⁻¹ * ∑ t : Fin n,
        fderiv ℝ (fun η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
          Real.log (affineDeformDensity f η.1 η.2 (xs t))) (μ, Λ)
          (0, Matrix.single i j 1) = 0)) ↔
    (μ, Λ) = (sampleMean xs, (CFC.sqrt (sampleCovMatrix xs))⁻¹) := by
  let g : ℝ → ℝ := fun r ↦ (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / 2)
  have hg_pos : ∀ r : ℝ, 0 < g r := fun r ↦
    mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _) (Real.exp_pos _)
  have hg_diff : Differentiable ℝ g := by dsimp only [g]; fun_prop
  have hg0 : deriv g 0 = 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -r ^ 2 / 2) (-(2 * (0 : ℝ)) / 2) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).neg.div_const 2)
    rw [(h1.exp.const_mul ((2 * π) ^ (-(d : ℝ) / 2))).deriv]; ring
  have hf_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (InformationTheory.isotropicGaussianPDF (1 : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      fun x ↦ g ‖x‖ := by
    ext x; rw [InformationTheory.isotropicGaussianPDF_apply zero_lt_one]; simp [g]
  have hlog_eq (η : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)
      (x : EuclideanSpace ℝ (Fin d)) :
      Real.log (affineDeformDensity (InformationTheory.isotropicGaussianPDF (1 : ℝ)) η.1 η.2 x) =
      Real.log (ellipticalDensity g η x) := by
    simp only [affineDeformDensity_apply, ellipticalDensity_apply, hf_eq]
  simp_rw [hlog_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hunit : IsUnit Λ.det := isUnit_iff_ne_zero.mpr hΛ.det_pos.ne'
  have hratio (z : EuclideanSpace ℝ (Fin d)) : deriv g ‖z‖ / g ‖z‖ = -‖z‖ := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -r ^ 2 / 2) (-(2 * ‖z‖) / 2) ‖z‖ := by
      simpa using ((hasDerivAt_pow 2 ‖z‖).neg.div_const 2)
    rw [(h1.exp.const_mul ((2 * π) ^ (-(d : ℝ) / 2))).deriv]; dsimp only [g]
    field_simp [(Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _).ne', (Real.exp_pos _).ne']
  have hfd_mu_pt (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      fderiv ℝ (fun η ↦ Real.log (ellipticalDensity g η x)) (μ, Λ)
        (EuclideanSpace.single i 1, 0) = ((Λ ^ 2) *ᵥ (x.ofLp - μ.ofLp)) i := by
    have hfd_p := congrArg (· (EuclideanSpace.single i (1 : ℝ), (0 : Matrix (Fin d) (Fin d) ℝ)))
      (hasFDerivAt_log_ellipticalDensity_prod hg_pos hg_diff hg0 μ hΛ x).fderiv
    rw [hfd_p]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul]
    change (fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Real.log M.det) Λ) 0 +
      (deriv g ‖affineDeform μ Λ x‖ / g ‖affineDeform μ Λ x‖) * ‖affineDeform μ Λ x‖⁻¹ *
        inner (𝕜 := ℝ) (affineDeform μ Λ x)
          (mulVecRightCLM (x.ofLp - μ.ofLp) 0 - mulVecCLM Λ (EuclideanSpace.single i 1)) = _
    simp only [map_zero, zero_sub, inner_neg_right, zero_add]
    set z := affineDeform μ Λ x
    by_cases hz : ‖z‖ = 0
    · have hxμ : x.ofLp - μ.ofLp = 0 := by
        have h1 : Λ *ᵥ (x.ofLp - μ.ofLp) = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hz)
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Λ hunit] using congrArg (Λ⁻¹ *ᵥ ·) h1
      simp [hz, hxμ]
    · have hz_eq : z = mulVecCLM Λ (x - μ) := rfl
      rw [hratio (affineDeform μ Λ x), neg_mul, mul_inv_cancel₀ hz, neg_one_mul, neg_neg,
        hz_eq, inner_mulVecCLM_symm (isSymm_of_posDef hΛ), EuclideanSpace.inner_single_right]
      simp [mulVecCLM_apply, sq, Matrix.mulVec_mulVec]
  have hfd_lam_pt (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
      fderiv ℝ (fun η ↦ Real.log (ellipticalDensity g η x)) (μ, Λ)
        (0, Matrix.single i j 1) = Λ⁻¹ i j - (Λ *ᵥ (x.ofLp - μ.ofLp)) i * (x j - μ j) := by
    have hfd_p := congrArg (· ((0 : EuclideanSpace ℝ (Fin d)), Matrix.single i j (1 : ℝ)))
      (hasFDerivAt_log_ellipticalDensity_prod hg_pos hg_diff hg0 μ hΛ x).fderiv
    have hinv_symm : Λ⁻¹ j i = Λ⁻¹ i j := congrFun (congrFun (isSymm_of_posDef hΛ.inv) i) j
    rw [hfd_p]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul]
    change (fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Real.log M.det) Λ)
        (Matrix.single i j 1) +
      (deriv g ‖affineDeform μ Λ x‖ / g ‖affineDeform μ Λ x‖) * ‖affineDeform μ Λ x‖⁻¹ *
        inner (𝕜 := ℝ) (affineDeform μ Λ x)
          (mulVecRightCLM (x.ofLp - μ.ofLp) (Matrix.single i j 1) - mulVecCLM Λ 0) = _
    simp only [map_zero, sub_zero, mulVecRightCLM_apply,
      Matrix.fderiv_log_det_apply_of_posDef hΛ, trace_mul_single]
    rw [hinv_symm]; set z := affineDeform μ Λ x
    by_cases hz : ‖z‖ = 0
    · have h0 : (Λ *ᵥ (x.ofLp - μ.ofLp)) i = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (norm_eq_zero.mp hz)
      simp [hz, h0]
    · rw [hratio (affineDeform μ Λ x), neg_mul, mul_inv_cancel₀ hz, neg_one_mul]
      have hinner : inner (𝕜 := ℝ) (affineDeform μ Λ x)
          (WithLp.toLp 2 (Matrix.single i j (1 : ℝ) *ᵥ (x.ofLp - μ.ofLp))) =
          (Λ *ᵥ (x.ofLp - μ.ofLp)) i * (x j - μ j) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, affineDeform_apply,
          Matrix.mulVec, dotProduct, Matrix.single_apply, ite_and, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Pi.sub_apply]
        ring
      rw [hinner]; ring
  simp_rw [hfd_mu_pt, hfd_lam_pt]
  have hmu_iff : (∀ i : Fin d, (n : ℝ)⁻¹ * ∑ t : Fin n, ((Λ ^ 2) *ᵥ (xs t - μ).ofLp) i = 0) ↔
      μ = sampleMean xs := by
    have hsq_unit : IsUnit (Λ ^ 2).det := isUnit_iff_ne_zero.mpr (posDef_sq hΛ).det_pos.ne'
    have hvec (i : Fin d) : (n : ℝ)⁻¹ * ∑ t : Fin n, ((Λ ^ 2) *ᵥ (xs t - μ).ofLp) i =
        ((Λ ^ 2) *ᵥ ((sampleMean xs).ofLp - μ.ofLp)) i := by
      have hk (k : Fin d) : ((sampleMean xs).ofLp - μ.ofLp) k =
          (n : ℝ)⁻¹ * ∑ t : Fin n, (xs t - μ).ofLp k := by
        change sampleMean xs k - μ k = (n : ℝ)⁻¹ * ∑ t : Fin n, (xs t k - μ k)
        rw [sampleMean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
      simp only [Matrix.mulVec, dotProduct, hk, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hvec]; constructor
    · intro h
      have hdiff0 := congrArg ((Λ ^ 2)⁻¹ *ᵥ ·) (funext h : (Λ ^ 2) *ᵥ _ = 0)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (Λ ^ 2) hsq_unit,
        Matrix.mulVec_zero] at hdiff0
      ext i; have hi := congrFun hdiff0 i
      simp only [Matrix.mulVec, dotProduct, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
      exact (sub_eq_zero.mp hi).symm
    · rintro rfl i; simp
  have hsum_iff (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
      (n : ℝ)⁻¹ * ∑ t : Fin n,
        (M⁻¹ i j - (M *ᵥ ((xs t).ofLp - (sampleMean xs).ofLp)) i * (xs t j - sampleMean xs j)) = 0 ↔
      (M * sampleCovMatrix xs) i j = M⁻¹ i j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul, sub_eq_zero, eq_comm, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, sampleCovMatrix_apply, Pi.sub_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine iff_of_eq (congrArg (· = M⁻¹ i j) ?_); rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  constructor
  · rintro ⟨hmu, hlam⟩
    have hmu_eq := hmu_iff.mp hmu; subst hmu_eq
    refine Prod.ext rfl ((inv_mul_inv_eq_iff_eq_cfc_sqrt_inv hS hΛ).mp ?_)
    have hmat : Λ * sampleCovMatrix xs = Λ⁻¹ := Matrix.ext fun i j ↦ (hsum_iff Λ i j).mp (hlam i j)
    rw [← one_mul (sampleCovMatrix xs), ← Matrix.nonsing_inv_mul Λ hunit, Matrix.mul_assoc, hmat]
  · intro heq; set Λ₀ := (CFC.sqrt (sampleCovMatrix xs))⁻¹; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hΛhat_pd, hΛhat_sq⟩ := posDef_cfc_sqrt_inv hS
    have hunit_hat : IsUnit Λ₀.det := isUnit_iff_ne_zero.mpr hΛhat_pd.det_pos.ne'
    refine ⟨hmu_iff.mpr rfl, fun i j ↦ (hsum_iff Λ₀ i j).mpr (congrFun (congrFun ?_ i) j)⟩
    rw [← hΛhat_sq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Λ₀ hunit_hat, one_mul]

end WassersteinAndGaussianEstimators

section OrthogonalityAndOneDim

variable {d n : ℕ}

/-- Every tangent perturbation `δp` to standard shapes (`∫ δp = 0`, `∫ x_i δp = 0`,
`∫ x_i x_j δp = 0`) is `L²`-orthogonal to every quadratic form `quadForm A b c`. -/
theorem integral_quadForm_mul_eq_zero {δp : EuclideanSpace ℝ (Fin d) → ℝ}
    (h0_int : Integrable δp volume) (h0 : ∫ x : EuclideanSpace ℝ (Fin d), δp x = 0)
    (h1_int : ∀ i : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * δp x) volume)
    (h1 : ∀ i : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), x i * δp x = 0)
    (h2_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i * x j) * δp x) volume)
    (h2 : ∀ i j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), (x i * x j) * δp x = 0)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), quadForm A b c x * δp x = 0 := by
  let f2 := fun x : EuclideanSpace ℝ (Fin d) ↦
    ∑ i : Fin d, ∑ j : Fin d, ((1 / 2 : ℝ) * A i j) * ((x i * x j) * δp x)
  let f1 := fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, b i * (x i * δp x)
  have hint2 : Integrable f2 volume :=
    integrable_sum_fun _ fun i _ ↦ integrable_sum_fun _ fun j _ ↦ (h2_int i j).const_mul _
  have hint1 : Integrable f1 volume := integrable_sum_fun _ fun i _ ↦ (h1_int i).const_mul _
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ quadForm A b c x * δp x) =
      fun x ↦ (f2 x + f1 x) + c * δp x := by
    ext x; simp only [f2, f1, quadForm_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, add_mul]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, integral_add (f := fun x ↦ f2 x + f1 x) (g := fun x ↦ c * δp x) (hint2.add hint1)
    (h0_int.const_mul c), integral_add (f := f2) (g := f1) hint2 hint1]; dsimp only [f2, f1]
  rw [integral_sum_fun _ fun i _ ↦ integrable_sum_fun _ fun j _ ↦ (h2_int i j).const_mul _,
    integral_sum_fun _ fun i _ ↦ (h1_int i).const_mul _, integral_const_mul, h0]
  simp_rw [integral_sum_fun _ fun j _ ↦ (h2_int _ j).const_mul _, integral_const_mul, h2, h1]; simp

/-- **Theorem 3 (`L²`-orthogonality of `M_f` and `F_S` at `(0, I)` in the Wasserstein metric):**
any perturbation `δp` tangent to `F_S` (`∫ δp = 0`, `∫ x_i δp = 0`, `∫ x_i x_j δp = 0`) is
`L²`-orthogonal to `x ↦ x_i - 0` and `ellipticalLambdaScore g (0, 1) i j` at `(0, 1)`. -/
theorem ellipticalModel_orthogonal_standardShapes_at_origin (g : ℝ → ℝ)
    {δp : EuclideanSpace ℝ (Fin d) → ℝ}
    (h0_int : Integrable δp volume) (h0 : ∫ x : EuclideanSpace ℝ (Fin d), δp x = 0)
    (h1_int : ∀ i : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * δp x) volume)
    (h1 : ∀ i : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), x i * δp x = 0)
    (h2_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i * x j) * δp x) volume)
    (h2 : ∀ i j : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), (x i * x j) * δp x = 0) :
    (∀ i : Fin d,
      ∫ x : EuclideanSpace ℝ (Fin d), (x i - (0 : EuclideanSpace ℝ (Fin d)) i) * δp x = 0) ∧
    (∀ i j : Fin d,
      ∫ x : EuclideanSpace ℝ (Fin d), ellipticalLambdaScore g (0, 1) i j x * δp x = 0) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i - (0 : EuclideanSpace ℝ (Fin d)) i) =
        quadForm 0 (EuclideanSpace.single i 1) 0 := by
      ext x; simp [quadForm_apply, EuclideanSpace.inner_single_left]
    change ∫ x : EuclideanSpace ℝ (Fin d),
      (fun y : EuclideanSpace ℝ (Fin d) ↦ y i - (0 : EuclideanSpace ℝ (Fin d)) i) x * δp x = 0
    rw [hq]; exact integral_quadForm_mul_eq_zero h0_int h0 h1_int h1 h2_int h2 _ _ _
  · set A := ellipticalLambdaScoreMatrix (1 : Matrix (Fin d) (Fin d) ℝ) i j
    have hq : ellipticalLambdaScore g (0, 1) i j = quadForm A 0 (-(∫ y : EuclideanSpace ℝ (Fin d),
          quadForm A (WithLp.toLp 2 (-(A *ᵥ (0 : EuclideanSpace ℝ (Fin d)).ofLp))) 0 y *
            ellipticalDensity g (0, 1) y)) := by
      ext x; simp [ellipticalLambdaScore_apply, quadForm_apply, A, sub_eq_add_neg]
    rw [hq]; exact integral_quadForm_mul_eq_zero h0_int h0 h1_int h1 h2_int h2 A 0 _

/-- **1D location-scale minimum-Wasserstein estimator sample moment identities
(`IGWS_v3.tex:773--810`):** sorting `x : Fin n → ℝ` via `Tuple.sort x` yields a monotone
order-statistic tuple with the exact same first and second sample moments as `x`. -/
theorem oneDim_minWasserstein_loc_eq_sampleMean (x : Fin n → ℝ) :
    Monotone (x ∘ Tuple.sort x) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x ∘ Tuple.sort x) i = (n : ℝ)⁻¹ * ∑ i : Fin n, x i ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((x ∘ Tuple.sort x) i) ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2 :=
  ⟨Tuple.monotone_sort x,
    by rw [mul_eq_mul_left_iff]; exact Or.inl (Equiv.sum_comp (Tuple.sort x) x),
    by rw [mul_eq_mul_left_iff]; exact Or.inl (Equiv.sum_comp (Tuple.sort x) (fun i ↦ (x i) ^ 2))⟩

/-- **Errata witness for Theorem 1 (`\label{theorem_moment}`, `README.md#formalization-notes` §1)**:
For `d = 2`, `Λ = diag(2, 1) ∈ Sym⁺(2)`, and `(i, j) = (0, 1)`, `E_{01}`,
`L = Λ E_{01} + E_{01} Λ`, and the Sylvester solution `A` of `Λ² A + A Λ² = -L` fail symmetry. -/
theorem ellipticalLambdaScore_asymmetric_counterexample :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let E01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := Λ * E01 + E01 * Λ
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -(3 / 5 : ℝ) else 0
    Λ.PosDef ∧ ¬ E01.IsSymm ∧ ¬ L.IsSymm ∧ Λ ^ 2 * A + A * Λ ^ 2 = -L ∧ ¬ A.IsSymm := by
  intro Λ E01 L A
  refine ⟨Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num), ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun (congrFun h 1) 0; simp [E01, Matrix.single] at h0
  · intro h; have h0 := congrFun (congrFun h 1) 0
    simp [L, Λ, E01, Matrix.mul_apply, Matrix.single] at h0; norm_num at h0
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Λ, E01, L, A, sq, Matrix.mul_apply, Matrix.single]
    norm_num
  · intro h; have h0 := congrFun (congrFun h 1) 0; simp [A] at h0

end OrthogonalityAndOneDim

end Papers.arxiv_2307_12508
