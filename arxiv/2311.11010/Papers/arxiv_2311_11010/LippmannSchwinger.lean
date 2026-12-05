module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "Full Waveform Inversion and
   Lagrange Multipliers", arXiv:2311.11010 (arXiv:2311.11010v1), https://arxiv.org/abs/2311.11010v1,
   DOI: https://doi.org/10.1093/gji/ggae148. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2311_11010.WaveOperator

/-!
# Lippmann–Schwinger Scattering Formulation, Iterative Decoupling, and Physical Interpretations

This module formalizes Section 4 and Figure 1 of Ali Gholami, *Full Waveform Inversion and
Lagrange Multipliers* (`arXiv:2311.11010v1`), under standard Lean axioms:
1. Bilinear Born/contrast scattering source and Lippmann–Schwinger splitting (`scatteringSource`,
   `scatteringSourceBilin`, `scatteringMatrix`, `fwiDataResidual`, `IsLippmannSchwingerPair`,
   `isFwiSolution_iff_isLippmannSchwingerPair`).
2. Gauss–Seidel, Gauss–Newton, split Gauss–Newton, and constitutive least-squares model update
   (`IsGaussSeidelFwiStep`, `IsGaussSeidelTrajectory`, `IsGaussNewtonFwiStep`,
   `IsSplitGaussNewtonStep`, `constitutiveMisfit`, `isLeast_constitutiveMisfit`,
   `constitutiveMisfit_le_forall_iff_of_pos_timeInner`).
3. Auxiliary splitting, split Gauss–Seidel, single-iteration exact convergence, and damped LS
   (`IsSplitLippmannSystem`, `IsSplitGaussSeidelStep`,
   `splitGaussSeidel_single_iteration_convergence`,
   `dampedLS_splitGaussSeidel_eq_penaltyMultiplier`).
4. High-order multiscattering and four-step error-variable iterations (`scatteringSource_decomp`,
   `IsTwoScaleScatteringPair`, `IsPerturbedSplitPair`, `IsRefinedScatteringStep`,
   `IsRearrangedRefinedStep`, `scatteringSourceError`, `scatteringSourceError_next_eq`,
   `IsErrorRefinedStep`, `IsErrorRefinedLSStep`, `dampedLS_errorRefined_eq_augmentedLagrangian`).

## Main declarations

* `Papers.arxiv_2311_11010.scatteringSource`, `Papers.arxiv_2311_11010.scatteringSourceBilin`
* `Papers.arxiv_2311_11010.scatteringMatrix`, `Papers.arxiv_2311_11010.fwiDataResidual`
* `Papers.arxiv_2311_11010.IsLippmannSchwingerPair`,
  `Papers.arxiv_2311_11010.isFwiSolution_iff_isLippmannSchwingerPair`
* `Papers.arxiv_2311_11010.IsGaussSeidelFwiStep`, `Papers.arxiv_2311_11010.IsGaussNewtonFwiStep`
* `Papers.arxiv_2311_11010.IsSplitGaussNewtonStep`, `Papers.arxiv_2311_11010.constitutiveMisfit`
* `Papers.arxiv_2311_11010.IsSplitLippmannSystem`
* `Papers.arxiv_2311_11010.IsSplitGaussSeidelStep`,
  `Papers.arxiv_2311_11010.splitGaussSeidel_single_iteration_convergence`
* `Papers.arxiv_2311_11010.IsTwoScaleScatteringPair`
* `Papers.arxiv_2311_11010.IsPerturbedSplitPair`,
  `Papers.arxiv_2311_11010.IsRefinedScatteringStep`
* `Papers.arxiv_2311_11010.IsRearrangedRefinedStep`
* `Papers.arxiv_2311_11010.scatteringSourceError`, `Papers.arxiv_2311_11010.IsErrorRefinedStep`
* `Papers.arxiv_2311_11010.IsErrorRefinedLSStep`,
  `Papers.arxiv_2311_11010.dampedLS_errorRefined_eq_augmentedLagrangian`

## Source correspondence

Read against `2023_multiplier.tex` (`arXiv:2311.11010v1`):
* `\label{physical_interp}`, `\label{Pair2b}`: `scatteringSource`,
  `scatteringSourceBilin`, `waveMatrix_apply_eq_sub_scatteringSource`, `scatteringMatrix`,
  `waveMatrix_eq_iff_lippmannSchwinger`, `fwiDataResidual`, `IsLippmannSchwingerPair`,
  `isFwiSolution_iff_isLippmannSchwingerPair`.
* `\label{GS}`, `\label{m_update}`:
  `IsGaussSeidelFwiStep`, `IsGaussSeidelTrajectory`, `IsGaussNewtonFwiStep`,
  `isGaussSeidelFwiStep_self_iff_isGaussNewtonFwiStep`, `IsSplitGaussNewtonStep`,
  `exists_isSplitGaussNewtonStep_iff_isGaussNewtonFwiStep`, `constitutiveMisfit`,
  `adjoint_splitGaussNewton_eq_reducedFwiUpdate`, `constitutiveMisfit_eq_add_norm_sq`,
  `isLeast_constitutiveMisfit`, `constitutiveMisfit_le_forall_iff_of_pos_timeInner`,
  `eq_fwiModelUpdate_of_scatteringSource_eq`.
* `\label{split}`, `\label{SGSc}`: `IsSplitLippmannSystem`,
  `exists_isSplitLippmannSystem_iff_isLippmannSchwingerPair`, `IsSplitGaussSeidelStep`,
  `IsSplitGaussSeidelStep.scatteringSource_and_waveMatrix_eq`, `scatteringMatrix_tikhonovMatrix_eq`,
  `splitGaussSeidel_single_iteration_convergence`, `dampedLS_splitGaussSeidel_eq_penaltyMultiplier`,
  `exists_causal_single_iteration_splitGaussSeidel_recovery`.
* `\label{erros}`, `\label{Pair5_iterc}`: `scatteringSource_decomp`,
  `IsTwoScaleScatteringPair`, `IsPerturbedSplitPair`, `IsRefinedScatteringStep`,
  `IsRearrangedRefinedStep`, `isRefinedScatteringStep_iff_isRearrangedRefinedStep`,
  `refinedScatteringStep_dataResidual_of_norm_sub_eq_zero`, `scatteringSourceError`,
  `isFwiSolution_of_refinedScatteringStep_fixedPoint`, `scatteringSourceError_next_eq`,
  `IsErrorRefinedStep`, `IsErrorRefinedLSStep`, `IsRearrangedRefinedLSStep`,
  `isErrorRefinedStep_zero_iff_isSplitGaussSeidelStep`,
  `isRearrangedRefinedStep_iff_isErrorRefinedStep`,
  `isRearrangedRefinedLSStep_iff_isErrorRefinedLSStep`,
  `isErrorRefinedTrajectory_iff_isRearrangedRefinedTrajectory`,
  `isErrorRefinedLSTrajectory_iff_isRearrangedRefinedLSTrajectory`,
  `dampedLS_errorRefined_eq_augmentedLagrangian`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2311_11010

/-! ### 1. Bilinear Born/Contrast Scattering Source and Lippmann–Schwinger Splitting -/

section ScatteringSource

variable {X T : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Bilinear secondary Born / contrast scattering source $\varphi(u, \delta m) = -\delta m \circ
(D_{tt} u)$ on `EuclideanSpace ℝ (X × T)`. -/
noncomputable def scatteringSource (Dtt : Matrix (X × T) (X × T) ℝ)
    (u : EuclideanSpace ℝ (X × T)) (δm : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  -spaceMul δm (Dtt.toEuclideanLin u)

/-- Definitional unfolding of `scatteringSource`. -/
theorem scatteringSource_def (Dtt : Matrix (X × T) (X × T) ℝ) (u : EuclideanSpace ℝ (X × T))
    (δm : EuclideanSpace ℝ X) : scatteringSource Dtt u δm = -spaceMul δm (Dtt.toEuclideanLin u) :=
  by rfl

/-- Space–time coordinate formula for `scatteringSource`. -/
@[simp, grind =] theorem scatteringSource_apply (Dtt : Matrix (X × T) (X × T) ℝ)
    (u : EuclideanSpace ℝ (X × T)) (δm : EuclideanSpace ℝ X) (xt : X × T) :
    scatteringSource Dtt u δm xt = -(δm xt.1 * Dtt.toEuclideanLin u xt) := by
  rw [scatteringSource_def, PiLp.neg_apply, spaceMul_apply]

/-- Left zero law for `scatteringSource`. -/
@[simp, grind =] theorem scatteringSource_zero_left (Dtt : Matrix (X × T) (X × T) ℝ)
    (δm : EuclideanSpace ℝ X) : scatteringSource Dtt 0 δm = 0 := by
  rw [scatteringSource_def, map_zero, spaceMul_zero_right, neg_zero]

/-- Right zero law for `scatteringSource`. -/
@[simp, grind =] theorem scatteringSource_zero_right (Dtt : Matrix (X × T) (X × T) ℝ)
    (u : EuclideanSpace ℝ (X × T)) : scatteringSource Dtt u 0 = 0 := by
  rw [scatteringSource_def, spaceMul_zero_left, neg_zero]

/-- Vanishing of `scatteringSource` at zero model perturbation `m - m`. -/
theorem scatteringSource_sub_self (Dtt : Matrix (X × T) (X × T) ℝ)
    (u : EuclideanSpace ℝ (X × T)) (m : EuclideanSpace ℝ X) :
    scatteringSource Dtt u (m - m) = 0 := by rw [sub_self, scatteringSource_zero_right]

/-- Additivity of `scatteringSource` in the wavefield slot. -/
theorem scatteringSource_add_left (Dtt : Matrix (X × T) (X × T) ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (X × T)) (δm : EuclideanSpace ℝ X) :
    scatteringSource Dtt (u₁ + u₂) δm =
      scatteringSource Dtt u₁ δm + scatteringSource Dtt u₂ δm := by
  rw [scatteringSource_def, scatteringSource_def, scatteringSource_def, map_add,
    spaceMul_add_right, neg_add]

/-- Additivity of `scatteringSource` in the model-perturbation slot. -/
theorem scatteringSource_add_right (Dtt : Matrix (X × T) (X × T) ℝ) (u : EuclideanSpace ℝ (X × T))
    (δm₁ δm₂ : EuclideanSpace ℝ X) :
    scatteringSource Dtt u (δm₁ + δm₂) =
      scatteringSource Dtt u δm₁ + scatteringSource Dtt u δm₂ := by
  rw [scatteringSource_def, scatteringSource_def, scatteringSource_def, spaceMul_add_left, neg_add]

/-- Subtraction linearity of `scatteringSource` in the wavefield slot. -/
theorem scatteringSource_sub_left (Dtt : Matrix (X × T) (X × T) ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (X × T)) (δm : EuclideanSpace ℝ X) :
    scatteringSource Dtt (u₁ - u₂) δm =
      scatteringSource Dtt u₁ δm - scatteringSource Dtt u₂ δm := by
  rw [scatteringSource_def, scatteringSource_def, scatteringSource_def, map_sub,
    spaceMul_sub_right, neg_sub_neg]; abel

/-- Subtraction linearity of `scatteringSource` in the model-perturbation slot. -/
theorem scatteringSource_sub_right (Dtt : Matrix (X × T) (X × T) ℝ) (u : EuclideanSpace ℝ (X × T))
    (δm₁ δm₂ : EuclideanSpace ℝ X) :
    scatteringSource Dtt u (δm₁ - δm₂) =
      scatteringSource Dtt u δm₁ - scatteringSource Dtt u δm₂ := by
  rw [scatteringSource_def, scatteringSource_def, scatteringSource_def, spaceMul_sub_left,
    neg_sub_neg]; abel

/-- Negation law for `scatteringSource` in the wavefield slot. -/
@[simp, grind =] theorem scatteringSource_neg_left (Dtt : Matrix (X × T) (X × T) ℝ)
    (u : EuclideanSpace ℝ (X × T)) (δm : EuclideanSpace ℝ X) :
    scatteringSource Dtt (-u) δm = -scatteringSource Dtt u δm := by
  rw [scatteringSource_def, scatteringSource_def, map_neg, spaceMul_neg_right]

/-- Negation law for `scatteringSource` in the model-perturbation slot. -/
@[simp, grind =] theorem scatteringSource_neg_right (Dtt : Matrix (X × T) (X × T) ℝ)
    (u : EuclideanSpace ℝ (X × T)) (δm : EuclideanSpace ℝ X) :
    scatteringSource Dtt u (-δm) = -scatteringSource Dtt u δm := by
  rw [scatteringSource_def, scatteringSource_def, spaceMul_neg_left]

/-- Scalar-multiplication linearity of `scatteringSource` in the wavefield slot. -/
theorem scatteringSource_smul_left (Dtt : Matrix (X × T) (X × T) ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (X × T)) (δm : EuclideanSpace ℝ X) :
    scatteringSource Dtt (c • u) δm = c • scatteringSource Dtt u δm := by
  rw [scatteringSource_def, scatteringSource_def, map_smul, spaceMul_smul_right, smul_neg]

/-- Scalar-multiplication linearity of `scatteringSource` in the model-perturbation slot. -/
theorem scatteringSource_smul_right (Dtt : Matrix (X × T) (X × T) ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (X × T)) (δm : EuclideanSpace ℝ X) :
    scatteringSource Dtt u (c • δm) = c • scatteringSource Dtt u δm := by
  rw [scatteringSource_def, scatteringSource_def, spaceMul_smul_left, smul_neg]

/-- `scatteringSource Dtt` bundled as an `ℝ`-bilinear map. -/
noncomputable def scatteringSourceBilin (Dtt : Matrix (X × T) (X × T) ℝ) :
    EuclideanSpace ℝ (X × T) →ₗ[ℝ] EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (X × T) where
  toFun u := { toFun := scatteringSource Dtt u, map_add' := scatteringSource_add_right Dtt u,
               map_smul' := fun c δm ↦ scatteringSource_smul_right Dtt c u δm }
  map_add' u₁ u₂ := by ext δm xt; simp [scatteringSource_add_left]
  map_smul' c u := by ext δm xt; simp [scatteringSource_smul_left]

/-- Definitional unfolding of `scatteringSourceBilin`. -/
theorem scatteringSourceBilin_def (Dtt : Matrix (X × T) (X × T) ℝ) (u : EuclideanSpace ℝ (X × T)) :
    (scatteringSourceBilin Dtt u : EuclideanSpace ℝ X → EuclideanSpace ℝ (X × T)) =
      scatteringSource Dtt u := by rfl

/-- Evaluation of `scatteringSourceBilin` agrees with `scatteringSource`. -/
@[simp, grind =] theorem scatteringSourceBilin_apply (Dtt : Matrix (X × T) (X × T) ℝ)
    (u : EuclideanSpace ℝ (X × T)) (δm : EuclideanSpace ℝ X) :
    scatteringSourceBilin Dtt u δm = scatteringSource Dtt u δm := by rfl

private lemma fwiModelUpdate_one_scatteringSource (Dtt : Matrix (X × T) (X × T) ℝ)
    (m δm : EuclideanSpace ℝ X) (uPlus : EuclideanSpace ℝ (X × T))
    (hpos : ∀ x : X, 0 < timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x) :
    fwiModelUpdate Dtt 1 m uPlus (scatteringSource Dtt uPlus δm) = m + δm := by
  rw [scatteringSource_def]; exact fwiModelUpdate_one_neg_spaceMul Dtt m δm uPlus hpos

/-- **Exact affine-bilinear wave-operator splitting**:
$A(m^*) u^* = A(m) u^* - \varphi(u^*, m^* - m)$. -/
theorem waveMatrix_apply_eq_sub_scatteringSource (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (m mStar : EuclideanSpace ℝ X) (uStar : EuclideanSpace ℝ (X × T)) :
    (waveMatrix Dtt L0 mStar).toEuclideanLin uStar =
      (waveMatrix Dtt L0 m).toEuclideanLin uStar - scatteringSource Dtt uStar (mStar - m) := by
  rw [scatteringSource_def, ← waveMatrix_toEuclideanLin_sub Dtt L0 mStar m uStar]; abel

/-- **Lippmann–Schwinger wave equation equivalence**: $A(m^*) u^* = b^*$ holds iff
$A(m) u^* = b^* + \varphi(u^*, m^* - m)$. -/
theorem waveMatrix_eq_iff_lippmannSchwinger (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (m mStar : EuclideanSpace ℝ X)
    (uStar : EuclideanSpace ℝ (X × T)) :
    (waveMatrix Dtt L0 mStar).toEuclideanLin uStar = bStar ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uStar =
        bStar + scatteringSource Dtt uStar (mStar - m) := by
  rw [waveMatrix_apply_eq_sub_scatteringSource Dtt L0 m mStar uStar, sub_eq_iff_eq_add]

end ScatteringSource

section LippmannSchwingerSystem

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Forward scattered-data operator $S(A) = P A^{-1}$ mapping space–time sources to data. -/
noncomputable def scatteringMatrix (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) :
    Matrix D (X × T) ℝ := P * A⁻¹

/-- Definitional unfolding of `scatteringMatrix`. -/
theorem scatteringMatrix_def (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) :
    scatteringMatrix P A = P * A⁻¹ := by rfl

/-- Entry formula for `scatteringMatrix`. -/
@[simp, grind =] theorem scatteringMatrix_apply (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) (i : D) (xt : X × T) :
    scatteringMatrix P A i xt = (P * A⁻¹) i xt := by rfl

/-- When `A` is invertible, `scatteringMatrix P A` maps `A u` back to `P u`. -/
theorem scatteringMatrix_toEuclideanLin_apply_of_isUnit (P : Matrix D (X × T) ℝ)
    {A : Matrix (X × T) (X × T) ℝ} (hA : IsUnit A) (u : EuclideanSpace ℝ (X × T)) :
    (scatteringMatrix P A).toEuclideanLin (A.toEuclideanLin u) = P.toEuclideanLin u := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [scatteringMatrix_def, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetA, Matrix.mul_one]

private lemma toEuclideanLin_injective_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : Function.Injective A.toEuclideanLin := fun u v huv ↦ by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hinv : ∀ x, A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := fun x ↦ by
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ hdetA, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [← hinv u, huv, hinv v]

/-- Scattered data (data residual) $\delta d(m) = d^* - S(A(m)) b^* = d^* - P A(m)^{-1} b^*$. -/
noncomputable def fwiDataResidual (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X) :
    EuclideanSpace ℝ D := dStar - (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin bStar

/-- Definitional unfolding of `fwiDataResidual`. -/
theorem fwiDataResidual_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X) :
    fwiDataResidual Dtt L0 P bStar dStar m =
      dStar - (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin bStar := by rfl

/-- Coordinate formula for `fwiDataResidual`. -/
@[simp, grind =] theorem fwiDataResidual_apply (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (i : D) :
    fwiDataResidual Dtt L0 P bStar dStar m i =
      dStar i - (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin bStar i := by rfl

/-- Coupled Lippmann–Schwinger FWI equations around background model `m`. -/
def IsLippmannSchwingerPair (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mStar : EuclideanSpace ℝ X)
    (uStar : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 m).toEuclideanLin uStar = bStar + scatteringSource Dtt uStar (mStar - m) ∧
    (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
      (scatteringSource Dtt uStar (mStar - m)) = fwiDataResidual Dtt L0 P bStar dStar m

/-- Definitional unfolding of `IsLippmannSchwingerPair`. -/
theorem isLippmannSchwingerPair_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mStar : EuclideanSpace ℝ X)
    (uStar : EuclideanSpace ℝ (X × T)) :
    IsLippmannSchwingerPair Dtt L0 P bStar dStar m mStar uStar ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uStar =
          bStar + scatteringSource Dtt uStar (mStar - m) ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
          (scatteringSource Dtt uStar (mStar - m)) = fwiDataResidual Dtt L0 P bStar dStar m := by
  rfl

/-- Equivalence characterization of `IsLippmannSchwingerPair`. -/
@[simp, grind =] theorem isLippmannSchwingerPair_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar uStar : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mStar : EuclideanSpace ℝ X} :
    IsLippmannSchwingerPair Dtt L0 P bStar dStar m mStar uStar ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uStar =
          bStar + scatteringSource Dtt uStar (mStar - m) ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
          (scatteringSource Dtt uStar (mStar - m)) = fwiDataResidual Dtt L0 P bStar dStar m := by
  rfl

/-- **Coupled FWI is equivalent to `IsLippmannSchwingerPair`** under `IsUnit (A(m))`. -/
theorem isFwiSolution_iff_isLippmannSchwingerPair {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar uStar : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mStar : EuclideanSpace ℝ X}
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    IsFwiSolution Dtt L0 P bStar dStar mStar uStar ↔
      IsLippmannSchwingerPair Dtt L0 P bStar dStar m mStar uStar := by
  rw [isFwiSolution_iff, isLippmannSchwingerPair_iff,
    waveMatrix_eq_iff_lippmannSchwinger Dtt L0 bStar m mStar uStar]
  refine and_congr_right fun hwave ↦ ?_
  have hP : P.toEuclideanLin uStar =
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin bStar +
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
          (scatteringSource Dtt uStar (mStar - m)) := by
    rw [← scatteringMatrix_toEuclideanLin_apply_of_isUnit P hA uStar, hwave, map_add]
  rw [hP, fwiDataResidual_def]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

end LippmannSchwingerSystem

/-! ### 2. Gauss–Seidel, Gauss–Newton, Split Gauss–Newton & Constitutive Least Squares -/

section BasicIterations

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- One alternating Gauss–Seidel FWI step updating `uPlus` and `mPlus` from `(mPrev, m, u)`. -/
def IsGaussSeidelFwiStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (mPrev m : EuclideanSpace ℝ X)
    (u : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (uPlus : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + scatteringSource Dtt u (m - mPrev) ∧
    (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
      (scatteringSource Dtt uPlus (mPlus - m)) = fwiDataResidual Dtt L0 P bStar dStar m

/-- Definitional unfolding of `IsGaussSeidelFwiStep`. -/
theorem isGaussSeidelFwiStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (mPrev m : EuclideanSpace ℝ X)
    (u : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (uPlus : EuclideanSpace ℝ (X × T)) :
    IsGaussSeidelFwiStep Dtt L0 P bStar dStar mPrev m u mPlus uPlus ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + scatteringSource Dtt u (m - mPrev) ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
          (scatteringSource Dtt uPlus (mPlus - m)) = fwiDataResidual Dtt L0 P bStar dStar m := by
  rfl

/-- Equivalence characterization of `IsGaussSeidelFwiStep`. -/
@[simp, grind =] theorem isGaussSeidelFwiStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar u uPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {mPrev m mPlus : EuclideanSpace ℝ X} :
    IsGaussSeidelFwiStep Dtt L0 P bStar dStar mPrev m u mPlus uPlus ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + scatteringSource Dtt u (m - mPrev) ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
          (scatteringSource Dtt uPlus (mPlus - m)) = fwiDataResidual Dtt L0 P bStar dStar m := by
  rfl

/-- Multi-step Gauss–Seidel FWI trajectory `(mSeq, uSeq)` initialized with $m_{-1} = m_0$. -/
def IsGaussSeidelTrajectory (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (mSeq : ℕ → EuclideanSpace ℝ X) (uSeq : ℕ → EuclideanSpace ℝ (X × T)) : Prop :=
  IsGaussSeidelFwiStep Dtt L0 P bStar dStar (mSeq 0) (mSeq 0) (uSeq 0) (mSeq 1) (uSeq 1) ∧
    ∀ k, IsGaussSeidelFwiStep Dtt L0 P bStar dStar
      (mSeq k) (mSeq (k + 1)) (uSeq (k + 1)) (mSeq (k + 2)) (uSeq (k + 2))

/-- Definitional unfolding of `IsGaussSeidelTrajectory`. -/
theorem isGaussSeidelTrajectory_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (mSeq : ℕ → EuclideanSpace ℝ X) (uSeq : ℕ → EuclideanSpace ℝ (X × T)) :
    IsGaussSeidelTrajectory Dtt L0 P bStar dStar mSeq uSeq ↔
      IsGaussSeidelFwiStep Dtt L0 P bStar dStar (mSeq 0) (mSeq 0) (uSeq 0) (mSeq 1) (uSeq 1) ∧
        ∀ k, IsGaussSeidelFwiStep Dtt L0 P bStar dStar
          (mSeq k) (mSeq (k + 1)) (uSeq (k + 1)) (mSeq (k + 2)) (uSeq (k + 2)) := by rfl

/-- Equivalence characterization of `IsGaussSeidelTrajectory`. -/
@[simp, grind =] theorem isGaussSeidelTrajectory_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {mSeq : ℕ → EuclideanSpace ℝ X} {uSeq : ℕ → EuclideanSpace ℝ (X × T)} :
    IsGaussSeidelTrajectory Dtt L0 P bStar dStar mSeq uSeq ↔
      IsGaussSeidelFwiStep Dtt L0 P bStar dStar (mSeq 0) (mSeq 0) (uSeq 0) (mSeq 1) (uSeq 1) ∧
        ∀ k, IsGaussSeidelFwiStep Dtt L0 P bStar dStar
          (mSeq k) (mSeq (k + 1)) (uSeq (k + 1)) (mSeq (k + 2)) (uSeq (k + 2)) := by rfl

/-- One Gauss–Newton FWI step: $A(m) u^+ = b^*$ and $S(A(m)) \varphi(u^+, m^+ - m) = \delta d$. -/
def IsGaussNewtonFwiStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mPlus : EuclideanSpace ℝ X)
    (uPlus : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar ∧
    (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
      (scatteringSource Dtt uPlus (mPlus - m)) = fwiDataResidual Dtt L0 P bStar dStar m

/-- Definitional unfolding of `IsGaussNewtonFwiStep`. -/
theorem isGaussNewtonFwiStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mPlus : EuclideanSpace ℝ X)
    (uPlus : EuclideanSpace ℝ (X × T)) :
    IsGaussNewtonFwiStep Dtt L0 P bStar dStar m mPlus uPlus ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
          (scatteringSource Dtt uPlus (mPlus - m)) = fwiDataResidual Dtt L0 P bStar dStar m := by
  rfl

/-- Equivalence characterization of `IsGaussNewtonFwiStep`. -/
@[simp, grind =] theorem isGaussNewtonFwiStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar uPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mPlus : EuclideanSpace ℝ X} :
    IsGaussNewtonFwiStep Dtt L0 P bStar dStar m mPlus uPlus ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
          (scatteringSource Dtt uPlus (mPlus - m)) = fwiDataResidual Dtt L0 P bStar dStar m := by
  rfl

/-- **Zero-scattering reduction**: when $\varphi(u, m - m^-) = 0$, `IsGaussSeidelFwiStep` reduces
identically to `IsGaussNewtonFwiStep`. -/
theorem isGaussSeidelFwiStep_of_scatteringSource_eq_zero_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar u uPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {mPrev m mPlus : EuclideanSpace ℝ X}
    (hzero : scatteringSource Dtt u (m - mPrev) = 0) :
    IsGaussSeidelFwiStep Dtt L0 P bStar dStar mPrev m u mPlus uPlus ↔
      IsGaussNewtonFwiStep Dtt L0 P bStar dStar m mPlus uPlus := by
  rw [isGaussSeidelFwiStep_iff, isGaussNewtonFwiStep_iff, hzero, add_zero]

/-- **Gauss–Seidel to Gauss–Newton specialization** at $m^- = m$. -/
theorem isGaussSeidelFwiStep_self_iff_isGaussNewtonFwiStep (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (uPlus : EuclideanSpace ℝ (X × T)) :
    IsGaussSeidelFwiStep Dtt L0 P bStar dStar m m u mPlus uPlus ↔
      IsGaussNewtonFwiStep Dtt L0 P bStar dStar m mPlus uPlus :=
  isGaussSeidelFwiStep_of_scatteringSource_eq_zero_iff (scatteringSource_sub_self Dtt u m)

/-- One split Gauss–Newton FWI step with auxiliary multiplier $\lambda^+$. -/
def IsSplitGaussNewtonStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (uPlus lamPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) : Prop :=
  (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar ∧
    (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
      fwiDataResidual Dtt L0 P bStar dStar m ∧ scatteringSource Dtt uPlus (mPlus - m) = lamPlus

/-- Definitional unfolding of `IsSplitGaussNewtonStep`. -/
theorem isSplitGaussNewtonStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (uPlus lamPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    IsSplitGaussNewtonStep Dtt L0 P bStar dStar m uPlus lamPlus mPlus ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m ∧
        scatteringSource Dtt uPlus (mPlus - m) = lamPlus := by rfl

/-- Equivalence characterization of `IsSplitGaussNewtonStep`. -/
@[simp, grind =] theorem isSplitGaussNewtonStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar uPlus lamPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mPlus : EuclideanSpace ℝ X} :
    IsSplitGaussNewtonStep Dtt L0 P bStar dStar m uPlus lamPlus mPlus ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m ∧
        scatteringSource Dtt uPlus (mPlus - m) = lamPlus := by rfl

/-- **Exact equivalence between split Gauss–Newton and Gauss–Newton** by eliminating $\lambda^+$. -/
theorem exists_isSplitGaussNewtonStep_iff_isGaussNewtonFwiStep (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    (∃ lamPlus, IsSplitGaussNewtonStep Dtt L0 P bStar dStar m uPlus lamPlus mPlus) ↔
      IsGaussNewtonFwiStep Dtt L0 P bStar dStar m mPlus uPlus :=
  ⟨fun ⟨_, hu, hlam, hphi⟩ ↦ ⟨hu, by rw [hphi, hlam]⟩,
    fun ⟨hu, hdata⟩ ↦ ⟨scatteringSource Dtt uPlus (mPlus - m), hu, hdata, rfl⟩⟩

/-- **Adjoint-multiplier correspondence with reduced Lagrangian FWI** under $\lambda^+ = \alpha
S(A(m))^\top \delta d(m) = \alpha v^+$. -/
theorem adjoint_splitGaussNewton_eq_reducedFwiUpdate [Fintype D] [DecidableEq D]
    {Dtt L0 : Matrix (X × T) (X × T) ℝ} (P : Matrix D (X × T) ℝ)
    {bStar uPlus : EuclideanSpace ℝ (X × T)} (dStar : EuclideanSpace ℝ D) {m : EuclideanSpace ℝ X}
    (α : ℝ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (hu : (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar) :
    let A := waveMatrix Dtt L0 m
    let vPlus := (A⁻¹ᵀ * Pᵀ).toEuclideanLin (dStar - P.toEuclideanLin uPlus)
    let lamPlus := α • (scatteringMatrix P A)ᵀ.toEuclideanLin
      (fwiDataResidual Dtt L0 P bStar dStar m)
    lamPlus = α • vPlus ∧
      fwiModelUpdate Dtt 1 m uPlus lamPlus = fwiModelUpdate Dtt α m uPlus vPlus := by
  intro A vPlus lamPlus
  have hlam : lamPlus = α • vPlus := by
    dsimp only [lamPlus, vPlus, A]
    rw [fwiDataResidual_def, ← hu, scatteringMatrix_toEuclideanLin_apply_of_isUnit P hA,
      scatteringMatrix_def, Matrix.transpose_mul]
  exact ⟨hlam, by rw [hlam, fwiModelUpdate_smul_multiplier, one_mul]⟩

end BasicIterations

section ConstitutiveLeastSquares

variable {X T : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Squared $\ell_2$ constitutive-equation misfit $\|\varphi(u^+, m^+ - m) - \lambda^+\|_2^2$. -/
noncomputable def constitutiveMisfit (Dtt : Matrix (X × T) (X × T) ℝ) (m : EuclideanSpace ℝ X)
    (uPlus lamPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) : ℝ :=
  ‖scatteringSource Dtt uPlus (mPlus - m) - lamPlus‖ ^ 2

/-- Definitional unfolding of `constitutiveMisfit`. -/
theorem constitutiveMisfit_def (Dtt : Matrix (X × T) (X × T) ℝ) (m : EuclideanSpace ℝ X)
    (uPlus lamPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    constitutiveMisfit Dtt m uPlus lamPlus mPlus =
      ‖scatteringSource Dtt uPlus (mPlus - m) - lamPlus‖ ^ 2 := by rfl

omit [Fintype X] [DecidableEq X] [DecidableEq T] in
private lemma slice_eq_zero_of_timeInner_self_eq_zero {w : EuclideanSpace ℝ (X × T)} {x : X}
    (hx : timeInner w w x = 0) (t : T) : w (x, t) = 0 := by
  by_contra hne; linarith [(timeInner_self_pos_iff w x).mpr ⟨t, hne⟩]

private lemma timeInner_constitutive_residual_eq_zero (Dtt : Matrix (X × T) (X × T) ℝ)
    (m : EuclideanSpace ℝ X) (uPlus lamPlus : EuclideanSpace ℝ (X × T)) :
    let mHat := fwiModelUpdate Dtt 1 m uPlus lamPlus
    timeInner (Dtt.toEuclideanLin uPlus)
      (scatteringSource Dtt uPlus (mHat - m) - lamPlus) = 0 := by
  intro mHat; set w := Dtt.toEuclideanLin uPlus; ext x
  rw [PiLp.zero_apply, timeInner_sub_right, scatteringSource_def, timeInner_neg_right,
    PiLp.sub_apply, PiLp.neg_apply, timeInner_spaceMul_right, PiLp.sub_apply]
  by_cases ha : timeInner w w x = 0
  · have hwx : ∀ t : T, w (x, t) = 0 := slice_eq_zero_of_timeInner_self_eq_zero ha
    have hb : timeInner w lamPlus x = 0 := by simp [timeInner_apply, hwx]
    rw [ha, hb, mul_zero, neg_zero, sub_zero]
  · have hm : mHat x - m x = -(timeInner lamPlus w x / timeInner w w x) := by
      simp only [mHat, fwiModelUpdate_apply, one_mul, w]; ring
    rw [hm, timeInner_comm w lamPlus, neg_mul, neg_neg, div_mul_cancel₀ _ ha, sub_self]

private lemma inner_scatteringSource_constitutive_residual (Dtt : Matrix (X × T) (X × T) ℝ)
    (m η : EuclideanSpace ℝ X) (uPlus lamPlus : EuclideanSpace ℝ (X × T)) :
    let mHat := fwiModelUpdate Dtt 1 m uPlus lamPlus
    ⟪scatteringSource Dtt uPlus η, scatteringSource Dtt uPlus (mHat - m) - lamPlus⟫_ℝ = 0 := by
  intro mHat
  rw [scatteringSource_def, inner_neg_left, inner_spaceMul_left,
    timeInner_constitutive_residual_eq_zero Dtt m uPlus lamPlus, inner_zero_right, neg_zero]

/-- **Orthogonal Pythagorean decomposition of `constitutiveMisfit`** around
`mHat := fwiModelUpdate Dtt 1 m uPlus lamPlus` (unconditional across all illumination regimes). -/
theorem constitutiveMisfit_eq_add_norm_sq (Dtt : Matrix (X × T) (X × T) ℝ)
    (m : EuclideanSpace ℝ X) (uPlus lamPlus : EuclideanSpace ℝ (X × T))
    (m' : EuclideanSpace ℝ X) :
    constitutiveMisfit Dtt m uPlus lamPlus m' =
      constitutiveMisfit Dtt m uPlus lamPlus (fwiModelUpdate Dtt 1 m uPlus lamPlus) +
        ‖scatteringSource Dtt uPlus (m' - fwiModelUpdate Dtt 1 m uPlus lamPlus)‖ ^ 2 := by
  set mHat := fwiModelUpdate Dtt 1 m uPlus lamPlus
  have hsplit : scatteringSource Dtt uPlus (m' - m) - lamPlus =
      (scatteringSource Dtt uPlus (mHat - m) - lamPlus) +
        scatteringSource Dtt uPlus (m' - mHat) := by
    have hm : m' - m = (mHat - m) + (m' - mHat) := by abel
    rw [hm, scatteringSource_add_right]; abel
  have horth : ⟪scatteringSource Dtt uPlus (mHat - m) - lamPlus,
      scatteringSource Dtt uPlus (m' - mHat)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_scatteringSource_constitutive_residual Dtt m (m' - mHat) uPlus lamPlus
  rw [constitutiveMisfit_def, constitutiveMisfit_def, hsplit, norm_add_sq_real, horth, mul_zero,
    add_zero]

/-- **Unconditional global optimality of `fwiModelUpdate Dtt 1`** for `constitutiveMisfit`. -/
theorem constitutiveMisfit_fwiModelUpdate_le (Dtt : Matrix (X × T) (X × T) ℝ)
    (m : EuclideanSpace ℝ X) (uPlus lamPlus : EuclideanSpace ℝ (X × T))
    (m' : EuclideanSpace ℝ X) :
    constitutiveMisfit Dtt m uPlus lamPlus (fwiModelUpdate Dtt 1 m uPlus lamPlus) ≤
      constitutiveMisfit Dtt m uPlus lamPlus m' := by
  rw [constitutiveMisfit_eq_add_norm_sq Dtt m uPlus lamPlus m']
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- `fwiModelUpdate Dtt 1 m uPlus lamPlus` attains `IsLeast` of `constitutiveMisfit`. -/
theorem isLeast_constitutiveMisfit (Dtt : Matrix (X × T) (X × T) ℝ) (m : EuclideanSpace ℝ X)
    (uPlus lamPlus : EuclideanSpace ℝ (X × T)) :
    IsLeast (Set.range (constitutiveMisfit Dtt m uPlus lamPlus))
      (constitutiveMisfit Dtt m uPlus lamPlus (fwiModelUpdate Dtt 1 m uPlus lamPlus)) :=
  ⟨⟨fwiModelUpdate Dtt 1 m uPlus lamPlus, rfl⟩,
    by rintro _ ⟨m', rfl⟩; exact constitutiveMisfit_fwiModelUpdate_le Dtt m uPlus lamPlus m'⟩

/-- Under positive temporal illumination at every `x`, `scatteringSource Dtt uPlus η = 0 ↔ η = 0`.
-/
theorem scatteringSource_eq_zero_iff_of_pos_timeInner {Dtt : Matrix (X × T) (X × T) ℝ}
    {uPlus : EuclideanSpace ℝ (X × T)}
    (hpos : ∀ x : X, 0 < timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x)
    (η : EuclideanSpace ℝ X) : scatteringSource Dtt uPlus η = 0 ↔ η = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hη ↦ by rw [hη, scatteringSource_zero_right]⟩
  ext x
  obtain ⟨t, ht⟩ := (timeInner_self_pos_iff (Dtt.toEuclideanLin uPlus) x).mp (hpos x)
  have hxt : scatteringSource Dtt uPlus η (x, t) = 0 := by rw [h0, PiLp.zero_apply]
  rw [scatteringSource_apply, neg_eq_zero, mul_eq_zero] at hxt
  exact hxt.resolve_right ht

/-- **Unique global minimization of `constitutiveMisfit`** under positive temporal illumination. -/
theorem constitutiveMisfit_le_forall_iff_of_pos_timeInner {Dtt : Matrix (X × T) (X × T) ℝ}
    (m : EuclideanSpace ℝ X) {uPlus : EuclideanSpace ℝ (X × T)}
    (lamPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (hpos : ∀ x : X, 0 < timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x) :
    (∀ m', constitutiveMisfit Dtt m uPlus lamPlus mPlus ≤
        constitutiveMisfit Dtt m uPlus lamPlus m') ↔
      mPlus = fwiModelUpdate Dtt 1 m uPlus lamPlus := by
  set mHat := fwiModelUpdate Dtt 1 m uPlus lamPlus
  refine ⟨fun hle ↦ ?_, fun heq m' ↦ by
    rw [heq]; exact constitutiveMisfit_fwiModelUpdate_le Dtt m uPlus lamPlus m'⟩
  have hle_hat := hle mHat
  rw [constitutiveMisfit_eq_add_norm_sq Dtt m uPlus lamPlus mPlus] at hle_hat
  have hsq : ‖scatteringSource Dtt uPlus (mPlus - mHat)‖ ^ 2 ≤ 0 := by linarith
  have hnorm : scatteringSource Dtt uPlus (mPlus - mHat) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  exact sub_eq_zero.mp ((scatteringSource_eq_zero_iff_of_pos_timeInner hpos _).mp hnorm)

/-- Under positive temporal illumination, any exact constitutive solution
$\varphi(u^+, m^+ - m) = \lambda^+$ equals `fwiModelUpdate Dtt 1 m uPlus lamPlus`. -/
theorem eq_fwiModelUpdate_of_scatteringSource_eq {Dtt : Matrix (X × T) (X × T) ℝ}
    {m mPlus : EuclideanSpace ℝ X} {uPlus lamPlus : EuclideanSpace ℝ (X × T)}
    (hpos : ∀ x : X, 0 < timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x)
    (hconst : scatteringSource Dtt uPlus (mPlus - m) = lamPlus) :
    mPlus = fwiModelUpdate Dtt 1 m uPlus lamPlus := by
  rw [← hconst, fwiModelUpdate_one_scatteringSource Dtt m (mPlus - m) uPlus hpos, add_sub_cancel]

end ConstitutiveLeastSquares

/-! ### 3. Auxiliary Splitting, Split Gauss–Seidel & Single-Iteration Exact Convergence -/

section SplitGaussSeidel

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Auxiliary three-equation split Lippmann–Schwinger system with multiplier $\lambda^*$. -/
def IsSplitLippmannSystem (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mStar : EuclideanSpace ℝ X)
    (uStar lamStar : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 m).toEuclideanLin uStar = bStar + lamStar ∧
    (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamStar =
      fwiDataResidual Dtt L0 P bStar dStar m ∧ scatteringSource Dtt uStar (mStar - m) = lamStar

/-- Definitional unfolding of `IsSplitLippmannSystem`. -/
theorem isSplitLippmannSystem_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mStar : EuclideanSpace ℝ X)
    (uStar lamStar : EuclideanSpace ℝ (X × T)) :
    IsSplitLippmannSystem Dtt L0 P bStar dStar m mStar uStar lamStar ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uStar = bStar + lamStar ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamStar =
          fwiDataResidual Dtt L0 P bStar dStar m ∧
        scatteringSource Dtt uStar (mStar - m) = lamStar := by rfl

/-- Equivalence characterization of `IsSplitLippmannSystem`. -/
@[simp, grind =] theorem isSplitLippmannSystem_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar uStar lamStar : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mStar : EuclideanSpace ℝ X} :
    IsSplitLippmannSystem Dtt L0 P bStar dStar m mStar uStar lamStar ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uStar = bStar + lamStar ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamStar =
          fwiDataResidual Dtt L0 P bStar dStar m ∧
        scatteringSource Dtt uStar (mStar - m) = lamStar := by rfl

/-- Eliminating $\lambda^*$ from `IsSplitLippmannSystem` recovers `IsLippmannSchwingerPair`. -/
theorem exists_isSplitLippmannSystem_iff_isLippmannSchwingerPair (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m mStar : EuclideanSpace ℝ X) (uStar : EuclideanSpace ℝ (X × T)) :
    (∃ lamStar, IsSplitLippmannSystem Dtt L0 P bStar dStar m mStar uStar lamStar) ↔
      IsLippmannSchwingerPair Dtt L0 P bStar dStar m mStar uStar :=
  ⟨fun ⟨_, hu, hlam, hphi⟩ ↦ ⟨by rw [hphi, hu], by rw [hphi, hlam]⟩,
    fun ⟨hu, hdata⟩ ↦ ⟨scatteringSource Dtt uStar (mStar - m), hu, hdata, rfl⟩⟩

/-- When $A(m)$ is invertible, `(∃ lamStar, IsSplitLippmannSystem ...)` iff `IsFwiSolution`. -/
theorem exists_isSplitLippmannSystem_iff_isFwiSolution {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar uStar : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mStar : EuclideanSpace ℝ X}
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    (∃ lamStar, IsSplitLippmannSystem Dtt L0 P bStar dStar m mStar uStar lamStar) ↔
      IsFwiSolution Dtt L0 P bStar dStar mStar uStar :=
  (exists_isSplitLippmannSystem_iff_isLippmannSchwingerPair Dtt L0 P bStar dStar m mStar
    uStar).trans (isFwiSolution_iff_isLippmannSchwingerPair hA).symm

/-- One split Gauss–Seidel FWI step solving sequentially $S(A(m)) \lambda^+ = \delta d(m)$,
$A(m) u^+ = b^* + \lambda^+$, and $\varphi(u^+, m^+ - m) = \lambda^+$. -/
def IsSplitGaussSeidelStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) : Prop :=
  (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
      fwiDataResidual Dtt L0 P bStar dStar m ∧
    (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus ∧
    scatteringSource Dtt uPlus (mPlus - m) = lamPlus

/-- Definitional unfolding of `IsSplitGaussSeidelStep`. -/
theorem isSplitGaussSeidelStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    IsSplitGaussSeidelStep Dtt L0 P bStar dStar m lamPlus uPlus mPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus ∧
        scatteringSource Dtt uPlus (mPlus - m) = lamPlus := by rfl

/-- Equivalence characterization of `IsSplitGaussSeidelStep`. -/
@[simp, grind =] theorem isSplitGaussSeidelStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar lamPlus uPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mPlus : EuclideanSpace ℝ X} :
    IsSplitGaussSeidelStep Dtt L0 P bStar dStar m lamPlus uPlus mPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus ∧
        scatteringSource Dtt uPlus (mPlus - m) = lamPlus := by rfl

/-- **Lippmann–Schwinger model-update identity for `IsSplitGaussSeidelStep`**:
$\varphi(u^+, m^+ - m) = A(m) u^+ - b^*$ and $A(m^+) u^+ = b^*$. -/
theorem IsSplitGaussSeidelStep.scatteringSource_and_waveMatrix_eq
    {Dtt L0 : Matrix (X × T) (X × T) ℝ} {P : Matrix D (X × T) ℝ}
    {bStar lamPlus uPlus : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {m mPlus : EuclideanSpace ℝ X}
    (hstep : IsSplitGaussSeidelStep Dtt L0 P bStar dStar m lamPlus uPlus mPlus) :
    scatteringSource Dtt uPlus (mPlus - m) = (waveMatrix Dtt L0 m).toEuclideanLin uPlus - bStar ∧
      (waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus = bStar := by
  rcases hstep with ⟨_, hu, hphi⟩
  have h1 : scatteringSource Dtt uPlus (mPlus - m) =
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus - bStar := by rw [hphi, hu]; abel
  exact ⟨h1, by rw [waveMatrix_eq_iff_lippmannSchwinger Dtt L0 bStar m mPlus uPlus, h1]; abel⟩

/-- **Single-iteration exact recovery (Step 1 — multiplier)** when `S(A(m))` is injective. -/
theorem splitGaussSeidel_lamPlus_eq_true_source {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar uStar lamPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mStar : EuclideanSpace ℝ X}
    (hsol : IsFwiSolution Dtt L0 P bStar dStar mStar uStar) (hA : IsUnit (waveMatrix Dtt L0 m))
    (hinj : Function.Injective (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin)
    (hlam : (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
      fwiDataResidual Dtt L0 P bStar dStar m) :
    lamPlus = scatteringSource Dtt uStar (mStar - m) :=
  hinj (hlam.trans ((isFwiSolution_iff_isLippmannSchwingerPair hA).mp hsol).2.symm)

/-- **Single-iteration exact recovery (Step 2 — wavefield)** when `A(m)` is invertible and
`S(A(m))` is injective. -/
theorem splitGaussSeidel_uPlus_eq_true_wavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar uStar lamPlus uPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mStar : EuclideanSpace ℝ X}
    (hsol : IsFwiSolution Dtt L0 P bStar dStar mStar uStar) (hA : IsUnit (waveMatrix Dtt L0 m))
    (hinj : Function.Injective (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin)
    (hlam : (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
      fwiDataResidual Dtt L0 P bStar dStar m)
    (hu : (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus) : uPlus = uStar := by
  have hlam_eq := splitGaussSeidel_lamPlus_eq_true_source hsol hA hinj hlam
  have huStar := ((isFwiSolution_iff_isLippmannSchwingerPair hA).mp hsol).1
  exact toEuclideanLin_injective_of_isUnit hA (by rw [hu, hlam_eq, huStar])

/-- **Single-iteration exact convergence theorem for split Gauss–Seidel** under `IsUnit (A(m))`,
injectivity of `scatteringMatrix P (A(m))`, and positive temporal illumination of `uStar`. -/
theorem splitGaussSeidel_single_iteration_convergence {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar uStar lamPlus uPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mStar : EuclideanSpace ℝ X}
    (hsol : IsFwiSolution Dtt L0 P bStar dStar mStar uStar) (hA : IsUnit (waveMatrix Dtt L0 m))
    (hinj : Function.Injective (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin)
    (hpos : ∀ x : X, 0 < timeInner (Dtt.toEuclideanLin uStar) (Dtt.toEuclideanLin uStar) x)
    (hlam : (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
      fwiDataResidual Dtt L0 P bStar dStar m)
    (hu : (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus) :
    lamPlus = scatteringSource Dtt uStar (mStar - m) ∧ uPlus = uStar ∧
      fwiModelUpdate Dtt 1 m uPlus lamPlus = mStar ∧
      ∀ mPlus, IsSplitGaussSeidelStep Dtt L0 P bStar dStar m lamPlus uPlus mPlus →
        mPlus = mStar := by
  have hlam_eq := splitGaussSeidel_lamPlus_eq_true_source hsol hA hinj hlam
  have hu_eq := splitGaussSeidel_uPlus_eq_true_wavefield hsol hA hinj hlam hu
  have hLS : fwiModelUpdate Dtt 1 m uPlus lamPlus = mStar := by
    rw [hu_eq, hlam_eq, fwiModelUpdate_one_scatteringSource Dtt m (mStar - m) uStar hpos,
      add_sub_cancel]
  refine ⟨hlam_eq, hu_eq, hLS, fun mPlus hstep ↦ ?_⟩
  rw [eq_fwiModelUpdate_of_scatteringSource_eq (hu_eq ▸ hpos) hstep.2.2, hLS]

/-- **Square invertible-`S(m)` specialization of single-iteration exact convergence**. -/
theorem splitGaussSeidel_single_iteration_convergence_of_isUnit
    {Dtt L0 P : Matrix (X × T) (X × T) ℝ} {bStar dStar uStar : EuclideanSpace ℝ (X × T)}
    {lamPlus uPlus : EuclideanSpace ℝ (X × T)} {m mStar : EuclideanSpace ℝ X}
    (hsol : IsFwiSolution Dtt L0 P bStar dStar mStar uStar) (hA : IsUnit (waveMatrix Dtt L0 m))
    (hS : IsUnit (scatteringMatrix P (waveMatrix Dtt L0 m)))
    (hpos : ∀ x : X, 0 < timeInner (Dtt.toEuclideanLin uStar) (Dtt.toEuclideanLin uStar) x)
    (hlam : (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
      fwiDataResidual Dtt L0 P bStar dStar m)
    (hu : (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus) :
    lamPlus = scatteringSource Dtt uStar (mStar - m) ∧ uPlus = uStar ∧
      fwiModelUpdate Dtt 1 m uPlus lamPlus = mStar ∧
      ∀ mPlus, IsSplitGaussSeidelStep Dtt L0 P bStar dStar m lamPlus uPlus mPlus →
        mPlus = mStar :=
  splitGaussSeidel_single_iteration_convergence hsol hA (toEuclideanLin_injective_of_isUnit hS)
    hpos hlam hu

end SplitGaussSeidel

section DampedLSSplitGaussSeidel

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- **Tikhonov–Guttman identity for `scatteringMatrix`**. -/
theorem scatteringMatrix_tikhonovMatrix_eq (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (scatteringMatrix P A).tikhonovMatrix μ = A⁻¹ᵀ * Pᵀ * (dampedDataMatrix P A μ)⁻¹ ∧
      (scatteringMatrix P A).tikhonovMatrix μ =
        μ⁻¹ • (A⁻¹ᵀ * Pᵀ * (dataSchurMatrix P A μ)⁻¹) := by
  have hST : (scatteringMatrix P A)ᴴ = A⁻¹ᵀ * Pᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, scatteringMatrix_def, Matrix.transpose_mul]
  have hgram : scatteringMatrix P A * (scatteringMatrix P A)ᴴ + (RCLike.ofReal μ : ℝ) • 1 =
      dampedDataMatrix P A μ := by
    rw [RCLike.ofReal_real_eq_id, id_eq, hST, scatteringMatrix_def, dampedDataMatrix_def,
      add_comm]
    simp [Matrix.mul_assoc]
  have h1 : (scatteringMatrix P A).tikhonovMatrix μ = A⁻¹ᵀ * Pᵀ * (dampedDataMatrix P A μ)⁻¹ := by
    rw [Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv (scatteringMatrix P A) hμ, hgram, hST]
  refine ⟨h1, ?_⟩
  rw [h1, dataSchurMatrix_inv_eq_smul_dampedDataMatrix_inv P A hμ, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hμ.ne', one_smul]

/-- **Damped least-squares equivalence between split Gauss–Seidel and multiplier-oriented
penalty / WRI** under $\lambda^+ = \mu^{-1} v^+$ and step length $\alpha = \mu^{-1}$. -/
theorem dampedLS_splitGaussSeidel_eq_penaltyMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) {μ : ℝ} (hμ : 0 < μ) :
    let A := waveMatrix Dtt L0 m
    let S := scatteringMatrix P A
    let δd := fwiDataResidual Dtt L0 P bStar dStar m
    let vPlus := (A⁻¹ᵀ * Pᵀ * (dataSchurMatrix P A μ)⁻¹).toEuclideanLin δd
    let lamPlus := (S.tikhonovMatrix μ).toEuclideanLin δd
    let uPlus := A⁻¹.toEuclideanLin (bStar + lamPlus)
    IsLeast (Set.range (S.tikhonovObjective δd μ)) (S.tikhonovObjective δd μ lamPlus) ∧
      (∀ lam, S.tikhonovObjective δd μ lam = S.tikhonovObjective δd μ lamPlus ↔ lam = lamPlus) ∧
      lamPlus = μ⁻¹ • vPlus ∧ uPlus = A⁻¹.toEuclideanLin (bStar + μ⁻¹ • vPlus) ∧
      fwiModelUpdate Dtt 1 m uPlus lamPlus = fwiModelUpdate Dtt μ⁻¹ m uPlus vPlus := by
  intro A S δd vPlus lamPlus uPlus
  have hlam : lamPlus = μ⁻¹ • vPlus := by
    dsimp only [lamPlus, vPlus, S]
    rw [(scatteringMatrix_tikhonovMatrix_eq P A hμ).2, map_smul, LinearMap.smul_apply]
  refine ⟨Matrix.isLeast_tikhonovObjective S δd hμ,
    fun lam ↦ Matrix.tikhonovObjective_eq_iff S δd hμ lam, hlam,
    by dsimp only [uPlus]; rw [hlam], by rw [hlam, fwiModelUpdate_smul_multiplier, one_mul]⟩

/-- **Concrete causal 1D single-iteration split Gauss–Seidel recovery benchmark** on a 2-point
heterogeneous spatial grid (`mStar 0 ≠ mStar 1`, `m ≠ mStar`, `∀ x, 0 < m x ∧ 0 < mStar x`). -/
theorem exists_causal_single_iteration_splitGaussSeidel_recovery :
    ∃ (m mStar : EuclideanSpace ℝ (Fin 2))
      (bStar dStar uStar lamPlus uPlus : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      let Dtt := acousticTimeDeriv (Fin 2) (causalSecondDiff 2 1)
      let L0 := acousticSpaceLap (Matrix.dirichletLaplacian1D 2 1) (Fin 2)
      let P := receiverSamplingMatrix (T := Fin 2) (id : Fin 2 → Fin 2)
      mStar 0 ≠ mStar 1 ∧ m ≠ mStar ∧ (∀ x, 0 < m x ∧ 0 < mStar x) ∧
        scatteringSource Dtt uStar (mStar - m) ≠ 0 ∧
        IsFwiSolution Dtt L0 P bStar dStar mStar uStar ∧
        IsUnit (waveMatrix Dtt L0 m) ∧ IsUnit (scatteringMatrix P (waveMatrix Dtt L0 m)) ∧
        (∀ x : Fin 2, 0 < timeInner (Dtt.toEuclideanLin uStar) (Dtt.toEuclideanLin uStar) x) ∧
        IsSplitGaussSeidelStep Dtt L0 P bStar dStar m lamPlus uPlus
          (fwiModelUpdate Dtt 1 m uPlus lamPlus) ∧
        fwiModelUpdate Dtt 1 m uPlus lamPlus = mStar := by
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let mStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  let uStar : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun xt ↦ if xt.2 = 0 then 1 else 0
  let Dtt := acousticTimeDeriv (Fin 2) (causalSecondDiff 2 1)
  let L0 := acousticSpaceLap (Matrix.dirichletLaplacian1D 2 1) (Fin 2)
  let P := receiverSamplingMatrix (T := Fin 2) (id : Fin 2 → Fin 2)
  let bStar := (waveMatrix Dtt L0 mStar).toEuclideanLin uStar
  let dStar := P.toEuclideanLin uStar
  have hm_pos : ∀ x : Fin 2, 0 < m x ∧ 0 < mStar x := fun x ↦ by
    fin_cases x <;> norm_num [m, mStar]
  have hA : IsUnit (waveMatrix Dtt L0 m) := by
    have heq : waveMatrix Dtt L0 m = causalWaveMatrix 2 2 1 1 m := by
      rw [causalWaveMatrix_def, acousticWaveMatrix_def]
    rw [heq]; exact isUnit_causalWaveMatrix 2 2 zero_lt_one zero_lt_one fun x ↦ (hm_pos x).1.le
  have hP_one : P = 1 := by
    ext rt xt; dsimp only [P]; rw [receiverSamplingMatrix_apply, Matrix.one_apply]; simp [eq_comm]
  have hS : IsUnit (scatteringMatrix P (waveMatrix Dtt L0 m)) := by
    rw [scatteringMatrix_def, hP_one, Matrix.one_mul]; exact Matrix.isUnit_nonsing_inv_iff.mpr hA
  have hsol : IsFwiSolution Dtt L0 P bStar dStar mStar uStar := isFwiSolution_iff.mpr ⟨rfl, rfl⟩
  have hDval : ∀ x : Fin 2, Dtt.toEuclideanLin uStar (x, 0) = 1 := fun x ↦ by
    simp [Dtt, uStar, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hillum : ∀ x : Fin 2,
      0 < timeInner (Dtt.toEuclideanLin uStar) (Dtt.toEuclideanLin uStar) x := fun x ↦
    (timeInner_self_pos_iff _ x).mpr ⟨0, by rw [hDval x]; exact one_ne_zero⟩
  let lamPlus := scatteringSource Dtt uStar (mStar - m)
  have hLS := (isFwiSolution_iff_isLippmannSchwingerPair hA).mp hsol
  have hmUpd : fwiModelUpdate Dtt 1 m uStar lamPlus = mStar := by
    dsimp only [lamPlus]
    rw [fwiModelUpdate_one_scatteringSource Dtt m (mStar - m) uStar hillum, add_sub_cancel]
  have hphi_ne : scatteringSource Dtt uStar (mStar - m) ≠ 0 := fun h0 ↦ by
    have h00 : scatteringSource Dtt uStar (mStar - m) (0, 0) = 0 := by rw [h0, PiLp.zero_apply]
    rw [scatteringSource_apply, hDval 0] at h00; norm_num [m, mStar] at h00
  exact ⟨m, mStar, bStar, dStar, uStar, lamPlus, uStar, by norm_num [mStar],
    fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [m, mStar] at h0,
    hm_pos, hphi_ne, hsol, hA, hS, hillum, by rw [hmUpd]; exact ⟨hLS.2, hLS.1, rfl⟩, hmUpd⟩

end DampedLSSplitGaussSeidel

/-! ### 4. High-Order Multiscattering and Error-Variable Iterations -/

section PrevModel

variable {X : Type*}

/-- Shifted model history sequence $m_{-1}, m_0, m_1, \dots$ indexed by $\mathbb{N}$. -/
def prevModel (mPrev0 : EuclideanSpace ℝ X) (mSeq : ℕ → EuclideanSpace ℝ X) :
    ℕ → EuclideanSpace ℝ X
  | 0 => mPrev0
  | k + 1 => mSeq k

/-- Definitional unfolding of `prevModel`. -/
theorem prevModel_def (mPrev0 : EuclideanSpace ℝ X) (mSeq : ℕ → EuclideanSpace ℝ X) :
    prevModel mPrev0 mSeq = fun n ↦ match n with | 0 => mPrev0 | k + 1 => mSeq k := by rfl

/-- Initial value `prevModel mPrev0 mSeq 0 = mPrev0`. -/
@[simp, grind =] theorem prevModel_zero (mPrev0 : EuclideanSpace ℝ X)
    (mSeq : ℕ → EuclideanSpace ℝ X) : prevModel mPrev0 mSeq 0 = mPrev0 := by rfl

/-- Successor value `prevModel mPrev0 mSeq (k + 1) = mSeq k`. -/
@[simp, grind =] theorem prevModel_succ (mPrev0 : EuclideanSpace ℝ X)
    (mSeq : ℕ → EuclideanSpace ℝ X) (k : ℕ) : prevModel mPrev0 mSeq (k + 1) = mSeq k := by rfl

end PrevModel

section HighOrderAndErrorIterations

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- **Two-scale incident/scattered decomposition of `scatteringSource`**. -/
theorem scatteringSource_decomp (Dtt : Matrix (X × T) (X × T) ℝ)
    (u uStar : EuclideanSpace ℝ (X × T)) (m mStar : EuclideanSpace ℝ X) :
    scatteringSource Dtt uStar (mStar - m) =
      scatteringSource Dtt u (mStar - m) + scatteringSource Dtt (uStar - u) (mStar - m) := by
  rw [← scatteringSource_add_left, add_sub_cancel]

/-- Coupled two-scale Lippmann–Schwinger equations separating $\varphi(u, m^* - m)$ and
$\varphi(u^* - u, m^* - m)$. -/
def IsTwoScaleScatteringPair (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mStar : EuclideanSpace ℝ X)
    (u uStar : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 m).toEuclideanLin uStar =
      bStar + scatteringSource Dtt u (mStar - m) + scatteringSource Dtt (uStar - u) (mStar - m) ∧
    (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin (scatteringSource Dtt u (mStar - m)) +
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
        (scatteringSource Dtt (uStar - u) (mStar - m)) = fwiDataResidual Dtt L0 P bStar dStar m

/-- Definitional unfolding of `IsTwoScaleScatteringPair`. -/
theorem isTwoScaleScatteringPair_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mStar : EuclideanSpace ℝ X)
    (u uStar : EuclideanSpace ℝ (X × T)) :
    IsTwoScaleScatteringPair Dtt L0 P bStar dStar m mStar u uStar ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uStar = bStar + scatteringSource Dtt u (mStar - m) +
          scatteringSource Dtt (uStar - u) (mStar - m) ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
            (scatteringSource Dtt u (mStar - m)) +
          (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
            (scatteringSource Dtt (uStar - u) (mStar - m)) =
          fwiDataResidual Dtt L0 P bStar dStar m := by rfl

/-- Equivalence characterization of `IsTwoScaleScatteringPair`. -/
@[simp, grind =] theorem isTwoScaleScatteringPair_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar u uStar : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mStar : EuclideanSpace ℝ X} :
    IsTwoScaleScatteringPair Dtt L0 P bStar dStar m mStar u uStar ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uStar = bStar + scatteringSource Dtt u (mStar - m) +
          scatteringSource Dtt (uStar - u) (mStar - m) ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
            (scatteringSource Dtt u (mStar - m)) +
          (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
            (scatteringSource Dtt (uStar - u) (mStar - m)) =
          fwiDataResidual Dtt L0 P bStar dStar m := by rfl

/-- For every `u`, `IsTwoScaleScatteringPair` is equivalent to `IsLippmannSchwingerPair`. -/
theorem isTwoScaleScatteringPair_iff_isLippmannSchwingerPair (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m mStar : EuclideanSpace ℝ X) (u uStar : EuclideanSpace ℝ (X × T)) :
    IsTwoScaleScatteringPair Dtt L0 P bStar dStar m mStar u uStar ↔
      IsLippmannSchwingerPair Dtt L0 P bStar dStar m mStar uStar := by
  rw [isTwoScaleScatteringPair_iff, isLippmannSchwingerPair_iff,
    scatteringSource_decomp Dtt u uStar m mStar, map_add, add_assoc]

/-- When $A(m)$ is invertible, `IsTwoScaleScatteringPair` is equivalent to `IsFwiSolution`. -/
theorem isTwoScaleScatteringPair_iff_isFwiSolution {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar u uStar : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mStar : EuclideanSpace ℝ X}
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    IsTwoScaleScatteringPair Dtt L0 P bStar dStar m mStar u uStar ↔
      IsFwiSolution Dtt L0 P bStar dStar mStar uStar :=
  (isTwoScaleScatteringPair_iff_isLippmannSchwingerPair Dtt L0 P bStar dStar m mStar u
    uStar).trans (isFwiSolution_iff_isLippmannSchwingerPair hA).symm

/-- Perturbed multiplier split system with $\lambda^* - \lambda = \varphi(u^* - u, m^* - m)$. -/
def IsPerturbedSplitPair (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mStar : EuclideanSpace ℝ X)
    (u lam uStar lamStar : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 m).toEuclideanLin uStar =
      bStar + scatteringSource Dtt u (mStar - m) + lamStar - lam ∧
    (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin (scatteringSource Dtt u (mStar - m)) +
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin (lamStar - lam) =
      fwiDataResidual Dtt L0 P bStar dStar m ∧
    lamStar - lam = scatteringSource Dtt (uStar - u) (mStar - m)

/-- Definitional unfolding of `IsPerturbedSplitPair`. -/
theorem isPerturbedSplitPair_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mStar : EuclideanSpace ℝ X)
    (u lam uStar lamStar : EuclideanSpace ℝ (X × T)) :
    IsPerturbedSplitPair Dtt L0 P bStar dStar m mStar u lam uStar lamStar ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uStar =
          bStar + scatteringSource Dtt u (mStar - m) + lamStar - lam ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
            (scatteringSource Dtt u (mStar - m)) +
          (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin (lamStar - lam) =
          fwiDataResidual Dtt L0 P bStar dStar m ∧
        lamStar - lam = scatteringSource Dtt (uStar - u) (mStar - m) := by rfl

/-- Equivalence characterization of `IsPerturbedSplitPair`. -/
@[simp, grind =] theorem isPerturbedSplitPair_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar u lam uStar lamStar : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m mStar : EuclideanSpace ℝ X} :
    IsPerturbedSplitPair Dtt L0 P bStar dStar m mStar u lam uStar lamStar ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uStar =
          bStar + scatteringSource Dtt u (mStar - m) + lamStar - lam ∧
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
            (scatteringSource Dtt u (mStar - m)) +
          (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin (lamStar - lam) =
          fwiDataResidual Dtt L0 P bStar dStar m ∧
        lamStar - lam = scatteringSource Dtt (uStar - u) (mStar - m) := by rfl

/-- Eliminating $\lambda^*$ from `IsPerturbedSplitPair` recovers `IsTwoScaleScatteringPair`. -/
theorem exists_isPerturbedSplitPair_iff_isTwoScaleScatteringPair (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m mStar : EuclideanSpace ℝ X) (u lam uStar : EuclideanSpace ℝ (X × T)) :
    (∃ lamStar, IsPerturbedSplitPair Dtt L0 P bStar dStar m mStar u lam uStar lamStar) ↔
      IsTwoScaleScatteringPair Dtt L0 P bStar dStar m mStar u uStar :=
  ⟨fun ⟨_, hu, hdata, hdlam⟩ ↦ ⟨by rw [hu, add_sub_assoc, hdlam], by rw [← hdlam, hdata]⟩,
    fun ⟨hu, hdata⟩ ↦ ⟨lam + scatteringSource Dtt (uStar - u) (mStar - m), by rw [hu]; abel,
      by rw [add_sub_cancel_left, hdata], by abel⟩⟩

/-- Refined multiscattering three-step iteration estimating $\lambda^+ - \lambda$. -/
def IsRefinedScatteringStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (mPrev m : EuclideanSpace ℝ X)
    (u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) : Prop :=
  (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin (lamPlus - lam) =
      fwiDataResidual Dtt L0 P bStar dStar m -
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
          (scatteringSource Dtt u (m - mPrev)) ∧
    (waveMatrix Dtt L0 m).toEuclideanLin uPlus =
      bStar + scatteringSource Dtt u (m - mPrev) + lamPlus - lam ∧
    scatteringSource Dtt uPlus (mPlus - m) = lamPlus

/-- Definitional unfolding of `IsRefinedScatteringStep`. -/
theorem isRefinedScatteringStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (mPrev m : EuclideanSpace ℝ X)
    (u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    IsRefinedScatteringStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin (lamPlus - lam) =
          fwiDataResidual Dtt L0 P bStar dStar m -
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
              (scatteringSource Dtt u (m - mPrev)) ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus =
          bStar + scatteringSource Dtt u (m - mPrev) + lamPlus - lam ∧
        scatteringSource Dtt uPlus (mPlus - m) = lamPlus := by rfl

/-- Equivalence characterization of `IsRefinedScatteringStep`. -/
@[simp, grind =] theorem isRefinedScatteringStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {mPrev m mPlus : EuclideanSpace ℝ X} :
    IsRefinedScatteringStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin (lamPlus - lam) =
          fwiDataResidual Dtt L0 P bStar dStar m -
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
              (scatteringSource Dtt u (m - mPrev)) ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus =
          bStar + scatteringSource Dtt u (m - mPrev) + lamPlus - lam ∧
        scatteringSource Dtt uPlus (mPlus - m) = lamPlus := by rfl

/-- Rearranged three-step refined iteration adding $\lambda - \varphi(u, m - m^-)$ to data. -/
def IsRearrangedRefinedStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (mPrev m : EuclideanSpace ℝ X)
    (u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) : Prop :=
  (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
      fwiDataResidual Dtt L0 P bStar dStar m +
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
          (lam - scatteringSource Dtt u (m - mPrev)) ∧
    (waveMatrix Dtt L0 m).toEuclideanLin uPlus =
      bStar + lamPlus + scatteringSource Dtt u (m - mPrev) - lam ∧
    scatteringSource Dtt uPlus (mPlus - m) = lamPlus

/-- Definitional unfolding of `IsRearrangedRefinedStep`. -/
theorem isRearrangedRefinedStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (mPrev m : EuclideanSpace ℝ X)
    (u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    IsRearrangedRefinedStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m +
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
              (lam - scatteringSource Dtt u (m - mPrev)) ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus =
          bStar + lamPlus + scatteringSource Dtt u (m - mPrev) - lam ∧
        scatteringSource Dtt uPlus (mPlus - m) = lamPlus := by rfl

/-- Equivalence characterization of `IsRearrangedRefinedStep`. -/
@[simp, grind =] theorem isRearrangedRefinedStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {mPrev m mPlus : EuclideanSpace ℝ X} :
    IsRearrangedRefinedStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m +
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
              (lam - scatteringSource Dtt u (m - mPrev)) ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus =
          bStar + lamPlus + scatteringSource Dtt u (m - mPrev) - lam ∧
        scatteringSource Dtt uPlus (mPlus - m) = lamPlus := by rfl

/-- **Exact equivalence between `IsRefinedScatteringStep` and `IsRearrangedRefinedStep`**. -/
theorem isRefinedScatteringStep_iff_isRearrangedRefinedStep (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (mPrev m mPlus : EuclideanSpace ℝ X) (u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)) :
    IsRefinedScatteringStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus ↔
      IsRearrangedRefinedStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus := by
  rw [isRefinedScatteringStep_iff, isRearrangedRefinedStep_iff]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [map_sub, map_sub]
    exact ⟨fun h ↦ by rw [sub_eq_iff_eq_add.mp h]; abel, fun h ↦ by rw [h]; abel⟩
  · constructor <;> intro h <;> rw [h] <;> abel

/-- **Convergence residual theorem**: when `‖lamPlus - lam‖ = 0`, `IsRefinedScatteringStep`
enforces $S(A(m)) \varphi(u, m - m^-) = \delta d(m)$. -/
theorem refinedScatteringStep_dataResidual_of_norm_sub_eq_zero {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {mPrev m mPlus : EuclideanSpace ℝ X}
    (hstep : IsRefinedScatteringStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus)
    (hconv : ‖lamPlus - lam‖ = 0) :
    (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
      (scatteringSource Dtt u (m - mPrev)) = fwiDataResidual Dtt L0 P bStar dStar m := by
  have h1 := hstep.1; rw [norm_eq_zero.mp hconv, map_zero] at h1
  exact (sub_eq_zero.mp h1.symm).symm

/-- **Full fixed-point optimality of `IsRefinedScatteringStep`**: at `mPlus = m = mPrev`,
`uPlus = u`, `lamPlus = lam` with `IsUnit (A(m))`, `(m, u)` solves FWI and `lam = 0`. -/
theorem isFwiSolution_of_refinedScatteringStep_fixedPoint {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar u lam : EuclideanSpace ℝ (X × T)}
    {dStar : EuclideanSpace ℝ D} {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m))
    (hfp : IsRefinedScatteringStep Dtt L0 P bStar dStar m m u lam lam u m) :
    IsFwiSolution Dtt L0 P bStar dStar m u ∧ lam = 0 := by
  have hres := refinedScatteringStep_dataResidual_of_norm_sub_eq_zero hfp (by simp)
  rw [scatteringSource_sub_self, map_zero, fwiDataResidual_def] at hres
  have hd : dStar = (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin bStar :=
    sub_eq_zero.mp hres.symm
  have hu : (waveMatrix Dtt L0 m).toEuclideanLin u = bStar := by
    have h2 := hfp.2.1; rw [scatteringSource_sub_self] at h2; rw [h2]; abel
  have hP : P.toEuclideanLin u = dStar := by
    rw [hd, ← hu, scatteringMatrix_toEuclideanLin_apply_of_isUnit P hA u]
  have hlam : lam = 0 := by have h3 := hfp.2.2; rw [scatteringSource_sub_self] at h3; exact h3.symm
  exact ⟨isFwiSolution_iff.mpr ⟨hu, hP⟩, hlam⟩

/-- Scattering-source approximation error variable $\varepsilon = \lambda - \varphi(u, m - m^-)$.
-/
noncomputable def scatteringSourceError (Dtt : Matrix (X × T) (X × T) ℝ)
    (mPrev m : EuclideanSpace ℝ X) (u lam : EuclideanSpace ℝ (X × T)) :
    EuclideanSpace ℝ (X × T) := lam - scatteringSource Dtt u (m - mPrev)

/-- Definitional unfolding of `scatteringSourceError`. -/
theorem scatteringSourceError_def (Dtt : Matrix (X × T) (X × T) ℝ)
    (mPrev m : EuclideanSpace ℝ X) (u lam : EuclideanSpace ℝ (X × T)) :
    scatteringSourceError Dtt mPrev m u lam = lam - scatteringSource Dtt u (m - mPrev) := by rfl

/-- Space–time coordinate formula for `scatteringSourceError`. -/
@[simp, grind =] theorem scatteringSourceError_apply (Dtt : Matrix (X × T) (X × T) ℝ)
    (mPrev m : EuclideanSpace ℝ X) (u lam : EuclideanSpace ℝ (X × T)) (xt : X × T) :
    scatteringSourceError Dtt mPrev m u lam xt =
      lam xt + (m xt.1 - mPrev xt.1) * Dtt.toEuclideanLin u xt := by
  rw [scatteringSourceError_def, PiLp.sub_apply, scatteringSource_apply, PiLp.sub_apply,
    sub_neg_eq_add]

/-- **Model-independent algebraic error-update identity**: whenever $A(m) u^+ = b^* + \lambda^+ -
\varepsilon$, every `mPlus` satisfies
$\lambda^+ - \varphi(u^+, m^+ - m) = \varepsilon + A(m^+) u^+ - b^*$. -/
theorem scatteringSourceError_next_eq {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {bStar : EuclideanSpace ℝ (X × T)} {m : EuclideanSpace ℝ X}
    {eps lamPlus uPlus : EuclideanSpace ℝ (X × T)}
    (hu : (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus - eps)
    (mPlus : EuclideanSpace ℝ X) :
    lamPlus - scatteringSource Dtt uPlus (mPlus - m) =
      eps + (waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar := by
  rw [waveMatrix_apply_eq_sub_scatteringSource Dtt L0 m mPlus uPlus, hu]; abel

/-- Four-step error-variable FWI iteration with exact constitutive equation. -/
def IsErrorRefinedStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (eps lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (epsPlus : EuclideanSpace ℝ (X × T)) : Prop :=
  (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
      fwiDataResidual Dtt L0 P bStar dStar m +
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin eps ∧
    (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus - eps ∧
    scatteringSource Dtt uPlus (mPlus - m) = lamPlus ∧
    epsPlus = eps + (waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar

/-- Definitional unfolding of `IsErrorRefinedStep`. -/
theorem isErrorRefinedStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (eps lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (epsPlus : EuclideanSpace ℝ (X × T)) :
    IsErrorRefinedStep Dtt L0 P bStar dStar m eps lamPlus uPlus mPlus epsPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m +
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin eps ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus - eps ∧
        scatteringSource Dtt uPlus (mPlus - m) = lamPlus ∧
        epsPlus = eps + (waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar := by rfl

/-- Equivalence characterization of `IsErrorRefinedStep`. -/
@[simp, grind =] theorem isErrorRefinedStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {m mPlus : EuclideanSpace ℝ X} {eps lamPlus uPlus epsPlus : EuclideanSpace ℝ (X × T)} :
    IsErrorRefinedStep Dtt L0 P bStar dStar m eps lamPlus uPlus mPlus epsPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m +
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin eps ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus - eps ∧
        scatteringSource Dtt uPlus (mPlus - m) = lamPlus ∧
        epsPlus = eps + (waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar := by rfl

/-- Rearranged three-step refined iteration with least-squares constitutive update. -/
def IsRearrangedRefinedLSStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (mPrev m : EuclideanSpace ℝ X)
    (u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) : Prop :=
  (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
      fwiDataResidual Dtt L0 P bStar dStar m +
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
          (lam - scatteringSource Dtt u (m - mPrev)) ∧
    (waveMatrix Dtt L0 m).toEuclideanLin uPlus =
      bStar + lamPlus + scatteringSource Dtt u (m - mPrev) - lam ∧
    mPlus = fwiModelUpdate Dtt 1 m uPlus lamPlus

/-- Definitional unfolding of `IsRearrangedRefinedLSStep`. -/
theorem isRearrangedRefinedLSStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (mPrev m : EuclideanSpace ℝ X)
    (u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    IsRearrangedRefinedLSStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m +
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
              (lam - scatteringSource Dtt u (m - mPrev)) ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus =
          bStar + lamPlus + scatteringSource Dtt u (m - mPrev) - lam ∧
        mPlus = fwiModelUpdate Dtt 1 m uPlus lamPlus := by rfl

/-- Equivalence characterization of `IsRearrangedRefinedLSStep`. -/
@[simp, grind =] theorem isRearrangedRefinedLSStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {mPrev m mPlus : EuclideanSpace ℝ X} {u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)} :
    IsRearrangedRefinedLSStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m +
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
              (lam - scatteringSource Dtt u (m - mPrev)) ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus =
          bStar + lamPlus + scatteringSource Dtt u (m - mPrev) - lam ∧
        mPlus = fwiModelUpdate Dtt 1 m uPlus lamPlus := by rfl

/-- Four-step error-variable FWI iteration with least-squares constitutive update. -/
def IsErrorRefinedLSStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (eps lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (epsPlus : EuclideanSpace ℝ (X × T)) : Prop :=
  (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
      fwiDataResidual Dtt L0 P bStar dStar m +
        (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin eps ∧
    (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus - eps ∧
    mPlus = fwiModelUpdate Dtt 1 m uPlus lamPlus ∧
    epsPlus = eps + (waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar

/-- Definitional unfolding of `IsErrorRefinedLSStep`. -/
theorem isErrorRefinedLSStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (eps lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (epsPlus : EuclideanSpace ℝ (X × T)) :
    IsErrorRefinedLSStep Dtt L0 P bStar dStar m eps lamPlus uPlus mPlus epsPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m +
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin eps ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus - eps ∧
        mPlus = fwiModelUpdate Dtt 1 m uPlus lamPlus ∧
        epsPlus = eps + (waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar := by rfl

/-- Equivalence characterization of `IsErrorRefinedLSStep`. -/
@[simp, grind =] theorem isErrorRefinedLSStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {m mPlus : EuclideanSpace ℝ X} {eps lamPlus uPlus epsPlus : EuclideanSpace ℝ (X × T)} :
    IsErrorRefinedLSStep Dtt L0 P bStar dStar m eps lamPlus uPlus mPlus epsPlus ↔
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m +
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin eps ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus - eps ∧
        mPlus = fwiModelUpdate Dtt 1 m uPlus lamPlus ∧
        epsPlus = eps + (waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar := by rfl

/-- **Zero-error (`eps = 0`) reduction to `IsSplitGaussSeidelStep`**. -/
theorem isErrorRefinedStep_zero_iff_isSplitGaussSeidelStep
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m mPlus : EuclideanSpace ℝ X)
    (lamPlus uPlus epsPlus : EuclideanSpace ℝ (X × T)) :
    (((scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
        fwiDataResidual Dtt L0 P bStar dStar m +
          (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin 0 ∧
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus - 0 ∧
      scatteringSource Dtt uPlus (mPlus - m) = lamPlus) ↔
        IsSplitGaussSeidelStep Dtt L0 P bStar dStar m lamPlus uPlus mPlus) ∧
      (IsErrorRefinedStep Dtt L0 P bStar dStar m 0 lamPlus uPlus mPlus epsPlus ↔
        IsSplitGaussSeidelStep Dtt L0 P bStar dStar m lamPlus uPlus mPlus ∧ epsPlus = 0) := by
  refine ⟨by rw [map_zero, add_zero, sub_zero, isSplitGaussSeidelStep_iff], ?_⟩
  rw [isErrorRefinedStep_iff, isSplitGaussSeidelStep_iff, map_zero, add_zero, sub_zero]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun ⟨⟨h1, h2, h3⟩, heps⟩ ↦ ?_⟩
  · have herr := scatteringSourceError_next_eq (eps := 0) (by rw [h2, sub_zero]) mPlus
    rw [h3, sub_self] at herr; exact ⟨⟨h1, h2, h3⟩, h4.trans herr.symm⟩
  · have herr := scatteringSourceError_next_eq (eps := 0) (by rw [h2, sub_zero]) mPlus
    rw [h3, sub_self] at herr; exact ⟨h1, h2, h3, heps.trans herr⟩

private lemma rearranged_iff_error_gen (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (C : EuclideanSpace ℝ X → EuclideanSpace ℝ (X × T) → EuclideanSpace ℝ (X × T) →
      EuclideanSpace ℝ X → Prop)
    (mPrev m mPlus : EuclideanSpace ℝ X) (u lam lamPlus uPlus epsPlus : EuclideanSpace ℝ (X × T)) :
    let eps := scatteringSourceError Dtt mPrev m u lam
    (((scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m +
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin
              (lam - scatteringSource Dtt u (m - mPrev)) ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus =
          bStar + lamPlus + scatteringSource Dtt u (m - mPrev) - lam ∧
        C m uPlus lamPlus mPlus) ∧
      epsPlus = scatteringSourceError Dtt m mPlus uPlus lamPlus) ↔
      ((scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin lamPlus =
          fwiDataResidual Dtt L0 P bStar dStar m +
            (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin eps ∧
        (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar + lamPlus - eps ∧
        C m uPlus lamPlus mPlus ∧
        epsPlus = eps + (waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar) := by
  intro eps
  have heps : eps = lam - scatteringSource Dtt u (m - mPrev) :=
    scatteringSourceError_def Dtt mPrev m u lam
  have hwave : bStar + lamPlus + scatteringSource Dtt u (m - mPrev) - lam =
      bStar + lamPlus - eps := by rw [heps]; abel
  rw [← heps, hwave, scatteringSourceError_def]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4.trans (scatteringSourceError_next_eq h2 mPlus)⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4.trans (scatteringSourceError_next_eq h2 mPlus).symm⟩⟩

/-- **Single-step equivalence between `IsRearrangedRefinedStep` and `IsErrorRefinedStep`**. -/
theorem isRearrangedRefinedStep_iff_isErrorRefinedStep
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (mPrev m : EuclideanSpace ℝ X)
    (u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (epsPlus : EuclideanSpace ℝ (X × T)) :
    let eps := scatteringSourceError Dtt mPrev m u lam
    (IsRearrangedRefinedStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus ∧
        epsPlus = scatteringSourceError Dtt m mPlus uPlus lamPlus) ↔
      IsErrorRefinedStep Dtt L0 P bStar dStar m eps lamPlus uPlus mPlus epsPlus :=
  rearranged_iff_error_gen Dtt L0 P bStar dStar
    (fun m uPlus lamPlus mPlus ↦ scatteringSource Dtt uPlus (mPlus - m) = lamPlus)
    mPrev m mPlus u lam lamPlus uPlus epsPlus

/-- **Single-step equivalence between `IsRearrangedRefinedLSStep` and `IsErrorRefinedLSStep`**. -/
theorem isRearrangedRefinedLSStep_iff_isErrorRefinedLSStep
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (mPrev m : EuclideanSpace ℝ X)
    (u lam lamPlus uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (epsPlus : EuclideanSpace ℝ (X × T)) :
    let eps := scatteringSourceError Dtt mPrev m u lam
    (IsRearrangedRefinedLSStep Dtt L0 P bStar dStar mPrev m u lam lamPlus uPlus mPlus ∧
        epsPlus = scatteringSourceError Dtt m mPlus uPlus lamPlus) ↔
      IsErrorRefinedLSStep Dtt L0 P bStar dStar m eps lamPlus uPlus mPlus epsPlus :=
  rearranged_iff_error_gen Dtt L0 P bStar dStar
    (fun m uPlus lamPlus mPlus ↦ mPlus = fwiModelUpdate Dtt 1 m uPlus lamPlus)
    mPrev m mPlus u lam lamPlus uPlus epsPlus

private lemma error_traj_iff_rearranged_traj_gen {Dtt : Matrix (X × T) (X × T) ℝ}
    {R : EuclideanSpace ℝ X → EuclideanSpace ℝ X → EuclideanSpace ℝ (X × T) →
      EuclideanSpace ℝ (X × T) → EuclideanSpace ℝ (X × T) → EuclideanSpace ℝ (X × T) →
      EuclideanSpace ℝ X → Prop}
    {E : EuclideanSpace ℝ X → EuclideanSpace ℝ (X × T) → EuclideanSpace ℝ (X × T) →
      EuclideanSpace ℝ (X × T) → EuclideanSpace ℝ X → EuclideanSpace ℝ (X × T) → Prop}
    (hstep : ∀ mPrev m u lam lamPlus uPlus mPlus epsPlus,
      (R mPrev m u lam lamPlus uPlus mPlus ∧
          epsPlus = scatteringSourceError Dtt m mPlus uPlus lamPlus) ↔
        E m (scatteringSourceError Dtt mPrev m u lam) lamPlus uPlus mPlus epsPlus)
    {mPrev0 : EuclideanSpace ℝ X} {mSeq : ℕ → EuclideanSpace ℝ X}
    {uSeq lamSeq epsSeq : ℕ → EuclideanSpace ℝ (X × T)}
    (heps0 : epsSeq 0 = scatteringSourceError Dtt mPrev0 (mSeq 0) (uSeq 0) (lamSeq 0)) :
    (∀ k, E (mSeq k) (epsSeq k) (lamSeq (k + 1)) (uSeq (k + 1)) (mSeq (k + 1)) (epsSeq (k + 1))) ↔
      (∀ k, R (prevModel mPrev0 mSeq k) (mSeq k) (uSeq k) (lamSeq k)
          (lamSeq (k + 1)) (uSeq (k + 1)) (mSeq (k + 1))) ∧
        ∀ k, epsSeq k = scatteringSourceError Dtt
          (prevModel mPrev0 mSeq k) (mSeq k) (uSeq k) (lamSeq k) := by
  refine ⟨fun htraj ↦ ?_, fun ⟨hrearr, hall⟩ k ↦ ?_⟩
  · have hall : ∀ k, epsSeq k = scatteringSourceError Dtt
        (prevModel mPrev0 mSeq k) (mSeq k) (uSeq k) (lamSeq k) := fun k ↦ by
      induction k with
      | zero => exact heps0
      | succ k ih => have hk := htraj k; rw [ih] at hk; exact ((hstep _ _ _ _ _ _ _ _).mpr hk).2
    exact ⟨fun k ↦ by
      have hk := htraj k; rw [hall k] at hk; exact ((hstep _ _ _ _ _ _ _ _).mpr hk).1, hall⟩
  · rw [hall k]; exact (hstep _ _ _ _ _ _ _ _).mp ⟨hrearr k, hall (k + 1)⟩

/-- **Full $\mathbb{N}$-trajectory equivalence between `IsErrorRefinedStep` and
`IsRearrangedRefinedStep`**. -/
theorem isErrorRefinedTrajectory_iff_isRearrangedRefinedTrajectory
    {Dtt L0 : Matrix (X × T) (X × T) ℝ} {P : Matrix D (X × T) ℝ}
    {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D} {mPrev0 : EuclideanSpace ℝ X}
    {mSeq : ℕ → EuclideanSpace ℝ X} {uSeq lamSeq epsSeq : ℕ → EuclideanSpace ℝ (X × T)}
    (heps0 : epsSeq 0 = scatteringSourceError Dtt mPrev0 (mSeq 0) (uSeq 0) (lamSeq 0)) :
    (∀ k, IsErrorRefinedStep Dtt L0 P bStar dStar
        (mSeq k) (epsSeq k) (lamSeq (k + 1)) (uSeq (k + 1)) (mSeq (k + 1)) (epsSeq (k + 1))) ↔
      (∀ k, IsRearrangedRefinedStep Dtt L0 P bStar dStar (prevModel mPrev0 mSeq k) (mSeq k)
          (uSeq k) (lamSeq k) (lamSeq (k + 1)) (uSeq (k + 1)) (mSeq (k + 1))) ∧
        ∀ k, epsSeq k = scatteringSourceError Dtt
          (prevModel mPrev0 mSeq k) (mSeq k) (uSeq k) (lamSeq k) :=
  error_traj_iff_rearranged_traj_gen
    (isRearrangedRefinedStep_iff_isErrorRefinedStep Dtt L0 P bStar dStar) heps0

/-- **Full $\mathbb{N}$-trajectory equivalence between `IsErrorRefinedLSStep` and
`IsRearrangedRefinedLSStep`**. -/
theorem isErrorRefinedLSTrajectory_iff_isRearrangedRefinedLSTrajectory
    {Dtt L0 : Matrix (X × T) (X × T) ℝ} {P : Matrix D (X × T) ℝ}
    {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D} {mPrev0 : EuclideanSpace ℝ X}
    {mSeq : ℕ → EuclideanSpace ℝ X} {uSeq lamSeq epsSeq : ℕ → EuclideanSpace ℝ (X × T)}
    (heps0 : epsSeq 0 = scatteringSourceError Dtt mPrev0 (mSeq 0) (uSeq 0) (lamSeq 0)) :
    (∀ k, IsErrorRefinedLSStep Dtt L0 P bStar dStar
        (mSeq k) (epsSeq k) (lamSeq (k + 1)) (uSeq (k + 1)) (mSeq (k + 1)) (epsSeq (k + 1))) ↔
      (∀ k, IsRearrangedRefinedLSStep Dtt L0 P bStar dStar (prevModel mPrev0 mSeq k) (mSeq k)
          (uSeq k) (lamSeq k) (lamSeq (k + 1)) (uSeq (k + 1)) (mSeq (k + 1))) ∧
        ∀ k, epsSeq k = scatteringSourceError Dtt
          (prevModel mPrev0 mSeq k) (mSeq k) (uSeq k) (lamSeq k) :=
  error_traj_iff_rearranged_traj_gen
    (isRearrangedRefinedLSStep_iff_isErrorRefinedLSStep Dtt L0 P bStar dStar) heps0

end HighOrderAndErrorIterations

section DampedLSErrorIteration

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- **Damped least-squares equivalence between the four-step error iteration and the
multiplier-oriented augmented Lagrangian iteration** under $\lambda^+ = \mu^{-1} v^+$,
$\varepsilon = \mu^{-1} w$, $\varepsilon^+ = \mu^{-1} w^+$, and $\alpha = \mu^{-1}$. -/
theorem dampedLS_errorRefined_eq_augmentedLagrangian (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) {μ : ℝ} (hμ : 0 < μ) :
    let A := waveMatrix Dtt L0 m
    let S := scatteringMatrix P A
    let eps := μ⁻¹ • w
    let rhs := fwiDataResidual Dtt L0 P bStar dStar m + S.toEuclideanLin eps
    let vPlus := (A⁻¹ᵀ * Pᵀ * (dataSchurMatrix P A μ)⁻¹).toEuclideanLin
      (dStar - (P * A⁻¹).toEuclideanLin bStar + μ⁻¹ • (P * A⁻¹).toEuclideanLin w)
    let lamPlus := (S.tikhonovMatrix μ).toEuclideanLin rhs
    let uPlus := A⁻¹.toEuclideanLin (bStar + lamPlus - eps)
    let mPlus := fwiModelUpdate Dtt 1 m uPlus lamPlus
    let epsPlus := eps + (waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar
    let wPlus := w + μ • ((waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar)
    IsLeast (Set.range (S.tikhonovObjective rhs μ)) (S.tikhonovObjective rhs μ lamPlus) ∧
      (∀ lam, S.tikhonovObjective rhs μ lam = S.tikhonovObjective rhs μ lamPlus ↔ lam = lamPlus) ∧
      lamPlus = μ⁻¹ • vPlus ∧ uPlus = A⁻¹.toEuclideanLin (bStar + μ⁻¹ • vPlus - μ⁻¹ • w) ∧
      mPlus = fwiModelUpdate Dtt μ⁻¹ m uPlus vPlus ∧ epsPlus = μ⁻¹ • wPlus := by
  intro A S eps rhs vPlus lamPlus uPlus mPlus epsPlus wPlus
  have hrhs : rhs =
      dStar - (P * A⁻¹).toEuclideanLin bStar + μ⁻¹ • (P * A⁻¹).toEuclideanLin w := by
    dsimp only [rhs, S, eps]; rw [fwiDataResidual_def, scatteringMatrix_def, map_smul]
  have hlam : lamPlus = μ⁻¹ • vPlus := by
    dsimp only [lamPlus, vPlus, S]
    rw [hrhs, (scatteringMatrix_tikhonovMatrix_eq P A hμ).2, map_smul, LinearMap.smul_apply]
  have hepsPlus : epsPlus = μ⁻¹ • wPlus := by
    dsimp only [epsPlus, wPlus, eps]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, add_sub_assoc]
  refine ⟨Matrix.isLeast_tikhonovObjective S rhs hμ,
    fun lam ↦ Matrix.tikhonovObjective_eq_iff S rhs hμ lam, hlam,
    by dsimp only [uPlus, eps]; rw [hlam],
    by dsimp only [mPlus]; rw [hlam, fwiModelUpdate_smul_multiplier, one_mul], hepsPlus⟩

end DampedLSErrorIteration

end Papers.arxiv_2311_11010
