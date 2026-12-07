module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v2), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel

/-!
# Scalar Optimal Recovery, Riesz Covariance Operators, and Representer Formulas

This module formalizes the Riesz covariance operator duality pairing, dual Gram matrices,
unconditional orthogonal projection decomposition, and scalar reproducing kernel Hilbert space
(RKHS) optimal recovery representer theorems from `Notations*` and Section 2.1 of
Guo, Mou, Yang, and Zhou, "Decoding Mean Field Games from Population and Environment
Observations By Gaussian Processes" (`arXiv:2312.06625v2`), under standard Lean axioms.

## Main declarations

* `dualRep`, `dualRepLIE`, `dualRep_symm`, `dualRep_pos`, `norm_sq_eq_toDual_apply`:
  covariance operator `\mathcal{K}_{\mathcal{U}} : \mathcal{U}^* \to \mathcal{U}`, symmetry,
  strict positivity, and quadratic norm representation
  `\|u\|^2 = [\mathcal{K}_{\mathcal{U}}^{-1} u, u]`.
* `dualEval`, `dualKerVec`, `dualGram`, `posDef_dualGram_iff_linearIndependent`:
  simultaneous evaluation `[\boldsymbol{\phi}, u]`, kernel-functional vector
  `K(x, \boldsymbol{\phi})`, Gram matrix `K(\boldsymbol{\phi}, \boldsymbol{\phi})`, and
  positive-definiteness equivalence.
* `dualSubspace`, `dualEval_starProjection`, `existsUnique_minimizer_dualSubspace`:
  unconditional finite-dimensional orthogonal projection decomposition and minimal-norm existence.
* `dualInterpolant`, `dualInterpolant_apply`, `dualInterpolant_eval`,
  `dualInterpolant_eq_starProjection`, `norm_dualInterpolant_sq`, `existsUnique_optimalRecovery`,
  `existsUnique_optimalRecovery_of_linearIndependent`:
  representer formula `K(x, \boldsymbol{\phi}) K(\boldsymbol{\phi}, \boldsymbol{\phi})^{-1}`
  `\boldsymbol{y}`, norm identity, and specialization to pointwise RKHS interpolation.

## Source correspondence

* `Notations*` (`arXiv:2312.06625v2`): covariance operator `\mathcal{K}_{\mathcal{U}}`,
  quadratic norm `\|u\|_{\mathcal{U}}^2 = [\mathcal{K}_{\mathcal{U}}^{-1} u, u]`, and pairing
  `[\boldsymbol{\phi}, u]`.
* Subsection `\ref{sub:GPR:DM}` (`\eqref{gprorp}`, `\eqref{goprs}`): `dualKerVec`, `dualGram`,
  `dualSubspace`, `dualInterpolant`, `existsUnique_optimalRecovery`, `dualInterpolant_eval`.

## Formalization Notes

None.
-/

public section

noncomputable section

open InnerProductSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2312_06625

private lemma scalar_kernel_one_symm {X U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [RKHS ℝ U X ℝ] (x y : X) :
    RKHS.kernel U x y 1 = RKHS.kernel U y x 1 := by
  have h1 : RKHS.kernel U x y 1 = ⟪RKHS.scalarKer U x, RKHS.scalarKer U y⟫_ℝ := by
    rw [RKHS.inner_scalarKer_left, RKHS.scalarKer_apply]
  have h2 : RKHS.kernel U y x 1 = ⟪RKHS.scalarKer U y, RKHS.scalarKer U x⟫_ℝ := by
    rw [RKHS.inner_scalarKer_left, RKHS.scalarKer_apply]
  rw [h1, h2, real_inner_comm]

/-! ### 1. Duality Pairing, Riesz Representation, and Dual Gram Matrices -/

section DualRep

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The Riesz representer `\mathcal{K}_{\mathcal{U}}\phi` in `U` of a continuous linear
functional `\phi : U →L[ℝ] ℝ`. -/
def dualRep (φ : U →L[ℝ] ℝ) : U :=
  (InnerProductSpace.toDual ℝ U).symm φ

/-- Definitional equation for `dualRep`. -/
theorem dualRep_def (φ : U →L[ℝ] ℝ) :
    dualRep U φ = (InnerProductSpace.toDual ℝ U).symm φ := by rfl

variable {U}

@[simp, grind =]
theorem inner_dualRep_left (φ : U →L[ℝ] ℝ) (u : U) : ⟪dualRep U φ, u⟫_ℝ = φ u := by
  rw [dualRep_def, InnerProductSpace.toDual_symm_apply]

@[simp, grind =]
theorem inner_dualRep_right (u : U) (φ : U →L[ℝ] ℝ) : ⟪u, dualRep U φ⟫_ℝ = φ u := by
  rw [real_inner_comm, inner_dualRep_left]

@[simp]
theorem dualRep_toDual (u : U) : dualRep U (InnerProductSpace.toDual ℝ U u) = u := by
  rw [dualRep_def, LinearIsometryEquiv.symm_apply_apply]

@[simp]
theorem toDual_dualRep (φ : U →L[ℝ] ℝ) : InnerProductSpace.toDual ℝ U (dualRep U φ) = φ := by
  rw [dualRep_def, LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem dualRep_zero : dualRep U (0 : U →L[ℝ] ℝ) = 0 := by
  refine ext_inner_right ℝ fun u ↦ ?_
  simp

@[simp]
theorem dualRep_add (φ ψ : U →L[ℝ] ℝ) : dualRep U (φ + ψ) = dualRep U φ + dualRep U ψ := by
  refine ext_inner_right ℝ fun u ↦ ?_
  simp [inner_add_left]

@[simp]
theorem dualRep_neg (φ : U →L[ℝ] ℝ) : dualRep U (-φ) = -dualRep U φ := by
  refine ext_inner_right ℝ fun u ↦ ?_
  simp

@[simp]
theorem dualRep_sub (φ ψ : U →L[ℝ] ℝ) : dualRep U (φ - ψ) = dualRep U φ - dualRep U ψ := by
  refine ext_inner_right ℝ fun u ↦ ?_
  simp [inner_sub_left]

@[simp]
theorem dualRep_smul (c : ℝ) (φ : U →L[ℝ] ℝ) : dualRep U (c • φ) = c • dualRep U φ := by
  refine ext_inner_right ℝ fun u ↦ ?_
  simp [real_inner_smul_left]

@[simp]
theorem norm_dualRep (φ : U →L[ℝ] ℝ) : ‖dualRep U φ‖ = ‖φ‖ := by
  rw [dualRep_def, LinearIsometryEquiv.norm_map]

/-- Symmetry of the covariance pairing `\phi(\mathcal{K}_{\mathcal{U}}\psi)`. -/
theorem dualRep_symm (φ ψ : U →L[ℝ] ℝ) : φ (dualRep U ψ) = ψ (dualRep U φ) := by
  rw [← inner_dualRep_left, ← inner_dualRep_left, real_inner_comm]

/-- Positivity of the covariance pairing `\phi(\mathcal{K}_{\mathcal{U}}\phi)` for nonzero
`\phi`. -/
theorem dualRep_pos {φ : U →L[ℝ] ℝ} (hφ : φ ≠ 0) : 0 < φ (dualRep U φ) := by
  rw [← inner_dualRep_left, real_inner_self_eq_norm_sq, norm_dualRep]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hφ)

/-- Injectivity of `dualRep U`. -/
theorem dualRep_injective : Function.Injective (dualRep U) := by
  intro φ ψ h
  simpa using congrArg (InnerProductSpace.toDual ℝ U) h

@[simp]
theorem dualRep_eq_zero_iff {φ : U →L[ℝ] ℝ} : dualRep U φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ dualRep_injective (h.trans dualRep_zero.symm), fun h ↦ h ▸ dualRep_zero⟩

end DualRep

section DualRepLIE

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- `dualRep U` as a real linear isometry equivalence `(U →L[ℝ] ℝ) ≃ₗᵢ[ℝ] U`. -/
def dualRepLIE : (U →L[ℝ] ℝ) ≃ₗᵢ[ℝ] U where
  toFun := dualRep U
  invFun := InnerProductSpace.toDual ℝ U
  left_inv := toDual_dualRep
  right_inv := dualRep_toDual
  map_add' := dualRep_add
  map_smul' := dualRep_smul
  norm_map' := norm_dualRep

/-- Definitional equation for `dualRepLIE`. -/
theorem dualRepLIE_def :
    dualRepLIE U =
      { toFun := dualRep U
        invFun := InnerProductSpace.toDual ℝ U
        left_inv := toDual_dualRep
        right_inv := dualRep_toDual
        map_add' := dualRep_add
        map_smul' := dualRep_smul
        norm_map' := norm_dualRep } := by rfl

variable {U}

@[simp]
theorem dualRepLIE_apply (φ : U →L[ℝ] ℝ) : dualRepLIE U φ = dualRep U φ := by rfl

@[simp]
theorem dualRepLIE_symm_apply (u : U) :
    (dualRepLIE U).symm u = InnerProductSpace.toDual ℝ U u := by rfl

/-- Quadratic norm identity `‖u‖^2 = [\mathcal{K}_{\mathcal{U}}^{-1} u, u]` matching
`Notations*`. -/
theorem norm_sq_eq_toDual_apply (u : U) : ‖u‖ ^ 2 = ((dualRepLIE U).symm u) u := by
  rw [dualRepLIE_symm_apply, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]

end DualRepLIE

section DualOperators

variable {X ι : Type*} (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Simultaneous evaluation `[\boldsymbol{\phi}, u] := (\phi_i(u))_{i \in \iota}` of a family of
continuous linear functionals on `U`. -/
def dualEval (φ : ι → (U →L[ℝ] ℝ)) (u : U) : ι → ℝ :=
  fun i ↦ φ i u

/-- Definitional equation for `dualEval`. -/
theorem dualEval_def (φ : ι → (U →L[ℝ] ℝ)) (u : U) :
    dualEval U φ u = fun i ↦ φ i u := by rfl

@[simp, grind =]
theorem dualEval_apply (φ : ι → (U →L[ℝ] ℝ)) (u : U) (i : ι) :
    dualEval U φ u i = φ i u := by rfl

@[simp]
theorem dualEval_zero (φ : ι → (U →L[ℝ] ℝ)) : dualEval U φ 0 = 0 := by
  ext i; simp

@[simp]
theorem dualEval_add (φ : ι → (U →L[ℝ] ℝ)) (u v : U) :
    dualEval U φ (u + v) = dualEval U φ u + dualEval U φ v := by
  ext i; simp

@[simp]
theorem dualEval_neg (φ : ι → (U →L[ℝ] ℝ)) (u : U) :
    dualEval U φ (-u) = -dualEval U φ u := by
  ext i; simp

@[simp]
theorem dualEval_sub (φ : ι → (U →L[ℝ] ℝ)) (u v : U) :
    dualEval U φ (u - v) = dualEval U φ u - dualEval U φ v := by
  ext i; simp

@[simp]
theorem dualEval_smul (φ : ι → (U →L[ℝ] ℝ)) (c : ℝ) (u : U) :
    dualEval U φ (c • u) = c • dualEval U φ u := by
  ext i; simp

/-- For point evaluations `RKHS.eval U (x_nodes i)`, `dualEval` equals pointwise sampling. -/
@[simp]
theorem dualEval_eval [RKHS ℝ U X ℝ] (x_nodes : ι → X) (u : U) :
    dualEval U (fun i ↦ RKHS.eval U (x_nodes i)) u = fun i ↦ u (x_nodes i) := by
  ext i; simp

variable [CompleteSpace U]

/-- Evaluation of a family of functionals on the reproducing kernel vector `RKHS.scalarKer U x`. -/
def dualKerVec [RKHS ℝ U X ℝ] (φ : ι → (U →L[ℝ] ℝ)) (x : X) : ι → ℝ :=
  fun i ↦ φ i (RKHS.scalarKer U x)

/-- Definitional equation for `dualKerVec`. -/
theorem dualKerVec_def [RKHS ℝ U X ℝ] (φ : ι → (U →L[ℝ] ℝ)) (x : X) :
    dualKerVec U φ x = fun i ↦ φ i (RKHS.scalarKer U x) := by rfl

@[simp, grind =]
theorem dualKerVec_apply [RKHS ℝ U X ℝ] (φ : ι → (U →L[ℝ] ℝ)) (x : X) (i : ι) :
    dualKerVec U φ x i = φ i (RKHS.scalarKer U x) := by rfl

/-- Pointwise identity `dualKerVec U φ x i = dualRep U (φ i) x`. -/
theorem dualKerVec_apply_eq_dualRep [RKHS ℝ U X ℝ] (φ : ι → (U →L[ℝ] ℝ)) (x : X) (i : ι) :
    dualKerVec U φ x i = dualRep U (φ i) x := by
  rw [dualKerVec_apply, ← inner_dualRep_right, RKHS.inner_scalarKer_left]

/-- The Gram matrix `K(\boldsymbol{\phi}, \boldsymbol{\phi})` with entries
`\langle \mathcal{K}_{\mathcal{U}}\phi_i, \mathcal{K}_{\mathcal{U}}\phi_j \rangle`. -/
def dualGram (φ : ι → (U →L[ℝ] ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪dualRep U (φ i), dualRep U (φ j)⟫_ℝ

/-- Definitional equation for `dualGram`. -/
theorem dualGram_def (φ : ι → (U →L[ℝ] ℝ)) :
    dualGram U φ = Matrix.of fun i j ↦ ⟪dualRep U (φ i), dualRep U (φ j)⟫_ℝ := by rfl

@[simp, grind =]
theorem dualGram_apply (φ : ι → (U →L[ℝ] ℝ)) (i j : ι) :
    dualGram U φ i j = ⟪dualRep U (φ i), dualRep U (φ j)⟫_ℝ := by rfl

/-- Symmetry of `dualGram U φ` as a duality pairing `φ i (dualRep U (φ j))`. -/
theorem dualGram_apply_eq_apply (φ : ι → (U →L[ℝ] ℝ)) (i j : ι) :
    dualGram U φ i j = φ i (dualRep U (φ j)) := by
  rw [dualGram_apply, inner_dualRep_left]

/-- `dualGram U φ` is symmetric. -/
theorem isSymm_dualGram (φ : ι → (U →L[ℝ] ℝ)) : (dualGram U φ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [real_inner_comm]

private lemma dualGram_finsupp_quad (φ : ι → (U →L[ℝ] ℝ)) (v : ι →₀ ℝ) :
    (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * dualGram U φ i j * vj) =
      ‖v.sum fun i vi ↦ vi • dualRep U (φ i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    dualGram_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  linarith [congrArg (fun r ↦ v i * v j * r) (real_inner_comm (dualRep U (φ i)) (dualRep U (φ j)))]

/-- `dualGram U φ` is positive semidefinite. -/
theorem posSemidef_dualGram (φ : ι → (U →L[ℝ] ℝ)) : (dualGram U φ).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext fun i j ↦ by simp [real_inner_comm], fun v ↦ ?_⟩
  rw [dualGram_finsupp_quad]
  exact sq_nonneg _

/-- Positive definiteness of `dualGram U φ` is equivalent to linear independence of `φ`. -/
theorem posDef_dualGram_iff_linearIndependent (φ : ι → (U →L[ℝ] ℝ)) :
    (dualGram U φ).PosDef ↔ LinearIndependent ℝ φ := by
  rw [Matrix.PosDef, linearIndependent_iff]
  refine ⟨fun ⟨_, h⟩ l hl ↦ ?_, fun h ↦ ⟨(posSemidef_dualGram U φ).isHermitian, fun l hl0 ↦ ?_⟩⟩
  · by_contra hl0
    have hpos := h hl0
    have hl_rep : (l.sum fun i c ↦ c • dualRep U (φ i)) = 0 := by
      rw [Finsupp.linearCombination_apply] at hl
      have hmap := congrArg (dualRepLIE U) hl
      simpa [Finsupp.sum, map_sum, map_smul] using hmap
    rw [dualGram_finsupp_quad, hl_rep, norm_zero, sq, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hl_ne : l.sum (fun i c ↦ c • φ i) ≠ 0 := fun h0 ↦
      hl0 (h l (by simpa [Finsupp.linearCombination_apply] using h0))
    have hl_rep : (l.sum fun i c ↦ c • dualRep U (φ i)) ≠ 0 := by
      intro h0
      apply hl_ne
      have hmap := congrArg (dualRepLIE U).symm h0
      simpa [Finsupp.sum, map_sum, map_smul] using hmap
    rw [dualGram_finsupp_quad]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hl_rep)

section EvalSpecialization

variable [RKHS ℝ U X ℝ]

/-- The Riesz representer of point evaluation `RKHS.eval U x` is `RKHS.scalarKer U x`. -/
@[simp]
theorem dualRep_eval (x : X) : dualRep U (RKHS.eval U x) = RKHS.scalarKer U x := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_dualRep_left, RKHS.eval_apply, RKHS.inner_scalarKer_left]

/-- For point evaluations `RKHS.eval U (x_nodes i)`, `dualKerVec` equals the kernel evaluation
vector. -/
@[simp]
theorem dualKerVec_eval (x_nodes : ι → X) (x : X) :
    dualKerVec U (fun i ↦ RKHS.eval U (x_nodes i)) x =
      fun i ↦ RKHS.kernel U x (x_nodes i) 1 := by
  ext i
  rw [dualKerVec_apply, RKHS.eval_apply, RKHS.scalarKer_apply, scalar_kernel_one_symm]

/-- For point evaluations `RKHS.eval U (x_nodes i)`, `dualGram` equals
`RKHS.collocationMatrix U x_nodes`. -/
@[simp]
theorem dualGram_eval (x_nodes : ι → X) :
    dualGram U (fun i ↦ RKHS.eval U (x_nodes i)) = RKHS.collocationMatrix U x_nodes := by
  ext i j
  rw [dualGram_apply, dualRep_eval, dualRep_eval, RKHS.inner_scalarKer_left, RKHS.scalarKer_apply,
    RKHS.collocationMatrix_apply, scalar_kernel_one_symm]

end EvalSpecialization

end DualOperators

/-! ### 2. Unconditional Projection Decomposition and Optimal Recovery Representer Theorem -/

section DualProjection

variable {ι : Type*} (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The finite-dimensional subspace spanned by the Riesz representers `dualRep U (φ i)`. -/
def dualSubspace (φ : ι → (U →L[ℝ] ℝ)) : Submodule ℝ U :=
  Submodule.span ℝ (Set.range fun i ↦ dualRep U (φ i))

/-- Definitional equation for `dualSubspace`. -/
theorem dualSubspace_def (φ : ι → (U →L[ℝ] ℝ)) :
    dualSubspace U φ = Submodule.span ℝ (Set.range fun i ↦ dualRep U (φ i)) := by rfl

theorem dualRep_mem_dualSubspace (φ : ι → (U →L[ℝ] ℝ)) (i : ι) :
    dualRep U (φ i) ∈ dualSubspace U φ :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Finite-dimensionality of `dualSubspace U φ` over a finite index type `ι`. -/
instance instFiniteDimensionalDualSubspace [Finite ι] (φ : ι → (U →L[ℝ] ℝ)) :
    FiniteDimensional ℝ (dualSubspace U φ) := by
  rw [dualSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

variable {U}

/-- Error orthogonality: if `dualEval U φ s = dualEval U φ f`, then `f - s` is orthogonal to
`dualSubspace U φ`. -/
theorem inner_sub_eq_zero_of_dualEval_eq {φ : ι → (U →L[ℝ] ℝ)} {f s : U}
    (heq : dualEval U φ s = dualEval U φ f) {v : U} (hv : v ∈ dualSubspace U φ) :
    ⟪f - s, v⟫_ℝ = 0 := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    have hi := congrFun heq i
    simp only [dualEval_apply] at hi
    rw [inner_sub_left, inner_dualRep_right, inner_dualRep_right, hi, sub_self]
  | zero => simp
  | add u w _ _ hu hw => rw [inner_add_right, hu, hw, add_zero]
  | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]

/-- Pythagorean decomposition for any feasible `s ∈ dualSubspace U φ`: if
`dualEval U φ s = dualEval U φ f`, then `‖f‖^2 = ‖s‖^2 + ‖f - s‖^2`. -/
theorem norm_sq_eq_add_norm_sub_sq_of_dualEval_eq {φ : ι → (U →L[ℝ] ℝ)} {f s : U}
    (hs : s ∈ dualSubspace U φ) (heq : dualEval U φ s = dualEval U φ f) :
    ‖f‖ ^ 2 = ‖s‖ ^ 2 + ‖f - s‖ ^ 2 := by
  have horth : ⟪s, f - s⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_sub_eq_zero_of_dualEval_eq heq hs
  calc
    ‖f‖ ^ 2 = ‖s + (f - s)‖ ^ 2 := by rw [add_sub_cancel]
    _ = ‖s‖ ^ 2 + 2 * ⟪s, f - s⟫_ℝ + ‖f - s‖ ^ 2 := norm_add_sq_real s (f - s)
    _ = ‖s‖ ^ 2 + ‖f - s‖ ^ 2 := by rw [horth]; ring

/-- Minimal-norm optimality of any feasible element `s ∈ dualSubspace U φ`. -/
theorem norm_sq_le_of_dualEval_eq {φ : ι → (U →L[ℝ] ℝ)} {f s g : U}
    (hs : s ∈ dualSubspace U φ) (heq : dualEval U φ s = dualEval U φ f)
    (hg : dualEval U φ g = dualEval U φ f) :
    ‖s‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  have hpyth := norm_sq_eq_add_norm_sub_sq_of_dualEval_eq hs (heq.trans hg.symm)
  linarith [sq_nonneg ‖g - s‖]

/-- Strict uniqueness of equality in the minimal-norm bound for `s ∈ dualSubspace U φ`. -/
theorem norm_sq_eq_iff_of_dualEval_eq {φ : ι → (U →L[ℝ] ℝ)} {f s g : U}
    (hs : s ∈ dualSubspace U φ) (heq : dualEval U φ s = dualEval U φ f)
    (hg : dualEval U φ g = dualEval U φ f) :
    ‖g‖ ^ 2 = ‖s‖ ^ 2 ↔ g = s := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hpyth := norm_sq_eq_add_norm_sub_sq_of_dualEval_eq hs (heq.trans hg.symm)
  have hsub : ‖g - s‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

section FiniteDualProjection

variable [Finite ι] (φ : ι → (U →L[ℝ] ℝ))

/-- The orthogonal projection onto `dualSubspace U φ` preserves `dualEval U φ`. -/
@[simp]
theorem dualEval_starProjection (f : U) :
    dualEval U φ ((dualSubspace U φ).starProjection f) = dualEval U φ f := by
  ext i
  rw [dualEval_apply, dualEval_apply, ← sub_eq_zero]
  have hinner := Submodule.starProjection_inner_eq_zero (K := dualSubspace U φ) f
    (dualRep U (φ i)) (dualRep_mem_dualSubspace U φ i)
  rw [inner_sub_left, inner_dualRep_right, inner_dualRep_right] at hinner
  linarith

/-- The orthogonal projection onto `dualSubspace U φ` depends only on `dualEval U φ f`. -/
theorem starProjection_eq_of_dualEval_eq {f g : U}
    (heq : dualEval U φ f = dualEval U φ g) :
    (dualSubspace U φ).starProjection f = (dualSubspace U φ).starProjection g := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.starProjection_apply_mem _ _) (fun w hw ↦ ?_)
  exact inner_sub_eq_zero_of_dualEval_eq ((dualEval_starProjection φ f).trans heq) hw

/-- Unconditional existence and uniqueness of the minimal-norm interpolant inside
`dualSubspace U φ` for any feasible observation vector `y : ι → ℝ`. -/
theorem existsUnique_minimizer_dualSubspace {y : ι → ℝ}
    (hfeas : ∃ f₀ : U, dualEval U φ f₀ = y) :
    ∃! f_star : U, dualEval U φ f_star = y ∧
      ∀ f : U, dualEval U φ f = y → ‖f_star‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  obtain ⟨f₀, hf₀⟩ := hfeas
  let f_star := (dualSubspace U φ).starProjection f₀
  refine ⟨f_star, ⟨(dualEval_starProjection φ f₀).trans hf₀, fun f hf ↦ ?_⟩, fun g ⟨hg, hmin⟩ ↦ ?_⟩
  · exact norm_sq_le_of_dualEval_eq (Submodule.starProjection_apply_mem _ _)
      (dualEval_starProjection φ f₀) (hf.trans hf₀.symm)
  · have hle1 : ‖f_star‖ ^ 2 ≤ ‖g‖ ^ 2 :=
      norm_sq_le_of_dualEval_eq (Submodule.starProjection_apply_mem _ _)
        (dualEval_starProjection φ f₀) (hg.trans hf₀.symm)
    have hle2 : ‖g‖ ^ 2 ≤ ‖f_star‖ ^ 2 := hmin f_star ((dualEval_starProjection φ f₀).trans hf₀)
    exact (norm_sq_eq_iff_of_dualEval_eq (Submodule.starProjection_apply_mem _ _)
      (dualEval_starProjection φ f₀) (hg.trans hf₀.symm)).mp (le_antisymm hle2 hle1)

end FiniteDualProjection

end DualProjection

section DualInterpolant

variable {X ι : Type*} (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [CompleteSpace U]

section FiniteInterpolant

variable [Fintype ι] [DecidableEq ι]

/-- The dual-functional RKHS interpolant
`f^\dagger = \sum_i (K(\boldsymbol{\phi}, \boldsymbol{\phi})^{-1} \boldsymbol{y})_i`
`\mathcal{K}_{\mathcal{U}}\phi_i`. -/
def dualInterpolant (φ : ι → (U →L[ℝ] ℝ)) (y : ι → ℝ) : U :=
  ∑ i, ((dualGram U φ)⁻¹ *ᵥ y) i • dualRep U (φ i)

/-- Definitional equation for `dualInterpolant`. -/
theorem dualInterpolant_def (φ : ι → (U →L[ℝ] ℝ)) (y : ι → ℝ) :
    dualInterpolant U φ y = ∑ i, ((dualGram U φ)⁻¹ *ᵥ y) i • dualRep U (φ i) := by rfl

/-- `dualInterpolant U φ y` always lies in `dualSubspace U φ`. -/
theorem dualInterpolant_mem_dualSubspace (φ : ι → (U →L[ℝ] ℝ)) (y : ι → ℝ) :
    dualInterpolant U φ y ∈ dualSubspace U φ :=
  (dualSubspace U φ).sum_mem fun i _ ↦
    (dualSubspace U φ).smul_mem _ (dualRep_mem_dualSubspace U φ i)

/-- Representer evaluation formula
`f^\dagger(x) = K(x, \boldsymbol{\phi}) K(\boldsymbol{\phi}, \boldsymbol{\phi})^{-1} \boldsymbol{y}`
in any scalar RKHS. -/
@[simp]
theorem dualInterpolant_apply [RKHS ℝ U X ℝ] (φ : ι → (U →L[ℝ] ℝ)) (y : ι → ℝ) (x : X) :
    dualInterpolant U φ y x = dualKerVec U φ x ⬝ᵥ ((dualGram U φ)⁻¹ *ᵥ y) := by
  rw [dualInterpolant_def, ← RKHS.eval_apply x, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, RKHS.eval_apply, smul_eq_mul, dualKerVec_apply_eq_dualRep, mul_comm]

/-- Specialization of `dualInterpolant` to pointwise evaluations recovers
`RKHS.kernelInterpolant`. -/
@[simp]
theorem dualInterpolant_eval [RKHS ℝ U X ℝ] (x_nodes : ι → X) (y : ι → ℝ) :
    dualInterpolant U (fun i ↦ RKHS.eval U (x_nodes i)) y =
      RKHS.kernelInterpolant U x_nodes y := by
  rw [dualInterpolant_def, RKHS.kernelInterpolant_def, RKHS.interpCoeffs_def, dualGram_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualRep_eval, RKHS.scalarKer_def]

section PosDefDualGram

variable {U} {φ : ι → (U →L[ℝ] ℝ)} (hGram : (dualGram U φ).PosDef)
include hGram

/-- Gram matrix cancellation `dualGram U φ *ᵥ ((dualGram U φ)⁻¹ *ᵥ y) = y`. -/
theorem dualGram_mulVec_inv_mulVec (y : ι → ℝ) :
    dualGram U φ *ᵥ ((dualGram U φ)⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hGram.isUnit),
    Matrix.one_mulVec]

/-- Exact feasibility: `dualEval U φ (dualInterpolant U φ y) = y`. -/
theorem dualEval_dualInterpolant (y : ι → ℝ) :
    dualEval U φ (dualInterpolant U φ y) = y := by
  ext j
  rw [dualEval_apply, dualInterpolant_def, map_sum]
  have hsum : (∑ i, φ j (((dualGram U φ)⁻¹ *ᵥ y) i • dualRep U (φ i))) =
      (dualGram U φ *ᵥ ((dualGram U φ)⁻¹ *ᵥ y)) j := by
    simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, dualGram_apply_eq_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum, dualGram_mulVec_inv_mulVec hGram y]

/-- `dualInterpolant U φ (dualEval U φ f)` equals the orthogonal projection
`(dualSubspace U φ).starProjection f`. -/
theorem dualInterpolant_eq_starProjection (f : U) :
    dualInterpolant U φ (dualEval U φ f) = (dualSubspace U φ).starProjection f := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (dualInterpolant_mem_dualSubspace U φ _) fun _ hw ↦ ?_).symm
  exact inner_sub_eq_zero_of_dualEval_eq (dualEval_dualInterpolant hGram (dualEval U φ f)) hw

/-- Exact quadratic norm identity `‖dualInterpolant U φ y‖^2 = y ⬝ᵥ ((dualGram U φ)⁻¹ *ᵥ y)`. -/
theorem norm_dualInterpolant_sq (y : ι → ℝ) :
    ‖dualInterpolant U φ y‖ ^ 2 = y ⬝ᵥ ((dualGram U φ)⁻¹ *ᵥ y) := by
  set c : ι → ℝ := (dualGram U φ)⁻¹ *ᵥ y
  have h1 : ‖dualInterpolant U φ y‖ ^ 2 = c ⬝ᵥ (dualGram U φ *ᵥ c) := by
    rw [← real_inner_self_eq_norm_sq, dualInterpolant_def, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, ← dualGram_apply]
    change ∑ i, ∑ j, c i * (c j * dualGram U φ i j) = ∑ i, c i * ∑ j, dualGram U φ i j * c j
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, dualGram_mulVec_inv_mulVec hGram y, dotProduct_comm]

/-- Pythagorean residual identity for `dualInterpolant`. -/
theorem norm_sub_dualInterpolant_sq (f : U) :
    ‖f - dualInterpolant U φ (dualEval U φ f)‖ ^ 2 =
      ‖f‖ ^ 2 - (dualEval U φ f) ⬝ᵥ ((dualGram U φ)⁻¹ *ᵥ (dualEval U φ f)) := by
  have hpyth := norm_sq_eq_add_norm_sub_sq_of_dualEval_eq
    (dualInterpolant_mem_dualSubspace U φ (dualEval U φ f))
    (dualEval_dualInterpolant hGram (dualEval U φ f))
  rw [norm_dualInterpolant_sq hGram] at hpyth
  linarith

/-- Minimal-norm optimality of `dualInterpolant U φ y` among all `f : U` satisfying
`dualEval U φ f = y`. -/
theorem norm_dualInterpolant_sq_le (y : ι → ℝ) {f : U} (hf : dualEval U φ f = y) :
    ‖dualInterpolant U φ y‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  norm_sq_le_of_dualEval_eq (dualInterpolant_mem_dualSubspace U φ y)
    ((dualEval_dualInterpolant hGram y).trans hf.symm) rfl

end PosDefDualGram

end FiniteInterpolant

variable {U}

/-- Optimal recovery theorem: when `dualGram U φ` is positive definite, there exists a unique
minimizer of `‖f‖^2` subject to `dualEval U φ f = y`. -/
theorem existsUnique_optimalRecovery [Finite ι] {φ : ι → (U →L[ℝ] ℝ)}
    (hGram : (dualGram U φ).PosDef) (y : ι → ℝ) :
    ∃! f_star : U, dualEval U φ f_star = y ∧
      ∀ f : U, dualEval U φ f = y → ‖f_star‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨dualInterpolant U φ y, ⟨dualEval_dualInterpolant hGram y, fun f hf ↦ ?_⟩, ?_⟩
  · exact norm_dualInterpolant_sq_le hGram y hf
  · rintro g ⟨hg, hmin⟩
    have hle1 := norm_dualInterpolant_sq_le hGram y hg
    have hle2 := hmin (dualInterpolant U φ y) (dualEval_dualInterpolant hGram y)
    exact (norm_sq_eq_iff_of_dualEval_eq (dualInterpolant_mem_dualSubspace U φ y)
      ((dualEval_dualInterpolant hGram y).trans hg.symm) rfl).mp (le_antisymm hle2 hle1)

/-- Optimal recovery theorem stated directly in terms of linear independence of `φ`. -/
theorem existsUnique_optimalRecovery_of_linearIndependent [Finite ι] {φ : ι → (U →L[ℝ] ℝ)}
    (hφ : LinearIndependent ℝ φ) (y : ι → ℝ) :
    ∃! f_star : U, dualEval U φ f_star = y ∧
      ∀ f : U, dualEval U φ f = y → ‖f_star‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  existsUnique_optimalRecovery ((posDef_dualGram_iff_linearIndependent U φ).mpr hφ) y

end DualInterpolant

end Papers.arxiv_2312_06625

end
