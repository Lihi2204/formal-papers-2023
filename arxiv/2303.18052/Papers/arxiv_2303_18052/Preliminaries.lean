module
/- Source paper attribution (adapted work):
   Title: Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing
   Authors: Samir Adly, Ba Khiet Le — arXiv:2303.18052 (v2), https://arxiv.org/abs/2303.18052
   Copyright © 2023 Samir Adly, Ba Khiet Le. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & disclaimer of warranties (Sec. 5):
   https://creativecommons.org/licenses/by/4.0/legalcode — provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

import PaperLib.Optimization.Conic.SProcedure

/-!
# Preliminaries, Euclidean Matrix Operators, and Set-Valued Lur'e Plant Foundations

Foundational operator calculus, positive-definite and negative-semidefinite quadratic estimates,
weighted projection identities, and set-valued Lur'e plant definitions and standing assumptions for
Samir Adly and Ba Khiet Le, *Sliding Mode Observer for Set-valued Lur'e Systems and Chattering
Removing* (`arXiv:2303.18052v2`), Sections 1–3:

1. **Matrix-to-Euclidean continuous linear operator calculus (`euclideanCLM`)**: canonical
   real continuous linear map `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m` associated with a
   rectangular matrix `M : Matrix m n ℝ`, algebraic functoriality (`0`, `1`, `+`, `-`, `•`, `*`),
   inner-product transpose duality, Hilbert adjoint identity, operator-norm transpose invariance,
   continuity of `M ↦ (euclideanCLM M)`, and nonsingular/positive-definite inverse identities.
2. **Positive-definite characterization, Rayleigh eigenvalue bounds, and Loewner nonpositivity**:
   coercivity characterization of `Matrix.PosDef` on `EuclideanSpace ℝ n`, two-sided Rayleigh
   inequalities for `Matrix.IsSymm.minEigenvalue` and `Matrix.IsSymm.maxEigenvalue`, and quadratic
   nonpositivity under `M ≤ 0`.
3. **Weighted range identity on $\mathrm{im}(P^{-1} F^{\mathrm{T}})$**: full-row-rank dimension
   bound `Fintype.card p ≤ Fintype.card n`, vector/operator/matrix forms of
   $F^{\mathrm{T}} (F P^{-1} F^{\mathrm{T}})^{-1} F x = P x$ for
   $x \in \mathrm{im}(P^{-1} F^{\mathrm{T}})$, and a concrete `Fin 2` sharpness counterexample when
   the range hypothesis is omitted.
4. **Set-valued Lur'e plant, standing assumptions, range inclusion, and Lyapunov helpers**:
   differential inclusion field `lurePlantField`, global solution predicate
   `IsLurePlantSolFrom`, measurable output `lureOutput`, standing predicates
   `IsLureFeedbackAssump1`, `IsLureLipschitzAssump2`, `IsLureUncertaintyAssump3`,
   `IsLureObserverLMIAssump4With`, and `IsLureObserverLMIAssump4`, the factorization
   $f_2(x, u) = P^{-1} F^{\mathrm{T}} h(x, u)^{\mathrm{T}}$ and range inclusion, passivity and LMI
   quadratic dissipation lemmas, and a nontrivial `Fin 2` joint consistency witness.

## Main declarations

- Euclidean matrix operators (`Papers.arxiv_2303_18052` namespace): `euclideanCLM`,
  `euclideanCLM_def`, `euclideanCLM_apply_ofLp`, `euclideanCLM_toLp`,
  `euclideanCLM_mul`, `inner_euclideanCLM_left`, `inner_euclideanCLM_right`,
  `adjoint_euclideanCLM`, `norm_transpose_euclideanCLM`,
  `continuous_euclideanCLM`, `euclideanCLM_mul_inv`, `euclideanCLM_inv_mul`,
  `posDef_euclideanCLM_inv_apply_self`, `posDef_euclideanCLM_apply_inv_self`.
- Positive-definite & Loewner quadratic bounds (`Papers.arxiv_2303_18052` namespace):
  `posDef_iff_isSymm_and_exists_pos_inner_ge`,
  `minEigenvalue_mul_norm_sq_le_inner`,
  `inner_le_maxEigenvalue_mul_norm_sq`,
  `inner_euclideanCLM_nonpos_of_le_zero`.
- Weighted range identity & sharpness (`Papers.arxiv_2303_18052` namespace):
  `transpose_mul_inv_mul_transpose_mul_mulVec_eq`,
  `transpose_mul_inv_mul_transpose_mul_euclideanCLM_eq`,
  `transpose_mul_inv_mul_transpose_mul_mul_eq`, `card_le_of_hasFullRowRank`,
  `exists_transpose_mul_inv_mul_transpose_mul_euclideanCLM_ne_fin_two`.
- Set-valued Lur'e plant & assumptions (`Papers.arxiv_2303_18052` namespace): `lurePlantField`,
  `IsLurePlantSolFrom`, `lureOutput`, `IsLureFeedbackAssump1`,
  `IsLureFeedbackAssump1.isMarchaudMap`, `IsLureLipschitzAssump2`,
  `IsLureUncertaintyAssump3`, `IsLureObserverLMIAssump4With`,
  `IsLureObserverLMIAssump4`, `IsLureObserverLMIAssump4With.f2_eq_inv_mul_transpose_mul`,
  `IsLureObserverLMIAssump4With.range_f2_subset`, `inner_pb_sub_nonpos_of_isSetMonotone`,
  `lmi_quadratic_bound`, `exists_lureAssumptions_witness_fin_two`.

## Source correspondence

- `arXiv:2303.18052v2` (`Adly_Le_R1.tex`):
  - Section 1, Eq. (4) (lines 303–312): `lurePlantField`, `IsLurePlantSolFrom`, `lureOutput`.
  - Section 2, positive-definite convention & spectral bounds (lines 322–325, 508–514):
    `posDef_iff_isSymm_and_exists_pos_inner_ge`,
    `minEigenvalue_mul_norm_sq_le_inner`,
    `inner_le_maxEigenvalue_mul_norm_sq`,
    `inner_euclideanCLM_nonpos_of_le_zero`.
  - Section 2, Lemma 1, Eq. (5) (lines 366–372):
    `transpose_mul_inv_mul_transpose_mul_mulVec_eq`,
    `transpose_mul_inv_mul_transpose_mul_euclideanCLM_eq`,
    `transpose_mul_inv_mul_transpose_mul_mul_eq`, `card_le_of_hasFullRowRank`,
    `exists_transpose_mul_inv_mul_transpose_mul_euclideanCLM_ne_fin_two`.
  - Section 3, Assumptions 1–4 and Assumption 4', Eqs. (6)–(8) (lines 377–391):
    `IsLureFeedbackAssump1`, `IsLureLipschitzAssump2`, `IsLureUncertaintyAssump3`,
    `IsLureObserverLMIAssump4With`, `IsLureObserverLMIAssump4`,
    `exists_lureAssumptions_witness_fin_two`.
  - Section 3, Remark 1 (lines 392–395) and Eqs. (6), (12) (lines 386, 492–496):
    `IsLureObserverLMIAssump4With.f2_eq_inv_mul_transpose_mul`,
    `IsLureObserverLMIAssump4With.range_f2_subset`,
    `inner_pb_sub_nonpos_of_isSetMonotone`, `lmi_quadratic_bound`.

## Formalization notes

Minor typographical notes in `arXiv:2303.18052v2` reflected in the formal definitions:
- In Section 2 (lines 322–325), $P > 0$ is used throughout Sections 2–3 for symmetric positive
  definite matrices (explicitly stated as symmetric in Lemma 1 on line 367 and used via
  $P^{\mathrm{T}} = P$ and real eigenvalues in Section 3); `Matrix.PosDef` includes symmetry, as
  recorded in `posDef_iff_isSymm_and_exists_pos_inner_ge`.
- In Section 3, Assumption 1 (line 377) writes $\mathcal{F} : \mathbb{R}^n \rightrightarrows
  \mathbb{R}^n$ whereas Eq. (4) (lines 307, 312) has $\omega \in -\mathcal{F}(Cx)$ with
  $C \in \mathbb{R}^{m \times n}$ and $\mathcal{F} : \mathbb{R}^m \rightrightarrows \mathbb{R}^m$;
  `IsLureFeedbackAssump1` uses dimension $m$.
- In Section 3, Remark 1 (line 393) writes $\mathrm{im}(f_2(x, u)) \in \mathrm{im}(P^{-1}
  F^{\mathrm{T}})$ for the subspace inclusion $\mathrm{im}(f_2(x, u)) \subseteq
  \mathrm{im}(P^{-1} F^{\mathrm{T}})$.
-/

public section

open Set
open scoped Matrix MatrixOrder InnerProductSpace Pointwise

namespace Papers.arxiv_2303_18052

section MatrixPrelims

open Matrix

/-! ### 1. Matrix-to-Euclidean Continuous Linear Operator Calculus -/

section EuclideanCLM

variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]

/-- The continuous `ℝ`-linear operator `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m` induced by a
real matrix `M : Matrix m n ℝ` via matrix-vector multiplication. -/
noncomputable def euclideanCLM (M : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap.comp
      (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap))

omit [Fintype l] in
/-- Agreement of `euclideanCLM` with `(Matrix.toEuclideanLin M).toContinuousLinearMap`. -/
theorem euclideanCLM_def [DecidableEq n] (M : Matrix m n ℝ) :
    (euclideanCLM M) = (Matrix.toEuclideanLin M).toContinuousLinearMap := by
  ext x
  rfl

omit [Fintype l] in
/-- Coordinate evaluation of `euclideanCLM` in terms of `Matrix.mulVec`. -/
@[simp, grind =]
theorem euclideanCLM_apply_ofLp (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (euclideanCLM M x).ofLp = M *ᵥ x.ofLp := by
  rfl

omit [Fintype l] in
/-- Action of `euclideanCLM` on `WithLp.toLp 2 v`. -/
@[simp]
theorem euclideanCLM_toLp (M : Matrix m n ℝ) (v : n → ℝ) :
    (euclideanCLM M) (WithLp.toLp 2 v) = WithLp.toLp 2 (M *ᵥ v) := by
  rfl

omit [Fintype l] in
/-- The zero matrix induces the zero continuous linear operator on Euclidean space. -/
@[simp]
theorem euclideanCLM_zero : (euclideanCLM (0 : Matrix m n ℝ)) = 0 := by
  ext1 x
  apply WithLp.ofLp_injective
  simp

omit [Fintype m] [Fintype l] in
/-- The identity matrix induces the identity continuous linear operator on Euclidean space. -/
@[simp]
theorem euclideanCLM_one [DecidableEq n] :
    (euclideanCLM (1 : Matrix n n ℝ)) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
  ext1 x
  apply WithLp.ofLp_injective
  simp

omit [Fintype l] in
/-- Addition of matrices commutes with `euclideanCLM`. -/
@[simp]
theorem euclideanCLM_add (M N : Matrix m n ℝ) :
    (euclideanCLM (M + N)) = euclideanCLM M + euclideanCLM N := by
  ext1 x
  apply WithLp.ofLp_injective
  simp [add_mulVec]

omit [Fintype l] in
/-- Subtraction of matrices commutes with `euclideanCLM`. -/
@[simp]
theorem euclideanCLM_sub (M N : Matrix m n ℝ) :
    (euclideanCLM (M - N)) = euclideanCLM M - euclideanCLM N := by
  ext1 x
  apply WithLp.ofLp_injective
  simp [sub_mulVec]

omit [Fintype l] in
/-- Negation of matrices commutes with `euclideanCLM`. -/
@[simp]
theorem euclideanCLM_neg (M : Matrix m n ℝ) :
    (euclideanCLM (-M)) = -euclideanCLM M := by
  ext1 x
  apply WithLp.ofLp_injective
  simp [neg_mulVec]

omit [Fintype l] in
/-- Real scalar multiplication of matrices commutes with `euclideanCLM`. -/
@[simp]
theorem euclideanCLM_smul (c : ℝ) (M : Matrix m n ℝ) :
    (euclideanCLM (c • M)) = c • euclideanCLM M := by
  ext1 x
  apply WithLp.ofLp_injective
  simp [smul_mulVec]

/-- Matrix multiplication corresponds to composition of `euclideanCLM` operators. -/
@[simp]
theorem euclideanCLM_mul (M : Matrix m n ℝ) (N : Matrix n l ℝ) :
    (euclideanCLM (M * N)) = (euclideanCLM M).comp (euclideanCLM N) := by
  ext1 x
  apply WithLp.ofLp_injective
  simp [mulVec_mulVec]

/-- Pointwise evaluation of `(euclideanCLM (M * N))` as iterated operator application. -/
theorem euclideanCLM_mul_apply (M : Matrix m n ℝ) (N : Matrix n l ℝ) (x : EuclideanSpace ℝ l) :
    (euclideanCLM (M * N)) x = euclideanCLM M (euclideanCLM N x) := by
  rw [euclideanCLM_mul, ContinuousLinearMap.comp_apply]

omit [Fintype l] in
/-- Moving `(euclideanCLM M)` from the left slot to the right slot of the Euclidean inner product
transposes `M`. -/
theorem inner_euclideanCLM_left (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) :
    inner ℝ (euclideanCLM M x) y = inner ℝ x (euclideanCLM Mᵀ y) := by
  calc inner ℝ (euclideanCLM M x) y
      = y.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by simp [PiLp.inner_apply, dotProduct]
    _ = (y.ofLp ᵥ* M) ⬝ᵥ x.ofLp := dotProduct_mulVec y.ofLp M x.ofLp
    _ = (Mᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp := by rw [← mulVec_transpose]
    _ = inner ℝ x (euclideanCLM Mᵀ y) := by simp [PiLp.inner_apply, dotProduct]

omit [Fintype l] in
/-- Moving `(euclideanCLM M)` from the right slot to the left slot of the Euclidean inner product
transposes `M`. -/
theorem inner_euclideanCLM_right (M : Matrix m n ℝ) (x : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ n) :
    inner ℝ x (euclideanCLM M y) = inner ℝ (euclideanCLM Mᵀ x) y := by
  rw [real_inner_comm, inner_euclideanCLM_left, real_inner_comm]

omit [Fintype l] in
/-- The Hilbert-space adjoint of `(euclideanCLM M)` is `(euclideanCLM Mᵀ)`. -/
theorem adjoint_euclideanCLM (M : Matrix m n ℝ) :
    ContinuousLinearMap.adjoint (euclideanCLM M) = euclideanCLM Mᵀ := by
  ext1 x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_euclideanCLM_right]

omit [Fintype l] in
/-- Transposing a real matrix preserves its Euclidean operator norm. -/
@[simp]
theorem norm_transpose_euclideanCLM (M : Matrix m n ℝ) :
    ‖euclideanCLM Mᵀ‖ = ‖euclideanCLM M‖ := by
  rw [← adjoint_euclideanCLM, ContinuousLinearMap.adjoint.norm_map]

omit [Fintype l] in
/-- The assignment `M ↦ (euclideanCLM M)` is continuous from `Matrix m n ℝ` to the operator-norm
topology on `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m`. -/
theorem continuous_euclideanCLM : Continuous (euclideanCLM (m := m) (n := n)) := by
  classical
  let L : Matrix m n ℝ →ₗ[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) :=
    { toFun := euclideanCLM
      map_add' := euclideanCLM_add
      map_smul' := euclideanCLM_smul }
  exact L.continuous_of_finiteDimensional

end EuclideanCLM

section EuclideanCLMInv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Right inverse operator identity `(euclideanCLM M) ∘ (euclideanCLM M⁻¹) = id` for invertible
`M`. -/
theorem euclideanCLM_mul_inv {M : Matrix n n ℝ} (hM : IsUnit M) :
    (euclideanCLM M).comp (euclideanCLM M⁻¹) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
  rw [← euclideanCLM_mul, Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM),
    euclideanCLM_one]

/-- Left inverse operator identity `(euclideanCLM M⁻¹) ∘ (euclideanCLM M) = id` for invertible
`M`. -/
theorem euclideanCLM_inv_mul {M : Matrix n n ℝ} (hM : IsUnit M) :
    (euclideanCLM M⁻¹).comp (euclideanCLM M) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
  rw [← euclideanCLM_mul, Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM),
    euclideanCLM_one]

/-- Pointwise left inverse identity `(euclideanCLM M⁻¹) (euclideanCLM M x) = x` for invertible `M`.
-/
theorem euclideanCLM_inv_apply_self {M : Matrix n n ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ n) :
    (euclideanCLM M⁻¹) (euclideanCLM M x) = x := by
  simpa using DFunLike.congr_fun (euclideanCLM_inv_mul hM) x

/-- Pointwise right inverse identity `(euclideanCLM M) (euclideanCLM M⁻¹ x) = x` for invertible `M`.
-/
theorem euclideanCLM_apply_inv_self {M : Matrix n n ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ n) :
    (euclideanCLM M) (euclideanCLM M⁻¹ x) = x := by
  simpa using DFunLike.congr_fun (euclideanCLM_mul_inv hM) x

/-- Right inverse operator identity `(euclideanCLM P) ∘ (euclideanCLM P⁻¹) = id` for positive
definite `P`. -/
theorem posDef_euclideanCLM_mul_inv {P : Matrix n n ℝ} (hP : P.PosDef) :
    (euclideanCLM P).comp (euclideanCLM P⁻¹) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) :=
  euclideanCLM_mul_inv hP.isUnit

/-- Left inverse operator identity `(euclideanCLM P⁻¹) ∘ (euclideanCLM P) = id` for positive
definite `P`. -/
theorem posDef_euclideanCLM_inv_mul {P : Matrix n n ℝ} (hP : P.PosDef) :
    (euclideanCLM P⁻¹).comp (euclideanCLM P) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) :=
  euclideanCLM_inv_mul hP.isUnit

/-- Pointwise left inverse identity `(euclideanCLM P⁻¹) (euclideanCLM P x) = x` for positive
definite `P`. -/
theorem posDef_euclideanCLM_inv_apply_self {P : Matrix n n ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ n) :
    (euclideanCLM P⁻¹) (euclideanCLM P x) = x :=
  euclideanCLM_inv_apply_self hP.isUnit x

/-- Pointwise right inverse identity `(euclideanCLM P) (euclideanCLM P⁻¹ x) = x` for positive
definite `P`. -/
theorem posDef_euclideanCLM_apply_inv_self {P : Matrix n n ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ n) :
    (euclideanCLM P) (euclideanCLM P⁻¹ x) = x :=
  euclideanCLM_apply_inv_self hP.isUnit x

end EuclideanCLMInv

/-! ### 2. Positive-Definite Characterization, Eigenvalue Bounds, and Loewner `≤ 0` -/

section QuadraticBounds

variable {n : Type*} [Fintype n]

private lemma inner_euclideanCLM_self_eq_dotProduct (M : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    inner ℝ (euclideanCLM M x) x = dotProduct x.ofLp (M *ᵥ x.ofLp) := by
  simp [PiLp.inner_apply, dotProduct]

private lemma norm_sq_eq_dotProduct_ofLp (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Rayleigh lower bound in `EuclideanSpace ℝ n`: for any real symmetric matrix `P` and vector `x`,
`hP.minEigenvalue * ‖x‖ ^ 2 ≤ ⟪(euclideanCLM P) x, x⟫_ℝ`. -/
theorem minEigenvalue_mul_norm_sq_le_inner {P : Matrix n n ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ n) :
    hP.minEigenvalue * ‖x‖ ^ 2 ≤ inner ℝ (euclideanCLM P x) x := by
  rw [norm_sq_eq_dotProduct_ofLp, inner_euclideanCLM_self_eq_dotProduct]
  exact hP.minEigenvalue_mul_dotProduct_le x.ofLp

/-- Rayleigh upper bound in `EuclideanSpace ℝ n`: for any real symmetric matrix `P` and vector `x`,
`⟪(euclideanCLM P) x, x⟫_ℝ ≤ hP.maxEigenvalue * ‖x‖ ^ 2`. -/
theorem inner_le_maxEigenvalue_mul_norm_sq {P : Matrix n n ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ n) :
    inner ℝ (euclideanCLM P x) x ≤ hP.maxEigenvalue * ‖x‖ ^ 2 := by
  rw [norm_sq_eq_dotProduct_ofLp, inner_euclideanCLM_self_eq_dotProduct]
  exact hP.dotProduct_mulVec_le_maxEigenvalue_mul x.ofLp

/-- Euclidean coercivity characterization of `Matrix.PosDef`: a real square matrix `P` is symmetric
positive definite if and only if it is symmetric and admits `a > 0` such that
`a * ‖x‖ ^ 2 ≤ ⟪(euclideanCLM P) x, x⟫_ℝ` for every `x : EuclideanSpace ℝ n`. -/
theorem posDef_iff_isSymm_and_exists_pos_inner_ge {P : Matrix n n ℝ} :
    P.PosDef ↔ P.IsSymm ∧ ∃ a > 0, ∀ x : EuclideanSpace ℝ n,
      a * ‖x‖ ^ 2 ≤ inner ℝ (euclideanCLM P x) x := by
  constructor
  · intro hP
    refine ⟨hP.isHermitian.isSymm, ?_⟩
    rcases isEmpty_or_nonempty n with hEmpty | hNonempty
    · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0]
    · exact ⟨hP.isHermitian.isSymm.minEigenvalue, hP.isSymm_minEigenvalue_pos,
        minEigenvalue_mul_norm_sq_le_inner hP.isHermitian.isSymm⟩
  · rintro ⟨hSymm, a, ha_pos, hcoer⟩
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSymm) fun c hc ↦ ?_
    rw [star_trivial]
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 c
    have hx_ne : x ≠ 0 := fun hx0 ↦ hc (by simpa [x] using congrArg WithLp.ofLp hx0)
    have hpos : 0 < a * ‖x‖ ^ 2 := mul_pos ha_pos (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))
    have hle := hcoer x
    rw [inner_euclideanCLM_self_eq_dotProduct] at hle
    exact hpos.trans_le hle

/-- If `M ≤ 0` in the Loewner order, then `⟪(euclideanCLM M) x, x⟫_ℝ ≤ 0` for every
`x : EuclideanSpace ℝ n`. -/
theorem inner_euclideanCLM_nonpos_of_le_zero {M : Matrix n n ℝ} (hM : M ≤ 0)
    (x : EuclideanSpace ℝ n) :
    inner ℝ (euclideanCLM M x) x ≤ 0 := by
  rw [inner_euclideanCLM_self_eq_dotProduct]
  exact dotProduct_mulVec_nonpos_of_le_zero hM x.ofLp

end QuadraticBounds

/-! ### 3. Weighted Range Identity on $\mathrm{im}(P^{-1} F^{\mathrm{T}})$ and Sharpness -/

section WeightedRangeIdentity

/-- If `F : Matrix p n ℝ` has full row rank, then `Fintype.card p ≤ Fintype.card n`. -/
theorem card_le_of_hasFullRowRank {p n : Type*} [Fintype p] [Fintype n] {F : Matrix p n ℝ}
    (hF : F.HasFullRowRank) :
    Fintype.card p ≤ Fintype.card n := by
  classical
  have hrange : LinearMap.range F.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr ((hasFullRowRank_def F).mp hF)
  have hle := LinearMap.finrank_range_le F.mulVecLin
  rwa [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi] at hle

section DecidableRange

variable {p n m : Type*} [Fintype p] [Fintype n] [Fintype m] [DecidableEq p] [DecidableEq n]

omit [Fintype m] in
/-- Coordinate vector form of the weighted projection identity: if `F` has full row rank, `P` is
positive definite, and `x ∈ Set.range (P⁻¹ * Fᵀ).mulVec`, then
`(Fᵀ * (F * P⁻¹ * Fᵀ)⁻¹ * F) *ᵥ x = P *ᵥ x`. -/
theorem transpose_mul_inv_mul_transpose_mul_mulVec_eq {F : Matrix p n ℝ} {P : Matrix n n ℝ}
    (hF : F.HasFullRowRank) (hP : P.PosDef) {x : n → ℝ}
    (hx : x ∈ Set.range (P⁻¹ * Fᵀ).mulVec) :
    (Fᵀ * (F * P⁻¹ * Fᵀ)⁻¹ * F) *ᵥ x = P *ᵥ x := by
  obtain ⟨z, rfl⟩ := hx
  have hS : IsUnit (F * P⁻¹ * Fᵀ) := (hF.posDef_mul_inv_mul_transpose hP).isUnit
  have hS_inv : (F * P⁻¹ * Fᵀ)⁻¹ * (F * P⁻¹ * Fᵀ) = 1 :=
    Matrix.nonsing_inv_mul _ ((F * P⁻¹ * Fᵀ).isUnit_iff_isUnit_det.mp hS)
  have hP_inv : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  calc (Fᵀ * (F * P⁻¹ * Fᵀ)⁻¹ * F) *ᵥ ((P⁻¹ * Fᵀ) *ᵥ z)
      = (Fᵀ * ((F * P⁻¹ * Fᵀ)⁻¹ * (F * P⁻¹ * Fᵀ))) *ᵥ z := by
          rw [mulVec_mulVec]
          simp only [Matrix.mul_assoc]
    _ = Fᵀ *ᵥ z := by rw [hS_inv, Matrix.mul_one]
    _ = ((P * P⁻¹) * Fᵀ) *ᵥ z := by rw [hP_inv, Matrix.one_mul]
    _ = P *ᵥ ((P⁻¹ * Fᵀ) *ᵥ z) := by rw [Matrix.mul_assoc, ← mulVec_mulVec]

omit [Fintype m] in
/-- Euclidean operator form of the weighted projection identity: if `F` has full row rank, `P` is
positive definite, and `x ∈ Set.range (euclideanCLM (P⁻¹ * Fᵀ))`, then
`(euclideanCLM (Fᵀ * (F * P⁻¹ * Fᵀ)⁻¹ * F)) x = euclideanCLM P x`. -/
theorem transpose_mul_inv_mul_transpose_mul_euclideanCLM_eq {F : Matrix p n ℝ} {P : Matrix n n ℝ}
    (hF : F.HasFullRowRank) (hP : P.PosDef) {x : EuclideanSpace ℝ n}
    (hx : x ∈ Set.range (euclideanCLM (P⁻¹ * Fᵀ))) :
    (euclideanCLM (Fᵀ * (F * P⁻¹ * Fᵀ)⁻¹ * F)) x = euclideanCLM P x := by
  obtain ⟨z, rfl⟩ := hx
  apply WithLp.ofLp_injective
  rw [euclideanCLM_apply_ofLp, euclideanCLM_apply_ofLp]
  exact transpose_mul_inv_mul_transpose_mul_mulVec_eq hF hP ⟨z.ofLp, rfl⟩

/-- Matrix factor form of the weighted projection identity: if `F` has full row rank, `P` is
positive definite, and `Set.range (euclideanCLM B) ⊆ Set.range (euclideanCLM (P⁻¹ * Fᵀ))`, then
`Fᵀ * (F * P⁻¹ * Fᵀ)⁻¹ * F * B = P * B`. -/
theorem transpose_mul_inv_mul_transpose_mul_mul_eq {F : Matrix p n ℝ} {P : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hF : F.HasFullRowRank) (hP : P.PosDef)
    (hB : Set.range (euclideanCLM B) ⊆ Set.range (euclideanCLM (P⁻¹ * Fᵀ))) :
    Fᵀ * (F * P⁻¹ * Fᵀ)⁻¹ * F * B = P * B := by
  classical
  ext i j
  let ej : EuclideanSpace ℝ m := WithLp.toLp 2 (Pi.single j 1)
  have hej : (euclideanCLM B) ej ∈ Set.range (euclideanCLM (P⁻¹ * Fᵀ)) := hB ⟨ej, rfl⟩
  have hcol := transpose_mul_inv_mul_transpose_mul_euclideanCLM_eq hF hP hej
  rw [← euclideanCLM_mul_apply, ← euclideanCLM_mul_apply] at hcol
  have hval := congrFun (congrArg WithLp.ofLp hcol) i
  simpa only [ej, euclideanCLM_apply_ofLp, WithLp.ofLp_toLp, mulVec_single_one, col_apply]
    using hval

end DecidableRange

/-- Sharpness counterexample on `Fin 2`: when `x ∉ Set.range (euclideanCLM (P⁻¹ * Fᵀ))`, the
identity `euclideanCLM (Fᵀ * (F * P⁻¹ * Fᵀ)⁻¹ * F) x = euclideanCLM P x` can fail even when `F` has
full row rank and `P` is symmetric positive definite. -/
theorem exists_transpose_mul_inv_mul_transpose_mul_euclideanCLM_ne_fin_two :
    ∃ (F : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      F.HasFullRowRank ∧ P.PosDef ∧
      x ∉ Set.range (euclideanCLM (P⁻¹ * Fᵀ)) ∧
      (euclideanCLM (Fᵀ * (F * P⁻¹ * Fᵀ)⁻¹ * F)) x ≠ (euclideanCLM P) x := by
  let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hF : F.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y 0, 0], ?_⟩
    ext i
    fin_cases i
    simp [F, mulVec, dotProduct, Fin.sum_univ_two]
  have hFx : F *ᵥ x.ofLp = 0 := by
    ext i
    fin_cases i
    simp [F, x, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨F, P, x, hF, PosDef.one, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    have h1 := congrFun (congrArg WithLp.ofLp hz) 1
    simp [F, P, x, mulVec, dotProduct] at h1
  · intro heq
    have h1 := congrFun (congrArg WithLp.ofLp heq) 1
    rw [euclideanCLM_apply_ofLp, euclideanCLM_apply_ofLp, ← mulVec_mulVec, hFx,
      mulVec_zero] at h1
    simp [P, x] at h1

end WeightedRangeIdentity

end MatrixPrelims

open ODE

/-! ### 4. Set-Valued Lur'e Plant System, Standing Assumptions, and Lyapunov Helpers -/

section LurePlantAndAssumptions

/-- Set-valued vector field of the perturbed Lur'e plant
$\dot{x} \in A x - B \mathcal{F}(C x) + f_1(x, u(t)) + f_2(x, u(t)) \theta(t, x, u(t))$. -/
noncomputable def lurePlantField {n m r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin r))
    (θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ ω ∈ -𝓕 (euclideanCLM C x),
    z = euclideanCLM A x + euclideanCLM B ω + f₁ x (u t) +
      (euclideanCLM (f₂ x (u t))) (θ t x (u t))}

/-- Definitional unfolding of `lurePlantField`. -/
theorem lurePlantField_def {n m r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin r))
    (θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lurePlantField A B C 𝓕 f₁ f₂ u θ t x =
      {z | ∃ ω ∈ -𝓕 (euclideanCLM C x),
        z = euclideanCLM A x + euclideanCLM B ω + f₁ x (u t) +
          (euclideanCLM (f₂ x (u t))) (θ t x (u t))} := by rfl

/-- Membership characterization for `lurePlantField`. -/
@[simp, grind =]
theorem mem_lurePlantField_iff {n m r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {t : ℝ} {x z : EuclideanSpace ℝ (Fin n)} :
    z ∈ lurePlantField A B C 𝓕 f₁ f₂ u θ t x ↔
      ∃ ω ∈ -𝓕 (euclideanCLM C x),
        z = euclideanCLM A x + euclideanCLM B ω + f₁ x (u t) +
          (euclideanCLM (f₂ x (u t))) (θ t x (u t)) := Iff.rfl

/-- Global forward Bochner-integral solution predicate on `[t₀, ∞)` for the set-valued Lur'e plant.
-/
def IsLurePlantSolFrom {n m r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin r))
    (θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l))
    (t₀ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsNonautDiffInclusionSolFrom (lurePlantField A B C 𝓕 f₁ f₂ u θ) t₀ x

/-- Definitional unfolding of `IsLurePlantSolFrom`. -/
theorem isLurePlantSolFrom_def {n m r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin r))
    (θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l))
    (t₀ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x =
      IsNonautDiffInclusionSolFrom (lurePlantField A B C 𝓕 f₁ f₂ u θ) t₀ x := by rfl

/-- Characterization of `IsLurePlantSolFrom`. -/
@[simp, grind =]
theorem isLurePlantSolFrom_iff {n m r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x ↔
      IsNonautDiffInclusionSolFrom (lurePlantField A B C 𝓕 f₁ f₂ u θ) t₀ x := Iff.rfl

/-- Linear measurable output trajectory `y(t) = F x(t)` associated with
`F : Matrix (Fin p) (Fin n) ℝ` and a state trajectory `x : ℝ → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lureOutput {n p : ℕ} (F : Matrix (Fin p) (Fin n) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin p) :=
  euclideanCLM F (x t)

/-- Definitional unfolding of `lureOutput`. -/
theorem lureOutput_def {n p : ℕ} (F : Matrix (Fin p) (Fin n) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    lureOutput F x = fun t ↦ (euclideanCLM F) (x t) := by rfl

/-- Pointwise evaluation of `lureOutput`. -/
@[simp, grind =]
theorem lureOutput_apply {n p : ℕ} (F : Matrix (Fin p) (Fin n) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    lureOutput F x t = euclideanCLM F (x t) := by rfl

/-- Standing regularity and monotonicity assumption on the set-valued feedback operator
`𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))`: monotonicity, nonempty closed
convex bounded values, and pointwise upper semicontinuity. -/
def IsLureFeedbackAssump1 {m : ℕ}
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  MonotoneOperator.IsSetMonotone 𝓕 ∧
    (∀ z, (𝓕 z).Nonempty ∧ IsClosed (𝓕 z) ∧ Convex ℝ (𝓕 z) ∧ Bornology.IsBounded (𝓕 z)) ∧
    ∀ z, Dynamics.IsUpperSemicontinuousSetValuedAt 𝓕 z

/-- Definitional unfolding of `IsLureFeedbackAssump1`. -/
theorem isLureFeedbackAssump1_def {m : ℕ}
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))) :
    IsLureFeedbackAssump1 𝓕 =
      (MonotoneOperator.IsSetMonotone 𝓕 ∧
        (∀ z, (𝓕 z).Nonempty ∧ IsClosed (𝓕 z) ∧ Convex ℝ (𝓕 z) ∧ Bornology.IsBounded (𝓕 z)) ∧
        ∀ z, Dynamics.IsUpperSemicontinuousSetValuedAt 𝓕 z) := by
  rfl

/-- Characterization of `IsLureFeedbackAssump1`. -/
@[grind =]
theorem isLureFeedbackAssump1_iff {m : ℕ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))} :
    IsLureFeedbackAssump1 𝓕 ↔
      MonotoneOperator.IsSetMonotone 𝓕 ∧
        (∀ z, (𝓕 z).Nonempty ∧ IsClosed (𝓕 z) ∧ Convex ℝ (𝓕 z) ∧ Bornology.IsBounded (𝓕 z)) ∧
        ∀ z, Dynamics.IsUpperSemicontinuousSetValuedAt 𝓕 z :=
  Iff.rfl

/-- Monotonicity projection of `IsLureFeedbackAssump1`. -/
theorem IsLureFeedbackAssump1.isSetMonotone {m : ℕ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    (h : IsLureFeedbackAssump1 𝓕) :
    MonotoneOperator.IsSetMonotone 𝓕 :=
  h.1

/-- Every feedback operator satisfying `IsLureFeedbackAssump1` is a Marchaud map. -/
theorem IsLureFeedbackAssump1.isMarchaudMap {m : ℕ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    (h : IsLureFeedbackAssump1 𝓕) :
    IsMarchaudMap 𝓕 := by
  rw [isMarchaudMap_iff, Dynamics.hasClosedGraphSetValued_iff_forall_isOuterSemicontinuousAt,
    Dynamics.isLocallyBoundedSetValued_iff_on_univ, Dynamics.isLocallyBoundedSetValuedOn_iff]
  exact ⟨fun z ↦ (h.2.1 z).1, fun z ↦ (h.2.1 z).2.2.1,
    fun z ↦ (h.2.2 z).isOuterSemicontinuousAt (h.2.1 z).2.1,
    fun z _ ↦ ((h.2.2 z).isLocallyBounded_univ_iff_isBounded).mpr (h.2.1 z).2.2.2⟩

/-- On finite-dimensional `EuclideanSpace ℝ (Fin m)`, `IsLureFeedbackAssump1` is equivalent to
set-valued monotonicity together with `ODE.IsMarchaudMap`. -/
theorem isLureFeedbackAssump1_iff_isSetMonotone_and_isMarchaudMap {m : ℕ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))} :
    IsLureFeedbackAssump1 𝓕 ↔ MonotoneOperator.IsSetMonotone 𝓕 ∧ IsMarchaudMap 𝓕 := by
  refine ⟨fun h ↦ ⟨h.isSetMonotone, h.isMarchaudMap⟩, fun ⟨hmono, hM⟩ ↦ ?_⟩
  refine ⟨hmono, fun z ↦ ⟨hM.nonempty z, hM.isClosed_apply z, hM.convex z,
    (hM.isCompact_apply z).isBounded⟩, fun z ↦ ?_⟩
  rw [Dynamics.isUpperSemicontinuousSetValuedAt_iff]
  exact fun ν hν ↦ hM.exists_delta_subset_thickening z hν

/-- Uniform state-Lipschitz continuity assumption on `f₁` and `f₂` with positive Lipschitz
constants `L₁ > 0` and `L₂ > 0`. -/
def IsLureLipschitzAssump2 {n r l : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ)
    (L₁ L₂ : ℝ) : Prop :=
  0 < L₁ ∧ 0 < L₂ ∧
    (∀ x₁ x₂ u, ‖f₁ x₁ u - f₁ x₂ u‖ ≤ L₁ * ‖x₁ - x₂‖) ∧
    ∀ x₁ x₂ u, ‖euclideanCLM (f₂ x₁ u - f₂ x₂ u)‖ ≤ L₂ * ‖x₁ - x₂‖

/-- Definitional unfolding of `IsLureLipschitzAssump2`. -/
theorem isLureLipschitzAssump2_def {n r l : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ)
    (L₁ L₂ : ℝ) :
    IsLureLipschitzAssump2 f₁ f₂ L₁ L₂ =
      (0 < L₁ ∧ 0 < L₂ ∧
        (∀ x₁ x₂ u, ‖f₁ x₁ u - f₁ x₂ u‖ ≤ L₁ * ‖x₁ - x₂‖) ∧
        ∀ x₁ x₂ u, ‖euclideanCLM (f₂ x₁ u - f₂ x₂ u)‖ ≤ L₂ * ‖x₁ - x₂‖) := by
  rfl

/-- Characterization of `IsLureLipschitzAssump2`. -/
@[grind =]
theorem isLureLipschitzAssump2_iff {n r l : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {L₁ L₂ : ℝ} :
    IsLureLipschitzAssump2 f₁ f₂ L₁ L₂ ↔
      0 < L₁ ∧ 0 < L₂ ∧
        (∀ x₁ x₂ u, ‖f₁ x₁ u - f₁ x₂ u‖ ≤ L₁ * ‖x₁ - x₂‖) ∧
        ∀ x₁ x₂ u, ‖euclideanCLM (f₂ x₁ u - f₂ x₂ u)‖ ≤ L₂ * ‖x₁ - x₂‖ :=
  Iff.rfl

/-- Uniform norm bound `‖θ t x u‖ ≤ L₃` with `L₃ > 0` on the unknown parameter/perturbation `θ`. -/
def IsLureUncertaintyAssump3 {n r l : ℕ}
    (θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l))
    (L₃ : ℝ) : Prop :=
  0 < L₃ ∧ ∀ t x u, ‖θ t x u‖ ≤ L₃

/-- Definitional unfolding of `IsLureUncertaintyAssump3`. -/
theorem isLureUncertaintyAssump3_def {n r l : ℕ}
    (θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l))
    (L₃ : ℝ) :
    IsLureUncertaintyAssump3 θ L₃ = (0 < L₃ ∧ ∀ t x u, ‖θ t x u‖ ≤ L₃) := by rfl

/-- Characterization of `IsLureUncertaintyAssump3`. -/
@[grind =]
theorem isLureUncertaintyAssump3_iff {n r l : ℕ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {L₃ : ℝ} :
    IsLureUncertaintyAssump3 θ L₃ ↔ 0 < L₃ ∧ ∀ t x u, ‖θ t x u‖ ≤ L₃ := Iff.rfl

/-- Parameterized observer LMI, passivity matching, and uncertainty matching conditions for a
general scalar weight `γ` and strict dissipation margin `ε > 0`. -/
@[expose] def IsLureObserverLMIAssump4With {n m p r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin p) (Fin n) ℝ)
    (f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ)
    (γ ε : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ) : Prop :=
  0 < ε ∧ P.PosDef ∧
    P * (A - L * F) + (A - L * F)ᵀ * P + γ • P ^ 2 + γ • 1 + ε • 1 ≤ 0 ∧
    Bᵀ * P = C - K * F ∧ ∀ x u, (f₂ x u)ᵀ * P = h x u * F

/-- Definitional unfolding of `IsLureObserverLMIAssump4With`. -/
theorem isLureObserverLMIAssump4With_def {n m p r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin p) (Fin n) ℝ)
    (f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ)
    (γ ε : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ) :
    IsLureObserverLMIAssump4With A B C F f₂ γ ε P L K h =
      (0 < ε ∧ P.PosDef ∧
        P * (A - L * F) + (A - L * F)ᵀ * P + γ • P ^ 2 + γ • 1 + ε • 1 ≤ 0 ∧
        Bᵀ * P = C - K * F ∧ ∀ x u, (f₂ x u)ᵀ * P = h x u * F) := by rfl

/-- Characterization of `IsLureObserverLMIAssump4With`. -/
@[grind =]
theorem isLureObserverLMIAssump4With_iff {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {F : Matrix (Fin p) (Fin n) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {γ ε : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ} :
    IsLureObserverLMIAssump4With A B C F f₂ γ ε P L K h ↔
      0 < ε ∧ P.PosDef ∧
        P * (A - L * F) + (A - L * F)ᵀ * P + γ • P ^ 2 + γ • 1 + ε • 1 ≤ 0 ∧
        Bᵀ * P = C - K * F ∧ ∀ x u, (f₂ x u)ᵀ * P = h x u * F := Iff.rfl

/-- Observer LMI, passivity matching, and uncertainty matching conditions at the Lipschitz gain
`γ = L₁ + L₂ * L₃`. -/
@[expose] def IsLureObserverLMIAssump4 {n m p r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin p) (Fin n) ℝ)
    (f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ)
    (L₁ L₂ L₃ ε : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ) : Prop :=
  IsLureObserverLMIAssump4With A B C F f₂ (L₁ + L₂ * L₃) ε P L K h

/-- Definitional unfolding of `IsLureObserverLMIAssump4`. -/
theorem isLureObserverLMIAssump4_def {n m p r l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin p) (Fin n) ℝ)
    (f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ)
    (L₁ L₂ L₃ ε : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ) :
    IsLureObserverLMIAssump4 A B C F f₂ L₁ L₂ L₃ ε P L K h =
      IsLureObserverLMIAssump4With A B C F f₂ (L₁ + L₂ * L₃) ε P L K h := by rfl

/-- Characterization of `IsLureObserverLMIAssump4`. -/
@[simp, grind =]
theorem isLureObserverLMIAssump4_iff {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {F : Matrix (Fin p) (Fin n) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {L₁ L₂ L₃ ε : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ} :
    IsLureObserverLMIAssump4 A B C F f₂ L₁ L₂ L₃ ε P L K h ↔
      IsLureObserverLMIAssump4With A B C F f₂ (L₁ + L₂ * L₃) ε P L K h := Iff.rfl

/-- Under `IsLureObserverLMIAssump4With`, the uncertainty input matrix factors explicitly as
`f₂ x u = P⁻¹ * Fᵀ * (h x u)ᵀ`. -/
theorem IsLureObserverLMIAssump4With.f2_eq_inv_mul_transpose_mul {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {F : Matrix (Fin p) (Fin n) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {γ ε : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    (hAssump : IsLureObserverLMIAssump4With A B C F f₂ γ ε P L K h)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin r)) :
    f₂ x u = P⁻¹ * Fᵀ * (h x u)ᵀ := by
  have hP : P.PosDef := hAssump.2.1
  have hPf2 : P * f₂ x u = Fᵀ * (h x u)ᵀ := by
    have ht := congrArg Matrix.transpose (hAssump.2.2.2.2 x u)
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP.isHermitian.isSymm.eq] at ht
  have hP_inv : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  calc f₂ x u
      = (P⁻¹ * P) * f₂ x u := by rw [hP_inv, Matrix.one_mul]
    _ = P⁻¹ * (P * f₂ x u) := Matrix.mul_assoc P⁻¹ P (f₂ x u)
    _ = P⁻¹ * Fᵀ * (h x u)ᵀ := by rw [hPf2, ← Matrix.mul_assoc]

/-- Under `IsLureObserverLMIAssump4With`, the Euclidean range of `f₂ x u` is contained in the
Euclidean range of `P⁻¹ * Fᵀ` for every `(x, u)`. -/
theorem IsLureObserverLMIAssump4With.range_f2_subset {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {γ ε : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    (hAssump : IsLureObserverLMIAssump4With A B C F f₂ γ ε P L K h)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin r)) :
    Set.range (euclideanCLM (f₂ x u)) ⊆ Set.range (euclideanCLM (P⁻¹ * Fᵀ)) := by
  rintro _ ⟨v, rfl⟩
  rw [hAssump.f2_eq_inv_mul_transpose_mul x u, euclideanCLM_mul_apply]
  exact ⟨(euclideanCLM (h x u)ᵀ) v, rfl⟩

/-- Monotone feedback passivity inequality: if `𝓕` is monotone, `P` is symmetric,
`Bᵀ * P = C - K * F`, `ω ∈ -𝓕 (C x)`, and `ωTilde ∈ -𝓕 (C xTilde - K (F (xTilde - x)))`, then
`⟪P B (ωTilde - ω), xTilde - x⟫_ℝ ≤ 0`. -/
theorem inner_pb_sub_nonpos_of_isSetMonotone {n m p : ℕ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ} {x xTilde : EuclideanSpace ℝ (Fin n)}
    {ω ωTilde : EuclideanSpace ℝ (Fin m)}
    (h𝓕 : MonotoneOperator.IsSetMonotone 𝓕) (hP : P.IsSymm) (hBTP : Bᵀ * P = C - K * F)
    (hω : ω ∈ -𝓕 (euclideanCLM C x))
    (hωTilde : ωTilde ∈ -𝓕 (euclideanCLM C xTilde - euclideanCLM K (euclideanCLM F (xTilde - x)))) :
    inner ℝ (euclideanCLM P (euclideanCLM B (ωTilde - ω))) (xTilde - x) ≤ 0 := by
  have hmono := h𝓕 (Set.mem_neg.mp hωTilde) (Set.mem_neg.mp hω)
  have harg :
      (euclideanCLM C xTilde - euclideanCLM K (euclideanCLM F (xTilde - x))) - euclideanCLM C x =
        euclideanCLM (Bᵀ * P) (xTilde - x) := by
    calc (euclideanCLM C xTilde - euclideanCLM K (euclideanCLM F (xTilde - x))) - euclideanCLM C x
        = (euclideanCLM C xTilde - euclideanCLM C x) -
            euclideanCLM K (euclideanCLM F (xTilde - x)) :=
            sub_right_comm _ _ _
      _ = euclideanCLM C (xTilde - x) - euclideanCLM (K * F) (xTilde - x) := by
            rw [← map_sub, euclideanCLM_mul_apply]
      _ = euclideanCLM (C - K * F) (xTilde - x) := by
            rw [euclideanCLM_sub, sub_apply]
      _ = euclideanCLM (Bᵀ * P) (xTilde - x) := by rw [← hBTP]
  have hneg : -ωTilde - -ω = -(ωTilde - ω) := by abel
  rw [harg, hneg, inner_neg_right] at hmono
  have htrans :
      inner ℝ (euclideanCLM P (euclideanCLM B (ωTilde - ω))) (xTilde - x) =
        inner ℝ (euclideanCLM (Bᵀ * P) (xTilde - x)) (ωTilde - ω) := by
    rw [← euclideanCLM_mul_apply, inner_euclideanCLM_left, Matrix.transpose_mul,
      hP.eq, real_inner_comm]
  linarith

/-- Quadratic Lyapunov bound from the observer linear matrix inequality: if `P` is symmetric and
`P * (A - L * F) + (A - L * F)ᵀ * P + γ • P ^ 2 + γ • 1 + ε • 1 ≤ 0`, then for every error vector
`e`, `2 * ⟪P ((A - L * F) e), e⟫_ℝ + γ * (‖e‖ ^ 2 + ‖P e‖ ^ 2) ≤ -ε * ‖e‖ ^ 2`. -/
theorem lmi_quadratic_bound {n p : ℕ}
    {A P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {F : Matrix (Fin p) (Fin n) ℝ} {γ ε : ℝ} (hP : P.IsSymm)
    (hLMI : P * (A - L * F) + (A - L * F)ᵀ * P + γ • P ^ 2 + γ • 1 + ε • 1 ≤ 0)
    (e : EuclideanSpace ℝ (Fin n)) :
    2 * inner ℝ (euclideanCLM P (euclideanCLM (A - L * F) e)) e +
      γ * (‖e‖ ^ 2 + ‖(euclideanCLM P) e‖ ^ 2) ≤ -ε * ‖e‖ ^ 2 := by
  have hquad := inner_euclideanCLM_nonpos_of_le_zero hLMI e
  simp only [euclideanCLM_add, euclideanCLM_smul, euclideanCLM_one,
    add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hquad
  have ht1 :
      inner ℝ ((euclideanCLM (P * (A - L * F))) e) e =
        inner ℝ (euclideanCLM P (euclideanCLM (A - L * F) e)) e := by
    rw [euclideanCLM_mul_apply]
  have ht2 :
      inner ℝ ((euclideanCLM ((A - L * F)ᵀ * P)) e) e =
        inner ℝ (euclideanCLM P (euclideanCLM (A - L * F) e)) e := by
    rw [inner_euclideanCLM_left, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
      euclideanCLM_mul_apply, real_inner_comm]
  have ht3 : inner ℝ (euclideanCLM (P ^ 2) e) e = ‖(euclideanCLM P) e‖ ^ 2 := by
    rw [sq, euclideanCLM_mul_apply, inner_euclideanCLM_left, hP.eq,
      real_inner_self_eq_norm_sq]
  rw [ht1, ht2, ht3] at hquad
  linarith

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness on `Fin 2` -/

private lemma isSetMonotone_euclideanSetValuedSgn (m : ℕ) :
    MonotoneOperator.IsSetMonotone (euclideanSetValuedSgn (ι := Fin m)) := by
  intro x y u v hu hv
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  obtain ⟨hu_le, hu_mul⟩ := mem_setValuedSgn_iff.mp (hu i)
  obtain ⟨hv_le, hv_mul⟩ := mem_setValuedSgn_iff.mp (hv i)
  have hxv : x i * v i ≤ |x i| := by
    calc x i * v i ≤ |x i * v i| := le_abs_self _
      _ = |x i| * |v i| := abs_mul (x i) (v i)
      _ ≤ |x i| * 1 := mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)
      _ = |x i| := mul_one _
  have hyu : y i * u i ≤ |y i| := by
    calc y i * u i ≤ |y i * u i| := le_abs_self _
      _ = |y i| * |u i| := abs_mul (y i) (u i)
      _ ≤ |y i| * 1 := mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
      _ = |y i| := mul_one _
  change 0 ≤ (u i - v i) * (x i - y i)
  nlinarith

/-- Joint intended-domain consistency witness on `EuclideanSpace ℝ (Fin 2)` showing that all four
standing assumptions (`IsLureFeedbackAssump1`, `IsLureLipschitzAssump2`,
`IsLureUncertaintyAssump3`, and `IsLureObserverLMIAssump4`) hold simultaneously for a genuinely
set-valued Lur'e system driven by `ODE.euclideanSetValuedSgn`. -/
theorem exists_lureAssumptions_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (F : Matrix (Fin 1) (Fin 2) ℝ)
      (𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 1) ℝ)
      (θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (P : Matrix (Fin 2) (Fin 2) ℝ) (L : Matrix (Fin 2) (Fin 1) ℝ)
      (K : Matrix (Fin 1) (Fin 1) ℝ)
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
      F.HasFullRowRank ∧
      (∃ y₁ ∈ 𝓕 0, ∃ y₂ ∈ 𝓕 0, y₁ ≠ y₂) ∧
      IsLureFeedbackAssump1 𝓕 ∧
      IsLureLipschitzAssump2 f₁ f₂ 1 1 ∧
      IsLureUncertaintyAssump3 θ 1 ∧
      IsLureObserverLMIAssump4 A B C F f₂ 1 1 1 1 P L K h := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let 𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := euclideanSetValuedSgn
  let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun x _ ↦ x
  let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun _ _ ↦ Matrix.of ![![1], ![0]]
  let θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ ↦ 0
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L : Matrix (Fin 2) (Fin 1) ℝ := 0
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ 1
  have hF : F.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y 0, 0], ?_⟩
    ext i; fin_cases i
    simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hSetVal : ∃ y₁ ∈ 𝓕 0, ∃ y₂ ∈ 𝓕 0, y₁ ≠ y₂ := by
    refine ⟨WithLp.toLp 2 ![-1], ?_, WithLp.toLp 2 ![1], ?_, ?_⟩
    · intro i; fin_cases i; simp
    · intro i; fin_cases i; simp
    · intro heq
      have h0 := congrFun (congrArg WithLp.ofLp heq) 0
      norm_num at h0
  have hA1 : IsLureFeedbackAssump1 𝓕 :=
    isLureFeedbackAssump1_iff_isSetMonotone_and_isMarchaudMap.mpr
      ⟨isSetMonotone_euclideanSetValuedSgn 1, isMarchaudMap_euclideanSetValuedSgn⟩
  have hA2 : IsLureLipschitzAssump2 f₁ f₂ 1 1 :=
    ⟨zero_lt_one, zero_lt_one, fun x₁ x₂ _ ↦ by simp [f₁],
      fun x₁ x₂ _ ↦ by simp [f₂]⟩
  have hA3 : IsLureUncertaintyAssump3 θ 1 := ⟨zero_lt_one, fun _ _ _ ↦ by simp [θ]⟩
  have hLMI :
      P * (A - L * F) + (A - L * F)ᵀ * P + (1 + 1 * 1 : ℝ) • P ^ 2 +
        (1 + 1 * 1 : ℝ) • 1 + (1 : ℝ) • 1 ≤ 0 := by
    have hEq :
        P * (A - L * F) + (A - L * F)ᵀ * P + (1 + 1 * 1 : ℝ) • P ^ 2 +
          (1 + 1 * 1 : ℝ) • 1 + (1 : ℝ) • 1 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, P, L, F] <;> norm_num
    rw [hEq, Matrix.le_iff, zero_sub, neg_neg]
    exact Matrix.PosDef.one.posSemidef
  have hBTP : Bᵀ * P = C - K * F := by
    ext i j
    fin_cases i; fin_cases j <;> simp [B, P, C, K, F]
  have hf2P : ∀ x u, (f₂ x u)ᵀ * P = h x u * F := fun _ _ ↦ by
    ext i j
    fin_cases i; fin_cases j <;> simp [f₂, P, h, F]
  exact ⟨A, B, C, F, 𝓕, f₁, f₂, θ, P, L, K, h, hF, hSetVal, hA1, hA2, hA3,
    zero_lt_one, Matrix.PosDef.one, hLMI, hBTP, hf2P⟩

end LurePlantAndAssumptions

end Papers.arxiv_2303_18052
