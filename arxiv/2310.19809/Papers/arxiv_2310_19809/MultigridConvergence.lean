module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncai He, Xinliang Liu, Jinchao Xu, "MgNO:
   Efficient Parameterization of Linear Operators via Multigrid", arXiv:2310.19809 (v1),
   https://arxiv.org/abs/2310.19809v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19809.MultigridConv
public import PaperLib.NumericalAnalysis.LinearAlgebra.MultiplicativeSchwarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.RitzProjection

/-!
# Multilevel `A`-Energy Contraction and Xu–Zikatanov Convergence (`arXiv:2310.19809v1`)

This module formalizes the recursive multilevel matrix preconditioner hierarchy `MgMatrixLevels`,
Backslash-cycle factorization `mgBackslashW`, and callback-free Xu–Zikatanov
multiplicative-Schwarz V-cycle convergence theorem (`\|u - W_{Mg}(A * u)\|_A ≤ (1 - 1 / c) \|u\|_A`
with respect to canonical `Matrix.energyNorm`) together with geometric `l`-step iterative decay
and a non-degenerate two-level `Fin 2 → Fin 1` witness for Juncai He, Xinliang Liu, and Jinchao
Xu, *MgNO: Efficient Parameterization of Linear Operators via Multigrid* (`arXiv:2310.19809v1`),
under standard Lean axioms.

## Main declarations

- **Two-level Galerkin preconditioner algebra** (using `Matrix.energyNorm`):
  `Papers.arxiv_2310_19809.mgTwoLevelPrecond`,
  `Papers.arxiv_2310_19809.one_sub_mgTwoLevelPrecond_mul`,
  `Papers.arxiv_2310_19809.one_sub_mgTwoLevelPrecond_eq_amg`,
  `Papers.arxiv_2310_19809.energyQuad_one_sub_coarsePrecond`,
  `Papers.arxiv_2310_19809.energyQuad_mgTwoLevelPrecond_error_le`.
- **Multilevel matrix hierarchy and grid-to-matrix bridge**:
  `Papers.arxiv_2310_19809.MgMatrixLevels`, `Papers.arxiv_2310_19809.mgMatrixIterSolve`,
  `Papers.arxiv_2310_19809.GridIdx`, `Papers.arxiv_2310_19809.grid2DFlatEquiv`,
  `Papers.arxiv_2310_19809.grid2DLinToMatrix`,
  `Papers.arxiv_2310_19809.grid2DFlatEquiv_iterSolve`.
- **Xu–Zikatanov multilevel V-cycle convergence (`eqn:mg_converge`)**:
  `Papers.arxiv_2310_19809.mgBackslashW`,
  `Papers.arxiv_2310_19809.MgMatrixLevels.IsSymmetricHierarchy`,
  `Papers.arxiv_2310_19809.MgMatrixLevels.downSmoothers`,
  `Papers.arxiv_2310_19809.MgMatrixLevels.precond_eq_mgBackslashW`,
  `Papers.arxiv_2310_19809.MgMatrixLevels.energyNorm_sub_precond_mulVec_le`,
  `Papers.arxiv_2310_19809.MgMatrixLevels.energyNorm_sub_precond_mulVec_le_of_exactCoarsest`,
  `Papers.arxiv_2310_19809.MgMatrixLevels.energyNorm_sub_mgMatrixIterSolve_le`,
  `Papers.arxiv_2310_19809.exists_xuZikatanov_vCycle_fin_two`.

## Source correspondence

- `NOwNeuron.tex` (Section 3.1,
  lines 137--144) and `Appendix_Approx.tex` (Section B `\label{alg:mgnet}`).
-/

public section

namespace Papers.arxiv_2310_19809

open scoped Matrix

/-! ### 1. Exact Two-Level Galerkin Identities and `Matrix.energyNorm` Contraction Helpers -/

section EnergyNormAndTwoLevel

private theorem energyNorm_le_of_energyQuad_le {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {v u : I → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hq : Matrix.energyQuad A v ≤ r ^ 2 * Matrix.energyQuad A u) :
    A.energyNorm (WithLp.toLp 2 v) ≤ r * A.energyNorm (WithLp.toLp 2 u) := by
  rw [Matrix.energyNorm_eq_sqrt_energyQuad, Matrix.energyNorm_eq_sqrt_energyQuad]
  calc Real.sqrt (Matrix.energyQuad A v)
    _ ≤ Real.sqrt (r ^ 2 * Matrix.energyQuad A u) := Real.sqrt_le_sqrt hq
    _ = r * Real.sqrt (Matrix.energyQuad A u) := by
          rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

section TwoLevelAlgebra

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [CommRing R]

/-- Fine-level preconditioner matrix combining pre-smoothing `B_pre`, Galerkin coarse-grid
preconditioner `W_c` (`P * W_c * Pᵀ`), and post-smoothing `B_post`. -/
def mgTwoLevelPrecond (A B_pre B_post : Matrix I I R) (P : Matrix I J R)
    (W_c : Matrix J J R) : Matrix I I R :=
  let W₁ := B_pre + P * W_c * Pᵀ * (1 - A * B_pre)
  W₁ + B_post * (1 - A * W₁)

theorem mgTwoLevelPrecond_def (A B_pre B_post : Matrix I I R) (P : Matrix I J R)
    (W_c : Matrix J J R) :
    mgTwoLevelPrecond A B_pre B_post P W_c =
      let W₁ := B_pre + P * W_c * Pᵀ * (1 - A * B_pre)
      W₁ + B_post * (1 - A * W₁) := by rfl

/-- Multiplicative error-propagation factorization for a two-level / recursive fine-level cycle:
`1 - W_f * A = (1 - B_post * A) * (1 - P * W_c * Pᵀ * A) * (1 - B_pre * A)`. -/
theorem one_sub_mgTwoLevelPrecond_mul (A B_pre B_post : Matrix I I R) (P : Matrix I J R)
    (W_c : Matrix J J R) :
    1 - mgTwoLevelPrecond A B_pre B_post P W_c * A =
      (1 - B_post * A) * (1 - P * W_c * Pᵀ * A) * (1 - B_pre * A) := by
  rw [mgTwoLevelPrecond_def]; dsimp only
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Exact decomposition of an inexact coarse-grid error operator `1 - P * W_c * Pᵀ * A` into the
exact Galerkin two-grid error propagator `amgErrorPropagation Pᵀ A P` plus prolonged coarse error
`P * (1 - W_c * A_c) * A_c⁻¹ * Pᵀ * A`. -/
theorem one_sub_coarsePrecond_eq [DecidableEq J] {A : Matrix I I R} {P : Matrix I J R}
    (hAc : IsUnit (Matrix.amgCoarseMatrix Pᵀ A P)) (W_c : Matrix J J R) :
    1 - P * W_c * Pᵀ * A =
      Matrix.amgErrorPropagation Pᵀ A P +
        P * (1 - W_c * Matrix.amgCoarseMatrix Pᵀ A P) *
          (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹ * Pᵀ * A := by
  set A_c := Matrix.amgCoarseMatrix Pᵀ A P
  have hinv : A_c * A_c⁻¹ = 1 := Matrix.mul_nonsing_inv _ (A_c.isUnit_iff_isUnit_det.mp hAc)
  have hexp : P * (1 - W_c * A_c) * A_c⁻¹ * Pᵀ * A =
      P * A_c⁻¹ * Pᵀ * A - P * W_c * Pᵀ * A := by
    calc P * (1 - W_c * A_c) * A_c⁻¹ * Pᵀ * A
      _ = P * A_c⁻¹ * Pᵀ * A - P * W_c * (A_c * A_c⁻¹) * Pᵀ * A := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = P * A_c⁻¹ * Pᵀ * A - P * W_c * Pᵀ * A := by rw [hinv, Matrix.mul_one]
  rw [hexp, Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def]
  dsimp only [A_c]; abel

/-- Recursive multilevel error-propagation formula expressing `1 - W_f * A` in terms of
pre-smoothing, `amgErrorPropagation`, coarse error `1 - W_c * A_c`, and post-smoothing. -/
theorem one_sub_mgTwoLevelPrecond_eq_amg [DecidableEq J] {A : Matrix I I R}
    (B_pre B_post : Matrix I I R) {P : Matrix I J R}
    (hAc : IsUnit (Matrix.amgCoarseMatrix Pᵀ A P)) (W_c : Matrix J J R) :
    1 - mgTwoLevelPrecond A B_pre B_post P W_c * A =
      (1 - B_post * A) *
        (Matrix.amgErrorPropagation Pᵀ A P +
          P * (1 - W_c * Matrix.amgCoarseMatrix Pᵀ A P) *
            (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹ * Pᵀ * A) *
        (1 - B_pre * A) := by
  rw [one_sub_mgTwoLevelPrecond_mul, one_sub_coarsePrecond_eq hAc]

end TwoLevelAlgebra

section TwoLevelEnergy

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Exact multilevel `A`-energy Pythagorean decomposition: for symmetric `A` and invertible
Galerkin coarse matrix `A_c = Pᵀ * A * P`, the `A`-energy of `(1 - P * W_c * Pᵀ * A) *ᵥ v` splits
orthogonally into the exact two-grid propagated energy plus the `A_c`-energy of the coarse error
`(1 - W_c * A_c) *ᵥ (A_c⁻¹ *ᵥ (Pᵀ *ᵥ (A *ᵥ v)))`. -/
theorem energyQuad_one_sub_coarsePrecond {A : Matrix I I ℝ} (hA : A.IsSymm) {P : Matrix I J ℝ}
    (hAc : IsUnit (Matrix.amgCoarseMatrix Pᵀ A P)) (W_c : Matrix J J ℝ) (v : I → ℝ) :
    Matrix.energyQuad A ((1 - P * W_c * Pᵀ * A) *ᵥ v) =
      Matrix.energyQuad A (Matrix.amgErrorPropagation Pᵀ A P *ᵥ v) +
        Matrix.energyQuad (Matrix.amgCoarseMatrix Pᵀ A P)
          ((1 - W_c * Matrix.amgCoarseMatrix Pᵀ A P) *ᵥ
            ((Matrix.amgCoarseMatrix Pᵀ A P)⁻¹ *ᵥ (Pᵀ *ᵥ (A *ᵥ v)))) := by
  set E := Matrix.amgErrorPropagation Pᵀ A P
  set A_c := Matrix.amgCoarseMatrix Pᵀ A P
  set w_c : J → ℝ := A_c⁻¹ *ᵥ (Pᵀ *ᵥ (A *ᵥ v))
  set z : J → ℝ := (1 - W_c * A_c) *ᵥ w_c
  have hvec : (1 - P * W_c * Pᵀ * A) *ᵥ v = E *ᵥ v + P *ᵥ z := by
    rw [one_sub_coarsePrecond_eq hAc W_c, Matrix.add_mulVec]; congr 1
    simp only [z, w_c, A_c, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have horth1 : dotProduct (P *ᵥ z) (A *ᵥ (E *ᵥ v)) = 0 := by
    calc dotProduct (P *ᵥ z) (A *ᵥ (E *ᵥ v))
      _ = dotProduct z (Pᵀ *ᵥ (A *ᵥ (E *ᵥ v))) := by
            rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
      _ = dotProduct z ((Pᵀ * A * E) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.restriction_mul_mul_amgErrorPropagation hAc, Matrix.zero_mulVec,
              dotProduct_zero]
  have horth2 : dotProduct (E *ᵥ v) (A *ᵥ (P *ᵥ z)) = 0 := by
    calc dotProduct (E *ᵥ v) (A *ᵥ (P *ᵥ z))
      _ = dotProduct (A *ᵥ (P *ᵥ z)) (E *ᵥ v) := dotProduct_comm _ _
      _ = dotProduct (P *ᵥ z) (Aᵀ *ᵥ (E *ᵥ v)) := by
            rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
      _ = dotProduct (P *ᵥ z) (A *ᵥ (E *ᵥ v)) := by rw [hA.eq]
      _ = 0 := horth1
  have hPz : dotProduct (P *ᵥ z) (A *ᵥ (P *ᵥ z)) = Matrix.energyQuad A_c z := by
    rw [Matrix.energyQuad_apply, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp only [A_c, Matrix.amgCoarseMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hvec, Matrix.energyQuad_apply, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, horth1, horth2, hPz, add_zero, zero_add, ← Matrix.energyQuad_apply]

/-- Whenever `A` is positive definite, `P.mulVec` is injective, and `W_c` does not expand the
Galerkin coarse `A_c`-energy (`δ_c ≤ 1`), `1 - P * W_c * Pᵀ * A` is `A`-energy nonexpansive. -/
theorem energyQuad_one_sub_coarsePrecond_le {A : Matrix I I ℝ} (hA : A.PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) {W_c : Matrix J J ℝ} {δ_c : ℝ}
    (hδ : δ_c ≤ 1)
    (hWc : ∀ z : J → ℝ,
      Matrix.energyQuad (Matrix.amgCoarseMatrix Pᵀ A P)
        ((1 - W_c * Matrix.amgCoarseMatrix Pᵀ A P) *ᵥ z) ≤
        δ_c * Matrix.energyQuad (Matrix.amgCoarseMatrix Pᵀ A P) z)
    (v : I → ℝ) :
    Matrix.energyQuad A ((1 - P * W_c * Pᵀ * A) *ᵥ v) ≤ Matrix.energyQuad A v := by
  have hSymm : A.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.isHermitian.eq
  have hAc_pd : (Matrix.amgCoarseMatrix Pᵀ A P).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_amgCoarseMatrix hA hP
  have hAc : IsUnit (Matrix.amgCoarseMatrix Pᵀ A P) := hAc_pd.isUnit
  set A_c := Matrix.amgCoarseMatrix Pᵀ A P
  set w_c : J → ℝ := A_c⁻¹ *ᵥ (Pᵀ *ᵥ (A *ᵥ v))
  have hzero := energyQuad_one_sub_coarsePrecond hSymm hAc 0 v
  simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.one_mulVec] at hzero
  rw [energyQuad_one_sub_coarsePrecond hSymm hAc W_c v, hzero]
  have hle1 := hWc w_c
  have hnn : 0 ≤ Matrix.energyQuad A_c w_c := hAc_pd.energyQuad_nonneg w_c
  nlinarith

/-- Inductive fine-level `A`-energy contraction bound: if `W_c` is `A_c`-energy nonexpansive and
the pre- and post-smoothers contract `energyQuad A` by `ρ_pre` and `ρ_post`, then
`1 - mgTwoLevelPrecond A B_pre B_post P W_c * A` contracts `energyQuad A` by `ρ_post * ρ_pre`. -/
theorem energyQuad_mgTwoLevelPrecond_error_le {A B_pre B_post : Matrix I I ℝ} (hA : A.PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) {W_c : Matrix J J ℝ} {δ_c : ℝ}
    (hδ : δ_c ≤ 1)
    (hWc : ∀ z : J → ℝ,
      Matrix.energyQuad (Matrix.amgCoarseMatrix Pᵀ A P)
        ((1 - W_c * Matrix.amgCoarseMatrix Pᵀ A P) *ᵥ z) ≤
        δ_c * Matrix.energyQuad (Matrix.amgCoarseMatrix Pᵀ A P) z)
    {ρ_pre ρ_post : ℝ} (hρ_post : 0 ≤ ρ_post)
    (hPre : ∀ x : I → ℝ, Matrix.energyQuad A ((1 - B_pre * A) *ᵥ x) ≤ ρ_pre * Matrix.energyQuad A x)
    (hPost : ∀ x : I → ℝ,
      Matrix.energyQuad A ((1 - B_post * A) *ᵥ x) ≤ ρ_post * Matrix.energyQuad A x)
    (e : I → ℝ) :
    Matrix.energyQuad A ((1 - mgTwoLevelPrecond A B_pre B_post P W_c * A) *ᵥ e) ≤
      (ρ_post * ρ_pre) * Matrix.energyQuad A e := by
  rw [one_sub_mgTwoLevelPrecond_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc Matrix.energyQuad A
        ((1 - B_post * A) *ᵥ ((1 - P * W_c * Pᵀ * A) *ᵥ ((1 - B_pre * A) *ᵥ e)))
    _ ≤ ρ_post * Matrix.energyQuad A ((1 - P * W_c * Pᵀ * A) *ᵥ ((1 - B_pre * A) *ᵥ e)) := hPost _
    _ ≤ ρ_post * Matrix.energyQuad A ((1 - B_pre * A) *ᵥ e) :=
          mul_le_mul_of_nonneg_left (energyQuad_one_sub_coarsePrecond_le hA hP hδ hWc _) hρ_post
    _ ≤ ρ_post * (ρ_pre * Matrix.energyQuad A e) := mul_le_mul_of_nonneg_left (hPre e) hρ_post
    _ = (ρ_post * ρ_pre) * Matrix.energyQuad A e := by ring

end TwoLevelEnergy

end EnergyNormAndTwoLevel

/-! ### 2. Multilevel Matrix Hierarchy, Solvers, and Grid-to-Matrix Bridge -/

section HierarchyAndBridge

/-- Multilevel matrix V-cycle / Backslash-cycle hierarchy indexed by degree-of-freedom count `d`. -/
inductive MgMatrixLevels : ℕ → Type
  | coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) : MgMatrixLevels d
  | fine {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
      (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) : MgMatrixLevels df

namespace MgMatrixLevels

/-- Finest-level system matrix `A¹` of a multilevel matrix hierarchy. -/
@[expose] def topA : {d : ℕ} → MgMatrixLevels d → Matrix (Fin d) (Fin d) ℝ
  | _, .coarsest A _ => A
  | _, .fine A _ _ _ _ => A
@[simp] theorem topA_coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) :
    (coarsest A W).topA = A := by rfl
@[simp] theorem topA_fine {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) :
    (fine A B_pre B_post P coarse).topA = A := by rfl

/-- Recursive multilevel preconditioner matrix `W_{Mg}`. -/
@[expose] def precond : {d : ℕ} → MgMatrixLevels d → Matrix (Fin d) (Fin d) ℝ
  | _, .coarsest _ W => W
  | _, .fine A B_pre B_post P coarse => mgTwoLevelPrecond A B_pre B_post P coarse.precond
@[simp] theorem precond_coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) :
    (coarsest A W).precond = W := by rfl
@[simp] theorem precond_fine {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) :
    (fine A B_pre B_post P coarse).precond = mgTwoLevelPrecond A B_pre B_post P coarse.precond := by
  rfl

/-- Multilevel cycle error matrix `1 - W_{Mg} * A¹`. -/
def errorMatrix {d : ℕ} (H : MgMatrixLevels d) : Matrix (Fin d) (Fin d) ℝ :=
  1 - H.precond * H.topA
theorem errorMatrix_def {d : ℕ} (H : MgMatrixLevels d) :
    H.errorMatrix = 1 - H.precond * H.topA := by rfl

/-- Number of grid levels `J ≥ 1` in `H`. -/
@[expose] def numLevels : {d : ℕ} → MgMatrixLevels d → ℕ
  | _, .coarsest _ _ => 1
  | _, .fine _ _ _ _ coarse => coarse.numLevels + 1
@[simp] theorem numLevels_coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) :
    (coarsest A W).numLevels = 1 := by rfl
@[simp] theorem numLevels_fine {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) :
    (fine A B_pre B_post P coarse).numLevels = coarse.numLevels + 1 := by rfl
theorem numLevels_pos {d : ℕ} (H : MgMatrixLevels d) : 0 < H.numLevels := by
  cases H <;> simp

/-- Every matrix hierarchy `MgMatrixLevels` has a nonzero number of levels (`0 < H.numLevels`). -/
instance instNeZeroNumLevels {d : ℕ} (H : MgMatrixLevels d) : NeZero H.numLevels :=
  ⟨Nat.ne_of_gt H.numLevels_pos⟩

/-- Degree-of-freedom count at the coarsest level of `H`. -/
@[expose] def coarsestDim : {d : ℕ} → MgMatrixLevels d → ℕ
  | d, .coarsest _ _ => d
  | _, .fine _ _ _ _ coarse => coarse.coarsestDim
@[simp] theorem coarsestDim_coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) :
    (coarsest A W).coarsestDim = d := by rfl
@[simp] theorem coarsestDim_fine {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) :
    (fine A B_pre B_post P coarse).coarsestDim = coarse.coarsestDim := by rfl

/-- Coarsest-level system matrix `A^J` of `H`. -/
@[expose] def coarsestA : {d : ℕ} → (H : MgMatrixLevels d) →
    Matrix (Fin H.coarsestDim) (Fin H.coarsestDim) ℝ
  | _, .coarsest A _ => A
  | _, .fine _ _ _ _ coarse => coarse.coarsestA
@[simp] theorem coarsestA_coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) :
    (coarsest A W).coarsestA = A := by rfl
@[simp] theorem coarsestA_fine {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) :
    (fine A B_pre B_post P coarse).coarsestA = coarse.coarsestA := by rfl

/-- Coarsest-level preconditioner / solver matrix `W^J` of `H`. -/
@[expose] def coarsestW : {d : ℕ} → (H : MgMatrixLevels d) →
    Matrix (Fin H.coarsestDim) (Fin H.coarsestDim) ℝ
  | _, .coarsest _ W => W
  | _, .fine _ _ _ _ coarse => coarse.coarsestW
@[simp] theorem coarsestW_coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) :
    (coarsest A W).coarsestW = W := by rfl
@[simp] theorem coarsestW_fine {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) :
    (fine A B_pre B_post P coarse).coarsestW = coarse.coarsestW := by rfl

/-- Dimension at level index `k : Fin H.numLevels` (with `k = 0` at the finest level). -/
@[expose] def levelDim : {d : ℕ} → (H : MgMatrixLevels d) → Fin H.numLevels → ℕ
  | d, .coarsest _ _, _ => d
  | df, .fine _ _ _ _ coarse, k => Fin.cases df (fun j ↦ coarse.levelDim j) k
@[simp] theorem levelDim_coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) (k : Fin 1) :
    (coarsest A W).levelDim k = d := by rfl
@[simp] theorem levelDim_fine_zero {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) :
    (fine A B_pre B_post P coarse).levelDim 0 = df := by rfl
@[simp] theorem levelDim_fine_succ {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) (j : Fin coarse.numLevels) :
    (fine A B_pre B_post P coarse).levelDim j.succ = coarse.levelDim j := by rfl

/-- Level operator matrix `A_k` at level `k : Fin H.numLevels`. -/
@[expose] def levelA : {d : ℕ} → (H : MgMatrixLevels d) → (k : Fin H.numLevels) →
    Matrix (Fin (H.levelDim k)) (Fin (H.levelDim k)) ℝ
  | _, .coarsest A _, _ => A
  | _, .fine A B_pre B_post P coarse, k =>
      Fin.cases (motive := fun i : Fin (coarse.numLevels + 1) ↦
        Matrix (Fin ((fine A B_pre B_post P coarse).levelDim i))
          (Fin ((fine A B_pre B_post P coarse).levelDim i)) ℝ)
        A (fun j ↦ coarse.levelA j) k
@[simp] theorem levelA_coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) (k : Fin 1) :
    (coarsest A W).levelA k = A := by rfl
@[simp] theorem levelA_fine_zero {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) :
    (fine A B_pre B_post P coarse).levelA 0 = A := by rfl
@[simp] theorem levelA_fine_succ {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) (j : Fin coarse.numLevels) :
    (fine A B_pre B_post P coarse).levelA j.succ = coarse.levelA j := by rfl

/-- Composite prolongation matrix `P_k : ℝ^{d_k} → ℝ^d` from level `k` to the finest grid. -/
@[expose] def levelProlong : {d : ℕ} → (H : MgMatrixLevels d) → (k : Fin H.numLevels) →
    Matrix (Fin d) (Fin (H.levelDim k)) ℝ
  | d, .coarsest _ _, _ => (1 : Matrix (Fin d) (Fin d) ℝ)
  | df, .fine A B_pre B_post P coarse, k =>
      Fin.cases (motive := fun i : Fin (coarse.numLevels + 1) ↦
        Matrix (Fin df) (Fin ((fine A B_pre B_post P coarse).levelDim i)) ℝ)
        (1 : Matrix (Fin df) (Fin df) ℝ) (fun j ↦ P * coarse.levelProlong j) k
@[simp] theorem levelProlong_coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) (k : Fin 1) :
    (coarsest A W).levelProlong k = (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
@[simp] theorem levelProlong_fine_zero {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) :
    (fine A B_pre B_post P coarse).levelProlong 0 = (1 : Matrix (Fin df) (Fin df) ℝ) := by rfl
@[simp] theorem levelProlong_fine_succ {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc) (j : Fin coarse.numLevels) :
    (fine A B_pre B_post P coarse).levelProlong j.succ = P * coarse.levelProlong j := by rfl

/-- Level smoother `B_k` across all levels, using `B₀` at the coarsest level. -/
@[expose] def levelPreSmoother : {d : ℕ} → (H : MgMatrixLevels d) →
    Matrix (Fin H.coarsestDim) (Fin H.coarsestDim) ℝ → (k : Fin H.numLevels) →
    Matrix (Fin (H.levelDim k)) (Fin (H.levelDim k)) ℝ
  | _, .coarsest _ _, B₀, _ => B₀
  | _, .fine A B_pre B_post P coarse, B₀, k =>
      Fin.cases (motive := fun i : Fin (coarse.numLevels + 1) ↦
        Matrix (Fin ((fine A B_pre B_post P coarse).levelDim i))
          (Fin ((fine A B_pre B_post P coarse).levelDim i)) ℝ)
        B_pre (fun j ↦ coarse.levelPreSmoother B₀ j) k
@[simp] theorem levelPreSmoother_coarsest {d : ℕ} (A W B₀ : Matrix (Fin d) (Fin d) ℝ)
    (k : Fin 1) : (coarsest A W).levelPreSmoother B₀ k = B₀ := by rfl
@[simp] theorem levelPreSmoother_fine_zero {df dc : ℕ}
    (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ) (P : Matrix (Fin df) (Fin dc) ℝ)
    (coarse : MgMatrixLevels dc)
    (B₀ : Matrix (Fin coarse.coarsestDim) (Fin coarse.coarsestDim) ℝ) :
    (fine A B_pre B_post P coarse).levelPreSmoother B₀ 0 = B_pre := by rfl
@[simp] theorem levelPreSmoother_fine_succ {df dc : ℕ}
    (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ) (P : Matrix (Fin df) (Fin dc) ℝ)
    (coarse : MgMatrixLevels dc)
    (B₀ : Matrix (Fin coarse.coarsestDim) (Fin coarse.coarsestDim) ℝ) (j : Fin coarse.numLevels) :
    (fine A B_pre B_post P coarse).levelPreSmoother B₀ j.succ =
      coarse.levelPreSmoother B₀ j := by rfl

/-- Symmetric Galerkin V-cycle hierarchy condition: equal pre/post smoothers `B_pre = B_post`,
full-rank prolongation `P.mulVec` injective, and Galerkin coarse matrix `A_c = Pᵀ * A * P` at
every fine level. -/
def IsSymmetricHierarchy : {d : ℕ} → MgMatrixLevels d → Prop
  | _, .coarsest _ _ => True
  | _, .fine A B_pre B_post P coarse =>
      B_pre = B_post ∧ Function.Injective P.mulVec ∧
        coarse.topA = Matrix.amgCoarseMatrix Pᵀ A P ∧ coarse.IsSymmetricHierarchy

@[simp] theorem isSymmetricHierarchy_coarsest {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) :
    (coarsest A W).IsSymmetricHierarchy := by trivial
@[simp] theorem isSymmetricHierarchy_fine {df dc : ℕ}
    (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ) (P : Matrix (Fin df) (Fin dc) ℝ)
    (coarse : MgMatrixLevels dc) :
    (fine A B_pre B_post P coarse).IsSymmetricHierarchy ↔
      B_pre = B_post ∧ Function.Injective P.mulVec ∧
        coarse.topA = Matrix.amgCoarseMatrix Pᵀ A P ∧ coarse.IsSymmetricHierarchy := by rfl

/-- Exact Galerkin identity `H.levelA k = (H.levelProlong k)ᵀ * H.topA * H.levelProlong k` across
all levels of a symmetric hierarchy. -/
theorem levelA_eq_galerkin {d : ℕ} {H : MgMatrixLevels d} (hH : H.IsSymmetricHierarchy)
    (k : Fin H.numLevels) :
    H.levelA k = (H.levelProlong k)ᵀ * H.topA * H.levelProlong k := by
  induction H with
  | @coarsest d0 A W =>
    change A = (1 : Matrix (Fin d0) (Fin d0) ℝ)ᵀ * A * (1 : Matrix (Fin d0) (Fin d0) ℝ)
    simp
  | @fine df dc A B_pre B_post P coarse ih =>
    rcases hH with ⟨_, _, hGal, hCoarse⟩
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · change A = (1 : Matrix (Fin df) (Fin df) ℝ)ᵀ * A * (1 : Matrix (Fin df) (Fin df) ℝ)
      simp
    · change coarse.levelA j =
          (P * coarse.levelProlong j)ᵀ * A * (P * coarse.levelProlong j)
      rw [ih hCoarse, hGal, Matrix.amgCoarseMatrix_def, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]

/-- Quadratic energy equivalence
`energyQuad H.topA (H.levelProlong k *ᵥ w) = energyQuad (H.levelA k) w`. -/
theorem energyQuad_levelProlong {d : ℕ} {H : MgMatrixLevels d} (hH : H.IsSymmetricHierarchy)
    (k : Fin H.numLevels) (w : Fin (H.levelDim k) → ℝ) :
    Matrix.energyQuad H.topA (H.levelProlong k *ᵥ w) = Matrix.energyQuad (H.levelA k) w := by
  rw [Matrix.energyQuad_apply, Matrix.energyQuad_apply, levelA_eq_galerkin hH k,
    ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Every level operator `H.levelA k` in a symmetric Galerkin hierarchy with `H.topA.PosDef` is
positive definite. -/
theorem posDef_levelA {d : ℕ} {H : MgMatrixLevels d} (hA : H.topA.PosDef)
    (hH : H.IsSymmetricHierarchy) (k : Fin H.numLevels) : (H.levelA k).PosDef := by
  induction H with
  | coarsest A W => change A.PosDef; exact hA
  | fine A B_pre B_post P coarse ih =>
    rcases hH with ⟨_, hP, hGal, hCoarse⟩
    have hA' : A.PosDef := hA
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · change A.PosDef; exact hA'
    · have hAc_pd : coarse.topA.PosDef := by
        rw [hGal]
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posDef_amgCoarseMatrix hA' hP
      exact ih hAc_pd hCoarse j

/-- Composite prolongation `(H.levelProlong k).mulVec` is injective at every level of `H`. -/
theorem levelProlong_mulVec_injective {d : ℕ} {H : MgMatrixLevels d}
    (hH : H.IsSymmetricHierarchy) (k : Fin H.numLevels) :
    Function.Injective (H.levelProlong k).mulVec := by
  induction H with
  | @coarsest d0 A W =>
    change Function.Injective (1 : Matrix (Fin d0) (Fin d0) ℝ).mulVec
    intro x y hxy; simpa using hxy
  | @fine df dc A B_pre B_post P coarse ih =>
    rcases hH with ⟨_, hP, _, hCoarse⟩
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · change Function.Injective (1 : Matrix (Fin df) (Fin df) ℝ).mulVec
      intro x y hxy; simpa using hxy
    · intro x y hxy
      change Fin (coarse.levelDim j) → ℝ at x y
      change (P * coarse.levelProlong j) *ᵥ x = (P * coarse.levelProlong j) *ᵥ y at hxy
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
      exact ih hCoarse j (hP hxy)

end MgMatrixLevels

/-- Matrix iterative solver sequence `u^{(0)} = u₀`,
`u^{(l+1)} = u^{(l)} + W_{Mg} (f - A u^{(l)})`. -/
def mgMatrixIterSolve {I : Type*} [Fintype I] (A W_Mg : Matrix I I ℝ) (f u₀ : I → ℝ) :
    ℕ → (I → ℝ)
  | 0 => u₀
  | l + 1 =>
      let u_l := mgMatrixIterSolve A W_Mg f u₀ l
      u_l + W_Mg *ᵥ (f - A *ᵥ u_l)

@[simp] theorem mgMatrixIterSolve_zero {I : Type*} [Fintype I] (A W_Mg : Matrix I I ℝ)
    (f u₀ : I → ℝ) : mgMatrixIterSolve A W_Mg f u₀ 0 = u₀ := by rfl

@[simp] theorem mgMatrixIterSolve_succ {I : Type*} [Fintype I] (A W_Mg : Matrix I I ℝ)
    (f u₀ : I → ℝ) (l : ℕ) :
    mgMatrixIterSolve A W_Mg f u₀ (l + 1) =
      mgMatrixIterSolve A W_Mg f u₀ l +
        W_Mg *ᵥ (f - A *ᵥ mgMatrixIterSolve A W_Mg f u₀ l) := by rfl

/-- Exact `l`-step error formula `u_star - u^{(l)} = (1 - W_{Mg} * A) ^ l *ᵥ (u_star - u₀)`. -/
theorem sub_mgMatrixIterSolve_eq {I : Type*} [Fintype I] [DecidableEq I]
    (A W_Mg : Matrix I I ℝ) (u_star u₀ : I → ℝ) (l : ℕ) :
    u_star - mgMatrixIterSolve A W_Mg (A *ᵥ u_star) u₀ l =
      ((1 - W_Mg * A) ^ l) *ᵥ (u_star - u₀) := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [mgMatrixIterSolve_succ]
    have hstep : u_star - (mgMatrixIterSolve A W_Mg (A *ᵥ u_star) u₀ k +
          W_Mg *ᵥ (A *ᵥ u_star - A *ᵥ mgMatrixIterSolve A W_Mg (A *ᵥ u_star) u₀ k)) =
        (1 - W_Mg * A) *ᵥ (u_star - mgMatrixIterSolve A W_Mg (A *ᵥ u_star) u₀ k) := by
      rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    rw [hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Flattened index type `(Fin h × Fin w) × Fin c` bridging `Grid2D h w c` to `Matrix` carriers. -/
abbrev GridIdx (h w c : ℕ) : Type := (Fin h × Fin w) × Fin c

/-- Canonical `ℝ`-linear equivalence flattening `Grid2D h w c` onto `GridIdx h w c → ℝ`. -/
def grid2DFlatEquiv (h w c : ℕ) : Grid2D h w c ≃ₗ[ℝ] (GridIdx h w c → ℝ) where
  toFun u idx := u idx.1 idx.2
  invFun v p k := v (p, k)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem grid2DFlatEquiv_apply (h w c : ℕ) (u : Grid2D h w c) (p : Fin h × Fin w)
    (k : Fin c) : grid2DFlatEquiv h w c u (p, k) = u p k := by rfl

@[simp] theorem grid2DFlatEquiv_symm_apply (h w c : ℕ) (v : GridIdx h w c → ℝ)
    (p : Fin h × Fin w) (k : Fin c) : (grid2DFlatEquiv h w c).symm v p k = v (p, k) := by rfl

/-- Flattening preserves the Frobenius inner product `grid2DInner` as `dotProduct`. -/
theorem dotProduct_grid2DFlatEquiv {h w c : ℕ} (u v : Grid2D h w c) :
    dotProduct (grid2DFlatEquiv h w c u) (grid2DFlatEquiv h w c v) = grid2DInner u v := by
  rw [grid2DInner_def]; simp only [dotProduct, Fintype.sum_prod_type, grid2DFlatEquiv_apply]

/-- Matrix representation of a linear operator on `Grid2D h w c` in the pixel-channel basis. -/
noncomputable def grid2DLinToMatrix {h w c : ℕ} (L : Grid2D h w c →ₗ[ℝ] Grid2D h w c) :
    Matrix (GridIdx h w c) (GridIdx h w c) ℝ :=
  LinearMap.toMatrix'
    ((grid2DFlatEquiv h w c).toLinearMap.comp (L.comp (grid2DFlatEquiv h w c).symm.toLinearMap))

@[simp] theorem grid2DLinToMatrix_mulVec {h w c : ℕ} (L : Grid2D h w c →ₗ[ℝ] Grid2D h w c)
    (u : Grid2D h w c) :
    grid2DLinToMatrix L *ᵥ grid2DFlatEquiv h w c u = grid2DFlatEquiv h w c (L u) := by
  unfold grid2DLinToMatrix; rw [LinearMap.toMatrix'_mulVec]; rfl

/-- Under `grid2DLinToMatrix`, `Matrix.energyQuad` equals `grid2DInner u (conv2D bc A u)`. -/
theorem energyQuad_conv2D_matrix {h w c : ℕ} (bc : BoundaryCond) (A : Kernel2D 3 3 c c)
    (u : Grid2D h w c) :
    Matrix.energyQuad (grid2DLinToMatrix (conv2DLM bc A)) (grid2DFlatEquiv h w c u) =
      grid2DInner u (conv2D bc A u) := by
  rw [Matrix.energyQuad_apply, grid2DLinToMatrix_mulVec, conv2DLM_apply,
    dotProduct_grid2DFlatEquiv]

/-- Exact correspondence between `MgCycleLevels.iterSolve` on `Grid2D h w c` and
`mgMatrixIterSolve` on flattened grid vectors. -/
theorem grid2DFlatEquiv_iterSolve {h w c : ℕ} (M : MgCycleLevels h w c)
    (f u₀ : Grid2D h w c) (l : ℕ) :
    grid2DFlatEquiv h w c (M.iterSolve f u₀ l) =
      mgMatrixIterSolve (grid2DLinToMatrix (conv2DLM M.topBcA M.topA))
        (grid2DLinToMatrix M.toLinearMap)
        (grid2DFlatEquiv h w c f) (grid2DFlatEquiv h w c u₀) l := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [MgCycleLevels.iterSolve_succ, M.eval_eq_add_evalZeroInit, map_add, ih,
      mgMatrixIterSolve_succ, ← M.toLinearMap_apply, ← grid2DLinToMatrix_mulVec]
    congr 2
    rw [map_sub, ← conv2DLM_apply, ← grid2DLinToMatrix_mulVec, ih]

end HierarchyAndBridge

/-! ### 3. Backslash-Cycle Factorization and Xu–Zikatanov V-Cycle Convergence -/

section XuZikatanovConvergence

section BackslashAlgebra

variable {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]

/-- Sequential multiplicative subspace-correction preconditioner matrix `mgBackslashW A Us`
whose error matrix satisfies `1 - mgBackslashW A (U :: Us) * A = (1 - W Us * A) * (1 - U * A)`. -/
def mgBackslashW (A : Matrix I I R) : List (Matrix I I R) → Matrix I I R
  | [] => 0
  | U :: Us =>
      let W := mgBackslashW A Us
      U + W - W * A * U

@[simp] theorem mgBackslashW_nil (A : Matrix I I R) : mgBackslashW A [] = 0 := by rfl

@[simp] theorem mgBackslashW_cons (A U : Matrix I I R) (Us : List (Matrix I I R)) :
    mgBackslashW A (U :: Us) =
      U + mgBackslashW A Us - mgBackslashW A Us * A * U := by rfl

theorem one_sub_mgBackslashW_cons_mul [DecidableEq I] (A U : Matrix I I R)
    (Us : List (Matrix I I R)) :
    1 - mgBackslashW A (U :: Us) * A =
      (1 - mgBackslashW A Us * A) * (1 - U * A) := by
  rw [mgBackslashW_cons]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]
  abel

theorem mgBackslashW_append (A : Matrix I I R) (Us Vs : List (Matrix I I R)) :
    mgBackslashW A (Us ++ Vs) =
      mgBackslashW A Us + mgBackslashW A Vs -
        mgBackslashW A Vs * A * mgBackslashW A Us := by
  induction Us with
  | nil => simp
  | cons U Us ih =>
    rw [List.cons_append, mgBackslashW_cons, mgBackslashW_cons, ih]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel

theorem one_sub_mgBackslashW_append_mul [DecidableEq I] (A : Matrix I I R)
    (Us Vs : List (Matrix I I R)) :
    1 - mgBackslashW A (Us ++ Vs) * A =
      (1 - mgBackslashW A Vs * A) * (1 - mgBackslashW A Us * A) := by
  rw [mgBackslashW_append]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]
  abel

theorem mgBackslashW_map_conj (A : Matrix I I R) (P : Matrix I J R)
    (Us : List (Matrix J J R)) :
    mgBackslashW A (Us.map fun U ↦ P * U * Pᵀ) = P * mgBackslashW (Pᵀ * A * P) Us * Pᵀ := by
  induction Us with
  | nil => simp only [List.map_nil, mgBackslashW_nil, Matrix.mul_zero, Matrix.zero_mul]
  | cons U Us ih =>
    rw [List.map_cons, mgBackslashW_cons, mgBackslashW_cons, ih]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end BackslashAlgebra

namespace MgMatrixLevels

/-- Ordered list of lifted level smoothers `P_k * B_k * P_kᵀ` from finest level to coarsest. -/
@[expose] def downSmoothers : {d : ℕ} → (H : MgMatrixLevels d) →
    Matrix (Fin H.coarsestDim) (Fin H.coarsestDim) ℝ → List (Matrix (Fin d) (Fin d) ℝ)
  | _, .coarsest _ _, B₀ => [B₀]
  | _, .fine _ B_pre _ P coarse, B₀ =>
      B_pre :: (coarse.downSmoothers B₀).map fun U ↦ P * U * Pᵀ

@[simp] theorem downSmoothers_coarsest {d : ℕ} (A W B₀ : Matrix (Fin d) (Fin d) ℝ) :
    (coarsest A W).downSmoothers B₀ = [B₀] := by rfl

@[simp] theorem downSmoothers_fine {df dc : ℕ} (A B_pre B_post : Matrix (Fin df) (Fin df) ℝ)
    (P : Matrix (Fin df) (Fin dc) ℝ) (coarse : MgMatrixLevels dc)
    (B₀ : Matrix (Fin coarse.coarsestDim) (Fin coarse.coarsestDim) ℝ) :
    (fine A B_pre B_post P coarse).downSmoothers B₀ =
      B_pre :: (coarse.downSmoothers B₀).map fun U ↦ P * U * Pᵀ := by rfl

/-- Exact identification of `(List.finRange H.numLevels).map (fun k ↦ P_k B_k P_kᵀ)` with
`H.downSmoothers B₀`. -/
theorem map_finRange_eq_downSmoothers {d : ℕ} (H : MgMatrixLevels d)
    (B₀ : Matrix (Fin H.coarsestDim) (Fin H.coarsestDim) ℝ) :
    (List.finRange H.numLevels).map
        (fun k ↦ H.levelProlong k * H.levelPreSmoother B₀ k * (H.levelProlong k)ᵀ) =
      H.downSmoothers B₀ := by
  induction H with
  | @coarsest d0 A W =>
    let B₀' : Matrix (Fin d0) (Fin d0) ℝ := B₀
    change (List.finRange 1).map
        (fun _ ↦ (1 : Matrix (Fin d0) (Fin d0) ℝ) * B₀' *
          (1 : Matrix (Fin d0) (Fin d0) ℝ)ᵀ) = [B₀']
    rw [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons, List.map_nil]
    simp
  | @fine df dc A B_pre B_post P coarse ih =>
    let B₀' : Matrix (Fin coarse.coarsestDim) (Fin coarse.coarsestDim) ℝ := B₀
    have hih := ih B₀'
    change (List.finRange (coarse.numLevels + 1)).map
        (fun k ↦
          Fin.cases (motive := fun i : Fin (coarse.numLevels + 1) ↦
              Matrix (Fin df) (Fin ((fine A B_pre B_post P coarse).levelDim i)) ℝ)
            (1 : Matrix (Fin df) (Fin df) ℝ) (fun j ↦ P * coarse.levelProlong j) k *
          Fin.cases (motive := fun i : Fin (coarse.numLevels + 1) ↦
              Matrix (Fin ((fine A B_pre B_post P coarse).levelDim i))
                (Fin ((fine A B_pre B_post P coarse).levelDim i)) ℝ)
            B_pre (fun j ↦ coarse.levelPreSmoother B₀' j) k *
          (Fin.cases (motive := fun i : Fin (coarse.numLevels + 1) ↦
              Matrix (Fin df) (Fin ((fine A B_pre B_post P coarse).levelDim i)) ℝ)
            (1 : Matrix (Fin df) (Fin df) ℝ) (fun j ↦ P * coarse.levelProlong j) k)ᵀ) =
      B_pre :: (coarse.downSmoothers B₀').map fun U ↦ P * U * Pᵀ
    rw [List.finRange_succ, List.map_cons, List.map_map]
    congr 1
    · change (1 : Matrix (Fin df) (Fin df) ℝ) * B_pre * (1 : Matrix (Fin df) (Fin df) ℝ)ᵀ = B_pre
      simp
    · rw [← hih, List.map_map]
      refine List.map_congr_left fun j _ ↦ ?_
      change (P * coarse.levelProlong j) * coarse.levelPreSmoother B₀' j *
          (P * coarse.levelProlong j)ᵀ =
        P * (coarse.levelProlong j * coarse.levelPreSmoother B₀' j *
          (coarse.levelProlong j)ᵀ) * Pᵀ
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]

/-- Exact algebraic V-cycle symmetrization identity:
`H.precond = mgBackslashW H.topA (H.downSmoothers B₀ ++ (H.downSmoothers B₀).reverse)` whenever `H`
is a symmetric Galerkin hierarchy and `H.coarsestW = B₀ + B₀ - B₀ * H.coarsestA * B₀`. -/
theorem precond_eq_mgBackslashW {d : ℕ} {H : MgMatrixLevels d} (hH : H.IsSymmetricHierarchy)
    {B₀ : Matrix (Fin H.coarsestDim) (Fin H.coarsestDim) ℝ}
    (hB₀ : H.coarsestW = B₀ + B₀ - B₀ * H.coarsestA * B₀) :
    H.precond = mgBackslashW H.topA (H.downSmoothers B₀ ++ (H.downSmoothers B₀).reverse) := by
  induction H with
  | @coarsest d0 A W =>
    let B₀' : Matrix (Fin d0) (Fin d0) ℝ := B₀
    change W = mgBackslashW A ([B₀'] ++ [B₀'].reverse)
    rw [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nil_append,
      mgBackslashW_cons, mgBackslashW_cons, mgBackslashW_nil]
    simp only [add_zero, Matrix.zero_mul, sub_zero]
    exact hB₀
  | @fine df dc A B_pre B_post P coarse ih =>
    rcases hH with ⟨hBB, _, hGal, hCoarse⟩
    rw [Matrix.amgCoarseMatrix_def] at hGal
    let B₀' : Matrix (Fin coarse.coarsestDim) (Fin coarse.coarsestDim) ℝ := B₀
    have hcoarse := ih hCoarse (B₀ := B₀') hB₀
    set Ds := coarse.downSmoothers B₀'
    set Ds_lift := Ds.map fun U ↦ P * U * Pᵀ
    have hrev : Ds_lift.reverse = Ds.reverse.map fun U ↦ P * U * Pᵀ := by
      simp [Ds_lift, List.map_reverse]
    have hmid : mgBackslashW A (Ds_lift ++ Ds_lift.reverse) = P * coarse.precond * Pᵀ := by
      rw [hrev, ← List.map_append, mgBackslashW_map_conj, ← hGal, ← hcoarse]
    change mgTwoLevelPrecond A B_pre B_post P coarse.precond =
      mgBackslashW A ((B_pre :: Ds_lift) ++ (B_pre :: Ds_lift).reverse)
    rw [mgTwoLevelPrecond_def, ← hBB,
      show (B_pre :: Ds_lift) ++ (B_pre :: Ds_lift).reverse =
        (B_pre :: (Ds_lift ++ Ds_lift.reverse)) ++ [B_pre] by
        simp only [List.reverse_cons, List.cons_append, List.append_assoc]]
    rw [mgBackslashW_append, mgBackslashW_cons, hmid, mgBackslashW_cons, mgBackslashW_nil]
    simp only [add_zero, Matrix.zero_mul, sub_zero, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_assoc]
    abel

end MgMatrixLevels

section SchwarzOperatorBridge

private theorem bilin_cauchy_schwarz_sq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (ha_symm : ∀ u v, a u v = a v u) (ha_psd : ∀ u, 0 ≤ a u u)
    (u v : V) : a u v ^ 2 ≤ a u u * a v v := by
  have hquad : ∀ t : ℝ, 0 ≤ a u u + 2 * t * a u v + t ^ 2 * a v v := fun t ↦ by
    have h := ha_psd (u + t • v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ha_symm v u] at h
    linarith
  rcases eq_or_lt_of_le (ha_psd v) with hv0 | hvpos
  · have huv : a u v = 0 := by
      by_contra hne
      have h := hquad (-(a u u + 1) / (2 * a u v))
      rw [← hv0, mul_zero, add_zero] at h
      have hid : 2 * (-(a u u + 1) / (2 * a u v)) * a u v = -(a u u + 1) := by
        field_simp [hne]
      linarith
    rw [huv, ← hv0, mul_zero, zero_pow two_ne_zero]
  · have hmul := mul_nonneg (hquad (-a u v / a v v)) hvpos.le
    have hid : (a u u + 2 * (-a u v / a v v) * a u v + (-a u v / a v v) ^ 2 * a v v) * a v v =
        a u u * a v v - a u v ^ 2 := by
      field_simp [hvpos.ne']; ring
    linarith

private theorem bilin_adjoint_comp_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (ha_symm : ∀ u v, a u v = a v u) (ha_psd : ∀ u, 0 ≤ a u u)
    (E_down E_up : V →ₗ[ℝ] V) (hadj : ∀ u v, a (E_up u) v = a u (E_down v))
    {δ : ℝ} (hδ : 0 ≤ δ) (hdown : ∀ u, a (E_down u) (E_down u) ≤ δ * a u u) (u : V) :
    a (E_up (E_down u)) (E_up (E_down u)) ≤ δ ^ 2 * a u u := by
  have hup : ∀ v : V, a (E_up v) (E_up v) ≤ δ * a v v := fun v ↦ by
    rcases eq_or_lt_of_le (ha_psd (E_up v)) with h0 | hpos
    · rw [← h0]; exact mul_nonneg hδ (ha_psd v)
    · have hcs := bilin_cauchy_schwarz_sq ha_symm ha_psd v (E_down (E_up v))
      rw [← hadj v (E_up v)] at hcs
      have h2 := le_trans hcs (mul_le_mul_of_nonneg_left (hdown (E_up v)) (ha_psd v))
      nlinarith
  calc a (E_up (E_down u)) (E_up (E_down u))
    _ ≤ δ * a (E_down u) (E_down u) := hup (E_down u)
    _ ≤ δ * (δ * a u u) := mul_le_mul_of_nonneg_left (hdown u) hδ
    _ = δ ^ 2 * a u u := by ring

private theorem multiplicativeSchwarzErrorOp_append {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) (order₁ order₂ : List ι) :
    Matrix.multiplicativeSchwarzErrorOp R P (order₁ ++ order₂) =
      (Matrix.multiplicativeSchwarzErrorOp R P order₂).comp
        (Matrix.multiplicativeSchwarzErrorOp R P order₁) := by
  induction order₁ with
  | nil => simp
  | cons i is ih =>
    simp only [List.cons_append, Matrix.multiplicativeSchwarzErrorOp_cons, ih, LinearMap.comp_assoc]

private theorem isSchwarzProjection_multiplicativeSchwarzErrorOp_reverse_adjoint
    {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {R : ∀ i, W i →ₗ[ℝ] V}
    {b : ∀ i, W i →ₗ[ℝ] W i →ₗ[ℝ] ℝ} {P : ∀ i, V →ₗ[ℝ] W i}
    (hP : Matrix.IsSchwarzProjection a R b P)
    (ha_symm : ∀ u v, a u v = a v u) (hb_symm : ∀ i w₁ w₂, b i w₁ w₂ = b i w₂ w₁)
    (order : List ι) (u v : V) :
    a (Matrix.multiplicativeSchwarzErrorOp R P order.reverse u) v =
      a u (Matrix.multiplicativeSchwarzErrorOp R P order v) := by
  induction order generalizing u v with
  | nil => simp
  | cons i is ih =>
    rw [List.reverse_cons, multiplicativeSchwarzErrorOp_append, LinearMap.comp_apply,
      Matrix.multiplicativeSchwarzErrorOp_cons R P i [],
      Matrix.multiplicativeSchwarzErrorOp_nil, LinearMap.id_comp,
      Matrix.multiplicativeSchwarzErrorOp_cons]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      LinearMap.sub_apply]
    rw [hP.symm ha_symm hb_symm i, ← map_sub, ih, map_sub, map_sub]

private theorem mulVecLin_one {d : ℕ} :
    (1 : Matrix (Fin d) (Fin d) ℝ).mulVecLin = LinearMap.id := by
  ext x; simp

private theorem mulVecLin_sub {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    (M - N).mulVecLin = M.mulVecLin - N.mulVecLin := by
  ext x; simp

private theorem multiplicativeSchwarzErrorOp_map_eq_one_sub_mgBackslashW
    {ι : Type*} {d : ℕ} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (R_map : ∀ i, W i →ₗ[ℝ] (Fin d → ℝ)) (P_map : ∀ i, (Fin d → ℝ) →ₗ[ℝ] W i)
    (U : ι → Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hcomp : ∀ i, (R_map i).comp (P_map i) = (U i * A).mulVecLin) (order : List ι) :
    Matrix.multiplicativeSchwarzErrorOp R_map P_map order =
      (1 - mgBackslashW A (order.map U) * A).mulVecLin := by
  induction order with
  | nil =>
    rw [List.map_nil, mgBackslashW_nil, Matrix.zero_mul, sub_zero, mulVecLin_one,
      Matrix.multiplicativeSchwarzErrorOp_nil]
  | cons i is ih =>
    rw [Matrix.multiplicativeSchwarzErrorOp_cons, ih, hcomp i, List.map_cons,
      ← mulVecLin_one, ← mulVecLin_sub, ← Matrix.mulVecLin_mul,
      ← one_sub_mgBackslashW_cons_mul]

private theorem map_finRange_reverse_eq_downSmoothers_reverse {d : ℕ} (H : MgMatrixLevels d)
    (B₀ : Matrix (Fin H.coarsestDim) (Fin H.coarsestDim) ℝ) :
    ((List.finRange H.numLevels).reverse.map
        fun k ↦ H.levelProlong k * H.levelPreSmoother B₀ k * (H.levelProlong k)ᵀ) =
      (H.downSmoothers B₀).reverse := by
  rw [List.map_reverse, MgMatrixLevels.map_finRange_eq_downSmoothers]

end SchwarzOperatorBridge

namespace MgMatrixLevels

/-- **Xu–Zikatanov Multilevel V-Cycle Convergence Theorem**:
for any nonempty symmetric Galerkin hierarchy `H : MgMatrixLevels d` (`0 < d`) with SPD system
matrix `H.topA`, SPD level smoothers `H.levelPreSmoother B₀ k` matching the coarsest cycle matrix
`H.coarsestW = B₀ + B₀ - B₀ * H.coarsestA * B₀`, local smoother energy bound `ω ∈ (0, 2)`,
stable decomposition constant `C0 > 0`, and strengthened Cauchy–Schwarz bound `ρ_ε ≥ 0`, setting
`c = C0 ^ 2 * (1 + ω * ρ_ε) ^ 2 / (2 - ω)` gives `1 ≤ c`, `0 ≤ 1 - 1 / c < 1`, and
$$\|u - W_{Mg}(A u)\|_A \le \Bigl(1 - \frac{1}{c}\Bigr) \|u\|_A.$$ -/
theorem energyNorm_sub_precond_mulVec_le {d : ℕ} (hd : 0 < d) {H : MgMatrixLevels d}
    (hA : H.topA.PosDef) (hH : H.IsSymmetricHierarchy)
    {B₀ : Matrix (Fin H.coarsestDim) (Fin H.coarsestDim) ℝ}
    (hB₀ : H.coarsestW = B₀ + B₀ - B₀ * H.coarsestA * B₀)
    (hB_pd : ∀ k : Fin H.numLevels, (H.levelPreSmoother B₀ k).PosDef)
    {ω : ℝ} (hω_pos : 0 < ω) (hω_lt_two : ω < 2)
    (hω : ∀ (k : Fin H.numLevels) (w : Fin (H.levelDim k) → ℝ),
      Matrix.energyQuad (H.levelA k) w ≤
        ω * Matrix.energyQuad (H.levelPreSmoother B₀ k)⁻¹ w)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hstab : ∀ u : Fin d → ℝ, ∃ w : ∀ k : Fin H.numLevels, Fin (H.levelDim k) → ℝ,
      u = ∑ k, H.levelProlong k *ᵥ w k ∧
        ∑ k, Matrix.energyQuad (H.levelPreSmoother B₀ k)⁻¹ (w k) ≤
          C0 ^ 2 * Matrix.energyQuad H.topA u)
    {ε : Fin H.numLevels → Fin H.numLevels → ℝ}
    (hε_nonneg : ∀ i j, 0 ≤ ε i j) (hε_symm : ∀ i j, ε i j = ε j i)
    (hε_scs : ∀ i j (w_i : Fin (H.levelDim i) → ℝ) (w_j : Fin (H.levelDim j) → ℝ),
      |dotProduct (H.levelProlong i *ᵥ w_i) (H.topA *ᵥ (H.levelProlong j *ᵥ w_j))| ≤
        ε i j * Real.sqrt (Matrix.energyQuad (H.levelA i) w_i) *
          Real.sqrt (Matrix.energyQuad (H.levelA j) w_j))
    {ρ_ε : ℝ} (hρ_nonneg : 0 ≤ ρ_ε) (hε_row : ∀ i, ∑ j, ε i j ≤ ρ_ε) :
    let c := C0 ^ 2 * (1 + ω * ρ_ε) ^ 2 / (2 - ω)
    1 ≤ c ∧ 0 ≤ 1 - 1 / c ∧ 1 - 1 / c < 1 ∧
      ∀ u : Fin d → ℝ,
        H.topA.energyNorm (WithLp.toLp 2 (u - H.precond *ᵥ (H.topA *ᵥ u))) ≤
          (1 - 1 / c) * H.topA.energyNorm (WithLp.toLp 2 u) := by
  classical
  let a : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ := Matrix.toBilin' H.topA
  let R_mat : ∀ k : Fin H.numLevels, Matrix (Fin (H.levelDim k)) (Fin d) ℝ :=
    fun k ↦ (H.levelProlong k)ᵀ
  let Btilde : ∀ k : Fin H.numLevels, Matrix (Fin (H.levelDim k)) (Fin (H.levelDim k)) ℝ :=
    fun k ↦ (H.levelPreSmoother B₀ k)⁻¹
  let R_map : ∀ k : Fin H.numLevels, (Fin (H.levelDim k) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    fun k ↦ (R_mat k)ᵀ.mulVecLin
  let b : ∀ k : Fin H.numLevels,
      (Fin (H.levelDim k) → ℝ) →ₗ[ℝ] (Fin (H.levelDim k) → ℝ) →ₗ[ℝ] ℝ :=
    fun k ↦ Matrix.toBilin' (Btilde k)
  let P_map : ∀ k : Fin H.numLevels, (Fin d → ℝ) →ₗ[ℝ] (Fin (H.levelDim k) → ℝ) :=
    fun k ↦ ((Btilde k)⁻¹ * R_mat k * H.topA).mulVecLin
  have ha_isSymm : H.topA.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.isHermitian.eq
  have ha_symm : ∀ u v, a u v = a v u := fun u v ↦ by
    simp only [a, Matrix.toBilin'_apply']; exact ha_isSymm.dotProduct_mulVec_comm
  have ha_psd : ∀ u, 0 ≤ a u u := fun u ↦ by
    simpa only [a, Matrix.toBilin'_apply', ← Matrix.energyQuad_apply] using hA.energyQuad_nonneg u
  have hBtilde_pd : ∀ k, (Btilde k).PosDef := fun k ↦ (hB_pd k).inv
  have hb_symm : ∀ k w₁ w₂, b k w₁ w₂ = b k w₂ w₁ := fun k w₁ w₂ ↦ by
    have hk_symm : (Btilde k).IsSymm := by
      simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hBtilde_pd k).isHermitian.eq
    simp only [b, Matrix.toBilin'_apply']; exact hk_symm.dotProduct_mulVec_comm
  have hb_psd : ∀ k w, 0 ≤ b k w w := fun k w ↦ by
    simpa only [b, Matrix.toBilin'_apply', ← Matrix.energyQuad_apply] using
      (hBtilde_pd k).energyQuad_nonneg w
  have hP : Matrix.IsSchwarzProjection a R_map b P_map :=
    Matrix.isSchwarzProjection_matrix R_mat ha_isSymm hBtilde_pd
  have hR_eq : ∀ k, R_map k = (H.levelProlong k).mulVecLin := fun k ↦ by
    simp only [R_map, R_mat, Matrix.transpose_transpose]
  have hBtilde_inv : ∀ k, (Btilde k)⁻¹ = H.levelPreSmoother B₀ k := fun k ↦
    Matrix.nonsing_inv_nonsing_inv (H.levelPreSmoother B₀ k)
      ((Matrix.isUnit_iff_isUnit_det _).mp (hB_pd k).isUnit)
  have hP_eq : ∀ k, P_map k = (H.levelPreSmoother B₀ k * (H.levelProlong k)ᵀ * H.topA).mulVecLin :=
    fun k ↦ by simp only [P_map, R_mat, hBtilde_inv]
  have hcomp : ∀ k, (R_map k).comp (P_map k) =
      ((H.levelProlong k * H.levelPreSmoother B₀ k * (H.levelProlong k)ᵀ) * H.topA).mulVecLin :=
    fun k ↦ by
      rw [hR_eq k, hP_eq k, ← Matrix.mulVecLin_mul]
      simp only [Matrix.mul_assoc]
  have hω' : ∀ (k : Fin H.numLevels) (w : Fin (H.levelDim k) → ℝ),
      a (R_map k w) (R_map k w) ≤ ω * b k w w := fun k w ↦ by
    rw [hR_eq k]
    simpa only [a, b, Btilde, Matrix.toBilin'_apply', Matrix.mulVecLin_apply,
      ← Matrix.energyQuad_apply, energyQuad_levelProlong hH k w] using hω k w
  have hstab' : ∀ u : Fin d → ℝ, ∃ u_i : ∀ k : Fin H.numLevels, Fin (H.levelDim k) → ℝ,
      u = ∑ k, R_map k (u_i k) ∧ ∑ k, b k (u_i k) (u_i k) ≤ C0 ^ 2 * a u u := fun u ↦ by
    obtain ⟨w, hdec, hle⟩ := hstab u
    refine ⟨w, ?_, ?_⟩
    · simp_rw [hR_eq]; exact hdec
    · simpa only [a, b, Btilde, Matrix.toBilin'_apply', ← Matrix.energyQuad_apply] using hle
  have hε_scs' : ∀ i j (w_i : Fin (H.levelDim i) → ℝ) (w_j : Fin (H.levelDim j) → ℝ),
      |a (R_map i w_i) (R_map j w_j)| ≤
        ε i j * Real.sqrt (a (R_map i w_i) (R_map i w_i)) *
          Real.sqrt (a (R_map j w_j) (R_map j w_j)) := fun i j w_i w_j ↦ by
    rw [hR_eq i, hR_eq j]
    simpa only [a, Matrix.toBilin'_apply', Matrix.mulVecLin_apply, ← Matrix.energyQuad_apply,
      energyQuad_levelProlong hH i w_i, energyQuad_levelProlong hH j w_j] using
      hε_scs i j w_i w_j
  let order : List (Fin H.numLevels) := List.finRange H.numLevels
  have hdown := hP.multiplicativeSchwarzErrorOp_energy_le ha_symm ha_psd hb_symm hb_psd
    (order := order) (List.nodup_finRange H.numLevels) (fun i ↦ List.mem_finRange i)
    hC0 hstab' hω_pos hω_lt_two hω' hε_nonneg hε_symm hε_scs' hρ_nonneg hε_row
  set c := C0 ^ 2 * (1 + ω * ρ_ε) ^ 2 / (2 - ω)
  set δ := 1 - 1 / c
  have hc_pos : 0 < c := by
    have h1w : 0 < 1 + ω * ρ_ε := by linarith [mul_nonneg hω_pos.le hρ_nonneg]
    have h2w : 0 < 2 - ω := sub_pos.mpr hω_lt_two
    positivity
  have hδ_eq : 1 - (2 - ω) / (C0 ^ 2 * (1 + ω * ρ_ε) ^ 2) = δ := by
    simp only [δ, c, one_div_div]
  rw [hδ_eq] at hdown
  have hδ_nn : 0 ≤ δ := by
    let e₀ : Fin d → ℝ := fun _ ↦ 1
    have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h ⟨0, hd⟩
    have ha_pos : 0 < a e₀ e₀ := by
      simpa only [a, Matrix.toBilin'_apply', ← Matrix.energyQuad_apply] using hA.energyQuad_pos he₀
    have hdown0 := hdown e₀
    have hnn0 : 0 ≤ a (Matrix.multiplicativeSchwarzErrorOp R_map P_map order e₀)
        (Matrix.multiplicativeSchwarzErrorOp R_map P_map order e₀) := ha_psd _
    nlinarith
  have hc_ge1 : 1 ≤ c := by
    have hinv_le1 : 1 / c ≤ 1 := by linarith [hδ_nn]
    exact (div_le_one hc_pos).mp hinv_le1
  have hδ_lt1 : δ < 1 := by
    rw [← hδ_eq]
    exact Matrix.multiplicativeSchwarz_contraction_factor_lt_one hC0 hω_pos.le hω_lt_two hρ_nonneg
  refine ⟨hc_ge1, hδ_nn, hδ_lt1, fun u ↦ ?_⟩
  let E_down := Matrix.multiplicativeSchwarzErrorOp R_map P_map order
  let E_up := Matrix.multiplicativeSchwarzErrorOp R_map P_map order.reverse
  have hfull := bilin_adjoint_comp_le ha_symm ha_psd E_down E_up
    (isSchwarzProjection_multiplicativeSchwarzErrorOp_reverse_adjoint hP ha_symm hb_symm order)
    hδ_nn hdown u
  have hcomp_op : E_up.comp E_down = H.errorMatrix.mulVecLin := by
    dsimp only [E_up, E_down]
    rw [← multiplicativeSchwarzErrorOp_append,
      multiplicativeSchwarzErrorOp_map_eq_one_sub_mgBackslashW R_map P_map
        (fun k ↦ H.levelProlong k * H.levelPreSmoother B₀ k * (H.levelProlong k)ᵀ) H.topA hcomp,
      List.map_append, map_finRange_eq_downSmoothers, map_finRange_reverse_eq_downSmoothers_reverse,
      ← precond_eq_mgBackslashW hH hB₀, ← errorMatrix_def]
  have hvec : u - H.precond *ᵥ (H.topA *ᵥ u) = E_up (E_down u) := by
    change _ = (E_up.comp E_down) u
    rw [hcomp_op, errorMatrix_def, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec]
  rw [hvec]
  refine energyNorm_le_of_energyQuad_le hδ_nn ?_
  simpa only [a, Matrix.toBilin'_apply', ← Matrix.energyQuad_apply] using hfull

/-- Geometric `l`-iteration `A`-energy convergence bound
`‖u_star - u^{(l)}‖_A ≤ (1 - 1 / c) ^ l ‖u_star - u₀‖_A` under the Xu–Zikatanov hypotheses. -/
theorem energyNorm_sub_mgMatrixIterSolve_le {d : ℕ} (hd : 0 < d) {H : MgMatrixLevels d}
    (hA : H.topA.PosDef) (hH : H.IsSymmetricHierarchy)
    {B₀ : Matrix (Fin H.coarsestDim) (Fin H.coarsestDim) ℝ}
    (hB₀ : H.coarsestW = B₀ + B₀ - B₀ * H.coarsestA * B₀)
    (hB_pd : ∀ k : Fin H.numLevels, (H.levelPreSmoother B₀ k).PosDef)
    {ω : ℝ} (hω_pos : 0 < ω) (hω_lt_two : ω < 2)
    (hω : ∀ (k : Fin H.numLevels) (w : Fin (H.levelDim k) → ℝ),
      Matrix.energyQuad (H.levelA k) w ≤
        ω * Matrix.energyQuad (H.levelPreSmoother B₀ k)⁻¹ w)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hstab : ∀ u : Fin d → ℝ, ∃ w : ∀ k : Fin H.numLevels, Fin (H.levelDim k) → ℝ,
      u = ∑ k, H.levelProlong k *ᵥ w k ∧
        ∑ k, Matrix.energyQuad (H.levelPreSmoother B₀ k)⁻¹ (w k) ≤
          C0 ^ 2 * Matrix.energyQuad H.topA u)
    {ε : Fin H.numLevels → Fin H.numLevels → ℝ}
    (hε_nonneg : ∀ i j, 0 ≤ ε i j) (hε_symm : ∀ i j, ε i j = ε j i)
    (hε_scs : ∀ i j (w_i : Fin (H.levelDim i) → ℝ) (w_j : Fin (H.levelDim j) → ℝ),
      |dotProduct (H.levelProlong i *ᵥ w_i) (H.topA *ᵥ (H.levelProlong j *ᵥ w_j))| ≤
        ε i j * Real.sqrt (Matrix.energyQuad (H.levelA i) w_i) *
          Real.sqrt (Matrix.energyQuad (H.levelA j) w_j))
    {ρ_ε : ℝ} (hρ_nonneg : 0 ≤ ρ_ε) (hε_row : ∀ i, ∑ j, ε i j ≤ ρ_ε)
    (u_star u₀ : Fin d → ℝ) (l : ℕ) :
    let c := C0 ^ 2 * (1 + ω * ρ_ε) ^ 2 / (2 - ω)
    H.topA.energyNorm (WithLp.toLp 2
        (u_star - mgMatrixIterSolve H.topA H.precond (H.topA *ᵥ u_star) u₀ l)) ≤
      (1 - 1 / c) ^ l * H.topA.energyNorm (WithLp.toLp 2 (u_star - u₀)) := by
  obtain ⟨_, hδ_nn, _, h1⟩ := energyNorm_sub_precond_mulVec_le hd hA hH hB₀ hB_pd
    hω_pos hω_lt_two hω hC0 hstab hε_nonneg hε_symm hε_scs hρ_nonneg hε_row
  set c := C0 ^ 2 * (1 + ω * ρ_ε) ^ 2 / (2 - ω)
  have hquad : ∀ v : Fin d → ℝ,
      Matrix.energyQuad H.topA ((1 - H.precond * H.topA) *ᵥ v) ≤
        (1 - 1 / c) ^ 2 * Matrix.energyQuad H.topA v := fun v ↦ by
    have hv := h1 v
    have hvec : v - H.precond *ᵥ (H.topA *ᵥ v) = (1 - H.precond * H.topA) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [hvec, Matrix.energyNorm_eq_sqrt_energyQuad, Matrix.energyNorm_eq_sqrt_energyQuad] at hv
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
    rw [mul_pow, Real.sq_sqrt (hA.energyQuad_nonneg _),
      Real.sq_sqrt (hA.energyQuad_nonneg _)] at hsq
    exact hsq
  have hpow := Matrix.energyQuad_pow_mulVec_le (sq_nonneg (1 - 1 / c)) hquad l (u_star - u₀)
  have hpow_sq : ((1 - 1 / c) ^ 2) ^ l = ((1 - 1 / c) ^ l) ^ 2 := by
    rw [← pow_mul, mul_comm 2 l, pow_mul]
  rw [hpow_sq] at hpow
  rw [sub_mgMatrixIterSolve_eq]
  exact energyNorm_le_of_energyQuad_le (pow_nonneg hδ_nn l) hpow

private theorem posDef_coarsestA {d : ℕ} {H : MgMatrixLevels d} (hA : H.topA.PosDef)
    (hH : H.IsSymmetricHierarchy) : H.coarsestA.PosDef := by
  induction H with
  | coarsest A W => change A.PosDef; exact hA
  | fine A B_pre B_post P coarse ih =>
    rcases hH with ⟨_, hP, hGal, hCoarse⟩
    have hA' : A.PosDef := hA
    have hAc : coarse.topA.PosDef := by
      rw [hGal]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posDef_amgCoarseMatrix hA' hP
    exact ih hAc hCoarse

/-- Specialization of the Xu–Zikatanov V-cycle convergence theorem when the coarsest level performs
an exact solve `H.coarsestW = H.coarsestA⁻¹` (with `B₀ = H.coarsestA⁻¹` and `1 ≤ ω < 2`). -/
theorem energyNorm_sub_precond_mulVec_le_of_exactCoarsest {d : ℕ} (hd : 0 < d)
    {H : MgMatrixLevels d} (hA : H.topA.PosDef) (hH : H.IsSymmetricHierarchy)
    (hExact : H.coarsestW = H.coarsestA⁻¹)
    (hB_pd : ∀ k : Fin H.numLevels, (H.levelPreSmoother H.coarsestA⁻¹ k).PosDef)
    {ω : ℝ} (hω_ge_one : 1 ≤ ω) (hω_lt_two : ω < 2)
    (hω : ∀ (k : Fin H.numLevels) (w : Fin (H.levelDim k) → ℝ),
      Matrix.energyQuad (H.levelA k) w ≤
        ω * Matrix.energyQuad (H.levelPreSmoother H.coarsestA⁻¹ k)⁻¹ w)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hstab : ∀ u : Fin d → ℝ, ∃ w : ∀ k : Fin H.numLevels, Fin (H.levelDim k) → ℝ,
      u = ∑ k, H.levelProlong k *ᵥ w k ∧
        ∑ k, Matrix.energyQuad (H.levelPreSmoother H.coarsestA⁻¹ k)⁻¹ (w k) ≤
          C0 ^ 2 * Matrix.energyQuad H.topA u)
    {ε : Fin H.numLevels → Fin H.numLevels → ℝ}
    (hε_nonneg : ∀ i j, 0 ≤ ε i j) (hε_symm : ∀ i j, ε i j = ε j i)
    (hε_scs : ∀ i j (w_i : Fin (H.levelDim i) → ℝ) (w_j : Fin (H.levelDim j) → ℝ),
      |dotProduct (H.levelProlong i *ᵥ w_i) (H.topA *ᵥ (H.levelProlong j *ᵥ w_j))| ≤
        ε i j * Real.sqrt (Matrix.energyQuad (H.levelA i) w_i) *
          Real.sqrt (Matrix.energyQuad (H.levelA j) w_j))
    {ρ_ε : ℝ} (hρ_nonneg : 0 ≤ ρ_ε) (hε_row : ∀ i, ∑ j, ε i j ≤ ρ_ε) :
    let c := C0 ^ 2 * (1 + ω * ρ_ε) ^ 2 / (2 - ω)
    1 ≤ c ∧ 0 ≤ 1 - 1 / c ∧ 1 - 1 / c < 1 ∧
      ∀ u : Fin d → ℝ,
        H.topA.energyNorm (WithLp.toLp 2 (u - H.precond *ᵥ (H.topA *ᵥ u))) ≤
          (1 - 1 / c) * H.topA.energyNorm (WithLp.toLp 2 u) := by
  have hAc_pd : H.coarsestA.PosDef := posDef_coarsestA hA hH
  have hdet : IsUnit H.coarsestA.det := (Matrix.isUnit_iff_isUnit_det _).mp hAc_pd.isUnit
  have hB₀ : H.coarsestW =
      H.coarsestA⁻¹ + H.coarsestA⁻¹ - H.coarsestA⁻¹ * H.coarsestA * H.coarsestA⁻¹ := by
    rw [hExact, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, add_sub_cancel_right]
  exact energyNorm_sub_precond_mulVec_le hd hA hH hB₀ hB_pd
    (by linarith) hω_lt_two hω hC0 hstab hε_nonneg hε_symm hε_scs hρ_nonneg hε_row

end MgMatrixLevels

private theorem sum_fin_two_eq {n : ℕ} (hn : n = 2) {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) : (∑ k : Fin n, f k) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_two]; rfl

/-- Concrete non-degenerate two-level `Fin 2 → Fin 1` V-cycle witness (`A = [[2, -1], [-1, 2]]`,
`P = [[1], [1]]`, `B_pre = B_post = (1/3) • 1`, exact coarsest solve `W_c = A_c⁻¹ = !![1/2]`)
jointly satisfying every hypothesis of
`MgMatrixLevels.energyNorm_sub_precond_mulVec_le_of_exactCoarsest` with contraction constant
`c = 36` (`1 - 1 / c = 35 / 36 < 1`) and `H.topA ≠ 1`. -/
theorem exists_xuZikatanov_vCycle_fin_two :
    ∃ H : MgMatrixLevels 2,
      H.topA.PosDef ∧ H.topA ≠ 1 ∧ H.IsSymmetricHierarchy ∧ H.coarsestW = H.coarsestA⁻¹ ∧
      ∀ u : Fin 2 → ℝ,
        H.topA.energyNorm (WithLp.toLp 2 (u - H.precond *ᵥ (H.topA *ᵥ u))) ≤
          (35 / 36 : ℝ) * H.topA.energyNorm (WithLp.toLp 2 u) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 3 : ℝ) • 1
  let P : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  let Ac : Matrix (Fin 1) (Fin 1) ℝ := Matrix.amgCoarseMatrix Pᵀ A P
  let H : MgMatrixLevels 2 := .fine A B B P (.coarsest Ac Ac⁻¹)
  have hA_symm : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_quad : ∀ x : Fin 2 → ℝ,
      Matrix.energyQuad A x = x 0 ^ 2 + x 1 ^ 2 + (x 0 - x 1) ^ 2 := fun x ↦ by
    rw [Matrix.energyQuad_apply, dotProduct, Fin.sum_univ_two]
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hA_pd : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hA_symm) fun x hx ↦ ?_
    rw [star_trivial, ← Matrix.energyQuad_apply, hA_quad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
    · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]
  have hA_ne_one : A ≠ 1 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [A] at h0
  have hP_inj : Function.Injective P.mulVec := fun x y hxy ↦ by
    ext j; fin_cases j
    simpa [P, Matrix.mulVec, dotProduct] using congrFun hxy 0
  have hAc_eq : Ac = !![2] := by
    ext i j; fin_cases i; fin_cases j
    simp [Ac, Matrix.amgCoarseMatrix_def, A, P, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hAc_pd : Ac.PosDef := by
    simpa only [Ac, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_amgCoarseMatrix hA_pd hP_inj
  have hB_eq : B = ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
    have hmul : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * B = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    exact (Matrix.inv_eq_right_inv hmul).symm
  have hB_inv : B⁻¹ = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hB_eq, Matrix.nonsing_inv_nonsing_inv ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))]
    have hdet : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 9 := by
      rw [Matrix.det_fin_two]; simp; norm_num
    rw [hdet]; norm_num
  have h3_pd : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp))
      fun x hx ↦ ?_
    rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec]
    change 0 < dotProduct x ((3 : ℝ) • x)
    rw [dotProduct_smul, smul_eq_mul]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rw [dotProduct, Fin.sum_univ_two]
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (x 0)]
  have hB_pd : B.PosDef := by rw [hB_eq]; exact h3_pd.inv
  have hSym : H.IsSymmetricHierarchy := ⟨rfl, hP_inj, rfl, trivial⟩
  have hB_pd_all : ∀ k : Fin H.numLevels, (H.levelPreSmoother H.coarsestA⁻¹ k).PosDef :=
    fun k ↦ Fin.cases hB_pd (fun j ↦ by
      fin_cases j; exact hAc_pd.inv) k
  have hω : ∀ (k : Fin H.numLevels) (w : Fin (H.levelDim k) → ℝ),
      Matrix.energyQuad (H.levelA k) w ≤
        1 * Matrix.energyQuad (H.levelPreSmoother H.coarsestA⁻¹ k)⁻¹ w := fun k ↦ by
    refine Fin.cases (fun w ↦ ?_) (fun j w ↦ ?_) k
    · change Fin 2 → ℝ at w
      change Matrix.energyQuad A w ≤ 1 * Matrix.energyQuad B⁻¹ w
      rw [one_mul, hA_quad, hB_inv, Matrix.energyQuad_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (w 0 + w 1)]
    · fin_cases j; change Fin 1 → ℝ at w
      have hdetAc : IsUnit Ac.det := (Matrix.isUnit_iff_isUnit_det _).mp hAc_pd.isUnit
      change Matrix.energyQuad Ac w ≤ 1 * Matrix.energyQuad (Ac⁻¹)⁻¹ w
      rw [Matrix.nonsing_inv_nonsing_inv Ac hdetAc, one_mul]
  have hstab : ∀ u : Fin 2 → ℝ, ∃ w : ∀ k : Fin H.numLevels, Fin (H.levelDim k) → ℝ,
      u = ∑ k, H.levelProlong k *ᵥ w k ∧
        ∑ k, Matrix.energyQuad (H.levelPreSmoother H.coarsestA⁻¹ k)⁻¹ (w k) ≤
          (2 : ℝ) ^ 2 * Matrix.energyQuad H.topA u := fun u ↦ by
    let w0 : ∀ k : Fin H.numLevels, Fin (H.levelDim k) → ℝ :=
      Fin.cases (motive := fun k ↦ Fin (H.levelDim k) → ℝ) u (fun _ _ ↦ 0)
    refine ⟨w0, ?_, ?_⟩
    · rw [sum_fin_two_eq (rfl : H.numLevels = 2)]
      change u = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u +
        (P * (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (0 : Fin 1 → ℝ)
      simp
    · rw [sum_fin_two_eq (rfl : H.numLevels = 2)]
      change Matrix.energyQuad B⁻¹ u + Matrix.energyQuad (Ac⁻¹)⁻¹ 0 ≤
          (2 : ℝ) ^ 2 * Matrix.energyQuad A u
      rw [Matrix.energyQuad_zero, add_zero, hB_inv, Matrix.energyQuad_apply, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct, Fin.sum_univ_two, hA_quad]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1)]
  have hε_scs : ∀ i j (w_i : Fin (H.levelDim i) → ℝ) (w_j : Fin (H.levelDim j) → ℝ),
      |dotProduct (H.levelProlong i *ᵥ w_i) (H.topA *ᵥ (H.levelProlong j *ᵥ w_j))| ≤
        (1 : ℝ) * Real.sqrt (Matrix.energyQuad (H.levelA i) w_i) *
          Real.sqrt (Matrix.energyQuad (H.levelA j) w_j) := fun i j w_i w_j ↦ by
    have hA_top_symm : H.topA.IsSymm := hA_symm
    have hA_top_pd : H.topA.PosDef := hA_pd
    have hcs := bilin_cauchy_schwarz_sq (a := Matrix.toBilin' H.topA)
      (fun x y : Fin 2 → ℝ ↦ by
        simp only [Matrix.toBilin'_apply']; exact hA_top_symm.dotProduct_mulVec_comm)
      (fun x : Fin 2 → ℝ ↦ by
        simpa only [Matrix.toBilin'_apply', ← Matrix.energyQuad_apply] using
          hA_top_pd.energyQuad_nonneg x)
      (H.levelProlong i *ᵥ w_i) (H.levelProlong j *ᵥ w_j)
    simp only [Matrix.toBilin'_apply', ← Matrix.energyQuad_apply,
      MgMatrixLevels.energyQuad_levelProlong hSym i w_i,
      MgMatrixLevels.energyQuad_levelProlong hSym j w_j] at hcs
    rw [one_mul,
      ← Real.sqrt_mul ((MgMatrixLevels.posDef_levelA (H := H) hA_pd hSym i).energyQuad_nonneg w_i),
      ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  have hxz := MgMatrixLevels.energyNorm_sub_precond_mulVec_le_of_exactCoarsest (H := H)
    (by decide : 0 < 2) hA_pd hSym (rfl : H.coarsestW = H.coarsestA⁻¹) hB_pd_all
    (ω := 1) le_rfl (by norm_num) hω (C0 := 2) (by norm_num) hstab
    (ε := fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl) hε_scs (ρ_ε := 2) (by norm_num)
    (fun _ ↦ by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]; norm_num [H])
  rcases hxz with ⟨_, _, _, hbound⟩
  refine ⟨H, hA_pd, hA_ne_one, hSym, rfl, fun u ↦ ?_⟩
  have hc : 1 - 1 / ((2 : ℝ) ^ 2 * (1 + 1 * 2) ^ 2 / (2 - 1)) = 35 / 36 := by norm_num
  rw [hc] at hbound
  exact hbound u

end XuZikatanovConvergence

end Papers.arxiv_2310_19809
