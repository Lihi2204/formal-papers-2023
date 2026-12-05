module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.WeightedNorm
public import Papers.arxiv_2309_02014.GLMModel
public import Papers.arxiv_2309_02014.MinibatchSampling
public import Papers.arxiv_2309_02014.Preconditioner

/-!
# PROMISE Meta-Algorithm, Cholesky SSN Preconditioner, and Variance-Reduced Methods

Formalizes PROMISE algorithms from Z. Frangella, P. Rathore, S. Zhao, and M. Udell,
*PROMISE: Preconditioned Stochastic Optimization Methods by Incorporating Scalable Curvature
Estimates*, `arXiv:2309.02014` under standard Lean axioms:
1. **PROMISE Meta-Algorithm (`alg:PSGM`)**: `PromiseMetaState`, `promiseMetaStep`,
   `promiseMetaRun`, and lazy carry-over (`promiseMetaRun_precond_const_of_not_mem`).
2. **`P_ssn` (`tab:ssn_attr`, `alg:ssn_upd`, `alg:ssn_dir`)**: `PssnFactor`, `PssnState`,
   `pssnSqrtHessian`, `pssnCholeskyFactor`, `pssnUpdate`, `pssnDirection` (direct & Woodbury),
   `pssnDirection_eq_inv_mulVec`, `pssnDirection_ssnPrecond`, and `lambdaP` bounds.
3. **SketchySVRG (`alg:sksvrg`)**: `svrgGradEst`, unbiasedness, regularized equivalence,
   `SketchySVRGState`, `sketchySVRGInnerStep`, `sketchySVRGInnerRun`, Options I/II.
4. **SketchySAGA (`alg:sksaga`)**: `SketchySAGAState`, `sketchySAGAInit`, `sagaGradEst`,
   `sketchySAGAStep`, invariant preservation, and unbiasedness.
5. **SketchyKatyusha (`alg:skkat`)**: `katyushaNegMomentum`, `SketchyKatyushaState`,
   `sketchyKatyushaInit`, `sketchyKatyushaStep`, convex combination, snapshot invariant,
   unbiasedness, and concrete `Fin 2` witness `exists_algorithms_witness_fin_two`.
Source (compiled `\preprintfalse` JMLR revision of `arXiv:2309.02014`, dated `2023-09-05`):
`introduction.tex` (`alg:PSGM`), `preconditioners.tex` (`tab:ssn_attr`, `alg:ssn_upd`,
`alg:ssn_dir`), `algorithms.tex` (`alg:sksvrg`, `alg:sksaga`, `alg:skkat`).
Source discrepancies: None.
-/

@[expose] public section
noncomputable section

open Finset Matrix ProbabilityTheory
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2309_02014

/-! ### 1. PROMISE Meta-Algorithm (`alg:PSGM`) -/

section PromiseMeta

/-- State of the PROMISE meta-algorithm (`alg:PSGM`, `algorithms.tex` lines 45–49). -/
structure PromiseMetaState (p : ℕ) where
  /-- Current iterate `w_k`. -/
  w : EuclideanSpace ℝ (Fin p)
  /-- Active preconditioner matrix `P_k`. -/
  precond : Matrix (Fin p) (Fin p) ℝ
  /-- Active step size `η_k`. -/
  η : ℝ
  /-- Iteration index at which `precond` and `η` were last updated. -/
  lastUpdate : ℕ

section Ops
variable {p : ℕ} (U : Set ℕ)
  (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
  (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
  (gradEst : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
  (paramUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))

/-- One iteration of the PROMISE meta-algorithm (`alg:PSGM`). -/
def promiseMetaStep (k : ℕ) (st : PromiseMetaState p) : PromiseMetaState p :=
  let P' := @ite _ (k ∈ U) (Classical.propDecidable _) (updP k st.w) st.precond
  let η' := @ite _ (k ∈ U) (Classical.propDecidable _) (getLR k P') st.η
  let j' := @ite _ (k ∈ U) (Classical.propDecidable _) k st.lastUpdate
  let g := gradEst k st.w
  { w := paramUpdate st.w g (P'⁻¹.toEuclideanLin g) η', precond := P', η := η', lastUpdate := j' }

/-- When `k ∈ U`, `promiseMetaStep` updates `precond`, `η`, and `lastUpdate := k`. -/
theorem promiseMetaStep_of_mem {k : ℕ} (hk : k ∈ U) (st : PromiseMetaState p) :
    let P' := updP k st.w; let g := gradEst k st.w
    promiseMetaStep U updP getLR gradEst paramUpdate k st =
      { w := paramUpdate st.w g (P'⁻¹.toEuclideanLin g) (getLR k P'),
        precond := P', η := getLR k P', lastUpdate := k } := by
  classical
  simp [promiseMetaStep, hk]

/-- When `k ∉ U`, `promiseMetaStep` carries over `precond`, `η`, and `lastUpdate`. -/
theorem promiseMetaStep_of_not_mem {k : ℕ} (hk : k ∉ U) (st : PromiseMetaState p) :
    let g := gradEst k st.w
    promiseMetaStep U updP getLR gradEst paramUpdate k st =
      { w := paramUpdate st.w g (st.precond⁻¹.toEuclideanLin g) st.η,
        precond := st.precond, η := st.η, lastUpdate := st.lastUpdate } := by
  classical
  simp [promiseMetaStep, hk]

/-- Multi-step execution of the PROMISE meta-algorithm (`alg:PSGM`) starting from `st₀`. -/
def promiseMetaRun (st₀ : PromiseMetaState p) : ℕ → PromiseMetaState p
  | 0 => st₀
  | k + 1 => promiseMetaStep U updP getLR gradEst paramUpdate k (promiseMetaRun st₀ k)

@[simp] theorem promiseMetaRun_zero (st₀ : PromiseMetaState p) :
    promiseMetaRun U updP getLR gradEst paramUpdate st₀ 0 = st₀ := rfl
@[simp] theorem promiseMetaRun_succ (st₀ : PromiseMetaState p) (k : ℕ) :
    promiseMetaRun U updP getLR gradEst paramUpdate st₀ (k + 1) =
      promiseMetaStep U updP getLR gradEst paramUpdate k
        (promiseMetaRun U updP getLR gradEst paramUpdate st₀ k) := rfl

/-- Lazy preconditioner carry-over (`theory.tex` lines 46–49): if `[k₁, k₂) ∩ U = ∅`,
`promiseMetaRun` preserves `precond`, `η`, and `lastUpdate` from `k₁` through `k₂`. -/
theorem promiseMetaRun_precond_const_of_not_mem (st₀ : PromiseMetaState p) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hU : ∀ m : ℕ, k₁ ≤ m → m < k₂ → m ∉ U) :
    let r := promiseMetaRun U updP getLR gradEst paramUpdate st₀
    (r k₂).precond = (r k₁).precond ∧ (r k₂).η = (r k₁).η ∧
      (r k₂).lastUpdate = (r k₁).lastUpdate := by
  induction k₂, hk using Nat.le_induction with
  | base => exact ⟨rfl, rfl, rfl⟩
  | succ m hm ih =>
      obtain ⟨hP, hη, hj⟩ := ih fun j hj1 hj2 ↦ hU j hj1 (Nat.lt_succ_of_lt hj2); dsimp only
      rw [promiseMetaRun_succ, promiseMetaStep_of_not_mem U updP getLR gradEst paramUpdate
        (hU m hm (Nat.lt_succ_self m))]; exact ⟨hP, hη, hj⟩

end Ops
end PromiseMeta

/-! ### 2. Subsampled Newton (`P_ssn`: `tab:ssn_attr`, `alg:ssn_upd`, `alg:ssn_dir`) -/

section Pssn

/-- Cholesky factor stored by `PssnState`: `p × p` direct (`p ≤ b`) or `b × b` Woodbury. -/
inductive PssnFactor (b p : ℕ) : Type
  | direct (L : Matrix (Fin p) (Fin p) ℝ) | woodbury (L : Matrix (Fin b) (Fin b) ℝ)

/-- State of `P_ssn` (`tab:ssn_attr`): `ρ`, square root `X`, Cholesky `factor`, and `lambdaP`. -/
structure PssnState (b p : ℕ) where
  /-- Damping / ridge regularization parameter `ρ`. -/
  ρ : ℝ
  /-- Normalized square-root subsampled Hessian `X ∈ ℝ^{b × p}`. -/
  X : Matrix (Fin b) (Fin p) ℝ
  /-- Stored Cholesky factor (`direct` when `p ≤ b`, `woodbury` when `b < p`). -/
  factor : PssnFactor b p
  /-- Preconditioned smoothness constant `λ_P = λ_1(P⁻¹/² Z P⁻¹/²)`. -/
  lambdaP : ℝ

/-- The `p × p` SSN preconditioner matrix `Xᵀ * X + ρ • 1` represented by a `PssnState`. -/
def PssnState.matrix {b p : ℕ} (st : PssnState b p) : Matrix (Fin p) (Fin p) ℝ :=
  st.Xᵀ * st.X + st.ρ • 1
theorem PssnState.matrix_def {b p : ℕ} (st : PssnState b p) :
    st.matrix = st.Xᵀ * st.X + st.ρ • 1 := rfl

/-- Normalized square root `(Real.sqrt b)⁻¹ • (diagonal (√(φ''_B)) * A_B)` of the subsampled
GLM Hessian (`preconditioners.tex` line 16; `alg:ssn_upd` line 253 normalized by `(√b)⁻¹`). -/
def pssnSqrtHessian {n p b : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (B : Fin b → Fin n) (w : EuclideanSpace ℝ (Fin p)) : Matrix (Fin b) (Fin p) ℝ :=
  (Real.sqrt (b : ℝ))⁻¹ •
    (diagonal (fun j : Fin b ↦ Real.sqrt (φ'' (B j) ((A *ᵥ w.ofLp) (B j)))) * A.submatrix B id)
theorem pssnSqrtHessian_def {n p b : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (B : Fin b → Fin n) (w : EuclideanSpace ℝ (Fin p)) :
    pssnSqrtHessian A φ'' B w = (Real.sqrt (b : ℝ))⁻¹ • (diagonal (fun j : Fin b ↦
      Real.sqrt (φ'' (B j) ((A *ᵥ w.ofLp) (B j)))) * A.submatrix B id) := rfl

/-- Canonical `Matrix.PosSemidef.choleskyLower` factor selection for `P_ssn` (`alg:ssn_upd` lines
255–259): factors `Xᵀ * X + ρ • 1` when `p ≤ b`, and `X * Xᵀ + ρ • 1` when `b < p`. -/
def pssnCholeskyFactor {b p : ℕ} (X : Matrix (Fin b) (Fin p) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    PssnFactor b p :=
  if _ : p ≤ b then
    PssnFactor.direct (posDef_transpose_mul_self_add_smul_one X hρ).posSemidef.choleskyLower
  else
    PssnFactor.woodbury (posDef_self_mul_transpose_add_smul_one X hρ).posSemidef.choleskyLower

theorem pssnCholeskyFactor_of_le {b p : ℕ} (X : Matrix (Fin b) (Fin p) ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hpb : p ≤ b) : pssnCholeskyFactor X hρ = PssnFactor.direct
      (posDef_transpose_mul_self_add_smul_one X hρ).posSemidef.choleskyLower := by
  dsimp only [pssnCholeskyFactor]; split_ifs; rfl
theorem pssnCholeskyFactor_of_lt {b p : ℕ} (X : Matrix (Fin b) (Fin p) ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hbp : b < p) : pssnCholeskyFactor X hρ = PssnFactor.woodbury
      (posDef_self_mul_transpose_add_smul_one X hρ).posSemidef.choleskyLower := by
  have hnot : ¬ p ≤ b := not_le_of_gt hbp; dsimp only [pssnCholeskyFactor]; split_ifs; rfl

/-- Lower triangularity of the Cholesky factor stored in `pssnCholeskyFactor`. -/
theorem pssnCholeskyFactor_isLowerTriangular {b p : ℕ} (X : Matrix (Fin b) (Fin p) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) : match pssnCholeskyFactor X hρ with
    | .direct L => L.IsLowerTriangular | .woodbury L => L.IsLowerTriangular := by
  by_cases hpb : p ≤ b
  · rw [pssnCholeskyFactor_of_le X hρ hpb]
    exact (posDef_transpose_mul_self_add_smul_one X hρ).posSemidef.isLowerTriangular_choleskyLower
  · rw [pssnCholeskyFactor_of_lt X hρ (lt_of_not_ge hpb)]
    exact (posDef_self_mul_transpose_add_smul_one X hρ).posSemidef.isLowerTriangular_choleskyLower

/-- `Matrix.weightedNorm` under `Xᵀ * X + ρ • 1` equals `‖choleskyLower x‖`. -/
theorem pssnCholeskyFactor_weightedNorm_eq {b p : ℕ} (X : Matrix (Fin b) (Fin p) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin p)) :
    Matrix.weightedNorm (Xᵀ * X + ρ • 1) x = ‖(posDef_transpose_mul_self_add_smul_one
      X hρ).posSemidef.choleskyLower.toEuclideanLin x‖ :=
  (posDef_transpose_mul_self_add_smul_one X hρ).posSemidef.weightedNorm_eq_norm_choleskyLower x

/-- Congruence by `(CFC.sqrt P)⁻¹` preserves symmetry of a real square matrix `Z`. -/
theorem isSymm_inv_sqrt_conj {p : ℕ} (P Z : Matrix (Fin p) (Fin p) ℝ) (hZ : Z.IsSymm) :
    ((CFC.sqrt P)⁻¹ * Z * (CFC.sqrt P)⁻¹).IsSymm := by
  have hS : ((CFC.sqrt P)⁻¹).IsSymm := by
    have hsymm : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
    rw [IsSymm, transpose_nonsing_inv, hsymm]
  rw [IsSymm, transpose_mul, transpose_mul, hS.eq, hZ.eq, Matrix.mul_assoc]

private lemma posSemidef_ssnPrecond_of_nonneg {n b p : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (B : Fin b → Fin n)
    (w : EuclideanSpace ℝ (Fin p)) (hφ'' : ∀ j : Fin b, 0 ≤ φ'' (B j) ((A *ᵥ w.ofLp) (B j))) :
    (ssnPrecond A φ'' B ν w).PosSemidef := by
  rw [ssnPrecond_def, glmRegHessian_def, add_comm]
  exact (PosSemidef.one.smul hν).add (posSemidef_glmHessian hφ'')

section PssnProps
variable {n b₁ b₂ p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
  (B₁ : Fin b₁ → Fin n) (B₂ : Fin b₂ → Fin n) (w : EuclideanSpace ℝ (Fin p))

/-- **`P_ssn.update`** (`alg:ssn_upd`, `preconditioners.tex` lines 244–270): builds
`X = pssnSqrtHessian A φ'' B₁ w`, factors `Xᵀ * X + ρ • 1` or `X * Xᵀ + ρ • 1`, and sets
`lambdaP` to the largest eigenvalue of `P⁻¹/² * ssnPrecond A φ'' B₂ ν w * P⁻¹/²`. -/
def pssnUpdate (ρ : ℝ) (hρ : 0 < ρ) (ν : ℝ) : PssnState b₁ p :=
  let X := pssnSqrtHessian A φ'' B₁ w; let P := Xᵀ * X + ρ • 1; let Z := ssnPrecond A φ'' B₂ ν w
  { ρ := ρ, X := X, factor := pssnCholeskyFactor X hρ,
    lambdaP := (isSymm_inv_sqrt_conj P Z (isSymm_ssnPrecond A φ'' B₂ ν w)).maxEigenvalue }

/-- The matrix represented by `pssnUpdate` coincides with `ssnPrecond A φ'' B₁ ρ w`. -/
theorem pssnUpdate_matrix_eq {ρ : ℝ} (hρ : 0 < ρ) (hb₁ : 0 < b₁) (ν : ℝ)
    (hφ'' : ∀ j : Fin b₁, 0 ≤ φ'' (B₁ j) ((A *ᵥ w.ofLp) (B₁ j))) :
    (pssnUpdate A φ'' B₁ B₂ w ρ hρ ν).matrix = ssnPrecond A φ'' B₁ ρ w := by
  rw [PssnState.matrix_def]; dsimp only [pssnUpdate, pssnSqrtHessian]
  exact (ssnPrecond_eq_transpose_mul_self_add B₁ ρ hb₁ hφ'').symm

/-- Nonnegativity of `(pssnUpdate ...).lambdaP` when `0 ≤ ν` and `φ'' ≥ 0` on `B₂`. -/
theorem pssnUpdate_lambdaP_nonneg {ρ ν : ℝ} (hρ : 0 < ρ) (hν : 0 ≤ ν)
    (hφ'' : ∀ j : Fin b₂, 0 ≤ φ'' (B₂ j) ((A *ᵥ w.ofLp) (B₂ j))) :
    0 ≤ (pssnUpdate A φ'' B₁ B₂ w ρ hρ ν).lambdaP := by
  dsimp only [pssnUpdate]
  exact ((posSemidef_ssnPrecond_of_nonneg hν A φ'' B₂ w hφ'').inv_sqrt_conj _).maxEigenvalue_nonneg

/-- `lambdaP` computed by `pssnUpdate` equals `‖(CFC.sqrt P)⁻¹ * Z * (CFC.sqrt P)⁻¹‖`. -/
theorem pssnUpdate_lambdaP_eq_l2_opNorm {ρ ν : ℝ} (hρ : 0 < ρ) (hν : 0 ≤ ν)
    (hφ'' : ∀ j : Fin b₂, 0 ≤ φ'' (B₂ j) ((A *ᵥ w.ofLp) (B₂ j))) :
    let P := (pssnSqrtHessian A φ'' B₁ w)ᵀ * pssnSqrtHessian A φ'' B₁ w + ρ • 1
    let Z := ssnPrecond A φ'' B₂ ν w
    (pssnUpdate A φ'' B₁ B₂ w ρ hρ ν).lambdaP =
      ‖((CFC.sqrt P)⁻¹ * Z * (CFC.sqrt P)⁻¹).toEuclideanLin.toContinuousLinearMap‖ := by
  intro P Z; dsimp only [pssnUpdate]
  exact ((posSemidef_ssnPrecond_of_nonneg hν A φ'' B₂ w hφ'').inv_sqrt_conj
    P).maxEigenvalue_eq_l2_opNorm

/-- If `P = Xᵀ * X + ρ • 1` is a `ζ`-spectral approximation to `Z`, then `lambdaP ≤ 1 + ζ`. -/
theorem pssnUpdate_lambdaP_le_of_isSpectralApprox {ρ ν ζ : ℝ} (hρ : 0 < ρ)
    (happrox : IsSpectralApprox ζ
      ((pssnSqrtHessian A φ'' B₁ w)ᵀ * pssnSqrtHessian A φ'' B₁ w + ρ • 1)
      (ssnPrecond A φ'' B₂ ν w)) :
    (pssnUpdate A φ'' B₁ B₂ w ρ hρ ν).lambdaP ≤ 1 + ζ := by
  dsimp only [pssnUpdate]
  set X := pssnSqrtHessian A φ'' B₁ w; set P := Xᵀ * X + ρ • 1; set Z := ssnPrecond A φ'' B₂ ν w
  have hP : P.PosDef := posDef_transpose_mul_self_add_smul_one X hρ
  have hS := isSymm_inv_sqrt_conj P Z (isSymm_ssnPrecond A φ'' B₂ ν w)
  change hS.maxEigenvalue ≤ 1 + ζ
  by_cases hp : Nonempty (Fin p)
  · refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    have hle := (Matrix.le_iff.mp (happrox.precond_loewner_bounds hP).2).dotProduct_mulVec_nonneg c
    rwa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hle
  · have _ : IsEmpty (Fin p) := not_nonempty_iff.mp hp
    rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]; exact happrox.one_add_pos.le

end PssnProps

/-- **`P_ssn.direction`** (`alg:ssn_dir`, `preconditioners.tex` lines 294–308): applies `P⁻¹`
using triangular solves (`L⁻¹ *ᵥ (Lᵀ⁻¹ *ᵥ ...)` for `Lᵀ * L = M` from `choleskyLower`). -/
def pssnDirection {b p : ℕ} (st : PssnState b p) (g : Fin p → ℝ) : Fin p → ℝ :=
  match st.factor with
  | .direct L => L⁻¹ *ᵥ (Lᵀ⁻¹ *ᵥ g)
  | .woodbury L => st.ρ⁻¹ • (g - st.Xᵀ *ᵥ (L⁻¹ *ᵥ (Lᵀ⁻¹ *ᵥ (st.X *ᵥ g))))

@[simp] theorem pssnDirection_direct {b p : ℕ} (ρ : ℝ) (X : Matrix (Fin b) (Fin p) ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) (lambdaP : ℝ) (g : Fin p → ℝ) :
    pssnDirection ⟨ρ, X, PssnFactor.direct L, lambdaP⟩ g = L⁻¹ *ᵥ (Lᵀ⁻¹ *ᵥ g) := rfl
@[simp] theorem pssnDirection_woodbury {b p : ℕ} (ρ : ℝ) (X : Matrix (Fin b) (Fin p) ℝ)
    (L : Matrix (Fin b) (Fin b) ℝ) (lambdaP : ℝ) (g : Fin p → ℝ) :
    pssnDirection ⟨ρ, X, PssnFactor.woodbury L, lambdaP⟩ g =
      ρ⁻¹ • (g - Xᵀ *ᵥ (L⁻¹ *ᵥ (Lᵀ⁻¹ *ᵥ (X *ᵥ g)))) := rfl

private lemma inv_mulVec_of_choleskyLower {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (v : Fin d → ℝ) :
    let L := hM.posSemidef.choleskyLower; L⁻¹ *ᵥ (Lᵀ⁻¹ *ᵥ v) = M⁻¹ *ᵥ v := by
  intro L
  have hL : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det L).mp (Matrix.isUnit_choleskyLower_of_posDef hM)
  have hLT : IsUnit Lᵀ.det := by simpa only [Matrix.det_transpose] using hL
  have hMinv : M⁻¹ = L⁻¹ * Lᵀ⁻¹ := by
    apply Matrix.inv_eq_right_inv; rw [← hM.posSemidef.transpose_choleskyLower_mul_self]
    calc (Lᵀ * L) * (L⁻¹ * Lᵀ⁻¹) = Lᵀ * (L * L⁻¹) * Lᵀ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Lᵀ * Lᵀ⁻¹ := by rw [Matrix.mul_nonsing_inv L hL, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Lᵀ hLT
  rw [hMinv, Matrix.mulVec_mulVec]

/-- **`P_ssn` direction exactness** (`alg:ssn_dir`, `lemma:ssn_cost`): in both branches
(`p ≤ b` direct and `b < p` Woodbury), `pssnDirection` equals `(Xᵀ * X + ρ • 1)⁻¹ *ᵥ g`. -/
theorem pssnDirection_eq_inv_mulVec {b p : ℕ} (X : Matrix (Fin b) (Fin p) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (lambdaP : ℝ) (g : Fin p → ℝ) :
    pssnDirection ⟨ρ, X, pssnCholeskyFactor X hρ, lambdaP⟩ g = (Xᵀ * X + ρ • 1)⁻¹ *ᵥ g := by
  by_cases hpb : p ≤ b
  · rw [pssnCholeskyFactor_of_le X hρ hpb, pssnDirection_direct]
    exact inv_mulVec_of_choleskyLower (posDef_transpose_mul_self_add_smul_one X hρ) g
  · rw [pssnCholeskyFactor_of_lt X hρ (lt_of_not_ge hpb), pssnDirection_woodbury,
      inv_mulVec_of_choleskyLower (posDef_self_mul_transpose_add_smul_one X hρ) (X *ᵥ g)]
    exact (ssn_woodbury_mulVec X hρ g).symm

/-- **`P_ssn` GLM equivalence**: `pssnDirection (pssnUpdate ...)` equals
`(ssnPrecond A φ'' B₁ ρ w)⁻¹ *ᵥ g` in both the direct and Woodbury branches. -/
theorem pssnDirection_ssnPrecond {n b₁ b₂ p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hb₁ : 0 < b₁)
    (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (ν : ℝ)
    (B₁ : Fin b₁ → Fin n) (B₂ : Fin b₂ → Fin n) (w : EuclideanSpace ℝ (Fin p))
    (hφ'' : ∀ j : Fin b₁, 0 ≤ φ'' (B₁ j) ((A *ᵥ w.ofLp) (B₁ j))) (g : Fin p → ℝ) :
    pssnDirection (pssnUpdate A φ'' B₁ B₂ w ρ hρ ν) g = (ssnPrecond A φ'' B₁ ρ w)⁻¹ *ᵥ g := by
  have hup : pssnUpdate A φ'' B₁ B₂ w ρ hρ ν = ⟨ρ, pssnSqrtHessian A φ'' B₁ w,
    pssnCholeskyFactor (pssnSqrtHessian A φ'' B₁ w) hρ,
    (pssnUpdate A φ'' B₁ B₂ w ρ hρ ν).lambdaP⟩ := rfl
  have hpre := ssnPrecond_eq_transpose_mul_self_add B₁ ρ hb₁ hφ''
  dsimp only at hpre; rw [hup, pssnDirection_eq_inv_mulVec]
  dsimp only [pssnSqrtHessian]; rw [← hpre]

end Pssn

/-! ### 3. SketchySVRG (`alg:sksvrg`) -/

section SketchySVRG

/-- Variance-reduced SVRG stochastic gradient estimator (`alg:sksvrg` line 123). -/
def svrgGradEst {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gF : Fin n → E → E) (gFull : E → E) (B : Finset (Fin n)) (w wHat : E) : E :=
  minibatchGrad gF B w - minibatchGrad gF B wHat + gFull wHat
theorem svrgGradEst_def {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gF : Fin n → E → E) (gFull : E → E) (B : Finset (Fin n)) (w wHat : E) :
    svrgGradEst gF gFull B w wHat =
      minibatchGrad gF B w - minibatchGrad gF B wHat + gFull wHat := rfl

/-- **Exact unbiasedness of `svrgGradEst` under `b_g`-nice sampling**. -/
theorem svrgGradEst_avg_powersetCard_eq {n b_g : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hb_pos : 1 ≤ b_g) (hb_le : b_g ≤ n) (gF : Fin n → E → E) (gFull : E → E) (w wHat : E)
    (hgFull : gFull wHat = (n : ℝ)⁻¹ • ∑ i : Fin n, gF i wHat) :
    (Nat.choose n b_g : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g, svrgGradEst gF gFull B w wHat =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gF i w := by
  have hconst : (Nat.choose n b_g : ℝ)⁻¹ •
      ∑ _B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g, gFull wHat = gFull wHat := by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_pos.mpr (Nat.choose_pos hb_le)).ne']
  have hS : (#(Finset.univ : Finset (Fin n))) = n := by simp
  have h1 : (Nat.choose n b_g : ℝ)⁻¹ •
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g, miniBatchAvg (fun i ↦ gF i w) B =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gF i w := by
    simpa [miniBatchAvg_def] using
      miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset (Fin n))) hb_pos (hS.symm ▸ hb_le)
        (fun i ↦ gF i w)
  have h2 : (Nat.choose n b_g : ℝ)⁻¹ •
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g, miniBatchAvg (fun i ↦ gF i wHat) B =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gF i wHat := by
    simpa [miniBatchAvg_def] using
      miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset (Fin n))) hb_pos (hS.symm ▸ hb_le)
        (fun i ↦ gF i wHat)
  simp only [svrgGradEst_def, minibatchGrad_def]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub, h1, h2, hconst, hgFull,
    sub_add_cancel]

/-- **Regularized vs. unregularized SVRG gradient identity** (`alg:sksvrg` lines 121–123). -/
theorem svrgGradEst_glm_reg_eq {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gf : Fin n → E → E) (gFullf : E → E) (ν : ℝ) {B : Finset (Fin n)} (hB : B.Nonempty)
    (w wHat : E) :
    let gF : Fin n → E → E := fun i u ↦ gf i u + ν • u
    let gFullF : E → E := fun u ↦ gFullf u + ν • u
    minibatchGrad gF B w = minibatchGrad gf B w + ν • w ∧
      svrgGradEst gF gFullF B w wHat = svrgGradEst gf gFullf B w wHat + ν • w := by
  intro gF gFullF
  have hreg : ∀ u : E, minibatchGrad gF B u = minibatchGrad gf B u + ν • u := fun u ↦ by
    rw [minibatchGrad_def, minibatchGrad_def]
    change miniBatchAvg (fun i ↦ gf i u + ν • u) B = miniBatchAvg (fun i ↦ gf i u) B + ν • u
    rw [miniBatchAvg_add, miniBatchAvg_const hB]
  refine ⟨hreg w, ?_⟩
  rw [svrgGradEst_def, svrgGradEst_def, hreg w, hreg wHat]; dsimp only [gFullF]; abel

/-- Inner-loop state of SketchySVRG (`alg:sksvrg`). -/
structure SketchySVRGState (p : ℕ) where
  /-- Current inner-loop iterate `w_{k}`. -/
  w : EuclideanSpace ℝ (Fin p)
  /-- Active preconditioner `P_k^{(s)}`. -/
  precond : Matrix (Fin p) (Fin p) ℝ
  /-- Active step size `η_k^{(s)}`. -/
  η : ℝ

section Loop
variable {n p : ℕ} (U : Set ℕ)
  (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
  (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
  (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))

/-- One inner iteration of SketchySVRG (`alg:sksvrg` lines 115–125) at `globalIdx = m * s + k`. -/
def sketchySVRGInnerStep (gBar wHat : EuclideanSpace ℝ (Fin p)) (B : Finset (Fin n))
    (globalIdx : ℕ) (st : SketchySVRGState p) : SketchySVRGState p :=
  let P' := @ite _ (globalIdx ∈ U) (Classical.propDecidable _) (updP globalIdx st.w) st.precond
  let η' := @ite _ (globalIdx ∈ U) (Classical.propDecidable _) (getLR globalIdx P') st.η
  { w := st.w - η' • P'⁻¹.toEuclideanLin (svrgGradEst gF (fun _ ↦ gBar) B st.w wHat),
    precond := P', η := η' }

/-- Internal inner-state sequence of SketchySVRG across steps `0, 1, ..., m`. -/
def sketchySVRGInnerStateSeq (m s : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (wHat : EuclideanSpace ℝ (Fin p))
    (B : Fin m → Finset (Fin n)) (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) :
    ℕ → SketchySVRGState p
  | 0 => { w := wHat, precond := P₀, η := η₀ }
  | k + 1 =>
    let prev := sketchySVRGInnerStateSeq m s gFull wHat B P₀ η₀ k
    if hk : k < m then
      sketchySVRGInnerStep U updP getLR gF (gFull wHat) wHat (B ⟨k, hk⟩) (m * s + k) prev
    else prev

/-- Full `m`-step inner loop of SketchySVRG (`alg:sksvrg` lines 112–126) in outer epoch `s`. -/
def sketchySVRGInnerRun (m s : ℕ) (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) : Fin (m + 1) → EuclideanSpace ℝ (Fin p) :=
  fun k ↦ (sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ k.val).w

@[simp] theorem sketchySVRGInnerRun_zero (m s : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (wHat : EuclideanSpace ℝ (Fin p))
    (B : Fin m → Finset (Fin n)) (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) :
    sketchySVRGInnerRun U updP getLR gF m s gFull wHat B P₀ η₀ 0 = wHat := rfl

end Loop

/-- SketchySVRG outer snapshot Option I (`alg:sksvrg` line 127): final inner iterate `w_m`. -/
def sketchySVRGOuterOptionI {m p : ℕ} (iterates : Fin (m + 1) → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) := iterates (Fin.last m)
theorem sketchySVRGOuterOptionI_def {m p : ℕ} (iterates : Fin (m + 1) → EuclideanSpace ℝ (Fin p)) :
    sketchySVRGOuterOptionI iterates = iterates (Fin.last m) := rfl

/-- SketchySVRG outer snapshot Option II (`alg:sksvrg` line 129): `w_t` for `t : Fin m`. -/
def sketchySVRGOuterOptionII {m p : ℕ} (iterates : Fin (m + 1) → EuclideanSpace ℝ (Fin p))
    (t : Fin m) : EuclideanSpace ℝ (Fin p) := iterates t.castSucc
theorem sketchySVRGOuterOptionII_def {m p : ℕ} (iterates : Fin (m + 1) → EuclideanSpace ℝ (Fin p))
    (t : Fin m) : sketchySVRGOuterOptionII iterates t = iterates t.castSucc := rfl

end SketchySVRG

/-! ### 4. SketchySAGA (`alg:sksaga`) -/

section SketchySAGA

/-- State of SketchySAGA (`alg:sksaga`), storing `w`, gradient table `ψ`, and table average `x`. -/
structure SketchySAGAState (n p : ℕ) where
  /-- Current iterate `w_k`. -/
  w : EuclideanSpace ℝ (Fin p)
  /-- Table of stored component gradients `ψ_i^k`. -/
  ψ : Fin n → EuclideanSpace ℝ (Fin p)
  /-- Running average `x_k = n⁻¹ • ∑ i, ψ_i^k` of stored gradients. -/
  x : EuclideanSpace ℝ (Fin p)
  /-- Active preconditioner `P_k`. -/
  precond : Matrix (Fin p) (Fin p) ℝ
  /-- Active step size `η_k`. -/
  η : ℝ

/-- Initial state of SketchySAGA (`alg:sksaga` line 235): `ψ₀ = 0` and `x₀ = 0`. -/
def sketchySAGAInit {n p : ℕ} (w₀ : EuclideanSpace ℝ (Fin p))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) : SketchySAGAState n p :=
  { w := w₀, ψ := 0, x := 0, precond := P₀, η := η₀ }
theorem sketchySAGAInit_def (n : ℕ) {p : ℕ} (w₀ : EuclideanSpace ℝ (Fin p))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) :
    sketchySAGAInit (n := n) w₀ P₀ η₀ = { w := w₀, ψ := 0, x := 0, precond := P₀, η := η₀ } := rfl

/-- Variance-reduced SAGA gradient estimator (`alg:sksaga` lines 246–247). -/
def sagaGradEst {n p : ℕ} (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (B : Finset (Fin n)) (st : SketchySAGAState n p) : EuclideanSpace ℝ (Fin p) :=
  st.x + (B.card : ℝ)⁻¹ • ∑ i ∈ B, (gF i st.w - st.ψ i)
theorem sagaGradEst_def {n p : ℕ} (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (B : Finset (Fin n)) (st : SketchySAGAState n p) :
    sagaGradEst gF B st = st.x + (B.card : ℝ)⁻¹ • ∑ i ∈ B, (gF i st.w - st.ψ i) := rfl

section Step
variable {n p : ℕ} (U : Set ℕ)
  (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
  (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
  (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))

/-- One iteration of SketchySAGA (`alg:sksaga` lines 240–255). -/
def sketchySAGAStep (B : Finset (Fin n)) (k : ℕ) (st : SketchySAGAState n p) :
    SketchySAGAState n p :=
  let P' := @ite _ (k ∈ U) (Classical.propDecidable _) (updP k st.w) st.precond
  let η' := @ite _ (k ∈ U) (Classical.propDecidable _) (getLR k P') st.η
  let aux := ∑ i ∈ B, (gF i st.w - st.ψ i)
  let ψ' := fun i : Fin n ↦ if i ∈ B then gF i st.w else st.ψ i
  { w := st.w - η' • P'⁻¹.toEuclideanLin (st.x + (B.card : ℝ)⁻¹ • aux),
    ψ := ψ', x := st.x + (n : ℝ)⁻¹ • aux, precond := P', η := η' }

/-- **SketchySAGA table-average invariant**: `x = n⁻¹ • ∑ i, ψ i` is preserved across steps. -/
theorem sketchySAGA_step_invariant (B : Finset (Fin n)) (k : ℕ) (st : SketchySAGAState n p)
    (hinv : st.x = (n : ℝ)⁻¹ • ∑ i : Fin n, st.ψ i) :
    let st' := sketchySAGAStep U updP getLR gF B k st
    st'.x = (n : ℝ)⁻¹ • ∑ i : Fin n, st'.ψ i := by
  have hsum : ∑ i : Fin n, (if i ∈ B then gF i st.w else st.ψ i) =
      (∑ i : Fin n, st.ψ i) + ∑ i ∈ B, (gF i st.w - st.ψ i) := by
    have hsplit : ∀ i : Fin n, (if i ∈ B then gF i st.w else st.ψ i) =
        st.ψ i + if i ∈ B then (gF i st.w - st.ψ i) else 0 := fun i ↦ by
      by_cases hi : i ∈ B <;> simp [hi]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  dsimp only [sketchySAGAStep]; rw [hsum, smul_add, ← hinv]

end Step

/-- Initial SketchySAGA table-average invariant `x₀ = n⁻¹ • ∑ i, ψ₀ i`. -/
theorem sketchySAGA_init_invariant (n : ℕ) {p : ℕ} (w₀ : EuclideanSpace ℝ (Fin p))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) :
    (sketchySAGAInit (n := n) w₀ P₀ η₀).x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (sketchySAGAInit (n := n) w₀ P₀ η₀).ψ i := by
  simp [sketchySAGAInit_def]

/-- **Exact unbiasedness of SketchySAGA** under `st.x = n⁻¹ • ∑ i, st.ψ i` and `1 ≤ b_g ≤ n`. -/
theorem sketchySAGA_grad_unbiased {n b_g p : ℕ} (hb_pos : 1 ≤ b_g) (hb_le : b_g ≤ n)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (st : SketchySAGAState n p) (hinv : st.x = (n : ℝ)⁻¹ • ∑ i : Fin n, st.ψ i) :
    (Nat.choose n b_g : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g, sagaGradEst gF B st =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gF i st.w := by
  have hconst : (Nat.choose n b_g : ℝ)⁻¹ •
      ∑ _B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g, st.x = st.x := by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_pos.mpr (Nat.choose_pos hb_le)).ne']
  have hS : (#(Finset.univ : Finset (Fin n))) = n := by simp
  have havg : (Nat.choose n b_g : ℝ)⁻¹ •
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g,
        miniBatchAvg (fun i ↦ gF i st.w - st.ψ i) B =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (gF i st.w - st.ψ i) := by
    simpa [miniBatchAvg_def] using
      miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset (Fin n))) hb_pos (hS.symm ▸ hb_le)
        (fun i ↦ gF i st.w - st.ψ i)
  simp only [sagaGradEst_def]; rw [Finset.sum_add_distrib, smul_add, hconst]
  simp_rw [← miniBatchAvg_def (fun i ↦ gF i st.w - st.ψ i)]
  rw [havg, Finset.sum_sub_distrib, smul_sub, hinv, add_sub_cancel]

end SketchySAGA

/-! ### 5. SketchyKatyusha (`alg:skkat`) -/

section SketchyKatyusha

/-- Negative-momentum combination `θ₁ • z + θ₂ • y + (1 - θ₁ - θ₂) • w` (`alg:skkat` line 348). -/
def katyushaNegMomentum {E : Type*} [AddCommGroup E] [Module ℝ E] (θ₁ θ₂ : ℝ) (z y w : E) : E :=
  θ₁ • z + θ₂ • y + (1 - θ₁ - θ₂) • w
theorem katyushaNegMomentum_def {E : Type*} [AddCommGroup E] [Module ℝ E] (θ₁ θ₂ : ℝ) (z y w : E) :
    katyushaNegMomentum θ₁ θ₂ z y w = θ₁ • z + θ₂ • y + (1 - θ₁ - θ₂) • w := rfl

/-- State of SketchyKatyusha (`alg:skkat`). -/
structure SketchyKatyushaState (p : ℕ) where
  /-- Primal iterate `w_k`. -/
  w : EuclideanSpace ℝ (Fin p)
  /-- Snapshot iterate `y`. -/
  y : EuclideanSpace ℝ (Fin p)
  /-- Mirror-descent iterate `z_k`. -/
  z : EuclideanSpace ℝ (Fin p)
  /-- Full gradient `gFull y` at the current snapshot. -/
  gBar : EuclideanSpace ℝ (Fin p)
  /-- Active preconditioner `P_k`. -/
  precond : Matrix (Fin p) (Fin p) ℝ
  /-- Active preconditioned smoothness estimate `L_k`. -/
  L : ℝ
  /-- Active preconditioned strong-convexity ratio `σ_k = μ / L_k`. -/
  σ : ℝ
  /-- Momentum weight `θ₁`. -/
  θ₁ : ℝ
  /-- Snapshot momentum weight `θ₂`. -/
  θ₂ : ℝ
  /-- Mirror-descent step size `η_k`. -/
  η : ℝ

/-- Initial state of SketchyKatyusha (`alg:skkat` lines 335, 344–346). -/
def sketchyKatyushaInit {p : ℕ} (n : ℕ) (w₀ : EuclideanSpace ℝ (Fin p))
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (L₀ μ α θ₂ : ℝ) : SketchyKatyushaState p :=
  let σ₀ := μ / L₀; let θ₁₀ := min (Real.sqrt (α * (n : ℝ) * σ₀)) (1 / 2)
  { w := w₀, y := w₀, z := w₀, gBar := gFull w₀, precond := P₀, L := L₀, σ := σ₀,
    θ₁ := θ₁₀, θ₂ := θ₂, η := θ₂ / ((1 + θ₂) * θ₁₀) }

section Step
variable {n p : ℕ} (N : ℕ) (U : Set ℕ)
  (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
  (estL : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ) (μ α : ℝ)
  (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
  (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))

/-- One iteration of SketchyKatyusha (`alg:skkat`, `algorithms.tex` lines 340–360).
Line 352 prints `\widehat∇f(x_k) - \widehat∇f(y) + \bar{g}`, whereas lines 350–351 evaluate
`\widehat∇F(x_k)` and `\widehat∇F(y)`; this uses `svrgGradEst gF (fun _ ↦ st.gBar) B x_k st.y`,
required for unbiasedness when `x_k ≠ st.y`. -/
def sketchyKatyushaStep (B : Finset (Fin n)) (updateSnapshot : Bool) (k : ℕ)
    (st : SketchyKatyushaState p) : SketchyKatyushaState p :=
  let P' := @ite _ (k ∈ U) (Classical.propDecidable _) (updP k st.w) st.precond
  let L' := @ite _ (k ∈ U) (Classical.propDecidable _) (estL k P') st.L
  let σ' := @ite _ (k ∈ U) (Classical.propDecidable _) (μ / L') st.σ
  let θ₁' := @ite _ (k ∈ U) (Classical.propDecidable _)
    (min (Real.sqrt (α * (N : ℝ) * σ')) (1 / 2)) st.θ₁
  let η' := @ite _ (k ∈ U) (Classical.propDecidable _) (st.θ₂ / ((1 + st.θ₂) * θ₁')) st.η
  let x_k := katyushaNegMomentum θ₁' st.θ₂ st.z st.y st.w
  let v_k := P'⁻¹.toEuclideanLin (svrgGradEst gF (fun _ ↦ st.gBar) B x_k st.y)
  let z' := (1 + η' * σ')⁻¹ • ((η' * σ') • x_k + st.z - (η' / L') • v_k)
  { w := x_k + θ₁' • (z' - st.z), y := if updateSnapshot then st.w else st.y, z := z',
    gBar := if updateSnapshot then gFull st.w else st.gBar,
    precond := P', L := L', σ := σ', θ₁ := θ₁', θ₂ := st.θ₂, η := η' }

/-- Preservation of the snapshot full-gradient invariant `st.gBar = gFull st.y`. -/
theorem sketchyKatyusha_snapshot_invariant (B : Finset (Fin n)) (updateSnapshot : Bool) (k : ℕ)
    (st : SketchyKatyushaState p) (hinv : st.gBar = gFull st.y) :
    let st' := sketchyKatyushaStep N U updP estL μ α gF gFull B updateSnapshot k st
    st'.gBar = gFull st'.y := by
  dsimp only [sketchyKatyushaStep]; cases updateSnapshot <;> simp [hinv]

end Step

/-- **Convex combination property of `katyushaNegMomentum`** (`algorithms.tex` line 373). -/
theorem sketchyKatyusha_x_convexComb {E : Type*} [AddCommGroup E] [Module ℝ E]
    {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂) (hsum : θ₁ + θ₂ ≤ 1) (z y w : E) :
    katyushaNegMomentum θ₁ θ₂ z y w ∈ convexHull ℝ ({z, y, w} : Set E) := by
  rw [katyushaNegMomentum_def]
  have hc := convex_iff_add_mem.mp (convex_convexHull ℝ ({z, y, w} : Set E))
  have hz : z ∈ convexHull ℝ ({z, y, w} : Set E) := subset_convexHull ℝ _ (by simp)
  have hy : y ∈ convexHull ℝ ({z, y, w} : Set E) := subset_convexHull ℝ _ (by simp)
  have hw : w ∈ convexHull ℝ ({z, y, w} : Set E) := subset_convexHull ℝ _ (by simp)
  rcases eq_or_lt_of_le (add_nonneg h1 h2) with h0 | hpos
  · have h10 : θ₁ = 0 := by linarith
    have h20 : θ₂ = 0 := by linarith
    simpa [h10, h20] using hw
  · set s := θ₁ + θ₂
    have hp1 := hc hz hy (div_nonneg h1 hpos.le) (div_nonneg h2 hpos.le)
      (by rw [← add_div, div_self hpos.ne'])
    convert hc hp1 hw hpos.le (sub_nonneg.mpr hsum) (by ring : s + (1 - s) = 1) using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
      mul_div_cancel₀ _ hpos.ne', show 1 - s = 1 - θ₁ - θ₂ by dsimp [s]; ring]

/-- **Exact unbiasedness of SketchyKatyusha's variance-reduced gradient**. -/
theorem sketchyKatyusha_grad_unbiased {n b_g p : ℕ} (hb_pos : 1 ≤ b_g) (hb_le : b_g ≤ n)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (st : SketchyKatyushaState p) (x : EuclideanSpace ℝ (Fin p))
    (hinv : st.gBar = (n : ℝ)⁻¹ • ∑ i : Fin n, gF i st.y) :
    (Nat.choose n b_g : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g,
          svrgGradEst gF (fun _ ↦ st.gBar) B x st.y =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gF i x :=
  svrgGradEst_avg_powersetCard_eq hb_pos hb_le gF (fun _ ↦ st.gBar) x st.y hinv

end SketchyKatyusha

/-! ### 6. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

/-- **Concrete `Fin 2` non-vacuity witness** verifying `pssnUpdate`/`pssnDirection` (Woodbury
and direct), `promiseMetaRun` carry-over, `svrgGradEst`/`sketchySVRGInnerRun`, `sketchySAGA`,
and `sketchyKatyusha` on `A = diagonal ![2, 1]`. -/
theorem exists_algorithms_witness_fin_two :
    Nontrivial (Fin 2) ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
      let φ'' : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
      let B₁w : Fin 1 → Fin 2 := ![0]; let B₁d : Fin 2 → Fin 2 := ![0, 1]
      let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]; let g : Fin 2 → ℝ := ![3, 5]
      let gf : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun i u ↦ (A *ᵥ u.ofLp) i • WithLp.toLp 2 (A i)
      let gF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun i u ↦ gf i u + (1 / 2 : ℝ) • u
      let gFull : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun u ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, gF i u
      let updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
        fun _ _ ↦ ssnPrecond A φ'' B₁d 1 w₀
      let stW := pssnUpdate A φ'' B₁w B₁d w₀ 1 one_pos (1 / 2)
      let stD := pssnUpdate A φ'' B₁d B₁d w₀ 1 one_pos (1 / 2)
      let r := promiseMetaRun ({0} : Set ℕ) (fun _ _ ↦ ssnPrecond A φ'' B₁w 1 w₀)
        (fun _ _ ↦ 1 / 2) (fun _ u ↦ gFull u) (fun u _ v η ↦ u - η • v) ⟨w₀, 1, 1, 0⟩
      let s₀ := sketchySAGAInit (n := 2) w₀ 1 (1 / 2)
      let s₁ := sketchySAGAStep ({0} : Set ℕ) updP (fun _ _ ↦ 1 / 2) gF {0} 0 s₀
      let k₀ := sketchyKatyushaInit 2 w₀ gFull 1 1 (1 / 2) (2 / 3) (1 / 2)
      let k₁ := sketchyKatyushaStep 2 ({0} : Set ℕ) updP (fun _ _ ↦ 1) (1 / 2) (2 / 3) gF gFull
        {0} true 0 k₀
      (pssnDirection stW g = (ssnPrecond A φ'' B₁w 1 w₀)⁻¹ *ᵥ g ∧ 0 ≤ stW.lambdaP) ∧
        (pssnDirection stD g = (ssnPrecond A φ'' B₁d 1 w₀)⁻¹ *ᵥ g ∧ 0 ≤ stD.lambdaP) ∧
        ((r 2).precond = ssnPrecond A φ'' B₁w 1 w₀ ∧ (r 2).lastUpdate = 0) ∧
        ((Nat.choose 2 1 : ℝ)⁻¹ • ∑ B ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
            svrgGradEst gF gFull B w₀ 0 = (2 : ℝ)⁻¹ • ∑ i : Fin 2, gF i w₀ ∧
          svrgGradEst gF gFull {0} w₀ 0 =
            svrgGradEst gf (fun u ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, gf i u) {0} w₀ 0 + (1 / 2 : ℝ) • w₀ ∧
          sketchySVRGOuterOptionII (sketchySVRGInnerRun ({0} : Set ℕ) updP (fun _ _ ↦ 1 / 2) gF
            2 0 gFull 0 ![{0}, {1}] 1 (1 / 2)) 0 = 0) ∧
        (s₀.x = (2 : ℝ)⁻¹ • ∑ i : Fin 2, s₀.ψ i ∧ s₁.x = (2 : ℝ)⁻¹ • ∑ i : Fin 2, s₁.ψ i ∧
          s₁.ψ 0 ≠ 0 ∧ (Nat.choose 2 1 : ℝ)⁻¹ • ∑ B ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
            sagaGradEst gF B s₁ = (2 : ℝ)⁻¹ • ∑ i : Fin 2, gF i s₁.w) ∧
        (katyushaNegMomentum k₁.θ₁ k₁.θ₂ k₀.z k₀.y k₀.w ∈
            convexHull ℝ ({k₀.z, k₀.y, k₀.w} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          k₁.gBar = gFull k₁.y ∧ (Nat.choose 2 1 : ℝ)⁻¹ •
            ∑ B ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
              svrgGradEst gF (fun _ ↦ k₁.gBar) B k₁.w k₁.y =
                (2 : ℝ)⁻¹ • ∑ i : Fin 2, gF i k₁.w) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  set φ'' : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
  set B₁w : Fin 1 → Fin 2 := ![0]; set B₁d : Fin 2 → Fin 2 := ![0, 1]
  set w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]; set g : Fin 2 → ℝ := ![3, 5]
  set gf : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i u ↦ (A *ᵥ u.ofLp) i • WithLp.toLp 2 (A i)
  set gF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i u ↦ gf i u + (1 / 2 : ℝ) • u
  set gFull : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, gF i u
  set updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ ↦ ssnPrecond A φ'' B₁d 1 w₀
  set r := promiseMetaRun ({0} : Set ℕ) (fun _ _ ↦ ssnPrecond A φ'' B₁w 1 w₀)
    (fun _ _ ↦ 1 / 2) (fun _ u ↦ gFull u) (fun u _ v η ↦ u - η • v) ⟨w₀, 1, 1, 0⟩
  set s₀ := sketchySAGAInit (n := 2) w₀ 1 (1 / 2)
  set s₁ := sketchySAGAStep ({0} : Set ℕ) updP (fun _ _ ↦ 1 / 2) gF {0} 0 s₀
  set k₀ := sketchyKatyushaInit 2 w₀ gFull 1 1 (1 / 2) (2 / 3) (1 / 2)
  set k₁ := sketchyKatyushaStep 2 ({0} : Set ℕ) updP (fun _ _ ↦ 1) (1 / 2) (2 / 3) gF gFull
    {0} true 0 k₀
  have h0 : (0 : ℕ) ∈ ({0} : Set ℕ) := Set.mem_singleton 0
  have hmeta : (r 2).precond = ssnPrecond A φ'' B₁w 1 w₀ ∧ (r 2).lastUpdate = 0 := by
    have hstep0 : (r 1).precond = ssnPrecond A φ'' B₁w 1 w₀ ∧ (r 1).lastUpdate = 0 := by
      dsimp only [r]; rw [promiseMetaRun_succ, promiseMetaRun_zero,
        promiseMetaStep_of_mem ({0} : Set ℕ) _ _ _ _ h0 ⟨w₀, 1, 1, 0⟩]; exact ⟨rfl, rfl⟩
    have hconst := promiseMetaRun_precond_const_of_not_mem ({0} : Set ℕ)
      (fun _ _ ↦ ssnPrecond A φ'' B₁w 1 w₀) (fun _ _ ↦ 1 / 2) (fun _ u ↦ gFull u)
      (fun u _ v η ↦ u - η • v) ⟨w₀, 1, 1, 0⟩ (by decide : 1 ≤ 2)
      fun m _ _ ↦ by simp [show m = 1 by omega]
    exact ⟨hconst.1.trans hstep0.1, hconst.2.2.trans hstep0.2⟩
  have hsvrg_reg : svrgGradEst gF gFull {0} w₀ 0 =
      svrgGradEst gf (fun u ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, gf i u) {0} w₀ 0 + (1 / 2 : ℝ) • w₀ := by
    have hgfull_eq : gFull = fun u ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, gf i u + (1 / 2 : ℝ) • u := by
      ext u j; simp [gFull, gF, Finset.sum_add_distrib, smul_add, Fin.sum_univ_two, two_smul]; ring
    rw [hgfull_eq]
    exact (svrgGradEst_glm_reg_eq gf (fun u ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, gf i u) (1 / 2)
      (Finset.singleton_nonempty 0) w₀ 0).2
  have hs₀_inv := sketchySAGA_init_invariant 2 w₀ 1 (1 / 2)
  have hs₁_inv := sketchySAGA_step_invariant ({0} : Set ℕ) updP (fun _ _ ↦ 1 / 2) gF {0} 0 s₀
    hs₀_inv
  have hs₁_ne : s₁.ψ 0 ≠ 0 := by
    intro hz
    have hc : (s₁.ψ 0).ofLp 0 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hz
    simp [s₁, s₀, sketchySAGAStep, sketchySAGAInit_def, gF, gf, A, w₀, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at hc
    norm_num at hc
  have hk₁_conv : katyushaNegMomentum k₁.θ₁ k₁.θ₂ k₀.z k₀.y k₀.w ∈
      convexHull ℝ ({k₀.z, k₀.y, k₀.w} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hθ₁ : k₁.θ₁ = min (Real.sqrt ((2 / 3 : ℝ) * (2 : ℝ) * ((1 / 2 : ℝ) / 1))) (1 / 2) := by
      classical
      simp [k₁, sketchyKatyushaStep, h0]
    have hθ₂ : k₁.θ₂ = 1 / 2 := rfl
    have hk₁_nn : 0 ≤ k₁.θ₁ := by
      rw [hθ₁]; exact le_min (Real.sqrt_nonneg _) (by norm_num)
    exact sketchyKatyusha_x_convexComb hk₁_nn (by rw [hθ₂]; norm_num)
      (by linarith [show k₁.θ₁ ≤ 1 / 2 by rw [hθ₁]; exact min_le_right _ _, hθ₂])
      k₀.z k₀.y k₀.w
  have hk₁_inv := sketchyKatyusha_snapshot_invariant 2 ({0} : Set ℕ) updP (fun _ _ ↦ 1)
    (1 / 2) (2 / 3) gF gFull {0} true 0 k₀ rfl
  exact ⟨⟨pssnDirection_ssnPrecond one_pos (by decide : 0 < 1) A φ'' (1 / 2) B₁w B₁d w₀
      (fun _ ↦ zero_le_one) g, pssnUpdate_lambdaP_nonneg A φ'' B₁w B₁d w₀ one_pos (by norm_num)
      (fun _ ↦ zero_le_one)⟩,
    ⟨pssnDirection_ssnPrecond one_pos (by decide : 0 < 2) A φ'' (1 / 2) B₁d B₁d w₀
      (fun _ ↦ zero_le_one) g, pssnUpdate_lambdaP_nonneg A φ'' B₁d B₁d w₀ one_pos (by norm_num)
      (fun _ ↦ zero_le_one)⟩,
    hmeta,
    ⟨svrgGradEst_avg_powersetCard_eq (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) gF gFull w₀ 0 rfl,
      hsvrg_reg, by rw [sketchySVRGOuterOptionII_def, Fin.castSucc_zero, sketchySVRGInnerRun_zero]⟩,
    ⟨hs₀_inv, hs₁_inv, hs₁_ne, sketchySAGA_grad_unbiased (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) gF
      s₁ hs₁_inv⟩,
    ⟨hk₁_conv, hk₁_inv, sketchyKatyusha_grad_unbiased (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) gF k₁
      k₁.w hk₁_inv⟩⟩

end Witnesses

end Papers.arxiv_2309_02014
