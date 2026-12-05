module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Lundquist, Andrew Winters, and Jan
   Nordström, "Encapsulated generalized summation-by-parts formulations for curvilinear and
   non-conforming meshes", arXiv:2305.18195 (v1), https://arxiv.org/abs/2305.18195v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Core Definitions for Encapsulated Generalized Summation-by-Parts Operators

Shared definitions for the formalization of Lundquist, Winters, and Nordström,
*Encapsulated generalized summation-by-parts formulations for curvilinear and non-conforming
meshes* (`arXiv:2305.18195v1`), inside `namespace Papers.arxiv_2305_18195`.
-/

@[expose] public section

namespace Papers.arxiv_2305_18195

open scoped Matrix BigOperators

/-! ### 1. Encapsulated Generalized SBP and Variable-Coefficient Operators -/

/-- Algebraic generalized summation-by-parts (SBP) property for an undivided difference matrix `Q`
with volume-to-surface projection operator `E`, diagonal surface quadrature weights `pS`, and
outward unit normal component `nS`: `Q + Qᵀ = Eᵀ * diag(pS) * diag(nS) * E`. -/
def IsGeneralizedSBP {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ) : Prop :=
  Q + Qᵀ = Eᵀ * Matrix.diagonal pS * Matrix.diagonal nS * E

theorem isGeneralizedSBP_def {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ) :
    IsGeneralizedSBP Q E pS nS =
      (Q + Qᵀ = Eᵀ * Matrix.diagonal pS * Matrix.diagonal nS * E) := rfl

@[simp, grind =]
theorem isGeneralizedSBP_iff {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ) :
    IsGeneralizedSBP Q E pS nS ↔
      Q + Qᵀ = Eᵀ * Matrix.diagonal pS * Matrix.diagonal nS * E := Iff.rfl

/-- Diagonal-norm generalized summation-by-parts partial derivative operator: strictly positive
volume quadrature weights `pV`, strictly positive surface quadrature weights `pS`, and the
generalized SBP property for the stiffness matrix `Q = diag(pV) * D`. -/
def IsGeneralizedSBPOp {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (pV : ι → ℝ) (D : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ) : Prop :=
  (∀ i, 0 < pV i) ∧ (∀ j, 0 < pS j) ∧ IsGeneralizedSBP (Matrix.diagonal pV * D) E pS nS

theorem isGeneralizedSBPOp_def {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (pV : ι → ℝ) (D : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ) :
    IsGeneralizedSBPOp pV D E pS nS =
      ((∀ i, 0 < pV i) ∧ (∀ j, 0 < pS j) ∧
        IsGeneralizedSBP (Matrix.diagonal pV * D) E pS nS) := rfl

@[simp, grind =]
theorem isGeneralizedSBPOp_iff {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (pV : ι → ℝ) (D : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ) :
    IsGeneralizedSBPOp pV D E pS nS ↔
      (∀ i, 0 < pV i) ∧ (∀ j, 0 < pS j) ∧
        IsGeneralizedSBP (Matrix.diagonal pV * D) E pS nS := Iff.rfl

/-- Penalty-corrected variable-coefficient generalized SBP stiffness matrix
`Q_{φ, ψ} = diag(ψV) Q diag(φV) + (1 / 2) (diag(ψS) E + E diag(ψV))ᵀ P_S N_S
(diag(φS) E - E diag(φV))`. -/
noncomputable def varCoeffStiffness {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ)
    (φV ψV : ι → ℝ) (φS ψS : σ → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal ψV * Q * Matrix.diagonal φV +
    (1 / 2 : ℝ) • ((Matrix.diagonal ψS * E + E * Matrix.diagonal ψV)ᵀ *
      Matrix.diagonal pS * Matrix.diagonal nS *
      (Matrix.diagonal φS * E - E * Matrix.diagonal φV))

theorem varCoeffStiffness_def {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ)
    (φV ψV : ι → ℝ) (φS ψS : σ → ℝ) :
    varCoeffStiffness Q E pS nS φV ψV φS ψS =
      Matrix.diagonal ψV * Q * Matrix.diagonal φV +
        (1 / 2 : ℝ) • ((Matrix.diagonal ψS * E + E * Matrix.diagonal ψV)ᵀ *
          Matrix.diagonal pS * Matrix.diagonal nS *
          (Matrix.diagonal φS * E - E * Matrix.diagonal φV)) := rfl

@[simp, grind =]
theorem varCoeffStiffness_apply {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ)
    (φV ψV : ι → ℝ) (φS ψS : σ → ℝ) (i j : ι) :
    varCoeffStiffness Q E pS nS φV ψV φS ψS i j =
      ψV i * Q i j * φV j +
        (1 / 2 : ℝ) * (((Matrix.diagonal ψS * E + E * Matrix.diagonal ψV)ᵀ *
          Matrix.diagonal pS * Matrix.diagonal nS *
          (Matrix.diagonal φS * E - E * Matrix.diagonal φV)) i j) := by
  rw [varCoeffStiffness_def, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]

/-- Penalty-corrected variable-coefficient generalized SBP derivative operator
`D_{φ, ψ} = diag(pV⁻¹) * Q_{φ, ψ}`. -/
noncomputable def varCoeffDiff {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (pV : ι → ℝ) (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ)
    (φV ψV : ι → ℝ) (φS ψS : σ → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (pV i)⁻¹) * varCoeffStiffness Q E pS nS φV ψV φS ψS

theorem varCoeffDiff_def {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (pV : ι → ℝ) (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ)
    (φV ψV : ι → ℝ) (φS ψS : σ → ℝ) :
    varCoeffDiff pV Q E pS nS φV ψV φS ψS =
      Matrix.diagonal (fun i ↦ (pV i)⁻¹) * varCoeffStiffness Q E pS nS φV ψV φS ψS := rfl

@[simp, grind =]
theorem varCoeffDiff_apply {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (pV : ι → ℝ) (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ)
    (φV ψV : ι → ℝ) (φS ψS : σ → ℝ) (i j : ι) :
    varCoeffDiff pV Q E pS nS φV ψV φS ψS i j =
      (pV i)⁻¹ * varCoeffStiffness Q E pS nS φV ψV φS ψS i j := by
  rw [varCoeffDiff_def, Matrix.diagonal_mul]

/-! ### 2. 1D Boundary Projection and 2D Reference Boundary Faces -/

/-- 1D boundary projection matrix `E ∈ ℝ^{2 × ι}` with row `0` given by the left projection vector
`eL` and row `1` given by the right projection vector `eR`. -/
def boundaryProj1D {ι : Type*} (eL eR : ι → ℝ) : Matrix (Fin 2) ι ℝ :=
  Matrix.of fun k j ↦ if k = 0 then eL j else eR j

theorem boundaryProj1D_def {ι : Type*} (eL eR : ι → ℝ) :
    boundaryProj1D eL eR = Matrix.of fun k j ↦ if k = 0 then eL j else eR j := rfl

@[simp, grind =]
theorem boundaryProj1D_apply {ι : Type*} (eL eR : ι → ℝ) (k : Fin 2) (j : ι) :
    boundaryProj1D eL eR k j = if k = 0 then eL j else eR j := rfl

/-- 1D generalized summation-by-parts property: `Q + Qᵀ = eR eRᵀ - eL eLᵀ`. -/
def IsGeneralizedSBP1D {ι : Type*} (Q : Matrix ι ι ℝ) (eL eR : ι → ℝ) : Prop :=
  Q + Qᵀ = Matrix.vecMulVec eR eR - Matrix.vecMulVec eL eL

theorem isGeneralizedSBP1D_def {ι : Type*} (Q : Matrix ι ι ℝ) (eL eR : ι → ℝ) :
    IsGeneralizedSBP1D Q eL eR =
      (Q + Qᵀ = Matrix.vecMulVec eR eR - Matrix.vecMulVec eL eL) := rfl

@[simp, grind =]
theorem isGeneralizedSBP1D_iff_eq {ι : Type*} (Q : Matrix ι ι ℝ) (eL eR : ι → ℝ) :
    IsGeneralizedSBP1D Q eL eR ↔
      Q + Qᵀ = Matrix.vecMulVec eR eR - Matrix.vecMulVec eL eL := Iff.rfl

/-- The four boundary faces of the reference unit square `[0, 1]^2`: East (`ξ = 1`),
West (`ξ = 0`), North (`η = 1`), and South (`η = 0`). -/
inductive TensorFace (ιξ ιη : Type*) : Type _
  | east : ιη → TensorFace ιξ ιη
  | west : ιη → TensorFace ιξ ιη
  | north : ιξ → TensorFace ιξ ιη
  | south : ιξ → TensorFace ιξ ιη
  deriving DecidableEq

/-- Equivalence between `TensorFace ιξ ιη` and `(ιη ⊕ ιη) ⊕ (ιξ ⊕ ιξ)`. -/
def tensorFaceEquiv (ιξ ιη : Type*) :
    TensorFace ιξ ιη ≃ (ιη ⊕ ιη) ⊕ (ιξ ⊕ ιξ) where
  toFun
    | .east j => Sum.inl (Sum.inl j)
    | .west j => Sum.inl (Sum.inr j)
    | .north i => Sum.inr (Sum.inl i)
    | .south i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl (Sum.inl j) => .east j
    | Sum.inl (Sum.inr j) => .west j
    | Sum.inr (Sum.inl i) => .north i
    | Sum.inr (Sum.inr i) => .south i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (j | j) | (i | i) <;> rfl

@[simp]
theorem tensorFaceEquiv_symm_inl_inl (ιξ ιη : Type*) (j : ιη) :
    (tensorFaceEquiv ιξ ιη).symm (Sum.inl (Sum.inl j)) = .east j := rfl

@[simp]
theorem tensorFaceEquiv_symm_inl_inr (ιξ ιη : Type*) (j : ιη) :
    (tensorFaceEquiv ιξ ιη).symm (Sum.inl (Sum.inr j)) = .west j := rfl

@[simp]
theorem tensorFaceEquiv_symm_inr_inl (ιξ ιη : Type*) (i : ιξ) :
    (tensorFaceEquiv ιξ ιη).symm (Sum.inr (Sum.inl i)) = .north i := rfl

@[simp]
theorem tensorFaceEquiv_symm_inr_inr (ιξ ιη : Type*) (i : ιξ) :
    (tensorFaceEquiv ιξ ιη).symm (Sum.inr (Sum.inr i)) = .south i := rfl

/-- `Fintype` instance on `TensorFace ιξ ιη` inherited from `ιξ` and `ιη`. -/
instance instFintypeTensorFace {ιξ ιη : Type*} [Fintype ιξ] [Fintype ιη] :
    Fintype (TensorFace ιξ ιη) :=
  Fintype.ofEquiv ((ιη ⊕ ιη) ⊕ (ιξ ⊕ ιξ)) (tensorFaceEquiv ιξ ιη).symm

/-! ### 3. Multi-Block Assembly and Pairwise IPP Definitions -/

/-- Block restriction matrix restricting a global vector indexed by `(a : ι) × T a` onto subdomain
`m` indexed by `T m`. -/
def blockRestr {ι : Type*} [DecidableEq ι] (T : ι → Type*) [∀ m, DecidableEq (T m)] (m : ι) :
    Matrix (T m) ((a : ι) × T a) ℝ :=
  Matrix.of fun i x ↦ if h : x.1 = m then (if h ▸ x.2 = i then 1 else 0) else 0

theorem blockRestr_def {ι : Type*} [DecidableEq ι] (T : ι → Type*) [∀ m, DecidableEq (T m)]
    (m : ι) :
    blockRestr T m =
      Matrix.of fun i x ↦ if h : x.1 = m then (if h ▸ x.2 = i then 1 else 0) else 0 := rfl

@[simp, grind =]
theorem blockRestr_apply {ι : Type*} [DecidableEq ι] (T : ι → Type*) [∀ m, DecidableEq (T m)]
    (m : ι) (i : T m) (x : (a : ι) × T a) :
    blockRestr T m i x = if h : x.1 = m then (if h ▸ x.2 = i then 1 else 0) else 0 := rfl

/-- Vertical stacking of exterior and interior boundary projection matrices onto `Be ⊕ Bi`. -/
def vertStack {Be Bi V : Type*} (Ee : Matrix Be V ℝ) (Ei : Matrix Bi V ℝ) :
    Matrix (Be ⊕ Bi) V ℝ := Matrix.of (Sum.elim Ee Ei)

theorem vertStack_def {Be Bi V : Type*} (Ee : Matrix Be V ℝ) (Ei : Matrix Bi V ℝ) :
    vertStack Ee Ei = Matrix.of (Sum.elim Ee Ei) := rfl

@[simp, grind =]
theorem vertStack_apply_inl {Be Bi V : Type*} (Ee : Matrix Be V ℝ) (Ei : Matrix Bi V ℝ)
    (b : Be) (v : V) : vertStack Ee Ei (Sum.inl b) v = Ee b v := rfl

@[simp, grind =]
theorem vertStack_apply_inr {Be Bi V : Type*} (Ee : Matrix Be V ℝ) (Ei : Matrix Bi V ℝ)
    (b : Bi) (v : V) : vertStack Ee Ei (Sum.inr b) v = Ei b v := rfl

/-- Global diagonal vector obtained by concatenating per-subdomain vectors `d m`. -/
def globalDiag {ι : Type*} {B : ι → Type*} (d : ∀ m : ι, B m → ℝ) : ((m : ι) × B m) → ℝ :=
  fun x ↦ d x.1 x.2

theorem globalDiag_def {ι : Type*} {B : ι → Type*} (d : ∀ m : ι, B m → ℝ) :
    globalDiag d = fun x ↦ d x.1 x.2 := rfl

@[simp, grind =]
theorem globalDiag_apply {ι : Type*} {B : ι → Type*} (d : ∀ m : ι, B m → ℝ)
    (x : (m : ι) × B m) : globalDiag d x = d x.1 x.2 := rfl

/-- Global block-diagonal matrix assembled from per-subdomain square matrices `A m`. -/
def globalBlockDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (A : ∀ m : ι, Matrix (V m) (V m) ℝ) : Matrix ((m : ι) × V m) ((m : ι) × V m) ℝ :=
  ∑ m : ι, (blockRestr V m)ᵀ * A m * blockRestr V m

theorem globalBlockDiag_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (A : ∀ m : ι, Matrix (V m) (V m) ℝ) :
    globalBlockDiag A = ∑ m : ι, (blockRestr V m)ᵀ * A m * blockRestr V m := rfl

/-- Global block-diagonal boundary projection operator assembled from per-subdomain operators
`E m : Matrix (B m) (V m) ℝ`. -/
def globalBoundaryOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B V : ι → Type*} [∀ m, Fintype (B m)] [∀ m, DecidableEq (B m)]
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (E : ∀ m : ι, Matrix (B m) (V m) ℝ) : Matrix ((m : ι) × B m) ((m : ι) × V m) ℝ :=
  ∑ m : ι, (blockRestr B m)ᵀ * E m * blockRestr V m

theorem globalBoundaryOp_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B V : ι → Type*} [∀ m, Fintype (B m)] [∀ m, DecidableEq (B m)]
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)] (E : ∀ m : ι, Matrix (B m) (V m) ℝ) :
    globalBoundaryOp E = ∑ m : ι, (blockRestr B m)ᵀ * E m * blockRestr V m := rfl

/-- Coupled multi-block undivided difference matrix obtained by adding the interface penalty
correction `-1/2 * Eiᵀ * P^i * (N^i - N^*) * Ei` to the block-diagonal operator `Qbar`. -/
noncomputable def coupledQ {Vtot Bitot : Type*} [Fintype Bitot] [DecidableEq Bitot]
    (Qbar : Matrix Vtot Vtot ℝ) (Ei : Matrix Bitot Vtot ℝ)
    (pi ni : Bitot → ℝ) (Nstar : Matrix Bitot Bitot ℝ) : Matrix Vtot Vtot ℝ :=
  Qbar - (1 / 2 : ℝ) • (Eiᵀ * Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) * Ei)

theorem coupledQ_def {Vtot Bitot : Type*} [Fintype Bitot] [DecidableEq Bitot]
    (Qbar : Matrix Vtot Vtot ℝ) (Ei : Matrix Bitot Vtot ℝ)
    (pi ni : Bitot → ℝ) (Nstar : Matrix Bitot Bitot ℝ) :
    coupledQ Qbar Ei pi ni Nstar =
      Qbar - (1 / 2 : ℝ) • (Eiᵀ * Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) * Ei) := rfl

@[simp, grind =]
theorem coupledQ_apply {Vtot Bitot : Type*} [Fintype Bitot] [DecidableEq Bitot]
    (Qbar : Matrix Vtot Vtot ℝ) (Ei : Matrix Bitot Vtot ℝ)
    (pi ni : Bitot → ℝ) (Nstar : Matrix Bitot Bitot ℝ) (u v : Vtot) :
    coupledQ Qbar Ei pi ni Nstar u v =
      Qbar u v -
        (1 / 2 : ℝ) * (Eiᵀ * Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) * Ei) u v := rfl

/-- Pairwise inner-product-preserving (IPP) condition between opposing interface interpolation or
projection operators `I₁₂ : Matrix B₂ B₁ ℝ` (from `B₁` to `B₂`) and `I₂₁ : Matrix B₁ B₂ ℝ`
(from `B₂` to `B₁`) with respect to diagonal interface quadrature weights `p₁` and `p₂`. -/
def IsIPP {B₁ B₂ : Type*} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (p₁ : B₁ → ℝ) (p₂ : B₂ → ℝ) (I₁₂ : Matrix B₂ B₁ ℝ) (I₂₁ : Matrix B₁ B₂ ℝ) : Prop :=
  Matrix.diagonal p₂ * I₁₂ = (Matrix.diagonal p₁ * I₂₁)ᵀ

theorem isIPP_def {B₁ B₂ : Type*} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (p₁ : B₁ → ℝ) (p₂ : B₂ → ℝ) (I₁₂ : Matrix B₂ B₁ ℝ) (I₂₁ : Matrix B₁ B₂ ℝ) :
    IsIPP p₁ p₂ I₁₂ I₂₁ = (Matrix.diagonal p₂ * I₁₂ = (Matrix.diagonal p₁ * I₂₁)ᵀ) := rfl

@[simp, grind =]
theorem isIPP_iff {B₁ B₂ : Type*} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (p₁ : B₁ → ℝ) (p₂ : B₂ → ℝ) (I₁₂ : Matrix B₂ B₁ ℝ) (I₂₁ : Matrix B₁ B₂ ℝ) :
    IsIPP p₁ p₂ I₁₂ I₂₁ ↔ Matrix.diagonal p₂ * I₁₂ = (Matrix.diagonal p₁ * I₂₁)ᵀ := Iff.rfl

end Papers.arxiv_2305_18195
