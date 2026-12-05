module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Generalizing the SVD of a matrix
   under non-standard inner product and its applications to linear ill-posed problems",
   arXiv:2312.10403, https://arxiv.org/abs/2312.10403. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10403.WeightedSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic

/-!
# Weighted Golub–Kahan Bidiagonalization

This module formalizes the WGKB portion of Section 4 of Haibo Li, *Generalizing
the SVD of a matrix under non-standard inner product and its applications to linear ill-posed
problems* (`arXiv:2312.10403v1`), under standard Lean axioms.

## Main declarations

* `dotProduct_mulVec_eq_weightedInner_inv_mul_transpose`: weighted adjoint relation
  `⟨A x, y⟩₂ = ⟨x, M⁻¹ Aᵀ y⟩_M` for symmetric positive definite `M`.
* `WGKBStepData`, `wgkbRec`, `wgkbAlpha`, `wgkbBeta`, `wgkbP`, `wgkbQ`, `wgkbPMat`, `wgkbQMat`,
  `wgkbBidiag`, `WGKBNonBreakdown`: Algorithm 1, the $k$-step weighted
  Golub–Kahan bidiagonalization (WGKB) recursion and lower bidiagonal projection matrix `B_k`.
* `wgkbPMat_transpose_mul_self`, `wgkbQMat_transpose_mul_mul_self`, `isMOrthogonal_wgkbQMat`,
  `mul_wgkbQMat_eq_wgkbPMat_mul_bidiag`, `inv_mul_transpose_mul_wgkbPMat_eq`,
  `span_wgkbQ_eq_krylovSubspace`, `wgkb_cholesky_invariance`: 2-orthonormality of `{p_i}`,
  `M`-orthonormality of `{q_i}`, matrix identities Eq. (4.5) and Eq. (4.6), Krylov subspace
  identity `span {q_1, ..., q_k} = 𝒦_k(M⁻¹ Aᵀ A, M⁻¹ Aᵀ b)`,
  and invariance under Cholesky factorization `M = Lᵀ L`.
* `wgkbApproxLeftVec`, `wgkbApproxRightVec`, `wgkb_approx_triplet_residuals`: Proposition 4.1
  residual formulas for approximate WSVD triplets extracted from the SVD of `B_k`.

## Formalization Notes

* **Eq. (4.6) (`\label{gkb2}`, line 469)**: The paper writes
  `M⁻¹ Aᵀ P_{k+1} = Q_k B_kᵀ + α_{k+1} q_k e_{k+1}ᵀ`, using `q_k` instead of `q_{k+1}`
  (`wgkbQ A M b k` in 0-based indexing). Witnessed by `exists_wgkb_gkb2_index_counterexample`.
* **Proposition 4.1 (lines 486, 502, 507)**: The second residual relation omits the last entry
  `y_{i,k+1}^{(k)}` of `y_i^{(k)}` in the display equation and repeats the `q_k`-for-`q_{k+1}`
  index typo in the proof and stopping criterion. The exact identity is
  `Aᵀ ū_i^{(k)} - σ̄_i^{(k)} M v̄_i^{(k)} = (α_{k+1} y_{i,k+1}^{(k)}) M q_{k+1}`, with
  discrepancies witnessed by `exists_wgkb_prop4_1_counterexample`.
-/

namespace Papers.arxiv_2312_10403

open Matrix
open scoped ComplexOrder

public section

private lemma dotProduct_mulVec_comm_wgkb {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : dotProduct x (A *ᵥ y) = dotProduct y (Aᵀ *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma isUnit_det_of_isUnit_wgkb {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM

private lemma one_posDef_wgkb (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isSymm_one, fun x hx ↦ ?_⟩
  simp only [Matrix.one_mulVec, star_trivial]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

private lemma weightedInner_sub_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y₁ y₂ : Fin n → ℝ) :
    weightedInner M x (y₁ - y₂) = weightedInner M x y₁ - weightedInner M x y₂ := by
  rw [sub_eq_add_neg, weightedInner_add_right, ← neg_one_smul ℝ y₂, weightedInner_smul_right]
  ring

/-! ### 1. Weighted Operator Adjoint (`\label{sec4}`, lines 433–437) -/

/-- Weighted adjoint identity `⟨A x, y⟩₂ = ⟨x, M⁻¹ Aᵀ y⟩_M` for symmetric positive definite `M`
(Section 4, lines 435–437). -/
theorem dotProduct_mulVec_eq_weightedInner_inv_mul_transpose {m n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    dotProduct (A *ᵥ x) y = weightedInner M x ((M⁻¹ * Aᵀ) *ᵥ y) := by
  have hM_mul_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_det_of_isUnit_wgkb hM.isUnit)
  rw [weightedInner_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc M M⁻¹ Aᵀ,
    hM_mul_inv, Matrix.one_mul, ← dotProduct_mulVec_comm_wgkb, dotProduct_comm]

/-- Symmetric form `⟨x, M⁻¹ Aᵀ y⟩_M = ⟨A x, y⟩₂` of the weighted adjoint relation. -/
theorem weightedInner_inv_mul_transpose_eq_dotProduct_mulVec {m n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    weightedInner M x ((M⁻¹ * Aᵀ) *ᵥ y) = dotProduct (A *ᵥ x) y :=
  (dotProduct_mulVec_eq_weightedInner_inv_mul_transpose hM A x y).symm

/-! ### 2. Algorithm 1: Weighted Golub–Kahan Bidiagonalization -/

/-- One step of the 0-indexed Weighted Golub–Kahan Bidiagonalization (WGKB) state
`(α_i, β_i, p_i, q_i)`, corresponding to `(α_{i+1}, β_{i+1}, p_{i+1}, q_{i+1})` in
Algorithm 1. -/
@[ext] structure WGKBStepData (m n : ℕ) where
  /-- Current diagonal bidiagonal entry `α_i`. -/
  alpha : ℝ
  /-- Current subdiagonal / initial norm entry `β_i`. -/
  beta : ℝ
  /-- Current left 2-normalized Lanczos vector `p_i ∈ ℝᵐ`. -/
  p : Fin m → ℝ
  /-- Current right `M`-normalized Lanczos vector `q_i ∈ ℝⁿ`. -/
  q : Fin n → ℝ

/-- Totalized 0-indexed recursion for Algorithm 1 (`\label{alg1}`, lines 444–452). -/
@[expose] noncomputable def wgkbRec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) : ℕ → WGKBStepData m n
  | 0 =>
    let beta0 := euclidNorm b
    let p0 := if beta0 = 0 then 0 else beta0⁻¹ • b
    let s0 := (M⁻¹ * Aᵀ) *ᵥ p0
    let alpha0 := weightedNorm M s0
    ⟨alpha0, beta0, p0, if alpha0 = 0 then 0 else alpha0⁻¹ • s0⟩
  | i + 1 =>
    let prev := wgkbRec A M b i
    let r := A *ᵥ prev.q - prev.alpha • prev.p
    let betaNext := euclidNorm r
    let pNext := if betaNext = 0 then 0 else betaNext⁻¹ • r
    let s := (M⁻¹ * Aᵀ) *ᵥ pNext - betaNext • prev.q
    let alphaNext := weightedNorm M s
    ⟨alphaNext, betaNext, pNext, if alphaNext = 0 then 0 else alphaNext⁻¹ • s⟩

/-- Definitional expansion of `wgkbRec`. -/
theorem wgkbRec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbRec A M b i = match i with
      | 0 =>
        let beta0 := euclidNorm b; let p0 := if beta0 = 0 then 0 else beta0⁻¹ • b
        let s0 := (M⁻¹ * Aᵀ) *ᵥ p0; let alpha0 := weightedNorm M s0
        ⟨alpha0, beta0, p0, if alpha0 = 0 then 0 else alpha0⁻¹ • s0⟩
      | j + 1 =>
        let prev := wgkbRec A M b j; let r := A *ᵥ prev.q - prev.alpha • prev.p
        let betaNext := euclidNorm r; let pNext := if betaNext = 0 then 0 else betaNext⁻¹ • r
        let s := (M⁻¹ * Aᵀ) *ᵥ pNext - betaNext • prev.q; let alphaNext := weightedNorm M s
        ⟨alphaNext, betaNext, pNext, if alphaNext = 0 then 0 else alphaNext⁻¹ • s⟩ := by
  cases i <;> rfl

/-- Step-`0` equation for `wgkbRec`. -/
@[simp] theorem wgkbRec_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) :
    wgkbRec A M b 0 =
      let beta0 := euclidNorm b; let p0 := if beta0 = 0 then 0 else beta0⁻¹ • b
      let s0 := (M⁻¹ * Aᵀ) *ᵥ p0; let alpha0 := weightedNorm M s0
      ⟨alpha0, beta0, p0, if alpha0 = 0 then 0 else alpha0⁻¹ • s0⟩ := rfl

/-- Step-`(i + 1)` equation for `wgkbRec`. -/
@[simp] theorem wgkbRec_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbRec A M b (i + 1) =
      let prev := wgkbRec A M b i; let r := A *ᵥ prev.q - prev.alpha • prev.p
      let betaNext := euclidNorm r; let pNext := if betaNext = 0 then 0 else betaNext⁻¹ • r
      let s := (M⁻¹ * Aᵀ) *ᵥ pNext - betaNext • prev.q; let alphaNext := weightedNorm M s
      ⟨alphaNext, betaNext, pNext, if alphaNext = 0 then 0 else alphaNext⁻¹ • s⟩ := rfl

/-- The `i`-th diagonal WGKB scalar `α_i` (0-indexed; paper's `α_{i+1}`). -/
@[expose] noncomputable def wgkbAlpha {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : ℝ := (wgkbRec A M b i).alpha
theorem wgkbAlpha_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbAlpha A M b i = (wgkbRec A M b i).alpha := rfl
@[simp] theorem wgkbAlpha_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbAlpha A M b i = (wgkbRec A M b i).alpha := rfl

/-- Nonnegativity of `wgkbAlpha A M b i`. -/
theorem wgkbAlpha_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : 0 ≤ wgkbAlpha A M b i := by
  cases i <;> exact weightedNorm_nonneg _ _

/-- The `i`-th subdiagonal WGKB scalar `β_i` (0-indexed; paper's `β_{i+1}`). -/
@[expose] noncomputable def wgkbBeta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : ℝ := (wgkbRec A M b i).beta
theorem wgkbBeta_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbBeta A M b i = (wgkbRec A M b i).beta := rfl
@[simp] theorem wgkbBeta_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbBeta A M b i = (wgkbRec A M b i).beta := rfl

/-- Nonnegativity of `wgkbBeta A M b i`. -/
theorem wgkbBeta_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : 0 ≤ wgkbBeta A M b i := by
  cases i <;> exact euclidNorm_nonneg _

/-- Positivity of `wgkbBeta A M b 0 = ‖b‖₂` is equivalent to `b ≠ 0`. -/
theorem wgkbBeta_zero_pos_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) : 0 < wgkbBeta A M b 0 ↔ b ≠ 0 := by
  rw [wgkbBeta_apply, wgkbRec_zero]; dsimp only
  rw [lt_iff_le_and_ne, and_iff_right (euclidNorm_nonneg b), ne_comm, ne_eq,
    euclidNorm_eq_zero_iff]

/-- The `i`-th left WGKB vector `p_i ∈ ℝᵐ` (0-indexed; paper's `p_{i+1}`). -/
@[expose] noncomputable def wgkbP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : Fin m → ℝ := (wgkbRec A M b i).p
theorem wgkbP_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbP A M b i = (wgkbRec A M b i).p := rfl
@[simp] theorem wgkbP_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) (r : Fin m) :
    wgkbP A M b i r = (wgkbRec A M b i).p r := rfl

/-- The `i`-th right WGKB vector `q_i ∈ ℝⁿ` (0-indexed; paper's `q_{i+1}`). -/
@[expose] noncomputable def wgkbQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : Fin n → ℝ := (wgkbRec A M b i).q
theorem wgkbQ_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbQ A M b i = (wgkbRec A M b i).q := rfl
@[simp] theorem wgkbQ_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) (r : Fin n) :
    wgkbQ A M b i r = (wgkbRec A M b i).q r := rfl

/-- Matrix `P_k = (p_0, ..., p_{k-1}) ∈ ℝ^{m × k}` of the first `k` left WGKB vectors. -/
@[expose] noncomputable def wgkbPMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun r j ↦ wgkbP A M b j.1 r
theorem wgkbPMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    wgkbPMat A M b k = Matrix.of fun r j ↦ wgkbP A M b j.1 r := rfl
@[simp] theorem wgkbPMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) (r : Fin m) (j : Fin k) :
    wgkbPMat A M b k r j = wgkbP A M b j.1 r := rfl

/-- Matrix `Q_k = (q_0, ..., q_{k-1}) ∈ ℝ^{n × k}` of the first `k` right WGKB vectors. -/
@[expose] noncomputable def wgkbQMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun r j ↦ wgkbQ A M b j.1 r
theorem wgkbQMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    wgkbQMat A M b k = Matrix.of fun r j ↦ wgkbQ A M b j.1 r := rfl
@[simp] theorem wgkbQMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) (r : Fin n) (j : Fin k) :
    wgkbQMat A M b k r j = wgkbQ A M b j.1 r := rfl

/-- The `(k + 1) × k` lower bidiagonal WGKB projection matrix `B_k` (Eq. 4.4, line 458). -/
@[expose] noncomputable def wgkbBidiag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then wgkbAlpha A M b j.1
    else if i.1 = j.1 + 1 then wgkbBeta A M b (j.1 + 1) else 0
theorem wgkbBidiag_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    wgkbBidiag A M b k = Matrix.of fun i j ↦
      if i.1 = j.1 then wgkbAlpha A M b j.1
      else if i.1 = j.1 + 1 then wgkbBeta A M b (j.1 + 1) else 0 := rfl
@[simp] theorem wgkbBidiag_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) (i : Fin (k + 1)) (j : Fin k) :
    wgkbBidiag A M b k i j =
      if i.1 = j.1 then wgkbAlpha A M b j.1
      else if i.1 = j.1 + 1 then wgkbBeta A M b (j.1 + 1) else 0 := rfl

/-- `wgkbBidiag A M b k` is lower bidiagonal. -/
theorem isLowerBidiagonal_wgkbBidiag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    (wgkbBidiag A M b k).IsLowerBidiagonal := fun i j ⟨h1, h2⟩ ↦ by
  simp [wgkbBidiag_apply, h1, h2]

/-- Non-breakdown condition for `k` WGKB steps: `α_j > 0` and `β_{j+1} > 0` for all `j < k`. -/
def WGKBNonBreakdown {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : Prop :=
  ∀ j : Fin k, 0 < wgkbAlpha A M b j.1 ∧ 0 < wgkbBeta A M b (j.1 + 1)
theorem wgkbNonBreakdown_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    WGKBNonBreakdown A M b k ↔
      ∀ j : Fin k, 0 < wgkbAlpha A M b j.1 ∧ 0 < wgkbBeta A M b (j.1 + 1) := Iff.rfl
@[simp] theorem wgkbNonBreakdown_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    WGKBNonBreakdown A M b k ↔
      ∀ j : Fin k, 0 < wgkbAlpha A M b j.1 ∧ 0 < wgkbBeta A M b (j.1 + 1) := Iff.rfl

/-- Monotonicity of `WGKBNonBreakdown` in the step count `k`. -/
theorem WGKBNonBreakdown.mono {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {b : Fin m → ℝ} {k₁ k₂ : ℕ}
    (hnb : WGKBNonBreakdown A M b k₂) (hk : k₁ ≤ k₂) :
    WGKBNonBreakdown A M b k₁ :=
  fun j ↦ hnb ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Step-`0` relation `β_0 p_0 = b` (Eq. 4.1). -/
theorem wgkbBeta_zero_smul_wgkbP_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) :
    wgkbBeta A M b 0 • wgkbP A M b 0 = b := by
  rw [wgkbBeta_def, wgkbP_def, wgkbRec_zero]; dsimp only
  split_ifs with h0
  · rw [h0, zero_smul, (euclidNorm_eq_zero_iff b).mp h0]
  · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- Step-`0` adjoint relation `α_0 q_0 = M⁻¹ Aᵀ p_0` (Eq. 4.2, `\label{GKB2}` at `i = 1`). -/
theorem wgkbAlpha_zero_smul_wgkbQ_zero {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    wgkbAlpha A M b 0 • wgkbQ A M b 0 = (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0 := by
  rw [wgkbAlpha_def, wgkbQ_def, wgkbP_def, wgkbRec_zero]; dsimp only
  set s0 := (M⁻¹ * Aᵀ) *ᵥ (if euclidNorm b = 0 then 0 else (euclidNorm b)⁻¹ • b)
  split_ifs with h0
  · rw [h0, zero_smul, (weightedNorm_eq_zero_iff hM s0).mp h0]
  · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- Three-term forward recurrence `β_{i+1} p_{i+1} = A q_i - α_i p_i` (Eq. 4.3). -/
theorem wgkbBeta_succ_smul_wgkbP_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbBeta A M b (i + 1) • wgkbP A M b (i + 1) =
      A *ᵥ wgkbQ A M b i - wgkbAlpha A M b i • wgkbP A M b i := by
  let prev := wgkbRec A M b i
  let r := A *ᵥ prev.q - prev.alpha • prev.p
  change euclidNorm r • (if euclidNorm r = 0 then 0 else (euclidNorm r)⁻¹ • r) = r
  split_ifs with h0
  · rw [h0, zero_smul, (euclidNorm_eq_zero_iff r).mp h0]
  · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- Three-term adjoint recurrence `α_{i+1} q_{i+1} = M⁻¹ Aᵀ p_{i+1} - β_{i+1} q_i`
(Eq. 4.2). -/
theorem wgkbAlpha_succ_smul_wgkbQ_succ {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbAlpha A M b (i + 1) • wgkbQ A M b (i + 1) =
      (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b (i + 1) - wgkbBeta A M b (i + 1) • wgkbQ A M b i := by
  let prev := wgkbRec A M b i
  let r := A *ᵥ prev.q - prev.alpha • prev.p
  let pNext := if euclidNorm r = 0 then 0 else (euclidNorm r)⁻¹ • r
  let s := (M⁻¹ * Aᵀ) *ᵥ pNext - euclidNorm r • prev.q
  change weightedNorm M s • (if weightedNorm M s = 0 then 0 else (weightedNorm M s)⁻¹ • s) = s
  split_ifs with h0
  · rw [h0, zero_smul, (weightedNorm_eq_zero_iff hM s).mp h0]
  · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

private lemma wgkb_dotProduct_p_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ)
    (hβ : 0 < wgkbBeta A M b i) :
    dotProduct (wgkbP A M b i) (wgkbP A M b i) = 1 := by
  have hstep : ∀ {v : Fin m → ℝ}, 0 < euclidNorm v →
      dotProduct (if euclidNorm v = 0 then 0 else (euclidNorm v)⁻¹ • v)
        (if euclidNorm v = 0 then 0 else (euclidNorm v)⁻¹ • v) = 1 := by
    intro v hv
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hv)), smul_dotProduct, dotProduct_smul,
      ← euclidNorm_sq, smul_eq_mul, sq]
    have hne : euclidNorm v ≠ 0 := ne_of_gt hv
    calc (euclidNorm v)⁻¹ * ((euclidNorm v)⁻¹ * (euclidNorm v * euclidNorm v))
        = ((euclidNorm v)⁻¹ * euclidNorm v) * ((euclidNorm v)⁻¹ * euclidNorm v) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, mul_one]
  cases i with
  | zero => exact hstep hβ
  | succ i => exact hstep hβ

private lemma wgkb_weightedInner_q_self {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ)
    (hα : 0 < wgkbAlpha A M b i) :
    weightedInner M (wgkbQ A M b i) (wgkbQ A M b i) = 1 := by
  have hstep : ∀ {s : Fin n → ℝ}, 0 < weightedNorm M s →
      weightedInner M (if weightedNorm M s = 0 then 0 else (weightedNorm M s)⁻¹ • s)
        (if weightedNorm M s = 0 then 0 else (weightedNorm M s)⁻¹ • s) = 1 := by
    intro s hs
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hs)), weightedInner_smul_left,
      weightedInner_smul_right, ← weightedNorm_sq hM.posSemidef, sq]
    have hne : weightedNorm M s ≠ 0 := ne_of_gt hs
    calc (weightedNorm M s)⁻¹ * ((weightedNorm M s)⁻¹ * (weightedNorm M s * weightedNorm M s))
        = ((weightedNorm M s)⁻¹ * weightedNorm M s) *
            ((weightedNorm M s)⁻¹ * weightedNorm M s) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, mul_one]
  cases i with
  | zero => exact hstep hα
  | succ i => exact hstep hα

private lemma wgkb_ortho_ind {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (hb : b ≠ 0) :
    ∀ k : ℕ, WGKBNonBreakdown A M b k →
      (∀ i ≤ k, ∀ j ≤ k,
        dotProduct (wgkbP A M b i) (wgkbP A M b j) = if i = j then 1 else 0) ∧
      (∀ i < k, ∀ j < k,
        weightedInner M (wgkbQ A M b i) (wgkbQ A M b j) = if i = j then 1 else 0) ∧
      (0 < wgkbAlpha A M b k →
        ∀ i ≤ k, ∀ j ≤ k,
          weightedInner M (wgkbQ A M b i) (wgkbQ A M b j) = if i = j then 1 else 0)
  | 0, _ => by
    have hβ0 : 0 < wgkbBeta A M b 0 := (wgkbBeta_zero_pos_iff A M b).mpr hb
    refine ⟨?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i), ?_⟩
    · intro i hi j hj
      obtain rfl := Nat.eq_zero_of_le_zero hi; obtain rfl := Nat.eq_zero_of_le_zero hj
      simp only [↓reduceIte]; exact wgkb_dotProduct_p_self A M b 0 hβ0
    · intro hα0 i hi j hj
      obtain rfl := Nat.eq_zero_of_le_zero hi; obtain rfl := Nat.eq_zero_of_le_zero hj
      simp only [↓reduceIte]; exact wgkb_weightedInner_q_self hM A b 0 hα0
  | k + 1, hnb => by
    obtain ⟨hP_k, _, hQ_k⟩ := wgkb_ortho_ind hM A b hb k (hnb.mono (Nat.le_succ k))
    have hα_k : 0 < wgkbAlpha A M b k := (hnb ⟨k, Nat.lt_succ_self k⟩).1
    have hβ_succ : 0 < wgkbBeta A M b (k + 1) := (hnb ⟨k, Nat.lt_succ_self k⟩).2
    have hQ_le_k := hQ_k hα_k
    have hM_symm : M.IsSymm := by simpa [Matrix.IsSymm] using hM.1.eq
    have hp_orth : ∀ j ≤ k, dotProduct (wgkbP A M b (k + 1)) (wgkbP A M b j) = 0 := by
      intro j hj
      have hr : wgkbP A M b (k + 1) = (wgkbBeta A M b (k + 1))⁻¹ •
          (A *ᵥ wgkbQ A M b k - wgkbAlpha A M b k • wgkbP A M b k) := by
        rw [← wgkbBeta_succ_smul_wgkbP_succ, smul_smul, inv_mul_cancel₀ (ne_of_gt hβ_succ),
          one_smul]
      rw [hr, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_mulVec_eq_weightedInner_inv_mul_transpose hM]
      have hterm : weightedInner M (wgkbQ A M b k) ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b j) -
          wgkbAlpha A M b k * dotProduct (wgkbP A M b k) (wgkbP A M b j) = 0 := by
        cases j with
        | zero =>
          rw [← wgkbAlpha_zero_smul_wgkbQ_zero hM, weightedInner_smul_right,
            hQ_le_k k le_rfl 0 (Nat.zero_le k), hP_k k le_rfl 0 (Nat.zero_le k)]
          by_cases hk0 : k = 0 <;> simp [hk0]
        | succ r =>
          have hadd : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b (r + 1) =
              wgkbAlpha A M b (r + 1) • wgkbQ A M b (r + 1) +
                wgkbBeta A M b (r + 1) • wgkbQ A M b r := by
            rw [wgkbAlpha_succ_smul_wgkbQ_succ hM]; abel
          rw [hadd, weightedInner_add_right, weightedInner_smul_right, weightedInner_smul_right,
            hQ_le_k k le_rfl (r + 1) hj, hQ_le_k k le_rfl r (Nat.le_of_succ_le hj),
            hP_k k le_rfl (r + 1) hj]
          by_cases hkr : k = r + 1
          · subst hkr; simp
          · have hne : k ≠ r := by omega
            simp [hkr, hne]
      rw [hterm, mul_zero]
    have hP_succ : ∀ i ≤ k + 1, ∀ j ≤ k + 1,
        dotProduct (wgkbP A M b i) (wgkbP A M b j) = if i = j then 1 else 0 := by
      intro i hi j hj
      rcases Nat.of_le_succ hi with hi' | rfl
      · rcases Nat.of_le_succ hj with hj' | rfl
        · exact hP_k i hi' j hj'
        · rw [dotProduct_comm, hp_orth i hi', ite_eq_right_iff.mpr (by omega)]
      · rcases Nat.of_le_succ hj with hj' | rfl
        · rw [hp_orth j hj', ite_eq_right_iff.mpr (by omega)]
        · simp only [↓reduceIte]; exact wgkb_dotProduct_p_self A M b (k + 1) hβ_succ
    refine ⟨hP_succ, fun i hi j hj ↦ hQ_le_k i (Nat.lt_succ_iff.mp hi) j (Nat.lt_succ_iff.mp hj),
      fun hα_succ ↦ ?_⟩
    have hq_orth : ∀ j ≤ k, weightedInner M (wgkbQ A M b (k + 1)) (wgkbQ A M b j) = 0 := by
      intro j hj
      have hs : wgkbQ A M b (k + 1) = (wgkbAlpha A M b (k + 1))⁻¹ •
          ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b (k + 1) - wgkbBeta A M b (k + 1) • wgkbQ A M b k) := by
        rw [← wgkbAlpha_succ_smul_wgkbQ_succ hM, smul_smul, inv_mul_cancel₀ (ne_of_gt hα_succ),
          one_smul]
      rw [hs, weightedInner_smul_left, weightedInner_symm hM_symm,
        weightedInner_sub_right, weightedInner_smul_right,
        weightedInner_inv_mul_transpose_eq_dotProduct_mulVec hM]
      have hAq : A *ᵥ wgkbQ A M b j =
          wgkbBeta A M b (j + 1) • wgkbP A M b (j + 1) + wgkbAlpha A M b j • wgkbP A M b j := by
        rw [wgkbBeta_succ_smul_wgkbP_succ]; abel
      rw [hAq, add_dotProduct, smul_dotProduct, smul_dotProduct,
        hP_succ (j + 1) (Nat.succ_le_succ hj) (k + 1) le_rfl,
        hP_succ j (le_trans hj (Nat.le_succ k)) (k + 1) le_rfl,
        hQ_le_k j hj k le_rfl]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, Nat.left_eq_add, one_ne_zero]; ring
      · simp only [show j + 1 ≠ k + 1 by omega, show j ≠ k + 1 by omega, hjk, ↓reduceIte]; ring
    intro i hi j hj
    rcases Nat.of_le_succ hi with hi' | rfl
    · rcases Nat.of_le_succ hj with hj' | rfl
      · exact hQ_le_k i hi' j hj'
      · rw [weightedInner_symm hM_symm, hq_orth i hi', ite_eq_right_iff.mpr (by omega)]
    · rcases Nat.of_le_succ hj with hj' | rfl
      · rw [hq_orth j hj', ite_eq_right_iff.mpr (by omega)]
      · simp only [↓reduceIte]; exact wgkb_weightedInner_q_self hM A b (k + 1) hα_succ

/-- **2-orthonormality of left WGKB vectors** (Section 4, line 456): under `M.PosDef`, `b ≠ 0`, and
`WGKBNonBreakdown A M b k`, `P_{k+1}ᵀ * P_{k+1} = 1`. -/
theorem wgkbPMat_transpose_mul_self {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    (wgkbPMat A M b (k + 1))ᵀ * wgkbPMat A M b (k + 1) = 1 := by
  have hP := (wgkb_ortho_ind hM A b hb k hnb).1
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hij : dotProduct (wgkbP A M b i.1) (wgkbP A M b j.1) = if i = j then 1 else 0 := by
    rw [hP i.1 (Nat.lt_succ_iff.mp i.2) j.1 (Nat.lt_succ_iff.mp j.2)]; simp [Fin.ext_iff]
  simpa only [dotProduct, Matrix.transpose_apply, wgkbPMat_apply] using hij

/-- **`M`-orthonormality of the first `k` right WGKB vectors**: under `M.PosDef`, `b ≠ 0`, and
`WGKBNonBreakdown A M b k`, `Q_kᵀ * M * Q_k = 1`. -/
theorem wgkbQMat_transpose_mul_mul_self {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    (wgkbQMat A M b k)ᵀ * M * wgkbQMat A M b k = 1 := by
  have hQ := (wgkb_ortho_ind hM A b hb k hnb).2.1
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
  have hij : weightedInner M (wgkbQ A M b i.1) (wgkbQ A M b j.1) = if i = j then 1 else 0 := by
    rw [hQ i.1 i.2 j.1 j.2]; simp [Fin.ext_iff]
  simpa only [weightedInner_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.transpose_apply, wgkbQMat_apply] using hij

/-- **`M`-orthonormality of the first `k + 1` right WGKB vectors** (Section 4, line 456): under
`M.PosDef`, `b ≠ 0`, `WGKBNonBreakdown A M b k`, and `0 < wgkbAlpha A M b k`,
`Q_{k+1}ᵀ * M * Q_{k+1} = 1`. -/
theorem isMOrthogonal_wgkbQMat {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) (hαk : 0 < wgkbAlpha A M b k) :
    (wgkbQMat A M b (k + 1))ᵀ * M * wgkbQMat A M b (k + 1) = 1 := by
  have hQ := (wgkb_ortho_ind hM A b hb k hnb).2.2 hαk
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
  have hij : weightedInner M (wgkbQ A M b i.1) (wgkbQ A M b j.1) = if i = j then 1 else 0 := by
    rw [hQ i.1 (Nat.lt_succ_iff.mp i.2) j.1 (Nat.lt_succ_iff.mp j.2)]; simp [Fin.ext_iff]
  simpa only [weightedInner_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.transpose_apply, wgkbQMat_apply] using hij

private lemma sum_fin_eq_two_terms {k : ℕ} (f : Fin k → ℝ) (c₀ c₁ : Fin k) (hne : c₀ ≠ c₁)
    (hzero : ∀ c : Fin k, c ≠ c₀ → c ≠ c₁ → f c = 0) :
    ∑ c : Fin k, f c = f c₀ + f c₁ := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ c₀)]
  congr 1
  rw [Finset.sum_eq_single c₁]
  · intro c hc hne1
    exact hzero c (Finset.mem_erase.mp hc).1 hne1
  · intro hnot
    exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₁⟩) hnot

/-- **Equation (4.5)**: `A * Q_k = P_{k+1} * B_k`. -/
theorem mul_wgkbQMat_eq_wgkbPMat_mul_bidiag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    A * wgkbQMat A M b k = wgkbPMat A M b (k + 1) * wgkbBidiag A M b k := by
  ext r j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [wgkbQMat_apply, wgkbPMat_apply, wgkbBidiag_apply]
  have hrec := congrFun (wgkbBeta_succ_smul_wgkbP_succ A M b j.1) r
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hrec
  rw [sum_fin_eq_two_terms _ j.castSucc (Fin.succ j)
    (Fin.ne_of_lt Fin.castSucc_lt_succ) (fun i hi1 hi2 ↦ by
      have hne1 : i.1 ≠ j.1 := fun h ↦ hi1 (Fin.ext h)
      have hne2 : i.1 ≠ j.1 + 1 := fun h ↦ hi2 (Fin.ext h)
      simp [hne1, hne2])]
  simp only [Fin.val_castSucc, ↓reduceIte, Fin.val_succ, Nat.add_eq_left, one_ne_zero]
  linarith

private lemma inv_mul_transpose_mul_wgkbPMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) (r : Fin n) (j : Fin (k + 1)) :
    ((M⁻¹ * Aᵀ) * wgkbPMat A M b (k + 1)) r j = ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b j.1) r := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, wgkbPMat_apply]

/-- **Equation (4.6) (`\label{gkb2}`, repaired)**:
`M⁻¹ * Aᵀ * P_{k+1} = Q_k * B_kᵀ + (α_k q_k) e_kᵀ`
(in 1-based notation, `α_{k+1} q_{k+1} e_{k+1}ᵀ`). -/
theorem inv_mul_transpose_mul_wgkbPMat_eq {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    M⁻¹ * Aᵀ * wgkbPMat A M b (k + 1) =
      wgkbQMat A M b k * (wgkbBidiag A M b k)ᵀ +
        Matrix.vecMulVec (wgkbAlpha A M b k • wgkbQ A M b k) (Pi.single (Fin.last k) 1) := by
  ext r j
  rw [inv_mul_transpose_mul_wgkbPMat_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply]
  simp only [wgkbQMat_apply, Matrix.transpose_apply, wgkbBidiag_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  cases h : j.1 with
  | zero =>
    have hrec := congrFun (wgkbAlpha_zero_smul_wgkbQ_zero hM A b) r
    simp only [Pi.smul_apply, smul_eq_mul] at hrec
    cases k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.last, Fin.ext_iff, h,
        ↓reduceIte, mul_one, zero_add, hrec]
    | succ k' =>
      rw [Finset.sum_eq_single (0 : Fin (k' + 1)) (fun c _ hc ↦ by
        have hc0 : c.1 ≠ 0 := fun h0 ↦ hc (Fin.ext h0)
        simp [Ne.symm hc0]) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      have hlast : j ≠ Fin.last (k' + 1) := by
        intro heq; have := congrArg Fin.val heq; simp [h] at this
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hlast), mul_zero, add_zero, Fin.val_zero]
      simp only [↓reduceIte]
      linarith
  | succ i =>
    have hi_lt : i < k := by have := j.2; omega
    have hrec := congrFun (wgkbAlpha_succ_smul_wgkbQ_succ hM A b i) r
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hrec
    by_cases hik : i + 1 = k
    · have hj_last : j = Fin.last k := Fin.ext (h.trans hik)
      let c_last : Fin k := ⟨i, hi_lt⟩
      have hc_val : c_last.1 = i := rfl
      rw [Finset.sum_eq_single c_last (fun c _ hc ↦ by
        have hci : c.1 ≠ i := fun h0 ↦ hc (Fin.ext h0)
        simp only [show i + 1 ≠ c.1 by omega, show i + 1 ≠ c.1 + 1 by omega, ↓reduceIte,
          mul_zero])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      rw [ite_eq_left_iff.mpr (fun heq ↦ absurd hj_last heq), mul_one, hc_val,
        ite_eq_right_iff.mpr (by omega), ← hik]
      simp only [↓reduceIte]
      linarith
    · have hj_ne_last : j ≠ Fin.last k := by
        intro heq; have := congrArg Fin.val heq; simp only [Fin.val_last, h] at this; exact hik this
      let c0 : Fin k := ⟨i, hi_lt⟩
      let c1 : Fin k := ⟨i + 1, by omega⟩
      have hc0_val : c0.1 = i := rfl
      have hc1_val : c1.1 = i + 1 := rfl
      rw [sum_fin_eq_two_terms _ c0 c1 (Fin.ne_of_lt (by simp [c0, c1]))
        (fun c hc0 hc1 ↦ by
          have hci0 : c.1 ≠ i := fun h0 ↦ hc0 (Fin.ext h0)
          have hci1 : c.1 ≠ i + 1 := fun h0 ↦ hc1 (Fin.ext h0)
          simp only [show i + 1 ≠ c.1 by omega, show i + 1 ≠ c.1 + 1 by omega, ↓reduceIte,
            mul_zero])]
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hj_ne_last), mul_zero, add_zero]
      simp only [hc0_val, hc1_val, show i + 1 ≠ i by omega, ↓reduceIte]
      linarith

private lemma wgkb_counterexample_vals :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![1, 1]
    M.PosDef ∧ b ≠ 0 ∧ WGKBNonBreakdown A M b 1 ∧
    wgkbAlpha A M b 0 ^ 2 = 5 / 2 ∧ wgkbBeta A M b 1 ^ 2 = 9 / 10 ∧
    0 < wgkbAlpha A M b 0 ∧ 0 < wgkbBeta A M b 1 ∧
    wgkbQ A M b 0 = ((wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) • ![2, 1] ∧
    wgkbAlpha A M b 1 • wgkbQ A M b 1 =
      ((wgkbBeta A M b 1)⁻¹ * (wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) •
        ![(6 : ℝ) / 5, -12 / 5] := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := ![1, 1]
  have hM : M.PosDef := one_posDef_wgkb 2
  have hb : b ≠ 0 := fun h ↦ by simpa [b] using congrFun h 0
  have hβ0_sq : wgkbBeta A M b 0 ^ 2 = 2 := by
    rw [wgkbBeta_apply, wgkbRec_zero]; dsimp only
    rw [euclidNorm_sq]; simp [b, dotProduct, Fin.sum_univ_two]; norm_num
  have hβ0_pos : 0 < wgkbBeta A M b 0 := (wgkbBeta_zero_pos_iff A M b).mpr hb
  have hβ0_ne : wgkbBeta A M b 0 ≠ 0 := ne_of_gt hβ0_pos
  have hp0 : wgkbP A M b 0 = (wgkbBeta A M b 0)⁻¹ • b := by
    have hb_eq := wgkbBeta_zero_smul_wgkbP_zero A M b
    conv_rhs => arg 2; rw [← hb_eq]
    rw [smul_smul, inv_mul_cancel₀ hβ0_ne, one_smul]
  have hs0_dot : dotProduct ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0) ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0) =
      5 / 2 := by
    rw [hp0, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, hβ0_sq]
    simp [M, A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hα0_sq : wgkbAlpha A M b 0 ^ 2 = 5 / 2 := by
    rw [wgkbAlpha_apply, wgkbRec_zero]; dsimp only
    rw [weightedNorm_sq hM.posSemidef]
    simpa [M, weightedInner_apply, wgkbP_def, wgkbRec_zero] using hs0_dot
  have hα0_pos : 0 < wgkbAlpha A M b 0 := by nlinarith [wgkbAlpha_nonneg A M b 0]
  have hα0_ne : wgkbAlpha A M b 0 ≠ 0 := ne_of_gt hα0_pos
  have hq0_raw : wgkbQ A M b 0 = (wgkbAlpha A M b 0)⁻¹ • ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0) := by
    rw [← wgkbAlpha_zero_smul_wgkbQ_zero hM, smul_smul, inv_mul_cancel₀ hα0_ne, one_smul]
  have hq0 : wgkbQ A M b 0 = ((wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) • ![2, 1] := by
    rw [hq0_raw, hp0, Matrix.mulVec_smul, smul_smul]
    congr 1; ext i; fin_cases i <;>
      simp [A, M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hr0 : A *ᵥ wgkbQ A M b 0 - wgkbAlpha A M b 0 • wgkbP A M b 0 =
      ((wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) • ![3 / 2, -3 / 2] := by
    rw [hq0, hp0, Matrix.mulVec_smul, smul_smul,
      mul_comm (wgkbAlpha A M b 0) (wgkbBeta A M b 0)⁻¹]
    have hα_inv : wgkbAlpha A M b 0 = (wgkbAlpha A M b 0)⁻¹ * (5 / 2) := by
      rw [← hα0_sq, sq, ← mul_assoc, inv_mul_cancel₀ hα0_ne, one_mul]
    conv_lhs => enter [2, 1]; rw [hα_inv]
    have hreassoc : (wgkbBeta A M b 0)⁻¹ * ((wgkbAlpha A M b 0)⁻¹ * (5 / 2)) =
        ((wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) * (5 / 2) := by ring
    rw [hreassoc, ← smul_smul ((wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) (5 / 2) b, ← smul_sub]
    congr 1; ext i; fin_cases i <;> simp [A, b] <;> norm_num
  have hβ1_sq : wgkbBeta A M b 1 ^ 2 = 9 / 10 := by
    rw [wgkbBeta_apply, wgkbRec_succ]; dsimp only; rw [euclidNorm_sq]
    change dotProduct (A *ᵥ wgkbQ A M b 0 - wgkbAlpha A M b 0 • wgkbP A M b 0)
      (A *ᵥ wgkbQ A M b 0 - wgkbAlpha A M b 0 • wgkbP A M b 0) = 9 / 10
    rw [hr0, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      mul_pow, inv_pow, inv_pow, hα0_sq, hβ0_sq]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hβ1_pos : 0 < wgkbBeta A M b 1 := by nlinarith [wgkbBeta_nonneg A M b 1]
  have hnb : WGKBNonBreakdown A M b 1 := by
    rw [wgkbNonBreakdown_iff]; intro j; fin_cases j; exact ⟨hα0_pos, hβ1_pos⟩
  have hα1_q1 : wgkbAlpha A M b 1 • wgkbQ A M b 1 =
      ((wgkbBeta A M b 1)⁻¹ * (wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) •
        ![(6 : ℝ) / 5, -12 / 5] := by
    rw [wgkbAlpha_succ_smul_wgkbQ_succ hM]
    have hp1 : wgkbP A M b 1 = ((wgkbBeta A M b 1)⁻¹ * (wgkbAlpha A M b 0)⁻¹ *
        (wgkbBeta A M b 0)⁻¹) • ![3 / 2, -3 / 2] := by
      have h1 : wgkbP A M b 1 = (wgkbBeta A M b 1)⁻¹ •
          (A *ᵥ wgkbQ A M b 0 - wgkbAlpha A M b 0 • wgkbP A M b 0) := by
        rw [← wgkbBeta_succ_smul_wgkbP_succ, smul_smul, inv_mul_cancel₀ (ne_of_gt hβ1_pos),
          one_smul]
      rw [h1, hr0, smul_smul, mul_assoc]
    have hβ1_inv : wgkbBeta A M b 1 = (wgkbBeta A M b 1)⁻¹ * (9 / 10) := by
      rw [← hβ1_sq, sq, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hβ1_pos), one_mul]
    rw [hp1, hq0, Matrix.mulVec_smul, smul_smul]
    conv_lhs => enter [2, 1]; rw [hβ1_inv]
    have hreassoc : (wgkbBeta A M b 1)⁻¹ * (9 / 10) *
        ((wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) =
        ((wgkbBeta A M b 1)⁻¹ * (wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) * (9 / 10) := by
      ring
    rw [hreassoc, ← smul_smul (a₁ := _) (a₂ := (9 : ℝ) / 10), ← smul_sub]
    congr 1; ext i; fin_cases i <;> simp [A, M] <;> norm_num
  exact ⟨hM, hb, hnb, hα0_sq, hβ1_sq, hα0_pos, hβ1_pos, hq0, hα1_q1⟩

/-- Concrete `2 × 2` counterexample showing that the un-repaired Eq. (4.6)
with `q_{k-1}` (`wgkbQ A M b (k - 1)`) instead of `q_k` (`wgkbQ A M b k`) fails. -/
theorem exists_wgkb_gkb2_index_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      M.PosDef ∧ b ≠ 0 ∧ WGKBNonBreakdown A M b 1 ∧
      M⁻¹ * Aᵀ * wgkbPMat A M b 2 ≠
        wgkbQMat A M b 1 * (wgkbBidiag A M b 1)ᵀ +
          Matrix.vecMulVec (wgkbAlpha A M b 1 • wgkbQ A M b 0) (Pi.single (Fin.last 1) 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := ![1, 1]
  obtain ⟨hM, hb, hnb, _, _, hα0_pos, hβ1_pos, hq0, hα1_q1⟩ := wgkb_counterexample_vals
  have hβ0_pos : 0 < wgkbBeta A M b 0 := (wgkbBeta_zero_pos_iff A M b).mpr hb
  refine ⟨A, M, b, hM, hb, hnb, fun heq ↦ ?_⟩
  rw [inv_mul_transpose_mul_wgkbPMat_eq hM] at heq
  have hvec : wgkbAlpha A M b 1 • wgkbQ A M b 1 = wgkbAlpha A M b 1 • wgkbQ A M b 0 := by
    ext r
    have hentry := congrFun (congrFun heq r) (Fin.last 1)
    rw [Matrix.add_apply, Matrix.add_apply] at hentry
    simpa only [Matrix.vecMulVec_apply, Pi.single_eq_same, mul_one] using add_left_cancel hentry
  have h0 := congrFun hvec 0; have h1 := congrFun hvec 1
  rw [hα1_q1, hq0] at h0 h1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hpos : 0 < (wgkbBeta A M b 1)⁻¹ * (wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹ :=
    mul_pos (mul_pos (inv_pos.mpr hβ1_pos) (inv_pos.mpr hα0_pos)) (inv_pos.mpr hβ0_pos)
  nlinarith

/-! ### Krylov Subspace Identity and Cholesky Invariance (`\label{sec4}`, lines 509–514, 571–574) -/

private lemma wgkb_krylov_ind {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) :
    ∀ k : ℕ, WGKBNonBreakdown A M b k →
      let K : Module.End ℝ (Fin n → ℝ) := Matrix.mulVecLin (M⁻¹ * Aᵀ * A)
      let v₀ : Fin n → ℝ := (M⁻¹ * Aᵀ) *ᵥ b
      (∀ i < k, wgkbQ A M b i ∈ K.krylovSubspace v₀ (i + 1)) ∧
      (∀ i < k, (K ^ i) v₀ ∈
        Submodule.span ℝ (Set.range (fun j : Fin (i + 1) ↦ wgkbQ A M b j.1)))
  | 0, _ => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hnb => by
    dsimp only
    set K : Module.End ℝ (Fin n → ℝ) := Matrix.mulVecLin (M⁻¹ * Aᵀ * A)
    set v₀ : Fin n → ℝ := (M⁻¹ * Aᵀ) *ᵥ b
    obtain ⟨hq_prev, hv_prev⟩ := wgkb_krylov_ind hM A hb k (hnb.mono (Nat.le_succ k))
    have hβ0_pos : 0 < wgkbBeta A M b 0 := (wgkbBeta_zero_pos_iff A M b).mpr hb
    have hα_k : 0 < wgkbAlpha A M b k := (hnb ⟨k, Nat.lt_succ_self k⟩).1
    have hp0 : wgkbP A M b 0 = (wgkbBeta A M b 0)⁻¹ • b := by
      have hb_eq := wgkbBeta_zero_smul_wgkbP_zero A M b
      conv_rhs => arg 2; rw [← hb_eq]
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hβ0_pos), one_smul]
    have hq0_eq : wgkbQ A M b 0 = ((wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) • v₀ := by
      have hα0_pos : 0 < wgkbAlpha A M b 0 := (hnb ⟨0, Nat.succ_pos k⟩).1
      have h0 : wgkbQ A M b 0 = (wgkbAlpha A M b 0)⁻¹ • ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0) := by
        rw [← wgkbAlpha_zero_smul_wgkbQ_zero hM, smul_smul, inv_mul_cancel₀ (ne_of_gt hα0_pos),
          one_smul]
      rw [h0, hp0, Matrix.mulVec_smul, smul_smul]
    have hq_k_mem : wgkbQ A M b k ∈ K.krylovSubspace v₀ (k + 1) := by
      cases k with
      | zero => rw [hq0_eq]; exact Submodule.smul_mem _ _ (K.mem_krylovSubspace_self le_rfl)
      | succ r =>
        have hβ_r1 : 0 < wgkbBeta A M b (r + 1) := (hnb ⟨r, by omega⟩).2
        have hq_r_mem : wgkbQ A M b r ∈ K.krylovSubspace v₀ (r + 1) := hq_prev r (by omega)
        have hKq_r : K (wgkbQ A M b r) ∈ K.krylovSubspace v₀ (r + 2) := by
          rw [Module.End.krylovSubspace_def] at hq_r_mem
          refine Submodule.span_induction
            (p := fun x _ ↦ K x ∈ K.krylovSubspace v₀ (r + 2)) ?_ ?_ ?_ ?_ hq_r_mem
          · rintro _ ⟨j, hj, rfl⟩
            change K ((K ^ j) v₀) ∈ K.krylovSubspace v₀ (r + 2)
            rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
            exact K.pow_apply_mem_krylovSubspace v₀ (Nat.succ_lt_succ hj)
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
        have hMatp_r : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b r ∈ K.krylovSubspace v₀ (r + 2) := by
          cases r with
          | zero =>
            rw [← wgkbAlpha_zero_smul_wgkbQ_zero hM A b]
            exact Submodule.smul_mem _ _ (K.krylovSubspace_mono v₀ (Nat.le_succ 1) hq_r_mem)
          | succ s =>
            have hadd : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b (s + 1) =
                wgkbAlpha A M b (s + 1) • wgkbQ A M b (s + 1) +
                  wgkbBeta A M b (s + 1) • wgkbQ A M b s := by
              rw [wgkbAlpha_succ_smul_wgkbQ_succ hM]; abel
            rw [hadd]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (K.krylovSubspace_mono v₀ (Nat.le_succ (s + 2)) hq_r_mem))
              (Submodule.smul_mem _ _ (K.krylovSubspace_mono v₀
                (by omega : s + 1 ≤ s + 3) (hq_prev s (by omega))))
        have hp_r1 : wgkbP A M b (r + 1) = (wgkbBeta A M b (r + 1))⁻¹ •
            (A *ᵥ wgkbQ A M b r - wgkbAlpha A M b r • wgkbP A M b r) := by
          rw [← wgkbBeta_succ_smul_wgkbP_succ, smul_smul, inv_mul_cancel₀ (ne_of_gt hβ_r1),
            one_smul]
        have hq_r1 : wgkbQ A M b (r + 1) = (wgkbAlpha A M b (r + 1))⁻¹ •
            ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b (r + 1) - wgkbBeta A M b (r + 1) • wgkbQ A M b r) := by
          rw [← wgkbAlpha_succ_smul_wgkbQ_succ hM, smul_smul, inv_mul_cancel₀ (ne_of_gt hα_k),
            one_smul]
        rw [hq_r1, hp_r1, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul]
        have hKq_eq : (M⁻¹ * Aᵀ) *ᵥ (A *ᵥ wgkbQ A M b r) = K (wgkbQ A M b r) :=
          Matrix.mulVec_mulVec _ _ _
        rw [hKq_eq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.smul_mem _ _ (Submodule.sub_mem _ hKq_r (Submodule.smul_mem _ _ hMatp_r)))
          (Submodule.smul_mem _ _ (K.krylovSubspace_mono v₀ (Nat.le_succ (r + 1)) hq_r_mem)))
    have hv_k_mem : (K ^ k) v₀ ∈
        Submodule.span ℝ (Set.range (fun j : Fin (k + 1) ↦ wgkbQ A M b j.1)) := by
      cases k with
      | zero =>
        rw [pow_zero, one_apply_eq_self]
        have hmul : (wgkbBeta A M b 0 * wgkbAlpha A M b 0) *
            ((wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) = 1 := by
          field_simp [ne_of_gt hβ0_pos, ne_of_gt hα_k]
        have hv0 : v₀ = (wgkbBeta A M b 0 * wgkbAlpha A M b 0) • wgkbQ A M b 0 := by
          rw [hq0_eq, smul_smul, hmul, one_smul]
        rw [hv0]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      | succ r =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
        refine Submodule.span_induction (p := fun x _ ↦ K x ∈
          Submodule.span ℝ (Set.range (fun i : Fin (r + 2) ↦ wgkbQ A M b i.1)))
          ?_ ?_ ?_ ?_ (hv_prev r (by omega))
        · rintro _ ⟨j, rfl⟩
          have hKj : K (wgkbQ A M b j.1) = (M⁻¹ * Aᵀ) *ᵥ (A *ᵥ wgkbQ A M b j.1) :=
            (Matrix.mulVec_mulVec (wgkbQ A M b j.1) (M⁻¹ * Aᵀ) A).symm
          have hAq : A *ᵥ wgkbQ A M b j.1 =
              wgkbBeta A M b (j.1 + 1) • wgkbP A M b (j.1 + 1) +
                wgkbAlpha A M b j.1 • wgkbP A M b j.1 := by
            rw [wgkbBeta_succ_smul_wgkbP_succ]; abel
          have hMatp_succ : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b (j.1 + 1) =
              wgkbAlpha A M b (j.1 + 1) • wgkbQ A M b (j.1 + 1) +
                wgkbBeta A M b (j.1 + 1) • wgkbQ A M b j.1 := by
            rw [wgkbAlpha_succ_smul_wgkbQ_succ hM]; abel
          have hMatp_j : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b j.1 ∈
              Submodule.span ℝ (Set.range (fun i : Fin (r + 2) ↦ wgkbQ A M b i.1)) := by
            cases hj0 : j.1 with
            | zero =>
              rw [← wgkbAlpha_zero_smul_wgkbQ_zero hM A b]
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, Nat.succ_pos _⟩, rfl⟩)
            | succ s =>
              have hadd : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b (s + 1) =
                  wgkbAlpha A M b (s + 1) • wgkbQ A M b (s + 1) +
                    wgkbBeta A M b (s + 1) • wgkbQ A M b s := by
                rw [wgkbAlpha_succ_smul_wgkbQ_succ hM]; abel
              rw [hadd]
              exact Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s + 1, by omega⟩, rfl⟩))
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, by omega⟩, rfl⟩))
          rw [hKj, hAq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMatp_succ]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.castSucc, rfl⟩))))
            (Submodule.smul_mem _ _ hMatp_j)
        · rw [map_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
    exact ⟨fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact hq_prev i h
        · exact hq_k_mem,
      fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact hv_prev i h
        · exact hv_k_mem⟩

/-- **Krylov subspace identity** (Section 4, lines 572–574):
`span {q_0, ..., q_{k-1}} = 𝒦_k(M⁻¹ Aᵀ A, M⁻¹ Aᵀ b)`. -/
theorem span_wgkbQ_eq_krylovSubspace {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    Submodule.span ℝ (Set.range (fun i : Fin k ↦ wgkbQ A M b i.1)) =
      Module.End.krylovSubspace (Matrix.mulVecLin (M⁻¹ * Aᵀ * A)) ((M⁻¹ * Aᵀ) *ᵥ b) k := by
  obtain ⟨hq, hv⟩ := wgkb_krylov_ind hM A hb k hnb
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Module.End.krylovSubspace_mono (Matrix.mulVecLin (M⁻¹ * Aᵀ * A)) ((M⁻¹ * Aᵀ) *ᵥ b)
      (Nat.succ_le_of_lt i.2) (hq i.1 i.2)
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hsub : Submodule.span ℝ (Set.range (fun i : Fin (j + 1) ↦ wgkbQ A M b i.1)) ≤
        Submodule.span ℝ (Set.range (fun i : Fin k ↦ wgkbQ A M b i.1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt hj)⟩, rfl⟩
    exact hsub (hv j hj)

/-- **Cholesky invariance of WGKB** (Section 4, lines 509–514): if `M = Lᵀ * L` with `IsUnit L`,
then WGKB on `(A, M, b)` produces the exact same `α_i`, `β_i`, `p_i`, and `B_k` as standard
(unweighted) GKB on `(A * L⁻¹, 1, b)`, while `q_i(A, M, b) = L⁻¹ *ᵥ q_i(A * L⁻¹, 1, b)`. -/
theorem wgkb_cholesky_invariance {m n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hML : M = Lᵀ * L) (hL : IsUnit L) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    wgkbAlpha A M b = wgkbAlpha (A * L⁻¹) 1 b ∧
    wgkbBeta A M b = wgkbBeta (A * L⁻¹) 1 b ∧
    wgkbP A M b = wgkbP (A * L⁻¹) 1 b ∧
    wgkbBidiag A M b = wgkbBidiag (A * L⁻¹) 1 b ∧
    ∀ i : ℕ, wgkbQ A M b i = L⁻¹ *ᵥ wgkbQ (A * L⁻¹) 1 b i := by
  have hL_det : IsUnit L.det := isUnit_det_of_isUnit_wgkb hL
  have hL_mul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL_det
  have hMinv : M⁻¹ = L⁻¹ * (L⁻¹)ᵀ := by
    rw [hML, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hαq_of_s : ∀ {s₁ s₂ : Fin n → ℝ}, s₁ = L⁻¹ *ᵥ s₂ →
      weightedNorm M s₁ = weightedNorm 1 s₂ ∧
      (if weightedNorm M s₁ = 0 then 0 else (weightedNorm M s₁)⁻¹ • s₁) =
        L⁻¹ *ᵥ (if weightedNorm 1 s₂ = 0 then 0 else (weightedNorm 1 s₂)⁻¹ • s₂) := by
    intro s₁ s₂ hs
    have hα : weightedNorm M s₁ = weightedNorm 1 s₂ := by
      rw [hs, weightedNorm_eq_euclidNorm_mulVec hML, Matrix.mulVec_mulVec, hL_mul_inv,
        Matrix.one_mulVec]
      simp [weightedNorm_apply, weightedInner_apply, euclidNorm_apply]
    refine ⟨hα, ?_⟩
    rw [hα, hs]; split_ifs <;> simp [Matrix.mulVec_smul]
  have hstep : ∀ i : ℕ,
      wgkbAlpha A M b i = wgkbAlpha (A * L⁻¹) 1 b i ∧
      wgkbBeta A M b i = wgkbBeta (A * L⁻¹) 1 b i ∧
      wgkbP A M b i = wgkbP (A * L⁻¹) 1 b i ∧
      wgkbQ A M b i = L⁻¹ *ᵥ wgkbQ (A * L⁻¹) 1 b i := by
    intro i
    induction i with
    | zero =>
      have hβ : wgkbBeta A M b 0 = wgkbBeta (A * L⁻¹) 1 b 0 := rfl
      have hp : wgkbP A M b 0 = wgkbP (A * L⁻¹) 1 b 0 := rfl
      have hs : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0 =
          L⁻¹ *ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (A * L⁻¹)ᵀ) *ᵥ wgkbP (A * L⁻¹) 1 b 0) := by
        rw [hp, hMinv, inv_one, Matrix.one_mul, Matrix.transpose_mul,
          Matrix.mul_assoc L⁻¹ (L⁻¹)ᵀ Aᵀ, Matrix.mulVec_mulVec]
      obtain ⟨hα, hq⟩ := hαq_of_s hs
      exact ⟨hα, hβ, hp, hq⟩
    | succ i ih =>
      rcases ih with ⟨hαi, _, hpi, hqi⟩
      have hr : A *ᵥ wgkbQ A M b i - wgkbAlpha A M b i • wgkbP A M b i =
          (A * L⁻¹) *ᵥ wgkbQ (A * L⁻¹) 1 b i -
            wgkbAlpha (A * L⁻¹) 1 b i • wgkbP (A * L⁻¹) 1 b i := by
        rw [hqi, hαi, hpi, Matrix.mulVec_mulVec]
      have hβ : wgkbBeta A M b (i + 1) = wgkbBeta (A * L⁻¹) 1 b (i + 1) := by
        change euclidNorm (A *ᵥ wgkbQ A M b i - wgkbAlpha A M b i • wgkbP A M b i) =
          euclidNorm ((A * L⁻¹) *ᵥ wgkbQ (A * L⁻¹) 1 b i -
            wgkbAlpha (A * L⁻¹) 1 b i • wgkbP (A * L⁻¹) 1 b i)
        rw [hr]
      have hp : wgkbP A M b (i + 1) = wgkbP (A * L⁻¹) 1 b (i + 1) := by
        change (if wgkbBeta A M b (i + 1) = 0 then 0
          else (wgkbBeta A M b (i + 1))⁻¹ •
            (A *ᵥ wgkbQ A M b i - wgkbAlpha A M b i • wgkbP A M b i)) =
          (if wgkbBeta (A * L⁻¹) 1 b (i + 1) = 0 then 0
            else (wgkbBeta (A * L⁻¹) 1 b (i + 1))⁻¹ •
              ((A * L⁻¹) *ᵥ wgkbQ (A * L⁻¹) 1 b i -
                wgkbAlpha (A * L⁻¹) 1 b i • wgkbP (A * L⁻¹) 1 b i))
        rw [hβ, hr]
      have hs : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b (i + 1) - wgkbBeta A M b (i + 1) • wgkbQ A M b i =
          L⁻¹ *ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (A * L⁻¹)ᵀ) *ᵥ
            wgkbP (A * L⁻¹) 1 b (i + 1) -
              wgkbBeta (A * L⁻¹) 1 b (i + 1) • wgkbQ (A * L⁻¹) 1 b i) := by
        rw [hp, hβ, hqi, hMinv, inv_one, Matrix.one_mul, Matrix.transpose_mul,
          Matrix.mul_assoc L⁻¹ (L⁻¹)ᵀ Aᵀ,
          ← Matrix.mulVec_mulVec (wgkbP (A * L⁻¹) 1 b (i + 1)) L⁻¹ ((L⁻¹)ᵀ * Aᵀ),
          Matrix.mulVec_sub, Matrix.mulVec_smul]
      obtain ⟨hα, hq⟩ := hαq_of_s hs
      exact ⟨hα, hβ, hp, hq⟩
  refine ⟨funext fun i ↦ (hstep i).1, funext fun i ↦ (hstep i).2.1,
    funext fun i ↦ (hstep i).2.2.1, ?_, fun i ↦ (hstep i).2.2.2⟩
  funext k; ext r c
  simp only [wgkbBidiag_apply, (hstep c.1).1, (hstep (c.1 + 1)).2.1]

/-! ### 3. Proposition 4.1: Approximate WSVD Triplet Residuals (lines 482–505) -/

/-- Approximate left weighted singular vector `ū_i^{(k)} = P_{k+1} *ᵥ y` (line 480). -/
@[expose] noncomputable def wgkbApproxLeftVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ)
    (y : Fin (k + 1) → ℝ) : Fin m → ℝ :=
  wgkbPMat A M b (k + 1) *ᵥ y
/-- Definitional expansion of `wgkbApproxLeftVec`. -/
theorem wgkbApproxLeftVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ)
    (y : Fin (k + 1) → ℝ) :
    wgkbApproxLeftVec A M b k y = wgkbPMat A M b (k + 1) *ᵥ y := rfl
@[simp] theorem wgkbApproxLeftVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ)
    (y : Fin (k + 1) → ℝ) (r : Fin m) :
    wgkbApproxLeftVec A M b k y r = (wgkbPMat A M b (k + 1) *ᵥ y) r := rfl

/-- Approximate right weighted singular vector `v̄_i^{(k)} = Q_k *ᵥ h` (line 480). -/
@[expose] noncomputable def wgkbApproxRightVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ)
    (h : Fin k → ℝ) : Fin n → ℝ :=
  wgkbQMat A M b k *ᵥ h
/-- Definitional expansion of `wgkbApproxRightVec`. -/
theorem wgkbApproxRightVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ)
    (h : Fin k → ℝ) :
    wgkbApproxRightVec A M b k h = wgkbQMat A M b k *ᵥ h := rfl
@[simp] theorem wgkbApproxRightVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ)
    (h : Fin k → ℝ) (r : Fin n) :
    wgkbApproxRightVec A M b k h r = (wgkbQMat A M b k *ᵥ h) r := rfl

/-- **Proposition 4.1 (lines 482–505, repaired)**: for any singular triplet `(θ, y, h)` of
`B_k = wgkbBidiag A M b k`, the approximate WSVD triplet `(θ, ū, v̄)` satisfies
`A v̄ - θ ū = 0` and `Aᵀ ū - θ M v̄ = (α_k y_k) M q_k`. -/
theorem wgkb_approx_triplet_residuals {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ)
    (θ : ℝ) (y : Fin (k + 1) → ℝ) (h : Fin k → ℝ)
    (hyh : wgkbBidiag A M b k *ᵥ h = θ • y)
    (hyhT : (wgkbBidiag A M b k)ᵀ *ᵥ y = θ • h) :
    A *ᵥ wgkbApproxRightVec A M b k h - θ • wgkbApproxLeftVec A M b k y = 0 ∧
    Aᵀ *ᵥ wgkbApproxLeftVec A M b k y - θ • (M *ᵥ wgkbApproxRightVec A M b k h) =
      (wgkbAlpha A M b k * y (Fin.last k)) • (M *ᵥ wgkbQ A M b k) := by
  have hM_mul_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_det_of_isUnit_wgkb hM.isUnit)
  refine ⟨?_, ?_⟩
  · rw [wgkbApproxRightVec_def, wgkbApproxLeftVec_def, Matrix.mulVec_mulVec,
      mul_wgkbQMat_eq_wgkbPMat_mul_bidiag, ← Matrix.mulVec_mulVec, hyh, Matrix.mulVec_smul,
      sub_self]
  · rw [wgkbApproxLeftVec_def, wgkbApproxRightVec_def]
    have hAt : Aᵀ = M * (M⁻¹ * Aᵀ) := by
      rw [← Matrix.mul_assoc M M⁻¹ Aᵀ, hM_mul_inv, Matrix.one_mul]
    rw [hAt, ← Matrix.mulVec_mulVec (wgkbPMat A M b (k + 1) *ᵥ y) M (M⁻¹ * Aᵀ),
      Matrix.mulVec_mulVec y (M⁻¹ * Aᵀ) (wgkbPMat A M b (k + 1)),
      inv_mul_transpose_mul_wgkbPMat_eq hM, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec y (wgkbQMat A M b k) (wgkbBidiag A M b k)ᵀ, hyhT,
      Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hv1 : Matrix.vecMulVec (wgkbAlpha A M b k • wgkbQ A M b k)
        (Pi.single (Fin.last k) 1) *ᵥ y =
        (wgkbAlpha A M b k * y (Fin.last k)) • wgkbQ A M b k := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp only [Pi.single_eq_same, mul_one]; ring
      · intro c _ hc; simp [Pi.single_eq_of_ne hc]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hv1, Matrix.mulVec_smul, add_sub_cancel_left]

/-- Concrete `2 × 2` counterexample showing that the paper's un-repaired Proposition 4.1 RHS
disagrees with `Aᵀ *ᵥ ū - θ • (M *ᵥ v̄)` (both without the `y (Fin.last k)` factor as in
Eq. (4.8), and with `q_{k-1}` instead of `q_k` as in lines 502 and 507). -/
theorem exists_wgkb_prop4_1_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
      (θ : ℝ) (y : Fin 2 → ℝ) (h : Fin 1 → ℝ),
      M.PosDef ∧ b ≠ 0 ∧ WGKBNonBreakdown A M b 1 ∧
      wgkbBidiag A M b 1 *ᵥ h = θ • y ∧ (wgkbBidiag A M b 1)ᵀ *ᵥ y = θ • h ∧
      Aᵀ *ᵥ wgkbApproxLeftVec A M b 1 y - θ • (M *ᵥ wgkbApproxRightVec A M b 1 h) ≠
        (wgkbAlpha A M b 1 * y (Fin.last 1)) • (M *ᵥ wgkbQ A M b 0) ∧
      Aᵀ *ᵥ wgkbApproxLeftVec A M b 1 y - θ • (M *ᵥ wgkbApproxRightVec A M b 1 h) ≠
        wgkbAlpha A M b 1 • (M *ᵥ wgkbQ A M b 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := ![1, 1]
  obtain ⟨hM, hb, hnb, hα0_sq, hβ1_sq, hα0_pos, hβ1_pos, hq0, hα1_q1⟩ := wgkb_counterexample_vals
  have hβ0_pos : 0 < wgkbBeta A M b 0 := (wgkbBeta_zero_pos_iff A M b).mpr hb
  let θ : ℝ := Real.sqrt (wgkbAlpha A M b 0 ^ 2 + wgkbBeta A M b 1 ^ 2)
  have hθ_sq0 : θ ^ 2 = wgkbAlpha A M b 0 ^ 2 + wgkbBeta A M b 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hθ_sq : θ ^ 2 = 17 / 5 := by linarith
  have hθ_pos : 0 < θ := by
    nlinarith [Real.sqrt_nonneg (wgkbAlpha A M b 0 ^ 2 + wgkbBeta A M b 1 ^ 2)]
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
  let y : Fin 2 → ℝ := ![wgkbAlpha A M b 0 / θ, wgkbBeta A M b 1 / θ]
  let h : Fin 1 → ℝ := ![1]
  have hyh : wgkbBidiag A M b 1 *ᵥ h = θ • y := by
    ext i; fin_cases i <;>
      simp [wgkbBidiag_apply, Matrix.mulVec, dotProduct, h, y, mul_div_cancel₀ _ hθ_ne]
  have hyhT : (wgkbBidiag A M b 1)ᵀ *ᵥ y = θ • h := by
    ext j; fin_cases j
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, wgkbBidiag_apply,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero,
      Nat.reduceAdd, zero_add, h, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    calc wgkbAlpha A M b 0 * (wgkbAlpha A M b 0 / θ) + wgkbBeta A M b 1 * (wgkbBeta A M b 1 / θ)
        = (wgkbAlpha A M b 0 ^ 2 + wgkbBeta A M b 1 ^ 2) / θ := by ring
      _ = θ ^ 2 / θ := by rw [hθ_sq0]
      _ = θ * 1 := by rw [sq, mul_div_cancel_right₀ _ hθ_ne, mul_one]
  have hres := (wgkb_approx_triplet_residuals hM A b 1 θ y h hyh hyhT).2
  have hy1_pos : 0 < y (Fin.last 1) := div_pos hβ1_pos hθ_pos
  have hy1_ne_one : y (Fin.last 1) ≠ 1 := by
    intro h1
    have hsq1 : (wgkbBeta A M b 1 / θ) ^ 2 = 1 := by
      have h1' : wgkbBeta A M b 1 / θ = 1 := h1
      rw [h1', one_pow]
    rw [div_pow, hβ1_sq, hθ_sq] at hsq1; norm_num at hsq1
  have hpos : 0 < (wgkbBeta A M b 1)⁻¹ * (wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹ :=
    mul_pos (mul_pos (inv_pos.mpr hβ1_pos) (inv_pos.mpr hα0_pos)) (inv_pos.mpr hβ0_pos)
  refine ⟨A, M, b, θ, y, h, hM, hb, hnb, hyh, hyhT, fun heq1 ↦ ?_, fun heq2 ↦ ?_⟩
  · rw [hres] at heq1; simp only [M, Matrix.one_mulVec] at heq1
    have hq_eq : wgkbAlpha A M b 1 • wgkbQ A M b 1 = wgkbAlpha A M b 1 • wgkbQ A M b 0 := by
      have hsc := congrArg (fun v : Fin 2 → ℝ ↦ (y (Fin.last 1))⁻¹ • v) heq1
      rw [smul_smul, ← mul_assoc, mul_comm _ (wgkbAlpha A M b 1), mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hy1_pos), mul_one,
        smul_smul, ← mul_assoc, mul_comm _ (wgkbAlpha A M b 1), mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hy1_pos), mul_one] at hsc
      exact hsc
    have h0 := congrFun hq_eq 0; have h1 := congrFun hq_eq 1
    rw [hα1_q1, hq0] at h0 h1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    nlinarith
  · rw [hres] at heq2; simp only [M, Matrix.one_mulVec] at heq2
    have h0r := congrFun heq2 0; simp only [Pi.smul_apply, smul_eq_mul] at h0r
    have h0_ne : wgkbAlpha A M b 1 * wgkbQ A M b 1 0 ≠ 0 := by
      have := congrFun hα1_q1 0
      simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at this
      linarith
    exact hy1_ne_one (mul_right_cancel₀ h0_ne (by linarith))

end

end Papers.arxiv_2312_10403
