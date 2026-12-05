module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.OrthogonalSubspacesThm3

import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
import PaperLib.Analysis.Matrix.UnitarySVD

/-!
# Section 5.1: IF-QIPM Algorithm 3, Trace Bounds, and Lyapunov/Homotopy Helpers

Formalizes the single-step and trajectory predicates for Algorithm 3, the
literal Step 4 matrix `(X_k^T S_k) / n`, the exact trace update and sharp two-sided duality-gap
bounds for inexact OSS steps, and the matrix-analytic centrality, Lyapunov coercivity, and
homotopy positive-definiteness lemmas used in `Papers/arxiv_2312_11253/InexactFeasibleQIPM.lean`.

## Main declarations

- **Algorithm 3 (`alg: IF-IPM`)**: `IsIfQipmStep`, `IsIfQipmRun`, `ifQipmLiteralStep4Matrix`.
- **Trace identities and sharp two-sided bounds**: `abs_trace_le_sqrt_card_mul_matrixFrobNorm`,
  `trace_update_of_isInexactOssStep`, `trace_update_bounds_of_isInexactOssStep`.
- **Matrix-analytic helpers**: `matrixFrobNorm_sq_isSymm`, `matrixFrobNorm_sdoCentralityMatrix_sq`,
  `matrixFrobNorm_sdoCentralityMatrix_conj_le_symm`, `lyapunov_half_mul_frob_le`,
  `homotopy_posDef_of_symm_mul_posDef`.

## Source correspondence

`sn-article.tex`, Section 5.1 (lines 842–879):
- Lines 842–863: `IsIfQipmStep`, `IsIfQipmRun`, and
  `ifQipmLiteralStep4Matrix`.
- Lines 867–879: two-sided trace update bounds and NT matrix-analytic
  lemmas supporting repaired Theorem 4.

## Formalization Notes

See `Papers/arxiv_2312_11253/InexactFeasibleQIPMWitnesses.lean` and
`README.md#formalization-notes` for the `Fin 2` counterexample refuting literal Step 4
(`sn-article.tex`, line 857).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Algorithm 3 (`alg: IF-IPM`) Predicates and Literal Step 4 Matrix -/

section Algorithm3

/-- Single-iteration transition predicate for Algorithm 3 (IF-QIPM) with Nesterov–Todd scaling
`sdpNtScalingG Xk Sk`, centering `σ = 1 - δ / Real.sqrt n`, and repaired scalar Step 4
`(Xk1 * Sk1).trace = (n : ℝ) * μk1`. -/
def IsIfQipmStep {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (Q₂ : Matrix (UpperTriIdx n) k ℝ) (γ δ β ε : ℝ)
    (Xk Xk1 : Matrix (Fin n) (Fin n) ℝ) (yk yk1 : m → ℝ)
    (Sk Sk1 : Matrix (Fin n) (Fin n) ℝ) (μk μk1 : ℝ) : Prop :=
  ((n : ℝ) * μk ≤ ε → Xk1 = Xk ∧ yk1 = yk ∧ Sk1 = Sk ∧ μk1 = μk) ∧
  ((n : ℝ) * μk > ε →
    ∃ (lam : k → ℝ) (Δy : m → ℝ) (ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ),
      IsInexactOssStep A Q₂ (sdpNtScalingG Xk Sk) Xk Sk (1 - δ / Real.sqrt n) μk β
        lam Δy ΔX ΔS rc ∧
      Xk1 = Xk + ΔX ∧ yk1 = yk + Δy ∧ Sk1 = Sk + ΔS ∧
      (Xk1 * Sk1).trace = (n : ℝ) * μk1 ∧ IsInFrobeniusNeighborhood A b C γ Xk1 yk1 Sk1)

lemma isIfQipmStep_def {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (Q₂ : Matrix (UpperTriIdx n) k ℝ) (γ δ β ε : ℝ)
    (Xk Xk1 : Matrix (Fin n) (Fin n) ℝ) (yk yk1 : m → ℝ)
    (Sk Sk1 : Matrix (Fin n) (Fin n) ℝ) (μk μk1 : ℝ) :
    IsIfQipmStep A b C Q₂ γ δ β ε Xk Xk1 yk yk1 Sk Sk1 μk μk1 =
      (((n : ℝ) * μk ≤ ε → Xk1 = Xk ∧ yk1 = yk ∧ Sk1 = Sk ∧ μk1 = μk) ∧
      ((n : ℝ) * μk > ε →
        ∃ (lam : k → ℝ) (Δy : m → ℝ) (ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ),
          IsInexactOssStep A Q₂ (sdpNtScalingG Xk Sk) Xk Sk (1 - δ / Real.sqrt n) μk β
            lam Δy ΔX ΔS rc ∧
          Xk1 = Xk + ΔX ∧ yk1 = yk + Δy ∧ Sk1 = Sk + ΔS ∧
          (Xk1 * Sk1).trace = (n : ℝ) * μk1 ∧ IsInFrobeniusNeighborhood A b C γ Xk1 yk1 Sk1)) := by
  rfl

@[simp, grind =] lemma isIfQipmStep_iff {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ} {γ δ β ε : ℝ}
    {Xk Xk1 : Matrix (Fin n) (Fin n) ℝ} {yk yk1 : m → ℝ}
    {Sk Sk1 : Matrix (Fin n) (Fin n) ℝ} {μk μk1 : ℝ} :
    IsIfQipmStep A b C Q₂ γ δ β ε Xk Xk1 yk yk1 Sk Sk1 μk μk1 ↔
      ((n : ℝ) * μk ≤ ε → Xk1 = Xk ∧ yk1 = yk ∧ Sk1 = Sk ∧ μk1 = μk) ∧
      ((n : ℝ) * μk > ε →
        ∃ (lam : k → ℝ) (Δy : m → ℝ) (ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ),
          IsInexactOssStep A Q₂ (sdpNtScalingG Xk Sk) Xk Sk (1 - δ / Real.sqrt n) μk β
            lam Δy ΔX ΔS rc ∧
          Xk1 = Xk + ΔX ∧ yk1 = yk + Δy ∧ Sk1 = Sk + ΔS ∧
          (Xk1 * Sk1).trace = (n : ℝ) * μk1 ∧ IsInFrobeniusNeighborhood A b C γ Xk1 yk1 Sk1) := by
  rfl

/-- Trajectory predicate for Algorithm 3 (IF-QIPM) initialized at
`(X 0, y 0, S 0) ∈ \mathcal{N}_F(\gamma)` with `0 ≤ β < δ < 1`, symmetric constraints `A`,
nullspace basis `Q₂`, `(X 0 * S 0).trace = (n : ℝ) * μ 0`, and `IsIfQipmStep` at each step. -/
def IsIfQipmRun {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (Q₂ : Matrix (UpperTriIdx n) k ℝ) (γ δ β ε : ℝ)
    (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (y : ℕ → m → ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ) (μ : ℕ → ℝ) : Prop :=
  0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ β ∧ β < δ ∧
  (∀ i, (A i).IsSymm) ∧ IsSdoNullspaceBasis A Q₂ ∧
  IsInFrobeniusNeighborhood A b C γ (X 0) (y 0) (S 0) ∧
  (X 0 * S 0).trace = (n : ℝ) * μ 0 ∧
  ∀ iter : ℕ, IsIfQipmStep A b C Q₂ γ δ β ε
    (X iter) (X (iter + 1)) (y iter) (y (iter + 1)) (S iter) (S (iter + 1)) (μ iter) (μ (iter + 1))

lemma isIfQipmRun_def {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (Q₂ : Matrix (UpperTriIdx n) k ℝ) (γ δ β ε : ℝ)
    (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (y : ℕ → m → ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ) (μ : ℕ → ℝ) :
    IsIfQipmRun A b C Q₂ γ δ β ε X y S μ =
      (0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ β ∧ β < δ ∧
      (∀ i, (A i).IsSymm) ∧ IsSdoNullspaceBasis A Q₂ ∧
      IsInFrobeniusNeighborhood A b C γ (X 0) (y 0) (S 0) ∧
      (X 0 * S 0).trace = (n : ℝ) * μ 0 ∧
      ∀ iter : ℕ, IsIfQipmStep A b C Q₂ γ δ β ε
        (X iter) (X (iter + 1)) (y iter) (y (iter + 1))
        (S iter) (S (iter + 1)) (μ iter) (μ (iter + 1))) := by rfl

@[simp, grind =] lemma isIfQipmRun_iff {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ} {γ δ β ε : ℝ}
    {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {y : ℕ → m → ℝ}
    {S : ℕ → Matrix (Fin n) (Fin n) ℝ} {μ : ℕ → ℝ} :
    IsIfQipmRun A b C Q₂ γ δ β ε X y S μ ↔
      0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ β ∧ β < δ ∧
      (∀ i, (A i).IsSymm) ∧ IsSdoNullspaceBasis A Q₂ ∧
      IsInFrobeniusNeighborhood A b C γ (X 0) (y 0) (S 0) ∧
      (X 0 * S 0).trace = (n : ℝ) * μ 0 ∧
      ∀ iter : ℕ, IsIfQipmStep A b C Q₂ γ δ β ε
        (X iter) (X (iter + 1)) (y iter) (y (iter + 1))
        (S iter) (S (iter + 1)) (μ iter) (μ (iter + 1)) := by rfl

/-- Literal matrix expression `(X_k^T S_k) / n` from Algorithm 3 Step 4 (`sn-article.tex`,
line 857). -/
noncomputable def ifQipmLiteralStep4Matrix {n : ℕ}
    (Xk Sk : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((n : ℝ)⁻¹) • (Xkᵀ * Sk)

lemma ifQipmLiteralStep4Matrix_def {n : ℕ} (Xk Sk : Matrix (Fin n) (Fin n) ℝ) :
    ifQipmLiteralStep4Matrix Xk Sk = ((n : ℝ)⁻¹) • (Xkᵀ * Sk) := by rfl

@[simp, grind =] lemma ifQipmLiteralStep4Matrix_apply {n : ℕ}
    (Xk Sk : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ifQipmLiteralStep4Matrix Xk Sk i j = (n : ℝ)⁻¹ * (Xkᵀ * Sk) i j := by rfl

end Algorithm3

/-! ### 2. Trace Update Identities and Sharp Two-Sided Gap Bounds -/

section TraceBounds

/-- Cauchy–Schwarz bound on the trace:
`|M.trace| ≤ Real.sqrt (Fintype.card n) * matrixFrobNorm M`. -/
theorem abs_trace_le_sqrt_card_mul_matrixFrobNorm {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    |M.trace| ≤ Real.sqrt (Fintype.card n) * matrixFrobNorm M := by
  refine (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (matrixFrobNorm_nonneg M))).mp ?_
  rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), matrixFrobNorm_sq]
  simp only [Real.norm_eq_abs, sq_abs, trace, diag_apply]
  have hcs : (∑ i : n, (1 : ℝ) * M i i) ^ 2 ≤
      (∑ _i : n, (1 : ℝ) ^ 2) * (∑ i : n, M i i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ M i i)
  have hdiag : ∑ i : n, M i i ^ 2 ≤ ∑ i : n, ∑ j : n, M i j ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (fun j _ ↦ sq_nonneg (M i j))
      (Finset.mem_univ i)
  calc (∑ i : n, M i i) ^ 2
    _ = (∑ i : n, (1 : ℝ) * M i i) ^ 2 := by simp
    _ ≤ (Fintype.card n : ℝ) * (∑ i : n, M i i ^ 2) := by simpa using hcs
    _ ≤ (Fintype.card n : ℝ) * (∑ i : n, ∑ j : n, M i j ^ 2) :=
        mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)

/-- Exact duality-gap update for an inexact OSS step:
`((X + ΔX) * (S + ΔS)).trace = σ * (X * S).trace + rc.trace`. -/
theorem trace_update_of_isInexactOssStep {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ} {σ μ β : ℝ}
    {lam : k → ℝ} {Δy : m → ℝ} {ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P) (hQ₂_null : sdoConstraintMatrix A * Q₂ = 0)
    (hA : ∀ i, (A i).IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hμ : (X * S).trace = (n : ℝ) * μ)
    (hstep : IsInexactOssStep A Q₂ P X S σ μ β lam Δy ΔX ΔS rc) :
    ((X + ΔX) * (S + ΔS)).trace = σ * (X * S).trace + rc.trace := by
  have hz := zhangTransform_of_isInexactOssStep hA hX hS hstep
  have htr_z : (X * ΔS + ΔX * S).trace = σ * (X * S).trace - (X * S).trace + rc.trace := by
    have htr_eq := congrArg Matrix.trace hz
    simp only [trace_zhangTransform hP, ossRhs_def, trace_add, trace_sub, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul, hμ] at htr_eq ⊢
    linarith
  rcases isInexactOssStep_iff.mp hstep with ⟨_, _, _, rfl, rfl⟩
  have horth := trace_mul_eq_zero_of_isOssStep hQ₂_null hA lam Δy
  have hexp : (X + svecInv (Q₂ *ᵥ lam)) * (S + -∑ i : m, Δy i • A i) =
      X * S + (X * (-∑ i : m, Δy i • A i) + svecInv (Q₂ *ᵥ lam) * S) +
        svecInv (Q₂ *ᵥ lam) * (-∑ i : m, Δy i • A i) := by
    simp only [Matrix.add_mul, Matrix.mul_add]; abel
  rw [hexp, trace_add, trace_add, horth, add_zero, htr_z]; ring

/-- Sharp two-sided duality-gap bounds for an inexact OSS step with centering
`σ = 1 - δ / Real.sqrt n` and residual `matrixFrobNorm rc ≤ β * μ`. -/
theorem trace_update_bounds_of_isInexactOssStep {n : ℕ} [NeZero n] {m k : Type*}
    [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ} {δ μ β : ℝ}
    {lam : k → ℝ} {Δy : m → ℝ} {ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P) (hQ₂_null : sdoConstraintMatrix A * Q₂ = 0)
    (hA : ∀ i, (A i).IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hμ : (X * S).trace = (n : ℝ) * μ)
    (hstep : IsInexactOssStep A Q₂ P X S (1 - δ / Real.sqrt n) μ β lam Δy ΔX ΔS rc) :
    (1 - (δ + β) / Real.sqrt n) * (X * S).trace ≤ ((X + ΔX) * (S + ΔS)).trace ∧
      ((X + ΔX) * (S + ΔS)).trace ≤ (1 - (δ - β) / Real.sqrt n) * (X * S).trace := by
  have hupd := trace_update_of_isInexactOssStep hP hQ₂_null hA hX hS hμ hstep
  have hrc_norm : matrixFrobNorm rc ≤ β * μ := (isInexactOssStep_iff.mp hstep).2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero NeZero.out)
  have hrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hcs : |rc.trace| ≤ Real.sqrt n * (β * μ) := by
    have h1 := abs_trace_le_sqrt_card_mul_matrixFrobNorm rc
    rw [Fintype.card_fin] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hrc_norm (Real.sqrt_nonneg _))
  have hscale : Real.sqrt n * (β * μ) = (β / Real.sqrt n) * (X * S).trace := by
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
    calc Real.sqrt n * (β * μ)
      _ = (β / Real.sqrt n) * ((Real.sqrt n * Real.sqrt n) * μ) := by
          field_simp [hrt_pos.ne']
      _ = (β / Real.sqrt n) * ((n : ℝ) * μ) := by rw [hsq]
      _ = (β / Real.sqrt n) * (X * S).trace := by rw [hμ]
  rw [hscale, abs_le] at hcs
  have hlo : (1 - (δ + β) / Real.sqrt n) * (X * S).trace =
      (1 - δ / Real.sqrt n) * (X * S).trace - (β / Real.sqrt n) * (X * S).trace := by ring
  have hhi : (1 - (δ - β) / Real.sqrt n) * (X * S).trace =
      (1 - δ / Real.sqrt n) * (X * S).trace + (β / Real.sqrt n) * (X * S).trace := by ring
  refine ⟨by linarith [hcs.1], by linarith [hcs.2]⟩

end TraceBounds

/-! ### 3. NT Centrality, Lyapunov Coercivity, and Homotopy Helpers -/

section MatrixAnalysisHelpers

/-- Squared Frobenius norm of a real symmetric matrix equals `(M * M).trace`. -/
theorem matrixFrobNorm_sq_isSymm {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) :
    matrixFrobNorm M ^ 2 = (M * M).trace := by
  rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    RCLike.re_to_real, hM.eq]

/-- Trace expansion of `matrixFrobNorm (sdoCentralityMatrix A B μ) ^ 2` for positive definite
matrices `A` and `B`. -/
theorem matrixFrobNorm_sdoCentralityMatrix_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (μ : ℝ) :
    matrixFrobNorm (sdoCentralityMatrix A B μ) ^ 2 =
      (A * B * (A * B)).trace - 2 * μ * (A * B).trace + μ ^ 2 * (1 : Matrix n n ℝ).trace := by
  have hBs : B.IsSymm := isHermitian_iff_isSymm.mp hB.isHermitian
  have hQQ : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hCsymm : (sdoCentralityMatrix A B μ).IsSymm := isSymm_sdoCentralityMatrix A hBs μ
  have htr1 : (CFC.sqrt A * B * CFC.sqrt A).trace = (A * B).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm (CFC.sqrt A) (B * CFC.sqrt A),
      Matrix.mul_assoc B (CFC.sqrt A) (CFC.sqrt A), hQQ, trace_mul_comm B A]
  have htr2 : ((CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A * B * CFC.sqrt A)).trace =
      (A * B * (A * B)).trace := by
    have hmid : (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A * B * CFC.sqrt A) =
        CFC.sqrt A * (B * A * B * CFC.sqrt A) := by
      calc (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A * B * CFC.sqrt A)
        _ = CFC.sqrt A * B * (CFC.sqrt A * CFC.sqrt A) * B * CFC.sqrt A := by
            simp only [Matrix.mul_assoc]
        _ = CFC.sqrt A * (B * A * B * CFC.sqrt A) := by rw [hQQ]; simp only [Matrix.mul_assoc]
    rw [hmid, trace_mul_comm (CFC.sqrt A) (B * A * B * CFC.sqrt A),
      Matrix.mul_assoc (B * A * B) (CFC.sqrt A) (CFC.sqrt A), hQQ]
    calc (B * A * B * A).trace = (B * (A * B * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * B * (A * B)).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [matrixFrobNorm_sq_isSymm hCsymm, sdoCentralityMatrix_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul]
  rw [htr1, htr2]; ring

/-- Symmetrized upper bound on the centrality Frobenius norm under similarity `X' * S' ~ A₁ * B₁`
for positive definite `X', S'` and symmetric `A₁, B₁`. -/
theorem matrixFrobNorm_sdoCentralityMatrix_conj_le_symm {n : Type*} [Fintype n]
    [DecidableEq n] {P X' S' A₁ B₁ : Matrix n n ℝ} (hP : IsUnit P)
    (hX' : X'.PosDef) (hS' : S'.PosDef) (hA₁ : A₁.IsSymm) (hB₁ : B₁.IsSymm)
    (hsim : X' * S' = P⁻¹ * (A₁ * B₁) * P) (μ₁ : ℝ) :
    matrixFrobNorm (sdoCentralityMatrix X' S' μ₁) ≤
      matrixFrobNorm ((1 / 2 : ℝ) • (A₁ * B₁ + B₁ * A₁) - μ₁ • (1 : Matrix n n ℝ)) := by
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hPdet
  have htr1 : (X' * S').trace = (A₁ * B₁).trace := by
    rw [hsim, trace_mul_comm (P⁻¹ * (A₁ * B₁)) P, ← Matrix.mul_assoc P P⁻¹ (A₁ * B₁),
      hPPinv, Matrix.one_mul]
  have htr2 : (X' * S' * (X' * S')).trace = (A₁ * B₁ * (A₁ * B₁)).trace := by
    have hsq : X' * S' * (X' * S') = P⁻¹ * (A₁ * B₁ * (A₁ * B₁)) * P := by
      calc X' * S' * (X' * S')
        _ = P⁻¹ * (A₁ * B₁) * (P * P⁻¹) * (A₁ * B₁) * P := by
            rw [hsim]; simp only [Matrix.mul_assoc]
        _ = P⁻¹ * (A₁ * B₁ * (A₁ * B₁)) * P := by
            rw [hPPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsq, trace_mul_comm (P⁻¹ * (A₁ * B₁ * (A₁ * B₁))) P, ← Matrix.mul_assoc P P⁻¹,
      hPPinv, Matrix.one_mul]
  let M : Matrix n n ℝ := (1 / 2 : ℝ) • (A₁ * B₁ + B₁ * A₁) - μ₁ • 1
  let K : Matrix n n ℝ := (1 / 2 : ℝ) • (A₁ * B₁ - B₁ * A₁)
  have hM_symm : M.IsSymm := by
    rw [IsSymm]; simp only [M, transpose_sub, transpose_smul, transpose_add, transpose_mul,
      transpose_one, hA₁.eq, hB₁.eq, add_comm]
  have hK_skew : Kᵀ = -K := by
    simp only [K, transpose_smul, transpose_sub, transpose_mul, hA₁.eq, hB₁.eq]
    ext i j; simp; ring
  have hMK_sum : M + K = A₁ * B₁ - μ₁ • 1 := by
    ext i j; simp only [M, K, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]; ring
  have hMK_orth : (M * K).trace + (K * M).trace = 0 := by
    have h1 : (M * K).trace = ((M * K)ᵀ).trace := (trace_transpose _).symm
    rw [transpose_mul, hM_symm.eq, hK_skew, Matrix.neg_mul, trace_neg] at h1
    linarith
  have hK_sq : matrixFrobNorm K ^ 2 = -(K * K).trace := by
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      RCLike.re_to_real, hK_skew, Matrix.neg_mul, trace_neg]
  have hsq_id : matrixFrobNorm (sdoCentralityMatrix X' S' μ₁) ^ 2 + matrixFrobNorm K ^ 2 =
      matrixFrobNorm M ^ 2 := by
    have hL : ((A₁ * B₁ - μ₁ • 1) * (A₁ * B₁ - μ₁ • 1)).trace =
        (A₁ * B₁ * (A₁ * B₁)).trace - 2 * μ₁ * (A₁ * B₁).trace +
          μ₁ ^ 2 * (1 : Matrix n n ℝ).trace := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul]; ring
    have hR : ((M + K) * (M + K)).trace = matrixFrobNorm M ^ 2 - matrixFrobNorm K ^ 2 := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
        ← matrixFrobNorm_sq_isSymm hM_symm, hK_sq]
      linarith
    rw [hMK_sum] at hR
    rw [matrixFrobNorm_sdoCentralityMatrix_sq hX' hS' μ₁, htr1, htr2, ← hL, hR]
    ring
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg M)).mp ?_
  linarith [sq_nonneg (matrixFrobNorm K)]

/-- Coercivity bound for the symmetric Lyapunov equation `(1 / 2) • (V * U + U * V) = R` when
`V.PosDef` and `matrixFrobNorm (V * V - μ • 1) ≤ γ * μ` with `γ < 1` and `0 < μ`. -/
theorem lyapunov_half_mul_frob_le {n : Type*} [Fintype n] [DecidableEq n]
    {V U R : Matrix n n ℝ} {γ μ : ℝ} (hV : V.PosDef) (hγ : γ < 1) (hμ : 0 < μ)
    (hVcent : matrixFrobNorm (V * V - μ • 1) ≤ γ * μ)
    (hlyap : (1 / 2 : ℝ) • (V * U + U * V) = R) :
    matrixFrobNorm U ^ 2 ≤ matrixFrobNorm R ^ 2 / ((1 - γ) * μ) := by
  obtain ⟨O, v, hv_pos, hV_eq⟩ := hV.exists_orthogonal_mul_diagonal_mul_transpose
  have hO_orth : (O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp O.property
  let Uhat : Matrix n n ℝ := (O : Matrix n n ℝ)ᵀ * U * (O : Matrix n n ℝ)
  let Rhat : Matrix n n ℝ := (O : Matrix n n ℝ)ᵀ * R * (O : Matrix n n ℝ)
  have hU_frob : matrixFrobNorm Uhat = matrixFrobNorm U := matrixFrobNorm_congr_orthogonal O U
  have hR_frob : matrixFrobNorm Rhat = matrixFrobNorm R := matrixFrobNorm_congr_orthogonal O R
  have hV_diag : (O : Matrix n n ℝ)ᵀ * V * (O : Matrix n n ℝ) = diagonal v := by
    calc (O : Matrix n n ℝ)ᵀ * V * (O : Matrix n n ℝ)
      _ = ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) * diagonal v *
            ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) := by
          rw [hV_eq]; simp only [Matrix.mul_assoc]
      _ = diagonal v := by rw [hO_orth, Matrix.one_mul, Matrix.mul_one]
  have hVV_diag : (O : Matrix n n ℝ)ᵀ * (V * V - μ • 1) * (O : Matrix n n ℝ) =
      diagonal (fun i ↦ v i ^ 2 - μ) := by
    have hV2 : (O : Matrix n n ℝ)ᵀ * (V * V) * (O : Matrix n n ℝ) =
        diagonal (fun i ↦ v i ^ 2) := by
      calc (O : Matrix n n ℝ)ᵀ * (V * V) * (O : Matrix n n ℝ)
        _ = ((O : Matrix n n ℝ)ᵀ * V * (O : Matrix n n ℝ)) *
              ((O : Matrix n n ℝ)ᵀ * V * (O : Matrix n n ℝ)) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (O : Matrix n n ℝ) (O : Matrix n n ℝ)ᵀ,
              (Matrix.mem_orthogonalGroup_iff _ _).mp O.property, Matrix.one_mul]
        _ = diagonal v * diagonal v := by rw [hV_diag]
        _ = diagonal (fun i ↦ v i ^ 2) := by
            rw [diagonal_mul_diagonal]; simp only [sq]
    rw [Matrix.mul_sub, Matrix.sub_mul, hV2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hO_orth]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hv_lb : ∀ i : n, (1 - γ) * μ ≤ v i ^ 2 := by
    intro i
    have hdiag_le : |v i ^ 2 - μ| ≤ γ * μ := by
      have hsq1 : |v i ^ 2 - μ| ^ 2 ≤ matrixFrobNorm (V * V - μ • 1) ^ 2 := by
        rw [← matrixFrobNorm_congr_orthogonal O (V * V - μ • 1), hVV_diag, matrixFrobNorm_sq]
        have h1 : (v i ^ 2 - μ) ^ 2 = ‖(diagonal (fun j ↦ v j ^ 2 - μ)) i i‖ ^ 2 := by
          simp [Real.norm_eq_abs]
        rw [sq_abs, h1]
        exact (Finset.single_le_sum (f := fun j ↦ ‖(diagonal (fun k ↦ v k ^ 2 - μ)) i j‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum
            (f := fun a ↦ ∑ b : n, ‖(diagonal (fun k ↦ v k ^ 2 - μ)) a b‖ ^ 2)
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Finset.mem_univ i))
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by
        have := (matrixFrobNorm_nonneg (V * V - μ • 1)).trans hVcent
        exact nonneg_of_mul_nonneg_left this hμ) hμ.le)).mp
        (hsq1.trans (pow_le_pow_left₀ (matrixFrobNorm_nonneg _) hVcent 2))
    linarith [(abs_le.mp hdiag_le).1]
  have h1γμ_pos : 0 < (1 - γ) * μ := mul_pos (sub_pos.mpr hγ) hμ
  have hsum_lb : ∀ i j : n, (1 - γ) * μ ≤ ((v i + v j) / 2) ^ 2 := by
    intro i j
    have hi : Real.sqrt ((1 - γ) * μ) ≤ v i :=
      Real.sqrt_le_iff.mpr ⟨(hv_pos i).le, hv_lb i⟩
    have hj : Real.sqrt ((1 - γ) * μ) ≤ v j :=
      Real.sqrt_le_iff.mpr ⟨(hv_pos j).le, hv_lb j⟩
    have havg : Real.sqrt ((1 - γ) * μ) ≤ (v i + v j) / 2 := by linarith
    calc (1 - γ) * μ
      _ = Real.sqrt ((1 - γ) * μ) ^ 2 := (Real.sq_sqrt h1γμ_pos.le).symm
      _ ≤ ((v i + v j) / 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) havg 2
  have hlyap_hat : Rhat = (1 / 2 : ℝ) • (diagonal v * Uhat + Uhat * diagonal v) := by
    have hO_comm : (O : Matrix n n ℝ) * (O : Matrix n n ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).mp O.property
    have h1 : (O : Matrix n n ℝ)ᵀ * (V * U) * (O : Matrix n n ℝ) = diagonal v * Uhat := by
      calc (O : Matrix n n ℝ)ᵀ * (V * U) * (O : Matrix n n ℝ)
        _ = ((O : Matrix n n ℝ)ᵀ * V * (O : Matrix n n ℝ)) *
              ((O : Matrix n n ℝ)ᵀ * U * (O : Matrix n n ℝ)) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (O : Matrix n n ℝ) (O : Matrix n n ℝ)ᵀ, hO_comm, Matrix.one_mul]
        _ = diagonal v * Uhat := by rw [hV_diag]
    have h2 : (O : Matrix n n ℝ)ᵀ * (U * V) * (O : Matrix n n ℝ) = Uhat * diagonal v := by
      calc (O : Matrix n n ℝ)ᵀ * (U * V) * (O : Matrix n n ℝ)
        _ = ((O : Matrix n n ℝ)ᵀ * U * (O : Matrix n n ℝ)) *
              ((O : Matrix n n ℝ)ᵀ * V * (O : Matrix n n ℝ)) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (O : Matrix n n ℝ) (O : Matrix n n ℝ)ᵀ, hO_comm, Matrix.one_mul]
        _ = Uhat * diagonal v := by rw [hV_diag]
    dsimp [Rhat]
    rw [← hlyap, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h1, h2]
  have hRhat_entry : ∀ i j : n, Rhat i j = ((v i + v j) / 2) * Uhat i j := by
    intro i j
    rw [hlyap_hat, Matrix.smul_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
    ring
  have hsum_sq : ((1 - γ) * μ) * matrixFrobNorm U ^ 2 ≤ matrixFrobNorm R ^ 2 := by
    rw [← hU_frob, ← hR_frob, matrixFrobNorm_sq, matrixFrobNorm_sq, Finset.mul_sum]
    simp only [Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hRhat_entry i j, mul_pow]
    exact mul_le_mul_of_nonneg_right (hsum_lb i j) (sq_nonneg _)
  exact (le_div_iff₀ h1γμ_pos).mpr (by linarith)

private lemma abs_dotProduct_mulVec_le_frob {ν : Type*} [Fintype ν]
    (E : Matrix ν ν ℝ) (w : ν → ℝ) :
    |w ⬝ᵥ (E *ᵥ w)| ≤ matrixFrobNorm E * (w ⬝ᵥ w) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ν × ν))
    (fun p ↦ |E p.1 p.2|) (fun p ↦ |w p.1 * w p.2|)
  have hlhs : |w ⬝ᵥ (E *ᵥ w)| ≤ ∑ p : ν × ν, |E p.1 p.2| * |w p.1 * w p.2| := by
    have hsum : w ⬝ᵥ (E *ᵥ w) = ∑ p : ν × ν, E p.1 p.2 * (w p.1 * w p.2) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    calc |∑ p : ν × ν, E p.1 p.2 * (w p.1 * w p.2)|
      _ ≤ ∑ p : ν × ν, |E p.1 p.2 * (w p.1 * w p.2)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : ν × ν, |E p.1 p.2| * |w p.1 * w p.2| :=
          Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
  have hE : Real.sqrt (∑ p : ν × ν, |E p.1 p.2| ^ 2) = matrixFrobNorm E := by
    rw [matrixFrobNorm_def, Fintype.sum_prod_type]
    simp [sq_abs]
  have hw : Real.sqrt (∑ p : ν × ν, |w p.1 * w p.2| ^ 2) = w ⬝ᵥ w := by
    have hsq : ∑ p : ν × ν, |w p.1 * w p.2| ^ 2 = (w ⬝ᵥ w) ^ 2 := by
      rw [Fintype.sum_prod_type, dotProduct, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq_abs]; ring
    have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    rw [hsq, Real.sqrt_sq hnn]
  calc |w ⬝ᵥ (E *ᵥ w)|
    _ ≤ ∑ p : ν × ν, |E p.1 p.2| * |w p.1 * w p.2| := hlhs
    _ ≤ Real.sqrt (∑ p : ν × ν, |E p.1 p.2| ^ 2) *
          Real.sqrt (∑ p : ν × ν, |w p.1 * w p.2| ^ 2) := hcs
    _ = matrixFrobNorm E * (w ⬝ᵥ w) := by rw [hE, hw]

/-- Positive-definiteness of a diagonally shifted symmetric perturbation `c • 1 + E` whenever
`matrixFrobNorm E < c`. -/
theorem posDef_smul_one_add_of_frob_lt {ν : Type*} [Fintype ν] [DecidableEq ν]
    {E : Matrix ν ν ℝ} {c : ℝ} (hE : E.IsSymm) (hlt : matrixFrobNorm E < c) :
    (c • (1 : Matrix ν ν ℝ) + E).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr ((isSymm_one.smul c).add hE)) fun w hw ↦ ?_
  have hww : 0 < w ⬝ᵥ w := by
    simpa [star_trivial, one_mulVec] using (PosDef.one (n := ν) (R := ℝ)).dotProduct_mulVec_pos hw
  have hbd := (abs_le.mp (abs_dotProduct_mulVec_le_frob E w)).1
  have heq : star w ⬝ᵥ ((c • (1 : Matrix ν ν ℝ) + E) *ᵥ w) =
      c * (w ⬝ᵥ w) + w ⬝ᵥ (E *ᵥ w) := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, star_trivial,
      smul_eq_mul]
  rw [heq]
  nlinarith

/-- Homotopy positive-definiteness criterion: if `V.PosDef`, `D₁.IsSymm`, and the symmetrized
product `(1 / 2) • ((V + t • D₁) * (V + t • D₂) + (V + t • D₂) * (V + t • D₁))` is positive
definite for every `t ∈ [0, 1]`, then `(V + D₁).PosDef`. -/
theorem homotopy_posDef_of_symm_mul_posDef {n : ℕ} [NeZero n]
    {V D₁ D₂ : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hD₁ : D₁.IsSymm)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 / 2 : ℝ) • ((V + t • D₁) * (V + t • D₂) + (V + t • D₂) * (V + t • D₁))).PosDef) :
    (V + D₁).PosDef := by
  let A_t : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ V + t • D₁
  let B_t : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ V + t • D₂
  have hVs : V.IsSymm := isHermitian_iff_isSymm.mp hV.isHermitian
  have hA_symm : ∀ t : ℝ, (A_t t).IsSymm := fun t ↦ hVs.add (hD₁.smul t)
  let f : ℝ → ℝ := fun t ↦ (hA_symm t).minEigenvalue
  have hf_lip : ∀ t t₀ : ℝ, |f t - f t₀| ≤ |t - t₀| * matrixFrobNorm D₁ := by
    have hhalf : ∀ a b : ℝ, f a - f b ≤ |a - b| * matrixFrobNorm D₁ := fun a b ↦ by
      obtain ⟨v, hv1, hveig⟩ := (hA_symm b).exists_unit_eigenvector_minEigenvalue
      have hle : f a ≤ v ⬝ᵥ (A_t a *ᵥ v) := by
        simpa [f, hv1] using (hA_symm a).minEigenvalue_mul_dotProduct_le v
      have hdiff : A_t a - A_t b = (a - b) • D₁ := by
        ext i j; simp only [A_t, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hdecomp : v ⬝ᵥ (A_t a *ᵥ v) = f b + v ⬝ᵥ (((a - b) • D₁) *ᵥ v) := by
        have h1 : A_t a *ᵥ v = A_t b *ᵥ v + (A_t a - A_t b) *ᵥ v := by
          rw [← add_mulVec, add_sub_cancel]
        rw [h1, dotProduct_add, hveig, dotProduct_smul, hv1, smul_eq_mul, mul_one, hdiff]
      have hbd := (abs_le.mp (abs_dotProduct_mulVec_le_frob ((a - b) • D₁) v)).2
      rw [hv1, mul_one, matrixFrobNorm_smul, Real.norm_eq_abs] at hbd
      linarith
    intro t t₀
    have h1 := hhalf t₀ t
    rw [abs_sub_comm] at h1
    exact abs_le.mpr ⟨by linarith, hhalf t t₀⟩
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    refine ⟨ε / (matrixFrobNorm D₁ + 1),
      div_pos hε (add_pos_of_nonneg_of_pos (matrixFrobNorm_nonneg D₁) zero_lt_one),
      fun t ht ↦ ?_⟩
    have hbd := hf_lip t t₀
    have hlt1 : matrixFrobNorm D₁ < matrixFrobNorm D₁ + 1 := lt_add_one _
    have hmul : |t - t₀| * matrixFrobNorm D₁ < ε := by
      calc |t - t₀| * matrixFrobNorm D₁
        _ ≤ |t - t₀| * (matrixFrobNorm D₁ + 1) := mul_le_mul_of_nonneg_left hlt1.le (abs_nonneg _)
        _ < (ε / (matrixFrobNorm D₁ + 1)) * (matrixFrobNorm D₁ + 1) :=
            mul_lt_mul_of_pos_right (by simpa [Real.dist_eq] using ht)
              (add_pos_of_nonneg_of_pos (matrixFrobNorm_nonneg D₁) zero_lt_one)
        _ = ε := div_mul_cancel₀ ε
              (add_pos_of_nonneg_of_pos (matrixFrobNorm_nonneg D₁) zero_lt_one).ne'
    exact hbd.trans_lt hmul
  have hf0 : 0 < f 0 := by
    have hA0 : A_t 0 = V := by simp [A_t]
    have hpos := hV.isSymm_minEigenvalue_pos
    simpa [f, hA0] using hpos
  by_contra hnot
  have hf1 : f 1 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    refine hnot (by
      have hpd : (A_t 1).PosDef := PosDef.of_dotProduct_mulVec_pos
        (isHermitian_iff_isSymm.mpr (hA_symm 1)) fun w hw ↦ by
          have hww : 0 < w ⬝ᵥ w := by
            simpa [star_trivial, one_mulVec] using
              (PosDef.one (n := Fin n) (R := ℝ)).dotProduct_mulVec_pos hw
          have hle := (hA_symm 1).minEigenvalue_mul_dotProduct_le w
          rw [star_trivial]; exact lt_of_lt_of_le (mul_pos hgt hww) hle
      simpa [A_t] using hpd)
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hf1, hf0.le⟩
  obtain ⟨t₀, ht₀, ht₀_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn hmem
  obtain ⟨w, hw1, hAw⟩ := (hA_symm t₀).exists_unit_eigenvector_minEigenvalue
  have hAw0 : A_t t₀ *ᵥ w = 0 := by
    rw [hAw, show (hA_symm t₀).minEigenvalue = 0 from ht₀_eq, zero_smul]
  have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  have hpos := (hM t₀ ht₀).dotProduct_mulVec_pos hw
  have hzero : star w ⬝ᵥ
      (((1 / 2 : ℝ) • (A_t t₀ * B_t t₀ + B_t t₀ * A_t t₀)) *ᵥ w) = 0 := by
    have ht1 : w ⬝ᵥ (A_t t₀ *ᵥ (B_t t₀ *ᵥ w)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, (hA_symm t₀).eq, hAw0, zero_dotProduct]
    have ht2 : w ⬝ᵥ (B_t t₀ *ᵥ (A_t t₀ *ᵥ w)) = 0 := by
      rw [hAw0, mulVec_zero, dotProduct_zero]
    rw [smul_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_smul,
      dotProduct_add, star_trivial, ht1, ht2, add_zero, smul_zero]
  linarith

end MatrixAnalysisHelpers

end Papers.arxiv_2312_11253
