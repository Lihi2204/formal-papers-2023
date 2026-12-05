module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Ramadan, Robert R. Bitmead, Ke
   Huang, "State estimation for control: an approach for output-feedback stochastic MPC",
   arXiv:2303.00873 (v1), https://arxiv.org/abs/2303.00873. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00873.LinearTrajectories
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Quadratic Candidacy Cost Reduction for Linear Systems

This module formalizes the quadratic stage cost and the exact reduction of the expected candidacy
cost $J_c(x'_0) = (x'_0)^T \mathcal{A}_1 x'_0 + (\hat{x}''_0)^T \mathcal{A}_2 x'_0 + C_1$ from
Section 5.1 and the Appendix of Ramadan, Bitmead, and Huang (`arXiv:2303.00873v1`).

## Main declarations

- `Papers.«arxiv-2303.00873».quadStageCost`, `Papers.«arxiv-2303.00873».quadCostMatrixA1`,
  `Papers.«arxiv-2303.00873».quadCostMatrixA2`, `Papers.«arxiv-2303.00873».errorCostOffset`:
  quadratic finite-horizon stage cost and quadratic cost matrices $\mathcal{A}_1, \mathcal{A}_2$.
- `Papers.«arxiv-2303.00873».quadCostMatrixA1_isSymm`,
  `Papers.«arxiv-2303.00873».quadCostMatrixA1_posSemidef`: symmetry and positive semidefiniteness
  of $\mathcal{A}_1$.
- `Papers.«arxiv-2303.00873».trajCost_mean_quadStageCost_eq`,
  `Papers.«arxiv-2303.00873».candidacyCost_quadStageCost_eq`: reduction of $J_c(x'_0)$ to
  $(x'_0)^T \mathcal{A}_1 x'_0 + (\hat{x}''_0)^T \mathcal{A}_2 x'_0$ up to an
  $x'_0$-independent offset.

## Source correspondence

- `SE4MPC.tex`, `\label{Section:LinearPolyhedron}`:
  - `\label{StateCandidacyMeasureLinear}`, `\label{StateCandidacyMeasureLinearTrace}`,
    `\label{PenaltyLinear}`: `quadStageCost`, `quadCostMatrixA1`, `quadCostMatrixA2`,
    `candidacyCost_quadStageCost_eq`.
- `SE4MPC.tex`, Appendix
  (`\label{StateCandidacyMeasureLinearTrace1}`–`\label{matrixA1}`): `errorCostOffset`,
  `trajCost_mean_quadStageCost_eq`, `candidacyCost_quadStageCost_eq`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2303_00873

section PrivateHelpers

private lemma symm_quad_add {n : Type*} [Fintype n] {S : Matrix n n ℝ} (hS : S.IsSymm)
    (a b : n → ℝ) :
    (a + b) ⬝ᵥ (S *ᵥ (a + b)) =
      a ⬝ᵥ (S *ᵥ a) + b ⬝ᵥ (S *ᵥ b) + 2 * (a ⬝ᵥ (S *ᵥ b)) :=
  hS.add_dotProduct_mulVec_add a b

private lemma quad_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) = x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma bilinear_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (A B : Matrix m n ℝ) (S : Matrix m m ℝ) (x y : n → ℝ) :
    2 * ((A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ y))) = x ⬝ᵥ (((2 : ℝ) • (Aᵀ * S * B)) *ᵥ y) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Aᵀ (S *ᵥ (B *ᵥ y)), Matrix.vecMul_transpose]

private lemma integrable_mulVec {Ω m nx : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Fintype m] [Fintype nx] (M : Matrix m nx ℝ) {v : Ω → nx → ℝ} (hv : Integrable v μ) :
    Integrable (fun ω ↦ M *ᵥ v ω) μ :=
  M.mulVecLin.toContinuousLinearMap.integrable_comp hv

private lemma integral_mulVec {Ω m nx : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Fintype m] [Fintype nx] (M : Matrix m nx ℝ) {v : Ω → nx → ℝ} (hv : Integrable v μ) :
    ∫ ω, M *ᵥ v ω ∂μ = M *ᵥ ∫ ω, v ω ∂μ :=
  M.mulVecLin.toContinuousLinearMap.integral_comp_comm hv

private noncomputable def dotProductCLM {nx : Type*} [Fintype nx] (c : nx → ℝ) :
    (nx → ℝ) →L[ℝ] ℝ :=
  ∑ i : nx, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : nx ↦ ℝ) i

private lemma dotProductCLM_apply {nx : Type*} [Fintype nx] (c x : nx → ℝ) :
    dotProductCLM c x = c ⬝ᵥ x := by
  simp [dotProductCLM, dotProduct]

private lemma integrable_dotProduct_const {Ω nx : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Fintype nx] (c : nx → ℝ) {v : Ω → nx → ℝ} (hv : Integrable v μ) :
    Integrable (fun ω ↦ c ⬝ᵥ v ω) μ := by
  simpa [dotProductCLM_apply] using (dotProductCLM c).integrable_comp hv

private lemma integral_dotProduct_const {Ω nx : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Fintype nx] (c : nx → ℝ) {v : Ω → nx → ℝ} (hv : Integrable v μ) :
    ∫ ω, c ⬝ᵥ v ω ∂μ = c ⬝ᵥ ∫ ω, v ω ∂μ := by
  simpa [dotProductCLM_apply] using (dotProductCLM c).integral_comp_comm hv

private lemma integral_symm_quad_add {Ω n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype n] {S : Matrix n n ℝ} (hS : S.IsSymm)
    (m : n → ℝ) {e : Ω → n → ℝ} (he_int : Integrable e μ) (he_mean : ∫ ω, e ω ∂μ = 0)
    (he_quad : Integrable (fun ω ↦ e ω ⬝ᵥ (S *ᵥ e ω)) μ) :
    ∫ ω, (m + e ω) ⬝ᵥ (S *ᵥ (m + e ω)) ∂μ =
      m ⬝ᵥ (S *ᵥ m) + ∫ ω, e ω ⬝ᵥ (S *ᵥ e ω) ∂μ := by
  have hcross_int : Integrable (fun ω ↦ 2 * ((S *ᵥ m) ⬝ᵥ e ω)) μ :=
    (integrable_dotProduct_const (S *ᵥ m) he_int).const_mul 2
  have hsum_int : Integrable (fun ω ↦ e ω ⬝ᵥ (S *ᵥ e ω) + 2 * ((S *ᵥ m) ⬝ᵥ e ω)) μ :=
    he_quad.add hcross_int
  have hrew : (fun ω ↦ (m + e ω) ⬝ᵥ (S *ᵥ (m + e ω))) =
      fun ω ↦ m ⬝ᵥ (S *ᵥ m) + (e ω ⬝ᵥ (S *ᵥ e ω) + 2 * ((S *ᵥ m) ⬝ᵥ e ω)) := by
    funext ω
    rw [symm_quad_add hS, hS.dotProduct_mulVec_comm (x := m) (y := e ω),
      dotProduct_comm (e ω) (S *ᵥ m)]
    ring
  rw [hrew, integral_add (integrable_const _) hsum_int,
    integral_add he_quad hcross_int, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_dotProduct_const (S *ᵥ m) he_int, he_mean,
    dotProduct_zero, mul_zero, add_zero]

end PrivateHelpers

/-! ### Quadratic cost reduction -/

section QuadStageCost

variable {nx nu : Type*} [Fintype nx] [Fintype nu]

/-- Finite-horizon quadratic stage cost: $x^T Q x + u^T R u$ for $k < N$, and terminal cost
$x^T Q_N x$ for $k \ge N$. -/
def quadStageCost (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ)
    (N k : ℕ) (x : nx → ℝ) (u : nu → ℝ) : ℝ :=
  if k < N then x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) else x ⬝ᵥ (QN *ᵥ x)

/-- Definitional piecewise formula for `quadStageCost`. -/
theorem quadStageCost_def (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ)
    (N k : ℕ) (x : nx → ℝ) (u : nu → ℝ) :
    quadStageCost Q R QN N k x u =
      if k < N then x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) else x ⬝ᵥ (QN *ᵥ x) := by
  simp [quadStageCost]

/-- Stage cost for $k < N$. -/
@[simp, grind =]
lemma quadStageCost_of_lt (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ)
    (N : ℕ) (x : nx → ℝ) (u : nu → ℝ) {k : ℕ} (hk : k < N) :
    quadStageCost Q R QN N k x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := by
  simp [quadStageCost, hk]

/-- Terminal stage cost for $k \ge N$. -/
@[simp, grind =]
lemma quadStageCost_of_le (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ)
    (N : ℕ) (x : nx → ℝ) (u : nu → ℝ) {k : ℕ} (hk : N ≤ k) :
    quadStageCost Q R QN N k x u = x ⬝ᵥ (QN *ᵥ x) := by
  simp [quadStageCost, not_lt_of_ge hk]

/-- Expansion of `trajCost N (quadStageCost Q R QN N)` into running and terminal quadratic
forms. -/
theorem trajCost_quadStageCost (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ)
    (N : ℕ) (x : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) :
    trajCost N (quadStageCost Q R QN N) x u =
      (∑ k ∈ Finset.range N, (x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k))) +
        x N ⬝ᵥ (QN *ᵥ x N) := by
  rw [trajCost_def, Finset.sum_range_succ, quadStageCost_of_le Q R QN N _ _ le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact quadStageCost_of_lt Q R QN N _ _ (Finset.mem_range.mp hk)

end QuadStageCost

section QuadraticCostReduction

variable {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]

/-- Quadratic weighting matrix
$\mathcal{A}_1 = \sum_{k=0}^{N-1} (\Psi_{k-1}^T Q \Psi_{k-1} + (F_K^k)^T K^T R K F_K^k) +
\Psi_{N-1}^T Q_N \Psi_{N-1}$. -/
def quadCostMatrixA1 (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ) (N : ℕ) : Matrix nx nx ℝ :=
  (∑ k ∈ Finset.range N,
      ((psiMatrix F G K k)ᵀ * Q * psiMatrix F G K k +
        ((closedLoopMatrix F G K) ^ k)ᵀ * Kᵀ * R * K * (closedLoopMatrix F G K) ^ k)) +
    (psiMatrix F G K N)ᵀ * QN * psiMatrix F G K N

/-- Definitional formula for `quadCostMatrixA1`. -/
theorem quadCostMatrixA1_def (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ) (N : ℕ) :
    quadCostMatrixA1 F G K Q R QN N =
      (∑ k ∈ Finset.range N,
          ((psiMatrix F G K k)ᵀ * Q * psiMatrix F G K k +
            ((closedLoopMatrix F G K) ^ k)ᵀ * Kᵀ * R * K * (closedLoopMatrix F G K) ^ k)) +
        (psiMatrix F G K N)ᵀ * QN * psiMatrix F G K N := by
  simp [quadCostMatrixA1]

/-- Entrywise evaluation of `quadCostMatrixA1`. -/
@[simp, grind =]
lemma quadCostMatrixA1_apply (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ) (N : ℕ) (i j : nx) :
    quadCostMatrixA1 F G K Q R QN N i j =
      ((∑ k ∈ Finset.range N,
          ((psiMatrix F G K k)ᵀ * Q * psiMatrix F G K k +
            ((closedLoopMatrix F G K) ^ k)ᵀ * Kᵀ * R * K * (closedLoopMatrix F G K) ^ k)) +
        (psiMatrix F G K N)ᵀ * QN * psiMatrix F G K N) i j := by
  simp [quadCostMatrixA1]

/-- Symmetry of $\mathcal{A}_1$ when $Q, R, Q_N$ are symmetric. -/
theorem quadCostMatrixA1_isSymm (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {QN : Matrix nx nx ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm) (N : ℕ) :
    (quadCostMatrixA1 F G K Q R QN N).IsSymm := by
  rw [quadCostMatrixA1_def]
  refine Matrix.IsSymm.add ?_ ?_
  · refine Finset.sum_induction _ (fun M : Matrix nx nx ℝ ↦ M.IsSymm)
      (fun _ _ ha hb ↦ ha.add hb) (by simp only [Matrix.IsSymm, Matrix.transpose_zero])
      fun k _ ↦ Matrix.IsSymm.add ?_ ?_
    · change (_ * Q * _)ᵀ = _; simp [Matrix.transpose_mul, hQ.eq, Matrix.mul_assoc]
    · change (_ * Kᵀ * R * K * _)ᵀ = _
      simp [Matrix.transpose_mul, hR.eq, Matrix.mul_assoc]
  · change (_ * QN * _)ᵀ = _; simp [Matrix.transpose_mul, hQN.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of $\mathcal{A}_1$ when $Q, R, Q_N \succeq 0$. -/
theorem quadCostMatrixA1_posSemidef (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {QN : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hQN : QN.PosSemidef) (N : ℕ) :
    (quadCostMatrixA1 F G K Q R QN N).PosSemidef := by
  rw [quadCostMatrixA1_def]
  refine Matrix.PosSemidef.add (Matrix.posSemidef_sum _ fun k _ ↦ Matrix.PosSemidef.add ?_ ?_) ?_
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.conjTranspose_mul_mul_same (psiMatrix F G K k)
  · have hmul :
        ((closedLoopMatrix F G K) ^ k)ᵀ * Kᵀ * R * K * (closedLoopMatrix F G K) ^ k =
          (K * (closedLoopMatrix F G K) ^ k)ᴴ * R * (K * (closedLoopMatrix F G K) ^ k) := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul]
    exact hR.conjTranspose_mul_mul_same (K * (closedLoopMatrix F G K) ^ k)
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQN.conjTranspose_mul_mul_same (psiMatrix F G K N)

/-- Cross-term weighting matrix
$\mathcal{A}_2 = \sum_{k=0}^{N-1} 2 (F^k)^T Q \Psi_{k-1} + 2 (F^N)^T Q_N \Psi_{N-1}$. -/
def quadCostMatrixA2 (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (Q : Matrix nx nx ℝ) (QN : Matrix nx nx ℝ) (N : ℕ) : Matrix nx nx ℝ :=
  (∑ k ∈ Finset.range N, (2 : ℝ) • ((F ^ k)ᵀ * Q * psiMatrix F G K k)) +
    (2 : ℝ) • ((F ^ N)ᵀ * QN * psiMatrix F G K N)

/-- Definitional formula for `quadCostMatrixA2`. -/
theorem quadCostMatrixA2_def (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (Q : Matrix nx nx ℝ) (QN : Matrix nx nx ℝ) (N : ℕ) :
    quadCostMatrixA2 F G K Q QN N =
      (∑ k ∈ Finset.range N, (2 : ℝ) • ((F ^ k)ᵀ * Q * psiMatrix F G K k)) +
        (2 : ℝ) • ((F ^ N)ᵀ * QN * psiMatrix F G K N) := by
  simp [quadCostMatrixA2]

/-- Entrywise evaluation of `quadCostMatrixA2`. -/
@[simp, grind =]
lemma quadCostMatrixA2_apply (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (Q : Matrix nx nx ℝ) (QN : Matrix nx nx ℝ) (N : ℕ) (i j : nx) :
    quadCostMatrixA2 F G K Q QN N i j =
      ((∑ k ∈ Finset.range N, (2 : ℝ) • ((F ^ k)ᵀ * Q * psiMatrix F G K k)) +
        (2 : ℝ) • ((F ^ N)ᵀ * QN * psiMatrix F G K N)) i j := by
  simp [quadCostMatrixA2]

/-- **Deterministic mean-trajectory quadratic cost identity**:
$J(\hat{x}'', K \hat{x}') = (x'_0)^T \mathcal{A}_1 x'_0 + (\hat{x}''_0)^T \mathcal{A}_2 x'_0 +
\sum_{k=0}^{N-1} (\hat{x}''_0)^T (F^k)^T Q F^k \hat{x}''_0 +
(\hat{x}''_0)^T (F^N)^T Q_N F^N \hat{x}''_0$. -/
theorem trajCost_mean_quadStageCost_eq (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) {Q : Matrix nx nx ℝ} (R : Matrix nu nu ℝ) {QN : Matrix nx nx ℝ}
    (hQ : Q.IsSymm) (hQN : QN.IsSymm) (N : ℕ) (xHat₀ x₀' : nx → ℝ) :
    trajCost N (quadStageCost Q R QN N)
        (meanOpenLoopState F G K xHat₀ x₀')
        (fun k ↦ K *ᵥ meanClosedLoopState F G K x₀' k) =
      x₀' ⬝ᵥ (quadCostMatrixA1 F G K Q R QN N *ᵥ x₀') +
        xHat₀ ⬝ᵥ (quadCostMatrixA2 F G K Q QN N *ᵥ x₀') +
        ((∑ k ∈ Finset.range N, xHat₀ ⬝ᵥ (((F ^ k)ᵀ * Q * F ^ k) *ᵥ xHat₀)) +
          xHat₀ ⬝ᵥ (((F ^ N)ᵀ * QN * F ^ N) *ᵥ xHat₀)) := by
  have hterm : ∀ (S : Matrix nx nx ℝ), S.IsSymm → ∀ k : ℕ,
      (meanOpenLoopState F G K xHat₀ x₀' k) ⬝ᵥ (S *ᵥ meanOpenLoopState F G K xHat₀ x₀' k) =
        xHat₀ ⬝ᵥ (((F ^ k)ᵀ * S * F ^ k) *ᵥ xHat₀) +
          x₀' ⬝ᵥ (((psiMatrix F G K k)ᵀ * S * psiMatrix F G K k) *ᵥ x₀') +
          xHat₀ ⬝ᵥ (((2 : ℝ) • ((F ^ k)ᵀ * S * psiMatrix F G K k)) *ᵥ x₀') := by
    intro S hS k
    rw [meanOpenLoopState_def, symm_quad_add hS, quad_mulVec (F ^ k) S xHat₀,
      quad_mulVec (psiMatrix F G K k) S x₀', bilinear_mulVec (F ^ k) (psiMatrix F G K k) S]
  have hctrl : ∀ k : ℕ,
      (K *ᵥ meanClosedLoopState F G K x₀' k) ⬝ᵥ (R *ᵥ (K *ᵥ meanClosedLoopState F G K x₀' k)) =
        x₀' ⬝ᵥ ((((closedLoopMatrix F G K) ^ k)ᵀ * Kᵀ * R * K *
          (closedLoopMatrix F G K) ^ k) *ᵥ x₀') := by
    intro k
    rw [meanClosedLoopState_def, Matrix.mulVec_mulVec,
      quad_mulVec (K * (closedLoopMatrix F G K) ^ k) R x₀', Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [trajCost_quadStageCost, quadCostMatrixA1_def, quadCostMatrixA2_def,
    Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
  simp only [hterm Q hQ, hterm QN hQN, hctrl, Matrix.add_mulVec, dotProduct_add,
    Finset.sum_add_distrib]
  ring

/-- The $x'_0$-independent additive constant in the expected quadratic candidacy cost
decomposition, combining the $\hat{x}''_0$ baseline cost and the expected quadratic error cost. -/
noncomputable def errorCostOffset {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ) (N : ℕ)
    (xHat₀ : nx → ℝ) (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N, xHat₀ ⬝ᵥ (((F ^ k)ᵀ * Q * F ^ k) *ᵥ xHat₀)) +
    xHat₀ ⬝ᵥ (((F ^ N)ᵀ * QN * F ^ N) *ᵥ xHat₀) +
    ∫ ω, trajCost N (quadStageCost Q R QN N)
      (errOpenLoopState F G K xHat₀ 0 (x₀'' ω) (w' ω) (w'' ω))
      (fun k ↦ K *ᵥ errClosedLoopState F G K 0 (w' ω) k) ∂μ

/-- Definitional formula for `errorCostOffset`. -/
theorem errorCostOffset_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ) (N : ℕ)
    (xHat₀ : nx → ℝ) (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ) :
    errorCostOffset μ F G K Q R QN N xHat₀ x₀'' w' w'' =
      (∑ k ∈ Finset.range N, xHat₀ ⬝ᵥ (((F ^ k)ᵀ * Q * F ^ k) *ᵥ xHat₀)) +
        xHat₀ ⬝ᵥ (((F ^ N)ᵀ * QN * F ^ N) *ᵥ xHat₀) +
        ∫ ω, trajCost N (quadStageCost Q R QN N)
          (errOpenLoopState F G K xHat₀ 0 (x₀'' ω) (w' ω) (w'' ω))
          (fun k ↦ K *ᵥ errClosedLoopState F G K 0 (w' ω) k) ∂μ := by
  simp [errorCostOffset]

/-- **Expected quadratic candidacy cost reduction**:
$J_c(x'_0) = (x'_0)^T \mathcal{A}_1 x'_0 + (\hat{x}''_0)^T \mathcal{A}_2 x'_0 + C_1$,
where $C_1 = \text{errorCostOffset}$ is independent of $x'_0$. -/
theorem candidacyCost_quadStageCost_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {QN : Matrix nx nx ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm) (N : ℕ)
    (xHat₀ : nx → ℝ) (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw''_int : ∀ t, Integrable (fun ω ↦ w'' ω t) μ)
    (hx₀''_mean : ∫ ω, x₀'' ω ∂μ = xHat₀)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0)
    (hw''_mean : ∀ t, ∫ ω, w'' ω t ∂μ = 0)
    (hxErr_quad_int : ∀ k ≤ N,
      Integrable (fun ω ↦
        errOpenLoopState F G K xHat₀ 0 (x₀'' ω) (w' ω) (w'' ω) k ⬝ᵥ
          ((if k < N then Q else QN) *ᵥ
            errOpenLoopState F G K xHat₀ 0 (x₀'' ω) (w' ω) (w'' ω) k)) μ)
    (huErr_quad_int : ∀ k < N,
      Integrable (fun ω ↦
        (K *ᵥ errClosedLoopState F G K 0 (w' ω) k) ⬝ᵥ
          (R *ᵥ (K *ᵥ errClosedLoopState F G K 0 (w' ω) k))) μ)
    (x₀' : nx → ℝ) :
    candidacyCost μ N (quadStageCost Q R QN N) (linearDynamics F G) (fun x ↦ K *ᵥ x)
        x₀'' w' w'' x₀' =
      x₀' ⬝ᵥ (quadCostMatrixA1 F G K Q R QN N *ᵥ x₀') +
        xHat₀ ⬝ᵥ (quadCostMatrixA2 F G K Q QN N *ᵥ x₀') +
        errorCostOffset μ F G K Q R QN N xHat₀ x₀'' w' w'' := by
  let eX : Ω → ℕ → nx → ℝ := fun ω k ↦ errOpenLoopState F G K xHat₀ 0 (x₀'' ω) (w' ω) (w'' ω) k
  let eU : Ω → ℕ → nu → ℝ := fun ω k ↦ K *ᵥ errClosedLoopState F G K 0 (w' ω) k
  let mX : ℕ → nx → ℝ := meanOpenLoopState F G K xHat₀ x₀'
  let mU : ℕ → nu → ℝ := fun k ↦ K *ᵥ meanClosedLoopState F G K x₀' k
  have heX_int : ∀ k, Integrable (fun ω ↦ eX ω k) μ := fun k ↦
    integrable_errOpenLoopState μ F G K xHat₀ 0 hx₀''_int hw'_int hw''_int k
  have heX_mean : ∀ k, ∫ ω, eX ω k ∂μ = 0 := fun k ↦
    integral_errOpenLoopState_eq_zero μ F G K xHat₀ 0 x₀'' w' w''
      hx₀''_int hw'_int hw''_int hx₀''_mean hw'_mean hw''_mean k
  have heU_int : ∀ k, Integrable (fun ω ↦ eU ω k) μ := fun k ↦
    integrable_mulVec K (integrable_errClosedLoopState μ F G K 0 hw'_int k)
  have heU_mean : ∀ k, ∫ ω, eU ω k ∂μ = 0 := by
    intro k
    rw [integral_mulVec K (integrable_errClosedLoopState μ F G K 0 hw'_int k),
      integral_errClosedLoopState_eq_zero μ F G K 0 w' hw'_int hw'_mean k, Matrix.mulVec_zero]
  have hstate_decomp : ∀ ω k,
      openLoopState (linearDynamics F G)
          (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
          (x₀'' ω) (w'' ω) k = mX k + eX ω k := by
    intro ω k
    rw [openLoopState_eq_mean_add_err F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k,
      errOpenLoopState_congr_x₀ F G K xHat₀ x₀' 0 (x₀'' ω) (w' ω) (w'' ω) k]
  have hctrl_decomp : ∀ ω k,
      K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k =
        mU k + eU ω k := by
    intro ω k
    rw [closedLoopState_eq_mean_add_err F G K x₀' (w' ω) k, Matrix.mulVec_add,
      errClosedLoopState_congr_x₀ F G K x₀' 0 (w' ω) k]
  have hstage_int : ∀ k ∈ Finset.range (N + 1),
      Integrable (fun ω ↦ quadStageCost Q R QN N k (mX k + eX ω k) (mU k + eU ω k)) μ := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hlt : k < N
    · have hrew : (fun ω ↦ quadStageCost Q R QN N k (mX k + eX ω k) (mU k + eU ω k)) =
          fun ω ↦
            (mX k ⬝ᵥ (Q *ᵥ mX k) + (eX ω k ⬝ᵥ (Q *ᵥ eX ω k) + 2 * ((Q *ᵥ mX k) ⬝ᵥ eX ω k))) +
              (mU k ⬝ᵥ (R *ᵥ mU k) + (eU ω k ⬝ᵥ (R *ᵥ eU ω k) + 2 * ((R *ᵥ mU k) ⬝ᵥ eU ω k))) := by
        funext ω
        rw [quadStageCost_of_lt Q R QN N _ _ hlt, symm_quad_add hQ, symm_quad_add hR,
          hQ.dotProduct_mulVec_comm (x := mX k) (y := eX ω k),
          dotProduct_comm (eX ω k) (Q *ᵥ mX k),
          hR.dotProduct_mulVec_comm (x := mU k) (y := eU ω k),
          dotProduct_comm (eU ω k) (R *ᵥ mU k)]
        ring
      have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (Q *ᵥ eX ω k)) μ := by
        simpa [hlt] using hxErr_quad_int k hkN
      rw [hrew]
      exact ((integrable_const _).add (hqX.add
        ((integrable_dotProduct_const (Q *ᵥ mX k) (heX_int k)).const_mul 2))).add
        ((integrable_const _).add ((huErr_quad_int k hlt).add
          ((integrable_dotProduct_const (R *ᵥ mU k) (heU_int k)).const_mul 2)))
    · have hrew : (fun ω ↦ quadStageCost Q R QN N k (mX k + eX ω k) (mU k + eU ω k)) =
          fun ω ↦
            mX k ⬝ᵥ (QN *ᵥ mX k) +
              (eX ω k ⬝ᵥ (QN *ᵥ eX ω k) + 2 * ((QN *ᵥ mX k) ⬝ᵥ eX ω k)) := by
        funext ω
        rw [quadStageCost_of_le Q R QN N _ _ (le_of_not_gt hlt), symm_quad_add hQN,
          hQN.dotProduct_mulVec_comm (x := mX k) (y := eX ω k),
          dotProduct_comm (eX ω k) (QN *ᵥ mX k)]
        ring
      have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (QN *ᵥ eX ω k)) μ := by
        simpa [hlt] using hxErr_quad_int k hkN
      rw [hrew]
      exact (integrable_const _).add (hqX.add
        ((integrable_dotProduct_const (QN *ᵥ mX k) (heX_int k)).const_mul 2))
  have hstage_eq : ∀ k ∈ Finset.range (N + 1),
      (∫ ω, quadStageCost Q R QN N k (mX k + eX ω k) (mU k + eU ω k) ∂μ) =
        quadStageCost Q R QN N k (mX k) (mU k) +
          ∫ ω, quadStageCost Q R QN N k (eX ω k) (eU ω k) ∂μ := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hlt : k < N
    · have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (Q *ᵥ eX ω k)) μ := by
        simpa [hlt] using hxErr_quad_int k hkN
      have h1 : Integrable (fun ω ↦ (mX k + eX ω k) ⬝ᵥ (Q *ᵥ (mX k + eX ω k))) μ := by
        have hrew : (fun ω ↦ (mX k + eX ω k) ⬝ᵥ (Q *ᵥ (mX k + eX ω k))) =
            fun ω ↦
              mX k ⬝ᵥ (Q *ᵥ mX k) + (eX ω k ⬝ᵥ (Q *ᵥ eX ω k) + 2 * ((Q *ᵥ mX k) ⬝ᵥ eX ω k)) := by
          funext ω
          rw [symm_quad_add hQ, hQ.dotProduct_mulVec_comm (x := mX k) (y := eX ω k),
            dotProduct_comm (eX ω k) (Q *ᵥ mX k)]
          ring
        rw [hrew]
        exact (integrable_const _).add (hqX.add
          ((integrable_dotProduct_const (Q *ᵥ mX k) (heX_int k)).const_mul 2))
      have h2 : Integrable (fun ω ↦ (mU k + eU ω k) ⬝ᵥ (R *ᵥ (mU k + eU ω k))) μ := by
        have hrew : (fun ω ↦ (mU k + eU ω k) ⬝ᵥ (R *ᵥ (mU k + eU ω k))) =
            fun ω ↦
              mU k ⬝ᵥ (R *ᵥ mU k) + (eU ω k ⬝ᵥ (R *ᵥ eU ω k) + 2 * ((R *ᵥ mU k) ⬝ᵥ eU ω k)) := by
          funext ω
          rw [symm_quad_add hR, hR.dotProduct_mulVec_comm (x := mU k) (y := eU ω k),
            dotProduct_comm (eU ω k) (R *ᵥ mU k)]
          ring
        rw [hrew]
        exact (integrable_const _).add ((huErr_quad_int k hlt).add
          ((integrable_dotProduct_const (R *ᵥ mU k) (heU_int k)).const_mul 2))
      simp only [quadStageCost_of_lt Q R QN N _ _ hlt]
      rw [integral_add h1 h2, integral_add hqX (huErr_quad_int k hlt),
        integral_symm_quad_add hQ (mX k) (heX_int k) (heX_mean k) hqX,
        integral_symm_quad_add hR (mU k) (heU_int k) (heU_mean k) (huErr_quad_int k hlt)]
      ring
    · have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (QN *ᵥ eX ω k)) μ := by
        simpa [hlt] using hxErr_quad_int k hkN
      simp only [quadStageCost_of_le Q R QN N _ _ (le_of_not_gt hlt)]
      exact integral_symm_quad_add hQN (mX k) (heX_int k) (heX_mean k) hqX
  have herr_stage_int : ∀ k ∈ Finset.range (N + 1),
      Integrable (fun ω ↦ quadStageCost Q R QN N k (eX ω k) (eU ω k)) μ := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hlt : k < N
    · have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (Q *ᵥ eX ω k)) μ := by
        simpa [hlt] using hxErr_quad_int k hkN
      simp only [quadStageCost_of_lt Q R QN N _ _ hlt]
      exact hqX.add (huErr_quad_int k hlt)
    · have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (QN *ᵥ eX ω k)) μ := by
        simpa [hlt] using hxErr_quad_int k hkN
      simp only [quadStageCost_of_le Q R QN N _ _ (le_of_not_gt hlt)]
      exact hqX
  rw [candidacyCost_def]
  have hcand_rew :
      (fun ω ↦ trajCost N (quadStageCost Q R QN N)
        (openLoopState (linearDynamics F G)
          (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
          (x₀'' ω) (w'' ω))
        (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)) =
      fun ω ↦
        ∑ k ∈ Finset.range (N + 1), quadStageCost Q R QN N k (mX k + eX ω k) (mU k + eU ω k) := by
    funext ω
    rw [trajCost_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hstate_decomp ω k, hctrl_decomp ω k]
  rw [hcand_rew, integral_finsetSum _ hstage_int,
    Finset.sum_congr rfl hstage_eq, Finset.sum_add_distrib, ← trajCost_def,
    ← integral_finsetSum _ herr_stage_int]
  have herr_sum_eq :
      (∫ ω, ∑ k ∈ Finset.range (N + 1), quadStageCost Q R QN N k (eX ω k) (eU ω k) ∂μ) =
        ∫ ω, trajCost N (quadStageCost Q R QN N) (eX ω) (eU ω) ∂μ := by
    congr 1; funext ω; rw [trajCost_def]
  rw [herr_sum_eq, trajCost_mean_quadStageCost_eq F G K R hQ hQN N xHat₀ x₀', errorCostOffset_def]
  dsimp only [eX, eU]
  ring

end QuadraticCostReduction

end Papers.arxiv_2303_00873
