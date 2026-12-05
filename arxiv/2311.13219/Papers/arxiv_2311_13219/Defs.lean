module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

/-!
# PhaseLift Carriers, Tangent Projections, ROBC, and Observation Model

Foundational definitions, algebraic identities, orthogonal tangent-space projections, the mixed-norm
`\ell_1/\ell_2` restricted isometry property, and the `s`-robust outlier bound condition (`s`-ROBC)
for Robust-PhaseLift with adversarial sparse outliers and `\ell_1`-bounded dense noise.

## Main declarations

* **Carriers & norms**: `vecL1`, `vecL1On`, `vecNorm`, `frobeniusNorm`, `dotProduct_self_eq_sum_sq`,
  `dotProduct_self_nonneg`, `vecOuter`, `rankOneLift`, `symOuter`, `matInner`, `spectralNorm`,
  `spectralNorm_projTangent_le`, `spectralNorm_projTangentPerp_le`,
  `frobeniusNorm_le_sqrt_rank_mul_spectralNorm`.
* **Tangent geometry**: `Papers.arxiv_2311_13219.bilinearCone`,
  `Papers.arxiv_2311_13219.tangentSpace`, `Papers.arxiv_2311_13219.tangentSubmodule`,
  `Papers.arxiv_2311_13219.projTangent`, `Papers.arxiv_2311_13219.projTangentPerp`,
  `Papers.arxiv_2311_13219.quadForm_ge_of_spectralNorm_projTangentPerp_sub_le`.
* **Measurements & observation model**: `Papers.arxiv_2311_13219.measureOp`,
  `Papers.arxiv_2311_13219.measureOpOn`, `Papers.arxiv_2311_13219.measureL1`,
  `Papers.arxiv_2311_13219.measureL1On`, `Papers.arxiv_2311_13219.measureAdjoint`,
  `Papers.arxiv_2311_13219.measureAdjointOn`,
  `Papers.arxiv_2311_13219.IsRobustPhaseLiftMinimizer`,
  `Papers.arxiv_2311_13219.IsRobustPhaseLiftSuboptimal`.
* **RIP & `s`-ROBC**: `Papers.arxiv_2311_13219.HasL1L2RIP`,
  `Papers.arxiv_2311_13219.HasUpperNuclearRIP`,
  `Papers.arxiv_2311_13219.HasPSDUpperNuclearRIP`, `Papers.arxiv_2311_13219.HasROBCOn`,
  `Papers.arxiv_2311_13219.HasROBC`, `Papers.arxiv_2311_13219.HasTangentROBC`.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Sections 1–4.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Matrix Finset
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2311_13219

/-! ### 1. Vector Norms, Rank-1 / Rank-2 Symmetric Lifts, Matrix Inner Product, and Spectral Norm -/

variable {n m : ℕ}

/-- The `\ell_1` norm `‖v‖₁ = ∑ᵢ |vᵢ|` of a vector `v : Fin m → ℝ`. -/
def vecL1 (v : Fin m → ℝ) : ℝ := ∑ i : Fin m, |v i|
theorem vecL1_def (v : Fin m → ℝ) : vecL1 v = ∑ i : Fin m, |v i| := by rfl

/-- The restricted `\ell_1` norm `∑_{i ∈ S} |vᵢ|` of `v : Fin m → ℝ` on `S : Finset (Fin m)`. -/
def vecL1On (S : Finset (Fin m)) (v : Fin m → ℝ) : ℝ := ∑ i ∈ S, |v i|
theorem vecL1On_def (S : Finset (Fin m)) (v : Fin m → ℝ) : vecL1On S v = ∑ i ∈ S, |v i| := by rfl
theorem vecL1On_nonneg (S : Finset (Fin m)) (v : Fin m → ℝ) : 0 ≤ vecL1On S v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem vecL1_nonneg (v : Fin m → ℝ) : 0 ≤ vecL1 v := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp, grind =] theorem vecL1_neg (v : Fin m → ℝ) : vecL1 (-v) = vecL1 v := by simp [vecL1]
@[simp, grind =] theorem vecL1On_neg (S : Finset (Fin m)) (v : Fin m → ℝ) :
    vecL1On S (-v) = vecL1On S v := by simp [vecL1On]
theorem vecL1On_add_compl (S : Finset (Fin m)) (v : Fin m → ℝ) :
    vecL1On S v + vecL1On Sᶜ v = vecL1 v := by
  simp only [vecL1On, vecL1, Finset.sum_add_sum_compl]
theorem vecL1On_le_vecL1 (S : Finset (Fin m)) (v : Fin m → ℝ) : vecL1On S v ≤ vecL1 v := by
  rw [← vecL1On_add_compl S v]; linarith [vecL1On_nonneg Sᶜ v]
theorem vecL1On_add_le (S : Finset (Fin m)) (u v : Fin m → ℝ) :
    vecL1On S (u + v) ≤ vecL1On S u + vecL1On S v := by
  simp only [vecL1On, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)
theorem vecL1_add_le (u v : Fin m → ℝ) : vecL1 (u + v) ≤ vecL1 u + vecL1 v :=
  vecL1On_add_le Finset.univ u v
theorem vecL1On_sub_ge (S : Finset (Fin m)) (u v : Fin m → ℝ) :
    vecL1On S u - vecL1On S v ≤ vecL1On S (u - v) := by
  have h := vecL1On_add_le S (u - v) v; rw [sub_add_cancel] at h; linarith

/-- The Euclidean `\ell_2` norm `‖x‖₂ = √(x ⬝ᵥ x)` of a vector `x : Fin n → ℝ`. -/
def vecNorm (x : Fin n → ℝ) : ℝ := Real.sqrt (dotProduct x x)
theorem vecNorm_def (x : Fin n → ℝ) : vecNorm x = Real.sqrt (dotProduct x x) := by rfl
theorem dotProduct_self_eq_sum_sq (x : Fin n → ℝ) :
    dotProduct x x = ∑ i : Fin n, (x i) ^ 2 := by simp [dotProduct, sq]
theorem dotProduct_self_nonneg (x : Fin n → ℝ) : 0 ≤ dotProduct x x := by
  rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp, grind =] theorem vecNorm_sq (x : Fin n → ℝ) : (vecNorm x) ^ 2 = dotProduct x x :=
  Real.sq_sqrt (dotProduct_self_nonneg x)

/-- The Frobenius norm `‖X‖_F = √(∑ᵢ ∑ⱼ Xᵢⱼ²)` of a real matrix `X : Matrix (Fin r) (Fin c) ℝ`. -/
def frobeniusNorm {r c : ℕ} (X : Matrix (Fin r) (Fin c) ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in ‖X‖
theorem frobeniusNorm_def {r c : ℕ} (X : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNorm X = open scoped Matrix.Norms.Frobenius in ‖X‖ := by rfl
theorem frobeniusNorm_nonneg {r c : ℕ} (X : Matrix (Fin r) (Fin c) ℝ) : 0 ≤ frobeniusNorm X := by
  open scoped Matrix.Norms.Frobenius in exact norm_nonneg X
theorem frobeniusNorm_sq {r c : ℕ} (X : Matrix (Fin r) (Fin c) ℝ) :
    (frobeniusNorm X) ^ 2 = ∑ i : Fin r, ∑ j : Fin c, (X i j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (X i j)).symm
@[simp, grind =] theorem frobeniusNorm_zero {r c : ℕ} :
    frobeniusNorm (0 : Matrix (Fin r) (Fin c) ℝ) = 0 := by
  open scoped Matrix.Norms.Frobenius in exact norm_zero
theorem frobeniusNorm_eq_zero_iff {r c : ℕ} {X : Matrix (Fin r) (Fin c) ℝ} :
    frobeniusNorm X = 0 ↔ X = 0 := by
  open scoped Matrix.Norms.Frobenius in exact norm_eq_zero
theorem frobeniusNorm_add_le {r c : ℕ} (X Y : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNorm (X + Y) ≤ frobeniusNorm X + frobeniusNorm Y := by
  open scoped Matrix.Norms.Frobenius in exact norm_add_le X Y
theorem frobeniusNorm_sub_le {r c : ℕ} (X Y : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNorm (X - Y) ≤ frobeniusNorm X + frobeniusNorm Y := by
  open scoped Matrix.Norms.Frobenius in exact norm_sub_le X Y
@[simp, grind =] theorem frobeniusNorm_neg {r c : ℕ} (X : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNorm (-X) = frobeniusNorm X := by
  open scoped Matrix.Norms.Frobenius in exact norm_neg X
@[simp, grind =] theorem frobeniusNorm_smul {r c : ℕ} (α : ℝ) (X : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNorm (α • X) = |α| * frobeniusNorm X := by
  open scoped Matrix.Norms.Frobenius in exact norm_smul α X

/-- The outer product `x yᵀ : Matrix (Fin n) (Fin n) ℝ` of two vectors `x y : Fin n → ℝ`. -/
def vecOuter (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ x i * y j
theorem vecOuter_def (x y : Fin n → ℝ) :
    vecOuter x y = Matrix.of fun i j ↦ x i * y j := by rfl
@[simp, grind =] theorem vecOuter_apply (x y : Fin n → ℝ) (i j : Fin n) :
    vecOuter x y i j = x i * y j := by rfl
@[simp, grind =] theorem vecOuter_transpose (x y : Fin n → ℝ) :
    (vecOuter x y)ᵀ = vecOuter y x := by ext i j; simp [vecOuter, mul_comm]
@[simp, grind =] theorem vecOuter_zero_left (y : Fin n → ℝ) :
    vecOuter (0 : Fin n → ℝ) y = 0 := by ext i j; simp [vecOuter]
@[simp, grind =] theorem vecOuter_zero_right (x : Fin n → ℝ) :
    vecOuter x (0 : Fin n → ℝ) = 0 := by ext i j; simp [vecOuter]
theorem vecOuter_smul_left (c : ℝ) (x y : Fin n → ℝ) :
    vecOuter (c • x) y = c • vecOuter x y := by ext i j; simp [vecOuter, mul_assoc]
theorem vecOuter_smul_right (c : ℝ) (x y : Fin n → ℝ) :
    vecOuter x (c • y) = c • vecOuter x y := by ext i j; simp [vecOuter, mul_left_comm]
theorem vecOuter_mulVec (x y v : Fin n → ℝ) :
    (vecOuter x y).mulVec v = (dotProduct y v) • x := by
  ext i; simp [vecOuter, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
theorem mul_vecOuter (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    A * vecOuter x y = vecOuter (A.mulVec x) y := by
  ext i j; simp [Matrix.mul_apply, vecOuter, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
theorem vecOuter_mul (x y : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    vecOuter x y * A = vecOuter x (Aᵀ.mulVec y) := by
  ext i j; simp [Matrix.mul_apply, vecOuter, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm,
    mul_left_comm]
theorem vecOuter_mul_vecOuter (x y u v : Fin n → ℝ) :
    vecOuter x y * vecOuter u v = (dotProduct y u) • vecOuter x v := by
  rw [mul_vecOuter, vecOuter_mulVec, vecOuter_smul_left]
@[simp, grind =] theorem trace_vecOuter (x y : Fin n → ℝ) :
    Matrix.trace (vecOuter x y) = dotProduct x y := by simp [Matrix.trace, vecOuter, dotProduct]
theorem frobeniusNorm_vecOuter_sq (x y : Fin n → ℝ) :
    (frobeniusNorm (vecOuter x y)) ^ 2 = dotProduct x x * dotProduct y y := by
  rw [frobeniusNorm_sq, dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp [vecOuter, mul_pow]
theorem frobeniusNorm_vecOuter (x y : Fin n → ℝ) :
    frobeniusNorm (vecOuter x y) = vecNorm x * vecNorm y := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_vecOuter_sq,
    Real.sqrt_mul (dotProduct_self_nonneg x), ← vecNorm_def, ← vecNorm_def]

/-- The symmetric rank-one lift `x xᵀ : Matrix (Fin n) (Fin n) ℝ` of `x : Fin n → ℝ`. -/
def rankOneLift (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := vecOuter x x
theorem rankOneLift_def (x : Fin n → ℝ) : rankOneLift x = vecOuter x x := by rfl
@[simp, grind =] theorem rankOneLift_apply (x : Fin n → ℝ) (i j : Fin n) :
    rankOneLift x i j = x i * x j := by rfl
theorem isSymm_rankOneLift (x : Fin n → ℝ) : (rankOneLift x).IsSymm := by
  rw [Matrix.IsSymm, rankOneLift_def, vecOuter_transpose]
theorem isHermitian_rankOneLift (x : Fin n → ℝ) : (rankOneLift x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact isSymm_rankOneLift x
theorem posSemidef_rankOneLift (x : Fin n → ℝ) : (rankOneLift x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_rankOneLift x) fun v ↦ ?_
  rw [star_trivial, rankOneLift_def, vecOuter_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v x]; exact mul_self_nonneg (dotProduct x v)
@[simp, grind =] theorem trace_rankOneLift (x : Fin n → ℝ) :
    Matrix.trace (rankOneLift x) = ∑ i : Fin n, (x i) ^ 2 := by
  rw [rankOneLift_def, trace_vecOuter, dotProduct_self_eq_sum_sq]
@[simp, grind =] theorem traceNorm_rankOneLift (x : Fin n → ℝ) :
    Matrix.traceNorm (rankOneLift x) = ∑ i : Fin n, (x i) ^ 2 := by
  rw [(posSemidef_rankOneLift x).traceNorm_eq_trace_real, trace_rankOneLift]
@[simp, grind =] theorem frobeniusNorm_rankOneLift (x : Fin n → ℝ) :
    frobeniusNorm (rankOneLift x) = ∑ i : Fin n, (x i) ^ 2 := by
  rw [rankOneLift_def, frobeniusNorm_vecOuter, ← sq, vecNorm_sq, dotProduct_self_eq_sum_sq]
theorem frobeniusNorm_rankOneLift_eq_dotProduct (x : Fin n → ℝ) :
    frobeniusNorm (rankOneLift x) = dotProduct x x := by
  rw [frobeniusNorm_rankOneLift, dotProduct_self_eq_sum_sq]
theorem rankOneLift_mul_rankOneLift (x y : Fin n → ℝ) :
    rankOneLift x * rankOneLift y = (dotProduct x y) • vecOuter x y := vecOuter_mul_vecOuter x x y y
theorem rankOneLift_mul_self_of_unit {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    rankOneLift x₀ * rankOneLift x₀ = rankOneLift x₀ := by
  rw [rankOneLift_mul_rankOneLift, hx₀, one_smul, rankOneLift_def]

/-- The symmetric bilinear product `x yᵀ + y xᵀ : Matrix (Fin n) (Fin n) ℝ` of `x y : Fin n → ℝ`. -/
def symOuter (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := vecOuter x y + vecOuter y x
theorem symOuter_def (x y : Fin n → ℝ) : symOuter x y = vecOuter x y + vecOuter y x := by rfl
@[simp, grind =] theorem symOuter_apply (x y : Fin n → ℝ) (i j : Fin n) :
    symOuter x y i j = x i * y j + y i * x j := by rfl
theorem symOuter_comm (x y : Fin n → ℝ) : symOuter x y = symOuter y x := add_comm _ _
@[simp, grind =] theorem symOuter_zero_left (y : Fin n → ℝ) :
    symOuter (0 : Fin n → ℝ) y = 0 := by simp [symOuter]
theorem symOuter_smul_left (c : ℝ) (x y : Fin n → ℝ) : symOuter (c • x) y = c • symOuter x y := by
  rw [symOuter_def, vecOuter_smul_left, vecOuter_smul_right, ← smul_add, symOuter_def]
theorem symOuter_add_left (x₁ x₂ y : Fin n → ℝ) :
    symOuter (x₁ + x₂) y = symOuter x₁ y + symOuter x₂ y := by ext i j; simp [symOuter]; ring
theorem isSymm_symOuter (x y : Fin n → ℝ) : (symOuter x y).IsSymm := by
  rw [Matrix.IsSymm, symOuter_def, transpose_add, vecOuter_transpose, vecOuter_transpose, add_comm]
@[simp, grind =] theorem trace_symOuter (x y : Fin n → ℝ) :
    Matrix.trace (symOuter x y) = 2 * dotProduct x y := by
  rw [symOuter_def, trace_add, trace_vecOuter, trace_vecOuter, dotProduct_comm y x, two_mul]

/-- The matrix Frobenius inner product `⟨X, Y⟩ = \mathrm{Tr}(Xᵀ Y) = ∑ᵢ ∑ⱼ Xᵢⱼ Yᵢⱼ`. -/
def matInner (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ := Matrix.trace (Xᵀ * Y)
theorem matInner_def (X Y : Matrix (Fin n) (Fin n) ℝ) : matInner X Y = Matrix.trace (Xᵀ * Y) := by
  rfl
theorem matInner_eq_sum (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner X Y = ∑ i : Fin n, ∑ j : Fin n, X i j * Y i j := by
  simp only [matInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm
theorem matInner_comm (X Y : Matrix (Fin n) (Fin n) ℝ) : matInner X Y = matInner Y X := by
  simp only [matInner_eq_sum, mul_comm]
@[simp, grind =] theorem matInner_self_eq_frobeniusNorm_sq (X : Matrix (Fin n) (Fin n) ℝ) :
    matInner X X = (frobeniusNorm X) ^ 2 := by
  rw [matInner_eq_sum, frobeniusNorm_sq]; simp [sq]
@[simp, grind =] theorem matInner_zero_right (X : Matrix (Fin n) (Fin n) ℝ) :
    matInner X (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [matInner]
@[simp, grind =] theorem matInner_neg_right (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner X (-Y) = -matInner X Y := by simp [matInner]
theorem matInner_add_left (X₁ X₂ Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner (X₁ + X₂) Y = matInner X₁ Y + matInner X₂ Y := by simp [matInner, add_mul]
theorem matInner_add_right (X Y₁ Y₂ : Matrix (Fin n) (Fin n) ℝ) :
    matInner X (Y₁ + Y₂) = matInner X Y₁ + matInner X Y₂ := by simp [matInner, mul_add]
theorem matInner_sub_left (X₁ X₂ Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner (X₁ - X₂) Y = matInner X₁ Y - matInner X₂ Y := by simp [matInner, sub_mul]
theorem matInner_sub_right (X Y₁ Y₂ : Matrix (Fin n) (Fin n) ℝ) :
    matInner X (Y₁ - Y₂) = matInner X Y₁ - matInner X Y₂ := by simp [matInner, mul_sub]
theorem matInner_smul_right (c : ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner X (c • Y) = c * matInner X Y := by simp [matInner]
@[simp, grind =] theorem matInner_one_left (X : Matrix (Fin n) (Fin n) ℝ) :
    matInner 1 X = Matrix.trace X := by simp [matInner]

theorem abs_matInner_le_frobeniusNorm (X Y : Matrix (Fin n) (Fin n) ℝ) :
    |matInner X Y| ≤ frobeniusNorm X * frobeniusNorm Y := by
  open scoped Matrix.Norms.Frobenius in
  have hinner : matInner X Y = ⟪X, Y⟫_ℝ := by
    rw [matInner_eq_sum, Matrix.frobenius_real_inner_eq_sum_mul]
  rw [hinner, frobeniusNorm_def, frobeniusNorm_def]
  exact abs_real_inner_le_norm X Y

theorem matInner_vecOuter (X : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    matInner X (vecOuter u v) = dotProduct u (X.mulVec v) := by
  simp only [matInner_eq_sum, vecOuter_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
theorem matInner_rankOneLift (X : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    matInner X (rankOneLift u) = dotProduct u (X.mulVec u) := matInner_vecOuter X u u

theorem frobeniusNorm_symOuter_sq (x y : Fin n → ℝ) :
    (frobeniusNorm (symOuter x y)) ^ 2 =
      2 * (dotProduct x x * dotProduct y y) + 2 * (dotProduct x y) ^ 2 := by
  rw [← matInner_self_eq_frobeniusNorm_sq, symOuter_def, matInner_add_left, matInner_add_right,
    matInner_add_right, matInner_vecOuter, matInner_vecOuter, matInner_vecOuter, matInner_vecOuter,
    vecOuter_mulVec, vecOuter_mulVec, vecOuter_mulVec, vecOuter_mulVec, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, dotProduct_comm y x]; ring
theorem frobeniusNorm_symOuter_sq_of_unit {x y : Fin n → ℝ}
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) :
    (frobeniusNorm (symOuter x y)) ^ 2 = 2 + 2 * (dotProduct x y) ^ 2 := by
  rw [frobeniusNorm_symOuter_sq, hx, hy, mul_one, mul_one]

/-- The spectral (`\ell_2` operator) norm `‖X‖` of a matrix `X : Matrix (Fin n) (Fin n) ℝ`. -/
def spectralNorm (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖X‖
open scoped Matrix.Norms.L2Operator in
theorem spectralNorm_def (X : Matrix (Fin n) (Fin n) ℝ) : spectralNorm X = ‖X‖ := by rfl

theorem abs_dotProduct_mulVec_le_spectralNorm (X : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) : |dotProduct u (X.mulVec u)| ≤ spectralNorm X * dotProduct u u := by
  open scoped Matrix.Norms.L2Operator in
  let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X.mulVec u)
  have hinner : dotProduct u (X.mulVec u) = ⟪uE, vE⟫_ℝ := by
    rw [PiLp.inner_apply]; simp [uE, vE, dotProduct, mul_comm]
  have hnorm_u : ‖uE‖ ^ 2 = dotProduct u u := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct_self_eq_sum_sq]; simp [uE, Real.norm_eq_abs, sq_abs]
  have hnorm_v : ‖vE‖ ≤ ‖X‖ * ‖uE‖ := by simpa [vE, uE] using X.l2_opNorm_mulVec uE
  calc |dotProduct u (X.mulVec u)| = |⟪uE, vE⟫_ℝ| := by rw [hinner]
    _ ≤ ‖uE‖ * ‖vE‖ := abs_real_inner_le_norm uE vE
    _ ≤ ‖uE‖ * (‖X‖ * ‖uE‖) := mul_le_mul_of_nonneg_left hnorm_v (norm_nonneg uE)
    _ = ‖X‖ * ‖uE‖ ^ 2 := by ring
    _ = spectralNorm X * dotProduct u u := by rw [hnorm_u, spectralNorm_def]

theorem spectralNorm_eq_matrix_spectralNorm (X : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm X = Matrix.spectralNorm X := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_def, Matrix.spectralNorm_eq_l2OpNorm]
theorem spectralNorm_nonneg (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ spectralNorm X :=
  Matrix.spectralNorm_nonneg X
theorem spectralNorm_add_le (X Y : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (X + Y) ≤ spectralNorm X + spectralNorm Y :=
  Matrix.spectralNorm_add_le X Y
theorem spectralNorm_sub_le (X Y : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (X - Y) ≤ spectralNorm X + spectralNorm Y :=
  Matrix.spectralNorm_sub_le X Y
theorem spectralNorm_smul (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (c • X) = |c| * spectralNorm X :=
  Matrix.spectralNorm_smul c X
theorem spectralNorm_mul_le (X Y : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (X * Y) ≤ spectralNorm X * spectralNorm Y :=
  Matrix.spectralNorm_mul_le X Y
theorem spectralNorm_le_frobeniusNorm (X : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm X ≤ frobeniusNorm X := by
  rw [spectralNorm_eq_matrix_spectralNorm, frobeniusNorm_def]
  exact Matrix.spectralNorm_le_frobenius_norm X

theorem abs_dotProduct_mulVec_sub_le_spectralNorm (X Y : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) :
    |dotProduct u (X.mulVec u) - dotProduct u (Y.mulVec u)| ≤
      spectralNorm (X - Y) * dotProduct u u := by
  have h : dotProduct u (X.mulVec u) - dotProduct u (Y.mulVec u) =
      dotProduct u ((X - Y).mulVec u) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [h]; exact abs_dotProduct_mulVec_le_spectralNorm (X - Y) u

theorem spectralNorm_rankOneLift_le_one {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    spectralNorm (rankOneLift x₀) ≤ 1 := by
  rw [spectralNorm_eq_matrix_spectralNorm, Matrix.spectralNorm_le_iff zero_le_one]
  intro u
  have hnorm_x₀ : ‖WithLp.toLp 2 x₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ i : Fin n, (x₀ i) ^ 2 = 1
    rwa [← dotProduct_self_eq_sum_sq]
  have hmul : (rankOneLift x₀).toEuclideanLin u =
      ⟪WithLp.toLp 2 x₀, u⟫_ℝ • WithLp.toLp 2 x₀ := by
    ext i
    have hdot : dotProduct x₀ u.ofLp = ⟪WithLp.toLp 2 x₀, u⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
    change ((rankOneLift x₀) *ᵥ u.ofLp) i =
      (⟪WithLp.toLp 2 x₀, u⟫_ℝ • WithLp.toLp 2 x₀).ofLp i
    rw [rankOneLift_def, vecOuter_mulVec, hdot]; rfl
  rw [hmul, norm_smul, hnorm_x₀, mul_one, Real.norm_eq_abs, one_mul]
  simpa [hnorm_x₀] using abs_real_inner_le_norm (WithLp.toLp 2 x₀) u

theorem spectralNorm_one_sub_rankOneLift_le_one {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    spectralNorm (1 - rankOneLift x₀) ≤ 1 := by
  rw [spectralNorm_eq_matrix_spectralNorm, Matrix.spectralNorm_le_iff zero_le_one]
  intro u
  have hnorm_x₀ : ‖WithLp.toLp 2 x₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ i : Fin n, (x₀ i) ^ 2 = 1
    rwa [← dotProduct_self_eq_sum_sq]
  have hmul : (1 - rankOneLift x₀).toEuclideanLin u =
      u - ⟪WithLp.toLp 2 x₀, u⟫_ℝ • WithLp.toLp 2 x₀ := by
    ext i
    have hdot : dotProduct x₀ u.ofLp = ⟪WithLp.toLp 2 x₀, u⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
    change ((1 - rankOneLift x₀) *ᵥ u.ofLp) i =
      (u - ⟪WithLp.toLp 2 x₀, u⟫_ℝ • WithLp.toLp 2 x₀).ofLp i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, rankOneLift_def, vecOuter_mulVec, hdot]; rfl
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [hmul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnorm_x₀, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm u (WithLp.toLp 2 x₀)]
  nlinarith [sq_nonneg ⟪WithLp.toLp 2 x₀, u⟫_ℝ]

/-! ### 1b. Spectral Decomposition of `matInner`, Hölder Duality, and Rank-Bounded Trace Norm -/

private theorem isHermitian_of_isSymm {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    X.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hX
private theorem isSymm_of_isHermitian {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) :
    X.IsSymm := by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hX
private theorem dotProduct_eigenvectorBasis_self {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (i : Fin n) :
    dotProduct (⇑(hX.eigenvectorBasis i)) (⇑(hX.eigenvectorBasis i)) = 1 := by
  have h1 : ⟪hX.eigenvectorBasis i, hX.eigenvectorBasis i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hX.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [PiLp.inner_apply] at h1
  simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using h1

/-- Spectral expansion of `matInner X Y` along the eigenvector basis of a symmetric matrix `X`. -/
theorem isHermitian_matInner_eq_sum_eigenvalues {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner X Y = ∑ i : Fin n, hX.eigenvalues i *
      dotProduct (⇑(hX.eigenvectorBasis i)) (Y.mulVec ⇑(hX.eigenvectorBasis i)) := by
  have hX_entry (j k : Fin n) : X j k = ∑ i : Fin n,
      hX.eigenvalues i * (⇑(hX.eigenvectorBasis i) j * ⇑(hX.eigenvectorBasis i) k) := by
    have hspec := congrFun (congrFun hX.spectral_theorem j) k
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hspec; rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_real_eq_id, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.conjTranspose_apply, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  calc matInner X Y
      = ∑ j : Fin n, ∑ k : Fin n, (∑ i : Fin n, hX.eigenvalues i *
          (⇑(hX.eigenvectorBasis i) j * ⇑(hX.eigenvectorBasis i) k)) * Y j k := by
        rw [matInner_eq_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hX_entry j k]
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
          hX.eigenvalues i * (⇑(hX.eigenvectorBasis i) j * ⇑(hX.eigenvectorBasis i) k) * Y j k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ i : Fin n, hX.eigenvalues i *
          dotProduct (⇑(hX.eigenvectorBasis i)) (Y.mulVec ⇑(hX.eigenvectorBasis i)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- For a real symmetric (Hermitian) matrix `X`, `‖X‖_F² = ∑ᵢ λᵢ(X)²` and `‖X‖_F ≤ ‖X‖₁`. -/
theorem isHermitian_frobeniusNorm_sq_eq_sum_eigenvalues_sq {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) :
    (frobeniusNorm X) ^ 2 = ∑ i : Fin n, (hX.eigenvalues i) ^ 2 := by
  rw [← matInner_self_eq_frobeniusNorm_sq, isHermitian_matInner_eq_sum_eigenvalues hX X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hX.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
    dotProduct_eigenvectorBasis_self hX i, mul_one, sq]
theorem frobeniusNorm_le_traceNorm {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    frobeniusNorm X ≤ Matrix.traceNorm X := by
  have hHerm : X.IsHermitian := isHermitian_of_isSymm hX
  refine le_of_sq_le_sq ?_ (Matrix.traceNorm_nonneg X)
  rw [isHermitian_frobeniusNorm_sq_eq_sum_eigenvalues_sq hHerm,
    hHerm.traceNorm_eq_sum_abs_eigenvalues]
  have hsum : ∑ i : Fin n, (hHerm.eigenvalues i) ^ 2 = ∑ i : Fin n, |hHerm.eigenvalues i| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
  rw [hsum]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _

/-- For any symmetric matrix `X` of rank at most `k`, `‖X‖₁ ≤ √k * ‖X‖_F`. -/
theorem traceNorm_le_sqrt_rank_mul_frobeniusNorm {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) {k : ℕ} (hrk : X.rank ≤ k) :
    Matrix.traceNorm X ≤ Real.sqrt k * frobeniusNorm X := by
  have hHerm : X.IsHermitian := isHermitian_of_isSymm hX
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ hHerm.eigenvalues i ≠ 0
  have hcard : S.card ≤ k := by
    have hr := hHerm.rank_eq_card_non_zero_eigs; rw [Fintype.card_subtype] at hr; exact hr ▸ hrk
  have htr : X.traceNorm = ∑ i ∈ S, |hHerm.eigenvalues i| := by
    rw [hHerm.traceNorm_eq_sum_abs_eigenvalues, ← Finset.sum_subset (Finset.subset_univ S)]
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ |hHerm.eigenvalues i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hsub : ∑ i ∈ S, (hHerm.eigenvalues i) ^ 2 ≤ ∑ i : Fin n, (hHerm.eigenvalues i) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
  have hsq : (Matrix.traceNorm X) ^ 2 ≤ (Real.sqrt k * frobeniusNorm X) ^ 2 := by
    calc (Matrix.traceNorm X) ^ 2 = (∑ i ∈ S, |hHerm.eigenvalues i|) ^ 2 := by rw [htr]
      _ ≤ (S.card : ℝ) * ∑ i ∈ S, (hHerm.eigenvalues i) ^ 2 := hcs
      _ ≤ (k : ℝ) * ∑ i : Fin n, (hHerm.eigenvalues i) ^ 2 :=
          mul_le_mul (Nat.cast_le.mpr hcard) hsub
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg k)
      _ = (Real.sqrt k * frobeniusNorm X) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k),
            isHermitian_frobeniusNorm_sq_eq_sum_eigenvalues_sq hHerm]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (frobeniusNorm_nonneg X))

/-- Every symmetric bilinear outer product `symOuter x y = x yᵀ + y xᵀ` has rank at most `2` and
satisfies `‖x yᵀ + y xᵀ‖₁ ≤ √2 ‖x yᵀ + y xᵀ‖_F`. -/
theorem rank_symOuter_le_two (x y : Fin n → ℝ) : (symOuter x y).rank ≤ 2 := by
  let M : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i k ↦ if k = 0 then x i else y i
  let N : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j ↦ if k = 0 then y j else x j
  have hMN : symOuter x y = M * N := by
    ext i j; simp [symOuter, M, N, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hMN]
  exact (Matrix.rank_mul_le_left M N).trans ((Matrix.rank_le_width M).trans_eq (Fintype.card_fin 2))
theorem traceNorm_symOuter_le (x y : Fin n → ℝ) :
    Matrix.traceNorm (symOuter x y) ≤ Real.sqrt 2 * frobeniusNorm (symOuter x y) := by
  simpa using traceNorm_le_sqrt_rank_mul_frobeniusNorm (isSymm_symOuter x y)
    (rank_symOuter_le_two x y)

/-- **Nuclear-quadratic and nuclear-spectral Hölder duality**: if `X` is symmetric and
`|uᵀ Y u| ≤ M (uᵀ u)` for all `u`, then `|⟨X, Y⟩| ≤ M ‖X‖₁`; in particular,
`|⟨X, Y⟩| ≤ ‖Y‖ * ‖X‖₁`. -/
theorem abs_matInner_le_of_quadForm_le {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) {M : ℝ}
    (hM : ∀ u : Fin n → ℝ, |dotProduct u (Y.mulVec u)| ≤ M * dotProduct u u) :
    |matInner X Y| ≤ M * Matrix.traceNorm X := by
  have hHerm : X.IsHermitian := isHermitian_of_isSymm hX
  rw [isHermitian_matInner_eq_sum_eigenvalues hHerm Y, hHerm.traceNorm_eq_sum_abs_eigenvalues,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_comm M]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi := hM ⇑(hHerm.eigenvectorBasis i)
  rwa [dotProduct_eigenvectorBasis_self hHerm i, mul_one] at hi
theorem abs_matInner_le_spectralNorm_mul_traceNorm {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) : |matInner X Y| ≤ spectralNorm Y * Matrix.traceNorm X :=
  abs_matInner_le_of_quadForm_le hX (abs_dotProduct_mulVec_le_spectralNorm Y)

private theorem eigenvectorBasis_dotProduct_eq_zero_of_mulVec_eq_zero
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) {x₀ : Fin n → ℝ}
    (hWx₀ : W.mulVec x₀ = 0) {i : Fin n} (hi : hW.eigenvalues i ≠ 0) :
    dotProduct (⇑(hW.eigenvectorBasis i)) x₀ = 0 := by
  have h1 : dotProduct (W.mulVec ⇑(hW.eigenvectorBasis i)) x₀ =
      hW.eigenvalues i * dotProduct (⇑(hW.eigenvectorBasis i)) x₀ := by
    rw [hW.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
  have h2 : dotProduct (W.mulVec ⇑(hW.eigenvectorBasis i)) x₀ = 0 := by
    have hsymm : W.IsSymm := isSymm_of_isHermitian hW
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, hWx₀, zero_dotProduct]
  rw [h2] at h1; exact (mul_eq_zero.mp h1.symm).resolve_left hi

/-- **Positive-definite and negative-definite dual pairings on `T^\perp`** for `W ⪰ 0` with
`W x₀ = 0`. -/
theorem matInner_ge_of_posSemidef_of_quadForm_ge_on_perp
    {W Y : Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ} {c_R : ℝ}
    (hW : W.PosSemidef) (hWx₀ : W.mulVec x₀ = 0)
    (hY : ∀ u : Fin n → ℝ, dotProduct u x₀ = 0 → c_R * dotProduct u u ≤ dotProduct u (Y.mulVec u)) :
    c_R * Matrix.traceNorm W ≤ matInner W Y := by
  have hHerm := hW.isHermitian
  rw [isHermitian_matInner_eq_sum_eigenvalues hHerm Y,
    hHerm.traceNorm_eq_sum_abs_eigenvalues, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnonneg : 0 ≤ hHerm.eigenvalues i := hW.eigenvalues_nonneg i
  rw [abs_of_nonneg hnonneg, mul_comm c_R]
  by_cases hi : hHerm.eigenvalues i = 0
  · simp [hi]
  · have horth := eigenvectorBasis_dotProduct_eq_zero_of_mulVec_eq_zero hHerm hWx₀ hi
    have hquad := hY ⇑(hHerm.eigenvectorBasis i) horth
    rw [dotProduct_eigenvectorBasis_self hHerm i, mul_one] at hquad
    exact mul_le_mul_of_nonneg_left hquad hnonneg
theorem matInner_le_of_posSemidef_of_quadForm_le_on_perp
    {W Y : Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ} {c_R : ℝ}
    (hW : W.PosSemidef) (hWx₀ : W.mulVec x₀ = 0)
    (hY : ∀ u : Fin n → ℝ,
      dotProduct u x₀ = 0 → dotProduct u (Y.mulVec u) ≤ -c_R * dotProduct u u) :
    matInner W Y ≤ -c_R * Matrix.traceNorm W := by
  have h := matInner_ge_of_posSemidef_of_quadForm_ge_on_perp (Y := -Y) (c_R := c_R) hW hWx₀
    fun u hu ↦ by rw [neg_mulVec, dotProduct_neg]; linarith [hY u hu]
  rw [matInner_neg_right] at h; linarith

/-! ### 2. Tangent Space `T_{x₀}`, Symmetric Bilinear Cone `T`, and Orthogonal Projections -/

/-- The symmetric bilinear cone `T = \{x yᵀ + y xᵀ : x, y ∈ ℝⁿ\}`. -/
def bilinearCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∃ x y : Fin n → ℝ, X = symOuter x y}
theorem bilinearCone_def (n : ℕ) :
    bilinearCone n = {X | ∃ x y : Fin n → ℝ, X = symOuter x y} := by rfl
@[simp, grind =] theorem mem_bilinearCone_iff {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ bilinearCone n ↔ ∃ x y : Fin n → ℝ, X = symOuter x y := Iff.rfl

/-- The tangent space `T_{x₀} = \{y x₀ᵀ + x₀ yᵀ : y ∈ ℝⁿ\}` at `x₀ ∈ ℝⁿ`. -/
def tangentSpace (x₀ : Fin n → ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∃ y : Fin n → ℝ, X = symOuter y x₀}
theorem tangentSpace_def (x₀ : Fin n → ℝ) :
    tangentSpace x₀ = {X | ∃ y : Fin n → ℝ, X = symOuter y x₀} := by rfl
@[simp, grind =] theorem mem_tangentSpace_iff {x₀ : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ tangentSpace x₀ ↔ ∃ y : Fin n → ℝ, X = symOuter y x₀ := Iff.rfl
theorem tangentSpace_subset_bilinearCone (x₀ : Fin n → ℝ) : tangentSpace x₀ ⊆ bilinearCone n := by
  rintro X ⟨y, rfl⟩; exact ⟨y, x₀, rfl⟩

/-- The tangent space `T_{x₀}` viewed as an `ℝ`-submodule of `Matrix (Fin n) (Fin n) ℝ`. -/
def tangentSubmodule (x₀ : Fin n → ℝ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := tangentSpace x₀
  zero_mem' := ⟨0, (symOuter_zero_left x₀).symm⟩
  add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, (symOuter_add_left y₁ y₂ x₀).symm⟩
  smul_mem' := by rintro c _ ⟨y, rfl⟩; exact ⟨c • y, (symOuter_smul_left c y x₀).symm⟩
@[simp, grind =] theorem coe_tangentSubmodule (x₀ : Fin n → ℝ) :
    (tangentSubmodule x₀ : Set (Matrix (Fin n) (Fin n) ℝ)) = tangentSpace x₀ := by rfl
@[simp, grind =] theorem mem_tangentSubmodule_iff {x₀ : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ tangentSubmodule x₀ ↔ X ∈ tangentSpace x₀ := Iff.rfl

/-- Orthogonal projection `X_T = (x₀ x₀ᵀ) X + X (x₀ x₀ᵀ) - (x₀ᵀ X x₀) (x₀ x₀ᵀ)` onto `T_{x₀}`. -/
def projTangent (x₀ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  rankOneLift x₀ * X + X * rankOneLift x₀ - (dotProduct x₀ (X.mulVec x₀)) • rankOneLift x₀
theorem projTangent_def (x₀ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    projTangent x₀ X =
      rankOneLift x₀ * X + X * rankOneLift x₀ -
        (dotProduct x₀ (X.mulVec x₀)) • rankOneLift x₀ := by rfl

/-- Orthogonal projection `X_{T^\perp} = (I - x₀ x₀ᵀ) X (I - x₀ x₀ᵀ)` onto `T_{x₀}^\perp`. -/
def projTangentPerp (x₀ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - rankOneLift x₀) * X * (1 - rankOneLift x₀)
theorem projTangentPerp_def (x₀ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    projTangentPerp x₀ X = (1 - rankOneLift x₀) * X * (1 - rankOneLift x₀) := by rfl

theorem rankOneLift_mul_mul_rankOneLift (x₀ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    rankOneLift x₀ * X * rankOneLift x₀ = (dotProduct x₀ (X.mulVec x₀)) • rankOneLift x₀ := by
  rw [Matrix.mul_assoc, rankOneLift_def, mul_vecOuter, vecOuter_mul_vecOuter]
theorem projTangent_eq_mul_add_one_sub_mul (x₀ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    projTangent x₀ X = rankOneLift x₀ * X + (1 - rankOneLift x₀) * X * rankOneLift x₀ := by
  rw [projTangent_def, ← rankOneLift_mul_mul_rankOneLift]; noncomm_ring

/-- Decomposition identity `X_T + X_{T^\perp} = X` and `X = X_T + X_{T^\perp}`. -/
@[simp, grind =] theorem add_projTangent_projTangentPerp (x₀ : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : projTangent x₀ X + projTangentPerp x₀ X = X := by
  rw [projTangent_def, projTangentPerp_def, ← rankOneLift_mul_mul_rankOneLift]; noncomm_ring
theorem eq_projTangent_add_projTangentPerp (x₀ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    X = projTangent x₀ X + projTangentPerp x₀ X := (add_projTangent_projTangentPerp x₀ X).symm
theorem projTangentPerp_sub (x₀ : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    projTangentPerp x₀ (X - Y) = projTangentPerp x₀ X - projTangentPerp x₀ Y := by
  simp only [projTangentPerp_def, Matrix.mul_sub, Matrix.sub_mul]; abel

/-- For symmetric `X`, `projTangent x₀ X = symOuter y x₀` with
`y = X x₀ - \frac{1}{2} (x₀ᵀ X x₀) x₀`. -/
theorem projTangent_eq_symOuter {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (x₀ : Fin n → ℝ) :
    projTangent x₀ X =
      symOuter (X.mulVec x₀ - ((1 / 2 : ℝ) * dotProduct x₀ (X.mulVec x₀)) • x₀) x₀ := by
  have h1 : rankOneLift x₀ * X = vecOuter x₀ (X.mulVec x₀) := by
    rw [rankOneLift_def, vecOuter_mul, hX.eq]
  have h2 : X * rankOneLift x₀ = vecOuter (X.mulVec x₀) x₀ := by rw [rankOneLift_def, mul_vecOuter]
  rw [projTangent_def, h1, h2]; ext i j
  simp only [symOuter_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecOuter_apply, rankOneLift_apply]; ring
theorem isSymm_projTangent {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (x₀ : Fin n → ℝ) :
    (projTangent x₀ X).IsSymm := by rw [projTangent_eq_symOuter hX x₀]; exact isSymm_symOuter _ _
theorem isSymm_projTangentPerp {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (x₀ : Fin n → ℝ) :
    (projTangentPerp x₀ X).IsSymm := by
  have hP : (1 - rankOneLift x₀).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_one, (isSymm_rankOneLift x₀).eq]
  rw [Matrix.IsSymm, projTangentPerp_def, transpose_mul, transpose_mul, hP.eq, hX.eq,
    Matrix.mul_assoc]
theorem projTangent_mem_tangentSpace {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    (x₀ : Fin n → ℝ) : projTangent x₀ X ∈ tangentSpace x₀ :=
  ⟨X.mulVec x₀ - ((1 / 2 : ℝ) * dotProduct x₀ (X.mulVec x₀)) • x₀, projTangent_eq_symOuter hX x₀⟩
theorem projTangent_mem_bilinearCone {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    (x₀ : Fin n → ℝ) : projTangent x₀ X ∈ bilinearCone n :=
  tangentSpace_subset_bilinearCone x₀ (projTangent_mem_tangentSpace hX x₀)
theorem traceNorm_projTangent_le {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (x₀ : Fin n → ℝ) :
    Matrix.traceNorm (projTangent x₀ X) ≤
      Real.sqrt 2 * frobeniusNorm (projTangent x₀ X) := by
  rw [projTangent_eq_symOuter hX x₀]; exact traceNorm_symOuter_le _ _

theorem one_sub_rankOneLift_mul_self {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    (1 - rankOneLift x₀) * (1 - rankOneLift x₀) = 1 - rankOneLift x₀ := by
  calc (1 - rankOneLift x₀) * (1 - rankOneLift x₀)
      = 1 - rankOneLift x₀ - rankOneLift x₀ + rankOneLift x₀ * rankOneLift x₀ := by noncomm_ring
    _ = 1 - rankOneLift x₀ := by rw [rankOneLift_mul_self_of_unit hx₀, sub_add_cancel]
theorem one_sub_rankOneLift_mul_rankOneLift {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    (1 - rankOneLift x₀) * rankOneLift x₀ = 0 := by
  rw [sub_mul, one_mul, rankOneLift_mul_self_of_unit hx₀, sub_self]
theorem one_sub_rankOneLift_mulVec_self {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    (1 - rankOneLift x₀).mulVec x₀ = 0 := by
  rw [sub_mulVec, one_mulVec, rankOneLift_def, vecOuter_mulVec, hx₀, one_smul, sub_self]

@[simp, grind =] theorem projTangentPerp_mulVec_self {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) : (projTangentPerp x₀ X).mulVec x₀ = 0 := by
  rw [projTangentPerp_def, ← mulVec_mulVec, one_sub_rankOneLift_mulVec_self hx₀, mulVec_zero]
@[simp, grind =] theorem projTangentPerp_rankOneLift {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    projTangentPerp x₀ (rankOneLift x₀) = 0 := by
  rw [projTangentPerp_def, one_sub_rankOneLift_mul_rankOneLift hx₀, zero_mul]
@[simp, grind =] theorem projTangent_rankOneLift {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    projTangent x₀ (rankOneLift x₀) = rankOneLift x₀ := by
  have h := add_projTangent_projTangentPerp x₀ (rankOneLift x₀)
  rwa [projTangentPerp_rankOneLift hx₀, add_zero] at h
@[simp, grind =] theorem projTangent_one {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    projTangent x₀ (1 : Matrix (Fin n) (Fin n) ℝ) = rankOneLift x₀ := by
  rw [projTangent_def, mul_one, one_mul, one_mulVec, hx₀, one_smul, add_sub_cancel_right]
@[simp, grind =] theorem projTangentPerp_one {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    projTangentPerp x₀ (1 : Matrix (Fin n) (Fin n) ℝ) = 1 - rankOneLift x₀ := by
  rw [projTangentPerp_def, mul_one, one_sub_rankOneLift_mul_self hx₀]

theorem projTangent_symOuter_self {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) (y : Fin n → ℝ) :
    projTangent x₀ (symOuter y x₀) = symOuter y x₀ := by
  have hperp : projTangentPerp x₀ (symOuter y x₀) = 0 := by
    rw [projTangentPerp_def, symOuter_def]
    have hP : (1 - rankOneLift x₀)ᵀ = 1 - rankOneLift x₀ := by
      rw [transpose_sub, transpose_one, (isSymm_rankOneLift x₀).eq]
    have h1 : (1 - rankOneLift x₀) * vecOuter y x₀ * (1 - rankOneLift x₀) = 0 := by
      rw [Matrix.mul_assoc, vecOuter_mul, hP, one_sub_rankOneLift_mulVec_self hx₀,
        vecOuter_zero_right, mul_zero]
    have h2 : (1 - rankOneLift x₀) * vecOuter x₀ y * (1 - rankOneLift x₀) = 0 := by
      rw [mul_vecOuter, one_sub_rankOneLift_mulVec_self hx₀, vecOuter_zero_left, zero_mul]
    rw [mul_add, add_mul, h1, h2, add_zero]
  have h := add_projTangent_projTangentPerp x₀ (symOuter y x₀); rwa [hperp, add_zero] at h
theorem projTangentPerp_eq_zero_of_mem_tangentSpace {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ tangentSpace x₀) : projTangentPerp x₀ X = 0 := by
  rcases hX with ⟨y, rfl⟩
  have h := add_projTangent_projTangentPerp x₀ (symOuter y x₀)
  rw [projTangent_symOuter_self hx₀ y] at h; simpa using h

theorem matInner_projTangentPerp_left (x₀ : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projTangentPerp x₀ X) Y = matInner X (projTangentPerp x₀ Y) := by
  have hP : (1 - rankOneLift x₀)ᵀ = 1 - rankOneLift x₀ := by
    rw [transpose_sub, transpose_one, (isSymm_rankOneLift x₀).eq]
  simp only [matInner_def, projTangentPerp_def, transpose_mul, hP]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (1 - rankOneLift x₀)]
  simp only [Matrix.mul_assoc]
theorem matInner_projTangent_left (x₀ : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projTangent x₀ X) Y = matInner X (projTangent x₀ Y) := by
  have h1 : projTangent x₀ X = X - projTangentPerp x₀ X :=
    eq_sub_of_add_eq (add_projTangent_projTangentPerp x₀ X)
  have h2 : projTangent x₀ Y = Y - projTangentPerp x₀ Y :=
    eq_sub_of_add_eq (add_projTangent_projTangentPerp x₀ Y)
  rw [h1, h2, matInner_sub_left, matInner_sub_right, matInner_projTangentPerp_left]

@[simp, grind =] theorem projTangentPerp_idem {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    projTangentPerp x₀ (projTangentPerp x₀ X) = projTangentPerp x₀ X := by
  simp only [projTangentPerp_def]
  calc (1 - rankOneLift x₀) * ((1 - rankOneLift x₀) * X * (1 - rankOneLift x₀)) *
        (1 - rankOneLift x₀)
      = ((1 - rankOneLift x₀) * (1 - rankOneLift x₀)) * X *
          ((1 - rankOneLift x₀) * (1 - rankOneLift x₀)) := by noncomm_ring
    _ = (1 - rankOneLift x₀) * X * (1 - rankOneLift x₀) := by
        rw [one_sub_rankOneLift_mul_self hx₀]
@[simp, grind =] theorem projTangent_projTangentPerp {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) : projTangent x₀ (projTangentPerp x₀ X) = 0 := by
  have h := add_projTangent_projTangentPerp x₀ (projTangentPerp x₀ X)
  rw [projTangentPerp_idem hx₀ X] at h; simpa using h
@[simp, grind =] theorem projTangentPerp_projTangent {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) : projTangentPerp x₀ (projTangent x₀ X) = 0 := by
  have h : projTangent x₀ X = X - projTangentPerp x₀ X :=
    eq_sub_of_add_eq (add_projTangent_projTangentPerp x₀ X)
  rw [h, projTangentPerp_sub, projTangentPerp_idem hx₀, sub_self]
@[simp, grind =] theorem projTangent_idem {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) : projTangent x₀ (projTangent x₀ X) = projTangent x₀ X := by
  have h := add_projTangent_projTangentPerp x₀ (projTangent x₀ X)
  rwa [projTangentPerp_projTangent hx₀ X, add_zero] at h
@[simp, grind =] theorem matInner_projTangent_projTangentPerp {x₀ : Fin n → ℝ}
    (hx₀ : dotProduct x₀ x₀ = 1) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projTangent x₀ X) (projTangentPerp x₀ Y) = 0 := by
  rw [matInner_projTangent_left, projTangent_projTangentPerp hx₀, matInner_zero_right]
@[simp, grind =] theorem matInner_projTangentPerp_projTangent {x₀ : Fin n → ℝ}
    (hx₀ : dotProduct x₀ x₀ = 1) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projTangentPerp x₀ X) (projTangent x₀ Y) = 0 := by
  rw [matInner_comm, matInner_projTangent_projTangentPerp hx₀]

theorem matInner_decomp {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matInner X Y =
      matInner (projTangent x₀ X) (projTangent x₀ Y) +
        matInner (projTangentPerp x₀ X) (projTangentPerp x₀ Y) := by
  conv_lhs => rw [eq_projTangent_add_projTangentPerp x₀ X, eq_projTangent_add_projTangentPerp x₀ Y]
  rw [matInner_add_left, matInner_add_right, matInner_add_right,
    matInner_projTangent_projTangentPerp hx₀, matInner_projTangentPerp_projTangent hx₀,
    add_zero, zero_add]

/-- **Pythagorean identity** for `X = X_T + X_{T^\perp}`: `‖X‖_F² = ‖X_T‖_F² + ‖X_{T^\perp}‖_F²`. -/
theorem frobeniusNorm_sq_eq_projTangent_add_projTangentPerp {x₀ : Fin n → ℝ}
    (hx₀ : dotProduct x₀ x₀ = 1) (X : Matrix (Fin n) (Fin n) ℝ) :
    (frobeniusNorm X) ^ 2 =
      (frobeniusNorm (projTangent x₀ X)) ^ 2 +
        (frobeniusNorm (projTangentPerp x₀ X)) ^ 2 := by
  simp only [← matInner_self_eq_frobeniusNorm_sq]; exact matInner_decomp hx₀ X X

/-- Explicit squared Frobenius norm formula for `Y_T`: for symmetric `Y` and unit `x₀`,
`‖Y_T‖_F² = (x₀ᵀ Y x₀)² + 2 ‖(I - x₀ x₀ᵀ) Y x₀‖₂²`. -/
theorem frobeniusNorm_projTangent_sq_eq {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    (frobeniusNorm (projTangent x₀ Y)) ^ 2 =
      (dotProduct x₀ (Y.mulVec x₀)) ^ 2 +
        2 * dotProduct ((1 - rankOneLift x₀).mulVec (Y.mulVec x₀))
          ((1 - rankOneLift x₀).mulVec (Y.mulVec x₀)) := by
  set v : Fin n → ℝ := Y.mulVec x₀
  set α : ℝ := dotProduct x₀ v
  set y : Fin n → ℝ := v - ((1 / 2 : ℝ) * α) • x₀
  have hproj : projTangent x₀ Y = symOuter y x₀ := projTangent_eq_symOuter hY x₀
  have hw : (1 - rankOneLift x₀).mulVec v = v - α • x₀ := by
    rw [sub_mulVec, one_mulVec, rankOneLift_def, vecOuter_mulVec]
  have hy_dot_x₀ : dotProduct y x₀ = (1 / 2 : ℝ) * α := by
    simp only [y, sub_dotProduct, smul_dotProduct, smul_eq_mul, hx₀, mul_one, dotProduct_comm v x₀]
    ring
  have hy_dot_y : dotProduct y y = dotProduct v v - (3 / 4 : ℝ) * α ^ 2 := by
    simp only [y, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hx₀, dotProduct_comm v x₀, α]; ring
  have hw_dot_w : dotProduct (v - α • x₀) (v - α • x₀) = dotProduct v v - α ^ 2 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hx₀, dotProduct_comm v x₀, α]; ring
  rw [hproj, frobeniusNorm_symOuter_sq, hx₀, hy_dot_y, hy_dot_x₀, hw, hw_dot_w]; ring

/-- Positive-semidefiniteness inheritance on `T^\perp`: if `X ⪰ 0`, then `X_{T^\perp} ⪰ 0`. -/
theorem posSemidef_projTangentPerp {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef)
    (x₀ : Fin n → ℝ) : (projTangentPerp x₀ X).PosSemidef := by
  have hXsymm : X.IsSymm := isSymm_of_isHermitian hX.isHermitian
  have hHerm : (projTangentPerp x₀ X).IsHermitian :=
    isHermitian_of_isSymm (isSymm_projTangentPerp hXsymm x₀)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u ↦ ?_
  have hP : (1 - rankOneLift x₀)ᵀ = 1 - rankOneLift x₀ := by
    rw [transpose_sub, transpose_one, (isSymm_rankOneLift x₀).eq]
  rw [star_trivial, projTangentPerp_def, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, hP]
  exact hX.dotProduct_mulVec_nonneg ((1 - rankOneLift x₀).mulVec u)

@[simp, grind =] theorem projTangentPerp_sub_rankOneLift {x₀ : Fin n → ℝ}
    (hx₀ : dotProduct x₀ x₀ = 1) (X : Matrix (Fin n) (Fin n) ℝ) :
    projTangentPerp x₀ (X - rankOneLift x₀) = projTangentPerp x₀ X := by
  rw [projTangentPerp_sub, projTangentPerp_rankOneLift hx₀, sub_zero]
theorem posSemidef_projTangentPerp_sub_rankOneLift {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    (projTangentPerp x₀ (X - rankOneLift x₀)).PosSemidef := by
  rw [projTangentPerp_sub_rankOneLift hx₀]; exact posSemidef_projTangentPerp hX x₀
theorem trace_projTangentPerp_eq_matInner {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (projTangentPerp x₀ X) =
      matInner (projTangentPerp x₀ 1) (projTangentPerp x₀ X) := by
  rw [matInner_projTangentPerp_left, projTangentPerp_idem hx₀, matInner_one_left]
theorem trace_projTangent_eq_matInner {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (projTangent x₀ X) = matInner (projTangent x₀ 1) (projTangent x₀ X) := by
  rw [matInner_projTangent_left, projTangent_idem hx₀, matInner_one_left]

/-- **Pinching identity** on `T_{x₀} ⊕ T_{x₀}^\perp`: for `X ⪰ 0`, unit `x₀`, `X₀ = x₀ x₀ᵀ`, and
`H = X - X₀`, `‖X‖₁ - ‖X₀‖₁ = ⟨I_T, H_T⟩ + ‖H_{T^\perp}‖₁`. -/
theorem traceNorm_sub_traceNorm_rankOneLift_eq {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    Matrix.traceNorm X - Matrix.traceNorm (rankOneLift x₀) =
      matInner (projTangent x₀ 1) (projTangent x₀ (X - rankOneLift x₀)) +
        Matrix.traceNorm (projTangentPerp x₀ (X - rankOneLift x₀)) := by
  set H := X - rankOneLift x₀
  have htrPerp : Matrix.traceNorm (projTangentPerp x₀ H) = Matrix.trace (projTangentPerp x₀ H) :=
    (posSemidef_projTangentPerp_sub_rankOneLift hX hx₀).traceNorm_eq_trace_real
  rw [hX.traceNorm_eq_trace_real, (posSemidef_rankOneLift x₀).traceNorm_eq_trace_real,
    htrPerp, ← trace_sub]
  change Matrix.trace H =
    matInner (projTangent x₀ 1) (projTangent x₀ H) + Matrix.trace (projTangentPerp x₀ H)
  conv_lhs => rw [eq_projTangent_add_projTangentPerp x₀ H]
  rw [trace_add, trace_projTangent_eq_matInner hx₀ H]

/-- **Pinching inequality**: for `X ⪰ 0`, unit `x₀`, `X₀ = x₀ x₀ᵀ`, and `H = X - X₀`,
`‖X₀‖₁ - ‖X‖₁ ≤ ‖H_T‖_F - ‖H_{T^\perp}‖₁`. -/
theorem traceNorm_rankOneLift_sub_traceNorm_le {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    Matrix.traceNorm (rankOneLift x₀) - Matrix.traceNorm X ≤
      frobeniusNorm (projTangent x₀ (X - rankOneLift x₀)) -
        Matrix.traceNorm (projTangentPerp x₀ (X - rankOneLift x₀)) := by
  have hid := traceNorm_sub_traceNorm_rankOneLift_eq hX hx₀
  have hcs := abs_matInner_le_frobeniusNorm (projTangent x₀ 1) (projTangent x₀ (X - rankOneLift x₀))
  have hnorm1 : frobeniusNorm (projTangent x₀ 1) = 1 := by
    rw [projTangent_one hx₀, frobeniusNorm_rankOneLift_eq_dotProduct, hx₀]
  rw [hnorm1, one_mul] at hcs; linarith [(neg_le_abs _).trans hcs]

/-- **Pinching operator norm inequalities** (Eq. (12)):
for unit `x₀` (`x₀ ⬝ᵥ x₀ = 1`), `‖X_T‖ ≤ 2 ‖X‖` and `‖X_{T^\perp}‖ ≤ ‖X‖`. -/
theorem spectralNorm_projTangent_le {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (projTangent x₀ X) ≤ 2 * spectralNorm X := by
  rw [projTangent_eq_mul_add_one_sub_mul]
  have h1 : spectralNorm (rankOneLift x₀ * X) ≤ spectralNorm X :=
    (spectralNorm_mul_le _ _).trans (mul_le_of_le_one_left (spectralNorm_nonneg X)
      (spectralNorm_rankOneLift_le_one hx₀))
  have h2 : spectralNorm ((1 - rankOneLift x₀) * X * rankOneLift x₀) ≤ spectralNorm X := by
    calc spectralNorm ((1 - rankOneLift x₀) * X * rankOneLift x₀)
        ≤ spectralNorm ((1 - rankOneLift x₀) * X) * spectralNorm (rankOneLift x₀) :=
          spectralNorm_mul_le _ _
      _ ≤ (spectralNorm (1 - rankOneLift x₀) * spectralNorm X) * 1 :=
          mul_le_mul (spectralNorm_mul_le _ _) (spectralNorm_rankOneLift_le_one hx₀)
            (spectralNorm_nonneg _) (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
      _ ≤ (1 * spectralNorm X) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (spectralNorm_one_sub_rankOneLift_le_one hx₀)
              (spectralNorm_nonneg X))
            zero_le_one
      _ = spectralNorm X := by ring
  exact (spectralNorm_add_le _ _).trans (by linarith)
theorem spectralNorm_projTangentPerp_le {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (projTangentPerp x₀ X) ≤ spectralNorm X := by
  rw [projTangentPerp_def]
  calc spectralNorm ((1 - rankOneLift x₀) * X * (1 - rankOneLift x₀))
      ≤ spectralNorm ((1 - rankOneLift x₀) * X) * spectralNorm (1 - rankOneLift x₀) :=
        spectralNorm_mul_le _ _
    _ ≤ (spectralNorm (1 - rankOneLift x₀) * spectralNorm X) * 1 :=
        mul_le_mul (spectralNorm_mul_le _ _) (spectralNorm_one_sub_rankOneLift_le_one hx₀)
          (spectralNorm_nonneg _) (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
    _ ≤ (1 * spectralNorm X) * 1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (spectralNorm_one_sub_rankOneLift_le_one hx₀)
            (spectralNorm_nonneg X))
          zero_le_one
    _ = spectralNorm X := by ring

/-- For any symmetric matrix `X` of rank at most `k`, `‖X‖_F ≤ √k * ‖X‖`. -/
theorem frobeniusNorm_le_sqrt_rank_mul_spectralNorm {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) {k : ℕ} (hrk : X.rank ≤ k) :
    frobeniusNorm X ≤ Real.sqrt k * spectralNorm X := by
  have hHerm : X.IsHermitian := isHermitian_of_isSymm hX
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ hHerm.eigenvalues i ≠ 0
  have hcard : S.card ≤ k := by
    have hr := hHerm.rank_eq_card_non_zero_eigs; rw [Fintype.card_subtype] at hr; exact hr ▸ hrk
  have heig_le : ∀ i : Fin n, (hHerm.eigenvalues i) ^ 2 ≤ (spectralNorm X) ^ 2 := fun i ↦ by
    have h1 := abs_dotProduct_mulVec_le_spectralNorm X ⇑(hHerm.eigenvectorBasis i)
    rw [hHerm.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
      dotProduct_eigenvectorBasis_self hHerm i, mul_one, mul_one] at h1
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsum_eq : ∑ i : Fin n, (hHerm.eigenvalues i) ^ 2 = ∑ i ∈ S, (hHerm.eigenvalues i) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
  have hsq : (frobeniusNorm X) ^ 2 ≤ (Real.sqrt k * spectralNorm X) ^ 2 := by
    calc (frobeniusNorm X) ^ 2
        = ∑ i ∈ S, (hHerm.eigenvalues i) ^ 2 := by
          rw [isHermitian_frobeniusNorm_sq_eq_sum_eigenvalues_sq hHerm, hsum_eq]
      _ ≤ ∑ _ ∈ S, (spectralNorm X) ^ 2 := Finset.sum_le_sum fun i _ ↦ heig_le i
      _ = (S.card : ℝ) * (spectralNorm X) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (k : ℝ) * (spectralNorm X) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
      _ = (Real.sqrt k * spectralNorm X) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (spectralNorm_nonneg X))

/-- Spectral-norm closeness on `T_{x₀}^\perp` implies quadratic-form lower bound on `x₀^\perp`. -/
theorem quadForm_ge_of_spectralNorm_projTangentPerp_sub_le {x₀ : Fin n → ℝ}
    (Y : Matrix (Fin n) (Fin n) ℝ) {c ε : ℝ}
    (hspec : spectralNorm (projTangentPerp x₀ Y - c • (1 - rankOneLift x₀)) ≤ ε) :
    ∀ u : Fin n → ℝ, dotProduct u x₀ = 0 →
      (c - ε) * dotProduct u u ≤ dotProduct u (Y.mulVec u) := by
  intro u hu
  have hP_u : (1 - rankOneLift x₀).mulVec u = u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, rankOneLift_def, vecOuter_mulVec,
      dotProduct_comm x₀ u, hu, zero_smul, sub_zero]
  have hY_perp : dotProduct u ((projTangentPerp x₀ Y).mulVec u) = dotProduct u (Y.mulVec u) := by
    have hPt : (1 - rankOneLift x₀)ᵀ = 1 - rankOneLift x₀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, (isSymm_rankOneLift x₀).eq]
    rw [projTangentPerp_def, ← Matrix.mulVec_mulVec, hP_u,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt, hP_u]
  have hI_perp : dotProduct u ((c • (1 - rankOneLift x₀)).mulVec u) = c * dotProduct u u := by
    rw [Matrix.smul_mulVec, hP_u, dotProduct_smul, smul_eq_mul]
  have hdiff := abs_dotProduct_mulVec_sub_le_spectralNorm
    (projTangentPerp x₀ Y) (c • (1 - rankOneLift x₀)) u
  rw [hY_perp, hI_perp] at hdiff
  have hle : |c * dotProduct u u - dotProduct u (Y.mulVec u)| ≤ ε * dotProduct u u := by
    rw [abs_sub_comm]
    exact hdiff.trans (mul_le_mul_of_nonneg_right hspec (dotProduct_self_nonneg u))
  linarith [(le_abs_self _).trans hle]

/-! ### 3. Measurement Operator `\mathcal{A}`, Adjoint `\mathcal{A}^*`, and Robust-PhaseLift -/

/-- The quadratic phase-retrieval measurement operator `\mathcal{A}(X)ᵢ = aᵢᵀ X aᵢ`. -/
def measureOp (a : Fin m → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Fin m → ℝ :=
  fun i ↦ dotProduct (a i) (X.mulVec (a i))
theorem measureOp_def (a : Fin m → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    measureOp a X = fun i ↦ dotProduct (a i) (X.mulVec (a i)) := by rfl
@[simp, grind =] theorem measureOp_apply (a : Fin m → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
    measureOp a X i = dotProduct (a i) (X.mulVec (a i)) := by rfl
theorem measureOp_eq_matInner (a : Fin m → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
    measureOp a X i = matInner X (rankOneLift (a i)) := (matInner_rankOneLift X (a i)).symm
@[simp, grind =] theorem measureOp_neg (a : Fin m → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    measureOp a (-X) = -measureOp a X := by
  ext i; simp [measureOp, Matrix.neg_mulVec, dotProduct_neg]
theorem measureOp_add (a : Fin m → Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    measureOp a (X + Y) = measureOp a X + measureOp a Y := by
  ext i; simp [measureOp, Matrix.add_mulVec, dotProduct_add]
theorem measureOp_sub (a : Fin m → Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    measureOp a (X - Y) = measureOp a X - measureOp a Y := by
  ext i; simp [measureOp, Matrix.sub_mulVec, dotProduct_sub]
theorem measureOp_rankOneLift (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    measureOp a (rankOneLift x) i = (dotProduct (a i) x) ^ 2 := by
  rw [measureOp_apply, rankOneLift_def, vecOuter_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x (a i), sq]
theorem measureOp_symOuter (a : Fin m → Fin n → ℝ) (x y : Fin n → ℝ) (i : Fin m) :
    measureOp a (symOuter x y) i = 2 * (dotProduct (a i) x * dotProduct (a i) y) := by
  rw [measureOp_apply, symOuter_def, Matrix.add_mulVec, vecOuter_mulVec, vecOuter_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm x (a i), dotProduct_comm y (a i)]; ring

/-- The restricted measurement operator `\mathcal{A}_S(X)` and `\ell_1` measurement norms
`‖\mathcal{A}_S(X)‖₁`, `‖\mathcal{A}(X)‖₁`. -/
def measureOpOn (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (X : Matrix (Fin n) (Fin n) ℝ) :
    Fin m → ℝ := fun i ↦ if i ∈ S then measureOp a X i else 0
theorem measureOpOn_def (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    measureOpOn a S X = fun i ↦ if i ∈ S then measureOp a X i else 0 := by rfl
@[simp, grind =] theorem measureOpOn_apply (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
    measureOpOn a S X i = if i ∈ S then measureOp a X i else 0 := by rfl
/-- The restricted `\ell_1` measurement norm `‖\mathcal{A}_S(X)‖₁ = ∑_{i ∈ S} |aᵢᵀ X aᵢ|`. -/
def measureL1On (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i ∈ S, |measureOp a X i|
theorem measureL1On_def (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (X : Matrix (Fin n) (Fin n) ℝ) : measureL1On a S X = ∑ i ∈ S, |measureOp a X i| := by rfl
theorem measureL1On_eq_vecL1On (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (X : Matrix (Fin n) (Fin n) ℝ) : measureL1On a S X = vecL1On S (measureOp a X) := by rfl
/-- The total `\ell_1` measurement norm `‖\mathcal{A}(X)‖₁ = ∑ᵢ |aᵢᵀ X aᵢ|`. -/
def measureL1 (a : Fin m → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, |measureOp a X i|
theorem measureL1_def (a : Fin m → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    measureL1 a X = ∑ i : Fin m, |measureOp a X i| := by rfl
theorem measureL1_eq_vecL1 (a : Fin m → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    measureL1 a X = vecL1 (measureOp a X) := by rfl
theorem measureL1On_add_compl (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    measureL1On a S X + measureL1On a Sᶜ X = measureL1 a X := vecL1On_add_compl S (measureOp a X)
@[simp, grind =] theorem measureL1On_neg (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (X : Matrix (Fin n) (Fin n) ℝ) : measureL1On a S (-X) = measureL1On a S X := by
  rw [measureL1On_eq_vecL1On, measureOp_neg, vecL1On_neg, ← measureL1On_eq_vecL1On]
theorem measureL1On_add_le (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    measureL1On a S (X + Y) ≤ measureL1On a S X + measureL1On a S Y := by
  rw [measureL1On_eq_vecL1On, measureOp_add]; exact vecL1On_add_le S (measureOp a X) (measureOp a Y)
theorem measureL1On_sub_le (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    measureL1On a S (X - Y) ≤ measureL1On a S X + measureL1On a S Y := by
  simpa [sub_eq_add_neg] using measureL1On_add_le a S X (-Y)
theorem measureL1On_symOuter (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (x y : Fin n → ℝ) :
    measureL1On a S (symOuter x y) = 2 * ∑ i ∈ S, |dotProduct (a i) x * dotProduct (a i) y| := by
  simp only [measureL1On, measureOp_symOuter, abs_mul, abs_of_pos (zero_lt_two' ℝ),
    ← Finset.mul_sum]
theorem div_m_measureL1On_symOuter (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (x y : Fin n → ℝ) :
    (1 / (m : ℝ)) * measureL1On a S (symOuter x y) =
      (2 / (m : ℝ)) * ∑ i ∈ S, |dotProduct (a i) x * dotProduct (a i) y| := by
  rw [measureL1On_symOuter]; ring
theorem measureL1_symOuter (a : Fin m → Fin n → ℝ) (x y : Fin n → ℝ) :
    measureL1 a (symOuter x y) = 2 * ∑ i : Fin m, |dotProduct (a i) x * dotProduct (a i) y| :=
  measureL1On_symOuter a Finset.univ x y

/-- The restricted adjoint operator `\mathcal{A}_S^*(w) = ∑_{i ∈ S} wᵢ aᵢ aᵢᵀ`. -/
def measureAdjointOn (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (w : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := ∑ i ∈ S, w i • rankOneLift (a i)
theorem measureAdjointOn_def (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (w : Fin m → ℝ) :
    measureAdjointOn a S w = ∑ i ∈ S, w i • rankOneLift (a i) := by rfl
/-- The full adjoint operator `\mathcal{A}^*(w) = ∑_{i=1}^m wᵢ aᵢ aᵢᵀ`. -/
def measureAdjoint (a : Fin m → Fin n → ℝ) (w : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin m, w i • rankOneLift (a i)
theorem measureAdjoint_def (a : Fin m → Fin n → ℝ) (w : Fin m → ℝ) :
    measureAdjoint a w = ∑ i : Fin m, w i • rankOneLift (a i) := by rfl
theorem isSymm_measureAdjointOn (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (w : Fin m → ℝ) :
    (measureAdjointOn a S w).IsSymm := by
  rw [Matrix.IsSymm, measureAdjointOn_def, transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [transpose_smul, (isSymm_rankOneLift (a i)).eq]
theorem isSymm_measureAdjoint (a : Fin m → Fin n → ℝ) (w : Fin m → ℝ) :
    (measureAdjoint a w).IsSymm := isSymm_measureAdjointOn a Finset.univ w
theorem sum_measureOp_mul_eq_matInner_measureAdjointOn (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin m → ℝ) :
    ∑ i ∈ S, measureOp a X i * w i = matInner X (measureAdjointOn a S w) := by
  have h1 : ∀ i ∈ S, measureOp a X i * w i = matInner X (w i • rankOneLift (a i)) := by
    intro i _; rw [measureOp_eq_matInner, matInner_smul_right, mul_comm]
  rw [Finset.sum_congr rfl h1, measureAdjointOn_def]
  simp only [matInner_def, Matrix.mul_sum, Matrix.trace_sum]
theorem dotProduct_measureOp_eq_matInner_measureAdjoint (a : Fin m → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin m → ℝ) :
    dotProduct (measureOp a X) w = matInner X (measureAdjoint a w) :=
  sum_measureOp_mul_eq_matInner_measureAdjointOn a Finset.univ X w

/-- `X_hat` is a global minimizer of `\min_{X ⪰ 0} ‖\mathcal{A}(X) - b‖₁`. -/
def IsRobustPhaseLiftMinimizer (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X_hat.PosSemidef ∧
    ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
      vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a X - b)
theorem isRobustPhaseLiftMinimizer_def (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    IsRobustPhaseLiftMinimizer a b X_hat ↔ X_hat.PosSemidef ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
        vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a X - b) := Iff.rfl
@[simp, grind =] theorem isRobustPhaseLiftMinimizer_iff {a : Fin m → Fin n → ℝ}
    {b : Fin m → ℝ} {X_hat : Matrix (Fin n) (Fin n) ℝ} :
    IsRobustPhaseLiftMinimizer a b X_hat ↔ X_hat.PosSemidef ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
        vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a X - b) := Iff.rfl

/-- `X_hat ⪰ 0` achieves objective value at most that of `X₀ = x₀ x₀ᵀ`. -/
def IsRobustPhaseLiftSuboptimal (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) (X_hat : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X_hat.PosSemidef ∧ vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b)
theorem isRobustPhaseLiftSuboptimal_def (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    IsRobustPhaseLiftSuboptimal a b x₀ X_hat ↔ X_hat.PosSemidef ∧
      vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b) := Iff.rfl
@[simp, grind =] theorem isRobustPhaseLiftSuboptimal_iff {a : Fin m → Fin n → ℝ}
    {b : Fin m → ℝ} {x₀ : Fin n → ℝ} {X_hat : Matrix (Fin n) (Fin n) ℝ} :
    IsRobustPhaseLiftSuboptimal a b x₀ X_hat ↔ X_hat.PosSemidef ∧
      vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b) := Iff.rfl
theorem IsRobustPhaseLiftMinimizer.isRobustPhaseLiftSuboptimal
    {a : Fin m → Fin n → ℝ} {b : Fin m → ℝ} {X_hat : Matrix (Fin n) (Fin n) ℝ}
    (h : IsRobustPhaseLiftMinimizer a b X_hat) (x₀ : Fin n → ℝ) :
    IsRobustPhaseLiftSuboptimal a b x₀ X_hat :=
  ⟨h.1, h.2 (rankOneLift x₀) (posSemidef_rankOneLift x₀)⟩

/-! ### 4. `\ell_1/\ell_2`-RIP and `s`-Robust Outlier Bound Condition (`s`-ROBC) -/

/-- Mixed-norm `\ell_1/\ell_2`-restricted isometry property of rank bound `k` with constants
`(c₁, c₂)`: for all symmetric matrices `X` of rank at most `k`,
`c₁ ‖X‖_F ≤ \frac{1}{m} ‖\mathcal{A}(X)‖₁ ≤ c₂ ‖X‖_F`. -/
def HasL1L2RIP (a : Fin m → Fin n → ℝ) (k : ℕ) (c₁ c₂ : ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → X.rank ≤ k →
    c₁ * frobeniusNorm X ≤ (1 / (m : ℝ)) * measureL1 a X ∧
      (1 / (m : ℝ)) * measureL1 a X ≤ c₂ * frobeniusNorm X
theorem hasL1L2RIP_def (a : Fin m → Fin n → ℝ) (k : ℕ) (c₁ c₂ : ℝ) :
    HasL1L2RIP a k c₁ c₂ ↔ ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → X.rank ≤ k →
      c₁ * frobeniusNorm X ≤ (1 / (m : ℝ)) * measureL1 a X ∧
        (1 / (m : ℝ)) * measureL1 a X ≤ c₂ * frobeniusNorm X := Iff.rfl
@[simp, grind =] theorem hasL1L2RIP_iff {a : Fin m → Fin n → ℝ} {k : ℕ} {c₁ c₂ : ℝ} :
    HasL1L2RIP a k c₁ c₂ ↔ ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → X.rank ≤ k →
      c₁ * frobeniusNorm X ≤ (1 / (m : ℝ)) * measureL1 a X ∧
        (1 / (m : ℝ)) * measureL1 a X ≤ c₂ * frobeniusNorm X := Iff.rfl

/-- One-sided upper nuclear-norm bound `\frac{1}{m} ‖\mathcal{A}(X)‖₁ ≤ C₀ ‖X‖₁` for all symmetric
matrices `X`. -/
def HasUpperNuclearRIP (a : Fin m → Fin n → ℝ) (C₀ : ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm →
    (1 / (m : ℝ)) * measureL1 a X ≤ C₀ * Matrix.traceNorm X
theorem hasUpperNuclearRIP_def (a : Fin m → Fin n → ℝ) (C₀ : ℝ) :
    HasUpperNuclearRIP a C₀ ↔ ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm →
      (1 / (m : ℝ)) * measureL1 a X ≤ C₀ * Matrix.traceNorm X := Iff.rfl
@[simp, grind =] theorem hasUpperNuclearRIP_iff {a : Fin m → Fin n → ℝ} {C₀ : ℝ} :
    HasUpperNuclearRIP a C₀ ↔ ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm →
      (1 / (m : ℝ)) * measureL1 a X ≤ C₀ * Matrix.traceNorm X := Iff.rfl

/-- One-sided upper nuclear-norm bound `\frac{1}{m} ‖\mathcal{A}(X)‖₁ ≤ C₀ ‖X‖₁` for all positive
semidefinite matrices `X`. -/
def HasPSDUpperNuclearRIP (a : Fin m → Fin n → ℝ) (C₀ : ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
    (1 / (m : ℝ)) * measureL1 a X ≤ C₀ * Matrix.traceNorm X
theorem hasPSDUpperNuclearRIP_def (a : Fin m → Fin n → ℝ) (C₀ : ℝ) :
    HasPSDUpperNuclearRIP a C₀ ↔ ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
      (1 / (m : ℝ)) * measureL1 a X ≤ C₀ * Matrix.traceNorm X := Iff.rfl
@[simp, grind =] theorem hasPSDUpperNuclearRIP_iff {a : Fin m → Fin n → ℝ} {C₀ : ℝ} :
    HasPSDUpperNuclearRIP a C₀ ↔ ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
      (1 / (m : ℝ)) * measureL1 a X ≤ C₀ * Matrix.traceNorm X := Iff.rfl
theorem HasUpperNuclearRIP.hasPSDUpperNuclearRIP {a : Fin m → Fin n → ℝ} {C₀ : ℝ}
    (h : HasUpperNuclearRIP a C₀) : HasPSDUpperNuclearRIP a C₀ :=
  fun X hX ↦ h X (isSymm_of_isHermitian hX.isHermitian)

/-- The `s`-robust outlier bound condition (`s`-ROBC) on `U ⊆ Matrix (Fin n) (Fin n) ℝ` with
constant `c`: for all `X ∈ U` and all `S ⊆ [m]` with `|S| ≤ s m`,
`c ‖X‖_F ≤ \frac{1}{m} (‖\mathcal{A}_{S^c}(X)‖₁ - ‖\mathcal{A}_S(X)‖₁)`. -/
def HasROBCOn (a : Fin m → Fin n → ℝ) (U : Set (Matrix (Fin n) (Fin n) ℝ)) (s c : ℝ) : Prop :=
  ∀ X ∈ U, ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
    c * frobeniusNorm X ≤ (1 / (m : ℝ)) * (measureL1On a Sᶜ X - measureL1On a S X)
theorem hasROBCOn_def (a : Fin m → Fin n → ℝ) (U : Set (Matrix (Fin n) (Fin n) ℝ)) (s c : ℝ) :
    HasROBCOn a U s c ↔ ∀ X ∈ U, ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
      c * frobeniusNorm X ≤
        (1 / (m : ℝ)) * (measureL1On a Sᶜ X - measureL1On a S X) := Iff.rfl
@[simp, grind =] theorem hasROBCOn_iff {a : Fin m → Fin n → ℝ}
    {U : Set (Matrix (Fin n) (Fin n) ℝ)} {s c : ℝ} :
    HasROBCOn a U s c ↔ ∀ X ∈ U, ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
      c * frobeniusNorm X ≤
        (1 / (m : ℝ)) * (measureL1On a Sᶜ X - measureL1On a S X) := Iff.rfl
theorem HasROBCOn.mono_set {a : Fin m → Fin n → ℝ} {U V : Set (Matrix (Fin n) (Fin n) ℝ)}
    {s c : ℝ} (hUV : U ⊆ V) (h : HasROBCOn a V s c) : HasROBCOn a U s c := fun X hX ↦ h X (hUV hX)

/-- Uniform `s`-robust outlier bound condition on the symmetric bilinear cone `bilinearCone n`. -/
def HasROBC (a : Fin m → Fin n → ℝ) (s c : ℝ) : Prop := HasROBCOn a (bilinearCone n) s c
theorem hasROBC_def (a : Fin m → Fin n → ℝ) (s c : ℝ) :
    HasROBC a s c ↔ HasROBCOn a (bilinearCone n) s c := Iff.rfl
@[simp, grind =] theorem hasROBC_iff {a : Fin m → Fin n → ℝ} {s c : ℝ} :
    HasROBC a s c ↔ HasROBCOn a (bilinearCone n) s c := Iff.rfl
/-- Non-uniform `s`-robust outlier bound condition on the tangent space `tangentSpace x₀`. -/
def HasTangentROBC (a : Fin m → Fin n → ℝ) (x₀ : Fin n → ℝ) (s c : ℝ) : Prop :=
  HasROBCOn a (tangentSpace x₀) s c
theorem hasTangentROBC_def (a : Fin m → Fin n → ℝ) (x₀ : Fin n → ℝ) (s c : ℝ) :
    HasTangentROBC a x₀ s c ↔ HasROBCOn a (tangentSpace x₀) s c := Iff.rfl
@[simp, grind =] theorem hasTangentROBC_iff {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ} {s c : ℝ} :
    HasTangentROBC a x₀ s c ↔ HasROBCOn a (tangentSpace x₀) s c := Iff.rfl
theorem HasROBC.hasTangentROBC {a : Fin m → Fin n → ℝ} {s c : ℝ} (h : HasROBC a s c)
    (x₀ : Fin n → ℝ) : HasTangentROBC a x₀ s c :=
  h.mono_set (tangentSpace_subset_bilinearCone x₀)


end Papers.arxiv_2311_13219
end
