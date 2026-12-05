module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Crapis, Ciamac C. Moallemi, Shouqiao
   Wang, "Optimal Dynamic Fees for Blockchain Resources", arXiv:2309.12735v1,
   https://arxiv.org/abs/2309.12735v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12735.RegularizedPolicy
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Matrix

/-!
# Backward Riccati Recursion and Infinite-Horizon Quadratic Limit

Euclidean/Frobenius norm helpers, Loewner order lemmas, finite-horizon backward Riccati
coefficients $(Q_{k,K}, R_{k,K}, \tau_{k,K})$ from Appendix A Lemma 1, and $K \to \infty$
convergence $Q_{k,K} \to Q_k$ with its
infinite-horizon Riccati equation and positive definiteness $Q_k \succ 0$ for Section 3.2
Theorem 2 from Crapis, Moallemi, and Wang (2023), *Optimal
Dynamic Fees for Blockchain Resources*.

## Main declarations

- `Papers.arxiv_2309_12735.vecNorm`, `Papers.arxiv_2309_12735.matFrobSq`,
  `Papers.arxiv_2309_12735.matFrobNorm`,
  `Papers.arxiv_2309_12735.matFrobNorm_transpose_le_of_mulVec_le`: Euclidean and Frobenius norm
  helpers for uniform Riccati bounds.
- `Papers.arxiv_2309_12735.posSemidef_inv_sub_inv`, `Papers.arxiv_2309_12735.lindyQStep_mono`,
  `Papers.arxiv_2309_12735.lindyQStep_le_smul_one`,
  `Papers.arxiv_2309_12735.vecNormSq_smul_inv_lindyHessian_mulVec_le`,
  `Papers.arxiv_2309_12735.lindyQStep_zero_ge_smul_one`: Loewner monotonicity and contraction
  estimates for the backward Riccati operator.
- `Papers.arxiv_2309_12735.lindyQHorizon`, `Papers.arxiv_2309_12735.lindyRHorizon`,
  `Papers.arxiv_2309_12735.lindyTauHorizon`,
  `Papers.arxiv_2309_12735.posSemidef_lindyQHorizon`,
  `Papers.arxiv_2309_12735.posSemidef_lindyQHorizon_sub_of_le`: finite-horizon backward Riccati
  coefficients $(Q_{k,K}, R_{k,K}, \tau_{k,K})$ and Loewner monotonicity in $K$.
- `Papers.arxiv_2309_12735.lindyQLimit`, `Papers.arxiv_2309_12735.tendsto_lindyQHorizon`,
  `Papers.arxiv_2309_12735.posSemidef_lindyQLimit`,
  `Papers.arxiv_2309_12735.lindyQLimit_eq_lindyQStep`,
  `Papers.arxiv_2309_12735.posDef_lindyQLimit`: $K \to \infty$ limit $Q_k$, infinite-horizon
  Riccati equation, and positive definiteness $Q_k \succ 0$.
-/

public section

namespace Papers.arxiv_2309_12735

open Matrix Filter Topology

/-! ### Elementary Quadratic Form, Frobenius Norm, and Loewner Order Lemmas -/

section QuadraticAndLoewnerHelpers
variable {ι : Type*} [Fintype ι]

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h' : |a| ≤ b := by
    rw [← Real.sqrt_sq (abs_nonneg a), ← Real.sqrt_sq hb, sq_abs]
    exact Real.sqrt_le_sqrt h
  exact (le_abs_self a).trans h'

/-- Euclidean $\ell_2$ norm $\|v\|_2 = \sqrt{\|v\|_2^2}$ on `ι → ℝ`. -/
noncomputable def vecNorm (v : ι → ℝ) : ℝ := Real.sqrt (vecNormSq v)

/-- Nonnegativity of `vecNorm`. -/
theorem vecNorm_nonneg (v : ι → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

/-- Squaring `vecNorm` recovers `vecNormSq`. -/
theorem vecNorm_sq (v : ι → ℝ) : (vecNorm v) ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)

/-- The Euclidean norm of the zero vector is `0`. -/
theorem vecNorm_zero : vecNorm (0 : ι → ℝ) = 0 := by
  simp only [vecNorm, vecNormSq_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    Real.sqrt_zero]

private lemma dotProduct_sq_le_vecNormSq_mul (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ vecNormSq u * vecNormSq v := by
  simpa only [dotProduct, vecNormSq_apply, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Cauchy–Schwarz inequality $|u \cdot v| \le \|u\|_2 \|v\|_2$. -/
theorem abs_dotProduct_le_vecNorm_mul (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  refine le_of_sq_le_sq_of_nonneg (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)) ?_
  rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]
  exact dotProduct_sq_le_vecNormSq_mul u v

/-- Parallelogram upper bound $\|u + v\|_2^2 \le 2 \|u\|_2^2 + 2 \|v\|_2^2$. -/
theorem vecNormSq_add_le (u v : ι → ℝ) :
    vecNormSq (u + v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  have hsub : 0 ≤ vecNormSq (u - v) := vecNormSq_nonneg (u - v)
  have hpar : vecNormSq (u + v) + vecNormSq (u - v) = 2 * vecNormSq u + 2 * vecNormSq v := by
    simp only [vecNormSq_apply, Pi.add_apply, Pi.sub_apply]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- Triangle inequality for `vecNorm`. -/
theorem vecNorm_add_le (u v : ι → ℝ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  refine le_of_sq_le_sq_of_nonneg (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)) ?_
  have hdot : u ⬝ᵥ v ≤ vecNorm u * vecNorm v :=
    (le_abs_self _).trans (abs_dotProduct_le_vecNorm_mul u v)
  have hexp : vecNormSq (u + v) = vecNormSq u + 2 * (u ⬝ᵥ v) + vecNormSq v := by
    rw [vecNormSq_def, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm v u, ← vecNormSq_def, ← vecNormSq_def]
    ring
  rw [vecNorm_sq, hexp, add_sq, vecNorm_sq, vecNorm_sq]
  linarith

/-- Triangle inequality for vector subtraction in `vecNorm`. -/
theorem vecNorm_sub_le (u v : ι → ℝ) : vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  have hneg : vecNorm (-v) = vecNorm v := by simp only [vecNorm, vecNormSq_neg]
  simpa only [sub_eq_add_neg, hneg] using vecNorm_add_le u (-v)

/-- Scaling identity $\|c v\|_2^2 = c^2 \|v\|_2^2$. -/
theorem vecNormSq_smul (c : ℝ) (v : ι → ℝ) :
    vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
  simp only [vecNormSq_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Each coordinate magnitude is bounded by `vecNorm`. -/
theorem abs_apply_le_vecNorm (v : ι → ℝ) (i : ι) : |v i| ≤ vecNorm v := by
  refine le_of_sq_le_sq_of_nonneg (vecNorm_nonneg v) ?_
  rw [sq_abs, vecNorm_sq, vecNormSq_apply]
  calc
    (v i) ^ 2 = v i * v i := sq (v i)
    _ ≤ ∑ j : ι, v j * v j :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)

/-- Squared Frobenius norm $\|M\|_F^2 = \sum_{i,j} M_{ij}^2$ on `Matrix ι ι ℝ`. -/
def matFrobSq (M : Matrix ι ι ℝ) : ℝ := ∑ i : ι, ∑ j : ι, (M i j) ^ 2

/-- Sum-of-squares expansion of `matFrobSq`. -/
theorem matFrobSq_eq_sum (M : Matrix ι ι ℝ) :
    matFrobSq M = ∑ i : ι, ∑ j : ι, (M i j) ^ 2 := by rfl

/-- Frobenius norm $\|M\|_F = \sqrt{\sum_{i,j} M_{ij}^2}$ on `Matrix ι ι ℝ`. -/
noncomputable def matFrobNorm (M : Matrix ι ι ℝ) : ℝ := Real.sqrt (matFrobSq M)

/-- Nonnegativity of `matFrobSq`. -/
theorem matFrobSq_nonneg (M : Matrix ι ι ℝ) : 0 ≤ matFrobSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `matFrobNorm`. -/
theorem matFrobNorm_nonneg (M : Matrix ι ι ℝ) : 0 ≤ matFrobNorm M := Real.sqrt_nonneg _

/-- Squaring `matFrobNorm` recovers `matFrobSq`. -/
theorem matFrobNorm_sq (M : Matrix ι ι ℝ) : (matFrobNorm M) ^ 2 = matFrobSq M :=
  Real.sq_sqrt (matFrobSq_nonneg M)

/-- The squared Frobenius norm of the zero matrix is `0`. -/
theorem matFrobSq_zero : matFrobSq (0 : Matrix ι ι ℝ) = 0 := by
  simp only [matFrobSq, Matrix.zero_apply, sq, mul_zero, Finset.sum_const_zero]

/-- The Frobenius norm of the zero matrix is `0`. -/
theorem matFrobNorm_zero : matFrobNorm (0 : Matrix ι ι ℝ) = 0 := by
  simp only [matFrobNorm, matFrobSq_zero, Real.sqrt_zero]

/-- Continuity of `matFrobSq` on `Matrix ι ι ℝ`. -/
theorem continuous_matFrobSq : Continuous (matFrobSq (ι := ι)) := by
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_id.matrix_elem i j).pow 2

/-- Continuity of `matFrobNorm` on `Matrix ι ι ℝ`. -/
theorem continuous_matFrobNorm : Continuous (matFrobNorm (ι := ι)) :=
  Real.continuous_sqrt.comp continuous_matFrobSq

/-- Transpose invariance of `matFrobSq`. -/
theorem matFrobSq_transpose (M : Matrix ι ι ℝ) : matFrobSq Mᵀ = matFrobSq M := by
  simp only [matFrobSq, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Transpose invariance of `matFrobNorm`. -/
theorem matFrobNorm_transpose (M : Matrix ι ι ℝ) : matFrobNorm Mᵀ = matFrobNorm M := by
  simp only [matFrobNorm, matFrobSq_transpose]

private lemma matFrobSq_neg (M : Matrix ι ι ℝ) : matFrobSq (-M) = matFrobSq M := by
  simp only [matFrobSq, Matrix.neg_apply, neg_sq]

private lemma matFrobNorm_neg (M : Matrix ι ι ℝ) : matFrobNorm (-M) = matFrobNorm M := by
  simp only [matFrobNorm, matFrobSq_neg]

/-- Triangle inequality for `matFrobNorm`. -/
theorem matFrobNorm_add_le (A B : Matrix ι ι ℝ) :
    matFrobNorm (A + B) ≤ matFrobNorm A + matFrobNorm B := by
  have hcs :
      (∑ p : ι × ι, A p.1 p.2 * B p.1 p.2) ^ 2 ≤ matFrobSq A * matFrobSq B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
    simpa only [matFrobSq, Fintype.sum_prod_type] using h
  have hinner : ∑ p : ι × ι, A p.1 p.2 * B p.1 p.2 ≤ matFrobNorm A * matFrobNorm B := by
    refine le_of_sq_le_sq_of_nonneg (mul_nonneg (matFrobNorm_nonneg A) (matFrobNorm_nonneg B)) ?_
    rw [mul_pow, matFrobNorm_sq, matFrobNorm_sq]
    exact hcs
  have hexp :
      matFrobSq (A + B) =
        matFrobSq A + 2 * (∑ p : ι × ι, A p.1 p.2 * B p.1 p.2) + matFrobSq B := by
    simp only [matFrobSq, Matrix.add_apply, Fintype.sum_prod_type]
    have h1 : ∀ i j, (A i j + B i j) ^ 2 = (A i j) ^ 2 + 2 * (A i j * B i j) + (B i j) ^ 2 :=
      fun i j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine le_of_sq_le_sq_of_nonneg (add_nonneg (matFrobNorm_nonneg A) (matFrobNorm_nonneg B)) ?_
  rw [matFrobNorm_sq, hexp, add_sq, matFrobNorm_sq, matFrobNorm_sq]
  linarith

/-- Triangle inequality for matrix subtraction in `matFrobNorm`. -/
theorem matFrobNorm_sub_le (A B : Matrix ι ι ℝ) :
    matFrobNorm (A - B) ≤ matFrobNorm A + matFrobNorm B := by
  simpa only [sub_eq_add_neg, matFrobNorm_neg] using matFrobNorm_add_le A (-B)

/-- Each matrix entry magnitude is bounded by `matFrobNorm`. -/
theorem abs_entry_le_matFrobNorm (M : Matrix ι ι ℝ) (i j : ι) :
    |M i j| ≤ matFrobNorm M := by
  refine le_of_sq_le_sq_of_nonneg (matFrobNorm_nonneg M) ?_
  rw [sq_abs, matFrobNorm_sq, matFrobSq]
  have hj : (M i j) ^ 2 ≤ ∑ k : ι, (M i k) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (M i k)) (Finset.mem_univ j)
  have hi : (∑ k : ι, (M i k) ^ 2) ≤ ∑ r : ι, ∑ k : ι, (M r k) ^ 2 :=
    Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg (M r k))
      (Finset.mem_univ i)
  exact hj.trans hi

/-- Squared Euclidean–Frobenius bound $\|M v\|_2^2 \le \|M\|_F^2 \|v\|_2^2$. -/
theorem vecNormSq_mulVec_le_matFrobSq (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    vecNormSq (M *ᵥ v) ≤ matFrobSq M * vecNormSq v := by
  rw [vecNormSq_apply, matFrobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun j ↦ M i j) v
  simpa only [Matrix.mulVec, dotProduct, vecNormSq_apply, sq] using hcs

/-- Euclidean-to-Frobenius matrix-vector compatibility $\|M v\|_2 \le \|M\|_F \|v\|_2$. -/
theorem vecNorm_mulVec_le_matFrobNorm (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    vecNorm (M *ᵥ v) ≤ matFrobNorm M * vecNorm v := by
  refine le_of_sq_le_sq_of_nonneg (mul_nonneg (matFrobNorm_nonneg M) (vecNorm_nonneg v)) ?_
  rw [vecNorm_sq, mul_pow, matFrobNorm_sq, vecNorm_sq]
  exact vecNormSq_mulVec_le_matFrobSq M v

private lemma matFrobSq_mul_le_of_mulVec_le {A : Matrix ι ι ℝ} {α : ℝ}
    (hA : ∀ v : ι → ℝ, vecNormSq (A *ᵥ v) ≤ α ^ 2 * vecNormSq v) (M : Matrix ι ι ℝ) :
    matFrobSq (A * M) ≤ α ^ 2 * matFrobSq M := by
  have hcol : ∀ N : Matrix ι ι ℝ, matFrobSq N = ∑ j : ι, vecNormSq (fun i ↦ N i j) := by
    intro N
    rw [matFrobSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [vecNormSq_apply, sq]
  rw [hcol (A * M), hcol M, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have heq : (fun i ↦ (A * M) i j) = A *ᵥ (fun i ↦ M i j) := by
    ext i
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact hA (fun i ↦ M i j)

/-- Left multiplication Frobenius bound $\|A M\|_F \le \alpha \|M\|_F$ from an $\ell_2$ operator
bound on $A$. -/
theorem matFrobNorm_mul_le_of_mulVec_le {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hA : ∀ v : ι → ℝ, vecNormSq (A *ᵥ v) ≤ α ^ 2 * vecNormSq v) (M : Matrix ι ι ℝ) :
    matFrobNorm (A * M) ≤ α * matFrobNorm M := by
  refine le_of_sq_le_sq_of_nonneg (mul_nonneg hα (matFrobNorm_nonneg M)) ?_
  rw [matFrobNorm_sq, mul_pow, matFrobNorm_sq]
  exact matFrobSq_mul_le_of_mulVec_le hA M

private lemma vecNormSq_transpose_mulVec_le {A : Matrix ι ι ℝ} {α : ℝ}
    (hA : ∀ v : ι → ℝ, vecNormSq (A *ᵥ v) ≤ α ^ 2 * vecNormSq v) (v : ι → ℝ) :
    vecNormSq (Aᵀ *ᵥ v) ≤ α ^ 2 * vecNormSq v := by
  set u := Aᵀ *ᵥ v
  by_cases hu : vecNormSq u = 0
  · rw [hu]
    exact mul_nonneg (sq_nonneg α) (vecNormSq_nonneg v)
  · have hu_pos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)
    have hdot : vecNormSq u = v ⬝ᵥ (A *ᵥ u) := by
      rw [vecNormSq_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    have hcs : (v ⬝ᵥ (A *ᵥ u)) ^ 2 ≤ vecNormSq v * vecNormSq (A *ᵥ u) :=
      dotProduct_sq_le_vecNormSq_mul v (A *ᵥ u)
    have h1 : vecNormSq u * vecNormSq u ≤ (α ^ 2 * vecNormSq v) * vecNormSq u := calc
      vecNormSq u * vecNormSq u = (v ⬝ᵥ (A *ᵥ u)) ^ 2 := by rw [← sq, hdot]
      _ ≤ vecNormSq v * vecNormSq (A *ᵥ u) := hcs
      _ ≤ vecNormSq v * (α ^ 2 * vecNormSq u) :=
        mul_le_mul_of_nonneg_left (hA u) (vecNormSq_nonneg v)
      _ = (α ^ 2 * vecNormSq v) * vecNormSq u := by ring
    exact le_of_mul_le_mul_right h1 hu_pos

/-- Right multiplication Frobenius bound $\|M A\|_F \le \alpha \|M\|_F$ from an $\ell_2$ operator
bound on $A$. -/
theorem matFrobNorm_mul_right_le_of_mulVec_le {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hA : ∀ v : ι → ℝ, vecNormSq (A *ᵥ v) ≤ α ^ 2 * vecNormSq v) (M : Matrix ι ι ℝ) :
    matFrobNorm (M * A) ≤ α * matFrobNorm M := by
  rw [← matFrobNorm_transpose (M * A), Matrix.transpose_mul, ← matFrobNorm_transpose M]
  exact matFrobNorm_mul_le_of_mulVec_le hα (vecNormSq_transpose_mulVec_le hA) Mᵀ

private lemma matFrobSq_mul_le (A B : Matrix ι ι ℝ) :
    matFrobSq (A * B) ≤ matFrobSq A * matFrobSq B := by
  have hA : ∀ v, vecNormSq (A *ᵥ v) ≤ (matFrobNorm A) ^ 2 * vecNormSq v := by
    intro v
    rw [matFrobNorm_sq]
    exact vecNormSq_mulVec_le_matFrobSq A v
  simpa only [matFrobNorm_sq] using matFrobSq_mul_le_of_mulVec_le hA B

/-- Submultiplicativity $\|A B\|_F \le \|A\|_F \|B\|_F$ of the Frobenius norm. -/
theorem matFrobNorm_mul_le (A B : Matrix ι ι ℝ) :
    matFrobNorm (A * B) ≤ matFrobNorm A * matFrobNorm B := by
  refine le_of_sq_le_sq_of_nonneg (mul_nonneg (matFrobNorm_nonneg A) (matFrobNorm_nonneg B)) ?_
  rw [matFrobNorm_sq, mul_pow, matFrobNorm_sq, matFrobNorm_sq]
  exact matFrobSq_mul_le A B

/-- Squared Frobenius norm bound $\|A\|_F^2 \le C^2 |\iota|$ from an $\ell_2$ operator bound on
$A$. -/
theorem matFrobSq_le_of_mulVec_le {A : Matrix ι ι ℝ} {C : ℝ}
    (hA : ∀ v : ι → ℝ, vecNormSq (A *ᵥ v) ≤ C ^ 2 * vecNormSq v) :
    matFrobSq A ≤ C ^ 2 * (Fintype.card ι : ℝ) := by
  classical
  have hcol : matFrobSq A = ∑ j : ι, vecNormSq (A *ᵥ Pi.single j (1 : ℝ)) := by
    rw [matFrobSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [vecNormSq_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, sq]
  rw [hcol]
  calc
    ∑ j : ι, vecNormSq (A *ᵥ Pi.single j (1 : ℝ))
        ≤ ∑ j : ι, C ^ 2 * vecNormSq (Pi.single j (1 : ℝ)) :=
      Finset.sum_le_sum fun j _ ↦ hA _
    _ = ∑ _j : ι, C ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [vecNormSq_apply, Pi.single_apply]
    _ = C ^ 2 * (Fintype.card ι : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Uniform Frobenius-norm bound on `Mᵀ` from an operator-norm bound on `M`. -/
theorem matFrobNorm_transpose_le_of_mulVec_le {M : Matrix ι ι ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ v : ι → ℝ, vecNormSq (M *ᵥ v) ≤ C ^ 2 * vecNormSq v) :
    matFrobNorm Mᵀ ≤ C * Real.sqrt (Fintype.card ι : ℝ) := by
  rw [matFrobNorm_transpose]
  refine le_of_sq_le_sq_of_nonneg (mul_nonneg hC (Real.sqrt_nonneg (Fintype.card ι : ℝ))) ?_
  rw [matFrobNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact matFrobSq_le_of_mulVec_le hM

private lemma dotProduct_mulVec_of_isSymm' {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]

variable [DecidableEq ι]

/-- Elementary Loewner monotonicity of matrix inversion: for positive definite real symmetric
matrices $A, C \succ 0$ with $C - A \succeq 0$, we have $A^{-1} - C^{-1} \succeq 0$. -/
theorem posSemidef_inv_sub_inv {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (hCA : (C - A).PosSemidef) :
    (A⁻¹ - C⁻¹).PosSemidef := by
  have hAsymm : A.IsSymm := hA.isHermitian.isSymm
  have hCsymm : C.IsSymm := hC.isHermitian.isSymm
  have hSymm : (A⁻¹ - C⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_nonsing_inv,
      Matrix.transpose_nonsing_inv, hAsymm.eq, hCsymm.eq]
  have hAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((A.isUnit_iff_isUnit_det).mp hA.isUnit)
  have hCinv : C * C⁻¹ = 1 :=
    Matrix.mul_nonsing_inv C ((C.isUnit_iff_isUnit_det).mp hC.isUnit)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun v ↦ ?_
  change 0 ≤ v ⬝ᵥ ((A⁻¹ - C⁻¹) *ᵥ v)
  set x := A⁻¹ *ᵥ v
  set y := C⁻¹ *ᵥ v
  have hAx : A *ᵥ x = v := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
  have hCy : C *ᵥ y = v := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hCinv, Matrix.one_mulVec]
  have hid :
      v ⬝ᵥ ((A⁻¹ - C⁻¹) *ᵥ v) =
        (x - y) ⬝ᵥ (A *ᵥ (x - y)) + y ⬝ᵥ ((C - A) *ᵥ y) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_sub, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub,
      dotProduct_mulVec_of_isSymm' hAsymm x y, hAx, hCy, dotProduct_comm x v,
      dotProduct_comm y v, dotProduct_comm v y]
    ring
  rw [hid]
  exact add_nonneg (hA.posSemidef.dotProduct_mulVec_nonneg (x - y))
    (hCA.dotProduct_mulVec_nonneg y)

/-- Loewner monotonicity of the backward Riccati operator `lindyQStep`: if $\lambda > 0$,
$Q_1, Q_2 \succeq 0$, and $Q_2 - Q_1 \succeq 0$, then
$\mathrm{lindyQStep}(\lambda, Q_2, B) - \mathrm{lindyQStep}(\lambda, Q_1, B) \succeq 0$. -/
theorem lindyQStep_mono {lam : ℝ} (hlam : 0 < lam) {Q₁ Q₂ : Matrix ι ι ℝ}
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) (hQ : (Q₂ - Q₁).PosSemidef)
    (B : Matrix ι ι ℝ) :
    (lindyQStep lam Q₂ B - lindyQStep lam Q₁ B).PosSemidef := by
  have hH₁ : (lindyHessian lam Q₁ B).PosDef := posDef_lindyHessian hlam hQ₁ B
  have hH₂ : (lindyHessian lam Q₂ B).PosDef := posDef_lindyHessian hlam hQ₂ B
  have hHdiff : lindyHessian lam Q₂ B - lindyHessian lam Q₁ B = Q₂ - Q₁ := by
    simp only [lindyHessian_def]
    abel
  have hInv : ((lindyHessian lam Q₁ B)⁻¹ - (lindyHessian lam Q₂ B)⁻¹).PosSemidef :=
    posSemidef_inv_sub_inv hH₁ hH₂ (hHdiff ▸ hQ)
  have hEq :
      lindyQStep lam Q₂ B - lindyQStep lam Q₁ B =
        (lam ^ 2) • ((lindyHessian lam Q₁ B)⁻¹ - (lindyHessian lam Q₂ B)⁻¹) := by
    simp only [lindyQStep_def, smul_sub]
    abel
  rw [hEq]
  exact hInv.smul (sq_nonneg lam)

/-- Upper bound $v^\top \mathrm{lindyQStep}(\lambda, Q, B) v \le \lambda \|v\|_2^2$ whenever
$\lambda > 0$ and $Q \succeq 0$. -/
theorem lindyQStep_le_smul_one {lam : ℝ} (hlam : 0 < lam) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (B : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (lindyQStep lam Q B *ᵥ v) ≤ lam * (v ⬝ᵥ v) := by
  have hH : (lindyHessian lam Q B).PosDef := posDef_lindyHessian hlam hQ B
  have hHinv : lindyHessian lam Q B * (lindyHessian lam Q B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)
  set u := (lindyHessian lam Q B)⁻¹ *ᵥ v
  have hHu : lindyHessian lam Q B *ᵥ u = v := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, hHinv, Matrix.one_mulVec]
  have hInvNonneg : 0 ≤ v ⬝ᵥ ((lindyHessian lam Q B)⁻¹ *ᵥ v) := by
    have hrew : v ⬝ᵥ u = u ⬝ᵥ (lindyHessian lam Q B *ᵥ u) := by
      rw [hHu, dotProduct_comm]
    rw [hrew]
    exact hH.posSemidef.dotProduct_mulVec_nonneg u
  rw [lindyQStep_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  linarith [mul_nonneg (sq_nonneg lam) hInvNonneg]

/-- Contraction bound on the Riccati damping factor $\lambda (\lambda I + Q + B^\top B)^{-1}$:
whenever $\lambda > 0$, $c > 0$, $Q \succeq 0$, and $B^\top B \succeq c I$, we have
$\|\lambda (\lambda I + Q + B^\top B)^{-1} v\|_2^2 \le (\frac{\lambda}{\lambda +
  c})^2 \|v\|_2^2$. -/
theorem vecNormSq_smul_inv_lindyHessian_mulVec_le
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {Q B : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hB : ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Bᵀ * B) *ᵥ v))
    (v : ι → ℝ) :
    vecNormSq ((lam • (lindyHessian lam Q B)⁻¹) *ᵥ v) ≤
      (lam / (lam + c)) ^ 2 * vecNormSq v := by
  have hH : (lindyHessian lam Q B).PosDef := posDef_lindyHessian hlam hQ B
  have hHinv : lindyHessian lam Q B * (lindyHessian lam Q B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)
  set u := (lindyHessian lam Q B)⁻¹ *ᵥ v
  have hHu : lindyHessian lam Q B *ᵥ u = v := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, hHinv, Matrix.one_mulVec]
  have hLower : (lam + c) * vecNormSq u ≤ u ⬝ᵥ v := by
    have hexp :
        u ⬝ᵥ v =
          lam * (u ⬝ᵥ u) + u ⬝ᵥ (Q *ᵥ u) + u ⬝ᵥ ((Bᵀ * B) *ᵥ u) := by
      rw [← hHu, lindyHessian_def, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    have hQu : 0 ≤ u ⬝ᵥ (Q *ᵥ u) := by simpa using hQ.dotProduct_mulVec_nonneg u
    rw [hexp, vecNormSq_def]
    linarith [hQu, hB u]
  have hUbound : (lam + c) ^ 2 * vecNormSq u ≤ vecNormSq v := by
    by_cases hu : vecNormSq u = 0
    · rw [hu, mul_zero]
      exact vecNormSq_nonneg v
    · have hu_pos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)
      have hcs : (u ⬝ᵥ v) ^ 2 ≤ vecNormSq u * vecNormSq v :=
        dotProduct_sq_le_vecNormSq_mul u v
      have hsq : ((lam + c) ^ 2 * vecNormSq u) * vecNormSq u ≤ vecNormSq v * vecNormSq u := by
        have h := (pow_le_pow_left₀ (mul_nonneg (by linarith) (vecNormSq_nonneg u))
          hLower 2).trans hcs
        linarith [show ((lam + c) * vecNormSq u) ^ 2 =
            ((lam + c) ^ 2 * vecNormSq u) * vecNormSq u by ring,
          show vecNormSq u * vecNormSq v = vecNormSq v * vecNormSq u by ring]
      exact le_of_mul_le_mul_right hsq hu_pos
  have hEq : vecNormSq ((lam • (lindyHessian lam Q B)⁻¹) *ᵥ v) = lam ^ 2 * vecNormSq u := by
    rw [Matrix.smul_mulVec, vecNormSq_smul]
  rw [hEq, div_pow]
  have hden : 0 < (lam + c) ^ 2 := pow_pos (by linarith) 2
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  calc
    lam ^ 2 * vecNormSq u * (lam + c) ^ 2 = lam ^ 2 * ((lam + c) ^ 2 * vecNormSq u) := by ring
    _ ≤ lam ^ 2 * vecNormSq v := mul_le_mul_of_nonneg_left hUbound (sq_nonneg lam)

/-- Explicit lower bound on `lindyQStep lam 0 B`: when $\lambda > 0$, $c > 0$, and
$B^\top B \succeq c I$, we have
$\frac{\lambda c}{\lambda + c} \|v\|_2^2 \le v^\top \mathrm{lindyQStep}(\lambda, 0, B) v$. -/
theorem lindyQStep_zero_ge_smul_one
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {B : Matrix ι ι ℝ}
    (hB : ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Bᵀ * B) *ᵥ v)) (v : ι → ℝ) :
    (lam * c / (lam + c)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (lindyQStep lam 0 B *ᵥ v) := by
  have hlc : 0 < lam + c := by linarith
  have hA : ((lam + c) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hlc
  have hC : (lindyHessian lam 0 B).PosDef := posDef_lindyHessian hlam Matrix.PosSemidef.zero B
  have hCA : (lindyHessian lam 0 B - (lam + c) • (1 : Matrix ι ι ℝ)).PosSemidef := by
    have hSymm : (lindyHessian lam 0 B - (lam + c) • (1 : Matrix ι ι ℝ)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, (isSymm_lindyHessian lam Matrix.isSymm_zero B).eq,
        Matrix.transpose_smul, Matrix.transpose_one]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun u ↦ ?_
    change 0 ≤ u ⬝ᵥ ((lindyHessian lam 0 B - (lam + c) • (1 : Matrix ι ι ℝ)) *ᵥ u)
    rw [lindyHessian_def, add_zero, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith [hB u]
  have hInv : (((lam + c) • (1 : Matrix ι ι ℝ))⁻¹ - (lindyHessian lam 0 B)⁻¹).PosSemidef :=
    posSemidef_inv_sub_inv hA hC hCA
  have hInvScalar :
      ((lam + c) • (1 : Matrix ι ι ℝ))⁻¹ = (lam + c)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hlc.ne',
      one_smul]
  have hNonneg := hInv.dotProduct_mulVec_nonneg v
  change 0 ≤ v ⬝ᵥ ((((lam + c) • (1 : Matrix ι ι ℝ))⁻¹ - (lindyHessian lam 0 B)⁻¹) *ᵥ v)
    at hNonneg
  rw [hInvScalar, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hNonneg
  rw [lindyQStep_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have hcoeff : lam - lam ^ 2 * (lam + c)⁻¹ = lam * c / (lam + c) := by
    field_simp [hlc.ne']
    ring
  have hmul : 0 ≤ lam ^ 2 * ((lam + c)⁻¹ * (v ⬝ᵥ v) - v ⬝ᵥ ((lindyHessian lam 0 B)⁻¹ *ᵥ v)) :=
    mul_nonneg (sq_nonneg lam) hNonneg
  rw [← hcoeff]
  linarith

end QuadraticAndLoewnerHelpers

/-! ### Finite-Horizon Backward Riccati Coefficients -/

section FiniteHorizonRiccati
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary recursion for $Q_{k,K}$ parametrized by the number of remaining steps $m = K - k$. -/
noncomputable def lindyQHorizonAux
    (lam : ℝ) (B : ℕ → Matrix ι ι ℝ) (k : ℕ) : ℕ → Matrix ι ι ℝ
  | 0 => 0
  | m + 1 => lindyQStep lam (lindyQHorizonAux lam B (k + 1) m) (B (k + 1))

/-- Finite-horizon quadratic cost-to-go matrix $Q_{k,K}$ in Appendix A Lemma 1
(, `appendix-a-proofs.tex` lines 34, 40). -/
noncomputable def lindyQHorizon
    (lam : ℝ) (B : ℕ → Matrix ι ι ℝ) (K k : ℕ) : Matrix ι ι ℝ :=
  lindyQHorizonAux lam B k (K - k)

/-- Terminal boundary condition $Q_{K,K} = 0$ (and $Q_{k,K} = 0$ for $k \ge K$). -/
@[simp] theorem lindyQHorizon_of_ge (lam : ℝ) (B : ℕ → Matrix ι ι ℝ) {K k : ℕ} (hk : K ≤ k) :
    lindyQHorizon lam B K k = 0 := by
  simp only [lindyQHorizon, Nat.sub_eq_zero_of_le hk, lindyQHorizonAux]

/-- Backward Riccati step equation for $Q_{k,K}$ when $k < K$:
$Q_{k,K} = \mathrm{lindyQStep}(\lambda, Q_{k+1,K}, B_{k+1})$. -/
theorem lindyQHorizon_lt (lam : ℝ) (B : ℕ → Matrix ι ι ℝ) {K k : ℕ} (hk : k < K) :
    lindyQHorizon lam B K k =
      lindyQStep lam (lindyQHorizon lam B K (k + 1)) (B (k + 1)) := by
  have hsub : K - k = (K - (k + 1)) + 1 := by omega
  simp only [lindyQHorizon, hsub, lindyQHorizonAux]

/-- Positive semidefiniteness of `lindyQHorizonAux lam B k m` for $\lambda > 0$. -/
theorem posSemidef_lindyQHorizonAux {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (m : ℕ) :
    ∀ k : ℕ, (lindyQHorizonAux lam B k m).PosSemidef := by
  induction m with
  | zero => intro k; exact Matrix.PosSemidef.zero
  | succ m ih =>
    intro k
    exact posSemidef_lindyQStep hlam (ih (k + 1)) (B (k + 1))

/-- Positive semidefiniteness $Q_{k,K} \succeq 0$ for $\lambda > 0$. -/
theorem posSemidef_lindyQHorizon {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (K k : ℕ) :
    (lindyQHorizon lam B K k).PosSemidef :=
  posSemidef_lindyQHorizonAux hlam B (K - k) k

/-- Uniform quadratic upper bound $v^\top Q_{k,K} v \le \lambda \|v\|_2^2$ for $\lambda > 0$. -/
theorem lindyQHorizon_le_smul_one {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (K k : ℕ) (v : ι → ℝ) :
    v ⬝ᵥ (lindyQHorizon lam B K k *ᵥ v) ≤ lam * (v ⬝ᵥ v) := by
  by_cases hk : k < K
  · rw [lindyQHorizon_lt lam B hk]
    exact lindyQStep_le_smul_one hlam (posSemidef_lindyQHorizon hlam B K (k + 1)) (B (k + 1)) v
  · rw [lindyQHorizon_of_ge lam B (Nat.le_of_not_lt hk)]
    simp only [Matrix.zero_mulVec, dotProduct_zero, ← vecNormSq_def]
    exact mul_nonneg hlam.le (vecNormSq_nonneg v)

private lemma posSemidef_lindyQHorizonAux_succ_sub {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (m : ℕ) :
    ∀ k : ℕ, (lindyQHorizonAux lam B k (m + 1) - lindyQHorizonAux lam B k m).PosSemidef := by
  induction m with
  | zero =>
    intro k
    simpa only [lindyQHorizonAux, sub_zero] using
      posSemidef_lindyQStep hlam Matrix.PosSemidef.zero (B (k + 1))
  | succ m ih =>
    intro k
    exact lindyQStep_mono hlam (posSemidef_lindyQHorizonAux hlam B m (k + 1))
      (posSemidef_lindyQHorizonAux hlam B (m + 1) (k + 1)) (ih (k + 1)) (B (k + 1))

private lemma posSemidef_lindyQHorizonAux_sub_of_le {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (lindyQHorizonAux lam B k m₂ - lindyQHorizonAux lam B k m₁).PosSemidef := by
  induction hm with
  | refl =>
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  | @step m _ ih =>
    have hsplit :
        lindyQHorizonAux lam B k (m + 1) - lindyQHorizonAux lam B k m₁ =
          (lindyQHorizonAux lam B k (m + 1) - lindyQHorizonAux lam B k m) +
            (lindyQHorizonAux lam B k m - lindyQHorizonAux lam B k m₁) := by abel
    rw [hsplit]
    exact (posSemidef_lindyQHorizonAux_succ_sub hlam B m k).add ih

/-- Loewner monotonicity of the finite-horizon Riccati matrix in the horizon $K$:
for $K_1 \le K_2$, $Q_{k,K_2} - Q_{k,K_1} \succeq 0$. -/
theorem posSemidef_lindyQHorizon_sub_of_le {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (lindyQHorizon lam B K₂ k - lindyQHorizon lam B K₁ k).PosSemidef :=
  posSemidef_lindyQHorizonAux_sub_of_le hlam B k (Nat.sub_le_sub_right hK k)

/-- Auxiliary recursion for $R_{k,K}$ parametrized by remaining steps $m = K - k$. -/
noncomputable def lindyRHorizonAux
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (B : ℕ → Matrix ι ι ℝ) (k : ℕ) : ℕ → Matrix ι ι ℝ
  | 0 => 0
  | m + 1 =>
      lindyRStep lam Ad (lindyQHorizonAux lam B (k + 1) m)
        (lindyRHorizonAux lam Ad B (k + 1) m) (B (k + 1))

/-- Base step `lindyRHorizonAux lam Ad B k 0 = 0`. -/
theorem lindyRHorizonAux_zero (lam : ℝ) (Ad : Matrix ι ι ℝ) (B : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    lindyRHorizonAux lam Ad B k 0 = 0 := by rfl

/-- Inductive step of `lindyRHorizonAux`. -/
theorem lindyRHorizonAux_succ (lam : ℝ) (Ad : Matrix ι ι ℝ) (B : ℕ → Matrix ι ι ℝ) (k m : ℕ) :
    lindyRHorizonAux lam Ad B k (m + 1) =
      lindyRStep lam Ad (lindyQHorizonAux lam B (k + 1) m)
        (lindyRHorizonAux lam Ad B (k + 1) m) (B (k + 1)) := by rfl

/-- Finite-horizon bilinear demand-price cost-to-go matrix $R_{k,K}$ in Appendix A Lemma 1
(, `appendix-a-proofs.tex` lines 35, 40). -/
noncomputable def lindyRHorizon
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (B : ℕ → Matrix ι ι ℝ) (K k : ℕ) : Matrix ι ι ℝ :=
  lindyRHorizonAux lam Ad B k (K - k)

/-- Expression of `lindyRHorizon` in terms of `lindyRHorizonAux`. -/
theorem lindyRHorizon_eq_aux (lam : ℝ) (Ad : Matrix ι ι ℝ) (B : ℕ → Matrix ι ι ℝ) (K k : ℕ) :
    lindyRHorizon lam Ad B K k = lindyRHorizonAux lam Ad B k (K - k) := by rfl

/-- Terminal boundary condition $R_{K,K} = 0$ (and $R_{k,K} = 0$ for $k \ge K$). -/
@[simp] theorem lindyRHorizon_of_ge (lam : ℝ) (Ad : Matrix ι ι ℝ)
    (B : ℕ → Matrix ι ι ℝ) {K k : ℕ} (hk : K ≤ k) :
    lindyRHorizon lam Ad B K k = 0 := by
  simp only [lindyRHorizon, Nat.sub_eq_zero_of_le hk, lindyRHorizonAux]

/-- Backward recursion step equation for $R_{k,K}$ when $k < K$. -/
theorem lindyRHorizon_lt (lam : ℝ) (Ad : Matrix ι ι ℝ)
    (B : ℕ → Matrix ι ι ℝ) {K k : ℕ} (hk : k < K) :
    lindyRHorizon lam Ad B K k =
      lindyRStep lam Ad (lindyQHorizon lam B K (k + 1))
        (lindyRHorizon lam Ad B K (k + 1)) (B (k + 1)) := by
  have hsub : K - k = (K - (k + 1)) + 1 := by omega
  simp only [lindyRHorizon, lindyQHorizon, hsub, lindyRHorizonAux]

/-- Auxiliary recursion for $\tau_{k,K}$ parametrized by remaining steps $m = K - k$. -/
noncomputable def lindyTauHorizonAux
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) : ℕ → ι → ℝ
  | 0 => 0
  | m + 1 =>
      lindyTauStep lam Ad μd t (lindyQHorizonAux lam B (k + 1) m)
        (lindyRHorizonAux lam Ad B (k + 1) m)
        (lindyTauHorizonAux lam Ad μd t B (k + 1) m) (B (k + 1))

/-- Base step `lindyTauHorizonAux lam Ad μd t B k 0 = 0`. -/
theorem lindyTauHorizonAux_zero (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    lindyTauHorizonAux lam Ad μd t B k 0 = 0 := by rfl

/-- Inductive step of `lindyTauHorizonAux`. -/
theorem lindyTauHorizonAux_succ (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (B : ℕ → Matrix ι ι ℝ) (k m : ℕ) :
    lindyTauHorizonAux lam Ad μd t B k (m + 1) =
      lindyTauStep lam Ad μd t (lindyQHorizonAux lam B (k + 1) m)
        (lindyRHorizonAux lam Ad B (k + 1) m)
        (lindyTauHorizonAux lam Ad μd t B (k + 1) m) (B (k + 1)) := by rfl

/-- Finite-horizon linear cost-to-go vector $\tau_{k,K}$ in Appendix A Lemma 1
(, `appendix-a-proofs.tex` lines 36, 40). -/
noncomputable def lindyTauHorizon
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (B : ℕ → Matrix ι ι ℝ) (K k : ℕ) : ι → ℝ :=
  lindyTauHorizonAux lam Ad μd t B k (K - k)

/-- Expression of `lindyTauHorizon` in terms of `lindyTauHorizonAux`. -/
theorem lindyTauHorizon_eq_aux (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (B : ℕ → Matrix ι ι ℝ) (K k : ℕ) :
    lindyTauHorizon lam Ad μd t B K k = lindyTauHorizonAux lam Ad μd t B k (K - k) := by rfl

/-- Terminal boundary condition $\tau_{K,K} = 0$ (and $\tau_{k,K} = 0$ for $k \ge K$). -/
@[simp] theorem lindyTauHorizon_of_ge (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (B : ℕ → Matrix ι ι ℝ) {K k : ℕ} (hk : K ≤ k) :
    lindyTauHorizon lam Ad μd t B K k = 0 := by
  simp only [lindyTauHorizon, Nat.sub_eq_zero_of_le hk, lindyTauHorizonAux]

/-- Backward recursion step equation for $\tau_{k,K}$ when $k < K$. -/
theorem lindyTauHorizon_lt (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (B : ℕ → Matrix ι ι ℝ) {K k : ℕ} (hk : k < K) :
    lindyTauHorizon lam Ad μd t B K k =
      lindyTauStep lam Ad μd t (lindyQHorizon lam B K (k + 1))
        (lindyRHorizon lam Ad B K (k + 1))
        (lindyTauHorizon lam Ad μd t B K (k + 1)) (B (k + 1)) := by
  have hsub : K - k = (K - (k + 1)) + 1 := by omega
  simp only [lindyTauHorizon, lindyQHorizon, lindyRHorizon, hsub, lindyTauHorizonAux]

end FiniteHorizonRiccati

/-! ### Infinite-Horizon Quadratic Limit $Q_k = \lim_{K \to \infty} Q_{k,K}$ -/

section InfiniteHorizonRiccatiQ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Infinite-horizon quadratic cost-to-go matrix $Q_k = \lim_{K \to \infty} Q_{k,K}$ defined
via monotone polarization of the quadratic forms $v^\top Q_{k,K} v$
(Appendix A, proof of Theorem 2, `appendix-a-proofs.tex` line 59). -/
noncomputable def lindyQLimit (lam : ℝ) (B : ℕ → Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ((⨆ K : ℕ, (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
        (lindyQHorizon lam B K k *ᵥ (Pi.single i 1 + Pi.single j 1))) -
     (⨆ K : ℕ, Pi.single i (1 : ℝ) ⬝ᵥ (lindyQHorizon lam B K k *ᵥ Pi.single i 1)) -
     (⨆ K : ℕ, Pi.single j (1 : ℝ) ⬝ᵥ (lindyQHorizon lam B K k *ᵥ Pi.single j 1))) / 2

private lemma tendsto_quadForm_lindyQHorizon {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) (v : ι → ℝ) :
    Tendsto (fun K ↦ v ⬝ᵥ (lindyQHorizon lam B K k *ᵥ v)) atTop
      (𝓝 (⨆ K : ℕ, v ⬝ᵥ (lindyQHorizon lam B K k *ᵥ v))) := by
  refine tendsto_atTop_ciSup ?_ ?_
  · intro K₁ K₂ hK
    have hpos := (posSemidef_lindyQHorizon_sub_of_le hlam B k hK).dotProduct_mulVec_nonneg v
    change 0 ≤ v ⬝ᵥ ((lindyQHorizon lam B K₂ k - lindyQHorizon lam B K₁ k) *ᵥ v) at hpos
    rw [Matrix.sub_mulVec, dotProduct_sub] at hpos
    linarith
  · refine ⟨lam * (v ⬝ᵥ v), ?_⟩
    rintro _ ⟨K, rfl⟩
    exact lindyQHorizon_le_smul_one hlam B K k v

private lemma symm_matrix_entry_eq_polarization {M : Matrix ι ι ℝ} (hM : M.IsSymm) (i j : ι) :
    M i j =
      ((Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 + Pi.single j 1)) -
       Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i 1) -
       Pi.single j (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1)) / 2 := by
  have h1 : ∀ a b : ι, Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := by
    intro a b
    simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    h1 i i, h1 i j, h1 j i, h1 j j, ← hM.apply j i]
  ring

/-- Convergence $Q_{k,K} \to Q_k$ as $K \to \infty$ in `Matrix ι ι ℝ` for $\lambda > 0$. -/
theorem tendsto_lindyQHorizon {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    Tendsto (fun K ↦ lindyQHorizon lam B K k) atTop (𝓝 (lindyQLimit lam B k)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have heq :
      (fun K ↦ lindyQHorizon lam B K k i j) =
        fun K ↦
          ((Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
              (lindyQHorizon lam B K k *ᵥ (Pi.single i 1 + Pi.single j 1)) -
           Pi.single i (1 : ℝ) ⬝ᵥ (lindyQHorizon lam B K k *ᵥ Pi.single i 1) -
           Pi.single j (1 : ℝ) ⬝ᵥ (lindyQHorizon lam B K k *ᵥ Pi.single j 1)) / 2 := by
    funext K
    exact symm_matrix_entry_eq_polarization
      (posSemidef_lindyQHorizon hlam B K k).isHermitian.isSymm i j
  rw [heq]
  exact (((tendsto_quadForm_lindyQHorizon hlam B k (Pi.single i 1 + Pi.single j 1)).sub
    (tendsto_quadForm_lindyQHorizon hlam B k (Pi.single i 1))).sub
    (tendsto_quadForm_lindyQHorizon hlam B k (Pi.single j 1))).div_const 2

/-- Positive semidefiniteness $Q_k \succeq 0$ of the infinite-horizon Riccati limit. -/
theorem posSemidef_lindyQLimit {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    (lindyQLimit lam B k).PosSemidef := by
  have hSymm : (lindyQLimit lam B k).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, lindyQLimit, Matrix.of_apply]
    have hcomm : (Pi.single j (1 : ℝ) : ι → ℝ) + Pi.single i 1 =
        Pi.single i 1 + Pi.single j 1 := add_comm _ _
    simp_rw [hcomm]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun v ↦ ?_
  change 0 ≤ v ⬝ᵥ (lindyQLimit lam B k *ᵥ v)
  have htend :
      Tendsto (fun K ↦ v ⬝ᵥ (lindyQHorizon lam B K k *ᵥ v)) atTop
        (𝓝 (v ⬝ᵥ (lindyQLimit lam B k *ᵥ v))) := by
    have hcont : Continuous fun M : Matrix ι ι ℝ ↦ v ⬝ᵥ (M *ᵥ v) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact (hcont.tendsto (lindyQLimit lam B k)).comp (tendsto_lindyQHorizon hlam B k)
  exact ge_of_tendsto htend (Eventually.of_forall fun K ↦
    (posSemidef_lindyQHorizon hlam B K k).dotProduct_mulVec_nonneg v)

/-- Uniform upper bound $v^\top Q_k v \le \lambda \|v\|_2^2$ on the infinite-horizon limit. -/
theorem lindyQLimit_le_smul_one {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) (v : ι → ℝ) :
    v ⬝ᵥ (lindyQLimit lam B k *ᵥ v) ≤ lam * (v ⬝ᵥ v) := by
  have hcont : Continuous fun M : Matrix ι ι ℝ ↦ v ⬝ᵥ (M *ᵥ v) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have htend := (hcont.tendsto (lindyQLimit lam B k)).comp (tendsto_lindyQHorizon hlam B k)
  exact le_of_tendsto htend (Eventually.of_forall fun K ↦
    lindyQHorizon_le_smul_one hlam B K k v)

/-- Convergence of the inverse Bellman Hessian
$(\lambda I + Q_{k+1,K} + B_{k+1}^\top B_{k+1})^{-1} \to
  (\lambda I + Q_{k+1} + B_{k+1}^\top B_{k+1})^{-1}$ as $K \to \infty$. -/
theorem tendsto_inv_lindyHessian_lindyQHorizon {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    Tendsto (fun K ↦ (lindyHessian lam (lindyQHorizon lam B K (k + 1)) (B (k + 1)))⁻¹) atTop
      (𝓝 ((lindyHessian lam (lindyQLimit lam B (k + 1)) (B (k + 1)))⁻¹)) := by
  have hH_tend :
      Tendsto (fun K ↦ lindyHessian lam (lindyQHorizon lam B K (k + 1)) (B (k + 1))) atTop
        (𝓝 (lindyHessian lam (lindyQLimit lam B (k + 1)) (B (k + 1)))) := by
    simp only [lindyHessian_def]
    exact (tendsto_const_nhds.add (tendsto_lindyQHorizon hlam B (k + 1))).add tendsto_const_nhds
  have hUnit : IsUnit (lindyHessian lam (lindyQLimit lam B (k + 1)) (B (k + 1))) :=
    isUnit_lindyHessian hlam (posSemidef_lindyQLimit hlam B (k + 1)) (B (k + 1))
  have hDetNe : (lindyHessian lam (lindyQLimit lam B (k + 1)) (B (k + 1))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hInvCont :
      ContinuousAt Inv.inv (lindyHessian lam (lindyQLimit lam B (k + 1)) (B (k + 1))) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hDetNe
  exact hInvCont.tendsto.comp hH_tend

/-- Infinite-horizon backward Riccati equation for $Q_k$:
$Q_k = \lambda I - \lambda^2 (\lambda I + Q_{k+1} + B_{k+1}^\top B_{k+1})^{-1}$
(Appendix A, `appendix-a-proofs.tex` line 73). -/
theorem lindyQLimit_eq_lindyQStep {lam : ℝ} (hlam : 0 < lam)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    lindyQLimit lam B k = lindyQStep lam (lindyQLimit lam B (k + 1)) (B (k + 1)) := by
  have hLHS := tendsto_lindyQHorizon hlam B k
  have hRHS_step :
      Tendsto (fun K ↦ lindyQStep lam (lindyQHorizon lam B K (k + 1)) (B (k + 1))) atTop
        (𝓝 (lindyQStep lam (lindyQLimit lam B (k + 1)) (B (k + 1)))) := by
    simp only [lindyQStep_def]
    exact tendsto_const_nhds.sub
      (tendsto_const_nhds.smul (tendsto_inv_lindyHessian_lindyQHorizon hlam B k))
  have hEv :
      (fun K ↦ lindyQHorizon lam B K k) =ᶠ[atTop]
        (fun K ↦ lindyQStep lam (lindyQHorizon lam B K (k + 1)) (B (k + 1))) := by
    filter_upwards [eventually_gt_atTop k] with K hK
    exact lindyQHorizon_lt lam B hK
  exact tendsto_nhds_unique hLHS (hRHS_step.congr' hEv.symm)

/-- Uniform positive-definite lower bound on $Q_k$: when $\lambda > 0$, $c > 0$, and
$B_{k+1}^\top B_{k+1} \succeq c I$, we have
$\frac{\lambda c}{\lambda + c} \|v\|_2^2 \le v^\top Q_k v$. -/
theorem lindyQLimit_ge_smul_one {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {B : ℕ → Matrix ι ι ℝ} {k : ℕ}
    (hB : ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B (k + 1))ᵀ * B (k + 1)) *ᵥ v)) (v : ι → ℝ) :
    (lam * c / (lam + c)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (lindyQLimit lam B k *ᵥ v) := by
  have hcont : Continuous fun M : Matrix ι ι ℝ ↦ v ⬝ᵥ (M *ᵥ v) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have htend := (hcont.tendsto (lindyQLimit lam B k)).comp (tendsto_lindyQHorizon hlam B k)
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with K hK
  have hmono := (posSemidef_lindyQHorizon_sub_of_le hlam B k hK).dotProduct_mulVec_nonneg v
  change 0 ≤ v ⬝ᵥ ((lindyQHorizon lam B K k - lindyQHorizon lam B (k + 1) k) *ᵥ v) at hmono
  rw [Matrix.sub_mulVec, dotProduct_sub] at hmono
  have h1 : lindyQHorizon lam B (k + 1) k = lindyQStep lam 0 (B (k + 1)) := by
    rw [lindyQHorizon_lt lam B (Nat.lt_succ_self k), lindyQHorizon_of_ge lam B le_rfl]
  rw [h1] at hmono
  dsimp only [Function.comp_apply]
  linarith [lindyQStep_zero_ge_smul_one hlam hc hB v]

/-- Positive definiteness $Q_k \succ 0$ (Theorem 2, `optimal-policy.tex` line 153) whenever
$\lambda > 0$ and $B_{k+1}^\top B_{k+1} \succeq c I$ with $c > 0$. -/
theorem posDef_lindyQLimit {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {B : ℕ → Matrix ι ι ℝ} {k : ℕ}
    (hB : ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B (k + 1))ᵀ * B (k + 1)) *ᵥ v)) :
    (lindyQLimit lam B k).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨(posSemidef_lindyQLimit hlam B k).isHermitian, fun v hv ↦ ?_⟩
  change 0 < v ⬝ᵥ (lindyQLimit lam B k *ᵥ v)
  have hv_pos : 0 < v ⬝ᵥ v := by
    rw [← vecNormSq_def]
    exact lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm (mt (vecNormSq_eq_zero_iff v).mp hv))
  have hcoeff : 0 < lam * c / (lam + c) := div_pos (mul_pos hlam hc) (by linarith)
  exact lt_of_lt_of_le (mul_pos hcoeff hv_pos) (lindyQLimit_ge_smul_one hlam hc hB v)

end InfiniteHorizonRiccatiQ

end Papers.arxiv_2309_12735
