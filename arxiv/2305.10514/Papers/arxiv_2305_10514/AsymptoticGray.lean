module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge R. Bolaños-Servín, "Asymptotic
   equivalence of a subclass of WCLT non degenerate GKSL generator", arXiv:2305.10514 (v2),
   https://arxiv.org/abs/2305.10514v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
public import Papers.arxiv_2305_10514.Defs

/-!
# Gray's Asymptotic Eigenvalue Theorem, Circulant Approximations, and Block Norm Bounds

This module formalizes:
- **Theorem 2**: Asymptotically equivalent sequences of matrices have the
  same limiting eigenvalue moments $\lim_{n \to \infty} \frac{1}{n}\sum_{k=0}^{n-1} \alpha_{n,k}^s$
  for every integer $s \ge 1$, and consequently the same limiting polynomial spectral averages
  (Equation (1) / `\label{Hoff}`).
- **Gray's Circulant Approximation** (Equation (2) / `\label{gray}` and Equation (9) /
  `\label{circ-matrix}`): For any symbol $t \in \ell^1(\mathbb{Z})$, the Toeplitz sequence
  $T_0^{(n)} = (t_{i-j})_{0 \le i, j < n}$ and Gray's circulant sequence $C^{(n)}$ with first row
  given by $\tilde{c}_0 = t_0$ and $\tilde{c}_j = t_{-j} + t_{n-j}$ ($1 \le j \le n - 1$) satisfy
  uniform operator-norm bounds $\|T_0^{(n)}\|, \|C^{(n)}\| \le \|t\|_{\ell^1(\mathbb{Z})}$ and
  $T_0^{(n)} \sim C^{(n)}$.
- **Lemmas 12 and 13**: Operator-norm identities for direct sums of matrices (`blockDiagonal'`
  and `finBlockDiag`) and the principal submatrix norm bound
  $\|T_{-j}^{(n)} \oplus T_{n-j}^{(n)}\| \le \|T_0^{(n)}\|$.

## Source correspondence
- Section 2.1 (Theorem 2 / `\label{gray-theo}`, Equation (1) / `\label{Hoff}`), Section 2.2
  (Equation (2) / `\label{gray}`), and Section 4 (Equation (9) / `\label{circ-matrix}`, Lemma 12,
  Lemma 13).

## Formalization Notes
- None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_10514

open scoped BigOperators Matrix ComplexOrder
open Polynomial

section OperatorNormHelpers

/-- Submultiplicativity of `Matrix.l2OpNorm` for powers:
$\|A^k\|_{\mathrm{op}} \le \|A\|_{\mathrm{op}}^k$ for $k \ge 1$. -/
theorem l2OpNorm_pow_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∀ k : ℕ, 1 ≤ k → Matrix.l2OpNorm (A ^ k) ≤ Matrix.l2OpNorm A ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ, pow_succ]
    calc Matrix.l2OpNorm (A ^ (k + 1) * A)
        ≤ Matrix.l2OpNorm (A ^ (k + 1)) * Matrix.l2OpNorm A :=
          Matrix.l2OpNorm_mul_le _ _
      _ ≤ Matrix.l2OpNorm A ^ (k + 1) * Matrix.l2OpNorm A :=
          mul_le_mul_of_nonneg_right (l2OpNorm_pow_le A (k + 1) (by omega))
            (Matrix.l2OpNorm_nonneg A)

/-- Triangle inequality for finite sums in `Matrix.l2OpNorm`. -/
theorem l2OpNorm_sum_le {ι : Type*} {p q : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin p) (Fin q) ℂ) :
    Matrix.l2OpNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Matrix.l2OpNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.l2OpNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.l2OpNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Homogeneity of `Matrix.l2OpNorm` under scalar multiplication. -/
theorem l2OpNorm_smul_le {p q : ℕ} (c : ℂ) (A : Matrix (Fin p) (Fin q) ℂ) :
    Matrix.l2OpNorm (c • A) ≤ ‖c‖ * Matrix.l2OpNorm A := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg c) (Matrix.l2OpNorm_nonneg A)) fun v ↦ ?_
  have hlin : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (c • A) v =
      c • (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [hlin, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm v) (norm_nonneg c)

private lemma toEuclideanLin_clm_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (v : EuclideanSpace ℂ (Fin q)) (i : Fin p) :
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A v).ofLp i =
      ∑ j : Fin q, A i j * v.ofLp j := by
  simp [Matrix.mulVec, dotProduct]

private lemma l2OpNorm_sq_mulVec_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (v : Fin q → ℂ) :
    ∑ i : Fin p, ‖∑ j : Fin q, A i j * v j‖ ^ 2 ≤
      Matrix.l2OpNorm A ^ 2 * ∑ j : Fin q, ‖v j‖ ^ 2 := by
  let w : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 v
  have hop := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm w
  rw [← Matrix.l2OpNorm_def] at hop
  set x : ℝ := ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A w‖
  set y : ℝ := ‖w‖
  have hx : x ^ 2 = ∑ i : Fin p, ‖∑ j : Fin q, A i j * v j‖ ^ 2 := by
    simp only [x, EuclideanSpace.norm_sq_eq, toEuclideanLin_clm_apply, w]
  have hy : y ^ 2 = ∑ j : Fin q, ‖v j‖ ^ 2 := by
    simp only [y, EuclideanSpace.norm_sq_eq, w]
  rw [← hx, ← hy, ← mul_pow]
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ Matrix.l2OpNorm A * y := mul_nonneg (Matrix.l2OpNorm_nonneg A) (norm_nonneg _)
  nlinarith

/-- Coordinate quadratic bound criterion for `Matrix.l2OpNorm A ≤ C`. -/
theorem l2OpNorm_le_of_sq_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin q → ℂ,
      ∑ i : Fin p, ‖∑ j : Fin q, A i j * v j‖ ^ 2 ≤ C ^ 2 * ∑ j : Fin q, ‖v j‖ ^ 2) :
    Matrix.l2OpNorm A ≤ C := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  set x : ℝ := ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A v‖
  set y : ℝ := ‖v‖
  have hsq : x ^ 2 ≤ (C * y) ^ 2 := by
    have hx : x ^ 2 = ∑ i : Fin p, ‖∑ j : Fin q, A i j * v.ofLp j‖ ^ 2 := by
      simp only [x, EuclideanSpace.norm_sq_eq, toEuclideanLin_clm_apply]
    have hy : y ^ 2 = ∑ j : Fin q, ‖v.ofLp j‖ ^ 2 := by
      simp only [y, EuclideanSpace.norm_sq_eq]
    rw [hx, mul_pow, hy]
    exact h v.ofLp
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ C * y := mul_nonneg hC (norm_nonneg _)
  nlinarith

/-- Coordinate quadratic lower bound criterion for `C ≤ Matrix.l2OpNorm A`. -/
theorem le_l2OpNorm_of_sq_ge {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) {C : ℝ}
    (v : Fin q → ℂ) (hv : v ≠ 0)
    (h : C ^ 2 * ∑ j : Fin q, ‖v j‖ ^ 2 ≤ ∑ i : Fin p, ‖∑ j : Fin q, A i j * v j‖ ^ 2) :
    C ≤ Matrix.l2OpNorm A := by
  by_cases hC : 0 ≤ C
  · let w : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 v
    set x : ℝ := ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A w‖
    set y : ℝ := ‖w‖
    have hx : x ^ 2 = ∑ i : Fin p, ‖∑ j : Fin q, A i j * v j‖ ^ 2 := by
      simp only [x, EuclideanSpace.norm_sq_eq, toEuclideanLin_clm_apply, w]
    have hy : y ^ 2 = ∑ j : Fin q, ‖v j‖ ^ 2 := by
      simp only [y, EuclideanSpace.norm_sq_eq, w]
    have hop : x ≤ Matrix.l2OpNorm A * y := by
      rw [Matrix.l2OpNorm_def]
      exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm w
    have hx0 : 0 ≤ x := norm_nonneg _
    have hy0 : 0 ≤ y := norm_nonneg _
    have hA0 : 0 ≤ Matrix.l2OpNorm A := Matrix.l2OpNorm_nonneg A
    have hyz : y ≠ 0 := by
      intro hy0'
      apply hv
      funext j
      have hysq : ∑ k : Fin q, ‖v k‖ ^ 2 = 0 := by rw [← hy, hy0']; ring
      have hsum_zero : ‖v j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hysq j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_zero)
    have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
    have h1 : (C * y) ^ 2 ≤ (Matrix.l2OpNorm A * y) ^ 2 := by
      calc (C * y) ^ 2 = C ^ 2 * y ^ 2 := by ring
        _ ≤ x ^ 2 := by rw [hx, hy]; exact h
        _ ≤ (Matrix.l2OpNorm A * y) ^ 2 := by nlinarith
    have h2 : C * y ≤ Matrix.l2OpNorm A * y := by
      nlinarith [mul_nonneg hC hy0, mul_nonneg hA0 hy0]
    exact le_of_mul_le_mul_right h2 hypos
  · exact (le_of_lt (lt_of_not_ge hC)).trans (Matrix.l2OpNorm_nonneg A)

/-- Operator norm bound $\|S^{(n)}\|_{\mathrm{op}} \le 1$ for the left shift. -/
theorem l2OpNorm_leftShift_le (n : ℕ) : Matrix.l2OpNorm (leftShift n) ≤ 1 := by
  refine l2OpNorm_le_of_sq_le (leftShift n) zero_le_one fun v ↦ ?_
  rw [one_pow, one_mul]
  have hterm (i : Fin n) :
      ‖∑ j : Fin n, leftShift n i j * v j‖ ^ 2 ≤
        if h : (i : ℕ) + 1 < n then ‖v ⟨(i : ℕ) + 1, h⟩‖ ^ 2 else 0 := by
    by_cases h : (i : ℕ) + 1 < n
    · simp only [h, ↓reduceDIte]
      let k : Fin n := ⟨(i : ℕ) + 1, h⟩
      rw [Finset.sum_eq_single k]
      · simp [k, leftShift_apply]
      · intro j _ hj
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun h1 ↦ hj (Fin.ext h1.symm)
        simp [leftShift_apply, hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · simp only [h, ↓reduceDIte]
      have hzero : (∑ j : Fin n, leftShift n i j * v j) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
        simp [leftShift_apply, hne]
      simp [hzero]
  calc ∑ i : Fin n, ‖∑ j : Fin n, leftShift n i j * v j‖ ^ 2
      ≤ ∑ i : Fin n, if h : (i : ℕ) + 1 < n then ‖v ⟨(i : ℕ) + 1, h⟩‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ ∑ j : Fin n, ‖v j‖ ^ 2 := by
        cases n with
        | zero => simp
        | succ m =>
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          have h1 : ∀ i : Fin m,
              (if h : ((i.castSucc : Fin (m + 1)) : ℕ) + 1 < m + 1 then
                ‖v ⟨((i.castSucc : Fin (m + 1)) : ℕ) + 1, h⟩‖ ^ 2 else 0) =
                ‖v i.succ‖ ^ 2 := by
            intro i
            have hlt : ((i.castSucc : Fin (m + 1)) : ℕ) + 1 < m + 1 := by simp [i.2]
            simp only [hlt, ↓reduceDIte]
            rfl
          simp only [h1, Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
          linarith [sq_nonneg ‖v 0‖]

theorem l2OpNorm_leftShift_pow_le (n m : ℕ) :
    Matrix.l2OpNorm (leftShift n ^ m) ≤ 1 := by
  cases m with
  | zero => simpa only [pow_zero] using Matrix.l2OpNorm_one_le
  | succ m =>
    calc Matrix.l2OpNorm (leftShift n ^ (m + 1))
        ≤ Matrix.l2OpNorm (leftShift n) ^ (m + 1) := l2OpNorm_pow_le _ _ (by omega)
      _ ≤ 1 ^ (m + 1) := pow_le_pow_left₀ (Matrix.l2OpNorm_nonneg _) (l2OpNorm_leftShift_le n) _
      _ = 1 := one_pow _

theorem l2OpNorm_leftShift_conjTranspose_pow_le (n m : ℕ) :
    Matrix.l2OpNorm ((leftShift n)ᴴ ^ m) ≤ 1 := by
  rw [← Matrix.conjTranspose_pow, Matrix.l2OpNorm_conjTranspose]
  exact l2OpNorm_leftShift_pow_le n m

/-- Operator norm bound $\|J^{(n)}\|_{\mathrm{op}} \le 1$ for the cyclic left shift. -/
theorem l2OpNorm_cyclicLeftShift_le (n : ℕ) : Matrix.l2OpNorm (cyclicLeftShift n) ≤ 1 := by
  refine l2OpNorm_le_of_sq_le (cyclicLeftShift n) zero_le_one fun v ↦ ?_
  rw [one_pow, one_mul]
  cases n with
  | zero => simp
  | succ m =>
    have hterm (i : Fin (m + 1)) :
        ‖∑ j : Fin (m + 1), cyclicLeftShift (m + 1) i j * v j‖ ^ 2 =
          ‖v ⟨((i : ℕ) + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩‖ ^ 2 := by
      congr 1
      let k : Fin (m + 1) := ⟨((i : ℕ) + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      rw [Finset.sum_eq_single k]
      · simp [k, cyclicLeftShift_apply]
      · intro j _ hj
        have hne : ((i : ℕ) + 1) % (m + 1) ≠ (j : ℕ) := fun h1 ↦ hj (Fin.ext h1.symm)
        simp [cyclicLeftShift_apply, hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hterm]
    let e : Fin (m + 1) ≃ Fin (m + 1) :=
      { toFun := fun i ↦ ⟨((i : ℕ) + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
        invFun := fun j ↦ ⟨((j : ℕ) + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
        left_inv := fun i ↦ by
          ext; dsimp only
          rw [Nat.mod_add_mod, add_assoc]
          have heq : (i : ℕ) + (1 + m) = (m + 1) + (i : ℕ) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
        right_inv := fun j ↦ by
          ext; dsimp only
          rw [Nat.mod_add_mod, add_assoc]
          have heq : (j : ℕ) + (m + 1) = (m + 1) + (j : ℕ) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt j.2] }
    exact le_of_eq (Fintype.sum_equiv e (fun i ↦ ‖v (e i)‖ ^ 2) (fun j ↦ ‖v j‖ ^ 2) fun _ ↦ rfl)

theorem l2OpNorm_cyclicLeftShift_pow_le (n m : ℕ) :
    Matrix.l2OpNorm (cyclicLeftShift n ^ m) ≤ 1 := by
  cases m with
  | zero => simpa only [pow_zero] using Matrix.l2OpNorm_one_le
  | succ m =>
    calc Matrix.l2OpNorm (cyclicLeftShift n ^ (m + 1))
        ≤ Matrix.l2OpNorm (cyclicLeftShift n) ^ (m + 1) := l2OpNorm_pow_le _ _ (by omega)
      _ ≤ 1 ^ (m + 1) :=
          pow_le_pow_left₀ (Matrix.l2OpNorm_nonneg _) (l2OpNorm_cyclicLeftShift_le n) _
      _ = 1 := one_pow _

theorem l2OpNorm_cyclicLeftShift_conjTranspose_pow_le (n m : ℕ) :
    Matrix.l2OpNorm ((cyclicLeftShift n)ᴴ ^ m) ≤ 1 := by
  rw [← Matrix.conjTranspose_pow, Matrix.l2OpNorm_conjTranspose]
  exact l2OpNorm_cyclicLeftShift_pow_le n m

end OperatorNormHelpers

section GrayEigenvalueTheorem

/-- Telescoping power difference bound $|A^s - B^s| \le s M^{s-1} |A - B|$ for $s \ge 1$ and
$\|A\|_{\mathrm{op}}, \|B\|_{\mathrm{op}} \le M$. -/
theorem hsNorm_pow_sub_pow_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {M : ℝ}
    (hA : Matrix.l2OpNorm A ≤ M) (hB : Matrix.l2OpNorm B ≤ M) :
    ∀ s : ℕ, 1 ≤ s → hsNorm (A ^ s - B ^ s) ≤ (s : ℝ) * M ^ (s - 1) * hsNorm (A - B)
  | 0, hs => by omega
  | 1, _ => by simp
  | s + 2, _ => by
    have hM : 0 ≤ M := (Matrix.l2OpNorm_nonneg A).trans hA
    have hid : A ^ (s + 2) - B ^ (s + 2) =
        A ^ (s + 1) * (A - B) + (A ^ (s + 1) - B ^ (s + 1)) * B := by
      noncomm_ring
    rw [hid]
    have hAs : Matrix.l2OpNorm (A ^ (s + 1)) ≤ M ^ (s + 1) :=
      (l2OpNorm_pow_le A (s + 1) (by omega)).trans
        (pow_le_pow_left₀ (Matrix.l2OpNorm_nonneg A) hA _)
    have h1 : hsNorm (A ^ (s + 1) * (A - B)) ≤ M ^ (s + 1) * hsNorm (A - B) :=
      (hsNorm_mul_le_l2OpNorm_mul_hsNorm _ _).trans
        (mul_le_mul_of_nonneg_right hAs (hsNorm_nonneg _))
    have h2 : hsNorm ((A ^ (s + 1) - B ^ (s + 1)) * B) ≤
        ((s + 1 : ℕ) : ℝ) * M ^ s * hsNorm (A - B) * M := by
      calc hsNorm ((A ^ (s + 1) - B ^ (s + 1)) * B)
          ≤ hsNorm (A ^ (s + 1) - B ^ (s + 1)) * Matrix.l2OpNorm B :=
            hsNorm_mul_le_hsNorm_mul_l2OpNorm _ _
        _ ≤ (((s + 1 : ℕ) : ℝ) * M ^ s * hsNorm (A - B)) * M :=
            mul_le_mul (hsNorm_pow_sub_pow_le A B hA hB (s + 1) (by omega)) hB
              (Matrix.l2OpNorm_nonneg B)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM _)) (hsNorm_nonneg _))
    have hexp : s + 2 - 1 = s + 1 := by omega
    calc hsNorm (A ^ (s + 1) * (A - B) + (A ^ (s + 1) - B ^ (s + 1)) * B)
        ≤ hsNorm (A ^ (s + 1) * (A - B)) + hsNorm ((A ^ (s + 1) - B ^ (s + 1)) * B) :=
          hsNorm_add_le _ _
      _ ≤ M ^ (s + 1) * hsNorm (A - B) +
            ((s + 1 : ℕ) : ℝ) * M ^ s * hsNorm (A - B) * M :=
          add_le_add h1 h2
      _ = ((s + 2 : ℕ) : ℝ) * M ^ (s + 2 - 1) * hsNorm (A - B) := by
          rw [hexp, pow_succ]
          simp only [Nat.cast_add, Nat.cast_one]
          ring

/-- Normalized trace-power difference bound:
$\left|\frac{1}{n}\mathrm{tr}(A^s) - \frac{1}{n}\mathrm{tr}(B^s)\right| \le s M^{s-1} |A - B|_n$. -/
theorem norm_trace_pow_sub_div_le {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ) {M : ℝ}
    (hA : Matrix.l2OpNorm A ≤ M) (hB : Matrix.l2OpNorm B ≤ M) (s : ℕ) (hs : 1 ≤ s) :
    ‖(A ^ s).trace / (n : ℂ) - (B ^ s).trace / (n : ℂ)‖ ≤
      (s : ℝ) * M ^ (s - 1) * normHsNorm n (A - B) := by
  have htr : (A ^ s).trace / (n : ℂ) - (B ^ s).trace / (n : ℂ) =
      ((A ^ s - B ^ s).trace) / (n : ℂ) := by
    rw [Matrix.trace_sub, sub_div]
  rw [htr, norm_div, Complex.norm_natCast]
  calc ‖(A ^ s - B ^ s).trace‖ / (n : ℝ)
      ≤ normHsNorm n (A ^ s - B ^ s) := norm_trace_div_le_normHsNorm hn _
    _ = hsNorm (A ^ s - B ^ s) / Real.sqrt n := rfl
    _ ≤ ((s : ℝ) * M ^ (s - 1) * hsNorm (A - B)) / Real.sqrt n :=
        div_le_div_of_nonneg_right (hsNorm_pow_sub_pow_le A B hA hB s hs) (Real.sqrt_nonneg _)
    _ = (s : ℝ) * M ^ (s - 1) * normHsNorm n (A - B) := by
        rw [normHsNorm_def]; ring

/-- Trace-moment asymptotic equivalence: if $A_n \sim B_n$, then for every integer $s \ge 1$,
$\frac{1}{n}\mathrm{tr}(A_n^s) - \frac{1}{n}\mathrm{tr}(B_n^s) \to 0$ as $n \to \infty$. -/
theorem tendsto_trace_pow_sub_div_of_asymptoticallyEquivalent
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hab : AsymptoticallyEquivalent (d := id) A B) (s : ℕ) (hs : 1 ≤ s) :
    Filter.Tendsto
      (fun n : ℕ ↦ (A n ^ s).trace / (n : ℂ) - (B n ^ s).trace / (n : ℂ))
      Filter.atTop (nhds 0) := by
  obtain ⟨⟨M, hM⟩, htend⟩ := hab
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦ ((s : ℝ) * M ^ (s - 1)) * normHsNorm n (A n - B n))
      Filter.atTop (nhds (((s : ℝ) * M ^ (s - 1)) * 0)) :=
    htend.const_mul _
  rw [mul_zero] at hconst
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact norm_trace_pow_sub_div_le (by omega) (A n) (B n)
    (hM n hn).1.le (hM n hn).2.le s hs

/-- Let $\{A_n\}_{n \ge 1}$ and $\{B_n\}_{n \ge 1}$ be asymptotically equivalent sequences of
matrices with eigenvalues (roots of the characteristic polynomial counted with algebraic
multiplicity) $\alpha_{n, k}$ and $\beta_{n, k}$.
If $\lim_{n \to \infty} \frac{1}{n} \sum_{k} \alpha_{n,k}^s = L$ for a positive integer $s \ge 1$,
then $\lim_{n \to \infty} \frac{1}{n} \sum_{k} \beta_{n,k}^s = L$. -/
theorem tendsto_eigenvalue_moment_of_asymptoticallyEquivalent
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hab : AsymptoticallyEquivalent (d := id) A B) (s : ℕ) (hs : 1 ≤ s) {L : ℂ}
    (hconv : Filter.Tendsto
      (fun n : ℕ ↦ ((A n).charpoly.roots.map (fun z : ℂ ↦ z ^ s)).sum / (n : ℂ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((B n).charpoly.roots.map (fun z : ℂ ↦ z ^ s)).sum / (n : ℂ))
      Filter.atTop (nhds L) := by
  have htrA (n : ℕ) :
      ((A n).charpoly.roots.map (fun z : ℂ ↦ z ^ s)).sum = (A n ^ s).trace := by
    have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
      (IsAlgClosed.splits (A n).charpoly) (X ^ s : ℂ[X])
    simpa [Polynomial.aeval_X_pow] using h.symm
  have htrB (n : ℕ) :
      ((B n).charpoly.roots.map (fun z : ℂ ↦ z ^ s)).sum = (B n ^ s).trace := by
    have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
      (IsAlgClosed.splits (B n).charpoly) (X ^ s : ℂ[X])
    simpa [Polynomial.aeval_X_pow] using h.symm
  simp_rw [htrA] at hconv
  simp_rw [htrB]
  have hdiff := tendsto_trace_pow_sub_div_of_asymptoticallyEquivalent hab s hs
  have hsub := hconv.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  ring

/-- For asymptotically equivalent sequences $A_n \sim B_n$ and any integer $s \ge 1$, the $s$-th
eigenvalue moments of $A_n$ converge to $L$ if and only if those of $B_n$ converge to $L$. -/
theorem tendsto_eigenvalue_moment_iff_of_asymptoticallyEquivalent
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hab : AsymptoticallyEquivalent (d := id) A B) (s : ℕ) (hs : 1 ≤ s) (L : ℂ) :
    Filter.Tendsto
        (fun n : ℕ ↦ ((A n).charpoly.roots.map (fun z : ℂ ↦ z ^ s)).sum / (n : ℂ))
        Filter.atTop (nhds L) ↔
      Filter.Tendsto
        (fun n : ℕ ↦ ((B n).charpoly.roots.map (fun z : ℂ ↦ z ^ s)).sum / (n : ℂ))
        Filter.atTop (nhds L) :=
  ⟨tendsto_eigenvalue_moment_of_asymptoticallyEquivalent hab s hs,
    tendsto_eigenvalue_moment_of_asymptoticallyEquivalent hab.symm s hs⟩

/-- For asymptotically equivalent sequences $A_n \sim B_n$ and any complex polynomial
$p \in \mathbb{C}[X]$, if the eigenvalue averages $\frac{1}{n}\sum_k p(\alpha_{n,k})$ converge to
$L$, then $\frac{1}{n}\sum_k p(\beta_{n,k})$ also converge to $L$. -/
theorem tendsto_eigenvalue_poly_avg_of_asymptoticallyEquivalent
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hab : AsymptoticallyEquivalent (d := id) A B) (p : ℂ[X]) {L : ℂ}
    (hconv : Filter.Tendsto
      (fun n : ℕ ↦ ((A n).charpoly.roots.map p.eval).sum / (n : ℂ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((B n).charpoly.roots.map p.eval).sum / (n : ℂ))
      Filter.atTop (nhds L) := by
  have htrA (n : ℕ) :
      ((A n).charpoly.roots.map p.eval).sum = (aeval (A n) p).trace :=
    (Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
      (IsAlgClosed.splits (A n).charpoly) p).symm
  have htrB (n : ℕ) :
      ((B n).charpoly.roots.map p.eval).sum = (aeval (B n) p).trace :=
    (Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
      (IsAlgClosed.splits (B n).charpoly) p).symm
  simp_rw [htrA] at hconv
  simp_rw [htrB]
  have hdiff : Filter.Tendsto
      (fun n : ℕ ↦ (aeval (A n) p).trace / (n : ℂ) - (aeval (B n) p).trace / (n : ℂ))
      Filter.atTop (nhds 0) := by
    obtain ⟨⟨M, hM⟩, htend⟩ := hab
    let C : ℝ := ∑ d ∈ p.support, ‖p.coeff d‖ * ((d : ℝ) * M ^ (d - 1))
    have hconst : Filter.Tendsto (fun n : ℕ ↦ C * normHsNorm n (A n - B n))
        Filter.atTop (nhds (C * 0)) := htend.const_mul C
    rw [mul_zero] at hconst
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have halg (X : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
        (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c * X).trace = c * X.trace := by
      have heq : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c * X = c • X := by
        ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul]
      rw [heq, Matrix.trace_smul, smul_eq_mul]
    have hterm (d : ℕ) :
        ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) (p.coeff d) * A n ^ d).trace / (n : ℂ) -
          ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) (p.coeff d) * B n ^ d).trace / (n : ℂ) =
        p.coeff d * ((A n ^ d).trace / (n : ℂ) - (B n ^ d).trace / (n : ℂ)) := by
      rw [halg, halg, mul_div_assoc, mul_div_assoc, ← mul_sub]
    have hexp : (aeval (A n) p).trace / (n : ℂ) - (aeval (B n) p).trace / (n : ℂ) =
        ∑ d ∈ p.support, p.coeff d *
          ((A n ^ d).trace / (n : ℂ) - (B n ^ d).trace / (n : ℂ)) := by
      simp only [aeval_def, eval₂_eq_sum, sum_def, Matrix.trace_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib, hterm]
    rw [hexp]
    calc ‖∑ d ∈ p.support, p.coeff d *
            ((A n ^ d).trace / (n : ℂ) - (B n ^ d).trace / (n : ℂ))‖
        ≤ ∑ d ∈ p.support,
            ‖p.coeff d * ((A n ^ d).trace / (n : ℂ) - (B n ^ d).trace / (n : ℂ))‖ :=
          norm_sum_le p.support (fun d ↦
            p.coeff d * ((A n ^ d).trace / (n : ℂ) - (B n ^ d).trace / (n : ℂ)))
      _ = ∑ d ∈ p.support,
            ‖p.coeff d‖ * ‖(A n ^ d).trace / (n : ℂ) - (B n ^ d).trace / (n : ℂ)‖ := by
          simp_rw [norm_mul]
      _ ≤ ∑ d ∈ p.support, ‖p.coeff d‖ *
            (((d : ℝ) * M ^ (d - 1)) * normHsNorm n (A n - B n)) := by
          refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          cases d with
          | zero => simp
          | succ d =>
            exact norm_trace_pow_sub_div_le (by omega) (A n) (B n)
              (hM n hn).1.le (hM n hn).2.le (d + 1) (by omega)
      _ = C * normHsNorm n (A n - B n) := by
          simp only [C, Finset.sum_mul, mul_assoc]
  have hsub := hconv.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  ring

end GrayEigenvalueTheorem

section GrayCirculantApproximation

/-- Gray's circulant first-row coefficients $\tilde{c}_j^{(n)}$ for $j = 0, \dots, n - 1$:
$\tilde{c}_0^{(n)} = t_0$ and $\tilde{c}_j^{(n)} = t_{-j} + t_{n-j}$ for $1 \le j \le n - 1$. -/
def grayCirculantCoeff (t : ℤ → ℂ) (n : ℕ) (j : Fin n) : ℂ :=
  if (j : ℕ) = 0 then t 0 else t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ))

theorem grayCirculantCoeff_def (t : ℤ → ℂ) (n : ℕ) (j : Fin n) :
    grayCirculantCoeff t n j =
      if (j : ℕ) = 0 then t 0 else t (-(j : ℤ)) + t ((n : ℤ) - (j : ℤ)) := rfl

/-- Gray's circulant matrix $C^{(n)} = (\tilde{c}_{(j - i) \bmod n}^{(n)})_{0 \le i, j < n}$. -/
def grayCirculantMatrix (t : ℤ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    grayCirculantCoeff t n
      ⟨(n - (i : ℕ) + (j : ℕ)) % n,
        Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))⟩

theorem grayCirculantMatrix_apply (t : ℤ → ℂ) (n : ℕ) (i j : Fin n) :
    grayCirculantMatrix t n i j =
      grayCirculantCoeff t n
        ⟨(n - (i : ℕ) + (j : ℕ)) % n,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))⟩ := rfl

/-- Identification of `grayCirculantMatrix t n` with Mathlib's canonical `Matrix.circulant`. -/
theorem grayCirculantMatrix_eq_circulant (t : ℤ → ℂ) (n : ℕ) [NeZero n] :
    grayCirculantMatrix t n = Matrix.circulant (fun k : Fin n ↦ grayCirculantCoeff t n (-k)) := by
  ext i j
  rw [grayCirculantMatrix_apply, Matrix.circulant_apply, neg_sub]
  congr 1

/-- Shift expansion of an $n \times n$ Toeplitz matrix:
$T_0^{(n)} = \sum_{k=0}^{n-1} t_{-k} S^k + \sum_{k=1}^{n-1} t_k S^{*k}$. -/
theorem toeplitz_eq_sum_leftShift (t : ℤ → ℂ) (n : ℕ) :
    Matrix.toeplitz n t =
      (∑ k ∈ Finset.range n, t (-(k : ℤ)) • (leftShift n ^ k)) +
        ∑ k ∈ Finset.Ico 1 n, t (k : ℤ) • ((leftShift n)ᴴ ^ k) := by
  ext i j
  rw [Matrix.toeplitz_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, leftShift_pow_apply, leftShift_conjTranspose_pow_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · let k₀ : ℕ := (j : ℕ) - (i : ℕ)
    have hk₀ : k₀ ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k₀]
    · have hsum2 : (∑ k ∈ Finset.Ico 1 n, if (j : ℕ) + k = (i : ℕ) then t (k : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hne : ¬((j : ℕ) + k = (i : ℕ)) := by omega
        simp [hne]
      have heq1 : (i : ℕ) + k₀ = (j : ℕ) := by omega
      have hcast : ((i : ℤ) - (j : ℤ)) = -(k₀ : ℤ) := by omega
      simp [k₀, heq1, hsum2, hcast]
    · intro k _ hk
      have hne : ¬((i : ℕ) + k = (j : ℕ)) := by omega
      simp [hne]
    · intro hmem; exact absurd hk₀ hmem
  · let k₀ : ℕ := (i : ℕ) - (j : ℕ)
    have hk₀ : k₀ ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsum1 :
        (∑ k ∈ Finset.range n, if (i : ℕ) + k = (j : ℕ) then t (-(k : ℤ)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : ¬((i : ℕ) + k = (j : ℕ)) := by omega
      simp [hne]
    rw [hsum1, zero_add, Finset.sum_eq_single k₀]
    · have heq1 : (j : ℕ) + k₀ = (i : ℕ) := by omega
      have hcast : ((i : ℤ) - (j : ℤ)) = (k₀ : ℤ) := by omega
      simp [k₀, heq1, hcast]
    · intro k _ hk
      have hne : ¬((j : ℕ) + k = (i : ℕ)) := by omega
      simp [hne]
    · intro hmem; exact absurd hk₀ hmem

/-- Shift expansion of Gray's circulant matrix:
$C^{(n)} = \sum_{j : \mathrm{Fin}\, n} \tilde{c}_j^{(n)} J^j$. -/
theorem grayCirculantMatrix_eq_sum_cyclicLeftShift (t : ℤ → ℂ) (n : ℕ) :
    grayCirculantMatrix t n =
      ∑ j : Fin n, grayCirculantCoeff t n j • (cyclicLeftShift n ^ (j : ℕ)) := by
  ext i k
  rw [grayCirculantMatrix_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, cyclicLeftShift_pow_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  let j₀ : Fin n := ⟨(n - (i : ℕ) + (k : ℕ)) % n, Nat.mod_lt _ hn⟩
  rw [Finset.sum_eq_single j₀]
  · have hmod : ((i : ℕ) + (j₀ : ℕ)) % n = (k : ℕ) := by
      dsimp only [j₀]
      rw [Nat.add_mod_mod]
      have heq : (i : ℕ) + (n - (i : ℕ) + (k : ℕ)) = n + (k : ℕ) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt k.2]
    simp [j₀, hmod]
  · intro j _ hj
    have hne : ¬(((i : ℕ) + (j : ℕ)) % n = (k : ℕ)) := by
      intro hmod
      apply hj
      ext
      dsimp only [j₀]
      have heq : n - (i : ℕ) + (k : ℕ) = n - (i : ℕ) + (((i : ℕ) + (j : ℕ)) % n) := by rw [hmod]
      rw [heq, Nat.add_mod_mod]
      have heq2 : n - (i : ℕ) + ((i : ℕ) + (j : ℕ)) = n + (j : ℕ) := by omega
      rw [heq2, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

/-- Uniform operator-norm bound $\|T_0^{(n)}\|_{\mathrm{op}} \le \sum_{m \in \mathbb{Z}} \|t(m)\|$
for $t \in \ell^1(\mathbb{Z})$. -/
theorem l2OpNorm_toeplitz_le_tsum {t : ℤ → ℂ} (ht : Summable (fun m : ℤ ↦ ‖t m‖)) (n : ℕ) :
    Matrix.l2OpNorm (Matrix.toeplitz n t) ≤ ∑' m : ℤ, ‖t m‖ := by
  rw [toeplitz_eq_sum_leftShift]
  let S : Finset ℤ := Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1)
  calc Matrix.l2OpNorm
        ((∑ k ∈ Finset.range n, t (-(k : ℤ)) • (leftShift n ^ k)) +
          ∑ k ∈ Finset.Ico 1 n, t (k : ℤ) • ((leftShift n)ᴴ ^ k))
      ≤ Matrix.l2OpNorm (∑ k ∈ Finset.range n, t (-(k : ℤ)) • (leftShift n ^ k)) +
          Matrix.l2OpNorm (∑ k ∈ Finset.Ico 1 n, t (k : ℤ) • ((leftShift n)ᴴ ^ k)) :=
        Matrix.l2OpNorm_add_le _ _
    _ ≤ (∑ k ∈ Finset.range n, ‖t (-(k : ℤ))‖) + (∑ k ∈ Finset.Ico 1 n, ‖t (k : ℤ)‖) := by
        refine add_le_add ?_ ?_
        · refine (l2OpNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          calc Matrix.l2OpNorm (t (-(k : ℤ)) • (leftShift n ^ k))
              ≤ ‖t (-(k : ℤ))‖ * Matrix.l2OpNorm (leftShift n ^ k) := l2OpNorm_smul_le _ _
            _ ≤ ‖t (-(k : ℤ))‖ * 1 :=
                mul_le_mul_of_nonneg_left (l2OpNorm_leftShift_pow_le n k) (norm_nonneg _)
            _ = ‖t (-(k : ℤ))‖ := mul_one _
        · refine (l2OpNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          calc Matrix.l2OpNorm (t (k : ℤ) • ((leftShift n)ᴴ ^ k))
              ≤ ‖t (k : ℤ)‖ * Matrix.l2OpNorm ((leftShift n)ᴴ ^ k) := l2OpNorm_smul_le _ _
            _ ≤ ‖t (k : ℤ)‖ * 1 :=
                mul_le_mul_of_nonneg_left (l2OpNorm_leftShift_conjTranspose_pow_le n k)
                  (norm_nonneg _)
            _ = ‖t (k : ℤ)‖ := mul_one _
    _ ≤ ∑ m ∈ S, ‖t m‖ := by
        let A₁ : Finset ℤ := Finset.image (fun k : ℕ ↦ -(k : ℤ)) (Finset.range n)
        let A₂ : Finset ℤ := Finset.image (fun k : ℕ ↦ (k : ℤ)) (Finset.Ico 1 n)
        have hdisj : Disjoint A₁ A₂ := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_image] at hx1 hx2
          obtain ⟨k₁, _, rfl⟩ := hx1
          obtain ⟨k₂, hk₂, heq⟩ := hx2
          rw [Finset.mem_Ico] at hk₂
          omega
        have hsub : A₁ ∪ A₂ ⊆ S := by
          intro x hx
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
          rw [Finset.mem_Icc]
          rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
          · rw [Finset.mem_range] at hk; omega
          · rw [Finset.mem_Ico] at hk; omega
        have hs1 : (∑ m ∈ A₁, ‖t m‖) = ∑ k ∈ Finset.range n, ‖t (-(k : ℤ))‖ :=
          Finset.sum_image fun _ _ _ _ h ↦ Int.ofNat.inj (neg_inj.mp h)
        have hs2 : (∑ m ∈ A₂, ‖t m‖) = ∑ k ∈ Finset.Ico 1 n, ‖t (k : ℤ)‖ :=
          Finset.sum_image fun _ _ _ _ h ↦ Int.ofNat.inj h
        rw [← hs1, ← hs2, ← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑' m : ℤ, ‖t m‖ := ht.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)

/-- Uniform operator-norm bound $\|C^{(n)}\|_{\mathrm{op}} \le \sum_{m \in \mathbb{Z}} \|t(m)\|$
for $t \in \ell^1(\mathbb{Z})$. -/
theorem l2OpNorm_grayCirculantMatrix_le_tsum {t : ℤ → ℂ} (ht : Summable (fun m : ℤ ↦ ‖t m‖))
    (n : ℕ) :
    Matrix.l2OpNorm (grayCirculantMatrix t n) ≤ ∑' m : ℤ, ‖t m‖ := by
  rw [grayCirculantMatrix_eq_sum_cyclicLeftShift]
  cases n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.l2OpNorm_zero]
    exact tsum_nonneg fun _ ↦ norm_nonneg _
  | succ m =>
    let S : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
    calc Matrix.l2OpNorm
          (∑ j : Fin (m + 1),
            grayCirculantCoeff t (m + 1) j • (cyclicLeftShift (m + 1) ^ (j : ℕ)))
        ≤ ∑ j : Fin (m + 1), ‖grayCirculantCoeff t (m + 1) j‖ := by
          refine (l2OpNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          calc Matrix.l2OpNorm
                (grayCirculantCoeff t (m + 1) j • (cyclicLeftShift (m + 1) ^ (j : ℕ)))
              ≤ ‖grayCirculantCoeff t (m + 1) j‖ *
                  Matrix.l2OpNorm (cyclicLeftShift (m + 1) ^ (j : ℕ)) := l2OpNorm_smul_le _ _
            _ ≤ ‖grayCirculantCoeff t (m + 1) j‖ * 1 :=
                mul_le_mul_of_nonneg_left (l2OpNorm_cyclicLeftShift_pow_le _ _) (norm_nonneg _)
            _ = ‖grayCirculantCoeff t (m + 1) j‖ := mul_one _
      _ = ‖t 0‖ + ∑ k ∈ Finset.Ico 1 (m + 1),
            ‖t (-(k : ℤ)) + t (((m + 1 : ℕ) : ℤ) - (k : ℤ))‖ := by
          rw [Fin.sum_univ_succ]
          simp only [grayCirculantCoeff, Fin.val_zero, ↓reduceIte, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false]
          congr 1
          refine (Finset.sum_bij (fun (k : Fin m) _ ↦ (k : ℕ) + 1)
            (fun k _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h ↦ Fin.ext (by omega))
            (fun b hb ↦ ⟨⟨b - 1, by rw [Finset.mem_Ico] at hb; omega⟩,
              Finset.mem_univ _, by rw [Finset.mem_Ico] at hb; dsimp only; omega⟩)
            (fun _ _ ↦ rfl))
      _ ≤ ‖t 0‖ + ((∑ k ∈ Finset.Ico 1 (m + 1), ‖t (-(k : ℤ))‖) +
            (∑ k ∈ Finset.Ico 1 (m + 1), ‖t (((m + 1 : ℕ) : ℤ) - (k : ℤ))‖)) := by
          refine add_le_add le_rfl ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun k _ ↦ norm_add_le _ _
      _ ≤ ∑ r ∈ S, ‖t r‖ := by
          have h1 : (∑ k ∈ Finset.Ico 1 (m + 1), ‖t (-(k : ℤ))‖) =
              ∑ r ∈ Finset.Icc (-(m : ℤ)) (-1), ‖t r‖ := by
            refine Finset.sum_bij (fun (k : ℕ) _ ↦ -(k : ℤ))
              (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
              (fun _ _ _ _ h ↦ by omega)
              (fun r hr ↦ ⟨r.natAbs, by rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ico]; omega,
                by rw [Finset.mem_Icc] at hr; omega⟩)
              (fun _ _ ↦ rfl)
          have h2 : (∑ k ∈ Finset.Ico 1 (m + 1), ‖t (((m + 1 : ℕ) : ℤ) - (k : ℤ))‖) =
              ∑ r ∈ Finset.Icc 1 (m : ℤ), ‖t r‖ := by
            refine Finset.sum_bij (fun (k : ℕ) _ ↦ ((m + 1 : ℕ) : ℤ) - (k : ℤ))
              (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
              (fun _ _ _ _ h ↦ by omega)
              (fun r hr ↦ ⟨(m + 1 - r.natAbs),
                by rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ico]; omega,
                by rw [Finset.mem_Icc] at hr; omega⟩)
              (fun _ _ ↦ rfl)
          rw [h1, h2]
          have hd1 : Disjoint ({0} : Finset ℤ) (Finset.Icc (-(m : ℤ)) (-1)) := by simp
          have hd2 : Disjoint ({0} ∪ Finset.Icc (-(m : ℤ)) (-1)) (Finset.Icc 1 (m : ℤ)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hx1 hx2
            omega
          have hsub :
              ({0} ∪ Finset.Icc (-(m : ℤ)) (-1)) ∪ Finset.Icc 1 (m : ℤ) ⊆ S := by
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, S] at hx ⊢
            omega
          calc ‖t 0‖ + ((∑ r ∈ Finset.Icc (-(m : ℤ)) (-1), ‖t r‖) +
                  (∑ r ∈ Finset.Icc 1 (m : ℤ), ‖t r‖))
              = ∑ r ∈ ({0} ∪ Finset.Icc (-(m : ℤ)) (-1)) ∪ Finset.Icc 1 (m : ℤ), ‖t r‖ := by
                rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, add_assoc]
            _ ≤ ∑ r ∈ S, ‖t r‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ ≤ ∑' r : ℤ, ‖t r‖ := ht.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)

/-- Exact normalized Hilbert–Schmidt distance formula between $T_0^{(n)}$ and Gray's circulant
matrix $C^{(n)}$:
$|T_0^{(n)} - C^{(n)}|_n^2 = \frac{1}{n} \sum_{m=1}^{n-1} m (\|t_m\|^2 + \|t_{-m}\|^2)$. -/
theorem normHsNorm_toeplitz_sub_grayCirculantMatrix_sq (t : ℤ → ℂ) (n : ℕ) :
    normHsNorm n (Matrix.toeplitz n t - grayCirculantMatrix t n) ^ 2 =
      (1 / (n : ℝ)) *
        ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (‖t (m : ℤ)‖ ^ 2 + ‖t (-(m : ℤ))‖ ^ 2) := by
  rw [normHsNorm_sq]
  congr 1
  rw [hsNorm_sq]
  have hn0 : ∀ i j : Fin n,
      Complex.normSq ((Matrix.toeplitz n t - grayCirculantMatrix t n) i j) =
        if (i : ℕ) < (j : ℕ) then
          Complex.normSq (t ((n : ℤ) - ((j : ℕ) - (i : ℕ) : ℕ)))
        else if (j : ℕ) < (i : ℕ) then
          Complex.normSq (t (-((n : ℤ) - ((i : ℕ) - (j : ℕ) : ℕ))))
        else 0 := by
    intro i j
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
    rw [Matrix.sub_apply, Matrix.toeplitz_apply, grayCirculantMatrix_apply]
    by_cases hlt : (i : ℕ) < (j : ℕ)
    · simp only [hlt, ↓reduceIte]
      have hmod : (n - (i : ℕ) + (j : ℕ)) % n = (j : ℕ) - (i : ℕ) := by
        have heq : n - (i : ℕ) + (j : ℕ) = n + ((j : ℕ) - (i : ℕ)) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hne0 : (j : ℕ) - (i : ℕ) ≠ 0 := by omega
      simp only [grayCirculantCoeff, hmod, hne0, ↓reduceIte]
      have hidx : (i : ℤ) - (j : ℤ) = -(((j : ℕ) - (i : ℕ) : ℕ) : ℤ) := by omega
      rw [hidx, sub_add_cancel_left, Complex.normSq_neg]
    · by_cases hgt : (j : ℕ) < (i : ℕ)
      · simp only [hlt, hgt, ↓reduceIte]
        have hmod : (n - (i : ℕ) + (j : ℕ)) % n = n - (i : ℕ) + (j : ℕ) :=
          Nat.mod_eq_of_lt (by omega)
        have hne0 : n - (i : ℕ) + (j : ℕ) ≠ 0 := by omega
        simp only [grayCirculantCoeff, hmod, hne0, ↓reduceIte]
        have hidx1 : (i : ℤ) - (j : ℤ) = (n : ℤ) - (((n - (i : ℕ) + (j : ℕ) : ℕ) : ℤ)) := by
          omega
        have hidx2 : -(((n - (i : ℕ) + (j : ℕ) : ℕ) : ℤ)) =
            -((n : ℤ) - (((i : ℕ) - (j : ℕ) : ℕ) : ℤ)) := by omega
        rw [hidx1, sub_add_cancel_right, Complex.normSq_neg, hidx2]
      · have heq : i = j := Fin.ext (by omega)
        subst heq
        simp only [lt_self_iff_false, ↓reduceIte]
        have hmod : (n - (i : ℕ) + (i : ℕ)) % n = 0 := by
          have : n - (i : ℕ) + (i : ℕ) = n := by omega
          rw [this, Nat.mod_self]
        simp [grayCirculantCoeff]
  simp_rw [hn0, Complex.normSq_eq_norm_sq]
  cases n with
  | zero => simp
  | succ r =>
    have hupper :
        (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          if (i : ℕ) < (j : ℕ) then
            ‖t (((r + 1 : ℕ) : ℤ) - ((j : ℕ) - (i : ℕ) : ℕ))‖ ^ 2 else 0) =
          ∑ m ∈ Finset.Ico 1 (r + 1), (m : ℝ) * ‖t (m : ℤ)‖ ^ 2 := by
      rw [← Fintype.sum_prod_type']
      let P := Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ (p.1 : ℕ) < (p.2 : ℕ))
      have hf :
          (∑ p : Fin (r + 1) × Fin (r + 1),
            if (p.1 : ℕ) < (p.2 : ℕ) then
              ‖t (((r + 1 : ℕ) : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ))‖ ^ 2 else 0) =
            ∑ p ∈ P, ‖t (((r + 1 : ℕ) : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ))‖ ^ 2 := by
        rw [Finset.sum_filter]
      rw [hf]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := P) (t := Finset.Ico 1 (r + 1))
        (g := fun p : Fin (r + 1) × Fin (r + 1) ↦ r + 1 - ((p.2 : ℕ) - (p.1 : ℕ)))
        (f := fun p : Fin (r + 1) × Fin (r + 1) ↦
          ‖t (((r + 1 : ℕ) : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ))‖ ^ 2)
        (fun p hp ↦ by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [Finset.mem_Ico]; omega)
      rw [← hfib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hval : ∀ p ∈ P.filter (fun p ↦ r + 1 - ((p.2 : ℕ) - (p.1 : ℕ)) = m),
          ‖t (((r + 1 : ℕ) : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ))‖ ^ 2 = ‖t (m : ℤ)‖ ^ 2 := by
        intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hidx : ((r + 1 : ℕ) : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ) = (m : ℤ) := by omega
        rw [hidx]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      congr 1
      norm_cast
      have hcard : P.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦
          r + 1 - ((p.2 : ℕ) - (p.1 : ℕ)) = m) =
          Finset.image (fun a : Fin m ↦
            (⟨(a : ℕ), by omega⟩, ⟨(a : ℕ) + (r + 1 - m), by omega⟩)) Finset.univ := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hlt, heq⟩
          refine ⟨⟨(p.1 : ℕ), by omega⟩, Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩
        · rintro ⟨a, rfl⟩
          dsimp only
          omega
      rw [hcard, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
        have := congrArg (fun p : Fin (r + 1) × Fin (r + 1) ↦ (p.1 : ℕ)) h
        dsimp only at this; exact this)), Finset.card_fin]
    have hlower :
        (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          if ¬(i : ℕ) < (j : ℕ) then
            if (j : ℕ) < (i : ℕ) then
              ‖t (-(((r + 1 : ℕ) : ℤ) - ((i : ℕ) - (j : ℕ) : ℕ)))‖ ^ 2 else 0
          else 0) =
          ∑ m ∈ Finset.Ico 1 (r + 1), (m : ℝ) * ‖t (-(m : ℤ))‖ ^ 2 := by
      have hsimp :
          (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
            if ¬(i : ℕ) < (j : ℕ) then
              if (j : ℕ) < (i : ℕ) then
                ‖t (-(((r + 1 : ℕ) : ℤ) - ((i : ℕ) - (j : ℕ) : ℕ)))‖ ^ 2 else 0
            else 0) =
          ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
            if (j : ℕ) < (i : ℕ) then
              ‖t (-(((r + 1 : ℕ) : ℤ) - ((i : ℕ) - (j : ℕ) : ℕ)))‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h1 : (i : ℕ) < (j : ℕ)
        · have h2 : ¬((j : ℕ) < (i : ℕ)) := by omega
          simp [h1, h2]
        · simp [h1]
      rw [hsimp, Finset.sum_comm, ← Fintype.sum_prod_type']
      let P := Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ (p.1 : ℕ) < (p.2 : ℕ))
      have hf :
          (∑ p : Fin (r + 1) × Fin (r + 1),
            if (p.1 : ℕ) < (p.2 : ℕ) then
              ‖t (-(((r + 1 : ℕ) : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ)))‖ ^ 2 else 0) =
            ∑ p ∈ P, ‖t (-(((r + 1 : ℕ) : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ)))‖ ^ 2 := by
        rw [Finset.sum_filter]
      rw [hf]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := P) (t := Finset.Ico 1 (r + 1))
        (g := fun p : Fin (r + 1) × Fin (r + 1) ↦ r + 1 - ((p.2 : ℕ) - (p.1 : ℕ)))
        (f := fun p : Fin (r + 1) × Fin (r + 1) ↦
          ‖t (-(((r + 1 : ℕ) : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ)))‖ ^ 2)
        (fun p hp ↦ by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [Finset.mem_Ico]; omega)
      rw [← hfib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hval : ∀ p ∈ P.filter (fun p ↦ r + 1 - ((p.2 : ℕ) - (p.1 : ℕ)) = m),
          ‖t (-(((r + 1 : ℕ) : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ)))‖ ^ 2 = ‖t (-(m : ℤ))‖ ^ 2 := by
        intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hidx : -(((r + 1 : ℕ) : ℤ) - ((p.2 : ℕ) - (p.1 : ℕ) : ℕ)) = -(m : ℤ) := by omega
        rw [hidx]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      congr 1
      norm_cast
      have hcard : P.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦
          r + 1 - ((p.2 : ℕ) - (p.1 : ℕ)) = m) =
          Finset.image (fun a : Fin m ↦
            (⟨(a : ℕ), by omega⟩, ⟨(a : ℕ) + (r + 1 - m), by omega⟩)) Finset.univ := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hlt, heq⟩
          refine ⟨⟨(p.1 : ℕ), by omega⟩, Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩
        · rintro ⟨a, rfl⟩
          dsimp only
          omega
      rw [hcard, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
        have := congrArg (fun p : Fin (r + 1) × Fin (r + 1) ↦ (p.1 : ℕ)) h
        dsimp only at this; exact this)), Finset.card_fin]
    have hsplit :
        (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          if (i : ℕ) < (j : ℕ) then ‖t (((r + 1 : ℕ) : ℤ) - ((j : ℕ) - (i : ℕ) : ℕ))‖ ^ 2
          else if (j : ℕ) < (i : ℕ) then
            ‖t (-(((r + 1 : ℕ) : ℤ) - ((i : ℕ) - (j : ℕ) : ℕ)))‖ ^ 2
          else 0) =
        (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          if (i : ℕ) < (j : ℕ) then
            ‖t (((r + 1 : ℕ) : ℤ) - ((j : ℕ) - (i : ℕ) : ℕ))‖ ^ 2 else 0) +
        (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          if ¬(i : ℕ) < (j : ℕ) then
            if (j : ℕ) < (i : ℕ) then
              ‖t (-(((r + 1 : ℕ) : ℤ) - ((i : ℕ) - (j : ℕ) : ℕ)))‖ ^ 2 else 0
          else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, hupper, hlower, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Kronecker-style Cesàro vanishing: if $a : \mathbb{N} \to \mathbb{R}$ is non-negative and
summable (`Summable a`), then $\frac{1}{n} \sum_{m=1}^{n-1} m a_m \to 0$ as $n \to \infty$. -/
theorem tendsto_one_div_mul_sum_mul_of_summable {a : ℕ → ℝ} (ha_nonneg : ∀ m, 0 ≤ a m)
    (ha_sum : Summable a) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * a m)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpart := ha_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hpart
  obtain ⟨N, hN⟩ := hpart (ε / 2) (half_pos hε)
  have hN1 : ∀ k ≥ N, ∑ m ∈ Finset.Ico N k, a m < ε / 2 := by
    intro k hk
    have hshift : ∑ m ∈ Finset.Ico N k, a m = ∑ m ∈ Finset.range (k - N), a (m + N) := by
      refine Finset.sum_bij (fun m _ ↦ m - N)
        (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
        (fun j hj ↦ ⟨j + N, by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega, by omega⟩)
        (fun m hm ↦ by rw [Finset.mem_Ico] at hm; congr 1; omega)
    have hle : ∑ m ∈ Finset.Ico N k, a m ≤ ∑' m : ℕ, a (m + N) := by
      rw [hshift]
      exact ((summable_nat_add_iff N).mpr ha_sum).sum_le_tsum _ fun _ _ ↦ ha_nonneg _
    have htail : ∑' m : ℕ, a (m + N) < ε / 2 := by
      have heq := ha_sum.sum_add_tsum_nat_add N
      have hdist := hN N le_rfl
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (ha_sum.sum_le_tsum _ fun _ _ ↦ ha_nonneg _))] at hdist
      linarith
    exact hle.trans_lt htail
  let C : ℝ := ∑ m ∈ Finset.Ico 1 (N + 1), (m : ℝ) * a m
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (N + 1) (max M₀ 1), fun n hn ↦ ?_⟩
  have hn1 : N + 1 ≤ n := (le_max_left _ _).trans hn
  have hnM : M₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnonneg : 0 ≤ (1 / (n : ℝ)) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * a m :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha_nonneg m))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsplit : ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * a m =
      (∑ m ∈ Finset.Ico 1 (N + 1), (m : ℝ) * a m) +
        ∑ m ∈ Finset.Ico (N + 1) n, (m : ℝ) * a m := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ N + 1) hn1]
  have hpart2 :
      ∑ m ∈ Finset.Ico (N + 1) n, (m : ℝ) * a m ≤ (n : ℝ) * ∑ m ∈ Finset.Ico N n, a m := by
    calc ∑ m ∈ Finset.Ico (N + 1) n, (m : ℝ) * a m
        ≤ ∑ m ∈ Finset.Ico (N + 1) n, (n : ℝ) * a m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.2.le) (ha_nonneg m)
      _ = (n : ℝ) * ∑ m ∈ Finset.Ico (N + 1) n, a m := by rw [← Finset.mul_sum]
      _ ≤ (n : ℝ) * ∑ m ∈ Finset.Ico N n, a m := by
          refine mul_le_mul_of_nonneg_left ?_ hnpos.le
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico (by omega) le_rfl) fun _ _ _ ↦ ha_nonneg _
  have hC1 : (1 / (n : ℝ)) * C < ε / 2 := by
    have hC_nonneg : 0 ≤ C :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha_nonneg m)
    have h1 : 2 * C / ε < (n : ℝ) := hM₀.trans_le (Nat.cast_le.mpr hnM)
    rw [div_lt_iff₀ hε] at h1
    rw [one_div, inv_mul_eq_div, div_lt_div_iff₀ hnpos zero_lt_two]
    linarith
  have hC2 : (1 / (n : ℝ)) * ((n : ℝ) * ∑ m ∈ Finset.Ico N n, a m) < ε / 2 := by
    rw [one_div, inv_mul_cancel_left₀ hnpos.ne']
    exact hN1 n (by omega)
  calc (1 / (n : ℝ)) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * a m
      = (1 / (n : ℝ)) * C + (1 / (n : ℝ)) * ∑ m ∈ Finset.Ico (N + 1) n, (m : ℝ) * a m := by
        rw [hsplit, mul_add]
    _ ≤ (1 / (n : ℝ)) * C + (1 / (n : ℝ)) * ((n : ℝ) * ∑ m ∈ Finset.Ico N n, a m) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpart2 (by positivity))
    _ < ε / 2 + ε / 2 := add_lt_add hC1 hC2
    _ = ε := add_halves ε

/-- Vanishing normalized Hilbert–Schmidt distance $|T_0^{(n)} - C^{(n)}|_n \to 0$ for
$t \in \ell^1(\mathbb{Z})$. -/
theorem tendsto_normHsNorm_toeplitz_sub_grayCirculantMatrix {t : ℤ → ℂ}
    (ht : Summable (fun m : ℤ ↦ ‖t m‖)) :
    Filter.Tendsto
      (fun n : ℕ ↦ normHsNorm n (Matrix.toeplitz n t - grayCirculantMatrix t n))
      Filter.atTop (nhds 0) := by
  have hpos : Summable (fun m : ℕ ↦ ‖t (m : ℤ)‖) :=
    ht.comp_injective (fun _ _ h ↦ Int.ofNat.inj h)
  have hneg : Summable (fun m : ℕ ↦ ‖t (-(m : ℤ))‖) :=
    ht.comp_injective (fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h))
  have hsq_pos : Summable (fun m : ℕ ↦ ‖t (m : ℤ)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (hpos.le_tsum m fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
      (hpos.mul_left _)
  have hsq_neg : Summable (fun m : ℕ ↦ ‖t (-(m : ℤ))‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (hneg.le_tsum m fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
      (hneg.mul_left _)
  have hsq_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ normHsNorm n (Matrix.toeplitz n t - grayCirculantMatrix t n) ^ 2)
      Filter.atTop (nhds 0) := by
    simp_rw [normHsNorm_toeplitz_sub_grayCirculantMatrix_sq]
    exact tendsto_one_div_mul_sum_mul_of_summable
      (fun m ↦ by positivity) (hsq_pos.add hsq_neg)
  have hsqrt := hsq_tendsto.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  exact Real.sqrt_sq (normHsNorm_nonneg _ _)

/-- For any $t \in \ell^1(\mathbb{Z})$, the Toeplitz sequence $\{T_0^{(n)}\}_{n \ge 1}$ and Gray's
circulant sequence $\{C^{(n)}\}_{n \ge 1}$ are asymptotically equivalent:
$T_0^{(n)} \sim C^{(n)}$. -/
theorem asymptoticallyEquivalent_toeplitz_grayCirculant {t : ℤ → ℂ}
    (ht : Summable (fun m : ℤ ↦ ‖t m‖)) :
    AsymptoticallyEquivalent (d := id) (fun n ↦ Matrix.toeplitz n t) (grayCirculantMatrix t) :=
  AsymptoticallyEquivalent.of_le_bound
    (M := ∑' m : ℤ, ‖t m‖)
    (fun n _ ↦ ⟨l2OpNorm_toeplitz_le_tsum ht n, l2OpNorm_grayCirculantMatrix_le_tsum ht n⟩)
    (tendsto_normHsNorm_toeplitz_sub_grayCirculantMatrix ht)

end GrayCirculantApproximation

section BlockAndPrincipalSubmatrixNorms

/-- The operator norm of a nonempty finite block-diagonal matrix equals the supremum of the
operator norms of its blocks:
$\|\bigoplus_{i \in \iota} M_i\|_{\mathrm{op}} = \sup_{i \in \iota} \|M_i\|_{\mathrm{op}}$. -/
theorem l2OpNorm_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d : ι → ℕ} (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix.l2OpNorm (Matrix.blockDiagonal' M) =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ Matrix.l2OpNorm (M i)) := by
  let S := Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ Matrix.l2OpNorm (M i))
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (Matrix.l2OpNorm_nonneg (M i₀)).trans
      (Finset.le_sup' (fun i ↦ Matrix.l2OpNorm (M i)) (Finset.mem_univ i₀))
  let e := Fintype.equivFin (Σ i : ι, Fin (d i))
  rw [← Matrix.l2OpNorm_reindex e e]
  apply le_antisymm
  · refine l2OpNorm_le_of_sq_le
      (Matrix.reindex e e (Matrix.blockDiagonal' M)) hS_nonneg fun v ↦ ?_
    let w : (Σ i : ι, Fin (d i)) → ℂ := fun p ↦ v (e p)
    have hre1 :
        (∑ p : Fin (Fintype.card (Σ i : ι, Fin (d i))),
          ‖∑ q : Fin (Fintype.card (Σ i : ι, Fin (d i))),
              Matrix.reindex e e (Matrix.blockDiagonal' M) p q * v q‖ ^ 2) =
          ∑ i : ι, ∑ a : Fin (d i), ‖∑ b : Fin (d i), M i a b * w ⟨i, b⟩‖ ^ 2 := by
      rw [← Fintype.sum_equiv e
        (fun p : Σ i : ι, Fin (d i) ↦
          ‖∑ q, Matrix.reindex e e (Matrix.blockDiagonal' M) (e p) q * v q‖ ^ 2)
        (fun idx ↦
          ‖∑ q, Matrix.reindex e e (Matrix.blockDiagonal' M) idx q * v q‖ ^ 2)
        (fun _ ↦ rfl), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      congr 2
      rw [← Fintype.sum_equiv e
        (fun q : Σ j : ι, Fin (d j) ↦
          Matrix.reindex e e (Matrix.blockDiagonal' M) (e ⟨i, a⟩) (e q) * v (e q))
        (fun idx ↦
          Matrix.reindex e e (Matrix.blockDiagonal' M) (e ⟨i, a⟩) idx * v idx)
        (fun _ ↦ rfl), Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr
          (rfl : (Finset.univ : Finset (Fin (d i))) = Finset.univ) fun b _ ↦ ?_
        simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply_eq, w]
      · intro j _ hji
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply_ne M a b hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hre2 :
        (∑ q : Fin (Fintype.card (Σ i : ι, Fin (d i))), ‖v q‖ ^ 2) =
          ∑ i : ι, ∑ b : Fin (d i), ‖w ⟨i, b⟩‖ ^ 2 := by
      rw [← Fintype.sum_equiv e (fun p ↦ ‖v (e p)‖ ^ 2) (fun idx ↦ ‖v idx‖ ^ 2) (fun _ ↦ rfl),
        Fintype.sum_sigma]
    rw [hre1, hre2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hMi :
        ∑ a : Fin (d i), ‖∑ b : Fin (d i), M i a b * w ⟨i, b⟩‖ ^ 2 ≤
          Matrix.l2OpNorm (M i) ^ 2 * ∑ b : Fin (d i), ‖w ⟨i, b⟩‖ ^ 2 :=
      l2OpNorm_sq_mulVec_le (M i) (fun b ↦ w ⟨i, b⟩)
    have hSi : Matrix.l2OpNorm (M i) ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (Matrix.l2OpNorm_nonneg _)
        (Finset.le_sup' (fun j ↦ Matrix.l2OpNorm (M j)) (Finset.mem_univ i)) 2
    exact hMi.trans (mul_le_mul_of_nonneg_right hSi
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [Matrix.l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.l2OpNorm_nonneg _) fun vi ↦ ?_
    let w : (Σ j : ι, Fin (d j)) → ℂ := fun p ↦ if h : p.1 = i then vi.ofLp (h ▸ p.2) else 0
    let v : Fin (Fintype.card (Σ j : ι, Fin (d j))) → ℂ := fun idx ↦ w (e.symm idx)
    have hnorm_v : ∑ idx, ‖v idx‖ ^ 2 = ‖vi‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,
        ← Fintype.sum_equiv e (fun p ↦ ‖w p‖ ^ 2) (fun idx ↦ ‖v idx‖ ^ 2)
          (fun p ↦ by simp [v]),
        Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [w]
      · intro j _ hji
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [w, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hnorm_Mv :
        ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (M i) vi‖ ^ 2 ≤
          ∑ p, ‖∑ q, Matrix.reindex e e (Matrix.blockDiagonal' M) p q * v q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,
        ← Fintype.sum_equiv e
          (fun p : Σ j : ι, Fin (d j) ↦
            ‖∑ q, Matrix.reindex e e (Matrix.blockDiagonal' M) (e p) q * v q‖ ^ 2)
          (fun idx ↦
            ‖∑ q, Matrix.reindex e e (Matrix.blockDiagonal' M) idx q * v q‖ ^ 2)
          (fun _ ↦ rfl),
        Fintype.sum_sigma]
      refine Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i) |>.trans_eq' ?_
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [toEuclideanLin_clm_apply]
      congr 2
      rw [← Fintype.sum_equiv e
          (fun q : Σ j : ι, Fin (d j) ↦
            Matrix.reindex e e (Matrix.blockDiagonal' M) (e ⟨i, a⟩) (e q) * v (e q))
          (fun idx ↦
            Matrix.reindex e e (Matrix.blockDiagonal' M) (e ⟨i, a⟩) idx * v idx)
          (fun _ ↦ rfl),
        Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr
          (rfl : (Finset.univ : Finset (Fin (d i))) = Finset.univ) fun b _ ↦ ?_
        have hvb : v (e ⟨i, b⟩) = vi.ofLp b := by
          dsimp only [v]
          rw [Equiv.symm_apply_apply]
          simp [w]
        rw [hvb]
        simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply_eq]
      · intro j _ hji
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply_ne M a b hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hop_block :
        ∑ p, ‖∑ q, Matrix.reindex e e (Matrix.blockDiagonal' M) p q * v q‖ ^ 2 ≤
          Matrix.l2OpNorm (Matrix.reindex e e (Matrix.blockDiagonal' M)) ^ 2 *
            ∑ idx, ‖v idx‖ ^ 2 :=
      l2OpNorm_sq_mulVec_le (Matrix.reindex e e (Matrix.blockDiagonal' M)) v
    set xi : ℝ := ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (M i) vi‖
    set yi : ℝ := ‖vi‖
    have hsq :
        xi ^ 2 ≤ (Matrix.l2OpNorm (Matrix.reindex e e (Matrix.blockDiagonal' M)) * yi) ^ 2 := by
      calc xi ^ 2
          ≤ ∑ p, ‖∑ q, Matrix.reindex e e (Matrix.blockDiagonal' M) p q * v q‖ ^ 2 := hnorm_Mv
        _ ≤ Matrix.l2OpNorm (Matrix.reindex e e (Matrix.blockDiagonal' M)) ^ 2 *
              ∑ idx, ‖v idx‖ ^ 2 := hop_block
        _ = (Matrix.l2OpNorm (Matrix.reindex e e (Matrix.blockDiagonal' M)) * yi) ^ 2 := by
              rw [hnorm_v, mul_pow]
    have hxi0 : 0 ≤ xi := norm_nonneg _
    have hyi0 : 0 ≤ Matrix.l2OpNorm (Matrix.reindex e e (Matrix.blockDiagonal' M)) * yi :=
      mul_nonneg (Matrix.l2OpNorm_nonneg _) (norm_nonneg _)
    nlinarith

/-- Leading $j \times j$ principal submatrix $A_{[j]}$ of $A \in M_n(\mathbb{C})$ for $j \le n$. -/
def leadingPrincipalSubmatrix (n j : ℕ) (hj : j ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin j) (Fin j) ℂ :=
  Matrix.of fun a b : Fin j ↦
    A ⟨(a : ℕ), Nat.lt_of_lt_of_le a.2 hj⟩ ⟨(b : ℕ), Nat.lt_of_lt_of_le b.2 hj⟩

theorem leadingPrincipalSubmatrix_apply (n j : ℕ) (hj : j ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (a b : Fin j) :
    leadingPrincipalSubmatrix n j hj A a b =
      A ⟨(a : ℕ), Nat.lt_of_lt_of_le a.2 hj⟩ ⟨(b : ℕ), Nat.lt_of_lt_of_le b.2 hj⟩ := rfl

/-- The operator norm of any leading principal submatrix is bounded by the operator norm of the
ambient matrix: $\|A_{[j]}\|_{\mathrm{op}} \le \|A\|_{\mathrm{op}}$. -/
theorem l2OpNorm_leadingPrincipalSubmatrix_le (n j : ℕ) (hj : j ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.l2OpNorm (leadingPrincipalSubmatrix n j hj A) ≤ Matrix.l2OpNorm A := by
  refine l2OpNorm_le_of_sq_le (leadingPrincipalSubmatrix n j hj A)
    (Matrix.l2OpNorm_nonneg A) fun v ↦ ?_
  let w : Fin n → ℂ := fun i : Fin n ↦ if hi : (i : ℕ) < j then v ⟨(i : ℕ), hi⟩ else 0
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < j)
  have hP_mem (i : Fin n) : i ∈ P ↔ (i : ℕ) < j := by simp [P]
  have hw : ∑ i : Fin n, ‖w i‖ ^ 2 = ∑ a : Fin j, ‖v a‖ ^ 2 := by
    have hsplit : (∑ i : Fin n, ‖w i‖ ^ 2) = ∑ i ∈ P, ‖w i‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n ↦ (i : ℕ) < j) Finset.univ)]
      intro i _ hi
      rw [hP_mem] at hi
      simp [w, hi]
    rw [hsplit]
    refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ P) ↦
        (⟨(i : ℕ), (hP_mem i).mp hi⟩ : Fin j))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp only at this; exact this))
      (fun a _ ↦ ⟨⟨(a : ℕ), Nat.lt_of_lt_of_le a.2 hj⟩,
        (hP_mem _).mpr a.2, Fin.ext rfl⟩)
      (fun i hi ↦ by
        have hlt : (i : ℕ) < j := (hP_mem i).mp hi
        simp [w, hlt])
  have hterm (a : Fin j) :
      ‖∑ b : Fin j, leadingPrincipalSubmatrix n j hj A a b * v b‖ ^ 2 =
        ‖∑ k : Fin n, A ⟨(a : ℕ), Nat.lt_of_lt_of_le a.2 hj⟩ k * w k‖ ^ 2 := by
    congr 2
    simp only [leadingPrincipalSubmatrix_apply]
    have hsplit :
        (∑ k : Fin n, A ⟨(a : ℕ), Nat.lt_of_lt_of_le a.2 hj⟩ k * w k) =
          ∑ k ∈ P, A ⟨(a : ℕ), Nat.lt_of_lt_of_le a.2 hj⟩ k * w k := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin n ↦ (k : ℕ) < j) Finset.univ)]
      intro k _ hk
      rw [hP_mem] at hk
      simp [w, hk]
    rw [hsplit]
    exact (Finset.sum_bij (fun (k : Fin n) (hk : k ∈ P) ↦
        (⟨(k : ℕ), (hP_mem k).mp hk⟩ : Fin j))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp only at this; exact this))
      (fun b _ ↦ ⟨⟨(b : ℕ), Nat.lt_of_lt_of_le b.2 hj⟩,
        (hP_mem _).mpr b.2, Fin.ext rfl⟩)
      (fun k hk ↦ by
        have hlt : (k : ℕ) < j := (hP_mem k).mp hk
        simp [w, hlt])).symm
  let f : Fin j ↪ Fin n :=
    ⟨fun a ↦ ⟨(a : ℕ), Nat.lt_of_lt_of_le a.2 hj⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; exact this)⟩
  have hAe :
      ∑ k : Fin n, ‖∑ r : Fin n, A k r * w r‖ ^ 2 ≤
        Matrix.l2OpNorm A ^ 2 * ∑ k : Fin n, ‖w k‖ ^ 2 :=
    l2OpNorm_sq_mulVec_le A w
  calc ∑ a : Fin j, ‖∑ b : Fin j, leadingPrincipalSubmatrix n j hj A a b * v b‖ ^ 2
      = ∑ a : Fin j, ‖∑ k : Fin n, A (f a) k * w k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ hterm a
    _ = ∑ k ∈ Finset.univ.map f, ‖∑ r : Fin n, A k r * w r‖ ^ 2 :=
        (Finset.sum_map Finset.univ f (fun k ↦ ‖∑ r : Fin n, A k r * w r‖ ^ 2)).symm
    _ ≤ ∑ k : Fin n, ‖∑ r : Fin n, A k r * w r‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ Matrix.l2OpNorm A ^ 2 * ∑ k : Fin n, ‖w k‖ ^ 2 := hAe
    _ = Matrix.l2OpNorm A ^ 2 * ∑ a : Fin j, ‖v a‖ ^ 2 := by rw [hw]

/-- For $j \le n$, the direct sum $T_{-j}^{(n)} \oplus T_{n-j}^{(n)}$ of the
$(n - j) \times (n - j)$ and $j \times j$ leading principal submatrices of $T_0^{(n)}$ satisfies
$\|T_{-j}^{(n)} \oplus T_{n-j}^{(n)}\|_{\mathrm{op}} \le \|T_0^{(n)}\|_{\mathrm{op}}$. -/
theorem l2OpNorm_finBlockDiag_toeplitzSubmatrix_le (t : ℤ → ℂ) (n j : ℕ) (hj : j ≤ n) :
    Matrix.l2OpNorm
        (Matrix.finBlockDiag
          (leadingPrincipalSubmatrix n (n - j) (Nat.sub_le n j) (Matrix.toeplitz n t))
          (leadingPrincipalSubmatrix n j hj (Matrix.toeplitz n t))) ≤
      Matrix.l2OpNorm (Matrix.toeplitz n t) := by
  rw [Matrix.l2OpNorm_finBlockDiag]
  exact max_le (l2OpNorm_leadingPrincipalSubmatrix_le n (n - j) (Nat.sub_le n j) _)
    (l2OpNorm_leadingPrincipalSubmatrix_le n j hj _)

end BlockAndPrincipalSubmatrixNorms

end Papers.arxiv_2305_10514
end
