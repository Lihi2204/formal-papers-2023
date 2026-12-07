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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Analysis.Toeplitz.Basic

/-!
# Preliminaries for Asymptotic Equivalence of Toeplitz and Circulant Superoperators

This module formalizes the foundational definitions and unitary equivalences in Section 2 of
Bolaños-Servín (`arXiv:2305.10514v2`):

## Main declarations
- `hsInner`, `hsNorm`, `normHsNorm`: Hilbert–Schmidt inner product $\langle A, B\rangle_{HS} =
  \mathrm{tr}(A^* B)$, Hilbert–Schmidt norm $|A|$, and normalized Hilbert–Schmidt norm
  $|A|_m = m^{-1/2} |A|$.
- `AsymptoticallyEquivalent`: asymptotic equivalence $A_n \sim B_n$ of sequences of complex
  matrices via uniform strong (operator) norm boundedness and vanishing normalized
  Hilbert–Schmidt distance.
- `leftShift`, `cyclicLeftShift`: left shift $S^{(n)}$ and cyclic left shift $J^{(n)}$ on
  $\mathbb{C}^n$.
- `diagSubspace`, `cyclicDiagSubspace`: the diagonal subspaces $\mathcal{V}_l$ and
  cyclic-diagonal subspaces $\mathcal{B}_j$ of $M_n(\mathbb{C})$ and their orthogonal direct-sum
  decompositions.
- `diagCoordEquiv`, `cyclicCoordEquiv`, `diagVec`, `cyclicVec`, `diagSuperopMatrix`,
  `cyclicSuperopMatrix`: the diagonal and cyclic-diagonal vectorizations $v$ and $b$ and the
  corresponding superoperator matrix representations preserving strong and Hilbert–Schmidt norms.

## Source correspondence
- Section 2.1 (norms and Definition 1 for $A_n \sim B_n$), Section 2.3 (Equation (3) /
  `\label{1Rdecomp}`, shifts $S$ and $J$), Section 2.4 (vectorizations $v$ and $b$), and Section 4
  ($\mathcal{B}_0 = \mathcal{V}_0$ and $\mathcal{B}_j = \mathcal{V}_{-j} \oplus \mathcal{V}_{n-j}$).

## Formalization Notes
- None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_10514

open scoped BigOperators Matrix ComplexOrder

section HilbertSchmidt

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Hilbert–Schmidt inner product $\langle A, B \rangle_{HS} = \mathrm{tr}(A^* B)$ on
$M_{m, n}(\mathbb{C})$. -/
def hsInner (A B : Matrix m n ℂ) : ℂ :=
  (Aᴴ * B).trace

theorem hsInner_def (A B : Matrix m n ℂ) : hsInner A B = (Aᴴ * B).trace := rfl

/-- Entrywise expansion of the Hilbert–Schmidt inner product. -/
theorem hsInner_eq_sum (A B : Matrix m n ℂ) :
    hsInner A B = ∑ i : m, ∑ j : n, star (A i j) * B i j := by
  simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

@[simp]
theorem hsInner_zero_left (B : Matrix m n ℂ) : hsInner (0 : Matrix m n ℂ) B = 0 := by
  simp [hsInner]

@[simp]
theorem hsInner_zero_right (A : Matrix m n ℂ) : hsInner A (0 : Matrix m n ℂ) = 0 := by
  simp [hsInner]

theorem hsInner_add_left (A₁ A₂ B : Matrix m n ℂ) :
    hsInner (A₁ + A₂) B = hsInner A₁ B + hsInner A₂ B := by
  rw [hsInner_def, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
  rfl

theorem hsInner_add_right (A B₁ B₂ : Matrix m n ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  rw [hsInner_def, Matrix.mul_add, Matrix.trace_add]
  rfl

theorem hsInner_smul_right (c : ℂ) (A B : Matrix m n ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  simp [hsInner, Matrix.mul_smul, Matrix.trace_smul]

theorem hsInner_smul_left (c : ℂ) (A B : Matrix m n ℂ) :
    hsInner (c • A) B = star c * hsInner A B := by
  simp [hsInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]

/-- The Hilbert–Schmidt norm $|A| = \langle A, A \rangle_{HS}^{1/2}$ on $M_{m, n}(\mathbb{C})$. -/
noncomputable def hsNorm (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (hsInner A A).re

theorem hsNorm_def (A : Matrix m n ℂ) : hsNorm A = Real.sqrt (hsInner A A).re := rfl

@[simp]
theorem hsNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

theorem hsInner_self_re_eq_sum (A : Matrix m n ℂ) :
    (hsInner A A).re = ∑ i : m, ∑ j : n, Complex.normSq (A i j) := by
  rw [hsInner_eq_sum]
  simp only [Complex.re_sum, RCLike.star_def, Complex.conj_mul']
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Squared Hilbert–Schmidt norm as the sum of squared entry moduli. -/
theorem hsNorm_sq (A : Matrix m n ℂ) :
    hsNorm A ^ 2 = ∑ i : m, ∑ j : n, Complex.normSq (A i j) := by
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, Complex.normSq (A i j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [hsNorm_def, Real.sq_sqrt (by rw [hsInner_self_re_eq_sum]; exact hnonneg),
    hsInner_self_re_eq_sum]

/-- Link between `hsNorm A` and Mathlib's `Matrix.Norms.Frobenius` norm. -/
theorem hsNorm_eq_frobeniusNorm (A : Matrix m n ℂ) :
    let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
    hsNorm A = ‖A‖ := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  have hsq : hsNorm A ^ 2 = ‖A‖ ^ 2 := by
    rw [hsNorm_sq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  nlinarith [hsNorm_nonneg A, norm_nonneg A]

@[simp]
theorem hsNorm_zero : hsNorm (0 : Matrix m n ℂ) = 0 := by
  simp [hsNorm_def]

@[simp]
theorem hsNorm_neg (A : Matrix m n ℂ) : hsNorm (-A) = hsNorm A := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  simp [hsNorm_eq_frobeniusNorm]

theorem hsNorm_sub_comm (A B : Matrix m n ℂ) : hsNorm (A - B) = hsNorm (B - A) := by
  rw [← neg_sub, hsNorm_neg]

theorem hsNorm_add_le (A B : Matrix m n ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  simpa only [hsNorm_eq_frobeniusNorm] using norm_add_le A B

theorem hsNorm_sub_le (A B : Matrix m n ℂ) : hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  simpa only [hsNorm_eq_frobeniusNorm] using norm_sub_le A B

@[simp]
theorem hsNorm_smul (c : ℂ) (A : Matrix m n ℂ) : hsNorm (c • A) = ‖c‖ * hsNorm A := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  let _ := Matrix.frobeniusNormedSpace (m := m) (n := n) (R := ℂ) (α := ℂ)
  simpa only [hsNorm_eq_frobeniusNorm] using norm_smul c A

@[simp]
theorem hsNorm_conjTranspose (A : Matrix m n ℂ) : hsNorm Aᴴ = hsNorm A := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  simpa only [hsNorm_eq_frobeniusNorm] using Matrix.frobenius_norm_conjTranspose A

@[simp]
theorem hsNorm_eq_zero_iff (A : Matrix m n ℂ) : hsNorm A = 0 ↔ A = 0 := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  simpa only [hsNorm_eq_frobeniusNorm] using norm_eq_zero

/-- Cauchy–Schwarz inequality for the Hilbert–Schmidt inner product. -/
theorem norm_hsInner_le (A B : Matrix m n ℂ) : ‖hsInner A B‖ ≤ hsNorm A * hsNorm B := by
  rw [hsInner_eq_sum]
  calc ‖∑ i : m, ∑ j : n, star (A i j) * B i j‖
      ≤ ∑ i : m, ‖∑ j : n, star (A i j) * B i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : m, ∑ j : n, ‖star (A i j) * B i j‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ = ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, RCLike.star_def, Complex.norm_conj]
    _ ≤ Real.sqrt (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) *
          Real.sqrt (∑ p : m × n, ‖B p.1 p.2‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = hsNorm A * hsNorm B := by
        congr 1 <;>
        · rw [hsNorm_def, hsInner_self_re_eq_sum, Fintype.sum_prod_type]
          simp only [Complex.normSq_eq_norm_sq]

/-- Trace bound $|\mathrm{tr}(A)| \le \sqrt{d}\,|A|$ for $A \in M_d(\mathbb{C})$. -/
theorem norm_trace_le_sqrt_mul_hsNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A.trace‖ ≤ Real.sqrt d * hsNorm A := by
  have htr : A.trace = hsInner (1 : Matrix (Fin d) (Fin d) ℂ) A := by
    simp [hsInner]
  have h1 : hsNorm (1 : Matrix (Fin d) (Fin d) ℂ) = Real.sqrt d := by
    have hsum : ∑ i : Fin d, ∑ j : Fin d,
        Complex.normSq ((1 : Matrix (Fin d) (Fin d) ℂ) i j) = (d : ℝ) := by
      have hrow (i : Fin d) :
          (∑ j : Fin d, Complex.normSq ((1 : Matrix (Fin d) (Fin d) ℂ) i j)) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp [hrow]
    rw [hsNorm_def, hsInner_self_re_eq_sum, hsum]
  rw [htr, ← h1]
  exact norm_hsInner_le _ _

/-- Strong-Hilbert–Schmidt submultiplicativity $|A B| \le \|A\|_{\mathrm{op}} |B|$. -/
theorem hsNorm_mul_le_l2OpNorm_mul_hsNorm {p q r : ℕ}
    (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin q) (Fin r) ℂ) :
    hsNorm (A * B) ≤ Matrix.l2OpNorm A * hsNorm B := by
  have hsq : hsNorm (A * B) ^ 2 ≤ (Matrix.l2OpNorm A * hsNorm B) ^ 2 := by
    rw [hsNorm_sq, mul_pow, hsNorm_sq]
    have hcol (j : Fin r) :
        ∑ i : Fin p, Complex.normSq ((A * B) i j) ≤
          Matrix.l2OpNorm A ^ 2 * ∑ k : Fin q, Complex.normSq (B k j) := by
      let v : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 (fun k ↦ B k j)
      have hv : ‖v‖ ^ 2 = ∑ k : Fin q, Complex.normSq (B k j) := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [v, Complex.normSq_eq_norm_sq]
      have hAv : ‖Matrix.toEuclideanLin A v‖ ^ 2 =
          ∑ i : Fin p, Complex.normSq ((A * B) i j) := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomp : Matrix.toEuclideanLin A v i = (A * B) i j := by
          simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, v]
        rw [hcomp, Complex.normSq_eq_norm_sq]
      have hop : ‖Matrix.toEuclideanLin A v‖ ≤ Matrix.l2OpNorm A * ‖v‖ := by
        rw [Matrix.l2OpNorm_def]
        exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm v
      rw [← hAv, ← hv]
      have hnonneg : 0 ≤ Matrix.l2OpNorm A * ‖v‖ :=
        mul_nonneg (Matrix.l2OpNorm_nonneg A) (norm_nonneg v)
      nlinarith [norm_nonneg (Matrix.toEuclideanLin A v)]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ j : Fin r, ∑ i : Fin p, Complex.normSq ((A * B) i j)
        ≤ ∑ j : Fin r, Matrix.l2OpNorm A ^ 2 * ∑ k : Fin q, Complex.normSq (B k j) :=
          Finset.sum_le_sum fun j _ ↦ hcol j
      _ = ∑ k : Fin q, Matrix.l2OpNorm A ^ 2 * ∑ j : Fin r, Complex.normSq (B k j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
  have hrhs : 0 ≤ Matrix.l2OpNorm A * hsNorm B :=
    mul_nonneg (Matrix.l2OpNorm_nonneg A) (hsNorm_nonneg B)
  nlinarith [hsNorm_nonneg (A * B)]

/-- Strong-Hilbert–Schmidt submultiplicativity $|A B| \le |A| \|B\|_{\mathrm{op}}$. -/
theorem hsNorm_mul_le_hsNorm_mul_l2OpNorm {p q r : ℕ}
    (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin q) (Fin r) ℂ) :
    hsNorm (A * B) ≤ hsNorm A * Matrix.l2OpNorm B := by
  calc hsNorm (A * B) = hsNorm ((A * B)ᴴ) := (hsNorm_conjTranspose _).symm
    _ = hsNorm (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ Matrix.l2OpNorm (Bᴴ) * hsNorm (Aᴴ) := hsNorm_mul_le_l2OpNorm_mul_hsNorm _ _
    _ = hsNorm A * Matrix.l2OpNorm B := by
        rw [Matrix.l2OpNorm_conjTranspose, hsNorm_conjTranspose, mul_comm]

/-- Block-diagonal Pythagoras identity for `Matrix.finBlockDiag`. -/
theorem hsNorm_finBlockDiag_sq {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₁) ℂ) (B : Matrix (Fin p₂) (Fin q₂) ℂ) :
    hsNorm (Matrix.finBlockDiag A B) ^ 2 = hsNorm A ^ 2 + hsNorm B ^ 2 := by
  rw [hsNorm_sq, hsNorm_sq, hsNorm_sq]
  simp only [Fin.sum_univ_add, Matrix.finBlockDiag_castAdd_castAdd,
    Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_natAdd_castAdd,
    Matrix.finBlockDiag_natAdd_natAdd, map_zero]
  simp

/-- Block-diagonal Pythagoras identity for `Matrix.blockDiagonal'`. -/
theorem hsNorm_blockDiagonal'_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    hsNorm (Matrix.blockDiagonal' M) ^ 2 = ∑ i : ι, hsNorm (M i) ^ 2 := by
  rw [hsNorm_sq]
  simp only [Fintype.sum_sigma, hsNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Matrix.blockDiagonal'_apply_eq]
  · intro j _ hji
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Matrix.blockDiagonal'_apply_ne M a b hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Unitary conjugation preserves the Hilbert–Schmidt norm. -/
theorem hsNorm_conj_unitary {d : ℕ} (U A : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) :
    hsNorm (U * A * Uᴴ) = hsNorm A := by
  have htr : hsInner (U * A * Uᴴ) (U * A * Uᴴ) = hsInner A A := by
    simp only [hsInner_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc ((U * (Aᴴ * Uᴴ)) * (U * A * Uᴴ)).trace
        = ((U * Aᴴ * (Uᴴ * U) * A) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * Aᴴ * A)).trace := by
          rw [hU, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = ((Uᴴ * U) * Aᴴ * A).trace := by simp only [Matrix.mul_assoc]
      _ = (Aᴴ * A).trace := by rw [hU, Matrix.one_mul]
  rw [hsNorm_def, htr, ← hsNorm_def]

/-- The normalized Hilbert–Schmidt norm $|A|_m = \frac{1}{\sqrt{m}} |A|$ on $M_m(\mathbb{C})$. -/
noncomputable def normHsNorm (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  hsNorm A / Real.sqrt m

theorem normHsNorm_def (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    normHsNorm m A = hsNorm A / Real.sqrt m := rfl

@[simp]
theorem normHsNorm_nonneg (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    0 ≤ normHsNorm m A :=
  div_nonneg (hsNorm_nonneg A) (Real.sqrt_nonneg _)

theorem normHsNorm_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    normHsNorm m A ^ 2 = (1 / (m : ℝ)) * hsNorm A ^ 2 := by
  rw [normHsNorm_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  ring

theorem normHsNorm_add_le (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    normHsNorm m (A + B) ≤ normHsNorm m A + normHsNorm m B := by
  rw [normHsNorm_def, normHsNorm_def, normHsNorm_def, ← add_div]
  exact div_le_div_of_nonneg_right (hsNorm_add_le A B) (Real.sqrt_nonneg _)

theorem normHsNorm_mul_le_l2OpNorm_mul_normHsNorm (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    normHsNorm m (A * B) ≤ Matrix.l2OpNorm A * normHsNorm m B := by
  rw [normHsNorm_def, normHsNorm_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hsNorm_mul_le_l2OpNorm_mul_hsNorm A B) (Real.sqrt_nonneg _)

theorem normHsNorm_mul_le_normHsNorm_mul_l2OpNorm (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    normHsNorm m (A * B) ≤ normHsNorm m A * Matrix.l2OpNorm B := by
  rw [normHsNorm_def, normHsNorm_def, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hsNorm_mul_le_hsNorm_mul_l2OpNorm A B) (Real.sqrt_nonneg _)

theorem norm_trace_div_le_normHsNorm {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A.trace‖ / (m : ℝ) ≤ normHsNorm m A := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr hmpos
  calc ‖A.trace‖ / (m : ℝ)
      ≤ (Real.sqrt m * hsNorm A) / (m : ℝ) :=
        div_le_div_of_nonneg_right (norm_trace_le_sqrt_mul_hsNorm A) hmpos.le
    _ = (Real.sqrt m * hsNorm A) / (Real.sqrt m * Real.sqrt m) := by
        rw [Real.mul_self_sqrt hmpos.le]
    _ = hsNorm A / Real.sqrt m := mul_div_mul_left _ _ hsq
    _ = normHsNorm m A := rfl

end HilbertSchmidt

section Reindex

/-- Reindexing a matrix by equivalences preserves its Hilbert–Schmidt norm. -/
theorem hsNorm_reindex {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℂ) :
    hsNorm (Matrix.reindex e₁ e₂ A) = hsNorm A := by
  have hsq : hsNorm (Matrix.reindex e₁ e₂ A) ^ 2 = hsNorm A ^ 2 := by
    rw [hsNorm_sq, hsNorm_sq]
    exact (Fintype.sum_equiv e₁
      (fun i ↦ ∑ j : n, Complex.normSq (A i j))
      (fun i ↦ ∑ j : n', Complex.normSq (A (e₁.symm i) (e₂.symm j)))
      fun i ↦ Fintype.sum_equiv e₂
        (fun j ↦ Complex.normSq (A i j))
        (fun j ↦ Complex.normSq (A (e₁.symm (e₁ i)) (e₂.symm j)))
        fun j ↦ by simp).symm
  nlinarith [hsNorm_nonneg (Matrix.reindex e₁ e₂ A), hsNorm_nonneg A]

end Reindex

section AsymptoticEquivalence

/-- Two sequences of complex square matrices $\{A_n\}_{n \ge 1}$ and $\{B_n\}_{n \ge 1}$ of
dimensions $d(n) \times d(n)$ are asymptotically equivalent ($A_n \sim B_n$) if they are uniformly
bounded in strong (operator) norm and $|A_n - B_n|_{d(n)} \to 0$ as $n \to \infty$. -/
def AsymptoticallyEquivalent {d : ℕ → ℕ}
    (A B : ∀ n : ℕ, Matrix (Fin (d n)) (Fin (d n)) ℂ) : Prop :=
  (∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → Matrix.l2OpNorm (A n) < M ∧ Matrix.l2OpNorm (B n) < M) ∧
    Filter.Tendsto (fun n : ℕ ↦ normHsNorm (d n) (A n - B n)) Filter.atTop (nhds 0)

theorem asymptoticallyEquivalent_def {d : ℕ → ℕ}
    (A B : ∀ n : ℕ, Matrix (Fin (d n)) (Fin (d n)) ℂ) :
    AsymptoticallyEquivalent A B ↔
      (∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → Matrix.l2OpNorm (A n) < M ∧ Matrix.l2OpNorm (B n) < M) ∧
        Filter.Tendsto (fun n : ℕ ↦ normHsNorm (d n) (A n - B n)) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Construct `AsymptoticallyEquivalent` from non-strict operator-norm bounds `≤ M`. -/
theorem AsymptoticallyEquivalent.of_le_bound {d : ℕ → ℕ}
    {A B : ∀ n : ℕ, Matrix (Fin (d n)) (Fin (d n)) ℂ} {M : ℝ}
    (hM : ∀ n : ℕ, 1 ≤ n → Matrix.l2OpNorm (A n) ≤ M ∧ Matrix.l2OpNorm (B n) ≤ M)
    (htend : Filter.Tendsto (fun n : ℕ ↦ normHsNorm (d n) (A n - B n)) Filter.atTop (nhds 0)) :
    AsymptoticallyEquivalent A B :=
  ⟨⟨M + 1, fun n hn ↦ ⟨lt_of_le_of_lt (hM n hn).1 (lt_add_one M),
    lt_of_le_of_lt (hM n hn).2 (lt_add_one M)⟩⟩, htend⟩

/-- Symmetry of asymptotic equivalence: $A_n \sim B_n \implies B_n \sim A_n$. -/
theorem AsymptoticallyEquivalent.symm {d : ℕ → ℕ}
    {A B : ∀ n : ℕ, Matrix (Fin (d n)) (Fin (d n)) ℂ}
    (h : AsymptoticallyEquivalent A B) : AsymptoticallyEquivalent B A := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := h.1
    exact ⟨M, fun n hn ↦ ⟨(hM n hn).2, (hM n hn).1⟩⟩
  · simpa only [normHsNorm_def, hsNorm_sub_comm] using h.2

/-- Transitivity of asymptotic equivalence:
$A_n \sim B_n \land B_n \sim C_n \implies A_n \sim C_n$. -/
theorem AsymptoticallyEquivalent.trans {d : ℕ → ℕ}
    {A B C : ∀ n : ℕ, Matrix (Fin (d n)) (Fin (d n)) ℂ}
    (hAB : AsymptoticallyEquivalent A B) (hBC : AsymptoticallyEquivalent B C) :
    AsymptoticallyEquivalent A C := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M₁, hM₁⟩ := hAB.1
    obtain ⟨M₂, hM₂⟩ := hBC.1
    exact ⟨max M₁ M₂, fun n hn ↦ ⟨lt_of_lt_of_le (hM₁ n hn).1 (le_max_left _ _),
      lt_of_lt_of_le (hM₂ n hn).2 (le_max_right _ _)⟩⟩
  · have hsum : Filter.Tendsto
        (fun n ↦ normHsNorm (d n) (A n - B n) + normHsNorm (d n) (B n - C n))
        Filter.atTop (nhds (0 + 0)) := hAB.2.add hBC.2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n ↦ normHsNorm_nonneg _ _) (fun n ↦ ?_)
    have hsub : A n - C n = (A n - B n) + (B n - C n) := by abel
    rw [hsub]
    exact normHsNorm_add_le _ _ _

end AsymptoticEquivalence

section Shifts

theorem single_one_apply {n : ℕ} (a b i j : Fin n) :
    Matrix.single a b (1 : ℂ) i j = if i = a ∧ j = b then 1 else 0 := by
  rw [Matrix.single_apply]
  by_cases hi : i = a <;> by_cases hj : j = b
  · simp [hi, hj]
  · simp [hi, hj, Ne.symm hj]
  · simp [hi, hj, Ne.symm hi]
  · simp [hi, hj, Ne.symm hi]

/-- Entry formula for sandwiching a matrix unit:
$(A |e_a\rangle\langle e_b| B)_{i, j} = A_{i, a} B_{b, j}$. -/
theorem mul_single_one_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (a b i j : Fin n) :
    (A * Matrix.single a b (1 : ℂ) * B) i j = A i a * B b j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [single_one_apply]; simp
    · intro s _ hs; rw [single_one_apply]; simp [hs]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro r _ hr
    have h0 : (Matrix.single a b (1 : ℂ) * B) r j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [single_one_apply]; simp [hr]
    rw [h0, mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- The left shift operator $S^{(n)}$ on $\mathbb{C}^n$, defined by $S e_i = e_{i-1}$ for
$0 < i \le n - 1$ and $S e_0 = 0$. -/
def leftShift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

theorem leftShift_apply (n : ℕ) (i j : Fin n) :
    leftShift n i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := rfl

theorem leftShift_conjTranspose_apply (n : ℕ) (i j : Fin n) :
    (leftShift n)ᴴ i j = if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by
  simp only [Matrix.conjTranspose_apply, leftShift_apply]
  split_ifs <;> simp

/-- Entry formula for the $m$-th power $(S^{(n)})^m$. -/
theorem leftShift_pow_apply (n m : ℕ) (i j : Fin n) :
    (leftShift n ^ m) i j = if (i : ℕ) + m = (j : ℕ) then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hij : (i : ℕ) + (m + 1) = (j : ℕ)
    · simp only [hij, ↓reduceIte]
      have hk_lt : (i : ℕ) + m < n := by omega
      let k : Fin n := ⟨(i : ℕ) + m, hk_lt⟩
      rw [Finset.sum_eq_single k]
      · have hk1 : (i : ℕ) + m + 1 = (j : ℕ) := by omega
        simp [k, ih, leftShift_apply, hk1]
      · intro r _ hr
        rw [ih, leftShift_apply]
        split_ifs with h1 h2
        · exfalso; apply hr; ext; simp [k]; omega
        · simp
        · simp
        · simp
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [ih, leftShift_apply]
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp

/-- Entry formula for $(S^{(n)*})^m$. -/
theorem leftShift_conjTranspose_pow_apply (n m : ℕ) (i j : Fin n) :
    ((leftShift n)ᴴ ^ m) i j = if (j : ℕ) + m = (i : ℕ) then 1 else 0 := by
  rw [← Matrix.conjTranspose_pow, Matrix.conjTranspose_apply, leftShift_pow_apply]
  split_ifs <;> simp

/-- Conjugation of a matrix unit by $S^{*m}$ and $S^m$:
$S^{*m} |e_a\rangle\langle e_b| S^m = |e_{a+m}\rangle\langle e_{b+m}|$ when $a + m < n$ and
$b + m < n$, and $0$ otherwise. -/
theorem leftShift_conj_single (n m : ℕ) (a b : Fin n) :
    ((leftShift n)ᴴ ^ m) * Matrix.single a b (1 : ℂ) * (leftShift n ^ m) =
      if h : (a : ℕ) + m < n ∧ (b : ℕ) + m < n then
        Matrix.single ⟨(a : ℕ) + m, h.1⟩ ⟨(b : ℕ) + m, h.2⟩ (1 : ℂ)
      else 0 := by
  ext i j
  rw [mul_single_one_mul_apply, leftShift_conjTranspose_pow_apply, leftShift_pow_apply]
  by_cases h : (a : ℕ) + m < n ∧ (b : ℕ) + m < n
  · simp only [h, and_self, ↓reduceDIte]
    rw [single_one_apply]
    by_cases hi : (a : ℕ) + m = (i : ℕ) <;> by_cases hj : (b : ℕ) + m = (j : ℕ)
    · have hi' : i = ⟨(a : ℕ) + m, h.1⟩ := Fin.ext hi.symm
      have hj' : j = ⟨(b : ℕ) + m, h.2⟩ := Fin.ext hj.symm
      split_ifs with h1
      · simp
      · exact absurd ⟨hi', hj'⟩ h1
    · have hj' : j ≠ ⟨(b : ℕ) + m, h.2⟩ := fun h1 ↦ hj (congrArg Fin.val h1).symm
      split_ifs with h1
      · exact absurd h1.2 hj'
      · simp
    · have hi' : i ≠ ⟨(a : ℕ) + m, h.1⟩ := fun h1 ↦ hi (congrArg Fin.val h1).symm
      split_ifs with h1
      · exact absurd h1.1 hi'
      · simp
    · have hi' : i ≠ ⟨(a : ℕ) + m, h.1⟩ := fun h1 ↦ hi (congrArg Fin.val h1).symm
      split_ifs with h1
      · exact absurd h1.1 hi'
      · simp
  · simp only [h, ↓reduceDIte, Matrix.zero_apply]
    by_cases hi : (a : ℕ) + m = (i : ℕ)
    · have hj : ¬((b : ℕ) + m = (j : ℕ)) := fun hj ↦ h ⟨hi ▸ i.2, hj ▸ j.2⟩
      simp [hi, hj]
    · simp [hi]

/-- Conjugation of a matrix unit by $S^m$ and $S^{*m}$:
$S^m |e_a\rangle\langle e_b| S^{*m} = |e_{a-m}\rangle\langle e_{b-m}|$ when $m \le a$ and
$m \le b$, and $0$ otherwise. -/
theorem leftShift_mul_single_conjTranspose (n m : ℕ) (a b : Fin n) :
    (leftShift n ^ m) * Matrix.single a b (1 : ℂ) * ((leftShift n)ᴴ ^ m) =
      if h : m ≤ (a : ℕ) ∧ m ≤ (b : ℕ) then
        Matrix.single ⟨(a : ℕ) - m, by omega⟩ ⟨(b : ℕ) - m, by omega⟩ (1 : ℂ)
      else 0 := by
  ext i j
  rw [mul_single_one_mul_apply, leftShift_pow_apply, leftShift_conjTranspose_pow_apply]
  by_cases h : m ≤ (a : ℕ) ∧ m ≤ (b : ℕ)
  · simp only [h, and_self, ↓reduceDIte]
    rw [single_one_apply]
    by_cases hi : (i : ℕ) + m = (a : ℕ) <;> by_cases hj : (j : ℕ) + m = (b : ℕ)
    · have hi' : i = ⟨(a : ℕ) - m, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj' : j = ⟨(b : ℕ) - m, by omega⟩ := Fin.ext (by dsimp; omega)
      split_ifs with h1
      · simp
      · exact absurd ⟨hi', hj'⟩ h1
    · have hj' : j ≠ ⟨(b : ℕ) - m, by omega⟩ :=
        fun h1 ↦ hj (by have := congrArg Fin.val h1; dsimp at this; omega)
      split_ifs with h1
      · exact absurd h1.2 hj'
      · simp
    · have hi' : i ≠ ⟨(a : ℕ) - m, by omega⟩ :=
        fun h1 ↦ hi (by have := congrArg Fin.val h1; dsimp at this; omega)
      split_ifs with h1
      · exact absurd h1.1 hi'
      · simp
    · have hi' : i ≠ ⟨(a : ℕ) - m, by omega⟩ :=
        fun h1 ↦ hi (by have := congrArg Fin.val h1; dsimp at this; omega)
      split_ifs with h1
      · exact absurd h1.1 hi'
      · simp
  · simp only [h, ↓reduceDIte, Matrix.zero_apply]
    by_cases hi : (i : ℕ) + m = (a : ℕ)
    · have hj : ¬((j : ℕ) + m = (b : ℕ)) := fun hj ↦ h ⟨by omega, by omega⟩
      simp [hi, hj]
    · simp [hi]

/-- Diagonal action $S^{*m} S^m |e_k\rangle = |e_k\rangle$ for $m \le k$, else $0$. -/
theorem leftShift_conjTranspose_pow_mul_pow_apply (n m : ℕ) (i j : Fin n) :
    (((leftShift n)ᴴ ^ m) * (leftShift n ^ m)) i j =
      if i = j ∧ m ≤ (i : ℕ) then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hij : i = j ∧ m ≤ (i : ℕ)
  · obtain ⟨rfl, hm⟩ := hij
    simp only [hm, and_self, ↓reduceIte]
    let k : Fin n := ⟨(i : ℕ) - m, by omega⟩
    rw [Finset.sum_eq_single k]
    · have hk1 : (i : ℕ) - m + m = (i : ℕ) := Nat.sub_add_cancel hm
      simp [k, leftShift_conjTranspose_pow_apply, leftShift_pow_apply, hk1]
    · intro r _ hr
      simp only [leftShift_conjTranspose_pow_apply, leftShift_pow_apply]
      split_ifs with h1
      · exfalso; apply hr; ext; simp [k]; omega
      · simp
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [leftShift_conjTranspose_pow_apply, leftShift_pow_apply]
    split_ifs with h1 h2
    · exfalso; apply hij; refine ⟨?_, by omega⟩; ext; omega
    · simp
    · simp
    · simp

/-- Diagonal action $S^m S^{*m} |e_k\rangle = |e_k\rangle$ for $k + m < n$, else $0$. -/
theorem leftShift_pow_mul_conjTranspose_pow_apply (n m : ℕ) (i j : Fin n) :
    ((leftShift n ^ m) * ((leftShift n)ᴴ ^ m)) i j =
      if i = j ∧ (i : ℕ) + m < n then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hij : i = j ∧ (i : ℕ) + m < n
  · obtain ⟨rfl, hm⟩ := hij
    simp only [hm, and_self, ↓reduceIte]
    let k : Fin n := ⟨(i : ℕ) + m, hm⟩
    rw [Finset.sum_eq_single k]
    · simp [k, leftShift_conjTranspose_pow_apply, leftShift_pow_apply]
    · intro r _ hr
      simp only [leftShift_conjTranspose_pow_apply, leftShift_pow_apply]
      split_ifs with h1
      · exfalso; apply hr; ext; simp [k]; omega
      · simp
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [leftShift_conjTranspose_pow_apply, leftShift_pow_apply]
    split_ifs with h1 h2
    · exfalso; apply hij; refine ⟨?_, h1 ▸ r.2⟩; ext; omega
    · simp
    · simp
    · simp

/-- The cyclic left shift operator $J^{(n)}$ on $\mathbb{C}^n$, defined by
$J e_i = e_{i - 1 \bmod n}$. -/
def cyclicLeftShift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if ((i : ℕ) + 1) % n = (j : ℕ) then 1 else 0

theorem cyclicLeftShift_apply (n : ℕ) (i j : Fin n) :
    cyclicLeftShift n i j = if ((i : ℕ) + 1) % n = (j : ℕ) then 1 else 0 := rfl

theorem cyclicLeftShift_conjTranspose_apply (n : ℕ) (i j : Fin n) :
    (cyclicLeftShift n)ᴴ i j = if ((j : ℕ) + 1) % n = (i : ℕ) then 1 else 0 := by
  simp only [Matrix.conjTranspose_apply, cyclicLeftShift_apply]
  split_ifs <;> simp

/-- Entry formula for $(J^{(n)})^m$. -/
theorem cyclicLeftShift_pow_apply (n m : ℕ) (i j : Fin n) :
    (cyclicLeftShift n ^ m) i j = if ((i : ℕ) + m) % n = (j : ℕ) then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt i.2, Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
    by_cases hij : ((i : ℕ) + (m + 1)) % n = (j : ℕ)
    · simp only [hij, ↓reduceIte]
      let k : Fin n := ⟨((i : ℕ) + m) % n, Nat.mod_lt _ hn⟩
      rw [Finset.sum_eq_single k]
      · simp only [k, ih, cyclicLeftShift_apply, ↓reduceIte, one_mul]
        have hk1 : (((i : ℕ) + m) % n + 1) % n = (j : ℕ) := by
          simp only [← add_assoc, Nat.add_mod, Nat.mod_mod] at hij ⊢
          exact hij
        simp [hk1]
      · intro r _ hr
        rw [ih, cyclicLeftShift_apply]
        by_cases h1 : ((i : ℕ) + m) % n = (r : ℕ)
        · exfalso; apply hr; ext; exact h1.symm
        · simp [h1]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [ih, cyclicLeftShift_apply]
      split_ifs with h1 h2
      · exfalso; apply hij
        have heq : ((i : ℕ) + (m + 1)) % n = (((i : ℕ) + m) % n + 1) % n := by
          simp only [← add_assoc, Nat.add_mod, Nat.mod_mod]
        rw [heq, h1, h2]
      · simp
      · simp
      · simp

/-- Entry formula for $(J^{(n)*})^m$. -/
theorem cyclicLeftShift_conjTranspose_pow_apply (n m : ℕ) (i j : Fin n) :
    ((cyclicLeftShift n)ᴴ ^ m) i j = if ((j : ℕ) + m) % n = (i : ℕ) then 1 else 0 := by
  rw [← Matrix.conjTranspose_pow, Matrix.conjTranspose_apply, cyclicLeftShift_pow_apply]
  split_ifs <;> simp

/-- Conjugation of a matrix unit by $J^{*m}$ and $J^m$:
$J^{*m} |e_a\rangle\langle e_b| J^m = |e_{(a+m)\bmod n}\rangle\langle e_{(b+m)\bmod n}|$. -/
theorem cyclicLeftShift_conj_single (n m : ℕ) (a b : Fin n) :
    ((cyclicLeftShift n)ᴴ ^ m) * Matrix.single a b (1 : ℂ) * (cyclicLeftShift n ^ m) =
      Matrix.single
        ⟨((a : ℕ) + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact a.elim0))⟩
        ⟨((b : ℕ) + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact b.elim0))⟩
        (1 : ℂ) := by
  ext i j
  have ha : ((a : ℕ) + m) % n < n :=
    Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact a.elim0))
  have hb : ((b : ℕ) + m) % n < n :=
    Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact b.elim0))
  rw [mul_single_one_mul_apply, cyclicLeftShift_conjTranspose_pow_apply,
    cyclicLeftShift_pow_apply, single_one_apply]
  by_cases hi : ((a : ℕ) + m) % n = (i : ℕ) <;> by_cases hj : ((b : ℕ) + m) % n = (j : ℕ)
  · have hi' : i = ⟨((a : ℕ) + m) % n, ha⟩ := Fin.ext hi.symm
    have hj' : j = ⟨((b : ℕ) + m) % n, hb⟩ := Fin.ext hj.symm
    split_ifs with h1
    · simp
    · exact absurd ⟨hi', hj'⟩ h1
  · have hj' : j ≠ ⟨((b : ℕ) + m) % n, hb⟩ := fun h ↦ hj (congrArg Fin.val h).symm
    split_ifs with h1
    · exact absurd h1.2 hj'
    · simp
  · have hi' : i ≠ ⟨((a : ℕ) + m) % n, ha⟩ := fun h ↦ hi (congrArg Fin.val h).symm
    split_ifs with h1
    · exact absurd h1.1 hi'
    · simp
  · have hi' : i ≠ ⟨((a : ℕ) + m) % n, ha⟩ := fun h ↦ hi (congrArg Fin.val h).symm
    split_ifs with h1
    · exact absurd h1.1 hi'
    · simp

/-- Unitarity of $J^{(n)}$: $J^* J = I_n$. -/
theorem cyclicLeftShift_conjTranspose_mul_self (n : ℕ) :
    (cyclicLeftShift n)ᴴ * cyclicLeftShift n = 1 := by
  ext i j
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [cyclicLeftShift_conjTranspose_apply, cyclicLeftShift_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    let k : Fin n := ⟨(n - 1 + (i : ℕ)) % n, Nat.mod_lt _ hn⟩
    have hk : ((k : ℕ) + 1) % n = (i : ℕ) := by
      dsimp [k]
      rw [Nat.mod_add_mod]
      have heq : n - 1 + (i : ℕ) + 1 = n + (i : ℕ) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro r _ hr
      split_ifs with h1
      · exfalso; apply hr; ext; dsimp [k]
        have heq : n - 1 + (i : ℕ) = n - 1 + (((r : ℕ) + 1) % n) := by rw [h1]
        rw [heq, Nat.add_mod_mod]
        have heq2 : n - 1 + ((r : ℕ) + 1) = n + (r : ℕ) := by omega
        rw [heq2, Nat.add_mod_left, Nat.mod_eq_of_lt r.2]
      · simp
    · intro hkm; exact absurd (Finset.mem_univ k) hkm
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with h1 h2
    · exfalso; apply hij; ext; exact h1.symm.trans h2
    · simp
    · simp
    · simp

end Shifts

section SubspacesAndVectorizations

/-- Diagonal index set $\{l \in \mathbb{Z} : -(n - 1) \le l \le n - 1\}$. -/
abbrev DiagIdx (n : ℕ) : Type :=
  Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1)

/-- The diagonal subspace $\mathcal{V}_l \subseteq M_n(\mathbb{C})$ spanned by
$|e_i\rangle\langle e_{i+|l|}|$ for $l \le 0$ and $|e_{i+l}\rangle\langle e_i|$ for $l \ge 0$. -/
def diagSubspace (n : ℕ) (l : ℤ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {x : Matrix (Fin n) (Fin n) ℂ | ∀ i j : Fin n, (i : ℤ) - (j : ℤ) ≠ l → x i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j hij := by simp [hx i j hij, hy i j hij]
  smul_mem' c _ hx i j hij := by simp [hx i j hij]

theorem mem_diagSubspace_iff {n : ℕ} {l : ℤ} {x : Matrix (Fin n) (Fin n) ℂ} :
    x ∈ diagSubspace n l ↔ ∀ i j : Fin n, (i : ℤ) - (j : ℤ) ≠ l → x i j = 0 :=
  Iff.rfl

/-- The cyclic-diagonal subspace $\mathcal{B}_j \subseteq M_n(\mathbb{C})$ spanned by
$|e_i\rangle\langle e_{i+j}|$ ($i \in \mathrm{Fin}\, n$, subindex modulo $n$). -/
def cyclicDiagSubspace (n : ℕ) (j : Fin n) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {x : Matrix (Fin n) (Fin n) ℂ | ∀ a b : Fin n, b - a ≠ j → x a b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy a b hab := by simp [hx a b hab, hy a b hab]
  smul_mem' c _ hx a b hab := by simp [hx a b hab]

theorem mem_cyclicDiagSubspace_iff {n : ℕ} {j : Fin n} {x : Matrix (Fin n) (Fin n) ℂ} :
    x ∈ cyclicDiagSubspace n j ↔ ∀ a b : Fin n, b - a ≠ j → x a b = 0 :=
  Iff.rfl

/-- Mutual Hilbert–Schmidt orthogonality of distinct diagonal subspaces $\mathcal{V}_l$. -/
theorem hsInner_eq_zero_of_mem_diagSubspace {n : ℕ} {l₁ l₂ : ℤ} (hl : l₁ ≠ l₂)
    {x y : Matrix (Fin n) (Fin n) ℂ} (hx : x ∈ diagSubspace n l₁) (hy : y ∈ diagSubspace n l₂) :
    hsInner x y = 0 := by
  rw [hsInner_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : (i : ℤ) - (j : ℤ) = l₁
  · have hij₂ : (i : ℤ) - (j : ℤ) ≠ l₂ := hij ▸ hl
    simp [hy i j hij₂]
  · simp [hx i j hij]

/-- Mutual Hilbert–Schmidt orthogonality of distinct cyclic-diagonal subspaces $\mathcal{B}_j$. -/
theorem hsInner_eq_zero_of_mem_cyclicDiagSubspace {n : ℕ} {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂)
    {x y : Matrix (Fin n) (Fin n) ℂ}
    (hx : x ∈ cyclicDiagSubspace n j₁) (hy : y ∈ cyclicDiagSubspace n j₂) :
    hsInner x y = 0 := by
  rw [hsInner_eq_sum]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hab : b - a = j₁
  · have hab₂ : b - a ≠ j₂ := hab ▸ hj
    simp [hy a b hab₂]
  · simp [hx a b hab]

/-- Orthogonal diagonal decomposition
$M_n(\mathbb{C}) = \bigoplus_{l=-(n-1)}^{n-1} \mathcal{V}_l$. -/
theorem eq_sum_diagSubspace_proj (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) :
    x = ∑ l : DiagIdx n,
      Matrix.of fun (i j : Fin n) ↦ if (i : ℤ) - (j : ℤ) = l.1 then x i j else 0 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.of_apply]
  have hbounds : (i : ℤ) - (j : ℤ) ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1) := by
    rw [Finset.mem_Icc]; omega
  let l₀ : DiagIdx n := ⟨(i : ℤ) - (j : ℤ), hbounds⟩
  rw [Finset.sum_eq_single l₀]
  · simp [l₀]
  · intro l _ hl
    have hne : (i : ℤ) - (j : ℤ) ≠ l.1 := fun h ↦ hl (Subtype.ext h.symm)
    simp [hne]
  · intro hl; exact absurd (Finset.mem_univ l₀) hl

/-- Orthogonal cyclic-diagonal decomposition
$M_n(\mathbb{C}) = \bigoplus_{j=0}^{n-1} \mathcal{B}_j$. -/
theorem eq_sum_cyclicDiagSubspace_proj (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) :
    x = ∑ j : Fin n, Matrix.of fun a b ↦ if b - a = j then x a b else 0 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (b - a)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hj; exact absurd (Finset.mem_univ (b - a)) hj

/-- Equality $\mathcal{B}_0 = \mathcal{V}_0$ of the zeroth cyclic-diagonal and main-diagonal
subspaces. -/
theorem cyclicDiagSubspace_zero_eq_diagSubspace_zero (n : ℕ) [NeZero n] :
    cyclicDiagSubspace n 0 = diagSubspace n 0 := by
  ext x
  simp only [mem_cyclicDiagSubspace_iff, mem_diagSubspace_iff]
  constructor
  · intro h a b hab
    apply h
    intro hba
    have heq : a = b := (sub_eq_zero.mp hba).symm
    exact hab (by simp [heq])
  · intro h a b hab
    apply h
    intro hab0
    have heq : a = b := Fin.ext (by omega)
    exact hab (sub_eq_zero.mpr heq.symm)

private theorem fin_sub_eq_iff_nat {n : ℕ} (a b j : Fin n) :
    b - a = j ↔ (n - (a : ℕ) + (b : ℕ)) % n = (j : ℕ) := by
  rw [Fin.ext_iff, Fin.sub_def]

/-- Direct-sum splitting $\mathcal{B}_j = \mathcal{V}_{-j} \oplus \mathcal{V}_{n - j}$ for
$0 \le j < n$. -/
theorem cyclicDiagSubspace_eq_sup_diagSubspace {n : ℕ} (j : Fin n) :
    cyclicDiagSubspace n j =
      diagSubspace n (-(j : ℤ)) ⊔ diagSubspace n ((n : ℤ) - (j : ℤ)) := by
  ext x
  constructor
  · intro hx
    let x₁ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ if (a : ℤ) - (b : ℤ) = -(j : ℤ) then x a b else 0
    let x₂ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ if (a : ℤ) - (b : ℤ) = (n : ℤ) - (j : ℤ) then x a b else 0
    have hx₁ : x₁ ∈ diagSubspace n (-(j : ℤ)) := fun a b hab ↦ by simp [x₁, hab]
    have hx₂ : x₂ ∈ diagSubspace n ((n : ℤ) - (j : ℤ)) := fun a b hab ↦ by simp [x₂, hab]
    have hsum : x₁ + x₂ = x := by
      ext a b
      simp only [Matrix.add_apply, x₁, x₂, Matrix.of_apply]
      by_cases hba : b - a = j
      · have hmod : (n - (a : ℕ) + (b : ℕ)) % n = (j : ℕ) := (fin_sub_eq_iff_nat a b j).mp hba
        by_cases hab_lt : (a : ℕ) ≤ (b : ℕ)
        · have hdiff : (a : ℤ) - (b : ℤ) = -(j : ℤ) := by
            have h1 : (b : ℕ) - (a : ℕ) < n := by omega
            have h2 : (n - (a : ℕ) + (b : ℕ)) % n = (b : ℕ) - (a : ℕ) := by
              have : n - (a : ℕ) + (b : ℕ) = n + ((b : ℕ) - (a : ℕ)) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h1]
            omega
          simp only [hdiff, ↓reduceIte]
          split_ifs with h2
          · omega
          · exact add_zero _
        · have hdiff : (a : ℤ) - (b : ℤ) = (n : ℤ) - (j : ℤ) := by
            have h1 : n - (a : ℕ) + (b : ℕ) < n := by omega
            rw [Nat.mod_eq_of_lt h1] at hmod
            omega
          simp only [hdiff, ↓reduceIte]
          split_ifs with h1
          · omega
          · exact zero_add _
      · have h1 : (a : ℤ) - (b : ℤ) ≠ -(j : ℤ) := by
          intro h
          apply hba
          rw [fin_sub_eq_iff_nat]
          have heq : n - (a : ℕ) + (b : ℕ) = n + (j : ℕ) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
        have h2 : (a : ℤ) - (b : ℤ) ≠ (n : ℤ) - (j : ℤ) := by
          intro h
          apply hba
          rw [fin_sub_eq_iff_nat]
          have heq : n - (a : ℕ) + (b : ℕ) = (j : ℕ) := by omega
          rw [heq, Nat.mod_eq_of_lt j.2]
        simp [h1, h2, hx a b hba]
    rw [← hsum]
    exact Submodule.add_mem_sup hx₁ hx₂
  · intro hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    intro a b hba
    simp only [Matrix.add_apply]
    have h₁ : x₁ a b = 0 := by
      apply hx₁
      intro h
      apply hba
      rw [fin_sub_eq_iff_nat]
      have h1 : n - (a : ℕ) + (b : ℕ) = n + (j : ℕ) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
    have h₂ : x₂ a b = 0 := by
      apply hx₂
      intro h
      apply hba
      rw [fin_sub_eq_iff_nat]
      have h1 : n - (a : ℕ) + (b : ℕ) = (j : ℕ) := by omega
      rw [h1, Nat.mod_eq_of_lt j.2]
    rw [h₁, h₂, add_zero]

theorem natAbs_of_mem_diagIdx {n : ℕ} (l : DiagIdx n) : l.1.natAbs ≤ n := by
  have hm := Finset.mem_Icc.mp l.2
  omega

theorem lt_sub_natAbs_of_neg {n : ℕ} (a b : Fin n) (h : (a : ℤ) - (b : ℤ) < 0) :
    (a : ℕ) < n - ((a : ℤ) - (b : ℤ)).natAbs := by
  have h1 : (((a : ℤ) - (b : ℤ)).natAbs : ℤ) = -((a : ℤ) - (b : ℤ)) :=
    Int.ofNat_natAbs_of_nonpos h.le
  omega

theorem lt_sub_natAbs_of_nonneg {n : ℕ} (a b : Fin n) (h : ¬((a : ℤ) - (b : ℤ) < 0)) :
    (b : ℕ) < n - ((a : ℤ) - (b : ℤ)).natAbs := by
  have h1 : (((a : ℤ) - (b : ℤ)).natAbs : ℤ) = (a : ℤ) - (b : ℤ) :=
    Int.natAbs_of_nonneg (by omega)
  omega

/-- Forward map of `diagCoordEquiv`. -/
def diagCoordToFun (n : ℕ) (p : Σ l : DiagIdx n, Fin (n - l.1.natAbs)) : Fin n × Fin n :=
  have hle := natAbs_of_mem_diagIdx p.1
  if _ : p.1.1 < 0 then
    (⟨(p.2 : ℕ), by omega⟩, ⟨(p.2 : ℕ) + p.1.1.natAbs, by omega⟩)
  else
    (⟨(p.2 : ℕ) + p.1.1.natAbs, by omega⟩, ⟨(p.2 : ℕ), by omega⟩)

theorem diagCoordToFun_def (n : ℕ) (p : Σ l : DiagIdx n, Fin (n - l.1.natAbs)) :
    diagCoordToFun n p =
      if _ : p.1.1 < 0 then
        (⟨(p.2 : ℕ), by have := natAbs_of_mem_diagIdx p.1; omega⟩,
          ⟨(p.2 : ℕ) + p.1.1.natAbs, by have := natAbs_of_mem_diagIdx p.1; omega⟩)
      else
        (⟨(p.2 : ℕ) + p.1.1.natAbs, by have := natAbs_of_mem_diagIdx p.1; omega⟩,
          ⟨(p.2 : ℕ), by have := natAbs_of_mem_diagIdx p.1; omega⟩) := rfl

/-- Inverse map of `diagCoordEquiv`. -/
def diagCoordInvFun (n : ℕ) (ab : Fin n × Fin n) : Σ l : DiagIdx n, Fin (n - l.1.natAbs) :=
  if h : (ab.1 : ℤ) - (ab.2 : ℤ) < 0 then
    ⟨⟨(ab.1 : ℤ) - (ab.2 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      ⟨(ab.1 : ℕ), lt_sub_natAbs_of_neg ab.1 ab.2 h⟩⟩
  else
    ⟨⟨(ab.1 : ℤ) - (ab.2 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      ⟨(ab.2 : ℕ), lt_sub_natAbs_of_nonneg ab.1 ab.2 h⟩⟩

/-- Coordinate bijection between the diagonal-ordered index set
$\bigsqcup_{l=-(n-1)}^{n-1} \mathrm{Fin}(n - |l|)$ and $\mathrm{Fin}\, n \times \mathrm{Fin}\, n$,
implementing the diagonal vectorization $v$. -/
def diagCoordEquiv (n : ℕ) : (Σ l : DiagIdx n, Fin (n - l.1.natAbs)) ≃ Fin n × Fin n where
  toFun := diagCoordToFun n
  invFun := diagCoordInvFun n
  left_inv p := by
    rcases p with ⟨⟨l, hl⟩, ⟨k, hk⟩⟩
    dsimp only at hk
    have hsig : ∀ (l₁ : DiagIdx n) (hk₁ : k < n - l₁.1.natAbs),
        l₁ = ⟨l, hl⟩ →
        (⟨l₁, ⟨k, hk₁⟩⟩ : Σ m : DiagIdx n, Fin (n - m.1.natAbs)) = ⟨⟨l, hl⟩, ⟨k, hk⟩⟩ := by
      rintro _ hk₁ rfl; rfl
    rw [diagCoordToFun]
    dsimp only [diagCoordInvFun]
    split_ifs with h1 h2
    · have hna : (l.natAbs : ℤ) = -l := Int.ofNat_natAbs_of_nonpos h1.le
      exact hsig _ _ (Subtype.ext (by simp only [h1, ↓reduceDIte, Nat.cast_add, hna]; omega))
    · exfalso
      have hna : (l.natAbs : ℤ) = -l := Int.ofNat_natAbs_of_nonpos h1.le
      apply h2; dsimp only; rw [Nat.cast_add, hna]; omega
    · exfalso
      have hna : (l.natAbs : ℤ) = l := Int.natAbs_of_nonneg (by omega)
      dsimp only at *; rw [Nat.cast_add, hna] at *; omega
    · have hna : (l.natAbs : ℤ) = l := Int.natAbs_of_nonneg (by omega)
      exact hsig _ _ (Subtype.ext (by simp only [h1, ↓reduceDIte, Nat.cast_add, hna]; omega))
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    rw [diagCoordInvFun]
    split_ifs with h1
    · dsimp only [diagCoordToFun] at h1 ⊢
      simp only [h1, ↓reduceDIte]
      have hna : (((a : ℤ) - (b : ℤ)).natAbs : ℤ) = -((a : ℤ) - (b : ℤ)) :=
        Int.ofNat_natAbs_of_nonpos h1.le
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    · dsimp only [diagCoordToFun] at h1 ⊢
      simp only [h1, ↓reduceDIte]
      have hna : (((a : ℤ) - (b : ℤ)).natAbs : ℤ) = (a : ℤ) - (b : ℤ) :=
        Int.natAbs_of_nonneg (by omega)
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl

theorem diagCoordEquiv_apply (n : ℕ) (p : Σ l : DiagIdx n, Fin (n - l.1.natAbs)) :
    diagCoordEquiv n p = diagCoordToFun n p := rfl

/-- Coordinate bijection between the cyclic-diagonal index set
$\mathrm{Fin}\, n \times \mathrm{Fin}\, n$ and matrix coordinates
$\mathrm{Fin}\, n \times \mathrm{Fin}\, n$, mapping $(j, i) \mapsto (i, i + j \bmod n)$ and
implementing the cyclic-diagonal vectorization $b$. -/
def cyclicCoordEquiv (n : ℕ) : (Fin n × Fin n) ≃ Fin n × Fin n where
  toFun ji :=
    (ji.2, ⟨((ji.2 : ℕ) + (ji.1 : ℕ)) % n,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact ji.1.elim0))⟩)
  invFun ab :=
    (⟨(n - (ab.1 : ℕ) + (ab.2 : ℕ)) % n,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact ab.1.elim0))⟩, ab.1)
  left_inv ji := by
    rcases ji with ⟨j, i⟩
    ext
    · dsimp
      by_cases hlt : (i : ℕ) + (j : ℕ) < n
      · have hmod : ((i : ℕ) + (j : ℕ)) % n = (i : ℕ) + (j : ℕ) := Nat.mod_eq_of_lt hlt
        rw [hmod]
        have heq : n - (i : ℕ) + ((i : ℕ) + (j : ℕ)) = n + (j : ℕ) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
      · have hlt2 : (i : ℕ) + (j : ℕ) - n < n := by omega
        have hmod : ((i : ℕ) + (j : ℕ)) % n = (i : ℕ) + (j : ℕ) - n := by
          have heq0 : (i : ℕ) + (j : ℕ) = n + ((i : ℕ) + (j : ℕ) - n) := by omega
          conv_lhs => rw [heq0]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
        rw [hmod]
        have heq : n - (i : ℕ) + ((i : ℕ) + (j : ℕ) - n) = (j : ℕ) := by omega
        rw [heq, Nat.mod_eq_of_lt j.2]
    · rfl
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    ext
    · rfl
    · dsimp
      by_cases hab : (a : ℕ) ≤ (b : ℕ)
      · have hlt : (b : ℕ) - (a : ℕ) < n := by omega
        have hmod : (n - (a : ℕ) + (b : ℕ)) % n = (b : ℕ) - (a : ℕ) := by
          have : n - (a : ℕ) + (b : ℕ) = n + ((b : ℕ) - (a : ℕ)) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
        rw [hmod]
        have heq : (a : ℕ) + ((b : ℕ) - (a : ℕ)) = (b : ℕ) := by omega
        rw [heq, Nat.mod_eq_of_lt b.2]
      · have hlt : n - (a : ℕ) + (b : ℕ) < n := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have heq : (a : ℕ) + (n - (a : ℕ) + (b : ℕ)) = n + (b : ℕ) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt b.2]

theorem cyclicCoordEquiv_apply (n : ℕ) (ji : Fin n × Fin n) :
    cyclicCoordEquiv n ji =
      (ji.2, ⟨((ji.2 : ℕ) + (ji.1 : ℕ)) % n,
        Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact ji.1.elim0))⟩) := rfl

/-- Diagonal vectorization $v(x)$ of $x \in M_n(\mathbb{C})$. -/
def diagVec (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) :
    (Σ l : DiagIdx n, Fin (n - l.1.natAbs)) → ℂ :=
  fun p ↦ x (diagCoordEquiv n p).1 (diagCoordEquiv n p).2

theorem diagVec_apply (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ)
    (p : Σ l : DiagIdx n, Fin (n - l.1.natAbs)) :
    diagVec n x p = x (diagCoordEquiv n p).1 (diagCoordEquiv n p).2 := rfl

/-- Cyclic-diagonal vectorization $b(x)$ of $x \in M_n(\mathbb{C})$. -/
def cyclicVec (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) : (Fin n × Fin n) → ℂ :=
  fun p ↦ x (cyclicCoordEquiv n p).1 (cyclicCoordEquiv n p).2

theorem cyclicVec_apply (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin n) :
    cyclicVec n x p = x (cyclicCoordEquiv n p).1 (cyclicCoordEquiv n p).2 := rfl

/-- Inverse of `diagVec` reconstructing $x \in M_n(\mathbb{C})$ from its diagonal vectorization. -/
def diagVecInv (n : ℕ) (w : (Σ l : DiagIdx n, Fin (n - l.1.natAbs)) → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦ w ((diagCoordEquiv n).symm (a, b))

/-- Inverse of `cyclicVec` reconstructing $x \in M_n(\mathbb{C})$ from its cyclic vectorization. -/
def cyclicVecInv (n : ℕ) (w : (Fin n × Fin n) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦ w ((cyclicCoordEquiv n).symm (a, b))

@[simp]
theorem diagVecInv_diagVec (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) :
    diagVecInv n (diagVec n x) = x := by
  ext a b
  simp [diagVecInv, diagVec]

@[simp]
theorem diagVec_diagVecInv (n : ℕ) (w : (Σ l : DiagIdx n, Fin (n - l.1.natAbs)) → ℂ) :
    diagVec n (diagVecInv n w) = w := by
  ext p
  simp [diagVec, diagVecInv]

@[simp]
theorem cyclicVecInv_cyclicVec (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) :
    cyclicVecInv n (cyclicVec n x) = x := by
  ext a b
  simp [cyclicVecInv, cyclicVec]

@[simp]
theorem cyclicVec_cyclicVecInv (n : ℕ) (w : (Fin n × Fin n) → ℂ) :
    cyclicVec n (cyclicVecInv n w) = w := by
  ext p
  simp [cyclicVec, cyclicVecInv]

/-- The diagonal vectorization $v$ preserves the Hilbert–Schmidt / Euclidean inner product. -/
theorem hsInner_eq_dotProduct_diagVec (n : ℕ) (x y : Matrix (Fin n) (Fin n) ℂ) :
    hsInner x y = ∑ p : Σ l : DiagIdx n, Fin (n - l.1.natAbs),
      star (diagVec n x p) * diagVec n y p := by
  rw [hsInner_eq_sum, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (diagCoordEquiv n)
    (fun p ↦ star (diagVec n x p) * diagVec n y p)
    (fun ab ↦ star (x ab.1 ab.2) * y ab.1 ab.2)
    (fun _ ↦ rfl)).symm

/-- The cyclic-diagonal vectorization $b$ preserves the Hilbert–Schmidt / Euclidean inner
product. -/
theorem hsInner_eq_dotProduct_cyclicVec (n : ℕ) (x y : Matrix (Fin n) (Fin n) ℂ) :
    hsInner x y = ∑ p : Fin n × Fin n, star (cyclicVec n x p) * cyclicVec n y p := by
  rw [hsInner_eq_sum, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (cyclicCoordEquiv n)
    (fun p ↦ star (cyclicVec n x p) * cyclicVec n y p)
    (fun ab ↦ star (x ab.1 ab.2) * y ab.1 ab.2)
    (fun _ ↦ rfl)).symm

/-- Standard coordinate matrix of a linear superoperator
$\Phi \in \mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C}))$ on
$\mathrm{Fin}\, n \times \mathrm{Fin}\, n$. -/
def stdSuperopMatrix (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun ab cd ↦ Φ (Matrix.single cd.1 cd.2 1) ab.1 ab.2

theorem stdSuperopMatrix_apply (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ))
    (ab cd : Fin n × Fin n) :
    stdSuperopMatrix n Φ ab cd = Φ (Matrix.single cd.1 cd.2 1) ab.1 ab.2 := rfl

/-- Matrix representation of $\Phi \in \mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C}))$ with respect to
the diagonal vectorization $v$. -/
def diagSuperopMatrix (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Σ l : DiagIdx n, Fin (n - l.1.natAbs))
      (Σ l : DiagIdx n, Fin (n - l.1.natAbs)) ℂ :=
  Matrix.of fun p q ↦
    let cd := diagCoordEquiv n q
    diagVec n (Φ (Matrix.single cd.1 cd.2 1)) p

theorem diagSuperopMatrix_apply (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ))
    (p q : Σ l : DiagIdx n, Fin (n - l.1.natAbs)) :
    diagSuperopMatrix n Φ p q =
      diagVec n (Φ (Matrix.single (diagCoordEquiv n q).1 (diagCoordEquiv n q).2 1)) p := rfl

/-- Matrix representation of $\Phi \in \mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C}))$ with respect to
the cyclic-diagonal vectorization $b$. -/
def cyclicSuperopMatrix (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun p q ↦
    let cd := cyclicCoordEquiv n q
    cyclicVec n (Φ (Matrix.single cd.1 cd.2 1)) p

theorem cyclicSuperopMatrix_apply (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ))
    (p q : Fin n × Fin n) :
    cyclicSuperopMatrix n Φ p q =
      cyclicVec n (Φ (Matrix.single (cyclicCoordEquiv n q).1 (cyclicCoordEquiv n q).2 1)) p := rfl

/-- `diagSuperopMatrix` is a coordinate reindexing of `stdSuperopMatrix`. -/
theorem diagSuperopMatrix_eq_reindex (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    diagSuperopMatrix n Φ =
      Matrix.reindex (diagCoordEquiv n).symm (diagCoordEquiv n).symm (stdSuperopMatrix n Φ) := by
  ext p q
  simp [diagSuperopMatrix, diagVec, stdSuperopMatrix]

/-- `cyclicSuperopMatrix` is a coordinate reindexing of `stdSuperopMatrix`. -/
theorem cyclicSuperopMatrix_eq_reindex (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    cyclicSuperopMatrix n Φ =
      Matrix.reindex (cyclicCoordEquiv n).symm (cyclicCoordEquiv n).symm
        (stdSuperopMatrix n Φ) := by
  ext p q
  simp [cyclicSuperopMatrix, cyclicVec, stdSuperopMatrix]

private lemma matrix_eq_sum_single (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) :
    x = ∑ c : Fin n, ∑ d : Fin n, x c d • Matrix.single c d (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, single_one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    simp [Ne.symm hc]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Intertwining identity $v(\Phi(x)) = [\Phi]_v v(x)$ for all $x \in M_n(\mathbb{C})$. -/
theorem diagSuperopMatrix_mulVec (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ))
    (x : Matrix (Fin n) (Fin n) ℂ) :
    diagSuperopMatrix n Φ *ᵥ diagVec n x = diagVec n (Φ x) := by
  ext p
  have hx := matrix_eq_sum_single n x
  simp only [Matrix.mulVec, dotProduct, diagSuperopMatrix, Matrix.of_apply, diagVec]
  conv_rhs => rw [hx, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (diagCoordEquiv n)
    (fun q ↦ Φ (Matrix.single (diagCoordEquiv n q).1 (diagCoordEquiv n q).2 1)
      (diagCoordEquiv n p).1 (diagCoordEquiv n p).2 * x (diagCoordEquiv n q).1
      (diagCoordEquiv n q).2)
    (fun cd ↦ x cd.1 cd.2 * Φ (Matrix.single cd.1 cd.2 1)
      (diagCoordEquiv n p).1 (diagCoordEquiv n p).2)
    (fun q ↦ mul_comm _ _)

/-- Intertwining identity $b(\Phi(x)) = [\Phi]_b b(x)$ for all $x \in M_n(\mathbb{C})$. -/
theorem cyclicSuperopMatrix_mulVec (n : ℕ) (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ))
    (x : Matrix (Fin n) (Fin n) ℂ) :
    cyclicSuperopMatrix n Φ *ᵥ cyclicVec n x = cyclicVec n (Φ x) := by
  ext p
  have hx := matrix_eq_sum_single n x
  simp only [Matrix.mulVec, dotProduct, cyclicSuperopMatrix, Matrix.of_apply, cyclicVec]
  conv_rhs => rw [hx, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (cyclicCoordEquiv n)
    (fun q ↦ Φ (Matrix.single (cyclicCoordEquiv n q).1 (cyclicCoordEquiv n q).2 1)
      (cyclicCoordEquiv n p).1 (cyclicCoordEquiv n p).2 * x (cyclicCoordEquiv n q).1
      (cyclicCoordEquiv n q).2)
    (fun cd ↦ x cd.1 cd.2 * Φ (Matrix.single cd.1 cd.2 1)
      (cyclicCoordEquiv n p).1 (cyclicCoordEquiv n p).2)
    (fun q ↦ mul_comm _ _)

/-- Diagonal and cyclic-diagonal superoperator matrices have identical operator norm. -/
theorem l2OpNorm_diagSuperopMatrix_eq_cyclicSuperopMatrix (n : ℕ)
    (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix.l2OpNorm (diagSuperopMatrix n Φ) = Matrix.l2OpNorm (cyclicSuperopMatrix n Φ) := by
  rw [diagSuperopMatrix_eq_reindex, cyclicSuperopMatrix_eq_reindex,
    Matrix.l2OpNorm_reindex, Matrix.l2OpNorm_reindex]

/-- Diagonal and cyclic-diagonal superoperator matrices have identical Hilbert–Schmidt norm. -/
theorem hsNorm_diagSuperopMatrix_eq_cyclicSuperopMatrix (n : ℕ)
    (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    hsNorm (diagSuperopMatrix n Φ) = hsNorm (cyclicSuperopMatrix n Φ) := by
  rw [diagSuperopMatrix_eq_reindex, cyclicSuperopMatrix_eq_reindex,
    hsNorm_reindex, hsNorm_reindex]

end SubspacesAndVectorizations

end Papers.arxiv_2305_10514
end
