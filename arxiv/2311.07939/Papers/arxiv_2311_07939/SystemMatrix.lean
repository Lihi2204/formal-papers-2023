module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_07939.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# System Matrix Null Space, Determinant Factorization, and First-Order Perturbation

Proves the exact null-space characterization of `M(α)`, the block-determinant reduction identity
for `det(λ I - M(α))` in full `m ≥ 1` generality, and the first-order eigenvalue perturbation
formula for semisimple eigenvalues from Doostmohammadian, Jiang, Liaquat, Aghasi, and Zarrabi,
*Discretized Distributed Optimization over Dynamic Digraphs* (`arXiv:2311.07939`).

## Main declarations

* `Papers.«arxiv-2311.07939».kronecker_one_mulVec_apply`,
  `Papers.«arxiv-2311.07939».systemMatrix_mulVec_eq_zero_iff`: exact null-space characterization
  `ker M(α) = span { [1_n; 0_n] ⊗ I_m }` for every `α ≠ 0` and strongly connected
  weight-balanced `W, A`.
* `Papers.«arxiv-2311.07939».det_systemBlock_sub`,
  `Papers.«arxiv-2311.07939».eval_charpoly_systemMatrix`: exact block-determinant factorization
  `det(λ I - M(α)) = det((λ I - Ā ⊗ I_m)(λ I - W̄ ⊗ I_m) + α λ H)` valid for arbitrary `m ≥ 1`,
  arbitrary `α`, and arbitrary matrices `W̄, Ā, H`.
* `Papers.«arxiv-2311.07939».firstOrder_eigenvalue_perturbation_of_semisimple`: first-order
  eigenvalue derivative formula for a semisimple eigenvalue with biorthogonal right/left
  eigenvector matrices `Uᵀ V = I_l`.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Section III.B (null space of `M(α)`): `systemMatrix_mulVec_eq_zero_iff`.
  * Lemma 4 (`\label{lem_dM}`): `firstOrder_eigenvalue_perturbation_of_semisimple`.
  * Section III.C Eq. (19) (`\label{eq_m=1}`): `det_systemBlock_sub`,
    `eval_charpoly_systemMatrix`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Kronecker Matrix

namespace Papers.arxiv_2311_07939

/-! ### Exact Null-Space Characterization of `M(α)` -/

section NullSpace

variable {V M : Type*} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]

omit [DecidableEq V] in
/-- Action of `(L ⊗ₖ 1)` on a vector `v : V × M → ℝ`. -/
theorem kronecker_one_mulVec_apply (L : Matrix V V ℝ) (v : V × M → ℝ) (i : V) (k : M) :
    ((L ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ v) (i, k) = (L *ᵥ (fun j ↦ v (j, k))) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  trans ∑ j : V, L i j * v (j, k)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · rfl

/-- Null space of `M(α)`: for strongly connected weight-balanced nonnegative weight matrices
`W, A`, any `H`, and any `α ≠ 0`, a vector `Sum.elim x y` lies in `ker M(α)` if and only if
`y = 0` and `x` is consensus (`∀ i j k, x (i, k) = x (j, k)`). -/
theorem systemMatrix_mulVec_eq_zero_iff [Nonempty V] {W A : Matrix V V ℝ}
    (hW_nn : W.IsNonnegWeightMatrix) (hW_bal : W.IsWeightBalanced)
    (hW_conn : W.IsStronglyConnected)
    (hA_nn : A.IsNonnegWeightMatrix) (hA_conn : A.IsStronglyConnected)
    (H : V → Matrix M M ℝ) {α : ℝ} (hα : α ≠ 0) (x y : V × M → ℝ) :
    systemMatrix W A H α *ᵥ Sum.elim x y = 0 ↔
      (∀ i j k, x (i, k) = x (j, k)) ∧ y = 0 := by
  constructor
  · intro h0
    have htop : (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ x - α • y = 0 := by
      ext p
      have hp := congrFun h0 (Sum.inl p)
      rw [systemMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inl] at hp
      simpa [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_add_neg] using hp
    have hbot : hessianBlockDiag H *ᵥ ((negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ x) +
        (negOutLaplacian A ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ y - α • (hessianBlockDiag H *ᵥ y) = 0 := by
      ext p
      have hp := congrFun h0 (Sum.inr p)
      rw [systemMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inr] at hp
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hp ⊢
      linarith
    have hWx_eq : (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ x = α • y :=
      sub_eq_zero.mp htop
    have hAy : (negOutLaplacian A ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ y = 0 := by
      rw [hWx_eq, Matrix.mulVec_smul] at hbot
      ext p
      have hp := congrFun hbot p
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hp ⊢
      linarith
    have hy_const : ∀ k : M, ∃ c : ℝ, ∀ i : V, y (i, k) = c := by
      intro k
      have hAk : A.outLaplacian *ᵥ (fun i ↦ y (i, k)) = 0 := by
        ext i
        have hi := congrFun hAy (i, k)
        rw [kronecker_one_mulVec_apply, Pi.zero_apply, negOutLaplacian_def,
          Matrix.neg_mulVec, Pi.neg_apply, neg_eq_zero] at hi
        exact hi
      obtain ⟨c, hc⟩ := Matrix.eq_const_of_outLaplacian_mulVec_eq_zero hA_nn hA_conn hAk
      exact ⟨c, fun i ↦ congrFun hc i⟩
    have hy0 : y = 0 := by
      ext ⟨i, k⟩
      obtain ⟨c, hc⟩ := hy_const k
      have hsum : ∑ j : V, (negOutLaplacian W *ᵥ (fun u ↦ x (u, k))) j = 0 := by
        have hbal1 : (1 : V → ℝ) ᵥ* negOutLaplacian W = 0 :=
          (one_vecMul_negOutLaplacian_eq_zero_iff W).mpr hW_bal
        calc ∑ j : V, (negOutLaplacian W *ᵥ (fun u ↦ x (u, k))) j
            = (1 : V → ℝ) ⬝ᵥ (negOutLaplacian W *ᵥ (fun u ↦ x (u, k))) := by simp [dotProduct]
          _ = ((1 : V → ℝ) ᵥ* negOutLaplacian W) ⬝ᵥ (fun u ↦ x (u, k)) :=
              Matrix.dotProduct_mulVec _ _ _
          _ = 0 := by rw [hbal1, zero_dotProduct]
      have hsum_y : ∑ j : V, (α * y (j, k)) = 0 := by
        have heq : ∀ j : V, α * y (j, k) = (negOutLaplacian W *ᵥ (fun u ↦ x (u, k))) j := by
          intro j
          have hj := congrFun hWx_eq (j, k)
          rw [kronecker_one_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hj
          exact hj.symm
        simp only [heq, hsum]
      have hsum_c : (Fintype.card V : ℝ) * (α * c) = 0 := by
        simpa [hc, Finset.sum_const, nsmul_eq_mul] using hsum_y
      have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hc0 : c = 0 := by
        rcases mul_eq_zero.mp hsum_c with h | h
        · exact absurd h hcard_ne
        · exact (mul_eq_zero.mp h).resolve_left hα
      rw [hc i, hc0, Pi.zero_apply]
    refine ⟨fun i j k ↦ ?_, hy0⟩
    rw [hy0, smul_zero] at hWx_eq
    have hWk : W.outLaplacian *ᵥ (fun u ↦ x (u, k)) = 0 := by
      ext u
      have hu := congrFun hWx_eq (u, k)
      rw [kronecker_one_mulVec_apply, Pi.zero_apply, negOutLaplacian_def,
        Matrix.neg_mulVec, Pi.neg_apply, neg_eq_zero] at hu
      exact hu
    exact (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hW_nn hW_conn).mp hWk i j
  · rintro ⟨hx_cons, rfl⟩
    have hWx : (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ x = 0 := by
      ext ⟨i, k⟩
      rw [kronecker_one_mulVec_apply, Pi.zero_apply, negOutLaplacian_mulVec_apply,
        neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hx_cons i j k, sub_self, mul_zero]
    ext (p | p)
    · simp [systemMatrix_def, Matrix.fromBlocks_mulVec, hWx]
    · simp [systemMatrix_def, Matrix.fromBlocks_mulVec, ← Matrix.mulVec_mulVec, hWx]

end NullSpace

/-! ### Exact Determinant Identity in Full `m ≥ 1` Generality -/

section DeterminantIdentity

variable {V M : Type*} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]

/-- Block determinant reduction: for any matrices `W₀, A₀, H₀ : Matrix ι ι ℂ` and scalars
`α, z : ℂ`, `det(z • 1 - fromBlocks W₀ (-α • 1) (H₀ * W₀) (A₀ - α • H₀)) =`
`det((z • 1 - A₀) * (z • 1 - W₀) + (α * z) • H₀)`. -/
theorem det_systemBlock_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W₀ A₀ H₀ : Matrix ι ι ℂ) (α z : ℂ) :
    (z • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) -
        Matrix.fromBlocks W₀ (-(α • (1 : Matrix ι ι ℂ))) (H₀ * W₀) (A₀ - α • H₀)).det =
      ((z • 1 - A₀) * (z • 1 - W₀) + (α * z) • H₀).det := by
  set U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 1 0 (-H₀) 1
  have hU_det : U.det = 1 := by simp [U]
  set B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    z • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) -
      Matrix.fromBlocks W₀ (-(α • (1 : Matrix ι ι ℂ))) (H₀ * W₀) (A₀ - α • H₀)
  have hB : B = Matrix.fromBlocks (z • 1 - W₀) (α • 1) (-(H₀ * W₀)) (z • 1 - A₀ + α • H₀) := by
    ext (i | i) (j | j) <;>
      simp [B, Matrix.one_apply, sub_eq_add_neg, add_assoc] ; ring
  have hUB : U * B = Matrix.fromBlocks (z • 1 - W₀) (α • 1) (-(z • H₀)) (z • 1 - A₀) := by
    rw [hB]
    simp only [U, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_add]
    ext (i | i) (j | j) <;>
      simp [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  have hdet_UB : (U * B).det = ((z • 1 - A₀) * (z • 1 - W₀) + (α * z) • H₀).det := by
    rw [hUB]
    by_cases hα : α = 0
    · subst hα
      simp only [zero_smul, zero_mul, add_zero, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul]
      ring
    · set S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 0 (-1) 1 0
      have hS_det : S.det = 1 := by
        have hS_eq : S = Matrix.fromBlocks (1 : Matrix ι ι ℂ) (-1) 0 1 *
            Matrix.fromBlocks 1 0 1 1 * Matrix.fromBlocks 1 (-1) 0 1 := by
          simp only [S, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg,
            neg_zero, add_zero, zero_add, add_neg_cancel, neg_add_cancel]
        rw [hS_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_fromBlocks_zero₁₂, Matrix.det_one]
        ring
      have hmulS : Matrix.fromBlocks (z • 1 - W₀) (α • 1) (-(z • H₀)) (z • 1 - A₀) * S =
          Matrix.fromBlocks (α • 1) (-(z • 1 - W₀)) (z • 1 - A₀) (z • H₀) := by
        simp only [S, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg,
          add_zero, zero_add, neg_neg]
      let _instInv : Invertible (α • (1 : Matrix ι ι ℂ)) :=
        ⟨α⁻¹ • 1,
          by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hα,
            one_smul],
          by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hα,
            one_smul]⟩
      have hschur := Matrix.det_fromBlocks₁₁ (α • (1 : Matrix ι ι ℂ)) (-(z • 1 - W₀))
        (z • 1 - A₀) (z • H₀)
      have hinv_eq : ⅟(α • (1 : Matrix ι ι ℂ)) = α⁻¹ • (1 : Matrix ι ι ℂ) := rfl
      have hdet_eq : (Matrix.fromBlocks (z • 1 - W₀) (α • 1) (-(z • H₀)) (z • 1 - A₀)).det =
          (Matrix.fromBlocks (α • 1) (-(z • 1 - W₀)) (z • 1 - A₀) (z • H₀)).det := by
        rw [← hmulS, Matrix.det_mul, hS_det, mul_one]
      rw [hdet_eq, hschur, hinv_eq, ← Matrix.det_mul]
      congr 1
      rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, Matrix.mul_assoc, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, Matrix.mul_neg, smul_neg, smul_neg, sub_neg_eq_add,
        smul_smul, smul_smul, mul_inv_cancel₀ hα, one_smul, add_comm]
  rw [← hdet_UB, Matrix.det_mul, hU_det, one_mul]

/-- Exact characteristic polynomial identity in full `m ≥ 1` generality: for any `W, A`, any
local Hessians `H`, any `α : ℝ`, and any `z : ℂ`,
`charpoly(M(α))(z) = det((z I - Ā ⊗ I_m)(z I - W̄ ⊗ I_m) + (α z) H)`. -/
theorem eval_charpoly_systemMatrix (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) (α : ℝ) (z : ℂ) :
    ((systemMatrix W A H α).map Complex.ofReal).charpoly.eval z =
      ((z • 1 - (negOutLaplacian A ⊗ₖ (1 : Matrix M M ℝ)).map Complex.ofReal) *
        (z • 1 - (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)).map Complex.ofReal) +
        ((α : ℂ) * z) • (hessianBlockDiag H).map Complex.ofReal).det := by
  rw [Matrix.eval_charpoly]
  have hsc : Matrix.scalar ((V × M) ⊕ (V × M)) z =
      z • (1 : Matrix ((V × M) ⊕ (V × M)) ((V × M) ⊕ (V × M)) ℂ) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hmap : (systemMatrix W A H α).map Complex.ofReal =
      Matrix.fromBlocks
        ((negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)).map Complex.ofReal)
        (-((α : ℂ) • (1 : Matrix (V × M) (V × M) ℂ)))
        ((hessianBlockDiag H).map Complex.ofReal *
          (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)).map Complex.ofReal)
        ((negOutLaplacian A ⊗ₖ (1 : Matrix M M ℝ)).map Complex.ofReal -
          (α : ℂ) • (hessianBlockDiag H).map Complex.ofReal) := by
    ext (i | i) (j | j)
    · simp [systemMatrix_def]
    · by_cases hij : i = j <;> simp [systemMatrix_def, hij]
    · simp only [systemMatrix_def, Matrix.map_apply, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
    · by_cases hij : i.1 = j.1 <;> simp [systemMatrix_def, hij]
  rw [hsc, hmap]
  exact det_systemBlock_sub _ _ _ (α : ℂ) z

end DeterminantIdentity

/-! ### First-Order Eigenvalue Perturbation of a Semisimple Eigenvalue -/

section Lemma4

/-- First-order eigenvalue perturbation for a semisimple eigenvalue: let `P : ℝ → Matrix n n ℂ`
be differentiable at `0` with derivative `P'`. Suppose `λ₀` is an eigenvalue of `P 0` with
right eigenvector columns `V : Matrix n l ℂ` and biorthogonal left eigenvector rows
`Uᵀ : Matrix l n ℂ` (`Uᵀ * P 0 = λ₀ • Uᵀ`, `Uᵀ * V = 1`). If `(λ(α), v(α))` is a
differentiable eigenpair branch (`P α *ᵥ v α = λ α • v α`) with `v 0 = V *ᵥ c`, then `λ'(0)` is
an eigenvalue of the `l × l` matrix `Uᵀ * P' * V` with eigenvector `c`. -/
theorem firstOrder_eigenvalue_perturbation_of_semisimple {n l : Type*}
    [Fintype n] [Fintype l] [DecidableEq l]
    {P : ℝ → Matrix n n ℂ} {P' : Matrix n n ℂ} {lam : ℝ → ℂ} {lam' : ℂ}
    {v : ℝ → n → ℂ} {v' : n → ℂ} {V : Matrix n l ℂ} {U : Matrix n l ℂ} {c : l → ℂ}
    (hP_deriv : ∀ i j, HasDerivAt (fun α ↦ P α i j) (P' i j) 0)
    (hlam_deriv : HasDerivAt lam lam' 0)
    (hv_deriv : ∀ i, HasDerivAt (fun α ↦ v α i) (v' i) 0)
    (heig : ∀ α, P α *ᵥ v α = lam α • v α)
    (hU_left : Uᵀ * P 0 = lam 0 • Uᵀ)
    (hUV : Uᵀ * V = 1)
    (hv0 : v 0 = V *ᵥ c) :
    (Uᵀ * P' * V) *ᵥ c = lam' • c := by
  have hdiff : P' *ᵥ v 0 + P 0 *ᵥ v' = lam' • v 0 + lam 0 • v' := by
    ext i
    have hlhs : HasDerivAt (fun α ↦ (P α *ᵥ v α) i) ((P' *ᵥ v 0 + P 0 *ᵥ v') i) 0 := by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
      have hterm : ∀ j : n, HasDerivAt (fun α ↦ P α i j * v α j)
          (P' i j * v 0 j + P 0 i j * v' j) 0 := fun j ↦ by
        convert (hP_deriv i j).mul (hv_deriv j) using 1
      have hsum : HasDerivAt (fun α ↦ ∑ j : n, P α i j * v α j)
          (∑ j : n, (P' i j * v 0 j + P 0 i j * v' j)) 0 := by
        convert HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j using 1
      simpa only [Finset.sum_add_distrib] using hsum
    have hrhs : HasDerivAt (fun α ↦ (lam α • v α) i) ((lam' • v 0 + lam 0 • v') i) 0 := by
      have hmul : HasDerivAt (fun α ↦ lam α * v α i) (lam' * v 0 i + lam 0 * v' i) 0 := by
        convert hlam_deriv.mul (hv_deriv i) using 1
      simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hmul
    have heq : (fun α ↦ (P α *ᵥ v α) i) = fun α ↦ (lam α • v α) i :=
      funext fun α ↦ congrFun (heig α) i
    rw [heq] at hlhs
    exact hlhs.unique hrhs
  have hmul : Uᵀ *ᵥ (P' *ᵥ v 0 + P 0 *ᵥ v') = Uᵀ *ᵥ (lam' • v 0 + lam 0 • v') :=
    congrArg (Uᵀ *ᵥ ·) hdiff
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at hmul
  rw [hU_left, Matrix.smul_mulVec] at hmul
  have hcancel : (Uᵀ * P') *ᵥ v 0 = lam' • (Uᵀ *ᵥ v 0) := add_right_cancel hmul
  rw [hv0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec] at hcancel
  exact hcancel

end Lemma4

end Papers.arxiv_2311_07939
