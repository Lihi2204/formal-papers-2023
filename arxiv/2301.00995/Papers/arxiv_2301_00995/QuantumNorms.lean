module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix norms, tensor perturbation bounds, and the `A_{m,θ}` / `U_{m,θ}` operators

This module formalizes Section 5.2.2 and Appendix A of `arXiv:2301.00995`:
* Frobenius norm `frobeniusNorm` and Euclidean operator norm `opNorm`, with
  `fact_frobenius_operator_bound` (Fact 5.7), `fact_operator_tensor_product_bound` (Fact 5.8),
  and `fact_l2_distance_trace_distance_bound` (Fact 5.9).
* The single-qubit rotation `expPauliX`, non-unitary operator `nuRot` (`A_θ`), multi-qubit
  non-unitary operator `multiNuRot` (`A_{m,θ}`), and its Gram-Schmidt unitary approximation
  `uRotGate` (`U_{m,θ}`).
* `lem_multiNUrot_inner_products` (Lemma 5.10) and `lem_frobenius_Urot_NUrot_bound` (Lemma 5.11).
-/

public section

namespace Papers.arxiv_2301_00995

open Finset Matrix
open scoped ComplexOrder Kronecker

/-! ### Frobenius norm, operator norm, and perturbation bounds -/

/-- Frobenius norm `‖M‖_F = √(∑_{i, j} |M_{i, j}|²)` of a finite complex matrix. -/
@[expose] noncomputable def frobeniusNorm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2)

theorem frobeniusNorm_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    0 ≤ frobeniusNorm M :=
  Real.sqrt_nonneg _

theorem frobeniusNorm_sq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    frobeniusNorm M ^ 2 = ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `‖M‖_F = √(Re(Tr(Mᴴ M)))`, matching the definition in Section 5.2.2. -/
theorem frobeniusNorm_eq_sqrt_trace {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    frobeniusNorm M = Real.sqrt (Matrix.trace (Mᴴ * M)).re := by
  unfold frobeniusNorm
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Action of `Matrix.toEuclideanCLM` on coordinates. -/
@[simp] theorem toEuclideanCLM_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) M v).ofLp = M *ᵥ v.ofLp := rfl

/-- Euclidean operator norm `‖M‖_∞ = sup_{‖ψ‖ = 1} ‖M ψ‖`. -/
@[expose] noncomputable def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖

theorem opNorm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    opNorm M = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ := rfl

theorem opNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    0 ≤ opNorm M :=
  norm_nonneg _

theorem norm_mulVec_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ≤ opNorm M * ‖v‖ :=
  ContinuousLinearMap.le_opNorm _ v

theorem opNorm_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C) :
    opNorm M ≤ C ↔ ∀ v : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ≤ C * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_iff hC

theorem opNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ) :
    opNorm (M + N) ≤ opNorm M + opNorm N := by
  unfold opNorm
  rw [map_add]
  exact norm_add_le _ _

theorem opNorm_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ) :
    opNorm (M * N) ≤ opNorm M * opNorm N := by
  unfold opNorm
  have hcomp : Matrix.toEuclideanCLM (𝕜 := ℂ) (M * N) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) M).comp (Matrix.toEuclideanCLM (𝕜 := ℂ) N) := by
    ext v i
    simp [Matrix.mulVec_mulVec]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem opNorm_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    opNorm Mᴴ = opNorm M := by
  have hadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) M) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanCLM_ofLp,
      dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
      Finset.sum_mul, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold opNorm
  rw [← hadj, ContinuousLinearMap.adjoint.norm_map]

/-- Fact 5.7 (`fact:Frobenius_Operator_bound`): `‖M‖_∞ ≤ ‖M‖_F`. -/
theorem fact_frobenius_operator_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : opNorm M ≤ frobeniusNorm M := by
  rw [opNorm_le_iff M (frobeniusNorm_nonneg M)]
  intro v
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ^ 2 ≤ (frobeniusNorm M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobeniusNorm_sq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmul : (Matrix.toEuclideanCLM (𝕜 := ℂ) M v).ofLp i = ∑ j : ι, M i j * v.ofLp j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul]
    calc ‖∑ j : ι, M i j * v.ofLp j‖ ^ 2
        ≤ (∑ j : ι, ‖M i j * v.ofLp j‖) ^ 2 := by
          have h1 := norm_sum_le (Finset.univ : Finset ι) (fun j => M i j * v.ofLp j)
          nlinarith [norm_nonneg (∑ j : ι, M i j * v.ofLp j)]
      _ = (∑ j : ι, ‖M i j‖ * ‖v.ofLp j‖) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ (∑ j : ι, ‖M i j‖ ^ 2) * (∑ j : ι, ‖v.ofLp j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖v.ofLp j‖)
  have hnn1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ := norm_nonneg _
  have hnn2 : 0 ≤ frobeniusNorm M * ‖v‖ := mul_nonneg (frobeniusNorm_nonneg M) (norm_nonneg v)
  nlinarith

/-- Operator norm of a Kronecker product is submultiplicative: `‖M ⊗ N‖_∞ ≤ ‖M‖_∞ ‖N‖_∞`. -/
theorem opNorm_kronecker_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) :
    opNorm (M ⊗ₖ N) ≤ opNorm M * opNorm N := by
  have hsplit : M ⊗ₖ N = (M ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ N) := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have hleft : opNorm (M ⊗ₖ (1 : Matrix κ κ ℂ)) ≤ opNorm M := by
    rw [opNorm_le_iff _ (opNorm_nonneg M)]
    intro v
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M ⊗ₖ (1 : Matrix κ κ ℂ)) v‖ ^ 2 ≤
        (opNorm M * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      let vb : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun a => v.ofLp (a, b))
      have hrow : ∀ a : ι,
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (M ⊗ₖ (1 : Matrix κ κ ℂ)) v).ofLp (a, b) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) M vb).ofLp a := by
        intro a
        simp only [toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, vb]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb'.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      simp_rw [hrow]
      have hle := norm_mulVec_le_opNorm M vb
      have hsq_vb : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M vb‖ ^ 2 ≤ (opNorm M * ‖vb‖) ^ 2 := by
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M vb),
          mul_nonneg (opNorm_nonneg M) (norm_nonneg vb)]
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hsq_vb
      exact hsq_vb
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (M ⊗ₖ (1 : Matrix κ κ ℂ)) v),
      mul_nonneg (opNorm_nonneg M) (norm_nonneg v)]
  have hright : opNorm ((1 : Matrix ι ι ℂ) ⊗ₖ N) ≤ opNorm N := by
    rw [opNorm_le_iff _ (opNorm_nonneg N)]
    intro v
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ N) v‖ ^ 2 ≤
        (opNorm N * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      let va : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun b => v.ofLp (a, b))
      have hrow : ∀ b : κ,
          (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ N) v).ofLp (a, b) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) N va).ofLp b := by
        intro b
        simp only [toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, va]
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; simp [ha'.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hrow]
      have hle := norm_mulVec_le_opNorm N va
      have hsq_va : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) N va‖ ^ 2 ≤ (opNorm N * ‖va‖) ^ 2 := by
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) N va),
          mul_nonneg (opNorm_nonneg N) (norm_nonneg va)]
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hsq_va
      exact hsq_va
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ N) v),
      mul_nonneg (opNorm_nonneg N) (norm_nonneg v)]
  rw [hsplit]
  exact (opNorm_mul_le _ _).trans (mul_le_mul hleft hright (opNorm_nonneg _) (opNorm_nonneg _))

private theorem opNorm_submatrix_equiv_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : β ≃ α) (A : Matrix α α ℂ) :
    opNorm (A.submatrix f f) ≤ opNorm A := by
  rw [opNorm_le_iff _ (opNorm_nonneg A)]
  intro v
  let w : EuclideanSpace ℂ α := WithLp.toLp 2 (fun a => v.ofLp (f.symm a))
  have hw_ofLp : ∀ a : α, w.ofLp a = v.ofLp (f.symm a) := fun _ => rfl
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [hw_ofLp]
      exact Fintype.sum_equiv f.symm (fun a => ‖v.ofLp (f.symm a)‖ ^ 2)
        (fun b => ‖v.ofLp b‖ ^ 2) (fun _ => rfl)
    nlinarith [norm_nonneg w, norm_nonneg v]
  have hact : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix f f) v‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A w‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix f f) v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv f _ _ fun b => ?_
      congr 2
      simp only [toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      refine Fintype.sum_equiv f _ _ fun b' => ?_
      rw [hw_ofLp, Equiv.symm_apply_apply]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix f f) v),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A w)]
  rw [hact, ← hw_norm]
  exact norm_mulVec_le_opNorm A w

theorem opNorm_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (M : Matrix ι ι ℂ) :
    opNorm (M.submatrix e e) = opNorm M := by
  apply le_antisymm (opNorm_submatrix_equiv_le e M)
  have h := opNorm_submatrix_equiv_le e.symm (M.submatrix e e)
  have heq : (M.submatrix e e).submatrix e.symm e.symm = M := by
    ext i j; simp
  rwa [heq] at h

/-- `s`-fold tensor product of matrices `A_0 ⊗ ⋯ ⊗ A_{s-1}` indexed by `Fin s → ι`. -/
@[expose] def tensorProdMatrix {s : ℕ} {ι : Type*} (A : Fin s → Matrix ι ι ℂ) :
    Matrix (Fin s → ι) (Fin s → ι) ℂ :=
  fun y x => ∏ i : Fin s, A i (y i) (x i)

theorem tensorProdMatrix_apply {s : ℕ} {ι : Type*} (A : Fin s → Matrix ι ι ℂ)
    (y x : Fin s → ι) :
    tensorProdMatrix A y x = ∏ i : Fin s, A i (y i) (x i) := rfl

theorem opNorm_tensorProdMatrix_le {s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin s → Matrix ι ι ℂ) :
    opNorm (tensorProdMatrix A) ≤ ∏ i : Fin s, opNorm (A i) := by
  induction s with
  | zero =>
    rw [Fin.prod_univ_zero, opNorm_le_iff _ zero_le_one]
    intro v
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorProdMatrix A) v = v := by
      ext y; simp [tensorProdMatrix, Matrix.mulVec, dotProduct, Unique.eq_default y]
    rw [h1, one_mul]
  | succ s ih =>
    let e : (Fin (s + 1) → ι) ≃ ι × (Fin s → ι) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by ext i; cases i using Fin.cases <;> simp
        right_inv := fun ⟨a, r⟩ => by ext <;> simp }
    have hsub : tensorProdMatrix A =
        (A 0 ⊗ₖ tensorProdMatrix (fun i => A i.succ)).submatrix e e := by
      ext y x
      simp [tensorProdMatrix, e, Matrix.kroneckerMap_apply, Fin.prod_univ_succ]
    rw [hsub, opNorm_submatrix_equiv, Fin.prod_univ_succ]
    exact (opNorm_kronecker_le _ _).trans
      (mul_le_mul_of_nonneg_left (ih (fun i => A i.succ)) (opNorm_nonneg _))

/-- Fact 5.8 (`fact:Operator_Tensor_Product_Bound`): if `‖A_i‖_∞ ≤ 1`, `‖A_i - B_i‖_∞ ≤ ε`, and
`s ε ≤ 1`, then `‖⨂ A_i - ⨂ B_i‖_∞ ≤ 2 s ε`. -/
theorem fact_operator_tensor_product_bound {s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Fin s → Matrix ι ι ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ i, opNorm (A i - B i) ≤ ε)
    (hA : ∀ i, opNorm (A i) ≤ 1)
    (hsε : (s : ℝ) * ε ≤ 1) :
    opNorm (tensorProdMatrix A - tensorProdMatrix B) ≤ 2 * (s : ℝ) * ε := by
  have hpow : opNorm (tensorProdMatrix A - tensorProdMatrix B) ≤ (1 + ε) ^ s - 1 := by
    induction s with
    | zero =>
      have hzero : tensorProdMatrix A - tensorProdMatrix B = 0 := by
        ext y x; simp [tensorProdMatrix]
      rw [hzero, opNorm, map_zero, norm_zero]; norm_num
    | succ s ih =>
      let e : (Fin (s + 1) → ι) ≃ ι × (Fin s → ι) :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by ext i; cases i using Fin.cases <;> simp
          right_inv := fun ⟨a, r⟩ => by ext <;> simp }
      let As := tensorProdMatrix (fun i : Fin s => A i.succ)
      let Bs := tensorProdMatrix (fun i : Fin s => B i.succ)
      have hdecomp : tensorProdMatrix A - tensorProdMatrix B =
          (((A 0 - B 0) ⊗ₖ As) + (B 0 ⊗ₖ (As - Bs))).submatrix e e := by
        ext y x
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply, tensorProdMatrix,
          Matrix.kroneckerMap_apply, Fin.prod_univ_succ, As, Bs]
        change A 0 (y 0) (x 0) * ∏ i : Fin s, A i.succ (y i.succ) (x i.succ) -
            B 0 (y 0) (x 0) * ∏ i : Fin s, B i.succ (y i.succ) (x i.succ) =
          (A 0 (y 0) (x 0) - B 0 (y 0) (x 0)) * (∏ i : Fin s, A i.succ (y i.succ) (x i.succ)) +
            B 0 (y 0) (x 0) *
              (∏ i : Fin s, A i.succ (y i.succ) (x i.succ) -
                ∏ i : Fin s, B i.succ (y i.succ) (x i.succ))
        ring
      have hB0 : opNorm (B 0) ≤ 1 + ε := by
        have h1 : B 0 = A 0 + -(A 0 - B 0) := by abel
        have hneg : opNorm (-(A 0 - B 0)) = opNorm (A 0 - B 0) := by
          unfold opNorm; rw [map_neg, norm_neg]
        have h2 : opNorm (B 0) ≤ opNorm (A 0) + opNorm (A 0 - B 0) :=
          calc opNorm (B 0) = opNorm (A 0 + -(A 0 - B 0)) := by conv_lhs => rw [h1]
            _ ≤ opNorm (A 0) + opNorm (-(A 0 - B 0)) := opNorm_add_le _ _
            _ = opNorm (A 0) + opNorm (A 0 - B 0) := by rw [hneg]
        linarith [hA 0, hdiff 0]
      have hAs : opNorm As ≤ 1 := by
        refine (opNorm_tensorProdMatrix_le _).trans ?_
        calc ∏ i : Fin s, opNorm (A i.succ) ≤ ∏ _i : Fin s, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => opNorm_nonneg _) fun i _ => hA i.succ
          _ = 1 := by simp
      have hsε' : (s : ℝ) * ε ≤ 1 := by
        have : ((s : ℝ) + 1) * ε ≤ 1 := by simpa using hsε
        nlinarith
      have hih := ih (fun i => A i.succ) (fun i => B i.succ) (fun i => hdiff i.succ)
        (fun i => hA i.succ) hsε'
      rw [hdecomp, opNorm_submatrix_equiv]
      calc opNorm (((A 0 - B 0) ⊗ₖ As) + (B 0 ⊗ₖ (As - Bs)))
          ≤ opNorm ((A 0 - B 0) ⊗ₖ As) + opNorm (B 0 ⊗ₖ (As - Bs)) := opNorm_add_le _ _
        _ ≤ opNorm (A 0 - B 0) * opNorm As + opNorm (B 0) * opNorm (As - Bs) :=
            add_le_add (opNorm_kronecker_le _ _) (opNorm_kronecker_le _ _)
        _ ≤ ε * 1 + (1 + ε) * ((1 + ε) ^ s - 1) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul (hdiff 0) hAs (opNorm_nonneg _) hε
            · exact mul_le_mul hB0 hih (opNorm_nonneg _) (by linarith)
        _ = (1 + ε) ^ (s + 1) - 1 := by rw [pow_succ']; ring
  -- Bound (1 + ε)^s - 1 ≤ exp(s ε) - 1 ≤ 2 s ε for 0 ≤ s ε ≤ 1
  have hexp1 : (1 + ε) ^ s ≤ Real.exp ((s : ℝ) * ε) := by
    calc (1 + ε) ^ s ≤ (Real.exp ε) ^ s :=
          pow_le_pow_left₀ (by linarith) (by simpa [add_comm] using Real.add_one_le_exp ε) s
      _ = Real.exp ((s : ℝ) * ε) := by rw [← Real.exp_nat_mul]
  have hexp2 : Real.exp ((s : ℝ) * ε) - 1 ≤ 2 * ((s : ℝ) * ε) := by
    set x : ℝ := (s : ℝ) * ε
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := hsε
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  linarith

/-- Fact 5.9 (`fact:l2_distance_trace_distance_bound`): for unit states `ρ` and `σ`, the L1
distance between their measurement distributions is at most `2 ‖ρ - σ‖ ≤ 4 ‖ρ - σ‖`. -/
theorem fact_l2_distance_trace_distance_bound {ι : Type*} [Fintype ι]
    (ρ σ : EuclideanSpace ℂ ι) (hρ : ‖ρ‖ = 1) (hσ : ‖σ‖ = 1) :
    ∑ x : ι, |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2| ≤ 4 * ‖ρ - σ‖ := by
  have h2 : ∑ x : ι, |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2| ≤ 2 * ‖ρ - σ‖ := by
    have hcs : (∑ x : ι, |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2|) ^ 2 ≤
        (∑ x : ι, ‖ρ.ofLp x - σ.ofLp x‖ ^ 2) * (∑ x : ι, (‖ρ.ofLp x‖ + ‖σ.ofLp x‖) ^ 2) := by
      have hle : ∑ x : ι, |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2| ≤
          ∑ x : ι, ‖ρ.ofLp x - σ.ofLp x‖ * (‖ρ.ofLp x‖ + ‖σ.ofLp x‖) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hfac : |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2| =
            |‖ρ.ofLp x‖ - ‖σ.ofLp x‖| * (‖ρ.ofLp x‖ + ‖σ.ofLp x‖) := by
          rw [show ‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2 =
            (‖ρ.ofLp x‖ - ‖σ.ofLp x‖) * (‖ρ.ofLp x‖ + ‖σ.ofLp x‖) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        rw [hfac]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hnn : 0 ≤ ∑ x : ι, |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsq1 : (∑ x : ι, |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2|) ^ 2 ≤
          (∑ x : ι, ‖ρ.ofLp x - σ.ofLp x‖ * (‖ρ.ofLp x‖ + ‖σ.ofLp x‖)) ^ 2 := by nlinarith
      exact hsq1.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x => ‖ρ.ofLp x - σ.ofLp x‖) (fun x => ‖ρ.ofLp x‖ + ‖σ.ofLp x‖))
    have h1 : ∑ x : ι, ‖ρ.ofLp x - σ.ofLp x‖ ^ 2 = ‖ρ - σ‖ ^ 2 :=
      (EuclideanSpace.norm_sq_eq (ρ - σ)).symm
    have hsum2 : ∑ x : ι, (‖ρ.ofLp x‖ + ‖σ.ofLp x‖) ^ 2 ≤ 4 := by
      have hpt : ∀ x : ι,
          (‖ρ.ofLp x‖ + ‖σ.ofLp x‖) ^ 2 ≤ 2 * (‖ρ.ofLp x‖ ^ 2 + ‖σ.ofLp x‖ ^ 2) := by
        intro x; nlinarith [sq_nonneg (‖ρ.ofLp x‖ - ‖σ.ofLp x‖)]
      calc ∑ x : ι, (‖ρ.ofLp x‖ + ‖σ.ofLp x‖) ^ 2
          ≤ ∑ x : ι, 2 * (‖ρ.ofLp x‖ ^ 2 + ‖σ.ofLp x‖ ^ 2) := Finset.sum_le_sum fun x _ => hpt x
        _ = 2 * (∑ x : ι, ‖ρ.ofLp x‖ ^ 2 + ∑ x : ι, ‖σ.ofLp x‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 2 * (‖ρ‖ ^ 2 + ‖σ‖ ^ 2) := by rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        _ = 4 := by rw [hρ, hσ]; norm_num
    rw [h1] at hcs
    have hsq_final : (∑ x : ι, |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2|) ^ 2 ≤ (2 * ‖ρ - σ‖) ^ 2 := by
      calc (∑ x : ι, |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2|) ^ 2
          ≤ ‖ρ - σ‖ ^ 2 * 4 := hcs.trans (mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _))
        _ = (2 * ‖ρ - σ‖) ^ 2 := by ring
    have hnn1 : 0 ≤ ∑ x : ι, |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn2 : 0 ≤ 2 * ‖ρ - σ‖ := by positivity
    nlinarith
  linarith [norm_nonneg (ρ - σ)]

theorem tvd_measure_le_two_mul_norm_sub {ι : Type*} [Fintype ι]
    (ρ σ : EuclideanSpace ℂ ι) (hρ : ‖ρ‖ = 1) (hσ : ‖σ‖ = 1) :
    tvd (Cslib.Quantum.measure ρ hρ) (Cslib.Quantum.measure σ hσ) ≤ 2 * ‖ρ - σ‖ := by
  rw [tvd_eq_half_sum]
  have h := fact_l2_distance_trace_distance_bound ρ σ hρ hσ
  have heq :
      ∑ x : ι, |(Cslib.Quantum.measure ρ hρ x).toReal - (Cslib.Quantum.measure σ hσ x).toReal| =
      ∑ x : ι, |‖ρ.ofLp x‖ ^ 2 - ‖σ.ofLp x‖ ^ 2| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Cslib.Quantum.measure_apply]
  rw [heq]
  linarith

/-! ### `exp(i θ X)`, `A_θ`, `A_{m, θ}`, and Gram-Schmidt unitary `U_{m, θ}` -/

/-- Single-qubit X-rotation `exp(i θ X) = cos(θ) I + i sin(θ) X`. -/
@[expose] noncomputable def expPauliX (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun y x => if y = x then Complex.cos θ else Complex.I * Complex.sin θ

theorem expPauliX_apply (θ : ℝ) (y x : Bool) :
    expPauliX θ y x = if y = x then Complex.cos θ else Complex.I * Complex.sin θ := rfl

theorem expPauliX_zero : expPauliX 0 = 1 := by
  ext y x; cases y <;> cases x <;> simp [expPauliX]

theorem expPauliX_add (θ₁ θ₂ : ℝ) : expPauliX θ₁ * expPauliX θ₂ = expPauliX (θ₁ + θ₂) := by
  ext y x
  cases y <;> cases x <;>
    simp [expPauliX, Matrix.mul_apply, Complex.cos_add, Complex.sin_add] <;>
    ring_nf <;> simp [Complex.I_sq]; ring

theorem expPauliX_conjTranspose (θ : ℝ) : (expPauliX θ)ᴴ = expPauliX (-θ) := by
  ext y x
  cases y <;> cases x <;>
    simp [expPauliX, Matrix.conjTranspose_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.conj_ofReal]

theorem expPauliX_mem_unitaryGroup (θ : ℝ) : expPauliX θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change (expPauliX θ) * (expPauliX θ)ᴴ = 1
  rw [expPauliX_conjTranspose, expPauliX_add, add_neg_cancel, expPauliX_zero]

/-- Single-qubit `exp(i θ X)` as a `Cslib.Quantum.Gate 1`. -/
@[expose] noncomputable def expPauliXGate (θ : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨(expPauliX θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (expPauliX_mem_unitaryGroup θ)⟩

theorem expPauliXGate_coe (θ : ℝ) :
    (expPauliXGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (expPauliX θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) := rfl

/-- Single-qubit non-unitary operator `A_θ = |0⟩⟨0| + exp(-i θ X) |1⟩⟨1|`. -/
@[expose] noncomputable def nuRot (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun y x => expPauliX (if x then -θ else 0) y x

theorem nuRot_apply (θ : ℝ) (y x : Bool) :
    nuRot θ y x = expPauliX (if x then -θ else 0) y x := rfl

/-- Cyclic predecessor index `j - 1 mod m` on `Fin m`. -/
@[expose] def prevFin {m : ℕ} (j : Fin m) : Fin m :=
  ⟨(j.1 + m - 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := j.isLt; omega))⟩

theorem prevFin_val {m : ℕ} (j : Fin m) : (prevFin j).1 = (j.1 + m - 1) % m := rfl

/-- Multi-qubit non-unitary operator `A_{m, θ}` acting on `|x_1 … x_m⟩` by applying
`exp(-i θ x_{j-1} X)` to wire `j` (indices mod `m`). -/
@[expose] noncomputable def multiNuRot (m : ℕ) (θ : ℝ) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun y x => ∏ j : Fin m, expPauliX (if x (prevFin j) then -θ else 0) (y j) (x j)

theorem multiNuRot_apply (m : ℕ) (θ : ℝ) (y x : Fin m → Bool) :
    multiNuRot m θ y x =
      ∏ j : Fin m, expPauliX (if x (prevFin j) then -θ else 0) (y j) (x j) := rfl

/-- Bitwise complement of an `m`-bit string. -/
@[expose] def bitCompl {m : ℕ} (x : Fin m → Bool) : Fin m → Bool :=
  fun j => !x j

theorem bitCompl_involutive (m : ℕ) : Function.Involutive (bitCompl (m := m)) := by
  intro x; funext j; simp [bitCompl]

theorem multiNuRot_gram_apply (m : ℕ) (θ : ℝ) (y x : Fin m → Bool) :
    ((multiNuRot m θ)ᴴ * multiNuRot m θ) y x =
      ∏ j : Fin m, expPauliX ((if y (prevFin j) then θ else 0) +
        (if x (prevFin j) then -θ else 0)) (y j) (x j) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ z : Fin m → Bool,
      (multiNuRot m θ)ᴴ y z * multiNuRot m θ z x =
      ∏ j : Fin m, ((expPauliX (if y (prevFin j) then θ else 0)) (y j) (z j) *
        (expPauliX (if x (prevFin j) then -θ else 0)) (z j) (x j)) := by
    intro z
    simp only [Matrix.conjTranspose_apply, multiNuRot, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    have hconj := congrFun
      (congrFun (expPauliX_conjTranspose (if y (prevFin j) then -θ else 0)) (y j)) (z j)
    simp only [Matrix.conjTranspose_apply] at hconj
    rw [hconj]
    have hang : -(if y (prevFin j) then -θ else 0) = if y (prevFin j) then θ else 0 := by
      cases y (prevFin j) <;> simp
    rw [hang]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin m) (b : Bool) =>
    (expPauliX (if y (prevFin j) then θ else 0)) (y j) b *
    (expPauliX (if x (prevFin j) then -θ else 0)) b (x j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hmul := congrFun (congrFun (expPauliX_add (if y (prevFin j) then θ else 0)
    (if x (prevFin j) then -θ else 0)) (y j)) (x j)
  rw [Matrix.mul_apply] at hmul
  exact hmul

/-- Lemma 5.10 (`lem:multiNUrot_inner_products`): inner products of the columns of `A_{m, θ}`:
1. `⟨x | A_{m,θ}† A_{m,θ} | x⟩ = 1`;
2. `⟨x̄ | A_{m,θ}† A_{m,θ} | x⟩ = i^{m + 2|x|} sin^m(θ)`;
3. `⟨y | A_{m,θ}† A_{m,θ} | x⟩ = 0` for `y ∉ {x, x̄}`. -/
theorem lem_multiNUrot_inner_products {m : ℕ} (hm : 0 < m) (θ : ℝ) (x : Fin m → Bool) :
    ((multiNuRot m θ)ᴴ * multiNuRot m θ) x x = 1 ∧
    ((multiNuRot m θ)ᴴ * multiNuRot m θ) (bitCompl x) x =
      Complex.I ^ (m + 2 * hammingWeight x) * (Complex.sin θ) ^ m ∧
    ∀ y : Fin m → Bool, y ≠ x → y ≠ bitCompl x →
      ((multiNuRot m θ)ᴴ * multiNuRot m θ) y x = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: diagonal is 1
    rw [multiNuRot_gram_apply]
    refine Finset.prod_eq_one fun j _ => ?_
    cases x (prevFin j) <;> simp [expPauliX]
  · -- Part 2: bitwise complement inner product
    rw [multiNuRot_gram_apply]
    have hfac : ∀ j : Fin m,
        expPauliX ((if bitCompl x (prevFin j) then θ else 0) +
          (if x (prevFin j) then -θ else 0)) (bitCompl x j) (x j) =
        Complex.I * (-1 : ℂ) ^ (x (prevFin j)).toNat * Complex.sin θ := by
      intro j
      cases hx : x (prevFin j)
      · simp [bitCompl, hx, expPauliX]
      · simp [bitCompl, hx, expPauliX]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprev_bij : Function.Bijective (prevFin (m := m)) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro a b hab
      have hval : (a.1 + m - 1) % m = (b.1 + m - 1) % m := congrArg Fin.val hab
      apply Fin.ext
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · omega
      · have h1 : (a.1 + m - 1) % m = m - 1 := by
          rw [ha, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (b.1 + m - 1) % m = b.1 - 1 := by
          rw [show b.1 + m - 1 = (b.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (a.1 + m - 1) % m = a.1 - 1 := by
          rw [show a.1 + m - 1 = (a.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.1 + m - 1) % m = m - 1 := by
          rw [hb, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (a.1 + m - 1) % m = a.1 - 1 := by
          rw [show a.1 + m - 1 = (a.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.1 + m - 1) % m = b.1 - 1 := by
          rw [show b.1 + m - 1 = (b.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
    have hprod_sign : ∏ j : Fin m, (-1 : ℂ) ^ (x (prevFin j)).toNat =
        Complex.I ^ (2 * hammingWeight x) := by
      let eP : Fin m ≃ Fin m := Equiv.ofBijective prevFin hprev_bij
      have hcomp : ∏ j : Fin m, (-1 : ℂ) ^ (x (prevFin j)).toNat =
          ∏ j : Fin m, (-1 : ℂ) ^ (x j).toNat :=
        Equiv.prod_comp eP (fun j => (-1 : ℂ) ^ (x j).toNat)
      rw [hcomp, Finset.prod_pow_eq_pow_sum, pow_mul, Complex.I_sq]
      rfl
    rw [hprod_sign, ← pow_add]
  · -- Part 3: orthogonality for y ∉ {x, x̄}
    intro y hyx hyc
    rw [multiNuRot_gram_apply]
    -- Find k : Fin m with x (prevFin k) = y (prevFin k) and y k ≠ x k
    have hex : ∃ k : Fin m, y (prevFin k) = x (prevFin k) ∧ y k ≠ x k := by
      by_contra hno
      push Not at hno
      -- Either y j = x j for all j, or y j ≠ x j for all j
      have hne_all : ∀ j : Fin m, y j ≠ x j := by
        by_contra hsome
        push Not at hsome
        obtain ⟨j₀, hj₀⟩ := hsome
        -- By induction on steps d, y (j₀ + d mod m) = x (j₀ + d mod m)
        have hstep : ∀ d : ℕ,
            y ⟨(j₀.1 + d) % m, Nat.mod_lt _ hm⟩ = x ⟨(j₀.1 + d) % m, Nat.mod_lt _ hm⟩ := by
          intro d
          induction d with
          | zero =>
            simpa [Nat.mod_eq_of_lt j₀.2] using hj₀
          | succ d ih =>
            let k : Fin m := ⟨(j₀.1 + (d + 1)) % m, Nat.mod_lt _ hm⟩
            have hprev_k : prevFin k = ⟨(j₀.1 + d) % m, Nat.mod_lt _ hm⟩ := by
              apply Fin.ext
              simp only [prevFin, k]
              have h1 : ((j₀.1 + (d + 1)) % m + m - 1) % m = (j₀.1 + d) % m := by
                have hpos : (j₀.1 + (d + 1)) % m + m ≥ 1 := by omega
                have hmod : ((j₀.1 + (d + 1)) % m + m - 1) % m =
                    ((j₀.1 + (d + 1)) + m - 1) % m := by
                  have := Nat.div_add_mod (j₀.1 + (d + 1)) m
                  have : (j₀.1 + (d + 1)) + m - 1 =
                      ((j₀.1 + (d + 1)) % m + m - 1) + m * ((j₀.1 + (d + 1)) / m) := by omega
                  rw [this, Nat.add_mul_mod_self_left]
                rw [hmod, show j₀.1 + (d + 1) + m - 1 = (j₀.1 + d) + m by omega, Nat.add_mod_right]
              exact h1
            exact hno k (hprev_k ▸ ih)
        apply hyx
        funext j
        have hd : ∃ d : ℕ, (j₀.1 + d) % m = j.1 :=
          ⟨(j.1 + m - j₀.1) % m, by
            rw [Nat.add_mod_mod, show j₀.1 + (j.1 + m - j₀.1) = j.1 + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.2]⟩
        obtain ⟨d, hd⟩ := hd
        have := hstep d
        simpa [Fin.ext_iff, hd] using this
      apply hyc
      funext j
      have hj := hne_all j
      cases h1 : y j <;> cases h2 : x j <;> simp_all [bitCompl]
    obtain ⟨k, hk1, hk2⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [hk1]
    cases x (prevFin k) <;> simp [expPauliX, hk2]

/-- Explicit Gram-Schmidt unitary matrix `U_{m, θ}` (Lemma 5.11 & Appendix A), using the half-set
`B^m = {x | x 0 = false}`. -/
@[expose] noncomputable def uRotMatrix (m : ℕ) (hm : 0 < m) (θ : ℝ) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  let C : ℝ := Real.sqrt (1 - Real.sin θ ^ (2 * m))
  fun y x =>
    if x ⟨0, hm⟩ = false then
      multiNuRot m θ y x
    else
      ((C⁻¹ : ℝ) : ℂ) * (multiNuRot m θ y x -
        ((multiNuRot m θ)ᴴ * multiNuRot m θ) (bitCompl x) x * multiNuRot m θ y (bitCompl x))

/-- `uRotMatrix m hm θ` is unitary whenever `|sin θ| < 1`. -/
theorem uRotMatrix_mem_unitaryGroup {m : ℕ} (hm : 0 < m) {θ : ℝ} (hθ : |Real.sin θ| < 1) :
    uRotMatrix m hm θ ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (uRotMatrix m hm θ)ᴴ * uRotMatrix m hm θ = 1
  set A := multiNuRot m θ
  set s : ℝ := Real.sin θ ^ (2 * m)
  have hs_lt : s < 1 := by
    have habs : |Real.sin θ| ^ (2 * m) < 1 := pow_lt_one₀ (abs_nonneg _) hθ (by omega)
    have heq : s = |Real.sin θ| ^ (2 * m) := by
      simp only [s, pow_mul, sq_abs]
    linarith
  have hs_nn : 0 ≤ s := by
    have : s = (Real.sin θ ^ 2) ^ m := by simp only [s, pow_mul]
    rw [this]; positivity
  set C : ℝ := Real.sqrt (1 - s)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by linarith)
  have hC_sq : C ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hr_norm_sq : ∀ x : Fin m → Bool,
      star ((Aᴴ * A) (bitCompl x) x) * (Aᴴ * A) (bitCompl x) x = (s : ℂ) := by
    intro x
    have h2 := (lem_multiNUrot_inner_products hm θ x).2.1
    rw [h2]
    have hI : star (Complex.I ^ (m + 2 * hammingWeight x)) *
        Complex.I ^ (m + 2 * hammingWeight x) = 1 := by
      rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
      norm_num
    have hmul : star (Complex.I ^ (m + 2 * hammingWeight x) * (Complex.sin θ : ℂ) ^ m) *
        (Complex.I ^ (m + 2 * hammingWeight x) * (Complex.sin θ : ℂ) ^ m) =
        (star (Complex.I ^ (m + 2 * hammingWeight x)) * Complex.I ^ (m + 2 * hammingWeight x)) *
        ((Real.sin θ : ℂ) ^ (2 * m)) := by
      simp only [star_mul', star_pow, Complex.star_def, ← Complex.ofReal_sin, Complex.conj_ofReal]
      rw [two_mul, pow_add]
      ring
    rw [hmul, hI, one_mul]
    simp [s]
  have hcol_inner : ∀ y x : Fin m → Bool,
      ∑ z : Fin m → Bool, star (A z y) * A z x = (Aᴴ * A) y x := by
    intro y x; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hgram_symm : ∀ y x : Fin m → Bool, star ((Aᴴ * A) y x) = (Aᴴ * A) x y := by
    intro y x
    have h := congrFun (congrFun (Matrix.conjTranspose_mul Aᴴ A) x) y
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply] at h
    exact h
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner_eq : ∑ z : Fin m → Bool, (uRotMatrix m hm θ)ᴴ y z * uRotMatrix m hm θ z x =
      ∑ z : Fin m → Bool, star (uRotMatrix m hm θ z y) * uRotMatrix m hm θ z x := by
    refine Finset.sum_congr rfl fun z _ => rfl
  rw [hinner_eq]
  by_cases hy : y ⟨0, hm⟩ = false <;> by_cases hx : x ⟨0, hm⟩ = false
  · -- Both in B^m
    have hsum : ∑ z : Fin m → Bool, star (uRotMatrix m hm θ z y) * uRotMatrix m hm θ z x =
        (Aᴴ * A) y x := by
      simp only [uRotMatrix, hy, hx, ↓reduceIte, A, hcol_inner]
    rw [hsum]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte]; exact (lem_multiNUrot_inner_products hm θ y).1
    · have hyc : y ≠ bitCompl x := by
        intro h; have := congrFun h ⟨0, hm⟩; simp [bitCompl, hy, hx] at this
      simp only [hyx, ↓reduceIte]
      exact (lem_multiNUrot_inner_products hm θ x).2.2 y hyx hyc
  · -- y in B^m, x not in B^m
    have hne : y ≠ x := fun h => hx (h ▸ hy)
    simp only [hne, ↓reduceIte]
    simp only [uRotMatrix, hy, hx, ↓reduceIte, Bool.true_eq_false]
    have hlin : ∑ z : Fin m → Bool, star (A z y) *
          (((C⁻¹ : ℝ) : ℂ) * (A z x - (Aᴴ * A) (bitCompl x) x * A z (bitCompl x))) =
        ((C⁻¹ : ℝ) : ℂ) * ((Aᴴ * A) y x - (Aᴴ * A) (bitCompl x) x * (Aᴴ * A) y (bitCompl x)) := by
      simp_rw [← mul_assoc, mul_comm (star (A _ y)) ((C⁻¹ : ℝ) : ℂ), mul_assoc, ← Finset.mul_sum,
        mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
        mul_comm (star (A _ y)) ((Aᴴ * A) (bitCompl x) x), mul_assoc, ← Finset.mul_sum, hcol_inner]
      ring
    rw [hlin]
    by_cases hyc : y = bitCompl x
    · subst hyc
      rw [(lem_multiNUrot_inner_products hm θ (bitCompl x)).1, mul_one, sub_self, mul_zero]
    · have h1 := (lem_multiNUrot_inner_products hm θ x).2.2 y hne hyc
      have h2 := (lem_multiNUrot_inner_products hm θ (bitCompl x)).2.2 y hyc
        (by rw [bitCompl_involutive]; exact hne)
      rw [h1, h2]; ring
  · -- y not in B^m, x in B^m
    have hne : y ≠ x := fun h => hy (h ▸ hx)
    simp only [hne, ↓reduceIte]
    simp only [uRotMatrix, hy, hx, ↓reduceIte, Bool.true_eq_false]
    have hlin : ∑ z : Fin m → Bool,
          star (((C⁻¹ : ℝ) : ℂ) * (A z y - (Aᴴ * A) (bitCompl y) y * A z (bitCompl y))) * A z x =
        ((C⁻¹ : ℝ) : ℂ) *
          ((Aᴴ * A) y x - star ((Aᴴ * A) (bitCompl y) y) * (Aᴴ * A) (bitCompl y) x) := by
      simp_rw [star_mul', star_sub, star_mul', Complex.star_def, Complex.conj_ofReal,
        mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
        ← Complex.star_def, hcol_inner]
    rw [hlin]
    by_cases hyc : bitCompl y = x
    · subst hyc
      rw [(lem_multiNUrot_inner_products hm θ (bitCompl y)).1, mul_one, hgram_symm, sub_self,
        mul_zero]
    · have hyc' : y ≠ bitCompl x := fun h => hyc (by rw [h, bitCompl_involutive])
      have h1 := (lem_multiNUrot_inner_products hm θ x).2.2 y hne hyc'
      have h2 := (lem_multiNUrot_inner_products hm θ x).2.2 (bitCompl y) hyc
        (fun h => hne ((bitCompl_involutive m).injective h))
      rw [h1, h2]; ring
  · -- Both not in B^m
    simp only [uRotMatrix, hy, hx, ↓reduceIte, Bool.true_eq_false]
    have hlin : ∑ z : Fin m → Bool,
          star (((C⁻¹ : ℝ) : ℂ) * (A z y - (Aᴴ * A) (bitCompl y) y * A z (bitCompl y))) *
          (((C⁻¹ : ℝ) : ℂ) * (A z x - (Aᴴ * A) (bitCompl x) x * A z (bitCompl x))) =
        ((C⁻¹ : ℝ) : ℂ) * ((C⁻¹ : ℝ) : ℂ) *
          ((Aᴴ * A) y x - (Aᴴ * A) (bitCompl x) x * (Aᴴ * A) y (bitCompl x) -
           star ((Aᴴ * A) (bitCompl y) y) * (Aᴴ * A) (bitCompl y) x +
           star ((Aᴴ * A) (bitCompl y) y) * (Aᴴ * A) (bitCompl x) x *
             (Aᴴ * A) (bitCompl y) (bitCompl x)) := by
      have hterm : ∀ z : Fin m → Bool,
          star (((C⁻¹ : ℝ) : ℂ) * (A z y - (Aᴴ * A) (bitCompl y) y * A z (bitCompl y))) *
          (((C⁻¹ : ℝ) : ℂ) * (A z x - (Aᴴ * A) (bitCompl x) x * A z (bitCompl x))) =
          ((C⁻¹ : ℝ) : ℂ) * ((C⁻¹ : ℝ) : ℂ) *
            (star (A z y) * A z x - (Aᴴ * A) (bitCompl x) x * (star (A z y) * A z (bitCompl x)) -
             star ((Aᴴ * A) (bitCompl y) y) * (star (A z (bitCompl y)) * A z x) +
             star ((Aᴴ * A) (bitCompl y) y) * (Aᴴ * A) (bitCompl x) x *
               (star (A z (bitCompl y)) * A z (bitCompl x))) := by
        intro z
        simp only [star_mul', star_sub, Complex.star_def, Complex.conj_ofReal]
        ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hcol_inner]
    rw [hlin]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      rw [(lem_multiNUrot_inner_products hm θ y).1,
        (lem_multiNUrot_inner_products hm θ (bitCompl y)).1, ← hgram_symm (bitCompl y) y]
      have hnorm := hr_norm_sq y
      have hsimp : (1 : ℂ) - (Aᴴ * A) (bitCompl y) y * star ((Aᴴ * A) (bitCompl y) y) -
          star ((Aᴴ * A) (bitCompl y) y) * (Aᴴ * A) (bitCompl y) y +
          star ((Aᴴ * A) (bitCompl y) y) * (Aᴴ * A) (bitCompl y) y * 1 =
          1 - (s : ℂ) := by
        linear_combination -hnorm
      rw [hsimp]
      have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hC_pos)
      have hC2 : (C : ℂ) * (C : ℂ) = 1 - (s : ℂ) := by
        have : ((C ^ 2 : ℝ) : ℂ) = ((1 - s : ℝ) : ℂ) := congrArg Complex.ofReal hC_sq
        simpa [sq] using this
      rw [← hC2]
      push_cast
      field_simp [hC_ne]
    · simp only [hyx, ↓reduceIte]
      have hyc : y ≠ bitCompl x := by
        intro h; have := congrFun h ⟨0, hm⟩; simp [bitCompl, hy, hx] at this
      have hybc : bitCompl y ≠ x := fun h => hyc (by rw [← h, bitCompl_involutive])
      have hcc : bitCompl y ≠ bitCompl x := fun h => hyx ((bitCompl_involutive m).injective h)
      have h1 := (lem_multiNUrot_inner_products hm θ x).2.2 y hyx hyc
      have h2 := (lem_multiNUrot_inner_products hm θ (bitCompl x)).2.2 y hyc
        (by rw [bitCompl_involutive]; exact hyx)
      have h3 := (lem_multiNUrot_inner_products hm θ x).2.2 (bitCompl y) hybc hcc
      have h4 := (lem_multiNUrot_inner_products hm θ (bitCompl x)).2.2 (bitCompl y) hcc
        (by rw [bitCompl_involutive]; exact hybc)
      rw [h1, h2, h3, h4]; ring

/-- The explicit Gram-Schmidt unitary `U_{m, θ}` packaged as a `Cslib.Quantum.Gate m`. -/
@[expose] noncomputable def uRotGate (m : ℕ) (hm : 0 < m) (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    Cslib.Quantum.Gate m :=
  ⟨uRotMatrix m hm θ, uRotMatrix_mem_unitaryGroup hm hθ⟩

theorem uRotGate_coe (m : ℕ) (hm : 0 < m) (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    (uRotGate m hm θ hθ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) = uRotMatrix m hm θ := rfl

/-- Lemma 5.11 (`lem:Frobenius_Urot_NUrot_bound`):
`‖A_{m, θ} - U_{m, θ}‖_F ≤ 2^{m / 2} |sin θ|^m ≤ 2^{m / 2} |θ|^m` (hence `O(θ^m)` as `θ → 0`). -/
theorem lem_frobenius_Urot_NUrot_bound {m : ℕ} (hm : 0 < m) {θ : ℝ} (hθ : |Real.sin θ| < 1) :
    frobeniusNorm (multiNuRot m θ - (uRotGate m hm θ hθ : Matrix _ _ ℂ)) ≤
      Real.sqrt ((2 : ℝ) ^ m) * |Real.sin θ| ^ m ∧
    frobeniusNorm (multiNuRot m θ - (uRotGate m hm θ hθ : Matrix _ _ ℂ)) ≤
      Real.sqrt ((2 : ℝ) ^ m) * |θ| ^ m := by
  set A := multiNuRot m θ
  set U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ := uRotMatrix m hm θ
  set s : ℝ := Real.sin θ ^ (2 * m)
  have hs_lt : s < 1 := by
    have habs : |Real.sin θ| ^ (2 * m) < 1 := pow_lt_one₀ (abs_nonneg _) hθ (by omega)
    have heq : s = |Real.sin θ| ^ (2 * m) := by simp only [s, pow_mul, sq_abs]
    linarith
  have hs_nn : 0 ≤ s := by
    have : s = (Real.sin θ ^ 2) ^ m := by simp only [s, pow_mul]
    rw [this]; positivity
  set C : ℝ := Real.sqrt (1 - s)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by linarith)
  have hC_sq : C ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hC_le : C ≤ 1 := by
    have : C ^ 2 ≤ 1 := by linarith
    nlinarith
  have hU_unit := uRotMatrix_mem_unitaryGroup hm hθ
  -- Column norm squared of (A - U) at each x
  have hcol_sq : ∀ x : Fin m → Bool,
      ∑ y : Fin m → Bool, ‖A y x - U y x‖ ^ 2 = if x ⟨0, hm⟩ = false then 0 else 2 * (1 - C) := by
    intro x
    by_cases hx : x ⟨0, hm⟩ = false
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [U, uRotMatrix, hx, A]
    · have hxt : x ⟨0, hm⟩ = true := by cases h : x ⟨0, hm⟩ <;> simp_all
      simp only [hxt, Bool.true_eq_false, ↓reduceIte]
      -- Expand ‖A y x - U y x‖² = ‖A y x‖² + ‖U y x‖² - 2 Re(star(U y x) * A y x)
      have hpt : ∀ y : Fin m → Bool,
          ‖A y x - U y x‖ ^ 2 = ‖A y x‖ ^ 2 + ‖U y x‖ ^ 2 - 2 * (star (U y x) * A y x).re := by
        intro y
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsumA : ∑ y : Fin m → Bool, ‖A y x‖ ^ 2 = 1 := by
        have h1 := (lem_multiNUrot_inner_products hm θ x).1
        have hre := congrArg Complex.re h1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
          Complex.one_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hsumU : ∑ y : Fin m → Bool, ‖U y x‖ ^ 2 = 1 := by
        have h1 : (Uᴴ * U) x x = 1 := by
          have := Matrix.mem_unitaryGroup_iff'.mp hU_unit
          rw [Matrix.star_eq_conjTranspose] at this
          simpa using congrFun (congrFun this x) x
        have hre := congrArg Complex.re h1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
          Complex.one_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hcross : ∑ y : Fin m → Bool, (star (U y x) * A y x).re = C := by
        have hC_sum : ∑ y : Fin m → Bool, star (U y x) * A y x = (C : ℂ) := by
          have hterm : ∀ y : Fin m → Bool,
              star (U y x) * A y x = ((C⁻¹ : ℝ) : ℂ) *
                (star (A y x) * A y x - star ((Aᴴ * A) (bitCompl x) x) *
                  (star (A y (bitCompl x)) * A y x)) := by
            intro y
            simp only [U, uRotMatrix, hx, ↓reduceIte, Bool.true_eq_false, A, star_mul', star_sub,
              Complex.star_def, Complex.conj_ofReal]
            ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h1 : ∑ y : Fin m → Bool, star (A y x) * A y x = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
              (lem_multiNUrot_inner_products hm θ x).1
          have h2 : ∑ y : Fin m → Bool, star (A y (bitCompl x)) * A y x =
              (Aᴴ * A) (bitCompl x) x := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [h1, h2]
          have hnorm : star ((Aᴴ * A) (bitCompl x) x) * (Aᴴ * A) (bitCompl x) x = (s : ℂ) := by
            have h2' := (lem_multiNUrot_inner_products hm θ x).2.1
            rw [h2']
            have hI : star (Complex.I ^ (m + 2 * hammingWeight x)) *
                Complex.I ^ (m + 2 * hammingWeight x) = 1 := by
              rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
              norm_num
            have hmul : star (Complex.I ^ (m + 2 * hammingWeight x) * (Complex.sin θ : ℂ) ^ m) *
                (Complex.I ^ (m + 2 * hammingWeight x) * (Complex.sin θ : ℂ) ^ m) =
                (star (Complex.I ^ (m + 2 * hammingWeight x)) *
                  Complex.I ^ (m + 2 * hammingWeight x)) * ((Real.sin θ : ℂ) ^ (2 * m)) := by
              simp only [star_mul', star_pow, Complex.star_def, ← Complex.ofReal_sin,
                Complex.conj_ofReal]
              rw [two_mul, pow_add]; ring
            rw [hmul, hI, one_mul]; simp [s]
          rw [hnorm]
          have hC2 : (1 : ℂ) - (s : ℂ) = (C : ℂ) * (C : ℂ) := by
            have : ((C ^ 2 : ℝ) : ℂ) = ((1 - s : ℝ) : ℂ) := congrArg Complex.ofReal hC_sq
            simpa [sq] using this.symm
          rw [hC2]
          have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hC_pos)
          push_cast; field_simp [hC_ne]
        rw [← Complex.re_sum, hC_sum, Complex.ofReal_re]
      rw [hsumA, hsumU, hcross]; ring
  have hFsq : frobeniusNorm (A - U) ^ 2 ≤ (2 : ℝ) ^ m * |Real.sin θ| ^ (2 * m) := by
    rw [frobeniusNorm_sq, Finset.sum_comm]
    simp_rw [Matrix.sub_apply, hcol_sq]
    have hcard :
        (Finset.univ.filter fun x : Fin m → Bool => ¬ x ⟨0, hm⟩ = false).card = 2 ^ (m - 1) := by
      have hcard_eq : (Finset.univ.filter fun x : Fin m → Bool => ¬ x ⟨0, hm⟩ = false).card =
          Fintype.card ({j : Fin m // j ≠ ⟨0, hm⟩} → Bool) := by
        refine Finset.card_bij (fun x _ => fun j : {j : Fin m // j ≠ ⟨0, hm⟩} => x j.1)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ h2
          funext j
          by_cases hj : j = ⟨0, hm⟩
          · subst hj
            have h1' := (Finset.mem_filter.mp hx₁).2
            have h2' := (Finset.mem_filter.mp hx₂).2
            cases h1 : x₁ ⟨0, hm⟩ <;> cases h2 : x₂ ⟨0, hm⟩ <;> simp_all
          · exact congrFun h2 ⟨j, hj⟩
        · intro r _
          refine ⟨fun j => if hj : j = ⟨0, hm⟩ then true else r ⟨j, hj⟩, ?_, ?_⟩
          · simp
          · funext ⟨j, hj⟩; simp [hj]
      have hsub_card : Fintype.card {j : Fin m // j ≠ ⟨0, hm⟩} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      rw [hcard_eq, Fintype.card_fun, Fintype.card_bool, hsub_card]
    have hsum_eq : ∑ x : Fin m → Bool, (if x ⟨0, hm⟩ = false then (0 : ℝ) else 2 * (1 - C)) =
        (2 : ℝ) ^ m * (1 - C) := by
      have h1 : ∑ x : Fin m → Bool, (if x ⟨0, hm⟩ = false then (0 : ℝ) else 2 * (1 - C)) =
          ((Finset.univ.filter fun x : Fin m → Bool => ¬ x ⟨0, hm⟩ = false).card : ℝ) *
            (2 * (1 - C)) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      rw [h1, hcard]
      have hpow : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      push_cast
      calc (2 : ℝ) ^ (m - 1) * (2 * (1 - C)) = ((2 : ℝ) ^ (m - 1) * 2) * (1 - C) := by ring
        _ = (2 : ℝ) ^ m * (1 - C) := by rw [hpow]
    rw [hsum_eq]
    have h1C : 1 - C ≤ s := by
      have hmul : (1 - C) * (1 + C) = s := by linarith [hC_sq]
      nlinarith
    have hs_eq : s = |Real.sin θ| ^ (2 * m) := by simp only [s, pow_mul, sq_abs]
    rw [← hs_eq]
    exact mul_le_mul_of_nonneg_left h1C (by positivity)
  have h1 : frobeniusNorm (A - U) ≤ Real.sqrt ((2 : ℝ) ^ m) * |Real.sin θ| ^ m := by
    have hnn1 : 0 ≤ frobeniusNorm (A - U) := frobeniusNorm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt ((2 : ℝ) ^ m) * |Real.sin θ| ^ m := by positivity
    have hsq2 : (Real.sqrt ((2 : ℝ) ^ m) * |Real.sin θ| ^ m) ^ 2 =
        (2 : ℝ) ^ m * |Real.sin θ| ^ (2 * m) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2]
    nlinarith [hFsq, hsq2]
  have h2 : frobeniusNorm (A - U) ≤ Real.sqrt ((2 : ℝ) ^ m) * |θ| ^ m :=
    h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) m) (Real.sqrt_nonneg _))
  exact ⟨h1, h2⟩

end Papers.arxiv_2301_00995
