module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Evers, Markus Kontny, "A
   Generalized Representation of Fa\'a di Bruno's Formula Using Multivariate Bell Polynomials",
   arXiv:2312.10491, https://arxiv.org/abs/2312.10491. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_10491.Defs
import PaperLib.Optimization.HighOrder.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Matrix Derivatives, Iterated Differentials, and Non-Recurrence of Multivariate Bell Polynomials

This module formalizes Section 3 and Appendix A of Evers and Kontny (`arXiv:2312.10491v1`) under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

* `flatKronecker_mul_flatKronecker`, `colKroneckerPow_succ`: mixed-product and recursive power
  identities for flattened Kronecker products.
* `derivMatrix_apply_lex`, `differentiableAt_derivMatrix_apply`,
  `derivMatrix_mul_uniformShuffleMatrix`: coordinate bridge to `iteratedFDeriv`, smoothness
  propagation, and symmetry under `uniformShuffleMatrix`.
* `first_order_differential`, `second_order_differential`, `kth_order_differential`: iterated
  total differential representations up to order `k`.
* `matrixDeriv_mul`, `matrixDeriv_flatKronecker`, `matrixDeriv_flatKronecker_comm`,
  `matrixDeriv_iteratedLexKronecker`, `lexKroneckerDerivFactor_derivMatrix`, `matrixDeriv_comp`,
  `derivMatrix_one_comp`, `matrixDifferential_mul`, `matrixDifferential_flatKronecker`,
  `matrixDifferential_comp`: Magnus--Neudecker product, Kronecker-product, and chain rules for
  matrix derivatives and differentials.
* `mvPartialBellPoly_one_one`, `mvPartialBellPoly_two_one`, `mvPartialBellPoly_three_two`,
  `exists_mvPartialBellPoly_three_two_ne_naive_recurrence`: low-order multivariate partial Bell
  evaluations and failure of the un-symmetrized univariate recurrence on matrix derivatives.

## Source correspondence

* Section 3, Definition 2 and non-commutativity of the naive
  recurrence: `mvPartialBellPoly_one_one`,
  `mvPartialBellPoly_two_one`, `mvPartialBellPoly_three_two`,
  `exists_mvPartialBellPoly_three_two_ne_naive_recurrence`.
* Section 3 and Appendix A: `first_order_differential`, `second_order_differential`,
  `kth_order_differential`, `matrixDeriv_mul`, `matrixDeriv_flatKronecker`,
  `matrixDeriv_flatKronecker_comm`, `matrixDeriv_iteratedLexKronecker`, `matrixDeriv_comp`,
  `matrixDifferential_mul`, `matrixDifferential_flatKronecker`, `matrixDifferential_comp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10491

open scoped Kronecker Topology

/-! ### Linearity, Entrywise Differentials, and Kronecker Identities -/

private lemma euclidean_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ u : Fin d, v u • EuclideanSpace.single u (1 : ℝ) := by
  ext u; simp [Finset.sum_apply, Pi.single_apply]

private lemma finProdFinEquiv_zero_right {t : ℕ} (j : Fin t) :
    finProdFinEquiv (j, (0 : Fin 1)) = finCongr (mul_one t).symm j := by
  ext; simp [finProdFinEquiv_apply_val]

private lemma diffAt_finset_prod {ι : Type*} {n_x : ℕ} (S : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin n_x) → ℝ} {x : EuclideanSpace ℝ (Fin n_x)}
    (hg : ∀ a ∈ S, DifferentiableAt ℝ (g a) x) :
    DifferentiableAt ℝ (fun z ↦ ∏ a ∈ S, g a z) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp_rw [Finset.prod_insert ha]; exact (hg a (Finset.mem_insert_self a S)).fun_mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma fderiv_prod_finset {ι : Type*} [DecidableEq ι] {n_x : ℕ} (S : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin n_x) → ℝ} {x : EuclideanSpace ℝ (Fin n_x)}
    (hg : ∀ a ∈ S, DifferentiableAt ℝ (g a) x) :
    fderiv ℝ (fun z ↦ ∏ a ∈ S, g a z) x =
      ∑ a ∈ S, (∏ b ∈ S.erase a, g b x) • fderiv ℝ (g a) x := by
  induction S using Finset.induction_on with
  | empty => ext v; simp
  | @insert a S ha ih =>
    have hgS : ∀ b ∈ S, DifferentiableAt ℝ (g b) x :=
      fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.prod_insert ha]
    rw [fderiv_fun_mul (hg a (Finset.mem_insert_self a S)) (diffAt_finset_prod S hgS), ih hgS,
      Finset.sum_insert ha, Finset.erase_insert ha, add_comm, Finset.smul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun b hb ↦ by
      rw [smul_smul, Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hb ha).symm,
        Finset.prod_insert (by simp [ha])])

/-- Local congruence of `matrixDeriv` under entrywise `EventuallyEq` near `x`. -/
theorem matrixDeriv_congr_of_eventuallyEq {n_x s t : ℕ}
    {F G : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ} {x : EuclideanSpace ℝ (Fin n_x)}
    (hFG : ∀ i j, (fun z ↦ F z i j) =ᶠ[𝓝 x] (fun z ↦ G z i j)) :
    matrixDeriv F x = matrixDeriv G x := by
  ext i p; simp only [matrixDeriv_apply, (hFG i (finProdFinEquiv.symm p).1).fderiv_eq]

/-- The Magnus--Neudecker derivative of a constant matrix function is zero. -/
@[simp]
theorem matrixDeriv_const {n_x s t : ℕ} (C : Matrix (Fin s) (Fin t) ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) :
    matrixDeriv (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ C) x = 0 := by
  ext i p; simp [matrixDeriv_apply]

/-- Additivity of `matrixDeriv` for entrywise differentiable matrix-valued maps. -/
theorem matrixDeriv_add {n_x s t : ℕ}
    {F G : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ} {x : EuclideanSpace ℝ (Fin n_x)}
    (hF : ∀ i j, DifferentiableAt ℝ (fun z ↦ F z i j) x)
    (hG : ∀ i j, DifferentiableAt ℝ (fun z ↦ G z i j) x) :
    matrixDeriv (fun z ↦ F z + G z) x = matrixDeriv F x + matrixDeriv G x := by
  ext i p; let j := (finProdFinEquiv.symm p).1
  have hadd : (fun z ↦ (F z + G z) i j) = (fun z ↦ F z i j) + (fun z ↦ G z i j) := rfl
  rw [Matrix.add_apply, matrixDeriv_apply, matrixDeriv_apply, matrixDeriv_apply]
  exact DFunLike.congr_fun (hadd ▸ fderiv_add (hF i j) (hG i j)) _

/-- Scalar homogeneity of `matrixDeriv`. -/
@[simp]
theorem matrixDeriv_smul {n_x s t : ℕ} (c : ℝ)
    (F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ) (x : EuclideanSpace ℝ (Fin n_x)) :
    matrixDeriv (fun z ↦ c • F z) x = c • matrixDeriv F x := by
  ext i p; let j := (finProdFinEquiv.symm p).1
  have hsmul : (fun z ↦ (c • F z) i j) = c • (fun z ↦ F z i j) := rfl
  have hf := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun z ↦ F z i j) c) x
  rw [Matrix.smul_apply, matrixDeriv_apply, matrixDeriv_apply]
  exact DFunLike.congr_fun (hsmul ▸ hf) _

/-- Finite-sum linearity of `matrixDeriv` for entrywise differentiable summands. -/
theorem matrixDeriv_sum {ι : Type*} {n_x s t : ℕ} (S : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)}
    (hF : ∀ a ∈ S, ∀ i j, DifferentiableAt ℝ (fun z ↦ F a z i j) x) :
    matrixDeriv (fun z ↦ ∑ a ∈ S, F a z) x = ∑ a ∈ S, matrixDeriv (F a) x := by
  ext i p; let j := (finProdFinEquiv.symm p).1
  have hsum : (fun z ↦ (∑ a ∈ S, F a z) i j) = fun z ↦ ∑ a ∈ S, F a z i j :=
    funext fun z ↦ Matrix.sum_apply i j S (F · z)
  rw [Matrix.sum_apply, matrixDeriv_apply, hsum, fderiv_fun_sum fun a ha ↦ hF a ha i j,
    FunLike.coe_sum, Finset.sum_apply]; rfl

/-- Compatibility of `matrixDeriv` with `submatrix` along row map `e₁` and `finCongr` columns. -/
theorem matrixDeriv_submatrix_finCongr {n_x s s' t t' : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ)
    (e₁ : Fin s' → Fin s) (ht : t' = t) (x : EuclideanSpace ℝ (Fin n_x)) :
    matrixDeriv (fun z ↦ (F z).submatrix e₁ (finCongr ht)) x =
      (matrixDeriv F x).submatrix e₁ (finCongr (by rw [ht])) := by
  ext i p; obtain ⟨⟨j, u⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [matrixDeriv_finProdFinEquiv, Matrix.submatrix_apply,
    show finCongr (by rw [ht]) (finProdFinEquiv (j, u)) = finProdFinEquiv (finCongr ht j, u) by
      ext; simp [finProdFinEquiv_apply_val], matrixDeriv_finProdFinEquiv]; rfl

/-- Entrywise characterization of `matrixDifferential`: `(dF(x)(dx))_{i,j} = DF_{i,j}(x)(dx)`. -/
@[simp]
theorem matrixDifferential_apply {n_x s t : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ)
    (x dx : EuclideanSpace ℝ (Fin n_x)) (i : Fin s) (j : Fin t) :
    matrixDifferential F x dx i j = fderiv ℝ (fun z ↦ F z i j) x dx := by
  have hsum : matrixDifferential F x dx i j =
      ∑ u : Fin n_x, matrixDeriv F x i (finProdFinEquiv (j, u)) * dx u := by
    rw [matrixDifferential_def, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [← finProdFinEquiv_zero_right j, flatKronecker_finProdFinEquiv, Matrix.one_apply,
      vecToCol_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j]; simp
  rw [hsum]; conv_rhs => rw [euclidean_eq_sum_single dx]
  rw [map_sum]; exact Finset.sum_congr rfl fun u _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm, matrixDeriv_finProdFinEquiv]

/-- Local congruence of `matrixDifferential` under entrywise `EventuallyEq` near `x`. -/
theorem matrixDifferential_congr_of_eventuallyEq {n_x s t : ℕ}
    {F G : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ} {x : EuclideanSpace ℝ (Fin n_x)}
    (dx : EuclideanSpace ℝ (Fin n_x)) (hFG : ∀ i j, (fun z ↦ F z i j) =ᶠ[𝓝 x] (fun z ↦ G z i j)) :
    matrixDifferential F x dx = matrixDifferential G x dx := by
  ext i j; simp only [matrixDifferential_apply, (hFG i j).fderiv_eq]

/-- The matrix differential of a constant matrix function is zero. -/
@[simp]
theorem matrixDifferential_const {n_x s t : ℕ} (C : Matrix (Fin s) (Fin t) ℝ)
    (x dx : EuclideanSpace ℝ (Fin n_x)) :
    matrixDifferential (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ C) x dx = 0 := by ext i j; simp

/-- Additivity of `matrixDifferential` for entrywise differentiable matrix-valued maps. -/
theorem matrixDifferential_add {n_x s t : ℕ}
    {F G : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ} {x : EuclideanSpace ℝ (Fin n_x)}
    (dx : EuclideanSpace ℝ (Fin n_x)) (hF : ∀ i j, DifferentiableAt ℝ (fun z ↦ F z i j) x)
    (hG : ∀ i j, DifferentiableAt ℝ (fun z ↦ G z i j) x) :
    matrixDifferential (fun z ↦ F z + G z) x dx =
      matrixDifferential F x dx + matrixDifferential G x dx := by
  rw [matrixDifferential_def, matrixDifferential_def, matrixDifferential_def,
    matrixDeriv_add hF hG, Matrix.add_mul]; rfl

/-- Scalar homogeneity of `matrixDifferential`. -/
@[simp]
theorem matrixDifferential_smul {n_x s t : ℕ} (c : ℝ)
    (F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ)
    (x dx : EuclideanSpace ℝ (Fin n_x)) :
    matrixDifferential (fun z ↦ c • F z) x dx = c • matrixDifferential F x dx := by
  rw [matrixDifferential_def, matrixDifferential_def, matrixDeriv_smul, Matrix.smul_mul]; rfl

/-- Finite-sum linearity of `matrixDifferential` for entrywise differentiable summands. -/
theorem matrixDifferential_sum {ι : Type*} {n_x s t : ℕ} (S : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ}
    {x dx : EuclideanSpace ℝ (Fin n_x)}
    (hF : ∀ a ∈ S, ∀ i j, DifferentiableAt ℝ (fun z ↦ F a z i j) x) :
    matrixDifferential (fun z ↦ ∑ a ∈ S, F a z) x dx =
      ∑ a ∈ S, matrixDifferential (F a) x dx := by
  ext i j
  have hsum : (fun z ↦ (∑ a ∈ S, F a z) i j) = fun z ↦ ∑ a ∈ S, F a z i j :=
    funext fun z ↦ Matrix.sum_apply i j S (F · z)
  rw [matrixDifferential_apply, hsum, fderiv_fun_sum fun a ha ↦ hF a ha i j,
    FunLike.coe_sum, Finset.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ (matrixDifferential_apply (F a) x dx i j).symm

/-- Mixed-product property `(A₁ ⊗ B₁)(A₂ ⊗ B₂) = (A₁ A₂) ⊗ (B₁ B₂)` for `flatKronecker`. -/
theorem flatKronecker_mul_flatKronecker {r₁ m₁ c₁ r₂ m₂ c₂ : ℕ}
    (A₁ : Matrix (Fin r₁) (Fin m₁) ℝ) (B₁ : Matrix (Fin r₂) (Fin m₂) ℝ)
    (A₂ : Matrix (Fin m₁) (Fin c₁) ℝ) (B₂ : Matrix (Fin m₂) (Fin c₂) ℝ) :
    flatKronecker A₁ B₁ * flatKronecker A₂ B₂ = flatKronecker (A₁ * A₂) (B₁ * B₂) := by
  rw [flatKronecker_def, flatKronecker_def, flatKronecker_def,
    Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _]
  exact congrArg (fun M ↦ M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
    (Matrix.mul_kronecker_mul A₁ A₂ B₁ B₂).symm

/-- The flattened Kronecker product of two identity matrices is the identity matrix. -/
@[simp]
theorem flatKronecker_one_one (r c : ℕ) :
    flatKronecker (1 : Matrix (Fin r) (Fin r) ℝ) (1 : Matrix (Fin c) (Fin c) ℝ) = 1 := by
  rw [flatKronecker_def]
  change ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ (1 : Matrix (Fin c) (Fin c) ℝ)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm = 1
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private lemma colKroneckerPow_apply_lex {d n : ℕ} (X : Matrix (Fin d) (Fin 1) ℝ)
    (idx : Fin n → Fin d) (z : Fin 1) :
    colKroneckerPow n X
      (finCongr (Fin.prod_const n d) (Matrix.lexMultiIndexEquiv (fun _ : Fin n ↦ d) idx)) z =
      ∏ s : Fin n, X (idx s) 0 := by
  rw [colKroneckerPow_def, kroneckerPow_def, Matrix.submatrix_apply, Matrix.submatrix_apply,
    id_eq, show finCongr (Fin.prod_const n d).symm (finCongr (Fin.prod_const n d)
      (Matrix.lexMultiIndexEquiv _ idx)) = Matrix.lexMultiIndexEquiv _ idx by ext; simp,
    show finCongr (Fin.prod_const n 1).symm (finCongr (one_pow n).symm z) =
      Matrix.lexMultiIndexEquiv (fun _ : Fin n ↦ 1) (fun _ ↦ 0) by
      ext; have := z.isLt; simp [Matrix.lexMultiIndexEquiv_val],
    Matrix.iteratedLexKronecker_apply_lex]

/-- Zeroth Kronecker column power `X^{\otimes 0} = 1` (`1 × 1`). -/
@[simp]
theorem colKroneckerPow_zero {d : ℕ} (X : Matrix (Fin d) (Fin 1) ℝ) :
    colKroneckerPow 0 X = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = finCongr (Fin.prod_const 0 d) (Matrix.lexMultiIndexEquiv _ Fin.elim0) := by
    ext; have := i.isLt; simp at this ⊢; omega
  rw [Subsingleton.elim j 0, hi, colKroneckerPow_apply_lex,
    show finCongr (Fin.prod_const 0 d) (Matrix.lexMultiIndexEquiv _ Fin.elim0) = (0 : Fin 1) by
      ext; simp]; simp

/-- Recursive Kronecker step `(X^{\otimes n} ⊗ X) = X^{\otimes (n + 1)}` up to `1 * 1 = 1`. -/
theorem colKroneckerPow_succ {d : ℕ} (n : ℕ) (X : Matrix (Fin d) (Fin 1) ℝ) :
    (flatKronecker (colKroneckerPow n X) X).submatrix id (finCongr (mul_one 1).symm) =
      colKroneckerPow (n + 1) X := by
  let e := (Matrix.lexMultiIndexEquiv (fun _ : Fin (n + 1) ↦ d)).trans
    (finCongr (Fin.prod_const (n + 1) d))
  ext r c; obtain ⟨idx, rfl⟩ := e.surjective r; rw [Subsingleton.elim c 0]
  have hr : e idx = finProdFinEquiv (finCongr (Fin.prod_const n d)
      (Matrix.lexMultiIndexEquiv (fun _ : Fin n ↦ d) (fun s ↦ idx s.castSucc)),
      idx (Fin.last n)) := by
    ext; simpa [e, finProdFinEquiv_apply_val] using congrArg Fin.val
      (Matrix.lexMultiIndexEquiv_castSucc (fun _ : Fin (n + 1) ↦ d) idx)
  change (flatKronecker (colKroneckerPow n X) X) (e idx) (finCongr (mul_one 1).symm 0) =
    colKroneckerPow (n + 1) X (e idx) 0
  rw [hr, ← finProdFinEquiv_zero_right (0 : Fin 1), flatKronecker_finProdFinEquiv,
    colKroneckerPow_apply_lex, ← hr]
  change (∏ s : Fin n, X (idx s.castSucc) 0) * X (idx (Fin.last n)) 0 = colKroneckerPow (n + 1) X
    (finCongr (Fin.prod_const (n + 1) d) (Matrix.lexMultiIndexEquiv _ idx)) 0
  rw [colKroneckerPow_apply_lex, Fin.prod_univ_castSucc]

/-! ### Iterated Derivative Matrices, Shuffle Symmetry, and Differentials -/

/-- Coordinate formula linking `derivMatrix k f x` along `Matrix.lexMultiIndexEquiv` to
`iteratedFDeriv ℝ k` of the `i`-th component along standard basis vectors. -/
theorem derivMatrix_apply_lex {n_x s k : ℕ}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin s)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hf : ContDiffAt ℝ k f x)
    (i : Fin s) (idx : Fin k → Fin n_x) :
    derivMatrix k f x i ((finCongr (Fin.prod_const k n_x))
        (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ n_x) idx)) =
      iteratedFDeriv ℝ k (fun z ↦ (f z) i) x (fun r ↦ EuclideanSpace.single (idx r) 1) := by
  let pi : EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ := EuclideanSpace.proj i
  induction k generalizing x with
  | zero => simp [derivMatrix_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    let p_k : Fin (n_x ^ k) := finCongr (Fin.prod_const k n_x)
      (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ n_x) (fun r ↦ idx r.castSucc))
    let u : Fin n_x := idx (Fin.last k)
    have hcol : finCongr (Fin.prod_const (k + 1) n_x) (Matrix.lexMultiIndexEquiv _ idx) =
        finProdFinEquiv (p_k, u) := by
      ext; simpa [p_k, u, finProdFinEquiv_apply_val] using
        congrArg Fin.val (Matrix.lexMultiIndexEquiv_castSucc (fun _ : Fin (k + 1) ↦ n_x) idx)
    rw [hcol, derivMatrix_succ, matrixDeriv_finProdFinEquiv]
    obtain ⟨U, hU_mem, hU_cd⟩ := hf.contDiffOn (m := (k + 1 : ℕ)) le_rfl (by simp)
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU_mem
    have hev : (fun z ↦ derivMatrix k f z i p_k) =ᶠ[𝓝 x] fun z ↦ iteratedFDeriv ℝ k
        (fun w ↦ (f w) i) z (fun r : Fin k ↦ EuclideanSpace.single (idx r.castSucc) 1) :=
      Filter.eventually_of_mem (hVopen.mem_nhds hxV) fun z hz ↦
        ih (((hU_cd.mono hVU).contDiffAt (hVopen.mem_nhds hz)).of_le
          (by exact_mod_cast Nat.le_succ k)) _
    have hfi : ContDiffAt ℝ (k + 1 : ℕ) (fun w ↦ (f w) i) x := pi.contDiff.contDiffAt.comp x hf
    have hstep := (hfi.differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self k)).iteratedFDeriv_succ_apply_left'
      (m := Fin.cons (EuclideanSpace.single u (1 : ℝ))
        (fun r : Fin k ↦ EuclideanSpace.single (idx r.castSucc) (1 : ℝ)))
    simp only [Fin.cons_zero, Fin.tail_cons] at hstep
    let σ : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.cases (Fin.last k) Fin.castSucc, invFun := Fin.lastCases 0 Fin.succ,
        left_inv := Fin.cases (by simp) fun _ ↦ by simp,
        right_inv := Fin.lastCases (by simp) fun _ ↦ by simp }
    rw [hev.fderiv_eq, ← hstep, show Fin.cons (EuclideanSpace.single u (1 : ℝ))
      (fun r : Fin k ↦ EuclideanSpace.single (idx r.castSucc) (1 : ℝ)) =
      (fun r : Fin (k + 1) ↦ EuclideanSpace.single (idx r) (1 : ℝ)) ∘ σ from
      funext (Fin.cases rfl fun _ ↦ rfl), Optimization.iteratedFDeriv_perm_eq hfi σ]

/-- Differentiability of every entry of `derivMatrix k f` at `x` for `C^n` maps (`k + 1 ≤ n`). -/
theorem differentiableAt_derivMatrix_apply {n_x s k n : ℕ} (hkn : k + 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin s)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hf : ContDiffAt ℝ n f x) (i : Fin s) (col : Fin (n_x ^ k)) :
    DifferentiableAt ℝ (fun z ↦ derivMatrix k f z i col) x := by
  let pi : EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hf1 : ContDiffAt ℝ (k + 1 : ℕ) f x := hf.of_le (by exact_mod_cast hkn)
  let e := (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ n_x)).trans
    (finCongr (Fin.prod_const k n_x))
  obtain ⟨idx, rfl⟩ := e.surjective col
  obtain ⟨U, hU_mem, hU_cd⟩ := hf1.contDiffOn (m := (k + 1 : ℕ)) le_rfl (by simp)
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU_mem
  have hev : (fun z ↦ derivMatrix k f z i (e idx)) =ᶠ[𝓝 x]
      fun z ↦ iteratedFDeriv ℝ k (fun w ↦ (f w) i) z (fun r ↦ EuclideanSpace.single (idx r) 1) :=
    Filter.eventually_of_mem (hVopen.mem_nhds hxV) fun z hz ↦ derivMatrix_apply_lex
      (((hU_cd.mono hVU).contDiffAt (hVopen.mem_nhds hz)).of_le
        (by exact_mod_cast Nat.le_succ k)) i idx
  have hfi : ContDiffAt ℝ (k + 1 : ℕ) (fun w ↦ (f w) i) x := pi.contDiff.contDiffAt.comp x hf1
  exact ((hfi.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    ).continuousMultilinear_apply_const _).congr_of_eventuallyEq hev

private lemma shuffleMatrix_apply_lex {m : ℕ} (r : Fin m → ℕ) (σ : Equiv.Perm (Fin m))
    (u : (s : Fin m) → Fin (r (σ.symm s))) (v : (s : Fin m) → Fin (r s)) :
    shuffleMatrix r σ (Matrix.lexMultiIndexEquiv (fun s ↦ r (σ.symm s)) u)
        (Matrix.lexMultiIndexEquiv r v) = if u = (fun s ↦ v (σ.symm s)) then 1 else 0 := by
  rw [shuffleMatrix_def, Matrix.sum_apply]
  simp only [Matrix.iteratedLexKronecker_apply_lex, Matrix.single_apply]
  by_cases huv : u = fun s ↦ v (σ.symm s)
  · subst huv; rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; obtain ⟨s, hs⟩ := Function.ne_iff.mp hiv
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
    · intro hv; exact False.elim (hv (Finset.mem_univ v))
  · simp only [huv, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hiv : i = v
    · subst hiv; obtain ⟨s, hs⟩ := Function.ne_iff.mp huv
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Ne.symm hs])
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp hiv
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

/-- Right-invariance of `derivMatrix k f x` under any `uniformShuffleMatrix n_x k σ`, reflecting
symmetry of mixed partial derivatives for `C^k` maps. -/
theorem derivMatrix_mul_uniformShuffleMatrix {n_x s k : ℕ}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin s)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hf : ContDiffAt ℝ k f x) (σ : Equiv.Perm (Fin k)) :
    derivMatrix k f x * uniformShuffleMatrix n_x k σ = derivMatrix k f x := by
  let pi : (i : Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ := EuclideanSpace.proj
  let e := (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ n_x)).trans
    (finCongr (Fin.prod_const k n_x))
  ext i col; obtain ⟨v, rfl⟩ := e.surjective col; rw [Matrix.mul_apply, ← e.sum_comp]
  have hshuf : ∀ u : Fin k → Fin n_x, uniformShuffleMatrix n_x k σ (e u) (e v) =
      if u = (fun r ↦ v (σ.symm r)) then 1 else 0 := fun u ↦ by
    rw [uniformShuffleMatrix_def, Matrix.submatrix_apply]
    simpa [e] using shuffleMatrix_apply_lex (fun _ : Fin k ↦ n_x) σ u v
  simp_rw [hshuf, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq' Finset.univ (fun r ↦ v (σ.symm r))]
  simp only [Finset.mem_univ, ↓reduceIte, e, Equiv.trans_apply, derivMatrix_apply_lex hf]
  have hfi : ContDiffAt ℝ k (fun z ↦ (f z) i) x := (pi i).contDiff.contDiffAt.comp x hf
  exact Optimization.iteratedFDeriv_perm_eq hfi σ.symm (fun r ↦ EuclideanSpace.single (v r) 1)

/-- First-order vector differential formula: `d^1 f(x)(dx)` equals both `f_x(x) dx` and the
column-vector representation of `fderiv ℝ f x dx`. -/
theorem first_order_differential {n_x s : ℕ}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin s)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hf : DifferentiableAt ℝ f x)
    (dx : EuclideanSpace ℝ (Fin n_x)) :
    totalDifferential 1 f x dx =
        (derivMatrix 1 f x).submatrix id (finCongr (pow_one n_x).symm) * vecToCol dx ∧
      totalDifferential 1 f x dx = vecToCol (fderiv ℝ f x dx) := by
  let pi : (i : Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ := EuclideanSpace.proj
  have h0 : ∀ i, (fun z ↦ totalDifferential 0 f z dx i 0) = fun z ↦ (f z) i := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · ext i j; rw [Subsingleton.elim j 0, totalDifferential_succ, matrixDifferential_apply, h0 i,
      Matrix.mul_apply]
    conv_lhs => rw [euclidean_eq_sum_single dx]
    rw [map_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, Matrix.submatrix_apply, id_eq,
      show finCongr (pow_one n_x).symm u = finProdFinEquiv ((0 : Fin 1), u) by
        ext; simp [finProdFinEquiv_apply_val], vecToCol_apply]
    exact congrArg (· * dx u) (matrixDeriv_finProdFinEquiv (derivMatrix 0 f) x i 0 u).symm
  · ext i j; rw [Subsingleton.elim j 0, totalDifferential_succ, matrixDifferential_apply, h0 i,
      vecToCol_apply]
    change fderiv ℝ (⇑(pi i) ∘ f) x dx = (pi i) (fderiv ℝ f x dx)
    rw [fderiv_comp x (pi i).differentiableAt hf, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply]

/-- `k`-th order vector differential formula: for `f` that is `C^k` at `x`, `d^k f(x)(dx)` equals
both `f_{x^k}(x) (dx)^{\otimes k}` and `vecToCol (iteratedFDeriv ℝ k f x (fun _ ↦ dx))`. -/
theorem kth_order_differential {n_x s k : ℕ}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin s)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hf : ContDiffAt ℝ k f x) (dx : EuclideanSpace ℝ (Fin n_x)) :
    totalDifferential k f x dx = derivMatrix k f x * colKroneckerPow k (vecToCol dx) ∧
      totalDifferential k f x dx = vecToCol (iteratedFDeriv ℝ k f x (fun _ ↦ dx)) := by
  let pi : (i : Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ := EuclideanSpace.proj
  have hmat : totalDifferential k f x dx =
      derivMatrix k f x * colKroneckerPow k (vecToCol dx) := by
    induction k generalizing x with
    | zero =>
      ext i j; have hmul := Matrix.mul_apply (M := derivMatrix 0 f x)
        (N := colKroneckerPow 0 (vecToCol dx)) (i := i) (k := j)
      have hsum : ∑ c : Fin (n_x ^ 0), derivMatrix 0 f x i c *
          colKroneckerPow 0 (vecToCol dx) c j = vecToCol (f x) i j := by
        rw [Subsingleton.elim j 0, colKroneckerPow_zero, derivMatrix_zero]
        exact (Fin.sum_univ_one _).trans (mul_one _)
      exact (totalDifferential_zero f x dx ▸ rfl : totalDifferential 0 f x dx i j =
        vecToCol (f x) i j).trans (hsum.symm.trans hmul.symm)
    | succ k ih =>
      obtain ⟨U, hU_mem, hU_cd⟩ := hf.contDiffOn (m := (k + 1 : ℕ)) le_rfl (by simp)
      obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU_mem
      have hev : ∀ i j, (fun z ↦ totalDifferential k f z dx i j) =ᶠ[𝓝 x]
          fun z ↦ (derivMatrix k f z * colKroneckerPow k (vecToCol dx)) i j := fun i j ↦
        Filter.eventually_of_mem (hVopen.mem_nhds hxV) fun z hz ↦ congrFun (congrFun
          (ih (((hU_cd.mono hVU).contDiffAt (hVopen.mem_nhds hz)).of_le
            (by exact_mod_cast Nat.le_succ k))) i) j
      rw [totalDifferential_succ, matrixDifferential_congr_of_eventuallyEq dx hev]
      let P : Matrix (Fin (n_x ^ k)) (Fin 1) ℝ := colKroneckerPow k (vecToCol dx)
      have hdk : ∀ i col, DifferentiableAt ℝ (fun z ↦ derivMatrix k f z i col) x :=
        fun i col ↦ differentiableAt_derivMatrix_apply le_rfl hf i col
      ext i j; rw [Subsingleton.elim j 0, matrixDifferential_apply,
        show (fun z ↦ (derivMatrix k f z * P) i 0) = fun z ↦ ∑ col, derivMatrix k f z i col *
          P col 0 from funext fun _ ↦ Matrix.mul_apply,
        fderiv_fun_sum fun col _ ↦ (hdk i col).mul_const (P col 0), FunLike.coe_sum,
        Finset.sum_apply, Matrix.mul_apply, ← colKroneckerPow_succ k (vecToCol dx)]
      change ∑ col : Fin (n_x ^ k), fderiv ℝ (fun z ↦ derivMatrix k f z i col * P col 0) x dx =
        ∑ p : Fin (n_x ^ k * n_x), derivMatrix (k + 1) f x i p *
          (flatKronecker P (vecToCol dx)).submatrix id (finCongr (mul_one 1).symm) p 0
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      rw [fderiv_mul_const (hdk i col) (P col 0), smul_apply, smul_eq_mul]
      conv_lhs => rw [euclidean_eq_sum_single dx]
      rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_smul, smul_eq_mul, derivMatrix_succ, matrixDeriv_finProdFinEquiv,
        Matrix.submatrix_apply, id_eq, ← finProdFinEquiv_zero_right (0 : Fin 1),
        flatKronecker_finProdFinEquiv, vecToCol_apply]; ring
  refine ⟨hmat, hmat.trans ?_⟩
  let e := (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ n_x)).trans
    (finCongr (Fin.prod_const k n_x))
  ext i j; rw [Subsingleton.elim j 0, Matrix.mul_apply, ← e.sum_comp, vecToCol_apply,
    show ∑ idx : Fin k → Fin n_x, derivMatrix k f x i (e idx) *
      colKroneckerPow k (vecToCol dx) (e idx) 0 =
      Optimization.iteratedDirectionalDeriv (fun z ↦ (f z) i) k x dx by
      rw [Optimization.iteratedDirectionalDeriv_euclideanSpace_eq_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ by
        simp only [e, Equiv.trans_apply, derivMatrix_apply_lex hf i idx,
          colKroneckerPow_apply_lex, vecToCol_apply, Optimization.iteratedPartialDeriv_def],
    Optimization.iteratedDirectionalDeriv_def]
  change iteratedFDeriv ℝ k (⇑(pi i) ∘ f) x (fun _ ↦ dx) =
    (pi i) (iteratedFDeriv ℝ k f x (fun _ ↦ dx))
  rw [(pi i).iteratedFDeriv_comp_left hf le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- Second-order vector differential formula: `d^2 f(x)(dx) = f_{x^2}(x) (dx)^{\otimes 2}`. -/
theorem second_order_differential {n_x s : ℕ}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin s)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hf : ContDiffAt ℝ 2 f x) (dx : EuclideanSpace ℝ (Fin n_x)) :
    totalDifferential 2 f x dx = derivMatrix 2 f x * colKroneckerPow 2 (vecToCol dx) :=
  (kth_order_differential (by exact_mod_cast hf) dx).1

/-! ### Matrix, Kronecker, Extended Kronecker, Chain, and Differential Rules -/

/-- Matrix product rule: `\partial (F H) / \partial x' = (\partial F / \partial x') (H \otimes I)
+ F (\partial H / \partial x')`. -/
theorem matrixDeriv_mul {n_x s t q : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ}
    {H : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin t) (Fin q) ℝ} {x : EuclideanSpace ℝ (Fin n_x)}
    (hF : ∀ i k, DifferentiableAt ℝ (fun z ↦ F z i k) x)
    (hH : ∀ k j, DifferentiableAt ℝ (fun z ↦ H z k j) x) :
    matrixDeriv (fun z ↦ F z * H z) x =
      matrixDeriv F x * flatKronecker (H x) (1 : Matrix (Fin n_x) (Fin n_x) ℝ) +
        F x * matrixDeriv H x := by
  ext i p; obtain ⟨⟨j, u⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [matrixDeriv_finProdFinEquiv, show (fun z ↦ (F z * H z) i j) =
      fun z ↦ ∑ k, F z i k * H z k j from funext fun _ ↦ Matrix.mul_apply,
    fderiv_fun_sum fun k _ ↦ (hF i k).fun_mul (hH k j), FunLike.coe_sum, Finset.sum_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [flatKronecker_finProdFinEquiv, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ u]
  simp only [Finset.mem_univ, ↓reduceIte, matrixDeriv_finProdFinEquiv]
  rw [fderiv_fun_mul (hF i k) (hH k j), add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]; ring

private lemma mul_commutationMatrix_finProdFinEquiv {r m n : ℕ}
    (M : Matrix (Fin r) (Fin (m * n)) ℝ) (i : Fin r) (a : Fin n) (b : Fin m) :
    (M * commutationMatrix m n) i (finProdFinEquiv (a, b)) = M i (finProdFinEquiv (b, a)) := by
  rw [commutationMatrix_def, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply, Matrix.kroneckerComm_apply,
    Prod.swap_prod_mk, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]; · simp
    · intro a' _ ha'; simp [ha']
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb']
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

private lemma commutationMatrix_mul_finProdFinEquiv {m n c : ℕ}
    (M : Matrix (Fin (n * m)) (Fin c) ℝ) (a : Fin m) (b : Fin n) (j : Fin c) :
    (commutationMatrix m n * M) (finProdFinEquiv (a, b)) j = M (finProdFinEquiv (b, a)) j := by
  rw [commutationMatrix_def, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply, Matrix.kroneckerComm_apply,
    Prod.swap_prod_mk, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]; · simp
    · intro a' _ ha'; simp [ha'.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb'.symm]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

private lemma mul_flatKronecker_one_commutationMatrix {r m n p : ℕ}
    (M : Matrix (Fin r) (Fin (m * (n * p))) ℝ) (i : Fin r) (a : Fin m) (b : Fin p) (c : Fin n) :
    (M * flatKronecker (1 : Matrix (Fin m) (Fin m) ℝ) (commutationMatrix n p))
        i (finProdFinEquiv (a, finProdFinEquiv (b, c))) =
      M i (finProdFinEquiv (a, finProdFinEquiv (c, b))) := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [flatKronecker_finProdFinEquiv, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]; exact mul_commutationMatrix_finProdFinEquiv
      (Matrix.of fun row w ↦ M row (finProdFinEquiv (a, w))) i b c
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha']
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma finProdFinEquiv_assoc {m n p : ℕ} (a : Fin m) (b : Fin n) (c : Fin p) :
    finCongr (mul_assoc m n p) (finProdFinEquiv (finProdFinEquiv (a, b), c)) =
      finProdFinEquiv (a, finProdFinEquiv (b, c)) := by
  ext; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]; ring

private lemma finProdFinEquiv_assoc_symm {m n p : ℕ} (a : Fin m) (b : Fin n) (c : Fin p) :
    finCongr (mul_assoc m n p).symm (finProdFinEquiv (a, finProdFinEquiv (b, c))) =
      finProdFinEquiv (finProdFinEquiv (a, b), c) := by
  ext; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]; ring

/-- Kronecker product derivative rule (right-commuted form):
`\partial (F \otimes H) / \partial x' = F \otimes (\partial H / \partial x') +
((\partial F / \partial x') \otimes H)(I_t \otimes K_{n_x, q})`. -/
theorem matrixDeriv_flatKronecker {n_x s t p q : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ}
    {H : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin p) (Fin q) ℝ} {x : EuclideanSpace ℝ (Fin n_x)}
    (hF : ∀ i j, DifferentiableAt ℝ (fun z ↦ F z i j) x)
    (hH : ∀ i' j', DifferentiableAt ℝ (fun z ↦ H z i' j') x) :
    matrixDeriv (fun z ↦ flatKronecker (F z) (H z)) x =
      (flatKronecker (F x) (matrixDeriv H x)).submatrix id (finCongr (mul_assoc t q n_x)) +
        ((flatKronecker (matrixDeriv F x) (H x)).submatrix id
            (finCongr (mul_assoc t n_x q).symm) *
          flatKronecker (1 : Matrix (Fin t) (Fin t) ℝ) (commutationMatrix n_x q)).submatrix
          id (finCongr (mul_assoc t q n_x)) := by
  ext row col; obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective row
  obtain ⟨⟨jq, u⟩, rfl⟩ := finProdFinEquiv.surjective col
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective jq
  rw [matrixDeriv_finProdFinEquiv, show (fun z ↦ flatKronecker (F z) (H z)
      (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j'))) = fun z ↦ F z i j * H z i' j' from
      funext fun z ↦ flatKronecker_finProdFinEquiv (F z) (H z) i i' j j',
    fderiv_fun_mul (hF i j) (hH i' j'), add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Matrix.add_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq,
    finProdFinEquiv_assoc, flatKronecker_finProdFinEquiv, matrixDeriv_finProdFinEquiv,
    mul_flatKronecker_one_commutationMatrix, Matrix.submatrix_apply, id_eq,
    finProdFinEquiv_assoc_symm, flatKronecker_finProdFinEquiv, matrixDeriv_finProdFinEquiv]; ring

/-- Kronecker product derivative rule (two-sided commutation form):
`\partial (F \otimes H) / \partial x' = F \otimes (\partial H / \partial x') +
K_{s, p} (H \otimes (\partial F / \partial x')) (K_{q, t} \otimes I_{n_x})`. -/
theorem matrixDeriv_flatKronecker_comm {n_x s t p q : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ}
    {H : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin p) (Fin q) ℝ} {x : EuclideanSpace ℝ (Fin n_x)}
    (hF : ∀ i j, DifferentiableAt ℝ (fun z ↦ F z i j) x)
    (hH : ∀ i' j', DifferentiableAt ℝ (fun z ↦ H z i' j') x) :
    matrixDeriv (fun z ↦ flatKronecker (F z) (H z)) x =
      (flatKronecker (F x) (matrixDeriv H x)).submatrix id (finCongr (mul_assoc t q n_x)) +
        (commutationMatrix s p * flatKronecker (H x) (matrixDeriv F x)).submatrix
          id (finCongr (mul_assoc q t n_x)) *
          flatKronecker (commutationMatrix q t) (1 : Matrix (Fin n_x) (Fin n_x) ℝ) := by
  rw [matrixDeriv_flatKronecker hF hH]; congr 1
  ext row col; obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective row
  obtain ⟨⟨jq, u⟩, rfl⟩ := finProdFinEquiv.surjective col
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective jq
  rw [Matrix.submatrix_apply, id_eq, finProdFinEquiv_assoc,
    mul_flatKronecker_one_commutationMatrix, Matrix.submatrix_apply, id_eq,
    finProdFinEquiv_assoc_symm, flatKronecker_finProdFinEquiv,
    Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [flatKronecker_finProdFinEquiv, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp_rw [Finset.sum_ite_eq' Finset.univ u]; simp only [Finset.mem_univ, ↓reduceIte]
  let M : Matrix (Fin (s * p)) (Fin (q * t)) ℝ := Matrix.of fun r w ↦
    (commutationMatrix s p * flatKronecker (H x) (matrixDeriv F x)).submatrix
      id (finCongr (mul_assoc q t n_x)) r (finProdFinEquiv (w, u))
  change matrixDeriv F x i (finProdFinEquiv (j, u)) * H x i' j' =
    (M * commutationMatrix q t) (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j'))
  rw [mul_commutationMatrix_finProdFinEquiv]
  simp only [M, Matrix.of_apply, Matrix.submatrix_apply, id_eq, finProdFinEquiv_assoc,
    commutationMatrix_mul_finProdFinEquiv, flatKronecker_finProdFinEquiv, mul_comm]

/-- Entrywise Leibniz rule for the derivative of `Matrix.iteratedLexKronecker`. -/
theorem matrixDeriv_iteratedLexKronecker_apply_lex {m n_x : ℕ} {r c : Fin m → ℕ}
    {A : (s : Fin m) → EuclideanSpace ℝ (Fin n_x) → Matrix (Fin (r s)) (Fin (c s)) ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} (hA : ∀ s i j, DifferentiableAt ℝ (fun z ↦ A s z i j) x)
    (i : (s : Fin m) → Fin (r s)) (j : (s : Fin m) → Fin (c s)) (u : Fin n_x) :
    matrixDeriv (fun z ↦ Matrix.iteratedLexKronecker fun s : Fin m ↦ A s z) x
        (Matrix.lexMultiIndexEquiv r i) (finProdFinEquiv (Matrix.lexMultiIndexEquiv c j, u)) =
      ∑ k : Fin m, matrixDeriv (A k) x (i k) (finProdFinEquiv (j k, u)) *
        ∏ s ∈ Finset.univ.erase k, A s x (i s) (j s) := by
  rw [matrixDeriv_finProdFinEquiv, show (fun z ↦ Matrix.iteratedLexKronecker (fun s ↦ A s z)
      (Matrix.lexMultiIndexEquiv r i) (Matrix.lexMultiIndexEquiv c j)) =
      fun z ↦ ∏ s ∈ Finset.univ, A s z (i s) (j s) from
      funext fun z ↦ Matrix.iteratedLexKronecker_apply_lex (fun s ↦ A s z) i j,
    fderiv_prod_finset Finset.univ fun s _ ↦ hA s (i s) (j s), FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_apply, smul_eq_mul, matrixDeriv_finProdFinEquiv, mul_comm]

/-- Single-factor differentiated `m`-fold Kronecker product replacing factor `k` by
`matrixDeriv (A k) x`. -/
noncomputable def lexKroneckerDerivFactor {m n_x : ℕ} {r c : Fin m → ℕ}
    (A : (s : Fin m) → EuclideanSpace ℝ (Fin n_x) → Matrix (Fin (r s)) (Fin (c s)) ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (k : Fin m) :
    Matrix (Fin (∏ s : Fin m, r s)) (Fin (∏ s : Fin m, Function.update c k (c k * n_x) s)) ℝ :=
  Matrix.iteratedLexKronecker fun s : Fin m ↦
    if h : s = k then
      (matrixDeriv (A s) x).submatrix id (finCongr (by rw [h, Function.update_self]))
    else (A s x).submatrix id (finCongr (Function.update_of_ne h (c k * n_x) c))

/-- Definitional expansion of `lexKroneckerDerivFactor`. -/
theorem lexKroneckerDerivFactor_def {m n_x : ℕ} {r c : Fin m → ℕ}
    (A : (s : Fin m) → EuclideanSpace ℝ (Fin n_x) → Matrix (Fin (r s)) (Fin (c s)) ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (k : Fin m) :
    lexKroneckerDerivFactor A x k = Matrix.iteratedLexKronecker fun s : Fin m ↦
      if h : s = k then
        (matrixDeriv (A s) x).submatrix id (finCongr (by rw [h, Function.update_self]))
      else (A s x).submatrix id (finCongr (Function.update_of_ne h (c k * n_x) c)) := rfl

/-- Dimension identity factoring `∏ s, update c k (c k * n_x) s` into
`(∏ s ≤ k, c s) * (n_x * lexStride c k)`. -/
theorem prod_update_mul_eq_mul_lexStride {m : ℕ} (c : Fin m → ℕ) (n_x : ℕ) (k : Fin m) :
    (∏ s : Fin m, Function.update c k (c k * n_x) s) =
      (∏ s ∈ Finset.univ.filter (· ≤ k), c s) * (n_x * Matrix.lexStride c k) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ≤ k)
    (Function.update c k (c k * n_x)), Matrix.lexStride_def]
  have hgt : Finset.univ.filter (fun s : Fin m ↦ ¬ s ≤ k) = Finset.univ.filter (k < ·) := by
    ext s; simp
  have hle : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
    ext s; simp [le_iff_eq_or_lt]
  rw [hgt, Finset.prod_congr rfl fun s hs ↦
    Function.update_of_ne (ne_of_gt (Finset.mem_filter.mp hs).2) (c k * n_x) c]
  conv_lhs => rw [hle, Finset.prod_insert (by simp), Function.update_self,
    Finset.prod_congr rfl fun s hs ↦
      Function.update_of_ne (ne_of_lt (Finset.mem_filter.mp hs).2) (c k * n_x) c]
  conv_rhs => rw [hle, Finset.prod_insert (by simp)]
  ring

/-- Dimension identity `(∏ s ≤ k, c s) * (lexStride c k * n_x) = (∏ s, c s) * n_x`. -/
theorem mul_lexStride_mul_eq {m : ℕ} (c : Fin m → ℕ) (n_x : ℕ) (k : Fin m) :
    (∏ s : Fin m, c s) * n_x =
      (∏ s ∈ Finset.univ.filter (· ≤ k), c s) * (Matrix.lexStride c k * n_x) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ≤ k) c,
    show Finset.univ.filter (fun s : Fin m ↦ ¬ s ≤ k) = Finset.univ.filter (k < ·) by ext; simp,
    ← Matrix.lexStride_def, mul_assoc]

private lemma sum_gt_mul_lexStride_lt {m : ℕ} (c : Fin m → ℕ)
    (j : (s : Fin m) → Fin (c s)) (k : Fin m) :
    ∑ s ∈ Finset.univ.filter (k < ·), (j s).val * Matrix.lexStride c s <
      Matrix.lexStride c k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ d ih =>
    refine Fin.cases ?_ (fun a ↦ ?_) k
    · rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp only [lt_self_iff_false, ↓reduceIte, Fin.succ_pos, Matrix.lexStride_succ, zero_add]
      rw [← Matrix.lexMultiIndexEquiv_val (fun t : Fin d ↦ c t.succ) (fun t ↦ j t.succ),
        Matrix.lexStride_zero]
      exact (Matrix.lexMultiIndexEquiv (fun t : Fin d ↦ c t.succ) (fun t ↦ j t.succ)).isLt
    · rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp only [not_lt_zero, ↓reduceIte, Fin.succ_lt_succ_iff, Matrix.lexStride_succ, zero_add,
        ← Finset.sum_filter]
      exact ih (fun t ↦ c t.succ) (fun t ↦ j t.succ) a

private lemma lexStride_eq_mul_lexStride_of_le {m : ℕ} (c : Fin m → ℕ) {s k : Fin m}
    (hsk : s ≤ k) :
    Matrix.lexStride c s = (∏ t ∈ Finset.univ.filter (fun t : Fin m ↦ s < t ∧ t ≤ k), c t) *
      Matrix.lexStride c k := by
  rw [Matrix.lexStride_def, Matrix.lexStride_def]
  have hunion : Finset.univ.filter (s < ·) =
      Finset.univ.filter (fun t : Fin m ↦ s < t ∧ t ≤ k) ∪ Finset.univ.filter (k < ·) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hst ↦ (le_or_gt t k).imp (fun htk ↦ ⟨hst, htk⟩) id,
      fun h ↦ h.elim And.left (lt_of_le_of_lt hsk)⟩
  exact Finset.prod_congr hunion (fun _ _ ↦ rfl) |>.trans
    (Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1.2 h2))

private lemma lexStride_update_mul_of_lt {m : ℕ} (c : Fin m → ℕ) (n_x : ℕ) {s k : Fin m}
    (hsk : s < k) :
    Matrix.lexStride (Function.update c k (c k * n_x)) s = Matrix.lexStride c s * n_x := by
  rw [Matrix.lexStride_def, Matrix.lexStride_def]
  have hk : k ∈ Finset.univ.filter (s < ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsk⟩
  rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk, Function.update_self,
    Finset.prod_congr rfl fun t ht ↦
      Function.update_of_ne (Finset.ne_of_mem_erase ht) (c k * n_x) c]; ring

/-- Extended Kronecker product derivative rule: the Magnus--Neudecker derivative of an `m`-fold
`Matrix.iteratedLexKronecker` product equals the sum over `k : Fin m` of the single-factor
differentiated Kronecker products right-multiplied by block commutation matrices. -/
theorem matrixDeriv_iteratedLexKronecker {m n_x : ℕ} {r c : Fin m → ℕ}
    {A : (s : Fin m) → EuclideanSpace ℝ (Fin n_x) → Matrix (Fin (r s)) (Fin (c s)) ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} (hA : ∀ s i j, DifferentiableAt ℝ (fun z ↦ A s z i j) x) :
    matrixDeriv (fun z ↦ Matrix.iteratedLexKronecker fun s : Fin m ↦ A s z) x =
      ∑ k : Fin m, ((lexKroneckerDerivFactor A x k).submatrix id
        (finCongr (prod_update_mul_eq_mul_lexStride c n_x k).symm) *
        flatKronecker (1 : Matrix (Fin (∏ s ∈ Finset.univ.filter (· ≤ k), c s))
          (Fin (∏ s ∈ Finset.univ.filter (· ≤ k), c s)) ℝ)
          (commutationMatrix n_x (Matrix.lexStride c k))).submatrix
        id (finCongr (mul_lexStride_mul_eq c n_x k)) := by
  ext row col; obtain ⟨i, rfl⟩ := (Matrix.lexMultiIndexEquiv r).surjective row
  obtain ⟨⟨jc, u⟩, rfl⟩ := finProdFinEquiv.surjective col
  obtain ⟨j, rfl⟩ := (Matrix.lexMultiIndexEquiv c).surjective jc
  rw [matrixDeriv_iteratedLexKronecker_apply_lex hA i j u, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let cL := ∏ s ∈ Finset.univ.filter (· ≤ k), c s; let cR := Matrix.lexStride c k
  let qL : ℕ := ∑ s ∈ Finset.univ.filter (· ≤ k),
    (j s).val * ∏ t ∈ Finset.univ.filter (fun t : Fin m ↦ s < t ∧ t ≤ k), c t
  let qR : ℕ := ∑ s ∈ Finset.univ.filter (k < ·), (j s).val * Matrix.lexStride c s
  have hgt : Finset.univ.filter (fun s : Fin m ↦ ¬ s ≤ k) = Finset.univ.filter (k < ·) := by
    ext s; simp
  have hqL_cR : qL * cR = ∑ s ∈ Finset.univ.filter (· ≤ k), (j s).val * Matrix.lexStride c s := by
    simp only [qL, cR, Finset.sum_mul]; exact Finset.sum_congr rfl fun s hs ↦ by
      rw [lexStride_eq_mul_lexStride_of_le c (Finset.mem_filter.mp hs).2, mul_assoc]
  have hval_j : (Matrix.lexMultiIndexEquiv c j).val = qL * cR + qR := by
    rw [Matrix.lexMultiIndexEquiv_val, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k),
      hgt, hqL_cR]
  have hqR_lt : qR < cR := sum_gt_mul_lexStride_lt c j k
  have hqL_lt : qL < cL := by
    have htot : qL * cR + qR < cL * cR := by
      rw [← hval_j, ← show ∏ s : Fin m, c s = cL * cR by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ≤ k) c, hgt,
          ← Matrix.lexStride_def]]; exact (Matrix.lexMultiIndexEquiv c j).isLt
    by_contra hge; have := Nat.mul_le_mul_right cR (Nat.le_of_not_lt hge); omega
  let pL : Fin cL := ⟨qL, hqL_lt⟩; let pR : Fin cR := ⟨qR, hqR_lt⟩
  rw [Matrix.submatrix_apply, id_eq, show finCongr (mul_lexStride_mul_eq c n_x k)
      (finProdFinEquiv (Matrix.lexMultiIndexEquiv c j, u)) =
      finProdFinEquiv (pL, finProdFinEquiv (pR, u)) by
      ext; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, hval_j, pL, pR]
      ring, mul_flatKronecker_one_commutationMatrix, Matrix.submatrix_apply, id_eq]
  let cUpd := Function.update c k (c k * n_x)
  let jUpd : (s : Fin m) → Fin (cUpd s) := fun s ↦
    if h : s = k then finCongr (by rw [h]; exact (Function.update_self k (c k * n_x) c).symm)
      (finProdFinEquiv (j s, u)) else finCongr (Function.update_of_ne h (c k * n_x) c).symm (j s)
  have hcol_upd : finCongr (prod_update_mul_eq_mul_lexStride c n_x k).symm
      (finProdFinEquiv (pL, finProdFinEquiv (u, pR))) = Matrix.lexMultiIndexEquiv cUpd jUpd := by
    ext; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, pL, pR,
      Matrix.lexMultiIndexEquiv_val]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k), hgt]
    have hle_ins : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
      ext s; simp [le_iff_eq_or_lt]
    rw [show ∑ s ∈ Finset.univ.filter (k < ·), (jUpd s).val * Matrix.lexStride cUpd s = qR from
      Finset.sum_congr rfl fun s hs ↦ by
        have hstr : Matrix.lexStride cUpd s = Matrix.lexStride c s := by
          rw [Matrix.lexStride_def, Matrix.lexStride_def]
          exact Finset.prod_congr rfl fun t ht ↦ Function.update_of_ne
            (ne_of_gt (lt_trans (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2)) _ c
        simp [jUpd, ne_of_gt (Finset.mem_filter.mp hs).2, hstr],
      hle_ins, Finset.sum_insert (by simp),
      show (jUpd k).val = (j k).val * n_x + u.val by
        simp only [jUpd, ↓reduceDIte, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
        ring,
      show Matrix.lexStride cUpd k = cR by
        rw [Matrix.lexStride_def]; dsimp only [cR]; rw [Matrix.lexStride_def]
        exact Finset.prod_congr rfl fun t ht ↦
          Function.update_of_ne (ne_of_gt (Finset.mem_filter.mp ht).2) _ c,
      show ∑ s ∈ Finset.univ.filter (· < k), (jUpd s).val * Matrix.lexStride cUpd s =
        (∑ s ∈ Finset.univ.filter (· < k), (j s).val * Matrix.lexStride c s) * n_x by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hlt := (Finset.mem_filter.mp hs).2
        rw [show (jUpd s).val = (j s).val by simp [jUpd, ne_of_lt hlt],
          lexStride_update_mul_of_lt c n_x hlt, mul_assoc],
      show n_x * Matrix.lexStride c k * qL = (qL * cR) * n_x by dsimp [cR]; ring,
      show qL * cR = (j k).val * cR +
        ∑ s ∈ Finset.univ.filter (· < k), (j s).val * Matrix.lexStride c s by
        rw [hqL_cR, hle_ins, Finset.sum_insert (by simp)]]
    dsimp [cR]; ring
  rw [hcol_upd, lexKroneckerDerivFactor_def, Matrix.iteratedLexKronecker_apply_lex,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  exact congrArg₂ (· * ·) (by simp [jUpd])
    (Finset.prod_congr rfl fun s hs ↦ by simp [jUpd, Finset.ne_of_mem_erase hs])

private lemma derivMatrix_congr_order {n_x n_y l₁ l₂ : ℕ} (hl : l₁ = l₂)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (i : Fin n_y)
    (c₁ : Fin (n_x ^ l₁)) (c₂ : Fin (n_x ^ l₂)) (hc : c₁.val = c₂.val) :
    derivMatrix l₁ g x i c₁ = derivMatrix l₂ g x i c₂ := by
  subst hl; exact congrArg (derivMatrix l₁ g x i) (Fin.ext hc)

/-- Specialization of `lexKroneckerDerivFactor` to `derivMatrix (d s) g`, identifying factor `k`
with `derivMatrix (d k + 1) g x` via `Function.update d k (d k + 1)`. -/
theorem lexKroneckerDerivFactor_derivMatrix {m n_x n_y : ℕ} (d : Fin m → ℕ)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (k : Fin m) :
    lexKroneckerDerivFactor (fun s ↦ derivMatrix (d s) g) x k =
      (Matrix.iteratedLexKronecker fun s : Fin m ↦
        derivMatrix (Function.update d k (d k + 1) s) g x).submatrix id
        (finCongr (Finset.prod_congr rfl fun s _ ↦ by
          by_cases h : s = k <;> simp [h, pow_succ])) := by
  let hc : ∀ s : Fin m, n_x ^ Function.update d k (d k + 1) s =
      Function.update (fun t ↦ n_x ^ d t) k (n_x ^ d k * n_x) s := fun s ↦ by
    by_cases h : s = k <;> simp [h, pow_succ]
  ext row col; obtain ⟨i, rfl⟩ := (Matrix.lexMultiIndexEquiv (fun _ : Fin m ↦ n_y)).surjective row
  obtain ⟨j, rfl⟩ := (Matrix.lexMultiIndexEquiv
    (Function.update (fun t ↦ n_x ^ d t) k (n_x ^ d k * n_x))).surjective col
  rw [lexKroneckerDerivFactor_def, Matrix.iteratedLexKronecker_apply_lex, Matrix.submatrix_apply,
    id_eq]
  let j' : (s : Fin m) → Fin (n_x ^ Function.update d k (d k + 1) s) :=
    fun s ↦ finCongr (hc s).symm (j s)
  rw [show finCongr (Finset.prod_congr rfl fun s _ ↦ (hc s).symm)
      (Matrix.lexMultiIndexEquiv _ j) = Matrix.lexMultiIndexEquiv _ j' by
      ext; simp only [finCongr_apply, Fin.val_cast, Matrix.lexMultiIndexEquiv_val,
        Matrix.lexStride_def, j']
      exact Finset.sum_congr rfl fun s _ ↦ by simp [Finset.prod_congr rfl fun t _ ↦ hc t],
    Matrix.iteratedLexKronecker_apply_lex]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  by_cases h : s = k
  · simp only [h, ↓reduceDIte, ← derivMatrix_succ]
    exact derivMatrix_congr_order (by simp [h]) g x (i _) _ _ (by simp [j'])
  · simp only [h, ↓reduceDIte]
    exact derivMatrix_congr_order (by simp [h]) g x (i _) _ _ (by simp [j'])

/-- Matrix chain rule: `\partial (F \circ G) / \partial x' =
(\partial F / \partial y')(G(x)) (I_t \otimes (\partial G / \partial x')(x))`. -/
theorem matrixDeriv_comp {n_x n_y s t : ℕ}
    {G : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {F : EuclideanSpace ℝ (Fin n_y) → Matrix (Fin s) (Fin t) ℝ} {x : EuclideanSpace ℝ (Fin n_x)}
    (hG : DifferentiableAt ℝ G x) (hF : ∀ i j, DifferentiableAt ℝ (fun y ↦ F y i j) (G x)) :
    matrixDeriv (F ∘ G) x = matrixDeriv F (G x) *
      flatKronecker (1 : Matrix (Fin t) (Fin t) ℝ)
        ((derivMatrix 1 G x).submatrix id (finCongr (pow_one n_x).symm)) := by
  let pw : (w : Fin n_y) → EuclideanSpace ℝ (Fin n_y) →L[ℝ] ℝ := EuclideanSpace.proj
  ext i p; obtain ⟨⟨j, u⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [matrixDeriv_finProdFinEquiv, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  have hrhs : (∑ a : Fin t, ∑ b : Fin n_y, matrixDeriv F (G x) i (finProdFinEquiv (a, b)) *
      flatKronecker (1 : Matrix (Fin t) (Fin t) ℝ)
        ((derivMatrix 1 G x).submatrix id (finCongr (pow_one n_x).symm))
        (finProdFinEquiv (a, b)) (finProdFinEquiv (j, u))) =
      ∑ w : Fin n_y, matrixDeriv F (G x) i (finProdFinEquiv (j, w)) *
        (derivMatrix 1 G x).submatrix id (finCongr (pow_one n_x).symm) w u := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [flatKronecker_finProdFinEquiv, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j]; simp
  rw [hrhs]; change fderiv ℝ ((fun y ↦ F y i j) ∘ G) x (EuclideanSpace.single u 1) = _
  rw [fderiv_comp x (hF i j) hG, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [euclidean_eq_sum_single (fderiv ℝ G x (EuclideanSpace.single u 1))]
  rw [map_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, matrixDeriv_finProdFinEquiv]; congr 1
  have hdG : derivMatrix 1 G x w (finProdFinEquiv ((0 : Fin 1), u)) =
      fderiv ℝ (⇑(pw w) ∘ G) x (EuclideanSpace.single u 1) :=
    matrixDeriv_finProdFinEquiv (derivMatrix 0 G) x w 0 u
  rw [Matrix.submatrix_apply, id_eq, show finCongr (pow_one n_x).symm u =
      finProdFinEquiv ((0 : Fin 1), u) by ext; simp [finProdFinEquiv_apply_val]]
  refine Eq.trans ?_ hdG.symm
  rw [fderiv_comp x (pw w).differentiableAt hG, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply]; rfl

/-- Vector chain rule for `derivMatrix 1`: `(f \circ G)_x(x) = f_y(G(x)) G_x(x)`. -/
theorem derivMatrix_one_comp {n_x n_y s : ℕ}
    {G : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {f : EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin s)} {x : EuclideanSpace ℝ (Fin n_x)}
    (hG : DifferentiableAt ℝ G x) (hf : DifferentiableAt ℝ f (G x)) :
    derivMatrix 1 (f ∘ G) x =
      (derivMatrix 1 f (G x)).submatrix id (finCongr (pow_one n_y).symm) * derivMatrix 1 G x := by
  let pi : (i : Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ := EuclideanSpace.proj
  have h := matrixDeriv_comp hG (F := fun y ↦ vecToCol (f y))
    (fun i _ ↦ (pi i).differentiableAt.comp (G x) hf)
  ext i p; let u : Fin n_x := finCongr (pow_one n_x) p
  have hp : p = finProdFinEquiv ((0 : Fin 1), u) := by ext; simp [u, finProdFinEquiv_apply_val]
  have hlhs : derivMatrix 1 (f ∘ G) x i p =
      (matrixDeriv (fun y ↦ vecToCol (f y)) (G x) * flatKronecker (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ((derivMatrix 1 G x).submatrix id (finCongr (pow_one n_x).symm)))
        i (finProdFinEquiv ((0 : Fin 1), u)) := by
    rw [hp]; exact congrFun (congrFun h i) (finProdFinEquiv ((0 : Fin 1), u))
  rw [hlhs, Matrix.mul_apply (M := matrixDeriv (fun y ↦ vecToCol (f y)) (G x)),
    Matrix.mul_apply (M := (derivMatrix 1 f (G x)).submatrix id (finCongr (pow_one n_y).symm)),
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, flatKronecker_finProdFinEquiv, Matrix.one_apply, ↓reduceIte,
    one_mul, Matrix.submatrix_apply, id_eq]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [show finProdFinEquiv ((0 : Fin 1), w) = finCongr (pow_one n_y).symm w by
      ext; simp [finProdFinEquiv_apply_val],
    show finCongr (pow_one n_x).symm u = p by ext; simp [u]]; rfl

/-- Differential product rule: `d(FH) = (\partial F / \partial x')(H \otimes dx) + F \, dH`. -/
theorem matrixDifferential_mul {n_x s t q : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ}
    {H : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin t) (Fin q) ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} (dx : EuclideanSpace ℝ (Fin n_x))
    (hF : ∀ i k, DifferentiableAt ℝ (fun z ↦ F z i k) x)
    (hH : ∀ k j, DifferentiableAt ℝ (fun z ↦ H z k j) x) :
    matrixDifferential (fun z ↦ F z * H z) x dx =
      (matrixDeriv F x * flatKronecker (H x) (vecToCol dx)).submatrix
          id (finCongr (mul_one q).symm) + F x * matrixDifferential H x dx := by
  rw [matrixDifferential_def, matrixDeriv_mul hF hH, Matrix.add_mul, Matrix.mul_assoc,
    flatKronecker_mul_flatKronecker, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  ext i j; simp [matrixDifferential_def, Matrix.mul_apply]

/-- Leibniz form of the differential product rule: `d(FH) = (dF) H + F (dH)`. -/
theorem matrixDifferential_mul_leibniz {n_x s t q : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ}
    {H : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin t) (Fin q) ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} (dx : EuclideanSpace ℝ (Fin n_x))
    (hF : ∀ i k, DifferentiableAt ℝ (fun z ↦ F z i k) x)
    (hH : ∀ k j, DifferentiableAt ℝ (fun z ↦ H z k j) x) :
    matrixDifferential (fun z ↦ F z * H z) x dx =
      matrixDifferential F x dx * H x + F x * matrixDifferential H x dx := by
  ext i j; rw [matrixDifferential_apply, show (fun z ↦ (F z * H z) i j) =
      fun z ↦ ∑ k, F z i k * H z k j from funext fun _ ↦ Matrix.mul_apply,
    fderiv_fun_sum fun k _ ↦ (hF i k).fun_mul (hH k j), FunLike.coe_sum, Finset.sum_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [matrixDifferential_apply, matrixDifferential_apply, fderiv_fun_mul (hF i k) (hH k j),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Differential Kronecker product rule in matrix-derivative form:
`d(F \otimes H) = (F \otimes (\partial H / \partial x') +
((\partial F / \partial x') \otimes H)(I_t \otimes K_{n_x, q}))(I_{t q} \otimes dx)`. -/
theorem matrixDifferential_flatKronecker {n_x s t p q : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ}
    {H : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin p) (Fin q) ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} (dx : EuclideanSpace ℝ (Fin n_x))
    (hF : ∀ i j, DifferentiableAt ℝ (fun z ↦ F z i j) x)
    (hH : ∀ i' j', DifferentiableAt ℝ (fun z ↦ H z i' j') x) :
    matrixDifferential (fun z ↦ flatKronecker (F z) (H z)) x dx =
      (((flatKronecker (F x) (matrixDeriv H x)).submatrix id (finCongr (mul_assoc t q n_x)) +
        ((flatKronecker (matrixDeriv F x) (H x)).submatrix id
            (finCongr (mul_assoc t n_x q).symm) *
          flatKronecker (1 : Matrix (Fin t) (Fin t) ℝ) (commutationMatrix n_x q)).submatrix
          id (finCongr (mul_assoc t q n_x))) *
        flatKronecker (1 : Matrix (Fin (t * q)) (Fin (t * q)) ℝ) (vecToCol dx)).submatrix
        id (finCongr (mul_one (t * q)).symm) := by
  rw [matrixDifferential_def, matrixDeriv_flatKronecker hF hH]

/-- Leibniz form of the differential Kronecker product rule:
`d(F \otimes H) = F \otimes dH + dF \otimes H`. -/
theorem matrixDifferential_flatKronecker_leibniz {n_x s t p q : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ}
    {H : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin p) (Fin q) ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} (dx : EuclideanSpace ℝ (Fin n_x))
    (hF : ∀ i j, DifferentiableAt ℝ (fun z ↦ F z i j) x)
    (hH : ∀ i' j', DifferentiableAt ℝ (fun z ↦ H z i' j') x) :
    matrixDifferential (fun z ↦ flatKronecker (F z) (H z)) x dx =
      flatKronecker (F x) (matrixDifferential H x dx) +
        flatKronecker (matrixDifferential F x dx) (H x) := by
  ext row col; obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective row
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective col
  rw [matrixDifferential_apply, show (fun z ↦ flatKronecker (F z) (H z) (finProdFinEquiv (i, i'))
      (finProdFinEquiv (j, j'))) = fun z ↦ F z i j * H z i' j' from
      funext fun z ↦ flatKronecker_finProdFinEquiv (F z) (H z) i i' j j',
    fderiv_fun_mul (hF i j) (hH i' j'), add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Matrix.add_apply, flatKronecker_finProdFinEquiv, flatKronecker_finProdFinEquiv,
    matrixDifferential_apply, matrixDifferential_apply]; ring

/-- Differential chain rule:
`d(F \circ G) = (\partial F / \partial y')(G(x)) (I_t \otimes (\partial G / \partial x')(x) dx)`
and equals `dF(G(x))(DG(x)(dx))`. -/
theorem matrixDifferential_comp {n_x n_y s t : ℕ}
    {G : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {F : EuclideanSpace ℝ (Fin n_y) → Matrix (Fin s) (Fin t) ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} (dx : EuclideanSpace ℝ (Fin n_x))
    (hG : DifferentiableAt ℝ G x) (hF : ∀ i j, DifferentiableAt ℝ (fun y ↦ F y i j) (G x)) :
    matrixDifferential (F ∘ G) x dx =
        (matrixDeriv F (G x) * flatKronecker (1 : Matrix (Fin t) (Fin t) ℝ)
          ((derivMatrix 1 G x).submatrix id (finCongr (pow_one n_x).symm) *
            vecToCol dx)).submatrix id (finCongr (mul_one t).symm) ∧
      matrixDifferential (F ∘ G) x dx = matrixDifferential F (G x) (fderiv ℝ G x dx) := by
  have h1 : matrixDifferential (F ∘ G) x dx =
      (matrixDeriv F (G x) * flatKronecker (1 : Matrix (Fin t) (Fin t) ℝ)
        ((derivMatrix 1 G x).submatrix id (finCongr (pow_one n_x).symm) *
          vecToCol dx)).submatrix id (finCongr (mul_one t).symm) := by
    rw [matrixDifferential_def, matrixDeriv_comp hG hF, Matrix.mul_assoc,
      flatKronecker_mul_flatKronecker, Matrix.mul_one]
  refine ⟨h1, h1.trans ?_⟩
  obtain ⟨hd1, hd2⟩ := first_order_differential hG dx
  rw [← hd1, hd2, ← matrixDifferential_def]

/-! ### Small-Index Multivariate Partial Bell Polynomials and Non-Recurrence -/

private lemma iteratedLexKronecker_fin_one {r c : Fin 1 → ℕ}
    (M : (s : Fin 1) → Matrix (Fin (r s)) (Fin (c s)) ℝ) :
    Matrix.iteratedLexKronecker M =
      (M 0).submatrix (finCongr (Fin.prod_univ_one r)) (finCongr (Fin.prod_univ_one c)) := by
  ext i j; obtain ⟨u, rfl⟩ := (Matrix.lexMultiIndexEquiv r).surjective i
  obtain ⟨v, rfl⟩ := (Matrix.lexMultiIndexEquiv c).surjective j
  rw [Matrix.iteratedLexKronecker_apply_lex, Fin.prod_univ_one, Matrix.submatrix_apply,
    show finCongr (Fin.prod_univ_one r) (Matrix.lexMultiIndexEquiv r u) = u 0 by
      ext; simp [Matrix.lexMultiIndexEquiv_val],
    show finCongr (Fin.prod_univ_one c) (Matrix.lexMultiIndexEquiv c v) = v 0 by
      ext; simp [Matrix.lexMultiIndexEquiv_val]]

private lemma mvPartialBellPoly_singleton {n_x n_y n k : ℕ} (j₀ : Fin (n + 1 - k) → ℕ)
    (hsing : bellMultiIndices n k = {j₀})
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) :
    mvPartialBellPoly g x n k =
      bellAlphaCoeff n j₀ • mvPartialBellBase g x n k j₀ (by simp [hsing]) := by
  rw [mvPartialBellPoly_def]
  have hmem : j₀ ∈ bellMultiIndices n k := by simp [hsing]
  rw [show (bellMultiIndices n k).attach = {⟨j₀, hmem⟩} by ext ⟨j, hj⟩; simpa [hsing] using hj,
    Finset.sum_singleton]

private lemma bellMultiIndices_one_one : bellMultiIndices 1 1 = {fun _ ↦ 1} := by
  ext j; rw [mem_bellMultiIndices, Finset.mem_singleton]
  refine ⟨fun ⟨hk, _⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  change ∑ l : Fin 1, j l = 1 at hk; rw [Fin.sum_univ_one] at hk
  ext (l : Fin 1); rw [Subsingleton.elim l 0, hk]

private lemma bellMultiIndices_two_one : bellMultiIndices 2 1 = {![0, 1]} := by
  ext j; rw [mem_bellMultiIndices, Finset.mem_singleton]
  refine ⟨fun ⟨hk, hn⟩ ↦ ?_, fun h ↦ ?_⟩
  · change ∑ l : Fin 2, j l = 1 at hk; change ∑ l : Fin 2, (l.val + 1) * j l = 2 at hn
    rw [Fin.sum_univ_two] at hk hn; simp only [Fin.val_zero, Fin.val_one] at hn
    ext (l : Fin 2); fin_cases l <;> simp <;> omega
  · subst h; change (∑ l : Fin 2, (![0, 1] : Fin 2 → ℕ) l = 1) ∧
      (∑ l : Fin 2, (l.val + 1) * (![0, 1] : Fin 2 → ℕ) l = 2); simp [Fin.sum_univ_two]

private lemma bellMultiIndices_three_two : bellMultiIndices 3 2 = {![1, 1]} := by
  ext j; rw [mem_bellMultiIndices, Finset.mem_singleton]
  refine ⟨fun ⟨hk, hn⟩ ↦ ?_, fun h ↦ ?_⟩
  · change ∑ l : Fin 2, j l = 2 at hk; change ∑ l : Fin 2, (l.val + 1) * j l = 3 at hn
    rw [Fin.sum_univ_two] at hk hn; simp only [Fin.val_zero, Fin.val_one] at hn
    ext (l : Fin 2); fin_cases l <;> simp <;> omega
  · subst h; change (∑ l : Fin 2, (![1, 1] : Fin 2 → ℕ) l = 2) ∧
      (∑ l : Fin 2, (l.val + 1) * (![1, 1] : Fin 2 → ℕ) l = 3); simp [Fin.sum_univ_two]

/-- Evaluation `\mathbf{B}^g_{1, 1}(x) = g_x(x)` up to the `n_y^1 = n_y` row cast. -/
theorem mvPartialBellPoly_one_one {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) :
    mvPartialBellPoly g x 1 1 = (derivMatrix 1 g x).submatrix (finCongr (pow_one n_y)) id := by
  rw [mvPartialBellPoly_singleton _ bellMultiIndices_one_one,
    show bellAlphaCoeff 1 (fun _ : Fin (1 + 1 - 1) ↦ 1) = 1 by simp [bellAlphaCoeff_def],
    one_smul, mvPartialBellBase_def, iteratedLexKronecker_fin_one]
  have hfl : bellFactorList (fun _ : Fin (1 + 1 - 1) ↦ 1) = [1] := by decide
  ext i j; simp only [Matrix.submatrix_apply, id_eq]
  rw [show finCongr (Fin.prod_univ_one _) (finCongr (Fin.prod_const 1 n_y).symm i) =
    finCongr (pow_one n_y) i by ext; simp]
  exact derivMatrix_congr_order (by rw [bellFactorOrder_def]; simp [hfl]) g x _ _ j (by simp)

/-- Evaluation `\mathbf{B}^g_{2, 1}(x) = g_{x^2}(x)` up to the `n_y^1 = n_y` row cast. -/
theorem mvPartialBellPoly_two_one {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) :
    mvPartialBellPoly g x 2 1 = (derivMatrix 2 g x).submatrix (finCongr (pow_one n_y)) id := by
  rw [mvPartialBellPoly_singleton _ bellMultiIndices_two_one,
    show bellAlphaCoeff 2 (![0, 1] : Fin (2 + 1 - 1) → ℕ) = 1 by
      rw [bellAlphaCoeff_def, Fin.prod_univ_two]; norm_num,
    one_smul, mvPartialBellBase_def, iteratedLexKronecker_fin_one]
  have hfl : bellFactorList (![0, 1] : Fin (2 + 1 - 1) → ℕ) = [2] := by decide
  ext i j; simp only [Matrix.submatrix_apply, id_eq]
  rw [show finCongr (Fin.prod_univ_one _) (finCongr (Fin.prod_const 1 n_y).symm i) =
    finCongr (pow_one n_y) i by ext; simp]
  exact derivMatrix_congr_order (by rw [bellFactorOrder_def]; simp [hfl]) g x _ _ j (by simp)

/-- Evaluation `\mathbf{B}^g_{3, 2}(x) = 3 (g_x(x) \otimes g_{x^2}(x))` up to index casts
`n_y^2 = n_y * n_y` and `n_x^3 = n_x^1 * n_x^2`. -/
theorem mvPartialBellPoly_three_two {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) :
    mvPartialBellPoly g x 3 2 =
      (3 : ℝ) • (flatKronecker (derivMatrix 1 g x) (derivMatrix 2 g x)).submatrix
        (finCongr (sq n_y)) (finCongr (by ring : n_x ^ 3 = n_x ^ 1 * n_x ^ 2)) := by
  rw [mvPartialBellPoly_singleton _ bellMultiIndices_three_two]
  have hmem : (![1, 1] : Fin (3 + 1 - 2) → ℕ) ∈ bellMultiIndices 3 2 := by
    simp [bellMultiIndices_three_two]
  have hfl : bellFactorList (![1, 1] : Fin (3 + 1 - 2) → ℕ) = [1, 2] := by decide
  have hord0 : bellFactorOrder (n := 3) (k := 2) (![1, 1] : Fin (3 + 1 - 2) → ℕ) hmem 0 = 1 := by
    rw [bellFactorOrder_def]; simp [hfl]
  have hord1 : bellFactorOrder (n := 3) (k := 2) (![1, 1] : Fin (3 + 1 - 2) → ℕ) hmem 1 = 2 := by
    rw [bellFactorOrder_def]; simp [hfl]
  rw [show bellAlphaCoeff 3 (![1, 1] : Fin (3 + 1 - 2) → ℕ) = 3 by
    rw [bellAlphaCoeff_def, Fin.prod_univ_two]; norm_num]; congr 1
  change mvPartialBellBase g x 3 2 (![1, 1] : Fin (3 + 1 - 2) → ℕ) hmem = _
  rw [mvPartialBellBase_def]; ext r c
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.iteratedLexKronecker_fin_two,
    flatKronecker_def, Matrix.submatrix_apply,
    show finCongr (Fin.prod_univ_two fun _ : Fin 2 ↦ n_y)
      (finCongr (Fin.prod_const 2 n_y).symm r) = finCongr (sq n_y) r by ext; simp]
  let p1 := finProdFinEquiv.symm
    (finCongr (Fin.prod_univ_two fun s : Fin 2 ↦ n_x ^ bellFactorOrder (n := 3) (k := 2) ![1, 1]
      hmem s) (finCongr (prod_pow_bellFactorOrder (n := 3) (k := 2) n_x ![1, 1] hmem).symm c))
  let p2 := finProdFinEquiv.symm (finCongr (by ring : n_x ^ 3 = n_x ^ 1 * n_x ^ 2) c)
  change (derivMatrix (bellFactorOrder (n := 3) (k := 2) ![1, 1] hmem 0) g x ⊗ₖ
      derivMatrix (bellFactorOrder (n := 3) (k := 2) ![1, 1] hmem 1) g x) _ p1 =
    (derivMatrix 1 g x ⊗ₖ derivMatrix 2 g x) _ p2
  rw [Matrix.kronecker_apply, Matrix.kronecker_apply]
  have hp1_val : (finProdFinEquiv p1).val = c.val := by
    simp only [p1, finProdFinEquiv.apply_symm_apply, finCongr_apply, Fin.val_cast]
  have hp2_val : (finProdFinEquiv p2).val = c.val := by
    simp only [p2, finProdFinEquiv.apply_symm_apply, finCongr_apply, Fin.val_cast]
  let a1 : ℕ := p1.1.val; let b1 : ℕ := p1.2.val
  have hpow1 : n_x ^ bellFactorOrder (n := 3) (k := 2) ![1, 1] hmem 1 = n_x ^ 2 :=
    congrArg (n_x ^ ·) hord1
  have hv1 : c.val = (n_x ^ 2) * a1 + b1 := by
    have h0 : b1 + n_x ^ bellFactorOrder (n := 3) (k := 2) ![1, 1] hmem 1 * a1 = c.val := by
      simpa [a1, b1, finProdFinEquiv_apply_val] using hp1_val
    rw [hpow1] at h0; omega
  have hlt1 : b1 < n_x ^ 2 := hpow1 ▸ p1.2.isLt
  have hv2 : c.val = (n_x ^ 2) * p2.1.val + p2.2.val := by
    rw [← hp2_val, finProdFinEquiv_apply_val]; ring
  have ha : a1 = p2.1.val := by
    rw [← show c.val / (n_x ^ 2) = a1 by
        rw [hv1, Nat.mul_add_div (Nat.zero_lt_of_lt hlt1), Nat.div_eq_of_lt hlt1, Nat.add_zero],
      hv2, Nat.mul_add_div (Nat.zero_lt_of_lt p2.2.isLt), Nat.div_eq_of_lt p2.2.isLt,
      Nat.add_zero]
  have hb : b1 = p2.2.val := by
    rw [← show c.val % (n_x ^ 2) = b1 by rw [hv1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1],
      hv2, Nat.mul_add_mod, Nat.mod_eq_of_lt p2.2.isLt]
  exact congrArg₂ (· * ·) (derivMatrix_congr_order hord0 g x _ p1.1 p2.1 ha)
    (derivMatrix_congr_order hord1 g x _ p1.2 p2.2 hb)

/-- Smooth polynomial witness `g : ℝ^2 → ℝ^2` showing that the naive non-commuted recurrence
`\mathbf{B}^g_{3, 2}(x) = \mathbf{B}^g_{2, 1}(x) \otimes g_x(x) +
2 (\mathbf{B}^g_{1, 1}(x) \otimes g_{x^2}(x))` fails due to non-commutativity of the Kronecker
product. -/
theorem exists_mvPartialBellPoly_three_two_ne_naive_recurrence :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ⊤ g ∧
      mvPartialBellPoly g x 3 2 ≠
        (flatKronecker (mvPartialBellPoly g x 2 1) (derivMatrix 1 g x)).submatrix
          (finCongr (by norm_num : 2 ^ 2 = 2 ^ 1 * 2))
          (finCongr (by norm_num : 2 ^ 3 = 2 ^ 2 * 2 ^ 1)) +
        (2 : ℝ) • (flatKronecker (mvPartialBellPoly g x 1 1) (derivMatrix 2 g x)).submatrix
          (finCongr (by norm_num : 2 ^ 2 = 2 ^ 1 * 2))
          (finCongr (by norm_num : 2 ^ 3 = 2 ^ 1 * 2 ^ 2)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ p0 z • e0 + (p0 z ^ 2) • e1
  refine ⟨g, 0,
    (p0.contDiff.smul contDiff_const).add ((p0.contDiff.pow 2).smul contDiff_const), ?_⟩
  have hg0 : (fun z ↦ derivMatrix 0 g z 0 0) = p0 := by ext z; simp [g, e0, e1, p0]
  have hg1 : (fun z ↦ derivMatrix 0 g z 1 0) = fun z ↦ p0 z ^ 2 := by ext z; simp [g, e0, e1, p0]
  have hd1_00 : derivMatrix 1 g 0 0 ⟨0, by decide⟩ = 1 := by
    rw [derivMatrix_succ,
      show (⟨0, by decide⟩ : Fin (2 ^ 1)) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)) from rfl,
      matrixDeriv_finProdFinEquiv, hg0, p0.fderiv]; simp [p0]
  have hd2_00 : derivMatrix 2 g 0 0 ⟨0, by decide⟩ = 0 := by
    have hconst : (fun z ↦ derivMatrix 1 g z 0 (finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)))) =
        Function.const _ (1 : ℝ) := by
      ext z; rw [derivMatrix_succ, matrixDeriv_finProdFinEquiv, hg0, p0.fderiv]; simp [p0]
    rw [derivMatrix_succ, show (⟨0, by decide⟩ : Fin (2 ^ 2)) =
      finProdFinEquiv (finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)), (0 : Fin 2)) from rfl,
      matrixDeriv_finProdFinEquiv, hconst, fderiv_const]; rfl
  have hd2_10 : derivMatrix 2 g 0 1 ⟨0, by decide⟩ = 2 := by
    have hlin : (fun z ↦ derivMatrix 1 g z 1 (finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)))) =
        fun z ↦ 2 * p0 z := by
      ext z; have hd : HasFDerivAt (fun w ↦ p0 w ^ 2) ((2 * p0 z) • p0) z := by
        convert (p0.hasFDerivAt (x := z)).pow 2 using 1; ext v; simp [smul_eq_mul]
      rw [derivMatrix_succ, matrixDeriv_finProdFinEquiv, hg1, hd.fderiv, smul_apply, smul_eq_mul]
      simp [p0]
    rw [derivMatrix_succ, show (⟨0, by decide⟩ : Fin (2 ^ 2)) =
      finProdFinEquiv (finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)), (0 : Fin 2)) from rfl,
      matrixDeriv_finProdFinEquiv, hlin, fderiv_const_mul p0.differentiableAt, p0.fderiv]
    simp [p0]
  intro heq; have h10 := congrFun (congrFun heq ⟨1, by decide⟩) ⟨0, by decide⟩
  rw [mvPartialBellPoly_three_two, mvPartialBellPoly_two_one, mvPartialBellPoly_one_one] at h10
  change 3 * flatKronecker (derivMatrix 1 g 0) (derivMatrix 2 g 0)
        (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))
        (finProdFinEquiv ((⟨0, by decide⟩ : Fin (2 ^ 1)), (⟨0, by decide⟩ : Fin (2 ^ 2)))) =
      flatKronecker ((derivMatrix 2 g 0).submatrix (finCongr (pow_one 2)) id) (derivMatrix 1 g 0)
        (finProdFinEquiv ((⟨0, by decide⟩ : Fin (2 ^ 1)), (1 : Fin 2)))
        (finProdFinEquiv ((⟨0, by decide⟩ : Fin (2 ^ 2)), (⟨0, by decide⟩ : Fin (2 ^ 1)))) +
      2 * flatKronecker ((derivMatrix 1 g 0).submatrix (finCongr (pow_one 2)) id)
        (derivMatrix 2 g 0) (finProdFinEquiv ((⟨0, by decide⟩ : Fin (2 ^ 1)), (1 : Fin 2)))
        (finProdFinEquiv ((⟨0, by decide⟩ : Fin (2 ^ 1)), (⟨0, by decide⟩ : Fin (2 ^ 2)))) at h10
  rw [flatKronecker_finProdFinEquiv, flatKronecker_finProdFinEquiv,
    flatKronecker_finProdFinEquiv] at h10
  change 3 * (derivMatrix 1 g 0 0 ⟨0, by decide⟩ * derivMatrix 2 g 0 1 ⟨0, by decide⟩) =
      derivMatrix 2 g 0 0 ⟨0, by decide⟩ * derivMatrix 1 g 0 1 ⟨0, by decide⟩ +
      2 * (derivMatrix 1 g 0 0 ⟨0, by decide⟩ * derivMatrix 2 g 0 1 ⟨0, by decide⟩) at h10
  rw [hd1_00, hd2_10, hd2_00, zero_mul] at h10; linarith

end Papers.arxiv_2312_10491
