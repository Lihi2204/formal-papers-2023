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
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Kronecker Shuffle Matrices and Multivariate Partial Bell Base Order Invariance

This module formalizes Section 4 of Evers and Kontny (`arXiv:2312.10491v1`) under standard
Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

* Binary `commutationMatrix` identities, `shuffleMatrix_eq_kroneckerPermMatrix` bridging
  `shuffleMatrix` to `Matrix.kroneckerPermMatrix`, D'Angeli--Donno Kronecker commutation
  (`dangeli_kronecker_comm`), and shuffle orthogonality (`dangeli_shuffle_inv_mul`,
  `mul_dangeli_shuffle_inv`).
* Kronecker-power shuffle invariance (`rowKroneckerPow_mul_uniformShuffleMatrix`,
  `shuffleMatrix_mul_colKroneckerPow`), partial Bell base examples and non-commutativity
  (`mvPartialBellBase_three_two`, `flatKronecker_derivMatrix_mvPartialBellBase_three_two`,
  `exists_mvPartialBellBase_ne_perm`), order invariance
  (`mul_mvPartialBellBasePerm_mul_of_invariant`, `order_invariance_mvPartialBellBase`), and the
  first multivariate partial Bell recurrence (`mul_mvPartialBellPoly_recurrence_one_of_invariant`,
  `mvPartialBellPoly_recurrence_one`).

## Source correspondence

* Section 4, Theorem 2, Corollary 1,
  Lemma 2, Example 1, Theorem 3, and
  Proposition 1 i).

## Formalization Notes

* Section 4 commutation list item 1 writes `K_{mn} = K_{nm}` without the transpose prime;
  `transpose_commutationMatrix` proves `(K_{m,n})ᵀ = K_{n,m}`, while
  `commutationMatrix_two_three_ne_swap` exhibits `K_{2,3} ≠ K_{3,2}`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10491

open scoped Matrix Kronecker

/-! ### Commutation Matrices and D'Angeli--Donno Shuffle Matrices -/

/-- Two-sided multiplication by flattened commutation matrices reverses `flatKronecker`. -/
theorem commutationMatrix_mul_flatKronecker_mul {r₁ c₁ r₂ c₂ : ℕ}
    (A₁ : Matrix (Fin r₁) (Fin c₁) ℝ) (A₂ : Matrix (Fin r₂) (Fin c₂) ℝ) :
    commutationMatrix r₂ r₁ * flatKronecker A₁ A₂ * commutationMatrix c₁ c₂ =
      flatKronecker A₂ A₁ := by
  rw [commutationMatrix_def, flatKronecker_def, Matrix.submatrix_mul_equiv,
    commutationMatrix_def, Matrix.submatrix_mul_equiv]
  change (Matrix.kroneckerComm ℝ (Fin r₂) (Fin r₁) * (A₁ ⊗ₖ A₂) *
    Matrix.kroneckerComm ℝ (Fin c₁) (Fin c₂)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm = flatKronecker A₂ A₁
  rw [Matrix.kroneckerComm_mul_kronecker_mul, flatKronecker_def]; rfl

/-- Transposing `commutationMatrix m n` swaps the dimension arguments `m` and `n`. -/
@[simp]
theorem transpose_commutationMatrix (m n : ℕ) :
    (commutationMatrix m n)ᵀ = commutationMatrix n m := by
  rw [commutationMatrix_def, commutationMatrix_def, Matrix.transpose_submatrix,
    Matrix.transpose_kroneckerComm]

/-- Multiplying `commutationMatrix m n` by `commutationMatrix n m` yields the identity matrix. -/
@[simp]
theorem commutationMatrix_mul_swap (m n : ℕ) :
    commutationMatrix m n * commutationMatrix n m = 1 := by
  rw [commutationMatrix_def, commutationMatrix_def, Matrix.submatrix_mul_equiv,
    Matrix.kroneckerComm_mul_self_swap, Matrix.submatrix_one_equiv]

/-- Orthogonality of `commutationMatrix m n`: `K_{m,n} K_{m,n}ᵀ = I_{mn}`. -/
theorem commutationMatrix_mul_transpose (m n : ℕ) :
    commutationMatrix m n * (commutationMatrix m n)ᵀ = 1 := by
  rw [transpose_commutationMatrix, commutationMatrix_mul_swap]

/-- Left trivial dimension identity `K_{1,n} = I_n` up to canonical `Fin` casts. -/
theorem commutationMatrix_one_left (n : ℕ) :
    (commutationMatrix 1 n).submatrix
      (finCongr (one_mul n).symm) (finCongr (mul_one n).symm) = 1 := by
  ext i j
  have hi : finProdFinEquiv ((0 : Fin 1), i) = finCongr (one_mul n).symm i := by
    ext; simp [finProdFinEquiv_apply_val]
  have hj : finProdFinEquiv (j, (0 : Fin 1)) = finCongr (mul_one n).symm j := by
    ext; simp [finProdFinEquiv_apply_val]
  rw [commutationMatrix_def, Matrix.submatrix_apply, Matrix.submatrix_apply, ← hi, ← hj,
    finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply,
    Matrix.kroneckerComm_apply, Matrix.one_apply]; simp

/-- Right trivial dimension identity `K_{n,1} = I_n` up to canonical `Fin` casts. -/
theorem commutationMatrix_one_right (n : ℕ) :
    (commutationMatrix n 1).submatrix
      (finCongr (mul_one n).symm) (finCongr (one_mul n).symm) = 1 := by
  rw [← transpose_commutationMatrix, ← Matrix.transpose_submatrix, commutationMatrix_one_left,
    Matrix.transpose_one]

/-- Exact identification of the D'Angeli--Donno shuffle matrix `shuffleMatrix r σ` with
`Matrix.kroneckerPermMatrix r σ.symm ℝ`. -/
theorem shuffleMatrix_eq_kroneckerPermMatrix {m : ℕ} (r : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    shuffleMatrix r σ = Matrix.kroneckerPermMatrix r σ.symm ℝ := by
  ext p q
  obtain ⟨u, rfl⟩ := (Matrix.lexMultiIndexEquiv (fun s ↦ r (σ.symm s))).surjective p
  obtain ⟨v, rfl⟩ := (Matrix.lexMultiIndexEquiv r).surjective q
  rw [shuffleMatrix_def, Matrix.sum_apply, Matrix.kroneckerPermMatrix_apply,
    Finset.sum_eq_single v]
  · rw [Matrix.iteratedLexKronecker_apply_lex]
    have hprod : (∏ s : Fin m, Matrix.single (v (σ.symm s)) (v s) (1 : ℝ) (u s) (v s)) =
        if u = fun s ↦ v (σ.symm s) then 1 else 0 := by
      by_cases huv : u = fun s ↦ v (σ.symm s)
      · subst huv; simp
      · simp only [huv, ↓reduceIte]
        obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp huv
        exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Ne.symm hs₀])
    rw [hprod]; refine if_congr ?_ rfl rfl
    rw [← Equiv.eq_symm_apply, Matrix.lexPermEquiv_symm_lexMultiIndexEquiv,
      EmbeddingLike.apply_eq_iff_eq]
  · intro i _ hiv; rw [Matrix.iteratedLexKronecker_apply_lex]
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hiv
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])
  · exact fun hv ↦ absurd (Finset.mem_univ v) hv

/-- Transpose of `shuffleMatrix r σ` equals the inverse-permutation shuffle matrix on permuted
mode dimensions up to the canonical row-index cast. -/
theorem transpose_shuffleMatrix {m : ℕ} (r : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    (shuffleMatrix r σ)ᵀ =
      (shuffleMatrix (fun s ↦ r (σ.symm s)) σ.symm).submatrix
        (finCongr (Finset.prod_congr rfl fun s _ ↦ (congrArg r (σ.symm_apply_apply s)).symm))
        id := by
  rw [shuffleMatrix_eq_kroneckerPermMatrix, shuffleMatrix_eq_kroneckerPermMatrix,
    Matrix.transpose_kroneckerPermMatrix]; rfl

private lemma dep_fin_val_congr {m : ℕ} {n : Fin m → ℕ} (u : (s : Fin m) → Fin (n s))
    {a b : Fin m} (h : a = b) : (u a).val = (u b).val := by subst h; rfl

/-- Commutation of `m`-fold Kronecker products via D'Angeli--Donno shuffle matrices:
`L * (A_0 ⊗ ⋯ ⊗ A_{m-1}) * R = A_{σ⁻¹(0)} ⊗ ⋯ ⊗ A_{σ⁻¹(m-1)}`. -/
theorem dangeli_kronecker_comm {m : ℕ} (r c : Fin m → ℕ)
    (A : (i : Fin m) → Matrix (Fin (r i)) (Fin (c i)) ℝ) (σ : Equiv.Perm (Fin m)) :
    shuffleMatrix r σ * Matrix.iteratedLexKronecker A *
        (shuffleMatrix (fun s ↦ c (σ.symm s)) σ.symm).submatrix
          (finCongr (Finset.prod_congr rfl fun s _ ↦ (congrArg c (σ.symm_apply_apply s)).symm))
          id =
      Matrix.iteratedLexKronecker (fun s ↦ A (σ.symm s)) := by
  rw [← transpose_shuffleMatrix, shuffleMatrix_eq_kroneckerPermMatrix,
    shuffleMatrix_eq_kroneckerPermMatrix]
  ext p q
  obtain ⟨u, rfl⟩ := (Matrix.lexMultiIndexEquiv (fun s ↦ r (σ.symm s))).surjective p
  obtain ⟨v, rfl⟩ := (Matrix.lexMultiIndexEquiv (fun s ↦ c (σ.symm s))).surjective q
  let i : (s : Fin m) → Fin (r s) :=
    fun s ↦ finCongr (congrArg r (σ.symm_apply_apply s)) (u (σ s))
  let j : (s : Fin m) → Fin (c s) :=
    fun s ↦ finCongr (congrArg c (σ.symm_apply_apply s)) (v (σ s))
  have hi_symm : (fun s ↦ i (σ.symm s)) = u :=
    funext fun s ↦ Fin.ext (dep_fin_val_congr u (σ.apply_symm_apply s))
  have hj_symm : (fun s ↦ j (σ.symm s)) = v :=
    funext fun s ↦ Fin.ext (dep_fin_val_congr v (σ.apply_symm_apply s))
  have hp : Matrix.lexPermEquiv r σ.symm (Matrix.lexMultiIndexEquiv _ u) =
      Matrix.lexMultiIndexEquiv r i := by
    rw [← Equiv.eq_symm_apply, Matrix.lexPermEquiv_symm_lexMultiIndexEquiv, hi_symm]
  have hq : Matrix.lexPermEquiv c σ.symm (Matrix.lexMultiIndexEquiv _ v) =
      Matrix.lexMultiIndexEquiv c j := by
    rw [← Equiv.eq_symm_apply, Matrix.lexPermEquiv_symm_lexMultiIndexEquiv, hj_symm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerPermMatrix_apply, hp, hq,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.iteratedLexKronecker_apply_lex]
  rw [← Equiv.Perm.prod_comp σ.symm Finset.univ _ (by simp)]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [congrFun hi_symm s, congrFun hj_symm s]

/-- Left inverse identity for D'Angeli--Donno shuffle matrices. -/
theorem dangeli_shuffle_inv_mul {m : ℕ} (r : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    (shuffleMatrix (fun s ↦ r (σ.symm s)) σ.symm).submatrix
        (finCongr (Finset.prod_congr rfl fun s _ ↦ (congrArg r (σ.symm_apply_apply s)).symm)) id *
      shuffleMatrix r σ = 1 := by
  rw [← transpose_shuffleMatrix, shuffleMatrix_eq_kroneckerPermMatrix,
    Matrix.transpose_mul_kroneckerPermMatrix]

/-- Right inverse identity for D'Angeli--Donno shuffle matrices. -/
theorem mul_dangeli_shuffle_inv {m : ℕ} (r : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    shuffleMatrix r σ *
      (shuffleMatrix (fun s ↦ r (σ.symm s)) σ.symm).submatrix
        (finCongr (Finset.prod_congr rfl fun s _ ↦ (congrArg r (σ.symm_apply_apply s)).symm))
        id = 1 := by
  rw [← transpose_shuffleMatrix, shuffleMatrix_eq_kroneckerPermMatrix,
    Matrix.kroneckerPermMatrix_mul_transpose]

/-- The uniform shuffle matrix of the identity permutation is the identity matrix. -/
@[simp]
theorem uniformShuffleMatrix_one (n m : ℕ) : uniformShuffleMatrix n m 1 = 1 := by
  have hsub : shuffleMatrix (fun _ : Fin m ↦ n) 1 = 1 := by
    rw [shuffleMatrix_eq_kroneckerPermMatrix]
    exact Matrix.kroneckerPermMatrix_one (fun _ : Fin m ↦ n) ℝ
  rw [uniformShuffleMatrix_def, hsub, Matrix.submatrix_one_equiv]

/-- Transposing `uniformShuffleMatrix n m σ` inverts the permutation `σ`. -/
@[simp]
theorem transpose_uniformShuffleMatrix (n m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (uniformShuffleMatrix n m σ)ᵀ = uniformShuffleMatrix n m σ.symm := by
  rw [uniformShuffleMatrix_def, uniformShuffleMatrix_def, Matrix.transpose_submatrix,
    transpose_shuffleMatrix]; rfl

/-- Covariant group homomorphism law for `uniformShuffleMatrix`. -/
theorem uniformShuffleMatrix_mul (n m : ℕ) (τ σ : Equiv.Perm (Fin m)) :
    uniformShuffleMatrix n m τ * uniformShuffleMatrix n m σ =
      uniformShuffleMatrix n m (τ * σ) := by
  rw [uniformShuffleMatrix_def, uniformShuffleMatrix_def, Matrix.submatrix_mul_equiv,
    shuffleMatrix_eq_kroneckerPermMatrix, shuffleMatrix_eq_kroneckerPermMatrix]
  have hmul := Matrix.kroneckerPermMatrix_mul_kroneckerPermMatrix
    (fun _ : Fin m ↦ n) σ.symm τ.symm ℝ
  change Matrix.kroneckerPermMatrix (fun _ : Fin m ↦ n) τ.symm ℝ *
      Matrix.kroneckerPermMatrix (fun _ : Fin m ↦ n) σ.symm ℝ =
      (Matrix.kroneckerPermMatrix (fun _ : Fin m ↦ n) (τ * σ).symm ℝ).submatrix
        (Equiv.refl _) id at hmul
  rw [Equiv.coe_refl, Matrix.submatrix_id_id] at hmul
  rw [hmul, ← shuffleMatrix_eq_kroneckerPermMatrix, ← uniformShuffleMatrix_def]

/-! ### Kronecker-Power Shuffle Invariance, Base Examples, and Order Invariance -/

private theorem iteratedLexKronecker_succ {d : ℕ} {r c : Fin (d + 1) → ℕ}
    (B : (s : Fin (d + 1)) → Matrix (Fin (r s)) (Fin (c s)) ℝ) :
    Matrix.iteratedLexKronecker B =
      (flatKronecker (B 0) (Matrix.iteratedLexKronecker fun s : Fin d ↦ B s.succ)).submatrix
        (finCongr (Fin.prod_univ_succ r)) (finCongr (Fin.prod_univ_succ c)) := by
  ext p q
  obtain ⟨i, rfl⟩ := (Matrix.lexMultiIndexEquiv r).surjective p
  obtain ⟨j, rfl⟩ := (Matrix.lexMultiIndexEquiv c).surjective q
  rw [Matrix.iteratedLexKronecker_apply_lex, Fin.prod_univ_succ, Matrix.submatrix_apply,
    Matrix.lexMultiIndexEquiv_succ, Matrix.lexMultiIndexEquiv_succ]
  have hr : finCongr (Fin.prod_univ_succ r) (finCongr (Fin.prod_univ_succ r).symm
      (finProdFinEquiv (i 0, Matrix.lexMultiIndexEquiv _ fun s ↦ i s.succ))) =
      finProdFinEquiv (i 0, Matrix.lexMultiIndexEquiv _ fun s ↦ i s.succ) := by ext; simp
  have hc : finCongr (Fin.prod_univ_succ c) (finCongr (Fin.prod_univ_succ c).symm
      (finProdFinEquiv (j 0, Matrix.lexMultiIndexEquiv _ fun s ↦ j s.succ))) =
      finProdFinEquiv (j 0, Matrix.lexMultiIndexEquiv _ fun s ↦ j s.succ) := by ext; simp
  rw [hr, hc, flatKronecker_finProdFinEquiv, Matrix.iteratedLexKronecker_apply_lex]

private theorem iteratedLexKronecker_castSucc {d : ℕ} {r c : Fin (d + 1) → ℕ}
    (B : (s : Fin (d + 1)) → Matrix (Fin (r s)) (Fin (c s)) ℝ) :
    Matrix.iteratedLexKronecker B =
      (flatKronecker (Matrix.iteratedLexKronecker fun s : Fin d ↦ B s.castSucc)
        (B (Fin.last d))).submatrix
        (finCongr (Fin.prod_univ_castSucc r)) (finCongr (Fin.prod_univ_castSucc c)) := by
  ext p q
  obtain ⟨i, rfl⟩ := (Matrix.lexMultiIndexEquiv r).surjective p
  obtain ⟨j, rfl⟩ := (Matrix.lexMultiIndexEquiv c).surjective q
  rw [Matrix.iteratedLexKronecker_apply_lex, Fin.prod_univ_castSucc, Matrix.submatrix_apply,
    Matrix.lexMultiIndexEquiv_castSucc, Matrix.lexMultiIndexEquiv_castSucc]
  have hr : finCongr (Fin.prod_univ_castSucc r) (finCongr (Fin.prod_univ_castSucc r).symm
      (finProdFinEquiv (Matrix.lexMultiIndexEquiv _ fun s ↦ i s.castSucc, i (Fin.last d)))) =
      finProdFinEquiv (Matrix.lexMultiIndexEquiv _ fun s ↦ i s.castSucc, i (Fin.last d)) := by
    ext; simp
  have hc : finCongr (Fin.prod_univ_castSucc c) (finCongr (Fin.prod_univ_castSucc c).symm
      (finProdFinEquiv (Matrix.lexMultiIndexEquiv _ fun s ↦ j s.castSucc, j (Fin.last d)))) =
      finProdFinEquiv (Matrix.lexMultiIndexEquiv _ fun s ↦ j s.castSucc, j (Fin.last d)) := by
    ext; simp
  rw [hr, hc, flatKronecker_finProdFinEquiv, Matrix.iteratedLexKronecker_apply_lex]

private theorem lexStride_const {m : ℕ} (d : ℕ) (r : Fin m) :
    Matrix.lexStride (fun _ : Fin m ↦ d) r = d ^ (m - 1 - r.val) := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    exact Fin.cases (by simp [Matrix.lexStride_zero])
      (fun s ↦ by simp only [Matrix.lexStride_succ, Fin.val_succ, ih s]; congr 1; omega) r

/-- Entry of `colKroneckerPow n X` at a lexicographic multi-index `idx : Fin n → Fin d`. -/
theorem colKroneckerPow_apply_lex {d n : ℕ} (X : Matrix (Fin d) (Fin 1) ℝ)
    (idx : Fin n → Fin d) (z : Fin 1) :
    colKroneckerPow n X
      (finCongr (Fin.prod_const n d) (Matrix.lexMultiIndexEquiv (fun _ : Fin n ↦ d) idx)) z =
      ∏ q : Fin n, X (idx q) 0 := by
  rw [colKroneckerPow_def, kroneckerPow_def, Matrix.submatrix_apply, Matrix.submatrix_apply,
    id_eq]
  have hr : finCongr (Fin.prod_const n d).symm
      (finCongr (Fin.prod_const n d) (Matrix.lexMultiIndexEquiv _ idx)) =
      Matrix.lexMultiIndexEquiv _ idx := by ext; simp
  have hc : finCongr (Fin.prod_const n 1).symm (finCongr (one_pow n).symm z) =
      Matrix.lexMultiIndexEquiv (fun _ : Fin n ↦ 1) (fun _ ↦ 0) := by
    ext
    have h1 := (Matrix.lexMultiIndexEquiv (fun _ : Fin n ↦ 1) (fun _ ↦ 0)).isLt
    simp only [Fin.prod_const, one_pow] at h1
    simp [Subsingleton.elim z 0]; omega
  rw [hr, hc, Matrix.iteratedLexKronecker_apply_lex]

private theorem colKroneckerPow_add {d a b : ℕ} (X : Matrix (Fin d) (Fin 1) ℝ) :
    colKroneckerPow (a + b) X =
      (flatKronecker (colKroneckerPow a X) (colKroneckerPow b X)).submatrix
        (finCongr (pow_add d a b)) (finCongr (mul_one 1).symm) := by
  ext p z
  rw [Subsingleton.elim z 0, Matrix.submatrix_apply]
  obtain ⟨idx, hidx⟩ := (Matrix.lexMultiIndexEquiv (fun _ : Fin (a + b) ↦ d)).surjective
    (finCongr (Fin.prod_const (a + b) d).symm p)
  have hp_eq : p = finCongr (Fin.prod_const (a + b) d)
      (Matrix.lexMultiIndexEquiv (fun _ : Fin (a + b) ↦ d) idx) := by
    ext; simpa using (congrArg Fin.val hidx).symm
  let p₁ := finCongr (Fin.prod_const a d)
    (Matrix.lexMultiIndexEquiv (fun _ : Fin a ↦ d) fun s ↦ idx (Fin.castAdd b s))
  let p₂ := finCongr (Fin.prod_const b d)
    (Matrix.lexMultiIndexEquiv (fun _ : Fin b ↦ d) fun t ↦ idx (Fin.natAdd a t))
  have hsplit : finCongr (pow_add d a b) p = finProdFinEquiv (p₁, p₂) := by
    ext
    simp only [hp_eq, p₁, p₂, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      Matrix.lexMultiIndexEquiv_val, lexStride_const, Fin.sum_univ_add, Fin.val_castAdd,
      Fin.val_natAdd]
    rw [mul_comm (d ^ b), Finset.sum_mul, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun s _ ↦ by
        rw [show a + b - 1 - (a + s.val) = b - 1 - s.val by omega]
    · exact Finset.sum_congr rfl fun t _ ↦ by
        rw [mul_assoc, ← pow_add, show a - 1 - t.val + b = a + b - 1 - t.val by omega]
  have hz : finCongr (mul_one 1).symm (0 : Fin 1) = finProdFinEquiv ((0 : Fin 1), 0) := by
    ext; simp
  rw [hsplit, hz, flatKronecker_finProdFinEquiv, hp_eq, colKroneckerPow_apply_lex,
    colKroneckerPow_apply_lex, colKroneckerPow_apply_lex, Fin.prod_univ_add]

private theorem colKroneckerPow_eq_iteratedLexKronecker {d k n : ℕ}
    (X : Matrix (Fin d) (Fin 1) ℝ) (l : Fin k → ℕ) (hl : ∑ s : Fin k, l s = n) :
    colKroneckerPow n X =
      (Matrix.iteratedLexKronecker fun s : Fin k ↦ colKroneckerPow (l s) X).submatrix
        (finCongr (by rw [Finset.prod_pow_eq_pow_sum, hl]))
        (finCongr ((Fin.prod_const k 1).trans (one_pow k)).symm) := by
  induction k generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hl; subst hl
    ext p z
    rw [Subsingleton.elim z 0, Matrix.submatrix_apply, Matrix.iteratedLexKronecker_zero_dim]
    have hp : p = finCongr (Fin.prod_const 0 d)
        (Matrix.lexMultiIndexEquiv (fun _ : Fin 0 ↦ d) Fin.elim0) := by
      ext; have := p.isLt; simp at this ⊢; omega
    rw [hp, colKroneckerPow_apply_lex]; simp
  | succ k ih =>
    rw [Fin.sum_univ_succ] at hl; subst hl
    rw [colKroneckerPow_add, ih (fun s ↦ l s.succ) rfl, iteratedLexKronecker_succ]
    ext p z; rw [Subsingleton.elim z 0]; simp only [Matrix.submatrix_apply]
    obtain ⟨⟨i₁, i₂⟩, hi⟩ := finProdFinEquiv.surjective
      (finCongr (pow_add d (l 0) (∑ i : Fin k, l i.succ)) p)
    have hp : finCongr (Fin.prod_univ_succ (fun s : Fin (k + 1) ↦ d ^ l s))
        (finCongr (by rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_succ]) p) =
        finProdFinEquiv (i₁, finCongr (by rw [Finset.prod_pow_eq_pow_sum]) i₂) := by
      ext
      have hval : p.val = i₂.val + d ^ (∑ x : Fin k, l x.succ) * i₁.val := by
        simpa [finProdFinEquiv_apply_val] using (congrArg Fin.val hi).symm
      simp [hval, finProdFinEquiv_apply_val, Finset.prod_pow_eq_pow_sum]
    have hz : finCongr (Fin.prod_univ_succ (fun _ : Fin (k + 1) ↦ 1))
        (finCongr ((Fin.prod_const (k + 1) 1).trans (one_pow (k + 1))).symm 0) =
        finProdFinEquiv ((0 : Fin 1),
          finCongr ((Fin.prod_const k 1).trans (one_pow k)).symm 0) := by
      ext; simp [finProdFinEquiv_apply_val]
    have hz0 : finCongr (mul_one 1).symm (0 : Fin 1) = finProdFinEquiv ((0 : Fin 1), 0) := by
      ext; simp
    rw [← hi, hp, hz, hz0, flatKronecker_finProdFinEquiv, flatKronecker_finProdFinEquiv,
      Matrix.submatrix_apply]

/-- A `k`-fold row Kronecker power `D^{\otimes k}` is right-invariant under any uniform shuffle
matrix `uniformShuffleMatrix n_y k σ`. -/
theorem rowKroneckerPow_mul_uniformShuffleMatrix {n_y k : ℕ}
    (D : Matrix (Fin 1) (Fin n_y) ℝ) (σ : Equiv.Perm (Fin k)) :
    rowKroneckerPow k D * uniformShuffleMatrix n_y k σ = rowKroneckerPow k D := by
  ext z p; rw [Subsingleton.elim z 0]
  obtain ⟨idx, hp⟩ := (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ n_y)).surjective
    (finCongr (Fin.prod_const k n_y).symm p)
  have hp' : p = finCongr (Fin.prod_const k n_y)
      (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ n_y) idx) := by
    ext; simpa using (congrArg Fin.val hp).symm
  have hrow : ∀ u : Fin k → Fin n_y,
      rowKroneckerPow k D 0
        (finCongr (Fin.prod_const k n_y) (Matrix.lexMultiIndexEquiv _ u)) =
        ∏ s : Fin k, D 0 (u s) := by
    intro u
    rw [rowKroneckerPow_def, kroneckerPow_def, Matrix.submatrix_apply, Matrix.submatrix_apply,
      id_eq]
    have hc : finCongr (Fin.prod_const k n_y).symm
        (finCongr (Fin.prod_const k n_y) (Matrix.lexMultiIndexEquiv _ u)) =
        Matrix.lexMultiIndexEquiv _ u := by ext; simp
    have hr : finCongr (Fin.prod_const k 1).symm (finCongr (one_pow k).symm 0) =
        Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ 1) (fun _ ↦ 0) := by
      ext
      have h1 := (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ 1) (fun _ ↦ 0)).isLt
      simp only [Fin.prod_const, one_pow] at h1; simp; omega
    rw [hr, hc, Matrix.iteratedLexKronecker_apply_lex]
  rw [hp', Matrix.mul_apply, hrow idx, ← (finCongr (Fin.prod_const k n_y)).sum_comp,
    ← (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ n_y)).sum_comp]
  have hsub : ∀ u : Fin k → Fin n_y,
      uniformShuffleMatrix n_y k σ
        (finCongr (Fin.prod_const k n_y) (Matrix.lexMultiIndexEquiv _ u))
        (finCongr (Fin.prod_const k n_y) (Matrix.lexMultiIndexEquiv _ idx)) =
      if Matrix.lexPermEquiv (fun _ : Fin k ↦ n_y) σ.symm
          (Matrix.lexMultiIndexEquiv _ u) = Matrix.lexMultiIndexEquiv _ idx then 1 else 0 := by
    intro u
    rw [uniformShuffleMatrix_def, Matrix.submatrix_apply, shuffleMatrix_eq_kroneckerPermMatrix]
    have h1 : finCongr (Fin.prod_const k n_y).symm
        (finCongr (Fin.prod_const k n_y) (Matrix.lexMultiIndexEquiv _ u)) =
        Matrix.lexMultiIndexEquiv _ u := by ext; simp
    have h2 : finCongr (Fin.prod_const k n_y).symm
        (finCongr (Fin.prod_const k n_y) (Matrix.lexMultiIndexEquiv _ idx)) =
        Matrix.lexMultiIndexEquiv _ idx := by ext; simp
    rw [h1, h2, Matrix.kroneckerPermMatrix_apply]
  simp_rw [hrow, hsub]
  rw [Finset.sum_eq_single (fun s ↦ idx (σ.symm s))]
  · have heq : Matrix.lexPermEquiv (fun _ : Fin k ↦ n_y) σ.symm
        (Matrix.lexMultiIndexEquiv _ fun s ↦ idx (σ.symm s)) =
        Matrix.lexMultiIndexEquiv _ idx := by
      rw [← Equiv.eq_symm_apply, Matrix.lexPermEquiv_symm_lexMultiIndexEquiv]
    simp only [heq, ↓reduceIte, mul_one]
    exact Equiv.Perm.prod_comp σ.symm Finset.univ (fun s ↦ D 0 (idx s)) (by simp)
  · intro u _ hu
    have hne : Matrix.lexPermEquiv (fun _ : Fin k ↦ n_y) σ.symm
        (Matrix.lexMultiIndexEquiv _ u) ≠ Matrix.lexMultiIndexEquiv _ idx := fun h ↦
      hu (by rwa [← Equiv.eq_symm_apply, Matrix.lexPermEquiv_symm_lexMultiIndexEquiv,
        EmbeddingLike.apply_eq_iff_eq] at h)
    simp only [hne, ↓reduceIte, mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- A shuffle matrix over `m` unit-width (`1`) blocks equals the `1 × 1` identity matrix. -/
theorem shuffleMatrix_const_one_eq_one {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    (shuffleMatrix (fun _ : Fin m ↦ 1) τ).submatrix
      (finCongr (Finset.prod_congr rfl fun _ _ ↦ rfl)) id = 1 := by
  have hprod1 : (∏ _ : Fin m, 1) = 1 := by rw [Fin.prod_const, one_pow]
  ext p q
  have hpq : p = q := Fin.ext (by have := p.isLt; have := q.isLt; omega)
  subst hpq
  rw [Matrix.submatrix_apply, id_eq, shuffleMatrix_eq_kroneckerPermMatrix,
    Matrix.kroneckerPermMatrix_apply, Matrix.one_apply]
  have hsub : Matrix.lexPermEquiv (fun _ : Fin m ↦ 1) τ.symm (finCongr rfl p) = p :=
    Fin.ext (by
      have := (Matrix.lexPermEquiv (fun _ : Fin m ↦ 1) τ.symm (finCongr rfl p)).isLt
      have := p.isLt; omega)
  simp only [hsub, ↓reduceIte]

/-- Block-shuffle invariance of `colKroneckerPow n X`: permuting `k` Kronecker blocks of sizes
`n_x ^ (l s)` summing to `n` leaves `X^{\otimes n}` unchanged. -/
theorem shuffleMatrix_mul_colKroneckerPow {n_x k n : ℕ}
    (X : Matrix (Fin n_x) (Fin 1) ℝ) (σ : Equiv.Perm (Fin k))
    (l : Fin k → ℕ) (hl : ∑ s : Fin k, l s = n) :
    (shuffleMatrix (fun s ↦ n_x ^ l s) σ).submatrix
        (finCongr (by
          rw [Finset.prod_pow_eq_pow_sum,
            Equiv.Perm.sum_comp σ.symm Finset.univ l (by simp), hl]))
        (finCongr (by rw [Finset.prod_pow_eq_pow_sum, hl])) *
      colKroneckerPow n X = colKroneckerPow n X := by
  have hcomm := dangeli_kronecker_comm (fun s ↦ n_x ^ l s) (fun _ ↦ 1)
    (fun s ↦ colKroneckerPow (l s) X) σ
  rw [shuffleMatrix_const_one_eq_one, Matrix.mul_one] at hcomm
  have hl_perm : ∑ s : Fin k, l (σ.symm s) = n := by
    rw [Equiv.Perm.sum_comp σ.symm Finset.univ l (by simp), hl]
  conv_lhs => rw [colKroneckerPow_eq_iteratedLexKronecker X l hl]
  rw [Matrix.submatrix_mul_equiv, hcomm, ← colKroneckerPow_eq_iteratedLexKronecker X _ hl_perm]

private noncomputable def factorKronecker {n_x n_y n k : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (f : Fin k → ℕ) (hf : (∏ s : Fin k, n_x ^ f s) = n_x ^ n) :
    Matrix (Fin (n_y ^ k)) (Fin (n_x ^ n)) ℝ :=
  (Matrix.iteratedLexKronecker fun s : Fin k ↦ derivMatrix (f s) g x).submatrix
    (finCongr (Fin.prod_const k n_y).symm) (finCongr hf.symm)

private theorem factorKronecker_congr {n_x n_y n k : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) {f₁ f₂ : Fin k → ℕ} (hfg : f₁ = f₂)
    (hf₁ : (∏ s : Fin k, n_x ^ f₁ s) = n_x ^ n) (hf₂ : (∏ s : Fin k, n_x ^ f₂ s) = n_x ^ n) :
    factorKronecker g x f₁ hf₁ = factorKronecker g x f₂ hf₂ := by
  subst hfg; rfl

private theorem factorKronecker_succ {n_x n_y n₁ n₂ n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (F : Fin (m + 1) → ℕ)
    (hF : (∏ s : Fin (m + 1), n_x ^ F s) = n_x ^ n)
    (h₀ : F 0 = n₁) (f : Fin m → ℕ) (hf : f = fun s ↦ F s.succ)
    (h₂ : (∏ s : Fin m, n_x ^ f s) = n_x ^ n₂) (hn : n = n₁ + n₂) :
    factorKronecker g x F hF =
      (flatKronecker (derivMatrix n₁ g x) (factorKronecker g x f h₂)).submatrix
        (finCongr (pow_succ' n_y m)) (finCongr (by rw [hn, pow_add])) := by
  subst h₀; subst hf; subst hn
  rw [factorKronecker, iteratedLexKronecker_succ]
  ext p q; simp only [Matrix.submatrix_apply, factorKronecker]
  obtain ⟨⟨r₁, r₂⟩, hr⟩ := finProdFinEquiv.surjective (finCongr (pow_succ' n_y m) p)
  obtain ⟨⟨c₁, c₂⟩, hc⟩ := finProdFinEquiv.surjective
    (finCongr (pow_add n_x (F 0) n₂) q)
  have hp : finCongr (Fin.prod_univ_succ fun _ : Fin (m + 1) ↦ n_y)
      (finCongr (Fin.prod_const (m + 1) n_y).symm p) =
      finProdFinEquiv (r₁, finCongr (Fin.prod_const m n_y).symm r₂) := by
    ext
    have hv : p.val = r₂.val + n_y ^ m * r₁.val := by
      simpa only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val] using
        (congrArg Fin.val hr).symm
    simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Fin.prod_const, hv]
  have hq : finCongr (Fin.prod_univ_succ fun s : Fin (m + 1) ↦ n_x ^ F s)
      (finCongr hF.symm q) = finProdFinEquiv (c₁, finCongr h₂.symm c₂) := by
    ext
    have hv : q.val = c₂.val + n_x ^ n₂ * c₁.val := by
      simpa only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val] using
        (congrArg Fin.val hc).symm
    simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, h₂, hv]
  rw [← hr, ← hc, hp, hq, flatKronecker_finProdFinEquiv, flatKronecker_finProdFinEquiv,
    Matrix.submatrix_apply]

private theorem factorKronecker_castSucc {n_x n_y n₁ n₂ n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (F : Fin (m + 1) → ℕ)
    (hF : (∏ s : Fin (m + 1), n_x ^ F s) = n_x ^ n)
    (f : Fin m → ℕ) (hf : f = fun s ↦ F s.castSucc)
    (h₁ : (∏ s : Fin m, n_x ^ f s) = n_x ^ n₁)
    (h₂ : F (Fin.last m) = n₂) (hn : n = n₁ + n₂) :
    factorKronecker g x F hF =
      (flatKronecker (factorKronecker g x f h₁) (derivMatrix n₂ g x)).submatrix
        (finCongr (pow_succ n_y m)) (finCongr (by rw [hn, pow_add])) := by
  subst hf; subst h₂; subst hn
  rw [factorKronecker, iteratedLexKronecker_castSucc]
  ext p q; simp only [Matrix.submatrix_apply, factorKronecker]
  obtain ⟨⟨r₁, r₂⟩, hr⟩ := finProdFinEquiv.surjective (finCongr (pow_succ n_y m) p)
  obtain ⟨⟨c₁, c₂⟩, hc⟩ := finProdFinEquiv.surjective
    (finCongr (pow_add n_x n₁ (F (Fin.last m))) q)
  have hp : finCongr (Fin.prod_univ_castSucc fun _ : Fin (m + 1) ↦ n_y)
      (finCongr (Fin.prod_const (m + 1) n_y).symm p) =
      finProdFinEquiv (finCongr (Fin.prod_const m n_y).symm r₁, r₂) := by
    ext
    have hv : p.val = r₂.val + n_y * r₁.val := by
      simpa only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val] using
        (congrArg Fin.val hr).symm
    simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, hv]
  have hq : finCongr (Fin.prod_univ_castSucc fun s : Fin (m + 1) ↦ n_x ^ F s)
      (finCongr hF.symm q) = finProdFinEquiv (finCongr h₁.symm c₁, c₂) := by
    ext
    have hv : q.val = c₂.val + n_x ^ F (Fin.last m) * c₁.val := by
      simpa only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val] using
        (congrArg Fin.val hc).symm
    simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, hv]
  rw [← hr, ← hc, hp, hq, flatKronecker_finProdFinEquiv, flatKronecker_finProdFinEquiv,
    Matrix.submatrix_apply]

/-- Concrete evaluation of `\tilde{\mathbf{B}}^g_{3, 2, (1, 1)}` as `g_x \otimes g_{x^2}` up to
canonical `Fin` casts. -/
theorem mvPartialBellBase_three_two {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)) (x : EuclideanSpace ℝ (Fin n_x))
    (hj : (![1, 1] : Fin 2 → ℕ) ∈ bellMultiIndices 3 2 := by decide) :
    mvPartialBellBase g x 3 2 ![1, 1] hj =
      (flatKronecker (derivMatrix 1 g x) (derivMatrix 2 g x)).submatrix
        (finCongr (sq n_y)) (finCongr (by ring : n_x ^ 3 = n_x ^ 1 * n_x ^ 2)) := by
  have hf : bellFactorOrder (n := 3) (k := 2) ![1, 1] hj = ![1, 2] := by
    funext s; fin_cases s <;> decide +revert
  have h12 : (∏ s : Fin 2, n_x ^ (![1, 2] : Fin 2 → ℕ) s) = n_x ^ 3 := by
    simp [Fin.prod_univ_two]; ring
  rw [mvPartialBellBase_def]
  change factorKronecker g x _ (prod_pow_bellFactorOrder (n := 3) (k := 2) n_x ![1, 1] hj) = _
  rw [factorKronecker_congr g x hf _ h12, factorKronecker, flatKronecker_def]
  ext p q
  rw [Matrix.submatrix_apply, Matrix.iteratedLexKronecker_fin_two, Matrix.submatrix_apply]
  exact congrArg₂ (Matrix.kroneckerMap (· * ·) (derivMatrix 1 g x) (derivMatrix 2 g x))
    (congrArg finProdFinEquiv.symm (Fin.ext rfl))
    (congrArg finProdFinEquiv.symm (Fin.ext rfl))

/-- Left Kronecker multiplication by `g_x` sends `\tilde{\mathbf{B}}^g_{3, 2, (1, 1)}` to
`\tilde{\mathbf{B}}^g_{4, 3, (2, 1)}` up to canonical `Fin` casts. -/
theorem flatKronecker_derivMatrix_mvPartialBellBase_three_two {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)) (x : EuclideanSpace ℝ (Fin n_x))
    (hj3 : (![1, 1] : Fin 2 → ℕ) ∈ bellMultiIndices 3 2 := by decide)
    (hj4 : (![2, 1] : Fin 2 → ℕ) ∈ bellMultiIndices 4 3 := by decide) :
    (flatKronecker (derivMatrix 1 g x) (mvPartialBellBase g x 3 2 ![1, 1] hj3)).submatrix
        (finCongr (by ring : n_y ^ 3 = n_y * n_y ^ 2))
        (finCongr (by ring : n_x ^ 4 = n_x ^ 1 * n_x ^ 3)) =
      mvPartialBellBase g x 4 3 ![2, 1] hj4 := by
  have h4_0 : bellFactorOrder (n := 4) (k := 3) ![2, 1] hj4 0 = 1 := by decide +revert
  have hsucc : bellFactorOrder (n := 3) (k := 2) ![1, 1] hj3 =
      fun s : Fin 2 ↦ bellFactorOrder (n := 4) (k := 3) ![2, 1] hj4 s.succ := by
    funext s; fin_cases s <;> decide +revert
  symm; rw [mvPartialBellBase_def g x 4 3, mvPartialBellBase_def g x 3 2]
  exact factorKronecker_succ g x _ (prod_pow_bellFactorOrder (n := 4) (k := 3) n_x ![2, 1] hj4)
    h4_0 _ hsucc (prod_pow_bellFactorOrder (n := 3) (k := 2) n_x ![1, 1] hj3) rfl

/-- Non-commutativity witness for partial Bell base factor permutations on `ℝ^2 → ℝ^2`:
`\tilde{\mathbf{B}}^g_{3, 2, (1, 1)}(x) \neq \tilde{\mathbf{B}}^{g, (0\,1)}_{3, 2, (1, 1)}(x)`. -/
theorem exists_mvPartialBellBase_ne_perm
    (hj : (![1, 1] : Fin 2 → ℕ) ∈ bellMultiIndices 3 2 := by decide) :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)),
      mvPartialBellBase g x 3 2 ![1, 1] hj ≠
        mvPartialBellBasePerm g x 3 2 ![1, 1] hj (Equiv.swap 0 1) := by
  have hord0 : bellFactorOrder (n := 3) (k := 2) ![1, 1] hj 0 = 1 := by decide +revert
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![π₀ z, π₀ z * π₀ z]
  refine ⟨g, 0, fun h ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : π₀ e₀ = 1 := by simp [π₀, e₀]
  have hd1_0 : derivMatrix 1 g 0 0 0 = 1 := by
    rw [derivMatrix_succ, show (0 : Fin (1 * 2)) = finProdFinEquiv (0, 0) by decide,
      matrixDeriv_finProdFinEquiv]
    change fderiv ℝ (fun z ↦ π₀ z) 0 e₀ = 1
    rw [π₀.hasFDerivAt.fderiv, he₀]
  have hd1_1 : ∀ z, derivMatrix 1 g z 1 0 = ((2 : ℝ) • π₀) z := fun z ↦ by
    rw [derivMatrix_succ, show (0 : Fin (1 * 2)) = finProdFinEquiv (0, 0) by decide,
      matrixDeriv_finProdFinEquiv]
    change fderiv ℝ (fun w ↦ π₀ w * π₀ w) z e₀ = 2 * π₀ z
    rw [(π₀.hasFDerivAt.fun_mul π₀.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, he₀]; ring
  have hd2_1 : derivMatrix 2 g 0 1 0 = 2 := by
    rw [derivMatrix_succ, show (0 : Fin (1 * 2 * 2)) = finProdFinEquiv (0, 0) by decide,
      matrixDeriv_finProdFinEquiv]
    simp_rw [hd1_1]; change fderiv ℝ (⇑((2 : ℝ) • π₀)) 0 e₀ = 2
    rw [((2 : ℝ) • π₀).hasFDerivAt.fderiv]; simp [he₀]
  have hval := congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩
  have hL : mvPartialBellBase g 0 3 2 ![1, 1] hj ⟨1, by decide⟩ ⟨0, by decide⟩ = 2 := by
    rw [mvPartialBellBase_three_two, Matrix.submatrix_apply,
      show finCongr (sq 2) ⟨1, by decide⟩ = finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) by decide,
      show finCongr (by ring : 2 ^ 3 = 2 ^ 1 * 2 ^ 2) ⟨0, by decide⟩ =
        finProdFinEquiv ((0 : Fin 2), (0 : Fin 4)) by decide,
      flatKronecker_finProdFinEquiv, hd1_0, hd2_1, one_mul]
  have hR : mvPartialBellBasePerm g 0 3 2 ![1, 1] hj (Equiv.swap 0 1)
      ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 := by
    have h1 : bellFactorOrder (n := 3) (k := 2) ![1, 1] hj (Equiv.swap 0 1 1) = 1 := by
      rw [Equiv.swap_apply_right]; exact hord0
    rw [mvPartialBellBasePerm_def, Matrix.submatrix_apply]
    have hr : finCongr (Fin.prod_const 2 2).symm ⟨1, by decide⟩ =
        Matrix.lexMultiIndexEquiv (fun _ : Fin 2 ↦ 2) ![0, 1] := by
      ext; simp +decide [Matrix.lexMultiIndexEquiv_fin_two]
    have hc : finCongr
        (prod_pow_bellFactorOrder_perm (n := 3) (k := 2) 2 ![1, 1] hj (Equiv.swap 0 1)).symm
        ⟨0, by decide⟩ = Matrix.lexMultiIndexEquiv
          (fun s : Fin 2 ↦ 2 ^ bellFactorOrder (n := 3) (k := 2) ![1, 1] hj (Equiv.swap 0 1 s))
          (fun _ ↦ 0) := by
      ext; simp only [finCongr_apply, Fin.val_cast, Matrix.lexMultiIndexEquiv_val, Fin.val_zero,
        zero_mul, Finset.sum_const_zero]
    rw [hr, hc, Matrix.iteratedLexKronecker_apply_lex, Fin.prod_univ_two]
    have hz0 : derivMatrix (bellFactorOrder (n := 3) (k := 2) ![1, 1] hj (Equiv.swap 0 1 1)) g 0
        (![(0 : Fin 2), 1] 1) 0 = 0 := by
      change derivMatrix (bellFactorOrder (n := 3) (k := 2) ![1, 1] hj (Equiv.swap 0 1 1)) g 0
        1 0 = 0
      rw [h1]; simpa [π₀] using hd1_1 0
    rw [hz0, mul_zero]
  linarith

/-- Expressing a permuted partial Bell base polynomial via left uniform shuffle multiplication
and right block-shuffle multiplication. -/
theorem mvPartialBellBasePerm_eq_uniformShuffleMatrix_mul_mul {n_x n_y n k : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)) (x : EuclideanSpace ℝ (Fin n_x))
    (j : Fin (n + 1 - k) → ℕ) (hj : j ∈ bellMultiIndices n k) (σ : Equiv.Perm (Fin k)) :
    mvPartialBellBasePerm g x n k j hj σ =
      uniformShuffleMatrix n_y k σ.symm * mvPartialBellBase g x n k j hj *
        (shuffleMatrix (fun s ↦ n_x ^ bellFactorOrder j hj (σ s)) σ).submatrix
          (finCongr ((prod_pow_bellFactorOrder n_x j hj).symm.trans
            (Finset.prod_congr rfl fun s _ ↦
              congrArg (n_x ^ bellFactorOrder j hj ·) (σ.apply_symm_apply s).symm)))
          (finCongr (prod_pow_bellFactorOrder_perm n_x j hj σ).symm) := by
  have hcomm := dangeli_kronecker_comm
    (fun _ : Fin k ↦ n_y) (fun s : Fin k ↦ n_x ^ bellFactorOrder j hj s)
    (fun s ↦ derivMatrix (bellFactorOrder j hj s) g x) σ.symm
  let R₀ :=
    (shuffleMatrix (fun s ↦ n_x ^ bellFactorOrder j hj (σ.symm.symm s)) σ.symm.symm).submatrix
      (finCongr (Finset.prod_congr rfl fun s _ ↦
        (congrArg (fun t ↦ n_x ^ bellFactorOrder j hj t) (σ.symm.symm_apply_apply s)).symm)) id
  have hR : (shuffleMatrix (fun s ↦ n_x ^ bellFactorOrder j hj (σ s)) σ).submatrix
      (finCongr ((prod_pow_bellFactorOrder n_x j hj).symm.trans
        (Finset.prod_congr rfl fun s _ ↦
          congrArg (n_x ^ bellFactorOrder j hj ·) (σ.apply_symm_apply s).symm)))
      (finCongr (prod_pow_bellFactorOrder_perm n_x j hj σ).symm) =
      R₀.submatrix (finCongr (prod_pow_bellFactorOrder n_x j hj).symm)
        (finCongr (prod_pow_bellFactorOrder_perm n_x j hj σ).symm) := rfl
  rw [hR, uniformShuffleMatrix_def, mvPartialBellBase_def, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, hcomm, mvPartialBellBasePerm_def]; rfl

/-- General symmetric-row order invariance of partial Bell base polynomials: for any `r × n_y^k`
matrix `M` right-invariant under `uniformShuffleMatrix n_y k`, sandwiching between `M` and
`colKroneckerPow n X` identifies `\tilde{\mathbf{B}}^g_{n,k,j}` with
`\tilde{\mathbf{B}}^{g,σ}_{n,k,j}`. -/
theorem mul_mvPartialBellBasePerm_mul_of_invariant {r n_x n_y n k : ℕ}
    {M : Matrix (Fin r) (Fin (n_y ^ k)) ℝ}
    (hM : ∀ τ : Equiv.Perm (Fin k), M * uniformShuffleMatrix n_y k τ = M)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)) (x : EuclideanSpace ℝ (Fin n_x))
    (j : Fin (n + 1 - k) → ℕ) (hj : j ∈ bellMultiIndices n k)
    (σ : Equiv.Perm (Fin k)) (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    M * mvPartialBellBase g x n k j hj * colKroneckerPow n X =
      M * mvPartialBellBasePerm g x n k j hj σ * colKroneckerPow n X := by
  rw [mvPartialBellBasePerm_eq_uniformShuffleMatrix_mul_mul]
  have hsum : ∑ s : Fin k, bellFactorOrder j hj (σ s) = n := by
    rw [Equiv.Perm.sum_comp σ Finset.univ (bellFactorOrder j hj) (by simp),
      sum_bellFactorOrder j hj]
  have hX := shuffleMatrix_mul_colKroneckerPow X σ (fun s ↦ bellFactorOrder j hj (σ s)) hsum
  calc M * mvPartialBellBase g x n k j hj * colKroneckerPow n X
      = (M * uniformShuffleMatrix n_y k σ.symm) * mvPartialBellBase g x n k j hj *
          ((shuffleMatrix (fun s ↦ n_x ^ bellFactorOrder j hj (σ s)) σ).submatrix
            (finCongr _) (finCongr _) * colKroneckerPow n X) := by rw [hM σ.symm, hX]
    _ = M * (uniformShuffleMatrix n_y k σ.symm * mvPartialBellBase g x n k j hj *
          (shuffleMatrix (fun s ↦ n_x ^ bellFactorOrder j hj (σ s)) σ).submatrix
            (finCongr _) (finCongr _)) * colKroneckerPow n X := by simp only [Matrix.mul_assoc]

/-- Order invariance of partial Bell base polynomials sandwiched between `rowKroneckerPow k D`
and `colKroneckerPow n X`. -/
theorem order_invariance_mvPartialBellBase {n_x n_y n k : ℕ}
    (D : Matrix (Fin 1) (Fin n_y) ℝ)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)) (x : EuclideanSpace ℝ (Fin n_x))
    (j : Fin (n + 1 - k) → ℕ) (hj : j ∈ bellMultiIndices n k)
    (σ : Equiv.Perm (Fin k)) (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    rowKroneckerPow k D * mvPartialBellBase g x n k j hj * colKroneckerPow n X =
      rowKroneckerPow k D * mvPartialBellBasePerm g x n k j hj σ * colKroneckerPow n X :=
  mul_mvPartialBellBasePerm_mul_of_invariant
    (rowKroneckerPow_mul_uniformShuffleMatrix D) g x j hj σ X

/-! ### Multivariate Partial Bell Polynomial First Recurrence -/

private theorem sum_dite_lt {A B : ℕ} (hAB : A ≤ B) (g : Fin A → ℕ) :
    (∑ l : Fin B, if hl : l.val < A then g ⟨l.val, hl⟩ else 0) = ∑ a : Fin A, g a := by
  obtain ⟨C, rfl⟩ := Nat.exists_eq_add_of_le hAB
  rw [Fin.sum_univ_add]
  simp [Fin.val_castAdd, Fin.val_natAdd]

private theorem prod_eq_of_lt {A B : ℕ} (hAB : A ≤ B) (f : Fin B → ℝ)
    (h1 : ∀ b : Fin B, A ≤ b.val → f b = 1) :
    (∏ a : Fin A, f (Fin.castLE hAB a)) = ∏ b : Fin B, f b := by
  obtain ⟨C, rfl⟩ := Nat.exists_eq_add_of_le hAB
  rw [Fin.prod_univ_add]
  have h2 : (∏ c : Fin C, f (Fin.natAdd A c)) = 1 :=
    Finset.prod_eq_one fun c _ ↦ h1 _ (by simp)
  rw [h2, mul_one]
  exact Finset.prod_congr rfl fun a _ ↦ congrArg f (by ext; simp)

private def extendBellIndex {n m i : ℕ} (j' : Fin (n - i + 1 - m) → ℕ) :
    Fin (n + 1 - (m + 1)) → ℕ :=
  fun l ↦ (if hl : l.val < n - i + 1 - m then j' ⟨l.val, hl⟩ else 0) +
    (if l.val = i - 1 then 1 else 0)

private theorem mem_bellMultiIndices_extendBellIndex {n m i : ℕ}
    (hmn : m + 1 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - (m + 1) + 1)
    {j' : Fin (n - i + 1 - m) → ℕ} (hj' : j' ∈ bellMultiIndices (n - i) m) :
    extendBellIndex (n := n) (m := m) (i := i) j' ∈ bellMultiIndices n (m + 1) := by
  obtain ⟨hk', hn'⟩ := mem_bellMultiIndices.mp hj'
  have hlen : n - i + 1 - m ≤ n + 1 - (m + 1) := by omega
  have hi_lt : i - 1 < n + 1 - (m + 1) := by omega
  rw [mem_bellMultiIndices]
  have hs1 : (∑ l : Fin (n + 1 - (m + 1)),
      if hl : l.val < n - i + 1 - m then j' ⟨l.val, hl⟩ else 0) = m :=
    (sum_dite_lt hlen j').trans hk'
  have hs2 : (∑ l : Fin (n + 1 - (m + 1)),
      (l.val + 1) * (if hl : l.val < n - i + 1 - m then j' ⟨l.val, hl⟩ else 0)) = n - i := by
    have hmul : ∀ l : Fin (n + 1 - (m + 1)),
        (l.val + 1) * (if hl : l.val < n - i + 1 - m then j' ⟨l.val, hl⟩ else 0) =
          if hl : l.val < n - i + 1 - m then (l.val + 1) * j' ⟨l.val, hl⟩ else 0 :=
      fun l ↦ by by_cases hl : l.val < n - i + 1 - m <;> simp [hl]
    simp_rw [hmul]
    exact (sum_dite_lt hlen (fun a ↦ (a.val + 1) * j' a)).trans hn'
  refine ⟨?_, ?_⟩
  · simp only [extendBellIndex, Finset.sum_add_distrib, hs1]
    rw [Finset.sum_eq_single ⟨i - 1, hi_lt⟩]
    · simp
    · intro l _ hl; simp [Fin.ext_iff.not.mp hl]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [extendBellIndex, mul_add, Finset.sum_add_distrib, hs2]
    rw [Finset.sum_eq_single ⟨i - 1, hi_lt⟩]
    · simp; omega
    · intro l _ hl; simp [Fin.ext_iff.not.mp hl]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private theorem count_bellFactorList {M : ℕ} (j : Fin M → ℕ) (d : ℕ) :
    (bellFactorList j).count d =
      if hd : 1 ≤ d ∧ d - 1 < M then j ⟨d - 1, hd.2⟩ else 0 := by
  rw [bellFactorList_def, List.count_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.count_replicate, List.sum_ofFn]
  by_cases hd : 1 ≤ d ∧ d - 1 < M
  · simp only [hd]
    rw [Finset.sum_eq_single ⟨d - 1, hd.2⟩]
    · simp [Nat.sub_add_cancel hd.1]
    · intro l _ hl; simp [show l.val + 1 ≠ d from fun heq ↦ hl (Fin.ext (by simp; omega))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hd]
    exact Finset.sum_eq_zero fun l _ ↦ by
      simp [show l.val + 1 ≠ d from fun _ ↦ hd ⟨by omega, by have := l.isLt; omega⟩]

private theorem exists_perm_of_list_perm {L₁ L₂ : List ℕ} (hp : L₁.Perm L₂) :
    ∃ σ : Equiv.Perm (Fin L₂.length), ∀ s : Fin L₂.length,
      L₁[(σ s).val]'(by rw [hp.length_eq]; exact (σ s).isLt) = L₂[s.val] := by
  induction hp with
  | nil => exact ⟨1, fun s ↦ Fin.elim0 s⟩
  | @cons x l₁ l₂ hp ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨{ toFun := Fin.cases 0 (fun s ↦ (σ s).succ)
              invFun := Fin.cases 0 (fun s ↦ (σ.symm s).succ)
              left_inv := fun s ↦ Fin.cases rfl (fun _ ↦ by simp) s
              right_inv := fun s ↦ Fin.cases rfl (fun _ ↦ by simp) s },
      fun s ↦ Fin.cases rfl (fun t ↦ by simpa using hσ t) s⟩
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun s ↦ ?_⟩
    rcases s with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · have h0 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ 0 := Fin.ne_of_val_ne (by simp)
      have h1 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ 1 := Fin.ne_of_val_ne (by simp)
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | @trans l₁ l₂ l₃ hp₁ hp₂ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁; obtain ⟨σ₂, hσ₂⟩ := ih₂
    let e : Fin l₃.length ≃ Fin l₂.length := finCongr hp₂.length_eq.symm
    exact ⟨σ₂.trans ((e.trans σ₁).trans e.symm),
      fun s ↦ by simpa [e] using (hσ₁ (e (σ₂ s))).trans (hσ₂ s)⟩

private theorem exists_perm_mvPartialBellBase_extend {n_x n_y n m i : ℕ}
    (hmn : m + 1 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - (m + 1) + 1)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)) (x : EuclideanSpace ℝ (Fin n_x))
    {j' : Fin (n - i + 1 - m) → ℕ} (hj' : j' ∈ bellMultiIndices (n - i) m) :
    ∃ σ : Equiv.Perm (Fin (m + 1)),
      (flatKronecker (mvPartialBellBase g x (n - i) m j' hj') (derivMatrix i g x)).submatrix
          (finCongr (pow_succ n_y m))
          (finCongr (by rw [← pow_add, Nat.sub_add_cancel (by omega)])) =
        mvPartialBellBasePerm g x n (m + 1) (extendBellIndex j')
          (mem_bellMultiIndices_extendBellIndex hmn hi1 hi2 hj') σ := by
  let hj := mem_bellMultiIndices_extendBellIndex hmn hi1 hi2 hj'
  have hperm : (bellFactorList (extendBellIndex (n := n) (m := m) (i := i) j')).Perm
      (bellFactorList j' ++ [i]) := by
    rw [List.perm_iff_count]; intro d
    rw [List.count_append, count_bellFactorList, count_bellFactorList,
      show [i].count d = if d = i then 1 else 0 by
        by_cases hdi : d = i
        · subst hdi; simp
        · simp [hdi, Ne.symm hdi]]
    by_cases hd : 1 ≤ d ∧ d - 1 < n + 1 - (m + 1)
    · simp only [hd]
      by_cases hlt : d - 1 < n - i + 1 - m
      · have hd' : 1 ≤ d ∧ d - 1 < n - i + 1 - m := ⟨hd.1, hlt⟩
        simp [hd', extendBellIndex, show (d - 1 = i - 1) ↔ (d = i) by omega]
      · simp [hlt, extendBellIndex, show (d - 1 = i - 1) ↔ (d = i) by omega]
    · simp only [hd]
      simp [show ¬(1 ≤ d ∧ d - 1 < n - i + 1 - m) by omega, show d ≠ i by omega]
  have hlen : (bellFactorList j' ++ [i]).length = m + 1 := by
    rw [List.length_append, List.length_singleton, length_bellFactorList,
      (mem_bellMultiIndices.mp hj').1]
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_list_perm hperm
  let e : Fin (m + 1) ≃ Fin (bellFactorList j' ++ [i]).length := finCongr hlen.symm
  let σ : Equiv.Perm (Fin (m + 1)) := (e.trans σ₀).trans e.symm
  have hord : ∀ s : Fin (m + 1), bellFactorOrder (extendBellIndex j') hj (σ s) =
      (bellFactorList j' ++ [i])[s.val]'(by rw [hlen]; exact s.isLt) :=
    fun s ↦ by simpa [bellFactorOrder_def, σ, e] using hσ₀ (e s)
  have hcast : bellFactorOrder j' hj' =
      fun s : Fin m ↦ bellFactorOrder (extendBellIndex j') hj (σ s.castSucc) := funext fun s ↦ by
    rw [hord s.castSucc, List.getElem_append_left (by
      rw [length_bellFactorList, (mem_bellMultiIndices.mp hj').1]; exact s.isLt)]; rfl
  have hlast : bellFactorOrder (extendBellIndex j') hj (σ (Fin.last m)) = i := by
    rw [hord (Fin.last m), List.getElem_append_right (by
      rw [length_bellFactorList, (mem_bellMultiIndices.mp hj').1]; exact le_rfl)]
    simp [length_bellFactorList, (mem_bellMultiIndices.mp hj').1]
  refine ⟨σ, ?_⟩
  symm; rw [mvPartialBellBasePerm_def, mvPartialBellBase_def]
  exact factorKronecker_castSucc g x _
    (prod_pow_bellFactorOrder_perm n_x (extendBellIndex j') hj σ) _ hcast
    (prod_pow_bellFactorOrder n_x j' hj') hlast (Nat.sub_add_cancel (by omega)).symm

private theorem shrinkBellIndex_vanish {n m : ℕ} {j : Fin (n + 1 - (m + 1)) → ℕ}
    (hj : j ∈ bellMultiIndices n (m + 1)) (l₀ : Fin (n + 1 - (m + 1))) (hl₀ : 1 ≤ j l₀)
    (l : Fin (n + 1 - (m + 1))) (hl : n - (l₀.val + 1) + 1 - m ≤ l.val) :
    j l - (if l = l₀ then 1 else 0) = 0 := by
  obtain ⟨hk, hn⟩ := mem_bellMultiIndices.mp hj
  let js : Fin (n + 1 - (m + 1)) → ℕ := fun r ↦ j r - (if r = l₀ then 1 else 0)
  have hsum1 : ∑ r, js r = m := by
    have := Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) ↦
      (show js r + (if r = l₀ then 1 else 0) = j r by
        by_cases hr : r = l₀ <;> simp [js, hr]; omega)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l₀, hk] at this
    simp at this; omega
  have hsum2 : (∑ r, (r.val + 1) * js r) + (l₀.val + 1) = n := by
    have := Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) ↦
      (show (r.val + 1) * js r + (if r = l₀ then l₀.val + 1 else 0) = (r.val + 1) * j r by
        by_cases hr : r = l₀
        · subst hr; simp only [js, ↓reduceIte]; rw [Nat.mul_sub_left_distrib, mul_one]
          exact Nat.sub_add_cancel (by nlinarith)
        · simp [js, hr])
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l₀, hn] at this
    simpa using this
  by_contra hne
  have hle : l.val * js l ≤ ∑ r, r.val * js r :=
    Finset.single_le_sum (f := fun r : Fin (n + 1 - (m + 1)) ↦ r.val * js r)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  have hsplit : ∑ r, (r.val + 1) * js r = (∑ r, r.val * js r) + ∑ r, js r := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul : l.val ≤ l.val * js l := Nat.le_mul_of_pos_right l.val (Nat.pos_of_ne_zero hne)
  omega

private theorem sum_choose_bellAlphaCoeff_shrink {n m : ℕ} (hmn : m + 1 ≤ n)
    {j : Fin (n + 1 - (m + 1)) → ℕ} (hj : j ∈ bellMultiIndices n (m + 1)) :
    (∑ l₀ ∈ (Finset.univ : Finset (Fin (n + 1 - (m + 1)))).filter (fun l₀ ↦ 1 ≤ j l₀),
      (Nat.choose (n - 1) l₀.val : ℝ) *
        bellAlphaCoeff (n - (l₀.val + 1))
          (fun l : Fin (n - (l₀.val + 1) + 1 - m) ↦
            j ⟨l.val, by have := l.isLt; omega⟩ - (if l.val = l₀.val then 1 else 0))) =
      bellAlphaCoeff n j := by
  let M := n + 1 - (m + 1)
  let P : ℝ := ∏ l : Fin M, ((j l).factorial : ℝ) * (((l.val + 1).factorial : ℝ) ^ j l)
  have hP_pos : 0 < P := Finset.prod_pos fun l _ ↦
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
  have hterm : ∀ l₀ ∈ (Finset.univ : Finset (Fin M)).filter (fun l₀ ↦ 1 ≤ j l₀),
      (Nat.choose (n - 1) l₀.val : ℝ) *
        bellAlphaCoeff (n - (l₀.val + 1))
          (fun l : Fin (n - (l₀.val + 1) + 1 - m) ↦
            j ⟨l.val, by have := l.isLt; omega⟩ - (if l.val = l₀.val then 1 else 0)) =
        (((n - 1).factorial : ℝ) * ((l₀.val + 1 : ℝ) * (j l₀ : ℝ))) / P := by
    intro l₀ hl₀
    have hj_pos : 1 ≤ j l₀ := (Finset.mem_filter.mp hl₀).2
    let j' : Fin (n - (l₀.val + 1) + 1 - m) → ℕ :=
      fun l ↦ j ⟨l.val, by have := l.isLt; omega⟩ - (if l.val = l₀.val then 1 else 0)
    let P' : ℝ := ∏ l, ((j' l).factorial : ℝ) * (((l.val + 1).factorial : ℝ) ^ j' l)
    have hP'_pos : 0 < P' := Finset.prod_pos fun l _ ↦
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
    have hPP' : P = P' * ((j l₀ : ℝ) * ((l₀.val + 1).factorial : ℝ)) := by
      let f_full : Fin M → ℝ := fun r ↦
        ((j r - if r = l₀ then 1 else 0).factorial : ℝ) *
          (((r.val + 1).factorial : ℝ) ^ (j r - if r = l₀ then 1 else 0))
      have hP'_eq : P' = ∏ r : Fin M, f_full r := by
        have hlen : n - (l₀.val + 1) + 1 - m ≤ M := by omega
        rw [← prod_eq_of_lt hlen f_full fun r hr ↦ by
          have hzero := shrinkBellIndex_vanish hj l₀ hj_pos r hr
          simp [f_full, hzero]]
        exact Finset.prod_congr rfl fun l _ ↦ by
          have heq : Fin.castLE hlen l = (⟨l.val, by have := l.isLt; omega⟩ : Fin M) := rfl
          simp [j', f_full, heq, Fin.ext_iff]
      dsimp only [P]
      rw [hP'_eq, ← Finset.mul_prod_erase Finset.univ (fun r : Fin M ↦
          ((j r).factorial : ℝ) * (((r.val + 1).factorial : ℝ) ^ j r)) (Finset.mem_univ l₀),
        ← Finset.mul_prod_erase Finset.univ f_full (Finset.mem_univ l₀)]
      have herase : ∏ r ∈ Finset.univ.erase l₀,
          (((j r).factorial : ℝ) * (((r.val + 1).factorial : ℝ) ^ j r)) =
          ∏ r ∈ Finset.univ.erase l₀, f_full r :=
        Finset.prod_congr rfl fun r hr ↦ by simp [f_full, Finset.ne_of_mem_erase hr]
      obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j l₀ ≠ 0)
      rw [herase]; simp only [f_full, ↓reduceIte, hc, Nat.succ_sub_one, Nat.factorial_succ,
        pow_succ']; push_cast; ring
    have hch : (Nat.choose (n - 1) l₀.val : ℝ) * ((l₀.val).factorial : ℝ) *
        ((n - (l₀.val + 1)).factorial : ℝ) = ((n - 1).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial
        (by have := l₀.isLt; omega : l₀.val ≤ n - 1)
      rw [show n - 1 - l₀.val = n - (l₀.val + 1) by omega] at hnat; exact_mod_cast hnat
    have hl_fac : ((l₀.val + 1).factorial : ℝ) = (l₀.val + 1 : ℝ) * ((l₀.val).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [bellAlphaCoeff_def]
    change (Nat.choose (n - 1) l₀.val : ℝ) * (((n - (l₀.val + 1)).factorial : ℝ) / P') = _
    rw [← mul_div_assoc, div_eq_div_iff hP'_pos.ne' hP_pos.ne', hPP', hl_fac]
    calc (Nat.choose (n - 1) l₀.val : ℝ) * ((n - (l₀.val + 1)).factorial : ℝ) *
          (P' * ((j l₀ : ℝ) * ((l₀.val + 1 : ℝ) * ((l₀.val).factorial : ℝ))))
        = ((Nat.choose (n - 1) l₀.val : ℝ) * ((l₀.val).factorial : ℝ) *
            ((n - (l₀.val + 1)).factorial : ℝ)) *
          ((l₀.val + 1 : ℝ) * (j l₀ : ℝ)) * P' := by ring
      _ = ((n - 1).factorial : ℝ) * ((l₀.val + 1 : ℝ) * (j l₀ : ℝ)) * P' := by rw [hch]
  rw [Finset.sum_congr rfl hterm, Finset.sum_subset (Finset.filter_subset _ _) fun l₀ _ hl₀ ↦ by
    have hj0 : j l₀ = 0 := by simp at hl₀; omega
    simp [hj0]]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have hjsum : (∑ x : Fin M, (x.val + 1 : ℝ) * (j x : ℝ)) = (n : ℝ) := by
    have hnat := (mem_bellMultiIndices.mp hj).2
    exact_mod_cast hnat
  have hn_fac : ((n - 1).factorial : ℝ) * (n : ℝ) = (n.factorial : ℝ) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.factorial_succ, mul_comm]
  rw [hjsum, hn_fac, bellAlphaCoeff_def]

/-- General symmetric-row form of the first multivariate partial Bell polynomial recurrence. -/
theorem mul_mvPartialBellPoly_recurrence_one_of_invariant {r n_x n_y n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {M : Matrix (Fin r) (Fin (n_y ^ k)) ℝ}
    (hM : ∀ τ : Equiv.Perm (Fin k), M * uniformShuffleMatrix n_y k τ = M)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    M * mvPartialBellPoly g x n k * colKroneckerPow n X =
      M * (∑ i ∈ (Finset.Icc 1 (n - k + 1)).attach,
          (Nat.choose (n - 1) (i.1 - 1) : ℝ) •
            (flatKronecker (mvPartialBellPoly g x (n - i.1) (k - 1))
              (derivMatrix i.1 g x)).submatrix
              (finCongr (by rw [← pow_succ, Nat.sub_add_cancel hk]))
              (finCongr (by
                rw [← pow_add,
                  Nat.sub_add_cancel (le_trans (Finset.mem_Icc.mp i.2).2 (by omega))]))) *
        colKroneckerPow n X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let F : (Fin (n + 1 - (m + 1)) → ℕ) → Matrix (Fin r) (Fin 1) ℝ := fun j ↦
    if hj : j ∈ bellMultiIndices n (m + 1) then
      M * mvPartialBellBase g x n (m + 1) j hj * colKroneckerPow n X else 0
  have hLHS : M * mvPartialBellPoly g x n (m + 1) * colKroneckerPow n X =
      ∑ j ∈ bellMultiIndices n (m + 1), bellAlphaCoeff n j • F j := by
    rw [mvPartialBellPoly_def, Matrix.mul_sum, Matrix.sum_mul]
    trans ∑ a ∈ (bellMultiIndices n (m + 1)).attach, bellAlphaCoeff n a.1 • F a.1
    · exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [F, a.2, ↓reduceDIte, Matrix.mul_smul, Matrix.smul_mul]
    · exact Finset.sum_attach _ (fun j ↦ bellAlphaCoeff n j • F j)
  rw [hLHS, Matrix.mul_sum, Matrix.sum_mul]; symm
  let term : Fin (n + 1 - (m + 1)) → (Fin (n + 1 - (m + 1)) → ℕ) → Matrix (Fin r) (Fin 1) ℝ :=
    fun l₀ j ↦ ((Nat.choose (n - 1) l₀.val : ℝ) *
      bellAlphaCoeff (n - (l₀.val + 1))
        (fun l : Fin (n - (l₀.val + 1) + 1 - m) ↦
          j ⟨l.val, by have := l.isLt; omega⟩ - (if l.val = l₀.val then 1 else 0))) • F j
  trans ∑ l₀ : Fin (n + 1 - (m + 1)),
      ∑ j ∈ (bellMultiIndices n (m + 1)).filter (fun j ↦ 1 ≤ j l₀), term l₀ j
  · symm
    refine Finset.sum_bij
      (fun l₀ _ ↦ ⟨l₀.val + 1, Finset.mem_Icc.mpr ⟨by omega, by have := l₀.isLt; omega⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using Subtype.ext_iff.mp h))
      (fun i _ ↦ ⟨⟨i.1 - 1, by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp i.2; omega⟩,
        Finset.mem_univ _, Subtype.ext (by have := (Finset.mem_Icc.mp i.2).1; simp; omega)⟩)
      (fun l₀ _ ↦ ?_)
    symm
    let i := l₀.val + 1
    have hi1 : 1 ≤ i := by omega
    have hi2 : i ≤ n - (m + 1) + 1 := by have := l₀.isLt; omega
    change M * ((Nat.choose (n - 1) l₀.val : ℝ) •
        (flatKronecker (mvPartialBellPoly g x (n - i) m)
          (derivMatrix i g x)).submatrix (finCongr _) (finCongr _)) *
        colKroneckerPow n X = _
    rw [mvPartialBellPoly_def]
    have hexp : (flatKronecker
          (∑ j' ∈ (bellMultiIndices (n - i) m).attach,
            bellAlphaCoeff (n - i) j'.1 • mvPartialBellBase g x (n - i) m j'.1 j'.2)
          (derivMatrix i g x)).submatrix
          (finCongr (pow_succ n_y m))
          (finCongr (show n_x ^ n = n_x ^ (n - i) * n_x ^ i by
            rw [← pow_add, Nat.sub_add_cancel (by omega)])) =
        ∑ j' ∈ (bellMultiIndices (n - i) m).attach,
          bellAlphaCoeff (n - i) j'.1 •
            (flatKronecker (mvPartialBellBase g x (n - i) m j'.1 j'.2)
              (derivMatrix i g x)).submatrix
              (finCongr (pow_succ n_y m))
              (finCongr (show n_x ^ n = n_x ^ (n - i) * n_x ^ i by
                rw [← pow_add, Nat.sub_add_cancel (by omega)])) := by
      ext p q; simp [flatKronecker_apply, Matrix.sum_apply, Finset.sum_mul, mul_assoc]
    rw [hexp, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]
    trans ∑ j' ∈ bellMultiIndices (n - i) m,
        ((Nat.choose (n - 1) l₀.val : ℝ) * bellAlphaCoeff (n - i) j') •
          F (extendBellIndex (n := n) (m := m) (i := i) j')
    · trans ∑ j' ∈ (bellMultiIndices (n - i) m).attach,
          ((Nat.choose (n - 1) l₀.val : ℝ) * bellAlphaCoeff (n - i) j'.1) •
            F (extendBellIndex (n := n) (m := m) (i := i) j'.1)
      · refine Finset.sum_congr rfl fun j' _ ↦ ?_
        obtain ⟨σ, hσ⟩ := exists_perm_mvPartialBellBase_extend hkn hi1 hi2 g x j'.2
        have hj_mem := mem_bellMultiIndices_extendBellIndex hkn hi1 hi2 j'.2
        simp only [smul_smul, Matrix.mul_smul, Matrix.smul_mul]; congr 1
        have hsub_eq : (flatKronecker (mvPartialBellBase g x (n - i) m j'.1 j'.2)
              (derivMatrix i g x)).submatrix (finCongr _) (finCongr _) =
            mvPartialBellBasePerm g x n (m + 1) (extendBellIndex j'.1) hj_mem σ := hσ
        rw [hsub_eq, ← mul_mvPartialBellBasePerm_mul_of_invariant hM g x _ hj_mem σ X]
        simp only [F, hj_mem, ↓reduceDIte]
      · exact Finset.sum_attach (bellMultiIndices (n - i) m) fun j' ↦
          ((Nat.choose (n - 1) l₀.val : ℝ) * bellAlphaCoeff (n - i) j') •
            F (extendBellIndex (n := n) (m := m) (i := i) j')
    · refine Finset.sum_bij (fun j' _ ↦ extendBellIndex (n := n) (m := m) (i := i) j')
        (fun j' hj' ↦ Finset.mem_filter.mpr
          ⟨mem_bellMultiIndices_extendBellIndex hkn hi1 hi2 hj',
            by simp [extendBellIndex, i]⟩)
        (fun j₁ _ j₂ _ heq ↦ funext fun l ↦ by
          simpa [extendBellIndex, i, l.isLt] using
            congrFun heq ⟨l.val, by have := l.isLt; omega⟩)
        (fun j hj_filt ↦ ?_) (fun j' _ ↦ ?_)
      · obtain ⟨hj, hj_pos⟩ := Finset.mem_filter.mp hj_filt
        let j' : Fin (n - i + 1 - m) → ℕ := fun l ↦
          j ⟨l.val, by have := l.isLt; omega⟩ - (if l.val = l₀.val then 1 else 0)
        have hext : extendBellIndex (n := n) (m := m) (i := i) j' = j := by
          funext r; simp only [extendBellIndex, j', i, Nat.add_sub_cancel]
          by_cases hlt : r.val < n - (l₀.val + 1) + 1 - m
          · simp only [hlt, ↓reduceDIte]
            by_cases hr : r.val = l₀.val
            · have hreq : r = l₀ := Fin.ext hr; subst hreq; simp; omega
            · simp [hr]
          · simp only [hlt, ↓reduceDIte]
            have hvan := shrinkBellIndex_vanish hj l₀ hj_pos r (by omega)
            by_cases hr : r.val = l₀.val
            · have hreq : r = l₀ := Fin.ext hr; subst hreq; simp at hvan ⊢; omega
            · simp [show r ≠ l₀ from fun h ↦ hr (congrArg Fin.val h)] at hvan
              simp [hr, hvan]
        have hj'_mem : j' ∈ bellMultiIndices (n - i) m := by
          obtain ⟨hk_q, hn_q⟩ := mem_bellMultiIndices.mp hj
          rw [← hext] at hk_q hn_q
          have hlen : n - i + 1 - m ≤ n + 1 - (m + 1) := by have := l₀.isLt; omega
          have hmul : ∀ l : Fin (n + 1 - (m + 1)),
              (l.val + 1) * (if hl : l.val < n - i + 1 - m then j' ⟨l.val, hl⟩ else 0) =
                if hl : l.val < n - i + 1 - m then (l.val + 1) * j' ⟨l.val, hl⟩ else 0 :=
            fun l ↦ by by_cases hl : l.val < n - i + 1 - m <;> simp [hl]
          simp only [extendBellIndex, Finset.sum_add_distrib, mul_add, sum_dite_lt hlen j',
            hmul, sum_dite_lt hlen (fun a ↦ (a.val + 1) * j' a)] at hk_q hn_q
          rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ by simp [i, Fin.ext_iff.not.mp hl])
            (fun h ↦ absurd (Finset.mem_univ _) h)] at hk_q hn_q
          simp only [i, Nat.add_sub_cancel, ↓reduceIte, mul_one] at hk_q hn_q
          change (∑ l, (l.val + 1) * j' l) + (l₀.val + 1) = n at hn_q
          exact mem_bellMultiIndices.mpr ⟨Nat.succ.inj hk_q, by omega⟩
        exact ⟨j', hj'_mem, hext⟩
      · dsimp only [term, i]
        have hsh : (fun l : Fin (n - (l₀.val + 1) + 1 - m) ↦
            extendBellIndex (n := n) (m := m) (i := l₀.val + 1) j'
              ⟨l.val, by have := l.isLt; omega⟩ -
              (if l.val = l₀.val then 1 else 0)) = j' := by
          funext l; simp [extendBellIndex, l.isLt]
        rw [hsh]
  · simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter]
    dsimp only [term]
    rw [← Finset.sum_smul, sum_choose_bellAlphaCoeff_shrink hkn hj]

/-- First recurrence relation for multivariate matrix-valued partial Bell polynomials sandwiched
between `rowKroneckerPow k D` and `colKroneckerPow n X`. -/
theorem mvPartialBellPoly_recurrence_one {n_x n_y n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (D : Matrix (Fin 1) (Fin n_y) ℝ)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    rowKroneckerPow k D * mvPartialBellPoly g x n k * colKroneckerPow n X =
      rowKroneckerPow k D *
        (∑ i ∈ (Finset.Icc 1 (n - k + 1)).attach,
          (Nat.choose (n - 1) (i.1 - 1) : ℝ) •
            (flatKronecker (mvPartialBellPoly g x (n - i.1) (k - 1))
              (derivMatrix i.1 g x)).submatrix
              (finCongr (by rw [← pow_succ, Nat.sub_add_cancel hk]))
              (finCongr (by
                rw [← pow_add,
                  Nat.sub_add_cancel (le_trans (Finset.mem_Icc.mp i.2).2 (by omega))]))) *
        colKroneckerPow n X :=
  mul_mvPartialBellPoly_recurrence_one_of_invariant hk hkn
    (rowKroneckerPow_mul_uniformShuffleMatrix D) g x X


/-- Rectangular commutation matrices are not symmetric in their dimension indices without
transposition: `K_{2, 3}` and `K_{3, 2}` differ at entry `(1, 2)`. -/
theorem commutationMatrix_two_three_ne_swap :
    (commutationMatrix 2 3).submatrix id (finCongr (Nat.mul_comm 2 3)) ≠
      commutationMatrix 3 2 := by
  intro h
  have h12 := congrFun (congrFun h (1 : Fin 6)) (2 : Fin 6)
  revert h12
  simp +decide [commutationMatrix_def, Matrix.kroneckerComm_apply]

end Papers.arxiv_2312_10491
