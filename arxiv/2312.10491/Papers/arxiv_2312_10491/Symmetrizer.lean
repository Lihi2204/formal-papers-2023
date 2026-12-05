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
public import Papers.arxiv_2312_10491.ShuffleRecurrence

/-!
# Holmquist Symmetrizer Matrix and Symmetric-Tensor Polarization

This module formalizes Appendix B of Evers and Kontny (`arXiv:2312.10491v1`) under standard
Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

* `iteratedColKronecker` and `iteratedRowKronecker`: `m`-fold vector Kronecker products.
* `symmetrizerMatrix_mul_iteratedColKronecker` and `existsUnique_symmetrizerMatrix`:
  characterizing action and uniqueness of Holmquist's symmetrizer matrix `S_{n, m}`.
* `transpose_symmetrizerMatrix`, `symmetrizerMatrix_mul_self`,
  `iteratedRowKronecker_mul_symmetrizerMatrix`, and `symmetrizerMatrix_mul_colKroneckerPow`:
  symmetry, idempotence, row action, and diagonal Kronecker-power invariance.
* `symmetrizerMatrix_two`, `quadraticForm_colKroneckerPow_two`, `symmetrizerMatrix_two_two`,
  `vecMul_symmetrizerMatrix_two_two`, and `row_mul_symmetrizerMatrix_two_two`: bivariate
  second-order symmetrizer formulas and quadratic-form non-uniqueness examples.
* `polarization_colKroneckerPow` and `eq_of_isSymmRight_of_forall_colKroneckerPow_eq`:
  finite-difference polarization proving uniqueness of right-symmetrized derivative matrices.

## Source correspondence

* Appendix B, Definition 5, Examples 2--3, and uniqueness of symmetrized derivative matrices.

## Formalization Notes

* Appendix B Example 2 omits `1 / 2` on `(a₂ + a₃) x₁ x₂` in one scalar display while its
  row-vector differential `(a₁, (a₂ + a₃) / 2, (a₂ + a₃) / 2, a₄) (dx)^{\otimes 2}` is exact; see
  `quadraticForm_colKroneckerPow_two`, `quadraticForm_half_ne_omitted_cross_half`, and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10491

open scoped Matrix
/-! ### Holmquist Symmetrizer Matrix and Symmetric-Tensor Polarization -/

/-- Iterated column-vector Kronecker product `v_0 ⊗ v_1 ⊗ ⋯ ⊗ v_{m-1}` of size `d^m × 1`. -/
def iteratedColKronecker {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d ^ m)) (Fin 1) ℝ :=
  (Matrix.iteratedLexKronecker fun s : Fin m ↦ vecToCol (v s)).submatrix
    (finCongr (Fin.prod_const m d).symm)
    (finCongr ((Fin.prod_const m 1).trans (one_pow m)).symm)

theorem iteratedColKronecker_def {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    iteratedColKronecker v =
      (Matrix.iteratedLexKronecker fun s : Fin m ↦ vecToCol (v s)).submatrix
        (finCongr (Fin.prod_const m d).symm)
        (finCongr ((Fin.prod_const m 1).trans (one_pow m)).symm) := rfl

/-- Iterated row-vector Kronecker product `v_0' ⊗ v_1' ⊗ ⋯ ⊗ v_{m-1}'` of size `1 × d^m`. -/
def iteratedRowKronecker {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin 1) (Fin (d ^ m)) ℝ :=
  (Matrix.iteratedLexKronecker fun s : Fin m ↦ vecToRow (v s)).submatrix
    (finCongr ((Fin.prod_const m 1).trans (one_pow m)).symm)
    (finCongr (Fin.prod_const m d).symm)

theorem iteratedRowKronecker_def {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    iteratedRowKronecker v =
      (Matrix.iteratedLexKronecker fun s : Fin m ↦ vecToRow (v s)).submatrix
        (finCongr ((Fin.prod_const m 1).trans (one_pow m)).symm)
        (finCongr (Fin.prod_const m d).symm) := rfl

private theorem iteratedColKronecker_apply_lex {d m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (idx : Fin m → Fin d) (z : Fin 1) :
    iteratedColKronecker v
      (finCongr (Fin.prod_const m d) (Matrix.lexMultiIndexEquiv (fun _ : Fin m ↦ d) idx)) z =
      ∏ s : Fin m, v s (idx s) := by
  rw [iteratedColKronecker_def, Matrix.submatrix_apply]
  have hr : finCongr (Fin.prod_const m d).symm
      (finCongr (Fin.prod_const m d) (Matrix.lexMultiIndexEquiv _ idx)) =
      Matrix.lexMultiIndexEquiv _ idx := by ext; simp
  have hc : finCongr ((Fin.prod_const m 1).trans (one_pow m)).symm z =
      Matrix.lexMultiIndexEquiv (fun _ : Fin m ↦ 1) (fun _ ↦ 0) := by
    ext
    have h1 := (Matrix.lexMultiIndexEquiv (fun _ : Fin m ↦ 1) (fun _ ↦ 0)).isLt
    simp only [Fin.prod_const, one_pow] at h1; simp [Subsingleton.elim z 0]; omega
  rw [hr, hc, Matrix.iteratedLexKronecker_apply_lex]; rfl

@[simp]
theorem transpose_iteratedColKronecker {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    (iteratedColKronecker v)ᵀ = iteratedRowKronecker v := by
  rw [iteratedColKronecker_def, iteratedRowKronecker_def, Matrix.transpose_submatrix,
    Matrix.transpose_iteratedLexKronecker]; rfl

@[simp]
theorem iteratedColKronecker_const {d m : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    iteratedColKronecker (fun _ : Fin m ↦ x) = colKroneckerPow m (vecToCol x) := by
  rw [iteratedColKronecker_def, colKroneckerPow_def, kroneckerPow_def, Matrix.submatrix_submatrix]
  rfl

private theorem uniformShuffleMatrix_mul_iteratedColKronecker {n m : ℕ}
    (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    uniformShuffleMatrix n m σ * iteratedColKronecker v =
      iteratedColKronecker (fun s ↦ v (σ.symm s)) := by
  have hcomm := dangeli_kronecker_comm (fun _ : Fin m ↦ n) (fun _ : Fin m ↦ 1)
    (fun s ↦ vecToCol (v s)) σ
  rw [shuffleMatrix_const_one_eq_one, Matrix.mul_one] at hcomm
  rw [uniformShuffleMatrix_def, iteratedColKronecker_def, Matrix.submatrix_mul_equiv, hcomm,
    iteratedColKronecker_def]

/-- Characteristic action of the Holmquist symmetrizer matrix `S_{n, m}` on an iterated
column-vector Kronecker product. -/
theorem symmetrizerMatrix_mul_iteratedColKronecker {n m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    symmetrizerMatrix n m * iteratedColKronecker v =
      ((m.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
        iteratedColKronecker (fun s ↦ v (σ s)) := by
  rw [symmetrizerMatrix_def, Matrix.smul_mul, Matrix.sum_mul]; congr 1
  simp_rw [uniformShuffleMatrix_mul_iteratedColKronecker]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun _ ↦ rfl

private theorem mul_iteratedColKronecker_single {r d m : ℕ}
    (M : Matrix (Fin r) (Fin (d ^ m)) ℝ) (i : Fin r) (c : Fin (d ^ m)) :
    (M * iteratedColKronecker fun s ↦
      EuclideanSpace.single
        ((Matrix.lexMultiIndexEquiv (fun _ : Fin m ↦ d)).symm
          (finCongr (Fin.prod_const m d).symm c) s) 1) i 0 = M i c := by
  let idx := (Matrix.lexMultiIndexEquiv (fun _ : Fin m ↦ d)).symm
    (finCongr (Fin.prod_const m d).symm c)
  rw [Matrix.mul_apply, ← (finCongr (Fin.prod_const m d)).sum_comp,
    ← (Matrix.lexMultiIndexEquiv (fun _ : Fin m ↦ d)).sum_comp]
  simp_rw [iteratedColKronecker_apply_lex]
  rw [Finset.sum_eq_single idx]
  · have hc : finCongr (Fin.prod_const m d) (Matrix.lexMultiIndexEquiv _ idx) = c := by simp [idx]
    have h1 : (∏ s : Fin m, (EuclideanSpace.single (idx s) (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)) (idx s)) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp
    rw [hc, h1, mul_one]
  · intro u _ hu
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hu
    have h0 : (∏ s : Fin m, (EuclideanSpace.single (idx s) (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)) (u s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])
    rw [h0, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Existence and uniqueness of the Holmquist symmetrizer matrix `S_{n, m}` determined by its
action on all iterated column-vector Kronecker products. -/
theorem existsUnique_symmetrizerMatrix (n m : ℕ) :
    ∃! S : Matrix (Fin (n ^ m)) (Fin (n ^ m)) ℝ,
      ∀ v : Fin m → EuclideanSpace ℝ (Fin n),
        S * iteratedColKronecker v =
          ((m.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
            iteratedColKronecker (fun s ↦ v (σ s)) := by
  refine ⟨symmetrizerMatrix n m, symmetrizerMatrix_mul_iteratedColKronecker, fun S hS ↦ ?_⟩
  ext i c
  rw [← mul_iteratedColKronecker_single S i c,
    ← mul_iteratedColKronecker_single (symmetrizerMatrix n m) i c, hS,
    symmetrizerMatrix_mul_iteratedColKronecker]

/-- The Holmquist symmetrizer matrix `symmetrizerMatrix n m` is symmetric. -/
@[simp]
theorem transpose_symmetrizerMatrix (n m : ℕ) :
    (symmetrizerMatrix n m)ᵀ = symmetrizerMatrix n m := by
  rw [symmetrizerMatrix_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1; simp_rw [transpose_uniformShuffleMatrix]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun _ ↦ rfl

/-- Right shuffle invariance of `symmetrizerMatrix n m`. -/
@[simp]
theorem symmetrizerMatrix_mul_uniformShuffleMatrix (n m : ℕ) (σ : Equiv.Perm (Fin m)) :
    symmetrizerMatrix n m * uniformShuffleMatrix n m σ = symmetrizerMatrix n m := by
  rw [symmetrizerMatrix_def, Matrix.smul_mul, Matrix.sum_mul]; congr 1
  simp_rw [uniformShuffleMatrix_mul]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ ↦ rfl

/-- Left shuffle invariance of `symmetrizerMatrix n m`. -/
@[simp]
theorem uniformShuffleMatrix_mul_symmetrizerMatrix (n m : ℕ) (σ : Equiv.Perm (Fin m)) :
    uniformShuffleMatrix n m σ * symmetrizerMatrix n m = symmetrizerMatrix n m := by
  rw [symmetrizerMatrix_def, Matrix.mul_smul, Matrix.mul_sum]; congr 1
  simp_rw [uniformShuffleMatrix_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl

/-- Right-invariance under `symmetrizerMatrix n m` is equivalent to right-invariance under every
`uniformShuffleMatrix n m σ`. -/
theorem mul_symmetrizerMatrix_eq_self_iff {r n m : ℕ} (M : Matrix (Fin r) (Fin (n ^ m)) ℝ) :
    M * symmetrizerMatrix n m = M ↔
      ∀ σ : Equiv.Perm (Fin m), M * uniformShuffleMatrix n m σ = M := by
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  refine ⟨fun hM σ ↦ ?_, fun hM ↦ ?_⟩
  · rw [← hM, Matrix.mul_assoc, symmetrizerMatrix_mul_uniformShuffleMatrix]
  · rw [symmetrizerMatrix_def, Matrix.mul_smul, Matrix.mul_sum]
    simp only [hM, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hfac, one_smul]

/-- Idempotence of the Holmquist symmetrizer matrix: `S_{n, m} * S_{n, m} = S_{n, m}`. -/
@[simp]
theorem symmetrizerMatrix_mul_self (n m : ℕ) :
    symmetrizerMatrix n m * symmetrizerMatrix n m = symmetrizerMatrix n m :=
  (mul_symmetrizerMatrix_eq_self_iff _).mpr (symmetrizerMatrix_mul_uniformShuffleMatrix n m)

/-- Right action of `symmetrizerMatrix n m` on an iterated row-vector Kronecker product. -/
theorem iteratedRowKronecker_mul_symmetrizerMatrix {n m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    iteratedRowKronecker v * symmetrizerMatrix n m =
      ((m.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
        iteratedRowKronecker (fun s ↦ v (σ s)) := by
  rw [← transpose_iteratedColKronecker, ← transpose_symmetrizerMatrix, ← Matrix.transpose_mul,
    symmetrizerMatrix_mul_iteratedColKronecker, Matrix.transpose_smul, Matrix.transpose_sum]
  simp_rw [transpose_iteratedColKronecker]

/-- Any `m`-fold column Kronecker power `X^{\otimes m}` is fixed by `symmetrizerMatrix n m`. -/
@[simp]
theorem symmetrizerMatrix_mul_colKroneckerPow {n m : ℕ} (X : Matrix (Fin n) (Fin 1) ℝ) :
    symmetrizerMatrix n m * colKroneckerPow m X = colKroneckerPow m X := by
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← vecToCol_colToVec X, ← iteratedColKronecker_const,
    symmetrizerMatrix_mul_iteratedColKronecker]
  simp only [iteratedColKronecker_const, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hfac, one_smul]

/-- Closed-form expression for the second-order symmetrizer matrix:
`S_{d, 2} = (1 / 2) (I_{d^2} + K_{d, d})` up to canonical `sq d` index casts. -/
theorem symmetrizerMatrix_two (d : ℕ) :
    symmetrizerMatrix d 2 =
      (1 / 2 : ℝ) • ((1 : Matrix (Fin (d ^ 2)) (Fin (d ^ 2)) ℝ) +
        (commutationMatrix d d).submatrix (finCongr (sq d)) (finCongr (sq d))) := by
  rw [symmetrizerMatrix_def,
    show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide), uniformShuffleMatrix_one,
    show ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num]
  congr 2; ext p q
  obtain ⟨u, hu⟩ := (Matrix.lexMultiIndexEquiv (fun _ : Fin 2 ↦ d)).surjective
    (finCongr (Fin.prod_const 2 d).symm p)
  obtain ⟨v, hv⟩ := (Matrix.lexMultiIndexEquiv (fun _ : Fin 2 ↦ d)).surjective
    (finCongr (Fin.prod_const 2 d).symm q)
  have hp : finCongr (Fin.prod_const 2 d).symm p = Matrix.lexMultiIndexEquiv _ u := hu.symm
  have hq : finCongr (Fin.prod_const 2 d).symm q = Matrix.lexMultiIndexEquiv _ v := hv.symm
  have hp2 : finCongr (sq d) p = finProdFinEquiv (u 0, u 1) := by
    have := congrArg (finCongr (Fin.prod_univ_two fun _ : Fin 2 ↦ d)) hp
    rw [Matrix.lexMultiIndexEquiv_fin_two] at this; ext; simpa [sq] using congrArg Fin.val this
  have hq2 : finCongr (sq d) q = finProdFinEquiv (v 0, v 1) := by
    have := congrArg (finCongr (Fin.prod_univ_two fun _ : Fin 2 ↦ d)) hq
    rw [Matrix.lexMultiIndexEquiv_fin_two] at this; ext; simpa [sq] using congrArg Fin.val this
  rw [uniformShuffleMatrix_def, Matrix.submatrix_apply, hp, hq,
    shuffleMatrix_eq_kroneckerPermMatrix, Matrix.kroneckerPermMatrix_apply,
    Matrix.submatrix_apply, hp2, hq2, commutationMatrix_def, Matrix.submatrix_apply,
    finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply,
    Matrix.kroneckerComm_apply]
  refine if_congr ?_ rfl rfl
  rw [← Equiv.eq_symm_apply, Matrix.lexPermEquiv_symm_lexMultiIndexEquiv,
    EmbeddingLike.apply_eq_iff_eq, funext_iff, Fin.forall_fin_two, Prod.swap_prod_mk,
    Prod.mk.injEq]; simp [and_comm]

/-- Quadratic-form expansion on `ℝ^2` showing that unsymmetrized and symmetrized `1 × 4`
coefficient rows yield identical values on `colKroneckerPow 2 (vecToCol x)`. -/
theorem quadraticForm_colKroneckerPow_two (a₁ a₂ a₃ a₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.of (fun _ : Fin 1 ↦ ![a₁, a₂, a₃, a₄]) * colKroneckerPow 2 (vecToCol x)) 0 0 =
      a₁ * (x 0) ^ 2 + (a₂ + a₃) * x 0 * x 1 + a₄ * (x 1) ^ 2 ∧
    Matrix.of (fun _ : Fin 1 ↦ ![a₁, a₂, a₃, a₄]) * colKroneckerPow 2 (vecToCol x) =
      Matrix.of (fun _ : Fin 1 ↦ ![a₁, (a₂ + a₃) / 2, (a₂ + a₃) / 2, a₄]) *
        colKroneckerPow 2 (vecToCol x) := by
  have heval : ∀ b₁ b₂ b₃ b₄ : ℝ,
      (Matrix.of (fun _ : Fin 1 ↦ ![b₁, b₂, b₃, b₄]) * colKroneckerPow 2 (vecToCol x)) 0 0 =
        b₁ * (x 0) ^ 2 + (b₂ + b₃) * x 0 * x 1 + b₄ * (x 1) ^ 2 := fun b₁ b₂ b₃ b₄ ↦ by
    have hc : ∀ (i j : Fin 2) (k : Fin 4), k.val = j.val + 2 * i.val →
        colKroneckerPow 2 (vecToCol x) k 0 = x i * x j := fun i j k hk ↦ by
      have hkeq : k = finCongr (Fin.prod_const 2 2)
          (Matrix.lexMultiIndexEquiv (fun _ : Fin 2 ↦ 2) ![i, j]) := by
        ext; fin_cases i <;> fin_cases j <;>
          simp +decide [Matrix.lexMultiIndexEquiv_fin_two, hk]
      rw [hkeq, colKroneckerPow_apply_lex, Fin.prod_univ_two]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hc 0 0 0 rfl, hc 0 1 1 rfl, hc 1 0 2 rfl, hc 1 1 3 rfl]; ring
  refine ⟨heval a₁ a₂ a₃ a₄, ?_⟩
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, heval, heval]; ring

/-- Explicit `4 × 4` matrix entries of the bivariate second-order symmetrizer `S_{2, 2}`. -/
theorem symmetrizerMatrix_two_two :
    symmetrizerMatrix 2 2 =
      Matrix.of ![![1, 0, 0, 0], ![0, (1 / 2 : ℝ), 1 / 2, 0],
        ![0, (1 / 2 : ℝ), 1 / 2, 0], ![0, 0, 0, 1]] := by
  rw [symmetrizerMatrix_two]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [commutationMatrix_def, Matrix.kroneckerComm_apply] <;> norm_num

/-- Vector-matrix right action of `symmetrizerMatrix 2 2` on `[a₁, a₂, a₃, a₄]`. -/
theorem vecMul_symmetrizerMatrix_two_two (a₁ a₂ a₃ a₄ : ℝ) :
    ![a₁, a₂, a₃, a₄] ᵥ* symmetrizerMatrix 2 2 = ![a₁, (a₂ + a₃) / 2, (a₂ + a₃) / 2, a₄] := by
  rw [symmetrizerMatrix_two_two]; ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;> ring

/-- Row-matrix right action of `symmetrizerMatrix 2 2` on a `1 × 4` row vector. -/
theorem row_mul_symmetrizerMatrix_two_two (a₁ a₂ a₃ a₄ : ℝ) :
    Matrix.of (fun _ : Fin 1 ↦ ![a₁, a₂, a₃, a₄]) * symmetrizerMatrix 2 2 =
      Matrix.of (fun _ : Fin 1 ↦ ![a₁, (a₂ + a₃) / 2, (a₂ + a₃) / 2, a₄]) := by
  ext i j; rw [Subsingleton.elim i 0]
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using
    congrFun (vecMul_symmetrizerMatrix_two_two a₁ a₂ a₃ a₄) j

/-- Finite-difference polarization identity expressing `m! • (S_{d, m} * (v_0 ⊗ ⋯ ⊗ v_{m-1}))`
as a signed sum of pure Kronecker powers `(\sum_{a ∈ S} v_a)^{\otimes m}`. -/
theorem polarization_colKroneckerPow {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        ((-1 : ℝ) ^ (m - S.card)) • colKroneckerPow m (vecToCol (∑ a ∈ S, v a)) =
      (m.factorial : ℝ) • (symmetrizerMatrix d m * iteratedColKronecker v) := by
  rw [symmetrizerMatrix_mul_iteratedColKronecker, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]
  ext p z; rw [Subsingleton.elim z 0]
  obtain ⟨idx, hp⟩ := (Matrix.lexMultiIndexEquiv (fun _ : Fin m ↦ d)).surjective
    (finCongr (Fin.prod_const m d).symm p)
  have hp' : p = finCongr (Fin.prod_const m d) (Matrix.lexMultiIndexEquiv _ idx) := by
    ext; simpa using (congrArg Fin.val hp).symm
  rw [hp']
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, colKroneckerPow_apply_lex,
    iteratedColKronecker_apply_lex, vecToCol_apply]
  have hexpand : ∀ S : Finset (Fin m),
      (∏ q : Fin m, (∑ a ∈ S, v a) (idx q)) =
        ∑ f ∈ (Finset.univ : Finset (Fin m → Fin m)).filter
          (fun f ↦ Finset.image f Finset.univ ⊆ S), ∏ q : Fin m, v (f q) (idx q) := fun S ↦ by
    have hcoord : ∀ q : Fin m, (∑ a ∈ S, v a) (idx q) = ∑ a : S, v a.1 (idx q) := fun q ↦ by
      change (EuclideanSpace.proj (idx q)) (∑ a ∈ S, v a) =
        ∑ a : S, (EuclideanSpace.proj (idx q)) (v a.1)
      rw [map_sum (EuclideanSpace.proj (idx q)) v S, ← Finset.sum_coe_sort S]
    simp_rw [hcoord]; rw [Fintype.prod_sum]
    refine Finset.sum_nbij (fun g s ↦ (g s).1)
      (fun g _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.image_subset_iff.mpr fun s _ ↦ (g s).2⟩)
      (fun _ _ _ _ h ↦ funext fun s ↦ Subtype.ext (congrFun h s)) (fun f hf ↦ ?_)
      (fun _ _ ↦ rfl)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.image_subset_iff] at hf
    exact ⟨fun s ↦ ⟨f s, hf s trivial⟩, Finset.mem_univ _, rfl⟩
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun f ↦
    (Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ Finset.image f Finset.univ ⊆ S))]
  · simp_rw [← Finset.sum_mul]
    have hinner : ∀ f : Fin m → Fin m,
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter
          (fun S ↦ Finset.image f Finset.univ ⊆ S), (-1 : ℝ) ^ (m - S.card)) =
          if Function.Bijective f then 1 else 0 := fun f ↦ by
      let Im := Finset.image f Finset.univ
      let U := (Finset.univ : Finset (Fin m)) \ Im
      have hbij_pow :
          (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ Im ⊆ S),
            (-1 : ℝ) ^ (m - S.card)) =
          ∑ T ∈ U.powerset, (∏ _ ∈ T, (1 : ℝ)) * (∏ _ ∈ U \ T, (-1 : ℝ)) := by
        symm
        refine Finset.sum_bij (fun T _ ↦ Im ∪ T) (fun _ _ ↦ by simp [Im])
          (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
          (fun S hS ↦ ⟨S \ Im, Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
              subset_rfl),
            Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2⟩)
          (fun T _ ↦ ?_)
        · rw [Finset.mem_powerset] at hT₁ hT₂
          have hd₁ := Disjoint.mono_right hT₁ disjoint_sdiff_self_right
          have hd₂ := Disjoint.mono_right hT₂ disjoint_sdiff_self_right
          simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂]
            using congrArg (· \ Im) heq
        · have hsdiff : U \ T = (Finset.univ : Finset (Fin m)) \ (Im ∪ T) := by ext x; simp [U]
          have hcard : ((Finset.univ : Finset (Fin m)) \ (Im ∪ T)).card = m - (Im ∪ T).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          simp [hsdiff, hcard]
      rw [hbij_pow, ← Finset.prod_add, show (1 : ℝ) + -1 = 0 by ring, Finset.prod_const,
        zero_pow_eq]
      refine if_congr ?_ rfl rfl
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.subset_iff,
        ← Finite.surjective_iff_bijective]
      simp [Im, Function.Surjective]
    simp_rw [hinner, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    symm
    exact Finset.sum_bij (fun σ _ ↦ (σ : Fin m → Fin m))
      (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
      (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
      (fun f hf ↦ ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · intro _ _; simp

/-- Symmetric-tensor polarization theorem: two right-symmetrized `r × d^m` matrices that agree
on all pure Kronecker powers `colKroneckerPow m (vecToCol v)` are equal. -/
theorem eq_of_isSymmRight_of_forall_colKroneckerPow_eq {r d m : ℕ}
    {M₁ M₂ : Matrix (Fin r) (Fin (d ^ m)) ℝ}
    (h₁ : M₁ * symmetrizerMatrix d m = M₁) (h₂ : M₂ * symmetrizerMatrix d m = M₂)
    (h : ∀ v : EuclideanSpace ℝ (Fin d),
      M₁ * colKroneckerPow m (vecToCol v) = M₂ * colKroneckerPow m (vecToCol v)) :
    M₁ = M₂ := by
  have hall : ∀ v : Fin m → EuclideanSpace ℝ (Fin d),
      M₁ * iteratedColKronecker v = M₂ * iteratedColKronecker v := fun v ↦ by
    have hp1 := congrArg (M₁ * ·) (polarization_colKroneckerPow v)
    have hp2 := congrArg (M₂ * ·) (polarization_colKroneckerPow v)
    simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, h₁, h₂] at hp1 hp2
    have hsum :
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℝ) ^ (m - S.card) • (M₁ * colKroneckerPow m (vecToCol (∑ a ∈ S, v a))) =
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℝ) ^ (m - S.card) • (M₂ * colKroneckerPow m (vecToCol (∑ a ∈ S, v a))) :=
      Finset.sum_congr rfl fun S _ ↦ by rw [h]
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (hp1.symm.trans (hsum.trans hp2))
  ext i c
  rw [← mul_iteratedColKronecker_single M₁ i c, ← mul_iteratedColKronecker_single M₂ i c, hall]


/-- Concrete evaluation at `a = (0, 1, 1, 0)` and `x = (1, 1)` confirming the factor `1 / 2` on
the cross term of `(1 / 2) a' x^{\otimes 2}`. -/
theorem quadraticForm_half_ne_omitted_cross_half :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (1 / 2 : ℝ) *
        (Matrix.of (fun _ : Fin 1 ↦ ![(0 : ℝ), 1, 1, 0]) *
          colKroneckerPow 2 (vecToCol x)) 0 0 = 1 ∧
      (1 / 2 : ℝ) * (0 : ℝ) * (x 0) ^ 2 + ((1 : ℝ) + 1) * x 0 * x 1 +
        (1 / 2 : ℝ) * 0 * (x 1) ^ 2 = 2 ∧
      (1 / 2 : ℝ) *
        (Matrix.of (fun _ : Fin 1 ↦ ![(0 : ℝ), 1, 1, 0]) *
          colKroneckerPow 2 (vecToCol x)) 0 0 ≠
      (1 / 2 : ℝ) * (0 : ℝ) * (x 0) ^ 2 + ((1 : ℝ) + 1) * x 0 * x 1 +
        (1 / 2 : ℝ) * 0 * (x 1) ^ 2 := by
  intro x
  have hq := (quadraticForm_colKroneckerPow_two 0 1 1 0 x).1
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 1 := rfl
  rw [hx0, hx1] at hq ⊢
  rw [hq]
  norm_num

end Papers.arxiv_2312_10491
