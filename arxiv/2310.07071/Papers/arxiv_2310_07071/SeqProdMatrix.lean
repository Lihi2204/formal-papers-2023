module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bairrington, "Bonded Trajectories
   of the $3x+\gamma$ Problem", arXiv:2310.07071 (v1), https://arxiv.org/abs/2310.07071.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2310_07071.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Matrix Power Identities and Sequential-Product Determinant Correspondence

This module formalizes the matrix exponent rules for $\mathcal{P}$ and $\mathcal{D}_n$, the entry
formulas for $\mathcal{M}_n$, the general sequential-product matrix
$\mathcal{M}(b_0, \dots, b_{n-1})$, the invertible exponent transformation matrices, and the
Leibniz-term and determinant correspondence between sequential-product and row-circulant matrices
for `arXiv:2310.07071v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_07071.cyclicPermMatrix_mul_transpose`,
  `Papers.arxiv_2310_07071.transpose_mul_cyclicPermMatrix`,
  `Papers.arxiv_2310_07071.cyclicPermMatrix_pow_apply`,
  `Papers.arxiv_2310_07071.cyclicPermMatrix_pow_self`: orthogonality and power rules for
  $\mathcal{P}$.
- `Papers.arxiv_2310_07071.loopMatrixD_pow_apply`,
  `Papers.arxiv_2310_07071.loopMatrixD_pow_oneCount_of_sum`,
  `Papers.arxiv_2310_07071.loopMatrixM_apply`,
  `Papers.arxiv_2310_07071.loopMatrixM_col_zero`: powers of $\mathcal{D}_n$ and entries of
  $\mathcal{M}_n$.
- `Papers.arxiv_2310_07071.seqProdMatrix`,
  `Papers.arxiv_2310_07071.loopMatrixM_eq_seqProdMatrix_int`,
  `Papers.arxiv_2310_07071.loopMatrixM_eq_seqProdMatrix`: general sequential-product matrix
  $\mathcal{M}(b_0, \dots, b_{n-1})$ and bridges to $\mathcal{M}_n$.
- `Papers.arxiv_2310_07071.exponentTransformMatrix`,
  `Papers.arxiv_2310_07071.exponentTransformInvMatrix`,
  `Papers.arxiv_2310_07071.exponentTransformInvMatrix_mul`,
  `Papers.arxiv_2310_07071.exponentTransformMatrix_mul_inv`,
  `Papers.arxiv_2310_07071.isUnit_exponentTransformMatrix`,
  `Papers.arxiv_2310_07071.errata_exponentTransformMatrix_det_counterexamples`: exponent linear
  transformation matrices, two-sided inverse identity for $n \ge 2$, and determinant
  counterexamples.
- `Papers.arxiv_2310_07071.seqProdCirculantVec`,
  `Papers.arxiv_2310_07071.seqProdCirculantVec_eq_prod_rpow_exponentTransformMatrix`,
  `Papers.arxiv_2310_07071.loopWeightZ_eq_seqProdCirculantVec`,
  `Papers.arxiv_2310_07071.loopMatrixR_eq_rowCirculant_seqProdCirculantVec`,
  `Papers.arxiv_2310_07071.revPerm`,
  `Papers.arxiv_2310_07071.sign_revPerm_eq`,
  `Papers.arxiv_2310_07071.seqProdMatrix_leibniz_term_eq`,
  `Papers.arxiv_2310_07071.seqProdMatrix_leibniz_term_eq_of_rel`,
  `Papers.arxiv_2310_07071.det_seqProdMatrix_eq_sign_mul_det_rowCirculant`,
  `Papers.arxiv_2310_07071.det_seqProdMatrix_eq_neg_one_pow_mul_det_rowCirculant`,
  `Papers.arxiv_2310_07071.abs_det_seqProdMatrix_eq_abs_det_rowCirculant`: geometric-mean
  circulant map, reversal involution $\theta$ with sign $(-1)^{\binom{n}{2}}$, Leibniz-term
  correspondence, and determinant identities.

## Source correspondence

- `Thesis_wo_USTC.tex` (`arXiv:2310.07071v1`):
  - `\label{cal_p}` (`L1007-1017`): `cyclicPermMatrix_mul_transpose`,
    `transpose_mul_cyclicPermMatrix`, `cyclicPermMatrix_pow_apply`, `cyclicPermMatrix_pow_self`.
  - `\label{exp_rule}` (`L1062-1084`): `loopMatrixD_pow_apply`, `loopMatrixD_pow_oneCount_of_sum`.
  - `\label{m_n}` (`L1209-1217`): `loopMatrixM_apply`, `loopMatrixM_col_zero`.
  - `\label{gen_m}` (`L2280-2289`): `seqProdMatrix`, `loopMatrixM_eq_seqProdMatrix_int`,
    `loopMatrixM_eq_seqProdMatrix`.
  - `\label{circulant_proof}` (`L2314-2336`), `\label{circulant_proof_2}` (`L2340-2363`):
    `exponentTransformMatrix`, `exponentTransformInvMatrix`, `exponentTransformInvMatrix_mul`,
    `exponentTransformMatrix_mul_inv`, `isUnit_exponentTransformMatrix`,
    `seqProdCirculantVec_eq_prod_rpow_exponentTransformMatrix`,
    `errata_exponentTransformMatrix_det_counterexamples`.
  - `\label{z_i}` / `\label{a_b}` (`L2238-2250`, `L2277-2380`): `seqProdCirculantVec`,
    `loopWeightZ_eq_seqProdCirculantVec`, `loopMatrixR_eq_rowCirculant_seqProdCirculantVec`,
    `revPerm`, `sign_revPerm_eq`, `seqProdMatrix_leibniz_term_eq`,
    `seqProdMatrix_leibniz_term_eq_of_rel`, `det_seqProdMatrix_eq_sign_mul_det_rowCirculant`,
    `det_seqProdMatrix_eq_neg_one_pow_mul_det_rowCirculant`,
    `abs_det_seqProdMatrix_eq_abs_det_rowCirculant`.

## Formalization Notes

In the proof of Lemma `\label{a_b}` (`Thesis_wo_USTC.tex:2338`), the source asserts that the
determinant of the transformation in Eq. `\label{circulant_proof}` equals $n^{n-1}(n-1)/2$ and is
non-vanishing for all $n \in \mathbb{Z}_{>0}$. In fact,
`errata_exponentTransformMatrix_det_counterexamples` shows $\det T_1 = 0$ (singular),
$\det T_2 = 1/4 \ne 1$, and $\det T_3 = 1/3 \ne 9$ due to the $1/n^n$ determinant scaling from the
$1/n$ prefactor. The formalization proves `isUnit_exponentTransformMatrix` directly by matrix
multiplication for $n \ge 2$ and proves `seqProdMatrix_leibniz_term_eq` for all $n > 0$ without
relying on `L2338`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_07071

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (hp : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hnp ↦ absurd hp hnp

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (hnp : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp hnp

private lemma mod_lt_two_mul {m n : ℕ} (hlt : m < 2 * n) :
    m % n = if m < n then m else m - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · conv_lhs => rw [show m = m - n + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ### Powers of $\mathcal{P}$ and $\mathcal{D}_n$, and Entries of $\mathcal{M}_n$ -/

/-- Right-orthogonality $\mathcal{P} \mathcal{P}^T = I_\nu$ of the cyclic shift permutation
matrix over any semiring. -/
theorem cyclicPermMatrix_mul_transpose (ν : ℕ) (R : Type*) [Semiring R] :
    cyclicPermMatrix ν R * (cyclicPermMatrix ν R)ᵀ = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  let k₀ : Fin ν := ⟨(i.val + 1) % ν, Nat.mod_lt _ (Fin.pos i)⟩
  rw [Finset.sum_eq_single k₀]
  · rw [Matrix.transpose_apply, cyclicPermMatrix_apply, cyclicPermMatrix_apply,
      ite_true_of rfl, one_mul]
    have heq : ((j.val + 1) % ν = k₀.val) ↔ i = j := by
      change (j.val + 1) % ν = (i.val + 1) % ν ↔ i = j
      rw [Fin.ext_iff, mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega
    simp only [heq]
  · intro k _ hk; rw [Matrix.transpose_apply, cyclicPermMatrix_apply]
    have hne : (i.val + 1) % ν ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
    rw [ite_false_of hne, zero_mul]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Left-orthogonality $\mathcal{P}^T \mathcal{P} = I_\nu$ of the cyclic shift permutation
matrix over any semiring. -/
theorem transpose_mul_cyclicPermMatrix (ν : ℕ) (R : Type*) [Semiring R] :
    (cyclicPermMatrix ν R)ᵀ * cyclicPermMatrix ν R = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  let k₁ : Fin ν := ⟨(i.val + ν - 1) % ν, Nat.mod_lt _ (Fin.pos i)⟩
  have hk₁ : (k₁.val + 1) % ν = i.val := by
    change ((i.val + ν - 1) % ν + 1) % ν = i.val
    rw [Nat.mod_add_mod, show i.val + ν - 1 + 1 = i.val + ν by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rw [Finset.sum_eq_single k₁]
  · rw [Matrix.transpose_apply, cyclicPermMatrix_apply, cyclicPermMatrix_apply]
    simp only [hk₁, ↓reduceIte, one_mul, Fin.ext_iff]
  · intro k _ hk; rw [Matrix.transpose_apply, cyclicPermMatrix_apply]
    have hne : (k.val + 1) % ν ≠ i.val := fun h ↦ hk <| Fin.ext <| by
      change k.val = (i.val + ν - 1) % ν
      rw [mod_lt_two_mul (by omega)]; rw [mod_lt_two_mul (by omega)] at h
      split_ifs at h ⊢ <;> omega
    rw [ite_false_of hne, zero_mul]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Explicit entry formula for all natural powers $\mathcal{P}^k$ of the cyclic shift permutation
matrix over any semiring. -/
theorem cyclicPermMatrix_pow_apply {ν : ℕ} {R : Type*} [Semiring R] (k : ℕ) (i j : Fin ν) :
    ((cyclicPermMatrix ν R) ^ k) i j = if (i.val + k) % ν = j.val then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt i.isLt, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    let m₀ : Fin ν := ⟨(i.val + k) % ν, Nat.mod_lt _ (Fin.pos i)⟩
    rw [Finset.sum_eq_single m₀]
    · rw [ih i m₀, cyclicPermMatrix_apply, ite_true_of rfl, one_mul]
      change (if ((i.val + k) % ν + 1) % ν = j.val then (1 : R) else 0) = _
      rw [Nat.mod_add_mod, Nat.add_assoc]
    · intro m _ hm
      have hne : (i.val + k) % ν ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
      rw [ih i m, ite_false_of hne, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- The $\nu$-th power of the $\nu \times \nu$ cyclic shift permutation matrix is the identity. -/
@[simp, grind =]
theorem cyclicPermMatrix_pow_self (ν : ℕ) (R : Type*) [Semiring R] :
    (cyclicPermMatrix ν R) ^ ν = 1 := by
  ext i j; rw [cyclicPermMatrix_pow_apply, Matrix.one_apply]
  simp only [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt, Fin.ext_iff]

/-- Exponent rule for natural powers $\mathcal{D}_n^k$ of the monomial shift matrix
$\mathcal{D}_n$. -/
theorem loopMatrixD_pow_apply (γ n N k : ℕ) (i j : Fin (oneCount γ n N)) :
    ((loopMatrixD γ n N) ^ k) i j =
      if (i.val + k) % oneCount γ n N = j.val then
        (2 : ℤ) ^ (∑ r ∈ Finset.range k,
          loopGapVec γ n N ⟨(i.val + r) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩)
      else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt i.isLt, Finset.range_zero,
      Finset.sum_empty, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    let m₀ : Fin (oneCount γ n N) := ⟨(i.val + k) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩
    rw [Finset.sum_eq_single m₀]
    · rw [ih i m₀, loopMatrixD_apply, ite_true_of rfl]
      have hmod : (m₀.val + 1) % oneCount γ n N = (i.val + (k + 1)) % oneCount γ n N := by
        change ((i.val + k) % oneCount γ n N + 1) % oneCount γ n N = _
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hmod]; split_ifs
      · rw [← pow_add, Finset.sum_range_succ]
      · exact mul_zero _
    · intro m _ hm
      have hne : (i.val + k) % oneCount γ n N ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
      rw [ih i m, ite_false_of hne, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- When the entries of `loopGapVec` sum to $\rho$, the $\nu$-th power $\mathcal{D}_n^\nu$ equals
$2^\rho I_\nu$. -/
theorem loopMatrixD_pow_oneCount_of_sum {γ n N ρ : ℕ}
    (hρ : ∑ j : Fin (oneCount γ n N), loopGapVec γ n N j = ρ) :
    (loopMatrixD γ n N) ^ oneCount γ n N =
      (2 : ℤ) ^ ρ • (1 : Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℤ) := by
  ext i j
  have : NeZero (oneCount γ n N) := ⟨(Fin.pos i).ne'⟩
  rw [loopMatrixD_pow_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsum : (∑ r ∈ Finset.range (oneCount γ n N),
      loopGapVec γ n N ⟨(i.val + r) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩) = ρ := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun r ↦ loopGapVec γ n N ⟨(i.val + r) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩)]
    have heq : ∀ r : Fin (oneCount γ n N),
        (⟨(i.val + r.val) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩ :
          Fin (oneCount γ n N)) = i + r :=
      fun r ↦ Fin.ext (Fin.val_add i r).symm
    simp_rw [heq]; rw [← hρ]
    exact Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ ↦ rfl
  rw [hsum]; simp only [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt, Fin.ext_iff]
  split_ifs <;> simp

/-- Explicit entry formula for the sequential-product matrix $\mathcal{M}_n$. -/
@[simp, grind =]
theorem loopMatrixM_apply (γ n N : ℕ) (i k : Fin (oneCount γ n N)) :
    loopMatrixM γ n N i k =
      (2 : ℤ) ^ (∑ r ∈ Finset.range k.val,
        loopGapVec γ n N ⟨(i.val + r) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩) := by
  rw [loopMatrixM_def, Matrix.sum_apply, Finset.sum_eq_single k]
  · rw [Matrix.mul_apply]
    have hcol : ∀ l : Fin (oneCount γ n N),
        ((loopMatrixD γ n N) ^ (k : ℕ)) i l *
          Matrix.of (fun _ j : Fin (oneCount γ n N) ↦ if j = k then (1 : ℤ) else 0) l k =
        ((loopMatrixD γ n N) ^ k.val) i l := fun l ↦ by
      rw [Matrix.of_apply, ite_true_of rfl, mul_one]
    simp_rw [hcol]
    let l₀ : Fin (oneCount γ n N) :=
      ⟨(i.val + k.val) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩
    rw [Finset.sum_eq_single l₀]
    · rw [loopMatrixD_pow_apply, ite_true_of rfl]
    · intro l _ hl
      have hne : (i.val + k.val) % oneCount γ n N ≠ l.val := fun h ↦ hl (Fin.ext h.symm)
      rw [loopMatrixD_pow_apply, ite_false_of hne]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · intro m _ hm; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Matrix.of_apply, ite_false_of hm.symm, mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Every entry in the initial column of $\mathcal{M}_n$ equals $1$. -/
theorem loopMatrixM_col_zero (γ n N : ℕ) (i : Fin (oneCount γ n N)) (hν : 0 < oneCount γ n N) :
    loopMatrixM γ n N i ⟨0, hν⟩ = 1 := by
  rw [loopMatrixM_apply]; simp

/-! ### General Sequential-Product Matrix $\mathcal{M}(b_0, \dots, b_{n-1})$ -/

/-- The general $n \times n$ sequential-product matrix $\mathcal{M}(b_0, \dots, b_{n-1})$ over a
commutative monoid, with $(i, k)$-entry $\prod_{r=0}^{k-1} b_{(i + r) \bmod n}$. -/
def seqProdMatrix {R : Type*} [CommMonoid R] {n : ℕ} (b : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k ↦ ∏ r ∈ Finset.range k.val, b ⟨(i.val + r) % n, Nat.mod_lt _ (Fin.pos i)⟩

theorem seqProdMatrix_def {R : Type*} [CommMonoid R] {n : ℕ} (b : Fin n → R) :
    seqProdMatrix b =
      Matrix.of fun i k ↦
        ∏ r ∈ Finset.range k.val, b ⟨(i.val + r) % n, Nat.mod_lt _ (Fin.pos i)⟩ := by rfl

@[simp, grind =]
theorem seqProdMatrix_apply {R : Type*} [CommMonoid R] {n : ℕ} (b : Fin n → R) (i k : Fin n) :
    seqProdMatrix b i k =
      ∏ r ∈ Finset.range k.val, b ⟨(i.val + r) % n, Nat.mod_lt _ (Fin.pos i)⟩ := by rfl

/-- Every entry in the initial column of `seqProdMatrix b` equals $1$. -/
theorem seqProdMatrix_col_zero {R : Type*} [CommMonoid R] {n : ℕ} (b : Fin n → R) (i : Fin n)
    (hn : 0 < n) :
    seqProdMatrix b i ⟨0, hn⟩ = 1 := by
  rw [seqProdMatrix_apply]; simp

/-- Monoid homomorphisms commute entrywise with `seqProdMatrix`. -/
theorem map_seqProdMatrix {R S F : Type*} [CommMonoid R] [CommMonoid S] [FunLike F R S]
    [MonoidHomClass F R S] {n : ℕ} (f : F) (b : Fin n → R) :
    (seqProdMatrix b).map f = seqProdMatrix (fun j ↦ f (b j)) := by
  ext i k; simp [Matrix.map_apply, map_prod]

/-- Integer bridge identifying $\mathcal{M}_n$ with `seqProdMatrix` at $b_j = 2^{m_{j+1}}$. -/
theorem loopMatrixM_eq_seqProdMatrix_int (γ n N : ℕ) :
    loopMatrixM γ n N =
      seqProdMatrix (fun j : Fin (oneCount γ n N) ↦ (2 : ℤ) ^ loopGapVec γ n N j) := by
  ext i k; rw [loopMatrixM_apply, seqProdMatrix_apply, Finset.prod_pow_eq_pow_sum]

/-- Real-cast bridge identifying $\mathcal{M}_n$ over $\mathbb{R}$ with `seqProdMatrix` at
$b_j = 2^{m_{j+1}}$. -/
theorem loopMatrixM_eq_seqProdMatrix (γ n N : ℕ) :
    (loopMatrixM γ n N).map (Int.castRingHom ℝ) =
      seqProdMatrix (fun j : Fin (oneCount γ n N) ↦ (2 : ℝ) ^ loopGapVec γ n N j) := by
  rw [loopMatrixM_eq_seqProdMatrix_int, map_seqProdMatrix]
  congr 1; ext j; simp

/-! ### Exponent Linear Transformation Matrices -/

/-- The $n \times n$ exponent linear transformation matrix mapping circulant-monomial exponent
vectors to sequential-product exponent vectors. -/
noncomputable def exponentTransformMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / (n : ℝ)) • Matrix.of fun i j : Fin n ↦ (((i.val + n + 1 - j.val) % n : ℕ) : ℝ)

theorem exponentTransformMatrix_def (n : ℕ) :
    exponentTransformMatrix n =
      (1 / (n : ℝ)) •
        Matrix.of fun i j : Fin n ↦ (((i.val + n + 1 - j.val) % n : ℕ) : ℝ) := by rfl

@[simp, grind =]
theorem exponentTransformMatrix_apply (n : ℕ) (i j : Fin n) :
    exponentTransformMatrix n i j =
      (((i.val + n + 1 - j.val) % n : ℕ) : ℝ) / (n : ℝ) := by
  rw [exponentTransformMatrix_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    one_div_mul_eq_div]

/-- The explicit $n \times n$ inverse matrix of `exponentTransformMatrix n` for $n \ge 2$. -/
noncomputable def exponentTransformInvMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 / ((n : ℝ) * ((n : ℝ) - 1))) • Matrix.of fun i j : Fin n ↦
    if (j.val + 2) % n = i.val then (2 + (n : ℝ) * ((n : ℝ) - 1)) / 2
    else if (j.val + 1) % n = i.val then (2 - (n : ℝ) * ((n : ℝ) - 1)) / 2
    else 1

theorem exponentTransformInvMatrix_def (n : ℕ) :
    exponentTransformInvMatrix n =
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) • Matrix.of fun i j : Fin n ↦
        if (j.val + 2) % n = i.val then (2 + (n : ℝ) * ((n : ℝ) - 1)) / 2
        else if (j.val + 1) % n = i.val then (2 - (n : ℝ) * ((n : ℝ) - 1)) / 2
        else 1 := by rfl

@[simp, grind =]
theorem exponentTransformInvMatrix_apply (n : ℕ) (i j : Fin n) :
    exponentTransformInvMatrix n i j =
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
        (if (j.val + 2) % n = i.val then (2 + (n : ℝ) * ((n : ℝ) - 1)) / 2
         else if (j.val + 1) % n = i.val then (2 - (n : ℝ) * ((n : ℝ) - 1)) / 2
         else 1) := by
  rw [exponentTransformInvMatrix_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

private lemma sum_range_cast_real (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_col_exponentTransform {n : ℕ} (hn : 0 < n) (l : Fin n) :
    (∑ j : Fin n, (((j.val + n + 1 - l.val) % n : ℕ) : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  let e : Fin n ≃ Fin n :=
    { toFun := fun j ↦ ⟨(j.val + n + 1 - l.val) % n, Nat.mod_lt _ hn⟩
      invFun := fun m ↦ ⟨(m.val + l.val + n - 1) % n, Nat.mod_lt _ hn⟩
      left_inv := fun j ↦ Fin.ext <| by
        dsimp only
        rw [show (j.val + n + 1 - l.val) % n + l.val + n - 1 =
            (j.val + n + 1 - l.val) % n + (l.val + n - 1) by omega, Nat.mod_add_mod,
          show j.val + n + 1 - l.val + (l.val + n - 1) = j.val + n * 2 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun m ↦ Fin.ext <| by
        dsimp only
        rw [show (m.val + l.val + n - 1) % n + n + 1 - l.val =
            (m.val + l.val + n - 1) % n + (n + 1 - l.val) by omega, Nat.mod_add_mod,
          show m.val + l.val + n - 1 + (n + 1 - l.val) = m.val + n * 2 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.isLt] }
  have hbij :
      (∑ j : Fin n, (((j.val + n + 1 - l.val) % n : ℕ) : ℝ)) = ∑ m : Fin n, (m.val : ℝ) :=
    Fintype.sum_equiv e _ (fun m : Fin n ↦ (m.val : ℝ)) fun _ ↦ rfl
  rw [hbij, Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (m : ℝ)), sum_range_cast_real]

/-- Left-inverse identity `exponentTransformInvMatrix n * exponentTransformMatrix n = 1` for all
$n \ge 2$. -/
theorem exponentTransformInvMatrix_mul {n : ℕ} (hn : 2 ≤ n) :
    exponentTransformInvMatrix n * exponentTransformMatrix n = 1 := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set c : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2
  have hc_ne : c ≠ 0 := by dsimp [c]; positivity
  ext i l; rw [Matrix.mul_apply, Matrix.one_apply]
  let k₂ : Fin n := ⟨(i.val + n - 2) % n, Nat.mod_lt _ hn_pos⟩
  let k₁ : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
  have hk₂_iff : ∀ j : Fin n, (j.val + 2) % n = i.val ↔ j = k₂ := fun j ↦ by
    rw [Fin.ext_iff]; change (j.val + 2) % n = i.val ↔ j.val = (i.val + n - 2) % n
    rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega
  have hk₁_iff : ∀ j : Fin n, (j.val + 1) % n = i.val ↔ j = k₁ := fun j ↦ by
    rw [Fin.ext_iff]; change (j.val + 1) % n = i.val ↔ j.val = (i.val + n - 1) % n
    rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega
  have hk_disj : k₁ ≠ k₂ := fun heq ↦ by
    have hval : (i.val + n - 1) % n = (i.val + n - 2) % n := congrArg Fin.val heq
    rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hval; split_ifs at hval <;> omega
  set f : Fin n → ℝ := fun j ↦ (((j.val + n + 1 - l.val) % n : ℕ) : ℝ)
  have hterm : ∀ j : Fin n,
      exponentTransformInvMatrix n i j * exponentTransformMatrix n j l =
        (1 / (c * (n : ℝ))) *
          (f j + (if j = k₂ then c * f j else 0) - (if j = k₁ then c * f j else 0)) := by
    intro j; rw [exponentTransformInvMatrix_apply, exponentTransformMatrix_apply]
    simp only [hk₂_iff j, hk₁_iff j]
    by_cases hj2 : j = k₂
    · subst hj2; simp only [↓reduceIte, hk_disj.symm]; dsimp [c, f]; field_simp; ring
    · by_cases hj1 : j = k₁
      · subst hj1; simp only [hj2, ↓reduceIte]; dsimp [c, f]; field_simp; ring
      · simp only [hj2, hj1, ↓reduceIte, add_zero, sub_zero]; dsimp [c, f]; field_simp
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show (∑ j : Fin n, f j) = c from sum_col_exponentTransform hn_pos l]
  by_cases hil : i = l
  · subst hil
    have hfk₂ : f k₂ = (n : ℝ) - 1 := by
      dsimp [f, k₂]
      have hnat : ((i.val + n - 2) % n + n + 1 - i.val) % n = n - 1 := by
        rw [show (i.val + n - 2) % n + n + 1 - i.val =
            (i.val + n - 2) % n + (n + 1 - i.val) by omega, Nat.mod_add_mod,
          show i.val + n - 2 + (n + 1 - i.val) = (n - 1) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hnat, Nat.cast_sub (by omega)]; simp
    have hfk₁ : f k₁ = 0 := by
      dsimp [f, k₁]
      have hnat : ((i.val + n - 1) % n + n + 1 - i.val) % n = 0 := by
        rw [show (i.val + n - 1) % n + n + 1 - i.val =
            (i.val + n - 1) % n + (n + 1 - i.val) by omega, Nat.mod_add_mod,
          show i.val + n - 1 + (n + 1 - i.val) = n * 2 by omega, Nat.mul_mod_right]
      simp [hnat]
    simp only [↓reduceIte, hfk₂, hfk₁]; field_simp; ring
  · have hnat : ((i.val + n - 2) % n + n + 1 - l.val) % n + 1 =
        ((i.val + n - 1) % n + n + 1 - l.val) % n := by
      have hne_val : i.val ≠ l.val := fun h ↦ hil (Fin.ext h)
      rw [show (i.val + n - 2) % n + n + 1 - l.val =
          (i.val + n - 2) % n + (n + 1 - l.val) by omega,
        show (i.val + n - 1) % n + n + 1 - l.val =
          (i.val + n - 1) % n + (n + 1 - l.val) by omega,
        Nat.mod_add_mod, Nat.mod_add_mod,
        show i.val + n - 2 + (n + 1 - l.val) = (i.val + n - 1 - l.val) + n by omega,
        show i.val + n - 1 + (n + 1 - l.val) = (i.val + n - l.val) + n by omega,
        Nat.add_mod_right, Nat.add_mod_right,
        mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]
      split_ifs <;> omega
    have hfk : f k₂ + 1 = f k₁ := by dsimp [f, k₂, k₁]; exact_mod_cast hnat
    simp only [hil, ↓reduceIte]
    rw [show c + c * f k₂ - c * f k₁ = c * (1 + f k₂ - f k₁) by ring, ← hfk]; ring

/-- Right-inverse identity `exponentTransformMatrix n * exponentTransformInvMatrix n = 1` for all
$n \ge 2$. -/
theorem exponentTransformMatrix_mul_inv {n : ℕ} (hn : 2 ≤ n) :
    exponentTransformMatrix n * exponentTransformInvMatrix n = 1 :=
  mul_eq_one_comm.mp (exponentTransformInvMatrix_mul hn)

/-- For $n \ge 2$, the exponent transformation matrix is invertible in the matrix ring. -/
theorem isUnit_exponentTransformMatrix {n : ℕ} (hn : 2 ≤ n) :
    IsUnit (exponentTransformMatrix n) :=
  ⟨⟨exponentTransformMatrix n, exponentTransformInvMatrix n,
    exponentTransformMatrix_mul_inv hn, exponentTransformInvMatrix_mul hn⟩, rfl⟩

/-- Counterexamples to the proof claim at `Thesis_wo_USTC.tex:2338` asserting that
$\det(\mathrm{exponentTransformMatrix}\, n) = n^{n-1}(n-1)/2 \ne 0$ for all $n \in \mathbb{Z}_{>0}$:
at $n = 1$ the matrix is singular ($\det = 0$), at $n = 2$ the determinant is $1/4 \ne 1$, and at
$n = 3$ the determinant is $1/3 \ne 9$. -/
theorem errata_exponentTransformMatrix_det_counterexamples :
    (exponentTransformMatrix 1).det = 0 ∧
    ¬ IsUnit (exponentTransformMatrix 1) ∧
    (exponentTransformMatrix 2).det = 1 / 4 ∧
    (exponentTransformMatrix 2).det ≠ (2 : ℝ) ^ (2 - 1) * ((2 : ℝ) - 1) / 2 ∧
    (exponentTransformMatrix 3).det = 1 / 3 ∧
    (exponentTransformMatrix 3).det ≠ (3 : ℝ) ^ (3 - 1) * ((3 : ℝ) - 1) / 2 := by
  have h1 : (exponentTransformMatrix 1).det = 0 := by
    rw [Matrix.det_fin_one, exponentTransformMatrix_apply]; norm_num
  have h1u : ¬ IsUnit (exponentTransformMatrix 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, h1, isUnit_zero_iff]; norm_num
  have h2 : (exponentTransformMatrix 2).det = 1 / 4 := by
    rw [Matrix.det_fin_two]
    simp only [exponentTransformMatrix_apply, Fin.val_zero, Fin.val_one]
    norm_num
  have h3 : (exponentTransformMatrix 3).det = 1 / 3 := by
    rw [Matrix.det_fin_three]
    simp only [exponentTransformMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  refine ⟨h1, h1u, h2, ?_, h3, ?_⟩
  · rw [h2]; norm_num
  · rw [h3]; norm_num

/-! ### Geometric-Mean Circulant Vector and Leibniz-Term Correspondence -/

/-- The weighted geometric-mean map assigning to $b : \mathrm{Fin}\, n \to \mathbb{R}$ the vector
$a_i = \left(\prod_{k=1}^{n-1} b_{(i + k - 1) \bmod n}^k\right)^{1 / n}$. -/
noncomputable def seqProdCirculantVec {n : ℕ} (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.rpow
    (∏ k ∈ Finset.Ico 1 n, (b ⟨(i.val + k - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) ^ k)
    (1 / (n : ℝ))

theorem seqProdCirculantVec_def {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    seqProdCirculantVec b i =
      Real.rpow
        (∏ k ∈ Finset.Ico 1 n, (b ⟨(i.val + k - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) ^ k)
        (1 / (n : ℝ)) := by rfl

/-- When all entries of $b$ are strictly positive, every coordinate of `seqProdCirculantVec b` is
strictly positive. -/
theorem seqProdCirculantVec_pos {n : ℕ} {b : Fin n → ℝ} (hb : ∀ j, 0 < b j) (i : Fin n) :
    0 < seqProdCirculantVec b i := by
  rw [seqProdCirculantVec_def]
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ pow_pos (hb _) k) _

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Each entry of `seqProdCirculantVec b` factors via the columns of `exponentTransformMatrix n`
as $\prod_j b_j^{T_{j, i}}$ whenever $b > 0$. -/
theorem seqProdCirculantVec_eq_prod_rpow_exponentTransformMatrix {n : ℕ} {b : Fin n → ℝ}
    (hb : ∀ j, 0 < b j) (i : Fin n) :
    seqProdCirculantVec b i =
      ∏ j : Fin n, Real.rpow (b j) (exponentTransformMatrix n j i) := by
  have hn : 0 < n := Fin.pos i
  rw [seqProdCirculantVec_def]
  have hIco :
      (∏ k ∈ Finset.Ico 1 n, (b ⟨(i.val + k - 1) % n, Nat.mod_lt _ hn⟩) ^ k) =
        ∏ k : Fin n, (b ⟨(i.val + n + k.val - 1) % n, Nat.mod_lt _ hn⟩) ^ k.val := by
    rw [Fin.prod_univ_eq_prod_range
      (fun k ↦ (b ⟨(i.val + n + k - 1) % n, Nat.mod_lt _ hn⟩) ^ k),
      Finset.prod_range_eq_mul_Ico _ hn, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hidx : (i.val + k - 1) % n = (i.val + n + k - 1) % n := by
      rw [show i.val + n + k - 1 = (i.val + k - 1) + n by omega, Nat.add_mod_right]
    congr 2; exact Fin.ext hidx
  change ((∏ k ∈ Finset.Ico 1 n, (b ⟨(i.val + k - 1) % n, Nat.mod_lt _ hn⟩) ^ k) ^
      (1 / (n : ℝ))) = ∏ j : Fin n, (b j) ^ (exponentTransformMatrix n j i)
  rw [hIco, prod_rpow_nonneg _ (fun k _ ↦ (pow_pos (hb _) _).le)]
  let e : Fin n ≃ Fin n :=
    { toFun := fun k ↦ ⟨(i.val + n + k.val - 1) % n, Nat.mod_lt _ hn⟩
      invFun := fun j ↦ ⟨(j.val + n + 1 - i.val) % n, Nat.mod_lt _ hn⟩
      left_inv := fun k ↦ Fin.ext <| by
        dsimp only
        rw [show (i.val + n + k.val - 1) % n + n + 1 - i.val =
            (i.val + n + k.val - 1) % n + (n + 1 - i.val) by omega, Nat.mod_add_mod,
          show i.val + n + k.val - 1 + (n + 1 - i.val) = k.val + n * 2 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun j ↦ Fin.ext <| by
        dsimp only
        rw [show i.val + n + (j.val + n + 1 - i.val) % n - 1 =
            (j.val + n + 1 - i.val) % n + (i.val + n - 1) by omega, Nat.mod_add_mod,
          show j.val + n + 1 - i.val + (i.val + n - 1) = j.val + n * 2 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt] }
  refine Fintype.prod_equiv e _ _ fun k ↦ ?_
  change ((b (e k)) ^ k.val) ^ (1 / (n : ℝ)) = (b (e k)) ^ (exponentTransformMatrix n (e k) i)
  rw [← Real.rpow_natCast (b (e k)) k.val, ← Real.rpow_mul (hb (e k)).le]
  have hk : ((e k).val + n + 1 - i.val) % n = k.val := congrArg Fin.val (e.left_inv k)
  congr 1; rw [exponentTransformMatrix_apply, hk]; ring

/-- Bridge identifying the loop weights $z_i$ with `seqProdCirculantVec` evaluated at
$b_j = 2^{m_{j+1}}$. -/
theorem loopWeightZ_eq_seqProdCirculantVec (γ n N : ℕ) :
    loopWeightZ γ n N =
      seqProdCirculantVec (fun j : Fin (oneCount γ n N) ↦ (2 : ℝ) ^ loopGapVec γ n N j) := by
  ext i; rw [loopWeightZ_def, seqProdCirculantVec_def]
  let S : ℕ := ∑ k ∈ Finset.Ico 1 (oneCount γ n N),
    k * loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩
  have hprod :
      (∏ k ∈ Finset.Ico 1 (oneCount γ n N),
        ((2 : ℝ) ^ loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N,
          Nat.mod_lt _ (Fin.pos i)⟩) ^ k) = (2 : ℝ) ^ S := by
    have hpow : ∀ k ∈ Finset.Ico 1 (oneCount γ n N),
        ((2 : ℝ) ^ loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N,
          Nat.mod_lt _ (Fin.pos i)⟩) ^ k =
          (2 : ℝ) ^ (k * loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N,
            Nat.mod_lt _ (Fin.pos i)⟩) := fun k _ ↦ by rw [← pow_mul, mul_comm]
    rw [Finset.prod_congr rfl hpow, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  change (2 : ℝ) ^ ((∑ k ∈ Finset.Ico 1 (oneCount γ n N),
      (k : ℝ) * (loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N,
        Nat.mod_lt _ (Fin.pos i)⟩ : ℝ)) / (oneCount γ n N : ℝ)) =
    ((2 : ℝ) ^ S) ^ (1 / (oneCount γ n N : ℝ))
  rw [← Real.rpow_natCast (2 : ℝ) S, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; dsimp [S]; push_cast; ring

/-- Bridge identifying the loop circulant matrix $\mathcal{R}_n$ with the row-circulant matrix of
`seqProdCirculantVec` at $b_j = 2^{m_{j+1}}$. -/
theorem loopMatrixR_eq_rowCirculant_seqProdCirculantVec (γ n N : ℕ) :
    loopMatrixR γ n N =
      Matrix.rowCirculant
        (seqProdCirculantVec (fun j : Fin (oneCount γ n N) ↦ (2 : ℝ) ^ loopGapVec γ n N j)) := by
  rw [loopMatrixR_def, loopWeightZ_eq_seqProdCirculantVec]

/-- The order-reversing involution $\theta \in S_n$ sending $i \in \mathrm{Fin}\, n$ to
$i.\mathrm{rev} = n - 1 - i$. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Fin.revPerm

theorem revPerm_def (n : ℕ) : revPerm n = Fin.revPerm := by rfl

@[simp, grind =]
theorem revPerm_apply (n : ℕ) (i : Fin n) : revPerm n i = i.rev := by rfl

@[simp, grind =]
theorem revPerm_symm (n : ℕ) : (revPerm n).symm = revPerm n := by ext i; simp [revPerm_def]

@[simp, grind =]
theorem revPerm_mul_self (n : ℕ) : revPerm n * revPerm n = 1 := by ext i; simp

/-- The sign of the order-reversing involution `revPerm n` is `(-1) ^ n.choose 2`. -/
@[simp, grind =]
theorem sign_revPerm_eq (n : ℕ) :
    Equiv.Perm.sign (revPerm n) = (-1 : ℤˣ) ^ n.choose 2 :=
  Fin.sign_revPerm n

private lemma weighted_prefix_prod_identity (m : ℕ) (f : ℕ → ℝ) :
    (∏ r ∈ Finset.range (m + 1), f r ^ r) *
        (∏ i ∈ Finset.range (m + 1), ∏ r ∈ Finset.range i, f r) =
      (∏ r ∈ Finset.range (m + 1), f r) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ (fun r ↦ f r ^ r) (k + 1),
      Finset.prod_range_succ (fun i ↦ ∏ r ∈ Finset.range i, f r) (k + 1)]
    calc ((∏ r ∈ Finset.range (k + 1), f r ^ r) * f (k + 1) ^ (k + 1)) *
            ((∏ i ∈ Finset.range (k + 1), ∏ r ∈ Finset.range i, f r) *
              ∏ r ∈ Finset.range (k + 1), f r)
        = ((∏ r ∈ Finset.range (k + 1), f r ^ r) *
            (∏ i ∈ Finset.range (k + 1), ∏ r ∈ Finset.range i, f r)) *
          (∏ r ∈ Finset.range (k + 1), f r) * f (k + 1) ^ (k + 1) := by ring
      _ = (∏ r ∈ Finset.range (k + 1), f r) ^ (k + 1) * f (k + 1) ^ (k + 1) := by
          rw [ih, ← pow_succ]
      _ = (∏ r ∈ Finset.range (k + 2), f r) ^ (k + 1) := by
          rw [← mul_pow, ← Finset.prod_range_succ _ (k + 1)]

private lemma two_mul_sum_range (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, i) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ d => simp only [Nat.add_sub_cancel]; ring

private lemma seqProdCirculantVec_pow_shift {n : ℕ} (hn : 0 < n) {b : Fin n → ℝ}
    (hb : ∀ j, 0 < b j) (m : ℕ) :
    (seqProdCirculantVec b ⟨(1 + m) % n, Nat.mod_lt _ hn⟩) ^ n =
      ∏ k ∈ Finset.range n, (b ⟨(m + k) % n, Nat.mod_lt _ hn⟩) ^ k := by
  set Q : ℝ := ∏ k ∈ Finset.Ico 1 n, (b ⟨((1 + m) % n + k - 1) % n, Nat.mod_lt _ hn⟩) ^ k
  have hQ_pos : 0 < Q := Finset.prod_pos fun k _ ↦ pow_pos (hb _) k
  rw [seqProdCirculantVec_def]
  change (Q ^ (1 / (n : ℝ))) ^ n = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
  dsimp [Q]; rw [Finset.prod_range_eq_mul_Ico _ hn, pow_zero, one_mul]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hidx : ((1 + m) % n + k - 1) % n = (m + k) % n := by
    rw [show (1 + m) % n + k - 1 = (1 + m) % n + (k - 1) by omega, Nat.mod_add_mod]
    congr 1; omega
  congr 2; exact Fin.ext hidx

private lemma cyclic_weighted_prod_step {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) (m : ℕ) :
    (∏ k ∈ Finset.range n, (b ⟨(m + 1 + k) % n, Nat.mod_lt _ hn⟩) ^ k) * (∏ j : Fin n, b j) =
      (∏ k ∈ Finset.range n, (b ⟨(m + k) % n, Nat.mod_lt _ hn⟩) ^ k) *
        (b ⟨m % n, Nat.mod_lt _ hn⟩) ^ n := by
  have : NeZero n := ⟨hn.ne'⟩
  have hB_shift : (∏ k ∈ Finset.range n, b ⟨(m + 1 + k) % n, Nat.mod_lt _ hn⟩) =
      ∏ j : Fin n, b j := by
    rw [← Fin.prod_univ_eq_prod_range (fun k ↦ b ⟨(m + 1 + k) % n, Nat.mod_lt _ hn⟩)]
    let s₀ : Fin n := ⟨(m + 1) % n, Nat.mod_lt _ hn⟩
    have heq : ∀ k : Fin n,
        b ⟨(m + 1 + k.val) % n, Nat.mod_lt _ hn⟩ = b (s₀ + k) := fun k ↦
      congrArg b (Fin.ext (by
        change (m + 1 + k.val) % n = ((m + 1) % n + k.val) % n
        rw [Nat.mod_add_mod]))
    rw [Finset.prod_congr rfl fun k _ ↦ heq k]
    exact Fintype.prod_equiv (Equiv.addLeft s₀) _ _ fun _ ↦ rfl
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← hB_shift, ← Finset.prod_mul_distrib]
  have hpow1 : ∀ k ∈ Finset.range (n' + 1),
      (b ⟨(m + 1 + k) % (n' + 1), Nat.mod_lt _ hn⟩) ^ k *
          b ⟨(m + 1 + k) % (n' + 1), Nat.mod_lt _ hn⟩ =
        (b ⟨(m + 1 + k) % (n' + 1), Nat.mod_lt _ hn⟩) ^ (k + 1) :=
    fun k _ ↦ (pow_succ _ k).symm
  rw [Finset.prod_congr rfl hpow1, Finset.prod_range_succ,
    Finset.prod_range_succ' (fun k ↦ (b ⟨(m + k) % (n' + 1), Nat.mod_lt _ hn⟩) ^ k) n',
    pow_zero, mul_one]
  have hmid : (∏ k ∈ Finset.range n', (b ⟨(m + 1 + k) % (n' + 1), Nat.mod_lt _ hn⟩) ^ (k + 1)) =
      ∏ k ∈ Finset.range n', (b ⟨(m + (k + 1)) % (n' + 1), Nat.mod_lt _ hn⟩) ^ (k + 1) :=
    Finset.prod_congr rfl fun k _ ↦ by simp_rw [show m + 1 + k = m + (k + 1) by omega]
  have hfin : (⟨(m + 1 + n') % (n' + 1), Nat.mod_lt _ hn⟩ : Fin (n' + 1)) =
      ⟨m % (n' + 1), Nat.mod_lt _ hn⟩ := Fin.ext <| by
    dsimp only
    rw [show m + 1 + n' = m + (n' + 1) by omega, Nat.add_mod_right]
  rw [hmid, hfin]

/-- **Leibniz-term correspondence**: for positive $b_0, \dots, b_{n-1} \in \mathbb{R}_{> 0}$ and
every permutation $\sigma \in S_n$, the Leibniz product of $\mathcal{M}(b_0, \dots, b_{n-1})$ at
$\sigma$ equals the Leibniz product of the row-circulant matrix
$\mathcal{R}(\mathrm{seqProdCirculantVec}\, b)$ at $\sigma \circ \theta$. -/
theorem seqProdMatrix_leibniz_term_eq {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) (hb : ∀ j, 0 < b j)
    (σ : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, seqProdMatrix b i (σ i) =
      ∏ i : Fin n, Matrix.rowCirculant (seqProdCirculantVec b) i ((σ * revPerm n) i) := by
  have : NeZero n := ⟨hn.ne'⟩
  set B : ℝ := ∏ j : Fin n, b j
  have hB_pos : 0 < B := Finset.prod_pos fun j _ ↦ hb j
  set β : ℝ := B ^ (1 / (n : ℝ))
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hB_pos _
  have hβ_pow : β ^ n = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
  let P : ℕ → ℝ := fun t ↦ ∏ r ∈ Finset.range t, b ⟨r % n, Nat.mod_lt _ hn⟩
  have hP_pos : ∀ t, 0 < P t := fun t ↦ Finset.prod_pos fun r _ ↦ hb _
  have hP_n : P n = B := by
    dsimp [P, B]; rw [← Fin.prod_univ_eq_prod_range (fun r ↦ b ⟨r % n, Nat.mod_lt _ hn⟩)]
    exact Finset.prod_congr rfl fun j _ ↦ congrArg b (Fin.ext (Nat.mod_eq_of_lt j.isLt))
  have hP_period : ∀ m : ℕ, P (n + m) = B * P m := fun m ↦ by
    change (∏ r ∈ Finset.range (n + m), b ⟨r % n, Nat.mod_lt _ hn⟩) = B * P m
    rw [Finset.prod_range_add]
    change P n * (∏ r ∈ Finset.range m, b ⟨(n + r) % n, Nat.mod_lt _ hn⟩) = B * P m
    rw [hP_n]; congr 1
    exact Finset.prod_congr rfl fun r _ ↦ congrArg b (Fin.ext (Nat.add_mod_left n r))
  let c : Fin n → ℝ := fun i ↦ P i.val / β ^ i.val
  have hc_pos : ∀ i, 0 < c i := fun i ↦ div_pos (hP_pos _) (pow_pos hβ_pos _)
  have hM_entry : ∀ i k : Fin n,
      seqProdMatrix b i k = c ⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ / c i * β ^ k.val := by
    intro i k
    have hPM : P (i.val + k.val) = P i.val * seqProdMatrix b i k :=
      Finset.prod_range_add (fun r ↦ b ⟨r % n, Nat.mod_lt _ hn⟩) i.val k.val
    have hPi_ne : P i.val ≠ 0 := (hP_pos i.val).ne'
    have hβi_ne : β ^ i.val ≠ 0 := (pow_pos hβ_pos i.val).ne'
    by_cases hlt : i.val + k.val < n
    · dsimp [c]; rw [Nat.mod_eq_of_lt hlt, hPM, pow_add]
      have : β ^ k.val ≠ 0 := (pow_pos hβ_pos k.val).ne'
      field_simp
    · set m : ℕ := i.val + k.val - n
      have hm_eq : i.val + k.val = n + m := by omega
      have hmod : (i.val + k.val) % n = m := by
        rw [hm_eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hPm : P (i.val + k.val) = β ^ n * P m := by rw [hm_eq, hP_period, hβ_pow]
      have hβm_ne : β ^ m ≠ 0 := (pow_pos hβ_pos m).ne'
      dsimp [c]; rw [hmod]
      have h1 : seqProdMatrix b i k = P (i.val + k.val) / P i.val := by
        rw [hPM, mul_div_cancel_left₀ _ hPi_ne]
      rw [h1, hPm, show β ^ n * P m / P i.val =
          (P m * (β ^ n * β ^ m)) / (P i.val * β ^ m) by field_simp,
        show β ^ n * β ^ m = β ^ i.val * β ^ k.val by rw [← pow_add, ← hm_eq, pow_add]]
      field_simp
  let G : ℕ → ℝ := fun m ↦ ∏ k ∈ Finset.range n, (b ⟨(m + k) % n, Nat.mod_lt _ hn⟩) ^ k
  have hG_ind : ∀ t : ℕ, G t * (β ^ t) ^ n = G 0 * (P t) ^ n := fun t ↦ by
    induction t with
    | zero => simp [P]
    | succ t ih =>
      calc G (t + 1) * (β ^ (t + 1)) ^ n
          = (G (t + 1) * B) * (β ^ t) ^ n := by rw [pow_succ, mul_pow, hβ_pow]; ring
        _ = (G t * (β ^ t) ^ n) * (b ⟨t % n, Nat.mod_lt _ hn⟩) ^ n := by
              rw [cyclic_weighted_prod_step hn b t]; ring
        _ = G 0 * (P (t + 1)) ^ n := by
              rw [ih, mul_assoc, ← mul_pow, ← Finset.prod_range_succ]
  set α : ℝ := seqProdCirculantVec b ⟨1 % n, Nat.mod_lt _ hn⟩
  have hα_pos : 0 < α := seqProdCirculantVec_pos hb _
  have hα_pow : α ^ n = G 0 := by
    rw [show α = seqProdCirculantVec b ⟨(1 + 0) % n, Nat.mod_lt _ hn⟩ by rfl]
    exact seqProdCirculantVec_pow_shift hn hb 0
  have hVec_eq : ∀ t : Fin n,
      seqProdCirculantVec b ⟨(1 + t.val) % n, Nat.mod_lt _ hn⟩ = α * c t := fun t ↦ by
    have hpow_eq : (seqProdCirculantVec b ⟨(1 + t.val) % n, Nat.mod_lt _ hn⟩ * β ^ t.val) ^ n =
        (α * P t.val) ^ n := by
      rw [mul_pow, mul_pow, seqProdCirculantVec_pow_shift hn hb t.val, hα_pow, hG_ind t.val]
    have hlin := (pow_left_inj₀ (mul_pos (seqProdCirculantVec_pos hb _) (pow_pos hβ_pos _)).le
      (mul_pos hα_pos (hP_pos _)).le hn.ne').mp hpow_eq
    have : β ^ t.val ≠ 0 := (pow_pos hβ_pos _).ne'
    dsimp [c]; rw [← mul_div_assoc, ← hlin, mul_div_cancel_right₀ _ this]
  have hR_rev : ∀ i k : Fin n,
      Matrix.rowCirculant (seqProdCirculantVec b) i.rev k =
        α * c ⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ := fun i k ↦ by
    rw [Matrix.rowCirculant_apply]
    have hu : k - i.rev = ⟨(1 + (i.val + k.val) % n) % n, Nat.mod_lt _ hn⟩ := by
      symm; apply eq_sub_of_add_eq; apply Fin.ext
      rw [Fin.val_add, Fin.val_rev]
      change ((1 + (i.val + k.val) % n) % n + (n - (i.val + 1))) % n = k.val
      rw [Nat.mod_add_mod, Nat.add_comm 1 ((i.val + k.val) % n), Nat.add_assoc,
        Nat.mod_add_mod, show i.val + k.val + (1 + (n - (i.val + 1))) = k.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    rw [hu, hVec_eq ⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩]
  have hprod_scale : (∏ i : Fin n, (α * c i)) = ∏ k : Fin n, β ^ k.val := by
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hβ_prod_ne : (∏ k : Fin n, β ^ k.val) ≠ 0 :=
      (Finset.prod_pos fun k _ ↦ pow_pos hβ_pos _).ne'
    let g : ℕ → ℝ := fun r ↦ b ⟨r % n, Nat.mod_lt _ hn⟩
    have hG0_P : G 0 * (∏ i : Fin n, P i.val) = B ^ (n - 1) := by
      have hG0_eq : G 0 = ∏ r ∈ Finset.range n, g r ^ r := by dsimp [G, g]; simp only [zero_add]
      have hP_eq : ∀ t : ℕ, P t = ∏ r ∈ Finset.range t, g r := fun _ ↦ rfl
      rw [hG0_eq, Fin.prod_univ_eq_prod_range P, ← hP_n]; simp_rw [hP_eq]
      rw [hn', Nat.succ_sub_one]; exact weighted_prefix_prod_identity n' g
    have hβ_sq : (∏ k : Fin n, β ^ k.val) ^ 2 = B ^ (n - 1) := by
      rw [Fin.prod_univ_eq_prod_range (fun k ↦ β ^ k), Finset.prod_pow_eq_pow_sum,
        ← pow_mul, mul_comm _ 2, two_mul_sum_range n, pow_mul, hβ_pow]
    calc ∏ i : Fin n, (α * c i)
        = (G 0 * (∏ i : Fin n, P i.val)) / (∏ k : Fin n, β ^ k.val) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Finset.prod_div_distrib, hα_pow, mul_div_assoc]
      _ = ∏ k : Fin n, β ^ k.val := by
            rw [hG0_P, ← hβ_sq, sq, mul_div_cancel_right₀ _ hβ_prod_ne]
  have hfactor : ∀ i : Fin n, seqProdMatrix b i (σ i) =
      Matrix.rowCirculant (seqProdCirculantVec b) i.rev (σ i) *
        ((α * c i)⁻¹ * β ^ (σ i).val) := fun i ↦ by
    rw [hM_entry i (σ i), hR_rev i (σ i)]
    have : α ≠ 0 := hα_pos.ne'; have : c i ≠ 0 := (hc_pos i).ne'; field_simp
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hprod_scale,
    Equiv.prod_comp σ (fun k : Fin n ↦ β ^ k.val),
    inv_mul_cancel₀ (Finset.prod_pos fun k _ ↦ pow_pos hβ_pos _).ne', mul_one]
  refine (Equiv.prod_comp (revPerm n)
    (fun j : Fin n ↦ Matrix.rowCirculant (seqProdCirculantVec b) j.rev (σ j))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [revPerm_apply, Fin.rev_rev, Equiv.Perm.mul_apply, revPerm_apply]

/-- **Two-sequence Leibniz-term correspondence** (Lemma `\label{a_b}`,
`Thesis_wo_USTC.tex:2277-2292`): for positive $a, b : \mathrm{Fin}\, n \to \mathbb{R}_{>0}$
satisfying $a_k^n = \prod_{r=1}^{n-1} b_{(k + r - 1) \bmod n}^r$ for all $k$, and every
permutation $\sigma \in S_n$, the Leibniz term of $\mathcal{M}(b_0, \dots, b_{n-1})$ at $\sigma$
equals the Leibniz term of $\mathcal{R}(a_0, \dots, a_{n-1})$ at $\sigma \circ \theta$. -/
theorem seqProdMatrix_leibniz_term_eq_of_rel {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hrel : ∀ k : Fin n, a k ^ n =
      ∏ r ∈ Finset.Ico 1 n, b ⟨(k.val + r - 1) % n, Nat.mod_lt _ hn⟩ ^ r)
    (σ : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, seqProdMatrix b i (σ i) =
      ∏ i : Fin n, Matrix.rowCirculant a i ((σ * revPerm n) i) := by
  have ha_eq : a = seqProdCirculantVec b := by
    ext k
    have hpow : a k ^ n = (seqProdCirculantVec b k) ^ n := by
      rw [hrel k, seqProdCirculantVec_def]
      set Q : ℝ := ∏ r ∈ Finset.Ico 1 n, b ⟨(k.val + r - 1) % n, Nat.mod_lt _ hn⟩ ^ r
      have hQ_pos : 0 < Q := Finset.prod_pos fun r _ ↦ pow_pos (hb _) r
      change Q = (Q ^ (1 / (n : ℝ))) ^ n
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
    exact (pow_left_inj₀ (ha k).le (seqProdCirculantVec_pos hb k).le hn.ne').mp hpow
  rw [ha_eq]
  exact seqProdMatrix_leibniz_term_eq hn b hb σ

/-- **Signed determinant correspondence**: for positive $b_0, \dots, b_{n-1} \in \mathbb{R}_{> 0}$,
$\det \mathcal{M}(b_0, \dots, b_{n-1}) = \mathrm{sgn}(\theta) \det \mathcal{R}(a_0, \dots, a_{n-1})$
where $a = \mathrm{seqProdCirculantVec}\, b$ and $\theta = \mathrm{revPerm}\, n$. -/
theorem det_seqProdMatrix_eq_sign_mul_det_rowCirculant {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ)
    (hb : ∀ j, 0 < b j) :
    (seqProdMatrix b).det =
      (Equiv.Perm.sign (revPerm n) : ℤ) *
        (Matrix.rowCirculant (seqProdCirculantVec b)).det := by
  have hprod_inv : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (τ : Equiv.Perm (Fin n)),
      (∏ i : Fin n, A (τ i) i) = ∏ j : Fin n, A j (τ⁻¹ j) := fun A τ ↦ by
    refine (Equiv.prod_comp τ⁻¹ (fun i : Fin n ↦ A (τ i) i)).symm.trans ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hτ : τ (τ⁻¹ j) = j := by simp
    rw [hτ]
  rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i : Fin n, seqProdMatrix b (σ i) i) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n,
            Matrix.rowCirculant (seqProdCirculantVec b) ((revPerm n * σ) i) i := fun σ ↦ by
    congr 1
    have hinv : σ⁻¹ * revPerm n = (revPerm n * σ)⁻¹ := by
      rw [mul_inv_rev, show (revPerm n)⁻¹ = revPerm n from revPerm_symm n]
    rw [hprod_inv (seqProdMatrix b) σ, seqProdMatrix_leibniz_term_eq hn b hb σ⁻¹, hinv,
      ← hprod_inv (Matrix.rowCirculant (seqProdCirculantVec b)) (revPerm n * σ)]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  refine Fintype.sum_equiv (Equiv.mulLeft (revPerm n)) _ _ fun σ ↦ ?_
  change _ = ((Equiv.Perm.sign (revPerm n) : ℤ) : ℝ) *
    (((Equiv.Perm.sign (revPerm n * σ) : ℤ) : ℝ) *
      ∏ i : Fin n, Matrix.rowCirculant (seqProdCirculantVec b) ((revPerm n * σ) i) i)
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) =
      ((Equiv.Perm.sign (revPerm n) : ℤ) : ℝ) *
        ((Equiv.Perm.sign (revPerm n * σ) : ℤ) : ℝ) := by
    conv_lhs => rw [show σ = revPerm n * (revPerm n * σ) by
      rw [← mul_assoc, revPerm_mul_self, one_mul]]
    rw [map_mul, Units.val_mul, Int.cast_mul]
  rw [hsign, mul_assoc]

/-- **Explicit signed determinant correspondence**: for positive
$b_0, \dots, b_{n-1} \in \mathbb{R}_{> 0}$,
$\det \mathcal{M}(b_0, \dots, b_{n-1}) = (-1)^{\binom{n}{2}} \det \mathcal{R}(a_0, \dots, a_{n-1})$
where $a = \mathrm{seqProdCirculantVec}\, b$. -/
theorem det_seqProdMatrix_eq_neg_one_pow_mul_det_rowCirculant {n : ℕ} (hn : 0 < n)
    (b : Fin n → ℝ) (hb : ∀ j, 0 < b j) :
    (seqProdMatrix b).det =
      (-1 : ℝ) ^ n.choose 2 * (Matrix.rowCirculant (seqProdCirculantVec b)).det := by
  rw [det_seqProdMatrix_eq_sign_mul_det_rowCirculant hn b hb, sign_revPerm_eq]
  simp

/-- **Absolute determinant correspondence**: for positive
$b_0, \dots, b_{n-1} \in \mathbb{R}_{> 0}$,
$|\det \mathcal{M}(b_0, \dots, b_{n-1})| = |\det \mathcal{R}(\mathrm{seqProdCirculantVec}\, b)|$. -/
theorem abs_det_seqProdMatrix_eq_abs_det_rowCirculant {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ)
    (hb : ∀ j, 0 < b j) :
    |(seqProdMatrix b).det| = |(Matrix.rowCirculant (seqProdCirculantVec b)).det| := by
  rw [det_seqProdMatrix_eq_sign_mul_det_rowCirculant hn b hb, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (revPerm n)) with h | h
  · rw [h, Units.val_one, Int.cast_one, abs_one, one_mul]
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul]

end Papers.arxiv_2310_07071
