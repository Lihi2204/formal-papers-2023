module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto C. Díaz and Ana I. Julio,
"New results about the Inverse Eigenvalue Problem of a Graph", arXiv:2303.09739,
https://arxiv.org/abs/2303.09739 (DOI: 10.1142/s0219498827502483).
Original work dedicated to the public domain under CC0 1.0 Universal
(https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
(see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_09739.SpectralTools

/-!
# Orthogonal-Column Similarity Matrix $A = R D R^{-1}$

This module constructs the nonsingular matrix $R$ with pairwise orthogonal columns, its explicit
inverse $R^{-1} = \mathrm{diag}(\|\mathbf{x}_k\|^{-2}) R^T$, and the associated real symmetric
matrix $A = R \mathrm{diag}(d) R^{-1}$ from Section 3 of `arXiv:2303.09739`.

## Main declarations

* `Papers.arxiv_2303_09739.diazJulioEigvec`: the explicit column vectors $\mathbf{x}_k$ of $R$,
  equal to $\mathbf{e} = (1,\dots,1)^T$ for $k = 0$ and
  $(1,\dots,1, -(n - k), 0,\dots,0)^T$ with $k - 1$ trailing zeros for $1 \le k < n$.
* `Papers.arxiv_2303_09739.diazJulioNormSq`: the squared Euclidean norm $\|\mathbf{x}_k\|_2^2$,
  equal to $n$ for $k = 0$ and $(n - k)(n - k + 1)$ for $1 \le k < n$.
* `Papers.arxiv_2303_09739.diazJulioR` and `Papers.arxiv_2303_09739.diazJulioRInv`: the
  nonsingular matrix $R$ and its explicit inverse $R^{-1}$.
* `Papers.arxiv_2303_09739.diazJulioMatrix`: the symmetric matrix $A = R \mathrm{diag}(d) R^{-1}$,
  together with its characteristic polynomial, spectrum, eigenpairs, constant row sum, and
  bottom-right diagonal entry formula.

## Source correspondence

* Equation `(4)` (`main.tex:438-447`): `diazJulioEigvec`, `diazJulioR`,
  `diazJulioRInv`.
* Theorem 3.1 (`main.tex:451-549`, algebraic part): `diazJulioMatrix`,
  `isSymm_diazJulioMatrix`, `symmSpectrum_diazJulioMatrix`, `diazJulioMatrix_mulVec_eigvec`,
  `hasConstRowSum_diazJulioMatrix`, `diazJulioMatrix_last_diag`.
-/

@[expose] public section

namespace Papers.arxiv_2303_09739

open Matrix Polynomial SimpleGraph

/-! ### The nonsingular matrix $R$, its inverse $R^{-1}$, and column orthogonality -/

/-- The $k$-th column vector (`0`-indexed `k : Fin n`) of the orthogonal-column similarity matrix:
for `k = 0` it is the all-ones vector $(1,\dots,1)^T$; for `1 ≤ k < n` it equals
$(1,\dots,1, -(n - k), 0,\dots,0)^T$ with $n - k$ leading ones, entry $-(n - k)$ at index
$n - k$, and $k - 1$ trailing zeros. -/
def diazJulioEigvec (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  fun i ↦
    if i.1 < n - k.1 then 1
    else if i.1 = n - k.1 then -((n - k.1 : ℕ) : ℝ)
    else 0

theorem diazJulioEigvec_def (n : ℕ) (k : Fin n) :
    diazJulioEigvec n k =
      fun i ↦
        if i.1 < n - k.1 then 1
        else if i.1 = n - k.1 then -((n - k.1 : ℕ) : ℝ)
        else 0 :=
  rfl

@[simp]
theorem diazJulioEigvec_zero {n : ℕ} (hn : 0 < n) :
    diazJulioEigvec n ⟨0, hn⟩ = fun _ ↦ 1 := by
  ext i
  simp [diazJulioEigvec, i.2]

/-- Support characterization of `diazJulioEigvec n k`: entry `i` is nonzero if and only if
`i.1 ≤ n - k.1`. -/
theorem diazJulioEigvec_ne_zero_iff {n : ℕ} {k i : Fin n} :
    diazJulioEigvec n k i ≠ 0 ↔ i.1 ≤ n - k.1 := by
  dsimp [diazJulioEigvec]
  by_cases hlt : i.1 < n - k.1
  · simp [hlt, Nat.le_of_lt hlt]
  · by_cases heq : i.1 = n - k.1
    · have hpos : 0 < n - k.1 := by omega
      have hne : -((n - k.1 : ℕ) : ℝ) ≠ 0 :=
        neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos))
      simp only [heq, lt_irrefl, ↓reduceIte, ne_eq, le_refl, iff_true]
      exact hne
    · have hnotle : ¬ i.1 ≤ n - k.1 := by omega
      simp [hlt, heq, hnotle]

/-- Squared Euclidean norm of `diazJulioEigvec n k`: equal to $n$ for $k = 0$ and
$(n - k)(n - k + 1)$ for $1 \le k < n$. -/
def diazJulioNormSq (n : ℕ) (k : Fin n) : ℝ :=
  if k.1 = 0 then (n : ℝ) else ((n - k.1 : ℕ) : ℝ) * ((n - k.1 + 1 : ℕ) : ℝ)

theorem diazJulioNormSq_def (n : ℕ) (k : Fin n) :
    diazJulioNormSq n k =
      if k.1 = 0 then (n : ℝ) else ((n - k.1 : ℕ) : ℝ) * ((n - k.1 + 1 : ℕ) : ℝ) :=
  rfl

theorem diazJulioNormSq_pos {n : ℕ} (k : Fin n) : 0 < diazJulioNormSq n k := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.2
  dsimp [diazJulioNormSq]
  split_ifs with hk0
  · exact_mod_cast hn
  · have h1 : 0 < n - k.1 := by omega
    have h2 : 0 < n - k.1 + 1 := by omega
    exact mul_pos (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- Norm identity `diazJulioEigvec n k ⬝ᵥ diazJulioEigvec n k = diazJulioNormSq n k`. -/
theorem dotProduct_diazJulioEigvec_self {n : ℕ} (k : Fin n) :
    diazJulioEigvec n k ⬝ᵥ diazJulioEigvec n k = diazJulioNormSq n k := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.2
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
    rw [hk_eq, diazJulioEigvec_zero hn]
    simp [dotProduct, diazJulioNormSq]
  · set s : ℕ := n - k.1
    have hs_lt : s < n := by omega
    have hsplit : (∑ i : Fin n, diazJulioEigvec n k i * diazJulioEigvec n k i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s), (1 : ℝ)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 = s), (-(s : ℝ)) * (-(s : ℝ))) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i.1), (0 : ℝ)) := by
      have huniv : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.filter (fun i : Fin n ↦ i.1 < s) ∪
            Finset.univ.filter (fun i : Fin n ↦ i.1 = s)) ∪
            Finset.univ.filter (fun i : Fin n ↦ s < i.1) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
        exact iff_of_true trivial (by
          rcases lt_trichotomy i.1 s with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)
      conv_lhs => rw [huniv]
      rw [Finset.sum_union, Finset.sum_union]
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_filter] at hi
            simp [diazJulioEigvec, s, hi.2]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_filter] at hi
            simp [diazJulioEigvec, s, hi.2]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_filter] at hi
          have hnot1 : ¬ i.1 < s := by omega
          have hnot2 : i.1 ≠ s := by omega
          simp [diazJulioEigvec, s, hnot1, hnot2]
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_filter] at hi1 hi2
        omega
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_union, Finset.mem_filter] at hi1 hi2
        omega
    have hcard_lt : (Finset.univ.filter (fun i : Fin n ↦ i.1 < s)).card = s := by
      have heq : Finset.univ.filter (fun i : Fin n ↦ i.1 < s) = Finset.Iio ⟨s, hs_lt⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        rfl
      rw [heq, Fin.card_Iio]
    have hcard_eq : (Finset.univ.filter (fun i : Fin n ↦ i.1 = s)).card = 1 := by
      have heq : Finset.univ.filter (fun i : Fin n ↦ i.1 = s) = {⟨s, hs_lt⟩} := by
        ext i
        simp [Fin.ext_iff]
      rw [heq, Finset.card_singleton]
    change (∑ i : Fin n, diazJulioEigvec n k i * diazJulioEigvec n k i) = diazJulioNormSq n k
    rw [hsplit, Finset.sum_const, hcard_lt, Finset.sum_const, hcard_eq, Finset.sum_const_zero]
    simp only [nsmul_eq_mul, add_zero, diazJulioNormSq, hk0, ↓reduceIte, s]
    push_cast
    ring

/-- Pairwise orthogonality of distinct columns `diazJulioEigvec n k₁` and `diazJulioEigvec n k₂`. -/
theorem dotProduct_diazJulioEigvec_of_ne {n : ℕ} {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    diazJulioEigvec n k₁ ⬝ᵥ diazJulioEigvec n k₂ = 0 := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · rw [dotProduct_comm]
    exact this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  set s₂ : ℕ := n - k₂.1
  have hs₂_lt_s₁ : s₂ < n - k₁.1 := by
    have : k₁.1 < k₂.1 := hlt
    omega
  have hs₂_lt_n : s₂ < n := by omega
  have hterm : ∀ i : Fin n,
      diazJulioEigvec n k₁ i * diazJulioEigvec n k₂ i = diazJulioEigvec n k₂ i := by
    intro i
    by_cases hi : i.1 ≤ s₂
    · have hi1 : i.1 < n - k₁.1 := Nat.lt_of_le_of_lt hi hs₂_lt_s₁
      simp [diazJulioEigvec, hi1]
    · have hi1 : ¬ i.1 < s₂ := by omega
      have hi2 : i.1 ≠ s₂ := by omega
      simp [diazJulioEigvec, s₂, hi1, hi2]
  change (∑ i : Fin n, diazJulioEigvec n k₁ i * diazJulioEigvec n k₂ i) = 0
  simp_rw [hterm]
  have huniv : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter (fun i : Fin n ↦ i.1 < s₂) ∪ {⟨s₂, hs₂_lt_n⟩}) ∪
        Finset.univ.filter (fun i : Fin n ↦ s₂ < i.1) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, Fin.ext_iff]
    exact iff_of_true trivial (by
      rcases lt_trichotomy i.1 s₂ with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h)
  rw [huniv, Finset.sum_union, Finset.sum_union]
  · have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s₂), diazJulioEigvec n k₂ i) =
        (s₂ : ℝ) := by
      have heq : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s₂),
          diazJulioEigvec n k₂ i = 1 := by
        intro i hi
        rw [Finset.mem_filter] at hi
        simp [diazJulioEigvec, s₂, hi.2]
      rw [Finset.sum_congr rfl heq, Finset.sum_const]
      have hc : (Finset.univ.filter (fun i : Fin n ↦ i.1 < s₂)).card = s₂ := by
        have hI : Finset.univ.filter (fun i : Fin n ↦ i.1 < s₂) = Finset.Iio ⟨s₂, hs₂_lt_n⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
          rfl
        rw [hI, Fin.card_Iio]
      rw [hc]
      simp
    have h2 : (∑ i ∈ ({⟨s₂, hs₂_lt_n⟩} : Finset (Fin n)), diazJulioEigvec n k₂ i) =
        -(s₂ : ℝ) := by
      rw [Finset.sum_singleton]
      simp [diazJulioEigvec, s₂]
    have h3 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s₂ < i.1), diazJulioEigvec n k₂ i) =
        0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have hnot1 : ¬ i.1 < s₂ := by omega
      have hnot2 : i.1 ≠ s₂ := by omega
      simp [diazJulioEigvec, s₂, hnot1, hnot2]
    rw [h1, h2, h3]
    ring
  · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    exact fun h ↦ lt_irrefl s₂ h.2
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hi1 hi2
    rcases hi1 with ⟨_, hlt1⟩ | heq1
    · exact absurd hi2.2 (not_lt.mpr hlt1.le)
    · exact absurd hi2.2 (heq1 ▸ lt_irrefl s₂)

/-- The nonsingular $n \times n$ matrix $R$ whose $k$-th column is `diazJulioEigvec n k`. -/
def diazJulioR (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ diazJulioEigvec n k i

theorem diazJulioR_def (n : ℕ) :
    diazJulioR n = Matrix.of fun i k ↦ diazJulioEigvec n k i :=
  rfl

/-- Explicit inverse $R^{-1} = \mathrm{diag}(\|\mathbf{x}_k\|^{-2}) R^T$ of `diazJulioR n`. -/
noncomputable def diazJulioRInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun k ↦ (diazJulioNormSq n k)⁻¹) * (diazJulioR n)ᵀ

theorem transpose_diazJulioR_mul_self (n : ℕ) :
    (diazJulioR n)ᵀ * diazJulioR n = Matrix.diagonal (diazJulioNormSq n) := by
  ext k₁ k₂
  rw [Matrix.mul_apply]
  change diazJulioEigvec n k₁ ⬝ᵥ diazJulioEigvec n k₂ = _
  by_cases h : k₁ = k₂
  · subst h
    rw [dotProduct_diazJulioEigvec_self, Matrix.diagonal_apply_eq]
  · rw [dotProduct_diazJulioEigvec_of_ne h, Matrix.diagonal_apply_ne _ h]

@[simp]
theorem diazJulioRInv_mul_diazJulioR (n : ℕ) :
    diazJulioRInv n * diazJulioR n = 1 := by
  rw [diazJulioRInv, Matrix.mul_assoc, transpose_diazJulioR_mul_self,
    Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext k
  exact inv_mul_cancel₀ (diazJulioNormSq_pos k).ne'

@[simp]
theorem diazJulioR_mul_diazJulioRInv (n : ℕ) :
    diazJulioR n * diazJulioRInv n = 1 :=
  mul_eq_one_comm.mp (diazJulioRInv_mul_diazJulioR n)

/-- The symmetric matrix $A = R \mathrm{diag}(d) R^{-1}$ associated with diagonal tuple $d$. -/
noncomputable def diazJulioMatrix {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diazJulioR n * Matrix.diagonal d * diazJulioRInv n

theorem diazJulioMatrix_eq_conj_transpose {n : ℕ} (d : Fin n → ℝ) :
    diazJulioMatrix d =
      diazJulioR n * Matrix.diagonal (fun k ↦ d k * (diazJulioNormSq n k)⁻¹) * (diazJulioR n)ᵀ := by
  rw [diazJulioMatrix, diazJulioRInv, ← Matrix.mul_assoc (diazJulioR n * Matrix.diagonal d),
    Matrix.mul_assoc (diazJulioR n), Matrix.diagonal_mul_diagonal]

theorem isSymm_diazJulioMatrix {n : ℕ} (d : Fin n → ℝ) : (diazJulioMatrix d).IsSymm := by
  rw [diazJulioMatrix_eq_conj_transpose, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem charpoly_diazJulioMatrix {n : ℕ} (d : Fin n → ℝ) :
    (diazJulioMatrix d).charpoly = ∏ k : Fin n, (X - C (d k)) := by
  rw [diazJulioMatrix, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    diazJulioRInv_mul_diazJulioR, Matrix.one_mul, Matrix.charpoly_diagonal]

@[simp]
theorem symmSpectrum_diazJulioMatrix {n : ℕ} (d : Fin n → ℝ) :
    symmSpectrum (diazJulioMatrix d) = (List.ofFn d : Multiset ℝ) := by
  rw [symmSpectrum_def, charpoly_diazJulioMatrix, roots_prod_X_sub_C_fin]

/-- Eigenpair property: column $k$ of $R$ (`diazJulioEigvec n k`) is an eigenvector of
`diazJulioMatrix d` with eigenvalue `d k`. -/
theorem diazJulioMatrix_mulVec_eigvec {n : ℕ} (d : Fin n → ℝ) (k : Fin n) :
    diazJulioMatrix d *ᵥ diazJulioEigvec n k = d k • diazJulioEigvec n k := by
  have hcol : diazJulioEigvec n k = diazJulioR n *ᵥ Pi.single k 1 := by
    ext i
    simp [diazJulioR, Matrix.mulVec_single]
  have hdiag : Matrix.diagonal d *ᵥ Pi.single k (1 : ℝ) = d k • Pi.single k (1 : ℝ) := by
    ext j
    simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hjk
    · subst hjk
      ring
    · ring
  rw [hcol, diazJulioMatrix, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc (diazJulioR n), diazJulioRInv_mul_diazJulioR, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]

/-- Constant row-sum property $A \in \mathcal{CS}_{d_0}$. -/
theorem hasConstRowSum_diazJulioMatrix {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) :
    HasConstRowSum (diazJulioMatrix d) (d ⟨0, hn⟩) := by
  rw [hasConstRowSum_iff, ← diazJulioEigvec_zero hn, diazJulioMatrix_mulVec_eigvec,
    diazJulioEigvec_zero hn]
  ext
  simp

/-- Bottom-right diagonal entry formula $A_{n-1,n-1} = \frac{1}{n}(d_0 - d_1) + d_1$. -/
theorem diazJulioMatrix_last_diag {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℝ) :
    diazJulioMatrix d ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
      (1 / (n : ℝ)) * (d ⟨0, by omega⟩ - d ⟨1, by omega⟩) + d ⟨1, by omega⟩ := by
  rw [diazJulioMatrix_eq_conj_transpose, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  have hpair : ({k0, k1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hpair]
  · have hk01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
    rw [Finset.sum_pair hk01]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
    have hn_add : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (show n - 1 + 1 = n by omega)
    have hr0 : diazJulioR n ⟨n - 1, by omega⟩ k0 = 1 := by
      have hlt : n - 1 < n - k0.1 := by dsimp [k0]; omega
      simp [diazJulioR, diazJulioEigvec, hlt]
    have hr1 : diazJulioR n ⟨n - 1, by omega⟩ k1 = -((n - 1 : ℕ) : ℝ) := by
      have heq : n - 1 = n - k1.1 := rfl
      dsimp [diazJulioR, diazJulioEigvec]
      simp [heq, k1, Nat.cast_sub (show 1 ≤ n by omega)]
    have hsq0 : diazJulioNormSq n k0 = (n : ℝ) := by simp [diazJulioNormSq, k0]
    have hsq1 : diazJulioNormSq n k1 = ((n - 1 : ℕ) : ℝ) * (n : ℝ) := by
      simp [diazJulioNormSq, k1, hn_add]
    rw [hr0, hr1, hsq0, hsq1]
    dsimp [k0, k1]
    field_simp [hn_ne, hn1_ne]
    rw [Nat.cast_sub (show 1 ≤ n by omega)]
    norm_num
    ring
  · intro k _ hk_not
    rw [Finset.mem_insert, Finset.mem_singleton] at hk_not
    push Not at hk_not
    have hk_ge2 : 2 ≤ k.1 := by
      rcases hk_not with ⟨hne0, hne1⟩
      have h0 : k.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have h1 : k.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      omega
    have hr_zero : diazJulioR n ⟨n - 1, by omega⟩ k = 0 := by
      have h1 : ¬ (n - 1 < n - k.1) := by omega
      have h2 : n - 1 ≠ n - k.1 := by omega
      simp [diazJulioR, diazJulioEigvec, h1, h2]
    simp [hr_zero]

end Papers.arxiv_2303_09739

end
