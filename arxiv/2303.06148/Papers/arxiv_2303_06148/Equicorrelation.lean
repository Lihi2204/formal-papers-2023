module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "Probabilistic Overview
   of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche",
   arXiv:2303.06148 (v1), https://arxiv.org/abs/2303.06148v1, DOI:
   https://doi.org/10.17721/1812-5409.2023/2.7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06148/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Equicorrelation Matrix and Multivariate Gaussian Density

Formalizes the `n × n` equicorrelation matrix `R`, its positive definiteness for `0 ≤ ρ < 1`,
its determinant `\det R = (1 - ρ)^{n - 1} (1 + (n - 1) ρ)`, its explicit inverse `R⁻¹`, the
inverse-covariance quadratic form, and the multivariate normal density `\varphi_R`
(`\eqref{m_density}`) from Sections 3 and 4 of Andrius Grigutis, *Probabilistic Overview of
Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche*
(`arXiv:2303.06148v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_06148.equicorrelationMatrix`,
  `Papers.arxiv_2303_06148.equicorrelationMatrix_isSymm`,
  `Papers.arxiv_2303_06148.equicorrelationMatrix_posDef`:
  equicorrelation matrix `R`, symmetry, and positive definiteness for `1 ≤ n` and `0 ≤ ρ < 1`.
- `Papers.arxiv_2303_06148.det_equicorrelationMatrix`,
  `Papers.arxiv_2303_06148.equicorrelationInvMatrix`,
  `Papers.arxiv_2303_06148.equicorrelationMatrix_mul_inv`,
  `Papers.arxiv_2303_06148.inv_equicorrelationMatrix`,
  `Papers.arxiv_2303_06148.equicorrelationInvMatrix_quadForm`:
  determinant, inverse `R⁻¹`, and quadratic form expansion (Section 4).
- `Papers.arxiv_2303_06148.equicorrelationGaussianPDF`,
  `Papers.arxiv_2303_06148.equicorrelationGaussianPDF_eq_matrix_form`,
  `Papers.arxiv_2303_06148.equicorrelationGaussianPDF_eq_multivariateGaussianPDFReal`:
  multivariate normal density `\varphi_R` (`\eqref{m_density}`), matrix representation, and
  agreement with `TauCeti.Probability.multivariateGaussianPDFReal`.

## Source correspondence

`elsarticle-template-harv.tex` (`arXiv:2303.06148v1`):
- Section 3 (`\label{sec:statements}`, Corollary 1 `\label{corollary}`, `\eqref{m_density}`,
  lines 470–477) and Section 4 (`\label{sec:proofs}`, lines 555–617).
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2303_06148

/-! ### Equicorrelation Matrix, Determinant, and Inverse -/

/-- The `n × n` equicorrelation matrix `R` with `1` on the diagonal and `ρ` off the diagonal
(Corollary 1). -/
def equicorrelationMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Definitional unfolding of `equicorrelationMatrix`. -/
theorem equicorrelationMatrix_def (n : ℕ) (ρ : ℝ) :
    equicorrelationMatrix n ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by rfl

/-- Entrywise evaluation of `equicorrelationMatrix`. -/
@[simp, grind =]
theorem equicorrelationMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    equicorrelationMatrix n ρ i j = if i = j then 1 else ρ := by rfl

/-- The equicorrelation matrix is symmetric. -/
theorem equicorrelationMatrix_isSymm (n : ℕ) (ρ : ℝ) :
    (equicorrelationMatrix n ρ).IsSymm := by
  ext i j; simp [eq_comm]

private def equicorrelationUpperUnitriangular (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then -1 else 0

private lemma det_equicorrelationUpperUnitriangular (m : ℕ) :
    (equicorrelationUpperUnitriangular m).det = 1 := by
  have htri : (equicorrelationUpperUnitriangular m).IsUpperTriangular := by
    intro i j hij
    have hi0 : i ≠ 0 := by rintro rfl; exact not_lt_of_ge (Fin.zero_le j) hij
    simp only [equicorrelationUpperUnitriangular, Matrix.of_apply]
    split_ifs with hij'
    · exact absurd hij'.symm (ne_of_lt hij)
    · rfl
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [equicorrelationUpperUnitriangular]

/-- Determinant of the `n × n` equicorrelation matrix:
`\det R = (1 - ρ)^{n - 1} (1 + (n - 1) ρ)` for `1 ≤ n` (Section 4). -/
theorem det_equicorrelationMatrix {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) :
    (equicorrelationMatrix n ρ).det = (1 - ρ) ^ (n - 1) * (1 + ((n : ℝ) - 1) * ρ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  set c : ℝ := 1 + (m : ℝ) * ρ
  set M := equicorrelationMatrix (m + 1) ρ
  set M₁ := M.updateRow 0 (fun _ ↦ c)
  have hsum_rows : (∑ k : Fin (m + 1), (1 : ℝ) • M k) = fun _ ↦ c := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, M,
      equicorrelationMatrix_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase j, (if x = j then (1 : ℝ) else ρ) = (m : ℝ) * ρ := by
      have hterm : ∀ x ∈ Finset.univ.erase j, (if x = j then (1 : ℝ) else ρ) = ρ :=
        fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const]
      simp
    rw [hrest]
  have hdet1 : M₁.det = M.det := by
    have h := Matrix.det_updateRow_sum M 0 (fun _ ↦ (1 : ℝ))
    rw [hsum_rows, one_smul] at h; exact h
  set L := M₁ * equicorrelationUpperUnitriangular m
  have hL_entry : ∀ i j : Fin (m + 1),
      L i j = if j = 0 then (if i = 0 then c else ρ) else if i = j then 1 - ρ else 0 := by
    intro i j
    simp only [L, Matrix.mul_apply, equicorrelationUpperUnitriangular, Matrix.of_apply, mul_ite,
      mul_one, mul_neg, mul_zero]
    by_cases hj0 : j = 0
    · subst hj0
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      simp only [↓reduceIte]
      have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin (m + 1)),
          (if x = 0 then M₁ i x else if x = 0 then -M₁ i x else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
      rw [hrest, add_zero]
      by_cases hi0 : i = 0 <;> simp [hi0, M₁, M]
    · have hsplit : ∑ k : Fin (m + 1),
          (if k = j then M₁ i k else if k = 0 then -M₁ i k else 0) = M₁ i j - M₁ i 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        have h0mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hj0, Finset.mem_univ 0⟩
        rw [← Finset.add_sum_erase _ _ h0mem]
        simp only [Ne.symm hj0, ↓reduceIte]
        have hrest : ∑ x ∈ (Finset.univ.erase j).erase (0 : Fin (m + 1)),
            (if x = j then M₁ i x else if x = 0 then -M₁ i x else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
          have hxj : x ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          simp [hxj, hx0]
        rw [hrest, add_zero, sub_eq_add_neg]
      rw [hsplit]
      by_cases hi0 : i = 0
      · subst hi0; simp [hj0, Ne.symm hj0, M₁]
      · by_cases hij : i = j
        · subst hij; simp [hi0, M₁, M]
        · simp [hj0, hi0, hij, M₁, M]
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hj0 : j ≠ 0 := by rintro rfl; exact not_lt_of_ge (Fin.zero_le i) hij
    have hij' : i ≠ j := ne_of_lt hij
    rw [hL_entry i j]; simp [hj0, hij']
  have hL_det : L.det = c * (1 - ρ) ^ m := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))), hL_entry 0 0]
    simp only [↓reduceIte]
    congr 1
    have hprod : ∀ x ∈ Finset.univ.erase (0 : Fin (m + 1)), L x x = 1 - ρ := by
      intro x hx; rw [hL_entry x x]; simp [Finset.ne_of_mem_erase hx]
    rw [Finset.prod_congr rfl hprod, Finset.prod_const]; simp
  have hmul : L.det = M.det := by
    rw [Matrix.det_mul, hdet1, det_equicorrelationUpperUnitriangular, mul_one]
  rw [← hmul, hL_det]
  simp only [Nat.succ_sub_one, Nat.cast_succ, c]; ring

private noncomputable def equicorrelationFactorMatrix (n : ℕ) (ρ : ℝ) :
    Matrix (Fin n) (Option (Fin n)) ℝ :=
  Matrix.of fun i u ↦ Option.elim' (-√ρ) (fun j ↦ if i = j then √(1 - ρ) else 0) u

private lemma equicorrelationFactorMatrix_mul_transpose (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    equicorrelationFactorMatrix n ρ * (equicorrelationFactorMatrix n ρ).transpose =
      equicorrelationMatrix n ρ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, equicorrelationFactorMatrix,
    Matrix.of_apply, Fintype.sum_option, Option.elim'_none, Option.elim'_some,
    equicorrelationMatrix_apply]
  have hsum : ∑ k : Fin n,
      (if i = k then √(1 - ρ) else 0) * (if j = k then √(1 - ρ) else 0) =
      if i = j then 1 - ρ else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq, ite_pow, zero_pow two_ne_zero]
      rw [Finset.sum_ite_eq]
      simp [Real.sq_sqrt (sub_nonneg.mpr hρ1)]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  rw [hsum]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ← sq, neg_sq]; rw [Real.sq_sqrt hρ0]; ring
  · simp only [hij, ↓reduceIte, add_zero, ← sq, neg_sq]; rw [Real.sq_sqrt hρ0]

/-- The `n × n` equicorrelation matrix `R` is positive definite for `1 ≤ n` and `0 ≤ ρ < 1`
(Corollary 1, Section 4). -/
theorem equicorrelationMatrix_posDef {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (equicorrelationMatrix n ρ).PosDef := by
  have hρ2 : 0 < 1 + ((n : ℝ) - 1) * ρ := by
    linarith [mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hn)) hρ0]
  have hR_psd : (equicorrelationMatrix n ρ).PosSemidef := by
    rw [← equicorrelationFactorMatrix_mul_transpose n hρ0 hρ1.le]
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same (equicorrelationFactorMatrix n ρ)
  have hR_det : 0 < (equicorrelationMatrix n ρ).det := by
    rw [det_equicorrelationMatrix hn ρ]
    exact mul_pos (pow_pos (sub_pos.mpr hρ1) _) hρ2
  exact hR_psd.posDef_iff_det_ne_zero.mpr hR_det.ne'

/-- Explicit inverse matrix of the `n × n` equicorrelation matrix `R` (Section 4). -/
noncomputable def equicorrelationInvMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((1 - ρ) * (1 + ((n : ℝ) - 1) * ρ))⁻¹ •
    Matrix.of fun i j ↦ if i = j then 1 + ((n : ℝ) - 2) * ρ else -ρ

/-- Definitional unfolding of `equicorrelationInvMatrix`. -/
theorem equicorrelationInvMatrix_def (n : ℕ) (ρ : ℝ) :
    equicorrelationInvMatrix n ρ =
      ((1 - ρ) * (1 + ((n : ℝ) - 1) * ρ))⁻¹ •
        Matrix.of fun i j ↦ if i = j then 1 + ((n : ℝ) - 2) * ρ else -ρ := by rfl

/-- Entrywise evaluation of `equicorrelationInvMatrix`. -/
@[simp, grind =]
theorem equicorrelationInvMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    equicorrelationInvMatrix n ρ i j =
      ((1 - ρ) * (1 + ((n : ℝ) - 1) * ρ))⁻¹ *
        (if i = j then 1 + ((n : ℝ) - 2) * ρ else -ρ) := by
  simp [equicorrelationInvMatrix_def]

/-- Right-inverse product identity `R * R⁻¹ = 1` whenever `1 - ρ ≠ 0` and
`1 + (n - 1) ρ ≠ 0` (Section 4). -/
theorem equicorrelationMatrix_mul_inv (n : ℕ) {ρ : ℝ} (h1 : 1 - ρ ≠ 0)
    (h2 : 1 + ((n : ℝ) - 1) * ρ ≠ 0) :
    equicorrelationMatrix n ρ * equicorrelationInvMatrix n ρ = 1 := by
  have hden : (1 - ρ) * (1 + ((n : ℝ) - 1) * ρ) ≠ 0 := mul_ne_zero h1 h2
  ext i j
  simp only [Matrix.mul_apply, equicorrelationMatrix_apply, equicorrelationInvMatrix_apply,
    Matrix.one_apply]
  simp_rw [mul_left_comm _ (((1 - ρ) * (1 + ((n : ℝ) - 1) * ρ))⁻¹), ← Finset.mul_sum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, one_mul]
    have hrest : ∑ k ∈ Finset.univ.erase i,
        (if i = k then (1 : ℝ) else ρ) * (if k = i then 1 + ((n : ℝ) - 2) * ρ else -ρ) =
        ((n : ℝ) - 1) * (ρ * -ρ) := by
      have hterm : ∀ k ∈ Finset.univ.erase i,
          (if i = k then (1 : ℝ) else ρ) * (if k = i then 1 + ((n : ℝ) - 2) * ρ else -ρ) =
          ρ * -ρ := by
        intro k hk
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        simp [Ne.symm hki, hki]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const]
      have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub (Fin.pos i)]
      rw [nsmul_eq_mul, hcard]
    rw [hrest, inv_mul_eq_iff_eq_mul₀ hden]; ring
  · simp only [hij, ↓reduceIte]
    have hne_ji : j ≠ i := Ne.symm hij
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hne_ji, Finset.mem_univ j⟩)]
    simp only [↓reduceIte, hij, one_mul]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
        (if i = k then (1 : ℝ) else ρ) * (if k = j then 1 + ((n : ℝ) - 2) * ρ else -ρ) =
        ((n : ℝ) - 2) * (ρ * -ρ) := by
      have hterm : ∀ k ∈ (Finset.univ.erase i).erase j,
          (if i = k then (1 : ℝ) else ρ) * (if k = j then 1 + ((n : ℝ) - 2) * ρ else -ρ) =
          ρ * -ρ := by
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [Ne.symm hki, hkj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const]
      have hcard : (((Finset.univ.erase i).erase j).card : ℝ) = (n : ℝ) - 2 := by
        have hlt : 1 < n := by
          have hcard1 := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
          rwa [Fintype.card_fin] at hcard1
        have h2' : 2 ≤ n := Nat.succ_le_of_lt hlt
        have hjmem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hne_ji, Finset.mem_univ j⟩
        rw [Finset.card_erase_of_mem hjmem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        have h1' : 1 ≤ n := le_trans (by decide) h2'
        rw [Nat.cast_sub (Nat.le_sub_of_add_le h2'), Nat.cast_sub h1']
        simp only [Nat.cast_one]; ring
      rw [nsmul_eq_mul, hcard]
    rw [hrest, inv_mul_eq_iff_eq_mul₀ hden]; ring

/-- Matrix inverse `(equicorrelationMatrix n ρ)⁻¹ = equicorrelationInvMatrix n ρ` (Section 4). -/
theorem inv_equicorrelationMatrix (n : ℕ) {ρ : ℝ} (h1 : 1 - ρ ≠ 0)
    (h2 : 1 + ((n : ℝ) - 1) * ρ ≠ 0) :
    (equicorrelationMatrix n ρ)⁻¹ = equicorrelationInvMatrix n ρ :=
  Matrix.inv_eq_right_inv (equicorrelationMatrix_mul_inv n h1 h2)

/-- Expansion of the inverse-covariance quadratic form `xᵀ R⁻¹ x` into diagonal and strictly
upper-triangular pairwise sums (`\eqref{m_density}`, Section 4). -/
theorem equicorrelationInvMatrix_quadForm (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    ∑ i, ∑ j, x i * equicorrelationInvMatrix n ρ i j * x j =
      ((1 + ((n : ℝ) - 2) * ρ) * ∑ i, x i ^ 2 -
        2 * ρ * ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j) /
        ((1 - ρ) * (1 + ((n : ℝ) - 1) * ρ)) := by
  set d : ℝ := (1 - ρ) * (1 + ((n : ℝ) - 1) * ρ)
  set a : ℝ := 1 + ((n : ℝ) - 2) * ρ
  have hsplit_j : ∀ i : Fin n,
      (∑ j : Fin n, x i * (if i = j then a else -ρ) * x j) =
        a * x i ^ 2 - ρ * (∑ j ∈ Finset.Ioi i, x i * x j) -
          ρ * (∑ j ∈ Finset.Iio i, x i * x j) := by
    intro i
    have huniv : (Finset.univ : Finset (Fin n)) = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio, true_iff]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hdisj2 : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
      Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
        lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_union hdisj2]
    simp only [↓reduceIte]
    have hioi : ∑ j ∈ Finset.Ioi i, x i * (if i = j then a else -ρ) * x j =
        -ρ * ∑ j ∈ Finset.Ioi i, x i * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [ne_of_lt (Finset.mem_Ioi.mp hj), ↓reduceIte]; ring
    have hiio : ∑ j ∈ Finset.Iio i, x i * (if i = j then a else -ρ) * x j =
        -ρ * ∑ j ∈ Finset.Iio i, x i * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [ne_of_gt (Finset.mem_Iio.mp hj), ↓reduceIte]; ring
    rw [hioi, hiio]; ring
  have hsymm_sum :
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, x i * x j) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, x i * x j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at *
      exact hp
    · intro p₁ _ p₂ _ h; cases p₁; cases p₂; cases h; rfl
    · intro q hq
      exact ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩
    · intro p _; exact mul_comm _ _
  have houter :
      (∑ i : Fin n, ∑ j : Fin n, x i * (if i = j then a else -ρ) * x j) =
        a * ∑ i, x i ^ 2 - 2 * ρ * ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j := by
    simp_rw [hsplit_j, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsymm_sum]; ring
  have hterm : ∀ i j : Fin n,
      x i * equicorrelationInvMatrix n ρ i j * x j =
        d⁻¹ * (x i * (if i = j then a else -ρ) * x j) := by
    intro i j; simp only [equicorrelationInvMatrix_apply, d, a]; ring
  calc
    ∑ i, ∑ j, x i * equicorrelationInvMatrix n ρ i j * x j
      = d⁻¹ * ∑ i, ∑ j, x i * (if i = j then a else -ρ) * x j := by
          simp_rw [hterm, ← Finset.mul_sum]
    _ = (a * ∑ i, x i ^ 2 - 2 * ρ * ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j) / d := by
          rw [houter, div_eq_inv_mul]

/-! ### Multivariate Gaussian Density with Equicorrelation Matrix -/

/-- Multivariate Gaussian density `\varphi_R` with equicorrelation matrix `R`
(`\eqref{m_density}`). -/
noncomputable def equicorrelationGaussianPDF (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp
      (((1 + ((n : ℝ) - 2) * ρ) * ∑ i, x i ^ 2 -
          2 * ρ * ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j) /
        (-2 * (1 - ρ) * (1 + ((n : ℝ) - 1) * ρ))) /
    √((2 * Real.pi) ^ n * (1 - ρ) ^ (n - 1) * (1 + ((n : ℝ) - 1) * ρ))

/-- Definitional unfolding of `equicorrelationGaussianPDF`. -/
theorem equicorrelationGaussianPDF_def (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    equicorrelationGaussianPDF n ρ x =
      Real.exp
          (((1 + ((n : ℝ) - 2) * ρ) * ∑ i, x i ^ 2 -
              2 * ρ * ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j) /
            (-2 * (1 - ρ) * (1 + ((n : ℝ) - 1) * ρ))) /
        √((2 * Real.pi) ^ n * (1 - ρ) ^ (n - 1) * (1 + ((n : ℝ) - 1) * ρ)) := by rfl

/-- Pointwise evaluation of `equicorrelationGaussianPDF`. -/
@[simp, grind =]
theorem equicorrelationGaussianPDF_apply (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    equicorrelationGaussianPDF n ρ x =
      Real.exp
          (((1 + ((n : ℝ) - 2) * ρ) * ∑ i, x i ^ 2 -
              2 * ρ * ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j) /
            (-2 * (1 - ρ) * (1 + ((n : ℝ) - 1) * ρ))) /
        √((2 * Real.pi) ^ n * (1 - ρ) ^ (n - 1) * (1 + ((n : ℝ) - 1) * ρ)) := by rfl

/-- Matrix form of the equicorrelation multivariate Gaussian density `\varphi_R`
(`\eqref{m_density}`, Section 4). -/
theorem equicorrelationGaussianPDF_eq_matrix_form {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) (x : Fin n → ℝ) :
    equicorrelationGaussianPDF n ρ x =
      Real.exp (-(1 / 2) * ∑ i, ∑ j, x i * equicorrelationInvMatrix n ρ i j * x j) /
        √((2 * Real.pi) ^ n * (equicorrelationMatrix n ρ).det) := by
  rw [equicorrelationGaussianPDF_apply, equicorrelationInvMatrix_quadForm,
    det_equicorrelationMatrix hn ρ]
  congr 2
  · have hden : -2 * (1 - ρ) * (1 + ((n : ℝ) - 1) * ρ) =
        (-2) * ((1 - ρ) * (1 + ((n : ℝ) - 1) * ρ)) := by ring
    rw [hden, div_mul_eq_div_div]; ring
  · ring

/-- Agreement of `equicorrelationGaussianPDF` with `TauCeti.Probability.multivariateGaussianPDFReal`
for `1 ≤ n`, `ρ < 1`, and `0 < 1 + (n - 1) ρ` (Corollary 1, Section 4). -/
theorem equicorrelationGaussianPDF_eq_multivariateGaussianPDFReal {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ1 : ρ < 1) (hρ2 : 0 < 1 + ((n : ℝ) - 1) * ρ) (x : Fin n → ℝ) :
    equicorrelationGaussianPDF n ρ x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (equicorrelationMatrix n ρ)
        (WithLp.toLp 2 x) := by
  have h1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρ1)
  have h2 : 1 + ((n : ℝ) - 1) * ρ ≠ 0 := hρ2.ne'
  have hdet : 0 < (equicorrelationMatrix n ρ).det := by
    rw [det_equicorrelationMatrix hn ρ]
    exact mul_pos (pow_pos (sub_pos.mpr hρ1) _) hρ2
  have hπ : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
  rw [equicorrelationGaussianPDF_eq_matrix_form hn ρ x,
    TauCeti.Probability.multivariateGaussianPDFReal_def, inv_equicorrelationMatrix n h1 h2]
  simp only [Fintype.card_fin, sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hnorm : ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (equicorrelationMatrix n ρ).det ^ (-(1 : ℝ) / 2)) =
      (√((2 * Real.pi) ^ n * (equicorrelationMatrix n ρ).det))⁻¹ := by
    have h1' : (2 * Real.pi) ^ (-(n : ℝ) / 2) = (√((2 * Real.pi) ^ n))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_mul (by positivity),
        ← Real.rpow_neg (by positivity)]
      congr 1; ring
    have h2' : (equicorrelationMatrix n ρ).det ^ (-(1 : ℝ) / 2) =
        (√((equicorrelationMatrix n ρ).det))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]
      congr 1; ring
    rw [h1', h2', Real.sqrt_mul hπ.le, mul_inv]
  rw [hnorm, div_eq_inv_mul]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← neg_div, ← neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Papers.arxiv_2303_06148
