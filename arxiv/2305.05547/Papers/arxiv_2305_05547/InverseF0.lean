module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Mondal, K. C. Sivakumar, "A short
   survey of $Z$-matrices and new results on the subclass of $F_0$-matrices", arXiv:2305.05547,
   https://arxiv.org/abs/2305.05547v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05547/README.md.
-/

public import Papers.arxiv_2305_05547.Defs
public import Papers.arxiv_2305_05547.SurveyBasic
public import Papers.arxiv_2305_05547.SurveyClasses

/-!
# Type $D$ Matrices and Inverse $F_0$-Matrices (`arXiv:2305.05547`, Section 2 & Section 4.4)

This module formalizes the explicit tridiagonal inverse and general minor theory of type $D$
matrices together with Theorems 2.2, 2.3, 4.18, 4.19, 4.20, 4.21, and Example 4.22 from Samir
Mondal and K. C. Sivakumar, *"A short survey of $Z$-matrices and new results on the subclass of
$F_0$-matrices"* (`arXiv:2305.05547v1`).

## Main results

* `typeDInv`, `typeDMatrix_mul_typeDInv`, `inv_typeDMatrix_eq_typeDInv`,
  `inv_typeDMatrix_isTridiagonal`, `inv_typeDMatrix_isZMatrix`: explicit symmetric tridiagonal
  inverse of a type $D$ matrix (`main.tex:194-202, 927-932`).
* `det_submatrix_typeDMatrix_eq_zero`, `det_submatrix_typeDMatrix_succ_succ`,
  `det_submatrix_typeDMatrix_nonneg`, `det_submatrix_typeDMatrix_nonpos`, `det_typeDMatrix`:
  general minor reduction and full determinant formula for type $D$ matrices.
* `isTypeDMatrix_isInverseMMatrix_and_isTridiagonal`: **Theorem 2.2** (Markham,
  `main.tex:194-196`).
* `isTypeDMatrix_isTotallyNonpositive`: **Theorem 4.19** (`\label{totallynonpositive}`, G. A.
  Johnson, `main.tex:888-890`).
* `isTypeDMatrix_isInverseN0Matrix_and_isTridiagonal`: **Theorem 2.3** (G. A. Johnson,
  `main.tex:200-202`).
* `isInverseF0Matrix_iff_det_neg_and_deleteRowCol_det_eq_zero`: **Theorem 4.18**
  (`\label{charinvf0}`, `main.tex:870-873`).
* `typeDMatrix_hasNonposMinorsOfOrderAtLeastTwo_and_det_neg`,
  `isTypeDMatrix_hasNonposMinorsOfOrderAtLeastTwo_and_det_neg`: **Theorem 4.20**
  (`\label{dn+1}`, `main.tex:892-896`).
* `isTypeDMatrix_isInverseF0Matrix_and_isTridiagonal`,
  `isTypeDMatrix_inv_isF0Matrix_and_isTridiagonal`: **Theorem 4.21** (`\label{d_n+1f0}`,
  `main.tex:927-929`).
* `example4_22Matrix`, `example4_22Matrix_isTypeD`, `example4_22Matrix_inv`,
  `example4_22Matrix_isInverseF0_and_isTridiagonal`, `example4_22Matrix_inv_leading3_isN0Matrix`:
  **Example 4.22** (`main.tex:936-960`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2305_05547

/-! ### 1. Explicit tridiagonal inverse of type $D$ matrices -/

section TypeDInverse

/-- The explicit symmetric tridiagonal inverse of `typeDMatrix a` for a strictly increasing
sequence `a : Fin (n + 1) → ℝ` with `a 0 ≠ 0` (`main.tex:194-202, 927-932`). -/
noncomputable def typeDInv {n : ℕ} (a : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      (if i.1 = 0 then (a 0)⁻¹ else (a i - a ⟨i.1 - 1, by omega⟩)⁻¹) +
        if hn : i.1 < n then (a ⟨i.1 + 1, by omega⟩ - a i)⁻¹ else 0
    else if i.1 + 1 = j.1 then -(a j - a i)⁻¹
    else if j.1 + 1 = i.1 then -(a i - a j)⁻¹
    else 0

/-- Definitional expansion of `typeDInv`. -/
theorem typeDInv_def {n : ℕ} (a : Fin (n + 1) → ℝ) :
    typeDInv a = Matrix.of fun i j ↦
      if i = j then
        (if i.1 = 0 then (a 0)⁻¹ else (a i - a ⟨i.1 - 1, by omega⟩)⁻¹) +
          if hn : i.1 < n then (a ⟨i.1 + 1, by omega⟩ - a i)⁻¹ else 0
      else if i.1 + 1 = j.1 then -(a j - a i)⁻¹
      else if j.1 + 1 = i.1 then -(a i - a j)⁻¹
      else 0 := by
  rfl

/-- Entrywise evaluation of `typeDInv`. -/
@[simp]
theorem typeDInv_apply {n : ℕ} (a : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    typeDInv a i j =
      if i = j then
        (if i.1 = 0 then (a 0)⁻¹ else (a i - a ⟨i.1 - 1, by omega⟩)⁻¹) +
          if hn : i.1 < n then (a ⟨i.1 + 1, by omega⟩ - a i)⁻¹ else 0
      else if i.1 + 1 = j.1 then -(a j - a i)⁻¹
      else if j.1 + 1 = i.1 then -(a i - a j)⁻¹
      else 0 := by
  rfl

/-- `typeDInv a` is symmetric. -/
theorem isSymm_typeDInv {n : ℕ} (a : Fin (n + 1) → ℝ) : (typeDInv a).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, typeDInv_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases h1 : i.1 + 1 = j.1
    · have h2 : ¬ j.1 + 1 = i.1 := by omega
      simp [h1, h2]
    · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]

/-- `typeDInv a` is tridiagonal. -/
theorem typeDInv_isTridiagonal {n : ℕ} (a : Fin (n + 1) → ℝ) : (typeDInv a).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]
  intro i j hij
  have h1 : i ≠ j := by intro h; subst h; omega
  have h2 : ¬ i.1 + 1 = j.1 := by omega
  have h3 : ¬ j.1 + 1 = i.1 := by omega
  simp [typeDInv_apply, h1, h2, h3]

/-- For strictly increasing `a`, `typeDInv a` is a $Z$-matrix. -/
theorem typeDInv_isZMatrix {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a) :
    (typeDInv a).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  simp only [typeDInv_apply, hij, ↓reduceIte]
  split_ifs with h1 h2
  · exact neg_nonpos.mpr (inv_nonneg.mpr (sub_pos.mpr (ha (by rw [Fin.lt_def]; omega))).le)
  · exact neg_nonpos.mpr (inv_nonneg.mpr (sub_pos.mpr (ha (by rw [Fin.lt_def]; omega))).le)
  · exact le_rfl

/-- Multiplying `typeDMatrix a` by `typeDInv a` yields the identity matrix whenever `a` is strictly
increasing with `a 0 ≠ 0`. -/
theorem typeDMatrix_mul_typeDInv {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (ha0 : a 0 ≠ 0) : typeDMatrix a * typeDInv a = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  let jPrev : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
  have hsplit : ∀ k : Fin (n + 1),
      typeDInv a k j =
        ((if k = j then (if j.1 = 0 then (a 0)⁻¹ else (a j - a jPrev)⁻¹) else 0) +
          (if k.1 + 1 = j.1 then -(a j - a k)⁻¹ else 0)) +
        ((if k = j then (if h : j.1 < n then (a ⟨j.1 + 1, by omega⟩ - a j)⁻¹ else 0) else 0) +
          (if j.1 + 1 = k.1 then -(a k - a j)⁻¹ else 0)) := by
    intro k
    rw [typeDInv_apply]
    by_cases hkj : k = j
    · subst hkj
      have hne : ¬ k.1 + 1 = k.1 := by omega
      simp only [↓reduceIte, hne, add_zero, jPrev]
    · by_cases h1 : k.1 + 1 = j.1
      · have h2 : ¬ j.1 + 1 = k.1 := by omega
        simp [hkj, h1, h2]
      · by_cases h2 : j.1 + 1 = k.1 <;> simp [hkj, h1, h2]
  simp_rw [typeDMatrix_apply, hsplit, mul_add, Finset.sum_add_distrib]
  have hleft :
      (∑ k : Fin (n + 1), a (min i k) *
          (if k = j then (if j.1 = 0 then (a 0)⁻¹ else (a j - a jPrev)⁻¹) else 0)) +
        (∑ k : Fin (n + 1), a (min i k) * (if k.1 + 1 = j.1 then -(a j - a k)⁻¹ else 0)) =
      if j.1 ≤ i.1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    by_cases hj0 : j.1 = 0
    · have hjz : j = 0 := Fin.ext hj0
      rw [Finset.sum_eq_zero fun k _ ↦ by simp [show ¬ k.1 + 1 = j.1 by omega], add_zero]
      simp [hjz, mul_inv_cancel₀ ha0]
    · rw [Finset.sum_eq_single jPrev
        (fun k _ hk ↦ by
          simp [show ¬ k.1 + 1 = j.1 from fun _ ↦ hk (Fin.ext (by dsimp [jPrev]; omega))])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [hj0, ↓reduceIte, show jPrev.1 + 1 = j.1 by dsimp [jPrev]; omega]
      by_cases hji : j.1 ≤ i.1
      · simp only [hji, ↓reduceIte]
        rw [min_eq_right (Fin.le_def.mpr hji),
          min_eq_right (Fin.le_def.mpr (show jPrev.1 ≤ i.1 by dsimp [jPrev]; omega))]
        have hpos : 0 < a j - a jPrev := sub_pos.mpr (ha (by rw [Fin.lt_def]; dsimp [jPrev]; omega))
        calc a j * (a j - a jPrev)⁻¹ + a jPrev * -(a j - a jPrev)⁻¹
            = (a j - a jPrev) * (a j - a jPrev)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      · simp only [hji, ↓reduceIte]
        rw [min_eq_left (Fin.le_def.mpr (by omega : i.1 ≤ j.1)),
          min_eq_left (Fin.le_def.mpr (show i.1 ≤ jPrev.1 by dsimp [jPrev]; omega))]
        ring
  have hright :
      (∑ k : Fin (n + 1), a (min i k) *
          (if k = j then (if h : j.1 < n then (a ⟨j.1 + 1, by omega⟩ - a j)⁻¹ else 0) else 0)) +
        (∑ k : Fin (n + 1), a (min i k) * (if j.1 + 1 = k.1 then -(a k - a j)⁻¹ else 0)) =
      if j.1 < i.1 then (-1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    by_cases hjn : j.1 < n
    · let jNext : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
      rw [Finset.sum_eq_single jNext
        (fun k _ hk ↦ by
          simp [show ¬ j.1 + 1 = k.1 from fun _ ↦ hk (Fin.ext (by dsimp [jNext]; omega))])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [hjn, ↓reduceDIte, show j.1 + 1 = jNext.1 from rfl, ↓reduceIte]
      by_cases hji : j.1 < i.1
      · simp only [hji, ↓reduceIte]
        rw [min_eq_right (Fin.le_def.mpr (by omega : j.1 ≤ i.1)),
          min_eq_right (Fin.le_def.mpr (show jNext.1 ≤ i.1 by dsimp [jNext]; omega))]
        have hpos : 0 < a jNext - a j := sub_pos.mpr (ha (by rw [Fin.lt_def]; dsimp [jNext]; omega))
        change a j * (a jNext - a j)⁻¹ + a jNext * -(a jNext - a j)⁻¹ = -1
        calc a j * (a jNext - a j)⁻¹ + a jNext * -(a jNext - a j)⁻¹
            = -((a jNext - a j) * (a jNext - a j)⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hpos.ne']
      · simp only [hji, ↓reduceIte]
        rw [min_eq_left (Fin.le_def.mpr (by omega : i.1 ≤ j.1)),
          min_eq_left (Fin.le_def.mpr (show i.1 ≤ jNext.1 by dsimp [jNext]; omega))]
        change a i * (a jNext - a j)⁻¹ + a i * -(a jNext - a j)⁻¹ = 0
        ring
    · rw [Finset.sum_eq_zero fun k _ ↦ by simp [show ¬ j.1 + 1 = k.1 by omega]]
      simp [hjn, show ¬ j.1 < i.1 by omega]
  rw [hleft, hright, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hlt : j.1 < i.1
    · simp [hij, hlt, hlt.le]
    · have hnotle : ¬ j.1 ≤ i.1 := fun hle ↦ hij (Fin.ext (by omega))
      simp [hij, hlt, hnotle]

/-- `typeDMatrix a` is invertible whenever `a` is strictly increasing and `a 0 ≠ 0`. -/
theorem isUnit_typeDMatrix {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a) (ha0 : a 0 ≠ 0) :
    IsUnit (typeDMatrix a) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_exists_inv.mpr ⟨(typeDInv a).det, ?_⟩
  rw [← Matrix.det_mul, typeDMatrix_mul_typeDInv ha ha0, Matrix.det_one]

/-- The inverse of `typeDMatrix a` is `typeDInv a` whenever `a` is strictly increasing and
`a 0 ≠ 0`. -/
theorem inv_typeDMatrix_eq_typeDInv {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (ha0 : a 0 ≠ 0) : (typeDMatrix a)⁻¹ = typeDInv a :=
  Matrix.inv_eq_right_inv (typeDMatrix_mul_typeDInv ha ha0)

/-- The inverse of `typeDMatrix a` is tridiagonal (`main.tex:194-202, 927-932`). -/
theorem inv_typeDMatrix_isTridiagonal {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (ha0 : a 0 ≠ 0) : (typeDMatrix a)⁻¹.IsTridiagonal := by
  rw [inv_typeDMatrix_eq_typeDInv ha ha0]
  exact typeDInv_isTridiagonal a

/-- The inverse of `typeDMatrix a` is a $Z$-matrix whenever `a` is strictly increasing and
`a 0 ≠ 0`. -/
theorem inv_typeDMatrix_isZMatrix {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (ha0 : a 0 ≠ 0) : (typeDMatrix a)⁻¹.IsZMatrix := by
  rw [inv_typeDMatrix_eq_typeDInv ha ha0]
  exact typeDInv_isZMatrix ha

end TypeDInverse

/-! ### 2. General minor reduction and determinant formula for type $D$ matrices -/

section TypeDMinors

/-- Helper: column-subtraction reduction for a `(k + 2) × (k + 2)` minor of `typeDMatrix a` when
`r 0 ≤ c 0`. -/
private theorem det_submatrix_typeDMatrix_succ_succ_of_le {k n : ℕ} (a : Fin n → ℝ)
    {r c : Fin (k + 2) → Fin n} (hr : StrictMono r) (hc : StrictMono c) (hrc : r 0 ≤ c 0) :
    ((typeDMatrix a).submatrix r c).det =
      if r 1 ≤ c 0 then 0
      else a (r 0) *
        ((typeDMatrix (fun t ↦ a t - a (c 0))).submatrix (r ∘ Fin.succ) (c ∘ Fin.succ)).det := by
  set M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := (typeDMatrix a).submatrix r c
  let U : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
    Matrix.of fun p q ↦ if p = q then 1 else if p = 0 then -1 else 0
  have hU_tri : U.BlockTriangular id := fun p q hqp ↦ by
    have hpq : p ≠ q := ne_of_gt hqp
    have hp0 : p ≠ 0 := by intro h; subst h; exact not_lt_of_ge (Fin.zero_le q) hqp
    simp [U, hpq, hp0]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    exact Finset.prod_eq_one fun p _ ↦ by simp [U]
  have hMU_zero : ∀ p, (M * U) p 0 = M p 0 := fun p ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (k + 2))]
    · simp [U]
    · intro t _ ht; simp [U, ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hMU_succ : ∀ (p : Fin (k + 2)) (j : Fin (k + 1)),
      (M * U) p j.succ = M p j.succ - M p 0 := fun p j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h0 : U 0 j.succ = -1 := by simp [U, (Fin.succ_ne_zero j).symm]
    have htail : ∑ s : Fin (k + 1), M p s.succ * U s.succ j.succ = M p j.succ := by
      rw [Finset.sum_eq_single j]
      · simp [U]
      · intro s _ hs
        have hne : s.succ ≠ j.succ := fun h ↦ hs (Fin.succ_injective _ h)
        simp [U, hne, Fin.succ_ne_zero s]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, htail]; ring
  have hrow0 : ∀ j : Fin (k + 1), (M * U) 0 j.succ = 0 := fun j ↦ by
    rw [hMU_succ]; simp only [M, Matrix.submatrix_apply, typeDMatrix_apply]
    rw [min_eq_left (hrc.trans (hc.monotone (Fin.zero_le _))), min_eq_left hrc, sub_self]
  have hdet_eq : M.det = a (r 0) * ((M * U).submatrix Fin.succ Fin.succ).det := by
    rw [show M.det = (M * U).det by rw [Matrix.det_mul, hU_det, mul_one],
      Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hsum0 : ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j.succ : ℕ) * (M * U) 0 j.succ *
        ((M * U).submatrix Fin.succ j.succ.succAbove).det = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hrow0 j, mul_zero, zero_mul]
    rw [hsum0, add_zero, hMU_zero]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, M, Matrix.submatrix_apply,
      typeDMatrix_apply, min_eq_left hrc]
  rw [hdet_eq]
  by_cases hr1 : r 1 ≤ c 0
  · simp only [hr1, ↓reduceIte]
    have hzrow : ∀ j, ((M * U).submatrix Fin.succ Fin.succ) 0 j = 0 := fun j ↦ by
      simp only [Matrix.submatrix_apply]; rw [hMU_succ]
      simp only [M, Matrix.submatrix_apply, typeDMatrix_apply]
      rw [show (0 : Fin (k + 1)).succ = 1 from rfl,
        min_eq_left (hr1.trans (hc.monotone (Fin.zero_le _))), min_eq_left hr1, sub_self]
    rw [Matrix.det_eq_zero_of_row_eq_zero 0 hzrow, mul_zero]
  · simp only [hr1, ↓reduceIte]; congr 1
    have hlt : c 0 < r 1 := lt_of_not_ge hr1
    have hsub : (M * U).submatrix Fin.succ Fin.succ =
        (typeDMatrix (fun t ↦ a t - a (c 0))).submatrix (r ∘ Fin.succ) (c ∘ Fin.succ) := by
      ext i j
      simp only [Matrix.submatrix_apply, Function.comp_apply, typeDMatrix_apply]
      rw [hMU_succ]; simp only [M, Matrix.submatrix_apply, typeDMatrix_apply]
      have hcle : c 0 ≤ r i.succ := hlt.le.trans (hr.monotone (by rw [Fin.le_def]; simp))
      rw [min_eq_right hcle]
    rw [hsub]

/-- General minor reduction for `typeDMatrix a`: a `(k + 2) × (k + 2)` minor vanishes when
`min (r 1) (c 1) ≤ max (r 0) (c 0)`. -/
theorem det_submatrix_typeDMatrix_eq_zero {k n : ℕ} (a : Fin n → ℝ)
    {r c : Fin (k + 2) → Fin n} (hr : StrictMono r) (hc : StrictMono c)
    (hinter : min (r 1) (c 1) ≤ max (r 0) (c 0)) :
    ((typeDMatrix a).submatrix r c).det = 0 := by
  have h01 : (0 : Fin (k + 2)) < 1 := by rw [Fin.lt_def]; simp
  rcases le_total (r 0) (c 0) with hrc | hcr
  · have hr1 : r 1 ≤ c 0 := by
      rw [max_eq_right hrc] at hinter
      exact (min_le_iff.mp hinter).resolve_right (not_le.mpr (hc h01))
    rw [det_submatrix_typeDMatrix_succ_succ_of_le a hr hc hrc]
    simp only [hr1, ↓reduceIte]
  · have hc1 : c 1 ≤ r 0 := by
      rw [max_eq_left hcr] at hinter
      exact (min_le_iff.mp hinter).resolve_left (not_le.mpr (hr h01))
    have htr : ((typeDMatrix a).submatrix r c)ᵀ = (typeDMatrix a).submatrix c r := by
      ext i j; simp [min_comm]
    rw [← Matrix.det_transpose, htr, det_submatrix_typeDMatrix_succ_succ_of_le a hc hr hcr]
    simp only [hc1, ↓reduceIte]

/-- General minor reduction for `typeDMatrix a`: when `max (r 0) (c 0) < min (r 1) (c 1)`, the
`(k + 2) × (k + 2)` minor factors as `a (min (r 0) (c 0))` times the shifted `(k + 1) × (k + 1)`
minor of `typeDMatrix (fun t ↦ a t - a (max (r 0) (c 0)))`. -/
theorem det_submatrix_typeDMatrix_succ_succ {k n : ℕ} (a : Fin n → ℝ)
    {r c : Fin (k + 2) → Fin n} (hr : StrictMono r) (hc : StrictMono c)
    (hsep : max (r 0) (c 0) < min (r 1) (c 1)) :
    ((typeDMatrix a).submatrix r c).det =
      a (min (r 0) (c 0)) *
        ((typeDMatrix (fun t ↦ a t - a (max (r 0) (c 0)))).submatrix
          (r ∘ Fin.succ) (c ∘ Fin.succ)).det := by
  rcases le_total (r 0) (c 0) with hrc | hcr
  · have hnot : ¬ r 1 ≤ c 0 :=
      not_le.mpr (lt_of_le_of_lt (le_max_right _ _) (hsep.trans_le (min_le_left _ _)))
    rw [det_submatrix_typeDMatrix_succ_succ_of_le a hr hc hrc]
    simp only [hnot, ↓reduceIte, min_eq_left hrc, max_eq_right hrc]
  · have hnot : ¬ c 1 ≤ r 0 :=
      not_le.mpr (lt_of_le_of_lt (le_max_left _ _) (hsep.trans_le (min_le_right _ _)))
    have htr1 : ((typeDMatrix a).submatrix r c)ᵀ = (typeDMatrix a).submatrix c r := by
      ext i j; simp [min_comm]
    have htr2 :
        ((typeDMatrix (fun t ↦ a t - a (r 0))).submatrix (c ∘ Fin.succ) (r ∘ Fin.succ))ᵀ =
          (typeDMatrix (fun t ↦ a t - a (r 0))).submatrix (r ∘ Fin.succ) (c ∘ Fin.succ) := by
      ext i j; simp [min_comm]
    rw [← Matrix.det_transpose, htr1, det_submatrix_typeDMatrix_succ_succ_of_le a hc hr hcr]
    simp only [hnot, ↓reduceIte, min_eq_right hcr, max_eq_left hcr]
    rw [← Matrix.det_transpose ((typeDMatrix (fun t ↦ a t - a (r 0))).submatrix
      (c ∘ Fin.succ) (r ∘ Fin.succ)), htr2]

/-- For strictly increasing `a`, every `(k + 1) × (k + 1)` minor of `typeDMatrix a` whose leading
entry `a (min (r 0) (c 0))` is nonnegative is itself nonnegative. -/
theorem det_submatrix_typeDMatrix_nonneg {k n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {r c : Fin (k + 1) → Fin n} (hr : StrictMono r) (hc : StrictMono c)
    (h0 : 0 ≤ a (min (r 0) (c 0))) :
    0 ≤ ((typeDMatrix a).submatrix r c).det := by
  induction k generalizing a with
  | zero => rw [Matrix.det_fin_one]; simpa using h0
  | succ k ih =>
    rcases le_or_gt (min (r 1) (c 1)) (max (r 0) (c 0)) with hinter | hsep
    · rw [det_submatrix_typeDMatrix_eq_zero a hr hc hinter]
    · rw [det_submatrix_typeDMatrix_succ_succ a hr hc hsep]
      exact mul_nonneg h0 (ih (fun _ _ hxy ↦ sub_lt_sub_right (ha hxy) _)
        (hr.comp Fin.strictMono_succ) (hc.comp Fin.strictMono_succ) (sub_nonneg.mpr (ha hsep).le))

/-- For strictly increasing `a`, every `(k + 1) × (k + 1)` minor of `typeDMatrix a` whose leading
entry `a (min (r 0) (c 0))` is nonpositive is itself nonpositive. -/
theorem det_submatrix_typeDMatrix_nonpos {k n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {r c : Fin (k + 1) → Fin n} (hr : StrictMono r) (hc : StrictMono c)
    (h0 : a (min (r 0) (c 0)) ≤ 0) :
    ((typeDMatrix a).submatrix r c).det ≤ 0 := by
  cases k with
  | zero => rw [Matrix.det_fin_one]; simpa using h0
  | succ k =>
    rcases le_or_gt (min (r 1) (c 1)) (max (r 0) (c 0)) with hinter | hsep
    · rw [det_submatrix_typeDMatrix_eq_zero a hr hc hinter]
    · rw [det_submatrix_typeDMatrix_succ_succ a hr hc hsep]
      exact mul_nonpos_of_nonpos_of_nonneg h0
        (det_submatrix_typeDMatrix_nonneg (fun _ _ hxy ↦ sub_lt_sub_right (ha hxy) _)
          (hr.comp Fin.strictMono_succ) (hc.comp Fin.strictMono_succ) (sub_nonneg.mpr (ha hsep).le))

/-- Full determinant formula for `typeDMatrix a`:
`det (typeDMatrix a) = a 0 * ∏ i : Fin n, (a i.succ - a i.castSucc)`. -/
theorem det_typeDMatrix {n : ℕ} (a : Fin (n + 1) → ℝ) :
    (typeDMatrix a).det = a 0 * ∏ i : Fin n, (a i.succ - a i.castSucc) := by
  induction n with
  | zero => rw [Matrix.det_fin_one]; simp
  | succ n ih =>
    have hid : (typeDMatrix a).submatrix id id = typeDMatrix a := by ext i j; rfl
    have hsep : max (0 : Fin (n + 2)) 0 < min (1 : Fin (n + 2)) 1 := by
      rw [max_self, min_self, Fin.lt_def]; simp
    have hred := det_submatrix_typeDMatrix_succ_succ a strictMono_id strictMono_id hsep
    rw [hid] at hred
    simp only [min_self, max_self, id_eq, Function.id_comp] at hred
    have hsub :
        (typeDMatrix (fun t ↦ a t - a 0)).submatrix Fin.succ Fin.succ =
          typeDMatrix (fun i : Fin (n + 1) ↦ a i.succ - a 0) := by
      ext i j
      simp only [Matrix.submatrix_apply, typeDMatrix_apply]
      rw [← Fin.strictMono_succ.monotone.map_min]
    rw [hred, hsub, ih, Fin.prod_univ_succ]
    congr 1
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show i.castSucc.succ = i.succ.castSucc from rfl]
    ring

/-- For strictly increasing `a` with `0 < a 0`, `0 < (typeDMatrix a).det`. -/
theorem det_typeDMatrix_pos {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a) (h0 : 0 < a 0) :
    0 < (typeDMatrix a).det := by
  rw [det_typeDMatrix]
  exact mul_pos h0 (Finset.prod_pos fun i _ ↦ sub_pos.mpr (ha (by rw [Fin.lt_def]; simp)))

/-- For strictly increasing `a` with `a 0 < 0`, `(typeDMatrix a).det < 0`. -/
theorem det_typeDMatrix_neg {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a) (h0 : a 0 < 0) :
    (typeDMatrix a).det < 0 := by
  rw [det_typeDMatrix]
  exact mul_neg_of_neg_of_pos h0
    (Finset.prod_pos fun i _ ↦ sub_pos.mpr (ha (by rw [Fin.lt_def]; simp)))

/-- Any principal minor of `M : Matrix (Fin m) (Fin m) ℝ` equals the determinant of a
strictly monotone symmetric submatrix of order `s.card`. -/
private theorem principalMinor_eq_det_orderEmb {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (s : Finset (Fin m)) :
    M.principalMinor s = (M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).det := by
  rw [Matrix.principalMinor_def]
  rw [← Matrix.det_submatrix_equiv_self (s.orderIsoOfFin rfl).toEquiv]
  rfl

/-- The inverse of a unit matrix is a unit. -/
private theorem isUnit_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_exists_inv.mpr ⟨A.det, by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A hdet, Matrix.det_one]⟩

end TypeDMinors

/-! ### 3. Theorems 2.2, 4.19, and 2.3 (Markham and G. A. Johnson) -/

section TypeDTheorems

/-- **Theorem 2.2** (`\cite[Theorem 2.3]{markham}`, `main.tex:194-196`): a type $D$ matrix with
`A 0 0 > 0` is an inverse $M$-matrix whose inverse is tridiagonal. -/
theorem isTypeDMatrix_isInverseMMatrix_and_isTridiagonal {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : IsTypeDMatrix A) (h0 : 0 < A 0 0) :
    IsInverseMMatrix A ∧ A⁻¹.IsTridiagonal := by
  obtain ⟨a, ha, rfl⟩ := isTypeDMatrix_iff.mp hD
  have ha0 : 0 < a 0 := by simpa using h0
  have hu : IsUnit (typeDMatrix a) := isUnit_typeDMatrix ha ha0.ne'
  have hdet : IsUnit (typeDMatrix a).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hnn : (typeDMatrix a).IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by
    rw [typeDMatrix_apply]; exact ha0.le.trans (ha.monotone (Fin.zero_le _))
  have hinv_M : (typeDMatrix a)⁻¹.IsNonsingularMMatrix := by
    rw [isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg]
    refine ⟨inv_typeDMatrix_isZMatrix ha ha0.ne', isUnit_inv_of_isUnit hu, ?_⟩
    rwa [Matrix.nonsing_inv_nonsing_inv _ hdet]
  exact ⟨isInverseMMatrix_iff.mpr ⟨hu, hnn, hinv_M.isMMatrix⟩,
    inv_typeDMatrix_isTridiagonal ha ha0.ne'⟩

/-- **Theorem 4.19** (`\label{totallynonpositive}`, `\cite[Theorem 2.3]{gjohn2}`,
`main.tex:888-890`): a type $D$ matrix with `a_n < 0` is totally nonpositive. -/
theorem isTypeDMatrix_isTotallyNonpositive {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : IsTypeDMatrix M)
    (hlast : M (Fin.last n) (Fin.last n) < 0) :
    IsTotallyNonpositive M := by
  obtain ⟨a, ha, rfl⟩ := isTypeDMatrix_iff.mp hD
  have halast : a (Fin.last n) < 0 := by simpa using hlast
  rw [isTotallyNonpositive_iff]
  intro k r c hk hr hc
  cases k with
  | zero => omega
  | succ k =>
    exact det_submatrix_typeDMatrix_nonpos ha hr hc
      ((ha.monotone (Fin.le_last _)).trans halast.le)

/-- **Theorem 2.3** (`\cite[Theorem 2.4]{gjohn2}`, `main.tex:200-202`): a type $D$ matrix with
`a_n < 0` is an inverse $N_0$-matrix whose inverse is tridiagonal. -/
theorem isTypeDMatrix_isInverseN0Matrix_and_isTridiagonal {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : IsTypeDMatrix A)
    (hlast : A (Fin.last n) (Fin.last n) < 0) :
    IsInverseN0Matrix A ∧ A⁻¹.IsTridiagonal := by
  have htnp : IsTotallyNonpositive A := isTypeDMatrix_isTotallyNonpositive hD hlast
  obtain ⟨a, ha, rfl⟩ := isTypeDMatrix_iff.mp hD
  have halast : a (Fin.last n) < 0 := by simpa using hlast
  have ha0 : a 0 < 0 := (ha.monotone (Fin.le_last 0)).trans_lt halast
  have hu : IsUnit (typeDMatrix a) := isUnit_typeDMatrix ha ha0.ne
  have hdet_neg : (typeDMatrix a).det < 0 := det_typeDMatrix_neg ha ha0
  have hinv_Z : (typeDMatrix a)⁻¹.IsZMatrix := inv_typeDMatrix_isZMatrix ha ha0.ne
  have hinv_det_neg : (typeDMatrix a)⁻¹.det < 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_lt_zero.mpr hdet_neg
  have hnonpos : ∀ i j, typeDMatrix a i j ≤ 0 := fun i j ↦ by
    rw [typeDMatrix_apply]; exact (ha.monotone (Fin.le_last _)).trans halast.le
  have hinv_N0 : IsN0Matrix (typeDMatrix a)⁻¹ := by
    rw [isN0Matrix_iff]
    refine ⟨hinv_Z, hinv_det_neg, fun s hs ↦ ?_⟩
    refine isMMatrix_of_isZMatrix_of_principalMinor_nonneg (principalSubmatrix_isZMatrix hinv_Z s)
      fun u ↦ ?_
    rw [principalMinor_principalSubmatrix]
    set t : Finset (Fin (n + 1)) := u.map ⟨Subtype.val, Subtype.val_injective⟩
    have ht_ne : t ≠ Finset.univ := fun h ↦ hs <| Finset.eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (h.symm ▸ Finset.mem_univ x); exact y.2
    have htc_pos : 1 ≤ tᶜ.card := Finset.one_le_card.mpr <|
      Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
        ht_ne (by rw [← compl_compl t, hemp, Finset.compl_empty])
    rw [principalMinor_inv_eq hu t, principalMinor_eq_det_orderEmb]
    have hminor_np :
        ((typeDMatrix a).submatrix (tᶜ.orderEmbOfFin rfl) (tᶜ.orderEmbOfFin rfl)).det ≤ 0 :=
      (isTotallyNonpositive_iff.mp htnp) tᶜ.card (tᶜ.orderEmbOfFin rfl) (tᶜ.orderEmbOfFin rfl)
        htc_pos (tᶜ.orderEmbOfFin rfl).strictMono (tᶜ.orderEmbOfFin rfl).strictMono
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hdet_neg.le) hminor_np
  exact ⟨isInverseN0Matrix_iff.mpr ⟨hu, hnonpos, hinv_N0⟩,
    inv_typeDMatrix_isTridiagonal ha ha0.ne⟩

end TypeDTheorems

/-! ### 4. Inverse $F_0$-matrix characterization and Section 4.4 results -/

section InverseF0Section

/-- Adjugate cofactor formula on `Fin (n + 1)`:
`A.adjugate i j = (-1)^(i + j) * det (deleteRowCol A j i)`. -/
theorem adjugate_apply_eq_neg_one_pow_mul_det_deleteRowCol {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    A.adjugate i j = (-1 : ℝ) ^ (i.1 + j.1) * (deleteRowCol A j i).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ j, Finset.sum_eq_single i]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one, add_comm j.1 i.1]
    congr 1; rw [deleteRowCol_def]; congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, Fin.succAbove_ne j r, ↓reduceIte]
  · intro c _ hci; simp [Matrix.updateRow_self, Pi.single_eq_of_ne hci]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entrywise inverse formula on `Fin (n + 1)` via `deleteRowCol`:
`A⁻¹ i j = A.det⁻¹ * ((-1)^(i + j) * det (deleteRowCol A j i))`. -/
theorem inv_apply_eq_det_inv_mul_det_deleteRowCol {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    A⁻¹ i j = A.det⁻¹ * ((-1 : ℝ) ^ (i.1 + j.1) * (deleteRowCol A j i).det) := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    adjugate_apply_eq_neg_one_pow_mul_det_deleteRowCol]

/-- **Theorem 4.18** (`\label{charinvf0}`, `main.tex:870-873`): let `M` be an `(n + 1) × (n + 1)`
real matrix (`n ≥ 2`) with at least one positive diagonal entry and all minors of order at least
two nonpositive. Then `M` is an inverse $F_0$-matrix if and only if `M.det < 0` and
`det (deleteRowCol M i j) = 0` for all `i ≠ j` with `i + j` even. -/
theorem isInverseF0Matrix_iff_det_neg_and_deleteRowCol_det_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hpos : ∃ i, 0 < M i i)
    (hmin : HasNonposMinorsOfOrderAtLeastTwo M) :
    IsInverseF0Matrix M ↔
      M.det < 0 ∧
        ∀ i j : Fin (n + 1), i ≠ j → Even (i.1 + j.1) → (deleteRowCol M i j).det = 0 := by
  rw [isInverseF0Matrix_iff]
  constructor
  · rintro ⟨hu, hF0⟩
    have hinv_det_neg : M⁻¹.det < 0 :=
      (hF0.det_neg_and_inv_isZMatrix_and_exists_diag_pos (isUnit_inv_of_isUnit hu)).1
    have hMdet_neg : M.det < 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hinv_det_neg
      exact inv_lt_zero.mp hinv_det_neg
    refine ⟨hMdet_neg, fun i j hij heven ↦ ?_⟩
    have hle : M⁻¹ j i ≤ 0 := (Matrix.isZMatrix_iff.mp (isF0Matrix_iff.mp hF0).2.1) hij.symm
    have hji_eq : M⁻¹ j i = M.det⁻¹ * (deleteRowCol M i j).det := by
      rw [inv_apply_eq_det_inv_mul_det_deleteRowCol,
        (show Even (j.1 + i.1) by rwa [add_comm]).neg_one_pow, one_mul]
    have hminor_np : (deleteRowCol M i j).det ≤ 0 := by
      rw [deleteRowCol_def]
      exact (hasNonposMinorsOfOrderAtLeastTwo_iff.mp hmin) n i.succAbove j.succAbove hn
        (Fin.strictMono_succAbove i) (Fin.strictMono_succAbove j)
    have hge : 0 ≤ M⁻¹ j i := by
      rw [hji_eq]; exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hMdet_neg.le) hminor_np
    have h0 : M.det⁻¹ * (deleteRowCol M i j).det = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hMdet_neg.ne)
  · rintro ⟨hMdet_neg, hzero⟩
    have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet_neg.ne
    have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet
    have hZ : M⁻¹.IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
      rw [inv_apply_eq_det_inv_mul_det_deleteRowCol]
      rcases Nat.even_or_odd (i.1 + j.1) with hev | hodd
      · rw [hzero j i hij.symm (by rwa [add_comm]), mul_zero, mul_zero]
      · rw [hodd.neg_one_pow]
        have hminor_np : (deleteRowCol M j i).det ≤ 0 := by
          rw [deleteRowCol_def]
          exact (hasNonposMinorsOfOrderAtLeastTwo_iff.mp hmin) n j.succAbove i.succAbove hn
            (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove i)
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hMdet_neg.le) (by linarith)
    refine ⟨hu, ?_⟩
    rw [isF0Matrix_iff_det_neg_and_inv_principalMinors (by simp; omega) hZ
      (isUnit_inv_of_isUnit hu)]
    refine ⟨?_, fun s hs ↦ ?_, ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_lt_zero.mpr hMdet_neg
    · rw [Matrix.nonsing_inv_nonsing_inv M hdet, principalMinor_eq_det_orderEmb]
      exact (hasNonposMinorsOfOrderAtLeastTwo_iff.mp hmin) s.card
        (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl) hs
        (s.orderEmbOfFin rfl).strictMono (s.orderEmbOfFin rfl).strictMono
    · rwa [Matrix.nonsing_inv_nonsing_inv M hdet]

/-- **Theorem 4.20** (`\label{dn+1}`, `main.tex:892-896`, sequence form): for `n ≥ 1` and strictly
increasing `a : Fin (n + 1) → ℝ` with `a_{n-1} < 0 < a_n`, all minors of `typeDMatrix a` of order
at least two are nonpositive and `(typeDMatrix a).det < 0`. -/
theorem typeDMatrix_hasNonposMinorsOfOrderAtLeastTwo_and_det_neg {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (n + 1) → ℝ} (ha : StrictMono a) (hn_neg : a ⟨n - 1, by omega⟩ < 0)
    (hlast_pos : 0 < a (Fin.last n)) :
    HasNonposMinorsOfOrderAtLeastTwo (typeDMatrix a) ∧ (typeDMatrix a).det < 0 := by
  have ha0 : a 0 < 0 := (ha.monotone (Fin.zero_le _)).trans_lt hn_neg
  refine ⟨?_, ?_⟩
  · rw [hasNonposMinorsOfOrderAtLeastTwo_iff]
    intro k r c hk hr hc
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k =>
        have hr0_lt : (r 0).1 < (r 1).1 := hr (by rw [Fin.lt_def]; simp)
        have hr0_le : r 0 ≤ ⟨n - 1, by omega⟩ := by
          rw [Fin.le_def]; dsimp; have := (r 1).2; omega
        exact det_submatrix_typeDMatrix_nonpos ha hr hc
          ((ha.monotone ((min_le_left _ _).trans hr0_le)).trans hn_neg.le)
  · rw [det_typeDMatrix]
    refine mul_neg_of_neg_of_pos ha0 (Finset.prod_pos fun i _ ↦ ?_)
    by_cases hi : i.1 = n - 1
    · rw [show i.castSucc = ⟨n - 1, by omega⟩ from Fin.ext (by simp [hi]),
        show i.succ = Fin.last n from Fin.ext (by simp [hi]; omega)]
      exact sub_pos.mpr (hn_neg.trans hlast_pos)
    · exact sub_pos.mpr (ha (by rw [Fin.lt_def]; simp))

/-- **Theorem 4.20** (`\label{dn+1}`, `main.tex:892-896`, matrix form): for `n ≥ 1`, if `M` is a
type $D$ matrix of order `n + 1` with `M (n - 1) (n - 1) < 0 < M n n`, then all minors of `M` of
order at least two are nonpositive and `M.det < 0`. -/
theorem isTypeDMatrix_hasNonposMinorsOfOrderAtLeastTwo_and_det_neg {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : IsTypeDMatrix M)
    (hn_neg : M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ < 0)
    (hlast_pos : 0 < M (Fin.last n) (Fin.last n)) :
    HasNonposMinorsOfOrderAtLeastTwo M ∧ M.det < 0 := by
  obtain ⟨a, ha, rfl⟩ := isTypeDMatrix_iff.mp hD
  exact typeDMatrix_hasNonposMinorsOfOrderAtLeastTwo_and_det_neg hn ha
    (by simpa using hn_neg) (by simpa using hlast_pos)

/-- **Theorem 4.21** (`\label{d_n+1f0}`, `main.tex:927-929`): for `n ≥ 2`, a type $D$ matrix `M`
of order `n + 1` with `a_{n-1} < 0 < a_n` is an inverse $F_0$-matrix with tridiagonal inverse. -/
theorem isTypeDMatrix_isInverseF0Matrix_and_isTridiagonal {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : IsTypeDMatrix M)
    (hn_neg : M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ < 0)
    (hlast_pos : 0 < M (Fin.last n) (Fin.last n)) :
    IsInverseF0Matrix M ∧ M⁻¹.IsTridiagonal := by
  obtain ⟨hmin, hdet_neg⟩ :=
    isTypeDMatrix_hasNonposMinorsOfOrderAtLeastTwo_and_det_neg (by omega) hD hn_neg hlast_pos
  obtain ⟨a, ha, rfl⟩ := isTypeDMatrix_iff.mp hD
  have ha0 : a 0 < 0 := (ha.monotone (Fin.zero_le _)).trans_lt (by simpa using hn_neg)
  have htrid : (typeDMatrix a)⁻¹.IsTridiagonal := inv_typeDMatrix_isTridiagonal ha ha0.ne
  refine ⟨?_, htrid⟩
  rw [isInverseF0Matrix_iff_det_neg_and_deleteRowCol_det_eq_zero hn ⟨Fin.last n, hlast_pos⟩ hmin]
  refine ⟨hdet_neg, fun i j hij heven ↦ ?_⟩
  have hfar : j.1 + 1 < i.1 ∨ i.1 + 1 < j.1 := by
    obtain ⟨m, hm⟩ := heven; have := Fin.val_ne_of_ne hij; omega
  have hinv0 : (typeDMatrix a)⁻¹ j i = 0 := htrid j i hfar
  rw [inv_apply_eq_det_inv_mul_det_deleteRowCol,
    (show Even (j.1 + i.1) by rwa [add_comm]).neg_one_pow, one_mul] at hinv0
  exact (mul_eq_zero.mp hinv0).resolve_left (inv_ne_zero hdet_neg.ne)

/-- **Theorem 4.21** (`\label{d_n+1f0}`, `main.tex:927-929`, inverse form): `M⁻¹` is a tridiagonal
$F_0$-matrix. -/
theorem isTypeDMatrix_inv_isF0Matrix_and_isTridiagonal {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : IsTypeDMatrix M)
    (hn_neg : M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ < 0)
    (hlast_pos : 0 < M (Fin.last n) (Fin.last n)) :
    IsF0Matrix M⁻¹ ∧ M⁻¹.IsTridiagonal := by
  have h := isTypeDMatrix_isInverseF0Matrix_and_isTridiagonal hn hD hn_neg hlast_pos
  exact ⟨(isInverseF0Matrix_iff.mp h.1).2, h.2⟩

end InverseF0Section

/-! ### 5. Example 4.22 (`main.tex:936-960`) -/

section Example422

/-- The $4 \times 4$ type $D$ matrix in **Example 4.22** (`main.tex:938-944`), generated by
`a = (-3, -2, -1, 1)`. -/
def example4_22Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  typeDMatrix ![-3, -2, -1, 1]

/-- Definitional expansion of `example4_22Matrix`. -/
theorem example4_22Matrix_def :
    example4_22Matrix = typeDMatrix ![-3, -2, -1, 1] := by
  rfl

/-- `example4_22Matrix` is a type $D$ matrix (`main.tex:944`). -/
theorem example4_22Matrix_isTypeD : IsTypeDMatrix example4_22Matrix := by
  rw [isTypeDMatrix_iff]
  refine ⟨![-3, -2, -1, 1], ?_, example4_22Matrix_def⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> norm_num

/-- Explicit tridiagonal inverse of `example4_22Matrix` (`main.tex:945-950`). -/
theorem example4_22Matrix_inv :
    example4_22Matrix⁻¹ =
      ![![2 / 3, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 3 / 2, -1 / 2],
        ![0, 0, -1 / 2, 1 / 2]] := by
  have ha : StrictMono (![-3, -2, -1, 1] : Fin 4 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> norm_num
  rw [example4_22Matrix_def, inv_typeDMatrix_eq_typeDInv ha (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [typeDInv_apply]

/-- **Example 4.22** (`main.tex:944-959`): `example4_22Matrix` is an inverse $F_0$-matrix with
tridiagonal inverse `example4_22Matrix⁻¹` (hence `example4_22Matrix⁻¹` is a tridiagonal
$F_0$-matrix). -/
theorem example4_22Matrix_isInverseF0_and_isTridiagonal :
    IsInverseF0Matrix example4_22Matrix ∧ example4_22Matrix⁻¹.IsTridiagonal := by
  refine isTypeDMatrix_isInverseF0Matrix_and_isTridiagonal (n := 3) (by decide)
    example4_22Matrix_isTypeD ?_ ?_
  · norm_num [example4_22Matrix_def]
  · norm_num [example4_22Matrix_def]

/-- **Example 4.22** (`main.tex:954-958`): the leading $3 \times 3$ principal submatrix of
`example4_22Matrix⁻¹` is an $N_0$-matrix. -/
theorem example4_22Matrix_inv_leading3_isN0Matrix :
    IsN0Matrix (example4_22Matrix⁻¹.submatrix (Fin.castSucc : Fin 3 → Fin 4) Fin.castSucc) := by
  set A : Matrix (Fin 3) (Fin 3) ℝ :=
    example4_22Matrix⁻¹.submatrix (Fin.castSucc : Fin 3 → Fin 4) Fin.castSucc
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := ![![2 / 3, -1, 0], ![-1, 2, -1], ![0, -1, 3 / 2]]
  have hA_eq : A = A₀ := by
    ext i j
    change example4_22Matrix⁻¹ i.castSucc j.castSucc = A₀ i j
    rw [example4_22Matrix_inv]
    fin_cases i <;> fin_cases j <;> norm_num [A₀]
  have hZ : A.IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    rw [hA_eq]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A₀]
  have hdet : A.det < 0 := by rw [hA_eq, Matrix.det_fin_three A₀]; norm_num [A₀]
  rw [isN0Matrix_iff]
  refine ⟨hZ, hdet, fun s hs ↦ ?_⟩
  refine isMMatrix_of_isZMatrix_of_principalMinor_nonneg (principalSubmatrix_isZMatrix hZ s)
    fun u ↦ ?_
  rw [principalMinor_principalSubmatrix]
  set t : Finset (Fin 3) := u.map ⟨Subtype.val, Subtype.val_injective⟩
  have ht_ne : t ≠ Finset.univ := fun h ↦ hs <| Finset.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (h.symm ▸ Finset.mem_univ x); exact y.2
  have hlt : t.card < 3 := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ht_ne)
  have h012 : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
  rcases h012 with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Matrix.principalMinor_empty]; exact zero_le_one
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
    rw [hk, principalMinor_singleton, hA_eq]; fin_cases k <;> norm_num [A₀]
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (show tᶜ.card = 1 by rw [Finset.card_compl]; simp [h2])
    have ht_eq : t = {k}ᶜ := by rw [← compl_compl t, hk]
    let e : Fin 2 ≃ ({k}ᶜ : Finset (Fin 3)) :=
      Equiv.ofBijective
        (fun p ↦ ⟨k.succAbove p, Finset.mem_compl.mpr
          (Finset.notMem_singleton.mpr (Fin.succAbove_ne k p))⟩)
        ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨x, hx⟩ ↦ by
           obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq
             (Finset.notMem_singleton.mp (Finset.mem_compl.mp hx))
           exact ⟨p, Subtype.ext hp⟩⟩
    have hsub : (A.submatrix (Subtype.val : ({k}ᶜ : Finset (Fin 3)) → Fin 3) Subtype.val).submatrix
        e e = A.submatrix k.succAbove k.succAbove := by ext p q; rfl
    rw [ht_eq, Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e, hsub,
      Matrix.det_fin_two, hA_eq]
    fin_cases k <;> simp only [Matrix.submatrix_apply, Fin.succAbove] <;> norm_num [A₀]

end Example422

end Papers.arxiv_2305_05547
