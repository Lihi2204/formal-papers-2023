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
public import Papers.arxiv_2305_05547.GroupInverses
public import Papers.arxiv_2305_05547.SurveyBasic
public import Papers.arxiv_2305_05547.SurveyClasses

/-!
# Moore–Penrose Inverses of Singular $F_0$-Matrices (`arXiv:2305.05547`, Section 4.1)

This module formalizes the Moore–Penrose inverse and monotonicity results of Section 4.1
(`main.tex:455-700`) of Samir Mondal and K. C. Sivakumar, *"A short survey of $Z$-matrices and
new results on the subclass of $F_0$-matrices"* (`arXiv:2305.05547v1`), including:

- Example 4.4 (`\label{mpcounter}`, `main.tex:455-474`): a $4 \times 4$ singular $F_0$-matrix
  whose Moore–Penrose inverse is not a $Z$-matrix;
- Row-monotonicity characterization via the Moore–Penrose inverse and Example 4.5
  (`main.tex:480-486`);
- Theorem 4.6 (`main.tex:490-508`) and Example 4.7 (`main.tex:512-514`): sign propagation for
  vectors with zero last coordinate;
- Theorem 4.8 (`\label{3x3mpinv_red}`, `main.tex:518-580`): every singular reducible $3 \times 3$
  $F_0$-matrix has a $Z$-matrix Moore–Penrose inverse;
- Theorem 4.9 (`\label{3x3mpinv_irred}`, `main.tex:583-670`), the combined corollary for all
  singular $3 \times 3$ $F_0$-matrices, and Examples 4.10–4.11 (`main.tex:674-700`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2305_05547

/-! ### 1. Examples 4.4–4.5, Row-Monotonicity, Theorem 4.6, and Example 4.7 -/

section ExamplesAndRowMonotonicity

/-- Example 4.4 (`\label{mpcounter}`, `main.tex:455-474`): a $4 \times 4$ singular $F_0$-matrix
whose Moore–Penrose inverse is not a $Z$-matrix. -/
def example4_4Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![2, -4, -1, -1], ![-2, 4, -1, -4], ![-2, -2, 1, -6], ![0, 0, 0, 0]]

/-- Definitional expansion of `example4_4Matrix`. -/
theorem example4_4Matrix_def :
    example4_4Matrix =
      ![![(2 : ℝ), -4, -1, -1], ![-2, 4, -1, -4], ![-2, -2, 1, -6], ![0, 0, 0, 0]] := by
  rfl

private lemma isMMatrix_principalSubmatrix_le_two_example4_4 (s : Finset (Fin 4))
    (hs : s.card ≤ 2) : (principalSubmatrix example4_4Matrix s).IsMMatrix := by
  by_cases h1 : s.card ≤ 1
  · refine isMMatrix_of_card_le_one (by simpa [Fintype.card_coe] using h1) fun i ↦ ?_
    rw [principalSubmatrix_apply]
    rcases i with ⟨idx, _⟩
    fin_cases idx <;> norm_num [example4_4Matrix_def]
  · have h2 : Fintype.card s = 2 := by
      rw [Fintype.card_coe]; omega
    let e : Fin 2 ≃ s := (Fintype.equivFinOfCardEq h2).symm
    rw [← Matrix.isMMatrix_submatrix_equiv_iff e]
    set B := (principalSubmatrix example4_4Matrix s).submatrix e e
    have hZ : B.IsZMatrix := by
      rw [Matrix.isZMatrix_iff]
      intro i j hij
      have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
      have hB : B i j = example4_4Matrix (e i).1 (e j).1 := by
        simp [B, principalSubmatrix_apply]
      rw [hB]
      generalize (e i).1 = a at hne ⊢
      generalize (e j).1 = b at hne ⊢
      fin_cases a <;> fin_cases b <;> simp_all [example4_4Matrix_def]
    have h00 : 0 ≤ B 0 0 := by
      have hB : B 0 0 = example4_4Matrix (e 0).1 (e 0).1 := by
        simp [B, principalSubmatrix_apply]
      rw [hB]
      generalize (e 0).1 = a
      fin_cases a <;> norm_num [example4_4Matrix_def]
    have h11 : 0 ≤ B 1 1 := by
      have hB : B 1 1 = example4_4Matrix (e 1).1 (e 1).1 := by
        simp [B, principalSubmatrix_apply]
      rw [hB]
      generalize (e 1).1 = b
      fin_cases b <;> norm_num [example4_4Matrix_def]
    have hdet : 0 ≤ B.det := by
      rw [Matrix.det_fin_two]
      have hne : (e 0).1 ≠ (e 1).1 := fun h ↦ by
        have := e.injective (Subtype.ext h)
        exact absurd this (by decide)
      simp only [B, Matrix.submatrix_apply, principalSubmatrix_apply]
      generalize (e 0).1 = a at hne ⊢
      generalize (e 1).1 = b at hne ⊢
      fin_cases a <;> fin_cases b <;> simp_all [example4_4Matrix_def] <;> norm_num
    exact isMMatrix_fin_two_of_nonneg hZ h00 h11 hdet

/-- `example4_4Matrix` is an $F_0$-matrix (`main.tex:467`). -/
theorem isF0Matrix_example4_4Matrix : IsF0Matrix example4_4Matrix := by
  have hZ : example4_4Matrix.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [example4_4Matrix_def]
  rw [isF0Matrix_iff]
  refine ⟨by simp, hZ, fun s hs ↦
      isMMatrix_principalSubmatrix_le_two_example4_4 s (by simpa using hs),
    ⟨{0, 1, 2}, by decide, ?_⟩⟩
  rw [isN0Matrix_iff]
  refine ⟨principalSubmatrix_isZMatrix hZ {0, 1, 2}, ?_, ?_⟩
  · let e : Fin 3 ≃ ({0, 1, 2} : Finset (Fin 4)) :=
      { toFun := fun i ↦ if i = 0 then ⟨0, by decide⟩
          else if i = 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        invFun := fun x ↦ if x.1 = 0 then 0 else if x.1 = 1 then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          fin_cases x
          · rfl
          · rfl
          · rfl
          · exact absurd hx (by decide) }
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, principalSubmatrix_apply, e, Equiv.coe_fn_mk]
    norm_num [example4_4Matrix_def]
  · intro t ht
    have hs'card : (t.map ⟨Subtype.val, Subtype.val_injective⟩).card ≤ 2 := by
      rw [Finset.card_map]
      have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ht)
      have hc3 : (Finset.univ : Finset ({0, 1, 2} : Finset (Fin 4))).card = 3 := by decide
      omega
    exact isMMatrix_principalSubmatrix_principalSubmatrix
      (isMMatrix_principalSubmatrix_le_two_example4_4 _ hs'card)

/-- `example4_4Matrix` is singular (`main.tex:461`). -/
theorem det_example4_4Matrix : example4_4Matrix.det = 0 := by
  exact Matrix.det_eq_zero_of_row_eq_zero (3 : Fin 4) fun j ↦ by
    fin_cases j <;> simp [example4_4Matrix_def]

/-- Exact Moore–Penrose inverse of `example4_4Matrix` (`main.tex:467-473`).
Note: `main.tex:470` prints `(1/2609) * 257` and `(1/2609) * (-220)` in row 2, columns 2–3,
whereas the exact entries are `679 / 5218` and `-459 / 5218` (see
`pinv_example4_4Matrix_ne_printed`). The conclusion that `example4_4Matrix.pinv` has positive
`(0, 1)` entry `245 / 2609` and is not a $Z$-matrix remains valid. -/
theorem pinv_example4_4Matrix :
    example4_4Matrix.pinv =
      (1 / 5218 : ℝ) • ![![1076, 490, -654, 0], ![-298, 679, -459, 0],
        ![-1384, -1154, 880, 0], ![-490, -582, -352, 0]] := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := example4_4Matrix
  let G₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1076, 490, -654, 0], ![-298, 679, -459, 0],
      ![-1384, -1154, 880, 0], ![-490, -582, -352, 0]]
  let G : Matrix (Fin 4) (Fin 4) ℝ := (1 / 5218 : ℝ) • G₀
  change M.pinv = G
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [G, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [M, G₀, example4_4Matrix_def]
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [G, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [M, G₀, example4_4Matrix_def]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [star_trivial, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [G, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [M, G₀, example4_4Matrix_def]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [star_trivial, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [G, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [M, G₀, example4_4Matrix_def]

/-- Disproof of the printed matrix for $M^\dagger$ in Example 4.4 (`main.tex:467-473`):
its `(1, 1)` entry is `257 / 2609`, whereas the true `(1, 1)` entry of `example4_4Matrix.pinv`
is `679 / 5218`. -/
theorem pinv_example4_4Matrix_ne_printed :
    example4_4Matrix.pinv ≠
      (1 / 2609 : ℝ) • ![![538, 245, -327, 0], ![-149, 257, -220, 0],
        ![-692, -577, 440, 0], ![-245, -291, -176, 0]] := by
  intro h
  have h11 := congrFun (congrFun (pinv_example4_4Matrix.symm.trans h) 1) 1
  change (1 / 5218 : ℝ) * 679 = (1 / 2609 : ℝ) * 257 at h11
  norm_num at h11

/-- The Moore–Penrose inverse of `example4_4Matrix` has positive `(0, 1)` entry `245 / 2609` and
is therefore not a $Z$-matrix (`main.tex:473`). -/
theorem not_isZMatrix_pinv_example4_4Matrix :
    0 < example4_4Matrix.pinv 0 1 ∧ ¬ example4_4Matrix.pinv.IsZMatrix := by
  have hpos : 0 < example4_4Matrix.pinv 0 1 := by
    rw [pinv_example4_4Matrix]
    change 0 < (1 / 5218 : ℝ) * 490
    norm_num
  refine ⟨hpos, fun hZ ↦ ?_⟩
  have hle : example4_4Matrix.pinv 0 1 ≤ 0 := (Matrix.isZMatrix_iff.mp hZ) (by decide)
  linarith

/-- Characterization of row-monotonicity via the Moore–Penrose inverse (`main.tex:480-482`):
`G` is row-monotone if and only if `G.pinv *ᵥ y ≥ 0` for all `y ∈ range G.mulVec` with `y ≥ 0`. -/
theorem isRowMonotone_iff_pinv_nonneg_on_range {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) :
    IsRowMonotone G ↔
      ∀ y : ι → ℝ, y ∈ Set.range G.mulVec → (∀ i, 0 ≤ y i) → ∀ i, 0 ≤ (G.pinv *ᵥ y) i := by
  have hpinv_mul_tr : G.pinv * G * Gᵀ = Gᵀ := by
    have h1 : (G.pinv * G)ᵀ = G.pinv * G := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isHermitian_pinv_mul G).eq
    calc G.pinv * G * Gᵀ = (G.pinv * G)ᵀ * Gᵀ := by rw [h1]
      _ = (G * (G.pinv * G))ᵀ := (Matrix.transpose_mul G (G.pinv * G)).symm
      _ = Gᵀ := by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hpinv_range : ∀ y : ι → ℝ, G.pinv *ᵥ y ∈ Set.range Gᵀ.mulVec := by
    intro y
    have h1 : (G.pinv * G)ᵀ = G.pinv * G := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isHermitian_pinv_mul G).eq
    refine ⟨(G.pinvᵀ * G.pinv) *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.transpose_mul, h1,
      Matrix.pinv_mul_self_mul_pinv]
  rw [isRowMonotone_iff]
  constructor
  · intro hrm y hy hy0
    rcases hy with ⟨w, rfl⟩
    have hGpinv : G *ᵥ (G.pinv *ᵥ (G *ᵥ w)) = G *ᵥ w := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
    have hy0' : ∀ i, 0 ≤ (G *ᵥ (G.pinv *ᵥ (G *ᵥ w))) i := by
      rw [hGpinv]
      exact hy0
    exact hrm (G.pinv *ᵥ (G *ᵥ w)) (hpinv_range _) hy0'
  · intro h x hx hGx
    rcases hx with ⟨z, rfl⟩
    have hfix : G.pinv *ᵥ (G *ᵥ (Gᵀ *ᵥ z)) = Gᵀ *ᵥ z := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpinv_mul_tr]
    have hres := h (G *ᵥ (Gᵀ *ᵥ z)) ⟨Gᵀ *ᵥ z, rfl⟩ hGx
    rwa [hfix] at hres

/-- If `G.pinv` is entrywise nonnegative, then `G` is row-monotone (`main.tex:482`). -/
theorem isRowMonotone_of_pinv_nonneg {ι : Type*} [Fintype ι] {G : Matrix ι ι ℝ}
    (hG : ∀ i j, 0 ≤ G.pinv i j) : IsRowMonotone G := by
  rw [isRowMonotone_iff_pinv_nonneg_on_range]
  intro y _ hy0 i
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG i j) (hy0 j)

/-- Example 4.5 (`main.tex:484-486`): for `M = example4_4Matrix`, the vector
`u = ![6, 3, -6, 7]` lies in `range (-M)ᵀ.mulVec` and satisfies `(-M) *ᵥ u = ![1, 22, 66, 0] ≥ 0`,
yet `u 2 = -6 < 0`, so `-M` is not row-monotone. -/
theorem not_isRowMonotone_neg_example4_4Matrix :
    let u : Fin 4 → ℝ := ![6, 3, -6, 7]
    example4_4Matrix *ᵥ ![37, 14, 30, -12] = 0 ∧
      u ∈ Set.range (-example4_4Matrix)ᵀ.mulVec ∧
      (-example4_4Matrix) *ᵥ u = ![1, 22, 66, 0] ∧
      ¬ IsRowMonotone (-example4_4Matrix) := by
  intro u
  have hker : example4_4Matrix *ᵥ ![37, 14, 30, -12] = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> norm_num [example4_4Matrix_def]
  have hmem : u ∈ Set.range (-example4_4Matrix)ᵀ.mulVec := by
    refine ⟨![-2, -3 / 2, 5 / 2, 0], ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply,
      Matrix.neg_apply]
    fin_cases i <;> norm_num [u, example4_4Matrix_def]
  have hMu : (-example4_4Matrix) *ᵥ u = ![1, 22, 66, 0] := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.neg_apply]
    fin_cases i <;> norm_num [u, example4_4Matrix_def]
  refine ⟨hker, hmem, hMu, fun hrm ↦ ?_⟩
  have hnonneg : ∀ i : Fin 4, 0 ≤ ((-example4_4Matrix) *ᵥ u) i := by
    rw [hMu]
    intro i
    fin_cases i <;> norm_num
  have hu2 : 0 ≤ u 2 := (isRowMonotone_iff.mp hrm) u hmem hnonneg 2
  norm_num [u] at hu2

/-- Theorem 4.6 (`main.tex:490-508`): for `M = borderedMatrix A b c 0` with `IsUnit A` and
`A⁻¹ ≤ 0`, any vector `x` with `M *ᵥ x ≤ 0` and `x (Sum.inr ()) = 0` satisfies `x ≥ 0`. -/
theorem nonneg_of_borderedMatrix_mulVec_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAu : IsUnit A) (hAinv : ∀ i j, A⁻¹ i j ≤ 0)
    (b c : ι → ℝ) {x : ι ⊕ Unit → ℝ}
    (hMx : ∀ k, (borderedMatrix A b c 0 *ᵥ x) k ≤ 0) (hxlast : x (Sum.inr ()) = 0) :
    ∀ k, 0 ≤ x k := by
  let w : ι → ℝ := fun i ↦ x (Sum.inl i)
  have hAw : ∀ i, (A *ᵥ w) i ≤ 0 := fun i ↦ by
    have hi := hMx (Sum.inl i)
    have heq : (borderedMatrix A b c 0 *ᵥ x) (Sum.inl i) = (A *ᵥ w) i := by
      simp [w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hxlast]
    rwa [heq] at hi
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hAu
  have hw_eq : w = A⁻¹ *ᵥ (A *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetA, Matrix.one_mulVec]
  intro k
  rcases k with i | ⟨⟩
  · change 0 ≤ w i
    rw [hw_eq, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hAinv i j) (hAw j)
  · rw [hxlast]

/-- Example 4.7 (`main.tex:512-514`): for `M = example4_4Matrix`, if `M *ᵥ x ≤ 0` and `x 3 = 0`,
then `x ≥ 0`. -/
theorem example4_7_nonneg_of_mulVec_nonpos {x : Fin 4 → ℝ}
    (hMx : ∀ i, (example4_4Matrix *ᵥ x) i ≤ 0) (hx3 : x 3 = 0) :
    ∀ i, 0 ≤ x i := by
  have hrow : ∀ i : Fin 4,
      example4_4Matrix i 0 * x 0 + example4_4Matrix i 1 * x 1 + example4_4Matrix i 2 * x 2 ≤ 0 := by
    intro i
    have hi := hMx i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hx3, mul_zero, add_zero] at hi
    exact hi
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  norm_num [example4_4Matrix_def] at h0 h1 h2
  intro i
  fin_cases i
  · change 0 ≤ x 0; linarith
  · change 0 ≤ x 1; linarith
  · change 0 ≤ x 2; linarith
  · change 0 ≤ x 3; linarith

end ExamplesAndRowMonotonicity

/-! ### 2. Theorem 4.8 (`\label{3x3mpinv_red}`, `main.tex:518-580`) -/

section Theorem4_8

/-- Greville's Moore–Penrose formula for a row-zero bordered matrix `borderedMatrix A b 0 0`
(`main.tex:526-532`). -/
theorem pinv_borderedMatrix_zero_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAu : IsUnit A) (b : ι → ℝ) :
    let g : ι → ℝ := A⁻¹ *ᵥ b
    let s : ℝ := 1 + g ⬝ᵥ g
    (borderedMatrix A b 0 0).pinv =
      s⁻¹ • borderedMatrix (s • A⁻¹ - Matrix.vecMulVec g (A⁻¹ᵀ *ᵥ g)) 0 (A⁻¹ᵀ *ᵥ g) 0 := by
  intro g s
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hAu
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetA
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hdetA
  have hgg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g i)
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := hs_pos.ne'
  set M := borderedMatrix A b 0 0
  set h : ι → ℝ := A⁻¹ᵀ *ᵥ g
  set X : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
    s⁻¹ • borderedMatrix (s • A⁻¹ - Matrix.vecMulVec g h) 0 h 0
  have hAg : A *ᵥ g = b := by
    dsimp only [g]
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have hhb : h ⬝ᵥ b = g ⬝ᵥ g := by
    dsimp only [h, g]
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have hhA : h ᵥ* A = g := by
    dsimp only [h]
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      hA'A, Matrix.transpose_one, Matrix.one_mulVec]
  have hMX : M * X = borderedMatrix 1 0 0 0 := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [M, X, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
        Fintype.sum_unique, borderedMatrix_inl_inl, borderedMatrix_inl_inr, borderedMatrix_inr_inl,
        Matrix.sub_apply, Matrix.vecMulVec_apply]
      have hsum1 : ∑ k : ι, A i k * (s⁻¹ * (s * A⁻¹ k j - g k * h j)) =
          (A * A⁻¹) i j - s⁻¹ * (A *ᵥ g) i * h j := by
        have h1 : ∀ k : ι, A i k * (s⁻¹ * (s * A⁻¹ k j - g k * h j)) =
            A i k * A⁻¹ k j - s⁻¹ * (A i k * g k) * h j := fun k ↦ by
          field_simp [hs_ne]
        rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
        rfl
      rw [hsum1, hAA, hAg]
      ring
    · simp [M, X, Matrix.mul_apply]
    · simp [M, X, Matrix.mul_apply]
    · simp [M, X, Matrix.mul_apply]
  have hXM : X * M =
      borderedMatrix (1 - s⁻¹ • Matrix.vecMulVec g g) (s⁻¹ • g) (s⁻¹ • g) (s⁻¹ * (g ⬝ᵥ g)) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [M, X, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
        Fintype.sum_unique, borderedMatrix_inl_inl, borderedMatrix_inl_inr, borderedMatrix_inr_inl,
        Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero, add_zero]
      have hsum : ∑ k : ι, s⁻¹ * (s * A⁻¹ i k - g i * h k) * A k j =
          (A⁻¹ * A) i j - s⁻¹ * g i * (h ᵥ* A) j := by
        have h1 : ∀ k : ι, s⁻¹ * (s * A⁻¹ i k - g i * h k) * A k j =
            A⁻¹ i k * A k j - s⁻¹ * g i * (h k * A k j) := fun k ↦ by
          field_simp [hs_ne]
        rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [hsum, hA'A, hhA]
      ring
    · simp only [M, X, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
        Fintype.sum_unique, borderedMatrix_inl_inl, borderedMatrix_inl_inr, borderedMatrix_inr_inr,
        Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero, add_zero]
      have hsum : ∑ k : ι, s⁻¹ * (s * A⁻¹ i k - g i * h k) * b k =
          g i - s⁻¹ * g i * (h ⬝ᵥ b) := by
        have h1 : ∀ k : ι, s⁻¹ * (s * A⁻¹ i k - g i * h k) * b k =
            A⁻¹ i k * b k - s⁻¹ * g i * (h k * b k) := fun k ↦ by
          field_simp [hs_ne]
        rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [hsum, hhb]
      have : g i - s⁻¹ * g i * (g ⬝ᵥ g) = s⁻¹ * g i * (s - g ⬝ᵥ g) := by
        field_simp [hs_ne]
      rw [this]
      simp [s]
    · simp only [M, X, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
        Fintype.sum_unique, borderedMatrix_inl_inl, borderedMatrix_inr_inl, borderedMatrix_inr_inr,
        Pi.zero_apply, mul_zero, add_zero, mul_assoc, ← Finset.mul_sum]
      exact congrArg (s⁻¹ * ·) (congr_fun hhA j)
    · simp only [M, X, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
        Fintype.sum_unique, borderedMatrix_inl_inr, borderedMatrix_inr_inl, borderedMatrix_inr_inr,
        mul_zero, add_zero, mul_assoc, ← Finset.mul_sum]
      exact congrArg (s⁻¹ * ·) hhb
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hMX]
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [M, Matrix.mul_apply, Matrix.one_apply]
  · rw [Matrix.mul_assoc, hMX]
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [X, Matrix.mul_apply, Matrix.one_apply]
  · rw [hMX]
    refine Matrix.IsHermitian.ext ?_
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · simp
    · simp
    · simp
  · rw [hXM]
    refine Matrix.IsHermitian.ext ?_
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, Matrix.vecMulVec_apply, mul_comm]
    · simp
    · simp
    · simp

/-- Theorem 4.8 (`\label{3x3mpinv_red}`, `main.tex:518-580`) in bordered form on `Fin 2 ⊕ Unit`:
every singular block-reducible bordered $3 \times 3$ $F_0$-matrix has a $Z$-matrix Moore–Penrose
inverse. -/
theorem isZMatrix_pinv_of_bordered_fin_two_reducible {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsN0Matrix A) {b c : Fin 2 → ℝ} (hb : ∀ i, b i ≤ 0) (hc : ∀ i, c i ≤ 0)
    {d : ℝ} (hd : 0 ≤ d) (hdet : (borderedMatrix A b c d).det = 0)
    (hred : (borderedMatrix A b c d).IsBlockReducible) :
    (borderedMatrix A b c d).pinv.IsZMatrix := by
  obtain ⟨rfl, _, _, _⟩ := singular_f0_bordered_properties hA hb hc hd hdet
  have hbc : b = 0 ∨ c = 0 :=
    (isBlockReducible_borderedMatrix_iff hA.isBlockIrreducible b c 0).mp hred
  have hcase_zero_row : ∀ {A' : Matrix (Fin 2) (Fin 2) ℝ} {b' : Fin 2 → ℝ},
      IsN0Matrix A' → (∀ i, b' i ≤ 0) → (borderedMatrix A' b' 0 0).pinv.IsZMatrix := by
    intro A' b' hA' hb'
    rw [pinv_borderedMatrix_zero_row hA'.isUnit b']
    set g : Fin 2 → ℝ := A'⁻¹ *ᵥ b'
    set s : ℝ := 1 + g ⬝ᵥ g
    have hs_pos : 0 < s := by
      have : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g i)
      linarith
    have hsinv : 0 ≤ s⁻¹ := (inv_pos.mpr hs_pos).le
    have hA'inv : ∀ i j, A'⁻¹ i j ≤ 0 := hA'.inv_nonpos
    have hg_nonneg : ∀ i, 0 ≤ g i := fun i ↦ by
      dsimp only [g]
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hA'inv i j) (hb' j)
    have hh_nonpos : ∀ j, (A'⁻¹ᵀ *ᵥ g) j ≤ 0 := fun j ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hA'inv i j) (hg_nonneg i)
    set α := A' 0 0; set β := A' 0 1; set γ := A' 1 0; set δ := A' 1 1
    set D := A'.det
    obtain ⟨hA'Z, hD_neg, _⟩ := isN0Matrix_iff.mp hA'
    have hD_ne : D ≠ 0 := hD_neg.ne
    have hD_eq : D = α * δ - β * γ := Matrix.det_fin_two A'
    have hα : 0 ≤ α := hA'.diag_nonneg (by simp) 0
    have hδ : 0 ≤ δ := hA'.diag_nonneg (by simp) 1
    have hβ : β ≤ 0 := (Matrix.isZMatrix_iff.mp hA'Z) (by decide)
    have hγ : γ ≤ 0 := (Matrix.isZMatrix_iff.mp hA'Z) (by decide)
    have hA'inv_eq : A'⁻¹ = D⁻¹ • !![δ, -β; -γ, α] := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
    have hg0 : g 0 = (δ * b' 0 - β * b' 1) / D := by
      simp [g, hA'inv_eq, dotProduct, Fin.sum_univ_two]
      ring
    have hg1 : g 1 = (α * b' 1 - γ * b' 0) / D := by
      simp [g, hA'inv_eq, dotProduct, Fin.sum_univ_two]
      ring
    have h01_le : (s • A'⁻¹ - Matrix.vecMulVec g (A'⁻¹ᵀ *ᵥ g)) 0 1 ≤ 0 := by
      have hid : (s • A'⁻¹ - Matrix.vecMulVec g (A'⁻¹ᵀ *ᵥ g)) 0 1 =
          -(b' 0 * (α * b' 1 - γ * b' 0)) / D ^ 2 - β / D := by
        simp only [s, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
        rw [hg0, hg1, hA'inv_eq]
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        field_simp [hD_ne]
        rw [hD_eq]
        ring
      rw [hid]
      have hterm1 : 0 ≤ b' 0 * (α * b' 1 - γ * b' 0) := by
        have : α * b' 1 - γ * b' 0 ≤ 0 := by nlinarith [hb' 0, hb' 1]
        exact mul_nonneg_of_nonpos_of_nonpos (hb' 0) this
      have h1 : -(b' 0 * (α * b' 1 - γ * b' 0)) / D ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hterm1) (sq_nonneg D)
      have h2 : -(β / D) ≤ 0 := by
        have : 0 ≤ β / D := div_nonneg_of_nonpos hβ hD_neg.le
        linarith
      linarith
    have h10_le : (s • A'⁻¹ - Matrix.vecMulVec g (A'⁻¹ᵀ *ᵥ g)) 1 0 ≤ 0 := by
      have hid : (s • A'⁻¹ - Matrix.vecMulVec g (A'⁻¹ᵀ *ᵥ g)) 1 0 =
          (b' 1 * (β * b' 1 - δ * b' 0)) / D ^ 2 - γ / D := by
        simp only [s, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
        rw [hg0, hg1, hA'inv_eq]
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        field_simp [hD_ne]
        rw [hD_eq]
        ring
      rw [hid]
      have hterm1 : b' 1 * (β * b' 1 - δ * b' 0) ≤ 0 := by
        have : 0 ≤ β * b' 1 - δ * b' 0 := by nlinarith [hb' 0, hb' 1]
        exact mul_nonpos_of_nonpos_of_nonneg (hb' 1) this
      have h1 : (b' 1 * (β * b' 1 - δ * b' 0)) / D ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hterm1 (sq_nonneg D)
      have h2 : -(γ / D) ≤ 0 := by
        have : 0 ≤ γ / D := div_nonneg_of_nonpos hγ hD_neg.le
        linarith
      linarith
    rw [Matrix.isZMatrix_iff]
    rintro (i | ⟨⟩) (j | ⟨⟩) hij
    · have hij' : i ≠ j := fun h ↦ hij (congrArg Sum.inl h)
      simp only [Matrix.smul_apply, smul_eq_mul, borderedMatrix_inl_inl]
      fin_cases i <;> fin_cases j
      · exact (hij' rfl).elim
      · exact mul_nonpos_of_nonneg_of_nonpos hsinv h01_le
      · exact mul_nonpos_of_nonneg_of_nonpos hsinv h10_le
      · exact (hij' rfl).elim
    · simp
    · simp only [Matrix.smul_apply, smul_eq_mul, borderedMatrix_inr_inl]
      exact mul_nonpos_of_nonneg_of_nonpos hsinv (hh_nonpos j)
    · exact (hij rfl).elim
  rcases hbc with rfl | rfl
  · obtain ⟨hAZ, hAdet, hAsub⟩ := isN0Matrix_iff.mp hA
    have hAT : IsN0Matrix Aᵀ := by
      rw [isN0Matrix_iff]
      refine ⟨Matrix.isZMatrix_iff.mpr fun {i j} hij ↦ (Matrix.isZMatrix_iff.mp hAZ) hij.symm,
        by rw [Matrix.det_transpose]; exact hAdet, fun s hs ↦ ?_⟩
      have heq : principalSubmatrix Aᵀ s = (principalSubmatrix A s)ᵀ := by
        ext a b; simp [principalSubmatrix_apply]
      rw [heq]
      exact (hAsub s hs).transpose
    have hZtr : (borderedMatrix Aᵀ c 0 0).pinv.IsZMatrix := hcase_zero_row hAT hc
    have htr : borderedMatrix A 0 c 0 = (borderedMatrix Aᵀ c 0 0)ᵀ := by
      rw [borderedMatrix_transpose, Matrix.transpose_transpose]
    rw [htr]
    have hpinv_tr : (borderedMatrix Aᵀ c 0 0)ᵀ.pinv = (borderedMatrix Aᵀ c 0 0).pinvᵀ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.pinv_conjTranspose (borderedMatrix Aᵀ c 0 0)
    rw [hpinv_tr, Matrix.isZMatrix_iff]
    intro i j hij
    exact (Matrix.isZMatrix_iff.mp hZtr) hij.symm
  · exact hcase_zero_row hA hb

/-- Theorem 4.8 (`\label{3x3mpinv_red}`, `main.tex:518-580`): every singular reducible
$3 \times 3$ $F_0$-matrix has a $Z$-matrix Moore–Penrose inverse. -/
theorem isZMatrix_pinv_of_isF0Matrix_reducible_fin_three {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsF0Matrix M) (hdet : M.det = 0) (hred : M.IsBlockReducible) :
    M.pinv.IsZMatrix := by
  obtain ⟨e, A, b, c, d, hsub, hN0, hb, hc, hd⟩ :=
    exists_bordered_fin_two_equiv_of_isF0Matrix hM
  have hdet_sub : (borderedMatrix A b c d).det = 0 := by
    rw [← hsub, Matrix.det_submatrix_equiv_self, hdet]
  have hred_sub : (borderedMatrix A b c d).IsBlockReducible := by
    rw [← hsub, Matrix.isBlockReducible_submatrix_equiv_iff]
    exact hred
  have hZ := isZMatrix_pinv_of_bordered_fin_two_reducible hN0 hb hc hd hdet_sub hred_sub
  rw [← hsub, pinv_submatrix_equiv, isZMatrix_submatrix_equiv_iff] at hZ
  exact hZ

end Theorem4_8

/-! ### 3. Theorem 4.9, Combined Corollary, and Examples 4.10–4.11 -/

section Theorem4_9AndExamples

private lemma pinv_mul_of_left_right_inv {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq k] {F : Matrix m k ℝ} {G : Matrix k n ℝ}
    {F' : Matrix k m ℝ} {G' : Matrix n k ℝ}
    (hF_inv : F' * F = 1) (hF_symm : (F * F').IsHermitian)
    (hG_inv : G * G' = 1) (hG_symm : (G' * G).IsHermitian) :
    (F * G).pinv = G' * F' := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (F * G) * (G' * F') * (F * G)
        = F * (G * G') * (F' * F) * G := by simp only [Matrix.mul_assoc]
      _ = F * G := by rw [hG_inv, hF_inv, Matrix.mul_one, Matrix.mul_one]
  · calc (G' * F') * (F * G) * (G' * F')
        = G' * (F' * F) * (G * G') * F' := by simp only [Matrix.mul_assoc]
      _ = G' * F' := by rw [hF_inv, hG_inv, Matrix.mul_one, Matrix.mul_one]
  · have h : (F * G) * (G' * F') = F * F' := by
      calc (F * G) * (G' * F') = F * (G * G') * F' := by simp only [Matrix.mul_assoc]
        _ = F * F' := by rw [hG_inv, Matrix.mul_one]
    rw [h]
    exact hF_symm
  · have h : (G' * F') * (F * G) = G' * G := by
      calc (G' * F') * (F * G) = G' * (F' * F) * G := by simp only [Matrix.mul_assoc]
        _ = G' * G := by rw [hF_inv, Matrix.mul_one]
    rw [h]
    exact hG_symm

private lemma pinv_nonpos_form1 {A : Matrix (Fin 2) (Fin 2) ℝ} {b c : Fin 2 → ℝ}
    (h00 : A 0 0 = 0) (h11 : 0 ≤ A 1 1) (hβ : A 0 1 < 0) (hγ : A 1 0 < 0)
    (hb0 : b 0 = 0) (hc0 : c 0 = 0) (hb1 : b 1 ≤ 0) (hc1 : c 1 ≤ 0) :
    ∀ i j, (borderedMatrix A b c 0).pinv i j ≤ 0 := by
  set β := A 0 1; set γ := A 1 0; set δ := A 1 1; set b₁ := b 1; set c₁ := c 1
  set M : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ := borderedMatrix A b c 0
  let F : Matrix (Fin 2 ⊕ Unit) (Fin 2) ℝ :=
    Matrix.of fun r j ↦ Sum.elim (fun i ↦ A i j) (fun _ ↦ c j) r
  let G : Matrix (Fin 2) (Fin 2 ⊕ Unit) ℝ :=
    Matrix.of fun i s ↦ Sum.elim (fun j ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
      (fun _ ↦ (![b₁ / γ, 0] : Fin 2 → ℝ) i) s
  have hγ_ne : A 1 0 ≠ 0 := hγ.ne
  have hβc_pos : 0 < β ^ 2 + c₁ ^ 2 := by nlinarith
  have hβc_ne : A 0 1 ^ 2 + c 1 ^ 2 ≠ 0 := hβc_pos.ne'
  have hγb_pos : 0 < γ ^ 2 + b₁ ^ 2 := by nlinarith
  have hγb_ne : A 1 0 ^ 2 + b 1 ^ 2 ≠ 0 := hγb_pos.ne'
  let F' : Matrix (Fin 2) (Fin 2 ⊕ Unit) ℝ :=
    Matrix.of fun i s ↦ Sum.elim
      (fun j ↦ (![![-(δ * β) / (γ * (β ^ 2 + c₁ ^ 2)), 1 / γ],
        ![β / (β ^ 2 + c₁ ^ 2), 0]] : Matrix (Fin 2) (Fin 2) ℝ) i j)
      (fun _ ↦ (![-(δ * c₁) / (γ * (β ^ 2 + c₁ ^ 2)), c₁ / (β ^ 2 + c₁ ^ 2)] : Fin 2 → ℝ) i) s
  let G' : Matrix (Fin 2 ⊕ Unit) (Fin 2) ℝ :=
    Matrix.of fun r j ↦ Sum.elim
      (fun i ↦ (![![γ ^ 2 / (γ ^ 2 + b₁ ^ 2), 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) i j)
      (fun _ ↦ (![γ * b₁ / (γ ^ 2 + b₁ ^ 2), 0] : Fin 2 → ℝ) j) r
  have hMFG : M = F * G := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · fin_cases i <;> fin_cases j <;>
        simp [M, F, G, Matrix.mul_apply, Fin.sum_univ_two, h00]
    · fin_cases i
      · simp [M, F, G, Matrix.mul_apply, Fin.sum_univ_two, h00, hb0]
      · simp only [M, F, G, Matrix.mul_apply, Fin.sum_univ_two, borderedMatrix_inl_inr,
          Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero, γ, b₁]
        field_simp [hγ_ne]
    · fin_cases j <;>
        simp [M, F, G, Matrix.mul_apply, Fin.sum_univ_two, hc0]
    · simp [M, F, G, Matrix.mul_apply, Fin.sum_univ_two, hc0]
  have hF_inv : F' * F = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [F, F', Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        Fin.sum_univ_two, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, h00, hc0, β, γ, δ, c₁]
      field_simp [hγ_ne, hβc_ne]
      ring
  have hF_symm : (F * F').IsHermitian := by
    refine Matrix.IsHermitian.ext ?_
    rintro (i | ⟨⟩) (j | ⟨⟩) <;>
      (try fin_cases i) <;> (try fin_cases j) <;>
      simp only [F, F', star_trivial, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        h00, hc0, β, γ, δ, c₁] <;>
      field_simp [hγ_ne, hβc_ne] <;>
      ring
  have hG_inv : G * G' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [G, G', Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        Fin.sum_univ_two, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, γ, b₁]
      field_simp [hγ_ne, hγb_ne]
      ring
  have hG_symm : (G' * G).IsHermitian := by
    refine Matrix.IsHermitian.ext ?_
    rintro (i | ⟨⟩) (j | ⟨⟩) <;>
      (try fin_cases i) <;> (try fin_cases j) <;>
      simp only [G, G', star_trivial, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, γ, b₁] <;>
      field_simp [hγ_ne, hγb_ne] <;>
      ring
  have hMpinv : M.pinv = G' * F' := by
    rw [hMFG]
    exact pinv_mul_of_left_right_inv hF_inv hF_symm hG_inv hG_symm
  have hF'_nonpos : ∀ k j, F' k j ≤ 0 := by
    rintro k (j | ⟨⟩)
    · fin_cases k <;> fin_cases j <;> dsimp [F']
      · exact div_nonpos_of_nonneg_of_nonpos (by nlinarith) (by nlinarith)
      · exact div_nonpos_of_nonneg_of_nonpos (by norm_num) hγ.le
      · exact div_nonpos_of_nonpos_of_nonneg hβ.le hβc_pos.le
      · exact le_rfl
    · fin_cases k <;> dsimp [F']
      · exact div_nonpos_of_nonneg_of_nonpos (by nlinarith) (by nlinarith)
      · exact div_nonpos_of_nonpos_of_nonneg hc1 hβc_pos.le
  have hG'_nonneg : ∀ i k, 0 ≤ G' i k := by
    rintro (i | ⟨⟩) k
    · fin_cases i <;> fin_cases k <;> dsimp [G']
      · exact div_nonneg (sq_nonneg γ) hγb_pos.le
      · exact le_rfl
      · exact le_rfl
      · norm_num
    · fin_cases k <;> dsimp [G']
      · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos hγ.le hb1) hγb_pos.le
      · exact le_rfl
  intro i j
  rw [hMpinv, Matrix.mul_apply]
  exact Finset.sum_nonpos fun k _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hG'_nonneg i k) (hF'_nonpos k j)

/-- Theorem 4.9 (`\label{3x3mpinv_irred}`, `main.tex:583-670`) in bordered form on `Fin 2 ⊕ Unit`:
every singular block-irreducible bordered $3 \times 3$ $F_0$-matrix has entrywise nonpositive
Moore–Penrose inverse. -/
theorem pinv_nonpos_of_bordered_fin_two_irreducible {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsN0Matrix A) {b c : Fin 2 → ℝ} (hb : ∀ i, b i ≤ 0) (hc : ∀ i, c i ≤ 0)
    {d : ℝ} (hd : 0 ≤ d) (hdet : (borderedMatrix A b c d).det = 0)
    (hirr : (borderedMatrix A b c d).IsBlockIrreducible) :
    ∀ i j, (borderedMatrix A b c d).pinv i j ≤ 0 := by
  obtain ⟨rfl, _, _, _⟩ := singular_f0_bordered_properties hA hb hc hd hdet
  have hnotred : ¬ (borderedMatrix A b c 0).IsBlockReducible :=
    (Matrix.isBlockIrreducible_iff.mp hirr).2
  have hbc : b ≠ 0 ∧ c ≠ 0 := by
    rw [isBlockReducible_borderedMatrix_iff hA.isBlockIrreducible b c 0] at hnotred
    push Not at hnotred
    exact hnotred
  have hzero : c ⬝ᵥ (A⁻¹ *ᵥ b) = 0 :=
    ((eq_zero_of_det_borderedMatrix_eq_zero hA.isUnit hA.inv_nonpos hb hc le_rfl).mp hdet).2
  rcases bordered_fin_two_irred_cases hA hb hc hbc.1 hbc.2 hzero with
    ⟨h00, h11, hβ, hγ, hb0, hc0⟩ | ⟨h00, h11, hβ, hγ, hb1, hc1⟩
  · exact pinv_nonpos_form1 h00 h11 hβ hγ hb0 hc0 (hb 1) (hc 1)
  · let sw2 : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    let sw : Fin 2 ⊕ Unit ≃ Fin 2 ⊕ Unit := Equiv.sumCongr sw2 (Equiv.refl Unit)
    have hswap : (borderedMatrix A b c 0).submatrix sw sw =
        borderedMatrix (A.submatrix sw2 sw2) (b ∘ sw2) (c ∘ sw2) 0 := by
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [sw]
    have hres := pinv_nonpos_form1 (A := A.submatrix sw2 sw2) (b := b ∘ sw2) (c := c ∘ sw2)
      (by simpa [sw2] using h11) (by simpa [sw2] using h00) (by simpa [sw2] using hγ)
      (by simpa [sw2] using hβ) (by simpa [sw2] using hb1) (by simpa [sw2] using hc1)
      (by simpa [sw2] using hb 0) (by simpa [sw2] using hc 0)
    intro i j
    have hle := hres (sw.symm i) (sw.symm j)
    rw [← hswap, pinv_submatrix_equiv] at hle
    simpa using hle

/-- Theorem 4.9 (`\label{3x3mpinv_irred}`, `main.tex:583-670`): every singular irreducible
$3 \times 3$ $F_0$-matrix has entrywise nonpositive Moore–Penrose inverse (hence a $Z$-matrix). -/
theorem pinv_nonpos_of_isF0Matrix_irreducible_fin_three {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsF0Matrix M) (hdet : M.det = 0) (hirr : M.IsBlockIrreducible) :
    (∀ i j, M.pinv i j ≤ 0) ∧ M.pinv.IsZMatrix := by
  obtain ⟨e, A, b, c, d, hsub, hN0, hb, hc, hd⟩ :=
    exists_bordered_fin_two_equiv_of_isF0Matrix hM
  have hdet_sub : (borderedMatrix A b c d).det = 0 := by
    rw [← hsub, Matrix.det_submatrix_equiv_self, hdet]
  have hirr_sub : (borderedMatrix A b c d).IsBlockIrreducible := by
    rw [← hsub, Matrix.isBlockIrreducible_submatrix_equiv_iff]
    exact hirr
  have hle := pinv_nonpos_of_bordered_fin_two_irreducible hN0 hb hc hd hdet_sub hirr_sub
  have hMle : ∀ i j, M.pinv i j ≤ 0 := by
    intro i j
    have h := hle (e.symm i) (e.symm j)
    rw [← hsub, pinv_submatrix_equiv] at h
    simpa using h
  exact ⟨hMle, Matrix.isZMatrix_iff.mpr fun _ _ _ ↦ hMle _ _⟩

/-- Combined corollary of Theorems 4.8 and 4.9 (`main.tex:516`): every singular $3 \times 3$
$F_0$-matrix (reducible or irreducible) has a $Z$-matrix Moore–Penrose inverse. -/
theorem isZMatrix_pinv_of_isF0Matrix_singular_fin_three {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsF0Matrix M) (hdet : M.det = 0) : M.pinv.IsZMatrix := by
  by_cases hred : M.IsBlockReducible
  · exact isZMatrix_pinv_of_isF0Matrix_reducible_fin_three hM hdet hred
  · have hirr : M.IsBlockIrreducible :=
      Matrix.isBlockIrreducible_iff.mpr ⟨inferInstance, hred⟩
    exact (pinv_nonpos_of_isF0Matrix_irreducible_fin_three hM hdet hirr).2

/-- Example 4.10 (`main.tex:674-686`): a singular reducible $3 \times 3$ $F_0$-matrix whose
Moore–Penrose inverse is a $Z$-matrix with a positive diagonal entry `1 / 15`. -/
def example4_10Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, -2, -1], ![-3, 1, -2], ![0, 0, 0]]

/-- Definitional expansion of `example4_10Matrix`. -/
theorem example4_10Matrix_def :
    example4_10Matrix = ![![(1 : ℝ), -2, -1], ![-3, 1, -2], ![0, 0, 0]] := by
  rfl

/-- Verification of Example 4.10 (`main.tex:674-686`): `example4_10Matrix` is a singular
block-reducible $F_0$-matrix whose Moore–Penrose inverse is a $Z$-matrix but not entrywise
nonpositive. -/
theorem example4_10_properties :
    IsF0Matrix example4_10Matrix ∧
      example4_10Matrix.det = 0 ∧
      example4_10Matrix.IsBlockReducible ∧
      example4_10Matrix.pinv = ![![1 / 15, -1 / 5, 0], ![-1 / 3, 0, 0], ![-4 / 15, -1 / 5, 0]] ∧
      example4_10Matrix.pinv.IsZMatrix ∧
      0 < example4_10Matrix.pinv 0 0 ∧
      ¬ ∀ i j, example4_10Matrix.pinv i j ≤ 0 := by
  have hF0 : IsF0Matrix example4_10Matrix := by
    refine isF0Matrix_fin_three_of_leading_two ?_ ?_ (by norm_num [example4_10Matrix_def])
    · rw [Matrix.isZMatrix_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [example4_10Matrix_def]
    · intro i
      fin_cases i <;> norm_num [example4_10Matrix_def]
  have hdet : example4_10Matrix.det = 0 := by
    rw [Matrix.det_fin_three]; norm_num [example4_10Matrix_def]
  have hred : example4_10Matrix.IsBlockReducible := by
    refine ⟨{0, 1}, by decide, by decide, fun i hi j hj ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [example4_10Matrix_def]
  have hpinv : example4_10Matrix.pinv =
      ![![1 / 15, -1 / 5, 0], ![-1 / 3, 0, 0], ![-4 / 15, -1 / 5, 0]] := by
    let M : Matrix (Fin 3) (Fin 3) ℝ := example4_10Matrix
    let G : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![1 / 15, -1 / 5, 0], ![-1 / 3, 0, 0], ![-4 / 15, -1 / 5, 0]]
    change M.pinv = G
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [M, G, example4_10Matrix_def]
    · ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [M, G, example4_10Matrix_def]
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      simp only [star_trivial, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [M, G, example4_10Matrix_def]
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      simp only [star_trivial, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [M, G, example4_10Matrix_def]
  have hZ : example4_10Matrix.pinv.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    rw [hpinv]
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hpos : 0 < example4_10Matrix.pinv 0 0 := by
    rw [hpinv]; norm_num
  exact ⟨hF0, hdet, hred, hpinv, hZ, hpos, fun h ↦ by linarith [h 0 0]⟩

/-- Example 4.11 (`main.tex:689-700`): a singular irreducible $3 \times 3$ $F_0$-matrix whose
Moore–Penrose inverse is entrywise nonpositive. -/
def example4_11Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -1, -1], ![-2, 0, 0], ![-1, 0, 0]]

/-- Definitional expansion of `example4_11Matrix`. -/
theorem example4_11Matrix_def :
    example4_11Matrix = ![![(0 : ℝ), -1, -1], ![-2, 0, 0], ![-1, 0, 0]] := by
  rfl

/-- Verification of Example 4.11 (`main.tex:689-700`): `example4_11Matrix` is a singular
block-irreducible $F_0$-matrix with explicit entrywise nonpositive Moore–Penrose inverse. -/
theorem example4_11_properties :
    IsF0Matrix example4_11Matrix ∧
      example4_11Matrix.det = 0 ∧
      example4_11Matrix.IsBlockIrreducible ∧
      example4_11Matrix.pinv = ![![0, -2 / 5, -1 / 5], ![-1 / 2, 0, 0], ![-1 / 2, 0, 0]] ∧
      ∀ i j, example4_11Matrix.pinv i j ≤ 0 := by
  have hF0 : IsF0Matrix example4_11Matrix := by
    refine isF0Matrix_fin_three_of_leading_two ?_ ?_ (by norm_num [example4_11Matrix_def])
    · rw [Matrix.isZMatrix_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [example4_11Matrix_def]
    · intro i
      fin_cases i <;> norm_num [example4_11Matrix_def]
  have hdet : example4_11Matrix.det = 0 := by
    rw [Matrix.det_fin_three]; norm_num [example4_11Matrix_def]
  have hirr : example4_11Matrix.IsBlockIrreducible := by
    rw [Matrix.isBlockIrreducible_iff]
    refine ⟨inferInstance, fun ⟨s, hsne, hsnu, hzero⟩ ↦ ?_⟩
    by_cases h0 : (0 : Fin 3) ∈ s
    · have h1 : (1 : Fin 3) ∈ s := by
        by_contra h1'
        have hz := hzero 1 h1' 0 h0
        norm_num [example4_11Matrix_def] at hz
      have h2 : (2 : Fin 3) ∈ s := by
        by_contra h2'
        have hz := hzero 2 h2' 0 h0
        norm_num [example4_11Matrix_def] at hz
      apply hsnu
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · obtain ⟨j, hj⟩ := hsne
      fin_cases j
      · exact h0 hj
      · have hz := hzero 0 h0 1 hj
        norm_num [example4_11Matrix_def] at hz
      · have hz := hzero 0 h0 2 hj
        norm_num [example4_11Matrix_def] at hz
  have hpinv : example4_11Matrix.pinv =
      ![![0, -2 / 5, -1 / 5], ![-1 / 2, 0, 0], ![-1 / 2, 0, 0]] := by
    let M : Matrix (Fin 3) (Fin 3) ℝ := example4_11Matrix
    let G : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![0, -2 / 5, -1 / 5], ![-1 / 2, 0, 0], ![-1 / 2, 0, 0]]
    change M.pinv = G
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [M, G, example4_11Matrix_def]
    · ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [M, G, example4_11Matrix_def]
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      simp only [star_trivial, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [M, G, example4_11Matrix_def]
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      simp only [star_trivial, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [M, G, example4_11Matrix_def]
  have hle : ∀ i j, example4_11Matrix.pinv i j ≤ 0 := by
    rw [hpinv]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  exact ⟨hF0, hdet, hirr, hpinv, hle⟩

end Theorem4_9AndExamples

end Papers.arxiv_2305_05547
