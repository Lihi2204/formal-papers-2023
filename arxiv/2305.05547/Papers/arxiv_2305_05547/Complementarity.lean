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

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2305_05547.Defs
public import Papers.arxiv_2305_05547.SurveyBasic

/-!
# Section 4.2: Complementarity Properties of Singular $F_0$-Matrices (`arXiv:2305.05547`)

This module formalizes Section 4.2 (linear complementarity properties of singular $F_0$-matrices)
of Samir Mondal and K. C. Sivakumar, *"A short survey of $Z$-matrices and new results on the
subclass of $F_0$-matrices"* (`arXiv:2305.05547v1`).

## Main results

* `not_isQMatrix_of_nonpos_row`: a matrix with a nonpositive row is not a $Q$-matrix
  (`main.tex:705-706`).
* `exists_nonneg_ne_zero_transpose_mulVec_nonpos_of_isQ0Matrix_of_not_isQMatrix`: Lemma 4.12
  (`\label{necessaryQ0}`, `main.tex:707-709`), a necessary condition for $Q_0 \setminus Q$.
* `eq_zero_of_nonneg_of_borderedMatrix_mulVec_nonneg`, `isR0Matrix_borderedMatrix_iff`,
  `negHasLeftPoverse_borderedMatrix`: Theorem 4.13(1) and Remark 4.14
  (`\label{compl}`, `main.tex:716, 720-724, 735-737`).
* `not_isSemimonotone_borderedMatrix`: Theorem 4.13(2) (`\label{compl}`, `main.tex:717, 726`).
* `not_isQMatrix_neg_borderedMatrix`, `eq_zero_of_isQ0Matrix_neg_borderedMatrix`:
  Theorem 4.13(3) (`\label{compl}`, `main.tex:718, 727-732`).
* `example4_15Matrix`, `example4_15_properties`: Example 4.15 (`main.tex:741-748`), showing
  the converse of Theorem 4.13(3) fails.
* `isLCPSolution_neg_borderedMatrix_of_nonpos`, `exists_isLCPSolution_neg_borderedMatrix`,
  `isLCPSolution_neg_borderedMatrix_of_reducible`,
  `exists_isLCPSolution_neg_borderedMatrix_of_reducible`: Lemma 4.16 (`main.tex:752-777`),
  for both general bordered singular $F_0$-matrices (`c ≤ 0`) and the reducible block form
  (`c = 0`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2305_05547

/-! ### Section 4.2: Complementarity properties -/

section ComplementarityProperties

variable {ι : Type*} [Fintype ι]

/-- If a matrix has a nonpositive row, then it is not a $Q$-matrix (`main.tex:705-706`). -/
theorem not_isQMatrix_of_nonpos_row {A : Matrix ι ι ℝ} {i₀ : ι} (hrow : ∀ j, A i₀ j ≤ 0) :
    ¬ A.IsQMatrix := by
  classical
  intro hQ
  let q : ι → ℝ := fun i ↦ if i = i₀ then -1 else 0
  obtain ⟨x, hx⟩ := hQ.exists_isLCPSolution q
  have hsum : ∑ j : ι, A i₀ j * x j ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hrow j) (hx.nonneg j)
  have hval : (A *ᵥ x + q) i₀ = (∑ j : ι, A i₀ j * x j) - 1 := by
    simp [q, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  linarith [hx.map_nonneg i₀]

/-- Lemma 4.12 (`\label{necessaryQ0}`, `main.tex:707-709`): if `A` is a $Q_0$-matrix which is not
a $Q$-matrix, then there exists a nonzero nonnegative vector `y` with `Aᵀ *ᵥ y ≤ 0`. -/
theorem exists_nonneg_ne_zero_transpose_mulVec_nonpos_of_isQ0Matrix_of_not_isQMatrix
    {A : Matrix ι ι ℝ} (hQ0 : A.IsQ0Matrix) (hnotQ : ¬ A.IsQMatrix) :
    ∃ y : ι → ℝ, y ≠ 0 ∧ (∀ i, 0 ≤ y i) ∧ ∀ i, (Aᵀ *ᵥ y) i ≤ 0 := by
  classical
  rw [Matrix.isQMatrix_iff] at hnotQ
  push Not at hnotQ
  obtain ⟨q, hq_nosol⟩ := hnotQ
  have hq_nofeas : ¬ ∃ z : ι → ℝ, Complementarity.IsLCPFeasible A q z := by
    rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := hQ0.exists_isLCPSolution hz
    exact hq_nosol w hw
  let D : Matrix (ι ⊕ ι) ι ℝ :=
    Matrix.of fun k j ↦ Sum.elim (fun i ↦ -A i j) (fun i ↦ -(1 : Matrix ι ι ℝ) i j) k
  let d : ι ⊕ ι → ℝ := Sum.elim q 0
  have hno_le : ¬ ∃ z : ι → ℝ, D *ᵥ z ≤ d := by
    rintro ⟨z, hz⟩
    refine hq_nofeas ⟨z, Complementarity.isLCPFeasible_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · have hri := hz (Sum.inr i)
      simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
        Pi.zero_apply, neg_mul, Finset.sum_neg_distrib] at hri
      have h1 : ∑ x : ι, (1 : Matrix ι ι ℝ) i x * z x = z i := by
        simpa [Matrix.mulVec, dotProduct] using congr_fun (Matrix.one_mulVec z) i
      linarith
    · have hli := hz (Sum.inl i)
      simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl,
        neg_mul, Finset.sum_neg_distrib] at hli
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      linarith
  have hdual : ∃ w : ι ⊕ ι → ℝ, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0 := by
    by_contra hnone
    exact hno_le ((Matrix.exists_mulVec_le_iff_not_exists_dual D d).mpr hnone)
  obtain ⟨u, hu0, hDu, hud⟩ := hdual
  let y : ι → ℝ := fun i ↦ u (Sum.inl i)
  let v : ι → ℝ := fun i ↦ u (Sum.inr i)
  have hAty : ∀ j, (Aᵀ *ᵥ y) j ≤ 0 := fun j ↦ by
    have hj := congr_fun hDu j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_mul,
      Finset.sum_neg_distrib] at hj
    have h1 : ∑ i : ι, (1 : Matrix ι ι ℝ) i j * v i = v j := by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
        congr_fun (by simp : (1 : Matrix ι ι ℝ)ᵀ *ᵥ v = v) j
    have hvj : 0 ≤ v j := hu0 (Sum.inr j)
    change ∑ i : ι, A i j * y i ≤ 0
    linarith
  have hy_ne : y ≠ 0 := fun hyz ↦ by
    have hud0 : u ⬝ᵥ d = 0 := by
      simp only [dotProduct, Fintype.sum_sum_type, d, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : u (Sum.inl i) = 0 := congr_fun hyz i
      simp [this]
    linarith
  exact ⟨y, hy_ne, fun i ↦ hu0 (Sum.inl i), hAty⟩

variable [DecidableEq ι]

/-- Remark 4.14 (first part, `main.tex:735-736`): for a bordered singular $F_0$-matrix
`M = borderedMatrix A b c 0` with `b ≠ 0`, `x ≥ 0` and `M *ᵥ x ≥ 0` already imply `x = 0`
without using complementarity. -/
theorem eq_zero_of_nonneg_of_borderedMatrix_mulVec_nonneg {A : Matrix ι ι ℝ} (hA : IsN0Matrix A)
    {b : ι → ℝ} (hb : ∀ i, b i ≤ 0) (hbne : b ≠ 0) (c : ι → ℝ) {x : ι ⊕ Unit → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hMx : ∀ k, 0 ≤ (borderedMatrix A b c 0 *ᵥ x) k) : x = 0 := by
  let y : ι → ℝ := fun i ↦ x (Sum.inl i)
  let lam : ℝ := x (Sum.inr ())
  have htop : ∀ i, 0 ≤ (A *ᵥ y + lam • b) i := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y, lam, mul_comm] using
      hMx (Sum.inl i)
  have hinv_le := hA.inv_nonpos
  have hAinvA : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hy_le : ∀ i, y i ≤ 0 := fun i ↦ by
    have hmul_nn : 0 ≤ ((-A⁻¹) *ᵥ (A *ᵥ y + lam • b)) i := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by simp [hinv_le i j]) (htop j)
    have h2 : (-A⁻¹) *ᵥ (A *ᵥ y + lam • b) = -(y + lam • (A⁻¹ *ᵥ b)) := by
      rw [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec,
        Matrix.mulVec_smul]
    have h2i := congr_fun h2 i
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2i
    have hAb_nn : 0 ≤ (A⁻¹ *ᵥ b) i := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hinv_le i j) (hb j)
    have hlamAb : 0 ≤ lam * (A⁻¹ *ᵥ b) i := mul_nonneg (hx (Sum.inr ())) hAb_nn
    linarith
  have hy_eq : y = 0 := funext fun i ↦ le_antisymm (hy_le i) (hx (Sum.inl i))
  have hlam_eq : lam = 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, b i₀ < 0 := by
      by_contra h; push Not at h
      exact hbne (funext fun i ↦ le_antisymm (hb i) (h i))
    have htop0 := htop i₀
    simp only [hy_eq, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add,
      Pi.smul_apply, smul_eq_mul] at htop0
    nlinarith [hx (Sum.inr ())]
  ext k
  cases k with
  | inl i => exact congr_fun hy_eq i
  | inr u => cases u; exact hlam_eq

/-- Theorem 4.13(1) (`\label{compl}`, `main.tex:716, 720-724`): a bordered singular $F_0$-matrix
`M = borderedMatrix A b c 0` is an $R_0$-matrix iff `b ≠ 0`. -/
theorem isR0Matrix_borderedMatrix_iff {A : Matrix ι ι ℝ} (hA : IsN0Matrix A)
    {b : ι → ℝ} (hb : ∀ i, b i ≤ 0) (c : ι → ℝ) :
    (borderedMatrix A b c 0).IsR0Matrix ↔ b ≠ 0 := by
  constructor
  · intro hR0 hb0
    let x : ι ⊕ Unit → ℝ := Sum.elim 0 (fun _ ↦ 1)
    have hsol : Complementarity.IsLCPSolution (borderedMatrix A b c 0) 0 x := by
      rw [Complementarity.isLCPSolution_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro (i | u) <;> simp [x]
      · rintro (i | u) <;> simp [x, hb0, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · rintro (i | u) <;> simp [x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h1 := congr_fun ((Matrix.isR0Matrix_iff.mp hR0) x hsol) (Sum.inr ())
    simp [x] at h1
  · intro hbne
    rw [Matrix.isR0Matrix_iff]
    intro x hx
    rw [Complementarity.isLCPSolution_iff] at hx
    exact eq_zero_of_nonneg_of_borderedMatrix_mulVec_nonneg hA hb hbne c hx.1
      (fun k ↦ by simpa using hx.2.1 k)

/-- Remark 4.14 (second part, `main.tex:736-737`): when `b ≠ 0`, `-M` has a left poverse, i.e.,
there exist entrywise nonnegative matrices `U, V` such that `1 + V + U * M = 0`. -/
theorem negHasLeftPoverse_borderedMatrix {A : Matrix ι ι ℝ} (hA : IsN0Matrix A)
    {b : ι → ℝ} (hb : ∀ i, b i ≤ 0) (hbne : b ≠ 0) (c : ι → ℝ) :
    NegHasLeftPoverse (borderedMatrix A b c 0) := by
  rw [negHasLeftPoverse_iff]
  have hinv_le := hA.inv_nonpos
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hAinvA : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hAb_nn : ∀ i, 0 ≤ (A⁻¹ *ᵥ b) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hinv_le i j) (hb j)
  have hAb_ne : A⁻¹ *ᵥ b ≠ 0 := fun h0 ↦ hbne <| by
    calc
      b = A *ᵥ (A⁻¹ *ᵥ b) := by rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < (A⁻¹ *ᵥ b) i₀ := by
    by_contra h; push Not at h
    exact hAb_ne (funext fun i ↦ le_antisymm (h i) (hAb_nn i))
  let α : ℝ := ((A⁻¹ *ᵥ b) i₀)⁻¹
  have hα : 0 < α := inv_pos.mpr hi₀
  let U : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
    borderedMatrix (-A⁻¹) 0 (fun j ↦ -α * A⁻¹ i₀ j) 0
  let V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
    borderedMatrix 0 (A⁻¹ *ᵥ b) (Pi.single i₀ α) 0
  refine ⟨U, V, ?_, ?_, ?_⟩
  · rw [Matrix.isEntrywiseNonneg_iff]
    rintro (i | u) (j | v)
    · simp [U, hinv_le i j]
    · simp [U]
    · simp only [U, borderedMatrix_inr_inl]; nlinarith [hinv_le i₀ j]
    · simp [U]
  · rw [Matrix.isEntrywiseNonneg_iff]
    rintro (i | u) (j | v)
    · simp [V]
    · simp [V, hAb_nn i]
    · simp only [V, borderedMatrix_inr_inl]
      by_cases hj : j = i₀
      · subst hj; simp [hα.le]
      · simp [Pi.single_eq_of_ne hj]
    · simp [V]
  · ext (i | u) (j | v)
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
        U, V, borderedMatrix_inl_inl, borderedMatrix_inl_inr, borderedMatrix_inr_inl,
        Matrix.neg_apply, Pi.zero_apply, zero_mul, add_zero, Matrix.zero_apply,
        Fintype.sum_unique, neg_mul, Finset.sum_neg_distrib]
      have h1 : ∑ k : ι, A⁻¹ i k * A k j = (1 : Matrix ι ι ℝ) i j := by
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hAinvA i) j
      rw [h1]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [U, V, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
        U, V, borderedMatrix_inr_inl, borderedMatrix_inr_inr, borderedMatrix_inl_inl,
        zero_mul, add_zero, Fintype.sum_unique]
      have hsum : ∑ k : ι, (-α * A⁻¹ i₀ k) * A k j = -α * (1 : Matrix ι ι ℝ) i₀ j := by
        calc
          ∑ k : ι, (-α * A⁻¹ i₀ k) * A k j
              = -α * ∑ k : ι, A⁻¹ i₀ k * A k j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = -α * (1 : Matrix ι ι ℝ) i₀ j := by
                congr 1; simpa [Matrix.mul_apply] using congr_fun (congr_fun hAinvA i₀) j
      rw [hsum]
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj, Matrix.one_apply_ne (Ne.symm hj)]
    · cases u; cases v
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
        U, V, borderedMatrix_inr_inl, borderedMatrix_inr_inr, borderedMatrix_inl_inr,
        zero_mul, add_zero, Fintype.sum_unique]
      have hsum : ∑ k : ι, (-α * A⁻¹ i₀ k) * b k = -α * (A⁻¹ *ᵥ b) i₀ := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum, show -α * (A⁻¹ *ᵥ b) i₀ = -(α * (A⁻¹ *ᵥ b) i₀) by ring,
        inv_mul_cancel₀ hi₀.ne']
      simp

/-- Theorem 4.13(2) (`\label{compl}`, `main.tex:717, 726`): a bordered matrix
`M = borderedMatrix A b c 0` with `A` an $N_0$-matrix is never semimonotone. -/
theorem not_isSemimonotone_borderedMatrix {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) (b c : ι → ℝ) :
    ¬ IsSemimonotone (borderedMatrix A b c 0) := by
  rw [isSemimonotone_iff]
  intro hsemi
  have hinv_le := hA.inv_nonpos
  have hAinvA : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  let y : ι → ℝ := fun _ ↦ -1
  let x : ι → ℝ := A⁻¹ *ᵥ y
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by
    have hnn : 0 ≤ x i := by
      simp only [x, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg_of_nonpos_of_nonpos (hinv_le i j) (by norm_num)
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hsum : ∑ j : ι, (-A⁻¹ i j) = 0 := by
      have hx' : x i = ∑ j : ι, (-A⁻¹ i j) := by simp [x, y, Matrix.mulVec, dotProduct]
      linarith
    have hrow : ∀ j, A⁻¹ i j = 0 := fun j ↦ by
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        neg_nonneg.mpr (hinv_le i k)).mp hsum j (Finset.mem_univ j)
      linarith
    have h1 : (A⁻¹ * A) i i = 1 := by simpa using congr_fun (congr_fun hAinvA i) i
    have h0' : (A⁻¹ * A) i i = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hrow j]
    linarith
  let z : ι ⊕ Unit → ℝ := Sum.elim x (fun _ ↦ 0)
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀⟩ := hA.nonempty
    have := congr_fun h0 (Sum.inl i₀)
    simp only [z, Sum.elim_inl, Pi.zero_apply] at this
    linarith [hx_pos i₀]
  obtain ⟨k, hzk, hMzk⟩ := hsemi z hz_ne (by
    rintro (i | u)
    · exact (hx_pos i).le
    · simp [z])
  cases k with
  | inr u => simp [z] at hzk
  | inl i =>
    have hAx : (A *ᵥ x) i = -1 := by
      have : A *ᵥ x = y := by
        rw [show x = A⁻¹ *ᵥ y from rfl, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      simpa [y] using congr_fun this i
    have hMz : (borderedMatrix A b c 0 *ᵥ z) (Sum.inl i) = (A *ᵥ x) i := by
      simp [z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    linarith

/-- For a singular bordered $F_0$-matrix `M = borderedMatrix A b c 0`, `-M` is never a $Q$-matrix
(needed in the proof of Theorem 4.13(3), `main.tex:718, 727`). -/
theorem not_isQMatrix_neg_borderedMatrix {A : Matrix ι ι ℝ} (hA : IsN0Matrix A)
    {b c : ι → ℝ} (hb : ∀ i, b i ≤ 0) (hc : ∀ i, c i ≤ 0)
    (hdet : (borderedMatrix A b c 0).det = 0) :
    ¬ (-(borderedMatrix A b c 0)).IsQMatrix := by
  obtain ⟨hZ, _, _⟩ := isN0Matrix_iff.mp hA
  have hunit := hA.isUnit
  have hinv_le := hA.inv_nonpos
  have hAinvA : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hunit)
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hunit)
  by_cases hb0 : b = 0
  · intro hQ
    let y₀ : ι → ℝ := fun _ ↦ 1
    let q : ι ⊕ Unit → ℝ := Sum.elim (A *ᵥ y₀) (fun _ ↦ c ⬝ᵥ y₀ - 1)
    obtain ⟨z, hz⟩ := hQ.exists_isLCPSolution q
    rw [Complementarity.isLCPSolution_iff] at hz
    let w : ι → ℝ := fun i ↦ z (Sum.inl i)
    let vtop : ι → ℝ := fun i ↦ (-(borderedMatrix A b c 0) *ᵥ z + q) (Sum.inl i)
    have hv_eq : vtop = A *ᵥ (y₀ - w) := by
      ext i
      simp only [vtop, q, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Sum.elim_inl,
        Matrix.mulVec_sub, Pi.sub_apply]
      have hrow : (borderedMatrix A b c 0 *ᵥ z) (Sum.inl i) = (A *ᵥ w) i := by
        simp [w, hb0, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      linarith
    have hw_ge : ∀ i, 1 ≤ w i := fun i ↦ by
      have hmul_nn : 0 ≤ ((-A⁻¹) *ᵥ vtop) i := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (by simp [hinv_le i j]) (hz.2.1 (Sum.inl j))
      have h1 : (-A⁻¹) *ᵥ vtop = w - y₀ := by
        rw [hv_eq, Matrix.neg_mulVec, Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec, neg_sub]
      have h1i := congr_fun h1 i
      simp only [Pi.sub_apply, y₀] at h1i
      linarith
    have hv_zero : vtop = 0 := funext fun i ↦
      (mul_eq_zero.mp (hz.2.2 (Sum.inl i))).resolve_left (by linarith [hw_ge i])
    have hw_eq : w = y₀ := by
      have h1 : A⁻¹ *ᵥ vtop = y₀ - w := by
        rw [hv_eq, Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
      rw [hv_zero, Matrix.mulVec_zero] at h1
      exact (sub_eq_zero.mp h1.symm).symm
    have hrow : (borderedMatrix A b c 0 *ᵥ z) (Sum.inr ()) = c ⬝ᵥ w := by
      simp [w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hbot := hz.2.1 (Sum.inr ())
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, q, Sum.elim_inr, hrow,
      hw_eq] at hbot
    linarith
  · by_cases hc0 : c = 0
    · refine not_isQMatrix_of_nonpos_row (i₀ := Sum.inr ()) ?_
      rintro (j | v) <;> simp [hc0]
    · intro hQ
      have hschur : c ⬝ᵥ (A⁻¹ *ᵥ b) = 0 :=
        ((det_borderedMatrix_eq_zero_iff hunit b c 0).mp hdet).symm
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ < 0 := by
        by_contra h; push Not at h
        exact hc0 (funext fun i ↦ le_antisymm (hc i) (h i))
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, b j₀ < 0 := by
        by_contra h; push Not at h
        exact hb0 (funext fun j ↦ le_antisymm (hb j) (h j))
      have hinv_i₀j₀ : A⁻¹ i₀ j₀ = 0 := by
        have hAb_nn : ∀ i, 0 ≤ (A⁻¹ *ᵥ b) i := fun i ↦ by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_nonneg fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hinv_le i j) (hb j)
        have hneg_sum : ∑ i : ι, (-(c i * (A⁻¹ *ᵥ b) i)) = 0 := by
          rw [Finset.sum_neg_distrib]
          simpa [dotProduct] using congr_arg Neg.neg hschur
        have hi₀_prod := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hc i) (hAb_nn i))).mp
          hneg_sum i₀ (Finset.mem_univ i₀)
        have hAb_i₀ : (A⁻¹ *ᵥ b) i₀ = 0 :=
          (mul_eq_zero.mp (by linarith)).resolve_left hi₀.ne
        have hj₀_prod := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg_of_nonpos_of_nonpos (hinv_le i₀ j) (hb j)).mp
          hAb_i₀ j₀ (Finset.mem_univ j₀)
        exact (mul_eq_zero.mp hj₀_prod).resolve_right hj₀.ne
      have hinv_j₀j₀ : A⁻¹ j₀ j₀ = 0 := by
        by_contra hne
        let ej : ι → ℝ := Pi.single j₀ (1 : ℝ)
        let u : ι → ℝ := (-A⁻¹) *ᵥ ej
        have hu_eq : ∀ k, u k = -A⁻¹ k j₀ := fun k ↦ by simp [u, ej, Matrix.mulVec_single]
        have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by
          rw [hu_eq]; exact neg_nonneg.mpr (hinv_le k j₀)
        have hu_j₀ : 0 < u j₀ := by
          rw [hu_eq]; exact neg_pos.mpr (lt_of_le_of_ne (hinv_le j₀ j₀) hne)
        have hu_i₀ : u i₀ = 0 := by simp [hu_eq, hinv_i₀j₀]
        have hAu : A *ᵥ u = -ej := by
          rw [show u = (-A⁻¹) *ᵥ ej from rfl, Matrix.neg_mulVec, Matrix.mulVec_neg,
            Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
        let s : Finset ι := Finset.univ.filter fun k ↦ u k ≠ 0
        have hs_ne : s.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hu_j₀.ne'⟩⟩
        have hs_univ : s ≠ Finset.univ := fun h ↦ by
          have hi₀_mem : i₀ ∈ s := h.symm ▸ Finset.mem_univ i₀
          exact (Finset.mem_filter.mp hi₀_mem).2 hu_i₀
        have hred : A.IsBlockReducible := by
          rw [Matrix.isBlockReducible_iff]
          refine ⟨s, hs_ne, hs_univ, fun r hr k hk ↦ ?_⟩
          have hur : u r = 0 := by
            by_contra hne'; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne'⟩)
          have hrj₀ : r ≠ j₀ := fun heq ↦ by rw [heq] at hur; linarith
          have hAur : (A *ᵥ u) r = 0 := by
            rw [hAu, Pi.neg_apply]; simp [ej, hrj₀]
          have hsum_eq : ∑ m ∈ s, A r m * u m = 0 := by
            rw [Matrix.mulVec, dotProduct] at hAur
            rw [← hAur]
            refine Finset.sum_subset (Finset.subset_univ s) fun m _ hms ↦ ?_
            have hum : u m = 0 := by
              by_contra hne'; exact hms (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne'⟩)
            simp [hum]
          have hneg_sum : ∑ m ∈ s, -(A r m * u m) = 0 := by
            rw [Finset.sum_neg_distrib, hsum_eq, neg_zero]
          have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦
            neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
              ((Matrix.isZMatrix_iff.mp hZ) (show r ≠ m from fun heq ↦ hr (heq ▸ hm)))
              (hu_nn m))).mp hneg_sum k hk
          exact (mul_eq_zero.mp (by linarith)).resolve_right (Finset.mem_filter.mp hk).2
        exact hA.isBlockIrreducible.not_isBlockReducible hred
      let y₀ : ι → ℝ := fun k ↦ if k = j₀ then -1 else 1
      let q : ι ⊕ Unit → ℝ := Sum.elim (A *ᵥ y₀) (fun _ ↦ 1)
      obtain ⟨z, hz⟩ := hQ.exists_isLCPSolution q
      rw [Complementarity.isLCPSolution_iff] at hz
      let w : ι → ℝ := fun k ↦ z (Sum.inl k)
      have hbot_pos : 0 < (-(borderedMatrix A b c 0) *ᵥ z + q) (Sum.inr ()) := by
        have hrow : (borderedMatrix A b c 0 *ᵥ z) (Sum.inr ()) = c ⬝ᵥ w := by
          simp [w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        have hcw : c ⬝ᵥ w ≤ 0 :=
          Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (hc k) (hz.1 (Sum.inl k))
        simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, q, Sum.elim_inr]
        linarith
      have hlam0 : z (Sum.inr ()) = 0 :=
        (mul_eq_zero.mp (hz.2.2 (Sum.inr ()))).resolve_right hbot_pos.ne'
      let vtop : ι → ℝ := fun k ↦ (-(borderedMatrix A b c 0) *ᵥ z + q) (Sum.inl k)
      have hv_eq : vtop = A *ᵥ (y₀ - w) := by
        ext k
        simp only [vtop, q, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Sum.elim_inl,
          Matrix.mulVec_sub, Pi.sub_apply]
        have hrow : (borderedMatrix A b c 0 *ᵥ z) (Sum.inl k) = (A *ᵥ w) k := by
          simp [w, hlam0, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        linarith
      have hw_repr : w = y₀ + (-A⁻¹) *ᵥ vtop := by
        have h1 : (-A⁻¹) *ᵥ vtop = w - y₀ := by
          rw [hv_eq, Matrix.neg_mulVec, Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec, neg_sub]
        ext k
        have := congr_fun h1 k
        simp only [Pi.sub_apply] at this
        simp only [Pi.add_apply]
        linarith
      have hv_off : ∀ k, k ≠ j₀ → vtop k = 0 := fun k hkj ↦ by
        have hmul_nn : 0 ≤ ((-A⁻¹) *ᵥ vtop) k := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_nonneg fun m _ ↦
            mul_nonneg (by simp [hinv_le k m]) (hz.2.1 (Sum.inl m))
        have hwk : 0 < w k := by
          have := congr_fun hw_repr k
          simp only [Pi.add_apply, y₀, hkj, ↓reduceIte] at this
          linarith
        exact (mul_eq_zero.mp (hz.2.2 (Sum.inl k))).resolve_left hwk.ne'
      have h1 := congr_fun hw_repr j₀
      simp only [Pi.add_apply, y₀, ite_true, Matrix.mulVec, dotProduct] at h1
      have hsum0 : ∑ k : ι, (-A⁻¹) j₀ k * vtop k = 0 := Finset.sum_eq_zero fun k _ ↦ by
        by_cases hkj : k = j₀
        · subst hkj; simp [hinv_j₀j₀]
        · simp [hv_off k hkj]
      linarith [hz.1 (Sum.inl j₀)]

/-- Theorem 4.13(3) (`\label{compl}`, `main.tex:718, 727-732`): if `M = borderedMatrix A b c 0` is
a singular $F_0$-matrix and `-M` is a $Q_0$-matrix, then `c = 0`. -/
theorem eq_zero_of_isQ0Matrix_neg_borderedMatrix {A : Matrix ι ι ℝ} (hA : IsN0Matrix A)
    {b c : ι → ℝ} (hb : ∀ i, b i ≤ 0) (hc : ∀ i, c i ≤ 0)
    (hdet : (borderedMatrix A b c 0).det = 0)
    (hQ0 : (-(borderedMatrix A b c 0)).IsQ0Matrix) : c = 0 := by
  obtain ⟨y, hy_ne, hy_nn, hy_le⟩ :=
    exists_nonneg_ne_zero_transpose_mulVec_nonpos_of_isQ0Matrix_of_not_isQMatrix hQ0
      (not_isQMatrix_neg_borderedMatrix hA hb hc hdet)
  let w : ι → ℝ := fun i ↦ y (Sum.inl i)
  let lam : ℝ := y (Sum.inr ())
  have htop : ∀ i, 0 ≤ (Aᵀ *ᵥ w + lam • c) i := fun i ↦ by
    have hi : ((-(borderedMatrix A b c 0))ᵀ *ᵥ y) (Sum.inl i) ≤ 0 := hy_le (Sum.inl i)
    rw [Matrix.transpose_neg, borderedMatrix_transpose, Matrix.neg_mulVec, Pi.neg_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hi
    simp only [borderedMatrix_inl_inl, borderedMatrix_inl_inr, Fintype.sum_unique] at hi
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, w, lam]
    linarith
  have hinv_le := hA.inv_nonpos
  have hAinvT : A⁻¹ᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      Matrix.transpose_one]
  have hw_le : ∀ i, w i ≤ 0 := fun i ↦ by
    have hmul_nn : 0 ≤ ((-A⁻¹ᵀ) *ᵥ (Aᵀ *ᵥ w + lam • c)) i := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by simp [hinv_le j i]) (htop j)
    have h1 : (-A⁻¹ᵀ) *ᵥ (Aᵀ *ᵥ w + lam • c) = -(w + lam • (A⁻¹ᵀ *ᵥ c)) := by
      rw [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAinvT, Matrix.one_mulVec,
        Matrix.mulVec_smul]
    have h1i := congr_fun h1 i
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1i
    have hAc_nn : 0 ≤ (A⁻¹ᵀ *ᵥ c) i := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hinv_le j i) (hc j)
    linarith [mul_nonneg (hy_nn (Sum.inr ())) hAc_nn]
  have hw_zero : w = 0 := funext fun i ↦ le_antisymm (hw_le i) (hy_nn (Sum.inl i))
  have hlam_pos : 0 < lam := lt_of_le_of_ne (hy_nn (Sum.inr ())) fun h0 ↦ hy_ne <| by
    ext k
    cases k with
    | inl i => exact congr_fun hw_zero i
    | inr u => cases u; exact h0.symm
  ext i
  have hci := htop i
  simp only [hw_zero, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add,
    Pi.smul_apply, smul_eq_mul] at hci
  exact le_antisymm (hc i) (nonneg_of_mul_nonneg_right hci hlam_pos)

/-- The $3 \times 3$ matrix of Example 4.15 (`main.tex:741-748`). -/
def example4_15Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -1, -1], ![-1, 0, -1], ![0, 0, 0]]

/-- Definitional expansion of `example4_15Matrix`. -/
theorem example4_15Matrix_def :
    example4_15Matrix = ![![(0 : ℝ), -1, -1], ![-1, 0, -1], ![0, 0, 0]] := by
  rfl

/-- Example 4.15 (`main.tex:741-748`): `example4_15Matrix` is a singular $F_0$-matrix with zero
last row, `x₀ = ![1, 1, 0]` is feasible for `LCP(-M, ![-1, 1, 1])`, yet no solution exists,
showing that `-M` is not a $Q_0$-matrix (so the converse of Theorem 4.13(3) fails). -/
theorem example4_15_properties :
    IsF0Matrix example4_15Matrix ∧
    example4_15Matrix.det = 0 ∧
    (∀ j : Fin 3, example4_15Matrix 2 j = 0) ∧
    Complementarity.IsLCPFeasible (-example4_15Matrix) ![-1, 1, 1] ![1, 1, 0] ∧
    (¬ ∃ u : Fin 3 → ℝ, Complementarity.IsLCPSolution (-example4_15Matrix) ![-1, 1, 1] u) ∧
    ¬ (-example4_15Matrix).IsQ0Matrix := by
  have hZ : example4_15Matrix.IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [example4_15Matrix]
  have hdiag : ∀ i : Fin 3, 0 ≤ example4_15Matrix i i := fun i ↦ by
    fin_cases i <;> simp [example4_15Matrix]
  have hF0 : IsF0Matrix example4_15Matrix := by
    rw [isF0Matrix_iff]
    refine ⟨by simp, hZ,
      fun s hs ↦ isMMatrix_of_card_le_one (by simpa using hs)
        (fun i ↦ by rw [principalSubmatrix_apply]; exact hdiag i.1),
      ⟨{0, 1}, by decide, ?_⟩⟩
    rw [isN0Matrix_iff]
    refine ⟨principalSubmatrix_isZMatrix hZ {0, 1}, ?_, fun t ht ↦ ?_⟩
    · let e : Fin 2 ≃ ({0, 1} : Finset (Fin 3)) :=
        { toFun := fun k ↦ if k = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
          invFun := fun k ↦ if k.1 = 0 then 0 else 1
          left_inv := fun k ↦ by fin_cases k <;> rfl
          right_inv := fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp at hk ⊢ }
      rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, principalSubmatrix_apply]
      simp [e, example4_15Matrix]
    · have hlt : t.card < 2 := by
        have hle := Finset.card_le_univ t
        have hne : t.card ≠ Fintype.card ({0, 1} : Finset (Fin 3)) := fun h ↦
          ht (Finset.eq_univ_of_card t h)
        have h2 : Fintype.card ({0, 1} : Finset (Fin 3)) = 2 := by decide
        omega
      exact isMMatrix_of_card_le_one (by simpa using Nat.lt_succ_iff.mp hlt)
        (fun i ↦ by rw [principalSubmatrix_apply, principalSubmatrix_apply]; exact hdiag i.1.1)
  have hdet0 : example4_15Matrix.det = 0 := by
    rw [Matrix.det_fin_three]; simp [example4_15Matrix]
  have hrow2 : ∀ j : Fin 3, example4_15Matrix 2 j = 0 := fun j ↦ by
    fin_cases j <;> simp [example4_15Matrix]
  have hfeas : Complementarity.IsLCPFeasible (-example4_15Matrix) ![-1, 1, 1] ![1, 1, 0] := by
    rw [Complementarity.isLCPFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
    rw [Matrix.neg_mulVec]
    fin_cases i <;>
      simp [example4_15Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnosol : ¬ ∃ u : Fin 3 → ℝ,
      Complementarity.IsLCPSolution (-example4_15Matrix) ![-1, 1, 1] u := by
    rintro ⟨u, hu⟩
    rw [Complementarity.isLCPSolution_iff] at hu
    have hv0 : 0 ≤ u 1 + u 2 - 1 := by
      have h := hu.2.1 0
      rw [Matrix.neg_mulVec] at h
      simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        example4_15Matrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      linarith
    have hc1 : u 1 * (u 0 + u 2 + 1) = 0 := by
      have h := hu.2.2 1
      rw [Matrix.neg_mulVec] at h
      simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        example4_15Matrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      linarith
    have hu2 : u 2 = 0 := by
      have h := hu.2.2 2
      rw [Matrix.neg_mulVec] at h
      simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        example4_15Matrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      linarith
    nlinarith [hu.1 0]
  exact ⟨hF0, hdet0, hrow2, hfeas, hnosol, fun hQ0 ↦ hnosol (hQ0.exists_isLCPSolution hfeas)⟩

/-- Explicit solution witness for the general bordered form of Lemma 4.16 (`main.tex:752-777`):
for any bordered matrix `M = borderedMatrix A b c 0` with invertible `A`, `A⁻¹ ≤ 0`, and `c ≤ 0`,
`v = (A⁻¹ *ᵥ p, 0)` solves `LCP(-M, (p, qₙ))` whenever `p ≤ 0` and `0 ≤ qₙ`. -/
theorem isLCPSolution_neg_borderedMatrix_of_nonpos {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (hinv : ∀ i j, A⁻¹ i j ≤ 0) (b : ι → ℝ) {c : ι → ℝ} (hc : ∀ i, c i ≤ 0)
    {p : ι → ℝ} (hp : ∀ i, p i ≤ 0) {qₙ : ℝ} (hqₙ : 0 ≤ qₙ) :
    Complementarity.IsLCPSolution (-(borderedMatrix A b c 0)) (Sum.elim p fun _ ↦ qₙ)
      (Sum.elim (A⁻¹ *ᵥ p) fun _ ↦ 0) := by
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  let v : ι ⊕ Unit → ℝ := Sum.elim (A⁻¹ *ᵥ p) fun _ ↦ 0
  let q : ι ⊕ Unit → ℝ := Sum.elim p fun _ ↦ qₙ
  have hv_nn : ∀ i, 0 ≤ (A⁻¹ *ᵥ p) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hinv i j) (hp j)
  have htop : ∀ i, (-(borderedMatrix A b c 0) *ᵥ v + q) (Sum.inl i) = 0 := fun i ↦ by
    have hAp : (A *ᵥ (A⁻¹ *ᵥ p)) i = p i := by
      rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
    have hrow : (borderedMatrix A b c 0 *ᵥ v) (Sum.inl i) = (A *ᵥ (A⁻¹ *ᵥ p)) i := by
      simp [v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, q, Sum.elim_inl]
    linarith
  have hbot : 0 ≤ (-(borderedMatrix A b c 0) *ᵥ v + q) (Sum.inr ()) := by
    have hrow : (borderedMatrix A b c 0 *ᵥ v) (Sum.inr ()) = c ⬝ᵥ (A⁻¹ *ᵥ p) := by
      simp [v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hcp : c ⬝ᵥ (A⁻¹ *ᵥ p) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hc j) (hv_nn j)
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, q, Sum.elim_inr]
    linarith
  rw [Complementarity.isLCPSolution_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | u)
    · exact hv_nn i
    · simp
  · rintro (i | u)
    · rw [htop i]
    · cases u; exact hbot
  · rintro (i | u)
    · rw [htop i, mul_zero]
    · cases u; simp

/-- General bordered form of Lemma 4.16 (`main.tex:752-777`): for any bordered matrix
`M = borderedMatrix A b c 0` with `A` an $N_0$-matrix and `c ≤ 0` (covering both reducible
cases `c = 0` and `b = 0` as well as irreducible singular $F_0$-matrices), `LCP(-M, (p, qₙ))`
has a solution whenever `p ≤ 0` and `0 ≤ qₙ`. -/
theorem exists_isLCPSolution_neg_borderedMatrix {A : Matrix ι ι ℝ}
    (hA : IsN0Matrix A) (b : ι → ℝ) {c : ι → ℝ} (hc : ∀ i, c i ≤ 0)
    {p : ι → ℝ} (hp : ∀ i, p i ≤ 0) {qₙ : ℝ} (hqₙ : 0 ≤ qₙ) :
    ∃ v : ι ⊕ Unit → ℝ,
      Complementarity.IsLCPSolution (-(borderedMatrix A b c 0)) (Sum.elim p fun _ ↦ qₙ) v :=
  ⟨Sum.elim (A⁻¹ *ᵥ p) fun _ ↦ 0,
    isLCPSolution_neg_borderedMatrix_of_nonpos hA.isUnit hA.inv_nonpos b hc hp hqₙ⟩

/-- Explicit solution witness for Lemma 4.16 (`main.tex:752-777`) in the reducible block form
`borderedMatrix A b 0 0` (`main.tex:756-760`). -/
theorem isLCPSolution_neg_borderedMatrix_of_reducible {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (hinv : ∀ i j, A⁻¹ i j ≤ 0) (b : ι → ℝ) {p : ι → ℝ} (hp : ∀ i, p i ≤ 0)
    {qₙ : ℝ} (hqₙ : 0 ≤ qₙ) :
    Complementarity.IsLCPSolution (-(borderedMatrix A b 0 0)) (Sum.elim p fun _ ↦ qₙ)
      (Sum.elim (A⁻¹ *ᵥ p) fun _ ↦ 0) :=
  isLCPSolution_neg_borderedMatrix_of_nonpos hA hinv b (fun _ ↦ le_refl 0) hp hqₙ

/-- Lemma 4.16 (`main.tex:752-777`): for a singular reducible $F_0$-matrix
`M = borderedMatrix A b 0 0` with `A` an $N_0$-matrix, `LCP(-M, (p, qₙ))` has a solution whenever
`p ≤ 0` and `0 ≤ qₙ`. -/
theorem exists_isLCPSolution_neg_borderedMatrix_of_reducible {A : Matrix ι ι ℝ}
    (hA : IsN0Matrix A) (b : ι → ℝ) {p : ι → ℝ} (hp : ∀ i, p i ≤ 0) {qₙ : ℝ} (hqₙ : 0 ≤ qₙ) :
    ∃ v : ι ⊕ Unit → ℝ,
      Complementarity.IsLCPSolution (-(borderedMatrix A b 0 0)) (Sum.elim p fun _ ↦ qₙ) v :=
  exists_isLCPSolution_neg_borderedMatrix hA b (fun _ ↦ le_refl 0) hp hqₙ

end ComplementarityProperties

end Papers.arxiv_2305_05547
