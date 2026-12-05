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

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2305_05547.Defs
public import Papers.arxiv_2305_05547.SurveyBasic
public import Papers.arxiv_2305_05547.SurveyClasses

/-!
# Group Inverses of Singular $F_0$-Matrices (`arXiv:2305.05547`, Sections 3 and 4.1)

This module formalizes the generalized-inverse preliminaries of Section 3 (`main.tex:274-278`) and
the group-inverse results of Section 4.1 (`main.tex:294-450`) of Samir Mondal and K. C. Sivakumar,
*"A short survey of $Z$-matrices and new results on the subclass of $F_0$-matrices"*
(`arXiv:2305.05547v1`), including:

- Group-inverse and Moore–Penrose full-rank factorization preliminaries (`main.tex:275-278`);
- Simultaneous permutation equivariance for `pinv`, `IsZMatrix`, `IsN0Matrix`, and bordered
  representations of $F_0$-matrices (`main.tex:296-299`);
- The introductory $3 \times 3$ singular $F_0$-matrix example and bordered singularity criterion
  (`main.tex:300-315`);
- Theorem 4.1 (`\label{singularf0}`, `main.tex:319-353`): rank, existence of the group inverse, and
  entrywise nonpositivity of $M^\#$ in the reducible case;
- Lemma 4.2 (`\label{aux}`, `main.tex:359-385`) and Theorem 4.3 (`\label{3x3groupinv}`,
  `main.tex:387-450`): four-form classification of $2 \times 2$ $N_0$-matrices, irreducible
  bordered case reduction, and entrywise nonpositivity of $M^\#$ for every singular $3 \times 3$
  $F_0$-matrix.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2305_05547

/-! ### 1. Section 3 Preliminaries: Group and Moore–Penrose Inverses -/

section Section3Preliminaries

/-- A nonzero nilpotent element in a ring does not have a group inverse (`main.tex:275`). -/
theorem not_isGroupInvertible_of_isNilpotent_ne_zero {A : Type*} [Ring A] {a : A}
    (hne : a ≠ 0) (hnil : IsNilpotent a) : ¬ IsGroupInvertible a := by
  rintro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := hnil
  have hx0 : x = 0 := hx.unique (IsDrazinInverseOf.zero_of_pow_eq_zero hk)
  have h1 : a ^ 1 * x * a = a ^ 1 := hx.pow_mul_self
  rw [pow_one, hx0, mul_zero, zero_mul] at h1
  exact hne h1.symm

/-- A nonzero matrix with `A ^ 2 = 0` does not have a group inverse (`main.tex:275`). -/
theorem not_isGroupInvertible_of_pow_two_eq_zero {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {A : Matrix ι ι R} (hne : A ≠ 0) (hsq : A ^ 2 = 0) :
    ¬ IsGroupInvertible A :=
  not_isGroupInvertible_of_isNilpotent_ne_zero hne ⟨2, hsq⟩

/-- An idempotent matrix is group-invertible with group inverse equal to itself (`main.tex:275`). -/
theorem drazinInverse_eq_self_of_isIdempotentElem {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {A : Matrix ι ι R} (hA : IsIdempotentElem A) :
    IsGroupInvertible A ∧ drazinInverse A = A :=
  ⟨hA.isGroupInvertible, hA.drazinInverse_eq_self⟩

/-- Real full-rank factorization formula for the Moore–Penrose inverse (`main.tex:277`):
if `A = F * G` with `F` of full column rank and `G` of full row rank, then
`A.pinv = Gᵀ * (G * Gᵀ)⁻¹ * (Fᵀ * F)⁻¹ * Fᵀ = G.pinv * F.pinv`. -/
theorem pinv_eq_of_full_rank_mul {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq k] {A : Matrix m n ℝ} {F : Matrix m k ℝ} {G : Matrix k n ℝ}
    (hA : A = F * G) (hF : F.rank = Fintype.card k) (hG : G.rank = Fintype.card k) :
    A.pinv = Gᵀ * (G * Gᵀ)⁻¹ * (Fᵀ * F)⁻¹ * Fᵀ ∧ A.pinv = G.pinv * F.pinv := by
  have hMP := Matrix.isMoorePenroseInverse_of_full_rank_mul hA hF hG
  have hpinv : A.pinv = Gᵀ * (G * Gᵀ)⁻¹ * (Fᵀ * F)⁻¹ * Fᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP
  have hFinj : Function.Injective F.mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective F).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card F).mpr hF)
  have hGinj : Function.Injective G.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective G).mp
      ((Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card G).mpr hG)
  have hFpinv : F.pinv = (Fᵀ * F)⁻¹ * Fᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hFinj
  have hGpinv : G.pinv = Gᵀ * (G * Gᵀ)⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hGinj
  refine ⟨hpinv, ?_⟩
  rw [hpinv, hGpinv, hFpinv]
  simp only [Matrix.mul_assoc]

/-- Full-rank factorization formula for the group inverse (`main.tex:277`): if `A = F * G` and
`G * F` is invertible, then `F * ((G * F)⁻¹ ^ 2) * G` is the group inverse of `A`. -/
theorem isDrazinInverseOf_one_of_mul_isUnit {n k R : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] [CommRing R] {A : Matrix n n R} {F : Matrix n k R}
    {G : Matrix k n R} (hA : A = F * G) (hGF : IsUnit (G * F)) :
    IsDrazinInverseOf A (F * ((G * F)⁻¹ ^ 2) * G) 1 := by
  subst hA
  have hdet : IsUnit (G * F).det := (Matrix.isUnit_iff_isUnit_det _).mp hGF
  have hmul : (G * F) * (G * F)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hmul' : (G * F)⁻¹ * (G * F) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hAX : (F * G) * (F * ((G * F)⁻¹ ^ 2) * G) = F * (G * F)⁻¹ * G := by
    rw [sq]
    calc (F * G) * (F * ((G * F)⁻¹ * (G * F)⁻¹) * G)
        = F * ((G * F) * (G * F)⁻¹) * (G * F)⁻¹ * G := by simp only [Matrix.mul_assoc]
      _ = F * (G * F)⁻¹ * G := by rw [hmul, Matrix.mul_one]
  have hXA : (F * ((G * F)⁻¹ ^ 2) * G) * (F * G) = F * (G * F)⁻¹ * G := by
    rw [sq]
    calc (F * ((G * F)⁻¹ * (G * F)⁻¹) * G) * (F * G)
        = F * (G * F)⁻¹ * ((G * F)⁻¹ * (G * F)) * G := by simp only [Matrix.mul_assoc]
      _ = F * (G * F)⁻¹ * G := by rw [hmul', Matrix.mul_one]
  rw [Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
  refine ⟨?_, ?_, hAX.trans hXA.symm⟩
  · calc (F * G) * (F * ((G * F)⁻¹ ^ 2) * G) * (F * G)
        = (F * (G * F)⁻¹ * G) * (F * G) := by rw [hAX]
      _ = F * ((G * F)⁻¹ * (G * F)) * G := by simp only [Matrix.mul_assoc]
      _ = F * G := by rw [hmul', Matrix.mul_one]
  · calc (F * ((G * F)⁻¹ ^ 2) * G) * (F * G) * (F * ((G * F)⁻¹ ^ 2) * G)
        = (F * (G * F)⁻¹ * G) * (F * ((G * F)⁻¹ ^ 2) * G) := by rw [hXA]
      _ = F * ((G * F)⁻¹ * (G * F)) * ((G * F)⁻¹ ^ 2) * G := by simp only [Matrix.mul_assoc]
      _ = F * ((G * F)⁻¹ ^ 2) * G := by rw [hmul', Matrix.mul_one]

/-- Consequence of `isDrazinInverseOf_one_of_mul_isUnit`: `A` is group-invertible with
`drazinInverse A = F * ((G * F)⁻¹ ^ 2) * G`. -/
theorem drazinInverse_eq_of_mul_isUnit {n k R : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] [CommRing R] {A : Matrix n n R} {F : Matrix n k R}
    {G : Matrix k n R} (hA : A = F * G) (hGF : IsUnit (G * F)) :
    IsGroupInvertible A ∧ drazinInverse A = F * ((G * F)⁻¹ ^ 2) * G := by
  have hD := isDrazinInverseOf_one_of_mul_isUnit hA hGF
  exact ⟨⟨_, hD⟩, hD.eq_drazinInverse.symm⟩

/-- Necessary and sufficient condition for group invertibility via a full-rank factorization
(`main.tex:277`): if `A = F * G` with `F.rank = Fintype.card k` and `G.rank = Fintype.card k`,
then `IsGroupInvertible A ↔ IsUnit (G * F)`. -/
theorem isGroupInvertible_iff_isUnit_mul_of_full_rank {n k K : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] [Field K] {A : Matrix n n K} {F : Matrix n k K}
    {G : Matrix k n K} (hA : A = F * G) (hF : F.rank = Fintype.card k)
    (hG : G.rank = Fintype.card k) :
    IsGroupInvertible A ↔ IsUnit (G * F) := by
  constructor
  · intro hgrp
    have hArank : A.rank = Fintype.card k := by
      have h1 : A.rank ≤ Fintype.card k := by
        rw [hA]
        exact (Matrix.rank_mul_le_left F G).trans F.rank_le_card_width
      have h2 : Fintype.card k ≤ A.rank := by
        have h := Matrix.rank_add_rank_le_card_add_rank_mul F G
        rw [hF, hG, ← hA] at h
        omega
      exact le_antisymm h1 h2
    have hA2 : (A * A).rank = Fintype.card k := by
      rw [Matrix.IsGroupInvertible.rank_mul_self hgrp, hArank]
    have hGFrank : (G * F).rank = Fintype.card k := by
      refine le_antisymm (G * F).rank_le_card_height ?_
      calc Fintype.card k = (A * A).rank := hA2.symm
        _ = (F * (G * F) * G).rank := by rw [hA]; simp only [Matrix.mul_assoc]
        _ ≤ (F * (G * F)).rank := Matrix.rank_mul_le_left (F * (G * F)) G
        _ ≤ (G * F).rank := Matrix.rank_mul_le_right F (G * F)
    have hker : LinearMap.ker (G * F).mulVecLin = ⊥ := by
      have hnull := LinearMap.finrank_range_add_finrank_ker (G * F).mulVecLin
      rw [Module.finrank_pi, ← Matrix.rank, hGFrank] at hnull
      exact Submodule.finrank_eq_zero.mp (by omega)
    exact Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hker)
  · intro hGF
    exact (drazinInverse_eq_of_mul_isUnit hA hGF).1

end Section3Preliminaries

/-! ### 2. Permutation Equivariance and Bordered Representations -/

section PermutationEquivariance

/-- Simultaneous permutation conjugation commutes with the Moore–Penrose pseudoinverse. -/
theorem pinv_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (M.submatrix e e).pinv = M.pinv.submatrix e e := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hMP := Matrix.isMoorePenroseInverse_pinv M
  have h1 : (M.submatrix e e) * (M.pinv.submatrix e e) = (M * M.pinv).submatrix e e :=
    Matrix.submatrix_mul_equiv M M.pinv e e e
  have h2 : (M.pinv.submatrix e e) * (M.submatrix e e) = (M.pinv * M).submatrix e e :=
    Matrix.submatrix_mul_equiv M.pinv M e e e
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, Matrix.submatrix_mul_equiv (M * M.pinv) M e e e, hMP.1]
  · rw [h2, Matrix.submatrix_mul_equiv (M.pinv * M) M.pinv e e e, hMP.2.1]
  · rw [h1]
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simpa [Matrix.conjTranspose_apply] using hMP.2.2.1.apply (e i) (e j)
  · rw [h2]
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simpa [Matrix.conjTranspose_apply] using hMP.2.2.2.apply (e i) (e j)

/-- Simultaneous permutation preserves and reflects `IsZMatrix`. -/
theorem isZMatrix_submatrix_equiv_iff {ι κ R : Type*} [LE R] [Zero R]
    {M : Matrix ι ι R} (e : κ ≃ ι) :
    (M.submatrix e e).IsZMatrix ↔ M.IsZMatrix := by
  rw [Matrix.isZMatrix_iff, Matrix.isZMatrix_iff]
  constructor
  · intro h i j hij
    have h' : e.symm i ≠ e.symm j := fun heq ↦ hij (e.symm.injective heq)
    simpa using h h'
  · intro h i j hij
    exact h (fun heq ↦ hij (e.injective heq))

private lemma isN0Matrix_of_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (e : κ ≃ ι)
    (hA : IsN0Matrix (A.submatrix e e)) : IsN0Matrix A := by
  obtain ⟨hZ, hdet, hsub⟩ := isN0Matrix_iff.mp hA
  rw [isN0Matrix_iff]
  refine ⟨(isZMatrix_submatrix_equiv_iff e).mp hZ, ?_, fun s hs ↦ ?_⟩
  · rwa [Matrix.det_submatrix_equiv_self] at hdet
  · let t : Finset κ := s.map e.symm.toEmbedding
    have ht : t ≠ Finset.univ := by
      intro huniv
      apply hs
      ext i
      simp only [Finset.mem_univ, iff_true]
      have hm : e.symm i ∈ t := huniv ▸ Finset.mem_univ (e.symm i)
      rcases Finset.mem_map.mp hm with ⟨j, hj, hje⟩
      rwa [e.symm.injective hje] at hj
    let f : s ≃ t :=
      { toFun := fun x ↦ ⟨e.symm x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨e y.1, by
          rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxe⟩
          have : e y.1 = x := by rw [← hxe]; exact e.apply_symm_apply x
          rwa [this]⟩
        left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1) }
    have heq : principalSubmatrix A s =
        (principalSubmatrix (A.submatrix e e) t).submatrix f f := by
      ext a b
      simp [f]
    rw [heq, Matrix.isMMatrix_submatrix_equiv_iff]
    exact hsub t ht

/-- Simultaneous permutation preserves and reflects `IsN0Matrix`. -/
theorem isN0Matrix_submatrix_equiv_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (e : κ ≃ ι) :
    IsN0Matrix (A.submatrix e e) ↔ IsN0Matrix A := by
  refine ⟨isN0Matrix_of_submatrix_equiv e, fun hA ↦ ?_⟩
  have hsub : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j; simp
  exact isN0Matrix_of_submatrix_equiv e.symm (hsub.symm ▸ hA)

/-- Every $F_0$-matrix is permutationally similar to a bordered matrix
`borderedMatrix A b c d` where `A` is an $N_0$-matrix, `b ≤ 0`, `c ≤ 0`, and `0 ≤ d`
(`main.tex:296-299`). -/
theorem exists_bordered_equiv_of_isF0Matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsF0Matrix M) :
    ∃ (s : Finset ι) (e : s ⊕ Unit ≃ ι) (b c : s → ℝ) (d : ℝ),
      s.card = Fintype.card ι - 1 ∧
      M.submatrix e e = borderedMatrix (principalSubmatrix M s) b c d ∧
      IsN0Matrix (principalSubmatrix M s) ∧
      (∀ i, b i ≤ 0) ∧ (∀ i, c i ≤ 0) ∧ 0 ≤ d := by
  obtain ⟨k, e, A, b, c, d, hsub, rfl, hN0, hb, hc, hd⟩ := isF0Matrix_exists_borderedMatrix hM
  exact ⟨{k}ᶜ, e, b, c, d, by rw [Finset.card_compl, Finset.card_singleton],
    hsub, hN0, hb, hc, hd⟩

/-- Every $3 \times 3$ $F_0$-matrix is permutationally similar to `borderedMatrix A b c d`
on `Fin 2 ⊕ Unit` with `IsN0Matrix A`, `b ≤ 0`, `c ≤ 0`, `0 ≤ d`. -/
theorem exists_bordered_fin_two_equiv_of_isF0Matrix {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsF0Matrix M) :
    ∃ (e : Fin 2 ⊕ Unit ≃ Fin 3) (A : Matrix (Fin 2) (Fin 2) ℝ) (b c : Fin 2 → ℝ) (d : ℝ),
      M.submatrix e e = borderedMatrix A b c d ∧
      IsN0Matrix A ∧ (∀ i, b i ≤ 0) ∧ (∀ i, c i ≤ 0) ∧ 0 ≤ d := by
  obtain ⟨s, e₁, b₁, c₁, d, hscard, hsub, hN0, hb, hc, hd⟩ :=
    exists_bordered_equiv_of_isF0Matrix hM
  have hs2 : Fintype.card s = 2 := by
    rw [Fintype.card_coe, hscard]
    simp
  let f : Fin 2 ≃ s := (Fintype.equivFinOfCardEq hs2).symm
  let e : Fin 2 ⊕ Unit ≃ Fin 3 := (Equiv.sumCongr f (Equiv.refl Unit)).trans e₁
  let A : Matrix (Fin 2) (Fin 2) ℝ := (principalSubmatrix M s).submatrix f f
  refine ⟨e, A, b₁ ∘ f, c₁ ∘ f, d, ?_, (isN0Matrix_submatrix_equiv_iff f).mpr hN0,
    fun i ↦ hb (f i), fun i ↦ hc (f i), hd⟩
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simpa [e, A] using congr_fun₂ hsub (Sum.inl (f i)) (Sum.inl (f j))
  · simpa [e] using congr_fun₂ hsub (Sum.inl (f i)) (Sum.inr ())
  · simpa [e] using congr_fun₂ hsub (Sum.inr ()) (Sum.inl (f j))
  · simpa [e] using congr_fun₂ hsub (Sum.inr ()) (Sum.inr ())

/-- A $3 \times 3$ $Z$-matrix with nonnegative diagonal entries whose leading $2 \times 2$
principal submatrix has negative determinant is an $F_0$-matrix. -/
theorem isF0Matrix_fin_three_of_leading_two {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hZ : M.IsZMatrix) (hdiag : ∀ i, 0 ≤ M i i)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 < 0) : IsF0Matrix M := by
  rw [isF0Matrix_iff]
  refine ⟨by simp, hZ, fun s hs ↦ ?_, ⟨{0, 1}, by decide, ?_⟩⟩
  · exact isMMatrix_of_card_le_one (by simpa [Fintype.card_coe] using hs) fun i ↦ by
      rw [principalSubmatrix_apply]; exact hdiag i.1
  · rw [isN0Matrix_iff]
    refine ⟨principalSubmatrix_isZMatrix hZ {0, 1}, ?_, ?_⟩
    · let e : Fin 2 ≃ ({0, 1} : Finset (Fin 3)) :=
        { toFun := fun i ↦ if i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
          invFun := fun x ↦ if x.1 = 0 then 0 else 1
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun ⟨x, hx⟩ ↦ by
            fin_cases x
            · rfl
            · rfl
            · exact absurd hx (by decide) }
      rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
      simpa [e] using hdet
    · intro t ht
      have hcard : Fintype.card t ≤ 1 := by
        rw [Fintype.card_coe]
        have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ht)
        have hc2 : (Finset.univ : Finset ({0, 1} : Finset (Fin 3))).card = 2 := by decide
        omega
      exact isMMatrix_of_card_le_one hcard fun i ↦ by
        simp only [principalSubmatrix_apply]; exact hdiag i.1.1

end PermutationEquivariance

/-! ### 3. Section 4.1 Introductory Example & Bordered Singularity Criterion -/

section IntroExampleAndBorderedDet

/-- The introductory $3 \times 3$ singular $F_0$-matrix of Section 4.1 (`main.tex:303-307`). -/
def section4IntroExample : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -1, -1], ![-1, 0, 0], ![-1, 0, 0]]

/-- Definitional expansion of `section4IntroExample`. -/
theorem section4IntroExample_def :
    section4IntroExample = ![![(0 : ℝ), -1, -1], ![-1, 0, 0], ![-1, 0, 0]] := by
  rfl

/-- `section4IntroExample` is an $F_0$-matrix (`main.tex:307`). -/
theorem isF0Matrix_section4IntroExample : IsF0Matrix section4IntroExample := by
  refine isF0Matrix_fin_three_of_leading_two ?_ ?_ (by norm_num [section4IntroExample_def])
  · rw [Matrix.isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [section4IntroExample_def]
  · intro i
    fin_cases i <;> norm_num [section4IntroExample_def]

/-- `section4IntroExample` is singular (`main.tex:307`). -/
theorem det_section4IntroExample : section4IntroExample.det = 0 := by
  rw [Matrix.det_fin_three]
  norm_num [section4IntroExample_def]

/-- `section4IntroExample` is group-invertible with `drazinInverse M = (1 / 2) • M`, which is a
$Z$-matrix with all diagonal entries equal to `0` (`main.tex:307`). -/
theorem drazinInverse_section4IntroExample :
    IsGroupInvertible section4IntroExample ∧
      drazinInverse section4IntroExample = (1 / 2 : ℝ) • section4IntroExample ∧
      (drazinInverse section4IntroExample).IsZMatrix ∧
      ∀ i : Fin 3, drazinInverse section4IntroExample i i = 0 := by
  set M := section4IntroExample
  set X : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • M
  have hD : IsDrazinInverseOf M X 1 := by
    rw [Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
    refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j
      simp only [X, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [M, section4IntroExample_def]
  have hgrp : IsGroupInvertible M := ⟨X, hD⟩
  have heq : drazinInverse M = X := hD.eq_drazinInverse.symm
  refine ⟨hgrp, heq, ?_, ?_⟩
  · rw [heq, Matrix.isZMatrix_iff]
    intro i j hij
    simp only [X, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp_all [M, section4IntroExample_def]
  · intro i
    rw [heq]
    simp only [X, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> norm_num [M, section4IntroExample_def]

/-- Singularity criterion for a bordered $F_0$-matrix (`main.tex:311-315`): if `A` is invertible
with `A⁻¹ ≤ 0`, `b ≤ 0`, `c ≤ 0`, and `0 ≤ d`, then `borderedMatrix A b c d` is singular if and
only if `d = 0` and `c ⬝ᵥ (A⁻¹ *ᵥ b) = 0`. -/
theorem eq_zero_of_det_borderedMatrix_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAu : IsUnit A) (hAinv : ∀ i j, A⁻¹ i j ≤ 0)
    {b c : ι → ℝ} (hb : ∀ i, b i ≤ 0) (hc : ∀ i, c i ≤ 0) {d : ℝ} (hd : 0 ≤ d) :
    (borderedMatrix A b c d).det = 0 ↔ d = 0 ∧ c ⬝ᵥ (A⁻¹ *ᵥ b) = 0 := by
  rw [det_borderedMatrix_eq hAu b c d]
  have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hAu)
  have hAb_nonneg : ∀ i, 0 ≤ (A⁻¹ *ᵥ b) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hAinv i j) (hb j)
  have hcAb_nonpos : c ⬝ᵥ (A⁻¹ *ᵥ b) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hc i) (hAb_nonneg i)
  constructor
  · intro h
    have hsub : d - c ⬝ᵥ (A⁻¹ *ᵥ b) = 0 := (mul_eq_zero.mp h).resolve_left hdet_ne
    constructor <;> linarith
  · rintro ⟨rfl, h0⟩
    simp [h0]

end IntroExampleAndBorderedDet

/-! ### 4. Theorem 4.1 (`\label{singularf0}`, `main.tex:319-353`) -/

section Theorem4_1

/-- Theorem 4.1(1) (`main.tex:321, 326`): a singular bordered matrix with invertible leading
principal submatrix `A` has rank `Fintype.card ι`. -/
theorem rank_borderedMatrix_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAu : IsUnit A) {b c : ι → ℝ} {d : ℝ}
    (hdet : (borderedMatrix A b c d).det = 0) :
    (borderedMatrix A b c d).rank = Fintype.card ι := by
  have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hAu)
  have hschur0 : d - c ⬝ᵥ (A⁻¹ *ᵥ b) = 0 := by
    rw [det_borderedMatrix_eq hAu b c d] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left hdet_ne
  rw [borderedMatrix_def, Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ _ _ _ hAu]
  have hS : (Matrix.of fun (_ _ : Unit) ↦ d) -
      (Matrix.of fun (_ : Unit) j ↦ c j) * A⁻¹ * (Matrix.of fun i (_ : Unit) ↦ b i) = 0 := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.zero_apply,
      Finset.sum_mul]
    have heq : ∑ i : ι, ∑ j : ι, c j * A⁻¹ j i * b i = c ⬝ᵥ (A⁻¹ *ᵥ b) := by
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [heq, hschur0]
  rw [hS, Matrix.rank_zero, add_zero]

/-- Theorem 4.1(2) (`main.tex:322, 327-343`): every singular bordered matrix
`borderedMatrix A b c 0` with `IsUnit A`, `A⁻¹ ≤ 0`, `b ≤ 0`, `c ≤ 0` is group-invertible,
proved via the full-rank factorization `M = F * G` and the Sherman–Morrison formula. -/
theorem isGroupInvertible_borderedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAu : IsUnit A) (hAinv : ∀ i j, A⁻¹ i j ≤ 0)
    {b c : ι → ℝ} (hb : ∀ i, b i ≤ 0) (hc : ∀ i, c i ≤ 0)
    (hzero : c ⬝ᵥ (A⁻¹ *ᵥ b) = 0) :
    IsGroupInvertible (borderedMatrix A b c 0) := by
  let g : ι → ℝ := A⁻¹ *ᵥ b
  let F : Matrix (ι ⊕ Unit) ι ℝ :=
    Matrix.of fun r j ↦ Sum.elim (fun i ↦ A i j) (fun _ ↦ c j) r
  let G : Matrix ι (ι ⊕ Unit) ℝ :=
    Matrix.of fun i s ↦ Sum.elim (fun j ↦ (1 : Matrix ι ι ℝ) i j) (fun _ ↦ g i) s
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hAu
  have hAg : A *ᵥ g = b := by
    dsimp only [g]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mulVec]
  have hFG : borderedMatrix A b c 0 = F * G := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp [F, G, Matrix.mul_apply, Matrix.one_apply]
    · simp only [borderedMatrix_inl_inr, Matrix.mul_apply, F, G, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr]
      exact (congr_fun hAg i).symm
    · simp [F, G, Matrix.mul_apply, Matrix.one_apply]
    · simp only [borderedMatrix_inr_inr, Matrix.mul_apply, F, G, Matrix.of_apply, Sum.elim_inr]
      exact hzero.symm
  have hGF_eq : G * F = A + Matrix.vecMulVec g c := by
    ext i j
    simp only [Matrix.mul_apply, F, G, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.vecMulVec_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Matrix.one_apply_ne (Ne.symm hki)]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hAinv2_nonneg : ∀ i j, 0 ≤ (A⁻¹ * A⁻¹) i j := fun i j ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg_of_nonpos_of_nonpos (hAinv i k) (hAinv k j)
  have hAinv_g_nonpos : ∀ i, (A⁻¹ *ᵥ g) i ≤ 0 := fun i ↦ by
    dsimp only [g]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hAinv2_nonneg i j) (hb j)
  have hcAinv_g_nonneg : 0 ≤ c ⬝ᵥ (A⁻¹ *ᵥ g) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg_of_nonpos_of_nonpos (hc i) (hAinv_g_nonpos i)
  have hGF_unit : IsUnit (G * F) := by
    rw [hGF_eq, Matrix.sherman_morrison_isUnit_iff hAu g c]
    linarith
  exact (drazinInverse_eq_of_mul_isUnit hFG hGF_unit).1

/-- When the leading principal block `A` is block-irreducible, `borderedMatrix A b c d` is
block-reducible if and only if `b = 0` or `c = 0` (`main.tex:344`). -/
theorem isBlockReducible_borderedMatrix_iff {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hAirr : A.IsBlockIrreducible) (b c : ι → ℝ) (d : ℝ) :
    (borderedMatrix A b c d).IsBlockReducible ↔ b = 0 ∨ c = 0 := by
  classical
  have hne : Nonempty ι := (Matrix.isBlockIrreducible_iff.mp hAirr).1
  constructor
  · rintro ⟨s, hsne, hsnu, hzero⟩
    let s₀ : Finset ι := Finset.univ.filter fun i ↦ Sum.inl i ∈ s
    have hAzero : ∀ i ∉ s₀, ∀ j ∈ s₀, A i j = 0 := by
      intro i hi j hj
      have hi' : Sum.inl i ∉ s := by simpa [s₀] using hi
      have hj' : Sum.inl j ∈ s := (Finset.mem_filter.mp hj).2
      simpa using hzero (Sum.inl i) hi' (Sum.inl j) hj'
    by_cases hs₀_empty : s₀ = ∅
    · left
      have hinr : Sum.inr () ∈ s := by
        obtain ⟨x, hx⟩ := hsne
        rcases x with i | ⟨⟩
        · have : i ∈ s₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩
          rw [hs₀_empty] at this
          exact (Finset.notMem_empty i this).elim
        · exact hx
      ext i
      have hi_not : Sum.inl i ∉ s := by
        intro him
        have : i ∈ s₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩
        rw [hs₀_empty] at this
        exact Finset.notMem_empty i this
      simpa using hzero (Sum.inl i) hi_not (Sum.inr ()) hinr
    · by_cases hs₀_univ : s₀ = Finset.univ
      · right
        have hinr : Sum.inr () ∉ s := by
          intro him
          apply hsnu
          ext (i | ⟨⟩)
          · simp only [Finset.mem_univ, iff_true]
            have : i ∈ s₀ := hs₀_univ ▸ Finset.mem_univ i
            exact (Finset.mem_filter.mp this).2
          · simpa using him
        ext j
        have hj_mem : Sum.inl j ∈ s := by
          have : j ∈ s₀ := hs₀_univ ▸ Finset.mem_univ j
          exact (Finset.mem_filter.mp this).2
        simpa using hzero (Sum.inr ()) hinr (Sum.inl j) hj_mem
      · exfalso
        exact (Matrix.isBlockIrreducible_iff.mp hAirr).2
          ⟨s₀, Finset.nonempty_iff_ne_empty.mpr hs₀_empty, hs₀_univ, hAzero⟩
  · rintro (rfl | rfl)
    · refine ⟨{Sum.inr ()}, Finset.singleton_nonempty _, ?_, fun i hi j hj ↦ ?_⟩
      · intro h
        obtain ⟨i₀⟩ := hne
        have : (Sum.inl i₀ : ι ⊕ Unit) ∈ ({Sum.inr ()} : Finset (ι ⊕ Unit)) :=
          h ▸ Finset.mem_univ _
        simp at this
      · have hj' : j = Sum.inr () := Finset.mem_singleton.mp hj
        subst hj'
        rcases i with i | ⟨⟩
        · simp
        · exact (hi (Finset.mem_singleton_self _)).elim
    · let s : Finset (ι ⊕ Unit) := Finset.univ.image Sum.inl
      obtain ⟨i₀⟩ := hne
      refine ⟨s, ⟨Sum.inl i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩, ?_,
        fun i hi j hj ↦ ?_⟩
      · intro h
        have : (Sum.inr () : ι ⊕ Unit) ∈ s := h ▸ Finset.mem_univ _
        rcases Finset.mem_image.mp this with ⟨_, _, heq⟩
        exact Sum.inl_ne_inr heq
      · rcases i with i | ⟨⟩
        · exact (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
        · rcases Finset.mem_image.mp hj with ⟨j', _, rfl⟩
          simp

/-- Explicit group-inverse formula when `c = 0` (`main.tex:348-351`):
`(borderedMatrix A b 0 0)# = borderedMatrix A⁻¹ ((A⁻¹ ^ 2) *ᵥ b) 0 0`. -/
theorem drazinInverse_borderedMatrix_zero_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAu : IsUnit A) (b : ι → ℝ) :
    drazinInverse (borderedMatrix A b 0 0) = borderedMatrix A⁻¹ ((A⁻¹ ^ 2) *ᵥ b) 0 0 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hAu
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hdet
  set M := borderedMatrix A b 0 0
  set X := borderedMatrix A⁻¹ ((A⁻¹ ^ 2) *ᵥ b) 0 0
  have hMX : M * X = borderedMatrix 1 (A⁻¹ *ᵥ b) 0 0 := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [M, X, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        borderedMatrix_inl_inl, borderedMatrix_inl_inr, borderedMatrix_inr_inl, Pi.zero_apply,
        mul_zero, add_zero]
      exact congr_fun₂ hAA i j
    · simp only [M, X, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        borderedMatrix_inl_inl, borderedMatrix_inl_inr, borderedMatrix_inr_inr, mul_zero, add_zero]
      have h1 : (A *ᵥ ((A⁻¹ ^ 2) *ᵥ b)) i = (A⁻¹ *ᵥ b) i := by
        rw [sq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
      exact h1
    · simp [M, X, Matrix.mul_apply]
    · simp [M, X, Matrix.mul_apply]
  have hXM : X * M = borderedMatrix 1 (A⁻¹ *ᵥ b) 0 0 := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [M, X, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        borderedMatrix_inl_inl, borderedMatrix_inl_inr, borderedMatrix_inr_inl, Pi.zero_apply,
        mul_zero, add_zero]
      exact congr_fun₂ hA'A i j
    · simp [M, X, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · simp [M, X, Matrix.mul_apply]
    · simp [M, X, Matrix.mul_apply]
  have hD : IsDrazinInverseOf M X 1 := by
    rw [Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
    refine ⟨?_, ?_, hMX.trans hXM.symm⟩
    · rw [hMX]
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [M, Matrix.mul_apply, Matrix.one_apply]
    · rw [hXM]
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [X, Matrix.mul_apply, Matrix.one_apply]
  exact hD.eq_drazinInverse.symm

/-- Explicit group-inverse formula when `b = 0` (transpose dual of `main.tex:348-351`). -/
theorem drazinInverse_borderedMatrix_zero_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAu : IsUnit A) (c : ι → ℝ) :
    drazinInverse (borderedMatrix A 0 c 0) = borderedMatrix A⁻¹ 0 ((A⁻¹ᵀ ^ 2) *ᵥ c) 0 := by
  have hATu : IsUnit Aᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hAu
  have h1 := drazinInverse_borderedMatrix_zero_row hATu c
  have htr : borderedMatrix A 0 c 0 = (borderedMatrix Aᵀ c 0 0)ᵀ := by
    rw [borderedMatrix_transpose, Matrix.transpose_transpose]
  rw [htr, Matrix.drazinInverse_transpose, h1, borderedMatrix_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv]

/-- Theorem 4.1(3) (`main.tex:323, 344-352`): for a singular block-reducible bordered matrix
`borderedMatrix A b c 0` with `IsUnit A`, `A⁻¹ ≤ 0`, `A.IsBlockIrreducible`, `b ≤ 0`, `c ≤ 0`,
the group inverse is entrywise nonpositive (and hence a $Z$-matrix). -/
theorem drazinInverse_nonpos_of_isBlockReducible_borderedMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hAu : IsUnit A) (hAinv : ∀ i j, A⁻¹ i j ≤ 0)
    (hAirr : A.IsBlockIrreducible) {b c : ι → ℝ} (hb : ∀ i, b i ≤ 0) (hc : ∀ i, c i ≤ 0)
    (hred : (borderedMatrix A b c 0).IsBlockReducible) :
    (∀ i j, drazinInverse (borderedMatrix A b c 0) i j ≤ 0) ∧
      (drazinInverse (borderedMatrix A b c 0)).IsZMatrix := by
  have hbc : b = 0 ∨ c = 0 := (isBlockReducible_borderedMatrix_iff hAirr b c 0).mp hred
  have hnonpos : ∀ i j, drazinInverse (borderedMatrix A b c 0) i j ≤ 0 := by
    rcases hbc with rfl | rfl
    · rw [drazinInverse_borderedMatrix_zero_col hAu c]
      rintro (i | ⟨⟩) (j | ⟨⟩)
      · simpa using hAinv i j
      · simp
      · simp only [borderedMatrix_inr_inl, sq, Matrix.mulVec, dotProduct]
        refine Finset.sum_nonpos fun k _ ↦ ?_
        have hsq : 0 ≤ (A⁻¹ᵀ * A⁻¹ᵀ) j k := by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun l _ ↦
            mul_nonneg_of_nonpos_of_nonpos (hAinv l j) (hAinv k l)
        exact mul_nonpos_of_nonneg_of_nonpos hsq (hc k)
      · simp
    · rw [drazinInverse_borderedMatrix_zero_row hAu b]
      rintro (i | ⟨⟩) (j | ⟨⟩)
      · simpa using hAinv i j
      · simp only [borderedMatrix_inl_inr, sq, Matrix.mulVec, dotProduct]
        refine Finset.sum_nonpos fun k _ ↦ ?_
        have hsq : 0 ≤ (A⁻¹ * A⁻¹) i k := by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun l _ ↦
            mul_nonneg_of_nonpos_of_nonpos (hAinv i l) (hAinv l k)
        exact mul_nonpos_of_nonneg_of_nonpos hsq (hb k)
      · simp
      · simp
  exact ⟨hnonpos, Matrix.isZMatrix_iff.mpr fun i j _ ↦ hnonpos i j⟩

/-- Theorem 4.1 (`\label{singularf0}`, `main.tex:319-353`) in bordered representation:
let `M = borderedMatrix A b c d` be singular where `A` is an $N_0$-matrix, `b ≤ 0`, `c ≤ 0`, and
`0 ≤ d`. Then `d = 0`, `M.rank = Fintype.card ι`, `IsGroupInvertible M`, and if `M` is
block-reducible then `drazinInverse M ≤ 0` (hence `(drazinInverse M).IsZMatrix`). -/
theorem singular_f0_bordered_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) {b c : ι → ℝ} (hb : ∀ i, b i ≤ 0)
    (hc : ∀ i, c i ≤ 0) {d : ℝ} (hd : 0 ≤ d)
    (hdet : (borderedMatrix A b c d).det = 0) :
    d = 0 ∧
      (borderedMatrix A b c d).rank = Fintype.card ι ∧
      IsGroupInvertible (borderedMatrix A b c d) ∧
      ((borderedMatrix A b c d).IsBlockReducible →
        (∀ i j, drazinInverse (borderedMatrix A b c d) i j ≤ 0) ∧
          (drazinInverse (borderedMatrix A b c d)).IsZMatrix) := by
  have hAu : IsUnit A := hA.isUnit
  have hAinv : ∀ i j, A⁻¹ i j ≤ 0 := hA.inv_nonpos
  have hAirr : A.IsBlockIrreducible := hA.isBlockIrreducible
  obtain ⟨rfl, hzero⟩ := (eq_zero_of_det_borderedMatrix_eq_zero hAu hAinv hb hc hd).mp hdet
  exact ⟨rfl,
    rank_borderedMatrix_eq_card hAu hdet,
    isGroupInvertible_borderedMatrix hAu hAinv hb hc hzero,
    drazinInverse_nonpos_of_isBlockReducible_borderedMatrix hAu hAinv hAirr hb hc⟩

/-- Theorem 4.1 (`\label{singularf0}`, `main.tex:319-353`) for an arbitrary singular $F_0$-matrix
`M : Matrix ι ι ℝ`: `M.rank = Fintype.card ι - 1`, `IsGroupInvertible M`, and if `M` is
block-reducible then `drazinInverse M ≤ 0` (and `(drazinInverse M).IsZMatrix`). -/
theorem singular_f0_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsF0Matrix M) (hdet : M.det = 0) :
    M.rank = Fintype.card ι - 1 ∧
      IsGroupInvertible M ∧
      (M.IsBlockReducible →
        (∀ i j, drazinInverse M i j ≤ 0) ∧ (drazinInverse M).IsZMatrix) := by
  obtain ⟨s, e, b, c, d, hscard, hsub, hN0, hb, hc, hd⟩ :=
    exists_bordered_equiv_of_isF0Matrix hM
  have hdet_sub : (borderedMatrix (principalSubmatrix M s) b c d).det = 0 := by
    rw [← hsub, Matrix.det_submatrix_equiv_self, hdet]
  obtain ⟨_, hrank, hgrp, hred⟩ :=
    singular_f0_bordered_properties hN0 hb hc hd hdet_sub
  have hrank_M : M.rank = Fintype.card ι - 1 := by
    have h1 : (M.submatrix e e).rank = M.rank := by
      simp
    rw [← h1, hsub, hrank, Fintype.card_coe, hscard]
  have hgrp_M : IsGroupInvertible M := by
    have h1 : IsGroupInvertible (M.reindex e.symm e.symm) := by
      simpa [Matrix.reindex_apply, hsub] using hgrp
    exact (Matrix.isGroupInvertible_reindex_iff e.symm).mp h1
  refine ⟨hrank_M, hgrp_M, fun hMred ↦ ?_⟩
  have hsub_red : (borderedMatrix (principalSubmatrix M s) b c d).IsBlockReducible := by
    rw [← hsub, Matrix.isBlockReducible_submatrix_equiv_iff]
    exact hMred
  have hsub_nonpos := (hred hsub_red).1
  have hMnonpos : ∀ i j, drazinInverse M i j ≤ 0 := by
    intro i j
    have hinv_eq : drazinInverse (borderedMatrix (principalSubmatrix M s) b c d) =
        (drazinInverse M).submatrix e e := by
      rw [← hsub]
      simpa using Matrix.drazinInverse_submatrix e.symm M
    have hle := hsub_nonpos (e.symm i) (e.symm j)
    simpa [hinv_eq] using hle
  exact ⟨hMnonpos, Matrix.isZMatrix_iff.mpr fun i j _ ↦ hMnonpos i j⟩

end Theorem4_1

/-! ### 5. Lemma 4.2 and Theorem 4.3 -/

section Lemma4_2AndTheorem4_3

/-- Lemma 4.2 (`\label{aux}`, `main.tex:359-385`): a $2 \times 2$ real matrix `A` is an
$N_0$-matrix if and only if it has one of the four forms (4.1)–(4.4). -/
theorem isN0Matrix_fin_two_iff_four_forms (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsN0Matrix A ↔
      (A 0 0 = 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0) ∨
      (0 < A 0 0 ∧ A 1 1 = 0 ∧ A 0 1 < 0 ∧ A 1 0 < 0) ∨
      (A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 < 0 ∧ A 1 0 < 0) ∨
      (0 < A 0 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0 ∧ A 0 0 * A 1 1 < A 0 1 * A 1 0) := by
  constructor
  · exact isN0Matrix_fin_two_cases
  · intro h
    rw [isN0Matrix_fin_two_iff]
    rcases h with ⟨h0, h1, hβ, hγ⟩ | ⟨h0, h1, hβ, hγ⟩ | ⟨h0, h1, hβ, hγ⟩ |
        ⟨h0, h1, hβ, hγ, hlt⟩
    · exact ⟨by linarith, h1.le, hβ, hγ, by nlinarith⟩
    · exact ⟨h0.le, by linarith, hβ, hγ, by nlinarith⟩
    · exact ⟨by linarith, by linarith, hβ, hγ, by nlinarith⟩
    · exact ⟨h0.le, h1.le, hβ, hγ, hlt⟩

private lemma fin_two_inv_mulVec_dotProduct (A : Matrix (Fin 2) (Fin 2) ℝ)
    (b c : Fin 2 → ℝ) :
    c ⬝ᵥ (A⁻¹ *ᵥ b) =
      (A.det)⁻¹ * (A 1 1 * c 0 * b 0 - A 0 1 * c 0 * b 1 -
        A 1 0 * c 1 * b 0 + A 0 0 * c 1 * b 1) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma drazinInverse_nonpos_form1 {A : Matrix (Fin 2) (Fin 2) ℝ} {b c : Fin 2 → ℝ}
    (h00 : A 0 0 = 0) (h11 : 0 ≤ A 1 1) (hβ : A 0 1 < 0) (hγ : A 1 0 < 0)
    (hb0 : b 0 = 0) (hc0 : c 0 = 0) (hb1 : b 1 ≤ 0) (hc1 : c 1 ≤ 0) :
    IsGroupInvertible (borderedMatrix A b c 0) ∧
      ∀ i j, drazinInverse (borderedMatrix A b c 0) i j ≤ 0 := by
  set β := A 0 1; set γ := A 1 0; set δ := A 1 1; set b₁ := b 1; set c₁ := c 1
  set s : ℝ := β * γ + b₁ * c₁
  have hs : 0 < s := by nlinarith
  have hs_ne : s ≠ 0 := hs.ne'
  let XA : Matrix (Fin 2) (Fin 2) ℝ := ![![-(β * γ * δ), β * s], ![γ * s, 0]]
  let Xb : Fin 2 → ℝ := ![-(β * b₁ * δ), b₁ * s]
  let Xc : Fin 2 → ℝ := ![-(γ * c₁ * δ), c₁ * s]
  let PA : Matrix (Fin 2) (Fin 2) ℝ := ![![β * γ, 0], ![0, s]]
  let Pb : Fin 2 → ℝ := ![β * b₁, 0]
  let Pc : Fin 2 → ℝ := ![γ * c₁, 0]
  set M : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ := borderedMatrix A b c 0
  set X : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
    (s ^ 2)⁻¹ • borderedMatrix XA Xb Xc (-(b₁ * c₁ * δ))
  set P : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
    s⁻¹ • borderedMatrix PA Pb Pc (b₁ * c₁)
  have hMX : M * X = P := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;>
      (try fin_cases i) <;> (try fin_cases j) <;>
      · simp only [M, X, P, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
          Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, borderedMatrix_inl_inl,
          borderedMatrix_inl_inr, borderedMatrix_inr_inl, borderedMatrix_inr_inr,
          Fin.zero_eta, Fin.mk_one]
        simp only [XA, Xb, Xc, PA, Pb, Pc, Matrix.cons_val_zero, Matrix.cons_val_one,
          h00, hb0, hc0, β, γ, δ, b₁, c₁]
        field_simp [hs_ne]; dsimp only [s, β, γ, b₁, c₁]; ring
  have hXM : X * M = P := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;>
      (try fin_cases i) <;> (try fin_cases j) <;>
      · simp only [M, X, P, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
          Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, borderedMatrix_inl_inl,
          borderedMatrix_inl_inr, borderedMatrix_inr_inl, borderedMatrix_inr_inr,
          Fin.zero_eta, Fin.mk_one]
        simp only [XA, Xb, Xc, PA, Pb, Pc, Matrix.cons_val_zero, Matrix.cons_val_one,
          h00, hb0, hc0, β, γ, δ, b₁, c₁]
        field_simp [hs_ne]; dsimp only [s, β, γ, b₁, c₁]; ring
  have hD : IsDrazinInverseOf M X 1 := by
    rw [Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
    refine ⟨?_, ?_, hMX.trans hXM.symm⟩
    · rw [hMX]
      ext (i | ⟨⟩) (j | ⟨⟩) <;>
        (try fin_cases i) <;> (try fin_cases j) <;>
        · simp only [M, P, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
            Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, borderedMatrix_inl_inl,
            borderedMatrix_inl_inr, borderedMatrix_inr_inl, borderedMatrix_inr_inr,
            Fin.zero_eta, Fin.mk_one]
          simp only [PA, Pb, Pc, Matrix.cons_val_zero, Matrix.cons_val_one,
            h00, hb0, hc0, β, γ, b₁, c₁]
          field_simp [hs_ne]; dsimp only [s, β, γ, b₁, c₁]; ring
    · rw [hXM]
      ext (i | ⟨⟩) (j | ⟨⟩) <;>
        (try fin_cases i) <;> (try fin_cases j) <;>
        · simp only [X, P, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
            Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, borderedMatrix_inl_inl,
            borderedMatrix_inl_inr, borderedMatrix_inr_inl, borderedMatrix_inr_inr,
            Fin.zero_eta, Fin.mk_one]
          simp only [XA, Xb, Xc, PA, Pb, Pc, Matrix.cons_val_zero, Matrix.cons_val_one,
            β, γ, δ, b₁, c₁]
          field_simp [hs_ne]; try dsimp only [s, β, γ, b₁, c₁]
          ring
  refine ⟨⟨X, hD⟩, ?_⟩
  rw [← hD.eq_drazinInverse]
  have hs2 : 0 ≤ (s ^ 2)⁻¹ := (inv_pos.mpr (sq_pos_of_pos hs)).le
  have hβγ : 0 ≤ β * γ := mul_nonneg_of_nonpos_of_nonpos hβ.le hγ.le
  have hβb : 0 ≤ β * b₁ := mul_nonneg_of_nonpos_of_nonpos hβ.le hb1
  have hγc : 0 ≤ γ * c₁ := mul_nonneg_of_nonpos_of_nonpos hγ.le hc1
  have hbc : 0 ≤ b₁ * c₁ := mul_nonneg_of_nonpos_of_nonpos hb1 hc1
  rintro (i | ⟨⟩) (j | ⟨⟩)
  · simp only [X, Matrix.smul_apply, smul_eq_mul, borderedMatrix_inl_inl]
    fin_cases i <;> fin_cases j <;>
      · dsimp [XA]
        exact mul_nonpos_of_nonneg_of_nonpos hs2 (by nlinarith)
  · simp only [X, Matrix.smul_apply, smul_eq_mul, borderedMatrix_inl_inr]
    fin_cases i <;>
      · dsimp [Xb]
        exact mul_nonpos_of_nonneg_of_nonpos hs2 (by nlinarith)
  · simp only [X, Matrix.smul_apply, smul_eq_mul, borderedMatrix_inr_inl]
    fin_cases j <;>
      · dsimp [Xc]
        exact mul_nonpos_of_nonneg_of_nonpos hs2 (by nlinarith)
  · simp only [X, Matrix.smul_apply, smul_eq_mul, borderedMatrix_inr_inr]
    exact mul_nonpos_of_nonneg_of_nonpos hs2 (by nlinarith)

/-- Classification of the irreducible singular bordered $3 \times 3$ $F_0$-matrices
(`main.tex:396-440`): if `A : Matrix (Fin 2) (Fin 2) ℝ` is an $N_0$-matrix, `b ≤ 0`, `c ≤ 0`,
`b ≠ 0`, `c ≠ 0`, and `c ⬝ᵥ (A⁻¹ *ᵥ b) = 0`, then `(A, b, c)` falls into one of two symmetric
sparse forms (up to swapping indices `0` and `1`). -/
theorem bordered_fin_two_irred_cases {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsN0Matrix A)
    {b c : Fin 2 → ℝ} (hb : ∀ i, b i ≤ 0) (hc : ∀ i, c i ≤ 0)
    (hbne : b ≠ 0) (hcne : c ≠ 0) (hzero : c ⬝ᵥ (A⁻¹ *ᵥ b) = 0) :
    (A 0 0 = 0 ∧ 0 ≤ A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0 ∧ b 0 = 0 ∧ c 0 = 0) ∨
    (0 ≤ A 0 0 ∧ A 1 1 = 0 ∧ A 0 1 < 0 ∧ A 1 0 < 0 ∧ b 1 = 0 ∧ c 1 = 0) := by
  have hdet_ne : A.det ≠ 0 := (isN0Matrix_iff.mp hA).2.1.ne
  rw [fin_two_inv_mulVec_dotProduct A b c] at hzero
  have hsum : A 1 1 * c 0 * b 0 + (-A 0 1) * c 0 * b 1 +
      (-A 1 0) * c 1 * b 0 + A 0 0 * c 1 * b 1 = 0 := by
    have h1 := (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hdet_ne)
    linarith
  have hbc00 : 0 ≤ c 0 * b 0 := mul_nonneg_of_nonpos_of_nonpos (hc 0) (hb 0)
  have hbc01 : 0 ≤ c 0 * b 1 := mul_nonneg_of_nonpos_of_nonpos (hc 0) (hb 1)
  have hbc10 : 0 ≤ c 1 * b 0 := mul_nonneg_of_nonpos_of_nonpos (hc 1) (hb 0)
  have hbc11 : 0 ≤ c 1 * b 1 := mul_nonneg_of_nonpos_of_nonpos (hc 1) (hb 1)
  have hb_ex : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hbne
    ext i; fin_cases i <;> simp [h]
  have hc_ex : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hcne
    ext i; fin_cases i <;> simp [h]
  rcases (isN0Matrix_fin_two_iff_four_forms A).mp hA with
    ⟨h00, h11, hβ, hγ⟩ | ⟨h00, h11, hβ, hγ⟩ | ⟨h00, h11, hβ, hγ⟩ | ⟨h00, h11, hβ, hγ, _⟩
  · have h1 : c 0 * b 0 = 0 := by nlinarith
    have h2 : c 0 * b 1 = 0 := by nlinarith
    have h3 : c 1 * b 0 = 0 := by nlinarith
    have hc0 : c 0 = 0 := by
      rcases hb_ex with hb0 | hb1
      · exact (mul_eq_zero.mp h1).resolve_right hb0
      · exact (mul_eq_zero.mp h2).resolve_right hb1
    have hb0 : b 0 = 0 := by
      rcases hc_ex with hc0' | hc1
      · exact (hc0' hc0).elim
      · exact (mul_eq_zero.mp h3).resolve_left hc1
    exact Or.inl ⟨h00, h11.le, hβ, hγ, hb0, hc0⟩
  · have h2 : c 0 * b 1 = 0 := by nlinarith
    have h3 : c 1 * b 0 = 0 := by nlinarith
    have h4 : c 1 * b 1 = 0 := by nlinarith
    have hc1 : c 1 = 0 := by
      rcases hb_ex with hb0 | hb1
      · exact (mul_eq_zero.mp h3).resolve_right hb0
      · exact (mul_eq_zero.mp h4).resolve_right hb1
    have hb1 : b 1 = 0 := by
      rcases hc_ex with hc0 | hc1'
      · exact (mul_eq_zero.mp h2).resolve_left hc0
      · exact (hc1' hc1).elim
    exact Or.inr ⟨h00.le, h11, hβ, hγ, hb1, hc1⟩
  · have h2 : c 0 * b 1 = 0 := by nlinarith
    have h3 : c 1 * b 0 = 0 := by nlinarith
    rcases mul_eq_zero.mp h2 with hc0 | hb1
    · have hc1 : c 1 ≠ 0 := hc_ex.resolve_left (not_not.mpr hc0)
      have hb0 : b 0 = 0 := (mul_eq_zero.mp h3).resolve_left hc1
      exact Or.inl ⟨h00, h11.ge, hβ, hγ, hb0, hc0⟩
    · have hb0 : b 0 ≠ 0 := hb_ex.resolve_right (not_not.mpr hb1)
      have hc1 : c 1 = 0 := (mul_eq_zero.mp h3).resolve_right hb0
      exact Or.inr ⟨h00.ge, h11, hβ, hγ, hb1, hc1⟩
  · have h1 : c 0 * b 0 = 0 := by nlinarith
    have h2 : c 0 * b 1 = 0 := by nlinarith
    have h3 : c 1 * b 0 = 0 := by nlinarith
    have h4 : c 1 * b 1 = 0 := by nlinarith
    exfalso
    rcases hb_ex with hb0 | hb1 <;> rcases hc_ex with hc0 | hc1
    · exact absurd (mul_eq_zero.mp h1) (by push Not; exact ⟨hc0, hb0⟩)
    · exact absurd (mul_eq_zero.mp h3) (by push Not; exact ⟨hc1, hb0⟩)
    · exact absurd (mul_eq_zero.mp h2) (by push Not; exact ⟨hc0, hb1⟩)
    · exact absurd (mul_eq_zero.mp h4) (by push Not; exact ⟨hc1, hb1⟩)

/-- Theorem 4.3 (`\label{3x3groupinv}`, `main.tex:387-450`) in bordered form on `Fin 2 ⊕ Unit`:
every singular bordered $3 \times 3$ $F_0$-matrix (reducible or irreducible) is group-invertible
with entrywise nonpositive group inverse. -/
theorem drazinInverse_nonpos_of_bordered_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsN0Matrix A)
    {b c : Fin 2 → ℝ} (hb : ∀ i, b i ≤ 0) (hc : ∀ i, c i ≤ 0) {d : ℝ} (hd : 0 ≤ d)
    (hdet : (borderedMatrix A b c d).det = 0) :
    IsGroupInvertible (borderedMatrix A b c d) ∧
      ∀ i j, drazinInverse (borderedMatrix A b c d) i j ≤ 0 := by
  obtain ⟨rfl, _, hgrp, hred⟩ := singular_f0_bordered_properties hA hb hc hd hdet
  by_cases hbc : b = 0 ∨ c = 0
  · have hMred := (isBlockReducible_borderedMatrix_iff hA.isBlockIrreducible b c 0).mpr hbc
    exact ⟨hgrp, (hred hMred).1⟩
  · push Not at hbc
    have hzero : c ⬝ᵥ (A⁻¹ *ᵥ b) = 0 :=
      ((eq_zero_of_det_borderedMatrix_eq_zero hA.isUnit hA.inv_nonpos hb hc le_rfl).mp hdet).2
    rcases bordered_fin_two_irred_cases hA hb hc hbc.1 hbc.2 hzero with
      ⟨h00, h11, hβ, hγ, hb0, hc0⟩ | ⟨h00, h11, hβ, hγ, hb1, hc1⟩
    · exact drazinInverse_nonpos_form1 h00 h11 hβ hγ hb0 hc0 (hb 1) (hc 1)
    · let sw2 : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
      let sw : Fin 2 ⊕ Unit ≃ Fin 2 ⊕ Unit := Equiv.sumCongr sw2 (Equiv.refl Unit)
      have hswap : (borderedMatrix A b c 0).submatrix sw sw =
          borderedMatrix (A.submatrix sw2 sw2) (b ∘ sw2) (c ∘ sw2) 0 := by
        ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [sw]
      have hres := drazinInverse_nonpos_form1 (A := A.submatrix sw2 sw2) (b := b ∘ sw2)
        (c := c ∘ sw2) (by simpa [sw2] using h11) (by simpa [sw2] using h00)
        (by simpa [sw2] using hγ) (by simpa [sw2] using hβ) (by simpa [sw2] using hb1)
        (by simpa [sw2] using hc1) (by simpa [sw2] using hb 0) (by simpa [sw2] using hc 0)
      refine ⟨hgrp, fun i j ↦ ?_⟩
      have hinv : drazinInverse ((borderedMatrix A b c 0).submatrix sw sw) =
          (drazinInverse (borderedMatrix A b c 0)).submatrix sw sw := by
        simpa using Matrix.drazinInverse_submatrix sw.symm (borderedMatrix A b c 0)
      have hle := hres.2 (sw.symm i) (sw.symm j)
      rw [← hswap, hinv] at hle
      simpa using hle

/-- Theorem 4.3 (`\label{3x3groupinv}`, `main.tex:387-450`): every singular $3 \times 3$
$F_0$-matrix (reducible or irreducible) is group-invertible with entrywise nonpositive group
inverse `drazinInverse M ≤ 0`. -/
theorem drazinInverse_nonpos_of_isF0Matrix_fin_three {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsF0Matrix M) (hdet : M.det = 0) :
    IsGroupInvertible M ∧ ∀ i j, drazinInverse M i j ≤ 0 := by
  obtain ⟨e, A, b, c, d, hsub, hN0, hb, hc, hd⟩ :=
    exists_bordered_fin_two_equiv_of_isF0Matrix hM
  have hdet_sub : (borderedMatrix A b c d).det = 0 := by
    rw [← hsub, Matrix.det_submatrix_equiv_self, hdet]
  obtain ⟨hgrp, hle⟩ := drazinInverse_nonpos_of_bordered_fin_two hN0 hb hc hd hdet_sub
  refine ⟨(Matrix.isGroupInvertible_reindex_iff e.symm).mp (by
    simpa [Matrix.reindex_apply, hsub] using hgrp), fun i j ↦ ?_⟩
  have hinv : drazinInverse (borderedMatrix A b c d) = (drazinInverse M).submatrix e e := by
    rw [← hsub]
    simpa using Matrix.drazinInverse_submatrix e.symm M
  simpa [hinv] using hle (e.symm i) (e.symm j)

end Lemma4_2AndTheorem4_3

end Papers.arxiv_2305_05547
