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

/-!
# Section 2 Class Characterizations and Lemma 4.2 (`arXiv:2305.05547`)

This module formalizes the spectral and minor characterizations of $N_0$-, $N$-, and
$F_0$-matrices from Section 2 together with the $2 \times 2$ $N_0$-matrix classification
(Lemma 4.2) in Samir Mondal and K. C. Sivakumar, *"A short survey of $Z$-matrices and new results
on the subclass of $F_0$-matrices"* (`arXiv:2305.05547v1`).

## Main results

* `isN0Matrix_iff_exists_repr`, `isNMatrix_iff_exists_repr`: spectral characterizations of
  $N_0$- and $N$-matrices (`main.tex:162, 169`).
* `johnson_bordered_isNMatrix`: Johnson's bordered $N$-matrix construction (`main.tex:162-167`).
* `det_mul_principalMinor_inv`, `principalMinor_inv_eq`: Jacobi's complementary minor identity
  for principal minors.
* `isF0Matrix_iff_exists_repr`: Theorem 2.4 (`\cite[Theorem 2.3]{chen}`, `main.tex:206-208`).
* `isF0Matrix_exists_borderedMatrix`: bordered $F_0$-matrix representation (`main.tex:210-213`).
* `IsF0Matrix.det_nonpos`, `IsF0Matrix.det_neg_and_inv_isZMatrix_and_exists_diag_pos`: Theorem 2.5
  (`\label{f0mot}`, `main.tex:217-219`).
* `IsF0Matrix.inv_principalMinor_nonpos`: Theorem 2.7 (`\cite[Lemma 4.1]{smith2}`,
  `main.tex:232-234`).
* `isF0Matrix_iff_det_neg_and_inv_principalMinors`: Theorem 2.6 (`\label{charf0}`,
  `main.tex:223-228`).
* `isN0Matrix_fin_two_iff`, `isN0Matrix_fin_two_cases`: Lemma 4.2 (`\label{aux}`,
  `main.tex:359-385`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2305_05547

/-! ### 1. Spectral characterizations of $N_0$- and $N$-matrices (`main.tex:162-169`) -/

section SpectralN0AndN

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Any matrix of the form `s • 1 - B` with `B ≥ 0` is a $Z$-matrix. -/
private lemma isZMatrix_smul_one_sub_of_nonneg (s : ℝ) {B : Matrix ι ι ℝ}
    (hB : B.IsEntrywiseNonneg) : (s • (1 : Matrix ι ι ℝ) - B).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
    mul_zero, zero_sub, neg_nonpos]
  exact hB i j

/-- Helper: if `A = s • 1 - B` with `B ≥ 0`, every proper principal submatrix of `A` is an
$M$-matrix, and `s < perronRoot B`, then `A.det < 0`. -/
private theorem det_neg_of_smul_one_sub_of_proper_isMMatrix [Nonempty ι] {s : ℝ}
    {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg) (hs : s < Matrix.perronRoot B)
    (hsub : ∀ t : Finset ι, t ≠ Finset.univ →
      (principalSubmatrix (s • (1 : Matrix ι ι ℝ) - B) t).IsMMatrix) :
    (s • (1 : Matrix ι ι ℝ) - B).det < 0 := by
  set A : Matrix ι ι ℝ := s • (1 : Matrix ι ι ℝ) - B
  obtain ⟨r, hr0, hspec, v, _, hvne, hBv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hB i j)
  have hr_eq : Matrix.perronRoot B = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  have hrs : 0 < r - s := by linarith
  have hdet0 : (A + Matrix.diagonal (fun _ : ι ↦ r - s)).det = 0 := by
    have hrew : A + Matrix.diagonal (fun _ : ι ↦ r - s) = r • (1 : Matrix ι ι ℝ) - B := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [A]
      · simp [A, hij]
    rw [hrew]
    have hmul0 : (r • (1 : Matrix ι ι ℝ) - B) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hBv, sub_self]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hmul0⟩
  rw [Matrix.det_add_diagonal] at hdet0
  have hsplit : ∑ u : Finset ι, (∏ _i ∈ u, (r - s)) * A.principalMinor uᶜ =
      A.det + ∑ u ∈ (Finset.univ : Finset (Finset ι)).erase ∅,
        (∏ _i ∈ u, (r - s)) * A.principalMinor uᶜ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
    simp
  rw [hsplit] at hdet0
  have hterm_nn : ∀ u ∈ (Finset.univ : Finset (Finset ι)).erase ∅,
      0 ≤ (∏ _i ∈ u, (r - s)) * A.principalMinor uᶜ := by
    intro u hu
    have hu_ne : u ≠ ∅ := (Finset.mem_erase.mp hu).1
    have huc_ne : uᶜ ≠ Finset.univ := by
      intro h
      exact hu_ne (by simpa using congrArg Compl.compl h)
    refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hrs.le) ?_
    rw [← det_principalSubmatrix]
    exact (hsub uᶜ huc_ne).det_nonneg
  have huniv_mem : (Finset.univ : Finset ι) ∈ (Finset.univ : Finset (Finset ι)).erase ∅ := by
    rw [Finset.mem_erase]
    exact ⟨Finset.univ_nonempty.ne_empty, Finset.mem_univ _⟩
  have huniv_pos : 0 < (∏ _i ∈ (Finset.univ : Finset ι), (r - s)) *
      A.principalMinor (Finset.univ : Finset ι)ᶜ := by
    simp only [Finset.compl_univ, Matrix.principalMinor_empty, mul_one, Finset.prod_const,
      Finset.card_univ]
    exact pow_pos hrs _
  have hsum_pos : 0 < ∑ u ∈ (Finset.univ : Finset (Finset ι)).erase ∅,
      (∏ _i ∈ u, (r - s)) * A.principalMinor uᶜ :=
    lt_of_lt_of_le huniv_pos (Finset.single_le_sum hterm_nn huniv_mem)
  linarith

/-- Section 2 (`main.tex:169`, `[gjohn1, Lemma 2.1]`): spectral characterization of $N_0$-matrices.
On a nonempty index set, `A` is an $N_0$-matrix if and only if `A = s • 1 - B` for some `B ≥ 0`
and `s` satisfying `ρ_{n-1}(B) ≤ s < ρ(B)`. -/
theorem isN0Matrix_iff_exists_repr [Nonempty ι] {A : Matrix ι ι ℝ} :
    IsN0Matrix A ↔
      ∃ (s : ℝ) (B : Matrix ι ι ℝ), 0 ≤ s ∧ B.IsEntrywiseNonneg ∧
        maxPrincipalPerronRoot B (Fintype.card ι - 1) ≤ s ∧
        s < Matrix.perronRoot B ∧ A = s • (1 : Matrix ι ι ℝ) - B := by
  rw [isN0Matrix_iff]
  constructor
  · rintro ⟨hZ, hdet, hsub⟩
    obtain ⟨s, hs_pos, hB⟩ := exists_shift_nonneg_of_isZMatrix hZ
    let B : Matrix ι ι ℝ := s • (1 : Matrix ι ι ℝ) - A
    have hA_eq : A = s • (1 : Matrix ι ι ℝ) - B := by ext i j; simp [B]
    refine ⟨s, B, hs_pos.le, hB, ?_, ?_, hA_eq⟩
    · rw [maxPrincipalPerronRoot_le_iff hs_pos.le]
      intro t ht
      have hne : t ≠ Finset.univ := by
        intro h
        rw [h, Finset.card_univ] at ht
        have := Fintype.card_pos (α := ι)
        omega
      have hMt : (s • (1 : Matrix t t ℝ) - principalSubmatrix B t).IsMMatrix := by
        rw [← principalSubmatrix_smul_one_sub, ← hA_eq]
        exact hsub t hne
      exact perronRoot_le_of_isMMatrix_smul_one_sub hs_pos.le
        (principalSubmatrix_isEntrywiseNonneg hB t) hMt
    · by_contra hle
      push Not at hle
      have hAM : A.IsMMatrix := ⟨s, B, hs_pos.le, hB, hle, hA_eq⟩
      linarith [hAM.det_nonneg]
  · rintro ⟨s, B, hs0, hB, hmax, hlt, rfl⟩
    have hZ : (s • (1 : Matrix ι ι ℝ) - B).IsZMatrix := isZMatrix_smul_one_sub_of_nonneg s hB
    have hsub : ∀ t : Finset ι, t ≠ Finset.univ →
        (principalSubmatrix (s • (1 : Matrix ι ι ℝ) - B) t).IsMMatrix := by
      intro t ht
      have ht_le : t.card ≤ Fintype.card ι - 1 := by
        have hlt_card : t.card < Fintype.card ι :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ht)
        omega
      obtain ⟨t', ht_sub, ht'_card⟩ := Finset.exists_superset_card_eq ht_le (by omega)
      have hρt' : Matrix.perronRoot (principalSubmatrix B t') ≤ s :=
        (perronRoot_principalSubmatrix_le_maxPrincipalPerronRoot B ht'_card).trans hmax
      have hρ_le : Matrix.perronRoot (principalSubmatrix B t) ≤
          Matrix.perronRoot (principalSubmatrix B t') :=
        perronRoot_principalSubmatrix_mono hB ht_sub
      rw [principalSubmatrix_smul_one_sub]
      exact ⟨s, principalSubmatrix B t, hs0,
        principalSubmatrix_isEntrywiseNonneg hB t, hρ_le.trans hρt', rfl⟩
    exact ⟨hZ, det_neg_of_smul_one_sub_of_proper_isMMatrix hB hlt hsub, hsub⟩

/-- Section 2 (`main.tex:162`, Fan 1966): spectral characterization of $N$-matrices. On a nonempty
index set, `A` is an $N$-matrix if and only if `A = s • 1 - B` for some `B ≥ 0` and `s`
satisfying `ρ_{n-1}(B) < s < ρ(B)`. -/
theorem isNMatrix_iff_exists_repr [Nonempty ι] {A : Matrix ι ι ℝ} :
    IsNMatrix A ↔
      ∃ (s : ℝ) (B : Matrix ι ι ℝ), 0 ≤ s ∧ B.IsEntrywiseNonneg ∧
        maxPrincipalPerronRoot B (Fintype.card ι - 1) < s ∧
        s < Matrix.perronRoot B ∧ A = s • (1 : Matrix ι ι ℝ) - B := by
  rw [isNMatrix_iff]
  constructor
  · rintro ⟨hZ, hdet, hsub⟩
    obtain ⟨s, hs_pos, hB⟩ := exists_shift_nonneg_of_isZMatrix hZ
    let B : Matrix ι ι ℝ := s • (1 : Matrix ι ι ℝ) - A
    have hA_eq : A = s • (1 : Matrix ι ι ℝ) - B := by ext i j; simp [B]
    refine ⟨s, B, hs_pos.le, hB, ?_, ?_, hA_eq⟩
    · rw [maxPrincipalPerronRoot_lt_iff (by omega)]
      intro t ht
      have hne : t ≠ Finset.univ := by
        intro h
        rw [h, Finset.card_univ] at ht
        have := Fintype.card_pos (α := ι)
        omega
      have hMt : (s • (1 : Matrix t t ℝ) - principalSubmatrix B t).IsNonsingularMMatrix := by
        rw [← principalSubmatrix_smul_one_sub, ← hA_eq]
        exact hsub t hne
      exact ((Matrix.tfae_perronRoot_lt
        (principalSubmatrix_isEntrywiseNonneg hB t) hs_pos).out 2 1).mp hMt
    · by_contra hle
      push Not at hle
      have hAM : A.IsMMatrix := ⟨s, B, hs_pos.le, hB, hle, hA_eq⟩
      linarith [hAM.det_nonneg]
  · rintro ⟨s, B, hs0, hB, hmax, hlt, rfl⟩
    have hZ : (s • (1 : Matrix ι ι ℝ) - B).IsZMatrix := isZMatrix_smul_one_sub_of_nonneg s hB
    have hsub : ∀ t : Finset ι, t ≠ Finset.univ →
        (principalSubmatrix (s • (1 : Matrix ι ι ℝ) - B) t).IsNonsingularMMatrix := by
      intro t ht
      have ht_le : t.card ≤ Fintype.card ι - 1 := by
        have hlt_card : t.card < Fintype.card ι :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ht)
        omega
      obtain ⟨t', ht_sub, ht'_card⟩ := Finset.exists_superset_card_eq ht_le (by omega)
      have hρt' : Matrix.perronRoot (principalSubmatrix B t') < s :=
        (perronRoot_principalSubmatrix_le_maxPrincipalPerronRoot B ht'_card).trans_lt hmax
      have hρ_le : Matrix.perronRoot (principalSubmatrix B t) ≤
          Matrix.perronRoot (principalSubmatrix B t') :=
        perronRoot_principalSubmatrix_mono hB ht_sub
      rw [principalSubmatrix_smul_one_sub]
      exact ⟨s, principalSubmatrix B t, hs0,
        principalSubmatrix_isEntrywiseNonneg hB t, hρ_le.trans_lt hρt', rfl⟩
    exact ⟨hZ, det_neg_of_smul_one_sub_of_proper_isMMatrix hB hlt
      (fun t ht ↦ (hsub t ht).isMMatrix), hsub⟩

/-- Helper: for any nonsingular $M$-matrix `A` and any `s : Finset ι`, the inverse of
`principalSubmatrix A s` is entrywise bounded above by the corresponding entries of `A⁻¹`. -/
private theorem principalSubmatrix_inv_le_inv {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    (s : Finset ι) (r c : s) :
    (principalSubmatrix A s)⁻¹ r c ≤ A⁻¹ r.1 c.1 := by
  let A_s : Matrix s s ℝ := principalSubmatrix A s
  have hAs : A_s.IsNonsingularMMatrix := by
    rw [show A_s = A.submatrix Subtype.val Subtype.val from principalSubmatrix_def A s]
    exact hA.submatrix_of_injective Subtype.val_injective
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdetAs : IsUnit A_s.det := (Matrix.isUnit_iff_isUnit_det A_s).mp hAs.isUnit
  let x : s → ℝ := fun k ↦ A⁻¹ k.1 c.1
  let y : s → ℝ := fun k ↦ A_s⁻¹ k c
  have hxy : A_s *ᵥ y ≤ A_s *ᵥ x := by
    intro k
    have hy : (A_s *ᵥ y) k = (1 : Matrix s s ℝ) k c := by
      change ∑ m : s, A_s k m * A_s⁻¹ m c = _
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv A_s hdetAs]
    have hAfull : (A * A⁻¹) k.1 c.1 = (1 : Matrix ι ι ℝ) k.1 c.1 := by
      rw [Matrix.mul_nonsing_inv A hdetA]
    have h1eq : (1 : Matrix s s ℝ) k c = (1 : Matrix ι ι ℝ) k.1 c.1 := by
      by_cases hkc : k = c
      · subst hkc; simp
      · have hne : (k : ι) ≠ (c : ι) := fun h ↦ hkc (Subtype.ext h)
        simp [hkc, hne]
    rw [hy, h1eq, ← hAfull, Matrix.mul_apply]
    change ∑ m : ι, A k.1 m * A⁻¹ m c.1 ≤ ∑ m : s, A_s k m * A⁻¹ m.1 c.1
    simp only [A_s, principalSubmatrix_apply]
    have hsum_s : ∑ m : s, A k.1 m.1 * A⁻¹ m.1 c.1 =
        ∑ m ∈ s, A k.1 m * A⁻¹ m c.1 := Finset.sum_coe_sort s (fun m ↦ A k.1 m * A⁻¹ m c.1)
    rw [hsum_s, ← Finset.sum_add_sum_compl s]
    have hcompl_nonpos : ∑ m ∈ sᶜ, A k.1 m * A⁻¹ m c.1 ≤ 0 := by
      refine Finset.sum_nonpos fun m hm ↦ ?_
      have hne : k.1 ≠ m := fun h ↦ (Finset.mem_compl.mp hm) (h ▸ k.2)
      exact mul_nonpos_of_nonpos_of_nonneg ((Matrix.isZMatrix_iff.mp hA.isZMatrix) hne)
        (hA.inv_nonneg m c.1)
    linarith
  exact hAs.vec_le_of_mulVec_le hxy r

/-- Section 2 (`main.tex:162-167`, Johnson 1982): given a nonsingular $M$-matrix `A` of order
`n ≥ 2`, let `q = ∑ i, ∑ j, A⁻¹ i j` and `t = min_j ∑ i, A⁻¹ i j`. Then `0 < t < q`,
`-1 / (q - t) < -1 / q < 0`, and for every `α ∈ (-1 / (q - t), -1 / q)`, the bordered matrix
`M = borderedMatrix A (-1) (α • 1) 1` is an $N$-matrix. -/
theorem johnson_bordered_isNMatrix [Nontrivial ι] {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    {α : ℝ}
    (hα_lo : -1 / ((∑ i, ∑ j, A⁻¹ i j) -
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i, A⁻¹ i j)) < α)
    (hα_hi : α < -1 / (∑ i, ∑ j, A⁻¹ i j)) :
    IsNMatrix (borderedMatrix A (fun _ ↦ (-1 : ℝ)) (fun _ ↦ α) 1) := by
  set q : ℝ := ∑ i : ι, ∑ j : ι, A⁻¹ i j
  set t : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : ι ↦ ∑ i : ι, A⁻¹ i j)
  have hcol_pos : ∀ j : ι, 0 < ∑ i : ι, A⁻¹ i j := by
    intro j
    exact lt_of_lt_of_le (hA.diag_inv_pos j)
      (Finset.single_le_sum (fun i _ ↦ hA.inv_nonneg i j) (Finset.mem_univ j))
  have ht_pos : 0 < t := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : ι ↦ ∑ i : ι, A⁻¹ i j)
    rw [show t = ∑ i : ι, A⁻¹ i j₀ from hj₀]
    exact hcol_pos j₀
  have hq_eq : q = ∑ j : ι, ∑ i : ι, A⁻¹ i j := Finset.sum_comm
  have ht_lt_q : t < q := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : ι ↦ ∑ i : ι, A⁻¹ i j)
    obtain ⟨j₁, hj₁⟩ := exists_ne j₀
    rw [hq_eq, show t = ∑ i : ι, A⁻¹ i j₀ from hj₀]
    have hsplit : ∑ j : ι, ∑ i : ι, A⁻¹ i j =
        (∑ i : ι, A⁻¹ i j₀) + ∑ j ∈ Finset.univ.erase j₀, ∑ i : ι, A⁻¹ i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    rw [hsplit]
    have hrest : 0 < ∑ j ∈ Finset.univ.erase j₀, ∑ i : ι, A⁻¹ i j :=
      lt_of_lt_of_le (hcol_pos j₁)
        (Finset.single_le_sum (fun j _ ↦ (hcol_pos j).le)
          (Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j₁⟩))
    linarith
  have hq_pos : 0 < q := lt_trans ht_pos ht_lt_q
  have hqt_pos : 0 < q - t := sub_pos.mpr ht_lt_q
  have hα_neg : α < 0 := lt_trans hα_hi (div_neg_of_neg_of_pos (by norm_num) hq_pos)
  set M := borderedMatrix A (fun _ ↦ (-1 : ℝ)) (fun _ ↦ α) 1
  have hMZ : M.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro r c hrc
    cases r with
    | inl i =>
      cases c with
      | inl j =>
        simp only [M, borderedMatrix_inl_inl]
        exact (Matrix.isZMatrix_iff.mp hA.isZMatrix) (fun h ↦ hrc (congrArg Sum.inl h))
      | inr u => simp [M]
    | inr u =>
      cases c with
      | inl j => simpa [M] using hα_neg.le
      | inr v => exact absurd (Subsingleton.elim u v ▸ rfl) hrc
  have hschur_full : M.det = A.det * (1 + α * q) := by
    rw [det_borderedMatrix_eq hA.isUnit]
    congr 1
    have hdot : (fun _ : ι ↦ α) ⬝ᵥ (A⁻¹ *ᵥ fun _ : ι ↦ (-1 : ℝ)) = -(α * q) := by
      simp only [dotProduct, Matrix.mulVec, mul_neg, mul_one, Finset.sum_neg_distrib,
        ← Finset.mul_sum, q]
    linarith
  have hMdet_neg : M.det < 0 := by
    rw [hschur_full]
    have h1αq : 1 + α * q < 0 := by
      have hmul : α * q < (-1 / q) * q := mul_lt_mul_of_pos_right hα_hi hq_pos
      rw [div_mul_cancel₀ (-1 : ℝ) hq_pos.ne'] at hmul
      linarith
    exact mul_neg_of_pos_of_neg hA.det_pos h1αq
  have hminor_pos : ∀ s : Finset (ι ⊕ Unit), s.Nonempty → s ≠ Finset.univ →
      0 < M.principalMinor s := by
    intro s _ hs_ne
    by_cases hu : Sum.inr () ∈ s
    · let s₀ : Finset ι := Finset.univ.filter fun i ↦ Sum.inl i ∈ s
      have hs₀_ne : s₀ ≠ Finset.univ := by
        intro hall
        apply hs_ne
        ext x
        simp only [Finset.mem_univ, iff_true]
        cases x with
        | inl i =>
          have : i ∈ s₀ := hall.symm ▸ Finset.mem_univ i
          exact (Finset.mem_filter.mp this).2
        | inr u =>
          cases u; exact hu
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, j₀ ∉ s₀ := by
        by_contra hall
        push Not at hall
        exact hs₀_ne (Finset.eq_univ_iff_forall.mpr hall)
      let e : s₀ ⊕ Unit ≃ s :=
        { toFun := fun x ↦ match x with
            | Sum.inl i => ⟨Sum.inl i.1, (Finset.mem_filter.mp i.2).2⟩
            | Sum.inr u => ⟨Sum.inr u, by cases u; exact hu⟩
          invFun := fun y ↦ match hy : y.1 with
            | Sum.inl i => Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ y.2⟩⟩
            | Sum.inr u => Sum.inr u
          left_inv := fun x ↦ by cases x <;> rfl
          right_inv := fun y ↦ by
            rcases y with ⟨a | u, hy⟩
            · rfl
            · cases u; rfl }
      let A₀ : Matrix s₀ s₀ ℝ := principalSubmatrix A s₀
      have hA₀ : A₀.IsNonsingularMMatrix := by
        rw [show A₀ = A.submatrix Subtype.val Subtype.val from principalSubmatrix_def A s₀]
        exact hA.submatrix_of_injective Subtype.val_injective
      have hsub_eq : (M.submatrix (Subtype.val : s → ι ⊕ Unit) Subtype.val).submatrix e e =
          borderedMatrix A₀ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ α) 1 := by
        ext (r | u) (c | v) <;> simp [M, A₀, e]
      have hdet_eq : M.principalMinor s =
          (borderedMatrix A₀ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ α) 1).det := by
        rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e, hsub_eq]
      rw [hdet_eq, det_borderedMatrix_eq hA₀.isUnit]
      set q₀ : ℝ := ∑ r : s₀, ∑ c : s₀, A₀⁻¹ r c
      have hq₀_le : q₀ ≤ q - t := by
        have hstep1 : q₀ ≤ ∑ r : s₀, ∑ c : s₀, A⁻¹ r.1 c.1 :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦
            principalSubmatrix_inv_le_inv hA s₀ r c
        have hstep2 : ∑ r : s₀, ∑ c : s₀, A⁻¹ r.1 c.1 = ∑ r ∈ s₀, ∑ c ∈ s₀, A⁻¹ r c := by
          trans ∑ r : s₀, ∑ c ∈ s₀, A⁻¹ r.1 c
          · exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_coe_sort s₀ (fun c ↦ A⁻¹ r.1 c)
          · exact Finset.sum_coe_sort s₀ (fun r ↦ ∑ c ∈ s₀, A⁻¹ r c)
        have hstep3 : ∑ r ∈ s₀, ∑ c ∈ s₀, A⁻¹ r c ≤ ∑ c ∈ s₀, ∑ r : ι, A⁻¹ r c := by
          have hswap : ∑ r ∈ s₀, ∑ c ∈ s₀, A⁻¹ r c = ∑ c ∈ s₀, ∑ r ∈ s₀, A⁻¹ r c :=
            Finset.sum_comm (f := fun r c ↦ A⁻¹ r c)
          rw [hswap]
          exact Finset.sum_le_sum fun c _ ↦
            Finset.sum_le_univ_sum_of_nonneg (fun r ↦ hA.inv_nonneg r c)
        have hstep4 : ∑ c ∈ s₀, ∑ r : ι, A⁻¹ r c ≤ q - ∑ r : ι, A⁻¹ r j₀ := by
          rw [hq_eq]
          have hsub_erase : s₀ ⊆ Finset.univ.erase j₀ := by
            intro c hc
            exact Finset.mem_erase.mpr ⟨fun h ↦ hj₀ (h ▸ hc), Finset.mem_univ c⟩
          have hle_erase : ∑ c ∈ s₀, ∑ r : ι, A⁻¹ r c ≤
              ∑ c ∈ Finset.univ.erase j₀, ∑ r : ι, A⁻¹ r c :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_erase (fun c _ _ ↦ (hcol_pos c).le)
          have hadd := Finset.add_sum_erase (Finset.univ : Finset ι)
            (fun c ↦ ∑ r : ι, A⁻¹ r c) (Finset.mem_univ j₀)
          linarith
        have ht_le_j₀ : t ≤ ∑ r : ι, A⁻¹ r j₀ :=
          Finset.inf'_le (f := fun j : ι ↦ ∑ i : ι, A⁻¹ i j) (Finset.mem_univ j₀)
        linarith
      have hschur_pos : 0 < 1 + α * q₀ := by
        have h1 : α * (q - t) ≤ α * q₀ := mul_le_mul_of_nonpos_left hq₀_le hα_neg.le
        have h2 : -1 < α * (q - t) := by
          have hmul := mul_lt_mul_of_pos_right hα_lo hqt_pos
          rwa [div_mul_cancel₀ (-1 : ℝ) hqt_pos.ne'] at hmul
        linarith
      have hdot₀ : (fun _ : s₀ ↦ α) ⬝ᵥ (A₀⁻¹ *ᵥ fun _ : s₀ ↦ (-1 : ℝ)) = -(α * q₀) := by
        simp only [dotProduct, Matrix.mulVec, mul_neg, mul_one, Finset.sum_neg_distrib,
          ← Finset.mul_sum, q₀]
      rw [hdot₀, sub_neg_eq_add]
      exact mul_pos hA₀.det_pos hschur_pos
    · let f : s → ι := fun x ↦ match hx : x.1 with
        | Sum.inl i => i
        | Sum.inr u => absurd (by cases u; exact hx ▸ x.2) hu
      have hf_inj : Function.Injective f := by
        intro x y hxy
        rcases x with ⟨a | u, hx⟩
        · rcases y with ⟨b | v, hy⟩
          · exact Subtype.ext (congrArg Sum.inl hxy)
          · cases v; exact absurd hy hu
        · cases u; exact absurd hx hu
      have hsub_eq : M.submatrix (Subtype.val : s → ι ⊕ Unit) Subtype.val =
          A.submatrix f f := by
        ext ⟨a | u, ha⟩ ⟨b | v, hb⟩
        · simp [M, f]
        · cases v; exact absurd hb hu
        · cases u; exact absurd ha hu
        · cases u; exact absurd ha hu
      rw [Matrix.principalMinor_def, hsub_eq]
      exact (hA.submatrix_of_injective hf_inj).det_pos
  rw [isNMatrix_iff]
  refine ⟨hMZ, hMdet_neg, fun s hs_ne ↦ ?_⟩
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨principalSubmatrix_isZMatrix hMZ s, ?_⟩
  rw [Matrix.isPMatrix_iff]
  intro t ht
  rw [principalMinor_principalSubmatrix]
  let e : s ↪ ι ⊕ Unit := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap_ne : (t.map e).Nonempty := ht.map
  have hmap_univ : t.map e ≠ Finset.univ := by
    intro h
    apply hs_ne
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ t.map e := h.symm ▸ Finset.mem_univ x
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  exact hminor_pos (t.map e) hmap_ne hmap_univ

end SpectralN0AndN

/-! ### 2. $F_0$-matrix characterizations: Theorems 2.4, 2.5, 2.6, and 2.7 (`main.tex:206-235`) -/

section F0Characterizations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jacobi's complementary minor identity for principal minors of an invertible matrix:
`A.det * A⁻¹.principalMinor s = A.principalMinor sᶜ`. -/
theorem det_mul_principalMinor_inv {A : Matrix ι ι ℝ} (hA : IsUnit A) (s : Finset ι) :
    A.det * A⁻¹.principalMinor s = A.principalMinor sᶜ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  let e : (sᶜ : Finset ι) ⊕ (s : Finset ι) ≃ ι :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => i.1
        | Sum.inr i => i.1
      invFun := fun i ↦ if hi : i ∈ s then Sum.inr ⟨i, hi⟩
        else Sum.inl ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := fun x ↦ by
        cases x with
        | inl i =>
          have hni : i.1 ∉ s := Finset.mem_compl.mp i.2
          simp [hni]
        | inr i =>
          simp [i.2]
      right_inv := fun i ↦ by
        by_cases hi : i ∈ s <;> simp [hi] }
  let B : Matrix ((sᶜ : Finset ι) ⊕ (s : Finset ι)) ((sᶜ : Finset ι) ⊕ (s : Finset ι)) ℝ :=
    A.submatrix e e
  let C : Matrix ((sᶜ : Finset ι) ⊕ (s : Finset ι)) ((sᶜ : Finset ι) ⊕ (s : Finset ι)) ℝ :=
    A⁻¹.submatrix e e
  have hBC : B * C = Matrix.fromBlocks 1 0 0 1 := by
    have hmul : B * C = 1 := by
      ext x y
      rw [Matrix.mul_apply]
      change ∑ k, A (e x) (e k) * A⁻¹ (e k) (e y) = (1 : Matrix _ _ ℝ) x y
      rw [Equiv.sum_comp e (fun k ↦ A (e x) k * A⁻¹ k (e y)), ← Matrix.mul_apply,
        Matrix.mul_nonsing_inv A hdet]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, e.injective.ne hxy]
    rw [hmul]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [← Matrix.fromBlocks_toBlocks B, ← Matrix.fromBlocks_toBlocks C,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hBC
  have hBM : B * Matrix.fromBlocks 1 C.toBlocks₁₂ 0 C.toBlocks₂₂ =
      Matrix.fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ 1 := by
    rw [← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply]
    simp [hBC.2.1, hBC.2.2.2]
  have hdet_eq := congrArg Matrix.det hBM
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, one_mul, mul_one] at hdet_eq
  have hBdet : B.det = A.det := Matrix.det_submatrix_equiv_self e A
  have hB11 : B.toBlocks₁₁.det = A.principalMinor sᶜ := by
    rw [Matrix.principalMinor_def]; rfl
  have hC22 : C.toBlocks₂₂.det = A⁻¹.principalMinor s := by
    rw [Matrix.principalMinor_def]; rfl
  rwa [hBdet, hB11, hC22] at hdet_eq

/-- For an invertible matrix `A`, `A⁻¹.principalMinor s = A.det⁻¹ * A.principalMinor sᶜ`. -/
theorem principalMinor_inv_eq {A : Matrix ι ι ℝ} (hA : IsUnit A) (s : Finset ι) :
    A⁻¹.principalMinor s = A.det⁻¹ * A.principalMinor sᶜ := by
  have hdet0 : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  rw [← det_mul_principalMinor_inv hA s, ← mul_assoc, inv_mul_cancel₀ hdet0, one_mul]

/-- **Theorem 2.4** (`\cite[Theorem 2.3]{chen}`, `main.tex:206-208`): a real square matrix `A` of
order `n ≥ 3` is an $F_0$-matrix if and only if `A = t • 1 - B` for some `B ≥ 0` and `t`
satisfying `ρ_{n-2}(B) ≤ t < ρ_{n-1}(B)`. -/
theorem isF0Matrix_iff_exists_repr (hcard : 3 ≤ Fintype.card ι) {A : Matrix ι ι ℝ} :
    IsF0Matrix A ↔
      ∃ (t : ℝ) (B : Matrix ι ι ℝ), 0 ≤ t ∧ B.IsEntrywiseNonneg ∧
        maxPrincipalPerronRoot B (Fintype.card ι - 2) ≤ t ∧
        t < maxPrincipalPerronRoot B (Fintype.card ι - 1) ∧
        A = t • (1 : Matrix ι ι ℝ) - B := by
  rw [isF0Matrix_iff]
  constructor
  · rintro ⟨_, hZ, hMsub, ⟨s, hs_card, hs_N0⟩⟩
    obtain ⟨t, ht_pos, hB⟩ := exists_shift_nonneg_of_isZMatrix hZ
    let B : Matrix ι ι ℝ := t • (1 : Matrix ι ι ℝ) - A
    have hA_eq : A = t • (1 : Matrix ι ι ℝ) - B := by ext i j; simp [B]
    refine ⟨t, B, ht_pos.le, hB, ?_, ?_, hA_eq⟩
    · rw [maxPrincipalPerronRoot_le_iff ht_pos.le]
      intro u hu
      have hMu : (t • (1 : Matrix u u ℝ) - principalSubmatrix B u).IsMMatrix := by
        rw [← principalSubmatrix_smul_one_sub, ← hA_eq]
        exact hMsub u (by omega)
      exact perronRoot_le_of_isMMatrix_smul_one_sub ht_pos.le
        (principalSubmatrix_isEntrywiseNonneg hB u) hMu
    · rw [lt_maxPrincipalPerronRoot_iff ht_pos.le]
      refine ⟨s, hs_card, ?_⟩
      by_contra hle
      push Not at hle
      have hMs : (principalSubmatrix A s).IsMMatrix := by
        rw [hA_eq, principalSubmatrix_smul_one_sub]
        exact ⟨t, principalSubmatrix B s, ht_pos.le,
          principalSubmatrix_isEntrywiseNonneg hB s, hle, rfl⟩
      linarith [hMs.det_nonneg, (isN0Matrix_iff.mp hs_N0).2.1]
  · rintro ⟨t, B, ht0, hB, hmax2, hlt1, rfl⟩
    have hZ : (t • (1 : Matrix ι ι ℝ) - B).IsZMatrix := isZMatrix_smul_one_sub_of_nonneg t hB
    have hMsub : ∀ u : Finset ι, u.card ≤ Fintype.card ι - 2 →
        (principalSubmatrix (t • (1 : Matrix ι ι ℝ) - B) u).IsMMatrix := by
      intro u hu
      obtain ⟨u', hu_sub, hu'_card⟩ := Finset.exists_superset_card_eq hu (by omega)
      have hρu' : Matrix.perronRoot (principalSubmatrix B u') ≤ t :=
        (perronRoot_principalSubmatrix_le_maxPrincipalPerronRoot B hu'_card).trans hmax2
      have hρ_le : Matrix.perronRoot (principalSubmatrix B u) ≤
          Matrix.perronRoot (principalSubmatrix B u') :=
        perronRoot_principalSubmatrix_mono hB hu_sub
      rw [principalSubmatrix_smul_one_sub]
      exact ⟨t, principalSubmatrix B u, ht0,
        principalSubmatrix_isEntrywiseNonneg hB u, hρ_le.trans hρu', rfl⟩
    obtain ⟨s, hs_card, hs_lt⟩ := (lt_maxPrincipalPerronRoot_iff ht0).mp hlt1
    have hs_nonempty : Nonempty s := by
      have hpos : 0 < s.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨x, hx⟩⟩
    have hs_N0 : IsN0Matrix (principalSubmatrix (t • (1 : Matrix ι ι ℝ) - B) s) := by
      rw [isN0Matrix_iff]
      have hsub_s : ∀ u : Finset s, u ≠ Finset.univ →
          (principalSubmatrix (principalSubmatrix (t • (1 : Matrix ι ι ℝ) - B) s) u).IsMMatrix := by
        intro u hu
        let e : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
        have hu_card : (u.map e).card ≤ Fintype.card ι - 2 := by
          rw [Finset.card_map]
          have hlt_s : u.card < Fintype.card s :=
            Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hu)
          rw [Fintype.card_coe, hs_card] at hlt_s
          omega
        exact isMMatrix_principalSubmatrix_principalSubmatrix (hMsub (u.map e) hu_card)
      refine ⟨principalSubmatrix_isZMatrix hZ s, ?_, hsub_s⟩
      rw [principalSubmatrix_smul_one_sub]
      refine det_neg_of_smul_one_sub_of_proper_isMMatrix
        (principalSubmatrix_isEntrywiseNonneg hB s) hs_lt ?_
      intro u hu
      rw [← principalSubmatrix_smul_one_sub]
      exact hsub_s u hu
    exact ⟨hcard, hZ, hMsub, ⟨s, hs_card, hs_N0⟩⟩

/-- Section 2 (`main.tex:210-213`): every $F_0$-matrix `M` can be symmetrically permuted into a
bordered block matrix `borderedMatrix A b c d` where `A` is an $N_0$-matrix, `b ≤ 0`, `c ≤ 0`,
and `0 ≤ d`. -/
theorem isF0Matrix_exists_borderedMatrix {M : Matrix ι ι ℝ} (hM : IsF0Matrix M) :
    ∃ (k : ι) (e : (({k} : Finset ι)ᶜ : Finset ι) ⊕ Unit ≃ ι)
      (A : Matrix (({k} : Finset ι)ᶜ : Finset ι) (({k} : Finset ι)ᶜ : Finset ι) ℝ)
      (b c : (({k} : Finset ι)ᶜ : Finset ι) → ℝ) (d : ℝ),
      M.submatrix e e = borderedMatrix A b c d ∧
      A = principalSubmatrix M {k}ᶜ ∧
      IsN0Matrix A ∧ (∀ i, b i ≤ 0) ∧ (∀ i, c i ≤ 0) ∧ 0 ≤ d := by
  obtain ⟨hcard, hZ, _, ⟨s, hs_card, hs_N0⟩⟩ := isF0Matrix_iff.mp hM
  have hsc_card : sᶜ.card = 1 := by
    rw [Finset.card_compl]
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hsc_card
  have hs_eq : s = {k}ᶜ := by
    rw [← compl_compl s, hk]
  subst hs_eq
  let e : (({k} : Finset ι)ᶜ : Finset ι) ⊕ Unit ≃ ι :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => i.1
        | Sum.inr _ => k
      invFun := fun i ↦ if hi : i = k then Sum.inr ()
        else Sum.inl ⟨i, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hi)⟩
      left_inv := fun x ↦ by
        cases x with
        | inl i =>
          have hne : i.1 ≠ k := Finset.notMem_singleton.mp (Finset.mem_compl.mp i.2)
          simp [hne]
        | inr u =>
          cases u; simp
      right_inv := fun i ↦ by
        by_cases hi : i = k <;> simp [hi] }
  let A := principalSubmatrix M {k}ᶜ
  let b : (({k} : Finset ι)ᶜ : Finset ι) → ℝ := fun i ↦ M i.1 k
  let c : (({k} : Finset ι)ᶜ : Finset ι) → ℝ := fun j ↦ M k j.1
  let d : ℝ := M k k
  refine ⟨k, e, A, b, c, d, ?_, rfl, hs_N0, ?_, ?_, hM.diag_nonneg k⟩
  · ext (i | u) (j | v) <;> simp [e, A, b, c, d]
  · intro i
    have hne : i.1 ≠ k := Finset.notMem_singleton.mp (Finset.mem_compl.mp i.2)
    exact (Matrix.isZMatrix_iff.mp hZ) hne
  · intro j
    have hne : k ≠ j.1 := (Finset.notMem_singleton.mp (Finset.mem_compl.mp j.2)).symm
    exact (Matrix.isZMatrix_iff.mp hZ) hne

/-- Every $F_0$-matrix has nonpositive determinant (`main.tex:217-219`). -/
theorem IsF0Matrix.det_nonpos {A : Matrix ι ι ℝ} (hA : IsF0Matrix A) : A.det ≤ 0 := by
  obtain ⟨_, e, B, b, c, d, hsub, _, hBN0, hb, hc, hd⟩ := isF0Matrix_exists_borderedMatrix hA
  have hdet_eq : A.det = (borderedMatrix B b c d).det := by
    rw [← Matrix.det_submatrix_equiv_self e A, hsub]
  rw [hdet_eq, det_borderedMatrix_eq hBN0.isUnit]
  have hquad_nonpos : c ⬝ᵥ (B⁻¹ *ᵥ b) ≤ 0 := by
    rw [dotProduct]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    refine mul_nonpos_of_nonpos_of_nonneg (hc i) ?_
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hBN0.inv_nonpos i j) (hb j)
  exact mul_nonpos_of_nonpos_of_nonneg (isN0Matrix_iff.mp hBN0).2.1.le (by linarith)

/-- **Theorem 2.5** (`\label{f0mot}`, `\cite[Theorem 3.1]{john}`, `main.tex:217-219`):
if `A` is a nonsingular $F_0$-matrix, then `A.det < 0`, `A⁻¹` is a $Z$-matrix, and `A⁻¹` has at
least one strictly positive diagonal entry. -/
theorem IsF0Matrix.det_neg_and_inv_isZMatrix_and_exists_diag_pos {A : Matrix ι ι ℝ}
    (hA : IsF0Matrix A) (hu : IsUnit A) :
    A.det < 0 ∧ A⁻¹.IsZMatrix ∧ ∃ k : ι, 0 < A⁻¹ k k := by
  have hdet0 : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hu)
  have hdet_neg : A.det < 0 := lt_of_le_of_ne hA.det_nonpos hdet0
  obtain ⟨_, hZ, hMsub, _⟩ := isF0Matrix_iff.mp hA
  have hinvZ : A⁻¹.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    have hcard_pair : ({i, j} : Finset ι)ᶜ.card ≤ Fintype.card ι - 2 := by
      rw [Finset.card_compl, Finset.card_pair hij]
    have hadj : 0 ≤ A.adjugate i j :=
      adjugate_apply_nonneg_of_isMMatrix_compl_pair hZ hij (hMsub {i, j}ᶜ hcard_pair)
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    simp only [Ring.inverse_eq_inv']
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hdet_neg.le) hadj
  obtain ⟨k, _, B, _, _, _, _, hB_eq, hBN0, _, _, _⟩ := isF0Matrix_exists_borderedMatrix hA
  have hdiag_pos : 0 < A⁻¹ k k := by
    have hminor : A⁻¹.principalMinor {k} = A.det⁻¹ * A.principalMinor {k}ᶜ :=
      principalMinor_inv_eq hu {k}
    have h2 : A.principalMinor {k}ᶜ < 0 := by
      rw [← det_principalSubmatrix, ← hB_eq]
      exact (isN0Matrix_iff.mp hBN0).2.1
    rw [← principalMinor_singleton A⁻¹ k, hminor]
    exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hdet_neg) h2
  exact ⟨hdet_neg, hinvZ, ⟨k, hdiag_pos⟩⟩

/-- **Theorem 2.7** (`\cite[Lemma 4.1]{smith2}`, `main.tex:232-234`): if `A` is a nonsingular
$F_0$-matrix, then all principal minors of `A⁻¹` of order at least two are nonpositive. -/
theorem IsF0Matrix.inv_principalMinor_nonpos {A : Matrix ι ι ℝ}
    (hA : IsF0Matrix A) (hu : IsUnit A) {s : Finset ι} (hs : 2 ≤ s.card) :
    A⁻¹.principalMinor s ≤ 0 := by
  have hdet_neg : A.det < 0 := (hA.det_neg_and_inv_isZMatrix_and_exists_diag_pos hu).1
  have hsc_card : sᶜ.card ≤ Fintype.card ι - 2 := by
    rw [Finset.card_compl]
    omega
  have hsc_nn : 0 ≤ A.principalMinor sᶜ := by
    rw [← det_principalSubmatrix]
    exact ((isF0Matrix_iff.mp hA).2.2.1 sᶜ hsc_card).det_nonneg
  rw [principalMinor_inv_eq hu s]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hdet_neg.le) hsc_nn

/-- **Theorem 2.6** (`\label{charf0}`, `\cite[Theorem 2.4]{chen}`, `main.tex:223-228`):
for `n ≥ 3`, a nonsingular $Z$-matrix `M` is an $F_0$-matrix if and only if:
(1) `M.det < 0`;
(2) all principal minors of `M⁻¹` of order at least two are nonpositive; and
(3) `M⁻¹` has at least one positive diagonal entry. -/
theorem isF0Matrix_iff_det_neg_and_inv_principalMinors (hcard : 3 ≤ Fintype.card ι)
    {M : Matrix ι ι ℝ} (hZ : M.IsZMatrix) (hu : IsUnit M) :
    IsF0Matrix M ↔
      M.det < 0 ∧
        (∀ s : Finset ι, 2 ≤ s.card → M⁻¹.principalMinor s ≤ 0) ∧
        ∃ i : ι, 0 < M⁻¹ i i := by
  constructor
  · intro hF
    have h25 := hF.det_neg_and_inv_isZMatrix_and_exists_diag_pos hu
    exact ⟨h25.1, fun s hs ↦ hF.inv_principalMinor_nonpos hu hs, h25.2.2⟩
  · rintro ⟨hdet, hmin, ⟨k, hk⟩⟩
    rw [isF0Matrix_iff]
    have hMsub : ∀ t : Finset ι, t.card ≤ Fintype.card ι - 2 →
        (principalSubmatrix M t).IsMMatrix := by
      intro t ht
      refine isMMatrix_of_isZMatrix_of_principalMinor_nonneg (principalSubmatrix_isZMatrix hZ t) ?_
      intro u
      rw [principalMinor_principalSubmatrix]
      let e : t ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      have hcard_map : (u.map e).card ≤ Fintype.card ι - 2 := by
        rw [Finset.card_map]
        exact (Finset.card_le_univ u).trans (by rw [Fintype.card_coe]; exact ht)
      have hcard_compl : 2 ≤ (u.map e)ᶜ.card := by
        rw [Finset.card_compl]
        omega
      have hjac := det_mul_principalMinor_inv hu (u.map e)ᶜ
      rw [compl_compl] at hjac
      rw [← hjac]
      exact mul_nonneg_of_nonpos_of_nonpos hdet.le (hmin (u.map e)ᶜ hcard_compl)
    refine ⟨hcard, hZ, hMsub, ⟨{k}ᶜ, ?_, ?_⟩⟩
    · rw [Finset.card_compl, Finset.card_singleton]
    · rw [isN0Matrix_iff]
      refine ⟨principalSubmatrix_isZMatrix hZ {k}ᶜ, ?_, ?_⟩
      · rw [det_principalSubmatrix, ← det_mul_principalMinor_inv hu {k},
          principalMinor_singleton M⁻¹ k]
        exact mul_neg_of_neg_of_pos hdet hk
      · intro u hu_ne
        let e : (({k} : Finset ι)ᶜ : Finset ι) ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
        have hu_card : (u.map e).card ≤ Fintype.card ι - 2 := by
          rw [Finset.card_map]
          have hlt : u.card < Fintype.card (({k} : Finset ι)ᶜ : Finset ι) :=
            Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hu_ne)
          rw [Fintype.card_coe, Finset.card_compl, Finset.card_singleton] at hlt
          omega
        exact isMMatrix_principalSubmatrix_principalSubmatrix (hMsub (u.map e) hu_card)

end F0Characterizations

/-! ### 3. Lemma 4.2: $2 \times 2$ $N_0$-matrices (`\label{aux}`, `main.tex:359-385`) -/

section Lemma42

/-- **Lemma 4.2** (`\label{aux}`, `main.tex:359-385`): a $2 \times 2$ real matrix `A` is an
$N_0$-matrix if and only if its entries satisfy `0 ≤ A 0 0`, `0 ≤ A 1 1`, `A 0 1 < 0`,
`A 1 0 < 0`, and `A 0 0 * A 1 1 < A 0 1 * A 1 0`. -/
theorem isN0Matrix_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsN0Matrix A ↔
      0 ≤ A 0 0 ∧ 0 ≤ A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0 ∧ A 0 0 * A 1 1 < A 0 1 * A 1 0 := by
  rw [isN0Matrix_iff]
  constructor
  · rintro ⟨hZ, hdet, hsub⟩
    have h00 : 0 ≤ A 0 0 := (isN0Matrix_iff.mpr ⟨hZ, hdet, hsub⟩).diag_nonneg (by simp) 0
    have h11 : 0 ≤ A 1 1 := (isN0Matrix_iff.mpr ⟨hZ, hdet, hsub⟩).diag_nonneg (by simp) 1
    have h01_le : A 0 1 ≤ 0 := (Matrix.isZMatrix_iff.mp hZ) (by decide)
    have h10_le : A 1 0 ≤ 0 := (Matrix.isZMatrix_iff.mp hZ) (by decide)
    rw [Matrix.det_fin_two] at hdet
    have hprod_pos : 0 < A 0 1 * A 1 0 := by
      have : 0 ≤ A 0 0 * A 1 1 := mul_nonneg h00 h11
      linarith
    have h01_lt : A 0 1 < 0 := by
      rcases lt_or_eq_of_le h01_le with h | h
      · exact h
      · rw [h, zero_mul] at hprod_pos; exact absurd hprod_pos (lt_irrefl 0)
    have h10_lt : A 1 0 < 0 := by
      rcases lt_or_eq_of_le h10_le with h | h
      · exact h
      · rw [h, mul_zero] at hprod_pos; exact absurd hprod_pos (lt_irrefl 0)
    exact ⟨h00, h11, h01_lt, h10_lt, by linarith⟩
  · rintro ⟨h00, h11, h01, h10, hdet⟩
    have hZ : A.IsZMatrix := by
      rw [Matrix.isZMatrix_iff]
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01.le
      · exact h10.le
      · exact absurd rfl hij
    refine ⟨hZ, by rw [Matrix.det_fin_two]; linarith, fun s hs ↦ ?_⟩
    refine isMMatrix_of_isZMatrix_of_principalMinor_nonneg (principalSubmatrix_isZMatrix hZ s) ?_
    intro u
    rw [principalMinor_principalSubmatrix]
    let e : s ↪ Fin 2 := ⟨Subtype.val, Subtype.val_injective⟩
    have hcard_lt : (u.map e).card < 2 := by
      rw [Finset.card_map]
      have h1 : u.card ≤ s.card := by simpa using Finset.card_le_univ u
      have h2 : s.card < 2 := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
      omega
    have h01 : (u.map e).card = 0 ∨ (u.map e).card = 1 := by omega
    rcases h01 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Matrix.principalMinor_empty]; exact zero_le_one
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
      rw [hk, principalMinor_singleton]
      fin_cases k
      · exact h00
      · exact h11

/-- **Lemma 4.2** (`\label{aux}`, `main.tex:359-385`, four explicit forms `(form1)`–`(form4)`):
every $2 \times 2$ $N_0$-matrix has one of the four sign-pattern forms listed in Lemma 4.2. -/
theorem isN0Matrix_fin_two_cases {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsN0Matrix A) :
    (A 0 0 = 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0) ∨
    (0 < A 0 0 ∧ A 1 1 = 0 ∧ A 0 1 < 0 ∧ A 1 0 < 0) ∨
    (A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 < 0 ∧ A 1 0 < 0) ∨
    (0 < A 0 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0 ∧ A 0 0 * A 1 1 < A 0 1 * A 1 0) := by
  obtain ⟨h00, h11, h01, h10, hdet⟩ := (isN0Matrix_fin_two_iff A).mp hA
  rcases eq_or_lt_of_le h00 with h0 | h0 <;> rcases eq_or_lt_of_le h11 with h1 | h1
  · exact Or.inr (Or.inr (Or.inl ⟨h0.symm, h1.symm, h01, h10⟩))
  · exact Or.inl ⟨h0.symm, h1, h01, h10⟩
  · exact Or.inr (Or.inl ⟨h0, h1.symm, h01, h10⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h01, h10, hdet⟩))

end Lemma42

end Papers.arxiv_2305_05547
