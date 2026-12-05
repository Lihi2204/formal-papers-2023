module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laureano González-Vega, J. Rafael Sendra,
   Juana Sendra, "Eigenvalues of Real Matrices with Prescribed Principal Minors Sign and
   Descartes Law of Signs", arXiv:2305.08861 (v1), https://arxiv.org/abs/2305.08861v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08861.Descartes
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Characteristic Polynomial, Eigenvalue Counts, and Spectral Bridges

Shared characteristic-polynomial coefficient formulas, real eigenvalue multiplicity counts,
spectrum and spectral-theorem bridges for real symmetric matrices, eigenvalue partition identities,
and sign-variation decompositions for `Papers.arxiv_2305_08861`.

## Main declarations

- `charPoly`, `charPoly_def`, `charPoly_coeff_sub_eq`, `charPoly_coeff_zero_eq`,
  `charPoly_comp_neg_X_coeff_sub_eq`.
- `posEigenvalueCount`, `negEigenvalueCount`, `nonnegEigenvalueCount`, `nonposEigenvalueCount`,
  and their `_def` lemmas.
- `mem_roots_charPoly_iff_mem_spectrum`, `negEigenvalueCount_eq_zero_iff_no_neg_spectrum`,
  `posEigenvalueCount_eq_zero_iff_no_pos_spectrum`, `isHermitian_of_isSymm`,
  `splits_charPoly_of_isSymm`, `roots_charPoly_card_of_isSymm`,
  `roots_charPoly_eq_map_eigenvalues_of_isSymm`, and the four
  `*_eq_card_eigenvalues_of_isSymm` lemmas.
- `nonneg_add_neg_eq_card_of_isSymm`, `nonpos_add_pos_eq_card_of_isSymm`,
  `pos_add_neg_eq_card_of_isSymm_of_det_ne_zero`, `polySignVariations_charPoly_eq`,
  `polySignVariations_charPoly_comp_neg_X_eq`.
- Sign and list helper lemmas: `neg_one_pow_signType_ne_zero`,
  `neg_one_pow_signType_mul_neg_one`, `list_ofFn_eq_append_singleton`,
  `list_ofFn_eq_replicate_append_singleton`, `sign_neg_one_pow_mul_of_pos`,
  `sign_neg_one_pow_succ_mul_of_pos`, `sign_neg_one_pow_succ_mul_of_nonneg`.

## Source notes

None.
-/

namespace Papers.arxiv_2305_08861

open Matrix Polynomial SignType

section CharPoly

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The characteristic polynomial `C_A(\lambda) = \det(\lambda \mathbb{I}_n - A)` of `A`. -/
@[expose] public noncomputable def charPoly (A : Matrix ι ι R) : R[X] :=
  A.charpoly

public section

/-- Definitional expansion of `charPoly`. -/
theorem charPoly_def (A : Matrix ι ι R) : charPoly A = A.charpoly :=
  rfl

/-- **Equation `\eqref{eq:caracteristico}`**: the coefficient `a_k` of `\lambda^{n - k}` in
`C_A(\lambda)` equals `(-1)^k E_k(A)`. -/
theorem charPoly_coeff_sub_eq (A : Matrix ι ι R) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (charPoly A).coeff (Fintype.card ι - k) = (-1 : R) ^ k * A.principalMinorSum k :=
  Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum A hk

/-- The constant term `a_n` of `C_A(\lambda)` equals `(-1)^n \det(A)`. -/
theorem charPoly_coeff_zero_eq (A : Matrix ι ι R) :
    (charPoly A).coeff 0 = (-1 : R) ^ Fintype.card ι * A.det := by
  have h := charPoly_coeff_sub_eq A (le_refl (Fintype.card ι))
  simpa [Matrix.principalMinorSum_card] using h

/-- **Equation `\eqref{eq-CAmenos}`**: the coefficient of `\lambda^{n - k}` in `C_A(-\lambda)`
equals `(-1)^n E_k(A)`. -/
theorem charPoly_comp_neg_X_coeff_sub_eq (A : Matrix ι ι R) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ((charPoly A).comp (-X)).coeff (Fintype.card ι - k) =
      (-1 : R) ^ Fintype.card ι * A.principalMinorSum k := by
  have hneg : (-X : R[X]) = C (-1) * X := by simp
  rw [hneg, Polynomial.comp_C_mul_X_coeff, mul_comm, charPoly_coeff_sub_eq A hk, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel hk]

end

end CharPoly

section EigenvalueCounts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of strictly positive real eigenvalues of `A` counted with algebraic multiplicity. -/
@[expose] public noncomputable def posEigenvalueCount (A : Matrix ι ι ℝ) : ℕ :=
  (charPoly A).roots.countP (0 < ·)

/-- Number of strictly negative real eigenvalues of `A` counted with algebraic multiplicity. -/
@[expose] public noncomputable def negEigenvalueCount (A : Matrix ι ι ℝ) : ℕ :=
  (charPoly A).roots.countP (· < 0)

/-- Number of nonnegative real eigenvalues of `A` counted with algebraic multiplicity. -/
@[expose] public noncomputable def nonnegEigenvalueCount (A : Matrix ι ι ℝ) : ℕ :=
  (charPoly A).roots.countP (0 ≤ ·)

/-- Number of nonpositive real eigenvalues of `A` counted with algebraic multiplicity. -/
@[expose] public noncomputable def nonposEigenvalueCount (A : Matrix ι ι ℝ) : ℕ :=
  (charPoly A).roots.countP (· ≤ 0)

public section

/-- Definitional expansion of `posEigenvalueCount`. -/
theorem posEigenvalueCount_def (A : Matrix ι ι ℝ) :
    posEigenvalueCount A = (charPoly A).roots.countP (0 < ·) :=
  rfl

/-- Definitional expansion of `negEigenvalueCount`. -/
theorem negEigenvalueCount_def (A : Matrix ι ι ℝ) :
    negEigenvalueCount A = (charPoly A).roots.countP (· < 0) :=
  rfl

/-- Definitional expansion of `nonnegEigenvalueCount`. -/
theorem nonnegEigenvalueCount_def (A : Matrix ι ι ℝ) :
    nonnegEigenvalueCount A = (charPoly A).roots.countP (0 ≤ ·) :=
  rfl

/-- Definitional expansion of `nonposEigenvalueCount`. -/
theorem nonposEigenvalueCount_def (A : Matrix ι ι ℝ) :
    nonposEigenvalueCount A = (charPoly A).roots.countP (· ≤ 0) :=
  rfl

/-- Membership in `(charPoly A).roots` coincides with membership in `spectrum ℝ A`. -/
theorem mem_roots_charPoly_iff_mem_spectrum {A : Matrix ι ι ℝ} {μ : ℝ} :
    μ ∈ (charPoly A).roots ↔ μ ∈ spectrum ℝ A := by
  rw [charPoly_def, Polynomial.mem_roots A.charpoly_monic.ne_zero,
    Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- `A` has zero negative eigenvalues iff `spectrum ℝ A` contains no negative real numbers. -/
theorem negEigenvalueCount_eq_zero_iff_no_neg_spectrum {A : Matrix ι ι ℝ} :
    negEigenvalueCount A = 0 ↔ ∀ μ : ℝ, μ < 0 → μ ∉ spectrum ℝ A := by
  rw [negEigenvalueCount_def, Multiset.countP_eq_zero]
  refine ⟨fun h μ hμ hmem ↦ h μ (mem_roots_charPoly_iff_mem_spectrum.mpr hmem) hμ,
    fun h μ hmem hμ ↦ h μ hμ (mem_roots_charPoly_iff_mem_spectrum.mp hmem)⟩

/-- `A` has zero positive eigenvalues iff `spectrum ℝ A` contains no positive real numbers. -/
theorem posEigenvalueCount_eq_zero_iff_no_pos_spectrum {A : Matrix ι ι ℝ} :
    posEigenvalueCount A = 0 ↔ ∀ μ : ℝ, 0 < μ → μ ∉ spectrum ℝ A := by
  rw [posEigenvalueCount_def, Multiset.countP_eq_zero]
  refine ⟨fun h μ hμ hmem ↦ h μ (mem_roots_charPoly_iff_mem_spectrum.mpr hmem) hμ,
    fun h μ hmem hμ ↦ h μ hμ (mem_roots_charPoly_iff_mem_spectrum.mp hmem)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A real symmetric matrix is Hermitian. -/
theorem isHermitian_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) : A.IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hA.apply]

/-- The characteristic polynomial of a real symmetric matrix splits over `ℝ`. -/
theorem splits_charPoly_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) : (charPoly A).Splits :=
  (isHermitian_of_isSymm hA).splits_charpoly

/-- The characteristic polynomial of a real symmetric `n × n` matrix has `n` real roots counted
with multiplicity. -/
theorem roots_charPoly_card_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (charPoly A).roots.card = Fintype.card ι := by
  rw [← (splits_charPoly_of_isSymm hA).natDegree_eq_card_roots, charPoly_def,
    Matrix.charpoly_natDegree_eq_dim]

/-- The multiset of roots of `charPoly A` for symmetric `A` equals the image of `Finset.univ.val`
under `(isHermitian_of_isSymm hSymm).eigenvalues`. -/
theorem roots_charPoly_eq_map_eigenvalues_of_isSymm {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) :
    (charPoly A).roots =
      Multiset.map (isHermitian_of_isSymm hSymm).eigenvalues Finset.univ.val := by
  rw [charPoly_def, (isHermitian_of_isSymm hSymm).roots_charpoly_eq_eigenvalues]
  rfl

/-- For symmetric `A`, `posEigenvalueCount A` equals the number of indices `i` with
`0 < (isHermitian_of_isSymm hSymm).eigenvalues i`. -/
theorem posEigenvalueCount_eq_card_eigenvalues_of_isSymm {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) :
    posEigenvalueCount A =
      (Finset.univ.filter fun i ↦ 0 < (isHermitian_of_isSymm hSymm).eigenvalues i).card := by
  rw [posEigenvalueCount_def, roots_charPoly_eq_map_eigenvalues_of_isSymm hSymm,
    Multiset.countP_map]
  rfl

/-- For symmetric `A`, `negEigenvalueCount A` equals the number of indices `i` with
`(isHermitian_of_isSymm hSymm).eigenvalues i < 0`. -/
theorem negEigenvalueCount_eq_card_eigenvalues_of_isSymm {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) :
    negEigenvalueCount A =
      (Finset.univ.filter fun i ↦ (isHermitian_of_isSymm hSymm).eigenvalues i < 0).card := by
  rw [negEigenvalueCount_def, roots_charPoly_eq_map_eigenvalues_of_isSymm hSymm,
    Multiset.countP_map]
  rfl

/-- For symmetric `A`, `nonnegEigenvalueCount A` equals the number of indices `i` with
`0 ≤ (isHermitian_of_isSymm hSymm).eigenvalues i`. -/
theorem nonnegEigenvalueCount_eq_card_eigenvalues_of_isSymm {A : Matrix ι ι ℝ}
    (hSymm : A.IsSymm) :
    nonnegEigenvalueCount A =
      (Finset.univ.filter fun i ↦ 0 ≤ (isHermitian_of_isSymm hSymm).eigenvalues i).card := by
  rw [nonnegEigenvalueCount_def, roots_charPoly_eq_map_eigenvalues_of_isSymm hSymm,
    Multiset.countP_map]
  rfl

/-- For symmetric `A`, `nonposEigenvalueCount A` equals the number of indices `i` with
`(isHermitian_of_isSymm hSymm).eigenvalues i ≤ 0`. -/
theorem nonposEigenvalueCount_eq_card_eigenvalues_of_isSymm {A : Matrix ι ι ℝ}
    (hSymm : A.IsSymm) :
    nonposEigenvalueCount A =
      (Finset.univ.filter fun i ↦ (isHermitian_of_isSymm hSymm).eigenvalues i ≤ 0).card := by
  rw [nonposEigenvalueCount_def, roots_charPoly_eq_map_eigenvalues_of_isSymm hSymm,
    Multiset.countP_map]
  rfl

end

private lemma zero_notMem_roots_charPoly_of_det_ne_zero {A : Matrix ι ι ℝ} (hdet : A.det ≠ 0) :
    (0 : ℝ) ∉ (charPoly A).roots := by
  intro hmem
  have heval : (charPoly A).eval 0 = 0 :=
    (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hmem
  rw [← Polynomial.coeff_zero_eq_eval_zero, charPoly_coeff_zero_eq] at heval
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet heval

omit [Fintype ι] [DecidableEq ι] in
private lemma multiset_countP_add_not {α : Type*} (s : Multiset α) (P : α → Prop)
    [DecidablePred P] :
    s.countP P + s.countP (fun x ↦ ¬P x) = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : P a <;> simp [ha] <;> omega

public section

/-- For a symmetric `n × n` real matrix, the counts of nonnegative and negative eigenvalues sum
to `n`. -/
theorem nonneg_add_neg_eq_card_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    nonnegEigenvalueCount A + negEigenvalueCount A = Fintype.card ι := by
  have hpart := multiset_countP_add_not (charPoly A).roots (0 ≤ ·)
  have hcompl : (charPoly A).roots.countP (fun x ↦ ¬(0 ≤ x)) =
      (charPoly A).roots.countP (· < 0) :=
    Multiset.countP_congr rfl fun x _ ↦ by simp [not_le]
  rw [nonnegEigenvalueCount, negEigenvalueCount, ← hcompl, hpart, roots_charPoly_card_of_isSymm hA]

/-- For a symmetric `n × n` real matrix, the counts of nonpositive and positive eigenvalues sum
to `n`. -/
theorem nonpos_add_pos_eq_card_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    nonposEigenvalueCount A + posEigenvalueCount A = Fintype.card ι := by
  have hpart := multiset_countP_add_not (charPoly A).roots (· ≤ 0)
  have hcompl : (charPoly A).roots.countP (fun x ↦ ¬(x ≤ 0)) =
      (charPoly A).roots.countP (0 < ·) :=
    Multiset.countP_congr rfl fun x _ ↦ by simp [not_le]
  rw [nonposEigenvalueCount, posEigenvalueCount, ← hcompl, hpart, roots_charPoly_card_of_isSymm hA]

/-- For a nonsingular symmetric `n × n` real matrix, the counts of positive and negative
eigenvalues sum to `n`. -/
theorem pos_add_neg_eq_card_of_isSymm_of_det_ne_zero {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) :
    posEigenvalueCount A + negEigenvalueCount A = Fintype.card ι := by
  have h0 := zero_notMem_roots_charPoly_of_det_ne_zero hdet
  have heq : nonnegEigenvalueCount A = posEigenvalueCount A := by
    refine Multiset.countP_congr rfl fun x hx ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · simp [lt_asymm hlt, not_le_of_gt hlt]
    · exact absurd rfl hx0
    · simp [hgt, le_of_lt hgt]
  have hsum := nonneg_add_neg_eq_card_of_isSymm hA
  omega

end

end EigenvalueCounts

section SignVariations

private lemma sign_neg_one_pow_mul_real (m : ℕ) (x : ℝ) :
    SignType.sign ((-1 : ℝ) ^ m * x) = (-1 : SignType) ^ m * SignType.sign x := by
  rw [sign_mul]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    have hn1 : (-1 : ℝ) < 0 := by norm_num
    rw [pow_succ, pow_succ, sign_mul, ih, sign_neg hn1]

public section

/-- Sign-variation decomposition of `C_A(\lambda)` in terms of principal minor sums. -/
theorem polySignVariations_charPoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    polySignVariations (charPoly A) =
      List.signVariations
        ((1 : SignType) ::
          List.ofFn fun k : Fin (Fintype.card ι) ↦
            (-1 : SignType) ^ (k.val + 1) * SignType.sign (A.principalMinorSum (k.val + 1))) := by
  set n : ℕ := Fintype.card ι
  have hne : charPoly A ≠ 0 := A.charpoly_monic.ne_zero
  have hdeg : (charPoly A).natDegree = n := Matrix.charpoly_natDegree_eq_dim A
  rw [polySignVariations_def, Polynomial.signVariations, Polynomial.coeffList_of_ne_zero hne,
    ← List.signVariations_map_sign, hdeg]
  congr 1
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.map_cons]
  have hhead : SignType.sign ((charPoly A).coeff n) = 1 := by
    have hmon : (charPoly A).coeff n = 1 := hdeg ▸ A.charpoly_monic.leadingCoeff
    rw [hmon, sign_one]
  rw [hhead]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < n := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
    List.getElem_ofFn]
  have hsub : n - 1 - i = n - (i + 1) := by omega
  rw [hsub, charPoly_coeff_sub_eq A (by omega : i + 1 ≤ n), sign_neg_one_pow_mul_real]

/-- Sign-variation decomposition of `C_A(-\lambda)` in terms of principal minor sums. -/
theorem polySignVariations_charPoly_comp_neg_X_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    polySignVariations ((charPoly A).comp (-X)) =
      List.signVariations
        ((-1 : SignType) ^ Fintype.card ι ::
          List.ofFn fun k : Fin (Fintype.card ι) ↦
            (-1 : SignType) ^ Fintype.card ι *
              SignType.sign (A.principalMinorSum (k.val + 1))) := by
  set n : ℕ := Fintype.card ι
  have hC : charPoly A ≠ 0 := A.charpoly_monic.ne_zero
  have hne : (charPoly A).comp (-X) ≠ 0 := mt Polynomial.comp_neg_X_eq_zero_iff.mp hC
  have hdeg : ((charPoly A).comp (-X)).natDegree = n := by
    rw [Polynomial.natDegree_comp_neg_X, charPoly_def, Matrix.charpoly_natDegree_eq_dim]
  rw [polySignVariations_def, Polynomial.signVariations, Polynomial.coeffList_of_ne_zero hne,
    ← List.signVariations_map_sign, hdeg]
  congr 1
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.map_cons]
  have hhead : SignType.sign (((charPoly A).comp (-X)).coeff n) = (-1 : SignType) ^ n := by
    have h0 := charPoly_comp_neg_X_coeff_sub_eq A (Nat.zero_le n)
    simp only [Nat.sub_zero, Matrix.principalMinorSum_zero] at h0
    rw [h0, sign_neg_one_pow_mul_real, sign_one, mul_one]
  rw [hhead]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < n := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
    List.getElem_ofFn]
  have hsub : n - 1 - i = n - (i + 1) := by omega
  rw [hsub, charPoly_comp_neg_X_coeff_sub_eq A (by omega : i + 1 ≤ n), sign_neg_one_pow_mul_real]

/-- Every power `(-1 : SignType) ^ n` is nonzero. -/
theorem neg_one_pow_signType_ne_zero (n : ℕ) : ((-1 : SignType) ^ n) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    generalize (-1 : SignType) ^ n = s at ih ⊢
    cases s <;> simp at ih ⊢

/-- Multiplying `(-1 : SignType) ^ n` by `-1` negates it. -/
theorem neg_one_pow_signType_mul_neg_one (n : ℕ) :
    (-1 : SignType) ^ n * (-1 : SignType) = -((-1 : SignType) ^ n) := by
  cases (-1 : SignType) ^ n <;> decide

/-- Splitting `List.ofFn f` (`1 ≤ n`) into its prefix of length `n - 1` and its final element. -/
theorem list_ofFn_eq_append_singleton {n : ℕ} (hn : 1 ≤ n) (f : Fin n → SignType)
    (b : SignType) (hb : f ⟨n - 1, by omega⟩ = b) :
    List.ofFn f = (List.ofFn fun k : Fin (n - 1) ↦ f ⟨k.val, by omega⟩) ++ [b] := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  have hi : i < n := by simpa using hi₁
  simp only [List.getElem_ofFn]
  by_cases hilast : i = n - 1
  · subst hilast
    rw [List.getElem_append_right (by simp), List.getElem_singleton]
    exact hb
  · have hilt : i < n - 1 := by omega
    rw [List.getElem_append_left (by simp [hilt]), List.getElem_ofFn]

/-- Rewriting `List.ofFn f` (`1 ≤ n`) as `List.replicate (n - 1) c ++ [b]` when all prefix entries
equal `c` and the final entry equals `b`. -/
theorem list_ofFn_eq_replicate_append_singleton {n : ℕ} (hn : 1 ≤ n) (f : Fin n → SignType)
    (c b : SignType) (hc : ∀ k : Fin (n - 1), f ⟨k.val, by omega⟩ = c)
    (hb : f ⟨n - 1, by omega⟩ = b) :
    List.ofFn f = List.replicate (n - 1) c ++ [b] := by
  rw [list_ofFn_eq_append_singleton hn f b hb]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hilt : i < n - 1 := by simpa using hi₁
  simpa using hc ⟨i, hilt⟩

/-- If `0 < (-1)^k * x`, then `(-1)^k * sign(x) = 1`. -/
theorem sign_neg_one_pow_mul_of_pos {k : ℕ} {x : ℝ} (hx : 0 < (-1 : ℝ) ^ k * x) :
    (-1 : SignType) ^ k * SignType.sign x = 1 := by
  simpa [sign_neg_one_pow_mul_real] using sign_pos hx

/-- If `0 < (-1)^k * x`, then `(-1)^(k + 1) * sign(x) = -1`. -/
theorem sign_neg_one_pow_succ_mul_of_pos {k : ℕ} {x : ℝ} (hx : 0 < (-1 : ℝ) ^ k * x) :
    (-1 : SignType) ^ (k + 1) * SignType.sign x = -1 := by
  rw [pow_succ', mul_assoc, sign_neg_one_pow_mul_of_pos hx, mul_one]

/-- If `0 ≤ (-1)^k * x`, then `(-1)^(k + 1) * sign(x)` is `-1` or `0`. -/
theorem sign_neg_one_pow_succ_mul_of_nonneg {k : ℕ} {x : ℝ} (hx : 0 ≤ (-1 : ℝ) ^ k * x) :
    (-1 : SignType) ^ (k + 1) * SignType.sign x = -1 ∨
      (-1 : SignType) ^ (k + 1) * SignType.sign x = 0 := by
  rcases eq_or_lt_of_le hx with heq | hpos
  · right
    have hx0 : x = 0 := (mul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero _ (by norm_num))
    simp [hx0]
  · left
    exact sign_neg_one_pow_succ_mul_of_pos hpos

end

end SignVariations

end Papers.arxiv_2305_08861
