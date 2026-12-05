module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Mikhail Neklyudov,
   Kaiming Zhao, "Stretching maps for tensors", arXiv:2302.03160,
   https://arxiv.org/abs/2302.03160. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Papers.arxiv_2302_03160.TensorProductMap

/-!
# Stretching Maps on Rectangular Sets, Universal Tensor Maps, and Averaging Operators

This module formalizes Section 5 (`\label{sec:StMapsRectSets}`) of Vyacheslav Futorny,
Mikhail Neklyudov, and Kaiming Zhao, *Stretching maps for tensors* (`arXiv:2302.03160`):

1. **Rectangular index sets and unitary/permutation similarity (`thm:UnitaryEquivalence`)**:
   identification of `\prod_{s=1}^l ([0, n_s - 1] \cap \mathbb{Z})` (`rectSet n`) with
   `rectIndex n` (`rectSetEquiv`) and proof that for any injective `F : rectIndex n \to \mathbb{Z}`,
   there exists a single permutation `\sigma` and invertible permutation matrix `P` (independent
   of `T`) conjugating the tensor product map `\rho_{\mathrm{TP}}^f(T)` to `\rho_F^{\mathbb{A}}(T)`
   for all `T` (`exists_unit_conj_restrictedStretchingMap_tpMap`,
   `exists_unit_conj_restrictedStretchingMap_tensorProductMap`,
   `isSimilar_restrictedStretchingMap_tpMap`).
2. **Universal tensor map (`def:UTP`, `rem:InfIndRho`)**: `\rho_{F_{\mathrm{en}}}` on
   `\mathbb{Z}^l`, uniqueness up to permutation similarity across enumerations `F_{\mathrm{en}}`,
   and identification of finite rectangular restrictions with `\rho_{n_1, \dots, n_l}`
   (`universalTensorMapRectSubmatrix_eq_tensorProductMap`).
3. **Averaging operator `\Psi` (`def:AveragingOperator`), fiber-normalized repair, and
   infinite-index factorization**: `\Psi(T) := \mathrm{Id} \ast (T \ast \mathrm{Id})`, identity
   behavior when `F` is injective, the exact fiber-multiplicity identity
   `\rho_F(\Psi(T))_{a,b} = |F^{-1}(a)| |F^{-1}(b)| \rho_F(T)_{a,b}`, injectivity of `\rho_F` on
   `\mathrm{range}(\Psi)` over characteristic-zero fields (`stretchingMap_injOn_range_averagingOp`),
   counterexamples for non-injective `F` (`erratum_averagingOp_stretchingMap_ne_witness` and the
   target-dimension obstruction `erratum_averagingOp_range_card_lt_witness`), the repaired
   fiber-normalized averaging operator `normalizedAveragingOp`, and the finite-fiber
   `\mathbb{A} = \mathbb{Z}^l` counterpart (`stretchingMapInf`, `normalizedAveragingOpInf`,
   `stretchingMapInf_normalizedAveragingOpInf`,
   `stretchingMapInf_injOn_range_normalizedAveragingOpInf`,
   `stretchingMapInf_eq_universalTensorMap`).
4. **Explicit non-injective rectangular examples (`ex:ex_a`, `ex:ex_b`, `ex:ex_c`, `ex:ex_d`)**:
   - Example `ex:ex_a`: `\mathbb{A} = \{0,1\}^2`, `F(i_1, i_2) = i_1 + i_2` (4-block decomposition,
     swap symmetry, Jordan block product `\rho_F^{\mathbb{A}}(J_2(\lambda) \otimes J_2(\mu))`,
     identity product `\rho_F^{\mathbb{A}}(A \otimes I_2)`, and explicit `\ast`-product).
   - Example `ex:ex_b`: `\mathbb{A} = \{0,1\}^2`, `F(i_1, i_2) = i_1 - i_2` (4-block decomposition
     with reflected `B'`, reflection symmetry `\rho'(A \otimes B) = \rho(B \otimes A)`, identity
     products `\rho(A \otimes I_2)` and `\rho(I_2 \otimes A)`, Jordan block product, and explicit
     `\ast`-product).
   - Example `ex:ex_c`: `\mathbb{A} = \{0,1\} \times \{0,1,2\}`, `F(i_1, i_2) = i_1 + i_2`
     (4-block decomposition in `\mathrm{Mat}(4)`).
   - Example `ex:ex_d`: `\mathbb{A} = \{0,1\}^2`, `F(i_1, i_2) = \max(i_1, i_2)`
     (4-term decomposition, swap symmetry, and explicit `\ast`-product).

## Main declarations

* `Papers.«arxiv-2302.03160».exists_unit_conj_restrictedStretchingMap_tpMap`,
  `Papers.«arxiv-2302.03160».exists_unit_conj_restrictedStretchingMap_tensorProductMap`,
  `Papers.«arxiv-2302.03160».isSimilar_restrictedStretchingMap_tpMap`:
  Theorem `thm:UnitaryEquivalence`.
* `Papers.«arxiv-2302.03160».universalTensorMap`,
  `Papers.«arxiv-2302.03160».universalTensorMap_reindex_equiv`,
  `Papers.«arxiv-2302.03160».universalTensorMapRectSubmatrix_eq_tensorProductMap`:
  Definition `def:UTP` and Remark `rem:InfIndRho`.
* `Papers.«arxiv-2302.03160».averagingOp`,
  `Papers.«arxiv-2302.03160».stretchingMap_averagingOp`,
  `Papers.«arxiv-2302.03160».stretchingMap_injOn_range_averagingOp`,
  `Papers.«arxiv-2302.03160».erratum_averagingOp_stretchingMap_ne_witness`,
  `Papers.«arxiv-2302.03160».erratum_averagingOp_range_card_lt_witness`,
  `Papers.«arxiv-2302.03160».normalizedAveragingOp`,
  `Papers.«arxiv-2302.03160».stretchingMap_normalizedAveragingOp`,
  `Papers.«arxiv-2302.03160».stretchingMap_injOn_range_normalizedAveragingOp`,
  `Papers.«arxiv-2302.03160».normalizedAveragingOpInf`,
  `Papers.«arxiv-2302.03160».stretchingMapInf_normalizedAveragingOpInf`,
  `Papers.«arxiv-2302.03160».stretchingMapInf_injOn_range_normalizedAveragingOpInf`,
  `Papers.«arxiv-2302.03160».stretchingMapInf_eq_universalTensorMap`:
  Definition `def:AveragingOperator`, fiber-multiplicity and dimension counterexamples, repaired
  factorization, and finite-fiber `\mathbb{Z}^l` factorization.
* `Papers.«arxiv-2302.03160».exA_tprod_matrix`, `Papers.«arxiv-2302.03160».exA_tprod_symm`,
  `Papers.«arxiv-2302.03160».exA_jordan_tprod`, `Papers.«arxiv-2302.03160».exA_tprod_one`,
  `Papers.«arxiv-2302.03160».exA_convMul_apply`,
  `Papers.«arxiv-2302.03160».exB_tprod_matrix`, `Papers.«arxiv-2302.03160».exB_tprod_reflect`,
  `Papers.«arxiv-2302.03160».exB_tprod_one`, `Papers.«arxiv-2302.03160».exB_one_tprod`,
  `Papers.«arxiv-2302.03160».exB_jordan_tprod`, `Papers.«arxiv-2302.03160».exB_convMul_apply`,
  `Papers.«arxiv-2302.03160».exC_tprod_matrix`,
  `Papers.«arxiv-2302.03160».exD_tprod_matrix`, `Papers.«arxiv-2302.03160».exD_tprod_symm`,
  `Papers.«arxiv-2302.03160».exD_convMul_apply`:
  worked examples `ex:ex_a`–`ex:ex_d`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.03160`), Section 5:
* `\label{thm:UnitaryEquivalence}`: `exists_unit_conj_restrictedStretchingMap_tpMap`,
  `exists_unit_conj_restrictedStretchingMap_tensorProductMap`,
  `isSimilar_restrictedStretchingMap_tpMap`.
* `\label{def:UTP}` and `\label{rem:InfIndRho}`: `universalTensorMap`,
  `universalTensorMap_reindex_equiv`, `universalTensorMapRectSubmatrix_eq_tensorProductMap`.
* `\label{def:AveragingOperator}` and Theorem (lines 708–717): `averagingOp`,
  `stretchingMap_averagingOp`, `stretchingMap_injOn_range_averagingOp`,
  `erratum_averagingOp_stretchingMap_ne_witness`, `erratum_averagingOp_range_card_lt_witness`,
  `normalizedAveragingOp`, `stretchingMap_normalizedAveragingOp`,
  `stretchingMap_injOn_range_normalizedAveragingOp`, `normalizedAveragingOpInf`,
  `stretchingMapInf_normalizedAveragingOpInf`,
  `stretchingMapInf_injOn_range_normalizedAveragingOpInf`,
  `stretchingMapInf_eq_universalTensorMap`.
* `\label{ex:ex_a}`, `\label{ex:ex_b}`, `\label{ex:ex_c}`, `\label{ex:ex_d}`:
  `exA_*`, `exB_*`, `exC_*`, `exD_*`.

## Formalization notes

In Section 5 (Definition `def:AveragingOperator` and Theorem on lines 708–717), the paper
defines `\Psi(T) := \mathrm{Id} \ast (T \ast \mathrm{Id})` and claims `\rho_F(\Psi(T)) = \rho_F(T)`
and similarity of `\rho_F|_{\Psi(\mathrm{Mat}(\mathbb{A}))}` to `\rho_{\mathrm{TP}}^f` for
general `F`. In fact, `(\rho_F(\Psi(T)))_{a,b} = |F^{-1}(a)| |F^{-1}(b)| (\rho_F(T))_{a,b}`;
for example, in Example `ex:ex_a` with `T = E_{(0,1),(0,1)}`, `\rho_F(\Psi(T))_{1,1} = 4 \neq 1 =
\rho_F(T)_{1,1}` (`erratum_averagingOp_stretchingMap_ne_witness`), and `|\mathrm{range}(F)| = 3
< 4 = |\mathbb{A}|` (`erratum_averagingOp_range_card_lt_witness`), so `\rho_F^{\mathbb{A}}` maps
into `3 \times 3` matrices while `\rho_{\mathrm{TP}}^f` maps into `4 \times 4` matrices. Dividing
by the fiber cardinalities (`normalizedAveragingOp` and `normalizedAveragingOpInf`) restores
`\rho_F(\widetilde{\Psi}(T)) = \rho_F(T)` and injectivity of `\rho_F` on
`\mathrm{range}(\widetilde{\Psi})`.
-/

@[expose] public section

namespace Papers.arxiv_2302_03160

open scoped Matrix TensorProduct

/-! ### 1. Rectangular sets and Theorem `thm:UnitaryEquivalence` -/

section RectangularSimilarity

/-- Cardinality of `Set.range F` equals `\prod_s n_s` when `F : rectIndex n → ℤ` is injective. -/
theorem card_range_eq_prod {l : ℕ} (n : Fin l → ℕ) {F : rectIndex n → ℤ}
    (hF : Function.Injective F) :
    Fintype.card ↥(Set.range F) = ∏ s, n s := by
  classical
  have heq :
      Fintype.card ↥(Set.range F) = Fintype.card (rectIndex n) :=
    Fintype.card_congr (Equiv.ofInjective F hF).symm
  rw [heq, Fintype.card_pi]
  simp

/-- Finite square submatrix `\rho_F^{\mathbb{A}}(T)` indexed by `Fin (\prod_s n_s)` along a
given enumeration `e : Fin (\prod_s n_s) ≃ Set.range F`. -/
def restrictedStretchingMapFin {l : ℕ} (n : Fin l → ℕ) {F : rectIndex n → ℤ}
    (e : Fin (∏ s, n s) ≃ ↥(Set.range F)) {R : Type*} [CommRing R]
    (T : Matrix (rectIndex n) (rectIndex n) R) :
    Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R :=
  (restrictedStretchingMap F T).reindex e.symm e.symm

/-- **Theorem `thm:UnitaryEquivalence` (uniform permutation conjugation)**: for any finite
rectangular index set `rectIndex n` and any injective function `F : rectIndex n → ℤ`, there exists
a single permutation `\sigma` and invertible permutation matrix `P` (independent of `T`) such
that `\rho_F^{\mathbb{A}}(T) = P \rho_{\mathrm{TP}}^f(T) P^{-1}` for every
`T : Matrix (rectIndex n) (rectIndex n) R`. -/
theorem exists_unit_conj_restrictedStretchingMap_tpMap {l : ℕ} (n : Fin l → ℕ)
    {F : rectIndex n → ℤ} (hF : Function.Injective F)
    (eF : Fin (∏ s, n s) ≃ ↥(Set.range F))
    (eTP : Fin (∏ s, n s) ≃ ↥(Set.range (tpMap n)))
    (R : Type*) [CommRing R] :
    ∃ σ : Equiv.Perm (Fin (∏ s, n s)),
      ∃ P : (Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R)ˣ,
        ∀ T : Matrix (rectIndex n) (rectIndex n) R,
          restrictedStretchingMapFin n eF T = (restrictedStretchingMapFin n eTP T).reindex σ σ ∧
          P.val * restrictedStretchingMapFin n eTP T * P.inv =
            restrictedStretchingMapFin n eF T := by
  classical
  let φF : rectIndex n ≃ Fin (∏ s, n s) := (Equiv.ofInjective F hF).trans eF.symm
  let φTP : rectIndex n ≃ Fin (∏ s, n s) :=
    (Equiv.ofInjective (tpMap n) (tpMap_injective n)).trans eTP.symm
  let σ : Fin (∏ s, n s) ≃ Fin (∏ s, n s) := φTP.symm.trans φF
  let Pval : Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R :=
    Matrix.of fun i j ↦ if σ j = i then 1 else 0
  let Pinv : Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R :=
    Matrix.of fun i j ↦ if σ i = j then 1 else 0
  have hvi : Pval * Pinv = 1 := by
    ext i j
    simp only [Pval, Pinv, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro k _ hk
      have hk' : σ k ≠ i := fun h ↦ hk (σ.symm_apply_eq.mpr h.symm).symm
      simp [hk']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hiv : Pinv * Pval = 1 := by
    ext i j
    simp only [Pval, Pinv, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [σ.apply_eq_iff_eq, eq_comm]
    · intro k _ hk
      simp [hk.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  refine ⟨σ, ⟨Pval, Pinv, hvi, hiv⟩, fun T ↦ ?_⟩
  have hreindex :
      restrictedStretchingMapFin n eF T = (restrictedStretchingMapFin n eTP T).reindex σ σ := by
    ext I J
    simp only [restrictedStretchingMapFin, Matrix.reindex_apply, Matrix.submatrix_apply,
      restrictedStretchingMap_apply, stretchingMap_apply]
    have hI : (eF.symm.symm I).1 = F (φF.symm I) :=
      (Equiv.apply_ofInjective_symm hF (eF I)).symm
    have hJ : (eF.symm.symm J).1 = F (φF.symm J) :=
      (Equiv.apply_ofInjective_symm hF (eF J)).symm
    have hITP : (eTP.symm.symm (σ.symm I)).1 = tpMap n (φF.symm I) := by
      simp [φTP, φF, σ]
    have hJTP : (eTP.symm.symm (σ.symm J)).1 = tpMap n (φF.symm J) := by
      simp [φTP, φF, σ]
    rw [hI, hJ, hITP, hJTP]
    rw [Finset.sum_eq_single (φF.symm I)]
    · rw [Finset.sum_eq_single (φF.symm J)]
      · rw [Finset.sum_eq_single (φF.symm I)]
        · rw [Finset.sum_eq_single (φF.symm J)]
          · simp
          · intro j _ hj
            exact ite_eq_right_iff.mpr fun h ↦ absurd (tpMap_injective n h.2) hj
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          exact ite_eq_right_iff.mpr fun h ↦ absurd (tpMap_injective n h.1) hi
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h ↦ absurd (hF h.2) hj
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd (hF h.1) hi
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  refine ⟨hreindex, ?_⟩
  rw [hreindex]
  ext i j
  simp only [Pval, Pinv, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro k _ hk
      have hk' : σ k ≠ i := fun h ↦ hk (σ.symm_apply_eq.mpr h.symm).symm
      simp [hk']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · intro m _ hm
    have hm' : σ m ≠ j := fun h ↦ hm (σ.symm_apply_eq.mpr h.symm).symm
    simp [hm']
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- **Theorem `thm:UnitaryEquivalence` (conjugation of `tensorProductMap`)**: for any injective
function `F : rectIndex n → ℤ` and enumeration `eF : Fin (\prod_s n_s) ≃ Set.range F`, there
exists a single invertible matrix `P` (independent of `T`) such that
`P \rho_{n_1, \dots, n_l}(T) P^{-1} = \rho_F^{\mathbb{A}}(T)` for all
`T : \bigotimes_{s=1}^l \mathrm{Mat}(n_s)`. -/
theorem exists_unit_conj_restrictedStretchingMap_tensorProductMap {l : ℕ} (n : Fin l → ℕ)
    {F : rectIndex n → ℤ} (hF : Function.Injective F)
    (eF : Fin (∏ s, n s) ≃ ↥(Set.range F))
    (R : Type*) [CommRing R] :
    ∃ P : (Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R)ˣ,
      ∀ T : ⨂[R] s : Fin l, Matrix (Fin (n s)) (Fin (n s)) R,
        P.val * tensorProductMap n T * P.inv =
          restrictedStretchingMapFin n eF (tensorMatEquiv n R T) := by
  classical
  obtain ⟨_, P, hP⟩ :=
    exists_unit_conj_restrictedStretchingMap_tpMap n hF eF (tpRangeEquiv n).symm R
  refine ⟨P, fun T ↦ ?_⟩
  have htp :
      restrictedStretchingMapFin n (tpRangeEquiv n).symm (tensorMatEquiv n R T) =
        tensorProductMap n T := by
    rw [tensorProductMap_eq_restrictedStretchingMap]
    rfl
  rw [← htp]
  exact (hP (tensorMatEquiv n R T)).2

/-- **Theorem `thm:UnitaryEquivalence`**: for any finite rectangular index set `rectIndex n` and
any injective function `F : rectIndex n → ℤ`, the restricted stretching map `\rho_F^{\mathbb{A}}(T)`
is similar (`Matrix.IsSimilar`) to the tensor product map `\rho_{\mathrm{TP}}^f(T)`. -/
theorem isSimilar_restrictedStretchingMap_tpMap {l : ℕ} (n : Fin l → ℕ)
    {F : rectIndex n → ℤ} (hF : Function.Injective F)
    (eF : Fin (∏ s, n s) ≃ ↥(Set.range F))
    (eTP : Fin (∏ s, n s) ≃ ↥(Set.range (tpMap n)))
    {R : Type*} [CommRing R] (T : Matrix (rectIndex n) (rectIndex n) R) :
    Matrix.IsSimilar (restrictedStretchingMapFin n eTP T)
      (restrictedStretchingMapFin n eF T) := by
  obtain ⟨_, P, hP⟩ := exists_unit_conj_restrictedStretchingMap_tpMap n hF eF eTP R
  exact ⟨P, (hP T).2⟩

end RectangularSimilarity

/-! ### 2. Universal tensor map on `\mathbb{Z}^l` (`def:UTP`, `rem:InfIndRho`) -/

section UniversalTensorMap

/-- **Definition `def:UTP`**: for a bijection (enumeration) `F_en : (Fin l → ℤ) ≃ ℤ`, the
universal tensor map `\rho_{F_{\mathrm{en}}}(T)` sends `T : Matrix (Fin l → ℤ) (Fin l → ℤ) R`
to the `\mathbb{Z} \times \mathbb{Z}` matrix with `(a, b)`-entry `T(F_en^{-1}(a), F_en^{-1}(b))`. -/
def universalTensorMap {l : ℕ} (F_en : (Fin l → ℤ) ≃ ℤ) {R : Type*}
    (T : Matrix (Fin l → ℤ) (Fin l → ℤ) R) : Matrix ℤ ℤ R :=
  Matrix.of fun a b ↦ T (F_en.symm a) (F_en.symm b)

/-- Entrywise evaluation of `universalTensorMap`. -/
@[simp]
theorem universalTensorMap_apply {l : ℕ} (F_en : (Fin l → ℤ) ≃ ℤ) {R : Type*}
    (T : Matrix (Fin l → ℤ) (Fin l → ℤ) R) (a b : ℤ) :
    universalTensorMap F_en T a b = T (F_en.symm a) (F_en.symm b) :=
  rfl

/-- `universalTensorMap` is injective for every enumeration `F_en`. -/
theorem universalTensorMap_injective {l : ℕ} (F_en : (Fin l → ℤ) ≃ ℤ) {R : Type*} :
    Function.Injective (universalTensorMap F_en (R := R)) := by
  intro T₁ T₂ h
  ext i j
  have hij := congrFun (congrFun h (F_en i)) (F_en j)
  simpa using hij

/-- **Remark (uniqueness up to similarity)**: any two enumerations `F₁, F₂ : (Fin l → ℤ) ≃ ℤ`
yield universal tensor maps related by simultaneous row/column permutation `F₁.symm.trans F₂`. -/
theorem universalTensorMap_reindex_equiv {l : ℕ} (F₁ F₂ : (Fin l → ℤ) ≃ ℤ) {R : Type*}
    (T : Matrix (Fin l → ℤ) (Fin l → ℤ) R) :
    universalTensorMap F₂ T =
      (universalTensorMap F₁ T).reindex (F₁.symm.trans F₂) (F₁.symm.trans F₂) := by
  ext a b
  simp

/-- Finite rectangular principal submatrix of `universalTensorMap F_en T` indexed by
`Fin (\prod_s n_s)` via `Matrix.colMajorEquiv n`. -/
def universalTensorMapRectSubmatrix {l : ℕ} (n : Fin l → ℕ) (F_en : (Fin l → ℤ) ≃ ℤ)
    {R : Type*} (T : Matrix (Fin l → ℤ) (Fin l → ℤ) R) :
    Matrix (Fin (∏ s, n s)) (Fin (∏ s, n s)) R :=
  Matrix.of fun I J ↦
    universalTensorMap F_en T
      (F_en (fun s ↦ (((Matrix.colMajorEquiv n).symm I s : ℕ) : ℤ)))
      (F_en (fun s ↦ (((Matrix.colMajorEquiv n).symm J s : ℕ) : ℤ)))

/-- **Remark `rem:InfIndRho`**: the finite rectangular restriction of `universalTensorMap F_en T`
coincides with `\rho_{n_1, ..., n_l}` applied to the rectangular restriction of `T` (and hence is
similar to any injective stretching map on `rectIndex n`). -/
theorem universalTensorMapRectSubmatrix_eq_tensorProductMap {l : ℕ} (n : Fin l → ℕ)
    (F_en : (Fin l → ℤ) ≃ ℤ) {R : Type*} [CommSemiring R]
    (T : Matrix (Fin l → ℤ) (Fin l → ℤ) R) :
    universalTensorMapRectSubmatrix n F_en T =
      tensorProductMap n ((tensorMatEquiv n R).symm
        (Matrix.of fun i j : rectIndex n ↦ T (fun s ↦ (i s : ℤ)) (fun s ↦ (j s : ℤ)))) := by
  ext I J
  simp [universalTensorMapRectSubmatrix, tensorProductMap_apply]

end UniversalTensorMap

/-! ### 3. Averaging operator `\Psi` (`def:AveragingOperator`) and fiber-normalized repair -/

section AveragingOperator

/-- **Definition `def:AveragingOperator`**: for `F : 𝔸 → ℤ`, the averaging operator
`\Psi(T) := \mathrm{Id} \ast (T \ast \mathrm{Id})`. -/
def averagingOp {𝔸 : Type*} [Fintype 𝔸] [DecidableEq 𝔸] {R : Type*} [Semiring R]
    (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) : Matrix 𝔸 𝔸 R :=
  convMul F 1 (convMul F T 1)

/-- Entrywise expansion `\Psi(T)_{i,j} = \sum_{F(m) = F(i)} \sum_{F(n) = F(j)} T_{m,n} =
\rho_F(T)_{F(i), F(j)}`. -/
theorem averagingOp_apply {𝔸 : Type*} [Fintype 𝔸] [DecidableEq 𝔸] {R : Type*} [Semiring R]
    (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) (i j : 𝔸) :
    averagingOp F T i j = stretchingMap F T (F i) (F j) := by
  unfold averagingOp
  rw [one_convMul_apply]
  simp only [convMul_one_apply, stretchingMap_apply]
  have hite : ∀ (P : Prop) [Decidable P] (u : 𝔸 → R),
      (if P then ∑ n : 𝔸, u n else 0) = ∑ n : 𝔸, if P then u n else 0 := by
    intro P _ u; split_ifs <;> simp
  simp_rw [hite]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hm : F m = F i <;> by_cases hn : F n = F j <;> simp [hm, hn]

/-- When `F` is injective, `\Psi` is the identity map (`\Psi(T) = T`). -/
theorem averagingOp_eq_self_of_injective {𝔸 : Type*} [Fintype 𝔸] [DecidableEq 𝔸]
    {R : Type*} [Semiring R] {F : 𝔸 → ℤ} (hF : Function.Injective F)
    (T : Matrix 𝔸 𝔸 R) :
    averagingOp F T = T := by
  ext i j
  rw [averagingOp_apply, stretchingMap_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro n _ hnj
      exact ite_eq_right_iff.mpr fun h ↦ absurd (hF h.2) hnj
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
  · intro m _ hmi
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd (hF h.1) hmi
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

/-- Exact fiber-multiplicity formula:
`\rho_F(\Psi(T))_{a,b} = |F^{-1}(a)| |F^{-1}(b)| \rho_F(T)_{a,b}`. -/
theorem stretchingMap_averagingOp {𝔸 : Type*} [Fintype 𝔸] [DecidableEq 𝔸]
    {R : Type*} [CommSemiring R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) (a b : ℤ) :
    stretchingMap F (averagingOp F T) a b =
      ((Finset.univ.filter (fun i : 𝔸 ↦ F i = a)).card : R) *
        ((Finset.univ.filter (fun j : 𝔸 ↦ F j = b)).card : R) *
        stretchingMap F T a b := by
  simp only [stretchingMap_apply, averagingOp_apply]
  have h1 :
      (∑ i : 𝔸, ∑ j : 𝔸,
        if F i = a ∧ F j = b then
          ∑ m : 𝔸, ∑ n : 𝔸, if F m = F i ∧ F n = F j then T m n else 0
        else 0) =
      (∑ i : 𝔸, if F i = a then (1 : R) else 0) *
        (∑ j : 𝔸, if F j = b then (1 : R) else 0) *
        (∑ m : 𝔸, ∑ n : 𝔸, if F m = a ∧ F n = b then T m n else 0) := by
    have hinner : ∀ i j : 𝔸,
        (if F i = a ∧ F j = b then
          ∑ m : 𝔸, ∑ n : 𝔸, if F m = F i ∧ F n = F j then T m n else 0
        else 0) =
        (if F i = a then (1 : R) else 0) * (if F j = b then (1 : R) else 0) *
          (∑ m : 𝔸, ∑ n : 𝔸, if F m = a ∧ F n = b then T m n else 0) := by
      intro i j
      by_cases hia : F i = a <;> by_cases hjb : F j = b <;> simp [hia, hjb]
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [h1]
  simp [Finset.sum_boole]

/-- Counterexample showing that `\rho_F(\Psi(T)) \neq \rho_F(T)` in general when `F` is not
injective: on `\{0,1\}^2` with `F(i_0, i_1) = i_0 + i_1` (Example `ex:ex_a`) and
`T = E_{(0,1),(0,1)}`, `\rho_F(\Psi(T))_{1,1} = 4 \neq 1 = \rho_F(T)_{1,1}`. -/
theorem erratum_averagingOp_stretchingMap_ne_witness :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) + (i 1 : ℤ)
    let T : Matrix (rectIndex ![2, 2]) (rectIndex ![2, 2]) ℂ :=
      Matrix.single (twoIdx 0 1) (twoIdx 0 1) 1
    stretchingMap F (averagingOp F T) 1 1 = 4 ∧ stretchingMap F T 1 1 = 1 := by
  intro F T
  have hT : stretchingMap F T 1 1 = 1 := by
    rw [stretchingMap_apply, Finset.sum_eq_single (twoIdx 0 1)]
    · rw [Finset.sum_eq_single (twoIdx 0 1)]
      · simp [F, T]
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun _ ↦ by simp [T, hj.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr fun _ ↦ by simp [T, hi.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hcard :
      ((Finset.univ.filter (fun i : rectIndex ![2, 2] ↦ F i = 1)).card : ℂ) = 2 := by
    rw [Finset.card_filter, Nat.cast_sum]
    let e : Fin 2 × Fin 2 ≃ rectIndex ![2, 2] :=
      { toFun := fun p ↦ twoIdx p.1 p.2
        invFun := fun i ↦ (i 0, i 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun i ↦ by ext s; fin_cases s <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp [e, Fin.sum_univ_two, F]
    norm_num
  refine ⟨?_, hT⟩
  rw [stretchingMap_averagingOp, hcard, hT]
  norm_num

/-- Fiber-normalized averaging operator `\widetilde{\Psi}(T)` over a field `K`, dividing each
`(i, j)`-entry of `\Psi(T)` by `|F^{-1}(F(i))| |F^{-1}(F(j))|`. -/
noncomputable def normalizedAveragingOp {𝔸 : Type*} [Fintype 𝔸] [DecidableEq 𝔸]
    {K : Type*} [Field K] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 K) : Matrix 𝔸 𝔸 K :=
  Matrix.of fun i j ↦
    (((Finset.univ.filter (fun m : 𝔸 ↦ F m = F i)).card : K)⁻¹ *
      ((Finset.univ.filter (fun n : 𝔸 ↦ F n = F j)).card : K)⁻¹) *
      averagingOp F T i j

/-- Over a characteristic-zero field `K`, `\rho_F(\widetilde{\Psi}(T)) = \rho_F(T)` holds for
every `F : 𝔸 → ℤ` and every `T : Matrix 𝔸 𝔸 K`. -/
theorem stretchingMap_normalizedAveragingOp {𝔸 : Type*} [Fintype 𝔸] [DecidableEq 𝔸]
    {K : Type*} [Field K] [CharZero K] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 K) :
    stretchingMap F (normalizedAveragingOp F T) = stretchingMap F T := by
  ext a b
  by_cases ha : ∃ i : 𝔸, F i = a
  · by_cases hb : ∃ j : 𝔸, F j = b
    · obtain ⟨i₀, hi₀⟩ := ha
      obtain ⟨j₀, hj₀⟩ := hb
      have hca : (Finset.univ.filter (fun m : 𝔸 ↦ F m = a)).card ≠ 0 := by
        rw [Finset.card_ne_zero]
        exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
      have hcb : (Finset.univ.filter (fun n : 𝔸 ↦ F n = b)).card ≠ 0 := by
        rw [Finset.card_ne_zero]
        exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
      have hcaK : ((Finset.univ.filter (fun m : 𝔸 ↦ F m = a)).card : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr hca
      have hcbK : ((Finset.univ.filter (fun n : 𝔸 ↦ F n = b)).card : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr hcb
      have hrel :
          stretchingMap F (normalizedAveragingOp F T) a b =
            (((Finset.univ.filter (fun m : 𝔸 ↦ F m = a)).card : K)⁻¹ *
              ((Finset.univ.filter (fun n : 𝔸 ↦ F n = b)).card : K)⁻¹) *
              stretchingMap F (averagingOp F T) a b := by
        simp only [stretchingMap_apply, normalizedAveragingOp, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : F i = a ∧ F j = b
        · simp [h.1, h.2]
        · simp [h]
      rw [hrel, stretchingMap_averagingOp]
      field_simp [hcaK, hcbK]
    · push Not at hb
      have h1 : stretchingMap F (normalizedAveragingOp F T) a b = 0 := by
        simp only [stretchingMap_apply]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (hb j)
      have h2 : stretchingMap F T a b = 0 := by
        simp only [stretchingMap_apply]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (hb j)
      rw [h1, h2]
  · push Not at ha
    have h1 : stretchingMap F (normalizedAveragingOp F T) a b = 0 := by
      simp only [stretchingMap_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (ha i)
    have h2 : stretchingMap F T a b = 0 := by
      simp only [stretchingMap_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (ha i)
    rw [h1, h2]

/-- Over a characteristic-zero field `K`, `stretchingMap F` is injective on
`Set.range (normalizedAveragingOp F)`. -/
theorem stretchingMap_injOn_range_normalizedAveragingOp {𝔸 : Type*} [Fintype 𝔸] [DecidableEq 𝔸]
    {K : Type*} [Field K] [CharZero K] (F : 𝔸 → ℤ) :
    Set.InjOn (stretchingMap F (R := K)) (Set.range (normalizedAveragingOp F)) := by
  rintro _ ⟨T₁, rfl⟩ _ ⟨T₂, rfl⟩ h
  rw [stretchingMap_normalizedAveragingOp, stretchingMap_normalizedAveragingOp] at h
  ext i j
  have hij := congrFun (congrFun h (F i)) (F j)
  simp only [normalizedAveragingOp, Matrix.of_apply, averagingOp_apply, hij]

/-- Over a characteristic-zero field `K`, `stretchingMap F` is injective on
`Set.range (averagingOp F)` (Theorem on `main.tex` lines 708–717: `\rho_F` restricted to
`\Psi(\mathrm{Mat}(\mathbb{A}))` is injective). -/
theorem stretchingMap_injOn_range_averagingOp {𝔸 : Type*} [Fintype 𝔸] [DecidableEq 𝔸]
    {K : Type*} [Field K] [CharZero K] (F : 𝔸 → ℤ) :
    Set.InjOn (stretchingMap F (R := K)) (Set.range (averagingOp F)) := by
  rintro _ ⟨T₁, rfl⟩ _ ⟨T₂, rfl⟩ h
  ext i j
  have hij := congrFun (congrFun h (F i)) (F j)
  rw [stretchingMap_averagingOp, stretchingMap_averagingOp] at hij
  have hci : (Finset.univ.filter (fun m : 𝔸 ↦ F m = F i)).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcj : (Finset.univ.filter (fun n : 𝔸 ↦ F n = F j)).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hciK : ((Finset.univ.filter (fun m : 𝔸 ↦ F m = F i)).card : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr hci
  have hcjK : ((Finset.univ.filter (fun n : 𝔸 ↦ F n = F j)).card : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcj
  have hprod :
      ((Finset.univ.filter (fun m : 𝔸 ↦ F m = F i)).card : K) *
        ((Finset.univ.filter (fun n : 𝔸 ↦ F n = F j)).card : K) ≠ 0 :=
    mul_ne_zero hciK hcjK
  have hst : stretchingMap F T₁ (F i) (F j) = stretchingMap F T₂ (F i) (F j) :=
    mul_left_cancel₀ hprod hij
  rw [averagingOp_apply, averagingOp_apply, hst]

/-- Counterexample showing that `\rho_F^{\mathbb{A}}` on `\Psi(\mathrm{Mat}(\mathbb{A}))`
cannot be similar to `\rho_{\mathrm{TP}}^f` for general non-injective `F`: in Example `ex:ex_a`
(`n = ![2, 2]`, `F(i_0, i_1) = i_0 + i_1`), `|\mathrm{range}(F)| = 3` while `|\mathbb{A}| = 4`, so
`\rho_F^{\mathbb{A}}` maps into `3 \times 3` matrices while `\rho_{\mathrm{TP}}^f` maps into
`4 \times 4` matrices. -/
theorem erratum_averagingOp_range_card_lt_witness :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) + (i 1 : ℤ)
    Fintype.card ↥(Set.range F) = 3 ∧ Fintype.card (rectIndex ![2, 2]) = 4 := by
  classical
  intro F
  have hrect : Fintype.card (rectIndex ![2, 2]) = 4 := by
    rw [Fintype.card_pi]
    simp
  have hrange : Set.range F = ({0, 1, 2} : Finset ℤ) := by
    ext a
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have h0 : (i 0 : ℕ) < 2 := (i 0).isLt
      have h1 : (i 1 : ℕ) < 2 := (i 1).isLt
      dsimp only [F]
      omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨twoIdx 0 0, rfl⟩
      · exact ⟨twoIdx 0 1, rfl⟩
      · exact ⟨twoIdx 1 1, rfl⟩
  have hcard : Fintype.card ↥(Set.range F) = 3 := by
    let e : ↥(Set.range F) ≃ ({0, 1, 2} : Finset ℤ) :=
      { toFun := fun x ↦ ⟨x.1, by
          have hx : x.1 ∈ (({0, 1, 2} : Finset ℤ) : Set ℤ) := hrange ▸ x.2
          exact hx⟩
        invFun := fun x ↦ ⟨x.1, by
          have hx : x.1 ∈ Set.range F :=
            hrange.symm ▸ (x.2 : x.1 ∈ (({0, 1, 2} : Finset ℤ) : Set ℤ))
          exact hx⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
    decide
  exact ⟨hcard, hrect⟩

/-- Fiber-normalized averaging operator `\widetilde{\Psi}(T)` on `\mathbb{A} = \mathbb{Z}^l` for
`F : (Fin l → ℤ) → ℤ` with finite fibers. -/
noncomputable def normalizedAveragingOpInf {l : ℕ} (F : (Fin l → ℤ) → ℤ)
    (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) {K : Type*} [Field K]
    (T : Matrix (Fin l → ℤ) (Fin l → ℤ) K) : Matrix (Fin l → ℤ) (Fin l → ℤ) K :=
  Matrix.of fun i j ↦
    ((hfiber (F i)).toFinset.card : K)⁻¹ * ((hfiber (F j)).toFinset.card : K)⁻¹ *
      stretchingMapInf F hfiber T (F i) (F j)

/-- Entrywise evaluation of `normalizedAveragingOpInf`. -/
@[simp]
theorem normalizedAveragingOpInf_apply {l : ℕ} (F : (Fin l → ℤ) → ℤ)
    (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) {K : Type*} [Field K]
    (T : Matrix (Fin l → ℤ) (Fin l → ℤ) K) (i j : Fin l → ℤ) :
    normalizedAveragingOpInf F hfiber T i j =
      ((hfiber (F i)).toFinset.card : K)⁻¹ * ((hfiber (F j)).toFinset.card : K)⁻¹ *
        stretchingMapInf F hfiber T (F i) (F j) :=
  rfl

/-- Over a characteristic-zero field `K`, `\rho_F(\widetilde{\Psi}(T)) = \rho_F(T)` holds on
`\mathbb{A} = \mathbb{Z}^l` for every `F : (Fin l → ℤ) → ℤ` with finite fibers. -/
theorem stretchingMapInf_normalizedAveragingOpInf {l : ℕ} (F : (Fin l → ℤ) → ℤ)
    (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) {K : Type*} [Field K] [CharZero K]
    (T : Matrix (Fin l → ℤ) (Fin l → ℤ) K) :
    stretchingMapInf F hfiber (normalizedAveragingOpInf F hfiber T) =
      stretchingMapInf F hfiber T := by
  ext a b
  simp only [stretchingMapInf_apply, normalizedAveragingOpInf_apply]
  calc
    (∑ i ∈ (hfiber a).toFinset, ∑ j ∈ (hfiber b).toFinset,
      ((hfiber (F i)).toFinset.card : K)⁻¹ * ((hfiber (F j)).toFinset.card : K)⁻¹ *
        stretchingMapInf F hfiber T (F i) (F j))
      = ∑ _i ∈ (hfiber a).toFinset, ∑ _j ∈ (hfiber b).toFinset,
          ((hfiber a).toFinset.card : K)⁻¹ * ((hfiber b).toFinset.card : K)⁻¹ *
            stretchingMapInf F hfiber T a b := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        have hia : F i = a := (hfiber a).mem_toFinset.mp hi
        have hjb : F j = b := (hfiber b).mem_toFinset.mp hj
        rw [hia, hjb]
    _ = ∑ i ∈ (hfiber a).toFinset, ∑ j ∈ (hfiber b).toFinset, T i j := by
        simp only [Finset.sum_const, nsmul_eq_mul, stretchingMapInf_apply]
        by_cases ha : (hfiber a).toFinset.card = 0
        · rw [Finset.card_eq_zero.mp ha]
          simp
        · by_cases hb : (hfiber b).toFinset.card = 0
          · rw [Finset.card_eq_zero.mp hb]
            simp
          · have haK : ((hfiber a).toFinset.card : K) ≠ 0 := Nat.cast_ne_zero.mpr ha
            have hbK : ((hfiber b).toFinset.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hb
            field_simp [haK, hbK]

/-- Over a characteristic-zero field `K`, `stretchingMapInf F hfiber` is injective on
`Set.range (normalizedAveragingOpInf F hfiber)` on `\mathbb{A} = \mathbb{Z}^l`. -/
theorem stretchingMapInf_injOn_range_normalizedAveragingOpInf {l : ℕ} (F : (Fin l → ℤ) → ℤ)
    (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) {K : Type*} [Field K] [CharZero K] :
    Set.InjOn (stretchingMapInf F hfiber (R := K))
      (Set.range (normalizedAveragingOpInf F hfiber)) := by
  rintro _ ⟨T₁, rfl⟩ _ ⟨T₂, rfl⟩ h
  rw [stretchingMapInf_normalizedAveragingOpInf, stretchingMapInf_normalizedAveragingOpInf] at h
  ext i j
  have hij := congrFun (congrFun h (F i)) (F j)
  simp only [normalizedAveragingOpInf_apply, hij]

/-- When `F_en : (Fin l → ℤ) ≃ ℤ` is an enumeration of `\mathbb{Z}^l`, `stretchingMapInf F_en`
coincides with the universal tensor product map `universalTensorMap F_en`. -/
theorem stretchingMapInf_eq_universalTensorMap {l : ℕ} (F_en : (Fin l → ℤ) ≃ ℤ)
    (hfiber : ∀ a : ℤ, (F_en ⁻¹' {a}).Finite) {R : Type*} [AddCommMonoid R]
    (T : Matrix (Fin l → ℤ) (Fin l → ℤ) R) :
    stretchingMapInf F_en hfiber T = universalTensorMap F_en T := by
  ext a b
  have hfa : (hfiber a).toFinset = {F_en.symm a} := by
    ext i
    simp [Equiv.eq_symm_apply, eq_comm]
  have hfb : (hfiber b).toFinset = {F_en.symm b} := by
    ext j
    simp [Equiv.eq_symm_apply, eq_comm]
  simp [stretchingMapInf_apply, universalTensorMap_apply, hfa, hfb]

end AveragingOperator

/-! ### 4. Worked non-injective rectangular examples (`ex:ex_a`–`ex:ex_d`) -/

section WorkedExamples

/-- Helper expanding sums over `rectIndex ![2, 2]` into the four pairs
`(0,0), (0,1), (1,0), (1,1)`. -/
theorem sum_rectIndex_two_two {M : Type*} [AddCommMonoid M]
    (f : rectIndex ![2, 2] → M) :
    (∑ i : rectIndex ![2, 2], f i) =
      f (twoIdx 0 0) + f (twoIdx 0 1) + f (twoIdx 1 0) + f (twoIdx 1 1) := by
  let e : Fin 2 × Fin 2 ≃ rectIndex ![2, 2] :=
    { toFun := fun p ↦ twoIdx p.1 p.2
      invFun := fun i ↦ (i 0, i 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun i ↦ by ext s; fin_cases s <;> rfl }
  rw [← e.sum_comp]
  simp [e, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

/-- **Example `ex:ex_a`**: on `\{0,1\}^2` with `F(i_1, i_2) = i_1 + i_2`, the explicit `3 \times 3`
matrix `\rho_F^{\mathbb{A}}(A \otimes B)` on `\{0, 1, 2\}`. -/
theorem exA_tprod_matrix {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) + (i 1 : ℤ)
    let T := tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat A B s)
    Matrix.of (fun r c : Fin 3 ↦ stretchingMap F T (r : ℤ) (c : ℤ)) =
      !![A 0 0 * B 0 0, A 0 1 * B 0 0 + A 0 0 * B 0 1, A 0 1 * B 0 1;
         A 0 0 * B 1 0 + A 1 0 * B 0 0,
           A 0 0 * B 1 1 + A 1 1 * B 0 0 + A 0 1 * B 1 0 + A 1 0 * B 0 1,
           A 0 1 * B 1 1 + A 1 1 * B 0 1;
         A 1 0 * B 1 0, A 1 0 * B 1 1 + A 1 1 * B 1 0, A 1 1 * B 1 1] := by
  intro F T
  ext r c
  simp only [Matrix.of_apply, stretchingMap_apply, T, tensorMatEquiv_tprod,
    Matrix.modeKronOp_apply, Fin.prod_univ_two, twoMat_zero, twoMat_one]
  simp_rw [sum_rectIndex_two_two]
  fin_cases r <;> fin_cases c <;>
    simp [F] <;> ring

/-- **Example `ex:ex_a` (swap symmetry)**: `\rho_F^{\mathbb{A}}(A \otimes B) =
\rho_F^{\mathbb{A}}(B \otimes A)`. -/
theorem exA_tprod_symm {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) (a b : ℤ) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) + (i 1 : ℤ)
    stretchingMap F (tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat A B s)) a b =
      stretchingMap F (tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat B A s)) a b := by
  intro F
  simp only [stretchingMap_apply, tensorMatEquiv_tprod, Matrix.modeKronOp_apply,
    Fin.prod_univ_two, twoMat_zero, twoMat_one]
  simp_rw [sum_rectIndex_two_two]
  simp [F, mul_comm]
  abel

/-- **Example `ex:ex_a` (Jordan block product)**:
`\rho_F^{\mathbb{A}}(J_2(\lambda) \otimes J_2(\mu)) =
\begin{pmatrix} \lambda\mu & \lambda+\mu & 1 \\ 0 & 2\lambda\mu & \lambda+\mu \\
0 & 0 & \lambda\mu \end{pmatrix}`. -/
theorem exA_jordan_tprod {R : Type*} [CommRing R] (lam mu : R) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) + (i 1 : ℤ)
    let T := tensorMatEquiv ![2, 2] R
      (⨂ₜ[R] s : Fin 2, twoMat (Matrix.upperJordanBlock 2 lam) (Matrix.upperJordanBlock 2 mu) s)
    Matrix.of (fun r c : Fin 3 ↦ stretchingMap F T (r : ℤ) (c : ℤ)) =
      !![lam * mu, lam + mu, 1;
         0, 2 * lam * mu, lam + mu;
         0, 0, lam * mu] := by
  dsimp only
  rw [exA_tprod_matrix]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.upperJordanBlock_apply] <;> ring

/-- **Example `ex:ex_a` (identity product)**:
`\rho_F^{\mathbb{A}}(A \otimes I_2) =
\begin{pmatrix} a_{00} & a_{01} & 0 \\ a_{10} & a_{00} + a_{11} & a_{01} \\
0 & a_{10} & a_{11} \end{pmatrix}`. -/
theorem exA_tprod_one {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) + (i 1 : ℤ)
    let T := tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat A (1 : Matrix (Fin 2) (Fin 2) R) s)
    Matrix.of (fun r c : Fin 3 ↦ stretchingMap F T (r : ℤ) (c : ℤ)) =
      !![A 0 0, A 0 1, 0;
         A 1 0, A 0 0 + A 1 1, A 0 1;
         0, A 1 0, A 1 1] := by
  dsimp only
  rw [exA_tprod_matrix]
  ext r c
  fin_cases r <;> fin_cases c <;> simp

/-- **Example `ex:ex_a` (convolution product)**:
`(T^1 \ast T^2)_{i,j} = \sum_m T^1_{i,m} T^2_{m,j} + T^1_{i,(0,1)} T^2_{(1,0),j} +
T^1_{i,(1,0)} T^2_{(0,1),j}`. -/
theorem exA_convMul_apply {R : Type*} [CommRing R]
    (T₁ T₂ : Matrix (rectIndex ![2, 2]) (rectIndex ![2, 2]) R)
    (i j : rectIndex ![2, 2]) :
    let F : rectIndex ![2, 2] → ℤ := fun k ↦ (k 0 : ℤ) + (k 1 : ℤ)
    convMul F T₁ T₂ i j =
      (∑ m : rectIndex ![2, 2], T₁ i m * T₂ m j) +
        T₁ i (twoIdx 0 1) * T₂ (twoIdx 1 0) j +
        T₁ i (twoIdx 1 0) * T₂ (twoIdx 0 1) j := by
  intro F
  rw [convMul_apply]
  simp_rw [sum_rectIndex_two_two]
  simp [F]
  ring

/-- **Example `ex:ex_b`**: on `\{0,1\}^2` with `F(i_1, i_2) = i_1 - i_2`, the explicit `3 \times 3`
matrix `\rho_F^{\mathbb{A}}(A \otimes B)` on `\{-1, 0, 1\}`. -/
theorem exB_tprod_matrix {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) - (i 1 : ℤ)
    let T := tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat A B s)
    Matrix.of (fun r c : Fin 3 ↦ stretchingMap F T ((r : ℤ) - 1) ((c : ℤ) - 1)) =
      !![A 0 0 * B 1 1, A 0 0 * B 1 0 + A 0 1 * B 1 1, A 0 1 * B 1 0;
         A 0 0 * B 0 1 + A 1 0 * B 1 1,
           A 0 0 * B 0 0 + A 1 1 * B 1 1 + A 0 1 * B 0 1 + A 1 0 * B 1 0,
           A 0 1 * B 0 0 + A 1 1 * B 1 0;
         A 1 0 * B 0 1, A 1 0 * B 0 0 + A 1 1 * B 0 1, A 1 1 * B 0 0] := by
  intro F T
  ext r c
  simp only [Matrix.of_apply, stretchingMap_apply, T, tensorMatEquiv_tprod,
    Matrix.modeKronOp_apply, Fin.prod_univ_two, twoMat_zero, twoMat_one]
  simp_rw [sum_rectIndex_two_two]
  fin_cases r <;> fin_cases c <;>
    simp [F]; ring

/-- **Example `ex:ex_b` (reflection symmetry)**: reflecting `\rho(A \otimes B)` along both
diagonals (`(r, c) \mapsto (\mathrm{rev}\, r, \mathrm{rev}\, c)`) equals `\rho(B \otimes A)`
(`\rho'(A \otimes B) = \rho(B \otimes A)`). -/
theorem exB_tprod_reflect {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) - (i 1 : ℤ)
    let TAB := tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat A B s)
    let TBA := tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat B A s)
    Matrix.of (fun r c : Fin 3 ↦
        stretchingMap F TAB ((Fin.rev r : ℤ) - 1) ((Fin.rev c : ℤ) - 1)) =
      Matrix.of (fun r c : Fin 3 ↦ stretchingMap F TBA ((r : ℤ) - 1) ((c : ℤ) - 1)) := by
  dsimp only
  have hAB :
      (fun r c : Fin 3 ↦
          stretchingMap (fun i : rectIndex ![2, 2] ↦ (i 0 : ℤ) - (i 1 : ℤ))
            (tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat A B s))
            ((r : ℤ) - 1) ((c : ℤ) - 1)) =
        !![A 0 0 * B 1 1, A 0 0 * B 1 0 + A 0 1 * B 1 1, A 0 1 * B 1 0;
           A 0 0 * B 0 1 + A 1 0 * B 1 1,
             A 0 0 * B 0 0 + A 1 1 * B 1 1 + A 0 1 * B 0 1 + A 1 0 * B 1 0,
             A 0 1 * B 0 0 + A 1 1 * B 1 0;
           A 1 0 * B 0 1, A 1 0 * B 0 0 + A 1 1 * B 0 1, A 1 1 * B 0 0] :=
    exB_tprod_matrix A B
  rw [exB_tprod_matrix B A]
  ext r c
  simp only [Matrix.of_apply]
  rw [congrFun (congrFun hAB (Fin.rev r)) (Fin.rev c)]
  fin_cases r <;> fin_cases c <;> simp [Fin.rev] <;> ring

/-- **Example `ex:ex_b` (right identity product)**:
`\rho(A \otimes I_2) =
\begin{pmatrix} a_{00} & a_{01} & 0 \\ a_{10} & a_{00} + a_{11} & a_{01} \\
0 & a_{10} & a_{11} \end{pmatrix}`. -/
theorem exB_tprod_one {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) - (i 1 : ℤ)
    let T := tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat A (1 : Matrix (Fin 2) (Fin 2) R) s)
    Matrix.of (fun r c : Fin 3 ↦ stretchingMap F T ((r : ℤ) - 1) ((c : ℤ) - 1)) =
      !![A 0 0, A 0 1, 0;
         A 1 0, A 0 0 + A 1 1, A 0 1;
         0, A 1 0, A 1 1] := by
  dsimp only
  rw [exB_tprod_matrix]
  ext r c
  fin_cases r <;> fin_cases c <;> simp

/-- **Example `ex:ex_b` (left identity product)**:
`\rho(I_2 \otimes A) =
\begin{pmatrix} a_{11} & a_{10} & 0 \\ a_{01} & a_{11} + a_{00} & a_{10} \\
0 & a_{01} & a_{00} \end{pmatrix}`. -/
theorem exB_one_tprod {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) - (i 1 : ℤ)
    let T := tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat (1 : Matrix (Fin 2) (Fin 2) R) A s)
    Matrix.of (fun r c : Fin 3 ↦ stretchingMap F T ((r : ℤ) - 1) ((c : ℤ) - 1)) =
      !![A 1 1, A 1 0, 0;
         A 0 1, A 1 1 + A 0 0, A 1 0;
         0, A 0 1, A 0 0] := by
  dsimp only
  rw [exB_tprod_matrix]
  ext r c
  fin_cases r <;> fin_cases c <;> simp; ring

/-- **Example `ex:ex_b` (Jordan block product)**:
`\rho(J_2(\lambda) \otimes J_2(\mu)) =
\begin{pmatrix} \lambda\mu & \mu & 0 \\ \lambda & 2\lambda\mu+1 & \mu \\
0 & \lambda & \lambda\mu \end{pmatrix}`. -/
theorem exB_jordan_tprod {R : Type*} [CommRing R] (lam mu : R) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ (i 0 : ℤ) - (i 1 : ℤ)
    let T := tensorMatEquiv ![2, 2] R
      (⨂ₜ[R] s : Fin 2, twoMat (Matrix.upperJordanBlock 2 lam) (Matrix.upperJordanBlock 2 mu) s)
    Matrix.of (fun r c : Fin 3 ↦ stretchingMap F T ((r : ℤ) - 1) ((c : ℤ) - 1)) =
      !![lam * mu, mu, 0;
         lam, 2 * lam * mu + 1, mu;
         0, lam, lam * mu] := by
  dsimp only
  rw [exB_tprod_matrix]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.upperJordanBlock_apply]; ring

/-- **Example `ex:ex_b` (convolution product)**:
`(T^1 \ast T^2)_{i,j} = \sum_m T^1_{i,m} T^2_{m,j} + T^1_{i,(0,0)} T^2_{(1,1),j} +
T^1_{i,(1,1)} T^2_{(0,0),j}`. -/
theorem exB_convMul_apply {R : Type*} [CommRing R]
    (T₁ T₂ : Matrix (rectIndex ![2, 2]) (rectIndex ![2, 2]) R)
    (i j : rectIndex ![2, 2]) :
    let F : rectIndex ![2, 2] → ℤ := fun k ↦ (k 0 : ℤ) - (k 1 : ℤ)
    convMul F T₁ T₂ i j =
      (∑ m : rectIndex ![2, 2], T₁ i m * T₂ m j) +
        T₁ i (twoIdx 0 0) * T₂ (twoIdx 1 1) j +
        T₁ i (twoIdx 1 1) * T₂ (twoIdx 0 0) j := by
  intro F
  rw [convMul_apply]
  simp_rw [sum_rectIndex_two_two]
  simp [F]
  ring

/-- **Example `ex:ex_c`**: on `\{0,1\} \times \{0,1,2\}` with `F(i_1, i_2) = i_1 + i_2`, the
`4 \times 4` block decomposition of `\rho_F^{\mathbb{A}}(A \otimes B)` on `\{0, 1, 2, 3\}`. -/
theorem exC_tprod_matrix {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 3) (Fin 3) R) :
    let F : rectIndex ![2, 3] → ℤ := fun i ↦ (i 0 : ℤ) + (i 1 : ℤ)
    let T := tensorMatEquiv ![2, 3] R (⨂ₜ[R] s : Fin 2, twoMat A B s)
    Matrix.of (fun r c : Fin 4 ↦ stretchingMap F T (r : ℤ) (c : ℤ)) =
      !![A 0 0 * B 0 0, A 0 0 * B 0 1 + A 0 1 * B 0 0,
           A 0 0 * B 0 2 + A 0 1 * B 0 1, A 0 1 * B 0 2;
         A 0 0 * B 1 0 + A 1 0 * B 0 0,
           A 0 0 * B 1 1 + A 1 1 * B 0 0 + A 1 0 * B 0 1 + A 0 1 * B 1 0,
           A 0 0 * B 1 2 + A 1 1 * B 0 1 + A 1 0 * B 0 2 + A 0 1 * B 1 1,
           A 1 1 * B 0 2 + A 0 1 * B 1 2;
         A 0 0 * B 2 0 + A 1 0 * B 1 0,
           A 0 0 * B 2 1 + A 1 1 * B 1 0 + A 1 0 * B 1 1 + A 0 1 * B 2 0,
           A 0 0 * B 2 2 + A 1 1 * B 1 1 + A 1 0 * B 1 2 + A 0 1 * B 2 1,
           A 1 1 * B 1 2 + A 0 1 * B 2 2;
         A 1 0 * B 2 0, A 1 1 * B 2 0 + A 1 0 * B 2 1,
           A 1 1 * B 2 1 + A 1 0 * B 2 2, A 1 1 * B 2 2] := by
  intro F T
  let e : Fin 2 × Fin 3 ≃ rectIndex ![2, 3] :=
    { toFun := fun p ↦ twoIdx p.1 p.2
      invFun := fun i ↦ (i 0, i 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun i ↦ by ext s; fin_cases s <;> rfl }
  have hsum :
      ∀ f : rectIndex ![2, 3] → R,
        (∑ i : rectIndex ![2, 3], f i) =
          f (twoIdx 0 0) + f (twoIdx 0 1) + f (twoIdx 0 2) +
            f (twoIdx 1 0) + f (twoIdx 1 1) + f (twoIdx 1 2) := by
    intro f
    rw [← e.sum_comp]
    simp [e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, add_assoc]
  ext r c
  simp only [Matrix.of_apply, stretchingMap_apply, T, tensorMatEquiv_tprod,
    Matrix.modeKronOp_apply, Fin.prod_univ_two, twoMat_zero, twoMat_one]
  simp_rw [hsum]
  fin_cases r <;> fin_cases c <;>
    simp [F] <;> ring

/-- **Example `ex:ex_d`**: on `\{0,1\}^2` with `F(i_1, i_2) = \max(i_1, i_2)`, the explicit
`2 \times 2` matrix `\rho_F^{\mathbb{A}}(A \otimes B)` on `\{0, 1\}`. -/
theorem exD_tprod_matrix {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ max (i 0 : ℤ) (i 1 : ℤ)
    let T := tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat A B s)
    Matrix.of (fun r c : Fin 2 ↦ stretchingMap F T (r : ℤ) (c : ℤ)) =
      !![A 0 0 * B 0 0, A 0 0 * B 0 1 + A 0 1 * (B 0 0 + B 0 1);
         A 0 0 * B 1 0 + A 1 0 * (B 0 0 + B 1 0),
           A 0 0 * B 1 1 + A 0 1 * (B 1 0 + B 1 1) + A 1 0 * (B 0 1 + B 1 1) +
             A 1 1 * (B 0 0 + B 1 0 + B 0 1 + B 1 1)] := by
  intro F T
  ext r c
  simp only [Matrix.of_apply, stretchingMap_apply, T, tensorMatEquiv_tprod,
    Matrix.modeKronOp_apply, Fin.prod_univ_two, twoMat_zero, twoMat_one]
  simp_rw [sum_rectIndex_two_two]
  fin_cases r <;> fin_cases c <;>
    simp [F] <;> ring

/-- **Example `ex:ex_d` (swap symmetry)**: `\rho_F^{\mathbb{A}}(A \otimes B) =
\rho_F^{\mathbb{A}}(B \otimes A)`. -/
theorem exD_tprod_symm {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) (a b : ℤ) :
    let F : rectIndex ![2, 2] → ℤ := fun i ↦ max (i 0 : ℤ) (i 1 : ℤ)
    stretchingMap F (tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat A B s)) a b =
      stretchingMap F (tensorMatEquiv ![2, 2] R (⨂ₜ[R] s : Fin 2, twoMat B A s)) a b := by
  intro F
  simp only [stretchingMap_apply, tensorMatEquiv_tprod, Matrix.modeKronOp_apply,
    Fin.prod_univ_two, twoMat_zero, twoMat_one]
  simp_rw [sum_rectIndex_two_two]
  simp [F, mul_comm]
  abel

/-- **Example `ex:ex_d` (convolution product)**:
`(T^1 \ast T^2)_{i,j} = T^1_{i,(0,0)} T^2_{(0,0),j} +
(T^1_{i,(0,1)} + T^1_{i,(1,0)} + T^1_{i,(1,1)})(T^2_{(0,1),j} + T^2_{(1,0),j} + T^2_{(1,1),j})`. -/
theorem exD_convMul_apply {R : Type*} [CommRing R]
    (T₁ T₂ : Matrix (rectIndex ![2, 2]) (rectIndex ![2, 2]) R)
    (i j : rectIndex ![2, 2]) :
    let F : rectIndex ![2, 2] → ℤ := fun k ↦ max (k 0 : ℤ) (k 1 : ℤ)
    convMul F T₁ T₂ i j =
      T₁ i (twoIdx 0 0) * T₂ (twoIdx 0 0) j +
        (T₁ i (twoIdx 0 1) + T₁ i (twoIdx 1 0) + T₁ i (twoIdx 1 1)) *
          (T₂ (twoIdx 0 1) j + T₂ (twoIdx 1 0) j + T₂ (twoIdx 1 1) j) := by
  intro F
  rw [convMul_apply]
  simp_rw [sum_rectIndex_two_two]
  simp [F]
  ring

end WorkedExamples

end Papers.arxiv_2302_03160
