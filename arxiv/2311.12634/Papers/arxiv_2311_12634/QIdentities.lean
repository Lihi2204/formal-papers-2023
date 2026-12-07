module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malvina Vamvakari, "On q-Order Statistics", arXiv:2311.12634 (published in Seminaire Lotharingien
de Combinatoire 87B, 2023, Article 9), https://arxiv.org/abs/2311.12634. Original paper copyright
(c) 2023 Malvina Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.QCalculus.QGauss
public import Papers.arxiv_2311_12634.QSeries
public import TauCeti.Data.Finset.Inversions

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin

/-!
# Combinatorial $q$-Identities, $q$-Vandermonde, and Product Expansions

Formalization of MacMahon's inversion theorem, ordered-partition and $(0, 1)$-matrix
$q$-multinomial expansions, the real-parameter $q$-Vandermonde identity, alternating reciprocal
$q$-binomial identities, and finite $q$-binomial product expansions from Section 2.1 of Malvina
Vamvakari, *On $q$-Order Statistics* (`arXiv:2311.12634`).

## Main declarations

* **Permutation inversions and ordered-partition / $(0, 1)$-matrix expansions**:
  - `Papers.arxiv_2311_12634.permInversions`, `Papers.arxiv_2311_12634.sum_perm_pow_inversions`,
    `Papers.arxiv_2311_12634.sum_perm_pow_inversions_inv`: permutation inversion counts and
    MacMahon's theorem.
  - `Papers.arxiv_2311_12634.orderedPart3Inversions`, `Papers.arxiv_2311_12634.orderedPart3`,
    `Papers.arxiv_2311_12634.sum_orderedPart3_pow_inversions`,
    `Papers.arxiv_2311_12634.sum_orderedPart3_pow_inversions_inv`,
    `Papers.arxiv_2311_12634.orderedPartInversions`, `Papers.arxiv_2311_12634.orderedPart`,
    `Papers.arxiv_2311_12634.mem_orderedPart`,
    `Papers.arxiv_2311_12634.sum_orderedPart_pow_inversions`,
    `Papers.arxiv_2311_12634.sum_orderedPart_pow_inversions_inv`,
    `Papers.arxiv_2311_12634.qmultinomialseries_counterexample`: cross-block inversion expansions
    for ordered 3-partitions and general `m`-partitions, plus counterexample to raw
    subset-element weights.
  - `Papers.arxiv_2311_12634.binaryMatrix`,
    `Papers.arxiv_2311_12634.sum_binaryMatrix_pow_weight`,
    `Papers.arxiv_2311_12634.qmultinomialseries2_counterexample`: $(0, 1)$-matrix summation
    evaluation and counterexample without column disjointness and cross-block weights.
* **Real-parameter $q$-Vandermonde identity**: `Papers.arxiv_2311_12634.qVandermonde_falling`,
  `Papers.arxiv_2311_12634.qVandermonde_binom_counterexample`.
* **Alternating reciprocal $q$-binomial identities**:
  `Papers.arxiv_2311_12634.sum_neg_one_pow_qBinom_div_qReal`,
  `Papers.arxiv_2311_12634.sum_neg_one_pow_qBinom_div_qReal_inv`,
  `Papers.arxiv_2311_12634.sum_neg_one_pow_qBinom_div_qInt`,
  `Papers.arxiv_2311_12634.sum_neg_one_pow_qBinom_div_qInt_inv`.
* **Finite $q$-binomial product expansions**: `Papers.arxiv_2311_12634.prod_one_add_mul_pow`,
  `Papers.arxiv_2311_12634.prod_Icc_one_add_mul_pow`,
  `Papers.arxiv_2311_12634.prod_one_sub_mul_inv_pow_qInv`,
  `Papers.arxiv_2311_12634.prod_one_sub_mul_inv_pow`,
  `Papers.arxiv_2311_12634.prod_Icc_one_sub_mul_inv_pow`.

## Source correspondence

From `Vamvakari.tex` (Section 2.1, lines 94--152):

* Unnumbered $q$-Vandermonde equation (line 98): `Papers.arxiv_2311_12634.qVandermonde_falling`,
  `Papers.arxiv_2311_12634.qVandermonde_binom_counterexample`.
* Eq. (3) (line 103): `Papers.arxiv_2311_12634.sum_neg_one_pow_qBinom_div_qInt`,
  `Papers.arxiv_2311_12634.sum_neg_one_pow_qBinom_div_qReal`.
* Eq. (4) (line 108):
  `Papers.arxiv_2311_12634.sum_neg_one_pow_qBinom_div_qInt_inv`,
  `Papers.arxiv_2311_12634.sum_neg_one_pow_qBinom_div_qReal_inv`.
* Line 111 & Eq. (5) (line 115): `Papers.arxiv_2311_12634.prod_one_add_mul_pow`,
  `Papers.arxiv_2311_12634.prod_Icc_one_add_mul_pow`,
  `Papers.arxiv_2311_12634.prod_one_sub_mul_inv_pow_qInv`,
  `Papers.arxiv_2311_12634.prod_one_sub_mul_inv_pow`,
  `Papers.arxiv_2311_12634.prod_Icc_one_sub_mul_inv_pow`.
* Eq. (9) (line 141): `Papers.arxiv_2311_12634.permInversions`,
  `Papers.arxiv_2311_12634.sum_perm_pow_inversions`,
  `Papers.arxiv_2311_12634.orderedPart3Inversions`, `Papers.arxiv_2311_12634.orderedPart3`,
  `Papers.arxiv_2311_12634.sum_orderedPart3_pow_inversions`,
  `Papers.arxiv_2311_12634.orderedPartInversions`, `Papers.arxiv_2311_12634.orderedPart`,
  `Papers.arxiv_2311_12634.sum_orderedPart_pow_inversions`,
  `Papers.arxiv_2311_12634.sum_orderedPart_pow_inversions_inv`,
  `Papers.arxiv_2311_12634.qmultinomialseries_counterexample`.
* Eq. (10) (line 148): `Papers.arxiv_2311_12634.binaryMatrix`,
  `Papers.arxiv_2311_12634.sum_binaryMatrix_pow_weight`,
  `Papers.arxiv_2311_12634.qmultinomialseries2_counterexample`.

## Formalization Notes

* Line 98 ($q$-Vandermonde) writes $\binom{x+y}{n}_q$ on the left-hand side while the
  right-hand side sums products of $q$-falling factorials $[x]_k [y]_{n-k}$ without dividing by
  $[n]_q!$. The identity holds for the $q$-falling factorial $[x+y]_{q,n}$
  (`Papers.arxiv_2311_12634.qVandermonde_falling`) and fails as written for $\binom{x+y}{n}_q$
  at $n = 2$, $x = y = 1$ for every $0 < q < 1$
  (`Papers.arxiv_2311_12634.qVandermonde_binom_counterexample`).
* Eq. (9) (line 141) and Eq. (10) (line 148): the raw
  subset-element weights $m_{j,1} + \cdots + m_{j,k_j} - \binom{k_j + 1}{2}$ in $\{1,\dots,n\}$
  without shifting by previously chosen blocks yield $2q + 2q^2 + 2q^3 \ne \binom{3}{1,1,1}_q$
  for $(k_1, k_2, k_3) = (1, 1, 1)$
  (`Papers.arxiv_2311_12634.qmultinomialseries_counterexample`), while summing unconstrained
  $(0, 1)$-matrices with row sums $k_j$ produces $\prod_{j=1}^r \binom{n}{k_j}_q$
  (`Papers.arxiv_2311_12634.sum_binaryMatrix_pow_weight`), which disagrees with
  $\binom{2}{1, 1}_q$ (`Papers.arxiv_2311_12634.qmultinomialseries2_counterexample`). Weighting
  each ordered partition by its cross-block inversion count recovers $\binom{a + b + c}{a, b, c}_q$
  (`Papers.arxiv_2311_12634.sum_orderedPart3_pow_inversions`).
-/

public section

namespace Papers.arxiv_2311_12634

open QCalculus

/-! ### Permutation inversions and ordered-partition $q$-multinomial expansions -/

section InversionsAndMultinomial

/-- Number of inversions of a permutation $\sigma$ of `Fin n`, i.e., pairs $(i, j)$ with $i < j$
and $\sigma(j) < \sigma(i)$. -/
@[expose, nolint defsWithUnderscore] def permInversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.inversions σ).card

/-- Defining inversion-set cardinality formula for `QCalculus.permInversions`. -/
theorem permInversions_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permInversions σ = (Finset.univ.inversions σ).card := rfl

/-- Filter-cardinality expression for `QCalculus.permInversions`. -/
theorem permInversions_eq_card_filter {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permInversions σ =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [permInversions_def, Finset.inversions_univ]

/-- The identity permutation has zero inversions. -/
@[simp, grind =]
theorem permInversions_one (n : ℕ) : permInversions (1 : Equiv.Perm (Fin n)) = 0 := by
  rw [permInversions_def, Equiv.Perm.coe_one, Finset.inversions_id, Finset.card_empty]

/-- Inversion count is invariant under permutation inversion:
$\mathrm{inv}(\sigma^{-1}) = \mathrm{inv}(\sigma)$. -/
theorem permInversions_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permInversions σ⁻¹ = permInversions σ := by
  rw [permInversions_eq_card_filter, permInversions_eq_card_filter]
  refine Finset.card_nbij (fun p ↦ (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (σ⁻¹.injective h.2) (σ⁻¹.injective h.1)
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(σ j, σ i), Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hp.2, by simpa using hp.1⟩), by simp⟩

private lemma permInversions_decomposeFin'Symm {n : ℕ} (i : Fin (n + 2))
    (σ : Equiv.Perm (Fin (n + 1))) :
    permInversions (Equiv.Perm.decomposeFin'Symm i σ) = (i : ℕ) + permInversions σ := by
  rw [permInversions_def, permInversions_def, Finset.card_univ_inversions_eq_comp_succAbove
    (Equiv.Perm.decomposeFin'Symm i σ) 0]
  have hcomp : ((Equiv.Perm.decomposeFin'Symm i σ : Fin (n + 2) → Fin (n + 2)) ∘
      (0 : Fin (n + 2)).succAbove) = i.succAbove ∘ σ := by
    ext j
    simp [Fin.succAbove_zero]
  have hinj : (Finset.univ.inversions
      (i.succAbove ∘ (σ : Fin (n + 1) → Fin (n + 1)))).card = (Finset.univ.inversions σ).card := by
    rw [Finset.inversions_univ, Finset.inversions_univ]
    refine Finset.card_nbij id (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ h) (fun p hp ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, Fin.succAbove_lt_succAbove_iff.mp hp.2⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1,
        Fin.succAbove_lt_succAbove_iff.mpr hp.2⟩), rfl⟩
  have hzero_left :
      ((Finset.univ : Finset (Fin (n + 2))).filter fun j ↦ j < 0 ∧
        Equiv.Perm.decomposeFin'Symm i σ 0 < Equiv.Perm.decomposeFin'Symm i σ j).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    exact Fin.not_lt_zero j (Finset.mem_filter.mp hj).2.1
  have hzero_right :
      ((Finset.univ : Finset (Fin (n + 2))).filter fun j ↦ (0 : Fin (n + 2)) < j ∧
        Equiv.Perm.decomposeFin'Symm i σ j < Equiv.Perm.decomposeFin'Symm i σ 0).card =
        (i : ℕ) := by
    let e : Fin (n + 1) ↪ Fin (n + 2) :=
      ⟨fun k ↦ (σ.symm k).succ, fun k₁ k₂ h ↦ σ.symm.injective (Fin.succ_injective _ h)⟩
    have he : ∀ k : Fin (n + 1), e k = (σ.symm k).succ := fun _ ↦ rfl
    have hmap : ((Finset.univ : Finset (Fin (n + 2))).filter fun j ↦ (0 : Fin (n + 2)) < j ∧
        Equiv.Perm.decomposeFin'Symm i σ j < Equiv.Perm.decomposeFin'Symm i σ 0) =
        (Finset.univ.filter fun k : Fin (n + 1) ↦ k.castSucc < i).map e := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨hj0, hjlt⟩
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0.ne'
        rw [Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ] at hjlt
        refine ⟨σ k, ?_, ?_⟩
        · rcases lt_or_ge (σ k).castSucc i with hlt | hle
          · exact hlt
          · exfalso
            rw [Fin.succAbove_of_le_castSucc _ _ hle] at hjlt
            have h1 : ((σ k).succ : ℕ) < (i : ℕ) := Fin.lt_def.mp hjlt
            have h2 : (i : ℕ) ≤ (σ k : ℕ) := Fin.le_def.mp hle
            simp only [Fin.val_succ] at h1
            omega
        · rw [he, Equiv.symm_apply_apply]
      · rintro ⟨k, hk, rfl⟩
        rw [he]
        refine ⟨Fin.succ_pos _, ?_⟩
        rw [Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ,
          Equiv.apply_symm_apply, Fin.succAbove_of_castSucc_lt _ _ hk]
        exact hk
    have hflt : (Finset.univ.filter fun k : Fin (n + 1) ↦ k.castSucc < i) =
        Finset.univ.filter fun k : Fin (n + 1) ↦ (k : ℕ) < (i : ℕ) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc]
    rw [hmap, Finset.card_map, hflt, Fin.card_filter_val_lt,
      min_eq_right (Nat.le_of_lt_succ i.isLt)]
  rw [hcomp, hinj, hzero_left, hzero_right, add_zero, add_comm]

/-- MacMahon's inversion generating-function theorem over any commutative semiring `A`:
$\sum_{\sigma \in S_n} q^{\mathrm{inv}(\sigma)} = [n]_q!$. -/
theorem sum_perm_pow_inversions {A : Type*} [CommSemiring A] (q : A) (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), q ^ permInversions σ) = QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [← Fintype.sum_equiv (Equiv.Perm.decomposeFin' (n := m)).symm
        (fun p : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ↦ q ^ ((p.1 : ℕ) + permInversions p.2))
        (fun σ ↦ q ^ permInversions σ)
        (fun p ↦ by rw [Equiv.Perm.decomposeFin'_symm, permInversions_decomposeFin'Symm])]
      rw [Fintype.sum_prod_type]
      simp_rw [pow_add, ← Finset.mul_sum, ← Finset.sum_mul, ih]
      rw [Fin.sum_univ_eq_sum_range, ← QAnalogue.qInt_def, mul_comm,
        QAnalogue.qFactorial_succ q (m + 1)]

/-- Base-inverted MacMahon theorem over a field `K` with $q \ne 0$:
$\sum_{\sigma \in S_n} (q^{\mathrm{inv}(\sigma)})^{-1} = q^{-\binom{n}{2}} [n]_q!$. -/
theorem sum_perm_pow_inversions_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), (q ^ permInversions σ)⁻¹) =
      (q ^ n.choose 2)⁻¹ * QAnalogue.qFactorial q n := by
  rw [← qFactorial_inv hq n, ← sum_perm_pow_inversions q⁻¹ n]
  refine Finset.sum_congr rfl fun σ _ ↦ (inv_pow q _).symm

/-- Number of cross-block inversions of an ordered 3-partition $(A, B, C)$ of `Fin n`: pairs
$(x, y)$ in $A \times B$, $A \times C$, or $B \times C$ with $y < x$. -/
@[expose, nolint defsWithUnderscore]
def orderedPart3Inversions {n : ℕ} (A B C : Finset (Fin n)) : ℕ :=
  ((A ×ˢ B).filter fun p ↦ p.2 < p.1).card +
    ((A ×ˢ C).filter fun p ↦ p.2 < p.1).card +
    ((B ×ˢ C).filter fun p ↦ p.2 < p.1).card

/-- Defining sum-of-cardinalities formula for `QCalculus.orderedPart3Inversions`. -/
theorem orderedPart3Inversions_def {n : ℕ} (A B C : Finset (Fin n)) :
    orderedPart3Inversions A B C =
      ((A ×ˢ B).filter fun p ↦ p.2 < p.1).card +
        ((A ×ˢ C).filter fun p ↦ p.2 < p.1).card +
        ((B ×ˢ C).filter fun p ↦ p.2 < p.1).card := rfl

/-- The finset of ordered 3-partitions $(A, B, C)$ of `Fin n` with block cardinalities
$(a, b, c)$. -/
@[expose, nolint defsWithUnderscore] def orderedPart3 (n a b c : ℕ) :
    Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
    ((Finset.univ : Finset (Fin n)).powersetCard b ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard c)).filter
    fun p ↦ Disjoint p.1 p.2.1 ∧ Disjoint p.1 p.2.2 ∧ Disjoint p.2.1 p.2.2 ∧
      p.1 ∪ p.2.1 ∪ p.2.2 = Finset.univ

/-- Defining filtered-product formula for `QCalculus.orderedPart3`. -/
theorem orderedPart3_def (n a b c : ℕ) :
    orderedPart3 n a b c =
      ((Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard b ×ˢ
          (Finset.univ : Finset (Fin n)).powersetCard c)).filter
        fun p ↦ Disjoint p.1 p.2.1 ∧ Disjoint p.1 p.2.2 ∧ Disjoint p.2.1 p.2.2 ∧
          p.1 ∪ p.2.1 ∪ p.2.2 = Finset.univ := rfl

/-- Membership characterization for `QCalculus.orderedPart3`. -/
theorem mem_orderedPart3 {n a b c : ℕ} {A B C : Finset (Fin n)} :
    (A, B, C) ∈ orderedPart3 n a b c ↔
      A.card = a ∧ B.card = b ∧ C.card = c ∧ Disjoint A B ∧ Disjoint A C ∧
        Disjoint B C ∧ A ∪ B ∪ C = Finset.univ := by
  simp only [orderedPart3_def, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  tauto

private lemma card_product_filter_lt_self {m : ℕ} (S : Finset (Fin m)) :
    ((S ×ˢ S).filter fun p ↦ p.2 < p.1).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_nbij (fun p ↦ {p.1, p.2}) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.insert_subset hp.1.1 (Finset.singleton_subset_iff.mpr hp.1.2), ?_⟩
    exact Finset.card_pair hp.2.ne'
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have heq : ({x₁, y₁} : Finset (Fin m)) = {x₂, y₂} := h
    have hx₁ : x₁ ∈ ({x₂, y₂} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self x₁ {y₁}
    have hy₁ : y₁ ∈ ({x₂, y₂} : Finset (Fin m)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    rcases Finset.mem_insert.mp hx₁ with rfl | h1'
    · rcases Finset.mem_insert.mp hy₁ with rfl | hxy
      · exact False.elim (lt_irrefl _ hp₁.2)
      · rw [Finset.mem_singleton.mp hxy]
    · rw [Finset.mem_singleton] at h1'
      rcases Finset.mem_insert.mp hy₁ with rfl | h2'
      · exfalso; exact (hp₁.2.trans (h1' ▸ hp₂.2)).false
      · rw [Finset.mem_singleton] at h2'
        exfalso; rw [h1', h2'] at hp₁; exact lt_irrefl _ hp₁.2
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT.2
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine ⟨(y, x), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)),
          hT.1 (Finset.mem_insert_self x _)⟩, hlt⟩), ?_⟩
      exact Finset.pair_comm y x
    · exact ⟨(x, y), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hT.1 (Finset.mem_insert_self x _),
          hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩, hgt⟩), rfl⟩

private lemma card_product_filter_lt_compl {m : ℕ} (S : Finset (Fin m)) :
    ((S ×ˢ Sᶜ).filter fun p ↦ p.2 < p.1).card = (∑ i ∈ S, (i : ℕ)) - S.card.choose 2 := by
  have huniv : (S ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ p.2 < p.1) =
      (S ×ˢ S).filter (fun p ↦ p.2 < p.1) ∪ (S ×ˢ Sᶜ).filter (fun p ↦ p.2 < p.1) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_union, Finset.mem_compl]
    tauto
  have hdisj : Disjoint ((S ×ˢ S).filter (fun p ↦ p.2 < p.1))
      ((S ×ˢ Sᶜ).filter (fun p ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_compl.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2)
      (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
  have htot : ((S ×ˢ Finset.univ).filter fun p : Fin m × Fin m ↦ p.2 < p.1).card =
      ∑ i ∈ S, (i : ℕ) := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.card_filter]
    simpa only [Fin.lt_def, Fin.card_filter_val_lt] using min_eq_right i.isLt.le
  have hc := congrArg Finset.card huniv
  rw [Finset.card_union_of_disjoint hdisj, htot, card_product_filter_lt_self] at hc
  omega

/-- Repaired $q$-multinomial ordered-partition expansion: summing $q^{\mathrm{inv}(A, B, C)}$
over all ordered 3-partitions $(A, B, C)$ of `Fin n` with block sizes $(a, b, c)$ equals
$\binom{n}{a, b, c}_q$ over any commutative semiring `A`. -/
theorem sum_orderedPart3_pow_inversions {A : Type*} [CommSemiring A] (q : A) {n a b c : ℕ}
    (habc : a + b + c = n) :
    (∑ p ∈ orderedPart3 n a b c, q ^ orderedPart3Inversions p.1 p.2.1 p.2.2) =
      QAnalogue.qMultinom q [a, b, c] := by
  let S1 := (Finset.univ : Finset (Fin n)).powersetCard a
  let S2 := (Finset.univ : Finset (Fin (b + c))).powersetCard b
  let mkEmb : ∀ A : Finset (Fin n), A.card = a → Fin (b + c) ↪ Fin n := fun A hA ↦
    let hAc : Aᶜ.card = b + c := by
      have hc := Finset.card_compl A
      rw [Fintype.card_fin, hA] at hc
      omega
    ⟨fun i ↦ (Aᶜ.orderIsoOfFin hAc i : Fin n),
      Subtype.coe_injective.comp (Aᶜ.orderIsoOfFin hAc).injective⟩
  have hmkEmb_mem : ∀ (A : Finset (Fin n)) (hA : A.card = a) (i : Fin (b + c)),
      mkEmb A hA i ∈ Aᶜ := fun A hA i ↦
    (Aᶜ.orderIsoOfFin (by have hc := Finset.card_compl A; rw [Fintype.card_fin, hA] at hc; omega)
      i).2
  have hmkEmb_lt : ∀ (A : Finset (Fin n)) (hA : A.card = a) (i j : Fin (b + c)),
      mkEmb A hA i < mkEmb A hA j ↔ i < j := fun A hA i j ↦ by
    dsimp only [mkEmb, Function.Embedding.coeFn_mk]
    exact (Aᶜ.orderIsoOfFin
      (by have hc := Finset.card_compl A; rw [Fintype.card_fin, hA] at hc; omega)).lt_iff_lt
  have hbij :
      (∑ p ∈ S1 ×ˢ S2, q ^ ((∑ i ∈ p.1, (i : ℕ)) - a.choose 2) *
          q ^ ((∑ j ∈ p.2, (j : ℕ)) - b.choose 2)) =
        ∑ p ∈ orderedPart3 n a b c, q ^ orderedPart3Inversions p.1 p.2.1 p.2.2 := by
    refine Finset.sum_bij
      (fun p hp ↦
        have hA : p.1.card = a := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
        (p.1, p.2.map (mkEmb p.1 hA), p.2ᶜ.map (mkEmb p.1 hA)))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hA : p.1.card = a := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
      have hB : p.2.card = b := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      rw [mem_orderedPart3]
      refine ⟨hA, by rw [Finset.card_map, hB],
        by rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, hB, Nat.add_sub_cancel_left],
        ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hx hxB
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hxB
        exact Finset.mem_compl.mp (hmkEmb_mem p.1 hA i) hx
      · rw [Finset.disjoint_left]
        intro x hx hxC
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hxC
        exact Finset.mem_compl.mp (hmkEmb_mem p.1 hA i) hx
      · rw [Finset.disjoint_left]
        intro x hxB hxC
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxB
        obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp hxC
        have heq := (mkEmb p.1 hA).injective hij.symm
        exact Finset.mem_compl.mp hj (heq ▸ hi)
      · ext x
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_compl, Finset.mem_univ, iff_true]
        by_cases hxA : x ∈ p.1
        · exact Or.inl (Or.inl hxA)
        · have hxAc : x ∈ p.1ᶜ := Finset.mem_compl.mpr hxA
          let hAc : p.1ᶜ.card = b + c := by
            have hc := Finset.card_compl p.1
            rw [Fintype.card_fin, hA] at hc
            omega
          let i := (p.1ᶜ.orderIsoOfFin hAc).symm ⟨x, hxAc⟩
          have hxi : mkEmb p.1 hA i = x := by
            dsimp only [mkEmb, Function.Embedding.coeFn_mk, i]
            exact congrArg Subtype.val ((p.1ᶜ.orderIsoOfFin hAc).apply_symm_apply ⟨x, hxAc⟩)
          by_cases hi : i ∈ p.2
          · exact Or.inl (Or.inr ⟨i, hi, hxi⟩)
          · exact Or.inr ⟨i, hi, hxi⟩
    · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, hB, -⟩ := heq
      have hA₁ : A₁.card = a := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
      exact Prod.ext rfl (Finset.map_injective (mkEmb A₁ hA₁) hB)
    · rintro ⟨A, B, C⟩ hABC
      rw [mem_orderedPart3] at hABC
      rcases hABC with ⟨hA, hB, hC, hAB, hAC, hBC, huniv⟩
      have hAc : Aᶜ.card = b + c := by
        have hc := Finset.card_compl A
        rw [Fintype.card_fin, hA] at hc
        omega
      let φ := Aᶜ.orderIsoOfFin hAc
      let B' : Finset (Fin (b + c)) := Finset.univ.filter fun i ↦ (φ i : Fin n) ∈ B
      have hB'map : B'.map (mkEmb A hA) = B := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, B', mkEmb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hxB
          have hxAc : x ∈ Aᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hAB hxB)
          refine ⟨φ.symm ⟨x, hxAc⟩, ?_, ?_⟩
          · rw [φ.apply_symm_apply]
            exact hxB
          · exact congrArg Subtype.val (φ.apply_symm_apply ⟨x, hxAc⟩)
      have hC'map : B'ᶜ.map (mkEmb A hA) = C := by
        ext x
        simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          B', mkEmb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hmem : (φ i : Fin n) ∈ A ∪ B ∪ C := huniv.symm ▸ Finset.mem_univ _
          simp only [Finset.mem_union] at hmem
          rcases hmem with (hxA | hxB) | hxC
          · exact absurd hxA (Finset.mem_compl.mp (φ i).2)
          · exact absurd hxB hi
          · exact hxC
        · intro hxC
          have hxAc : x ∈ Aᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hAC hxC)
          refine ⟨φ.symm ⟨x, hxAc⟩, ?_, ?_⟩
          · intro hmem
            have hxB : x ∈ B := by
              have := hmem
              simpa [φ] using this
            exact Finset.disjoint_left.mp hBC hxB hxC
          · exact congrArg Subtype.val (φ.apply_symm_apply ⟨x, hxAc⟩)
      have hB'card : B'.card = b := by
        have := congrArg Finset.card hB'map
        rwa [Finset.card_map, hB] at this
      exact ⟨(A, B'), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB'card⟩⟩,
        Prod.ext rfl (Prod.ext hB'map hC'map)⟩
    · rintro ⟨A, B'⟩ hp
      have hA : A.card = a := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
      have hB' : B'.card = b := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      let B := B'.map (mkEmb A hA)
      let C := B'ᶜ.map (mkEmb A hA)
      have hBC_union : B ∪ C = Aᶜ := by
        ext x
        simp only [B, C, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) <;> exact hmkEmb_mem A hA i
        · intro hxAc
          have hAc : Aᶜ.card = b + c := by
            have hc := Finset.card_compl A
            rw [Fintype.card_fin, hA] at hc
            omega
          let i := (Aᶜ.orderIsoOfFin hAc).symm ⟨x, hxAc⟩
          have hxi : mkEmb A hA i = x := by
            dsimp only [mkEmb, Function.Embedding.coeFn_mk, i]
            exact congrArg Subtype.val ((Aᶜ.orderIsoOfFin hAc).apply_symm_apply ⟨x, hxAc⟩)
          by_cases hi : i ∈ B'
          · exact Or.inl ⟨i, hi, hxi⟩
          · exact Or.inr ⟨i, Finset.mem_compl.mpr hi, hxi⟩
      have hBC_disj : Disjoint B C := by
        rw [Finset.disjoint_left]
        intro x hxB hxC
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxB
        obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp hxC
        exact Finset.mem_compl.mp hj (((mkEmb A hA).injective hij.symm) ▸ hi)
      have hprod_disj : Disjoint ((A ×ˢ B).filter fun r ↦ r.2 < r.1)
          ((A ×ˢ C).filter fun r ↦ r.2 < r.1) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        exact Finset.disjoint_left.mp hBC_disj
          (Finset.mem_product.mp (Finset.mem_filter.mp hr1).1).2
          (Finset.mem_product.mp (Finset.mem_filter.mp hr2).1).2
      have hprod_union : ((A ×ˢ B).filter fun r ↦ r.2 < r.1) ∪
          ((A ×ˢ C).filter fun r ↦ r.2 < r.1) = (A ×ˢ Aᶜ).filter fun r ↦ r.2 < r.1 := by
        ext ⟨x, y⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, ← hBC_union]
        tauto
      have hAB_C : ((A ×ˢ B).filter fun r ↦ r.2 < r.1).card +
          ((A ×ˢ C).filter fun r ↦ r.2 < r.1).card = (∑ i ∈ A, (i : ℕ)) - a.choose 2 := by
        rw [← Finset.card_union_of_disjoint hprod_disj, hprod_union,
          card_product_filter_lt_compl, hA]
      have hBC_inv : ((B ×ˢ C).filter fun r ↦ r.2 < r.1).card =
          (∑ j ∈ B', (j : ℕ)) - b.choose 2 := by
        have hcomp := card_product_filter_lt_compl B'
        rw [hB'] at hcomp
        rw [← hcomp]
        refine Finset.card_nbij (fun r ↦ (mkEmb A hA r.1, mkEmb A hA r.2)) ?_ ?_ ?_ |>.symm
        · rintro ⟨i, j⟩ hr
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, B, C] at hr ⊢
          exact ⟨⟨Finset.mem_map_of_mem _ hr.1.1, Finset.mem_map_of_mem _ hr.1.2⟩,
            (hmkEmb_lt A hA j i).mpr hr.2⟩
        · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext ((mkEmb A hA).injective h.1) ((mkEmb A hA).injective h.2)
        · rintro ⟨x, y⟩ hxy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, B, C,
            Finset.mem_map] at hxy
          obtain ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hlt⟩ := hxy
          exact ⟨(i, j), Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hi, hj⟩, (hmkEmb_lt A hA j i).mp hlt⟩), rfl⟩
      dsimp only
      rw [orderedPart3Inversions_def, hAB_C, hBC_inv, pow_add]
  rw [← hbij, Finset.sum_product]
  have hinner : ∀ x ∈ S1,
      (∑ p ∈ S2, q ^ ((∑ i ∈ x, (i : ℕ)) - a.choose 2) * q ^ ((∑ j ∈ p, (j : ℕ)) - b.choose 2)) =
        q ^ ((∑ i ∈ x, (i : ℕ)) - a.choose 2) * QAnalogue.qBinom q (b + c) b := fun x _ ↦ by
    rw [← Finset.mul_sum, sum_powersetCard_qBinom q (Nat.le_add_right b c)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_powersetCard_qBinom q (by omega : a ≤ n)]
  have hcons := QAnalogue.qMultinom_cons q a [b, c]
  simp only [List.sum_cons, List.sum_nil, add_zero, QAnalogue.qMultinom_pair] at hcons
  rw [← habc, Nat.add_assoc, ← hcons]

/-- Base-inverted ordered-partition $q$-multinomial expansion over a field `K` with $q \ne 0$. -/
theorem sum_orderedPart3_pow_inversions_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {n a b c : ℕ} (habc : a + b + c = n) :
    (∑ p ∈ orderedPart3 n a b c, (q ^ orderedPart3Inversions p.1 p.2.1 p.2.2)⁻¹) =
      (q ^ (a * (b + c) + b * c))⁻¹ * QAnalogue.qMultinom q [a, b, c] := by
  rw [← qMultinom_inv_three hq a b c, ← sum_orderedPart3_pow_inversions q⁻¹ habc]
  refine Finset.sum_congr rfl fun p _ ↦ (inv_pow q _).symm

/-- Number of cross-block inversions of an ordered `m`-partition `P : Fin m → Finset (Fin n)`:
pairs `(x, y)` with `x ∈ P i`, `y ∈ P j`, `i < j`, and `y < x`. -/
@[expose, nolint defsWithUnderscore]
def orderedPartInversions {m n : ℕ} (P : Fin m → Finset (Fin n)) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m,
    if i < j then ((P i ×ˢ P j).filter fun p ↦ p.2 < p.1).card else 0

/-- Defining sum-of-cardinalities formula for `orderedPartInversions`. -/
theorem orderedPartInversions_def {m n : ℕ} (P : Fin m → Finset (Fin n)) :
    orderedPartInversions P =
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then ((P i ×ˢ P j).filter fun p ↦ p.2 < p.1).card else 0 := rfl

/-- The finset of ordered `m`-partitions `P : Fin m → Finset (Fin n)` of `Fin n` with block
cardinalities `k : Fin m → ℕ`. -/
@[expose, nolint defsWithUnderscore]
def orderedPart (m n : ℕ) (k : Fin m → ℕ) : Finset (Fin m → Finset (Fin n)) :=
  Finset.univ.filter fun P ↦
    (∀ j : Fin m, (P j).card = k j) ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = Finset.univ

/-- Defining filtered formula for `orderedPart`. -/
theorem orderedPart_def (m n : ℕ) (k : Fin m → ℕ) :
    orderedPart m n k =
      Finset.univ.filter fun P : Fin m → Finset (Fin n) ↦
        (∀ j : Fin m, (P j).card = k j) ∧
          (∀ i j : Fin m, i ≠ j → Disjoint (P i) (P j)) ∧
          Finset.univ.biUnion P = Finset.univ := rfl

/-- Membership characterization for `orderedPart`. -/
theorem mem_orderedPart {m n : ℕ} {k : Fin m → ℕ} {P : Fin m → Finset (Fin n)} :
    P ∈ orderedPart m n k ↔
      (∀ j : Fin m, (P j).card = k j) ∧
        (∀ i j : Fin m, i ≠ j → Disjoint (P i) (P j)) ∧
        Finset.univ.biUnion P = Finset.univ := by
  simp [orderedPart_def]

/-- General `(r + 1)`-part repaired $q$-multinomial ordered-partition expansion: summing
$q^{\mathrm{inv}(P)}$ over all ordered `m`-partitions `P` of `Fin n` with block sizes
`k : Fin m → ℕ` summing to `n` equals $\binom{n}{k_0, \ldots, k_{m-1}}_q$ over any
commutative semiring `A` (`Vamvakari.tex` Eq. (9)). -/
theorem sum_orderedPart_pow_inversions {A : Type*} [CommSemiring A] (q : A) :
    ∀ {m n : ℕ} (k : Fin m → ℕ), (∑ j : Fin m, k j) = n →
      (∑ P ∈ orderedPart m n k, q ^ orderedPartInversions P) =
        QAnalogue.qMultinom q (List.ofFn k)
  | 0, n, k, hk => by
    simp only [Fin.sum_univ_zero] at hk
    subst hk
    have huniq : orderedPart 0 0 k = {Fin.elim0} := by
      ext P
      simp only [mem_orderedPart, Finset.mem_singleton]
      constructor
      · intro _; ext j; exact j.elim0
      · intro hP; subst hP
        refine ⟨fun j ↦ j.elim0, fun i ↦ i.elim0, ?_⟩
        ext x; exact x.elim0
    rw [huniq, Finset.sum_singleton]
    have hinv : orderedPartInversions (Fin.elim0 : Fin 0 → Finset (Fin 0)) = 0 := by
      simp [orderedPartInversions_def]
    rw [hinv, pow_zero, List.ofFn_zero, QAnalogue.qMultinom_nil]
  | m + 1, n, k, hk => by
    have hsub_sum : ∑ j : Fin m, (k ∘ Fin.succ) j = n - k 0 := by
      have hs := Fin.sum_univ_succ k
      rw [hk] at hs
      exact Nat.eq_sub_of_add_eq' hs.symm
    have ih := sum_orderedPart_pow_inversions q (k ∘ Fin.succ) hsub_sum
    have hk0n : k 0 ≤ n := by
      have hs := Fin.sum_univ_succ k
      rw [hk] at hs
      exact Nat.le.intro hs.symm
    let S1 := (Finset.univ : Finset (Fin n)).powersetCard (k 0)
    let S2 := orderedPart m (n - k 0) (k ∘ Fin.succ)
    let mkEmb : ∀ S : Finset (Fin n), S.card = k 0 → Fin (n - k 0) ↪ Fin n := fun S hS ↦
      let hSc : Sᶜ.card = n - k 0 := by
        rw [Finset.card_compl, Fintype.card_fin, hS]
      ⟨fun i ↦ (Sᶜ.orderIsoOfFin hSc i : Fin n),
        Subtype.coe_injective.comp (Sᶜ.orderIsoOfFin hSc).injective⟩
    have hmkEmb_mem : ∀ (S : Finset (Fin n)) (hS : S.card = k 0) (i : Fin (n - k 0)),
        mkEmb S hS i ∈ Sᶜ := fun S hS i ↦
      (Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS]) i).2
    have hmkEmb_lt : ∀ (S : Finset (Fin n)) (hS : S.card = k 0) (i j : Fin (n - k 0)),
        mkEmb S hS i < mkEmb S hS j ↔ i < j := fun S hS i j ↦
      (Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS])).lt_iff_lt
    have hbij :
        (∑ p ∈ S1.sigma (fun _ ↦ S2),
            q ^ ((∑ i ∈ p.1, (i : ℕ)) - (k 0).choose 2) * q ^ orderedPartInversions p.2) =
          ∑ P ∈ orderedPart (m + 1) n k, q ^ orderedPartInversions P := by
      refine Finset.sum_bij
        (fun p hp ↦
          have hS : p.1.card = k 0 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).1).2
          Fin.cons p.1 (fun j ↦ (p.2 j).map (mkEmb p.1 hS)))
        ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
        have hS : p.1.card = k 0 := (Finset.mem_powersetCard.mp hp1).2
        obtain ⟨hQcard, hQdisj, hQunion⟩ := mem_orderedPart.mp hp2
        rw [mem_orderedPart]
        refine ⟨?_, ?_, ?_⟩
        · intro j
          refine Fin.cases hS (fun j' ↦ ?_) j
          simp only [Fin.cons_succ, Finset.card_map]
          exact hQcard j'
        · intro i j
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
            intro hij
          · exact absurd rfl hij
          · simp only [Fin.cons_zero, Fin.cons_succ, Finset.disjoint_left, Finset.mem_map]
            rintro x hx ⟨t, -, rfl⟩
            exact Finset.mem_compl.mp (hmkEmb_mem p.1 hS t) hx
          · simp only [Fin.cons_zero, Fin.cons_succ, Finset.disjoint_right, Finset.mem_map]
            rintro x hx ⟨t, -, rfl⟩
            exact Finset.mem_compl.mp (hmkEmb_mem p.1 hS t) hx
          · have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
            simp only [Fin.cons_succ]
            rw [Finset.disjoint_map]
            exact hQdisj i' j' hij'
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          by_cases hx : x ∈ p.1
          · exact ⟨0, by simpa using hx⟩
          · have hxSc : x ∈ p.1ᶜ := Finset.mem_compl.mpr hx
            have hSc : p.1ᶜ.card = n - k 0 := by rw [Finset.card_compl, Fintype.card_fin, hS]
            let idx := (p.1ᶜ.orderIsoOfFin hSc).symm ⟨x, hxSc⟩
            have hidx_univ : idx ∈ Finset.univ.biUnion p.2 := hQunion.symm ▸ Finset.mem_univ idx
            obtain ⟨j', -, hj'⟩ := Finset.mem_biUnion.mp hidx_univ
            refine ⟨j'.succ, ?_⟩
            simp only [Fin.cons_succ, Finset.mem_map]
            refine ⟨idx, hj', ?_⟩
            dsimp only [mkEmb, Function.Embedding.coeFn_mk, idx]
            exact congrArg Subtype.val ((p.1ᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨x, hxSc⟩)
      · rintro ⟨S₁, Q₁⟩ hp₁ ⟨S₂, Q₂⟩ hp₂ heq
        have hSeq : S₁ = S₂ := by
          have := congrFun heq 0
          simpa using this
        subst hSeq
        have hS₁ : S₁.card = k 0 :=
          (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).1).2
        have hQeq : Q₁ = Q₂ := by
          ext j x
          have hj := congrFun heq j.succ
          simp only [Fin.cons_succ] at hj
          exact Finset.ext_iff.mp (Finset.map_injective (mkEmb S₁ hS₁) hj) x
        rw [hQeq]
      · intro P hP
        obtain ⟨hPcard, hPdisj, hPunion⟩ := mem_orderedPart.mp hP
        have hS : (P 0).card = k 0 := hPcard 0
        have hSc : (P 0)ᶜ.card = n - k 0 := by rw [Finset.card_compl, Fintype.card_fin, hS]
        let φ := (P 0)ᶜ.orderIsoOfFin hSc
        let Q : Fin m → Finset (Fin (n - k 0)) :=
          fun j ↦ Finset.univ.filter fun i ↦ (φ i : Fin n) ∈ P j.succ
        have hQmap : ∀ j : Fin m, (Q j).map (mkEmb (P 0) hS) = P j.succ := by
          intro j
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Q, mkEmb,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hxP
            have hxSc : x ∈ (P 0)ᶜ :=
              Finset.mem_compl.mpr
                (Finset.disjoint_right.mp (hPdisj 0 j.succ (Fin.succ_ne_zero j).symm) hxP)
            refine ⟨φ.symm ⟨x, hxSc⟩, ?_, congrArg Subtype.val (φ.apply_symm_apply ⟨x, hxSc⟩)⟩
            rw [φ.apply_symm_apply]
            exact hxP
        have hQmem : Q ∈ S2 := by
          rw [mem_orderedPart]
          refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
          · have hc := congrArg Finset.card (hQmap j)
            rwa [Finset.card_map, hPcard j.succ] at hc
          · rw [Finset.disjoint_left]
            intro i₀ hi₀ hj₀
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q] at hi₀ hj₀
            exact Finset.disjoint_left.mp
              (hPdisj i.succ j.succ (fun h ↦ hij (Fin.succ_injective _ h))) hi₀ hj₀
          · ext i₀
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Q,
              iff_true]
            have hx : (φ i₀ : Fin n) ∈ Finset.univ.biUnion P := hPunion.symm ▸ Finset.mem_univ _
            obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
            refine Fin.cases (fun h0 ↦ ?_) (fun j' hj' ↦ ⟨j', hj'⟩) j hj
            exact absurd h0 (Finset.mem_compl.mp (φ i₀).2)
        refine ⟨⟨P 0, Q⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, hQmem⟩, ?_⟩
        ext j x
        refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp
        · simp only [Fin.cons_succ]
          exact Finset.ext_iff.mp (hQmap j') x
      · rintro ⟨S, Q⟩ hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
        have hS : S.card = k 0 := (Finset.mem_powersetCard.mp hp1).2
        obtain ⟨_, hQdisj, hQunion⟩ := mem_orderedPart.mp hp2
        dsimp only
        let P : Fin (m + 1) → Finset (Fin n) :=
          Fin.cons S (fun j ↦ (Q j).map (mkEmb S hS))
        have hP0_union : Finset.univ.biUnion (fun j : Fin m ↦ (Q j).map (mkEmb S hS)) = Sᶜ := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · rintro ⟨j, i, -, rfl⟩; exact hmkEmb_mem S hS i
          · intro hxSc
            have hSc : Sᶜ.card = n - k 0 := by rw [Finset.card_compl, Fintype.card_fin, hS]
            let idx := (Sᶜ.orderIsoOfFin hSc).symm ⟨x, hxSc⟩
            have hidx : idx ∈ Finset.univ.biUnion Q := hQunion.symm ▸ Finset.mem_univ idx
            obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hidx
            refine ⟨j, idx, hj, ?_⟩
            dsimp only [mkEmb, Function.Embedding.coeFn_mk, idx]
            exact congrArg Subtype.val ((Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨x, hxSc⟩)
        have hP0_disj : Pairwise fun i j : Fin m ↦
            Disjoint ((S ×ˢ (Q i).map (mkEmb S hS)).filter fun r ↦ r.2 < r.1)
              ((S ×ˢ (Q j).map (mkEmb S hS)).filter fun r ↦ r.2 < r.1) := by
          intro i j hij
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          have h1 : r.2 ∈ (Q i).map (mkEmb S hS) :=
            (Finset.mem_product.mp (Finset.mem_filter.mp hr1).1).2
          have h2 : r.2 ∈ (Q j).map (mkEmb S hS) :=
            (Finset.mem_product.mp (Finset.mem_filter.mp hr2).1).2
          obtain ⟨a, ha, haa⟩ := Finset.mem_map.mp h1
          obtain ⟨b, hb, hbb⟩ := Finset.mem_map.mp h2
          exact Finset.disjoint_left.mp (hQdisj i j hij) ha
            ((mkEmb S hS).injective (haa.trans hbb.symm) ▸ hb)
        have hfilter_biUnion :
            Finset.univ.biUnion (fun j : Fin m ↦
              (S ×ˢ (Q j).map (mkEmb S hS)).filter fun r ↦ r.2 < r.1) =
            (S ×ˢ Sᶜ).filter fun r ↦ r.2 < r.1 := by
          ext ⟨x, y⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_product, ← hP0_union]
          constructor
          · rintro ⟨j, ⟨hx, hy⟩, hlt⟩
            exact ⟨⟨hx, j, hy⟩, hlt⟩
          · rintro ⟨⟨hx, hyu⟩, hlt⟩
            obtain ⟨j, hy⟩ := hyu
            exact ⟨j, ⟨hx, hy⟩, hlt⟩
        have hhead : (∑ j : Fin (m + 1), if (0 : Fin (m + 1)) < j then
            ((P 0 ×ˢ P j).filter fun r ↦ r.2 < r.1).card else 0) =
            (∑ i ∈ S, (i : ℕ)) - (k 0).choose 2 := by
          rw [Fin.sum_univ_succ]
          simp only [lt_irrefl, ite_false, zero_add]
          have hpos : ∀ j : Fin m, (0 : Fin (m + 1)) < j.succ := fun j ↦ Fin.succ_pos j
          simp_rw [hpos, ite_true, P, Fin.cons_zero, Fin.cons_succ]
          rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hP0_disj hij), hfilter_biUnion,
            card_product_filter_lt_compl, hS]
        have htail : (∑ i : Fin m, ∑ j : Fin (m + 1), if i.succ < j then
            ((P i.succ ×ˢ P j).filter fun r ↦ r.2 < r.1).card else 0) =
            orderedPartInversions Q := by
          rw [orderedPartInversions_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.sum_univ_succ]
          simp only [Fin.not_lt_zero, ite_false, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i < j
          · simp only [hij, Fin.succ_lt_succ_iff, ite_true, P, Fin.cons_succ]
            refine Finset.card_nbij (fun r ↦ (mkEmb S hS r.1, mkEmb S hS r.2)) ?_ ?_ ?_ |>.symm
            · rintro ⟨a, b⟩ hab
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab ⊢
              exact ⟨⟨Finset.mem_map_of_mem _ hab.1.1, Finset.mem_map_of_mem _ hab.1.2⟩,
                (hmkEmb_lt S hS b a).mpr hab.2⟩
            · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
              simp only [Prod.mk.injEq] at h
              exact Prod.ext ((mkEmb S hS).injective h.1) ((mkEmb S hS).injective h.2)
            · rintro ⟨x, y⟩ hxy
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                Finset.mem_map] at hxy
              obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hlt⟩ := hxy
              exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨ha, hb⟩, (hmkEmb_lt S hS b a).mp hlt⟩), rfl⟩
          · simp only [hij, Fin.succ_lt_succ_iff, ite_false]
        have hinv_eq : orderedPartInversions P =
            ((∑ i ∈ S, (i : ℕ)) - (k 0).choose 2) + orderedPartInversions Q := by
          change (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if i < j then ((P i ×ˢ P j).filter fun r ↦ r.2 < r.1).card else 0) = _
          rw [Fin.sum_univ_succ, hhead, htail]
        rw [hinv_eq, pow_add]
    rw [← hbij, Finset.sum_sigma]
    have hinner : ∀ S ∈ S1,
        (∑ Q ∈ S2, q ^ ((∑ i ∈ S, (i : ℕ)) - (k 0).choose 2) * q ^ orderedPartInversions Q) =
          q ^ ((∑ i ∈ S, (i : ℕ)) - (k 0).choose 2) *
            QAnalogue.qMultinom q (List.ofFn (k ∘ Fin.succ)) :=
      fun S _ ↦ by rw [← Finset.mul_sum, ih]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_powersetCard_qBinom q hk0n]
    have hsum_tail : k 0 + (List.ofFn (k ∘ Fin.succ)).sum = n := by
      rw [List.sum_ofFn, ← hk, Fin.sum_univ_succ]
      rfl
    have hcons := QAnalogue.qMultinom_cons q (k 0) (List.ofFn (k ∘ Fin.succ))
    rw [hsum_tail] at hcons
    have hof : k 0 :: List.ofFn (k ∘ Fin.succ) = List.ofFn k := (List.ofFn_succ (f := k)).symm
    rw [← hcons, hof]

/-- Base-inverted general `(r + 1)`-part $q$-multinomial ordered-partition expansion over a
field `K` with $q \ne 0$. -/
theorem sum_orderedPart_pow_inversions_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {m n : ℕ} (k : Fin m → ℕ) (hk : (∑ j : Fin m, k j) = n) :
    (∑ P ∈ orderedPart m n k, (q ^ orderedPartInversions P)⁻¹) =
      (q ^ tailPairSum (List.ofFn k))⁻¹ * QAnalogue.qMultinom q (List.ofFn k) := by
  rw [← qMultinom_inv_eq_tailPairSum hq (List.ofFn k),
    ← sum_orderedPart_pow_inversions q⁻¹ k hk]
  refine Finset.sum_congr rfl fun P _ ↦ (inv_pow q _).symm

/-- Counterexample to the raw-index $q$-multinomial expansion: for
every $0 < q < 1$, summing the raw 1-based weights over disjoint 1-subsets $(A_1, A_2)$ of
`Fin 3` yields $2q + 2q^2 + 2q^3 \ne \binom{3}{1, 1, 1}_q$. -/
theorem qmultinomialseries_counterexample {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let rawSum : ℝ :=
      ∑ p ∈ ((Finset.univ : Finset (Fin 3)).powersetCard 1 ×ˢ
          (Finset.univ : Finset (Fin 3)).powersetCard 1).filter (fun p ↦ Disjoint p.1 p.2),
        q ^ ((∑ i ∈ p.1, ((i : ℕ) + 1)) - (1 + 1).choose 2) *
          q ^ ((∑ i ∈ p.2, ((i : ℕ) + 1)) - (1 + 1).choose 2)
    rawSum = 2 * q + 2 * q ^ 2 + 2 * q ^ 3 ∧ rawSum ≠ QAnalogue.qMultinom q [1, 1, 1] := by
  intro rawSum
  have hp : (Finset.univ : Finset (Fin 3)).powersetCard 1 =
      ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))) := by decide
  have hraw : rawSum = 2 * q + 2 * q ^ 2 + 2 * q ^ 3 := by
    dsimp only [rawSum]
    rw [hp, Finset.sum_filter, Finset.sum_product]
    have hs : ∀ i : Fin 3,
        q ^ ((∑ x ∈ ({i} : Finset (Fin 3)), ((x : ℕ) + 1)) - (1 + 1).choose 2) = q ^ (i : ℕ) :=
      fun i ↦ by simp
    simp
    ring
  have hqm : QAnalogue.qMultinom q [1, 1, 1] = 1 + 2 * q + 2 * q ^ 2 + q ^ 3 := by
    have hcons := QAnalogue.qMultinom_cons q 1 [1, 1]
    simp only [List.sum_cons, List.sum_nil, add_zero, QAnalogue.qMultinom_pair,
      QAnalogue.qBinom_one_right] at hcons
    rw [hcons, QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_zero]
    ring
  refine ⟨hraw, ?_⟩
  rw [hraw, hqm]
  have hq3 : q ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  linarith

/-- Finset of $(0, 1)$-matrices $M : \mathrm{Fin}\,r \times \mathrm{Fin}\,n \to \mathrm{Fin}\,2$
with row sums $\sum_i M_{j,i} = k_j$ for each $j$. -/
@[expose, nolint defsWithUnderscore]
def binaryMatrix (r n : ℕ) (k : Fin r → ℕ) : Finset (Fin r → Fin n → Fin 2) :=
  Finset.univ.filter fun M ↦ ∀ j : Fin r, (∑ i : Fin n, (M j i : ℕ)) = k j

/-- Defining filter formula for `QCalculus.binaryMatrix`. -/
theorem binaryMatrix_def (r n : ℕ) (k : Fin r → ℕ) :
    binaryMatrix r n k =
      Finset.univ.filter fun M : Fin r → Fin n → Fin 2 ↦
        ∀ j : Fin r, (∑ i : Fin n, (M j i : ℕ)) = k j := rfl

/-- Evaluation of the $(0, 1)$-matrix weighted sum in Eq. (10) over any
commutative semiring `A`: summing $\prod_{j=1}^r q^{\sum_{i=1}^n i\,k_{j,i} - \binom{k_j + 1}{2}}$
over all $0$-$1$ matrices with row sums $k_j \le n$ yields the product of $q$-binomial coefficients
$\prod_{j=1}^r \binom{n}{k_j}_q$. -/
theorem sum_binaryMatrix_pow_weight {A : Type*} [CommSemiring A] (q : A) (r n : ℕ)
    (k : Fin r → ℕ) (hk : ∀ j : Fin r, k j ≤ n) :
    (∑ M ∈ binaryMatrix r n k,
        ∏ j : Fin r, q ^ ((∑ i : Fin n, ((i : ℕ) + 1) * (M j i : ℕ)) - (k j + 1).choose 2)) =
      ∏ j : Fin r, QAnalogue.qBinom q n (k j) := by
  classical
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x <;> simp
  let rowEquiv : (Fin n → Fin 2) ≃ Finset (Fin n) :=
    { toFun := fun v ↦ Finset.univ.filter fun i ↦ v i = 1
      invFun := fun S i ↦ if i ∈ S then 1 else 0
      left_inv := fun v ↦ funext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hfin2 (v i) with h | h <;> simp [h]
      right_inv := fun S ↦ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hi <;> simp [hi] }
  have hrow_sum : ∀ v : Fin n → Fin 2, (∑ i : Fin n, (v i : ℕ)) = (rowEquiv v).card := by
    intro v
    change (∑ i : Fin n, (v i : ℕ)) = (Finset.univ.filter fun i ↦ v i = 1).card
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hfin2 (v i) with h | h <;> simp [h]
  have hrow_wt : ∀ v : Fin n → Fin 2,
      (∑ i : Fin n, ((i : ℕ) + 1) * (v i : ℕ)) = ∑ i ∈ rowEquiv v, ((i : ℕ) + 1) := by
    intro v
    change (∑ i : Fin n, ((i : ℕ) + 1) * (v i : ℕ)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i = 1), ((i : ℕ) + 1)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hfin2 (v i) with h | h <;> simp [h]
  let rowSet : Fin r → Finset (Fin n → Fin 2) := fun j ↦
    Finset.univ.filter fun v ↦ (∑ i : Fin n, (v i : ℕ)) = k j
  have hmat_eq : binaryMatrix r n k = Fintype.piFinset rowSet := by
    ext M
    simp [binaryMatrix_def, Fintype.mem_piFinset, rowSet]
  rw [hmat_eq, ← Finset.prod_univ_sum rowSet (fun j v ↦
    q ^ ((∑ i : Fin n, ((i : ℕ) + 1) * (v i : ℕ)) - (k j + 1).choose 2))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hbij : (∑ v ∈ rowSet j,
      q ^ ((∑ i : Fin n, ((i : ℕ) + 1) * (v i : ℕ)) - (k j + 1).choose 2)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k j),
        q ^ ((∑ i ∈ S, ((i : ℕ) + 1)) - (k j + 1).choose 2) := by
    refine Finset.sum_bij (fun v _ ↦ rowEquiv v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (hrow_sum v).symm.trans hv⟩
    · intro v₁ _ v₂ _ h
      exact rowEquiv.injective h
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨rowEquiv.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        rowEquiv.apply_symm_apply S⟩
      rw [hrow_sum, rowEquiv.apply_symm_apply, hS.2]
    · intro v _
      rw [hrow_wt]
  rw [hbij, sum_powersetCard_add_one_qBinom q (hk j)]

/-- Counterexample to the literal $(0, 1)$-matrix formula in Eq. (10): for
$n = 2$, $(k_1, k_2) = (1, 1)$, and every $0 < q$, summing the row-weight product over
`binaryMatrix 2 2 ![1, 1]` yields $(1 + q)^2 \ne 1 + q = \binom{2}{1, 1}_q$. -/
theorem qmultinomialseries2_counterexample {q : ℝ} (hq0 : 0 < q) :
    (∑ M ∈ binaryMatrix 2 2 ![1, 1],
        ∏ j : Fin 2, q ^ ((∑ i : Fin 2, ((i : ℕ) + 1) * (M j i : ℕ)) - (![1, 1] j + 1).choose 2)) ≠
      QAnalogue.qMultinom q [1, 1] := by
  have hk : ∀ j : Fin 2, (![1, 1] j : ℕ) ≤ 2 := fun j ↦ by fin_cases j <;> decide
  rw [sum_binaryMatrix_pow_weight q 2 2 ![1, 1] hk, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, QAnalogue.qMultinom_pair,
    QAnalogue.qBinom_one_right, QAnalogue.qInt_succ, QAnalogue.qInt_zero, zero_add, pow_zero,
    pow_one]
  intro heq
  nlinarith

end InversionsAndMultinomial

/-! ### Real-parameter $q$-Vandermonde identity and counterexample -/

section QVandermonde

/-- Real-parameter $q$-Vandermonde identity for $q$-falling factorials: for $0 < q$, $q \ne 1$,
$x, y \in \mathbb{R}$, and $n \in \mathbb{N}$,
$[x + y]_{q, n} = \sum_{k = 0}^n \binom{n}{k}_q q^{k(y - n + k)} [x]_{q, k} [y]_{q, n - k}$. -/
theorem qVandermonde_falling {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (x y : ℝ) (n : ℕ) :
    qFallingReal q (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * q ^ ((k : ℝ) * (y - (n : ℝ) + k)) *
          qFallingReal q x k * qFallingReal q y (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFallingReal_succ, ih, Finset.sum_mul]
    have hsplit_q : ∀ k : ℕ, k ≤ n →
        qReal q (x + y - n) =
          qReal q (y - ((n - k : ℕ) : ℝ)) +
            q ^ (y - ((n - k : ℕ) : ℝ)) * qReal q (x - k) := fun k hkn ↦ by
      rw [qReal_def, qReal_def, qReal_def, Nat.cast_sub hkn]
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
      have hadd : q ^ (y - ((n : ℝ) - k)) * q ^ (x - k) = q ^ (x + y - n) := by
        rw [← Real.rpow_add hq0]; congr 1; ring
      field_simp [h1q]
      rw [← hadd]
      ring
    have hdecomp :
        (∑ k ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n k * q ^ ((k : ℝ) * (y - (n : ℝ) + k)) *
              qFallingReal q x k * qFallingReal q y (n - k) * qReal q (x + y - n)) =
          (∑ k ∈ Finset.range (n + 1),
              q ^ (k : ℝ) * QAnalogue.qBinom q n k *
                q ^ ((k : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + k)) *
                qFallingReal q x k * qFallingReal q y (n + 1 - k)) +
          (∑ k ∈ Finset.range (n + 1),
              QAnalogue.qBinom q n k *
                q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
                qFallingReal q x (k + 1) * qFallingReal q y (n - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : n + 1 - k = (n - k) + 1 := by omega
      have hpow1 : q ^ ((k : ℝ) * (y - (n : ℝ) + k)) =
          q ^ (k : ℝ) * q ^ ((k : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + k)) := by
        rw [← Real.rpow_add hq0]; congr 1; push_cast; ring
      have hpow2 : q ^ ((k : ℝ) * (y - (n : ℝ) + k)) * q ^ (y - ((n - k : ℕ) : ℝ)) =
          q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_add hq0, Nat.cast_sub hkn]; congr 1; push_cast; ring
      rw [hsplit_q k hkn, mul_add, hsub1, qFallingReal_succ, qFallingReal_succ q x k]
      have hterm1 :
          QAnalogue.qBinom q n k * q ^ ((k : ℝ) * (y - (n : ℝ) + k)) * qFallingReal q x k *
              qFallingReal q y (n - k) * qReal q (y - ↑(n - k)) =
            q ^ (k : ℝ) * QAnalogue.qBinom q n k *
              q ^ ((k : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + k)) *
              qFallingReal q x k * (qFallingReal q y (n - k) * qReal q (y - ↑(n - k))) := by
        rw [hpow1]; ring
      have hterm2 :
          QAnalogue.qBinom q n k * q ^ ((k : ℝ) * (y - (n : ℝ) + k)) * qFallingReal q x k *
              qFallingReal q y (n - k) * (q ^ (y - ↑(n - k)) * qReal q (x - ↑k)) =
            QAnalogue.qBinom q n k *
              q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
              (qFallingReal q x k * qReal q (x - ↑k)) * qFallingReal q y (n - k) := by
        rw [← hpow2]; ring
      rw [hterm1, hterm2]
    have hs1 :
        (∑ k ∈ Finset.range (n + 1),
            q ^ (k : ℝ) * QAnalogue.qBinom q n k *
              q ^ ((k : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + k)) *
              qFallingReal q x k * qFallingReal q y (n + 1 - k)) =
          qFallingReal q y (n + 1) +
            ∑ k ∈ Finset.range n,
              q ^ ((k + 1 : ℕ) : ℝ) * QAnalogue.qBinom q n (k + 1) *
                q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
                qFallingReal q x (k + 1) * qFallingReal q y (n + 1 - (k + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul, QAnalogue.qBinom_zero_right,
        qFallingReal_zero, Nat.sub_zero]
      ring
    have hs2 :
        (∑ k ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n k *
              q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
              qFallingReal q x (k + 1) * qFallingReal q y (n - k)) =
          (∑ k ∈ Finset.range n,
              QAnalogue.qBinom q n k *
                q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
                qFallingReal q x (k + 1) * qFallingReal q y (n - k)) +
            q ^ (((n + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) *
              qFallingReal q x (n + 1) := by
      rw [Finset.sum_range_succ, QAnalogue.qBinom_self, Nat.sub_self, qFallingReal_zero, one_mul,
        mul_one]
    have htop :
        (∑ k ∈ Finset.range n,
            q ^ ((k + 1 : ℕ) : ℝ) * QAnalogue.qBinom q n (k + 1) *
              q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
              qFallingReal q x (k + 1) * qFallingReal q y (n + 1 - (k + 1))) +
          (∑ k ∈ Finset.range n,
              QAnalogue.qBinom q n k *
                q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
                qFallingReal q x (k + 1) * qFallingReal q y (n - k)) =
        ∑ k ∈ Finset.range n,
          QAnalogue.qBinom q (n + 1) (k + 1) *
            q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
            qFallingReal q x (k + 1) * qFallingReal q y (n + 1 - (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, QAnalogue.qBinom_succ_succ, Real.rpow_natCast]
      push_cast; ring
    have hrhs :
        (∑ k ∈ Finset.range (n + 1 + 1),
            QAnalogue.qBinom q (n + 1) k * q ^ ((k : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + k)) *
              qFallingReal q x k * qFallingReal q y (n + 1 - k)) =
          qFallingReal q y (n + 1) +
            (∑ k ∈ Finset.range n,
              QAnalogue.qBinom q (n + 1) (k + 1) *
                q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
                qFallingReal q x (k + 1) * qFallingReal q y (n + 1 - (k + 1))) +
            q ^ (((n + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) *
              qFallingReal q x (n + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul, QAnalogue.qBinom_zero_right,
        qFallingReal_zero, Nat.sub_zero, QAnalogue.qBinom_self, Nat.sub_self, mul_one]
      ring
    have hfin : qFallingReal q y (n + 1) +
        (∑ k ∈ Finset.range n,
            q ^ ((k + 1 : ℕ) : ℝ) * QAnalogue.qBinom q n (k + 1) *
              q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
              qFallingReal q x (k + 1) * qFallingReal q y (n + 1 - (k + 1))) +
        ((∑ k ∈ Finset.range n,
            QAnalogue.qBinom q n k *
              q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
              qFallingReal q x (k + 1) * qFallingReal q y (n - k)) +
          q ^ (((n + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) *
            qFallingReal q x (n + 1)) =
        qFallingReal q y (n + 1) +
          (∑ k ∈ Finset.range n,
            QAnalogue.qBinom q (n + 1) (k + 1) *
              q ^ (((k + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))) *
              qFallingReal q x (k + 1) * qFallingReal q y (n + 1 - (k + 1))) +
          q ^ (((n + 1 : ℕ) : ℝ) * (y - ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) *
            qFallingReal q x (n + 1) := by
      rw [← htop]; ring
    have hall := hdecomp.trans (by rw [hs1, hs2, hfin, ← hrhs])
    simpa only [Nat.cast_add, Nat.cast_one] using hall

/-- Counterexample to the $q$-binomial version of the $q$-Vandermonde formula: for every
$0 < q < 1$, at $n = 2$, $x = 1$, $y = 1$, $\binom{2}{2}_q = 1 \ne 1 + q$. -/
theorem qVandermonde_binom_counterexample {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    qBinomReal q (1 + 1) 2 ≠
      ∑ k ∈ Finset.range 3,
        QAnalogue.qBinom q 2 k * q ^ ((k : ℝ) * (1 - 2 + k)) *
          qFallingReal q 1 k * qFallingReal q 1 (2 - k) := by
  have hL : qBinomReal q (1 + 1) 2 = 1 := by
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      qBinomReal_natCast hq0 hq1.ne le_rfl, QAnalogue.qBinom_self]
  have hR : (∑ k ∈ Finset.range 3, QAnalogue.qBinom q 2 k * q ^ ((k : ℝ) * (1 - 2 + k)) *
      qFallingReal q 1 k * qFallingReal q 1 (2 - k)) = 1 + q := by
    have hV := qVandermonde_falling hq0 hq1.ne 1 1 2
    have hV_lhs : qFallingReal q (1 + 1) 2 = 1 + q := by
      rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, qFallingReal_succ, qFallingReal_one,
        show ((2 : ℕ) : ℝ) - (1 : ℕ) = 1 by norm_num, qReal_one hq1.ne, mul_one,
        qReal_natCast hq1.ne 2, QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_zero,
        zero_add, pow_zero, pow_one]
    have hV_rhs : (∑ k ∈ Finset.range (2 + 1),
        QAnalogue.qBinom q 2 k * q ^ ((k : ℝ) * (1 - (2 : ℕ) + k)) *
          qFallingReal q 1 k * qFallingReal q 1 (2 - k)) =
        ∑ k ∈ Finset.range 3,
          QAnalogue.qBinom q 2 k * q ^ ((k : ℝ) * (1 - 2 + k)) *
            qFallingReal q 1 k * qFallingReal q 1 (2 - k) := by
      norm_num
    rw [← hV_rhs, ← hV, hV_lhs]
  rw [hL, hR]
  linarith

end QVandermonde

/-! ### Alternating reciprocal $q$-binomial identities -/

section AlternatingReciprocal

private lemma qPochhammer_self_ne_zero_of_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    TauCeti.qPochhammer q q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ h
  have hpow : q ^ (k + 1) = (1 : ℝ) ^ (k + 1) := by simpa [pow_succ'] using h
  exact hq1 ((pow_left_inj₀ hq0.le zero_le_one (Nat.succ_ne_zero k)).mp hpow)

private lemma qPochhammer_rpow_succ_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {y : ℝ}
    (hy : 0 < y) (n : ℕ) : TauCeti.qPochhammer (q ^ (y + 1)) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ h
  have hr : q ^ (y + 1 + k) = (1 : ℝ) ^ (y + 1 + (k : ℝ)) := by
    rw [Real.rpow_add hq0, Real.rpow_natCast, Real.one_rpow]
    exact h
  exact hq1 ((Real.rpow_left_inj hq0.le zero_le_one (by positivity)).mp hr)

private lemma qPochhammer_rpow_div {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {y : ℝ} (hy : 0 < y)
    (k : ℕ) :
    TauCeti.qPochhammer (q ^ y) q k / TauCeti.qPochhammer (q ^ (y + 1)) q k =
      qReal q y / qReal q (y + k) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hyk : y + (k : ℝ) ≠ 0 := by positivity
  have hnum_ne : 1 - q ^ (y + (k : ℝ)) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hr : q ^ (y + (k : ℝ)) = (1 : ℝ) ^ (y + (k : ℝ)) := by rw [Real.one_rpow]; exact h.symm
    exact hq1 ((Real.rpow_left_inj hq0.le zero_le_one hyk).mp hr)
  have hden_ne : TauCeti.qPochhammer (q ^ (y + 1)) q k ≠ 0 :=
    qPochhammer_rpow_succ_ne_zero hq0 hq1 hy k
  have hshift : TauCeti.qPochhammer (q ^ y) q k * (1 - q ^ (y + (k : ℝ))) =
      (1 - q ^ y) * TauCeti.qPochhammer (q ^ (y + 1)) q k := by
    have hshift0 := TauCeti.qPochhammer_succ_left (q ^ y) q k
    rw [← Real.rpow_add_one hq0.ne' y, TauCeti.qPochhammer_succ] at hshift0
    have hpow : q ^ y * q ^ k = q ^ (y + (k : ℝ)) := by
      rw [Real.rpow_add hq0, Real.rpow_natCast]
    rwa [hpow] at hshift0
  rw [qReal_def, qReal_def, div_div_div_cancel_right₀ h1q]
  exact div_eq_div_iff hden_ne hnum_ne |>.mpr hshift

private lemma qFallingReal_add_natCast_eq_prod {q : ℝ} (y : ℝ) (n : ℕ) :
    qFallingReal q (y + n) n = ∏ j ∈ Finset.range n, qReal q (y + ((j + 1 : ℕ) : ℝ)) := by
  rw [qFallingReal_def, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjlt : j < n := Finset.mem_range.mp hj
  have h1 : n - (n - 1 - j) = j + 1 := by omega
  have hle : n - 1 - j ≤ n := by omega
  congr 1
  rw [← h1, Nat.cast_sub hle]
  ring

/-- Alternating reciprocal $q$-binomial identity for real $y > 0$:
$\sum_{k = 0}^n (-1)^k \binom{n}{k}_q q^{\binom{k + 1}{2} - n(y + k)} \frac{[y]_q}{[y + k]_q} =
\binom{y + n}{n}_q^{-1}$. -/
theorem sum_neg_one_pow_qBinom_div_qReal {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ)
    {y : ℝ} (hy : 0 < y) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * QAnalogue.qBinom q n k *
          q ^ (((k + 1).choose 2 : ℝ) - (n : ℝ) * (y + k)) *
          (qReal q y / qReal q (y + k))) = (qBinomReal q (y + n) n)⁻¹ := by
  have hqn : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero_of_pos hq0 hq1 n
  have hcn : TauCeti.qPochhammer (q ^ (y + 1)) q n ≠ 0 :=
    qPochhammer_rpow_succ_ne_zero hq0 hq1 hy n
  have hcv := sum_qChuVandermonde_right hq0.ne' (q ^ y) (q ^ (y + 1)) hqn hcn
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hqny : q ^ ((n : ℝ) * y) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
  have hrhs :
      (∏ j ∈ Finset.range n, (q ^ y - q ^ (y + 1) * q ^ j)) /
          TauCeti.qPochhammer (q ^ (y + 1)) q n =
        q ^ ((n : ℝ) * y) * (qBinomReal q (y + n) n)⁻¹ := by
    have hnum : (∏ j ∈ Finset.range n, (q ^ y - q ^ (y + 1) * q ^ j)) =
        q ^ ((n : ℝ) * y) * TauCeti.qPochhammer q q n := by
      have hfac : ∀ j : ℕ, q ^ y - q ^ (y + 1) * q ^ j = q ^ y * (1 - q * q ^ j) := fun j ↦ by
        rw [Real.rpow_add_one hq0.ne' y]; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Real.rpow_natCast (q ^ y) n, ← Real.rpow_mul hq0.le, mul_comm y n,
        TauCeti.qPochhammer_def]
    have hden : TauCeti.qPochhammer (q ^ (y + 1)) q n =
        (1 - q) ^ n * qFallingReal q (y + n) n := by
      rw [qFallingReal_add_natCast_eq_prod, TauCeti.qPochhammer_def,
        show (1 - q) ^ n = ∏ _j ∈ Finset.range n, (1 - q) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hexp : y + ((j + 1 : ℕ) : ℝ) = (y + 1) + (j : ℝ) := by push_cast; ring
      rw [qReal_def, mul_div_cancel₀ _ h1q, hexp, Real.rpow_add hq0 (y + 1) (j : ℝ),
        Real.rpow_natCast, mul_comm (q ^ (y + 1)) (q ^ j)]
    have hfall_ne : qFallingReal q (y + n) n ≠ 0 := by
      rw [qFallingReal_add_natCast_eq_prod, Finset.prod_ne_zero_iff]
      intro j _
      exact qReal_ne_zero hq0 hq1 (by positivity)
    rw [hnum, hden, qPochhammer_self_eq_one_sub_pow_mul_qFactorial, qBinomReal_def, inv_div]
    field_simp [pow_ne_zero n h1q, hfall_ne, (qFactorial_pos hq0.le n).ne']
  have hlhs :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * QAnalogue.qBinom q n k *
            q ^ (((k + 1).choose 2 : ℝ) - (n : ℝ) * (y + k)) *
            (qReal q y / qReal q (y + k))) =
        (∑ k ∈ Finset.range (n + 1),
          TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (q ^ y) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (y + 1)) q k) * q ^ k) /
          q ^ ((n : ℝ) * y) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hqk := qPochhammer_self_ne_zero_of_pos hq0 hq1 k
    have hqnk := qPochhammer_self_ne_zero_of_pos hq0 hq1 (n - k)
    have hck := qPochhammer_rpow_succ_ne_zero hq0 hq1 hy k
    rw [qPochhammer_inv_pow_eq hq0.ne' hkn hqnk, ← qPochhammer_rpow_div hq0 hq1 hy k]
    have hbin : QAnalogue.qBinom q n k * (TauCeti.qPochhammer q q k *
        TauCeti.qPochhammer q q (n - k)) = TauCeti.qPochhammer q q n :=
      qBinom_mul_qPochhammer_mul_qPochhammer q hkn
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hexp : q ^ (((k + 1).choose 2 : ℝ) - (n : ℝ) * (y + k)) =
        q ^ (k.choose 2) * (q ^ (n * k))⁻¹ * q ^ k / q ^ ((n : ℝ) * y) := by
      have hsub : (((k + 1).choose 2 : ℝ) - (n : ℝ) * (y + k)) =
          ((k.choose 2 : ℝ) + k) - (n * k : ℕ) - (n : ℝ) * y := by
        rw [hch]; push_cast; ring
      rw [hsub, Real.rpow_sub hq0, Real.rpow_sub hq0, Real.rpow_add hq0,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
      ring
    rw [hexp]
    have hdiv := eq_div_of_mul_eq (mul_ne_zero hqk hqnk) hbin
    rw [hdiv]
    field_simp [hqk, hqnk, hck, hqny, pow_ne_zero (n * k) hq0.ne']
  rw [hlhs, hcv, hrhs, mul_div_cancel_left₀ _ hqny]

/-- Base-inverted alternating reciprocal $q$-binomial identity for real $y > 0$:
$\sum_{k = 0}^n (-1)^k \binom{n}{k}_q q^{\binom{k + 1}{2} + n y} \frac{[y]_q}{[y + k]_q} =
\binom{y + n}{n}_{q^{-1}}^{-1}$. -/
theorem sum_neg_one_pow_qBinom_div_qReal_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ)
    {y : ℝ} (hy : 0 < y) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * QAnalogue.qBinom q n k *
          q ^ (((k + 1).choose 2 : ℝ) + (n : ℝ) * y) *
          (qReal q y / qReal q (y + k))) = (qBinomReal q⁻¹ (y + n) n)⁻¹ := by
  have hinv := sum_neg_one_pow_qBinom_div_qReal (inv_pos.mpr hq0) (inv_ne_one.mpr hq1) n hy
  rw [← hinv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqr_ne : qReal q (y + k) ≠ 0 := qReal_ne_zero hq0 hq1 (by positivity)
  rw [qBinom_inv hq0.ne' hkn, qReal_inv hq0 hq1 y, qReal_inv hq0 hq1 (y + k),
    Real.inv_rpow hq0.le]
  have hpow1 : (q ^ (((k + 1).choose 2 : ℝ) - (n : ℝ) * (y + k)))⁻¹ =
      q ^ ((n : ℝ) * (y + k) - ((k + 1).choose 2 : ℝ)) := by
    rw [← Real.rpow_neg hq0.le]; congr 1; ring
  have hpow2 : q ^ (1 - y) / q ^ (1 - (y + k)) = q ^ (k : ℝ) := by
    rw [← Real.rpow_sub hq0]; congr 1; ring
  have hch2 : 2 * ((k + 1).choose 2 : ℝ) = (k : ℝ) * (k + 1) := by
    have h : 2 * (k + 1).choose 2 = k * (k + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1) k,
        Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd]
    exact_mod_cast h
  have hexp : (q ^ (k * (n - k)))⁻¹ * q ^ ((n : ℝ) * (y + k) - ((k + 1).choose 2 : ℝ)) *
      q ^ (k : ℝ) = q ^ (((k + 1).choose 2 : ℝ) + (n : ℝ) * y) := by
    rw [← Real.rpow_natCast q (k * (n - k)), ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0,
      ← Real.rpow_add hq0]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub hkn]
    linarith
  have hdiv : q ^ (1 - y) * qReal q y / (q ^ (1 - (y + k)) * qReal q (y + k)) =
      q ^ (k : ℝ) * (qReal q y / qReal q (y + k)) := by
    rw [← hpow2]; ring
  rw [hpow1, hdiv]
  linear_combination ((-1 : ℝ) ^ k * QAnalogue.qBinom q n k *
    (qReal q y / qReal q (y + k))) * hexp.symm

/-- Alternating reciprocal $q$-binomial identity for natural $y > 0$:
$\sum_{k = 0}^n (-1)^k \binom{n}{k}_q q^{\binom{k + 1}{2} - n(y + k)} \frac{[y]_q}{[y + k]_q} =
\binom{y + n}{n}_q^{-1}$. -/
theorem sum_neg_one_pow_qBinom_div_qInt {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ)
    {y : ℕ} (hy : 0 < y) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * QAnalogue.qBinom q n k *
          q ^ (((k + 1).choose 2 : ℤ) - (n : ℤ) * ((y : ℤ) + k)) *
          (QAnalogue.qInt q y / QAnalogue.qInt q (y + k))) =
      (QAnalogue.qBinom q (y + n) n)⁻¹ := by
  have hyr : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have h := sum_neg_one_pow_qBinom_div_qReal hq0 hq1 n hyr
  rw [← Nat.cast_add, qBinomReal_natCast hq0 hq1 (Nat.le_add_left n y)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← qReal_natCast hq1 y, ← qReal_natCast hq1 (y + k), Nat.cast_add, ← Real.rpow_intCast q]
  congr 2
  push_cast
  ring

/-- Base-inverted alternating reciprocal $q$-binomial identity for natural $y > 0$:
$\sum_{k = 0}^n (-1)^k \binom{n}{k}_q q^{\binom{k + 1}{2} + n y} \frac{[y]_q}{[y + k]_q} =
\binom{y + n}{n}_{q^{-1}}^{-1}$. -/
theorem sum_neg_one_pow_qBinom_div_qInt_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ)
    {y : ℕ} (hy : 0 < y) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * QAnalogue.qBinom q n k *
          q ^ (((k + 1).choose 2 : ℤ) + (n : ℤ) * y) *
          (QAnalogue.qInt q y / QAnalogue.qInt q (y + k))) =
      (QAnalogue.qBinom q⁻¹ (y + n) n)⁻¹ := by
  have hyr : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have h := sum_neg_one_pow_qBinom_div_qReal_inv hq0 hq1 n hyr
  rw [← Nat.cast_add,
    qBinomReal_natCast (inv_pos.mpr hq0) (inv_ne_one.mpr hq1) (Nat.le_add_left n y)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← qReal_natCast hq1 y, ← qReal_natCast hq1 (y + k), Nat.cast_add, ← Real.rpow_intCast q]
  congr 2
  push_cast
  ring

end AlternatingReciprocal

/-! ### Finite $q$-binomial product expansions -/

section FiniteQBinomExpansions

/-- Finite $q$-binomial product expansion in any commutative ring `R`:
$\prod_{i = 0}^{n - 1} (1 + t q^i) = \sum_{k = 0}^n q^{\binom{k}{2}} \binom{n}{k}_q t^k$. -/
theorem prod_one_add_mul_pow {R : Type*} [CommRing R] (q t : R) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 + t * q ^ i)) =
      ∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * QAnalogue.qBinom q n k * t ^ k := by
  have h := qPochhammer_eq_sum_qBinom (-t) q n
  rw [TauCeti.qPochhammer_def] at h
  have hl : (∏ k ∈ Finset.range n, (1 - -t * q ^ k)) = ∏ i ∈ Finset.range n, (1 + t * q ^ i) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hl] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    (-1 : R) ^ k * q ^ k.choose 2 * QAnalogue.qBinom q n k * (-t) ^ k
      = (-1 : R) ^ k * (-1 : R) ^ k * q ^ k.choose 2 * QAnalogue.qBinom q n k * t ^ k := by
        rw [neg_eq_neg_one_mul t, mul_pow]; ring
    _ = ((-1 : R) * (-1 : R)) ^ k * q ^ k.choose 2 * QAnalogue.qBinom q n k * t ^ k := by
        rw [← mul_pow]
    _ = q ^ k.choose 2 * QAnalogue.qBinom q n k * t ^ k := by simp

/-- 1-based finite $q$-binomial product expansion in any commutative ring `R`:
$\prod_{i = 1}^n (1 + t q^{i - 1}) = \sum_{k = 0}^n q^{\binom{k}{2}} \binom{n}{k}_q t^k$. -/
theorem prod_Icc_one_add_mul_pow {R : Type*} [CommRing R] (q t : R) (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (1 + t * q ^ (i - 1))) =
      ∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * QAnalogue.qBinom q n k * t ^ k := by
  rw [← prod_one_add_mul_pow q t n]
  refine Finset.prod_nbij (· - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun a ha b hb h ↦ by
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; dsimp at h; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_coe.mpr
      (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩),
      Nat.add_sub_cancel j 1⟩)
    (fun _ _ ↦ rfl)

/-- Base-inverted finite $q$-binomial product expansion in terms of $\binom{n}{k}_{q^{-1}}$ over
any field `K`:
$\prod_{i = 0}^{n - 1} (1 - t q^{-i}) =
\sum_{k = 0}^n (-1)^k q^{-\binom{k}{2}} \binom{n}{k}_{q^{-1}} t^k$. -/
theorem prod_one_sub_mul_inv_pow_qInv {K : Type*} [Field K] (q t : K) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 - t * (q ^ i)⁻¹)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (q ^ (k.choose 2))⁻¹ * QAnalogue.qBinom q⁻¹ n k * t ^ k := by
  have h := qPochhammer_eq_sum_qBinom t q⁻¹ n
  rw [TauCeti.qPochhammer_def] at h
  have hl : (∏ i ∈ Finset.range n, (1 - t * (q ^ i)⁻¹)) =
      ∏ k ∈ Finset.range n, (1 - t * (q⁻¹) ^ k) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [inv_pow]
  rw [hl, h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inv_pow]

/-- Base-inverted finite $q$-binomial product expansion in terms of $\binom{n}{k}_q$ over any
field `K` with $q \ne 0$:
$\prod_{i = 0}^{n - 1} (1 - t q^{-i}) =
\sum_{k = 0}^n (-1)^k q^{-\binom{k}{2} - k(n - k)} \binom{n}{k}_q t^k$. -/
theorem prod_one_sub_mul_inv_pow {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (t : K) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 - t * (q ^ i)⁻¹)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (q ^ (k.choose 2 + k * (n - k)))⁻¹ * QAnalogue.qBinom q n k * t ^ k := by
  rw [prod_one_sub_mul_inv_pow_qInv q t n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [qBinom_inv hq hkn, pow_add, mul_inv]
  ring

/-- 1-based base-inverted finite $q$-binomial product expansion over any field `K` with $q \ne 0$:
$\prod_{i = 1}^n (1 - t q^{-(i - 1)}) =
\sum_{k = 0}^n (-1)^k q^{-\binom{k}{2} - k(n - k)} \binom{n}{k}_q t^k$. -/
theorem prod_Icc_one_sub_mul_inv_pow {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (t : K) (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (1 - t * (q ^ (i - 1))⁻¹)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (q ^ (k.choose 2 + k * (n - k)))⁻¹ * QAnalogue.qBinom q n k * t ^ k := by
  rw [← prod_one_sub_mul_inv_pow hq t n]
  refine Finset.prod_nbij (· - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun a ha b hb h ↦ by
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; dsimp at h; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_coe.mpr
      (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩),
      Nat.add_sub_cancel j 1⟩)
    (fun _ _ ↦ rfl)

end FiniteQBinomExpansions

end Papers.arxiv_2311_12634
