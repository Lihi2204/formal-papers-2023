module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly J. Harry, "Computing the
   $q$-Multiplicity of the Positive Roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$ and Products of
   Fibonacci Numbers", arXiv:2312.09986 (v2), https://arxiv.org/abs/2312.09986v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09986.QKostantWeylAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The $q$-Multiplicity of Positive Roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$

This module proves the main theorem of Harry (`arXiv:2312.09986v2`, Section 4): for any positive
root `\mu = \alpha_i + \dots + \alpha_j` (`1 \le i \le j \le r`) of
`\mathfrak{sl}_{r+1}(\mathbb{C})`, the $q$-multiplicity of `\mu` in the adjoint representation
(highest weight `\tilde{\alpha}`) is `m_q(\tilde{\alpha}, \mu) = q^{r - h(\mu)}`, where
`h(\mu) = j - i + 1`, and its specialization at `q = 1` recovers `m(\tilde{\alpha}, \mu) = 1`.
It also provides counterexamples to the unshifted formulas and `j = r - 1` / `i = 2` empty
boundaries in Lemma 3.1 and Lemma 3.2 of the source paper using `containsSimpleReflTypeA`.

## Main results

* `Papers.arxiv_2312_09986.qWeightMultiplicity_typeAHighestRoot_typeAPosRoot` (Theorem 4.1):
  `m_q(\tilde{\alpha}, \mu) = q^{r - h(\mu)}` for `\mu = \alpha_i + \dots + \alpha_j`.
* `Papers.arxiv_2312_09986.weightMultiplicity_typeAHighestRoot_typeAPosRoot`:
  `m(\tilde{\alpha}, \mu) = 1` at `q = 1`.
* `Papers.arxiv_2312_09986.erratum_lemma_3_1_counterexample`,
  `Papers.arxiv_2312_09986.erratum_lemma_3_1_boundary_counterexample_right`, and
  `Papers.arxiv_2312_09986.erratum_lemma_3_1_boundary_counterexample_left`: counterexamples
  at `r = 4, j = 1, k = 1` (off-by-one shift) and at `r = 2` (`j = r - 1` and `i = 2` empty-subset
  boundaries) for Lemma 3.1.
* `Papers.arxiv_2312_09986.erratum_lemma_3_2_counterexample`,
  `Papers.arxiv_2312_09986.erratum_lemma_3_2_boundary_counterexample_right`, and
  `Papers.arxiv_2312_09986.erratum_lemma_3_2_boundary_counterexample_left`: counterexamples
  at `r = 3, j = 1` (off-by-one shift) and at `r = 2` (`j = r - 1` and `i = 2` empty-subset
  boundaries where no maximum exists) for Lemma 3.2.

## Source correspondence

* `ArticleForTypeA_Edit_.tex` Section 4 Theorem 4.1, and Section 3
  Lemma 3.1 and Lemma 3.2, `arXiv:2312.09986v2`.
-/

@[expose] public section

namespace Papers.arxiv_2312_09986

open TauCeti TauCeti.DynkinType

section TypeAMainTheorem

variable (r : ℕ) (hr : 1 ≤ r)

/-- Reindexing the $q$-multiplicity sum over
`nonconsecutiveIcc 2 (i - 1) ×ˢ nonconsecutiveIcc (j + 1) (r - 1)`. -/
private theorem qWeightMultiplicity_typeAHighestRoot_typeAPosRoot_eq_sum_prod
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    qWeightMultiplicity (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj) =
      ∑ p ∈ nonconsecutiveIcc 2 (i - 1) ×ˢ nonconsecutiveIcc (j + 1) (r - 1),
        ((-1 : ℤ) ^ (p.1 ∪ p.2).card : Polynomial ℤ) *
          qKostantPartition (typeARootSystem r hr) (typeABase r hr)
            (weylProdOfSubset r hr (p.1 ∪ p.2) •
                (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
              weylVector (typeARootSystem r hr) (typeABase r hr) -
              typeAPosRoot r hr i j hi hij hj) := by
  rw [qWeightMultiplicity_eq_sum_weylAlternationSet]
  refine (Finset.sum_bij' (M := Polynomial ℤ)
    (fun p _ ↦ weylProdOfSubset r hr (p.1 ∪ p.2))
    (fun w hw ↦
      let S := (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp hw |>.choose
      (S ∩ Finset.Icc 2 (i - 1), S ∩ Finset.Icc (j + 1) (r - 1)))
    ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_product, mem_nonconsecutiveIcc_iff, mem_nonconsecutiveIcc_iff] at hp
    rw [mem_weylAlternationSet_iff_exists_nonconsecutive]
    refine ⟨p.1 ∪ p.2, Finset.union_subset_union hp.1.1 hp.2.1, ?_, rfl⟩
    rw [isNonconsecutive_iff_forall_ne]
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
      rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact (isNonconsecutive_iff_forall_ne _).mp hp.1.2 a ha1 b hb1 hab
    · have := Finset.mem_Icc.mp (hp.1.1 ha1); have := Finset.mem_Icc.mp (hp.2.1 hb2); omega
    · have := Finset.mem_Icc.mp (hp.2.1 ha2); have := Finset.mem_Icc.mp (hp.1.1 hb1); omega
    · exact (isNonconsecutive_iff_forall_ne _).mp hp.2.2 a ha2 b hb2 hab
  · intro w hw
    dsimp only
    have hspec :=
      (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp hw |>.choose_spec
    rw [Finset.mem_product, mem_nonconsecutiveIcc_iff, mem_nonconsecutiveIcc_iff]
    exact ⟨⟨Finset.inter_subset_right, hspec.2.1.subset Finset.inter_subset_left⟩,
      ⟨Finset.inter_subset_right, hspec.2.1.subset Finset.inter_subset_left⟩⟩
  · intro p hp
    dsimp only
    rw [Finset.mem_product, mem_nonconsecutiveIcc_iff, mem_nonconsecutiveIcc_iff] at hp
    have hmem : weylProdOfSubset r hr (p.1 ∪ p.2) ∈
        weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
          (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj) := by
      rw [mem_weylAlternationSet_iff_exists_nonconsecutive]
      refine ⟨p.1 ∪ p.2, Finset.union_subset_union hp.1.1 hp.2.1, ?_, rfl⟩
      rw [isNonconsecutive_iff_forall_ne]
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
        rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact (isNonconsecutive_iff_forall_ne _).mp hp.1.2 a ha1 b hb1 hab
      · have := Finset.mem_Icc.mp (hp.1.1 ha1); have := Finset.mem_Icc.mp (hp.2.1 hb2); omega
      · have := Finset.mem_Icc.mp (hp.2.1 ha2); have := Finset.mem_Icc.mp (hp.1.1 hb1); omega
      · exact (isNonconsecutive_iff_forall_ne _).mp hp.2.2 a ha2 b hb2 hab
    have hspec :=
      (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj
        (weylProdOfSubset r hr (p.1 ∪ p.2))).mp hmem |>.choose_spec
    set S := ((mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj
      (weylProdOfSubset r hr (p.1 ∪ p.2))).mp hmem).choose
    have hS_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      rcases Finset.mem_union.mp (hspec.1 hx) with h | h <;>
        have := Finset.mem_Icc.mp h <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hp_1r : p.1 ∪ p.2 ⊆ Finset.Icc 1 r := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h | h
      · have := Finset.mem_Icc.mp (hp.1.1 h); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Icc.mp (hp.2.1 h); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hp_nc : IsNonconsecutive (p.1 ∪ p.2) := by
      rw [isNonconsecutive_iff_forall_ne]
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
        rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact (isNonconsecutive_iff_forall_ne _).mp hp.1.2 a ha1 b hb1 hab
      · have := Finset.mem_Icc.mp (hp.1.1 ha1); have := Finset.mem_Icc.mp (hp.2.1 hb2); omega
      · have := Finset.mem_Icc.mp (hp.2.1 ha2); have := Finset.mem_Icc.mp (hp.1.1 hb1); omega
      · exact (isNonconsecutive_iff_forall_ne _).mp hp.2.2 a ha2 b hb2 hab
    have hSeq : S = p.1 ∪ p.2 :=
      weylProdOfSubset_injOn r hr ⟨hS_1r, hspec.2.1⟩ ⟨hp_1r, hp_nc⟩ hspec.2.2.symm
    rw [hSeq]
    refine Prod.ext (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hx_icc⟩
        · exact hx1
        · have := Finset.mem_Icc.mp (hp.2.1 hx2); have := Finset.mem_Icc.mp hx_icc; omega
      · intro hx1; exact ⟨Or.inl hx1, hp.1.1 hx1⟩
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hx_icc⟩
        · have := Finset.mem_Icc.mp (hp.1.1 hx1); have := Finset.mem_Icc.mp hx_icc; omega
        · exact hx2
      · intro hx2; exact ⟨Or.inr hx2, hp.2.1 hx2⟩
  · intro w hw
    dsimp only
    have hspec :=
      (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp hw |>.choose_spec
    set S := (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp hw |>.choose
    have hunion : (S ∩ Finset.Icc 2 (i - 1)) ∪ (S ∩ Finset.Icc (j + 1) (r - 1)) = S := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hspec.1]
    rw [hunion, ← hspec.2.2]
  · intro p hp
    rw [Finset.mem_product, mem_nonconsecutiveIcc_iff, mem_nonconsecutiveIcc_iff] at hp
    have hp_1r : p.1 ∪ p.2 ⊆ Finset.Icc 1 r := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h | h
      · have := Finset.mem_Icc.mp (hp.1.1 h); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Icc.mp (hp.2.1 h); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [weylSign_weylProdOfSubset r hr hp_1r, TauCeti.dotAction_def]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, zsmul_eq_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one]

/-- Right-factor alternating polynomial sum
(`\eqref{expression for N_{j+1}}` + `\eqref{Expression for Y_{j+1}}`):
for `1 \le j \le r - 1`, summing
`(-1)^{|S|} \wp_q(w_S(\tilde{\alpha} + \rho) - \rho - (\alpha_1 + \dots + \alpha_j))`
over `S \in \text{nonconsecutiveIcc}(j + 1, r - 1)` yields `q^{r - j}`. -/
private theorem sum_nonconsecutiveIcc_right {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r - 1) :
    (∑ S ∈ nonconsecutiveIcc (j + 1) (r - 1),
      ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
        (if j + 1 ∈ S then
          Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (r - j - 2 * S.card)
        else
          Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (r - j - 2 * S.card - 1))) =
      Polynomial.X ^ (r - j) := by
  by_cases hjr_eq : j = r - 1
  · have hsing : nonconsecutiveIcc (j + 1) (r - 1) = {∅} := by
      ext S
      simp only [mem_nonconsecutiveIcc_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, _⟩
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have := Finset.mem_Icc.mp (hsub hx); omega
      · rintro rfl; exact ⟨Finset.empty_subset _, isNonconsecutive_empty⟩
    rw [hsing, Finset.sum_singleton]
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty,
      ↓reduceIte, zero_add, pow_one]
    have hexp1 : r - j - 0 - 1 = 0 := by omega
    have hexp2 : r - j = 1 := by omega
    rw [hexp1, hexp2, pow_zero, mul_one, pow_one]
  · have hj2 : j ≤ r - 2 := by omega
    let U := nonconsecutiveIcc (j + 1) (r - 1)
    have hsplit := Finset.sum_filter_add_sum_filter_not U (fun S ↦ j + 1 ∈ S)
      (fun S ↦ ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
        (if j + 1 ∈ S then
          Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (r - j - 2 * S.card)
        else
          Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (r - j - 2 * S.card - 1)))
    rw [← hsplit]
    have hN_card : ∀ S ∈ U.filter (fun S ↦ j + 1 ∉ S), S.card < (r - j - 1) / 2 + 1 := by
      intro S hS
      rw [Finset.mem_filter, mem_nonconsecutiveIcc_iff] at hS
      have hne :
          ((nonconsecutiveIccOfCard (j + 1) (r - 1) S.card).filter fun T ↦ j + 1 ∉ T).card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨S, Finset.mem_filter.mpr
          ⟨mem_nonconsecutiveIccOfCard_iff.mpr ⟨hS.1.1, hS.1.2, rfl⟩, hS.2⟩⟩
      rw [card_nonconsecutiveIccOfCard_not_mem_left (by omega : 1 ≤ j + 1)
        (by omega : j + 1 ≤ r - 1)] at hne
      have hle : S.card ≤ (r - 1) - (j + 1) + 1 - S.card := by
        by_contra hlt; exact hne (Nat.choose_eq_zero_of_lt (by omega))
      omega
    have hN_sum : (∑ S ∈ U.filter (fun S ↦ j + 1 ∉ S),
          ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
            (if j + 1 ∈ S then
              Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (r - j - 2 * S.card)
            else
              Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (r - j - 2 * S.card - 1))) =
        ∑ t ∈ Finset.Icc 1 (r - j), Polynomial.X ^ t := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (fun S hS ↦
        Finset.mem_range.mpr (hN_card S hS))]
      have hterm : ∀ k ∈ Finset.range ((r - j - 1) / 2 + 1),
          (∑ S ∈ (U.filter (fun S ↦ j + 1 ∉ S)).filter (fun S ↦ S.card = k),
            ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
              (if j + 1 ∈ S then
                Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (r - j - 2 * S.card)
              else
                Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (r - j - 2 * S.card - 1))) =
          ((-1 : ℤ) ^ k : Polynomial ℤ) * (Nat.choose (r - j - 1 - k) k : Polynomial ℤ) *
            Polynomial.X ^ (k + 1) * (1 + Polynomial.X) ^ (r - j - 1 - 2 * k) := by
        intro k _
        have hcongr : (∑ S ∈ (U.filter (fun S ↦ j + 1 ∉ S)).filter (fun S ↦ S.card = k),
              ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
                (if j + 1 ∈ S then
                  Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (r - j - 2 * S.card)
                else
                  Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (r - j - 2 * S.card - 1))) =
            ∑ _ ∈ (nonconsecutiveIccOfCard (j + 1) (r - 1) k).filter (fun S ↦ j + 1 ∉ S),
              ((-1 : ℤ) ^ k : Polynomial ℤ) * Polynomial.X ^ (k + 1) *
                (1 + Polynomial.X) ^ (r - j - 1 - 2 * k) := by
          refine Finset.sum_congr (Finset.ext fun S ↦ ?_) fun S hS ↦ ?_
          · simp only [U, Finset.mem_filter, mem_nonconsecutiveIcc_iff,
              mem_nonconsecutiveIccOfCard_iff]
            tauto
          · simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff] at hS
            have hexp : r - j - 2 * k - 1 = r - j - 1 - 2 * k := by omega
            simp only [hS.2, ↓reduceIte, hS.1.2.2, hexp]
            ring
        rw [hcongr, Finset.sum_const,
          card_nonconsecutiveIccOfCard_not_mem_left (by omega : 1 ≤ j + 1)
            (by omega : j + 1 ≤ r - 1),
          nsmul_eq_mul]
        have hr_ge : j + 2 ≤ r := by omega
        have hsub : (r - 1) + 1 - (j + 1) - k = r - j - 1 - k := by omega
        rw [hsub]
        ring
      rw [Finset.sum_congr rfl hterm]
      exact alt_choose_q_pow_sum_eq_geom_sum (by omega : 1 ≤ r - j)
    have hY_sum : (∑ S ∈ U.filter (fun S ↦ j + 1 ∈ S),
          ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
            (if j + 1 ∈ S then
              Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (r - j - 2 * S.card)
            else
              Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (r - j - 2 * S.card - 1))) =
        -(∑ t ∈ Finset.Icc 1 (r - j - 1), Polynomial.X ^ t) := by
      have hY_card : ∀ S ∈ U.filter (fun S ↦ j + 1 ∈ S),
          S.card - 1 ∈ Finset.range ((r - j - 2) / 2 + 1) := by
        intro S hS
        rw [Finset.mem_filter, mem_nonconsecutiveIcc_iff] at hS
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j + 1, hS.2⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
        have hne :
            ((nonconsecutiveIccOfCard (j + 1) (r - 1) (k + 1)).filter fun T ↦ j + 1 ∈ T).card ≠
              0 :=
          Finset.card_ne_zero.mpr ⟨S, Finset.mem_filter.mpr
            ⟨mem_nonconsecutiveIccOfCard_iff.mpr ⟨hS.1.1, hS.1.2, hk⟩, hS.2⟩⟩
        rw [card_nonconsecutiveIccOfCard_mem_left (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ r - 1)]
          at hne
        have hle : k ≤ (r - 1) - (j + 1) - k := by
          by_contra hlt; exact hne (Nat.choose_eq_zero_of_lt (by omega))
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset ℕ ↦ S.card - 1) hY_card]
      have hterm : ∀ k ∈ Finset.range ((r - j - 2) / 2 + 1),
          (∑ S ∈ (U.filter (fun S ↦ j + 1 ∈ S)).filter (fun S ↦ S.card - 1 = k),
            ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
              (if j + 1 ∈ S then
                Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (r - j - 2 * S.card)
              else
                Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (r - j - 2 * S.card - 1))) =
          - (((-1 : ℤ) ^ k : Polynomial ℤ) * (Nat.choose (r - j - 2 - k) k : Polynomial ℤ) *
              Polynomial.X ^ (k + 1) * (1 + Polynomial.X) ^ (r - j - 2 - 2 * k)) := by
        intro k _
        have hcongr : (∑ S ∈ (U.filter (fun S ↦ j + 1 ∈ S)).filter (fun S ↦ S.card - 1 = k),
              ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
                (if j + 1 ∈ S then
                  Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (r - j - 2 * S.card)
                else
                  Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (r - j - 2 * S.card - 1))) =
            ∑ _ ∈ (nonconsecutiveIccOfCard (j + 1) (r - 1) (k + 1)).filter (fun S ↦ j + 1 ∈ S),
              - (((-1 : ℤ) ^ k : Polynomial ℤ) * Polynomial.X ^ (k + 1) *
                (1 + Polynomial.X) ^ (r - j - 2 - 2 * k)) := by
          refine Finset.sum_congr (Finset.ext fun S ↦ ?_) fun S hS ↦ ?_
          · simp only [U, Finset.mem_filter, mem_nonconsecutiveIcc_iff,
              mem_nonconsecutiveIccOfCard_iff]
            constructor
            · rintro ⟨⟨⟨hsub, hnc⟩, hmem⟩, hcard⟩
              have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j + 1, hmem⟩
              exact ⟨⟨hsub, hnc, by omega⟩, hmem⟩
            · rintro ⟨⟨hsub, hnc, hcard⟩, hmem⟩
              exact ⟨⟨⟨hsub, hnc⟩, hmem⟩, by omega⟩
          · simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff] at hS
            have hexp : r - j - 2 * (k + 1) = r - j - 2 - 2 * k := by omega
            simp only [hS.2, ↓reduceIte, hS.1.2.2, hexp]
            rw [pow_succ ((-1 : ℤ) : Polynomial ℤ) k]
            ring
        rw [hcongr, Finset.sum_const,
          card_nonconsecutiveIccOfCard_mem_left (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ r - 1),
          nsmul_eq_mul]
        have hsub : (r - 1) - (j + 1) - k = r - j - 2 - k := by omega
        rw [hsub]
        ring
      have hgeom := alt_choose_q_pow_sum_eq_geom_sum (by omega : 1 ≤ r - j - 1)
      have hsub2 : r - j - 1 - 1 = r - j - 2 := by omega
      rw [hsub2] at hgeom
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, hgeom]
    rw [hY_sum, hN_sum]
    have hIcc : Finset.Icc 1 (r - j) = insert (r - j) (Finset.Icc 1 (r - j - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r - j ∉ Finset.Icc 1 (r - j - 1) := fun h ↦ by
      have := (Finset.mem_Icc.mp h).2; omega
    rw [hIcc, Finset.sum_insert hnot]
    ring

/-- Left-factor alternating polynomial sum
(`\eqref{expression for N_{i-1}}` + `\eqref{Expression for Y_{i-1}}`):
for `2 \le i \le r`, summing
`(-1)^{|S|} \wp_q(w_S(\tilde{\alpha} + \rho) - \rho - (\alpha_i + \dots + \alpha_r))`
over `S \in \text{nonconsecutiveIcc}(2, i - 1)` yields `q^{i - 1}`. -/
private theorem sum_nonconsecutiveIcc_left {i : ℕ} (hi2 : 2 ≤ i) :
    (∑ S ∈ nonconsecutiveIcc 2 (i - 1),
      ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
        (if i - 1 ∈ S then
          Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S.card)
        else
          Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S.card - 2))) =
      Polynomial.X ^ (i - 1) := by
  by_cases hi2_eq : i = 2
  · have hsing : nonconsecutiveIcc 2 (i - 1) = {∅} := by
      ext S
      simp only [mem_nonconsecutiveIcc_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, _⟩
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have := Finset.mem_Icc.mp (hsub hx); omega
      · rintro rfl; exact ⟨Finset.empty_subset _, isNonconsecutive_empty⟩
    rw [hsing, Finset.sum_singleton]
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty,
      ↓reduceIte, zero_add, pow_one]
    have hexp1 : i - 0 - 2 = 0 := by omega
    have hexp2 : i - 1 = 1 := by omega
    rw [hexp1, hexp2, pow_zero, mul_one, pow_one]
  · have hi3 : 3 ≤ i := by omega
    let U := nonconsecutiveIcc 2 (i - 1)
    have hsplit := Finset.sum_filter_add_sum_filter_not U (fun S ↦ i - 1 ∈ S)
      (fun S ↦ ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
        (if i - 1 ∈ S then
          Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S.card)
        else
          Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S.card - 2)))
    rw [← hsplit]
    have hN_card : ∀ S ∈ U.filter (fun S ↦ i - 1 ∉ S), S.card < (i - 2) / 2 + 1 := by
      intro S hS
      rw [Finset.mem_filter, mem_nonconsecutiveIcc_iff] at hS
      have hne : ((nonconsecutiveIccOfCard 2 (i - 1) S.card).filter fun T ↦ i - 1 ∉ T).card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨S, Finset.mem_filter.mpr
          ⟨mem_nonconsecutiveIccOfCard_iff.mpr ⟨hS.1.1, hS.1.2, rfl⟩, hS.2⟩⟩
      rw [card_nonconsecutiveIccOfCard_not_mem_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i - 1)]
        at hne
      have hle : S.card ≤ (i - 1) - 2 + 1 - S.card := by
        by_contra hlt; exact hne (Nat.choose_eq_zero_of_lt (by omega))
      omega
    have hN_sum : (∑ S ∈ U.filter (fun S ↦ i - 1 ∉ S),
          ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
            (if i - 1 ∈ S then
              Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S.card)
            else
              Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S.card - 2))) =
        ∑ t ∈ Finset.Icc 1 (i - 1), Polynomial.X ^ t := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (fun S hS ↦
        Finset.mem_range.mpr (hN_card S hS))]
      have hterm : ∀ k ∈ Finset.range ((i - 2) / 2 + 1),
          (∑ S ∈ (U.filter (fun S ↦ i - 1 ∉ S)).filter (fun S ↦ S.card = k),
            ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
              (if i - 1 ∈ S then
                Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S.card)
              else
                Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S.card - 2))) =
          ((-1 : ℤ) ^ k : Polynomial ℤ) * (Nat.choose (i - 2 - k) k : Polynomial ℤ) *
            Polynomial.X ^ (k + 1) * (1 + Polynomial.X) ^ (i - 2 - 2 * k) := by
        intro k _
        have hcongr : (∑ S ∈ (U.filter (fun S ↦ i - 1 ∉ S)).filter (fun S ↦ S.card = k),
              ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
                (if i - 1 ∈ S then
                  Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S.card)
                else
                  Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S.card - 2))) =
            ∑ _ ∈ (nonconsecutiveIccOfCard 2 (i - 1) k).filter (fun S ↦ i - 1 ∉ S),
              ((-1 : ℤ) ^ k : Polynomial ℤ) * Polynomial.X ^ (k + 1) *
                (1 + Polynomial.X) ^ (i - 2 - 2 * k) := by
          refine Finset.sum_congr (Finset.ext fun S ↦ ?_) fun S hS ↦ ?_
          · simp only [U, Finset.mem_filter, mem_nonconsecutiveIcc_iff,
              mem_nonconsecutiveIccOfCard_iff]
            tauto
          · simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff] at hS
            have hexp : i - 2 * k - 2 = i - 2 - 2 * k := by omega
            simp only [hS.2, ↓reduceIte, hS.1.2.2, hexp]
            ring
        rw [hcongr, Finset.sum_const,
          card_nonconsecutiveIccOfCard_not_mem_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i - 1),
          nsmul_eq_mul]
        have hsub : (i - 1) + 1 - 2 - k = i - 2 - k := by
          have : 3 ≤ i := hi3
          omega
        rw [hsub]
        ring
      rw [Finset.sum_congr rfl hterm]
      exact alt_choose_q_pow_sum_eq_geom_sum (by omega : 1 ≤ i - 1)
    have hY_sum : (∑ S ∈ U.filter (fun S ↦ i - 1 ∈ S),
          ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
            (if i - 1 ∈ S then
              Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S.card)
            else
              Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S.card - 2))) =
        -(∑ t ∈ Finset.Icc 1 (i - 2), Polynomial.X ^ t) := by
      have hY_card : ∀ S ∈ U.filter (fun S ↦ i - 1 ∈ S),
          S.card - 1 ∈ Finset.range ((i - 3) / 2 + 1) := by
        intro S hS
        rw [Finset.mem_filter, mem_nonconsecutiveIcc_iff] at hS
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i - 1, hS.2⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
        have hne :
            ((nonconsecutiveIccOfCard 2 (i - 1) (k + 1)).filter fun T ↦ i - 1 ∈ T).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨S, Finset.mem_filter.mpr
            ⟨mem_nonconsecutiveIccOfCard_iff.mpr ⟨hS.1.1, hS.1.2, hk⟩, hS.2⟩⟩
        rw [card_nonconsecutiveIccOfCard_mem_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i - 1)] at hne
        have hle : k ≤ (i - 1) - 2 - k := by
          by_contra hlt; exact hne (Nat.choose_eq_zero_of_lt (by omega))
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset ℕ ↦ S.card - 1) hY_card]
      have hterm : ∀ k ∈ Finset.range ((i - 3) / 2 + 1),
          (∑ S ∈ (U.filter (fun S ↦ i - 1 ∈ S)).filter (fun S ↦ S.card - 1 = k),
            ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
              (if i - 1 ∈ S then
                Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S.card)
              else
                Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S.card - 2))) =
          - (((-1 : ℤ) ^ k : Polynomial ℤ) * (Nat.choose (i - 3 - k) k : Polynomial ℤ) *
              Polynomial.X ^ (k + 1) * (1 + Polynomial.X) ^ (i - 3 - 2 * k)) := by
        intro k _
        have hcongr : (∑ S ∈ (U.filter (fun S ↦ i - 1 ∈ S)).filter (fun S ↦ S.card - 1 = k),
              ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
                (if i - 1 ∈ S then
                  Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S.card)
                else
                  Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S.card - 2))) =
            ∑ _ ∈ (nonconsecutiveIccOfCard 2 (i - 1) (k + 1)).filter (fun S ↦ i - 1 ∈ S),
              - (((-1 : ℤ) ^ k : Polynomial ℤ) * Polynomial.X ^ (k + 1) *
                (1 + Polynomial.X) ^ (i - 3 - 2 * k)) := by
          refine Finset.sum_congr (Finset.ext fun S ↦ ?_) fun S hS ↦ ?_
          · simp only [U, Finset.mem_filter, mem_nonconsecutiveIcc_iff,
              mem_nonconsecutiveIccOfCard_iff]
            constructor
            · rintro ⟨⟨⟨hsub, hnc⟩, hmem⟩, hcard⟩
              have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i - 1, hmem⟩
              exact ⟨⟨hsub, hnc, by omega⟩, hmem⟩
            · rintro ⟨⟨hsub, hnc, hcard⟩, hmem⟩
              exact ⟨⟨⟨hsub, hnc⟩, hmem⟩, by omega⟩
          · simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff] at hS
            have hexp : i - 1 - 2 * (k + 1) = i - 3 - 2 * k := by omega
            simp only [hS.2, ↓reduceIte, hS.1.2.2, hexp]
            rw [pow_succ ((-1 : ℤ) : Polynomial ℤ) k]
            ring
        rw [hcongr, Finset.sum_const,
          card_nonconsecutiveIccOfCard_mem_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i - 1),
          nsmul_eq_mul]
        have hsub : (i - 1) - 2 - k = i - 3 - k := by omega
        rw [hsub]
        ring
      have hgeom := alt_choose_q_pow_sum_eq_geom_sum (by omega : 1 ≤ i - 2)
      have hsub2 : i - 2 - 1 = i - 3 := by omega
      rw [hsub2] at hgeom
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, hgeom]
    rw [hY_sum, hN_sum]
    have hIcc : Finset.Icc 1 (i - 1) = insert (i - 1) (Finset.Icc 1 (i - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : i - 1 ∉ Finset.Icc 1 (i - 2) := fun h ↦ by
      have := (Finset.mem_Icc.mp h).2; omega
    rw [hIcc, Finset.sum_insert hnot]
    ring

/-- **Theorem 4.1**:
Fix `1 \le i \le j \le r` and let `\mu = \alpha_i + \alpha_{i+1} + \dots + \alpha_j \in \Phi^+`
be a positive root of `\mathfrak{sl}_{r+1}(\mathbb{C})`. Then the $q$-multiplicity of `\mu` in
the adjoint representation (with highest weight `\tilde{\alpha}`) is
`m_q(\tilde{\alpha}, \mu) = q^{r - h(\mu)}`, where `h(\mu) = j - i + 1`. -/
theorem qWeightMultiplicity_typeAHighestRoot_typeAPosRoot
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    qWeightMultiplicity (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj) =
      Polynomial.X ^
        (r - rootConeHeight (typeARootSystem r hr) (typeABase r hr)
          (typeAPosRoot r hr i j hi hij hj)) := by
  rw [rootConeHeight_typeAPosRoot r hr hi hij hj]
  by_cases hi1 : i = 1
  · subst i
    by_cases hjr : j = r
    · -- Case 4: `\mu = \alpha_1 + \dots + \alpha_r = \tilde{\alpha}`
      subst j
      rw [qWeightMultiplicity_eq_sum_weylAlternationSet]
      have hsing : weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
          (typeAHighestRoot r hr) (typeAPosRoot r hr 1 r le_rfl hr le_rfl) = {1} := by
        ext w
        simp only [Finset.mem_singleton, mem_weylAlternationSet_iff_exists_nonconsecutive]
        constructor
        · rintro ⟨S, hsub, _, rfl⟩
          have hS : S = ∅ := by
            ext x; simp only [Finset.notMem_empty, iff_false]
            intro hx; rcases Finset.mem_union.mp (hsub hx) with h | h <;> simp at h
          rw [hS, weylProdOfSubset_empty]
        · rintro rfl
          exact ⟨∅, Finset.empty_subset _, isNonconsecutive_empty,
            (weylProdOfSubset_empty r hr).symm⟩
      rw [hsing, Finset.sum_singleton,
        map_one (weylSign (typeARootSystem r hr) (typeABase r hr)),
        Units.val_one, one_zsmul, typeAHighestRoot_eq_typeAPosRoot,
        TauCeti.dotAction_one, sub_self, qKostantPartition_zero]
      have hexp : r - (r - 1 + 1) = 0 := by omega
      rw [hexp, pow_zero]
    · -- Case 2: `\mu = \alpha_1 + \dots + \alpha_j` with `1 \le j \le r - 1`
      rw [qWeightMultiplicity_typeAHighestRoot_typeAPosRoot_eq_sum_prod]
      have hleft_sing : nonconsecutiveIcc 2 (1 - 1) = {∅} := by
        ext S
        simp only [mem_nonconsecutiveIcc_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, _⟩
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; have := Finset.mem_Icc.mp (hsub hx); omega
        · rintro rfl; exact ⟨Finset.empty_subset _, isNonconsecutive_empty⟩
      rw [hleft_sing, Finset.singleton_product, Finset.sum_map]
      simp only [Function.Embedding.sectR_apply]
      have hcongr : (∑ S ∈ nonconsecutiveIcc (j + 1) (r - 1),
            ((-1 : ℤ) ^ (∅ ∪ S).card : Polynomial ℤ) *
              qKostantPartition (typeARootSystem r hr) (typeABase r hr)
                (weylProdOfSubset r hr (∅ ∪ S) •
                    (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
                  weylVector (typeARootSystem r hr) (typeABase r hr) -
                  typeAPosRoot r hr 1 j le_rfl hij hj)) =
          ∑ S ∈ nonconsecutiveIcc (j + 1) (r - 1),
            ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
              (if j + 1 ∈ S then
                Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (r - j - 2 * S.card)
              else
                Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (r - j - 2 * S.card - 1)) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [mem_nonconsecutiveIcc_iff] at hS
        have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
          have := Finset.mem_Icc.mp (hS.1 hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hw : weylProdOfSubset r hr S ∈
            weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
              (typeAHighestRoot r hr) (typeAPosRoot r hr 1 j le_rfl hij hj) :=
          (mem_weylAlternationSet_iff_exists_nonconsecutive r hr le_rfl hij hj _).mpr
            ⟨S, Finset.Subset.trans hS.1 Finset.subset_union_right, hS.2, rfl⟩
        simp only [Finset.empty_union]
        rw [qKostantPartition_weylDotAction_right r hr hij (by omega : j ≤ r - 1)
            (weylProdOfSubset r hr S) hw,
          weylLengthTypeA_weylProdOfSubset r hr hsub_1r hS.2,
          rootConeHeight_typeAPosRoot r hr le_rfl hij hj]
        have hj_id : j - 1 + 1 = j := by omega
        have hcont : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (j + 1)
            (by omega) (by omega) ↔ j + 1 ∈ S :=
          containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hS.2 (by omega) (by omega)
        by_cases hj1S : j + 1 ∈ S
        · have hcont' : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (j + 1)
              (by omega) (by omega) := hcont.mpr hj1S
          simp only [hj1S, hcont', ↓reduceIte, hj_id]
        · have hcont' : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (j + 1)
              (by omega) (by omega) := fun h ↦ hj1S (hcont.mp h)
          simp only [hj1S, hcont', ↓reduceIte, hj_id]
      rw [hcongr, sum_nonconsecutiveIcc_right r (j := j) hij (by omega : j ≤ r - 1)]
      congr 1; omega
  · by_cases hjr : j = r
    · -- Case 3: `\mu = \alpha_i + \dots + \alpha_r` with `2 \le i \le r`
      subst j
      rw [qWeightMultiplicity_typeAHighestRoot_typeAPosRoot_eq_sum_prod]
      have hright_sing : nonconsecutiveIcc (r + 1) (r - 1) = {∅} := by
        ext S
        simp only [mem_nonconsecutiveIcc_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, _⟩
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; have := Finset.mem_Icc.mp (hsub hx); omega
        · rintro rfl; exact ⟨Finset.empty_subset _, isNonconsecutive_empty⟩
      rw [hright_sing, Finset.product_singleton, Finset.sum_map]
      simp only [Function.Embedding.sectL_apply]
      have hcongr : (∑ S ∈ nonconsecutiveIcc 2 (i - 1),
            ((-1 : ℤ) ^ (S ∪ ∅).card : Polynomial ℤ) *
              qKostantPartition (typeARootSystem r hr) (typeABase r hr)
                (weylProdOfSubset r hr (S ∪ ∅) •
                    (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
                  weylVector (typeARootSystem r hr) (typeABase r hr) -
                  typeAPosRoot r hr i r hi hij le_rfl)) =
          ∑ S ∈ nonconsecutiveIcc 2 (i - 1),
            ((-1 : ℤ) ^ S.card : Polynomial ℤ) *
              (if i - 1 ∈ S then
                Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S.card)
              else
                Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S.card - 2)) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [mem_nonconsecutiveIcc_iff] at hS
        have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
          have := Finset.mem_Icc.mp (hS.1 hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hw : weylProdOfSubset r hr S ∈
            weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
              (typeAHighestRoot r hr) (typeAPosRoot r hr i r hi hij le_rfl) :=
          (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij le_rfl _).mpr
            ⟨S, Finset.Subset.trans hS.1 Finset.subset_union_left, hS.2, rfl⟩
        simp only [Finset.union_empty]
        rw [qKostantPartition_weylDotAction_left r hr (by omega : 2 ≤ i) hij
            (weylProdOfSubset r hr S) hw,
          weylLengthTypeA_weylProdOfSubset r hr hsub_1r hS.2,
          rootConeHeight_typeAPosRoot r hr hi hij le_rfl]
        have hi_id1 : r - (r - i + 1) = i - 1 := by omega
        have hcont : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (i - 1)
            (by omega) (by omega) ↔ i - 1 ∈ S :=
          containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hS.2 (by omega) (by omega)
        by_cases hi1S : i - 1 ∈ S
        · have hcont' : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (i - 1)
              (by omega) (by omega) := hcont.mpr hi1S
          simp only [hi1S, hcont', ↓reduceIte, hi_id1]
        · have hi_id2 : i - 1 - 2 * S.card - 1 = i - 2 * S.card - 2 := by omega
          have hcont' : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (i - 1)
              (by omega) (by omega) := fun h ↦ hi1S (hcont.mp h)
          simp only [hi1S, hcont', ↓reduceIte, hi_id1, hi_id2]
      rw [hcongr, sum_nonconsecutiveIcc_left (i := i) (by omega : 2 ≤ i)]
      congr 1; omega
    · -- Case 1: `\mu = \alpha_i + \dots + \alpha_j` with `2 \le i \le j \le r - 1`
      rw [qWeightMultiplicity_typeAHighestRoot_typeAPosRoot_eq_sum_prod, Finset.sum_product]
      dsimp only
      have hfactor : ∀ S₁ ∈ nonconsecutiveIcc 2 (i - 1), ∀ S₂ ∈ nonconsecutiveIcc (j + 1) (r - 1),
          ((-1 : ℤ) ^ (S₁ ∪ S₂).card : Polynomial ℤ) *
            qKostantPartition (typeARootSystem r hr) (typeABase r hr)
              (weylProdOfSubset r hr (S₁ ∪ S₂) •
                  (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
                weylVector (typeARootSystem r hr) (typeABase r hr) -
                typeAPosRoot r hr i j hi hij hj) =
          (((-1 : ℤ) ^ S₁.card : Polynomial ℤ) *
            (if i - 1 ∈ S₁ then
              Polynomial.X ^ S₁.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S₁.card)
            else
              Polynomial.X ^ (S₁.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S₁.card - 2))) *
          (((-1 : ℤ) ^ S₂.card : Polynomial ℤ) *
            (if j + 1 ∈ S₂ then
              Polynomial.X ^ S₂.card * (1 + Polynomial.X) ^ (r - j - 2 * S₂.card)
            else
              Polynomial.X ^ (S₂.card + 1) * (1 + Polynomial.X) ^ (r - j - 2 * S₂.card - 1))) := by
        intro S₁ hS₁ S₂ hS₂
        rw [mem_nonconsecutiveIcc_iff] at hS₁ hS₂
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          have := Finset.mem_Icc.mp (hS₁.1 hx1); have := Finset.mem_Icc.mp (hS₂.1 hx2); omega
        have hsub : S₁ ∪ S₂ ⊆ Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1) :=
          Finset.union_subset_union hS₁.1 hS₂.1
        have hsub_1r : S₁ ∪ S₂ ⊆ Finset.Icc 1 r := fun x hx ↦ by
          rcases Finset.mem_union.mp (hsub hx) with h | h <;>
            have := Finset.mem_Icc.mp h <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hnc : IsNonconsecutive (S₁ ∪ S₂) := by
          rw [isNonconsecutive_iff_forall_ne]
          intro a ha b hb hab
          rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
            rcases Finset.mem_union.mp hb with hb1 | hb2
          · exact (isNonconsecutive_iff_forall_ne _).mp hS₁.2 a ha1 b hb1 hab
          · have := Finset.mem_Icc.mp (hS₁.1 ha1); have := Finset.mem_Icc.mp (hS₂.1 hb2); omega
          · have := Finset.mem_Icc.mp (hS₂.1 ha2); have := Finset.mem_Icc.mp (hS₁.1 hb1); omega
          · exact (isNonconsecutive_iff_forall_ne _).mp hS₂.2 a ha2 b hb2 hab
        have hw : weylProdOfSubset r hr (S₁ ∪ S₂) ∈
            weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
              (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj) :=
          (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj _).mpr
            ⟨S₁ ∪ S₂, hsub, hnc, rfl⟩
        have hcontL : containsSimpleReflTypeA r hr (weylProdOfSubset r hr (S₁ ∪ S₂)) (i - 1)
            (by omega) (by omega) ↔ i - 1 ∈ S₁ :=
          (containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc
            (by omega) (by omega)).trans (by
            simp only [Finset.mem_union, or_iff_left_iff_imp]
            intro hx; have := Finset.mem_Icc.mp (hS₂.1 hx); omega)
        have hcontR : containsSimpleReflTypeA r hr (weylProdOfSubset r hr (S₁ ∪ S₂)) (j + 1)
            (by omega) (by omega) ↔ j + 1 ∈ S₂ :=
          (containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc
            (by omega) (by omega)).trans (by
            simp only [Finset.mem_union, or_iff_right_iff_imp]
            intro hx; have := Finset.mem_Icc.mp (hS₁.1 hx); omega)
        rw [qKostantPartition_weylDotAction_interior r hr (by omega : 2 ≤ i) hij
            (by omega : j ≤ r - 1) (weylProdOfSubset r hr (S₁ ∪ S₂)) hw,
          weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc,
          rootConeHeight_typeAPosRoot r hr hi hij hj,
          Finset.card_union_of_disjoint hdisj, pow_add]
        have hj_lt_r : j < r := lt_of_le_of_ne hj hjr
        have hcard1_mem : i - 1 ∈ S₁ → 2 * S₁.card ≤ i - 1 := by
          intro hmem
          have h3 : 3 ≤ i := by
            have := Finset.mem_Icc.mp (hS₁.1 hmem); omega
          have hpos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨i - 1, hmem⟩
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S₁.card ≠ 0)
          have hne :
              ((nonconsecutiveIccOfCard 2 (i - 1) (k + 1)).filter fun T ↦ i - 1 ∈ T).card ≠ 0 :=
            Finset.card_ne_zero.mpr ⟨S₁, Finset.mem_filter.mpr
              ⟨mem_nonconsecutiveIccOfCard_iff.mpr ⟨hS₁.1, hS₁.2, hk⟩, hmem⟩⟩
          rw [card_nonconsecutiveIccOfCard_mem_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i - 1)]
            at hne
          have hle : k ≤ (i - 1) - 2 - k := by
            by_contra hlt; exact hne (Nat.choose_eq_zero_of_lt (by omega))
          omega
        have hcard1_nmem : i - 1 ∉ S₁ → 2 * S₁.card + 2 ≤ i := by
          intro hnmem
          by_cases hS1_empty : S₁ = ∅
          · subst hS1_empty; simp; omega
          · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS1_empty
            have hx_icc := Finset.mem_Icc.mp (hS₁.1 hx)
            have h3 : 3 ≤ i := by omega
            have hne :
                ((nonconsecutiveIccOfCard 2 (i - 1) S₁.card).filter fun T ↦ i - 1 ∉ T).card ≠ 0 :=
              Finset.card_ne_zero.mpr ⟨S₁, Finset.mem_filter.mpr
                ⟨mem_nonconsecutiveIccOfCard_iff.mpr ⟨hS₁.1, hS₁.2, rfl⟩, hnmem⟩⟩
            rw [card_nonconsecutiveIccOfCard_not_mem_right (by omega : 1 ≤ 2)
              (by omega : 2 ≤ i - 1)] at hne
            have hle : S₁.card ≤ (i - 1) + 1 - 2 - S₁.card := by
              by_contra hlt; exact hne (Nat.choose_eq_zero_of_lt (by omega))
            omega
        have hcard2_mem : j + 1 ∈ S₂ → 2 * S₂.card ≤ r - j := by
          intro hmem
          have hjr1 : j + 1 ≤ r - 1 := (Finset.mem_Icc.mp (hS₂.1 hmem)).2
          have hpos : 1 ≤ S₂.card := Finset.card_pos.mpr ⟨j + 1, hmem⟩
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S₂.card ≠ 0)
          have hne :
              ((nonconsecutiveIccOfCard (j + 1) (r - 1) (k + 1)).filter fun T ↦ j + 1 ∈ T).card ≠
                0 :=
            Finset.card_ne_zero.mpr ⟨S₂, Finset.mem_filter.mpr
              ⟨mem_nonconsecutiveIccOfCard_iff.mpr ⟨hS₂.1, hS₂.2, hk⟩, hmem⟩⟩
          rw [card_nonconsecutiveIccOfCard_mem_left (by omega : 1 ≤ j + 1) hjr1] at hne
          have hle : k ≤ (r - 1) - (j + 1) - k := by
            by_contra hlt; exact hne (Nat.choose_eq_zero_of_lt (by omega))
          have hr_gt : j + 2 ≤ r := by omega
          omega
        have hcard2_nmem : j + 1 ∉ S₂ → 2 * S₂.card + 1 ≤ r - j := by
          intro hnmem
          by_cases hS2_empty : S₂ = ∅
          · subst hS2_empty; simp; omega
          · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS2_empty
            have hx_icc := Finset.mem_Icc.mp (hS₂.1 hx)
            have hjr1 : j + 1 ≤ r - 1 := by omega
            have hne :
                ((nonconsecutiveIccOfCard (j + 1) (r - 1) S₂.card).filter fun T ↦ j + 1 ∉ T).card ≠
                  0 :=
              Finset.card_ne_zero.mpr ⟨S₂, Finset.mem_filter.mpr
                ⟨mem_nonconsecutiveIccOfCard_iff.mpr ⟨hS₂.1, hS₂.2, rfl⟩, hnmem⟩⟩
            rw [card_nonconsecutiveIccOfCard_not_mem_left (by omega : 1 ≤ j + 1) hjr1] at hne
            have hle : S₂.card ≤ (r - 1) + 1 - (j + 1) - S₂.card := by
              by_contra hlt; exact hne (Nat.choose_eq_zero_of_lt (by omega))
            have hr_gt : j + 2 ≤ r := by omega
            omega
        by_cases h1 : i - 1 ∈ S₁ <;> by_cases h2 : j + 1 ∈ S₂
        · have hL := hcontL.mpr h1
          have hR := hcontR.mpr h2
          simp only [h1, h2, hL, hR, ↓reduceIte]
          have hc1 := hcard1_mem h1; have hc2 := hcard2_mem h2
          have hexp : r - (j - i + 1) - 2 * (S₁.card + S₂.card) =
              (i - 1 - 2 * S₁.card) + (r - j - 2 * S₂.card) := by omega
          rw [hexp, pow_add, pow_add]
          ring
        · have hL := hcontL.mpr h1
          have hR : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr (S₁ ∪ S₂)) (j + 1)
              (by omega) (by omega) := fun h ↦ h2 (hcontR.mp h)
          simp only [h1, h2, hL, hR, ↓reduceIte]
          have hc1 := hcard1_mem h1; have hc2 := hcard2_nmem h2
          have hexp1 : 1 + (S₁.card + S₂.card) = S₁.card + (S₂.card + 1) := by omega
          have hexp2 : r - (j - i + 1) - 2 * (S₁.card + S₂.card) - 1 =
              (i - 1 - 2 * S₁.card) + (r - j - 2 * S₂.card - 1) := by omega
          rw [hexp1, hexp2, pow_add, pow_add]
          ring
        · have hL : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr (S₁ ∪ S₂)) (i - 1)
              (by omega) (by omega) := fun h ↦ h1 (hcontL.mp h)
          have hR := hcontR.mpr h2
          simp only [h1, h2, hL, hR, ↓reduceIte]
          have hc1 := hcard1_nmem h1; have hc2 := hcard2_mem h2
          have hexp1 : 1 + (S₁.card + S₂.card) = (S₁.card + 1) + S₂.card := by omega
          have hexp2 : r - (j - i + 1) - 2 * (S₁.card + S₂.card) - 1 =
              (i - 2 * S₁.card - 2) + (r - j - 2 * S₂.card) := by omega
          rw [hexp1, hexp2, pow_add, pow_add]
          ring
        · have hL : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr (S₁ ∪ S₂)) (i - 1)
              (by omega) (by omega) := fun h ↦ h1 (hcontL.mp h)
          have hR : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr (S₁ ∪ S₂)) (j + 1)
              (by omega) (by omega) := fun h ↦ h2 (hcontR.mp h)
          simp only [h1, h2, hL, hR, ↓reduceIte]
          have hc1 := hcard1_nmem h1; have hc2 := hcard2_nmem h2
          have hexp1 : 2 + (S₁.card + S₂.card) = (S₁.card + 1) + (S₂.card + 1) := by omega
          have hexp2 : r - (j - i + 1) - 2 * (S₁.card + S₂.card) - 2 =
              (i - 2 * S₁.card - 2) + (r - j - 2 * S₂.card - 1) := by omega
          rw [hexp1, hexp2, pow_add, pow_add]
          ring
      have hsum_congr : (∑ S₁ ∈ nonconsecutiveIcc 2 (i - 1),
            ∑ S₂ ∈ nonconsecutiveIcc (j + 1) (r - 1),
              ((-1 : ℤ) ^ (S₁ ∪ S₂).card : Polynomial ℤ) *
                qKostantPartition (typeARootSystem r hr) (typeABase r hr)
                  (weylProdOfSubset r hr (S₁ ∪ S₂) •
                      (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
                    weylVector (typeARootSystem r hr) (typeABase r hr) -
                    typeAPosRoot r hr i j hi hij hj)) =
          (∑ S₁ ∈ nonconsecutiveIcc 2 (i - 1),
            ((-1 : ℤ) ^ S₁.card : Polynomial ℤ) *
              (if i - 1 ∈ S₁ then
                Polynomial.X ^ S₁.card * (1 + Polynomial.X) ^ (i - 1 - 2 * S₁.card)
              else
                Polynomial.X ^ (S₁.card + 1) * (1 + Polynomial.X) ^ (i - 2 * S₁.card - 2))) *
          (∑ S₂ ∈ nonconsecutiveIcc (j + 1) (r - 1),
            ((-1 : ℤ) ^ S₂.card : Polynomial ℤ) *
              (if j + 1 ∈ S₂ then
                Polynomial.X ^ S₂.card * (1 + Polynomial.X) ^ (r - j - 2 * S₂.card)
              else
                Polynomial.X ^ (S₂.card + 1) *
                  (1 + Polynomial.X) ^ (r - j - 2 * S₂.card - 1))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S₂ hS₂ ↦ hfactor S₁ hS₁ S₂ hS₂
      rw [hsum_congr, sum_nonconsecutiveIcc_left (i := i) (by omega : 2 ≤ i),
        sum_nonconsecutiveIcc_right r (j := j) (by omega : 1 ≤ j) (by omega : j ≤ r - 1),
        ← pow_add]
      congr 1; omega

/-- Specialization of **Theorem 4.1** at `q = 1`: for every positive root `\mu` of
`\mathfrak{sl}_{r+1}(\mathbb{C})`, the classical Kostant weight multiplicity of `\mu` in the
adjoint representation is `m(\tilde{\alpha}, \mu) = 1`. -/
theorem weightMultiplicity_typeAHighestRoot_typeAPosRoot
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    (typeARootSystem r hr).kostantMultiplicity (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj) = 1 := by
  rw [← eval_one_qWeightMultiplicity, qWeightMultiplicity_typeAHighestRoot_typeAPosRoot]
  simp

end TypeAMainTheorem

section ErrataCounterexamples

attribute [local instance] Classical.propDecidable

/-- **Counterexample to unshifted Lemma 3.1**:
In `\mathfrak{sl}_5(\mathbb{C})` (`r = 4`), for `\mu = \alpha_1` (`j = 1`) and `k = 1`, the set
`\{w \in \mathcal{A}(\tilde{\alpha}, \alpha_1) \mid \ell(w) = 1 \text{ and }`
`w \text{ contains } s_2\}` is the singleton `\{s_2\}` of cardinality `1`, whereas Lemma 3.1
states the count is `\binom{r - j - 2 - k}{k} = \binom{4 - 1 - 2 - 1}{1} = \binom{0}{1} = 0`. -/
theorem erratum_lemma_3_1_counterexample :
    let hr4 : 1 ≤ 4 := by omega
    ((weylAlternationSet (typeARootSystem 4 hr4) (typeABase 4 hr4)
        (typeAHighestRoot 4 hr4)
        (typeAPosRoot 4 hr4 1 1 le_rfl le_rfl (by omega))).filter
      fun w ↦ weylLengthTypeA 4 hr4 w = 1 ∧
        containsSimpleReflTypeA 4 hr4 w 2 (by omega) (by omega)).card ≠
      Nat.choose (4 - 1 - 2 - 1) 1 := by
  intro hr4
  rw [card_weylAlternationSet_length_mem_right 4 hr4 (j := 1) (k := 1) le_rfl (by omega),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    Nat.choose_zero_right, Nat.choose_eq_zero_of_lt (by omega)]
  exact Nat.one_ne_zero

/-- **Boundary counterexample to Lemma 3.1 at `j = r - 1`**:
In `\mathfrak{sl}_3(\mathbb{C})` (`r = 2`), for `\mu = \alpha_1` (`j = 1 = r - 1`), no element of
`\mathcal{A}(\tilde{\alpha}, \alpha_1)` contains `s_2` in a reduced expression, so the count of
length-`k` elements containing `s_2` is `0` for all `k`. At `k = 1`, Lemma 3.1's unshifted upper
index `r - j - 2 - k = -2` and even the shifted upper index `r - j - 1 - k = -1` fall outside
`\mathbb{N}` (where the algebraic falling-factorial binomial `\binom{-1}{0} = 1 ≠ 0` and an
unguarded `Nat.choose` truncates `-1` to `0`). -/
theorem erratum_lemma_3_1_boundary_counterexample_right :
    let hr2 : 1 ≤ 2 := by omega
    ∀ k : ℕ, ((weylAlternationSet (typeARootSystem 2 hr2) (typeABase 2 hr2)
        (typeAHighestRoot 2 hr2)
        (typeAPosRoot 2 hr2 1 1 le_rfl le_rfl (by omega))).filter
      fun w ↦ weylLengthTypeA 2 hr2 w = k ∧
        containsSimpleReflTypeA 2 hr2 w 2 (by omega) (by omega)).card = 0 := by
  intro hr2 k
  rw [card_weylAlternationSet_length_mem_right 2 hr2 (j := 1) (k := k) le_rfl (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]

/-- **Boundary counterexample to Lemma 3.1 at `i = 2`**:
In `\mathfrak{sl}_3(\mathbb{C})` (`r = 2`), for `\mu = \alpha_2` (`i = 2`), no element of
`\mathcal{A}(\tilde{\alpha}, \alpha_2)` contains `s_1` in a reduced expression, so the count of
length-`k` elements containing `s_1` is `0` for all `k`. At `k = 1`, Lemma 3.1's unshifted upper
index `i - 3 - k = -2` and even the shifted upper index `i - 2 - k = -1` fall outside
`\mathbb{N}` (where the algebraic falling-factorial binomial `\binom{-1}{0} = 1 ≠ 0` and an
unguarded `Nat.choose` truncates `-1` to `0`). -/
theorem erratum_lemma_3_1_boundary_counterexample_left :
    let hr2 : 1 ≤ 2 := by omega
    ∀ k : ℕ, ((weylAlternationSet (typeARootSystem 2 hr2) (typeABase 2 hr2)
        (typeAHighestRoot 2 hr2)
        (typeAPosRoot 2 hr2 2 2 (by omega) le_rfl le_rfl)).filter
      fun w ↦ weylLengthTypeA 2 hr2 w = k ∧
        containsSimpleReflTypeA 2 hr2 w 1 (by omega) (by omega)).card = 0 := by
  intro hr2 k
  rw [card_weylAlternationSet_length_mem_left 2 hr2 (i := 2) (k := k) le_rfl le_rfl,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]

/-- **Counterexample to unshifted Lemma 3.2**:
In `\mathfrak{sl}_4(\mathbb{C})` (`r = 3`), for `\mu = \alpha_1` (`j = 1`), the element
`w = s_2 \in \mathcal{A}(\tilde{\alpha}, \alpha_1)` contains `s_2` in its reduced word and has
Coxeter length `1`, strictly exceeding Lemma 3.2's claimed maximum
`\lfloor (r - j - 2) / 2 \rfloor = \lfloor (3 - 1 - 2) / 2 \rfloor = 0`. -/
theorem erratum_lemma_3_2_counterexample :
    let hr3 : 1 ≤ 3 := by omega
    ∃ w ∈ weylAlternationSet (typeARootSystem 3 hr3) (typeABase 3 hr3)
        (typeAHighestRoot 3 hr3) (typeAPosRoot 3 hr3 1 1 le_rfl le_rfl (by omega)),
      containsSimpleReflTypeA 3 hr3 w 2 (by omega) (by omega) ∧
      (3 - 1 - 2) / 2 < weylLengthTypeA 3 hr3 w := by
  intro hr3
  obtain ⟨w, hw, hcont, hlen⟩ :=
    (max_length_weylAlternationSet_mem_right 3 hr3 (j := 1) le_rfl (by omega)).2
  exact ⟨w, hw, hcont, by omega⟩

/-- **Boundary counterexample to Lemma 3.2 at `j = r - 1`**:
In `\mathfrak{sl}_3(\mathbb{C})` (`r = 2`), for `\mu = \alpha_1` (`j = 1 = r - 1`), no element of
`\mathcal{A}(\tilde{\alpha}, \alpha_1)` contains `s_2` in a reduced expression. Thus the filtered
subset is empty and has no maximum, whereas Lemma 3.2 writes
`\max\{\dots\} = \lfloor (r - j - 2) / 2 \rfloor = \lfloor -1 / 2 \rfloor = -1`. -/
theorem erratum_lemma_3_2_boundary_counterexample_right :
    let hr2 : 1 ≤ 2 := by omega
    ((weylAlternationSet (typeARootSystem 2 hr2) (typeABase 2 hr2)
        (typeAHighestRoot 2 hr2)
        (typeAPosRoot 2 hr2 1 1 le_rfl le_rfl (by omega))).filter
      fun w ↦ containsSimpleReflTypeA 2 hr2 w 2 (by omega) (by omega)) = ∅ ∧
    ¬ ∃ w ∈ weylAlternationSet (typeARootSystem 2 hr2) (typeABase 2 hr2)
        (typeAHighestRoot 2 hr2) (typeAPosRoot 2 hr2 1 1 le_rfl le_rfl (by omega)),
      containsSimpleReflTypeA 2 hr2 w 2 (by omega) (by omega) := by
  intro hr2
  have hemp := weylAlternationSet_mem_right_eq_empty 2 hr2 (j := 1) le_rfl rfl
  refine ⟨hemp, ?_⟩
  rintro ⟨w, hw, hcont⟩
  have hmem : w ∈ (weylAlternationSet (typeARootSystem 2 hr2) (typeABase 2 hr2)
      (typeAHighestRoot 2 hr2) (typeAPosRoot 2 hr2 1 1 le_rfl le_rfl (by omega))).filter
      fun w ↦ containsSimpleReflTypeA 2 hr2 w 2 (by omega) (by omega) :=
    Finset.mem_filter.mpr ⟨hw, hcont⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty w hmem

/-- **Boundary counterexample to Lemma 3.2 at `i = 2`**:
In `\mathfrak{sl}_3(\mathbb{C})` (`r = 2`), for `\mu = \alpha_2` (`i = 2`), no element of
`\mathcal{A}(\tilde{\alpha}, \alpha_2)` contains `s_1` in a reduced expression. Thus the filtered
subset is empty and has no maximum, whereas Lemma 3.2 writes
`\max\{\dots\} = \lfloor (i - 3) / 2 \rfloor = \lfloor -1 / 2 \rfloor = -1`. -/
theorem erratum_lemma_3_2_boundary_counterexample_left :
    let hr2 : 1 ≤ 2 := by omega
    ((weylAlternationSet (typeARootSystem 2 hr2) (typeABase 2 hr2)
        (typeAHighestRoot 2 hr2)
        (typeAPosRoot 2 hr2 2 2 (by omega) le_rfl le_rfl)).filter
      fun w ↦ containsSimpleReflTypeA 2 hr2 w 1 (by omega) (by omega)) = ∅ ∧
    ¬ ∃ w ∈ weylAlternationSet (typeARootSystem 2 hr2) (typeABase 2 hr2)
        (typeAHighestRoot 2 hr2) (typeAPosRoot 2 hr2 2 2 (by omega) le_rfl le_rfl),
      containsSimpleReflTypeA 2 hr2 w 1 (by omega) (by omega) := by
  intro hr2
  have hemp := weylAlternationSet_mem_left_eq_empty 2 hr2 (i := 2) rfl le_rfl
  refine ⟨hemp, ?_⟩
  rintro ⟨w, hw, hcont⟩
  have hmem : w ∈ (weylAlternationSet (typeARootSystem 2 hr2) (typeABase 2 hr2)
      (typeAHighestRoot 2 hr2) (typeAPosRoot 2 hr2 2 2 (by omega) le_rfl le_rfl)).filter
      fun w ↦ containsSimpleReflTypeA 2 hr2 w 1 (by omega) (by omega) :=
    Finset.mem_filter.mpr ⟨hw, hcont⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty w hmem

end ErrataCounterexamples

end Papers.arxiv_2312_09986
