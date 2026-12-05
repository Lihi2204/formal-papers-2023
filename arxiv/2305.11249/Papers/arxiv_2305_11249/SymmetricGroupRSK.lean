module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernat Bassols-Cornudella, Francesco
   Viganò, "Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces",
   arXiv:2305.11249, https://arxiv.org/abs/2305.11249, DOI: https://doi.org/10.5802/alco.361.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2305_11249.SymmetricGroupCrop
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.RepresentationTheory.Tensor.Power

import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Papers.arxiv_2305_11249.SymmetricGroup
import TauCeti.Combinatorics.Young.LongestSubsequence
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Increasing Subsequences, RSK, and Tensor-Power Representations on $S_m$

Formalization of Section 3.2 (Theorems 3.13, Corollary 3.14, Corollary 3.15) and Section 3.3
(`\label{section.binomial_weight_function_Sm_representation}`) of Bernat Bassols-Cornudella and
Francesco Viganò, *Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces*
(`accepted_arxiv.tex`), over Mathlib, `TauCeti`,
`Papers.«arxiv-2305.11249».SymmetricGroupCrop`, and `Papers.«arxiv-2305.11249».SymmetricGroup`.

## Main declarations

- Increasing subsequences & RSK: `HasIncreasingSubseq`, `hasIncreasingSubseq_def`,
  `instDecidableHasIncreasingSubseq`, `hasIncreasingSubseq_iff_exists_sortedLT_sublist`,
  `longestIncreasingSubseqLen`, `longestIncreasingSubseqLen_def`,
  `longestIncreasingSubseqLen_le`, `hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen`,
  `longestIncreasingSubseqLen_eq_rowLen_rsk`, `card_perm_longestIncreasingSubseqLen_eq`,
  `card_filter_longestIncreasingSubseqLen_eq`,
  `finrank_ker_realRightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq`,
  `finrank_ker_realRightWalkMatrix_eq_card_filter_no_increasingSubseq`,
  `finrank_ker_rightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq`,
  `finrank_ker_rightWalkMatrix_eq_card_filter_no_increasingSubseq`,
  `rank_realRightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq`,
  `rank_realRightWalkMatrix_eq_card_filter_hasIncreasingSubseq`,
  `rank_rightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq`,
  `rank_rightWalkMatrix_eq_card_filter_hasIncreasingSubseq`.
- Tensor-power subrepresentation & character formula for `F_k`: `distinctBasisTensor`,
  `distinctBasisTensor_def`, `tensorPower_permRep_distinctBasisTensor`,
  `linearIndependent_distinctBasisTensor`, `distinctTensorSubrep`,
  `distinctTensorSubrep_toSubmodule`, `distinctTensorBasis`, `distinctTensorBasis_apply`,
  `coe_distinctTensorBasis_apply`, `finrank_distinctTensorSubrep`,
  `finrank_distinctTensorSubrep_eq_descFactorial`, `distinctTensorSubrep_toRepresentation_basis`,
  `character_distinctTensorSubrep`, `binomialWeight_fixedPointWeight_eq_character_div_factorial`,
  `cayleyEigenvalue_fixedPointWeight_eq_intertwining`,
  `symBinomialEigenvalue_re_nonneg_of_intertwining`,
  `exists_int_eq_symBinomialEigenvalue_of_intertwining`.
- Concrete non-vacuity witness on $S_3$: `witness_permFinThree_rsk_and_tensorRep`.

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 3.2 setup (lines 494–495): `HasIncreasingSubseq`,
    `hasIncreasingSubseq_iff_exists_sortedLT_sublist`, `longestIncreasingSubseqLen`,
    `longestIncreasingSubseqLen_le`, `hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen`.
  - Section 3.2 Theorem 3.13 (`\label{theorem.RSK_is}`, lines 496–498):
    `longestIncreasingSubseqLen_eq_rowLen_rsk`.
  - Section 3.2 Corollary 3.14 (`\label{corollary.result_cited_on_increasing_sequences}`,
    lines 500–507): `card_perm_longestIncreasingSubseqLen_eq`,
    `card_filter_longestIncreasingSubseqLen_eq`.
  - Section 3.2 Corollary 3.15 (`\label{corollary.increasing_sequences}`, lines 509–512):
    `finrank_ker_realRightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq`,
    `finrank_ker_realRightWalkMatrix_eq_card_filter_no_increasingSubseq`,
    `finrank_ker_rightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq`,
    `finrank_ker_rightWalkMatrix_eq_card_filter_no_increasingSubseq`,
    `rank_realRightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq`,
    `rank_realRightWalkMatrix_eq_card_filter_hasIncreasingSubseq`,
    `rank_rightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq`,
    `rank_rightWalkMatrix_eq_card_filter_hasIncreasingSubseq`.
  - Section 3.3 (`\label{section.binomial_weight_function_Sm_representation}`, lines 514–532):
    `distinctBasisTensor`, `linearIndependent_distinctBasisTensor`, `distinctTensorSubrep`,
    `distinctTensorBasis`, `finrank_distinctTensorSubrep`,
    `finrank_distinctTensorSubrep_eq_descFactorial`,
    `distinctTensorSubrep_toRepresentation_basis`, `character_distinctTensorSubrep`,
    `binomialWeight_fixedPointWeight_eq_character_div_factorial`,
    `cayleyEigenvalue_fixedPointWeight_eq_intertwining`,
    `symBinomialEigenvalue_re_nonneg_of_intertwining`,
    `exists_int_eq_symBinomialEigenvalue_of_intertwining`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_11249

open RepresentationTheory

open scoped BigOperators TensorProduct

/-! ### 1. Increasing Subsequences and RSK Correspondence -/

section IncreasingSubsequences

/-- A permutation `σ : Equiv.Perm (Fin m)` admits a `k`-increasing subsequence if there exist
`k` strictly increasing indices `f 0 < ⋯ < f (k - 1)` in `Fin m` with
`σ (f 0) < ⋯ < σ (f (k - 1))`. -/
def HasIncreasingSubseq {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : ℕ) : Prop :=
  ∃ f : Fin k → Fin m, StrictMono f ∧ StrictMono (σ ∘ f)

theorem hasIncreasingSubseq_def {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    HasIncreasingSubseq σ k ↔ ∃ f : Fin k → Fin m, StrictMono f ∧ StrictMono (σ ∘ f) :=
  Iff.rfl

/-- Decidability of `HasIncreasingSubseq σ k` by bounded search over `Fin k → Fin m`. -/
instance instDecidableHasIncreasingSubseq {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    Decidable (HasIncreasingSubseq σ k) :=
  decidable_of_iff
    (∃ f : Fin k → Fin m,
      (∀ a b : Fin k, a < b → f a < f b) ∧ (∀ a b : Fin k, a < b → σ (f a) < σ (f b)))
    ⟨fun ⟨f, h1, h2⟩ ↦ ⟨f, fun {a b} h ↦ h1 a b h, fun {a b} h ↦ h2 a b h⟩,
     fun ⟨f, h1, h2⟩ ↦ ⟨f, fun _ _ h ↦ h1 h, fun _ _ h ↦ h2 h⟩⟩

/-- Every permutation admits a `0`-increasing subsequence. -/
@[simp]
theorem hasIncreasingSubseq_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    HasIncreasingSubseq σ 0 :=
  ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩

/-- Existence of a `k₂`-increasing subsequence implies existence of a `k₁`-increasing subsequence
for any `k₁ ≤ k₂`. -/
theorem hasIncreasingSubseq_of_le {m k₁ k₂ : ℕ} {σ : Equiv.Perm (Fin m)} (hk : k₁ ≤ k₂)
    (h : HasIncreasingSubseq σ k₂) : HasIncreasingSubseq σ k₁ := by
  obtain ⟨f, hf, hσf⟩ := h
  refine ⟨f ∘ Fin.castLE hk, hf.comp ?_, hσf.comp ?_⟩ <;>
    exact fun a b hab ↦ Fin.mk_lt_mk.mpr (Fin.mk_lt_mk.mp hab)

/-- If `σ : Equiv.Perm (Fin m)` has a `k`-increasing subsequence, then `k ≤ m`. -/
theorem hasIncreasingSubseq_le {m k : ℕ} {σ : Equiv.Perm (Fin m)}
    (h : HasIncreasingSubseq σ k) : k ≤ m := by
  obtain ⟨f, hf, _⟩ := h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf.injective

/-- `HasIncreasingSubseq σ k` is equivalent to the existence of a strictly increasing sublist of
`List.ofFn σ` of length `k`. -/
theorem hasIncreasingSubseq_iff_exists_sortedLT_sublist {m : ℕ} (σ : Equiv.Perm (Fin m))
    (k : ℕ) :
    HasIncreasingSubseq σ k ↔
      ∃ s : List (Fin m), s.Sublist (List.ofFn σ) ∧ s.SortedLT ∧ s.length = k := by
  rw [hasIncreasingSubseq_def]
  constructor
  · rintro ⟨f, hf, hσf⟩
    refine ⟨List.ofFn (σ ∘ f), ?_, ?_, List.length_ofFn⟩
    · rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
      let g : Fin (List.ofFn (σ ∘ f)).length ↪o Fin (List.ofFn σ).length :=
        OrderEmbedding.ofStrictMono
          (fun ix ↦ Fin.cast (List.length_ofFn (f := σ)).symm
            (f (Fin.cast (List.length_ofFn (f := σ ∘ f)) ix)))
          (fun i j hij ↦ Fin.lt_def.mpr (by
            simpa only [Fin.val_cast] using Fin.lt_def.mp
              (hf (Fin.lt_def.mpr (by simpa only [Fin.val_cast] using Fin.lt_def.mp hij)))))
      refine ⟨g, fun ix ↦ ?_⟩
      simp only [g, List.get_eq_getElem, List.getElem_ofFn]
      rfl
    · exact List.sortedLT_iff_pairwise.mpr (List.pairwise_ofFn.mpr fun i j hij ↦ hσf hij)
  · rintro ⟨s, hs_sub, hs_sort, hs_len⟩
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq] at hs_sub
    obtain ⟨e, he⟩ := hs_sub
    let f : Fin k → Fin m := fun j ↦
      Fin.cast (List.length_ofFn (f := σ)) (e (Fin.cast hs_len.symm j))
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      have he_lt : e (Fin.cast hs_len.symm i) < e (Fin.cast hs_len.symm j) :=
        e.strictMono (by simpa only [Fin.lt_def, Fin.val_cast] using hij)
      simpa only [f, Fin.lt_def, Fin.val_cast] using he_lt
    · intro i j hij
      have hget : s.get (Fin.cast hs_len.symm i) < s.get (Fin.cast hs_len.symm j) :=
        hs_sort.strictMono_get (by simpa only [Fin.lt_def, Fin.val_cast] using hij)
      have hi : s.get (Fin.cast hs_len.symm i) = σ (f i) := by
        rw [he (Fin.cast hs_len.symm i), List.get_eq_getElem, List.getElem_ofFn]
        rfl
      have hj : s.get (Fin.cast hs_len.symm j) = σ (f j) := by
        rw [he (Fin.cast hs_len.symm j), List.get_eq_getElem, List.getElem_ofFn]
        rfl
      change σ (f i) < σ (f j)
      rw [← hi, ← hj]
      exact hget

/-- The length of the longest increasing subsequence in `σ : Equiv.Perm (Fin m)`. -/
def longestIncreasingSubseqLen {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  Nat.findGreatest (HasIncreasingSubseq σ) m

theorem longestIncreasingSubseqLen_def {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    longestIncreasingSubseqLen σ = Nat.findGreatest (HasIncreasingSubseq σ) m :=
  (rfl)

/-- The longest increasing subsequence length of `σ : Equiv.Perm (Fin m)` is at most `m`. -/
theorem longestIncreasingSubseqLen_le {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    longestIncreasingSubseqLen σ ≤ m :=
  Nat.findGreatest_le m

/-- `σ : Equiv.Perm (Fin m)` admits a `k`-increasing subsequence if and only if
`k ≤ longestIncreasingSubseqLen σ`. -/
theorem hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    HasIncreasingSubseq σ k ↔ k ≤ longestIncreasingSubseqLen σ := by
  constructor
  · intro hk
    exact Nat.le_findGreatest (hasIncreasingSubseq_le hk) hk
  · intro hkle
    have hmax : HasIncreasingSubseq σ (longestIncreasingSubseqLen σ) :=
      Nat.findGreatest_spec (Nat.zero_le m) (hasIncreasingSubseq_zero σ)
    exact hasIncreasingSubseq_of_le hkle hmax

/-- The longest increasing subsequence length of `σ : Equiv.Perm (Fin m)` equals the length of the
first row of the Young diagram shape `(TauCeti.rsk m σ).1` associated with `σ` under the
Robinson–Schensted correspondence. -/
theorem longestIncreasingSubseqLen_eq_rowLen_rsk {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    longestIncreasingSubseqLen σ = (YoungDiagram.ofPartition (TauCeti.rsk m σ).1).rowLen 0 := by
  have hnodup : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
  have hrow : (YoungDiagram.ofPartition (TauCeti.rsk m σ).1).rowLen 0 =
      ((TauCeti.robinsonSchensted (List.ofFn σ)).1.headD []).length := by
    rw [← YoungDiagram.getD_rowLens, Equiv.Perm.rowLens_ofPartition_rsk_apply]
    cases (TauCeti.robinsonSchensted (List.ofFn σ)).1 <;> simp
  have hiff : ∀ k : ℕ, k ≤ longestIncreasingSubseqLen σ ↔
      k ≤ (YoungDiagram.ofPartition (TauCeti.rsk m σ).1).rowLen 0 := fun k ↦ by
    rw [← hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen,
      hasIncreasingSubseq_iff_exists_sortedLT_sublist, hrow,
      TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
        (List.ofFn σ) hnodup k]
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- The number of permutations in `S_m` whose longest increasing subsequence has length `t`
equals the sum of `(TauCeti.spechtChar μ 1).natAbs ^ 2` over all partitions `μ` of `m` whose
first row has length `t`. -/
theorem card_perm_longestIncreasingSubseqLen_eq (m t : ℕ) :
    Fintype.card {σ : Equiv.Perm (Fin m) // longestIncreasingSubseqLen σ = t} =
      ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
          (YoungDiagram.ofPartition μ).rowLen 0 = t),
        (TauCeti.spechtChar μ 1).natAbs ^ 2 := by
  classical
  let e : {σ : Equiv.Perm (Fin m) // longestIncreasingSubseqLen σ = t} ≃
      Σ μ : {μ : m.Partition // (YoungDiagram.ofPartition μ).rowLen 0 = t},
        TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ.1) ×
          TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ.1) :=
    { toFun σ :=
        ⟨⟨(TauCeti.rsk m σ.1).1, by rw [← longestIncreasingSubseqLen_eq_rowLen_rsk, σ.2]⟩,
          (TauCeti.rsk m σ.1).2⟩
      invFun x :=
        ⟨(TauCeti.rsk m).symm ⟨x.1.1, x.2⟩, by
          rw [longestIncreasingSubseqLen_eq_rowLen_rsk, Equiv.apply_symm_apply]
          exact x.1.2⟩
      left_inv σ := Subtype.ext (by simp)
      right_inv x := by
        obtain ⟨⟨μ, hμ⟩, pq⟩ := x
        have h : (TauCeti.rsk m) ((TauCeti.rsk m).symm ⟨μ, pq⟩) = ⟨μ, pq⟩ :=
          (TauCeti.rsk m).apply_symm_apply ⟨μ, pq⟩
        exact Sigma.ext (Subtype.ext (Sigma.ext_iff.mp h).1) (Sigma.ext_iff.mp h).2 }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hsub :
      (∑ μ : {μ : m.Partition // (YoungDiagram.ofPartition μ).rowLen 0 = t},
          Fintype.card (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ.1) ×
            TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ.1))) =
        ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
            (YoungDiagram.ofPartition μ).rowLen 0 = t),
          Fintype.card (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ) ×
            TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) :=
    (Finset.sum_subtype (Finset.univ.filter fun μ : m.Partition ↦
        (YoungDiagram.ofPartition μ).rowLen 0 = t)
      (fun μ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ μ)))
      (fun μ ↦ Fintype.card (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ) ×
        TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)))).symm
  rw [hsub]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Fintype.card_prod, ← sq, ← TauCeti.standardCount_def]
  have hdeg : TauCeti.standardCount (YoungDiagram.ofPartition μ) =
      (TauCeti.spechtChar μ 1).natAbs := by
    have h2 := (crop_self_eq_standardCount_and_spechtChar_one μ).2
    rw [← h2]
    exact (Int.natAbs_natCast _).symm
  rw [hdeg]

/-- `Finset.card` version of `card_perm_longestIncreasingSubseqLen_eq`. -/
theorem card_filter_longestIncreasingSubseqLen_eq (m t : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
        longestIncreasingSubseqLen σ = t)).card =
      ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
          (YoungDiagram.ofPartition μ).rowLen 0 = t),
        (TauCeti.spechtChar μ 1).natAbs ^ 2 := by
  rw [← Fintype.card_subtype]
  exact card_perm_longestIncreasingSubseqLen_eq m t

private lemma sum_spechtChar_sq_filter_rowLen_lt {m k : ℕ} :
    ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
        (YoungDiagram.ofPartition μ).rowLen 0 < m - k),
      (TauCeti.spechtChar μ 1).natAbs ^ 2 =
      Fintype.card {σ : Equiv.Perm (Fin m) // ¬ HasIncreasingSubseq σ (m - k)} := by
  have hcard_lt : Fintype.card {σ : Equiv.Perm (Fin m) // ¬ HasIncreasingSubseq σ (m - k)} =
      ∑ t ∈ Finset.range (m - k),
        Fintype.card {σ : Equiv.Perm (Fin m) // longestIncreasingSubseqLen σ = t} := by
    have hcongr :
        Fintype.card {σ : Equiv.Perm (Fin m) // ¬ HasIncreasingSubseq σ (m - k)} =
          Fintype.card {σ : Equiv.Perm (Fin m) // longestIncreasingSubseqLen σ < m - k} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun σ ↦ by
        rw [hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen, not_le])
    rw [hcongr, Fintype.card_subtype, Finset.card_eq_sum_ones]
    rw [← Finset.sum_fiberwise_of_maps_to (g := longestIncreasingSubseqLen)
        (t := Finset.range (m - k)) (fun σ hσ ↦ by
          rw [Finset.mem_range]
          exact (Finset.mem_filter.mp hσ).2)]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hflt :
        (Finset.univ.filter
            (fun σ : Equiv.Perm (Fin m) ↦ longestIncreasingSubseqLen σ < m - k)).filter
          (fun σ ↦ longestIncreasingSubseqLen σ = t) =
          Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ longestIncreasingSubseqLen σ = t) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.mem_range.mp ht, h⟩⟩
    rw [← Finset.card_eq_sum_ones, hflt, ← Fintype.card_subtype]
  rw [hcard_lt]
  simp_rw [card_perm_longestIncreasingSubseqLen_eq]
  symm
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun μ : m.Partition ↦ (YoungDiagram.ofPartition μ).rowLen 0)
      (t := Finset.range (m - k)) (fun μ hμ ↦ by
        rw [Finset.mem_range]
        exact (Finset.mem_filter.mp hμ).2)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hflt :
      (Finset.univ.filter (fun μ : m.Partition ↦
            (YoungDiagram.ofPartition μ).rowLen 0 < m - k)).filter
          (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 = t) =
        Finset.univ.filter (fun μ : m.Partition ↦ (YoungDiagram.ofPartition μ).rowLen 0 = t) := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.mem_range.mp ht, h⟩⟩
  rw [hflt]

private lemma sum_spechtChar_sq_filter_rowLen_le {m k : ℕ} :
    ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
        m - k ≤ (YoungDiagram.ofPartition μ).rowLen 0),
      (TauCeti.spechtChar μ 1).natAbs ^ 2 =
      Fintype.card {σ : Equiv.Perm (Fin m) // HasIncreasingSubseq σ (m - k)} := by
  have htot_perm :
      Fintype.card {σ : Equiv.Perm (Fin m) // HasIncreasingSubseq σ (m - k)} +
        Fintype.card {σ : Equiv.Perm (Fin m) // ¬ HasIncreasingSubseq σ (m - k)} =
      Nat.factorial m := by
    rw [Fintype.card_subtype_compl]
    have hle : Fintype.card {σ : Equiv.Perm (Fin m) // HasIncreasingSubseq σ (m - k)} ≤
        Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_subtype_le _
    rw [Fintype.card_perm, Fintype.card_fin] at hle ⊢
    omega
  classical
  have htot_part :
      (∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
          m - k ≤ (YoungDiagram.ofPartition μ).rowLen 0),
          (TauCeti.spechtChar μ 1).natAbs ^ 2) +
        (∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
            (YoungDiagram.ofPartition μ).rowLen 0 < m - k),
          (TauCeti.spechtChar μ 1).natAbs ^ 2) = Nat.factorial m := by
    rw [← Finset.sum_union]
    · have hunion : Finset.univ.filter (fun μ : m.Partition ↦
          m - k ≤ (YoungDiagram.ofPartition μ).rowLen 0) ∪
          Finset.univ.filter (fun μ : m.Partition ↦
            (YoungDiagram.ofPartition μ).rowLen 0 < m - k) = Finset.univ := by
        ext μ
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (le_or_gt (m - k) ((YoungDiagram.ofPartition μ).rowLen 0))
      rw [hunion, ← TauCeti.sum_finrank_spechtModule_sq m]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have h1 : (TauCeti.spechtChar μ 1).natAbs =
          Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) := by
        rw [TauCeti.spechtChar_one]
        exact Int.natAbs_natCast _
      rw [h1]
    · rw [Finset.disjoint_left]
      intro μ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  rw [sum_spechtChar_sq_filter_rowLen_lt] at htot_part
  omega

/-- For `k ≤ m`, the kernel dimension of the real adjacency matrix of the `k`-th binomial Cayley
graph on `S_m` equals the number of permutations in `S_m` admitting no increasing subsequence of
length `m - k`. -/
theorem finrank_ker_realRightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq
    {m k : ℕ} (hk : k ≤ m) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))))) =
      Fintype.card {σ : Equiv.Perm (Fin m) // ¬ HasIncreasingSubseq σ (m - k)} :=
  (finrank_ker_realRightWalkMatrix_fixedPointWeight hk).trans sum_spechtChar_sq_filter_rowLen_lt

/-- `Finset.card` version of
`finrank_ker_realRightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq`. -/
theorem finrank_ker_realRightWalkMatrix_eq_card_filter_no_increasingSubseq
    {m k : ℕ} (hk : k ≤ m) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))))) =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
        ¬ HasIncreasingSubseq σ (m - k))).card := by
  rw [← Fintype.card_subtype]
  exact finrank_ker_realRightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq hk

/-- For `k ≤ m`, the kernel dimension of the complex adjacency matrix of the `k`-th binomial Cayley
graph on `S_m` equals the number of permutations in `S_m` admitting no increasing subsequence of
length `m - k`. -/
theorem finrank_ker_rightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq
    {m k : ℕ} (hk : k ≤ m) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))))) =
      Fintype.card {σ : Equiv.Perm (Fin m) // ¬ HasIncreasingSubseq σ (m - k)} :=
  (finrank_ker_rightWalkMatrix_fixedPointWeight hk).trans sum_spechtChar_sq_filter_rowLen_lt

/-- `Finset.card` version of
`finrank_ker_rightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq`. -/
theorem finrank_ker_rightWalkMatrix_eq_card_filter_no_increasingSubseq
    {m k : ℕ} (hk : k ≤ m) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))))) =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
        ¬ HasIncreasingSubseq σ (m - k))).card := by
  rw [← Fintype.card_subtype]
  exact finrank_ker_rightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq hk

/-- For `k ≤ m`, the rank of the real adjacency matrix of the `k`-th binomial Cayley graph on `S_m`
equals the number of permutations in `S_m` admitting an `(m - k)`-increasing subsequence. -/
theorem rank_realRightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq
    {m k : ℕ} (hk : k ≤ m) :
    Matrix.rank (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))) =
      Fintype.card {σ : Equiv.Perm (Fin m) // HasIncreasingSubseq σ (m - k)} :=
  (rank_realRightWalkMatrix_fixedPointWeight hk).trans sum_spechtChar_sq_filter_rowLen_le

/-- `Finset.card` version of
`rank_realRightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq`. -/
theorem rank_realRightWalkMatrix_eq_card_filter_hasIncreasingSubseq
    {m k : ℕ} (hk : k ≤ m) :
    Matrix.rank (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))) =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
        HasIncreasingSubseq σ (m - k))).card := by
  rw [← Fintype.card_subtype]
  exact rank_realRightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq hk

/-- For `k ≤ m`, the rank of the complex adjacency matrix of the `k`-th binomial Cayley graph on
`S_m` equals the number of permutations in `S_m` admitting an `(m - k)`-increasing subsequence. -/
theorem rank_rightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq
    {m k : ℕ} (hk : k ≤ m) :
    Matrix.rank (TauCeti.rightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))) =
      Fintype.card {σ : Equiv.Perm (Fin m) // HasIncreasingSubseq σ (m - k)} :=
  (rank_rightWalkMatrix_fixedPointWeight hk).trans sum_spechtChar_sq_filter_rowLen_le

/-- `Finset.card` version of
`rank_rightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq`. -/
theorem rank_rightWalkMatrix_eq_card_filter_hasIncreasingSubseq
    {m k : ℕ} (hk : k ≤ m) :
    Matrix.rank (TauCeti.rightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))) =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
        HasIncreasingSubseq σ (m - k))).card := by
  rw [← Fintype.card_subtype]
  exact rank_rightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq hk

end IncreasingSubsequences

/-! ### 2. Tensor-Power Subrepresentation and Character Formula for `F_k` -/

section TensorPowerCharacter

/-- Pure tensor `e_{f(0)} ⊗ ⋯ ⊗ e_{f(k-1)}` in `⨂[ℂ]^k (Fin m → ℂ)` associated with an injective
tuple `f : Fin k ↪ Fin m`. -/
noncomputable def distinctBasisTensor (m k : ℕ) (f : Fin k ↪ Fin m) : ⨂[ℂ]^k (Fin m → ℂ) :=
  PiTensorProduct.tprod ℂ (fun j ↦ Pi.single (f j) (1 : ℂ))

theorem distinctBasisTensor_def (m k : ℕ) (f : Fin k ↪ Fin m) :
    distinctBasisTensor m k f = PiTensorProduct.tprod ℂ (fun j ↦ Pi.single (f j) (1 : ℂ)) :=
  (rfl)

/-- The diagonal permutation representation `(permRep m).tensorPower k` acts on
`distinctBasisTensor m k f` by postcomposing `f` with `σ`. -/
theorem tensorPower_permRep_distinctBasisTensor (m k : ℕ) (σ : Equiv.Perm (Fin m))
    (f : Fin k ↪ Fin m) :
    (permRep m).tensorPower k σ (distinctBasisTensor m k f) =
      distinctBasisTensor m k (f.trans σ.toEmbedding) := by
  rw [distinctBasisTensor_def, distinctBasisTensor_def, Representation.tensorPower_apply,
    PiTensorProduct.map_tprod]
  congr 1
  funext j
  exact permRep_single m σ (f j)

/-- The pure-tensor family `distinctBasisTensor m k` indexed by `Fin k ↪ Fin m` is linearly
independent in `⨂[ℂ]^k (Fin m → ℂ)`. -/
theorem linearIndependent_distinctBasisTensor (m k : ℕ) :
    LinearIndependent ℂ (distinctBasisTensor m k) := by
  let b : Module.Basis (Fin k → Fin m) ℂ (⨂[ℂ]^k (Fin m → ℂ)) :=
    Basis.piTensorProduct (fun _ : Fin k ↦ Pi.basisFun ℂ (Fin m))
  have hb : (fun f : Fin k ↪ Fin m ↦ b f) = distinctBasisTensor m k := by
    funext f
    simp only [b, Basis.piTensorProduct_apply, Pi.basisFun_apply, distinctBasisTensor_def]
  rw [← hb]
  exact b.linearIndependent.comp (fun f : Fin k ↪ Fin m ↦ (f : Fin k → Fin m))
    DFunLike.coe_injective

/-- The `S_m`-invariant subrepresentation of `(permRep m).tensorPower k` spanned by the distinct
pure basis tensors `distinctBasisTensor m k`. -/
noncomputable def distinctTensorSubrep (m k : ℕ) :
    Subrepresentation ((permRep m).tensorPower k) where
  toSubmodule := Submodule.span ℂ (Set.range (distinctBasisTensor m k))
  apply_mem_toSubmodule σ v hv := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ ?_)
      (fun c _ _ ha ↦ ?_) hv
    · rintro _ ⟨f, rfl⟩
      rw [tensorPower_permRep_distinctBasisTensor]
      exact Submodule.subset_span (Set.mem_range_self _)
    · rw [map_add]
      exact Submodule.add_mem _ ha hb
    · rw [map_smul]
      exact Submodule.smul_mem _ c ha

theorem distinctTensorSubrep_toSubmodule (m k : ℕ) :
    (distinctTensorSubrep m k).toSubmodule =
      Submodule.span ℂ (Set.range (distinctBasisTensor m k)) :=
  (rfl)

/-- The canonical basis of `(distinctTensorSubrep m k).toSubmodule` indexed by `Fin k ↪ Fin m`. -/
noncomputable def distinctTensorBasis (m k : ℕ) :
    Module.Basis (Fin k ↪ Fin m) ℂ (distinctTensorSubrep m k).toSubmodule :=
  Module.Basis.span (linearIndependent_distinctBasisTensor m k)

theorem distinctTensorBasis_apply (m k : ℕ) (f : Fin k ↪ Fin m) :
    distinctTensorBasis m k f =
      ⟨distinctBasisTensor m k f, Submodule.subset_span (Set.mem_range_self f)⟩ :=
  Module.Basis.span_apply (linearIndependent_distinctBasisTensor m k) f

@[simp, grind =]
theorem coe_distinctTensorBasis_apply (m k : ℕ) (f : Fin k ↪ Fin m) :
    (distinctTensorBasis m k f : ⨂[ℂ]^k (Fin m → ℂ)) = distinctBasisTensor m k f :=
  Module.Basis.coe_span_apply (linearIndependent_distinctBasisTensor m k) f

/-- The complex dimension of `distinctTensorSubrep m k` equals `Nat.descFactorial m k`. -/
theorem finrank_distinctTensorSubrep_eq_descFactorial (m k : ℕ) :
    Module.finrank ℂ (distinctTensorSubrep m k).toSubmodule = Nat.descFactorial m k := by
  classical
  rw [Module.finrank_eq_card_basis (distinctTensorBasis m k), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

/-- The complex dimension of `distinctTensorSubrep m k` equals `Nat.choose m k * k!`. -/
theorem finrank_distinctTensorSubrep (m k : ℕ) :
    Module.finrank ℂ (distinctTensorSubrep m k).toSubmodule =
      Nat.choose m k * Nat.factorial k := by
  rw [finrank_distinctTensorSubrep_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    mul_comm]

/-- `S_m` acts on `distinctTensorBasis m k` by postcomposing each embedding with `σ`. -/
@[simp, grind =]
theorem distinctTensorSubrep_toRepresentation_basis (m k : ℕ) (σ : Equiv.Perm (Fin m))
    (f : Fin k ↪ Fin m) :
    (distinctTensorSubrep m k).toRepresentation σ (distinctTensorBasis m k f) =
      distinctTensorBasis m k (f.trans σ.toEmbedding) := by
  apply Subtype.ext
  change (permRep m).tensorPower k σ (distinctTensorBasis m k f : ⨂[ℂ]^k (Fin m → ℂ)) =
    (distinctTensorBasis m k (f.trans σ.toEmbedding) : ⨂[ℂ]^k (Fin m → ℂ))
  rw [coe_distinctTensorBasis_apply, coe_distinctTensorBasis_apply,
    tensorPower_permRep_distinctBasisTensor]

/-- The character of `distinctTensorSubrep m k` at `σ` equals
`binomialWeight (fixedPointWeight m) k σ * k!`. -/
theorem character_distinctTensorSubrep (m k : ℕ) (σ : Equiv.Perm (Fin m)) :
    Representation.character (V := (distinctTensorSubrep m k).toSubmodule)
        (distinctTensorSubrep m k).toRepresentation σ =
      ((binomialWeight (fixedPointWeight m) k σ * Nat.factorial k : ℕ) : ℂ) := by
  classical
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (distinctTensorBasis m k),
    Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
    distinctTensorSubrep_toRepresentation_basis, Module.Basis.repr_self, Finsupp.single_apply]
  have hsum :
      (∑ f : Fin k ↪ Fin m, if f.trans σ.toEmbedding = f then (1 : ℂ) else 0) =
        (Fintype.card {f : Fin k ↪ Fin m // f.trans σ.toEmbedding = f} : ℂ) := by
    rw [Finset.sum_boole, Fintype.card_subtype]
  rw [hsum]
  congr 1
  let S : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦ σ x = x
  let e : {f : Fin k ↪ Fin m // f.trans σ.toEmbedding = f} ≃ (Fin k ↪ ↥S) :=
    { toFun f :=
        ⟨fun j ↦ ⟨f.1 j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            DFunLike.congr_fun f.2 j⟩⟩,
          fun a b hab ↦ f.1.injective (congrArg Subtype.val hab)⟩
      invFun g :=
        ⟨⟨fun j ↦ (g j).1, fun a b hab ↦ g.injective (Subtype.ext hab)⟩,
          DFunLike.ext _ _ fun j ↦ (Finset.mem_filter.mp (g j).2).2⟩
      left_inv f := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
      right_inv g := DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    show S.card = fixedPointWeight m σ from (fixedPointWeight_def m σ).symm,
    Nat.descFactorial_eq_factorial_mul_choose, mul_comm, binomialWeight_apply]

/-- The binomial fixed-point weight `binomialWeight (fixedPointWeight m) k σ` equals the
character of `distinctTensorSubrep m k` divided by `k!`. -/
theorem binomialWeight_fixedPointWeight_eq_character_div_factorial (m k : ℕ)
    (σ : Equiv.Perm (Fin m)) :
    ((binomialWeight (fixedPointWeight m) k σ : ℕ) : ℂ) =
      Representation.character (V := (distinctTensorSubrep m k).toSubmodule)
        (distinctTensorSubrep m k).toRepresentation σ / (Nat.factorial k : ℂ) := by
  have hk0 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [character_distinctTensorSubrep, Nat.cast_mul, mul_div_cancel_right₀ _ hk0]

/-- Intertwining-dimension formula for the Cayley eigenvalue of
`binomialWeight (fixedPointWeight m) k` on `TauCeti.spechtModuleℂ μ` via `distinctTensorSubrep m k`,
proved without Murnaghan–Nakayama or `Crop`. -/
theorem cayleyEigenvalue_fixedPointWeight_eq_intertwining (m k : ℕ) (μ : m.Partition) :
    cayleyEigenvalue (fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))
        (TauCeti.spechtModuleℂ μ).ρ =
      ((Nat.factorial m : ℂ) / ((TauCeti.spechtModuleℂ μ).character 1 * (Nat.factorial k : ℂ))) *
        (Module.finrank ℂ (Representation.IntertwiningMap
          (Representation.dual (TauCeti.spechtModuleℂ μ).ρ)
          (distinctTensorSubrep m k).toRepresentation) : ℂ) := by
  have hinv : Invertible (Nat.card (Equiv.Perm (Fin m)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hfinW : FiniteDimensional ℂ (distinctTensorSubrep m k).toSubmodule :=
    Module.Finite.of_basis (distinctTensorBasis m k)
  let ρ := (distinctTensorSubrep m k).toRepresentation
  let π : Representation ℂ (Equiv.Perm (Fin m)) (TauCeti.spechtModuleℂ μ) :=
    (TauCeti.spechtModuleℂ μ).ρ
  have hfun : (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ)) =
      (Nat.factorial k : ℂ)⁻¹ •
        Representation.character (V := (distinctTensorSubrep m k).toSubmodule) ρ := by
    funext σ
    rw [Pi.smul_apply, smul_eq_mul, binomialWeight_fixedPointWeight_eq_character_div_factorial,
      div_eq_inv_mul]
  have hpair :
      cayleyInner (Representation.character (V := (distinctTensorSubrep m k).toSubmodule) ρ)
          (fun σ ↦ star (π.character σ)) =
        (Module.finrank ℂ (Representation.IntertwiningMap π.dual ρ) : ℂ) := by
    rw [← TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank
        (V := (distinctTensorSubrep m k).toSubmodule) ρ π.dual,
      TauCeti.ClassFunction.characterPairing_ofCharacter, cayleyInner_def,
      Nat.card_eq_fintype_card]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [star_star, Representation.char_dual, inv_inv]
  rw [cayleyEigenvalue_eq_card_div_char_one_mul_cayleyInner, Fintype.card_perm, Fintype.card_fin,
    hfun, cayleyInner_smul_left, hpair]
  dsimp only [π, ρ]
  rw [FDRep.character, Representation.character, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Representation-theoretic proof via `distinctTensorSubrep m k` that every Cayley eigenvalue of
`binomialWeight (fixedPointWeight m) k` on `TauCeti.spechtModuleℂ μ` has non-negative real part. -/
theorem symBinomialEigenvalue_re_nonneg_of_intertwining (m k : ℕ) (μ : m.Partition) :
    0 ≤ (cayleyEigenvalue (fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))
      (TauCeti.spechtModuleℂ μ).ρ).re := by
  rw [cayleyEigenvalue_fixedPointWeight_eq_intertwining, FDRep.character,
    map_one, LinearMap.trace_one]
  set num : ℝ := (Nat.factorial m : ℝ) *
    (Module.finrank ℂ (Representation.IntertwiningMap
      (Representation.dual (TauCeti.spechtModuleℂ μ).ρ)
      (distinctTensorSubrep m k).toRepresentation) : ℝ)
  set den : ℝ := (Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℝ) * (Nat.factorial k : ℝ)
  have hcast :
      ((Nat.factorial m : ℂ) / ((Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℂ) *
        (Nat.factorial k : ℂ))) *
        (Module.finrank ℂ (Representation.IntertwiningMap
          (Representation.dual (TauCeti.spechtModuleℂ μ).ρ)
          (distinctTensorSubrep m k).toRepresentation) : ℂ) =
        ((num / den : ℝ) : ℂ) := by
    simp only [num, den]
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Representation-theoretic proof via `distinctTensorSubrep m k` and
`exists_int_eq_cayleyEigenvalue_int_of_rat` that every Cayley eigenvalue of
`binomialWeight (fixedPointWeight m) k` on `TauCeti.spechtModuleℂ μ` is an integer. -/
theorem exists_int_eq_symBinomialEigenvalue_of_intertwining (m k : ℕ) (μ : m.Partition) :
    ∃ z : ℤ, (z : ℂ) = cayleyEigenvalue
      (fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ)) (TauCeti.spechtModuleℂ μ).ρ := by
  have hirr : Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    spechtModuleℂ_isIrreducible μ
  let ω : Equiv.Perm (Fin m) → ℤ := fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℤ)
  have hconj : ∀ s t : Equiv.Perm (Fin m), ω (t * s * t⁻¹) = ω s := fun s t ↦ by
    dsimp only [ω]
    congr 1
    exact (IsNormalWeight.binomialWeight (instIsNormalWeightFixedPointWeight m) k).conj_eq s t
  let dInter : ℕ := Module.finrank ℂ (Representation.IntertwiningMap
    (Representation.dual (TauCeti.spechtModuleℂ μ).ρ)
    (distinctTensorSubrep m k).toRepresentation)
  let q : ℚ := ((Nat.factorial m : ℚ) * (dInter : ℚ)) /
    ((Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℚ) * (Nat.factorial k : ℚ))
  have hq : cayleyEigenvalue (fun σ ↦ (ω σ : ℂ)) (TauCeti.spechtModuleℂ μ).ρ ∈
      Set.range ((↑) : ℚ → ℂ) := by
    refine ⟨q, ?_⟩
    have hω : (fun σ : Equiv.Perm (Fin m) ↦ (ω σ : ℂ)) =
        fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ) := by
      funext σ; simp [ω]
    rw [hω, cayleyEigenvalue_fixedPointWeight_eq_intertwining, FDRep.character,
      map_one, LinearMap.trace_one]
    simp only [q, dInter]
    push_cast
    ring
  simpa only [ω, Int.cast_natCast] using
    exists_int_eq_cayleyEigenvalue_int_of_rat hconj (TauCeti.spechtModuleℂ μ).ρ hq

end TensorPowerCharacter

/-! ### 3. Concrete Non-Vacuity Witness on $S_3$ (`Equiv.Perm (Fin 3)`) -/

section SymmetricThreeWitness

private lemma hasIncreasingSubseq_one_fin_three (σ : Equiv.Perm (Fin 3)) :
    HasIncreasingSubseq σ 1 := by
  refine ⟨fun _ ↦ 0, ?_, ?_⟩ <;> intro a b hab <;> fin_cases a <;> fin_cases b <;> cases hab

private lemma not_hasIncreasingSubseq_swap02_two :
    ¬ HasIncreasingSubseq (Equiv.swap (0 : Fin 3) 2) 2 := by
  rintro ⟨f, hf, hσf⟩
  have h1 : f 0 < f 1 := hf (by decide)
  have h2 : Equiv.swap (0 : Fin 3) 2 (f 0) < Equiv.swap (0 : Fin 3) 2 (f 1) := hσf (by decide)
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  rcases hfin3 (f 0) with h0 | h0 | h0 <;> rcases hfin3 (f 1) with h1' | h1' | h1' <;>
    simp_all

private lemma not_hasIncreasingSubseq_two_iff_perm_fin_three (σ : Equiv.Perm (Fin 3)) :
    ¬ HasIncreasingSubseq σ 2 ↔ σ = Equiv.swap (0 : Fin 3) 2 := by
  constructor
  · intro hnot
    rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; apply hnot
      refine ⟨![0, 1], ?_, ?_⟩ <;> intro a b hab <;> fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | decide
    · exfalso; apply hnot
      refine ⟨![1, 2], ?_, ?_⟩ <;> intro a b hab <;> fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | decide
    · exfalso; apply hnot
      refine ⟨![0, 1], ?_, ?_⟩ <;> intro a b hab <;> fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | decide
    · rfl
    · exfalso; apply hnot
      refine ⟨![0, 1], ?_, ?_⟩ <;> intro a b hab <;> fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | decide
    · exfalso; apply hnot
      refine ⟨![1, 2], ?_, ?_⟩ <;> intro a b hab <;> fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | decide
  · rintro rfl
    exact not_hasIncreasingSubseq_swap02_two

private lemma longestIncreasingSubseqLen_one_fin_three :
    longestIncreasingSubseqLen (1 : Equiv.Perm (Fin 3)) = 3 := by
  have h3 : HasIncreasingSubseq (1 : Equiv.Perm (Fin 3)) 3 :=
    ⟨id, strictMono_id, strictMono_id⟩
  exact le_antisymm (longestIncreasingSubseqLen_le _)
    ((hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen _ _).mp h3)

private lemma longestIncreasingSubseqLen_swap01_fin_three :
    longestIncreasingSubseqLen (Equiv.swap (0 : Fin 3) 1) = 2 := by
  have h2 : HasIncreasingSubseq (Equiv.swap (0 : Fin 3) 1) 2 := by
    refine ⟨![1, 2], ?_, ?_⟩ <;> intro a b hab <;> fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | decide
  have hnot3 : ¬ HasIncreasingSubseq (Equiv.swap (0 : Fin 3) 1) 3 := by
    rintro ⟨f, hf, hσf⟩
    have h01 : f 0 < f 1 := hf (by decide)
    have h12 : f 1 < f 2 := hf (by decide)
    have hs01 : Equiv.swap (0 : Fin 3) 1 (f 0) < Equiv.swap (0 : Fin 3) 1 (f 1) := hσf (by decide)
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
    have hs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
    have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
    have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    rcases hfin3 (f 0) with h0 | h0 | h0 <;> rcases hfin3 (f 1) with h1 | h1 | h1 <;>
      rcases hfin3 (f 2) with h2' | h2' | h2' <;> simp_all
  have hle : longestIncreasingSubseqLen (Equiv.swap (0 : Fin 3) 1) < 3 := by
    by_contra hge
    exact hnot3 ((hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen _ 3).mpr (not_lt.mp hge))
  have hge2 : 2 ≤ longestIncreasingSubseqLen (Equiv.swap (0 : Fin 3) 1) :=
    (hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen _ 2).mp h2
  omega

private lemma longestIncreasingSubseqLen_finRotate_three :
    longestIncreasingSubseqLen (finRotate 3) = 2 := by
  have h2 : HasIncreasingSubseq (finRotate 3) 2 := by
    refine ⟨![0, 1], ?_, ?_⟩ <;> intro a b hab <;> fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | decide
  have hnot3 : ¬ HasIncreasingSubseq (finRotate 3) 3 := by
    rintro ⟨f, hf, hσf⟩
    have h01 : f 0 < f 1 := hf (by decide)
    have h12 : f 1 < f 2 := hf (by decide)
    have hs12 : finRotate 3 (f 1) < finRotate 3 (f 2) := hσf (by decide)
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
    have hr0 : finRotate 3 0 = 1 := by decide
    have hr1 : finRotate 3 1 = 2 := by decide
    have hr2 : finRotate 3 2 = 0 := by decide
    rcases hfin3 (f 0) with h0 | h0 | h0 <;> rcases hfin3 (f 1) with h1 | h1 | h1 <;>
      rcases hfin3 (f 2) with h2' | h2' | h2' <;> simp_all
  have hle : longestIncreasingSubseqLen (finRotate 3) < 3 := by
    by_contra hge
    exact hnot3 ((hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen _ 3).mpr (not_lt.mp hge))
  have hge2 : 2 ≤ longestIncreasingSubseqLen (finRotate 3) :=
    (hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen _ 2).mp h2
  omega

private lemma longestIncreasingSubseqLen_swap02_fin_three :
    longestIncreasingSubseqLen (Equiv.swap (0 : Fin 3) 2) = 1 := by
  have h1 := hasIncreasingSubseq_one_fin_three (Equiv.swap (0 : Fin 3) 2)
  have hge : 1 ≤ longestIncreasingSubseqLen (Equiv.swap (0 : Fin 3) 2) :=
    (hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen _ 1).mp h1
  have hlt : longestIncreasingSubseqLen (Equiv.swap (0 : Fin 3) 2) < 2 := by
    by_contra hnot
    exact not_hasIncreasingSubseq_swap02_two
      ((hasIncreasingSubseq_iff_le_longestIncreasingSubseqLen _ 2).mpr (not_lt.mp hnot))
  omega

/-- Concrete non-vacuity witness on `S_3 = Equiv.Perm (Fin 3)` checking longest increasing
subsequence lengths, kernel and rank dimensions at `(m = 3, k = 1)` and `(m = 3, k = 2)`, and the
dimension and characters of `distinctTensorSubrep 3 2` and `distinctTensorSubrep 3 1`. -/
theorem witness_permFinThree_rsk_and_tensorRep :
    longestIncreasingSubseqLen (1 : Equiv.Perm (Fin 3)) = 3 ∧
      longestIncreasingSubseqLen (Equiv.swap (0 : Fin 3) 1) = 2 ∧
      longestIncreasingSubseqLen (finRotate 3) = 2 ∧
      longestIncreasingSubseqLen (Equiv.swap (0 : Fin 3) 2) = 1 ∧
      ¬ HasIncreasingSubseq (Equiv.swap (0 : Fin 3) 2) 2 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin 3) ↦ (binomialWeight (fixedPointWeight 3) 1 σ : ℝ))))) = 1 ∧
      Matrix.rank (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin 3) ↦ (binomialWeight (fixedPointWeight 3) 1 σ : ℝ))) = 5 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin 3) ↦ (binomialWeight (fixedPointWeight 3) 2 σ : ℝ))))) = 0 ∧
      Matrix.rank (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin 3) ↦ (binomialWeight (fixedPointWeight 3) 2 σ : ℝ))) = 6 ∧
      Module.finrank ℂ (distinctTensorSubrep 3 2).toSubmodule = 6 ∧
      Representation.character (V := (distinctTensorSubrep 3 2).toSubmodule)
        (distinctTensorSubrep 3 2).toRepresentation 1 = 6 ∧
      Representation.character (V := (distinctTensorSubrep 3 2).toSubmodule)
        (distinctTensorSubrep 3 2).toRepresentation (Equiv.swap 0 1) = 0 ∧
      Representation.character (V := (distinctTensorSubrep 3 2).toSubmodule)
        (distinctTensorSubrep 3 2).toRepresentation (finRotate 3) = 0 ∧
      Module.finrank ℂ (distinctTensorSubrep 3 1).toSubmodule = 3 ∧
      Representation.character (V := (distinctTensorSubrep 3 1).toSubmodule)
        (distinctTensorSubrep 3 1).toRepresentation (Equiv.swap 0 1) = 1 := by
  have hcard_no2 :
      Fintype.card {σ : Equiv.Perm (Fin 3) // ¬ HasIncreasingSubseq σ 2} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨Equiv.swap 0 2, not_hasIncreasingSubseq_swap02_two⟩,
      fun ⟨σ, hσ⟩ ↦ Subtype.ext ((not_hasIncreasingSubseq_two_iff_perm_fin_three σ).mp hσ)⟩
  have hcard_yes2 :
      Fintype.card {σ : Equiv.Perm (Fin 3) // HasIncreasingSubseq σ 2} = 5 := by
    have hcomp := Fintype.card_subtype_compl (fun σ : Equiv.Perm (Fin 3) ↦ HasIncreasingSubseq σ 2)
    have h6 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      decide
    rw [hcard_no2, h6] at hcomp
    have hle : Fintype.card {σ : Equiv.Perm (Fin 3) // HasIncreasingSubseq σ 2} ≤ 6 :=
      h6 ▸ Fintype.card_subtype_le _
    omega
  have hcard_no1 :
      Fintype.card {σ : Equiv.Perm (Fin 3) // ¬ HasIncreasingSubseq σ 1} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨σ, hσ⟩ ↦ hσ (hasIncreasingSubseq_one_fin_three σ)⟩
  have hcard_yes1 :
      Fintype.card {σ : Equiv.Perm (Fin 3) // HasIncreasingSubseq σ 1} = 6 := by
    have hcomp := Fintype.card_subtype_compl (fun σ : Equiv.Perm (Fin 3) ↦ HasIncreasingSubseq σ 1)
    have h6 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      decide
    rw [hcard_no1, h6] at hcomp
    have hle : Fintype.card {σ : Equiv.Perm (Fin 3) // HasIncreasingSubseq σ 1} ≤ 6 :=
      h6 ▸ Fintype.card_subtype_le _
    omega
  have hker1 :=
    finrank_ker_realRightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq
      (m := 3) (k := 1) (by omega)
  have hrk1 :=
    rank_realRightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq
      (m := 3) (k := 1) (by omega)
  have hker2 :=
    finrank_ker_realRightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq
      (m := 3) (k := 2) (by omega)
  have hrk2 :=
    rank_realRightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq
      (m := 3) (k := 2) (by omega)
  norm_num only at hker1 hrk1 hker2 hrk2
  rw [hcard_no2] at hker1
  rw [hcard_yes2] at hrk1
  rw [hcard_no1] at hker2
  rw [hcard_yes1] at hrk2
  refine ⟨longestIncreasingSubseqLen_one_fin_three, longestIncreasingSubseqLen_swap01_fin_three,
    longestIncreasingSubseqLen_finRotate_three, longestIncreasingSubseqLen_swap02_fin_three,
    not_hasIncreasingSubseq_swap02_two, hker1, hrk1, hker2, hrk2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_distinctTensorSubrep]
    norm_num
  · rw [character_distinctTensorSubrep, binomialWeight_apply, fixedPointWeight_three,
      permFinThreeFixedPointWeight_one]
    norm_num
  · rw [character_distinctTensorSubrep, binomialWeight_apply, fixedPointWeight_three,
      permFinThreeFixedPointWeight_swap_zero_one]
    norm_num
  · rw [character_distinctTensorSubrep, binomialWeight_apply, fixedPointWeight_three,
      permFinThreeFixedPointWeight_finRotate_three]
    norm_num
  · rw [finrank_distinctTensorSubrep]
    norm_num
  · rw [character_distinctTensorSubrep, binomialWeight_apply, fixedPointWeight_three,
      permFinThreeFixedPointWeight_swap_zero_one]
    norm_num

end SymmetricThreeWitness

end Papers.arxiv_2305_11249
