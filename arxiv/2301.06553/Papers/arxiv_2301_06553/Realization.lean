module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Weiner, "Realization of an arbitrary
   structure of perfect distinguishability of states in general probability theory",
   arXiv:2301.06553 (v1), https://arxiv.org/abs/2301.06553v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06553.Construction

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realization of Arbitrary Independence Systems

Formalization of Section 3 (Part 2: projection coordinate nonnegativity across all four cases,
Proposition 2, Corollary, Main Realization Theorems, and non-vacuity benchmarks) of Mihály
Weiner, *"Realization of an arbitrary structure of perfect distinguishability of states in general
probability theory"* (`arXiv:2301.06553v1`).

## Main declarations

* **Projection coordinate nonnegativity**: `sdiff_nonempty_of_mem_of_isMinimallyDependent`,
  `subsetSimplexProj_perturbPoint_nonneg_of_mem`,
  `subsetSimplexProj_perturbPoint_pos_of_notMem_of_two_le`,
  `subsetSimplexProj_perturbPoint_pos_of_notMem_of_subset`,
  `subsetSimplexProj_perturbPoint_pos_of_notMem_of_not_subset`,
  `subsetSimplexProj_perturbPoint_mem_simplexSet`,
  `subsetSimplexProj_stateSpace_subset_simplexSet`.
* **Characterization of j.p.d. collections in `stateSpace`**: `isJPD_of_mem_indepSystem`,
  `isJPD_iff_mem_indepSystem`.
* **Main realization theorems**: `exists_convexStateSpace_realizing_indepSystem`,
  `exists_convexSpace_realizing_indepSystem`,
  `exists_convexStateSpace_realizing_fintype_indepSystem`.
* **Non-vacuity and separation benchmarks**: `pairwiseIndepThree`,
  `isIndepSystem_pairwiseIndepThree`, `isMinimallyDependent_univ_pairwiseIndepThree`,
  `stateSpace_pairwiseIndepThree_ne_simplexSet`, `setIsJPD_pair_pairwiseIndepThree`,
  `not_setIsJPD_univ_pairwiseIndepThree`, `edgeForbidIndepThree`,
  `isIndepSystem_edgeForbidIndepThree`, `isMinimallyDependent_pair_edgeForbidIndepThree`,
  `not_isMinimallyDependent_univ_edgeForbidIndepThree`, `setIsJPD_pair_edgeForbidIndepThree`,
  `not_setIsJPD_pair_edgeForbidIndepThree`.

## Source correspondence

* Section 3, Proposition 2 (coordinate nonnegativity cases and simplex projection of `S`):
  `sdiff_nonempty_of_mem_of_isMinimallyDependent`,
  `subsetSimplexProj_perturbPoint_nonneg_of_mem`,
  `subsetSimplexProj_perturbPoint_pos_of_notMem_of_two_le`,
  `subsetSimplexProj_perturbPoint_pos_of_notMem_of_subset`,
  `subsetSimplexProj_perturbPoint_pos_of_notMem_of_not_subset`,
  `subsetSimplexProj_perturbPoint_mem_simplexSet`,
  `subsetSimplexProj_stateSpace_subset_simplexSet`, `isJPD_of_mem_indepSystem`.
* Section 3, Corollary: `isJPD_iff_mem_indepSystem`.
* Abstract & Section 1 (main realization theorem):
  `exists_convexStateSpace_realizing_indepSystem`, `exists_convexSpace_realizing_indepSystem`,
  `exists_convexStateSpace_realizing_fintype_indepSystem`.
* Section 1 (pairwise-vs-joint and proper-subset dependent examples on `Fin 3`):
  `pairwiseIndepThree`, `edgeForbidIndepThree`, and their associated lemmas.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2301_06553

/-! ### Projection Coordinate Nonnegativity for Perturbation Points -/

/-- For any independence system `𝒜`, if `H ∈ 𝒜` and `K` is minimally dependent with respect
to `𝒜`, then `K \ H` is nonempty. -/
theorem sdiff_nonempty_of_mem_of_isMinimallyDependent {ι : Type*} [DecidableEq ι]
    {𝒜 : Set (Finset ι)} (h𝒜 : IsIndepSystem 𝒜) {H K : Finset ι}
    (hH : H ∈ 𝒜) (hK : IsMinimallyDependent 𝒜 K) :
    (K \ H).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
  exact hK.1 (h𝒜.subset hH h)

/-- When `H ∈ 𝒜` satisfies `2 ≤ H.card < n`, `K` is minimally dependent with respect to `𝒜`, and
`j ∈ K ∩ H`, every coordinate of `subsetSimplexProj H (perturbPoint n K j)` is nonnegative. -/
theorem subsetSimplexProj_perturbPoint_nonneg_of_mem {n : ℕ}
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜)
    {H K : Finset (Fin n)} (hH : H ∈ 𝒜) (hm2 : 2 ≤ H.card) (hmn : H.card < n)
    (hK : IsMinimallyDependent 𝒜 K) {j : Fin n} (hj : j ∈ K) (hjH : j ∈ H) :
    ∀ i : H, 0 ≤ subsetSimplexProj H (perturbPoint n K j) i := by
  have hk2 : 2 ≤ K.card := two_le_card_of_isMinimallyDependent h𝒜 hK
  obtain ⟨b₀, hb₀⟩ := sdiff_nonempty_of_mem_of_isMinimallyDependent h𝒜 hH hK
  rw [Finset.mem_sdiff] at hb₀
  rcases hb₀ with ⟨hb₀K, hb₀H⟩
  have hb₀j : b₀ ≠ j := fun h => hb₀H (h ▸ hjH)
  have hb₀_filt : b₀ ∈ Finset.univ.filter (· ∉ H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀H⟩
  have hfilt_nonneg : ∀ b ∈ Finset.univ.filter (· ∉ H), 0 ≤ perturbPoint n K j b := by
    intro b hb
    have hbH : b ∉ H := (Finset.mem_filter.mp hb).2
    have hbj : b ≠ j := fun h => hbH (h ▸ hjH)
    exact (perturbPoint_pos_of_ne hk2 hj hbj).le
  have hsingle : perturbPoint n K j b₀ ≤
      ∑ b ∈ Finset.univ.filter (· ∉ H), perturbPoint n K j b :=
    Finset.single_le_sum hfilt_nonneg hb₀_filt
  have h2n : 2 * (n : ℝ) * constructionEps n ≤
      ∑ b ∈ Finset.univ.filter (· ∉ H), perturbPoint n K j b :=
    (two_mul_n_mul_eps_le_perturbPoint_of_mem_erase hk2 hb₀K hb₀j).trans hsingle
  have hn0 : 0 < n := by omega
  have heps : 0 < constructionEps n := constructionEps_pos hn0
  have hm_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (by omega)
  have hmn_real : (H.card : ℝ) ≤ n := Nat.cast_le.mpr hmn.le
  have hdiv_ge : 2 * constructionEps n ≤
      (∑ b ∈ Finset.univ.filter (· ∉ H), perturbPoint n K j b) / (H.card : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    calc
      2 * constructionEps n * (H.card : ℝ)
        ≤ 2 * constructionEps n * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hmn_real (by positivity)
      _ = 2 * (n : ℝ) * constructionEps n := by ring
      _ ≤ ∑ b ∈ Finset.univ.filter (· ∉ H), perturbPoint n K j b := h2n
  intro i
  rw [subsetSimplexProj_apply]
  have hi_ge : -2 * constructionEps n ≤ perturbPoint n K j i.1 :=
    neg_two_mul_eps_le_perturbPoint hk2 hj i.1
  linarith

/-- When `2 ≤ H.card`, `K` is minimally dependent with respect to `𝒜`, `j ∈ K \ H`, and
`2 ≤ (K \ H).card`, every coordinate of `subsetSimplexProj H (perturbPoint n K j)` is strictly
positive. -/
theorem subsetSimplexProj_perturbPoint_pos_of_notMem_of_two_le {n : ℕ}
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜)
    {H K : Finset (Fin n)} (hm2 : 2 ≤ H.card)
    (hK : IsMinimallyDependent 𝒜 K) {j : Fin n} (hj : j ∈ K) (hjH : j ∉ H)
    (hcard2 : 2 ≤ (K \ H).card) :
    ∀ i : H, 0 < subsetSimplexProj H (perturbPoint n K j) i := by
  have hk2 : 2 ≤ K.card := two_le_card_of_isMinimallyDependent h𝒜 hK
  have hle_n : H.card ≤ n := by simpa using Finset.card_le_univ H
  have hn1 : 1 < n := by omega
  have heps : 0 < constructionEps n := constructionEps_pos (by omega)
  have hj_sdiff : j ∈ K \ H := Finset.mem_sdiff.mpr ⟨hj, hjH⟩
  have herase_card : 1 ≤ ((K \ H).erase j).card := by
    rw [Finset.card_erase_of_mem hj_sdiff]
    omega
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp herase_card
  have hb₁j : b₁ ≠ j := (Finset.mem_erase.mp hb₁).1
  have hb₁K : b₁ ∈ K := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb₁).2).1
  have herase_nonneg : ∀ b ∈ (K \ H).erase j, 0 ≤ perturbPoint n K j b := by
    intro b hb
    exact (perturbPoint_pos_of_ne hk2 hj (Finset.mem_erase.mp hb).1).le
  have hsingle_b₁ : perturbPoint n K j b₁ ≤
      ∑ b ∈ (K \ H).erase j, perturbPoint n K j b :=
    Finset.single_le_sum herase_nonneg hb₁
  have hsdiff_eq : ∑ b ∈ K \ H, perturbPoint n K j b =
      perturbPoint n K j j + ∑ b ∈ (K \ H).erase j, perturbPoint n K j b :=
    (Finset.add_sum_erase (K \ H) (perturbPoint n K j) hj_sdiff).symm
  have hsdiff_pos : 0 < ∑ b ∈ K \ H, perturbPoint n K j b := by
    have hj_ge : -2 * constructionEps n ≤ perturbPoint n K j j :=
      neg_two_mul_eps_le_perturbPoint hk2 hj j
    have hb₁_ge : 2 * (n : ℝ) * constructionEps n ≤ perturbPoint n K j b₁ :=
      two_mul_n_mul_eps_le_perturbPoint_of_mem_erase hk2 hb₁K hb₁j
    have hn_real : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn1
    have hmul : 0 ≤ ((n : ℝ) - 2) * constructionEps n :=
      mul_nonneg (by linarith) heps.le
    have hid :
        -2 * constructionEps n + 2 * (n : ℝ) * constructionEps n =
          2 * (((n : ℝ) - 2) * constructionEps n + constructionEps n) := by
      ring
    linarith
  have hsub_filt : K \ H ⊆ Finset.univ.filter (· ∉ H) := by
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_sdiff.mp hb).2⟩
  have hfilt_ge : ∑ b ∈ K \ H, perturbPoint n K j b ≤
      ∑ b ∈ Finset.univ.filter (· ∉ H), perturbPoint n K j b := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_filt fun b hb hbnot => ?_
    have hbj : b ≠ j := fun h => hbnot (h ▸ hj_sdiff)
    exact (perturbPoint_pos_of_ne hk2 hj hbj).le
  have hfilt_nonneg : 0 ≤ ∑ b ∈ Finset.univ.filter (· ∉ H), perturbPoint n K j b :=
    hsdiff_pos.le.trans hfilt_ge
  have hm_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (by omega)
  intro i
  rw [subsetSimplexProj_apply]
  have hij : i.1 ≠ j := fun h => hjH (h ▸ i.2)
  have hi_pos : 0 < perturbPoint n K j i.1 := perturbPoint_pos_of_ne hk2 hj hij
  have hdiv_nonneg :
      0 ≤ (∑ b ∈ Finset.univ.filter (· ∉ H), perturbPoint n K j b) / (H.card : ℝ) :=
    div_nonneg hfilt_nonneg hm_pos.le
  linarith

/-- When `2 ≤ H.card`, `K` is minimally dependent with respect to `𝒜`, `j ∈ K \ H`,
`(K \ H).card = 1`, and `H ⊆ K`, every coordinate of
`subsetSimplexProj H (perturbPoint n K j)` is strictly positive. -/
theorem subsetSimplexProj_perturbPoint_pos_of_notMem_of_subset {n : ℕ}
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜)
    {H K : Finset (Fin n)} (hm2 : 2 ≤ H.card)
    (hK : IsMinimallyDependent 𝒜 K) {j : Fin n} (hj : j ∈ K) (hjH : j ∉ H)
    (hcard1 : (K \ H).card = 1) (hsub : H ⊆ K) :
    ∀ i : H, 0 < subsetSimplexProj H (perturbPoint n K j) i := by
  have hk2 : 2 ≤ K.card := two_le_card_of_isMinimallyDependent h𝒜 hK
  have hj_sdiff : j ∈ K \ H := Finset.mem_sdiff.mpr ⟨hj, hjH⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
  have hja : j = a := Finset.mem_singleton.mp (ha ▸ hj_sdiff)
  have hsdiff_eq : K \ H = {j} := hja ▸ ha
  have hKeq : K = insert j H := by
    have hu := Finset.sdiff_union_of_subset hsub
    rw [hsdiff_eq, Finset.singleton_union] at hu
    exact hu.symm
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hm2)
  have hHne : H.Nonempty := ⟨i₀, hi₀⟩
  let i₀' : H := ⟨i₀, hi₀⟩
  have hcoord_eq : ∀ i : H, perturbPoint n K j i.1 = perturbPoint n K j i₀'.1 := by
    intro i
    have hiK : i.1 ∈ K := hKeq ▸ Finset.mem_insert_of_mem i.2
    have hi₀K : i₀'.1 ∈ K := hKeq ▸ Finset.mem_insert_of_mem i₀'.2
    have hij : i.1 ≠ j := fun h => hjH (h ▸ i.2)
    have hi₀j : i₀'.1 ≠ j := fun h => hjH (h ▸ i₀'.2)
    have hle : K.card ≤ n := by simpa using Finset.card_le_univ K
    by_cases hcard : K.card < n
    · rw [perturbPoint_apply_mem_erase_of_lt hcard hiK hij,
        perturbPoint_apply_mem_erase_of_lt hcard hi₀K hi₀j]
    · have hcard_eq : K.card = n := by omega
      rw [perturbPoint_apply_ne_of_eq hcard_eq hij, perturbPoint_apply_ne_of_eq hcard_eq hi₀j]
  have hproj_eq : ∀ i : H,
      subsetSimplexProj H (perturbPoint n K j) i =
        subsetSimplexProj H (perturbPoint n K j) i₀' := by
    intro i
    simp only [subsetSimplexProj_apply, hcoord_eq i]
  have hsum : ∑ i : H, subsetSimplexProj H (perturbPoint n K j) i = 1 := by
    rw [sum_subsetSimplexProj H hHne]
    exact (mem_unitSumHyperplane_iff _).mp (perturbPoint_mem_unitSumHyperplane hk2 hj)
  have hconst_sum :
      ∑ i : H, subsetSimplexProj H (perturbPoint n K j) i =
        (H.card : ℝ) * subsetSimplexProj H (perturbPoint n K j) i₀' := by
    simp only [hproj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (by omega)
  have hi₀_pos : 0 < subsetSimplexProj H (perturbPoint n K j) i₀' := by nlinarith
  intro i
  rw [hproj_eq i]
  exact hi₀_pos

/-- When `2 ≤ H.card < n`, `K` is minimally dependent with respect to `𝒜`, `j ∈ K \ H`,
`(K \ H).card = 1`, and `¬ (H ⊆ K)`, every coordinate of
`subsetSimplexProj H (perturbPoint n K j)` is strictly positive. -/
theorem subsetSimplexProj_perturbPoint_pos_of_notMem_of_not_subset {n : ℕ}
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜)
    {H K : Finset (Fin n)} (hm2 : 2 ≤ H.card) (hmn : H.card < n)
    (hK : IsMinimallyDependent 𝒜 K) {j : Fin n} (hj : j ∈ K) (hjH : j ∉ H)
    (hcard1 : (K \ H).card = 1) (hnotSub : ¬ (H ⊆ K)) :
    ∀ i : H, 0 < subsetSimplexProj H (perturbPoint n K j) i := by
  have hk2 : 2 ≤ K.card := two_le_card_of_isMinimallyDependent h𝒜 hK
  obtain ⟨x, hxH, hxK⟩ := Finset.not_subset.mp hnotSub
  have hk_lt : K.card < n := by
    have hKssub : K ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun h => hxK (h ▸ Finset.mem_univ x)
    simpa using Finset.card_lt_card hKssub
  have hj_sdiff : j ∈ K \ H := Finset.mem_sdiff.mpr ⟨hj, hjH⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
  have hja : j = a := Finset.mem_singleton.mp (ha ▸ hj_sdiff)
  have hsdiff_eq : K \ H = {j} := hja ▸ ha
  set c : ℝ :=
    constructionEps n * (K.card : ℝ) / ((n : ℝ) - (K.card : ℝ))
  have hj_filt : j ∈ Finset.univ.filter (· ∉ H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjH⟩
  have htail_const : ∀ b ∈ (Finset.univ.filter (· ∉ H)).erase j,
      perturbPoint n K j b = c := by
    intro b hb
    have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
    have hbH : b ∉ H := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
    have hbK : b ∉ K := fun h =>
      hbj (Finset.mem_singleton.mp (hsdiff_eq ▸ Finset.mem_sdiff.mpr ⟨h, hbH⟩))
    exact perturbPoint_apply_notMem_of_lt hk_lt hj hbK
  have hfilt_card : (Finset.univ.filter (· ∉ H)).card = n - H.card := by
    have hsdiff : Finset.univ.filter (· ∉ H) = Finset.univ \ H := by
      ext b
      simp
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ,
      Fintype.card_fin]
  have herase_card :
      (((Finset.univ.filter (· ∉ H)).erase j).card : ℝ) =
        (n : ℝ) - (H.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hj_filt, hfilt_card, Nat.cast_sub (by omega),
      Nat.cast_sub hmn.le, Nat.cast_one]
  have hsum_out :
      ∑ b ∈ Finset.univ.filter (· ∉ H), perturbPoint n K j b =
        -2 * constructionEps n + ((n : ℝ) - (H.card : ℝ) - 1) * c := by
    rw [← Finset.add_sum_erase (Finset.univ.filter (· ∉ H)) (perturbPoint n K j) hj_filt,
      perturbPoint_apply_self_of_lt hk_lt hj,
      Finset.sum_congr rfl htail_const, Finset.sum_const, nsmul_eq_mul, herase_card]
  have hi_ge : ∀ i : H, c ≤ perturbPoint n K j i.1 := by
    intro i
    by_cases hiK : i.1 ∈ K
    · have hij : i.1 ≠ j := fun h => hjH (h ▸ i.2)
      have hxc : perturbPoint n K j x = c := perturbPoint_apply_notMem_of_lt hk_lt hj hxK
      exact hxc ▸ (perturbPoint_notMem_lt_mem_erase hk2 hj hk_lt hiK hij hxK).le
    · exact (perturbPoint_apply_notMem_of_lt hk_lt hj hiK).ge
  have hn0 : 0 < n := by omega
  have heps : 0 < constructionEps n := constructionEps_pos hn0
  have hm_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (K.card : ℝ) := by
    have hk_real : (K.card : ℝ) < n := Nat.cast_lt.mpr hk_lt
    linarith
  have hk_real : (2 : ℝ) ≤ K.card := Nat.cast_le.mpr hk2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hnum_pos : 0 < ((K.card : ℝ) - 2) * (n : ℝ) + (K.card : ℝ) := by
    have hmul : 0 ≤ ((K.card : ℝ) - 2) * (n : ℝ) :=
      mul_nonneg (by linarith) hn_pos.le
    linarith
  have hlb_pos :
      0 < c + (-2 * constructionEps n + ((n : ℝ) - (H.card : ℝ) - 1) * c) / (H.card : ℝ) := by
    have hid :
        c + (-2 * constructionEps n + ((n : ℝ) - (H.card : ℝ) - 1) * c) / (H.card : ℝ) =
          constructionEps n * (((K.card : ℝ) - 2) * (n : ℝ) + (K.card : ℝ)) /
            ((H.card : ℝ) * ((n : ℝ) - (K.card : ℝ))) := by
      dsimp [c]
      field_simp [hm_pos.ne', hnk_pos.ne']
      ring
    rw [hid]
    positivity
  intro i
  rw [subsetSimplexProj_apply, hsum_out]
  linarith [hi_ge i]

/-- When `H ∈ 𝒜` satisfies `2 ≤ H.card < n`, `K` is minimally dependent with respect to `𝒜`, and
`j ∈ K`, the projected perturbation point `subsetSimplexProj H (perturbPoint n K j)` lies in
`simplexSet H`. -/
theorem subsetSimplexProj_perturbPoint_mem_simplexSet {n : ℕ}
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜)
    {H K : Finset (Fin n)} (hH : H ∈ 𝒜) (hm2 : 2 ≤ H.card) (hmn : H.card < n)
    (hK : IsMinimallyDependent 𝒜 K) {j : Fin n} (hj : j ∈ K) :
    subsetSimplexProj H (perturbPoint n K j) ∈ simplexSet H := by
  have hk2 : 2 ≤ K.card := two_le_card_of_isMinimallyDependent h𝒜 hK
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hjH : j ∈ H
    · exact subsetSimplexProj_perturbPoint_nonneg_of_mem h𝒜 hH hm2 hmn hK hj hjH i
    · have hsdiff_ne : (K \ H).Nonempty :=
        sdiff_nonempty_of_mem_of_isMinimallyDependent h𝒜 hH hK
      have hcard_pos : 1 ≤ (K \ H).card := Finset.one_le_card.mpr hsdiff_ne
      by_cases hcard2 : 2 ≤ (K \ H).card
      · exact (subsetSimplexProj_perturbPoint_pos_of_notMem_of_two_le
          h𝒜 hm2 hK hj hjH hcard2 i).le
      · have hcard1 : (K \ H).card = 1 := by omega
        by_cases hsub : H ⊆ K
        · exact (subsetSimplexProj_perturbPoint_pos_of_notMem_of_subset
            h𝒜 hm2 hK hj hjH hcard1 hsub i).le
        · exact (subsetSimplexProj_perturbPoint_pos_of_notMem_of_not_subset
            h𝒜 hm2 hmn hK hj hjH hcard1 hsub i).le
  · rw [sum_subsetSimplexProj H hHne]
    exact (mem_unitSumHyperplane_iff _).mp (perturbPoint_mem_unitSumHyperplane hk2 hj)

/-- For any independence system `𝒜` on `Fin n` and `H ∈ 𝒜` with `2 ≤ H.card < n`, the image of
`stateSpace n 𝒜` under `subsetSimplexProj H` is contained in `simplexSet H`. -/
theorem subsetSimplexProj_stateSpace_subset_simplexSet {n : ℕ}
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜)
    {H : Finset (Fin n)} (hH : H ∈ 𝒜) (hm2 : 2 ≤ H.card) (hmn : H.card < n) :
    subsetSimplexProj H '' stateSpace n 𝒜 ⊆ simplexSet H := by
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hconv : Convex ℝ (simplexSet H) := by
    intro x hx y hy a b ha hb hab
    simpa [Convexity.convexCombPair_eq_sum] using
      (convex_simplexSet H).convexCombPair_mem hx hy ha hb hab
  rw [Set.image_subset_iff, stateSpace_def]
  refine convexHull_min ?_ (hconv.linear_preimage (subsetSimplexProj H))
  rintro x (⟨k, rfl⟩ | ⟨K, hK, j, hj, rfl⟩)
  · exact subsetSimplexProj_mem_simplexSet H hHne (basisVertex_mem_simplexSet n k)
  · exact subsetSimplexProj_perturbPoint_mem_simplexSet h𝒜 hH hm2 hmn hK hj

/-! ### Joint Perfect Distinguishability Characterization (Proposition 2 & Corollary) -/

/-- For any independence system `𝒜` on `Fin n` (`1 < n`) and any `H ∈ 𝒜`, the corresponding
vertices `(stateSpaceVertex n 𝒜 j)_{j ∈ H}` form a jointly perfectly distinguishable collection
in `stateSpace n 𝒜`. -/
theorem isJPD_of_mem_indepSystem {n : ℕ} (hn : 1 < n)
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜)
    {H : Finset (Fin n)} (hH : H ∈ 𝒜) :
    SetIsJPD (stateSpace n 𝒜) (convex_stateSpace n 𝒜)
      (fun j : H => stateSpaceVertex n 𝒜 j.1) := by
  by_cases hm2 : 2 ≤ H.card
  · have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
    have hnonempty : Nonempty H := hHne.coe_sort
    have himg : subsetSimplexProj H '' stateSpace n 𝒜 ⊆ simplexSet H := by
      have hle : H.card ≤ n := by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ H
      by_cases hmn : H.card < n
      · exact subsetSimplexProj_stateSpace_subset_simplexSet h𝒜 hH hm2 hmn
      · have huniv : H = Finset.univ := by
          refine Finset.eq_univ_of_card H ?_
          rw [Fintype.card_fin]
          omega
        have hS : stateSpace n 𝒜 = simplexSet (Fin n) :=
          stateSpace_eq_simplexSet_of_univ h𝒜 (huniv ▸ hH)
        rw [hS, image_subsetSimplexProj_simplexSet H hHne]
    rw [setIsJPD_iff_exists_affine_fun]
    refine ⟨fun x => subsetSimplexProj H x.1, fun x y a b ha hb hab => ?_, fun x => ?_, fun j => ?_⟩
    · change subsetSimplexProj H (a • (x : Fin n → ℝ) + b • (y : Fin n → ℝ)) =
        a • subsetSimplexProj H x.1 + b • subsetSimplexProj H y.1
      rw [map_add, map_smul, map_smul]
    · exact (mem_simplexSet_iff _).mp (himg (Set.mem_image_of_mem (subsetSimplexProj H) x.2))
    · have hsingle :
          subsetSimplexProj H (stateSpaceVertex n 𝒜 j.1 : Fin n → ℝ) =
            Pi.single j (1 : ℝ) :=
        subsetSimplexProj_single_of_mem H j.2
      change subsetSimplexProj H (stateSpaceVertex n 𝒜 j.1 : Fin n → ℝ) j = 1
      rw [hsingle, Pi.single_eq_same]
  · have hn0 : 0 < n := Nat.zero_lt_of_lt hn
    have hle1 : H.card ≤ 1 := by omega
    have hsub : Subsingleton H :=
      ⟨fun a b => Subtype.ext (Finset.card_le_one.mp hle1 a.1 a.2 b.1 b.2)⟩
    let instE : Convexity.ConvexSpace ℝ (Fin n → ℝ) := Convexity.ConvexSpace.ofModule
    let instS : Convexity.ConvexSpace ℝ (stateSpace n 𝒜) :=
      Convexity.ConvexSpace.subtype (stateSpace n 𝒜)
        (isConvexSet_of_convex (convex_stateSpace n 𝒜))
    exact isJPD_of_subsingleton _

/-- For any independence system `𝒜` on `Fin n` (`1 < n`) and any subset `H ⊆ Fin n`, the
vertices `(stateSpaceVertex n 𝒜 j)_{j ∈ H}` are jointly perfectly distinguishable in
`stateSpace n 𝒜` if and only if `H ∈ 𝒜`. -/
theorem isJPD_iff_mem_indepSystem {n : ℕ} (hn : 1 < n)
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜)
    (H : Finset (Fin n)) :
    SetIsJPD (stateSpace n 𝒜) (convex_stateSpace n 𝒜)
      (fun j : H => stateSpaceVertex n 𝒜 j.1) ↔ H ∈ 𝒜 := by
  refine ⟨fun hJPD => ?_, fun hH => isJPD_of_mem_indepSystem hn h𝒜 hH⟩
  by_contra hnot
  obtain ⟨K, hKH, hKmin⟩ := exists_minDependent_subset_of_notMem hnot
  have hnotJPD := not_isJPD_of_isMinimallyDependent hn h𝒜 hKmin
  let f : K → H := fun j => ⟨j.1, hKH j.2⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (congrArg (fun x : H => x.1) hab)
  exact hnotJPD (SetIsJPD.comp_injective hJPD hf)

/-! ### Main Realization Theorems -/

/-- Every independence system `𝒜` on `Fin n` (`0 < n`) is realized as the family of jointly
perfectly distinguishable subsets of an `n`-tuple of states in a compact convex subset of
`Fin n → ℝ`. -/
theorem exists_convexStateSpace_realizing_indepSystem {n : ℕ} (hn : 0 < n)
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜) :
    ∃ (S : Set (Fin n → ℝ)) (hS : Convex ℝ S) (s : Fin n → S),
      IsCompact S ∧
      ∀ H : Finset (Fin n),
        SetIsJPD S hS (fun j : H => s j.1) ↔ H ∈ 𝒜 := by
  refine ⟨stateSpace n 𝒜, convex_stateSpace n 𝒜, stateSpaceVertex n 𝒜,
    isCompact_stateSpace n 𝒜, fun H => ?_⟩
  by_cases hn1 : 1 < n
  · exact isJPD_iff_mem_indepSystem hn1 h𝒜 H
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hsub : Subsingleton H :=
      ⟨fun a b => Subtype.ext
        (Finset.card_le_one.mp (by simpa using Finset.card_le_univ H) a.1 a.2 b.1 b.2)⟩
    have hjpd : SetIsJPD (stateSpace 1 𝒜) (convex_stateSpace 1 𝒜)
        (fun j : H => stateSpaceVertex 1 𝒜 j.1) := by
      let instE : Convexity.ConvexSpace ℝ (Fin 1 → ℝ) := Convexity.ConvexSpace.ofModule
      let instS : Convexity.ConvexSpace ℝ (stateSpace 1 𝒜) :=
        Convexity.ConvexSpace.subtype (stateSpace 1 𝒜)
          (isConvexSet_of_convex (convex_stateSpace 1 𝒜))
      exact isJPD_of_subsingleton _
    have hmem : H ∈ 𝒜 := by
      have hcard : H.card ≤ 1 := by simpa using Finset.card_le_univ H
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
      · obtain rfl : H = ∅ := Finset.card_eq_zero.mp h0
        exact h𝒜.empty_mem
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        exact h𝒜.singleton_mem x
    exact iff_of_true hjpd hmem

/-- Every independence system `𝒜` on `Fin n` (for arbitrary `n : ℕ`, including `n = 0`) is
realized as the family of jointly perfectly distinguishable subsets of an `n`-tuple of states in a
compact convex subset of `Fin (max n 1) → ℝ`. -/
theorem exists_convexSpace_realizing_indepSystem (n : ℕ)
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜) :
    ∃ (S : Set (Fin (max n 1) → ℝ)) (hS : Convex ℝ S) (s : Fin n → S),
      IsCompact S ∧
      ∀ H : Finset (Fin n),
        SetIsJPD S hS (fun j : H => s j.1) ↔ H ∈ 𝒜 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.max_eq_right (Nat.zero_le 1)]
    have hconv : Convex ℝ (simplexSet (Fin 1)) := by
      intro x hx y hy a b ha hb hab
      simpa [Convexity.convexCombPair_eq_sum] using
        (convex_simplexSet (Fin 1)).convexCombPair_mem hx hy ha hb hab
    refine ⟨simplexSet (Fin 1), hconv, Fin.elim0, isCompact_simplexSet (Fin 1), fun H => ?_⟩
    have hempty : IsEmpty H := ⟨fun j => Fin.elim0 j.1⟩
    have hjpd : SetIsJPD (simplexSet (Fin 1)) hconv (fun j : H => Fin.elim0 j.1) := by
      let instE : Convexity.ConvexSpace ℝ (Fin 1 → ℝ) := Convexity.ConvexSpace.ofModule
      let instS : Convexity.ConvexSpace ℝ (simplexSet (Fin 1)) :=
        Convexity.ConvexSpace.subtype (simplexSet (Fin 1)) (isConvexSet_of_convex hconv)
      exact isJPD_of_isEmpty _
    have hmem : H ∈ 𝒜 := by
      obtain rfl : H = ∅ := Finset.eq_empty_of_isEmpty H
      exact h𝒜.empty_mem
    exact iff_of_true hjpd hmem
  · rw [Nat.max_eq_left hn]
    exact exists_convexStateSpace_realizing_indepSystem hn h𝒜

private lemma setIsJPD_of_linear_map {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {S₁ : Set E₁} {hS₁ : Convex ℝ S₁} {S₂ : Set E₂} {hS₂ : Convex ℝ S₂}
    (T : E₁ →ₗ[ℝ] E₂) (hT : ∀ x ∈ S₁, T x ∈ S₂)
    {H₁ H₂ : Type*} (f : H₁ → H₂) (hf : Function.Injective f)
    {s₁ : H₁ → S₁} {s₂ : H₂ → S₂}
    (hs : ∀ j : H₁, (T (s₁ j).1 : E₂) = (s₂ (f j)).1)
    (hJPD : SetIsJPD S₂ hS₂ s₂) :
    SetIsJPD S₁ hS₁ s₁ := by
  let instE₁ : Convexity.ConvexSpace ℝ E₁ := Convexity.ConvexSpace.ofModule
  let instE₂ : Convexity.ConvexSpace ℝ E₂ := Convexity.ConvexSpace.ofModule
  let instS₁ : Convexity.ConvexSpace ℝ S₁ :=
    Convexity.ConvexSpace.subtype S₁ (isConvexSet_of_convex hS₁)
  let instS₂ : Convexity.ConvexSpace ℝ S₂ :=
    Convexity.ConvexSpace.subtype S₂ (isConvexSet_of_convex hS₂)
  have haff_T : Convexity.IsAffineMap ℝ (fun x : S₁ => (⟨T x.1, hT x.1 x.2⟩ : S₂)) := by
    refine ⟨fun w => Subtype.ext ?_⟩
    change T (w.sConvexComb : E₁) =
      ((w.map fun x : S₁ => (⟨T x.1, hT x.1 x.2⟩ : S₂)).sConvexComb : E₂)
    rw [Convexity.subtypeVal_sConvexComb, Convexity.subtypeVal_sConvexComb,
      Convexity.iConvexComb_map]
    exact (Convexity.IsAffineMap.linearMap T).map_iConvexComb w Subtype.val
  let φ : Convexity.ConvexSpace.AffineMap ℝ S₁ S₂ :=
    ⟨fun x => ⟨T x.1, hT x.1 x.2⟩, haff_T⟩
  rcases hJPD with ⟨k, hk, ι, Φ, hΦ⟩
  refine ⟨k, hk, ⟨ι ∘ f, ι.injective.comp hf⟩, Φ.comp φ, fun j => ?_⟩
  have hsub : φ (s₁ j) = s₂ (f j) := Subtype.ext (hs j)
  simp only [Convexity.ConvexSpace.AffineMap.coe_comp, Function.comp_apply,
    Function.Embedding.coeFn_mk, hsub]
  exact hΦ (f j)

/-- Every independence system `𝒜` on a nonempty finite type `ι` is realized as the family of
jointly perfectly distinguishable subsets of a family of states `s : ι → S` in a compact convex
subset `S` of `ι → ℝ`. -/
theorem exists_convexStateSpace_realizing_fintype_indepSystem
    {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒜 : Set (Finset ι)} (h𝒜 : IsIndepSystem 𝒜) :
    ∃ (S : Set (ι → ℝ)) (hS : Convex ℝ S) (s : ι → S),
      IsCompact S ∧
      ∀ H : Finset ι,
        SetIsJPD S hS (fun j : H => s j.1) ↔ H ∈ 𝒜 := by
  let instFintype : Fintype ι := Fintype.ofFinite ι
  let n : ℕ := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let 𝒜' : Set (Finset (Fin n)) := { H' | H'.map e.symm.toEmbedding ∈ 𝒜 }
  have h𝒜' : IsIndepSystem 𝒜' := by
    refine ⟨?_, fun k => ?_, fun H' L' hLH hH' => ?_⟩
    · simpa [𝒜'] using h𝒜.empty_mem
    · simpa [𝒜'] using h𝒜.singleton_mem (e.symm k)
    · exact h𝒜.subset hH' (Finset.map_subset_map.mpr hLH)
  obtain ⟨S', hS', s', hcomp', hiff'⟩ := exists_convexStateSpace_realizing_indepSystem hn h𝒜'
  let L : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => x (e i)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  let Linv : (ι → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun y k => y (e.symm k)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hLinvL : ∀ x : Fin n → ℝ, Linv (L x) = x := by
    intro x
    ext k
    simp [L, Linv]
  have hL_cont : Continuous L := continuous_pi fun i => continuous_apply (e i)
  refine ⟨L '' S', hS'.linear_image L,
    fun i => ⟨L (s' (e i)).1, Set.mem_image_of_mem L (s' (e i)).2⟩,
    hcomp'.image hL_cont, fun H => ?_⟩
  let H' : Finset (Fin n) := H.map e.toEmbedding
  have hmem_iff : H' ∈ 𝒜' ↔ H ∈ 𝒜 := by
    have hmap : H'.map e.symm.toEmbedding = H := by
      ext a
      simp [H']
    simp [𝒜', hmap]
  rw [← hmem_iff, ← hiff' H']
  let f : H' → H := fun j =>
    ⟨e.symm j.1, by
      obtain ⟨a, ha, haj⟩ := Finset.mem_map.mp j.2
      exact (e.symm_apply_eq.mpr haj.symm).symm ▸ ha⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (e.symm.injective (congrArg (fun x : H => x.1) hab))
  let g : H → H' := fun j => ⟨e j.1, Finset.mem_map_of_mem e.toEmbedding j.2⟩
  have hg : Function.Injective g := fun a b hab =>
    Subtype.ext (e.injective (congrArg (fun x : H' => x.1) hab))
  have hLinv_mem : ∀ y ∈ L '' S', Linv y ∈ S' := by
    rintro y ⟨x, hx, rfl⟩
    simpa [hLinvL x] using hx
  refine ⟨fun hJPD => ?_, fun hJPD' => ?_⟩
  · refine setIsJPD_of_linear_map L (fun x hx => Set.mem_image_of_mem L hx) f hf (fun j => ?_) hJPD
    ext i
    simp [L, f]
  · refine setIsJPD_of_linear_map Linv hLinv_mem g hg (fun j => ?_) hJPD'
    simpa [g] using hLinvL (s' (e j.1)).1

/-! ### Non-Vacuity and Separation Benchmarks -/

/-- The pairwise-independent, jointly-dependent independence system on `Fin 3`, consisting of all
subsets of cardinality at most `2`. -/
@[expose]
def pairwiseIndepThree : Set (Finset (Fin 3)) :=
  { H | H.card ≤ 2 }

/-- `pairwiseIndepThree` is an independence system on `Fin 3`. -/
theorem isIndepSystem_pairwiseIndepThree : IsIndepSystem pairwiseIndepThree := by
  refine ⟨?_, fun x => ?_, fun H L hLH hH => ?_⟩
  · change (∅ : Finset (Fin 3)).card ≤ 2
    simp
  · change ({x} : Finset (Fin 3)).card ≤ 2
    simp
  · exact (Finset.card_le_card hLH).trans hH

/-- The full set `Finset.univ : Finset (Fin 3)` is minimally dependent with respect to
`pairwiseIndepThree`. -/
theorem isMinimallyDependent_univ_pairwiseIndepThree :
    IsMinimallyDependent pairwiseIndepThree (Finset.univ : Finset (Fin 3)) := by
  refine ⟨?_, fun x hx => ?_⟩
  · change ¬ ((Finset.univ : Finset (Fin 3)).card ≤ 2)
    simp
  · change ((Finset.univ : Finset (Fin 3)).erase x).card ≤ 2
    rw [Finset.card_erase_of_mem hx, Finset.card_univ, Fintype.card_fin]

/-- The realized state space `stateSpace 3 pairwiseIndepThree` strictly contains
`simplexSet (Fin 3)` (in particular, `stateSpace 3 pairwiseIndepThree ≠ simplexSet (Fin 3)`). -/
theorem stateSpace_pairwiseIndepThree_ne_simplexSet :
    stateSpace 3 pairwiseIndepThree ≠ simplexSet (Fin 3) := by
  intro h
  have hmem : perturbPoint 3 Finset.univ 0 ∈ stateSpace 3 pairwiseIndepThree :=
    perturbPoint_mem_stateSpace isMinimallyDependent_univ_pairwiseIndepThree (Finset.mem_univ 0)
  rw [h] at hmem
  exact perturbPoint_notMem_simplexSet (Finset.mem_univ (0 : Fin 3)) hmem

/-- The pair of states `{0, 1}` is jointly perfectly distinguishable in
`stateSpace 3 pairwiseIndepThree`. -/
theorem setIsJPD_pair_pairwiseIndepThree :
    SetIsJPD (stateSpace 3 pairwiseIndepThree) (convex_stateSpace 3 pairwiseIndepThree)
      (fun j : ({0, 1} : Finset (Fin 3)) => stateSpaceVertex 3 pairwiseIndepThree j.1) := by
  refine isJPD_of_mem_indepSystem (by decide : 1 < 3) isIndepSystem_pairwiseIndepThree ?_
  change ({0, 1} : Finset (Fin 3)).card ≤ 2
  exact Finset.card_le_two

/-- All three states `Finset.univ : Finset (Fin 3)` are not jointly perfectly distinguishable in
`stateSpace 3 pairwiseIndepThree`. -/
theorem not_setIsJPD_univ_pairwiseIndepThree :
    ¬ SetIsJPD (stateSpace 3 pairwiseIndepThree) (convex_stateSpace 3 pairwiseIndepThree)
      (fun j : (Finset.univ : Finset (Fin 3)) => stateSpaceVertex 3 pairwiseIndepThree j.1) :=
  not_isJPD_of_isMinimallyDependent (by decide : 1 < 3) isIndepSystem_pairwiseIndepThree
    isMinimallyDependent_univ_pairwiseIndepThree

/-- The independence system on `Fin 3` forbidding the pair `{0, 1}` (subsets not containing
`{0, 1}`). -/
@[expose]
def edgeForbidIndepThree : Set (Finset (Fin 3)) :=
  { H | ¬ ({0, 1} ⊆ H) }

/-- `edgeForbidIndepThree` is an independence system on `Fin 3`. -/
theorem isIndepSystem_edgeForbidIndepThree : IsIndepSystem edgeForbidIndepThree := by
  refine ⟨?_, fun x => ?_, fun H L hLH hH => ?_⟩
  · change ¬ (({0, 1} : Finset (Fin 3)) ⊆ ∅)
    intro h
    exact Finset.notMem_empty 0 (h (Finset.mem_insert_self 0 {1}))
  · change ¬ (({0, 1} : Finset (Fin 3)) ⊆ {x})
    intro h
    have h0 : (0 : Fin 3) = x := Finset.mem_singleton.mp (h (Finset.mem_insert_self 0 {1}))
    have h1 : (1 : Fin 3) = x :=
      Finset.mem_singleton.mp (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)))
    have h01 : (0 : Fin 3) = 1 := h0.trans h1.symm
    exact absurd h01 (by decide)
  · exact fun h => hH (h.trans hLH)

/-- The proper subset `{0, 1} ⊆ Fin 3` is minimally dependent with respect to
`edgeForbidIndepThree`. -/
theorem isMinimallyDependent_pair_edgeForbidIndepThree :
    IsMinimallyDependent edgeForbidIndepThree ({0, 1} : Finset (Fin 3)) := by
  refine ⟨?_, fun x hx => ?_⟩
  · change ¬ ¬ (({0, 1} : Finset (Fin 3)) ⊆ {0, 1})
    exact fun h => h Finset.Subset.rfl
  · change ¬ (({0, 1} : Finset (Fin 3)) ⊆ ({0, 1} : Finset (Fin 3)).erase x)
    intro h
    exact Finset.notMem_erase x {0, 1} (h hx)

/-- The full set `Finset.univ : Finset (Fin 3)` is not minimally dependent with respect to
`edgeForbidIndepThree`. -/
theorem not_isMinimallyDependent_univ_edgeForbidIndepThree :
    ¬ IsMinimallyDependent edgeForbidIndepThree (Finset.univ : Finset (Fin 3)) := by
  intro h
  have h2 := h.2 (2 : Fin 3) (Finset.mem_univ 2)
  change ¬ (({0, 1} : Finset (Fin 3)) ⊆ (Finset.univ : Finset (Fin 3)).erase 2) at h2
  refine h2 fun x hx => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
  rcases Finset.mem_insert.mp hx with rfl | hx1
  · decide
  · obtain rfl : x = 1 := Finset.mem_singleton.mp hx1
    decide

/-- The pair of states `{0, 2}` is jointly perfectly distinguishable in
`stateSpace 3 edgeForbidIndepThree`. -/
theorem setIsJPD_pair_edgeForbidIndepThree :
    SetIsJPD (stateSpace 3 edgeForbidIndepThree) (convex_stateSpace 3 edgeForbidIndepThree)
      (fun j : ({0, 2} : Finset (Fin 3)) => stateSpaceVertex 3 edgeForbidIndepThree j.1) := by
  refine isJPD_of_mem_indepSystem (by decide : 1 < 3) isIndepSystem_edgeForbidIndepThree ?_
  change ¬ (({0, 1} : Finset (Fin 3)) ⊆ {0, 2})
  intro h
  have h1 : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) :=
    h (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
  rcases Finset.mem_insert.mp h1 with h10 | h12
  · exact absurd h10 (by decide)
  · exact absurd (Finset.mem_singleton.mp h12) (by decide)

/-- The pair of states `{0, 1}` is not jointly perfectly distinguishable in
`stateSpace 3 edgeForbidIndepThree`. -/
theorem not_setIsJPD_pair_edgeForbidIndepThree :
    ¬ SetIsJPD (stateSpace 3 edgeForbidIndepThree) (convex_stateSpace 3 edgeForbidIndepThree)
      (fun j : ({0, 1} : Finset (Fin 3)) => stateSpaceVertex 3 edgeForbidIndepThree j.1) :=
  not_isJPD_of_isMinimallyDependent (by decide : 1 < 3) isIndepSystem_edgeForbidIndepThree
    isMinimallyDependent_pair_edgeForbidIndepThree

end Papers.arxiv_2301_06553
