module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Yeeka Yau, "An
   artificial neural network approach to finding the key length of the Vigenère cipher",
   arXiv:2312.09956, https://arxiv.org/abs/2312.09956. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09956.Defs
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Signatures and Twist-Based Algorithms (`arXiv:2312.09956`)

Formalizes Section 2.3 (`main.tex:139–172`) and the Section 3.4 twist-monotonicity discussion
(`main.tex:441`) of Millichap and Yau (`arXiv:2312.09956`):

* Sample signature `sortedRelFreq` (ascending relative frequencies) and twist `diamond C`
  (`main.tex:144`), together with `sortedRelFreqDesc` / `twistDesc` documenting the ascending
  versus descending ordering convention in `main.tex:144`.
* Definition 2.1 (`main.tex:150–153`): twist index `T(ℳ, m)` and twist algorithm maximizers.
* Definition 2.2 (`main.tex:158–161`): twist⁺ index `T⁺(ℳ, m)`.
* Definition 2.3 (`main.tex:165–169`): twist⁺⁺ index `T⁺⁺(ℳ, m)` and domain `{2, …, q}` for
  `N = 12q + r`.

## Main results

* `sum_relFreq_le_top13` and `exists_top13_finset`: exact variational (top-13) characterization
  of the twist functional `diamond C`.
* `twist_comp_equiv` and `twistIndex_vigenereEncrypt_of_dvd`: monoalphabetic substitution and
  Vigenère coset invariance of the twist index.
* `twistIndex_eq_100_of_gt_quot12` and `twistPlusPlusIndex_eq_zero_of_gt_quot12_succ`: exact
  proof of the saturation claim in `main.tex:171` (`T(ℳ, m) = 100` for `q < m ≤ N`, and
  `T⁺⁺(ℳ, m) = 0` for `q + 1 < m` with `m + 1 ≤ N`).
* `twistIndex_le_mul_of_dvd`: unconditional proof of `T(ℳ, m) ≤ T(ℳ, λ m)` whenever `λ m ∣ N`
  (`main.tex:155,441`).
* `twistIndex_mul_counterexample_family`, `twistIndex_mul_counterexample_small`, and
  `twistIndex_mul_counterexample_paper_regime`: infinite family and concrete witnesses (`N = 53,
  m = 1` and `N = 315, m = 3` inside the paper's `200 ≤ N ≤ 500`, `3 ≤ m ≤ 25` range) showing
  that `T(ℳ, m) ≤ T(ℳ, 2m)` fails when `2m ∤ N`.
* `sum_twistPlusPlusIndex_Icc`: discrete second-difference telescoping identity for `T⁺⁺`.
-/

public section

namespace Papers.arxiv_2312_09956

private def fin26EquivZMod26 : Fin 26 ≃ ZMod 26 where
  toFun i := (i.1 : ZMod 26)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)
  right_inv a := ZMod.natCast_zmod_val a

/-- Ascending sample signature `C = ⟨c₁, …, c₂₆⟩` of a text `M` (§2.3, `main.tex:144`),
sorting the 26 relative letter frequencies in nondecreasing order `c₀ ≤ c₁ ≤ … ≤ c₂₅`. -/
noncomputable def sortedRelFreq {N : ℕ} (M : Fin N → ZMod 26) : Fin 26 → ℝ :=
  let f : Fin 26 → ℝ := fun i ↦ relFreq M (fin26EquivZMod26 i)
  f ∘ Tuple.sort f

/-- Descending sample signature sorting the 26 relative frequencies in nonincreasing order,
used to document the literal ordering wording in `main.tex:144`. -/
noncomputable def sortedRelFreqDesc {N : ℕ} (M : Fin N → ZMod 26) : Fin 26 → ℝ :=
  let f : Fin 26 → ℝ := fun i ↦ relFreq M (fin26EquivZMod26 i)
  f ∘ Tuple.sortDesc f

/-- The ascending sample signature is monotone (`c₀ ≤ c₁ ≤ … ≤ c₂₅`). -/
theorem monotone_sortedRelFreq {N : ℕ} (M : Fin N → ZMod 26) :
    Monotone (sortedRelFreq M) := by
  exact Tuple.monotone_sort (fun i : Fin 26 ↦ relFreq M (fin26EquivZMod26 i))

/-- The descending sample signature is antitone. -/
theorem antitone_sortedRelFreqDesc {N : ℕ} (M : Fin N → ZMod 26) :
    Antitone (sortedRelFreqDesc M) := by
  exact Tuple.antitone_sortDesc (fun i : Fin 26 ↦ relFreq M (fin26EquivZMod26 i))

/-- Reversing the ascending sample signature yields the descending sample signature. -/
theorem sortedRelFreqDesc_eq_rev {N : ℕ} (M : Fin N → ZMod 26) :
    sortedRelFreqDesc M = sortedRelFreq M ∘ Fin.rev := by
  exact (Tuple.comp_sort_comp_rev_eq_comp_sortDesc
    (f := fun i : Fin 26 ↦ relFreq M (fin26EquivZMod26 i))).symm

/-- Every entry of the sample signature is nonnegative. -/
theorem sortedRelFreq_nonneg {N : ℕ} (M : Fin N → ZMod 26) (i : Fin 26) :
    0 ≤ sortedRelFreq M i :=
  relFreq_nonneg M _

/-- For any nonempty text, the entries of its sample signature sum to `1`. -/
theorem sum_sortedRelFreq {N : ℕ} (hN : 0 < N) (M : Fin N → ZMod 26) :
    ∑ i : Fin 26, sortedRelFreq M i = 1 := by
  let f : Fin 26 → ℝ := fun i ↦ relFreq M (fin26EquivZMod26 i)
  have h1 : ∑ i : Fin 26, sortedRelFreq M i = ∑ i : Fin 26, f i :=
    Equiv.sum_comp (Tuple.sort f) f
  have h2 : ∑ i : Fin 26, f i = ∑ a : ZMod 26, relFreq M a :=
    Equiv.sum_comp fin26EquivZMod26 (relFreq M)
  rw [h1, h2, sum_relFreq hN]

/-- The sample signature is invariant under any monoalphabetic substitution
`σ : Equiv.Perm (ZMod 26)`. -/
theorem sortedRelFreq_comp_equiv {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26) :
    sortedRelFreq (σ ∘ M) = sortedRelFreq M := by
  let f : Fin 26 → ℝ := fun i ↦ relFreq M (fin26EquivZMod26 i)
  let τ : Equiv.Perm (Fin 26) := fin26EquivZMod26.trans (σ.symm.trans fin26EquivZMod26.symm)
  have hcomp : (fun i : Fin 26 ↦ relFreq (σ ∘ M) (fin26EquivZMod26 i)) = f ∘ τ := by
    funext i
    simp only [f, τ, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact relFreq_comp_equiv_apply σ M (fin26EquivZMod26 i)
  change ((fun i ↦ relFreq (σ ∘ M) (fin26EquivZMod26 i)) ∘
      Tuple.sort (fun i ↦ relFreq (σ ∘ M) (fin26EquivZMod26 i))) =
    f ∘ Tuple.sort f
  rw [hcomp]
  exact Tuple.comp_perm_comp_sort_eq_comp_sort

/-- Sum of the `k` largest relative frequencies (`26 - k ≤ i`) in the sample signature. -/
noncomputable def topKSum {N : ℕ} (M : Fin N → ZMod 26) (k : ℕ) : ℝ :=
  ∑ i : Fin 26 with 26 - k ≤ i.1, sortedRelFreq M i

/-- Sum of the `k` smallest relative frequencies (`i < k`) in the sample signature. -/
noncomputable def bottomKSum {N : ℕ} (M : Fin N → ZMod 26) (k : ℕ) : ℝ :=
  ∑ i : Fin 26 with i.1 < k, sortedRelFreq M i

/-- Monotone prefix-vs-suffix helper: for any monotone `g : Fin 26 → ℝ`, any `k`-element subset
`T : Finset (Fin 26)` has sum at most the sum over the top `k` indices `26 - k ≤ i`. -/
private theorem sum_le_topK_of_monotone {g : Fin 26 → ℝ} (hg : Monotone g) {k : ℕ} (hk : k ≤ 26)
    (T : Finset (Fin 26)) (hT : T.card = k) :
    ∑ i ∈ T, g i ≤ ∑ i : Fin 26 with 26 - k ≤ i.1, g i := by
  let U : Finset (Fin 26) := Finset.univ.filter (fun i : Fin 26 ↦ 26 - k ≤ i.1)
  have hU_card : U.card = k := by
    have hbij : U.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij
        (fun i hi ↦ ⟨i.1 - (26 - k), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hi
          omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hi₁ hi₂
          have hv : i₁.1 - (26 - k) = i₂.1 - (26 - k) := congrArg Fin.val heq
          exact Fin.ext (by omega))
        (fun r _ ↦ ⟨⟨26 - k + r.1, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U]
          omega, Fin.ext (by simp)⟩)
    simpa using hbij
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hT0 : T = ∅ := Finset.card_eq_zero.mp hT
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hU_card
    simp [hT0, U, hU0]
  · let thresh : Fin 26 := ⟨26 - k, by omega⟩
    have hcard_sdiff : (T \ U).card = (U \ T).card := by
      have h1 := Finset.card_sdiff_add_card_inter T U
      have h2 := Finset.card_sdiff_add_card_inter U T
      rw [Finset.inter_comm] at h2
      omega
    have hleft : ∑ i ∈ T \ U, g i ≤ ((T \ U).card : ℝ) * g thresh := by
      calc
        ∑ i ∈ T \ U, g i ≤ ∑ _i ∈ T \ U, g thresh := by
          refine Finset.sum_le_sum fun i hi ↦ hg ?_
          have hnot : i ∉ U := (Finset.mem_sdiff.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, U] at hnot
          exact Fin.mk_le_mk.mpr (Nat.le_of_lt hnot)
        _ = ((T \ U).card : ℝ) * g thresh := by simp
    have hright : ((U \ T).card : ℝ) * g thresh ≤ ∑ i ∈ U \ T, g i := by
      calc
        ((U \ T).card : ℝ) * g thresh = ∑ _i ∈ U \ T, g thresh := by simp
        _ ≤ ∑ i ∈ U \ T, g i := by
          refine Finset.sum_le_sum fun i hi ↦ hg ?_
          have hmem : i ∈ U := (Finset.mem_sdiff.mp hi).1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hmem
          exact Fin.mk_le_mk.mpr hmem
    have hsplitT : ∑ i ∈ T, g i = (∑ i ∈ T \ U, g i) + ∑ i ∈ T ∩ U, g i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T U), Finset.sdiff_union_inter]
    have hsplitU : ∑ i ∈ U, g i = (∑ i ∈ U \ T, g i) + ∑ i ∈ U ∩ T, g i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U T), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at hsplitU
    change ∑ i ∈ T, g i ≤ ∑ i ∈ U, g i
    rw [hsplitT, hsplitU, hcard_sdiff] at *
    linarith

/-- Variational upper bound: the sum of relative frequencies over any `k`-element subset of
`ZMod 26` is at most `topKSum M k`. -/
theorem sum_relFreq_le_topKSum {N : ℕ} (M : Fin N → ZMod 26) {k : ℕ} (hk : k ≤ 26)
    (S : Finset (ZMod 26)) (hS : S.card = k) :
    ∑ a ∈ S, relFreq M a ≤ topKSum M k := by
  let f : Fin 26 → ℝ := fun i ↦ relFreq M (fin26EquivZMod26 i)
  let e : ZMod 26 ≃ Fin 26 := fin26EquivZMod26.symm.trans (Tuple.sort f).symm
  let T : Finset (Fin 26) := S.map e.toEmbedding
  have hT_card : T.card = k := by simp [T, hS]
  have hsum : ∑ a ∈ S, relFreq M a = ∑ i ∈ T, sortedRelFreq M i := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change relFreq M a = f (Tuple.sort f ((Tuple.sort f).symm (fin26EquivZMod26.symm a)))
    simp [f]
  rw [hsum, topKSum]
  exact sum_le_topK_of_monotone (monotone_sortedRelFreq M) hk T hT_card

/-- Attainability of `topKSum`: there exists a `k`-element subset of `ZMod 26` whose relative
frequencies sum to `topKSum M k`. -/
theorem exists_topK_finset {N : ℕ} (M : Fin N → ZMod 26) {k : ℕ} (hk : k ≤ 26) :
    ∃ S : Finset (ZMod 26), S.card = k ∧ ∑ a ∈ S, relFreq M a = topKSum M k := by
  let f : Fin 26 → ℝ := fun i ↦ relFreq M (fin26EquivZMod26 i)
  let e : Fin 26 ≃ ZMod 26 := (Tuple.sort f).trans fin26EquivZMod26
  let U : Finset (Fin 26) := Finset.univ.filter (fun i : Fin 26 ↦ 26 - k ≤ i.1)
  have hU_card : U.card = k := by
    have hbij : U.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij
        (fun i hi ↦ ⟨i.1 - (26 - k), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hi
          omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hi₁ hi₂
          have hv : i₁.1 - (26 - k) = i₂.1 - (26 - k) := congrArg Fin.val heq
          exact Fin.ext (by omega))
        (fun r _ ↦ ⟨⟨26 - k + r.1, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U]
          omega, Fin.ext (by simp)⟩)
    simpa using hbij
  refine ⟨U.map e.toEmbedding, by simp [hU_card], ?_⟩
  rw [Finset.sum_map, topKSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- Top-`k` sum is at most `1` for any nonempty text. -/
theorem topKSum_le_one {N : ℕ} (hN : 0 < N) (M : Fin N → ZMod 26) (k : ℕ) :
    topKSum M k ≤ 1 := by
  rw [topKSum, ← sum_sortedRelFreq hN M]
  exact Finset.sum_le_univ_sum_of_nonneg (sortedRelFreq_nonneg M)

/-- Bottom-`k` sum is always nonnegative. -/
theorem bottomKSum_nonneg {N : ℕ} (M : Fin N → ZMod 26) (k : ℕ) :
    0 ≤ bottomKSum M k := by
  rw [bottomKSum]
  exact Finset.sum_nonneg fun i _ ↦ sortedRelFreq_nonneg M i

/-- For `k ≤ 13`, the bottom-`k` sum is at most the top-`k` sum. -/
theorem bottomKSum_le_topKSum {N k : ℕ} (hk : k ≤ 13) (M : Fin N → ZMod 26) :
    bottomKSum M k ≤ topKSum M k := by
  rw [bottomKSum, topKSum]
  have hbij1 :
      (∑ i : Fin 26 with i.1 < k, sortedRelFreq M i) =
        ∑ r : Fin k, sortedRelFreq M ⟨r.1, by omega⟩ := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (fun x : Fin k ↦ x.1) h))
      (fun r _ ↦ ⟨⟨r.1, by omega⟩, by simp [r.2], Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hbij2 :
      (∑ i : Fin 26 with 26 - k ≤ i.1, sortedRelFreq M i) =
        ∑ r : Fin k, sortedRelFreq M ⟨r.1 + (26 - k), by omega⟩ := by
    refine Finset.sum_bij
      (fun i hi ↦ ⟨i.1 - (26 - k), by
        have := (Finset.mem_filter.mp hi).2
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.1 - (26 - k) = i₂.1 - (26 - k) := congrArg (fun x : Fin k ↦ x.1) h
        exact Fin.ext (by omega))
      (fun r _ ↦ ⟨⟨r.1 + (26 - k), by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega, Fin.ext (by simp)⟩)
      (fun i hi ↦ by
        have h1 := (Finset.mem_filter.mp hi).2
        congr 1
        apply Fin.ext
        change i.1 = i.1 - (26 - k) + (26 - k)
        omega)
  rw [hbij1, hbij2]
  refine Finset.sum_le_sum fun r _ ↦ monotone_sortedRelFreq M ?_
  exact Fin.mk_le_mk.mpr (by omega)

/-- For `k ≤ 13` and any nonempty text, `topKSum M k + bottomKSum M k ≤ 1`. -/
theorem topKSum_add_bottomKSum_le_one {N k : ℕ} (hN : 0 < N) (hk : k ≤ 13)
    (M : Fin N → ZMod 26) :
    topKSum M k + bottomKSum M k ≤ 1 := by
  rw [topKSum, bottomKSum, ← sum_sortedRelFreq hN M]
  have hdisj :
      Disjoint (Finset.univ.filter (fun i : Fin 26 ↦ 26 - k ≤ i.1))
        (Finset.univ.filter (fun i : Fin 26 ↦ i.1 < k)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  rw [← Finset.sum_union hdisj]
  exact Finset.sum_le_univ_sum_of_nonneg (sortedRelFreq_nonneg M)

/-- `topKSum` is invariant under monoalphabetic substitutions. -/
theorem topKSum_comp_equiv {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26) (k : ℕ) :
    topKSum (σ ∘ M) k = topKSum M k := by
  simp only [topKSum, sortedRelFreq_comp_equiv]

/-- `bottomKSum` is invariant under monoalphabetic substitutions. -/
theorem bottomKSum_comp_equiv {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26) (k : ℕ) :
    bottomKSum (σ ∘ M) k = bottomKSum M k := by
  simp only [bottomKSum, sortedRelFreq_comp_equiv]

/-- If a nonempty text has length `N ≤ k ≤ 26`, then `topKSum M k = 1` because at most `k`
distinct letters occur in `M`. -/
theorem topKSum_eq_one_of_le {N k : ℕ} (hN0 : 0 < N) (hNk : N ≤ k) (hk26 : k ≤ 26)
    (M : Fin N → ZMod 26) :
    topKSum M k = 1 := by
  apply le_antisymm (topKSum_le_one hN0 M k)
  let img : Finset (ZMod 26) := Finset.univ.image M
  have himg_card : img.card ≤ k := by
    calc
      img.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
      _ = N := by simp
      _ ≤ k := hNk
  have huniv_card : k ≤ Fintype.card (ZMod 26) := by
    simpa [ZMod.card] using hk26
  obtain ⟨S, himg_sub, hS_card⟩ := Finset.exists_superset_card_eq himg_card huniv_card
  have hsumS : ∑ a ∈ S, relFreq M a = 1 := by
    rw [← sum_relFreq hN0 M]
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha_not ↦ ?_
    rw [relFreq_eq_div]
    have hzero : letterCount M a = 0 := by
      rw [letterCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hMi
      apply ha_not
      apply himg_sub
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hMi⟩
    simp [hzero]
  rw [← hsumS]
  exact sum_relFreq_le_topKSum M hk26 S hS_card

/-- The twist `diamond C = ∑_{i=14}^{26} c_i - ∑_{i=1}^{13} c_i` of the sample signature of a
text `M` (§2.3, `main.tex:144`, 0-indexed as `13 ≤ i` minus `i < 13`). -/
noncomputable def twist {N : ℕ} (M : Fin N → ZMod 26) : ℝ :=
  topKSum M 13 - bottomKSum M 13

/-- Variant of the twist formula computed using descending frequency order `sortedRelFreqDesc`,
formalizing the literal "most common" wording in `main.tex:144`. -/
noncomputable def twistDesc {N : ℕ} (M : Fin N → ZMod 26) : ℝ :=
  (∑ i : Fin 26 with 13 ≤ i.1, sortedRelFreqDesc M i) -
    (∑ i : Fin 26 with i.1 < 13, sortedRelFreqDesc M i)

/-- Ordering-convention note (`main.tex:144`): computing `∑_{i=14}^{26} c_i - ∑_{i=1}^{13} c_i`
in descending ("most common") order negates the ascending Barr–Simoson twist, giving
`twistDesc M = -twist M ≤ 0`. -/
theorem twistDesc_eq_neg_twist {N : ℕ} (M : Fin N → ZMod 26) :
    twistDesc M = -twist M := by
  have hrev_top :
      (∑ i : Fin 26 with 13 ≤ i.1, sortedRelFreqDesc M i) = bottomKSum M 13 := by
    rw [bottomKSum]
    refine Finset.sum_bij (fun i _ ↦ Fin.rev i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢
      omega
    · intro i₁ _ i₂ _ heq
      exact Fin.rev_injective heq
    · intro j hj
      refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
      omega
    · intro i _
      exact congrFun (sortedRelFreqDesc_eq_rev M) i
  have hrev_bot :
      (∑ i : Fin 26 with i.1 < 13, sortedRelFreqDesc M i) = topKSum M 13 := by
    rw [topKSum]
    refine Finset.sum_bij (fun i _ ↦ Fin.rev i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢
      omega
    · intro i₁ _ i₂ _ heq
      exact Fin.rev_injective heq
    · intro j hj
      refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
      omega
    · intro i _
      exact congrFun (sortedRelFreqDesc_eq_rev M) i
  rw [twistDesc, hrev_top, hrev_bot, twist]
  ring

/-- For any nonempty text, `twist M = 2 * topKSum M 13 - 1`. -/
theorem twist_eq_two_mul_top13_sub_one {N : ℕ} (hN : 0 < N) (M : Fin N → ZMod 26) :
    twist M = 2 * topKSum M 13 - 1 := by
  have hsplit : topKSum M 13 + bottomKSum M 13 = 1 := by
    rw [topKSum, bottomKSum, ← sum_sortedRelFreq hN M]
    have hdisj :
        Disjoint (Finset.univ.filter (fun i : Fin 26 ↦ 13 ≤ i.1))
          (Finset.univ.filter (fun i : Fin 26 ↦ i.1 < 13)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      omega
    rw [← Finset.sum_union hdisj]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [twist]
  linarith

/-- Variational lower bound on twist: for any 13-element subset `S ⊆ ZMod 26`,
`2 * (∑ a ∈ S, relFreq M a) - 1 ≤ twist M`. -/
theorem twist_ge_of_card_eq_13 {N : ℕ} (hN : 0 < N) (M : Fin N → ZMod 26)
    (S : Finset (ZMod 26)) (hS : S.card = 13) :
    2 * (∑ a ∈ S, relFreq M a) - 1 ≤ twist M := by
  rw [twist_eq_two_mul_top13_sub_one hN]
  have hle := sum_relFreq_le_topKSum M (by omega) S hS
  linarith

/-- The twist of any text is nonnegative (`0 ≤ diamond C`). -/
theorem twist_nonneg {N : ℕ} (M : Fin N → ZMod 26) : 0 ≤ twist M := by
  rw [twist, sub_nonneg, bottomKSum, topKSum]
  have hbij :
      (∑ i : Fin 26 with i.1 < 13, sortedRelFreq M i) =
        ∑ r : Fin 13, sortedRelFreq M ⟨r.1, by omega⟩ := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin 13 ↦ x.1) h)
    · intro r _
      exact ⟨⟨r.1, by omega⟩, by simp [r.2], Fin.ext rfl⟩
    · intro _ _; rfl
  have hbij2 :
      (∑ i : Fin 26 with 26 - 13 ≤ i.1, sortedRelFreq M i) =
        ∑ r : Fin 13, sortedRelFreq M ⟨r.1 + 13, by omega⟩ := by
    refine Finset.sum_bij
      (fun i hi ↦ ⟨i.1 - 13, by
        have := (Finset.mem_filter.mp hi).2
        omega⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv : i₁.1 - 13 = i₂.1 - 13 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨r.1 + 13, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      congr 1
      apply Fin.ext
      change i.1 = i.1 - 13 + 13
      omega
  rw [hbij, hbij2]
  refine Finset.sum_le_sum fun r _ ↦ monotone_sortedRelFreq M ?_
  exact Fin.mk_le_mk.mpr (by omega)

/-- Descending-order twist is always nonpositive (`main.tex:144` ordering note). -/
theorem twistDesc_nonpos {N : ℕ} (M : Fin N → ZMod 26) : twistDesc M ≤ 0 := by
  rw [twistDesc_eq_neg_twist]
  linarith [twist_nonneg M]

/-- For every nonempty text `M`, `twist M ≤ 1`. -/
theorem twist_le_one {N : ℕ} (hN : 0 < N) (M : Fin N → ZMod 26) : twist M ≤ 1 := by
  rw [twist_eq_two_mul_top13_sub_one hN]
  linarith [topKSum_le_one hN M 13]

/-- Short-text twist saturation: any nonempty text of length at most `13` has maximal twist
`diamond C = 1`. -/
theorem twist_eq_one_of_le_13 {N : ℕ} (hN0 : 0 < N) (hN13 : N ≤ 13) (M : Fin N → ZMod 26) :
    twist M = 1 := by
  rw [twist_eq_two_mul_top13_sub_one hN0, topKSum_eq_one_of_le hN0 hN13 (by omega)]
  norm_num

/-- A constant nonempty text has twist `1`. -/
theorem twist_const {N : ℕ} (hN : 0 < N) (c : ZMod 26) :
    twist (fun _ : Fin N ↦ c) = 1 := by
  apply le_antisymm (twist_le_one hN _)
  let S : Finset (ZMod 26) :=
    (Finset.univ.filter (fun a : ZMod 26 ↦ a.val < 13)).image (fun a ↦ a + c)
  have hS_card : S.card = 13 := by
    have hinj : Function.Injective (fun a : ZMod 26 ↦ a + c) := fun x y h ↦ add_right_cancel h
    rw [Finset.card_image_of_injective _ hinj]
    have hbij : (Finset.univ.filter (fun a : ZMod 26 ↦ a.val < 13)).card =
        (Finset.univ : Finset (Fin 13)).card := by
      refine Finset.card_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ by
          have hv : a₁.val = a₂.val := congrArg (fun x : Fin 13 ↦ x.1) h
          rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, hv])
        (fun r _ ↦ ⟨(r.1 : ZMod 26), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ZMod.val_natCast_of_lt (show r.1 < 26 by omega)]
          exact r.2, Fin.ext (ZMod.val_natCast_of_lt (show r.1 < 26 by omega))⟩)
    simpa using hbij
  have hc_mem : c ∈ S := by
    refine Finset.mem_image.mpr ⟨0, ?_, by simp⟩
    simp
  have hsum : ∑ a ∈ S, relFreq (fun _ : Fin N ↦ c) a = 1 := by
    rw [Finset.sum_eq_single c]
    · rw [relFreq_eq_div, letterCount_eq_card]
      have hNne : N ≠ 0 := Nat.ne_of_gt hN
      simp [hNne]
    · intro a _ hac
      rw [relFreq_eq_div, letterCount_eq_card]
      have hemp : Finset.univ.filter (fun _ : Fin N ↦ c = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro _ _
        exact Ne.symm hac
      simp [hemp]
    · intro hnot; exact (hnot hc_mem).elim
  have hge := twist_ge_of_card_eq_13 hN (fun _ : Fin N ↦ c) S hS_card
  linarith

/-- A perfectly uniform text (every letter in `ZMod 26` appears the same positive number of
times) has twist `0`. -/
theorem twist_eq_zero_of_uniform {N c : ℕ} (hc : 0 < c) (M : Fin N → ZMod 26)
    (hunif : ∀ a : ZMod 26, letterCount M a = c) :
    twist M = 0 := by
  have hN_eq : N = 26 * c := by
    have h := sum_letterCount M
    simp only [hunif, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at h
    exact h.symm
  have hN_pos : 0 < N := by omega
  have hconst : ∀ i : Fin 26, sortedRelFreq M i = (c : ℝ) / (N : ℝ) := by
    intro i
    change relFreq M (fin26EquivZMod26 (Tuple.sort _ i)) = (c : ℝ) / (N : ℝ)
    rw [relFreq_eq_div, hunif]
  rw [twist, topKSum, bottomKSum]
  have h1 : (∑ i : Fin 26 with 26 - 13 ≤ i.1, sortedRelFreq M i) = 13 * ((c : ℝ) / (N : ℝ)) := by
    have hcard : (Finset.univ.filter (fun i : Fin 26 ↦ 26 - 13 ≤ i.1)).card = 13 := by decide
    simp [hconst, hcard]
  have h2 : (∑ i : Fin 26 with i.1 < 13, sortedRelFreq M i) = 13 * ((c : ℝ) / (N : ℝ)) := by
    have hcard : (Finset.univ.filter (fun i : Fin 26 ↦ i.1 < 13)).card = 13 := by decide
    simp [hconst, hcard]
  rw [h1, h2, sub_self]

/-- An empty text (`N = 0`) has zero twist under Lean's `0 / 0 = 0` convention. -/
theorem twist_of_len_zero {N : ℕ} (hN : N = 0) (M : Fin N → ZMod 26) : twist M = 0 := by
  subst hN
  have hrel : ∀ a : ZMod 26, relFreq M a = 0 := by
    intro a
    rw [relFreq_eq_div, Nat.cast_zero, div_zero]
  have hsort : ∀ i : Fin 26, sortedRelFreq M i = 0 := fun i ↦ hrel _
  simp [twist, topKSum, bottomKSum, hsort]

/-- The twist is invariant under any monoalphabetic substitution `σ : Equiv.Perm (ZMod 26)`. -/
theorem twist_comp_equiv {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26) :
    twist (σ ∘ M) = twist M := by
  simp only [twist, topKSum, bottomKSum, sortedRelFreq_comp_equiv]

/-- The twist is invariant under monoalphabetic Caesar shifts. -/
theorem twist_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) :
    twist (caesarShift s M) = twist M := by
  rw [caesarShift_eq_comp_addRight]
  exact twist_comp_equiv _ M

/-- Definition 2.1 (`main.tex:150–153`): the twist index
`T(ℳ, m) = (100 / m) * ∑_{j=1}^{m} diamond C_j`. -/
noncomputable def twistIndex {N : ℕ} (M : Fin N → ZMod 26) (m : ℕ) : ℝ :=
  (100 / (m : ℝ)) * ∑ j : Fin m, twist (coset M m j)

/-- Summation formula for `twistIndex`. -/
theorem twistIndex_eq_avg {N : ℕ} (M : Fin N → ZMod 26) (m : ℕ) :
    twistIndex M m = (100 / (m : ℝ)) * ∑ j : Fin m, twist (coset M m j) := by
  rfl

/-- Definition 2.1 (`main.tex:150–153`): the twist algorithm selects `m ∈ S` maximizing
`T(ℳ, m)` over a finite candidate domain `S`. -/
def IsTwistMaximizer {N : ℕ} (M : Fin N → ZMod 26) (S : Finset ℕ) (m : ℕ) : Prop :=
  m ∈ S ∧ ∀ m' ∈ S, twistIndex M m' ≤ twistIndex M m

/-- Every nonempty finite candidate set `S` admits a twist-index maximizer. -/
theorem exists_isTwistMaximizer {N : ℕ} (M : Fin N → ZMod 26) {S : Finset ℕ}
    (hS : S.Nonempty) :
    ∃ m, IsTwistMaximizer M S m :=
  Finset.exists_max_image S (twistIndex M) hS

/-- The twist index is always nonnegative. -/
theorem twistIndex_nonneg {N : ℕ} (M : Fin N → ZMod 26) (m : ℕ) :
    0 ≤ twistIndex M m := by
  rw [twistIndex]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ twist_nonneg _)

/-- For `1 ≤ m ≤ N`, the twist index satisfies `T(ℳ, m) ≤ 100`. -/
theorem twistIndex_le_100 {N m : ℕ} (hm0 : 0 < m) (hmN : m ≤ N) (M : Fin N → ZMod 26) :
    twistIndex M m ≤ 100 := by
  rw [twistIndex]
  have hsum : ∑ j : Fin m, twist (coset M m j) ≤ (m : ℝ) := by
    calc
      ∑ j : Fin m, twist (coset M m j) ≤ ∑ _j : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ twist_le_one (cosetLen_pos_of_le hmN j) _
      _ = (m : ℝ) := by simp
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  calc
    (100 / (m : ℝ)) * ∑ j : Fin m, twist (coset M m j)
      ≤ (100 / (m : ℝ)) * (m : ℝ) := by gcongr
    _ = 100 := by field_simp [hm_pos.ne']

/-- When `m = 1`, `T(ℳ, 1) = 100 * twist M`. -/
theorem twistIndex_one {N : ℕ} (M : Fin N → ZMod 26) :
    twistIndex M 1 = 100 * twist M := by
  rw [twistIndex]
  simp only [Nat.cast_one, div_one, Fin.sum_univ_one]
  congr 1
  have hlen : cosetLen N 1 0 = N := cosetLen_one N 0
  have hrel : ∀ a : ZMod 26, relFreq (coset M 1 0) a = relFreq M a := by
    intro a
    rw [relFreq_eq_div, relFreq_eq_div, letterCount_coset_one, hlen]
  have hsort : sortedRelFreq (coset M 1 0) = sortedRelFreq M := by
    simp only [sortedRelFreq, hrel]
  simp only [twist, topKSum, bottomKSum, hsort]

/-- Vigenère invariance of the twist index at multiples of the key length:
if `k ∣ m`, then `T(vigenereEncrypt hk M key, m) = T(M, m)`. -/
theorem twistIndex_vigenereEncrypt_of_dvd {N k m : ℕ} (hk : 0 < k) (hkm : k ∣ m)
    (M : Fin N → ZMod 26) (key : Fin k → ZMod 26) :
    twistIndex (vigenereEncrypt hk M key) m = twistIndex M m := by
  simp only [twistIndex]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coset_vigenereEncrypt_of_dvd hk hkm]
  exact twist_caesarShift _ _

/-- Caesar-shift invariance of the twist index for all `m`. -/
theorem twistIndex_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) (m : ℕ) :
    twistIndex (caesarShift s M) m = twistIndex M m := by
  simp only [twistIndex]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coset_caesarShift]
  exact twist_caesarShift s _

/-- Sharp twist saturation threshold: whenever `0 < m ≤ N` and `N ≤ 13 * m`, every coset has
length between `1` and `13`, so `T(ℳ, m) = 100`. -/
theorem twistIndex_eq_100_of_le_mul_13 {N m : ℕ} (hm0 : 0 < m) (hmN : m ≤ N)
    (hN13 : N ≤ 13 * m) (M : Fin N → ZMod 26) :
    twistIndex M m = 100 := by
  rw [twistIndex]
  have hcoset : ∀ j : Fin m, twist (coset M m j) = 1 := fun j ↦
    twist_eq_one_of_le_13 (cosetLen_pos_of_le hmN j) (cosetLen_le_of_le_mul hN13 j) _
  simp only [hcoset, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm0)
  field_simp [hm_ne]

/-- Saturation claim (`main.tex:171`): writing `N = 12q + r` with `q = N / 12`, for every
`q < m ≤ N` we have `T(ℳ, m) = 100`. -/
theorem twistIndex_eq_100_of_gt_quot12 {N m : ℕ} (hq : N / 12 < m) (hmN : m ≤ N)
    (M : Fin N → ZMod 26) :
    twistIndex M m = 100 := by
  have hm0 : 0 < m := by omega
  have hN13 : N ≤ 13 * m := by omega
  exact twistIndex_eq_100_of_le_mul_13 hm0 hmN hN13 M

/-- Divisible multiple-monotonicity theorem (`main.tex:155,441`, citing `[PaKiChYu2020]` and
`[MYPC2023]`): whenever `0 < m`, `0 < lam`, and `(lam * m) ∣ N`, refining `m`-cosets into
`(lam * m)`-cosets cannot decrease the twist index: `T(ℳ, m) ≤ T(ℳ, lam * m)`. -/
theorem twistIndex_le_mul_of_dvd {N m lam : ℕ} (hm : 0 < m) (hlam : 0 < lam)
    (hdvd : lam * m ∣ N) (M : Fin N → ZMod 26) :
    twistIndex M m ≤ twistIndex M (lam * m) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : ∀ k : ℕ, twistIndex M k = 0 := by
      intro k
      have hlen0 : ∀ j : Fin k, cosetLen 0 k j = 0 := by
        intro j
        by_contra hne
        have hpos : 0 < cosetLen 0 k j := Nat.pos_of_ne_zero hne
        have := coset_index_lt hpos
        omega
      have hrel0 : ∀ (j : Fin k) (a : ZMod 26), relFreq (coset M k j) a = 0 := by
        intro j a
        have hden : ((cosetLen 0 k j : ℕ) : ℝ) = 0 := by exact_mod_cast hlen0 j
        rw [relFreq_eq_div, hden, div_zero]
      have hsort0 : ∀ (j : Fin k) (i : Fin 26), sortedRelFreq (coset M k j) i = 0 := by
        intro j i
        exact hrel0 j _
      simp [twistIndex, twist, topKSum, bottomKSum, hsort0]
    rw [h0 m, h0 (lam * m)]
  · have hlm_le : lam * m ≤ N := Nat.le_of_dvd hN hdvd
    have hm_le : m ≤ N := le_trans (Nat.le_mul_of_pos_left m hlam) hlm_le
    have hcoset_le : ∀ j : Fin m,
        twist (coset M m j) ≤
          (1 / (lam : ℝ)) *
            ∑ r : Fin lam,
              twist (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) := by
      intro j
      obtain ⟨S, hS_card, hS_eq⟩ := exists_topK_finset (coset M m j) (by omega : 13 ≤ 26)
      have htop_le :
          topKSum (coset M m j) 13 ≤
            (1 / (lam : ℝ)) *
              ∑ r : Fin lam,
                topKSum (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) 13 := by
        rw [← hS_eq]
        have havg :
            ∑ a ∈ S, relFreq (coset M m j) a =
              (1 / (lam : ℝ)) *
                ∑ r : Fin lam,
                  ∑ a ∈ S,
                    relFreq (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) a := by
          calc
            ∑ a ∈ S, relFreq (coset M m j) a
              = ∑ a ∈ S,
                  ((1 / (lam : ℝ)) *
                    ∑ r : Fin lam,
                      relFreq (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) a) :=
                Finset.sum_congr rfl fun a _ ↦
                  relFreq_coset_eq_avg_subcosets hN hm hlam hdvd M j a
            _ = (1 / (lam : ℝ)) *
                  ∑ a ∈ S,
                    ∑ r : Fin lam,
                      relFreq (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) a := by
                rw [← Finset.mul_sum]
            _ = (1 / (lam : ℝ)) *
                  ∑ r : Fin lam,
                    ∑ a ∈ S,
                      relFreq (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) a := by
                rw [Finset.sum_comm]
        rw [havg]
        have hlam_nonneg : (0 : ℝ) ≤ 1 / (lam : ℝ) := by positivity
        refine mul_le_mul_of_nonneg_left ?_ hlam_nonneg
        exact Finset.sum_le_sum fun r _ ↦ sum_relFreq_le_topKSum _ (by omega) S hS_card
      rw [twist_eq_two_mul_top13_sub_one (cosetLen_pos_of_le hm_le j)]
      have hrhs :
          (1 / (lam : ℝ)) *
              ∑ r : Fin lam,
                twist (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) =
            2 * ((1 / (lam : ℝ)) *
              ∑ r : Fin lam,
                topKSum (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) 13) - 1 := by
        have hrew :
            (∑ r : Fin lam,
                twist (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩)) =
              ∑ r : Fin lam,
                (2 * topKSum (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) 13 -
                  1) :=
          Finset.sum_congr rfl fun r _ ↦
            twist_eq_two_mul_top13_sub_one (cosetLen_pos_of_le hlm_le _) _
        rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hlam_ne : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlam)
        field_simp [hlam_ne]
      rw [hrhs]
      linarith
    -- Re-index the double sum over `Fin m × Fin lam` as a single sum over `Fin (lam * m)`.
    let eIdx : Fin m × Fin lam ≃ Fin (lam * m) :=
      { toFun := fun p ↦ ⟨p.1.1 + p.2.1 * m, by nlinarith [p.1.2, p.2.2]⟩
        invFun := fun k ↦ (⟨k.1 % m, Nat.mod_lt k.1 hm⟩, ⟨k.1 / m, Nat.div_lt_of_lt_mul (by
          have hk := k.2; nlinarith)⟩)
        left_inv := fun ⟨j, r⟩ ↦ by
          apply Prod.ext
          · apply Fin.ext
            simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
          · apply Fin.ext
            simp [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2]
        right_inv := fun k ↦ by
          apply Fin.ext
          change k.1 % m + (k.1 / m) * m = k.1
          have := Nat.div_add_mod k.1 m
          linarith }
    have hsum_eq :
        (∑ j : Fin m,
            ∑ r : Fin lam,
              twist (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩)) =
          ∑ k : Fin (lam * m), twist (coset M (lam * m) k) := by
      rw [← Fintype.sum_prod_type']
      exact Equiv.sum_comp eIdx (fun k ↦ twist (coset M (lam * m) k))
    have hsum_le :
        ∑ j : Fin m, twist (coset M m j) ≤
          (1 / (lam : ℝ)) * ∑ k : Fin (lam * m), twist (coset M (lam * m) k) := by
      calc
        ∑ j : Fin m, twist (coset M m j)
          ≤ ∑ j : Fin m,
              ((1 / (lam : ℝ)) *
                ∑ r : Fin lam,
                  twist (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩)) :=
            Finset.sum_le_sum fun j _ ↦ hcoset_le j
        _ = (1 / (lam : ℝ)) *
              ∑ j : Fin m,
                ∑ r : Fin lam,
                  twist (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) := by
            rw [← Finset.mul_sum]
        _ = (1 / (lam : ℝ)) * ∑ k : Fin (lam * m), twist (coset M (lam * m) k) := by
            rw [hsum_eq]
    rw [twistIndex, twistIndex]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hlam_ne : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlam)
    have hcoef : (100 / (m : ℝ)) * (1 / (lam : ℝ)) = 100 / ((lam * m : ℕ) : ℝ) := by
      push_cast
      field_simp [hm_ne, hlam_ne]
    calc
      (100 / (m : ℝ)) * ∑ j : Fin m, twist (coset M m j)
        ≤ (100 / (m : ℝ)) *
            ((1 / (lam : ℝ)) * ∑ k : Fin (lam * m), twist (coset M (lam * m) k)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((100 / (m : ℝ)) * (1 / (lam : ℝ))) *
            ∑ k : Fin (lam * m), twist (coset M (lam * m) k) := by ring
      _ = (100 / ((lam * m : ℕ) : ℝ)) *
            ∑ k : Fin (lam * m), twist (coset M (lam * m) k) := by rw [hcoef]

/-- Explicit counterexample family of length `m * (52 * r + 1)` demonstrating that the
unconditional inequality `T(ℳ, m) ≤ T(ℳ, 2m)` (`main.tex:441`) fails when `2m ∤ N`. -/
private def twistMonoCounterexample (m r : ℕ) : Fin (m * (52 * r + 1)) → ZMod 26 :=
  fun i ↦
    let q := i.1 / m
    if q % 2 = 0 then (0 : ZMod 26) else ((q / 2 : ℕ) : ZMod 26)

/-- Infinite counterexample family (`main.tex:441`): for every `m > 0` and `r > 0`, there exists
a text `M` of length `N = m * (52 * r + 1)` satisfying
`T(M, 2m) = 50 < 100 * (26 * r + 1) / (52 * r + 1) ≤ T(M, m)`, refuting `T(M, m) ≤ T(M, 2m)`
without the divisibility condition `2m ∣ N`. -/
theorem twistIndex_mul_counterexample_family {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    ∃ M : Fin (m * (52 * r + 1)) → ZMod 26,
      twistIndex M (2 * m) < twistIndex M m := by
  refine ⟨twistMonoCounterexample m r, ?_⟩
  let M := twistMonoCounterexample m r
  have hN_pos : 0 < m * (52 * r + 1) := Nat.mul_pos hm (by omega)
  have h2m_pos : 0 < 2 * m := by omega
  -- Step 1: Compute `twistIndex M (2 * m) = 50`.
  have hcoset_2m_even : ∀ j : Fin (2 * m), j.1 < m →
      twist (coset M (2 * m) j) = 1 := by
    intro j hj
    have hlen : cosetLen (m * (52 * r + 1)) (2 * m) j = 26 * r + 1 := by
      apply le_antisymm
      · refine cosetLen_le_of_le_mul ?_ j
        nlinarith
      · have hlt : 26 * r < cosetLen (m * (52 * r + 1)) (2 * m) j := by
          rw [lt_cosetLen_iff]
          nlinarith
        omega
    have hconst : coset M (2 * m) j = fun _ ↦ (0 : ZMod 26) := by
      funext t
      simp only [coset_apply, M, twistMonoCounterexample]
      have hdiv : (j.1 + t.1 * (2 * m)) / m = 2 * t.1 := by
        rw [show j.1 + t.1 * (2 * m) = j.1 + (2 * t.1) * m by ring,
          Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, zero_add]
      simp [hdiv]
    rw [hconst]
    exact twist_const (by rw [hlen]; omega) 0
  have hcoset_2m_odd : ∀ j : Fin (2 * m), m ≤ j.1 →
      twist (coset M (2 * m) j) = 0 := by
    intro j hj
    have hlen : cosetLen (m * (52 * r + 1)) (2 * m) j = 26 * r := by
      apply le_antisymm
      · by_contra hlt
        have hgt : 26 * r < cosetLen (m * (52 * r + 1)) (2 * m) j := Nat.lt_of_not_ge hlt
        have hidx := coset_index_lt hgt
        nlinarith [j.2]
      · have hlt : 26 * r - 1 < cosetLen (m * (52 * r + 1)) (2 * m) j := by
          rw [lt_cosetLen_iff]
          have h1 : (26 * r - 1) * (2 * m) + 2 * m = (52 * r) * m := by
            have := Nat.sub_add_cancel (show 1 ≤ 26 * r by omega)
            nlinarith
          nlinarith [j.2]
        omega
    refine twist_eq_zero_of_uniform hr (coset M (2 * m) j) fun a ↦ ?_
    rw [letterCount_eq_card]
    have hbij :
        (Finset.univ.filter (fun t : Fin (cosetLen (m * (52 * r + 1)) (2 * m) j) ↦
            coset M (2 * m) j t = a)).card =
          (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij
        (fun t _ ↦ ⟨t.1 / 26, by
          have ht : t.1 < 26 * r := hlen ▸ t.2
          omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          have hv : t₁.1 / 26 = t₂.1 / 26 := congrArg Fin.val heq
          have hval : ∀ t : Fin (cosetLen (m * (52 * r + 1)) (2 * m) j),
              coset M (2 * m) j t = ((t.1 : ℕ) : ZMod 26) := by
            intro t
            simp only [coset_apply, M, twistMonoCounterexample]
            have hdiv : (j.1 + t.1 * (2 * m)) / m = 2 * t.1 + 1 := by
              have hsub : j.1 - m < m := by omega
              rw [show j.1 + t.1 * (2 * m) = (j.1 - m) + (2 * t.1 + 1) * m by
                have := Nat.sub_add_cancel hj; nlinarith,
                Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hsub, zero_add]
            have hmod : (2 * t.1 + 1) % 2 = 1 := by omega
            have hhalf : (2 * t.1 + 1) / 2 = t.1 := by omega
            simp [hdiv, hmod, hhalf]
          have h1 : ((t₁.1 : ℕ) : ZMod 26) = a := by
            rw [← hval t₁]
            exact (Finset.mem_filter.mp ht₁).2
          have h2 : ((t₂.1 : ℕ) : ZMod 26) = a := by
            rw [← hval t₂]
            exact (Finset.mem_filter.mp ht₂).2
          have hmod1 : t₁.1 % 26 = a.val := by
            rw [← h1, ZMod.val_natCast]
          have hmod2 : t₂.1 % 26 = a.val := by
            rw [← h2, ZMod.val_natCast]
          apply Fin.ext
          have hd1 := Nat.div_add_mod t₁.1 26
          have hd2 := Nat.div_add_mod t₂.1 26
          omega)
        (fun u _ ↦ by
          have hlt : a.val + 26 * u.1 < cosetLen (m * (52 * r + 1)) (2 * m) j := by
            rw [hlen]
            have := a.val_lt
            nlinarith [u.2]
          refine ⟨⟨a.val + 26 * u.1, hlt⟩, ?_, Fin.ext (by
            have := a.val_lt
            change (a.val + 26 * u.1) / 26 = u.1
            omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, coset_apply, M,
            twistMonoCounterexample]
          have hdiv : (j.1 + (a.val + 26 * u.1) * (2 * m)) / m = 2 * (a.val + 26 * u.1) + 1 := by
            have hsub : j.1 - m < m := by omega
            rw [show j.1 + (a.val + 26 * u.1) * (2 * m) =
                (j.1 - m) + (2 * (a.val + 26 * u.1) + 1) * m by
              have := Nat.sub_add_cancel hj; nlinarith,
              Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hsub, zero_add]
          have hmod : (2 * (a.val + 26 * u.1) + 1) % 2 = 1 := by omega
          have hhalf : (2 * (a.val + 26 * u.1) + 1) / 2 = a.val + 26 * u.1 := by omega
          simp only [hdiv, hmod, one_ne_zero, ↓reduceIte, hhalf]
          have h26 : (26 : ZMod 26) = 0 := by decide
          push_cast
          simp [h26])
    simpa using hbij
  have hT_2m : twistIndex M (2 * m) = 50 := by
    rw [twistIndex]
    have hsplit :
        (∑ j : Fin (2 * m), twist (coset M (2 * m) j)) = (m : ℝ) := by
      have hterm :
          (∑ j : Fin (2 * m), twist (coset M (2 * m) j)) =
            ∑ j : Fin (2 * m), (if j.1 < m then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · exact hcoset_2m_even j hj
        · exact hcoset_2m_odd j (Nat.le_of_not_lt hj)
      rw [hterm, Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun j : Fin (2 * m) ↦ j.1 < m)).card = m := by
        have hbij :
            (Finset.univ.filter (fun j : Fin (2 * m) ↦ j.1 < m)).card =
              (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (fun x : Fin m ↦ x.1) h))
            (fun i _ ↦ ⟨⟨i.1, by omega⟩, by simp [i.2], Fin.ext rfl⟩)
        simpa using hbij
      rw [hcard]
    rw [hsplit]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    push_cast
    field_simp [hm_ne]
    ring
  -- Step 2: Lower-bound every `m`-coset twist by `(26 * r + 1) / (52 * r + 1) > 1 / 2`.
  have hcoset_m : ∀ j : Fin m,
      ((26 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ) ≤ twist (coset M m j) := by
    intro j
    have hlen : cosetLen (m * (52 * r + 1)) m j = 52 * r + 1 := by
      rw [cosetLen_eq_of_dvd (dvd_mul_right m _), Nat.mul_div_cancel_left _ hm]
    let S : Finset (ZMod 26) := Finset.univ.filter (fun a : ZMod 26 ↦ a.val < 13)
    have hS_card : S.card = 13 := by
      have hbij : S.card = (Finset.univ : Finset (Fin 13)).card := by
        refine Finset.card_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ _ a₂ _ h ↦ by
            have hv : a₁.val = a₂.val := congrArg (fun x : Fin 13 ↦ x.1) h
            rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, hv])
          (fun u _ ↦ ⟨(u.1 : ZMod 26), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
            rw [ZMod.val_natCast_of_lt (show u.1 < 26 by omega)]
            exact u.2, Fin.ext (ZMod.val_natCast_of_lt (show u.1 < 26 by omega))⟩)
      simpa using hbij
    -- Count occurrences of letters in `S` inside `coset M m j` via sub-coset additivity.
    have hcount_sub : ∀ a : ZMod 26,
        letterCount (coset M m j) a =
          letterCount (coset M (2 * m) ⟨j.1, by omega⟩) a +
            letterCount (coset M (2 * m) ⟨j.1 + m, by omega⟩) a := by
      intro a
      have h := sum_letterCount_subcosets (N := m * (52 * r + 1)) (m := m) (lam := 2)
        (by omega) M j a
      rw [Fin.sum_univ_two] at h
      have h0 : (⟨j.1 + (0 : Fin 2).1 * m, by simp; omega⟩ : Fin (2 * m)) =
          ⟨j.1, by omega⟩ := Fin.ext (by simp)
      have h1 : (⟨j.1 + (1 : Fin 2).1 * m, by simp; omega⟩ : Fin (2 * m)) =
          ⟨j.1 + m, by omega⟩ := Fin.ext (by simp)
      rw [h0, h1] at h
      exact h.symm
    have hcount_even_0 : letterCount (coset M (2 * m) ⟨j.1, by omega⟩) 0 = 26 * r + 1 := by
      have hlen0 : cosetLen (m * (52 * r + 1)) (2 * m) ⟨j.1, by omega⟩ = 26 * r + 1 := by
        apply le_antisymm
        · exact cosetLen_le_of_le_mul (by nlinarith) _
        · have hlt : 26 * r < cosetLen (m * (52 * r + 1)) (2 * m) ⟨j.1, by omega⟩ := by
            rw [lt_cosetLen_iff]
            change j.1 + 26 * r * (2 * m) < m * (52 * r + 1)
            nlinarith [j.2]
          omega
      rw [letterCount_eq_card]
      have hall : ∀ t : Fin (cosetLen (m * (52 * r + 1)) (2 * m) ⟨j.1, by omega⟩),
          coset M (2 * m) ⟨j.1, by omega⟩ t = 0 := by
        intro t
        simp only [coset_apply, M, twistMonoCounterexample]
        have hdiv : (j.1 + t.1 * (2 * m)) / m = 2 * t.1 := by
          rw [show j.1 + t.1 * (2 * m) = j.1 + (2 * t.1) * m by ring,
            Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
        simp [hdiv]
      simp [hall, hlen0]
    have hcount_odd_all : ∀ a : ZMod 26,
        letterCount (coset M (2 * m) ⟨j.1 + m, by omega⟩) a = r := by
      intro a
      have hlen1 : cosetLen (m * (52 * r + 1)) (2 * m) ⟨j.1 + m, by omega⟩ = 26 * r := by
        apply le_antisymm
        · by_contra hlt
          have hgt : 26 * r < cosetLen (m * (52 * r + 1)) (2 * m) ⟨j.1 + m, by omega⟩ :=
            Nat.lt_of_not_ge hlt
          have hidx := coset_index_lt hgt
          nlinarith [j.2]
        · have hlt : 26 * r - 1 < cosetLen (m * (52 * r + 1)) (2 * m) ⟨j.1 + m, by omega⟩ := by
            rw [lt_cosetLen_iff]
            have := Nat.sub_add_cancel (show 1 ≤ 26 * r by omega)
            nlinarith [j.2]
          omega
      rw [letterCount_eq_card]
      have hbij :
          (Finset.univ.filter (fun t : Fin (cosetLen (m * (52 * r + 1)) (2 * m)
                ⟨j.1 + m, by omega⟩) ↦
              coset M (2 * m) ⟨j.1 + m, by omega⟩ t = a)).card =
            (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij
          (fun t _ ↦ ⟨t.1 / 26, by
            have ht : t.1 < 26 * r := hlen1 ▸ t.2
            omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun t₁ ht₁ t₂ ht₂ heq ↦ by
            have hv : t₁.1 / 26 = t₂.1 / 26 := congrArg Fin.val heq
            have hval : ∀ t : Fin (cosetLen (m * (52 * r + 1)) (2 * m) ⟨j.1 + m, by omega⟩),
                coset M (2 * m) ⟨j.1 + m, by omega⟩ t = ((t.1 : ℕ) : ZMod 26) := by
              intro t
              simp only [coset_apply, M, twistMonoCounterexample]
              have hdiv : (j.1 + m + t.1 * (2 * m)) / m = 2 * t.1 + 1 := by
                rw [show j.1 + m + t.1 * (2 * m) = j.1 + (2 * t.1 + 1) * m by ring,
                  Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
              have hmod : (2 * t.1 + 1) % 2 = 1 := by omega
              have hhalf : (2 * t.1 + 1) / 2 = t.1 := by omega
              simp [hdiv, hmod, hhalf]
            have h1 : ((t₁.1 : ℕ) : ZMod 26) = a := by
              rw [← hval t₁]
              exact (Finset.mem_filter.mp ht₁).2
            have h2 : ((t₂.1 : ℕ) : ZMod 26) = a := by
              rw [← hval t₂]
              exact (Finset.mem_filter.mp ht₂).2
            have hmod1 : t₁.1 % 26 = a.val := by rw [← h1, ZMod.val_natCast]
            have hmod2 : t₂.1 % 26 = a.val := by rw [← h2, ZMod.val_natCast]
            apply Fin.ext
            have hd1 := Nat.div_add_mod t₁.1 26
            have hd2 := Nat.div_add_mod t₂.1 26
            omega)
          (fun u _ ↦ by
            have hlt : a.val + 26 * u.1 <
                cosetLen (m * (52 * r + 1)) (2 * m) ⟨j.1 + m, by omega⟩ := by
              rw [hlen1]
              have := a.val_lt
              nlinarith [u.2]
            refine ⟨⟨a.val + 26 * u.1, hlt⟩, ?_, Fin.ext (by
              have := a.val_lt
              change (a.val + 26 * u.1) / 26 = u.1
              omega)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, coset_apply, M,
              twistMonoCounterexample]
            have hdiv :
                (j.1 + m + (a.val + 26 * u.1) * (2 * m)) / m = 2 * (a.val + 26 * u.1) + 1 := by
              rw [show j.1 + m + (a.val + 26 * u.1) * (2 * m) =
                  j.1 + (2 * (a.val + 26 * u.1) + 1) * m by ring,
                Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
            have hmod : (2 * (a.val + 26 * u.1) + 1) % 2 = 1 := by omega
            have hhalf : (2 * (a.val + 26 * u.1) + 1) / 2 = a.val + 26 * u.1 := by omega
            simp only [hdiv, hmod, one_ne_zero, ↓reduceIte, hhalf]
            have h26 : (26 : ZMod 26) = 0 := by decide
            push_cast
            simp [h26])
      simpa using hbij
    have hsum_nat : 39 * r + 1 ≤ ∑ a ∈ S, letterCount (coset M m j) a := by
      have h0_mem : (0 : ZMod 26) ∈ S := by simp [S]
      have hsplit := Finset.add_sum_erase S (fun a ↦ letterCount (coset M m j) a) h0_mem
      have h0_ge : 26 * r + 1 + r ≤ letterCount (coset M m j) 0 := by
        rw [hcount_sub 0, hcount_even_0, hcount_odd_all 0]
      have herase_ge : 12 * r ≤ ∑ a ∈ S.erase 0, letterCount (coset M m j) a := by
        calc
          12 * r = ∑ _a ∈ S.erase 0, r := by
            simp [Finset.card_erase_of_mem h0_mem, hS_card]
          _ ≤ ∑ a ∈ S.erase 0, letterCount (coset M m j) a := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [hcount_sub a, hcount_odd_all a]
            omega
      omega
    have hsum_rel :
        ((39 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ) ≤
          ∑ a ∈ S, relFreq (coset M m j) a := by
      simp only [relFreq_eq_div, hlen, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hsum_nat
    have hge := twist_ge_of_card_eq_13 (by rw [hlen]; omega) (coset M m j) S hS_card
    have halg :
        ((26 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ) =
          2 * (((39 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ)) - 1 := by
      have hden : ((52 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hden]
      ring
    linarith
  have hT_m :
      100 * (((26 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ)) ≤ twistIndex M m := by
    rw [twistIndex]
    have hsum :
        (m : ℝ) * (((26 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ)) ≤
          ∑ j : Fin m, twist (coset M m j) := by
      calc
        (m : ℝ) * (((26 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ))
          = ∑ _j : Fin m, (((26 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ)) := by simp
        _ ≤ ∑ j : Fin m, twist (coset M m j) := Finset.sum_le_sum fun j _ ↦ hcoset_m j
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    calc
      100 * (((26 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ))
        = (100 / (m : ℝ)) *
            ((m : ℝ) * (((26 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ))) := by
          field_simp [hm_ne]
      _ ≤ (100 / (m : ℝ)) * ∑ j : Fin m, twist (coset M m j) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hstrict :
      (50 : ℝ) < 100 * (((26 * r + 1 : ℕ) : ℝ) / ((52 * r + 1 : ℕ) : ℝ)) := by
    have hden_pos : (0 : ℝ) < ((52 * r + 1 : ℕ) : ℝ) := by positivity
    rw [mul_div_assoc', lt_div_iff₀ hden_pos]
    push_cast
    linarith
  linarith

/-- Concrete small counterexample (`N = 53, m = 1, λ = 2`) showing `T(M, 2) < T(M, 1)`. -/
theorem twistIndex_mul_counterexample_small :
    ∃ M : Fin 53 → ZMod 26, twistIndex M 2 < twistIndex M 1 :=
  twistIndex_mul_counterexample_family (m := 1) (r := 1) (by omega) (by omega)

/-- Concrete counterexample inside the paper's experimental regime (`N = 315 ∈ [200, 500]`,
`m = 3 ∈ [3, 25]`, `λ = 2`) showing `T(M, 6) < T(M, 3)`. -/
theorem twistIndex_mul_counterexample_paper_regime :
    ∃ M : Fin 315 → ZMod 26, twistIndex M 6 < twistIndex M 3 :=
  twistIndex_mul_counterexample_family (m := 3) (r := 2) (by omega) (by omega)

/-- Definition 2.2 (`main.tex:158–161`): the twist⁺ index
`T⁺(ℳ, m) = T(ℳ, m) - (1 / (m - 1)) * ∑_{μ=1}^{m-1} T(ℳ, μ)`. -/
noncomputable def twistPlusIndex {N : ℕ} (M : Fin N → ZMod 26) (m : ℕ) : ℝ :=
  twistIndex M m - (1 / ((m : ℝ) - 1)) * ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ

/-- Definition 2.2 (`main.tex:158–161`): the twist⁺ algorithm maximizes `T⁺(ℳ, m)` over a
candidate domain `S`. -/
def IsTwistPlusMaximizer {N : ℕ} (M : Fin N → ZMod 26) (S : Finset ℕ) (m : ℕ) : Prop :=
  m ∈ S ∧ ∀ m' ∈ S, twistPlusIndex M m' ≤ twistPlusIndex M m

/-- Every nonempty finite candidate set `S` admits a twist⁺-index maximizer. -/
theorem exists_isTwistPlusMaximizer {N : ℕ} (M : Fin N → ZMod 26) {S : Finset ℕ}
    (hS : S.Nonempty) :
    ∃ m, IsTwistPlusMaximizer M S m :=
  Finset.exists_max_image S (twistPlusIndex M) hS

/-- Upper bound on the twist⁺ index: for `2 ≤ m ≤ N`, `T⁺(ℳ, m) ≤ 100`. -/
theorem twistPlusIndex_le_100 {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) (M : Fin N → ZMod 26) :
    twistPlusIndex M m ≤ 100 := by
  rw [twistPlusIndex]
  have hT := twistIndex_le_100 (by omega) hmN M
  have havg : 0 ≤ (1 / ((m : ℝ) - 1)) * ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ := by
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ ↦ twistIndex_nonneg M μ)
  linarith

/-- Lower bound on the twist⁺ index: for `2 ≤ m ≤ N`, `-100 ≤ T⁺(ℳ, m)`. -/
theorem twistPlusIndex_ge_neg_100 {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) (M : Fin N → ZMod 26) :
    -100 ≤ twistPlusIndex M m := by
  rw [twistPlusIndex]
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hcard : (Finset.Icc 1 (m - 1)).card = m - 1 := by simp
  have hsum_le : ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ ≤ ((m - 1 : ℕ) : ℝ) * 100 := by
    calc
      ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ
        ≤ ∑ _μ ∈ Finset.Icc 1 (m - 1), (100 : ℝ) := by
          refine Finset.sum_le_sum fun μ hμ ↦ ?_
          rw [Finset.mem_Icc] at hμ
          exact twistIndex_le_100 (by omega) (by omega) M
      _ = ((m - 1 : ℕ) : ℝ) * 100 := by simp [hcard]
  have havg_le :
      (1 / ((m : ℝ) - 1)) * ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ ≤ 100 := by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hsum_le
    calc
      (1 / ((m : ℝ) - 1)) * ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ
        ≤ (1 / ((m : ℝ) - 1)) * (((m : ℝ) - 1) * 100) := by gcongr
      _ = 100 := by field_simp [hm1_pos.ne']
  linarith [twistIndex_nonneg M m]

/-- Caesar-shift invariance of the twist⁺ index. -/
theorem twistPlusIndex_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) (m : ℕ) :
    twistPlusIndex (caesarShift s M) m = twistPlusIndex M m := by
  simp only [twistPlusIndex, twistIndex_caesarShift]

/-- On the saturated tail `q < m₁ ≤ m₂ ≤ N` (where `q = N / 12` and `2 ≤ m₁`), the twist⁺ index
is nonincreasing: `T⁺(ℳ, m₂) ≤ T⁺(ℳ, m₁)`. -/
theorem twistPlusIndex_antitone_on_saturated_tail {N m₁ m₂ : ℕ} (M : Fin N → ZMod 26)
    (hm1 : 2 ≤ m₁) (hq : N / 12 < m₁) (hle : m₁ ≤ m₂) (hm2 : m₂ ≤ N) :
    twistPlusIndex M m₂ ≤ twistPlusIndex M m₁ := by
  have hstep : ∀ m : ℕ, 2 ≤ m → N / 12 < m → m + 1 ≤ N →
      twistPlusIndex M (m + 1) ≤ twistPlusIndex M m := by
    intro m hm hqm hmN
    rw [twistPlusIndex, twistPlusIndex]
    have hTm : twistIndex M m = 100 := twistIndex_eq_100_of_gt_quot12 hqm (by omega) M
    have hTm1 : twistIndex M (m + 1) = 100 :=
      twistIndex_eq_100_of_gt_quot12 (by omega) hmN M
    rw [hTm, hTm1]
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hsum_step :
        ∑ μ ∈ Finset.Icc 1 (m + 1 - 1), twistIndex M μ =
          100 + ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ := by
      have heq : m + 1 - 1 = m := by omega
      rw [heq, hIcc, Finset.sum_insert hnot, hTm]
    rw [hsum_step]
    have hsum_le : ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ ≤ ((m : ℝ) - 1) * 100 := by
      have hcard : (Finset.Icc 1 (m - 1)).card = m - 1 := by simp
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      calc
        ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ
          ≤ ∑ _μ ∈ Finset.Icc 1 (m - 1), (100 : ℝ) := by
            refine Finset.sum_le_sum fun μ hμ ↦ ?_
            rw [Finset.mem_Icc] at hμ
            exact twistIndex_le_100 (by omega) (by omega) M
        _ = ((m : ℝ) - 1) * 100 := by simp [hcard, hcast]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hcast_succ : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
    rw [hcast_succ]
    suffices
        (1 / ((m : ℝ) - 1)) * ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ ≤
          (1 / (m : ℝ)) * (100 + ∑ μ ∈ Finset.Icc 1 (m - 1), twistIndex M μ) by
      linarith
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hm1_pos hm_pos]
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hnext := hstep (m₁ + d) (by omega) (by omega) (by omega)
    exact le_trans (by simpa [Nat.add_assoc] using hnext) hprev

/-- Definition 2.3 (`main.tex:165–169`): the twist⁺⁺ index
`T⁺⁺(ℳ, m) = T(ℳ, m) - (1 / 2) * (T(ℳ, m - 1) + T(ℳ, m + 1))`. -/
noncomputable def twistPlusPlusIndex {N : ℕ} (M : Fin N → ZMod 26) (m : ℕ) : ℝ :=
  twistIndex M m - (1 / 2) * (twistIndex M (m - 1) + twistIndex M (m + 1))

/-- Candidate domain `{2, …, q}` where `N = 12q + r` (`q = N / 12`) in Definition 2.3
(`main.tex:168`). -/
def twistPlusPlusDomain (N : ℕ) : Finset ℕ :=
  Finset.Icc 2 (N / 12)

/-- Membership characterization for `twistPlusPlusDomain`. -/
theorem mem_twistPlusPlusDomain_iff {N m : ℕ} :
    m ∈ twistPlusPlusDomain N ↔ 2 ≤ m ∧ m ≤ N / 12 := by
  simp [twistPlusPlusDomain]

/-- Definition 2.3 (`main.tex:165–169`): the twist⁺⁺ algorithm maximizes `T⁺⁺(ℳ, m)` over a
candidate domain `S ⊆ {2, …, q}`. -/
def IsTwistPlusPlusMaximizer {N : ℕ} (M : Fin N → ZMod 26) (S : Finset ℕ) (m : ℕ) : Prop :=
  S ⊆ twistPlusPlusDomain N ∧ m ∈ S ∧ ∀ m' ∈ S, twistPlusPlusIndex M m' ≤ twistPlusPlusIndex M m

/-- Every nonempty candidate subset `S ⊆ {2, …, N / 12}` admits a twist⁺⁺-index maximizer. -/
theorem exists_isTwistPlusPlusMaximizer {N : ℕ} (M : Fin N → ZMod 26) {S : Finset ℕ}
    (hsub : S ⊆ twistPlusPlusDomain N) (hS : S.Nonempty) :
    ∃ m, IsTwistPlusPlusMaximizer M S m := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S (twistPlusPlusIndex M) hS
  exact ⟨m, hsub, hm, hmax⟩

/-- Bounds on the twist⁺⁺ index: for `2 ≤ m` and `m + 1 ≤ N`, `-100 ≤ T⁺⁺(ℳ, m) ≤ 100`. -/
theorem twistPlusPlusIndex_bounds {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m + 1 ≤ N)
    (M : Fin N → ZMod 26) :
    -100 ≤ twistPlusPlusIndex M m ∧ twistPlusPlusIndex M m ≤ 100 := by
  rw [twistPlusPlusIndex]
  have h0 := twistIndex_nonneg M m
  have h1 := twistIndex_nonneg M (m - 1)
  have h2 := twistIndex_nonneg M (m + 1)
  have u0 := twistIndex_le_100 (m := m) (by omega) (by omega) M
  have u1 := twistIndex_le_100 (m := m - 1) (by omega) (by omega) M
  have u2 := twistIndex_le_100 (m := m + 1) (by omega) hmN M
  constructor <;> linarith

/-- Caesar-shift invariance of the twist⁺⁺ index. -/
theorem twistPlusPlusIndex_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) (m : ℕ) :
    twistPlusPlusIndex (caesarShift s M) m = twistPlusPlusIndex M m := by
  simp only [twistPlusPlusIndex, twistIndex_caesarShift]

/-- Tail vanishing of `T⁺⁺` (`main.tex:171`): for every `m > q + 1` (with `q = N / 12`) and
`m + 1 ≤ N`, all three neighboring twist indices saturate at `100`, so `T⁺⁺(ℳ, m) = 0`. -/
theorem twistPlusPlusIndex_eq_zero_of_gt_quot12_succ {N m : ℕ} (hq : N / 12 + 1 < m)
    (hmN : m + 1 ≤ N) (M : Fin N → ZMod 26) :
    twistPlusPlusIndex M m = 0 := by
  rw [twistPlusPlusIndex,
    twistIndex_eq_100_of_gt_quot12 (by omega) (by omega) M,
    twistIndex_eq_100_of_gt_quot12 (by omega) (by omega) M,
    twistIndex_eq_100_of_gt_quot12 (by omega) hmN M]
  norm_num

/-- Discrete second-difference telescoping identity for `T⁺⁺` over any interval `[a, b]` with
`1 ≤ a ≤ b`:
`∑_{m=a}^{b} T⁺⁺(ℳ, m) = (1 / 2) * (T(ℳ, a) - T(ℳ, a - 1) + T(ℳ, b) - T(ℳ, b + 1))`. -/
theorem sum_twistPlusPlusIndex_Icc {N a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (M : Fin N → ZMod 26) :
    ∑ m ∈ Finset.Icc a b, twistPlusPlusIndex M m =
      (1 / 2) * (twistIndex M a - twistIndex M (a - 1) +
        twistIndex M b - twistIndex M (b + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, twistPlusPlusIndex]
    ring
  | succ d ih =>
    have hIcc : Finset.Icc a (a + (d + 1)) = insert (a + d + 1) (Finset.Icc a (a + d)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : a + d + 1 ∉ Finset.Icc a (a + d) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
    rw [twistPlusPlusIndex]
    have hsub : a + d + 1 - 1 = a + d := by omega
    have hadd : a + (d + 1) = a + d + 1 := by omega
    rw [hsub, hadd]
    ring

end Papers.arxiv_2312_09956
