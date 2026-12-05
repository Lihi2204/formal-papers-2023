module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo González Robert, Mumtaz Hussain,
   Nikita Shulga, Hiroki Takahasi, "Restricted slowly growing digits for infinite iterated
   function systems", arXiv:2312.17388, https://arxiv.org/abs/2312.17388. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2312_17388.Defs

import Papers.arxiv_2312_17388.CantorLowerBound
import Papers.arxiv_2312_17388.InfiniteIFS

/-!
# Exact Hausdorff Dimension of Single-Digit Slowly Growing Sets

This module proves the Hausdorff dimension lower bound and exact dimension formula for
single-digit slowly growing sets `Dynamics.slowlyGrowingDigitSet f D φ` and divergent digit sets
`Dynamics.divergentDigitSet f D` under `[IsXiRegularIFS f ξ]` and `[IsBoundedDistortionIFS f]`,
via a unified `m ≥ 1` Cantor subtree construction and the nested Cantor lower bound
`Dynamics.le_dimH_cantorLimitSet_of_forall_dist`.

## Main declarations

- `Dynamics.le_dimH_slowlyGrowingDigitSet`: Hausdorff dimension lower bound
  `ENNReal.ofReal (convergenceExponent D ξ) ≤ dimH (slowlyGrowingDigitSet f D φ)` for every
  infinite `D ⊆ ℕ+` and `φ : ℕ+ → ℝ` with `minDigit D ≤ φ n` and `φ n → ∞`.
- `Dynamics.dimH_slowlyGrowingDigitSet`: exact Hausdorff dimension
  `dimH (slowlyGrowingDigitSet f D φ) = ENNReal.ofReal (convergenceExponent D ξ)`.
- `Dynamics.dimH_divergentDigitSet`: Cao–Wang–Wu exact dimension formula
  `dimH (divergentDigitSet f D) = ENNReal.ofReal (convergenceExponent D ξ)` for infinite `D ⊆ ℕ+`.

## Source correspondence

In `main.tex`:
- Section 1.2, line 689 (Cao–Wang–Wu exact dimension
  `\hdim \E(\bff, D) = s_0(D; \boldsymbol{\xi})`): `Dynamics.dimH_divergentDigitSet`.
- Section 1.2, lines 703–710: `Dynamics.le_dimH_slowlyGrowingDigitSet`,
  `Dynamics.dimH_slowlyGrowingDigitSet`.
- Section 3.1, lines 1119–1352: unified `m ≥ 1` even/odd
  interleaved `m`-digit Cantor subtree construction for `Dynamics.le_dimH_slowlyGrowingDigitSet`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Pure Analytic and Interval-Selection Helpers -/

section Helpers

private lemma real_finset_prod_rpow {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (t : ℝ) :
    (∏ i ∈ s, g i) ^ t = ∏ i ∈ s, g i ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hg a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma rpow_div_xi_rpow {c₁ ξb ε t : ℝ} (hc₁ : 0 ≤ c₁) (hξ : 0 < ξb) :
    (c₁ / ξb ^ (1 + ε)) ^ t = c₁ ^ t * (1 / ξb ^ (t * (1 + ε))) := by
  have hpow_nn : 0 ≤ ξb ^ (1 + ε) := Real.rpow_nonneg hξ.le (1 + ε)
  rw [Real.div_rpow hc₁ hpow_nn t, ← Real.rpow_mul hξ.le (1 + ε) t, mul_comm (1 + ε) t,
    mul_one_div]

private lemma interval_props_of_mem {ℐ : Finset (Set ℝ)}
    (hIcc : ∀ I ∈ ℐ, ∃ a b : ℝ, a < b ∧ I = Set.Icc a b) {I : Set ℝ} (hI : I ∈ ℐ) :
    I = Set.Icc (sInf I) (sSup I) ∧ sInf I < sSup I ∧
      interior I = Set.Ioo (sInf I) (sSup I) ∧ Metric.diam I = sSup I - sInf I := by
  obtain ⟨a, b, hab, rfl⟩ := hIcc I hI
  rw [csInf_Icc hab.le, csSup_Icc hab.le, interior_Icc, Real.diam_Icc hab.le]
  exact ⟨rfl, hab, rfl, rfl⟩

private lemma sInf_injOn_of_disjoint_interior (ℐ : Finset (Set ℝ))
    (hIcc : ∀ I ∈ ℐ, ∃ a b : ℝ, a < b ∧ I = Set.Icc a b)
    (hdisj : ∀ I ∈ ℐ, ∀ J ∈ ℐ, I ≠ J → Disjoint (interior I) (interior J)) :
    (ℐ : Set (Set ℝ)).InjOn sInf := by
  intro I hI J hJ hs
  by_contra hne
  obtain ⟨_, hltI, hintI, _⟩ := interval_props_of_mem hIcc hI
  obtain ⟨_, hltJ, hintJ, _⟩ := interval_props_of_mem hIcc hJ
  let a : ℝ := sInf I
  have haJ : sInf J = a := hs.symm
  let b : ℝ := min (sSup I) (sSup J)
  have hab : a < b := lt_min hltI (haJ ▸ hltJ)
  let m : ℝ := (a + b) / 2
  have hmI : m ∈ interior I := by
    rw [hintI]
    dsimp only [m, a]
    exact ⟨by linarith, (by linarith : (sInf I + b) / 2 < b).trans_le (min_le_left _ _)⟩
  have hmJ : m ∈ interior J := by
    rw [hintJ, haJ]
    dsimp only [m]
    exact ⟨by linarith, (by linarith : (a + b) / 2 < b).trans_le (min_le_right _ _)⟩
  exact Set.disjoint_left.mp (hdisj I hI J hJ hne) hmI hmJ

private lemma parity_finset_card_and_sep {M : ℕ} (hM : 4 ≤ M) (r : ℕ) (hr : r < 2) :
    let idxSet : Finset (Fin M) := Finset.univ.filter fun k ↦ k.1 % 2 = r
    2 ≤ idxSet.card ∧
      ∀ k₁ ∈ idxSet, ∀ k₂ ∈ idxSet, k₁ ≠ k₂ → k₁.1 + 2 ≤ k₂.1 ∨ k₂.1 + 2 ≤ k₁.1 := by
  intro idxSet
  refine ⟨?_, ?_⟩
  · let k₀ : Fin M := ⟨r, by omega⟩
    let k₂ : Fin M := ⟨r + 2, by omega⟩
    have hsub : ({k₀, k₂} : Finset (Fin M)) ⊆ idxSet := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [idxSet, k₀, k₂, Nat.mod_eq_of_lt hr]
    have hk₀₂ : k₀ ≠ k₂ := by simp [k₀, k₂, Fin.ext_iff]
    simpa [Finset.card_pair hk₀₂] using Finset.card_le_card hsub
  · intro k₁ hk₁ k₂ hk₂ hne
    have h1 : k₁.1 % 2 = r := (Finset.mem_filter.mp hk₁).2
    have h2 : k₂.1 % 2 = r := (Finset.mem_filter.mp hk₂).2
    have hval : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
    omega

private lemma exists_pairwiseDisjoint_half_of_disjoint_interior
    (ℐ : Finset (Set ℝ)) (hcard : 4 ≤ ℐ.card)
    (hIcc : ∀ I ∈ ℐ, ∃ a b : ℝ, a < b ∧ I = Set.Icc a b)
    (hdisj : ∀ I ∈ ℐ, ∀ J ∈ ℐ, I ≠ J → Disjoint (interior I) (interior J))
    (t : ℝ) :
    ∃ 𝒮 ⊆ ℐ,
      2 ≤ 𝒮.card ∧
      (𝒮 : Set (Set ℝ)).PairwiseDisjoint id ∧
      (∀ B ∈ 𝒮, ∀ C ∈ 𝒮, B ≠ C → ∃ M ∈ ℐ, ∀ x ∈ B, ∀ y ∈ C, Metric.diam M ≤ dist x y) ∧
      (∑ I ∈ ℐ, Metric.diam I ^ t) / 2 ≤ ∑ I ∈ 𝒮, Metric.diam I ^ t := by
  classical
  have hInj : (ℐ : Set (Set ℝ)).InjOn sInf := sInf_injOn_of_disjoint_interior ℐ hIcc hdisj
  let L : Finset ℝ := ℐ.image sInf
  have hL_card : L.card = ℐ.card := Finset.card_image_of_injOn hInj
  have h4L : 4 ≤ L.card := hL_card ▸ hcard
  let e : Fin L.card ↪o ℝ := L.orderEmbOfFin rfl
  have hex : ∀ k : Fin L.card, ∃ I ∈ ℐ, sInf I = e k := fun k ↦
    Finset.mem_image.mp (L.orderEmbOfFin_mem rfl k)
  let seq : Fin L.card → Set ℝ := fun k ↦ Classical.choose (hex k)
  have hseq_mem : ∀ k, seq k ∈ ℐ := fun k ↦ (Classical.choose_spec (hex k)).1
  have hseq_sInf : ∀ k, sInf (seq k) = e k := fun k ↦ (Classical.choose_spec (hex k)).2
  have hseq_inj : Function.Injective seq := fun k₁ k₂ h ↦ by
    apply e.injective
    rw [← hseq_sInf k₁, ← hseq_sInf k₂, h]
  have hseq_surj : ∀ I ∈ ℐ, ∃ k, seq k = I := by
    intro I hI
    have hrng : sInf I ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem sInf hI)
    obtain ⟨k, hk⟩ := hrng
    exact ⟨k, hInj (hseq_mem k) hI ((hseq_sInf k).trans hk)⟩
  have hseq_image : Finset.univ.image seq = ℐ := by
    ext I
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ hseq_mem k, hseq_surj I⟩
  have hseq_adj : ∀ (k : ℕ) (hk : k + 1 < L.card),
      sSup (seq ⟨k, by omega⟩) ≤ sInf (seq ⟨k + 1, hk⟩) := by
    intro k hk
    by_contra! hlt
    let k₁ : Fin L.card := ⟨k, by omega⟩
    let k₂ : Fin L.card := ⟨k + 1, hk⟩
    have hk_ne : k₁ ≠ k₂ := by simp [k₁, k₂, Fin.ext_iff]
    obtain ⟨_, _, hint₁, _⟩ := interval_props_of_mem hIcc (hseq_mem k₁)
    obtain ⟨_, hlt₂, hint₂, _⟩ := interval_props_of_mem hIcc (hseq_mem k₂)
    have hinf_lt : sInf (seq k₁) < sInf (seq k₂) := by
      rw [hseq_sInf k₁, hseq_sInf k₂]
      exact e.strictMono (by simp [k₁, k₂, Fin.lt_def])
    let b : ℝ := min (sSup (seq k₁)) (sSup (seq k₂))
    have hinf_b : sInf (seq k₂) < b := lt_min hlt hlt₂
    let m : ℝ := (sInf (seq k₂) + b) / 2
    have hm₁ : m ∈ interior (seq k₁) := by
      rw [hint₁]; dsimp only [m]
      exact ⟨hinf_lt.trans (by linarith),
        (by linarith : (sInf (seq k₂) + b) / 2 < b).trans_le (min_le_left _ _)⟩
    have hm₂ : m ∈ interior (seq k₂) := by
      rw [hint₂]; dsimp only [m]
      exact ⟨by linarith,
        (by linarith : (sInf (seq k₂) + b) / 2 < b).trans_le (min_le_right _ _)⟩
    exact Set.disjoint_left.mp
      (hdisj _ (hseq_mem k₁) _ (hseq_mem k₂) fun h ↦ hk_ne (hseq_inj h)) hm₁ hm₂
  have hseq_gap : ∀ {i j : Fin L.card} (hij : i.1 + 2 ≤ j.1), ∀ x ∈ seq i, ∀ y ∈ seq j,
      Metric.diam (seq ⟨i.1 + 1, (by omega : i.1 + 1 < j.1).trans j.2⟩) ≤ dist x y ∧ x < y := by
    intro i j hij x hx y hy
    have hj_lt : j.1 < L.card := j.2
    let mid : Fin L.card := ⟨i.1 + 1, by omega⟩
    let nxt : Fin L.card := ⟨i.1 + 2, by omega⟩
    obtain ⟨hIcc_i, _, _, _⟩ := interval_props_of_mem hIcc (hseq_mem i)
    obtain ⟨_, _, _, hdiam_mid⟩ := interval_props_of_mem hIcc (hseq_mem mid)
    obtain ⟨hIcc_j, _, _, _⟩ := interval_props_of_mem hIcc (hseq_mem j)
    have hx_le : x ≤ sSup (seq i) := (hIcc_i ▸ hx).2
    have hy_ge : sInf (seq j) ≤ y := (hIcc_j ▸ hy).1
    have h1 : sSup (seq i) ≤ sInf (seq mid) := hseq_adj i.1 (by omega)
    have h2 : sSup (seq mid) ≤ sInf (seq nxt) := hseq_adj (i.1 + 1) (by omega)
    have h3 : sInf (seq nxt) ≤ sInf (seq j) := by
      rw [hseq_sInf nxt, hseq_sInf j]
      exact e.monotone (by simp [nxt, Fin.le_def, hij])
    have hxy : x < y := by linarith
    refine ⟨?_, hxy⟩
    rw [hdiam_mid, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hxy)]
    linarith
  have hhalf : ∀ idxSet : Finset (Fin L.card),
      2 ≤ idxSet.card →
      (∀ k₁ ∈ idxSet, ∀ k₂ ∈ idxSet, k₁ ≠ k₂ → k₁.1 + 2 ≤ k₂.1 ∨ k₂.1 + 2 ≤ k₁.1) →
      idxSet.image seq ⊆ ℐ ∧ 2 ≤ (idxSet.image seq).card ∧
        ((idxSet.image seq : Finset (Set ℝ)) : Set (Set ℝ)).PairwiseDisjoint id ∧
        (∀ B ∈ idxSet.image seq, ∀ C ∈ idxSet.image seq, B ≠ C →
          ∃ M ∈ ℐ, ∀ x ∈ B, ∀ y ∈ C, Metric.diam M ≤ dist x y) := by
    intro idxSet hcard_idx hsep_idx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro I hI
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hI
      exact hseq_mem k
    · rwa [Finset.card_image_of_injective idxSet hseq_inj]
    · intro B hB C hC hBC
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC)
      rcases hsep_idx k₁ hk₁ k₂ hk₂ fun h ↦ hBC (congrArg seq h) with h12 | h21
      · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ (hseq_gap h12 x hx₁ x hx₂).2.false
      · exact Set.disjoint_right.mpr fun x hx₂ hx₁ ↦ (hseq_gap h21 x hx₂ x hx₁).2.false
    · intro B hB C hC hBC
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hC
      rcases hsep_idx k₁ hk₁ k₂ hk₂ fun h ↦ hBC (congrArg seq h) with h12 | h21
      · exact ⟨seq ⟨k₁.1 + 1, by omega⟩, hseq_mem _, fun x hx y hy ↦ (hseq_gap h12 x hx y hy).1⟩
      · refine ⟨seq ⟨k₂.1 + 1, by omega⟩, hseq_mem _, fun x hx y hy ↦ ?_⟩
        rw [dist_comm]
        exact (hseq_gap h21 y hy x hx).1
  let evens : Finset (Fin L.card) := Finset.univ.filter fun k ↦ k.1 % 2 = 0
  let odds : Finset (Fin L.card) := Finset.univ.filter fun k ↦ k.1 % 2 = 1
  obtain ⟨hevens_card, hevens_sep⟩ := parity_finset_card_and_sep h4L 0 (by decide)
  obtain ⟨hodds_card, hodds_sep⟩ := parity_finset_card_and_sep h4L 1 (by decide)
  have hsum_split : (∑ I ∈ evens.image seq, Metric.diam I ^ t) +
      (∑ I ∈ odds.image seq, Metric.diam I ^ t) = ∑ I ∈ ℐ, Metric.diam I ^ t := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hseq_inj h),
      Finset.sum_image (fun a _ b _ h ↦ hseq_inj h)]
    have hodds_eq : odds = Finset.univ.filter fun k : Fin L.card ↦ ¬ k.1 % 2 = 0 := by
      ext k; simp only [odds, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hodds_eq, Finset.sum_filter_add_sum_filter_not, ← hseq_image,
      Finset.sum_image (fun a _ b _ h ↦ hseq_inj h)]
  by_cases hle : ∑ I ∈ odds.image seq, Metric.diam I ^ t ≤
      ∑ I ∈ evens.image seq, Metric.diam I ^ t
  · obtain ⟨h1, h2, h3, h4⟩ := hhalf evens hevens_card hevens_sep
    exact ⟨evens.image seq, h1, h2, h3, h4, by linarith⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hhalf odds hodds_card hodds_sep
    exact ⟨odds.image seq, h1, h2, h3, h4, by linarith⟩

end Helpers

/-! ### Section 2: Unbounded Digit Layers and Switching Thresholds -/

section LayersAndThresholds

private lemma not_summable_tail_of_not_summable {D : Set ℕ+} {g : ℕ+ → ℝ}
    (hg : ∀ b, 0 ≤ g b) (hnot : ¬ Summable fun d : D ↦ g d.1) (j : ℕ) :
    ¬ Summable fun d : {b : ℕ+ | b ∈ D ∧ j + 1 ≤ (b : ℕ)} ↦ g d.1 := by
  classical
  let D_tail : Set ℕ+ := {b : ℕ+ | b ∈ D ∧ j + 1 ≤ (b : ℕ)}
  intro hsum_tail
  have hfin_head : (D \ D_tail).Finite := by
    refine ((Finset.range (j + 1)).finite_toSet.preimage PNat.coe_injective.injOn).subset ?_
    intro b hb
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_le, D_tail] at hb
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hb.2 hb.1))
  let F_head : Finset ℕ+ := hfin_head.toFinset
  apply hnot
  refine summable_of_sum_le (fun d ↦ hg d.1) (c := (∑' d : D_tail, g d.1) + ∑ b ∈ F_head, g b)
    fun S ↦ ?_
  let S_tail : Finset D := S.filter fun d ↦ j + 1 ≤ (d.1 : ℕ)
  let S_head : Finset D := S.filter fun d ↦ ¬ j + 1 ≤ (d.1 : ℕ)
  have hsplit : ∑ d ∈ S, g d.1 = (∑ d ∈ S_tail, g d.1) + ∑ d ∈ S_head, g d.1 :=
    (Finset.sum_filter_add_sum_filter_not S (fun d : D ↦ j + 1 ≤ (d.1 : ℕ)) fun d ↦ g d.1).symm
  let emb_tail : S_tail → D_tail := fun d ↦
    ⟨d.1.1, d.1.2, (Finset.mem_filter.mp d.2).2⟩
  have hinj_tail : Function.Injective emb_tail := fun a b h ↦
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  have hsum1 : ∑ d ∈ S_tail, g d.1 ≤ ∑' d : D_tail, g d.1 := by
    have heq1 : ∑ d ∈ S_tail, g d.1 = ∑ d ∈ Finset.univ.image emb_tail, g d.1 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj_tail h), ← Finset.sum_coe_sort S_tail]
    rw [heq1]
    exact hsum_tail.sum_le_tsum _ fun d _ ↦ hg d.1
  have hsum2 : ∑ d ∈ S_head, g d.1 ≤ ∑ b ∈ F_head, g b := by
    have hinj_head : Set.InjOn (fun d : D ↦ d.1) S_head := fun a _ b _ h ↦ Subtype.ext h
    have hsub_head : S_head.image (fun d : D ↦ d.1) ⊆ F_head := by
      intro b hb
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
      have hnot_le : ¬ j + 1 ≤ (d.1 : ℕ) := (Finset.mem_filter.mp hd).2
      exact hfin_head.mem_toFinset.mpr ⟨d.2, fun h ↦ hnot_le h.2⟩
    rw [← Finset.sum_image (f := g) hinj_head]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_head fun b _ _ ↦ hg b
  linarith

private lemma exists_digitLayer {D : Set ℕ+} (hD : D.Infinite) {ξ : ℕ+ → ℝ}
    (hξ : ∀ n : ℕ+, 0 < ξ n) {c₁ ε t B : ℝ} (hc₁ : 0 < c₁)
    (hnot : ¬ Summable fun d : D ↦ 1 / (ξ d.1) ^ (t * (1 + ε))) (j : ℕ) :
    ∃ F : Finset ℕ+, (F : Set ℕ+) ⊆ D ∧ (∀ b ∈ F, j + 1 ≤ (b : ℕ)) ∧
      4 ≤ F.card ∧ B ≤ ∑ b ∈ F, (c₁ / (ξ b) ^ (1 + ε)) ^ t := by
  classical
  let D_tail : Set ℕ+ := {b : ℕ+ | b ∈ D ∧ j + 1 ≤ (b : ℕ)}
  have hfin_head : (D \ D_tail).Finite := by
    refine ((Finset.range (j + 1)).finite_toSet.preimage PNat.coe_injective.injOn).subset ?_
    intro b hb
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_le, D_tail] at hb
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hb.2 hb.1))
  have hD_tail_inf : D_tail.Infinite := by
    have hdiff_eq : D \ (D \ D_tail) = D_tail := by
      ext b
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, D_tail]
      tauto
    exact hdiff_eq ▸ hD.sdiff hfin_head
  have hnot_tail : ¬ Summable fun d : D_tail ↦ 1 / (ξ d.1) ^ (t * (1 + ε)) :=
    not_summable_tail_of_not_summable
      (fun b ↦ div_nonneg zero_le_one (Real.rpow_nonneg (hξ b).le _)) hnot j
  let g : ℕ+ → ℝ := fun b ↦ (c₁ / (ξ b) ^ (1 + ε)) ^ t
  have hg_nn : ∀ b : ℕ+, 0 ≤ g b := fun b ↦
    Real.rpow_nonneg (div_nonneg hc₁.le (Real.rpow_nonneg (hξ b).le _)) t
  have hnot_g : ¬ Summable fun d : D_tail ↦ g d.1 := by
    intro hsum_g
    apply hnot_tail
    have hc₁_pos : 0 < c₁ ^ t := Real.rpow_pos_of_pos hc₁ t
    refine (hsum_g.mul_left (c₁ ^ t)⁻¹).congr fun d ↦ ?_
    change (c₁ ^ t)⁻¹ * g d.1 = 1 / (ξ d.1) ^ (t * (1 + ε))
    rw [show g d.1 = c₁ ^ t * (1 / (ξ d.1) ^ (t * (1 + ε))) from
      rpow_div_xi_rpow hc₁.le (hξ d.1), ← mul_assoc, inv_mul_cancel₀ hc₁_pos.ne', one_mul]
  have hunbdd : ∃ S₀ : Finset D_tail, B < ∑ d ∈ S₀, g d.1 := by
    by_contra! hle
    exact hnot_g (summable_of_sum_le (fun d ↦ hg_nn d.1) hle)
  obtain ⟨S₀, hS₀⟩ := hunbdd
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := hD_tail_inf.exists_subset_card_eq 4
  let F : Finset ℕ+ := S₀.image Subtype.val ∪ S₁
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with h0 | h1
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h0
      exact d.2.1
    · exact (hS₁_sub h1).1
  · intro b hb
    rcases Finset.mem_union.mp hb with h0 | h1
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h0
      exact d.2.2
    · exact (hS₁_sub h1).2
  · exact hS₁_card ▸ Finset.card_le_card Finset.subset_union_right
  · have hsum_eq : ∑ d ∈ S₀, g d.1 = ∑ b ∈ S₀.image Subtype.val, g b :=
      (Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)).symm
    exact hS₀.le.trans (hsum_eq.symm ▸
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun b _ _ ↦ hg_nn b)

private lemma exists_blockThreshold {m : ℕ+} {ρ c₁ ε κ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) (hc₁ : 0 < c₁) (hκ : 0 < κ)
    {φ : ℕ+ → ℝ} (hφ_lim : Tendsto φ atTop atTop) {ξ : ℕ+ → ℝ} (hξ : ∀ n : ℕ+, 0 < ξ n)
    (F : Finset ℕ+) (hF : F.Nonempty) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      (∀ k : ℕ+, (m : ℕ) * K < (k : ℕ) → ∀ b ∈ F, (b : ℝ) ≤ φ k) ∧
        ρ ^ (ε * (K : ℝ)) ≤ κ⁻¹ * (c₁ / (F.sup' hF fun b ↦ (ξ b) ^ (1 + ε))) ^ (m : ℕ) := by
  let U : ℝ := ((F.sup' hF fun b ↦ b : ℕ+) : ℝ)
  obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp hφ_lim U
  let ξMax : ℝ := F.sup' hF fun b ↦ (ξ b) ^ (1 + ε)
  have hξMax_pos : 0 < ξMax := by
    obtain ⟨b₀, hb₀⟩ := hF
    exact (Real.rpow_pos_of_pos (hξ b₀) _).trans_le (Finset.le_sup' (fun b ↦ (ξ b) ^ (1 + ε)) hb₀)
  let δ : ℝ := κ⁻¹ * (c₁ / ξMax) ^ (m : ℕ)
  have hδ_pos : 0 < δ := mul_pos (inv_pos.mpr hκ) (pow_pos (div_pos hc₁ hξMax_pos) (m : ℕ))
  have hρe_pos : 0 < ρ ^ ε := Real.rpow_pos_of_pos hρ0 ε
  have hρe_lt : ρ ^ ε < 1 := Real.rpow_lt_one hρ0.le hρ1 hε
  have htend : Tendsto (fun K : ℕ ↦ (ρ ^ ε) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρe_pos.le hρe_lt
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp htend) δ hδ_pos
  refine ⟨max (k₀ : ℕ) K₁, fun K hK ↦ ⟨?_, ?_⟩⟩
  · intro k hk b hb
    have hm1 : 1 ≤ (m : ℕ) := m.2
    have hK_le : (k₀ : ℕ) ≤ K := (le_max_left _ _).trans hK
    have hk₀_lt : (k₀ : ℕ) < (k : ℕ) :=
      lt_of_le_of_lt (hK_le.trans (Nat.le_mul_of_pos_left K hm1)) hk
    have hk₀_le : k₀ ≤ k := hk₀_lt.le
    have hb_le : b ≤ F.sup' hF fun b ↦ b := Finset.le_sup' (fun b : ℕ+ ↦ b) hb
    have hb_real : (b : ℝ) ≤ U := by
      dsimp only [U]
      exact_mod_cast (show (b : ℕ) ≤ ((F.sup' hF fun b ↦ b : ℕ+) : ℕ) from hb_le)
    exact hb_real.trans (hk₀ k hk₀_le)
  · have hK_lt := hK₁ K ((le_max_right _ _).trans hK)
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hρe_pos K)] at hK_lt
    have heq : ρ ^ (ε * (K : ℝ)) = (ρ ^ ε) ^ K := by
      rw [Real.rpow_mul hρ0.le, Real.rpow_natCast]
    exact heq ▸ hK_lt.le

private def blockThreshold (K₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 1 (K₀ 0)
  | j + 1 => max (blockThreshold K₀ j + 1) (K₀ (j + 1))

private lemma strictMono_blockThreshold (K₀ : ℕ → ℕ) : StrictMono (blockThreshold K₀) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma le_blockThreshold (K₀ : ℕ → ℕ) : ∀ j : ℕ, K₀ j ≤ blockThreshold K₀ j
  | 0 => le_max_right 1 (K₀ 0)
  | _ + 1 => le_max_right _ _

private lemma exists_blockStage {N : ℕ → ℕ} (hN : StrictMono N) (n : ℕ) :
    ∃ j : ℕ, N 0 + n < N (j + 1) := by
  refine ⟨N 0 + n, ?_⟩
  exact Nat.lt_of_succ_le (hN.id_le (N 0 + n + 1))

private noncomputable def blockStage (N : ℕ → ℕ) (hN : StrictMono N) (n : ℕ) : ℕ :=
  Nat.find (exists_blockStage hN n)

private lemma blockThreshold_blockStage_le {N : ℕ → ℕ} (hN : StrictMono N) (n : ℕ) :
    N (blockStage N hN n) ≤ N 0 + n := by
  classical
  cases h : blockStage N hN n with
  | zero => exact Nat.le_add_right (N 0) n
  | succ k =>
    have hmin := Nat.find_min (exists_blockStage hN n) (show k < blockStage N hN n by omega)
    omega

private lemma lt_blockThreshold_blockStage_succ {N : ℕ → ℕ} (hN : StrictMono N) (n : ℕ) :
    N 0 + n < N (blockStage N hN n + 1) :=
  Nat.find_spec (exists_blockStage hN n)

private lemma tendsto_blockStage {N : ℕ → ℕ} (hN : StrictMono N) :
    Tendsto (blockStage N hN) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro J
  refine ⟨N J, fun n hn ↦ ?_⟩
  have hlt : N J < N (blockStage N hN n + 1) :=
    (hn.trans (Nat.le_add_left n (N 0))).trans_lt (lt_blockThreshold_blockStage_succ hN n)
  exact Nat.lt_succ_iff.mp (hN.lt_iff_lt.mp hlt)

end LayersAndThresholds

/-! ### Section 3: Unified `m ≥ 1` Cantor Subtree Construction -/

section CantorSubtree

private def candWord (m : ℕ+) (S : Finset ℕ+) (u : List ℕ+)
    (w : Fin m → {b : ℕ+ // b ∈ S}) : List ℕ+ :=
  u ++ List.ofFn (fun q ↦ (w q).1)

private lemma candWord_injective (m : ℕ+) (S : Finset ℕ+) (u : List ℕ+) :
    Function.Injective (candWord m S u) := by
  intro w₁ w₂ h
  have h1 : List.ofFn (fun q ↦ (w₁ q).1) = List.ofFn (fun q ↦ (w₂ q).1) :=
    List.append_cancel_left h
  funext q
  have hq : (w₁ q).1 = (w₂ q).1 := by
    have hget := congrArg (fun l : List ℕ+ ↦ l[q.1]?) h1
    simpa only [List.getElem?_ofFn, q.2, ↓reduceDIte, Option.some.injEq] using hget
  exact Subtype.ext hq

private lemma length_candWord (m : ℕ+) (S : Finset ℕ+) (u : List ℕ+)
    (w : Fin m → {b : ℕ+ // b ∈ S}) :
    (candWord m S u w).length = u.length + (m : ℕ) := by
  simp [candWord]

private noncomputable def candWords (m : ℕ+) (S : Finset ℕ+) (u : List ℕ+) : Finset (List ℕ+) := by
  classical
  exact Finset.univ.image (candWord m S u)

private noncomputable def candIntervals (f : ℕ+ → ℝ → ℝ) (m : ℕ+) (S : Finset ℕ+)
    (u : List ℕ+) : Finset (Set ℝ) := by
  classical
  exact (candWords m S u).image (fun v ↦ ifsWord f v '' Set.Icc 0 1)

private lemma mem_candIntervals_iff {f : ℕ+ → ℝ → ℝ} {m : ℕ+} {S : Finset ℕ+} {u : List ℕ+}
    {I : Set ℝ} :
    I ∈ candIntervals f m S u ↔
      ∃ w : Fin m → {b : ℕ+ // b ∈ S}, ifsWord f (candWord m S u w) '' Set.Icc 0 1 = I := by
  classical
  simp only [candIntervals, candWords, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨candWord m S u w, ⟨w, rfl⟩, rfl⟩

private lemma cyl_injOn_equal_length {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] {L : ℕ} :
    Set.InjOn (fun v : List ℕ+ ↦ ifsWord f v '' Set.Icc 0 1) {v : List ℕ+ | v.length = L} := by
  intro v₁ hv₁ v₂ hv₂ heq
  by_contra hne
  obtain ⟨a, b, -, hab, -, hIcc₁, hIoo₁⟩ := IsInfiniteIFS.exists_Icc_Ioo_image_ifsWord (f := f) v₁
  obtain ⟨_, _, -, _, -, hIcc₂, hIoo₂⟩ := IsInfiniteIFS.exists_Icc_Ioo_image_ifsWord (f := f) v₂
  have hlen : v₁.length = v₂.length := hv₁.trans hv₂.symm
  have hdisj := IsInfiniteIFS.disjoint_image_Ioo_ifsWord (f := f) hlen hne
  have hint_eq : ifsWord f v₁ '' Set.Ioo 0 1 = ifsWord f v₂ '' Set.Ioo 0 1 := by
    have heq' : interior (ifsWord f v₁ '' Set.Icc 0 1) = interior (ifsWord f v₂ '' Set.Icc 0 1) :=
      congrArg interior heq
    rwa [hIcc₁, hIcc₂, interior_Icc, interior_Icc, ← hIoo₁, ← hIoo₂] at heq'
  let mid : ℝ := (a + b) / 2
  have hmid : mid ∈ ifsWord f v₁ '' Set.Ioo 0 1 := by
    rw [hIoo₁]
    dsimp only [mid]
    exact ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp hdisj hmid (hint_eq ▸ hmid)

private lemma cyl_candWord_injective {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] (m : ℕ+)
    (S : Finset ℕ+) (u : List ℕ+) :
    Function.Injective (fun w : Fin m → {b : ℕ+ // b ∈ S} ↦
      ifsWord f (candWord m S u w) '' Set.Icc 0 1) := by
  intro w₁ w₂ heq
  apply candWord_injective m S u
  exact cyl_injOn_equal_length (L := u.length + (m : ℕ))
    (length_candWord m S u w₁) (length_candWord m S u w₂) heq

private lemma four_le_card_candIntervals {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] (m : ℕ+)
    {S : Finset ℕ+} (hS : 4 ≤ S.card) (u : List ℕ+) :
    4 ≤ (candIntervals f m S u).card := by
  classical
  have himg : candIntervals f m S u =
      Finset.univ.image (fun w : Fin m → {b : ℕ+ // b ∈ S} ↦
        ifsWord f (candWord m S u w) '' Set.Icc 0 1) := by
    ext I
    simp [mem_candIntervals_iff]
  rw [himg, Finset.card_image_of_injective _ (cyl_candWord_injective m S u), Finset.card_univ,
    Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  exact (show 4 = 4 ^ 1 from (pow_one 4).symm) ▸
    (Nat.pow_le_pow_left hS 1).trans (Nat.pow_le_pow_right (by omega) m.2)

private lemma sum_candIntervals {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] (m : ℕ+)
    (S : Finset ℕ+) (u : List ℕ+) (g : Set ℝ → ℝ) :
    ∑ I ∈ candIntervals f m S u, g I =
      ∑ w : Fin m → {b : ℕ+ // b ∈ S}, g (ifsWord f (candWord m S u w) '' Set.Icc 0 1) := by
  classical
  have himg : candIntervals f m S u =
      Finset.univ.image (fun w : Fin m → {b : ℕ+ // b ∈ S} ↦
        ifsWord f (candWord m S u w) '' Set.Icc 0 1) := by
    ext I
    simp [mem_candIntervals_iff]
  rw [himg, Finset.sum_image (fun a _ b _ h ↦ cyl_candWord_injective m S u h)]

private lemma candIntervals_isIcc {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] (m : ℕ+)
    (S : Finset ℕ+) (u : List ℕ+) :
    ∀ I ∈ candIntervals f m S u, ∃ a b : ℝ, a < b ∧ I = Set.Icc a b := by
  intro I hI
  obtain ⟨w, rfl⟩ := mem_candIntervals_iff.mp hI
  obtain ⟨a, b, -, hab, -, hIcc, -⟩ :=
    IsInfiniteIFS.exists_Icc_Ioo_image_ifsWord (f := f) (candWord m S u w)
  exact ⟨a, b, hab, hIcc⟩

private lemma candIntervals_disjoint_interior {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] (m : ℕ+)
    (S : Finset ℕ+) (u : List ℕ+) :
    ∀ I ∈ candIntervals f m S u, ∀ J ∈ candIntervals f m S u,
      I ≠ J → Disjoint (interior I) (interior J) := by
  intro I hI J hJ hIJ
  obtain ⟨w₁, rfl⟩ := mem_candIntervals_iff.mp hI
  obtain ⟨w₂, rfl⟩ := mem_candIntervals_iff.mp hJ
  have hne : candWord m S u w₁ ≠ candWord m S u w₂ := fun h ↦ hIJ (by rw [h])
  have hlen : (candWord m S u w₁).length = (candWord m S u w₂).length := by
    rw [length_candWord, length_candWord]
  obtain ⟨a₁, b₁, -, _, -, hIcc₁, hIoo₁⟩ :=
    IsInfiniteIFS.exists_Icc_Ioo_image_ifsWord (f := f) (candWord m S u w₁)
  obtain ⟨a₂, b₂, -, _, -, hIcc₂, hIoo₂⟩ :=
    IsInfiniteIFS.exists_Icc_Ioo_image_ifsWord (f := f) (candWord m S u w₂)
  rw [hIcc₁, interior_Icc, ← hIoo₁, hIcc₂, interior_Icc, ← hIoo₂]
  exact IsInfiniteIFS.disjoint_image_Ioo_ifsWord hlen hne

private noncomputable def selIntervals (f : ℕ+ → ℝ → ℝ) [IsInfiniteIFS f] (m : ℕ+)
    {S : Finset ℕ+} (hS : 4 ≤ S.card) (u : List ℕ+) (t : ℝ) : Finset (Set ℝ) :=
  Classical.choose (exists_pairwiseDisjoint_half_of_disjoint_interior
    (candIntervals f m S u) (four_le_card_candIntervals m hS u)
    (candIntervals_isIcc m S u) (candIntervals_disjoint_interior m S u) t)

private lemma selIntervals_spec (f : ℕ+ → ℝ → ℝ) [IsInfiniteIFS f] (m : ℕ+)
    {S : Finset ℕ+} (hS : 4 ≤ S.card) (u : List ℕ+) (t : ℝ) :
    selIntervals f m hS u t ⊆ candIntervals f m S u ∧
      2 ≤ (selIntervals f m hS u t).card ∧
      (selIntervals f m hS u t : Set (Set ℝ)).PairwiseDisjoint id ∧
      (∀ B ∈ selIntervals f m hS u t, ∀ C ∈ selIntervals f m hS u t, B ≠ C →
        ∃ M ∈ candIntervals f m S u, ∀ x ∈ B, ∀ y ∈ C, Metric.diam M ≤ dist x y) ∧
      (∑ I ∈ candIntervals f m S u, Metric.diam I ^ t) / 2 ≤
        ∑ I ∈ selIntervals f m hS u t, Metric.diam I ^ t :=
  Classical.choose_spec (exists_pairwiseDisjoint_half_of_disjoint_interior
    (candIntervals f m S u) (four_le_card_candIntervals m hS u)
    (candIntervals_isIcc m S u) (candIntervals_disjoint_interior m S u) t)

private noncomputable def kidWords (f : ℕ+ → ℝ → ℝ) [IsInfiniteIFS f] (m : ℕ+)
    {S : Finset ℕ+} (hS : 4 ≤ S.card) (u : List ℕ+) (t : ℝ) : Finset (List ℕ+) := by
  classical
  exact (candWords m S u).filter fun v ↦ ifsWord f v '' Set.Icc 0 1 ∈ selIntervals f m hS u t

private lemma mem_kidWords_iff {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] {m : ℕ+}
    {S : Finset ℕ+} {hS : 4 ≤ S.card} {u : List ℕ+} {t : ℝ} {v : List ℕ+} :
    v ∈ kidWords f m hS u t ↔
      v ∈ candWords m S u ∧ ifsWord f v '' Set.Icc 0 1 ∈ selIntervals f m hS u t := by
  classical
  simp [kidWords]

private noncomputable def levelWords (f : ℕ+ → ℝ → ℝ) [IsInfiniteIFS f] (m d₀ : ℕ+)
    (N₀ : ℕ) (F_at : ℕ → Finset ℕ+) (hF : ∀ n : ℕ, 4 ≤ (F_at n).card) (t : ℝ) :
    ℕ → Finset (List ℕ+)
  | 0 => {List.replicate ((m : ℕ) * N₀) d₀}
  | n + 1 => by
    classical
    exact (levelWords f m d₀ N₀ F_at hF t n).biUnion fun u ↦ kidWords f m (hF n) u t

private lemma mem_levelWords_zero_iff {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] {m d₀ : ℕ+}
    {N₀ : ℕ} {F_at : ℕ → Finset ℕ+} {hF : ∀ n : ℕ, 4 ≤ (F_at n).card} {t : ℝ} {u : List ℕ+} :
    u ∈ levelWords f m d₀ N₀ F_at hF t 0 ↔ u = List.replicate ((m : ℕ) * N₀) d₀ := by
  simp [levelWords]

private lemma mem_levelWords_succ_iff {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] {m d₀ : ℕ+}
    {N₀ : ℕ} {F_at : ℕ → Finset ℕ+} {hF : ∀ n : ℕ, 4 ≤ (F_at n).card} {t : ℝ} {n : ℕ}
    {v : List ℕ+} :
    v ∈ levelWords f m d₀ N₀ F_at hF t (n + 1) ↔
      ∃ u ∈ levelWords f m d₀ N₀ F_at hF t n, v ∈ kidWords f m (hF n) u t := by
  classical
  simp [levelWords]

private noncomputable def cantorTree (f : ℕ+ → ℝ → ℝ) [IsInfiniteIFS f] (m d₀ : ℕ+)
    (N₀ : ℕ) (F_at : ℕ → Finset ℕ+) (hF : ∀ n : ℕ, 4 ≤ (F_at n).card) (t : ℝ) (n : ℕ) :
    Finset (Set ℝ) := by
  classical
  exact (levelWords f m d₀ N₀ F_at hF t n).image fun u ↦ ifsWord f u '' Set.Icc 0 1

private lemma mem_cantorTree_iff {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] {m d₀ : ℕ+}
    {N₀ : ℕ} {F_at : ℕ → Finset ℕ+} {hF : ∀ n : ℕ, 4 ≤ (F_at n).card} {t : ℝ} {n : ℕ}
    {A : Set ℝ} :
    A ∈ cantorTree f m d₀ N₀ F_at hF t n ↔
      ∃ u ∈ levelWords f m d₀ N₀ F_at hF t n, ifsWord f u '' Set.Icc 0 1 = A := by
  classical
  simp [cantorTree]

private lemma levelWords_length {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] {m d₀ : ℕ+}
    {N₀ : ℕ} {F_at : ℕ → Finset ℕ+} {hF : ∀ n : ℕ, 4 ≤ (F_at n).card} {t : ℝ} :
    ∀ {n : ℕ} {u : List ℕ+}, u ∈ levelWords f m d₀ N₀ F_at hF t n →
      u.length = (m : ℕ) * (N₀ + n)
  | 0, u, hu => by
    rw [mem_levelWords_zero_iff.mp hu]
    simp
  | n + 1, v, hv => by
    classical
    obtain ⟨u, hu, hvu⟩ := mem_levelWords_succ_iff.mp hv
    obtain ⟨w, hw⟩ := Finset.mem_image.mp (mem_kidWords_iff.mp hvu).1
    have hu_len := levelWords_length hu
    rw [← hw.2, length_candWord, hu_len]
    ring

private lemma levelWords_nonempty {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] (m d₀ : ℕ+)
    (N₀ : ℕ) (F_at : ℕ → Finset ℕ+) (hF : ∀ n : ℕ, 4 ≤ (F_at n).card) (t : ℝ) :
    ∀ n : ℕ, (levelWords f m d₀ N₀ F_at hF t n).Nonempty
  | 0 => ⟨List.replicate ((m : ℕ) * N₀) d₀, mem_levelWords_zero_iff.mpr rfl⟩
  | n + 1 => by
    classical
    obtain ⟨u, hu⟩ := levelWords_nonempty (f := f) m d₀ N₀ F_at hF t n
    have hsel_ne : (selIntervals f m (hF n) u t).Nonempty :=
      Finset.card_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (selIntervals_spec f m (hF n) u t).2.1)
    obtain ⟨B, hB⟩ := hsel_ne
    have hcand : B ∈ candIntervals f m (F_at n) u := (selIntervals_spec f m (hF n) u t).1 hB
    obtain ⟨w, rfl⟩ := mem_candIntervals_iff.mp hcand
    have hkid : candWord m (F_at n) u w ∈ kidWords f m (hF n) u t :=
      mem_kidWords_iff.mpr ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, hB⟩
    exact ⟨candWord m (F_at n) u w, mem_levelWords_succ_iff.mpr ⟨u, hu, hkid⟩⟩

private lemma levelWords_pairwiseDisjoint {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] {m d₀ : ℕ+}
    {N₀ : ℕ} {F_at : ℕ → Finset ℕ+} {hF : ∀ n : ℕ, 4 ≤ (F_at n).card} {t : ℝ} :
    ∀ n : ℕ, ∀ u₁ ∈ levelWords f m d₀ N₀ F_at hF t n,
      ∀ u₂ ∈ levelWords f m d₀ N₀ F_at hF t n, u₁ ≠ u₂ →
        Disjoint (ifsWord f u₁ '' Set.Icc 0 1) (ifsWord f u₂ '' Set.Icc 0 1)
  | 0, u₁, hu₁, u₂, hu₂, hne => by
    exact absurd ((mem_levelWords_zero_iff.mp hu₁).trans (mem_levelWords_zero_iff.mp hu₂).symm) hne
  | n + 1, v₁, hv₁, v₂, hv₂, hne => by
    classical
    obtain ⟨u₁, hu₁, hvu₁⟩ := mem_levelWords_succ_iff.mp hv₁
    obtain ⟨u₂, hu₂, hvu₂⟩ := mem_levelWords_succ_iff.mp hv₂
    rcases eq_or_ne u₁ u₂ with rfl | hu_ne
    · have hlen : v₁.length = v₂.length :=
        (levelWords_length hv₁).trans (levelWords_length hv₂).symm
      have hI_ne : ifsWord f v₁ '' Set.Icc 0 1 ≠ ifsWord f v₂ '' Set.Icc 0 1 := by
        intro heq
        exact hne (cyl_injOn_equal_length (L := v₁.length) rfl hlen.symm heq)
      exact (selIntervals_spec f m (hF n) u₁ t).2.2.1
        (mem_kidWords_iff.mp hvu₁).2 (mem_kidWords_iff.mp hvu₂).2 hI_ne
    · obtain ⟨w₁, hw₁⟩ := Finset.mem_image.mp (mem_kidWords_iff.mp hvu₁).1
      obtain ⟨w₂, hw₂⟩ := Finset.mem_image.mp (mem_kidWords_iff.mp hvu₂).1
      have hsub₁ : ifsWord f v₁ '' Set.Icc 0 1 ⊆ ifsWord f u₁ '' Set.Icc 0 1 := by
        rw [← hw₁.2]
        exact IsInfiniteIFS.image_Icc_ifsWord_append_subset u₁ _
      have hsub₂ : ifsWord f v₂ '' Set.Icc 0 1 ⊆ ifsWord f u₂ '' Set.Icc 0 1 := by
        rw [← hw₂.2]
        exact IsInfiniteIFS.image_Icc_ifsWord_append_subset u₂ _
      exact (levelWords_pairwiseDisjoint n u₁ hu₁ u₂ hu₂ hu_ne).mono hsub₁ hsub₂

private lemma cantorKids_cantorTree_eq {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] {m d₀ : ℕ+}
    {N₀ : ℕ} {F_at : ℕ → Finset ℕ+} {hF : ∀ n : ℕ, 4 ≤ (F_at n).card} {t : ℝ}
    {n : ℕ} {u : List ℕ+} (hu : u ∈ levelWords f m d₀ N₀ F_at hF t n) :
    cantorKids (cantorTree f m d₀ N₀ F_at hF t) n (ifsWord f u '' Set.Icc 0 1) =
      selIntervals f m (hF n) u t := by
  classical
  ext B
  rw [mem_cantorKids_iff]
  constructor
  · rintro ⟨hB, hBu⟩
    obtain ⟨v, hv, rfl⟩ := mem_cantorTree_iff.mp hB
    obtain ⟨u', hu', hvu'⟩ := mem_levelWords_succ_iff.mp hv
    obtain ⟨w, hw⟩ := Finset.mem_image.mp (mem_kidWords_iff.mp hvu').1
    have hsub_u' : ifsWord f v '' Set.Icc 0 1 ⊆ ifsWord f u' '' Set.Icc 0 1 := by
      rw [← hw.2]
      exact IsInfiniteIFS.image_Icc_ifsWord_append_subset u' _
    have hne_v : (ifsWord f v '' Set.Icc 0 1).Nonempty :=
      ⟨ifsWord f v 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
    obtain ⟨y, hy⟩ := hne_v
    have hu_eq : u' = u := by
      by_contra hne
      exact Set.disjoint_left.mp
        (levelWords_pairwiseDisjoint n u' hu' u hu hne) (hsub_u' hy) (hBu hy)
    exact hu_eq ▸ (mem_kidWords_iff.mp hvu').2
  · intro hB
    have hcand : B ∈ candIntervals f m (F_at n) u := (selIntervals_spec f m (hF n) u t).1 hB
    obtain ⟨w, rfl⟩ := mem_candIntervals_iff.mp hcand
    have hkid : candWord m (F_at n) u w ∈ kidWords f m (hF n) u t :=
      mem_kidWords_iff.mpr ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, hB⟩
    refine ⟨mem_cantorTree_iff.mpr ⟨_, mem_levelWords_succ_iff.mpr ⟨u, hu, hkid⟩, rfl⟩, ?_⟩
    exact IsInfiniteIFS.image_Icc_ifsWord_append_subset u _

private lemma isCantorIntervalFamily_cantorTree {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f]
    {m d₀ : ℕ+} {N₀ : ℕ} {F_at : ℕ → Finset ℕ+} {hF : ∀ n : ℕ, 4 ≤ (F_at n).card} {t : ℝ}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ w : Fin m → ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ≤ ρ) :
    IsCantorIntervalFamily (cantorTree f m d₀ N₀ F_at hF t) where
  isCompactInterval n A hA := by
    obtain ⟨u, _, rfl⟩ := mem_cantorTree_iff.mp hA
    obtain ⟨a, b, ha, hab, hb, hIcc, -⟩ := IsInfiniteIFS.exists_Icc_Ioo_image_ifsWord (f := f) u
    exact ⟨a, b, ha, hab, hb, hIcc⟩
  pairwiseDisjoint n A₁ hA₁ A₂ hA₂ hne := by
    obtain ⟨u₁, hu₁, rfl⟩ := mem_cantorTree_iff.mp (Finset.mem_coe.mp hA₁)
    obtain ⟨u₂, hu₂, rfl⟩ := mem_cantorTree_iff.mp (Finset.mem_coe.mp hA₂)
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (congrArg (fun u ↦ ifsWord f u '' Set.Icc 0 1) h)
    exact levelWords_pairwiseDisjoint n u₁ hu₁ u₂ hu₂ hu_ne
  card_zero := by
    classical
    have h0 : cantorTree f m d₀ N₀ F_at hF t 0 =
        {ifsWord f (List.replicate ((m : ℕ) * N₀) d₀) '' Set.Icc 0 1} := by
      ext A
      simp [mem_cantorTree_iff, mem_levelWords_zero_iff, eq_comm]
    rw [h0, Finset.card_singleton]
  subset_parent n B hB := by
    obtain ⟨v, hv, rfl⟩ := mem_cantorTree_iff.mp hB
    obtain ⟨u, hu, hvu⟩ := mem_levelWords_succ_iff.mp hv
    classical
    obtain ⟨w, hw⟩ := Finset.mem_image.mp (mem_kidWords_iff.mp hvu).1
    refine ⟨ifsWord f u '' Set.Icc 0 1, mem_cantorTree_iff.mpr ⟨u, hu, rfl⟩, ?_⟩
    rw [← hw.2]
    exact IsInfiniteIFS.image_Icc_ifsWord_append_subset u _
  two_le_card_kids n A hA := by
    obtain ⟨u, hu, rfl⟩ := mem_cantorTree_iff.mp hA
    rw [cantorKids_cantorTree_eq hu]
    exact (selIntervals_spec f m (hF n) u t).2.1
  diam_tendsto_zero := by
    have hnonneg : ∀ n : ℕ,
        0 ≤ sSup (Metric.diam '' (cantorTree f m d₀ N₀ F_at hF t n : Set (Set ℝ))) := by
      intro n
      obtain ⟨u, hu⟩ := levelWords_nonempty (f := f) m d₀ N₀ F_at hF t n
      have hA : ifsWord f u '' Set.Icc 0 1 ∈ cantorTree f m d₀ N₀ F_at hF t n :=
        mem_cantorTree_iff.mpr ⟨u, hu, rfl⟩
      exact Metric.diam_nonneg.trans (IsCantorIntervalFamily.diam_le_sSup hA)
    have hupper : ∀ n : ℕ,
        sSup (Metric.diam '' (cantorTree f m d₀ N₀ F_at hF t n : Set (Set ℝ))) ≤
          ρ ^ (N₀ + n) := by
      intro n
      obtain ⟨u₀, hu₀⟩ := levelWords_nonempty (f := f) m d₀ N₀ F_at hF t n
      have hne : (Metric.diam '' (cantorTree f m d₀ N₀ F_at hF t n : Set (Set ℝ))).Nonempty :=
        ⟨Metric.diam (ifsWord f u₀ '' Set.Icc 0 1),
          ifsWord f u₀ '' Set.Icc 0 1, mem_cantorTree_iff.mpr ⟨u₀, hu₀, rfl⟩, rfl⟩
      refine csSup_le hne ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨u, hu, rfl⟩ := mem_cantorTree_iff.mp (Finset.mem_coe.mp hA)
      have hu_len : u.length = (N₀ + n) * (m : ℕ) :=
        (levelWords_length hu).trans (Nat.mul_comm _ _)
      exact IsInfiniteIFS.diam_image_Icc_ifsWord_le_pow hρ0.le hcontr hu_len
    have hshift : Tendsto (fun n : ℕ ↦ N₀ + n) atTop atTop := by
      simpa only [Nat.add_comm] using tendsto_add_atTop_nat N₀
    exact squeeze_zero hnonneg hupper
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp hshift)

private lemma exists_seq_of_mem_cantorLimitSet {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f]
    {m d₀ : ℕ+} {N₀ : ℕ} {F_at : ℕ → Finset ℕ+} {hF : ∀ n : ℕ, 4 ≤ (F_at n).card} {t : ℝ}
    {x : ℝ} (hx : x ∈ cantorLimitSet (cantorTree f m d₀ N₀ F_at hF t)) :
    ∃ a : ℕ+ → ℕ+,
      ifsProj f a = x ∧
      (∀ k : ℕ+, (k : ℕ) ≤ (m : ℕ) * N₀ → a k = d₀) ∧
      (∀ k : ℕ+, (m : ℕ) * N₀ < (k : ℕ) →
        a k ∈ F_at (((k : ℕ) - 1) / (m : ℕ) - N₀)) := by
  classical
  have hex_u : ∀ n : ℕ, ∃ u ∈ levelWords f m d₀ N₀ F_at hF t n,
      x ∈ ifsWord f u '' Set.Icc 0 1 := by
    intro n
    obtain ⟨A, hA, hxA⟩ := mem_cantorLimitSet_iff.mp hx n
    obtain ⟨u, hu, rfl⟩ := mem_cantorTree_iff.mp hA
    exact ⟨u, hu, hxA⟩
  choose u hu_mem hx_u using hex_u
  have hu_step : ∀ n : ℕ, u (n + 1) ∈ kidWords f m (hF n) (u n) t := by
    intro n
    obtain ⟨u', hu', hvu'⟩ := mem_levelWords_succ_iff.mp (hu_mem (n + 1))
    obtain ⟨w, hw⟩ := Finset.mem_image.mp (mem_kidWords_iff.mp hvu').1
    have hsub : ifsWord f (u (n + 1)) '' Set.Icc 0 1 ⊆ ifsWord f u' '' Set.Icc 0 1 := by
      rw [← hw.2]
      exact IsInfiniteIFS.image_Icc_ifsWord_append_subset u' _
    have hu'_eq : u' = u n := by
      by_contra hne
      exact Set.disjoint_left.mp (levelWords_pairwiseDisjoint n u' hu' (u n) (hu_mem n) hne)
        (hsub (hx_u (n + 1))) (hx_u n)
    exact hu'_eq ▸ hvu'
  have hu_prefix : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → u n₁ <+: u n₂ := by
    intro n₁ n₂ hle
    induction n₂, hle using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ k _ ih =>
      obtain ⟨w, hw⟩ := Finset.mem_image.mp (mem_kidWords_iff.mp (hu_step k)).1
      exact ih.trans (hw.2 ▸ List.prefix_append (u k) _)
  have hlen_gt : ∀ k : ℕ+, (k : ℕ) - 1 < (u (k : ℕ)).length := fun k ↦ by
    rw [levelWords_length (hu_mem (k : ℕ))]
    have hm1 : 1 ≤ (m : ℕ) := m.2
    have hkn : (k : ℕ) - 1 < (k : ℕ) := Nat.sub_one_lt k.2.ne'
    have hkm : (k : ℕ) ≤ (m : ℕ) * (N₀ + (k : ℕ)) :=
      (Nat.le_add_left (k : ℕ) N₀).trans (Nat.le_mul_of_pos_left _ hm1)
    exact hkn.trans_le hkm
  let a : ℕ+ → ℕ+ := fun k ↦ (u (k : ℕ))[(k : ℕ) - 1]'(hlen_gt k)
  have ha_get : ∀ {n : ℕ} {k : ℕ+} (hk : (k : ℕ) - 1 < (u n).length),
      a k = (u n)[(k : ℕ) - 1]'hk := by
    intro n k hk
    rcases le_total n (k : ℕ) with hnk | hkn
    · exact ((hu_prefix hnk).getElem hk).symm
    · exact (hu_prefix hkn).getElem (hlen_gt k)
  have hprefix_eq : ∀ n : ℕ, ifsPrefixWord a ((m : ℕ) * (N₀ + n)) = u n := by
    intro n
    have hlen_un : (u n).length = (m : ℕ) * (N₀ + n) := levelWords_length (hu_mem n)
    refine List.ext_getElem (by rw [length_ifsPrefixWord, hlen_un]) fun i hi1 hi2 ↦ ?_
    simp only [ifsPrefixWord_def, List.getElem_ofFn]
    exact ha_get (k := ⟨i + 1, Nat.succ_pos i⟩) hi2
  refine ⟨a, ?_, ?_, ?_⟩
  · refine IsInfiniteIFS.ifsProj_eq_of_forall_mem fun r ↦ ?_
    have hr_le : r ≤ (m : ℕ) * (N₀ + r) :=
      (Nat.le_add_left r N₀).trans (Nat.le_mul_of_pos_left _ m.2)
    have hsub := IsInfiniteIFS.antitone_image_Icc_ifsPrefixWord (f := f) a hr_le
    dsimp only at hsub
    refine hsub ?_
    rw [hprefix_eq r]
    exact hx_u r
  · intro k hk
    have hk_lt : (k : ℕ) - 1 < (u 0).length := by
      rw [levelWords_length (hu_mem 0), Nat.add_zero]
      exact Nat.sub_one_lt_of_le k.2 hk
    rw [ha_get hk_lt]
    have hu0 : u 0 = List.replicate ((m : ℕ) * N₀) d₀ :=
      mem_levelWords_zero_iff.mp (hu_mem 0)
    simp [hu0]
  · intro k hk
    let r : ℕ := ((k : ℕ) - 1) / (m : ℕ) - N₀
    have hm_pos : 0 < (m : ℕ) := m.2
    have hdiv_ge : N₀ ≤ ((k : ℕ) - 1) / (m : ℕ) :=
      (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [Nat.mul_comm]; omega)
    have hr_add : N₀ + r = ((k : ℕ) - 1) / (m : ℕ) := Nat.add_sub_of_le hdiv_ge
    have hlo : (u r).length ≤ (k : ℕ) - 1 := by
      rw [levelWords_length (hu_mem r), hr_add, Nat.mul_comm]
      exact Nat.div_mul_le_self ((k : ℕ) - 1) (m : ℕ)
    have hhi : (k : ℕ) - 1 < (u (r + 1)).length := by
      rw [levelWords_length (hu_mem (r + 1)), ← Nat.add_assoc, hr_add]
      exact Nat.lt_mul_div_succ ((k : ℕ) - 1) hm_pos
    rw [ha_get hhi]
    obtain ⟨w, hw⟩ := Finset.mem_image.mp (mem_kidWords_iff.mp (hu_step r)).1
    have hmem_tail : (u (r + 1))[(k : ℕ) - 1]'hhi ∈ List.ofFn (fun q : Fin m ↦ (w q).1) := by
      have heq : u (r + 1) = u r ++ List.ofFn (fun q : Fin m ↦ (w q).1) := hw.2.symm
      have hlen' : (u r ++ List.ofFn (fun q : Fin m ↦ (w q).1)).length = (u (r + 1)).length := by
        rw [heq]
      rw [List.length_append] at hlen'
      have hget : (u (r + 1))[(k : ℕ) - 1]? =
          (u r ++ List.ofFn (fun q : Fin m ↦ (w q).1))[(k : ℕ) - 1]? := by rw [heq]
      rw [List.getElem?_eq_getElem hhi, List.getElem?_append_right hlo,
        List.getElem?_eq_getElem (by omega)] at hget
      rw [Option.some.inj hget]
      exact List.getElem_mem _
    obtain ⟨q, hq⟩ := List.mem_ofFn.mp hmem_tail
    rw [← hq]
    exact (w q).2

end CantorSubtree

/-! ### Section 4: Main Hausdorff Dimension Theorems -/

section MainTheorems

private lemma candWord_diam_lower_bound {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] {m : ℕ+} {ε c₁ κ : ℝ} (hc₁ : 0 ≤ c₁) (hκ : 0 ≤ κ)
    (hreg : ∀ n : ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₁ / (ξ n) ^ (1 + ε) ≤ |derivWithin (f n) (Set.Icc 0 1) x|)
    (hbdp_diam : ∀ u v : List ℕ+,
      κ⁻¹ * (Metric.diam (ifsWord f u '' Set.Icc 0 1) *
          Metric.diam (ifsWord f v '' Set.Icc 0 1)) ≤
        Metric.diam (ifsWord f (u ++ v) '' Set.Icc 0 1))
    (S : Finset ℕ+) (u : List ℕ+) (w : Fin m → {b : ℕ+ // b ∈ S}) :
    Metric.diam (ifsWord f u '' Set.Icc 0 1) *
        (κ⁻¹ * ∏ q : Fin m, c₁ / (ξ (w q).1) ^ (1 + ε)) ≤
      Metric.diam (ifsWord f (candWord m S u w) '' Set.Icc 0 1) := by
  let v : List ℕ+ := List.ofFn fun q : Fin m ↦ (w q).1
  have hv_diam : (∏ q : Fin m, c₁ / (ξ (w q).1) ^ (1 + ε)) ≤
      Metric.diam (ifsWord f v '' Set.Icc 0 1) := by
    refine IsInfiniteIFS.le_diam_image_Icc_ifsWord fun x hx ↦ ?_
    exact IsInfiniteIFS.prod_le_abs_derivWithin_ifsWord_ofFn (f := f) (fun q ↦ (w q).1)
      (g := fun b ↦ c₁ / (ξ b) ^ (1 + ε))
      (fun q ↦ div_nonneg hc₁ (Real.rpow_nonneg (IsXiRegularIFS.xi_pos (f := f) _).le _))
      (fun q y hy ↦ hreg (w q).1 y hy) hx
  calc
    Metric.diam (ifsWord f u '' Set.Icc 0 1) *
        (κ⁻¹ * ∏ q : Fin m, c₁ / (ξ (w q).1) ^ (1 + ε))
      = κ⁻¹ * (Metric.diam (ifsWord f u '' Set.Icc 0 1) *
          ∏ q : Fin m, c₁ / (ξ (w q).1) ^ (1 + ε)) := by ring
    _ ≤ κ⁻¹ * (Metric.diam (ifsWord f u '' Set.Icc 0 1) *
          Metric.diam (ifsWord f v '' Set.Icc 0 1)) := by gcongr
    _ ≤ Metric.diam (ifsWord f (u ++ v) '' Set.Icc 0 1) := hbdp_diam u v

private lemma cantorTree_sep_bound {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] {m d₀ : ℕ+} {ρ ε c₁ κ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) (hc₁ : 0 < c₁) (hκ : 0 ≤ κ)
    (hcontr : ∀ w : Fin m → ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ≤ ρ)
    (hreg : ∀ n : ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₁ / (ξ n) ^ (1 + ε) ≤ |derivWithin (f n) (Set.Icc 0 1) x|)
    (hbdp_diam : ∀ u v : List ℕ+,
      κ⁻¹ * (Metric.diam (ifsWord f u '' Set.Icc 0 1) *
          Metric.diam (ifsWord f v '' Set.Icc 0 1)) ≤
        Metric.diam (ifsWord f (u ++ v) '' Set.Icc 0 1))
    {N : ℕ → ℕ} (hN : StrictMono N) {F : ℕ → Finset ℕ+} (hF_ne : ∀ j, (F j).Nonempty)
    (hF_card : ∀ j, 4 ≤ (F j).card)
    (hN_sep : ∀ j : ℕ, ρ ^ (ε * (N j : ℝ)) ≤
      κ⁻¹ * (c₁ / ((F j).sup' (hF_ne j) fun b ↦ (ξ b) ^ (1 + ε))) ^ (m : ℕ)) :
    let F_at : ℕ → Finset ℕ+ := fun n ↦ F (blockStage N hN n)
    let hF_at : ∀ n, 4 ≤ (F_at n).card := fun n ↦ hF_card (blockStage N hN n)
    let 𝒜 := cantorTree f m d₀ (N 0) F_at hF_at t
    ∀ n : ℕ, 1 ≤ n → ∀ A ∈ 𝒜 n, ∀ B ∈ cantorKids 𝒜 n A, ∀ C ∈ cantorKids 𝒜 n A,
      B ≠ C → ∀ x ∈ B, ∀ y ∈ C, Metric.diam A ^ (1 + ε) ≤ dist x y := by
  intro F_at hF_at 𝒜 n _ A hA B hB C hC hBC x hx y hy
  obtain ⟨u, hu, rfl⟩ := mem_cantorTree_iff.mp hA
  rw [cantorKids_cantorTree_eq hu] at hB hC
  obtain ⟨M, hM_cand, hM_dist⟩ :=
    (selIntervals_spec f m (hF_at n) u t).2.2.2.1 B hB C hC hBC
  obtain ⟨w, rfl⟩ := mem_candIntervals_iff.mp hM_cand
  have hu_len : u.length = (N 0 + n) * (m : ℕ) :=
    (levelWords_length hu).trans (Nat.mul_comm _ _)
  have hdiam_u_pos : 0 < Metric.diam (ifsWord f u '' Set.Icc 0 1) :=
    IsInfiniteIFS.diam_image_Icc_ifsWord_pos u
  have hdiam_u_le : Metric.diam (ifsWord f u '' Set.Icc 0 1) ≤ ρ ^ (N 0 + n) :=
    IsInfiniteIFS.diam_image_Icc_ifsWord_le_pow hρ0.le hcontr hu_len
  have hdiam_u_eps : Metric.diam (ifsWord f u '' Set.Icc 0 1) ^ ε ≤
      ρ ^ (ε * (N (blockStage N hN n) : ℝ)) := by
    calc
      Metric.diam (ifsWord f u '' Set.Icc 0 1) ^ ε
        ≤ (ρ ^ (N 0 + n)) ^ ε := Real.rpow_le_rpow Metric.diam_nonneg hdiam_u_le hε.le
      _ = ρ ^ (ε * ((N 0 + n : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ρ (N 0 + n), ← Real.rpow_mul hρ0.le, mul_comm]
      _ ≤ ρ ^ (ε * (N (blockStage N hN n) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le ?_
          exact mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (blockThreshold_blockStage_le hN n)) hε.le
  let ξMax : ℝ := (F_at n).sup' (hF_ne (blockStage N hN n)) fun b ↦ (ξ b) ^ (1 + ε)
  have hξMax_pos : 0 < ξMax := by
    obtain ⟨b₀, hb₀⟩ := hF_ne (blockStage N hN n)
    exact (Real.rpow_pos_of_pos (IsXiRegularIFS.xi_pos (f := f) b₀) _).trans_le
      (Finset.le_sup' (fun b ↦ (ξ b) ^ (1 + ε)) hb₀)
  have hpow_le : (c₁ / ξMax) ^ (m : ℕ) ≤ ∏ q : Fin m, c₁ / (ξ (w q).1) ^ (1 + ε) := by
    calc
      (c₁ / ξMax) ^ (m : ℕ)
        = ∏ _q : Fin m, c₁ / ξMax := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ q : Fin m, c₁ / (ξ (w q).1) ^ (1 + ε) := by
        gcongr with q
        · exact Real.rpow_pos_of_pos (IsXiRegularIFS.xi_pos (f := f) _) _
        · exact Finset.le_sup' (fun b ↦ (ξ b) ^ (1 + ε)) (w q).2
  calc
    Metric.diam (ifsWord f u '' Set.Icc 0 1) ^ (1 + ε)
      = Metric.diam (ifsWord f u '' Set.Icc 0 1) ^ (1 : ℝ) *
          Metric.diam (ifsWord f u '' Set.Icc 0 1) ^ ε :=
        Real.rpow_add hdiam_u_pos 1 ε
    _ = Metric.diam (ifsWord f u '' Set.Icc 0 1) *
          Metric.diam (ifsWord f u '' Set.Icc 0 1) ^ ε := by rw [Real.rpow_one]
    _ ≤ Metric.diam (ifsWord f u '' Set.Icc 0 1) * (κ⁻¹ * (c₁ / ξMax) ^ (m : ℕ)) :=
        mul_le_mul_of_nonneg_left
          (hdiam_u_eps.trans (hN_sep (blockStage N hN n))) Metric.diam_nonneg
    _ ≤ Metric.diam (ifsWord f u '' Set.Icc 0 1) *
          (κ⁻¹ * ∏ q : Fin m, c₁ / (ξ (w q).1) ^ (1 + ε)) := by gcongr
    _ ≤ Metric.diam (ifsWord f (candWord m (F_at n) u w) '' Set.Icc 0 1) :=
        candWord_diam_lower_bound hc₁.le hκ hreg hbdp_diam (F_at n) u w
    _ ≤ dist x y := hM_dist x hx y hy

private lemma cantorTree_sum_bound {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] {m d₀ : ℕ+} {ε c₁ κ t : ℝ} (ht_pos : 0 < t) (hc₁ : 0 < c₁)
    (hκ : 1 ≤ κ)
    (hreg : ∀ n : ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₁ / (ξ n) ^ (1 + ε) ≤ |derivWithin (f n) (Set.Icc 0 1) x|)
    (hbdp_diam : ∀ u v : List ℕ+,
      κ⁻¹ * (Metric.diam (ifsWord f u '' Set.Icc 0 1) *
          Metric.diam (ifsWord f v '' Set.Icc 0 1)) ≤
        Metric.diam (ifsWord f (u ++ v) '' Set.Icc 0 1))
    {N₀ : ℕ} {F_at : ℕ → Finset ℕ+} (hF_at : ∀ n, 4 ≤ (F_at n).card)
    (hF_sum : ∀ n : ℕ, 2 * κ ^ t ≤ ∑ b ∈ F_at n, (c₁ / (ξ b) ^ (1 + ε)) ^ t) :
    let 𝒜 := cantorTree f m d₀ N₀ F_at hF_at t
    ∀ n : ℕ, 1 ≤ n → ∀ A ∈ 𝒜 n,
      Metric.diam A ^ t ≤ ∑ B ∈ cantorKids 𝒜 n A, Metric.diam B ^ t := by
  intro 𝒜 n _ A hA
  obtain ⟨u, hu, rfl⟩ := mem_cantorTree_iff.mp hA
  rw [cantorKids_cantorTree_eq hu]
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  let d_u : ℝ := Metric.diam (ifsWord f u '' Set.Icc 0 1)
  have hprod_bound : ∀ w : Fin m → {b : ℕ+ // b ∈ F_at n},
      d_u ^ t * (κ ^ (-t) * ∏ q : Fin m, (c₁ / (ξ (w q).1) ^ (1 + ε)) ^ t) ≤
        Metric.diam (ifsWord f (candWord m (F_at n) u w) '' Set.Icc 0 1) ^ t := by
    intro w
    have hprod_nn : 0 ≤ ∏ q : Fin m, c₁ / (ξ (w q).1) ^ (1 + ε) :=
      Finset.prod_nonneg fun q _ ↦
        div_nonneg hc₁.le (Real.rpow_nonneg (IsXiRegularIFS.xi_pos (f := f) _).le _)
    have hterm_le := Real.rpow_le_rpow
      (mul_nonneg Metric.diam_nonneg (mul_nonneg (inv_nonneg.mpr hκ_pos.le) hprod_nn))
      (candWord_diam_lower_bound hc₁.le hκ_pos.le hreg hbdp_diam (F_at n) u w) ht_pos.le
    rw [Real.mul_rpow Metric.diam_nonneg (mul_nonneg (inv_nonneg.mpr hκ_pos.le) hprod_nn),
      Real.mul_rpow (inv_nonneg.mpr hκ_pos.le) hprod_nn,
      Real.inv_rpow hκ_pos.le t, ← Real.rpow_neg hκ_pos.le t,
      real_finset_prod_rpow Finset.univ (fun q ↦ c₁ / (ξ (w q).1) ^ (1 + ε))
        (fun q _ ↦
          div_nonneg hc₁.le (Real.rpow_nonneg (IsXiRegularIFS.xi_pos (f := f) _).le _)) t]
      at hterm_le
    exact hterm_le
  have hfull_sum : 2 * d_u ^ t ≤ ∑ I ∈ candIntervals f m (F_at n) u, Metric.diam I ^ t := by
    rw [sum_candIntervals]
    have hpow_ge : 2 * κ ^ t ≤ (∑ b ∈ F_at n, (c₁ / (ξ b) ^ (1 + ε)) ^ t) ^ (m : ℕ) := by
      have h1_le : 1 ≤ 2 * κ ^ t := by
        have hk1 : 1 ≤ κ ^ t := Real.one_le_rpow hκ ht_pos.le
        linarith
      calc
        2 * κ ^ t = (2 * κ ^ t) ^ 1 := (pow_one _).symm
        _ ≤ (2 * κ ^ t) ^ (m : ℕ) := pow_le_pow_right₀ h1_le m.2
        _ ≤ (∑ b ∈ F_at n, (c₁ / (ξ b) ^ (1 + ε)) ^ t) ^ (m : ℕ) :=
            pow_le_pow_left₀ (by positivity) (hF_sum n) (m : ℕ)
    have hsum_factor :
        d_u ^ t * (κ ^ (-t) * (∑ b ∈ F_at n, (c₁ / (ξ b) ^ (1 + ε)) ^ t) ^ (m : ℕ)) =
          ∑ w : Fin m → {b : ℕ+ // b ∈ F_at n},
            d_u ^ t * (κ ^ (-t) * ∏ q : Fin m, (c₁ / (ξ (w q).1) ^ (1 + ε)) ^ t) := by
      rw [← Finset.sum_coe_sort (F_at n),
        Fintype.sum_pow (fun b : {b : ℕ+ // b ∈ F_at n} ↦ (c₁ / (ξ b.1) ^ (1 + ε)) ^ t)
          (m : ℕ),
        Finset.mul_sum, Finset.mul_sum]
    have hκ_cancel : κ ^ (-t) * (2 * κ ^ t) = 2 := by
      rw [mul_left_comm, ← Real.rpow_add hκ_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have h2_le : 2 * d_u ^ t ≤
        d_u ^ t * (κ ^ (-t) * (∑ b ∈ F_at n, (c₁ / (ξ b) ^ (1 + ε)) ^ t) ^ (m : ℕ)) := by
      calc
        2 * d_u ^ t = d_u ^ t * 2 := mul_comm _ _
        _ = d_u ^ t * (κ ^ (-t) * (2 * κ ^ t)) := by rw [hκ_cancel]
        _ ≤ d_u ^ t * (κ ^ (-t) * (∑ b ∈ F_at n, (c₁ / (ξ b) ^ (1 + ε)) ^ t) ^ (m : ℕ)) := by
            gcongr
    exact h2_le.trans (hsum_factor ▸ Finset.sum_le_sum fun w _ ↦ hprod_bound w)
  have hhalf := (selIntervals_spec f m (hF_at n) u t).2.2.2.2
  linarith

private lemma cantorLimitSet_subset_slowlyGrowingDigitSet {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f]
    {D : Set ℕ+} (hD : D.Infinite) {φ : ℕ+ → ℝ}
    (hφ_ge : ∀ n : ℕ+, (minDigit D : ℝ) ≤ φ n)
    {m : ℕ+} {N : ℕ → ℕ} (hN : StrictMono N) {F : ℕ → Finset ℕ+} {t : ℝ}
    (hF_sub : ∀ j : ℕ, (F j : Set ℕ+) ⊆ D)
    (hF_ge : ∀ j : ℕ, ∀ b ∈ F j, j + 1 ≤ (b : ℕ))
    (hF_card : ∀ j : ℕ, 4 ≤ (F j).card)
    (hN_φ : ∀ j : ℕ, ∀ k : ℕ+, (m : ℕ) * N j < (k : ℕ) → ∀ b ∈ F j, (b : ℝ) ≤ φ k) :
    cantorLimitSet (cantorTree f m (minDigit D) (N 0) (fun n ↦ F (blockStage N hN n))
        (fun n ↦ hF_card (blockStage N hN n)) t) ⊆
      slowlyGrowingDigitSet f D φ := by
  intro x hx
  obtain ⟨a, ha_proj, ha_init, ha_tail⟩ := exists_seq_of_mem_cantorLimitSet hx
  refine (IsInfiniteIFS.mem_slowlyGrowingDigitSet_iff_exists (f := f)).mpr
    ⟨a, ?_, ?_, ?_, ha_proj⟩
  · intro k
    rcases le_or_gt (k : ℕ) ((m : ℕ) * N 0) with hk | hk
    · rw [ha_init k hk]
      exact minDigit_mem hD.nonempty
    · exact hF_sub _ (ha_tail k hk)
  · rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨R₀, hR₀⟩ := tendsto_atTop_atTop.mp (tendsto_blockStage hN) (M : ℕ)
    refine ⟨⟨(m : ℕ) * (N 0 + R₀) + 1, Nat.succ_pos _⟩, fun k hk ↦ ?_⟩
    have hm_pos : 0 < (m : ℕ) := m.2
    have hk_gt : (m : ℕ) * N 0 < (k : ℕ) := by
      have hk' : (m : ℕ) * (N 0 + R₀) + 1 ≤ (k : ℕ) := hk
      have hle : (m : ℕ) * N 0 ≤ (m : ℕ) * (N 0 + R₀) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      omega
    have hr_ge : R₀ ≤ ((k : ℕ) - 1) / (m : ℕ) - N 0 := by
      have hk' : (m : ℕ) * (N 0 + R₀) ≤ (k : ℕ) - 1 := by
        have hk'' : (m : ℕ) * (N 0 + R₀) + 1 ≤ (k : ℕ) := hk
        omega
      have hdiv : N 0 + R₀ ≤ ((k : ℕ) - 1) / (m : ℕ) :=
        (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [Nat.mul_comm]; exact hk')
      omega
    have ha_ge := hF_ge _ _ (ha_tail k hk_gt)
    have hM_le := hR₀ _ hr_ge
    exact (by omega : (M : ℕ) ≤ (a k : ℕ))
  · intro k
    rcases le_or_gt (k : ℕ) ((m : ℕ) * N 0) with hk | hk
    · rw [ha_init k hk]
      exact hφ_ge k
    · let r : ℕ := ((k : ℕ) - 1) / (m : ℕ) - N 0
      have hm_pos : 0 < (m : ℕ) := m.2
      have hdiv_ge : N 0 ≤ ((k : ℕ) - 1) / (m : ℕ) :=
        (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [Nat.mul_comm]; omega)
      have hr_add : N 0 + r = ((k : ℕ) - 1) / (m : ℕ) := Nat.add_sub_of_le hdiv_ge
      have hmul_lt : (m : ℕ) * N (blockStage N hN r) < (k : ℕ) := by
        have h1 : N (blockStage N hN r) ≤ N 0 + r := blockThreshold_blockStage_le hN r
        have h2 : (m : ℕ) * (N 0 + r) ≤ (k : ℕ) - 1 := by
          rw [hr_add, Nat.mul_comm]
          exact Nat.div_mul_le_self ((k : ℕ) - 1) (m : ℕ)
        have h3 : (m : ℕ) * N (blockStage N hN r) ≤ (m : ℕ) * (N 0 + r) :=
          Nat.mul_le_mul_left (m : ℕ) h1
        omega
      exact hN_φ (blockStage N hN r) k hmul_lt (a k) (ha_tail k hk)

private lemma le_dimH_slowlyGrowingDigitSet_of_lt {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] [IsBoundedDistortionIFS f]
    {D : Set ℕ+} (hD : D.Infinite) {φ : ℕ+ → ℝ}
    (hφ_ge : ∀ n : ℕ+, (minDigit D : ℝ) ≤ φ n)
    (hφ_lim : Tendsto φ atTop atTop)
    {s : ℝ} (hs0 : 0 < s) (hslt : s < convergenceExponent D ξ) :
    ENNReal.ofReal s ≤ dimH (slowlyGrowingDigitSet f D φ) := by
  classical
  let s₀ : ℝ := convergenceExponent D ξ
  let ε : ℝ := min (1 / 2) ((s₀ - s) / (3 * s))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hslt) (by linarith))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_div : ε ≤ (s₀ - s) / (3 * s) := min_le_right _ _
  let t : ℝ := s * (1 + ε)
  have ht_pos : 0 < t := mul_pos hs0 (by linarith)
  have hts_lt : t * (1 + ε) < s₀ := by
    have h3 : ε * (3 * s) ≤ s₀ - s := (le_div_iff₀ (by positivity)).mp hε_le_div
    have hsq : ε * ε ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right hε_le_half hε.le
    have hexp : s * (1 + ε) * (1 + ε) = s + 2 * s * ε + s * (ε * ε) := by ring
    nlinarith
  have hnot_sum : ¬ Summable fun d : D ↦ 1 / (ξ d.1) ^ (t * (1 + ε)) :=
    not_summable_of_lt_convergenceExponent (mul_pos ht_pos (by linarith)).le hts_lt
  obtain ⟨m, ρ, hρ0, hρ1, hcontr⟩ := IsInfiniteIFS.contraction (f := f)
  obtain ⟨c₁, hc₁, _, _, hreg⟩ := IsXiRegularIFS.regularity (f := f) (ξ := ξ) ε hε
  obtain ⟨κ, hκ, hbdp_diam⟩ := exists_bdp_diam_append (f := f)
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hξ_pos : ∀ n : ℕ+, 0 < ξ n := IsXiRegularIFS.xi_pos (f := f)
  have hex_F : ∀ j : ℕ, ∃ F : Finset ℕ+, (F : Set ℕ+) ⊆ D ∧
      (∀ b ∈ F, j + 1 ≤ (b : ℕ)) ∧ 4 ≤ F.card ∧
      2 * κ ^ t ≤ ∑ b ∈ F, (c₁ / (ξ b) ^ (1 + ε)) ^ t :=
    fun j ↦ exists_digitLayer hD hξ_pos hc₁ hnot_sum j
  let F : ℕ → Finset ℕ+ := fun j ↦ Classical.choose (hex_F j)
  have hF_sub : ∀ j : ℕ, (F j : Set ℕ+) ⊆ D := fun j ↦ (Classical.choose_spec (hex_F j)).1
  have hF_ge : ∀ j : ℕ, ∀ b ∈ F j, j + 1 ≤ (b : ℕ) :=
    fun j ↦ (Classical.choose_spec (hex_F j)).2.1
  have hF_card : ∀ j : ℕ, 4 ≤ (F j).card := fun j ↦ (Classical.choose_spec (hex_F j)).2.2.1
  have hF_sum : ∀ j : ℕ, 2 * κ ^ t ≤ ∑ b ∈ F j, (c₁ / (ξ b) ^ (1 + ε)) ^ t :=
    fun j ↦ (Classical.choose_spec (hex_F j)).2.2.2
  have hF_ne : ∀ j : ℕ, (F j).Nonempty := fun j ↦
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (hF_card j))
  have hex_K₀ : ∀ j : ℕ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      (∀ k : ℕ+, (m : ℕ) * K < (k : ℕ) → ∀ b ∈ F j, (b : ℝ) ≤ φ k) ∧
        ρ ^ (ε * (K : ℝ)) ≤
          κ⁻¹ * (c₁ / ((F j).sup' (hF_ne j) fun b ↦ (ξ b) ^ (1 + ε))) ^ (m : ℕ) :=
    fun j ↦ exists_blockThreshold hρ0 hρ1 hε hc₁ hκ_pos hφ_lim hξ_pos (F j) (hF_ne j)
  let K₀ : ℕ → ℕ := fun j ↦ Classical.choose (hex_K₀ j)
  let N : ℕ → ℕ := blockThreshold K₀
  have hN_strict : StrictMono N := strictMono_blockThreshold K₀
  have hK₀_le : ∀ j : ℕ, K₀ j ≤ N j := le_blockThreshold K₀
  let F_at : ℕ → Finset ℕ+ := fun n ↦ F (blockStage N hN_strict n)
  have hF_at_card : ∀ n : ℕ, 4 ≤ (F_at n).card := fun n ↦ hF_card (blockStage N hN_strict n)
  let 𝒜 : ℕ → Finset (Set ℝ) := cantorTree f m (minDigit D) (N 0) F_at hF_at_card t
  have inst𝒜 : IsCantorIntervalFamily 𝒜 :=
    isCantorIntervalFamily_cantorTree hρ0 hρ1 fun w x hx ↦ (hcontr w x hx).2
  have hsep := cantorTree_sep_bound (d₀ := minDigit D) (t := t) hρ0 hρ1 hε hc₁ hκ_pos.le
    (fun w x hx ↦ (hcontr w x hx).2) (fun n x hx ↦ (hreg n x hx).1)
    (fun u v ↦ (hbdp_diam u v).1) hN_strict hF_ne hF_card
    fun j ↦ (Classical.choose_spec (hex_K₀ j) (N j) (hK₀_le j)).2
  have hsum := cantorTree_sum_bound (m := m) (d₀ := minDigit D) (N₀ := N 0) ht_pos hc₁ hκ
    (fun n x hx ↦ (hreg n x hx).1) (fun u v ↦ (hbdp_diam u v).1)
    hF_at_card fun n ↦ hF_sum (blockStage N hN_strict n)
  have hdim_cantor : ENNReal.ofReal s ≤ dimH (cantorLimitSet 𝒜) :=
    le_dimH_cantorLimitSet_of_forall_dist hε hs0 hsep hsum
  have hsub_S := cantorLimitSet_subset_slowlyGrowingDigitSet (f := f) (t := t)
    hD hφ_ge hN_strict hF_sub hF_ge hF_card
    fun j ↦ (Classical.choose_spec (hex_K₀ j) (N j) (hK₀_le j)).1
  exact hdim_cantor.trans (dimH_mono hsub_S)

/-- Hausdorff dimension lower bound for single-digit slowly growing sets: for every
`ξ`-regular iIFS `f` on `[0, 1]` satisfying the Bounded Distortion Property, every infinite subset
`D ⊆ ℕ+`, and every threshold function `φ : ℕ+ → ℝ` with `(minDigit D : ℝ) ≤ φ n` and
`φ n → ∞`, `ENNReal.ofReal (convergenceExponent D ξ) ≤ dimH (slowlyGrowingDigitSet f D φ)`. -/
theorem le_dimH_slowlyGrowingDigitSet {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] [IsBoundedDistortionIFS f]
    {D : Set ℕ+} (hD : D.Infinite) {φ : ℕ+ → ℝ}
    (hφ_ge : ∀ n : ℕ+, (minDigit D : ℝ) ≤ φ n)
    (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    ENNReal.ofReal (convergenceExponent D ξ) ≤ dimH (slowlyGrowingDigitSet f D φ) := by
  let s₀ : ℝ := convergenceExponent D ξ
  have hs₀_nn : 0 ≤ s₀ := convergenceExponent_nonneg D ξ
  rcases eq_or_lt_of_le hs₀_nn with hs₀_zero | hs₀_pos
  · rw [show convergenceExponent D ξ = 0 from hs₀_zero.symm, ENNReal.ofReal_zero]
    exact zero_le
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rcases le_or_gt s₀ (δ : ℝ) with hle | hlt
    · exact (ENNReal.ofReal_le_ofReal hle).trans
        (ENNReal.ofReal_coe_nnreal.symm ▸ le_add_self)
    · have hs_pos : 0 < s₀ - (δ : ℝ) := sub_pos.mpr hlt
      have hs_lt : s₀ - (δ : ℝ) < s₀ := sub_lt_self s₀ (NNReal.coe_pos.mpr hδ)
      have hbound :=
        le_dimH_slowlyGrowingDigitSet_of_lt (f := f) (ξ := ξ) hD hφ_ge hφ_lim hs_pos hs_lt
      calc
        ENNReal.ofReal s₀ = ENNReal.ofReal ((s₀ - (δ : ℝ)) + (δ : ℝ)) := by ring_nf
        _ = ENNReal.ofReal (s₀ - (δ : ℝ)) + ENNReal.ofReal (δ : ℝ) :=
            ENNReal.ofReal_add hs_pos.le (NNReal.coe_nonneg δ)
        _ ≤ dimH (slowlyGrowingDigitSet f D φ) + (δ : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]
            exact add_le_add hbound le_rfl

/-- Exact Hausdorff dimension of single-digit slowly growing sets: for every `ξ`-regular iIFS `f`
on `[0, 1]` satisfying the Bounded Distortion Property, every infinite subset `D ⊆ ℕ+`, and every
threshold function `φ : ℕ+ → ℝ` with `(minDigit D : ℝ) ≤ φ n` and `φ n → ∞`,
`dimH (slowlyGrowingDigitSet f D φ) = ENNReal.ofReal (convergenceExponent D ξ)`. -/
theorem dimH_slowlyGrowingDigitSet {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] [IsBoundedDistortionIFS f]
    {D : Set ℕ+} (hD : D.Infinite) {φ : ℕ+ → ℝ}
    (hφ_ge : ∀ n : ℕ+, (minDigit D : ℝ) ≤ φ n)
    (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    dimH (slowlyGrowingDigitSet f D φ) = ENNReal.ofReal (convergenceExponent D ξ) :=
  le_antisymm
    ((dimH_mono (slowlyGrowingDigitSet_subset_divergentDigitSet f D φ)).trans
      (dimH_divergentDigitSet_le D))
    (le_dimH_slowlyGrowingDigitSet hD hφ_ge hφ_lim)

/-- Cao–Wang–Wu exact Hausdorff dimension formula: for every `ξ`-regular iIFS `f` on `[0, 1]`
satisfying the Bounded Distortion Property and every infinite subset `D ⊆ ℕ+`,
`dimH (divergentDigitSet f D) = ENNReal.ofReal (convergenceExponent D ξ)`. -/
theorem dimH_divergentDigitSet {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] [IsBoundedDistortionIFS f]
    {D : Set ℕ+} (hD : D.Infinite) :
    dimH (divergentDigitSet f D) = ENNReal.ofReal (convergenceExponent D ξ) := by
  refine le_antisymm (dimH_divergentDigitSet_le D) ?_
  let φ : ℕ+ → ℝ := fun n ↦ max (minDigit D : ℝ) (n : ℝ)
  have hφ_ge : ∀ n : ℕ+, (minDigit D : ℝ) ≤ φ n := fun n ↦ le_max_left _ _
  have hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩
    have hN_le : (N : ℝ) ≤ ((n : ℕ) : ℝ) := by
      have hn' : N + 1 ≤ (n : ℕ) := hn
      exact_mod_cast (Nat.le_of_succ_le hn')
    exact hN.trans (hN_le.trans (le_max_right _ _))
  exact (le_dimH_slowlyGrowingDigitSet (f := f) (ξ := ξ) hD hφ_ge hφ_lim).trans
    (dimH_mono (slowlyGrowingDigitSet_subset_divergentDigitSet f D φ))

end MainTheorems

end Dynamics
