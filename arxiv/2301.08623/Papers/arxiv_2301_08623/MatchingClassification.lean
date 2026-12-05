module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.MatchingBlocks

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Matching Intervals, Measure, Density, and `T_α`-Words

This module completes the classification of matching words and maximal matching intervals for
the symmetric golden maps `S_α` and skewed golden maps `T_α` (`α ∈ [1, β]`) in Dajani and
Sanderson (arXiv:2301.08623), building on `MatchingBlocks`.

## Main declarations
- `I_d_determines_expansions`: shows that for every `d ∈ ℳ` and `α ∈ I_d`, `S_α` has matching
  with index `m(α) = len(d)` and initial digits `d` and `φ(d)`.
- `matching_intervals_thm`: shows that every matching parameter `α ∈ [1, β]` lies in `I_d` for
  `d = d_1 ⋯ d_{m(α)}`.
- `pairwiseDisjoint_matchingInterval`, `matching_set_eq_biUnion`, `matching_iff_property_M`,
  `phiWord_injOn_propertyM`, `es_classified`: classification of matching words `ℳ` and `φ(ℳ)`,
  pairwise disjointness of `{I_d}_{d ∈ ℳ}`, and exact partition of the matching parameter set.
- `tWordD`, `forgetZeroAfterNegOne`, `tWordE`, `tWord_classification`, `example_tWord_10100001`:
  `T_α`-word classification before matching and concrete example (`d = 10100001`).
- `countable_propertyM`, `isOpen_subspace_matchingInterval`, `isOpen_matchingInterval_of_ne`,
  `volume_Icc_diff_biUnion_matchingInterval`, `dense_subspace_biUnion_matchingInterval`,
  `exists_mem_Ioo_matchingInterval`: countability, relative openness in `[1, β]`, full Lebesgue
  measure, and topological density of `⋃_{d ∈ ℳ} I_d` in `[1, β]`.

## Source correspondence
Compiled LaTeX lines 579–759 (`I_d_determines_expansions`, `matching_intervals_thm`,
`matching_iff_property_M`, `es_classified`, `T_α`-word classification) of
`arXiv:2301.08623`
`ergodic_properties_of_a_parameterised_family_of_symmetric_golden_maps.tex`
(arXiv:2301.08623v1).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### List, sequence, and endpoint helpers -/

private lemma getD_of_lt {α : Type*} (l : List α) {i : ℕ} (a : α) (h : i < l.length) :
    l.getD i a = l[i]'h := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private lemma getD_take {α : Type*} (l : List α) {k i : ℕ} (a : α) (h : i < k) :
    (l.take k).getD i a = l.getD i a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

private lemma getD_drop {α : Type*} (l : List α) (k i : ℕ) (a : α) :
    (l.drop k).getD i a = l.getD (k + i) a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma getLastD_eq_getD {α : Type*} (l : List α) (a : α) :
    l.getLastD a = l.getD (l.length - 1) a := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

private lemma list_ext_getD {w₁ w₂ : List ℤ} (hlen : w₁.length = w₂.length)
    (h : ∀ i < w₁.length, w₁.getD i 0 = w₂.getD i 0) : w₁ = w₂ := by
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hi := h i h1
  rwa [getD_of_lt w₁ 0 h1, getD_of_lt w₂ 0 h2] at hi

private lemma wordVal_take_of_drop_eq {w suf : List ℤ} {k : ℕ} (hk : k ≤ w.length)
    (hdrop : w.drop k = suf) :
    wordVal w = wordVal (w.take k) + wordVal suf / β ^ k := by
  have h1 := congrArg wordVal (by rw [← hdrop, List.take_append_drop] : w = w.take k ++ suf)
  rw [wordVal_append, List.length_take_of_le hk, one_div_mul_eq_div] at h1; exact h1

private lemma Icc_subset_betaCyl_of_mem_and_le {u : List ℤ} (hu : IsBinaryNoConsecOnes u)
    (hu_len : 2 ≤ u.length) {a b : ℝ} (ha : wordVal u ≤ a) (hb : b ∈ betaCyl u) :
    Icc a b ⊆ betaCyl u := by
  rw [betaCyl_eq_Ico hu hu_len] at hb ⊢
  split_ifs at hb ⊢
  · exact fun _ ⟨hx1, hx2⟩ => ⟨ha.trans hx1, lt_of_le_of_lt hx2 hb.2⟩
  · exact fun _ ⟨hx1, hx2⟩ => ⟨ha.trans hx1, lt_of_le_of_lt hx2 hb.2⟩

private lemma B_iterate_eq_of_betaCyl {u : List ℤ} {x : ℝ} (hx : x ∈ betaCyl u)
    {M : ℕ} (hM : M ≤ u.length) :
    B^[M] x = β ^ M * (x - wordVal (u.take M)) := by
  rw [B_iterate_eq hx.1 M, wordVal_def, List.length_take_of_le hM]
  congr 2; exact Finset.sum_congr rfl fun j hj => by
    have hj_lt := Finset.mem_range.mp hj
    rw [hx.2 j (lt_of_lt_of_le hj_lt hM), getD_take u 0 hj_lt]

private lemma adm_last_three_values {d : List ℤ} (hadm : IsAdmissibleBlockForm d)
    (hne : d ≠ [1, 0]) :
    let m := d.length
    (d.getLastD 0 = 1 ∧
      d.getD (m - 3) 0 = 0 ∧ d.getD (m - 2) 0 = 0 ∧ d.getD (m - 1) 0 = 1 ∧
      (negWord (phiWord d)).getD (m - 3) 0 = 0 ∧
      (negWord (phiWord d)).getD (m - 2) 0 = 1 ∧
      (negWord (phiWord d)).getD (m - 1) 0 = 0) ∨
    (d.getLastD 0 = 0 ∧
      d.getD (m - 3) 0 = 0 ∧ d.getD (m - 2) 0 = 1 ∧ d.getD (m - 1) 0 = 0 ∧
      (negWord (phiWord d)).getD (m - 3) 0 = 0 ∧
      (negWord (phiWord d)).getD (m - 2) 0 = 0 ∧
      (negWord (phiWord d)).getD (m - 1) 0 = 1) := by
  have hm4 : 4 ≤ d.length := adm_length_ge_four hadm hne
  have get3 {w : List ℤ} {a b c : ℤ} (hw : w.drop (d.length - 3) = [a, b, c]) :
      w.getD (d.length - 3) 0 = a ∧ w.getD (d.length - 2) 0 = b ∧ w.getD (d.length - 1) 0 = c := by
    have h0 := congrArg (fun l => l.getD 0 0) hw
    have h1 := congrArg (fun l => l.getD 1 0) hw
    have h2 := congrArg (fun l => l.getD 2 0) hw
    simp only [getD_drop, show d.length - 3 + 1 = d.length - 2 by omega,
      show d.length - 3 + 2 = d.length - 1 by omega] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  rcases adm_last_three hadm hne with ⟨h1, hd, he⟩ | ⟨h0, hd, he⟩
  · exact Or.inl ⟨h1, (get3 hd).1, (get3 hd).2.1, (get3 hd).2.2,
      (get3 he).1, (get3 he).2.1, (get3 he).2.2⟩
  · exact Or.inr ⟨h0, (get3 hd).1, (get3 hd).2.1, (get3 hd).2.2,
      (get3 he).1, (get3 he).2.1, (get3 he).2.2⟩

private lemma matchingInterval_subset_Icc {d : List ℤ} (hd : HasPropertyM d) :
    matchingInterval d ⊆ Icc (1 : ℝ) β := fun _ hα =>
  ⟨((I_delta_nonempty_etc hd).2 hα).1.le, ((I_delta_nonempty_etc hd).2 hα).2⟩

/-! ### `I_d` determines the initial expansions and matching index (`I_d_determines_expansions`) -/

private lemma endpoint_reciprocals_of_unexceptional {d : List ℤ} (hd : IsUnexceptionalM d) :
    let m := d.length
    let M_d := if d.getLastD 0 = 1 then m - 1 else m - 2
    let M_e := if d.getLastD 0 = 1 then m - 2 else m - 1
    let u_d := d.take M_d
    let u_e := (negWord (phiWord d)).take M_e
    4 ≤ m ∧
    wordVal u_d = wordVal d - 1 / β ^ (M_d + 1) ∧
    wordVal u_e = 1 - wordVal d - 1 / β ^ (M_e + 1) ∧
    1 / alphaPlus d = (β ^ (M_d + 1) * wordVal u_d) / (β ^ (M_d + 1) - 1) ∧
    1 - 1 / alphaMinus d = (β ^ (M_e + 1) * wordVal u_e + 1) / (β ^ (M_e + 1) + 1) ∧
    Icc (1 / alphaPlus d) (1 / alphaMinus d) ⊆ betaCyl u_d ∧
    Icc (1 - 1 / alphaMinus d) (1 - 1 / alphaPlus d) ⊆ betaCyl u_e := by
  have hadm := hd.1.1; have h10 := hd.2.1
  have hm4 : 4 ≤ d.length := adm_length_ge_four hadm h10
  have hβ := β_ne_zero
  have hd_bin := isBinaryNoConsecOnes_of_adm hadm
  have he_bin := isBinaryNoConsecOnes_negPhi_of_adm hadm
  have he_len : (negWord (phiWord d)).length = d.length := by
    rw [negWord_length, phiWord_length hadm]
  have hdiff : wordVal d + wordVal (negWord (phiWord d)) = 1 := by
    rw [wordVal_negWord]; linarith [(property_M_difference hadm).1]
  obtain ⟨ham_gt1, _⟩ := one_lt_alphaMinus_and_alphaPlus_lt_β hadm h10
  obtain ⟨ham_lt_inv, hinv_lt_hap⟩ := alphaMinus_lt_inv_wordVal_lt_alphaPlus hadm h10
  have hap_gt1 : 1 < alphaPlus d := by linarith
  have hap_inv_nonneg : 0 ≤ 1 / alphaPlus d := div_nonneg zero_le_one (by linarith)
  have hap_inv_lt1 : 1 / alphaPlus d < 1 := (div_lt_one (by linarith)).mpr hap_gt1
  have ham_inv_lt1 : 1 / alphaMinus d < 1 := (div_lt_one (by linarith)).mpr ham_gt1
  have hd_pos : 0 < wordVal d := by
    have : 1 / alphaPlus d < wordVal d := by
      simpa [one_div_one_div] using
        one_div_lt_one_div_of_lt (lt_trans (by linarith) ham_lt_inv) hinv_lt_hap
    linarith [div_nonneg zero_le_one (show (0 : ℝ) ≤ alphaPlus d by linarith)]
  have hv1 : wordVal [1] = 1 / β := by simp [wordVal_cons, wordVal_nil]
  have hv10 : wordVal [1, 0] = 1 / β := by simp [wordVal_cons, wordVal_nil]
  have wv_take_sub {w suf : List ℤ} {k : ℕ} (hk : k + 1 ≤ w.length) (hdrop : w.drop k = suf)
      (hsuf : wordVal suf = 1 / β) : wordVal (w.take k) = wordVal w - 1 / β ^ (k + 1) := by
    have h1 := wordVal_take_of_drop_eq (by omega) hdrop
    rw [hsuf, div_div, mul_comm β, ← pow_succ] at h1; linarith
  have hap_cyl_of {k : ℕ} (hk : k ≤ d.length)
      (hb_ap : bSeq (1 / alphaPlus d) = periodicSeq (d.take k ++ [0])) :
      1 / alphaPlus d ∈ betaCyl (d.take k) := by
    refine ⟨⟨div_nonneg zero_le_one (by linarith), hap_inv_lt1.le⟩, fun i hi => ?_⟩
    have htk : (d.take k).length = k := List.length_take_of_le hk
    rw [htk] at hi
    rw [hb_ap, periodicSeq_apply, List.length_append, List.length_singleton, htk,
      Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [htk]; exact hi)]; rfl
  have ham_cyl_of {k : ℕ} (hk : k ≤ d.length) {suf : List ℤ}
      (hb_am : bSeq (1 / alphaMinus d) = periodicSeq (d ++ suf)) :
      1 / alphaMinus d ∈ betaCyl (d.take k) := by
    refine ⟨⟨div_nonneg zero_le_one (by linarith), ham_inv_lt1.le⟩, fun i hi => ?_⟩
    have htk : (d.take k).length = k := List.length_take_of_le hk
    rw [htk] at hi
    rw [hb_am, periodicSeq_apply, getD_take d 0 hi, List.length_append,
      Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    rfl
  have finish {k_d k_e : ℕ} (hkd2 : 2 ≤ k_d) (hkd : k_d ≤ d.length) (hke2 : 2 ≤ k_e)
      (hke : k_e ≤ d.length)
      (hMd : (if d.getLastD 0 = 1 then d.length - 1 else d.length - 2) = k_d)
      (hMe : (if d.getLastD 0 = 1 then d.length - 2 else d.length - 1) = k_e)
      (hv_d : wordVal (d.take k_d) = wordVal d - 1 / β ^ (k_d + 1))
      (hv_e : wordVal ((negWord (phiWord d)).take k_e) = 1 - wordVal d - 1 / β ^ (k_e + 1))
      (h_inv_ap : 1 / alphaPlus d = (β ^ (k_d + 1) * wordVal (d.take k_d)) / (β ^ (k_d + 1) - 1))
      (h_1mam : 1 - 1 / alphaMinus d =
        (β ^ (k_e + 1) * wordVal ((negWord (phiWord d)).take k_e) + 1) / (β ^ (k_e + 1) + 1))
      (hb_ap : bSeq (1 / alphaPlus d) = periodicSeq (d.take k_d ++ [0]))
      {suf : List ℤ} (hb_am : bSeq (1 / alphaMinus d) = periodicSeq (d ++ suf))
      (h1map_cyl : 1 - 1 / alphaPlus d ∈ betaCyl ((negWord (phiWord d)).take k_e)) :
      let m := d.length
      let M_d := if d.getLastD 0 = 1 then m - 1 else m - 2
      let M_e := if d.getLastD 0 = 1 then m - 2 else m - 1
      let u_d := d.take M_d
      let u_e := (negWord (phiWord d)).take M_e
      4 ≤ m ∧
      wordVal u_d = wordVal d - 1 / β ^ (M_d + 1) ∧
      wordVal u_e = 1 - wordVal d - 1 / β ^ (M_e + 1) ∧
      1 / alphaPlus d = (β ^ (M_d + 1) * wordVal u_d) / (β ^ (M_d + 1) - 1) ∧
      1 - 1 / alphaMinus d = (β ^ (M_e + 1) * wordVal u_e + 1) / (β ^ (M_e + 1) + 1) ∧
      Icc (1 / alphaPlus d) (1 / alphaMinus d) ⊆ betaCyl u_d ∧
      Icc (1 - 1 / alphaMinus d) (1 - 1 / alphaPlus d) ⊆ betaCyl u_e := by
    have hkd_len : 2 ≤ (d.take k_d).length := by rw [List.length_take_of_le hkd]; exact hkd2
    have hke_len : 2 ≤ ((negWord (phiWord d)).take k_e).length := by
      rw [List.length_take_of_le (by rw [he_len]; exact hke)]; exact hke2
    have hcyl_ap := hap_cyl_of hkd hb_ap
    rw [betaCyl_eq_Ico (isBinaryNoConsecOnes_take hd_bin k_d) hkd_len] at hcyl_ap
    have hap_lo_le : wordVal (d.take k_d) ≤ 1 / alphaPlus d := by
      split_ifs at hcyl_ap <;> exact hcyl_ap.1
    have h1mam_ge : wordVal ((negWord (phiWord d)).take k_e) ≤ 1 - 1 / alphaMinus d := by
      have := pow_pos β_pos (k_e + 1); have := one_div_pos.mpr this
      rw [h_1mam, le_div_iff₀ (by linarith)]; linarith
    refine ⟨hm4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hMd]; exact hv_d
    · simp only [hMe]; exact hv_e
    · simp only [hMd]; exact h_inv_ap
    · simp only [hMe]; exact h_1mam
    · simp only [hMd]; exact Icc_subset_betaCyl_of_mem_and_le
        (isBinaryNoConsecOnes_take hd_bin k_d) hkd_len hap_lo_le (ham_cyl_of hkd hb_am)
    · simp only [hMe]; exact Icc_subset_betaCyl_of_mem_and_le
        (isBinaryNoConsecOnes_take he_bin k_e) hke_len h1mam_ge h1map_cyl
  obtain ⟨hrec1, hrec0⟩ := reciprocal_expansions hd
  rcases adm_last_three hadm h10 with ⟨hlast1, _, hdrop_e⟩ | ⟨hlast0, hdrop_d, hdrop_e⟩
  · have hv_d := wv_take_sub (by omega) (show d.drop (d.length - 1) = [1] by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
        ← getD_of_lt d 0 (by omega), ← getLastD_eq_getD, hlast1]) hv1
    have hv_e := wv_take_sub (by rw [he_len]; omega)
      (show (negWord (phiWord d)).drop (d.length - 2) = [1, 0] by
        simpa [List.drop_drop, show d.length - 3 + 1 = d.length - 2 by omega] using
          congrArg (List.drop 1) hdrop_e) hv10
    rw [show wordVal (negWord (phiWord d)) = 1 - wordVal d by linarith] at hv_e
    obtain ⟨hb_am, hb_ap, hb_1map⟩ := hrec1 hlast1
    have h1map_cyl : 1 - 1 / alphaPlus d ∈ betaCyl ((negWord (phiWord d)).take (d.length - 2)) := by
      refine ⟨⟨by linarith, by linarith⟩, fun i hi => ?_⟩
      have hte : ((negWord (phiWord d)).take (d.length - 2)).length = d.length - 2 :=
        List.length_take_of_le (by omega)
      rw [hte] at hi
      rw [hb_1map, periodicSeq_apply, he_len, Nat.mod_eq_of_lt (by omega),
        getD_take (negWord (phiWord d)) 0 hi]
    have h_inv_ap : 1 / alphaPlus d =
        (β ^ (d.length - 1 + 1) * wordVal (d.take (d.length - 1))) /
          (β ^ (d.length - 1 + 1) - 1) := by
      rw [show d.length - 1 + 1 = d.length by omega] at hv_d ⊢
      simp only [alphaPlus_def, h10, ↓reduceIte, hlast1, Int.toNat_one, Nat.sub_self, pow_zero]
      have hpow : β ^ d.length ≠ 0 := pow_ne_zero _ hβ
      have hden : β ^ d.length - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ one_lt_β (by omega)))
      rw [one_div_div, hv_d]; field_simp
    have h_1mam : 1 - 1 / alphaMinus d =
        (β ^ (d.length - 2 + 1) * wordVal ((negWord (phiWord d)).take (d.length - 2)) + 1) /
          (β ^ (d.length - 2 + 1) + 1) := by
      rw [show d.length - 2 + 1 = d.length - 1 by omega] at hv_e ⊢
      simp only [alphaMinus_def, h10, ↓reduceIte, hlast1, Int.toNat_one, pow_one]
      have hpow1 : β ^ (d.length - 1) ≠ 0 := pow_ne_zero _ hβ
      have hden1 : 1 + β ^ (d.length - 1) ≠ 0 := by linarith [pow_pos β_pos (d.length - 1)]
      have hden : β ^ (d.length - 1) * β + β ≠ 0 := by
        have := pow_pos β_pos (d.length - 1); nlinarith [one_lt_β]
      rw [one_div_div, hv_e, show β ^ d.length = β ^ (d.length - 1) * β by
        rw [← pow_succ, show d.length - 1 + 1 = d.length by omega]]
      field_simp; linear_combination -mul_inv_cancel₀ hden1
    exact finish (by omega) (by omega) (by omega) (by omega)
      (by simp only [hlast1, ↓reduceIte]) (by simp only [hlast1, ↓reduceIte])
      hv_d hv_e h_inv_ap h_1mam hb_ap (by simpa [List.append_assoc] using hb_am) h1map_cyl
  · have hv_d := wv_take_sub (by omega) (show d.drop (d.length - 2) = [1, 0] by
      simpa [List.drop_drop, show d.length - 3 + 1 = d.length - 2 by omega] using
        congrArg (List.drop 1) hdrop_d) hv10
    have hv_e := wv_take_sub (by rw [he_len]; omega)
      (show (negWord (phiWord d)).drop (d.length - 1) = [1] by
        simpa [List.drop_drop, show d.length - 3 + 2 = d.length - 1 by omega] using
          congrArg (List.drop 2) hdrop_e) hv1
    rw [show wordVal (negWord (phiWord d)) = 1 - wordVal d by linarith] at hv_e
    obtain ⟨hb_am, hb_ap, hb_1map⟩ := hrec0 hlast0
    have h1map_cyl : 1 - 1 / alphaPlus d ∈ betaCyl ((negWord (phiWord d)).take (d.length - 1)) := by
      refine ⟨⟨by linarith, by linarith⟩, fun i hi => ?_⟩
      have hte : ((negWord (phiWord d)).take (d.length - 1)).length = d.length - 1 :=
        List.length_take_of_le (by omega)
      rw [hte] at hi; rw [hb_1map, getD_take (negWord (phiWord d)) 0 hi]
      cases i with
      | zero =>
        obtain ⟨_, _, _, _, _, he_take3⟩ := unexceptional_blocks hd
        have h0 := congrArg (fun l => l.getD 0 0) he_take3
        rw [getD_take (negWord (phiWord d)) 0 (by omega)] at h0; exact h0.symm
      | succ k =>
        dsimp only
        rw [periodicSeq_apply, List.length_tail, he_len, Nat.mod_eq_of_lt (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_tail]; rfl
    have h_inv_ap : 1 / alphaPlus d =
        (β ^ (d.length - 2 + 1) * wordVal (d.take (d.length - 2))) /
          (β ^ (d.length - 2 + 1) - 1) := by
      rw [show d.length - 2 + 1 = d.length - 1 by omega] at hv_d ⊢
      simp only [alphaPlus_def, h10, ↓reduceIte, hlast0, Int.toNat_zero, Nat.sub_zero, pow_one]
      have hpow1 : β ^ (d.length - 1) ≠ 0 := pow_ne_zero _ hβ
      have hden : β ^ (d.length - 1) * β - β ≠ 0 := by
        have : β ^ (d.length - 1) * β - β = β * (β ^ (d.length - 1) - 1) := by ring
        rw [this]; exact mul_ne_zero hβ (ne_of_gt (sub_pos.mpr (one_lt_pow₀ one_lt_β (by omega))))
      rw [one_div_div, hv_d, show β ^ d.length = β ^ (d.length - 1) * β by
        rw [← pow_succ, show d.length - 1 + 1 = d.length by omega]]; field_simp
    have h_1mam : 1 - 1 / alphaMinus d =
        (β ^ (d.length - 1 + 1) * wordVal ((negWord (phiWord d)).take (d.length - 1)) + 1) /
          (β ^ (d.length - 1 + 1) + 1) := by
      rw [show d.length - 1 + 1 = d.length by omega] at hv_e ⊢
      simp only [alphaMinus_def, h10, ↓reduceIte, hlast0, Int.toNat_zero, pow_zero]
      have hpow : β ^ d.length ≠ 0 := pow_ne_zero _ hβ
      have hden : β ^ d.length + 1 ≠ 0 := by linarith [pow_pos β_pos d.length]
      rw [one_div_div, hv_e]; field_simp; ring
    exact finish (by omega) (by omega) (by omega) (by omega)
      (by simp only [hlast0, zero_ne_one, ↓reduceIte])
      (by simp only [hlast0, zero_ne_one, ↓reduceIte])
      hv_d hv_e h_inv_ap h_1mam hb_ap (by simpa [List.append_assoc] using hb_am) h1map_cyl

private lemma bSeq_between_betaCyl {u : List ℤ} {z z' x : ℝ}
    (hz : z ∈ betaCyl u) (hz' : z' ∈ betaCyl u) (_hzz' : z < z')
    (hx_gt : z < x) (hx_lt : x < z') {i : ℕ} (hi : i < u.length) :
    bSeq x i = u.getD i 0 := by
  have hx_Icc : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans hz.1.1 hx_gt.le, le_trans hx_lt.le hz'.1.2⟩
  have hmono {r : ℕ} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b)
      (hpre : ∀ s < r, bSeq a s = bSeq b s) : bSeq a r ≤ bSeq b r := by
    rcases (lexicographical_ordering_B_le ha hb).mp hab with heq | ⟨k, hk_eq, hk_lt⟩
    · rw [heq]
    · rcases lt_trichotomy k r with hkr | rfl | hkr
      · exact absurd (hpre k hkr) (ne_of_lt hk_lt)
      · exact hk_lt.le
      · exact (hk_eq r hkr).le
  have hpre : ∀ r ≤ i, bSeq z r = bSeq x r ∧ bSeq x r = bSeq z' r := by
    intro r hr; induction r using Nat.strong_induction_on with
    | ind r ih =>
      have hp1 : ∀ s < r, bSeq z s = bSeq x s := fun s hs => (ih s hs (by omega)).1
      have hp2 : ∀ s < r, bSeq x s = bSeq z' s := fun s hs => (ih s hs (by omega)).2
      have h1 := hmono hz.1 hx_Icc hx_gt.le hp1
      have h2 := hmono hx_Icc hz'.1 hx_lt.le hp2
      have hzz : bSeq z r = bSeq z' r := (hz.2 r (by omega)).trans (hz'.2 r (by omega)).symm
      exact ⟨by omega, by omega⟩
  exact (hpre i le_rfl).1.symm.trans (hz.2 i hi)

private lemma not_mem_hole_of_betaCyl_le {u : List ℤ} {z z' x y' lo : ℝ}
    (hz : z ∈ betaCyl u) (hz' : z' ∈ betaCyl u) (hzz' : z < z')
    {j : ℕ} (hj : j < u.length)
    (hrec : B^[j + 1] z' ≤ y') (hx_gt : x < z') (hx_lt : z < x)
    (h_zero_bound : B^[j] z' ≤ y' / β → B^[j] x < B^[j] z' → B^[j] x ≤ lo) :
    B^[j] x ∉ Ioc lo (1 / β) := by
  have hz_Icc := hz.1; have hz'_Icc := hz'.1
  have hx_Icc : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans hz_Icc.1 hx_lt.le, le_trans hx_gt.le hz'_Icc.2⟩
  have hx_cyl : x ∈ betaCyl u :=
    ⟨hx_Icc, fun i hi => bSeq_between_betaCyl hz hz' hzz' hx_lt hx_gt hi⟩
  have hBx_eq : B^[j] x = β ^ j * (x - wordVal (u.take j)) := B_iterate_eq_of_betaCyl hx_cyl hj.le
  rcases eq_or_ne (u.getD j 0) 1 with h1 | h0
  · have hdig_z : bSeq z j = 1 := (hz.2 j hj).trans h1
    have hBz_ge : 1 / β ≤ B^[j] z := by
      rw [bSeq_def, digitB_def] at hdig_z; split_ifs at hdig_z with hlt
      · norm_num at hdig_z
      · linarith
    have hBz_lt_Bx : B^[j] z < B^[j] x := by
      rw [B_iterate_eq_of_betaCyl hz hj.le, hBx_eq]; nlinarith [pow_pos β_pos j]
    intro hmem; linarith [hmem.2, hBz_ge, hBz_lt_Bx]
  · have hdig_z' : digitB (B^[j] z') = 0 := by
      have hb := hz'.2 j hj; rw [bSeq_def] at hb
      rw [digitB_def] at hb ⊢; split_ifs at hb ⊢ with hlt
      · rfl
      · exact absurd hb.symm h0
    have hrec_div : B^[j] z' ≤ y' / β := by
      rw [Function.iterate_succ_apply', B_eq_of_mem_Icc (B_iterate_mem_Icc hz'_Icc j),
        hdig_z', Int.cast_zero, sub_zero] at hrec
      exact (le_div_iff₀' β_pos).mpr hrec
    have hBx_lt_Bz' : B^[j] x < B^[j] z' := by
      rw [B_iterate_eq_of_betaCyl hz' hj.le, hBx_eq]; nlinarith [pow_pos β_pos j]
    intro hmem; linarith [hmem.1, h_zero_bound hrec_div hBx_lt_Bz']

private lemma digits_before_and_at_hole {α x : ℝ} (hα : α ∈ Ioc (1 : ℝ) β)
    (hx : x ∈ ({1, α - 1} : Set ℝ)) {M : ℕ} {w : List ℤ} (hM_lt : M < w.length)
    (hwM : w.getD M 0 = 1) (hwM1 : M + 1 < w.length → w.getD (M + 1) 0 = 0)
    (hb_pre : ∀ k < M, bSeq (x / α) k = w.getD k 0)
    (hB_no : ∀ j < M, B^[j] (x / α) ∉ Ioc (1 / (β * α)) (1 / β))
    (hB_gt : 1 / (β * α) < B^[M] (x / α)) :
    ∀ k < min (M + 2) w.length, sSeq α x k = w.getD k 0 := by
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  have hxIcc : x ∈ Icc (-1 : ℝ) 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨by norm_num, le_rfl⟩
    · have hleβ : α ≤ β := hα.2; have hβ2 : β < 2 := β_lt_two
      exact ⟨by linarith [hα.1, hleβ, hβ2], by linarith [hα.1]⟩
  obtain ⟨hS_eq, hs_dig, hell_eq⟩ := S_alpha_and_B hα hx
  have hM_le_ell : (M : ℕ∞) ≤ ellAlphaPt α x := by
    rw [hell_eq]; refine le_sInf ?_; rintro _ ⟨r, rfl, hr_mem⟩
    refine Nat.cast_le.mpr ?_; by_contra hlt; exact hB_no r (by omega) hr_mem
  have hSM_gt : 1 / β < (S α)^[M] x := by
    have hα0 : α ≠ 0 := by linarith [hα.1]
    have h1 : 1 / β = α * (1 / (β * α)) := by field_simp
    rw [hS_eq M hM_le_ell, h1]; exact mul_lt_mul_of_pos_left hB_gt (by linarith [hα.1])
  have hsM : sSeq α x M = 1 := by rw [sSeq_def, digitT_eq_one_iff]; exact hSM_gt
  intro k hk; rcases lt_trichotomy k M with hlt | rfl | hgt
  · rw [hs_dig k (lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hM_le_ell), hb_pre k hlt]
  · rw [hsM, hwM]
  · have hk_eq : k = M + 1 := by omega
    subst hk_eq
    have hM1_lt : M + 1 < w.length := lt_of_lt_of_le hk (Nat.min_le_right _ _)
    rw [sSeq_succ_eq_zero_of_ne_zero hαIcc hxIcc (by rw [hsM]; norm_num), hwM1 hM1_lt]

/-- `I_d_determines_expansions`: for any `d ∈ ℳ` and `α ∈ I_d`, the `S_α`-expansions of `1` and
`1 - α` begin with `d` and `φ(d)`, respectively, and `S_α` has matching with matching index
`m(α) = len(d)`. -/
theorem I_d_determines_expansions {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) :
    matchingWord α d.length = d ∧
      List.ofFn (fun i : Fin d.length => eSeq α i) = phiWord d ∧
      HasSMatching α ∧
      matchingIndex α = (d.length : ℕ∞) := by
  by_cases h10 : d = [1, 0]
  · subst h10; rw [matchingInterval_one_zero] at hα
    obtain ⟨_, _, _, _, _, hmatch, hm, hd0, hd1, he0, he1⟩ := orbit_case_i hα
    exact ⟨by simp [matchingWord_def, List.ofFn_succ, hd0, hd1],
      by simp [phiWord_one_zero, List.ofFn_succ, he0, he1], hmatch, hm⟩
  by_cases h1001 : d = [1, 0, 0, 1]
  · subst h1001; rw [matchingInterval_one_zero_zero_one] at hα
    obtain ⟨_, _, hmatch, hm, hds, hes, _⟩ := orbit_case_iii hα
    simp only [Prod.mk.injEq] at hds hes
    refine ⟨by simp [matchingWord_def, List.ofFn_succ, hds.1, hds.2.1, hds.2.2.1, hds.2.2.2],
      ?_, hmatch, hm⟩
    have hphi : phiWord [1, 0, 0, 1] = [0, 0, -1, 0] := by decide
    rw [hphi]; simp [List.ofFn_succ, hes.1, hes.2.1, hes.2.2.1, hes.2.2.2]
  have hdU : IsUnexceptionalM d := ⟨hd, h10, h1001⟩
  have hαIoc : α ∈ Ioc (1 : ℝ) β := (I_delta_nonempty_etc hd).2 hα
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hαIoc.1.le, hαIoc.2⟩
  have hα0 : 0 < α := by linarith [hαIoc.1]
  simp only [matchingInterval_def, h10, ↓reduceIte, mem_Ioo] at hα
  obtain ⟨ham_gt1, _⟩ := one_lt_alphaMinus_and_alphaPlus_lt_β hd.1 h10
  obtain ⟨ham_lt_inv, hinv_lt_hap⟩ := alphaMinus_lt_inv_wordVal_lt_alphaPlus hd.1 h10
  have hap_gt1 : 1 < alphaPlus d := by linarith
  have ham_pos : 0 < alphaMinus d := by linarith
  have hap_pos : 0 < alphaPlus d := by linarith
  have hinv_Ioo : 1 / α ∈ Ioo (1 / alphaPlus d) (1 / alphaMinus d) :=
    ⟨one_div_lt_one_div_of_lt hα0 hα.2, one_div_lt_one_div_of_lt ham_pos hα.1⟩
  have h1minv_Ioo : 1 - 1 / α ∈ Ioo (1 - 1 / alphaMinus d) (1 - 1 / alphaPlus d) :=
    ⟨by linarith [hinv_Ioo.2], by linarith [hinv_Ioo.1]⟩
  set m := d.length
  have hm_eq : d.length = m := rfl
  obtain ⟨hm4, _, _, hap_eq, ham_eq, hcyl_d, hcyl_e⟩ := endpoint_reciprocals_of_unexceptional hdU
  obtain ⟨M_d, hMd_def⟩ : ∃ M_d, M_d = if d.getLastD 0 = 1 then m - 1 else m - 2 := ⟨_, rfl⟩
  obtain ⟨M_e, hMe_def⟩ : ∃ M_e, M_e = if d.getLastD 0 = 1 then m - 2 else m - 1 := ⟨_, rfl⟩
  rw [← hMd_def] at hap_eq hcyl_d; rw [← hMe_def] at ham_eq hcyl_e
  set u_d := d.take M_d
  set u_e := (negWord (phiWord d)).take M_e
  have hMd_lt : M_d < m := by rw [hMd_def]; split_ifs <;> omega
  have hMd_ge : m - 2 ≤ M_d := by rw [hMd_def]; split_ifs <;> omega
  have hMe_lt : M_e < m := by rw [hMe_def]; split_ifs <;> omega
  have hMe_ge : m - 2 ≤ M_e := by rw [hMe_def]; split_ifs <;> omega
  have he_len : (negWord (phiWord d)).length = m := by rw [negWord_length, phiWord_length hd.1]
  have hud_len : u_d.length = M_d := List.length_take_of_le hMd_lt.le
  have hue_len : u_e.length = M_e := List.length_take_of_le (by rw [he_len]; exact hMe_lt.le)
  have hinv_cyl : 1 / α ∈ betaCyl u_d := hcyl_d ⟨hinv_Ioo.1.le, hinv_Ioo.2.le⟩
  have h1minv_cyl : 1 - 1 / α ∈ betaCyl u_e := hcyl_e ⟨h1minv_Ioo.1.le, h1minv_Ioo.2.le⟩
  have hrec := reciprocal_endpt_lem hdU
  have hβ := β_ne_zero
  have hB_no_d : ∀ j < M_d, B^[j] (1 / α) ∉ Ioc (1 / (β * α)) (1 / β) := fun j hj => by
    have hz'_cyl := hcyl_d ⟨(hinv_Ioo.1.trans hinv_Ioo.2).le, le_rfl⟩
    refine not_mem_hole_of_betaCyl_le
      (hcyl_d ⟨le_rfl, (hinv_Ioo.1.trans hinv_Ioo.2).le⟩) hz'_cyl
      (hinv_Ioo.1.trans hinv_Ioo.2) (hud_len ▸ hj)
      (hrec (j + 1)).1 hinv_Ioo.2 hinv_Ioo.1 fun hrec_div _ => ?_
    have hj_pos : 1 ≤ j := by
      by_contra h0j; obtain rfl : j = 0 := by omega
      simp only [Function.iterate_zero_apply] at hrec_div
      have : (1 / alphaMinus d) * β ≤ 1 / alphaMinus d := (le_div_iff₀ β_pos).mp hrec_div
      have : 0 < 1 / alphaMinus d := one_div_pos.mpr ham_pos
      nlinarith [one_lt_β]
    have hdenom_pos : 0 < β ^ j - 1 / β :=
      sub_pos.mpr (lt_trans inv_β_lt_one (one_lt_pow₀ one_lt_β (by omega)))
    have hz'_bound : (β ^ j - 1 / β) * (1 / alphaMinus d) ≤ β ^ j * wordVal (u_d.take j) := by
      rw [B_iterate_eq_of_betaCyl hz'_cyl (hud_len ▸ hj.le)] at hrec_div
      have : β ^ j * (1 / alphaMinus d - wordVal (u_d.take j)) ≤ (1 / β) * (1 / alphaMinus d) := by
        simpa [div_eq_mul_inv, mul_comm] using hrec_div
      linarith
    rw [B_iterate_eq_of_betaCyl hinv_cyl (hud_len ▸ hj.le)]
    have hmul := lt_of_lt_of_le (mul_lt_mul_of_pos_left hinv_Ioo.2 hdenom_pos) hz'_bound
    have h1 : β ^ j * (1 / α - wordVal (u_d.take j)) ≤ (1 / β) * (1 / α) := by linarith
    have h2 : (1 / β) * (1 / α) = 1 / (β * α) := by ring
    linarith
  have hB_no_e : ∀ j < M_e, B^[j] (1 - 1 / α) ∉ Ioc (1 / (β * α)) (1 / β) := fun j hj => by
    refine not_mem_hole_of_betaCyl_le
      (hcyl_e ⟨le_rfl, (h1minv_Ioo.1.trans h1minv_Ioo.2).le⟩)
      (hcyl_e ⟨(h1minv_Ioo.1.trans h1minv_Ioo.2).le, le_rfl⟩)
      (h1minv_Ioo.1.trans h1minv_Ioo.2) (hue_len ▸ hj)
      (hrec (j + 1)).2 h1minv_Ioo.2 h1minv_Ioo.1 fun hrec_div hlt => ?_
    have hap_lt : 1 / (β * alphaPlus d) < 1 / (β * α) :=
      one_div_lt_one_div_of_lt (mul_pos β_pos hα0) (mul_lt_mul_of_pos_left hα.2 β_pos)
    have hdiv_eq : (1 / alphaPlus d) / β = 1 / (β * alphaPlus d) := by ring
    linarith
  have hBM_d : 1 / (β * α) < B^[M_d] (1 / α) := by
    rw [B_iterate_eq_of_betaCyl hinv_cyl (hud_len ▸ le_rfl), List.take_take, Nat.min_self,
      show 1 / (β * α) = (1 / α) / β by ring, div_lt_iff₀ β_pos]
    have h1 := (div_lt_iff₀ (sub_pos.mpr (one_lt_pow₀ one_lt_β (by omega)))).mp
      (hap_eq ▸ hinv_Ioo.1)
    rw [show β ^ M_d * (1 / α - wordVal u_d) * β =
      β ^ (M_d + 1) * (1 / α) - β ^ (M_d + 1) * wordVal u_d by rw [pow_succ β M_d]; ring]
    linarith [show 1 / α * (β ^ (M_d + 1) - 1) = β ^ (M_d + 1) * (1 / α) - 1 / α by ring]
  have hBM_e : 1 / (β * α) < B^[M_e] (1 - 1 / α) := by
    rw [B_iterate_eq_of_betaCyl h1minv_cyl (hue_len ▸ le_rfl), List.take_take, Nat.min_self,
      show 1 / (β * α) = (1 / α) / β by ring, div_lt_iff₀ β_pos]
    have h1 := (div_lt_iff₀ (by positivity [β_pos] : 0 < β ^ (M_e + 1) + 1)).mp
      (ham_eq ▸ h1minv_Ioo.1)
    rw [show β ^ M_e * (1 - 1 / α - wordVal u_e) * β =
      β ^ (M_e + 1) * (1 - 1 / α) - β ^ (M_e + 1) * wordVal u_e by rw [pow_succ β M_e]; ring]
    linarith [show (1 - 1 / α) * (β ^ (M_e + 1) + 1) =
      β ^ (M_e + 1) * (1 - 1 / α) + (1 - 1 / α) by ring]
  have hlast3 := adm_last_three_values hd.1 h10
  have hdig_d : ∀ k < m, dSeq α k = d.getD k 0 := by
    have step (hdM : d.getD M_d 0 = 1) (hdM1 : M_d + 1 < d.length → d.getD (M_d + 1) 0 = 0) :
        ∀ k < m, dSeq α k = d.getD k 0 := fun k hk =>
      digits_before_and_at_hole hαIoc (Or.inl rfl) hMd_lt hdM hdM1
        (fun i hi => by have := hinv_cyl.2 i (hud_len ▸ hi); rwa [getD_take d 0 hi] at this)
        (fun j hj => by simpa [div_one] using hB_no_d j hj) (by simpa [div_one] using hBM_d)
        k (lt_min (by omega) (hm_eq ▸ hk))
    rcases hlast3 with ⟨h1, _, _, hd_m1, _, _, _⟩ | ⟨h0, _, hd_m2, hd_m1, _, _, _⟩
    · have hMd_eq : M_d = m - 1 := by simp only [hMd_def, h1, ↓reduceIte]
      exact step (hMd_eq ▸ hd_m1) (fun h => by omega)
    · have hMd_eq : M_d = m - 2 := by simp only [hMd_def, h0, zero_ne_one, ↓reduceIte]
      exact step (hMd_eq ▸ hd_m2) (fun _ => by rw [hMd_eq]; convert hd_m1 using 2; omega)
  have he_eq_neg (k : ℕ) (hk : k < m) :
      (phiWord d).getD k 0 = -(negWord (phiWord d)).getD k 0 := by
    have hlen_p : (phiWord d).length = m := phiWord_length hd.1
    rw [negWord_def, getD_of_lt (List.map _ _) 0 (by simp; omega), List.getElem_map,
      ← getD_of_lt (phiWord d) 0 (by omega)]; ring
  have hdig_e : ∀ k < m, eSeq α k = (phiWord d).getD k 0 := by
    have hα1_div : (α - 1) / α = 1 - 1 / α := by field_simp [hα0.ne']
    have step (heM : (negWord (phiWord d)).getD M_e 0 = 1)
        (heM1 : M_e + 1 < (negWord (phiWord d)).length →
          (negWord (phiWord d)).getD (M_e + 1) 0 = 0) :
        ∀ k < m, eSeq α k = (phiWord d).getD k 0 := by
      have hres := digits_before_and_at_hole hαIoc (Or.inr rfl) (by rw [he_len]; exact hMe_lt)
        heM heM1
        (fun k hk => by
          have := h1minv_cyl.2 k (hue_len ▸ hk)
          rwa [getD_take (negWord (phiWord d)) 0 hk, ← hα1_div] at this)
        (fun j hj => by simpa [hα1_div] using hB_no_e j hj) (by simpa [hα1_div] using hBM_e)
      intro k hk
      have hneg := hres k (by rw [he_len]; exact lt_min (by omega) hk)
      rw [show α - 1 = -(1 - α) by ring, sSeq_neg, ← eSeq_def] at hneg
      rw [he_eq_neg k hk]; omega
    rcases hlast3 with ⟨h1, _, _, _, _, he_m2, he_m1⟩ | ⟨h0, _, _, _, _, _, he_m1⟩
    · have hMe_eq : M_e = m - 2 := by simp only [hMe_def, h1, ↓reduceIte]
      exact step (hMe_eq ▸ he_m2) (fun _ => by rw [hMe_eq]; convert he_m1 using 2; omega)
    · have hMe_eq : M_e = m - 1 := by simp only [hMe_def, h0, zero_ne_one, ↓reduceIte]
      exact step (hMe_eq ▸ he_m1) (fun h => by omega)
  have hfin_match : HasSMatching α ∧ matchingIndex α = (m : ℕ∞) := by
    refine matching_of_final_digits hαIcc (by omega) ?_
    rw [hdig_d (m - 3) (by omega), hdig_d (m - 2) (by omega), hdig_d (m - 1) (by omega),
      hdig_e (m - 3) (by omega), hdig_e (m - 2) (by omega), hdig_e (m - 1) (by omega),
      he_eq_neg (m - 3) (by omega), he_eq_neg (m - 2) (by omega), he_eq_neg (m - 1) (by omega)]
    dsimp only [m]
    rcases hlast3 with ⟨_, hd0, hd1, hd2, he0, he1, he2⟩ | ⟨_, hd0, hd1, hd2, he0, he1, he2⟩
    · exact Or.inr (by simp only [hd0, hd1, hd2, he0, he1, he2, neg_zero])
    · exact Or.inl (by simp only [hd0, hd1, hd2, he0, he1, he2, neg_zero])
  refine ⟨?_, ?_, hfin_match.1, hfin_match.2⟩
  · exact list_ext_getD (matchingWord_length α m) fun i hi => by
      rw [matchingWord_length] at hi; rw [matchingWord_getD_of_lt α hi, hdig_d i hi]
  · refine list_ext_getD (by simp [m, phiWord_length hd.1]) fun i hi => ?_
    simp only [List.length_ofFn] at hi
    rw [getD_of_lt _ 0 (by simp only [List.length_ofFn]; exact hi)]
    simp only [List.getElem_ofFn, hdig_e i hi]

/-! ### Every matching parameter lies in `I_d` (`matching_intervals_thm`) -/

/-- `matching_intervals_thm`: if `α ∈ [1, β]` has matching with index `m(α) = m`, then `α ∈ I_d`
for the matching word `d = matchingWord α m`. -/
theorem matching_intervals_thm {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {m : ℕ}
    (hm : matchingIndex α = (m : ℕ∞)) :
    α ∈ matchingInterval (matchingWord α m) := by
  have hβ := β_ne_zero
  obtain ⟨hd_propM, _, hphi_getD⟩ := matching_implies_property_M hα hm
  have hm_top := (matchingIndex_lt_top_iff hα).mpr (hm ▸ ENat.natCast_lt_top m)
  rcases eq_or_lt_of_le hα.1 with rfl | h1lt
  · exact absurd hm_top orbit_case_vi.2.2
  have hαIoc : α ∈ Ioc (1 : ℝ) β := ⟨h1lt, hα.2⟩
  by_cases hgt_sq : 1 + 1 / β ^ 2 < α
  · obtain ⟨_, _, _, _, _, _, hm2, hd0, hd1, _, _⟩ := orbit_case_i ⟨hgt_sq, hα.2⟩
    obtain rfl : m = 2 := Nat.cast_injective (hm.symm.trans hm2)
    rw [show matchingWord α 2 = [1, 0] by simp [matchingWord_def, List.ofFn_succ, hd0, hd1],
      matchingInterval_one_zero]
    exact ⟨hgt_sq, hα.2⟩
  push Not at hgt_sq
  rcases eq_or_lt_of_le hgt_sq with rfl | hlt_sq
  · exact absurd hm_top orbit_case_ii.2.2.1
  by_cases hgt_cube : 1 + 1 / β ^ 3 < α
  · obtain ⟨_, _, _, hm4, hds, _, _⟩ := orbit_case_iii ⟨hgt_cube, hlt_sq⟩
    simp only [Prod.mk.injEq] at hds
    obtain rfl : m = 4 := Nat.cast_injective (hm.symm.trans hm4)
    rw [show matchingWord α 4 = [1, 0, 0, 1] by
      simp [matchingWord_def, List.ofFn_succ, hds.1, hds.2.1, hds.2.2.1, hds.2.2.2],
      matchingInterval_one_zero_zero_one]
    exact ⟨hgt_cube, hlt_sq⟩
  push Not at hgt_cube
  rcases eq_or_lt_of_le hgt_cube with rfl | hlt_cube
  · exact absurd hm_top orbit_case_iv.2.2.1
  have hdU := isUnexceptionalM_matchingWord ⟨h1lt, hlt_cube⟩ hm
  obtain ⟨d, hd_def⟩ : ∃ d, d = matchingWord α m := ⟨_, rfl⟩
  rw [← hd_def] at hd_propM hphi_getD hdU ⊢
  have hd_len : d.length = m := by rw [hd_def, matchingWord_length]
  have hm4 : 4 ≤ m := hd_len ▸ adm_length_ge_four hd_propM.1 hdU.2.1
  simp only [matchingInterval_def, hdU.2.1, ↓reduceIte, mem_Ioo]
  obtain ⟨ham_gt1, _⟩ := one_lt_alphaMinus_and_alphaPlus_lt_β hd_propM.1 hdU.2.1
  obtain ⟨ham_lt_inv, hinv_lt_hap⟩ := alphaMinus_lt_inv_wordVal_lt_alphaPlus hd_propM.1 hdU.2.1
  have hap_gt1 : 1 < alphaPlus d := by linarith
  have ham_pos : 0 < alphaMinus d := by linarith
  have hap_pos : 0 < alphaPlus d := by linarith
  have hα0 : 0 < α := by linarith [hα.1]
  have ham_lt_v : 1 / alphaPlus d < wordVal d := by
    simpa [one_div_one_div] using one_div_lt_one_div_of_lt (lt_trans ham_pos ham_lt_inv) hinv_lt_hap
  have hv_lt_am : wordVal d < 1 / alphaMinus d := by
    simpa [one_div_one_div] using one_div_lt_one_div_of_lt ham_pos ham_lt_inv
  rw [← one_div_lt_one_div hα0 ham_pos, ← one_div_lt_one_div hap_pos hα0]
  obtain ⟨_, hMd_val, hMe_val, hap_eq, ham_eq, _, _⟩ := endpoint_reciprocals_of_unexceptional hdU
  simp only [hd_len] at hMd_val hMe_val hap_eq ham_eq
  obtain ⟨M_d, hMd_def⟩ : ∃ M_d, M_d = if d.getLastD 0 = 1 then m - 1 else m - 2 := ⟨_, rfl⟩
  obtain ⟨M_e, hMe_def⟩ : ∃ M_e, M_e = if d.getLastD 0 = 1 then m - 2 else m - 1 := ⟨_, rfl⟩
  rw [← hMd_def] at hMd_val hap_eq; rw [← hMe_def] at hMe_val ham_eq
  have hMd_lt : M_d < m := by rw [hMd_def]; split_ifs <;> omega
  have hMe_lt : M_e < m := by rw [hMe_def]; split_ifs <;> omega
  have hlast3 := adm_last_three_values hd_propM.1 hdU.2.1
  have hℓ_lt : ellAlpha α < ⊤ := (ell_alpha_iff_matching hαIoc).mp hm_top
  obtain ⟨M, hM_eq⟩ := ENat.ne_top_iff_exists.mp hℓ_lt.ne
  have hm_add := matchingIndex_eq_ellAlpha_add hαIoc hℓ_lt
  rw [hm, ← hM_eq] at hm_add
  have hm_le_M2 : m ≤ M + 2 := by
    rcases hm_add with h1 | h2
    · have : m ≤ M + 1 := by exact_mod_cast h1.le
      omega
    · exact_mod_cast h2.le
  have hM_lt_m : M < m := by
    rcases hm_add with h1 | h2
    · have : m = M + 1 := by exact_mod_cast h1
      omega
    · have : m = M + 2 := by exact_mod_cast h2
      omega
  have mem_sInf_nat {P : ℕ → Prop} (h : sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ P k} = (M : ℕ∞)) : P M := by
    have hne : {j : ℕ∞ | ∃ k : ℕ, j = k ∧ P k}.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, sInf_empty] at h
      exact ENat.natCast_ne_top M h.symm
    obtain ⟨k, hk, hPk⟩ := h ▸ csInf_mem hne; obtain rfl := Nat.cast_injective hk.symm; exact hPk
  have hM_hole : (S α)^[M] 1 ∈ Ioc (1 / β) (α / β) ∨
      (S α)^[M] (1 - α) ∈ Ico (-(α / β)) (-(1 / β)) := by
    have hmin : min (ellAlphaPt α 1) (ellAlphaPt α (1 - α)) = (M : ℕ∞) := hM_eq.symm
    rcases min_choice (ellAlphaPt α 1) (ellAlphaPt α (1 - α)) with h1 | h2
    · left; rw [h1, ellAlphaPt_one_eq_sInf_hole hαIoc] at hmin; exact mem_sInf_nat hmin
    · right; rw [h2, ellAlphaPt_one_sub_eq_sInf_hole hαIoc] at hmin; exact mem_sInf_nat hmin
  rcases hM_hole with hMd_mem | hMe_mem
  · have hM_eq_Md : M = M_d := by
      have hd_M : d.getD M 0 = 1 := by
        rw [hd_def, matchingWord_getD_of_lt α hM_lt_m, dSeq_def, sSeq_def,
          digitT_eq_one_iff.mpr hMd_mem.1]
      rcases hlast3 with ⟨h1, _, hdm2, _, _, _, _⟩ | ⟨h0, _, _, hdm1, _, _, _⟩
      · have hMd_eq : M_d = m - 1 := by simp only [hMd_def, h1, ↓reduceIte]
        rw [hd_len] at hdm2
        have hne : M ≠ m - 2 := fun h => by rw [h, hdm2] at hd_M; norm_num at hd_M
        rw [hMd_eq]; omega
      · have hMd_eq : M_d = m - 2 := by simp only [hMd_def, h0, zero_ne_one, ↓reduceIte]
        rw [hd_len] at hdm1
        have hne : M ≠ m - 1 := fun h => by rw [h, hdm1] at hd_M; norm_num at hd_M
        rw [hMd_eq]; omega
    subst M
    have hSM_eq : (S α)^[M_d] 1 = β ^ M_d * (1 - α * wordVal (d.take M_d)) := by
      rw [S_iterate_eq, wordVal_def, List.length_take_of_le (by rw [hd_len]; exact hMd_lt.le)]
      refine congrArg (fun s => β ^ M_d * (1 - α * s)) (Finset.sum_congr rfl fun j hj => ?_)
      have hj_lt := Finset.mem_range.mp hj
      rw [← dSeq_def, getD_take d 0 hj_lt, ← matchingWord_getD_of_lt α (hj_lt.trans hM_lt_m),
        ← hd_def]
    rw [hSM_eq, mem_Ioc] at hMd_mem
    have hpow1 : β ^ (M_d + 1) = β ^ M_d * β := pow_succ β M_d
    have h1 : 1 < β ^ (M_d + 1) * (1 - α * wordVal (d.take M_d)) := by
      have := mul_lt_mul_of_pos_right hMd_mem.1 β_pos; rw [one_div_mul_cancel hβ] at this
      nlinarith [show β ^ (M_d + 1) * (1 - α * wordVal (d.take M_d)) =
        β ^ M_d * (1 - α * wordVal (d.take M_d)) * β by rw [hpow1]; ring]
    have h2 : β ^ (M_d + 1) * (1 - α * wordVal (d.take M_d)) ≤ α := by
      have := mul_le_mul_of_nonneg_right hMd_mem.2 β_pos.le; rw [div_mul_cancel₀ _ hβ] at this
      nlinarith [show β ^ (M_d + 1) * (1 - α * wordVal (d.take M_d)) =
        β ^ M_d * (1 - α * wordVal (d.take M_d)) * β by rw [hpow1]; ring]
    have hlower : 1 / alphaPlus d < 1 / α := by
      have hden_pos : 0 < β ^ (M_d + 1) - 1 := sub_pos.mpr (one_lt_pow₀ one_lt_β (by omega))
      rw [hap_eq, div_lt_div_iff₀ hden_pos hα0, one_mul]; nlinarith
    have hupper : 1 / α ≤ wordVal d := by
      rw [div_le_iff₀' hα0]
      have hpow_ne : β ^ (M_d + 1) ≠ 0 := pow_ne_zero _ hβ
      have hmul : α * wordVal d * β ^ (M_d + 1) =
          α * β ^ (M_d + 1) * wordVal (d.take M_d) + α := by rw [hMd_val]; field_simp; ring
      nlinarith [pow_pos β_pos (M_d + 1)]
    exact ⟨lt_of_le_of_lt hupper hv_lt_am, hlower⟩
  · have hlen_p : (phiWord d).length = m := by rw [phiWord_length hd_propM.1, hd_len]
    have he_neg (i : ℕ) (hi : i < m) :
        (phiWord d).getD i 0 = -(negWord (phiWord d)).getD i 0 := by
      rw [negWord_def, getD_of_lt (List.map _ _) 0 (by simp [hlen_p]; omega), List.getElem_map,
        ← getD_of_lt (phiWord d) 0 (by omega)]; ring
    have hM_eq_Me : M = M_e := by
      have he_M : (phiWord d).getD M 0 = -1 := by
        rw [hphi_getD M hM_lt_m, eSeq_def, sSeq_def, digitT_eq_neg_one_iff.mpr hMe_mem.2]
      rcases hlast3 with ⟨h1, _, _, _, _, _, hem1⟩ | ⟨h0, _, _, _, _, hem2, _⟩
      · have hMe_eq : M_e = m - 2 := by simp only [hMe_def, h1, ↓reduceIte]
        rw [hd_len] at hem1
        have hne : M ≠ m - 1 := fun h => by
          rw [h, he_neg (m - 1) (by omega), hem1] at he_M; norm_num at he_M
        rw [hMe_eq]; omega
      · have hMe_eq : M_e = m - 1 := by simp only [hMe_def, h0, zero_ne_one, ↓reduceIte]
        rw [hd_len] at hem2
        have hne : M ≠ m - 2 := fun h => by
          rw [h, he_neg (m - 2) (by omega), hem2] at he_M; norm_num at he_M
        rw [hMe_eq]; omega
    subst M
    have hSM_eq : (S α)^[M_e] (1 - α) =
        β ^ M_e * (1 - α * (1 - wordVal ((negWord (phiWord d)).take M_e))) := by
      rw [S_iterate_eq, wordVal_def, List.length_take_of_le (by rw [negWord_length]; omega)]
      have hsum_eq : ∑ j ∈ Finset.range M_e, (sSeq α (1 - α) j : ℝ) / β ^ (j + 1) =
          -∑ j ∈ Finset.range M_e,
            (((negWord (phiWord d)).take M_e).getD j 0 : ℝ) / β ^ (j + 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt := Finset.mem_range.mp hj
        rw [← eSeq_def, ← hphi_getD j (hj_lt.trans hM_lt_m),
          getD_take (negWord (phiWord d)) 0 hj_lt, he_neg j (hj_lt.trans hM_lt_m),
          Int.cast_neg, neg_div]
      rw [hsum_eq]; ring
    rw [hSM_eq, mem_Ico] at hMe_mem
    have hpow1 : β ^ (M_e + 1) = β ^ M_e * β := pow_succ β M_e
    have h1 : -α ≤ β ^ (M_e + 1) * (1 - α * (1 - wordVal ((negWord (phiWord d)).take M_e))) := by
      have := mul_le_mul_of_nonneg_right hMe_mem.1 β_pos.le
      rw [neg_mul, div_mul_cancel₀ _ hβ] at this
      nlinarith [show β ^ (M_e + 1) * (1 - α * (1 - wordVal ((negWord (phiWord d)).take M_e))) =
        β ^ M_e * (1 - α * (1 - wordVal ((negWord (phiWord d)).take M_e))) * β by rw [hpow1]; ring]
    have h2 : β ^ (M_e + 1) * (1 - α * (1 - wordVal ((negWord (phiWord d)).take M_e))) < -1 := by
      have := mul_lt_mul_of_pos_right hMe_mem.2 β_pos; rw [neg_mul, one_div_mul_cancel hβ] at this
      nlinarith [show β ^ (M_e + 1) * (1 - α * (1 - wordVal ((negWord (phiWord d)).take M_e))) =
        β ^ M_e * (1 - α * (1 - wordVal ((negWord (phiWord d)).take M_e))) * β by rw [hpow1]; ring]
    have hle_v : wordVal d ≤ 1 / α := by
      rw [le_div_iff₀' hα0]
      have hpow_ne : β ^ (M_e + 1) ≠ 0 := pow_ne_zero _ hβ
      have heq1 : β ^ (M_e + 1) * (1 - α * (1 - wordVal ((negWord (phiWord d)).take M_e))) =
          β ^ (M_e + 1) - β ^ (M_e + 1) * (α * wordVal d) - α := by
        rw [hMe_val]; field_simp; ring
      exact le_of_mul_le_mul_left
        (by linarith : β ^ (M_e + 1) * (α * wordVal d) ≤ β ^ (M_e + 1) * 1)
        (pow_pos β_pos (M_e + 1))
    have hupper : 1 / α < 1 / alphaMinus d := by
      have hden_pos : 0 < β ^ (M_e + 1) + 1 := by positivity [β_pos]
      have ham_inv : 1 / alphaMinus d =
          (β ^ (M_e + 1) * (1 - wordVal ((negWord (phiWord d)).take M_e))) /
            (β ^ (M_e + 1) + 1) := by
        have := congrArg (fun t => 1 - t) ham_eq
        rw [sub_sub_cancel] at this; rw [this, one_sub_div hden_pos.ne']; ring
      rw [ham_inv, lt_div_iff₀ hden_pos, div_mul_eq_mul_div, one_mul, div_lt_iff₀' hα0]
      have hlin : β ^ (M_e + 1) * (1 - α * (1 - wordVal ((negWord (phiWord d)).take M_e))) =
          β ^ (M_e + 1) - α * (β ^ (M_e + 1) * (1 - wordVal ((negWord (phiWord d)).take M_e))) := by
        ring
      linarith
    exact ⟨hupper, lt_of_lt_of_le ham_lt_v hle_v⟩

/-! ### Matching classification (`matching_iff_property_M`, `es_classified`), measure,
  and density -/

/-- The matching intervals `{I_d}_{d ∈ ℳ}` are pairwise disjoint. -/
theorem pairwiseDisjoint_matchingInterval :
    {d : List ℤ | HasPropertyM d}.PairwiseDisjoint matchingInterval := by
  intro d₁ hd₁ d₂ hd₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro α hα₁ hα₂
  obtain ⟨hw₁, _, _, hm₁⟩ := I_d_determines_expansions hd₁ hα₁
  obtain ⟨hw₂, _, _, hm₂⟩ := I_d_determines_expansions hd₂ hα₂
  have hlen : d₁.length = d₂.length := Nat.cast_injective (hm₁.symm.trans hm₂)
  exact hne (hw₁.symm.trans (by rw [hlen]; exact hw₂))

/-- The set of matching parameters in `[1, β]` is the disjoint union `⋃_{d ∈ ℳ} I_d`. -/
theorem matching_set_eq_biUnion :
    {α ∈ Icc (1 : ℝ) β | HasSMatching α} =
      ⋃ (d : List ℤ) (_ : HasPropertyM d), matchingInterval d := by
  ext α; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  refine ⟨fun ⟨hα, hmatch⟩ => ?_, fun ⟨d, hd, hαd⟩ =>
    ⟨matchingInterval_subset_Icc hd hαd, (I_d_determines_expansions hd hαd).2.2.1⟩⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ((matchingIndex_lt_top_iff hα).mp hmatch).ne
  exact ⟨matchingWord α m, (matching_implies_property_M hα hm.symm).1,
    matching_intervals_thm hα hm.symm⟩

/-- `matching_iff_property_M`: `ℳ` classifies the matching words of `S_α`, and `{I_d}_{d ∈ ℳ}`
classifies the maximal matching intervals. -/
theorem matching_iff_property_M :
    (∀ d : List ℤ, HasPropertyM d ↔
      ∃ α ∈ Icc (1 : ℝ) β, HasSMatching α ∧
        ∃ m : ℕ, matchingIndex α = (m : ℕ∞) ∧ matchingWord α m = d) ∧
    (∀ d : List ℤ, HasPropertyM d →
      matchingInterval d =
        {α ∈ Icc (1 : ℝ) β | HasSMatching α ∧
          ∃ m : ℕ, matchingIndex α = (m : ℕ∞) ∧ matchingWord α m = d}) := by
  refine ⟨fun d => ⟨fun hd => ?_, fun ⟨α, hα, _, m, hm, hd_eq⟩ =>
    hd_eq ▸ (matching_implies_property_M hα hm).1⟩, fun d hd => ?_⟩
  · obtain ⟨α, hαd⟩ := (I_delta_nonempty_etc hd).1
    obtain ⟨hw, _, hmatch, hm⟩ := I_d_determines_expansions hd hαd
    exact ⟨α, matchingInterval_subset_Icc hd hαd, hmatch, d.length, hm, hw⟩
  · ext α; simp only [mem_ofPred_eq]
    refine ⟨fun hαd => ?_, fun ⟨hα, _, m, hm, heq⟩ => heq ▸ matching_intervals_thm hα hm⟩
    obtain ⟨hw, _, hmatch, hm⟩ := I_d_determines_expansions hd hαd
    exact ⟨matchingInterval_subset_Icc hd hαd, hmatch, d.length, hm, hw⟩

/-- Injectivity of the companion map `φ` on `{d | HasPropertyM d}` (`es_classified`). -/
theorem phiWord_injOn_propertyM : Set.InjOn phiWord {d : List ℤ | HasPropertyM d} := by
  intro d₁ hd₁ d₂ hd₂ hphi
  have hlen : d₁.length = d₂.length := by
    rw [← phiWord_length hd₁.1, hphi, phiWord_length hd₂.1]
  have hval : wordVal d₁ = wordVal d₂ := by
    have h1 := (property_M_difference hd₁.1).1
    have h2 := (property_M_difference hd₂.1).1
    rw [hphi] at h1; linarith
  have hp : padZero d₁ = padZero d₂ := by
    rcases seqLt_trichotomy (padZero d₁) (padZero d₂) with hlt | heq | hgt
    · linarith [(wordVal_lt_iff_seqLt (isBinaryNoConsecOnes_of_adm hd₁.1)
        (isBinaryNoConsecOnes_of_adm hd₂.1)).mpr hlt]
    · exact heq
    · linarith [(wordVal_lt_iff_seqLt (isBinaryNoConsecOnes_of_adm hd₂.1)
        (isBinaryNoConsecOnes_of_adm hd₁.1)).mpr hgt]
  exact list_ext_getD hlen fun i _ => congrFun hp i

/-- `es_classified`: `φ(ℳ)` classifies the first `m(α)` digits of the `S_α`-expansions of
`1 - α` on matching parameters, and `{I_d}_{d ∈ ℳ}` classifies the corresponding maximal
parameter intervals. -/
theorem es_classified :
    (∀ e : List ℤ, e ∈ phiWord '' {d : List ℤ | HasPropertyM d} ↔
      ∃ α ∈ Icc (1 : ℝ) β, HasSMatching α ∧
        ∃ m : ℕ, matchingIndex α = (m : ℕ∞) ∧
          List.ofFn (fun i : Fin m => eSeq α i) = e) ∧
    (∀ d : List ℤ, HasPropertyM d →
      matchingInterval d =
        {α ∈ Icc (1 : ℝ) β | HasSMatching α ∧
          ∃ m : ℕ, matchingIndex α = (m : ℕ∞) ∧
            List.ofFn (fun i : Fin m => eSeq α i) = phiWord d}) := by
  refine ⟨fun e => ⟨?_, fun ⟨α, hα, _, m, hm, he_eq⟩ => ?_⟩, fun d hd => ?_⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨α, hαd⟩ := (I_delta_nonempty_etc hd).1
    obtain ⟨_, he, hmatch, hm⟩ := I_d_determines_expansions hd hαd
    exact ⟨α, matchingInterval_subset_Icc hd hαd, hmatch, d.length, hm, he⟩
  · obtain ⟨hd, he, _⟩ := matching_implies_property_M hα hm
    exact ⟨matchingWord α m, hd, he.trans he_eq⟩
  · ext α; simp only [mem_ofPred_eq]
    refine ⟨fun hαd => ?_, fun ⟨hα, _, m, hm, he_eq⟩ => ?_⟩
    · obtain ⟨_, he, hmatch, hm⟩ := I_d_determines_expansions hd hαd
      exact ⟨matchingInterval_subset_Icc hd hαd, hmatch, d.length, hm, he⟩
    · obtain ⟨hd', he', _⟩ := matching_implies_property_M hα hm
      rw [← phiWord_injOn_propertyM hd' hd (he'.trans he_eq)]
      exact matching_intervals_thm hα hm

/-- The collection `ℳ` of words satisfying Property `M` is countable. -/
theorem countable_propertyM : {d : List ℤ | HasPropertyM d}.Countable :=
  Set.to_countable _

/-- Each matching interval `I_d` (`d ∈ ℳ`) is open in the subspace topology of `[1, β]`. -/
theorem isOpen_subspace_matchingInterval {d : List ℤ} (hd : HasPropertyM d) :
    IsOpen (((↑) : Icc (1 : ℝ) β → ℝ) ⁻¹' matchingInterval d) := by
  by_cases h10 : d = [1, 0]
  · subst h10; rw [matchingInterval_one_zero,
      show (((↑) : Icc (1 : ℝ) β → ℝ) ⁻¹' Ioc (1 + 1 / β ^ 2) β) =
        (((↑) : Icc (1 : ℝ) β → ℝ) ⁻¹' Ioo (1 + 1 / β ^ 2) (β + 1)) by
        ext ⟨x, hx⟩; simp only [mem_preimage, mem_Ioc, mem_Ioo]
        exact ⟨fun h => ⟨h.1, by linarith [hx.2]⟩, fun h => ⟨h.1, hx.2⟩⟩]
    exact isOpen_Ioo.preimage continuous_subtype_val
  · simp only [matchingInterval_def, h10, ↓reduceIte]
    exact isOpen_Ioo.preimage continuous_subtype_val

/-- Every unexceptional or length-4 matching interval `I_d` (`d ≠ [1, 0]`) is open in `ℝ`. -/
theorem isOpen_matchingInterval_of_ne {d : List ℤ} (hne : d ≠ [1, 0]) :
    IsOpen (matchingInterval d) := by
  simp only [matchingInterval_def, hne, ↓reduceIte]; exact isOpen_Ioo

/-- Full Lebesgue measure: the complement of `⋃_{d ∈ ℳ} I_d` in `[1, β]` has measure `0`. -/
theorem volume_Icc_diff_biUnion_matchingInterval :
    volume (Icc (1 : ℝ) β \ ⋃ (d : List ℤ) (_ : HasPropertyM d), matchingInterval d) = 0 := by
  rw [show Icc (1 : ℝ) β \ ⋃ (d : List ℤ) (_ : HasPropertyM d), matchingInterval d =
      {α ∈ Icc (1 : ℝ) β | ¬ HasSMatching α} by
    rw [← matching_set_eq_biUnion]; ext α; simp only [Set.mem_sdiff, mem_ofPred_eq]; tauto]
  exact volume_not_hasSMatching

/-- Every nondegenerate subinterval `(a, b) ⊆ [1, β]` contains a parameter in `⋃_{d ∈ ℳ} I_d`. -/
theorem exists_mem_Ioo_matchingInterval {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ β) :
    ∃ α ∈ Ioo a b, ∃ d : List ℤ, HasPropertyM d ∧ α ∈ matchingInterval d := by
  have hsub_Icc : Ioo a b ⊆ Icc (1 : ℝ) β := fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  have hnonempty : (Ioo a b ∩ {α : ℝ | HasSMatching α}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub_null : Ioo a b ⊆ {α ∈ Icc (1 : ℝ) β | ¬ HasSMatching α} := fun x hx =>
      ⟨hsub_Icc hx, fun hm => by
        have : x ∈ Ioo a b ∩ {α : ℝ | HasSMatching α} := ⟨hx, hm⟩; rwa [hemp] at this⟩
    have hvol0 : volume (Ioo a b) = 0 := measure_mono_null hsub_null volume_not_hasSMatching
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0; linarith
  obtain ⟨α, hαab, hmatch⟩ := hnonempty
  have hmem : α ∈ ⋃ (d : List ℤ) (_ : HasPropertyM d), matchingInterval d := by
    rw [← matching_set_eq_biUnion]; exact ⟨hsub_Icc hαab, hmatch⟩
  simp only [mem_iUnion, exists_prop] at hmem
  obtain ⟨d, hd, hαd⟩ := hmem; exact ⟨α, hαab, d, hd, hαd⟩

/-- Topological density: `⋃_{d ∈ ℳ} I_d` is dense in `[1, β]`. -/
theorem dense_subspace_biUnion_matchingInterval :
    Dense (((↑) : Icc (1 : ℝ) β → ℝ) ⁻¹'
      (⋃ (d : List ℤ) (_ : HasPropertyM d), matchingInterval d)) := by
  rw [Metric.dense_iff]; rintro ⟨x, hx⟩ r hr
  have hab : max 1 (x - r / 2) < min β (x + r / 2) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨one_lt_β, by linarith [hx.2, hr]⟩, ⟨by linarith [hx.1, hr], by linarith⟩⟩
  obtain ⟨α, hαab, d, hd, hαd⟩ :=
    exists_mem_Ioo_matchingInterval (le_max_left 1 _) hab (min_le_left β _)
  refine ⟨⟨α, (le_max_left 1 _).trans hαab.1.le, hαab.2.le.trans (min_le_left β _)⟩, ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 := lt_of_le_of_lt (le_max_right 1 (x - r / 2)) hαab.1
    have h2 := lt_of_lt_of_le hαab.2 (min_le_right β (x + r / 2))
    constructor <;> linarith
  · simp only [mem_preimage, mem_iUnion, exists_prop]; exact ⟨d, hd, hαd⟩

/-! ### `T_α`-word classification and concrete example -/

/-- Forget each non-terminal `0` immediately following `1` in a finite word. -/
@[expose] def tWordD : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | 1 :: 0 :: c :: rest => 1 :: tWordD (c :: rest)
  | a :: b :: rest => a :: tWordD (b :: rest)

/-- Forget each non-terminal `0` immediately following `-1` in a finite word. -/
@[expose] def forgetZeroAfterNegOne : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | (-1) :: 0 :: c :: rest => (-1) :: forgetZeroAfterNegOne (c :: rest)
  | a :: b :: rest => a :: forgetZeroAfterNegOne (b :: rest)

/-- The `T_α`-word `e'` obtained by dropping the initial `0` of `φ(d)` and forgetting each
non-terminal `0` immediately following `-1`. -/
@[expose] def tWordE (d : List ℤ) : List ℤ :=
  forgetZeroAfterNegOne (phiWord d).tail

private lemma tWordD_two (a b : ℤ) : tWordD [a, b] = [a, b] := by
  by_cases ha : a = 1 <;> by_cases hb : b = 0 <;> simp [tWordD, ha, hb]

private lemma tWordD_cons_cons_cons {a b : ℤ} (hab : ¬ (a = 1 ∧ b = 0))
    (c : ℤ) (rest : List ℤ) :
    tWordD (a :: b :: c :: rest) = a :: tWordD (b :: c :: rest) := by
  by_cases ha : a = 1
  · have hb : b ≠ 0 := fun h => hab ⟨ha, h⟩
    subst ha; simp [tWordD, hb]
  · simp [tWordD, ha]

private lemma forgetZeroAfterNegOne_two (a b : ℤ) :
    forgetZeroAfterNegOne [a, b] = [a, b] := by
  by_cases ha : a = -1 <;> by_cases hb : b = 0 <;> simp [forgetZeroAfterNegOne, ha, hb]

private lemma forgetZeroAfterNegOne_cons_cons_cons {a b : ℤ} (hab : ¬ (a = -1 ∧ b = 0))
    (c : ℤ) (rest : List ℤ) :
    forgetZeroAfterNegOne (a :: b :: c :: rest) =
      a :: forgetZeroAfterNegOne (b :: c :: rest) := by
  by_cases ha : a = -1
  · have hb : b ≠ 0 := fun h => hab ⟨ha, h⟩
    subst ha; simp [forgetZeroAfterNegOne, hb]
  · simp [forgetZeroAfterNegOne, ha]

private lemma negWord_cons (a : ℤ) (w : List ℤ) : negWord (a :: w) = -a :: negWord w := rfl

private lemma negWord_nil : negWord [] = [] := rfl

private lemma tail_negWord (w : List ℤ) : (negWord w).tail = negWord w.tail := by
  cases w <;> rfl

private lemma getD_tail (l : List ℤ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> rfl

private lemma negWord_inj {u v : List ℤ} (h : negWord u = negWord v) : u = v := by
  simpa [negWord_negWord] using congrArg negWord h

private lemma tail_eq_drop {α : Type*} (l : List α) : l.tail = l.drop 1 := by
  cases l <;> rfl

private lemma forgetZeroAfterNegOne_eq_negWord_tWordD_aux (n : ℕ) :
    ∀ w : List ℤ, w.length = n →
      forgetZeroAfterNegOne w = negWord (tWordD (negWord w)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · rfl
    · simp [forgetZeroAfterNegOne, negWord_def, tWordD]
    · rw [forgetZeroAfterNegOne_two, negWord_cons, negWord_cons, negWord_nil,
        tWordD_two, negWord_cons, negWord_cons, negWord_nil, neg_neg, neg_neg]
    · by_cases hab : a = -1 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := hab
        have h1 : forgetZeroAfterNegOne ((-1 : ℤ) :: 0 :: c :: rest) =
            (-1 : ℤ) :: forgetZeroAfterNegOne (c :: rest) := rfl
        have h2 : tWordD (negWord ((-1 : ℤ) :: 0 :: c :: rest)) =
            1 :: tWordD (negWord (c :: rest)) := by
          rw [negWord_cons, negWord_cons, negWord_cons]; simp [tWordD]
        rw [h1, h2, negWord_cons, ih (c :: rest).length (by simp [← hn]) (c :: rest) rfl]
      · have hab' : ¬ (-a = 1 ∧ -b = 0) := fun ⟨h1, h2⟩ => hab ⟨by omega, by omega⟩
        rw [forgetZeroAfterNegOne_cons_cons_cons hab, negWord_cons, negWord_cons, negWord_cons,
          tWordD_cons_cons_cons hab']
        have ih' := ih (b :: c :: rest).length (by simp [← hn]) (b :: c :: rest) rfl
        rw [negWord_cons, negWord_cons] at ih'
        rw [negWord_cons, ih', neg_neg]

private lemma forgetZeroAfterNegOne_eq_negWord_tWordD (w : List ℤ) :
    forgetZeroAfterNegOne w = negWord (tWordD (negWord w)) :=
  forgetZeroAfterNegOne_eq_negWord_tWordD_aux w.length w rfl

private def invTWordD : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | 1 :: b :: rest => 1 :: 0 :: invTWordD (b :: rest)
  | a :: b :: rest => a :: invTWordD (b :: rest)

private lemma tWordD_ne_nil {a : ℤ} (rest : List ℤ) : tWordD (a :: rest) ≠ [] := by
  rcases rest with _ | ⟨b, _ | ⟨c, rest'⟩⟩
  · simp [tWordD]
  · rw [tWordD_two]; simp
  · by_cases hab : a = 1 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      have h : tWordD ((1 : ℤ) :: 0 :: c :: rest') = 1 :: tWordD (c :: rest') := rfl
      rw [h]; simp
    · rw [tWordD_cons_cons_cons hab]; simp

private lemma invTWordD_tWordD_aux (n : ℕ) :
    ∀ u : List ℤ, u.length = n → IsBinaryNoConsecOnes u →
      ((∃ pre, u = pre ++ [1, 0]) → invTWordD (tWordD u) = u ++ [0]) ∧
      ((¬ ∃ pre, u = pre ++ [1, 0]) → invTWordD (tWordD u) = u) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hn hu
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨fun ⟨pre, h⟩ => by simp at h, fun _ => rfl⟩
    · have hex : ¬ ∃ pre, [a] = pre ++ [1, 0] := fun ⟨pre, h⟩ => by
        have := congrArg List.length h; simp at this
      exact ⟨fun h => absurd h hex, fun _ => rfl⟩
    · rw [tWordD_two]
      rcases hu.1 a (by simp) with rfl | rfl <;> rcases hu.1 b (by simp) with rfl | rfl
      · have hex : ¬ ∃ pre, ([0, 0] : List ℤ) = pre ++ [1, 0] := fun ⟨pre, h⟩ => by
          rcases pre with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp at h
        exact ⟨fun h => absurd h hex, fun _ => rfl⟩
      · have hex : ¬ ∃ pre, ([0, 1] : List ℤ) = pre ++ [1, 0] := fun ⟨pre, h⟩ => by
          rcases pre with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp at h
        exact ⟨fun h => absurd h hex, fun _ => rfl⟩
      · exact ⟨fun _ => rfl, fun h => absurd ⟨[], rfl⟩ h⟩
      · have h01 := hu.2 0 (by simp); simp at h01
    · have hu1 : IsBinaryNoConsecOnes (b :: c :: rest) := by
        simpa using isBinaryNoConsecOnes_drop hu 1
      have hu2 : IsBinaryNoConsecOnes (c :: rest) := by
        simpa using isBinaryNoConsecOnes_drop hu 2
      rcases hu.1 a (by simp) with rfl | rfl
      · have hab : ¬ ((0 : ℤ) = 1 ∧ b = 0) := by omega
        rw [tWordD_cons_cons_cons hab]
        obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (tWordD_ne_nil (c :: rest))
        have hinv0 : invTWordD ((0 : ℤ) :: y :: ys) = 0 :: invTWordD (y :: ys) := rfl
        rw [hy, hinv0, ← hy]
        obtain ⟨ih_pos, ih_neg⟩ :=
          ih (b :: c :: rest).length (by simp [← hn]) (b :: c :: rest) rfl hu1
        have hex_iff : (∃ pre, (0 : ℤ) :: b :: c :: rest = pre ++ [1, 0]) ↔
            (∃ pre, b :: c :: rest = pre ++ [1, 0]) := by
          refine ⟨fun ⟨pre, h⟩ => ?_, fun ⟨pre, h⟩ => ⟨0 :: pre, by simp [h]⟩⟩
          rcases pre with _ | ⟨x, pre'⟩
          · simp at h
          · simp only [List.cons_append, List.cons.injEq] at h; exact ⟨pre', h.2⟩
        exact ⟨fun h => congrArg (0 :: ·) (ih_pos (hex_iff.mp h)),
          fun h => congrArg (0 :: ·) (ih_neg (mt hex_iff.mpr h))⟩
      · have hb0 : b = 0 := by
          have h01 := hu.2 0 (by simp); simp at h01
          rcases hu.1 b (by simp) with rfl | rfl
          · rfl
          · norm_num at h01
        subst hb0
        have ht : tWordD ((1 : ℤ) :: 0 :: c :: rest) = 1 :: tWordD (c :: rest) := rfl
        rw [ht]
        obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (tWordD_ne_nil rest)
        have hinv1 : invTWordD ((1 : ℤ) :: y :: ys) = 1 :: 0 :: invTWordD (y :: ys) := rfl
        rw [hy, hinv1, ← hy]
        obtain ⟨ih_pos, ih_neg⟩ := ih (c :: rest).length (by simp [← hn]) (c :: rest) rfl hu2
        have hex_iff : (∃ pre, (1 : ℤ) :: 0 :: c :: rest = pre ++ [1, 0]) ↔
            (∃ pre, c :: rest = pre ++ [1, 0]) := by
          refine ⟨fun ⟨pre, h⟩ => ?_, fun ⟨pre, h⟩ => ⟨1 :: 0 :: pre, by simp [h]⟩⟩
          rcases pre with _ | ⟨x, _ | ⟨z, pre'⟩⟩
          · simp at h
          · simp at h
          · simp only [List.cons_append, List.cons.injEq] at h; exact ⟨pre', h.2.2⟩
        exact ⟨fun h => congrArg (1 :: 0 :: ·) (ih_pos (hex_iff.mp h)),
          fun h => congrArg (1 :: 0 :: ·) (ih_neg (mt hex_iff.mpr h))⟩

private lemma invTWordD_tWordD (u : List ℤ) (hu : IsBinaryNoConsecOnes u) :
    ((∃ pre, u = pre ++ [1, 0]) → invTWordD (tWordD u) = u ++ [0]) ∧
    ((¬ ∃ pre, u = pre ++ [1, 0]) → invTWordD (tWordD u) = u) :=
  invTWordD_tWordD_aux u.length u rfl hu

private lemma tWordD_inj_of_not_ends_100 {u₁ u₂ : List ℤ}
    (hu₁ : IsBinaryNoConsecOnes u₁) (hu₂ : IsBinaryNoConsecOnes u₂)
    (h100₁ : ¬ ∃ pre, u₁ = pre ++ [1, 0, 0]) (h100₂ : ¬ ∃ pre, u₂ = pre ++ [1, 0, 0])
    (heq : tWordD u₁ = tWordD u₂) : u₁ = u₂ := by
  classical
  have hinv := congrArg invTWordD heq
  obtain ⟨h1_pos, h1_neg⟩ := invTWordD_tWordD u₁ hu₁
  obtain ⟨h2_pos, h2_neg⟩ := invTWordD_tWordD u₂ hu₂
  by_cases h1 : ∃ pre, u₁ = pre ++ [1, 0] <;> by_cases h2 : ∃ pre, u₂ = pre ++ [1, 0]
  · rw [h1_pos h1, h2_pos h2] at hinv; exact List.append_cancel_right hinv
  · rw [h1_pos h1, h2_neg h2] at hinv
    rcases h1 with ⟨pre, rfl⟩
    exact absurd ⟨pre, by simpa [List.append_assoc] using hinv.symm⟩ h100₂
  · rw [h1_neg h1, h2_pos h2] at hinv
    rcases h2 with ⟨pre, rfl⟩
    exact absurd ⟨pre, by simpa [List.append_assoc] using hinv⟩ h100₁
  · rw [h1_neg h1, h2_neg h2] at hinv; exact hinv

private lemma drop_three_of_append_100 {u pre : List ℤ} (h : u = pre ++ [1, 0, 0]) :
    3 ≤ u.length ∧ u.drop (u.length - 3) = [1, 0, 0] := by
  subst h
  simp

private lemma adm_not_ends_100 {d : List ℤ} (hadm : IsAdmissibleBlockForm d) :
    ¬ ∃ pre, d = pre ++ [1, 0, 0] := by
  rintro ⟨pre, h⟩
  obtain ⟨hlen3, hdrop⟩ := drop_three_of_append_100 h
  have hne : d ≠ [1, 0] := fun h10 => by rw [h10] at hlen3; norm_num at hlen3
  rcases adm_last_three hadm hne with ⟨_, hd, _⟩ | ⟨_, hd, _⟩ <;> rw [hd] at hdrop <;> simp at hdrop

private lemma negPhi_tail_not_ends_100 {d : List ℤ} (hadm : IsAdmissibleBlockForm d) :
    ¬ ∃ pre, (negWord (phiWord d)).tail = pre ++ [1, 0, 0] := by
  rintro ⟨pre, h⟩
  obtain ⟨hlen3, hdrop⟩ := drop_three_of_append_100 h
  by_cases h10 : d = [1, 0]
  · subst h10
    have ht : (negWord (phiWord [1, 0])).tail = [1] := by decide
    rw [ht] at hlen3; norm_num at hlen3
  · have hm4 := adm_length_ge_four hadm h10
    have he_len : (negWord (phiWord d)).length = d.length := by
      rw [negWord_length, phiWord_length hadm]
    have ht_len : (negWord (phiWord d)).tail.length = d.length - 1 := by
      rw [List.length_tail, he_len]
    have hdrop' : (negWord (phiWord d)).drop (d.length - 3) = [1, 0, 0] := by
      rwa [ht_len, tail_eq_drop, List.drop_drop,
        show 1 + (d.length - 1 - 3) = d.length - 3 by omega] at hdrop
    rcases adm_last_three hadm h10 with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;>
      rw [he] at hdrop' <;> simp at hdrop'

private lemma negWord_phiWord_eq_zero_cons {d : List ℤ} (hadm : IsAdmissibleBlockForm d) :
    negWord (phiWord d) = 0 :: (negWord (phiWord d)).tail := by
  have hlen : 0 < (phiWord d).length := by
    rw [phiWord_length hadm]; have := adm_length_ge_two hadm; omega
  have h0 := adm_phi_head_digit hadm
  rcases hp : phiWord d with _ | ⟨x, xs⟩
  · rw [hp] at hlen; simp at hlen
  · rw [hp] at h0; have hx : x = 0 := h0; subst hx; simp [negWord_cons]

private def tStepIdx (s : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if s (tStepIdx s k) = 0 then tStepIdx s k + 1 else tStepIdx s k + 2

private lemma T_iterate_eq_S_iterate_tStepIdx {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β)
    (hx : x ∈ Icc (-1 : ℝ) 1) (k : ℕ) :
    (T α)^[k] x = (S α)^[tStepIdx (sSeq α x) k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    set n := tStepIdx (sSeq α x) k
    have hmem : (S α)^[n] x ∈ J_zero ∪ J_pm := by
      rw [J_zero_union_J_pm]; exact S_iterate_mem_Icc hα hx n
    rcases hmem with h0 | hpm
    · have hs0 : sSeq α x n = 0 := digitT_of_mem_J_zero h0
      have hidx : tStepIdx (sSeq α x) (k + 1) = n + 1 := by
        change (if sSeq α x n = 0 then n + 1 else n + 2) = n + 1
        simp only [hs0, ↓reduceIte]
      rw [hidx, T_eq_S_of_mem_J_zero h0, ← Function.iterate_succ_apply' (S α)]
    · have hsne : sSeq α x n ≠ 0 := fun h =>
        Set.disjoint_left.mp disjoint_J_zero_J_pm (digitT_eq_zero_iff.mp h) hpm
      have hidx : tStepIdx (sSeq α x) (k + 1) = n + 2 := by
        change (if sSeq α x n = 0 then n + 1 else n + 2) = n + 2
        simp only [hsne, ↓reduceIte]
      rw [hidx, T_eq_S_sq_of_mem_J_pm hα hpm, ← Function.iterate_succ_apply' (S α),
        ← Function.iterate_succ_apply' (S α)]

private lemma tSeq_eq_sSeq_tStepIdx {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β)
    (hx : x ∈ Icc (-1 : ℝ) 1) (k : ℕ) :
    tSeq α x k = sSeq α x (tStepIdx (sSeq α x) k) := by
  rw [tSeq_def, sSeq_def, T_iterate_eq_S_iterate_tStepIdx hα hx k]

private lemma tStepIdx_succ_of_zero {s : ℕ → ℤ} (hs0 : s 0 = 0) (k : ℕ) :
    tStepIdx s (k + 1) = tStepIdx (fun i => s (i + 1)) k + 1 := by
  induction k with
  | zero =>
    change (if s 0 = 0 then 0 + 1 else 0 + 2) = 0 + 1
    simp only [hs0, ↓reduceIte]
  | succ k ih =>
    change (if s (tStepIdx s (k + 1)) = 0 then
        tStepIdx s (k + 1) + 1 else tStepIdx s (k + 1) + 2) =
      (if s (tStepIdx (fun i => s (i + 1)) k + 1) = 0 then
        tStepIdx (fun i => s (i + 1)) k + 1 else tStepIdx (fun i => s (i + 1)) k + 2) + 1
    rw [ih]; split_ifs <;> omega

private lemma tStepIdx_succ_of_ne_zero {s : ℕ → ℤ} (hs0 : s 0 ≠ 0) (k : ℕ) :
    tStepIdx s (k + 1) = tStepIdx (fun i => s (i + 2)) k + 2 := by
  induction k with
  | zero =>
    change (if s 0 = 0 then 0 + 1 else 0 + 2) = 0 + 2
    simp only [hs0, ↓reduceIte]
  | succ k ih =>
    change (if s (tStepIdx s (k + 1)) = 0 then
        tStepIdx s (k + 1) + 1 else tStepIdx s (k + 1) + 2) =
      (if s (tStepIdx (fun i => s (i + 2)) k + 2) = 0 then
        tStepIdx (fun i => s (i + 2)) k + 1 else tStepIdx (fun i => s (i + 2)) k + 2) + 2
    rw [ih]; split_ifs <;> omega

private lemma tStepIdx_neg (s : ℕ → ℤ) : tStepIdx (fun k => -s k) = tStepIdx s := by
  ext k; induction k with | zero => rfl | succ k ih => simp [tStepIdx, ih]

private lemma ofFn_tStepIdx_eq_tWordD_aux (n : ℕ) :
    ∀ u : List ℤ, u.length = n → IsBinaryNoConsecOnes u →
      ∀ s : ℕ → ℤ, (∀ i < u.length, s i = u.getD i 0) → s u.length = 0 →
        List.ofFn (fun k : Fin (tWordD u).length => s (tStepIdx s k)) = tWordD u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hn hu s hs hsend
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [tWordD]
    · have hs0 : s 0 = a := hs 0 (by simp)
      simp [tWordD, List.ofFn_succ, tStepIdx, hs0]
    · rw [tWordD_two]
      have hs0 : s 0 = a := hs 0 (by simp)
      have hs1 : s 1 = b := hs 1 (by simp)
      have hs2 : s 2 = 0 := hsend
      rcases hu.1 a (by simp) with rfl | rfl
      · have ht1 : tStepIdx s 1 = 1 := by simp [tStepIdx, hs0]
        simp [List.ofFn_succ, tStepIdx, ht1, hs0, hs1]
      · rcases hu.1 b (by simp) with rfl | rfl
        · have ht1 : tStepIdx s 1 = 2 := by simp [tStepIdx, hs0]
          simp [List.ofFn_succ, tStepIdx, ht1, hs0, hs2]
        · have h01 := hu.2 0 (by simp); simp at h01
    · have hs0 : s 0 = a := hs 0 (by simp)
      have hu1 : IsBinaryNoConsecOnes (b :: c :: rest) := by
        simpa using isBinaryNoConsecOnes_drop hu 1
      have hu2 : IsBinaryNoConsecOnes (c :: rest) := by
        simpa using isBinaryNoConsecOnes_drop hu 2
      rcases hu.1 a (by simp) with rfl | rfl
      · have hab : ¬ ((0 : ℤ) = 1 ∧ b = 0) := by omega
        have ih1 := ih (b :: c :: rest).length (by simp [← hn]) (b :: c :: rest) rfl hu1
          (fun i => s (i + 1))
          (fun i hi => by simpa [getD_drop] using hs (i + 1) (by simp at hi ⊢; omega))
          (by simpa [Nat.add_comm 1] using hsend)
        rw [tWordD_cons_cons_cons hab, List.length_cons, List.ofFn_succ]
        simp only [Fin.val_zero, tStepIdx, hs0, Fin.val_succ, tStepIdx_succ_of_zero hs0]
        exact congrArg (0 :: ·) ih1
      · have hb0 : b = 0 := by
          have h01 := hu.2 0 (by simp); simp at h01
          rcases hu.1 b (by simp) with rfl | rfl
          · rfl
          · norm_num at h01
        subst hb0
        have ht : tWordD ((1 : ℤ) :: 0 :: c :: rest) = 1 :: tWordD (c :: rest) := rfl
        have ih2 := ih (c :: rest).length (by simp [← hn]) (c :: rest) rfl hu2
          (fun i => s (i + 2))
          (fun i hi => by simpa [getD_drop] using hs (i + 2) (by simp at hi ⊢; omega))
          (by simpa [Nat.add_comm 2] using hsend)
        rw [ht, List.length_cons, List.ofFn_succ]
        simp only [Fin.val_zero, tStepIdx, hs0, Fin.val_succ,
          tStepIdx_succ_of_ne_zero (by omega : s 0 ≠ 0)]
        exact congrArg (1 :: ·) ih2

private lemma ofFn_tStepIdx_eq_tWordD (u : List ℤ) (hu : IsBinaryNoConsecOnes u)
    (s : ℕ → ℤ) (hs : ∀ i < u.length, s i = u.getD i 0) (hsend : s u.length = 0) :
    List.ofFn (fun k : Fin (tWordD u).length => s (tStepIdx s k)) = tWordD u :=
  ofFn_tStepIdx_eq_tWordD_aux u.length u rfl hu s hs hsend

private lemma ofFn_congr_word {u v : List ℤ} (h : u = v) (f : ℕ → ℤ) :
    List.ofFn (fun i : Fin u.length => f i) = List.ofFn (fun i : Fin v.length => f i) := by
  subst h; rfl

private lemma tWord_image_and_interval (wMap : List ℤ → List ℤ) (pt : ℝ → ℝ)
    (hinj : Set.InjOn wMap {d : List ℤ | HasPropertyM d})
    (hagree : ∀ d : List ℤ, HasPropertyM d → ∀ α ∈ matchingInterval d,
      HasTMatching α ∧
      List.ofFn (fun i : Fin (wMap d).length => tSeq α (pt α) i) = wMap d) :
    (∀ w : List ℤ, w ∈ wMap '' {d : List ℤ | HasPropertyM d} ↔
      ∃ α ∈ Icc (1 : ℝ) β, HasTMatching α ∧
        ∃ m : ℕ, matchingIndex α = (m : ℕ∞) ∧
          List.ofFn (fun i : Fin (wMap (matchingWord α m)).length => tSeq α (pt α) i) = w) ∧
    (∀ d : List ℤ, HasPropertyM d →
      matchingInterval d =
        {α ∈ Icc (1 : ℝ) β | HasTMatching α ∧
          ∃ m : ℕ, matchingIndex α = (m : ℕ∞) ∧
            List.ofFn (fun i : Fin (wMap (matchingWord α m)).length => tSeq α (pt α) i) =
              wMap d}) := by
  refine ⟨fun w => ⟨?_, fun ⟨α, hα, _, m, hm, hw⟩ => ?_⟩, fun d hd => ?_⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨α, hαd⟩ := (I_delta_nonempty_etc hd).1
    obtain ⟨hmatchT, ht⟩ := hagree d hd α hαd
    obtain ⟨hm_word, _, _, hm_idx⟩ := I_d_determines_expansions hd hαd
    refine ⟨α, matchingInterval_subset_Icc hd hαd, hmatchT, d.length, hm_idx, ?_⟩
    exact (ofFn_congr_word (congrArg wMap hm_word) (tSeq α (pt α))).trans ht
  · obtain ⟨hd, _⟩ := matching_implies_property_M hα hm
    have hαd := matching_intervals_thm hα hm
    obtain ⟨_, ht⟩ := hagree (matchingWord α m) hd α hαd
    exact ⟨matchingWord α m, hd, ht.symm.trans hw⟩
  · ext α; simp only [mem_ofPred_eq]
    refine ⟨fun hαd => ?_, fun ⟨hα, _, m, hm, hw⟩ => ?_⟩
    · obtain ⟨hmatchT, ht⟩ := hagree d hd α hαd
      obtain ⟨hm_word, _, _, hm_idx⟩ := I_d_determines_expansions hd hαd
      refine ⟨matchingInterval_subset_Icc hd hαd, hmatchT, d.length, hm_idx, ?_⟩
      exact (ofFn_congr_word (congrArg wMap hm_word) (tSeq α (pt α))).trans ht
    · obtain ⟨hd', _⟩ := matching_implies_property_M hα hm
      have hαd' := matching_intervals_thm hα hm
      obtain ⟨_, ht⟩ := hagree (matchingWord α m) hd' α hαd'
      rw [← hinj hd' hd (ht.symm.trans hw)]
      exact hαd'

/-- Classification of `T_α`-words before matching and maximal matching intervals: both `d ↦ d'`
and `d ↦ e'` are injective on `ℳ`, agree with the `T_α`-expansions of `1` and `β(1 - α)` before
matching on every `α ∈ I_d`, and classify the matching intervals `I_d`. -/
theorem tWord_classification :
    Set.InjOn tWordD {d : List ℤ | HasPropertyM d} ∧
    Set.InjOn tWordE {d : List ℤ | HasPropertyM d} ∧
    (∀ d : List ℤ, HasPropertyM d → ∀ α ∈ matchingInterval d,
      HasTMatching α ∧
      List.ofFn (fun i : Fin (tWordD d).length => tSeq α 1 i) = tWordD d ∧
      List.ofFn (fun i : Fin (tWordE d).length => tSeq α (β * (1 - α)) i) = tWordE d) ∧
    (∀ w : List ℤ, w ∈ tWordD '' {d : List ℤ | HasPropertyM d} ↔
      ∃ α ∈ Icc (1 : ℝ) β, HasTMatching α ∧
        ∃ m : ℕ, matchingIndex α = (m : ℕ∞) ∧
          List.ofFn (fun i : Fin (tWordD (matchingWord α m)).length => tSeq α 1 i) = w) ∧
    (∀ d : List ℤ, HasPropertyM d →
      matchingInterval d =
        {α ∈ Icc (1 : ℝ) β | HasTMatching α ∧
          ∃ m : ℕ, matchingIndex α = (m : ℕ∞) ∧
            List.ofFn (fun i : Fin (tWordD (matchingWord α m)).length => tSeq α 1 i) =
              tWordD d}) ∧
    (∀ w : List ℤ, w ∈ tWordE '' {d : List ℤ | HasPropertyM d} ↔
      ∃ α ∈ Icc (1 : ℝ) β, HasTMatching α ∧
        ∃ m : ℕ, matchingIndex α = (m : ℕ∞) ∧
          List.ofFn
            (fun i : Fin (tWordE (matchingWord α m)).length => tSeq α (β * (1 - α)) i) = w) ∧
    (∀ d : List ℤ, HasPropertyM d →
      matchingInterval d =
        {α ∈ Icc (1 : ℝ) β | HasTMatching α ∧
          ∃ m : ℕ, matchingIndex α = (m : ℕ∞) ∧
            List.ofFn
              (fun i : Fin (tWordE (matchingWord α m)).length => tSeq α (β * (1 - α)) i) =
                tWordE d}) := by
  have hinjD : Set.InjOn tWordD {d : List ℤ | HasPropertyM d} := fun d₁ hd₁ d₂ hd₂ heq =>
    tWordD_inj_of_not_ends_100 (isBinaryNoConsecOnes_of_adm hd₁.1)
      (isBinaryNoConsecOnes_of_adm hd₂.1) (adm_not_ends_100 hd₁.1)
      (adm_not_ends_100 hd₂.1) heq
  have hinjE : Set.InjOn tWordE {d : List ℤ | HasPropertyM d} := fun d₁ hd₁ d₂ hd₂ heq => by
    simp only [tWordE, forgetZeroAfterNegOne_eq_negWord_tWordD, ← tail_negWord] at heq
    have htail_eq : (negWord (phiWord d₁)).tail = (negWord (phiWord d₂)).tail :=
      tWordD_inj_of_not_ends_100
        (by simpa using isBinaryNoConsecOnes_drop (isBinaryNoConsecOnes_negPhi_of_adm hd₁.1) 1)
        (by simpa using isBinaryNoConsecOnes_drop (isBinaryNoConsecOnes_negPhi_of_adm hd₂.1) 1)
        (negPhi_tail_not_ends_100 hd₁.1) (negPhi_tail_not_ends_100 hd₂.1) (negWord_inj heq)
    have hphi_eq : phiWord d₁ = phiWord d₂ := negWord_inj <| by
      rw [negWord_phiWord_eq_zero_cons hd₁.1, negWord_phiWord_eq_zero_cons hd₂.1, htail_eq]
    exact phiWord_injOn_propertyM hd₁ hd₂ hphi_eq
  have hdyn : ∀ d : List ℤ, HasPropertyM d → ∀ α ∈ matchingInterval d,
      HasTMatching α ∧
      List.ofFn (fun i : Fin (tWordD d).length => tSeq α 1 i) = tWordD d ∧
      List.ofFn (fun i : Fin (tWordE d).length => tSeq α (β * (1 - α)) i) = tWordE d := by
    intro d hd α hα
    have hαIcc := matchingInterval_subset_Icc hd hα
    obtain ⟨hm_word, he_word, hmatchS, hm_idx⟩ := I_d_determines_expansions hd hα
    have hmatchT : HasTMatching α := (T_matching_iff_S_matching hαIcc).mpr hmatchS
    obtain ⟨_, hmeq, _⟩ := S_iterate_matchingIndex_eq hαIcc hm_idx
    have hmJ0 := S_iterate_matchingIndex_mem_J_zero hαIcc hm_idx
    have h1_Icc : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have htD : List.ofFn (fun i : Fin (tWordD d).length => tSeq α 1 i) = tWordD d := by
      have hof := ofFn_tStepIdx_eq_tWordD d (isBinaryNoConsecOnes_of_adm hd.1) (sSeq α 1)
        (fun i hi => by rw [← dSeq_def, ← matchingWord_getD_of_lt α hi, hm_word])
        (digitT_of_mem_J_zero hmJ0)
      simpa only [tSeq_eq_sSeq_tStepIdx hαIcc h1_Icc] using hof
    have htE : List.ofFn (fun i : Fin (tWordE d).length => tSeq α (β * (1 - α)) i) = tWordE d := by
      set u := (negWord (phiWord d)).tail
      have htE_eq : tWordE d = negWord (tWordD u) := by
        rw [tWordE, forgetZeroAfterNegOne_eq_negWord_tWordD, ← tail_negWord]
      have hlen_tE : (tWordE d).length = (tWordD u).length := by rw [htE_eq, negWord_length]
      have hx_eq : β * (1 - α) = S α (1 - α) := (S_one_sub_α hαIcc).symm
      have hβ2 := β_lt_two
      have hx_Icc : β * (1 - α) ∈ Icc (-1 : ℝ) 1 :=
        hx_eq ▸ S_mem_Icc hαIcc ⟨by linarith [hαIcc.1, hαIcc.2], by linarith [hαIcc.1]⟩
      have hu_bin : IsBinaryNoConsecOnes u := by
        simpa [u] using isBinaryNoConsecOnes_drop (isBinaryNoConsecOnes_negPhi_of_adm hd.1) 1
      have hu_len : u.length = d.length - 1 := by
        simp [u, List.length_tail, negWord_length, phiWord_length hd.1]
      have hs_u : ∀ i < u.length, -(sSeq α (β * (1 - α)) i) = u.getD i 0 := by
        intro i hi
        have hi1 : i + 1 < d.length := by omega
        have he_i : eSeq α (i + 1) = (phiWord d).getD (i + 1) 0 := by
          have hlen_p : (phiWord d).length = d.length := phiWord_length hd.1
          rw [← he_word, getD_of_lt _ 0 (by simp only [List.length_ofFn]; exact hi1),
            List.getElem_ofFn]
        rw [hx_eq, ← sSeq_succ, ← eSeq_def, he_i]
        have hpad := padZero_negWord (phiWord d) (i + 1)
        simp only [padZero_def] at hpad
        rw [← hpad, ← getD_tail]
      have hs_end : -(sSeq α (β * (1 - α)) u.length) = 0 := by
        have hlen2 := adm_length_ge_two hd.1
        rw [hu_len, hx_eq, ← sSeq_succ, show d.length - 1 + 1 = d.length by omega,
          sSeq_def, ← hmeq, digitT_of_mem_J_zero hmJ0, neg_zero]
      have hof := ofFn_tStepIdx_eq_tWordD u hu_bin (fun k => -(sSeq α (β * (1 - α)) k)) hs_u hs_end
      rw [tStepIdx_neg] at hof
      refine list_ext_getD (by simp [hlen_tE]) fun i hi => ?_
      simp only [List.length_ofFn] at hi
      have hi' : i < (tWordD u).length := hlen_tE ▸ hi
      rw [getD_of_lt _ 0 (by simp only [List.length_ofFn]; exact hi), List.getElem_ofFn,
        tSeq_eq_sSeq_tStepIdx hαIcc hx_Icc]
      have hget := congrArg (fun l : List ℤ => l.getD i 0) hof
      rw [getD_of_lt _ 0 (by simp only [List.length_ofFn]; exact hi'), List.getElem_ofFn] at hget
      have hpad := padZero_negWord (tWordD u) i
      simp only [padZero_def] at hpad
      have hget_tE : (tWordE d).getD i 0 = -(tWordD u).getD i 0 := by
        rw [htE_eq]; exact hpad
      rw [hget_tE, ← hget, neg_neg]
    exact ⟨hmatchT, htD, htE⟩
  obtain ⟨hD1, hD2⟩ := tWord_image_and_interval tWordD (fun _ => 1) hinjD
    (fun d hd α hα => ⟨(hdyn d hd α hα).1, (hdyn d hd α hα).2.1⟩)
  obtain ⟨hE1, hE2⟩ := tWord_image_and_interval tWordE (fun α => β * (1 - α)) hinjE
    (fun d hd α hα => ⟨(hdyn d hd α hα).1, (hdyn d hd α hα).2.2⟩)
  exact ⟨hinjD, hinjE, hdyn, hD1, hD2, hE1, hE2⟩

/-- Concrete `T_α`-word classification example: for `d = 10100001`, we have `d ∈ ℳ`,
`φ(d) = -(00001010)`, `d' = 110001`, `e' = -(000110)`, and
`I_d = ((β^8 + β) / (β^7 + β^5 + β^2), (β^8 - 1) / (β^7 + β^5))`. -/
theorem example_tWord_10100001 :
    let d : List ℤ := [1, 0, 1, 0, 0, 0, 0, 1]
    HasPropertyM d ∧
    phiWord d = negWord [0, 0, 0, 0, 1, 0, 1, 0] ∧
    tWordD d = [1, 1, 0, 0, 0, 1] ∧
    tWordE d = negWord [0, 0, 0, 1, 1, 0] ∧
    matchingInterval d =
      Ioo ((β ^ 8 + β) / (β ^ 7 + β ^ 5 + β ^ 2)) ((β ^ 8 - 1) / (β ^ 7 + β ^ 5)) := by
  intro d
  have hadm : IsAdmissibleBlockForm d :=
    Or.inr ⟨[2, 0, 0], ⟨by decide, by decide, fun _ => rfl⟩, by decide⟩
  have hphi : phiWord d = negWord [0, 0, 0, 0, 1, 0, 1, 0] := by decide
  have hpropM : HasPropertyM d := by
    refine ⟨hadm, fun j => ?_⟩
    rw [hphi, negWord_negWord]
    set e : List ℤ := [0, 0, 0, 0, 1, 0, 1, 0]
    have hcheck (w : List ℤ) (hwlen : w.length = 8)
        (hfin : ∀ j < 8, (∀ k < 8, w.getD (k + j) 0 = d.getD k 0) ∨
          ∃ k < 8, (∀ i < k, w.getD (i + j) 0 = d.getD i 0) ∧ w.getD (k + j) 0 < d.getD k 0) :
        seqLe (shift j (padZero w)) (padZero d) := by
      by_cases hj : j < 8
      · rcases hfin j hj with hall | ⟨k, _, hpre, hlt⟩
        · left; ext k
          by_cases hk : k < 8
          · exact hall k hk
          · simp [shift_def, padZero_getD_eq_zero (show w.length ≤ k + j by omega),
              padZero_getD_eq_zero (show d.length ≤ k by simp [d]; omega)]
        · exact Or.inr ⟨k, hpre, hlt⟩
      · right; refine ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
        simp only [shift_def, padZero_getD_eq_zero (show w.length ≤ 0 + j by omega)]
        decide
    exact ⟨hcheck d rfl (by decide), hcheck e rfl (by decide)⟩
  have htD : tWordD d = [1, 1, 0, 0, 0, 1] := by decide
  have htE : tWordE d = negWord [0, 0, 0, 1, 1, 0] := by decide
  have hInt : matchingInterval d =
      Ioo ((β ^ 8 + β) / (β ^ 7 + β ^ 5 + β ^ 2)) ((β ^ 8 - 1) / (β ^ 7 + β ^ 5)) := by
    have hne : d ≠ [1, 0] := by decide
    have hβ := β_ne_zero
    have hv : wordVal d = 1 / β + 1 / β ^ 3 + 1 / β ^ 8 := by
      simp [d, wordVal_cons, wordVal_nil]; field_simp; ring
    have hmul : β ^ 8 * wordVal d = β ^ 7 + β ^ 5 + 1 := by rw [hv]; field_simp
    have hsq : β ^ 2 = β + 1 := β_sq
    simp only [matchingInterval_def, alphaMinus_def, alphaPlus_def, hne, ↓reduceIte,
      show d.length = 8 from rfl, show (d.getLastD 0).toNat = 1 from rfl, pow_one,
      Nat.sub_self, pow_zero, hmul]
    rw [show β ^ 7 + β ^ 5 + 1 + β = β ^ 7 + β ^ 5 + β ^ 2 by linear_combination -hsq,
      show β ^ 7 + β ^ 5 + 1 - 1 = β ^ 7 + β ^ 5 by ring]
  exact ⟨hpropM, hphi, htD, htE, hInt⟩

end Papers.arxiv_2301_08623
