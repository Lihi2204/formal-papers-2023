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

public import Papers.arxiv_2301_08623.FrequencyContinuity
public import Papers.arxiv_2301_08623.MatchingClassification
public import Papers.arxiv_2301_08623.MaxFreqBound

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 2) & Cascades: Explicit Frequency Formulas, Monotonicity, and Lemma 3.3

This module formalizes the explicit frequency computations on matching intervals, monotonicity
trichotomy, Example 3.1, and Lemma 3.3 of Dajani and Sanderson (arXiv:2301.08623):
- `normConst_eq_two_mul_alpha_XiWord`: Equation (15) `C(α) = 2 α v(Ξ(d))` for `α ∈ I_d`,
- `freqS_eq_of_mem_matchingInterval`: Equation (17) (`freq_func`) explicit formula for `f_S(α)` on
  `I_d`,
- `freq_const_of_nCount_eq_one`, `freq_strictMonoOn_of_one_lt_nCount`,
  `freq_strictAntiOn_of_nCount_lt_one`, and `freq_monotonicity_on_matchingInterval`: monotonicity
  trichotomy for `f_S` and `f_T` on each matching interval `I_d`,
- `hasPropertyM_one_zero_one_zero`, `matchingInterval_one_zero_one_zero`, `example_freq_S_T_1001`,
  `example_freq_S_T_1010`: Example 3.1 (`freq_eg`) showing `f_S = 4/5` and `f_T = 3/4` on
  `I_{1001}` and `I_{1010}`,
- `freq_func_on_cascades`: Lemma 3.3 (`freq_func_on_cascades`), showing `𝔫(ψ(d)) = 1` and
  constancy of `f_S` and `f_T` on the cascade closure `[lim_{n→∞} α_{ψ^n(d)}^-, α_d^-]`.

## Source correspondence
Compiled LaTeX lines 970–1030 (`normalizer_computation`, `freq_func`, `freq_eg`) and lines
1061–1098 (`freq_func_on_cascades`) of `arXiv:2301.08623`
`ergodic_properties_of_a_parameterised_family_of_symmetric_golden_maps.tex` (arXiv:2301.08623v1).
-/

public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Equation (15): Explicit normalizing constant `C(α) = 2 α v(Ξ(d))` -/

/-- Equation (15): for `d ∈ ℳ` and `α ∈ I_d`, the normalizing constant satisfies
`C(α) = 2 α v(Ξ(d))`. -/
theorem normConst_eq_two_mul_alpha_XiWord {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) :
    normConst α = 2 * α * wordVal (XiWord d) := by
  have hαIoc := (I_delta_nonempty_etc hd).2 hα
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hαIoc.1.le, hαIoc.2⟩
  obtain ⟨hw, _, _, hm⟩ := I_d_determines_expansions hd hα
  obtain ⟨_, hmeq, _⟩ := S_iterate_matchingIndex_eq hαIcc hm
  rw [normConst_eq_tsum hαIcc, tsum_eq_sum (s := Finset.range d.length) fun t ht => ?_,
    sum_orbit_diff_eq_mul_wordVal_XiWord hαIcc hm, hw]
  · ring
  · have hge : d.length ≤ t := by simpa only [Finset.mem_range, not_lt] using ht
    have heq : (S α)^[t] 1 = (S α)^[t] (1 - α) := by
      rw [← Nat.sub_add_cancel hge, Function.iterate_add_apply, Function.iterate_add_apply, hmeq]
    rw [heq, sub_self, mul_zero]

/-! ### Equation (17): Explicit frequency formula on `I_d` -/

private lemma getD_of_lt' {α : Type*} (l : List α) {i : ℕ} (a : α) (h : i < l.length) :
    l.getD i a = l[i]'h := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private lemma getD_take' {α : Type*} (l : List α) {k i : ℕ} (a : α) (h : i < k) :
    (l.take k).getD i a = l.getD i a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

private lemma card_filter_getD_eq_count' (l : List ℤ) (a : ℤ) :
    ((Finset.range l.length).filter (fun t => l.getD t 0 = a)).card = l.count a := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    have hpre : (Finset.range l.length).filter (fun t => (l ++ [x]).getD t 0 = a) =
        (Finset.range l.length).filter (fun t => l.getD t 0 = a) :=
      Finset.filter_congr fun t ht => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (Finset.mem_range.mp ht)]
    have hlast : (l ++ [x]).getD l.length 0 = x := by
      simp [List.getD_eq_getElem?_getD]
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      hpre, hlast, List.count_append, List.count_singleton]
    by_cases hxa : x = a
    · subst hxa
      rw [ite_eq_left rfl, Finset.card_insert_of_notMem (by simp), ih]
      simp
    · rw [ite_eq_right hxa, ih]
      simp [hxa]

private lemma setIntegral_hTerm_J_pos {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {t : ℕ}
    (hne : (S α)^[t] 1 ≠ (S α)^[t] (1 - α)) :
    ∫ x in J_pos, hTerm α t x =
      (if eSeq α t = -1 then -(1 / β) - (S α)^[t] (1 - α) else 0) +
      (if dSeq α t = 1 then (S α)^[t] 1 - 1 / β else 0) := by
  have h1 := S_iterate_mem_Icc hα (x := 1) ⟨by norm_num, le_rfl⟩ t
  have h2 := S_iterate_mem_Icc hα (x := 1 - α) ⟨by linarith [hα.2, β_lt_two], by linarith [hα.1]⟩ t
  have hd_mem := dSeq_mem_of_ne hα hne
  have he_mem := eSeq_mem_of_ne hα hne
  have hS1_ge : -(1 / β) ≤ (S α)^[t] 1 := by
    by_contra hlt; push Not at hlt
    have : dSeq α t = -1 := digitT_eq_neg_one_iff.mpr hlt
    rcases hd_mem with h | h <;> simp_all
  have hS1a_le : (S α)^[t] (1 - α) ≤ 1 / β := by
    by_contra hgt; push Not at hgt
    have : eSeq α t = 1 := digitT_eq_one_iff.mpr hgt
    rcases he_mem with h | h <;> simp_all
  have hi1 : IntegrableOn
      ((Ico ((S α)^[t] (-1)) ((S α)^[t] (α - 1))).indicator (1 : ℝ → ℝ)) J_pos volume :=
    (integrableOn_const (hs := by rw [J_pos_def]; simp) (hC := eNorm_ne_top)).indicator
      measurableSet_Ico
  have hi2 : IntegrableOn
      ((Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1)).indicator (1 : ℝ → ℝ)) J_pos volume :=
    (integrableOn_const (hs := by rw [J_pos_def]; simp) (hC := eNorm_ne_top)).indicator
      measurableSet_Ico
  have hint_left :
      ∫ x in J_pos, (Ico ((S α)^[t] (-1)) ((S α)^[t] (α - 1))).indicator (1 : ℝ → ℝ) x =
        if eSeq α t = -1 then -(1 / β) - (S α)^[t] (1 - α) else 0 := by
    rw [show (-1 : ℝ) = -(1 : ℝ) by ring, show α - 1 = -(1 - α) by ring,
      S_iterate_neg, S_iterate_neg, setIntegral_indicator measurableSet_Ico]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    by_cases he : eSeq α t = -1
    · rw [ite_eq_left he]
      have hlt : (S α)^[t] (1 - α) < -(1 / β) := digitT_eq_neg_one_iff.mp he
      have hinter : J_pos ∩ Ico (-(S α)^[t] 1) (-(S α)^[t] (1 - α)) =
          Ioo (1 / β) (-(S α)^[t] (1 - α)) := by
        ext x; simp only [J_pos_def, mem_inter_iff, mem_Ioc, mem_Ico, mem_Ioo]
        exact ⟨fun ⟨hx2, hx1⟩ => ⟨hx2.1, hx1.2⟩,
          fun ⟨hx1, hx2⟩ => ⟨⟨hx1, by linarith [h2.1]⟩, ⟨by linarith, hx2⟩⟩⟩
      rw [hinter, Real.volume_real_Ioo, max_eq_left (by linarith)]
      ring
    · rw [ite_eq_right he]
      have hle : -(1 / β) ≤ (S α)^[t] (1 - α) := not_lt.mp (mt digitT_eq_neg_one_iff.mpr he)
      have hinter : J_pos ∩ Ico (-(S α)^[t] 1) (-(S α)^[t] (1 - α)) = ∅ := by
        ext x; simp only [J_pos_def, mem_inter_iff, mem_Ioc, mem_Ico, mem_empty_iff_false,
          iff_false, not_and]
        intro ⟨hmem1, _⟩ _ hlt2; linarith
      rw [hinter, measureReal_empty]
  have hint_right :
      ∫ x in J_pos, (Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1)).indicator (1 : ℝ → ℝ) x =
        if dSeq α t = 1 then (S α)^[t] 1 - 1 / β else 0 := by
    rw [setIntegral_indicator measurableSet_Ico]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    by_cases hd1 : dSeq α t = 1
    · rw [ite_eq_left hd1]
      have hgt : 1 / β < (S α)^[t] 1 := digitT_eq_one_iff.mp hd1
      have hinter : J_pos ∩ Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1) = Ioo (1 / β) ((S α)^[t] 1) := by
        ext x; simp only [J_pos_def, mem_inter_iff, mem_Ioc, mem_Ico, mem_Ioo]
        exact ⟨fun ⟨hx2, hx1⟩ => ⟨hx2.1, hx1.2⟩,
          fun ⟨hx1, hx2⟩ => ⟨⟨hx1, by linarith [h1.2]⟩, ⟨by linarith, hx2⟩⟩⟩
      rw [hinter, Real.volume_real_Ioo, max_eq_left (by linarith)]
    · rw [ite_eq_right hd1]
      have hle : (S α)^[t] 1 ≤ 1 / β := not_lt.mp (mt digitT_eq_one_iff.mpr hd1)
      have hinter : J_pos ∩ Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1) = ∅ := by
        ext x; simp only [J_pos_def, mem_inter_iff, mem_Ioc, mem_Ico, mem_empty_iff_false,
          iff_false, not_and]
        intro ⟨hmem1, _⟩ _ hlt2; linarith
      rw [hinter, measureReal_empty]
  simp_rw [hTerm_def]
  rw [integral_add hi1 hi2, hint_left, hint_right]

/-- Equation (17) (`freq_func`): explicit formula for `f_S(α)` on each matching interval `I_d`. -/
theorem freqS_eq_of_mem_matchingInterval {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) :
    freqS α = 1 - (1 / (β * wordVal (XiWord d))) * (((nCount d : ℝ) - 1) / α - KConst d) := by
  have hαIoc := (I_delta_nonempty_etc hd).2 hα
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hαIoc.1.le, hαIoc.2⟩
  have hα1 : α ≠ 1 := ne_of_gt hαIoc.1
  have hα0 : 0 < α := by linarith [hαIoc.1]
  have hβ := β_ne_zero
  obtain ⟨hw, he_eq, _, hm⟩ := I_d_determines_expansions hd hα
  obtain ⟨_, _, hne⟩ := S_iterate_matchingIndex_eq hαIcc hm
  have hC := normConst_eq_two_mul_alpha_XiWord hd hα
  have hC_pos : 0 < normConst α := normConst_pos hαIoc
  have hXi_pos : 0 < wordVal (XiWord d) := wordVal_XiWord_pos hd.1
  have : IsProbabilityMeasure (nuMeasure α) := isProbabilityMeasure_nuMeasure hαIcc
  have hJ_compl : nuMeasure α (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [nuMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hIcc1 : nuMeasure α (Icc (-1 : ℝ) 1) = 1 := by
    rw [← measure_univ (μ := nuMeasure α), ← measure_add_measure_compl measurableSet_Icc,
      hJ_compl, add_zero]
  have hneg_pos : Neg.neg ⁻¹' J_pos = J_neg := by ext x; exact neg_mem_J_pos_iff
  have hnu_neg_pos : nuMeasure α J_neg = nuMeasure α J_pos := by
    rw [← hneg_pos, nuMeasure_preimage_neg α measurableSet_J_pos]
  have hdisj_np : Disjoint J_neg J_pos := disjoint_left.mpr fun _ h1 h2 => by
    linarith [h1.2, h2.1, inv_β_pos]
  have hnu_split : nuMeasure α J_zero + (nuMeasure α J_pos + nuMeasure α J_pos) = 1 := by
    nth_rw 2 [← hnu_neg_pos]
    rw [← measure_union hdisj_np.symm measurableSet_J_neg, union_comm J_pos J_neg, ← J_pm_def,
      ← measure_union disjoint_J_zero_J_pm measurableSet_J_pm, J_zero_union_J_pm, hIcc1]
  have hfS_pos : freqS α = 1 - 2 * (nuMeasure α).real J_pos := by
    have hreal := congrArg ENNReal.toReal hnu_split
    rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr
        ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
    simp only [freqS_def, Measure.real_def]
    linarith
  have hJpos_sub : J_pos ⊆ Icc (-1 : ℝ) 1 := fun _ hx => ⟨by linarith [hx.1, inv_β_pos], hx.2⟩
  have hnu_Jpos : (nuMeasure α).real J_pos = ∫ x in J_pos, fDensity α x := by
    have hlint : nuMeasure α J_pos = ∫⁻ x in J_pos, ENNReal.ofReal (fDensity α x) := by
      rw [nuMeasure_def, withDensity_apply _ measurableSet_J_pos,
        Measure.restrict_restrict measurableSet_J_pos, inter_eq_left.mpr hJpos_sub]
    rw [Measure.real_def, hlint,
      ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_fDensity hαIcc).mono_set hJpos_sub)
        (Eventually.of_forall fun _ => fDensity_nonneg hαIcc _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_J_pos fun _ _ =>
        fDensity_nonneg hαIcc _)]
  have hf_sum : (nuMeasure α).real J_pos =
      (1 / normConst α) *
        ∑ t ∈ Finset.range d.length, (1 / β ^ (t + 1)) * ∫ x in J_pos, hTerm α t x := by
    have hf_eq : (fun x => fDensity α x) =
        fun x => (1 / normConst α) *
          ∑ t ∈ Finset.range d.length, (1 / β ^ (t + 1)) * hTerm α t x := by
      ext x; rw [fDensity_def, ite_eq_right hα1, fUnnorm_eq_finset_sum_of_matching hαIcc hm]
    have hint_t (t : ℕ) :
        IntegrableOn (fun x => (1 / β ^ (t + 1)) * hTerm α t x) J_pos volume := by
      refine (integrableOn_const (C := (1 / β ^ (t + 1)) * 2)
        (hs := by rw [J_pos_def]; simp) (hC := eNorm_ne_top)).mono'
        ((measurable_const.mul (measurable_hTerm α t)).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      have h1 : 0 ≤ hTerm α t x :=
        add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (indicator_nonneg (fun _ _ => zero_le_one) _)
      have h2 : hTerm α t x ≤ 2 := by
        have hi (s : Set ℝ) : s.indicator (1 : ℝ → ℝ) x ≤ 1 := by by_cases h : x ∈ s <;> simp [h]
        rw [hTerm_def]; linarith [hi (Ico ((S α)^[t] (-1)) ((S α)^[t] (α - 1))),
          hi (Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1))]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity [β_pos]) h1)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity [β_pos])
    have hint_sum : ∀ m : ℕ,
        IntegrableOn (fun x => ∑ t ∈ Finset.range m, (1 / β ^ (t + 1)) * hTerm α t x)
          J_pos volume ∧
        ∫ x in J_pos, (∑ t ∈ Finset.range m, (1 / β ^ (t + 1)) * hTerm α t x) =
          ∑ t ∈ Finset.range m, ∫ x in J_pos, (1 / β ^ (t + 1)) * hTerm α t x := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact ⟨ihm.1.add (hint_t m), by rw [integral_add ihm.1 (hint_t m), ihm.2]⟩
    rw [hnu_Jpos, hf_eq, integral_const_mul, (hint_sum d.length).2]
    congr 1
    exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _
  have hd_dig {t : ℕ} (ht : t < d.length) : dSeq α t = d.getD t 0 := by
    rw [← matchingWord_getD_of_lt α ht, hw]
  have he_dig {t : ℕ} (ht : t < d.length) : eSeq α t = (phiWord d).getD t 0 := by
    rw [← he_eq, getD_of_lt' _ 0 (by simp only [List.length_ofFn]; exact ht), List.getElem_ofFn]
  have hS1_eq {t : ℕ} (ht : t < d.length) :
      (S α)^[t] 1 = β ^ t * (1 - α * wordVal (d.take t)) := by
    rw [S_iterate_eq, wordVal_def, List.length_take_of_le ht.le]
    have hsum : ∑ j ∈ Finset.range t, (sSeq α 1 j : ℝ) / β ^ (j + 1) =
        ∑ j ∈ Finset.range t, (((d.take t).getD j 0 : ℝ) / β ^ (j + 1)) :=
      Finset.sum_congr rfl fun j hj => by
        have hj_lt := Finset.mem_range.mp hj
        rw [← dSeq_def, hd_dig (hj_lt.trans ht), getD_take' d 0 hj_lt]
    rw [hsum]
  have hphi_len : (phiWord d).length = d.length := phiWord_length hd.1
  have hS1a_eq {t : ℕ} (ht : t < d.length) :
      (S α)^[t] (1 - α) = β ^ t * (1 - α - α * wordVal ((phiWord d).take t)) := by
    rw [S_iterate_eq, wordVal_def, List.length_take_of_le (by omega)]
    have hsum : ∑ j ∈ Finset.range t, (sSeq α (1 - α) j : ℝ) / β ^ (j + 1) =
        ∑ j ∈ Finset.range t, (((phiWord d).take t).getD j 0 : ℝ) / β ^ (j + 1) :=
      Finset.sum_congr rfl fun j hj => by
        have hj_lt := Finset.mem_range.mp hj
        rw [← eSeq_def, he_dig (hj_lt.trans ht), getD_take' (phiWord d) 0 hj_lt]
    rw [hsum]
  have hd_bin := isBinaryNoConsecOnes_of_adm hd.1
  have he_bin := isBinaryNoConsecOnes_negPhi_of_adm hd.1
  have hv_d : ∑ t ∈ (Finset.range d.length).filter (fun t => d.getD t 0 = 1),
      (1 : ℝ) / β ^ (t + 1) = wordVal d := by
    rw [wordVal_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt := Finset.mem_range.mp ht
    rcases hd_bin.1 (d.getD t 0) (by rw [getD_of_lt' _ 0 hlt]; exact List.getElem_mem hlt) with
      h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hv_e : ∑ t ∈ (Finset.range d.length).filter (fun t => (phiWord d).getD t 0 = -1),
      (1 : ℝ) / β ^ (t + 1) = -wordVal (phiWord d) := by
    rw [wordVal_def, hphi_len, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt := Finset.mem_range.mp ht
    have hneg : -(phiWord d).getD t 0 = (negWord (phiWord d)).getD t 0 := by
      rw [negWord_def,
        getD_of_lt' (List.map _ _) 0 (by simp only [List.length_map, hphi_len]; exact hlt),
        List.getElem_map, getD_of_lt' _ 0 (by omega)]
    rcases he_bin.1 ((negWord (phiWord d)).getD t 0) (by
      rw [getD_of_lt' _ 0 (by rw [negWord_length, hphi_len]; exact hlt)]
      exact List.getElem_mem _) with h0 | h1
    · have ht0 : (phiWord d).getD t 0 = 0 := by omega
      rw [ht0]; simp
    · have ht1 : (phiWord d).getD t 0 = -1 := by omega
      rw [ht1]; push_cast; ring
  have hcomb :
      ∑ t ∈ Finset.range d.length, (1 / β ^ (t + 1)) * ∫ x in J_pos, hTerm α t x =
        (1 / β) * (((nCount d : ℝ) - 1) - α * KConst d) := by
    have hterm_eq : ∀ t ∈ Finset.range d.length,
        (1 / β ^ (t + 1)) * ∫ x in J_pos, hTerm α t x =
          (if d.getD t 0 = 1 then
              (1 / β) * (1 - α * wordVal (d.take t)) - (1 / β) * (1 / β ^ (t + 1))
            else 0) +
          (if (phiWord d).getD t 0 = -1 then
              -((1 / β) * (1 - α * (1 + wordVal ((phiWord d).take t)))) -
                (1 / β) * (1 / β ^ (t + 1))
            else 0) := by
      intro t ht
      have ht_lt := Finset.mem_range.mp ht
      rw [setIntegral_hTerm_J_pos hαIcc (hne t ht_lt), mul_add, hd_dig ht_lt, he_dig ht_lt,
        hS1_eq ht_lt, hS1a_eq ht_lt, add_comm (if d.getD t 0 = 1 then _ else 0)]
      have hpow : (1 / β ^ (t + 1)) * β ^ t = 1 / β := by rw [pow_succ']; field_simp
      congr 1
      · by_cases h : (phiWord d).getD t 0 = -1
        · simp only [h, ↓reduceIte]
          have heq : (1 / β ^ (t + 1)) *
              (-(1 / β) - β ^ t * (1 - α - α * wordVal ((phiWord d).take t))) =
              -((1 / β ^ (t + 1)) * β ^ t * (1 - α * (1 + wordVal ((phiWord d).take t)))) -
                (1 / β) * (1 / β ^ (t + 1)) := by ring
          rw [heq, hpow]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      · by_cases h : d.getD t 0 = 1
        · simp only [h, ↓reduceIte]
          have heq : (1 / β ^ (t + 1)) * (β ^ t * (1 - α * wordVal (d.take t)) - 1 / β) =
              (1 / β ^ (t + 1)) * β ^ t * (1 - α * wordVal (d.take t)) -
                (1 / β) * (1 / β ^ (t + 1)) := by ring
          rw [heq, hpow]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    have hsum1 : ∑ t ∈ (Finset.range d.length).filter (fun t => d.getD t 0 = 1),
        (1 / β) * (1 - α * wordVal (d.take t)) =
        (1 / β) * ((d.count 1 : ℝ) -
          α * ∑ t ∈ (Finset.range d.length).filter (fun t => d.getD t 0 = 1),
            wordVal (d.take t)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_filter_getD_eq_count', ← Finset.mul_sum]
    have hsum2 : ∑ t ∈ (Finset.range d.length).filter (fun t => (phiWord d).getD t 0 = -1),
        -((1 / β) * (1 - α * (1 + wordVal ((phiWord d).take t)))) =
        (1 / β) * (-((phiWord d).count (-1) : ℝ) +
          α * ∑ t ∈ (Finset.range d.length).filter (fun t => (phiWord d).getD t 0 = -1),
            (1 + wordVal ((phiWord d).take t))) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one, show (Finset.range d.length).filter (fun t =>
          (phiWord d).getD t 0 = -1) = (Finset.range (phiWord d).length).filter (fun t =>
          (phiWord d).getD t 0 = -1) by rw [hphi_len], card_filter_getD_eq_count',
        ← Finset.mul_sum]
      ring
    have hv_d' : ∑ t ∈ (Finset.range d.length).filter (fun t => d.getD t 0 = 1),
        (1 / β) * (1 / β ^ (t + 1)) = (1 / β) * wordVal d := by
      rw [← Finset.mul_sum, hv_d]
    have hv_e' : ∑ t ∈ (Finset.range d.length).filter (fun t => (phiWord d).getD t 0 = -1),
        (1 / β) * (1 / β ^ (t + 1)) = -(1 / β) * wordVal (phiWord d) := by
      rw [← Finset.mul_sum, hv_e]; ring
    have hdiff := (property_M_difference hd.1).1
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hsum1, hsum2, hv_d', hv_e',
      show (nCount d : ℝ) = (d.count 1 : ℝ) - ((phiWord d).count (-1) : ℝ)
        by rw [nCount_def]; push_cast; ring, KConst_def,
      show wordVal d = 1 + wordVal (phiWord d) by linarith [hdiff]]
    ring
  rw [hfS_pos, hf_sum, hcomb, hC]
  field_simp [hα0.ne', hXi_pos.ne']

/-! ### Monotonicity trichotomy on `matchingInterval d` -/

/-- When `𝔫(d) = 1`, `f_S` and `f_T` are constant on the matching interval `I_d`. -/
theorem freq_const_of_nCount_eq_one {d : List ℤ} (hd : HasPropertyM d) (hn : nCount d = 1)
    {α : ℝ} (hα : α ∈ matchingInterval d) :
    freqS α = 1 + KConst d / (β * wordVal (XiWord d)) ∧
    freqT α = 2 - 1 / (1 + KConst d / (β * wordVal (XiWord d))) := by
  have hαIoc := (I_delta_nonempty_etc hd).2 hα
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hαIoc.1.le, hαIoc.2⟩
  have hS : freqS α = 1 + KConst d / (β * wordVal (XiWord d)) := by
    rw [freqS_eq_of_mem_matchingInterval hd hα, hn]
    ring
  exact ⟨hS, by rw [freqT_eq hαIcc, hS]⟩

/-- When `𝔫(d) > 1`, both `f_S` and `f_T` are strictly increasing on `I_d`. -/
theorem freq_strictMonoOn_of_one_lt_nCount {d : List ℤ} (hd : HasPropertyM d)
    (hn : 1 < nCount d) :
    StrictMonoOn freqS (matchingInterval d) ∧ StrictMonoOn freqT (matchingInterval d) := by
  have hden : 0 < β * wordVal (XiWord d) := mul_pos β_pos (wordVal_XiWord_pos hd.1)
  have hnum : (0 : ℝ) < (nCount d : ℝ) - 1 := by
    have : (1 : ℝ) < (nCount d : ℝ) := by exact_mod_cast hn
    linarith
  have hS : StrictMonoOn freqS (matchingInterval d) := by
    intro α₁ hα₁ α₂ hα₂ hlt
    have hα₁_pos : 0 < α₁ := by linarith [((I_delta_nonempty_etc hd).2 hα₁).1]
    have hα₂_pos : 0 < α₂ := by linarith [((I_delta_nonempty_etc hd).2 hα₂).1]
    rw [freqS_eq_of_mem_matchingInterval hd hα₁, freqS_eq_of_mem_matchingInterval hd hα₂]
    have hinv : 1 / α₂ < 1 / α₁ := one_div_lt_one_div_of_lt hα₁_pos hlt
    have h1 : ((nCount d : ℝ) - 1) / α₂ < ((nCount d : ℝ) - 1) / α₁ := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left hinv hnum
    have h2 : (1 / (β * wordVal (XiWord d))) * (((nCount d : ℝ) - 1) / α₂ - KConst d) <
        (1 / (β * wordVal (XiWord d))) * (((nCount d : ℝ) - 1) / α₁ - KConst d) :=
      mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr hden)
    linarith
  refine ⟨hS, fun α₁ hα₁ α₂ hα₂ hlt => ?_⟩
  have hα₁_Icc : α₁ ∈ Icc (1 : ℝ) β :=
    ⟨((I_delta_nonempty_etc hd).2 hα₁).1.le, ((I_delta_nonempty_etc hd).2 hα₁).2⟩
  have hα₂_Icc : α₂ ∈ Icc (1 : ℝ) β :=
    ⟨((I_delta_nonempty_etc hd).2 hα₂).1.le, ((I_delta_nonempty_etc hd).2 hα₂).2⟩
  rw [freqT_eq hα₁_Icc, freqT_eq hα₂_Icc]
  have hinv := one_div_lt_one_div_of_lt (freqS_pos hα₁_Icc) (hS hα₁ hα₂ hlt)
  linarith

/-- When `𝔫(d) < 1`, both `f_S` and `f_T` are strictly decreasing on `I_d`. -/
theorem freq_strictAntiOn_of_nCount_lt_one {d : List ℤ} (hd : HasPropertyM d)
    (hn : nCount d < 1) :
    StrictAntiOn freqS (matchingInterval d) ∧ StrictAntiOn freqT (matchingInterval d) := by
  have hden : 0 < β * wordVal (XiWord d) := mul_pos β_pos (wordVal_XiWord_pos hd.1)
  have hnum : (nCount d : ℝ) - 1 < 0 := by
    have : (nCount d : ℝ) < (1 : ℝ) := by exact_mod_cast hn
    linarith
  have hS : StrictAntiOn freqS (matchingInterval d) := by
    intro α₁ hα₁ α₂ hα₂ hlt
    have hα₁_pos : 0 < α₁ := by linarith [((I_delta_nonempty_etc hd).2 hα₁).1]
    have hα₂_pos : 0 < α₂ := by linarith [((I_delta_nonempty_etc hd).2 hα₂).1]
    rw [freqS_eq_of_mem_matchingInterval hd hα₁, freqS_eq_of_mem_matchingInterval hd hα₂]
    have hinv : 1 / α₂ < 1 / α₁ := one_div_lt_one_div_of_lt hα₁_pos hlt
    have h1 : ((nCount d : ℝ) - 1) / α₁ < ((nCount d : ℝ) - 1) / α₂ := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_neg_left hinv hnum
    have h2 : (1 / (β * wordVal (XiWord d))) * (((nCount d : ℝ) - 1) / α₁ - KConst d) <
        (1 / (β * wordVal (XiWord d))) * (((nCount d : ℝ) - 1) / α₂ - KConst d) :=
      mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr hden)
    linarith
  refine ⟨hS, fun α₁ hα₁ α₂ hα₂ hlt => ?_⟩
  have hα₁_Icc : α₁ ∈ Icc (1 : ℝ) β :=
    ⟨((I_delta_nonempty_etc hd).2 hα₁).1.le, ((I_delta_nonempty_etc hd).2 hα₁).2⟩
  have hα₂_Icc : α₂ ∈ Icc (1 : ℝ) β :=
    ⟨((I_delta_nonempty_etc hd).2 hα₂).1.le, ((I_delta_nonempty_etc hd).2 hα₂).2⟩
  rw [freqT_eq hα₁_Icc, freqT_eq hα₂_Icc]
  have hinv := one_div_lt_one_div_of_lt (freqS_pos hα₂_Icc) (hS hα₁ hα₂ hlt)
  linarith

/-- Monotonicity trichotomy on each matching interval `I_d`: `f_S` and `f_T` are simultaneously
constant (`𝔫(d) = 1`), strictly increasing (`𝔫(d) > 1`), or strictly decreasing (`𝔫(d) < 1`). -/
theorem freq_monotonicity_on_matchingInterval {d : List ℤ} (hd : HasPropertyM d) :
    ((∀ α₁ ∈ matchingInterval d, ∀ α₂ ∈ matchingInterval d,
        freqS α₁ = freqS α₂ ∧ freqT α₁ = freqT α₂) ∨
      (StrictMonoOn freqS (matchingInterval d) ∧ StrictMonoOn freqT (matchingInterval d)) ∨
      (StrictAntiOn freqS (matchingInterval d) ∧ StrictAntiOn freqT (matchingInterval d))) := by
  rcases lt_trichotomy (nCount d) 1 with hlt | heq | hgt
  · exact Or.inr (Or.inr (freq_strictAntiOn_of_nCount_lt_one hd hlt))
  · left; intro α₁ hα₁ α₂ hα₂
    have h1 := freq_const_of_nCount_eq_one hd heq hα₁
    have h2 := freq_const_of_nCount_eq_one hd heq hα₂
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  · exact Or.inr (Or.inl (freq_strictMonoOn_of_one_lt_nCount hd hgt))

/-! ### Example 3.1: Explicit frequencies on `I_{1001}` and `I_{1010}` -/

private lemma hasPropertyM_of_fin' {d e : List ℤ} (hadm : IsAdmissibleBlockForm d)
    {n : ℕ} (hdlen : d.length = n) (he_eq : negWord (phiWord d) = e) (helen : e.length = n)
    (hfin : ∀ w ∈ ([d, e] : List (List ℤ)), ∀ j < n,
      (∀ k < n, w.getD (k + j) 0 = d.getD k 0) ∨
        ∃ k < n, (∀ i < k, w.getD (i + j) 0 = d.getD i 0) ∧ w.getD (k + j) 0 < d.getD k 0) :
    HasPropertyM d := by
  refine ⟨hadm, fun j => ?_⟩
  rw [he_eq]
  have hcheck (w : List ℤ) (hwmem : w ∈ ([d, e] : List (List ℤ))) (hwlen : w.length = n) :
      seqLe (shift j (padZero w)) (padZero d) := by
    by_cases hj : j < n
    · rcases hfin w hwmem j hj with hall | ⟨k, _, hpre, hlt⟩
      · left; ext k
        by_cases hk : k < n
        · exact hall k hk
        · simp [shift_def, padZero_getD_eq_zero (show w.length ≤ k + j by omega),
            padZero_getD_eq_zero (show d.length ≤ k by omega)]
      · exact Or.inr ⟨k, hpre, hlt⟩
    · right; refine ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      have hd0 : padZero d 0 = 1 := by rcases hadm with rfl | ⟨_, _, rfl⟩ <;> rfl
      simp only [shift_def, padZero_getD_eq_zero (show w.length ≤ 0 + j by omega), hd0]; norm_num
  exact ⟨hcheck d (by simp) hdlen, hcheck e (by simp) helen⟩

/-- The word `1010` satisfies Property `M`. -/
theorem hasPropertyM_one_zero_one_zero : HasPropertyM [1, 0, 1, 0] :=
  hasPropertyM_of_fin' (e := [0, 0, 0, 1])
    (Or.inr ⟨[2], ⟨by decide, by decide, by decide⟩, rfl⟩) rfl (by decide) rfl (by decide)

/-- The word `1010` belongs to `ℳ_U`. -/
theorem isUnexceptionalM_one_zero_one_zero : IsUnexceptionalM [1, 0, 1, 0] :=
  ⟨hasPropertyM_one_zero_one_zero, by decide, by decide⟩

/-- Explicit interval formula `I_{1010} = (1 + 1/β^4, 1 + 1/β^3)`. -/
theorem matchingInterval_one_zero_one_zero :
    matchingInterval [1, 0, 1, 0] = Ioo (1 + 1 / β ^ 4) (1 + 1 / β ^ 3) := by
  have hβ := β_ne_zero
  have hv : wordVal [1, 0, 1, 0] = 1 / β + 1 / β ^ 3 := by
    simp [wordVal_cons, wordVal_nil]; field_simp
  have hne : ([1, 0, 1, 0] : List ℤ) ≠ [1, 0] := by decide
  have hm : alphaMinus [1, 0, 1, 0] = 1 + 1 / β ^ 4 := by
    simp only [alphaMinus_def, hne, ↓reduceIte, hv, List.length_cons, List.length_nil,
      List.getLastD_cons, List.getLastD_nil, Int.toNat_zero, pow_zero]
    have hden : β ^ 4 * (1 / β + 1 / β ^ 3) + 1 ≠ 0 := by positivity [β_pos]
    rw [div_eq_iff hden, inv_β_pow_four_eq, inv_β_cube_eq, β_pow_four, inv_β_eq]
    nlinarith [β_sq]
  have hp : alphaPlus [1, 0, 1, 0] = 1 + 1 / β ^ 3 := by
    simp only [alphaPlus_def, hne, ↓reduceIte, hv, List.length_cons, List.length_nil,
      List.getLastD_cons, List.getLastD_nil, Int.toNat_zero, Nat.sub_zero, pow_one]
    have hden : β ^ 4 * (1 / β + 1 / β ^ 3) - β ≠ 0 := by
      have : β ^ 4 * (1 / β + 1 / β ^ 3) - β = β ^ 3 := by field_simp; ring
      rw [this]; exact pow_ne_zero 3 hβ
    rw [div_eq_iff hden, inv_β_cube_eq, β_pow_four, inv_β_eq]
    nlinarith [β_sq]
  simp only [matchingInterval_def, hne, ↓reduceIte, hm, hp]

/-- Example 3.1 (`freq_eg`, part 1): `f_S(α) = 4/5` and `f_T(α) = 3/4` on `I_{1001}`. -/
theorem example_freq_S_T_1001 {α : ℝ} (hα : α ∈ matchingInterval [1, 0, 0, 1]) :
    freqS α = 4 / 5 ∧ freqT α = 3 / 4 := by
  have hαIoc := (I_delta_nonempty_etc hasPropertyM_one_zero_zero_one).2 hα
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hαIoc.1.le, hαIoc.2⟩
  obtain ⟨hn, _, _, hval⟩ := example_freq_1001
  have hS : freqS α = 4 / 5 :=
    ((freq_const_of_nCount_eq_one hasPropertyM_one_zero_zero_one hn hα).1).trans hval
  exact ⟨hS, by rw [freqT_eq hαIcc, hS]; norm_num⟩

/-- Example 3.1 (`freq_eg`, part 2): `f_S(α) = 4/5` and `f_T(α) = 3/4` on `I_{1010}`. -/
theorem example_freq_S_T_1010 {α : ℝ} (hα : α ∈ matchingInterval [1, 0, 1, 0]) :
    freqS α = 4 / 5 ∧ freqT α = 3 / 4 := by
  have hαIoc := (I_delta_nonempty_etc hasPropertyM_one_zero_one_zero).2 hα
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hαIoc.1.le, hαIoc.2⟩
  obtain ⟨hn, _, hval⟩ := example_freq_1010
  have hS : freqS α = 4 / 5 :=
    ((freq_const_of_nCount_eq_one hasPropertyM_one_zero_one_zero hn hα).1).trans hval
  exact ⟨hS, by rw [freqT_eq hαIcc, hS]; norm_num⟩

/-! ### Lemma 3.3: Constancy of `f_S` and `f_T` on cascade intervals -/

private lemma eq_const_on_Icc_of_continuousOn_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hIoo : ∀ x ∈ Ioo a b, f x = c) :
    ∀ x ∈ Icc a b, f x = c := by
  have ha_end : f a = c := by
    let u : ℕ → ℝ := fun n => a + (b - a) / ((n : ℝ) + 2)
    have hu_mem (n : ℕ) : u n ∈ Ioo a b := by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (b - a) / ((n : ℝ) + 2) < b - a :=
        div_lt_self (sub_pos.mpr hab) hn
      exact ⟨by linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < (n : ℝ) + 2)],
        by linarith⟩
    have hu_tend : Tendsto u atTop (𝓝 a) := by
      have hdiv : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add hdiv
    have hfa := (hcont a ⟨le_rfl, hab.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hu_mem n)))
    exact tendsto_nhds_unique hfa
      (tendsto_const_nhds.congr fun n => (hIoo (u n) (hu_mem n)).symm)
  have hb_end : f b = c := by
    let v : ℕ → ℝ := fun n => b - (b - a) / ((n : ℝ) + 2)
    have hv_mem (n : ℕ) : v n ∈ Ioo a b := by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (b - a) / ((n : ℝ) + 2) < b - a :=
        div_lt_self (sub_pos.mpr hab) hn
      exact ⟨by linarith,
        by linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
    have hv_tend : Tendsto v atTop (𝓝 b) := by
      have hdiv : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [v] using tendsto_const_nhds.sub hdiv
    have hfb := (hcont b ⟨hab.le, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_tend
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hv_mem n)))
    exact tendsto_nhds_unique hfb
      (tendsto_const_nhds.congr fun n => (hIoo (v n) (hv_mem n)).symm)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact ha_end
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact hb_end
    · exact hIoo x ⟨hax, hxb⟩

/-- Lemma 3.3 (`freq_func_on_cascades`): for every `d ∈ ℳ_U`, `𝔫(ψ(d)) = 1`, the cascade
lower endpoints `α_{ψ^n(d)}^-` decrease strictly to a limit `L ∈ [1, α_d^-)`, and both `f_S` and
`f_T` are constant on `[L, α_d^-]` (and in particular equal their value on `I_{ψ(d)}`). -/
theorem freq_func_on_cascades {d : List ℤ} (hd : IsUnexceptionalM d) :
    nCount (psiWord d) = 1 ∧
    (∃ L : ℝ, L = ⨅ n : ℕ, alphaMinus (psiWord^[n] d) ∧
      Tendsto (fun n => alphaMinus (psiWord^[n] d)) atTop (𝓝 L) ∧
      1 ≤ L ∧ L < alphaMinus d ∧
      (∀ γ ∈ matchingInterval (psiWord d), freqS γ = freqS (alphaMinus d)) ∧
      (∀ α ∈ Icc L (alphaMinus d), freqS α = freqS (alphaMinus d) ∧
        freqT α = freqT (alphaMinus d))) := by
  have hn1 : nCount (psiWord d) = 1 := nCount_psiWord hd
  have hmem (n : ℕ) := psiWord_iterate_mem hd n
  have hIcc_d (n : ℕ) : alphaMinus (psiWord^[n] d) ∈ Icc (1 : ℝ) β := by
    have hb := one_lt_alphaMinus_and_alphaPlus_lt_β (hmem n).1.1 (hmem n).2.1
    have hlt := (alphaMinus_psiWord_antitone hd n).1
    have h2 : alphaMinus (psiWord^[n] d) < β := by
      have hb' := one_lt_alphaMinus_and_alphaPlus_lt_β (hmem (n + 1)).1.1 (hmem (n + 1)).2.1
      rw [(alphaMinus_psiWord_antitone hd n).2] at hb'
      exact hb'.2
    exact ⟨hb.1.le, h2.le⟩
  have hanti : Antitone (fun n => alphaMinus (psiWord^[n] d)) :=
    antitone_nat_of_succ_le fun n => (alphaMinus_psiWord_antitone hd n).1.le
  have hbdd : BddBelow (range (fun n => alphaMinus (psiWord^[n] d))) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hIcc_d n).1⟩
  let L : ℝ := ⨅ n : ℕ, alphaMinus (psiWord^[n] d)
  have hL_tend : Tendsto (fun n => alphaMinus (psiWord^[n] d)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hL_ge1 : 1 ≤ L := le_ciInf fun n => (hIcc_d n).1
  have hL_lt : L < alphaMinus d :=
    (ciInf_le hbdd 1).trans_lt (alphaMinus_psiWord_antitone hd 0).1
  have hstep_const (n : ℕ) :
      ∀ α ∈ Icc (alphaMinus (psiWord^[n + 1] d)) (alphaMinus (psiWord^[n] d)),
        freqS α = freqS (alphaMinus (psiWord^[n] d)) := by
    have hdn : IsUnexceptionalM (psiWord^[n] d) := hmem n
    have hdn1 : IsUnexceptionalM (psiWord^[n + 1] d) := hmem (n + 1)
    have hnc : nCount (psiWord^[n + 1] d) = 1 := by
      rw [Function.iterate_succ_apply']; exact nCount_psiWord hdn
    have hlt_n := (alphaMinus_psiWord_antitone hd n).1
    have hap_n := (alphaMinus_psiWord_antitone hd n).2
    have hI_eq : matchingInterval (psiWord^[n + 1] d) =
        Ioo (alphaMinus (psiWord^[n + 1] d)) (alphaMinus (psiWord^[n] d)) := by
      rw [matchingInterval_def, ite_eq_right hdn1.2.1, hap_n]
    have hIcc_sub : Icc (alphaMinus (psiWord^[n + 1] d)) (alphaMinus (psiWord^[n] d)) ⊆
        Icc (1 : ℝ) β := fun x hx =>
      ⟨(hIcc_d (n + 1)).1.trans hx.1, hx.2.trans (hIcc_d n).2⟩
    let c := 1 + KConst (psiWord^[n + 1] d) / (β * wordVal (XiWord (psiWord^[n + 1] d)))
    have hIoo : ∀ x ∈ Ioo (alphaMinus (psiWord^[n + 1] d)) (alphaMinus (psiWord^[n] d)),
        freqS x = c := fun x hx =>
      (freq_const_of_nCount_eq_one hdn1.1 hnc (hI_eq ▸ hx)).1
    have hall := eq_const_on_Icc_of_continuousOn_Ioo hlt_n
      (freq_funcs_continuous.1.mono hIcc_sub) hIoo
    have htop := hall (alphaMinus (psiWord^[n] d)) ⟨hlt_n.le, le_rfl⟩
    intro α hα; exact (hall α hα).trans htop.symm
  have hconst_n : ∀ n : ℕ,
      ∀ α ∈ Icc (alphaMinus (psiWord^[n] d)) (alphaMinus d), freqS α = freqS (alphaMinus d) := by
    intro n; induction n with
    | zero =>
      intro α hα; have heq : α = alphaMinus d := le_antisymm hα.2 hα.1
      rw [heq]
    | succ n ih =>
      intro α hα
      by_cases hle : α ≤ alphaMinus (psiWord^[n] d)
      · have h1 := hstep_const n α ⟨hα.1, hle⟩
        have h2 := ih (alphaMinus (psiWord^[n] d)) ⟨le_rfl, hanti (Nat.zero_le n)⟩
        exact h1.trans h2
      · exact ih α ⟨(not_le.mp hle).le, hα.2⟩
  have hγ_eq : ∀ γ ∈ matchingInterval (psiWord d), freqS γ = freqS (alphaMinus d) := by
    intro γ hγ
    have hI1 : matchingInterval (psiWord d) = Ioo (alphaMinus (psiWord^[1] d)) (alphaMinus d) := by
      have hne10 : psiWord d ≠ [1, 0] := by simpa using (hmem 1).2.1
      have hap : alphaPlus (psiWord d) = alphaMinus d := by
        simpa using (alphaMinus_psiWord_antitone hd 0).2
      rw [matchingInterval_def, ite_eq_right hne10, hap, Function.iterate_one]
    rw [hI1] at hγ
    exact hconst_n 1 γ (Ioo_subset_Icc_self hγ)
  have hL_eq : freqS L = freqS (alphaMinus d) := by
    have htend_S : Tendsto (fun n => freqS (alphaMinus (psiWord^[n] d))) atTop (𝓝 (freqS L)) :=
      (freq_funcs_continuous.1 L ⟨hL_ge1, hL_lt.le.trans (hIcc_d 0).2⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL_tend
          (Eventually.of_forall hIcc_d))
    have hconst_seq : ∀ n : ℕ, freqS (alphaMinus (psiWord^[n] d)) = freqS (alphaMinus d) :=
      fun n => hconst_n n (alphaMinus (psiWord^[n] d)) ⟨le_rfl, hanti (Nat.zero_le n)⟩
    exact tendsto_nhds_unique htend_S (tendsto_const_nhds.congr fun n => (hconst_seq n).symm)
  refine ⟨hn1, L, rfl, hL_tend, hL_ge1, hL_lt, hγ_eq, fun α hα => ?_⟩
  have hα_Icc : α ∈ Icc (1 : ℝ) β := ⟨hL_ge1.trans hα.1, hα.2.trans (hIcc_d 0).2⟩
  have hd_Icc : alphaMinus d ∈ Icc (1 : ℝ) β := hIcc_d 0
  have hS : freqS α = freqS (alphaMinus d) := by
    rcases eq_or_lt_of_le hα.1 with rfl | hL_lt_α
    · exact hL_eq
    · obtain ⟨n, hn⟩ := ((tendsto_order.mp hL_tend).2 α hL_lt_α).exists
      exact hconst_n n α ⟨hn.le, hα.2⟩
  exact ⟨hS, by rw [freqT_eq hα_Icc, freqT_eq hd_Icc, hS]⟩

end Papers.arxiv_2301_08623
