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

public import Papers.arxiv_2301_08623.FrequencyBirkhoff

import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison

/-!
# Section 3.2 (Part 1b): Continuity of `f_S` and `f_T`

This module proves Proposition 3.2 (`freq_funcs_continuous`) of Dajani and Sanderson
(arXiv:2301.08623): the asymptotic frequency functions `freqS` (`f_S`) and `freqT` (`f_T`) are
continuous on `[1, β]`.

Using the uniform bounded-variation bound `eVariationOn_fDensity_le` together with TauCeti's
bounded-variation compactness theorem
`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le` and
`BoundedVariationOn.totalVariationOn_Ioo_eq_eVariationOn_rightLim`, any sequence `fDensity (α_n)`
with `α_n → α_0` admits a subsequence converging in `L¹([-1, 1])` to a probability density whose
measure is `S_{α_0}`-invariant and hence equals `nuMeasure α_0`. Equation (14) (`freqT_eq`) then
yields continuity of `freqT`.

## Source correspondence
Compiled LaTeX lines 955–960 (`freq_funcs_continuous`) of `arXiv:2301.08623`
`ergodic_properties_of_a_parameterised_family_of_symmetric_golden_maps.tex` (arXiv:2301.08623v1).
-/

public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-! ### Uniform total variation of `fDensity α` on `ℝ` and `(-2, 2)` -/

private lemma fDensity_eq_zero_of_notMem_Icc {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β)
    (hx : x ∉ Icc (-1 : ℝ) 1) : fDensity α x = 0 := by
  rw [fDensity_def]
  by_cases hα1 : α = 1
  · simp only [hα1, ↓reduceIte, hx]
  · simp only [hα1, ↓reduceIte]
    have hx' : x ∉ Ico (-1 : ℝ) 1 := fun h => hx ⟨h.1, h.2.le⟩
    rw [fUnnorm_eq_zero_of_notMem_Ico hα hx', mul_zero]

private lemma eVariationOn_fDensity_univ_le {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    eVariationOn (fDensity α) univ ≤ ENNReal.ofReal (4 * β ^ 2) := by
  classical
  set f := fDensity α
  have hbdd (x : ℝ) : ‖f x‖ₑ ≤ ENNReal.ofReal (β ^ 2) := by
    rw [Real.eNorm_eq_ofReal (fDensity_nonneg hα x)]
    exact ENNReal.ofReal_le_ofReal (fDensity_le hα x)
  refine iSup_le fun ⟨n, ⟨u, hu, _⟩⟩ => ?_
  let S_in := (Finset.range (n + 1)).filter fun i => u i ∈ Icc (-1 : ℝ) 1
  by_cases hne : S_in.Nonempty
  · set a := S_in.min' hne; set b := S_in.max' hne
    have ha_mem : a ∈ S_in := Finset.min'_mem S_in hne
    have hb_mem : b ∈ S_in := Finset.max'_mem S_in hne
    have haI : u a ∈ Icc (-1 : ℝ) 1 := (Finset.mem_filter.mp ha_mem).2
    have hbI : u b ∈ Icc (-1 : ℝ) 1 := (Finset.mem_filter.mp hb_mem).2
    have hab : a ≤ b := Finset.min'_le S_in b hb_mem
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1)
    have hmem_iff (i : ℕ) (hi : i ≤ n) : u i ∈ Icc (-1 : ℝ) 1 ↔ a ≤ i ∧ i ≤ b :=
      ⟨fun h => ⟨Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩),
          Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)⟩,
        fun ⟨h1, h2⟩ => ordConnected_Icc.out haI hbI ⟨hu h1, hu h2⟩⟩
    have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
        edist (f (u (i + 1))) (f (u i)) ≤
          (if i + 1 = a then ENNReal.ofReal (β ^ 2) else 0) +
          (if a ≤ i ∧ i < b then edist (f (u (i + 1))) (f (u i)) else 0) +
          (if i = b then ENNReal.ofReal (β ^ 2) else 0) := by
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hm1 := hmem_iff i hi_lt.le; have hm2 := hmem_iff (i + 1) hi_lt
      by_cases h1 : u i ∈ Icc (-1 : ℝ) 1 <;> by_cases h2 : u (i + 1) ∈ Icc (-1 : ℝ) 1
      · have ⟨ha1, _⟩ := hm1.mp h1; have ⟨_, hb2⟩ := hm2.mp h2
        simp only [show a ≤ i ∧ i < b from ⟨ha1, by omega⟩]
        exact le_trans le_add_self (le_add_right le_rfl)
      · have ⟨_, hb1⟩ := hm1.mp h1; have heq : i = b := by have := mt hm2.mpr h2; omega
        have hf2 : f (u (i + 1)) = 0 := fDensity_eq_zero_of_notMem_Icc hα h2
        rw [hf2, edist_zero_left, heq]
        simp only [↓reduceIte]; exact (hbdd _).trans le_add_self
      · have ⟨ha2, _⟩ := hm2.mp h2; have heq : i + 1 = a := by have := mt hm1.mpr h1; omega
        have hf1 : f (u i) = 0 := fDensity_eq_zero_of_notMem_Icc hα h1
        rw [hf1, edist_zero_right, heq]
        simp only [↓reduceIte]
        exact (hbdd _).trans (le_trans (le_add_right le_rfl) (le_add_right le_rfl))
      · have hf1 : f (u i) = 0 := fDensity_eq_zero_of_notMem_Icc hα h1
        have hf2 : f (u (i + 1)) = 0 := fDensity_eq_zero_of_notMem_Icc hα h2
        rw [hf1, hf2, edist_self]
        exact zero_le
    set S_mid := ∑ j ∈ Finset.range (b - a), edist (f (u (a + (j + 1)))) (f (u (a + j)))
    have hmid_eq : (∑ i ∈ Finset.range n,
        if a ≤ i ∧ i < b then edist (f (u (i + 1))) (f (u i)) else 0) = S_mid := by
      have hfilt : (Finset.range n).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        exact ⟨fun ⟨_, h⟩ => h, fun ⟨h1, h2⟩ => ⟨lt_of_lt_of_le h2 hbn, h1, h2⟩⟩
      rw [← Finset.sum_filter, hfilt]
      refine Finset.sum_bij (fun i _ => i - a)
        (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h => by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun j hj => ⟨a + j, Finset.mem_Ico.mpr
          ⟨Nat.le_add_right a j, by rw [Finset.mem_range] at hj; omega⟩,
          Nat.add_sub_cancel_left _ _⟩)
        fun i hi => by
          rw [Finset.mem_Ico] at hi
          rw [show a + (i - a + 1) = i + 1 by omega, Nat.add_sub_cancel' hi.1]
    have hmid_le : S_mid ≤ ENNReal.ofReal (2 * β ^ 2) := by
      let u' : ℕ → ℝ := fun j => u (min (a + j) b)
      have hmid_u' : S_mid = ∑ j ∈ Finset.range (b - a), edist (f (u' (j + 1))) (f (u' j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt := Finset.mem_range.mp hj
        simp only [u', min_eq_left (by omega : a + (j + 1) ≤ b), min_eq_left (by omega : a + j ≤ b)]
      have hv_le := eVariationOn.sum_le (f := f) (u := u') (n := b - a)
        (fun _ _ h => hu (Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans (Nat.add_le_add_left h a),
          Nat.min_le_right _ _⟩))
        (fun j => (hmem_iff (min (a + j) b) (by omega)).mpr ⟨by omega, Nat.min_le_right _ _⟩)
      rw [hmid_u']
      exact hv_le.trans (eVariationOn_fDensity_le hα)
    have hpt_le (c : ℕ) : (∑ i ∈ Finset.range n, if i = c then ENNReal.ofReal (β ^ 2) else 0) ≤
        ENNReal.ofReal (β ^ 2) := by
      by_cases hc : c < n
      · rw [Finset.sum_eq_single c (fun i _ hne => ite_eq_right hne) fun h =>
          (h (Finset.mem_range.mpr hc)).elim, ite_eq_left rfl]
      · rw [Finset.sum_eq_zero fun i hi =>
          ite_eq_right (c := i = c) fun heq => hc (heq ▸ Finset.mem_range.mp hi)]
        exact zero_le
    have hleft_le : (∑ i ∈ Finset.range n, if i + 1 = a then ENNReal.ofReal (β ^ 2) else 0) ≤
        ENNReal.ofReal (β ^ 2) := by
      by_cases ha0 : 0 < a
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (hpt_le (a - 1))
        congr 1; exact propext (by omega)
      · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)]; exact zero_le
    calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
        ≤ (∑ i ∈ Finset.range n, if i + 1 = a then ENNReal.ofReal (β ^ 2) else 0) + S_mid +
          (∑ i ∈ Finset.range n, if i = b then ENNReal.ofReal (β ^ 2) else 0) := by
            rw [← hmid_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum hterm
      _ ≤ ENNReal.ofReal (β ^ 2) + ENNReal.ofReal (2 * β ^ 2) + ENNReal.ofReal (β ^ 2) :=
            add_le_add (add_le_add hleft_le hmid_le) (hpt_le b)
      _ = ENNReal.ofReal (4 * β ^ 2) := by
            rw [← ENNReal.ofReal_add (sq_nonneg β) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (sq_nonneg β)]
            congr 1; ring
  · have hall : ∀ i ≤ n, f (u i) = 0 := fun i hi => fDensity_eq_zero_of_notMem_Icc hα fun hmem =>
      hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩⟩
    rw [Finset.sum_eq_zero fun i hi => by
      have hi_lt := Finset.mem_range.mp hi
      rw [hall (i + 1) hi_lt, hall i hi_lt.le, edist_self]]
    exact zero_le

private lemma totalVariationOn_fDensity_le {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    TauCeti.totalVariationOn volume ⟨Ioo (-2 : ℝ) 2, isOpen_Ioo⟩ (fDensity α) ≤
      ENNReal.ofReal (4 * β ^ 2) := by
  have hbv : BoundedVariationOn (fDensity α) univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_fDensity_univ_le hα)
  rw [hbv.totalVariationOn_Ioo_eq_eVariationOn_rightLim (-2) 2]
  exact (eVariationOn.eVariationOn_rightLim_le isOpen_Ioo).trans
    ((eVariationOn.mono _ (subset_univ _)).trans (eVariationOn_fDensity_univ_le hα))

/-! ### Sequential total-variation compactness and limit identification -/

private lemma symmDiff_Ico_mem_Icc_bound {u v a b δ : ℝ} (huv : |u - v| ≤ δ)
    (hdiff : ¬(u ∈ Ico a b ↔ v ∈ Ico a b)) :
    v ∈ Icc (a - δ) (a + δ) ∪ Icc (b - δ) (b + δ) := by
  obtain ⟨h1, h2⟩ := abs_le.mp huv
  have hδ : 0 ≤ δ := (abs_nonneg (u - v)).trans huv
  by_cases hv : v ∈ Ico a b
  · have hu : u ∉ Ico a b := fun h => hdiff (iff_of_true h hv)
    simp only [mem_Ico, not_and_or, not_le, not_lt] at hu
    rcases hu with hlt | hge
    · exact Or.inl ⟨by linarith [hv.1], by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith [hv.2]⟩
  · have hu : u ∈ Ico a b := by_contra fun h => hdiff (iff_of_false h hv)
    simp only [mem_Ico, not_and_or, not_le, not_lt] at hv
    rcases hv with hlt | hge
    · exact Or.inl ⟨by linarith [hu.1], by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith [hu.2]⟩

private lemma nuMeasure_preimage_S_Ico_diff_le {α₀ : ℝ} (hα₀ : α₀ ∈ Icc (1 : ℝ) β)
    (α₁ α₂ a b : ℝ) :
    nuMeasure α₀ ((S α₁) ⁻¹' Ico a b \ (S α₂) ⁻¹' Ico a b) ≤
      ENNReal.ofReal (8 * β * |α₁ - α₂|) := by
  set δ := |α₁ - α₂|
  have hδ : 0 ≤ δ := abs_nonneg _
  have hsub : ((S α₁) ⁻¹' Ico a b \ (S α₂) ⁻¹' Ico a b) ∩ Icc (-1 : ℝ) 1 ⊆
      ((fun x => β * x + α₂) ⁻¹' Icc (a - δ) (a + δ)) ∪
      ((fun x => β * x + α₂) ⁻¹' Icc (b - δ) (b + δ)) ∪
      ((fun x => β * x - α₂) ⁻¹' Icc (a - δ) (a + δ)) ∪
      ((fun x => β * x - α₂) ⁻¹' Icc (b - δ) (b + δ)) := by
    rintro x ⟨⟨h1, h2⟩, hxI⟩
    have hdiff : ¬(S α₁ x ∈ Ico a b ↔ S α₂ x ∈ Ico a b) := fun h => h2 (h.mp h1)
    rw [← J_union_eq] at hxI
    rcases hxI with (hx | hx) | hx
    · have huv : |S α₁ x - S α₂ x| ≤ δ := by
        rw [S_of_mem_J_neg hx, S_of_mem_J_neg hx, show β * x + α₁ - (β * x + α₂) = α₁ - α₂ by ring]
      have hm := symmDiff_Ico_mem_Icc_bound huv hdiff
      rw [S_of_mem_J_neg hx] at hm
      rcases hm with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
    · rw [S_of_mem_J_zero hx, S_of_mem_J_zero hx] at hdiff; exact absurd Iff.rfl hdiff
    · have huv : |S α₁ x - S α₂ x| ≤ δ := by
        rw [S_of_mem_J_pos hx, S_of_mem_J_pos hx,
          show β * x - α₁ - (β * x - α₂) = -(α₁ - α₂) by ring, abs_neg]
      have hm := symmDiff_Ico_mem_Icc_bound huv hdiff
      rw [S_of_mem_J_pos hx] at hm
      rcases hm with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hvol_aff (c m : ℝ) :
      volume ((fun x : ℝ => β * x + c) ⁻¹' Icc (m - δ) (m + δ)) = ENNReal.ofReal (2 * δ / β) := by
    rw [show (fun x : ℝ => β * x + c) ⁻¹' Icc (m - δ) (m + δ) =
        (fun x => β * x) ⁻¹' ((fun y => y + c) ⁻¹' Icc (m - δ) (m + δ)) from rfl,
      Real.volume_preimage_mul_left β_ne_zero, measure_preimage_add_right, Real.volume_Icc,
      abs_of_pos (inv_pos.mpr β_pos), ← ENNReal.ofReal_mul (inv_nonneg.mpr β_pos.le)]
    congr 1; ring
  have hvol_sub_aff (m : ℝ) :
      volume ((fun x : ℝ => β * x - α₂) ⁻¹' Icc (m - δ) (m + δ)) =
        ENNReal.ofReal (2 * δ / β) := by
    simpa only [sub_eq_add_neg] using hvol_aff (-α₂) m
  have hvol_sub : volume (((S α₁) ⁻¹' Ico a b \ (S α₂) ⁻¹' Ico a b) ∩ Icc (-1 : ℝ) 1) ≤
      ENNReal.ofReal (8 * δ / β) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl).trans ?_
    rw [hvol_aff, hvol_aff, hvol_sub_aff, hvol_sub_aff,
      ← ENNReal.ofReal_add (by positivity [β_pos]) (by positivity [β_pos]),
      ← ENNReal.ofReal_add (by positivity [β_pos]) (by positivity [β_pos]),
      ← ENNReal.ofReal_add (by positivity [β_pos]) (by positivity [β_pos])]
    refine ENNReal.ofReal_le_ofReal ?_; ring_nf; rfl
  have hm_set : MeasurableSet ((S α₁) ⁻¹' Ico a b \ (S α₂) ⁻¹' Ico a b) :=
    (measurableSet_Ico.preimage (measurable_S α₁)).diff
      (measurableSet_Ico.preimage (measurable_S α₂))
  rw [nuMeasure_def, withDensity_apply _ hm_set, Measure.restrict_restrict hm_set]
  calc ∫⁻ x in ((S α₁) ⁻¹' Ico a b \ (S α₂) ⁻¹' Ico a b) ∩ Icc (-1 : ℝ) 1,
        ENNReal.ofReal (fDensity α₀ x)
      ≤ ∫⁻ _ in ((S α₁) ⁻¹' Ico a b \ (S α₂) ⁻¹' Ico a b) ∩ Icc (-1 : ℝ) 1,
          ENNReal.ofReal (β ^ 2) :=
        setLIntegral_mono' (hm_set.inter measurableSet_Icc) fun x _ =>
          ENNReal.ofReal_le_ofReal (fDensity_le hα₀ x)
    _ = ENNReal.ofReal (β ^ 2) *
          volume (((S α₁) ⁻¹' Ico a b \ (S α₂) ⁻¹' Ico a b) ∩ Icc (-1 : ℝ) 1) :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (β ^ 2) * ENNReal.ofReal (8 * δ / β) := mul_le_mul_right hvol_sub _
    _ = ENNReal.ofReal (8 * β * δ) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg β)]
        congr 1; field_simp [β_ne_zero]

private lemma nuMeasure_preimage_S_Ico_le_add {α₁ : ℝ} (hα₁ : α₁ ∈ Icc (1 : ℝ) β)
    (β₁ β₂ a b : ℝ) :
    nuMeasure α₁ ((S β₁) ⁻¹' Ico a b) ≤
      nuMeasure α₁ ((S β₂) ⁻¹' Ico a b) + ENNReal.ofReal (8 * β * |β₁ - β₂|) := by
  classical
  calc nuMeasure α₁ ((S β₁) ⁻¹' Ico a b)
      ≤ nuMeasure α₁ (((S β₁) ⁻¹' Ico a b \ (S β₂) ⁻¹' Ico a b) ∪ (S β₂) ⁻¹' Ico a b) :=
        measure_mono fun x hx =>
          if h : x ∈ (S β₂) ⁻¹' Ico a b then Or.inr h else Or.inl ⟨hx, h⟩
    _ ≤ nuMeasure α₁ ((S β₁) ⁻¹' Ico a b \ (S β₂) ⁻¹' Ico a b) +
          nuMeasure α₁ ((S β₂) ⁻¹' Ico a b) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (8 * β * |β₁ - β₂|) + nuMeasure α₁ ((S β₂) ⁻¹' Ico a b) :=
        add_le_add (nuMeasure_preimage_S_Ico_diff_le hα₁ β₁ β₂ a b) le_rfl
    _ = nuMeasure α₁ ((S β₂) ⁻¹' Ico a b) + ENNReal.ofReal (8 * β * |β₁ - β₂|) := add_comm _ _

private lemma lintegral_ofReal_abs_sub_le {f g : ℝ → ℝ} (hf : Measurable f) (hg_m : Measurable g)
    (hg : ∀ x, 0 ≤ g x) (S : Set ℝ) :
    ∫⁻ x in S, ENNReal.ofReal (f x) ≤
      (∫⁻ x in S, ENNReal.ofReal (g x)) + ∫⁻ x in S, ‖f x - g x‖ₑ := by
  calc ∫⁻ x in S, ENNReal.ofReal (f x)
      ≤ ∫⁻ x in S, (ENNReal.ofReal (g x) + ‖f x - g x‖ₑ) :=
        lintegral_mono fun x => by
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (hg x) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f x - g x)])
    _ = (∫⁻ x in S, ENNReal.ofReal (g x)) + ∫⁻ x in S, ‖f x - g x‖ₑ :=
        lintegral_add_right _ (hf.sub hg_m).eNorm

private lemma exists_subseq_nuMeasure_tendsto {α' : ℕ → ℝ} (hmem : ∀ n, α' n ∈ Icc (1 : ℝ) β)
    {α₀ : ℝ} (hα₀ : α₀ ∈ Icc (1 : ℝ) β) (htend : Tendsto α' atTop (𝓝 α₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => nuMeasure (α' (φ j)) J_zero) atTop (𝓝 (nuMeasure α₀ J_zero)) := by
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo (-2 : ℝ) 2, isOpen_Ioo⟩
  have hIcc_sub : Icc (-1 : ℝ) 1 ⊆ (Ω : Set ℝ) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let M : ℝ≥0 := ⟨4 * β ^ 2, by positivity⟩
  have hM_eq : (M : ℝ≥0∞) = ENNReal.ofReal (4 * β ^ 2) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hM_ge1 : (1 : ℝ≥0∞) ≤ M := by
    rw [hM_eq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [one_lt_β])
  obtain ⟨v, hv_loc, φ, hφ, hlim⟩ :=
    TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le
      (μ := volume) (Ω := Ω) (u := fun n => fDensity (α' n))
      (fun n => (measurable_fDensity (α' n)).aestronglyMeasurable)
      (fun K _ hKΩ => ⟨Ω, hKΩ, le_rfl, M, fun n => by
        have : IsProbabilityMeasure (nuMeasure (α' n)) := isProbabilityMeasure_nuMeasure (hmem n)
        have hlint_le : ∫⁻ x in (Ω : Set ℝ), ‖fDensity (α' n) x‖ₑ ≤ 1 := by
          have hprob : ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (fDensity (α' n) x) = 1 := by
            simpa [nuMeasure_def, withDensity_apply _ .univ] using
              measure_univ (μ := nuMeasure (α' n))
          rw [← hprob, ← lintegral_indicator Ω.isOpen.measurableSet,
            ← lintegral_indicator measurableSet_Icc]
          refine lintegral_mono fun x => ?_
          by_cases hxO : x ∈ (Ω : Set ℝ)
          · rw [indicator_of_mem hxO]
            by_cases hxI : x ∈ Icc (-1 : ℝ) 1
            · rw [indicator_of_mem hxI, Real.eNorm_eq_ofReal (fDensity_nonneg (hmem n) x)]
            · rw [indicator_of_notMem hxI, fDensity_eq_zero_of_notMem_Icc (hmem n) hxI, eNorm_zero]
          · rw [indicator_of_notMem hxO]; exact zero_le
        exact ⟨hlint_le.trans hM_ge1, hM_eq ▸ totalVariationOn_fDensity_le (hmem n)⟩⟩)
  have hlim_Icc := hlim (Icc (-1 : ℝ) 1) isCompact_Icc hIcc_sub
  have hv_int : IntegrableOn v (Icc (-1 : ℝ) 1) volume :=
    (hv_loc.mono_set hIcc_sub).integrableOn_isCompact isCompact_Icc
  let v' : ℝ → ℝ := hv_int.aestronglyMeasurable.mk v
  have hv'_meas : Measurable v' := hv_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv_ae : v =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] v' := hv_int.aestronglyMeasurable.ae_eq_mk
  let g : ℝ → ℝ := fun x => max (v' x) 0
  have hg_meas : Measurable g := hv'_meas.max measurable_const
  have hg_nn (x : ℝ) : 0 ≤ g x := le_max_right _ _
  let ε : ℕ → ℝ≥0∞ := fun j => ∫⁻ x in Icc (-1 : ℝ) 1, ‖fDensity (α' (φ j)) x - g x‖ₑ
  have hε_le (j : ℕ) : ε j ≤ ∫⁻ x in Icc (-1 : ℝ) 1, ‖fDensity (α' (φ j)) x - v x‖ₑ := by
    calc ε j ≤ ∫⁻ x in Icc (-1 : ℝ) 1, ‖fDensity (α' (φ j)) x - v' x‖ₑ := by
          refine lintegral_mono fun x => ?_
          simp only [Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnn := fDensity_nonneg (hmem (φ j)) x
          by_cases hv0 : 0 ≤ v' x
          · simp only [g, max_eq_left hv0]; exact le_rfl
          · push Not at hv0
            rw [show g x = 0 from max_eq_right hv0.le, sub_zero, abs_of_nonneg hnn,
              abs_of_nonneg (by linarith)]
            linarith
      _ = ∫⁻ x in Icc (-1 : ℝ) 1, ‖fDensity (α' (φ j)) x - v x‖ₑ :=
          lintegral_congr_ae (hv_ae.symm.mono fun x hx => by simp [hx])
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_Icc
      (fun _ => zero_le) hε_le
  let ρ : Measure ℝ :=
    (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (g x))
  have happrox {A : Set ℝ} (hA : MeasurableSet A) (j : ℕ) :
      nuMeasure (α' (φ j)) A ≤ ρ A + ε j ∧ ρ A ≤ nuMeasure (α' (φ j)) A + ε j := by
    have hm_sub : A ∩ Icc (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := inter_subset_right
    have hfd_meas := measurable_fDensity (α' (φ j))
    rw [nuMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA,
      show ρ A = ∫⁻ x in A ∩ Icc (-1 : ℝ) 1, ENNReal.ofReal (g x) by
        rw [withDensity_apply _ hA, Measure.restrict_restrict hA]]
    refine ⟨(lintegral_ofReal_abs_sub_le hfd_meas hg_meas hg_nn _).trans
        (add_le_add le_rfl (lintegral_mono_set hm_sub)),
      (lintegral_ofReal_abs_sub_le hg_meas hfd_meas
        (fun x => fDensity_nonneg (hmem (φ j)) x) _).trans
        (add_le_add le_rfl ?_)⟩
    exact (lintegral_mono_set hm_sub).trans_eq
      (lintegral_congr fun x => by simp only [Real.eNorm_eq_ofReal_abs, abs_sub_comm])
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    have h1 : ∀ j, ρ univ ≤ 1 + ε j := fun j => by
      have : IsProbabilityMeasure (nuMeasure (α' (φ j))) :=
        isProbabilityMeasure_nuMeasure (hmem (φ j))
      simpa [measure_univ] using (happrox .univ j).2
    have h2 : ∀ j, 1 ≤ ρ univ + ε j := fun j => by
      have : IsProbabilityMeasure (nuMeasure (α' (φ j))) :=
        isProbabilityMeasure_nuMeasure (hmem (φ j))
      simpa [measure_univ] using (happrox .univ j).1
    exact le_antisymm
      (ge_of_tendsto (by simpa using hε_tend.const_add (1 : ℝ≥0∞)) (Eventually.of_forall h1))
      (ge_of_tendsto (by simpa using hε_tend.const_add (ρ univ)) (Eventually.of_forall h2))⟩
  have hac_ρ : ρ ≪ volume.restrict (Icc (-1 : ℝ) 1) := withDensity_absolutelyContinuous _ _
  have hmp_ρ : MeasurePreserving (S α₀) ρ ρ := by
    refine ⟨measurable_S α₀, Measure.ext_of_Ico_finite _ _ ?_ fun a b _ => ?_⟩
    · simp [Measure.map_apply (measurable_S α₀) .univ, measure_univ]
    · rw [Measure.map_apply (measurable_S α₀) measurableSet_Ico]
      have hα_tend : Tendsto (fun j => ENNReal.ofReal (8 * β * |α' (φ j) - α₀|)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal <| by
          simpa [Function.comp_def, sub_self, abs_zero, mul_zero] using
            ((htend.comp hφ.tendsto_atTop).sub_const α₀).abs.const_mul (8 * β)
      have hmS0 : MeasurableSet ((S α₀) ⁻¹' Ico a b) := measurableSet_Ico.preimage (measurable_S α₀)
      have h_le1 (j : ℕ) : ρ ((S α₀) ⁻¹' Ico a b) ≤
          ρ (Ico a b) + (ENNReal.ofReal (8 * β * |α' (φ j) - α₀|) + (ε j + ε j)) := by
        have hmpj := measurePreserving_S_nuMeasure (hmem (φ j))
        calc ρ ((S α₀) ⁻¹' Ico a b)
            ≤ nuMeasure (α' (φ j)) ((S α₀) ⁻¹' Ico a b) + ε j := (happrox hmS0 j).2
          _ ≤ (nuMeasure (α' (φ j)) ((S (α' (φ j))) ⁻¹' Ico a b) +
                ENNReal.ofReal (8 * β * |α' (φ j) - α₀|)) + ε j := by
              refine add_le_add ?_ le_rfl
              rw [abs_sub_comm (α' (φ j)) α₀]
              exact nuMeasure_preimage_S_Ico_le_add (hmem (φ j)) α₀ (α' (φ j)) a b
          _ = nuMeasure (α' (φ j)) (Ico a b) +
                ENNReal.ofReal (8 * β * |α' (φ j) - α₀|) + ε j := by
              rw [hmpj.measure_preimage measurableSet_Ico.nullMeasurableSet]
          _ ≤ (ρ (Ico a b) + ε j) + ENNReal.ofReal (8 * β * |α' (φ j) - α₀|) + ε j :=
              add_le_add (add_le_add (happrox measurableSet_Ico j).1 le_rfl) le_rfl
          _ = _ := by ring
      have h_le2 (j : ℕ) : ρ (Ico a b) ≤
          ρ ((S α₀) ⁻¹' Ico a b) + (ENNReal.ofReal (8 * β * |α' (φ j) - α₀|) + (ε j + ε j)) := by
        have hmpj := measurePreserving_S_nuMeasure (hmem (φ j))
        calc ρ (Ico a b)
            ≤ nuMeasure (α' (φ j)) (Ico a b) + ε j := (happrox measurableSet_Ico j).2
          _ = nuMeasure (α' (φ j)) ((S (α' (φ j))) ⁻¹' Ico a b) + ε j := by
              rw [hmpj.measure_preimage measurableSet_Ico.nullMeasurableSet]
          _ ≤ (nuMeasure (α' (φ j)) ((S α₀) ⁻¹' Ico a b) +
                ENNReal.ofReal (8 * β * |α' (φ j) - α₀|)) + ε j :=
              add_le_add (nuMeasure_preimage_S_Ico_le_add (hmem (φ j)) (α' (φ j)) α₀ a b) le_rfl
          _ ≤ (ρ ((S α₀) ⁻¹' Ico a b) + ε j) + ENNReal.ofReal (8 * β * |α' (φ j) - α₀|) + ε j :=
              add_le_add (add_le_add (happrox hmS0 j).1 le_rfl) le_rfl
          _ = _ := by ring
      have h0 : Tendsto (fun j => ENNReal.ofReal (8 * β * |α' (φ j) - α₀|) + (ε j + ε j))
          atTop (𝓝 0) := by
        simpa using hα_tend.add (hε_tend.add hε_tend)
      exact le_antisymm
        (ge_of_tendsto (by simpa using h0.const_add (ρ (Ico a b))) (Eventually.of_forall h_le1))
        (ge_of_tendsto (by simpa using h0.const_add (ρ ((S α₀) ⁻¹' Ico a b)))
          (Eventually.of_forall h_le2))
  have hρ_eq : ρ = nuMeasure α₀ := by
    by_cases h1 : α₀ = 1
    · subst h1
      have hneg_ρ {A : Set ℝ} (hA : MeasurableSet A) : ρ (Neg.neg ⁻¹' A) = ρ A := by
        have h1 (j : ℕ) : ρ (Neg.neg ⁻¹' A) ≤ ρ A + (ε j + ε j) := by
          calc ρ (Neg.neg ⁻¹' A)
              ≤ nuMeasure (α' (φ j)) (Neg.neg ⁻¹' A) + ε j :=
                (happrox (hA.preimage measurable_neg) j).2
            _ = nuMeasure (α' (φ j)) A + ε j := by rw [nuMeasure_preimage_neg (α' (φ j)) hA]
            _ ≤ (ρ A + ε j) + ε j := add_le_add (happrox hA j).1 le_rfl
            _ = _ := add_assoc _ _ _
        have h2 (j : ℕ) : ρ A ≤ ρ (Neg.neg ⁻¹' A) + (ε j + ε j) := by
          calc ρ A ≤ nuMeasure (α' (φ j)) A + ε j := (happrox hA j).2
            _ = nuMeasure (α' (φ j)) (Neg.neg ⁻¹' A) + ε j := by
                rw [nuMeasure_preimage_neg (α' (φ j)) hA]
            _ ≤ (ρ (Neg.neg ⁻¹' A) + ε j) + ε j :=
                add_le_add (happrox (hA.preimage measurable_neg) j).1 le_rfl
            _ = _ := add_assoc _ _ _
        have h0 : Tendsto (fun j => ε j + ε j) atTop (𝓝 0) := by simpa using hε_tend.add hε_tend
        exact le_antisymm
          (ge_of_tendsto (by simpa using h0.const_add (ρ A)) (Eventually.of_forall h1))
          (ge_of_tendsto (by simpa using h0.const_add (ρ (Neg.neg ⁻¹' A)))
            (Eventually.of_forall h2))
      have hac_vol : ρ ≪ volume := hac_ρ.trans Measure.restrict_le_self.absolutelyContinuous
      have hρ_union : ρ (Ioo (-1 : ℝ) 0) + ρ (Ioo (0 : ℝ) 1) = 1 := by
        have hae : (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[ρ] Icc (-1 : ℝ) 1 :=
          ae_eq_set.mpr ⟨hac_vol (ae_eq_set.mp Ioo_union_Ioo_ae_eq_Icc).1,
            hac_vol (ae_eq_set.mp Ioo_union_Ioo_ae_eq_Icc).2⟩
        have hcompl0 : ρ (Icc (-1 : ℝ) 1)ᶜ = 0 := hac_ρ (by
          rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty])
        have hIcc1 : ρ (Icc (-1 : ℝ) 1) = 1 := by
          rw [← measure_univ (μ := ρ), ← measure_add_measure_compl measurableSet_Icc,
            hcompl0, add_zero]
        rw [← measure_union (disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1])
          measurableSet_Ioo, measure_congr hae, hIcc1]
      have hρ_sym : ρ (Ioo (-1 : ℝ) 0) = ρ (Ioo (0 : ℝ) 1) := by
        have hpre : Neg.neg ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
          ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;>
            linarith
        rw [← hpre, hneg_ρ measurableSet_Ioo]
      have hρ_half : (2 : ℝ≥0∞) * ρ (Ioo (0 : ℝ) 1) = 1 := by
        rw [two_mul]; nth_rw 1 [← hρ_sym]; exact hρ_union
      let σ : Measure ℝ := (2 : ℝ≥0∞) • ρ.restrict (Ioo (0 : ℝ) 1)
      have hσ_prob : IsProbabilityMeasure σ := ⟨by
        simp only [σ, smul_apply, smul_eq_mul, Measure.restrict_apply .univ, univ_inter, hρ_half]⟩
      have hac_σ : σ ≪ Dynamics.parryMeasure β := Measure.AbsolutelyContinuous.mk fun E hE h0 => by
        rw [Dynamics.parryMeasure_def, withDensity_apply _ hE, Measure.restrict_restrict hE] at h0
        have hle : ENNReal.ofReal ((β - 1) / β) * volume (E ∩ Ico 0 1) ≤ 0 := h0 ▸
          setLIntegral_const _ _ ▸ setLIntegral_mono' (hE.inter measurableSet_Ico) fun x hx =>
            ENNReal.ofReal_le_ofReal (Dynamics.le_parryDensity_of_mem_Ico one_lt_β hx.2)
        have hvol0 : volume (E ∩ Ico (0 : ℝ) 1) = 0 :=
          (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left
            (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr one_lt_β) β_pos)).ne'
        have hvol_oo : volume.restrict (Icc (-1 : ℝ) 1) (E ∩ Ioo (0 : ℝ) 1) = 0 := by
          rw [Measure.restrict_apply (hE.inter measurableSet_Ioo)]
          exact measure_mono_null (inter_subset_left.trans
            (inter_subset_inter_right E Ioo_subset_Ico_self)) hvol0
        simp [σ, Measure.restrict_apply hE, hac_ρ hvol_oo]
      have hmp_σ : MeasurePreserving B σ σ := by
        refine ⟨measurable_B, Measure.ext fun A hA => ?_⟩
        rw [Measure.map_apply measurable_B hA]
        simp only [σ, smul_apply, smul_eq_mul, Measure.restrict_apply (hA.preimage measurable_B),
          Measure.restrict_apply hA]
        congr 1
        have hae_set : (S 1) ⁻¹' (A ∩ Ioo (0 : ℝ) 1) =ᵐ[ρ] B ⁻¹' A ∩ Ioo (0 : ℝ) 1 := by
          have hae1 : (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[ρ] univ := by
            have h1 : (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[ρ] Icc (-1 : ℝ) 1 :=
              ae_eq_set.mpr ⟨hac_vol (ae_eq_set.mp Ioo_union_Ioo_ae_eq_Icc).1,
                hac_vol (ae_eq_set.mp Ioo_union_Ioo_ae_eq_Icc).2⟩
            have h2 : Icc (-1 : ℝ) 1 =ᵐ[ρ] univ := ae_eq_set.mpr
              ⟨by simp, hac_ρ (by
                rw [Measure.restrict_apply (MeasurableSet.univ.diff measurableSet_Icc),
                  show (univ \ Icc (-1 : ℝ) 1) ∩ Icc (-1 : ℝ) 1 = ∅ by ext; simp, measure_empty])⟩
            exact h1.trans h2
          have hdisj_neg : Disjoint ((S 1) ⁻¹' (A ∩ Ioo (0 : ℝ) 1)) (Ioo (-1 : ℝ) 0) :=
            disjoint_left.mpr fun x hxS hxneg => by
              rcases lt_or_ge x (-(1 / β)) with hlt | hge
              · have hS : S 1 x = β * x + 1 := S_of_mem_J_neg ⟨hxneg.1.le, hlt⟩
                have hneg : S 1 x < 0 := by
                  rw [hS]
                  have := mul_lt_mul_of_pos_left hlt β_pos
                  rw [mul_neg, mul_one_div_cancel β_ne_zero] at this
                  linarith
                linarith [hxS.2.1]
              · have hS : S 1 x = β * x := S_of_mem_J_zero ⟨hge, hxneg.2.le.trans inv_β_pos.le⟩
                have hneg : S 1 x < 0 := by rw [hS]; exact mul_neg_of_pos_of_neg β_pos hxneg.2
                linarith [hxS.2.1]
          have hpt : ∀ x ∈ Ioo (0 : ℝ) 1 \ ({1 / β} : Set ℝ),
              x ∈ (S 1) ⁻¹' (A ∩ Ioo (0 : ℝ) 1) ↔ x ∈ B ⁻¹' A ∩ Ioo (0 : ℝ) 1 := by
            rintro x ⟨hxIoo, hxne⟩
            have hB_mem : B x ∈ Ioo (0 : ℝ) 1 := by
              refine ⟨?_, (B_mem_Ico x).2⟩
              rw [B_eq_of_mem_Icc ⟨hxIoo.1.le, hxIoo.2.le⟩]
              rcases lt_or_gt_of_ne (by simpa using hxne : x ≠ 1 / β) with hlt | hgt
              · rw [digitB_def, ite_eq_left hlt]; exact sub_pos.mpr (by
                  simpa using mul_pos β_pos hxIoo.1)
              · rw [digitB_def, ite_eq_right (not_lt.mpr hgt.le)]; simp only [Int.cast_one]
                have := mul_lt_mul_of_pos_left hgt β_pos
                rw [mul_one_div_cancel β_ne_zero] at this
                linarith
            have hSB_eq : S 1 x = B x := by
              rw [B_eq_of_mem_Icc ⟨hxIoo.1.le, hxIoo.2.le⟩]
              rcases lt_or_gt_of_ne (by simpa using hxne : x ≠ 1 / β) with hlt | hgt
              · rw [S_of_mem_J_zero ⟨by linarith [hxIoo.1, inv_β_pos], hlt.le⟩, digitB_def,
                  ite_eq_left hlt]; norm_num
              · rw [S_of_mem_J_pos ⟨hgt, hxIoo.2.le⟩, digitB_def, ite_eq_right (not_lt.mpr hgt.le)]
                norm_num
            simp only [mem_preimage, mem_inter_iff, hSB_eq]
            exact ⟨fun ⟨hA', _⟩ => ⟨hA', hxIoo⟩, fun ⟨hA', _⟩ => ⟨hA', hB_mem⟩⟩
          have hnull_pt : ρ ({1 / β} : Set ℝ) = 0 := hac_vol (measure_singleton _)
          refine ae_eq_set.mpr ⟨?_, ?_⟩
          · refine measure_mono_null
              (t := (univ \ (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1)) ∪ ({1 / β} : Set ℝ))
              (fun x ⟨hxS, hxnot⟩ => ?_) (measure_union_null (ae_eq_set.mp hae1).2 hnull_pt)
            by_cases hxU : x ∈ Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1
            · rcases hxU with hneg | hpos
              · exact absurd hneg (disjoint_left.mp hdisj_neg hxS)
              · by_contra hnot; simp only [mem_union, not_or] at hnot
                exact hxnot ((hpt x ⟨hpos, hnot.2⟩).mp hxS)
            · exact Or.inl ⟨trivial, hxU⟩
          · refine measure_mono_null (t := ({1 / β} : Set ℝ)) (fun x ⟨⟨hxB, hxIoo⟩, hxnot⟩ => ?_)
              hnull_pt
            by_contra hnot; exact hxnot ((hpt x ⟨hxIoo, hnot⟩).mpr ⟨hxB, hxIoo⟩)
        rw [← hmp_ρ.measure_preimage (hA.inter measurableSet_Ioo).nullMeasurableSet,
          measure_congr hae_set]
      have hσ_eq : σ = Dynamics.parryMeasure β := by
        have : IsProbabilityMeasure (Dynamics.parryMeasure β) :=
          Dynamics.isProbabilityMeasure_parryMeasure one_lt_β
        ext A hA
        have hfreq : ∀ᵐ x ∂σ, Tendsto (fun n => birkhoffAverage ℝ B (A.indicator 1) n x)
            atTop (𝓝 ((Dynamics.parryMeasure β).real A)) :=
          hac_σ (ergodic_B_parryMeasure.ae_tendsto_birkhoffAverage_indicator_prob hA)
        have hint_const (n : ℕ) (hn : 0 < n) :
            ∫ x, birkhoffAverage ℝ B (A.indicator (1 : ℝ → ℝ)) n x ∂σ = σ.real A := by
          have hterm (k : ℕ) : ∫ x, A.indicator (1 : ℝ → ℝ) (B^[k] x) ∂σ = σ.real A := by
            have hind : (fun x => A.indicator (1 : ℝ → ℝ) (B^[k] x)) = (B^[k] ⁻¹' A).indicator 1 :=
              funext fun x => by by_cases h : B^[k] x ∈ A <;> simp [h]
            simp [hind, integral_indicator (hA.preimage (measurable_B.iterate k)), Measure.real_def,
              (hmp_σ.iterate k).measure_preimage hA.nullMeasurableSet]
          have hint_k (k : ℕ) : Integrable (fun x => A.indicator (1 : ℝ → ℝ) (B^[k] x)) σ :=
            (hmp_σ.iterate k).integrable_comp_of_integrable
              ((integrable_const (1 : ℝ)).indicator hA)
          have hsum_int : ∀ m : ℕ,
              Integrable (fun x => ∑ k ∈ Finset.range m, A.indicator (1 : ℝ → ℝ) (B^[k] x)) σ ∧
              ∫ x, (∑ k ∈ Finset.range m, A.indicator (1 : ℝ → ℝ) (B^[k] x)) ∂σ =
                (m : ℝ) * σ.real A := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
              simp_rw [Finset.sum_range_succ]
              exact ⟨ih.1.add (hint_k m),
                by rw [integral_add ih.1 (hint_k m), ih.2, hterm m]; push_cast; ring⟩
          simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, integral_const_mul, (hsum_int n).2]
          rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
        have hdom : Tendsto (fun n => ∫ x, birkhoffAverage ℝ B (A.indicator (1 : ℝ → ℝ)) n x ∂σ)
            atTop (𝓝 (∫ _, (Dynamics.parryMeasure β).real A ∂σ)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun n => ((Finset.measurable_sum (Finset.range n) fun k _ =>
              ((measurable_const (a := (1 : ℝ))).indicator hA).comp
                (measurable_B.iterate k)).const_smul (n : ℝ)⁻¹).aestronglyMeasurable)
            (integrable_const 1) (fun n => Eventually.of_forall fun x => ?_) hfreq
          simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
            Nat.abs_cast]
          by_cases hn : n = 0
          · subst hn; simp
          · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, A.indicator (1 : ℝ → ℝ) (B^[k] x)|
                ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |A.indicator (1 : ℝ → ℝ) (B^[k] x)| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
              _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (1 : ℝ) := mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun k _ => by by_cases h : B^[k] x ∈ A <;> simp [h])
                  (by positivity)
              _ = 1 := by simp [hn'.ne']
        have hreal : σ.real A = (Dynamics.parryMeasure β).real A := by
          have hconst : Tendsto (fun n => ∫ x, birkhoffAverage ℝ B (A.indicator (1 : ℝ → ℝ)) n x ∂σ)
              atTop (𝓝 (σ.real A)) :=
            tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn => (hint_const n hn).symm⟩)
          rw [integral_const, probReal_univ, one_smul] at hdom
          exact tendsto_nhds_unique hconst hdom
        rw [Measure.real_def, Measure.real_def] at hreal
        exact (ENNReal.toReal_eq_toReal_iff'
          (measure_ne_top σ A) (measure_ne_top (Dynamics.parryMeasure β) A)).mp hreal
      have hpos_part : ρ.restrict (Ioo (0 : ℝ) 1) = (1 / 2 : ℝ≥0∞) • Dynamics.parryMeasure β := by
        ext A hA
        have h := congrArg (fun ν : Measure ℝ => (1 / 2 : ℝ≥0∞) * ν A) hσ_eq
        simp only [σ, smul_apply, smul_eq_mul, ← mul_assoc] at h
        have hhalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
          rw [one_div, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
        rwa [hhalf, one_mul] at h
      have hneg_part :
          ρ.restrict (Ioo (-1 : ℝ) 0) = (1 / 2 : ℝ≥0∞) • (Dynamics.parryMeasure β).map Neg.neg := by
        ext A hA
        rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul, Measure.map_apply measurable_neg hA,
          ← hneg_ρ (hA.inter measurableSet_Ioo), preimage_inter,
          show Neg.neg ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 by
            ext x; simp only [mem_preimage, mem_Ioo]
            exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩,
              fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩]
        simpa only [Measure.restrict_apply (hA.preimage measurable_neg), smul_apply,
          smul_eq_mul] using
          congrArg (fun ν : Measure ℝ => ν (Neg.neg ⁻¹' A)) hpos_part
      rw [nuMeasure_one_eq_parry_add_neg]
      ext A hA
      rw [add_apply, ← hpos_part, ← hneg_part, Measure.restrict_apply hA, Measure.restrict_apply hA,
        ← measure_union (Disjoint.mono inter_subset_right inter_subset_right
          (disjoint_left.mpr fun _ h1 h2 => by linarith [h1.1, h2.2]))
          (hA.inter measurableSet_Ioo), ← inter_union_distrib_left, union_comm]
      have hcompl0 : ρ (Icc (-1 : ℝ) 1)ᶜ = 0 := hac_ρ (by
        rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty])
      refine measure_congr (ae_eq_set.mpr ⟨?_, by rw [sdiff_eq_empty.mpr inter_subset_left,
        measure_empty]⟩)
      refine measure_mono_null
        (t := (Icc (-1 : ℝ) 1)ᶜ ∪ (Icc (-1 : ℝ) 1 \ (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1)))
        (fun x ⟨hxA, hxnot⟩ => ?_)
        (measure_union_null hcompl0 (hac_vol (ae_eq_set.mp Ioo_union_Ioo_ae_eq_Icc).2))
      by_cases hxC : x ∈ Icc (-1 : ℝ) 1
      · exact Or.inr ⟨hxC, fun hxU => hxnot ⟨hxA, hxU⟩⟩
      · exact Or.inl hxC
    · exact unique_acipm_S ⟨lt_of_le_of_ne hα₀.1 (Ne.symm h1), hα₀.2⟩ hmp_ρ hac_ρ
  refine ⟨φ, hφ, ?_⟩
  rw [← hρ_eq]
  have h1 : ∀ j, nuMeasure (α' (φ j)) J_zero ≤ ρ J_zero + ε j := fun j =>
    (happrox measurableSet_J_zero j).1
  have h2 : ∀ j, ρ J_zero ≤ nuMeasure (α' (φ j)) J_zero + ε j := fun j =>
    (happrox measurableSet_J_zero j).2
  have hreal : Tendsto (fun j => (nuMeasure (α' (φ j)) J_zero).toReal) atTop
      (𝓝 (ρ J_zero).toReal) := by
    have hε_real : Tendsto (fun j => (ε j).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hε_tend
    have hev : ∀ᶠ j in atTop,
        |(nuMeasure (α' (φ j)) J_zero).toReal - (ρ J_zero).toReal| ≤ (ε j).toReal := by
      filter_upwards [hε_tend (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))] with j hεtop
      have hj_top : nuMeasure (α' (φ j)) J_zero ≠ ⊤ := by
        have := isProbabilityMeasure_nuMeasure (hmem (φ j))
        exact measure_ne_top _ _
      have hρ_top : ρ J_zero ≠ ⊤ := measure_ne_top _ _
      have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hρ_top, hεtop.ne⟩) (h1 j)
      have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hj_top, hεtop.ne⟩) (h2 j)
      rw [ENNReal.toReal_add hρ_top hεtop.ne] at h1r
      rw [ENNReal.toReal_add hj_top hεtop.ne] at h2r
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa [Real.norm_eq_abs] using hev) hε_real
  have hof := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_toReal (measure_ne_top ρ J_zero)] at hof
  refine hof.congr' (Eventually.of_forall fun j => ?_)
  have := isProbabilityMeasure_nuMeasure (hmem (φ j))
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-! ### Proposition 3.2: Continuity of `freqS` and `freqT` -/

/-- Proposition 3.2 (`freq_funcs_continuous`): `f_S` and `f_T` are continuous on `[1, β]`. -/
theorem freq_funcs_continuous :
    ContinuousOn freqS (Icc (1 : ℝ) β) ∧ ContinuousOn freqT (Icc (1 : ℝ) β) := by
  have hS : ContinuousOn freqS (Icc (1 : ℝ) β) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro αs α₀ htend
    change Tendsto (fun n => freqS (αs n : ℝ)) atTop (𝓝 (freqS (α₀ : ℝ)))
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hex⟩ := hnot
    choose next hnext_ge hnext_far using hex
    let ψ : ℕ → ℕ := Nat.rec (next 0) fun _ k => next (k + 1)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
      lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (hnext_ge (ψ k + 1))
    have hψ_far (k : ℕ) : ε ≤ dist (freqS (αs (ψ k) : ℝ)) (freqS (α₀ : ℝ)) := by
      cases k with
      | zero => exact hnext_far 0
      | succ k => exact hnext_far (ψ k + 1)
    have htend_sub : Tendsto (fun k => (αs (ψ k) : ℝ)) atTop (𝓝 (α₀ : ℝ)) :=
      (continuous_subtype_val.continuousAt.tendsto.comp htend).comp hψ_mono.tendsto_atTop
    obtain ⟨φ, hφ, hnu_tend⟩ := exists_subseq_nuMeasure_tendsto
      (fun k => (αs (ψ k)).2) α₀.2 htend_sub
    have hfreq_tend : Tendsto (fun j => freqS (αs (ψ (φ j)) : ℝ)) atTop (𝓝 (freqS (α₀ : ℝ))) := by
      have : IsProbabilityMeasure (nuMeasure (α₀ : ℝ)) := isProbabilityMeasure_nuMeasure α₀.2
      simp only [freqS_def, Measure.real_def]
      exact (ENNReal.tendsto_toReal (measure_ne_top (nuMeasure (α₀ : ℝ)) J_zero)).comp hnu_tend
    rw [Metric.tendsto_atTop] at hfreq_tend
    obtain ⟨N, hN⟩ := hfreq_tend ε hε
    exact (hN N le_rfl).not_ge (hψ_far (φ N))
  have hT : ContinuousOn freqT (Icc (1 : ℝ) β) := by
    have heq : EqOn freqT (fun α => 2 - 1 / freqS α) (Icc (1 : ℝ) β) := fun α hα => freqT_eq hα
    refine ContinuousOn.congr (continuousOn_const.sub (continuousOn_const.div hS ?_)) heq
    exact fun α hα => (freqS_pos hα).ne'
  exact ⟨hS, hT⟩

end Papers.arxiv_2301_08623
