module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira W. Herbst, Jesper Møller, Anne Marie Svane,
"The asymptotic distribution of the remainder in a certain base-β expansion",
arXiv:2312.09652, https://arxiv.org/abs/2312.09652.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_09652.RemainderCdf

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Total Variation Identity and $L^1$ Contraction for the Remainder Operator

Formalization of the first two analytical ingredients in Section 3.1 (`\label{s:main}`,
lines 264–301) of Herbst, Møller, and Svane (2023):

- **Total variation identity (`main.tex:266`)**: `tvDistUnit_pdfMeasure_eq_half_l1NormUnit`,
  proving $d_{\mathrm{TV}}(P_f, P_g) = \frac{1}{2} \|f - g\|_1$ for unit probability density
  functions $f, g \in D([0, 1])$.
- **$L^1$ contraction (`\eqref{e:fn-gn}`, `\eqref{e:fn-gn2}`, `\eqref{fn-gn}`)**:
  `l1NormUnit_remainderPdf_sub_le`, proving $\|f_n - g_n\|_1 \le \|f - g\|_1$ for all $n \ge 1$.

## Source correspondence (`main.tex`)

- `main.tex:266`: `tvDistUnit_pdfMeasure_eq_half_l1NormUnit`.
- `\eqref{e:fn-gn}`, `\eqref{e:fn-gn2}`, `\eqref{fn-gn}`: `l1NormUnit_remainderPdf_sub_le`.

## Formalization Notes

None in Section 3.1 (`main.tex:257-346`).
-/

public section

namespace Papers.arxiv_2312_09652

open MeasureTheory Set
open scoped BigOperators

section Helpers

private lemma goldenRatio_inv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos

private lemma goldenRatio_inv_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private noncomputable def blockLen {n : ℕ} (hn : 1 ≤ n) (J : Fin n → ℕ) : ℝ :=
  let jn : ℝ := (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)
  jn * Real.goldenRatio⁻¹ ^ (n + 1) + (1 - jn) * Real.goldenRatio⁻¹ ^ n

private lemma blockInterval_eq_Ico_add_blockLen {n : ℕ} (hn : 1 ≤ n) (J : Fin n → ℕ) :
    blockInterval n J = Ico (blockEndpoint n J) (blockEndpoint n J + blockLen hn J) := by
  rw [blockInterval_def, dite_eq_left (Nat.zero_lt_of_lt hn), blockLen]
  ring_nf

private lemma blockInterval_eq_Ico_last_zero {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (hlast : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0) :
    blockInterval n J = Ico (blockEndpoint n J) (blockEndpoint n J + Real.goldenRatio⁻¹ ^ n) := by
  rw [blockInterval_eq_Ico_add_blockLen hn, blockLen]
  simp [hlast]

private lemma blockInterval_eq_Ico_last_one {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (hlast : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1) :
    blockInterval n J =
      Ico (blockEndpoint n J) (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)) := by
  rw [blockInterval_eq_Ico_add_blockLen hn, blockLen]
  simp [hlast]

private lemma blockLen_ge {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n) :
    Real.goldenRatio⁻¹ ^ (n + 1) ≤ blockLen hn J := by
  rw [blockLen]
  rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ with h0 | h1
  · simp only [h0, Nat.cast_zero, zero_mul, sub_zero, one_mul, zero_add]
    exact pow_le_pow_of_le_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le (Nat.le_succ n)
  · simp [h1]

private lemma inv_mul_pow_le_blockLen {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (hJ : J ∈ omegaFinset n) :
    Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ ^ n ≤ blockLen hn J := by
  rw [← pow_succ']
  exact blockLen_ge hn hJ

private lemma integrableOn_biUnion_finset {ι : Type*} (s : Finset ι) {T : ι → Set ℝ}
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn f (T i) volume) :
    IntegrableOn f (⋃ i ∈ s, T i) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_biUnion_finset {ι : Type*} (s : Finset ι) {T : ι → Set ℝ}
    (hT : ∀ i ∈ s, MeasurableSet (T i))
    (hdisj : (s : Set ι).PairwiseDisjoint T)
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn f (T i) volume) :
    (∫ x in ⋃ i ∈ s, T i, f x) = ∑ i ∈ s, ∫ x in T i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (T a) (⋃ i ∈ s, T i) :=
      disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
          (fun h ↦ ha (h ▸ hi))
    have hmeas_rest : MeasurableSet (⋃ i ∈ s, T i) :=
      s.measurableSet_biUnion fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
    rw [setIntegral_union hdisj_a hmeas_rest (hf a (Finset.mem_insert_self a s))
      (integrableOn_biUnion_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma integrableOn_shifted_scale {f : ℝ → ℝ} (hf : IntegrableOn f (Ico 0 1) volume)
    {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b * Real.goldenRatio⁻¹ ^ n ≤ blockLen hn J) :
    IntegrableOn
      (fun x ↦ Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n))
      (Ico a b) volume := by
  set r : ℝ := Real.goldenRatio⁻¹
  have hrn_pos : 0 < r ^ n := pow_pos goldenRatio_inv_pos n
  have hsub : Ico (blockEndpoint n J + a * r ^ n) (blockEndpoint n J + b * r ^ n) ⊆ Ico 0 1 := by
    refine Subset.trans ?_ (blockInterval_subset_Ico hJ)
    rw [blockInterval_eq_Ico_add_blockLen hn]
    exact Ico_subset_Ico
      (le_add_of_nonneg_right (mul_nonneg ha0 hrn_pos.le))
      (add_le_add_right hb1 _)
  have hf_sub : IntegrableOn f
      (Ico (blockEndpoint n J + a * r ^ n) (blockEndpoint n J + b * r ^ n)) volume :=
    hf.mono_set hsub
  have hf_shift : IntegrableOn (fun y ↦ f (blockEndpoint n J + y))
      (Ico (a * r ^ n) (b * r ^ n)) volume := by
    have hmp := MeasureTheory.measurePreserving_add_left volume (blockEndpoint n J)
    have hcomp : IntegrableOn (fun y ↦ f (blockEndpoint n J + y))
        ((fun y ↦ blockEndpoint n J + y) ⁻¹'
          Ico (blockEndpoint n J + a * r ^ n) (blockEndpoint n J + b * r ^ n)) volume :=
      (hmp.integrableOn_comp_preimage
        (Homeomorph.measurableEmbedding (Homeomorph.addLeft (blockEndpoint n J)))).mpr hf_sub
    simpa [preimage_add_const_Ico, add_sub_cancel_left] using hcomp
  have hf_scale : IntegrableOn (fun x ↦ f (blockEndpoint n J + x * r ^ n)) (Ico a b) volume := by
    rw [← integrable_indicator_iff measurableSet_Ico] at hf_shift ⊢
    have hcomp := MeasureTheory.Integrable.comp_mul_right' hf_shift hrn_pos.ne'
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmem : x * r ^ n ∈ Ico (a * r ^ n) (b * r ^ n) ↔ x ∈ Ico a b := by
      simp only [mem_Ico]
      exact ⟨fun h ↦ ⟨le_of_mul_le_mul_right h.1 hrn_pos, lt_of_mul_lt_mul_right h.2 hrn_pos.le⟩,
        fun h ↦ ⟨mul_le_mul_of_nonneg_right h.1 hrn_pos.le, mul_lt_mul_of_pos_right h.2 hrn_pos⟩⟩
    by_cases hx : x ∈ Ico a b
    · have hx' := hmem.mpr hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · have hx' : x * r ^ n ∉ Ico (a * r ^ n) (b * r ^ n) := fun h ↦ hx (hmem.mp h)
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  exact hf_scale.const_mul (r ^ n)

private lemma setIntegral_shifted_scale {f : ℝ → ℝ}
    {n : ℕ} (J : Fin n → ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Ico a b, Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)) =
      ∫ u in Ico (blockEndpoint n J + a * Real.goldenRatio⁻¹ ^ n)
        (blockEndpoint n J + b * Real.goldenRatio⁻¹ ^ n), f u := by
  set r : ℝ := Real.goldenRatio⁻¹
  have hrn_pos : 0 < r ^ n := pow_pos goldenRatio_inv_pos n
  rw [integral_const_mul, setIntegral_congr_set Ico_ae_eq_Ioc, setIntegral_congr_set Ico_ae_eq_Ioc]
  simp_rw [mul_comm _ (r ^ n)]
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le
    (by linarith [mul_le_mul_of_nonneg_right hab hrn_pos.le])]
  simpa only [smul_eq_mul] using
    intervalIntegral.smul_integral_comp_add_mul (r ^ n) (blockEndpoint n J)
      (f := f) (a := a) (b := b)

private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    (∫ x in S, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrableOn_abs_sub_of {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IntegrableOn f S volume) (hg : IntegrableOn g S volume) :
    IntegrableOn (fun x ↦ |f x - g x|) S volume := by
  have hi : IntegrableOn (fun x ↦ |(f - g) x|) S volume := (hf.sub hg).norm
  simpa only [Pi.sub_apply] using hi

end Helpers

section TotalVariationIdentity

private lemma pdfMeasure_real_eq_setIntegral {f : ℝ → ℝ} (hf : IsUnitPdf f)
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Ico 0 1) :
    (pdfMeasure f).real A = ∫ x in A, f x := by
  rw [measureReal_def, pdfMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA,
    inter_eq_left.mpr hAI,
    ← ofReal_integral_eq_lintegral_ofReal (hf.2.1.mono_set hAI)
      ((ae_restrict_mem hA).mono fun x hx ↦ hf.1 x (hAI hx)),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x hx ↦ hf.1 x (hAI hx))]

/-- Scheffé's identity (`main.tex:266`, citing Tsybakov Lemma 2.1): for any two unit probability
density functions $f, g \in D([0, 1])$,
$d_{\mathrm{TV}}(P_f, P_g) = \frac{1}{2} \|f - g\|_1$. -/
theorem tvDistUnit_pdfMeasure_eq_half_l1NormUnit {f g : ℝ → ℝ}
    (hf : IsUnitPdf f) (hg : IsUnitPdf g) :
    tvDistUnit (pdfMeasure f) (pdfMeasure g) = (1 / 2) * l1NormUnit (f - g) := by
  have hprob_f : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  have hprob_g : IsProbabilityMeasure (pdfMeasure g) := isProbabilityMeasure_pdfMeasure hg
  obtain ⟨f', hf'_meas, hf'_ae⟩ := hf.2.1.aemeasurable
  obtain ⟨g', hg'_meas, hg'_ae⟩ := hg.2.1.aemeasurable
  let P : Set ℝ := Ico 0 1 ∩ {x | g' x ≤ f' x}
  let N : Set ℝ := Ico 0 1 \ P
  have hP_meas : MeasurableSet P := measurableSet_Ico.inter (measurableSet_le hg'_meas hf'_meas)
  have hN_meas : MeasurableSet N := measurableSet_Ico.diff hP_meas
  have hP_sub : P ⊆ Ico 0 1 := inter_subset_left
  have hN_sub : N ⊆ Ico 0 1 := sdiff_subset
  have hPN_union : P ∪ N = Ico 0 1 := union_sdiff_cancel hP_sub
  have hPN_disj : Disjoint P N := disjoint_sdiff_self_right
  have hfg_int : IntegrableOn (fun x ↦ f x - g x) (Ico 0 1) volume := hf.2.1.sub hg.2.1
  have habs_int : IntegrableOn (fun x ↦ |f x - g x|) (Ico 0 1) volume :=
    integrableOn_abs_sub_of hf.2.1 hg.2.1
  have hP_ae : ∀ᵐ x ∂volume.restrict P, g x ≤ f x := by
    have hae_fg : ∀ᵐ x ∂volume.restrict P, f x = f' x ∧ g x = g' x :=
      (ae_restrict_of_ae_restrict_of_subset hP_sub hf'_ae).and
        (ae_restrict_of_ae_restrict_of_subset hP_sub hg'_ae)
    filter_upwards [ae_restrict_mem hP_meas, hae_fg] with x hx ⟨hfx, hgx⟩
    rw [hfx, hgx]
    exact hx.2
  have hN_ae : ∀ᵐ x ∂volume.restrict N, f x < g x := by
    have hae_fg : ∀ᵐ x ∂volume.restrict N, f x = f' x ∧ g x = g' x :=
      (ae_restrict_of_ae_restrict_of_subset hN_sub hf'_ae).and
        (ae_restrict_of_ae_restrict_of_subset hN_sub hg'_ae)
    filter_upwards [ae_restrict_mem hN_meas, hae_fg] with x hx ⟨hfx, hgx⟩
    rw [hfx, hgx]
    have hnot : ¬ g' x ≤ f' x := fun hle ↦ hx.2 ⟨hx.1, hle⟩
    exact lt_of_not_ge hnot
  have h_sum_zero : (∫ x in P, (f x - g x)) + (∫ x in N, (f x - g x)) = 0 := by
    rw [← setIntegral_union hPN_disj hN_meas (hfg_int.mono_set hP_sub) (hfg_int.mono_set hN_sub),
      hPN_union, integral_sub hf.2.1 hg.2.1, hf.2.2, hg.2.2, sub_self]
  have h_int_P : (∫ x in P, |f x - g x|) = ∫ x in P, (f x - g x) := by
    refine setIntegral_congr_ae hP_meas ?_
    rw [← ae_restrict_iff' hP_meas]
    filter_upwards [hP_ae] with x hx
    exact abs_of_nonneg (sub_nonneg.mpr hx)
  have h_int_N : (∫ x in N, |f x - g x|) = -(∫ x in N, (f x - g x)) := by
    rw [← integral_neg]
    refine setIntegral_congr_ae hN_meas ?_
    rw [← ae_restrict_iff' hN_meas]
    filter_upwards [hN_ae] with x hx
    rw [abs_of_neg (sub_neg.mpr hx), neg_sub]
  have h_l1_eq : l1NormUnit (f - g) = 2 * ∫ x in P, (f x - g x) := by
    rw [l1NormUnit_def, ← hPN_union]
    simp only [Pi.sub_apply]
    rw [setIntegral_union hPN_disj hN_meas (habs_int.mono_set hP_sub) (habs_int.mono_set hN_sub),
      h_int_P, h_int_N]
    linarith
  have h_half_eq : (1 / 2 : ℝ) * l1NormUnit (f - g) = ∫ x in P, (f x - g x) := by
    rw [h_l1_eq]; ring
  apply le_antisymm
  · rw [tvDistUnit_def]
    refine csSup_le ⟨|(pdfMeasure f).real (∅ : Set ℝ) - (pdfMeasure g).real ∅|,
        ⟨∅, ⟨MeasurableSet.empty, empty_subset _⟩, rfl⟩⟩ ?_
    rintro _ ⟨A, ⟨hA, hAI⟩, rfl⟩
    dsimp only
    rw [pdfMeasure_real_eq_setIntegral hf hA hAI, pdfMeasure_real_eq_setIntegral hg hA hAI,
      ← integral_sub (hf.2.1.mono_set hAI) (hg.2.1.mono_set hAI), h_half_eq]
    have hA_split : (A ∩ P) ∪ (A ∩ N) = A := by
      rw [← inter_union_distrib_left, hPN_union, inter_eq_left.mpr hAI]
    have hA_disj : Disjoint (A ∩ P) (A ∩ N) :=
      disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hPN_disj h1.2 h2.2
    rw [← hA_split, setIntegral_union hA_disj (hA.inter hN_meas)
      (hfg_int.mono_set (inter_subset_right.trans hP_sub))
      (hfg_int.mono_set (inter_subset_right.trans hN_sub)), abs_le]
    have hAP_nonneg : 0 ≤ ∫ x in A ∩ P, (f x - g x) :=
      integral_nonneg_of_ae
        ((ae_restrict_of_ae_restrict_of_subset (inter_subset_right (s := A) (t := P)) hP_ae).mono
          fun _ hx ↦ sub_nonneg.mpr hx)
    have hAN_nonpos : (∫ x in A ∩ N, (f x - g x)) ≤ 0 :=
      integral_nonpos_of_ae
        ((ae_restrict_of_ae_restrict_of_subset (inter_subset_right (s := A) (t := N)) hN_ae).mono
          fun _ hx ↦ (sub_neg.mpr hx).le)
    have hAP_le : (∫ x in A ∩ P, (f x - g x)) ≤ ∫ x in P, (f x - g x) := by
      have hP_split : (P ∩ A) ∪ (P \ A) = P := inter_union_sdiff P A
      have hP_disj : Disjoint (P ∩ A) (P \ A) := disjoint_inf_sdiff
      have hPA_eq : A ∩ P = P ∩ A := inter_comm A P
      have hPA_nonneg : 0 ≤ ∫ x in P \ A, (f x - g x) :=
        integral_nonneg_of_ae
          ((ae_restrict_of_ae_restrict_of_subset (sdiff_subset (s := P) (t := A)) hP_ae).mono
            fun _ hx ↦ sub_nonneg.mpr hx)
      calc (∫ x in A ∩ P, (f x - g x))
          = ∫ x in P ∩ A, (f x - g x) := by rw [hPA_eq]
        _ ≤ (∫ x in P ∩ A, (f x - g x)) + (∫ x in P \ A, (f x - g x)) :=
            le_add_of_nonneg_right hPA_nonneg
        _ = ∫ x in P, (f x - g x) := by
            rw [← setIntegral_union hP_disj (hP_meas.diff hA)
              (hfg_int.mono_set (inter_subset_left.trans hP_sub))
              (hfg_int.mono_set (sdiff_subset.trans hP_sub)), hP_split]
    have hAN_ge : -(∫ x in P, (f x - g x)) ≤ ∫ x in A ∩ N, (f x - g x) := by
      have hN_eq : -(∫ x in P, (f x - g x)) = ∫ x in N, (f x - g x) := by linarith
      have hN_split : (N ∩ A) ∪ (N \ A) = N := inter_union_sdiff N A
      have hN_disj : Disjoint (N ∩ A) (N \ A) := disjoint_inf_sdiff
      have hNA_eq : A ∩ N = N ∩ A := inter_comm A N
      have hNA_nonpos : (∫ x in N \ A, (f x - g x)) ≤ 0 :=
        integral_nonpos_of_ae
          ((ae_restrict_of_ae_restrict_of_subset (sdiff_subset (s := N) (t := A)) hN_ae).mono
            fun _ hx ↦ (sub_neg.mpr hx).le)
      calc -(∫ x in P, (f x - g x))
          = ∫ x in N, (f x - g x) := hN_eq
        _ = (∫ x in N ∩ A, (f x - g x)) + (∫ x in N \ A, (f x - g x)) := by
            rw [← setIntegral_union hN_disj (hN_meas.diff hA)
              (hfg_int.mono_set (inter_subset_left.trans hN_sub))
              (hfg_int.mono_set (sdiff_subset.trans hN_sub)), hN_split]
        _ ≤ ∫ x in A ∩ N, (f x - g x) := by rw [hNA_eq]; linarith
    constructor <;> linarith
  · rw [h_half_eq]
    calc ∫ x in P, (f x - g x)
        ≤ |∫ x in P, (f x - g x)| := le_abs_self _
      _ = |(pdfMeasure f).real P - (pdfMeasure g).real P| := by
          rw [pdfMeasure_real_eq_setIntegral hf hP_meas hP_sub,
            pdfMeasure_real_eq_setIntegral hg hP_meas hP_sub,
            integral_sub (hf.2.1.mono_set hP_sub) (hg.2.1.mono_set hP_sub)]
      _ ≤ tvDistUnit (pdfMeasure f) (pdfMeasure g) :=
          abs_measureReal_sub_le_tvDistUnit hP_meas hP_sub

end TotalVariationIdentity

section L1Contraction

/-- Equations `\eqref{e:fn-gn}`, `\eqref{e:fn-gn2}`, and `\eqref{fn-gn}` (`main.tex:289-301`):
for any integrable functions $f, g$ on $[0, 1)$ and $n \ge 1$, the remainder density operator
is non-expansive in $L^1([0, 1))$: $\|f_n - g_n\|_1 \le \|f - g\|_1$. -/
theorem l1NormUnit_remainderPdf_sub_le {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ico 0 1) volume) (hg : IntegrableOn g (Ico 0 1) volume)
    {n : ℕ} (hn : 1 ≤ n) :
    l1NormUnit (remainderPdf f n - remainderPdf g n) ≤ l1NormUnit (f - g) := by
  have hfn := integrableOn_remainderPdf hf hn
  have hgn := integrableOn_remainderPdf hg hn
  have habs_fn := integrableOn_abs_sub_of hfn hgn
  have habs_fg := integrableOn_abs_sub_of hf hg
  have hunion : Ico (0 : ℝ) Real.goldenRatio⁻¹ ∪ Ico Real.goldenRatio⁻¹ 1 = Ico 0 1 :=
    Ico_union_Ico_eq_Ico goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le
  have hdisj : Disjoint (Ico (0 : ℝ) Real.goldenRatio⁻¹) (Ico Real.goldenRatio⁻¹ 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  rw [l1NormUnit_def, ← hunion]
  simp only [Pi.sub_apply]
  rw [setIntegral_union hdisj measurableSet_Ico
      (habs_fn.mono_set (Ico_subset_Ico_right goldenRatio_inv_lt_one.le))
      (habs_fn.mono_set (Ico_subset_Ico_left goldenRatio_inv_pos.le))]
  have h_left : (∫ x in Ico (0 : ℝ) Real.goldenRatio⁻¹, |remainderPdf f n x - remainderPdf g n x|) ≤
      ∑ J ∈ omegaFinset n,
        ∫ u in Ico (blockEndpoint n J) (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)),
          |f u - g u| := by
    have hpt : ∀ x ∈ Ico (0 : ℝ) Real.goldenRatio⁻¹,
        |remainderPdf f n x - remainderPdf g n x| ≤
          ∑ J ∈ omegaFinset n,
            Real.goldenRatio⁻¹ ^ n *
              |f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
                g (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)| := by
      intro x hx
      rw [remainderPdf_of_lt_inv f n hx.1 hx.2, remainderPdf_of_lt_inv g n hx.1 hx.2,
        ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg goldenRatio_inv_pos.le n)]
    have hint_rhs : ∀ J ∈ omegaFinset n,
        IntegrableOn (fun x ↦ Real.goldenRatio⁻¹ ^ n *
          |f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
            g (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)|)
          (Ico 0 Real.goldenRatio⁻¹) volume := fun J hJ ↦
      integrableOn_shifted_scale habs_fg hn hJ le_rfl (inv_mul_pow_le_blockLen hn hJ)
    calc (∫ x in Ico (0 : ℝ) Real.goldenRatio⁻¹, |remainderPdf f n x - remainderPdf g n x|)
        ≤ ∫ x in Ico (0 : ℝ) Real.goldenRatio⁻¹,
            ∑ J ∈ omegaFinset n,
              Real.goldenRatio⁻¹ ^ n *
                |f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
                  g (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)| :=
          setIntegral_mono_on (habs_fn.mono_set (Ico_subset_Ico_right goldenRatio_inv_lt_one.le))
            (integrableOn_finset_sum (omegaFinset n) hint_rhs)
            measurableSet_Ico hpt
      _ = ∑ J ∈ omegaFinset n,
            ∫ x in Ico (0 : ℝ) Real.goldenRatio⁻¹,
              Real.goldenRatio⁻¹ ^ n *
                |f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
                  g (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)| :=
          integral_finset_sum (omegaFinset n) hint_rhs
      _ = ∑ J ∈ omegaFinset n,
            ∫ u in Ico (blockEndpoint n J) (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)),
              |f u - g u| := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [setIntegral_shifted_scale (f := fun u ↦ |f u - g u|) J goldenRatio_inv_pos.le,
            zero_mul, add_zero, ← pow_succ']
  have h_right : (∫ x in Ico Real.goldenRatio⁻¹ 1, |remainderPdf f n x - remainderPdf g n x|) ≤
      ∑ J ∈ omegaSubFinset n 0,
        ∫ u in Ico (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1))
          (blockEndpoint n J + Real.goldenRatio⁻¹ ^ n), |f u - g u| := by
    have hpt : ∀ x ∈ Ico Real.goldenRatio⁻¹ 1,
        |remainderPdf f n x - remainderPdf g n x| ≤
          ∑ J ∈ omegaSubFinset n 0,
            Real.goldenRatio⁻¹ ^ n *
              |f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
                g (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)| := by
      intro x hx
      rw [remainderPdf_of_inv_le f n hx.1 hx.2, remainderPdf_of_inv_le g n hx.1 hx.2,
        ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg goldenRatio_inv_pos.le n)]
    have hint_rhs : ∀ J ∈ omegaSubFinset n 0,
        IntegrableOn (fun x ↦ Real.goldenRatio⁻¹ ^ n *
          |f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
            g (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)|)
          (Ico Real.goldenRatio⁻¹ 1) volume := by
      intro J hJ
      rw [mem_omegaSubFinset_iff hn] at hJ
      refine integrableOn_shifted_scale habs_fg hn hJ.1 goldenRatio_inv_pos.le ?_
      rw [blockLen]
      simp [hJ.2]
    calc (∫ x in Ico Real.goldenRatio⁻¹ 1, |remainderPdf f n x - remainderPdf g n x|)
        ≤ ∫ x in Ico Real.goldenRatio⁻¹ 1,
            ∑ J ∈ omegaSubFinset n 0,
              Real.goldenRatio⁻¹ ^ n *
                |f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
                  g (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)| :=
          setIntegral_mono_on (habs_fn.mono_set (Ico_subset_Ico_left goldenRatio_inv_pos.le))
            (integrableOn_finset_sum (omegaSubFinset n 0) hint_rhs)
            measurableSet_Ico hpt
      _ = ∑ J ∈ omegaSubFinset n 0,
            ∫ x in Ico Real.goldenRatio⁻¹ 1,
              Real.goldenRatio⁻¹ ^ n *
                |f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
                  g (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)| :=
          integral_finset_sum (omegaSubFinset n 0) hint_rhs
      _ = ∑ J ∈ omegaSubFinset n 0,
            ∫ u in Ico (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1))
              (blockEndpoint n J + Real.goldenRatio⁻¹ ^ n), |f u - g u| := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [setIntegral_shifted_scale (f := fun u ↦ |f u - g u|) J goldenRatio_inv_lt_one.le,
            ← pow_succ', one_mul]
  have h_combine :
      (∑ J ∈ omegaFinset n,
        ∫ u in Ico (blockEndpoint n J) (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)),
          |f u - g u|) +
      (∑ J ∈ omegaSubFinset n 0,
        ∫ u in Ico (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1))
          (blockEndpoint n J + Real.goldenRatio⁻¹ ^ n), |f u - g u|) =
      l1NormUnit (f - g) := by
    rw [← omegaSubFinset_zero_union_one hn,
      Finset.sum_union (disjoint_omegaSubFinset_zero_one n), add_comm, ← add_assoc,
      ← Finset.sum_add_distrib]
    have hsum0 : (∑ J ∈ omegaSubFinset n 0,
        ((∫ u in Ico (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1))
            (blockEndpoint n J + Real.goldenRatio⁻¹ ^ n), |f u - g u|) +
          (∫ u in Ico (blockEndpoint n J)
            (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)), |f u - g u|))) =
        ∑ J ∈ omegaSubFinset n 0, ∫ u in blockInterval n J, |f u - g u| := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [mem_omegaSubFinset_iff hn] at hJ
      have hsub_all : blockInterval n J ⊆ Ico 0 1 := blockInterval_subset_Ico hJ.1
      rw [blockInterval_eq_Ico_last_zero hn hJ.2] at hsub_all ⊢
      have hpow : Real.goldenRatio⁻¹ ^ (n + 1) ≤ Real.goldenRatio⁻¹ ^ n :=
        pow_le_pow_of_le_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le (Nat.le_succ n)
      have hle_mid : blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1) ≤
          blockEndpoint n J + Real.goldenRatio⁻¹ ^ n := by linarith
      rw [add_comm, ← setIntegral_union
        (disjoint_left.mpr fun _ hz1 hz2 ↦
          not_lt.mpr (Set.mem_Ico.mp hz2).1 (Set.mem_Ico.mp hz1).2)
        measurableSet_Ico
        (habs_fg.mono_set ((Ico_subset_Ico_right hle_mid).trans hsub_all))
        (habs_fg.mono_set ((Ico_subset_Ico_left
          (le_add_of_nonneg_right (pow_nonneg goldenRatio_inv_pos.le (n + 1)))).trans hsub_all)),
        Ico_union_Ico_eq_Ico
          (le_add_of_nonneg_right (pow_nonneg goldenRatio_inv_pos.le (n + 1))) hle_mid]
    have hsum1 : (∑ J ∈ omegaSubFinset n 1,
        ∫ u in Ico (blockEndpoint n J) (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)),
          |f u - g u|) =
        ∑ J ∈ omegaSubFinset n 1, ∫ u in blockInterval n J, |f u - g u| := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [mem_omegaSubFinset_iff hn] at hJ
      rw [blockInterval_eq_Ico_last_one hn hJ.2]
    rw [hsum0, hsum1, ← Finset.sum_union (disjoint_omegaSubFinset_zero_one n),
      omegaSubFinset_zero_union_one hn,
      ← setIntegral_biUnion_finset (omegaFinset n) (fun J _ ↦ measurableSet_blockInterval n J)
        (pairwiseDisjoint_blockInterval n)
        (fun J hJ ↦ habs_fg.mono_set (blockInterval_subset_Ico hJ)),
      biUnion_blockInterval_eq_Ico, l1NormUnit_def]
    simp only [Pi.sub_apply]
  linarith

end L1Contraction

end Papers.arxiv_2312_09652
