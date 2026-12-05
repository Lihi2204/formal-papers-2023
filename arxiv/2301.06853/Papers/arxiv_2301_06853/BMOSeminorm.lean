module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "The
   BMO-discrepancy suffers from the curse of dimensionality", arXiv:2301.06853,
   https://arxiv.org/abs/2301.06853v1, DOI: https://doi.org/10.1016/j.jco.2023.101739. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06853.HaarParseval
import Mathlib.MeasureTheory.Group.Integral

/-!
# Dyadic Product BMO Seminorm Properties and Bessel Comparison

One-dimensional dyadic-interval mean oscillation Haar formula, dyadic product $\mathrm{BMO}$
seminorm properties, the $L^\infty \hookrightarrow \mathrm{BMO}$ Bessel bound, star
$L_\infty$-discrepancy comparison, and vanishing on functions and finite linear combinations of
functions constant along one coordinate direction, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06853.setMean`, `Papers.arxiv_2301_06853.setMean_def`,
  `Papers.arxiv_2301_06853.integral_Ico_sub_setMean_mul_dyadicHaar1D_neg_one`,
  `Papers.arxiv_2301_06853.integral_Ico_sub_setMean_mul_dyadicHaar1D_natCast`,
  `Papers.arxiv_2301_06853.mean_oscillation_sq_dyadicInterval1DPair`.
* `Papers.arxiv_2301_06853.eBMOSeminormSq_eq_iSup_measurable`,
  `Papers.arxiv_2301_06853.eBMOSeminormSq_le_of_bound`,
  `Papers.arxiv_2301_06853.bmoSeminorm_le_of_bound`, `Papers.arxiv_2301_06853.memBMO_of_bound`,
  `Papers.arxiv_2301_06853.aestronglyMeasurable_anchoredDiscrepancyFun`,
  `Papers.arxiv_2301_06853.memBMO_anchoredDiscrepancyFun`,
  `Papers.arxiv_2301_06853.eBMOSeminormSq_anchoredDiscrepancyFun_le_one`,
  `Papers.arxiv_2301_06853.bmoDiscrepancy_le_normLinfStarDiscrepancy`.
* `Papers.arxiv_2301_06853.bmoSeminorm_zero`, `Papers.arxiv_2301_06853.bmoSeminorm_const_mul`,
  `Papers.arxiv_2301_06853.MemBMO.add`, `Papers.arxiv_2301_06853.bmoSeminorm_add_le`,
  `Papers.arxiv_2301_06853.bmoSeminorm_eq_zero_of_coord_const`,
  `Papers.arxiv_2301_06853.bmoSeminorm_sum_eq_zero_of_coord_const`.

## Source correspondence

* `main.tex` (`arXiv:2301.06853v1`), lines 144–166.

## Formalization notes

None in this module; see `Papers/arxiv_2301_06853/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_06853

open MeasureTheory PaperLib.MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators ENNReal

private lemma toHaarIndex_inj_on_valid {d : ℕ}
    {j j' : Fin d → {k : ℤ // -1 ≤ k}} {m m' : Fin d → ℕ}
    (hEq : toHaarIndex (fun i ↦ (j i : ℤ)) m = toHaarIndex (fun i ↦ (j' i : ℤ)) m') :
    j = j' ∧ m = m' :=
  ⟨funext fun i ↦ levelEquivShape.injective
      (by simpa [levelEquivShape_apply] using congrFun (congrArg HaarIndex.shape hEq) i),
    by simpa using congrArg HaarIndex.pos hEq⟩

private def levelHaarEmb {d : ℕ} (j : Fin d → {k : ℤ // -1 ≤ k}) :
    (Fin d → ℕ) ↪ HaarIndex d :=
  ⟨fun m ↦ toHaarIndex (fun i ↦ (j i : ℤ)) m, fun _ _ h ↦ (toHaarIndex_inj_on_valid h).2⟩

/-! ### 1. One-Dimensional Dyadic-Interval Mean Oscillation Formula -/

/-- Mean value $\langle f \rangle_U = \mu(U)^{-1} \int_U f\,d\mu$ of a real-valued function $f$
over a set $U$ with respect to a measure $\mu$. -/
@[expose] noncomputable def setMean {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (U : Set α) (f : α → ℝ) : ℝ :=
  (μ.real U)⁻¹ * ∫ x in U, f x ∂μ

/-- Definitional unfolding of `setMean`. -/
theorem setMean_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (U : Set α) (f : α → ℝ) :
    setMean μ U f = (μ.real U)⁻¹ * ∫ x in U, f x ∂μ := rfl

private lemma dyadicInterval1DPair_props {j₀ : ℤ} {m₀ : ℕ}
    (hj₀ : -1 ≤ j₀) (hm₀ : m₀ < dyadicLevelBound j₀) :
    MeasurableSet (dyadicInterval1DPair j₀ m₀) ∧
      dyadicInterval1DPair j₀ m₀ ⊆ Set.Ico (0 : ℝ) 1 ∧
      0 < volume.real (dyadicInterval1DPair j₀ m₀) := by
  rcases eq_or_lt_of_le hj₀ with rfl | hj₀'
  · rw [dyadicInterval1DPair_neg_one]
    exact ⟨measurableSet_Ico, Subset.rfl, by rw [measureReal_def, Real.volume_Ico]; norm_num⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j₀)
    rw [dyadicLevelBound_natCast] at hm₀; rw [dyadicInterval1DPair_natCast]
    exact ⟨measurableSet_dyadicInterval1D _ _,
      dyadicInterval1D_subset_Ico (Int.natCast_nonneg m₀) (by exact_mod_cast hm₀),
      by rw [volume_real_dyadicInterval1D]; exact zpow_pos two_pos _⟩

/-- On $[0, 1)$, the centered restriction $(f - \langle f \rangle_U)\mathbf{1}_U$ to any valid 1D
dyadic interval $U = I_{j_0, m_0}$ is orthogonal to $h_{-1, 0}$. -/
theorem integral_Ico_sub_setMean_mul_dyadicHaar1D_neg_one
    {j₀ : ℤ} {m₀ : ℕ} (hj₀ : -1 ≤ j₀) (hm₀ : m₀ < dyadicLevelBound j₀)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    ∫ x in Set.Ico (0 : ℝ) 1,
      (dyadicInterval1DPair j₀ m₀).indicator
        (fun x ↦ f x - setMean volume (dyadicInterval1DPair j₀ m₀) f) x *
        dyadicHaar1D (-1) 0 x = 0 := by
  set U := dyadicInterval1DPair j₀ m₀
  rcases dyadicInterval1DPair_props hj₀ hm₀ with ⟨hU_meas, hU_sub, hU_pos⟩
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  have hf_int : IntegrableOn f U volume := IntegrableOn.mono_set (hf.integrable one_le_two) hU_sub
  have hc_int : IntegrableOn (fun _ : ℝ ↦ setMean volume U f) U volume :=
    integrableOn_const ((measure_mono hU_sub).trans_lt (by rw [Real.volume_Ico]; simp)).ne
  have hcongr : Set.EqOn
      (fun x ↦ U.indicator (fun x ↦ f x - setMean volume U f) x * dyadicHaar1D (-1) 0 x)
      (U.indicator fun x ↦ f x - setMean volume U f) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only; rw [dyadicHaar1D_neg_one, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_indicator hU_meas,
    Set.inter_eq_right.mpr hU_sub, integral_sub hf_int hc_int, setIntegral_const, smul_eq_mul,
    setMean_def, ← mul_assoc, mul_inv_cancel₀ hU_pos.ne', one_mul, sub_self]

private lemma dyadicHaar1D_const_on_dyadicInterval1D {j m k m₀ : ℕ} (hjk : j < k) :
    ∃ c : ℝ, ∀ x ∈ dyadicInterval1D (k : ℤ) (m₀ : ℤ), dyadicHaar1D (j : ℤ) m x = c := by
  have hj1k : (j : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hjk
  rcases dyadicInterval1D_subset_or_disjoint hj1k (a := 2 * (m : ℤ)) (a' := (m₀ : ℤ))
    with hL | hLdisj
  · refine ⟨1, fun x hx ↦ ?_⟩
    have hxL : x ∈ dyadicIntervalLeft j m := by
      rw [dyadicIntervalLeft_eq_even, dyadicInterval1DEven_def]; exact hL hx
    have hxR : x ∉ dyadicIntervalRight j m := by
      rw [dyadicIntervalRight_eq_odd]; rw [dyadicIntervalLeft_eq_even] at hxL
      exact Set.disjoint_left.mp (disjoint_dyadicInterval1DEven_odd (j : ℤ) (m : ℤ)) hxL
    rw [dyadicHaar1D_natCast, Set.indicator_of_mem hxL, Set.indicator_of_notMem hxR,
      Pi.one_apply, sub_zero]
  · rcases dyadicInterval1D_subset_or_disjoint hj1k (a := 2 * (m : ℤ) + 1) (a' := (m₀ : ℤ))
      with hR | hRdisj
    · refine ⟨-1, fun x hx ↦ ?_⟩
      have hxR : x ∈ dyadicIntervalRight j m := by
        rw [dyadicIntervalRight_eq_odd, dyadicInterval1DOdd_def]; exact hR hx
      have hxL : x ∉ dyadicIntervalLeft j m := by
        rw [dyadicIntervalLeft_eq_even, dyadicInterval1DEven_def]
        exact Set.disjoint_left.mp hLdisj hx
      rw [dyadicHaar1D_natCast, Set.indicator_of_notMem hxL, Set.indicator_of_mem hxR,
        Pi.one_apply, zero_sub]
    · refine ⟨0, fun x hx ↦ ?_⟩
      have hxL : x ∉ dyadicIntervalLeft j m := by
        rw [dyadicIntervalLeft_eq_even, dyadicInterval1DEven_def]
        exact Set.disjoint_left.mp hLdisj hx
      have hxR : x ∉ dyadicIntervalRight j m := by
        rw [dyadicIntervalRight_eq_odd, dyadicInterval1DOdd_def]
        exact Set.disjoint_left.mp hRdisj hx
      rw [dyadicHaar1D_natCast, Set.indicator_of_notMem hxL, Set.indicator_of_notMem hxR, sub_self]

/-- On $[0, 1)$, the Haar coefficient of $(f - \langle f \rangle_U)\mathbf{1}_U$ against $h_{j, m}$
($j \in \mathbb{N}_0$, $m \in \mathbb{D}_j$) equals $\langle f, h_{j, m} \rangle$ if
$I_{j, m} \subseteq U$ and $0$ otherwise. -/
theorem integral_Ico_sub_setMean_mul_dyadicHaar1D_natCast
    {j₀ : ℤ} {m₀ : ℕ} (hj₀ : -1 ≤ j₀) (hm₀ : m₀ < dyadicLevelBound j₀)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1)))
    {j m : ℕ} (hm : m < 2 ^ j) :
    ∫ x in Set.Ico (0 : ℝ) 1,
      (dyadicInterval1DPair j₀ m₀).indicator
        (fun x ↦ f x - setMean volume (dyadicInterval1DPair j₀ m₀) f) x *
        dyadicHaar1D (j : ℤ) m x =
      (by classical exact
        if dyadicInterval1DPair (j : ℤ) m ⊆ dyadicInterval1DPair j₀ m₀ then
          ∫ x in Set.Ico (0 : ℝ) 1, f x * dyadicHaar1D (j : ℤ) m x
        else 0) := by
  classical
  set U := dyadicInterval1DPair j₀ m₀; set I := dyadicInterval1DPair (j : ℤ) m
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  have hmeas_h : AEStronglyMeasurable (dyadicHaar1D (j : ℤ) m) (volume.restrict (Set.Ico 0 1)) := by
    rw [dyadicHaar1D_def]; exact (measurable_haar1D _ _).aestronglyMeasurable
  have h1_int : IntegrableOn (dyadicHaar1D (j : ℤ) m) (Set.Ico 0 1) volume := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; simp) hmeas_h 1 ?_
    filter_upwards with x; rw [Real.norm_eq_abs, dyadicHaar1D_def]; exact abs_haar1D_le_one _ _ x
  have hfh_int : IntegrableOn (fun x ↦ f x * dyadicHaar1D (j : ℤ) m x) (Set.Ico 0 1) volume := by
    refine (hf.integrable one_le_two).norm.mono' (hf.aestronglyMeasurable.mul hmeas_h) ?_
    filter_upwards with x; change ‖f x * dyadicHaar1D (j : ℤ) m x‖ ≤ ‖f x‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, dyadicHaar1D_def]
    exact (mul_le_mul_of_nonneg_left (abs_haar1D_le_one _ _ x) (abs_nonneg _)).trans_eq (mul_one _)
  split_ifs with hsub
  · have hEq : Set.EqOn
        (fun x ↦ U.indicator (fun x ↦ f x - setMean volume U f) x * dyadicHaar1D (j : ℤ) m x)
        (fun x ↦ f x * dyadicHaar1D (j : ℤ) m x - setMean volume U f * dyadicHaar1D (j : ℤ) m x)
        (Set.Ico (0 : ℝ) 1) := fun x _ ↦ by
      dsimp only; by_cases hxI : x ∈ I
      · rw [Set.indicator_of_mem (hsub hxI), sub_mul]
      · simp [show dyadicHaar1D (j : ℤ) m x = 0 by
          rw [dyadicHaar1D_def, levelToShape_natCast]; exact haar1D_succ_eq_zero_of_notMem hxI]
    rw [setIntegral_congr_fun measurableSet_Ico hEq,
      integral_sub hfh_int (h1_int.const_mul (setMean volume U f)), integral_const_mul,
      dyadicHaar1D_def, levelToShape_natCast,
      setIntegral_Ico_haar1D_eq_zero (Nat.succ_pos j) (by simpa using hm), mul_zero, sub_zero,
      ← levelToShape_natCast, ← dyadicHaar1D_def]
  · rcases eq_or_lt_of_le hj₀ with rfl | hj₀'
    · exfalso; apply hsub; change dyadicInterval1D (j : ℤ) (m : ℤ) ⊆ dyadicInterval1DPair (-1) m₀
      rw [dyadicInterval1DPair_neg_one]
      exact dyadicInterval1D_subset_Ico (Int.natCast_nonneg m) (by exact_mod_cast hm)
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j₀)
      rcases le_or_gt k j with hkj | hjk
      · rcases dyadicInterval1D_subset_or_disjoint
          (show (k : ℤ) ≤ (j : ℤ) by exact_mod_cast hkj) (a := (m₀ : ℤ)) (a' := (m : ℤ))
          with hsub' | hdisj
        · exact (hsub hsub').elim
        · refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
          by_cases hxI : x ∈ dyadicInterval1D (j : ℤ) (m : ℤ)
          · rw [Set.indicator_of_notMem (show x ∉ U by
              change x ∉ dyadicInterval1DPair (k : ℤ) m₀; rw [dyadicInterval1DPair_natCast]
              exact Set.disjoint_left.mp hdisj hxI), zero_mul]
          · rw [dyadicHaar1D_def, levelToShape_natCast, haar1D_succ_eq_zero_of_notMem hxI, mul_zero]
      · obtain ⟨c, hc⟩ := dyadicHaar1D_const_on_dyadicInterval1D (m := m) (m₀ := m₀) hjk
        have hEq : Set.EqOn
            (fun x ↦ U.indicator (fun x ↦ f x - setMean volume U f) x * dyadicHaar1D (j : ℤ) m x)
            (fun x ↦ c * (U.indicator (fun x ↦ f x - setMean volume U f) x *
              dyadicHaar1D (-1) 0 x)) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
          dsimp only; rw [dyadicHaar1D_neg_one, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
          by_cases hxU : x ∈ U
          · rw [Set.indicator_of_mem hxU, hc x (dyadicInterval1DPair_natCast k m₀ ▸ hxU), mul_comm]
          · rw [Set.indicator_of_notMem hxU, zero_mul, mul_zero]
        rw [setIntegral_congr_fun measurableSet_Ico hEq, integral_const_mul,
          integral_Ico_sub_setMean_mul_dyadicHaar1D_neg_one hj₀ hm₀ hf, mul_zero]

/-- One-dimensional dyadic-interval mean oscillation Haar formula: for any valid dyadic interval
$U = I_{j_0, m_0} \subseteq [0, 1)$ and $f \in L^2([0, 1))$,
$\lambda_1(U)^{-1} \int_U |f(x) - \langle f \rangle_U|^2\,dx =
\lambda_1(U)^{-1} \sum_{j=0}^\infty 2^j \sum_{m \in \mathbb{D}_j,\, I_{j, m} \subseteq U}
|\langle f, h_{j, m} \rangle|^2$. -/
theorem mean_oscillation_sq_dyadicInterval1DPair
    {j₀ : ℤ} {m₀ : ℕ} (hj₀ : -1 ≤ j₀) (hm₀ : m₀ < dyadicLevelBound j₀)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    (volume.real (dyadicInterval1DPair j₀ m₀))⁻¹ *
        ∫ x in dyadicInterval1DPair j₀ m₀,
          |f x - setMean volume (dyadicInterval1DPair j₀ m₀) f| ^ 2 =
      (volume.real (dyadicInterval1DPair j₀ m₀))⁻¹ *
        ∑' j : ℕ, (2 : ℝ) ^ j *
          ∑ m ∈ @Finset.filter ℕ (fun m ↦ dyadicInterval1DPair (j : ℤ) m ⊆
              dyadicInterval1DPair j₀ m₀) (Classical.decPred _) (Finset.range (2 ^ j)),
            |∫ x in Set.Ico (0 : ℝ) 1, f x * dyadicHaar1D (j : ℤ) m x| ^ 2 := by
  classical
  set U := dyadicInterval1DPair j₀ m₀
  rcases dyadicInterval1DPair_props hj₀ hm₀ with ⟨hU_meas, hU_sub, _⟩
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  let g : ℝ → ℝ := U.indicator fun x ↦ f x - setMean volume U f
  have hg : MemLp g 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    MemLp.indicator hU_meas.nullMeasurableSet (hf.sub (memLp_const (setMean volume U f)))
  have hp := parseval_dyadicHaar1D hg
  have h0 : ∫ x in Set.Ico (0 : ℝ) 1, g x * dyadicHaar1D (-1) 0 x = 0 :=
    integral_Ico_sub_setMean_mul_dyadicHaar1D_neg_one hj₀ hm₀ hf
  rw [h0, sq, mul_zero, sub_zero] at hp
  have hLHS : ∫ x in Set.Ico (0 : ℝ) 1, (g x) ^ 2 = ∫ x in U, |f x - setMean volume U f| ^ 2 := by
    rw [show (fun x ↦ (g x) ^ 2) = U.indicator fun x ↦ |f x - setMean volume U f| ^ 2 by
          ext x; by_cases hx : x ∈ U <;> simp [g, hx, sq_abs],
      setIntegral_indicator hU_meas, Set.inter_eq_right.mpr hU_sub]
  have htsum : ∑' j : ℕ, (2 : ℝ) ^ j * ∑ m ∈ Finset.range (2 ^ j),
      |∫ x in Set.Ico (0 : ℝ) 1, g x * dyadicHaar1D (j : ℤ) m x| ^ 2 =
      ∑' j : ℕ, (2 : ℝ) ^ j * ∑ m ∈ @Finset.filter ℕ (fun m ↦ dyadicInterval1DPair (j : ℤ) m ⊆ U)
          (Classical.decPred _) (Finset.range (2 ^ j)),
        |∫ x in Set.Ico (0 : ℝ) 1, f x * dyadicHaar1D (j : ℤ) m x| ^ 2 := by
    refine tsum_congr fun j ↦ congrArg ((2 : ℝ) ^ j * ·) ?_; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_Ico_sub_setMean_mul_dyadicHaar1D_natCast hj₀ hm₀ hf (Finset.mem_range.mp hm)]
    by_cases hsub : dyadicInterval1DPair (j : ℤ) m ⊆ U
    · simp only [hsub, ↓reduceIte]; split_ifs <;> rfl
    · simp only [hsub, ↓reduceIte]; split_ifs
      · contradiction
      · norm_num
  congr 1; rw [← hLHS, ← hp.tsum_eq, htsum]

/-! ### 2. BMO Seminorm Properties, Bessel Bound, and Coordinate-Constancy Vanishing -/

private lemma bmo_inner_tsum_eq_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ) (U : Set (Fin d → ℝ))
    (h : ∀ j m : Fin d → ℕ, m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)) →
      dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U →
      haarCoeffPair f (fun i ↦ (j i : ℤ)) m = 0) :
    (∑' j : Fin d → ℕ, (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) *
      ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
        ⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
          ENNReal.ofReal ((haarCoeffPair f (fun i ↦ (j i : ℤ)) m) ^ 2)) = 0 := by
  have hsum (j : Fin d → ℕ) : (∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
      ⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
        ENNReal.ofReal ((haarCoeffPair f (fun i ↦ (j i : ℤ)) m) ^ 2)) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ iSup_eq_bot.mpr fun hsub ↦ by rw [h j m hm hsub]; simp
  simp_rw [hsum, mul_zero, tsum_zero]

/-- Removing the `volume U ≠ 0` guard in `eBMOSeminormSq` leaves the supremum unchanged because
no dyadic interval box can lie inside a null set. -/
theorem eBMOSeminormSq_eq_iSup_measurable {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    eBMOSeminormSq f =
      ⨆ (U : Set (Fin d → ℝ)) (_ : MeasurableSet U) (_ : U ⊆ unitCube d),
        (volume U)⁻¹ * ∑' j : Fin d → ℕ, (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) *
          ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            ⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
              ENNReal.ofReal ((haarCoeffPair f (fun i ↦ (j i : ℤ)) m) ^ 2) := by
  rw [eBMOSeminormSq_def]
  refine le_antisymm
    (iSup_mono fun U ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_le fun _ ↦ le_rfl)
    (iSup_le fun U ↦ iSup_le fun hUm ↦ iSup_le fun hUsub ↦ ?_)
  by_cases hU0 : volume U = 0
  · rw [bmo_inner_tsum_eq_zero f U fun j m _ hsub ↦ False.elim <| by
      have hv := volume_real_dyadicIntervalBox (fun i ↦ (j i : ℤ)) m
      rw [measureReal_def, measure_mono_null hsub hU0, ENNReal.toReal_zero] at hv
      exact (zpow_pos two_pos _).ne hv, mul_zero]; exact bot_le
  · exact le_iSup_of_le U (le_iSup_of_le hUm (le_iSup_of_le hUsub (le_iSup_of_le hU0 le_rfl)))

private lemma suppSet_toHaarIndex_natCast_subset {d : ℕ} (j m : Fin d → ℕ) :
    (toHaarIndex (fun i ↦ (j i : ℤ)) m).suppSet ⊆
      dyadicIntervalBox (fun i ↦ (j i : ℤ)) m := by
  intro x hx; rw [dyadicIntervalBox_def]; intro i _
  change x i ∈ dyadicInterval1DPair (j i : ℤ) (m i)
  rw [dyadicInterval1DPair_natCast]; by_contra hnot; apply (HaarIndex.mem_suppSet.mp hx).2
  rw [HaarIndex.haarFun_def]; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [toHaarIndex_shape, levelToShape_natCast, toHaarIndex_pos]
  exact haar1D_succ_eq_zero_of_notMem hnot

/-- Extended-real Bessel bound: if $|f| \le M$ on $[0, 1)^d$, then
$\|f\|_{\mathrm{BMO}}^2 \le M^2$ in `ℝ≥0∞`. -/
theorem eBMOSeminormSq_le_of_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (unitCube d))) (_hM : 0 ≤ M)
    (hb : ∀ x ∈ unitCube d, |f x| ≤ M) :
    eBMOSeminormSq f ≤ ENNReal.ofReal (M ^ 2) := by
  classical
  rw [eBMOSeminormSq_def]
  refine iSup_le fun U ↦ iSup_le fun hUm ↦ iSup_le fun hUsub ↦ iSup_le fun hU0 ↦ ?_
  have hUtop : volume U ≠ ⊤ :=
    ((measure_mono hUsub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
  have hfU_m : AEStronglyMeasurable f (volume.restrict U) := hfm.mono_set hUsub
  have hf2_le : ∀ y ∈ U, (f y) ^ 2 ≤ M ^ 2 := fun y hy ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb y (hUsub hy)) 2
  have hf2U : IntegrableOn (fun y ↦ (f y) ^ 2) U volume := by
    refine IntegrableOn.of_bound hUtop.lt_top (hfU_m.pow 2) (M ^ 2) ?_
    filter_upwards [ae_restrict_mem hUm] with y hy
    rw [Real.norm_eq_abs, abs_sq]; exact hf2_le y hy
  have hint_le : ∫ y in U, (f y) ^ 2 ≤ volume.real U * M ^ 2 :=
    (setIntegral_mono_on hf2U (integrableOn_const hUtop) hUm hf2_le).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
  let term (j : Fin d → ℕ) : ℝ≥0∞ :=
    (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) * ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
      ⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
        ENNReal.ofReal ((haarCoeffPair f (fun i ↦ (j i : ℤ)) m) ^ 2)
  have htsum_le : ∑' j : Fin d → ℕ, term j ≤ volume U * ENNReal.ofReal (M ^ 2) := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun S ↦ ?_
    let jSub (j : Fin d → ℕ) : Fin d → {k : ℤ // -1 ≤ k} := fun i ↦ ⟨(j i : ℤ), by omega⟩
    have hjSub_inj : Function.Injective jSub := fun j₁ j₂ h ↦
      funext fun i ↦ Int.ofNat.inj (congrArg Subtype.val (congrFun h i))
    let F : Finset (HaarIndex d) := S.biUnion fun j ↦
      ((dyadicPosFinset (fun i ↦ (j i : ℤ))).filter
        fun m ↦ dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U).map (levelHaarEmb (jSub j))
    have hdisj : (S : Set (Fin d → ℕ)).PairwiseDisjoint fun j ↦
        ((dyadicPosFinset (fun i ↦ (j i : ℤ))).filter
          fun m ↦ dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U).map (levelHaarEmb (jSub j)) := by
      intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro H h1 h2; rw [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
      exact hne (hjSub_inj (toHaarIndex_inj_on_valid hEq).1).symm
    have hF : ∀ H ∈ F, H.InUnitCube ∧ H.suppSet ⊆ U := fun H hH ↦ by
      rcases Finset.mem_biUnion.mp hH with ⟨j, _, hHm⟩
      rcases Finset.mem_map.mp hHm with ⟨m, hm, rfl⟩
      rcases Finset.mem_filter.mp hm with ⟨hm_pos, hm_sub⟩
      exact ⟨toHaarIndex_inUnitCube_iff.mpr hm_pos,
        (suppSet_toHaarIndex_natCast_subset j m).trans hm_sub⟩
    have hbes := haar_bessel_inequality_of_suppSet_subset hUm hUsub hF hf2U hfU_m
    have hsum_eq : ∑ j ∈ S, term j =
        ENNReal.ofReal (∑ H ∈ F, (haarInner f H) ^ 2 / haarNormSq H) := by
      rw [Finset.sum_biUnion hdisj,
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun H hHm ↦ by
          rcases Finset.mem_map.mp hHm with ⟨m, hm, rfl⟩
          exact div_nonneg (sq_nonneg _)
            (haarNormSq_pos (toHaarIndex_inUnitCube_iff.mpr (Finset.mem_filter.mp hm).1)).le]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_map]; dsimp only [term]
      have hpow : (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) =
          ENNReal.ofReal ((2 : ℝ) ^ (∑ i : Fin d, j i)) := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      have hpos_nonneg : ∀ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
          0 ≤ if dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U then
              haarInner f ((levelHaarEmb (jSub j)) m) ^ 2 /
                haarNormSq ((levelHaarEmb (jSub j)) m)
            else 0 := fun m hm ↦ by
        split_ifs
        · exact div_nonneg (sq_nonneg _) (haarNormSq_pos (toHaarIndex_inUnitCube_iff.mpr hm)).le
        · exact le_rfl
      rw [hpow, Finset.mul_sum, Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg hpos_nonneg]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      by_cases hsub_m : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U
      · rw [iSup_pos hsub_m, ite_eq_left_iff.mpr fun h ↦ (h hsub_m).elim,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; change _ = (haarInner f (toHaarIndex (fun i ↦ (j i : ℤ)) m)) ^ 2 /
          haarNormSq (toHaarIndex (fun i ↦ (j i : ℤ)) m)
        rw [haarNormSq_toHaarIndex hm, haarLevelOrder_natCast, ← haarCoeffPair_eq_haarInner,
          div_inv_eq_mul, mul_comm]
      · rw [iSup_eq_bot.mpr fun h ↦ (hsub_m h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hsub_m h).elim, ENNReal.ofReal_zero, ENNReal.bot_eq_zero,
          mul_zero]
    calc ∑ j ∈ S, term j
        = ENNReal.ofReal (∑ H ∈ F, (haarInner f H) ^ 2 / haarNormSq H) := hsum_eq
      _ ≤ ENNReal.ofReal (volume.real U * M ^ 2) := ENNReal.ofReal_le_ofReal (hbes.trans hint_le)
      _ = volume U * ENNReal.ofReal (M ^ 2) := by
          rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal hUtop]
  calc (volume U)⁻¹ * ∑' j : Fin d → ℕ, term j
      ≤ (volume U)⁻¹ * (volume U * ENNReal.ofReal (M ^ 2)) := mul_le_mul_right htsum_le _
    _ = ENNReal.ofReal (M ^ 2) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hU0 hUtop, one_mul]

/-- Bessel $L^\infty \hookrightarrow \mathrm{BMO}$ bound: if $|f| \le M$ on $[0, 1)^d$ with
$M \ge 0$, then $\|f\|_{\mathrm{BMO}} \le M$. -/
theorem bmoSeminorm_le_of_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (unitCube d))) (hM : 0 ≤ M)
    (hb : ∀ x ∈ unitCube d, |f x| ≤ M) :
    bmoSeminorm f ≤ M := by
  have hsem : eBMOSeminorm f ≤ ENNReal.ofReal M := by
    rw [eBMOSeminorm_def]
    refine (ENNReal.rpow_le_rpow (eBMOSeminormSq_le_of_bound hfm hM hb) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg M) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hM]
  rw [bmoSeminorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsem).trans_eq (ENNReal.toReal_ofReal hM)

/-- Every measurable bounded function on $[0, 1)^d$ belongs to `MemBMO`. -/
theorem memBMO_of_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (unitCube d))) (hM : 0 ≤ M)
    (hb : ∀ x ∈ unitCube d, |f x| ≤ M) :
    MemBMO f := by
  rw [memBMO_iff]
  refine ⟨IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top) hfm M ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
    rw [Real.norm_eq_abs]; exact hb x hx
  · rw [eBMOSeminorm_def]
    exact (ENNReal.rpow_le_rpow (eBMOSeminormSq_le_of_bound hfm hM hb) (by norm_num)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

/-- Measurability of the anchored local discrepancy function on `[0, 1)^d`. -/
theorem aestronglyMeasurable_anchoredDiscrepancyFun {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    AEStronglyMeasurable (anchoredDiscrepancyFun P) (volume.restrict (unitCube d)) := by
  have hind_meas (p : ℝ) : Measurable (fun b : ℝ ↦ (Set.Ico 0 b).indicator (1 : ℝ → ℝ) p) := by
    by_cases hp : 0 ≤ p
    · rw [show (fun b : ℝ ↦ (Set.Ico 0 b).indicator (1 : ℝ → ℝ) p) =
          (Set.Ioi p).indicator (fun _ ↦ (1 : ℝ)) from
        funext fun b ↦ by by_cases hpb : p < b <;> simp [Set.mem_Ico, Set.mem_Ioi, hp, hpb]]
      exact measurable_const.indicator measurableSet_Ioi
    · rw [show (fun b : ℝ ↦ (Set.Ico 0 b).indicator (1 : ℝ → ℝ) p) = fun _ ↦ 0 from
        funext fun b ↦ by simp [Set.mem_Ico, hp]]
      exact measurable_const
  let g (t : Fin d → ℝ) : ℝ := if N = 0 then -∏ i : Fin d, t i else
    (∑ k : Fin N, ∏ i : Fin d, (Set.Ico 0 (t i)).indicator (1 : ℝ → ℝ) (P k i)) / (N : ℝ) -
      ∏ i : Fin d, t i
  have hg_meas : Measurable g := by
    dsimp only [g]; split_ifs
    · exact (Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i).neg
    · exact ((Finset.measurable_sum _ fun k _ ↦ Finset.measurable_prod _ fun i _ ↦
        (hind_meas (P k i)).comp (measurable_pi_apply i)).div_const _).sub
        (Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i)
  refine hg_meas.aestronglyMeasurable.congr
    ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ ?_)
  dsimp only [g]; rw [anchoredDiscrepancyFun_apply, normalizedLocalDiscrepancy_def,
    volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp ht i).1]
  split_ifs with hN
  · rfl
  · congr 2; rw [cast_pointCount_eq_sum_indicator]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : P k ∈ axisBox 0 t
    · rw [Set.indicator_of_mem hk, Pi.one_apply]
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [Set.indicator_of_mem (by simpa using mem_axisBox.mp hk i : P k i ∈ Set.Ico 0 (t i)),
          Pi.one_apply]
    · rw [Set.indicator_of_notMem hk]; rw [mem_axisBox, not_forall] at hk; rcases hk with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem (by simpa using hi : P k i ∉ Set.Ico 0 (t i)) (1 : ℝ → ℝ))

/-- The anchored discrepancy function $\Delta_{\mathcal{P}}([0, \cdot))$ belongs to `MemBMO`. -/
theorem memBMO_anchoredDiscrepancyFun {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    MemBMO (anchoredDiscrepancyFun P) :=
  memBMO_of_bound (aestronglyMeasurable_anchoredDiscrepancyFun P) zero_le_one fun _ ht ↦
    abs_anchoredDiscrepancyFun_le_one P
      ⟨fun i ↦ (mem_unitCube.mp ht i).1, fun i ↦ (mem_unitCube.mp ht i).2.le⟩

/-- Squared $\mathrm{BMO}$ seminorm bound $\|\Delta_{\mathcal{P}}\|_{\mathrm{BMO}}^2 \le 1$ in
`ℝ≥0∞`. -/
theorem eBMOSeminormSq_anchoredDiscrepancyFun_le_one {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    eBMOSeminormSq (anchoredDiscrepancyFun P) ≤ 1 := by
  simpa using eBMOSeminormSq_le_of_bound (aestronglyMeasurable_anchoredDiscrepancyFun P)
    zero_le_one fun _ ht ↦ abs_anchoredDiscrepancyFun_le_one P
      ⟨fun i ↦ (mem_unitCube.mp ht i).1, fun i ↦ (mem_unitCube.mp ht i).2.le⟩

/-- Domination of the $\mathrm{BMO}$-discrepancy by the star $L_\infty$-discrepancy:
$\|\Delta_{\mathcal{P}}\|_{\mathrm{BMO}} \le D_N^*(\mathcal{P})$. -/
theorem bmoDiscrepancy_le_normLinfStarDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    bmoDiscrepancy P ≤ normLinfStarDiscrepancy P := by
  rw [bmoDiscrepancy_def]
  exact bmoSeminorm_le_of_bound (aestronglyMeasurable_anchoredDiscrepancyFun P)
    (normLinfStarDiscrepancy_nonneg P) fun _ ht ↦
      abs_anchoredDiscrepancyFun_le_normLinfStarDiscrepancy P
        ⟨fun i ↦ (mem_unitCube.mp ht i).1, fun i ↦ (mem_unitCube.mp ht i).2.le⟩

private lemma eBMOSeminormSq_eq_zero_of_coeff_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hcoeff : ∀ j m : Fin d → ℕ, m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)) →
      haarCoeffPair f (fun i ↦ (j i : ℤ)) m = 0) :
    eBMOSeminormSq f = 0 := by
  rw [eBMOSeminormSq_def]
  refine le_antisymm (iSup_le fun U ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_) bot_le
  rw [bmo_inner_tsum_eq_zero f U fun j m hm _ ↦ hcoeff j m hm, mul_zero]

@[simp] theorem bmoSeminorm_zero (d : ℕ) : bmoSeminorm (0 : (Fin d → ℝ) → ℝ) = 0 := by
  have hsq : eBMOSeminormSq (0 : (Fin d → ℝ) → ℝ) = 0 :=
    eBMOSeminormSq_eq_zero_of_coeff_zero fun j m _ ↦ by rw [haarCoeffPair_def]; simp
  rw [bmoSeminorm_def, eBMOSeminorm_def, hsq]; norm_num

/-- Positive homogeneity of the dyadic product $\mathrm{BMO}$ seminorm:
$\|c f\|_{\mathrm{BMO}} = |c| \|f\|_{\mathrm{BMO}}$. -/
theorem bmoSeminorm_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    bmoSeminorm (fun x ↦ c * f x) = |c| * bmoSeminorm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show (fun x : Fin d → ℝ ↦ (0 : ℝ) * f x) = 0 from funext fun _ ↦ zero_mul _,
      bmoSeminorm_zero, abs_zero, zero_mul]
  have hcoeff (j : Fin d → ℤ) (m : Fin d → ℕ) :
      haarCoeffPair (fun x ↦ c * f x) j m = c * haarCoeffPair f j m := by
    rw [haarCoeffPair_def, haarCoeffPair_def, ← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_assoc c (f x) _
  have hsq : eBMOSeminormSq (fun x ↦ c * f x) = ENNReal.ofReal (c ^ 2) * eBMOSeminormSq f := by
    rw [eBMOSeminormSq_def, eBMOSeminormSq_def]; simp_rw [ENNReal.mul_iSup]
    refine iSup_congr fun U ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
    have hterm (j : Fin d → ℕ) :
        (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) * ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            ⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
              ENNReal.ofReal ((haarCoeffPair (fun x ↦ c * f x) (fun i ↦ (j i : ℤ)) m) ^ 2) =
          ENNReal.ofReal (c ^ 2) * ((2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) *
            ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
              ⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
                ENNReal.ofReal ((haarCoeffPair f (fun i ↦ (j i : ℤ)) m) ^ 2)) := by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (c ^ 2)), mul_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [ENNReal.mul_iSup]
      refine iSup_congr fun _ ↦ ?_; rw [hcoeff, mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
    rw [tsum_congr hterm, ENNReal.tsum_mul_left, ← mul_assoc,
      mul_comm (volume U)⁻¹ (ENNReal.ofReal (c ^ 2)), mul_assoc]
  rw [bmoSeminorm_def, bmoSeminorm_def, eBMOSeminorm_def, eBMOSeminorm_def, hsq,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.toReal_mul,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, ENNReal.toReal_ofReal (abs_nonneg c)]

private lemma eBMOSeminormSq_add_le_aux {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : MemBMO f) (hg : MemBMO g) {ε : ℝ} (hε : 0 < ε) :
    eBMOSeminormSq (f + g) ≤ ENNReal.ofReal ((bmoSeminorm f + bmoSeminorm g + 2 * ε) ^ 2) := by
  rcases memBMO_iff.mp hf with ⟨hfi, hfb⟩; rcases memBMO_iff.mp hg with ⟨hgi, hgb⟩
  let u : ℝ := bmoSeminorm f + ε; let v : ℝ := bmoSeminorm g + ε
  have hu : 0 < u := add_pos_of_nonneg_of_pos (bmoSeminorm_nonneg f) hε
  have hv : 0 < v := add_pos_of_nonneg_of_pos (bmoSeminorm_nonneg g) hε
  have hadd_coeff (j : Fin d → ℤ) (m : Fin d → ℕ) :
      haarCoeffPair (f + g) j m = haarCoeffPair f j m + haarCoeffPair g j m := by
    have hint (w : (Fin d → ℝ) → ℝ) (hw : IntegrableOn w (unitCube d) volume) :
        IntegrableOn (fun x ↦ w x * dyadicHaarFun j m x) (unitCube d) volume := by
      refine hw.norm.mono' (hw.aestronglyMeasurable.mul
        (toHaarIndex j m).measurable_haarFun.aestronglyMeasurable) ?_
      filter_upwards with x; rw [Real.norm_eq_abs, abs_mul, dyadicHaarFun_eq_haarFun]
      exact (mul_le_mul_of_nonneg_left ((toHaarIndex j m).abs_haarFun_le_one x)
        (abs_nonneg _)).trans_eq (mul_one |w x|)
    rw [haarCoeffPair_def, haarCoeffPair_def, haarCoeffPair_def,
      ← integral_add (hint f hfi) (hint g hgi)]
    exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by
      simp only [Pi.add_apply, add_mul]
  have hquad (a b : ℝ) : (a + b) ^ 2 ≤ ((u + v) / u) * a ^ 2 + ((u + v) / v) * b ^ 2 := by
    rw [← mul_le_mul_iff_right₀ (mul_pos hu hv)]
    have hR : (((u + v) / u) * a ^ 2 + ((u + v) / v) * b ^ 2) * (u * v) =
        (u + v) * v * a ^ 2 + (u + v) * u * b ^ 2 := by field_simp [hu.ne', hv.ne']
    nlinarith [sq_nonneg (v * a - u * b)]
  have hsq_le (w : (Fin d → ℝ) → ℝ) (hb : eBMOSeminorm w < ⊤) (r : ℝ)
      (hr : bmoSeminorm w ≤ r) : eBMOSeminormSq w ≤ ENNReal.ofReal (r ^ 2) := by
    have htop : eBMOSeminormSq w ≠ ⊤ := fun h ↦ by rw [eBMOSeminorm_def, h] at hb; norm_num at hb
    rw [← ENNReal.ofReal_toReal htop, ← bmoSeminorm_sq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (bmoSeminorm_nonneg w) hr 2)
  let cu : ℝ≥0∞ := ENNReal.ofReal ((u + v) / u); let cv : ℝ≥0∞ := ENNReal.ofReal ((u + v) / v)
  rw [eBMOSeminormSq_def]
  refine iSup_le fun U ↦ iSup_le fun hUm ↦ iSup_le fun hUsub ↦ iSup_le fun hU0 ↦ ?_
  let lvl (w : (Fin d → ℝ) → ℝ) (j : Fin d → ℕ) : ℝ≥0∞ :=
    (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) * ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
      ⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
        ENNReal.ofReal ((haarCoeffPair w (fun i ↦ (j i : ℤ)) m) ^ 2)
  have hlvl_le (j : Fin d → ℕ) : lvl (f + g) j ≤ cu * lvl f j + cv * lvl g j := by
    calc lvl (f + g) j
        ≤ (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) * ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            (cu * (⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
                ENNReal.ofReal ((haarCoeffPair f (fun i ↦ (j i : ℤ)) m) ^ 2)) +
              cv * (⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
                ENNReal.ofReal ((haarCoeffPair g (fun i ↦ (j i : ℤ)) m) ^ 2))) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun m _ ↦ ?_) _
          by_cases hsub : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U
          · simp only [iSup_pos hsub, hadd_coeff]
            refine (ENNReal.ofReal_le_ofReal (hquad _ _)).trans_eq ?_
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          · rw [iSup_eq_bot.mpr fun h ↦ (hsub h).elim]; exact bot_le
      _ = cu * lvl f j + cv * lvl g j := by
          dsimp only [lvl]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
          ring
  have hU_le (w : (Fin d → ℝ) → ℝ) : (volume U)⁻¹ * ∑' j, lvl w j ≤ eBMOSeminormSq w := by
    rw [eBMOSeminormSq_def]
    exact le_iSup_of_le U (le_iSup_of_le hUm (le_iSup_of_le hUsub (le_iSup_of_le hU0 le_rfl)))
  have hslice : (volume U)⁻¹ * ∑' j, lvl (f + g) j ≤
      cu * eBMOSeminormSq f + cv * eBMOSeminormSq g :=
    calc (volume U)⁻¹ * ∑' j, lvl (f + g) j
        ≤ (volume U)⁻¹ * ∑' j, (cu * lvl f j + cv * lvl g j) :=
          mul_le_mul_right
            (CompleteLattice.summable.tsum_le_tsum hlvl_le CompleteLattice.summable) _
      _ = cu * ((volume U)⁻¹ * ∑' j, lvl f j) + cv * ((volume U)⁻¹ * ∑' j, lvl g j) := by
          rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left, mul_add]; ring
      _ ≤ cu * eBMOSeminormSq f + cv * eBMOSeminormSq g :=
          add_le_add (mul_le_mul_right (hU_le f) _) (mul_le_mul_right (hU_le g) _)
  refine hslice.trans ((add_le_add (mul_le_mul_right (hsq_le f hfb u (by linarith)) _)
    (mul_le_mul_right (hsq_le g hgb v (by linarith)) _)).trans_eq ?_)
  dsimp only [cu, cv]; rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; have huv : ((u + v) / u) * u ^ 2 + ((u + v) / v) * v ^ 2 = (u + v) ^ 2 := by
    field_simp [hu.ne', hv.ne']
  rw [huv]; dsimp only [u, v]; ring

/-- Closure of `MemBMO` under pointwise addition. -/
theorem MemBMO.add {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : MemBMO f) (hg : MemBMO g) : MemBMO (f + g) := by
  rw [memBMO_iff]; refine ⟨(memBMO_iff.mp hf).1.add (memBMO_iff.mp hg).1, ?_⟩; rw [eBMOSeminorm_def]
  exact (ENNReal.rpow_le_rpow (eBMOSeminormSq_add_le_aux hf hg one_pos) (by norm_num)).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

/-- Triangle inequality for the dyadic product $\mathrm{BMO}$ seminorm on `MemBMO`. -/
theorem bmoSeminorm_add_le {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : MemBMO f) (hg : MemBMO g) :
    bmoSeminorm (f + g) ≤ bmoSeminorm f + bmoSeminorm g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hnn : 0 ≤ bmoSeminorm f + bmoSeminorm g + 2 * (ε / 2) := by
    linarith [bmoSeminorm_nonneg f, bmoSeminorm_nonneg g]
  have hsem : eBMOSeminorm (f + g) ≤
      ENNReal.ofReal (bmoSeminorm f + bmoSeminorm g + 2 * (ε / 2)) := by
    rw [eBMOSeminorm_def]
    refine (ENNReal.rpow_le_rpow (eBMOSeminormSq_add_le_aux hf hg (half_pos hε))
      (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hnn]
  have hle := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsem).trans_eq (ENNReal.toReal_ofReal hnn)
  rw [← bmoSeminorm_def] at hle; linarith

private lemma eBMOSeminormSq_eq_zero_of_coord_const {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (unitCube d) volume) (i₀ : Fin d)
    (hc : ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, (∀ i ≠ i₀, x i = y i) → f x = f y) :
    eBMOSeminormSq f = 0 := by
  classical
  refine eBMOSeminormSq_eq_zero_of_coeff_zero fun j m hm ↦ ?_
  have hmi₀ : m i₀ < 2 ^ (j i₀) := by simpa using mem_dyadicPosFinset.mp hm i₀
  let δ : ℝ := (2 : ℝ) ^ (-(((j i₀ + 1 : ℕ) : ℤ))); let v : Fin d → ℝ := Pi.single i₀ δ
  let g (x : Fin d → ℝ) : ℝ :=
    f x * ∏ i ∈ Finset.univ.erase i₀, dyadicHaar1D (j i : ℤ) (m i) (x i)
  let SL : Set (Fin d → ℝ) := {x ∈ unitCube d | x i₀ ∈ dyadicIntervalLeft (j i₀) (m i₀)}
  let SR : Set (Fin d → ℝ) := {x ∈ unitCube d | x i₀ ∈ dyadicIntervalRight (j i₀) (m i₀)}
  have hmeasS {I : Set ℝ} (hI : MeasurableSet I) : MeasurableSet {x ∈ unitCube d | x i₀ ∈ I} :=
    (measurableSet_unitCube d).inter (hI.preimage (measurable_pi_apply i₀))
  have hsub_Ico {a : ℕ} (ha : a < 2 ^ (j i₀ + 1)) :
      dyadicInterval1D ((j i₀ + 1 : ℕ) : ℤ) (a : ℤ) ⊆ Set.Ico 0 1 :=
    dyadicInterval1D_subset_Ico (by omega) (by exact_mod_cast ha)
  have hR_sub : dyadicIntervalRight (j i₀) (m i₀) ⊆ Set.Ico (0 : ℝ) 1 := by
    rw [dyadicIntervalRight_eq_odd, dyadicInterval1DOdd_def,
      show (j i₀ : ℤ) + 1 = ((j i₀ + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hsub_Ico (by rw [pow_succ]; linarith)
  have hL_sub : dyadicIntervalLeft (j i₀) (m i₀) ⊆ Set.Ico (0 : ℝ) 1 := by
    rw [dyadicIntervalLeft_eq_even, dyadicInterval1DEven_def,
      show (j i₀ : ℤ) + 1 = ((j i₀ + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hsub_Ico (by rw [pow_succ]; linarith)
  have hδeq : (2 : ℝ) ^ (-((j i₀ : ℤ) + 1)) = δ := by dsimp only [δ]; push_cast; rfl
  have hshift_mem (x : Fin d → ℝ) : x + v ∈ SR ↔ x ∈ SL := by
    constructor
    · rintro ⟨huc, hxR⟩
      rw [dyadicIntervalRight_eq_odd, dyadicInterval1DOdd_def, mem_dyadicInterval1D, hδeq] at hxR
      have hxL : x i₀ ∈ dyadicIntervalLeft (j i₀) (m i₀) := by
        rw [dyadicIntervalLeft_eq_even, dyadicInterval1DEven_def, mem_dyadicInterval1D, hδeq]
        simp only [Pi.add_apply, v, Pi.single_eq_same] at hxR; push_cast at hxR ⊢
        constructor <;> linarith
      exact ⟨mem_unitCube.mpr fun i ↦ if hi : i = i₀ then hi ▸ hL_sub hxL
        else by simpa [v, Pi.single_eq_of_ne hi] using mem_unitCube.mp huc i, hxL⟩
    · rintro ⟨huc, hxL⟩
      rw [dyadicIntervalLeft_eq_even, dyadicInterval1DEven_def, mem_dyadicInterval1D, hδeq] at hxL
      have hxR : (x + v) i₀ ∈ dyadicIntervalRight (j i₀) (m i₀) := by
        rw [dyadicIntervalRight_eq_odd, dyadicInterval1DOdd_def, mem_dyadicInterval1D, hδeq]
        simp only [Pi.add_apply, v, Pi.single_eq_same]; push_cast at hxL ⊢; constructor <;> linarith
      exact ⟨mem_unitCube.mpr fun i ↦ if hi : i = i₀ then hi ▸ hR_sub hxR
        else by simpa [v, Pi.single_eq_of_ne hi] using mem_unitCube.mp huc i, hxR⟩
  have hg_shift (x : Fin d → ℝ) (hxL : x ∈ SL) : g (x + v) = g x := by
    dsimp only [g]
    rw [hc (x + v) ((hshift_mem x).mpr hxL).1 x hxL.1 fun i hi ↦ by
      simp [v, Pi.single_eq_of_ne hi]]
    exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
      simp [v, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)])
  have hg_int : IntegrableOn g (unitCube d) volume := by
    refine hf.norm.mono' (hf.aestronglyMeasurable.mul (Finset.measurable_prod _ fun i _ ↦
      (by rw [dyadicHaar1D_def]; exact measurable_haar1D _ _ :
        Measurable (dyadicHaar1D (j i : ℤ) (m i))).comp
        (measurable_pi_apply i)).aestronglyMeasurable) ?_
    filter_upwards with x; change ‖g x‖ ≤ ‖f x‖; dsimp only [g]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    exact (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      rw [dyadicHaar1D_def]; exact abs_haar1D_le_one _ _ _) (abs_nonneg _)).trans_eq (mul_one _)
  have hintS (S : Set (Fin d → ℝ)) (hSm : MeasurableSet S) (hSub : S ⊆ unitCube d) :
      Integrable (S.indicator g) volume := (hg_int.mono_set hSub).integrable_indicator hSm
  have hsplit_fun (x : Fin d → ℝ) :
      (unitCube d).indicator (fun x ↦ f x * dyadicHaarFun (fun i ↦ (j i : ℤ)) m x) x =
        SL.indicator g x - SR.indicator g x := by
    by_cases hxu : x ∈ unitCube d
    · have hSL : SL.indicator g x =
          (dyadicIntervalLeft (j i₀) (m i₀)).indicator (1 : ℝ → ℝ) (x i₀) * g x := by
        by_cases hxL : x i₀ ∈ dyadicIntervalLeft (j i₀) (m i₀)
        · have hxSL : x ∈ SL := ⟨hxu, hxL⟩; simp [hxSL, hxL]
        · have hxSL : x ∉ SL := fun h ↦ hxL h.2; simp [hxSL, hxL]
      have hSR : SR.indicator g x =
          (dyadicIntervalRight (j i₀) (m i₀)).indicator (1 : ℝ → ℝ) (x i₀) * g x := by
        by_cases hxR : x i₀ ∈ dyadicIntervalRight (j i₀) (m i₀)
        · have hxSR : x ∈ SR := ⟨hxu, hxR⟩; simp [hxSR, hxR]
        · have hxSR : x ∉ SR := fun h ↦ hxR h.2; simp [hxSR, hxR]
      rw [Set.indicator_of_mem hxu, dyadicHaarFun_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), dyadicHaar1D_natCast,
        hSL, hSR, ← sub_mul]; dsimp only [g]; ring
    · simp [hxu, show x ∉ SL from fun h ↦ hxu h.1, show x ∉ SR from fun h ↦ hxu h.1]
  rw [haarCoeffPair_def, ← integral_indicator (measurableSet_unitCube d)]; simp_rw [hsplit_fun]
  rw [integral_sub (hintS SL (hmeasS (measurableSet_dyadicInterval1D _ _)) fun _ h ↦ h.1)
      (hintS SR (hmeasS (measurableSet_dyadicInterval1D _ _)) fun _ h ↦ h.1),
    ← integral_add_right_eq_self (SR.indicator g) v]
  have hcongr (x : Fin d → ℝ) : SR.indicator g (x + v) = SL.indicator g x := by
    by_cases hxL : x ∈ SL
    · rw [Set.indicator_of_mem ((hshift_mem x).mpr hxL), Set.indicator_of_mem hxL,
        hg_shift x hxL]
    · rw [Set.indicator_of_notMem (mt (hshift_mem x).mp hxL), Set.indicator_of_notMem hxL]
  simp_rw [hcongr]; exact sub_self _

/-- Any integrable function on $[0, 1)^d$ that is constant in one coordinate direction has
vanishing dyadic product $\mathrm{BMO}$ seminorm. -/
theorem bmoSeminorm_eq_zero_of_coord_const {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (unitCube d) volume) (i₀ : Fin d)
    (hc : ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, (∀ i ≠ i₀, x i = y i) → f x = f y) :
    bmoSeminorm f = 0 := by
  rw [bmoSeminorm_def, eBMOSeminorm_def, eBMOSeminormSq_eq_zero_of_coord_const hf i₀ hc]; norm_num

private lemma memBMO_and_bmoSeminorm_sum_eq_zero {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → (Fin d → ℝ) → ℝ)
    (hint : ∀ k ∈ s, IntegrableOn (f k) (unitCube d) volume)
    (hconst : ∀ k ∈ s, ∃ i₀ : Fin d,
      ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, (∀ i ≠ i₀, x i = y i) → f k x = f k y) :
    MemBMO (∑ k ∈ s, c k • f k) ∧ bmoSeminorm (∑ k ∈ s, c k • f k) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨memBMO_of_bound aestronglyMeasurable_zero le_rfl fun _ _ ↦ by simp, bmoSeminorm_zero d⟩
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨i₀, hci₀⟩ := hconst a (Finset.mem_insert_self a s')
    have hca_int : IntegrableOn (c a • f a) (unitCube d) volume :=
      (hint a (Finset.mem_insert_self a s')).smul (c a)
    have hca_const : ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
        (∀ i ≠ i₀, x i = y i) → (c a • f a) x = (c a • f a) y :=
      fun x hx y hy hxy ↦ by simp [hci₀ x hx y hy hxy]
    have hca_mem : MemBMO (c a • f a) := by
      rw [memBMO_iff, eBMOSeminorm_def, eBMOSeminormSq_eq_zero_of_coord_const hca_int i₀ hca_const]
      exact ⟨hca_int, by norm_num⟩
    obtain ⟨hs_mem, hs_zero⟩ := ih (fun k hk ↦ hint k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hconst k (Finset.mem_insert_of_mem hk))
    exact ⟨hca_mem.add hs_mem, le_antisymm ((bmoSeminorm_add_le hca_mem hs_mem).trans_eq
      (by rw [bmoSeminorm_eq_zero_of_coord_const hca_int i₀ hca_const, hs_zero, add_zero]))
      (bmoSeminorm_nonneg _)⟩

/-- Any finite linear combination of integrable functions on $[0, 1)^d$ each constant along at
least one coordinate direction has vanishing dyadic product $\mathrm{BMO}$ seminorm. -/
theorem bmoSeminorm_sum_eq_zero_of_coord_const {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → (Fin d → ℝ) → ℝ)
    (hint : ∀ k ∈ s, IntegrableOn (f k) (unitCube d) volume)
    (hconst : ∀ k ∈ s, ∃ i₀ : Fin d,
      ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, (∀ i ≠ i₀, x i = y i) → f k x = f k y) :
    bmoSeminorm (∑ k ∈ s, c k • f k) = 0 :=
  (memBMO_and_bmoSeminorm_sum_eq_zero s c f hint hconst).2

end Papers.arxiv_2301_06853
