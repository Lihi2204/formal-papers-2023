module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.GlivenkoCantelli
public import Papers.arxiv_2306_04278.IntensityFixedPoint
public import Papers.arxiv_2306_04278.RandomOrder

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Intensity Measure of the Recursive Separable Permuton

This module completes Sections 4.3 and 1.3.3 of Valentin Féray and Kelvin Rivera-Lopez, *The
permuton limit of random recursive separable permutations* (`arXiv:2306.04278`), built on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».map_recPhi_one_eq_betaFixedPt`:
  the law of `φ(1)` equals `betaFixedPt p`.
* `Papers.«arxiv-2306.04278».recIntensityMeasure_eq_betaFixedPt`,
  `Papers.«arxiv-2306.04278».recIntensityMeasure_eq_unitUniform_prod_betaFixedPt`:
  Proposition 4.5 (`prop:intensity_UXp`) decomposing `I μ^{rec}_p` as
  `(U, U X_p + (1 - U) X_{1-p})`.
* `Papers.«arxiv-2306.04278».map_val_betaFixedPt_eq_betaMeasure`:
  Lemma 4.6 (`lem:density_Xp`) identifying `betaFixedPt p` with `betaMeasure p (1 - p)`.
* `Papers.«arxiv-2306.04278».recIntensityMeasure_eq_map_betaMeasure`:
  Proposition 1.9 (`prop:intensity_beta`) expressing `I μ^{rec}_p` via independent Beta laws.
* `Papers.«arxiv-2306.04278».recIntensityDensity`,
  `Papers.«arxiv-2306.04278».recIntensityMeasure_eq_withDensity`,
  `Papers.«arxiv-2306.04278».recIntensityMeasure_absolutelyContinuous`:
  Corollary 1.10 (`corol:intensity_density`) establishing absolute continuity and the explicit
  integral density on `[0, 1]^2`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Distributional Splitting of `φ` and Proposition 4.5 -/

private lemma unitUniformMeasure_real_affine_preimage {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hdc : d + c ≤ 1) {S : Set ℝ} (hS : MeasurableSet S) :
    unitUniformMeasure.real ((fun y ↦ (y - d) / c) ⁻¹' S ∩ Set.Ioo d (d + c)) =
      c * unitUniformMeasure.real S := by
  let B : Set ℝ := (fun y ↦ (y - d) / c) ⁻¹' S ∩ Set.Ioo d (d + c)
  have hB_meas : MeasurableSet B := (hS.preimage (by fun_prop)).inter measurableSet_Ioo
  have hB_sub : B ⊆ Set.Icc d (d + c) := Set.inter_subset_right.trans Set.Ioo_subset_Icc_self
  have hpre : (fun x : ℝ ↦ c * x + d) ⁻¹' B = S ∩ Set.Ioo 0 1 := by
    ext x; simp only [B, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, add_sub_cancel_right]
    rw [mul_div_cancel_left₀ _ hc.ne']
    exact ⟨fun ⟨hx, _, _⟩ ↦ ⟨hx, by nlinarith, by nlinarith⟩,
      fun ⟨hx, _, _⟩ ↦ ⟨hx, by nlinarith, by nlinarith⟩⟩
  have hIoo : unitUniformMeasure (S ∩ Set.Ioo 0 1) = unitUniformMeasure S := by
    rw [unitUniformMeasure_def, Measure.restrict_apply (hS.inter measurableSet_Ioo),
      Set.inter_assoc, Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self,
      ← Measure.restrict_apply hS, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply hB_meas,
    Set.inter_eq_left.mpr (hB_sub.trans (Set.Icc_subset_Icc hd hdc)),
    ← Set.inter_eq_left.mpr hB_sub, ← Measure.restrict_apply hB_meas,
    ← smul_map_unitUniformMeasure_affine hc.le d, smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop) hB_meas, hpre, hIoo, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc.le, measureReal_def, unitUniformMeasure_def]

private lemma recFirstIdx_thinning_iff {u₁ u₂ : ℕ → ℝ} {x₁ y₁ x₂ y₂ : ℝ}
    {P : ℕ → Prop} {c : ℕ → ℕ}
    (hc_pos : ∀ j, 1 ≤ j → P j → 1 ≤ c j)
    (hc_mono : ∀ ⦃j₁ j₂⦄, 1 ≤ j₁ → P j₁ → 1 ≤ j₂ → P j₂ → j₁ < j₂ → c j₁ < c j₂)
    (hc_ex : ∀ m : ℕ, 1 ≤ m → ∃ j : ℕ, 1 ≤ j ∧ P j ∧ c j = m)
    (hmem : ∀ j, 1 ≤ j → (u₁ j ∈ recInterval x₁ y₁ ↔ P j ∧ u₂ (c j) ∈ recInterval x₂ y₂))
    (n : ℕ) : recFirstIdx u₁ x₁ y₁ = n ↔ 1 ≤ n ∧ P n ∧ recFirstIdx u₂ x₂ y₂ = c n := by
  refine ⟨fun hn ↦ ?_, fun ⟨hn1, hPn, hm⟩ ↦ ?_⟩
  · obtain ⟨hn1, hnu, hprev⟩ := (recFirstIdx_eq_coe_iff u₁ x₁ y₁ n).mp hn
    obtain ⟨hPn, hn2⟩ := (hmem n hn1).mp hnu
    refine ⟨hn1, hPn, (recFirstIdx_eq_coe_iff u₂ x₂ y₂ (c n)).mpr
      ⟨hc_pos n hn1 hPn, hn2, fun m' hm'1 hm'lt hm'mem ↦ ?_⟩⟩
    obtain ⟨k, hk1, hPk, hck⟩ := hc_ex m' hm'1
    have hkn : k < n := by
      by_contra hnk; rw [not_lt] at hnk
      rcases eq_or_lt_of_le hnk with rfl | hlt
      · omega
      · have := hc_mono hn1 hPn hk1 hPk hlt; omega
    exact hprev k hk1 hkn ((hmem k hk1).mpr ⟨hPk, hck ▸ hm'mem⟩)
  · obtain ⟨_, hm2, hmprev⟩ := (recFirstIdx_eq_coe_iff u₂ x₂ y₂ (c n)).mp hm
    refine (recFirstIdx_eq_coe_iff u₁ x₁ y₁ n).mpr ⟨hn1, (hmem n hn1).mpr ⟨hPn, hm2⟩, ?_⟩
    intro k hk1 hkn hkmem
    obtain ⟨hPk, hk2⟩ := (hmem k hk1).mp hkmem
    exact hmprev (c k) (hc_pos k hk1 hPk) (hc_mono hk1 hPk hn1 hPn hkn) hk2

private lemma recRel_thinning_iff {ω₁ ω₂ : ΩSeq} {x₁ y₁ x₂ y₂ : ℝ}
    {P : ℕ → Prop} {c : ℕ → ℕ} {flip : Bool}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1)
    (hxy₂ : x₂ < y₂) (hdir : if flip then y₁ < x₁ else x₁ < y₁)
    (hc_pos : ∀ j, 1 ≤ j → P j → 1 ≤ c j)
    (hc_mono : ∀ ⦃j₁ j₂⦄, 1 ≤ j₁ → P j₁ → 1 ≤ j₂ → P j₂ → j₁ < j₂ → c j₁ < c j₂)
    (hc_ex : ∀ m : ℕ, 1 ≤ m → ∃ j : ℕ, 1 ≤ j ∧ P j ∧ c j = m)
    (hmem : ∀ j, 1 ≤ j →
      (ω₁.1 j ∈ recInterval x₁ y₁ ↔ P j ∧ ω₂.1 (c j) ∈ recInterval x₂ y₂))
    (hsign : ∀ j, 1 ≤ j → P j → ω₁.2 j = xor flip (ω₂.2 (c j))) :
    recRel ω₁.1 ω₁.2 x₁ y₁ ↔ recRel ω₂.1 ω₂.2 x₂ y₂ := by
  have hidx := recFirstIdx_thinning_iff hc_pos hc_mono hc_ex hmem
  rw [recRel_def, recRel_def]; cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at hdir hsign
    refine ⟨fun ⟨_, _, n, hn, hd⟩ ↦ ?_, fun ⟨_, _, m, hm, hd⟩ ↦ ?_⟩
    · obtain ⟨hn1, hPn, hcn⟩ := (hidx n).mp hn
      rcases hd with ⟨_, ht⟩ | ⟨hgt, _⟩
      · exact ⟨hx₂, hy₂, c n, hcn, Or.inl ⟨hxy₂, (hsign n hn1 hPn) ▸ ht⟩⟩
      · exact absurd hdir hgt.asymm
    · obtain ⟨n, hn1, hPn, hcn⟩ := hc_ex m (recFirstIdx_eq_coe_iff _ _ _ _ |>.mp hm).1
      rcases hd with ⟨_, ht⟩ | ⟨hgt, _⟩
      · exact ⟨hx₁, hy₁, n, (hidx n).mpr ⟨hn1, hPn, hcn.symm ▸ hm⟩,
          Or.inl ⟨hdir, by rw [hsign n hn1 hPn, hcn, ht]⟩⟩
      · exact absurd hxy₂ hgt.asymm
  · simp only [↓reduceIte, Bool.true_xor] at hdir hsign
    refine ⟨fun ⟨_, _, n, hn, hd⟩ ↦ ?_, fun ⟨_, _, m, hm, hd⟩ ↦ ?_⟩
    · obtain ⟨hn1, hPn, hcn⟩ := (hidx n).mp hn
      rcases hd with ⟨hlt, _⟩ | ⟨_, hf⟩
      · exact absurd hdir hlt.asymm
      · rw [hsign n hn1 hPn, Bool.not_eq_false'] at hf
        exact ⟨hx₂, hy₂, c n, hcn, Or.inl ⟨hxy₂, hf⟩⟩
    · obtain ⟨n, hn1, hPn, hcn⟩ := hc_ex m (recFirstIdx_eq_coe_iff _ _ _ _ |>.mp hm).1
      rcases hd with ⟨_, ht⟩ | ⟨hgt, _⟩
      · exact ⟨hx₁, hy₁, n, (hidx n).mpr ⟨hn1, hPn, hcn.symm ▸ hm⟩,
          Or.inr ⟨hdir, by rw [hsign n hn1 hPn, hcn, ht]; rfl⟩⟩
      · exact absurd hxy₂ hgt.asymm

private lemma recPhi_split_eval {ω : ΩSeq} {u : ℝ} (SL' SR' : Set ℝ)
    (hae : {y | recRel ω.1 ω.2 y u} =ᵐ[unitUniformMeasure] (SL' ∪ SR' : Set ℝ))
    (hdisj : Disjoint SL' SR') (hSR' : MeasurableSet SR')
    {vL vR : ℝ} (hL : unitUniformMeasure.real SL' = vL)
    (hR : unitUniformMeasure.real SR' = vR) :
    recPhi ω.1 ω.2 u = vL + vR := by
  rw [recPhi_def, orderLevelFun_def]
  change unitUniformMeasure.real {y | recRel ω.1 ω.2 y u} = vL + vR
  rw [measureReal_def, measure_congr hae, measure_union hdisj hSR',
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, hL, hR]

private lemma recPhi_mergeSeq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {z : ℕ → Bool}
    (hcL : Tendsto (cL z) atTop atTop) (hcR : Tendsto (cR z) atTop atTop)
    {ωL ωR : ΩSeq} (hωL : ∀ m ≥ 1, ωL.1 m ∈ Set.Ioo (0 : ℝ) 1)
    (hωR : ∀ m ≥ 1, ωR.1 m ∈ Set.Ioo (0 : ℝ) 1) :
    recPhi (mergeSeq u z ωL ωR).1 (mergeSeq u z ωL ωR).2 u =
      u * recPhi ωL.1 ωL.2 1 + (1 - u) * recPhi ωR.1 ωR.2 1 := by
  let ω' := mergeSeq u z ωL ωR
  let C : Set ℝ := Set.range fun m : ℕ ↦ 1 - (1 - u) * ωR.1 (m + 1)
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hL_eq : ∀ y ∈ Set.Ioo 0 u, recRel ω'.1 ω'.2 y u ↔ recRel ωL.1 ωL.2 (y / u) 1 := fun y hy ↦ by
    have hy' : y / u ∈ Set.Ioo 0 1 := ⟨div_pos hy.1 hu.1, (div_lt_one hu.1).mpr hy.2⟩
    refine recRel_thinning_iff (flip := false) (P := fun j ↦ z j = true) (c := cL z)
      ⟨hy.1.le, (hy.2.trans hu.2).le⟩ ⟨hu.1.le, hu.2.le⟩ ⟨hy'.1.le, hy'.2.le⟩ ⟨zero_le_one, le_rfl⟩
      hy'.2 hy.2 (fun _ hj h ↦ one_le_countBool hj h)
      (fun _ _ hj₁ h₁ hj₂ h₂ h ↦ strictMonoOn_countBool true z ⟨hj₁, h₁⟩ ⟨hj₂, h₂⟩ h)
      (fun _ hm ↦ let ⟨j, hj, _⟩ := exists_unique_countBool_eq hcL hm; ⟨j, hj⟩) (fun j hj ↦ ?_)
      (fun j hj hzj ↦ by simp [ω', mergeSeq_def, show j ≠ 0 by omega, hzj])
    rw [recInterval_def, recInterval_def, min_eq_left hy.2.le, max_eq_right hy.2.le,
      min_eq_left hy'.2.le, max_eq_right hy'.2.le, Set.mem_Ioc, Set.mem_Ioc]
    simp only [ω', mergeSeq_def, splitSeq_fst_apply, show j ≠ 0 by omega, ↓reduceIte]
    cases hzj : z j
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
      exact fun ⟨_, hle⟩ ↦ by
        linarith [mul_lt_of_lt_one_right hu1 (hωR _ (one_le_countBool hj hzj)).2]
    · simp only [↓reduceIte, true_and]; rw [div_lt_iff₀ hu.1, mul_comm _ u]
      have hL1 := (hωL _ (one_le_countBool hj hzj)).2
      exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, hL1.le⟩, fun ⟨h1, _⟩ ↦ ⟨h1, (mul_lt_of_lt_one_right hu.1 hL1).le⟩⟩
  have hR_eq : ∀ y ∈ Set.Ioo u 1, y ∉ C →
      (recRel ω'.1 ω'.2 y u ↔ recRel ωR.1 ωR.2 ((1 - y) / (1 - u)) 1) := fun y hy hyC ↦ by
    have hy' : (1 - y) / (1 - u) ∈ Set.Ioo 0 1 :=
      ⟨div_pos (sub_pos.mpr hy.2) hu1, (div_lt_one hu1).mpr (by linarith [hy.1])⟩
    refine recRel_thinning_iff (flip := true) (P := fun j ↦ z j = false) (c := cR z)
      ⟨(hu.1.trans hy.1).le, hy.2.le⟩ ⟨hu.1.le, hu.2.le⟩ ⟨hy'.1.le, hy'.2.le⟩ ⟨zero_le_one, le_rfl⟩
      hy'.2 hy.1 (fun _ hj h ↦ one_le_countBool hj h)
      (fun _ _ hj₁ h₁ hj₂ h₂ h ↦ strictMonoOn_countBool false z ⟨hj₁, h₁⟩ ⟨hj₂, h₂⟩ h)
      (fun _ hm ↦ let ⟨j, hj, _⟩ := exists_unique_countBool_eq hcR hm; ⟨j, hj⟩) (fun j hj ↦ ?_)
      (fun j hj hzj ↦ by simp [ω', mergeSeq_def, show j ≠ 0 by omega, hzj])
    rw [recInterval_def, recInterval_def, min_eq_right hy.1.le, max_eq_left hy.1.le,
      min_eq_left hy'.2.le, max_eq_right hy'.2.le, Set.mem_Ioc, Set.mem_Ioc]
    simp only [ω', mergeSeq_def, splitSeq_fst_apply, show j ≠ 0 by omega, ↓reduceIte]
    cases hzj : z j
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      have hm1 := one_le_countBool hj hzj
      have hne : (1 - y) / (1 - u) ≠ ωR.1 (cR z j) := fun heq ↦ hyC ⟨cR z j - 1, by
        dsimp only; rw [Nat.sub_add_cancel hm1]; have := (div_eq_iff hu1.ne').mp heq; linarith⟩
      rw [div_lt_iff₀ hu1, mul_comm _ (1 - u)]
      have hR1 := (hωR _ hm1).2
      exact ⟨fun _ ↦ ⟨lt_of_le_of_ne (by linarith) fun h ↦
          hne (by rw [div_eq_iff hu1.ne']; linarith), hR1.le⟩,
        fun _ ↦ ⟨by linarith [mul_lt_of_lt_one_right hu1 hR1], by linarith⟩⟩
    · simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
      exact fun ⟨_, _⟩ ↦ by
        linarith [mul_lt_of_lt_one_right hu.1 (hωL _ (one_le_countBool hj hzj)).2]
  let SL : Set ℝ := {y' | recRel ωL.1 ωL.2 y' 1}
  let SR : Set ℝ := {y' | recRel ωR.1 ωR.2 y' 1}
  let SL' : Set ℝ := (fun y ↦ y / u) ⁻¹' SL ∩ Set.Ioo 0 u
  let SR' : Set ℝ := (fun y ↦ (1 - y) / (1 - u)) ⁻¹' SR ∩ Set.Ioo u 1
  have hC_null : unitUniformMeasure C = 0 := by
    rw [unitUniformMeasure_def]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
      ((Set.countable_range _).measure_zero volume)) bot_le
  have hae_eq : {y | recRel ω'.1 ω'.2 y u} =ᵐ[unitUniformMeasure] (SL' ∪ SR' : Set ℝ) := by
    filter_upwards [ae_mem_Icc_unitUniformMeasure, ae_unitUniformMeasure_ne 0,
      ae_unitUniformMeasure_ne u, ae_unitUniformMeasure_ne 1,
      ae_iff.mpr (by simpa using hC_null : unitUniformMeasure {y | ¬ y ∉ C} = 0)]
      with y hy hy0 hyu hy1 hyC
    rcases lt_or_gt_of_ne hyu with hlt | hgt
    · have hyL : y ∈ Set.Ioo 0 u := ⟨lt_of_le_of_ne hy.1 hy0.symm, hlt⟩
      simpa [SL, SL', SR', show y ∉ SR' from fun h ↦ hlt.not_ge h.2.1.le, hyL] using hL_eq y hyL
    · have hyR : y ∈ Set.Ioo u 1 := ⟨hgt, lt_of_le_of_ne hy.2 hy1⟩
      simpa [SR, SR', SL', show y ∉ SL' from fun h ↦ hgt.not_ge h.2.2.le, hyR] using hR_eq y hyR hyC
  have hSL_m : MeasurableSet SL :=
    (measurableSet_recRel ωL.1 ωL.2).preimage (measurable_id.prodMk measurable_const)
  have hSR_m : MeasurableSet SR :=
    (measurableSet_recRel ωR.1 ωR.2).preimage (measurable_id.prodMk measurable_const)
  have hSR_real : unitUniformMeasure.real SR' = (1 - u) * unitUniformMeasure.real SR := by
    let SR_f : Set ℝ := (fun x : ℝ ↦ 1 - x) ⁻¹' SR
    have hSR'_eq : SR' = (fun y ↦ (y - u) / (1 - u)) ⁻¹' SR_f ∩ Set.Ioo u (u + (1 - u)) := by
      ext y; have heq : 1 - (y - u) / (1 - u) = (1 - y) / (1 - u) := by field_simp [hu1.ne']; ring
      simp only [SR', SR_f, Set.mem_inter_iff, Set.mem_preimage, add_sub_cancel, heq]
    have hflip : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
    have hSRf_m : MeasurableSet SR_f := hSR_m.preimage hflip
    have h1 := unitUniformMeasure_real_affine_preimage hu1 hu.1.le (by linarith) hSRf_m
    have hfl : unitUniformMeasure SR_f = unitUniformMeasure SR := by
      dsimp only [SR_f]
      rw [← Measure.map_apply hflip hSR_m, Permuton.unitUniformMeasure_map_one_sub]
    simp only [measureReal_def, hfl] at h1; rwa [← hSR'_eq, ← measureReal_def] at h1
  have hSL_real : unitUniformMeasure.real SL' = u * unitUniformMeasure.real SL := by
    simpa [zero_add] using unitUniformMeasure_real_affine_preimage hu.1 le_rfl
      (by linarith [hu.2]) hSL_m
  rw [recPhi_split_eval SL' SR' hae_eq (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2.not_gt h2.2.1)
    ((hSR_m.preimage (by fun_prop)).inter measurableSet_Ioo) hSL_real hSR_real]
  dsimp only [SL, SR]; simp only [recPhi_def, orderLevelFun_def]

private lemma recPhi_prependSeq_tailSplitSeq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (b : Bool)
    {z : ℕ → Bool} (hcR : Tendsto (cR z) atTop atTop) {ωL ωR : ΩSeq}
    (hωL : ∀ m ≥ 1, ωL.1 m ∈ Set.Ioo (0 : ℝ) 1)
    (hωR : ∀ m ≥ 1, ωR.1 m ∈ Set.Ioo (0 : ℝ) 1) :
    recPhi (prependSeq u b (tailSplitSeq u z ωL ωR)).1
        (prependSeq u b (tailSplitSeq u z ωL ωR)).2 1 =
      (if b then u else 0) + (1 - u) * recPhi ωR.1 ωR.2 1 := by
  let ωt := tailSplitSeq u z ωL ωR
  let ω'' := prependSeq u b ωt
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hL_eq : ∀ y ∈ Set.Ioo 0 u, recRel ω''.1 ω''.2 y 1 ↔ b = true := fun y hy ↦ by
    have hidx : recFirstIdx ω''.1 y 1 = 1 := (recFirstIdx_eq_coe_iff _ _ _ _).mpr ⟨le_rfl, by
      rw [recInterval_def, min_eq_left (hy.2.trans hu.2).le, max_eq_right (hy.2.trans hu.2).le,
        Set.mem_Ioc]
      simp only [ω'', prependSeq_fst_apply, one_ne_zero, ↓reduceIte]
      exact ⟨hy.2, hu.2.le⟩, fun _ _ hlt ↦ absurd hlt (by omega)⟩
    rw [recRel_def]
    refine ⟨fun ⟨_, _, n, hn, hdir⟩ ↦ ?_, fun hb ↦ ⟨⟨hy.1.le, (hy.2.trans hu.2).le⟩,
      ⟨zero_le_one, le_rfl⟩, 1, hidx, Or.inl ⟨hy.2.trans hu.2, by simpa [ω''] using hb⟩⟩⟩
    rcases hdir with ⟨_, ht⟩ | ⟨hgt, _⟩
    · have hn1 : n = 1 := (ENat.natCast_inj.mp (hidx.symm.trans hn)).symm
      subst hn1; simpa [ω''] using ht
    · exact absurd (hy.2.trans hu.2) hgt.asymm
  have hR_eq : ∀ y ∈ Set.Ioo u 1,
      recRel ω''.1 ω''.2 y 1 ↔ recRel ωR.1 ωR.2 ((y - u) / (1 - u)) 1 := fun y hy ↦ by
    have hy' : (y - u) / (1 - u) ∈ Set.Ioo 0 1 :=
      ⟨div_pos (sub_pos.mpr hy.1) hu1, (div_lt_one hu1).mpr (by linarith [hy.2])⟩
    refine recRel_thinning_iff (flip := false)
      (P := fun j ↦ 2 ≤ j ∧ z (j - 1) = false) (c := fun j ↦ cR z (j - 1))
      ⟨(hu.1.trans hy.1).le, hy.2.le⟩ ⟨zero_le_one, le_rfl⟩
      ⟨hy'.1.le, hy'.2.le⟩ ⟨zero_le_one, le_rfl⟩
      hy'.2 hy.2 (fun _ _ h ↦ one_le_countBool (by omega) h.2)
      (fun _ _ _ hj₁ _ hj₂ h ↦
        strictMonoOn_countBool false z ⟨by omega, hj₁.2⟩ ⟨by omega, hj₂.2⟩ (by omega))
      (fun _ hm ↦ let ⟨k, ⟨hk1, hzk, hck⟩, _⟩ := exists_unique_countBool_eq hcR hm
        ⟨k + 1, by omega, ⟨by omega, by simpa using hzk⟩, by simpa using hck⟩)
      (fun j hj ↦ ?_) (fun j _ ⟨_, hzj⟩ ↦ by
        simp [ω'', ωt, tailSplitSeq_def, show j ≠ 0 by omega, show j ≠ 1 by omega,
          show j - 1 ≠ 0 by omega, hzj])
    rw [recInterval_def, recInterval_def, min_eq_left hy.2.le, max_eq_right hy.2.le,
      min_eq_left hy'.2.le, max_eq_right hy'.2.le, Set.mem_Ioc, Set.mem_Ioc]
    by_cases hj1 : j = 1
    · subst hj1; simp only [ω'', prependSeq_fst_apply, one_ne_zero, ↓reduceIte,
        show ¬ (2 ≤ (1 : ℕ)) by omega, false_and, iff_false]
      exact fun ⟨hlt, _⟩ ↦ absurd hy.1 hlt.asymm
    · have hj2 : 2 ≤ j := by omega
      simp only [ω'', prependSeq_fst_apply, ωt, tailSplitSeq_def, splitSeq_fst_apply,
        show j ≠ 0 by omega, hj1, show j - 1 ≠ 0 by omega, ↓reduceIte]
      cases hzj : z (j - 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, hj2, true_and]
        rw [div_lt_iff₀ hu1, mul_comm _ (1 - u)]
        have hR1 := (hωR _ (one_le_countBool (by omega) hzj)).2
        exact ⟨fun _ ↦ ⟨by linarith, hR1.le⟩,
          fun _ ↦ ⟨by linarith, by linarith [mul_lt_of_lt_one_right hu1 hR1]⟩⟩
      · simp only [↓reduceIte, hj2, Bool.true_eq_false, false_and, true_and, iff_false]
        exact fun ⟨_, _⟩ ↦ by
          linarith [mul_lt_of_lt_one_right hu.1 (hωL _ (one_le_countBool (by omega) hzj)).2, hy.1]
  let SR : Set ℝ := {y' | recRel ωR.1 ωR.2 y' 1}
  let SL' : Set ℝ := if b then Set.Ioo 0 u else ∅
  let SR' : Set ℝ := (fun y ↦ (y - u) / (1 - u)) ⁻¹' SR ∩ Set.Ioo u 1
  have hae_eq : {y | recRel ω''.1 ω''.2 y 1} =ᵐ[unitUniformMeasure] (SL' ∪ SR' : Set ℝ) := by
    filter_upwards [ae_mem_Icc_unitUniformMeasure, ae_unitUniformMeasure_ne 0,
      ae_unitUniformMeasure_ne u, ae_unitUniformMeasure_ne 1] with y hy hy0 hyu hy1
    rcases lt_or_gt_of_ne hyu with hlt | hgt
    · have hyL : y ∈ Set.Ioo 0 u := ⟨lt_of_le_of_ne hy.1 hy0.symm, hlt⟩
      cases b <;> simpa [SL', show y ∉ SR' from fun h ↦ hlt.not_ge h.2.1.le, hyL] using hL_eq y hyL
    · have hyR : y ∈ Set.Ioo u 1 := ⟨hgt, lt_of_le_of_ne hy.2 hy1⟩
      have hnotL : y ∉ SL' := by cases b <;> simp [SL', hgt.not_gt]
      simpa [SR', SR, hnotL, hyR] using hR_eq y hyR
  have hSR_m : MeasurableSet SR :=
    (measurableSet_recRel ωR.1 ωR.2).preimage (measurable_id.prodMk measurable_const)
  have hSL_real : unitUniformMeasure.real SL' = if b then u else 0 := by
    cases b
    · simp [SL']
    · simp only [SL', ↓reduceIte, measureReal_def, unitUniformMeasure_def,
        Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hu.2.le)),
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu.1.le]
  have hSR_real : unitUniformMeasure.real SR' = (1 - u) * unitUniformMeasure.real SR := by
    simpa [add_sub_cancel] using unitUniformMeasure_real_affine_preimage hu1 hu.1.le
      (by linarith) hSR_m
  rw [recPhi_split_eval SL' SR' hae_eq (Set.disjoint_left.mpr fun y h1 h2 ↦ by
      cases b <;> simp_all [SL']; linarith [h1.2, h2.2.1])
    ((hSR_m.preimage (by fun_prop)).inter measurableSet_Ioo) hSL_real hSR_real]
  dsimp only [SR]; simp only [recPhi_def, orderLevelFun_def]

private lemma ae_mem_Ioo_recProbMeasure (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p), ∀ m ≥ 1, ω.1 m ∈ Set.Ioo (0 : ℝ) 1 :=
  (ae_goodEvent p).mono fun _ hω m hm ↦ ((goodEvent_def _).mp hω).1 m hm

private lemma coe_projIcc_recPhi (ω : ΩSeq) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one (recPhi ω.1 ω.2 1) : ℝ) = recPhi ω.1 ω.2 1 := by
  simp [Set.projIcc_of_mem zero_le_one (recPhi_mem_Icc _ _ 1)]

/-- Law of `φ(1)` (projected to `I`) equals the unique fixed point `betaFixedPt p` of
`betaGlueLaw p`. -/
theorem map_recPhi_one_eq_betaFixedPt (p : unitInterval) :
    (recProbMeasure p).map (fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (recPhi ω.1 ω.2 1)) =
      ((betaFixedPt p : ProbabilityMeasure I) : Measure I) := by
  let g₀ : ΩSeq → I := fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (recPhi ω.1 ω.2 1)
  have hg₀ : Measurable g₀ := continuous_projIcc.measurable.comp (measurable_recPhi_apply 1)
  let law : Measure I := (recProbMeasure p).map g₀
  have hlaw_prob : IsProbabilityMeasure law :=
    (Measure.isProbabilityMeasure_map_iff hg₀.aemeasurable).mpr inferInstance
  let ν : TauCeti.WassersteinSpace 1 I := TauCeti.WassersteinSpace.mk law.toProbabilityMeasure
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : I) isCompact_univ.isBounded
      (Eventually.of_forall fun _ ↦ Set.mem_univ _))
  have hν_coe : ((ν : ProbabilityMeasure I) : Measure I) = law := by
    dsimp only [ν]; rw [TauCeti.WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure]
  suffices hfix : betaGlueLaw p ν = ν by
    rw [← (existsUnique_betaGlueLaw p).unique hfix (betaFixedPt_isFixedPt p), hν_coe]
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_betaGlueLaw, hν_coe]
  let μBV : Measure (Bool × I) := (bernoulliMeasure true false p).prod (volume : Measure I)
  let μUSeq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure
  let μAll := μBV.prod (μUSeq.prod ((recProbMeasure p).prod (recProbMeasure p)))
  let Split : (Bool × I) × ((ℕ → ℝ) × (ΩSeq × ΩSeq)) → (Bool × I) × ΩSeq := fun q ↦
    (q.1, tailSplitSeq (q.1.2 : ℝ) (zOf (q.1.2 : ℝ) q.2.1) q.2.2.1 q.2.2.2)
  let G : (Bool × I) × ((ℕ → ℝ) × (ΩSeq × ΩSeq)) → I :=
    fun q ↦ g₀ (prependSeq (q.1.2 : ℝ) q.1.1 (Split q).2)
  have hSplit_eq : Split = fun q ↦ (q.1, splitSeq (fun x ↦ (q.1.2 : ℝ) * x)
      (fun x ↦ (q.1.2 : ℝ) + (1 - (q.1.2 : ℝ)) * x) _root_.id
      (zOf (q.1.2 : ℝ) q.2.1) q.2.2.1 q.2.2.2) :=
    funext fun q ↦ congrArg (q.1, ·) (tailSplitSeq_def _ _ _ _)
  have hSplit_meas : Measurable Split := by
    rw [hSplit_eq]
    exact measurable_fst.prodMk ((measurable_splitSeq (fL := fun u x ↦ u * x)
      (fR := fun u x ↦ u + (1 - u) * x) (by fun_prop) (by fun_prop) _root_.id).comp
      (((continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_zOf.comp ((continuous_subtype_val.measurable.comp
          (measurable_snd.comp measurable_fst)).prodMk
          (measurable_fst.comp measurable_snd)))).prodMk
        (measurable_snd.comp measurable_snd)))
  have hLHS : μAll.map G = law := by
    have hm1 : Measurable (fun bv : Bool × I ↦ ((bv.2 : ℝ), bv.1)) :=
      (continuous_subtype_val.measurable.comp measurable_snd).prodMk measurable_fst
    have hbv : μBV.map (fun bv : Bool × I ↦ ((bv.2 : ℝ), bv.1)) =
        unitUniformMeasure.prod (bernoulliMeasure true false p) := by
      rw [show (fun bv : Bool × I ↦ ((bv.2 : ℝ), bv.1)) =
          Prod.swap ∘ Prod.map (_root_.id : Bool → Bool) Subtype.val from rfl,
        ← Measure.map_map measurable_swap (measurable_id.prodMap continuous_subtype_val.measurable),
        ← Measure.map_prod_map _ _ measurable_id continuous_subtype_val.measurable,
        Measure.map_id, unitInterval.measurePreserving_coe.map_eq, ← unitUniformMeasure_def,
        Measure.prod_swap]
    have hm_sw : Measurable (Prod.map (fun bv : Bool × I ↦ ((bv.2 : ℝ), bv.1))
        (_root_.id : ΩSeq → ΩSeq)) := hm1.prodMap measurable_id
    have h1 := Measure.map_map (μ := μBV.prod (recProbMeasure p))
      (hg₀.comp measurable_prependSeq) hm_sw
    rw [← Measure.map_prod_map _ _ hm1 measurable_id, Measure.map_id, hbv,
      ← Measure.map_map hg₀ measurable_prependSeq, map_prependSeq_eq_recProbMeasure p] at h1
    let g_pre : (Bool × I) × ΩSeq → I := fun q ↦ g₀ (prependSeq (q.1.2 : ℝ) q.1.1 q.2)
    have hg_pre : Measurable g_pre :=
      hg₀.comp (measurable_prependSeq.comp (((continuous_subtype_val.measurable.comp
        (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd))
    rw [show G = g_pre ∘ Split from rfl, ← Measure.map_map hg_pre hSplit_meas,
      show μAll.map Split = μBV.prod (recProbMeasure p) from by
        rw [hSplit_eq]
        exact map_prod_zOf_splitSeq μBV Prod.snd measurable_snd (q := p)
          (fL := fun u x ↦ u * x) (fR := fun u x ↦ u + (1 - u) * x) (by fun_prop) (by fun_prop)
          _root_.id unitUniformMeasure_split Measure.map_id,
      show g_pre = (g₀ ∘ fun q : (ℝ × Bool) × ΩSeq ↦ prependSeq q.1.1 q.1.2 q.2) ∘
          Prod.map (fun bv : Bool × I ↦ ((bv.2 : ℝ), bv.1)) (_root_.id : ΩSeq → ΩSeq) from rfl,
      ← h1]
  have hae_G : G =ᵐ[μAll] fun q ↦ betaGlueFun q.1.1 q.1.2 (g₀ q.2.2.2) := by
    have hv_ae : ∀ᵐ bv : Bool × I ∂μBV, (bv.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioo_unitInterval
    have hωL_ae : ∀ᵐ q ∂μAll, ∀ m ≥ 1, q.2.2.1.1 m ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioo_recProbMeasure p)))
    have hωR_ae : ∀ᵐ q ∂μAll, ∀ m ≥ 1, q.2.2.2.1 m ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae (ae_mem_Ioo_recProbMeasure p)))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv_ae,
      ae_tendsto_cL_cR_zOf μBV Prod.snd measurable_snd hv_ae (p := p) (q := p), hωL_ae, hωR_ae]
      with q hqv ⟨_, hqcR⟩ hωL hωR
    apply Subtype.ext; dsimp only [G, Split, g₀]
    rw [coe_projIcc_recPhi, recPhi_prependSeq_tailSplitSeq hqv q.1.1 hqcR hωL hωR, coe_betaGlueFun,
      coe_projIcc_recPhi]
  have hRHS : μAll.map (fun q ↦ betaGlueFun q.1.1 q.1.2 (g₀ q.2.2.2)) =
      (μBV.prod law).map (fun q ↦ betaGlueFun q.1.1 q.1.2 q.2) := by
    have hm_t : Measurable (fun t : (ℕ → ℝ) × (ΩSeq × ΩSeq) ↦ g₀ t.2.2) :=
      hg₀.comp (measurable_snd.comp measurable_snd)
    have hm : (μUSeq.prod ((recProbMeasure p).prod (recProbMeasure p))).map
        (fun t ↦ g₀ t.2.2) = law := by
      change Measure.map ((g₀ ∘ Prod.snd) ∘ Prod.snd) _ = law
      rw [← Measure.map_map (hg₀.comp measurable_snd) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, ← Measure.map_map hg₀ measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
    change Measure.map ((fun r : (Bool × I) × I ↦ betaGlueFun r.1.1 r.1.2 r.2) ∘
      Prod.map _root_.id (fun t : (ℕ → ℝ) × (ΩSeq × ΩSeq) ↦ g₀ t.2.2)) μAll = _
    rw [← Measure.map_map measurable_betaGlueFun (measurable_id.prodMap hm_t),
      ← Measure.map_prod_map _ _ measurable_id hm_t, Measure.map_id, hm]
  exact ((Measure.map_congr hae_G).trans hRHS).symm.trans hLHS

/-- **Proposition 4.5 (`prop:intensity_UXp`)**: `I μ^{rec}_p` is the law of
`(U, U X_p + (1 - U) X'_{1-p})` for independent `U ~ Unif([0, 1])`, `X_p ~ betaFixedPt p`,
`X'_{1-p} ~ betaFixedPt (1 - p)`. -/
theorem recIntensityMeasure_eq_betaFixedPt (p : unitInterval) :
    recIntensityMeasure p =
      ((volume : Measure I).prod
        (((betaFixedPt p : ProbabilityMeasure I) : Measure I).prod
          ((betaFixedPt (σ p) : ProbabilityMeasure I) : Measure I))).map
        fun q ↦ ((q.1 : ℝ), (q.1 : ℝ) * (q.2.1 : ℝ) + (1 - (q.1 : ℝ)) * (q.2.2 : ℝ)) := by
  let g₀ : ΩSeq → I := fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (recPhi ω.1 ω.2 1)
  have hg₀ : Measurable g₀ := continuous_projIcc.measurable.comp (measurable_recPhi_apply 1)
  let μUSeq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure
  let μAll :=
    (volume : Measure I).prod (μUSeq.prod ((recProbMeasure p).prod (recProbMeasure (σ p))))
  let M : I × ((ℕ → ℝ) × (ΩSeq × ΩSeq)) → I × ΩSeq := fun q ↦
    (q.1, mergeSeq (q.1 : ℝ) (zOf (q.1 : ℝ) q.2.1) q.2.2.1 q.2.2.2)
  have hM_eq : M = fun q ↦ (q.1, splitSeq (fun x ↦ (q.1 : ℝ) * x)
      (fun x ↦ 1 - (1 - (q.1 : ℝ)) * x) Bool.not (zOf (q.1 : ℝ) q.2.1) q.2.2.1 q.2.2.2) :=
    funext fun q ↦ congrArg (q.1, ·) (mergeSeq_def _ _ _ _)
  have hM_meas : Measurable M := by
    rw [hM_eq]
    exact measurable_fst.prodMk ((measurable_splitSeq (fL := fun u x ↦ u * x)
      (fR := fun u x ↦ 1 - (1 - u) * x) (by fun_prop) (by fun_prop) Bool.not).comp
      (((continuous_subtype_val.measurable.comp measurable_fst).prodMk
        (measurable_zOf.comp ((continuous_subtype_val.measurable.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd)))).prodMk (measurable_snd.comp measurable_snd)))
  have hLHS : μAll.map (fun q ↦ ((q.1 : ℝ), recPhi (M q).2.1 (M q).2.2 (q.1 : ℝ))) =
      recIntensityMeasure p := by
    have hΦ_meas : Measurable (fun q : I × ΩSeq ↦ ((q.1 : ℝ), recPhi q.2.1 q.2.2 (q.1 : ℝ))) :=
      (continuous_subtype_val.measurable.comp measurable_fst).prodMk
        (measurable_recPhi_joint.comp (measurable_snd.prodMk
          (continuous_subtype_val.measurable.comp measurable_fst)))
    have hm_sw : Measurable (fun q : I × ΩSeq ↦ (q.2, (q.1 : ℝ))) :=
      measurable_snd.prodMk (continuous_subtype_val.measurable.comp measurable_fst)
    have hsw : ((volume : Measure I).prod (recProbMeasure p)).map
        (fun q : I × ΩSeq ↦ (q.2, (q.1 : ℝ))) = (recProbMeasure p).prod unitUniformMeasure := by
      rw [show (fun q : I × ΩSeq ↦ (q.2, (q.1 : ℝ))) =
          Prod.swap ∘ Prod.map Subtype.val (_root_.id : ΩSeq → ΩSeq) from rfl,
        ← Measure.map_map measurable_swap (continuous_subtype_val.measurable.prodMap measurable_id),
        ← Measure.map_prod_map _ _ continuous_subtype_val.measurable measurable_id,
        Measure.map_id, unitInterval.measurePreserving_coe.map_eq, ← unitUniformMeasure_def,
        Measure.prod_swap]
    rw [show (fun q : I × ((ℕ → ℝ) × (ΩSeq × ΩSeq)) ↦
          ((q.1 : ℝ), recPhi (M q).2.1 (M q).2.2 (q.1 : ℝ))) =
        (fun q : I × ΩSeq ↦ ((q.1 : ℝ), recPhi q.2.1 q.2.2 (q.1 : ℝ))) ∘ M from rfl,
      ← Measure.map_map hΦ_meas hM_meas, show μAll.map M = (volume : Measure I).prod
        (recProbMeasure p) from by
        rw [hM_eq]
        exact map_prod_zOf_splitSeq (volume : Measure I) _root_.id measurable_id
          (fL := fun u x ↦ u * x) (fR := fun u x ↦ 1 - (1 - u) * x) (by fun_prop) (by fun_prop)
          Bool.not unitUniformMeasure_split_rev (map_not_bernoulliMeasure p),
      show (fun q : I × ΩSeq ↦ ((q.1 : ℝ), recPhi q.2.1 q.2.2 (q.1 : ℝ))) =
        (fun q : ΩSeq × ℝ ↦ (q.2, recPhi q.1.1 q.1.2 q.2)) ∘
          (fun q : I × ΩSeq ↦ (q.2, (q.1 : ℝ))) from rfl,
      ← Measure.map_map (measurable_snd.prodMk measurable_recPhi_joint) hm_sw,
      hsw, ← recIntensityMeasure_eq_map_pair_recPhi]
  have hae_M : (fun q : I × ((ℕ → ℝ) × (ΩSeq × ΩSeq)) ↦
        ((q.1 : ℝ), recPhi (M q).2.1 (M q).2.2 (q.1 : ℝ))) =ᵐ[μAll]
      fun q ↦ ((q.1 : ℝ), (q.1 : ℝ) * (g₀ q.2.2.1 : ℝ) + (1 - (q.1 : ℝ)) * (g₀ q.2.2.2 : ℝ)) := by
    have hωL_ae : ∀ᵐ q ∂μAll, ∀ m ≥ 1, q.2.2.1.1 m ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioo_recProbMeasure p)))
    have hωR_ae : ∀ᵐ q ∂μAll, ∀ m ≥ 1, q.2.2.2.1 m ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae (ae_mem_Ioo_recProbMeasure (σ p))))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_Ioo_unitInterval,
      ae_tendsto_cL_cR_zOf (volume : Measure I) _root_.id measurable_id
        ae_mem_Ioo_unitInterval (p := p) (q := σ p), hωL_ae, hωR_ae]
      with q hqu ⟨hqcL, hqcR⟩ hωL hωR
    dsimp only [id_eq] at hqcL hqcR; dsimp only [M, g₀]
    rw [recPhi_mergeSeq hqu hqcL hqcR hωL hωR, coe_projIcc_recPhi, coe_projIcc_recPhi]
  have hm_pair : Measurable (fun t : (ℕ → ℝ) × (ΩSeq × ΩSeq) ↦ (g₀ t.2.1, g₀ t.2.2)) :=
    (hg₀.comp (measurable_fst.comp measurable_snd)).prodMk
      (hg₀.comp (measurable_snd.comp measurable_snd))
  have hsnd : (μUSeq.prod ((recProbMeasure p).prod (recProbMeasure (σ p)))).map
      (fun t ↦ (g₀ t.2.1, g₀ t.2.2)) =
      ((betaFixedPt p : ProbabilityMeasure I) : Measure I).prod
        ((betaFixedPt (σ p) : ProbabilityMeasure I) : Measure I) := by
    rw [show (fun t : (ℕ → ℝ) × (ΩSeq × ΩSeq) ↦ (g₀ t.2.1, g₀ t.2.2)) =
        Prod.map g₀ g₀ ∘ Prod.snd from rfl,
      ← Measure.map_map (hg₀.prodMap hg₀) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, ← Measure.map_prod_map _ _ hg₀ hg₀,
      map_recPhi_one_eq_betaFixedPt p, map_recPhi_one_eq_betaFixedPt (σ p)]
  rw [← hLHS, Measure.map_congr hae_M,
    show (fun q : I × ((ℕ → ℝ) × (ΩSeq × ΩSeq)) ↦
      ((q.1 : ℝ), (q.1 : ℝ) * (g₀ q.2.2.1 : ℝ) + (1 - (q.1 : ℝ)) * (g₀ q.2.2.2 : ℝ))) =
      (fun q : I × (I × I) ↦ ((q.1 : ℝ), (q.1 : ℝ) * (q.2.1 : ℝ) + (1 - (q.1 : ℝ)) * (q.2.2 : ℝ)))
      ∘ Prod.map (_root_.id : I → I) (fun t ↦ (g₀ t.2.1, g₀ t.2.2)) from rfl,
    ← Measure.map_map (by fun_prop) (measurable_id.prodMap hm_pair),
    ← Measure.map_prod_map _ _ measurable_id hm_pair, Measure.map_id, hsnd]

/-- **Proposition 4.5 (`prop:intensity_UXp`)**, pushed to `(ℝ × ℝ) × ℝ`. -/
theorem recIntensityMeasure_eq_unitUniform_prod_betaFixedPt (p : unitInterval) :
    recIntensityMeasure p =
      ((unitUniformMeasure.prod
          (((betaFixedPt p : ProbabilityMeasure I) : Measure I).map Subtype.val)).prod
        (((betaFixedPt (σ p) : ProbabilityMeasure I) : Measure I).map Subtype.val)).map
        fun q ↦ (q.1.1, q.1.1 * q.1.2 + (1 - q.1.1) * q.2) := by
  let μ₁ := ((betaFixedPt p : ProbabilityMeasure I) : Measure I)
  let μ₂ := ((betaFixedPt (σ p) : ProbabilityMeasure I) : Measure I)
  let τ := (unitUniformMeasure.prod (μ₁.map Subtype.val)).prod (μ₂.map Subtype.val)
  have hassoc : ((volume : Measure I).prod (μ₁.prod μ₂)).map
      (fun q : I × (I × I) ↦ (((q.1 : ℝ), (q.2.1 : ℝ)), (q.2.2 : ℝ))) = τ := by
    have h1 := congrArg (Measure.map (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ)).symm)
      (by rw [Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ continuous_subtype_val.measurable
            (continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable),
          ← Measure.map_prod_map _ _ continuous_subtype_val.measurable
            continuous_subtype_val.measurable,
          unitInterval.measurePreserving_coe.map_eq, ← unitUniformMeasure_def] :
        ((volume : Measure I).prod (μ₁.prod μ₂)).map (Prod.map (Subtype.val : I → ℝ)
          (Prod.map (Subtype.val : I → ℝ) (Subtype.val : I → ℝ))) =
          τ.map MeasurableEquiv.prodAssoc)
    rwa [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (by fun_prop),
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id] at h1
  dsimp only [τ] at hassoc
  rw [recIntensityMeasure_eq_betaFixedPt p, ← hassoc, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-! ### 2. Explicit Beta Density of `betaFixedPt p` (Lemma 4.6) -/

private lemma lintegral_Ioo_affine {c : ℝ} (hc : 0 < c) (d : ℝ) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ v in Set.Ioo (0 : ℝ) 1, h (c * v + d) =
      (ENNReal.ofReal c)⁻¹ * ∫⁻ u in Set.Ioo d (d + c), h u := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc, ← unitUniformMeasure_def,
    ← lintegral_map hh (by fun_prop)]
  have heq : volume.restrict (Set.Ioo d (d + c)) =
      ENNReal.ofReal c • unitUniformMeasure.map (fun v ↦ c * v + d) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (smul_map_unitUniformMeasure_affine hc.le d).symm
  rw [heq, lintegral_smul_measure, smul_eq_mul, ENNReal.inv_mul_cancel_left
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]

private lemma beta_self_one_sub {p : ℝ} :
    beta p (1 - p) = Real.Gamma p * Real.Gamma (1 - p) := by
  rw [beta, add_sub_cancel, Real.Gamma_one, div_one]

private lemma beta_one_sub_self {p : ℝ} :
    beta (1 - p) p = Real.Gamma (1 - p) * Real.Gamma p := by
  rw [beta, sub_add_cancel, Real.Gamma_one, div_one]

private lemma lintegral_bernoulliMeasure (p : unitInterval) (φ : Bool → ℝ≥0∞) :
    ∫⁻ b : Bool, φ b ∂bernoulliMeasure true false p =
      ENNReal.ofReal (p : ℝ) * φ true + ENNReal.ofReal (1 - (p : ℝ)) * φ false := by
  rw [lintegral_fintype, Fintype.sum_bool,
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp),
    bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) (by simp),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  simp_rw [mul_comm (φ _)]

private lemma lintegral_Ioo_ofReal_deriv {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x)
    (hf_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (C * f x) = ENNReal.ofReal (C * (F b - F a)) := by
  have hf_int : IntegrableOn f (Set.Ioo a b) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      (intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv hf_nonneg)
  rw [← ofReal_integral_eq_lintegral_ofReal (hf_int.const_mul C)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ mul_nonneg hC (hf_nonneg x hx)),
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab hF_cont hF_deriv
      hf_nonneg]

private lemma lintegral_Ioo_beta_add_inner {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal p * ∫⁻ x in Set.Ioo (0 : ℝ) u,
        betaPDF p (1 - p) x * (ENNReal.ofReal (1 - x))⁻¹ =
      ENNReal.ofReal ((beta p (1 - p))⁻¹ * (u ^ p * (1 - u) ^ (-p))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let F : ℝ → ℝ := fun x ↦ x ^ p * (1 - x) ^ (-p)
  let f : ℝ → ℝ := fun x ↦ p * x ^ (p - 1) * (1 - x) ^ (-p - 1)
  have hF_cont : ContinuousOn F (Set.Icc 0 u) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.mul
      ((continuous_const.sub continuous_id).continuousOn.rpow_const fun x hx ↦
        Or.inl (sub_pos.mpr (hx.2.trans_lt hu.2)).ne')
  have hF_deriv : ∀ x ∈ Set.Ioo 0 u, HasDerivAt F (f x) x := fun x hx ↦ by
    have h1x : 0 < 1 - x := sub_pos.mpr (hx.2.trans hu.2)
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-p)) ((-p) * (1 - x) ^ (-p - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl h1x.ne')).comp x
        (by simpa using (hasDerivAt_id x).const_sub 1)
    convert hd1.mul hd2 using 1
    have hxpow : x ^ p = x * x ^ (p - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hx.1.ne']; congr 1; ring
    have h1xpow : (1 - x) ^ (-p) = (1 - x) * (1 - x) ^ (-p - 1) := by
      rw [mul_comm, ← Real.rpow_add_one h1x.ne']; congr 1; ring
    dsimp only [f]; rw [hxpow, h1xpow]; ring
  have hf_nonneg : ∀ x ∈ Set.Ioo 0 u, 0 ≤ f x := fun x hx ↦
    mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg hx.1.le _))
      (Real.rpow_nonneg (sub_nonneg.mpr (hx.2.trans hu.2).le) _)
  let C : ℝ := (beta p (1 - p))⁻¹
  have hcongr : Set.EqOn
      (fun x ↦ betaPDF p (1 - p) x * (ENNReal.ofReal (1 - x))⁻¹)
      (fun x ↦ ENNReal.ofReal (C * (x ^ (p - 1) * (1 - x) ^ (-p - 1)))) (Set.Ioo 0 u) := by
    intro x hx; dsimp only
    have h1x : 0 < 1 - x := sub_pos.mpr (hx.2.trans hu.2)
    rw [betaPDF_of_pos_lt_one hx.1 (hx.2.trans hu.2), ← ENNReal.ofReal_inv_of_pos h1x,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (one_div_nonneg.mpr (beta_pos hp0 h1p).le)
        (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg h1x.le _))]
    congr 1
    have hrpow : (1 - x) ^ (1 - p - 1) * (1 - x)⁻¹ = (1 - x) ^ (-p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h1x]; congr 1; ring
    dsimp only [C]; rw [one_div]
    calc (beta p (1 - p))⁻¹ * x ^ (p - 1) * (1 - x) ^ (1 - p - 1) * (1 - x)⁻¹
        = (beta p (1 - p))⁻¹ * (x ^ (p - 1) * ((1 - x) ^ (1 - p - 1) * (1 - x)⁻¹)) := by ring
      _ = (beta p (1 - p))⁻¹ * (x ^ (p - 1) * (1 - x) ^ (-p - 1)) := by rw [hrpow]
  have hm_in1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (C * (x ^ (p - 1) * (1 - x) ^ (-p - 1)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_id.pow_const _).mul
      ((measurable_const.sub measurable_id).pow_const _)))
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, ← lintegral_const_mul _ hm_in1]
  have hcongr2 : (fun x : ℝ ↦ ENNReal.ofReal p *
      ENNReal.ofReal (C * (x ^ (p - 1) * (1 - x) ^ (-p - 1)))) =
      fun x ↦ ENNReal.ofReal (C * f x) := by
    ext x; rw [← ENNReal.ofReal_mul hp0.le]; congr 1; dsimp only [f]; ring
  rw [hcongr2, lintegral_Ioo_ofReal_deriv hu.1.le hF_cont hF_deriv hf_nonneg
      (inv_nonneg.mpr (beta_pos hp0 h1p).le)]
  simp [F, Real.zero_rpow hp0.ne']

private lemma lintegral_Ioo_beta_mul_inner {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - p) * ∫⁻ x in Set.Ioo u 1,
        betaPDF p (1 - p) x * (ENNReal.ofReal x)⁻¹ =
      ENNReal.ofReal ((beta p (1 - p))⁻¹ * (u ^ (p - 1) * (1 - u) ^ (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let F : ℝ → ℝ := fun x ↦ -(x ^ (p - 1) * (1 - x) ^ (1 - p))
  let f : ℝ → ℝ := fun x ↦ (1 - p) * x ^ (p - 2) * (1 - x) ^ (-p)
  have hF_cont : ContinuousOn F (Set.Icc u 1) :=
    ContinuousOn.neg (((continuousOn_id (s := Set.Icc u 1)).rpow_const fun x hx ↦
      Or.inl (hu.1.trans_le hx.1).ne').mul
      ((continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr h1p.le))
  have hF_deriv : ∀ x ∈ Set.Ioo u 1, HasDerivAt F (f x) x := fun x hx ↦ by
    have hx0 : 0 < x := hu.1.trans hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1) * x ^ (p - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 - p))
        ((1 - p) * (1 - x) ^ (1 - p - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl h1x.ne')).comp x
        (by simpa using (hasDerivAt_id x).const_sub 1)
    convert (hd1.mul hd2).neg using 1
    have hxpow : x ^ (p - 1) = x * x ^ (p - 2) := by
      rw [mul_comm, ← Real.rpow_add_one hx0.ne']; congr 1; ring
    have h1xpow : (1 - x) ^ (1 - p) = (1 - x) * (1 - x) ^ (-p) := by
      rw [mul_comm, ← Real.rpow_add_one h1x.ne']; congr 1; ring
    have hp12 : p - 1 - 1 = p - 2 := by ring
    have h1p1 : 1 - p - 1 = -p := by ring
    dsimp only [f]; rw [hp12, h1p1, hxpow, h1xpow]; ring
  have hf_nonneg : ∀ x ∈ Set.Ioo u 1, 0 ≤ f x := fun x hx ↦
    mul_nonneg (mul_nonneg h1p.le (Real.rpow_nonneg (hu.1.trans hx.1).le _))
      (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  let C : ℝ := (beta p (1 - p))⁻¹
  have hcongr : Set.EqOn
      (fun x ↦ betaPDF p (1 - p) x * (ENNReal.ofReal x)⁻¹)
      (fun x ↦ ENNReal.ofReal (C * (x ^ (p - 2) * (1 - x) ^ (-p)))) (Set.Ioo u 1) := by
    intro x hx; dsimp only
    have hx0 : 0 < x := hu.1.trans hx.1
    rw [betaPDF_of_pos_lt_one hx0 hx.2, ← ENNReal.ofReal_inv_of_pos hx0,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (one_div_nonneg.mpr (beta_pos hp0 h1p).le)
        (Real.rpow_nonneg hx0.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _))]
    congr 1
    have hrpow : x ^ (p - 1) * x⁻¹ = x ^ (p - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]; congr 1; ring
    have h1p1 : 1 - p - 1 = -p := by ring
    dsimp only [C]; rw [one_div, h1p1]
    calc (beta p (1 - p))⁻¹ * x ^ (p - 1) * (1 - x) ^ (-p) * x⁻¹
        = (beta p (1 - p))⁻¹ * ((x ^ (p - 1) * x⁻¹) * (1 - x) ^ (-p)) := by ring
      _ = (beta p (1 - p))⁻¹ * (x ^ (p - 2) * (1 - x) ^ (-p)) := by rw [hrpow]
  have hm_in2 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (C * (x ^ (p - 2) * (1 - x) ^ (-p)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_id.pow_const _).mul
      ((measurable_const.sub measurable_id).pow_const _)))
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, ← lintegral_const_mul _ hm_in2]
  have hcongr2 : (fun x : ℝ ↦ ENNReal.ofReal (1 - p) *
      ENNReal.ofReal (C * (x ^ (p - 2) * (1 - x) ^ (-p)))) =
      fun x ↦ ENNReal.ofReal (C * f x) := by
    ext x; rw [← ENNReal.ofReal_mul h1p.le]; congr 1; dsimp only [f]; ring
  rw [hcongr2, lintegral_Ioo_ofReal_deriv hu.2.le hF_cont hF_deriv hf_nonneg
      (inv_nonneg.mpr (beta_pos hp0 h1p).le)]
  simp [F, Real.zero_rpow h1p.ne']

private lemma lintegral_unitInterval_prod_beta {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ν : Measure I} (hν : ν.map Subtype.val = betaMeasure p (1 - p))
    {φ : ℝ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ)) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ v : I, ∫⁻ x : I, g (φ (v : ℝ) (x : ℝ)) ∂ν ∂volume) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, betaPDF p (1 - p) x * ∫⁻ v in Set.Ioo (0 : ℝ) 1, g (φ v x) := by
  have : IsProbabilityMeasure (betaMeasure p (1 - p)) :=
    isProbabilityMeasureBeta hp0 (sub_pos.mpr hp1)
  have hgφ : Measurable (fun q : ℝ × ℝ ↦ g (φ q.1 q.2)) := hg.comp hφ
  have h1 : ∀ v : I, (∫⁻ x : I, g (φ (v : ℝ) (x : ℝ)) ∂ν) =
      ∫⁻ x : ℝ, g (φ (v : ℝ) x) ∂betaMeasure p (1 - p) := fun v ↦ by
    have h := (lintegral_map (μ := ν) (f := fun x : ℝ ↦ g (φ (v : ℝ) x))
      (hg.comp (hφ.comp ((measurable_const (a := (v : ℝ))).prodMk measurable_id)))
      continuous_subtype_val.measurable).symm
    rwa [hν] at h
  simp_rw [h1]
  have hm_outer : Measurable (fun v : ℝ ↦ ∫⁻ x : ℝ, g (φ v x) ∂betaMeasure p (1 - p)) :=
    hgφ.lintegral_prod_right'
  have hm_inner : Measurable (fun x : ℝ ↦ ∫⁻ v in Set.Ioo 0 1, g (φ v x)) :=
    (hgφ.comp measurable_swap).lintegral_prod_right'
  rw [← lintegral_map hm_outer continuous_subtype_val.measurable,
    unitInterval.measurePreserving_coe.map_eq, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← lintegral_prod _ hgφ.aemeasurable, lintegral_prod_symm _ hgφ.aemeasurable,
    TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
  change (∫⁻ x : ℝ, (∫⁻ v in Set.Ioo 0 1, g (φ v x))
    ∂(volume.restrict (Set.Ioo 0 1)).withDensity (betaPDF p (1 - p))) = _
  have hm_beta : Measurable (betaPDF p (1 - p)) := (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm_beta hm_inner]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [Pi.mul_apply, mul_comm]

private lemma lintegral_Ioo_swap_lt {K : ℝ × ℝ → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ u in Set.Ioo x 1, K (x, u)) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ x in Set.Ioo 0 u, K (x, u) := by
  let f : ℝ × ℝ → ℝ≥0∞ := fun q ↦ if q.1 < q.2 then K q else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt (measurable_fst : Measurable fun q : ℝ × ℝ ↦ q.1)
      measurable_snd) hK measurable_const
  have h1 : (∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ u in Set.Ioo x 1, K (x, u)) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ u in Set.Ioo 0 1, f (x, u) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hs : Set.Ioo x (1 : ℝ) = Set.Ioi x ∩ Set.Ioo 0 1 := by
      ext u; exact ⟨fun ⟨hxu, hu1⟩ ↦ ⟨hxu, ⟨hx.1.trans hxu, hu1⟩⟩,
        fun ⟨hxu, ⟨_, hu1⟩⟩ ↦ ⟨hxu, hu1⟩⟩
    rw [hs, ← setLIntegral_indicator measurableSet_Ioi]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    by_cases hxu : x < u <;> simp [f, hxu]
  have h2 : (∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ x in Set.Ioo 0 u, K (x, u)) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ x in Set.Ioo 0 1, f (x, u) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hs : Set.Ioo (0 : ℝ) u = Set.Iio u ∩ Set.Ioo 0 1 := by
      ext x; exact ⟨fun ⟨hx0, hxu⟩ ↦ ⟨hxu, ⟨hx0, hxu.trans hu.2⟩⟩,
        fun ⟨hxu, ⟨hx0, _⟩⟩ ↦ ⟨hx0, hxu⟩⟩
    rw [hs, ← setLIntegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    by_cases hxu : x < u <;> simp [f, hxu]
  rw [h1, h2, ← lintegral_prod _ hf.aemeasurable, lintegral_prod_symm _ hf.aemeasurable]

private lemma measurable_setLIntegral_Ioo {α : Type*} [MeasurableSpace α] {a b : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) {f : α → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x ↦ ∫⁻ z in Set.Ioo (a x) (b x), f x z) := by
  have heq : (fun x ↦ ∫⁻ z in Set.Ioo (a x) (b x), f x z) =
      fun x ↦ ∫⁻ z : ℝ, if a x < z ∧ z < b x then f x z else 0 := by
    ext x; rw [← lintegral_indicator measurableSet_Ioo]; congr 1; ext z; simp [Set.indicator]
  rw [heq]
  exact (Measurable.ite
    ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst)))
    hf measurable_const).lintegral_prod_right'

/-- **Lemma 4.6 (`lem:density_Xp`)**: for `p ∈ (0, 1)`, the pushforward of `betaFixedPt p` to `ℝ`
is `betaMeasure (p : ℝ) (1 - (p : ℝ))`. -/
theorem map_val_betaFixedPt_eq_betaMeasure (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ((betaFixedPt p : ProbabilityMeasure I) : Measure I).map Subtype.val =
      betaMeasure (p : ℝ) (1 - (p : ℝ)) := by
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  let βp : Measure ℝ := betaMeasure (p : ℝ) (1 - (p : ℝ))
  have : IsProbabilityMeasure βp := isProbabilityMeasureBeta hp0 h1p
  let proj : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hproj_meas : Measurable proj := continuous_projIcc.measurable
  let μI : Measure I := βp.map proj
  have hμI_prob : IsProbabilityMeasure μI :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mpr inferInstance
  let ν : TauCeti.WassersteinSpace 1 I :=
    TauCeti.WassersteinSpace.mk μI.toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : I) isCompact_univ.isBounded
        (Eventually.of_forall fun _ ↦ Set.mem_univ _))
  have hν_coe : ((ν : ProbabilityMeasure I) : Measure I) = μI := by
    dsimp only [ν]; rw [TauCeti.WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure]
  have hν_val : ((ν : ProbabilityMeasure I) : Measure I).map Subtype.val = βp := by
    rw [hν_coe, Measure.map_map continuous_subtype_val.measurable hproj_meas]
    have hae : (Subtype.val ∘ proj) =ᵐ[βp] _root_.id :=
      (TauCeti.Probability.ae_mem_Icc_betaMeasure (p : ℝ) (1 - (p : ℝ))).mono fun x hx ↦
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)
    rw [Measure.map_congr hae, Measure.map_id]
  suffices hfix : betaGlueLaw p ν = ν by
    rw [← (existsUnique_betaGlueLaw p).unique hfix (betaFixedPt_isFixedPt p), hν_val]
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  apply unitInterval.measurableEmbedding_coe.map_injective
  rw [hν_val, toMeasure_betaGlueLaw]
  ext E hE
  let g : ℝ → ℝ≥0∞ := E.indicator 1
  have hg : Measurable g := measurable_const.indicator hE
  have hLHS :
      ((((bernoulliMeasure true false p).prod (volume : Measure I)).prod
            ((ν : ProbabilityMeasure I) : Measure I)).map
          (fun q ↦ betaGlueFun q.1.1 q.1.2 q.2)).map Subtype.val E =
        (ENNReal.ofReal (p : ℝ) * ∫⁻ x in Set.Ioo 0 1,
            betaPDF (p : ℝ) (1 - (p : ℝ)) x * ∫⁻ v in Set.Ioo 0 1, g (v + (1 - v) * x)) +
          ENNReal.ofReal (1 - (p : ℝ)) * ∫⁻ x in Set.Ioo 0 1,
            betaPDF (p : ℝ) (1 - (p : ℝ)) x * ∫⁻ v in Set.Ioo 0 1, g ((1 - v) * x) := by
    rw [Measure.map_map continuous_subtype_val.measurable measurable_betaGlueFun,
      Measure.map_apply (continuous_subtype_val.measurable.comp measurable_betaGlueFun) hE,
      ← lintegral_indicator_one
        (hE.preimage (continuous_subtype_val.measurable.comp measurable_betaGlueFun))]
    change ∫⁻ q : (Bool × I) × I, g (betaGlueFun q.1.1 q.1.2 q.2 : ℝ) ∂_ = _
    have hgm : Measurable (fun q : (Bool × I) × I ↦ g (betaGlueFun q.1.1 q.1.2 q.2 : ℝ)) :=
      hg.comp (continuous_subtype_val.measurable.comp measurable_betaGlueFun)
    rw [lintegral_prod _ hgm.aemeasurable, lintegral_prod _ hgm.lintegral_prod_right'.aemeasurable,
      lintegral_bernoulliMeasure]
    have htrue : (∫⁻ v : I, ∫⁻ x : I, g (betaGlueFun true v x : ℝ)
          ∂((ν : ProbabilityMeasure I) : Measure I) ∂volume) =
        ∫⁻ x in Set.Ioo 0 1,
          betaPDF (p : ℝ) (1 - (p : ℝ)) x * ∫⁻ v in Set.Ioo 0 1, g (v + (1 - v) * x) := by
      simp_rw [show ∀ v x : I, (betaGlueFun true v x : ℝ) = (v : ℝ) + (1 - (v : ℝ)) * (x : ℝ)
        from fun v x ↦ by simp [coe_betaGlueFun]]
      exact lintegral_unitInterval_prod_beta hp0 hp1 hν_val
        (φ := fun v x ↦ v + (1 - v) * x) (by fun_prop) hg
    have hfalse : (∫⁻ v : I, ∫⁻ x : I, g (betaGlueFun false v x : ℝ)
          ∂((ν : ProbabilityMeasure I) : Measure I) ∂volume) =
        ∫⁻ x in Set.Ioo 0 1,
          betaPDF (p : ℝ) (1 - (p : ℝ)) x * ∫⁻ v in Set.Ioo 0 1, g ((1 - v) * x) := by
      simp_rw [show ∀ v x : I, (betaGlueFun false v x : ℝ) = (1 - (v : ℝ)) * (x : ℝ)
        from fun v x ↦ by simp [coe_betaGlueFun]]
      exact lintegral_unitInterval_prod_beta hp0 hp1 hν_val
        (φ := fun v x ↦ (1 - v) * x) (by fun_prop) hg
    rw [htrue, hfalse]
  have hm_b1 :
      Measurable (fun x : ℝ ↦ betaPDF (p : ℝ) (1 - (p : ℝ)) x * (ENNReal.ofReal (1 - x))⁻¹) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal.mul
      (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).inv
  have hm_b2 :
      Measurable (fun x : ℝ ↦ betaPDF (p : ℝ) (1 - (p : ℝ)) x * (ENNReal.ofReal x)⁻¹) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal.mul
      (ENNReal.measurable_ofReal.comp measurable_id).inv
  have hT1 : (∫⁻ x in Set.Ioo 0 1,
        betaPDF (p : ℝ) (1 - (p : ℝ)) x * ∫⁻ v in Set.Ioo 0 1, g (v + (1 - v) * x)) =
      ∫⁻ u in Set.Ioo 0 1, g u *
        ∫⁻ x in Set.Ioo 0 u, betaPDF (p : ℝ) (1 - (p : ℝ)) x * (ENNReal.ofReal (1 - x))⁻¹ := by
    have hinner : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        betaPDF (p : ℝ) (1 - (p : ℝ)) x * ∫⁻ v in Set.Ioo 0 1, g (v + (1 - v) * x) =
          ∫⁻ u in Set.Ioo x 1,
            betaPDF (p : ℝ) (1 - (p : ℝ)) x * (ENNReal.ofReal (1 - x))⁻¹ * g u := by
      intro x hx
      rw [show (fun v : ℝ ↦ g (v + (1 - v) * x)) = fun v ↦ g ((1 - x) * v + x) from
          funext fun v ↦ congrArg g (by ring),
        lintegral_Ioo_affine (sub_pos.mpr hx.2) x hg, add_sub_cancel, ← mul_assoc,
        ← lintegral_const_mul _ hg]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
      lintegral_Ioo_swap_lt (K := fun q : ℝ × ℝ ↦
        betaPDF (p : ℝ) (1 - (p : ℝ)) q.1 * (ENNReal.ofReal (1 - q.1))⁻¹ * g q.2)
        ((hm_b1.comp measurable_fst).mul (hg.comp measurable_snd))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [← lintegral_const_mul _ hm_b1]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ mul_comm _ _
  have hT2 : (∫⁻ x in Set.Ioo 0 1,
        betaPDF (p : ℝ) (1 - (p : ℝ)) x * ∫⁻ v in Set.Ioo 0 1, g ((1 - v) * x)) =
      ∫⁻ u in Set.Ioo 0 1, g u *
        ∫⁻ x in Set.Ioo u 1, betaPDF (p : ℝ) (1 - (p : ℝ)) x * (ENNReal.ofReal x)⁻¹ := by
    have hinner : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        betaPDF (p : ℝ) (1 - (p : ℝ)) x * ∫⁻ v in Set.Ioo 0 1, g ((1 - v) * x) =
          ∫⁻ u in Set.Ioo 0 x, betaPDF (p : ℝ) (1 - (p : ℝ)) x * (ENNReal.ofReal x)⁻¹ * g u := by
      intro x hx
      have hflip : ∫⁻ v in Set.Ioo 0 1, g ((1 - v) * x) = ∫⁻ v in Set.Ioo 0 1, g (x * v + 0) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc, ← unitUniformMeasure_def]
        have hm1 : Measurable (fun v : ℝ ↦ g ((1 - v) * x)) := hg.comp (by fun_prop)
        conv_lhs => rw [← Permuton.unitUniformMeasure_map_one_sub, lintegral_map hm1 (by fun_prop)]
        exact lintegral_congr_ae (Eventually.of_forall fun v ↦ by dsimp only; congr 1; ring)
      rw [hflip, lintegral_Ioo_affine hx.1 0 hg, zero_add, ← mul_assoc, ← lintegral_const_mul _ hg]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
      ← lintegral_Ioo_swap_lt (K := fun q : ℝ × ℝ ↦ betaPDF (p : ℝ) (1 - (p : ℝ)) q.2 *
        (ENNReal.ofReal q.2)⁻¹ * g q.1) ((hm_b2.comp measurable_snd).mul (hg.comp measurable_fst))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [← lintegral_const_mul _ hm_b2]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ mul_comm _ _
  have hm_L : Measurable (fun u : ℝ ↦ g u * ∫⁻ x in Set.Ioo 0 u,
      betaPDF (p : ℝ) (1 - (p : ℝ)) x * (ENNReal.ofReal (1 - x))⁻¹) :=
    hg.mul (measurable_setLIntegral_Ioo measurable_const measurable_id (hm_b1.comp measurable_snd))
  have hm_R : Measurable (fun u : ℝ ↦ g u * ∫⁻ x in Set.Ioo u 1,
      betaPDF (p : ℝ) (1 - (p : ℝ)) x * (ENNReal.ofReal x)⁻¹) :=
    hg.mul (measurable_setLIntegral_Ioo measurable_id measurable_const (hm_b2.comp measurable_snd))
  rw [hLHS, hT1, hT2, ← lintegral_const_mul _ hm_L, ← lintegral_const_mul _ hm_R,
    ← lintegral_add_left (hm_L.const_mul _)]
  have hRHS : βp E = ∫⁻ u in Set.Ioo 0 1, g u * betaPDF (p : ℝ) (1 - (p : ℝ)) u := by
    rw [show βp = (volume.restrict (Set.Ioo 0 1)).withDensity (betaPDF (p : ℝ) (1 - (p : ℝ))) from
        TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo _ _,
      withDensity_apply _ hE, ← lintegral_indicator hE]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    by_cases huE : u ∈ E <;> simp [g, huE]
  rw [hRHS]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [mul_left_comm (ENNReal.ofReal (p : ℝ)) (g u),
    mul_left_comm (ENNReal.ofReal (1 - (p : ℝ))) (g u), ← mul_add,
    lintegral_Ioo_beta_add_inner hp0 hp1 hu, lintegral_Ioo_beta_mul_inner hp0 hp1 hu]
  congr 1
  have hnonneg1 : 0 ≤ (beta (p : ℝ) (1 - (p : ℝ)))⁻¹ * (u ^ (p : ℝ) * (1 - u) ^ (-(p : ℝ))) :=
    mul_nonneg (inv_nonneg.mpr (beta_pos hp0 h1p).le)
      (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))
  have hnonneg2 :
      0 ≤ (beta (p : ℝ) (1 - (p : ℝ)))⁻¹ * (u ^ ((p : ℝ) - 1) * (1 - u) ^ (1 - (p : ℝ))) :=
    mul_nonneg (inv_nonneg.mpr (beta_pos hp0 h1p).le)
      (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))
  rw [← ENNReal.ofReal_add hnonneg1 hnonneg2, betaPDF_of_pos_lt_one hu.1 hu.2]
  congr 1
  have hup : u ^ (p : ℝ) = u * u ^ ((p : ℝ) - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hu.1.ne']; congr 1; ring
  have h1up : (1 - u) ^ (1 - (p : ℝ)) = (1 - u) * (1 - u) ^ (-(p : ℝ)) := by
    rw [mul_comm, ← Real.rpow_add_one (sub_pos.mpr hu.2).ne']; congr 1; ring
  rw [hup, h1up, one_div, show 1 - (p : ℝ) - 1 = -(p : ℝ) by ring]; ring

/-! ### 3. Intensity Measure via Beta Distributions (Proposition 1.9) -/

/-- **Proposition 1.9 (`prop:intensity_beta`)**: for `p ∈ (0, 1)`, `I μ^{rec}_p` is the
distribution of `(U, U * X_p + (1 - U) * X'_p)` where `U ~ Unif([0, 1])`, `X_p ~ β(p, 1 - p)`,
and `X'_p ~ β(1 - p, p)` are independent. -/
theorem recIntensityMeasure_eq_map_betaMeasure (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    recIntensityMeasure p =
      (unitUniformMeasure.prod
        ((betaMeasure (p : ℝ) (1 - (p : ℝ))).prod (betaMeasure (1 - (p : ℝ)) (p : ℝ)))).map
        fun q ↦ (q.1, q.1 * q.2.1 + (1 - q.1) * q.2.2) := by
  let μ₁ := ((betaFixedPt p : ProbabilityMeasure I) : Measure I)
  let μ₂ := ((betaFixedPt (σ p) : ProbabilityMeasure I) : Measure I)
  have h1p0 : 0 < (σ p : ℝ) := by rw [unitInterval.coe_symm_eq]; exact sub_pos.mpr hp1
  have h1p1 : (σ p : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; linarith
  have hval₁ : μ₁.map Subtype.val = betaMeasure (p : ℝ) (1 - (p : ℝ)) :=
    map_val_betaFixedPt_eq_betaMeasure p hp0 hp1
  have hval₂ : μ₂.map Subtype.val = betaMeasure (1 - (p : ℝ)) (p : ℝ) := by
    simpa [unitInterval.coe_symm_eq] using map_val_betaFixedPt_eq_betaMeasure (σ p) h1p0 h1p1
  have hprod : ((volume : Measure I).prod (μ₁.prod μ₂)).map
      (Prod.map (Subtype.val : I → ℝ) (Prod.map (Subtype.val : I → ℝ) (Subtype.val : I → ℝ))) =
      unitUniformMeasure.prod
        ((betaMeasure (p : ℝ) (1 - (p : ℝ))).prod (betaMeasure (1 - (p : ℝ)) (p : ℝ))) := by
    rw [← Measure.map_prod_map _ _ continuous_subtype_val.measurable
        (continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable),
      ← Measure.map_prod_map _ _ continuous_subtype_val.measurable
        continuous_subtype_val.measurable,
      unitInterval.measurePreserving_coe.map_eq, ← unitUniformMeasure_def, hval₁, hval₂]
  rw [recIntensityMeasure_eq_betaFixedPt p, ← hprod,
    Measure.map_map (by fun_prop) (continuous_subtype_val.measurable.prodMap
      (continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable))]
  rfl

/-! ### 4. Explicit Density Formula (Corollary 1.10) -/

/-- Explicit density of `I μ^{rec}_p` with respect to Lebesgue measure on `[0, 1]^2` from
Corollary 1.10 (`corol:intensity_density`). -/
def recIntensityDensity (p : unitInterval) (x y : ℝ) : ℝ :=
  (1 / (Real.Gamma (p : ℝ) ^ 2 * Real.Gamma (1 - (p : ℝ)) ^ 2)) *
    ∫ z in max (x + y - 1) 0..min x y,
      (z ^ (1 - (p : ℝ)) * (x - z) ^ (p : ℝ) * (y - z) ^ (p : ℝ) *
        (1 - x - y + z) ^ (1 - (p : ℝ)))⁻¹

/-- Definitional unfolding of `recIntensityDensity`. -/
theorem recIntensityDensity_def (p : unitInterval) (x y : ℝ) :
    recIntensityDensity p x y =
      (1 / (Real.Gamma (p : ℝ) ^ 2 * Real.Gamma (1 - (p : ℝ)) ^ 2)) *
        ∫ z in max (x + y - 1) 0..min x y,
          (z ^ (1 - (p : ℝ)) * (x - z) ^ (p : ℝ) * (y - z) ^ (p : ℝ) *
            (1 - x - y + z) ^ (1 - (p : ℝ)))⁻¹ := by
  rfl

private lemma volume_restrict_Ioo_prod_Ioo :
    (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) : Measure (ℝ × ℝ)) =
      volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma intensity_kernel_integrableOn {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hxy : x ≠ y) (hsum : x + y ≠ 1) :
    IntegrableOn
      (fun z ↦ (z ^ (1 - p) * (x - z) ^ p * (y - z) ^ p * (1 - x - y + z) ^ (1 - p))⁻¹)
      (Set.Ioo (max (x + y - 1) 0) (min x y)) volume := by
  let a₀ : ℝ := max (x + y - 1) 0
  let b₀ : ℝ := min x y
  have hab : a₀ < b₀ := max_lt (lt_min (by linarith [hy.2]) (by linarith [hx.2])) (lt_min hx.1 hy.1)
  let L : ℝ := b₀ - a₀
  have hL : 0 < L := sub_pos.mpr hab
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hdelta1 : 0 < |x + y - 1| := abs_pos.mpr (sub_ne_zero.mpr hsum)
  have hdelta2 : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  let M : ℝ := |x + y - 1| ^ (-(1 - p)) * |x - y| ^ (-p)
  let maj : ℝ → ℝ := fun z ↦ M * ((z - a₀) ^ (p - 1) * (b₀ - z) ^ (-p))
  have hmaj_int : IntegrableOn maj (Set.Ioo a₀ b₀) volume := by
    have hbeta : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t) ^ (-p)) (Set.Ioo 0 1) volume := by
      simpa [show 1 - p - 1 = -p by ring] using
        TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hp0, h1p⟩
    have hscale : IntegrableOn (fun t : ℝ ↦ M * (L ^ (-1 : ℝ) * (t ^ (p - 1) * (1 - t) ^ (-p))))
        (Set.Ioo 0 1) volume := (hbeta.const_mul (L ^ (-1 : ℝ))).const_mul M
    have heq : Set.EqOn (fun t : ℝ ↦ maj (L * t + a₀))
        (fun t ↦ M * (L ^ (-1 : ℝ) * (t ^ (p - 1) * (1 - t) ^ (-p)))) (Set.Ioo 0 1) := fun t ht ↦ by
      dsimp only [maj]
      rw [show (L * t + a₀) - a₀ = L * t by ring, show b₀ - (L * t + a₀) = L * (1 - t) by
          dsimp only [L]; ring,
        Real.mul_rpow hL.le ht.1.le, Real.mul_rpow hL.le (sub_pos.mpr ht.2).le]
      have hLpow : L ^ (p - 1) * L ^ (-p) = L ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hL]; congr 1; ring
      calc M * (L ^ (p - 1) * t ^ (p - 1) * (L ^ (-p) * (1 - t) ^ (-p)))
          = M * ((L ^ (p - 1) * L ^ (-p)) * (t ^ (p - 1) * (1 - t) ^ (-p))) := by ring
        _ = M * (L ^ (-1 : ℝ) * (t ^ (p - 1) * (1 - t) ^ (-p))) := by rw [hLpow]
    have hcomp_int : Integrable (fun t : ℝ ↦ maj (L * t + a₀)) (volume.restrict (Set.Ioo 0 1)) :=
      hscale.congr_fun heq.symm measurableSet_Ioo
    have hmap_eq : volume.restrict (Set.Ioo a₀ b₀) =
        ENNReal.ofReal L • (volume.restrict (Set.Ioo 0 1)).map (fun t ↦ L * t + a₀) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc, Measure.restrict_congr_set Ioo_ae_eq_Icc,
        ← unitUniformMeasure_def, show b₀ = a₀ + L from by dsimp only [L]; ring]
      exact (smul_map_unitUniformMeasure_affine hL.le a₀).symm
    have hmap_int : Integrable maj ((volume.restrict (Set.Ioo 0 1)).map (fun t ↦ L * t + a₀)) :=
      (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hcomp_int
    rw [IntegrableOn, hmap_eq]; exact hmap_int.smul_measure ENNReal.ofReal_ne_top
  refine hmaj_int.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hz0 : 0 < z := (le_max_right (x + y - 1) 0).trans_lt hz.1
  have hxz : 0 < x - z := sub_pos.mpr (hz.2.trans_le (min_le_left x y))
  have hyz : 0 < y - z := sub_pos.mpr (hz.2.trans_le (min_le_right x y))
  have h1xyz : 0 < 1 - x - y + z := by
    have h1 : x + y - 1 < z := (le_max_left (x + y - 1) 0).trans_lt hz.1; linarith
  have hz_za : 0 < z - a₀ := sub_pos.mpr hz.1
  have hbz : 0 < b₀ - z := sub_pos.mpr hz.2
  have hleft_prod : (z - a₀) * |x + y - 1| ≤ z * (1 - x - y + z) := by
    rcases le_or_gt (x + y - 1) 0 with hle | hgt
    · dsimp only [a₀]
      rw [max_eq_right hle, sub_zero, show |x + y - 1| = 1 - x - y by
        rw [abs_of_nonpos hle]; ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hz0.le
    · have ha0 : a₀ = x + y - 1 := max_eq_left hgt.le
      rw [abs_of_pos hgt, show 1 - x - y + z = z - a₀ by rw [ha0]; ring, mul_comm (z - a₀)]
      exact mul_le_mul_of_nonneg_right (by linarith [hz.1, ha0]) hz_za.le
  have hright_prod : (b₀ - z) * |x - y| ≤ (x - z) * (y - z) := by
    rcases le_or_gt x y with hle | hgt
    · dsimp only [b₀]
      rw [min_eq_left hle, show |x - y| = y - x by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring]
      exact mul_le_mul_of_nonneg_left (by linarith [hz0]) hxz.le
    · dsimp only [b₀]
      rw [min_eq_right hgt.le, abs_of_pos (sub_pos.mpr hgt), mul_comm (y - z)]
      exact mul_le_mul_of_nonneg_right (by linarith [hyz]) hyz.le
  have hpow1 := Real.rpow_le_rpow (mul_nonneg hz_za.le hdelta1.le) hleft_prod h1p.le
  have hpow2 := Real.rpow_le_rpow (mul_nonneg hbz.le hdelta2.le) hright_prod hp0.le
  have hden_pos : 0 < ((z - a₀) * |x + y - 1|) ^ (1 - p) * ((b₀ - z) * |x - y|) ^ p :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos hz_za hdelta1) _)
      (Real.rpow_pos_of_pos (mul_pos hbz hdelta2) _)
  have hden_le : ((z - a₀) * |x + y - 1|) ^ (1 - p) * ((b₀ - z) * |x - y|) ^ p ≤
      z ^ (1 - p) * (x - z) ^ p * (y - z) ^ p * (1 - x - y + z) ^ (1 - p) := by
    have hmul := mul_le_mul hpow1 hpow2 (Real.rpow_nonneg (mul_nonneg hbz.le hdelta2.le) _)
      (Real.rpow_nonneg (mul_nonneg hz0.le h1xyz.le) _)
    rwa [Real.mul_rpow hz0.le h1xyz.le, Real.mul_rpow hxz.le hyz.le,
      show (z ^ (1 - p) * (1 - x - y + z) ^ (1 - p)) * ((x - z) ^ p * (y - z) ^ p) =
        z ^ (1 - p) * (x - z) ^ p * (y - z) ^ p * (1 - x - y + z) ^ (1 - p) by ring] at hmul
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg hz0.le _) (Real.rpow_nonneg hxz.le _)) (Real.rpow_nonneg hyz.le _))
    (Real.rpow_nonneg h1xyz.le _)))]
  refine (inv_anti₀ hden_pos hden_le).trans_eq ?_
  rw [Real.mul_rpow hz_za.le hdelta1.le, Real.mul_rpow hbz.le hdelta2.le, mul_inv, mul_inv,
    mul_inv, show ((z - a₀) ^ (1 - p))⁻¹ = (z - a₀) ^ (p - 1) from by
      rw [← Real.rpow_neg hz_za.le]; congr 1; ring,
    ← Real.rpow_neg hbz.le, ← Real.rpow_neg hdelta1.le, ← Real.rpow_neg hdelta2.le]
  dsimp only [maj, M]; ring

private lemma intensity_kernel_algebra {p x y z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (_hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (max (x + y - 1) 0) (min x y)) :
    (ENNReal.ofReal (x * (1 - x)))⁻¹ * betaPDF p (1 - p) (z / x) *
        betaPDF (1 - p) p ((y - z) / (1 - x)) =
      ENNReal.ofReal ((1 / (Real.Gamma p ^ 2 * Real.Gamma (1 - p) ^ 2)) *
        (z ^ (1 - p) * (x - z) ^ p * (y - z) ^ p * (1 - x - y + z) ^ (1 - p))⁻¹) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hz0 : 0 < z := (le_max_right (x + y - 1) 0).trans_lt hz.1
  have hxz : 0 < x - z := sub_pos.mpr (hz.2.trans_le (min_le_left x y))
  have hyz : 0 < y - z := sub_pos.mpr (hz.2.trans_le (min_le_right x y))
  have h1xyz : 0 < 1 - x - y + z := by
    have h1 : x + y - 1 < z := (le_max_left (x + y - 1) 0).trans_lt hz.1; linarith
  have hzx_pos : 0 < z / x := div_pos hz0 hx.1
  have hzx_lt : z / x < 1 := (div_lt_one hx.1).mpr (hz.2.trans_le (min_le_left x y))
  have hyzx_pos : 0 < (y - z) / (1 - x) := div_pos hyz h1x
  have hyzx_lt : (y - z) / (1 - x) < 1 := (div_lt_one h1x).mpr (by linarith)
  have hnonneg_b : 0 ≤ (x * (1 - x))⁻¹ *
      (1 / beta p (1 - p) * (z / x) ^ (p - 1) * (1 - z / x) ^ (1 - p - 1)) :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg hx.1.le h1x.le))
      (mul_nonneg (mul_nonneg (one_div_nonneg.mpr (beta_pos hp0 h1p).le)
        (Real.rpow_nonneg hzx_pos.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hzx_lt.le) _))
  rw [← ENNReal.ofReal_inv_of_pos (mul_pos hx.1 h1x),
    betaPDF_of_pos_lt_one hzx_pos hzx_lt, betaPDF_of_pos_lt_one hyzx_pos hyzx_lt,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hx.1.le h1x.le)),
    ← ENNReal.ofReal_mul hnonneg_b]
  congr 1
  rw [beta_self_one_sub, beta_one_sub_self,
    show (1 - z / x) = (x - z) / x from by field_simp [hx.1.ne'],
    show (1 - (y - z) / (1 - x)) = (1 - x - y + z) / (1 - x) from by
      field_simp [h1x.ne']; ring,
    Real.div_rpow hz0.le hx.1.le, Real.div_rpow hxz.le hx.1.le,
    Real.div_rpow hyz.le h1x.le, Real.div_rpow h1xyz.le h1x.le]
  have hx_pow : x ^ (p - 1) * x ^ (1 - p - 1) = x⁻¹ := by
    rw [← Real.rpow_add hx.1, show (p - 1) + (1 - p - 1) = -1 by ring, Real.rpow_neg_one]
  have h1x_pow : (1 - x) ^ (1 - p - 1) * (1 - x) ^ (p - 1) = (1 - x)⁻¹ := by
    rw [← Real.rpow_add h1x, show (1 - p - 1) + (p - 1) = -1 by ring, Real.rpow_neg_one]
  have hz_pow : z ^ (p - 1) = (z ^ (1 - p))⁻¹ := by
    rw [← Real.rpow_neg hz0.le]; congr 1; ring
  have hxz_pow : (x - z) ^ (1 - p - 1) = ((x - z) ^ p)⁻¹ := by
    rw [← Real.rpow_neg hxz.le]; congr 1; ring
  have hyz_pow : (y - z) ^ (1 - p - 1) = ((y - z) ^ p)⁻¹ := by
    rw [← Real.rpow_neg hyz.le]; congr 1; ring
  have h1xyz_pow : (1 - x - y + z) ^ (p - 1) = ((1 - x - y + z) ^ (1 - p))⁻¹ := by
    rw [← Real.rpow_neg h1xyz.le]; congr 1; ring
  calc (x * (1 - x))⁻¹ *
        ((1 / (Real.Gamma p * Real.Gamma (1 - p)) * (z ^ (p - 1) / x ^ (p - 1))) *
          ((x - z) ^ (1 - p - 1) / x ^ (1 - p - 1))) *
        ((1 / (Real.Gamma (1 - p) * Real.Gamma p) *
            ((y - z) ^ (1 - p - 1) / (1 - x) ^ (1 - p - 1))) *
          ((1 - x - y + z) ^ (p - 1) / (1 - x) ^ (p - 1)))
      = (1 / (Real.Gamma p ^ 2 * Real.Gamma (1 - p) ^ 2)) *
          ((x * (1 - x))⁻¹ * (x ^ (p - 1) * x ^ (1 - p - 1))⁻¹ *
            ((1 - x) ^ (1 - p - 1) * (1 - x) ^ (p - 1))⁻¹) *
          (z ^ (p - 1) * (x - z) ^ (1 - p - 1) * (y - z) ^ (1 - p - 1) *
            (1 - x - y + z) ^ (p - 1)) := by ring
    _ = (1 / (Real.Gamma p ^ 2 * Real.Gamma (1 - p) ^ 2)) *
          ((x * (1 - x))⁻¹ * (x⁻¹)⁻¹ * ((1 - x)⁻¹)⁻¹) *
          ((z ^ (1 - p))⁻¹ * ((x - z) ^ p)⁻¹ * ((y - z) ^ p)⁻¹ *
            ((1 - x - y + z) ^ (1 - p))⁻¹) := by
          rw [hx_pow, h1x_pow, hz_pow, hxz_pow, hyz_pow, h1xyz_pow]
    _ = (1 / (Real.Gamma p ^ 2 * Real.Gamma (1 - p) ^ 2)) *
          (z ^ (1 - p) * (x - z) ^ p * (y - z) ^ p * (1 - x - y + z) ^ (1 - p))⁻¹ := by
          rw [inv_inv, inv_inv, mul_inv, mul_inv, mul_inv, mul_inv]
          field_simp [hx.1.ne', h1x.ne']

private lemma intensity_inner_change_of_var {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a in Set.Ioo (0 : ℝ) 1, ∫⁻ b in Set.Ioo (0 : ℝ) 1,
        g (x * a + (1 - x) * b) * (betaPDF p (1 - p) a * betaPDF (1 - p) p b)) =
      ∫⁻ y in Set.Ioo (0 : ℝ) 1, g y *
        ∫⁻ z in Set.Ioo (max (x + y - 1) 0) (min x y),
          ENNReal.ofReal ((1 / (Real.Gamma p ^ 2 * Real.Gamma (1 - p) ^ 2)) *
            (z ^ (1 - p) * (x - z) ^ p * (y - z) ^ p * (1 - x - y + z) ^ (1 - p))⁻¹) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hm_b1 : Measurable (betaPDF p (1 - p)) := (measurable_betaPDFReal p (1 - p)).ennreal_ofReal
  have hm_b2 : Measurable (betaPDF (1 - p) p) := (measurable_betaPDFReal (1 - p) p).ennreal_ofReal
  have hstep1 : ∀ a : ℝ,
      (∫⁻ b in Set.Ioo (0 : ℝ) 1,
        g (x * a + (1 - x) * b) * (betaPDF p (1 - p) a * betaPDF (1 - p) p b)) =
      betaPDF p (1 - p) a * (ENNReal.ofReal (1 - x))⁻¹ *
        ∫⁻ y in Set.Ioo (x * a) (x * a + (1 - x)),
          g y * betaPDF (1 - p) p ((y - x * a) / (1 - x)) := fun a ↦ by
    have hpull : (∫⁻ b in Set.Ioo (0 : ℝ) 1,
          g (x * a + (1 - x) * b) * (betaPDF p (1 - p) a * betaPDF (1 - p) p b)) =
        betaPDF p (1 - p) a * ∫⁻ b in Set.Ioo (0 : ℝ) 1,
          g (x * a + (1 - x) * b) * betaPDF (1 - p) p b := by
      have hm_b0 : Measurable (fun b : ℝ ↦ g (x * a + (1 - x) * b) * betaPDF (1 - p) p b) :=
        (hg.comp (by fun_prop)).mul hm_b2
      rw [← lintegral_const_mul _ hm_b0]
      refine setLIntegral_congr_fun measurableSet_Ioo fun b _ ↦ by ring
    let hb_fun : ℝ → ℝ≥0∞ := fun y ↦ g y * betaPDF (1 - p) p ((y - x * a) / (1 - x))
    have hbm : Measurable hb_fun := hg.mul (hm_b2.comp (by fun_prop))
    have hcongr : Set.EqOn
        (fun b : ℝ ↦ g (x * a + (1 - x) * b) * betaPDF (1 - p) p b)
        (fun b ↦ hb_fun ((1 - x) * b + x * a)) (Set.Ioo 0 1) := fun b _ ↦ by
      dsimp only [hb_fun]
      rw [show (1 - x) * b + x * a = x * a + (1 - x) * b by ring,
        add_sub_cancel_left, mul_div_cancel_left₀ _ h1x.ne']
    rw [hpull, setLIntegral_congr_fun measurableSet_Ioo hcongr,
      lintegral_Ioo_affine h1x (x * a) hbm, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioo fun a _ ↦ hstep1 a]
  let G : ℝ → ℝ≥0∞ := fun z ↦
    betaPDF p (1 - p) (z / x) * (ENNReal.ofReal (1 - x))⁻¹ *
      ∫⁻ y in Set.Ioo z (z + (1 - x)), g y * betaPDF (1 - p) p ((y - z) / (1 - x))
  have hGm : Measurable G :=
    ((hm_b1.comp (by fun_prop)).mul measurable_const).mul
      (measurable_setLIntegral_Ioo measurable_id (measurable_id.add measurable_const)
        ((hg.comp measurable_snd).mul
          (hm_b2.comp ((measurable_snd.sub measurable_fst).div_const _))))
  have hstep2 : (∫⁻ a in Set.Ioo (0 : ℝ) 1, betaPDF p (1 - p) a * (ENNReal.ofReal (1 - x))⁻¹ *
        ∫⁻ y in Set.Ioo (x * a) (x * a + (1 - x)),
          g y * betaPDF (1 - p) p ((y - x * a) / (1 - x))) =
      (ENNReal.ofReal x)⁻¹ * ∫⁻ z in Set.Ioo (0 : ℝ) x, G z := by
    have hcongr : Set.EqOn
        (fun a : ℝ ↦ betaPDF p (1 - p) a * (ENNReal.ofReal (1 - x))⁻¹ *
          ∫⁻ y in Set.Ioo (x * a) (x * a + (1 - x)),
            g y * betaPDF (1 - p) p ((y - x * a) / (1 - x)))
        (fun a ↦ G (x * a + 0)) (Set.Ioo 0 1) := fun a _ ↦ by
      dsimp only [G]; rw [add_zero, mul_div_cancel_left₀ _ hx.1.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_Ioo_affine hx.1 0 hGm, zero_add]
  rw [hstep2]
  let K : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    if (0 < q.1 ∧ q.1 < x) ∧ (q.1 < q.2 ∧ q.2 < q.1 + (1 - x)) then
      g q.2 * ((ENNReal.ofReal (x * (1 - x)))⁻¹ * betaPDF p (1 - p) (q.1 / x) *
        betaPDF (1 - p) p ((q.2 - q.1) / (1 - x)))
    else 0
  have hKm : Measurable K :=
    Measurable.ite (((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))))
      ((hg.comp measurable_snd).mul ((measurable_const.mul (hm_b1.comp (by fun_prop))).mul
        (hm_b2.comp ((measurable_snd.sub measurable_fst).div_const _))))
      measurable_const
  have hrewrite : (ENNReal.ofReal x)⁻¹ * ∫⁻ z in Set.Ioo (0 : ℝ) x, G z =
      ∫⁻ z : ℝ, ∫⁻ y : ℝ, K (z, y) ∂volume ∂volume := by
    rw [← lintegral_const_mul _ hGm, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext z
    by_cases hz : 0 < z ∧ z < x
    · rw [Set.indicator_of_mem hz]
      dsimp only [G]
      have hm_y : Measurable (fun y : ℝ ↦ g y * betaPDF (1 - p) p ((y - z) / (1 - x))) :=
        hg.mul (hm_b2.comp (by fun_prop))
      rw [← mul_assoc, ← lintegral_const_mul _ hm_y, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext y
      by_cases hy : z < y ∧ y < z + (1 - x)
      · rw [Set.indicator_of_mem hy]
        dsimp only [K]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz, hy⟩ h, ENNReal.ofReal_mul hx.1.le,
          ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
        ring
      · rw [Set.indicator_of_notMem hy]
        dsimp only [K]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h.2 hy).symm
    · have hm_Kz : Measurable (fun y : ℝ ↦ K (z, y)) :=
        hKm.comp (measurable_const.prodMk measurable_id)
      rw [Set.indicator_of_notMem hz, eq_comm, lintegral_eq_zero_iff hm_Kz]
      exact Eventually.of_forall fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hz
  rw [hrewrite, ← lintegral_prod _ hKm.aemeasurable, lintegral_prod_symm _ hKm.aemeasurable]
  have hdomain : ∀ y z : ℝ,
      ((0 < z ∧ z < x) ∧ (z < y ∧ y < z + (1 - x))) ↔
        ((0 < y ∧ y < 1) ∧ (max (x + y - 1) 0 < z ∧ z < min x y)) := fun y z ↦ by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨fun ⟨⟨hz0, hzx⟩, ⟨hzy, _⟩⟩ ↦ ⟨⟨hz0.trans hzy, by linarith⟩,
        ⟨⟨by linarith, hz0⟩, ⟨hzx, hzy⟩⟩⟩,
      fun ⟨_, ⟨⟨_, hz0⟩, ⟨hzx, hzy⟩⟩⟩ ↦ ⟨⟨hz0, hzx⟩, ⟨hzy, by linarith⟩⟩⟩
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
  · have hm_z : Measurable (fun z : ℝ ↦ ENNReal.ofReal
        ((1 / (Real.Gamma p ^ 2 * Real.Gamma (1 - p) ^ 2)) *
          (z ^ (1 - p) * (x - z) ^ p * (y - z) ^ p * (1 - x - y + z) ^ (1 - p))⁻¹)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [Set.indicator_of_mem hy, ← lintegral_const_mul _ hm_z,
      ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext z
    by_cases hz : z ∈ Set.Ioo (max (x + y - 1) 0) (min x y)
    · rw [Set.indicator_of_mem hz]
      dsimp only [K]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hdomain y z).mpr ⟨hy, hz⟩) h,
        intensity_kernel_algebra hp0 hp1 hx hy hz]
    · rw [Set.indicator_of_notMem hz]
      dsimp only [K]; exact ite_eq_right_iff.mpr fun h ↦ absurd ((hdomain y z).mp h).2 hz
  · have hm_Ky : Measurable (fun z : ℝ ↦ K (z, y)) :=
      hKm.comp (measurable_id.prodMk measurable_const)
    rw [Set.indicator_of_notMem hy, lintegral_eq_zero_iff hm_Ky]
    exact Eventually.of_forall fun z ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((hdomain y z).mp h).1 hy

/-- **Corollary 1.10 (`corol:intensity_density`)**: for `p ∈ (0, 1)`, `I μ^{rec}_p` equals
Lebesgue measure on `[0, 1]^2` weighted by `ENNReal.ofReal (recIntensityDensity p x y)`. -/
theorem recIntensityMeasure_eq_withDensity (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    recIntensityMeasure p =
      (volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).withDensity
        fun q ↦ ENNReal.ofReal (recIntensityDensity p q.1 q.2) := by
  have : IsProbabilityMeasure (betaMeasure (p : ℝ) (1 - (p : ℝ))) :=
    isProbabilityMeasureBeta hp0 (sub_pos.mpr hp1)
  have : IsProbabilityMeasure (betaMeasure (1 - (p : ℝ)) (p : ℝ)) :=
    isProbabilityMeasureBeta (sub_pos.mpr hp1) hp0
  ext E hE
  let g : ℝ × ℝ → ℝ≥0∞ := E.indicator 1
  have hg : Measurable g := measurable_const.indicator hE
  have hm_b1 : Measurable (betaPDF (p : ℝ) (1 - (p : ℝ))) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  have hm_b2 : Measurable (betaPDF (1 - (p : ℝ)) (p : ℝ)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [recIntensityMeasure_eq_map_betaMeasure p hp0 hp1, Measure.map_apply (by fun_prop) hE,
    ← lintegral_indicator_one (hE.preimage (by fun_prop))]
  let F : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q ↦ g (q.1, q.1 * q.2.1 + (1 - q.1) * q.2.2)
  have hF_meas : Measurable F := hg.comp (measurable_fst.prodMk
    ((measurable_fst.mul (measurable_fst.comp measurable_snd)).add
      ((measurable_const.sub measurable_fst).mul (measurable_snd.comp measurable_snd))))
  change ∫⁻ q, F q ∂(unitUniformMeasure.prod
    ((betaMeasure (p : ℝ) (1 - (p : ℝ))).prod (betaMeasure (1 - (p : ℝ)) (p : ℝ)))) = _
  rw [lintegral_prod F hF_meas.aemeasurable, unitUniformMeasure_def,
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hinner_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ r, F (x, r)
          ∂((betaMeasure (p : ℝ) (1 - (p : ℝ))).prod (betaMeasure (1 - (p : ℝ)) (p : ℝ)))) =
        ∫⁻ y in Set.Ioo (0 : ℝ) 1, g (x, y) *
          ∫⁻ z in Set.Ioo (max (x + y - 1) 0) (min x y),
            ENNReal.ofReal ((1 / (Real.Gamma (p : ℝ) ^ 2 * Real.Gamma (1 - (p : ℝ)) ^ 2)) *
              (z ^ (1 - (p : ℝ)) * (x - z) ^ (p : ℝ) * (y - z) ^ (p : ℝ) *
                (1 - x - y + z) ^ (1 - (p : ℝ)))⁻¹) := fun x hx ↦ by
    have hgm_ab : Measurable (fun ab : ℝ × ℝ ↦ g (x, x * ab.1 + (1 - x) * ab.2)) :=
      hg.comp (measurable_const.prodMk
        ((measurable_const.mul measurable_fst).add ((measurable_const.sub measurable_const).mul
          measurable_snd)))
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo (p : ℝ) (1 - (p : ℝ)),
      TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo (1 - (p : ℝ)) (p : ℝ),
      lintegral_prod _ hgm_ab.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hm_b1 (hgm_ab.lintegral_prod_right')]
    have hgm_b : ∀ a : ℝ, Measurable (fun b : ℝ ↦ g (x, x * a + (1 - x) * b)) :=
      fun a ↦ hg.comp (by fun_prop)
    simp_rw [lintegral_withDensity_eq_lintegral_mul _ hm_b2 (hgm_b _), Pi.mul_apply]
    have hswap : (∫⁻ a in Set.Ioo (0 : ℝ) 1, betaPDF (p : ℝ) (1 - (p : ℝ)) a *
          ∫⁻ b in Set.Ioo (0 : ℝ) 1,
            betaPDF (1 - (p : ℝ)) (p : ℝ) b * g (x, x * a + (1 - x) * b)) =
        ∫⁻ a in Set.Ioo (0 : ℝ) 1, ∫⁻ b in Set.Ioo (0 : ℝ) 1,
          g (x, x * a + (1 - x) * b) *
            (betaPDF (p : ℝ) (1 - (p : ℝ)) a * betaPDF (1 - (p : ℝ)) (p : ℝ) b) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun a _ ↦ ?_
      have hm_ba : Measurable (fun b : ℝ ↦
          betaPDF (1 - (p : ℝ)) (p : ℝ) b * g (x, x * a + (1 - x) * b)) :=
        hm_b2.mul (hgm_b a)
      rw [← lintegral_const_mul _ hm_ba]
      refine setLIntegral_congr_fun measurableSet_Ioo fun b _ ↦ by ring
    rw [hswap]
    exact intensity_inner_change_of_var hp0 hp1 hx (hg.comp (measurable_const.prodMk measurable_id))
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner_eq]
  let ker : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    ∫⁻ z in Set.Ioo (max (q.1 + q.2 - 1) 0) (min q.1 q.2),
      ENNReal.ofReal ((1 / (Real.Gamma (p : ℝ) ^ 2 * Real.Gamma (1 - (p : ℝ)) ^ 2)) *
        (z ^ (1 - (p : ℝ)) * (q.1 - z) ^ (p : ℝ) * (q.2 - z) ^ (p : ℝ) *
          (1 - q.1 - q.2 + z) ^ (1 - (p : ℝ)))⁻¹)
  have hker_m : Measurable ker := measurable_setLIntegral_Ioo
    (((measurable_fst.add measurable_snd).sub measurable_const).max measurable_const)
    (measurable_fst.min measurable_snd)
    (ENNReal.measurable_ofReal.comp (by fun_prop))
  rw [← setLIntegral_prod (fun q : ℝ × ℝ ↦ g q * ker q) (hg.mul hker_m).aemeasurable,
    ← Measure.volume_eq_prod]
  have hae_diag : ∀ᵐ q : ℝ × ℝ ∂volume.restrict (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1),
      q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.1 ≠ q.2 ∧ q.1 + q.2 ≠ 1 := by
    have hdiag1 : (volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      rw [Measure.volume_eq_prod,
        Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left
        (measurableSet_eq_fun measurable_fst measurable_snd)).aemeasurable).mpr
        (Eventually.of_forall fun x ↦ ?_)
      simp [Set.preimage]
    have hdiag2 : (volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.1 + q.2 = 1} = 0 := by
      have hm_sum : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_fst.add measurable_snd
      rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun hm_sum measurable_const)]
      refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left
        (measurableSet_eq_fun hm_sum measurable_const)).aemeasurable).mpr
        (Eventually.of_forall fun x ↦ ?_)
      have hpre : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = 1} = {1 - x} := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      dsimp only; rw [hpre]; exact measure_singleton (1 - x)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo),
      ae_restrict_of_ae (ae_iff.mpr (by simpa using hdiag1 :
        (volume : Measure (ℝ × ℝ)) {q | ¬ q.1 ≠ q.2} = 0)),
      ae_restrict_of_ae (ae_iff.mpr (by simpa using hdiag2 :
        (volume : Measure (ℝ × ℝ)) {q | ¬ q.1 + q.2 ≠ 1} = 0))] with q hq hne hnsum
    exact ⟨hq.1, hq.2, hne, hnsum⟩
  have hae_eq : (fun q : ℝ × ℝ ↦ g q * ker q) =ᵐ[volume.restrict (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)]
      fun q ↦ g q * ENNReal.ofReal (recIntensityDensity p q.1 q.2) := by
    filter_upwards [hae_diag] with q ⟨hx, hy, hxy, hsum⟩
    congr 1
    have hC : 0 ≤ 1 / (Real.Gamma (p : ℝ) ^ 2 * Real.Gamma (1 - (p : ℝ)) ^ 2) :=
      one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hint := (intensity_kernel_integrableOn hp0 hp1 hx hy hxy hsum).const_mul
      (1 / (Real.Gamma (p : ℝ) ^ 2 * Real.Gamma (1 - (p : ℝ)) ^ 2))
    have hnonneg : ∀ᵐ z ∂volume.restrict (Set.Ioo (max (q.1 + q.2 - 1) 0) (min q.1 q.2)),
        0 ≤ (1 / (Real.Gamma (p : ℝ) ^ 2 * Real.Gamma (1 - (p : ℝ)) ^ 2)) *
          (z ^ (1 - (p : ℝ)) * (q.1 - z) ^ (p : ℝ) * (q.2 - z) ^ (p : ℝ) *
            (1 - q.1 - q.2 + z) ^ (1 - (p : ℝ)))⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      have h1xyz : 0 ≤ 1 - q.1 - q.2 + z := by
        have h1 : q.1 + q.2 - 1 ≤ z := (le_max_left (q.1 + q.2 - 1) 0).trans hz.1.le; linarith
      exact mul_nonneg hC (inv_nonneg.mpr (mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg ((le_max_right (q.1 + q.2 - 1) 0).trans hz.1.le) _)
        (Real.rpow_nonneg (sub_nonneg.mpr (hz.2.le.trans (min_le_left q.1 q.2))) _))
        (Real.rpow_nonneg (sub_nonneg.mpr (hz.2.le.trans (min_le_right q.1 q.2))) _))
        (Real.rpow_nonneg h1xyz _)))
    have hab : max (q.1 + q.2 - 1) 0 ≤ min q.1 q.2 :=
      (max_lt (lt_min (by linarith [hy.2]) (by linarith [hx.2])) (lt_min hx.1 hy.1)).le
    dsimp only [ker, recIntensityDensity]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  rw [lintegral_congr_ae hae_eq, volume_restrict_Ioo_prod_Ioo, withDensity_apply _ hE,
    ← lintegral_indicator hE]
  refine setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q _ ↦ ?_
  by_cases hq : q ∈ E <;> simp [g, hq]

/-- **Corollary 1.10 (`corol:intensity_density`)**: for `p ∈ (0, 1)`, `I μ^{rec}_p` is
absolutely continuous with respect to Lebesgue measure on `[0, 1]^2`. -/
theorem recIntensityMeasure_absolutelyContinuous (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    recIntensityMeasure p ≪ volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [recIntensityMeasure_eq_withDensity p hp0 hp1]
  exact withDensity_absolutelyContinuous _ _

end Papers.arxiv_2306_04278
