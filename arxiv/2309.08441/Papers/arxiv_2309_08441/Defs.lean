/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José David Vega-Sánchez, Arianna Estefanía
   López-Ramírez, Luis Urquiza-Aguiar, and Diana Pamela Moya Osorio, "Novel Expressions for the
   Outage Probability and Diversity Gains in Fluid Antenna System", arXiv:2309.08441 (v1),
   https://arxiv.org/abs/2309.08441. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in Lean
   4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.MarcumQExt
public import PaperLib.Probability.Distributions.GammaConvolution

import PaperLib.Analysis.SpecialFunctions.Bessel

/-!
# System Model, Outage Integrals, and Asymptotic-Matching Parameters (`arXiv:2309.08441v1`)

This module defines the non-diversity and maximum-gain combining fluid antenna system (FAS /
MGC-FAS) channel gains, received SNRs, spatial correlation coefficient, exact branch CDF and
non-diversity outage probability integrals, two-stage asymptotic-matching parameters
(`α_j^{FAS}`, `β_j^{FAS}`, `a_{0,j}`, `α_{MGC}`, `β_{MGC}`), and closed-form approximate and
asymptotic outage expressions from `Main.tex`
(`arXiv:2309.08441v1`), alongside literal formula definitions for `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2309_08441.fasGain`, `Papers.arxiv_2309_08441.fasSNR`: non-diversity FAS
  channel gain and received SNR (Eq. (1), Eq. (2)).
* `Papers.arxiv_2309_08441.mgcBranchGain`, `Papers.arxiv_2309_08441.mgcFasGain`,
  `Papers.arxiv_2309_08441.mgcFasSNR`: $M$-order MGC-FAS branch gain, combined channel gain,
  and received SNR (Eq. (3), Eq. (4)).
* `Papers.arxiv_2309_08441.spatialCorrelationSq`,
  `Papers.arxiv_2309_08441.spatialCorrelationSq_le_one`,
  `Papers.arxiv_2309_08441.spatialCorrelationSq_lt_one`: Clarke-type uniform spatial correlation
  coefficient `μ²` (Eq. (6)) with bounds `0 ≤ μ² ≤ 1` and `μ² < 1` for `2 ≤ L` and `W ≠ 0`.
* `Papers.arxiv_2309_08441.branchFASCDF`, `Papers.arxiv_2309_08441.nonDiversityFASOP`:
  exact branch CDF (Eq. (7)/Eq. (12)) and non-diversity outage probability (Eq. (5)).
* `Papers.arxiv_2309_08441.a0Branch`, `Papers.arxiv_2309_08441.a0Branch_natCast`,
  `Papers.arxiv_2309_08441.alphaBranch`, `Papers.arxiv_2309_08441.betaBranch`,
  `Papers.arxiv_2309_08441.alphaMGC`, `Papers.arxiv_2309_08441.betaMGC`: two-stage
  asymptotic-matching parameters (Eqs. (10a)–(10c)).
* `Papers.arxiv_2309_08441.mgcApproxCDF`, `Papers.arxiv_2309_08441.mgcApproxPDF`,
  `Papers.arxiv_2309_08441.mgcApproxOP`, `Papers.arxiv_2309_08441.mgcAsymptoticOP`,
  `Papers.arxiv_2309_08441.mgcArrayGain`: closed-form approximate PDF/CDF/OP (Eq. (9),
  Eq. (15)) and asymptotic OP / array gain (Eq. (11)).
* `Papers.arxiv_2309_08441.literalPaperBranchIntegral`,
  `Papers.arxiv_2309_08441.literalApeq5Coeff`: literal unsimplified expressions used in
  `README.md#formalization-notes` counterexamples.

## Source correspondence

* `Main.tex` (`arXiv:2309.08441v1`):
  - Eqs. (1)–(4): `fasGain`, `fasSNR`, `mgcBranchGain`, `mgcFasGain`, `mgcFasSNR`.
  - Eqs. (5)–(7): `nonDiversityFASOP`, `spatialCorrelationSq`, `branchFASCDF`,
    `nonDiversityFASOP_eq_branchFASCDF`.
  - Eqs. (9)–(11), Eq. (15): `mgcApproxOP`, `alphaMGC`, `betaMGC`,
    `alphaBranch`, `betaBranch`, `a0Branch`, `a0Branch_natCast`, `mgcApproxPDF`, `mgcApproxCDF`,
    `mgcAsymptoticOP`, `mgcArrayGain`.

## Formalization Notes

* Eq. (5) and Eq. (7) in `Main.tex` print `(2^m * m) / (Γ(m) * Ω_1^{2m}) * r_1^{2m}`
  instead of `(2 * m^m) / (Γ(m) * Ω_1^{2m}) * r_1^{2m - 1}` (corrected in Eq. (12)).
* Eq. (16) retains uncancelled `Γ(α_j^{FAS})` factors in the numerator product, whereas
  Eq. (10a) uses the correctly cancelled independent-branch formula.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Interval

namespace Papers.arxiv_2309_08441

/-! ### System and channel gains -/

/-- Non-diversity FAS channel gain `g_FAS = max(|g_1|, ..., |g_L|)` (Eq. (1)), totalized to
`0` when `L = 0`. -/
@[nolint defsWithUnderscore]
def fasGain {L : ℕ} (g : Fin L → ℝ) : ℝ :=
  if h : 0 < L then
    have : Nonempty (Fin L) := ⟨⟨0, h⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |g i|)
  else 0

/-- Definitional unfolding of `fasGain`. -/
theorem fasGain_def {L : ℕ} (g : Fin L → ℝ) :
    fasGain g =
      if h : 0 < L then
        have : Nonempty (Fin L) := ⟨⟨0, h⟩⟩
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |g i|)
      else 0 := by
  rfl

/-- `fasGain` is always nonnegative. -/
theorem fasGain_nonneg {L : ℕ} (g : Fin L → ℝ) : 0 ≤ fasGain g := by
  rw [fasGain_def]
  split_ifs with h
  · exact le_trans (abs_nonneg (g ⟨0, h⟩))
      (Finset.le_sup' (fun i ↦ |g i|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- For `0 < L`, `fasGain g ≤ x` iff `|g i| ≤ x` for every port `i : Fin L`. -/
theorem fasGain_le_iff {L : ℕ} (hL : 0 < L) (g : Fin L → ℝ) {x : ℝ} :
    fasGain g ≤ x ↔ ∀ i : Fin L, |g i| ≤ x := by
  rw [fasGain_def, dite_eq_left hL]
  dsimp only
  rw [Finset.sup'_le_iff]
  simp

/-- Measurability of `fasGain` evaluated on measurable port gain random variables. -/
@[fun_prop]
theorem measurable_fasGain {L : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {g : Fin L → Ω₀ → ℝ} (hg : ∀ i, Measurable (g i)) :
    Measurable fun ω ↦ fasGain (fun i ↦ g i ω) := by
  by_cases hL : 0 < L
  · have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    have heq : (fun ω ↦ fasGain (fun i ↦ g i ω)) =
        Finset.univ.sup' Finset.univ_nonempty (fun i ω ↦ |g i ω|) :=
      funext fun ω ↦ by
        rw [fasGain_def, dite_eq_left hL]
        exact (Finset.sup'_apply Finset.univ_nonempty (fun i ω ↦ |g i ω|) ω).symm
    rw [heq]
    exact Finset.measurable_sup' Finset.univ_nonempty
      fun i _ ↦ continuous_abs.measurable.comp (hg i)
  · have heq : (fun ω ↦ fasGain (fun i ↦ g i ω)) = fun _ ↦ 0 :=
      funext fun ω ↦ by rw [fasGain_def, dite_eq_right hL]
    rw [heq]
    exact measurable_const

/-- Received SNR `γ = γ̄ * |g_FAS|` for a non-diversity FAS receiver (Eq. (2)). -/
@[nolint defsWithUnderscore]
def fasSNR (γBar gFAS : ℝ) : ℝ := γBar * |gFAS|

/-- Definitional unfolding of `fasSNR`. -/
theorem fasSNR_def (γBar gFAS : ℝ) : fasSNR γBar gFAS = γBar * |gFAS| := by rfl

/-- When `0 ≤ gFAS`, `fasSNR γBar gFAS = γBar * gFAS`. -/
@[simp]
theorem fasSNR_of_nonneg (γBar : ℝ) {gFAS : ℝ} (hg : 0 ≤ gFAS) :
    fasSNR γBar gFAS = γBar * gFAS := by
  rw [fasSNR_def, abs_of_nonneg hg]

/-- Sub-FAS branch channel gain `g_j^FAS = max_k |g_{j,k}|` for branch `j : Fin M`
(Eq. (3)). -/
@[nolint defsWithUnderscore]
def mgcBranchGain {M K : ℕ} (g : Fin M → Fin K → ℝ) (j : Fin M) : ℝ := fasGain (g j)

/-- Definitional unfolding of `mgcBranchGain`. -/
theorem mgcBranchGain_def {M K : ℕ} (g : Fin M → Fin K → ℝ) (j : Fin M) :
    mgcBranchGain g j = fasGain (g j) := by rfl

/-- Each sub-FAS branch gain is nonnegative. -/
theorem mgcBranchGain_nonneg {M K : ℕ} (g : Fin M → Fin K → ℝ) (j : Fin M) :
    0 ≤ mgcBranchGain g j :=
  fasGain_nonneg (g j)

/-- Combined MGC-FAS channel gain `g_FAS^MGC = ∑_{j=1}^M g_j^FAS` (Eq. (3)). -/
@[nolint defsWithUnderscore]
def mgcFasGain {M K : ℕ} (g : Fin M → Fin K → ℝ) : ℝ := ∑ j : Fin M, mgcBranchGain g j

/-- Definitional unfolding of `mgcFasGain`. -/
theorem mgcFasGain_def {M K : ℕ} (g : Fin M → Fin K → ℝ) :
    mgcFasGain g = ∑ j : Fin M, mgcBranchGain g j := by rfl

/-- `mgcFasGain` is nonnegative. -/
theorem mgcFasGain_nonneg {M K : ℕ} (g : Fin M → Fin K → ℝ) : 0 ≤ mgcFasGain g :=
  Finset.sum_nonneg fun j _ ↦ mgcBranchGain_nonneg g j

/-- When `M = 1`, `mgcFasGain` coincides with the single non-diversity `fasGain` (`g 0`). -/
@[simp]
theorem mgcFasGain_one {K : ℕ} (g : Fin 1 → Fin K → ℝ) :
    mgcFasGain g = fasGain (g 0) := by
  simp [mgcFasGain_def, mgcBranchGain_def]

/-- Received SNR `γ^MGC = γ̄ * |g_FAS^MGC|` for an MGC-FAS receiver (Eq. (4)). -/
@[nolint defsWithUnderscore]
def mgcFasSNR (γBar gMGC : ℝ) : ℝ := γBar * |gMGC|

/-- Definitional unfolding of `mgcFasSNR`. -/
theorem mgcFasSNR_def (γBar gMGC : ℝ) : mgcFasSNR γBar gMGC = γBar * |gMGC| := by rfl

/-- For `0 < γBar` and `0 ≤ gMGC`, `mgcFasSNR γBar gMGC ≤ γTh` iff `gMGC ≤ γTh / γBar`. -/
theorem mgcFasSNR_le_iff {γBar gMGC γTh : ℝ} (hγ : 0 < γBar) (hg : 0 ≤ gMGC) :
    mgcFasSNR γBar gMGC ≤ γTh ↔ gMGC ≤ γTh / γBar := by
  rw [mgcFasSNR_def, abs_of_nonneg hg, mul_comm, ← le_div_iff₀ hγ]

/-! ### Spatial correlation coefficient -/

/-- Spatial correlation coefficient squared `μ²` for `L` ports over dimension `W λ`
(Eq. (6)), totalized to `0` for `L ≤ 1`. -/
@[nolint defsWithUnderscore]
def spatialCorrelationSq (L : ℕ) (W : ℝ) : ℝ :=
  if L ≤ 1 then 0
  else |2 / ((L : ℝ) * ((L : ℝ) - 1)) *
    ∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) *
      Real.besselJ 0 (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))|

/-- Definitional unfolding of `spatialCorrelationSq`. -/
theorem spatialCorrelationSq_def (L : ℕ) (W : ℝ) :
    spatialCorrelationSq L W =
      if L ≤ 1 then 0
      else |2 / ((L : ℝ) * ((L : ℝ) - 1)) *
        ∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) *
          Real.besselJ 0 (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))| := by
  rfl

/-- `spatialCorrelationSq L W` is always nonnegative. -/
theorem spatialCorrelationSq_nonneg (L : ℕ) (W : ℝ) : 0 ≤ spatialCorrelationSq L W := by
  rw [spatialCorrelationSq_def]
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

private lemma sum_Ico_sub_eq (L : ℕ) (hL : 1 ≤ L) :
    ∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
  induction L with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsplit : Finset.Ico 1 (m + 1) = insert 1 (Finset.Ico 2 (m + 1)) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hshift : ∑ i ∈ Finset.Ico 2 (m + 1), ((m + 1 - i : ℕ) : ℝ) =
          ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun i _ ↦ i - 1) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
          (fun j hj ↦ ⟨j + 1, ?_, by omega⟩) (fun i hi ↦ ?_)
        · simp only [Finset.mem_Ico] at hi ⊢; omega
        · simp only [Finset.mem_Ico] at hi₁ hi₂; omega
        · simp only [Finset.mem_Ico] at hj ⊢; omega
        · simp only [Finset.mem_Ico] at hi
          exact congrArg Nat.cast (by omega : m + 1 - i = m - (i - 1))
      rw [hsplit, Finset.sum_insert (by simp), hshift, ih hm1]
      have hm_sub : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
      rw [hm_sub]
      push_cast
      ring

/-- At zero antenna size `W = 0` and `2 ≤ L`, all `L` ports are co-located and
`spatialCorrelationSq L 0 = 1`. -/
theorem spatialCorrelationSq_zero_right {L : ℕ} (hL : 2 ≤ L) :
    spatialCorrelationSq L 0 = 1 := by
  rw [spatialCorrelationSq_def, ite_eq_right (by omega : ¬ L ≤ 1)]
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL1_ne : (L : ℝ) - 1 ≠ 0 := by linarith
  have hL_ne : (L : ℝ) ≠ 0 := by linarith
  have heval : ∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) *
      Real.besselJ 0 (2 * Real.pi * (i : ℝ) * 0 / ((L : ℝ) - 1)) =
      (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    have hcongr : ∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) *
        Real.besselJ 0 (2 * Real.pi * (i : ℝ) * 0 / ((L : ℝ) - 1)) =
        ∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hcongr, sum_Ico_sub_eq L (by omega)]
  rw [heval]
  have h1 : 2 / ((L : ℝ) * ((L : ℝ) - 1)) * ((L : ℝ) * ((L : ℝ) - 1) / 2) = 1 := by
    field_simp [hL_ne, hL1_ne]
  rw [h1, abs_one]

private lemma abs_besselJ_zero_lt_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    |Real.besselJ 0 x| < 1 := by
  have hint := Real.besselJ_int_eq_integral 0 x
  norm_cast at hint
  simp only [zero_mul, sub_zero] at hint
  have hpi : 0 < Real.pi := Real.pi_pos
  let f : ℝ → ℝ := fun τ ↦ Real.cos (x * Real.sin τ)
  have hf_cont : Continuous f :=
    Real.continuous_cos.comp (continuous_const.mul Real.continuous_sin)
  have hf_abs_le : ∀ τ : ℝ, |f τ| ≤ 1 := fun τ ↦ Real.abs_cos_le_one _
  obtain ⟨τ₀ : ℝ, hτ₀_mem, hcos_lt⟩ :
      ∃ τ₀ ∈ Ioo (0 : ℝ) Real.pi, |f τ₀| < 1 := by
    let M : ℝ := min (Real.pi / 2) (|x| / 2)
    have hM_pos : 0 < M := lt_min (by positivity) (half_pos (abs_pos.mpr hx))
    have hM_div_le : M / |x| ≤ 1 := by
      have h1 : M ≤ |x| / 2 := min_le_right _ _
      have hx_pos : 0 < |x| := abs_pos.mpr hx
      rw [div_le_one hx_pos]
      linarith
    have hM_div_pos : 0 < M / |x| := div_pos hM_pos (abs_pos.mpr hx)
    let τ₀ : ℝ := Real.arcsin (M / |x|)
    have hτ₀_pos : 0 < τ₀ := Real.arcsin_pos.mpr hM_div_pos
    have hτ₀_le : τ₀ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hτ₀_lt_pi : τ₀ < Real.pi := by linarith
    have hsin_eq : Real.sin τ₀ = M / |x| :=
      Real.sin_arcsin (by linarith) hM_div_le
    have harg_abs : |x * Real.sin τ₀| = M := by
      rw [abs_mul, hsin_eq, abs_of_pos hM_div_pos, mul_div_cancel₀ _ (abs_ne_zero.mpr hx)]
    have harg_pos : 0 < |x * Real.sin τ₀| := harg_abs.symm ▸ hM_pos
    have harg_lt : |x * Real.sin τ₀| < Real.pi := by
      rw [harg_abs]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hcos_abs : |Real.cos (x * Real.sin τ₀)| < 1 := by
      rw [← Real.cos_abs (x * Real.sin τ₀)]
      have hgt : -1 < Real.cos |x * Real.sin τ₀| := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos (mem_Icc.mpr ⟨harg_pos.le, harg_lt.le⟩)
          (mem_Icc.mpr ⟨hpi.le, le_rfl⟩) harg_lt
      have hlt : Real.cos |x * Real.sin τ₀| < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos (mem_Icc.mpr ⟨le_rfl, hpi.le⟩)
          (mem_Icc.mpr ⟨harg_pos.le, harg_lt.le⟩) harg_pos
      exact abs_lt.mpr ⟨hgt, hlt⟩
    exact ⟨τ₀, ⟨hτ₀_pos, hτ₀_lt_pi⟩, hcos_abs⟩
  have hint_abs : |∫ τ in (0 : ℝ)..Real.pi, f τ| ≤ ∫ τ in (0 : ℝ)..Real.pi, |f τ| :=
    intervalIntegral.abs_integral_le_integral_abs hpi.le
  have hstrict : ∫ τ in (0 : ℝ)..Real.pi, |f τ| < Real.pi := by
    have hone : ∫ _ in Ioc (0 : ℝ) Real.pi, (1 : ℝ) = Real.pi := by
      simp [Real.volume_real_Ioc_of_le hpi.le]
    rw [intervalIntegral.integral_of_le hpi.le]
    have hopen : ∃ δ > 0, Icc (τ₀ - δ) (τ₀ + δ) ⊆ Ioc 0 Real.pi ∧
        ∀ τ ∈ Icc (τ₀ - δ) (τ₀ + δ), |f τ| ≤ (|f τ₀| + 1) / 2 := by
      let ε : ℝ := (1 - |f τ₀|) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hf_cont.abs.continuousAt ε hε
      let δ : ℝ := min (δ₁ / 2) (min (τ₀ / 2) ((Real.pi - τ₀) / 2))
      have hδ : 0 < δ := lt_min (half_pos hδ₁)
        (lt_min (half_pos hτ₀_mem.1) (half_pos (sub_pos.mpr hτ₀_mem.2)))
      refine ⟨δ, hδ, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
      · have h1 : δ ≤ τ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : δ ≤ (Real.pi - τ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        exact ⟨by linarith [hτ.1, hτ₀_mem.1], by linarith [hτ.2, hτ₀_mem.2]⟩
      · have hd : dist τ τ₀ < δ₁ := by
          have h1 : δ ≤ δ₁ / 2 := min_le_left _ _
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hb := hball hd
        rw [Real.dist_eq, abs_lt] at hb
        dsimp only [ε] at hb
        linarith [hb.2]
    obtain ⟨δ, hδ, hIcc_sub, hIcc_le⟩ := hopen
    let g : ℝ → ℝ := fun τ ↦ if τ ∈ Icc (τ₀ - δ) (τ₀ + δ) then (|f τ₀| + 1) / 2 else 1
    have hg_int : IntegrableOn g (Ioc 0 Real.pi) := by
      have hm : Measurable g := Measurable.ite measurableSet_Icc measurable_const measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun τ ↦ ?_)
      dsimp only [g]
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]; linarith [abs_nonneg (f τ₀)]
      · norm_num
    have hfg_le : ∀ τ ∈ Ioc 0 Real.pi, |f τ| ≤ g τ := fun τ _ ↦ by
      dsimp only [g]
      split_ifs with hmem
      · exact hIcc_le τ hmem
      · exact hf_abs_le τ
    have hmono1 : ∫ τ in Ioc 0 Real.pi, |f τ| ≤ ∫ τ in Ioc 0 Real.pi, g τ :=
      setIntegral_mono_on hf_cont.abs.integrableOn_Ioc hg_int measurableSet_Ioc hfg_le
    have hg_eval : ∫ τ in Ioc 0 Real.pi, g τ < ∫ _ in Ioc (0 : ℝ) Real.pi, (1 : ℝ) := by
      have hsub_eq : (∫ _ in Ioc (0 : ℝ) Real.pi, (1 : ℝ)) - ∫ τ in Ioc 0 Real.pi, g τ =
          ∫ τ in Ioc 0 Real.pi, (1 - g τ) :=
        (integral_sub (integrableOn_const (by simp)) hg_int).symm
      have hpos : 0 < ∫ τ in Ioc 0 Real.pi, (1 - g τ) := by
        have hsub_int : IntegrableOn (fun τ ↦ 1 - g τ) (Ioc 0 Real.pi) :=
          (integrableOn_const (by simp)).sub hg_int
        have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 Real.pi)] fun τ ↦ 1 - g τ :=
          ae_of_all _ fun τ ↦ by
            change 0 ≤ 1 - g τ
            dsimp only [g]
            split_ifs <;> linarith
        have hIcc_mono : ∫ τ in Icc (τ₀ - δ) (τ₀ + δ), (1 - g τ) ≤
            ∫ τ in Ioc 0 Real.pi, (1 - g τ) :=
          setIntegral_mono_set hsub_int hnonneg_ae hIcc_sub.eventuallySubset
        have hIcc_val : ∫ τ in Icc (τ₀ - δ) (τ₀ + δ), (1 - g τ) =
            (2 * δ) * ((1 - |f τ₀|) / 2) := by
          have heq : EqOn (fun τ ↦ 1 - g τ) (fun _ ↦ (1 - |f τ₀|) / 2)
              (Icc (τ₀ - δ) (τ₀ + δ)) := fun τ hτ ↦ by
            dsimp only [g]
            rw [ite_eq_left hτ]
            ring
          rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const,
            Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
        have hval_pos : 0 < (2 * δ) * ((1 - |f τ₀|) / 2) :=
          mul_pos (by positivity) (by linarith)
        linarith
      linarith
    exact (hmono1.trans_lt hg_eval).trans_eq hone
  rw [hint, abs_mul, abs_inv, abs_of_pos hpi]
  calc Real.pi⁻¹ * |∫ τ in (0 : ℝ)..Real.pi, f τ|
      ≤ Real.pi⁻¹ * ∫ τ in (0 : ℝ)..Real.pi, |f τ| :=
        mul_le_mul_of_nonneg_left hint_abs (inv_pos.mpr hpi).le
    _ < Real.pi⁻¹ * Real.pi := mul_lt_mul_of_pos_left hstrict (inv_pos.mpr hpi)
    _ = 1 := inv_mul_cancel₀ hpi.ne'

/-- `spatialCorrelationSq L W ≤ 1` for all `L` and `W`. -/
theorem spatialCorrelationSq_le_one (L : ℕ) (W : ℝ) : spatialCorrelationSq L W ≤ 1 := by
  rw [spatialCorrelationSq_def]
  split_ifs with hL
  · exact zero_le_one
  · have hL2 : 2 ≤ L := by omega
    have h2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    have hL_ne : (L : ℝ) ≠ 0 := by linarith
    have hL1_ne : (L : ℝ) - 1 ≠ 0 := by linarith
    have hden : 0 < (L : ℝ) * ((L : ℝ) - 1) := by nlinarith
    rw [abs_mul, abs_of_pos (div_pos two_pos hden)]
    have htri : |∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) *
        Real.besselJ 0 (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))| ≤
        ∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) := by
      calc |∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) *
            Real.besselJ 0 (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))|
          ≤ ∑ i ∈ Finset.Ico 1 L, |((L - i : ℕ) : ℝ) *
              Real.besselJ 0 (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hb : |Real.besselJ (0 : ℕ)
                (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))| ≤ 1 :=
              Real.abs_besselJ_natCast_le_one 0 _
            rw [Nat.cast_zero] at hb
            exact mul_le_of_le_one_right (Nat.cast_nonneg _) hb
    calc 2 / ((L : ℝ) * ((L : ℝ) - 1)) *
          |∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) *
            Real.besselJ 0 (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))|
        ≤ 2 / ((L : ℝ) * ((L : ℝ) - 1)) * ((L : ℝ) * ((L : ℝ) - 1) / 2) := by
          rw [← sum_Ico_sub_eq L (by omega)]
          gcongr
      _ = 1 := by field_simp [hL_ne, hL1_ne]

/-- For `2 ≤ L` and `W ≠ 0`, the spatial correlation satisfies `spatialCorrelationSq L W < 1`,
guaranteeing `1 - μ² > 0` throughout Proposition 1 and Proposition 2. -/
theorem spatialCorrelationSq_lt_one {L : ℕ} (hL : 2 ≤ L) {W : ℝ} (hW : W ≠ 0) :
    spatialCorrelationSq L W < 1 := by
  rw [spatialCorrelationSq_def, ite_eq_right (by omega : ¬ L ≤ 1)]
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_ne : (L : ℝ) ≠ 0 := by linarith
  have hL1_ne : (L : ℝ) - 1 ≠ 0 := by linarith
  have hden : 0 < (L : ℝ) * ((L : ℝ) - 1) := by nlinarith
  rw [abs_mul, abs_of_pos (div_pos two_pos hden)]
  have htri : |∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) *
      Real.besselJ 0 (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))| <
      ∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) := by
    have hle := Finset.abs_sum_le_sum_abs
      (fun i : ℕ ↦ ((L - i : ℕ) : ℝ) *
        Real.besselJ 0 (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))) (Finset.Ico 1 L)
    refine hle.trans_lt (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hL⟩, ?_⟩)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hb : |Real.besselJ (0 : ℕ)
          (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))| ≤ 1 :=
        Real.abs_besselJ_natCast_le_one 0 _
      rw [Nat.cast_zero] at hb
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hb
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have harg_ne : 2 * Real.pi * ((1 : ℕ) : ℝ) * W / ((L : ℝ) - 1) ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by norm_num)) hW) hL1_ne
      have hlt := abs_besselJ_zero_lt_one_of_ne_zero harg_ne
      have hpos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < L - 1 by omega)
      exact (mul_lt_iff_lt_one_right hpos).mpr hlt
  calc 2 / ((L : ℝ) * ((L : ℝ) - 1)) *
        |∑ i ∈ Finset.Ico 1 L, ((L - i : ℕ) : ℝ) *
          Real.besselJ 0 (2 * Real.pi * (i : ℝ) * W / ((L : ℝ) - 1))|
      < 2 / ((L : ℝ) * ((L : ℝ) - 1)) * ((L : ℝ) * ((L : ℝ) - 1) / 2) := by
        rw [← sum_Ico_sub_eq L (by omega)]
        exact mul_lt_mul_of_pos_left htri (div_pos two_pos hden)
    _ = 1 := by field_simp [hL_ne, hL1_ne]

/-! ### Exact branch CDF and non-diversity outage probability -/

/-- Exact sub-FAS branch CDF `F_{g_j^{FAS}}(x)` (Eq. (7) with Nakagami-`m` envelope
prefactor `2 * m^m / (Γ(m) * Ω_0^{2m}) * r^{2m - 1}` as in Eq. (12), `K = L / M` ports,
port RMS powers `Ω k`, and squared correlations `μSq k`), clamped to `0` for `x ≤ 0` or `K = 0`. -/
@[nolint defsWithUnderscore]
def branchFASCDF (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) (x : ℝ) : ℝ :=
  if hK : 0 < K then
    if x ≤ 0 then 0
    else
      let i₀ : Fin K := ⟨0, hK⟩
      (2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) *
        ∫ r in (0 : ℝ)..Real.sqrt x,
          r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
            ∏ k ∈ Finset.univ.erase i₀,
              (1 - Real.marcumQReal m
                (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
                (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))))
  else 0

/-- Definitional unfolding of `branchFASCDF`. -/
theorem branchFASCDF_def (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) (x : ℝ) :
    branchFASCDF K m Ω μSq x =
      if hK : 0 < K then
        if x ≤ 0 then 0
        else
          let i₀ : Fin K := ⟨0, hK⟩
          (2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) *
            ∫ r in (0 : ℝ)..Real.sqrt x,
              r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
                ∏ k ∈ Finset.univ.erase i₀,
                  (1 - Real.marcumQReal m
                    (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
                    (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))))
      else 0 := by
  rfl

/-- `branchFASCDF` vanishes for `x ≤ 0`. -/
@[simp]
theorem branchFASCDF_of_nonpos {K : ℕ} (m : ℝ) (Ω μSq : Fin K → ℝ) {x : ℝ} (hx : x ≤ 0) :
    branchFASCDF K m Ω μSq x = 0 := by
  rw [branchFASCDF_def]
  split_ifs <;> rfl

/-- Exact non-diversity FAS outage probability `P_out(γ_th)` (Eq. (5) with the Nakagami-`m`
envelope prefactor of Eq. (12)). -/
@[nolint defsWithUnderscore]
def nonDiversityFASOP (L : ℕ) (m : ℝ) (Ω μSq : Fin L → ℝ) (γBar γTh : ℝ) : ℝ :=
  if 0 < γBar then branchFASCDF L m Ω μSq (γTh / γBar) else 0

/-- Definitional unfolding of `nonDiversityFASOP`. -/
theorem nonDiversityFASOP_def (L : ℕ) (m : ℝ) (Ω μSq : Fin L → ℝ) (γBar γTh : ℝ) :
    nonDiversityFASOP L m Ω μSq γBar γTh =
      if 0 < γBar then branchFASCDF L m Ω μSq (γTh / γBar) else 0 := by
  rfl

/-- Exact scaling relation `F_{g_j^{FAS}}(x) = P_out(x * γ̄)` (`Main.tex:235`) for `0 < γBar`. -/
theorem nonDiversityFASOP_mul_eq_branchFASCDF (L : ℕ) (m : ℝ) (Ω μSq : Fin L → ℝ)
    {γBar : ℝ} (hγ : 0 < γBar) (x : ℝ) :
    nonDiversityFASOP L m Ω μSq γBar (x * γBar) = branchFASCDF L m Ω μSq x := by
  rw [nonDiversityFASOP_def, ite_eq_left hγ, mul_div_cancel_right₀ x hγ.ne']

/-- Equivalently, for `0 < γBar`, `P_out(γ_th) = F_{g_FAS}(γ_th / γ̄)`. -/
theorem nonDiversityFASOP_eq_branchFASCDF (L : ℕ) (m : ℝ) (Ω μSq : Fin L → ℝ)
    {γBar : ℝ} (hγ : 0 < γBar) (γTh : ℝ) :
    nonDiversityFASOP L m Ω μSq γBar γTh = branchFASCDF L m Ω μSq (γTh / γBar) := by
  rw [nonDiversityFASOP_def, ite_eq_left hγ]

/-! ### Two-stage asymptotic-matching parameters and closed-form OP expressions -/

/-- Stage-1 branch asymptotic linear coefficient `a_{0,j}` (Eq. (10c) and Eq. (13))
for general real fading severity `0 < m` (writing `Γ(m + 1)` in place of `m!`, and agreeing with
`m!` for positive integers via `a0Branch_natCast`). -/
@[nolint defsWithUnderscore]
def a0Branch (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) : ℝ :=
  if hK : 0 < K then
    let i₀ : Fin K := ⟨0, hK⟩
    (m ^ (m - 1) /
      (Real.Gamma m * (Ω i₀) ^ (2 * m) * (Real.Gamma (m + 1)) ^ (K - 1))) *
      ∏ k ∈ Finset.univ.erase i₀, (m / ((Ω k) ^ 2 * (1 - μSq k))) ^ m
  else 0

/-- Definitional unfolding of `a0Branch`. -/
theorem a0Branch_def (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) :
    a0Branch K m Ω μSq =
      if hK : 0 < K then
        let i₀ : Fin K := ⟨0, hK⟩
        (m ^ (m - 1) /
          (Real.Gamma m * (Ω i₀) ^ (2 * m) * (Real.Gamma (m + 1)) ^ (K - 1))) *
          ∏ k ∈ Finset.univ.erase i₀, (m / ((Ω k) ^ 2 * (1 - μSq k))) ^ m
      else 0 := by
  rfl

/-- For integer fading severity `m : ℕ`, `a0Branch` matches Eq. (10c) verbatim with
`(m.factorial : ℝ) ^ (K - 1)`. -/
theorem a0Branch_natCast {K : ℕ} (hK : 0 < K) (m : ℕ) (Ω μSq : Fin K → ℝ) :
    a0Branch K (m : ℝ) Ω μSq =
      let i₀ : Fin K := ⟨0, hK⟩
      ((m : ℝ) ^ ((m : ℝ) - 1) /
        (Real.Gamma (m : ℝ) * (Ω i₀) ^ (2 * (m : ℝ)) * (m.factorial : ℝ) ^ (K - 1))) *
        ∏ k ∈ Finset.univ.erase i₀, ((m : ℝ) / ((Ω k) ^ 2 * (1 - μSq k))) ^ (m : ℝ) := by
  rw [a0Branch_def, dite_eq_left hK, Real.Gamma_nat_eq_factorial]

/-- `a0Branch` is strictly positive under valid physical branch parameters (`0 < K`, `0 < m`,
`0 < Ω k`, `μSq k < 1`). -/
theorem a0Branch_pos {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ : ∀ k, μSq k < 1) :
    0 < a0Branch K m Ω μSq := by
  rw [a0Branch_def, dite_eq_left hK]
  dsimp only
  refine mul_pos (div_pos (Real.rpow_pos_of_pos hm _)
    (mul_pos (mul_pos (Real.Gamma_pos_of_pos hm) (Real.rpow_pos_of_pos (hΩ _) _))
      (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _))) ?_
  refine Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos ?_ _
  exact div_pos hm (mul_pos (sq_pos_of_pos (hΩ k)) (sub_pos.mpr (hμ k)))

/-- Stage-1 matched Gamma shape parameter `α_j^{FAS} = K * m_j` where `K = L / M`
(Eq. (10b)). -/
@[nolint defsWithUnderscore]
def alphaBranch (K : ℕ) (m : ℝ) : ℝ := (K : ℝ) * m

/-- Definitional unfolding of `alphaBranch`. -/
theorem alphaBranch_def (K : ℕ) (m : ℝ) : alphaBranch K m = (K : ℝ) * m := by rfl

/-- `alphaBranch K m > 0` when `0 < K` and `0 < m`. -/
theorem alphaBranch_pos {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m) :
    0 < alphaBranch K m := by
  rw [alphaBranch_def]
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  exact mul_pos hK' hm

/-- Stage-1 matched Gamma scale parameter
`β_j^{FAS} = (1 / (Γ(α_j^{FAS}) * a_{0,j} * α_j^{FAS})) ^ (1 / α_j^{FAS})` (Eq. (10b)). -/
@[nolint defsWithUnderscore]
def betaBranch (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) : ℝ :=
  let α := alphaBranch K m
  (1 / (Real.Gamma α * a0Branch K m Ω μSq * α)) ^ (1 / α)

/-- Definitional unfolding of `betaBranch`. -/
theorem betaBranch_def (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) :
    betaBranch K m Ω μSq =
      (1 / (Real.Gamma (alphaBranch K m) * a0Branch K m Ω μSq * alphaBranch K m)) ^
        (1 / alphaBranch K m) := by
  rfl

/-- `betaBranch` is strictly positive under valid physical branch parameters. -/
theorem betaBranch_pos {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ : ∀ k, μSq k < 1) :
    0 < betaBranch K m Ω μSq := by
  rw [betaBranch_def]
  have hα := alphaBranch_pos hK hm
  have ha0 := a0Branch_pos hK hm hΩ hμ
  exact Real.rpow_pos_of_pos
    (div_pos one_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos hα) ha0) hα)) _

/-- Stage-2 matched MGC-FAS Gamma shape parameter `α_{MGC} = K * ∑_{j=1}^M m_j` where `K = L / M`
(Eq. (10a)). -/
@[nolint defsWithUnderscore]
def alphaMGC {M : ℕ} (K : ℕ) (m : Fin M → ℝ) : ℝ := (K : ℝ) * ∑ j : Fin M, m j

/-- Definitional unfolding of `alphaMGC`. -/
theorem alphaMGC_def {M : ℕ} (K : ℕ) (m : Fin M → ℝ) :
    alphaMGC K m = (K : ℝ) * ∑ j : Fin M, m j := by rfl

/-- `alphaMGC` equals the sum of branch shape parameters `∑ j, alphaBranch K (m j)`. -/
theorem alphaMGC_eq_sum_alphaBranch {M : ℕ} (K : ℕ) (m : Fin M → ℝ) :
    alphaMGC K m = ∑ j : Fin M, alphaBranch K (m j) := by
  simp [alphaMGC_def, alphaBranch_def, Finset.mul_sum]

/-- `alphaMGC K m > 0` for `0 < M`, `0 < K`, and `0 < m j`. -/
theorem alphaMGC_pos {M K : ℕ} (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ}
    (hm : ∀ j, 0 < m j) : 0 < alphaMGC K m := by
  rw [alphaMGC_eq_sum_alphaBranch]
  exact Finset.sum_pos (fun j _ ↦ alphaBranch_pos hK (hm j))
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩

/-- Stage-2 matched MGC-FAS Gamma scale parameter
`β_{MGC} = (1 / ∏_j (1 / (β_j^{FAS})^{α_j^{FAS}})) ^ (1 / α_{MGC})` (Eq. (10a)). -/
@[nolint defsWithUnderscore]
def betaMGC {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) : ℝ :=
  (1 / ∏ j : Fin M, (1 / (betaBranch K (m j) (Ω j) (μSq j)) ^ (alphaBranch K (m j)))) ^
    (1 / alphaMGC K m)

/-- Definitional unfolding of `betaMGC`. -/
theorem betaMGC_def {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) :
    betaMGC K m Ω μSq =
      (1 / ∏ j : Fin M, (1 / (betaBranch K (m j) (Ω j) (μSq j)) ^ (alphaBranch K (m j)))) ^
        (1 / alphaMGC K m) := by
  rfl

/-- Simplified product form `β_{MGC} = (∏_j (β_j^{FAS})^{α_j^{FAS}}) ^ (1 / α_{MGC})`. -/
theorem betaMGC_eq_prod_rpow {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) :
    betaMGC K m Ω μSq =
      (∏ j : Fin M, (betaBranch K (m j) (Ω j) (μSq j)) ^ (alphaBranch K (m j))) ^
        (1 / alphaMGC K m) := by
  rw [betaMGC_def]
  congr 2
  simp [one_div, Finset.prod_inv_distrib]

/-- `betaMGC` is strictly positive under valid physical parameters. -/
theorem betaMGC_pos {M K : ℕ} (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ : ∀ j k, μSq j k < 1) :
    0 < betaMGC K m Ω μSq := by
  rw [betaMGC_eq_prod_rpow]
  refine Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ ?_) _
  exact Real.rpow_pos_of_pos (betaBranch_pos hK (hm j) (hΩ j) (hμ j)) _

/-- Stage-2 approximate MGC-FAS PDF `\widetilde{f}_{g_{FAS}^{MGC}}(x)` (Eq. (15a)). -/
@[nolint defsWithUnderscore]
def mgcApproxPDF {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else
    let α := alphaMGC K m
    let β := betaMGC K m Ω μSq
    x ^ (α - 1) / (Real.Gamma α * β ^ α) * Real.exp (-(x / β))

/-- Definitional unfolding of `mgcApproxPDF`. -/
theorem mgcApproxPDF_def {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) (x : ℝ) :
    mgcApproxPDF K m Ω μSq x =
      if x ≤ 0 then 0
      else
        let α := alphaMGC K m
        let β := betaMGC K m Ω μSq
        x ^ (α - 1) / (Real.Gamma α * β ^ α) * Real.exp (-(x / β)) := by
  rfl

/-- Stage-2 approximate MGC-FAS CDF `\widetilde{F}_{g_{FAS}^{MGC}}(x) = γ(α_{MGC}, x / β_{MGC}) /
Γ(α_{MGC})` (Eq. (15b)). -/
@[nolint defsWithUnderscore]
def mgcApproxCDF {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) (x : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma (alphaMGC K m) (x / betaMGC K m Ω μSq) /
    Real.Gamma (alphaMGC K m)

/-- Definitional unfolding of `mgcApproxCDF`. -/
theorem mgcApproxCDF_def {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) (x : ℝ) :
    mgcApproxCDF K m Ω μSq x =
      TauCeti.lowerIncompleteGamma (alphaMGC K m) (x / betaMGC K m Ω μSq) /
        Real.Gamma (alphaMGC K m) := by
  rfl

/-- Proposed closed-form MGC-FAS outage probability approximation
`P_{out}^{MGC}(γ_{th}) ≈ γ(α_{MGC}, γ_{th} / (β_{MGC} * γ̄)) / Γ(α_{MGC})`
(`Proposition 1`, Eq. (9)). -/
@[nolint defsWithUnderscore]
def mgcApproxOP {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ)
    (γBar γTh : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma (alphaMGC K m) (γTh / (betaMGC K m Ω μSq * γBar)) /
    Real.Gamma (alphaMGC K m)

/-- Definitional unfolding of `mgcApproxOP`. -/
theorem mgcApproxOP_def {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ)
    (γBar γTh : ℝ) :
    mgcApproxOP K m Ω μSq γBar γTh =
      TauCeti.lowerIncompleteGamma (alphaMGC K m) (γTh / (betaMGC K m Ω μSq * γBar)) /
        Real.Gamma (alphaMGC K m) := by
  rfl

/-- `mgcApproxOP` equals `mgcApproxCDF` evaluated at `γTh / γBar` (`Main.tex:434`). -/
theorem mgcApproxOP_eq_mgcApproxCDF {M : ℕ} (K : ℕ) (m : Fin M → ℝ)
    (Ω μSq : Fin M → Fin K → ℝ) (γBar γTh : ℝ) :
    mgcApproxOP K m Ω μSq γBar γTh = mgcApproxCDF K m Ω μSq (γTh / γBar) := by
  rw [mgcApproxOP_def, mgcApproxCDF_def, div_div, mul_comm (betaMGC K m Ω μSq) γBar]

/-- Proposed closed-form asymptotic MGC-FAS outage probability
`P_{out}^{MGC,∞}(γ_{th}) = (γ_{th} / (β_{MGC} * γ̄))^{α_{MGC}} / (α_{MGC} * Γ(α_{MGC}))`
(`Proposition 2`, Eq. (11)). -/
@[nolint defsWithUnderscore]
def mgcAsymptoticOP {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ)
    (γBar γTh : ℝ) : ℝ :=
  let α := alphaMGC K m
  let β := betaMGC K m Ω μSq
  (γTh / (β * γBar)) ^ α / (α * Real.Gamma α)

/-- Definitional unfolding of `mgcAsymptoticOP`. -/
theorem mgcAsymptoticOP_def {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ)
    (γBar γTh : ℝ) :
    mgcAsymptoticOP K m Ω μSq γBar γTh =
      (γTh / (betaMGC K m Ω μSq * γBar)) ^ (alphaMGC K m) /
        (alphaMGC K m * Real.Gamma (alphaMGC K m)) := by
  rfl

/-- Array gain parameter `G_c` in the high-SNR parameterization `OP^∞ = G_c * γ̄^{-G_d}`
(`Main.tex:285`, Eq. (11)). -/
@[nolint defsWithUnderscore]
def mgcArrayGain {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) (γTh : ℝ) : ℝ :=
  let α := alphaMGC K m
  let β := betaMGC K m Ω μSq
  (γTh / β) ^ α / (α * Real.Gamma α)

/-- Definitional unfolding of `mgcArrayGain`. -/
theorem mgcArrayGain_def {M : ℕ} (K : ℕ) (m : Fin M → ℝ) (Ω μSq : Fin M → Fin K → ℝ) (γTh : ℝ) :
    mgcArrayGain K m Ω μSq γTh =
      (γTh / betaMGC K m Ω μSq) ^ (alphaMGC K m) /
        (alphaMGC K m * Real.Gamma (alphaMGC K m)) := by
  rfl

/-! ### Literal formula definitions for `README.md#formalization-notes` counterexamples -/

/-- Literal printed prefactor/exponent integral from Eq. (5)/Eq. (7)
(`Main.tex:225,238`) with `(2^m * m) / (Γ(m) * Ω_1^{2m}) * r_1^{2m}` instead of
`(2 * m^m) / (Γ(m) * Ω_1^{2m}) * r_1^{2m - 1}`. -/
@[nolint defsWithUnderscore]
def literalPaperBranchIntegral (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) (x : ℝ) : ℝ :=
  if hK : 0 < K then
    if x ≤ 0 then 0
    else
      let i₀ : Fin K := ⟨0, hK⟩
      (2 ^ m * m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) *
        ∫ r in (0 : ℝ)..Real.sqrt x,
          r ^ (2 * m) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
            ∏ k ∈ Finset.univ.erase i₀,
              (1 - Real.marcumQReal m
                (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
                (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))))
  else 0

/-- Definitional unfolding of `literalPaperBranchIntegral`. -/
theorem literalPaperBranchIntegral_def (K : ℕ) (m : ℝ) (Ω μSq : Fin K → ℝ) (x : ℝ) :
    literalPaperBranchIntegral K m Ω μSq x =
      if hK : 0 < K then
        if x ≤ 0 then 0
        else
          let i₀ : Fin K := ⟨0, hK⟩
          (2 ^ m * m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) *
            ∫ r in (0 : ℝ)..Real.sqrt x,
              r ^ (2 * m) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
                ∏ k ∈ Finset.univ.erase i₀,
                  (1 - Real.marcumQReal m
                    (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
                    (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))))
      else 0 := by
  rfl

/-- Literal printed linear coefficient `c_0` in Eq. (16) (`Main.tex:422`),
`c_0 = (∏_j 1 / (Γ(α_j) * β_j^{α_j})) / Γ(∑_j α_j)`, which retains uncancelled `Γ(α_j)` factors in
the product denominator relative to `\widetilde{c}_0^{-1} = 1 / (Γ(α_{MGC}) * β_{MGC}^{α_{MGC}})`
in Eq. (15a) and Eq. (10a). -/
@[nolint defsWithUnderscore]
def literalApeq5Coeff {M : ℕ} (α β : Fin M → ℝ) : ℝ :=
  (∏ j : Fin M, (1 / (Real.Gamma (α j) * (β j) ^ (α j)))) /
    Real.Gamma (∑ j : Fin M, α j)

/-- Definitional unfolding of `literalApeq5Coeff`. -/
theorem literalApeq5Coeff_def {M : ℕ} (α β : Fin M → ℝ) :
    literalApeq5Coeff α β =
      (∏ j : Fin M, (1 / (Real.Gamma (α j) * (β j) ^ (α j)))) /
        Real.Gamma (∑ j : Fin M, α j) := by
  rfl

end Papers.arxiv_2309_08441

end
