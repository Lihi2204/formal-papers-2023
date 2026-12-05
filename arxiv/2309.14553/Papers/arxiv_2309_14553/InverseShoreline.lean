module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Oleksandr
   Bobrovnikov, Noah Palmer, Ekaterina Pniushkova, Daniel Abramowicz, "Inverse non-linear
   problem of the long wave run-up on coast", arXiv:2309.14553 (v1),
   https://arxiv.org/abs/2309.14553. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2309_14553.ShorelineEquation
public import Papers.arxiv_2309_14553.SupportRecovery

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Inversion of the Shoreline Transform and End-to-End Support Recovery

Formalization of the inverse transform derivation in Section 4 (*"Solution to the Inverse
problem"*, `final.tex` lines 280–335) and end-to-end initial wave support recovery in Section 5
(*"Estimate of the shape of the incoming wave"*, `final.tex` lines 384–415) of Rybkin, Pelinovsky,
Bobrovnikov, Palmer, Pniushkova, and Abramowicz (`arXiv:2309.14553v1`).

## Main declarations

* `Papers.arxiv_2309_14553.inverse_hankel_from_shoreline`: inversion of the direct
  Fourier-cosine / modified-Hankel shoreline relation (`Eqs. (4.8)–(4.11)`) via
  `fourierCosineTransform_involutive`, `modifiedHankelTransform_involutive_of_neg_half_le`,
  Poisson's integral representation `Real.besselJ_eq_poisson_integral`, and Fubini's theorem.
* `Papers.arxiv_2309_14553.the_shoreline_equation`,
  `Papers.arxiv_2309_14553.the_shoreline_equation_sq`: **The Shoreline Equation** (`Eq. (4.14)`,
  with the corrected left-hand argument `ψ₀(σ⁴)` / `ψ₀(s²)`), expressing the initial energy
  profile via the singular Abel-type integral operator `abelOperator (1 / 2 - 1 / m)`.
* `Papers.arxiv_2309_14553.posSupportInf_comp_sq`,
  `Papers.arxiv_2309_14553.posSupportInf_eq_sq_posSupportInf_comp_sq`: exact quadratic scaling
  relation `posSupportInf (fun s ↦ f (s ^ 2)) = Real.sqrt (posSupportInf f)` and
  `posSupportInf f = (posSupportInf (fun s ↦ f (s ^ 2))) ^ 2`.
* `Papers.arxiv_2309_14553.end_to_end_support_recovery_of_two_lt`,
  `Papers.arxiv_2309_14553.end_to_end_support_recovery_of_m_eq_two`: end-to-end recovery of the
  initial physical displacement support infimum `posSupportInf η₀` directly from the shoreline
  energy record `ψ_shoreline` for general power-shaped bays (`m > 2`) and parabolic bays (`m = 2`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set Filter
open scoped Topology Real

public section

namespace Papers.arxiv_2309_14553

/-! ### 1. Continuity and Fourier–Hankel Inversion Helpers -/

private lemma integrableOn_abs_mul_rpow_of_compactSupport {ν : ℝ} (hν : -1 / 2 < ν)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    IntegrableOn (fun r ↦ |f r| * r ^ (2 * ν + 1)) (Set.Ioi 0) := by
  have hexp : 0 < 2 * ν + 1 := by linarith
  have hcont_abs : Continuous fun r : ℝ ↦ |f r| * |r| ^ (2 * ν + 1) :=
    hf_cont.norm.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hexp.le)
  have hsupp_abs : HasCompactSupport fun r : ℝ ↦ |f r| * |r| ^ (2 * ν + 1) :=
    hf_supp.norm.mul_right
  have hint_all : Integrable fun r : ℝ ↦ |f r| * |r| ^ (2 * ν + 1) :=
    hcont_abs.integrable_of_hasCompactSupport hsupp_abs
  refine hint_all.integrableOn.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos (mem_Ioi.mp hr)]

private lemma continuousOn_modifiedHankelTransform_of_pos {ν : ℝ} (hν : 0 < ν)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ContinuousOn (modifiedHankelTransform ν f) (Set.Ioi 0) := by
  have hν_gt : -1 / 2 < ν := by linarith
  have hΓ_pos : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hf_int : IntegrableOn (fun r ↦ |f r| * r ^ (2 * ν + 1)) (Set.Ioi 0) :=
    integrableOn_abs_mul_rpow_of_compactSupport hν_gt hf_cont hf_supp
  intro x₀ hx₀
  obtain ⟨a, ha0, hax₀⟩ := exists_between (mem_Ioi.mp hx₀)
  set b : ℝ := x₀ + 1
  set C : ℝ := (b / 2) ^ ν / Real.Gamma (ν + 1)
  have hdom : ContinuousOn
      (fun x : ℝ ↦ ∫ r in Set.Ioi (0 : ℝ), f r * Real.besselJ ν (x * r) * r ^ (ν + 1))
      (Set.Ioo a b) := by
    refine continuousOn_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (bound := fun r ↦ C * (|f r| * r ^ (2 * ν + 1))) ?_ ?_ (hf_int.const_mul C) ?_
    · intro x hx
      have hx0 : 0 < x := lt_trans ha0 hx.1
      have hc : ContinuousOn (fun r : ℝ ↦ f r * Real.besselJ ν (x * r) * r ^ (ν + 1))
          (Set.Ioi 0) := by
        intro r hr
        have hr0 : 0 < r := mem_Ioi.mp hr
        have hb : ContinuousAt (fun t : ℝ ↦ Real.besselJ ν (x * t)) r :=
          ContinuousAt.comp (g := Real.besselJ ν) (f := fun t : ℝ ↦ x * t)
            ((Real.hasDerivAt_besselJ ν (mul_pos hx0 hr0)).continuousAt)
            (continuousAt_const.mul continuousAt_id)
        have hp : ContinuousAt (fun t : ℝ ↦ t ^ (ν + 1)) r :=
          continuousAt_id.rpow_const (Or.inl hr0.ne')
        exact ((hf_cont.continuousAt.mul hb).mul hp).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · intro x hx
      have hx0 : 0 < x := lt_trans ha0 hx.1
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hJ := Real.abs_besselJ_le_div_Gamma hν_gt (mul_pos hx0 hr0)
      have hxr_le : (x * r / 2) ^ ν ≤ (b / 2) ^ ν * r ^ ν := by
        calc (x * r / 2) ^ ν
            = (x / 2 * r) ^ ν := by ring_nf
          _ = (x / 2) ^ ν * r ^ ν := Real.mul_rpow (div_nonneg hx0.le two_pos.le) hr0.le
          _ ≤ (b / 2) ^ ν * r ^ ν := by gcongr; exact hx.2.le
      have hrpow : r ^ ν * r ^ (ν + 1) = r ^ (2 * ν + 1) := by
        rw [← Real.rpow_add hr0]
        congr 1
        ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
      calc |f r| * |Real.besselJ ν (x * r)| * r ^ (ν + 1)
          ≤ |f r| * ((x * r / 2) ^ ν / Real.Gamma (ν + 1)) * r ^ (ν + 1) := by gcongr
        _ ≤ |f r| * (((b / 2) ^ ν * r ^ ν) / Real.Gamma (ν + 1)) * r ^ (ν + 1) := by gcongr
        _ = C * (|f r| * (r ^ ν * r ^ (ν + 1))) := by dsimp [C]; ring
        _ = C * (|f r| * r ^ (2 * ν + 1)) := by rw [hrpow]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := mem_Ioi.mp hr
      intro x hx
      have hb : ContinuousAt (fun t : ℝ ↦ Real.besselJ ν (t * r)) x :=
        ContinuousAt.comp (g := Real.besselJ ν) (f := fun t : ℝ ↦ t * r)
          ((Real.hasDerivAt_besselJ ν (mul_pos (lt_trans ha0 hx.1) hr0)).continuousAt)
          (continuousAt_id.mul continuousAt_const)
      exact ((continuousAt_const.mul hb).mul continuousAt_const).continuousWithinAt
  have hcont_on : ContinuousOn (modifiedHankelTransform ν f) (Set.Ioo a b) := by
    have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ (-ν)) (Set.Ioo a b) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (lt_trans ha0 hx.1).ne'
    exact hrpow.mul hdom
  exact (hcont_on.continuousAt (Ioo_mem_nhds hax₀ (by dsimp [b]; linarith))).continuousWithinAt

private lemma continuous_posCutoff_hankel {m : ℝ} (hm : 0 < m)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Continuous (fun k : ℝ ↦
      if 0 < k then k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) f (2 * k) else 0) := by
  set ν : ℝ := 1 / m
  have hν_pos : 0 < ν := by dsimp [ν]; positivity
  have hν_gt : -1 / 2 < ν := by linarith
  have hexp_pos : 0 < 1 + 2 / m := by positivity
  let g : ℝ → ℝ := fun k ↦
    if 0 < k then k ^ (1 + 2 / m) * modifiedHankelTransform ν f (2 * k) else 0
  rw [continuous_iff_continuousAt]
  intro k₀
  rcases lt_trichotomy k₀ 0 with hk₀_neg | rfl | hk₀_pos
  · have hev : g =ᶠ[𝓝 k₀] 0 := by
      filter_upwards [Iio_mem_nhds hk₀_neg] with k hk
      simp [g, not_lt.mpr (mem_Iio.mp hk).le]
    rw [continuousAt_congr hev]
    exact continuousAt_const
  · set M : ℝ := (2 ^ (-ν) / Real.Gamma (ν + 1)) *
      ∫ r in Set.Ioi (0 : ℝ), |f r| * r ^ (2 * ν + 1)
    have hf_int : IntegrableOn (fun r ↦ |f r| * r ^ (2 * ν + 1)) (Set.Ioi 0) :=
      integrableOn_abs_mul_rpow_of_compactSupport hν_gt hf_cont hf_supp
    have hM_nn : 0 ≤ M :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg two_pos.le _)
        (Real.Gamma_pos_of_pos (by linarith)).le)
        (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
          mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mem_Ioi.mp hr).le _))
    have hg0 : g 0 = 0 := by simp [g]
    have hbound : ∀ k : ℝ, |g k| ≤ M * |k| ^ (1 + 2 / m) := by
      intro k
      dsimp [g]
      split_ifs with hk
      · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk _), abs_of_pos hk, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_modifiedHankelTransform_le hν_gt (mul_pos two_pos hk) hf_int)
          (Real.rpow_nonneg hk.le _)
      · rw [abs_zero]
        exact mul_nonneg hM_nn (Real.rpow_nonneg (abs_nonneg k) _)
    have hlim_bound : Tendsto (fun k : ℝ ↦ M * |k| ^ (1 + 2 / m)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun k : ℝ ↦ M * |k| ^ (1 + 2 / m) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hexp_pos.le)
      simpa [Real.zero_rpow hexp_pos.ne'] using hc.tendsto 0
    have hlim_neg : Tendsto (fun k : ℝ ↦ -(M * |k| ^ (1 + 2 / m))) (𝓝 0) (𝓝 0) := by
      simpa using hlim_bound.neg
    rw [ContinuousAt]
    change Tendsto g (𝓝 0) (𝓝 (g 0))
    rw [hg0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_neg hlim_bound
      (fun k ↦ neg_le_of_abs_le (hbound k)) (fun k ↦ le_of_abs_le (hbound k))
  · have hcont_hankel : ContinuousOn (modifiedHankelTransform ν f) (Set.Ioi 0) :=
      continuousOn_modifiedHankelTransform_of_pos hν_pos hf_cont hf_supp
    have hcont_on : ContinuousOn (fun k : ℝ ↦ k ^ (1 + 2 / m) * modifiedHankelTransform ν f (2 * k))
        (Set.Ioi 0) := by
      have hp : ContinuousOn (fun k : ℝ ↦ k ^ (1 + 2 / m)) (Set.Ioi 0) :=
        continuousOn_id.rpow_const fun k hk ↦ Or.inl (mem_Ioi.mp hk).ne'
      have hh : ContinuousOn (fun k : ℝ ↦ modifiedHankelTransform ν f (2 * k)) (Set.Ioi 0) :=
        hcont_hankel.comp (continuous_const.mul continuous_id).continuousOn
          fun k hk ↦ mul_pos two_pos (mem_Ioi.mp hk)
      exact hp.mul hh
    have hev : g =ᶠ[𝓝 k₀] fun k : ℝ ↦ k ^ (1 + 2 / m) * modifiedHankelTransform ν f (2 * k) := by
      filter_upwards [Ioi_mem_nhds hk₀_pos] with k hk
      simp [g, mem_Ioi.mp hk]
    rw [continuousAt_congr hev]
    exact hcont_on.continuousAt (Ioi_mem_nhds hk₀_pos)

private lemma modifiedHankel_eq_fourierCosine_of_direct {m : ℝ} (hm : 0 < m)
    {ψ₀ ψ_shoreline : ℝ → ℝ}
    (hψ₀_cont : Continuous (fun r ↦ ψ₀ (r ^ 2)))
    (hψ₀_supp : HasCompactSupport (fun r ↦ ψ₀ (r ^ 2)))
    (hg_int : IntegrableOn
      (fun k ↦ k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k))
      (Set.Ioi 0))
    (hψs_int : IntegrableOn (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) (Set.Ioi 0))
    (h_direct : ∀ ξ ≥ 0,
      ψ_shoreline (bayFreqScale m * ξ) =
        (2 ^ (2 + 1 / m) / Real.Gamma (1 / m + 1)) *
          fourierCosineTransform
            (fun k ↦ k ^ (1 + 2 / m) *
              modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k)) ξ) :
    ∀ {k : ℝ}, 0 < k →
      modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k) =
        (Real.Gamma (1 + 1 / m) / (2 ^ (1 / m) * k ^ (1 + 2 / m))) *
          fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) k := by
  let ψ_hat : ℝ → ℝ := fun r ↦ ψ₀ (r ^ 2)
  let g_pos : ℝ → ℝ := fun k ↦
    if 0 < k then k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) ψ_hat (2 * k) else 0
  have hg_pos_cont : Continuous g_pos := continuous_posCutoff_hankel hm hψ₀_cont hψ₀_supp
  have hg_pos_int : IntegrableOn g_pos (Set.Ioi 0) := by
    refine hg_int.congr_fun (fun k hk ↦ ?_) measurableSet_Ioi
    simp only [g_pos, mem_Ioi.mp hk, ↓reduceIte, ψ_hat]
  have hfc_g_eq : ∀ ξ : ℝ,
      fourierCosineTransform g_pos ξ =
        fourierCosineTransform
          (fun k ↦ k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) ψ_hat (2 * k)) ξ := by
    intro ξ
    simp only [fourierCosineTransform_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    simp only [g_pos, mem_Ioi.mp hk, ↓reduceIte]
  set C₀ : ℝ := 2 ^ (2 + 1 / m) / Real.Gamma (1 / m + 1)
  have hC₀_pos : 0 < C₀ :=
    div_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity))
  have hfc_g_int : IntegrableOn (fourierCosineTransform g_pos) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (hψs_int.const_mul C₀⁻¹) (fun ξ hξ ↦ ?_) measurableSet_Ioi
    have hdir := h_direct ξ (mem_Ioi.mp hξ).le
    rw [← hfc_g_eq ξ] at hdir
    change C₀⁻¹ * ψ_shoreline (bayFreqScale m * ξ) = fourierCosineTransform g_pos ξ
    rw [hdir, ← mul_assoc, inv_mul_cancel₀ hC₀_pos.ne', one_mul]
  intro k hk
  have hinv := fourierCosineTransform_involutive hg_pos_cont hg_pos_int hfc_g_int hk.le
  have hg_pos_k : g_pos k = k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) ψ_hat (2 * k) := by
    simp [g_pos, hk]
  rw [hg_pos_k] at hinv
  have hfc_shore :
      fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) k =
        C₀ * fourierCosineTransform (fourierCosineTransform g_pos) k := by
    rw [fourierCosineTransform_apply, fourierCosineTransform_apply, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    have hdir := h_direct ξ (mem_Ioi.mp hξ).le
    rw [← hfc_g_eq ξ] at hdir
    have hcos : 2 * Real.pi * k * ξ = 2 * Real.pi * ξ * k := by ring
    rw [hdir, hcos]
    ring
  have h2pow : (2 : ℝ) ^ (2 + 1 / m) = 4 * (2 : ℝ) ^ (1 / m) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_add two_pos]
  have hk_ne : k ^ (1 + 2 / m) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  have h2m_ne : (2 : ℝ) ^ (1 / m) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hΓ_eq : Real.Gamma (1 / m + 1) = Real.Gamma (1 + 1 / m) := by ring_nf
  have hΓ_ne : Real.Gamma (1 + 1 / m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  calc modifiedHankelTransform (1 / m) ψ_hat (2 * k)
      = (k ^ (1 + 2 / m))⁻¹ *
          (k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) ψ_hat (2 * k)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
    _ = (k ^ (1 + 2 / m))⁻¹ * (4 * fourierCosineTransform (fourierCosineTransform g_pos) k) := by
        rw [hinv]
    _ = (Real.Gamma (1 + 1 / m) / (2 ^ (1 / m) * k ^ (1 + 2 / m))) *
          (C₀ * fourierCosineTransform (fourierCosineTransform g_pos) k) := by
        change (k ^ (1 + 2 / m))⁻¹ * (4 * fourierCosineTransform (fourierCosineTransform g_pos) k) =
          (Real.Gamma (1 + 1 / m) / (2 ^ (1 / m) * k ^ (1 + 2 / m))) *
            ((2 ^ (2 + 1 / m) / Real.Gamma (1 / m + 1)) *
              fourierCosineTransform (fourierCosineTransform g_pos) k)
        rw [h2pow, hΓ_eq]
        field_simp [hk_ne, h2m_ne, hΓ_ne]
    _ = (Real.Gamma (1 + 1 / m) / (2 ^ (1 / m) * k ^ (1 + 2 / m))) *
          fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) k := by
        rw [← hfc_shore]

private lemma integrableOn_modifiedHankel_rpow_of_direct {m : ℝ} (hm : 0 < m)
    {ψ₀ ψ_shoreline : ℝ → ℝ}
    (hψ₀_cont : Continuous (fun r ↦ ψ₀ (r ^ 2)))
    (hψ₀_supp : HasCompactSupport (fun r ↦ ψ₀ (r ^ 2)))
    (hg_int : IntegrableOn
      (fun k ↦ k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k))
      (Set.Ioi 0))
    (hψs_int : IntegrableOn (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) (Set.Ioi 0))
    (hfc_ψs_int : IntegrableOn
      (fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ))) (Set.Ioi 0))
    (h_direct : ∀ ξ ≥ 0,
      ψ_shoreline (bayFreqScale m * ξ) =
        (2 ^ (2 + 1 / m) / Real.Gamma (1 / m + 1)) *
          fourierCosineTransform
            (fun k ↦ k ^ (1 + 2 / m) *
              modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k)) ξ) :
    IntegrableOn
      (fun w ↦ modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) w * w ^ (2 * (1 / m) + 1))
      (Set.Ioi 0) := by
  let ψ_hat : ℝ → ℝ := fun r ↦ ψ₀ (r ^ 2)
  set C₁ : ℝ := Real.Gamma (1 + 1 / m) * (2 : ℝ) ^ (1 + 1 / m)
  have hint_scaled : IntegrableOn
      (fun k ↦ |(2 : ℝ)| •
        (modifiedHankelTransform (1 / m) ψ_hat (2 * k) * (2 * k) ^ (2 * (1 / m) + 1)))
      (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (hfc_ψs_int.const_mul (2 * C₁)) (fun k hk ↦ ?_) measurableSet_Ioi
    have hk0 : 0 < k := mem_Ioi.mp hk
    have hstep1 := modifiedHankel_eq_fourierCosine_of_direct hm hψ₀_cont hψ₀_supp hg_int
      hψs_int h_direct hk0
    have h2k_pow : (2 * k) ^ (2 * (1 / m) + 1) =
        (2 : ℝ) ^ (2 / m + 1) * k ^ (1 + 2 / m) := by
      rw [Real.mul_rpow two_pos.le hk0.le]
      congr 1 <;> [skip; skip] <;> congr 1 <;> ring
    have h2_ratio : (2 : ℝ) ^ (2 / m + 1) / (2 : ℝ) ^ (1 / m) = (2 : ℝ) ^ (1 + 1 / m) := by
      rw [← Real.rpow_sub two_pos]
      congr 1
      ring
    have hk_ne : k ^ (1 + 2 / m) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
    have h2m_ne : (2 : ℝ) ^ (1 / m) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    simp only [smul_eq_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [hstep1, h2k_pow]
    calc 2 * C₁ * fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) k
        = 2 * (Real.Gamma (1 + 1 / m) * ((2 : ℝ) ^ (2 / m + 1) / (2 : ℝ) ^ (1 / m))) *
            fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) k := by
          dsimp [C₁]; rw [h2_ratio]
      _ = 2 * ((Real.Gamma (1 + 1 / m) / (2 ^ (1 / m) * k ^ (1 + 2 / m))) *
            fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) k *
            ((2 : ℝ) ^ (2 / m + 1) * k ^ (1 + 2 / m))) := by
          field_simp [hk_ne, h2m_ne]
  have h2_img : (fun k : ℝ ↦ 2 * k) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext w
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨k, hk0, hkw⟩ ↦ hkw ▸ mul_pos two_pos hk0,
      fun hw0 ↦ ⟨w / 2, half_pos hw0, mul_div_cancel₀ w two_ne_zero⟩⟩
  have h2_inj : Set.InjOn (fun k : ℝ ↦ 2 * k) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h
  have h2_deriv : ∀ k ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ 2 * t) 2 (Set.Ioi (0 : ℝ)) k :=
    fun k _ ↦
      (((hasDerivAt_id' k).const_mul (2 : ℝ)).congr_deriv (mul_one (2 : ℝ))).hasDerivWithinAt
  rw [← h2_img]
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi h2_deriv h2_inj
    (fun w ↦ modifiedHankelTransform (1 / m) ψ_hat w * w ^ (2 * (1 / m) + 1))).mpr hint_scaled

/-! ### 2. Cosine & Hankel Inversion (`Eqs. (4.8)–(4.11)`) -/

/-- **Inversion of the direct shoreline transform** (`arXiv:2309.14553v1`, Eqs. `(4.8)–(4.11)`):
recovering `ψ₀(r_lam²)` as a beta-weighted integral of `ψ_shoreline(q ξ)` over `(0, r_lam / π)`
via Fourier cosine inversion, modified Hankel inversion, Poisson's integral representation for
`J_{1/m}`, and Fubini's theorem. -/
theorem inverse_hankel_from_shoreline {m : ℝ} (hm : 0 < m)
    {ψ₀ ψ_shoreline : ℝ → ℝ}
    (hψ₀_cont : Continuous (fun r ↦ ψ₀ (r ^ 2)))
    (hψ₀_supp : HasCompactSupport (fun r ↦ ψ₀ (r ^ 2)))
    (hψ₀_pos : tsupport (fun r ↦ ψ₀ (r ^ 2)) ⊆ Set.Ioi 0)
    (hg_int : IntegrableOn
      (fun k ↦ k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k))
      (Set.Ioi 0))
    (hψs_cont : Continuous ψ_shoreline)
    (hψs_int : IntegrableOn (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) (Set.Ioi 0))
    (hfc_ψs_int : IntegrableOn
      (fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ))) (Set.Ioi 0))
    (h_direct : ∀ ξ ≥ 0,
      ψ_shoreline (bayFreqScale m * ξ) =
        (2 ^ (2 + 1 / m) / Real.Gamma (1 / m + 1)) *
          fourierCosineTransform
            (fun k ↦ k ^ (1 + 2 / m) *
              modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k)) ξ)
    {r_lam : ℝ} (hr_lam : 0 < r_lam) :
    ψ₀ (r_lam ^ 2) =
      (2 * Real.sqrt Real.pi * Real.Gamma (1 + 1 / m) /
        (r_lam * Real.Gamma (1 / m + 1 / 2))) *
        ∫ ξ in (0 : ℝ)..(r_lam / Real.pi),
          (1 - (Real.pi * ξ / r_lam) ^ 2) ^ (1 / m - 1 / 2) *
            ψ_shoreline (bayFreqScale m * ξ) := by
  let ψ_hat : ℝ → ℝ := fun r ↦ ψ₀ (r ^ 2)
  let f_shore : ℝ → ℝ := fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)
  set ν : ℝ := 1 / m
  have hν_pos : 0 < ν := by dsimp [ν]; positivity
  have hν_ge : -1 / 2 ≤ ν := by linarith
  have hν_gt : -1 / 2 < ν := by linarith
  have hhankel_int := integrableOn_modifiedHankel_rpow_of_direct hm hψ₀_cont hψ₀_supp hg_int
    hψs_int hfc_ψs_int h_direct
  have hhankel_inv :
      ψ_hat r_lam = modifiedHankelTransform ν (modifiedHankelTransform ν ψ_hat) r_lam :=
    (modifiedHankelTransform_involutive_of_neg_half_le hν_ge hψ₀_cont hψ₀_supp hψ₀_pos
      hhankel_int hr_lam).symm
  have h2_img : (fun k : ℝ ↦ 2 * k) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext w
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨k, hk0, hkw⟩ ↦ hkw ▸ mul_pos two_pos hk0,
      fun hw0 ↦ ⟨w / 2, half_pos hw0, mul_div_cancel₀ w two_ne_zero⟩⟩
  have h2_inj : Set.InjOn (fun k : ℝ ↦ 2 * k) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h
  have hsub_w : (∫ w in Set.Ioi (0 : ℝ),
        modifiedHankelTransform ν ψ_hat w * Real.besselJ ν (r_lam * w) * w ^ (ν + 1)) =
      2 * ∫ k in Set.Ioi (0 : ℝ),
        modifiedHankelTransform ν ψ_hat (2 * k) * Real.besselJ ν (2 * k * r_lam) *
          (2 * k) ^ (ν + 1) := by
    conv_lhs => rw [← h2_img]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))
        (fun k _ ↦
          (((hasDerivAt_id' k).const_mul (2 : ℝ)).congr_deriv (mul_one (2 : ℝ))).hasDerivWithinAt)
        h2_inj
        (fun w : ℝ ↦ modifiedHankelTransform ν ψ_hat w * Real.besselJ ν (r_lam * w) * w ^ (ν + 1)),
      ← integral_const_mul]
    refine setIntegral_congr_fun (E := ℝ)
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) fun k _ ↦ ?_
    simp only [smul_eq_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have harg : r_lam * (2 * k) = 2 * k * r_lam := by ring
    rw [harg]
  have hpoisson_half : ∀ {k : ℝ}, 0 < k →
      Real.besselJ ν (2 * k * r_lam) =
        (2 * (k * r_lam) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) *
          ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r_lam * t) := by
    intro k hk
    have hz : 0 < 2 * k * r_lam := by positivity
    rw [Real.besselJ_eq_poisson_integral hν_gt hz]
    have hhalf : 2 * k * r_lam / 2 = k * r_lam := by ring
    have hw_int := Real.intervalIntegrable_poissonBesselJ hν_gt (2 * k * r_lam)
    have hIL : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r_lam * t)) volume (-1) 0 :=
      hw_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
    have hIR : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r_lam * t)) volume 0 1 :=
      hw_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
    have hsym : (∫ t in (-1 : ℝ)..0,
          (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r_lam * t)) =
        ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r_lam * t) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r_lam * t))
      simp only [neg_zero, neg_sq, mul_neg, Real.cos_neg] at h
      exact h.symm
    rw [hhalf, ← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hsym, ← two_mul]
    ring
  set C₂ : ℝ := 8 * Real.Gamma (1 + 1 / m) / (Real.sqrt Real.pi * Real.Gamma (1 / m + 1 / 2))
  have h_k_eq : ψ_hat r_lam = C₂ * ∫ k in Set.Ioi (0 : ℝ),
      fourierCosineTransform f_shore k *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t ^ 2) ^ (1 / m - 1 / 2) * Real.cos (2 * k * r_lam * t) := by
    rw [hhankel_inv, modifiedHankelTransform_apply, hsub_w, ← mul_assoc, ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk0 : 0 < k := mem_Ioi.mp hk
    have hstep1 := modifiedHankel_eq_fourierCosine_of_direct hm hψ₀_cont hψ₀_supp hg_int
      hψs_int h_direct hk0
    rw [hstep1, hpoisson_half hk0, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    have hkr_pow : (k * r_lam) ^ ν = k ^ ν * r_lam ^ ν := Real.mul_rpow hk0.le hr_lam.le
    have h2k_pow : (2 * k) ^ (ν + 1) = (2 : ℝ) ^ (ν + 1) * k ^ (ν + 1) :=
      Real.mul_rpow two_pos.le hk0.le
    have hr_cancel : r_lam ^ (-ν) * r_lam ^ ν = 1 := by
      rw [← Real.rpow_add hr_lam, neg_add_cancel, Real.rpow_zero]
    have hk_cancel : k ^ ν * k ^ (ν + 1) * (k ^ (1 + 2 / m))⁻¹ = 1 := by
      rw [← Real.rpow_add hk0, ← Real.rpow_neg hk0.le, ← Real.rpow_add hk0]
      have hexp : ν + (ν + 1) + -(1 + 2 / m) = 0 := by dsimp [ν]; ring
      rw [hexp, Real.rpow_zero]
    have h2_cancel : ((2 : ℝ) ^ ν)⁻¹ * (2 : ℝ) ^ (ν + 1) = 2 := by
      rw [← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
      have hexp : -ν + (ν + 1) = 1 := by ring
      rw [hexp, Real.rpow_one]
    have hΓ1 : Real.Gamma (1 + 1 / m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hΓ2 : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2m_ne : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hk12_ne : k ^ (1 + 2 / m) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
    rw [hkr_pow, h2k_pow]
    dsimp [C₂, ν]
    calc r_lam ^ (-ν) * 2 *
          ((Real.Gamma (1 + 1 / m) / (2 ^ ν * k ^ (1 + 2 / m))) *
            fourierCosineTransform f_shore k *
            (2 * (k ^ ν * r_lam ^ ν) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
              ∫ t in Set.Ioo (0 : ℝ) 1,
                (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r_lam * t)) *
            (2 ^ (ν + 1) * k ^ (ν + 1)))
        = (r_lam ^ (-ν) * r_lam ^ ν) * (k ^ ν * k ^ (ν + 1) * (k ^ (1 + 2 / m))⁻¹) *
            (((2 : ℝ) ^ ν)⁻¹ * (2 : ℝ) ^ (ν + 1)) *
            (4 * Real.Gamma (1 + 1 / m) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) *
            (fourierCosineTransform f_shore k *
              ∫ t in Set.Ioo (0 : ℝ) 1,
                (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r_lam * t)) := by
          field_simp [hΓ1, hΓ2, hpi, h2m_ne, hk12_ne]
          have hcos_eq : (∫ t in Set.Ioo (0 : ℝ) 1,
                (1 - t ^ 2) ^ ((ν * 2 - 1) / 2) * Real.cos (2 * t * k * r_lam)) =
              ∫ t in Set.Ioo (0 : ℝ) 1,
                (1 - t ^ 2) ^ ((ν * 2 - 1) / 2) * Real.cos (2 * k * r_lam * t) :=
            setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring_nf
          rw [hcos_eq]
          ring
      _ = 1 * 1 * 2 *
            (4 * Real.Gamma (1 + 1 / m) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) *
            (fourierCosineTransform f_shore k *
              ∫ t in Set.Ioo (0 : ℝ) 1,
                (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r_lam * t)) := by
          rw [hr_cancel, hk_cancel, h2_cancel]
      _ = (8 * Real.Gamma (1 + 1 / m) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) *
            (fourierCosineTransform f_shore k *
              ∫ t in Set.Ioo (0 : ℝ) 1,
                (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r_lam * t)) := by
          ring
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let ρ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℝ × ℝ → ℝ := fun p ↦
    fourierCosineTransform f_shore p.1 *
      ((1 - p.2 ^ 2) ^ (1 / m - 1 / 2) * Real.cos (2 * p.1 * r_lam * p.2))
  have hw_ioo : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (1 / m - 1 / 2)) (Set.Ioo 0 1) := by
    have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := 1 / m + 1 / 2) (by positivity)
    rw [show 1 / m + 1 / 2 - 1 = 1 / m - 1 / 2 by ring] at h
    exact h.mono_set (Set.Ioo_subset_Ioo (by norm_num) le_rfl)
  have hF_int : Integrable F (μ.prod ρ) := by
    have hsm : AEStronglyMeasurable F (μ.prod ρ) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fourierCosineTransform f_shore p.1)
          (μ.prod ρ) :=
        hfc_ψs_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      have h2 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (1 - p.2 ^ 2) ^ (1 / m - 1 / 2) * Real.cos (2 * p.1 * r_lam * p.2))
          (μ.prod ρ) :=
        (((measurable_const.sub (measurable_snd.pow_const 2)).pow_const _).mul
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Real.cos (2 * p.1 * r_lam * p.2)).measurable).aestronglyMeasurable
      exact h1.mul h2
    have hdom : Integrable
        (fun p : ℝ × ℝ ↦ ‖fourierCosineTransform f_shore p.1‖ * (1 - p.2 ^ 2) ^ (1 / m - 1 / 2))
        (μ.prod ρ) :=
      hfc_ψs_int.norm.mul_prod hw_ioo
    refine hdom.mono' hsm ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with p hp2
    have h1t : 0 ≤ (1 - p.2 ^ 2) ^ (1 / m - 1 / 2) :=
      Real.rpow_nonneg (by nlinarith [hp2.1, hp2.2]) _
    dsimp only [F]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1t]
    calc |fourierCosineTransform f_shore p.1| *
          ((1 - p.2 ^ 2) ^ (1 / m - 1 / 2) * |Real.cos (2 * p.1 * r_lam * p.2)|)
        ≤ |fourierCosineTransform f_shore p.1| * ((1 - p.2 ^ 2) ^ (1 / m - 1 / 2) * 1) := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = |fourierCosineTransform f_shore p.1| * (1 - p.2 ^ 2) ^ (1 / m - 1 / 2) := by ring
  have hfub : (∫ k in Set.Ioi (0 : ℝ),
        fourierCosineTransform f_shore k *
          ∫ t in Set.Ioo (0 : ℝ) 1,
            (1 - t ^ 2) ^ (1 / m - 1 / 2) * Real.cos (2 * k * r_lam * t)) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (1 - t ^ 2) ^ (1 / m - 1 / 2) *
          fourierCosineTransform (fourierCosineTransform f_shore) (r_lam * t / Real.pi) := by
    have hswap := MeasureTheory.integral_integral_swap (f := fun k t ↦ F (k, t)) hF_int
    have hlhs : (∫ k, ∫ t, F (k, t) ∂ρ ∂μ) =
        ∫ k in Set.Ioi (0 : ℝ),
          fourierCosineTransform f_shore k *
            ∫ t in Set.Ioo (0 : ℝ) 1,
              (1 - t ^ 2) ^ (1 / m - 1 / 2) * Real.cos (2 * k * r_lam * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      dsimp [F]
      rw [integral_const_mul]
    have hrhs : (∫ t, ∫ k, F (k, t) ∂μ ∂ρ) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t ^ 2) ^ (1 / m - 1 / 2) *
            fourierCosineTransform (fourierCosineTransform f_shore) (r_lam * t / Real.pi) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [fourierCosineTransform_apply, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      have harg : 2 * Real.pi * (r_lam * t / Real.pi) * k = 2 * k * r_lam * t := by
        field_simp [Real.pi_ne_zero]
      dsimp [F]
      rw [harg]
      ring
    rw [← hlhs, ← hrhs]
    exact hswap
  have hf_shore_cont : Continuous f_shore :=
    hψs_cont.comp (continuous_const.mul continuous_id)
  have hcos_inv : (∫ t in Set.Ioo (0 : ℝ) 1,
        (1 - t ^ 2) ^ (1 / m - 1 / 2) *
          fourierCosineTransform (fourierCosineTransform f_shore) (r_lam * t / Real.pi)) =
      (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1,
        (1 - t ^ 2) ^ (1 / m - 1 / 2) * f_shore (r_lam * t / Real.pi) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_nn : 0 ≤ r_lam * t / Real.pi := by
      have := ht.1.le
      positivity
    have hinv := fourierCosineTransform_involutive hf_shore_cont hψs_int hfc_ψs_int ht_nn
    calc (1 - t ^ 2) ^ (1 / m - 1 / 2) *
          fourierCosineTransform (fourierCosineTransform f_shore) (r_lam * t / Real.pi)
        = (1 / 4 : ℝ) * ((1 - t ^ 2) ^ (1 / m - 1 / 2) *
            (4 * fourierCosineTransform
              (fourierCosineTransform f_shore) (r_lam * t / Real.pi))) := by
          ring
      _ = (1 / 4 : ℝ) * ((1 - t ^ 2) ^ (1 / m - 1 / 2) * f_shore (r_lam * t / Real.pi)) := by
          rw [hinv]
  have hsub_xi : (∫ t in (0 : ℝ)..1,
        (1 - t ^ 2) ^ (1 / m - 1 / 2) * f_shore (r_lam * t / Real.pi)) =
      (Real.pi / r_lam) * ∫ ξ in (0 : ℝ)..(r_lam / Real.pi),
        (1 - (Real.pi * ξ / r_lam) ^ 2) ^ (1 / m - 1 / 2) * f_shore ξ := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ (1 - t ^ 2) ^ (1 / m - 1 / 2) * f_shore (r_lam * t / Real.pi))
      (div_ne_zero Real.pi_ne_zero hr_lam.ne')
      (a := (0 : ℝ)) (b := r_lam / Real.pi)
    have h1 : (Real.pi / r_lam) * (r_lam / Real.pi) = 1 := by
      field_simp [Real.pi_ne_zero, hr_lam.ne']
    rw [mul_zero, h1, smul_eq_mul] at hcomp
    have hcongr : (∫ ξ in (0 : ℝ)..(r_lam / Real.pi),
          (1 - ((Real.pi / r_lam) * ξ) ^ 2) ^ (1 / m - 1 / 2) *
            f_shore (r_lam * ((Real.pi / r_lam) * ξ) / Real.pi)) =
        ∫ ξ in (0 : ℝ)..(r_lam / Real.pi),
          (1 - (Real.pi * ξ / r_lam) ^ 2) ^ (1 / m - 1 / 2) * f_shore ξ := by
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      have ha1 : (Real.pi / r_lam) * ξ = Real.pi * ξ / r_lam := by ring
      have ha2 : r_lam * ((Real.pi / r_lam) * ξ) / Real.pi = ξ := by
        field_simp [hr_lam.ne', Real.pi_ne_zero]
      rw [ha2, ha1]
    rw [hcongr] at hcomp
    have hratio_ne : Real.pi / r_lam ≠ 0 := div_ne_zero Real.pi_ne_zero hr_lam.ne'
    calc (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (1 / m - 1 / 2) * f_shore (r_lam * t / Real.pi))
        = (Real.pi / r_lam) * ((Real.pi / r_lam)⁻¹ *
            ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (1 / m - 1 / 2) * f_shore (r_lam * t / Real.pi)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hratio_ne, one_mul]
      _ = (Real.pi / r_lam) * ∫ ξ in (0 : ℝ)..(r_lam / Real.pi),
            (1 - (Real.pi * ξ / r_lam) ^ 2) ^ (1 / m - 1 / 2) * f_shore ξ := by
          rw [hcomp]
  change ψ_hat r_lam = _
  rw [h_k_eq, hfub, hcos_inv, hsub_xi]
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hΓ_ne : Real.Gamma (1 / m + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  dsimp [C₂, f_shore]
  calc (8 * Real.Gamma (1 + 1 / m) / (Real.sqrt Real.pi * Real.Gamma (1 / m + 1 / 2))) *
        ((1 / 4 : ℝ) * ((Real.pi / r_lam) *
          ∫ ξ in (0 : ℝ)..(r_lam / Real.pi),
            (1 - (Real.pi * ξ / r_lam) ^ 2) ^ (1 / m - 1 / 2) *
              ψ_shoreline (bayFreqScale m * ξ)))
      = (8 * Real.Gamma (1 + 1 / m) / (Real.sqrt Real.pi * Real.Gamma (1 / m + 1 / 2))) *
          ((1 / 4 : ℝ) * (((Real.sqrt Real.pi * Real.sqrt Real.pi) / r_lam) *
            ∫ ξ in (0 : ℝ)..(r_lam / Real.pi),
              (1 - (Real.pi * ξ / r_lam) ^ 2) ^ (1 / m - 1 / 2) *
                ψ_shoreline (bayFreqScale m * ξ))) := by
        rw [hpi_sq]
    _ = (2 * Real.sqrt Real.pi * Real.Gamma (1 + 1 / m) /
          (r_lam * Real.Gamma (1 / m + 1 / 2))) *
          ∫ ξ in (0 : ℝ)..(r_lam / Real.pi),
            (1 - (Real.pi * ξ / r_lam) ^ 2) ^ (1 / m - 1 / 2) *
              ψ_shoreline (bayFreqScale m * ξ) := by
        field_simp [hpi_ne, hΓ_ne, hr_lam.ne']
        have hcomm : (∫ ξ in (0 : ℝ)..(r_lam / Real.pi),
              ((r_lam ^ 2 - Real.pi ^ 2 * ξ ^ 2) / r_lam ^ 2) ^ ((2 - m) / (m * 2)) *
                ψ_shoreline (ξ * bayFreqScale m)) =
            ∫ ξ in (0 : ℝ)..(r_lam / Real.pi),
              ((r_lam ^ 2 - Real.pi ^ 2 * ξ ^ 2) / r_lam ^ 2) ^ ((2 - m) / (m * 2)) *
                ψ_shoreline (bayFreqScale m * ξ) :=
          intervalIntegral.integral_congr fun ξ _ ↦ by rw [mul_comm ξ (bayFreqScale m)]
        rw [hcomm]
        ring

/-! ### 3. The Shoreline Equation (`Eq. (4.14)`) -/

/-- **The Shoreline Equation** in radial variable `s = σ² > 0` (`arXiv:2309.14553v1`, Eq. `(4.14)`
with the corrected left-hand argument `ψ₀(s²)`):
`ψ₀(s²) = shorelinePrefactor m * s^(-2 / m) * [𝒜_{1/2 - 1/m}(r ↦ ψ_shoreline(q r / π))](s)`. -/
theorem the_shoreline_equation_sq {m : ℝ} (hm : 0 < m)
    {ψ₀ ψ_shoreline : ℝ → ℝ}
    (hψ₀_cont : Continuous (fun r ↦ ψ₀ (r ^ 2)))
    (hψ₀_supp : HasCompactSupport (fun r ↦ ψ₀ (r ^ 2)))
    (hψ₀_pos : tsupport (fun r ↦ ψ₀ (r ^ 2)) ⊆ Set.Ioi 0)
    (hg_int : IntegrableOn
      (fun k ↦ k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k))
      (Set.Ioi 0))
    (hψs_cont : Continuous ψ_shoreline)
    (hψs_int : IntegrableOn (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) (Set.Ioi 0))
    (hfc_ψs_int : IntegrableOn
      (fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ))) (Set.Ioi 0))
    (h_direct : ∀ ξ ≥ 0,
      ψ_shoreline (bayFreqScale m * ξ) =
        (2 ^ (2 + 1 / m) / Real.Gamma (1 / m + 1)) *
          fourierCosineTransform
            (fun k ↦ k ^ (1 + 2 / m) *
              modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k)) ξ)
    {s : ℝ} (hs : 0 < s) :
    ψ₀ (s ^ 2) =
      shorelinePrefactor m * s ^ (-(2 / m)) *
        abelOperator (1 / 2 - 1 / m)
          (fun r ↦ ψ_shoreline (bayFreqScale m * r / Real.pi)) s := by
  rw [inverse_hankel_from_shoreline hm hψ₀_cont hψ₀_supp hψ₀_pos hg_int hψs_cont hψs_int
    hfc_ψs_int h_direct hs, abelOperator_apply, shorelinePrefactor_apply]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun r : ℝ ↦
      (1 - (r / s) ^ 2) ^ (1 / m - 1 / 2) * ψ_shoreline (bayFreqScale m * r / Real.pi))
    Real.pi_ne_zero (a := (0 : ℝ)) (b := s / Real.pi)
  rw [mul_zero, mul_div_cancel₀ s Real.pi_ne_zero, smul_eq_mul] at hcomp
  have hxi_eq : (∫ ξ in (0 : ℝ)..(s / Real.pi),
        (1 - (Real.pi * ξ / s) ^ 2) ^ (1 / m - 1 / 2) * ψ_shoreline (bayFreqScale m * ξ)) =
      Real.pi⁻¹ * ∫ r in (0 : ℝ)..s,
        (1 - (r / s) ^ 2) ^ (1 / m - 1 / 2) * ψ_shoreline (bayFreqScale m * r / Real.pi) := by
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    have harg : bayFreqScale m * (Real.pi * ξ) / Real.pi = bayFreqScale m * ξ := by
      field_simp [Real.pi_ne_zero]
    rw [harg]
  have hr_eq : (∫ r in (0 : ℝ)..s,
        (1 - (r / s) ^ 2) ^ (1 / m - 1 / 2) * ψ_shoreline (bayFreqScale m * r / Real.pi)) =
      (s * s ^ (-(2 / m))) * ∫ r in (0 : ℝ)..s,
        ψ_shoreline (bayFreqScale m * r / Real.pi) / (s ^ 2 - r ^ 2) ^ (1 / 2 - 1 / m) := by
    rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_lt : r < s := hr.2
    have hdiff_pos : 0 < s ^ 2 - r ^ 2 := by nlinarith [hr.1]
    have hdiv_eq : 1 - (r / s) ^ 2 = (s ^ 2 - r ^ 2) / s ^ 2 := by
      field_simp [hs.ne']
    rw [hdiv_eq, Real.div_rpow hdiff_pos.le (sq_nonneg s)]
    have hspow : (s ^ 2) ^ (1 / m - 1 / 2) = s ^ (2 / m) * s⁻¹ := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
        show ((2 : ℕ) : ℝ) * (1 / m - 1 / 2) = 2 / m + (-1 : ℝ) by push_cast; ring,
        Real.rpow_add hs, Real.rpow_neg_one]
    have hdiff_pow : (s ^ 2 - r ^ 2) ^ (1 / m - 1 / 2) =
        ((s ^ 2 - r ^ 2) ^ (1 / 2 - 1 / m))⁻¹ := by
      rw [show 1 / m - 1 / 2 = -(1 / 2 - 1 / m) by ring, Real.rpow_neg hdiff_pos.le]
    have hspow_cancel : s ^ (-(2 / m)) * s ^ (2 / m) = 1 := by
      rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
    rw [hspow, hdiff_pow]
    calc ((s ^ 2 - r ^ 2) ^ (1 / 2 - 1 / m))⁻¹ / (s ^ (2 / m) * s⁻¹) *
          ψ_shoreline (bayFreqScale m * r / Real.pi)
        = (s * (s ^ (-(2 / m)) * s ^ (2 / m)) / s ^ (2 / m)) *
            (ψ_shoreline (bayFreqScale m * r / Real.pi) / (s ^ 2 - r ^ 2) ^ (1 / 2 - 1 / m)) := by
          rw [hspow_cancel]
          field_simp [hs.ne', (Real.rpow_pos_of_pos hs (2 / m)).ne']
      _ = s * s ^ (-(2 / m)) *
            (ψ_shoreline (bayFreqScale m * r / Real.pi) / (s ^ 2 - r ^ 2) ^ (1 / 2 - 1 / m)) := by
          field_simp [(Real.rpow_pos_of_pos hs (2 / m)).ne']
  rw [hxi_eq, hr_eq]
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hΓ_ne : Real.Gamma (1 / m + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsum : 1 + 1 / m = (m + 1) / m := by field_simp [hm.ne']
  rw [hsum]
  calc (2 * Real.sqrt Real.pi * Real.Gamma ((m + 1) / m) /
          (s * Real.Gamma (1 / m + 1 / 2))) *
        (Real.pi⁻¹ * (s * s ^ (-(2 / m)) *
          ∫ r in (0 : ℝ)..s,
            ψ_shoreline (bayFreqScale m * r / Real.pi) / (s ^ 2 - r ^ 2) ^ (1 / 2 - 1 / m)))
      = (2 * Real.sqrt Real.pi * Real.Gamma ((m + 1) / m) /
          (s * Real.Gamma (1 / m + 1 / 2))) *
        ((Real.sqrt Real.pi * Real.sqrt Real.pi)⁻¹ * (s * s ^ (-(2 / m)) *
          ∫ r in (0 : ℝ)..s,
            ψ_shoreline (bayFreqScale m * r / Real.pi) / (s ^ 2 - r ^ 2) ^ (1 / 2 - 1 / m))) := by
        rw [hpi_sq]
    _ = 2 * Real.Gamma ((m + 1) / m) / (Real.Gamma (1 / m + 1 / 2) * Real.sqrt Real.pi) *
          s ^ (-(2 / m)) *
          ∫ r in (0 : ℝ)..s,
            ψ_shoreline (bayFreqScale m * r / Real.pi) / (s ^ 2 - r ^ 2) ^ (1 / 2 - 1 / m) := by
        field_simp [hs.ne', hpi_ne, hΓ_ne]

/-- **The Shoreline Equation** in characteristic variable `σ > 0` (`arXiv:2309.14553v1`,
Eq. `(4.14)` with the corrected left-hand argument `ψ₀(σ⁴)`):
`ψ₀(σ⁴) = shorelinePrefactor m * σ^(-4 / m) * [𝒜_{1/2 - 1/m}(r ↦ ψ_shoreline(q r / π))](σ²)`. -/
theorem the_shoreline_equation {m : ℝ} (hm : 0 < m)
    {ψ₀ ψ_shoreline : ℝ → ℝ}
    (hψ₀_cont : Continuous (fun r ↦ ψ₀ (r ^ 2)))
    (hψ₀_supp : HasCompactSupport (fun r ↦ ψ₀ (r ^ 2)))
    (hψ₀_pos : tsupport (fun r ↦ ψ₀ (r ^ 2)) ⊆ Set.Ioi 0)
    (hg_int : IntegrableOn
      (fun k ↦ k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k))
      (Set.Ioi 0))
    (hψs_cont : Continuous ψ_shoreline)
    (hψs_int : IntegrableOn (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) (Set.Ioi 0))
    (hfc_ψs_int : IntegrableOn
      (fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ))) (Set.Ioi 0))
    (h_direct : ∀ ξ ≥ 0,
      ψ_shoreline (bayFreqScale m * ξ) =
        (2 ^ (2 + 1 / m) / Real.Gamma (1 / m + 1)) *
          fourierCosineTransform
            (fun k ↦ k ^ (1 + 2 / m) *
              modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k)) ξ)
    {σ : ℝ} (hσ : 0 < σ) :
    ψ₀ (σ ^ 4) =
      shorelinePrefactor m * σ ^ (-(4 / m)) *
        abelOperator (1 / 2 - 1 / m)
          (fun r ↦ ψ_shoreline (bayFreqScale m * r / Real.pi)) (σ ^ 2) := by
  have heq := the_shoreline_equation_sq hm hψ₀_cont hψ₀_supp hψ₀_pos hg_int hψs_cont hψs_int
    hfc_ψs_int h_direct (sq_pos_of_pos hσ)
  have hσ4 : (σ ^ 2) ^ 2 = σ ^ 4 := by ring
  have hσ_pow : (σ ^ 2) ^ (-(2 / m)) = σ ^ (-(4 / m)) := by
    rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
    congr 1
    push_cast
    ring
  rwa [hσ4, hσ_pow] at heq

/-! ### 4. Quadratic Scaling of Support Infimum and End-to-End Recovery -/

/-- Quadratic change-of-variables identity for positive-half-line support infima:
`posSupportInf (fun s ↦ f (s ^ 2)) = Real.sqrt (posSupportInf f)`. -/
theorem posSupportInf_comp_sq (f : ℝ → ℝ) :
    posSupportInf (fun s ↦ f (s ^ 2)) = Real.sqrt (posSupportInf f) := by
  by_cases hne : (posSupport f).Nonempty
  · have hne_sq : (posSupport (fun s ↦ f (s ^ 2))).Nonempty := by
      obtain ⟨u, hu_pos, hu_ne⟩ := hne
      refine ⟨Real.sqrt u, Real.sqrt_pos.mpr hu_pos, ?_⟩
      dsimp only
      rwa [Real.sq_sqrt hu_pos.le]
    have hle₁ : Real.sqrt (posSupportInf f) ≤ posSupportInf (fun s ↦ f (s ^ 2)) := by
      refine le_posSupportInf hne_sq fun s hs ↦ ?_
      have hs_sq : s ^ 2 ∈ posSupport f := ⟨sq_pos_of_pos hs.1, hs.2⟩
      calc Real.sqrt (posSupportInf f)
          ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt (posSupportInf_le hs_sq)
        _ = s := Real.sqrt_sq hs.1.le
    have hle₂ : posSupportInf (fun s ↦ f (s ^ 2)) ≤ Real.sqrt (posSupportInf f) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set a : ℝ := posSupportInf f
      have ha_nn : 0 ≤ a := posSupportInf_nonneg f
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.nhds_basis_ball.mem_iff.mp
          (Metric.tendsto_nhds.mp (Real.continuous_sqrt.tendsto a) ε hε)
      obtain ⟨u, hu_supp, hu_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right a hδ_pos)
      have ha_le_u : a ≤ u := posSupportInf_le hu_supp
      have hdist : u ∈ Metric.ball a δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha_le_u)]
        linarith
      have hsqrt_dist := hδ_ball hdist
      change dist (Real.sqrt u) (Real.sqrt a) < ε at hsqrt_dist
      rw [Real.dist_eq, abs_lt] at hsqrt_dist
      have hsqrt_supp : Real.sqrt u ∈ posSupport (fun s ↦ f (s ^ 2)) := by
        refine ⟨Real.sqrt_pos.mpr hu_supp.1, ?_⟩
        dsimp only
        rw [Real.sq_sqrt hu_supp.1.le]
        exact hu_supp.2
      linarith [posSupportInf_le hsqrt_supp, hsqrt_dist.2]
    exact le_antisymm hle₂ hle₁
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hemp_sq : posSupport (fun s ↦ f (s ^ 2)) = ∅ := by
      ext s
      simp only [mem_posSupport_iff, mem_empty_iff_false, iff_false, not_and]
      intro hs hfs
      have : s ^ 2 ∈ posSupport f := ⟨sq_pos_of_pos hs, hfs⟩
      rw [hne] at this
      exact this
    simp [posSupportInf_def, hne, hemp_sq]

/-- Squared form of `posSupportInf_comp_sq`:
`posSupportInf f = (posSupportInf (fun s ↦ f (s ^ 2))) ^ 2`. -/
theorem posSupportInf_eq_sq_posSupportInf_comp_sq (f : ℝ → ℝ) :
    posSupportInf f = (posSupportInf (fun s ↦ f (s ^ 2))) ^ 2 := by
  rw [posSupportInf_comp_sq, Real.sq_sqrt (posSupportInf_nonneg f)]

/-- **End-to-end support recovery for power-shaped bays (`m > 2`)** (`arXiv:2309.14553v1`,
Sections 4–5): combining `the_shoreline_equation_sq`, `shoreline_eq_inverse_abel_of_two_lt`,
`le_posSupportInf_of_two_lt`, and `posSupportInf_eta0_eq_posSupportInf_psi0`, the initial physical
displacement support infimum `posSupportInf η₀` is uniquely determined by the shoreline energy
record `ψ_shoreline` via `posSupportInf η₀ = (posSupportInf (fun r ↦ ψ_shoreline (q r / π)))²`. -/
theorem end_to_end_support_recovery_of_two_lt {m : ℝ} (hm : 2 < m)
    {η₀ ψ₀ ψ_shoreline : ℝ → ℝ}
    (hη₀_cont : ContinuousOn η₀ (Set.Ici 0))
    (hη₀0 : η₀ 0 = 0)
    (hmono : StrictMonoOn (fun x ↦ x + η₀ x) (Set.Ici 0))
    (hne_η₀ : (posSupport η₀).Nonempty)
    (hrel : ∀ x ≥ 0, ψ₀ (x + η₀ x) = η₀ x)
    (hψ₀_cont : Continuous ψ₀)
    (hψ₀_supp : HasCompactSupport (fun r ↦ ψ₀ (r ^ 2)))
    (hψ₀_pos : tsupport (fun r ↦ ψ₀ (r ^ 2)) ⊆ Set.Ioi 0)
    (hg_int : IntegrableOn
      (fun k ↦ k ^ (1 + 2 / m) * modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k))
      (Set.Ioi 0))
    (hψs_cont : Continuous ψ_shoreline)
    (hψs_int : IntegrableOn (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ)) (Set.Ioi 0))
    (hfc_ψs_int : IntegrableOn
      (fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale m * ξ))) (Set.Ioi 0))
    (h_direct : ∀ ξ ≥ 0,
      ψ_shoreline (bayFreqScale m * ξ) =
        (2 ^ (2 + 1 / m) / Real.Gamma (1 / m + 1)) *
          fourierCosineTransform
            (fun k ↦ k ^ (1 + 2 / m) *
              modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k)) ξ)
    (hne_shore : (posSupport (fun r ↦ ψ_shoreline (bayFreqScale m * r / Real.pi))).Nonempty) :
    posSupportInf η₀ =
      (posSupportInf (fun r ↦ ψ_shoreline (bayFreqScale m * r / Real.pi))) ^ 2 := by
  have hm0 : 0 < m := by linarith
  let ψ_hat : ℝ → ℝ := fun s ↦ ψ₀ (s ^ 2)
  let g : ℝ → ℝ := fun r ↦ ψ_shoreline (bayFreqScale m * r / Real.pi)
  have hψ_hat_cont : Continuous ψ_hat := hψ₀_cont.comp (continuous_pow 2)
  have hshore_sq : ∀ s : ℝ, 0 < s →
      ψ_hat s =
        (2 * Real.Gamma ((m + 1) / m) / (Real.Gamma (1 / m + 1 / 2) * Real.sqrt Real.pi)) *
          s ^ (-(2 / m)) *
          abelOperator (1 / 2 - 1 / m) g s := by
    intro s hs
    simpa [ψ_hat, g, shorelinePrefactor_apply] using
      the_shoreline_equation_sq hm0 hψ_hat_cont hψ₀_supp hψ₀_pos hg_int hψs_cont hψs_int
        hfc_ψs_int h_direct hs
  set C_inv : ℝ :=
    2 * Real.Gamma ((m + 1) / m) / (Real.Gamma (1 / m + 1 / 2) * Real.sqrt Real.pi)
  have hC_inv_ne : C_inv ≠ 0 := by
    dsimp [C_inv]
    positivity
  have hne_ψ_hat : (posSupport ψ_hat).Nonempty := by
    obtain ⟨x₁, hx₁_pos, hx₁_ne⟩ := hne_η₀
    have hΦ0 : (0 : ℝ) + η₀ 0 = 0 := by simp [hη₀0]
    have hΦ_pos : 0 < x₁ + η₀ x₁ := by
      rw [← hΦ0]
      exact hmono (Set.mem_Ici.mpr le_rfl) hx₁_pos.le hx₁_pos
    refine ⟨Real.sqrt (x₁ + η₀ x₁), Real.sqrt_pos.mpr hΦ_pos, ?_⟩
    dsimp [ψ_hat]
    rw [Real.sq_sqrt hΦ_pos.le, hrel x₁ hx₁_pos.le]
    exact hx₁_ne
  set C_dir : ℝ :=
    Real.sqrt Real.pi / (Real.Gamma (1 + 1 / m) * Real.Gamma (1 / 2 - 1 / m))
  have hC_dir_ne : C_dir ≠ 0 := by
    have hα_pos : 0 < 1 / 2 - 1 / m := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hm)
    dsimp [C_dir]
    positivity
  have hle₁ : posSupportInf ψ_hat ≤ posSupportInf g :=
    posSupportInf_le_of_two_lt hm (bayFreqScale_pos hm0) hC_dir_ne
      hψ_hat_cont.continuousOn hψs_cont.continuousOn hne_shore
      fun r hr ↦ shoreline_eq_inverse_abel_of_two_lt hm hr hψs_cont hshore_sq
  have hle₂ : posSupportInf g ≤ posSupportInf ψ_hat :=
    le_posSupportInf_of_two_lt hm (bayFreqScale_pos hm0) hC_inv_ne
      hψ_hat_cont.continuousOn hψs_cont.continuousOn hne_ψ_hat hshore_sq
  have h_hat_eq_g : posSupportInf ψ_hat = posSupportInf g := le_antisymm hle₁ hle₂
  calc posSupportInf η₀
      = posSupportInf ψ₀ :=
        posSupportInf_eta0_eq_posSupportInf_psi0 hη₀_cont hη₀0 hmono hne_η₀ hrel
    _ = (posSupportInf ψ_hat) ^ 2 := posSupportInf_eq_sq_posSupportInf_comp_sq ψ₀
    _ = (posSupportInf g) ^ 2 := by rw [h_hat_eq_g]

/-- **End-to-end support recovery for a parabolic bay (`m = 2`, `q = π √6`)** (`arXiv:2309.14553v1`,
Eqs. `(4.18)` and `(5.1)`): combining `the_shoreline_equation`, `shoreline_equation_parabolic_bay`,
`posSupportInf_eq_of_m_eq_two`, and `posSupportInf_eta0_eq_posSupportInf_psi0`, the initial physical
displacement support infimum `posSupportInf η₀` is uniquely determined by the shoreline energy
record `ψ_shoreline` via `posSupportInf η₀ = (posSupportInf (fun r ↦ ψ_shoreline (√6 r)))²`. -/
theorem end_to_end_support_recovery_of_m_eq_two
    {η₀ ψ₀ ψ_shoreline : ℝ → ℝ}
    (hη₀_cont : ContinuousOn η₀ (Set.Ici 0))
    (hη₀0 : η₀ 0 = 0)
    (hmono : StrictMonoOn (fun x ↦ x + η₀ x) (Set.Ici 0))
    (hne_η₀ : (posSupport η₀).Nonempty)
    (hrel : ∀ x ≥ 0, ψ₀ (x + η₀ x) = η₀ x)
    (hψ₀_cont : Continuous ψ₀)
    (hψ₀_supp : HasCompactSupport (fun r ↦ ψ₀ (r ^ 2)))
    (hψ₀_pos : tsupport (fun r ↦ ψ₀ (r ^ 2)) ⊆ Set.Ioi 0)
    (hg_int : IntegrableOn
      (fun k ↦ k ^ (1 + 2 / (2 : ℝ)) *
        modifiedHankelTransform (1 / (2 : ℝ)) (fun r ↦ ψ₀ (r ^ 2)) (2 * k))
      (Set.Ioi 0))
    (hψs_cont : Continuous ψ_shoreline)
    (hψs_int : IntegrableOn (fun ξ ↦ ψ_shoreline (bayFreqScale 2 * ξ)) (Set.Ioi 0))
    (hfc_ψs_int : IntegrableOn
      (fourierCosineTransform (fun ξ ↦ ψ_shoreline (bayFreqScale 2 * ξ))) (Set.Ioi 0))
    (h_direct : ∀ ξ ≥ 0,
      ψ_shoreline (bayFreqScale 2 * ξ) =
        (2 ^ (2 + 1 / (2 : ℝ)) / Real.Gamma (1 / (2 : ℝ) + 1)) *
          fourierCosineTransform
            (fun k ↦ k ^ (1 + 2 / (2 : ℝ)) *
              modifiedHankelTransform (1 / (2 : ℝ)) (fun r ↦ ψ₀ (r ^ 2)) (2 * k)) ξ)
    (hne_shore : (posSupport (fun r ↦ ψ_shoreline (Real.sqrt 6 * r))).Nonempty) :
    posSupportInf η₀ =
      (posSupportInf (fun r ↦ ψ_shoreline (Real.sqrt 6 * r))) ^ 2 := by
  let ψ_hat : ℝ → ℝ := fun s ↦ ψ₀ (s ^ 2)
  have hψ_hat_cont : Continuous ψ_hat := hψ₀_cont.comp (continuous_pow 2)
  have hparab : ∀ s > 0, ψ_hat s = s⁻¹ * ∫ r in (0 : ℝ)..s, ψ_shoreline (Real.sqrt 6 * r) := by
    intro s hs
    have hσ := Real.sqrt_pos.mpr hs
    have hshore := the_shoreline_equation two_pos hψ_hat_cont hψ₀_supp hψ₀_pos hg_int hψs_cont
      hψs_int hfc_ψs_int h_direct hσ
    have hred := (shoreline_equation_parabolic_bay hσ hshore).2
    have hσ2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have hσ4 : Real.sqrt s ^ 4 = s ^ 2 := by
      calc Real.sqrt s ^ 4 = (Real.sqrt s ^ 2) ^ 2 := by ring
        _ = s ^ 2 := by rw [hσ2]
    rw [hσ4, hσ2, one_div] at hred
    exact hred
  have h_hat_eq_g : posSupportInf ψ_hat = posSupportInf (fun r ↦ ψ_shoreline (Real.sqrt 6 * r)) :=
    posSupportInf_eq_of_m_eq_two hψ_hat_cont.continuousOn hψs_cont.continuousOn hparab hne_shore
  calc posSupportInf η₀
      = posSupportInf ψ₀ :=
        posSupportInf_eta0_eq_posSupportInf_psi0 hη₀_cont hη₀0 hmono hne_η₀ hrel
    _ = (posSupportInf ψ_hat) ^ 2 := posSupportInf_eq_sq_posSupportInf_comp_sq ψ₀
    _ = (posSupportInf (fun r ↦ ψ_shoreline (Real.sqrt 6 * r))) ^ 2 := by rw [h_hat_eq_g]

end Papers.arxiv_2309_14553
