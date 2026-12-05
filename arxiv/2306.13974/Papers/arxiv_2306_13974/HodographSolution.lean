module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13974.HodographRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Temporal Regularity, Classical `C¹` Existence, and Uniqueness for the Hodograph System

This module builds on `HodographRegularity` to establish temporal differentiability of the Picard
limit `(solU ker frc, solV ker frc)`, verification that it is a classical `C¹` solution
(`IsHomogenizedC1Sol`), and unconditional `C¹` uniqueness via an integral Gronwall inequality.

## Main declarations

- `solU_sub_along_charPlus`, `hasDerivWithinAt_solV_fst`, `hasDerivWithinAt_solU_fst`,
  `partialFst_solV`, `partialFst_solU`, `sol_isHomogenizedC1Sol`: temporal differentiability and
  verification that `(solU ker frc, solV ker frc)` is a classical `C¹` solution.
- `isHomogenizedC1Sol_unique`, `exists_unique_homogenizedC1Sol`: unconditional uniqueness among
  all classical `C¹` solutions via an integral Gronwall argument.

## Source correspondence

Formalizes the temporal regularity, classical solution verification, and uniqueness portions of
Section 4.3 of Barthwal and Raja Sekhar (`arXiv:2306.13974v1`,
`main.tex`, lines 906–964, equations `eq: 4.19`, `eq: 4.20`,
`eq: 4.43`, and the analytic core of Theorem `t: 4.1`).

## Formalization Notes

Under the boundary condition `U(τ, 0) = b₁(τ)`, obtaining a globally continuous `C¹` spatial
derivative `U_ζ = solU ker frcχ` across the positive characteristic `ζ = barChi τ` requires the
corner boundary forcing `frcχ.b` to satisfy `frcχ.b s * ker.lam s = integrandU s 0 - b' s` with
quadratic vanishing `|frcχ.b s| ≤ M' s² / 2`. See
`Papers/arxiv_2306_13974/CornerCompatibility.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set Topology

/-! ### 1. Temporal Differentiability and Classical `C¹` Solution Theorem -/

section TemporalRegularity

variable (ker : SingularHyperbolicKernel) (frc frcχ : SingularIntegralForcing ker)

/-- Exact increment identity for `solU` along a positive characteristic segment from `t₁` to
`t₂`. -/
theorem solU_sub_along_charPlus {t₁ t₂ χ₂ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 ker.δ) (ht₂ : t₂ ∈ Icc 0 ker.δ) (hχ₂ : χ₂ ∈ Icc 0 ker.δ)
    (hle : t₁ ≤ t₂) (hΔ : ker.barChi t₂ - ker.barChi t₁ ≤ χ₂) :
    solU ker frc (t₂, χ₂) - solU ker frc (t₁, ker.charPlus t₁ t₂ χ₂) =
      ∫ s in t₁..t₂,
        integrandU ker frc (solU ker frc) (solV ker frc) s (ker.charPlus s t₂ χ₂) := by
  let χ₁ := ker.charPlus t₁ t₂ χ₂
  have hbar_le := ker.strictMonoOn_barChi.monotoneOn ht₁ ht₂ hle
  have hχ₁_mem : χ₁ ∈ Icc 0 ker.δ := by
    dsimp only [χ₁]; rw [ker.charPlus_def]; exact ⟨by linarith, by linarith [hχ₂.2]⟩
  have htau : ker.tauOne t₁ χ₁ = ker.tauOne t₂ χ₂ := by
    rw [ker.tauOne_def, ker.tauOne_def]
    rw [show ker.barChi t₁ - χ₁ = ker.barChi t₂ - χ₂ by
      dsimp only [χ₁]; rw [ker.charPlus_def]; ring]
  have hch_eq : ∀ s, ker.charPlus s t₁ χ₁ = ker.charPlus s t₂ χ₂ := fun s ↦ by
    dsimp only [χ₁]; rw [ker.charPlus_def, ker.charPlus_def, ker.charPlus_def]; ring
  set τ₀ := ker.tauOne t₂ χ₂
  have hτ₀_le : τ₀ ≤ t₁ := by
    rw [show τ₀ = ker.tauOne t₁ χ₁ from htau.symm]; exact ker.tauOne_le ht₁ hχ₁_mem
  have hInt1 := intervalIntegrable_charPlus_seg ker (continuousOn_integrandU_sol ker frc) ht₂ hχ₂
    ⟨le_rfl, hτ₀_le.trans hle⟩ ⟨hτ₀_le, hle⟩ hτ₀_le
  have hInt2 := intervalIntegrable_charPlus_seg ker (continuousOn_integrandU_sol ker frc) ht₂ hχ₂
    ⟨hτ₀_le, hle⟩ ⟨hτ₀_le.trans hle, le_rfl⟩ hle
  rw [solU_eq_opU ker frc (p := (t₂, χ₂)) ⟨ht₂, hχ₂⟩,
    solU_eq_opU ker frc (p := (t₁, χ₁)) ⟨ht₁, hχ₁_mem⟩, opU_def, opU_def]
  change (frc.b τ₀ + ∫ s in τ₀..t₂, _) -
    (frc.b (ker.tauOne t₁ χ₁) + ∫ s in ker.tauOne t₁ χ₁..t₁, _) = _
  rw [htau]
  have hcongr : (∫ s in τ₀..t₁, integrandU ker frc (solU ker frc) (solV ker frc) s
      (ker.charPlus s t₁ χ₁)) =
      ∫ s in τ₀..t₁, integrandU ker frc (solU ker frc) (solV ker frc) s (ker.charPlus s t₂ χ₂) :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [hch_eq s]
  rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]; ring

/-- Temporal derivative `∂_τ V = integrandV` everywhere on `ker.omegaSq`. -/
theorem hasDerivWithinAt_solV_fst {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    HasDerivWithinAt (fun t ↦ solV ker frc (t, p.2))
      (integrandV ker frc (solU ker frc) (solV ker frc) p.1 p.2) (Icc 0 ker.δ) p.1 := by
  have hslice : ContinuousOn
      (fun t : ℝ ↦ integrandV ker frc (solU ker frc) (solV ker frc) t p.2) (Icc 0 ker.δ) :=
    (continuousOn_integrandV_sol ker frc).comp (f := fun t : ℝ ↦ (t, p.2))
      (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hp.2⟩
  have : Fact (p.1 ∈ Icc 0 ker.δ) := ⟨hp.1⟩
  have hint : HasDerivWithinAt
      (fun t ↦ ∫ s in (0 : ℝ)..t, integrandV ker frc (solU ker frc) (solV ker frc) s p.2)
      (integrandV ker frc (solU ker frc) (solV ker frc) p.1 p.2) (Icc 0 ker.δ) p.1 :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (intervalIntegrable_fst_slice ker (continuousOn_integrandV_sol ker frc) hp.2
        ⟨le_rfl, ker.hδ_pos.le⟩ hp.1)
      (hslice.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc p.1) (hslice p.1 hp.1)
  refine hint.congr (fun t ht ↦ ?_) ?_
  · rw [solV_eq_opV ker frc (p := (t, p.2)) ⟨ht, hp.2⟩, opV_def]
  · rw [solV_eq_opV ker frc hp, opV_def]

/-- Interior temporal partial derivative `partialFst (solV ker frc) p = integrandV`. -/
theorem partialFst_solV {p : ℝ × ℝ} (hp : p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ) :
    partialFst (solV ker frc) p =
      integrandV ker frc (solU ker frc) (solV ker frc) p.1 p.2 :=
  ((hasDerivWithinAt_solV_fst ker frc
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).hasDerivAt
    (Icc_mem_nhds hp.1.1 hp.1.2)).deriv

private lemma abs_barChi_sub_le {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 ker.δ) (ht₂ : t₂ ∈ Icc 0 ker.δ) :
    |ker.barChi t₂ - ker.barChi t₁| ≤ |t₂ - t₁| := by
  have hKδ : 2 * ker.K * ker.δ ^ 2 ≤ 1 := by linarith [ker.hδ_small]
  have hsub := (convex_Icc 0 ker.δ).ordConnected.uIcc_subset ht₁ ht₂
  have hnorm := (convex_uIcc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ker.barChi) (f' := ker.lam) (C := 1)
    (fun u hu ↦ (ker.hasDerivWithinAt_barChi (hsub hu)).mono hsub)
    (fun u hu ↦ by
      have huI := hsub hu
      rw [Real.norm_eq_abs, abs_of_nonneg (ker.lam_nonneg huI)]
      have hu_sq : u ^ 2 ≤ ker.δ ^ 2 := sq_le_sq' (by linarith [huI.1, ker.hδ_pos]) huI.2
      exact (ker.lam_le u huI).trans
        ((mul_le_mul_of_nonneg_left hu_sq (by linarith [ker.hK_pos])).trans hKδ))
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs] using hnorm

section TemporalU

variable
  (hE₁ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
    HasDerivWithinAt (fun η ↦ frc.E₁ (s, η)) (frcχ.E₁ (s, χ)) (Icc 0 ker.δ) χ)
  (hE₂ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
    HasDerivWithinAt (fun η ↦ frc.E₂ (s, η)) (frcχ.E₂ (s, χ)) (Icc 0 ker.δ) χ)
  (hb : ∃ b' : ℝ → ℝ, ContinuousOn b' (Icc 0 ker.δ) ∧
    (∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt frc.b (b' s) (Icc 0 ker.δ) s) ∧
    (∀ s ∈ Icc 0 ker.δ, frcχ.b s * ker.lam s =
      integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b' s))

include hE₁ hE₂ hb

private lemma solU_horiz_step_est {τ ζ t₁ t₂ c : ℝ} (hc : 0 < c)
    (ht₁ : t₁ ∈ Icc 0 ker.δ) (ht₂ : t₂ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ)
    (hle : t₁ ≤ t₂) (hΔ_lt : ker.barChi t₂ - ker.barChi t₁ < ζ)
    (hF_est : ∀ s ∈ Icc t₁ t₂,
      |integrandU ker frc (solU ker frc) (solV ker frc) s (ker.charPlus s t₂ ζ) -
        integrandU ker frc (solU ker frc) (solV ker frc) τ ζ| ≤ c / 3)
    (hP_est : ∀ χ ∈ Icc (ζ - (ker.barChi t₂ - ker.barChi t₁)) ζ,
      |solU ker frcχ (t₁, χ) - solU ker frcχ (τ, ζ)| ≤ c / 3)
    (hbar_err : |((ker.barChi t₂ - ker.barChi t₁) - (t₂ - t₁) * ker.lam τ) *
        solU ker frcχ (τ, ζ)| ≤ (c / 3) * (t₂ - t₁)) :
    |(solU ker frc (t₂, ζ) - solU ker frc (t₁, ζ)) -
      (t₂ - t₁) * (integrandU ker frc (solU ker frc) (solV ker frc) τ ζ -
        ker.lam τ * solU ker frcχ (τ, ζ))| ≤ c * (t₂ - t₁) := by
  let Δ := ker.barChi t₂ - ker.barChi t₁
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (ker.strictMonoOn_barChi.monotoneOn ht₁ ht₂ hle)
  have hΔ_le : Δ ≤ t₂ - t₁ := by
    have h := abs_barChi_sub_le ker ht₁ ht₂
    rwa [abs_of_nonneg hΔ_nn, abs_of_nonneg (sub_nonneg.mpr hle)] at h
  have hχ₁_mem : ζ - Δ ∈ Icc 0 ker.δ := ⟨by linarith, by linarith [hζ.2]⟩
  have hchar := solU_sub_along_charPlus ker frc ht₁ ht₂ hζ hle hΔ_lt.le
  have hvert : solU ker frc (t₁, ζ) - solU ker frc (t₁, ζ - Δ) =
      ∫ χ in (ζ - Δ)..ζ, solU ker frcχ (t₁, χ) := by
    rw [solU_eq_add_integral_snd ker frc frcχ hE₁ hE₂ hb (p := (t₁, ζ)) ⟨ht₁, hζ⟩,
      solU_eq_add_integral_snd ker frc frcχ hE₁ hE₂ hb (p := (t₁, ζ - Δ)) ⟨ht₁, hχ₁_mem⟩]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_snd_slice ker (continuousOn_solU ker frcχ) ht₁
        ⟨le_rfl, ker.hδ_pos.le⟩ hχ₁_mem)
      (intervalIntegrable_snd_slice ker (continuousOn_solU ker frcχ) ht₁ hχ₁_mem hζ)
    linarith
  have hIntF : IntervalIntegrable
      (fun s ↦ integrandU ker frc (solU ker frc) (solV ker frc) s (ker.charPlus s t₂ ζ))
      volume t₁ t₂ := by
    refine ((continuousOn_integrandU_sol ker frc).comp
      (continuousOn_id.prodMk (continuousOn_charPlus_Icc ker ht₁ ht₂)) fun s hs ↦ ?_
      ).intervalIntegrable_of_Icc hle
    have hsI : s ∈ Icc 0 ker.δ := ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
    have hb1 := ker.strictMonoOn_barChi.monotoneOn ht₁ hsI hs.1
    have hb2 := ker.strictMonoOn_barChi.monotoneOn hsI ht₂ hs.2
    exact ⟨hsI, by rw [ker.charPlus_def]; linarith,
      by rw [ker.charPlus_def]; linarith [hζ.2]⟩
  have hIntP := intervalIntegrable_snd_slice ker (continuousOn_solU ker frcχ) ht₁ hχ₁_mem hζ
  have hsplit : (solU ker frc (t₂, ζ) - solU ker frc (t₁, ζ)) -
      (t₂ - t₁) * (integrandU ker frc (solU ker frc) (solV ker frc) τ ζ -
        ker.lam τ * solU ker frcχ (τ, ζ)) =
      (∫ s in t₁..t₂, (integrandU ker frc (solU ker frc) (solV ker frc) s (ker.charPlus s t₂ ζ) -
        integrandU ker frc (solU ker frc) (solV ker frc) τ ζ)) -
      (∫ χ in (ζ - Δ)..ζ, (solU ker frcχ (t₁, χ) - solU ker frcχ (τ, ζ))) -
      (Δ - (t₂ - t₁) * ker.lam τ) * solU ker frcχ (τ, ζ) := by
    rw [intervalIntegral.integral_sub hIntF intervalIntegrable_const,
      intervalIntegral.integral_sub hIntP intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_sub_cancel]
    have hch_eq : ker.charPlus t₁ t₂ ζ = ζ - Δ := ker.charPlus_def t₁ t₂ ζ
    rw [hch_eq] at hchar; linarith
  have ht1 : |∫ s in t₁..t₂,
      (integrandU ker frc (solU ker frc) (solV ker frc) s (ker.charPlus s t₂ ζ) -
        integrandU ker frc (solU ker frc) (solV ker frc) τ ζ)| ≤ (c / 3) * (t₂ - t₁) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ integrandU ker frc (solU ker frc) (solV ker frc) s (ker.charPlus s t₂ ζ) -
        integrandU ker frc (solU ker frc) (solV ker frc) τ ζ)
      (a := t₁) (b := t₂) (C := c / 3) fun s hs ↦ by
        rw [Set.uIoc_of_le hle] at hs
        simpa [Real.norm_eq_abs] using hF_est s (Ioc_subset_Icc_self hs)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] using h
  have ht2 : |∫ χ in (ζ - Δ)..ζ, (solU ker frcχ (t₁, χ) - solU ker frcχ (τ, ζ))| ≤
      (c / 3) * (t₂ - t₁) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun χ ↦ solU ker frcχ (t₁, χ) - solU ker frcχ (τ, ζ))
      (a := ζ - Δ) (b := ζ) (C := c / 3) fun χ hχ ↦ by
        rw [Set.uIoc_of_le (by linarith : ζ - Δ ≤ ζ)] at hχ
        simpa [Real.norm_eq_abs] using hP_est χ (Ioc_subset_Icc_self hχ)
    rw [Real.norm_eq_abs, sub_sub_cancel, abs_of_nonneg hΔ_nn] at h
    exact h.trans (mul_le_mul_of_nonneg_left hΔ_le (by positivity))
  rw [hsplit]
  have ha1 := abs_sub
    ((∫ s in t₁..t₂, (integrandU ker frc (solU ker frc) (solV ker frc) s (ker.charPlus s t₂ ζ) -
        integrandU ker frc (solU ker frc) (solV ker frc) τ ζ)) -
      ∫ χ in (ζ - Δ)..ζ, (solU ker frcχ (t₁, χ) - solU ker frcχ (τ, ζ)))
    ((Δ - (t₂ - t₁) * ker.lam τ) * solU ker frcχ (τ, ζ))
  have ha2 := abs_sub
    (∫ s in t₁..t₂, (integrandU ker frc (solU ker frc) (solV ker frc) s (ker.charPlus s t₂ ζ) -
      integrandU ker frc (solU ker frc) (solV ker frc) τ ζ))
    (∫ χ in (ζ - Δ)..ζ, (solU ker frcχ (t₁, χ) - solU ker frcχ (τ, ζ)))
  linarith

/-- Temporal derivative `∂_τ U = integrandU - lam * P` everywhere on `ker.omegaSq`. -/
theorem hasDerivWithinAt_solU_fst {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    HasDerivWithinAt (fun t ↦ solU ker frc (t, p.2))
      (integrandU ker frc (solU ker frc) (solV ker frc) p.1 p.2 -
        ker.lam p.1 * solU ker frcχ p) (Icc 0 ker.δ) p.1 := by
  rcases p with ⟨τ, ζ⟩
  have hτ : τ ∈ Icc 0 ker.δ := hp.1; have hζ : ζ ∈ Icc 0 ker.δ := hp.2
  rcases eq_or_lt_of_le hζ.1 with rfl | hζpos
  · obtain ⟨b', _, hb'_deriv, hb'_eq⟩ := hb
    have hval : integrandU ker frc (solU ker frc) (solV ker frc) τ 0 -
        ker.lam τ * solU ker frcχ (τ, 0) = b' τ := by
      rw [solU_zero_snd ker frcχ hτ, mul_comm, hb'_eq τ hτ]; ring
    rw [hval]
    exact (hb'_deriv τ hτ).congr (fun t ht ↦ solU_zero_snd ker frc ht) (solU_zero_snd ker frc hτ)
  · rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨η₁, hη₁, hF_bd⟩ := Metric.continuousWithinAt_iff.mp
      (continuousOn_integrandU_sol ker frc (τ, ζ) hp) (c / 3) (by positivity)
    obtain ⟨η₂, hη₂, hP_bd⟩ := Metric.continuousWithinAt_iff.mp
      (continuousOn_solU ker frcχ (τ, ζ) hp) (c / 3) (by positivity)
    have hbar_o := Asymptotics.isLittleO_iff.mp
      (hasDerivWithinAt_iff_isLittleO.mp (ker.hasDerivWithinAt_barChi hτ))
      (by positivity : 0 < c / (3 * (|solU ker frcχ (τ, ζ)| + 1)))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbar_o ⊢
    obtain ⟨η₃, hη₃, hbar_bd⟩ := hbar_o
    let η := min (min ζ η₁) (min η₂ η₃)
    refine ⟨η, lt_min (lt_min hζpos hη₁) (lt_min hη₂ hη₃), fun t hdist ht ↦ ?_⟩
    have hdist_abs : |t - τ| < η := by simpa [Real.dist_eq] using hdist
    have hΔ_le : |ker.barChi t - ker.barChi τ| ≤ |t - τ| := abs_barChi_sub_le ker hτ ht
    have hbar_err : |((ker.barChi t - ker.barChi τ) - (t - τ) * ker.lam τ) *
        solU ker frcχ (τ, ζ)| ≤ (c / 3) * |t - τ| := by
      have h1 := hbar_bd (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))) ht
      simp only [Real.norm_eq_abs, smul_eq_mul] at h1
      have hpos : 0 < |solU ker frcχ (τ, ζ)| + 1 := by positivity
      rw [abs_mul]
      calc |(ker.barChi t - ker.barChi τ) - (t - τ) * ker.lam τ| * |solU ker frcχ (τ, ζ)|
          ≤ (c / (3 * (|solU ker frcχ (τ, ζ)| + 1)) * |t - τ|) * (|solU ker frcχ (τ, ζ)| + 1) :=
            mul_le_mul h1 (by linarith) (abs_nonneg _) (by positivity)
        _ = (c / 3) * |t - τ| := by field_simp [hpos.ne']
    have hη_ζ : η ≤ ζ := (min_le_left _ _).trans (min_le_left _ _)
    have hη_1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hη_2 : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
    simp only [Real.norm_eq_abs, smul_eq_mul]
    rcases le_total τ t with hle | hle
    · have htab : |t - τ| = t - τ := abs_of_nonneg (sub_nonneg.mpr hle)
      have hΔ_nn : 0 ≤ ker.barChi t - ker.barChi τ :=
        sub_nonneg.mpr (ker.strictMonoOn_barChi.monotoneOn hτ ht hle)
      have hΔ_lt : ker.barChi t - ker.barChi τ < ζ := by
        rw [abs_of_nonneg hΔ_nn] at hΔ_le; linarith
      refine (solU_horiz_step_est ker frc frcχ hE₁ hE₂ hb hc hτ ht hζ hle hΔ_lt
        (fun s hs ↦ ?_) (fun χ hχ ↦ ?_) (by rwa [htab] at hbar_err)).trans_eq (by rw [htab])
      · have hsI : s ∈ Icc 0 ker.δ := ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩
        have hb1 := ker.strictMonoOn_barChi.monotoneOn hτ hsI hs.1
        have hb2 := ker.strictMonoOn_barChi.monotoneOn hsI ht hs.2
        have hd : dist (s, ker.charPlus s t ζ) (τ, ζ) < η₁ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp only
          rw [show ker.charPlus s t ζ - ζ = -(ker.barChi t - ker.barChi s) by
              rw [ker.charPlus_def]; ring,
            abs_neg, abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]
          rw [abs_of_nonneg hΔ_nn] at hΔ_le
          exact max_lt (by linarith [hs.2]) (by linarith)
        exact (hF_bd ⟨hsI, by rw [ker.charPlus_def]; linarith,
          by rw [ker.charPlus_def]; linarith [hζ.2]⟩ hd).le
      · have hd : dist (τ, χ) (τ, ζ) < η₂ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hχ.2)]
          rw [abs_of_nonneg hΔ_nn] at hΔ_le
          exact max_lt hη₂ (by linarith [hχ.1])
        exact (hP_bd ⟨hτ, ⟨by linarith [hχ.1], hχ.2.trans hζ.2⟩⟩ hd).le
    · have htab : |t - τ| = τ - t := by
        rw [show t - τ = -(τ - t) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hΔ_nn : 0 ≤ ker.barChi τ - ker.barChi t :=
        sub_nonneg.mpr (ker.strictMonoOn_barChi.monotoneOn ht hτ hle)
      have hΔ_le' : ker.barChi τ - ker.barChi t ≤ τ - t := by
        rw [show ker.barChi t - ker.barChi τ = -(ker.barChi τ - ker.barChi t) by ring,
          abs_neg, abs_of_nonneg hΔ_nn, htab] at hΔ_le; exact hΔ_le
      have hstep := solU_horiz_step_est ker frc frcχ hE₁ hE₂ hb hc ht hτ hζ hle (by linarith)
        (fun s hs ↦ ?_) (fun χ hχ ↦ ?_) (by
          rw [show (ker.barChi τ - ker.barChi t) - (τ - t) * ker.lam τ =
            -((ker.barChi t - ker.barChi τ) - (t - τ) * ker.lam τ) by ring, neg_mul, abs_neg]
          rwa [htab] at hbar_err)
      · rw [show solU ker frc (t, ζ) - solU ker frc (τ, ζ) -
            (t - τ) * (integrandU ker frc (solU ker frc) (solV ker frc) τ ζ -
              ker.lam τ * solU ker frcχ (τ, ζ)) =
            -((solU ker frc (τ, ζ) - solU ker frc (t, ζ)) -
              (τ - t) * (integrandU ker frc (solU ker frc) (solV ker frc) τ ζ -
                ker.lam τ * solU ker frcχ (τ, ζ))) by ring, abs_neg, htab]
        exact hstep
      · have hsI : s ∈ Icc 0 ker.δ := ⟨ht.1.trans hs.1, hs.2.trans hτ.2⟩
        have hb1 := ker.strictMonoOn_barChi.monotoneOn ht hsI hs.1
        have hb2 := ker.strictMonoOn_barChi.monotoneOn hsI hτ hs.2
        have hd : dist (s, ker.charPlus s τ ζ) (τ, ζ) < η₁ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp only
          rw [show ker.charPlus s τ ζ - ζ = -(ker.barChi τ - ker.barChi s) by
              rw [ker.charPlus_def]; ring,
            abs_neg, abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonneg (by linarith)]
          exact max_lt (by linarith [hs.1]) (by linarith)
        exact (hF_bd ⟨hsI, by rw [ker.charPlus_def]; linarith,
          by rw [ker.charPlus_def]; linarith [hζ.2]⟩ hd).le
      · have hd : dist (t, χ) (τ, ζ) < η₂ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hχ.2)]
          exact max_lt (hdist_abs.trans_le hη_2) (by linarith [hχ.1])
        exact (hP_bd ⟨ht, ⟨by linarith [hχ.1], hχ.2.trans hζ.2⟩⟩ hd).le

/-- Interior temporal partial derivative `partialFst (solU ker frc) p = integrandU - lam * P`. -/
theorem partialFst_solU {p : ℝ × ℝ} (hp : p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ) :
    partialFst (solU ker frc) p =
      integrandU ker frc (solU ker frc) (solV ker frc) p.1 p.2 -
        ker.lam p.1 * solU ker frcχ p :=
  ((hasDerivWithinAt_solU_fst ker frc frcχ hE₁ hE₂ hb
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).hasDerivAt
    (Icc_mem_nhds hp.1.1 hp.1.2)).deriv

/-- The Picard limit pair `(solU ker frc, solV ker frc)` is a classical `C¹` solution of the
homogenized singular linear hyperbolic system on `ker.omegaSq`. -/
theorem sol_isHomogenizedC1Sol :
    IsHomogenizedC1Sol ker frc (solU ker frc) (solV ker frc) where
  cont_U := continuousOn_solU ker frc
  cont_V := continuousOn_solV ker frc
  deriv_t_U :=
    ⟨fun p ↦ integrandU ker frc (solU ker frc) (solV ker frc) p.1 p.2 -
        ker.lam p.1 * solU ker frcχ p,
      (continuousOn_integrandU_sol ker frc).sub
        ((ker.lam_cont.comp continuous_fst.continuousOn fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.1).mul
          (continuousOn_solU ker frcχ)),
      fun _ hp ↦ hasDerivWithinAt_solU_fst ker frc frcχ hE₁ hE₂ hb hp,
      fun _ _ ↦ by dsimp only; rw [integrandU_def]; simp [ker.lam_zero]⟩
  deriv_χ_U :=
    ⟨solU ker frcχ, continuousOn_solU ker frcχ,
      fun _ hp ↦ hasDerivWithinAt_solU_snd ker frc frcχ hE₁ hE₂ hb hp⟩
  deriv_t_V :=
    ⟨fun p ↦ integrandV ker frc (solU ker frc) (solV ker frc) p.1 p.2,
      continuousOn_integrandV_sol ker frc,
      fun _ hp ↦ hasDerivWithinAt_solV_fst ker frc hp,
      fun _ _ ↦ by dsimp only; rw [integrandV_def]; simp⟩
  deriv_χ_V :=
    ⟨solV ker frcχ, continuousOn_solV ker frcχ,
      fun _ hp ↦ hasDerivWithinAt_solV_snd ker frc frcχ hE₁ hE₂ hb hp⟩
  bc_U_zero := fun _ hζ ↦ solU_zero_fst ker frc hζ
  bc_V_zero := fun _ hζ ↦ solV_zero_fst ker frc hζ
  bc_U_char := fun _ hτ ↦ solU_zero_snd ker frc hτ
  pde_U := fun p hp ↦ by
    rw [partialFst_solU ker frc frcχ hE₁ hE₂ hb hp, partialSnd_solU ker frc frcχ hE₁ hE₂ hb hp]
    ring
  pde_V := fun p hp ↦ partialFst_solV ker frc hp

end TemporalU

end TemporalRegularity

/-! ### 2. Unconditional `C¹` Uniqueness via Integral Gronwall Inequality -/

section Uniqueness

private def homIntegrandU (ker : SingularHyperbolicKernel) (dU dV : ℝ × ℝ → ℝ) (s χ : ℝ) : ℝ :=
  (dU (s, χ) - dV (s, χ)) / (2 * s) + ker.c₁ s * (dU (s, χ) - dV (s, χ)) * s -
    ker.c₂ s * dU (s, χ) * s

private def homIntegrandV (ker : SingularHyperbolicKernel) (dU dV : ℝ × ℝ → ℝ) (s χ : ℝ) : ℝ :=
  (dV (s, χ) - dU (s, χ)) / (2 * s) + ker.c₁ s * (dV (s, χ) - dU (s, χ)) * s -
    ker.c₂ s * dV (s, χ) * s

private lemma running_avg_mono {g : ℝ → ℝ} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hg : MonotoneOn g (Icc 0 t)) :
    (1 / s) * (∫ u in (0 : ℝ)..s, g u) ≤ (1 / t) * (∫ u in (0 : ℝ)..t, g u) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hI1 : IntervalIntegrable g volume 0 s :=
    (hg.mono (by rw [Set.uIcc_of_le hs.le]; exact Icc_subset_Icc_right hst)).intervalIntegrable
  have hI2 : IntervalIntegrable g volume s t :=
    (hg.mono (by rw [Set.uIcc_of_le hst]; exact Icc_subset_Icc_left hs.le)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  have hle1 : ∫ u in (0 : ℝ)..s, g u ≤ s * g s :=
    (intervalIntegral.integral_mono_on hs.le hI1 intervalIntegrable_const
      fun u hu ↦ hg ⟨hu.1, hu.2.trans hst⟩ ⟨hs.le, hst⟩ hu.2).trans_eq
      (by simp [intervalIntegral.integral_const])
  have hge2 : (t - s) * g s ≤ ∫ u in s..t, g u :=
    (by simp [intervalIntegral.integral_const] :
      (t - s) * g s = ∫ _ in s..t, g s).trans_le
      (intervalIntegral.integral_mono_on hst intervalIntegrable_const hI2
        fun u hu ↦ hg ⟨hs.le, hst⟩ ⟨hs.le.trans hu.1, hu.2⟩ hu.1)
  rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hs ht, ← hadd]
  nlinarith [mul_le_mul_of_nonneg_left hle1 (sub_nonneg.mpr hst),
    mul_le_mul_of_nonneg_left hge2 hs.le]

private lemma gronwall_zero_of_monotone_avg {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    {S : ℝ → ℝ} (hS0 : S 0 = 0) (hS_nn : ∀ t ∈ Icc 0 δ, 0 ≤ S t)
    (hS_mono : MonotoneOn S (Icc 0 δ))
    (hS_tendsto : Tendsto S (𝓝[Ioc 0 δ] 0) (𝓝 0))
    (hineq : ∀ t ∈ Ioc 0 δ, S t ≤ (1 / t) * ∫ u in (0 : ℝ)..t, (1 + C * u ^ 2) * S u) :
    ∀ t ∈ Icc 0 δ, S t = 0 := by
  let g : ℝ → ℝ := fun u ↦ (1 + C * u ^ 2) * S u
  have hg_mono : MonotoneOn g (Icc 0 δ) := fun a ha b hb hab ↦
    mul_le_mul (by nlinarith [sq_le_sq' (by linarith [ha.1, hb.1]) hab])
      (hS_mono ha hb hab) (hS_nn a ha) (by positivity [hC])
  have hg_nn : ∀ u ∈ Icc 0 δ, 0 ≤ g u := fun u hu ↦ mul_nonneg (by positivity [hC]) (hS_nn u hu)
  have hg_int : ∀ a ∈ Icc 0 δ, ∀ b ∈ Icc 0 δ, IntervalIntegrable g volume a b := fun a ha b hb ↦
    (hg_mono.mono ((convex_Icc 0 δ).ordConnected.uIcc_subset ha hb)).intervalIntegrable
  let H : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  let y : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else H t / t
  have hH_cont : ContinuousOn H (Icc 0 δ) := fun t ht ↦ by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    let M₀ := g δ + 1
    have hM₀ : 0 < M₀ := by linarith [hg_nn δ ⟨hδ.le, le_rfl⟩]
    refine ⟨ε / M₀, div_pos hε hM₀, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hdiff : H s - H t = ∫ u in t..s, g u := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_int 0 ⟨le_rfl, hδ.le⟩ t ht) (hg_int t ht s hs)
      dsimp [H]; linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := t) (b := s)
      (C := g δ) fun u hu ↦ by
        have huI := (convex_Icc 0 δ).ordConnected.uIcc_subset ht hs (Set.uIoc_subset_uIcc hu)
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn u huI)]
        exact hg_mono huI ⟨hδ.le, le_rfl⟩ huI.2
    rw [hdiff]; rw [Real.norm_eq_abs] at hnorm
    calc |∫ u in t..s, g u| ≤ M₀ * |s - t| :=
          hnorm.trans (mul_le_mul_of_nonneg_right (by dsimp [M₀]; linarith) (abs_nonneg _))
      _ < M₀ * (ε / M₀) := mul_lt_mul_of_pos_left hdist hM₀
      _ = ε := by field_simp [hM₀.ne']
  have hy_cont : ContinuousOn y (Icc 0 δ) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      have hK : 0 < 1 + C * δ ^ 2 := by positivity [hC]
      obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hS_tendsto
        (ε / (1 + C * δ ^ 2)) (div_pos hε hK)
      refine ⟨η, hη, fun s hs hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hspos
      · simpa [y] using hε
      · have hys_nn : 0 ≤ y s := by
          simp only [y, not_le.mpr hspos, ↓reduceIte]
          exact div_nonneg (intervalIntegral.integral_nonneg hspos.le
            fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans hs.2⟩) hspos.le
        have hys_le : y s ≤ (1 + C * δ ^ 2) * S s := by
          simp only [y, not_le.mpr hspos, ↓reduceIte, H]
          rw [div_le_iff₀ hspos]
          calc ∫ u in (0 : ℝ)..s, g u ≤ ∫ _ in (0 : ℝ)..s, (1 + C * δ ^ 2) * S s :=
                intervalIntegral.integral_mono_on hspos.le (hg_int 0 ⟨le_rfl, hδ.le⟩ s hs)
                  intervalIntegrable_const fun u hu ↦
                    mul_le_mul
                      (by nlinarith [sq_le_sq' (by linarith [hu.1, hδ]) (hu.2.trans hs.2)])
                      (hS_mono ⟨hu.1, hu.2.trans hs.2⟩ hs hu.2)
                      (hS_nn u ⟨hu.1, hu.2.trans hs.2⟩) hK.le
            _ = (1 + C * δ ^ 2) * S s * s := by simp [intervalIntegral.integral_const]; ring
        have hS_lt : S s < ε / (1 + C * δ ^ 2) := by
          have := hη_bd ⟨hspos, hs.2⟩ hdist
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hS_nn s hs)] at this
        rw [Real.dist_eq, show y 0 = 0 by simp [y], sub_zero, abs_of_nonneg hys_nn]
        calc y s ≤ (1 + C * δ ^ 2) * S s := hys_le
          _ < (1 + C * δ ^ 2) * (ε / (1 + C * δ ^ 2)) := mul_lt_mul_of_pos_left hS_lt hK
          _ = ε := by field_simp [hK.ne']
    · exact ((hH_cont t ht).div continuousWithinAt_id htpos.ne').congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htpos)] with s hs
            simp [y, not_le.mpr hs]) (by simp [y, not_le.mpr htpos])
  let z : ℝ → ℝ := fun t ↦ Real.exp (-C * t ^ 2) * y t
  have hz_cont : ContinuousOn z (Icc 0 δ) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul hy_cont
  obtain ⟨s₀, hs₀, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hδ.le⟩ hz_cont
  have hz_nonpos : z s₀ ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hs₀_pos : 0 < s₀ := by
      rcases eq_or_lt_of_le hs₀.1 with h0 | hlt
      · rw [← h0] at hpos; simp [z, y] at hpos
      · exact hlt
    have hI_le : H s₀ ≤ ∫ u in (0 : ℝ)..s₀,
        (1 + C * u ^ 2) * Real.exp (C * u ^ 2) * z s₀ :=
      intervalIntegral.integral_mono_on hs₀_pos.le (hg_int 0 ⟨le_rfl, hδ.le⟩ s₀ hs₀)
        ((by fun_prop : Continuous fun u ↦
          (1 + C * u ^ 2) * Real.exp (C * u ^ 2) * z s₀).intervalIntegrable 0 s₀) fun u hu ↦ by
        have huI : u ∈ Icc 0 δ := ⟨hu.1, hu.2.trans hs₀.2⟩
        have hSu : S u ≤ Real.exp (C * u ^ 2) * z s₀ := by
          rcases eq_or_lt_of_le hu.1 with rfl | hupos
          · rw [hS0]; positivity
          · have h1 := hineq u ⟨hupos, huI.2⟩
            rw [one_div_mul_eq_div] at h1
            have hyu : S u ≤ y u := by simp only [y, not_le.mpr hupos, ↓reduceIte, H]; exact h1
            have hyeq : y u = Real.exp (C * u ^ 2) * z u := by
              dsimp [z]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
            rw [hyeq] at hyu
            exact hyu.trans (mul_le_mul_of_nonneg_left (hs₀_max huI) (Real.exp_pos _).le)
        calc g u = (1 + C * u ^ 2) * S u := rfl
          _ ≤ (1 + C * u ^ 2) * (Real.exp (C * u ^ 2) * z s₀) :=
              mul_le_mul_of_nonneg_left hSu (by positivity [hC])
          _ = (1 + C * u ^ 2) * Real.exp (C * u ^ 2) * z s₀ := by ring
    have hdiff_pos : 0 < ∫ u in (0 : ℝ)..s₀, C * u ^ 2 * Real.exp (C * u ^ 2) * z s₀ := by
      have hlow : ∫ u in (0 : ℝ)..s₀, C * z s₀ * u ^ 2 = C * z s₀ * s₀ ^ 3 / 3 := by
        rw [intervalIntegral.integral_const_mul, integral_pow]; ring
      have hle_exp : ∫ u in (0 : ℝ)..s₀, C * z s₀ * u ^ 2 ≤
          ∫ u in (0 : ℝ)..s₀, C * u ^ 2 * Real.exp (C * u ^ 2) * z s₀ :=
        intervalIntegral.integral_mono_on hs₀_pos.le
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 s₀)
          ((by fun_prop : Continuous fun u ↦
            C * u ^ 2 * Real.exp (C * u ^ 2) * z s₀).intervalIntegrable 0 s₀) fun u _ ↦ by
            have he : (1 : ℝ) ≤ Real.exp (C * u ^ 2) := Real.one_le_exp (by positivity)
            have hnn : 0 ≤ C * u ^ 2 * z s₀ := by positivity
            nlinarith
      linarith [show (0 : ℝ) < C * z s₀ * s₀ ^ 3 / 3 by positivity]
    have hftc : (∫ u in (0 : ℝ)..s₀, (1 + 2 * C * u ^ 2) * Real.exp (C * u ^ 2) * z s₀) =
        s₀ * Real.exp (C * s₀ ^ 2) * z s₀ := by
      have hd : ∀ u ∈ Set.uIcc 0 s₀,
          HasDerivAt (fun x ↦ x * Real.exp (C * x ^ 2) * z s₀)
            ((1 + 2 * C * u ^ 2) * Real.exp (C * u ^ 2) * z s₀) u := fun u _ ↦
        (((hasDerivAt_id' u).mul (((hasDerivAt_pow 2 u).const_mul C).exp)).mul_const
          (z s₀)).congr_deriv (by ring)
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun u ↦
          (1 + 2 * C * u ^ 2) * Real.exp (C * u ^ 2) * z s₀).intervalIntegrable 0 s₀)
    have hadd_int :
        (∫ u in (0 : ℝ)..s₀, (1 + C * u ^ 2) * Real.exp (C * u ^ 2) * z s₀) +
        (∫ u in (0 : ℝ)..s₀, C * u ^ 2 * Real.exp (C * u ^ 2) * z s₀) =
        ∫ u in (0 : ℝ)..s₀, (1 + 2 * C * u ^ 2) * Real.exp (C * u ^ 2) * z s₀ := by
      rw [← intervalIntegral.integral_add
        ((by fun_prop : Continuous fun u ↦
          (1 + C * u ^ 2) * Real.exp (C * u ^ 2) * z s₀).intervalIntegrable 0 s₀)
        ((by fun_prop : Continuous fun u ↦
          C * u ^ 2 * Real.exp (C * u ^ 2) * z s₀).intervalIntegrable 0 s₀)]
      congr 1; ext u; ring
    have hy_lt : y s₀ < Real.exp (C * s₀ ^ 2) * z s₀ := by
      simp only [y, not_le.mpr hs₀_pos, ↓reduceIte]; rw [div_lt_iff₀ hs₀_pos]; linarith
    have hy_eq : y s₀ = Real.exp (C * s₀ ^ 2) * z s₀ := by
      dsimp [z]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    linarith
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · exact hS0
  · have hyt : y t ≤ 0 := by
      have hyeq : y t = Real.exp (C * t ^ 2) * z t := by
        dsimp [z]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      rw [hyeq]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        ((hs₀_max ht).trans hz_nonpos)
    have h1 := hineq t ⟨htpos, ht.2⟩
    rw [one_div_mul_eq_div] at h1
    simp only [y, not_le.mpr htpos, ↓reduceIte, H] at hyt
    exact le_antisymm (h1.trans hyt) (hS_nn t ht)

private lemma hom_integrand_pt_bound (ker : SingularHyperbolicKernel)
    {dU dV : ℝ × ℝ → ℝ} {u χ Sval : ℝ} (hu : u ∈ Icc 0 ker.δ) (hS_nn : 0 ≤ Sval)
    (hU : |dU (u, χ)| ≤ u * Sval) (hV : |dV (u, χ)| ≤ u * Sval)
    (hD : |dU (u, χ) - dV (u, χ)| ≤ u * Sval) :
    |homIntegrandU ker dU dV u χ| ≤ (1 / 2) * ((1 + 3 * ker.K * u ^ 2) * Sval) ∧
    |homIntegrandV ker dU dV u χ| ≤ (1 / 2) * ((1 + 3 * ker.K * u ^ 2) * Sval) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hupos
  · simp only [homIntegrandU, homIntegrandV, mul_zero, div_zero, zero_add, sub_zero, abs_zero]
    exact ⟨by positivity [ker.hK_pos], by positivity [ker.hK_pos]⟩
  · have hc₁ := ker.c₁_bound u hu; have hc₂ := ker.c₂_bound u hu
    have h1 : |(dU (u, χ) - dV (u, χ)) / (2 * u)| ≤ (1 / 2) * Sval := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * u)]
      exact (div_le_div_of_nonneg_right hD (by positivity)).trans_eq (by field_simp [hupos.ne'])
    have h2 : |ker.c₁ u * (dU (u, χ) - dV (u, χ)) * u| ≤ (ker.K / 2) * u ^ 2 * Sval := by
      rw [abs_mul, abs_mul, abs_of_pos hupos]
      have hm := mul_le_mul hc₁ hD (abs_nonneg _) (by linarith [ker.hK_pos])
      nlinarith [mul_le_mul_of_nonneg_right hm hupos.le]
    have h3U : |ker.c₂ u * dU (u, χ) * u| ≤ ker.K * u ^ 2 * Sval := by
      rw [abs_mul, abs_mul, abs_of_pos hupos]
      have hm := mul_le_mul hc₂ hU (abs_nonneg _) ker.hK_pos.le
      nlinarith [mul_le_mul_of_nonneg_right hm hupos.le]
    have h3V : |ker.c₂ u * dV (u, χ) * u| ≤ ker.K * u ^ 2 * Sval := by
      rw [abs_mul, abs_mul, abs_of_pos hupos]
      have hm := mul_le_mul hc₂ hV (abs_nonneg _) ker.hK_pos.le
      nlinarith [mul_le_mul_of_nonneg_right hm hupos.le]
    have h1' : |(dV (u, χ) - dU (u, χ)) / (2 * u)| ≤ (1 / 2) * Sval := by
      rwa [show dV (u, χ) - dU (u, χ) = -(dU (u, χ) - dV (u, χ)) by ring, neg_div, abs_neg]
    have h2' : |ker.c₁ u * (dV (u, χ) - dU (u, χ)) * u| ≤ (ker.K / 2) * u ^ 2 * Sval := by
      rwa [show ker.c₁ u * (dV (u, χ) - dU (u, χ)) * u =
        -(ker.c₁ u * (dU (u, χ) - dV (u, χ)) * u) by ring, abs_neg]
    refine ⟨?_, ?_⟩
    · unfold homIntegrandU
      linarith [abs_sub ((dU (u, χ) - dV (u, χ)) / (2 * u) +
        ker.c₁ u * (dU (u, χ) - dV (u, χ)) * u) (ker.c₂ u * dU (u, χ) * u),
        abs_add_le ((dU (u, χ) - dV (u, χ)) / (2 * u)) (ker.c₁ u * (dU (u, χ) - dV (u, χ)) * u)]
    · unfold homIntegrandV
      linarith [abs_sub ((dV (u, χ) - dU (u, χ)) / (2 * u) +
        ker.c₁ u * (dV (u, χ) - dU (u, χ)) * u) (ker.c₂ u * dV (u, χ) * u),
        abs_add_le ((dV (u, χ) - dU (u, χ)) / (2 * u)) (ker.c₁ u * (dV (u, χ) - dU (u, χ)) * u)]

private lemma hom_integral_eqs_of_diff {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {U₁ V₁ U₂ V₂ Ut₁ Uχ₁ Vt₁ Ut₂ Uχ₂ Vt₂ : ℝ × ℝ → ℝ}
    (h₁ : IsHomogenizedC1Sol ker frc U₁ V₁) (h₂ : IsHomogenizedC1Sol ker frc U₂ V₂)
    (hUt₁_c : ContinuousOn Ut₁ ker.omegaSq) (hUχ₁_c : ContinuousOn Uχ₁ ker.omegaSq)
    (hVt₁_c : ContinuousOn Vt₁ ker.omegaSq) (hUt₂_c : ContinuousOn Ut₂ ker.omegaSq)
    (hUχ₂_c : ContinuousOn Uχ₂ ker.omegaSq) (hVt₂_c : ContinuousOn Vt₂ ker.omegaSq)
    (hUt₁ : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ U₁ (t, p.2)) (Ut₁ p) (Icc 0 ker.δ) p.1)
    (hUt₁_0 : ∀ ζ ∈ Icc 0 ker.δ, Ut₁ (0, ζ) = 0)
    (hUχ₁ : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun χ ↦ U₁ (p.1, χ)) (Uχ₁ p) (Icc 0 ker.δ) p.2)
    (hVt₁ : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ V₁ (t, p.2)) (Vt₁ p) (Icc 0 ker.δ) p.1)
    (hVt₁_0 : ∀ ζ ∈ Icc 0 ker.δ, Vt₁ (0, ζ) = 0)
    (hUt₂ : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ U₂ (t, p.2)) (Ut₂ p) (Icc 0 ker.δ) p.1)
    (hUt₂_0 : ∀ ζ ∈ Icc 0 ker.δ, Ut₂ (0, ζ) = 0)
    (hUχ₂ : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun χ ↦ U₂ (p.1, χ)) (Uχ₂ p) (Icc 0 ker.δ) p.2)
    (hVt₂ : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ V₂ (t, p.2)) (Vt₂ p) (Icc 0 ker.δ) p.1)
    (hVt₂_0 : ∀ ζ ∈ Icc 0 ker.δ, Vt₂ (0, ζ) = 0) :
    (∀ p ∈ ker.omegaSq,
      (Ut₂ p - Ut₁ p) + ker.lam p.1 * (Uχ₂ p - Uχ₁ p) =
        homIntegrandU ker (fun q ↦ U₂ q - U₁ q) (fun q ↦ V₂ q - V₁ q) p.1 p.2) ∧
    (∀ p ∈ ker.omegaSq,
      Vt₂ p - Vt₁ p = homIntegrandV ker (fun q ↦ U₂ q - U₁ q) (fun q ↦ V₂ q - V₁ q) p.1 p.2) ∧
    (∀ p ∈ ker.omegaSq,
      V₂ p - V₁ p = ∫ s in (0 : ℝ)..p.1,
        homIntegrandV ker (fun q ↦ U₂ q - U₁ q) (fun q ↦ V₂ q - V₁ q) s p.2) ∧
    (∀ p ∈ ker.omegaSq,
      U₂ p - U₁ p = ∫ s in ker.tauOne p.1 p.2..p.1,
        homIntegrandU ker (fun q ↦ U₂ q - U₁ q) (fun q ↦ V₂ q - V₁ q) s
          (ker.charPlus s p.1 p.2)) := by
  let dU : ℝ × ℝ → ℝ := fun q ↦ U₂ q - U₁ q
  let dV : ℝ × ℝ → ℝ := fun q ↦ V₂ q - V₁ q
  let dUt : ℝ × ℝ → ℝ := fun q ↦ Ut₂ q - Ut₁ q
  let dUχ : ℝ × ℝ → ℝ := fun q ↦ Uχ₂ q - Uχ₁ q
  let dVt : ℝ × ℝ → ℝ := fun q ↦ Vt₂ q - Vt₁ q
  have hpdeU : ∀ p ∈ ker.omegaSq, dUt p + ker.lam p.1 * dUχ p = homIntegrandU ker dU dV p.1 p.2 :=
    fun p hp ↦ by
      have e1 := h₁.pde_U_on_omegaSq hUt₁_c hUχ₁_c hUt₁ hUt₁_0 hUχ₁ p hp
      have e2 := h₂.pde_U_on_omegaSq hUt₂_c hUχ₂_c hUt₂ hUt₂_0 hUχ₂ p hp
      rw [integrandU_def] at e1 e2
      dsimp [dUt, dUχ, dU, dV, homIntegrandU]
      linarith [show ((U₂ p - U₁ p) - (V₂ p - V₁ p)) / (2 * p.1) +
        ker.c₁ p.1 * ((U₂ p - U₁ p) - (V₂ p - V₁ p)) * p.1 - ker.c₂ p.1 * (U₂ p - U₁ p) * p.1 =
        ((U₂ p - V₂ p) / (2 * p.1) + ker.c₁ p.1 * (U₂ p - V₂ p) * p.1 -
          ker.c₂ p.1 * U₂ p * p.1 + frc.E₁ p * p.1) -
        ((U₁ p - V₁ p) / (2 * p.1) + ker.c₁ p.1 * (U₁ p - V₁ p) * p.1 -
          ker.c₂ p.1 * U₁ p * p.1 + frc.E₁ p * p.1) by ring]
  have hpdeV : ∀ p ∈ ker.omegaSq, dVt p = homIntegrandV ker dU dV p.1 p.2 := fun p hp ↦ by
    have e1 := h₁.pde_V_on_omegaSq hVt₁_c hVt₁ hVt₁_0 p hp
    have e2 := h₂.pde_V_on_omegaSq hVt₂_c hVt₂ hVt₂_0 p hp
    rw [integrandV_def] at e1 e2
    dsimp [dVt, dU, dV, homIntegrandV]
    linarith [show ((V₂ p - V₁ p) - (U₂ p - U₁ p)) / (2 * p.1) +
      ker.c₁ p.1 * ((V₂ p - V₁ p) - (U₂ p - U₁ p)) * p.1 - ker.c₂ p.1 * (V₂ p - V₁ p) * p.1 =
      ((V₂ p - U₂ p) / (2 * p.1) + ker.c₁ p.1 * (V₂ p - U₂ p) * p.1 -
        ker.c₂ p.1 * V₂ p * p.1 + frc.E₂ p * p.1) -
      ((V₁ p - U₁ p) / (2 * p.1) + ker.c₁ p.1 * (V₁ p - U₁ p) * p.1 -
        ker.c₂ p.1 * V₁ p * p.1 + frc.E₂ p * p.1) by ring]
  refine ⟨hpdeU, hpdeV, fun p hp ↦ ?_, fun ⟨τ, ζ⟩ hp ↦ ?_⟩
  · have hsub : Icc 0 p.1 ⊆ Icc 0 ker.δ := Icc_subset_Icc_right hp.1.2
    have hcontV : ContinuousOn (fun s ↦ dV (s, p.2)) (Icc 0 p.1) :=
      (h₂.cont_V.sub h₁.cont_V).comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hs ↦ ⟨hsub hs, hp.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1.1 hcontV
      (fun s hs ↦ ((hVt₂ (s, p.2) ⟨hsub (Ioo_subset_Icc_self hs), hp.2⟩).sub
        (hVt₁ (s, p.2) ⟨hsub (Ioo_subset_Icc_self hs), hp.2⟩)).hasDerivAt
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hp.1.2)))
      (intervalIntegrable_fst_slice ker (hVt₂_c.sub hVt₁_c) hp.2 ⟨le_rfl, ker.hδ_pos.le⟩ hp.1)
    have hdV0 : dV (0, p.2) = 0 := by
      dsimp [dV]; rw [h₂.bc_V_zero p.2 hp.2, h₁.bc_V_zero p.2 hp.2, sub_self]
    rw [hdV0, sub_zero] at hftc
    change dV (p.1, p.2) = _
    rw [← hftc]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hp.1.1] at hs; exact hpdeV (s, p.2) ⟨hsub hs, hp.2⟩
  · let τ₁ := ker.tauOne τ ζ
    have hτ₁_mem : τ₁ ∈ Icc 0 ker.δ := ker.tauOne_mem hp.1 hp.2
    have hτ₁_le : τ₁ ≤ τ := ker.tauOne_le hp.1 hp.2
    have hsub_s : Icc τ₁ τ ⊆ Icc 0 ker.δ := Icc_subset_Icc hτ₁_mem.1 hp.1.2
    have hch_c := continuousOn_charPlus_Icc ker (τ := τ) (ζ := ζ) hτ₁_mem hp.1
    have hcontU : ContinuousOn (fun s ↦ dU (s, ker.charPlus s τ ζ)) (Icc τ₁ τ) :=
      (h₂.cont_U.sub h₁.cont_U).comp (continuousOn_id.prodMk hch_c)
        fun _ hs ↦ ⟨hsub_s hs, ker.charPlus_mem_Icc hp.1 hp.2 hs⟩
    have hIntU : IntervalIntegrable
        (fun s ↦ dUt (s, ker.charPlus s τ ζ) + ker.lam s * dUχ (s, ker.charPlus s τ ζ))
        volume τ₁ τ :=
      intervalIntegrable_charPlus_seg ker (F := fun q ↦ dUt q + ker.lam q.1 * dUχ q)
        ((hUt₂_c.sub hUt₁_c).add ((ker.lam_cont.comp continuous_fst.continuousOn
          fun _ (hq : _ ∈ ker.omegaSq) ↦ hq.1).mul (hUχ₂_c.sub hUχ₁_c)))
        hp.1 hp.2 ⟨le_rfl, hτ₁_le⟩ ⟨hτ₁_le, le_rfl⟩ hτ₁_le
    have hdU_cd : ContDiffOn ℝ 1 dU (Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ) :=
      h₂.contDiffOn_U.sub h₁.contDiffOn_U
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ₁_le hcontU
      (fun s hs ↦ by
        have hsIoo : s ∈ Ioo 0 ker.δ :=
          ⟨lt_of_le_of_lt hτ₁_mem.1 hs.1, lt_of_lt_of_le hs.2 hp.1.2⟩
        have hchIoo : ker.charPlus s τ ζ ∈ Ioo 0 ker.δ := by
          have htop := ker.strictMonoOn_barChi (hsub_s (Ioo_subset_Icc_self hs)) hp.1 hs.2
          have hbot := ker.strictMonoOn_barChi hτ₁_mem (hsub_s (Ioo_subset_Icc_self hs)) hs.1
          have hbar_δ := ker.strictMonoOn_barChi.monotoneOn hp.1 ⟨ker.hδ_pos.le, le_rfl⟩ hp.1.2
          have hbot_eq : ker.barChi τ₁ = max 0 (ker.barChi τ - ζ) := by
            dsimp [τ₁]; rw [ker.tauOne_def, ker.barChi_invBarChi]
            exact ⟨le_max_left _ _, max_le (ker.barChi_nonneg ⟨ker.hδ_pos.le, le_rfl⟩)
              (by linarith [hbar_δ, hp.2.1])⟩
          have hmax : ker.barChi τ - ζ ≤ ker.barChi τ₁ := hbot_eq ▸ le_max_right _ _
          rw [ker.charPlus_def]; exact ⟨by linarith, by linarith [hp.2.2]⟩
        have hgr := hasDerivAt_comp_graph_real (isOpen_Ioo.prod isOpen_Ioo) hdU_cd (z := s)
          ⟨hsIoo, hchIoo⟩ (ker.hasDerivAt_charPlus hsIoo τ ζ)
        have hqSq : (s, ker.charPlus s τ ζ) ∈ ker.omegaSq :=
          ⟨Ioo_subset_Icc_self hsIoo, Ioo_subset_Icc_self hchIoo⟩
        have hpf : partialFst dU (s, ker.charPlus s τ ζ) = dUt (s, ker.charPlus s τ ζ) :=
          (((hUt₂ _ hqSq).sub (hUt₁ _ hqSq)).hasDerivAt (Icc_mem_nhds hsIoo.1 hsIoo.2)).deriv
        have hps : partialSnd dU (s, ker.charPlus s τ ζ) = dUχ (s, ker.charPlus s τ ζ) :=
          (((hUχ₂ _ hqSq).sub (hUχ₁ _ hqSq)).hasDerivAt (Icc_mem_nhds hchIoo.1 hchIoo.2)).deriv
        simpa only [hpf, hps, mul_comm] using hgr) hIntU
    have hbot0 : dU (τ₁, ker.charPlus τ₁ τ ζ) = 0 := by
      rcases le_or_gt ζ (ker.barChi τ) with hle | hgt
      · rw [ker.charPlus_tauOne_of_le hp.1 hp.2 hle]
        dsimp [dU]; rw [h₂.bc_U_char τ₁ hτ₁_mem, h₁.bc_U_char τ₁ hτ₁_mem, sub_self]
      · have hτ₁0 : τ₁ = 0 := ker.tauOne_eq_zero_of_ge hgt.le
        have hchI : ker.charPlus 0 τ ζ ∈ Icc 0 ker.δ :=
          hτ₁0 ▸ ker.charPlus_mem_Icc hp.1 hp.2 ⟨le_rfl, hτ₁_le⟩
        rw [hτ₁0]; dsimp [dU]; rw [h₂.bc_U_zero _ hchI, h₁.bc_U_zero _ hchI, sub_self]
    rw [ker.charPlus_self, hbot0, sub_zero] at hftc
    change dU (τ, ζ) = _
    rw [← hftc]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hτ₁_le] at hs
      exact hpdeU (s, ker.charPlus s τ ζ) ⟨hsub_s hs, ker.charPlus_mem_Icc hp.1 hp.2 hs⟩

/-- Unconditional uniqueness of classical `C¹` solutions to the homogenized singular linear
hyperbolic system on `ker.omegaSq`. -/
theorem isHomogenizedC1Sol_unique {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {U₁ V₁ U₂ V₂ : ℝ × ℝ → ℝ}
    (h₁ : IsHomogenizedC1Sol ker frc U₁ V₁) (h₂ : IsHomogenizedC1Sol ker frc U₂ V₂) :
    ∀ p ∈ ker.omegaSq, U₁ p = U₂ p ∧ V₁ p = V₂ p := by
  let dU : ℝ × ℝ → ℝ := fun p ↦ U₂ p - U₁ p
  let dV : ℝ × ℝ → ℝ := fun p ↦ V₂ p - V₁ p
  obtain ⟨Ut₁, hUt₁_c, hUt₁, hUt₁_0⟩ := h₁.deriv_t_U
  obtain ⟨Uχ₁, hUχ₁_c, hUχ₁⟩ := h₁.deriv_χ_U
  obtain ⟨Vt₁, hVt₁_c, hVt₁, hVt₁_0⟩ := h₁.deriv_t_V
  obtain ⟨Ut₂, hUt₂_c, hUt₂, hUt₂_0⟩ := h₂.deriv_t_U
  obtain ⟨Uχ₂, hUχ₂_c, hUχ₂⟩ := h₂.deriv_χ_U
  obtain ⟨Vt₂, hVt₂_c, hVt₂, hVt₂_0⟩ := h₂.deriv_t_V
  let dUt : ℝ × ℝ → ℝ := fun p ↦ Ut₂ p - Ut₁ p
  let dUχ : ℝ × ℝ → ℝ := fun p ↦ Uχ₂ p - Uχ₁ p
  let dVt : ℝ × ℝ → ℝ := fun p ↦ Vt₂ p - Vt₁ p
  have hdUt_cont : ContinuousOn dUt ker.omegaSq := hUt₂_c.sub hUt₁_c
  have hdUχ_cont : ContinuousOn dUχ ker.omegaSq := hUχ₂_c.sub hUχ₁_c
  have hdVt_cont : ContinuousOn dVt ker.omegaSq := hVt₂_c.sub hVt₁_c
  obtain ⟨hpdeU, hpdeV, hdV_int_eq, hdU_int_eq⟩ := hom_integral_eqs_of_diff h₁ h₂
    hUt₁_c hUχ₁_c hVt₁_c hUt₂_c hUχ₂_c hVt₂_c hUt₁ hUt₁_0 hUχ₁ hVt₁ hVt₁_0
    hUt₂ hUt₂_0 hUχ₂ hVt₂ hVt₂_0
  have hdU_0 : ∀ ζ ∈ Icc 0 ker.δ, dU (0, ζ) = 0 := fun ζ hζ ↦ by
    dsimp [dU]; rw [h₂.bc_U_zero ζ hζ, h₁.bc_U_zero ζ hζ, sub_self]
  have hdV_0 : ∀ ζ ∈ Icc 0 ker.δ, dV (0, ζ) = 0 := fun ζ hζ ↦ by
    dsimp [dV]; rw [h₂.bc_V_zero ζ hζ, h₁.bc_V_zero ζ hζ, sub_self]
  have hdUt_0 : ∀ ζ ∈ Icc 0 ker.δ, dUt (0, ζ) = 0 := fun ζ hζ ↦ by
    dsimp [dUt]; rw [hUt₂_0 ζ hζ, hUt₁_0 ζ hζ, sub_self]
  have hdVt_0 : ∀ ζ ∈ Icc 0 ker.δ, dVt (0, ζ) = 0 := fun ζ hζ ↦ by
    dsimp [dVt]; rw [hVt₂_0 ζ hζ, hVt₁_0 ζ hζ, sub_self]
  obtain ⟨BU, hBU⟩ := ker.isCompact_omegaSq.exists_bound_of_continuousOn hdUt_cont
  obtain ⟨BV, hBV⟩ := ker.isCompact_omegaSq.exists_bound_of_continuousOn hdVt_cont
  let B : ℝ := max (max BU BV) 0
  have hmvt_d : ∀ (r M : ℝ), 0 ≤ M → r ∈ Icc 0 ker.δ →
      (∀ s ∈ Icc 0 r, ∀ ζ ∈ Icc 0 ker.δ, |dUt (s, ζ)| ≤ M ∧ |dVt (s, ζ)| ≤ M) →
      ∀ s ∈ Ioc 0 r, ∀ ζ ∈ Icc 0 ker.δ,
        |dU (s, ζ)| / s ≤ M ∧ |dV (s, ζ)| / s ≤ M ∧ |dU (s, ζ) - dV (s, ζ)| / s ≤ 2 * M := by
    intro r M hM hr hbd s hs ζ hζ
    have hsub : Icc 0 s ⊆ Icc 0 ker.δ := Icc_subset_Icc_right (hs.2.trans hr.2)
    have h1 := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ dU (t, ζ)) (f' := fun t ↦ dUt (t, ζ)) (C := M)
      (fun t ht ↦ ((hUt₂ (t, ζ) ⟨hsub ht, hζ⟩).sub (hUt₁ (t, ζ) ⟨hsub ht, hζ⟩)).mono hsub)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using (hbd t ⟨ht.1, ht.2.trans hs.2⟩ ζ hζ).1)
      ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩
    have h2 := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ dV (t, ζ)) (f' := fun t ↦ dVt (t, ζ)) (C := M)
      (fun t ht ↦ ((hVt₂ (t, ζ) ⟨hsub ht, hζ⟩).sub (hVt₁ (t, ζ) ⟨hsub ht, hζ⟩)).mono hsub)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using (hbd t ⟨ht.1, ht.2.trans hs.2⟩ ζ hζ).2)
      ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩
    rw [hdU_0 ζ hζ, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs.1] at h1
    rw [hdV_0 ζ hζ, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs.1] at h2
    exact ⟨(div_le_iff₀ hs.1).mpr h1, (div_le_iff₀ hs.1).mpr h2,
      (div_le_iff₀ hs.1).mpr ((abs_sub _ _).trans (by linarith))⟩
  let Sset : ℝ → Set ℝ := fun t ↦
    {r : ℝ | r = 0 ∨ ∃ s ∈ Ioc 0 t, ∃ ζ ∈ Icc 0 ker.δ,
      r = max (max (|dU (s, ζ)| / s) (|dV (s, ζ)| / s)) (|dU (s, ζ) - dV (s, ζ)| / s)}
  let S : ℝ → ℝ := fun t ↦ sSup (Sset t)
  have hSset_ne : ∀ t, (Sset t).Nonempty := fun _ ↦ ⟨0, Or.inl rfl⟩
  have hSset_bdd : ∀ t ∈ Icc 0 ker.δ, BddAbove (Sset t) := fun t ht ↦ ⟨2 * B, by
    rintro r (rfl | ⟨s, hs, ζ, hζ, rfl⟩)
    · linarith [le_max_right (max BU BV) 0]
    · have hbd := hmvt_d t B (le_max_right _ _) ht (fun u hu χ hχ ↦
        ⟨(by simpa [Real.norm_eq_abs] using hBU (u, χ) ⟨⟨hu.1, hu.2.trans ht.2⟩, hχ⟩ :
            |dUt (u, χ)| ≤ BU).trans ((le_max_left _ _).trans (le_max_left _ _)),
         (by simpa [Real.norm_eq_abs] using hBV (u, χ) ⟨⟨hu.1, hu.2.trans ht.2⟩, hχ⟩ :
            |dVt (u, χ)| ≤ BV).trans ((le_max_right _ _).trans (le_max_left _ _))⟩) s hs ζ hζ
      exact max_le (max_le (by linarith [hbd.1, le_max_right (max BU BV) 0])
        (by linarith [hbd.2.1, le_max_right (max BU BV) 0])) hbd.2.2⟩
  have hS0 : S 0 = 0 := by
    have hset0 : Sset 0 = {0} := by
      ext r; simp only [Sset, Set.mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim id fun ⟨_, hs, _⟩ ↦ by linarith [hs.1, hs.2], Or.inl⟩
    simp [S, hset0]
  have hS_nn : ∀ t ∈ Icc 0 ker.δ, 0 ≤ S t := fun t ht ↦ le_csSup (hSset_bdd t ht) (Or.inl rfl)
  have hS_mono : MonotoneOn S (Icc 0 ker.δ) := fun a _ b hb hab ↦
    csSup_le_csSup (hSset_bdd b hb) (hSset_ne a) fun _ hr ↦
      hr.elim Or.inl fun ⟨s, hs, ζ, hζ, heq⟩ ↦ Or.inr ⟨s, ⟨hs.1, hs.2.trans hab⟩, ζ, hζ, heq⟩
  have hS_ge : ∀ {u : ℝ} (hu : u ∈ Ioc 0 ker.δ) {χ : ℝ} (hχ : χ ∈ Icc 0 ker.δ),
      |dU (u, χ)| ≤ u * S u ∧ |dV (u, χ)| ≤ u * S u ∧ |dU (u, χ) - dV (u, χ)| ≤ u * S u := by
    intro u hu χ hχ
    have hmem := le_csSup (hSset_bdd u ⟨hu.1.le, hu.2⟩) (Or.inr ⟨u, ⟨hu.1, le_rfl⟩, χ, hχ, rfl⟩)
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm, ← div_le_iff₀ hu.1]
      exact ((le_max_left _ _).trans (le_max_left _ _)).trans hmem
    · rw [mul_comm, ← div_le_iff₀ hu.1]
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans hmem
    · rw [mul_comm, ← div_le_iff₀ hu.1]; exact (le_max_right _ _).trans hmem
  have hS_tendsto : Tendsto S (𝓝[Ioc 0 ker.δ] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨η₁, hη₁, hbdU⟩ := Metric.uniformContinuousOn_iff.mp
      (ker.isCompact_omegaSq.uniformContinuousOn_of_continuous hdUt_cont) (ε / 4) (by positivity)
    obtain ⟨η₂, hη₂, hbdV⟩ := Metric.uniformContinuousOn_iff.mp
      (ker.isCompact_omegaSq.uniformContinuousOn_of_continuous hdVt_cont) (ε / 4) (by positivity)
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1] at hdist
    have hSt_le : S t ≤ ε / 2 := csSup_le (hSset_ne t) fun _ hr ↦
      hr.elim (fun h0 ↦ by linarith) fun ⟨s, hs, ζ, hζ, heq⟩ ↦ by
        rw [heq]
        have hbd := hmvt_d t (ε / 4) (by positivity) ⟨ht.1.le, ht.2⟩ (fun u hu χ hχ ↦ by
          have hd_u : dist (u, χ) (0, χ) < min η₁ η₂ := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
            exact max_lt (hu.2.trans_lt hdist) (lt_min hη₁ hη₂)
          have h1 := hbdU (u, χ) ⟨⟨hu.1, hu.2.trans ht.2⟩, hχ⟩ (0, χ)
            ⟨⟨le_rfl, ker.hδ_pos.le⟩, hχ⟩ (hd_u.trans_le (min_le_left _ _))
          have h2 := hbdV (u, χ) ⟨⟨hu.1, hu.2.trans ht.2⟩, hχ⟩ (0, χ)
            ⟨⟨le_rfl, ker.hδ_pos.le⟩, hχ⟩ (hd_u.trans_le (min_le_right _ _))
          rw [Real.dist_eq, hdUt_0 χ hχ, sub_zero] at h1
          rw [Real.dist_eq, hdVt_0 χ hχ, sub_zero] at h2
          exact ⟨h1.le, h2.le⟩) s hs ζ hζ
        exact max_le (max_le (by linarith [hbd.1]) (by linarith [hbd.2.1]))
          (by linarith [hbd.2.2])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS_nn t ⟨ht.1.le, ht.2⟩)]; linarith
  have hineq : ∀ t ∈ Ioc 0 ker.δ,
      S t ≤ (1 / t) * ∫ u in (0 : ℝ)..t, (1 + 3 * ker.K * u ^ 2) * S u := by
    intro t ht
    let g : ℝ → ℝ := fun u ↦ (1 + 3 * ker.K * u ^ 2) * S u
    have hg_mono : MonotoneOn g (Icc 0 ker.δ) := fun a ha b hb hab ↦
      mul_le_mul (by nlinarith [ker.hK_pos, sq_le_sq' (by linarith [ha.1, hb.1]) hab])
        (hS_mono ha hb hab) (hS_nn a ha) (by positivity [ker.hK_pos])
    have hg_nn : ∀ u ∈ Icc 0 ker.δ, 0 ≤ g u := fun u hu ↦
      mul_nonneg (by positivity [ker.hK_pos]) (hS_nn u hu)
    have hg_int : ∀ a ∈ Icc 0 ker.δ, ∀ b ∈ Icc 0 ker.δ, IntervalIntegrable g volume a b :=
      fun a ha b hb ↦
        (hg_mono.mono ((convex_Icc 0 ker.δ).ordConnected.uIcc_subset ha hb)).intervalIntegrable
    have hpt : ∀ u ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
        |homIntegrandU ker dU dV u χ| ≤ (1 / 2) * g u ∧
        |homIntegrandV ker dU dV u χ| ≤ (1 / 2) * g u := fun u hu χ hχ ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hupos
      · simp only [homIntegrandU, homIntegrandV, mul_zero, div_zero, zero_add, sub_zero, abs_zero]
        exact ⟨mul_nonneg (by norm_num) (hg_nn 0 hu), mul_nonneg (by norm_num) (hg_nn 0 hu)⟩
      · have hbd := hS_ge ⟨hupos, hu.2⟩ hχ
        exact hom_integrand_pt_bound ker hu (hS_nn u hu) hbd.1 hbd.2.1 hbd.2.2
    refine csSup_le (hSset_ne t) fun _ hr ↦ hr.elim
      (fun h0 ↦ h0 ▸ mul_nonneg (one_div_nonneg.mpr ht.1.le)
        (intervalIntegral.integral_nonneg ht.1.le fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans ht.2⟩))
      fun ⟨s, hs, ζ, hζ, heq⟩ ↦ by
        rw [heq]
        have hsI : s ∈ Icc 0 ker.δ := ⟨hs.1.le, hs.2.trans ht.2⟩
        let s₁ := ker.tauOne s ζ
        have hs₁_mem : s₁ ∈ Icc 0 ker.δ := ker.tauOne_mem hsI hζ
        have hs₁_le : s₁ ≤ s := ker.tauOne_le hsI hζ
        have hIntV_ab : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s,
            IntervalIntegrable (fun u ↦ homIntegrandV ker dU dV u ζ) volume a b := fun a ha b hb ↦
          (intervalIntegrable_fst_slice ker hdVt_cont hζ
            ⟨ha.1, ha.2.trans hsI.2⟩ ⟨hb.1, hb.2.trans hsI.2⟩).congr fun u hu ↦
              hpdeV (u, ζ) ⟨(convex_Icc 0 ker.δ).ordConnected.uIcc_subset
                ⟨ha.1, ha.2.trans hsI.2⟩ ⟨hb.1, hb.2.trans hsI.2⟩ (Set.uIoc_subset_uIcc hu), hζ⟩
        have hIntU_s : IntervalIntegrable
            (fun u ↦ homIntegrandU ker dU dV u (ker.charPlus u s ζ)) volume s₁ s :=
          (intervalIntegrable_charPlus_seg ker
            (hdUt_cont.add ((ker.lam_cont.comp continuous_fst.continuousOn
              fun _ (hq : _ ∈ ker.omegaSq) ↦ hq.1).mul hdUχ_cont))
            hsI hζ ⟨le_rfl, hs₁_le⟩ ⟨hs₁_le, le_rfl⟩ hs₁_le).congr fun u hu ↦ by
              rw [Set.uIoc_of_le hs₁_le] at hu
              exact hpdeU (u, ker.charPlus u s ζ)
                ⟨⟨hs₁_mem.1.trans hu.1.le, hu.2.trans hsI.2⟩,
                  ker.charPlus_mem_Icc hsI hζ (Ioc_subset_Icc_self hu)⟩
        have hV_seg : ∀ a b, 0 ≤ a → a ≤ b → b ≤ s →
            |∫ u in a..b, homIntegrandV ker dU dV u ζ| ≤ (1 / 2) * ∫ u in a..b, g u :=
          fun a b ha hab hbs ↦
            (intervalIntegral.abs_integral_le_integral_abs hab).trans <|
              (intervalIntegral.integral_mono_on hab
                (hIntV_ab a ⟨ha, hab.trans hbs⟩ b ⟨ha.trans hab, hbs⟩).abs
                ((hg_int a ⟨ha, (hab.trans hbs).trans hsI.2⟩ b ⟨ha.trans hab, hbs.trans hsI.2⟩
                  ).const_mul (1 / 2))
                fun u hu ↦ (hpt u ⟨ha.trans hu.1, (hu.2.trans hbs).trans hsI.2⟩ ζ hζ).2).trans_eq
                (intervalIntegral.integral_const_mul _ _)
        have hU_seg : |∫ u in s₁..s, homIntegrandU ker dU dV u (ker.charPlus u s ζ)| ≤
            (1 / 2) * ∫ u in s₁..s, g u :=
          (intervalIntegral.abs_integral_le_integral_abs hs₁_le).trans <|
            (intervalIntegral.integral_mono_on hs₁_le hIntU_s.abs
              ((hg_int s₁ hs₁_mem s hsI).const_mul (1 / 2))
              fun u hu ↦ (hpt u ⟨hs₁_mem.1.trans hu.1, hu.2.trans hsI.2⟩
                (ker.charPlus u s ζ) (ker.charPlus_mem_Icc hsI hζ hu)).1).trans_eq
              (intervalIntegral.integral_const_mul _ _)
        have hg_add := intervalIntegral.integral_add_adjacent_intervals
          (hg_int 0 ⟨le_rfl, ker.hδ_pos.le⟩ s₁ hs₁_mem) (hg_int s₁ hs₁_mem s hsI)
        have hg01_nn : 0 ≤ ∫ u in (0 : ℝ)..s₁, g u :=
          intervalIntegral.integral_nonneg hs₁_mem.1 fun u hu ↦
            hg_nn u ⟨hu.1, hu.2.trans hs₁_mem.2⟩
        have hg1s_nn : 0 ≤ ∫ u in s₁..s, g u :=
          intervalIntegral.integral_nonneg hs₁_le fun u hu ↦
            hg_nn u ⟨hs₁_mem.1.trans hu.1, hu.2.trans hsI.2⟩
        have hV_bd : |dV (s, ζ)| ≤ ∫ u in (0 : ℝ)..s, g u := by
          dsimp only [dV]; rw [hdV_int_eq (s, ζ) ⟨hsI, hζ⟩]
          linarith [hV_seg 0 s le_rfl hs.1.le le_rfl]
        have hU_bd : |dU (s, ζ)| ≤ ∫ u in (0 : ℝ)..s, g u := by
          dsimp only [dU]; rw [hdU_int_eq (s, ζ) ⟨hsI, hζ⟩]; linarith
        have hD_bd : |dU (s, ζ) - dV (s, ζ)| ≤ ∫ u in (0 : ℝ)..s, g u := by
          dsimp only [dU, dV]
          rw [hdU_int_eq (s, ζ) ⟨hsI, hζ⟩, hdV_int_eq (s, ζ) ⟨hsI, hζ⟩,
            ← intervalIntegral.integral_add_adjacent_intervals
              (hIntV_ab 0 ⟨le_rfl, hs.1.le⟩ s₁ ⟨hs₁_mem.1, hs₁_le⟩)
              (hIntV_ab s₁ ⟨hs₁_mem.1, hs₁_le⟩ s ⟨hs.1.le, le_rfl⟩)]
          have ht1 := abs_sub (∫ u in s₁..s, homIntegrandU ker dU dV u (ker.charPlus u s ζ))
            ((∫ u in (0 : ℝ)..s₁, homIntegrandV ker dU dV u ζ) +
              ∫ u in s₁..s, homIntegrandV ker dU dV u ζ)
          have ht2 := abs_add_le (∫ u in (0 : ℝ)..s₁, homIntegrandV ker dU dV u ζ)
            (∫ u in s₁..s, homIntegrandV ker dU dV u ζ)
          linarith [hV_seg 0 s₁ le_rfl hs₁_mem.1 hs₁_le, hV_seg s₁ s hs₁_mem.1 hs₁_le le_rfl]
        have hmax : max (max (|dU (s, ζ)| / s) (|dV (s, ζ)| / s)) (|dU (s, ζ) - dV (s, ζ)| / s) ≤
            (1 / s) * ∫ u in (0 : ℝ)..s, g u := by
          rw [one_div_mul_eq_div]
          exact max_le (max_le (div_le_div_of_nonneg_right hU_bd hs.1.le)
            (div_le_div_of_nonneg_right hV_bd hs.1.le)) (div_le_div_of_nonneg_right hD_bd hs.1.le)
        exact hmax.trans (running_avg_mono hs.1 hs.2 (hg_mono.mono (Icc_subset_Icc_right ht.2)))
  have hS_zero := gronwall_zero_of_monotone_avg ker.hδ_pos (by positivity [ker.hK_pos])
    hS0 hS_nn hS_mono hS_tendsto hineq
  rintro ⟨τ, ζ⟩ hp
  rcases eq_or_lt_of_le hp.1.1 with rfl | hτpos
  · exact ⟨by rw [h₁.bc_U_zero ζ hp.2, h₂.bc_U_zero ζ hp.2],
      by rw [h₁.bc_V_zero ζ hp.2, h₂.bc_V_zero ζ hp.2]⟩
  · have hbd := hS_ge ⟨hτpos, hp.1.2⟩ hp.2
    rw [hS_zero τ hp.1, mul_zero] at hbd
    exact ⟨(sub_eq_zero.mp (abs_nonpos_iff.mp hbd.1)).symm,
      (sub_eq_zero.mp (abs_nonpos_iff.mp hbd.2.1)).symm⟩

/-- Full existence and unconditional uniqueness of a classical `C¹` solution `(U, V)` to the
homogenized singular linear hyperbolic system on `ker.omegaSq`, with quadratic bounds and
continuous spatial derivatives `(solU ker frcχ, solV ker frcχ)`. -/
theorem exists_unique_homogenizedC1Sol (ker : SingularHyperbolicKernel)
    (frc frcχ : SingularIntegralForcing ker)
    (hE₁ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₁ (s, η)) (frcχ.E₁ (s, χ)) (Icc 0 ker.δ) χ)
    (hE₂ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₂ (s, η)) (frcχ.E₂ (s, χ)) (Icc 0 ker.δ) χ)
    (hb : ∃ b' : ℝ → ℝ, ContinuousOn b' (Icc 0 ker.δ) ∧
      (∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt frc.b (b' s) (Icc 0 ker.δ) s) ∧
      (∀ s ∈ Icc 0 ker.δ, frcχ.b s * ker.lam s =
        integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b' s)) :
    IsHomogenizedC1Sol ker frc (solU ker frc) (solV ker frc) ∧
    (∀ U' V' : ℝ × ℝ → ℝ, IsHomogenizedC1Sol ker frc U' V' →
      ∀ p ∈ ker.omegaSq, U' p = solU ker frc p ∧ V' p = solV ker frc p) ∧
    (∀ p ∈ ker.omegaSq,
      HasDerivWithinAt (fun χ ↦ solU ker frc (p.1, χ)) (solU ker frcχ p) (Icc 0 ker.δ) p.2 ∧
      HasDerivWithinAt (fun χ ↦ solV ker frc (p.1, χ)) (solV ker frcχ p) (Icc 0 ker.δ) p.2 ∧
      |solU ker frcχ p| ≤ 3 * frcχ.M * p.1 ^ 2 ∧
      |solV ker frcχ p| ≤ 3 * frcχ.M * p.1 ^ 2) :=
  ⟨sol_isHomogenizedC1Sol ker frc frcχ hE₁ hE₂ hb,
    fun _ _ h' ↦ isHomogenizedC1Sol_unique h' (sol_isHomogenizedC1Sol ker frc frcχ hE₁ hE₂ hb),
    fun _ hp ↦ ⟨hasDerivWithinAt_solU_snd ker frc frcχ hE₁ hE₂ hb hp,
      hasDerivWithinAt_solV_snd ker frc frcχ hE₁ hE₂ hb hp,
      (sol_bound ker frcχ hp).1, (sol_bound ker frcχ hp).2.1⟩⟩

end Uniqueness

end Papers.arxiv_2306_13974
