module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Borisov, Andrey Piatnitski, Elena
   Zhizhina, "Non-local convolution type operators with potential: essential and infinite
   discrete spectrum", arXiv:2311.08906v1, https://arxiv.org/abs/2311.08906v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08906.Defs
public import Papers.arxiv_2311_08906.DiscreteSpectrumTestFun
public import Papers.arxiv_2311_08906.DiscreteSpectrumDyadic
public import Papers.arxiv_2311_08906.EssentialSpectrum

import PaperLib.Analysis.Spectral.EssentialMinimax.Minimax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Infinite Discrete Spectrum Above the Essential Threshold

Formalization of Section 4 (`\label{T2}`, `\label{th_enforces}`, probability-density
corollaries `\eqref{R1}`--`\eqref{R2}`, and the general-`ξ₀` / `limsup` Remark at
`main.tex:723-739`) of `arXiv:2311.08906`.

## Main declarations

* `Papers.«arxiv-2311.08906».theorem_th_enforces`: infinite discrete spectrum in `(μ₁, a_max +
  V_max]` under spherical-annular average conditions (`\label{th_enforces}`), proved unconditionally
  without any sign restriction on `V`.
* `Papers.«arxiv-2311.08906».theorem_T2`: pointwise version (`\label{T2}`).
* `Papers.«arxiv-2311.08906».theorem_th_enforces_limsup`: general frequency maximizer `ξ₀` and
  `Filter.limsup` condition (`main.tex:723-739`) under eventual a.e. nonnegativity of `V`
  (sharp repaired statement).
* `Papers.«arxiv-2311.08906».corollary_prob_density_R1`,
  `Papers.«arxiv-2311.08906».corollary_prob_density_R2`: probability-density corollaries under
  finite second moment `\eqref{R1}` and regular power-law decay `\eqref{R2}`.

## Source correspondence

* `main.tex` (`arXiv:2311.08906`):
  Section 4 (`\label{T2}`, `\label{th_enforces}`, `\eqref{R1}`--`\eqref{R2}`,
  `main.tex:428-739`).

## Formalization notes

* `main.tex:729-739` (Remark replacing `\eqref{T-1-2bis}` with `limsup ⟨V⟩(R) / R^{-γ} > 0`):
  requires an eventual lower-sign assumption (such as `∃ R₀, ∀ᵐ x, R₀ ≤ ‖x‖ → 0 ≤ V x`),
  since an oscillating potential positive on isolated dyadic shells and negative on neighboring
  intervals can still have `σ_disc(L) ∩ (1, 1 + V_max] = ∅` while satisfying all stated
  hypotheses (`remark_limsup_counterexample`). `theorem_th_enforces_limsup` proves the repaired
  statement; `theorem_th_enforces` and `theorem_T2` remain completely unconditional on `V`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace SchwartzMap

namespace Papers.arxiv_2311_08906

section MainTheorems

variable {d : ℕ}

private theorem discreteSpectrum_of_scale_seq (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V)
    (hmu1 : muOne a V = aMax a)
    {ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hψ_norm : ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ = 1)
    (hψ_supp : ∀ x : EuclideanSpace ℝ (Fin d), ¬ (1 / 2 < ‖x‖ ∧ ‖x‖ < 5 / 2) → ψ x = 0)
    (ξ₀ : EuclideanSpace ℝ (Fin d))
    {α γ C₅ C_pot : ℝ} (hγα : γ < α)
    (hC₅ : 0 < C₅) (hC_pot : 0 < C_pot)
    {R_seq : ℕ → ℝ} (hR_one : ∀ n : ℕ, 1 ≤ R_seq n)
    (hR_step : ∀ n : ℕ, 5 * R_seq n ≤ R_seq (n + 1))
    (hconv : ∀ n : ℕ, -(C₅ * (R_seq n) ^ (-α)) ≤
      (⟪(convolutionOp a - (aMax a : ℂ) • (1 :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))
        (scaledTestLp ψ ξ₀ (R_seq n)), scaledTestLp ψ ξ₀ (R_seq n)⟫_ℂ).re)
    (hpot : ∀ n : ℕ, C_pot * (R_seq n) ^ (-γ) ≤
      (⟪potentialOp V (scaledTestLp ψ ξ₀ (R_seq n)),
        scaledTestLp ψ ξ₀ (R_seq n)⟫_ℂ).re)
    (hdom : ∀ n : ℕ, C₅ * (R_seq n) ^ (γ - α) ≤ C_pot / 2) :
    (realDiscreteSpectrum (nonlocalOp a V) ∩
        Set.Ioc (muOne a V) (aMax a + vMax V)).Infinite ∧
      AccPt (muOne a V)
        (𝓟 (realDiscreteSpectrum (nonlocalOp a V) ∩ Set.Ioc (muOne a V) (aMax a + vMax V))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hR_pos (n : ℕ) : 0 < R_seq n := lt_of_lt_of_le zero_lt_one (hR_one n)
  have hR_mono : Monotone R_seq :=
    monotone_nat_of_le_succ fun n ↦ by linarith [hR_pos n, hR_step n]
  have hR_sep {i k : ℕ} (hik : i < k) : 5 * R_seq i ≤ R_seq k :=
    (hR_step i).trans (hR_mono hik)
  have hR_pow (n : ℕ) : (5 : ℝ) ^ n ≤ R_seq n := by
    induction n with
    | zero => simpa using hR_one 0
    | succ n ih =>
      calc (5 : ℝ) ^ (n + 1) = 5 * (5 : ℝ) ^ n := by rw [pow_succ']
        _ ≤ 5 * R_seq n := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ R_seq (n + 1) := hR_step n
  have hR_tend : Tendsto R_seq atTop atTop :=
    tendsto_atTop_mono hR_pow (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5))
  let f : ℕ → Lp ℂ 2 (volume : Measure E) := fun n ↦ scaledTestLp ψ ξ₀ (R_seq n)
  have hf_orth : Orthonormal ℂ f := by
    refine ⟨fun n ↦ scaledTestLp_norm hψ_norm ξ₀ (hR_pos n), fun {i j} hij ↦ ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact inner_scaledTestLp_eq_zero_of_le hψ_supp ξ₀ (hR_pos i) (hR_pos j) (hR_sep hlt)
    · exact inner_eq_zero_symm.mp
        (inner_scaledTestLp_eq_zero_of_le hψ_supp ξ₀ (hR_pos j) (hR_pos i) (hR_sep hgt))
  have hdiag_gap (k : ℕ) :
      (C_pot / 2) * (R_seq k) ^ (-γ) ≤ (⟪nonlocalOp a V (f k), f k⟫_ℂ).re - aMax a := by
    have hn1 : ‖f k‖ = 1 := hf_orth.1 k
    have hsplit : (⟪nonlocalOp a V (f k), f k⟫_ℂ).re - aMax a =
        (⟪(convolutionOp a - (aMax a : ℂ) • 1) (f k), f k⟫_ℂ).re +
          (⟪potentialOp V (f k), f k⟫_ℂ).re := by
      rw [nonlocalOp_apply, sub_apply, smul_apply, one_apply_eq_self, inner_add_left,
        inner_sub_left, inner_smul_left, Complex.add_re, Complex.sub_re, Complex.conj_ofReal,
        Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
      simp [hn1]
      ring
    have hpow_le : C₅ * (R_seq k) ^ (-α) ≤ (C_pot / 2) * (R_seq k) ^ (-γ) := by
      have hr : (R_seq k) ^ (-α) = (R_seq k) ^ (γ - α) * (R_seq k) ^ (-γ) := by
        rw [← Real.rpow_add (hR_pos k)]; congr 1; ring
      rw [hr, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdom k) (Real.rpow_nonneg (hR_pos k).le _)
    linarith [hconv k, hpot k]
  have hf_lt (k : ℕ) : aMax a < (⟪nonlocalOp a V (f k), f k⟫_ℂ).re := by
    have hpos : 0 < (C_pot / 2) * (R_seq k) ^ (-γ) :=
      mul_pos (half_pos hC_pot) (Real.rpow_pos_of_pos (hR_pos k) _)
    linarith [hdiag_gap k]
  have hf_off (i : ℕ) : Tendsto (fun k : ℕ ↦
      ‖⟪nonlocalOp a V (f i), f k⟫_ℂ‖ ^ 2 /
        ((⟪nonlocalOp a V (f k), f k⟫_ℂ).re - aMax a)) atTop (𝓝 0) := by
    let Ci : ℝ := (C₅ ^ 2 * (R_seq i) ^ (-α)) / (C_pot / 2)
    have htend_rhs : Tendsto (fun k : ℕ ↦ Ci * (R_seq k) ^ (-(α - γ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (R_seq k) ^ (-(α - γ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (sub_pos.mpr hγα)).comp hR_tend
      simpa using (tendsto_const_nhds (x := Ci)).mul h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (.of_forall fun k ↦ div_nonneg (sq_nonneg _) (by linarith [hf_lt k])) ?_
    filter_upwards [eventually_gt_atTop i] with k hik
    have hsep := hR_sep hik
    have hoff_eq : ⟪nonlocalOp a V (f i), f k⟫_ℂ =
        ⟪(convolutionOp a - (aMax a : ℂ) • 1) (f i), f k⟫_ℂ := by
      rw [nonlocalOp_apply, sub_apply, smul_apply, one_apply_eq_self, inner_add_left,
        inner_sub_left, inner_smul_left, Complex.conj_ofReal,
        inner_potentialOp_scaledTestLp_eq_zero_of_le hV hψ_supp ξ₀ (hR_pos i) (hR_pos k) hsep,
        hf_orth.2 hik.ne, mul_zero, add_zero, sub_zero]
    have hcs := norm_inner_convolutionOp_sub_le ha hsym (hf_orth.2 hik.ne)
    rw [← hoff_eq] at hcs
    have h_nonpos (j : ℕ) : 0 ≤ -(⟪(convolutionOp a - (aMax a : ℂ) • 1) (f j), f j⟫_ℂ).re := by
      have hqf := (quadForm_convolutionOp_bounds ha hsym (f j)).2
      rw [hf_orth.1 j, one_pow, mul_one] at hqf
      have hsub_eq : (⟪(convolutionOp a - (aMax a : ℂ) • 1) (f j), f j⟫_ℂ).re =
          (⟪convolutionOp a (f j), f j⟫_ℂ).re - aMax a := by
        rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re,
          inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
        simp [hf_orth.1 j]
      linarith
    have hCi_nn : 0 ≤ C₅ * (R_seq i) ^ (-α) :=
      mul_nonneg hC₅.le (Real.rpow_nonneg (hR_pos i).le _)
    have hCk_nn : 0 ≤ C₅ * (R_seq k) ^ (-α) :=
      mul_nonneg hC₅.le (Real.rpow_nonneg (hR_pos k).le _)
    have hprod_le : -(⟪(convolutionOp a - (aMax a : ℂ) • 1) (f i), f i⟫_ℂ).re *
          (-(⟪(convolutionOp a - (aMax a : ℂ) • 1) (f k), f k⟫_ℂ).re) ≤
        (C₅ * (R_seq i) ^ (-α)) * (C₅ * (R_seq k) ^ (-α)) :=
      mul_le_mul (by linarith [hconv i]) (by linarith [hconv k]) (h_nonpos k) hCi_nn
    have hsq_le : ‖⟪nonlocalOp a V (f i), f k⟫_ℂ‖ ^ 2 ≤
        (C₅ * (R_seq i) ^ (-α)) * (C₅ * (R_seq k) ^ (-α)) := by
      have hsq1 : ‖⟪nonlocalOp a V (f i), f k⟫_ℂ‖ ^ 2 ≤
          Real.sqrt (-(⟪(convolutionOp a - (aMax a : ℂ) • 1) (f i), f i⟫_ℂ).re *
            (-(⟪(convolutionOp a - (aMax a : ℂ) • 1) (f k), f k⟫_ℂ).re)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
      rw [Real.sq_sqrt (mul_nonneg (h_nonpos i) (h_nonpos k))] at hsq1
      exact hsq1.trans hprod_le
    have hden_pos : 0 < (C_pot / 2) * (R_seq k) ^ (-γ) :=
      mul_pos (half_pos hC_pot) (Real.rpow_pos_of_pos (hR_pos k) _)
    calc ‖⟪nonlocalOp a V (f i), f k⟫_ℂ‖ ^ 2 / ((⟪nonlocalOp a V (f k), f k⟫_ℂ).re - aMax a)
        ≤ ((C₅ * (R_seq i) ^ (-α)) * (C₅ * (R_seq k) ^ (-α))) /
            ((C_pot / 2) * (R_seq k) ^ (-γ)) :=
          div_le_div₀ (mul_nonneg hCi_nn hCk_nn) hsq_le hden_pos (hdiag_gap k)
      _ = Ci * ((R_seq k) ^ (-α) / (R_seq k) ^ (-γ)) := by dsimp [Ci]; ring
      _ = Ci * (R_seq k) ^ (-(α - γ)) := by
          rw [← Real.rpow_sub (hR_pos k)]; congr 2; ring
  exact infinite_upper_discreteSpectrum_of_orthonormal_offDiag hd ha hsym hV hV0 hmu1
    hf_orth hf_lt hf_off

/-- **Annular-average discrete spectrum theorem (`\label{th_enforces}`, `main.tex:463-490`)**:
if `0 < d`, `a ∈ L¹(ℝᵈ)` satisfies `a(-x) = conj(a(x))`, `V ∈ L^∞(ℝᵈ)` vanishes at infinity,
`μ₁ = a_max`, `⟨Re â⟩(r) ≥ a_max - c r^α` for `0 < r ≤ ϑ`, `⟨V⟩(R) ≥ C R^{-γ}` for `R ≥ q`, and
`γ < α`, then `nonlocalOp a V` has infinitely many discrete eigenvalues in `(μ₁, a_max + V_max]`
accumulating at `μ₁` (generalizing `\label{th_enforces}`: `0 < a_max`, `0 < V_max ≤ a_max`,
`a_max = Re â(0)` follow automatically, and no sign restriction on `V` is assumed). -/
theorem theorem_th_enforces {d : ℕ} (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V)
    (hmu1 : muOne a V = aMax a)
    {α ϑ c γ q C : ℝ} (hα : 0 < α) (hϑ : 0 < ϑ) (hc : 0 < c)
    (hγ : 0 < γ) (hq : 0 < q) (hC : 0 < C) (hγα : γ < α)
    (h1 : ∀ r : ℝ, 0 < r → r ≤ ϑ →
      aMax a - c * r ^ α ≤ annulusAvg (kernelFourierRe a) r)
    (h2 : ∀ R : ℝ, q ≤ R → C * R ^ (-γ) ≤ annulusAvg V R) :
    (realDiscreteSpectrum (nonlocalOp a V) ∩
        Set.Ioc (muOne a V) (aMax a + vMax V)).Infinite ∧
      AccPt (muOne a V)
        (𝓟 (realDiscreteSpectrum (nonlocalOp a V) ∩ Set.Ioc (muOne a V) (aMax a + vMax V))) := by
  let ψ := shellAvgSchwartz d
  have h1' : ∀ r : ℝ, 0 < r → r ≤ ϑ →
      aMax a - c * r ^ α ≤
        annulusAvg (fun ξ ↦ kernelFourierRe a ((0 : EuclideanSpace ℝ (Fin d)) + ξ)) r :=
    fun r hr hle ↦ by simpa using h1 r hr hle
  obtain ⟨C₅, hC₅, hconv⟩ := th_enforces_single_scale hd ha hsym 0 hα hϑ hc h1' ψ
  let C_pot : ℝ := (shellAvgHeight d) ^ 2 * volume.real (annulus d 1) * (5 / 8 : ℝ) ^ d * C
  have hC_pot : 0 < C_pot := by
    have hh := shellAvgHeight_pos d hd
    have hv := volume_real_annulus_pos hd zero_lt_one
    positivity
  let R_start : ℝ := max 1 (max ((8 / 5 : ℝ) * q) ((2 * C₅ / C_pot) ^ (α - γ)⁻¹))
  have hR_start_1 : 1 ≤ R_start := le_max_left _ _
  have hR_start_q : (8 / 5 : ℝ) * q ≤ R_start := (le_max_left _ _).trans (le_max_right _ _)
  have hR_start_gap : (2 * C₅ / C_pot) ^ (α - γ)⁻¹ ≤ R_start :=
    (le_max_right _ _).trans (le_max_right _ _)
  let R_seq : ℕ → ℝ := fun n ↦ (5 : ℝ) ^ n * R_start
  have hR_one (n : ℕ) : 1 ≤ R_seq n := by
    have hpow : (1 : ℝ) ≤ (5 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (5 : ℝ) ^ n * R_start := mul_le_mul hpow hR_start_1 zero_le_one (by positivity)
  have hR_pos (n : ℕ) : 0 < R_seq n := lt_of_lt_of_le zero_lt_one (hR_one n)
  have hR_ge_start (n : ℕ) : R_start ≤ R_seq n := by
    have hpow : (1 : ℝ) ≤ (5 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    calc R_start = 1 * R_start := (one_mul R_start).symm
      _ ≤ (5 : ℝ) ^ n * R_start :=
          mul_le_mul_of_nonneg_right hpow (le_trans zero_le_one hR_start_1)
  have hR_step (n : ℕ) : 5 * R_seq n ≤ R_seq (n + 1) := by
    dsimp [R_seq]; rw [pow_succ']; ring_nf; exact le_rfl
  have hpot (n : ℕ) : C_pot * (R_seq n) ^ (-γ) ≤
      (⟪potentialOp V (scaledTestLp ψ 0 (R_seq n)),
        scaledTestLp ψ 0 (R_seq n)⟫_ℂ).re := by
    have havg : ∀ r ∈ Set.Icc ((5 / 8 : ℝ) * R_seq n) (R_seq n),
        C * (R_seq n) ^ (-γ) ≤ annulusAvg V r := by
      intro r hr
      have hqr : q ≤ r := by
        have h1' : (8 / 5 : ℝ) * q ≤ R_seq n := hR_start_q.trans (hR_ge_start n)
        linarith [hr.1]
      have hrpos : 0 < r := lt_of_lt_of_le hq hqr
      have hrpow : (R_seq n) ^ (-γ) ≤ r ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hrpos hr.2 (by linarith)
      exact (mul_le_mul_of_nonneg_left hrpow hC.le).trans (h2 r hqr)
    have hge := re_inner_potentialOp_shellAvg_ge hd hV 0 (hR_pos n)
      (mul_nonneg hC.le (Real.rpow_nonneg (hR_pos n).le _)) havg
    refine le_trans (le_of_eq ?_) hge
    dsimp [C_pot]; ring
  have hdom (n : ℕ) : C₅ * (R_seq n) ^ (γ - α) ≤ C_pot / 2 := by
    have hαγ_pos : 0 < α - γ := sub_pos.mpr hγα
    have hle : (2 * C₅ / C_pot) ^ (α - γ)⁻¹ ≤ R_seq n := hR_start_gap.trans (hR_ge_start n)
    have hrpow : ((2 * C₅ / C_pot) ^ (α - γ)⁻¹) ^ (α - γ) ≤ (R_seq n) ^ (α - γ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hle hαγ_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hαγ_pos.ne', Real.rpow_one] at hrpow
    have hinv : (R_seq n) ^ (γ - α) = ((R_seq n) ^ (α - γ))⁻¹ := by
      rw [← Real.rpow_neg (hR_pos n).le]; congr 1; ring
    have hinv_le : ((R_seq n) ^ (α - γ))⁻¹ ≤ C_pot / (2 * C₅) := by
      have := inv_anti₀ (by positivity) hrpow
      simpa [inv_div] using this
    rw [hinv]
    calc C₅ * ((R_seq n) ^ (α - γ))⁻¹ ≤ C₅ * (C_pot / (2 * C₅)) :=
          mul_le_mul_of_nonneg_left hinv_le hC₅.le
      _ = C_pot / 2 := by field_simp
  exact discreteSpectrum_of_scale_seq hd ha hsym hV hV0 hmu1 (shellAvgSchwartz_norm d hd)
    (fun _ ↦ shellAvgSchwartz_eq_zero_of_notMem d) 0 hγα hC₅ hC_pot hR_one hR_step
    (fun n ↦ hconv (R_seq n) (hR_one n)) hpot hdom

private theorem le_annulusAvg_of_forall_le (hd : 0 < d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {r K : ℝ} (hr : 0 < r) (hf : IntegrableOn f (annulus d r) volume)
    (hle : ∀ x ∈ annulus d r, K ≤ f x) :
    K ≤ annulusAvg f r := by
  have hvpos : 0 < volume.real (annulus d r) := volume_real_annulus_pos hd hr
  rw [annulusAvg_def, ← div_eq_inv_mul, le_div_iff₀ hvpos, mul_comm]
  calc volume.real (annulus d r) * K
      = ∫ _ in annulus d r, K := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in annulus d r, f x :=
        setIntegral_mono_on (integrableOn_const (volume_annulus_lt_top d r).ne) hf
          (measurableSet_annulus d r) hle

/-- **Pointwise discrete spectrum theorem (`\label{T2}`, `main.tex:428-448`)**:
if `0 < d`, `a ∈ L¹(ℝᵈ)` satisfies `a(-x) = conj(a(x))`, `V ∈ L^∞(ℝᵈ)` vanishes at infinity,
`μ₁ = a_max`, `Re â(ξ) ≥ a_max - c ‖ξ‖^α` for `‖ξ‖ ≤ ϑ`, `V(x) ≥ C ‖x‖^{-γ}` for `‖x‖ ≥ q`, and
`γ < α`, then `nonlocalOp a V` has infinitely many discrete eigenvalues in `(μ₁, a_max + V_max]`
accumulating at `μ₁` (generalizing `\label{T2}` by omitting automatic positivity and `Re â(0)`
hypotheses). -/
theorem theorem_T2 {d : ℕ} (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V)
    (hmu1 : muOne a V = aMax a)
    {α ϑ c γ q C : ℝ} (hα : 0 < α) (hϑ : 0 < ϑ) (hc : 0 < c)
    (hγ : 0 < γ) (hq : 0 < q) (hC : 0 < C) (hγα : γ < α)
    (h1 : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ ϑ → aMax a - c * ‖ξ‖ ^ α ≤ kernelFourierRe a ξ)
    (h2 : ∀ x : EuclideanSpace ℝ (Fin d), q ≤ ‖x‖ → C * ‖x‖ ^ (-γ) ≤ V x) :
    (realDiscreteSpectrum (nonlocalOp a V) ∩
        Set.Ioc (muOne a V) (aMax a + vMax V)).Infinite ∧
      AccPt (muOne a V)
        (𝓟 (realDiscreteSpectrum (nonlocalOp a V) ∩ Set.Ioc (muOne a V) (aMax a + vMax V))) := by
  have h1_avg : ∀ r : ℝ, 0 < r → r ≤ ϑ / 2 →
      aMax a - (c * (2 : ℝ) ^ α) * r ^ α ≤ annulusAvg (kernelFourierRe a) r := by
    intro r hr hle
    refine le_annulusAvg_of_forall_le hd hr
      ((continuous_kernelFourierRe ha).continuousOn.integrableOn_compact
        (isCompact_annulus d r)) fun ξ hξ ↦ ?_
    rw [mem_annulus_iff] at hξ
    have hξ_ϑ : ‖ξ‖ ≤ ϑ := hξ.2.trans (by linarith)
    have hrpow : ‖ξ‖ ^ α ≤ (2 * r) ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) hξ.2 hα.le
    rw [Real.mul_rpow (by norm_num) hr.le] at hrpow
    have hpt := h1 ξ hξ_ϑ
    nlinarith [hc.le, hrpow]
  have h2_avg : ∀ R : ℝ, q ≤ R → (C * (2 : ℝ) ^ (-γ)) * R ^ (-γ) ≤ annulusAvg V R := by
    intro R hqR
    have hR : 0 < R := lt_of_lt_of_le hq hqR
    have hV_int : IntegrableOn V (annulus d R) volume := by
      refine IntegrableOn.mono_set ?_
        (annulus_eq_closedBall_sdiff_ball.subset.trans Set.sdiff_subset)
      have ⟨M, hM⟩ : ∃ M : ℝ, ∀ᵐ x : EuclideanSpace ℝ (Fin d), ‖V x‖ ≤ M := by
        refine ⟨‖potentialSymbol V‖, ?_⟩
        filter_upwards [potentialSymbol_ae hV, Lp.ae_norm_le_norm_top (potentialSymbol V)] with
          x hpx hnx
        have : (potentialSymbol V : EuclideanSpace ℝ (Fin d) → ℂ) x = (V x : ℂ) := hpx
        simpa [this, Complex.norm_real] using hnx
      exact (integrableOn_const
        (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 2 * R)).ne).mono'
        hV.aestronglyMeasurable.restrict (ae_restrict_of_ae hM)
    refine le_annulusAvg_of_forall_le hd hR hV_int fun x hx ↦ ?_
    rw [mem_annulus_iff] at hx
    have hqx : q ≤ ‖x‖ := hqR.trans hx.1
    have hrpow : (2 * R) ^ (-γ) ≤ ‖x‖ ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hR hx.1) hx.2 (by linarith)
    rw [Real.mul_rpow (by norm_num) hR.le] at hrpow
    have hpt := h2 x hqx
    nlinarith [hC.le, hrpow]
  exact theorem_th_enforces hd ha hsym hV hV0 hmu1
    hα (half_pos hϑ) (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) α))
    hγ hq (mul_pos hC (Real.rpow_pos_of_pos (by norm_num) (-γ))) hγα h1_avg h2_avg

private theorem exists_limsup_scale_seq {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {γ θ R_start : ℝ} (hR1 : 1 ≤ R_start)
    (hfreq : ∃ᶠ R : ℝ in atTop,
      ((θ : ℝ) : EReal) < ((annulusAvg V R / R ^ (-γ) : ℝ) : EReal)) :
    ∃ R_seq : ℕ → ℝ, (∀ n : ℕ, R_start ≤ R_seq n) ∧
      (∀ n : ℕ, 5 * R_seq n ≤ R_seq (n + 1)) ∧
      (∀ n : ℕ, θ * (R_seq n) ^ (-γ) ≤ annulusAvg V (R_seq n)) := by
  have hex_ge (B : ℝ) (hB1 : 1 ≤ B) :
      ∃ R : ℝ, B ≤ R ∧ θ * R ^ (-γ) ≤ annulusAvg V R := by
    obtain ⟨R, hBR, hR_lt⟩ := Filter.frequently_atTop.mp hfreq B
    have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hBR
    have hr_lt : θ < annulusAvg V R / R ^ (-γ) := EReal.coe_lt_coe_iff.mp hR_lt
    have hrpow_pos : 0 < R ^ (-γ) := Real.rpow_pos_of_pos hR_pos _
    exact ⟨R, hBR, (lt_div_iff₀ hrpow_pos).mp hr_lt |>.le⟩
  classical
  let nxt : ℝ → ℝ := fun R ↦
    if h : 1 ≤ 5 * R then (hex_ge (5 * R) h).choose else R_start
  let R_seq : ℕ → ℝ := Nat.rec (hex_ge R_start hR1).choose (fun _ prev ↦ nxt prev)
  have hbase : R_start ≤ R_seq 0 ∧ θ * (R_seq 0) ^ (-γ) ≤ annulusAvg V (R_seq 0) :=
    (hex_ge R_start hR1).choose_spec
  have hinv (n : ℕ) : R_start ≤ R_seq n ∧ θ * (R_seq n) ^ (-γ) ≤ annulusAvg V (R_seq n) := by
    induction n with
    | zero => exact hbase
    | succ n ih =>
      have hB : 1 ≤ 5 * R_seq n := by linarith [hR1.trans ih.1]
      have hspec := (hex_ge (5 * R_seq n) hB).choose_spec
      have heq : R_seq (n + 1) = (hex_ge (5 * R_seq n) hB).choose := by
        change nxt (R_seq n) = _
        simp [nxt, hB]
      rw [heq]
      exact ⟨by linarith [hR1.trans ih.1, hspec.1], hspec.2⟩
  refine ⟨R_seq, fun n ↦ (hinv n).1, fun n ↦ ?_, fun n ↦ (hinv n).2⟩
  have hB : 1 ≤ 5 * R_seq n := by linarith [hR1.trans (hinv n).1]
  have hspec := (hex_ge (5 * R_seq n) hB).choose_spec
  have heq : R_seq (n + 1) = (hex_ge (5 * R_seq n) hB).choose := by
    change nxt (R_seq n) = _
    simp [nxt, hB]
  rw [heq]
  exact hspec.1

/-- **General-frequency `limsup` discrete spectrum theorem (`main.tex:723-739`, sharp repair)**:
for an arbitrary frequency point `ξ₀`, local annular decay
`⟨ξ ↦ Re â(ξ₀ + ξ)⟩(r) ≥ a_max - c r^α` for `0 < r ≤ ϑ`, `0 < limsup_{R→∞} ⟨V⟩(R) / R^{-γ}`
with `γ < α`, and eventual a.e. nonnegativity `∃ R₀, ∀ᵐ x, R₀ ≤ ‖x‖ → 0 ≤ V x` (the sharp
repair required by `remark_limsup_counterexample`), `nonlocalOp a V` has infinitely many
discrete eigenvalues in `(μ₁, a_max + V_max]` accumulating at `μ₁` (automatic conditions
`0 < a_max`, `0 < V_max ≤ a_max`, `a_max = Re â(ξ₀)`, and `0 < γ` are omitted). -/
theorem theorem_th_enforces_limsup {d : ℕ} (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V)
    (hmu1 : muOne a V = aMax a)
    (ξ₀ : EuclideanSpace ℝ (Fin d))
    {α ϑ c γ : ℝ} (hα : 0 < α) (hϑ : 0 < ϑ) (hc : 0 < c)
    (hγα : γ < α)
    (h1 : ∀ r : ℝ, 0 < r → r ≤ ϑ →
      aMax a - c * r ^ α ≤ annulusAvg (fun ξ ↦ kernelFourierRe a (ξ₀ + ξ)) r)
    (hlim : (0 : EReal) <
      Filter.limsup (fun R : ℝ ↦ ((annulusAvg V R / R ^ (-γ) : ℝ) : EReal)) atTop)
    (hV_nonneg : ∃ R₀ : ℝ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      R₀ ≤ ‖x‖ → 0 ≤ V x) :
    (realDiscreteSpectrum (nonlocalOp a V) ∩
        Set.Ioc (muOne a V) (aMax a + vMax V)).Infinite ∧
      AccPt (muOne a V)
        (𝓟 (realDiscreteSpectrum (nonlocalOp a V) ∩ Set.Ioc (muOne a V) (aMax a + vMax V))) := by
  let ψ := annulusSchwartz d
  obtain ⟨C₅, hC₅, hconv⟩ := th_enforces_single_scale hd ha hsym ξ₀ hα hϑ hc h1 ψ
  obtain ⟨R₀, hR₀_nonneg⟩ := hV_nonneg
  let L : EReal := Filter.limsup (fun R : ℝ ↦ ((annulusAvg V R / R ^ (-γ) : ℝ) : EReal)) atTop
  let θ : ℝ := if L = ⊤ then 1 else L.toReal / 2
  have hθ_pos : 0 < θ := by
    by_cases htop : L = ⊤
    · simp [θ, htop]
    · have htoReal : 0 < L.toReal := EReal.toReal_pos hlim htop
      simp only [θ, htop, ↓reduceIte]; linarith
  have hθ_lt : ((θ : ℝ) : EReal) < L := by
    by_cases htop : L = ⊤
    · simp only [θ, htop, ↓reduceIte]; exact EReal.coe_lt_top 1
    · have hne_bot : L ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hlim)
      have htoReal : 0 < L.toReal := EReal.toReal_pos hlim htop
      have heq : ((L.toReal : ℝ) : EReal) = L := EReal.coe_toReal htop hne_bot
      simp only [θ, htop, ↓reduceIte]
      calc ((L.toReal / 2 : ℝ) : EReal) < ((L.toReal : ℝ) : EReal) :=
            EReal.coe_lt_coe_iff.mpr (by linarith)
        _ = L := heq
  have hfreq : ∃ᶠ R : ℝ in atTop,
      ((θ : ℝ) : EReal) < ((annulusAvg V R / R ^ (-γ) : ℝ) : EReal) :=
    Filter.frequently_lt_of_lt_limsup
      (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le) hθ_lt
  let C_pot : ℝ := (annulusSchwartzHeight d) ^ 2 * volume.real (annulus d 1) * θ
  have hC_pot : 0 < C_pot := by
    have hh := annulusSchwartzHeight_pos d hd
    have hv := volume_real_annulus_pos hd zero_lt_one
    positivity
  let R_start : ℝ := max 1 (max (2 * max R₀ 0) ((2 * C₅ / C_pot) ^ (α - γ)⁻¹))
  have hR_start_1 : 1 ≤ R_start := le_max_left _ _
  have hR_start_R₀ : 2 * max R₀ 0 ≤ R_start := (le_max_left _ _).trans (le_max_right _ _)
  have hR_start_gap : (2 * C₅ / C_pot) ^ (α - γ)⁻¹ ≤ R_start :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨R_seq, hR_start, hR_step, hR_avg⟩ :=
    exists_limsup_scale_seq hR_start_1 hfreq
  have hR_one (n : ℕ) : 1 ≤ R_seq n := hR_start_1.trans (hR_start n)
  have hR_pos (n : ℕ) : 0 < R_seq n := lt_of_lt_of_le zero_lt_one (hR_one n)
  have hpot (n : ℕ) : C_pot * (R_seq n) ^ (-γ) ≤
      (⟪potentialOp V (scaledTestLp ψ ξ₀ (R_seq n)),
        scaledTestLp ψ ξ₀ (R_seq n)⟫_ℂ).re := by
    have hV_ann : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        (1 / 2 : ℝ) * R_seq n ≤ ‖x‖ → 0 ≤ V x := by
      filter_upwards [hR₀_nonneg] with x hx hRx
      have h1' : R₀ ≤ (1 / 2 : ℝ) * R_seq n := by
        have h2' : 2 * max R₀ 0 ≤ R_seq n := hR_start_R₀.trans (hR_start n)
        linarith [le_max_left R₀ 0]
      exact hx (h1'.trans hRx)
    have hge := re_inner_potentialOp_annulusSchwartz hd hV ξ₀ (hR_pos n) hV_ann
    have hmul : C_pot * (R_seq n) ^ (-γ) ≤
        (annulusSchwartzHeight d) ^ 2 * volume.real (annulus d 1) *
          annulusAvg V (R_seq n) := by
      have hc0 : 0 ≤ (annulusSchwartzHeight d) ^ 2 * volume.real (annulus d 1) :=
        mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
      calc C_pot * (R_seq n) ^ (-γ)
          = (annulusSchwartzHeight d) ^ 2 * volume.real (annulus d 1) *
              (θ * (R_seq n) ^ (-γ)) := by dsimp [C_pot]; ring
        _ ≤ (annulusSchwartzHeight d) ^ 2 * volume.real (annulus d 1) *
              annulusAvg V (R_seq n) := mul_le_mul_of_nonneg_left (hR_avg n) hc0
    exact hmul.trans hge
  have hdom (n : ℕ) : C₅ * (R_seq n) ^ (γ - α) ≤ C_pot / 2 := by
    have hαγ_pos : 0 < α - γ := sub_pos.mpr hγα
    have hle : (2 * C₅ / C_pot) ^ (α - γ)⁻¹ ≤ R_seq n := hR_start_gap.trans (hR_start n)
    have hrpow : ((2 * C₅ / C_pot) ^ (α - γ)⁻¹) ^ (α - γ) ≤ (R_seq n) ^ (α - γ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hle hαγ_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hαγ_pos.ne', Real.rpow_one] at hrpow
    have hinv : (R_seq n) ^ (γ - α) = ((R_seq n) ^ (α - γ))⁻¹ := by
      rw [← Real.rpow_neg (hR_pos n).le]; congr 1; ring
    have hinv_le : ((R_seq n) ^ (α - γ))⁻¹ ≤ C_pot / (2 * C₅) := by
      have := inv_anti₀ (by positivity) hrpow
      simpa [inv_div] using this
    rw [hinv]
    calc C₅ * ((R_seq n) ^ (α - γ))⁻¹ ≤ C₅ * (C_pot / (2 * C₅)) :=
          mul_le_mul_of_nonneg_left hinv_le hC₅.le
      _ = C_pot / 2 := by field_simp
  exact discreteSpectrum_of_scale_seq hd ha hsym hV hV0 hmu1 (annulusSchwartz_norm d hd)
    (fun _ ↦ annulusSchwartz_eq_zero_of_notMem d) ξ₀ hγα hC₅ hC_pot hR_one hR_step
    (fun n ↦ hconv (R_seq n) (hR_one n)) hpot hdom

end MainTheorems

section ProbabilityCorollaries

variable {d : ℕ}

private theorem kernelFourierRe_ofReal_eq_integral_cos
    {a_real : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha_int : Integrable a_real (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    kernelFourierRe (fun z ↦ (a_real z : ℂ)) ξ =
      ∫ z : EuclideanSpace ℝ (Fin d), a_real z * Real.cos ⟪z, ξ⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hint_c : Integrable (fun z : E ↦
      Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * (a_real z : ℂ)) volume := by
    refine ha_int.norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have hc : Continuous (fun z : E ↦ Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg).mul
            continuous_const)
      exact hc.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable ha_int.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp, mul_comm (-(⟪z, ξ⟫_ℝ : ℂ)) Complex.I,
        show (Complex.I * (-(⟪z, ξ⟫_ℝ : ℂ))).re = 0 by simp, Real.exp_zero, one_mul,
        Complex.norm_real]
  rw [kernelFourierRe_def, kernelFourier_def]
  change Complex.reCLM (∫ z : E, _) = _
  rw [← Complex.reCLM.integral_comp_comm hint_c]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, show -(⟪z, ξ⟫_ℝ : ℂ) * Complex.I = ((-⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Real.cos_neg, mul_comm]

private theorem one_sub_kernelFourierRe_eq
    {a_real : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha_int : Integrable a_real (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ha_prob : ∫ z : EuclideanSpace ℝ (Fin d), a_real z = 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    1 - kernelFourierRe (fun z ↦ (a_real z : ℂ)) ξ =
      ∫ z : EuclideanSpace ℝ (Fin d), a_real z * (1 - Real.cos ⟪z, ξ⟫_ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hint_cos : Integrable (fun z : E ↦ a_real z * Real.cos ⟪z, ξ⟫_ℝ) volume := by
    refine ha_int.norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact ha_int.aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  rw [kernelFourierRe_ofReal_eq_integral_cos ha_int ξ]
  conv_lhs => rw [← ha_prob, ← integral_sub ha_int hint_cos]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  ring

private theorem prob_density_setup
    {a_real : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha_int : Integrable a_real (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ha_nonneg : ∀ z, 0 ≤ a_real z)
    (ha_prob : ∫ z : EuclideanSpace ℝ (Fin d), a_real z = 1)
    (ha_even : ∀ z, a_real (-z) = a_real z)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_le : vMax V ≤ 1) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (a_real z : ℂ)) volume ∧
      (∀ x, ((a_real (-x) : ℂ)) = starRingEnd ℂ (a_real x : ℂ)) ∧
      aMax (fun z ↦ (a_real z : ℂ)) = 1 ∧
      aMax (fun z ↦ (a_real z : ℂ)) = kernelFourierRe (fun z ↦ (a_real z : ℂ)) 0 ∧
      muOne (fun z ↦ (a_real z : ℂ)) V = aMax (fun z ↦ (a_real z : ℂ)) := by
  let a : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ (a_real z : ℂ)
  have ha : Integrable a volume := ha_int.ofReal
  have hsym : ∀ x, a (-x) = starRingEnd ℂ (a x) := fun x ↦ by
    dsimp [a]; rw [ha_even x]; simp
  have ha0 : kernelFourierRe a 0 = 1 := by
    rw [kernelFourierRe_ofReal_eq_integral_cos ha_int 0]
    simpa using ha_prob
  have hamax_le : aMax a ≤ 1 := by
    rw [aMax_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ξ, rfl⟩
    rw [kernelFourierRe_def]
    have hnorm := (Complex.abs_re_le_norm (kernelFourier a ξ)).trans (norm_kernelFourier_le a ξ)
    have hint1 : ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖ = 1 := by
      calc ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖
          = ∫ z : EuclideanSpace ℝ (Fin d), a_real z := by
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp [a]; rw [Complex.norm_real, Real.norm_of_nonneg (ha_nonneg z)]
        _ = 1 := ha_prob
    linarith [(abs_le.mp hnorm).2]
  have hamax_ge : 1 ≤ aMax a := ha0 ▸ kernelFourierRe_le_aMax a 0
  have hamax : aMax a = 1 := le_antisymm hamax_le hamax_ge
  have hmu1 : muOne a V = aMax a := by
    rw [muOne_def, hamax, max_eq_left hV_le]
  exact ⟨ha, hsym, hamax, ha0.symm ▸ hamax, hmu1⟩

private theorem pot_lower_of_liminf_cocompact
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}
    (hlim : (0 : EReal) < Filter.liminf
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((V x / ‖x‖ ^ (-γ) : ℝ) : EReal)) (cocompact _)) :
    ∃ q : ℝ, 0 < q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : EuclideanSpace ℝ (Fin d), q ≤ ‖x‖ → C * ‖x‖ ^ (-γ) ≤ V x := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : EReal := Filter.liminf (fun x : E ↦ ((V x / ‖x‖ ^ (-γ) : ℝ) : EReal)) (cocompact E)
  let C : ℝ := if L = ⊤ then 1 else L.toReal / 2
  have hC_pos : 0 < C := by
    by_cases htop : L = ⊤
    · simp [C, htop]
    · have htoReal : 0 < L.toReal := EReal.toReal_pos hlim htop
      simp only [C, htop, ↓reduceIte]; linarith
  have hC_lt : ((C : ℝ) : EReal) < L := by
    by_cases htop : L = ⊤
    · simp only [C, htop, ↓reduceIte]; exact EReal.coe_lt_top 1
    · have hne_bot : L ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hlim)
      have htoReal : 0 < L.toReal := EReal.toReal_pos hlim htop
      have heq : ((L.toReal : ℝ) : EReal) = L := EReal.coe_toReal htop hne_bot
      simp only [C, htop, ↓reduceIte]
      calc ((L.toReal / 2 : ℝ) : EReal) < ((L.toReal : ℝ) : EReal) :=
            EReal.coe_lt_coe_iff.mpr (by linarith)
        _ = L := heq
  have hev := Filter.eventually_lt_of_lt_liminf hC_lt
    (Filter.isBoundedUnder_of ⟨⊥, fun _ ↦ bot_le⟩)
  obtain ⟨r, hr⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0 : E)).mp hev
  let q : ℝ := max r 1 + 1
  have hq_pos : 0 < q := by dsimp [q]; linarith [le_max_right r 1]
  refine ⟨q, hq_pos, C, hC_pos, fun x hx ↦ ?_⟩
  have hrx : x ∈ (Metric.closedBall (0 : E) r)ᶜ := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    have : r < q := by dsimp [q]; linarith [le_max_left r 1]
    exact lt_of_lt_of_le this hx
  have hlt : C < V x / ‖x‖ ^ (-γ) := EReal.coe_lt_coe_iff.mp (hr hrx)
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hq_pos hx
  exact ((lt_div_iff₀ (Real.rpow_pos_of_pos hx_pos _)).mp hlt).le

/-- **Probability-density finite-second-moment corollary (`\eqref{R1}`, `main.tex:688-717`)**:
if `a_real ≥ 0` is an even probability density with `∫ ‖z‖² a_real(z) dz < ∞`, `V ∈ L^∞` vanishes
at infinity with `V_max ≤ 1`, and `0 < liminf_{‖x‖ → ∞} V(x) / ‖x‖^{-γ}` for some `0 < γ < 2`,
then `nonlocalOp (fun z ↦ (a_real z : ℂ)) V` has infinitely many discrete eigenvalues in
`(1, 1 + V_max]` accumulating at `1` (`0 < V_max` follows automatically from `hlim`). -/
theorem corollary_prob_density_R1 {d : ℕ} (hd : 0 < d)
    {a_real : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha_int : Integrable a_real (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ha_nonneg : ∀ z, 0 ≤ a_real z)
    (ha_prob : ∫ z : EuclideanSpace ℝ (Fin d), a_real z = 1)
    (ha_even : ∀ z, a_real (-z) = a_real z)
    (ha_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 * a_real z) volume)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V)
    (hV_le : vMax V ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hlim : (0 : EReal) < Filter.liminf
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((V x / ‖x‖ ^ (-γ) : ℝ) : EReal)) (cocompact _)) :
    (realDiscreteSpectrum (nonlocalOp (fun z ↦ (a_real z : ℂ)) V) ∩
        Set.Ioc 1 (1 + vMax V)).Infinite ∧
      AccPt 1
        (𝓟 (realDiscreteSpectrum (nonlocalOp (fun z ↦ (a_real z : ℂ)) V) ∩
          Set.Ioc 1 (1 + vMax V))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : E → ℂ := fun z ↦ (a_real z : ℂ)
  obtain ⟨ha, hsym, hamax, _, hmu1⟩ :=
    prob_density_setup ha_int ha_nonneg ha_prob ha_even hV_le
  obtain ⟨q, hq, C, hC, h2⟩ := pot_lower_of_liminf_cocompact hlim
  let m : ℝ := ∫ z : E, ‖z‖ ^ 2 * a_real z
  have hm_nonneg : 0 ≤ m :=
    integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (ha_nonneg z)
  let c : ℝ := (1 / 2 : ℝ) * m + 1
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have h1 : ∀ ξ : E, ‖ξ‖ ≤ 1 → aMax a - c * ‖ξ‖ ^ (2 : ℝ) ≤ kernelFourierRe a ξ := by
    intro ξ _
    have hdiff : 1 - kernelFourierRe a ξ ≤ (1 / 2 : ℝ) * m * ‖ξ‖ ^ 2 := by
      rw [one_sub_kernelFourierRe_eq ha_int ha_prob ξ]
      have hpt (z : E) : a_real z * (1 - Real.cos ⟪z, ξ⟫_ℝ) ≤
          ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) * (‖z‖ ^ 2 * a_real z) := by
        have hcos : 1 - Real.cos ⟪z, ξ⟫_ℝ = 2 * Real.sin (⟪z, ξ⟫_ℝ / 2) ^ 2 := by
          have h2 : ⟪z, ξ⟫_ℝ = 2 * (⟪z, ξ⟫_ℝ / 2) := by ring
          conv_lhs => rw [h2, Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq (⟪z, ξ⟫_ℝ / 2)]
        have hsin : Real.sin (⟪z, ξ⟫_ℝ / 2) ^ 2 ≤ (⟪z, ξ⟫_ℝ / 2) ^ 2 := Real.sin_sq_le_sq
        have hcs : ⟪z, ξ⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖ξ‖ ^ 2 := by
          rw [← sq_abs ⟪z, ξ⟫_ℝ, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z ξ) 2
        have hle : 1 - Real.cos ⟪z, ξ⟫_ℝ ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 := by
          rw [hcos]
          calc 2 * Real.sin (⟪z, ξ⟫_ℝ / 2) ^ 2
              ≤ 2 * (⟪z, ξ⟫_ℝ / 2) ^ 2 := by linarith
            _ = (1 / 2 : ℝ) * ⟪z, ξ⟫_ℝ ^ 2 := by ring
            _ ≤ (1 / 2 : ℝ) * (‖z‖ ^ 2 * ‖ξ‖ ^ 2) := by linarith
            _ = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 := by ring
        calc a_real z * (1 - Real.cos ⟪z, ξ⟫_ℝ)
            ≤ a_real z * ((1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hle (ha_nonneg z)
          _ = ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) * (‖z‖ ^ 2 * a_real z) := by ring
      have hint_lhs : Integrable (fun z : E ↦ a_real z * (1 - Real.cos ⟪z, ξ⟫_ℝ)) volume := by
        refine ha_int.norm.const_mul 2 |>.mono' ?_ (ae_of_all _ fun z ↦ ?_)
        · exact ha_int.aestronglyMeasurable.mul
            (continuous_const.sub (Real.continuous_cos.comp
              (continuous_id.inner continuous_const))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nonneg z),
            abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)), Real.norm_of_nonneg (ha_nonneg z)]
          nlinarith [ha_nonneg z, Real.neg_one_le_cos ⟪z, ξ⟫_ℝ]
      calc ∫ z : E, a_real z * (1 - Real.cos ⟪z, ξ⟫_ℝ)
          ≤ ∫ z : E, ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) * (‖z‖ ^ 2 * a_real z) :=
            integral_mono hint_lhs (ha_sq.const_mul _) hpt
        _ = (1 / 2 : ℝ) * m * ‖ξ‖ ^ 2 := by
            rw [integral_const_mul]; dsimp [m]; ring
    rw [hamax]
    have hsq : ‖ξ‖ ^ (2 : ℝ) = ‖ξ‖ ^ 2 := Real.rpow_two ‖ξ‖
    rw [hsq]
    have hcm : (1 / 2 : ℝ) * m * ‖ξ‖ ^ 2 ≤ c * ‖ξ‖ ^ 2 := by
      dsimp [c]; nlinarith [sq_nonneg ‖ξ‖]
    linarith
  have hT2 := theorem_T2 hd ha hsym hV hV0 hmu1
    (by norm_num : (0 : ℝ) < 2) zero_lt_one hc_pos hγ hq hC hγ2 h1 h2
  rw [hmu1, hamax] at hT2
  exact hT2

private theorem setIntegral_le_sum_of_subset_iUnion' {E : Type*}
    [MeasurableSpace E] {μ : Measure E} {g : E → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g μ) {s : Set E} (hs : MeasurableSet s) {A : ℕ → Set E}
    (hA : ∀ j, MeasurableSet (A j)) (N : ℕ) (hsub : s ⊆ ⋃ j ∈ Finset.range N, A j) :
    ∫ x in s, g x ∂μ ≤ ∑ j ∈ Finset.range N, ∫ x in A j, g x ∂μ := by
  have hind : ∀ x : E, s.indicator g x ≤ ∑ j ∈ Finset.range N, (A j).indicator g x := by
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      obtain ⟨j, hj_ran, hj_mem⟩ := Set.mem_iUnion₂.mp (hsub hx)
      exact (Set.indicator_of_mem hj_mem g).symm.trans_le
        (Finset.single_le_sum (fun i _ ↦ Set.indicator_nonneg (fun y _ ↦ hg_nonneg y) x) hj_ran)
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun y _ ↦ hg_nonneg y) x
  have hint_sum : Integrable (fun x : E ↦ ∑ j ∈ Finset.range N, (A j).indicator g x) μ :=
    integrable_finsetSum _ fun j _ ↦ hg_int.indicator (hA j)
  have hmono := integral_mono (hg_int.indicator hs) hint_sum hind
  rw [integral_indicator hs, integral_finsetSum _ fun j _ ↦ hg_int.indicator (hA j)] at hmono
  refine hmono.trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ integral_indicator (hA j)

private theorem geom_sum_rpow_le' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, q ^ m ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq hq1.ne]
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  have hnn : 0 ≤ q ^ N := pow_nonneg hq0.le N
  calc (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
    _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith) hsub.le
    _ = (1 - q)⁻¹ := one_div (1 - q)

private theorem closedBall_sdiff_closedBall_subset_dyadic_in {d : ℕ} {r : ℝ} (N : ℕ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r * (1 / 2 : ℝ) ^ N) ⊆
      ⋃ j ∈ Finset.range N, annulus d (r * (1 / 2 : ℝ) ^ (j + 1)) := by
  intro z hz
  simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [pow_zero, mul_one] at hz
    exact absurd hz.1 (not_le_of_gt hz.2)
  · have hex : ∃ j : ℕ, j < N ∧ r * (1 / 2 : ℝ) ^ (j + 1) ≤ ‖z‖ := by
      refine ⟨N - 1, Nat.sub_lt hN_pos one_pos, ?_⟩
      rw [show N - 1 + 1 = N by omega]
      exact hz.2.le
    classical
    let j : ℕ := Nat.find hex
    have hj_spec : j < N ∧ r * (1 / 2 : ℝ) ^ (j + 1) ≤ ‖z‖ := Nat.find_spec hex
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_spec.1, (mem_annulus_iff _ _ _).mpr ?_⟩
    refine ⟨hj_spec.2, ?_⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
    · rw [hj0, zero_add, pow_one]; linarith [hz.1]
    · have hm := Nat.find_min hex (Nat.sub_lt hj_pos one_pos)
      push Not at hm
      have hlt : ‖z‖ < r * (1 / 2 : ℝ) ^ ((j - 1) + 1) := hm (by omega)
      rw [Nat.sub_add_cancel hj_pos] at hlt
      have htwo : 2 * (r * (1 / 2 : ℝ) ^ (j + 1)) = r * (1 / 2 : ℝ) ^ j := by
        rw [pow_succ]; ring
      linarith

private theorem closedBall_sdiff_closedBall_subset_dyadic_out {d : ℕ} {r : ℝ} (N : ℕ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r * (2 : ℝ) ^ N) \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      ⋃ k ∈ Finset.range N, annulus d (r * (2 : ℝ) ^ k) := by
  intro z hz
  simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [pow_zero, mul_one] at hz
    exact absurd hz.1 (not_le_of_gt hz.2)
  · have hex : ∃ k : ℕ, k < N ∧ ‖z‖ ≤ r * (2 : ℝ) ^ (k + 1) := by
      refine ⟨N - 1, Nat.sub_lt hN_pos one_pos, ?_⟩
      rw [show N - 1 + 1 = N by omega]
      exact hz.1
    classical
    let k : ℕ := Nat.find hex
    have hk_spec : k < N ∧ ‖z‖ ≤ r * (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_spec.1, (mem_annulus_iff _ _ _).mpr ?_⟩
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rw [hk0, pow_zero, mul_one]; exact hz.2.le
      · have hm := Nat.find_min hex (Nat.sub_lt hk_pos one_pos)
        push Not at hm
        have hlt : r * (2 : ℝ) ^ ((k - 1) + 1) < ‖z‖ := hm (by omega)
        rw [Nat.sub_add_cancel hk_pos] at hlt
        exact hlt.le
    · calc ‖z‖ ≤ r * (2 : ℝ) ^ (k + 1) := hk_spec.2
        _ = 2 * (r * (2 : ℝ) ^ k) := by rw [pow_succ']; ring

private theorem r2_region_inner_bound {d : ℕ}
    {a_real : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha_int : Integrable a_real (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ha_nonneg : ∀ z, 0 ≤ a_real z)
    (ha_prob : ∫ z : EuclideanSpace ℝ (Fin d), a_real z = 1)
    {α R₀ : ℝ} (hα2 : α ≤ 2)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ_pos : 0 < ‖ξ‖) (hξ_le1 : ‖ξ‖ ≤ 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_int : Integrable f volume)
    (hf_le_sq : ∀ z, f z ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 * a_real z) :
    ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀, f z ≤
      ((1 / 2 : ℝ) * R₀ ^ 2) * ‖ξ‖ ^ α := by
  let E := EuclideanSpace ℝ (Fin d)
  let B₀ : Set E := Metric.closedBall 0 R₀
  have hB₀_meas : MeasurableSet B₀ := measurableSet_closedBall
  have hint_B₀ : IntegrableOn f B₀ volume := hf_int.integrableOn
  have hint_rhs : IntegrableOn (fun z : E ↦ ((1 / 2 : ℝ) * ‖ξ‖ ^ 2 * R₀ ^ 2) * a_real z)
      B₀ volume := (ha_int.const_mul _).integrableOn
  have hmono : ∫ z in B₀, f z ≤ ∫ z in B₀, ((1 / 2 : ℝ) * ‖ξ‖ ^ 2 * R₀ ^ 2) * a_real z := by
    refine setIntegral_mono_on hint_B₀ hint_rhs hB₀_meas fun z hz ↦ ?_
    have hnz : ‖z‖ ≤ R₀ := by simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hz
    have hsq : ‖z‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnz 2
    calc f z ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 * a_real z := hf_le_sq z
      _ ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * R₀ ^ 2 * a_real z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (by positivity)) (ha_nonneg z)
  rw [integral_const_mul] at hmono
  have ha_B₀ : ∫ z in B₀, a_real z ≤ 1 := by
    rw [← ha_prob]
    exact setIntegral_le_integral ha_int (ae_of_all _ ha_nonneg)
  have hrpow_le : ‖ξ‖ ^ (2 : ℝ) ≤ ‖ξ‖ ^ α :=
    Real.rpow_le_rpow_of_exponent_ge hξ_pos hξ_le1 hα2
  rw [Real.rpow_two] at hrpow_le
  calc ∫ z in B₀, f z
      ≤ ((1 / 2 : ℝ) * ‖ξ‖ ^ 2 * R₀ ^ 2) * ∫ z in B₀, a_real z := hmono
    _ ≤ ((1 / 2 : ℝ) * ‖ξ‖ ^ 2 * R₀ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left ha_B₀ (by positivity)
    _ = ((1 / 2 : ℝ) * R₀ ^ 2) * ‖ξ‖ ^ 2 := by ring
    _ ≤ ((1 / 2 : ℝ) * R₀ ^ 2) * ‖ξ‖ ^ α :=
        mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (by norm_num) (sq_nonneg R₀))

private theorem r2_region_middle_bound {d : ℕ} (hd : 0 < d)
    {a_real : EuclideanSpace ℝ (Fin d) → ℝ} (ha_nonneg : ∀ z, 0 ≤ a_real z)
    {α R₀ M : ℝ} (hα : 0 < α) (hα2 : α < 2) (hR₀_pos : 0 < R₀) (hM_pos : 0 < M)
    (ha_ub : ∀ {z : EuclideanSpace ℝ (Fin d)},
      R₀ ≤ ‖z‖ → a_real z ≤ M * ‖z‖ ^ (-(α + (d : ℝ))))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ_pos : 0 < ‖ξ‖)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nn : ∀ z, 0 ≤ f z) (hf_int : Integrable f volume)
    (hf_le_sq : ∀ z, f z ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 * a_real z) :
    ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖ξ‖⁻¹) \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀, f z ≤
      (2 * M * volume.real (annulus d 1) * (1 - (1 / 2 : ℝ) ^ (2 - α))⁻¹) * ‖ξ‖ ^ α := by
  let E := EuclideanSpace ℝ (Fin d)
  let r : ℝ := ‖ξ‖⁻¹
  let B₀ : Set E := Metric.closedBall 0 R₀
  let B_r : Set E := Metric.closedBall 0 r
  let V₁ : ℝ := volume.real (annulus d 1)
  let q₂ : ℝ := (1 / 2 : ℝ) ^ (2 - α)
  have hr_pos : 0 < r := inv_pos.mpr hξ_pos
  have hq₂_pos : 0 < q₂ := by dsimp [q₂]; positivity
  have hq₂_lt : q₂ < 1 := Real.rpow_lt_one (by positivity) (by norm_num) (sub_pos.mpr hα2)
  have hB₀_meas : MeasurableSet B₀ := measurableSet_closedBall
  have hBr_meas : MeasurableSet B_r := measurableSet_closedBall
  have htend0 : Tendsto (fun K : ℕ ↦ r * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
    have h0 : Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) ^ K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (tendsto_const_nhds (x := r)).mul h0
  obtain ⟨K, hK⟩ := (htend0.eventually (Iic_mem_nhds hR₀_pos)).exists
  let A : ℕ → Set E := fun j ↦ (B_r \ B₀) ∩ annulus d (r * (1 / 2 : ℝ) ^ (j + 1))
  have hA_meas (j : ℕ) : MeasurableSet (A j) :=
    (hBr_meas.diff hB₀_meas).inter (measurableSet_annulus d _)
  have hsub : B_r \ B₀ ⊆ ⋃ j ∈ Finset.range K, A j := by
    intro z hz
    have hz_diff : z ∈ Metric.closedBall (0 : E) r \
        Metric.closedBall (0 : E) (r * (1 / 2 : ℝ) ^ K) := by
      refine ⟨hz.1, fun hc ↦ hz.2 ?_⟩
      exact Metric.closedBall_subset_closedBall hK hc
    obtain ⟨j, hj, hja⟩ :=
      Set.mem_iUnion₂.mp (closedBall_sdiff_closedBall_subset_dyadic_in K hz_diff)
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hz, hja⟩
  have hsum := setIntegral_le_sum_of_subset_iUnion' hf_nn hf_int
    (hBr_meas.diff hB₀_meas) hA_meas K hsub
  have hj_bd (j : ℕ) : ∫ z in A j, f z ≤ (2 * M * V₁ * ‖ξ‖ ^ α) * q₂ ^ j := by
    let rj : ℝ := r * (1 / 2 : ℝ) ^ (j + 1)
    have hrj_pos : 0 < rj := by dsimp [rj]; positivity
    let B_j : ℝ := 2 * M * ‖ξ‖ ^ 2 * rj ^ (2 - (α + (d : ℝ)))
    have hB_j_nn : 0 ≤ B_j := by dsimp [B_j]; positivity
    have hpt_j : ∀ z ∈ A j, f z ≤ B_j := by
      intro z ⟨hz_diff, hz_ann⟩
      have hz_R₀ : R₀ ≤ ‖z‖ := by
        have : ¬ ‖z‖ ≤ R₀ := by
          simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hz_diff.2
        linarith
      rw [mem_annulus_iff] at hz_ann
      have hz_sq : ‖z‖ ^ 2 ≤ (2 * rj) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_ann.2 2
      have hz_rpow : ‖z‖ ^ (-(α + (d : ℝ))) ≤ rj ^ (-(α + (d : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos hrj_pos hz_ann.1 (by linarith)
      calc f z ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 * a_real z := hf_le_sq z
        _ ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * (2 * rj) ^ 2 * (M * ‖z‖ ^ (-(α + (d : ℝ)))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hz_sq (by positivity))
              (ha_ub hz_R₀) (ha_nonneg z) (by positivity)
        _ ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * (2 * rj) ^ 2 * (M * rj ^ (-(α + (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hz_rpow hM_pos.le) (by positivity)
        _ = 2 * M * ‖ξ‖ ^ 2 * (rj ^ (2 : ℝ) * rj ^ (-(α + (d : ℝ)))) := by
            rw [Real.rpow_two]; ring
        _ = B_j := by
            dsimp [B_j]
            rw [← Real.rpow_add hrj_pos, ← sub_eq_add_neg]
    have hAj_lt : volume (A j) < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt (volume_annulus_lt_top d rj)
    have hint_Aj : IntegrableOn f (A j) volume := hf_int.integrableOn
    have hle_const : ∫ z in A j, f z ≤ volume.real (A j) * B_j := by
      calc ∫ z in A j, f z
          ≤ ∫ _ in A j, B_j := setIntegral_mono_on hint_Aj
              (integrableOn_const hAj_lt.ne) (hA_meas j) fun z hz ↦ hpt_j z hz
        _ = volume.real (A j) * B_j := by rw [setIntegral_const, smul_eq_mul]
    have hvol_le : volume.real (A j) ≤ rj ^ d * V₁ := by
      rw [← volume_real_annulus_eq hd hrj_pos.le]
      exact ENNReal.toReal_mono (volume_annulus_lt_top d rj).ne
        (measure_mono Set.inter_subset_right)
    have hpow_alg : ‖ξ‖ ^ 2 * (rj ^ (d : ℝ) * rj ^ (2 - (α + (d : ℝ)))) =
        ‖ξ‖ ^ α * q₂ ^ (j + 1) := by
      have hr1 : rj ^ (d : ℝ) * rj ^ (2 - (α + (d : ℝ))) = rj ^ (2 - α) := by
        rw [← Real.rpow_add hrj_pos]; congr 1; ring
      rw [hr1]
      dsimp [rj, r, q₂]
      rw [Real.mul_rpow (inv_nonneg.mpr hξ_pos.le) (by positivity),
        Real.inv_rpow hξ_pos.le,
        ← Real.rpow_natCast (1 / 2 : ℝ) (j + 1),
        ← Real.rpow_mul (by norm_num), mul_comm ((j + 1 : ℕ) : ℝ) (2 - α),
        Real.rpow_mul (by norm_num), Real.rpow_natCast,
        ← Real.rpow_two ‖ξ‖, ← mul_assoc, ← Real.rpow_neg hξ_pos.le,
        ← Real.rpow_add hξ_pos]
      congr 2; ring
    have hqpow : q₂ ^ (j + 1) ≤ q₂ ^ j := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hq₂_pos.le j) hq₂_lt.le
    calc ∫ z in A j, f z ≤ volume.real (A j) * B_j := hle_const
      _ ≤ (rj ^ d * V₁) * B_j := mul_le_mul_of_nonneg_right hvol_le hB_j_nn
      _ = 2 * M * V₁ * (‖ξ‖ ^ 2 * (rj ^ (d : ℝ) * rj ^ (2 - (α + (d : ℝ))))) := by
          dsimp [B_j]; rw [Real.rpow_natCast]; ring
      _ = (2 * M * V₁ * ‖ξ‖ ^ α) * q₂ ^ (j + 1) := by rw [hpow_alg]; ring
      _ ≤ (2 * M * V₁ * ‖ξ‖ ^ α) * q₂ ^ j :=
          mul_le_mul_of_nonneg_left hqpow (by positivity)
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  calc ∫ z in B_r \ B₀, f z
      ≤ ∑ j ∈ Finset.range K, ∫ z in A j, f z := hsum
    _ ≤ ∑ j ∈ Finset.range K, (2 * M * V₁ * ‖ξ‖ ^ α) * q₂ ^ j :=
        Finset.sum_le_sum fun j _ ↦ hj_bd j
    _ = (2 * M * V₁ * ‖ξ‖ ^ α) * ∑ j ∈ Finset.range K, q₂ ^ j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * M * V₁ * ‖ξ‖ ^ α) * (1 - q₂)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_sum_rpow_le' hq₂_pos hq₂_lt K) (by positivity)
    _ = (2 * M * V₁ * (1 - q₂)⁻¹) * ‖ξ‖ ^ α := by ring

private theorem r2_region_outer_bound {d : ℕ} (hd : 0 < d)
    {a_real : EuclideanSpace ℝ (Fin d) → ℝ}
    {α R₀ M : ℝ} (hα : 0 < α) (hM_pos : 0 < M)
    (ha_ub : ∀ {z : EuclideanSpace ℝ (Fin d)},
      R₀ ≤ ‖z‖ → a_real z ≤ M * ‖z‖ ^ (-(α + (d : ℝ))))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ_pos : 0 < ‖ξ‖) (hR₀_lt_r : R₀ < ‖ξ‖⁻¹)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nn : ∀ z, 0 ≤ f z) (hf_int : Integrable f volume)
    (hf_le_2a : ∀ z, f z ≤ 2 * a_real z) :
    ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖ξ‖⁻¹))ᶜ, f z ≤
      (2 * M * volume.real (annulus d 1) * (1 - (1 / 2 : ℝ) ^ α)⁻¹) * ‖ξ‖ ^ α := by
  let E := EuclideanSpace ℝ (Fin d)
  let r : ℝ := ‖ξ‖⁻¹
  let B_r : Set E := Metric.closedBall 0 r
  let V₁ : ℝ := volume.real (annulus d 1)
  let q₁ : ℝ := (1 / 2 : ℝ) ^ α
  have hr_pos : 0 < r := inv_pos.mpr hξ_pos
  have hBr_meas : MeasurableSet B_r := measurableSet_closedBall
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; positivity
  have hq₁_lt : q₁ < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hα
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let O : ℕ → Set E := fun N ↦ Metric.closedBall 0 (r * (2 : ℝ) ^ N) \ B_r
  have hO_meas (N : ℕ) : MeasurableSet (O N) := measurableSet_closedBall.diff hBr_meas
  have hk_bd (k : ℕ) : ∫ z in annulus d (r * (2 : ℝ) ^ k), f z ≤
      (2 * M * V₁ * ‖ξ‖ ^ α) * q₁ ^ k := by
    let sk : ℝ := r * (2 : ℝ) ^ k
    have hsk_ge_r : r ≤ sk := by
      dsimp [sk]
      exact le_mul_of_one_le_right hr_pos.le (one_le_pow₀ (by norm_num))
    have hsk_ge_R₀ : R₀ ≤ sk := hR₀_lt_r.le.trans hsk_ge_r
    have hsk_pos : 0 < sk := lt_of_lt_of_le hr_pos hsk_ge_r
    let B_k : ℝ := 2 * M * sk ^ (-(α + (d : ℝ)))
    have hpt_k : ∀ z ∈ annulus d sk, f z ≤ B_k := by
      intro z hz
      rw [mem_annulus_iff] at hz
      have hz_R₀ : R₀ ≤ ‖z‖ := hsk_ge_R₀.trans hz.1
      have hz_rpow : ‖z‖ ^ (-(α + (d : ℝ))) ≤ sk ^ (-(α + (d : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos hsk_pos hz.1 (by linarith)
      calc f z ≤ 2 * a_real z := hf_le_2a z
        _ ≤ 2 * (M * ‖z‖ ^ (-(α + (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left (ha_ub hz_R₀) (by norm_num)
        _ ≤ 2 * (M * sk ^ (-(α + (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hz_rpow hM_pos.le) (by norm_num)
        _ = B_k := by dsimp [B_k]; ring
    have hle_const : ∫ z in annulus d sk, f z ≤ volume.real (annulus d sk) * B_k := by
      calc ∫ z in annulus d sk, f z
          ≤ ∫ _ in annulus d sk, B_k := setIntegral_mono_on hf_int.integrableOn
              (integrableOn_const (volume_annulus_lt_top d sk).ne)
              (measurableSet_annulus d sk) hpt_k
        _ = volume.real (annulus d sk) * B_k := by rw [setIntegral_const, smul_eq_mul]
    have hpow_alg : sk ^ (d : ℝ) * sk ^ (-(α + (d : ℝ))) = ‖ξ‖ ^ α * q₁ ^ k := by
      have hr1 : sk ^ (d : ℝ) * sk ^ (-(α + (d : ℝ))) = sk ^ (-α) := by
        rw [← Real.rpow_add hsk_pos]; congr 1; ring
      rw [hr1]
      dsimp [sk, r, q₁]
      rw [Real.mul_rpow (inv_nonneg.mpr hξ_pos.le) (by positivity),
        Real.inv_rpow hξ_pos.le, Real.rpow_neg hξ_pos.le, inv_inv,
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
        mul_comm (k : ℝ) (-α), neg_mul, Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      norm_num
    calc ∫ z in annulus d sk, f z ≤ volume.real (annulus d sk) * B_k := hle_const
      _ = (sk ^ d * V₁) * B_k := by rw [volume_real_annulus_eq hd hsk_pos.le]
      _ = 2 * M * V₁ * (sk ^ (d : ℝ) * sk ^ (-(α + (d : ℝ)))) := by
          dsimp [B_k]; rw [Real.rpow_natCast]; ring
      _ = (2 * M * V₁ * ‖ξ‖ ^ α) * q₁ ^ k := by rw [hpow_alg]; ring
  have hON_bd (N : ℕ) : ∫ z in O N, f z ≤ (2 * M * V₁ * (1 - q₁)⁻¹) * ‖ξ‖ ^ α := by
    have hsum := setIntegral_le_sum_of_subset_iUnion' hf_nn hf_int
      (hO_meas N) (fun k ↦ measurableSet_annulus d (r * (2 : ℝ) ^ k)) N
      (closedBall_sdiff_closedBall_subset_dyadic_out N)
    calc ∫ z in O N, f z
        ≤ ∑ k ∈ Finset.range N, ∫ z in annulus d (r * (2 : ℝ) ^ k), f z := hsum
      _ ≤ ∑ k ∈ Finset.range N, (2 * M * V₁ * ‖ξ‖ ^ α) * q₁ ^ k :=
          Finset.sum_le_sum fun k _ ↦ hk_bd k
      _ = (2 * M * V₁ * ‖ξ‖ ^ α) * ∑ k ∈ Finset.range N, q₁ ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * M * V₁ * ‖ξ‖ ^ α) * (1 - q₁)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_rpow_le' hq₁_pos hq₁_lt N) (by positivity)
      _ = (2 * M * V₁ * (1 - q₁)⁻¹) * ‖ξ‖ ^ α := by ring
  have htend_O : Tendsto (fun N : ℕ ↦ ∫ z in O N, f z) atTop (𝓝 (∫ z in B_rᶜ, f z)) := by
    simp_rw [← integral_indicator (hO_meas _)]
    rw [← integral_indicator hBr_meas.compl]
    refine tendsto_integral_of_dominated_convergence (bound := f)
      (fun N ↦ (hf_int.indicator (hO_meas N)).aestronglyMeasurable) hf_int
      (fun N ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
    · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun y _ ↦ hf_nn y) z)]
      by_cases hz : z ∈ O N <;> simp [hz, hf_nn z]
    · by_cases hzc : z ∈ B_rᶜ
      · have htend_pow : Tendsto (fun N : ℕ ↦ r * (2 : ℝ) ^ N) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hr_pos
        have hev : ∀ᶠ N in atTop, z ∈ O N := by
          filter_upwards [htend_pow.eventually (eventually_ge_atTop ‖z‖)] with N hN
          exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hN, hzc⟩
        rw [Set.indicator_of_mem hzc]
        exact tendsto_const_nhds.congr' (hev.mono fun N hN ↦ (Set.indicator_of_mem hN f).symm)
      · have hnot (N : ℕ) : z ∉ O N := fun ⟨_, h1⟩ ↦ hzc h1
        rw [Set.indicator_of_notMem hzc]
        exact tendsto_const_nhds.congr fun N ↦ (Set.indicator_of_notMem (hnot N) f).symm
  exact le_of_tendsto htend_O (Eventually.of_forall hON_bd)

/-- **Probability-density power-law-tail corollary (`\eqref{R2}`, `main.tex:688-717`)**:
if `a_real ≥ 0` is an even probability density satisfying `a_real(z) * ‖z‖^{α+d} → c₁ > 0` as
`‖z‖ → ∞` with `0 < α < 2`, `V ∈ L^∞` vanishes at infinity with `V_max ≤ 1`, and
`0 < liminf_{‖x‖ → ∞} V(x) / ‖x‖^{-γ}` for some `0 < γ < α`, then
`nonlocalOp (fun z ↦ (a_real z : ℂ)) V` has infinitely many discrete eigenvalues in `(1, 1 + V_max]`
accumulating at `1` (`0 < V_max` follows automatically from `hlim`). -/
theorem corollary_prob_density_R2 {d : ℕ} (hd : 0 < d)
    {a_real : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha_int : Integrable a_real (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ha_nonneg : ∀ z, 0 ≤ a_real z)
    (ha_prob : ∫ z : EuclideanSpace ℝ (Fin d), a_real z = 1)
    (ha_even : ∀ z, a_real (-z) = a_real z)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (ha_asymp : ∃ c₁ : ℝ, 0 < c₁ ∧
      Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ a_real z * ‖z‖ ^ (α + (d : ℝ)))
        (cocompact _) (𝓝 c₁))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V)
    (hV_le : vMax V ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) (hγα : γ < α)
    (hlim : (0 : EReal) < Filter.liminf
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((V x / ‖x‖ ^ (-γ) : ℝ) : EReal)) (cocompact _)) :
    (realDiscreteSpectrum (nonlocalOp (fun z ↦ (a_real z : ℂ)) V) ∩
        Set.Ioc 1 (1 + vMax V)).Infinite ∧
      AccPt 1
        (𝓟 (realDiscreteSpectrum (nonlocalOp (fun z ↦ (a_real z : ℂ)) V) ∩
          Set.Ioc 1 (1 + vMax V))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : E → ℂ := fun z ↦ (a_real z : ℂ)
  obtain ⟨ha, hsym, hamax, ha0, hmu1⟩ :=
    prob_density_setup ha_int ha_nonneg ha_prob ha_even hV_le
  obtain ⟨q, hq, C_V, hC_V, h2⟩ := pot_lower_of_liminf_cocompact hlim
  obtain ⟨c₁, hc₁, ha_tend⟩ := ha_asymp
  have hev_a := ha_tend.eventually (Metric.ball_mem_nhds c₁ hc₁)
  obtain ⟨r₀, hr₀⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0 : E)).mp hev_a
  let R₀ : ℝ := max r₀ 1 + 1
  have hR₀_ge1 : 1 ≤ R₀ := by dsimp [R₀]; linarith [le_max_right r₀ 1]
  have hR₀_pos : 0 < R₀ := by linarith
  let M : ℝ := 2 * c₁
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have ha_ub {z : E} (hz : R₀ ≤ ‖z‖) : a_real z ≤ M * ‖z‖ ^ (-(α + (d : ℝ))) := by
    have hz_compl : z ∈ (Metric.closedBall (0 : E) r₀)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      have : r₀ < R₀ := by dsimp [R₀]; linarith [le_max_left r₀ 1]
      exact lt_of_lt_of_le this hz
    have hball : a_real z * ‖z‖ ^ (α + (d : ℝ)) ∈ Metric.ball c₁ c₁ := hr₀ hz_compl
    rw [Metric.mem_ball, Real.dist_eq] at hball
    have hlt : a_real z * ‖z‖ ^ (α + (d : ℝ)) < M := by
      dsimp [M]; linarith [(abs_lt.mp hball).2]
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR₀_pos hz
    have hrp_pos : 0 < ‖z‖ ^ (α + (d : ℝ)) := Real.rpow_pos_of_pos hz_pos _
    rw [Real.rpow_neg hz_pos.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ hrp_pos).mpr hlt.le
  let ϑ : ℝ := (2 * R₀)⁻¹
  have hϑ_pos : 0 < ϑ := by dsimp [ϑ]; positivity
  have hϑ_le_one : ϑ ≤ 1 := by
    dsimp [ϑ]
    exact inv_le_one_of_one_le₀ (by linarith)
  let q₁ : ℝ := (1 / 2 : ℝ) ^ α
  have hq₁_lt : q₁ < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hα
  let q₂ : ℝ := (1 / 2 : ℝ) ^ (2 - α)
  have hq₂_lt : q₂ < 1 := Real.rpow_lt_one (by positivity) (by norm_num) (sub_pos.mpr hα2)
  let V₁ : ℝ := volume.real (annulus d 1)
  let C_R2 : ℝ := (1 / 2 : ℝ) * R₀ ^ 2 + 2 * M * V₁ * (1 - q₂)⁻¹ +
    2 * M * V₁ * (1 - q₁)⁻¹ + 1
  have hC_R2_pos : 0 < C_R2 := by
    have h1 : 0 < 1 - q₂ := sub_pos.mpr hq₂_lt
    have h2 : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt
    have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
    dsimp [C_R2]; positivity
  have h1 : ∀ ξ : E, ‖ξ‖ ≤ ϑ → aMax a - C_R2 * ‖ξ‖ ^ α ≤ kernelFourierRe a ξ := by
    intro ξ hξ_le
    rw [hamax]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with hξ0 | hξ_pos
    · rw [← hξ0, Real.zero_rpow hα.ne', mul_zero, sub_zero]
      have h0 : ξ = 0 := norm_eq_zero.mp hξ0.symm
      rw [h0, ← ha0, hamax]
    have hξ_le1 : ‖ξ‖ ≤ 1 := hξ_le.trans hϑ_le_one
    let r : ℝ := ‖ξ‖⁻¹
    have h2R₀_le_r : 2 * R₀ ≤ r := by
      dsimp [r]
      exact (le_inv_comm₀ (mul_pos zero_lt_two hR₀_pos) hξ_pos).mpr hξ_le
    have hR₀_lt_r : R₀ < r := by linarith
    let f : E → ℝ := fun z ↦ a_real z * (1 - Real.cos ⟪z, ξ⟫_ℝ)
    have hf_nn (z : E) : 0 ≤ f z :=
      mul_nonneg (ha_nonneg z) (sub_nonneg.mpr (Real.cos_le_one _))
    have hf_le_2a (z : E) : f z ≤ 2 * a_real z := by
      have hc : 1 - Real.cos ⟪z, ξ⟫_ℝ ≤ 2 := by linarith [Real.neg_one_le_cos ⟪z, ξ⟫_ℝ]
      exact (mul_le_mul_of_nonneg_left hc (ha_nonneg z)).trans_eq (mul_comm _ _)
    have hf_le_sq (z : E) : f z ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 * a_real z := by
      have hcos : 1 - Real.cos ⟪z, ξ⟫_ℝ = 2 * Real.sin (⟪z, ξ⟫_ℝ / 2) ^ 2 := by
        have h2' : ⟪z, ξ⟫_ℝ = 2 * (⟪z, ξ⟫_ℝ / 2) := by ring
        conv_lhs => rw [h2', Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (⟪z, ξ⟫_ℝ / 2)]
      have hsin : Real.sin (⟪z, ξ⟫_ℝ / 2) ^ 2 ≤ (⟪z, ξ⟫_ℝ / 2) ^ 2 := Real.sin_sq_le_sq
      have hcs : ⟪z, ξ⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖ξ‖ ^ 2 := by
        rw [← sq_abs ⟪z, ξ⟫_ℝ, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z ξ) 2
      have hle : 1 - Real.cos ⟪z, ξ⟫_ℝ ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 := by
        rw [hcos]
        calc 2 * Real.sin (⟪z, ξ⟫_ℝ / 2) ^ 2
            ≤ 2 * (⟪z, ξ⟫_ℝ / 2) ^ 2 := by linarith
          _ = (1 / 2 : ℝ) * ⟪z, ξ⟫_ℝ ^ 2 := by ring
          _ ≤ (1 / 2 : ℝ) * (‖z‖ ^ 2 * ‖ξ‖ ^ 2) := by linarith
          _ = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 := by ring
      calc f z = a_real z * (1 - Real.cos ⟪z, ξ⟫_ℝ) := rfl
        _ ≤ a_real z * ((1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hle (ha_nonneg z)
        _ = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 * a_real z := by ring
    have hf_int : Integrable f volume := by
      refine (ha_int.norm.const_mul 2).mono' ?_ (ae_of_all _ fun z ↦ ?_)
      · exact ha_int.aestronglyMeasurable.mul
          (continuous_const.sub (Real.continuous_cos.comp
            (continuous_id.inner continuous_const))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (hf_nn z), Real.norm_of_nonneg (ha_nonneg z)]
        exact hf_le_2a z
    let B₀ : Set E := Metric.closedBall 0 R₀
    let B_r : Set E := Metric.closedBall 0 r
    have hB₀_meas : MeasurableSet B₀ := measurableSet_closedBall
    have hBr_meas : MeasurableSet B_r := measurableSet_closedBall
    have hB₀_sub : B₀ ⊆ B_r := Metric.closedBall_subset_closedBall hR₀_lt_r.le
    have hsplit_top : ∫ z : E, f z = (∫ z in B₀, f z) + (∫ z in B_r \ B₀, f z) +
        ∫ z in B_rᶜ, f z := by
      have h1_eq : ∫ z : E, f z = (∫ z in B_r, f z) + ∫ z in B_rᶜ, f z :=
        (integral_add_compl hBr_meas hf_int).symm
      have h2_eq : ∫ z in B_r, f z = (∫ z in B₀, f z) + ∫ z in B_r \ B₀, f z := by
        rw [← integral_indicator hBr_meas, ← integral_indicator hB₀_meas,
          ← integral_indicator (hBr_meas.diff hB₀_meas),
          ← integral_add (hf_int.indicator hB₀_meas) (hf_int.indicator (hBr_meas.diff hB₀_meas))]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        by_cases hz₀ : z ∈ B₀
        · have hnot : z ∉ B_r \ B₀ := fun h ↦ h.2 hz₀
          rw [Set.indicator_of_mem (hB₀_sub hz₀), Set.indicator_of_mem hz₀,
            Set.indicator_of_notMem hnot, add_zero]
        · by_cases hzr : z ∈ B_r
          · have hmem : z ∈ B_r \ B₀ := ⟨hzr, hz₀⟩
            rw [Set.indicator_of_mem hzr, Set.indicator_of_notMem hz₀,
              Set.indicator_of_mem hmem, zero_add]
          · have hnot : z ∉ B_r \ B₀ := fun h ↦ hzr h.1
            rw [Set.indicator_of_notMem hzr, Set.indicator_of_notMem hz₀,
              Set.indicator_of_notMem hnot, add_zero]
      linarith
    have hreg1 := r2_region_inner_bound (R₀ := R₀) ha_int ha_nonneg ha_prob hα2.le
      hξ_pos hξ_le1 hf_int hf_le_sq
    have hreg2 := r2_region_middle_bound hd ha_nonneg hα hα2 hR₀_pos hM_pos ha_ub
      hξ_pos hf_nn hf_int hf_le_sq
    have hreg3 := r2_region_outer_bound hd hα hM_pos ha_ub hξ_pos hR₀_lt_r
      hf_nn hf_int hf_le_2a
    have hdiff : 1 - kernelFourierRe a ξ ≤ C_R2 * ‖ξ‖ ^ α := by
      rw [one_sub_kernelFourierRe_eq ha_int ha_prob ξ, hsplit_top]
      have hsum3 : (∫ z in B₀, f z) + (∫ z in B_r \ B₀, f z) + ∫ z in B_rᶜ, f z ≤
          ((1 / 2 : ℝ) * R₀ ^ 2 + 2 * M * V₁ * (1 - q₂)⁻¹ +
            2 * M * V₁ * (1 - q₁)⁻¹) * ‖ξ‖ ^ α := by
        calc (∫ z in B₀, f z) + (∫ z in B_r \ B₀, f z) + ∫ z in B_rᶜ, f z
            ≤ ((1 / 2 : ℝ) * R₀ ^ 2) * ‖ξ‖ ^ α +
                (2 * M * V₁ * (1 - q₂)⁻¹) * ‖ξ‖ ^ α +
                (2 * M * V₁ * (1 - q₁)⁻¹) * ‖ξ‖ ^ α :=
              add_le_add (add_le_add hreg1 hreg2) hreg3
          _ = ((1 / 2 : ℝ) * R₀ ^ 2 + 2 * M * V₁ * (1 - q₂)⁻¹ +
                2 * M * V₁ * (1 - q₁)⁻¹) * ‖ξ‖ ^ α := by ring
      have h1_le : ((1 / 2 : ℝ) * R₀ ^ 2 + 2 * M * V₁ * (1 - q₂)⁻¹ +
          2 * M * V₁ * (1 - q₁)⁻¹) * ‖ξ‖ ^ α ≤ C_R2 * ‖ξ‖ ^ α := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hξ_pos.le _)
        dsimp [C_R2]; linarith
      exact hsum3.trans h1_le
    linarith
  have hT2 := theorem_T2 hd ha hsym hV hV0 hmu1
    hα hϑ_pos hC_R2_pos hγ hq hC_V hγα h1 h2
  rw [hmu1, hamax] at hT2
  exact hT2

end ProbabilityCorollaries

end Papers.arxiv_2311_08906
