module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Gluth, Thomas Guhr, Alfred Hucht,
   "Random Matrices and the Free Energy of Ising-Like Models with Disorder", arXiv:2312.13231
   (v1), https://arxiv.org/abs/2312.13231, DOI: https://doi.org/10.21468/SciPostPhys.17.4.122.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Distribution Approximations and Similarity Measures for Skew-Circulant Disorder

This module formalizes Sections 6, 7, and Appendix C of Gluth, Guhr, and Hucht,
*Random Matrices and the Free Energy of Ising-Like Models with Disorder* (`arXiv:2312.13231v1`):

1. **Standardized cumulant ratio scaling exponents (Section 6.1, Eq. (87))**:
   `cumulantRatioExponent α j` gives the leading power-law exponent of the standardized
   cumulant ratio $\kappa_j / \sqrt{\kappa_2}^j$ in the system size $M$: $1 - j/2$ for
   $\alpha < 0$ and $1 - j/2 - \alpha(j/2 - 1)$ for $0 \le \alpha \le 1$. We prove that
   `cumulantRatioExponent α j < 0` for all $\alpha < 1$ and $j \ge 3$, so
   $M^{\mathrm{cumulantRatioExponent}(\alpha, j)} \to 0$ as $M \to \infty$.
2. **Reflected/shifted log-normal distribution and Gaussian limit (Section 6.2.2, Eqs. (91)–(93))**:
   `reflectedLogNormalPDF f₀ σ' s F` formalizes the reflected and shifted log-normal density
   $p_{\mathrm{log}}(F \mid f_0, \sigma', s)$. We establish its exact identity with
   `TauCeti.Probability.logNormalPDFReal`, prove non-negativity, unit total integral, exact mean
   $s + f_0(1 - e^{\sigma'^2/2})$ (line 681), and exact variance
   $f_0^2(e^{\sigma'^2} - 1)e^{\sigma'^2}$, and prove convergence to the Gaussian density with
   mean $\kappa_1$ and variance $\kappa_2$ whenever $f_0(n) \to \infty$ and
   $f_0(n)\sigma'(n) \to \sqrt{\kappa_2}$.
3. **Fourth-order Gram–Charlier / Hermite expansion (Appendix C, Eqs. (110)–(113))**:
   `physHermite n` defines the physicists' Hermite polynomials
   $H_n(x) = (\sqrt{2})^n He_n(\sqrt{2}x)$ from Mathlib's `Polynomial.hermite n` (with explicit
   formulas for $n = 0, 1, 2, 3, 4$), proves the $n$-th derivative identity for Gaussian kernels,
   and defines the fourth-order cumulant expansion `gramCharlierApprox4 κ₁ κ₂ κ₃ κ₄ F` matching
   Eqs. (112)–(113).
4. **Discrete similarity measures (Section 7, Eqs. (94)–(96))**:
   `discreteKLDiv`, `discreteJSD`, and `discreteHellinger` formalize the discrete Kullback–Leibler
   divergence, Jensen–Shannon divergence, and Hellinger distance on weight vectors `Fin k → ℝ`,
   prove exact agreement with `InformationTheory.klDiv`, `InformationTheory.jensenShannonDiv`, and
   `InformationTheory.hellingerSq` on finite Dirac mixtures, and establish non-negativity,
   symmetry, identity of indiscernibles, and universal upper bounds $\ln 2$ and $1$ (line 710).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13231

/-! ### 1. Standardized Cumulant Ratio Scaling Exponents (Section 6.1, Eq. (87)) -/

section CumulantRatioExponents

/-- Leading scaling exponent in $M$ of the standardized cumulant ratio
$\kappa_j / \sqrt{\kappa_2}^j$ as a function of the disorder scaling parameter $\alpha$ and
cumulant order $j \in \mathbb{N}$. -/
noncomputable def cumulantRatioExponent (α : ℝ) (j : ℕ) : ℝ :=
  if α < 0 then 1 - (j : ℝ) / 2 else 1 - (j : ℝ) / 2 - α * ((j : ℝ) / 2 - 1)

/-- Definitional unfolding of `cumulantRatioExponent`. -/
theorem cumulantRatioExponent_def (α : ℝ) (j : ℕ) :
    cumulantRatioExponent α j =
      if α < 0 then 1 - (j : ℝ) / 2 else 1 - (j : ℝ) / 2 - α * ((j : ℝ) / 2 - 1) :=
  rfl

/-- For $\alpha < 0$, the standardized cumulant ratio exponent is $1 - j/2$. -/
@[simp]
theorem cumulantRatioExponent_of_neg {α : ℝ} (hα : α < 0) (j : ℕ) :
    cumulantRatioExponent α j = 1 - (j : ℝ) / 2 :=
  ite_eq_left hα

/-- For $\alpha \ge 0$, the standardized cumulant ratio exponent is
$1 - j/2 - \alpha(j/2 - 1)$. -/
theorem cumulantRatioExponent_of_nonneg {α : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    cumulantRatioExponent α j = 1 - (j : ℝ) / 2 - α * ((j : ℝ) / 2 - 1) :=
  ite_eq_right (not_lt.mpr hα)

/-- Continuity across the boundary $\alpha = 0$: at $\alpha = 0$ the exponent equals $1 - j/2$. -/
@[simp]
theorem cumulantRatioExponent_zero (j : ℕ) :
    cumulantRatioExponent 0 j = 1 - (j : ℝ) / 2 := by
  rw [cumulantRatioExponent_of_nonneg le_rfl]; ring

/-- At the critical disorder scaling $\alpha = 1$, the exponent simplifies to $2 - j$. -/
@[simp]
theorem cumulantRatioExponent_one (j : ℕ) :
    cumulantRatioExponent 1 j = 2 - (j : ℝ) := by
  rw [cumulantRatioExponent_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
  ring

/-- At order $j = 2$, the standardized variance ratio has exponent $0$ for every $\alpha$. -/
@[simp]
theorem cumulantRatioExponent_two (α : ℝ) :
    cumulantRatioExponent α 2 = 0 := by
  unfold cumulantRatioExponent
  split_ifs <;> norm_num

/-- Algebraic factorization of the non-negative regime exponent:
$1 - j/2 - \alpha(j/2 - 1) = (1 + \alpha)(1 - j/2)$. -/
theorem cumulantRatioExponent_of_nonneg_eq_mul {α : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    cumulantRatioExponent α j = (1 + α) * (1 - (j : ℝ) / 2) := by
  rw [cumulantRatioExponent_of_nonneg hα]; ring

/-- For every disorder parameter $\alpha < 1$ and every cumulant order $j \ge 3$, the
standardized cumulant ratio exponent is strictly negative. -/
theorem cumulantRatioExponent_neg {α : ℝ} (hα : α < 1) {j : ℕ} (hj : 3 ≤ j) :
    cumulantRatioExponent α j < 0 := by
  have hjR : (3 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
  have hbase : 1 - (j : ℝ) / 2 < 0 := by linarith
  by_cases hneg : α < 0
  · rwa [cumulantRatioExponent_of_neg hneg]
  · have h0 : 0 ≤ α := not_lt.mp hneg
    have hpos : 0 < (1 - α) + 2 * α :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr hα) (mul_nonneg zero_le_two h0)
    have h1 : 0 < 1 + α := by linarith
    rw [cumulantRatioExponent_of_nonneg_eq_mul h0]
    exact mul_neg_of_pos_of_neg h1 hbase

/-- In the non-positive regime $\alpha \le 0$, higher-order cumulants with $j \ge 5$ decay with
exponent at most $-3/2$. -/
theorem cumulantRatioExponent_le_neg_three_halves {α : ℝ} (hα : α ≤ 0) {j : ℕ} (hj : 5 ≤ j) :
    cumulantRatioExponent α j ≤ -3 / 2 := by
  have hjR : (5 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
  by_cases hneg : α < 0
  · rw [cumulantRatioExponent_of_neg hneg]; linarith
  · have h0 : α = 0 := le_antisymm hα (not_lt.mp hneg)
    rw [h0, cumulantRatioExponent_zero]; linarith

/-- For every $\alpha < 1$ and every $j \ge 3$, the leading scaling factor
$M^{\mathrm{cumulantRatioExponent}(\alpha, j)}$ tends to $0$ as $M \to \infty$. -/
theorem tendsto_rpow_cumulantRatioExponent_atTop {α : ℝ} (hα : α < 1) {j : ℕ} (hj : 3 ≤ j) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ cumulantRatioExponent α j) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr (cumulantRatioExponent_neg hα hj))).comp
    tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, neg_neg] using h

end CumulantRatioExponents

/-! ### 2. Reflected/Shifted Log-Normal Distribution & Gaussian Limit (Section 6.2.2) -/

section ReflectedLogNormal

/-- Reflected and shifted log-normal probability density function
$p_{\mathrm{log}}(F \mid f_0, \sigma', s)$ used to fit the free energy distribution for
$1 - (F - s)/f_0 > 0$ (zero otherwise). -/
noncomputable def reflectedLogNormalPDF (f₀ σ' s F : ℝ) : ℝ :=
  if 0 < 1 - (F - s) / f₀ then
    (f₀ * Real.sqrt (2 * Real.pi * σ' ^ 2) * (1 - (F - s) / f₀))⁻¹ *
      Real.exp (-(Real.log (1 - (F - s) / f₀)) ^ 2 / (2 * σ' ^ 2))
  else 0

/-- Definitional unfolding of `reflectedLogNormalPDF`. -/
theorem reflectedLogNormalPDF_def (f₀ σ' s F : ℝ) :
    reflectedLogNormalPDF f₀ σ' s F =
      if 0 < 1 - (F - s) / f₀ then
        (f₀ * Real.sqrt (2 * Real.pi * σ' ^ 2) * (1 - (F - s) / f₀))⁻¹ *
          Real.exp (-(Real.log (1 - (F - s) / f₀)) ^ 2 / (2 * σ' ^ 2))
      else 0 :=
  rfl

/-- Evaluation of `reflectedLogNormalPDF` on its strict support $1 - (F - s)/f_0 > 0$. -/
theorem reflectedLogNormalPDF_of_pos {f₀ σ' s F : ℝ} (hx : 0 < 1 - (F - s) / f₀) :
    reflectedLogNormalPDF f₀ σ' s F =
      (f₀ * Real.sqrt (2 * Real.pi * σ' ^ 2) * (1 - (F - s) / f₀))⁻¹ *
        Real.exp (-(Real.log (1 - (F - s) / f₀)) ^ 2 / (2 * σ' ^ 2)) :=
  ite_eq_left hx

/-- Vanishing of `reflectedLogNormalPDF` outside its support $1 - (F - s)/f_0 \le 0$. -/
theorem reflectedLogNormalPDF_of_nonpos {f₀ σ' s F : ℝ} (hx : 1 - (F - s) / f₀ ≤ 0) :
    reflectedLogNormalPDF f₀ σ' s F = 0 :=
  ite_eq_right (not_lt.mpr hx)

/-- Exact correspondence between `reflectedLogNormalPDF` and `TauCeti.Probability.logNormalPDFReal`
with log-mean $0$ and log-variance $\sigma'^2$. -/
theorem reflectedLogNormalPDF_eq_inv_mul_logNormalPDFReal (f₀ σ' s F : ℝ) :
    reflectedLogNormalPDF f₀ σ' s F =
      f₀⁻¹ * TauCeti.Probability.logNormalPDFReal 0 ⟨σ' ^ 2, sq_nonneg σ'⟩ (1 - (F - s) / f₀) := by
  set x := 1 - (F - s) / f₀
  set v : ℝ≥0 := ⟨σ' ^ 2, sq_nonneg σ'⟩
  rcases le_or_gt x 0 with hx | hx
  · rw [reflectedLogNormalPDF_of_nonpos hx,
      TauCeti.Probability.logNormalPDFReal_of_nonpos hx, mul_zero]
  · rw [reflectedLogNormalPDF_of_pos hx, TauCeti.Probability.logNormalPDFReal_of_pos hx]
    have hv : (v : ℝ) = σ' ^ 2 := rfl
    rw [hv, sub_zero, ← mul_assoc]
    congr 1
    rw [← mul_inv]
    congr 1
    ring

/-- The reflected/shifted log-normal density is everywhere non-negative for $f_0 > 0$. -/
theorem reflectedLogNormalPDF_nonneg {f₀ : ℝ} (hf₀ : 0 < f₀) (σ' s F : ℝ) :
    0 ≤ reflectedLogNormalPDF f₀ σ' s F := by
  rw [reflectedLogNormalPDF_eq_inv_mul_logNormalPDFReal]
  exact mul_nonneg (inv_nonneg.mpr hf₀.le) (TauCeti.Probability.logNormalPDFReal_nonneg _ _ _)

/-- Change-of-variables bridge expressing expectations against `reflectedLogNormalPDF f₀ σ' s`
as integrals against `TauCeti.Probability.logNormalMeasure 0 ⟨σ' ^ 2, _⟩`. -/
theorem integral_mul_reflectedLogNormalPDF
    {f₀ σ' : ℝ} (hf₀ : 0 < f₀) (hσ' : 0 < σ') (s : ℝ) (g : ℝ → ℝ) :
    (∫ F : ℝ, g F * reflectedLogNormalPDF f₀ σ' s F) =
      ∫ x : ℝ, g (s + f₀ * (1 - x))
        ∂TauCeti.Probability.logNormalMeasure 0 ⟨σ' ^ 2, sq_nonneg σ'⟩ := by
  set v : ℝ≥0 := ⟨σ' ^ 2, sq_nonneg σ'⟩
  have hv : v ≠ 0 := by
    intro h
    have h0 : σ' ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ'.ne' (sq_eq_zero_iff.mp h0)
  have hcoord : ∀ x : ℝ, 1 - ((s + f₀ * (1 - x)) - s) / f₀ = x := fun x => by
    have : f₀ ≠ 0 := hf₀.ne'
    field_simp
    ring
  have hrefl :
      (∫ F : ℝ, g F * reflectedLogNormalPDF f₀ σ' s F) =
        ∫ y : ℝ, g ((s + f₀) - y) * reflectedLogNormalPDF f₀ σ' s ((s + f₀) - y) :=
    (integral_sub_left_eq_self
      (fun F => g F * reflectedLogNormalPDF f₀ σ' s F) volume (s + f₀)).symm
  have hscale := (Measure.integral_comp_mul_right
    (fun y : ℝ => g ((s + f₀) - y) * reflectedLogNormalPDF f₀ σ' s ((s + f₀) - y)) f₀).symm
  have hinv_f₀ : |f₀⁻¹| = f₀⁻¹ := abs_of_pos (inv_pos.mpr hf₀)
  rw [hinv_f₀, smul_eq_mul] at hscale
  calc (∫ F : ℝ, g F * reflectedLogNormalPDF f₀ σ' s F)
      = ∫ y : ℝ, g ((s + f₀) - y) * reflectedLogNormalPDF f₀ σ' s ((s + f₀) - y) := hrefl
    _ = f₀ * ∫ x : ℝ, g ((s + f₀) - x * f₀) *
          reflectedLogNormalPDF f₀ σ' s ((s + f₀) - x * f₀) := by
        rw [← hscale, ← mul_assoc, mul_inv_cancel₀ hf₀.ne', one_mul]
    _ = ∫ x : ℝ, g (s + f₀ * (1 - x)) * TauCeti.Probability.logNormalPDFReal 0 v x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        have harg : (s + f₀) - x * f₀ = s + f₀ * (1 - x) := by ring
        rw [harg, reflectedLogNormalPDF_eq_inv_mul_logNormalPDFReal, hcoord x]
        have hf₀_ne : f₀ ≠ 0 := hf₀.ne'
        calc f₀ * (g (s + f₀ * (1 - x)) * (f₀⁻¹ * TauCeti.Probability.logNormalPDFReal 0 v x))
            = (f₀ * f₀⁻¹) *
                (g (s + f₀ * (1 - x)) * TauCeti.Probability.logNormalPDFReal 0 v x) := by ring
          _ = g (s + f₀ * (1 - x)) * TauCeti.Probability.logNormalPDFReal 0 v x := by
              rw [mul_inv_cancel₀ hf₀_ne, one_mul]
    _ = ∫ x : ℝ, (TauCeti.Probability.logNormalPDF 0 v x).toReal • g (s + f₀ * (1 - x)) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [TauCeti.Probability.toReal_logNormalPDF, smul_eq_mul, mul_comm]
    _ = ∫ x : ℝ, g (s + f₀ * (1 - x)) ∂TauCeti.Probability.logNormalMeasure 0 v := by
        rw [TauCeti.Probability.logNormalMeasure_eq_withDensity 0 hv,
          integral_withDensity_eq_integral_toReal_smul
            (TauCeti.Probability.measurable_logNormalPDF 0 v)
            (ae_of_all _ fun _ => by
              rw [TauCeti.Probability.logNormalPDF_eq_ofReal]
              exact ENNReal.ofReal_lt_top)]

/-- Unit normalization of the reflected/shifted log-normal density for $f_0 > 0$ and
$\sigma' > 0$. -/
theorem integral_reflectedLogNormalPDF
    {f₀ σ' : ℝ} (hf₀ : 0 < f₀) (hσ' : 0 < σ') (s : ℝ) :
    (∫ F : ℝ, reflectedLogNormalPDF f₀ σ' s F) = 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.logNormalMeasure 0 ⟨σ' ^ 2, sq_nonneg σ'⟩) :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMeasure 0 _
  have h := integral_mul_reflectedLogNormalPDF hf₀ hσ' s (fun _ => (1 : ℝ))
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
  rw [h, probReal_univ]

/-- Exact mean of the reflected/shifted log-normal distribution (line 681):
$\int_{-\infty}^{\infty} F \, p_{\mathrm{log}}(F \mid f_0, \sigma', s)\,dF =
s + f_0(1 - e^{\sigma'^2/2})$. -/
theorem integral_mul_id_reflectedLogNormalPDF
    {f₀ σ' : ℝ} (hf₀ : 0 < f₀) (hσ' : 0 < σ') (s : ℝ) :
    (∫ F : ℝ, F * reflectedLogNormalPDF f₀ σ' s F) =
      s + f₀ * (1 - Real.exp (σ' ^ 2 / 2)) := by
  set v : ℝ≥0 := ⟨σ' ^ 2, sq_nonneg σ'⟩
  set μ := TauCeti.Probability.logNormalMeasure 0 v
  have hint_id : Integrable (fun x : ℝ => x) μ := by
    simpa using TauCeti.Probability.integrable_pow_logNormalMeasure 0 v 1
  have hint_sub : Integrable (fun x : ℝ => (1 : ℝ) - x) μ :=
    (integrable_const (1 : ℝ)).sub hint_id
  rw [integral_mul_reflectedLogNormalPDF hf₀ hσ' s (fun F => F),
    integral_add (integrable_const s) (hint_sub.const_mul f₀),
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hint_id,
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    TauCeti.Probability.integral_id_logNormalMeasure, zero_add]
  rfl

/-- Exact variance of the reflected/shifted log-normal distribution:
$\int_{-\infty}^{\infty} (F - \mu_{\mathrm{log}})^2 p_{\mathrm{log}}(F \mid f_0, \sigma', s)\,dF =
f_0^2 (e^{\sigma'^2} - 1) e^{\sigma'^2}$. -/
theorem integral_sq_sub_mean_reflectedLogNormalPDF
    {f₀ σ' : ℝ} (hf₀ : 0 < f₀) (hσ' : 0 < σ') (s : ℝ) :
    (∫ F : ℝ, (F - (s + f₀ * (1 - Real.exp (σ' ^ 2 / 2)))) ^ 2 *
        reflectedLogNormalPDF f₀ σ' s F) =
      f₀ ^ 2 * (Real.exp (σ' ^ 2) - 1) * Real.exp (σ' ^ 2) := by
  set v : ℝ≥0 := ⟨σ' ^ 2, sq_nonneg σ'⟩
  set μ := TauCeti.Probability.logNormalMeasure 0 v
  set m₁ := Real.exp (σ' ^ 2 / 2)
  have hint1 : Integrable (fun x : ℝ => x) μ := by
    simpa using TauCeti.Probability.integrable_pow_logNormalMeasure 0 v 1
  have hint2 : Integrable (fun x : ℝ => x ^ 2) μ :=
    TauCeti.Probability.integrable_pow_logNormalMeasure 0 v 2
  have hexp_sq : m₁ ^ 2 = Real.exp (σ' ^ 2) := by
    dsimp [m₁]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [integral_mul_reflectedLogNormalPDF hf₀ hσ' s
    (fun F => (F - (s + f₀ * (1 - m₁))) ^ 2)]
  change ∫ x : ℝ, ((s + f₀ * (1 - x)) - (s + f₀ * (1 - m₁))) ^ 2 ∂μ = _
  have hfun : (fun x : ℝ => ((s + f₀ * (1 - x)) - (s + f₀ * (1 - m₁))) ^ 2) =
      fun x : ℝ => f₀ ^ 2 * (x ^ 2 - 2 * m₁ * x + m₁ ^ 2) := by
    ext x; ring
  rw [hfun, integral_const_mul,
    integral_add (f := fun x : ℝ => x ^ 2 - 2 * m₁ * x) (g := fun _ => m₁ ^ 2)
      (hint2.sub (hint1.const_mul (2 * m₁))) (integrable_const (m₁ ^ 2)),
    integral_sub (f := fun x : ℝ => x ^ 2) (g := fun x : ℝ => 2 * m₁ * x)
      hint2 (hint1.const_mul (2 * m₁)),
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul,
    TauCeti.Probability.integral_sq_logNormalMeasure,
    TauCeti.Probability.integral_id_logNormalMeasure]
  have hv1 : (2 : ℝ) * 0 + 2 * (v : ℝ) = 2 * σ' ^ 2 := by
    change 2 * 0 + 2 * σ' ^ 2 = 2 * σ' ^ 2; ring
  have hv2 : (0 : ℝ) + (v : ℝ) / 2 = σ' ^ 2 / 2 := by
    change 0 + σ' ^ 2 / 2 = σ' ^ 2 / 2; ring
  have hexp_two : Real.exp (2 * σ' ^ 2) = Real.exp (σ' ^ 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hv1, hv2]
  calc f₀ ^ 2 * (Real.exp (2 * σ' ^ 2) - 2 * m₁ * Real.exp (σ' ^ 2 / 2) + m₁ ^ 2)
      = f₀ ^ 2 * (Real.exp (2 * σ' ^ 2) - m₁ ^ 2) := by
        dsimp [m₁]
        ring
    _ = f₀ ^ 2 * (Real.exp (σ' ^ 2) - 1) * Real.exp (σ' ^ 2) := by
        rw [hexp_two, hexp_sq]
        ring

private noncomputable def logOneAddQuot (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.log (1 + t) / t

private lemma logOneAddQuot_mul {t : ℝ} (ht : -1 < t) :
    t * logOneAddQuot t = Real.log (1 + t) := by
  unfold logOneAddQuot
  split_ifs with h0
  · subst h0; simp
  · exact mul_div_cancel₀ _ h0

private lemma continuousAt_logOneAddQuot_zero : ContinuousAt logOneAddQuot 0 := by
  have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t)) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp (0 : ℝ) h1
  have hslope := hd.tendsto_slope_zero
  simp only [zero_add, smul_eq_mul, inv_mul_eq_div] at hslope
  rw [ContinuousAt, show logOneAddQuot 0 = 1 from ite_eq_left rfl, Metric.tendsto_nhds]
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hslope ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  by_cases ht0 : t = 0
  · subst ht0; simp [logOneAddQuot, hε]
  · simpa [logOneAddQuot, ht0] using hball ht0 ht

/-- **Gaussian limit of the reflected/shifted log-normal distribution (Section 6.2.2,
Eqs. (92)–(93))**: if $f_0(n) \to \infty$ and $f_0(n)\sigma'(n) \to \sqrt{\kappa_2}$ with
$f_0(n), \sigma'(n), \kappa_2 > 0$, then for every $F \in \mathbb{R}$,
$p_{\mathrm{log}}(F \mid f_0(n), \sigma'(n), \kappa_1) \to
\frac{1}{\sqrt{2\pi\kappa_2}}\exp\left(-\frac{(F - \kappa_1)^2}{2\kappa_2}\right)$. -/
theorem tendsto_reflectedLogNormalPDF_gaussian
    {f₀ σ' : ℕ → ℝ} {κ₁ κ₂ : ℝ}
    (hf₀_pos : ∀ n, 0 < f₀ n) (hσ'_pos : ∀ n, 0 < σ' n) (hκ₂ : 0 < κ₂)
    (hf₀_tendsto : Tendsto f₀ atTop atTop)
    (hprod_tendsto : Tendsto (fun n => f₀ n * σ' n) atTop (𝓝 (Real.sqrt κ₂)))
    (F : ℝ) :
    Tendsto (fun n => reflectedLogNormalPDF (f₀ n) (σ' n) κ₁ F) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi * κ₂))⁻¹ * Real.exp (-(F - κ₁) ^ 2 / (2 * κ₂)))) := by
  let u : ℕ → ℝ := fun n => (F - κ₁) / f₀ n
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => (f₀ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hf₀_tendsto
    simpa [u, div_eq_mul_inv] using hinv.const_mul (F - κ₁)
  have h1u_tendsto : Tendsto (fun n => 1 - u n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hu_tendsto
  have h1u_pos : ∀ᶠ n in atTop, 0 < 1 - u n :=
    h1u_tendsto.eventually (Ioi_mem_nhds zero_lt_one)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * κ₂) :=
    Real.sqrt_pos.mpr (by positivity)
  have hpref : Tendsto
      (fun n => (f₀ n * Real.sqrt (2 * Real.pi * σ' n ^ 2) * (1 - u n))⁻¹) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi * κ₂))⁻¹)) := by
    have hlim : Tendsto (fun n => Real.sqrt (2 * Real.pi) * (f₀ n * σ' n) * (1 - u n)) atTop
        (𝓝 (Real.sqrt (2 * Real.pi) * Real.sqrt κ₂ * 1)) :=
      ((hprod_tendsto.const_mul (Real.sqrt (2 * Real.pi))).mul h1u_tendsto)
    have hlim_eq : Real.sqrt (2 * Real.pi) * Real.sqrt κ₂ * 1 = Real.sqrt (2 * Real.pi * κ₂) := by
      rw [mul_one, ← Real.sqrt_mul (by positivity)]
    rw [hlim_eq] at hlim
    refine (hlim.inv₀ hsqrt_pos.ne').congr fun n => ?_
    congr 1
    have hsq : Real.sqrt (2 * Real.pi * σ' n ^ 2) = Real.sqrt (2 * Real.pi) * σ' n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hσ'_pos n).le]
    rw [hsq]
    ring
  have hquot_tendsto : Tendsto (fun n => logOneAddQuot (-u n)) atTop (𝓝 1) := by
    have hneg_u : Tendsto (fun n => -u n) atTop (𝓝 0) := by simpa using hu_tendsto.neg
    have hcont : Tendsto (fun n => logOneAddQuot (-u n)) atTop (𝓝 (logOneAddQuot 0)) :=
      continuousAt_logOneAddQuot_zero.tendsto.comp hneg_u
    simpa [logOneAddQuot] using hcont
  have hratio_tendsto : Tendsto
      (fun n => Real.log (1 - u n) / σ' n) atTop (𝓝 (-(F - κ₁) / Real.sqrt κ₂)) := by
    have hdiv_prod : Tendsto (fun n => -(F - κ₁) / (f₀ n * σ' n)) atTop
        (𝓝 (-(F - κ₁) / Real.sqrt κ₂)) :=
      tendsto_const_nhds.div hprod_tendsto (Real.sqrt_pos.mpr hκ₂).ne'
    have hmul := hdiv_prod.mul hquot_tendsto
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [h1u_pos] with n hn
    have hgt : -1 < -u n := by linarith
    have hlog : Real.log (1 - u n) = -u n * logOneAddQuot (-u n) := by
      simpa [sub_eq_add_neg] using (logOneAddQuot_mul hgt).symm
    rw [hlog]
    have hf₀_ne : f₀ n ≠ 0 := (hf₀_pos n).ne'
    have hσ'_ne : σ' n ≠ 0 := (hσ'_pos n).ne'
    dsimp [u]
    field_simp
  have hexp_arg : Tendsto
      (fun n => -(Real.log (1 - u n)) ^ 2 / (2 * σ' n ^ 2)) atTop
      (𝓝 (-(F - κ₁) ^ 2 / (2 * κ₂))) := by
    have hsq := (hratio_tendsto.pow 2).const_mul (-(1 / 2 : ℝ))
    have hlim_eq : -(1 / 2 : ℝ) * (-(F - κ₁) / Real.sqrt κ₂) ^ 2 = -(F - κ₁) ^ 2 / (2 * κ₂) := by
      rw [div_pow, Real.sq_sqrt hκ₂.le]
      ring
    rw [hlim_eq] at hsq
    refine hsq.congr fun n => ?_
    have hσ'_ne : σ' n ≠ 0 := (hσ'_pos n).ne'
    field_simp
  have hexp : Tendsto
      (fun n => Real.exp (-(Real.log (1 - u n)) ^ 2 / (2 * σ' n ^ 2))) atTop
      (𝓝 (Real.exp (-(F - κ₁) ^ 2 / (2 * κ₂)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
  refine (hpref.mul hexp).congr' ?_
  filter_upwards [h1u_pos] with n hn
  exact (reflectedLogNormalPDF_of_pos hn).symm

end ReflectedLogNormal

/-! ### 3. Fourth-Order Gram–Charlier / Hermite Expansion (Appendix C, Eqs. (110)–(113)) -/

section GramCharlier

/-- Physicists' Hermite polynomial $H_n(x) = (\sqrt{2})^n He_n(\sqrt{2} x)$, defined from
Mathlib's probabilists' Hermite polynomial `Polynomial.hermite n`. -/
noncomputable def physHermite (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (Real.sqrt 2 ^ n) *
    ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
      (Polynomial.C (Real.sqrt 2) * Polynomial.X)

/-- Evaluation formula relating `physHermite n` to `Polynomial.hermite n`:
$H_n(x) = (\sqrt{2})^n He_n(\sqrt{2} x)$. -/
theorem physHermite_eval (n : ℕ) (x : ℝ) :
    (physHermite n).eval x =
      Real.sqrt 2 ^ n * Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite n) := by
  simp [physHermite, Polynomial.eval_map, Polynomial.aeval_def]

/-- Three-term differential recurrence for physicists' Hermite polynomials:
$H_{n+1}(x) = 2 X H_n(x) - H_n'(x)$. -/
theorem physHermite_succ (n : ℕ) :
    physHermite (n + 1) =
      2 * Polynomial.X * physHermite n - Polynomial.derivative (physHermite n) := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  rw [physHermite_eval, Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X,
    physHermite_eval]
  have hderiv : Polynomial.derivative (physHermite n) =
      Polynomial.C (Real.sqrt 2 ^ (n + 1)) *
        ((Polynomial.derivative (Polynomial.hermite n)).map (algebraMap ℤ ℝ)).comp
          (Polynomial.C (Real.sqrt 2) * Polynomial.X) := by
    simp only [physHermite, Polynomial.derivative_comp, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
      ← Polynomial.derivative_map]
    rw [pow_succ, Polynomial.C_mul]
    ring
  rw [hderiv]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_map]
  have hsq2 : Real.sqrt 2 ^ (n + 1) * Real.sqrt 2 = 2 * Real.sqrt 2 ^ n := by
    rw [pow_succ]
    calc Real.sqrt 2 ^ n * Real.sqrt 2 * Real.sqrt 2
        = Real.sqrt 2 ^ n * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = Real.sqrt 2 ^ n * 2 := by rw [Real.mul_self_sqrt zero_le_two]
      _ = 2 * Real.sqrt 2 ^ n := by ring
  calc Real.sqrt 2 ^ (n + 1) *
        (Real.sqrt 2 * x * Polynomial.eval₂ (algebraMap ℤ ℝ) (Real.sqrt 2 * x)
          (Polynomial.hermite n) -
        Polynomial.eval₂ (algebraMap ℤ ℝ) (Real.sqrt 2 * x)
          (Polynomial.derivative (Polynomial.hermite n)))
      = (Real.sqrt 2 ^ (n + 1) * Real.sqrt 2) * x *
          Polynomial.eval₂ (algebraMap ℤ ℝ) (Real.sqrt 2 * x) (Polynomial.hermite n) -
        Real.sqrt 2 ^ (n + 1) *
          Polynomial.eval₂ (algebraMap ℤ ℝ) (Real.sqrt 2 * x)
            (Polynomial.derivative (Polynomial.hermite n)) := by ring
    _ = 2 * x * (Real.sqrt 2 ^ n *
          Polynomial.eval₂ (algebraMap ℤ ℝ) (Real.sqrt 2 * x) (Polynomial.hermite n)) -
        Real.sqrt 2 ^ (n + 1) *
          Polynomial.eval₂ (algebraMap ℤ ℝ) (Real.sqrt 2 * x)
            (Polynomial.derivative (Polynomial.hermite n)) := by rw [hsq2]; ring

/-- Explicit formula $H_0(x) = 1$. -/
@[simp]
theorem physHermite_zero : physHermite 0 = 1 := by
  apply Polynomial.funext
  intro x
  rw [physHermite_eval, Polynomial.hermite_zero, Polynomial.aeval_C, map_one,
    Polynomial.eval_one]
  ring

/-- Explicit formula $H_1(x) = 2x$. -/
@[simp]
theorem physHermite_one : physHermite 1 = 2 * Polynomial.X := by
  rw [physHermite_succ 0, physHermite_zero, Polynomial.derivative_one]
  ring

/-- Explicit formula $H_2(x) = 4x^2 - 2$. -/
theorem physHermite_two : physHermite 2 = 4 * Polynomial.X ^ 2 - 2 := by
  rw [physHermite_succ 1, physHermite_one, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
    Polynomial.derivative_X]
  ring

/-- Explicit formula $H_3(x) = 8x^3 - 12x$. -/
theorem physHermite_three : physHermite 3 = 8 * Polynomial.X ^ 3 - 12 * Polynomial.X := by
  rw [physHermite_succ 2, physHermite_two, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_ofNat, Polynomial.derivative_X_pow]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_mul, zero_add,
    Polynomial.C_ofNat]
  rw [Polynomial.derivative_ofNat]
  ring

/-- Explicit formula $H_4(x) = 16x^4 - 48x^2 + 12$. -/
theorem physHermite_four :
    physHermite 4 = 16 * Polynomial.X ^ 4 - 48 * Polynomial.X ^ 2 + 12 := by
  apply Polynomial.funext
  intro x
  rw [physHermite_succ 3, physHermite_three]
  simp
  ring

private lemma iteratedDeriv_comp_add_const (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedDeriv n (fun y => f (y + c)) x = iteratedDeriv n f (x + c) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun y => f (y + c)) = fun y => iteratedDeriv n f (y + c) :=
      funext ih
    rw [hfun, deriv_comp_add_const]

private lemma iteratedDeriv_eq_iterate_deriv (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n f x = deriv^[n] f x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ih]

/-- **Gaussian $n$-th derivative identity (Appendix C, Eqs. (112)–(113))**:
for $v > 0$,
$\frac{d^n}{dF^n} \exp\left(-\frac{(F - \mu)^2}{2v}\right) =
(-1)^n (\sqrt{2v})^{-n} H_n\left(\frac{F - \mu}{\sqrt{2v}}\right)
\exp\left(-\frac{(F - \mu)^2}{2v}\right)$. -/
theorem iteratedDeriv_gaussian_eq_physHermite
    (n : ℕ) {v : ℝ} (hv : 0 < v) (μ F : ℝ) :
    iteratedDeriv n (fun x => Real.exp (-(x - μ) ^ 2 / (2 * v))) F =
      (-1 : ℝ) ^ n * (Real.sqrt (2 * v)) ^ (-(n : ℤ)) *
        (physHermite n).eval ((F - μ) / Real.sqrt (2 * v)) *
        Real.exp (-(F - μ) ^ 2 / (2 * v)) := by
  let g : ℝ → ℝ := fun y => Real.exp (-(y ^ 2 / 2))
  let a : ℝ := (Real.sqrt v)⁻¹
  have hg_smooth : ContDiff ℝ n g := by
    unfold g
    fun_prop
  have hfun : (fun x => Real.exp (-(x - μ) ^ 2 / (2 * v))) =
      fun x => (fun y => g (a * y)) (x + (-μ)) := by
    ext x
    dsimp [g, a]
    congr 1
    rw [mul_pow, inv_pow, Real.sq_sqrt hv.le]
    field_simp
    ring
  rw [hfun, iteratedDeriv_comp_add_const n (fun y => g (a * y)) (-μ) F]
  have hcomp2 : iteratedDeriv n (fun y => g (a * y)) (F + (-μ)) =
      a ^ n * iteratedDeriv n g (a * (F + (-μ))) :=
    congrFun (iteratedDeriv_comp_const_mul hg_smooth a) (F + (-μ))
  rw [hcomp2, iteratedDeriv_eq_iterate_deriv]
  dsimp [g]
  rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  have harg : a * (F + (-μ)) = Real.sqrt 2 * ((F - μ) / Real.sqrt (2 * v)) := by
    dsimp [a]
    rw [Real.sqrt_mul zero_le_two]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hv' : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    field_simp
    ring
  have hexp :
      -((Real.sqrt 2 * ((F - μ) / Real.sqrt (2 * v))) ^ 2 / 2) = -(F - μ) ^ 2 / (2 * v) := by
    rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity : 0 ≤ 2 * v)]
    field_simp
  rw [harg, hexp, physHermite_eval]
  have hpow : a ^ n * (Real.sqrt 2)⁻¹ ^ n = (Real.sqrt (2 * v)) ^ (-(n : ℤ)) := by
    dsimp [a]
    rw [zpow_neg, zpow_natCast, Real.sqrt_mul zero_le_two, mul_pow, mul_inv, inv_pow, inv_pow]
    ring
  have h2 : Real.sqrt 2 ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr zero_lt_two).ne'
  calc a ^ n * ((-1 : ℝ) ^ n *
        Polynomial.aeval (Real.sqrt 2 * ((F - μ) / Real.sqrt (2 * v))) (Polynomial.hermite n) *
        Real.exp (-(F - μ) ^ 2 / (2 * v)))
      = (-1 : ℝ) ^ n * (a ^ n * (Real.sqrt 2)⁻¹ ^ n) *
          (Real.sqrt 2 ^ n *
            Polynomial.aeval (Real.sqrt 2 * ((F - μ) / Real.sqrt (2 * v)))
              (Polynomial.hermite n)) *
          Real.exp (-(F - μ) ^ 2 / (2 * v)) := by
        rw [inv_pow]
        field_simp
        rw [mul_assoc, ← mul_pow, one_div_mul_cancel (Real.sqrt_pos.mpr zero_lt_two).ne',
          one_pow, mul_one]
    _ = (-1 : ℝ) ^ n * (Real.sqrt (2 * v)) ^ (-(n : ℤ)) *
          (Real.sqrt 2 ^ n *
            Polynomial.aeval (Real.sqrt 2 * ((F - μ) / Real.sqrt (2 * v)))
              (Polynomial.hermite n)) *
          Real.exp (-(F - μ) ^ 2 / (2 * v)) := by rw [hpow]

/-- Fourth-order Gram–Charlier / cumulant approximation to the free energy distribution
(Appendix C, Eq. (113)):
$p_S^{(4)}(F) = \frac{1}{\sqrt{2\pi\kappa_2}}\exp\left(-\frac{(F-\kappa_1)^2}{2\kappa_2}\right)
\left(1 + \frac{\kappa_3}{3!\sqrt{2\kappa_2}^3}
H_3\!\left(\frac{F-\kappa_1}{\sqrt{2\kappa_2}}\right) + \frac{\kappa_4}{4!\sqrt{2\kappa_2}^4}
H_4\!\left(\frac{F-\kappa_1}{\sqrt{2\kappa_2}}\right)\right)$. -/
noncomputable def gramCharlierApprox4 (κ₁ κ₂ κ₃ κ₄ F : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * κ₂))⁻¹ * Real.exp (-(F - κ₁) ^ 2 / (2 * κ₂)) *
    (1 + κ₃ / (6 * Real.sqrt (2 * κ₂) ^ 3) *
          (physHermite 3).eval ((F - κ₁) / Real.sqrt (2 * κ₂)) +
        κ₄ / (24 * Real.sqrt (2 * κ₂) ^ 4) *
          (physHermite 4).eval ((F - κ₁) / Real.sqrt (2 * κ₂)))

/-- Equivalence of the fourth-order Gram–Charlier expansion (Eq. (113)) with the differential
operator formula $\left(1 + \frac{\kappa_3}{3!}(-\partial_F)^3 +
\frac{\kappa_4}{4!}(-\partial_F)^4\right)
\frac{1}{\sqrt{2\pi\kappa_2}}\exp\left(-\frac{(F - \kappa_1)^2}{2\kappa_2}\right)$
(Eq. (112)). -/
theorem gramCharlierApprox4_eq_iteratedDeriv
    {κ₂ : ℝ} (hκ₂ : 0 < κ₂) (κ₁ κ₃ κ₄ F : ℝ) :
    gramCharlierApprox4 κ₁ κ₂ κ₃ κ₄ F =
      (Real.sqrt (2 * Real.pi * κ₂))⁻¹ * Real.exp (-(F - κ₁) ^ 2 / (2 * κ₂)) +
        (κ₃ / 6) * (-1 : ℝ) ^ 3 *
          iteratedDeriv 3 (fun x => (Real.sqrt (2 * Real.pi * κ₂))⁻¹ *
            Real.exp (-(x - κ₁) ^ 2 / (2 * κ₂))) F +
        (κ₄ / 24) * (-1 : ℝ) ^ 4 *
          iteratedDeriv 4 (fun x => (Real.sqrt (2 * Real.pi * κ₂))⁻¹ *
            Real.exp (-(x - κ₁) ^ 2 / (2 * κ₂))) F := by
  have hz3 : Real.sqrt (2 * κ₂) ^ (-(3 : ℕ) : ℤ) = (Real.sqrt (2 * κ₂) ^ 3)⁻¹ :=
    zpow_neg (Real.sqrt (2 * κ₂)) 3
  have hz4 : Real.sqrt (2 * κ₂) ^ (-(4 : ℕ) : ℤ) = (Real.sqrt (2 * κ₂) ^ 4)⁻¹ :=
    zpow_neg (Real.sqrt (2 * κ₂)) 4
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_gaussian_eq_physHermite 3 hκ₂,
    iteratedDeriv_gaussian_eq_physHermite 4 hκ₂, hz3, hz4]
  dsimp [gramCharlierApprox4]
  norm_num
  ring

/-- Standardized form of `gramCharlierApprox4` in terms of $z = (F - \kappa_1)/\sqrt{\kappa_2}$
and the standardized cumulant ratios $\gamma_3 = \kappa_3 / \kappa_2^{3/2}$ and
$\gamma_4 = \kappa_4 / \kappa_2^2$:
$p_S^{(4)}(F) = \frac{1}{\sqrt{2\pi\kappa_2}} e^{-z^2/2}
\left(1 + \frac{\gamma_3}{6}(z^3 - 3z) + \frac{\gamma_4}{24}(z^4 - 6z^2 + 3)\right)$. -/
theorem gramCharlierApprox4_eq_standardized
    {κ₂ : ℝ} (hκ₂ : 0 < κ₂) (κ₁ κ₃ κ₄ F : ℝ) :
    let z := (F - κ₁) / Real.sqrt κ₂
    gramCharlierApprox4 κ₁ κ₂ κ₃ κ₄ F =
      (Real.sqrt (2 * Real.pi * κ₂))⁻¹ * Real.exp (-z ^ 2 / 2) *
        (1 + (κ₃ / Real.sqrt κ₂ ^ 3) / 6 * (z ^ 3 - 3 * z) +
          (κ₄ / κ₂ ^ 2) / 24 * (z ^ 4 - 6 * z ^ 2 + 3)) := by
  intro z
  dsimp [gramCharlierApprox4]
  rw [physHermite_three, physHermite_four]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hk : Real.sqrt κ₂ ≠ 0 := (Real.sqrt_pos.mpr hκ₂).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqk : Real.sqrt κ₂ ^ 2 = κ₂ := Real.sq_sqrt hκ₂.le
  have harg : (F - κ₁) / Real.sqrt (2 * κ₂) = z / Real.sqrt 2 := by
    dsimp [z]
    rw [Real.sqrt_mul zero_le_two]
    field_simp
  have hexp : -(F - κ₁) ^ 2 / (2 * κ₂) = -z ^ 2 / 2 := by
    dsimp [z]
    rw [div_pow, hsqk]
    ring
  rw [harg, hexp]
  have h2k : Real.sqrt (2 * κ₂) = Real.sqrt 2 * Real.sqrt κ₂ := Real.sqrt_mul zero_le_two κ₂
  rw [h2k]
  congr 1
  have hterm3 : κ₃ / (6 * (Real.sqrt 2 * Real.sqrt κ₂) ^ 3) *
      (8 * (z / Real.sqrt 2) ^ 3 - 12 * (z / Real.sqrt 2)) =
      (κ₃ / Real.sqrt κ₂ ^ 3) / 6 * (z ^ 3 - 3 * z) := by
    have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [hsq2]
    rw [mul_pow, div_pow, h2_3]
    field_simp
    rw [hsq2]
    ring
  have hterm4 : κ₄ / (24 * (Real.sqrt 2 * Real.sqrt κ₂) ^ 4) *
      (16 * (z / Real.sqrt 2) ^ 4 - 48 * (z / Real.sqrt 2) ^ 2 + 12) =
      (κ₄ / κ₂ ^ 2) / 24 * (z ^ 4 - 6 * z ^ 2 + 3) := by
    have h2_4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hsq2]; norm_num
    have hk_4 : Real.sqrt κ₂ ^ 4 = κ₂ ^ 2 := by
      calc Real.sqrt κ₂ ^ 4 = (Real.sqrt κ₂ ^ 2) ^ 2 := by ring
        _ = κ₂ ^ 2 := by rw [hsqk]
    rw [mul_pow, div_pow, div_pow, h2_4, hk_4]
    field_simp
    rw [hsq2]
    ring
  linarith

end GramCharlier

/-! ### 4. Discrete Similarity Measures (Section 7, Eqs. (94)–(96)) -/

section SimilarityMeasures

/-- Finite discrete measure on `Fin k` associated to a weight vector `p : Fin k → ℝ`:
$\mu_p = \sum_{i : \mathrm{Fin}\,k} \mathrm{ofReal}(p_i)\,\delta_i$. -/
noncomputable def discreteMeasure {k : ℕ} (p : Fin k → ℝ) : Measure (Fin k) :=
  Measure.sum fun i : Fin k => ENNReal.ofReal (p i) • Measure.dirac i

/-- Discrete Kullback–Leibler divergence $D(P \Vert Q)$ on finite weight vectors
`p q : Fin k → ℝ` (Section 7, Eq. (95)), valued in `ℝ≥0∞` (including the finite-measure mass
correction $\sum q_i - \sum p_i$, which vanishes on probability vectors, and equal to $\top$ when
$p_i > 0$ at an index where $q_i = 0$). -/
noncomputable def discreteKLDiv {k : ℕ} (p q : Fin k → ℝ) : ℝ≥0∞ := by
  classical
  exact if ∀ i, q i = 0 → p i = 0 then
    ENNReal.ofReal
      ((∑ i : Fin k, p i * Real.log (p i / q i)) + (∑ i : Fin k, q i) - (∑ i : Fin k, p i))
  else ⊤

/-- Discrete Jensen–Shannon divergence (Section 7, Eq. (94)):
$\mathrm{JSD}(P \Vert Q) = \frac{1}{2}\sum_{i=1}^k \left(p_i \ln\frac{p_i}{m_i} +
q_i \ln\frac{q_i}{m_i}\right)$ with $m_i = \frac{1}{2}(p_i + q_i)$. -/
noncomputable def discreteJSD {k : ℕ} (p q : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin k,
    (p i * Real.log (p i / ((1 / 2 : ℝ) * (p i + q i))) +
      q i * Real.log (q i / ((1 / 2 : ℝ) * (p i + q i))))

/-- Discrete Hellinger distance (Section 7, Eq. (96)):
$H(P, Q) = \frac{1}{\sqrt{2}} \sqrt{\sum_{i=1}^k (\sqrt{p_i} - \sqrt{q_i})^2}$. -/
noncomputable def discreteHellinger {k : ℕ} (p q : Fin k → ℝ) : ℝ :=
  (1 / Real.sqrt 2) * Real.sqrt (∑ i : Fin k, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2)

/-- Singleton mass of `discreteMeasure p` at `i : Fin k`. -/
@[simp]
theorem discreteMeasure_apply_singleton {k : ℕ} (p : Fin k → ℝ) (i : Fin k) :
    discreteMeasure p {i} = ENNReal.ofReal (p i) := by
  rw [discreteMeasure, Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton i), smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Real singleton mass of `discreteMeasure p` at `i : Fin k` for non-negative weights. -/
@[simp]
theorem discreteMeasure_real_singleton {k : ℕ} {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Fin k) :
    (discreteMeasure p).real {i} = p i := by
  rw [measureReal_def, discreteMeasure_apply_singleton, ENNReal.toReal_ofReal (hp i)]

/-- Total mass of `discreteMeasure p` for non-negative weights. -/
theorem discreteMeasure_univ {k : ℕ} {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) :
    discreteMeasure p Set.univ = ENNReal.ofReal (∑ i : Fin k, p i) := by
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp only [discreteMeasure_apply_singleton]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)]

/-- Real total mass of `discreteMeasure p` for non-negative weights. -/
theorem discreteMeasure_real_univ {k : ℕ} {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (discreteMeasure p).real Set.univ = ∑ i : Fin k, p i := by
  rw [measureReal_def, discreteMeasure_univ hp,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hp i)]

/-- `discreteMeasure p` is always a finite measure on `Fin k`. -/
instance isFiniteMeasure_discreteMeasure {k : ℕ} (p : Fin k → ℝ) :
    IsFiniteMeasure (discreteMeasure p) :=
  ⟨by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    exact ENNReal.sum_lt_top.mpr fun i _ => by simp⟩

/-- When `p` is a probability vector, `discreteMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_discreteMeasure {k : ℕ} {p : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i : Fin k, p i = 1) :
    IsProbabilityMeasure (discreteMeasure p) :=
  ⟨by rw [discreteMeasure_univ hp, hp1, ENNReal.ofReal_one]⟩

/-- Injectivity of `discreteMeasure` on non-negative weight vectors. -/
theorem discreteMeasure_injective {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : discreteMeasure p = discreteMeasure q) : p = q := by
  ext i
  rw [← discreteMeasure_real_singleton hp i, ← discreteMeasure_real_singleton hq i, h]

/-- Midpoint linear combination of `discreteMeasure p` and `discreteMeasure q` equals the
discrete measure of the componentwise midpoint `(p + q) / 2`. -/
theorem half_smul_discreteMeasure_add {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (2⁻¹ : ℝ≥0) • discreteMeasure p + (2⁻¹ : ℝ≥0) • discreteMeasure q =
      discreteMeasure (fun i => (1 / 2 : ℝ) * (p i + q i)) := by
  refine Measure.ext_of_singleton fun i => ?_
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    discreteMeasure_apply_singleton]
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]
    norm_num
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hp i)) (mul_nonneg (by norm_num) (hq i))]
  congr 1
  ring

private lemma discreteMeasure_ac_of_support {k : ℕ} {p q : Fin k → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hsupp : ∀ i, q i = 0 → p i = 0) :
    discreteMeasure p ≪ discreteMeasure q := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hqi_meas : discreteMeasure q {i} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hi)) hs
  rw [discreteMeasure_apply_singleton, ENNReal.ofReal_eq_zero] at hqi_meas
  have hqi0 : q i = 0 := le_antisymm hqi_meas (hq i)
  rw [discreteMeasure_apply_singleton, hsupp i hqi0, ENNReal.ofReal_zero]

private lemma integrable_of_fintype {k : ℕ} (μ : Measure (Fin k)) [IsFiniteMeasure μ]
    (f : Fin k → ℝ) : Integrable f μ := by
  refine ⟨Measurable.aestronglyMeasurable (measurable_of_countable f), ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  let M : ℝ := ∑ i : Fin k, ‖f i‖
  have hle : ∀ i : Fin k, ENNReal.ofReal ‖f i‖ ≤ ENNReal.ofReal M := fun i =>
    ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i))
  calc (∫⁻ i, ENNReal.ofReal ‖f i‖ ∂μ)
      ≤ ∫⁻ _, ENNReal.ofReal M ∂μ := lintegral_mono hle
    _ = ENNReal.ofReal M * μ Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

private lemma integral_llr_discreteMeasure_eq {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsupp : ∀ i, q i = 0 → p i = 0) :
    (∫ x, llr (discreteMeasure p) (discreteMeasure q) x ∂discreteMeasure p) =
      ∑ i : Fin k, p i * Real.log (p i / q i) := by
  rw [integral_fintype]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, discreteMeasure_real_singleton hp]
    by_cases hqi : q i = 0
    · simp [hqi, hsupp i hqi]
    · have hq_meas : discreteMeasure q {i} ≠ 0 := by
        rw [discreteMeasure_apply_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact lt_of_le_of_ne (hq i) (Ne.symm hqi)
      rw [Measure.llr_eq_log_real_div_real_singleton (discreteMeasure p) (discreteMeasure q) i
        hq_meas (measure_ne_top _ _), discreteMeasure_real_singleton hp,
        discreteMeasure_real_singleton hq]
  · exact integrable_of_fintype _ _

/-- **Exact equivalence between `discreteKLDiv` and `InformationTheory.klDiv` (Eq. (95))**:
for all non-negative weight vectors `p q : Fin k → ℝ`,
`discreteKLDiv p q = InformationTheory.klDiv (discreteMeasure p) (discreteMeasure q)`. -/
theorem discreteKLDiv_eq_klDiv {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    discreteKLDiv p q = InformationTheory.klDiv (discreteMeasure p) (discreteMeasure q) := by
  classical
  unfold discreteKLDiv
  split_ifs with hsupp
  · have hac := discreteMeasure_ac_of_support hq hsupp
    have hint :=
      integrable_of_fintype (discreteMeasure p) (llr (discreteMeasure p) (discreteMeasure q))
    rw [InformationTheory.klDiv_of_ac_of_integrable hac hint,
      integral_llr_discreteMeasure_eq hp hq hsupp,
      discreteMeasure_real_univ hq, discreteMeasure_real_univ hp]
  · push Not at hsupp
    obtain ⟨i, hqi0, hpi0⟩ := hsupp
    have hnot_ac : ¬ discreteMeasure p ≪ discreteMeasure q := by
      intro hac
      have hq0 : discreteMeasure q {i} = 0 := by
        rw [discreteMeasure_apply_singleton, hqi0, ENNReal.ofReal_zero]
      have hp0 := hac hq0
      rw [discreteMeasure_apply_singleton, ENNReal.ofReal_eq_zero] at hp0
      exact hpi0 (le_antisymm hp0 (hp i))
    exact (InformationTheory.klDiv_of_not_ac hnot_ac).symm

/-- Simplification of `discreteKLDiv` on probability vectors (`∑ i, p i = 1`, `∑ i, q i = 1`),
where the finite-measure mass correction vanishes identically (Eq. (95)). -/
theorem discreteKLDiv_of_sum_eq_one {k : ℕ} {p q : Fin k → ℝ}
    (hp1 : ∑ i : Fin k, p i = 1) (hq1 : ∑ i : Fin k, q i = 1) :
    discreteKLDiv p q = by
      classical
      exact if ∀ i, q i = 0 → p i = 0 then
        ENNReal.ofReal (∑ i : Fin k, p i * Real.log (p i / q i))
      else ⊤ := by
  classical
  unfold discreteKLDiv
  split_ifs with hsupp
  · rw [hp1, hq1, add_sub_cancel_right]
  · rfl

private lemma discreteKL_term_nonneg {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsupp : ∀ i, q i = 0 → p i = 0) :
    0 ≤ (∑ i : Fin k, p i * Real.log (p i / q i)) + (∑ i : Fin k, q i) - (∑ i : Fin k, p i) := by
  have hint :=
    integrable_of_fintype (discreteMeasure p) (llr (discreteMeasure p) (discreteMeasure q))
  have h := InformationTheory.integral_llr_add_sub_measure_univ_nonneg
    (discreteMeasure_ac_of_support hq hsupp) hint
  rwa [integral_llr_discreteMeasure_eq hp hq hsupp,
    discreteMeasure_real_univ hq, discreteMeasure_real_univ hp] at h

/-- **Exact equivalence between `discreteJSD` and `InformationTheory.jensenShannonDiv` (Eq. (94))**:
for all non-negative weight vectors `p q : Fin k → ℝ`,
`ENNReal.ofReal (discreteJSD p q) =
InformationTheory.jensenShannonDiv (discreteMeasure p) (discreteMeasure q)`. -/
theorem ofReal_discreteJSD_eq_jensenShannonDiv {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ENNReal.ofReal (discreteJSD p q) =
      InformationTheory.jensenShannonDiv (discreteMeasure p) (discreteMeasure q) := by
  classical
  let m : Fin k → ℝ := fun i => (1 / 2 : ℝ) * (p i + q i)
  have hm_nonneg : ∀ i, 0 ≤ m i := fun i => mul_nonneg (by norm_num) (add_nonneg (hp i) (hq i))
  have hm_supp_p : ∀ i, m i = 0 → p i = 0 := fun i hmi => by
    have hsum : p i + q i = 0 := by
      dsimp [m] at hmi
      linarith
    linarith [hp i, hq i]
  have hm_supp_q : ∀ i, m i = 0 → q i = 0 := fun i hmi => by
    have hsum : p i + q i = 0 := by
      dsimp [m] at hmi
      linarith
    linarith [hp i, hq i]
  rw [InformationTheory.jensenShannonDiv_def, half_smul_discreteMeasure_add hp hq,
    ← discreteKLDiv_eq_klDiv hp hm_nonneg, ← discreteKLDiv_eq_klDiv hq hm_nonneg]
  unfold discreteKLDiv
  rw [ite_eq_left hm_supp_p, ite_eq_left hm_supp_q]
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]
    norm_num
  have hnonneg1 := discreteKL_term_nonneg hp hm_nonneg hm_supp_p
  have hnonneg2 := discreteKL_term_nonneg hq hm_nonneg hm_supp_q
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hnonneg1) (mul_nonneg (by norm_num) hnonneg2)]
  congr 1
  have hmass : (∑ i : Fin k, m i) = (1 / 2 : ℝ) * ((∑ i : Fin k, p i) + (∑ i : Fin k, q i)) := by
    simp only [m, ← Finset.mul_sum, Finset.sum_add_distrib]
  dsimp [discreteJSD]
  rw [Finset.sum_add_distrib]
  change (1 / 2 : ℝ) * ((∑ i : Fin k, p i * Real.log (p i / m i)) +
      (∑ i : Fin k, q i * Real.log (q i / m i))) =
    (1 / 2 : ℝ) * ((∑ i : Fin k, p i * Real.log (p i / m i)) +
      (∑ i : Fin k, m i) - (∑ i : Fin k, p i)) +
    (1 / 2 : ℝ) * ((∑ i : Fin k, q i * Real.log (q i / m i)) +
      (∑ i : Fin k, m i) - (∑ i : Fin k, q i))
  linarith

/-- Non-negativity of discrete Jensen–Shannon divergence for non-negative weight vectors. -/
theorem discreteJSD_nonneg {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) : 0 ≤ discreteJSD p q := by
  let m : Fin k → ℝ := fun i => (1 / 2 : ℝ) * (p i + q i)
  have hm_nonneg : ∀ i, 0 ≤ m i := fun i => mul_nonneg (by norm_num) (add_nonneg (hp i) (hq i))
  have hm_supp_p : ∀ i, m i = 0 → p i = 0 := fun i hmi => by
    have hsum : p i + q i = 0 := by dsimp [m] at hmi; linarith
    linarith [hp i, hq i]
  have hm_supp_q : ∀ i, m i = 0 → q i = 0 := fun i hmi => by
    have hsum : p i + q i = 0 := by dsimp [m] at hmi; linarith
    linarith [hp i, hq i]
  have hnonneg1 := discreteKL_term_nonneg hp hm_nonneg hm_supp_p
  have hnonneg2 := discreteKL_term_nonneg hq hm_nonneg hm_supp_q
  have hmass : (∑ i : Fin k, m i) = (1 / 2 : ℝ) * ((∑ i : Fin k, p i) + (∑ i : Fin k, q i)) := by
    simp only [m, ← Finset.mul_sum, Finset.sum_add_distrib]
  dsimp [discreteJSD]
  rw [Finset.sum_add_distrib]
  change 0 ≤ (1 / 2 : ℝ) * ((∑ i : Fin k, p i * Real.log (p i / m i)) +
      (∑ i : Fin k, q i * Real.log (q i / m i)))
  linarith

/-- Real-valued form of `ofReal_discreteJSD_eq_jensenShannonDiv` for non-negative weight vectors. -/
theorem discreteJSD_eq_toReal_jensenShannonDiv {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    discreteJSD p q =
      (InformationTheory.jensenShannonDiv (discreteMeasure p) (discreteMeasure q)).toReal := by
  have h := congrArg ENNReal.toReal (ofReal_discreteJSD_eq_jensenShannonDiv hp hq)
  rwa [ENNReal.toReal_ofReal (discreteJSD_nonneg hp hq)] at h

private lemma discreteMeasure_ac_count {k : ℕ} (p : Fin k → ℝ) :
    discreteMeasure p ≪ Measure.count := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  have hemp : s = ∅ := by simpa using hs
  simp [hemp]

/-- **Exact equivalence between `discreteHellinger` and `InformationTheory.hellingerSq`
(Eq. (96))**: for all non-negative weight vectors `p q : Fin k → ℝ`,
`discreteHellinger p q =
Real.sqrt ((1 / 2) * InformationTheory.hellingerSq (discreteMeasure p) (discreteMeasure q))`. -/
theorem discreteHellinger_eq_sqrt_half_hellingerSq {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    discreteHellinger p q =
      Real.sqrt
        ((1 / 2) * InformationTheory.hellingerSq (discreteMeasure p) (discreteMeasure q)) := by
  have hcount_fin : IsFiniteMeasure (Measure.count : Measure (Fin k)) :=
    ⟨by simp [Measure.count_apply]⟩
  have hhell : InformationTheory.hellingerSq (discreteMeasure p) (discreteMeasure q) =
      ∑ i : Fin k, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := by
    rw [InformationTheory.hellingerSq_eq_integral_of_ac
        (discreteMeasure_ac_count p) (discreteMeasure_ac_count q),
      integral_fintype]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hcount_i : (Measure.count : Measure (Fin k)) {i} = 1 := by simp
      have hcount_real : (Measure.count : Measure (Fin k)).real {i} = 1 := by
        simp [measureReal_def]
      rw [hcount_real, one_smul,
        Measure.rnDeriv_eq_measure_singleton_div (by simp [hcount_i]) (by simp [hcount_i]),
        Measure.rnDeriv_eq_measure_singleton_div (by simp [hcount_i]) (by simp [hcount_i]),
        hcount_i, div_one, div_one, discreteMeasure_apply_singleton,
        discreteMeasure_apply_singleton, ENNReal.toReal_ofReal (hp i),
        ENNReal.toReal_ofReal (hq i)]
    · exact integrable_of_fintype _ _
  rw [hhell, discreteHellinger, Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one,
    Real.sqrt_one]

/-- Non-negativity of discrete Hellinger distance. -/
theorem discreteHellinger_nonneg {k : ℕ} (p q : Fin k → ℝ) : 0 ≤ discreteHellinger p q :=
  mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- Symmetry of discrete Jensen–Shannon divergence:
$\mathrm{JSD}(P \Vert Q) = \mathrm{JSD}(Q \Vert P)$. -/
theorem discreteJSD_comm {k : ℕ} (p q : Fin k → ℝ) : discreteJSD p q = discreteJSD q p := by
  dsimp [discreteJSD]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm (p i) (q i), add_comm]

/-- Symmetry of discrete Hellinger distance: $H(P, Q) = H(Q, P)$. -/
theorem discreteHellinger_comm {k : ℕ} (p q : Fin k → ℝ) :
    discreteHellinger p q = discreteHellinger q p := by
  dsimp [discreteHellinger]
  congr 2
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Identity of indiscernibles for discrete KL divergence on probability vectors (line 710):
$D(P \Vert Q) = 0 \iff P = Q$. -/
theorem discreteKLDiv_eq_zero_iff {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    discreteKLDiv p q = 0 ↔ p = q := by
  rw [discreteKLDiv_eq_klDiv hp hq, InformationTheory.klDiv_eq_zero_iff]
  exact ⟨discreteMeasure_injective hp hq, fun h => h ▸ rfl⟩

/-- Identity of indiscernibles for discrete Jensen–Shannon divergence (line 710):
$\mathrm{JSD}(P \Vert Q) = 0 \iff P = Q$. -/
theorem discreteJSD_eq_zero_iff {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    discreteJSD p q = 0 ↔ p = q := by
  have hiff : ENNReal.ofReal (discreteJSD p q) = 0 ↔ p = q := by
    rw [ofReal_discreteJSD_eq_jensenShannonDiv hp hq,
      InformationTheory.jensenShannonDiv_eq_zero_iff]
    exact ⟨discreteMeasure_injective hp hq, fun h => h ▸ rfl⟩
  rw [ENNReal.ofReal_eq_zero] at hiff
  exact ⟨fun h0 => hiff.mp (le_of_eq h0),
    fun hpq => le_antisymm (hiff.mpr hpq) (discreteJSD_nonneg hp hq)⟩

/-- Identity of indiscernibles for discrete Hellinger distance (line 710):
$H(P, Q) = 0 \iff P = Q$. -/
theorem discreteHellinger_eq_zero_iff {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    discreteHellinger p q = 0 ↔ p = q := by
  rw [discreteHellinger_eq_sqrt_half_hellingerSq hp hq,
    Real.sqrt_eq_zero (mul_nonneg (by norm_num) (InformationTheory.hellingerSq_nonneg _ _)),
    mul_eq_zero, or_iff_right (by norm_num), InformationTheory.hellingerSq_eq_zero_iff]
  exact ⟨discreteMeasure_injective hp hq, fun h => h ▸ rfl⟩

/-- **Universal $\ln 2$ upper bound on discrete Jensen–Shannon divergence (line 710)**:
for any probability vectors $p, q : \mathrm{Fin}\,k \to \mathbb{R}$,
$\mathrm{JSD}(P \Vert Q) \le \ln 2$. -/
theorem discreteJSD_le_log_two {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i : Fin k, p i = 1) (hq1 : ∑ i : Fin k, q i = 1) :
    discreteJSD p q ≤ Real.log 2 := by
  have : IsProbabilityMeasure (discreteMeasure p) := isProbabilityMeasure_discreteMeasure hp hp1
  have : IsProbabilityMeasure (discreteMeasure q) := isProbabilityMeasure_discreteMeasure hq hq1
  have hle : ENNReal.ofReal (discreteJSD p q) ≤ ENNReal.ofReal (Real.log 2) := by
    rw [ofReal_discreteJSD_eq_jensenShannonDiv hp hq]
    exact InformationTheory.jensenShannonDiv_le_ofReal_log_two
  exact (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg (by norm_num))).mp hle

/-- **Universal unit upper bound on discrete Hellinger distance (line 710)**:
for any probability vectors $p, q : \mathrm{Fin}\,k \to \mathbb{R}$,
$H(P, Q) \le 1$. -/
theorem discreteHellinger_le_one {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i : Fin k, p i = 1) (hq1 : ∑ i : Fin k, q i = 1) :
    discreteHellinger p q ≤ 1 := by
  have : IsProbabilityMeasure (discreteMeasure p) := isProbabilityMeasure_discreteMeasure hp hp1
  have : IsProbabilityMeasure (discreteMeasure q) := isProbabilityMeasure_discreteMeasure hq hq1
  rw [discreteHellinger_eq_sqrt_half_hellingerSq hp hq]
  have hle : (1 / 2 : ℝ) *
      InformationTheory.hellingerSq (discreteMeasure p) (discreteMeasure q) ≤ 1 := by
    linarith [InformationTheory.hellingerSq_le_two
      (μ := discreteMeasure p) (ν := discreteMeasure q)]
  simpa using Real.sqrt_le_sqrt hle

/-- Unboundedness of discrete KL divergence on probability vectors (line 710):
for every $B \in \mathbb{R}$, there exist probability vectors
$p, q : \mathrm{Fin}\,2 \to \mathbb{R}$ with $D(P \Vert Q) > B$. -/
theorem exists_discreteKLDiv_gt (B : ℝ) :
    ∃ p q : Fin 2 → ℝ,
      (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      (∑ i : Fin 2, p i = 1) ∧ (∑ i : Fin 2, q i = 1) ∧
      ENNReal.ofReal B < discreteKLDiv p q := by
  refine ⟨![1, 0], ![0, 1], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · have hnot :
        ¬ ∀ i : Fin 2, (![(0 : ℝ), 1] : Fin 2 → ℝ) i = 0 → (![(1 : ℝ), 0]) i = 0 := by
      intro h
      have := h 0 (by simp)
      simp at this
    rw [discreteKLDiv_of_sum_eq_one (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two]),
      ite_eq_right hnot]
    exact ENNReal.ofReal_lt_top

end SimilarityMeasures

end Papers.arxiv_2312_13231
