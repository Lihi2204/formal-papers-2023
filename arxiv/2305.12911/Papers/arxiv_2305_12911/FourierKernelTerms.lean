module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_12911.FourierTransform

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Layer, Double-Layer, and Initial-Condition Kernel Integrals

Formalization under standard Lean axioms of the single-layer, double-layer, and initial-condition
integral terms, their explicit integral and causal Volterra convolution forms, kernel bounds, and
the additive three-piece decomposition of `fitHomogSolution`.

## Main declarations

* `Papers.arxiv_2305_12911.fitSingleLayerTerm`,
  `Papers.arxiv_2305_12911.fitDoubleLayerTerm`,
  `Papers.arxiv_2305_12911.fitInitialTerm`,
  `Papers.arxiv_2305_12911.homogIntegralRep`: single-layer, double-layer, initial-condition, and
  combined homogeneous integral representations, with `_def`, `@[simp]`, `_eq_explicit_integral`,
  and `_eq_posConvolution` lemmas.
* `Papers.arxiv_2305_12911.fitHomogPiece1`, `Papers.arxiv_2305_12911.fitHomogPiece2`,
  `Papers.arxiv_2305_12911.fitHomogPiece3`,
  `Papers.arxiv_2305_12911.fitHomogSolution_eq_add_pieces`: decomposition of `fitHomogSolution`
  into its three frequency-domain pieces.

## Source correspondence

* Compiled `template.tex`, Section 3 (`\label{sec:3}`, eqs. 14--17),
  `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Filter MeasureTheory Set Topology
open scoped FourierTransform Interval

/-- Single-layer boundary-flux convolution integral `I₁(x, t)` in the FIT representation. -/
def fitSingleLayerTerm (a b l₁ l₂ : ℝ) (ux_l1 ux_l2 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ eta in (0 : ℝ)..t,
    (ux_l2 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (l₂ - x) eta -
      ux_l1 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (x - l₁) eta)

/-- Unfolding lemma for `fitSingleLayerTerm`. -/
theorem fitSingleLayerTerm_def (a b l₁ l₂ : ℝ) (ux_l1 ux_l2 : ℝ → ℝ) (x t : ℝ) :
    fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t =
      ∫ eta in (0 : ℝ)..t,
        (ux_l2 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (l₂ - x) eta -
          ux_l1 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (x - l₁) eta) :=
  rfl

@[simp]
theorem fitSingleLayerTerm_zero (a b l₁ l₂ : ℝ) (ux_l1 ux_l2 : ℝ → ℝ) (x : ℝ) :
    fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x 0 = 0 := by
  simp [fitSingleLayerTerm_def]

@[simp]
theorem fitSingleLayerTerm_zero_left (b l₁ l₂ : ℝ) (ux_l1 ux_l2 : ℝ → ℝ) (x t : ℝ) :
    fitSingleLayerTerm 0 b l₁ l₂ ux_l1 ux_l2 x t = 0 := by
  simp [fitSingleLayerTerm_def]

/-- Double-layer boundary-trace convolution integral `I₂(x, t)` in the FIT representation. -/
def fitDoubleLayerTerm (a b l₁ l₂ : ℝ) (u_l1 u_l2 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ eta in (0 : ℝ)..t,
    (u_l2 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta +
      u_l1 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (x - l₁) eta)

/-- Unfolding lemma for `fitDoubleLayerTerm`. -/
theorem fitDoubleLayerTerm_def (a b l₁ l₂ : ℝ) (u_l1 u_l2 : ℝ → ℝ) (x t : ℝ) :
    fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t =
      ∫ eta in (0 : ℝ)..t,
        (u_l2 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta +
          u_l1 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (x - l₁) eta) :=
  rfl

@[simp]
theorem fitDoubleLayerTerm_zero (a b l₁ l₂ : ℝ) (u_l1 u_l2 : ℝ → ℝ) (x : ℝ) :
    fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x 0 = 0 := by
  simp [fitDoubleLayerTerm_def]

@[simp]
theorem fitDoubleLayerTerm_zero_left (b l₁ l₂ : ℝ) (u_l1 u_l2 : ℝ → ℝ) (x t : ℝ) :
    fitDoubleLayerTerm 0 b l₁ l₂ u_l1 u_l2 x t = 0 := by
  simp [fitDoubleLayerTerm_def]

/-- Initial-condition Gaussian integral `I₃(x, t)` in the FIT representation. -/
def fitInitialTerm (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
    ∫ xi in l₁..l₂, φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t))

/-- Unfolding lemma for `fitInitialTerm`. -/
theorem fitInitialTerm_def (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (x t : ℝ) :
    fitInitialTerm a b l₁ l₂ φ x t =
      (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
        ∫ xi in l₁..l₂, φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t)) :=
  rfl

@[simp]
theorem fitInitialTerm_zero_left (b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (x t : ℝ) :
    fitInitialTerm 0 b l₁ l₂ φ x t = 0 := by
  simp [fitInitialTerm_def]

@[simp]
theorem fitInitialTerm_of_nonpos (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    fitInitialTerm a b l₁ l₂ φ x t = 0 := by
  simp [fitInitialTerm_def,
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht)]

theorem fitInitialTerm_zero_right (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    fitInitialTerm a b l₁ l₂ φ x 0 = 0 :=
  fitInitialTerm_of_nonpos a b l₁ l₂ φ x le_rfl

@[simp]
theorem fitInitialTerm_self (a b l : ℝ) (φ : ℝ → ℝ) (x t : ℝ) :
    fitInitialTerm a b l l φ x t = 0 := by
  simp [fitInitialTerm_def]

/-- Full integral representation `u₁(x, t) = I₁(x, t) + I₂(x, t) + I₃(x, t)` for the homogeneous
reaction--diffusion equation. -/
def homogIntegralRep (a b l₁ l₂ : ℝ) (φ u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t +
    fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t +
    fitInitialTerm a b l₁ l₂ φ x t

/-- Unfolding lemma for `homogIntegralRep`. -/
theorem homogIntegralRep_def (a b l₁ l₂ : ℝ) (φ u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ)
    (x t : ℝ) :
    homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t =
      fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t +
        fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t +
        fitInitialTerm a b l₁ l₂ φ x t :=
  rfl

/-- Pointwise bound on `heatSingleLayerKernel` on `(0, t]`. -/
theorem abs_heatSingleLayerKernel_le {a b c eta t : ℝ}
    (ha : 0 < a) (heta : 0 < eta) (ht : eta ≤ t) :
    |LaplaceTransform.heatSingleLayerKernel a b c eta| ≤
      (a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * t) * eta ^ (-1 / 2 : ℝ) := by
  rw [LaplaceTransform.heatSingleLayerKernel_def, abs_of_nonneg (by positivity)]
  have hexp1 : Real.exp (-b * eta - c ^ 2 / (4 * a ^ 2 * eta)) ≤ Real.exp (-b * eta) :=
    Real.exp_le_exp.mpr (sub_le_self _ (by positivity))
  have hexp2 : Real.exp (-b * eta) ≤ Real.exp (|b| * t) := by
    refine Real.exp_le_exp.mpr ?_
    calc -b * eta ≤ |-b * eta| := le_abs_self _
      _ = |b| * eta := by rw [abs_mul, abs_neg, abs_of_pos heta]
      _ ≤ |b| * t := mul_le_mul_of_nonneg_left ht (abs_nonneg b)
  have hsqrt : a / (2 * Real.sqrt (Real.pi * eta)) =
      (a / (2 * Real.sqrt Real.pi)) * eta ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_mul Real.pi_pos.le eta, Real.sqrt_eq_rpow eta,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg heta.le]
    ring
  rw [hsqrt]
  calc (a / (2 * Real.sqrt Real.pi)) * eta ^ (-1 / 2 : ℝ) *
        Real.exp (-b * eta - c ^ 2 / (4 * a ^ 2 * eta))
      ≤ (a / (2 * Real.sqrt Real.pi)) * eta ^ (-1 / 2 : ℝ) * Real.exp (|b| * t) :=
        mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity)
    _ = (a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * t) * eta ^ (-1 / 2 : ℝ) := by ring

private lemma rpow_three_mul_exp_neg_sq_le {w : ℝ} (hw : 0 ≤ w) :
    w ^ 3 * Real.exp (-w ^ 2) ≤ 4 := by
  have hexp : w ^ 4 ≤ 4 * Real.exp (w ^ 2) := by
    have h1 : w ^ 2 / 2 ≤ Real.exp (w ^ 2 / 2) := by linarith [Real.add_one_le_exp (w ^ 2 / 2)]
    have h2 : (w ^ 2 / 2) ^ 2 ≤ (Real.exp (w ^ 2 / 2)) ^ 2 :=
      sq_le_sq' (by linarith [sq_nonneg w]) h1
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (w ^ 2 / 2) = w ^ 2 by ring] at h2
    linarith
  have hw3 : w ^ 3 ≤ 4 * Real.exp (w ^ 2) := by
    rcases le_total w 1 with hw1 | hw1
    · calc w ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hw hw1 3
        _ = 1 := one_pow 3
        _ ≤ 4 * Real.exp (w ^ 2) := by linarith [Real.one_le_exp (sq_nonneg w)]
    · calc w ^ 3 = w ^ 3 * 1 := (mul_one _).symm
        _ ≤ w ^ 3 * w := mul_le_mul_of_nonneg_left hw1 (by positivity)
        _ = w ^ 4 := by ring
        _ ≤ 4 * Real.exp (w ^ 2) := hexp
  have hpos : 0 < Real.exp (w ^ 2) := Real.exp_pos (w ^ 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  exact hw3

/-- Uniform bound on `|heatDoubleLayerKernel a b c eta|` on `(0, t]` for `c ≠ 0`. -/
theorem abs_heatDoubleLayerKernel_le {a b c eta t : ℝ}
    (ha : 0 < a) (hc : c ≠ 0) (heta : 0 < eta) (ht : eta ≤ t) :
    |LaplaceTransform.heatDoubleLayerKernel a b c eta| ≤
      (8 * a ^ 2 / (Real.sqrt Real.pi * c ^ 2)) * Real.exp (|b| * t) := by
  rw [LaplaceTransform.heatDoubleLayerKernel_def, abs_mul, abs_div,
    abs_of_pos (by positivity : 0 < 4 * a * Real.sqrt Real.pi * eta ^ (3 / 2 : ℝ)),
    abs_of_pos (Real.exp_pos _)]
  let w : ℝ := |c| / (2 * a * Real.sqrt eta)
  have hw_nonneg : 0 ≤ w := by positivity
  have hw_sq : w ^ 2 = c ^ 2 / (4 * a ^ 2 * eta) := by
    dsimp [w]
    rw [div_pow, sq_abs, mul_pow, mul_pow, Real.sq_sqrt heta.le]
    ring
  have hrpow : eta ^ (3 / 2 : ℝ) = eta * Real.sqrt eta := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add heta, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hfactor : |c| / (4 * a * Real.sqrt Real.pi * eta ^ (3 / 2 : ℝ)) =
      (2 * a ^ 2 / (Real.sqrt Real.pi * c ^ 2)) * w ^ 3 := by
    rw [hrpow]
    dsimp [w]
    have hsqrt_ne : Real.sqrt eta ≠ 0 := (Real.sqrt_pos.mpr heta).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have habs_ne : |c| ≠ 0 := abs_ne_zero.mpr hc
    field_simp [ha.ne', hc, habs_ne, hpi_ne, hsqrt_ne]
    rw [sq_abs, Real.sq_sqrt heta.le]
    ring
  have hexp_split : Real.exp (-b * eta - c ^ 2 / (4 * a ^ 2 * eta)) =
      Real.exp (-b * eta) * Real.exp (-w ^ 2) := by
    rw [← Real.exp_add, hw_sq, sub_eq_add_neg]
  have hexp_b : Real.exp (-b * eta) ≤ Real.exp (|b| * t) := by
    refine Real.exp_le_exp.mpr ?_
    calc -b * eta ≤ |-b * eta| := le_abs_self _
      _ = |b| * eta := by rw [abs_mul, abs_neg, abs_of_pos heta]
      _ ≤ |b| * t := mul_le_mul_of_nonneg_left ht (abs_nonneg b)
  rw [hfactor, hexp_split]
  calc (2 * a ^ 2 / (Real.sqrt Real.pi * c ^ 2)) * w ^ 3 *
        (Real.exp (-b * eta) * Real.exp (-w ^ 2))
      = (2 * a ^ 2 / (Real.sqrt Real.pi * c ^ 2)) * Real.exp (-b * eta) *
          (w ^ 3 * Real.exp (-w ^ 2)) := by ring
    _ ≤ (2 * a ^ 2 / (Real.sqrt Real.pi * c ^ 2)) * Real.exp (|b| * t) * 4 := by
        refine mul_le_mul ?_ (rpow_three_mul_exp_neg_sq_le hw_nonneg)
          (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hexp_b (by positivity)
    _ = (8 * a ^ 2 / (Real.sqrt Real.pi * c ^ 2)) * Real.exp (|b| * t) := by ring

/-- Continuity of `heatSingleLayerKernel a b c` on `(0, ∞)`. -/
theorem continuousOn_heatSingleLayerKernel {a b c : ℝ} (ha : 0 < a) :
    ContinuousOn (fun eta : ℝ ↦ LaplaceTransform.heatSingleLayerKernel a b c eta) (Set.Ioi 0) := by
  intro eta heta
  have heta_pos : 0 < eta := Set.mem_Ioi.mp heta
  have hden : 2 * Real.sqrt (Real.pi * eta) ≠ 0 := by positivity
  have hden2 : 4 * a ^ 2 * eta ≠ 0 := by positivity
  simp only [LaplaceTransform.heatSingleLayerKernel_def]
  refine ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.const_mul Real.pi).sqrt)
    hden).mul (Real.continuous_exp.continuousAt.comp
      ((continuousAt_id.const_mul (-b)).sub
        (continuousAt_const.div (continuousAt_id.const_mul (4 * a ^ 2))
          hden2)))).continuousWithinAt

/-- Continuity of `heatDoubleLayerKernel a b c` on `(0, ∞)`. -/
theorem continuousOn_heatDoubleLayerKernel {a b c : ℝ} (ha : 0 < a) :
    ContinuousOn (fun eta : ℝ ↦ LaplaceTransform.heatDoubleLayerKernel a b c eta) (Set.Ioi 0) := by
  intro eta heta
  have heta_pos : 0 < eta := Set.mem_Ioi.mp heta
  have hden : 4 * a * Real.sqrt Real.pi * eta ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have hden2 : 4 * a ^ 2 * eta ≠ 0 := by positivity
  simp only [LaplaceTransform.heatDoubleLayerKernel_def]
  refine ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.rpow_const
    (Or.inl heta_pos.ne'))) hden).mul (Real.continuous_exp.continuousAt.comp
      ((continuousAt_id.const_mul (-b)).sub
        (continuousAt_const.div (continuousAt_id.const_mul (4 * a ^ 2))
          hden2)))).continuousWithinAt

/-- Interval integrability of `g (t - eta) * heatSingleLayerKernel a b c eta` on `0..t`. -/
theorem intervalIntegrable_mul_heatSingleLayerKernel {a b c t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 t)) :
    IntervalIntegrable
      (fun eta : ℝ ↦ g (t - eta) * LaplaceTransform.heatSingleLayerKernel a b c eta)
      volume 0 t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact IntervalIntegrable.refl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_nonneg : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, ht⟩)
  have hg_sub : ContinuousOn (fun eta : ℝ ↦ g (t - eta)) (Set.Ioc 0 t) :=
    hg.comp (continuous_const.sub continuous_id).continuousOn
      (fun eta heta ↦ ⟨sub_nonneg.mpr heta.2, by linarith [heta.1]⟩)
  have hk_cont : ContinuousOn (fun eta : ℝ ↦ LaplaceTransform.heatSingleLayerKernel a b c eta)
      (Set.Ioc 0 t) :=
    (continuousOn_heatSingleLayerKernel ha).mono Set.Ioc_subset_Ioi_self
  have h_meas : AEStronglyMeasurable
      (fun eta : ℝ ↦ g (t - eta) * LaplaceTransform.heatSingleLayerKernel a b c eta)
      (volume.restrict (Set.Ioc 0 t)) :=
    (hg_sub.mul hk_cont).aestronglyMeasurable measurableSet_Ioc
  have hrpow : IntegrableOn (fun eta : ℝ ↦ eta ^ (-1 / 2 : ℝ)) (Set.Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2) (by norm_num))
  refine (hrpow.const_mul (M * ((a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * t)))).mono'
    h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with eta heta
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |g (t - eta)| ≤ M := hM (t - eta) ⟨sub_nonneg.mpr heta.2, by linarith [heta.1]⟩
  have h2 := abs_heatSingleLayerKernel_le (a := a) (b := b) (c := c) ha heta.1 heta.2
  calc |g (t - eta)| * |LaplaceTransform.heatSingleLayerKernel a b c eta|
      ≤ M * ((a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * t) * eta ^ (-1 / 2 : ℝ)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = M * ((a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * t)) * eta ^ (-1 / 2 : ℝ) := by ring

/-- Interval integrability of `g (t - eta) * heatDoubleLayerKernel a b c eta` on `0..t`. -/
theorem intervalIntegrable_mul_heatDoubleLayerKernel {a b c t : ℝ}
    (ha : 0 < a) (hc : c ≠ 0) (ht : 0 ≤ t) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 t)) :
    IntervalIntegrable
      (fun eta : ℝ ↦ g (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b c eta)
      volume 0 t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact IntervalIntegrable.refl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_nonneg : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, ht⟩)
  have hg_sub : ContinuousOn (fun eta : ℝ ↦ g (t - eta)) (Set.Ioc 0 t) :=
    hg.comp (continuous_const.sub continuous_id).continuousOn
      (fun eta heta ↦ ⟨sub_nonneg.mpr heta.2, by linarith [heta.1]⟩)
  have hk_cont : ContinuousOn (fun eta : ℝ ↦ LaplaceTransform.heatDoubleLayerKernel a b c eta)
      (Set.Ioc 0 t) :=
    (continuousOn_heatDoubleLayerKernel ha).mono Set.Ioc_subset_Ioi_self
  have h_meas : AEStronglyMeasurable
      (fun eta : ℝ ↦ g (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b c eta)
      (volume.restrict (Set.Ioc 0 t)) :=
    (hg_sub.mul hk_cont).aestronglyMeasurable measurableSet_Ioc
  refine (integrableOn_const
    (C := M * ((8 * a ^ 2 / (Real.sqrt Real.pi * c ^ 2)) * Real.exp (|b| * t)))
    (hs := measure_Ioc_lt_top.ne)).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with eta heta
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |g (t - eta)| ≤ M := hM (t - eta) ⟨sub_nonneg.mpr heta.2, by linarith [heta.1]⟩
  have h2 := abs_heatDoubleLayerKernel_le (a := a) (b := b) (c := c) ha hc heta.1 heta.2
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

/-- Explicit integral representation of the single-layer term `I₁(x, t)`. -/
theorem fitSingleLayerTerm_eq_explicit_integral {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) {ux_l1 ux_l2 : ℝ → ℝ}
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 t)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 t))
    (x : ℝ) :
    fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t =
      ((a / (2 * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          ux_l2 (t - eta) * Real.exp (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta)) *
            (Real.exp (-b * eta) / Real.sqrt eta)) -
      ((a / (2 * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          ux_l1 (t - eta) * Real.exp (-((l₁ - x) ^ 2) / (4 * a ^ 2 * eta)) *
            (Real.exp (-b * eta) / Real.sqrt eta)) := by
  have hint2 := intervalIntegrable_mul_heatSingleLayerKernel (a := a) (b := b) (c := l₂ - x)
    ha ht hux2
  have hint1 := intervalIntegrable_mul_heatSingleLayerKernel (a := a) (b := b) (c := x - l₁)
    ha ht hux1
  rw [fitSingleLayerTerm_def, intervalIntegral.integral_sub hint2 hint1]
  have hcongr2 : (∫ eta in (0 : ℝ)..t,
      ux_l2 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (l₂ - x) eta) =
      (a / (2 * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          ux_l2 (t - eta) * Real.exp (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta)) *
            (Real.exp (-b * eta) / Real.sqrt eta) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun eta _ ↦ ?_
    rw [LaplaceTransform.heatSingleLayerKernel_def, Real.sqrt_mul Real.pi_pos.le eta,
      show -b * eta - (l₂ - x) ^ 2 / (4 * a ^ 2 * eta) =
        -((l₂ - x) ^ 2) / (4 * a ^ 2 * eta) + -b * eta by ring, Real.exp_add]
    ring
  have hcongr1 : (∫ eta in (0 : ℝ)..t,
      ux_l1 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (x - l₁) eta) =
      (a / (2 * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          ux_l1 (t - eta) * Real.exp (-((l₁ - x) ^ 2) / (4 * a ^ 2 * eta)) *
            (Real.exp (-b * eta) / Real.sqrt eta) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun eta _ ↦ ?_
    rw [LaplaceTransform.heatSingleLayerKernel_def, Real.sqrt_mul Real.pi_pos.le eta,
      show (x - l₁) ^ 2 = (l₁ - x) ^ 2 by ring,
      show -b * eta - (l₁ - x) ^ 2 / (4 * a ^ 2 * eta) =
        -((l₁ - x) ^ 2) / (4 * a ^ 2 * eta) + -b * eta by ring, Real.exp_add]
    ring
  rw [hcongr2, hcongr1]

/-- Causal Volterra convolution representation of `fitSingleLayerTerm`. -/
theorem fitSingleLayerTerm_eq_posConvolution {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) {ux_l1 ux_l2 : ℝ → ℝ}
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 t)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 t))
    (x : ℝ) :
    fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t =
      MeasureTheory.posConvolution ux_l2 (LaplaceTransform.heatSingleLayerKernel a b (l₂ - x))
        (ContinuousLinearMap.mul ℝ ℝ) volume t -
      MeasureTheory.posConvolution ux_l1 (LaplaceTransform.heatSingleLayerKernel a b (x - l₁))
        (ContinuousLinearMap.mul ℝ ℝ) volume t := by
  have hint2 := intervalIntegrable_mul_heatSingleLayerKernel (a := a) (b := b) (c := l₂ - x)
    ha ht hux2
  have hint1 := intervalIntegrable_mul_heatSingleLayerKernel (a := a) (b := b) (c := x - l₁)
    ha ht hux1
  rw [fitSingleLayerTerm_def, intervalIntegral.integral_sub hint2 hint1,
    posConvolution_mul_eq_intervalIntegral_swap_of_nonneg ux_l2 _ ht,
    posConvolution_mul_eq_intervalIntegral_swap_of_nonneg ux_l1 _ ht]

/-- Explicit integral representation of the double-layer term `I₂(x, t)`. -/
theorem fitDoubleLayerTerm_eq_explicit_integral {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) {x : ℝ} (hx1 : x ≠ l₁) (hx2 : x ≠ l₂)
    {u_l1 u_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t)) :
    fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t =
      ((1 / (4 * a * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          u_l2 (t - eta) * ((l₂ - x) * Real.exp (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta))) *
            (Real.exp (-b * eta) / eta ^ (3 / 2 : ℝ))) -
      ((1 / (4 * a * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          u_l1 (t - eta) * ((l₁ - x) * Real.exp (-((l₁ - x) ^ 2) / (4 * a ^ 2 * eta))) *
            (Real.exp (-b * eta) / eta ^ (3 / 2 : ℝ))) := by
  have hint2 := intervalIntegrable_mul_heatDoubleLayerKernel (a := a) (b := b) (c := l₂ - x)
    ha (sub_ne_zero.mpr hx2.symm) ht hu2
  have hint1 := intervalIntegrable_mul_heatDoubleLayerKernel (a := a) (b := b) (c := x - l₁)
    ha (sub_ne_zero.mpr hx1) ht hu1
  have hcongr2 : (∫ eta in (0 : ℝ)..t,
      u_l2 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta) =
      (1 / (4 * a * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          u_l2 (t - eta) * ((l₂ - x) * Real.exp (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta))) *
            (Real.exp (-b * eta) / eta ^ (3 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun eta _ ↦ ?_
    rw [LaplaceTransform.heatDoubleLayerKernel_def,
      show -b * eta - (l₂ - x) ^ 2 / (4 * a ^ 2 * eta) =
        -((l₂ - x) ^ 2) / (4 * a ^ 2 * eta) + -b * eta by ring, Real.exp_add]
    ring
  have hcongr1 : (∫ eta in (0 : ℝ)..t,
      u_l1 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (x - l₁) eta) =
      -((1 / (4 * a * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          u_l1 (t - eta) * ((l₁ - x) * Real.exp (-((l₁ - x) ^ 2) / (4 * a ^ 2 * eta))) *
            (Real.exp (-b * eta) / eta ^ (3 / 2 : ℝ))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun eta _ ↦ ?_
    rw [LaplaceTransform.heatDoubleLayerKernel_def,
      show (x - l₁) ^ 2 = (l₁ - x) ^ 2 by ring,
      show -b * eta - (l₁ - x) ^ 2 / (4 * a ^ 2 * eta) =
        -((l₁ - x) ^ 2) / (4 * a ^ 2 * eta) + -b * eta by ring, Real.exp_add]
    ring
  rw [fitDoubleLayerTerm_def, intervalIntegral.integral_add hint2 hint1, hcongr2, hcongr1,
    ← sub_eq_add_neg]

/-- Causal Volterra convolution representation of `fitDoubleLayerTerm`. -/
theorem fitDoubleLayerTerm_eq_posConvolution {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) {x : ℝ} (hx1 : x ≠ l₁) (hx2 : x ≠ l₂)
    {u_l1 u_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t)) :
    fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t =
      MeasureTheory.posConvolution u_l2 (LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x))
        (ContinuousLinearMap.mul ℝ ℝ) volume t +
      MeasureTheory.posConvolution u_l1 (LaplaceTransform.heatDoubleLayerKernel a b (x - l₁))
        (ContinuousLinearMap.mul ℝ ℝ) volume t := by
  have hint2 := intervalIntegrable_mul_heatDoubleLayerKernel (a := a) (b := b) (c := l₂ - x)
    ha (sub_ne_zero.mpr hx2.symm) ht hu2
  have hint1 := intervalIntegrable_mul_heatDoubleLayerKernel (a := a) (b := b) (c := x - l₁)
    ha (sub_ne_zero.mpr hx1) ht hu1
  rw [fitDoubleLayerTerm_def, intervalIntegral.integral_add hint2 hint1,
    posConvolution_mul_eq_intervalIntegral_swap_of_nonneg u_l2 _ ht,
    posConvolution_mul_eq_intervalIntegral_swap_of_nonneg u_l1 _ ht]

/-- Explicit integral representation of `homogIntegralRep`. -/
theorem homogIntegralRep_eq_explicit_integral {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) {x : ℝ} (hx1 : x ≠ l₁) (hx2 : x ≠ l₂)
    (φ : ℝ → ℝ) {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 t)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 t)) :
    homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t =
      (((a / (2 * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          ux_l2 (t - eta) * Real.exp (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta)) *
            (Real.exp (-b * eta) / Real.sqrt eta)) -
      ((a / (2 * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          ux_l1 (t - eta) * Real.exp (-((l₁ - x) ^ 2) / (4 * a ^ 2 * eta)) *
            (Real.exp (-b * eta) / Real.sqrt eta))) +
      (((1 / (4 * a * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          u_l2 (t - eta) * ((l₂ - x) * Real.exp (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta))) *
            (Real.exp (-b * eta) / eta ^ (3 / 2 : ℝ))) -
      ((1 / (4 * a * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          u_l1 (t - eta) * ((l₁ - x) * Real.exp (-((l₁ - x) ^ 2) / (4 * a ^ 2 * eta))) *
            (Real.exp (-b * eta) / eta ^ (3 / 2 : ℝ)))) +
      (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
        ∫ xi in l₁..l₂, φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t)) := by
  rw [homogIntegralRep_def, fitSingleLayerTerm_eq_explicit_integral ha ht hux1 hux2 x,
    fitDoubleLayerTerm_eq_explicit_integral ha ht hx1 hx2 hu1 hu2, fitInitialTerm_def]

/-- First frequency-domain piece `F₁(λ, t)` in the decomposition of `fitHomogSolution`. -/
def fitHomogPiece1 (a b l₁ l₂ : ℝ) (ux_l1 ux_l2 : ℝ → ℝ) (lam t : ℝ) : ℂ :=
  ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ∫ eta in (0 : ℝ)..t,
      ((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
        (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) *
      Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))

/-- Second frequency-domain piece `F₂(λ, t)` in the decomposition of `fitHomogSolution`. -/
def fitHomogPiece2 (a b l₁ l₂ : ℝ) (u_l1 u_l2 : ℝ → ℝ) (lam t : ℝ) : ℂ :=
  ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ∫ eta in (0 : ℝ)..t,
      Complex.I * lam *
        ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
          (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) *
      Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))

/-- Third frequency-domain piece `F₃(λ, t)` in the decomposition of `fitHomogSolution`. -/
def fitHomogPiece3 (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (lam t : ℝ) : ℂ :=
  spatialFIT l₁ l₂ φ lam * Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * t)

/-- Unfolding lemma for `fitHomogPiece1`. -/
theorem fitHomogPiece1_def (a b l₁ l₂ : ℝ) (ux_l1 ux_l2 : ℝ → ℝ) (lam t : ℝ) :
    fitHomogPiece1 a b l₁ l₂ ux_l1 ux_l2 lam t =
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          ((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
            (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) *
          Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta)) :=
  rfl

/-- Unfolding lemma for `fitHomogPiece2`. -/
theorem fitHomogPiece2_def (a b l₁ l₂ : ℝ) (u_l1 u_l2 : ℝ → ℝ) (lam t : ℝ) :
    fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t =
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          Complex.I * lam *
            ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
              (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) *
          Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta)) :=
  rfl

/-- Unfolding lemma for `fitHomogPiece3`. -/
theorem fitHomogPiece3_def (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (lam t : ℝ) :
    fitHomogPiece3 a b l₁ l₂ φ lam t =
      spatialFIT l₁ l₂ φ lam * Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * t) :=
  rfl

/-- Additive decomposition `F = F₁ + F₂ + F₃` of `fitHomogSolution`. -/
theorem fitHomogSolution_eq_add_pieces (a b l₁ l₂ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (φ : ℝ → ℝ) {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 t)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 t))
    (lam : ℝ) :
    fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t =
      fitHomogPiece1 a b l₁ l₂ ux_l1 ux_l2 lam t +
        fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t +
        fitHomogPiece3 a b l₁ l₂ φ lam t := by
  let hexp : ℝ → ℂ := fun eta ↦ Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))
  have hexp_cont : Continuous hexp := by fun_prop
  have hi1 : IntervalIntegrable
      (fun eta : ℝ ↦ ((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
        (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) * hexp eta)
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have h1 : ContinuousOn (fun eta : ℝ ↦ (ux_l1 eta : ℂ)) (Set.Icc 0 t) :=
      Complex.continuous_ofReal.comp_continuousOn hux1
    have h2 : ContinuousOn (fun eta : ℝ ↦ (ux_l2 eta : ℂ)) (Set.Icc 0 t) :=
      Complex.continuous_ofReal.comp_continuousOn hux2
    exact (((h2.mul continuousOn_const).sub (h1.mul continuousOn_const)).mul
      hexp_cont.continuousOn).integrableOn_Icc
  have hi2 : IntervalIntegrable
      (fun eta : ℝ ↦ Complex.I * lam * ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
        (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) * hexp eta)
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have h1 : ContinuousOn (fun eta : ℝ ↦ (u_l1 eta : ℂ)) (Set.Icc 0 t) :=
      Complex.continuous_ofReal.comp_continuousOn hu1
    have h2 : ContinuousOn (fun eta : ℝ ↦ (u_l2 eta : ℂ)) (Set.Icc 0 t) :=
      Complex.continuous_ofReal.comp_continuousOn hu2
    exact ((continuousOn_const.mul ((h2.mul continuousOn_const).sub
      (h1.mul continuousOn_const))).mul hexp_cont.continuousOn).integrableOn_Icc
  rw [fitHomogSolution_def, fitHomogPiece1_def, fitHomogPiece2_def, fitHomogPiece3_def]
  have hadd : (∫ eta in (0 : ℝ)..t,
      (((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
          (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) +
        Complex.I * lam *
          ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
            (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁))) * hexp eta) =
      (∫ eta in (0 : ℝ)..t,
        ((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
          (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) * hexp eta) +
      (∫ eta in (0 : ℝ)..t,
        Complex.I * lam *
          ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
            (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) * hexp eta) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun eta _ ↦ ?_
    ring
  change ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      (∫ eta in (0 : ℝ)..t,
        (((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
            (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) +
          Complex.I * lam *
            ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
              (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁))) * hexp eta) +
      spatialFIT l₁ l₂ φ lam * Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * t) =
    ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      (∫ eta in (0 : ℝ)..t,
        ((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
          (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) * hexp eta) +
    ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      (∫ eta in (0 : ℝ)..t,
        Complex.I * lam *
          ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
            (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) * hexp eta) +
    spatialFIT l₁ l₂ φ lam * Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * t)
  rw [hadd, mul_add]

end Papers.arxiv_2305_12911
