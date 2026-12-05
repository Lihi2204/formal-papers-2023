module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11627.BetaIntegralAndGaps
public import Papers.arxiv_2303_11627.SpectralContour
public import Papers.arxiv_2303_11627.SubtleSymbolAsymptotics

import PaperLib.Analysis.Complex.HadamardFactorization.LevinMinimumModulus
import PaperLib.Analysis.FredholmDeterminant.Perturbation
import PaperLib.Analysis.FredholmDeterminant.SingularValueBounds
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Annular Minimum-Modulus Resolvent and Hankel Arc Estimates

Ring-resolvent lower-modulus estimates for
Theorems 2 and 3 of M. V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics
than one of the power type* (`arXiv:2303.11627v1`), proved under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `betaIntegral_zero_mul_rpow_mono`, `countingFun_pow_le`,
  `countingFun_pow_div_rpow_tendsto_zero`, `log_mul_countingFun_pow_div_rpow_tendsto_zero`.
- `annularGamma`, `exists_annular_resolvent_bound`, `norm_hankelArcIntegral_le_of_resolvent_bound`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1--1487):
- Section 3.5 (lines 856--862): `countingFun_pow_le`,
  `countingFun_pow_div_rpow_tendsto_zero`.
- Section 3.5 (lines 924--1030, 1061--1076; `\label{13a}`):
  `annularGamma`, `exists_annular_resolvent_bound`, `norm_hankelArcIntegral_le_of_resolvent_bound`,
  `log_mul_countingFun_pow_div_rpow_tendsto_zero`.

## Formalization Notes

None.
-/

open scoped InnerProductSpace NNReal ENNReal BigOperators
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Monotonicity of `betaIntegral n 0 γ r * r ^ γ` and counting transfer -/

private lemma countingFun_nonneg_of_eq {n : ℝ → ℝ} {t₀ : ℝ} (hmono : Monotone n)
    (hzero : ∀ t ≤ t₀, n t = 0) (t : ℝ) : 0 ≤ n t := by
  rcases le_or_gt t t₀ with h | h
  · rw [hzero t h]
  · rw [← hzero t₀ le_rfl]; exact hmono h.le

private lemma exists_const_le_rpow_counting {n : ℝ → ℝ} {γ t₀ : ℝ}
    (ht₀ : 0 < t₀) (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0) (hγ : 0 < γ)
    (htend : Tendsto (fun r ↦ n r / r ^ γ) atTop (𝓝 0)) :
    ∃ C > 0, ∀ t > 0, n t ≤ C * t ^ γ := by
  obtain ⟨R, hR⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let R' := max R t₀; let C := max 1 (n R' / t₀ ^ γ)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t t₀ with ht1 | ht1
  · rw [hzero t ht1]; positivity
  · rcases le_or_gt t R' with ht2 | ht2
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos ht γ)).mp
        ((div_le_div₀ (countingFun_nonneg_of_eq hmono hzero R') (hmono ht2)
          (Real.rpow_pos_of_pos ht₀ γ) (Real.rpow_le_rpow ht₀.le ht1.le hγ.le)).trans
          (le_max_right _ _))
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos ht γ)).mp
        ((hR t ((le_max_left _ _).trans ht2.le)).le.trans (le_max_left _ _))

private lemma integrableOn_Ioc_div_id {n : ℝ → ℝ} {t₀ r : ℝ}
    (ht₀ : 0 < t₀) (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0) :
    IntegrableOn (fun t : ℝ ↦ n t / t) (Set.Ioc 0 r) := by
  refine (integrableOn_const (C := n r / t₀) (hs := measure_Ioc_lt_top.ne)).mono'
    (hmono.measurable.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (div_nonneg (countingFun_nonneg_of_eq hmono hzero t) ht.1.le)]
  rcases le_or_gt t t₀ with h | h
  · rw [hzero t h, zero_div]; exact div_nonneg (countingFun_nonneg_of_eq hmono hzero r) ht₀.le
  · exact div_le_div₀ (countingFun_nonneg_of_eq hmono hzero r) (hmono ht.2) ht₀ h.le

private lemma integrableOn_Ioi_div_sq {n : ℝ → ℝ} {γ t₀ r : ℝ}
    (ht₀ : 0 < t₀) (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr : 0 < r)
    (htend : Tendsto (fun r ↦ n r / r ^ γ) atTop (𝓝 0)) :
    IntegrableOn (fun t : ℝ ↦ n t / t ^ 2) (Set.Ioi r) := by
  obtain ⟨C, _, hbd⟩ := exists_const_le_rpow_counting ht₀ hmono hzero hγ0 htend
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : γ - 2 < -1) hr).const_mul C).mono'
    (hmono.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hr.trans ht
  rw [Real.norm_of_nonneg (div_nonneg (countingFun_nonneg_of_eq hmono hzero t) (sq_nonneg t))]
  calc n t / t ^ 2 ≤ C * t ^ γ / t ^ 2 := div_le_div_of_nonneg_right (hbd t ht0) (sq_nonneg t)
    _ = C * t ^ (γ - 2) := by
        rw [mul_div_assoc, Real.rpow_sub ht0, show t ^ (2 : ℝ) = t ^ (2 : ℕ) by
          exact Real.rpow_natCast t 2]

/-- Nonnegativity of `betaIntegral n 0 γ r * r ^ γ` for `0 < r` and monotone zero-threshold `n`. -/
theorem betaIntegral_zero_mul_rpow_nonneg {n : ℝ → ℝ} {t₀ : ℝ}
    (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0) {γ r : ℝ} (hr : 0 < r) :
    0 ≤ betaIntegral n 0 γ r * r ^ γ := by
  rw [betaIntegral_def, Nat.cast_zero, zero_sub, mul_assoc, mul_comm _ (r ^ γ), ← mul_assoc,
    ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
  exact add_nonneg
    (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      div_nonneg (countingFun_nonneg_of_eq hmono hzero t) (pow_nonneg ht.1.le 1))
    (mul_nonneg hr.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      div_nonneg (countingFun_nonneg_of_eq hmono hzero t) (pow_nonneg (hr.trans ht).le 2)))

/-- Monotonicity of `r ↦ betaIntegral n 0 γ r * r ^ γ` on `(0, ∞)` when `0 < γ < 1` and
`n r / r ^ γ → 0`. -/
theorem betaIntegral_zero_mul_rpow_mono {n : ℝ → ℝ} {γ t₀ : ℝ}
    (ht₀ : 0 < t₀) (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (htend : Tendsto (fun r ↦ n r / r ^ γ) atTop (𝓝 0))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    betaIntegral n 0 γ r₁ * r₁ ^ γ ≤ betaIntegral n 0 γ r₂ * r₂ ^ γ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hrew (r : ℝ) (hr : 0 < r) : betaIntegral n 0 γ r * r ^ γ =
      (∫ t in Set.Ioc 0 r, n t / t) + r * ∫ t in Set.Ioi r, n t / t ^ 2 := by
    rw [betaIntegral_def, Nat.cast_zero, zero_sub, mul_assoc, mul_comm _ (r ^ γ), ← mul_assoc,
      ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
    simp only [zero_add, pow_one]
  rw [hrew r₁ hr₁, hrew r₂ hr₂]
  have hint_Ioc2 := integrableOn_Ioc_div_id (r := r₂) ht₀ hmono hzero
  have hint_Ioi1 := integrableOn_Ioi_div_sq ht₀ hmono hzero hγ0 hγ1 hr₁ htend
  have hsplit_Ioc : ∫ t in Set.Ioc 0 r₂, n t / t =
      (∫ t in Set.Ioc 0 r₁, n t / t) + ∫ t in Set.Ioc r₁ r₂, n t / t := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_Ioc2.mono_set (Set.Ioc_subset_Ioc_right hr₁₂))
      (hint_Ioc2.mono_set (Set.Ioc_subset_Ioc_left hr₁.le)),
      Set.Ioc_union_Ioc_eq_Ioc hr₁.le hr₁₂]
  have hsplit_Ioi : ∫ t in Set.Ioi r₁, n t / t ^ 2 =
      (∫ t in Set.Ioc r₁ r₂, n t / t ^ 2) + ∫ t in Set.Ioi r₂, n t / t ^ 2 := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_Ioi1.mono_set (fun _ (hx : _ ∈ Set.Ioc r₁ r₂) ↦ hx.1))
      (hint_Ioi1.mono_set (Set.Ioi_subset_Ioi hr₁₂)),
      Set.Ioc_union_Ioi_eq_Ioi hr₁₂]
  have hIoc_ge : r₁ * ∫ t in Set.Ioc r₁ r₂, n t / t ^ 2 ≤ ∫ t in Set.Ioc r₁ r₂, n t / t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((hint_Ioi1.mono_set (fun _ (hx : _ ∈ Set.Ioc r₁ r₂) ↦ hx.1)).const_mul r₁)
      (hint_Ioc2.mono_set (Set.Ioc_subset_Ioc_left hr₁.le)) measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := hr₁.trans ht.1
    calc r₁ * (n t / t ^ 2) = (n t / t) * (r₁ / t) := by ring
      _ ≤ (n t / t) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one ht0).mpr ht.1.le)
            (div_nonneg (countingFun_nonneg_of_eq hmono hzero t) ht0.le)
      _ = n t / t := mul_one _
  have hIoi_nn : 0 ≤ ∫ t in Set.Ioi r₂, n t / t ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      div_nonneg (countingFun_nonneg_of_eq hmono hzero t) (sq_nonneg t)
  have hmul_ge : r₁ * ∫ t in Set.Ioi r₂, n t / t ^ 2 ≤ r₂ * ∫ t in Set.Ioi r₂, n t / t ^ 2 :=
    mul_le_mul_of_nonneg_right hr₁₂ hIoi_nn
  rw [hsplit_Ioc, hsplit_Ioi, mul_add]
  linarith

/-- Counting-function power inequality (`\label{eq13a}`, Section 3.5 line 857):
$n_{B^{m+1}}(r^{m+1}) \le (m + 1) n_B(r)$ for every compact operator $B$ and $r > 0$. -/
theorem countingFun_pow_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B : H →L[ℂ] H} (hBc : IsCompactOperator B) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    countingFun (B ^ (m + 1)) (r ^ (m + 1)) ≤ (m + 1 : ℝ) * countingFun B r := by
  have hrp : 0 < r ^ (m + 1) := pow_pos hr (m + 1)
  rw [countingFun_of_pos _ hrp, countingFun_of_pos _ hr]
  have hcnt := ContinuousLinearMap.singularValueCount_pow_le B m r
  have hne : ((m + 1 : ℕ) : ℕ∞) * B.singularValueCount r⁻¹ ≠ ⊤ :=
    WithTop.mul_ne_top (ENat.natCast_ne_top _)
      (singularValueCount_ne_top_of_isCompact hBc (inv_pos.mpr hr))
  have htoNat : ((B ^ (m + 1)).singularValueCount (r ^ (m + 1))⁻¹).toNat ≤
      (m + 1) * (B.singularValueCount r⁻¹).toNat := by
    refine (ENat.toNat_le_toNat hcnt hne).trans_eq ?_
    rw [ENat.toNat_mul, ENat.toNat_natCast]
  exact_mod_cast htoNat

/-- Transfer of `\label{eq11}` to $A = B^{m+1}$ (`main.tex` line 861):
$n_{B^{m+1}}(u) / u^{\alpha/(m+1)} \to 0$ as $u \to \infty$. -/
theorem countingFun_pow_div_rpow_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B) {α : ℝ} (hα : 0 < α)
    (m : ℕ) (ho : (fun n : ℕ ↦ (B.singularValue n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-1 / α))) :
    Tendsto (fun u : ℝ ↦ countingFun (B ^ (m + 1)) u / u ^ (α / ((m : ℝ) + 1))) atTop (𝓝 0) := by
  have htB := countingFun_div_rpow_tendsto_zero_of_isLittleO hBc hα ho
  have hr_tend : Tendsto (fun u : ℝ ↦ u ^ (((m : ℝ) + 1)⁻¹)) atTop atTop :=
    tendsto_rpow_atTop (inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))
  have hlim : Tendsto (fun u : ℝ ↦ (m + 1 : ℝ) *
      (countingFun B (u ^ (((m : ℝ) + 1)⁻¹)) / (u ^ (((m : ℝ) + 1)⁻¹)) ^ α)) atTop (𝓝 0) := by
    simpa using (htB.comp hr_tend).const_mul ((m : ℝ) + 1)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact div_nonneg (countingFun_nonneg _ u) (Real.rpow_nonneg hu.le _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    let r : ℝ := u ^ (((m : ℝ) + 1)⁻¹)
    have hr : 0 < r := Real.rpow_pos_of_pos hu _
    have hr_pow : r ^ (m + 1) = u := by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
      push_cast; rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]
    have hr_α : r ^ α = u ^ (α / ((m : ℝ) + 1)) := by
      dsimp only [r]; rw [← Real.rpow_mul hu.le, inv_mul_eq_div]
    calc countingFun (B ^ (m + 1)) u / u ^ (α / ((m : ℝ) + 1))
        = countingFun (B ^ (m + 1)) (r ^ (m + 1)) / r ^ α := by rw [hr_pow, hr_α]
      _ ≤ ((m + 1 : ℝ) * countingFun B r) / r ^ α :=
          div_le_div_of_nonneg_right (countingFun_pow_le hBc m hr) (Real.rpow_nonneg hr.le _)
      _ = (m + 1 : ℝ) * (countingFun B r / r ^ α) := mul_div_assoc _ _ _

/-- Transfer of `\label{eq11a}` to $A = B^{m+1}$ (`\label{13a}`, line 1062):
$\ln u \cdot n_{B^{m+1}}(u) / u^{\alpha/(m+1)} \to 0$ as $u \to \infty$. -/
theorem log_mul_countingFun_pow_div_rpow_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B) {α : ℝ} (hα : 0 < α)
    (m : ℕ) (ho : (fun n : ℕ ↦ logPowDeriv (1 / α) (B.singularValue n : ℝ)⁻¹) =o[atTop]
      (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-1 / α))) :
    Tendsto (fun u : ℝ ↦ Real.log u * (countingFun (B ^ (m + 1)) u / u ^ (α / ((m : ℝ) + 1))))
      atTop (𝓝 0) := by
  have htB := log_mul_countingFun_div_rpow_tendsto_zero_of_logPowDeriv hBc hα ho
  have hr_tend : Tendsto (fun u : ℝ ↦ u ^ (((m : ℝ) + 1)⁻¹)) atTop atTop :=
    tendsto_rpow_atTop (inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))
  have hlim : Tendsto (fun u : ℝ ↦ ((m : ℝ) + 1) ^ 2 *
      (Real.log (u ^ (((m : ℝ) + 1)⁻¹)) *
        (countingFun B (u ^ (((m : ℝ) + 1)⁻¹)) / (u ^ (((m : ℝ) + 1)⁻¹)) ^ α))) atTop (𝓝 0) := by
    simpa using (htB.comp hr_tend).const_mul (((m : ℝ) + 1) ^ 2)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact mul_nonneg (Real.log_nonneg hu)
      (div_nonneg (countingFun_nonneg _ u) (Real.rpow_nonneg (zero_lt_one.trans_le hu).le _))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    let r : ℝ := u ^ (((m : ℝ) + 1)⁻¹)
    have hr : 0 < r := Real.rpow_pos_of_pos hu0 _
    have hr_pow : r ^ (m + 1) = u := by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      push_cast; rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]
    have hr_α : r ^ α = u ^ (α / ((m : ℝ) + 1)) := by
      dsimp only [r]; rw [← Real.rpow_mul hu0.le, inv_mul_eq_div]
    have hlog : Real.log u = ((m : ℝ) + 1) * Real.log r := by
      rw [← hr_pow, Real.log_pow]; push_cast; rfl
    have hle := countingFun_pow_le hBc m hr
    have hr1 : 1 ≤ r := Real.one_le_rpow hu (by positivity)
    have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr1
    calc Real.log u * (countingFun (B ^ (m + 1)) u / u ^ (α / ((m : ℝ) + 1)))
        = (((m : ℝ) + 1) * Real.log r) * (countingFun (B ^ (m + 1)) (r ^ (m + 1)) / r ^ α) := by
          rw [hlog, hr_pow, hr_α]
      _ ≤ (((m : ℝ) + 1) * Real.log r) * (((m + 1 : ℝ) * countingFun B r) / r ^ α) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hle (Real.rpow_nonneg hr.le _))
            (mul_nonneg (by positivity : 0 ≤ (m : ℝ) + 1) hlogr)
      _ = ((m : ℝ) + 1) ^ 2 * (Real.log r * (countingFun B r / r ^ α)) := by ring

/-! ### 2. Annular minimum-modulus resolvent bound and Hankel arc estimate -/

/-- Auxiliary growth coefficient $\gamma(r)$ from Section 3.5 line 930 for operator $B$,
order $\alpha$, annular width $\delta$, and dilation factor $\sigma$. -/
noncomputable def annularGamma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (α δ σ r : ℝ) : ℝ :=
  let m := ⌊α⌋₊
  let γ := α / ((m : ℝ) + 1)
  let A := B ^ (m + 1)
  betaIntegral (countingFun A) 0 γ (r ^ (m + 1)) +
    (2 + 2 * Real.log (8 * Real.exp 1 / δ)) *
      betaIntegral (countingFun A) 0 γ (σ * r ^ (m + 1)) * σ ^ γ

/-- Unfolding lemma for `annularGamma`. -/
theorem annularGamma_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (α δ σ r : ℝ) :
    annularGamma B α δ σ r =
      let m := ⌊α⌋₊
      let γ := α / ((m : ℝ) + 1)
      let A := B ^ (m + 1)
      betaIntegral (countingFun A) 0 γ (r ^ (m + 1)) +
        (2 + 2 * Real.log (8 * Real.exp 1 / δ)) *
          betaIntegral (countingFun A) 0 γ (σ * r ^ (m + 1)) * σ ^ γ := by
  rfl

private lemma clm_norm_one_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ‖(1 : E →L[ℂ] E)‖ ≤ 1 := by
  rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le

/-- **Annular minimum-modulus resolvent bound (Lemma 5 scheme, `main.tex` lines 924--1013)**:
given $R > 0$, $\delta \in (0, 1)$, $B \in \mathfrak{S}^\star_\alpha$ ($\alpha > 0$ non-integer)
with $n_{B^{m+1}}(u)/u^{\alpha/(m+1)} \to 0$, and $\sigma \ge 2e / (1 - \delta)^{m+1}$, there is
a radius $\tilde{R} \in ((1-\delta) R, R)$ on which $(I - z B)$ is invertible and
$\|(I - z B)^{-1}\| \le (m + 1)(1 + \tilde{R}\|B\|)^m \exp(\tilde{R}^\alpha \gamma(\tilde{R}))$
for every $|z| = \tilde{R}$. -/
theorem exists_annular_resolvent_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {α R δ σ : ℝ}
    (hBm : MemSchattenStar α B)
    (hα : 0 < α) (hα_nonint : ∀ k : ℕ, α ≠ (k : ℝ))
    (hcount : Tendsto (fun u : ℝ ↦ countingFun (B ^ (⌊α⌋₊ + 1)) u /
      u ^ (α / ((⌊α⌋₊ : ℝ) + 1))) atTop (𝓝 0))
    (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hσ : 2 * Real.exp 1 / (1 - δ) ^ (⌊α⌋₊ + 1) ≤ σ) :
    ∃ R_tilde ∈ Set.Ioo ((1 - δ) * R) R,
      ∀ z : ℂ, ‖z‖ = R_tilde →
        IsUnit (1 - z • B) ∧
        ‖Ring.inverse (1 - z • B)‖ ≤
          ((⌊α⌋₊ : ℝ) + 1) * (1 + R_tilde * ‖B‖) ^ ⌊α⌋₊ *
            Real.exp (annularGamma B α δ σ R_tilde * R_tilde ^ α) := by
  let m : ℕ := ⌊α⌋₊
  let γ : ℝ := α / ((m : ℝ) + 1)
  let A : H →L[ℂ] H := B ^ (m + 1)
  have hm_lt_α : (m : ℝ) < α :=
    lt_of_le_of_ne (Nat.floor_le hα.le) (Ne.symm (hα_nonint m))
  have hα_lt_m1 : α < (m : ℝ) + 1 := Nat.lt_floor_add_one α
  have hγ0 : 0 < γ := div_pos hα (by positivity)
  have hγ1 : γ < 1 := (div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr hα_lt_m1
  let ε₀ : ℝ := ((m : ℝ) + 1 - α) / 2
  have hε₀ : 0 < ε₀ := half_pos (sub_pos.mpr hα_lt_m1)
  have hAc : IsCompactOperator A :=
    (ContinuousLinearMap.memSchatten_pow_of_memSchatten
      (hBm.memSchatten_add hε₀) m).isCompactOperator
  have hA_tc : A.nuclearENorm < ∞ :=
    ContinuousLinearMap.nuclearENorm_pow_lt_top_of_memSchatten
      (hBm.memSchatten_add hε₀) (by dsimp [ε₀]; linarith)
  let R_pow : ℝ := R ^ (m + 1)
  have hR_pow : 0 < R_pow := pow_pos hR (m + 1)
  have h1mδ0 : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1mδ1 : 1 - δ < 1 := by linarith
  have hpow_le : (1 - δ) ^ (m + 1) ≤ 1 - δ :=
    pow_le_of_le_one h1mδ0.le h1mδ1.le (Nat.succ_ne_zero m)
  have hpow_pos : 0 < (1 - δ) ^ (m + 1) := pow_pos h1mδ0 (m + 1)
  let δ_pow : ℝ := 1 - (1 - δ) ^ (m + 1)
  have hδ_le_pow : δ ≤ δ_pow := by dsimp [δ_pow]; linarith
  have hδ_pow0 : 0 < δ_pow := hδ0.trans_le hδ_le_pow
  have hδ_pow1 : δ_pow < 1 := by dsimp [δ_pow]; linarith
  have hA_sv_tend : Tendsto (fun i : ℕ ↦ (A.singularValue i : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hAc.tendsto_singularValue
  obtain ⟨t₀, ht₀, hzero⟩ := exists_pos_seqCountingFun_eq_zero hA_sv_tend
  rw [seqCountingFun_singularValue_eq A] at hzero
  have hA_mono : Monotone (countingFun A) := countingFun_mono hAc
  let R_max : ℝ := 2 * Real.exp 1 * R_pow
  have hR_max : 0 < R_max := by positivity
  let L_M : ℝ := betaIntegral (countingFun A) 0 γ R_max * R_max ^ γ
  have hL_M_nn : 0 ≤ L_M := betaIntegral_zero_mul_rpow_nonneg hA_mono hzero hR_max
  let M : ℝ := Real.exp L_M
  have hM1 : 1 ≤ M := Real.one_le_exp hL_M_nn
  let f : ℂ → ℂ := fun w ↦ ((-w) • A).fredholmDet
  have hf_diff : Differentiable ℂ f :=
    ContinuousLinearMap.differentiable_fredholmDet_neg_smul hA_tc
  have hf0 : f 0 = 1 := by simp [f]
  have hf_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * Real.exp 1 * R_pow), ‖f w‖ ≤ M := by
    intro w hw
    have hnw : ‖w‖ ≤ R_max := by simpa [R_max, Metric.mem_closedBall, dist_zero_right] using hw
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · have hwz : w = 0 := norm_eq_zero.mp hw0.symm
      rw [hwz, hf0, norm_one]; exact hM1
    · calc ‖f w‖ ≤ ∏' n : ℕ, (1 + ‖w‖ * (A.singularValue n : ℝ)) :=
            ContinuousLinearMap.norm_fredholmDet_neg_smul_le_tprod hA_tc w
        _ ≤ Real.exp (betaIntegral (countingFun A) 0 γ ‖w‖ * ‖w‖ ^ γ) :=
            tprod_one_add_mul_singularValue_le_exp_beta hAc hγ0 hγ1 hcount hw_pos
        _ ≤ M := Real.exp_le_exp.mpr (betaIntegral_zero_mul_rpow_mono ht₀ hA_mono hzero
            hγ0 hγ1 hcount hw_pos hnw)
  obtain ⟨r_pow, hr_pow_mem, hr_pow_lb⟩ :=
    Complex.exists_radius_norm_ge_exp_neg_of_entire hR_pow hM1 hδ_pow0 hδ_pow1 hf_diff hf0 hf_bd
  have hr_pow_pos : 0 < r_pow :=
    (mul_pos (sub_pos.mpr hδ_pow1) hR_pow).trans hr_pow_mem.1
  let R_tilde : ℝ := r_pow ^ (((m : ℝ) + 1)⁻¹)
  have hR_tilde_pos : 0 < R_tilde := Real.rpow_pos_of_pos hr_pow_pos _
  have hR_tilde_pow : R_tilde ^ (m + 1) = r_pow := by
    dsimp only [R_tilde]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pow_pos.le]
    push_cast; rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hR_tilde_mem : R_tilde ∈ Set.Ioo ((1 - δ) * R) R := by
    have hpow_lo : ((1 - δ) * R) ^ (m + 1) < R_tilde ^ (m + 1) := by
      rw [hR_tilde_pow, mul_pow]
      simpa [δ_pow, R_pow] using hr_pow_mem.1
    have hpow_hi : R_tilde ^ (m + 1) < R ^ (m + 1) := by
      rw [hR_tilde_pow]; exact hr_pow_mem.2
    exact ⟨lt_of_pow_lt_pow_left₀ (m + 1) hR_tilde_pos.le hpow_lo,
      lt_of_pow_lt_pow_left₀ (m + 1) hR.le hpow_hi⟩
  refine ⟨R_tilde, hR_tilde_mem, fun z hz_norm ↦ ?_⟩
  let w : ℂ := z ^ (m + 1)
  have hw_norm : ‖w‖ = r_pow := by rw [norm_pow, hz_norm, hR_tilde_pow]
  have hfw_lb := hr_pow_lb w hw_norm
  have hfw_ne0 : f w ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hfw_lb)
  have hwtc : ((-w) • A).nuclearENorm < ∞ :=
    (ContinuousLinearMap.nuclearENorm_smul (-w) A).symm ▸ ENNReal.mul_lt_top eNorm_lt_top hA_tc
  have hw_unit : IsUnit (1 - w • A) := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact (ContinuousLinearMap.isUnit_one_add_iff_fredholmDet_ne_zero hwtc).mpr hfw_ne0
  obtain ⟨uA, huA⟩ := hw_unit
  let Sm : H →L[ℂ] H := ∑ k ∈ Finset.range (m + 1), (z • B) ^ k
  have hSm_left : (1 - z • B) * Sm = 1 - w • A := by
    have hid := congrArg Neg.neg (mul_geom_sum (z • B) (m + 1))
    rw [← neg_mul, neg_sub] at hid
    simpa [Sm, A, w, smul_pow] using hid
  have hSm_right : Sm * (1 - z • B) = 1 - w • A := by
    have hid := congrArg Neg.neg (geom_sum_mul (z • B) (m + 1))
    rw [← mul_neg, neg_sub] at hid
    simpa [Sm, A, w, smul_pow] using hid
  have hz_unit : IsUnit (1 - z • B) := by
    refine ⟨⟨1 - z • B, Sm * (↑(uA⁻¹) : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, hSm_left, ← huA]; exact uA.mul_inv
    · have hcomm : Commute Sm (↑(uA⁻¹) : H →L[ℂ] H) := by
        have h1 : Commute Sm (1 - w • A) := by
          change Sm * (1 - w • A) = (1 - w • A) * Sm
          calc Sm * (1 - w • A) = Sm * ((1 - z • B) * Sm) := by rw [hSm_left]
            _ = (Sm * (1 - z • B)) * Sm := (mul_assoc _ _ _).symm
            _ = (1 - w • A) * Sm := by rw [hSm_right]
        rw [← huA] at h1
        exact h1.units_inv_right
      rw [hcomm.eq, mul_assoc, hSm_right, ← huA]; exact uA.inv_mul
  have hinv_eq : Ring.inverse (1 - z • B) = Sm * (↑(uA⁻¹) : H →L[ℂ] H) := by
    have hmul : (1 - z • B) * (Sm * (↑(uA⁻¹) : H →L[ℂ] H)) = 1 := by
      rw [← mul_assoc, hSm_left, ← huA]; exact uA.mul_inv
    simpa [← mul_assoc, Ring.inverse_mul_cancel _ hz_unit] using
      (congrArg (fun T : H →L[ℂ] H ↦ Ring.inverse (1 - z • B) * T) hmul).symm
  have hSm_le : ‖Sm‖ ≤ ((m : ℝ) + 1) * (1 + R_tilde * ‖B‖) ^ m := by
    have hbase : 1 ≤ 1 + R_tilde * ‖B‖ := le_add_of_nonneg_right (by positivity)
    calc ‖Sm‖ ≤ ∑ k ∈ Finset.range (m + 1), ‖(z • B) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (m + 1), (1 + R_tilde * ‖B‖) ^ m := Finset.sum_le_sum fun k hk ↦ by
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simpa using clm_norm_one_le'.trans (one_le_pow₀ hbase)
          · exact ((norm_pow_le' _ hk0).trans (pow_le_pow_left₀ (norm_nonneg _)
              ((norm_smul_le z B).trans (by rw [hz_norm]; exact le_add_of_nonneg_left zero_le_one))
              k)).trans (pow_le_pow_right₀ hbase (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      _ = ((m : ℝ) + 1) * (1 + R_tilde * ‖B‖) ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
  have hdet_inv : ‖f w‖ * ‖((uA⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤
      Real.exp (betaIntegral (countingFun A) 0 γ (R_tilde ^ (m + 1)) * R_tilde ^ α) := by
    have h1 : ‖f w‖ * ‖((uA⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤
        ∏' n : ℕ, (1 + r_pow * (A.singularValue n : ℝ)) := by
      have h0 := ContinuousLinearMap.norm_fredholmDet_mul_inv_le_tprod hA_tc w uA huA
      rwa [hw_norm] at h0
    have h2 : ∏' n : ℕ, (1 + r_pow * (A.singularValue n : ℝ)) ≤
        Real.exp (betaIntegral (countingFun A) 0 γ r_pow * r_pow ^ γ) :=
      tprod_one_add_mul_singularValue_le_exp_beta hAc hγ0 hγ1 hcount hr_pow_pos
    refine (h1.trans h2).trans_eq ?_
    rw [← hR_tilde_pow, ← Real.rpow_natCast R_tilde (m + 1),
      ← Real.rpow_mul hR_tilde_pos.le,
      show ((m + 1 : ℕ) : ℝ) * γ = α by dsimp [γ]; push_cast; field_simp]
  have hlog_M_eq : Real.log M = L_M := Real.log_exp L_M
  have hR_max_le : R_max ≤ σ * R_tilde ^ (m + 1) := by
    have hR_le : R ≤ R_tilde / (1 - δ) := (le_div_iff₀ h1mδ0).mpr (by linarith [hR_tilde_mem.1])
    have hpow_le' : R_pow ≤ R_tilde ^ (m + 1) / (1 - δ) ^ (m + 1) := by
      rw [← div_pow]; exact pow_le_pow_left₀ hR.le hR_le (m + 1)
    calc R_max = 2 * Real.exp 1 * R_pow := rfl
      _ ≤ 2 * Real.exp 1 * (R_tilde ^ (m + 1) / (1 - δ) ^ (m + 1)) := by gcongr
      _ = (2 * Real.exp 1 / (1 - δ) ^ (m + 1)) * R_tilde ^ (m + 1) := by ring
      _ ≤ σ * R_tilde ^ (m + 1) := mul_le_mul_of_nonneg_right hσ (by positivity)
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have hLM_le : L_M ≤ betaIntegral (countingFun A) 0 γ (σ * R_tilde ^ (m + 1)) *
      σ ^ γ * R_tilde ^ α := by
    have hmono := betaIntegral_zero_mul_rpow_mono ht₀ hA_mono hzero hγ0 hγ1 hcount hR_max hR_max_le
    refine hmono.trans_eq ?_
    rw [Real.mul_rpow hσ_pos.le (by positivity), ← Real.rpow_natCast R_tilde (m + 1),
      ← Real.rpow_mul hR_tilde_pos.le,
      show ((m + 1 : ℕ) : ℝ) * γ = α by dsimp [γ]; push_cast; field_simp]
    ring
  have hlog_const_le : 2 + 2 * Real.log (8 * Real.exp 1 / δ_pow) ≤
      2 + 2 * Real.log (8 * Real.exp 1 / δ) := by
    gcongr
  have hlog_const_nn : 0 ≤ 2 + 2 * Real.log (8 * Real.exp 1 / δ_pow) := by
    have hgt1 : 1 ≤ 8 * Real.exp 1 / δ_pow := (one_le_div hδ_pow0).mpr <|
      hδ_pow1.le.trans (by linarith [Real.one_le_exp zero_le_one])
    have hlog_nn : 0 ≤ Real.log (8 * Real.exp 1 / δ_pow) := Real.log_nonneg hgt1
    linarith
  have hfw_inv_le : ‖f w‖⁻¹ ≤ Real.exp ((2 + 2 * Real.log (8 * Real.exp 1 / δ)) *
      betaIntegral (countingFun A) 0 γ (σ * R_tilde ^ (m + 1)) * σ ^ γ * R_tilde ^ α) := by
    have h1 : ‖f w‖⁻¹ ≤ Real.exp ((2 + 2 * Real.log (8 * Real.exp 1 / δ_pow)) * L_M) := by
      rw [hlog_M_eq] at hfw_lb
      rw [inv_le_comm₀ (norm_pos_iff.mpr hfw_ne0) (Real.exp_pos _), ← Real.exp_neg]
      exact le_of_eq_of_le (congrArg Real.exp (by ring)) hfw_lb
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have h2 : (2 + 2 * Real.log (8 * Real.exp 1 / δ_pow)) * L_M ≤
        (2 + 2 * Real.log (8 * Real.exp 1 / δ)) * L_M :=
      mul_le_mul_of_nonneg_right hlog_const_le hL_M_nn
    refine h2.trans ?_
    have hconst2_nn : 0 ≤ 2 + 2 * Real.log (8 * Real.exp 1 / δ) :=
      hlog_const_nn.trans hlog_const_le
    exact (mul_le_mul_of_nonneg_left hLM_le hconst2_nn).trans_eq (by ring)
  have huA_inv_le : ‖((uA⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤
      Real.exp (annularGamma B α δ σ R_tilde * R_tilde ^ α) := by
    calc ‖((uA⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖
        = ‖f w‖⁻¹ * (‖f w‖ * ‖((uA⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖) := by
          field_simp [norm_ne_zero_iff.mpr hfw_ne0]
      _ ≤ Real.exp ((2 + 2 * Real.log (8 * Real.exp 1 / δ)) *
            betaIntegral (countingFun A) 0 γ (σ * R_tilde ^ (m + 1)) * σ ^ γ * R_tilde ^ α) *
          Real.exp (betaIntegral (countingFun A) 0 γ (R_tilde ^ (m + 1)) * R_tilde ^ α) :=
          mul_le_mul hfw_inv_le hdet_inv (by positivity) (by positivity)
      _ = Real.exp (annularGamma B α δ σ R_tilde * R_tilde ^ α) := by
          rw [← Real.exp_add, annularGamma_def]; congr 1
          dsimp only [m, γ, A]; ring
  refine ⟨hz_unit, ?_⟩
  rw [hinv_eq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hSm_le huA_inv_le (norm_nonneg _) (by positivity))

/-- **Hankel arc norm bound (`\label{13b}`, Section 3.5 line 1028)**:
from a circle resolvent bound on $|z| = r \ge \max(1, \|B\|^{-1})$, the Hankel arc integral
along $|z| = r, |\arg z| \le \theta + \varepsilon$ satisfies $\|\text{arc}\| \le C r^{m+1}$ times
$\exp(r^\alpha (\gamma_{\text{val}} - t \cos(\alpha (\theta + \varepsilon))))$. -/
theorem norm_hankelArcIntegral_le_of_resolvent_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {B : H →L[ℂ] H} {α θ ε t r γ_val : ℝ}
    (hα : 0 < α) (hθ0 : 0 ≤ θ) (hε0 : 0 < ε) (hθε : θ + ε < Real.pi / 2)
    (hθα : θ + ε < Real.pi / (2 * α)) (ht : 0 < t) (hr1 : 1 ≤ r)
    (hres : ∀ z : ℂ, ‖z‖ = r → ‖Ring.inverse (1 - z • B)‖ ≤
      ((⌊α⌋₊ : ℝ) + 1) * (1 + r * ‖B‖) ^ ⌊α⌋₊ * Real.exp (γ_val * r ^ α)) (f : H) :
    ‖hankelArcIntegral (resolventKernel B α t f) r (θ + ε)‖ ≤
      (2 * (θ + ε) * ‖B‖ * ‖f‖ * ((⌊α⌋₊ : ℝ) + 1) * (1 + ‖B‖) ^ ⌊α⌋₊) * r ^ (⌊α⌋₊ + 1) *
        Real.exp (r ^ α * (γ_val - t * Real.cos (α * (θ + ε)))) := by
  let φ : ℝ := θ + ε
  have hφ_pos : 0 < φ := add_pos_of_nonneg_of_pos hθ0 hε0
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hcos_pos : 0 < Real.cos (α * φ) := Real.cos_pos_of_mem_Ioo <| abs_lt.mp <| by
    rw [abs_of_pos (mul_pos hα hφ_pos)]
    have hlt := mul_lt_mul_of_pos_left hθα hα
    rwa [show α * (Real.pi / (2 * α)) = Real.pi / 2 by field_simp [hα.ne']] at hlt
  let C_fac : ℝ := ‖B‖ * ‖f‖ * ((⌊α⌋₊ : ℝ) + 1) * (1 + ‖B‖) ^ ⌊α⌋₊
  let M : ℝ := C_fac * r ^ (⌊α⌋₊ + 1) * Real.exp (r ^ α * (γ_val - t * Real.cos (α * φ)))
  have hpt : ∀ ψ ∈ Set.uIoc (-φ) φ,
      ‖(Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) •
        resolventKernel B α t f ((r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))‖ ≤ M := by
    intro ψ hψ
    rw [Set.uIoc_of_le (by linarith : -φ ≤ φ)] at hψ
    have hψ_le : |ψ| ≤ φ := abs_le.mpr ⟨hψ.1.le, hψ.2⟩
    let uψ : ℂ := Complex.exp (Complex.I * (ψ : ℂ))
    have huψ_norm : ‖uψ‖ = 1 := by
      dsimp only [uψ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    let z : ℂ := (r : ℂ) * uψ
    have hz_norm : ‖z‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, huψ_norm, mul_one]
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hz_norm.symm ▸ hr0)
    have hψ_pi : |ψ| < Real.pi := hψ_le.trans_lt (hθε.trans (by linarith [Real.pi_pos]))
    have huψ_arg : uψ.arg = ψ := by
      dsimp only [uψ]
      rw [Complex.arg_exp, show (Complex.I * (ψ : ℂ)).im = ψ by simp,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos, (abs_lt.mp hψ_pi).1],
          by linarith [Real.pi_pos, (abs_lt.mp hψ_pi).2]⟩]
    have hz_arg : z.arg = ψ := by dsimp only [z]; rw [Complex.arg_real_mul uψ hr0, huψ_arg]
    have hz_re_cpow : (z ^ (α : ℂ)).re = r ^ α * Real.cos (α * ψ) := by
      rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re, hz_norm,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.log_im,
        hz_arg, mul_comm ψ α, Real.rpow_def_of_pos hr0, mul_comm (Real.log r) α]
    have hcos_le : Real.cos (α * φ) ≤ Real.cos (α * ψ) := by
      rw [← Real.cos_abs (α * ψ)]
      have hαφ_lt : α * φ < Real.pi / 2 := by
        have h2 := mul_lt_mul_of_pos_left hθα hα
        rwa [show α * (Real.pi / (2 * α)) = Real.pi / 2 by field_simp [hα.ne']] at h2
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [hαφ_lt, Real.pi_pos])
        (by rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left hψ_le hα.le)
    have hexp_norm : ‖Complex.exp (-(z ^ (α : ℂ)) * (t : ℂ))‖ ≤
        Real.exp (-t * Real.cos (α * φ) * r ^ α) := by
      rw [Complex.norm_exp, show (-(z ^ (α : ℂ)) * (t : ℂ)).re = -(t * (z ^ (α : ℂ)).re) by
        simp [Complex.mul_re, Complex.neg_re, mul_comm]]
      refine Real.exp_le_exp.mpr ?_
      rw [hz_re_cpow]
      have hmul : t * (r ^ α * Real.cos (α * φ)) ≤ t * (r ^ α * Real.cos (α * ψ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_le (Real.rpow_nonneg hr0.le _))
          ht.le
      linarith
    have h1rB : 1 + r * ‖B‖ ≤ r * (1 + ‖B‖) := by nlinarith [norm_nonneg B]
    have hpow_1rB : (1 + r * ‖B‖) ^ ⌊α⌋₊ ≤ r ^ ⌊α⌋₊ * (1 + ‖B‖) ^ ⌊α⌋₊ :=
      (pow_le_pow_left₀ (by positivity) h1rB _).trans_eq (mul_pow _ _ _)
    have hpre_norm : ‖Complex.I * (r : ℂ) * uψ‖ = r := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, huψ_norm, mul_one]
    have hres_z := hres z hz_norm
    have hBres_le : ‖B (Ring.inverse (1 - z • B) f)‖ ≤
        ‖B‖ * ‖f‖ * ((⌊α⌋₊ : ℝ) + 1) * (1 + ‖B‖) ^ ⌊α⌋₊ * r ^ ⌊α⌋₊ *
          Real.exp (γ_val * r ^ α) := by
      calc ‖B (Ring.inverse (1 - z • B) f)‖
          ≤ ‖B‖ * ‖Ring.inverse (1 - z • B) f‖ := B.le_opNorm _
        _ ≤ ‖B‖ * (‖Ring.inverse (1 - z • B)‖ * ‖f‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖B‖ * ((((⌊α⌋₊ : ℝ) + 1) * (1 + r * ‖B‖) ^ ⌊α⌋₊ *
              Real.exp (γ_val * r ^ α)) * ‖f‖) := by gcongr
        _ ≤ ‖B‖ * ((((⌊α⌋₊ : ℝ) + 1) * (r ^ ⌊α⌋₊ * (1 + ‖B‖) ^ ⌊α⌋₊) *
              Real.exp (γ_val * r ^ α)) * ‖f‖) := by gcongr
        _ = _ := by ring
    rw [norm_smul, hpre_norm, resolventKernel_def, norm_smul]
    calc r * (‖Complex.exp (-(z ^ (α : ℂ)) * (t : ℂ))‖ * ‖B (Ring.inverse (1 - z • B) f)‖)
        ≤ r * (Real.exp (-t * Real.cos (α * φ) * r ^ α) *
            (‖B‖ * ‖f‖ * ((⌊α⌋₊ : ℝ) + 1) * (1 + ‖B‖) ^ ⌊α⌋₊ * r ^ ⌊α⌋₊ *
              Real.exp (γ_val * r ^ α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexp_norm hBres_le (norm_nonneg _)
            (Real.exp_pos _).le) hr0.le
      _ = M := by
          dsimp only [M, C_fac]
          rw [show Real.exp (-t * Real.cos (α * φ) * r ^ α) *
              (‖B‖ * ‖f‖ * ((⌊α⌋₊ : ℝ) + 1) * (1 + ‖B‖) ^ ⌊α⌋₊ * r ^ ⌊α⌋₊ *
                Real.exp (γ_val * r ^ α)) =
              (‖B‖ * ‖f‖ * ((⌊α⌋₊ : ℝ) + 1) * (1 + ‖B‖) ^ ⌊α⌋₊) * r ^ ⌊α⌋₊ *
                (Real.exp (γ_val * r ^ α) * Real.exp (-t * Real.cos (α * φ) * r ^ α)) by ring,
            ← Real.exp_add, show γ_val * r ^ α + -t * Real.cos (α * φ) * r ^ α =
              r ^ α * (γ_val - t * Real.cos (α * φ)) by ring, pow_succ]
          ring
  rw [hankelArcIntegral_def]
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (by linarith : 0 ≤ φ - -φ), show φ - -φ = 2 * φ by ring] at hint_bd
  exact hint_bd.trans_eq (by dsimp only [M, C_fac, φ]; ring)

end

end Papers.arxiv_2303_11627
