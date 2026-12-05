module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Bunimovich, Yaofeng Su,
   "Estimates of constants in the limit theorems for chaotic dynamical systems",
   arXiv:2306.15057 (v1), https://arxiv.org/abs/2306.15057. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2306_15057.MartingaleCoboundary

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Quantitative Large Deviations Principle and Strong Law of Large Numbers

Formalizes under standard Lean axioms the Azuma–Hoeffding concentration inequality for bounded
martingale differences, the quantitative large deviations upper bound (Theorem `\label{deviation}`),
and the quantitative strong law of large numbers with finite $L^1$ exceedance count
(Theorem `\label{largenumber}`) from Leonid A. Bunimovich and Yaofeng Su, *Estimates of constants in
the limit theorems for chaotic dynamical systems*, `arXiv:2306.15057v1`.

## Main declarations

- `cosh_le_exp_half_sq`, `condExp_exp_mul_le`, `integral_exp_fwdMartingale_le`,
  `azuma_hoeffding_fwdMartingale`.
- `ldpErrorBound`, `large_deviation_estimate_le`.
- `sllnBadEvent`, `sllnExceedanceCount`, `sllnExceedanceCountPos`,
  `summable_nat_mul_exp_neg_rpow`, `lintegral_sllnExceedanceCountPos_le`,
  `lintegral_sllnExceedanceCount_le`, `slln_almost_everywhere`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2306.15057v1`), Section 2
Theorems `\label{deviation}` (lines 259–267) and `\label{largenumber}` (lines 272–276), and
Section 3 proofs (lines 393–419).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_15057

/-! ### 1. Conditional Hoeffding lemma and Azuma–Hoeffding inequality -/

section AzumaHoeffding

/-- Elementary hyperbolic cosine bound $\cosh x \le \exp(x^2 / 2)$. -/
theorem cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) :=
  Real.cosh_le_exp_half_sq x

/-- Conditional Hoeffding lemma: if $Y$ is integrable, $|Y| \le B$, and
$\mathbb{E}[Y \mid \mathcal{G}] = 0$ almost surely, then
$\mathbb{E}[\exp(t Y) \mid \mathcal{G}] \le \exp(t^2 B^2 / 2)$ almost surely. -/
theorem condExp_exp_mul_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Y : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B) (hY_int : Integrable Y μ)
    (hY_bound : ∀ ω, |Y ω| ≤ B) (hY_zero : μ[Y | m] =ᵐ[μ] 0) (t : ℝ) :
    μ[fun ω ↦ Real.exp (t * Y ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (t ^ 2 * B ^ 2 / 2) := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hY0 : ∀ ω, Y ω = 0 := fun ω ↦ abs_nonpos_iff.mp (hY_bound ω)
    have hexp1 : (fun ω ↦ Real.exp (t * Y ω)) = fun _ ↦ (1 : ℝ) := by
      ext ω; simp [hY0 ω]
    rw [hexp1, condExp_const (m₀ := m₀) hm (1 : ℝ)]
    exact Eventually.of_forall fun _ ↦ by norm_num
  · have hpt : ∀ ω : Ω, Real.exp (t * Y ω) ≤
        Real.cosh (t * B) + ((Real.exp (t * B) - Real.exp (-(t * B))) / (2 * B)) * Y ω := by
      intro ω
      have hab := abs_le.mp (hY_bound ω)
      have ha : 0 ≤ (B + Y ω) / (2 * B) := div_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ (B - Y ω) / (2 * B) := div_nonneg (by linarith) (by linarith)
      have hab1 : (B + Y ω) / (2 * B) + (B - Y ω) / (2 * B) = 1 := by
        field_simp [hB_pos.ne']; ring
      have hid : ((B + Y ω) / (2 * B)) • (t * B) + ((B - Y ω) / (2 * B)) • (-(t * B)) =
          t * Y ω := by
        simp only [smul_eq_mul]; field_simp [hB_pos.ne']; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (t * B)) (Set.mem_univ (-(t * B))) ha hb hab1
      rw [hid] at hconv
      simp only [smul_eq_mul] at hconv
      refine hconv.trans_eq ?_
      rw [Real.cosh_eq (t * B)]
      field_simp [hB_pos.ne']
      ring
    set c₀ : ℝ := Real.cosh (t * B)
    set c₁ : ℝ := (Real.exp (t * B) - Real.exp (-(t * B))) / (2 * B)
    have hf_meas : @AEStronglyMeasurable Ω ℝ _ m₀ _ (fun ω ↦ Real.exp (t * Y ω)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable (hY_int.aestronglyMeasurable.const_mul t)
    have hf_int : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ := by
      refine Integrable.mono' (integrable_const (Real.exp (|t| * B))) hf_meas
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      calc t * Y ω ≤ |t * Y ω| := le_abs_self _
        _ = |t| * |Y ω| := abs_mul t (Y ω)
        _ ≤ |t| * B := mul_le_mul_of_nonneg_left (hY_bound ω) (abs_nonneg t)
    have hg_int : Integrable (fun ω ↦ c₀ + c₁ * Y ω) μ :=
      (integrable_const c₀).add (hY_int.const_mul c₁)
    have hce_mono := condExp_mono (m := m) hf_int hg_int (Eventually.of_forall hpt)
    have hce_lin : μ[fun ω ↦ c₀ + c₁ * Y ω | m] =ᵐ[μ] fun _ ↦ c₀ := by
      have hadd := condExp_add (integrable_const c₀) (hY_int.const_mul c₁) m
      have hsmul : μ[fun ω ↦ c₁ * Y ω | m] =ᵐ[μ] c₁ • μ[Y | m] := condExp_smul c₁ Y m
      filter_upwards [hadd, hsmul, hY_zero] with ω h1 h2 h3
      change μ[(fun _ ↦ c₀) + (fun ω ↦ c₁ * Y ω) | m] ω = c₀
      rw [h1, Pi.add_apply, condExp_const (m₀ := m₀) hm c₀, h2, Pi.smul_apply, h3, Pi.zero_apply,
        smul_zero, add_zero]
    have hcosh : c₀ ≤ Real.exp (t ^ 2 * B ^ 2 / 2) := by
      have hsq : (t * B) ^ 2 / 2 = t ^ 2 * B ^ 2 / 2 := by ring
      exact (cosh_le_exp_half_sq (t * B)).trans_eq (congrArg Real.exp hsq)
    filter_upwards [hce_mono, hce_lin] with ω h1 h2
    exact (h1.trans_eq h2).trans hcosh

private lemma continuous_fwdMartingaleDiff_aux {S : Type*} [Fintype S]
    {ϕ_p ϕ : ShiftSpace S → ℝ} (hcont : Continuous ϕ_p) (hϕ : Continuous ϕ) (M j : ℕ) :
    Continuous (fwdMartingaleDiff ϕ_p ϕ M j) := by
  change Continuous (fun x ↦ if j ≤ M then revMartingaleDiff ϕ_p ϕ (M - j) (leftShift^[M - j] x)
    else 0)
  split_ifs
  · exact (continuous_revMartingaleDiff hcont hϕ (M - j)).comp
      (continuous_leftShift.iterate (M - j))
  · exact continuous_const

private lemma continuous_fwdMartingale_aux {S : Type*} [Fintype S]
    {ϕ_p ϕ : ShiftSpace S → ℝ} (hcont : Continuous ϕ_p) (hϕ : Continuous ϕ) (M k : ℕ) :
    Continuous (fwdMartingale ϕ_p ϕ M k) := by
  induction k with
  | zero =>
    change Continuous (fun _ : ShiftSpace S ↦ (0 : ℝ))
    exact continuous_const
  | succ k ih =>
    have heq : fwdMartingale ϕ_p ϕ M (k + 1) =
        fun x ↦ fwdMartingale ϕ_p ϕ M k x + fwdMartingaleDiff ϕ_p ϕ M k x := by
      ext x; exact Finset.sum_range_succ _ k
    rw [heq]
    exact ih.add (continuous_fwdMartingaleDiff_aux hcont hϕ M k)

private lemma stronglyMeasurable_fwdMartingale_aux {S : Type*} [Fintype S]
    {ϕ_p ϕ : ShiftSpace S → ℝ} (hcont : Continuous ϕ_p) (hϕ : Continuous ϕ) (M k : ℕ) :
    StronglyMeasurable[fwdFiltration S M k] (fwdMartingale ϕ_p ϕ M k) :=
  Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
    (stronglyMeasurable_fwdMartingaleDiff hcont hϕ M j).mono
      ((fwdFiltration S M).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))

/-- Moment generating function bound $\int \exp(t S_k) \, d\mu \le \exp(t^2 k B^2 / 2)$ for the
time-reversed forward martingale `fwdMartingale ϕ_p ϕ M k`. -/
theorem integral_exp_fwdMartingale_le {S : Type*} [Fintype S]
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ)
    {B : ℝ} (hB : 0 ≤ B) (M : ℕ)
    (hbound : ∀ j, ∀ x, |fwdMartingaleDiff ϕ_p ϕ M j x| ≤ B)
    (k : ℕ) (t : ℝ) :
    ∫ x, Real.exp (t * fwdMartingale ϕ_p ϕ M k x) ∂μ ≤
      Real.exp (t ^ 2 * (k : ℝ) * B ^ 2 / 2) := by
  have : IsProbabilityMeasure μ := hμ.1
  induction k with
  | zero =>
    simp [fwdMartingale_zero]
  | succ k ih =>
    have hsplit : (fun x ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M (k + 1) x)) =
        (fun x ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M k x)) *
          (fun x ↦ Real.exp (t * fwdMartingaleDiff ϕ_p ϕ M k x)) := by
      ext x
      have hsucc : fwdMartingale ϕ_p ϕ M (k + 1) x =
          fwdMartingale ϕ_p ϕ M k x + fwdMartingaleDiff ϕ_p ϕ M k x :=
        Finset.sum_range_succ _ k
      rw [hsucc, mul_add, Real.exp_add, Pi.mul_apply]
    have hSk_cont : Continuous (fun x ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M k x)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_fwdMartingale_aux hcont hϕ M k))
    have hYk_cont : Continuous (fun x ↦ Real.exp (t * fwdMartingaleDiff ϕ_p ϕ M k x)) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_fwdMartingaleDiff_aux hcont hϕ M k))
    have hSk_int : Integrable (fun x ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M k x)) μ :=
      hSk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hYk_int : Integrable (fun x ↦ Real.exp (t * fwdMartingaleDiff ϕ_p ϕ M k x)) μ :=
      hYk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hprod_int : Integrable ((fun x ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M k x)) *
        (fun x ↦ Real.exp (t * fwdMartingaleDiff ϕ_p ϕ M k x))) μ :=
      (hSk_cont.mul hYk_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hSk_sm : StronglyMeasurable[fwdFiltration S M k]
        (fun x ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M k x)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
        (stronglyMeasurable_fwdMartingale_aux hcont hϕ M k)
    have hdiff_int : Integrable (fwdMartingaleDiff ϕ_p ϕ M k) μ :=
      (continuous_fwdMartingaleDiff_aux hcont hϕ M k).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hce_step : μ[(fun x ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M k x)) *
        (fun x ↦ Real.exp (t * fwdMartingaleDiff ϕ_p ϕ M k x)) | fwdFiltration S M k] ≤ᵐ[μ]
        fun x ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M k x) * Real.exp (t ^ 2 * B ^ 2 / 2) := by
      have hpull := condExp_mul_of_stronglyMeasurable_left hSk_sm hprod_int hYk_int
      have hhoeff := condExp_exp_mul_le ((fwdFiltration S M).le k) hB hdiff_int
        (hbound k) (condExp_fwdMartingaleDiff_eq_zero hcont hnorm hμ hϕ M k) t
      filter_upwards [hpull, hhoeff] with x h1 h2
      rw [h1, Pi.mul_apply]
      exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have hrhs_int : Integrable
        (fun x ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M k x) * Real.exp (t ^ 2 * B ^ 2 / 2)) μ :=
      hSk_int.mul_const _
    calc ∫ x, Real.exp (t * fwdMartingale ϕ_p ϕ M (k + 1) x) ∂μ
        = ∫ x, ((fun y ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M k y)) *
            (fun y ↦ Real.exp (t * fwdMartingaleDiff ϕ_p ϕ M k y))) x ∂μ := by rw [hsplit]
      _ = ∫ x, μ[(fun y ↦ Real.exp (t * fwdMartingale ϕ_p ϕ M k y)) *
            (fun y ↦ Real.exp (t * fwdMartingaleDiff ϕ_p ϕ M k y)) | fwdFiltration S M k] x ∂μ :=
          (integral_condExp ((fwdFiltration S M).le k)).symm
      _ ≤ ∫ x, Real.exp (t * fwdMartingale ϕ_p ϕ M k x) * Real.exp (t ^ 2 * B ^ 2 / 2) ∂μ :=
          integral_mono_ae integrable_condExp hrhs_int hce_step
      _ = (∫ x, Real.exp (t * fwdMartingale ϕ_p ϕ M k x) ∂μ) * Real.exp (t ^ 2 * B ^ 2 / 2) :=
          integral_mul_const _ _
      _ ≤ Real.exp (t ^ 2 * (k : ℝ) * B ^ 2 / 2) * Real.exp (t ^ 2 * B ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * ((k + 1 : ℕ) : ℝ) * B ^ 2 / 2) := by
          rw [← Real.exp_add]; push_cast; congr 1; ring

/-- Two-sided Azuma–Hoeffding concentration inequality for `fwdMartingale ϕ_p ϕ M k`:
$$\mu\{x : |S_k(x)| \ge u\} \le 2 \exp\Big(-\frac{u^2}{2 k B^2}\Big)$$
for $u > 0$, $B > 0$, and $k \le M + 1$. -/
theorem azuma_hoeffding_fwdMartingale {S : Type*} [Fintype S]
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ)
    {B : ℝ} (hB : 0 < B) (M : ℕ)
    (hbound : ∀ j ≤ M, ∀ x, |fwdMartingaleDiff ϕ_p ϕ M j x| ≤ B)
    (k : ℕ) (hk : k ≤ M + 1) {u : ℝ} (hu : 0 < u) :
    μ.real {x | u ≤ |fwdMartingale ϕ_p ϕ M k x|} ≤
      2 * Real.exp (- (u ^ 2 / (2 * (k : ℝ) * B ^ 2))) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hall_bound : ∀ j, ∀ x, |fwdMartingaleDiff ϕ_p ϕ M j x| ≤ B := fun j x ↦ by
    by_cases hj : j ≤ M
    · exact hbound j hj x
    · rw [fwdMartingaleDiff_of_gt ϕ_p ϕ (not_le.mp hj), abs_zero]; exact hB.le
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hemp : {x : ShiftSpace S | u ≤ |fwdMartingale ϕ_p ϕ M 0 x|} = ∅ := by
      ext x; simp [fwdMartingale_zero, not_le.mpr hu]
    rw [hemp, measureReal_empty]
    positivity
  · have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hden_pos : 0 < (k : ℝ) * B ^ 2 := mul_pos hk_real (sq_pos_of_pos hB)
    set t : ℝ := u / ((k : ℝ) * B ^ 2)
    have ht_pos : 0 < t := div_pos hu hden_pos
    have htail_one : ∀ (s : ℝ), (∫ y, Real.exp (s * fwdMartingale ϕ_p ϕ M k y) ∂μ ≤
        Real.exp (t ^ 2 * (k : ℝ) * B ^ 2 / 2)) →
        μ.real {x | u ≤ (s / t) * fwdMartingale ϕ_p ϕ M k x} ≤
          Real.exp (- (u ^ 2 / (2 * (k : ℝ) * B ^ 2))) := fun s hmgf ↦ by
      have hsub : {x | u ≤ (s / t) * fwdMartingale ϕ_p ϕ M k x} ⊆
          {x | Real.exp (t * u) ≤ Real.exp (s * fwdMartingale ϕ_p ϕ M k x)} := by
        intro x hx
        change u ≤ (s / t) * fwdMartingale ϕ_p ϕ M k x at hx
        change Real.exp (t * u) ≤ Real.exp (s * fwdMartingale ϕ_p ϕ M k x)
        rw [Real.exp_le_exp]
        have hmul := mul_le_mul_of_nonneg_left hx ht_pos.le
        rwa [← mul_assoc, mul_div_cancel₀ _ ht_pos.ne'] at hmul
      have hmeas_le : μ.real {x | u ≤ (s / t) * fwdMartingale ϕ_p ϕ M k x} ≤
          μ.real {x | Real.exp (t * u) ≤ Real.exp (s * fwdMartingale ϕ_p ϕ M k x)} :=
        measureReal_mono hsub
      have hint_exp : Integrable (fun x ↦ Real.exp (s * fwdMartingale ϕ_p ϕ M k x)) μ :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fwdMartingale_aux hcont hϕ M k))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint_exp (Real.exp (t * u))
      have hprod : Real.exp (t * u) * μ.real {x | u ≤ (s / t) * fwdMartingale ϕ_p ϕ M k x} ≤
          Real.exp (t ^ 2 * (k : ℝ) * B ^ 2 / 2) :=
        (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans (hmarkov.trans hmgf)
      have hexp_alg : t ^ 2 * (k : ℝ) * B ^ 2 / 2 - t * u =
          - (u ^ 2 / (2 * (k : ℝ) * B ^ 2)) := by
        dsimp [t]; field_simp [hk_real.ne', hB.ne']; ring
      calc μ.real {x | u ≤ (s / t) * fwdMartingale ϕ_p ϕ M k x}
          ≤ Real.exp (t ^ 2 * (k : ℝ) * B ^ 2 / 2) / Real.exp (t * u) :=
            (le_div_iff₀' (Real.exp_pos _)).mpr hprod
        _ = Real.exp (t ^ 2 * (k : ℝ) * B ^ 2 / 2 - t * u) := (Real.exp_sub _ _).symm
        _ = Real.exp (- (u ^ 2 / (2 * (k : ℝ) * B ^ 2))) := by rw [hexp_alg]
    have hpos_tail : μ.real {x | u ≤ fwdMartingale ϕ_p ϕ M k x} ≤
        Real.exp (- (u ^ 2 / (2 * (k : ℝ) * B ^ 2))) := by
      have h1 := htail_one t
        (integral_exp_fwdMartingale_le hcont hnorm hμ hϕ hB.le M hall_bound k t)
      simpa [div_self ht_pos.ne'] using h1
    have hneg_tail : μ.real {x | u ≤ -fwdMartingale ϕ_p ϕ M k x} ≤
        Real.exp (- (u ^ 2 / (2 * (k : ℝ) * B ^ 2))) := by
      have h2 := htail_one (-t)
        ((integral_exp_fwdMartingale_le hcont hnorm hμ hϕ hB.le M hall_bound k (-t)).trans_eq
          (by ring_nf))
      have hdiv : -t / t = -1 := by field_simp [ht_pos.ne']
      simpa [hdiv] using h2
    have hunion : {x | u ≤ |fwdMartingale ϕ_p ϕ M k x|} ⊆
        {x | u ≤ fwdMartingale ϕ_p ϕ M k x} ∪ {x | u ≤ -fwdMartingale ϕ_p ϕ M k x} := by
      intro x hx
      change u ≤ |fwdMartingale ϕ_p ϕ M k x| at hx
      exact le_abs.mp hx
    calc μ.real {x | u ≤ |fwdMartingale ϕ_p ϕ M k x|}
        ≤ μ.real ({x | u ≤ fwdMartingale ϕ_p ϕ M k x} ∪
            {x | u ≤ -fwdMartingale ϕ_p ϕ M k x}) := measureReal_mono hunion
      _ ≤ μ.real {x | u ≤ fwdMartingale ϕ_p ϕ M k x} +
            μ.real {x | u ≤ -fwdMartingale ϕ_p ϕ M k x} := measureReal_union_le _ _
      _ ≤ Real.exp (- (u ^ 2 / (2 * (k : ℝ) * B ^ 2))) +
            Real.exp (- (u ^ 2 / (2 * (k : ℝ) * B ^ 2))) := add_le_add hpos_tail hneg_tail
      _ = 2 * Real.exp (- (u ^ 2 / (2 * (k : ℝ) * B ^ 2))) := by ring

end AzumaHoeffding

/-! ### 2. Quantitative Large Deviations Principle (Theorem `\label{deviation}`) -/

section LargeDeviations

/-- Explicit quantitative upper bound in Theorem `\label{deviation}`:
$$2 \exp\Big(\frac{u D}{36 C_\phi z_0^{1/2}}\Big)
  \exp\Big(-\frac{u^2 n D^2}{72 C_\phi^2}\Big).$$ -/
noncomputable def ldpErrorBound (θ C_p C_ϕ ε z₀ u : ℝ) (n : ℕ) : ℝ :=
  2 * Real.exp (u * mixingScaleD θ C_p ε z₀ / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
    Real.exp (- (u ^ 2 * (n : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2 / (72 * C_ϕ ^ 2)))

@[simp, grind =]
lemma ldpErrorBound_apply (θ C_p C_ϕ ε z₀ u : ℝ) (n : ℕ) :
    ldpErrorBound θ C_p C_ϕ ε z₀ u n =
      2 * Real.exp (u * mixingScaleD θ C_p ε z₀ / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
        Real.exp (- (u ^ 2 * (n : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2 / (72 * C_ϕ ^ 2))) := rfl

/-- **Theorem `\label{deviation}`** (`arXiv:2306.15057v1`, lines 259–267 & 393–404):
for any mean-zero $\theta$-Lipschitz observable $\phi$ and any $u > 0$, $n \ge 1$,
$$\mu_{\phi_p}\Big(\Big|\frac{\sum_{i=0}^{n-1} \phi \circ \sigma^i}{n}\Big| \ge u\Big)
  \le \mathrm{ldpErrorBound}(\theta, C_p, C_\phi, \varepsilon, z_0, u, n).$$ -/
theorem large_deviation_estimate_le {S : Type*} [Fintype S]
    {θ C_p C_ϕ ε z₀ u : ℝ} {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    μ.real {x | u ≤ |(∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)) / (n : ℝ)|} ≤
      ldpErrorBound θ C_p C_ϕ ε z₀ u n := by
  have : IsProbabilityMeasure μ := hμ.1
  set D : ℝ := mixingScaleD θ C_p ε z₀
  have hD_pos : 0 < D := mixingScaleD_pos hε hz₀
  have hCϕ_pos : 0 < C_ϕ := zero_lt_one.trans_le hϕ.1
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  have hz₀_half_pos : 0 < z₀ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hz₀_pos _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  rw [ldpErrorBound_apply]
  by_cases hthresh : 2 * C_ϕ * z₀ ^ (-(1 / 2 : ℝ)) / (u * D) < (n : ℝ)
  · set M : ℕ := n - 1
    have hM1 : M + 1 = n := Nat.sub_add_cancel hn
    set B : ℝ := 3 * C_ϕ / D
    have hB_pos : 0 < B := div_pos (mul_pos (by norm_num) hCϕ_pos) hD_pos
    have hdiff_bound : ∀ j ≤ M, ∀ x, |fwdMartingaleDiff ϕ_p ϕ M j x| ≤ B := fun j hj x ↦ by
      rw [fwdMartingaleDiff_of_le ϕ_p ϕ hj]
      exact abs_revMartingaleDiff_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ (M - j) _
    have hH_small : C_ϕ * z₀ ^ (-(1 / 2 : ℝ)) / (D * (n : ℝ)) < u / 2 := by
      have hmul : 2 * C_ϕ * z₀ ^ (-(1 / 2 : ℝ)) < (n : ℝ) * (u * D) :=
        (div_lt_iff₀ (mul_pos hu hD_pos)).mp hthresh
      rw [div_lt_div_iff₀ (mul_pos hD_pos hn_pos) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hsub : {x : ShiftSpace S | u ≤ |(∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)) / (n : ℝ)|} ⊆
        {x : ShiftSpace S | u * (n : ℝ) / 2 ≤ |fwdMartingale ϕ_p ϕ M n x|} := by
      intro x hx
      change u ≤ |(∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)) / (n : ℝ)| at hx
      change u * (n : ℝ) / 2 ≤ |fwdMartingale ϕ_p ϕ M n x|
      have hdecomp : ∑ i ∈ Finset.range n, ϕ (leftShift^[i] x) =
          fwdMartingale ϕ_p ϕ M n x + coboundaryH ϕ_p ϕ n (leftShift^[n] x) := by
        have h1 := sum_revMartingaleDiff_comp_eq ϕ_p ϕ n x
        have h2 := fwdMartingale_eq_sum_revMartingaleDiff ϕ_p ϕ M x
        rw [hM1] at h2
        linarith
      have htri : |(∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)) / (n : ℝ)| ≤
          |fwdMartingale ϕ_p ϕ M n x| / (n : ℝ) +
            |coboundaryH ϕ_p ϕ n (leftShift^[n] x)| / (n : ℝ) := by
        rw [hdecomp, abs_div, abs_of_pos hn_pos, ← add_div]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) hn_pos.le
      have hH_x : |coboundaryH ϕ_p ϕ n (leftShift^[n] x)| / (n : ℝ) ≤
          C_ϕ * z₀ ^ (-(1 / 2 : ℝ)) / (D * (n : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right
          (abs_coboundaryH_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ n (leftShift^[n] x)) hn_pos.le
        rwa [div_div] at hdiv
      have hhalf : u / 2 ≤ |fwdMartingale ϕ_p ϕ M n x| / (n : ℝ) := by linarith
      exact ((le_div_iff₀ hn_pos).mp hhalf).trans_eq' (by ring)
    have hu_half_pos : 0 < u * (n : ℝ) / 2 := div_pos (mul_pos hu hn_pos) (by norm_num)
    have haz := azuma_hoeffding_fwdMartingale (hϕ_p.continuous hθ) hnorm hμ (hϕ.continuous hθ)
      hB_pos M hdiff_bound n (by omega) hu_half_pos
    have hexp_eq : (u * (n : ℝ) / 2) ^ 2 / (2 * (n : ℝ) * B ^ 2) =
        u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2) := by
      dsimp [B]; field_simp [hn_pos.ne', hCϕ_pos.ne', hD_pos.ne']; ring
    rw [hexp_eq] at haz
    have hpre_ge : 1 ≤ Real.exp (u * D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) :=
      Real.one_le_exp (div_nonneg (mul_nonneg hu.le hD_pos.le)
        (mul_nonneg (mul_nonneg (by norm_num) hCϕ_pos.le) hz₀_half_pos.le))
    calc μ.real {x | u ≤ |(∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)) / (n : ℝ)|}
        ≤ μ.real {x | u * (n : ℝ) / 2 ≤ |fwdMartingale ϕ_p ϕ M n x|} := measureReal_mono hsub
      _ ≤ 2 * Real.exp (- (u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2))) := haz
      _ = 2 * 1 * Real.exp (- (u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2))) := by ring
      _ ≤ 2 * Real.exp (u * D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
            Real.exp (- (u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2))) := by
          gcongr
  · push Not at hthresh
    have hrpow_inv : z₀ ^ (-(1 / 2 : ℝ)) = (z₀ ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg hz₀_pos.le (1 / 2 : ℝ)
    have hexp_diff : 0 ≤ u * D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ)) -
        u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2) := by
      have hc_pos : 0 < u ^ 2 * D ^ 2 / (72 * C_ϕ ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hthresh hc_pos.le
      have hsimp : (u ^ 2 * D ^ 2 / (72 * C_ϕ ^ 2)) *
          (2 * C_ϕ * z₀ ^ (-(1 / 2 : ℝ)) / (u * D)) =
          u * D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ)) := by
        rw [hrpow_inv]
        field_simp [hu.ne', hD_pos.ne', hCϕ_pos.ne', hz₀_half_pos.ne']
        ring
      have hmul' : u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2) ≤
          u * D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ)) := by
        have hassoc : u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2) =
            (u ^ 2 * D ^ 2 / (72 * C_ϕ ^ 2)) * (n : ℝ) := by ring
        linarith
      linarith
    have hprod_ge : 1 ≤ Real.exp (u * D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
        Real.exp (- (u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2))) := by
      rw [← Real.exp_add, ← sub_eq_add_neg]
      exact Real.one_le_exp hexp_diff
    have hprob1 : μ.real {x | u ≤ |(∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)) / (n : ℝ)|} ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    calc μ.real {x | u ≤ |(∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)) / (n : ℝ)|}
        ≤ 1 := hprob1
      _ ≤ 2 * (Real.exp (u * D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
            Real.exp (- (u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2)))) := by linarith
      _ = 2 * Real.exp (u * D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
            Real.exp (- (u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2))) := by ring

end LargeDeviations

/-! ### 3. Quantitative Strong Law of Large Numbers (Theorem `\label{largenumber}`) -/

section StrongLaw

/-- Bad event at time $n \ge 1$ where $|\sum_{i=0}^{n-1} \phi(\sigma^i x)| \ge n^{1/2 + \delta}$. -/
def sllnBadEvent {S : Type*} (ϕ : ShiftSpace S → ℝ) (δ : ℝ) (n : ℕ) : Set (ShiftSpace S) :=
  {x | 1 ≤ n ∧ (n : ℝ) ^ ((1 / 2 : ℝ) + δ) ≤ |∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)|}

/-- Explicit characterization of `sllnBadEvent`. -/
lemma sllnBadEvent_def {S : Type*} (ϕ : ShiftSpace S → ℝ) (δ : ℝ) (n : ℕ) :
    sllnBadEvent ϕ δ n =
      {x | 1 ≤ n ∧ (n : ℝ) ^ ((1 / 2 : ℝ) + δ) ≤ |∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)|} :=
  rfl

@[simp]
lemma sllnBadEvent_zero {S : Type*} (ϕ : ShiftSpace S → ℝ) (δ : ℝ) :
    sllnBadEvent ϕ δ 0 = ∅ := by
  ext x; simp [sllnBadEvent]

lemma measurableSet_sllnBadEvent {S : Type*} {ϕ : ShiftSpace S → ℝ}
    (hϕ : Continuous ϕ) (δ : ℝ) (n : ℕ) : MeasurableSet (sllnBadEvent ϕ δ n) := by
  by_cases hn : 1 ≤ n
  · have hset : sllnBadEvent ϕ δ n =
        {x : ShiftSpace S | (n : ℝ) ^ ((1 / 2 : ℝ) + δ) ≤
          |∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)|} := by
      ext x; simp [sllnBadEvent, hn]
    rw [hset]
    have hmeas : Measurable (fun x : ShiftSpace S ↦
        |∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)|) :=
      (Finset.measurable_fun_sum _ fun i _ ↦
        hϕ.measurable.comp (measurable_leftShift.iterate i)).norm
    exact measurableSet_le measurable_const hmeas
  · have hemp : sllnBadEvent ϕ δ n = ∅ := by
      ext x; simp [sllnBadEvent, hn]
    rw [hemp]
    exact MeasurableSet.empty

/-- Total exceedance count $N_{x,\delta} = \sum_{N \ge 0} \mathbf{1}_{\bigcup_{n \ge N} E_n}(x)$
from Theorem `\label{largenumber}`. -/
noncomputable def sllnExceedanceCount {S : Type*} (ϕ : ShiftSpace S → ℝ) (δ : ℝ)
    (x : ShiftSpace S) : ENNReal :=
  ∑' N : ℕ, (⋃ n ≥ N, sllnBadEvent ϕ δ n).indicator 1 x

/-- Explicit formula for `sllnExceedanceCount`. -/
lemma sllnExceedanceCount_def {S : Type*} (ϕ : ShiftSpace S → ℝ) (δ : ℝ)
    (x : ShiftSpace S) :
    sllnExceedanceCount ϕ δ x =
      ∑' N : ℕ, (⋃ n ≥ N, sllnBadEvent ϕ δ n).indicator 1 x := rfl

/-- Positive-index exceedance count
$N_{x,\delta}^+ = \sum_{N \ge 0} \mathbf{1}_{\bigcup_{n \ge N + 1} E_n}(x)$. -/
noncomputable def sllnExceedanceCountPos {S : Type*} (ϕ : ShiftSpace S → ℝ) (δ : ℝ)
    (x : ShiftSpace S) : ENNReal :=
  ∑' N : ℕ, (⋃ n ≥ N + 1, sllnBadEvent ϕ δ n).indicator 1 x

lemma measurable_sllnExceedanceCountPos {S : Type*} {ϕ : ShiftSpace S → ℝ}
    (hϕ : Continuous ϕ) (δ : ℝ) : Measurable (sllnExceedanceCountPos ϕ δ) := by
  refine Measurable.tsum fun N ↦ Measurable.indicator measurable_const ?_
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_sllnBadEvent hϕ δ n

lemma measurable_sllnExceedanceCount {S : Type*} {ϕ : ShiftSpace S → ℝ}
    (hϕ : Continuous ϕ) (δ : ℝ) : Measurable (sllnExceedanceCount ϕ δ) := by
  refine Measurable.tsum fun N ↦ Measurable.indicator measurable_const ?_
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_sllnBadEvent hϕ δ n

lemma sllnExceedanceCount_eq_add_pos {S : Type*} (ϕ : ShiftSpace S → ℝ) (δ : ℝ)
    (x : ShiftSpace S) :
    sllnExceedanceCount ϕ δ x =
      (⋃ n ≥ 1, sllnBadEvent ϕ δ n).indicator 1 x + sllnExceedanceCountPos ϕ δ x := by
  classical
  have hunion : (⋃ n ≥ (0 : ℕ), sllnBadEvent ϕ δ n) = ⋃ n ≥ (1 : ℕ), sllnBadEvent ϕ δ n := by
    ext y
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨n, _, hyn⟩ ↦ ⟨n, hyn.1, hyn⟩, fun ⟨n, hn, hyn⟩ ↦ ⟨n, Nat.zero_le n, hyn⟩⟩
  have htsum : (∑' N : ℕ, (⋃ n ≥ N, sllnBadEvent ϕ δ n).indicator (1 : ShiftSpace S → ENNReal) x) =
      (⋃ n ≥ (0 : ℕ), sllnBadEvent ϕ δ n).indicator (1 : ShiftSpace S → ENNReal) x +
        ∑' N : ℕ, (⋃ n ≥ N + 1, sllnBadEvent ϕ δ n).indicator (1 : ShiftSpace S → ENNReal) x := by
    rw [tsum_eq_add_tsum_ite 0]
    congr 1
    symm
    have hinj := Function.Injective.tsum_eq
      (f := fun N : ℕ ↦
        if N = 0 then 0 else (⋃ n ≥ N, sllnBadEvent ϕ δ n).indicator (1 : ShiftSpace S → ENNReal) x)
      (fun a b h ↦ Nat.succ_injective h) fun N hN ↦ by
        cases N with
        | zero => simp at hN
        | succ k => exact ⟨k, rfl⟩
    simpa using hinj
  simpa only [sllnExceedanceCount, sllnExceedanceCountPos, hunion] using htsum

lemma sllnExceedanceCount_le_two_mul_pos {S : Type*} (ϕ : ShiftSpace S → ℝ) (δ : ℝ)
    (x : ShiftSpace S) :
    sllnExceedanceCount ϕ δ x ≤ sllnExceedanceCountPos ϕ δ x + sllnExceedanceCountPos ϕ δ x := by
  rw [sllnExceedanceCount_eq_add_pos]
  have h0 : (⋃ n ≥ (1 : ℕ), sllnBadEvent ϕ δ n).indicator (1 : ShiftSpace S → ENNReal) x ≤
      sllnExceedanceCountPos ϕ δ x := by
    have hle := le_tsum (f := fun N : ℕ ↦
      (⋃ n ≥ N + 1, sllnBadEvent ϕ δ n).indicator (1 : ShiftSpace S → ENNReal) x) 0
    simpa [sllnExceedanceCountPos] using hle
  exact add_le_add h0 le_rfl

/-- Summability of $\sum_{m \ge 0} m \exp(-c m^{2\delta})$ for any $c > 0$ and $\delta > 0$, proved
via the Taylor lower bound $\exp(x) \ge x^k / k!$ at order $k$ with $2 \delta k \ge 3$. -/
theorem summable_nat_mul_exp_neg_rpow {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    Summable fun m : ℕ ↦ (m : ℝ) * Real.exp (- c * (m : ℝ) ^ (2 * δ)) := by
  set k : ℕ := Nat.ceil (3 / (2 * δ))
  have hk_ge : 3 ≤ 2 * δ * (k : ℝ) := by
    have hceil : 3 / (2 * δ) ≤ (k : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀' (by positivity)).mp hceil
  set C : ℝ := (k.factorial : ℝ) / c ^ k
  have hC_nn : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc.le k)
  have hdom : Summable fun m : ℕ ↦ C * ((m : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Nat.cast_nonneg m) (Real.exp_pos _).le)
    (fun m ↦ ?_) hdom
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
    have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    set x : ℝ := c * (m : ℝ) ^ (2 * δ)
    have hx_pos : 0 < x := mul_pos hc (Real.rpow_pos_of_pos hm_pos' _)
    have htaylor : x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
      have h1 : x ^ k / (k.factorial : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), x ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hx_pos.le i) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact h1.trans (Real.sum_le_exp_of_nonneg hx_pos.le (k + 1))
    have hexp_neg_le : Real.exp (- c * (m : ℝ) ^ (2 * δ)) ≤
        C * ((m : ℝ) ^ (2 * δ * (k : ℝ)))⁻¹ := by
      have hneg : - c * (m : ℝ) ^ (2 * δ) = -x := by dsimp [x]; ring
      rw [hneg, Real.exp_neg]
      have hinv : (Real.exp x)⁻¹ ≤ (x ^ k / (k.factorial : ℝ))⁻¹ :=
        inv_anti₀ (div_pos (pow_pos hx_pos k) (Nat.cast_pos.mpr (Nat.factorial_pos k))) htaylor
      refine hinv.trans_eq ?_
      have hrpow_k : ((m : ℝ) ^ (2 * δ)) ^ k = (m : ℝ) ^ (2 * δ * (k : ℝ)) := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ (2 * δ)) k, ← Real.rpow_mul hm_pos'.le]
      dsimp [C, x]
      rw [inv_div, mul_pow, hrpow_k, div_mul_eq_mul_div, div_eq_mul_inv, mul_inv]
      ring
    have hrpow_ge3 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (2 * δ * (k : ℝ)) := by
      rw [← Real.rpow_natCast (m : ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 hk_ge
    have hinv_le3 : ((m : ℝ) ^ (2 * δ * (k : ℝ)))⁻¹ ≤ ((m : ℝ) ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hm_pos' 3) hrpow_ge3
    calc (m : ℝ) * Real.exp (- c * (m : ℝ) ^ (2 * δ))
        ≤ (m : ℝ) * (C * ((m : ℝ) ^ (2 * δ * (k : ℝ)))⁻¹) :=
          mul_le_mul_of_nonneg_left hexp_neg_le hm_pos'.le
      _ ≤ (m : ℝ) * (C * ((m : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le3 hC_nn) hm_pos'.le
      _ = C * ((m : ℝ) ^ 2)⁻¹ := by
          field_simp [hm_pos'.ne']

/-- $L^1$ bound on the positive-index exceedance count $N_{x,\delta}^+$ from
Theorem `\label{largenumber}`. -/
theorem lintegral_sllnExceedanceCountPos_le {S : Type*} [Fintype S]
    {θ C_p C_ϕ ε z₀ δ : ℝ} {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    (hδ : δ ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ∫⁻ x, sllnExceedanceCountPos ϕ δ x ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (mixingScaleD θ C_p ε z₀ /
          (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
        ∑' m : ℕ, (m : ℝ) * Real.exp (- ((m : ℝ) ^ (2 * δ) *
          mixingScaleD θ C_p ε z₀ ^ 2 / (72 * C_ϕ ^ 2)))) := by
  have : IsProbabilityMeasure μ := hμ.1
  set D : ℝ := mixingScaleD θ C_p ε z₀
  have hD_pos : 0 < D := mixingScaleD_pos hε hz₀
  have hCϕ_pos : 0 < C_ϕ := zero_lt_one.trans_le hϕ.1
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  have hz₀_half_pos : 0 < z₀ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hz₀_pos _
  have hmeas_union : ∀ N : ℕ, MeasurableSet (⋃ n ≥ N + 1, sllnBadEvent ϕ δ n) := fun N ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_sllnBadEvent (hϕ.continuous hθ) δ n
  have hlint_eq : ∫⁻ x, sllnExceedanceCountPos ϕ δ x ∂μ =
      ∑' N : ℕ, μ (⋃ n ≥ N + 1, sllnBadEvent ϕ δ n) := by
    unfold sllnExceedanceCountPos
    rw [lintegral_tsum (f := fun N x ↦
      (⋃ n ≥ N + 1, sllnBadEvent ϕ δ n).indicator (1 : ShiftSpace S → ENNReal) x)
      fun N ↦ (measurable_const.indicator (hmeas_union N)).aemeasurable]
    refine tsum_congr fun N ↦ ?_
    change ∫⁻ a, (⋃ n ≥ N + 1, sllnBadEvent ϕ δ n).indicator (fun _ ↦ (1 : ENNReal)) a ∂μ = _
    rw [lintegral_indicator_const (hmeas_union N), one_mul]
  have hunion_le : ∀ N : ℕ, μ (⋃ n ≥ N + 1, sllnBadEvent ϕ δ n) ≤
      ∑' n : ℕ, if N + 1 ≤ n then μ (sllnBadEvent ϕ δ n) else 0 := fun N ↦ by
    calc μ (⋃ n ≥ N + 1, sllnBadEvent ϕ δ n)
        ≤ ∑' n : ℕ, μ (⋃ (_ : n ≥ N + 1), sllnBadEvent ϕ δ n) := measure_iUnion_le _
      _ = ∑' n : ℕ, if N + 1 ≤ n then μ (sllnBadEvent ϕ δ n) else 0 := by
          refine tsum_congr fun n ↦ ?_
          by_cases hn : N + 1 ≤ n <;> simp [hn]
  have hcomm : (∑' N : ℕ, ∑' n : ℕ, if N + 1 ≤ n then μ (sllnBadEvent ϕ δ n) else 0) =
      ∑' n : ℕ, (n : ENNReal) * μ (sllnBadEvent ϕ δ n) := by
    rw [tsum_comm]
    refine tsum_congr fun n ↦ ?_
    have hfin : (∑' N : ℕ, if N + 1 ≤ n then μ (sllnBadEvent ϕ δ n) else 0) =
        ∑ N ∈ Finset.range n, μ (sllnBadEvent ϕ δ n) := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · refine Finset.sum_congr rfl fun N hN ↦ ?_
        have hlt : N + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hN)
        simp [hlt]
      · intro N hN
        simp only [Finset.mem_range, not_lt] at hN
        simp [show ¬ (N + 1 ≤ n) by omega]
    rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set E₀ : ℝ := 2 * Real.exp (D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ)))
  have hE₀_nn : 0 ≤ E₀ := by positivity
  set c : ℝ := D ^ 2 / (72 * C_ϕ ^ 2)
  have hc_pos : 0 < c := by positivity
  have hterm_le : ∀ n : ℕ, (n : ENNReal) * μ (sllnBadEvent ϕ δ n) ≤
      ENNReal.ofReal
        (E₀ * ((n : ℝ) * Real.exp (- ((n : ℝ) ^ (2 * δ) * D ^ 2 / (72 * C_ϕ ^ 2))))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
      set u : ℝ := (n : ℝ) ^ (-((1 / 2 : ℝ) - δ))
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos' _
      have hu_le1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith [hδ.2])
      have hbad_sub : sllnBadEvent ϕ δ n ⊆
          {x | u ≤ |(∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)) / (n : ℝ)|} := by
        intro x hx
        obtain ⟨_, hx_sum⟩ := hx
        change u ≤ |(∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)) / (n : ℝ)|
        rw [abs_div, abs_of_pos hn_pos', le_div_iff₀ hn_pos']
        refine hx_sum.trans_eq' ?_
        dsimp [u]
        rw [← Real.rpow_add_one hn_pos'.ne']
        congr 1; ring
      have hldp := (measureReal_mono hbad_sub).trans
        (large_deviation_estimate_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ hu_pos hn_pos)
      rw [ldpErrorBound_apply] at hldp
      have hexp1_le : Real.exp (u * D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) ≤
          Real.exp (D / (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) := by
        rw [Real.exp_le_exp]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hD_pos.le hu_le1) (by positivity)
      have hexp2_eq : u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2) =
          (n : ℝ) ^ (2 * δ) * D ^ 2 / (72 * C_ϕ ^ 2) := by
        have hu2 : u ^ 2 * (n : ℝ) = (n : ℝ) ^ (2 * δ) := by
          dsimp [u]
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-((1 / 2 : ℝ) - δ))) 2,
            ← Real.rpow_mul hn_pos'.le, ← Real.rpow_add_one hn_pos'.ne']
          congr 1; push_cast; ring
        have hassoc : u ^ 2 * (n : ℝ) * D ^ 2 / (72 * C_ϕ ^ 2) =
            (u ^ 2 * (n : ℝ)) * D ^ 2 / (72 * C_ϕ ^ 2) := rfl
        rw [hassoc, hu2]
      have hreal_bound : (n : ℝ) * μ.real (sllnBadEvent ϕ δ n) ≤
          E₀ * ((n : ℝ) * Real.exp (- ((n : ℝ) ^ (2 * δ) * D ^ 2 / (72 * C_ϕ ^ 2)))) := by
        have hstep : μ.real (sllnBadEvent ϕ δ n) ≤
            E₀ * Real.exp (- ((n : ℝ) ^ (2 * δ) * D ^ 2 / (72 * C_ϕ ^ 2))) := by
          refine hldp.trans ?_
          rw [← hexp2_eq]
          dsimp [E₀]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp1_le (by norm_num)) (Real.exp_pos _).le
        calc (n : ℝ) * μ.real (sllnBadEvent ϕ δ n)
            ≤ (n : ℝ) * (E₀ * Real.exp (- ((n : ℝ) ^ (2 * δ) * D ^ 2 / (72 * C_ϕ ^ 2)))) :=
              mul_le_mul_of_nonneg_left hstep hn_pos'.le
          _ = E₀ * ((n : ℝ) * Real.exp (- ((n : ℝ) ^ (2 * δ) * D ^ 2 / (72 * C_ϕ ^ 2)))) := by ring
      have hcast_n : (n : ENNReal) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
      have hmeas_conv : μ (sllnBadEvent ϕ δ n) = ENNReal.ofReal (μ.real (sllnBadEvent ϕ δ n)) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      rw [hcast_n, hmeas_conv, ← ENNReal.ofReal_mul hn_pos'.le]
      exact ENNReal.ofReal_le_ofReal hreal_bound
  have hsum : Summable fun m : ℕ ↦
      (m : ℝ) * Real.exp (- ((m : ℝ) ^ (2 * δ) * D ^ 2 / (72 * C_ϕ ^ 2))) := by
    convert summable_nat_mul_exp_neg_rpow hc_pos hδ.1 using 2 with m
    dsimp [c]; ring_nf
  calc ∫⁻ x, sllnExceedanceCountPos ϕ δ x ∂μ
      = ∑' N : ℕ, μ (⋃ n ≥ N + 1, sllnBadEvent ϕ δ n) := hlint_eq
    _ ≤ ∑' N : ℕ, ∑' n : ℕ, if N + 1 ≤ n then μ (sllnBadEvent ϕ δ n) else 0 :=
        tsum_le_tsum hunion_le
    _ = ∑' n : ℕ, (n : ENNReal) * μ (sllnBadEvent ϕ δ n) := hcomm
    _ ≤ ∑' n : ℕ, ENNReal.ofReal
          (E₀ * ((n : ℝ) * Real.exp (- ((n : ℝ) ^ (2 * δ) * D ^ 2 / (72 * C_ϕ ^ 2))))) :=
        tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' n : ℕ,
          E₀ * ((n : ℝ) * Real.exp (- ((n : ℝ) ^ (2 * δ) * D ^ 2 / (72 * C_ϕ ^ 2))))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hE₀_nn
          (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)) (hsum.mul_left E₀)).symm
    _ = ENNReal.ofReal (E₀ * ∑' m : ℕ,
          (m : ℝ) * Real.exp (- ((m : ℝ) ^ (2 * δ) * D ^ 2 / (72 * C_ϕ ^ 2)))) := by
        rw [tsum_mul_left]

/-- $L^1$ bound on the full exceedance count $N_{x,\delta}$ from Theorem `\label{largenumber}`. -/
theorem lintegral_sllnExceedanceCount_le {S : Type*} [Fintype S]
    {θ C_p C_ϕ ε z₀ δ : ℝ} {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    (hδ : δ ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ∫⁻ x, sllnExceedanceCount ϕ δ x ∂μ ≤
      ENNReal.ofReal (4 * Real.exp (mixingScaleD θ C_p ε z₀ /
          (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
        ∑' m : ℕ, (m : ℝ) * Real.exp (- ((m : ℝ) ^ (2 * δ) *
          mixingScaleD θ C_p ε z₀ ^ 2 / (72 * C_ϕ ^ 2)))) := by
  have hpos := lintegral_sllnExceedanceCountPos_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ hδ
  have hmeas_pos : AEMeasurable (sllnExceedanceCountPos ϕ δ) μ :=
    (measurable_sllnExceedanceCountPos (hϕ.continuous hθ) δ).aemeasurable
  have hnn : 0 ≤ 2 * Real.exp (mixingScaleD θ C_p ε z₀ /
      (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
    ∑' m : ℕ, (m : ℝ) * Real.exp (- ((m : ℝ) ^ (2 * δ) *
      mixingScaleD θ C_p ε z₀ ^ 2 / (72 * C_ϕ ^ 2))) :=
    mul_nonneg (by positivity) (tsum_nonneg fun m ↦ mul_nonneg (Nat.cast_nonneg m)
      (Real.exp_pos _).le)
  calc ∫⁻ x, sllnExceedanceCount ϕ δ x ∂μ
      ≤ ∫⁻ x, (sllnExceedanceCountPos ϕ δ x + sllnExceedanceCountPos ϕ δ x) ∂μ :=
        lintegral_mono (sllnExceedanceCount_le_two_mul_pos ϕ δ)
    _ = ∫⁻ x, sllnExceedanceCountPos ϕ δ x ∂μ + ∫⁻ x, sllnExceedanceCountPos ϕ δ x ∂μ :=
        lintegral_add_left' hmeas_pos _
    _ ≤ ENNReal.ofReal (2 * Real.exp (mixingScaleD θ C_p ε z₀ /
            (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
          ∑' m : ℕ, (m : ℝ) * Real.exp (- ((m : ℝ) ^ (2 * δ) *
            mixingScaleD θ C_p ε z₀ ^ 2 / (72 * C_ϕ ^ 2)))) +
        ENNReal.ofReal (2 * Real.exp (mixingScaleD θ C_p ε z₀ /
            (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
          ∑' m : ℕ, (m : ℝ) * Real.exp (- ((m : ℝ) ^ (2 * δ) *
            mixingScaleD θ C_p ε z₀ ^ 2 / (72 * C_ϕ ^ 2)))) :=
        add_le_add hpos hpos
    _ = ENNReal.ofReal (4 * Real.exp (mixingScaleD θ C_p ε z₀ /
            (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
          ∑' m : ℕ, (m : ℝ) * Real.exp (- ((m : ℝ) ^ (2 * δ) *
            mixingScaleD θ C_p ε z₀ ^ 2 / (72 * C_ϕ ^ 2)))) := by
        rw [← ENNReal.ofReal_add hnn hnn]
        congr 1; ring

/-- **Theorem `\label{largenumber}`** (`arXiv:2306.15057v1`, lines 272–276 & 406–419):
for any $\delta \in (0, 1/2)$, for $\mu_{\phi_p}$-almost every $x \in \mathbb{A}$, the exceedance
count $N_{x,\delta}$ is finite and for every $n \ge 1$ with $n \ge N_{x,\delta}$,
$$\Big|\frac{\sum_{i=0}^{n-1} \phi(\sigma^i x)}{n}\Big| \le n^{-(1/2 - \delta)}.$$ -/
theorem slln_almost_everywhere {S : Type*} [Fintype S]
    {θ C_p C_ϕ ε z₀ δ : ℝ} {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    (hδ : δ ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ∀ᵐ x ∂μ, sllnExceedanceCount ϕ δ x < ⊤ ∧
      ∀ n : ℕ, 1 ≤ n → sllnExceedanceCount ϕ δ x ≤ (n : ENNReal) →
        |(∑ i ∈ Finset.range n, ϕ (leftShift^[i] x)) / (n : ℝ)| ≤
          (n : ℝ) ^ (-((1 / 2 : ℝ) - δ)) := by
  have hlint := lintegral_sllnExceedanceCount_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ hδ
  have hne_top : ∫⁻ x, sllnExceedanceCount ϕ δ x ∂μ ≠ ⊤ :=
    (hlint.trans_lt ENNReal.ofReal_lt_top).ne
  have hae_fin : ∀ᵐ x ∂μ, sllnExceedanceCount ϕ δ x < ⊤ :=
    ae_lt_top (measurable_sllnExceedanceCount (hϕ.continuous hθ) δ) hne_top
  filter_upwards [hae_fin] with x hx_fin
  refine ⟨hx_fin, fun n hn1 hn_ge ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  have hbad : x ∈ sllnBadEvent ϕ δ n := by
    refine ⟨hn1, ?_⟩
    rw [abs_div, abs_of_pos hn_pos, lt_div_iff₀ hn_pos] at hnot
    have hrpow : (n : ℝ) ^ (-((1 / 2 : ℝ) - δ)) * (n : ℝ) = (n : ℝ) ^ ((1 / 2 : ℝ) + δ) := by
      rw [← Real.rpow_add_one hn_pos.ne']
      congr 1; ring
    rw [hrpow] at hnot
    exact hnot.le
  have hterm1 : ∀ N ∈ Finset.range (n + 1),
      (⋃ m ≥ N, sllnBadEvent ϕ δ m).indicator (1 : ShiftSpace S → ENNReal) x = 1 := by
    intro N hN
    have hNn : N ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
    have hmem : x ∈ ⋃ m ≥ N, sllnBadEvent ϕ δ m :=
      mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hNn, hbad⟩⟩
    exact indicator_of_mem hmem _
  have hsum_le : ((n + 1 : ℕ) : ENNReal) ≤ sllnExceedanceCount ϕ δ x := by
    calc ((n + 1 : ℕ) : ENNReal)
        = ∑ _N ∈ Finset.range (n + 1), (1 : ENNReal) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ = ∑ N ∈ Finset.range (n + 1),
            (⋃ m ≥ N, sllnBadEvent ϕ δ m).indicator (1 : ShiftSpace S → ENNReal) x :=
          Finset.sum_congr rfl fun N hN ↦ (hterm1 N hN).symm
      _ ≤ ∑' N : ℕ, (⋃ m ≥ N, sllnBadEvent ϕ δ m).indicator (1 : ShiftSpace S → ENNReal) x :=
          sum_le_tsum _
      _ = sllnExceedanceCount ϕ δ x := rfl
  have hle_n : ((n + 1 : ℕ) : ENNReal) ≤ (n : ENNReal) := hsum_le.trans hn_ge
  rw [Nat.cast_add, Nat.cast_one] at hle_n
  have hlt_n : (n : ENNReal) < (n : ENNReal) + 1 :=
    ENNReal.lt_add_right (ENNReal.natCast_ne_top n) one_ne_zero
  exact not_lt_of_ge hle_n hlt_n

end StrongLaw

end Papers.arxiv_2306_15057
