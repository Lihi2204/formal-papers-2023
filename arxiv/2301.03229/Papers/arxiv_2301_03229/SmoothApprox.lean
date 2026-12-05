module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v1), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2301_03229.Model

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Density

/-!
# Smooth $C^2$ Approximation and Uniform Objective Rate Bound for 2D Sinusoidal LAD

Formalization in Lean 4 with standard axioms of the twice continuously differentiable approximation
$\delta_{T,S}(x)$ of $|x|$, smoothed objective $Q^*_{T,S}(\theta)$, measurable smoothed LAD
minimizer existence, and uniform approximation in probability
$\sup_{\theta \in \Theta} TS |Q^*_{T,S}(\theta) - Q_{T,S}(\theta)| = o_p(1)$ in Roy, Mitra, and
Archak (`arXiv:2301.03229v1`).

## Main declarations

* `smoothAbs`, `smoothAbsDeriv`, `smoothAbsDeriv2`, `hasDerivAt_smoothAbs`,
  `hasDerivAt_smoothAbsDeriv`, `smoothAbsDeriv2_eq_max`, `contDiff_smoothAbs`,
  `smoothAbs_nonneg`, `abs_smoothAbsDeriv_le_one`, `abs_smoothAbs_sub_le`,
  `smoothAbsDeriv2_nonneg`, `smoothAbsDeriv2_le_two_mul`, `abs_smoothAbs_sub_abs_le`,
  `abs_smoothAbs_sub_abs_le_eight_div`
* `smoothRate`, `smoothRate_pos`, `smoothLADObj`, `smoothLADObj_permuteParam`,
  `continuous_smoothAbs`, `continuous_smoothLADObj`, `measurable_smoothLADObj`
* `exists_measurable_smoothMinimizer`, `exists_measurable_smoothMinimizer_paramBox`,
  `tendsto_measureReal_ts_sup_smoothLADObj_sub_ladObjective`

## Source correspondence

* `appendix.tex` (`\label{Appendix:2}`, L65–118, Eq. `(5)`–`(6)`):
  all declarations above.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2301_03229

private lemma sinusoidSignal_eq {p : ℕ} (θ : Param p) (t s : ℕ) :
    sinusoidSignal θ t s = ∑ k : Fin p,
      (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
        ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)) := rfl

private lemma observedSignal_eq {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (t s : ℕ) (ω : Ω) : observedSignal θ₀ ε t s ω = sinusoidSignal θ₀ t s + ε (t, s) ω := rfl

private lemma ladObjective_eq {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ) (ω : Ω)
    (θ : Param p) : ladObjective y T S ω θ =
      ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        |y t s ω - sinusoidSignal θ t s| := rfl

/-! ### 1. Smooth $C^2$ approximation of the absolute value -/

/-- Twice continuously differentiable approximation $\delta_\beta(x)$ of $|x|$ with smoothing
parameter $\beta > 0$, agreeing with $|x|$ outside $[-\beta^{-1}, \beta^{-1}]$. -/
@[expose] def smoothAbs (β x : ℝ) : ℝ :=
  if |x| ≤ β⁻¹ then -(1 / 3 : ℝ) * β ^ 2 * |x| ^ 3 + β * x ^ 2 + (3 * β)⁻¹ else |x|

/-- First derivative $\delta'_\beta(x)$ of `smoothAbs β`. -/
@[expose] def smoothAbsDeriv (β x : ℝ) : ℝ :=
  if |x| ≤ β⁻¹ then (-β ^ 2 * |x| + 2 * β) * x else if 0 < x then 1 else -1

/-- Second derivative $\delta''_\beta(x)$ of `smoothAbs β`. -/
@[expose] def smoothAbsDeriv2 (β x : ℝ) : ℝ :=
  if |x| ≤ β⁻¹ then -2 * β ^ 2 * |x| + 2 * β else 0

/-- Definitional expansion of `smoothAbs`. -/
theorem smoothAbs_def (β x : ℝ) : smoothAbs β x =
    if |x| ≤ β⁻¹ then -(1 / 3 : ℝ) * β ^ 2 * |x| ^ 3 + β * x ^ 2 + (3 * β)⁻¹ else |x| := rfl

/-- Definitional expansion of `smoothAbsDeriv`. -/
theorem smoothAbsDeriv_def (β x : ℝ) : smoothAbsDeriv β x =
    if |x| ≤ β⁻¹ then (-β ^ 2 * |x| + 2 * β) * x else if 0 < x then 1 else -1 := rfl

/-- Definitional expansion of `smoothAbsDeriv2`. -/
theorem smoothAbsDeriv2_def (β x : ℝ) : smoothAbsDeriv2 β x =
    if |x| ≤ β⁻¹ then -2 * β ^ 2 * |x| + 2 * β else 0 := rfl

/-- `smoothAbs β` is an even function of `x`. -/
theorem smoothAbs_even (β x : ℝ) : smoothAbs β (-x) = smoothAbs β x := by simp [smoothAbs]

/-- `smoothAbsDeriv2 β` is an even function of `x`. -/
theorem smoothAbsDeriv2_even (β x : ℝ) : smoothAbsDeriv2 β (-x) = smoothAbsDeriv2 β x := by
  simp [smoothAbsDeriv2]

/-- For `0 < β`, `smoothAbsDeriv β` is an odd function of `x`. -/
theorem smoothAbsDeriv_neg {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    smoothAbsDeriv β (-x) = -smoothAbsDeriv β x := by
  simp only [smoothAbsDeriv, abs_neg]
  split_ifs with h1 h2 h3
  · ring
  · linarith
  · norm_num
  · rfl
  · have hx0 : x = 0 := by linarith
    subst hx0; exact absurd (by simp [inv_nonneg.mpr hβ.le]) h1

private lemma smoothAbs_eq_poly {β x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ β⁻¹) :
    smoothAbs β x = -(1 / 3 : ℝ) * β ^ 2 * x ^ 3 + β * x ^ 2 + (3 * β)⁻¹ := by
  simp [smoothAbs, abs_of_nonneg hx0, hx1]

private lemma smoothAbs_eq_id {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : β⁻¹ ≤ x) :
    smoothAbs β x = x := by
  simp only [smoothAbs, abs_of_nonneg ((inv_nonneg.mpr hβ.le).trans hx)]
  split_ifs with hle
  · obtain rfl := le_antisymm hle hx; field_simp [hβ.ne']; ring
  · rfl

private lemma smoothAbsDeriv_eq_poly {β x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ β⁻¹) :
    smoothAbsDeriv β x = (-β ^ 2 * x + 2 * β) * x := by
  simp [smoothAbsDeriv, abs_of_nonneg hx0, hx1]

private lemma smoothAbsDeriv_eq_one {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : β⁻¹ ≤ x) :
    smoothAbsDeriv β x = 1 := by
  have hx0 : 0 < x := (inv_pos.mpr hβ).trans_le hx
  simp only [smoothAbsDeriv, abs_of_pos hx0, hx0, ↓reduceIte]
  split_ifs with hle
  · obtain rfl := le_antisymm hle hx; field_simp [hβ.ne']; ring
  · rfl

private lemma hasDerivAt_of_Icc_Ici {f : ℝ → ℝ} {f' c : ℝ} (hc : 0 < c)
    (hleft : HasDerivWithinAt f f' (Set.Icc 0 c) c)
    (hright : HasDerivWithinAt f f' (Set.Ici c) c) : HasDerivAt f f' c := by
  have hnhds : Set.Icc (0 : ℝ) c ∪ Set.Ici c ∈ 𝓝 c := by
    filter_upwards [eventually_gt_nhds hc] with t ht
    exact (le_total t c).elim (fun h ↦ Or.inl ⟨ht.le, h⟩) Or.inr
  exact hasDerivWithinAt_univ.mp ((hleft.union hright).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds hnhds))

private lemma hasDerivAt_nonneg_of_Icc_Ici {f df p₁ p₂ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf₁ : ∀ y ∈ Set.Icc 0 c, f y = p₁ y) (hf₂ : ∀ y ∈ Set.Ici c, f y = p₂ y)
    (hp₁ : ∀ y ∈ Set.Icc 0 c, HasDerivAt p₁ (df y) y)
    (hp₂ : ∀ y ∈ Set.Ici c, HasDerivAt p₂ (df y) y)
    (h0 : HasDerivWithinAt f (df 0) (Set.Iic 0) 0) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt f (df x) x := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, hc.le⟩
  have hmemc : c ∈ Set.Icc 0 c := ⟨hc.le, le_rfl⟩
  rcases eq_or_lt_of_le hx with rfl | hx0
  · have hpos : HasDerivWithinAt f (df 0) (Set.Ici 0) 0 :=
      (hp₁ 0 hmem0).hasDerivWithinAt.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ico_mem_nhdsGE hc) fun t ht ↦ hf₁ t ⟨ht.1, ht.2.le⟩) (hf₁ 0 hmem0)
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]; exact h0.union hpos
  · rcases lt_trichotomy x c with hlt | hxc | hgt
    · exact (hp₁ x ⟨hx0.le, hlt.le⟩).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hx0, eventually_lt_nhds hlt] with t ht0 htb
        exact hf₁ t ⟨ht0.le, htb.le⟩)
    · rw [hxc]
      exact hasDerivAt_of_Icc_Ici hc
        ((hp₁ c hmemc).hasDerivWithinAt.congr (fun y hy ↦ hf₁ y hy) (hf₁ c hmemc))
        ((hp₂ c le_rfl).hasDerivWithinAt.congr (fun y hy ↦ hf₂ y hy) (hf₂ c le_rfl))
    · exact (hp₂ x hgt.le).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hgt] with t ht; exact hf₂ t ht.le)

private lemma hasDerivAt_smoothAbs_of_nonneg {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (smoothAbs β) (smoothAbsDeriv β x) x := by
  have hpoly : ∀ y ∈ Set.Icc 0 β⁻¹,
      HasDerivAt (fun t ↦ -(1 / 3 : ℝ) * β ^ 2 * t ^ 3 + β * t ^ 2 + (3 * β)⁻¹)
        (smoothAbsDeriv β y) y := fun y hy ↦ by
    rw [smoothAbsDeriv_eq_poly hy.1 hy.2]
    convert (((hasDerivAt_pow 3 y).const_mul (-(1 / 3 : ℝ) * β ^ 2)).add
      ((hasDerivAt_pow 2 y).const_mul β)).add_const ((3 * β)⁻¹) using 1; ring
  have hid : ∀ y ∈ Set.Ici β⁻¹, HasDerivAt id (smoothAbsDeriv β y) y := fun y hy ↦ by
    rw [smoothAbsDeriv_eq_one hβ hy]; exact hasDerivAt_id y
  have hpos0 : HasDerivWithinAt (smoothAbs β) (smoothAbsDeriv β 0) (Set.Ici 0) 0 :=
    (hpoly 0 ⟨le_rfl, (inv_pos.mpr hβ).le⟩).hasDerivWithinAt.congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ico_mem_nhdsGE (inv_pos.mpr hβ))
        fun t ht ↦ smoothAbs_eq_poly ht.1 ht.2.le)
      (smoothAbs_eq_poly le_rfl (inv_pos.mpr hβ).le)
  have h0 : HasDerivWithinAt (smoothAbs β) (smoothAbsDeriv β 0) (Set.Iic 0) 0 := by
    have hcomp := (by simpa using hpos0 :
        HasDerivWithinAt (smoothAbs β) (smoothAbsDeriv β (-0)) (Set.Ici 0) (-0)).comp (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      (fun y hy ↦ Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hy)))
    rw [show smoothAbs β ∘ Neg.neg = smoothAbs β from funext (smoothAbs_even β)] at hcomp
    simp only [smoothAbsDeriv, abs_zero, inv_nonneg.mpr hβ.le, ↓reduceIte, mul_zero,
      neg_zero] at hcomp ⊢
    convert hcomp using 1; exact (zero_mul _).symm
  exact hasDerivAt_nonneg_of_Icc_Ici (inv_pos.mpr hβ) (fun y hy ↦ smoothAbs_eq_poly hy.1 hy.2)
    (fun y hy ↦ smoothAbs_eq_id hβ hy) hpoly hid h0 hx

/-- For `0 < β`, `smoothAbs β` is differentiable everywhere with derivative `smoothAbsDeriv β`. -/
theorem hasDerivAt_smoothAbs {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (smoothAbs β) (smoothAbsDeriv β x) x := by
  rcases le_total 0 x with hx | hx
  · exact hasDerivAt_smoothAbs_of_nonneg hβ hx
  · have hcomp := (hasDerivAt_smoothAbs_of_nonneg hβ (neg_nonneg.mpr hx)).comp x (hasDerivAt_neg x)
    rw [show smoothAbs β ∘ Neg.neg = smoothAbs β from funext (smoothAbs_even β),
      smoothAbsDeriv_neg hβ, mul_neg_one, neg_neg] at hcomp; exact hcomp

private lemma hasDerivAt_smoothAbsDeriv_of_nonneg {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (smoothAbsDeriv β) (smoothAbsDeriv2 β x) x := by
  have hpoly : ∀ y ∈ Set.Icc 0 β⁻¹,
      HasDerivAt (fun t ↦ (-β ^ 2 * t + 2 * β) * t) (smoothAbsDeriv2 β y) y := fun y hy ↦ by
    simp only [smoothAbsDeriv2, abs_of_nonneg hy.1, hy.2, ↓reduceIte]
    convert ((hasDerivAt_pow 2 y).const_mul (-β ^ 2)).add ((hasDerivAt_id y).const_mul (2 * β))
      using 1 <;> (try ext t) <;> simp <;> ring
  have hconst : ∀ y ∈ Set.Ici β⁻¹, HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (smoothAbsDeriv2 β y) y :=
    fun y hy ↦ by
      have h0 : smoothAbsDeriv2 β y = 0 := by
        simp only [smoothAbsDeriv2, abs_of_nonneg ((inv_nonneg.mpr hβ.le).trans hy)]
        split_ifs with hle
        · obtain rfl := le_antisymm hle hy; field_simp [hβ.ne']; ring
        · rfl
      rw [h0]; exact hasDerivAt_const y 1
  have hpos0 : HasDerivWithinAt (smoothAbsDeriv β) (smoothAbsDeriv2 β 0) (Set.Ici 0) 0 :=
    (hpoly 0 ⟨le_rfl, (inv_pos.mpr hβ).le⟩).hasDerivWithinAt.congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ico_mem_nhdsGE (inv_pos.mpr hβ))
        fun t ht ↦ smoothAbsDeriv_eq_poly ht.1 ht.2.le)
      (smoothAbsDeriv_eq_poly le_rfl (inv_nonneg.mpr hβ.le))
  have h0 : HasDerivWithinAt (smoothAbsDeriv β) (smoothAbsDeriv2 β 0) (Set.Iic 0) 0 := by
    have hcomp := ((by simpa using hpos0 :
        HasDerivWithinAt (smoothAbsDeriv β) (smoothAbsDeriv2 β (-0)) (Set.Ici 0) (-0)).comp
      (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      (fun y hy ↦ Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hy)))).neg
    have hfun : -(smoothAbsDeriv β ∘ Neg.neg) = smoothAbsDeriv β :=
      funext fun y ↦ by dsimp; rw [smoothAbsDeriv_neg hβ, neg_neg]
    rw [hfun] at hcomp; simpa using hcomp
  exact hasDerivAt_nonneg_of_Icc_Ici (inv_pos.mpr hβ)
    (fun y hy ↦ smoothAbsDeriv_eq_poly hy.1 hy.2)
    (fun y hy ↦ smoothAbsDeriv_eq_one hβ hy) hpoly hconst h0 hx

/-- For `0 < β`, `smoothAbsDeriv β` is differentiable everywhere with derivative
`smoothAbsDeriv2 β`. -/
theorem hasDerivAt_smoothAbsDeriv {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (smoothAbsDeriv β) (smoothAbsDeriv2 β x) x := by
  rcases le_total 0 x with hx | hx
  · exact hasDerivAt_smoothAbsDeriv_of_nonneg hβ hx
  · have hcomp := ((hasDerivAt_smoothAbsDeriv_of_nonneg hβ (neg_nonneg.mpr hx)).comp x
      (hasDerivAt_neg x)).neg
    have hfun : -(smoothAbsDeriv β ∘ Neg.neg) = smoothAbsDeriv β :=
      funext fun y ↦ by dsimp; rw [smoothAbsDeriv_neg hβ, neg_neg]
    rw [hfun, smoothAbsDeriv2_even, mul_neg_one, neg_neg] at hcomp; exact hcomp

/-- For `0 < β`, `smoothAbsDeriv2 β` agrees with `x ↦ max 0 (-2 * β ^ 2 * |x| + 2 * β)`. -/
theorem smoothAbsDeriv2_eq_max {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    smoothAbsDeriv2 β x = max 0 (-2 * β ^ 2 * |x| + 2 * β) := by
  simp only [smoothAbsDeriv2]; symm
  split_ifs with hle
  · refine max_eq_right ?_
    have hmul : β * |x| ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle hβ.le).trans_eq (mul_inv_cancel₀ hβ.ne')
    nlinarith
  · refine max_eq_left ?_
    have hmul : 1 < β * |x| :=
      (mul_inv_cancel₀ hβ.ne').symm.trans_lt (mul_lt_mul_of_pos_left (not_le.mp hle) hβ)
    nlinarith

/-- For `0 < β`, `smoothAbs β` is twice continuously differentiable on `ℝ`. -/
theorem contDiff_smoothAbs {β : ℝ} (hβ : 0 < β) : ContDiff ℝ 2 (smoothAbs β) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothAbs hβ x).differentiableAt, by simp, ?_⟩
  rw [show deriv (smoothAbs β) = smoothAbsDeriv β from
      funext fun x ↦ (hasDerivAt_smoothAbs hβ x).deriv,
    show (↑(1 : ℕ) : WithTop ℕ∞) = 1 from rfl, contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothAbsDeriv hβ x).differentiableAt, ?_⟩
  rw [show deriv (smoothAbsDeriv β) = smoothAbsDeriv2 β from
      funext fun x ↦ (hasDerivAt_smoothAbsDeriv hβ x).deriv,
    show smoothAbsDeriv2 β = fun x ↦ max 0 (-2 * β ^ 2 * |x| + 2 * β) from
      funext (smoothAbsDeriv2_eq_max hβ)]
  fun_prop

/-- `smoothAbs β` is nonnegative everywhere when `0 < β`. -/
theorem smoothAbs_nonneg {β : ℝ} (hβ : 0 < β) (x : ℝ) : 0 ≤ smoothAbs β x := by
  simp only [smoothAbs]
  split_ifs with hle
  · have h3 : |x| ^ 3 ≤ β⁻¹ * x ^ 2 := by
      calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
        _ ≤ β⁻¹ * |x| ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = β⁻¹ * x ^ 2 := by rw [sq_abs]
    have h4 : (1 / 3 : ℝ) * β ^ 2 * |x| ^ 3 ≤ (1 / 3 : ℝ) * β * x ^ 2 :=
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by field_simp [hβ.ne'])
    have : 0 ≤ (3 * β)⁻¹ := by positivity
    have : 0 ≤ β * x ^ 2 := by positivity
    linarith
  · exact abs_nonneg x

/-- For `0 < β`, `|smoothAbsDeriv β x| ≤ 1` everywhere. -/
theorem abs_smoothAbsDeriv_le_one {β : ℝ} (hβ : 0 < β) (x : ℝ) : |smoothAbsDeriv β x| ≤ 1 := by
  simp only [smoothAbsDeriv]
  split_ifs with hle hpos
  · have h1 : β * |x| ≤ 1 := (mul_le_mul_of_nonneg_left hle hβ.le).trans_eq (mul_inv_cancel₀ hβ.ne')
    have hx0 : 0 ≤ |x| := abs_nonneg x
    rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ -β ^ 2 * |x| + 2 * β)]
    nlinarith [sq_nonneg (1 - β * |x|)]
  · norm_num
  · norm_num

/-- `smoothAbs β` is `1`-Lipschitz on `ℝ` when `0 < β`. -/
theorem abs_smoothAbs_sub_le {β : ℝ} (hβ : 0 < β) (x y : ℝ) :
    |smoothAbs β x - smoothAbs β y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hasDerivAt_smoothAbs hβ z).hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using abs_smoothAbsDeriv_le_one hβ z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- For `0 < β`, `smoothAbsDeriv2 β` is nonnegative everywhere. -/
theorem smoothAbsDeriv2_nonneg {β : ℝ} (hβ : 0 < β) (x : ℝ) : 0 ≤ smoothAbsDeriv2 β x := by
  rw [smoothAbsDeriv2_eq_max hβ]; exact le_max_left _ _

/-- For `0 < β`, `smoothAbsDeriv2 β x ≤ 2 * β` everywhere. -/
theorem smoothAbsDeriv2_le_two_mul {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    smoothAbsDeriv2 β x ≤ 2 * β := by
  rw [smoothAbsDeriv2_eq_max hβ]; refine max_le (by positivity) ?_
  have : 0 ≤ β ^ 2 * |x| := by positivity
  linarith

/-- Sharp approximation bound $|\delta_\beta(x) - |x|| \le (3\beta)^{-1} \mathbf{1}_{[-\beta^{-1},
\beta^{-1}]}(x)$ for `0 < β`. -/
theorem abs_smoothAbs_sub_abs_le {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    |smoothAbs β x - abs x| ≤ (3 * β)⁻¹ * Set.indicator (Set.Icc (-β⁻¹) β⁻¹) 1 x := by
  by_cases hle : |x| ≤ β⁻¹
  · have hmem : x ∈ Set.Icc (-β⁻¹) β⁻¹ := abs_le.mp hle
    simp only [smoothAbs, hle, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    have hdiff : -(1 / 3 : ℝ) * β ^ 2 * |x| ^ 3 + β * x ^ 2 + (3 * β)⁻¹ - |x| =
        (3 * β)⁻¹ * (1 - β * |x|) ^ 3 := by rw [← sq_abs x]; field_simp [hβ.ne']; ring
    have h1 : 0 ≤ 1 - β * |x| := by
      have := (mul_le_mul_of_nonneg_left hle hβ.le).trans_eq (mul_inv_cancel₀ hβ.ne'); linarith
    have h2 : 1 - β * |x| ≤ 1 := by
      have : 0 ≤ β * |x| := by positivity
      linarith
    rw [hdiff, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (pow_nonneg h1 3))]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) (pow_le_one₀ h1 h2)
  · have hmem : x ∉ Set.Icc (-β⁻¹) β⁻¹ := fun h ↦ hle (abs_le.mpr h)
    simp [smoothAbs, hle, Set.indicator_of_notMem hmem]

/-- Uniform approximation bound $|\delta_\beta(x) - |x|| \le \frac{8}{3\beta}
\mathbf{1}_{[-\beta^{-1}, \beta^{-1}]}(x)$ (`appendix.tex` L100) for `0 < β`. -/
theorem abs_smoothAbs_sub_abs_le_eight_div {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    |smoothAbs β x - abs x| ≤ (8 / (3 * β)) * Set.indicator (Set.Icc (-β⁻¹) β⁻¹) 1 x := by
  refine (abs_smoothAbs_sub_abs_le hβ x).trans ?_
  gcongr
  · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (inv_nonneg.mpr (by positivity)) (by norm_num)

/-- Smoothing bandwidth sequence $\beta_{T,S} = (TS)^{3/4}$ (`appendix.tex` L75). -/
@[expose] def smoothRate (T S : ℕ) : ℝ := ((T : ℝ) * S) ^ ((3 : ℝ) / 4)

/-- Definitional expansion of `smoothRate`. -/
theorem smoothRate_def (T S : ℕ) : smoothRate T S = ((T : ℝ) * S) ^ ((3 : ℝ) / 4) := rfl

/-- `smoothRate T S` is strictly positive whenever `1 ≤ T` and `1 ≤ S`. -/
theorem smoothRate_pos {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) : 0 < smoothRate T S :=
  Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)) _

/-- Smoothed sample LAD objective $Q^*_{T,S}(\theta) = \frac{1}{TS} \sum_{t=1}^T \sum_{s=1}^S
\delta_{\beta_{T,S}}(y(t, s) - \mu(t, s; \theta))$ (`appendix.tex` L66). -/
@[expose] def smoothLADObj {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ) (ω : Ω)
    (θ : Param p) : ℝ :=
  ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
    smoothAbs (smoothRate T S) (y t s ω - sinusoidSignal θ t s)

/-- Definitional expansion of `smoothLADObj`. -/
theorem smoothLADObj_def {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ) (ω : Ω)
    (θ : Param p) :
    smoothLADObj y T S ω θ =
      ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        smoothAbs (smoothRate T S) (y t s ω - sinusoidSignal θ t s) := rfl

/-- `smoothLADObj` is invariant under component block permutations. -/
@[simp]
theorem smoothLADObj_permuteParam {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (σ : Equiv.Perm (Fin p)) (θ : Param p) :
    smoothLADObj y T S ω (permuteParam σ θ) = smoothLADObj y T S ω θ := by simp [smoothLADObj]

/-- `smoothAbs β` is continuous on `ℝ` for every `β : ℝ`. -/
@[fun_prop]
theorem continuous_smoothAbs (β : ℝ) : Continuous (smoothAbs β) := by
  rcases lt_trichotomy 0 β with hβ | rfl | hβ
  · exact (contDiff_smoothAbs hβ).continuous
  · rw [show smoothAbs 0 = abs from funext fun x ↦ by
      simp only [smoothAbs, inv_zero, abs_nonpos_iff]; split_ifs with hx <;> simp [hx]]
    exact continuous_abs
  · rw [show smoothAbs β = abs from funext fun x ↦ by
      simp [smoothAbs, not_le.mpr (lt_of_lt_of_le (inv_lt_zero.mpr hβ) (abs_nonneg x))]]
    exact continuous_abs

/-- For fixed `y`, `(T, S)`, and `ω`, `smoothLADObj y T S ω` is continuous on `Param p`. -/
@[fun_prop]
theorem continuous_smoothLADObj {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) : Continuous (smoothLADObj (p := p) y T S ω) := by unfold smoothLADObj; fun_prop

/-- For fixed `θ : Param p`, `ω ↦ smoothLADObj y T S ω θ` is measurable whenever each `y t s` is
measurable. -/
theorem measurable_smoothLADObj {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s)) (T S : ℕ) (θ : Param p) :
    Measurable (fun ω ↦ smoothLADObj y T S ω θ) := by
  have hsum : Measurable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
      smoothAbs (smoothRate T S) (y t s ω - sinusoidSignal θ t s)) :=
    Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun s _ ↦
      (continuous_smoothAbs _).measurable.comp ((hy t s).sub_const _)
  simpa only [smoothLADObj] using hsum.const_mul ((T * S : ℝ)⁻¹)

/-! ### 2. Measurable smooth minimizer and uniform approximation in probability -/

private lemma sum_Icc_one_eq_sum_fin' (T : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, f t = ∑ t : Fin T, f (t.1 + 1) := by
  symm; refine Finset.sum_bij (fun (t : Fin T) _ ↦ t.1 + 1)
    (fun t _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos t.1, t.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)) ?_ (fun _ _ ↦ rfl)
  intro n hn; obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
  exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hn1⟩

/-- Existence of a Borel-measurable smoothed LAD estimator sequence `θ'_hat T S : Ω → Param p`
taking values in any nonempty compact subset `Θ' : Set (Param p)` and minimizing
`smoothLADObj y T S ω` on `Θ'` pointwise in `ω`. -/
theorem exists_measurable_smoothMinimizer {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s))
    {Θ' : Set (Param p)} (hΘ'_ne : Θ'.Nonempty) (hΘ'_comp : IsCompact Θ') :
    ∃ θ'_hat : ℕ → ℕ → Ω → Param p,
      (∀ T S, Measurable (θ'_hat T S)) ∧
      ∀ T S ω, θ'_hat T S ω ∈ Θ' ∧ IsMinOn (smoothLADObj y T S ω) Θ' (θ'_hat T S ω) := by
  have hsingle : ∀ T S : ℕ, ∃ f : Ω → Param p, Measurable f ∧
      ∀ ω, f ω ∈ Θ' ∧ IsMinOn (smoothLADObj y T S ω) Θ' (f ω) := fun T S ↦ by
    let Γ : (Fin T × Fin S → ℝ) → Set (Param p) := fun _ ↦ Θ'
    let F : (Fin T × Fin S → ℝ) → Param p → ℝ := fun x θ ↦
      -(((T * S : ℝ)⁻¹) * ∑ t : Fin T, ∑ s : Fin S,
        smoothAbs (smoothRate T S) (x (t, s) - sinusoidSignal θ (t.1 + 1) (s.1 + 1)))
    have hF : Continuous (Function.uncurry F) := by
      change Continuous (fun q : (Fin T × Fin S → ℝ) × Param p ↦
        -(((T * S : ℝ)⁻¹) * ∑ t : Fin T, ∑ s : Fin S,
          smoothAbs (smoothRate T S) (q.1 (t, s) - sinusoidSignal q.2 (t.1 + 1) (s.1 + 1))))
      fun_prop
    obtain ⟨σ, hσ_meas, hσ_max, -, -⟩ := MeasureTheory.exists_measurable_mem_argmaxCorrespondence
      ⟨fun _ ↦ hΘ'_ne, fun _ ↦ hΘ'_comp, UpperHemicontinuous.const, LowerHemicontinuous.const⟩ hF
    let obs : Ω → (Fin T × Fin S → ℝ) := fun ω ts ↦ y (ts.1.1 + 1) (ts.2.1 + 1) ω
    refine ⟨fun ω ↦ σ (obs ω),
      hσ_meas.comp (measurable_pi_iff.mpr fun ts ↦ hy (ts.1.1 + 1) (ts.2.1 + 1)), fun ω ↦ ?_⟩
    obtain ⟨hmem, hismax⟩ := (mem_argmaxCorrespondence_iff).mp (hσ_max (obs ω))
    refine ⟨hmem, fun θ hθ ↦ ?_⟩
    have hF_eq : ∀ θ', F (obs ω) θ' = -smoothLADObj y T S ω θ' := fun θ' ↦ by
      simp only [F, smoothLADObj, obs]; congr 2; rw [sum_Icc_one_eq_sum_fin']
      exact Finset.sum_congr rfl fun t _ ↦ (sum_Icc_one_eq_sum_fin' S fun s ↦
        smoothAbs (smoothRate T S) (y (t.1 + 1) s ω - sinusoidSignal θ' (t.1 + 1) s)).symm
    have hle : F (obs ω) θ ≤ F (obs ω) (σ (obs ω)) := hismax hθ
    rw [hF_eq θ, hF_eq (σ (obs ω)), neg_le_neg_iff] at hle; exact hle
  choose θ'_hat hmeas hmin using hsingle; exact ⟨θ'_hat, hmeas, hmin⟩

/-- Existence of a Borel-measurable smoothed LAD estimator sequence taking values in `paramBox K p`
when `K` is nonempty and compact. -/
theorem exists_measurable_smoothMinimizer_paramBox {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s))
    {K : Set ℝ} (hK_ne : K.Nonempty) (hK : IsCompact K) :
    ∃ θ'_hat : ℕ → ℕ → Ω → Param p,
      (∀ T S, Measurable (θ'_hat T S)) ∧
      ∀ T S ω, θ'_hat T S ω ∈ paramBox K p ∧
        IsMinOn (smoothLADObj y T S ω) (paramBox K p) (θ'_hat T S ω) :=
  exists_measurable_smoothMinimizer hy (nonempty_paramBox hK_ne p) (isCompact_paramBox hK)

private lemma abs_smoothAbs_sub_abs_sub_le {β : ℝ} (hβ : 0 < β) (u₁ u₂ : ℝ) :
    |(smoothAbs β u₁ - abs u₁) - (smoothAbs β u₂ - abs u₂)| ≤ 2 * |u₁ - u₂| := by
  rw [show (smoothAbs β u₁ - abs u₁) - (smoothAbs β u₂ - abs u₂) =
    (smoothAbs β u₁ - smoothAbs β u₂) - (abs u₁ - abs u₂) by ring]
  linarith [abs_sub (smoothAbs β u₁ - smoothAbs β u₂) (abs u₁ - abs u₂),
    abs_smoothAbs_sub_le hβ u₁ u₂, abs_abs_sub_abs_le_abs_sub u₁ u₂]

private lemma abs_coord_le_norm {p : ℕ} (v : Param p) (x : Fin p × Fin 4) : |v x| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v x

private lemma abs_cos_sub_cos_le_abs (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_cos z).hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

private lemma abs_sin_sub_sin_le_abs (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

private lemma abs_mul_trig_sub_le {f : ℝ → ℝ} (hf1 : ∀ z, |f z| ≤ 1)
    (hflip : ∀ x y, |f x - f y| ≤ |x - y|)
    {a₁ a₂ M φ₁ φ₂ d₁ d₂ : ℝ} (hM : 0 ≤ M) (ha₂ : |a₂| ≤ M)
    (ha : |a₁ - a₂| ≤ d₁) (hφ : |φ₁ - φ₂| ≤ d₂) :
    |a₁ * f φ₁ - a₂ * f φ₂| ≤ d₁ + M * d₂ := by
  rw [show a₁ * f φ₁ - a₂ * f φ₂ = (a₁ - a₂) * f φ₁ + a₂ * (f φ₁ - f φ₂) by ring]
  calc |(a₁ - a₂) * f φ₁ + a₂ * (f φ₁ - f φ₂)|
      ≤ |a₁ - a₂| * |f φ₁| + |a₂| * |f φ₁ - f φ₂| := by
        simpa [abs_mul] using abs_add_le ((a₁ - a₂) * f φ₁) (a₂ * (f φ₁ - f φ₂))
    _ ≤ d₁ * 1 + M * d₂ :=
        add_le_add (mul_le_mul ha (hf1 φ₁) (abs_nonneg _) ((abs_nonneg _).trans ha))
          (mul_le_mul ha₂ ((hflip φ₁ φ₂).trans hφ) (abs_nonneg _) hM)
    _ = d₁ + M * d₂ := by ring

private lemma abs_sinusoidSignal_sub_le {p : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {θ₁ θ₂ : Param p} (hθ₂ : ∀ k, |ampA θ₂ k| ≤ M ∧ |ampB θ₂ k| ≤ M) (t s : ℕ) :
    |sinusoidSignal θ₁ t s - sinusoidSignal θ₂ t s| ≤
      4 * (p : ℝ) * (1 + M * ((t : ℝ) + s)) * dist θ₁ θ₂ := by
  rw [dist_eq_norm, sinusoidSignal_eq, sinusoidSignal_eq]
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin p,
        |(ampA θ₁ k * Real.cos (freqL θ₁ k * t + freqM θ₁ k * s) +
            ampB θ₁ k * Real.sin (freqL θ₁ k * t + freqM θ₁ k * s)) -
          (ampA θ₂ k * Real.cos (freqL θ₂ k * t + freqM θ₂ k * s) +
            ampB θ₂ k * Real.sin (freqL θ₂ k * t + freqM θ₂ k * s))|
      ≤ ∑ _k : Fin p, (4 * (1 + M * ((t : ℝ) + s)) * ‖θ₁ - θ₂‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        let φ₁ := freqL θ₁ k * t + freqM θ₁ k * s
        let φ₂ := freqL θ₂ k * t + freqM θ₂ k * s
        have hφ : |φ₁ - φ₂| ≤ ((t : ℝ) + s) * ‖θ₁ - θ₂‖ := by
          rw [show φ₁ - φ₂ = (freqL θ₁ k - freqL θ₂ k) * t + (freqM θ₁ k - freqM θ₂ k) * s by
            dsimp only [φ₁, φ₂]; ring]
          calc |(freqL θ₁ k - freqL θ₂ k) * t + (freqM θ₁ k - freqM θ₂ k) * s|
              ≤ |freqL θ₁ k - freqL θ₂ k| * t + |freqM θ₁ k - freqM θ₂ k| * s := by
                simpa [abs_mul, Nat.abs_cast] using
                  abs_add_le ((freqL θ₁ k - freqL θ₂ k) * t) ((freqM θ₁ k - freqM θ₂ k) * s)
            _ ≤ ‖θ₁ - θ₂‖ * t + ‖θ₁ - θ₂‖ * s := by
                gcongr
                exacts [abs_coord_le_norm (θ₁ - θ₂) (k, 2), abs_coord_le_norm (θ₁ - θ₂) (k, 3)]
            _ = ((t : ℝ) + s) * ‖θ₁ - θ₂‖ := by ring
        have hcos := abs_mul_trig_sub_le Real.abs_cos_le_one abs_cos_sub_cos_le_abs hM (hθ₂ k).1
          (a₁ := ampA θ₁ k) (abs_coord_le_norm (θ₁ - θ₂) (k, 0)) hφ
        have hsin := abs_mul_trig_sub_le Real.abs_sin_le_one abs_sin_sub_sin_le_abs hM (hθ₂ k).2
          (a₁ := ampB θ₁ k) (abs_coord_le_norm (θ₁ - θ₂) (k, 1)) hφ
        rw [show (ampA θ₁ k * Real.cos φ₁ + ampB θ₁ k * Real.sin φ₁) -
            (ampA θ₂ k * Real.cos φ₂ + ampB θ₂ k * Real.sin φ₂) =
            (ampA θ₁ k * Real.cos φ₁ - ampA θ₂ k * Real.cos φ₂) +
              (ampB θ₁ k * Real.sin φ₁ - ampB θ₂ k * Real.sin φ₂) by ring]
        have hnonneg : 0 ≤ (1 + M * ((t : ℝ) + s)) * ‖θ₁ - θ₂‖ := by positivity
        linarith [abs_add_le (ampA θ₁ k * Real.cos φ₁ - ampA θ₂ k * Real.cos φ₂)
          (ampB θ₁ k * Real.sin φ₁ - ampB θ₂ k * Real.sin φ₂),
          show ‖θ₁ - θ₂‖ + M * (((t : ℝ) + s) * ‖θ₁ - θ₂‖) =
            (1 + M * ((t : ℝ) + s)) * ‖θ₁ - θ₂‖ by ring]
    _ = 4 * (p : ℝ) * (1 + M * ((t : ℝ) + s)) * ‖θ₁ - θ₂‖ := by
        simp [Finset.sum_const]; ring

private def tsObjDiff {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ) (ω : Ω)
    (θ : Param p) : ℝ :=
  (T * S : ℝ) * |smoothLADObj y T S ω θ - ladObjective y T S ω θ|

private lemma ts_abs_smoothLADObj_sub_ladObjective_lipschitz {p : ℕ} {Ω : Type*}
    (y : ℕ → ℕ → Ω → ℝ) {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    {M : ℝ} (hM : 0 ≤ M) {θ₁ θ₂ : Param p}
    (hθ₂ : ∀ k, |ampA θ₂ k| ≤ M ∧ |ampB θ₂ k| ≤ M) (ω : Ω) :
    abs (tsObjDiff y T S ω θ₁ - tsObjDiff y T S ω θ₂) ≤
      8 * (p : ℝ) * (T : ℝ) * S * (1 + M * ((T : ℝ) + S)) * dist θ₁ θ₂ := by
  have hTS_pos : (0 : ℝ) < (T : ℝ) * S := mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)
  have hrew : ∀ θ : Param p, tsObjDiff y T S ω θ =
      |∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        (smoothAbs (smoothRate T S) (y t s ω - sinusoidSignal θ t s) -
          abs (y t s ω - sinusoidSignal θ t s))| := fun θ ↦ by
    dsimp only [tsObjDiff]
    simp_rw [ladObjective_eq]
    simp only [smoothLADObj, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hTS_pos), ← mul_assoc, mul_inv_cancel₀ hTS_pos.ne', one_mul,
      ← Finset.sum_sub_distrib]
  rw [hrew θ₁, hrew θ₂]; refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  simp only [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ Finset.Icc 1 T, |∑ s ∈ Finset.Icc 1 S, _|
      ≤ ∑ _t ∈ Finset.Icc 1 T, ∑ _s ∈ Finset.Icc 1 S,
          (8 * (p : ℝ) * (1 + M * ((T : ℝ) + S)) * dist θ₁ θ₂) := by
        refine Finset.sum_le_sum fun t ht ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
        have ht_le : (t : ℝ) ≤ T := by exact_mod_cast (Finset.mem_Icc.mp ht).2
        have hs_le : (s : ℝ) ≤ S := by exact_mod_cast (Finset.mem_Icc.mp hs).2
        have h1 := abs_smoothAbs_sub_abs_sub_le (smoothRate_pos hT hS)
          (y t s ω - sinusoidSignal θ₁ t s) (y t s ω - sinusoidSignal θ₂ t s)
        rw [show (y t s ω - sinusoidSignal θ₁ t s) - (y t s ω - sinusoidSignal θ₂ t s) =
          -(sinusoidSignal θ₁ t s - sinusoidSignal θ₂ t s) by ring, abs_neg] at h1
        have h2 := abs_sinusoidSignal_sub_le (θ₁ := θ₁) (θ₂ := θ₂) hM hθ₂ t s
        have h3 : 4 * (p : ℝ) * (1 + M * ((t : ℝ) + s)) * dist θ₁ θ₂ ≤
            4 * (p : ℝ) * (1 + M * ((T : ℝ) + S)) * dist θ₁ θ₂ := by gcongr
        linarith
    _ = 8 * (p : ℝ) * (T : ℝ) * S * (1 + M * ((T : ℝ) + S)) * dist θ₁ θ₂ := by
        simp [Finset.sum_const, Nat.card_Icc]; ring

private lemma exists_finset_net_paramBox (K : Set ℝ) (p : ℕ)
    {M_K : ℝ} (hMK : ∀ y ∈ abs '' K, y ≤ M_K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ 𝒢 : Finset (Param p),
      (∀ θ ∈ paramBox K p, ∃ θ' ∈ 𝒢, dist θ θ' ≤ δ) ∧
      (𝒢.card : ℝ) ≤
        ((2 * (max (max M_K Real.pi) 1) * Real.sqrt (4 * (p : ℝ) + 1)) / δ + 2) ^ (4 * p) := by
  let R : ℝ := max (max M_K Real.pi) 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hcoord_bd : ∀ θ ∈ paramBox K p, ∀ x : Fin p × Fin 4, |θ x| ≤ R := fun θ hθ ⟨k, j⟩ ↦ by
    have hK_bd : ∀ z ∈ K, |z| ≤ R := fun z hz ↦
      (hMK |z| (Set.mem_image_of_mem abs hz)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hpi_bd : ∀ z ∈ Set.Icc (0 : ℝ) Real.pi, |z| ≤ R := fun z hz ↦ by
      rw [abs_of_nonneg hz.1]; exact hz.2.trans ((le_max_right _ _).trans (le_max_left _ _))
    fin_cases j <;> [exact hK_bd _ (hθ k).1; exact hK_bd _ (hθ k).2.1;
      exact hpi_bd _ (hθ k).2.2.1; exact hpi_bd _ (hθ k).2.2.2]
  let C_net : ℝ := 2 * R * Real.sqrt (4 * (p : ℝ) + 1)
  have hC_pos : 0 < C_net := by positivity
  let N : ℕ := Nat.ceil (C_net / δ) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge : C_net / δ ≤ (N : ℝ) :=
    (Nat.le_ceil (C_net / δ)).trans (Nat.cast_le.mpr (Nat.le_succ _))
  let grid : (Fin p × Fin 4 → Fin N) → Param p := fun f ↦
    WithLp.toLp 2 (fun x ↦ -R + (2 * R / (N : ℝ)) * (f x : ℝ))
  refine ⟨Finset.univ.image grid, fun θ hθ ↦ ?_, ?_⟩
  · let f : Fin p × Fin 4 → Fin N := fun x ↦
      ⟨min (N - 1) ⌊(θ x + R) * (N : ℝ) / (2 * R)⌋₊,
        Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) zero_lt_one)⟩
    refine ⟨grid f, Finset.mem_image_of_mem _ (Finset.mem_univ f), ?_⟩
    have hcoord_close : ∀ x : Fin p × Fin 4, |θ x - grid f x| ≤ 2 * R / (N : ℝ) := fun x ↦ by
      have hx_le := abs_le.mp (hcoord_bd θ hθ x)
      let u : ℝ := (θ x + R) * (N : ℝ) / (2 * R)
      have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hN_pos.le) (by positivity)
      have huN : u ≤ (N : ℝ) := by rw [div_le_iff₀ (by positivity)]; nlinarith [hx_le.2]
      have hdiff_u : |u - (f x : ℝ)| ≤ 1 := by
        change |u - ((min (N - 1) ⌊u⌋₊ : ℕ) : ℝ)| ≤ 1
        by_cases hmin : ⌊u⌋₊ ≤ N - 1
        · rw [min_eq_right hmin, abs_le]
          have hfl1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
          have hfl2 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
          dsimp only [u] at hfl1 hfl2 ⊢
          exact ⟨by linarith, by linarith⟩
        · have hge : N - 1 ≤ ⌊u⌋₊ := le_of_not_ge hmin
          have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (by omega)
          have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ u := (Nat.cast_le.mpr hge).trans (Nat.floor_le hu0)
          rw [min_eq_left hge, abs_le]; exact ⟨by linarith, by linarith⟩
      rw [show θ x - grid f x = (2 * R / (N : ℝ)) * (u - (f x : ℝ)) by
        simp only [grid, u]; field_simp [hR_pos.ne', hN_pos.ne']; ring,
        abs_mul, abs_of_pos (div_pos (by positivity) hN_pos)]
      exact mul_le_of_le_one_right (div_nonneg (by positivity) hN_pos.le) hdiff_u
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum_sq : ∑ x : Fin p × Fin 4, ‖(θ - grid f) x‖ ^ 2 ≤
        (4 * (p : ℝ)) * (2 * R / (N : ℝ)) ^ 2 := by
      calc ∑ x : Fin p × Fin 4, ‖(θ - grid f) x‖ ^ 2
          ≤ ∑ _x : Fin p × Fin 4, (2 * R / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun x _ ↦ by
            rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (div_nonneg (by positivity) hN_pos.le), abs_abs]
              exact hcoord_close x)
        _ = (4 * (p : ℝ)) * (2 * R / (N : ℝ)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
    calc Real.sqrt (∑ x : Fin p × Fin 4, ‖(θ - grid f) x‖ ^ 2)
        ≤ Real.sqrt ((4 * (p : ℝ)) * (2 * R / (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt (4 * (p : ℝ)) * (2 * R / (N : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (div_nonneg (by positivity) hN_pos.le)]
      _ ≤ Real.sqrt (4 * (p : ℝ) + 1) * (2 * R / (N : ℝ)) := by gcongr; linarith
      _ = C_net / (N : ℝ) := by dsimp only [C_net]; field_simp [hN_pos.ne']
      _ ≤ δ := by
          rw [div_le_iff₀ hN_pos]; have := (div_le_iff₀ hδ).mp hN_ge; linarith [mul_comm (N : ℝ) δ]
  · calc ((Finset.univ.image grid).card : ℝ)
        ≤ (Finset.univ : Finset (Fin p × Fin 4 → Fin N)).card := by
          exact_mod_cast Finset.card_image_le
      _ = (N : ℝ) ^ (4 * p) := by simp [Fintype.card_prod, Fintype.card_fin, mul_comm p 4]
      _ ≤ (C_net / δ + 2) ^ (4 * p) := by
          gcongr
          have hceil := (Nat.ceil_lt_add_one (div_nonneg hC_pos.le hδ.le)).le
          have hN_cast : (N : ℝ) = (Nat.ceil (C_net / δ) : ℝ) + 1 := by simp [N]
          linarith

private lemma prob_shift_add_noise_mem_Icc_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {M_g : ℝ} (hMg : ∀ x, g x ≤ M_g)
    (h r : ℝ) (hr : 0 ≤ r) (t s : ℕ) :
    P.real {ω | h + ε (t, s) ω ∈ Set.Icc (-r) r} ≤ 2 * M_g * r := by
  have heq : {ω | h + ε (t, s) ω ∈ Set.Icc (-r) r} =
      ε (t, s) ⁻¹' Set.Icc (-h - r) (-h + r) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmap : P.map (ε (t, s)) = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    (hnoise.identDistrib t s).map_eq.trans hnoise.map_eq
  have hint_g : Integrable g volume := integrable_of_isLADNoise hnoise
  rw [heq, show P.real (ε (t, s) ⁻¹' Set.Icc (-h - r) (-h + r)) =
      (P.map (ε (t, s))).real (Set.Icc (-h - r) (-h + r)) by
    simp only [Measure.real, Measure.map_apply (hnoise.measurable t s) measurableSet_Icc], hmap]
  simp only [Measure.real, withDensity_apply _ measurableSet_Icc]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g.integrableOn (ae_of_all _ hnoise.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦ hnoise.nonneg x)]
  calc ∫ x in Set.Icc (-h - r) (-h + r), g x
      ≤ ∫ _x in Set.Icc (-h - r) (-h + r), M_g := MeasureTheory.setIntegral_mono_on
        hint_g.integrableOn (integrableOn_const (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc (fun x _ ↦ hMg x)
    _ = 2 * M_g * r := by
        rw [MeasureTheory.setIntegral_const]; simp only [Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ -h + r - (-h - r)), smul_eq_mul]; ring

private lemma integral_prod_one_add_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ}
    (hindep : iIndepFun ε P) (hmeas : ∀ t s, Measurable (ε (t, s)))
    (I : Finset (ℕ × ℕ)) (h : ℕ × ℕ → ℝ) (r p_bd : ℝ)
    (hp : ∀ u ∈ I, P.real {ω | h u + ε u ω ∈ Set.Icc (-r) r} ≤ p_bd) :
    ∫ ω, ∏ u ∈ I, (1 + Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) (h u + ε u ω)) ∂P ≤
      (1 + p_bd) ^ I.card := by
  classical
  let X : ℕ × ℕ → Ω → ℝ := fun u ω ↦
    Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) (h u + ε u ω)
  have hX_meas : ∀ u, Measurable (X u) := fun u ↦
    (measurable_const.indicator measurableSet_Icc).comp ((hmeas u.1 u.2).const_add (h u))
  have hX_nn : ∀ u ω, 0 ≤ X u ω := fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hX_le1 : ∀ u ω, X u ω ≤ 1 := fun u ω ↦ by
    by_cases hmem : h u + ε u ω ∈ Set.Icc (-r) r <;> simp [X, hmem]
  have hφ_indep : iIndepFun (fun u ω ↦ 1 + X u ω) P :=
    hindep.comp (fun u x ↦ 1 + Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) (h u + x)) fun u ↦
      measurable_const.add
        ((measurable_const.indicator measurableSet_Icc).comp (measurable_const.add measurable_id))
  suffices hprod : ∀ J : Finset (ℕ × ℕ), (∀ u ∈ J, u ∈ I) →
      ∫ ω, ∏ u ∈ J, (1 + X u ω) ∂P ≤ (1 + p_bd) ^ J.card from hprod I fun _ hu ↦ hu
  intro J; induction J using Finset.induction_on with
  | empty => intro _; simp
  | @insert a J ha ih =>
    intro hsub; rw [Finset.card_insert_of_notMem ha, pow_succ']
    have h_indep : (fun ω ↦ 1 + X a ω) ⟂ᵢ[P] (∏ u ∈ J, fun ω ↦ 1 + X u ω) :=
      (hφ_indep.indepFun_finsetProd_of_notMem (fun u ↦ (hX_meas u).const_add 1) ha).symm
    have heq : (fun ω ↦ ∏ u ∈ insert a J, (1 + X u ω)) =
        fun ω ↦ (1 + X a ω) * (∏ u ∈ J, fun ω ↦ 1 + X u ω) ω := by
      ext ω; rw [Finset.prod_insert ha, Finset.prod_apply]
    have hmul_int :
        ∫ ω, (1 + X a ω) * (∏ u ∈ J, fun ω ↦ 1 + X u ω) ω ∂P =
          P[fun ω ↦ 1 + X a ω] * P[∏ u ∈ J, fun ω ↦ 1 + X u ω] := by
      have hJ_meas : AEStronglyMeasurable (∏ u ∈ J, fun ω ↦ 1 + X u ω) P := by
        convert (Finset.aestronglyMeasurable_fun_prod J fun u _ ↦
          ((hX_meas u).const_add 1).aestronglyMeasurable) using 1
        ext ω; simp
      exact _root_.ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral h_indep
        ((hX_meas a).const_add 1).aestronglyMeasurable hJ_meas
    have ha_int : ∫ ω, (1 + X a ω) ∂P ≤ 1 + p_bd := by
      rw [integral_add (integrable_const 1)
        (Integrable.of_bound (hX_meas a).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hX_nn a ω)]; exact hX_le1 a ω))]
      simp only [integral_const, probReal_univ, one_smul]
      have hXa : ∫ ω, X a ω ∂P = P.real {ω | h a + ε a ω ∈ Set.Icc (-r) r} := by
        simp only [X, ← Set.indicator_comp_right (f := fun ω ↦ h a + ε a ω), Function.comp_def]
        rw [MeasureTheory.integral_indicator_const _
          (((hmeas a.1 a.2).const_add (h a)) measurableSet_Icc), smul_eq_mul, mul_one]; rfl
      linarith [hXa ▸ hp a (hsub a (Finset.mem_insert_self a J))]
    have h1pb : 0 ≤ 1 + p_bd := by
      linarith [measureReal_nonneg (μ := P) (s := {ω | h a + ε a ω ∈ Set.Icc (-r) r}),
        hp a (hsub a (Finset.mem_insert_self a J))]
    rw [heq, hmul_int]
    simp only [Finset.prod_apply]
    exact mul_le_mul ha_int (ih fun u hu ↦ hsub u (Finset.mem_insert_of_mem hu))
      (integral_nonneg fun ω ↦ Finset.prod_nonneg fun u _ ↦ by dsimp; linarith [hX_nn u ω]) h1pb

private lemma rpow_poly_mul_exp_tendsto_zero (k : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (a * x ^ ((1 : ℝ) / 4) - b * x ^ ((3 : ℝ) / 4)))
      atTop (𝓝 0) := by
  have hbase : Tendsto (fun y : ℝ ↦ (2 / b) ^ (4 * k) *
      ((b / 2 * y) ^ (4 * k) * Real.exp (-(b / 2 * y)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * k)).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < b / 2))).const_mul ((2 / b) ^ (4 * k))
  let M₀ : ℝ := max 1 (2 * abs a / b + 1)
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hbase.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)))
    (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦
      mul_nonneg (pow_nonneg hx k) (Real.exp_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (M₀ ^ 4)] with x hx
  have hx_pos : 0 < x := (pow_pos hM₀_pos 4).trans_le hx
  let y : ℝ := x ^ ((1 : ℝ) / 4)
  have hy_ge : M₀ ≤ y :=
    (show M₀ = (M₀ ^ 4) ^ ((1 : ℝ) / 4) by
        rw [← Real.rpow_natCast M₀ 4, ← Real.rpow_mul hM₀_pos.le]; norm_num).trans_le
      (Real.rpow_le_rpow (pow_nonneg hM₀_pos.le 4) hx (by norm_num))
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy_ge
  have hx_eq : x = y ^ 4 := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hx34 : x ^ ((3 : ℝ) / 4) = y ^ 3 := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hexp_le : a * y - b * y ^ 3 ≤ -(b / 2 * y) := by
    have hay : a * y ≤ abs a * y := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
    have hby2 : abs a ≤ (b / 2) * y := by
      have h2 := (div_le_iff₀ hb).mp (show 2 * abs a / b ≤ y by
        linarith [le_max_right (1 : ℝ) (2 * abs a / b + 1)])
      linarith [mul_comm y b]
    have hby2y : abs a * y ≤ (b / 2) * y ^ 2 := by nlinarith
    have hnn : 0 ≤ b * y * (y - 1) * (y + 1 / 2) := by positivity
    linarith [show b * y ^ 3 - ((b / 2) * y ^ 2 + (b / 2) * y) =
      b * y * (y - 1) * (y + 1 / 2) by ring]
  have hpow_eq : (2 / b) ^ (4 * k) * (b / 2 * y) ^ (4 * k) = x ^ k := by
    rw [← mul_pow, show (2 / b) * (b / 2 * y) = y by field_simp [hb.ne'], hx_eq, ← pow_mul]
  calc x ^ k * Real.exp (a * x ^ ((1 : ℝ) / 4) - b * x ^ ((3 : ℝ) / 4))
      = (2 / b) ^ (4 * k) * ((b / 2 * y) ^ (4 * k) * Real.exp (a * y - b * y ^ 3)) := by
        rw [← mul_assoc, hpow_eq, hx34]
    _ ≤ (2 / b) ^ (4 * k) * ((b / 2 * y) ^ (4 * k) * Real.exp (-(b / 2 * y))) := by gcongr

private lemma prob_ts_smoothLADObj_sub_ladObjective_ge_le {p : ℕ} (θ₀ θ' : Param p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {M_g : ℝ} (hMg0 : 0 ≤ M_g) (hMg : ∀ x, g x ≤ M_g) {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    (ε₀ : ℝ) :
    P.real {ω | ε₀ / 2 ≤ tsObjDiff (observedSignal θ₀ ε) T S ω θ'} ≤
      Real.exp (2 * M_g * ((T : ℝ) * S) ^ ((1 : ℝ) / 4) -
        ((3 * Real.log 2 / 2) * ε₀) * ((T : ℝ) * S) ^ ((3 : ℝ) / 4)) := by
  have hTS_pos : (0 : ℝ) < (T : ℝ) * S := mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)
  have hβ_pos : 0 < smoothRate T S := smoothRate_pos hT hS
  let β : ℝ := smoothRate T S
  let I : Finset (ℕ × ℕ) := Finset.Icc 1 T ×ˢ Finset.Icc 1 S
  let h : ℕ × ℕ → ℝ := fun u ↦ sinusoidSignal θ₀ u.1 u.2 - sinusoidSignal θ' u.1 u.2
  let X : ℕ × ℕ → Ω → ℝ := fun u ω ↦
    Set.indicator (Set.Icc (-β⁻¹) β⁻¹) (fun _ ↦ (1 : ℝ)) (h u + ε u ω)
  have hX_meas : ∀ u, Measurable (X u) := fun u ↦
    (measurable_const.indicator measurableSet_Icc).comp
      ((hnoise.measurable u.1 u.2).const_add (h u))
  have hX_nn : ∀ u ω, 0 ≤ X u ω := fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hdiff_le : ∀ ω, tsObjDiff (observedSignal θ₀ ε) T S ω θ' ≤ (3 * β)⁻¹ * ∑ u ∈ I, X u ω := by
    intro ω
    have hrew : tsObjDiff (observedSignal θ₀ ε) T S ω θ' =
        |∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
          (smoothAbs β (h (t, s) + ε (t, s) ω) - abs (h (t, s) + ε (t, s) ω))| := by
      dsimp only [tsObjDiff]
      rw [smoothLADObj_def, ladObjective_eq]
      simp_rw [observedSignal_eq]
      simp only [h, β, ← mul_sub,
        abs_mul, abs_of_pos (inv_pos.mpr hTS_pos), ← mul_assoc, mul_inv_cancel₀ hTS_pos.ne',
        one_mul, ← Finset.sum_sub_distrib]
      congr 2; ext t; refine Finset.sum_congr rfl fun s _ ↦ ?_; ring_nf
    rw [hrew]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Finset.Icc 1 T, |∑ s ∈ Finset.Icc 1 S, _|
        ≤ ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, ((3 * β)⁻¹ * X (t, s) ω) :=
          Finset.sum_le_sum fun t _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ ↦ abs_smoothAbs_sub_abs_le hβ_pos _)
      _ = (3 * β)⁻¹ * ∑ u ∈ I, X u ω := by rw [Finset.sum_product]; simp only [Finset.mul_sum]
  let c : ℝ := (3 / 2 : ℝ) * ε₀ * β
  have hsub_c : {ω | ε₀ / 2 ≤ tsObjDiff (observedSignal θ₀ ε) T S ω θ'} ⊆
      {ω | c ≤ ∑ u ∈ I, X u ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h2 := mul_le_mul_of_nonneg_left (hω.trans (hdiff_le ω)) (show 0 ≤ 3 * β by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 3 * β ≠ 0), one_mul] at h2
    linarith [show (3 * β) * (ε₀ / 2) = c by dsimp only [c]; ring]
  let Y : Ω → ℝ := fun ω ↦ ∏ u ∈ I, (1 + X u ω)
  have hY_eq : ∀ ω, Y ω = (2 : ℝ) ^ (∑ u ∈ I, X u ω) := fun ω ↦
    (Finset.prod_congr rfl fun u _ ↦ by
      by_cases hmem : h u + ε u ω ∈ Set.Icc (-β⁻¹) β⁻¹
      · simp [X, Set.indicator_of_mem hmem]; norm_num
      · simp [X, Set.indicator_of_notMem hmem]).trans (Real.rpow_sum_of_pos zero_lt_two _ _).symm
  have hY_int : Integrable Y P := Integrable.of_bound
    (Finset.measurable_prod I fun u _ ↦ (hX_meas u).const_add 1).aestronglyMeasurable
    ((2 : ℝ) ^ I.card) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun u _ ↦ by linarith [hX_nn u ω])]
      have hprod_le2 : ∏ u ∈ I, (1 + X u ω) ≤ (2 : ℝ) ^ I.card := by
        have hstep : ∀ J : Finset (ℕ × ℕ), ∏ u ∈ J, (1 + X u ω) ≤ (2 : ℝ) ^ J.card := by
          intro J; induction J using Finset.induction_on with
          | empty => simp
          | @insert u J hu ih =>
            rw [Finset.prod_insert hu, Finset.card_insert_of_notMem hu, pow_succ']
            have hle2 : 1 + X u ω ≤ 2 := by
              by_cases hmem : h u + ε u ω ∈ Set.Icc (-β⁻¹) β⁻¹ <;> simp [X, hmem]; norm_num
            exact mul_le_mul hle2 ih
              (Finset.prod_nonneg fun v _ ↦ by linarith [hX_nn v ω]) (by norm_num)
        exact hstep I
      exact hprod_le2)
  have hexp_Y : (1 + 2 * M_g * β⁻¹) ^ I.card ≤
      Real.exp (2 * M_g * ((T : ℝ) * S) ^ ((1 : ℝ) / 4)) := by
    calc (1 + 2 * M_g * β⁻¹) ^ I.card
        ≤ (Real.exp (2 * M_g * β⁻¹)) ^ I.card :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * M_g * β⁻¹)]) _
      _ = Real.exp ((I.card : ℝ) * (2 * M_g * β⁻¹)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * M_g * ((T : ℝ) * S) ^ ((1 : ℝ) / 4)) := by
          congr 1
          simp only [I, Finset.card_product, Nat.card_Icc, Nat.cast_mul, Nat.add_sub_cancel]
          have hβ_inv : β⁻¹ = ((T : ℝ) * S) ^ (-(3 : ℝ) / 4) := by
            dsimp only [β, smoothRate]; rw [← Real.rpow_neg hTS_pos.le]; ring_nf
          rw [hβ_inv, show ((T : ℝ) * S) * (2 * M_g * ((T : ℝ) * S) ^ (-(3 : ℝ) / 4)) =
            2 * M_g * (((T : ℝ) * S) ^ (1 : ℝ) * ((T : ℝ) * S) ^ (-(3 : ℝ) / 4)) by
              rw [Real.rpow_one]; ring, ← Real.rpow_add hTS_pos]; norm_num
  have h2c_pos : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos zero_lt_two c
  calc P.real {ω | ε₀ / 2 ≤ tsObjDiff (observedSignal θ₀ ε) T S ω θ'}
      ≤ P.real {ω | (2 : ℝ) ^ c ≤ Y ω} := measureReal_mono fun ω hω ↦ by
        have hc := hsub_c hω; simp only [Set.mem_ofPred_eq] at hc ⊢
        rw [hY_eq ω]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hc
    _ ≤ ((2 : ℝ) ^ c)⁻¹ * ∫ ω, Y ω ∂P := by
        rw [inv_mul_eq_div, le_div_iff₀' h2c_pos]
        exact mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω ↦ by rw [hY_eq ω]; exact Real.rpow_nonneg zero_le_two _) hY_int _
    _ ≤ ((2 : ℝ) ^ c)⁻¹ * Real.exp (2 * M_g * ((T : ℝ) * S) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left
          ((integral_prod_one_add_indicator_le hnoise.iIndepFun hnoise.measurable I h β⁻¹
            (2 * M_g * β⁻¹) fun u _ ↦ prob_shift_add_noise_mem_Icc_le hnoise hMg (h u) β⁻¹
              (inv_nonneg.mpr hβ_pos.le) u.1 u.2).trans hexp_Y)
          (inv_nonneg.mpr h2c_pos.le)
    _ = Real.exp (2 * M_g * ((T : ℝ) * S) ^ ((1 : ℝ) / 4) -
          ((3 * Real.log 2 / 2) * ε₀) * ((T : ℝ) * S) ^ ((3 : ℝ) / 4)) := by
        rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg, ← Real.exp_add]
        congr 1; dsimp only [c, β, smoothRate]; ring

private lemma tendsto_mul_atTop_prod :
    Tendsto (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * q.2) (atTop ×ˢ atTop) atTop :=
  Filter.Tendsto.atTop_mul_atTop₀
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_fst)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_snd)

/-- Uniform approximation in probability (`appendix.tex` L78–118, Eq. `(5)`):
$$\sup_{\theta \in \Theta} TS \, |Q^*_{T,S}(\theta) - Q_{T,S}(\theta)| = o_p(1) \quad
\text{as } \min\{T, S\} \to \infty.$$ -/
theorem tendsto_measureReal_ts_sup_smoothLADObj_sub_ladObjective {p : ℕ} {K : Set ℝ}
    {θ₀ : Param p} (hK : IsInteriorParam K θ₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto (fun q : ℕ × ℕ ↦
        P.real {ω | ε₀ ≤ sSup ((fun θ ↦
          (q.1 * q.2 : ℝ) *
            |smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω θ -
              ladObjective (observedSignal θ₀ ε) q.1 q.2 ω θ|) '' paramBox K p)})
      (atTop ×ˢ atTop) (𝓝 0) := by
  change Tendsto (fun q : ℕ × ℕ ↦
      P.real {ω | ε₀ ≤ sSup (tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω '' paramBox K p)})
    (atTop ×ˢ atTop) (𝓝 0)
  obtain ⟨M_K, hMK⟩ := hK.isCompact.bddAbove_image continuous_abs.continuousOn
  obtain ⟨M_g', hMg'⟩ := bddAbove_range_of_isLADNoise hnoise
  let M_amp : ℝ := max M_K 0
  let M_g : ℝ := max M_g' 1
  let C_net0 : ℝ := 2 * (max (max M_K Real.pi) 1) * Real.sqrt (4 * (p : ℝ) + 1)
  let C_lip : ℝ := 8 * (p : ℝ) * (1 + 2 * M_amp) + 1
  have hM_amp_nonneg : 0 ≤ M_amp := le_max_right M_K 0
  have hMg : ∀ x, g x ≤ M_g := fun x ↦ (hMg' ⟨x, rfl⟩).trans (le_max_left _ _)
  have hamp_bd : ∀ θ ∈ paramBox K p, ∀ k : Fin p, |ampA θ k| ≤ M_amp ∧ |ampB θ k| ≤ M_amp :=
    fun θ hθ k ↦
      ⟨(hMK (Set.mem_image_of_mem abs (hθ k).1)).trans (le_max_left _ _),
       (hMK (Set.mem_image_of_mem abs (hθ k).2.1)).trans (le_max_left _ _)⟩
  have hdom := ((rpow_poly_mul_exp_tendsto_zero (8 * p) (2 * M_g)
    (by positivity : 0 < (3 * Real.log 2 / 2) * ε₀)).comp tendsto_mul_atTop_prod).const_mul
    ((4 * C_net0 * C_lip / ε₀ + 2) ^ (4 * p))
  rw [mul_zero] at hdom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards
    [eventually_ge_atTop (1 : ℕ) |>.prod_mk (eventually_ge_atTop (1 : ℕ))] with q ⟨hT, hS⟩
  have hTS_pos : (0 : ℝ) < (q.1 : ℝ) * q.2 := mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)
  have hTS_ge1 : (1 : ℝ) ≤ (q.1 : ℝ) * q.2 := by exact_mod_cast Nat.mul_pos hT hS
  have hTS_sq : (q.1 : ℝ) * q.2 ≤ ((q.1 : ℝ) * q.2) ^ 2 := by nlinarith
  let L : ℝ := 8 * (p : ℝ) * (q.1 : ℝ) * q.2 * (1 + M_amp * ((q.1 : ℝ) + q.2)) + 1
  have hL_pos : 0 < L := by positivity
  have hL_le : L ≤ C_lip * ((q.1 : ℝ) * q.2) ^ 2 := by
    have hT_le : (q.1 : ℝ) ≤ (q.1 : ℝ) * q.2 :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hS)
    have hS_le : (q.2 : ℝ) ≤ (q.1 : ℝ) * q.2 :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hT)
    have h1 : 1 + M_amp * ((q.1 : ℝ) + q.2) ≤ (1 + 2 * M_amp) * ((q.1 : ℝ) * q.2) := by nlinarith
    have h2 : ((q.1 : ℝ) * q.2) * (1 + M_amp * ((q.1 : ℝ) + q.2)) ≤
        (1 + 2 * M_amp) * ((q.1 : ℝ) * q.2) ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 hTS_pos.le).trans_eq (by ring)
    dsimp only [C_lip, L]; nlinarith [show (0 : ℝ) ≤ 8 * (p : ℝ) by positivity]
  obtain ⟨𝒢, h𝒢_cov, h𝒢_card⟩ :=
    exists_finset_net_paramBox K p hMK (by positivity : 0 < ε₀ / (4 * L))
  have hsub_union :
      {ω | ε₀ ≤ sSup (tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω '' paramBox K p)} ⊆
      ⋃ θ' ∈ 𝒢, {ω | ε₀ / 2 ≤ tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω θ'} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    by_contra hall; push Not at hall
    have hsup_le :
        sSup (tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω '' paramBox K p) ≤ 3 * ε₀ / 4 := by
      refine csSup_le ⟨tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω θ₀, θ₀, hK.mem_paramBox, rfl⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩
      obtain ⟨θ', hθ'𝒢, hdist⟩ := h𝒢_cov θ hθ
      have hlip := ts_abs_smoothLADObj_sub_ladObjective_lipschitz (observedSignal θ₀ ε) hT hS
        hM_amp_nonneg (hamp_bd θ hθ) ω (θ₁ := θ') (θ₂ := θ)
      have h1 : tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω θ -
            tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω θ' ≤
          abs (tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω θ' -
            tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω θ) :=
        abs_sub_comm (tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω θ')
          (tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω θ) ▸ le_abs_self _
      have hLdist : L * dist θ θ' ≤ ε₀ / 4 :=
        (mul_le_mul_of_nonneg_left hdist hL_pos.le).trans_eq (by dsimp only [L]; field_simp)
      rw [dist_comm] at hlip
      nlinarith [hall θ' hθ'𝒢, show (0 : ℝ) ≤ dist θ θ' from dist_nonneg]
    linarith
  have hcard_le : (𝒢.card : ℝ) ≤
      (4 * C_net0 * C_lip / ε₀ + 2) ^ (4 * p) * ((q.1 : ℝ) * q.2) ^ (8 * p) := by
    have hL_bd : 4 * C_net0 * L / ε₀ ≤ (4 * C_net0 * C_lip / ε₀) * ((q.1 : ℝ) * q.2) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hL_le (by positivity : 0 ≤ 4 * C_net0 / ε₀)
      linarith [show 4 * C_net0 / ε₀ * L = 4 * C_net0 * L / ε₀ by ring,
        show 4 * C_net0 / ε₀ * (C_lip * ((q.1 : ℝ) * q.2) ^ 2) =
          (4 * C_net0 * C_lip / ε₀) * ((q.1 : ℝ) * q.2) ^ 2 by ring]
    have h1 : C_net0 / (ε₀ / (4 * L)) + 2 ≤
        (4 * C_net0 * C_lip / ε₀ + 2) * ((q.1 : ℝ) * q.2) ^ 2 := by
      rw [div_div_eq_mul_div, mul_comm C_net0]
      have hcomm : 4 * L * C_net0 / ε₀ = 4 * C_net0 * L / ε₀ := by ring
      linarith
    calc (𝒢.card : ℝ) ≤ (C_net0 / (ε₀ / (4 * L)) + 2) ^ (4 * p) := h𝒢_card
      _ ≤ ((4 * C_net0 * C_lip / ε₀ + 2) * ((q.1 : ℝ) * q.2) ^ 2) ^ (4 * p) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = (4 * C_net0 * C_lip / ε₀ + 2) ^ (4 * p) * ((q.1 : ℝ) * q.2) ^ (8 * p) := by
          rw [mul_pow, ← pow_mul, show 2 * (4 * p) = 8 * p by ring]
  calc P.real {ω | ε₀ ≤ sSup (tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω '' paramBox K p)}
      ≤ P.real (⋃ θ' ∈ 𝒢, {ω | ε₀ / 2 ≤ tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω θ'}) :=
        measureReal_mono (h₂ := measure_ne_top P _) hsub_union
    _ ≤ ∑ θ' ∈ 𝒢, P.real {ω | ε₀ / 2 ≤ tsObjDiff (observedSignal θ₀ ε) q.1 q.2 ω θ'} :=
        measureReal_biUnion_finset_le 𝒢 _
    _ ≤ (𝒢.card : ℝ) * Real.exp (2 * M_g * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4) -
          ((3 * Real.log 2 / 2) * ε₀) * ((q.1 : ℝ) * q.2) ^ ((3 : ℝ) / 4)) :=
        (Finset.sum_le_sum fun θ' _ ↦
          prob_ts_smoothLADObj_sub_ladObjective_ge_le θ₀ θ' hnoise (by positivity) hMg hT hS ε₀
          ).trans_eq (by simp [Finset.sum_const])
    _ ≤ (4 * C_net0 * C_lip / ε₀ + 2) ^ (4 * p) * (((q.1 : ℝ) * q.2) ^ (8 * p) *
          Real.exp (2 * M_g * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4) -
            ((3 * Real.log 2 / 2) * ε₀) * ((q.1 : ℝ) * q.2) ^ ((3 : ℝ) / 4))) := by
        calc (𝒢.card : ℝ) * _ ≤ ((4 * C_net0 * C_lip / ε₀ + 2) ^ (4 * p) *
              ((q.1 : ℝ) * q.2) ^ (8 * p)) * _ :=
              mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)
          _ = _ := by ring


end Papers.arxiv_2301_03229

end
