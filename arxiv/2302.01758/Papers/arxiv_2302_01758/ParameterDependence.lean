module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. J. Gutierrez Guillen, E. Aldo Arroyo, P.
   Mardesic, D. Sugny, "Signatures of physical constraints in rotating rigid bodies",
   arXiv:2302.01758 (v1), https://arxiv.org/abs/2302.01758v1, DOI:
   https://doi.org/10.1088/1751-8121/acded5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01758.Basic
public import Papers.arxiv_2302_01758.EllipticIntegral
public import Papers.arxiv_2302_01758.MontgomeryPhase

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameter Dependence and Asymptotic Limit of the Tennis Racket Effect

This module formalizes Section 7 (`\label{sec.parameters}`, Eqs. (27)–(31)) of G. J. Gutierrez
Guillen, E. Aldo Arroyo, P. Mardesic, and D. Sugny, *Signatures of physical constraints in
rotating rigid bodies* (`arXiv:2302.01758v1`):

* Strict monotonicity of the perfect-TRE energy parameter $c_0(a, b)$ and separatrix flip defect
  $\varepsilon_0(a, b)$ with respect to $a > 0$ at fixed $b \in (0, 1)$ (Lemmas 5 and 6).
* Asymptotic behavior of the physicality constraint $2b + ab \le 1$ along $b = \chi / a$ as
  $a \to \infty$ (Remark 3).
* The incomplete elliptic integral of the first kind $F(\varphi \mid m)$ and its inverse, the
  Jacobi amplitude $\mathrm{am}(u \mid m)$ (Eqs. (29)–(30)), including the logarithmic closed form
  at $m = 1$.
* Rescaling of the half-TRE integral and its limit as $a \to \infty, b \to 0$ with $\chi = ab$ and
  $\beta = c/b$ fixed, yielding the explicit flip defect formula
  $\varepsilon = \frac{\pi}{2} - \mathrm{am}(\pi\sqrt{\chi(1+\beta)} \mid \frac{1}{1+\beta})$
  (Eqs. (27)–(31)).

## Main declarations

* `Papers.arxiv_2302_01758.perfectTreParam_strictAnti_a`: Lemma 5.
* `Papers.arxiv_2302_01758.separatrixTreDefect_strictAnti_a`: Lemma 6.
* `Papers.arxiv_2302_01758.physicalConstraint_asymptotic_iff`: Remark 3.
* `Papers.arxiv_2302_01758.jacobiEllipticF`, `Papers.arxiv_2302_01758.jacobiAmplitude`:
  incomplete elliptic integral $F(\varphi \mid m)$ and Jacobi amplitude $\mathrm{am}(u \mid m)$.
* `Papers.arxiv_2302_01758.halfTreIntegral_rescaled`,
  `Papers.arxiv_2302_01758.tendsto_halfTreIntegral_asymptotic`,
  `Papers.arxiv_2302_01758.asymptotic_treDefect_iff_jacobiAmplitude`: Eqs. (27)–(31).
* `Papers.arxiv_2302_01758.jacobiEllipticF_one_eq_log`,
  `Papers.arxiv_2302_01758.jacobiAmplitude_one_eq`: closed forms at $m = 1$.

## Source correspondence

* `file_01_02_23.tex` (`arXiv:2302.01758v1`), Section 7, lines 611–700, Lemmas 5–6, Remark 3,
  Eqs. (27)–(31).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01758

open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology

/-! ### Evolution of $c_0$ and $\varepsilon_0$ as functions of $a$ (Lemmas 5 and 6) -/

/-- **Lemma 5**: For fixed $b \in (0, 1)$, if $0 < a_1 < a_2$ and $c_1, c_2 > 0$ satisfy the
perfect-TRE condition $2 I_{a_i, b}(c_i, 0) = 2\pi$, then $c_2 < c_1$. -/
theorem perfectTreParam_strictAnti_a {a₁ a₂ b c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hb0 : 0 < b) (hb1 : b < 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : 2 * halfTreIntegral a₁ b c₁ 0 = 2 * π)
    (h₂ : 2 * halfTreIntegral a₂ b c₂ 0 = 2 * π) :
    c₂ < c₁ := by
  by_contra hle
  push Not at hle
  have ha₂ : 0 < a₂ := ha₁.trans ha
  have hlt_int : halfTreIntegral a₂ b c₂ 0 < halfTreIntegral a₁ b c₁ 0 := by
    rw [halfTreIntegral_def, halfTreIntegral_def, sub_zero]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      Real.pi_div_two_pos
      (continuous_trigIntegrand_of_pos ha₂ hb0 hc₂).continuousOn
      (continuous_trigIntegrand_of_pos ha₁ hb0 hc₁).continuousOn
      (fun ψ _ ↦ ?_)
      ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, ?_⟩
    · rw [trigIntegrand_def, trigIntegrand_def]
      have hcos0 : 0 ≤ cos ψ ^ 2 := sq_nonneg _
      have hcos1 : cos ψ ^ 2 ≤ 1 := cos_sq_le_one ψ
      have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith
      have hab1 : 0 < a₁ + b * cos ψ ^ 2 := by positivity
      have hcb1 : 0 < c₁ + b * cos ψ ^ 2 := by positivity
      have hden1 : 0 < √((a₁ + b * cos ψ ^ 2) * (c₁ + b * cos ψ ^ 2)) := by positivity
      refine div_le_div_of_nonneg_left hnum hden1 (Real.sqrt_le_sqrt ?_)
      nlinarith
    · rw [trigIntegrand_def, trigIntegrand_def]
      simp only [cos_zero, one_pow, mul_one]
      have hnum : 0 < 1 - b := by linarith
      have hden1 : 0 < √((a₁ + b) * (c₁ + b)) := by positivity
      refine div_lt_div_of_pos_left hnum hden1 (Real.sqrt_lt_sqrt (by positivity) ?_)
      nlinarith
  linarith

/-- Continuity of `trigIntegrand a b 0` on `[0, L]` when `0 ≤ L < π / 2`. -/
private lemma continuousOn_trigIntegrand_zero {a b L : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hL0 : 0 ≤ L) (hL1 : L < π / 2) :
    ContinuousOn (trigIntegrand a b 0) (Icc 0 L) := by
  have hfn : trigIntegrand a b 0 = fun ψ ↦
      (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (0 + b * cos ψ ^ 2)) :=
    funext fun ψ ↦ trigIntegrand_def a b 0 ψ
  rw [hfn]
  refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun ψ hψ ↦ ?_
  have hcos : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hψ.1],
    lt_of_le_of_lt hψ.2 hL1⟩
  have hden : 0 < (a + b * cos ψ ^ 2) * (0 + b * cos ψ ^ 2) := by positivity
  exact (Real.sqrt_pos.2 hden).ne'

/-- **Lemma 6**: For fixed $b \in (0, 1)$, if $0 < a_1 < a_2$ and
$\varepsilon_1, \varepsilon_2 \in (0, \pi/2)$ satisfy the separatrix-TRE condition
$2 I_{a_i, b}(0, \varepsilon_i) = 2\pi$, then $\varepsilon_2 < \varepsilon_1$. -/
theorem separatrixTreDefect_strictAnti_a {a₁ a₂ b ε₁ ε₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hb0 : 0 < b) (hb1 : b < 1)
    (hε₁ : ε₁ ∈ Ioo 0 (π / 2)) (hε₂ : ε₂ ∈ Ioo 0 (π / 2))
    (h₁ : 2 * halfTreIntegral a₁ b 0 ε₁ = 2 * π)
    (h₂ : 2 * halfTreIntegral a₂ b 0 ε₂ = 2 * π) :
    ε₂ < ε₁ := by
  by_contra hle
  push Not at hle
  have ha₂ : 0 < a₂ := ha₁.trans ha
  set L₁ := π / 2 - ε₁
  set L₂ := π / 2 - ε₂
  have hL₂0 : 0 < L₂ := sub_pos.2 hε₂.2
  have hL₂1 : L₂ ≤ L₁ := sub_le_sub_left hle (π / 2)
  have hL₁half : L₁ < π / 2 := sub_lt_self _ hε₁.1
  have hL₂half : L₂ < π / 2 := lt_of_le_of_lt hL₂1 hL₁half
  have hcont1 : ContinuousOn (trigIntegrand a₁ b 0) (Icc 0 L₁) :=
    continuousOn_trigIntegrand_zero ha₁ hb0 (hL₂0.le.trans hL₂1) hL₁half
  have hcont2 : ContinuousOn (trigIntegrand a₂ b 0) (Icc 0 L₂) :=
    continuousOn_trigIntegrand_zero ha₂ hb0 hL₂0.le hL₂half
  have hlt_sub : ∫ ψ in (0 : ℝ)..L₂, trigIntegrand a₂ b 0 ψ <
      ∫ ψ in (0 : ℝ)..L₂, trigIntegrand a₁ b 0 ψ := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hL₂0 hcont2 (hcont1.mono (Icc_subset_Icc_right hL₂1)) (fun ψ hψ ↦ ?_)
      ⟨0, ⟨le_rfl, hL₂0.le⟩, ?_⟩
    · rw [trigIntegrand_def, trigIntegrand_def]
      have hcos : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hψ.1],
        lt_of_le_of_lt hψ.2 hL₂half⟩
      have hcos0 : 0 ≤ cos ψ ^ 2 := sq_nonneg _
      have hcos1 : cos ψ ^ 2 ≤ 1 := cos_sq_le_one ψ
      have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith
      have hcb1 : 0 < 0 + b * cos ψ ^ 2 := by positivity
      have hden1 : 0 < √((a₁ + b * cos ψ ^ 2) * (0 + b * cos ψ ^ 2)) := by positivity
      refine div_le_div_of_nonneg_left hnum hden1 (Real.sqrt_le_sqrt ?_)
      nlinarith
    · rw [trigIntegrand_def, trigIntegrand_def]
      simp only [cos_zero, one_pow, mul_one]
      have hnum : 0 < 1 - b := by linarith
      have hden1 : 0 < √((a₁ + b) * (0 + b)) := by positivity
      refine div_lt_div_of_pos_left hnum hden1 (Real.sqrt_lt_sqrt (by positivity) ?_)
      nlinarith
  have hnonneg_tail : 0 ≤ ∫ ψ in L₂..L₁, trigIntegrand a₁ b 0 ψ := by
    refine intervalIntegral.integral_nonneg hL₂1 fun ψ hψ ↦ ?_
    rw [trigIntegrand_def]
    have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
    positivity
  have hint1_all : IntervalIntegrable (trigIntegrand a₁ b 0) volume 0 L₁ :=
    hcont1.intervalIntegrable_of_Icc (hL₂0.le.trans hL₂1)
  have hsplit : halfTreIntegral a₁ b 0 ε₁ =
      (∫ ψ in (0 : ℝ)..L₂, trigIntegrand a₁ b 0 ψ) +
        ∫ ψ in L₂..L₁, trigIntegrand a₁ b 0 ψ := by
    rw [halfTreIntegral_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint1_all.mono_set (by
        rw [uIcc_of_le hL₂0.le, uIcc_of_le (hL₂0.le.trans hL₂1)]
        exact Icc_subset_Icc_right hL₂1))
      (hint1_all.mono_set (by
        rw [uIcc_of_le hL₂1, uIcc_of_le (hL₂0.le.trans hL₂1)]
        exact Icc_subset_Icc_left hL₂0.le))).symm
  have hhalf2 : halfTreIntegral a₂ b 0 ε₂ = ∫ ψ in (0 : ℝ)..L₂, trigIntegrand a₂ b 0 ψ := by
    rw [halfTreIntegral_def]
  linarith

/-! ### Physicality constraint in the hyperbolic scaling $b = \chi / a$ (Remark 3) -/

/-- **Remark 3**: Along the hyperbolic scaling $b = \chi / a$ with $\chi > 0$, the physicality
quantity $2b + ab$ equals $2\chi / a + \chi$, converges to $\chi$ as $a \to \infty$, satisfies
$2b + ab \le 1$ for all $a \ge 2\chi / (1 - \chi)$ when $\chi < 1$, and satisfies $2b + ab > 1$
for all $a > 0$ when $\chi \ge 1$. -/
theorem physicalConstraint_asymptotic_iff {χ : ℝ} (hχ : 0 < χ) :
    (∀ {a : ℝ}, 0 < a → 2 * (χ / a) + a * (χ / a) = 2 * χ / a + χ) ∧
      Tendsto (fun a : ℝ ↦ 2 * (χ / a) + a * (χ / a)) atTop (𝓝 χ) ∧
      (χ < 1 → ∀ {a : ℝ}, 2 * χ / (1 - χ) ≤ a → 2 * (χ / a) + a * (χ / a) ≤ 1) ∧
      (1 ≤ χ → ∀ {a : ℝ}, 0 < a → 1 < 2 * (χ / a) + a * (χ / a)) := by
  have heq : ∀ {a : ℝ}, 0 < a → 2 * (χ / a) + a * (χ / a) = 2 * χ / a + χ := by
    intro a ha
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
  refine ⟨heq, ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun a : ℝ ↦ (2 * χ) * a⁻¹ + χ) atTop (𝓝 ((2 * χ) * 0 + χ)) :=
      (tendsto_inv_atTop_zero.const_mul (2 * χ)).add_const χ
    rw [mul_zero, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [heq ha]
    ring
  · intro hχ1 a ha
    have h1χ : 0 < 1 - χ := sub_pos.2 hχ1
    have hpos_bnd : 0 < 2 * χ / (1 - χ) := div_pos (by positivity) h1χ
    have ha0 : 0 < a := lt_of_lt_of_le hpos_bnd ha
    rw [heq ha0]
    rw [div_le_iff₀ h1χ] at ha
    have hdiv : 2 * χ / a ≤ 1 - χ := by
      rw [div_le_iff₀ ha0]
      linarith
    linarith
  · intro hχ1 a ha
    rw [heq ha]
    have hpos : 0 < 2 * χ / a := by positivity
    linarith

/-! ### Incomplete elliptic integral $F(\varphi \mid m)$ and Jacobi amplitude $\mathrm{am}$ -/

/-- The incomplete elliptic integral of the first kind (Eq. (29)):
$$F(\varphi \mid m) = \int_0^\varphi \frac{d\theta}{\sqrt{1 - m\sin^2\theta}}.$$ -/
noncomputable def jacobiEllipticF (φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, 1 / √(1 - m * sin θ ^ 2)

/-- Definitional expansion of `jacobiEllipticF`. -/
theorem jacobiEllipticF_def (φ m : ℝ) :
    jacobiEllipticF φ m = ∫ θ in (0 : ℝ)..φ, 1 / √(1 - m * sin θ ^ 2) :=
  rfl

/-- Evaluation `jacobiEllipticF 0 m = 0`. -/
@[simp]
theorem jacobiEllipticF_zero (m : ℝ) : jacobiEllipticF 0 m = 0 := by
  rw [jacobiEllipticF_def, intervalIntegral.integral_same]

/-- **Equation (29) second equality**: Change of variables $t = \sin \theta$ expressing
$F(\varphi \mid m) = \int_0^{\sin\varphi} \frac{dt}{\sqrt{(1 - t^2)(1 - m t^2)}}$ for
$\varphi \in [0, \pi/2]$ and $m < 1$. -/
theorem jacobiEllipticF_eq_alg_integral {φ m : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ π / 2) (hm : m < 1) :
    jacobiEllipticF φ m =
      ∫ t in (0 : ℝ)..(sin φ), 1 / √((1 - t ^ 2) * (1 - m * t ^ 2)) := by
  rw [jacobiEllipticF_def]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := φ) (f := sin) (f' := cos)
    (g := fun t ↦ 1 / √((1 - t ^ 2) * (1 - m * t ^ 2)))
    (by fun_prop)
    (fun θ _ ↦ hasDerivAt_sin θ)
    (fun θ hθ ↦ by
      rw [min_eq_left hφ0, max_eq_right hφ0] at hθ
      exact (cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1],
        lt_of_lt_of_le hθ.2 hφ1⟩).le)
  rw [sin_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr_uIoo fun θ hθ ↦ ?_
  rw [Set.uIoo_of_le hφ0] at hθ
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1],
    lt_of_lt_of_le hθ.2 hφ1⟩
  have h1s : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  have hm_pos : 0 < 1 - m * sin θ ^ 2 := by
    nlinarith [sin_sq_le_one θ, mul_nonneg (sub_nonneg.2 hm.le) (sq_nonneg (sin θ))]
  dsimp only [Function.comp_apply]
  rw [h1s, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos.le]
  have hcos0 : cos θ ≠ 0 := hcos.ne'
  have hsq0 : √(1 - m * sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hm_pos).ne'
  field_simp

/-- Continuity of the integrand of `jacobiEllipticF` on `ℝ` when `m < 1`. -/
private lemma continuous_jacobiEllipticF_integrand {m : ℝ} (hm : m < 1) :
    Continuous (fun θ : ℝ ↦ 1 / √(1 - m * sin θ ^ 2)) := by
  refine Continuous.div continuous_const (Continuous.sqrt (by fun_prop)) fun θ ↦ ?_
  have hm_pos : 0 < 1 - m * sin θ ^ 2 := by
    nlinarith [sin_sq_le_one θ, mul_nonneg (sub_nonneg.2 hm.le) (sq_nonneg (sin θ))]
  exact (Real.sqrt_pos.2 hm_pos).ne'

/-- Continuity of the integrand of `jacobiEllipticF` on `[0, φ]` when `m ≤ 1` and
`0 ≤ φ < π / 2`. -/
private lemma continuousOn_jacobiEllipticF_integrand {m φ : ℝ} (hm : m ≤ 1)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < π / 2) :
    ContinuousOn (fun θ : ℝ ↦ 1 / √(1 - m * sin θ ^ 2)) (Icc 0 φ) := by
  refine ContinuousOn.div continuousOn_const (ContinuousOn.sqrt (by fun_prop)) fun θ hθ ↦ ?_
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1],
    lt_of_le_of_lt hθ.2 hφ1⟩
  have hsin_lt : sin θ ^ 2 < 1 := by
    rw [sin_sq]
    nlinarith [sq_pos_of_pos hcos]
  have hm_pos : 0 < 1 - m * sin θ ^ 2 := by
    nlinarith [sq_nonneg (sin θ), mul_nonneg (sub_nonneg.2 hm) (sq_nonneg (sin θ))]
  exact (Real.sqrt_pos.2 hm_pos).ne'

/-- Continuity of `φ ↦ jacobiEllipticF φ m` on `ℝ` when `m < 1`. -/
theorem continuous_jacobiEllipticF {m : ℝ} (hm : m < 1) :
    Continuous (fun φ : ℝ ↦ jacobiEllipticF φ m) := by
  have hfn : (fun φ : ℝ ↦ jacobiEllipticF φ m) =
      fun φ ↦ ∫ θ in (0 : ℝ)..φ, 1 / √(1 - m * sin θ ^ 2) :=
    funext fun φ ↦ jacobiEllipticF_def φ m
  rw [hfn]
  exact intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_jacobiEllipticF_integrand hm).intervalIntegrable a b) 0

/-- Continuity of `φ ↦ jacobiEllipticF φ m` on `Ico 0 (π / 2)` for all `m ≤ 1`. -/
theorem continuousOn_jacobiEllipticF {m : ℝ} (hm : m ≤ 1) :
    ContinuousOn (fun φ : ℝ ↦ jacobiEllipticF φ m) (Ico 0 (π / 2)) := by
  intro φ₀ hφ₀
  obtain ⟨φ₁, hφ₁_gt, hφ₁_lt⟩ := exists_between hφ₀.2
  have hcont : ContinuousOn (fun θ : ℝ ↦ 1 / √(1 - m * sin θ ^ 2)) (Icc 0 φ₁) :=
    continuousOn_jacobiEllipticF_integrand hm (hφ₀.1.trans hφ₁_gt.le) hφ₁_lt
  have hprim : ContinuousOn (fun φ ↦ ∫ θ in (0 : ℝ)..φ, 1 / √(1 - m * sin θ ^ 2)) (Icc 0 φ₁) :=
    (intervalIntegral.continuousOn_primitive_Icc (hcont.integrableOn_Icc (μ := volume))).congr
      fun x hx ↦ by
        dsimp only
        rw [intervalIntegral.integral_of_le hx.1, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hfn : (fun φ : ℝ ↦ jacobiEllipticF φ m) =
      fun φ ↦ ∫ θ in (0 : ℝ)..φ, 1 / √(1 - m * sin θ ^ 2) :=
    funext fun φ ↦ jacobiEllipticF_def φ m
  rw [hfn]
  have hsub : Ico (0 : ℝ) (π / 2) ∩ Iio φ₁ ⊆ Icc 0 φ₁ :=
    fun x hx ↦ ⟨hx.1.1, hx.2.le⟩
  have h1 : ContinuousWithinAt (fun φ ↦ ∫ θ in (0 : ℝ)..φ, 1 / √(1 - m * sin θ ^ 2))
      (Ico (0 : ℝ) (π / 2) ∩ Iio φ₁) φ₀ :=
    (hprim φ₀ ⟨hφ₀.1, hφ₁_gt.le⟩).mono hsub
  rw [ContinuousWithinAt, Set.inter_comm,
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hφ₁_gt))] at h1
  exact h1

/-- Strict monotonicity of `φ ↦ jacobiEllipticF φ m` on `Icc 0 (π / 2)` for `m < 1`. -/
theorem strictMonoOn_jacobiEllipticF_of_lt_one {m : ℝ} (hm : m < 1) :
    StrictMonoOn (fun φ ↦ jacobiEllipticF φ m) (Icc 0 (π / 2)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  dsimp only
  rw [jacobiEllipticF_def, jacobiEllipticF_def]
  have hint : IntervalIntegrable (fun θ ↦ 1 / √(1 - m * sin θ ^ 2)) volume 0 φ₂ :=
    (continuous_jacobiEllipticF_integrand hm).intervalIntegrable 0 φ₂
  have hsplit : ∫ θ in (0 : ℝ)..φ₂, 1 / √(1 - m * sin θ ^ 2) =
      (∫ θ in (0 : ℝ)..φ₁, 1 / √(1 - m * sin θ ^ 2)) +
        ∫ θ in φ₁..φ₂, 1 / √(1 - m * sin θ ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [uIcc_of_le hφ₁.1, uIcc_of_le hφ₂.1]
        exact Icc_subset_Icc_right hlt.le))
      (hint.mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le hφ₂.1]
        exact Icc_subset_Icc_left hφ₁.1))).symm
  have hpos : 0 < ∫ θ in φ₁..φ₂, 1 / √(1 - m * sin θ ^ 2) := by
    refine intervalIntegral.integral_pos hlt
      (continuous_jacobiEllipticF_integrand hm).continuousOn
      (fun θ _ ↦ by positivity)
      ⟨φ₁, ⟨le_rfl, hlt.le⟩, ?_⟩
    have hm_pos : 0 < 1 - m * sin φ₁ ^ 2 := by
      nlinarith [sin_sq_le_one φ₁, mul_nonneg (sub_nonneg.2 hm.le) (sq_nonneg (sin φ₁))]
    positivity
  linarith

/-- Strict monotonicity of `φ ↦ jacobiEllipticF φ m` on `Ico 0 (π / 2)` for all `m ≤ 1`
(including the logarithmic boundary case `m = 1`). -/
theorem strictMonoOn_jacobiEllipticF {m : ℝ} (hm : m ≤ 1) :
    StrictMonoOn (fun φ ↦ jacobiEllipticF φ m) (Ico 0 (π / 2)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  dsimp only
  rw [jacobiEllipticF_def, jacobiEllipticF_def]
  have hcont := continuousOn_jacobiEllipticF_integrand hm hφ₂.1 hφ₂.2
  have hint : IntervalIntegrable (fun θ : ℝ ↦ 1 / √(1 - m * sin θ ^ 2)) volume 0 φ₂ :=
    hcont.intervalIntegrable_of_Icc hφ₂.1
  have hsplit : ∫ θ in (0 : ℝ)..φ₂, 1 / √(1 - m * sin θ ^ 2) =
      (∫ θ in (0 : ℝ)..φ₁, 1 / √(1 - m * sin θ ^ 2)) +
        ∫ θ in φ₁..φ₂, 1 / √(1 - m * sin θ ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [uIcc_of_le hφ₁.1, uIcc_of_le hφ₂.1]
        exact Icc_subset_Icc_right hlt.le))
      (hint.mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le hφ₂.1]
        exact Icc_subset_Icc_left hφ₁.1))).symm
  have hpos : 0 < ∫ θ in φ₁..φ₂, 1 / √(1 - m * sin θ ^ 2) := by
    refine intervalIntegral.integral_pos hlt
      (hcont.mono (Icc_subset_Icc_left hφ₁.1))
      (fun θ _ ↦ by positivity)
      ⟨φ₁, ⟨le_rfl, hlt.le⟩, ?_⟩
    have hcos : 0 < cos φ₁ := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ₁.1], hφ₁.2⟩
    have hsin_lt : sin φ₁ ^ 2 < 1 := by
      rw [sin_sq]
      nlinarith [sq_pos_of_pos hcos]
    have hm_pos : 0 < 1 - m * sin φ₁ ^ 2 := by
      nlinarith [sq_nonneg (sin φ₁), mul_nonneg (sub_nonneg.2 hm) (sq_nonneg (sin φ₁))]
    positivity
  linarith

/-- The Jacobi amplitude $\mathrm{am}(u \mid m)$ (Eq. (30)), defined on $[0, \infty)$ as the
inverse of $\varphi \mapsto F(\varphi \mid m)$ on the real elliptic domain
$\{\varphi \in [0, \pi/2) \mid \forall \theta \in [0, \varphi], 1 - m\sin^2\theta > 0\}$. -/
noncomputable def jacobiAmplitude (u m : ℝ) : ℝ :=
  sSup {φ ∈ Ico (0 : ℝ) (π / 2) |
    (∀ θ ∈ Icc (0 : ℝ) φ, 0 < 1 - m * sin θ ^ 2) ∧ jacobiEllipticF φ m ≤ u}

/-- Definitional expansion of `jacobiAmplitude`. -/
theorem jacobiAmplitude_def (u m : ℝ) :
    jacobiAmplitude u m = sSup {φ ∈ Ico (0 : ℝ) (π / 2) |
      (∀ θ ∈ Icc (0 : ℝ) φ, 0 < 1 - m * sin θ ^ 2) ∧ jacobiEllipticF φ m ≤ u} :=
  rfl

/-- Left inverse identity $\mathrm{am}(F(\varphi \mid m) \mid m) = \varphi$ for $m \le 1$ and
$\varphi \in [0, \pi/2)$. -/
theorem jacobiAmplitude_jacobiEllipticF {m φ : ℝ} (hm : m ≤ 1) (hφ : φ ∈ Ico 0 (π / 2)) :
    jacobiAmplitude (jacobiEllipticF φ m) m = φ := by
  rw [jacobiAmplitude_def]
  set S := {ψ ∈ Ico (0 : ℝ) (π / 2) |
    (∀ θ ∈ Icc (0 : ℝ) ψ, 0 < 1 - m * sin θ ^ 2) ∧ jacobiEllipticF ψ m ≤ jacobiEllipticF φ m}
  have hpos_φ : ∀ θ ∈ Icc (0 : ℝ) φ, 0 < 1 - m * sin θ ^ 2 := by
    intro θ hθ
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.trans_lt hφ.2⟩
    have hsin_lt : sin θ ^ 2 < 1 := by
      rw [sin_sq]
      nlinarith [sq_pos_of_pos hcos]
    nlinarith [sq_nonneg (sin θ), mul_nonneg (sub_nonneg.2 hm) (sq_nonneg (sin θ))]
  have hmem : φ ∈ S := ⟨hφ, hpos_φ, le_rfl⟩
  have hne : S.Nonempty := ⟨φ, hmem⟩
  have hub : ∀ ψ ∈ S, ψ ≤ φ := by
    intro ψ hψ
    by_contra hlt
    push Not at hlt
    have hgt := strictMonoOn_jacobiEllipticF hm hφ hψ.1 hlt
    exact not_lt_of_ge hψ.2.2 hgt
  have hbdd : BddAbove S := ⟨φ, hub⟩
  exact le_antisymm (csSup_le hne hub) (le_csSup hbdd hmem)

/-- Right inverse identity $F(\mathrm{am}(u \mid m) \mid m) = u$ for $m \le 1$ and
$0 \le u < \lim_{\varphi \to (\pi/2)^-} F(\varphi \mid m)$. -/
theorem jacobiEllipticF_jacobiAmplitude {m u : ℝ} (hm : m ≤ 1) (hu0 : 0 ≤ u)
    (hu_lt : ∃ φ₀ ∈ Ico (0 : ℝ) (π / 2), u < jacobiEllipticF φ₀ m) :
    jacobiAmplitude u m ∈ Ico 0 (π / 2) ∧ jacobiEllipticF (jacobiAmplitude u m) m = u := by
  obtain ⟨φ₀, hφ₀, hlt⟩ := hu_lt
  have hcont : ContinuousOn (fun φ ↦ jacobiEllipticF φ m) (Icc 0 φ₀) :=
    (continuousOn_jacobiEllipticF hm).mono (Icc_subset_Ico_right hφ₀.2)
  have hu_mem : u ∈ Icc (jacobiEllipticF 0 m) (jacobiEllipticF φ₀ m) := by
    rw [jacobiEllipticF_zero]
    exact ⟨hu0, hlt.le⟩
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := intermediate_value_Icc hφ₀.1 hcont hu_mem
  have hφ_ico : φ ∈ Ico 0 (π / 2) := ⟨hφ_mem.1, lt_of_le_of_lt hφ_mem.2 hφ₀.2⟩
  have ham : jacobiAmplitude u m = φ := by
    rw [← hφ_eq]
    exact jacobiAmplitude_jacobiEllipticF hm hφ_ico
  rw [ham]
  exact ⟨hφ_ico, hφ_eq⟩

/-- Right inverse identity specialized to $m < 1$, where
$\lim_{\varphi \to (\pi/2)^-} F(\varphi \mid m) = F(\pi/2 \mid m)$. -/
theorem jacobiEllipticF_jacobiAmplitude_of_lt_one {m u : ℝ} (hm : m < 1) (hu0 : 0 ≤ u)
    (hu_lt : u < jacobiEllipticF (π / 2) m) :
    jacobiAmplitude u m ∈ Ico 0 (π / 2) ∧ jacobiEllipticF (jacobiAmplitude u m) m = u := by
  have hlim : Tendsto (fun φ ↦ jacobiEllipticF φ m) (𝓝[<] (π / 2))
      (𝓝 (jacobiEllipticF (π / 2) m)) :=
    ((continuous_jacobiEllipticF hm).tendsto (π / 2)).mono_left
      (nhdsWithin_le_nhds (s := Iio (π / 2)))
  have hev := (hlim.eventually (eventually_gt_nhds hu_lt)).and
    (Ioo_mem_nhdsLT Real.pi_div_two_pos)
  obtain ⟨φ₀, hgt, hφ₀⟩ := hev.exists
  exact jacobiEllipticF_jacobiAmplitude hm.le hu0 ⟨φ₀, ⟨hφ₀.1.le, hφ₀.2⟩, hgt⟩

/-! ### Asymptotic regime $a \to \infty, b \to 0$ with $\chi = ab, \beta = c/b$ (Eqs. (27)–(31)) -/

/-- **Equations (27)–(28)**: Rescaling $I_{a,b}(c, \varepsilon)$ by factoring out $1/\sqrt{ab}$. -/
theorem halfTreIntegral_rescaled {a b c ε : ℝ} (ha : 0 < a) (hb : 0 < b) :
    halfTreIntegral a b c ε =
      (1 / √(a * b)) *
        ∫ ψ in (0 : ℝ)..(π / 2 - ε),
          (1 - b * cos ψ ^ 2) / √((1 + (b / a) * cos ψ ^ 2) * (c / b + cos ψ ^ 2)) := by
  rw [halfTreIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
  rw [trigIntegrand_def]
  have hab : 0 < a * b := mul_pos ha hb
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hprod : (a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2) =
      (a * b) * ((1 + (b / a) * cos ψ ^ 2) * (c / b + cos ψ ^ 2)) := by
    field_simp
  rw [hprod, Real.sqrt_mul hab.le]
  have hsq_ab : √(a * b) ≠ 0 := (Real.sqrt_pos.2 hab).ne'
  field_simp

/-- Algebraic identity rewriting $\beta + \cos^2\psi = (1 + \beta)(1 - \frac{1}{1+\beta}\sin^2\psi)$
for $\beta > -1$. -/
private lemma add_cos_sq_eq_mul_one_sub {β ψ : ℝ} (hβ : -1 < β) :
    β + cos ψ ^ 2 = (1 + β) * (1 - (1 / (1 + β)) * sin ψ ^ 2) := by
  have h1β : 1 + β ≠ 0 := by linarith
  have hsin : cos ψ ^ 2 = 1 - sin ψ ^ 2 := by linarith [sin_sq_add_cos_sq ψ]
  rw [hsin]
  field_simp
  ring

/-- **Equations (28)–(30)**: As $a \to \infty$ with $b = \chi / a$ and $c = \beta (\chi / a)$
($\chi > 0$, $\beta > -1$, $\beta + \sin^2\varepsilon > 0$), the half-TRE integral converges to
$\frac{1}{\sqrt{\chi(1+\beta)}} F(\pi/2 - \varepsilon \mid \frac{1}{1+\beta})$. -/
theorem tendsto_halfTreIntegral_asymptotic {χ β ε : ℝ} (hχ : 0 < χ) (hβ : -1 < β)
    (hε : ε ∈ Ico 0 (π / 2)) (hβε : 0 < β + sin ε ^ 2) :
    Tendsto (fun a ↦ halfTreIntegral a (χ / a) (β * (χ / a)) ε) atTop
      (𝓝 ((1 / √(χ * (1 + β))) * jacobiEllipticF (π / 2 - ε) (1 / (1 + β)))) := by
  set L := π / 2 - ε
  have hL0 : 0 < L := sub_pos.2 hε.2
  have hLhalf : L ≤ π / 2 := sub_le_self _ hε.1
  have h1β : 0 < 1 + β := by linarith
  have hlim_eq : (1 / √(χ * (1 + β))) * jacobiEllipticF L (1 / (1 + β)) =
      (1 / √χ) * ∫ ψ in (0 : ℝ)..L, 1 / √(β + cos ψ ^ 2) := by
    rw [jacobiEllipticF_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [add_cos_sq_eq_mul_one_sub hβ, Real.sqrt_mul h1β.le, Real.sqrt_mul hχ.le]
    have hsqχ : √χ ≠ 0 := (Real.sqrt_pos.2 hχ).ne'
    have hsqβ : √(1 + β) ≠ 0 := (Real.sqrt_pos.2 h1β).ne'
    field_simp
  rw [hlim_eq]
  have hev_eq : (fun a ↦ halfTreIntegral a (χ / a) (β * (χ / a)) ε) =ᶠ[atTop]
      (fun a ↦ (1 / √χ) * ∫ ψ in (0 : ℝ)..L,
        (1 - (χ / a) * cos ψ ^ 2) / √((1 + (χ / a ^ 2) * cos ψ ^ 2) * (β + cos ψ ^ 2))) := by
    filter_upwards [eventually_gt_atTop χ] with a ha_gt
    have ha : 0 < a := hχ.trans ha_gt
    have hb : 0 < χ / a := div_pos hχ ha
    rw [halfTreIntegral_rescaled ha hb]
    have ha0 : a ≠ 0 := ha.ne'
    have hχ0 : χ ≠ 0 := hχ.ne'
    have hab : a * (χ / a) = χ := by field_simp
    have hba : (χ / a) / a = χ / a ^ 2 := by field_simp
    have hcb : (β * (χ / a)) / (χ / a) = β := by field_simp
    rw [hab, hba, hcb]
  rw [tendsto_congr' hev_eq]
  refine Tendsto.const_mul (1 / √χ) ?_
  have hcos_ge : ∀ ψ ∈ Icc (0 : ℝ) L, β + sin ε ^ 2 ≤ β + cos ψ ^ 2 := by
    intro ψ hψ
    have hcos_le : cos L ≤ cos ψ := Real.cos_le_cos_of_nonneg_of_le_pi hψ.1
      (hLhalf.trans (by linarith [Real.pi_pos])) hψ.2
    have hcosL : cos L = sin ε := cos_pi_div_two_sub ε
    have hcosL_nonneg : 0 ≤ cos L := by
      rw [hcosL]
      exact sin_nonneg_of_nonneg_of_le_pi hε.1 (hε.2.le.trans (by linarith [Real.pi_pos]))
    have hsq : sin ε ^ 2 ≤ cos ψ ^ 2 := by
      rw [← hcosL]
      nlinarith
    linarith
  have hdom : IntervalIntegrable (fun _ : ℝ ↦ 1 / √(β + sin ε ^ 2)) volume 0 L :=
    intervalIntegrable_const
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ 1 / √(β + sin ε ^ 2)) ?_ ?_ hdom ?_
  · filter_upwards [eventually_gt_atTop χ] with a ha_gt
    have ha : 0 < a := hχ.trans ha_gt
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun ψ hψ ↦ ?_
    rw [uIoc_of_le hL0.le] at hψ
    have hcb : 0 < β + cos ψ ^ 2 := lt_of_lt_of_le hβε (hcos_ge ψ ⟨hψ.1.le, hψ.2⟩)
    have hab : 0 < 1 + (χ / a ^ 2) * cos ψ ^ 2 := by positivity
    exact (Real.sqrt_pos.2 (mul_pos hab hcb)).ne'
  · filter_upwards [eventually_gt_atTop χ] with a ha_gt
    have ha : 0 < a := hχ.trans ha_gt
    refine Filter.Eventually.of_forall fun ψ hψ ↦ ?_
    rw [uIoc_of_le hL0.le] at hψ
    have hψ_icc : ψ ∈ Icc (0 : ℝ) L := ⟨hψ.1.le, hψ.2⟩
    have hcb : 0 < β + cos ψ ^ 2 := lt_of_lt_of_le hβε (hcos_ge ψ hψ_icc)
    have hab : 1 ≤ 1 + (χ / a ^ 2) * cos ψ ^ 2 := by
      have : 0 ≤ (χ / a ^ 2) * cos ψ ^ 2 := by positivity
      linarith
    have hnum_nonneg : 0 ≤ 1 - (χ / a) * cos ψ ^ 2 := by
      have hba1 : χ / a < 1 := (div_lt_one ha).2 ha_gt
      nlinarith [sq_nonneg (cos ψ), cos_sq_le_one ψ]
    have hnum_le : 1 - (χ / a) * cos ψ ^ 2 ≤ 1 := by
      have : 0 ≤ (χ / a) * cos ψ ^ 2 := by positivity
      linarith
    have hden_pos : 0 < √((1 + (χ / a ^ 2) * cos ψ ^ 2) * (β + cos ψ ^ 2)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
    refine div_le_div₀ zero_le_one hnum_le (Real.sqrt_pos.2 hβε) (Real.sqrt_le_sqrt ?_)
    nlinarith [hcos_ge ψ hψ_icc]
  · refine Filter.Eventually.of_forall fun ψ hψ ↦ ?_
    rw [uIoc_of_le hL0.le] at hψ
    have hψ_icc : ψ ∈ Icc (0 : ℝ) L := ⟨hψ.1.le, hψ.2⟩
    have hcb : 0 < β + cos ψ ^ 2 := lt_of_lt_of_le hβε (hcos_ge ψ hψ_icc)
    have hinv2 : Tendsto (fun a : ℝ ↦ (a ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
    have hnum_lim : Tendsto (fun a : ℝ ↦ 1 - (χ / a) * cos ψ ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun a : ℝ ↦ 1 - (χ * cos ψ ^ 2) * a⁻¹) atTop
          (𝓝 (1 - (χ * cos ψ ^ 2) * 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul (χ * cos ψ ^ 2))
      rw [mul_zero, sub_zero] at h1
      refine h1.congr fun a ↦ ?_
      ring
    have hden_lim : Tendsto
        (fun a : ℝ ↦ √((1 + (χ / a ^ 2) * cos ψ ^ 2) * (β + cos ψ ^ 2)))
        atTop (𝓝 (√(β + cos ψ ^ 2))) := by
      have hrad : Tendsto
          (fun a : ℝ ↦ (1 + (χ * cos ψ ^ 2) * (a ^ 2)⁻¹) * (β + cos ψ ^ 2))
          atTop (𝓝 ((1 + (χ * cos ψ ^ 2) * 0) * (β + cos ψ ^ 2))) :=
        (tendsto_const_nhds.add (hinv2.const_mul (χ * cos ψ ^ 2))).mul_const _
      rw [mul_zero, add_zero, one_mul] at hrad
      refine (Real.continuous_sqrt.tendsto _).comp (hrad.congr fun a ↦ ?_)
      ring
    exact hnum_lim.div hden_lim (Real.sqrt_pos.2 hcb).ne'

/-- **Equation (31)**: For $\chi > 0$, $\beta > -1$, and
$\varepsilon \in (0, \pi/2]$ with $\beta + \sin^2\varepsilon > 0$, the asymptotic TRE condition
$\frac{1}{\sqrt{\chi(1+\beta)}} F(\pi/2 - \varepsilon \mid \frac{1}{1+\beta}) = \pi$ is
equivalent to
$\varepsilon = \frac{\pi}{2} - \mathrm{am}(\pi\sqrt{\chi(1+\beta)} \mid \frac{1}{1+\beta})$. -/
theorem asymptotic_treDefect_iff_jacobiAmplitude {χ β ε : ℝ} (hχ : 0 < χ) (hβ : -1 < β)
    (hε : ε ∈ Ioc 0 (π / 2)) (hβε : 0 < β + sin ε ^ 2) :
    (1 / √(χ * (1 + β))) * jacobiEllipticF (π / 2 - ε) (1 / (1 + β)) = π ↔
      ε = π / 2 - jacobiAmplitude (π * √(χ * (1 + β))) (1 / (1 + β)) := by
  have h1β : 0 < 1 + β := by linarith
  have hsq : 0 < √(χ * (1 + β)) := Real.sqrt_pos.2 (mul_pos hχ h1β)
  set m := 1 / (1 + β)
  set u := π * √(χ * (1 + β))
  set φ₀ := π / 2 - ε
  have hφ₀_ico : φ₀ ∈ Ico 0 (π / 2) := ⟨sub_nonneg.2 hε.2, sub_lt_self _ hε.1⟩
  have hpos_on : ∀ θ ∈ Icc (0 : ℝ) φ₀, 0 < 1 - m * sin θ ^ 2 := by
    intro θ hθ
    have hcos_le : cos φ₀ ≤ cos θ := Real.cos_le_cos_of_nonneg_of_le_pi hθ.1
      (hφ₀_ico.2.le.trans (by linarith [Real.pi_pos])) hθ.2
    have hcosφ : cos φ₀ = sin ε := cos_pi_div_two_sub ε
    have hcosφ_nonneg : 0 ≤ cos φ₀ := by
      rw [hcosφ]
      exact sin_nonneg_of_nonneg_of_le_pi hε.1.le (hε.2.trans (by linarith [Real.pi_pos]))
    have hsin_sq : sin θ ^ 2 ≤ 1 - sin ε ^ 2 := by
      have h1 : sin ε ^ 2 ≤ cos θ ^ 2 := by
        rw [← hcosφ]
        nlinarith
      linarith [sin_sq_add_cos_sq θ]
    have h1β0 : 1 + β ≠ 0 := h1β.ne'
    have hrewrite : 1 - m * sin θ ^ 2 = ((1 + β) - sin θ ^ 2) / (1 + β) := by
      unfold m
      field_simp
    rw [hrewrite]
    exact div_pos (by linarith) h1β
  constructor
  · intro heq
    have hF_eq : jacobiEllipticF φ₀ m = u := by
      have hsq0 : √(χ * (1 + β)) ≠ 0 := hsq.ne'
      calc jacobiEllipticF φ₀ m
          = √(χ * (1 + β)) * ((1 / √(χ * (1 + β))) * jacobiEllipticF φ₀ m) := by field_simp
        _ = √(χ * (1 + β)) * π := by rw [heq]
        _ = u := by unfold u; ring
    set S := {ψ ∈ Ico (0 : ℝ) (π / 2) |
      (∀ θ ∈ Icc (0 : ℝ) ψ, 0 < 1 - m * sin θ ^ 2) ∧
        jacobiEllipticF ψ m ≤ u}
    have hmem : φ₀ ∈ S := ⟨hφ₀_ico, hpos_on, hF_eq.le⟩
    have hne : S.Nonempty := ⟨φ₀, hmem⟩
    have hub : ∀ ψ ∈ S, ψ ≤ φ₀ := by
      intro ψ hψ
      by_contra hlt
      push Not at hlt
      have hcont_all : ContinuousOn (fun θ : ℝ ↦ 1 / √(1 - m * sin θ ^ 2)) (Icc 0 ψ) := by
        refine ContinuousOn.div continuousOn_const (ContinuousOn.sqrt (by fun_prop)) fun θ hθ ↦ ?_
        exact (Real.sqrt_pos.2 (hψ.2.1 θ hθ)).ne'
      have hint_all : IntervalIntegrable (fun θ : ℝ ↦ 1 / √(1 - m * sin θ ^ 2)) volume 0 ψ :=
        hcont_all.intervalIntegrable_of_Icc hψ.1.1
      have hsplit : jacobiEllipticF ψ m =
          jacobiEllipticF φ₀ m + ∫ θ in φ₀..ψ, 1 / √(1 - m * sin θ ^ 2) := by
        rw [jacobiEllipticF_def, jacobiEllipticF_def]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint_all.mono_set (by
            rw [uIcc_of_le hφ₀_ico.1, uIcc_of_le hψ.1.1]
            exact Icc_subset_Icc_right hlt.le))
          (hint_all.mono_set (by
            rw [uIcc_of_le hlt.le, uIcc_of_le hψ.1.1]
            exact Icc_subset_Icc_left hφ₀_ico.1))).symm
      have htail_pos : 0 < ∫ θ in φ₀..ψ, 1 / √(1 - m * sin θ ^ 2) := by
        refine intervalIntegral.integral_pos hlt (hcont_all.mono (Icc_subset_Icc_left hφ₀_ico.1))
          (fun θ _ ↦ by positivity) ⟨φ₀, ⟨le_rfl, hlt.le⟩, ?_⟩
        have hφ₀_pos : 0 < 1 - m * sin φ₀ ^ 2 := hpos_on φ₀ ⟨hφ₀_ico.1, le_rfl⟩
        positivity
      have hpsi_lt : u < jacobiEllipticF ψ m := by linarith
      linarith [hψ.2.2]
    have hsup : jacobiAmplitude u m = φ₀ := by
      rw [jacobiAmplitude_def]
      exact le_antisymm (csSup_le hne hub) (le_csSup ⟨φ₀, hub⟩ hmem)
    unfold φ₀ at hsup
    linarith
  · intro heq
    have ham : jacobiAmplitude u m = φ₀ := by
      unfold φ₀
      linarith
    set S := {ψ ∈ Ico (0 : ℝ) (π / 2) |
      (∀ θ ∈ Icc (0 : ℝ) ψ, 0 < 1 - m * sin θ ^ 2) ∧ jacobiEllipticF ψ m ≤ u}
    have hu_pos : 0 < u := mul_pos Real.pi_pos hsq
    have h0_pos : ∀ θ ∈ Icc (0 : ℝ) 0, 0 < 1 - m * sin θ ^ 2 := by
      intro θ hθ
      have hθ0 : θ = 0 := le_antisymm hθ.2 hθ.1
      subst hθ0
      simp
    have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, Real.pi_div_two_pos⟩, h0_pos,
      by rw [jacobiEllipticF_zero]; linarith⟩
    have hne : S.Nonempty := ⟨0, h0_mem⟩
    have hbdd : BddAbove S := ⟨π / 2, fun ψ hψ ↦ hψ.1.2.le⟩
    have hcont_all : ContinuousOn (fun θ : ℝ ↦ 1 / √(1 - m * sin θ ^ 2)) (Icc 0 φ₀) := by
      refine ContinuousOn.div continuousOn_const (ContinuousOn.sqrt (by fun_prop)) fun θ hθ ↦ ?_
      exact (Real.sqrt_pos.2 (hpos_on θ hθ)).ne'
    have hprim_cont : ContinuousOn (fun ψ ↦ jacobiEllipticF ψ m) (Icc 0 φ₀) := by
      have hfn : (fun ψ ↦ jacobiEllipticF ψ m) =
          fun ψ ↦ ∫ θ in (0 : ℝ)..ψ, 1 / √(1 - m * sin θ ^ 2) :=
        funext fun ψ ↦ jacobiEllipticF_def ψ m
      rw [hfn]
      exact (intervalIntegral.continuousOn_primitive_Icc
        (hcont_all.integrableOn_Icc (μ := volume))).congr
        fun x hx ↦ by
          dsimp only
          rw [intervalIntegral.integral_of_le hx.1, MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hle_u : jacobiEllipticF φ₀ m ≤ u := by
      by_contra hgt
      push Not at hgt
      rcases eq_or_lt_of_le hφ₀_ico.1 with h0 | hpos
      · rw [← h0, jacobiEllipticF_zero] at hgt
        linarith
      · have hcont_at : ContinuousWithinAt (fun ψ ↦ jacobiEllipticF ψ m) (Icc 0 φ₀) φ₀ :=
          hprim_cont φ₀ ⟨hpos.le, le_rfl⟩
        obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.1 hcont_at
          ((jacobiEllipticF φ₀ m - u) / 2) (half_pos (sub_pos.2 hgt))
        have hlt_sup : φ₀ - min (φ₀ / 2) (δ / 2) < sSup S := by
          rw [← jacobiAmplitude_def, ham]
          have : 0 < min (φ₀ / 2) (δ / 2) := by positivity
          linarith
        obtain ⟨ψ, hψ_mem, hψ_gt⟩ := exists_lt_of_lt_csSup hne hlt_sup
        have hψ_le : ψ ≤ φ₀ := by
          rw [← ham, jacobiAmplitude_def]
          exact le_csSup hbdd hψ_mem
        have hdist : dist ψ φ₀ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hψ_le)]
          have : min (φ₀ / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
          linarith
        have hclose := hδ ⟨hψ_mem.1.1, hψ_le⟩ hdist
        rw [Real.dist_eq, abs_lt] at hclose
        linarith [hψ_mem.2.2]
    have hge_u : u ≤ jacobiEllipticF φ₀ m := by
      have hval_φ₀ : 0 < 1 - m * sin φ₀ ^ 2 := hpos_on φ₀ ⟨hφ₀_ico.1, le_rfl⟩
      have hcont_at : ContinuousAt (fun θ : ℝ ↦ 1 - m * sin θ ^ 2) φ₀ := by fun_prop
      obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.continuousAt_iff.1 hcont_at ((1 - m * sin φ₀ ^ 2) / 2)
        (half_pos hval_φ₀)
      set φ₁ := min (φ₀ + δ₁ / 2) ((φ₀ + π / 2) / 2)
      have hφ₁_gt : φ₀ < φ₁ := lt_min (by linarith) (by linarith [hφ₀_ico.2])
      have hφ₁_lt : φ₁ < π / 2 := (min_le_right _ _).trans_lt (by linarith [hφ₀_ico.2])
      have hpos_ext : ∀ θ ∈ Icc (0 : ℝ) φ₁, 0 < 1 - m * sin θ ^ 2 := by
        intro θ hθ
        rcases le_or_gt θ φ₀ with h1 | h1
        · exact hpos_on θ ⟨hθ.1, h1⟩
        · have hdist : dist θ φ₀ < δ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1.le)]
            have : θ ≤ φ₀ + δ₁ / 2 := hθ.2.trans (min_le_left _ _)
            linarith
          have hclose := hδ₁ hdist
          rw [Real.dist_eq, abs_lt] at hclose
          linarith
      have hcont_ext : ContinuousOn (fun θ : ℝ ↦ 1 / √(1 - m * sin θ ^ 2)) (Icc 0 φ₁) := by
        refine ContinuousOn.div continuousOn_const (ContinuousOn.sqrt (by fun_prop)) fun θ hθ ↦ ?_
        exact (Real.sqrt_pos.2 (hpos_ext θ hθ)).ne'
      have hprim_ext : ContinuousOn (fun ψ ↦ jacobiEllipticF ψ m) (Icc 0 φ₁) := by
        have hfn : (fun ψ ↦ jacobiEllipticF ψ m) =
            fun ψ ↦ ∫ θ in (0 : ℝ)..ψ, 1 / √(1 - m * sin θ ^ 2) :=
          funext fun ψ ↦ jacobiEllipticF_def ψ m
        rw [hfn]
        exact (intervalIntegral.continuousOn_primitive_Icc
          (hcont_ext.integrableOn_Icc (μ := volume))).congr
          fun x hx ↦ by
            dsimp only
            rw [intervalIntegral.integral_of_le hx.1, MeasureTheory.integral_Icc_eq_integral_Ioc]
      by_contra hlt
      push Not at hlt
      have hcont_φ₀ : ContinuousWithinAt (fun ψ ↦ jacobiEllipticF ψ m) (Icc 0 φ₁) φ₀ :=
        hprim_ext φ₀ ⟨hφ₀_ico.1, hφ₁_gt.le⟩
      obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.continuousWithinAt_iff.1 hcont_φ₀
        ((u - jacobiEllipticF φ₀ m) / 2) (half_pos (sub_pos.2 hlt))
      set ψ := φ₀ + min ((φ₁ - φ₀) / 2) (δ₂ / 2)
      have hψ_gt : φ₀ < ψ := by
        have : 0 < min ((φ₁ - φ₀) / 2) (δ₂ / 2) := by positivity
        linarith
      have hψ_lt_φ₁ : ψ < φ₁ := by
        have : min ((φ₁ - φ₀) / 2) (δ₂ / 2) ≤ (φ₁ - φ₀) / 2 := min_le_left _ _
        linarith
      have hψ_ico : ψ ∈ Ico 0 (π / 2) := ⟨hφ₀_ico.1.trans hψ_gt.le, hψ_lt_φ₁.trans hφ₁_lt⟩
      have hdist : dist ψ φ₀ < δ₂ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hψ_gt.le)]
        have : min ((φ₁ - φ₀) / 2) (δ₂ / 2) ≤ δ₂ / 2 := min_le_right _ _
        linarith
      have hclose := hδ₂ ⟨hψ_ico.1, hψ_lt_φ₁.le⟩ hdist
      rw [Real.dist_eq, abs_lt] at hclose
      have hψ_mem : ψ ∈ S := ⟨hψ_ico, fun θ hθ ↦ hpos_ext θ ⟨hθ.1, hθ.2.trans hψ_lt_φ₁.le⟩,
        by linarith⟩
      have hψ_le_sup : ψ ≤ φ₀ := by
        rw [← ham, jacobiAmplitude_def]
        exact le_csSup hbdd hψ_mem
      linarith
    have hF_eq : jacobiEllipticF φ₀ m = u := le_antisymm hle_u hge_u
    have hsq0 : √(χ * (1 + β)) ≠ 0 := hsq.ne'
    calc (1 / √(χ * (1 + β))) * jacobiEllipticF φ₀ m
        = (1 / √(χ * (1 + β))) * (π * √(χ * (1 + β))) := by rw [hF_eq]
      _ = π := by field_simp

/-! ### Exact closed form at $(\chi, \beta) = (1, 0)$ (Eq. (32)) -/

/-- Exact evaluation of $F(\varphi \mid 1) = \ln\left(\frac{1 + \sin\varphi}{\cos\varphi}\right)$
for $\varphi \in [0, \pi/2)$. -/
theorem jacobiEllipticF_one_eq_log {φ : ℝ} (hφ : φ ∈ Ico 0 (π / 2)) :
    jacobiEllipticF φ 1 = Real.log ((1 + sin φ) / cos φ) := by
  rw [jacobiEllipticF_def]
  have hcongr : ∫ θ in (0 : ℝ)..φ, 1 / √(1 - 1 * sin θ ^ 2) =
      ∫ θ in (0 : ℝ)..φ, 1 / cos θ := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hφ.1] at hθ
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1],
      lt_of_le_of_lt hθ.2 hφ.2⟩
    have h1s : 1 - 1 * sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
    rw [h1s, Real.sqrt_sq hcos.le]
  rw [hcongr]
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) φ,
      HasDerivAt (fun t ↦ Real.log ((1 + sin t) / cos t)) (1 / cos θ) θ := by
    intro θ hθ
    rw [uIcc_of_le hφ.1] at hθ
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1],
      lt_of_le_of_lt hθ.2 hφ.2⟩
    have hsin_gt : -1 < sin θ := by
      by_contra hle
      push Not at hle
      have : sin θ ^ 2 ≥ 1 := by nlinarith
      linarith [sin_sq_add_cos_sq θ, sq_pos_of_pos hcos]
    have hnum_pos : 0 < 1 + sin θ := by linarith
    have hquot : HasDerivAt (fun t ↦ (1 + sin t) / cos t)
        ((cos θ * cos θ - (1 + sin θ) * (-sin θ)) / cos θ ^ 2) θ :=
      ((hasDerivAt_const θ (1 : ℝ)).add (hasDerivAt_sin θ) |>.congr_deriv (by ring)).div
        (hasDerivAt_cos θ) hcos.ne'
    have hquot_pos : 0 < (1 + sin θ) / cos θ := div_pos hnum_pos hcos
    refine (hquot.log hquot_pos.ne').congr_deriv ?_
    have hcos0 : cos θ ≠ 0 := hcos.ne'
    have hnum0 : 1 + sin θ ≠ 0 := hnum_pos.ne'
    have hid : cos θ * cos θ - (1 + sin θ) * (-sin θ) = 1 + sin θ := by
      have : cos θ ^ 2 + sin θ ^ 2 = 1 := cos_sq_add_sin_sq θ
      nlinarith
    rw [hid]
    field_simp
  have hint : IntervalIntegrable (fun θ : ℝ ↦ 1 / cos θ) volume 0 φ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hφ.1 ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ ↦ ?_
    exact (cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1],
      lt_of_le_of_lt hθ.2 hφ.2⟩).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [sin_zero, add_zero, cos_zero, div_one, Real.log_one, sub_zero] at hftc
  exact hftc

/-- Closed form of the Jacobi amplitude $\mathrm{am}(u \mid 1) = 2\arctan(e^u) - \pi/2$ for
$u \ge 0$. -/
theorem jacobiAmplitude_one_eq {u : ℝ} (hu : 0 ≤ u) :
    jacobiAmplitude u 1 = 2 * arctan (exp u) - π / 2 := by
  set α := arctan (exp u)
  set φ := 2 * α - π / 2
  have hexp_ge : 1 ≤ exp u := Real.one_le_exp hu
  have hα_ge : π / 4 ≤ α := by
    rw [← arctan_one]
    exact Real.arctan_mono hexp_ge
  have hα_lt : α < π / 2 := arctan_lt_pi_div_two (exp u)
  have hφ_ico : φ ∈ Ico 0 (π / 2) := ⟨by unfold φ; linarith, by unfold φ; linarith⟩
  have hsin_φ : sin φ = sin α ^ 2 - cos α ^ 2 := by
    have harg : φ = -(π / 2 - 2 * α) := by unfold φ; ring
    rw [harg, sin_neg, sin_pi_div_two_sub, cos_two_mul]
    linarith [sin_sq_add_cos_sq α]
  have hcos_φ : cos φ = 2 * sin α * cos α := by
    have harg : φ = -(π / 2 - 2 * α) := by unfold φ; ring
    rw [harg, cos_neg, cos_pi_div_two_sub, sin_two_mul]
  have hcosα_pos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα_ge], hα_lt⟩
  have hsinα_pos : 0 < sin α := sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hα_ge])
    (by linarith [Real.pi_pos, hα_lt])
  have hquot : (1 + sin φ) / cos φ = exp u := by
    rw [hsin_φ, hcos_φ]
    have h1 : 1 + (sin α ^ 2 - cos α ^ 2) = 2 * sin α ^ 2 := by
      linarith [sin_sq_add_cos_sq α]
    rw [h1]
    have hcos0 : cos α ≠ 0 := hcosα_pos.ne'
    have hsin0 : sin α ≠ 0 := hsinα_pos.ne'
    have htan : sin α / cos α = exp u := by
      rw [← tan_eq_sin_div_cos, tan_arctan]
    calc (2 * sin α ^ 2) / (2 * sin α * cos α)
        = sin α / cos α := by field_simp
      _ = exp u := htan
  have hF : jacobiEllipticF φ 1 = u := by
    rw [jacobiEllipticF_one_eq_log hφ_ico, hquot, Real.log_exp]
  rw [← hF]
  exact jacobiAmplitude_jacobiEllipticF le_rfl hφ_ico


end Papers.arxiv_2302_01758
