module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Periodic discrete Darboux transforms", arXiv:2307.02649 (arXiv:2307.02649v1),
   https://arxiv.org/abs/2307.02649v1, DOI: https://doi.org/10.1016/j.difgeo.2023.102065.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02649.SmoothBicycle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Smooth Planar Circletons and Multi-Cover Resonance Spectrum

Closed-form parametrisation, initial-value phase ratio, global regularity, single-period
non-closure, and $\ell$-fold resonance spectrum of smooth planar circletons under standard Lean
axioms, formalizing Example 2.15 in §2.3 of Cho,
Leschke, and Ogata, *Periodic discrete Darboux transforms* (`arXiv:2307.02649v1`, lines 714–805).

## Main declarations

- `smoothCircletonAlpha`, `smoothCircletonBeta`, `isSmoothCalDParallelOn_smoothComplexCircle`.
- `smoothCircletonChi`, `smoothCircleton_norm_zero_sq_eq_inv_iff`,
  `smoothCircleton_initial_norm_iff_exists_phase`, `eq_inv_four_mul_cos_sq_of_denom_eq_zero`,
  `smoothCircleton_coeff_eq_chi_mul_or_eq_zero`, `norm_smoothCircletonChi`, `smoothCircletonCurve`,
  `smoothCircleton_global_regular`, `smoothCircleton_darboux_eq_curve`.
- `periodic_two_pi_smoothCircleton_iff`, `smoothCircleAlpha1_add_nat_mul_two_pi`,
  `smoothCircleCoverMultiplier`, `smoothCircleCoverMultiplier_eq_iff`,
  `smoothCircleton_resonance_iff`, `smoothCircleton_resonance_sqrt_iff`,
  `isSmoothBicycle_and_periodic_smoothCircleton`, `exists_smoothCircleton_one_two_pi`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`), §2.3:
`\label{exam:smoothB}` and `\label{fig:smoothB}` (lines 714–805).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_02649

open Complex Filter MulOpposite Set Topology
open scoped LinearAlgebra.Projectivization OnePoint Quaternion RealInnerProductSpace RightActions

private lemma smoothCircleAlpha1_ne_zero (s : ℂ) (pm : Bool) (t : ℝ) :
    smoothCircleAlpha1 s pm t ≠ 0 := by rw [smoothCircleAlpha1_def]; exact Complex.exp_ne_zero _

private lemma smoothCircleAlpha1_true_eq_mul (s : ℂ) (t : ℝ) :
    smoothCircleAlpha1 s true t =
      smoothCircleAlpha1 s false t * Complex.exp (Complex.I * s * (t : ℂ)) := by
  rw [smoothCircleAlpha1_def, smoothCircleAlpha1_def, ← Complex.exp_add]
  simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; ring

/-- Complex first component $\alpha(t) = c^- \alpha_1^-(t) + c^+ \alpha_1^+(t)$ of the planar
$\mathcal{D}_\mu$-parallel section along `smoothComplexCircle`. -/
def smoothCircletonAlpha (s cm cp : ℂ) (t : ℝ) : ℂ :=
  cm * smoothCircleAlpha1 s false t + cp * smoothCircleAlpha1 s true t
theorem smoothCircletonAlpha_def (s cm cp : ℂ) (t : ℝ) :
    smoothCircletonAlpha s cm cp t =
      cm * smoothCircleAlpha1 s false t + cp * smoothCircleAlpha1 s true t := by rfl

/-- Complex second component
$\beta(t) = -\frac{1}{2} e^{-it} (c^-(1 - s)\alpha_1^-(t) + c^+(1 + s)\alpha_1^+(t))$ along
`smoothComplexCircle`. -/
def smoothCircletonBeta (s cm cp : ℂ) (t : ℝ) : ℂ :=
  -(2⁻¹ : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) *
    (cm * (1 - s) * smoothCircleAlpha1 s false t + cp * (1 + s) * smoothCircleAlpha1 s true t)
theorem smoothCircletonBeta_def (s cm cp : ℂ) (t : ℝ) :
    smoothCircletonBeta s cm cp t = -(2⁻¹ : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) *
      (cm * (1 - s) * smoothCircleAlpha1 s false t +
        cp * (1 + s) * smoothCircleAlpha1 s true t) := by rfl

private lemma smoothCircletonBeta_eq_modes (s cm cp : ℂ) (t : ℝ) :
    smoothCircletonBeta s cm cp t = -(2⁻¹ : ℂ) *
      (cm * (1 - s) * smoothCircleAlpha0 s false t +
        cp * (1 + s) * smoothCircleAlpha0 s true t) := by
  have hexp (pm : Bool) :
      Complex.exp (-Complex.I * (t : ℂ)) * smoothCircleAlpha1 s pm t = smoothCircleAlpha0 s pm t :=
    by rw [smoothCircleAlpha1_def, smoothCircleAlpha0_def, ← Complex.exp_add]; congr 1; ring
  rw [smoothCircletonBeta_def, ← hexp false, ← hexp true]; ring

/-- Whenever $s^2 = 1 - 4\mu$, `(complexToQuat ∘ smoothCircletonAlpha,
complexToQuat ∘ smoothCircletonBeta)` is $\mathcal{D}_\mu$-parallel along `smoothComplexCircle`. -/
theorem isSmoothCalDParallelOn_smoothComplexCircle {μ : ℝ} {s : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) (cm cp : ℂ) :
    IsSmoothCalDParallelOn univ (fun _ ↦ 1) μ smoothComplexCircle
      (fun t ↦ complexToQuat (smoothCircletonAlpha s cm cp t))
      (fun t ↦ complexToQuat (smoothCircletonBeta s cm cp t)) := by
  have hd0 (pm : Bool) (t : ℝ) : HasDerivAt (smoothCircleAlpha0 s pm)
      (((Complex.I / 2) * (-1 + if pm then s else -s)) * smoothCircleAlpha0 s pm t) t :=
    ((hasDerivAt_cexp_const_mul ((Complex.I / 2) * (-1 + if pm then s else -s))
      t).congr_of_eventuallyEq (Eventually.of_forall fun u ↦
        smoothCircleAlpha0_def s pm u)).congr_deriv (by rw [← smoothCircleAlpha0_def])
  have hd1 (pm : Bool) (t : ℝ) : HasDerivAt (smoothCircleAlpha1 s pm)
      (((Complex.I / 2) * (1 + if pm then s else -s)) * smoothCircleAlpha1 s pm t) t :=
    ((hasDerivAt_cexp_const_mul ((Complex.I / 2) * (1 + if pm then s else -s))
      t).congr_of_eventuallyEq (Eventually.of_forall fun u ↦
        smoothCircleAlpha1_def s pm u)).congr_deriv (by rw [← smoothCircleAlpha1_def])
  have hα_at (t : ℝ) : HasDerivAt (fun u ↦ complexToQuat (smoothCircletonAlpha s cm cp u))
      (complexToQuat (cm * (((Complex.I / 2) * (1 + -s)) * smoothCircleAlpha1 s false t) +
        cp * (((Complex.I / 2) * (1 + s)) * smoothCircleAlpha1 s true t))) t :=
    (hasDerivAt_complexToQuat (((hd1 false t).const_mul cm).add
      ((hd1 true t).const_mul cp))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ congrArg complexToQuat (smoothCircletonAlpha_def s cm cp u))
  have hβ_at (t : ℝ) : HasDerivAt (fun u ↦ complexToQuat (smoothCircletonBeta s cm cp u))
      (complexToQuat (-(2⁻¹ : ℂ) *
        (cm * (1 - s) * (((Complex.I / 2) * (-1 + -s)) * smoothCircleAlpha0 s false t) +
          cp * (1 + s) * (((Complex.I / 2) * (-1 + s)) * smoothCircleAlpha0 s true t)))) t :=
    (hasDerivAt_complexToQuat ((((hd0 false t).const_mul (cm * (1 - s))).add
      ((hd0 true t).const_mul (cp * (1 + s)))).const_mul (-(2⁻¹ : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ congrArg complexToQuat (smoothCircletonBeta_eq_modes s cm cp u))
  have hμ_eq : 1 - s ^ 2 = 4 * (μ : ℂ) := by linear_combination -hs
  have hexp01 (pm : Bool) (t : ℝ) :
      Complex.exp (-Complex.I * (t : ℂ)) * smoothCircleAlpha1 s pm t = smoothCircleAlpha0 s pm t :=
    by rw [smoothCircleAlpha1_def, smoothCircleAlpha0_def, ← Complex.exp_add]; congr 1; ring
  have hprod (t : ℝ) : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) =
      1 := by rw [← Complex.exp_add]; simp
  refine (isSmoothCalDParallelOn_iff _ _ _ _ _ _).2
    ⟨differentiableOn_univ.2 fun t ↦ (hα_at t).differentiableAt,
      differentiableOn_univ.2 fun t ↦ (hβ_at t).differentiableAt, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [derivWithin_univ, derivWithin_univ, (hα_at t).deriv,
      (hasDerivAt_smoothComplexCircle t).deriv, ← map_mul, ← map_neg, complexToQuat_inj,
      smoothCircletonBeta_def, show (2⁻¹ : ℂ) = 1 / 2 by norm_num]
    linear_combination -(Complex.I / 2) * (cm * (1 - s) * smoothCircleAlpha1 s false t +
      cp * (1 + s) * smoothCircleAlpha1 s true t) * hprod t
  · have hstar_exp : star (Complex.I * Complex.exp (Complex.I * (t : ℂ))) =
        -Complex.I * Complex.exp (-Complex.I * (t : ℂ)) := by
      simp only [Complex.star_def, map_mul, Complex.conj_I, ← Complex.exp_conj,
        Complex.conj_ofReal, neg_mul]
    have hsmul_c (z : ℂ) : μ • complexToQuat z = complexToQuat ((μ : ℂ) * z) := by
      rw [← Quaternion.coe_mul_eq_smul, ← complexToQuat_ofReal, ← map_mul]
    rw [dualCurveDeriv_of_isSmoothArcLengthPolarisedOn
      isSmoothArcLengthPolarisedOn_smoothComplexCircle (mem_univ t), derivWithin_univ,
      derivWithin_univ, (hβ_at t).deriv, (hasDerivAt_smoothComplexCircle t).deriv,
      star_complexToQuat, hstar_exp, ← map_mul, hsmul_c, ← map_neg, complexToQuat_inj,
      smoothCircletonAlpha_def, show (2⁻¹ : ℂ) = 1 / 2 by norm_num]
    calc -(1 / 2 : ℂ) *
            (cm * (1 - s) * (Complex.I / 2 * (-1 + -s) * smoothCircleAlpha0 s false t) +
              cp * (1 + s) * (Complex.I / 2 * (-1 + s) * smoothCircleAlpha0 s true t))
        = (Complex.I / 4) * (1 - s ^ 2) *
            (cm * smoothCircleAlpha0 s false t + cp * smoothCircleAlpha0 s true t) := by ring
      _ = (Complex.I / 4) * (4 * (μ : ℂ)) *
            (cm * (Complex.exp (-Complex.I * ↑t) * smoothCircleAlpha1 s false t) +
              cp * (Complex.exp (-Complex.I * ↑t) * smoothCircleAlpha1 s true t)) := by
          rw [hμ_eq, hexp01 false t, hexp01 true t]
      _ = -((μ : ℂ) * (-Complex.I * Complex.exp (-Complex.I * ↑t) *
            (cm * smoothCircleAlpha1 s false t + cp * smoothCircleAlpha1 s true t))) := by ring

/-- Integration-constant ratio
$\chi(\mu, s, \tau) = \frac{-2\sqrt{\mu} + e^{i\tau}(1 - s)}{2\sqrt{\mu} - e^{i\tau}(1 + s)}$. -/
def smoothCircletonChi (μ : ℝ) (s : ℂ) (τ : ℝ) : ℂ :=
  (-(2 * (Real.sqrt μ : ℂ)) + Complex.exp (Complex.I * (τ : ℂ)) * (1 - s)) /
    ((2 * (Real.sqrt μ : ℂ)) - Complex.exp (Complex.I * (τ : ℂ)) * (1 + s))
theorem smoothCircletonChi_def (μ : ℝ) (s : ℂ) (τ : ℝ) :
    smoothCircletonChi μ s τ =
      (-(2 * (Real.sqrt μ : ℂ)) + Complex.exp (Complex.I * (τ : ℂ)) * (1 - s)) /
        ((2 * (Real.sqrt μ : ℂ)) - Complex.exp (Complex.I * (τ : ℂ)) * (1 + s)) := by rfl

/-- Evaluation of $\|\alpha(0)\beta(0)^{-1}\|^2 = \mu^{-1}$ in terms of $(c^-, c^+)$. -/
theorem smoothCircleton_norm_zero_sq_eq_inv_iff {μ : ℝ} {s cm cp : ℂ} (hμ : 0 < μ)
    (hβ0 : smoothCircletonBeta s cm cp 0 ≠ 0) :
    ‖complexToQuat (smoothCircletonAlpha s cm cp 0) *
        (complexToQuat (smoothCircletonBeta s cm cp 0))⁻¹‖ ^ 2 = μ⁻¹ ↔
      ‖cp + cm‖ ^ 2 = (4 * μ)⁻¹ * ‖cm * (1 - s) + cp * (1 + s)‖ ^ 2 := by
  have ha0 : smoothCircletonAlpha s cm cp 0 = cp + cm := by
    simp [smoothCircletonAlpha_def, smoothCircleAlpha1_def, add_comm]
  have hb0 : smoothCircletonBeta s cm cp 0 = -(2⁻¹ : ℂ) * (cm * (1 - s) + cp * (1 + s)) := by
    simp [smoothCircletonBeta_def, smoothCircleAlpha1_def]
  have hb0_norm : ‖smoothCircletonBeta s cm cp 0‖ ^ 2 =
      4⁻¹ * ‖cm * (1 - s) + cp * (1 + s)‖ ^ 2 := by
    rw [hb0, norm_mul, norm_neg, norm_inv, Complex.norm_ofNat, mul_pow]; ring
  have hnb : ‖smoothCircletonBeta s cm cp 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hβ0)
  rw [← complexToQuat_inv, ← map_mul, norm_complexToQuat, norm_mul, norm_inv, mul_pow, inv_pow,
    ha0, ← div_eq_mul_inv, div_eq_iff hnb, hb0_norm]
  have hμ_ne : μ ≠ 0 := hμ.ne'
  constructor <;> intro h <;> field_simp [hμ_ne] at h ⊢ <;> linear_combination h

/-- Phase characterization at $t = 0$: for $\mu > 0$ and $\beta(0) \neq 0$,
$\|\alpha(0)\beta(0)^{-1}\|^2 = \mu^{-1}$ holds iff
$c^+ + c^- = \frac{e^{i\tau}}{2\sqrt{\mu}} (c^-(1 - s) + c^+(1 + s))$ for some $\tau \in
\mathbb{R}$. -/
theorem smoothCircleton_initial_norm_iff_exists_phase {μ : ℝ} {s cm cp : ℂ} (hμ : 0 < μ)
    (hβ0 : smoothCircletonBeta s cm cp 0 ≠ 0) :
    ‖complexToQuat (smoothCircletonAlpha s cm cp 0) *
        (complexToQuat (smoothCircletonBeta s cm cp 0))⁻¹‖ ^ 2 = μ⁻¹ ↔
      ∃ τ : ℝ, cp + cm =
        (Complex.exp (Complex.I * (τ : ℂ)) / (2 * (Real.sqrt μ : ℂ))) *
          (cm * (1 - s) + cp * (1 + s)) := by
  rw [smoothCircleton_norm_zero_sq_eq_inv_iff hμ hβ0]
  set z : ℂ := cp + cm
  set w : ℂ := (cm * (1 - s) + cp * (1 + s)) / (2 * (Real.sqrt μ : ℂ))
  have hr_pos : 0 < 2 * Real.sqrt μ := mul_pos two_pos (Real.sqrt_pos.2 hμ)
  have hw_sq : ‖w‖ ^ 2 = (4 * μ)⁻¹ * ‖cm * (1 - s) + cp * (1 + s)‖ ^ 2 := by
    have hnorm_den : ‖(2 * (Real.sqrt μ : ℂ))‖ = 2 * Real.sqrt μ := by
      rw [show (2 * (Real.sqrt μ : ℂ)) = ((2 * Real.sqrt μ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg hr_pos.le]
    rw [norm_div, hnorm_den, div_pow, mul_pow, Real.sq_sqrt hμ.le]; ring
  rw [← hw_sq]
  refine ⟨fun hsq ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · have hnorm_eq : ‖z‖ = ‖w‖ := by nlinarith [norm_nonneg z, norm_nonneg w]
    by_cases hw0 : w = 0
    · have hz0 : z = 0 := norm_eq_zero.1 (hnorm_eq.trans (by simp [hw0]))
      have hnum0 : cm * (1 - s) + cp * (1 + s) = 0 :=
        (div_eq_zero_iff.1 hw0).resolve_right (by exact_mod_cast hr_pos.ne')
      exact ⟨0, by simp [z, hz0, hnum0]⟩
    · set u : ℂ := z / w
      have hu_norm : ‖u‖ = 1 := by simp [u, hnorm_eq, norm_ne_zero_iff.2 hw0]
      have hu_exp : Complex.exp (Complex.I * (Complex.arg u : ℂ)) = u := by
        have harg := Complex.norm_mul_exp_arg_mul_I u
        rwa [hu_norm, Complex.ofReal_one, one_mul, mul_comm] at harg
      refine ⟨Complex.arg u, ?_⟩
      calc z = u * w := (div_mul_cancel₀ z hw0).symm
        _ = Complex.exp (Complex.I * (Complex.arg u : ℂ)) * w := by rw [hu_exp]
        _ = _ := by dsimp only [w]; ring
  · rw [show z = Complex.exp (Complex.I * (τ : ℂ)) * w by rw [hτ]; dsimp only [w]; ring,
      norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- If $2\sqrt{\mu} - e^{i\tau}(1 + s) = 0$ with $\mu > 0$ and $s^2 = 1 - 4\mu$, then
$\cos \tau \neq 0$ and $\mu = (4 \cos^2 \tau)^{-1} \ge \frac{1}{4}$. -/
theorem eq_inv_four_mul_cos_sq_of_denom_eq_zero {μ : ℝ} {s : ℂ} {τ : ℝ} (hμ : 0 < μ)
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ))
    (hD : (2 * (Real.sqrt μ : ℂ)) - Complex.exp (Complex.I * (τ : ℂ)) * (1 + s) = 0) :
    Real.cos τ ≠ 0 ∧ μ = (4 * Real.cos τ ^ 2)⁻¹ := by
  set r : ℝ := Real.sqrt μ
  have hr_pos : 0 < r := Real.sqrt_pos.2 hμ
  have hr_sq : (r : ℂ) ^ 2 = (μ : ℂ) := by exact_mod_cast Real.sq_sqrt hμ.le
  set E : ℂ := Complex.exp (Complex.I * (τ : ℂ))
  set E' : ℂ := Complex.exp (-Complex.I * (τ : ℂ))
  have hEE' : E * E' = 1 := by rw [← Complex.exp_add]; simp
  have hs_eq : s = 2 * (r : ℂ) * E' - 1 := by
    have h1 : E * (1 + s) = 2 * (r : ℂ) := (sub_eq_zero.1 hD).symm
    have h2 : 1 + s = 2 * (r : ℂ) * E' := by
      calc 1 + s = (E * (1 + s)) * E' := by rw [mul_right_comm, hEE', one_mul]
        _ = 2 * (r : ℂ) * E' := by rw [h1]
    linear_combination h2
  have hsum : (r : ℂ) * (E + E') = 1 := by
    have hsq := hs; rw [hs_eq, ← hr_sq] at hsq
    have hlin : 4 * (r : ℂ) * ((r : ℂ) * (E + E') - 1) = 0 := by
      linear_combination E * hsq - (4 * (r : ℂ) ^ 2 * E' - 4 * (r : ℂ)) * hEE'
    exact sub_eq_zero.1 ((mul_eq_zero.1 hlin).resolve_left
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 hr_pos.ne')))
  have hcos_c : E + E' = 2 * (Real.cos τ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.two_cos]; simp [E, E', mul_comm]
  rw [hcos_c] at hsum
  have hreal : 2 * r * Real.cos τ = 1 := by
    exact_mod_cast (by linear_combination hsum : (2 * (r : ℂ) * (Real.cos τ : ℂ)) = 1)
  have hsq_real : 4 * μ * Real.cos τ ^ 2 = 1 := by
    rw [← Real.sq_sqrt hμ.le, show 4 * r ^ 2 * Real.cos τ ^ 2 = (2 * r * Real.cos τ) ^ 2 by ring,
      hreal, one_pow]
  exact ⟨fun hc0 ↦ by simp [hc0] at hreal, eq_inv_of_mul_eq_one_right (by linarith)⟩

/-- Integration-constant dichotomy: when $\mu > 0$, $\mu \neq \frac{1}{4}$, and $s^2 = 1 - 4\mu$,
the phase relation at $t = 0$ yields $c^+ = \chi(\mu, s, \tau) c^-$ if
$2\sqrt{\mu} - e^{i\tau}(1 + s) \neq 0$, and $c^- = 0$ otherwise. -/
theorem smoothCircleton_coeff_eq_chi_mul_or_eq_zero {μ : ℝ} {s cm cp : ℂ} {τ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≠ 1 / 4) (hs : s ^ 2 = 1 - 4 * (μ : ℂ))
    (hphase : cp + cm = (Complex.exp (Complex.I * (τ : ℂ)) / (2 * (Real.sqrt μ : ℂ))) *
      (cm * (1 - s) + cp * (1 + s))) :
    (((2 * (Real.sqrt μ : ℂ)) - Complex.exp (Complex.I * (τ : ℂ)) * (1 + s) ≠ 0 ∧
        cp = smoothCircletonChi μ s τ * cm) ∨
      ((2 * (Real.sqrt μ : ℂ)) - Complex.exp (Complex.I * (τ : ℂ)) * (1 + s) = 0 ∧ cm = 0)) := by
  have hr_ne : (2 * (Real.sqrt μ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hμ).ne')
  set E : ℂ := Complex.exp (Complex.I * (τ : ℂ))
  set D : ℂ := (2 * (Real.sqrt μ : ℂ)) - E * (1 + s)
  set N : ℂ := -(2 * (Real.sqrt μ : ℂ)) + E * (1 - s)
  have hrel : D * cp = N * cm := by
    have h1 : (2 * (Real.sqrt μ : ℂ)) * (cp + cm) = E * (cm * (1 - s) + cp * (1 + s)) := by
      rw [hphase, mul_comm, div_mul_eq_mul_div, div_mul_cancel₀ _ hr_ne, mul_comm]
    dsimp only [D, N]; linear_combination h1
  by_cases hD : D = 0
  · refine Or.inr ⟨hD, ?_⟩
    rw [hD, zero_mul] at hrel
    have hs_ne : s ≠ 0 := fun hs0 ↦ hμ4 (by
      have h0c : (1 : ℂ) - 4 * (μ : ℂ) = 0 := by simpa [hs0] using hs.symm
      have h1 : (1 : ℝ) - 4 * μ = 0 := by exact_mod_cast h0c
      linarith)
    have hE_s : E * (1 + s) = 2 * (Real.sqrt μ : ℂ) := (sub_eq_zero.1 hD).symm
    have h1s_ne : 1 + s ≠ 0 := fun h0 ↦ hr_ne (by rw [← hE_s, h0, mul_zero])
    have hN_mul : N * (1 + s) = (-2 : ℂ) * s * E * (1 + s) := by
      dsimp only [N]; rw [← hE_s]; ring
    have hN_ne : N ≠ 0 := fun hN0 ↦ mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hs_ne) (Complex.exp_ne_zero _)) h1s_ne
      (by rw [← hN_mul, hN0, zero_mul])
    exact (mul_eq_zero.1 hrel.symm).resolve_left hN_ne
  · exact Or.inl ⟨hD, by
      rw [smoothCircletonChi_def, div_mul_eq_mul_div, eq_div_iff hD, mul_comm]; exact hrel⟩

/-- For $0 < \mu < \frac{1}{4}$ and $s^2 = 1 - 4\mu$, $2\sqrt{\mu} - e^{i\tau}(1 + s) \neq 0$. -/
theorem smoothCircletonChi_denom_ne_zero {μ : ℝ} {s : ℂ} (hμ : 0 < μ) (hμ4 : μ < 1 / 4)
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) (τ : ℝ) :
    (2 * (Real.sqrt μ : ℂ)) - Complex.exp (Complex.I * (τ : ℂ)) * (1 + s) ≠ 0 := fun hD ↦ by
  obtain ⟨hcos_ne, hμ_eq⟩ := eq_inv_four_mul_cos_sq_of_denom_eq_zero hμ hs hD
  have hcos_pos : 0 < 4 * Real.cos τ ^ 2 := by positivity
  have h1 : 4 * μ * Real.cos τ ^ 2 = 1 := by rw [hμ_eq]; field_simp [hcos_pos.ne']
  nlinarith [Real.cos_sq_le_one τ]

/-- For $0 < \mu < \frac{1}{4}$ and $s^2 = 1 - 4\mu$, $\chi(\mu, s, \tau) \neq 0$ for all $\tau$. -/
theorem smoothCircletonChi_ne_zero {μ : ℝ} {s : ℂ} (hμ : 0 < μ) (hμ4 : μ < 1 / 4)
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) (τ : ℝ) : smoothCircletonChi μ s τ ≠ 0 := by
  rw [smoothCircletonChi_def]
  refine div_ne_zero (fun hN ↦ ?_) (smoothCircletonChi_denom_ne_zero hμ hμ4 hs τ)
  exact smoothCircletonChi_denom_ne_zero (s := -s) hμ hμ4 (by simpa using hs) τ
    (by linear_combination -hN)

/-- For $0 < \mu < \frac{1}{4}$ and $s = \sqrt{1 - 4\mu}$,
$\|\chi(\mu, s, \tau)\| = \frac{2\sqrt{\mu}}{1 + \sqrt{1 - 4\mu}}$. -/
theorem norm_smoothCircletonChi {μ : ℝ} (hμ : 0 < μ) (hμ4 : μ < 1 / 4) (τ : ℝ) :
    ‖smoothCircletonChi μ (Real.sqrt (1 - 4 * μ) : ℂ) τ‖ =
      2 * Real.sqrt μ / (1 + Real.sqrt (1 - 4 * μ)) := by
  set σ : ℝ := Real.sqrt (1 - 4 * μ); set r : ℝ := Real.sqrt μ
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.2 hμ
  have hσ_sq : σ ^ 2 = 1 - 4 * μ := Real.sq_sqrt (by linarith)
  have hr_sq : r ^ 2 = μ := Real.sq_sqrt hμ.le
  have hs_c : (σ : ℂ) ^ 2 = 1 - 4 * (μ : ℂ) := by exact_mod_cast hσ_sq
  set E : ℂ := Complex.exp (Complex.I * (τ : ℂ))
  set N : ℂ := -(2 * (r : ℂ)) + E * (1 - (σ : ℂ))
  set D : ℂ := (2 * (r : ℂ)) - E * (1 + (σ : ℂ))
  have hD_ne : D ≠ 0 := smoothCircletonChi_denom_ne_zero hμ hμ4 hs_c τ
  have hprod_s : (1 - (σ : ℂ)) * (1 + (σ : ℂ)) = 4 * (r : ℂ) ^ 2 := by
    exact_mod_cast (by nlinarith [hσ_sq, hr_sq] : (1 - σ) * (1 + σ) = 4 * r ^ 2)
  have hN_fact : N * (1 + (σ : ℂ)) = (2 * (r : ℂ)) * (-(1 + (σ : ℂ)) + 2 * (r : ℂ) * E) := by
    calc N * (1 + (σ : ℂ)) = -(2 * (r : ℂ)) * (1 + (σ : ℂ)) + E * ((1 - (σ : ℂ)) * (1 + (σ : ℂ))) :=
            by dsimp only [N]; ring
      _ = -(2 * (r : ℂ)) * (1 + (σ : ℂ)) + E * (4 * (r : ℂ) ^ 2) := by rw [hprod_s]
      _ = (2 * (r : ℂ)) * (-(1 + (σ : ℂ)) + 2 * (r : ℂ) * E) := by ring
  have hstar_E : E * (starRingEnd ℂ) E = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]; simp
  have hconj_D : (-E) * star (-(1 + (σ : ℂ)) + 2 * (r : ℂ) * E) = -D := by
    simp only [Complex.star_def, map_add, map_neg, map_mul, map_one, map_ofNat, Complex.conj_ofReal]
    dsimp only [D]; linear_combination -(2 * (r : ℂ)) * hstar_E
  have hnorm_E : ‖E‖ = 1 := by
    rw [show E = Complex.exp (Complex.I * (τ : ℂ)) from rfl, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I τ
  have hnorm_W : ‖-(1 + (σ : ℂ)) + 2 * (r : ℂ) * E‖ = ‖D‖ := by
    calc ‖-(1 + (σ : ℂ)) + 2 * (r : ℂ) * E‖
        = ‖(-E) * star (-(1 + (σ : ℂ)) + 2 * (r : ℂ) * E)‖ := by
            rw [norm_mul, norm_neg, hnorm_E, one_mul, norm_star]
      _ = ‖D‖ := by rw [hconj_D, norm_neg]
  have h1σ : ‖(1 : ℂ) + (σ : ℂ)‖ = 1 + σ := by
    rw [show (1 : ℂ) + (σ : ℂ) = ((1 + σ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith)]
  have h2r : ‖(2 : ℂ) * (r : ℂ)‖ = 2 * r := by
    rw [show (2 : ℂ) * (r : ℂ) = ((2 * r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith)]
  have hnorm_N : ‖N‖ * (1 + σ) = 2 * r * ‖D‖ := by
    have h := congrArg norm hN_fact; rwa [norm_mul, norm_mul, h1σ, h2r, hnorm_W] at h
  rw [smoothCircletonChi_def, norm_div]
  exact (div_eq_div_iff (norm_ne_zero_iff.2 hD_ne) (by positivity)).2 hnorm_N

/-- Explicit complex parametrisation
$\hat{x}_{\mathbb{C}}(t) = \frac{e^{it}(\chi(s - 1)e^{ist} - (s + 1))}{\chi(s + 1)e^{ist} -
(s - 1)}$ of planar arc-length polarised Darboux transforms of the circle. -/
def smoothCircletonCurve (s chi : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ)) *
    (chi * (s - 1) * Complex.exp (Complex.I * s * (t : ℂ)) - (s + 1)) /
    (chi * (s + 1) * Complex.exp (Complex.I * s * (t : ℂ)) - (s - 1))
theorem smoothCircletonCurve_def (s chi : ℂ) (t : ℝ) :
    smoothCircletonCurve s chi t = Complex.exp (Complex.I * (t : ℂ)) *
      (chi * (s - 1) * Complex.exp (Complex.I * s * (t : ℂ)) - (s + 1)) /
      (chi * (s + 1) * Complex.exp (Complex.I * s * (t : ℂ)) - (s - 1)) := by rfl

/-- Global pole-freeness: for $0 < \mu < \frac{1}{4}$, $s = \sqrt{1 - 4\mu}$, and any
$\tau, t \in \mathbb{R}$, the denominator of `smoothCircletonCurve` and $(\alpha(t), \beta(t))$
with $c^+ = \chi c^-$ ($c^- \neq 0$) are nowhere zero. -/
theorem smoothCircleton_global_regular {μ : ℝ} (hμ : 0 < μ) (hμ4 : μ < 1 / 4) (τ : ℝ)
    {cm : ℂ} (hcm : cm ≠ 0) (t : ℝ) :
    let s : ℂ := (Real.sqrt (1 - 4 * μ) : ℂ)
    let chi : ℂ := smoothCircletonChi μ s τ
    chi * (s + 1) * Complex.exp (Complex.I * s * (t : ℂ)) - (s - 1) ≠ 0 ∧
      smoothCircletonAlpha s cm (chi * cm) t ≠ 0 ∧
      smoothCircletonBeta s cm (chi * cm) t ≠ 0 := by
  intro s chi
  set σ : ℝ := Real.sqrt (1 - 4 * μ); set r : ℝ := Real.sqrt μ
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 (by linarith)
  have hσ_sq : σ ^ 2 = 1 - 4 * μ := Real.sq_sqrt (by linarith)
  have hr_sq : r ^ 2 = μ := Real.sq_sqrt hμ.le
  have hσ_lt1 : σ < 1 := by nlinarith
  have h2r_lt : 2 * r < 1 + σ := by
    have hdiff : (1 + σ) ^ 2 - (2 * r) ^ 2 = 2 * σ * (1 + σ) := by nlinarith
    nlinarith [Real.sqrt_nonneg μ]
  have h1mσ_lt : 1 - σ < 2 * r := by
    have hdiff : (2 * r) ^ 2 - (1 - σ) ^ 2 = 2 * σ * (1 - σ) := by nlinarith
    nlinarith [Real.sqrt_pos.2 hμ]
  have hnorm_chi : ‖chi‖ = 2 * r / (1 + σ) := norm_smoothCircletonChi hμ hμ4 τ
  set E : ℂ := Complex.exp (Complex.I * s * (t : ℂ))
  have hnorm_E : ‖E‖ = 1 := by
    have heq : Complex.I * s * (t : ℂ) = ((σ * t : ℝ) : ℂ) * Complex.I := by
      dsimp only [s, σ]; push_cast; ring
    rw [show E = Complex.exp (Complex.I * s * (t : ℂ)) from rfl, heq]
    exact Complex.norm_exp_ofReal_mul_I (σ * t)
  have hden_ne : chi * (s + 1) * E - (s - 1) ≠ 0 := fun h0 ↦ by
    have hlhs : ‖chi * (s + 1) * E‖ = 2 * r := by
      have hs1 : ‖s + 1‖ = 1 + σ := by
        rw [show s + 1 = ((1 + σ : ℝ) : ℂ) by dsimp only [s, σ]; push_cast; ring,
          Complex.norm_of_nonneg (by linarith)]
      rw [norm_mul, norm_mul, hnorm_chi, hs1, hnorm_E, mul_one, div_mul_cancel₀ _ (by positivity)]
    have hrhs : ‖s - 1‖ = 1 - σ := by
      rw [show s - 1 = -((1 - σ : ℝ) : ℂ) by dsimp only [s, σ]; push_cast; ring, norm_neg,
        Complex.norm_of_nonneg (by linarith)]
    linarith [congrArg norm (sub_eq_zero.1 h0)]
  have h1chi_ne : 1 + chi * E ≠ 0 := fun h0 ↦ by
    have hnorm1 : ‖chi * E‖ = 2 * r / (1 + σ) := by rw [norm_mul, hnorm_chi, hnorm_E, mul_one]
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hnorm1
    linarith [(div_lt_one (by positivity)).2 h2r_lt]
  have hm_ne := smoothCircleAlpha1_ne_zero s false t
  refine ⟨hden_ne, ?_, ?_⟩
  · rw [smoothCircletonAlpha_def, smoothCircleAlpha1_true_eq_mul,
      show cm * smoothCircleAlpha1 s false t + chi * cm * (smoothCircleAlpha1 s false t * E) =
        cm * smoothCircleAlpha1 s false t * (1 + chi * E) by ring]
    exact mul_ne_zero (mul_ne_zero hcm hm_ne) h1chi_ne
  · rw [smoothCircletonBeta_def, smoothCircleAlpha1_true_eq_mul,
      show -(2⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑t) *
          (cm * (1 - s) * smoothCircleAlpha1 s false t +
            chi * cm * (1 + s) * (smoothCircleAlpha1 s false t * E)) =
        -(2⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑t) * cm * smoothCircleAlpha1 s false t *
          (chi * (s + 1) * E - (s - 1)) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
      hcm) hm_ne) hden_ne

/-- Closed-form equivalence: when $c^- \neq 0$ and $\chi(s + 1)e^{ist} - (s - 1) \neq 0$,
$x(t) + \alpha(t)\beta(t)^{-1}$ with $c^+ = \chi c^-$ equals
`complexToQuat (smoothCircletonCurve s chi t)`. -/
theorem smoothCircleton_darboux_eq_curve (s chi : ℂ) {cm : ℂ} (hcm : cm ≠ 0) (t : ℝ)
    (hden : chi * (s + 1) * Complex.exp (Complex.I * s * (t : ℂ)) - (s - 1) ≠ 0) :
    smoothComplexCircle t +
        complexToQuat (smoothCircletonAlpha s cm (chi * cm) t) *
          (complexToQuat (smoothCircletonBeta s cm (chi * cm) t))⁻¹ =
      complexToQuat (smoothCircletonCurve s chi t) := by
  set E : ℂ := Complex.exp (Complex.I * s * (t : ℂ))
  set D : ℂ := chi * (s + 1) * E - (s - 1)
  have hm_ne := smoothCircleAlpha1_ne_zero s false t
  have hprod_exp : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hβ_fac : smoothCircletonBeta s cm (chi * cm) t =
      -(2⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑t) * cm * smoothCircleAlpha1 s false t * D := by
    rw [smoothCircletonBeta_def, smoothCircleAlpha1_true_eq_mul]; dsimp only [D]; ring
  have hβ_ne : smoothCircletonBeta s cm (chi * cm) t ≠ 0 := by
    rw [hβ_fac]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
      hcm) hm_ne) hden
  rw [smoothComplexCircle_def, ← complexToQuat_inv, ← map_mul, ← map_add, complexToQuat_inj,
    smoothCircletonCurve_def, ← div_eq_mul_inv, add_div' _ _ _ hβ_ne, div_eq_div_iff hβ_ne hden]
  rw [hβ_fac, smoothCircletonAlpha_def, smoothCircleAlpha1_true_eq_mul,
    show (2⁻¹ : ℂ) = 1 / 2 by norm_num]
  dsimp only [D]
  linear_combination -(cm * smoothCircleAlpha1 s false t *
    (chi * (s + 1) * E - (s - 1)) * (chi * E + 1)) * hprod_exp

/-- For $\mu > 0$, $\mu \neq \frac{1}{4}$, and $s^2 = 1 - 4\mu$, $h^+(s) \neq h^-(s)$. -/
theorem smoothCircleMultiplier_ne_of_pos_ne_quarter {μ : ℝ} {s : ℂ} (hμ : 0 < μ)
    (hμ4 : μ ≠ 1 / 4) (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) :
    smoothCircleMultiplier s true ≠ smoothCircleMultiplier s false := fun heq ↦ by
  obtain ⟨k, -, hμ_k⟩ := (smoothCircle_resonance_iff hs).1 heq
  by_cases hk0 : k = 0
  · subst hk0; norm_num at hμ_k; exact hμ4 hμ_k
  · have hk1 : (1 : ℤ) ≤ k ^ 2 := by nlinarith [Int.one_le_abs hk0, sq_abs k]
    have hk_r : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hk1
    linarith

/-- Over a single period $2\pi$, a planar Darboux transform of `smoothComplexCircle` with $\mu > 0$
and $\mu \neq \frac{1}{4}$ closes iff either $c^- = 0$ or $c^+ = 0$. -/
theorem periodic_two_pi_smoothCircleton_iff {μ : ℝ} {s cm cp : ℂ} (hμ : 0 < μ)
    (hμ4 : μ ≠ 1 / 4) (hs : s ^ 2 = 1 - 4 * (μ : ℂ))
    (hβ : ∀ t : ℝ, smoothCircletonBeta s cm cp t ≠ 0) :
    Function.Periodic (fun t ↦ smoothComplexCircle t +
        complexToQuat (smoothCircletonAlpha s cm cp t) *
          (complexToQuat (smoothCircletonBeta s cm cp t))⁻¹) (2 * Real.pi) ↔
      cm = 0 ∨ cp = 0 := by
  set α : ℝ → ℍ[ℝ] := fun t ↦ complexToQuat (smoothCircletonAlpha s cm cp t)
  set β : ℝ → ℍ[ℝ] := fun t ↦ complexToQuat (smoothCircletonBeta s cm cp t)
  set xHat : ℝ → ℍ[ℝ] := fun t ↦ smoothComplexCircle t + α t * (β t)⁻¹
  refine ⟨fun hper ↦ ?_, fun hor t ↦ ?_⟩
  · have hpar := isSmoothCalDParallelOn_smoothComplexCircle hs cm cp
    have hconn := (isSmoothCalDParallelOn_iff_isSmoothConnParallelOn uniqueDiffOn_univ (fun _ ↦ 1) μ
      ((isSmoothPolarisedCurveOn_iff _ _ _).1
        ((isSmoothArcLengthPolarisedOn_iff _ _ _).1
          isSmoothArcLengthPolarisedOn_smoothComplexCircle).1).1).1 hpar
    have hβ_q (t : ℝ) : β t ≠ 0 := fun h0 ↦
      hβ t (complexToQuat_injective (h0.trans (map_zero _).symm))
    obtain ⟨h, hmult_sec⟩ := (periodic_smoothDarboux_iff_exists_multiplier
      periodic_smoothComplexCircle (fun _ ↦ rfl) hconn hβ_q
      (fun t ↦ curveGauge_pair_of_ne_zero (smoothComplexCircle t) (α t) (hβ_q t))).1 hper
    obtain ⟨-, hmult⟩ := (isMultiplierSection_iff _ _ _).1 hmult_sec
    set c : ℂ := (smoothCircletonBeta s cm cp 0)⁻¹ * smoothCircletonBeta s cm cp (2 * Real.pi)
    have hh_eq : h = complexToQuat c := by
      have h1 := congrFun (hmult 0) 1
      simp only [zero_add, curveGauge_apply_one, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, op_smul_eq_mul] at h1
      exact mul_left_cancel₀ (hβ_q 0)
        (by dsimp only [β] at h1 ⊢; rw [← h1]; simp [c, ← map_mul, mul_inv_cancel_left₀ (hβ 0)])
    have hα_mult (t : ℝ) : smoothCircletonAlpha s cm cp (t + 2 * Real.pi) =
        smoothCircletonAlpha s cm cp t * c := by
      have h0 := congrFun (hmult t) 0; have h1 := congrFun (hmult t) 1
      simp only [curveGauge_apply_zero, curveGauge_apply_one, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, op_smul_eq_mul, add_mul, mul_assoc] at h0 h1
      rw [periodic_smoothComplexCircle t, h1] at h0
      exact complexToQuat_injective ((add_right_cancel h0).trans (by rw [hh_eq, ← map_mul]))
    set hm := smoothCircleMultiplier s false; set hp := smoothCircleMultiplier s true
    have hlin_zero (t : ℝ) : cm * (hm - c) + cp * (hp - c) *
        Complex.exp (Complex.I * s * (t : ℂ)) = 0 := by
      have heq := hα_mult t
      rw [smoothCircletonAlpha_def, smoothCircletonAlpha_def, smoothCircleAlpha1_add_two_pi,
        smoothCircleAlpha1_add_two_pi, smoothCircleAlpha1_true_eq_mul] at heq
      have hsub : smoothCircleAlpha1 s false t *
          (cm * (hm - c) + cp * (hp - c) * Complex.exp (Complex.I * s * (t : ℂ))) = 0 := by
        dsimp only [hm, hp]; linear_combination heq
      exact (mul_eq_zero.1 hsub).resolve_left (smoothCircleAlpha1_ne_zero s false t)
    have hd_zero : cp * (hp - c) * (Complex.I * s) = 0 := by
      have hd1 := (hasDerivAt_const (0 : ℝ) (cm * (hm - c))).add
        ((hasDerivAt_cexp_const_mul (Complex.I * s) 0).const_mul (cp * (hp - c)))
      have hd0 := (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall hlin_zero)
      simpa [mul_assoc] using hd1.unique hd0
    have hs_ne : s ≠ 0 := fun hs0 ↦ hμ4 (by
      have h0c : (1 : ℂ) - 4 * (μ : ℂ) = 0 := by simpa [hs0] using hs.symm
      have h1 : (1 : ℝ) - 4 * μ = 0 := by exact_mod_cast h0c
      linarith)
    have hcp_zero : cp * (hp - c) = 0 :=
      (mul_eq_zero.1 hd_zero).resolve_right (mul_ne_zero Complex.I_ne_zero hs_ne)
    have hcm_zero : cm * (hm - c) = 0 := by simpa [hcp_zero] using hlin_zero 0
    by_contra hnot; push Not at hnot
    exact smoothCircleMultiplier_ne_of_pos_ne_quarter hμ hμ4 hs
      ((sub_eq_zero.1 ((mul_eq_zero.1 hcp_zero).resolve_left hnot.2)).trans
        (sub_eq_zero.1 ((mul_eq_zero.1 hcm_zero).resolve_left hnot.1)).symm)
  · have hexp_per : Complex.exp (-Complex.I * ↑(t + 2 * Real.pi)) =
        Complex.exp (-Complex.I * (t : ℂ)) := by
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show -Complex.I * ((t : ℂ) + 2 * ↑Real.pi) =
          -Complex.I * (t : ℂ) - 2 * ↑Real.pi * Complex.I by ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have hmult_ne (pm : Bool) : smoothCircleMultiplier s pm ≠ 0 := by
      rw [smoothCircleMultiplier_def]; exact neg_ne_zero.2 (Complex.exp_ne_zero _)
    dsimp only [xHat, α, β]
    rw [periodic_smoothComplexCircle t, ← complexToQuat_inv, ← complexToQuat_inv, ← map_mul,
      ← map_mul]; congr 2
    rcases hor with rfl | rfl
    · have ha : smoothCircletonAlpha s 0 cp (t + 2 * Real.pi) =
          smoothCircletonAlpha s 0 cp t * smoothCircleMultiplier s true := by
        simp [smoothCircletonAlpha_def, smoothCircleAlpha1_add_two_pi, mul_assoc]
      have hb : smoothCircletonBeta s 0 cp (t + 2 * Real.pi) =
          smoothCircletonBeta s 0 cp t * smoothCircleMultiplier s true := by
        simp only [smoothCircletonBeta_def, hexp_per, smoothCircleAlpha1_add_two_pi]; ring
      rw [ha, hb, mul_inv, mul_comm (smoothCircletonBeta s 0 cp t)⁻¹, ← mul_assoc, mul_assoc _
        (smoothCircleMultiplier s true), mul_inv_cancel₀ (hmult_ne true), mul_one]
    · have ha : smoothCircletonAlpha s cm 0 (t + 2 * Real.pi) =
          smoothCircletonAlpha s cm 0 t * smoothCircleMultiplier s false := by
        simp [smoothCircletonAlpha_def, smoothCircleAlpha1_add_two_pi, mul_assoc]
      have hb : smoothCircletonBeta s cm 0 (t + 2 * Real.pi) =
          smoothCircletonBeta s cm 0 t * smoothCircleMultiplier s false := by
        simp only [smoothCircletonBeta_def, hexp_per, smoothCircleAlpha1_add_two_pi]; ring
      rw [ha, hb, mul_inv, mul_comm (smoothCircletonBeta s cm 0 t)⁻¹, ← mul_assoc, mul_assoc _
        (smoothCircleMultiplier s false), mul_inv_cancel₀ (hmult_ne false), mul_one]

/-- Monodromy of the circle basis modes over an $\ell$-fold cover of $[0, 2\pi]$:
$\alpha_1^\pm(t + 2\pi \ell) = \alpha_1^\pm(t) e^{i \ell \pi} e^{\pm i s \ell \pi}$. -/
theorem smoothCircleAlpha1_add_nat_mul_two_pi (s : ℂ) (pm : Bool) (ℓ : ℕ) (t : ℝ) :
    smoothCircleAlpha1 s pm (t + 2 * Real.pi * (ℓ : ℝ)) =
      smoothCircleAlpha1 s pm t * Complex.exp (Complex.I * (ℓ : ℂ) * (Real.pi : ℂ)) *
        Complex.exp ((if pm then (1 : ℂ) else -1) * Complex.I * s * (ℓ : ℂ) * (Real.pi : ℂ)) := by
  rw [smoothCircleAlpha1_def, smoothCircleAlpha1_def, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; cases pm <;> simp <;> ring

/-- Monodromy multiplier $e^{i\ell\pi} e^{\pm i s \ell \pi}$ over period $2\pi \ell$. -/
def smoothCircleCoverMultiplier (s : ℂ) (ℓ : ℕ) (pm : Bool) : ℂ :=
  Complex.exp (Complex.I * (ℓ : ℂ) * (Real.pi : ℂ)) *
    Complex.exp ((if pm then (1 : ℂ) else -1) * Complex.I * s * (ℓ : ℂ) * (Real.pi : ℂ))
theorem smoothCircleCoverMultiplier_def (s : ℂ) (ℓ : ℕ) (pm : Bool) :
    smoothCircleCoverMultiplier s ℓ pm =
      Complex.exp (Complex.I * (ℓ : ℂ) * (Real.pi : ℂ)) *
        Complex.exp ((if pm then (1 : ℂ) else -1) * Complex.I * s * (ℓ : ℂ) * (Real.pi : ℂ)) := by
  rfl

/-- Over an $\ell$-fold cover, the multipliers of $\alpha_1^\pm$ coincide iff $\ell s \in
\mathbb{Z}$. -/
theorem smoothCircleCoverMultiplier_eq_iff (s : ℂ) (ℓ : ℕ) :
    smoothCircleCoverMultiplier s ℓ true = smoothCircleCoverMultiplier s ℓ false ↔
      ∃ k : ℤ, (ℓ : ℂ) * s = k := by
  rw [smoothCircleCoverMultiplier_def, smoothCircleCoverMultiplier_def,
    mul_right_inj' (Complex.exp_ne_zero _)]
  simp only [Bool.false_eq_true, ↓reduceIte, Complex.exp_eq_exp_iff_exists_int]
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_right_cancel₀ hpi (by linear_combination hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  rw [← hk]; ring

/-- Circleton resonance spectrum: for $\ell \ge 1$, $\mu > 0$, $\mu \neq \frac{1}{4}$, and
$s^2 = 1 - 4\mu$, the $\ell$-fold multipliers coincide iff
$\mu = \frac{\ell^2 - k^2}{4\ell^2}$ for some $0 < k < \ell$. -/
theorem smoothCircleton_resonance_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {μ : ℝ} (hμ : 0 < μ)
    (hμ4 : μ ≠ 1 / 4) {s : ℂ} (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) :
    smoothCircleCoverMultiplier s ℓ true = smoothCircleCoverMultiplier s ℓ false ↔
      ∃ k : ℕ, 0 < k ∧ k < ℓ ∧ μ = ((ℓ : ℝ) ^ 2 - (k : ℝ) ^ 2) / (4 * (ℓ : ℝ) ^ 2) := by
  rw [smoothCircleCoverMultiplier_eq_iff]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.succ_le_iff.1 hℓ)
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨k, _, _, hμ_eq⟩ ↦ ?_⟩
  · have hsq_c : ((ℓ : ℂ) ^ 2) * (1 - 4 * (μ : ℂ)) = (m : ℂ) ^ 2 := by
      rw [← hs, ← mul_pow, hm]
    have hsq_r : (ℓ : ℝ) ^ 2 * (1 - 4 * μ) = (m : ℝ) ^ 2 := by exact_mod_cast hsq_c
    set k : ℕ := m.natAbs
    have hk_sq : (k : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
      simpa using (by exact_mod_cast Int.natAbs_pow_two m : ((k : ℤ) : ℝ) ^ 2 = (m : ℝ) ^ 2)
    rw [← hk_sq] at hsq_r
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hμ4 (by
      rw [hk0] at hsq_r; simp only [CharP.cast_eq_zero, zero_pow two_ne_zero] at hsq_r
      linarith [(mul_eq_zero.1 hsq_r).resolve_left (pow_ne_zero 2 hℓ_pos.ne')])
    have hk_lt : k < ℓ := by
      have hlt_sq : (k : ℝ) ^ 2 < (ℓ : ℝ) ^ 2 := by
        nlinarith [mul_pos (sq_pos_of_pos hℓ_pos) hμ]
      exact_mod_cast (by nlinarith [Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) < (ℓ : ℝ))
    exact ⟨k, hk_pos, hk_lt, by field_simp [hℓ_pos.ne']; linarith⟩
  · have hsq_r : (ℓ : ℝ) ^ 2 * (1 - 4 * μ) = (k : ℝ) ^ 2 := by
      rw [hμ_eq]; field_simp [hℓ_pos.ne']; ring
    have hsq_c : ((ℓ : ℂ) * s) ^ 2 = ((k : ℤ) : ℂ) ^ 2 := by
      rw [mul_pow, hs]; exact_mod_cast hsq_r
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq_c with hk_eq | hk_eq
    · exact ⟨(k : ℤ), hk_eq⟩
    · exact ⟨-(k : ℤ), by simpa using hk_eq⟩

/-- Specialization of `smoothCircleton_resonance_iff` to $0 < \mu < \frac{1}{4}$ and
$s = \sqrt{1 - 4\mu}$. -/
theorem smoothCircleton_resonance_sqrt_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {μ : ℝ} (hμ : 0 < μ)
    (hμ4 : μ < 1 / 4) :
    smoothCircleCoverMultiplier (Real.sqrt (1 - 4 * μ) : ℂ) ℓ true =
        smoothCircleCoverMultiplier (Real.sqrt (1 - 4 * μ) : ℂ) ℓ false ↔
      ∃ k : ℕ, 0 < k ∧ k < ℓ ∧ μ = ((ℓ : ℝ) ^ 2 - (k : ℝ) ^ 2) / (4 * (ℓ : ℝ) ^ 2) :=
  smoothCircleton_resonance_iff hℓ hμ (by linarith)
    (by exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ 1 - 4 * μ))

/-- Explicit planar circleton theorem: for $0 < k < \ell$ and $\tau \in
\mathbb{R}$, with $\mu = \frac{\ell^2 - k^2}{4\ell^2}$ and $s = k / \ell$,
$\hat{x}(t) = \mathrm{complexToQuat}(\mathrm{smoothCircletonCurve}(s, \chi(\mu, s, \tau), t))$
forms a non-trivial smooth arc-length polarised Darboux pair with `smoothComplexCircle` of squared
chord length $\mu^{-1}$, lies in $\mathbb{C} \subseteq \mathbb{H}$, and is $2\pi \ell$-periodic. -/
theorem isSmoothBicycle_and_periodic_smoothCircleton {k ℓ : ℕ} (hk : 0 < k) (hkℓ : k < ℓ)
    (τ : ℝ) :
    let μ : ℝ := ((ℓ : ℝ) ^ 2 - (k : ℝ) ^ 2) / (4 * (ℓ : ℝ) ^ 2)
    let s : ℂ := ((k : ℝ) / (ℓ : ℝ) : ℂ)
    let xHat : ℝ → ℍ[ℝ] :=
      fun t ↦ complexToQuat (smoothCircletonCurve s (smoothCircletonChi μ s τ) t)
    IsSmoothDarbouxPairOn univ (fun _ ↦ 1) μ smoothComplexCircle xHat ∧
      IsSmoothArcLengthPolarisedOn univ (fun _ ↦ 1) xHat ∧
      ¬ IsHyperplaneReflection smoothComplexCircle xHat univ ∧
      (∀ t : ℝ, ‖xHat t - smoothComplexCircle t‖ ^ 2 = μ⁻¹) ∧
      (∀ t : ℝ, xHat t ∈ Set.range complexToQuat) ∧
      Function.Periodic xHat (2 * Real.pi * (ℓ : ℝ)) := by
  intro μ s xHat
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkℓ_r : (k : ℝ) < (ℓ : ℝ) := by exact_mod_cast hkℓ
  have hℓ_r : (0 : ℝ) < (ℓ : ℝ) := hk_r.trans hkℓ_r
  have hμ_pos : 0 < μ := div_pos (by nlinarith) (by positivity)
  have hμ_lt : μ < 1 / 4 := by dsimp only [μ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hs_sqrt : s = (Real.sqrt (1 - 4 * μ) : ℂ) := by
    have h1m4μ : 1 - 4 * μ = ((k : ℝ) / (ℓ : ℝ)) ^ 2 := by
      dsimp only [μ]; field_simp [hℓ_r.ne']; ring
    rw [h1m4μ, Real.sqrt_sq (by positivity)]; dsimp only [s]; push_cast; rfl
  have hs_sq : s ^ 2 = 1 - 4 * (μ : ℂ) := by
    rw [hs_sqrt]; exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ 1 - 4 * μ)
  set chi : ℂ := smoothCircletonChi μ s τ
  have hreg (t : ℝ) : chi * (s + 1) * Complex.exp (Complex.I * s * (t : ℂ)) - (s - 1) ≠ 0 ∧
      smoothCircletonAlpha s 1 chi t ≠ 0 ∧ smoothCircletonBeta s 1 chi t ≠ 0 := by
    simpa only [← hs_sqrt, mul_one] using
      smoothCircleton_global_regular hμ_pos hμ_lt τ one_ne_zero t
  have hxHat_eq (t : ℝ) : xHat t = smoothComplexCircle t +
      complexToQuat (smoothCircletonAlpha s 1 chi t) *
        (complexToQuat (smoothCircletonBeta s 1 chi t))⁻¹ := by
    simpa [xHat, chi, mul_one] using
      (smoothCircleton_darboux_eq_curve s chi one_ne_zero t (hreg t).1).symm
  have hα_ne (t : ℝ) : complexToQuat (smoothCircletonAlpha s 1 chi t) ≠ 0 := fun h0 ↦
    (hreg t).2.1 (complexToQuat_injective (h0.trans (map_zero _).symm))
  have hβ_ne (t : ℝ) : complexToQuat (smoothCircletonBeta s 1 chi t) ≠ 0 := fun h0 ↦
    (hreg t).2.2 (complexToQuat_injective (h0.trans (map_zero _).symm))
  have harc_c := (isSmoothArcLengthPolarisedOn_iff _ _ _).1
    isSmoothArcLengthPolarisedOn_smoothComplexCircle
  have hric := isSmoothRiccatiOn_of_isSmoothCalDParallelOn uniqueDiffOn_univ
    ((isSmoothPolarisedCurveOn_iff _ _ _).1 harc_c.1).1
    (isSmoothCalDParallelOn_smoothComplexCircle hs_sq 1 chi)
    (fun t _ ↦ hβ_ne t) (fun t _ ↦ hxHat_eq t)
  have hpair : IsSmoothDarbouxPairOn univ (fun _ ↦ 1) μ smoothComplexCircle xHat :=
    (isSmoothDarbouxPairOn_iff _ _ _ _ _).2 ⟨harc_c.1, hric, fun t _ ↦ by
      rw [hxHat_eq t, ne_eq, add_eq_left]; exact mul_ne_zero (hα_ne t) (inv_ne_zero (hβ_ne t))⟩
  have h_nontriv : ¬ IsHyperplaneReflection smoothComplexCircle xHat univ := fun hrefl ↦
    not_lt_of_gt hμ_pos (neg_param_of_isHyperplaneReflection_smooth uniqueDiffOn_univ (mem_univ 0)
      hpair isSmoothArcLengthPolarisedOn_smoothComplexCircle hrefl).1
  have h0_norm : ‖xHat 0 - smoothComplexCircle 0‖ ^ 2 = μ⁻¹ := by
    rw [hxHat_eq 0, add_sub_cancel_left]
    refine (smoothCircleton_initial_norm_iff_exists_phase hμ_pos (hreg 0).2.2).2 ⟨τ, ?_⟩
    have hD_ne := smoothCircletonChi_denom_ne_zero hμ_pos hμ_lt hs_sq τ
    have hr_ne : (2 * (Real.sqrt μ : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hμ_pos).ne')
    have hchi_rel : ((2 * (Real.sqrt μ : ℂ)) - Complex.exp (Complex.I * (τ : ℂ)) * (1 + s)) *
        chi = -(2 * (Real.sqrt μ : ℂ)) + Complex.exp (Complex.I * (τ : ℂ)) * (1 - s) := by
      dsimp only [chi]; rw [smoothCircletonChi_def, mul_div_cancel₀ _ hD_ne]
    refine mul_left_cancel₀ hr_ne ?_
    calc (2 * (Real.sqrt μ : ℂ)) * (chi + 1)
        = Complex.exp (Complex.I * (τ : ℂ)) * (1 * (1 - s) + chi * (1 + s)) := by
            linear_combination hchi_rel
      _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hr_ne]
  have hxHat_arc : IsSmoothArcLengthPolarisedOn univ (fun _ ↦ 1) xHat :=
    (smooth_bicycle_iff convex_univ uniqueDiffOn_univ continuousOn_const hpair
      isSmoothArcLengthPolarisedOn_smoothComplexCircle h_nontriv).2
      ⟨0, mem_univ 0, h0_norm, inv_pos.2 hμ_pos⟩
  obtain ⟨-, hnorm_all⟩ := norm_sub_sq_eq_inv_of_smooth_bicycle convex_univ uniqueDiffOn_univ
    hpair isSmoothArcLengthPolarisedOn_smoothComplexCircle h_nontriv hxHat_arc
  refine ⟨hpair, hxHat_arc, h_nontriv, fun t ↦ hnorm_all t (mem_univ t),
    fun t ↦ ⟨smoothCircletonCurve s chi t, rfl⟩, fun t ↦ ?_⟩
  dsimp only [xHat]; congr 1
  have hexp1 : Complex.exp (Complex.I * ↑(t + 2 * Real.pi * (ℓ : ℝ))) =
      Complex.exp (Complex.I * (t : ℂ)) := by
    push_cast
    rw [show Complex.I * ((t : ℂ) + 2 * ↑Real.pi * (ℓ : ℂ)) =
        Complex.I * (t : ℂ) + (ℓ : ℂ) * (2 * ↑Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have hsl : s * (ℓ : ℂ) = (k : ℂ) := by
    dsimp only [s]; push_cast; exact div_mul_cancel₀ (k : ℂ) (Complex.ofReal_ne_zero.2 hℓ_r.ne')
  have hexps : Complex.exp (Complex.I * s * ↑(t + 2 * Real.pi * (ℓ : ℝ))) =
      Complex.exp (Complex.I * s * (t : ℂ)) := by
    push_cast
    rw [show Complex.I * s * ((t : ℂ) + 2 * ↑Real.pi * (ℓ : ℂ)) =
        Complex.I * s * (t : ℂ) + (s * (ℓ : ℂ)) * (2 * ↑Real.pi * Complex.I) by ring,
      hsl, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  simp only [smoothCircletonCurve_def, hexp1, hexps]

/-- Concrete circleton witness for $(k, \ell) = (1, 2)$ and $\tau = \pi$:
$\mu = \frac{3}{16}$, $s = \frac{1}{2}$, and $\hat{x}$ is a non-trivial arc-length polarised planar
Darboux transform of `smoothComplexCircle` of squared chord length $\frac{16}{3}$ that is
$4\pi$-periodic and not $2\pi$-periodic. -/
theorem exists_smoothCircleton_one_two_pi :
    ∃ xHat : ℝ → ℍ[ℝ],
      IsSmoothDarbouxPairOn univ (fun _ ↦ 1) (3 / 16) smoothComplexCircle xHat ∧
        IsSmoothArcLengthPolarisedOn univ (fun _ ↦ 1) xHat ∧
        ¬ IsHyperplaneReflection smoothComplexCircle xHat univ ∧
        (∀ t : ℝ, ‖xHat t - smoothComplexCircle t‖ ^ 2 = 16 / 3) ∧
        (∀ t : ℝ, xHat t ∈ Set.range complexToQuat) ∧
        Function.Periodic xHat (4 * Real.pi) ∧
        ¬ Function.Periodic xHat (2 * Real.pi) := by
  have hmain := isSmoothBicycle_and_periodic_smoothCircleton (k := 1) (ℓ := 2)
    (by decide) (by decide) Real.pi
  dsimp only at hmain
  have hμ : (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) / (4 * ((2 : ℕ) : ℝ) ^ 2) = 3 / 16 := by
    norm_num
  have hs : (((1 : ℕ) : ℝ) : ℂ) / (((2 : ℕ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hper4 : 2 * Real.pi * ((2 : ℕ) : ℝ) = 4 * Real.pi := by push_cast; ring
  rw [hμ, hs, hper4] at hmain
  set chi : ℂ := smoothCircletonChi (3 / 16) (1 / 2) Real.pi
  set xHat : ℝ → ℍ[ℝ] := fun t ↦ complexToQuat (smoothCircletonCurve (1 / 2) chi t)
  refine ⟨xHat, hmain.1, hmain.2.1, hmain.2.2.1, fun t ↦ ?_, hmain.2.2.2.2.1, hmain.2.2.2.2.2,
    fun hper2 ↦ ?_⟩
  · have h := hmain.2.2.2.1 t; norm_num at h ⊢; exact h
  · have hs_sq : (1 / 2 : ℂ) ^ 2 = 1 - 4 * ((3 / 16 : ℝ) : ℂ) := by norm_num
    have hsqrt : (Real.sqrt (1 - 4 * (3 / 16 : ℝ)) : ℂ) = (1 / 2 : ℂ) := by
      rw [show (1 : ℝ) - 4 * (3 / 16) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      norm_num
    have hreg (t : ℝ) := smoothCircleton_global_regular (μ := 3 / 16) (by norm_num) (by norm_num)
      Real.pi (cm := 1) one_ne_zero t
    dsimp only at hreg; simp only [hsqrt, mul_one] at hreg
    have hxHat_eq : xHat = fun t ↦ smoothComplexCircle t +
        complexToQuat (smoothCircletonAlpha (1 / 2) 1 chi t) *
          (complexToQuat (smoothCircletonBeta (1 / 2) 1 chi t))⁻¹ := funext fun t ↦ by
      simpa [xHat, chi, mul_one] using
        (smoothCircleton_darboux_eq_curve (1 / 2) chi one_ne_zero t (hreg t).1).symm
    rw [hxHat_eq] at hper2
    exact ((periodic_two_pi_smoothCircleton_iff (μ := 3 / 16) (by norm_num) (by norm_num)
      hs_sq (fun t ↦ (hreg t).2.2)).1 hper2).elim one_ne_zero
      (smoothCircletonChi_ne_zero (by norm_num) (by norm_num) hs_sq Real.pi)

end Papers.arxiv_2307_02649
