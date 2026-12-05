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

public import Papers.arxiv_2307_02649.DiscreteBicycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Discrete Planar Circletons and Multi-Cover Resonance Spectrum

Closed-form planar discrete bicycle transformations of the discrete circle, initial-condition phase
dichotomy, global regularity, and bidirectional $\ell$-fold resonance periodicity of discrete
circletons under standard Lean axioms, formalizing Example 3.14 in §3.4 of Cho, Leschke, and
Ogata, *Periodic discrete Darboux transforms*
(`arXiv:2307.02649v1`, lines 1388–1481).

## Main declarations

- `discCircletonA`, `discCircletonB`, `isDiscCalDParallelInt_discComplexCircle`.
- `discCircletonChi`, `discCircleton_init_norm_sq_iff`, `discCircleton_init_eq_iff_exists_phase`,
  `discCircleton_den_eq_zero_imp_mu`, `discCircleton_cp_eq_chi_of_mu_ne`,
  `discCircleton_cp_eq_chi_or_cm_eq_zero`, `discCircletonCurve`,
  `discComplexCircle_add_discCircleton_eq_curve`, `discCircletonA_and_B_ne_zero`,
  `discCircletonCurve_isDiscreteBicycle`.
- `discCircleton_resonance_iff`, `discCircleton_resonance_proj_periodic`,
  `discCircleton_resonance_periodic`, `discCircleton_closed_bicycle`,
  `discCircleton_M15_k1_l2_closed_bicycle`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`), §3.4:
`\label{exam:disc2}`, and `\label{fig:discB3}`
(lines 1388–1481).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_02649
open Complex MulOpposite Set
open SimpleGraph (intLineGraph)
open scoped LinearAlgebra.Projectivization Quaternion Real RealInnerProductSpace RightActions

/-- Complex mode combination $a_n = c^- a_{1,n}^- + c^+ a_{1,n}^+$ for planar Darboux transforms of
`discComplexCircle M`. -/
def discCircletonA (M : ℕ) (s cm cp : ℂ) (n : ℤ) : ℂ :=
  cm * discCircleA1 M (-s) n + cp * discCircleA1 M s n
theorem discCircletonA_def (M : ℕ) (s cm cp : ℂ) (n : ℤ) :
    discCircletonA M s cm cp n = cm * discCircleA1 M (-s) n + cp * discCircleA1 M s n := by rfl

/-- Companion complex sequence $b_n = -\frac{1}{2}\omega_M^{-n}(c^-(1 - s)a_{1,n}^- +
c^+(1 + s)a_{1,n}^+)$ for `discCircletonA`. -/
def discCircletonB (M : ℕ) (s cm cp : ℂ) (n : ℤ) : ℂ :=
  -(2⁻¹ : ℂ) * discCircleRoot M ^ (-n) *
    (cm * (1 - s) * discCircleA1 M (-s) n + cp * (1 + s) * discCircleA1 M s n)
theorem discCircletonB_def (M : ℕ) (s cm cp : ℂ) (n : ℤ) :
    discCircletonB M s cm cp n = -(2⁻¹ : ℂ) * discCircleRoot M ^ (-n) *
      (cm * (1 - s) * discCircleA1 M (-s) n + cp * (1 + s) * discCircleA1 M s n) := by rfl

/-- For $M \ge 2$, $s^2 = 1 - 4\mu$, and $\mu \neq m_M$, `(discCircletonA, discCircletonB)` defines
a $\mathcal{D}^\mu$-parallel lift along `discComplexCircle M`. -/
theorem isDiscCalDParallelInt_discComplexCircle {M : ℕ} (hM : 2 ≤ M) {μ : ℝ} {s : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) (hnondeg : μ ≠ discCircleWeight M) (cm cp : ℂ) :
    IsDiscCalDParallelInt (fun _ _ ↦ discCircleWeight M) μ (discComplexCircle M)
      (fun n ↦ complexToQuat (discCircletonA M s cm cp n))
      (fun n ↦ complexToQuat (discCircletonB M s cm cp n)) := by
  have hs_neg : (-s) ^ 2 = 1 - 4 * (μ : ℂ) := by simpa using hs
  rw [discCalDParallelInt_iff_secondOrderRec
    (isDiscreteArcLengthPolarised_discComplexCircle hM).isDiscretePolarisedCurve,
    discComplexCircle_secondOrderRec_iff hM]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · set ω := discCircleRoot M; have hω : ω ≠ 0 := discCircleRoot_ne_zero M
    have h1mω : 1 - ω ≠ 0 := sub_ne_zero.2 (discCircleRoot_ne_one hM).symm
    obtain ⟨hdp, _⟩ := discCircleA1_rec_and_diff M hs hnondeg n
    obtain ⟨hdm, _⟩ := discCircleA1_rec_and_diff M hs_neg hnondeg n
    have hdx : discDiff (discComplexCircle M) n (n + 1) = complexToQuat (ω ^ n * (1 - ω)) := by
      rw [discDiff_apply, discComplexCircle_def, discComplexCircle_def, zpow_add_one₀ hω,
        ← map_sub]; congr 1; ring
    have hda : discDiff (fun k ↦ complexToQuat (discCircletonA M s cm cp k)) n (n + 1) =
        complexToQuat (cm * discDiff (discCircleA1 M (-s)) n (n + 1) +
          cp * discDiff (discCircleA1 M s) n (n + 1)) := by
      rw [discDiff_apply, ← map_sub]; congr 1; simp only [discCircletonA_def, discDiff_apply]; ring
    rw [hdx, hda, neg_mul, ← complexToQuat_inv, ← map_mul, ← map_neg, complexToQuat_inj,
      hdm, hdp, discCircletonB_def, show discCircleRoot M = ω from rfl, zpow_neg]
    have hωn : ω ^ n ≠ 0 := zpow_ne_zero n hω
    field_simp [hωn, h1mω]; ring
  · simp only [discCircletonA_def]
    linear_combination cm * (discCircleA1_rec_and_diff M hs_neg hnondeg n).2 +
      cp * (discCircleA1_rec_and_diff M hs hnondeg n).2

/-- Initial-condition ratio $\chi(\mu, s, \tau) =
\frac{-2\sqrt{\mu} + e^{i\tau}(1 - s)}{2\sqrt{\mu} - e^{i\tau}(1 + s)}$ for planar discrete
bicycle transforms of the circle. -/
def discCircletonChi (μ : ℝ) (s : ℂ) (τ : ℝ) : ℂ :=
  (-(2 * Real.sqrt μ : ℂ) + Complex.exp (Complex.I * τ) * (1 - s)) /
    ((2 * Real.sqrt μ : ℂ) - Complex.exp (Complex.I * τ) * (1 + s))
theorem discCircletonChi_def (μ : ℝ) (s : ℂ) (τ : ℝ) :
    discCircletonChi μ s τ =
      (-(2 * Real.sqrt μ : ℂ) + Complex.exp (Complex.I * τ) * (1 - s)) /
        ((2 * Real.sqrt μ : ℂ) - Complex.exp (Complex.I * τ) * (1 + s)) := by rfl

/-- Initial norm condition $\|a_0 b_0^{-1}\|^2 = \mu^{-1}$ at $n = 0$ is equivalent to
$\|c^- + c^+\|^2 = (4\mu)^{-1} \|c^-(1 - s) + c^+(1 + s)\|^2$. -/
theorem discCircleton_init_norm_sq_iff (M : ℕ) {μ : ℝ} (hμ : 0 < μ) (s cm cp : ℂ)
    (hb0 : discCircletonB M s cm cp 0 ≠ 0) :
    ‖complexToQuat (discCircletonA M s cm cp 0) *
        (complexToQuat (discCircletonB M s cm cp 0))⁻¹‖ ^ 2 = μ⁻¹ ↔
      ‖cm + cp‖ ^ 2 = (4 * μ)⁻¹ * ‖cm * (1 - s) + cp * (1 + s)‖ ^ 2 := by
  have ha0 : discCircletonA M s cm cp 0 = cm + cp := by simp [discCircletonA_def, discCircleA1_def]
  have hb0_eq : discCircletonB M s cm cp 0 = -(2⁻¹ : ℂ) * (cm * (1 - s) + cp * (1 + s)) := by
    simp [discCircletonB_def, discCircleA1_def]
  have hw_ne : ‖cm * (1 - s) + cp * (1 + s)‖ ≠ 0 :=
    norm_ne_zero_iff.2 fun hz ↦ hb0 (by simp [hb0_eq, hz])
  rw [norm_mul, ← complexToQuat_inv, norm_complexToQuat, norm_complexToQuat, norm_inv, ha0,
    hb0_eq, norm_mul, norm_neg, norm_inv, Complex.norm_ofNat]
  constructor <;> intro h <;> field_simp [hμ.ne', hw_ne] at h ⊢ <;> linarith

/-- Phase characterization of the $n = 0$ bicycle norm equation: for $\mu > 0$ and $b_0 \neq 0$,
$\|c^- + c^+\|^2 = (4\mu)^{-1} \|c^-(1 - s) + c^+(1 + s)\|^2$ holds iff
$c^- + c^+ = \frac{e^{i\tau}}{2\sqrt{\mu}}(c^-(1 - s) + c^+(1 + s))$ for some $\tau \in
\mathbb{R}$. -/
theorem discCircleton_init_eq_iff_exists_phase {M : ℕ} {μ : ℝ} (hμ : 0 < μ) {s cm cp : ℂ}
    (hb0 : discCircletonB M s cm cp 0 ≠ 0) :
    ‖cm + cp‖ ^ 2 = (4 * μ)⁻¹ * ‖cm * (1 - s) + cp * (1 + s)‖ ^ 2 ↔
      ∃ τ : ℝ, cm + cp =
        (Complex.exp (Complex.I * τ) / (2 * Real.sqrt μ)) *
          (cm * (1 - s) + cp * (1 + s)) := by
  set W : ℂ := cm * (1 - s) + cp * (1 + s)
  have hW_ne : W ≠ 0 := fun hz ↦ hb0 (by simp [discCircletonB_def, discCircleA1_def, W, hz])
  have hsqrt_pos : 0 < 2 * Real.sqrt μ := by positivity
  have hsqrt_c : (2 * Real.sqrt μ : ℂ) ≠ 0 := by
    rw [show (2 * Real.sqrt μ : ℂ) = ((2 * Real.sqrt μ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 hsqrt_pos.ne'
  constructor
  · intro hsq
    set u : ℂ := ((2 * Real.sqrt μ : ℝ) : ℂ) * (cm + cp) / W
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      have hW_sq : ‖W‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 hW_ne)).ne'
      rw [norm_div, norm_mul, Complex.norm_of_nonneg hsqrt_pos.le, div_pow, mul_pow, hsq,
        mul_pow, Real.sq_sqrt hμ.le]
      field_simp [hμ.ne', hW_sq]; ring
    have hu_norm : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
    refine ⟨Complex.arg u, ?_⟩
    have hu_exp : Complex.exp (Complex.I * (Complex.arg u : ℂ)) = u := by
      have harg := Complex.norm_mul_exp_arg_mul_I u
      rwa [hu_norm, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at harg
    rw [hu_exp]; dsimp only [u]
    have hsq_ne : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hμ).ne'
    rw [show ((2 * Real.sqrt μ : ℝ) : ℂ) = (2 * Real.sqrt μ : ℂ) by push_cast; rfl]
    field_simp [hW_ne, hsq_ne]
  · rintro ⟨τ, hτ⟩
    rw [hτ, norm_mul, norm_div, Complex.norm_exp_I_mul_ofReal,
      show (2 : ℂ) * (Real.sqrt μ : ℂ) = ((2 * Real.sqrt μ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg hsqrt_pos.le, mul_pow, div_pow, one_pow, mul_pow,
      Real.sq_sqrt hμ.le, one_div]; ring

/-- Vanishing of the denominator $2\sqrt{\mu} - e^{i\tau}(1 + s) = 0$ under $s^2 = 1 - 4\mu$ and
$\mu > 0$ forces $\mu = (4\cos^2\tau)^{-1}$. -/
theorem discCircleton_den_eq_zero_imp_mu {μ : ℝ} (hμ : 0 < μ) {s : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) {τ : ℝ}
    (hden : (2 * Real.sqrt μ : ℂ) - Complex.exp (Complex.I * τ) * (1 + s) = 0) :
    μ = (4 * Real.cos τ ^ 2)⁻¹ := by
  set r : ℂ := (2 * Real.sqrt μ : ℂ)
  have hr_ne : r ≠ 0 := by
    rw [show r = ((2 * Real.sqrt μ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have hr_sq : r ^ 2 = 4 * (μ : ℂ) := by
    dsimp only [r]; rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hμ.le]; norm_num
  have he_pos : Complex.exp (Complex.I * τ) * (1 + s) = r := (sub_eq_zero.1 hden).symm
  have he_inv : Complex.exp (Complex.I * τ) * Complex.exp (-(Complex.I * τ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h1ps : 1 + s = r * Complex.exp (-(Complex.I * τ)) := by
    linear_combination Complex.exp (-(Complex.I * τ)) * he_pos - (1 + s) * he_inv
  have hprod : r * Complex.exp (-(Complex.I * τ)) * (1 - s) = r ^ 2 := by
    rw [← h1ps]; linear_combination -hs - hr_sq
  have h1ms : 1 - s = r * Complex.exp (Complex.I * τ) := by
    refine mul_left_cancel₀ hr_ne ?_
    linear_combination Complex.exp (Complex.I * τ) * hprod - (r * (1 - s)) * he_inv
  have hsum : (2 : ℂ) = r * ((2 * Real.cos τ : ℝ) : ℂ) := by
    have hcos : Complex.exp (Complex.I * τ) + Complex.exp (-(Complex.I * τ)) =
        ((2 * Real.cos τ : ℝ) : ℂ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I,
        show -((τ : ℂ) * Complex.I) = -(τ : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
      push_cast; ring
    calc (2 : ℂ) = (1 + s) + (1 - s) := by ring
      _ = r * (Complex.exp (Complex.I * τ) + Complex.exp (-(Complex.I * τ))) := by
          rw [h1ps, h1ms]; ring
      _ = r * ((2 * Real.cos τ : ℝ) : ℂ) := by rw [hcos]
  have hreal : (1 : ℝ) = 2 * Real.sqrt μ * Real.cos τ := by
    have hsum_r : (2 : ℝ) = 2 * Real.sqrt μ * (2 * Real.cos τ) :=
      Complex.ofReal_inj.1 (by simpa [r] using hsum)
    linarith
  have hsq : 4 * μ * Real.cos τ ^ 2 = 1 := by
    calc 4 * μ * Real.cos τ ^ 2
        = (2 * Real.sqrt μ) ^ 2 * Real.cos τ ^ 2 := by rw [mul_pow, Real.sq_sqrt hμ.le]; ring
      _ = (2 * Real.sqrt μ * Real.cos τ) ^ 2 := by ring
      _ = 1 := by rw [← hreal]; norm_num
  exact eq_inv_of_mul_eq_one_left (by linarith)

/-- Whenever $\mu \neq (4\cos^2\tau)^{-1}$, the phase equation at $n = 0$ uniquely expresses
$c^+ = \chi(\mu, s, \tau)\,c^-$. -/
theorem discCircleton_cp_eq_chi_of_mu_ne {μ : ℝ} (hμ : 0 < μ) {s cm cp : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) {τ : ℝ} (hμ_cos : μ ≠ (4 * Real.cos τ ^ 2)⁻¹)
    (hinit : cm + cp =
      (Complex.exp (Complex.I * τ) / (2 * Real.sqrt μ)) * (cm * (1 - s) + cp * (1 + s))) :
    cp = discCircletonChi μ s τ * cm := by
  have hden : (2 * Real.sqrt μ : ℂ) - Complex.exp (Complex.I * τ) * (1 + s) ≠ 0 :=
    fun hz ↦ hμ_cos (discCircleton_den_eq_zero_imp_mu hμ hs hz)
  have hsqrt_c : (2 * Real.sqrt μ : ℂ) ≠ 0 := by
    rw [show (2 * Real.sqrt μ : ℂ) = ((2 * Real.sqrt μ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have hmul : (2 * Real.sqrt μ : ℂ) * (cm + cp) =
      Complex.exp (Complex.I * τ) * (cm * (1 - s) + cp * (1 + s)) := by
    rw [hinit, ← mul_assoc, mul_div_cancel₀ _ hsqrt_c]
  rw [discCircletonChi_def, div_mul_eq_mul_div]
  exact eq_div_of_mul_eq hden (by linear_combination hmul)

/-- Dichotomy for the $n = 0$ bicycle phase equation when $s \neq 0$: either
$c^+ = \chi(\mu, s, \tau)\,c^-$ or $\mu = (4\cos^2\tau)^{-1}$ and $c^- = 0$. -/
theorem discCircleton_cp_eq_chi_or_cm_eq_zero {μ : ℝ} (hμ : 0 < μ) {s cm cp : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) (hs_ne : s ≠ 0) {τ : ℝ}
    (hinit : cm + cp =
      (Complex.exp (Complex.I * τ) / (2 * Real.sqrt μ)) * (cm * (1 - s) + cp * (1 + s))) :
    cp = discCircletonChi μ s τ * cm ∨ (μ = (4 * Real.cos τ ^ 2)⁻¹ ∧ cm = 0) := by
  have hsqrt_c : (2 * Real.sqrt μ : ℂ) ≠ 0 := by
    rw [show (2 * Real.sqrt μ : ℂ) = ((2 * Real.sqrt μ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have hmul : (2 * Real.sqrt μ : ℂ) * (cm + cp) =
      Complex.exp (Complex.I * τ) * (cm * (1 - s) + cp * (1 + s)) := by
    rw [hinit, ← mul_assoc, mul_div_cancel₀ _ hsqrt_c]
  by_cases hden : (2 * Real.sqrt μ : ℂ) - Complex.exp (Complex.I * τ) * (1 + s) = 0
  · refine Or.inr ⟨discCircleton_den_eq_zero_imp_mu hμ hs hden, ?_⟩
    have hcm_eq : (-2 * s * Complex.exp (Complex.I * τ)) * cm = 0 := by
      linear_combination (cm + cp) * hden - hmul
    exact (mul_eq_zero.1 hcm_eq).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hs_ne) (Complex.exp_ne_zero _))
  · rw [discCircletonChi_def, div_mul_eq_mul_div]
    exact Or.inl (eq_div_of_mul_eq hden (by linear_combination hmul))

/-- Closed-form planar discrete bicycle curve of the discrete circle. -/
def discCircletonCurve (M : ℕ) (s chi : ℂ) (n : ℤ) : ℂ :=
  -(discCircleRoot M ^ n *
      (chi * (1 - s) * (discCircleRoot M * (1 + s) + (1 - s)) ^ n +
        (1 + s) * (discCircleRoot M * (1 - s) + (1 + s)) ^ n)) /
    (chi * (1 + s) * (discCircleRoot M * (1 + s) + (1 - s)) ^ n +
      (1 - s) * (discCircleRoot M * (1 - s) + (1 + s)) ^ n)
theorem discCircletonCurve_def (M : ℕ) (s chi : ℂ) (n : ℤ) :
    discCircletonCurve M s chi n =
      -(discCircleRoot M ^ n *
          (chi * (1 - s) * (discCircleRoot M * (1 + s) + (1 - s)) ^ n +
             (1 + s) * (discCircleRoot M * (1 - s) + (1 + s)) ^ n)) /
        (chi * (1 + s) * (discCircleRoot M * (1 + s) + (1 - s)) ^ n +
          (1 - s) * (discCircleRoot M * (1 - s) + (1 + s)) ^ n) := by rfl

/-- Closed-form identity $x_n + a_n b_n^{-1} = \hat{x}_n$ for $c^+ = \chi c^-$ with $c^- \neq 0$
and $b_n \neq 0$. -/
theorem discComplexCircle_add_discCircleton_eq_curve (M : ℕ) (s cm chi : ℂ) (n : ℤ)
    (hcm : cm ≠ 0) (hb : discCircletonB M s cm (chi * cm) n ≠ 0) :
    discComplexCircle M n +
        complexToQuat (discCircletonA M s cm (chi * cm) n) *
          (complexToQuat (discCircletonB M s cm (chi * cm) n))⁻¹ =
      complexToQuat (discCircletonCurve M s chi n) := by
  set ω := discCircleRoot M; set Pp := (ω * (1 + s) + (1 - s)) ^ n
  set Pm := (ω * (1 - s) + (1 + s)) ^ n
  set Den := chi * (1 + s) * Pp + (1 - s) * Pm
  have hωn : ω ^ n ≠ 0 := zpow_ne_zero n (discCircleRoot_ne_zero M)
  have h2n : (2⁻¹ : ℂ) ^ n ≠ 0 := zpow_ne_zero n (inv_ne_zero two_ne_zero)
  have ha1p : discCircleA1 M s n = (2⁻¹ : ℂ) ^ n * Pp := by
    rw [discCircleA1_def, discCircleBase1_def, mul_zpow]
  have ha1m : discCircleA1 M (-s) n = (2⁻¹ : ℂ) ^ n * Pm := by
    rw [discCircleA1_def, discCircleBase1_def, mul_zpow]; congr 2; ring
  have hb_fac : discCircletonB M s cm (chi * cm) n =
      -(2⁻¹ : ℂ) * (ω ^ n)⁻¹ * cm * (2⁻¹ : ℂ) ^ n * Den := by
    rw [discCircletonB_def, show discCircleRoot M = ω from rfl, zpow_neg, ha1p, ha1m]
    dsimp only [Den]; ring
  have hden : Den ≠ 0 := fun hz ↦ hb (by rw [hb_fac, hz, mul_zero])
  rw [discComplexCircle_def, ← complexToQuat_inv, ← map_mul, ← map_add, complexToQuat_inj,
    discCircletonA_def, discCircletonCurve_def, show discCircleRoot M = ω from rfl,
    show (ω * (1 + s) + (1 - s)) ^ n = Pp from rfl,
    show (ω * (1 - s) + (1 + s)) ^ n = Pm from rfl,
    show chi * (1 + s) * Pp + (1 - s) * Pm = Den from rfl, hb_fac, ha1p, ha1m]
  field_simp [hden, hcm, hωn, h2n]; dsimp only [Den]; ring

private lemma norm_discCircletonChi_and_den {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 1 / 4)
    (τ : ℝ) :
    let sr : ℝ := Real.sqrt (1 - 4 * μ)
    let s : ℂ := (sr : ℂ)
    (2 * Real.sqrt μ : ℂ) - Complex.exp (Complex.I * τ) * (1 + s) ≠ 0 ∧
      ‖discCircletonChi μ s τ‖ = 2 * Real.sqrt μ / (1 + sr) ∧
      ‖discCircletonChi μ s τ‖ < 1 ∧
      ‖1 - s‖ < ‖discCircletonChi μ s τ * (1 + s)‖ := by
  intro sr s
  have hsr_pos : 0 < sr := Real.sqrt_pos_of_pos (by linarith)
  have hsr_sq : sr ^ 2 = 1 - 4 * μ := Real.sq_sqrt (by linarith)
  have hsr_lt : sr < 1 := by nlinarith
  have h1psr_pos : 0 < 1 + sr := by linarith
  have h2sqrt_lt : 2 * Real.sqrt μ < 1 := by
    have : (2 * Real.sqrt μ) ^ 2 < 1 ^ 2 := by rw [mul_pow, Real.sq_sqrt hμ_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg μ]
  set D : ℂ := (2 * Real.sqrt μ : ℂ) - Complex.exp (Complex.I * τ) * (1 + s)
  have hD_ne : D ≠ 0 := fun hz ↦ by
    have heq := congrArg norm (sub_eq_zero.1 hz)
    rw [show (2 * Real.sqrt μ : ℂ) = ((2 * Real.sqrt μ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity), norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      show 1 + s = ((1 + sr : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h1psr_pos.le] at heq
    linarith
  have hnum_fac : (-(2 * Real.sqrt μ : ℂ) + Complex.exp (Complex.I * τ) * (1 - s)) * (1 + s) =
      (2 * Real.sqrt μ : ℂ) * Complex.exp (Complex.I * τ) * star D := by
    have hstar_real (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_ofReal]
    have hstarD : star D = (2 * Real.sqrt μ : ℂ) - Complex.exp (-(Complex.I * τ)) * (1 + s) := by
      dsimp only [D, s]
      rw [star_sub, show (2 * Real.sqrt μ : ℂ) = ((2 * Real.sqrt μ : ℝ) : ℂ) by push_cast; rfl,
        hstar_real, star_mul, star_add, star_one, hstar_real, ← starRingEnd_apply,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]; ring
    have he_inv : Complex.exp (Complex.I * τ) * Complex.exp (-(Complex.I * τ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hs_prod : (1 - s) * (1 + s) = (2 * Real.sqrt μ : ℂ) ^ 2 := by
      dsimp only [s]
      rw [show (1 - (sr : ℂ)) * (1 + (sr : ℂ)) = 1 - (sr : ℂ) ^ 2 by ring, ← Complex.ofReal_pow,
        hsr_sq, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hμ_pos.le]; push_cast; ring
    rw [hstarD]
    linear_combination Complex.exp (Complex.I * τ) * hs_prod +
      ((2 * Real.sqrt μ : ℂ) * (1 + s)) * he_inv
  have hchi_prod_norm : ‖discCircletonChi μ s τ * (1 + s)‖ = 2 * Real.sqrt μ := by
    rw [discCircletonChi_def,
      show (2 * Real.sqrt μ : ℂ) - Complex.exp (Complex.I * τ) * (1 + s) = D from rfl,
      div_mul_eq_mul_div, hnum_fac, norm_div, norm_mul, norm_mul, norm_star,
      Complex.norm_exp_I_mul_ofReal, mul_one,
      show (2 * Real.sqrt μ : ℂ) = ((2 * Real.sqrt μ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity), mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hD_ne)]
  have h1ps_norm : ‖1 + s‖ = 1 + sr := by
    rw [show 1 + s = ((1 + sr : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg h1psr_pos.le]
  have hchi_norm : ‖discCircletonChi μ s τ‖ = 2 * Real.sqrt μ / (1 + sr) := by
    rw [norm_mul, h1ps_norm] at hchi_prod_norm
    exact eq_div_of_mul_eq h1psr_pos.ne' hchi_prod_norm
  refine ⟨hD_ne, hchi_norm, by rw [hchi_norm, div_lt_one h1psr_pos]; linarith, ?_⟩
  rw [hchi_prod_norm, show 1 - s = ((1 - sr : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by linarith)]
  have hdiff_sq : (2 * Real.sqrt μ) ^ 2 - (1 - sr) ^ 2 = 2 * sr * (1 - sr) := by
    rw [mul_pow, Real.sq_sqrt hμ_pos.le]; linear_combination hsr_sq
  nlinarith [Real.sqrt_nonneg μ]

/-- Global non-vanishing of `discCircletonA` and `discCircletonB` across all $n \in \mathbb{Z}$
for $M \ge 3$, $0 < \mu < 1/4$, real $s = \sqrt{1 - 4\mu}$, $c^- \neq 0$, and
$c^+ = \chi(\mu, s, \tau)\,c^-$. -/
theorem discCircletonA_and_B_ne_zero {M : ℕ} (hM : 3 ≤ M) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ_lt : μ < 1 / 4) (τ : ℝ) {cm : ℂ} (hcm : cm ≠ 0) :
    let s : ℂ := (Real.sqrt (1 - 4 * μ) : ℂ)
    let cp : ℂ := discCircletonChi μ s τ * cm
    ∀ n : ℤ, discCircletonA M s cm cp n ≠ 0 ∧ discCircletonB M s cm cp n ≠ 0 := by
  intro s cp n
  set sr : ℝ := Real.sqrt (1 - 4 * μ); set α : ℝ := Real.pi / M
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt : α < Real.pi / 2 := by
    have : α ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hM)
    linarith [Real.pi_pos]
  have htanα_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  set β : ℝ := Real.arctan (Real.tan α * sr)
  have hsr_tan : (Real.tan α)⁻¹ * Real.tan β = sr := by
    rw [Real.tan_arctan, inv_mul_cancel_left₀ htanα_pos.ne']
  obtain ⟨hb1p, hb1m, hratio⟩ := discCircleBase1_ratio_eq_exp hM (Real.cos_arctan_pos _).ne'
  rw [hsr_tan] at hb1p hb1m hratio
  set q : ℂ := discCircleA1 M s n / discCircleA1 M (-s) n
  have ha1m_ne : discCircleA1 M (-s) n ≠ 0 := by
    rw [discCircleA1_def]; exact zpow_ne_zero n hb1m
  have ha1p_eq : discCircleA1 M s n = q * discCircleA1 M (-s) n :=
    (div_mul_cancel₀ _ ha1m_ne).symm
  have hq_norm : ‖q‖ = 1 := by
    rw [show q = (discCircleBase1 M s / discCircleBase1 M (-s)) ^ n by
        simp [q, discCircleA1_def, div_zpow],
      hratio, norm_zpow, show 2 * Complex.I * (β : ℂ) = ((2 * β : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_zpow]
  obtain ⟨_, _, hchi_lt, hchi_gt⟩ := norm_discCircletonChi_and_den hμ_pos hμ_lt τ
  refine ⟨?_, ?_⟩
  · rw [discCircletonA_def, ha1p_eq, show cm * discCircleA1 M (-s) n +
      cp * (q * discCircleA1 M (-s) n) =
      cm * discCircleA1 M (-s) n * (1 + discCircletonChi μ s τ * q) by dsimp [cp]; ring]
    refine mul_ne_zero (mul_ne_zero hcm ha1m_ne) fun hz ↦ ?_
    have hnorm1 : ‖discCircletonChi μ s τ * q‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right hz, norm_neg, norm_one]
    rw [norm_mul, hq_norm, mul_one] at hnorm1; linarith
  · rw [discCircletonB_def, ha1p_eq, show -(2⁻¹ : ℂ) * discCircleRoot M ^ (-n) *
      (cm * (1 - s) * discCircleA1 M (-s) n + cp * (1 + s) * (q * discCircleA1 M (-s) n)) =
      (-(2⁻¹ : ℂ) * discCircleRoot M ^ (-n) * (cm * discCircleA1 M (-s) n)) *
        ((1 - s) + discCircletonChi μ s τ * (1 + s) * q) by dsimp [cp]; ring]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero two_ne_zero))
      (zpow_ne_zero (-n) (discCircleRoot_ne_zero M))) (mul_ne_zero hcm ha1m_ne)) fun hz ↦ ?_
    have hnorm_eq : ‖discCircletonChi μ s τ * (1 + s) * q‖ = ‖1 - s‖ := by
      rw [eq_neg_of_add_eq_zero_right hz, norm_neg]
    rw [norm_mul, hq_norm, mul_one] at hnorm_eq; linarith

private lemma not_isHyperplaneReflection_discComplexCircle {M : ℕ} (hM : 3 ≤ M) {μ : ℝ}
    (hμ_pos : 0 < μ) (hμ_lt : μ < 1 / 4) {xHat : ℤ → ℍ[ℝ]}
    (hxHat_arc : IsDiscreteArcLengthPolarised intLineGraph (fun _ _ ↦ discCircleWeight M) xHat)
    (hnorm : ∀ n, ‖xHat n - discComplexCircle M n‖ ^ 2 = μ⁻¹)
    (hplanar : ∀ n, xHat n ∈ Set.range complexToQuat) :
    ¬ IsHyperplaneReflection (discComplexCircle M) xHat univ := by
  intro hrefl_raw
  rcases isHyperplaneReflection_iff.1 hrefl_raw with ⟨u, h, hu_norm, hrefl⟩
  set x := discComplexCircle M
  set c : ℤ → ℝ := fun n ↦ -(2 * (⟪x n, u⟫ - h))
  have hT (n : ℤ) : xHat n - x n = c n • u := by
    dsimp only [c]; rw [hrefl n (mem_univ n), neg_smul]; abel
  have hc_sq (n : ℤ) : c n ^ 2 = μ⁻¹ := by
    have hn := hnorm n; rwa [hT n, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs] at hn
  have hc_succ (n : ℤ) : c (n + 1) = c n := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hc_sq (n + 1)).trans (hc_sq n).symm) with heq | hneg
    · exact heq
    · exfalso
      have hsum : (2 : ℝ) • (xHat n - x n) = discDiff xHat n (n + 1) - discDiff x n (n + 1) := by
        rw [discDiff_apply, discDiff_apply, show xHat n - xHat (n + 1) - (x n - x (n + 1)) =
          (xHat n - x n) - (xHat (n + 1) - x (n + 1)) by abel, hT n, hT (n + 1), hneg,
          neg_smul (c n) u, sub_neg_eq_add, ← two_smul ℝ]
      have htri : 2 * ‖xHat n - x n‖ ≤
          ‖discDiff xHat n (n + 1)‖ + ‖discDiff x n (n + 1)‖ := by
        calc 2 * ‖xHat n - x n‖ = ‖(2 : ℝ) • (xHat n - x n)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ = ‖discDiff xHat n (n + 1) - discDiff x n (n + 1)‖ := by rw [hsum]
          _ ≤ ‖discDiff xHat n (n + 1)‖ + ‖discDiff x n (n + 1)‖ := norm_sub_le _ _
      have hadj := intLineGraph_adj_succ n
      have hdx_eq : ‖discDiff xHat n (n + 1)‖ = ‖discDiff x n (n + 1)‖ := by
        have hsq := (hxHat_arc.norm_discDiff_sq hadj).trans
          ((isDiscreteArcLengthPolarised_discComplexCircle (M := M) (by omega)).norm_discDiff_sq
            hadj).symm
        nlinarith [norm_nonneg (discDiff xHat n (n + 1)), norm_nonneg (discDiff x n (n + 1))]
      rw [hdx_eq] at htri
      have hle_sq : ‖xHat n - x n‖ ^ 2 ≤ ‖discDiff x n (n + 1)‖ ^ 2 := by
        nlinarith [norm_nonneg (xHat n - x n), norm_nonneg (discDiff x n (n + 1))]
      rw [hnorm n,
        (isDiscreteArcLengthPolarised_discComplexCircle (M := M) (by omega)).norm_discDiff_sq hadj]
        at hle_sq
      have hm_gt := (discCircleWeight_eq_inv_four_sin_sq hM).2
      have hm_le : discCircleWeight M ≤ μ := (inv_le_inv₀ hμ_pos (by linarith)).1 hle_sq
      linarith
  have hc0_ne : c 0 ≠ 0 := fun hz ↦ by
    have := hc_sq 0; rw [hz, zero_pow two_ne_zero] at this; linarith [inv_pos.2 hμ_pos]
  obtain ⟨z0, hz0⟩ := hplanar 0
  set uc : ℂ := (((c 0)⁻¹ : ℝ) : ℂ) * (z0 - 1)
  have hu_eq : u = complexToQuat uc := by
    have hT0 : c 0 • u = complexToQuat (z0 - 1) := by
      rw [← hT 0, ← hz0]; dsimp only [x]
      rw [discComplexCircle_def, zpow_zero, map_sub, map_one]
    calc u = (c 0)⁻¹ • (c 0 • u) := by rw [smul_smul, inv_mul_cancel₀ hc0_ne, one_smul]
      _ = complexToQuat uc := by
          rw [hT0, ← Quaternion.coe_mul_eq_smul, ← complexToQuat_ofReal, ← map_mul]
  have huc_ne : uc ≠ 0 := fun hz ↦ by simp [hu_eq, hz] at hu_norm
  have horth (n : ℤ) : ⟪x n - x (n + 1), u⟫ = 0 := by
    have hce := hc_succ n; dsimp only [c] at hce
    rw [inner_sub_left, show ⟪x n, u⟫ = ⟪x (n + 1), u⟫ by linarith, sub_self]
  set ω := discCircleRoot M
  have hin_c (z : ℂ) : ⟪complexToQuat z, complexToQuat uc⟫ = (z * star uc).re := by
    rw [inner_eq_re_mul_star, star_complexToQuat, ← map_mul, re_complexToQuat]
  have h01 : x 0 - x 1 = complexToQuat (1 - ω) := by simp [x, discComplexCircle_def, ω, map_sub]
  have h12 : x 1 - x 2 = complexToQuat (ω * (1 - ω)) := by
    dsimp only [x, ω]
    rw [show (2 : ℤ) = 1 + 1 by rfl, discComplexCircle_def, discComplexCircle_def, zpow_one,
      zpow_add_one₀ (discCircleRoot_ne_zero M), zpow_one, ← map_sub]; congr 1; ring
  set v : ℂ := (1 - ω) * star uc
  have hv_ne : v ≠ 0 := mul_ne_zero (sub_ne_zero.2 (discCircleRoot_ne_one (by omega)).symm)
    (star_ne_zero.2 huc_ne)
  have hv_re : v.re = 0 := by
    have h0 := horth 0; rw [zero_add] at h0; rwa [h01, hu_eq, hin_c] at h0
  have hv_im : v.im ≠ 0 := fun hz ↦ hv_ne (Complex.ext hv_re hz)
  have hωv_re : (ω * v).re = 0 := by
    have h1 := horth 1; norm_num at h1; rwa [h12, hu_eq, hin_c, mul_assoc] at h1
  rw [Complex.mul_re, hv_re, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hωv_re
  have hω_im : ω.im = 0 := hωv_re.resolve_right hv_im
  have hsin_pos : 0 < ω.im := by
    have hω_exp : ω = Complex.exp (((2 * Real.pi / M : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω]; rw [discCircleRoot_def]; push_cast; ring
    rw [hω_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    have h2_le : 2 * Real.pi / M ≤ 2 * Real.pi / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hM)
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) (by positivity))
      (by linarith [Real.pi_pos])
  linarith

/-- Every planar discrete bicycle curve `discCircletonCurve M s (discCircletonChi μ s τ)` with
$M \ge 3$, $0 < \mu < 1/4$, and $s = \sqrt{1 - 4\mu}$ forms a non-trivial discrete bicycle
correspondence of `discComplexCircle M`. -/
theorem discCircletonCurve_isDiscreteBicycle {M : ℕ} (hM : 3 ≤ M) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ_lt : μ < 1 / 4) (τ : ℝ) :
    let s : ℂ := (Real.sqrt (1 - 4 * μ) : ℂ)
    let chi : ℂ := discCircletonChi μ s τ
    let xHat : ℤ → ℍ[ℝ] := fun n ↦ complexToQuat (discCircletonCurve M s chi n)
    IsDiscreteDarbouxPair intLineGraph (fun _ _ ↦ discCircleWeight M) μ (discComplexCircle M) xHat ∧
      IsDiscreteArcLengthPolarised intLineGraph (fun _ _ ↦ discCircleWeight M) xHat ∧
      ¬ IsHyperplaneReflection (discComplexCircle M) xHat univ ∧
      (∀ n : ℤ, ‖xHat n - discComplexCircle M n‖ ^ 2 = μ⁻¹) ∧
      ∀ n : ℤ, xHat n ∈ Set.range complexToQuat := by
  intro s chi xHat
  have hs_sq : s ^ 2 = 1 - 4 * (μ : ℂ) := by
    dsimp only [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have hnondeg : μ ≠ discCircleWeight M :=
    (hμ_lt.trans (discCircleWeight_eq_inv_four_sin_sq hM).2).ne
  have hab_ne := discCircletonA_and_B_ne_zero hM hμ_pos hμ_lt τ one_ne_zero
  dsimp only at hab_ne; simp only [mul_one] at hab_ne
  have hxHat_eq (n : ℤ) : xHat n = discComplexCircle M n +
      complexToQuat (discCircletonA M s 1 chi n) *
        (complexToQuat (discCircletonB M s 1 chi n))⁻¹ := by
    have h := discComplexCircle_add_discCircleton_eq_curve M s 1 chi n one_ne_zero
      (by simpa [s, chi] using (hab_ne n).2)
    simpa only [mul_one] using h.symm
  have hx_arc := isDiscreteArcLengthPolarised_discComplexCircle (by omega : 2 ≤ M)
  have hpair : IsDiscreteDarbouxPair intLineGraph (fun _ _ ↦ discCircleWeight M) μ
      (discComplexCircle M) xHat :=
    (isDiscreteDarbouxPair_intLine_iff_exists_discCalDParallel hx_arc.isDiscretePolarisedCurve
      (fun _ _ _ ↦ hnondeg)).2
      ⟨_, _, fun n ↦ (map_ne_zero _).2 (hab_ne n).1, fun n ↦ (map_ne_zero _).2 (hab_ne n).2,
        isDiscCalDParallelInt_discComplexCircle (by omega) hs_sq hnondeg 1 chi, hxHat_eq⟩
  obtain ⟨hden, -, -, -⟩ := norm_discCircletonChi_and_den hμ_pos hμ_lt τ
  have hinit_phase : (1 : ℂ) + chi =
      (Complex.exp (Complex.I * τ) / (2 * Real.sqrt μ)) * (1 * (1 - s) + chi * (1 + s)) := by
    have hsqrt_c : (2 * Real.sqrt μ : ℂ) ≠ 0 := by
      rw [show (2 * Real.sqrt μ : ℂ) = ((2 * Real.sqrt μ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.2 (by positivity)
    rw [div_mul_eq_mul_div, eq_div_iff hsqrt_c]; dsimp only [chi]; rw [discCircletonChi_def]
    have hden' : (2 * Real.sqrt μ : ℂ) - Complex.exp (Complex.I * τ) * (1 + s) ≠ 0 := hden
    field_simp [hden']; ring
  have hnorm0 : ‖xHat 0 - discComplexCircle M 0‖ ^ 2 = μ⁻¹ := by
    rw [hxHat_eq 0, add_sub_cancel_left]
    exact (discCircleton_init_norm_sq_iff M hμ_pos s 1 chi (hab_ne 0).2).2
      ((discCircleton_init_eq_iff_exists_phase hμ_pos (hab_ne 0).2).2 ⟨τ, hinit_phase⟩)
  obtain ⟨_, hall, hxHat_arc⟩ := arcLength_and_norm_of_exists_eq_inv intLineGraph_connected hpair
    hx_arc ⟨0, hnorm0⟩
  have hplanar (n : ℤ) : xHat n ∈ Set.range complexToQuat := ⟨_, rfl⟩
  exact ⟨hpair, hxHat_arc, not_isHyperplaneReflection_discComplexCircle hM hμ_pos hμ_lt hxHat_arc
    hall hplanar, hall, hplanar⟩

/-- Bidirectional $\ell$-fold resonance criterion for discrete circletons:
for $M \ge 3$, $\ell \ge 1$, and $s^2 = 1 - 4\mu$, the $\ell M$-step mode multipliers satisfy
$(a_1^+)_{\ell M} = (a_1^-)_{\ell M}$ iff
$\mu = \frac{1}{4}(1 - \cot^2(\pi/M)\tan^2(k\pi/(\ell M)))$ for some $k \in \mathbb{Z}$ with
$\cos(k\pi/(\ell M)) \neq 0$. -/
theorem discCircleton_resonance_iff {M ℓ : ℕ} (hM : 3 ≤ M) (hℓ : 1 ≤ ℓ) {μ : ℝ} {s : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) :
    discCircleA1 M s ((ℓ * M : ℕ) : ℤ) = discCircleA1 M (-s) ((ℓ * M : ℕ) : ℤ) ↔
      ∃ k : ℤ, Real.cos (k * Real.pi / (ℓ * M : ℕ)) ≠ 0 ∧
        μ = (1 / 4 : ℝ) *
          (1 - (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k * Real.pi / (ℓ * M : ℕ)) ^ 2) :=
  discCircleA1_period_eq_iff hM (Nat.mul_pos hℓ (by omega)) hs

/-- Projective resonance periodicity over the $\ell$-fold cover of `discComplexCircle M`: at
$\mu = \frac{1}{4}(1 - \cot^2(\pi/M)\tan^2(k\pi/(\ell M)))$, the $\ell M$-step mode multipliers
coincide and every nonzero choice of $(c^-, c^+)$ yields an $\ell M$-periodic curve in
$\mathbb{HP}^1$. -/
theorem discCircleton_resonance_proj_periodic {M ℓ : ℕ} (hM : 3 ≤ M) (hℓ : 1 ≤ ℓ) (k : ℤ)
    (hcos : Real.cos (k * Real.pi / (ℓ * M : ℕ)) ≠ 0) (cm cp : ℂ)
    (hφ : ∀ n : ℤ, curveGauge (discComplexCircle M n)
      ![complexToQuat (discCircletonA M (((Real.tan (Real.pi / M))⁻¹ *
          Real.tan (k * Real.pi / (ℓ * M : ℕ)) : ℝ) : ℂ) cm cp n),
        complexToQuat (discCircletonB M (((Real.tan (Real.pi / M))⁻¹ *
          Real.tan (k * Real.pi / (ℓ * M : ℕ)) : ℝ) : ℂ) cm cp n)] ≠ 0) :
    let sr : ℝ := (Real.tan (Real.pi / M))⁻¹ * Real.tan (k * Real.pi / (ℓ * M : ℕ))
    let μ : ℝ := (1 / 4 : ℝ) *
      (1 - (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k * Real.pi / (ℓ * M : ℕ)) ^ 2)
    (sr : ℂ) ^ 2 = 1 - 4 * (μ : ℂ) ∧ μ ≠ discCircleWeight M ∧
      (discCircleBase1 M (sr : ℂ) / discCircleBase1 M (-(sr : ℂ))) ^ (ℓ * M) = 1 ∧
      discCircleA1 M (sr : ℂ) ((ℓ * M : ℕ) : ℤ) =
        discCircleA1 M (-(sr : ℂ)) ((ℓ * M : ℕ) : ℤ) ∧
      Function.Periodic (fun n ↦ Projectivization.mk ℍ[ℝ]ᵐᵒᵖ _ (hφ n)) ((ℓ * M : ℕ) : ℤ) := by
  intro sr μ; set s : ℂ := (sr : ℂ); set N : ℕ := ℓ * M
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hs_sq : s ^ 2 = 1 - 4 * (μ : ℂ) := by
    rw [← Complex.ofReal_pow, show sr ^ 2 = 1 - 4 * μ by dsimp [sr, μ]; ring]; push_cast; ring
  have hμ_ne : μ ≠ discCircleWeight M :=
    (lt_of_le_of_lt (by
      have : 0 ≤ (Real.tan (Real.pi / M))⁻¹ ^ 2 *
          Real.tan (k * Real.pi / (N : ℕ)) ^ 2 := by positivity
      dsimp [μ, N]; linarith) (discCircleWeight_eq_inv_four_sin_sq hM).2).ne
  obtain ⟨hb1p_raw, hb1m_raw, hratio⟩ := discCircleBase1_ratio_eq_exp hM hcos
  have hb1p : discCircleBase1 M s ≠ 0 := hb1p_raw
  have hb1m : discCircleBase1 M (-s) ≠ 0 := hb1m_raw
  have hpow : (discCircleBase1 M s / discCircleBase1 M (-s)) ^ N = 1 := by
    rw [show s = (sr : ℂ) from rfl, hratio, ← Complex.exp_nat_mul,
      show (N : ℂ) * (2 * Complex.I * ((k * Real.pi / (N : ℕ) : ℝ) : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
        push_cast; field_simp [hN0],
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have ha1_eq : discCircleA1 M s (N : ℤ) = discCircleA1 M (-s) (N : ℤ) := by
    rw [discCircleA1_def, discCircleA1_def, zpow_natCast, zpow_natCast]
    exact (div_eq_one_iff_eq (pow_ne_zero N hb1m)).1 (by rw [← div_pow, hpow])
  refine ⟨hs_sq, hμ_ne, hpow, ha1_eq, fun n ↦ ?_⟩
  set h : ℂ := discCircleA1 M s (N : ℤ)
  have hh_ne : h ≠ 0 := by
    rw [show h = discCircleBase1 M s ^ (N : ℤ) from discCircleA1_def M s (N : ℤ)]
    exact zpow_ne_zero (N : ℤ) hb1p
  have hch_ne : complexToQuat h ≠ 0 := (map_ne_zero _).2 hh_ne
  have hωN : discCircleRoot M ^ (N : ℤ) = 1 := by
    rw [show (N : ℤ) = (M : ℤ) * (ℓ : ℤ) by simp [N, mul_comm], zpow_mul,
      discCircleRoot_zpow_period (by omega), one_zpow]
  have hx_per : discComplexCircle M (n + N) = discComplexCircle M n := by
    rw [discComplexCircle_def, discComplexCircle_def, zpow_add₀ (discCircleRoot_ne_zero M), hωN,
      mul_one]
  have hω_neg : discCircleRoot M ^ (-(n + (N : ℤ))) = discCircleRoot M ^ (-n) := by
    rw [neg_add, zpow_add₀ (discCircleRoot_ne_zero M), zpow_neg _ (N : ℤ), hωN, inv_one, mul_one]
  have ha1_shift (σ : ℂ) (hσ : discCircleBase1 M σ ≠ 0) :
      discCircleA1 M σ (n + N) = discCircleA1 M σ n * discCircleA1 M σ (N : ℤ) := by
    rw [discCircleA1_def, discCircleA1_def, discCircleA1_def, zpow_add₀ hσ]
  have ha_scale : discCircletonA M s cm cp (n + N) = discCircletonA M s cm cp n * h := by
    rw [discCircletonA_def, discCircletonA_def, ha1_shift (-s) hb1m, ha1_shift s hb1p, ← ha1_eq]
    dsimp [h]; ring
  have hb_scale : discCircletonB M s cm cp (n + N) = discCircletonB M s cm cp n * h := by
    rw [discCircletonB_def, discCircletonB_def, hω_neg, ha1_shift (-s) hb1m, ha1_shift s hb1p,
      ← ha1_eq]
    dsimp [h]; ring
  have hvec : (op (complexToQuat h)) • curveGauge (discComplexCircle M n)
        ![complexToQuat (discCircletonA M s cm cp n),
          complexToQuat (discCircletonB M s cm cp n)] =
      curveGauge (discComplexCircle M (n + N))
        ![complexToQuat (discCircletonA M s cm cp (n + N)),
          complexToQuat (discCircletonB M s cm cp (n + N))] := by
    rw [hx_per, ha_scale, hb_scale, map_mul, map_mul]
    exact funext <| Fin.forall_fin_two.2 ⟨by simp [Pi.smul_apply, mul_assoc],
      by simp [Pi.smul_apply]⟩
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨Units.mk0 (op (complexToQuat h)) (fun h0 ↦ hch_ne (MulOpposite.op_injective h0)), hvec⟩

/-- Resonance periodicity over the $\ell$-fold cover of `discComplexCircle M`: at
$\mu = \frac{1}{4}(1 - \cot^2(\pi/M)\tan^2(k\pi/(\ell M)))$, whenever $b_n$ is nowhere zero,
$x_n + a_n b_n^{-1}$ has period $\ell M$. -/
theorem discCircleton_resonance_periodic {M ℓ : ℕ} (hM : 3 ≤ M) (hℓ : 1 ≤ ℓ) (k : ℤ)
    (hcos : Real.cos (k * Real.pi / (ℓ * M : ℕ)) ≠ 0) (cm cp : ℂ)
    (hb : ∀ n : ℤ, discCircletonB M (((Real.tan (Real.pi / M))⁻¹ *
      Real.tan (k * Real.pi / (ℓ * M : ℕ)) : ℝ) : ℂ) cm cp n ≠ 0) :
    let sr : ℝ := (Real.tan (Real.pi / M))⁻¹ * Real.tan (k * Real.pi / (ℓ * M : ℕ))
    let μ : ℝ := (1 / 4 : ℝ) *
      (1 - (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k * Real.pi / (ℓ * M : ℕ)) ^ 2)
    (sr : ℂ) ^ 2 = 1 - 4 * (μ : ℂ) ∧ μ ≠ discCircleWeight M ∧
      (discCircleBase1 M (sr : ℂ) / discCircleBase1 M (-(sr : ℂ))) ^ (ℓ * M) = 1 ∧
      discCircleA1 M (sr : ℂ) ((ℓ * M : ℕ) : ℤ) =
        discCircleA1 M (-(sr : ℂ)) ((ℓ * M : ℕ) : ℤ) ∧
      Function.Periodic (fun n ↦ discComplexCircle M n +
        complexToQuat (discCircletonA M (sr : ℂ) cm cp n) *
          (complexToQuat (discCircletonB M (sr : ℂ) cm cp n))⁻¹) ((ℓ * M : ℕ) : ℤ) := by
  intro sr μ
  have hb_quat (n : ℤ) : complexToQuat (discCircletonB M (sr : ℂ) cm cp n) ≠ 0 :=
    (map_ne_zero _).2 (hb n)
  have hφ : ∀ n : ℤ, curveGauge (discComplexCircle M n)
      ![complexToQuat (discCircletonA M (sr : ℂ) cm cp n),
        complexToQuat (discCircletonB M (sr : ℂ) cm cp n)] ≠ 0 := by
    intro n h0
    have h1 := congrFun h0 1
    simp only [curveGauge_apply_one, Matrix.cons_val_one] at h1
    exact hb_quat n h1
  obtain ⟨hs, hμ, hpow, ha1, hproj⟩ :=
    discCircleton_resonance_proj_periodic hM hℓ k hcos cm cp hφ
  refine ⟨hs, hμ, hpow, ha1, fun n ↦ ?_⟩
  have hchart (m : ℤ) : Projectivization.mk ℍ[ℝ]ᵐᵒᵖ _ (hφ m) =
      affineChartPt (discComplexCircle M m +
        complexToQuat (discCircletonA M (sr : ℂ) cm cp m) *
          (complexToQuat (discCircletonB M (sr : ℂ) cm cp m))⁻¹) := by
    rw [affineChartPt_def, Projectivization.mk_eq_mk_iff']
    exact ⟨Units.mk0 (op (complexToQuat (discCircletonB M (sr : ℂ) cm cp m)))
        (fun h0 ↦ hb_quat m (MulOpposite.op_injective h0)),
      (curveGauge_pair_of_ne_zero _ _ (hb_quat m)).symm⟩
  exact affineChartPt_injective ((hchart (n + ((ℓ * M : ℕ) : ℤ))).symm.trans
    ((hproj n).trans (hchart n)))

/-- Closed planar discrete circletons over an $\ell$-fold cover of the $M$-vertex discrete circle:
for $M \ge 3$, $0 < k < \ell$, and any phase $\tau \in \mathbb{R}$, the closed-form curve
`discCircletonCurve` at $\mu = \frac{1}{4}(1 - \cot^2(\pi/M)\tan^2(k\pi/(\ell M))) \in (0, 1/4)$
is an $\ell M$-periodic non-trivial planar discrete bicycle correspondence of
`discComplexCircle M`. -/
theorem discCircleton_closed_bicycle {M k ℓ : ℕ} (hM : 3 ≤ M) (hk_pos : 0 < k) (hk_lt : k < ℓ)
    (τ : ℝ) :
    let sr : ℝ := (Real.tan (Real.pi / M))⁻¹ * Real.tan ((k : ℤ) * Real.pi / (ℓ * M : ℕ))
    let μ : ℝ := (1 / 4 : ℝ) *
      (1 - (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan ((k : ℤ) * Real.pi / (ℓ * M : ℕ)) ^ 2)
    let xHat : ℤ → ℍ[ℝ] := fun n ↦
      complexToQuat (discCircletonCurve M (sr : ℂ) (discCircletonChi μ (sr : ℂ) τ) n)
    (0 < μ ∧ μ < 1 / 4) ∧
      IsDiscreteDarbouxPair intLineGraph (fun _ _ ↦ discCircleWeight M) μ (discComplexCircle M)
        xHat ∧
      IsDiscreteArcLengthPolarised intLineGraph (fun _ _ ↦ discCircleWeight M) xHat ∧
      ¬ IsHyperplaneReflection (discComplexCircle M) xHat univ ∧
      (∀ n : ℤ, ‖xHat n - discComplexCircle M n‖ ^ 2 = μ⁻¹) ∧
      (∀ n : ℤ, xHat n ∈ Set.range complexToQuat) ∧
      Function.Periodic xHat ((ℓ * M : ℕ) : ℤ) := by
  intro sr μ xHat
  set α : ℝ := Real.pi / M; set β : ℝ := (k : ℤ) * Real.pi / (ℓ * M : ℕ)
  have hℓ_nat_pos : 0 < ℓ := lt_trans hk_pos hk_lt
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt : α < Real.pi / 2 := by
    have : α ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hM)
    linarith [Real.pi_pos]
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ_nat_pos
  have hM_pos : (0 : ℝ) < M := by positivity
  have hβ_eq : β = ((k : ℝ) / ℓ) * α := by
    dsimp only [α, β]; push_cast; field_simp [hℓ_pos.ne', hM_pos.ne']
  have hk_div_lt : (k : ℝ) / ℓ < 1 := (div_lt_one hℓ_pos).2 (by exact_mod_cast hk_lt)
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have hβ_lt_α : β < α := by
    rw [hβ_eq]; exact (mul_lt_mul_of_pos_right hk_div_lt hα_pos).trans_eq (one_mul α)
  have htanα_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have htanβ_pos : 0 < Real.tan β :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hβ_pos (hβ_lt_α.trans hα_lt)
  have htanβ_lt : Real.tan β < Real.tan α :=
    Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hβ_lt_α.trans hα_lt⟩
      ⟨by linarith [Real.pi_pos], hα_lt⟩ hβ_lt_α
  have hsr_pos : 0 < sr := mul_pos (inv_pos.2 htanα_pos) htanβ_pos
  have hsr_lt : sr < 1 := by dsimp only [sr, α, β] at *; rwa [inv_mul_lt_iff₀ htanα_pos, mul_one]
  have hμ_eq : 1 - 4 * μ = sr ^ 2 := by dsimp only [μ, sr, α, β]; ring
  have hsr_sq_lt : sr ^ 2 < 1 := by nlinarith
  have hsr_sq_pos : 0 < sr ^ 2 := sq_pos_of_pos hsr_pos
  have hμ_pos : 0 < μ := by linarith
  have hμ_lt : μ < 1 / 4 := by linarith
  have hsr_sqrt : Real.sqrt (1 - 4 * μ) = sr := by rw [hμ_eq, Real.sqrt_sq hsr_pos.le]
  obtain ⟨hpair, hxHat_arc, hnontriv, hnorm, hplanar⟩ :=
    discCircletonCurve_isDiscreteBicycle hM hμ_pos hμ_lt τ
  dsimp only at hpair hxHat_arc hnontriv hnorm hplanar
  rw [hsr_sqrt] at hpair hxHat_arc hnontriv hnorm hplanar
  have hcosβ : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt_α.trans hα_lt⟩).ne'
  have hab_ne := discCircletonA_and_B_ne_zero hM hμ_pos hμ_lt τ one_ne_zero
  dsimp only at hab_ne; rw [hsr_sqrt] at hab_ne; simp only [mul_one] at hab_ne
  obtain ⟨-, -, -, -, hper_ab⟩ := discCircleton_resonance_periodic hM hℓ_nat_pos (k : ℤ) hcosβ 1
    (discCircletonChi μ (sr : ℂ) τ) (fun n ↦ (hab_ne n).2)
  have hxHat_eq : xHat = fun n ↦ discComplexCircle M n +
      complexToQuat (discCircletonA M (sr : ℂ) 1 (discCircletonChi μ (sr : ℂ) τ) n) *
        (complexToQuat (discCircletonB M (sr : ℂ) 1 (discCircletonChi μ (sr : ℂ) τ) n))⁻¹ :=
    funext fun n ↦ by
      have h := discComplexCircle_add_discCircleton_eq_curve M (sr : ℂ) 1
        (discCircletonChi μ (sr : ℂ) τ) n one_ne_zero (by simpa using (hab_ne n).2)
      simpa only [mul_one] using h.symm
  refine ⟨⟨hμ_pos, hμ_lt⟩, hpair, hxHat_arc, hnontriv, hnorm, hplanar, ?_⟩
  rwa [hxHat_eq]

/-- Concrete closed discrete circleton witness: for $M = 15$, $(k, \ell) =
(1, 2)$, and $\tau = \pi$, `discCircletonCurve` yields a $30$-periodic non-trivial planar discrete
bicycle correspondence of `discComplexCircle 15`. -/
theorem discCircleton_M15_k1_l2_closed_bicycle :
    let sr : ℝ := (Real.tan (Real.pi / 15))⁻¹ * Real.tan (Real.pi / 30)
    let μ : ℝ := (1 / 4 : ℝ) *
      (1 - (Real.tan (Real.pi / 15))⁻¹ ^ 2 * Real.tan (Real.pi / 30) ^ 2)
    let xHat : ℤ → ℍ[ℝ] := fun n ↦
      complexToQuat (discCircletonCurve 15 (sr : ℂ) (discCircletonChi μ (sr : ℂ) Real.pi) n)
    (0 < μ ∧ μ < 1 / 4) ∧
      IsDiscreteDarbouxPair intLineGraph (fun _ _ ↦ discCircleWeight 15) μ (discComplexCircle 15)
        xHat ∧
      IsDiscreteArcLengthPolarised intLineGraph (fun _ _ ↦ discCircleWeight 15) xHat ∧
      ¬ IsHyperplaneReflection (discComplexCircle 15) xHat univ ∧
      (∀ n : ℤ, ‖xHat n - discComplexCircle 15 n‖ ^ 2 = μ⁻¹) ∧
      (∀ n : ℤ, xHat n ∈ Set.range complexToQuat) ∧
      Function.Periodic xHat 30 := by
  simpa [one_mul] using
    discCircleton_closed_bicycle (M := 15) (k := 1) (ℓ := 2) (by decide) (by decide) (by decide)
      Real.pi

end Papers.arxiv_2307_02649
