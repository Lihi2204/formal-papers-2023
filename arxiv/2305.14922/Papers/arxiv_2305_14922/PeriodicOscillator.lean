module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Colangeli, Antonio Di Francesco,
   Lamberto Rondoni, "Finite reservoirs and irreversibility corrections to Hamiltonian systems
   statistics", arXiv:2305.14922 (v1), https://arxiv.org/abs/2305.14922v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14922.JarzynskiTheory
public import PaperLib.Analysis.SpecialFunctions.GaussianTiltedIntegrals
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

import PaperLib.Analysis.ODE.LiouvilleFlow
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single Oscillator with Periodic Forcing (Section 3.2 and Appendix B)

Formalizes Section 3.2 and Appendix B of
Colangeli–Di Francesco–Rondoni (`arXiv:2305.14922v1`), proved under standard Lean axioms:

1. **Hamiltonian and symplectic flow** (Eqs. 3.9–3.11): `periodicOscillatorHam`, its
   `TauCeti.stdSymplecticForm` vector field, global Lipschitz suspension, and work-rate
   integral identity (Eq. 3.11).
2. **Non-resonant regime** ($\gamma \ne \omega$, Eqs. 3.12–3.14, B.1–B.6): explicit trajectory
   via `timeDependentHamiltonianFlow`, explicit Jarzynski work (Eq. 3.13), full canonical
   Jarzynski expectation $\exp(-\beta k_D k_p \sin^2(\gamma\tau)/(2k))$ and Eq. (B.3)
   simplification of $I_{\exp}$, plus the truncated factorization $I_{\exp} \cdot I_x \cdot I_p$
   via `Real.symmetricErfRatio`.
3. **Resonant regime** ($\gamma = \omega$, Eqs. 3.15–3.21): explicit resonant trajectory via
   `timeDependentHamiltonianFlow`, resonant work (Eq. 3.17), resonant truncated factorization
   $I_{\exp}^{\rm (res)} \cdot I_x^{\rm (res)} \cdot I_p^{\rm (res)}$, and limits as
   $\tau \to \infty$ ($\to 0$), $\tau \to 0$ ($\to 1$), and $L \to \infty$ ($\to 1$).
4. **Source discrepancy repair and counterexamples** (lines 592–593): disproves the claim that
   $I_x^{\rm (res)}$ can approach $2$, proving $0 < I_x^{\rm (res)} \le 1$ and
   $0 < \langle e^{-\beta W_J} \rangle_{0;L,M}^{\rm (res)} \le 1$ universally, with concrete
   witnesses at $\tau = 0$ and arbitrary $L > 0, \tau \in \mathbb{R}$.

## Source correspondence (`main_arxiv.tex`)

* `\label{ham2}`: `periodicOscillatorHam`, `periodicOscillatorHam_eq_expanded`,
  `hamiltonianVectorField_periodicOscillatorHam`, `lipschitzWith_periodicOscillatorSuspension`.
* `\label{WJ2}`: `jarzynskiWork_periodicOscillatorHam_eq_integral`.
* `\label{lawmot2}`, `\label{WJfin}`: `periodicOscillatorPos`, `periodicOscillatorMom`,
  `periodicOscillatorTraj`, `periodicOscillatorFlow_eq_traj`, `periodicOscillatorWork`,
  `jarzynskiWork_periodicOscillatorHam_eq_work`.
* `\label{av_exp_WJ_expanded}`,
  `\label{Ip}`: `canonicalAvg_exp_neg_jarzynskiWork_periodicOscillatorHam`,
  `periodicTruncIexp`, `periodicTruncIexp_eq`, `periodicTruncIx`, `periodicTruncIp`,
  `truncatedOscillatorAvg_periodicOscillatorWork_eq`.
* `\label{lawmot2_resonance}`, `\label{WJfin_resonance}`: `resonantOscillatorPos`,
  `resonantOscillatorMom`, `resonantOscillatorTraj`, `resonantOscillatorFlow_eq_traj`,
  `resonantOscillatorWork`, `jarzynskiWork_resonantOscillatorHam_eq_work`.
* `\label{av_exp_WJ_explicit_resonance}`,
  `\label{Ip_resonance}`: `resonantTruncIexp`, `resonantTruncIx`, `resonantTruncIp`,
  `resonantTruncAvg`, `truncatedOscillatorAvg_resonantOscillatorWork_eq`,
  `tendsto_resonantTruncIx_atTop_tau`, `tendsto_resonantTruncIx_nhds_zero_tau`,
  `tendsto_resonantTruncIx_atTop_L`, `resonantTruncIx_pos_le_one`,
  `resonantTruncAvg_pos_le_one`, `resonantTruncIx_witness_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Real
open scoped NNReal Topology

namespace Papers.arxiv_2305_14922

/-! ### Private Elementary Helpers -/

private lemma hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin (c * u)) (c * Real.cos (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).sin

private lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos (c * u)) (-c * Real.sin (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).cos

private lemma sqrt_half_mul_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    Real.sqrt (a * b / 2) * r = a * b * r / Real.sqrt (2 * a * b) := by
  have h1 : Real.sqrt (2 * a * b) = 2 * Real.sqrt (a * b / 2) := by
    rw [show 2 * a * b = 2 ^ 2 * (a * b / 2) by ring, Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq zero_le_two]
  have hne : Real.sqrt (a * b / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [h1]; field_simp [hne]; rw [Real.sq_sqrt (by positivity)]; ring

private lemma sqrt_div_two_mul_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    Real.sqrt (a / (2 * b)) * r = a / b * r / Real.sqrt (2 * a / b) := by
  have h1 : Real.sqrt (2 * a / b) = 2 * Real.sqrt (a / (2 * b)) := by
    rw [show 2 * a / b = 2 ^ 2 * (a / (2 * b)) by ring, Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq zero_le_two]
  have hne : Real.sqrt (a / (2 * b)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [h1]; field_simp [hne]; rw [Real.sq_sqrt (by positivity)]; field_simp [hb.ne']

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb0
    _ ≤ 1 := by linarith

private lemma omega_sq_sub_gamma_sq_ne_zero {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ0 : 0 ≤ γ) (hγ : γ ≠ Real.sqrt (k / m)) :
    (Real.sqrt (k / m)) ^ 2 - γ ^ 2 ≠ 0 := by
  have hω : 0 < Real.sqrt (k / m) := Real.sqrt_pos.mpr (div_pos hk hm)
  rw [sq_sub_sq]; exact mul_ne_zero (by linarith) (sub_ne_zero.mpr hγ.symm)

private lemma sqrt_gaussian_prod {β k m : ℝ} (hβ : 0 < β) (hk : 0 < k) (hm : 0 < m) :
    Real.sqrt (Real.pi / (β * k / 2)) * Real.sqrt (Real.pi / (β / (2 * m))) =
      2 * Real.pi / (β * Real.sqrt (k / m)) := by
  rw [← Real.sqrt_mul (by positivity)]
  have hrad : Real.pi / (β * k / 2) * (Real.pi / (β / (2 * m))) =
      (2 * Real.pi / β) ^ 2 * (m / k) := by field_simp
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_div hm.le, Real.sqrt_div hk.le]
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  field_simp

/-! ### 1. Periodic-Forcing Hamiltonian, Symplectic Flow, and Work Rate (Eqs. 3.9–3.11) -/

/-- Time-dependent Hamiltonian (Eq. 3.9) of a 1D harmonic oscillator with stiffness `k_p`, mass
`m`, and moving harmonic trap of stiffness `k_D` centered at `λ(t) = sin (γ * t)`. -/
def periodicOscillatorHam (m k_p k_D γ : ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / (2 * m) + k_p / 2 * z.1 ^ 2 + k_D / 2 * (Real.sin (γ * t) - z.1) ^ 2

/-- Defining equation for `periodicOscillatorHam`. -/
theorem periodicOscillatorHam_def (m k_p k_D γ : ℝ) (t : ℝ) (z : ℝ × ℝ) :
    periodicOscillatorHam m k_p k_D γ t z =
      z.2 ^ 2 / (2 * m) + k_p / 2 * z.1 ^ 2 + k_D / 2 * (Real.sin (γ * t) - z.1) ^ 2 := by rfl

/-- Coordinate form of `periodicOscillatorHam` on `(x, p)`. -/
@[simp, grind =]
theorem periodicOscillatorHam_apply (m k_p k_D γ t x p : ℝ) :
    periodicOscillatorHam m k_p k_D γ t (x, p) =
      p ^ 2 / (2 * m) + k_p / 2 * x ^ 2 + k_D / 2 * (Real.sin (γ * t) - x) ^ 2 := by rfl

/-- Expanded form of Eq. (3.9) with combined stiffness `k = k_p + k_D`. -/
theorem periodicOscillatorHam_eq_expanded (m k_p k_D γ t x p : ℝ) :
    periodicOscillatorHam m k_p k_D γ t (x, p) =
      p ^ 2 / (2 * m) + (k_p + k_D) / 2 * x ^ 2 +
        k_D / 2 * (Real.sin (γ * t) ^ 2 - 2 * x * Real.sin (γ * t)) := by
  rw [periodicOscillatorHam_apply]; ring

/-- The uncurried time-dependent Hamiltonian `(t, z) ↦ periodicOscillatorHam m k_p k_D γ t z`
is jointly `C²`. -/
theorem contDiff_periodicOscillatorHam (m k_p k_D γ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (periodicOscillatorHam m k_p k_D γ)) := by
  have hfun : Function.uncurry (periodicOscillatorHam m k_p k_D γ) = fun q : ℝ × ℝ × ℝ ↦
      q.2.2 ^ 2 / (2 * m) + k_p / 2 * q.2.1 ^ 2 +
        k_D / 2 * (Real.sin (γ * q.1) - q.2.1) ^ 2 := rfl
  rw [hfun]
  have hp : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ 2 / (2 * m)) :=
    ((contDiff_snd.comp contDiff_snd).pow 2).div_const (2 * m)
  have hx : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ k_p / 2 * q.2.1 ^ 2) :=
    contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2)
  have hsin : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ Real.sin (γ * q.1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  have htrap : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ k_D / 2 * (Real.sin (γ * q.1) - q.2.1) ^ 2) :=
    contDiff_const.mul ((hsin.sub (contDiff_fst.comp contDiff_snd)).pow 2)
  exact (hp.add hx).add htrap

private lemma hasFDerivAt_periodicOscillatorHam_slice (m k_p k_D γ t : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (periodicOscillatorHam m k_p k_D γ t)
      ((innerSL ℝ ((k_p + k_D) * z.1 - k_D * Real.sin (γ * t))).coprod
        (innerSL ℝ (z.2 / m))) z := by
  have hfun : periodicOscillatorHam m k_p k_D γ t = fun y : ℝ × ℝ ↦
      y.2 ^ 2 / (2 * m) + k_p / 2 * y.1 ^ 2 +
        k_D / 2 * (Real.sin (γ * t) - y.1) ^ 2 := rfl
  rw [hfun]
  have hp : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2 ^ 2 / (2 * m))
      ((1 / (2 * m)) • ((2 • z.2 ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow 2).const_mul (1 / (2 * m))
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring)
  have hx1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow 2).const_mul (k_p / 2)
  have hx2 := (((hasFDerivAt_const (Real.sin (γ * t)) z).sub
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))).pow 2).const_mul (k_D / 2)
  refine ((hp.add hx1).add hx2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dx, dp⟩ ↦ ?_
  simp only [add_apply, sub_apply, zero_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.sub_apply, innerSL_apply_apply, Real.inner_apply]
  by_cases hm : m = 0
  · subst hm; simp; ring
  · field_simp [hm]; ring

/-- Hamiltonian vector field of `periodicOscillatorHam` with respect to `stdSymplecticForm`:
`X_H(t; x, p) = (p / m, -((k_p + k_D) * x - k_D * sin (γ * t)))`. -/
theorem hamiltonianVectorField_periodicOscillatorHam (m k_p k_D γ t : ℝ) (z : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (periodicOscillatorHam m k_p k_D γ t) z =
      (z.2 / m, -((k_p + k_D) * z.1 - k_D * Real.sin (γ * t))) :=
  stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_periodicOscillatorHam_slice m k_p k_D γ t z)

/-- The time-dependent Hamiltonian suspension of `periodicOscillatorHam` is globally
Lipschitz with constant `‖m⁻¹‖₊ + ‖k_p + k_D‖₊ + ‖k_D * γ‖₊`. -/
theorem lipschitzWith_periodicOscillatorSuspension (m k_p k_D γ : ℝ) :
    LipschitzWith (‖m⁻¹‖₊ + ‖k_p + k_D‖₊ + ‖k_D * γ‖₊)
      ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
        (periodicOscillatorHam m k_p k_D γ)) := by
  refine LipschitzWith.of_dist_le_mul fun ⟨t₁, x₁, p₁⟩ ⟨t₂, x₂, p₂⟩ ↦ ?_
  simp only [SymplecticForm.timeDependentHamiltonianSuspension_apply,
    hamiltonianVectorField_periodicOscillatorHam, Prod.dist_eq, dist_self,
    NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs, Real.dist_eq]
  set D := max |t₁ - t₂| (max |x₁ - x₂| |p₁ - p₂|)
  have ht_le : |t₁ - t₂| ≤ D := le_max_left _ _
  have hx_le : |x₁ - x₂| ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hp_le : |p₁ - p₂| ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hD : 0 ≤ D := le_trans (abs_nonneg _) ht_le
  have hsin : |Real.sin (γ * t₁) - Real.sin (γ * t₂)| ≤ |γ| * |t₁ - t₂| := by
    rw [Real.sin_sub_sin]
    calc |2 * Real.sin ((γ * t₁ - γ * t₂) / 2) * Real.cos ((γ * t₁ + γ * t₂) / 2)|
        = 2 * |Real.sin ((γ * t₁ - γ * t₂) / 2)| * |Real.cos ((γ * t₁ + γ * t₂) / 2)| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * |(γ * t₁ - γ * t₂) / 2| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two)
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = |γ| * |t₁ - t₂| := by
          rw [abs_div, abs_two, show γ * t₁ - γ * t₂ = γ * (t₁ - t₂) by ring, abs_mul]; ring
  have h1 : |p₁ / m - p₂ / m| ≤ (|m⁻¹| + |k_p + k_D| + |k_D * γ|) * D := by
    calc |p₁ / m - p₂ / m| = |m⁻¹| * |p₁ - p₂| := by
          rw [show p₁ / m - p₂ / m = m⁻¹ * (p₁ - p₂) by ring, abs_mul]
      _ ≤ |m⁻¹| * D := by gcongr
      _ ≤ (|m⁻¹| + |k_p + k_D| + |k_D * γ|) * D := by
          nlinarith [abs_nonneg (k_p + k_D), abs_nonneg (k_D * γ)]
  have h2 : |-((k_p + k_D) * x₁ - k_D * Real.sin (γ * t₁)) -
      -((k_p + k_D) * x₂ - k_D * Real.sin (γ * t₂))| ≤
      (|m⁻¹| + |k_p + k_D| + |k_D * γ|) * D := by
    have hrew : -((k_p + k_D) * x₁ - k_D * Real.sin (γ * t₁)) -
        -((k_p + k_D) * x₂ - k_D * Real.sin (γ * t₂)) =
        (-(k_p + k_D) * (x₁ - x₂)) + k_D * (Real.sin (γ * t₁) - Real.sin (γ * t₂)) := by ring
    calc |-((k_p + k_D) * x₁ - k_D * Real.sin (γ * t₁)) -
          -((k_p + k_D) * x₂ - k_D * Real.sin (γ * t₂))|
        ≤ |-(k_p + k_D) * (x₁ - x₂)| + |k_D * (Real.sin (γ * t₁) - Real.sin (γ * t₂))| := by
          rw [hrew]; exact abs_add_le _ _
      _ = |k_p + k_D| * |x₁ - x₂| + |k_D| * |Real.sin (γ * t₁) - Real.sin (γ * t₂)| := by
          rw [abs_mul, abs_mul, abs_neg]
      _ ≤ |k_p + k_D| * D + |k_D * γ| * D := by
          calc |k_p + k_D| * |x₁ - x₂| + |k_D| * |Real.sin (γ * t₁) - Real.sin (γ * t₂)|
              ≤ |k_p + k_D| * |x₁ - x₂| + |k_D| * (|γ| * |t₁ - t₂|) := by gcongr
            _ = |k_p + k_D| * |x₁ - x₂| + |k_D * γ| * |t₁ - t₂| := by
                rw [← mul_assoc, ← abs_mul k_D γ]
            _ ≤ |k_p + k_D| * D + |k_D * γ| * D := by gcongr
      _ ≤ (|m⁻¹| + |k_p + k_D| + |k_D * γ|) * D := by nlinarith [abs_nonneg m⁻¹]
  exact max_le (mul_nonneg (by positivity) hD) (max_le h1 h2)

private lemma timeFDeriv_periodicOscillatorHam (m k_p k_D γ t : ℝ) (z : ℝ × ℝ) :
    timeFDeriv (Function.uncurry (periodicOscillatorHam m k_p k_D γ)) t z =
      k_D * γ * Real.sin (γ * t) * Real.cos (γ * t) -
        k_D * γ * z.1 * Real.cos (γ * t) := by
  have hdiff : HasDerivAt (fun s : ℝ ↦ periodicOscillatorHam m k_p k_D γ s z)
      (k_D * γ * Real.sin (γ * t) * Real.cos (γ * t) - k_D * γ * z.1 * Real.cos (γ * t)) t := by
    have hsq := (((hasDerivAt_sin_mul γ t).sub_const z.1).pow 2).const_mul (k_D / 2)
    have hfull := (hasDerivAt_const t (z.2 ^ 2 / (2 * m) + k_p / 2 * z.1 ^ 2)).add hsq
    refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp; simp only [periodicOscillatorHam_def]
    · ring
  have hjoint := (contDiff_periodicOscillatorHam m k_p k_D γ).differentiable (by simp) (t, z)
  have hcomp : HasDerivAt (fun s : ℝ ↦ Function.uncurry (periodicOscillatorHam m k_p k_D γ) (s, z))
      (fderiv ℝ (Function.uncurry (periodicOscillatorHam m k_p k_D γ)) (t, z) (1, 0)) t :=
    hjoint.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z)) rfl
  rw [timeFDeriv_apply]
  exact hcomp.unique hdiff

private lemma integral_sin_mul_cos_mul (k_D γ τ : ℝ) :
    ∫ t in (0 : ℝ)..τ, k_D * γ * Real.sin (γ * t) * Real.cos (γ * t) =
      k_D / 4 * (1 - Real.cos (2 * γ * τ)) := by
  have hderiv : ∀ t ∈ Set.uIcc 0 τ,
      HasDerivAt (fun s : ℝ ↦ k_D / 4 * (1 - Real.cos (2 * γ * s)))
        (k_D * γ * Real.sin (γ * t) * Real.cos (γ * t)) t := by
    intro t _
    refine (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_cos_mul (2 * γ) t)).const_mul
      (k_D / 4)).congr_deriv ?_
    rw [show 2 * γ * t = 2 * (γ * t) by ring, Real.sin_two_mul]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ k_D * γ * Real.sin (γ * t) * Real.cos (γ * t)) volume 0 τ :=
    (by fun_prop : Continuous fun t : ℝ ↦
      k_D * γ * Real.sin (γ * t) * Real.cos (γ * t)).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.cos_zero, sub_self, sub_zero]

/-- **Integral Jarzynski work formula (Eq. 3.11)**: along any trajectory of
`periodicOscillatorHam`, `W_J = (k_D / 4)(1 - cos (2 γ τ)) - k_D γ ∫₀^τ x(t) cos (γ t) dt`. -/
theorem jarzynskiWork_periodicOscillatorHam_eq_integral (m k_p k_D γ : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
      (periodicOscillatorHam m k_p k_D γ))) (τ x₀ p₀ : ℝ) :
    jarzynskiWork (stdSymplecticForm (V := ℝ)) (periodicOscillatorHam m k_p k_D γ) hX τ (x₀, p₀) =
      k_D / 4 * (1 - Real.cos (2 * γ * τ)) -
        k_D * γ * ∫ t in (0 : ℝ)..τ,
          ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
            (periodicOscillatorHam m k_p k_D γ) hX 0 t (x₀, p₀)).1 *
            Real.cos (γ * t) := by
  rw [jarzynskiWork_eq_integral_timeFDeriv _ hX
    ((contDiff_periodicOscillatorHam m k_p k_D γ).of_le one_le_two)]
  simp_rw [timeFDeriv_periodicOscillatorHam]
  have hcont_flow : Continuous fun t : ℝ ↦
      (stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
        (periodicOscillatorHam m k_p k_D γ) hX 0 t (x₀, p₀) :=
    ((stdSymplecticForm (V := ℝ)).continuous_timeDependentHamiltonianFlow
      (periodicOscillatorHam m k_p k_D γ) hX).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ k_D * γ * Real.sin (γ * t) * Real.cos (γ * t)) volume 0 τ :=
    (by fun_prop : Continuous fun t : ℝ ↦
      k_D * γ * Real.sin (γ * t) * Real.cos (γ * t)).intervalIntegrable 0 τ
  have hint₂ : IntervalIntegrable (fun t : ℝ ↦ k_D * γ *
      ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
        (periodicOscillatorHam m k_p k_D γ) hX 0 t (x₀, p₀)).1 * Real.cos (γ * t))
      volume 0 τ :=
    ((continuous_const.mul hcont_flow.fst).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_sub hint₁ hint₂, integral_sin_mul_cos_mul]
  have hrew : (fun t : ℝ ↦ k_D * γ *
      ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
        (periodicOscillatorHam m k_p k_D γ) hX 0 t (x₀, p₀)).1 * Real.cos (γ * t)) =
      fun t : ℝ ↦ (k_D * γ) *
        (((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
          (periodicOscillatorHam m k_p k_D γ) hX 0 t (x₀, p₀)).1 * Real.cos (γ * t)) := by
    ext t; ring
  rw [hrew, intervalIntegral.integral_const_mul]

/-! ### 2. Non-Resonant Trajectory and Work (`γ ≠ ω`, Eqs. 3.12–3.13) -/

/-- Non-resonant position trajectory `x(t; x₀, v₀)` (Eq. 3.12) with `k = k_p + k_D`,
`ω = √(k / m)`, and `v₀ = p₀ / m`. -/
def periodicOscillatorPos (m k_p k_D γ x₀ p₀ t : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  let v₀ := p₀ / m
  (k_D / m) / (ω ^ 2 - γ ^ 2) * Real.sin (γ * t) +
    1 / ω * (v₀ - (γ * k_D / m) / (ω ^ 2 - γ ^ 2)) * Real.sin (ω * t) +
    x₀ * Real.cos (ω * t)

/-- Defining equation for `periodicOscillatorPos`. -/
theorem periodicOscillatorPos_def (m k_p k_D γ x₀ p₀ t : ℝ) :
    periodicOscillatorPos m k_p k_D γ x₀ p₀ t =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      let v₀ := p₀ / m
      (k_D / m) / (ω ^ 2 - γ ^ 2) * Real.sin (γ * t) +
        1 / ω * (v₀ - (γ * k_D / m) / (ω ^ 2 - γ ^ 2)) * Real.sin (ω * t) +
        x₀ * Real.cos (ω * t) := by rfl

/-- Non-resonant momentum trajectory `p(t; x₀, p₀) = m * x'(t; x₀, p₀)`. -/
def periodicOscillatorMom (m k_p k_D γ x₀ p₀ t : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  let v₀ := p₀ / m
  m * ((γ * k_D / m) / (ω ^ 2 - γ ^ 2) * Real.cos (γ * t) +
    (v₀ - (γ * k_D / m) / (ω ^ 2 - γ ^ 2)) * Real.cos (ω * t) -
    ω * x₀ * Real.sin (ω * t))

/-- Defining equation for `periodicOscillatorMom`. -/
theorem periodicOscillatorMom_def (m k_p k_D γ x₀ p₀ t : ℝ) :
    periodicOscillatorMom m k_p k_D γ x₀ p₀ t =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      let v₀ := p₀ / m
      m * ((γ * k_D / m) / (ω ^ 2 - γ ^ 2) * Real.cos (γ * t) +
        (v₀ - (γ * k_D / m) / (ω ^ 2 - γ ^ 2)) * Real.cos (ω * t) -
        ω * x₀ * Real.sin (ω * t)) := by rfl

/-- Non-resonant phase-space trajectory `(x(t), p(t))`. -/
def periodicOscillatorTraj (m k_p k_D γ x₀ p₀ t : ℝ) : ℝ × ℝ :=
  (periodicOscillatorPos m k_p k_D γ x₀ p₀ t, periodicOscillatorMom m k_p k_D γ x₀ p₀ t)

/-- Defining equation for `periodicOscillatorTraj`. -/
theorem periodicOscillatorTraj_def (m k_p k_D γ x₀ p₀ t : ℝ) :
    periodicOscillatorTraj m k_p k_D γ x₀ p₀ t =
      (periodicOscillatorPos m k_p k_D γ x₀ p₀ t,
        periodicOscillatorMom m k_p k_D γ x₀ p₀ t) := by rfl

/-- **Solution of Hamilton's equations in the non-resonant regime (Eq. 3.12)**: for `0 < m`,
`0 < k_p + k_D`, `0 ≤ γ`, and `γ ≠ √((k_p + k_D) / m)`, the explicit trajectory equals the
time-dependent Hamiltonian flow of `periodicOscillatorHam`. -/
theorem periodicOscillatorFlow_eq_traj {m k_p k_D γ : ℝ} (hm : 0 < m) (hk : 0 < k_p + k_D)
    (hγ0 : 0 ≤ γ) (hγ : γ ≠ Real.sqrt ((k_p + k_D) / m)) {K : ℝ≥0}
    (hX : LipschitzWith K ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
      (periodicOscillatorHam m k_p k_D γ))) (x₀ p₀ t : ℝ) :
    (stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
        (periodicOscillatorHam m k_p k_D γ) hX 0 t (x₀, p₀) =
      periodicOscillatorTraj m k_p k_D γ x₀ p₀ t := by
  set ω := Real.sqrt ((k_p + k_D) / m)
  have hω_def : Real.sqrt ((k_p + k_D) / m) = ω := rfl
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hω2 : ω ^ 2 = (k_p + k_D) / m := Real.sq_sqrt (div_pos hk hm).le
  have hdenom : ω ^ 2 - γ ^ 2 ≠ 0 := omega_sq_sub_gamma_sq_ne_zero hm hk hγ0 hγ
  have hode : ∀ s : ℝ, HasDerivAt (periodicOscillatorTraj m k_p k_D γ x₀ p₀)
      ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (periodicOscillatorHam m k_p k_D γ s)
        (periodicOscillatorTraj m k_p k_D γ x₀ p₀ s)) s := by
    intro s
    rw [hamiltonianVectorField_periodicOscillatorHam, periodicOscillatorTraj_def]
    have hx_d : HasDerivAt (periodicOscillatorPos m k_p k_D γ x₀ p₀)
        (periodicOscillatorMom m k_p k_D γ x₀ p₀ s / m) s := by
      have h1 := (hasDerivAt_sin_mul γ s).const_mul ((k_D / m) / (ω ^ 2 - γ ^ 2))
      have h2 := (hasDerivAt_sin_mul ω s).const_mul
        (1 / ω * (p₀ / m - (γ * k_D / m) / (ω ^ 2 - γ ^ 2)))
      have h3 := (hasDerivAt_cos_mul ω s).const_mul x₀
      refine ((h1.add h2).add h3).congr_deriv ?_
      simp only [periodicOscillatorMom_def, hω_def]
      field_simp [hω_ne, hm_ne]
      ring
    have hp_d : HasDerivAt (periodicOscillatorMom m k_p k_D γ x₀ p₀)
        (-((k_p + k_D) * periodicOscillatorPos m k_p k_D γ x₀ p₀ s - k_D * Real.sin (γ * s)))
        s := by
      have h1 := (hasDerivAt_cos_mul γ s).const_mul ((γ * k_D / m) / (ω ^ 2 - γ ^ 2))
      have h2 := (hasDerivAt_cos_mul ω s).const_mul (p₀ / m - (γ * k_D / m) / (ω ^ 2 - γ ^ 2))
      have h3 := (hasDerivAt_sin_mul ω s).const_mul (ω * x₀)
      refine (((h1.add h2).sub h3).const_mul m).congr_deriv ?_
      simp only [periodicOscillatorPos_def, hω_def]
      have hk_eq : k_p + k_D = m * ω ^ 2 := by rw [hω2]; field_simp [hm_ne]
      rw [hk_eq]
      field_simp [hω_ne, hm_ne, hdenom]
      ring
    exact hx_d.prodMk hp_d
  have heq := (stdSymplecticForm (V := ℝ)).eq_timeDependentHamiltonianFlow
    (periodicOscillatorHam m k_p k_D γ) hX hode 0 t
  have h0 : periodicOscillatorTraj m k_p k_D γ x₀ p₀ 0 = (x₀, p₀) := by
    ext <;> simp only [periodicOscillatorTraj_def, periodicOscillatorPos_def,
      periodicOscillatorMom_def, mul_zero, Real.sin_zero, Real.cos_zero]
    · ring
    · field_simp [hm_ne]; ring
  rw [h0] at heq
  exact heq.symm

/-- Explicit non-resonant Jarzynski work `W_J(γ; x₀, v₀)` (Eq. 3.13) with
`k = k_p + k_D`, `ω = √(k / m)`, and `v₀ = p₀ / m`. -/
def periodicOscillatorWork (m k_p k_D γ τ x₀ p₀ : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  let v₀ := p₀ / m
  k_D / 4 * (1 - (k_D / m) / (ω ^ 2 - γ ^ 2)) * (1 - Real.cos (2 * γ * τ)) -
    (k_D * γ) / (ω ^ 2 - γ ^ 2) * (v₀ - (k_D * γ / m) / (ω ^ 2 - γ ^ 2)) *
      (1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
        Real.cos (γ * τ) * Real.cos (ω * τ)) +
    x₀ * ((k_D * γ * ω) / (ω ^ 2 - γ ^ 2) *
      (γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ) -
        Real.cos (γ * τ) * Real.sin (ω * τ)))

/-- Defining equation for `periodicOscillatorWork`. -/
theorem periodicOscillatorWork_def (m k_p k_D γ τ x₀ p₀ : ℝ) :
    periodicOscillatorWork m k_p k_D γ τ x₀ p₀ =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      let v₀ := p₀ / m
      k_D / 4 * (1 - (k_D / m) / (ω ^ 2 - γ ^ 2)) * (1 - Real.cos (2 * γ * τ)) -
        (k_D * γ) / (ω ^ 2 - γ ^ 2) * (v₀ - (k_D * γ / m) / (ω ^ 2 - γ ^ 2)) *
          (1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
            Real.cos (γ * τ) * Real.cos (ω * τ)) +
        x₀ * ((k_D * γ * ω) / (ω ^ 2 - γ ^ 2) *
          (γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ) -
            Real.cos (γ * τ) * Real.sin (ω * τ))) := by rfl

private lemma integral_sin_mul_cos_ne {ω γ : ℝ} (hω : ω ≠ 0) (h : ω ^ 2 - γ ^ 2 ≠ 0) (τ : ℝ) :
    ∫ t in (0 : ℝ)..τ, Real.sin (ω * t) * Real.cos (γ * t) =
      ω / (ω ^ 2 - γ ^ 2) * (1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
        Real.cos (γ * τ) * Real.cos (ω * τ)) := by
  let F : ℝ → ℝ := fun t ↦ ω / (ω ^ 2 - γ ^ 2) *
    (1 - γ / ω * Real.sin (γ * t) * Real.sin (ω * t) - Real.cos (γ * t) * Real.cos (ω * t))
  have hderiv : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt F (Real.sin (ω * t) * Real.cos (γ * t)) t := by
    intro t _
    have h1 := ((hasDerivAt_sin_mul γ t).const_mul (γ / ω)).mul (hasDerivAt_sin_mul ω t)
    have h2 := (hasDerivAt_cos_mul γ t).mul (hasDerivAt_cos_mul ω t)
    refine ((((hasDerivAt_const t (1 : ℝ)).sub h1).sub h2).const_mul
      (ω / (ω ^ 2 - γ ^ 2))).congr_deriv ?_
    field_simp [hω, h]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.sin (ω * t) * Real.cos (γ * t)) volume 0 τ :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (ω * t) * Real.cos (γ * t)).intervalIntegrable
      0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, mul_one, sub_self]

private lemma integral_cos_mul_cos_ne {ω γ : ℝ} (hω : ω ≠ 0) (h : ω ^ 2 - γ ^ 2 ≠ 0) (τ : ℝ) :
    ∫ t in (0 : ℝ)..τ, Real.cos (ω * t) * Real.cos (γ * t) =
      -(ω / (ω ^ 2 - γ ^ 2)) * (γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ) -
        Real.cos (γ * τ) * Real.sin (ω * τ)) := by
  let F : ℝ → ℝ := fun t ↦ -(ω / (ω ^ 2 - γ ^ 2)) *
    (γ / ω * Real.sin (γ * t) * Real.cos (ω * t) - Real.cos (γ * t) * Real.sin (ω * t))
  have hderiv : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt F (Real.cos (ω * t) * Real.cos (γ * t)) t := by
    intro t _
    have h1 := ((hasDerivAt_sin_mul γ t).const_mul (γ / ω)).mul (hasDerivAt_cos_mul ω t)
    have h2 := (hasDerivAt_cos_mul γ t).mul (hasDerivAt_sin_mul ω t)
    refine ((h1.sub h2).const_mul (-(ω / (ω ^ 2 - γ ^ 2)))).congr_deriv ?_
    field_simp [hω, h]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (ω * t) * Real.cos (γ * t)) volume 0 τ :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (ω * t) * Real.cos (γ * t)).intervalIntegrable
      0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, sub_self, sub_zero]

/-- **Explicit non-resonant Jarzynski work (Eq. 3.13)**: evaluates `jarzynskiWork` along the
non-resonant Hamiltonian flow to `periodicOscillatorWork`. -/
theorem jarzynskiWork_periodicOscillatorHam_eq_work {m k_p k_D γ : ℝ} (hm : 0 < m)
    (hk : 0 < k_p + k_D) (hγ0 : 0 ≤ γ) (hγ : γ ≠ Real.sqrt ((k_p + k_D) / m)) {K : ℝ≥0}
    (hX : LipschitzWith K ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
      (periodicOscillatorHam m k_p k_D γ))) (τ x₀ p₀ : ℝ) :
    jarzynskiWork (stdSymplecticForm (V := ℝ)) (periodicOscillatorHam m k_p k_D γ) hX τ (x₀, p₀) =
      periodicOscillatorWork m k_p k_D γ τ x₀ p₀ := by
  let ω := Real.sqrt ((k_p + k_D) / m)
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hdenom : ω ^ 2 - γ ^ 2 ≠ 0 := omega_sq_sub_gamma_sq_ne_zero hm hk hγ0 hγ
  rw [jarzynskiWork_periodicOscillatorHam_eq_integral]
  have hpos_eq : ∀ t : ℝ,
      ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
        (periodicOscillatorHam m k_p k_D γ) hX 0 t (x₀, p₀)).1 =
      periodicOscillatorPos m k_p k_D γ x₀ p₀ t := fun t ↦ by
    rw [periodicOscillatorFlow_eq_traj hm hk hγ0 hγ hX x₀ p₀ t, periodicOscillatorTraj_def]
  simp_rw [hpos_eq, periodicOscillatorPos_def]
  set c₁ := (k_D / m) / (ω ^ 2 - γ ^ 2)
  set c₂ := 1 / ω * (p₀ / m - (γ * k_D / m) / (ω ^ 2 - γ ^ 2))
  have hsplit : (fun t : ℝ ↦ (c₁ * Real.sin (γ * t) + c₂ * Real.sin (ω * t) +
        x₀ * Real.cos (ω * t)) * Real.cos (γ * t)) =
      fun t : ℝ ↦ (c₁ * (Real.sin (γ * t) * Real.cos (γ * t)) +
        c₂ * (Real.sin (ω * t) * Real.cos (γ * t))) +
        x₀ * (Real.cos (ω * t) * Real.cos (γ * t)) := by ext t; ring
  have hi₁ : IntervalIntegrable (fun t : ℝ ↦ c₁ * (Real.sin (γ * t) * Real.cos (γ * t)))
      volume 0 τ := (by fun_prop : Continuous _).intervalIntegrable 0 τ
  have hi₂ : IntervalIntegrable (fun t : ℝ ↦ c₂ * (Real.sin (ω * t) * Real.cos (γ * t)))
      volume 0 τ := (by fun_prop : Continuous _).intervalIntegrable 0 τ
  have hi₃ : IntervalIntegrable (fun t : ℝ ↦ x₀ * (Real.cos (ω * t) * Real.cos (γ * t)))
      volume 0 τ := (by fun_prop : Continuous _).intervalIntegrable 0 τ
  rw [hsplit, intervalIntegral.integral_add (hi₁.add hi₂) hi₃,
    intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hI1 : k_D * γ * (c₁ * ∫ t in (0 : ℝ)..τ, Real.sin (γ * t) * Real.cos (γ * t)) =
      c₁ * (k_D / 4 * (1 - Real.cos (2 * γ * τ))) := by
    have hmul : k_D * γ * ∫ t in (0 : ℝ)..τ, Real.sin (γ * t) * Real.cos (γ * t) =
        ∫ t in (0 : ℝ)..τ, k_D * γ * Real.sin (γ * t) * Real.cos (γ * t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [show k_D * γ * (c₁ * ∫ t in (0 : ℝ)..τ, Real.sin (γ * t) * Real.cos (γ * t)) =
      c₁ * (k_D * γ * ∫ t in (0 : ℝ)..τ, Real.sin (γ * t) * Real.cos (γ * t)) by ring,
      hmul, integral_sin_mul_cos_mul]
  rw [mul_add, mul_add, hI1, integral_sin_mul_cos_ne hω_ne hdenom τ,
    integral_cos_mul_cos_ne hω_ne hdenom τ, periodicOscillatorWork_def]
  dsimp only [c₁, c₂, ω]
  field_simp [hω_ne, hdenom]
  ring

/-! ### 3. Full Canonical JE, Eq. (B.3) Simplification, and Truncated Ensemble (Eq. 3.14, App. B) -/

/-- Full canonical partition function of `periodicOscillatorHam` at time `t = 0`:
`Z_0 = 2 π / (β ω)` where `ω = √((k_p + k_D) / m)`. -/
theorem canonicalPartition_periodicOscillatorHam_zero {β m k_p k_D γ : ℝ} (hβ : 0 < β)
    (hm : 0 < m) (hk : 0 < k_p + k_D) :
    canonicalPartition volume β (periodicOscillatorHam m k_p k_D γ 0) =
      2 * Real.pi / (β * Real.sqrt ((k_p + k_D) / m)) := by
  rw [canonicalPartition_def, Measure.volume_eq_prod]
  let fx : ℝ → ℝ := fun x ↦ Real.exp (0 * x - (β * (k_p + k_D) / 2) * x ^ 2)
  let fp : ℝ → ℝ := fun p ↦ Real.exp (0 * p - (β / (2 * m)) * p ^ 2)
  have hpt : (fun z : ℝ × ℝ ↦ Real.exp (-β * periodicOscillatorHam m k_p k_D γ 0 z)) =
      fun z : ℝ × ℝ ↦ fx z.1 * fp z.2 := by
    ext ⟨x, p⟩; simp only [fx, fp]
    rw [← Real.exp_add, periodicOscillatorHam_apply]
    congr 1; simp only [mul_zero, Real.sin_zero, zero_sub, neg_sq]; ring
  rw [hpt, MeasureTheory.integral_prod_mul fx fp]
  dsimp only [fx, fp]
  rw [Real.integral_exp_linear_sub_sq (by positivity) 0,
    Real.integral_exp_linear_sub_sq (by positivity) 0]
  simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
  exact sqrt_gaussian_prod hβ hk hm

/-- Full canonical partition function of `periodicOscillatorHam` at time `τ`:
`Z_τ = exp (-β k_D k_p sin²(γ τ) / (2 k)) * Z_0`. -/
theorem canonicalPartition_periodicOscillatorHam {β m k_p k_D γ τ : ℝ} (hβ : 0 < β)
    (hm : 0 < m) (hk : 0 < k_p + k_D) :
    canonicalPartition volume β (periodicOscillatorHam m k_p k_D γ τ) =
      Real.exp (-β * k_D * k_p * (Real.sin (γ * τ)) ^ 2 / (2 * (k_p + k_D))) *
        (2 * Real.pi / (β * Real.sqrt ((k_p + k_D) / m))) := by
  rw [canonicalPartition_def, Measure.volume_eq_prod]
  let fx : ℝ → ℝ :=
    fun x ↦ Real.exp (β * k_D * Real.sin (γ * τ) * x - (β * (k_p + k_D) / 2) * x ^ 2)
  let fp : ℝ → ℝ := fun p ↦ Real.exp (0 * p - (β / (2 * m)) * p ^ 2)
  have hpt : (fun z : ℝ × ℝ ↦ Real.exp (-β * periodicOscillatorHam m k_p k_D γ τ z)) =
      fun z : ℝ × ℝ ↦ Real.exp (-β * k_D / 2 * Real.sin (γ * τ) ^ 2) * (fx z.1 * fp z.2) := by
    ext ⟨x, p⟩; simp only [fx, fp]
    rw [← Real.exp_add, ← Real.exp_add, periodicOscillatorHam_apply]; congr 1; ring
  rw [hpt, integral_const_mul, MeasureTheory.integral_prod_mul fx fp]
  dsimp only [fx, fp]
  rw [Real.integral_exp_linear_sub_sq (by positivity) (β * k_D * Real.sin (γ * τ)),
    Real.integral_exp_linear_sub_sq (by positivity) 0]
  simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
  have hexp : Real.exp (-β * k_D / 2 * Real.sin (γ * τ) ^ 2) *
      Real.exp ((β * k_D * Real.sin (γ * τ)) ^ 2 / (4 * (β * (k_p + k_D) / 2))) =
      Real.exp (-β * k_D * k_p * Real.sin (γ * τ) ^ 2 / (2 * (k_p + k_D))) := by
    rw [← Real.exp_add]; congr 1; field_simp [hβ.ne', hk.ne']; ring
  rw [show Real.exp (-β * k_D / 2 * Real.sin (γ * τ) ^ 2) *
      (Real.sqrt (Real.pi / (β * (k_p + k_D) / 2)) *
        Real.exp ((β * k_D * Real.sin (γ * τ)) ^ 2 / (4 * (β * (k_p + k_D) / 2))) *
        Real.sqrt (Real.pi / (β / (2 * m)))) =
      (Real.exp (-β * k_D / 2 * Real.sin (γ * τ) ^ 2) *
        Real.exp ((β * k_D * Real.sin (γ * τ)) ^ 2 / (4 * (β * (k_p + k_D) / 2)))) *
        (Real.sqrt (Real.pi / (β * (k_p + k_D) / 2)) *
          Real.sqrt (Real.pi / (β / (2 * m)))) by ring,
    hexp, sqrt_gaussian_prod hβ hk hm]

/-- **Full canonical Jarzynski equality for the periodically driven oscillator**:
`⟨exp (-β W_J)⟩_0 = exp (-β k_D k_p sin²(γ τ) / (2 k))`. Notice that once `B = sin (γ τ)` is
fixed, the full canonical average is completely independent of `γ` (lines 507–508), for both
non-resonant and resonant frequencies. -/
theorem canonicalAvg_exp_neg_jarzynskiWork_periodicOscillatorHam {β m k_p k_D γ τ : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hk : 0 < k_p + k_D) {K : ℝ≥0}
    (hX : LipschitzWith K ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
      (periodicOscillatorHam m k_p k_D γ))) :
    canonicalAvg volume β (periodicOscillatorHam m k_p k_D γ 0)
        (fun Γ₀ ↦ Real.exp (-β * jarzynskiWork (stdSymplecticForm (V := ℝ))
          (periodicOscillatorHam m k_p k_D γ) hX τ Γ₀)) =
      Real.exp (-β * k_D * k_p * (Real.sin (γ * τ)) ^ 2 / (2 * (k_p + k_D))) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have hje := jarzynskiEquality volume (stdSymplecticForm (V := ℝ)) hX
    (contDiff_periodicOscillatorHam m k_p k_D γ) β τ
  rw [hje, canonicalPartition_periodicOscillatorHam hβ hm hk,
    canonicalPartition_periodicOscillatorHam_zero hβ hm hk]
  have hω : 0 < Real.sqrt ((k_p + k_D) / m) := Real.sqrt_pos.mpr (div_pos hk hm)
  have hZ0 : 2 * Real.pi / (β * Real.sqrt ((k_p + k_D) / m)) ≠ 0 := by positivity
  field_simp [hZ0]

/-- Exponential prefactor `I_exp` (Appendix B, Eq. B.3) in the non-resonant
regime `γ ≠ ω`. -/
def periodicTruncIexp (β m k_p k_D γ τ : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  let S := 1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
    Real.cos (γ * τ) * Real.cos (ω * τ)
  let C := Real.cos (γ * τ) * Real.sin (ω * τ) -
    γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ)
  Real.exp (-(β * k_D) / 4 * (1 - (k_D / m) / (ω ^ 2 - γ ^ 2)) *
      (1 - Real.cos (2 * γ * τ)) -
    (β * k_D ^ 2 * γ ^ 2) / (ω ^ 2 - γ ^ 2) ^ 2 *
      (1 / m * S - 1 / (2 * m) * S ^ 2 - ω ^ 2 / (2 * k) * C ^ 2))

/-- Defining equation for `periodicTruncIexp`. -/
theorem periodicTruncIexp_def (β m k_p k_D γ τ : ℝ) :
    periodicTruncIexp β m k_p k_D γ τ =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      let S := 1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
        Real.cos (γ * τ) * Real.cos (ω * τ)
      let C := Real.cos (γ * τ) * Real.sin (ω * τ) -
        γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ)
      Real.exp (-(β * k_D) / 4 * (1 - (k_D / m) / (ω ^ 2 - γ ^ 2)) *
          (1 - Real.cos (2 * γ * τ)) -
        (β * k_D ^ 2 * γ ^ 2) / (ω ^ 2 - γ ^ 2) ^ 2 *
          (1 / m * S - 1 / (2 * m) * S ^ 2 - ω ^ 2 / (2 * k) * C ^ 2)) := by rfl

/-- **Algebraic simplification of Appendix B Eq. (B.3)**: `periodicTruncIexp` simplifies
identically to the full-canonical factor `exp (-β k_D k_p sin²(γ τ) / (2 k))`. -/
theorem periodicTruncIexp_eq (β : ℝ) {m k_p k_D γ : ℝ} (hm : 0 < m) (hk : 0 < k_p + k_D)
    (hγ0 : 0 ≤ γ) (hγ : γ ≠ Real.sqrt ((k_p + k_D) / m)) (τ : ℝ) :
    periodicTruncIexp β m k_p k_D γ τ =
      Real.exp (-β * k_D * k_p * (Real.sin (γ * τ)) ^ 2 / (2 * (k_p + k_D))) := by
  set ω := Real.sqrt ((k_p + k_D) / m)
  have hω_def : Real.sqrt ((k_p + k_D) / m) = ω := rfl
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hk_ne : k_p + k_D ≠ 0 := hk.ne'
  have hω2 : ω ^ 2 = (k_p + k_D) / m := Real.sq_sqrt (div_pos hk hm).le
  have hdenom : ω ^ 2 - γ ^ 2 ≠ 0 := omega_sq_sub_gamma_sq_ne_zero hm hk hγ0 hγ
  rw [periodicTruncIexp_def]
  have hcos2 : 1 - Real.cos (2 * γ * τ) = 2 * Real.sin (γ * τ) ^ 2 := by
    rw [show 2 * γ * τ = 2 * (γ * τ) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (γ * τ)]
  have hpy1 := Real.sin_sq_add_cos_sq (γ * τ)
  have hpy2 := Real.sin_sq_add_cos_sq (ω * τ)
  have hSC : let S := 1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
        Real.cos (γ * τ) * Real.cos (ω * τ)
      let C := Real.cos (γ * τ) * Real.sin (ω * τ) -
        γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ)
      1 / m * S - 1 / (2 * m) * S ^ 2 - ω ^ 2 / (2 * (k_p + k_D)) * C ^ 2 =
        (ω ^ 2 - γ ^ 2) / (2 * m * ω ^ 2) * Real.sin (γ * τ) ^ 2 := by
    intro S C
    rw [show ω ^ 2 / (2 * (k_p + k_D)) = 1 / (2 * m) by rw [hω2]; field_simp [hm_ne, hk_ne]]
    have hc_sq : Real.cos (γ * τ) ^ 2 = 1 - Real.sin (γ * τ) ^ 2 := by linarith
    have htrig : 2 * S - S ^ 2 - C ^ 2 = (1 - γ ^ 2 / ω ^ 2) * Real.sin (γ * τ) ^ 2 := by
      dsimp [S, C]
      calc 2 * (1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
            Real.cos (γ * τ) * Real.cos (ω * τ)) -
          (1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
            Real.cos (γ * τ) * Real.cos (ω * τ)) ^ 2 -
          (Real.cos (γ * τ) * Real.sin (ω * τ) -
            γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ)) ^ 2
          = 1 - Real.cos (γ * τ) ^ 2 * (Real.sin (ω * τ) ^ 2 + Real.cos (ω * τ) ^ 2) -
              (γ / ω) ^ 2 * Real.sin (γ * τ) ^ 2 *
                (Real.sin (ω * τ) ^ 2 + Real.cos (ω * τ) ^ 2) := by ring
        _ = (1 - γ ^ 2 / ω ^ 2) * Real.sin (γ * τ) ^ 2 := by rw [hpy2, hc_sq]; ring
    rw [show 1 / m * S - 1 / (2 * m) * S ^ 2 - 1 / (2 * m) * C ^ 2 =
      1 / (2 * m) * (2 * S - S ^ 2 - C ^ 2) by ring, htrig]
    field_simp [hm_ne, hω_ne]
  dsimp only
  simp only [hω_def]
  rw [hcos2, hSC]
  have hmω : k_p + k_D = m * ω ^ 2 := by rw [hω2]; field_simp [hm_ne]
  have hkp : k_p = m * ω ^ 2 - k_D := by linarith
  congr 1
  rw [hkp]
  field_simp [hm_ne, hk_ne, hω_ne, hdenom]
  ring

/-- Position finite-size correction factor `I_x` (Appendix B, Eq. B.5) via
`Real.symmetricErfRatio`. -/
def periodicTruncIx (β m k_p k_D γ L τ : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  let C := Real.cos (γ * τ) * Real.sin (ω * τ) -
    γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ)
  Real.symmetricErfRatio (Real.sqrt (β * k / 2) * L)
    ((β * k_D * γ * ω) / (ω ^ 2 - γ ^ 2) * C / Real.sqrt (2 * β * k))

/-- Defining equation for `periodicTruncIx`. -/
theorem periodicTruncIx_def (β m k_p k_D γ L τ : ℝ) :
    periodicTruncIx β m k_p k_D γ L τ =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      let C := Real.cos (γ * τ) * Real.sin (ω * τ) -
        γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ)
      Real.symmetricErfRatio (Real.sqrt (β * k / 2) * L)
        ((β * k_D * γ * ω) / (ω ^ 2 - γ ^ 2) * C / Real.sqrt (2 * β * k)) := by rfl

/-- Explicit error-function ratio formula of Appendix B Eq. (B.5). -/
theorem periodicTruncIx_eq_erf {β m k_p k_D γ L τ : ℝ} (hβ : 0 < β) (hk : 0 < k_p + k_D) :
    let k := k_p + k_D
    let ω := Real.sqrt (k / m)
    let C := Real.cos (γ * τ) * Real.sin (ω * τ) -
      γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ)
    periodicTruncIx β m k_p k_D γ L τ =
      (erf ((β * k * L - (β * k_D * γ * ω) / (ω ^ 2 - γ ^ 2) * C) / Real.sqrt (2 * β * k)) +
        erf ((β * k * L + (β * k_D * γ * ω) / (ω ^ 2 - γ ^ 2) * C) / Real.sqrt (2 * β * k))) /
        (2 * erf (Real.sqrt (β * k / 2) * L)) := by
  intro k ω C
  rw [periodicTruncIx_def, Real.symmetricErfRatio_def,
    sqrt_half_mul_eq hβ hk L, ← add_div, ← sub_div, add_comm]

/-- Momentum finite-size correction factor `I_p` (Appendix B, Eq. B.6) via
`Real.symmetricErfRatio`. -/
def periodicTruncIp (β m k_p k_D γ M τ : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  let S := 1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
    Real.cos (γ * τ) * Real.cos (ω * τ)
  Real.symmetricErfRatio (Real.sqrt (β / (2 * m)) * M)
    ((β * k_D * γ / m) / (ω ^ 2 - γ ^ 2) * S / Real.sqrt (2 * β / m))

/-- Defining equation for `periodicTruncIp`. -/
theorem periodicTruncIp_def (β m k_p k_D γ M τ : ℝ) :
    periodicTruncIp β m k_p k_D γ M τ =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      let S := 1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
        Real.cos (γ * τ) * Real.cos (ω * τ)
      Real.symmetricErfRatio (Real.sqrt (β / (2 * m)) * M)
        ((β * k_D * γ / m) / (ω ^ 2 - γ ^ 2) * S / Real.sqrt (2 * β / m)) := by rfl

/-- Explicit error-function ratio formula of Appendix B Eq. (B.6). -/
theorem periodicTruncIp_eq_erf {β m k_p k_D γ M τ : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    let k := k_p + k_D
    let ω := Real.sqrt (k / m)
    let S := 1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
      Real.cos (γ * τ) * Real.cos (ω * τ)
    periodicTruncIp β m k_p k_D γ M τ =
      (erf ((β / m * M - (β * k_D * γ / m) / (ω ^ 2 - γ ^ 2) * S) / Real.sqrt (2 * β / m)) +
        erf ((β / m * M + (β * k_D * γ / m) / (ω ^ 2 - γ ^ 2) * S) / Real.sqrt (2 * β / m))) /
        (2 * erf (Real.sqrt (β / (2 * m)) * M)) := by
  intro k ω S
  rw [periodicTruncIp_def, Real.symmetricErfRatio_def,
    sqrt_div_two_mul_eq hβ hm M, ← add_div, ← sub_div, add_comm]

private lemma truncatedOscillatorAvg_exp_affine {β k m L M : ℝ} (hβ : 0 < β) (hk : 0 < k)
    (hm : 0 < m) (hL : 0 < L) (hM : 0 < M) (c₀ a_x a_p : ℝ) :
    truncatedOscillatorAvg β k m L M (fun x p ↦ Real.exp (c₀ + a_x * x + a_p * p)) =
      Real.exp (c₀ + a_x ^ 2 / (2 * β * k) + a_p ^ 2 / (2 * β / m)) *
        Real.symmetricErfRatio (Real.sqrt (β * k / 2) * L) (a_x / Real.sqrt (2 * β * k)) *
        Real.symmetricErfRatio (Real.sqrt (β / (2 * m)) * M) (a_p / Real.sqrt (2 * β / m)) := by
  have hcx : 0 < β * k / 2 := by positivity
  have hcp : 0 < β / (2 * m) := by positivity
  have herfx : erf (Real.sqrt (β * k / 2) * L) ≠ 0 :=
    (erf_pos (mul_pos (Real.sqrt_pos.mpr hcx) hL)).ne'
  have herfp : erf (Real.sqrt (β / (2 * m)) * M) ≠ 0 :=
    (erf_pos (mul_pos (Real.sqrt_pos.mpr hcp) hM)).ne'
  have hrew : ∀ x p : ℝ,
      Real.exp (c₀ + a_x * x + a_p * p) * Real.exp (-β * (k * x ^ 2 + p ^ 2 / m) / 2) =
        (Real.exp c₀ * Real.exp (a_x * x - (β * k / 2) * x ^ 2)) *
          Real.exp (a_p * p - (β / (2 * m)) * p ^ 2) := fun x p ↦ by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hfact : ∫ x in (-L)..L, ∫ p in (-M)..M,
        Real.exp (c₀ + a_x * x + a_p * p) * Real.exp (-β * (k * x ^ 2 + p ^ 2 / m) / 2) =
      Real.exp c₀ * (∫ x in (-L)..L, Real.exp (a_x * x - (β * k / 2) * x ^ 2)) *
        (∫ p in (-M)..M, Real.exp (a_p * p - (β / (2 * m)) * p ^ 2)) := by
    simp_rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
  rw [truncatedOscillatorAvg_def, hfact, Real.integral_Icc_exp_linear_sub_sq hcx a_x L,
    Real.integral_Icc_exp_linear_sub_sq hcp a_p M, truncatedOscillatorPartition_eq hβ hk hm]
  have hsx : 2 * Real.sqrt (β * k / 2) = Real.sqrt (2 * β * k) := by
    rw [show (2 : ℝ) * β * k = 2 ^ 2 * (β * k / 2) by ring, Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq zero_le_two]
  have hsp : 2 * Real.sqrt (β / (2 * m)) = Real.sqrt (2 * β / m) := by
    rw [show (2 : ℝ) * β / m = 2 ^ 2 * (β / (2 * m)) by ring, Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq zero_le_two]
  rw [hsx, hsp, show 4 * (β * k / 2) = 2 * β * k by ring,
    show 4 * (β / (2 * m)) = 2 * β / m by ring,
    Real.symmetricErfRatio_def, Real.symmetricErfRatio_def, Real.exp_add, Real.exp_add]
  have hω : 0 < Real.sqrt (k / m) := Real.sqrt_pos.mpr (div_pos hk hm)
  have hpi : 2 * Real.pi / (β * Real.sqrt (k / m)) ≠ 0 := by positivity
  have hpref : Real.sqrt (Real.pi / (β * k / 2)) / 2 *
      Real.sqrt (Real.pi / (β / (2 * m))) / 2 * 4 =
      2 * Real.pi / (β * Real.sqrt (k / m)) := by
    rw [← sqrt_gaussian_prod hβ hk hm]; ring
  calc _ = ((Real.sqrt (Real.pi / (β * k / 2)) / 2 *
          Real.sqrt (Real.pi / (β / (2 * m))) / 2 * 4) /
          (2 * Real.pi / (β * Real.sqrt (k / m)))) *
          (Real.exp c₀ * Real.exp (a_x ^ 2 / (2 * β * k)) * Real.exp (a_p ^ 2 / (2 * β / m))) *
          ((erf (Real.sqrt (β * k / 2) * L + a_x / Real.sqrt (2 * β * k)) +
              erf (Real.sqrt (β * k / 2) * L - a_x / Real.sqrt (2 * β * k))) /
            (2 * erf (Real.sqrt (β * k / 2) * L))) *
          ((erf (Real.sqrt (β / (2 * m)) * M + a_p / Real.sqrt (2 * β / m)) +
              erf (Real.sqrt (β / (2 * m)) * M - a_p / Real.sqrt (2 * β / m))) /
            (2 * erf (Real.sqrt (β / (2 * m)) * M))) := by
        field_simp [hpi, herfx, herfp]; ring
    _ = _ := by rw [hpref, div_self hpi, one_mul]

/-- **Truncated ensemble expectation in the non-resonant regime (Eq. 3.14 / Appendix B)**:
`⟨exp (-β W_J)⟩_{0;L,M} = I_exp * I_x * I_p`. -/
theorem truncatedOscillatorAvg_periodicOscillatorWork_eq {β m k_p k_D γ L M τ : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hk : 0 < k_p + k_D) (hL : 0 < L) (hM : 0 < M) :
    truncatedOscillatorAvg β (k_p + k_D) m L M
        (fun x₀ p₀ ↦ Real.exp (-β * periodicOscillatorWork m k_p k_D γ τ x₀ p₀)) =
      periodicTruncIexp β m k_p k_D γ τ *
        periodicTruncIx β m k_p k_D γ L τ *
        periodicTruncIp β m k_p k_D γ M τ := by
  let ω := Real.sqrt ((k_p + k_D) / m)
  let S := 1 - γ / ω * Real.sin (γ * τ) * Real.sin (ω * τ) -
    Real.cos (γ * τ) * Real.cos (ω * τ)
  let C := Real.cos (γ * τ) * Real.sin (ω * τ) -
    γ / ω * Real.sin (γ * τ) * Real.cos (ω * τ)
  let c₀ := -(β * k_D) / 4 * (1 - (k_D / m) / (ω ^ 2 - γ ^ 2)) * (1 - Real.cos (2 * γ * τ)) -
    (β * k_D ^ 2 * γ ^ 2 / m) / (ω ^ 2 - γ ^ 2) ^ 2 * S
  let a_x := (β * k_D * γ * ω) / (ω ^ 2 - γ ^ 2) * C
  let a_p := (β * k_D * γ / m) / (ω ^ 2 - γ ^ 2) * S
  have hfun : (fun x₀ p₀ ↦ Real.exp (-β * periodicOscillatorWork m k_p k_D γ τ x₀ p₀)) =
      fun x₀ p₀ ↦ Real.exp (c₀ + a_x * x₀ + a_p * p₀) := by
    ext x₀ p₀; congr 1
    simp only [periodicOscillatorWork_def]; dsimp only [c₀, a_x, a_p, S, C, ω]
    rw [show (ω ^ 2 - γ ^ 2) ^ 2 = (ω ^ 2 - γ ^ 2) * (ω ^ 2 - γ ^ 2) by ring,
      div_mul_eq_div_div]; ring
  rw [hfun, truncatedOscillatorAvg_exp_affine hβ hk hm hL hM c₀ a_x a_p,
    periodicTruncIexp_def, periodicTruncIx_def, periodicTruncIp_def]
  congr 2; congr 1
  dsimp only [c₀, a_x, a_p, S, C, ω]
  field_simp [hm.ne', hk.ne', hβ.ne']
  ring

/-- Connects `truncatedOscillatorAvg` of the non-resonant Hamiltonian flow `jarzynskiWork` directly
to `periodicTruncIexp * periodicTruncIx * periodicTruncIp`. -/
theorem truncatedOscillatorAvg_periodic_jarzynskiWork_eq {β m k_p k_D γ L M τ : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hk : 0 < k_p + k_D) (hL : 0 < L) (hM : 0 < M)
    (hγ0 : 0 ≤ γ) (hγ : γ ≠ Real.sqrt ((k_p + k_D) / m)) {K : ℝ≥0}
    (hX : LipschitzWith K ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
      (periodicOscillatorHam m k_p k_D γ))) :
    truncatedOscillatorAvg β (k_p + k_D) m L M
        (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (stdSymplecticForm (V := ℝ))
          (periodicOscillatorHam m k_p k_D γ) hX τ (x₀, p₀))) =
      periodicTruncIexp β m k_p k_D γ τ *
        periodicTruncIx β m k_p k_D γ L τ *
        periodicTruncIp β m k_p k_D γ M τ := by
  have hpt : (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (stdSymplecticForm (V := ℝ))
        (periodicOscillatorHam m k_p k_D γ) hX τ (x₀, p₀))) =
      fun x₀ p₀ ↦ Real.exp (-β * periodicOscillatorWork m k_p k_D γ τ x₀ p₀) := by
    ext x₀ p₀
    rw [jarzynskiWork_periodicOscillatorHam_eq_work hm hk hγ0 hγ hX τ x₀ p₀]
  rw [hpt]
  exact truncatedOscillatorAvg_periodicOscillatorWork_eq hβ hm hk hL hM

/-! ### 4. Resonant Case (`γ = ω`, Eqs. 3.15–3.21) -/

/-- Resonant position trajectory `x(t; x₀, v₀)` (Eq. 3.15) when
`γ = ω = √((k_p + k_D) / m)`. -/
def resonantOscillatorPos (m k_p k_D x₀ p₀ t : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  let v₀ := p₀ / m
  x₀ * Real.cos (ω * t) + v₀ / ω * Real.sin (ω * t) +
    (k_D / m) / (2 * ω ^ 2) * (Real.sin (ω * t) - ω * t * Real.cos (ω * t))

/-- Defining equation for `resonantOscillatorPos`. -/
theorem resonantOscillatorPos_def (m k_p k_D x₀ p₀ t : ℝ) :
    resonantOscillatorPos m k_p k_D x₀ p₀ t =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      let v₀ := p₀ / m
      x₀ * Real.cos (ω * t) + v₀ / ω * Real.sin (ω * t) +
        (k_D / m) / (2 * ω ^ 2) * (Real.sin (ω * t) - ω * t * Real.cos (ω * t)) := by rfl

/-- Resonant momentum trajectory `p(t; x₀, p₀) = m * x'(t; x₀, p₀)`. -/
def resonantOscillatorMom (m k_p k_D x₀ p₀ t : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  let v₀ := p₀ / m
  m * (-ω * x₀ * Real.sin (ω * t) + v₀ * Real.cos (ω * t) +
    (k_D / m) / 2 * t * Real.sin (ω * t))

/-- Defining equation for `resonantOscillatorMom`. -/
theorem resonantOscillatorMom_def (m k_p k_D x₀ p₀ t : ℝ) :
    resonantOscillatorMom m k_p k_D x₀ p₀ t =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      let v₀ := p₀ / m
      m * (-ω * x₀ * Real.sin (ω * t) + v₀ * Real.cos (ω * t) +
        (k_D / m) / 2 * t * Real.sin (ω * t)) := by rfl

/-- Resonant phase-space trajectory `(x(t), p(t))`. -/
def resonantOscillatorTraj (m k_p k_D x₀ p₀ t : ℝ) : ℝ × ℝ :=
  (resonantOscillatorPos m k_p k_D x₀ p₀ t, resonantOscillatorMom m k_p k_D x₀ p₀ t)

/-- Defining equation for `resonantOscillatorTraj`. -/
theorem resonantOscillatorTraj_def (m k_p k_D x₀ p₀ t : ℝ) :
    resonantOscillatorTraj m k_p k_D x₀ p₀ t =
      (resonantOscillatorPos m k_p k_D x₀ p₀ t,
        resonantOscillatorMom m k_p k_D x₀ p₀ t) := by rfl

/-- **Solution of Hamilton's equations at resonance (Eq. 3.15)**: for `γ = ω = √((k_p + k_D)/m)`,
the explicit secularly growing trajectory equals `timeDependentHamiltonianFlow`. -/
theorem resonantOscillatorFlow_eq_traj {m k_p k_D : ℝ} (hm : 0 < m) (hk : 0 < k_p + k_D)
    {K : ℝ≥0} (hX : LipschitzWith K
      ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
        (periodicOscillatorHam m k_p k_D (Real.sqrt ((k_p + k_D) / m)))))
    (x₀ p₀ t : ℝ) :
    (stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
        (periodicOscillatorHam m k_p k_D (Real.sqrt ((k_p + k_D) / m))) hX 0 t (x₀, p₀) =
      resonantOscillatorTraj m k_p k_D x₀ p₀ t := by
  let ω := Real.sqrt ((k_p + k_D) / m)
  have hω_def : Real.sqrt ((k_p + k_D) / m) = ω := rfl
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hω2 : ω ^ 2 = (k_p + k_D) / m := Real.sq_sqrt (div_pos hk hm).le
  have hode : ∀ s : ℝ, HasDerivAt (resonantOscillatorTraj m k_p k_D x₀ p₀)
      ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (periodicOscillatorHam m k_p k_D ω s)
        (resonantOscillatorTraj m k_p k_D x₀ p₀ s)) s := by
    intro s
    rw [hamiltonianVectorField_periodicOscillatorHam, resonantOscillatorTraj_def]
    have hx_d : HasDerivAt (resonantOscillatorPos m k_p k_D x₀ p₀)
        (resonantOscillatorMom m k_p k_D x₀ p₀ s / m) s := by
      have h1 := (hasDerivAt_cos_mul ω s).const_mul x₀
      have h2 := (hasDerivAt_sin_mul ω s).const_mul (p₀ / m / ω)
      have hprod := ((hasDerivAt_id s).const_mul ω).mul (hasDerivAt_cos_mul ω s)
      have h3 := ((hasDerivAt_sin_mul ω s).sub hprod).const_mul ((k_D / m) / (2 * ω ^ 2))
      refine ((h1.add h2).add h3).congr_deriv ?_
      simp only [resonantOscillatorMom_def, hω_def, id_eq]
      field_simp [hω_ne, hm_ne]
      ring
    have hp_d : HasDerivAt (resonantOscillatorMom m k_p k_D x₀ p₀)
        (-((k_p + k_D) * resonantOscillatorPos m k_p k_D x₀ p₀ s - k_D * Real.sin (ω * s))) s := by
      have h1 := (hasDerivAt_sin_mul ω s).const_mul (-ω * x₀)
      have h2 := (hasDerivAt_cos_mul ω s).const_mul (p₀ / m)
      have h3 := (((hasDerivAt_id s).const_mul ((k_D / m) / 2)).mul (hasDerivAt_sin_mul ω s))
      refine (((h1.add h2).add h3).const_mul m).congr_deriv ?_
      simp only [resonantOscillatorPos_def, hω_def, id_eq]
      have hk_eq : k_p + k_D = m * ω ^ 2 := by rw [hω2]; field_simp [hm_ne]
      rw [hk_eq]
      field_simp [hω_ne, hm_ne]
      ring
    exact hx_d.prodMk hp_d
  have heq := (stdSymplecticForm (V := ℝ)).eq_timeDependentHamiltonianFlow
    (periodicOscillatorHam m k_p k_D ω) hX hode 0 t
  have h0 : resonantOscillatorTraj m k_p k_D x₀ p₀ 0 = (x₀, p₀) := by
    ext <;> simp only [resonantOscillatorTraj_def, resonantOscillatorPos_def,
      resonantOscillatorMom_def, mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, mul_one]
    · ring
    · field_simp [hm_ne]; ring
  rw [h0] at heq
  exact heq.symm

/-- Explicit resonant Jarzynski work `W_J^(res)(τ; x₀, v₀)` (Eq. 3.17)
with `k = k_p + k_D`, `ω = √(k / m)`, and `v₀ = p₀ / m`. -/
def resonantOscillatorWork (m k_p k_D τ x₀ p₀ : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  let v₀ := p₀ / m
  (k_D ^ 2 / m) / 8 * τ ^ 2 + (k_D ^ 2 / m) / (8 * ω) * τ * Real.sin (2 * ω * τ) +
    k_D / 4 * (1 - 3 / 4 * (k_D / m) / ω ^ 2) * (1 - Real.cos (2 * ω * τ)) -
    x₀ * (k_D / 2 * (ω * τ + 1 / 2 * Real.sin (2 * ω * τ))) -
    v₀ * (k_D / (4 * ω) * (1 - Real.cos (2 * ω * τ)))

/-- Defining equation for `resonantOscillatorWork`. -/
theorem resonantOscillatorWork_def (m k_p k_D τ x₀ p₀ : ℝ) :
    resonantOscillatorWork m k_p k_D τ x₀ p₀ =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      let v₀ := p₀ / m
      (k_D ^ 2 / m) / 8 * τ ^ 2 + (k_D ^ 2 / m) / (8 * ω) * τ * Real.sin (2 * ω * τ) +
        k_D / 4 * (1 - 3 / 4 * (k_D / m) / ω ^ 2) * (1 - Real.cos (2 * ω * τ)) -
        x₀ * (k_D / 2 * (ω * τ + 1 / 2 * Real.sin (2 * ω * τ))) -
        v₀ * (k_D / (4 * ω) * (1 - Real.cos (2 * ω * τ))) := by rfl

private lemma integral_resonant_integrand {ω : ℝ} (hω : ω ≠ 0) (τ x₀ v₀ c_d : ℝ) :
    ∫ t in (0 : ℝ)..τ,
        (x₀ * Real.cos (ω * t) + v₀ / ω * Real.sin (ω * t) +
          c_d * (Real.sin (ω * t) - ω * t * Real.cos (ω * t))) * Real.cos (ω * t) =
      x₀ * (τ / 2 + Real.sin (2 * ω * τ) / (4 * ω)) +
        v₀ / ω * ((1 - Real.cos (2 * ω * τ)) / (4 * ω)) +
        c_d * (3 / (8 * ω) * (1 - Real.cos (2 * ω * τ)) - ω * τ ^ 2 / 4 -
          τ * Real.sin (2 * ω * τ) / 4) := by
  let F : ℝ → ℝ := fun t ↦
    x₀ * (t / 2 + Real.sin (2 * ω * t) / (4 * ω)) +
      v₀ / ω * ((1 - Real.cos (2 * ω * t)) / (4 * ω)) +
      c_d * (3 / (8 * ω) * (1 - Real.cos (2 * ω * t)) - ω * t ^ 2 / 4 -
        t * Real.sin (2 * ω * t) / 4)
  have hderiv : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt F
      ((x₀ * Real.cos (ω * t) + v₀ / ω * Real.sin (ω * t) +
        c_d * (Real.sin (ω * t) - ω * t * Real.cos (ω * t))) * Real.cos (ω * t)) t := by
    intro t _
    have hs2 := hasDerivAt_sin_mul (2 * ω) t
    have hc2 := hasDerivAt_cos_mul (2 * ω) t
    have hA := ((hasDerivAt_id t).div_const 2).add (hs2.div_const (4 * ω))
    have hB := ((hasDerivAt_const t (1 : ℝ)).sub hc2).div_const (4 * ω)
    have hC1 := ((hasDerivAt_const t (1 : ℝ)).sub hc2).const_mul (3 / (8 * ω))
    have hC2 : HasDerivAt (fun u : ℝ ↦ ω * u ^ 2 / 4) (ω * (2 * t) / 4) t := by
      simpa using (((hasDerivAt_id t).pow 2).const_mul ω).div_const 4
    have hC3 := ((hasDerivAt_id t).mul hs2).div_const 4
    refine (((hA.const_mul x₀).add (hB.const_mul (v₀ / ω))).add
      (((hC1.sub hC2).sub hC3).const_mul c_d)).congr_deriv ?_
    have hsin2 : Real.sin (2 * ω * t) = 2 * Real.sin (ω * t) * Real.cos (ω * t) := by
      rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul]
    have hcos2 : Real.cos (2 * ω * t) = 2 * Real.cos (ω * t) ^ 2 - 1 := by
      rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
    simp only [id_eq]
    rw [hsin2, hcos2]
    field_simp [hω]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦
      (x₀ * Real.cos (ω * t) + v₀ / ω * Real.sin (ω * t) +
        c_d * (Real.sin (ω * t) - ω * t * Real.cos (ω * t))) * Real.cos (ω * t)) volume 0 τ :=
    (by fun_prop : Continuous _).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, zero_div, Real.sin_zero, Real.cos_zero, sub_self,
    zero_pow two_ne_zero, sub_zero, add_zero]

/-- **Explicit resonant Jarzynski work (Eq. 3.17)**: evaluates `jarzynskiWork` at resonance
`γ = √((k_p + k_D) / m)` to `resonantOscillatorWork`. -/
theorem jarzynskiWork_resonantOscillatorHam_eq_work {m k_p k_D : ℝ} (hm : 0 < m)
    (hk : 0 < k_p + k_D) {K : ℝ≥0} (hX : LipschitzWith K
      ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
        (periodicOscillatorHam m k_p k_D (Real.sqrt ((k_p + k_D) / m)))))
    (τ x₀ p₀ : ℝ) :
    jarzynskiWork (stdSymplecticForm (V := ℝ))
        (periodicOscillatorHam m k_p k_D (Real.sqrt ((k_p + k_D) / m))) hX τ (x₀, p₀) =
      resonantOscillatorWork m k_p k_D τ x₀ p₀ := by
  let ω := Real.sqrt ((k_p + k_D) / m)
  have hω_def : Real.sqrt ((k_p + k_D) / m) = ω := rfl
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  rw [jarzynskiWork_periodicOscillatorHam_eq_integral]
  have hpos_eq : ∀ t ∈ Set.uIcc 0 τ,
      ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
        (periodicOscillatorHam m k_p k_D ω) hX 0 t (x₀, p₀)).1 * Real.cos (ω * t) =
      (x₀ * Real.cos (ω * t) + p₀ / m / ω * Real.sin (ω * t) +
        (k_D / m) / (2 * ω ^ 2) * (Real.sin (ω * t) - ω * t * Real.cos (ω * t))) *
        Real.cos (ω * t) := fun t _ ↦ by
    rw [resonantOscillatorFlow_eq_traj hm hk hX x₀ p₀ t, resonantOscillatorTraj_def,
      resonantOscillatorPos_def]
  rw [intervalIntegral.integral_congr hpos_eq,
    integral_resonant_integrand hω_ne τ x₀ (p₀ / m) ((k_D / m) / (2 * ω ^ 2)),
    resonantOscillatorWork_def]
  dsimp only
  simp only [hω_def]
  field_simp [hω_ne]
  ring

/-- Resonant full-canonical Jarzynski identity written in the exponential form of Eq. (3.19):
`⟨exp (-β W_J)⟩_0 = exp (β k_D / 2 * (k_D / k - 1) * sin²(ω τ))`. -/
theorem canonicalAvg_exp_neg_resonant_jarzynskiWork_eq {β m k_p k_D τ : ℝ} (hβ : 0 < β)
    (hm : 0 < m) (hk : 0 < k_p + k_D) {K : ℝ≥0} (hX : LipschitzWith K
      ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
        (periodicOscillatorHam m k_p k_D (Real.sqrt ((k_p + k_D) / m))))) :
    canonicalAvg volume β (periodicOscillatorHam m k_p k_D (Real.sqrt ((k_p + k_D) / m)) 0)
        (fun Γ₀ ↦ Real.exp (-β * jarzynskiWork (stdSymplecticForm (V := ℝ))
          (periodicOscillatorHam m k_p k_D (Real.sqrt ((k_p + k_D) / m))) hX τ Γ₀)) =
      Real.exp (β * k_D / 2 * (k_D / (k_p + k_D) - 1) *
        (Real.sin (Real.sqrt ((k_p + k_D) / m) * τ)) ^ 2) := by
  rw [canonicalAvg_exp_neg_jarzynskiWork_periodicOscillatorHam hβ hm hk hX]
  congr 1; field_simp [hk.ne']; ring

/-- Resonant infinite-reservoir factor `I_exp^(res)` (Eq. 3.19). -/
def resonantTruncIexp (β k_p k_D m τ : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  Real.exp (β * k_D / 2 * (k_D / k - 1) * (Real.sin (ω * τ)) ^ 2)

/-- Defining equation for `resonantTruncIexp`. -/
theorem resonantTruncIexp_def (β k_p k_D m τ : ℝ) :
    resonantTruncIexp β k_p k_D m τ =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      Real.exp (β * k_D / 2 * (k_D / k - 1) * (Real.sin (ω * τ)) ^ 2) := by rfl

/-- Equivalent nonpositive-exponent form `exp (-β k_D k_p sin²(ω τ) / (2 k))` of
`resonantTruncIexp`. -/
theorem resonantTruncIexp_eq (β k_p k_D m τ : ℝ) (hk : k_p + k_D ≠ 0) :
    resonantTruncIexp β k_p k_D m τ =
      Real.exp (-β * k_D * k_p * (Real.sin (Real.sqrt ((k_p + k_D) / m) * τ)) ^ 2 /
        (2 * (k_p + k_D))) := by
  rw [resonantTruncIexp_def]; field_simp [hk]; ring_nf

/-- Resonant position cutoff factor `I_x^(res)` (Eq. 3.20) via
`Real.symmetricErfRatio`. -/
def resonantTruncIx (β k_p k_D m L τ : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  Real.symmetricErfRatio (Real.sqrt (β * k / 2) * L)
    (β * k_D / 2 * (ω * τ + 1 / 2 * Real.sin (2 * ω * τ)) / Real.sqrt (2 * β * k))

/-- Defining equation for `resonantTruncIx`. -/
theorem resonantTruncIx_def (β k_p k_D m L τ : ℝ) :
    resonantTruncIx β k_p k_D m L τ =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      Real.symmetricErfRatio (Real.sqrt (β * k / 2) * L)
        (β * k_D / 2 * (ω * τ + 1 / 2 * Real.sin (2 * ω * τ)) / Real.sqrt (2 * β * k)) := by
  rfl

/-- Explicit error-function ratio formula of Eq. (3.20). -/
theorem resonantTruncIx_eq_erf {β k_p k_D m L τ : ℝ} (hβ : 0 < β) (hk : 0 < k_p + k_D) :
    let k := k_p + k_D
    let ω := Real.sqrt (k / m)
    resonantTruncIx β k_p k_D m L τ =
      (erf ((β * k * L - β * k_D / 2 * (ω * τ + 1 / 2 * Real.sin (2 * ω * τ))) /
          Real.sqrt (2 * β * k)) +
        erf ((β * k * L + β * k_D / 2 * (ω * τ + 1 / 2 * Real.sin (2 * ω * τ))) /
          Real.sqrt (2 * β * k))) /
        (2 * erf (Real.sqrt (β * k / 2) * L)) := by
  intro k ω
  rw [resonantTruncIx_def, Real.symmetricErfRatio_def,
    sqrt_half_mul_eq hβ hk L, ← add_div, ← sub_div, add_comm]

/-- Resonant momentum cutoff factor `I_p^(res)` (Eq. 3.21) via
`Real.symmetricErfRatio`. -/
def resonantTruncIp (β k_p k_D m M τ : ℝ) : ℝ :=
  let k := k_p + k_D
  let ω := Real.sqrt (k / m)
  Real.symmetricErfRatio (Real.sqrt (β / (2 * m)) * M)
    ((β * k_D / m) / (4 * ω) * (1 - Real.cos (2 * ω * τ)) / Real.sqrt (2 * β / m))

/-- Defining equation for `resonantTruncIp`. -/
theorem resonantTruncIp_def (β k_p k_D m M τ : ℝ) :
    resonantTruncIp β k_p k_D m M τ =
      let k := k_p + k_D
      let ω := Real.sqrt (k / m)
      Real.symmetricErfRatio (Real.sqrt (β / (2 * m)) * M)
        ((β * k_D / m) / (4 * ω) * (1 - Real.cos (2 * ω * τ)) / Real.sqrt (2 * β / m)) := by
  rfl

/-- Explicit error-function ratio formula of Eq. (3.21). -/
theorem resonantTruncIp_eq_erf {β k_p k_D m M τ : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    let k := k_p + k_D
    let ω := Real.sqrt (k / m)
    resonantTruncIp β k_p k_D m M τ =
      (erf ((β / m * M - (β * k_D / m) / (4 * ω) * (1 - Real.cos (2 * ω * τ))) /
          Real.sqrt (2 * β / m)) +
        erf ((β / m * M + (β * k_D / m) / (4 * ω) * (1 - Real.cos (2 * ω * τ))) /
          Real.sqrt (2 * β / m))) /
        (2 * erf (Real.sqrt (β / (2 * m)) * M)) := by
  intro k ω
  rw [resonantTruncIp_def, Real.symmetricErfRatio_def,
    sqrt_div_two_mul_eq hβ hm M, ← add_div, ← sub_div, add_comm]

/-- Product `I_exp^(res) * I_x^(res) * I_p^(res)` representing the truncated resonant Jarzynski
expectation (Eq. 3.18). -/
def resonantTruncAvg (β k_p k_D m L M τ : ℝ) : ℝ :=
  resonantTruncIexp β k_p k_D m τ *
    resonantTruncIx β k_p k_D m L τ *
    resonantTruncIp β k_p k_D m M τ

/-- Defining equation for `resonantTruncAvg`. -/
theorem resonantTruncAvg_def (β k_p k_D m L M τ : ℝ) :
    resonantTruncAvg β k_p k_D m L M τ =
      resonantTruncIexp β k_p k_D m τ *
        resonantTruncIx β k_p k_D m L τ *
        resonantTruncIp β k_p k_D m M τ := by rfl

/-- **Truncated resonant Jarzynski expectation (Eqs. 3.18–3.21)**:
`⟨exp (-β W_J)⟩_{0;L,M}^(res) = I_exp^(res) * I_x^(res) * I_p^(res)`. -/
theorem truncatedOscillatorAvg_resonantOscillatorWork_eq {β k_p k_D m L M τ : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hk : 0 < k_p + k_D) (hL : 0 < L) (hM : 0 < M) :
    truncatedOscillatorAvg β (k_p + k_D) m L M
        (fun x₀ p₀ ↦ Real.exp (-β * resonantOscillatorWork m k_p k_D τ x₀ p₀)) =
      resonantTruncAvg β k_p k_D m L M τ := by
  set ω := Real.sqrt ((k_p + k_D) / m)
  have hω_def : Real.sqrt ((k_p + k_D) / m) = ω := rfl
  have hm_ne : m ≠ 0 := hm.ne'
  have hk_ne : k_p + k_D ≠ 0 := hk.ne'
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hω2 : ω ^ 2 = (k_p + k_D) / m := Real.sq_sqrt (div_pos hk hm).le
  let c₀ := -β * ((k_D ^ 2 / m) / 8 * τ ^ 2 + (k_D ^ 2 / m) / (8 * ω) * τ * Real.sin (2 * ω * τ) +
    k_D / 4 * (1 - 3 / 4 * (k_D / m) / ω ^ 2) * (1 - Real.cos (2 * ω * τ)))
  let a_x := β * k_D / 2 * (ω * τ + 1 / 2 * Real.sin (2 * ω * τ))
  let a_p := (β * k_D / m) / (4 * ω) * (1 - Real.cos (2 * ω * τ))
  have hfun : (fun x₀ p₀ ↦ Real.exp (-β * resonantOscillatorWork m k_p k_D τ x₀ p₀)) =
      fun x₀ p₀ ↦ Real.exp (c₀ + a_x * x₀ + a_p * p₀) := by
    ext x₀ p₀; congr 1; simp only [resonantOscillatorWork_def]; dsimp only [c₀, a_x, a_p, ω]; ring
  rw [hfun, truncatedOscillatorAvg_exp_affine hβ hk hm hL hM c₀ a_x a_p,
    resonantTruncAvg_def, resonantTruncIexp_def, resonantTruncIx_def, resonantTruncIp_def]
  congr 2; congr 1
  dsimp only [c₀, a_x, a_p, ω]
  simp only [hω_def]
  have hcos2 : 1 - Real.cos (2 * ω * τ) = 2 * Real.sin (ω * τ) ^ 2 := by
    rw [show 2 * ω * τ = 2 * (ω * τ) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (ω * τ)]
  have hpy := Real.sin_sq_add_cos_sq (2 * ω * τ)
  have hcos_sq : Real.sin (2 * ω * τ) ^ 2 + (1 - Real.cos (2 * ω * τ)) ^ 2 =
      2 * (1 - Real.cos (2 * ω * τ)) := by
    calc Real.sin (2 * ω * τ) ^ 2 + (1 - Real.cos (2 * ω * τ)) ^ 2
        = (Real.sin (2 * ω * τ) ^ 2 + Real.cos (2 * ω * τ) ^ 2) + 1 -
            2 * Real.cos (2 * ω * τ) := by ring
      _ = 2 * (1 - Real.cos (2 * ω * τ)) := by rw [hpy]; ring
  have hk_rel : k_p + k_D = m * ω ^ 2 := by rw [hω2]; field_simp [hm_ne]
  have hkp : k_p = m * ω ^ 2 - k_D := by linarith
  have hstep : -β * ((k_D ^ 2 / m) / 8 * τ ^ 2 +
        (k_D ^ 2 / m) / (8 * ω) * τ * Real.sin (2 * ω * τ) +
        k_D / 4 * (1 - 3 / 4 * (k_D / m) / ω ^ 2) * (1 - Real.cos (2 * ω * τ))) +
      (β * k_D / 2 * (ω * τ + 1 / 2 * Real.sin (2 * ω * τ))) ^ 2 / (2 * β * (k_p + k_D)) +
      ((β * k_D / m) / (4 * ω) * (1 - Real.cos (2 * ω * τ))) ^ 2 / (2 * β / m) =
      -β * k_D / 4 * (1 - Real.cos (2 * ω * τ)) +
        β * k_D ^ 2 / (16 * m * ω ^ 2) *
          (3 * (1 - Real.cos (2 * ω * τ)) +
            1 / 2 * (Real.sin (2 * ω * τ) ^ 2 + (1 - Real.cos (2 * ω * τ)) ^ 2)) := by
    rw [hk_rel]; field_simp [hm_ne, hβ_ne, hω_ne]; ring
  rw [hstep, hcos_sq]
  have hfinal : -β * k_D / 4 * (1 - Real.cos (2 * ω * τ)) +
      β * k_D ^ 2 / (16 * m * ω ^ 2) *
        (3 * (1 - Real.cos (2 * ω * τ)) + 1 / 2 * (2 * (1 - Real.cos (2 * ω * τ)))) =
      (-β * k_D / 4 + β * k_D ^ 2 / (4 * (k_p + k_D))) * (1 - Real.cos (2 * ω * τ)) := by
    rw [hk_rel]; field_simp [hm_ne, hω_ne]; ring
  rw [hfinal, hcos2]
  field_simp [hk_ne]
  rw [hkp]
  ring

/-- Connects `truncatedOscillatorAvg` of the resonant Hamiltonian flow `jarzynskiWork` directly
to `resonantTruncAvg = resonantTruncIexp * resonantTruncIx * resonantTruncIp`. -/
theorem truncatedOscillatorAvg_resonant_jarzynskiWork_eq {β k_p k_D m L M τ : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hk : 0 < k_p + k_D) (hL : 0 < L) (hM : 0 < M) {K : ℝ≥0}
    (hX : LipschitzWith K ((stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
      (periodicOscillatorHam m k_p k_D (Real.sqrt ((k_p + k_D) / m))))) :
    truncatedOscillatorAvg β (k_p + k_D) m L M
        (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (stdSymplecticForm (V := ℝ))
          (periodicOscillatorHam m k_p k_D (Real.sqrt ((k_p + k_D) / m))) hX τ (x₀, p₀))) =
      resonantTruncAvg β k_p k_D m L M τ := by
  have hpt : (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (stdSymplecticForm (V := ℝ))
        (periodicOscillatorHam m k_p k_D (Real.sqrt ((k_p + k_D) / m))) hX τ (x₀, p₀))) =
      fun x₀ p₀ ↦ Real.exp (-β * resonantOscillatorWork m k_p k_D τ x₀ p₀) := by
    ext x₀ p₀; rw [jarzynskiWork_resonantOscillatorHam_eq_work hm hk hX τ x₀ p₀]
  rw [hpt]
  exact truncatedOscillatorAvg_resonantOscillatorWork_eq hβ hm hk hL hM

/-! ### 5. Resonant Qualitative Limits and Errata Repair (Lines 591–595) -/

/-- **Large-time resonant decay (line 593)**: for fixed positive parameters, `I_x^(res)(τ) → 0`
as `τ → +∞`. -/
theorem tendsto_resonantTruncIx_atTop_tau {β k_p k_D m L : ℝ} (hβ : 0 < β) (hk : 0 < k_p + k_D)
    (hkD : 0 < k_D) (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun τ : ℝ ↦ resonantTruncIx β k_p k_D m L τ) atTop (𝓝 0) := by
  simp only [resonantTruncIx_def]
  have hu : 0 < Real.sqrt (β * (k_p + k_D) / 2) * L :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hL
  have hω : 0 < Real.sqrt ((k_p + k_D) / m) := Real.sqrt_pos.mpr (div_pos hk hm)
  have hcoef : 0 < β * k_D / 2 / Real.sqrt (2 * β * (k_p + k_D)) := by positivity
  have hbase : Tendsto (fun τ : ℝ ↦ Real.sqrt ((k_p + k_D) / m) * τ - 1 / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop hω).atTop_add tendsto_const_nhds
  have hlin : Tendsto
      (fun τ : ℝ ↦ Real.sqrt ((k_p + k_D) / m) * τ +
        1 / 2 * Real.sin (2 * Real.sqrt ((k_p + k_D) / m) * τ)) atTop atTop := by
    refine tendsto_atTop_mono (fun τ ↦ ?_) hbase
    linarith [Real.neg_one_le_sin (2 * Real.sqrt ((k_p + k_D) / m) * τ)]
  have hv : Tendsto
      (fun τ : ℝ ↦ β * k_D / 2 * (Real.sqrt ((k_p + k_D) / m) * τ +
        1 / 2 * Real.sin (2 * Real.sqrt ((k_p + k_D) / m) * τ)) /
        Real.sqrt (2 * β * (k_p + k_D))) atTop atTop := by
    have hrew : (fun τ : ℝ ↦ β * k_D / 2 * (Real.sqrt ((k_p + k_D) / m) * τ +
        1 / 2 * Real.sin (2 * Real.sqrt ((k_p + k_D) / m) * τ)) /
        Real.sqrt (2 * β * (k_p + k_D))) =
        fun τ : ℝ ↦ (β * k_D / 2 / Real.sqrt (2 * β * (k_p + k_D))) *
          (Real.sqrt ((k_p + k_D) / m) * τ +
            1 / 2 * Real.sin (2 * Real.sqrt ((k_p + k_D) / m) * τ)) := by ext τ; ring
    rw [hrew]
    exact hlin.const_mul_atTop hcoef
  exact (Real.tendsto_symmetricErfRatio_atTop_right hu).comp hv

/-- **Small-time resonant limit**: for fixed positive parameters, `I_x^(res)(τ) → 1` (not `2`)
as `τ → 0`. -/
theorem tendsto_resonantTruncIx_nhds_zero_tau {β k_p k_D m L : ℝ} (hβ : 0 < β)
    (hk : 0 < k_p + k_D) (hL : 0 < L) :
    Tendsto (fun τ : ℝ ↦ resonantTruncIx β k_p k_D m L τ) (𝓝 0) (𝓝 1) := by
  simp only [resonantTruncIx_def]
  have hu : 0 < Real.sqrt (β * (k_p + k_D) / 2) * L :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hL
  let v : ℝ → ℝ := fun τ ↦ β * k_D / 2 * (Real.sqrt ((k_p + k_D) / m) * τ +
    1 / 2 * Real.sin (2 * Real.sqrt ((k_p + k_D) / m) * τ)) / Real.sqrt (2 * β * (k_p + k_D))
  have hv_cont : Continuous v := by fun_prop
  have hv_tend : Tendsto v (𝓝 0) (𝓝 0) := by
    simpa [v] using hv_cont.tendsto 0
  exact (Real.tendsto_symmetricErfRatio_nhds_zero_right hu).comp hv_tend

/-- **Large-cutoff resonant limit**: for fixed `τ` and positive parameters, `I_x^(res)(L) → 1`
(not `2`) as `L → +∞`. -/
theorem tendsto_resonantTruncIx_atTop_L {β k_p k_D m τ : ℝ} (hβ : 0 < β)
    (hk : 0 < k_p + k_D) :
    Tendsto (fun L : ℝ ↦ resonantTruncIx β k_p k_D m L τ) atTop (𝓝 1) := by
  simp only [resonantTruncIx_def]
  have hc : 0 < Real.sqrt (β * (k_p + k_D) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hu : Tendsto (fun L : ℝ ↦ Real.sqrt (β * (k_p + k_D) / 2) * L) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  exact (Real.tendsto_symmetricErfRatio_atTop_left _).comp hu

/-- **Sharp global bound for `I_x^(res)` (Errata repair for lines 592–593)**: for all positive
parameters and all `τ : ℝ`, `0 < I_x^(res) ≤ 1`. Thus `I_x^(res)` can never exceed `1` or
approach `2`. -/
theorem resonantTruncIx_pos_le_one {β k_p k_D m L : ℝ} (hβ : 0 < β) (hk : 0 < k_p + k_D)
    (hL : 0 < L) (τ : ℝ) :
    0 < resonantTruncIx β k_p k_D m L τ ∧ resonantTruncIx β k_p k_D m L τ ≤ 1 := by
  have hu : 0 < Real.sqrt (β * (k_p + k_D) / 2) * L :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hL
  rw [resonantTruncIx_def]
  exact ⟨Real.symmetricErfRatio_pos hu _, Real.symmetricErfRatio_le_one hu _⟩

/-- **Sharp global bound for `I_p^(res)`**: `0 < I_p^(res) ≤ 1` for all positive parameters and
all `τ : ℝ`. -/
theorem resonantTruncIp_pos_le_one {β k_p k_D m M : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hM : 0 < M) (τ : ℝ) :
    0 < resonantTruncIp β k_p k_D m M τ ∧ resonantTruncIp β k_p k_D m M τ ≤ 1 := by
  have hu : 0 < Real.sqrt (β / (2 * m)) * M := mul_pos (Real.sqrt_pos.mpr (by positivity)) hM
  rw [resonantTruncIp_def]
  exact ⟨Real.symmetricErfRatio_pos hu _, Real.symmetricErfRatio_le_one hu _⟩

/-- **Sharp global bound for `I_exp^(res)`**: `0 < I_exp^(res) ≤ 1` whenever `0 ≤ β, k_p, k_D`
and `0 < k_p + k_D`. -/
theorem resonantTruncIexp_pos_le_one {β k_p k_D m : ℝ} (hβ : 0 ≤ β) (hkp : 0 ≤ k_p)
    (hkD : 0 ≤ k_D) (hk : 0 < k_p + k_D) (τ : ℝ) :
    0 < resonantTruncIexp β k_p k_D m τ ∧ resonantTruncIexp β k_p k_D m τ ≤ 1 := by
  rw [resonantTruncIexp_eq β k_p k_D m τ hk.ne']
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  rw [show -β * k_D * k_p * (Real.sin (Real.sqrt ((k_p + k_D) / m) * τ)) ^ 2 /
      (2 * (k_p + k_D)) =
      -(β * k_D * k_p * (Real.sin (Real.sqrt ((k_p + k_D) / m) * τ)) ^ 2 /
        (2 * (k_p + k_D))) by ring]
  exact neg_nonpos.mpr (by positivity)

/-- **Sharp global bound for the truncated resonant Jarzynski expectation**: under all standing
positive parameter hypotheses, `0 < ⟨exp (-β W_J)⟩_{0;L,M}^(res) ≤ 1`. -/
theorem resonantTruncAvg_pos_le_one {β k_p k_D m L M : ℝ} (hβ : 0 < β) (hkp : 0 < k_p)
    (hkD : 0 < k_D) (hm : 0 < m) (hL : 0 < L) (hM : 0 < M) (τ : ℝ) :
    0 < resonantTruncAvg β k_p k_D m L M τ ∧ resonantTruncAvg β k_p k_D m L M τ ≤ 1 := by
  have hk : 0 < k_p + k_D := add_pos hkp hkD
  have ⟨he_pos, he_le⟩ := resonantTruncIexp_pos_le_one hβ.le hkp.le hkD.le hk (m := m) τ
  have ⟨hx_pos, hx_le⟩ := resonantTruncIx_pos_le_one hβ hk hL (m := m) τ
  have ⟨hp_pos, hp_le⟩ := resonantTruncIp_pos_le_one hβ hm hM (k_p := k_p) (k_D := k_D) τ
  rw [resonantTruncAvg_def]
  exact ⟨mul_pos (mul_pos he_pos hx_pos) hp_pos,
    mul_le_one_of_le_one (mul_le_one_of_le_one he_le hx_pos.le hx_le) hp_pos.le hp_le⟩

/-- Non-resonant truncated factors also satisfy `0 < I_x ≤ 1`, `0 < I_p ≤ 1`, and
`0 < ⟨exp (-β W_J)⟩_{0;L,M} ≤ 1`. -/
theorem periodicTrunc_pos_le_one {β m k_p k_D γ L M : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hkp : 0 < k_p) (hkD : 0 < k_D) (hL : 0 < L) (hM : 0 < M)
    (hγ0 : 0 ≤ γ) (hγ : γ ≠ Real.sqrt ((k_p + k_D) / m)) (τ : ℝ) :
    0 < periodicTruncIx β m k_p k_D γ L τ ∧ periodicTruncIx β m k_p k_D γ L τ ≤ 1 ∧
      0 < periodicTruncIp β m k_p k_D γ M τ ∧ periodicTruncIp β m k_p k_D γ M τ ≤ 1 ∧
      0 < periodicTruncIexp β m k_p k_D γ τ * periodicTruncIx β m k_p k_D γ L τ *
        periodicTruncIp β m k_p k_D γ M τ ∧
      periodicTruncIexp β m k_p k_D γ τ * periodicTruncIx β m k_p k_D γ L τ *
        periodicTruncIp β m k_p k_D γ M τ ≤ 1 := by
  have hk : 0 < k_p + k_D := add_pos hkp hkD
  have hux : 0 < Real.sqrt (β * (k_p + k_D) / 2) * L :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hL
  have hup : 0 < Real.sqrt (β / (2 * m)) * M := mul_pos (Real.sqrt_pos.mpr (by positivity)) hM
  have hx_pos : 0 < periodicTruncIx β m k_p k_D γ L τ := by
    rw [periodicTruncIx_def]; exact Real.symmetricErfRatio_pos hux _
  have hx_le : periodicTruncIx β m k_p k_D γ L τ ≤ 1 := by
    rw [periodicTruncIx_def]; exact Real.symmetricErfRatio_le_one hux _
  have hp_pos : 0 < periodicTruncIp β m k_p k_D γ M τ := by
    rw [periodicTruncIp_def]; exact Real.symmetricErfRatio_pos hup _
  have hp_le : periodicTruncIp β m k_p k_D γ M τ ≤ 1 := by
    rw [periodicTruncIp_def]; exact Real.symmetricErfRatio_le_one hup _
  have he_eq := periodicTruncIexp_eq β hm hk hγ0 hγ τ
  have he_pos : 0 < periodicTruncIexp β m k_p k_D γ τ := by rw [he_eq]; exact Real.exp_pos _
  have he_le : periodicTruncIexp β m k_p k_D γ τ ≤ 1 := by
    rw [he_eq, Real.exp_le_one_iff]
    rw [show -β * k_D * k_p * (Real.sin (γ * τ)) ^ 2 / (2 * (k_p + k_D)) =
        -(β * k_D * k_p * (Real.sin (γ * τ)) ^ 2 / (2 * (k_p + k_D))) by ring]
    exact neg_nonpos.mpr (by positivity)
  exact ⟨hx_pos, hx_le, hp_pos, hp_le, mul_pos (mul_pos he_pos hx_pos) hp_pos,
    mul_le_one_of_le_one (mul_le_one_of_le_one he_le hx_pos.le hx_le) hp_pos.le hp_le⟩

/-- **Concrete counterexample witness to lines 592–593 at `τ = 0`**: for `β = 1, k_p = 1,
k_D = 1, m = 1, L = 1, τ = 0`, we have `I_x^(res) = 1`, hence `I_x^(res) ≠ 2` and
`¬ (3 / 2 ≤ I_x^(res))`. -/
theorem resonantTruncIx_witness_zero :
    resonantTruncIx 1 1 1 1 1 0 = 1 ∧
      resonantTruncIx 1 1 1 1 1 0 ≠ 2 ∧
      ¬ (3 / 2 ≤ resonantTruncIx 1 1 1 1 1 0) := by
  have hval : resonantTruncIx 1 1 1 1 1 0 = 1 := by
    rw [resonantTruncIx_def]
    simp only [mul_zero, Real.sin_zero, zero_add, zero_div]
    exact Real.symmetricErfRatio_zero_right (by positivity)
  refine ⟨hval, ?_, ?_⟩ <;> linarith

/-- **Counterexample witness for arbitrary `L > 0` and `τ : ℝ`**: even for arbitrarily small `τ`
and arbitrarily large `L`, `0 < resonantTruncIx 1 1 1 1 L τ ≤ 1`, so it can never reach `3 / 2`
or `2`. -/
theorem resonantTruncIx_witness_arbitrary_L_tau {L : ℝ} (hL : 0 < L) (τ : ℝ) :
    0 < resonantTruncIx 1 1 1 1 L τ ∧
      resonantTruncIx 1 1 1 1 L τ ≤ 1 ∧
      resonantTruncIx 1 1 1 1 L τ ≠ 2 ∧
      ¬ (3 / 2 ≤ resonantTruncIx 1 1 1 1 L τ) := by
  have ⟨hpos, hle⟩ := resonantTruncIx_pos_le_one (β := 1) (k_p := 1) (k_D := 1) (m := 1)
    one_pos (by norm_num) hL τ
  refine ⟨hpos, hle, ?_, ?_⟩ <;> linarith

/-- **Source-error diagnosis**: at `τ = 0`, the numerator of `I_x^(res)` (`erf(u) + erf(u)`)
approaches `2` as `L → ∞`, while the normalizing denominator `2 * erf(u)` also approaches `2`,
so the ratio `I_x^(res)` remains identically `1` for every `L > 0`. -/
theorem resonantTruncIx_num_tendsto_two_while_ratio_one :
    (∀ {L : ℝ}, 0 < L → resonantTruncIx 1 1 1 1 L 0 = 1) ∧
      Tendsto (fun L : ℝ ↦
        erf ((1 * (1 + 1) * L - 0) / Real.sqrt (2 * 1 * (1 + 1))) +
          erf ((1 * (1 + 1) * L + 0) / Real.sqrt (2 * 1 * (1 + 1)))) atTop (𝓝 2) := by
  refine ⟨fun {L} hL ↦ ?_, ?_⟩
  · rw [resonantTruncIx_def]
    simp only [mul_zero, Real.sin_zero, zero_add, zero_div]
    exact Real.symmetricErfRatio_zero_right (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hL)
  · have hlin : Tendsto (fun L : ℝ ↦ (1 * (1 + 1) * L) / Real.sqrt (2 * 1 * (1 + 1)))
        atTop atTop := by
      have hrew : (fun L : ℝ ↦ (1 * (1 + 1) * L) / Real.sqrt (2 * 1 * (1 + 1))) =
          fun L : ℝ ↦ (2 / Real.sqrt 4) * L := by ext L; ring_nf
      rw [hrew]
      exact tendsto_id.const_mul_atTop (by positivity)
    have hp := tendsto_erf_atTop.comp hlin
    simpa [sub_zero, add_zero, one_add_one_eq_two] using hp.add hp

end Papers.arxiv_2305_14922

end
