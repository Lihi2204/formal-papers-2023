module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00497.Phi4Model
public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import PaperLib.Analysis.SpecialFunctions.Trigonometric.TanhCalculus
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Bogomolnyi Bounds, Conservation Laws, and Linearized Kink Spectrum

This module continues the formalization of Section 2 of S. Navarro-Obregón,
L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$ model*
(`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)), building on
`Papers.arxiv_2305_00497.Phi4Model`:

- Pointwise and global Bogomolnyi rearrangements, BPS equations `(2.3)`, vacuum, kink, and
  antikink solutions `(2.4)`, rest energy `4 / 3`, finite-energy asymptotic quantization, light-cone
  energy monotonicity and conservation, and dynamical conservation of topological charge.
- The linearized Pöschl–Teller operator `(2.5)–(2.6)`, discrete and continuum eigenmodes
  `(2.7)–(2.9)` (`etaZero`, `etaShape`, `etaRad`), exact eigenvalue equations, and asymptotic
  unit-amplitude plane-wave behavior.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open Real (sech)
open scoped Topology

/-! ## Bogomolnyi Rearrangement, BPS Equations, Vacua, Kink, Antikink, and Topological Charge -/

/-- Pointwise Bogomolnyi rearrangement for the kink sector. -/
theorem phi4StaticEnergyDensity_bogomolnyi_add (φ : ℝ → ℝ) (x : ℝ) :
    phi4StaticEnergyDensity φ x =
      1 / 2 * (deriv φ x + (φ x ^ 2 - 1)) ^ 2 + deriv φ x * (1 - φ x ^ 2) := by
  rw [phi4StaticEnergyDensity_apply]; ring

/-- Pointwise Bogomolnyi rearrangement for the antikink sector. -/
theorem phi4StaticEnergyDensity_bogomolnyi_sub (φ : ℝ → ℝ) (x : ℝ) :
    phi4StaticEnergyDensity φ x =
      1 / 2 * (deriv φ x - (φ x ^ 2 - 1)) ^ 2 - deriv φ x * (1 - φ x ^ 2) := by
  rw [phi4StaticEnergyDensity_apply]; ring

private theorem integrable_deriv_mul_one_sub_sq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hint : Integrable (phi4StaticEnergyDensity φ)) :
    Integrable (fun x ↦ deriv φ x * (1 - φ x ^ 2)) :=
  hint.mono' ((hφ.continuous_deriv le_rfl).mul
      (continuous_const.sub (hφ.continuous.pow 2))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, phi4StaticEnergyDensity_apply, abs_le]
      constructor <;> nlinarith [sq_nonneg (deriv φ x - (1 - φ x ^ 2)),
        sq_nonneg (deriv φ x + (1 - φ x ^ 2)), show (φ x ^ 2 - 1) ^ 2 = (1 - φ x ^ 2) ^ 2 by ring])

private theorem bogomolnyi_kink_aux {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbot : Tendsto φ atBot (𝓝 (-1))) (htop : Tendsto φ atTop (𝓝 1))
    (hint : Integrable (phi4StaticEnergyDensity φ)) :
    Integrable (fun x ↦ 1 / 2 * (deriv φ x + (φ x ^ 2 - 1)) ^ 2) ∧
      phi4StaticEnergy φ =
        (∫ x : ℝ, 1 / 2 * (deriv φ x + (φ x ^ 2 - 1)) ^ 2) + 4 / 3 := by
  have hcross := integrable_deriv_mul_one_sub_sq hφ hint
  have hplus : Integrable (fun x ↦ 1 / 2 * (deriv φ x + (φ x ^ 2 - 1)) ^ 2) := by
    rw [show (fun x ↦ 1 / 2 * (deriv φ x + (φ x ^ 2 - 1)) ^ 2) =
        fun x ↦ phi4StaticEnergyDensity φ x - deriv φ x * (1 - φ x ^ 2) from
      funext fun x ↦ by rw [phi4StaticEnergyDensity_bogomolnyi_add]; ring]
    exact hint.sub hcross
  have hval : ∫ x : ℝ, deriv φ x * (1 - φ x ^ 2) = 4 / 3 := by
    have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto (f := fun y ↦ φ y - φ y ^ 3 / 3)
      (fun x ↦ by
        have hd := (hφ.differentiable (by decide) x).hasDerivAt
        convert hd.sub ((hd.pow 3).div_const 3) using 1; ring)
      hcross (hbot.sub ((hbot.pow 3).div_const 3)) (htop.sub ((htop.pow 3).div_const 3))
    linarith
  refine ⟨hplus, ?_⟩
  rw [phi4StaticEnergy_apply]; simp_rw [phi4StaticEnergyDensity_bogomolnyi_add]
  rw [integral_add hplus hcross, hval]

/-- Global Bogomolnyi lower bound in the kink sector `φ(-∞) = -1`, `φ(+∞) = +1`. -/
theorem phi4StaticEnergy_ge_four_thirds_of_kink_bc {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hbot : Tendsto φ atBot (𝓝 (-1))) (htop : Tendsto φ atTop (𝓝 1))
    (hint : Integrable (phi4StaticEnergyDensity φ)) : 4 / 3 ≤ phi4StaticEnergy φ := by
  rw [(bogomolnyi_kink_aux hφ hbot htop hint).2]
  have hnn : 0 ≤ ∫ x : ℝ, 1 / 2 * (deriv φ x + (φ x ^ 2 - 1)) ^ 2 :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (by norm_num) (sq_nonneg _))
  linarith

/-- Global Bogomolnyi saturation in the kink sector iff the BPS kink equation holds everywhere. -/
theorem phi4StaticEnergy_eq_four_thirds_iff_bps_kink {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hbot : Tendsto φ atBot (𝓝 (-1))) (htop : Tendsto φ atTop (𝓝 1))
    (hint : Integrable (phi4StaticEnergyDensity φ)) :
    phi4StaticEnergy φ = 4 / 3 ↔ ∀ x : ℝ, deriv φ x + (φ x ^ 2 - 1) = 0 := by
  obtain ⟨hplus, hE_eq⟩ := bogomolnyi_kink_aux hφ hbot htop hint
  rw [hE_eq]
  have hc : Continuous (fun x ↦ 1 / 2 * (deriv φ x + (φ x ^ 2 - 1)) ^ 2) :=
    continuous_const.mul (((hφ.continuous_deriv le_rfl).add
      ((hφ.continuous.pow 2).sub continuous_const)).pow 2)
  refine ⟨fun hE x ↦ ?_, fun hbps ↦ by simp [hbps]⟩
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) hplus).mp
    (by linarith)
  have hx : 1 / 2 * (deriv φ x + (φ x ^ 2 - 1)) ^ 2 = 0 :=
    congrFun ((hc.ae_eq_iff_eq volume continuous_zero).mp hae) x
  nlinarith

private theorem phi4StaticEnergyDensity_neg_profile (φ : ℝ → ℝ) :
    phi4StaticEnergyDensity (fun y ↦ -φ y) = phi4StaticEnergyDensity φ := by ext x; simp

/-- Global Bogomolnyi lower bound in the antikink sector `φ(-∞) = +1`, `φ(+∞) = -1`. -/
theorem phi4StaticEnergy_ge_four_thirds_of_antikink_bc {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hbot : Tendsto φ atBot (𝓝 1)) (htop : Tendsto φ atTop (𝓝 (-1)))
    (hint : Integrable (phi4StaticEnergyDensity φ)) : 4 / 3 ≤ phi4StaticEnergy φ := by
  have h := phi4StaticEnergy_ge_four_thirds_of_kink_bc hφ.neg (by simpa using hbot.neg)
    (by simpa using htop.neg) (by rwa [phi4StaticEnergyDensity_neg_profile])
  rwa [phi4StaticEnergy_apply, phi4StaticEnergyDensity_neg_profile, ← phi4StaticEnergy_apply] at h

/-- Global Bogomolnyi saturation in the antikink sector iff the BPS antikink equation holds. -/
theorem phi4StaticEnergy_eq_four_thirds_iff_bps_antikink {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hbot : Tendsto φ atBot (𝓝 1)) (htop : Tendsto φ atTop (𝓝 (-1)))
    (hint : Integrable (phi4StaticEnergyDensity φ)) :
    phi4StaticEnergy φ = 4 / 3 ↔ ∀ x : ℝ, deriv φ x - (φ x ^ 2 - 1) = 0 := by
  have h := phi4StaticEnergy_eq_four_thirds_iff_bps_kink hφ.neg (by simpa using hbot.neg)
    (by simpa using htop.neg) (by rwa [phi4StaticEnergyDensity_neg_profile])
  rw [phi4StaticEnergy_apply, phi4StaticEnergyDensity_neg_profile, ← phi4StaticEnergy_apply] at h
  have hdneg : ∀ x, deriv (fun y ↦ -φ y) x = -deriv φ x := fun x ↦ deriv.neg
  refine h.trans ⟨fun hn x ↦ ?_, fun hp x ↦ ?_⟩
  · have hx := hn x; rw [hdneg x] at hx; linarith [show (-φ x) ^ 2 = φ x ^ 2 by ring]
  · rw [hdneg x]; linarith [hp x, show (-φ x) ^ 2 = φ x ^ 2 by ring]

/-- Every `C²` solution of either BPS equation `φ'(x) ± (φ(x)^2 - 1) = 0` is a static classical
solution of the `(1+1)`-dimensional `ϕ^4` field equation. -/
theorem isPhi4Solution_static_of_bps {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbps : (∀ x, deriv φ x + (φ x ^ 2 - 1) = 0) ∨ (∀ x, deriv φ x - (φ x ^ 2 - 1) = 0)) :
    IsPhi4Solution (fun x _ ↦ φ x) := by
  refine (isPhi4Solution_iff _).mpr ⟨hφ.comp contDiff_fst, fun x t ↦ ?_⟩
  have hd := fun y ↦ (hφ.differentiable (by decide) y).hasDerivAt
  have ht0 : deriv (deriv (fun _ : ℝ ↦ φ x)) t = 0 := by simp
  rcases hbps with h | h
  · have h1 : deriv φ = fun y ↦ 1 - φ y ^ 2 := funext fun y ↦ by linarith [h y]
    have h2 := ((hasDerivAt_const x (1 : ℝ)).sub ((hd x).pow 2)).deriv
    change deriv (fun y ↦ 1 - φ y ^ 2) x = 0 - ↑2 * φ x ^ (2 - 1) * deriv φ x at h2
    rw [phi4WaveOp_apply, ht0, h1, h2, show deriv φ x = 1 - φ x ^ 2 by linarith [h x]]; ring
  · have h1 : deriv φ = fun y ↦ φ y ^ 2 - 1 := funext fun y ↦ by linarith [h y]
    have h2 := (((hd x).pow 2).sub (hasDerivAt_const x (1 : ℝ))).deriv
    change deriv (fun y ↦ φ y ^ 2 - 1) x = ↑2 * φ x ^ (2 - 1) * deriv φ x - 0 at h2
    rw [phi4WaveOp_apply, ht0, h1, h2, show deriv φ x = φ x ^ 2 - 1 by linarith [h x]]; ring

theorem isPhi4Solution_vacuum_pos : IsPhi4Solution (fun _ _ ↦ (1 : ℝ)) :=
  (isPhi4Solution_iff _).mpr ⟨contDiff_const, fun _ _ ↦ by simp⟩

theorem isPhi4Solution_vacuum_neg : IsPhi4Solution (fun _ _ ↦ (-1 : ℝ)) :=
  (isPhi4Solution_iff _).mpr ⟨contDiff_const, fun _ _ ↦ by simp⟩

theorem phi4StaticEnergy_vacuum_pos : phi4StaticEnergy (fun _ ↦ (1 : ℝ)) = 0 := by simp
theorem phi4StaticEnergy_vacuum_neg : phi4StaticEnergy (fun _ ↦ (-1 : ℝ)) = 0 := by simp

/-- Static kink profile `tanh (x - x₀)` centered at `x₀`. -/
noncomputable def kinkProfile (x₀ x : ℝ) : ℝ := Real.tanh (x - x₀)
theorem kinkProfile_def : kinkProfile = fun x₀ x ↦ Real.tanh (x - x₀) := by rfl
@[simp] theorem kinkProfile_apply (x₀ x : ℝ) : kinkProfile x₀ x = Real.tanh (x - x₀) := by rfl

/-- Static antikink profile `-tanh (x - x₀)` centered at `x₀`. -/
noncomputable def antikinkProfile (x₀ x : ℝ) : ℝ := -Real.tanh (x - x₀)
theorem antikinkProfile_def : antikinkProfile = fun x₀ x ↦ -Real.tanh (x - x₀) := by rfl
@[simp] theorem antikinkProfile_apply (x₀ x : ℝ) : antikinkProfile x₀ x = -Real.tanh (x - x₀) := by
  rfl

/-- Centered static kink profile `tanh x`. -/
noncomputable def kink (x : ℝ) : ℝ := Real.tanh x
theorem kink_def : kink = fun x ↦ Real.tanh x := by rfl
@[simp] theorem kink_apply (x : ℝ) : kink x = Real.tanh x := by rfl
theorem kink_eq_kinkProfile_zero (x : ℝ) : kink x = kinkProfile 0 x := by simp

theorem hasDerivAt_kinkProfile (x₀ x : ℝ) :
    HasDerivAt (kinkProfile x₀) (sech (x - x₀) ^ 2) x := by
  rw [kinkProfile_def]
  simpa [Function.comp_def] using
    (Real.hasDerivAt_tanh_sech_sq (x - x₀)).comp x ((hasDerivAt_id x).sub_const x₀)

theorem deriv_kinkProfile (x₀ x : ℝ) : deriv (kinkProfile x₀) x = sech (x - x₀) ^ 2 :=
  (hasDerivAt_kinkProfile x₀ x).deriv

theorem hasDerivAt_kink (x : ℝ) : HasDerivAt kink (sech x ^ 2) x := by
  simpa [kink_def] using Real.hasDerivAt_tanh_sech_sq x

theorem deriv_kink (x : ℝ) : deriv kink x = sech x ^ 2 := (hasDerivAt_kink x).deriv

theorem hasDerivAt_antikinkProfile (x₀ x : ℝ) :
    HasDerivAt (antikinkProfile x₀) (-sech (x - x₀) ^ 2) x := by
  convert (hasDerivAt_kinkProfile x₀ x).neg using 1; ext y; simp

theorem deriv_antikinkProfile (x₀ x : ℝ) : deriv (antikinkProfile x₀) x = -sech (x - x₀) ^ 2 :=
  (hasDerivAt_antikinkProfile x₀ x).deriv

theorem kinkProfile_bps (x₀ x : ℝ) :
    deriv (kinkProfile x₀) x + (kinkProfile x₀ x ^ 2 - 1) = 0 := by
  rw [deriv_kinkProfile, kinkProfile_apply]; linarith [Real.tanh_sq_add_sech_sq (x - x₀)]

theorem antikinkProfile_bps (x₀ x : ℝ) :
    deriv (antikinkProfile x₀) x - (antikinkProfile x₀ x ^ 2 - 1) = 0 := by
  rw [deriv_antikinkProfile, antikinkProfile_apply]; linarith [Real.tanh_sq_add_sech_sq (x - x₀)]

theorem tendsto_kinkProfile_atTop (x₀ : ℝ) : Tendsto (kinkProfile x₀) atTop (𝓝 1) :=
  Real.tendsto_tanh_atTop.comp (tendsto_atTop_add_const_right atTop (-x₀) tendsto_id)

theorem tendsto_kinkProfile_atBot (x₀ : ℝ) : Tendsto (kinkProfile x₀) atBot (𝓝 (-1)) :=
  Real.tendsto_tanh_atBot.comp (tendsto_atBot_add_const_right atBot (-x₀) tendsto_id)

theorem tendsto_antikinkProfile_atTop (x₀ : ℝ) : Tendsto (antikinkProfile x₀) atTop (𝓝 (-1)) := by
  simpa [antikinkProfile_def] using (tendsto_kinkProfile_atTop x₀).neg

theorem tendsto_antikinkProfile_atBot (x₀ : ℝ) : Tendsto (antikinkProfile x₀) atBot (𝓝 1) := by
  simpa [antikinkProfile_def] using (tendsto_kinkProfile_atBot x₀).neg

theorem phi4StaticEnergyDensity_kinkProfile (x₀ x : ℝ) :
    phi4StaticEnergyDensity (kinkProfile x₀) x = sech (x - x₀) ^ 4 := by
  rw [phi4StaticEnergyDensity_apply, deriv_kinkProfile, kinkProfile_apply,
    show Real.tanh (x - x₀) ^ 2 - 1 = -sech (x - x₀) ^ 2 by
      linarith [Real.one_sub_tanh_sq_eq_sech_sq (x - x₀)]]
  ring

theorem phi4StaticEnergyDensity_antikinkProfile (x₀ x : ℝ) :
    phi4StaticEnergyDensity (antikinkProfile x₀) x = sech (x - x₀) ^ 4 := by
  rw [show antikinkProfile x₀ = fun y ↦ -kinkProfile x₀ y by ext y; simp,
    phi4StaticEnergyDensity_neg_profile, phi4StaticEnergyDensity_kinkProfile]

private theorem integrable_sq_sech_aux : Integrable (fun x : ℝ ↦ sech x ^ 2) := by
  simpa [Real.sech_def, one_div, inv_pow] using TauCeti.integrable_one_div_cosh_sq

private theorem integrable_phi4StaticEnergyDensity_kinkProfile (x₀ : ℝ) :
    Integrable (phi4StaticEnergyDensity (kinkProfile x₀)) := by
  rw [show phi4StaticEnergyDensity (kinkProfile x₀) = fun x ↦ sech (x - x₀) ^ 4 from
    funext (phi4StaticEnergyDensity_kinkProfile x₀)]
  have hc : Continuous (fun x ↦ sech (x - x₀) ^ 4) :=
    ((Real.contDiff_sech (n := 0)).continuous.comp (continuous_id.sub continuous_const)).pow 4
  refine (integrable_sq_sech_aux.comp_sub_right x₀).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hs : sech (x - x₀) ^ 2 ≤ 1 := by
    linarith [Real.tanh_sq_add_sech_sq (x - x₀), sq_nonneg (Real.tanh (x - x₀))]
  rw [Real.norm_of_nonneg (pow_nonneg
    (by rw [Real.sech_def]; exact inv_nonneg.mpr (Real.cosh_pos _).le) 4)]
  nlinarith [sq_nonneg (sech (x - x₀) ^ 2)]

theorem phi4StaticEnergy_kinkProfile (x₀ : ℝ) : phi4StaticEnergy (kinkProfile x₀) = 4 / 3 := by
  have hk : ContDiff ℝ 1 (kinkProfile x₀) := by
    rw [kinkProfile_def]; exact Real.contDiff_tanh.comp (contDiff_id.sub contDiff_const)
  have h := (bogomolnyi_kink_aux hk (tendsto_kinkProfile_atBot x₀) (tendsto_kinkProfile_atTop x₀)
    (integrable_phi4StaticEnergyDensity_kinkProfile x₀)).2
  simp_rw [kinkProfile_bps x₀] at h; simpa using h

theorem phi4StaticEnergy_kink : phi4StaticEnergy kink = 4 / 3 := by
  rw [(funext kink_eq_kinkProfile_zero : kink = kinkProfile 0), phi4StaticEnergy_kinkProfile]

theorem phi4StaticEnergy_antikinkProfile (x₀ : ℝ) :
    phi4StaticEnergy (antikinkProfile x₀) = 4 / 3 := by
  rw [phi4StaticEnergy_apply,
    show antikinkProfile x₀ = fun y ↦ -kinkProfile x₀ y from funext fun _ ↦ rfl,
    phi4StaticEnergyDensity_neg_profile, ← phi4StaticEnergy_apply, phi4StaticEnergy_kinkProfile]

theorem integral_phi4LagrangianDensity_kinkProfile (x₀ t : ℝ) :
    ∫ x : ℝ, phi4LagrangianDensity (fun y _ ↦ kinkProfile x₀ y) x t = -4 / 3 := by
  simp_rw [phi4LagrangianDensity_static]
  rw [integral_neg, ← phi4StaticEnergy_apply, phi4StaticEnergy_kinkProfile]; ring

theorem integral_phi4LagrangianDensity_antikinkProfile (x₀ t : ℝ) :
    ∫ x : ℝ, phi4LagrangianDensity (fun y _ ↦ antikinkProfile x₀ y) x t = -4 / 3 := by
  simp_rw [phi4LagrangianDensity_static]
  rw [integral_neg, ← phi4StaticEnergy_apply, phi4StaticEnergy_antikinkProfile]; ring

theorem isPhi4Solution_kinkProfile (x₀ : ℝ) : IsPhi4Solution (fun x _ ↦ kinkProfile x₀ x) :=
  isPhi4Solution_static_of_bps
    (by rw [kinkProfile_def]; exact Real.contDiff_tanh.comp (contDiff_id.sub contDiff_const))
    (Or.inl (kinkProfile_bps x₀))

theorem isPhi4Solution_kink : IsPhi4Solution (fun x _ ↦ kink x) := by
  simpa [kink_eq_kinkProfile_zero] using isPhi4Solution_kinkProfile 0

theorem isPhi4Solution_antikinkProfile (x₀ : ℝ) :
    IsPhi4Solution (fun x _ ↦ antikinkProfile x₀ x) :=
  isPhi4Solution_static_of_bps
    (by
      rw [antikinkProfile_def]
      exact (Real.contDiff_tanh.comp (contDiff_id.sub contDiff_const)).neg)
    (Or.inr (antikinkProfile_bps x₀))

/-- Topological charge predicate `(φ(+∞) - φ(-∞)) / 2 = Q`. -/
def HasTopologicalCharge (φ : ℝ → ℝ) (Q : ℝ) : Prop :=
  ∃ l_bot l_top : ℝ,
    Tendsto φ atBot (𝓝 l_bot) ∧ Tendsto φ atTop (𝓝 l_top) ∧ Q = (l_top - l_bot) / 2

theorem HasTopologicalCharge_def : HasTopologicalCharge = fun φ Q ↦ ∃ l_bot l_top : ℝ,
    Tendsto φ atBot (𝓝 l_bot) ∧ Tendsto φ atTop (𝓝 l_top) ∧ Q = (l_top - l_bot) / 2 := by rfl

@[simp] theorem hasTopologicalCharge_iff (φ : ℝ → ℝ) (Q : ℝ) : HasTopologicalCharge φ Q ↔
    ∃ l_bot l_top : ℝ,
      Tendsto φ atBot (𝓝 l_bot) ∧ Tendsto φ atTop (𝓝 l_top) ∧ Q = (l_top - l_bot) / 2 := by rfl

/-- Integral representation `1 / 2 * ∫ x, φ'(x)` of the topological charge. -/
noncomputable def topologicalChargeIntegral (φ : ℝ → ℝ) : ℝ := 1 / 2 * ∫ x : ℝ, deriv φ x
theorem topologicalChargeIntegral_def :
    topologicalChargeIntegral = fun φ ↦ 1 / 2 * ∫ x : ℝ, deriv φ x := by rfl
@[simp] theorem topologicalChargeIntegral_apply (φ : ℝ → ℝ) :
    topologicalChargeIntegral φ = 1 / 2 * ∫ x : ℝ, deriv φ x := by rfl

theorem HasTopologicalCharge.unique {φ : ℝ → ℝ} {Q₁ Q₂ : ℝ}
    (h₁ : HasTopologicalCharge φ Q₁) (h₂ : HasTopologicalCharge φ Q₂) : Q₁ = Q₂ := by
  rw [hasTopologicalCharge_iff] at h₁ h₂
  rcases h₁ with ⟨b₁, t₁, hb₁, ht₁, rfl⟩; rcases h₂ with ⟨b₂, t₂, hb₂, ht₂, rfl⟩
  rw [tendsto_nhds_unique hb₁ hb₂, tendsto_nhds_unique ht₁ ht₂]

theorem topologicalChargeIntegral_eq_of_tendsto {φ : ℝ → ℝ} {l_bot l_top : ℝ}
    (hd : ∀ x, DifferentiableAt ℝ φ x) (hint : Integrable (deriv φ))
    (hbot : Tendsto φ atBot (𝓝 l_bot)) (htop : Tendsto φ atTop (𝓝 l_top)) :
    topologicalChargeIntegral φ = (l_top - l_bot) / 2 := by
  rw [topologicalChargeIntegral_apply,
    MeasureTheory.integral_of_hasDerivAt_of_tendsto (fun x ↦ (hd x).hasDerivAt) hint hbot htop]
  ring

theorem hasTopologicalCharge_kinkProfile (x₀ : ℝ) : HasTopologicalCharge (kinkProfile x₀) 1 :=
  ⟨-1, 1, tendsto_kinkProfile_atBot x₀, tendsto_kinkProfile_atTop x₀, by norm_num⟩

theorem topologicalChargeIntegral_kinkProfile (x₀ : ℝ) :
    topologicalChargeIntegral (kinkProfile x₀) = 1 := by
  rw [topologicalChargeIntegral_eq_of_tendsto
    (fun x ↦ (hasDerivAt_kinkProfile x₀ x).differentiableAt)
    (by rw [funext (deriv_kinkProfile x₀)]; exact integrable_sq_sech_aux.comp_sub_right x₀)
    (tendsto_kinkProfile_atBot x₀) (tendsto_kinkProfile_atTop x₀)]; norm_num

theorem hasTopologicalCharge_antikinkProfile (x₀ : ℝ) :
    HasTopologicalCharge (antikinkProfile x₀) (-1) :=
  ⟨1, -1, tendsto_antikinkProfile_atBot x₀, tendsto_antikinkProfile_atTop x₀, by norm_num⟩

theorem topologicalChargeIntegral_antikinkProfile (x₀ : ℝ) :
    topologicalChargeIntegral (antikinkProfile x₀) = -1 := by
  rw [topologicalChargeIntegral_eq_of_tendsto
    (fun x ↦ (hasDerivAt_antikinkProfile x₀ x).differentiableAt)
    (by
      rw [funext (deriv_antikinkProfile x₀)]
      exact (integrable_sq_sech_aux.comp_sub_right x₀).neg)
    (tendsto_antikinkProfile_atBot x₀) (tendsto_antikinkProfile_atTop x₀)]; norm_num

theorem hasTopologicalCharge_vacuum_pos : HasTopologicalCharge (fun _ ↦ (1 : ℝ)) 0 :=
  ⟨1, 1, tendsto_const_nhds, tendsto_const_nhds, by norm_num⟩

theorem hasTopologicalCharge_vacuum_neg : HasTopologicalCharge (fun _ ↦ (-1 : ℝ)) 0 :=
  ⟨-1, -1, tendsto_const_nhds, tendsto_const_nhds, by norm_num⟩

/-- Full `(1+1)`-dimensional `ϕ^4` dynamical energy density
`1/2 (∂_t φ)^2 + 1/2 (∂_x φ)^2 + 1/2 (φ^2 - 1)^2`. -/
noncomputable def phi4EnergyDensity (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  1 / 2 * (deriv (fun s ↦ φ x s) t) ^ 2 + 1 / 2 * (deriv (fun y ↦ φ y t) x) ^ 2 +
    1 / 2 * (φ x t ^ 2 - 1) ^ 2

theorem phi4EnergyDensity_nonneg (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    0 ≤ phi4EnergyDensity φ x t := by
  rw [phi4EnergyDensity]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _))) (mul_nonneg (by norm_num) (sq_nonneg _))

theorem phi4EnergyDensity_static (φ : ℝ → ℝ) (x t : ℝ) :
    phi4EnergyDensity (fun y _ ↦ φ y) x t = phi4StaticEnergyDensity φ x := by
  rw [phi4EnergyDensity, phi4StaticEnergyDensity_apply]; simp

theorem phi4StaticEnergyDensity_le_phi4EnergyDensity (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    phi4StaticEnergyDensity (fun y ↦ φ y t) x ≤ phi4EnergyDensity φ x t := by
  rw [phi4StaticEnergyDensity_apply, phi4EnergyDensity]
  linarith [sq_nonneg (deriv (fun s ↦ φ x s) t)]

theorem integrable_phi4EnergyDensity_kinkProfile (x₀ t : ℝ) :
    Integrable (fun x ↦ phi4EnergyDensity (fun y _ ↦ kinkProfile x₀ y) x t) := by
  simpa only [phi4EnergyDensity_static] using integrable_phi4StaticEnergyDensity_kinkProfile x₀

theorem integrable_phi4EnergyDensity_antikinkProfile (x₀ t : ℝ) :
    Integrable (fun x ↦ phi4EnergyDensity (fun y _ ↦ antikinkProfile x₀ y) x t) := by
  rw [show (fun x ↦ phi4EnergyDensity (fun y _ ↦ antikinkProfile x₀ y) x t) =
      phi4StaticEnergyDensity (kinkProfile x₀) from
    funext fun x ↦ by
      rw [phi4EnergyDensity_static, phi4StaticEnergyDensity_antikinkProfile,
        phi4StaticEnergyDensity_kinkProfile]]
  exact integrable_phi4StaticEnergyDensity_kinkProfile x₀

private theorem tendsto_one_of_superpotential_tendsto {ψ : ℝ → ℝ}
    (hψc : Continuous ψ) (hE : Integrable (phi4StaticEnergyDensity ψ))
    (hW : Tendsto (fun x ↦ ψ x - ψ x ^ 3 / 3) atTop (𝓝 (2 / 3))) :
    Tendsto ψ atTop (𝓝 1) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (hW.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 2 / 3)))
  have hnot : ∀ x ≥ X₀, ¬ (-Real.sqrt 3 ≤ ψ x ∧ ψ x ≤ 0) := fun x hx ⟨hlo, hhi⟩ ↦ by
    have hsq : ψ x ^ 2 ≤ 3 := by
      have h2 : (-ψ x) ^ 2 ≤ Real.sqrt 3 ^ 2 := by nlinarith [neg_nonneg.mpr hhi]
      simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using h2
    have hle : ψ x - ψ x ^ 3 / 3 ≤ 0 := by
      rw [show ψ x - ψ x ^ 3 / 3 = ψ x * (1 - ψ x ^ 2 / 3) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hhi (by linarith)
    linarith [hX₀ x hx]
  have hne0 : ∀ x ≥ X₀, ψ x ≠ 0 := fun x hx h0 ↦ hnot x hx ⟨by linarith [Real.sqrt_nonneg 3], h0.le⟩
  have hpos : ∀ x ≥ X₀, 0 < ψ x := by
    by_contra hcon; push Not at hcon; obtain ⟨a, ha, hψa⟩ := hcon
    have hle_a : ψ a < 0 := lt_of_le_of_ne hψa (hne0 a ha)
    have hneg_all : ∀ x ≥ X₀, ψ x < 0 := fun x hx ↦ by
      by_contra hx0
      have hx_pos : 0 < ψ x := lt_of_le_of_ne (not_lt.mp hx0) (hne0 x hx).symm
      obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hψc.continuousOn
        (uIcc_of_le (hle_a.le.trans hx_pos.le) ▸ ⟨hle_a.le, hx_pos.le⟩ : (0 : ℝ) ∈ uIcc (ψ a) (ψ x))
      exact hne0 c (ordConnected_Ici.uIcc_subset ha hx hc) hc0
    let K : ℝ := max (∫ y : ℝ, phi4StaticEnergyDensity ψ y) 0 + 1
    have hKpos : 0 < K := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
    have hmono := intervalIntegral.integral_mono_on (a := X₀) (b := X₀ + K) (by linarith)
      (intervalIntegrable_const (c := (2 : ℝ))) hE.intervalIntegrable fun x hx ↦ by
        have hlt : ψ x < -Real.sqrt 3 :=
          lt_of_not_ge fun hge ↦ hnot x hx.1 ⟨hge, (hneg_all x hx.1).le⟩
        have hsq : 3 < ψ x ^ 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
        rw [phi4StaticEnergyDensity_apply]; nlinarith [sq_nonneg (deriv ψ x)]
    have hle_all : ∫ x in X₀..(X₀ + K), phi4StaticEnergyDensity ψ x ≤
        ∫ y : ℝ, phi4StaticEnergyDensity ψ y := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hE
        (Filter.Eventually.of_forall (phi4StaticEnergyDensity_nonneg ψ))
    simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono
    have hKgt : ∫ y : ℝ, phi4StaticEnergyDensity ψ y < K * 2 := by
      dsimp [K]; linarith [le_max_left (∫ y : ℝ, phi4StaticEnergyDensity ψ y) 0]
    linarith
  have hlim_sq : Tendsto (fun x ↦ (ψ x - 1) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((hW.sub_const (2 / 3)).abs).const_mul (3 / 2))
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨X₀, fun x hx ↦ by
        have h1 : 2 * (ψ x - 1) ^ 2 ≤ (ψ x + 2) * (ψ x - 1) ^ 2 := by
          nlinarith [hpos x hx, sq_nonneg (ψ x - 1)]
        have h2 : (ψ x + 2) * (ψ x - 1) ^ 2 = -3 * (ψ x - ψ x ^ 3 / 3 - 2 / 3) := by ring
        linarith [neg_le_abs (ψ x - ψ x ^ 3 / 3 - 2 / 3)]⟩)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa [Real.norm_eq_abs, Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq

private theorem tendsto_atTop_of_integrable_phi4StaticEnergyDensity {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hE : Integrable (phi4StaticEnergyDensity ψ)) :
    ∃ l ∈ ({-1, 1} : Set ℝ), Tendsto ψ atTop (𝓝 l) := by
  let W : ℝ → ℝ := fun y ↦ y - y ^ 3 / 3
  have hWL := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ ↦ by
    have hd := (hψ.differentiable one_ne_zero x).hasDerivAt
    convert hd.sub ((hd.pow 3).div_const 3) using 1; ring)
    (integrable_deriv_mul_one_sub_sq hψ hE).integrableOn
  set L : ℝ := limUnder atTop (fun x ↦ W (ψ x))
  change Tendsto (fun x ↦ W (ψ x)) atTop (𝓝 L) at hWL
  have hseq : ∀ n : ℕ, ∃ x : ℝ, (n : ℝ) ≤ x ∧ (ψ x ^ 2 - 1) ^ 2 < 1 / ((n : ℝ) + 1) := by
    intro n; by_contra hno; push Not at hno
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
    let K : ℝ := (2 * max (∫ y : ℝ, phi4StaticEnergyDensity ψ y) 0 + 2) / ε
    have hK : 0 < K :=
      div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (le_max_right _ _))
        (by norm_num)) hε
    have hmono := intervalIntegral.integral_mono_on (a := (n : ℝ)) (b := (n : ℝ) + K)
      (by linarith) (intervalIntegrable_const (c := ε / 2)) hE.intervalIntegrable fun x hx ↦ by
        rw [phi4StaticEnergyDensity_apply]; nlinarith [sq_nonneg (deriv ψ x), hno x hx.1]
    have hle : ∫ x in (n : ℝ)..((n : ℝ) + K), phi4StaticEnergyDensity ψ x ≤
        ∫ y : ℝ, phi4StaticEnergyDensity ψ y := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hE
        (Filter.Eventually.of_forall (phi4StaticEnergyDensity_nonneg ψ))
    simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono
    have hKeq : K * (ε / 2) = max (∫ y : ℝ, phi4StaticEnergyDensity ψ y) 0 + 1 := by
      dsimp [K]; rw [← mul_div_assoc, div_mul_cancel₀ _ hε.ne']; ring
    linarith [le_max_left (∫ y : ℝ, phi4StaticEnergyDensity ψ y) 0]
  choose xs hxs_ge hxs_bd using hseq
  have hu_lim : Tendsto (fun n : ℕ ↦ ψ (xs n) ^ 2 - 1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa [Real.norm_eq_abs, Function.comp_def, Real.sqrt_sq_eq_abs] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
          (fun _ ↦ sq_nonneg _) fun n ↦ (hxs_bd n).le)
  have hW_sq1 : Tendsto (fun n : ℕ ↦ W (ψ (xs n)) ^ 2 - 4 / 9) atTop (𝓝 0) := by
    simp_rw [show ∀ y : ℝ, W y ^ 2 - 4 / 9 = 1 / 9 * (y ^ 2 - 1) ^ 3 - 1 / 3 * (y ^ 2 - 1) ^ 2
      from fun y ↦ by dsimp [W]; ring]
    simpa using ((hu_lim.pow 3).const_mul (1 / 9 : ℝ)).sub ((hu_lim.pow 2).const_mul (1 / 3 : ℝ))
  have hL2 : L ^ 2 - 4 / 9 = 0 := tendsto_nhds_unique
    (((hWL.comp (tendsto_atTop_mono hxs_ge tendsto_natCast_atTop_atTop)).pow 2).sub_const (4 / 9))
    hW_sq1
  rcases mul_eq_zero.mp (show (L - 2 / 3) * (L + 2 / 3) = 0 by linarith) with hLpos | hLneg
  · exact ⟨1, by simp, tendsto_one_of_superpotential_tendsto hψ.continuous hE
      (by rwa [show L = 2 / 3 by linarith] at hWL)⟩
  · have hWneg : Tendsto (fun x ↦ (-ψ x) - (-ψ x) ^ 3 / 3) atTop (𝓝 (2 / 3)) := by
      rw [show (fun x ↦ (-ψ x) - (-ψ x) ^ 3 / 3) = fun x ↦ -W (ψ x) from
        funext fun x ↦ by dsimp [W]; ring, show (2 / 3 : ℝ) = -L by linarith]
      exact hWL.neg
    exact ⟨-1, by simp, by simpa using (tendsto_one_of_superpotential_tendsto
      (ψ := fun y ↦ -ψ y) (continuous_neg.comp hψ.continuous)
      (by rwa [phi4StaticEnergyDensity_neg_profile]) hWneg).neg⟩

/-- Every `C¹` finite-static-energy `ϕ^4` spatial profile tends to vacuum limits in `{-1, 1}` at
both `+∞` and `-∞`. -/
theorem exists_tendsto_of_integrable_phi4StaticEnergyDensity {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hE : Integrable (phi4StaticEnergyDensity ψ)) :
    (∃ l ∈ ({-1, 1} : Set ℝ), Tendsto ψ atTop (𝓝 l)) ∧
      (∃ l ∈ ({-1, 1} : Set ℝ), Tendsto ψ atBot (𝓝 l)) := by
  refine ⟨tendsto_atTop_of_integrable_phi4StaticEnergyDensity hψ hE, ?_⟩
  have hE_neg : Integrable (phi4StaticEnergyDensity (fun x ↦ ψ (-x))) := by
    rw [show phi4StaticEnergyDensity (fun x ↦ ψ (-x)) = fun x ↦ phi4StaticEnergyDensity ψ (-x) from
      funext fun x ↦ by simp [phi4StaticEnergyDensity_apply, deriv_comp_neg]]
    exact hE.comp_neg
  obtain ⟨l, hl, hlim⟩ :=
    tendsto_atTop_of_integrable_phi4StaticEnergyDensity (hψ.comp contDiff_neg) hE_neg
  exact ⟨l, hl, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop⟩

private theorem deriv_deriv_comp_neg (g : ℝ → ℝ) (z : ℝ) :
    deriv (deriv (fun u ↦ g (-u))) z = deriv (deriv g) (-z) := by
  have h1 : deriv (fun u ↦ g (-u)) = fun u ↦ -deriv g (-u) :=
    funext fun u ↦ deriv_comp_neg (f := g) u
  have h2 : deriv (fun u ↦ -deriv g (-u)) z = -deriv (fun u ↦ deriv g (-u)) z := deriv.neg
  rw [h1, h2, deriv_comp_neg (f := deriv g) z, neg_neg]

private theorem isPhi4Solution_neg_time {φ : ℝ → ℝ → ℝ} (hφ : IsPhi4Solution φ) :
    IsPhi4Solution (fun x t ↦ φ x (-t)) := by
  obtain ⟨hφ1, hφ2⟩ := (isPhi4Solution_iff _).mp hφ
  refine (isPhi4Solution_iff _).mpr ⟨hφ1.comp (contDiff_fst.prodMk contDiff_snd.neg), fun x t ↦ ?_⟩
  rw [phi4WaveOp_apply, deriv_deriv_comp_neg (fun r ↦ φ x r) t]
  simpa [phi4WaveOp_apply] using hφ2 x (-t)

private theorem phi4EnergyDensity_neg_time (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    phi4EnergyDensity (fun y s ↦ φ y (-s)) x t = phi4EnergyDensity φ x (-t) := by
  simp only [phi4EnergyDensity, deriv_comp_neg (f := fun r ↦ φ x r) t, neg_sq]

private theorem isPhi4Solution_neg_space {φ : ℝ → ℝ → ℝ} (hφ : IsPhi4Solution φ) :
    IsPhi4Solution (fun x t ↦ φ (-x) t) := by
  obtain ⟨hφ1, hφ2⟩ := (isPhi4Solution_iff _).mp hφ
  refine (isPhi4Solution_iff _).mpr ⟨hφ1.comp (contDiff_fst.neg.prodMk contDiff_snd), fun x t ↦ ?_⟩
  rw [phi4WaveOp_apply, deriv_deriv_comp_neg (fun z ↦ φ z t) x]
  simpa [phi4WaveOp_apply] using hφ2 (-x) t

private theorem phi4EnergyDensity_neg_space (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    phi4EnergyDensity (fun y s ↦ φ (-y) s) x t = phi4EnergyDensity φ (-x) t := by
  simp only [phi4EnergyDensity, deriv_comp_neg (f := fun z ↦ φ z t) x, neg_sq]

private theorem contDiff_phi4EnergyDensity {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ phi4EnergyDensity φ p.1 p.2) := by
  have hΦx : ContDiff ℝ 1 (partialFst (Function.uncurry φ)) :=
    contDiffOn_univ.mp (hφ.contDiffOn.partialFst isOpen_univ (n := 1))
  have hΦt : ContDiff ℝ 1 (partialSnd (Function.uncurry φ)) :=
    contDiffOn_univ.mp (hφ.contDiffOn.partialSnd isOpen_univ (n := 1))
  rw [show (fun p : ℝ × ℝ ↦ phi4EnergyDensity φ p.1 p.2) = fun p ↦
      1 / 2 * partialSnd (Function.uncurry φ) p ^ 2 + 1 / 2 * partialFst (Function.uncurry φ) p ^ 2
        + 1 / 2 * (Function.uncurry φ p ^ 2 - 1) ^ 2 from funext fun ⟨_, _⟩ ↦ rfl]
  exact ((contDiff_const.mul (hΦt.pow 2)).add (contDiff_const.mul (hΦx.pow 2))).add
    (contDiff_const.mul ((((hφ.of_le one_le_two).pow 2).sub contDiff_const).pow 2))

private theorem continuous_phi4EnergyDensity {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    Continuous (fun p : ℝ × ℝ ↦ phi4EnergyDensity φ p.1 p.2) :=
  (contDiff_phi4EnergyDensity hφ).continuous

/-- Light-cone energy monotonicity for classical `(1+1)`D `ϕ^4` solutions: the total energy
inside the shrinking interval `[A + (t₂ - t₁), B - (t₂ - t₁)]` at time `t₂ ≥ t₁` is bounded by
the energy inside `[A, B]` at time `t₁`. -/
theorem phi4EnergyDensity_cone_mono {φ : ℝ → ℝ → ℝ} (hφ : IsPhi4Solution φ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (A B : ℝ) :
    ∫ x in (A + (t₂ - t₁))..(B - (t₂ - t₁)), phi4EnergyDensity φ x t₂ ≤
      ∫ x in A..B, phi4EnergyDensity φ x t₁ := by
  obtain ⟨hφ1, hφ2⟩ := (isPhi4Solution_iff _).mp hφ
  let Φ := Function.uncurry φ; let Φx := partialFst Φ; let Φt := partialSnd Φ
  have hΦ1 : ContDiff ℝ 1 Φ := hφ1.of_le one_le_two
  have hΦx : ContDiff ℝ 1 Φx := contDiffOn_univ.mp (hφ1.contDiffOn.partialFst isOpen_univ (n := 1))
  have hΦt : ContDiff ℝ 1 Φt := contDiffOn_univ.mp (hφ1.contDiffOn.partialSnd isOpen_univ (n := 1))
  let e : ℝ × ℝ → ℝ := fun p ↦ phi4EnergyDensity φ p.1 p.2
  let P : ℝ × ℝ → ℝ := fun p ↦ Φt p * Φx p
  have he_cd : ContDiff ℝ 1 e := contDiff_phi4EnergyDensity hφ1
  have he_c : Continuous e := he_cd.continuous
  have hP_deriv : ∀ x s : ℝ, HasDerivAt (fun y ↦ P (y, s)) (partialSnd e (x, s)) x := fun x s ↦ by
    let p := (x, s)
    have ht_s : HasDerivAt (fun r ↦ Φt (x, r)) (partialSnd Φt p) s := partialSnd_def Φt p ▸
      (hΦt.contDiffOn.differentiableAt_snd isOpen_univ le_rfl (mem_univ p)).hasDerivAt
    have hx_s : HasDerivAt (fun r ↦ Φx (x, r)) (partialSnd Φx p) s := partialSnd_def Φx p ▸
      (hΦx.contDiffOn.differentiableAt_snd isOpen_univ le_rfl (mem_univ p)).hasDerivAt
    have h0_s : HasDerivAt (fun r ↦ Φ (x, r)) (Φt p) s := by
      change HasDerivAt (fun r ↦ Φ (x, r)) (partialSnd Φ p) s
      rw [partialSnd_def]
      exact (hΦ1.contDiffOn.differentiableAt_snd isOpen_univ le_rfl (mem_univ p)).hasDerivAt
    have he_s : HasDerivAt (fun r ↦ e (x, r))
        (Φt p * partialSnd Φt p + Φx p * partialSnd Φx p + 2 * Φ p * (Φ p ^ 2 - 1) * Φt p) s := by
      have hd := (((ht_s.pow 2).const_mul (1 / 2)).add ((hx_s.pow 2).const_mul (1 / 2))).add
        ((((h0_s.pow 2).sub_const 1).pow 2).const_mul (1 / 2))
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply]; rfl)).congr_deriv (by
        simp only [Pi.pow_apply, Nat.reduceSub, pow_one]; ring)
    have hP_x : HasDerivAt (fun y ↦ P (y, s))
        (partialFst Φt p * Φx p + Φt p * partialFst Φx p) x :=
      ((hΦt.contDiffOn.differentiableAt_fst isOpen_univ le_rfl (mem_univ p)).hasDerivAt).mul
        ((hΦx.contDiffOn.differentiableAt_fst isOpen_univ le_rfl (mem_univ p)).hasDerivAt)
    have hSchwarz := partialFst_partialSnd_eq_partialSnd_partialFst isOpen_univ hφ1.contDiffOn
      (mem_univ p)
    have hWave := hφ2 x s
    have hΦtt : partialSnd Φt p = deriv (deriv (fun r ↦ φ x r)) s := by
      simp [Φt, Φ, p, partialSnd_def]
    have hΦxx : partialFst Φx p = deriv (deriv (fun y ↦ φ y s)) x := by
      simp [Φx, Φ, p, partialFst_def]
    have hΦp : Φ p = φ x s := rfl
    rw [phi4WaveOp_apply, ← hΦtt, ← hΦxx, ← hΦp] at hWave
    have h1 : partialSnd Φt p = partialFst Φx p - 2 * Φ p * (Φ p ^ 2 - 1) := by linarith
    convert hP_x using 1; rw [partialSnd_def, he_s.deriv, h1, ← hSchwarz]; ring
  let F : ℝ × ℝ → ℝ := fun q ↦ ∫ x in (0 : ℝ)..q.2, e (x, q.1)
  have he_swap : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ e (q.2, q.1)) :=
    he_cd.comp (contDiff_snd.prodMk contDiff_fst)
  have hF_cd : ContDiff ℝ 1 F :=
    intervalIntegral.contDiff_parametric_primitive_of_contDiff (f := fun s x ↦ e (x, s)) he_swap 0
  have hF_fst : ∀ s y : ℝ, partialFst F (s, y) = ∫ x in (0 : ℝ)..y, partialSnd e (x, s) :=
    fun s y ↦ by
      rw [partialFst_def, (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
        (G := fun q : ℝ × ℝ ↦ e (q.2, q.1)) isOpen_univ he_swap.contDiffOn (x₀ := s) (a := 0)
        (b := y) (subset_univ _)).2.deriv]
      exact intervalIntegral.integral_congr fun x _ ↦
        (he_swap.contDiffOn.partialFst_eq_fderiv isOpen_univ le_rfl (mem_univ (s, x))).symm
  have hF_snd : ∀ s y : ℝ, partialSnd F (s, y) = e (y, s) := fun s y ↦
    ((he_c.comp (continuous_id.prodMk continuous_const)).integral_hasStrictDerivAt
      0 y).hasDerivAt.deriv
  let a : ℝ → ℝ := fun s ↦ A + (s - t₁); let b : ℝ → ℝ := fun s ↦ B - (s - t₁)
  let d : ℝ → ℝ := fun s ↦ (P (b s, s) - e (b s, s)) - (P (a s, s) + e (a s, s))
  have hI_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ ∫ x in a r..b r, e (x, r)) (d s) s := fun s ↦ by
    have hIeq : (fun r ↦ ∫ x in a r..b r, e (x, r)) = fun r ↦ F (r, b r) - F (r, a r) :=
      funext fun r ↦ (intervalIntegral.integral_interval_sub_left
        ((he_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        ((he_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
    have hbd : HasDerivAt b (-1) s := (((hasDerivAt_const s B).sub
      ((hasDerivAt_id s).sub_const t₁)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp only [Pi.sub_apply, id_eq, b])).congr_deriv (by ring)
    have had : HasDerivAt a 1 s := (((hasDerivAt_const s A).add
      ((hasDerivAt_id s).sub_const t₁)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, id_eq, a])).congr_deriv (by ring)
    have hFb := hasDerivAt_comp_graph_real isOpen_univ hF_cd.contDiffOn (mem_univ (s, b s)) hbd
    have hFa := hasDerivAt_comp_graph_real isOpen_univ hF_cd.contDiffOn (mem_univ (s, a s)) had
    have hce_s : Continuous (fun x ↦ partialSnd e (x, s)) :=
      (contDiffOn_univ.mp (he_cd.contDiffOn.partialSnd isOpen_univ (n := 0))).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hsub_int := intervalIntegral.integral_interval_sub_left
      (hce_s.intervalIntegrable (μ := volume) 0 (b s))
      (hce_s.intervalIntegrable (μ := volume) 0 (a s))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hP_deriv x s)
      (hce_s.intervalIntegrable (μ := volume) (a s) (b s))
    rw [hIeq]; convert hFb.sub hFa using 1
    dsimp only [d]; simp only [mul_one, mul_neg, hF_fst, hF_snd]; linarith [hsub_int, hFTC]
  have hI_nonpos : ∀ s : ℝ, d s ≤ 0 := fun s ↦ by
    have h1 : 0 ≤ e (b s, s) - P (b s, s) := by
      dsimp only [e, P, phi4EnergyDensity, Φ, Φt, Φx, partialSnd_def, partialFst_def,
        Function.uncurry]
      nlinarith [sq_nonneg (deriv (fun r ↦ φ (b s) r) s - deriv (fun y ↦ φ y s) (b s)),
        sq_nonneg (φ (b s) s ^ 2 - 1)]
    have h2 : 0 ≤ e (a s, s) + P (a s, s) := by
      dsimp only [e, P, phi4EnergyDensity, Φ, Φt, Φx, partialSnd_def, partialFst_def,
        Function.uncurry]
      nlinarith [sq_nonneg (deriv (fun r ↦ φ (a s) r) s + deriv (fun y ↦ φ y s) (a s)),
        sq_nonneg (φ (a s) s ^ 2 - 1)]
    dsimp [d]; linarith
  simpa [a, b, e] using antitone_of_hasDerivAt_nonpos hI_deriv hI_nonpos ht

private theorem phi4EnergyDensity_interval_le_of_le {φ : ℝ → ℝ → ℝ} (hφ : IsPhi4Solution φ)
    {t₁ s t₂ R R' : ℝ} (hs1 : t₁ ≤ s) (hs2 : s ≤ t₂) (hR : R ≤ R') :
    ∫ x in R..R', phi4EnergyDensity φ x s ≤
      ∫ x in (R - (t₂ - t₁))..(R' + (t₂ - t₁)), phi4EnergyDensity φ x t₁ := by
  obtain ⟨hφ1, _⟩ := (isPhi4Solution_iff _).mp hφ
  have he_cont : Continuous (fun x ↦ phi4EnergyDensity φ x s) :=
    (continuous_phi4EnergyDensity hφ1).comp (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_mono_interval (μ := volume)
    (c := R - (t₂ - t₁) + (s - t₁)) (d := R' + (t₂ - t₁) - (s - t₁))
    (by linarith [hs2]) hR (by linarith [hs2])
    (Filter.Eventually.of_forall fun x ↦ phi4EnergyDensity_nonneg φ x s)
    (he_cont.intervalIntegrable _ _)).trans
    (phi4EnergyDensity_cone_mono hφ hs1 (R - (t₂ - t₁)) (R' + (t₂ - t₁)))

private theorem integrable_phi4EnergyDensity_fwd {φ : ℝ → ℝ → ℝ} (hφ : IsPhi4Solution φ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (hE : Integrable (fun x ↦ phi4EnergyDensity φ x t₁)) :
    Integrable (fun x ↦ phi4EnergyDensity φ x t₂) ∧
      ∫ x : ℝ, phi4EnergyDensity φ x t₂ ≤ ∫ x : ℝ, phi4EnergyDensity φ x t₁ := by
  obtain ⟨hφ1, _⟩ := (isPhi4Solution_iff _).mp hφ
  have hcont : Continuous (fun x ↦ phi4EnergyDensity φ x t₂) :=
    (continuous_phi4EnergyDensity hφ1).comp (continuous_id.prodMk continuous_const)
  have hbd : ∀ n : ℕ, ∫ x in -(n : ℝ)..(n : ℝ), phi4EnergyDensity φ x t₂ ≤
      ∫ x : ℝ, phi4EnergyDensity φ x t₁ := fun n ↦ by
    refine (phi4EnergyDensity_interval_le_of_le hφ ht le_rfl (by linarith : -(n : ℝ) ≤ n)).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hE (Filter.Eventually.of_forall (phi4EnergyDensity_nonneg φ · t₁))
  have hInt : Integrable (fun x ↦ phi4EnergyDensity φ x t₂) :=
    integrable_of_intervalIntegral_norm_bounded (∫ x, phi4EnergyDensity φ x t₁)
      (fun _ ↦ hcont.integrableOn_Ioc) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop (Filter.Eventually.of_forall fun n ↦ by
        simp_rw [Real.norm_of_nonneg (phi4EnergyDensity_nonneg φ _ t₂)]; exact hbd n)
  exact ⟨hInt, le_of_tendsto (intervalIntegral_tendsto_integral hInt
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop)
    (Filter.Eventually.of_forall hbd)⟩

private theorem phi4EnergyDensity_any_time {φ : ℝ → ℝ → ℝ} (hφ : IsPhi4Solution φ)
    {t₁ : ℝ} (hE : Integrable (fun x ↦ phi4EnergyDensity φ x t₁)) (t₂ : ℝ) :
    Integrable (fun x ↦ phi4EnergyDensity φ x t₂) ∧
      ∫ x : ℝ, phi4EnergyDensity φ x t₂ ≤ ∫ x : ℝ, phi4EnergyDensity φ x t₁ := by
  rcases le_total t₁ t₂ with hle | hle
  · exact integrable_phi4EnergyDensity_fwd hφ hle hE
  · have hE' : Integrable (fun x ↦ phi4EnergyDensity (fun y s ↦ φ y (-s)) x (-t₁)) := by
      simpa [phi4EnergyDensity_neg_time] using hE
    simpa [phi4EnergyDensity_neg_time] using
      integrable_phi4EnergyDensity_fwd (isPhi4Solution_neg_time hφ) (neg_le_neg hle) hE'

/-- Global integrability of dynamical energy density propagates to all times `t₂ : ℝ` for any
classical `ϕ^4` solution. -/
theorem integrable_phi4EnergyDensity_of_isPhi4Solution {φ : ℝ → ℝ → ℝ} (hφ : IsPhi4Solution φ)
    {t₁ : ℝ} (hE : Integrable (fun x ↦ phi4EnergyDensity φ x t₁)) (t₂ : ℝ) :
    Integrable (fun x ↦ phi4EnergyDensity φ x t₂) :=
  (phi4EnergyDensity_any_time hφ hE t₂).1

/-- Conservation of total dynamical energy `∫ x, phi4EnergyDensity φ x t` across all times. -/
theorem phi4Energy_conserved {φ : ℝ → ℝ → ℝ} (hφ : IsPhi4Solution φ)
    {t₁ : ℝ} (hE : Integrable (fun x ↦ phi4EnergyDensity φ x t₁)) (t₂ : ℝ) :
    ∫ x : ℝ, phi4EnergyDensity φ x t₂ = ∫ x : ℝ, phi4EnergyDensity φ x t₁ :=
  le_antisymm (phi4EnergyDensity_any_time hφ hE t₂).2
    (phi4EnergyDensity_any_time hφ (integrable_phi4EnergyDensity_of_isPhi4Solution hφ hE t₂) t₁).2

private theorem phi4_pointwise_disp_le {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) {t₁ t₂ δ : ℝ} (ht : t₁ ≤ t₂) (hδ : 0 < δ) (x : ℝ) :
    |φ x t₂ - φ x t₁| ≤ ∫ s in t₁..t₂, (δ / 2 + phi4EnergyDensity φ x s / δ) := by
  have hφ_t : ContDiff ℝ 2 (fun s ↦ φ x s) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hc_e : Continuous (fun s ↦ phi4EnergyDensity φ x s) :=
    (continuous_phi4EnergyDensity hφ).comp (continuous_const.prodMk continuous_id)
  rw [(intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
      (hφ_t.differentiable two_ne_zero s).hasDerivAt)
      ((hφ_t.continuous_deriv one_le_two).intervalIntegrable _ _)).symm]
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
    (intervalIntegral.integral_mono_on ht
      ((hφ_t.continuous_deriv one_le_two).abs.intervalIntegrable _ _)
      ((continuous_const.add (hc_e.div_const δ)).intervalIntegrable _ _) fun s _ ↦ ?_)
  have hs1 := sq_nonneg (δ - |deriv (fun r ↦ φ x r) s|)
  have hs2 : 1 / 2 * (deriv (fun r ↦ φ x r) s) ^ 2 ≤ phi4EnergyDensity φ x s := by
    rw [phi4EnergyDensity]
    linarith [sq_nonneg (deriv (fun y ↦ φ y s) x), sq_nonneg (φ x s ^ 2 - 1)]
  exact (mul_le_mul_iff_right₀ hδ).mp (by
    rw [mul_add, mul_div_cancel₀ _ hδ.ne']; nlinarith [sq_abs (deriv (fun r ↦ φ x r) s)])

private theorem interval_disp_le_aux (f e : ℝ → ℝ → ℝ) {t₁ t₂ δ R : ℝ}
    (ht : t₁ ≤ t₂) (hδ : 0 < δ)
    (hcf : Continuous (fun x ↦ |f x t₂ - f x t₁|))
    (hce : Continuous (Function.uncurry e))
    (he_nn : ∀ x, 0 ≤ e x t₁) (he_int : Integrable (fun x ↦ e x t₁))
    (h_pt : ∀ x, |f x t₂ - f x t₁| ≤ ∫ s in t₁..t₂, (δ / 2 + e x s / δ))
    (h_en : ∀ s ∈ Icc t₁ t₂, ∫ x in R..(R + 1), e x s ≤
      ∫ x in (R - (t₂ - t₁))..(R + 1 + (t₂ - t₁)), e x t₁) :
    ∫ x in R..(R + 1), |f x t₂ - f x t₁| ≤ (t₂ - t₁) * (δ / 2) +
      (t₂ - t₁) / δ * ∫ x in Ici (R - (t₂ - t₁)), e x t₁ := by
  have h_abs_int := hcf.intervalIntegrable (μ := volume) R (R + 1)
  have hR : R ≤ R + 1 := by linarith
  have hc_F : Continuous (Function.uncurry fun x s ↦ δ / 2 + e x s / δ) :=
    continuous_const.add (hce.div_const δ)
  have hint : Integrable (Function.uncurry fun x s ↦ δ / 2 + e x s / δ)
      ((volume.restrict (Ioc R (R + 1))).prod (volume.restrict (Ioc t₁ t₂))) := by
    rw [Measure.prod_restrict]
    exact (hc_F.continuousOn.integrableOn_compact ((isCompact_Icc (a := R) (b := R + 1)).prod
      (isCompact_Icc (a := t₁) (b := t₂)))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have houter_int : IntervalIntegrable
      (fun x ↦ ∫ s in t₁..t₂, δ / 2 + e x s / δ) volume R (R + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    simp_rw [intervalIntegral.integral_of_le ht]; exact hint.integral_prod_left
  have houter_s_int : IntervalIntegrable
      (fun s ↦ ∫ x in R..(R + 1), δ / 2 + e x s / δ) volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    simp_rw [intervalIntegral.integral_of_le hR]; exact hint.integral_prod_right
  have hswap : (∫ x in R..(R + 1), ∫ s in t₁..t₂, δ / 2 + e x s / δ) =
      ∫ s in t₁..t₂, ∫ x in R..(R + 1), δ / 2 + e x s / δ := by
    simp_rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hR]
    exact MeasureTheory.integral_integral_swap hint
  have h1 := intervalIntegral.integral_mono_on (by linarith) h_abs_int houter_int fun x _ ↦ h_pt x
  have hm : ∫ s in t₁..t₂, ∫ x in R..(R + 1), (δ / 2 + e x s / δ) ≤
      (t₂ - t₁) * (δ / 2 + (∫ x in Ici (R - (t₂ - t₁)), e x t₁) / δ) := by
    refine (intervalIntegral.integral_mono_on
      (g := fun _ ↦ δ / 2 + (∫ x in Ici (R - (t₂ - t₁)), e x t₁) / δ)
      ht houter_s_int intervalIntegrable_const fun s hs ↦ ?_).trans_eq
      (by simp [intervalIntegral.integral_const]; ring)
    have hiF : IntervalIntegrable (fun x ↦ e x s / δ) volume R (R + 1) :=
      ((hce.comp (continuous_id.prodMk continuous_const)).div_const δ).intervalIntegrable R (R + 1)
    rw [intervalIntegral.integral_add
        (intervalIntegrable_const (c := δ / 2) (a := R) (b := R + 1)) hiF,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul,
      intervalIntegral.integral_div]
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ hδ.le) (δ / 2)
    refine (h_en s hs).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set he_int.integrableOn (Filter.Eventually.of_forall he_nn)
      (Filter.Eventually.of_forall fun _ hx ↦ hx.1.le)
  calc ∫ x in R..(R + 1), |f x t₂ - f x t₁|
      ≤ ∫ x in R..(R + 1), ∫ s in t₁..t₂, (δ / 2 + e x s / δ) := h1
    _ = ∫ s in t₁..t₂, ∫ x in R..(R + 1), (δ / 2 + e x s / δ) := hswap
    _ ≤ (t₂ - t₁) * (δ / 2 + (∫ x in Ici (R - (t₂ - t₁)), e x t₁) / δ) := hm
    _ = (t₂ - t₁) * (δ / 2) + (t₂ - t₁) / δ * ∫ x in Ici (R - (t₂ - t₁)), e x t₁ := by ring

private theorem phi4_interval_disp_le {φ : ℝ → ℝ → ℝ} (hφ : IsPhi4Solution φ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (hE : Integrable (fun x ↦ phi4EnergyDensity φ x t₁)) {δ R : ℝ}
    (hδ : 0 < δ) :
    ∫ x in R..(R + 1), |φ x t₂ - φ x t₁| ≤ (t₂ - t₁) * (δ / 2) +
      (t₂ - t₁) / δ * ∫ x in Ici (R - (t₂ - t₁)), phi4EnergyDensity φ x t₁ := by
  obtain ⟨hφ1, _⟩ := (isPhi4Solution_iff _).mp hφ
  have hφc := (hφ1.of_le one_le_two).continuous
  exact interval_disp_le_aux φ (phi4EnergyDensity φ) ht hδ
    ((hφc.comp (continuous_id.prodMk continuous_const)).sub
      (hφc.comp (continuous_id.prodMk continuous_const))).abs (continuous_phi4EnergyDensity hφ1)
    (fun x ↦ phi4EnergyDensity_nonneg φ x t₁) hE (phi4_pointwise_disp_le hφ1 ht hδ)
    fun s hs ↦ phi4EnergyDensity_interval_le_of_le hφ hs.1 hs.2 (by linarith)

private theorem tendsto_atTop_eq_of_isPhi4Solution_le {φ : ℝ → ℝ → ℝ} (hφ : IsPhi4Solution φ)
    {t₁ t₂ l₁ l₂ : ℝ} (ht : t₁ ≤ t₂) (hE : Integrable (fun x ↦ phi4EnergyDensity φ x t₁))
    (h1 : Tendsto (fun x ↦ φ x t₁) atTop (𝓝 l₁))
    (h2 : Tendsto (fun x ↦ φ x t₂) atTop (𝓝 l₂)) : l₁ = l₂ := by
  obtain ⟨hφ1, _⟩ := (isPhi4Solution_iff _).mp hφ
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact tendsto_nhds_unique h1 h2
  by_contra hne
  let c : ℝ := |l₂ - l₁|; have hc : 0 < c := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr hlt
  let δ : ℝ := c / (4 * (t₂ - t₁)); have hδ : 0 < δ := div_pos hc (mul_pos (by norm_num) hdt)
  have htail_lim : Tendsto
      (fun R ↦ (t₂ - t₁) / δ * ∫ x in Ici (R - (t₂ - t₁)), phi4EnergyDensity φ x t₁)
      atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (tendsto_integral_Ici_zero
      (tendsto_atTop_add_const_right atTop (-(t₂ - t₁)) tendsto_id)).const_mul ((t₂ - t₁) / δ)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htail_lim.eventually
    (Iio_mem_nhds (div_pos hc (by norm_num : (0 : ℝ) < 8))))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp ((h2.sub h1).eventually
    (Metric.ball_mem_nhds (l₂ - l₁) (div_pos hc (by norm_num : (0 : ℝ) < 2))))
  let R : ℝ := max R₁ R₂
  have hφc := (hφ1.of_le one_le_two).continuous
  have hc_abs : Continuous (fun x ↦ |φ x t₂ - φ x t₁|) :=
    ((hφc.comp (continuous_id.prodMk continuous_const)).sub
      (hφc.comp (continuous_id.prodMk continuous_const))).abs
  have hlower : c / 2 ≤ ∫ x in R..(R + 1), |φ x t₂ - φ x t₁| := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (a := R) (b := R + 1) (by linarith)
      (intervalIntegrable_const (c := c / 2)) (hc_abs.intervalIntegrable _ _) fun x hx ↦ by
        have hb : |(φ x t₂ - φ x t₁) - (l₂ - l₁)| < c / 2 := by
          rw [← Real.dist_eq]; exact hR₂ x (le_trans (le_max_right R₁ R₂) hx.1)
        have htri := abs_sub_abs_le_abs_sub (l₂ - l₁) (φ x t₂ - φ x t₁)
        rw [abs_sub_comm (l₂ - l₁)] at htri; linarith
    simpa using hm
  have hupper := phi4_interval_disp_le hφ ht hE (R := R) hδ
  have hterm1 : (t₂ - t₁) * (δ / 2) = c / 8 := by dsimp [δ]; field_simp [hdt.ne']; ring
  linarith [hlower, hupper, hR₁ R (le_max_left R₁ R₂)]

/-- Existence and quantization `Q ∈ {-1, 0, 1}` of a time-independent conserved topological
charge for any finite-energy classical `(1+1)`D `ϕ^4` solution. -/
theorem exists_conserved_topologicalCharge {φ : ℝ → ℝ → ℝ}
    (hφ : IsPhi4Solution φ) {t₁ : ℝ} (hE : Integrable (fun x ↦ phi4EnergyDensity φ x t₁)) :
    ∃ Q : ℝ, Q ∈ ({-1, 0, 1} : Set ℝ) ∧ ∀ t : ℝ, HasTopologicalCharge (fun x ↦ φ x t) Q := by
  obtain ⟨hφ1, _⟩ := (isPhi4Solution_iff _).mp hφ
  have hEt := integrable_phi4EnergyDensity_of_isPhi4Solution hφ hE
  have hSlice : ∀ t : ℝ, ContDiff ℝ 1 (fun x ↦ φ x t) := fun t ↦
    (hφ1.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  have hStat : ∀ t : ℝ, Integrable (phi4StaticEnergyDensity (fun x ↦ φ x t)) := fun t ↦
    (hEt t).mono' (by
      have hc1 := (hSlice t).continuous; have hc2 := (hSlice t).continuous_deriv le_rfl
      rw [show phi4StaticEnergyDensity (fun x ↦ φ x t) = fun x ↦
          1 / 2 * (deriv (fun y ↦ φ y t) x) ^ 2 + 1 / 2 * (φ x t ^ 2 - 1) ^ 2 from
        funext fun x ↦ phi4StaticEnergyDensity_apply _ x]
      exact (((hc2.pow 2).const_mul _).add
        ((((hc1.pow 2).sub continuous_const).pow 2).const_mul _)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (phi4StaticEnergyDensity_nonneg _ x)]
        exact phi4StaticEnergyDensity_le_phi4EnergyDensity φ x t)
  obtain ⟨⟨l_top, hlt_mem, hlt_lim⟩, ⟨l_bot, hlb_mem, hlb_lim⟩⟩ :=
    exists_tendsto_of_integrable_phi4StaticEnergyDensity (hSlice t₁) (hStat t₁)
  refine ⟨(l_top - l_bot) / 2, ?_, fun t ↦ ?_⟩
  · rcases (by simpa using hlb_mem : l_bot = -1 ∨ l_bot = 1) with rfl | rfl <;>
      rcases (by simpa using hlt_mem : l_top = -1 ∨ l_top = 1) with rfl | rfl <;> norm_num
  · obtain ⟨⟨lt', _, hlt'_lim⟩, ⟨lb', _, hlb'_lim⟩⟩ :=
      exists_tendsto_of_integrable_phi4StaticEnergyDensity (hSlice t) (hStat t)
    have htop_eq : l_top = lt' := by
      rcases le_total t₁ t with ht | ht
      · exact tendsto_atTop_eq_of_isPhi4Solution_le hφ ht (hEt t₁) hlt_lim hlt'_lim
      · exact (tendsto_atTop_eq_of_isPhi4Solution_le hφ ht (hEt t) hlt'_lim hlt_lim).symm
    have hbot_eq : l_bot = lb' := by
      have hEt_neg : ∀ s, Integrable (fun x ↦ phi4EnergyDensity (fun y r ↦ φ (-y) r) x s) :=
        fun s ↦ by simp_rw [phi4EnergyDensity_neg_space]; exact (hEt s).comp_neg
      rcases le_total t₁ t with ht | ht
      · exact tendsto_atTop_eq_of_isPhi4Solution_le (isPhi4Solution_neg_space hφ) ht (hEt_neg t₁)
          (hlb_lim.comp tendsto_neg_atTop_atBot) (hlb'_lim.comp tendsto_neg_atTop_atBot)
      · exact (tendsto_atTop_eq_of_isPhi4Solution_le (isPhi4Solution_neg_space hφ) ht (hEt_neg t)
          (hlb'_lim.comp tendsto_neg_atTop_atBot) (hlb_lim.comp tendsto_neg_atTop_atBot)).symm
    exact ⟨l_bot, l_top, hbot_eq ▸ hlb'_lim, htop_eq ▸ hlt'_lim, rfl⟩

/-- Conservation of topological charge for finite-energy classical `(1+1)`D `ϕ^4` solutions. -/
theorem topologicalCharge_conserved {φ : ℝ → ℝ → ℝ}
    (hφ : IsPhi4Solution φ) {t₁ t₂ Q₁ Q₂ : ℝ}
    (hE : Integrable (fun x ↦ phi4EnergyDensity φ x t₁))
    (hQ₁ : HasTopologicalCharge (fun x ↦ φ x t₁) Q₁)
    (hQ₂ : HasTopologicalCharge (fun x ↦ φ x t₂) Q₂) : Q₁ = Q₂ := by
  obtain ⟨Q, _, hQ⟩ := exists_conserved_topologicalCharge hφ hE
  rw [hQ₁.unique (hQ t₁), hQ₂.unique (hQ t₂)]

/-- Non-vacuity witness showing `topologicalCharge_conserved` and
`exists_conserved_topologicalCharge` are jointly satisfied on `kinkProfile x₀`. -/
theorem topologicalCharge_conserved_kinkProfile_witness (x₀ t₁ : ℝ) :
    IsPhi4Solution (fun x _ ↦ kinkProfile x₀ x) ∧
      Integrable (fun x ↦ phi4EnergyDensity (fun y _ ↦ kinkProfile x₀ y) x t₁) ∧
      HasTopologicalCharge (fun x ↦ kinkProfile x₀ x) 1 :=
  ⟨isPhi4Solution_kinkProfile x₀, integrable_phi4EnergyDensity_kinkProfile x₀ t₁,
    hasTopologicalCharge_kinkProfile x₀⟩

/-! ## Linearized Pöschl–Teller Operator, Crum–Darboux Factorization, and Eigenmodes -/

/-- Pöschl–Teller potential `U(x) = 6 * kink(x)^2 - 2` of linearized kink perturbations. -/
noncomputable def kinkLinearPotential (x : ℝ) : ℝ := 6 * kink x ^ 2 - 2
theorem kinkLinearPotential_def : kinkLinearPotential = fun x ↦ 6 * kink x ^ 2 - 2 := by rfl
@[simp] theorem kinkLinearPotential_apply (x : ℝ) :
    kinkLinearPotential x = 6 * kink x ^ 2 - 2 := by rfl

theorem kinkLinearPotential_eq_four_sub_six_sech_sq (x : ℝ) :
    kinkLinearPotential x = 4 - 6 * sech x ^ 2 := by
  rw [kinkLinearPotential_apply, kink_apply]; linarith [Real.tanh_sq_add_sech_sq x]

/-- Complex-valued extension `-η''(x) + kinkLinearPotential(x) * η(x)` of the linearized kink
Schrödinger operator. -/
noncomputable def kinkLinearOpC (η : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (deriv η) x + (kinkLinearPotential x : ℂ) * η x
theorem kinkLinearOpC_def :
    kinkLinearOpC = fun η x ↦ -deriv (deriv η) x + (kinkLinearPotential x : ℂ) * η x := by rfl
@[simp] theorem kinkLinearOpC_apply (η : ℝ → ℂ) (x : ℝ) :
    kinkLinearOpC η x = -deriv (deriv η) x + (kinkLinearPotential x : ℂ) * η x := by rfl

/-- Compatibility of `kinkLinearOpC` with `ODE.schrodingerOp kinkLinearPotential` on `C²` real
profiles. -/
theorem kinkLinearOpC_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    kinkLinearOpC (fun y ↦ (f y : ℂ)) x =
      (ODE.schrodingerOp kinkLinearPotential f x : ℂ) := by
  have hd1 : deriv (fun y ↦ (f y : ℂ)) = fun y ↦ ((deriv f y : ℝ) : ℂ) :=
    funext fun y ↦ (((hf.differentiable (by decide) y).hasDerivAt).ofReal_comp).deriv
  have hd2 : deriv (deriv (fun y ↦ (f y : ℂ))) x = ((deriv (deriv f) x : ℝ) : ℂ) := by
    rw [hd1]
    exact ((((hf.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt).ofReal_comp).deriv
  simp [ODE.schrodingerOp_apply, hd2]

/-- Linearization of `phi4WaveOp` around `kink(x) + ε * η(x, t)` at `ε = 0`. -/
theorem hasDerivAt_phi4WaveOp_kink_perturbation {η : ℝ → ℝ → ℝ} (x t : ℝ)
    (hηx : ContDiff ℝ 2 (fun y ↦ η y t)) (hηt : ContDiff ℝ 2 (fun s ↦ η x s)) :
    HasDerivAt (fun ε : ℝ ↦ phi4WaveOp (fun y s ↦ kink y + ε * η y s) x t)
      (deriv (deriv (fun s ↦ η x s)) t +
        ODE.schrodingerOp kinkLinearPotential (fun y ↦ η y t) x) 0 := by
  have hk_sol := ((isPhi4Solution_iff _).mp isPhi4Solution_kink).2 x t
  simp only [phi4WaveOp_apply] at hk_sol
  rw [show deriv (deriv (fun _ : ℝ ↦ kink x)) t = 0 by simp] at hk_sol
  have hdt2 : ∀ ε : ℝ, deriv (deriv (fun s ↦ kink x + ε * η x s)) t =
      ε * deriv (deriv (fun s ↦ η x s)) t := fun ε ↦ by
    rw [show deriv (fun s ↦ kink x + ε * η x s) = fun s ↦ ε * deriv (fun r ↦ η x r) s from
      funext fun s ↦ (((hasDerivAt_const s (kink x)).add
        (((hηt.differentiable (by decide) s).hasDerivAt).const_mul ε)).deriv.trans (zero_add _))]
    exact ((((hηt.iterate_deriv' 1 1).differentiable (by decide) t).hasDerivAt).const_mul ε).deriv
  have hkc : ContDiff ℝ 2 kink := by rw [kink_def]; exact Real.contDiff_tanh
  have hdx2 : ∀ ε : ℝ, deriv (deriv (fun y ↦ kink y + ε * η y t)) x =
      deriv (deriv kink) x + ε * deriv (deriv (fun y ↦ η y t)) x := fun ε ↦ by
    rw [show deriv (fun y ↦ kink y + ε * η y t) = fun y ↦ deriv kink y + ε * deriv (fun z ↦ η z t) y
      from funext fun y ↦ (((hkc.differentiable (by decide) y).hasDerivAt).add
        (((hηx.differentiable (by decide) y).hasDerivAt).const_mul ε)).deriv]
    exact ((((hkc.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt).add
      ((((hηx.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt).const_mul ε)).deriv
  set a₁ := deriv (deriv (fun s ↦ η x s)) t +
    ODE.schrodingerOp kinkLinearPotential (fun y ↦ η y t) x
  rw [show (fun ε : ℝ ↦ phi4WaveOp (fun y s ↦ kink y + ε * η y s) x t) =
      fun ε : ℝ ↦ ε * a₁ + ε ^ 2 * (6 * kink x * η x t ^ 2) + ε ^ 3 * (2 * η x t ^ 3) from
    funext fun ε ↦ by
      dsimp only [a₁]
      rw [phi4WaveOp_apply, hdt2 ε, hdx2 ε, ODE.schrodingerOp_apply, kinkLinearPotential_apply]
      linarith [hk_sol]]
  have hid := hasDerivAt_id (0 : ℝ)
  exact ((((hid.mul_const a₁).add ((hid.pow 2).mul_const (6 * kink x * η x t ^ 2))).add
    ((hid.pow 3).mul_const (2 * η x t ^ 3))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

/-- Harmonic cosine linearization around the kink `kink(x) + ε * η(x) * cos(ω * t)`. -/
theorem hasDerivAt_phi4WaveOp_harmonic_cos {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (ω x t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ phi4WaveOp (fun y s ↦ kink y + ε * (η y * Real.cos (ω * s))) x t)
      ((ODE.schrodingerOp kinkLinearPotential η x - ω ^ 2 * η x) * Real.cos (ω * t)) 0 := by
  have hd_cos1 : ∀ s : ℝ, HasDerivAt (fun r ↦ η x * Real.cos (ω * r))
      (-(η x * ω) * Real.sin (ω * s)) s := fun s ↦ by
    convert ((Real.hasDerivAt_cos (ω * s)).scomp s ((hasDerivAt_id s).const_mul ω)).const_mul
      (η x) using 1 <;> [(ext r; simp); ring]
  have hd_cos2 : deriv (deriv (fun s ↦ η x * Real.cos (ω * s))) t =
      -ω ^ 2 * η x * Real.cos (ω * t) := by
    rw [funext fun s ↦ (hd_cos1 s).deriv]; refine HasDerivAt.deriv ?_
    convert ((Real.hasDerivAt_sin (ω * t)).scomp t ((hasDerivAt_id t).const_mul ω)).const_mul
      (-(η x * ω)) using 1 <;> [(ext r; simp); ring]
  have hdx2 : ODE.schrodingerOp kinkLinearPotential (fun y ↦ η y * Real.cos (ω * t)) x =
      ODE.schrodingerOp kinkLinearPotential η x * Real.cos (ω * t) := by
    rw [show (fun y ↦ η y * Real.cos (ω * t)) = fun y ↦ Real.cos (ω * t) * η y by ext y; ring,
      ODE.schrodingerOp_smul]; ring
  have hp := hasDerivAt_phi4WaveOp_kink_perturbation (η := fun y s ↦ η y * Real.cos (ω * s))
    x t (hη.mul contDiff_const)
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  convert hp using 1; rw [hd_cos2, hdx2]; ring

private theorem hasDerivAt_cexp_mul_I (ω y : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ)))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ))) y := by
  simpa [mul_comm] using
    (((hasDerivAt_id y).ofReal_comp).const_mul (Complex.I * (ω : ℂ))).cexp

private theorem deriv_deriv_cexp_mul_I (ω y : ℝ) :
    deriv (deriv (fun r : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ)))) y =
      -(ω ^ 2 : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) := by
  rw [show deriv (fun r : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ))) = fun r : ℝ ↦
      Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ)) from
    funext fun r ↦ (hasDerivAt_cexp_mul_I ω r).deriv,
    ((hasDerivAt_cexp_mul_I ω y).const_mul (Complex.I * (ω : ℂ))).deriv,
    show Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ) *
      Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ))) =
      Complex.I ^ 2 * (ω : ℂ) ^ 2 * Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) by ring]
  simp

/-- Complex harmonic linearization for `kink(x) + ε * η(x) * exp(i * ω * t)`. -/
theorem hasDerivAt_phi4WaveOpC_harmonic_exp {η : ℝ → ℂ} (hη : ContDiff ℝ 2 η) (ω x t : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        deriv (deriv (fun s : ℝ ↦ (kink x : ℂ) + (ε : ℂ) * η x *
          Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))) t -
        deriv (deriv (fun y : ℝ ↦ (kink y : ℂ) + (ε : ℂ) * η y *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) x +
        2 * ((kink x : ℂ) + (ε : ℂ) * η x * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) *
          (((kink x : ℂ) + (ε : ℂ) * η x * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) ^ 2 - 1))
      ((kinkLinearOpC η x - (ω ^ 2 : ℂ) * η x) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) 0 := by
  let E : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))
  have hdt2 : ∀ ε : ℝ, deriv (deriv (fun s : ℝ ↦ (kink x : ℂ) + (ε : ℂ) * η x * E s)) t =
      (ε : ℂ) * η x * (-(ω ^ 2 : ℂ) * E t) := fun ε ↦ by
    rw [show deriv (fun s : ℝ ↦ (kink x : ℂ) + (ε : ℂ) * η x * E s) =
        fun s : ℝ ↦ (ε : ℂ) * η x * deriv E s from funext fun s ↦ by
      have hd := (hasDerivAt_const s (kink x : ℂ)).add
        ((hasDerivAt_cexp_mul_I ω s).const_mul ((ε : ℂ) * η x))
      have hd' : HasDerivAt (fun r : ℝ ↦ (kink x : ℂ) + (ε : ℂ) * η x * E r)
          ((ε : ℂ) * η x * (Complex.I * (ω : ℂ) * E s)) s :=
        (hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
          simp only [Pi.add_apply]; ring)).congr_deriv (by ring)
      rw [hd'.deriv, (hasDerivAt_cexp_mul_I ω s).deriv]]
    have hdE : DifferentiableAt ℝ (deriv E) t := by
      rw [funext fun s ↦ (hasDerivAt_cexp_mul_I ω s).deriv]
      exact ((hasDerivAt_cexp_mul_I ω t).const_mul _).differentiableAt
    rw [((hdE.hasDerivAt).const_mul ((ε : ℂ) * η x)).deriv, deriv_deriv_cexp_mul_I]
  have hkc : ContDiff ℝ 2 kink := by rw [kink_def]; exact Real.contDiff_tanh
  have hdx2 : ∀ ε : ℝ, deriv (deriv (fun y : ℝ ↦ (kink y : ℂ) + (ε : ℂ) * η y * E t)) x =
      ((deriv (deriv kink) x : ℝ) : ℂ) + (ε : ℂ) * E t * deriv (deriv η) x := fun ε ↦ by
    have hmul : (fun y : ℝ ↦ (kink y : ℂ) + (ε : ℂ) * η y * E t) =
        fun y : ℝ ↦ (kink y : ℂ) + ((ε : ℂ) * E t) * η y := by ext y; ring
    rw [hmul, show deriv (fun y : ℝ ↦ (kink y : ℂ) + ((ε : ℂ) * E t) * η y) =
        fun y ↦ ((deriv kink y : ℝ) : ℂ) + ((ε : ℂ) * E t) * deriv η y from funext fun y ↦
      ((((hkc.differentiable (by decide) y).hasDerivAt).ofReal_comp).add
        (((hη.differentiable (by decide) y).hasDerivAt).const_mul ((ε : ℂ) * E t))).deriv]
    exact (((((hkc.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt).ofReal_comp).add
      ((((hη.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt).const_mul
        ((ε : ℂ) * E t))).deriv
  have hk_sol : ((deriv (deriv kink) x : ℝ) : ℂ) =
      2 * (kink x : ℂ) * ((kink x : ℂ) ^ 2 - 1) := by
    have h := ((isPhi4Solution_iff _).mp isPhi4Solution_kink).2 x t
    simp only [phi4WaveOp_apply] at h
    rw [show deriv (deriv (fun _ : ℝ ↦ kink x)) t = 0 by simp, zero_sub] at h
    exact_mod_cast (by linarith [h] : deriv (deriv kink) x = 2 * kink x * (kink x ^ 2 - 1))
  let c₁ : ℂ := (kinkLinearOpC η x - (ω ^ 2 : ℂ) * η x) * E t
  let c₂ : ℂ := 6 * (kink x : ℂ) * η x ^ 2 * E t ^ 2
  let c₃ : ℂ := 2 * η x ^ 3 * E t ^ 3
  rw [show (fun ε : ℝ ↦ deriv (deriv (fun s : ℝ ↦ (kink x : ℂ) + (ε : ℂ) * η x * E s)) t -
      deriv (deriv (fun y : ℝ ↦ (kink y : ℂ) + (ε : ℂ) * η y * E t)) x +
      2 * ((kink x : ℂ) + (ε : ℂ) * η x * E t) *
        (((kink x : ℂ) + (ε : ℂ) * η x * E t) ^ 2 - 1)) =
      fun ε : ℝ ↦ (ε : ℂ) * c₁ + (ε : ℂ) ^ 2 * c₂ + (ε : ℂ) ^ 3 * c₃ from funext fun ε ↦ by
    rw [hdt2 ε, hdx2 ε, hk_sol]; dsimp only [c₁, c₂, c₃]
    rw [kinkLinearOpC_apply, kinkLinearPotential_apply]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring]
  have hid : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hd := ((hid.mul_const c₁).add ((hid.pow 2).mul_const c₂)).add ((hid.pow 3).mul_const c₃)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply]; rfl
  · dsimp only [c₁, E]; simp [kinkLinearPotential_apply, kink_apply]

/-- First Crum–Darboux forward operator `D₁ ψ(x) = ψ'(x) - tanh(x) * ψ(x)`. -/
noncomputable def darbouxD1 (ψ : ℝ → ℂ) (x : ℝ) : ℂ := deriv ψ x - (Real.tanh x : ℂ) * ψ x
theorem darbouxD1_def : darbouxD1 = fun ψ x ↦ deriv ψ x - (Real.tanh x : ℂ) * ψ x := by rfl
@[simp] theorem darbouxD1_apply (ψ : ℝ → ℂ) (x : ℝ) :
    darbouxD1 ψ x = deriv ψ x - (Real.tanh x : ℂ) * ψ x := by rfl

/-- Second Crum–Darboux forward operator `D₂ ψ(x) = ψ'(x) - 2 * tanh(x) * ψ(x)`. -/
noncomputable def darbouxD2 (ψ : ℝ → ℂ) (x : ℝ) : ℂ := deriv ψ x - 2 * (Real.tanh x : ℂ) * ψ x
theorem darbouxD2_def : darbouxD2 = fun ψ x ↦ deriv ψ x - 2 * (Real.tanh x : ℂ) * ψ x := by rfl
@[simp] theorem darbouxD2_apply (ψ : ℝ → ℂ) (x : ℝ) :
    darbouxD2 ψ x = deriv ψ x - 2 * (Real.tanh x : ℂ) * ψ x := by rfl

/-- Formal `L²` adjoint `D₁⁺ ψ(x) = -ψ'(x) - tanh(x) * ψ(x)` of `darbouxD1`. -/
noncomputable def darbouxD1Adj (ψ : ℝ → ℂ) (x : ℝ) : ℂ := -deriv ψ x - (Real.tanh x : ℂ) * ψ x
theorem darbouxD1Adj_def : darbouxD1Adj = fun ψ x ↦ -deriv ψ x - (Real.tanh x : ℂ) * ψ x := by rfl
@[simp] theorem darbouxD1Adj_apply (ψ : ℝ → ℂ) (x : ℝ) :
    darbouxD1Adj ψ x = -deriv ψ x - (Real.tanh x : ℂ) * ψ x := by rfl

/-- Formal `L²` adjoint `D₂⁺ ψ(x) = -ψ'(x) - 2 * tanh(x) * ψ(x)` of `darbouxD2`. -/
noncomputable def darbouxD2Adj (ψ : ℝ → ℂ) (x : ℝ) : ℂ := -deriv ψ x - 2 * (Real.tanh x : ℂ) * ψ x
theorem darbouxD2Adj_def :
    darbouxD2Adj = fun ψ x ↦ -deriv ψ x - 2 * (Real.tanh x : ℂ) * ψ x := by rfl
@[simp] theorem darbouxD2Adj_apply (ψ : ℝ → ℂ) (x : ℝ) :
    darbouxD2Adj ψ x = -deriv ψ x - 2 * (Real.tanh x : ℂ) * ψ x := by rfl

private theorem hasDerivAt_ofReal_tanh (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.tanh y : ℂ)) ((sech x ^ 2 : ℝ) : ℂ) x :=
  (Real.hasDerivAt_tanh_sech_sq x).ofReal_comp

private theorem ofReal_sech_sq_eq (x : ℝ) :
    ((sech x ^ 2 : ℝ) : ℂ) = 1 - (Real.tanh x : ℂ) ^ 2 := by
  exact_mod_cast (Real.one_sub_tanh_sq_eq_sech_sq x).symm

private theorem hasDerivAt_darbouxD1 {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    HasDerivAt (darbouxD1 ψ)
      (deriv (deriv ψ) x - (((sech x ^ 2 : ℝ) : ℂ) * ψ x + (Real.tanh x : ℂ) * deriv ψ x)) x := by
  rw [darbouxD1_def]
  exact (((hψ.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt).sub
    ((hasDerivAt_ofReal_tanh x).mul ((hψ.differentiable (by decide) x).hasDerivAt))

/-- Explicit second-order expansion of `D₂ (D₁ ψ)`. -/
theorem darbouxD2_darbouxD1_eq {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    darbouxD2 (darbouxD1 ψ) x = deriv (deriv ψ) x - 3 * (Real.tanh x : ℂ) * deriv ψ x +
      ((3 * Real.tanh x ^ 2 - 1 : ℝ) : ℂ) * ψ x := by
  rw [darbouxD2_apply, (hasDerivAt_darbouxD1 hψ x).deriv, darbouxD1_apply, ofReal_sech_sq_eq]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one]; ring

/-- Factorization `kinkLinearOpC = D₂ ∘ D₂⁺`. -/
theorem darbouxD2_darbouxD2Adj_eq_kinkLinearOpC {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    darbouxD2 (darbouxD2Adj ψ) x = kinkLinearOpC ψ x := by
  have hd : HasDerivAt (darbouxD2Adj ψ) (-deriv (deriv ψ) x -
      (2 * ((sech x ^ 2 : ℝ) : ℂ) * ψ x + 2 * (Real.tanh x : ℂ) * deriv ψ x)) x := by
    rw [darbouxD2Adj_def]
    exact ((((hψ.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt).neg).sub
      (((hasDerivAt_ofReal_tanh x).const_mul 2).mul ((hψ.differentiable (by decide) x).hasDerivAt))
  rw [darbouxD2_apply, hd.deriv, darbouxD2Adj_apply, kinkLinearOpC_apply, kinkLinearPotential_apply,
    kink_apply, ofReal_sech_sq_eq]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]; ring

/-- First Darboux intertwining identity `D₁⁺ (D₁ ψ) = -ψ'' + ψ`. -/
theorem darbouxD1Adj_darbouxD1_eq {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    darbouxD1Adj (darbouxD1 ψ) x = -deriv (deriv ψ) x + ψ x := by
  rw [darbouxD1Adj_apply, (hasDerivAt_darbouxD1 hψ x).deriv, darbouxD1_apply, ofReal_sech_sq_eq]
  ring

/-- Intermediate Pöschl–Teller intertwining identity `D₂⁺ (D₂ u) = D₁ (D₁⁺ u) + 3 u`. -/
theorem darbouxD2Adj_darbouxD2_eq {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    darbouxD2Adj (darbouxD2 u) x = darbouxD1 (darbouxD1Adj u) x + 3 * u x := by
  have hu1 := ((hu.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt
  have hu0 := (hu.differentiable (by decide) x).hasDerivAt
  have hd2 : HasDerivAt (darbouxD2 u) (deriv (deriv u) x -
      (2 * ((sech x ^ 2 : ℝ) : ℂ) * u x + 2 * (Real.tanh x : ℂ) * deriv u x)) x := by
    rw [darbouxD2_def]; exact hu1.sub (((hasDerivAt_ofReal_tanh x).const_mul 2).mul hu0)
  have hd1 : HasDerivAt (darbouxD1Adj u) (-deriv (deriv u) x -
      (((sech x ^ 2 : ℝ) : ℂ) * u x + (Real.tanh x : ℂ) * deriv u x)) x := by
    rw [darbouxD1Adj_def]; exact hu1.neg.sub ((hasDerivAt_ofReal_tanh x).mul hu0)
  rw [darbouxD2Adj_apply, hd2.deriv, darbouxD2_apply, darbouxD1_apply, hd1.deriv,
    darbouxD1Adj_apply, ofReal_sech_sq_eq]; ring

/-- Fourth-order intertwining identity `D₁⁺ (D₂⁺ (D₂ (D₁ ψ))) = ψ'''' - 5 ψ'' + 4 ψ`. -/
theorem darbouxD1Adj_darbouxD2Adj_darbouxD2_darbouxD1_eq {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 4 ψ) (x : ℝ) :
    darbouxD1Adj (darbouxD2Adj (darbouxD2 (darbouxD1 ψ))) x =
      deriv (deriv (deriv (deriv ψ))) x - 5 * deriv (deriv ψ) x + 4 * ψ x := by
  have htc : ContDiff ℝ 2 (fun y : ℝ ↦ (Real.tanh y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_tanh
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hd2_s : ContDiff ℝ 2 (deriv (deriv ψ)) := hψ.iterate_deriv' 2 2
  have hd1_s : ContDiff ℝ 2 (darbouxD1 ψ) := by
    rw [darbouxD1_def]; exact ((hψ.iterate_deriv' 3 1).of_le (by norm_num)).sub (htc.mul hψ2)
  have hd_combo : ∀ (c : ℂ) (y : ℝ),
      deriv (fun z : ℝ ↦ -deriv (deriv ψ) z + c * ψ z) y =
        -deriv (deriv (deriv ψ)) y + c * deriv ψ y := fun c y ↦ by
    have hd := (((hd2_s.differentiable (by decide) y).hasDerivAt).neg).add
      (((hψ2.differentiable (by decide) y).hasDerivAt).const_mul c)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp only [Pi.add_apply, Pi.neg_apply])).deriv
  have hlin : darbouxD2Adj (darbouxD2 (darbouxD1 ψ)) =
      darbouxD1 (fun y ↦ -deriv (deriv ψ) y + 4 * ψ y) := by
    ext y; rw [darbouxD2Adj_darbouxD2_eq hd1_s y, funext fun z ↦ darbouxD1Adj_darbouxD1_eq hψ2 z]
    rw [darbouxD1_apply, darbouxD1_apply, darbouxD1_apply, hd_combo 4 y,
      show (fun z ↦ -deriv (deriv ψ) z + ψ z) = fun z ↦ -deriv (deriv ψ) z + 1 * ψ z from
        funext fun z ↦ by ring, hd_combo 1 y]
    ring
  have hd_second : deriv (fun y : ℝ ↦ -deriv (deriv (deriv ψ)) y + 4 * deriv ψ y) x =
      -deriv (deriv (deriv (deriv ψ))) x + 4 * deriv (deriv ψ) x := by
    have hd := ((((hd2_s.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt).neg).add
      ((((hψ2.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt).const_mul 4)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp only [Pi.add_apply, Pi.neg_apply, Function.iterate_one])).deriv
  rw [hlin, darbouxD1Adj_darbouxD1_eq (hd2_s.neg.add (contDiff_const.mul hψ2)) x,
    show deriv (fun y ↦ -deriv (deriv ψ) y + 4 * ψ y) =
      fun y ↦ -deriv (deriv (deriv ψ)) y + 4 * deriv ψ y from funext (hd_combo 4),
    hd_second]
  ring

/-- Normalized translational zero mode `η₀(x) = √3 / 2 * sech(x)^2`. -/
noncomputable def etaZero (x : ℝ) : ℝ := Real.sqrt 3 / 2 * sech x ^ 2
theorem etaZero_def : etaZero = fun x ↦ Real.sqrt 3 / 2 * sech x ^ 2 := by rfl
@[simp] theorem etaZero_apply (x : ℝ) : etaZero x = Real.sqrt 3 / 2 * sech x ^ 2 := by rfl

/-- Zero-mode eigenfrequency `ω₀ = 0`. -/
def omegaZero : ℝ := 0
theorem omegaZero_def : omegaZero = 0 := by rfl
@[simp] theorem omegaZero_eq : omegaZero = 0 := by rfl

/-- Normalized internal shape mode `η_s(x) = √(3 / 2) * sinh(x) * sech(x)^2`. -/
noncomputable def etaShape (x : ℝ) : ℝ := Real.sqrt (3 / 2) * Real.sinh x * sech x ^ 2
theorem etaShape_def : etaShape = fun x ↦ Real.sqrt (3 / 2) * Real.sinh x * sech x ^ 2 := by rfl
@[simp] theorem etaShape_apply (x : ℝ) :
    etaShape x = Real.sqrt (3 / 2) * Real.sinh x * sech x ^ 2 := by rfl

/-- Shape-mode eigenfrequency `ω_s = √3`. -/
noncomputable def omegaShape : ℝ := Real.sqrt 3
theorem omegaShape_def : omegaShape = Real.sqrt 3 := by rfl
@[simp] theorem omegaShape_sq : omegaShape ^ 2 = 3 := by
  rw [omegaShape_def, Real.sq_sqrt (by norm_num)]
theorem omegaShape_pos : 0 < omegaShape := Real.sqrt_pos.mpr (by norm_num)

/-- Continuum scattering (radiation) mode `η_q(x)` of wavenumber `q ∈ ℝ`. -/
noncomputable def etaRad (q x : ℝ) : ℂ :=
  ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) - 3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) /
    (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) *
    Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))
theorem etaRad_def : etaRad = fun q x ↦ ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) -
    3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) / (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) *
    Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by rfl
@[simp] theorem etaRad_apply (q x : ℝ) : etaRad q x = ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) -
    3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) / (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) *
    Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by rfl

/-- Dispersion relation `ω_q = √(q^2 + 4)` of continuum radiation modes. -/
noncomputable def omegaRad (q : ℝ) : ℝ := Real.sqrt (q ^ 2 + 4)
theorem omegaRad_def : omegaRad = fun q ↦ Real.sqrt (q ^ 2 + 4) := by rfl
@[simp] theorem omegaRad_apply (q : ℝ) : omegaRad q = Real.sqrt (q ^ 2 + 4) := by rfl
theorem omegaRad_sq (q : ℝ) : omegaRad q ^ 2 = q ^ 2 + 4 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg q) (by norm_num))

theorem two_le_omegaRad (q : ℝ) : 2 ≤ omegaRad q := by
  rw [omegaRad_apply, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q])

theorem omegaRad_pos (q : ℝ) : 0 < omegaRad q := lt_of_lt_of_le (by norm_num) (two_le_omegaRad q)
theorem omegaRad_neg (q : ℝ) : omegaRad (-q) = omegaRad q := by simp

theorem etaZero_eq_mul_deriv_kink (x : ℝ) : etaZero x = Real.sqrt 3 / 2 * deriv kink x := by
  rw [etaZero_apply, deriv_kink]
theorem etaZero_neg (x : ℝ) : etaZero (-x) = etaZero x := by simp [Real.sech_neg]
theorem etaZero_even : Function.Even etaZero := etaZero_neg

theorem etaShape_eq_tanh_mul_sech (x : ℝ) :
    etaShape x = Real.sqrt (3 / 2) * Real.tanh x * sech x := by
  rw [etaShape_apply, Real.tanh_eq_sinh_div_cosh, Real.sech_def]; ring
theorem etaShape_neg (x : ℝ) : etaShape (-x) = -etaShape x := by
  simp [Real.sinh_neg, Real.sech_neg]
theorem etaShape_odd : Function.Odd etaShape := etaShape_neg

theorem contDiff_etaZero {n : WithTop ℕ∞} : ContDiff ℝ n etaZero := by
  rw [etaZero_def]; exact contDiff_const.mul (Real.contDiff_sech.pow 2)
theorem contDiff_etaShape {n : WithTop ℕ∞} : ContDiff ℝ n etaShape := by
  rw [etaShape_def]; exact (contDiff_const.mul Real.contDiff_sinh).mul (Real.contDiff_sech.pow 2)

/-- Complex conjugation symmetry `η_{-q}(x) = conj(η_q(x))`. -/
theorem etaRad_neg_eq_conj (q x : ℝ) : etaRad (-q) x = starRingEnd ℂ (etaRad q x) := by
  rw [etaRad_apply, etaRad_apply]
  have hexp : starRingEnd ℂ (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
      Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1; simp [mul_assoc]
  rw [map_mul, map_div₀, hexp, Complex.conj_ofReal]; congr 2
  · simp only [map_sub, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  · congr 1; simp

/-- Spatial reflection symmetry `η_q(-x) = conj(η_q(x))`. -/
theorem etaRad_neg_x (q x : ℝ) : etaRad q (-x) = starRingEnd ℂ (etaRad q x) := by
  rw [← etaRad_neg_eq_conj, etaRad_apply, etaRad_apply]
  simp only [Real.tanh_neg, neg_sq, Complex.ofReal_neg]
  congr 1 <;> [(congr 1; ring); (congr 1; ring)]

/-- Exact Crum–Darboux representation of `η_q(x)` from `exp(i * q * x)`. -/
theorem etaRad_eq_darbouxD2_darbouxD1 (q x : ℝ) :
    etaRad q x = darbouxD2 (darbouxD1 (fun y ↦ Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)))) x /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) := by
  let eq : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))
  have heq_s : ContDiff ℝ 2 eq :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  rw [darbouxD2_darbouxD1_eq heq_s x, deriv_deriv_cexp_mul_I, show deriv eq = fun y ↦
      Complex.I * (q : ℂ) * eq y from funext fun y ↦ (hasDerivAt_cexp_mul_I q y).deriv,
        etaRad_apply]
  change (((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ) -
      3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) * eq x = _
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one]; ring

theorem darbouxD2Adj_etaZero (x : ℝ) : darbouxD2Adj (fun y ↦ (etaZero y : ℂ)) x = 0 := by
  have hreal : HasDerivAt etaZero (Real.sqrt 3 / 2 * (2 * sech x * (-Real.tanh x * sech x))) x := by
    rw [show etaZero = fun y ↦ Real.sqrt 3 / 2 * (sech y * sech y) from
      funext fun y ↦ by rw [etaZero_apply]; ring]
    convert (((Real.hasDerivAt_sech x).mul (Real.hasDerivAt_sech x)).const_mul
      (Real.sqrt 3 / 2)) using 1; ring
  rw [darbouxD2Adj_apply, (hreal.ofReal_comp).deriv, etaZero_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_ofNat]; ring

theorem darbouxD2Adj_etaShape (x : ℝ) :
    darbouxD2Adj (fun y ↦ (etaShape y : ℂ)) x = -(Real.sqrt (3 / 2) : ℂ) * (sech x : ℂ) := by
  have hreal : HasDerivAt etaShape
      (Real.sqrt (3 / 2) * (sech x ^ 3 - Real.tanh x ^ 2 * sech x)) x := by
    rw [show etaShape = fun y ↦ Real.sqrt (3 / 2) * (Real.tanh y * sech y) from
      funext fun y ↦ by rw [etaShape_eq_tanh_mul_sech]; ring]
    convert (((Real.hasDerivAt_tanh_sech_sq x).mul (Real.hasDerivAt_sech x)).const_mul
      (Real.sqrt (3 / 2))) using 1; ring
  rw [darbouxD2Adj_apply, (hreal.ofReal_comp).deriv, etaShape_eq_tanh_mul_sech]
  have hsC : (sech x : ℂ) ^ 2 = 1 - (Real.tanh x : ℂ) ^ 2 := by
    exact_mod_cast (Real.one_sub_tanh_sq_eq_sech_sq x).symm
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
  rw [show ((sech x : ℂ) ^ 3) = (sech x : ℂ) * (sech x : ℂ) ^ 2 by ring, hsC]; ring

theorem darbouxD1Adj_sech (x : ℝ) : darbouxD1Adj (fun y ↦ (sech y : ℂ)) x = 0 := by
  rw [darbouxD1Adj_apply, ((Real.hasDerivAt_sech x).ofReal_comp).deriv]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring

theorem darbouxD1Adj_darbouxD2Adj_etaShape (x : ℝ) :
    darbouxD1Adj (darbouxD2Adj (fun y ↦ (etaShape y : ℂ))) x = 0 := by
  rw [funext darbouxD2Adj_etaShape, darbouxD1Adj_apply,
    ((((Real.hasDerivAt_sech x).ofReal_comp).const_mul _).deriv)]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring

/-- Exact zero-mode eigenvalue equation
`schrodingerOp kinkLinearPotential etaZero = ω₀^2 * etaZero`. -/
theorem schrodingerOp_etaZero (x : ℝ) :
    ODE.schrodingerOp kinkLinearPotential etaZero x = omegaZero ^ 2 * etaZero x := by
  have hc : ContDiff ℝ 2 (fun y : ℝ ↦ (etaZero y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_etaZero (n := 2))
  have hC : (ODE.schrodingerOp kinkLinearPotential etaZero x : ℂ) = 0 := by
    rw [← kinkLinearOpC_ofReal (contDiff_etaZero (n := 2)) x,
      ← darbouxD2_darbouxD2Adj_eq_kinkLinearOpC hc, funext darbouxD2Adj_etaZero]; simp
  rw [omegaZero_eq]; simpa using Complex.ofReal_injective (by simpa using hC)

/-- Exact shape-mode eigenvalue equation
`schrodingerOp kinkLinearPotential etaShape = ω_s^2 * etaShape`. -/
theorem schrodingerOp_etaShape (x : ℝ) :
    ODE.schrodingerOp kinkLinearPotential etaShape x = omegaShape ^ 2 * etaShape x := by
  have hc : ContDiff ℝ 2 (fun y : ℝ ↦ (etaShape y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_etaShape (n := 2))
  have hC : (ODE.schrodingerOp kinkLinearPotential etaShape x : ℂ) =
      ((3 * etaShape x : ℝ) : ℂ) := by
    rw [← kinkLinearOpC_ofReal (contDiff_etaShape (n := 2)) x,
      ← darbouxD2_darbouxD2Adj_eq_kinkLinearOpC hc, funext darbouxD2Adj_etaShape, darbouxD2_apply,
      ((((Real.hasDerivAt_sech x).ofReal_comp).const_mul _).deriv), etaShape_eq_tanh_mul_sech]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring
  rw [omegaShape_sq]; exact Complex.ofReal_injective hC

/-- Exact continuum-mode eigenvalue equation `kinkLinearOpC (etaRad q) x = ω_q^2 * etaRad q x`. -/
theorem kinkLinearOpC_etaRad (q x : ℝ) :
    kinkLinearOpC (etaRad q) x = ((omegaRad q ^ 2 : ℝ) : ℂ) * etaRad q x := by
  let eq : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))
  let s : ℂ := (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)
  have heq_s : ContDiff ℝ 4 eq :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have htc3 : ContDiff ℝ 3 (fun y : ℝ ↦ (Real.tanh y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_tanh
  have hd1_smooth : ContDiff ℝ 3 (darbouxD1 eq) := by
    rw [darbouxD1_def]; exact (heq_s.iterate_deriv' 3 1).sub (htc3.mul (heq_s.of_le (by norm_num)))
  have hd1_s2 : ContDiff ℝ 2 (darbouxD1 eq) := hd1_smooth.of_le (by norm_num)
  have hd2d1_smooth : ContDiff ℝ 2 (darbouxD2 (darbouxD1 eq)) := by
    rw [darbouxD2_def]; exact (hd1_smooth.iterate_deriv' 2 1).sub
      (((contDiff_const (c := (2 : ℂ))).mul (htc3.of_le (by norm_num))).mul hd1_s2)
  have hL : kinkLinearOpC (darbouxD2 (darbouxD1 eq)) x =
      (((q ^ 2 + 4 : ℝ) : ℂ)) * darbouxD2 (darbouxD1 eq) x := by
    rw [← darbouxD2_darbouxD2Adj_eq_kinkLinearOpC hd2d1_smooth x,
      funext fun y ↦ darbouxD2Adj_darbouxD2_eq hd1_s2 y,
      funext fun z ↦ darbouxD1Adj_darbouxD1_eq (heq_s.of_le (by norm_num)) z,
      funext fun z ↦ deriv_deriv_cexp_mul_I q z]
    have hcomb : (fun y ↦ darbouxD1 (fun z ↦ -(-(q ^ 2 : ℂ) * eq z) + eq z) y +
        3 * darbouxD1 eq y) = fun y ↦ ((q ^ 2 + 4 : ℝ) : ℂ) * darbouxD1 eq y := by
      ext y; simp only [darbouxD1_apply]
      rw [show (fun z ↦ -(-(q ^ 2 : ℂ) * eq z) + eq z) = fun z ↦ ((q ^ 2 + 1 : ℂ)) * eq z from
        funext fun z ↦ by ring, (((hasDerivAt_cexp_mul_I q y).const_mul (q ^ 2 + 1 : ℂ)).deriv),
        (hasDerivAt_cexp_mul_I q y).deriv]
      simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]; ring
    rw [hcomb, darbouxD2_apply,
      (((hd1_s2.differentiable (by decide) x).hasDerivAt).const_mul _).deriv, darbouxD2_apply]; ring
  have hrad : etaRad q = fun y ↦ s⁻¹ * darbouxD2 (darbouxD1 eq) y :=
    funext fun y ↦ by rw [etaRad_eq_darbouxD2_darbouxD1]; simp [s, eq, div_eq_inv_mul]
  have hd_s2 : deriv (deriv (fun y ↦ s⁻¹ * darbouxD2 (darbouxD1 eq) y)) x =
      s⁻¹ * deriv (deriv (darbouxD2 (darbouxD1 eq))) x := by
    rw [show deriv (fun y ↦ s⁻¹ * darbouxD2 (darbouxD1 eq) y) = fun y ↦
        s⁻¹ * deriv (darbouxD2 (darbouxD1 eq)) y from funext fun y ↦
      (((hd2d1_smooth.differentiable (by decide) y).hasDerivAt).const_mul s⁻¹).deriv]
    exact ((((hd2d1_smooth.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt).const_mul
      s⁻¹).deriv
  rw [kinkLinearOpC_apply] at hL
  have hL2 : -deriv (deriv (darbouxD2 (darbouxD1 eq))) x = ((q ^ 2 + 4 : ℝ) : ℂ) *
      darbouxD2 (darbouxD1 eq) x - (kinkLinearPotential x : ℂ) * darbouxD2 (darbouxD1 eq) x :=
    eq_sub_of_add_eq hL
  rw [hrad, kinkLinearOpC_apply, hd_s2, omegaRad_sq, show -(s⁻¹ * deriv (deriv
    (darbouxD2 (darbouxD1 eq))) x) = s⁻¹ * (-deriv (deriv (darbouxD2 (darbouxD1 eq))) x) by ring,
    hL2]
  push_cast; ring

/-- Asymptotic unit-modulus phase factor of `η_q(x)` as `x → +∞`. -/
noncomputable def etaRadPhaseTop (q : ℝ) : ℂ :=
  ((2 - q ^ 2 : ℝ) - 3 * Complex.I * (q : ℂ)) / (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)

theorem etaRadPhaseTop_def : etaRadPhaseTop = fun q ↦
    ((2 - q ^ 2 : ℝ) - 3 * Complex.I * (q : ℂ)) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) := by rfl

@[simp] theorem etaRadPhaseTop_apply (q : ℝ) : etaRadPhaseTop q =
    ((2 - q ^ 2 : ℝ) - 3 * Complex.I * (q : ℂ)) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) := by rfl

/-- Asymptotic unit-modulus phase factor of `η_q(x)` as `x → -∞`. -/
noncomputable def etaRadPhaseBot (q : ℝ) : ℂ :=
  ((2 - q ^ 2 : ℝ) + 3 * Complex.I * (q : ℂ)) / (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)

theorem etaRadPhaseBot_def : etaRadPhaseBot = fun q ↦
    ((2 - q ^ 2 : ℝ) + 3 * Complex.I * (q : ℂ)) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) := by rfl

@[simp] theorem etaRadPhaseBot_apply (q : ℝ) : etaRadPhaseBot q =
    ((2 - q ^ 2 : ℝ) + 3 * Complex.I * (q : ℂ)) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) := by rfl

theorem etaRadPhaseBot_eq_conj (q : ℝ) : etaRadPhaseBot q = starRingEnd ℂ (etaRadPhaseTop q) := by
  rw [etaRadPhaseBot_apply, etaRadPhaseTop_apply, map_div₀, Complex.conj_ofReal]
  congr 1; simp only [map_sub, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring

theorem norm_etaRadPhaseTop (q : ℝ) : ‖etaRadPhaseTop q‖ = 1 := by
  have hsq : 0 < (q ^ 2 + 1) * (q ^ 2 + 4) := mul_pos
    (add_pos_of_nonneg_of_pos (sq_nonneg q) one_pos)
      (add_pos_of_nonneg_of_pos (sq_nonneg q) (by norm_num))
  rw [etaRadPhaseTop_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_eq_one_iff_eq (Real.sqrt_pos.mpr hsq).ne', show ((2 - q ^ 2 : ℝ) - 3 * Complex.I * (q : ℂ))
      = ⟨2 - q ^ 2, -3 * q⟩ by apply Complex.ext <;> simp [sq], Complex.norm_def, Complex.normSq_mk]
  congr 1; ring

theorem norm_etaRadPhaseBot (q : ℝ) : ‖etaRadPhaseBot q‖ = 1 := by
  rw [etaRadPhaseBot_eq_conj, RCLike.norm_conj, norm_etaRadPhaseTop]

theorem tendsto_etaRad_envelope_atTop (q : ℝ) :
    Tendsto (fun x : ℝ ↦ etaRad q x * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ)))
      atTop (𝓝 (etaRadPhaseTop q)) := by
  rw [show (fun x : ℝ ↦ etaRad q x * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) = fun x : ℝ ↦
      ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) - 3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) from funext fun x ↦ by
      rw [etaRad_apply, mul_assoc, ← Complex.exp_add]; simp, etaRadPhaseTop_apply]
  have ht1 : Tendsto (fun x : ℝ ↦ ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ)) atTop
      (𝓝 ((2 - q ^ 2 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp <| by
    rw [show (2 - q ^ 2 : ℝ) = 3 * 1 ^ 2 - q ^ 2 - 1 by ring]
    exact (((Real.tendsto_tanh_atTop.pow 2).const_mul 3).sub_const (q ^ 2)).sub_const 1
  have ht2 := ((Complex.continuous_ofReal.tendsto 1).comp Real.tendsto_tanh_atTop).const_mul
    (3 * Complex.I * (q : ℂ))
  simp only [Complex.ofReal_one, mul_one] at ht2; exact (ht1.sub ht2).div_const _

theorem tendsto_etaRad_envelope_atBot (q : ℝ) :
    Tendsto (fun x : ℝ ↦ etaRad q x * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ)))
      atBot (𝓝 (etaRadPhaseBot q)) := by
  rw [show (fun x : ℝ ↦ etaRad q x * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) = fun x : ℝ ↦
      starRingEnd ℂ (etaRad q (-x) * Complex.exp (-Complex.I * (q : ℂ) * ((-x : ℝ) : ℂ))) from
      funext fun x ↦ by rw [etaRad_neg_x, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        ← Complex.exp_conj]; congr 2; simp [mul_assoc], etaRadPhaseBot_eq_conj]
  exact (Complex.continuous_conj.tendsto _).comp
    ((tendsto_etaRad_envelope_atTop q).comp tendsto_neg_atBot_atTop)

theorem tendsto_norm_etaRad_atTop (q : ℝ) : Tendsto (fun x ↦ ‖etaRad q x‖) atTop (𝓝 1) := by
  simp_rw [show ∀ x : ℝ, ‖etaRad q x‖ =
      ‖etaRad q x * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))‖ from fun x ↦ by
    rw [norm_mul, show -Complex.I * (q : ℂ) * (x : ℂ) = (-(q * x) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]]
  rw [← norm_etaRadPhaseTop q]; exact (tendsto_etaRad_envelope_atTop q).norm

theorem tendsto_norm_etaRad_atBot (q : ℝ) : Tendsto (fun x ↦ ‖etaRad q x‖) atBot (𝓝 1) := by
  rw [show (fun x : ℝ ↦ ‖etaRad q x‖) = fun x : ℝ ↦ ‖etaRad q (-x)‖ from
    funext fun x ↦ by rw [etaRad_neg_x, RCLike.norm_conj]]
  exact (tendsto_norm_etaRad_atTop q).comp tendsto_neg_atBot_atTop

end Papers.arxiv_2305_00497
