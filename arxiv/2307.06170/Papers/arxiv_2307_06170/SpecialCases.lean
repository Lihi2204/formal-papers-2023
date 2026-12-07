module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Baysal, Alemdar Hasanov, Alexandre
   Kawano, "Exponential stability of damped Euler-Bernoulli beam controlled by boundary springs
   and dampers", arXiv:2307.06170 (v2), https://arxiv.org/abs/2307.06170v2, DOI:
   https://doi.org/10.1016/j.jmaa.2023.128031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06170.Decay

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Special Cases, Discrepancies, and Repaired Stability Estimates for the Damped Beam

This module completes the formalization of `arXiv:2307.06170v2` by establishing:
1. Parameter monotonicity of the decay rate `beamDecayRate` in Remark 2.
2. The Section 4.2 spring-cantilever analysis: a disproof of the exponential decay claim under the
   source sign typo `+k_d u(ℓ, t)` in eq. `(1a1)`, together with the sharp repaired exponential
   decay theorem under the physical sign `-k_d u(ℓ, t)`.
3. The Section 4.3 undamped constant-coefficient mast-control analysis (`Theorem 2`): the repaired
   linear-weight boundary damping condition (`k_a u_{xt}^2 + k_v u_t^2`) in both a.e. and
   continuous-velocity `[0, T]` infimum forms, the existential penalty result under `k_a, k_v > 0`,
   and a smooth real non-degenerate intended-domain witness.
4. Verification of the Section 5.2 numerical test boundary mismatch on `u(x, t) = x^2 exp(-2 t)`.

## Main declarations

* `beamDecayRate_strictMono_lam`, `beamDecayRate_antitone_betaOne`,
  `beamDecayRate_antitone_damping`: explicit parameter dependence and monotonicity of `σ`.
* `constLpTop`, `constWkpTwo`: canonical constant coefficient embeddings into `L^∞(0, ℓ)` and
  `W^{2,2}(0, ℓ)`.
* `IsSignTypoSpringCantileverSolution`, `exists_signTypoSpringCantilever_violating_energyDecay`,
  `beamTotalEnergy_le_exp_decay_spring_cantilever`,
  `exists_penalty_beamTotalEnergy_le_exp_decay_spring_cantilever`: Section 4.2 spring-cantilever
  disproof for `+k_d u(ℓ, t)` and repaired stability estimate for `-k_d u(ℓ, t)`.
* `beamMastInfBound`, `beamVelLinfNorm`, `beamTotalEnergy_le_exp_decay_undamped_mast_ae`,
  `beamTotalEnergy_le_exp_decay_undamped_mast`,
  `exists_penalty_beamTotalEnergy_le_exp_decay_undamped_mast`,
  `exists_undampedMast_regularWeakSolution_pos_energy`: repaired Theorem 2 for the undamped
  constant-coefficient mast-control beam and smooth non-degenerate witness.
* `testProblem_boundary_mismatch`: verification of the boundary-combination mismatch in eq. `(NE1)`.

## Source correspondence

* `Bound-control_paper_F_2_.tex`:
  * `Remark 2` (`ll. 363-365`): `beamDecayRate_strictMono_lam`, `beamDecayRate_antitone_betaOne`,
    `beamDecayRate_antitone_damping`.
  * Section 4.2, eqs. `(1a1)` and `(4)` (`ll. 115-118, 407-418`):
    `IsSignTypoSpringCantileverSolution`,
    `exists_signTypoSpringCantilever_violating_energyDecay`,
    `beamTotalEnergy_le_exp_decay_spring_cantilever`,
    `exists_penalty_beamTotalEnergy_le_exp_decay_spring_cantilever`.
  * Section 4.3, `Theorem 2`, Eq. `(63)` / source label `(20bb)` (`ll. 450-470`):
    `beamMastInfBound`, `beamVelLinfNorm`,
    `beamTotalEnergy_le_exp_decay_undamped_mast_ae`,
    `beamTotalEnergy_le_exp_decay_undamped_mast`,
    `exists_penalty_beamTotalEnergy_le_exp_decay_undamped_mast`,
    `exists_undampedMast_regularWeakSolution_pos_energy`.
  * Section 5.2, Eq. `(72)` / source label `(NE1)` (`ll. 528-568`):
    `testProblem_boundary_mismatch`.

## Formalization Notes

* Section 4.2, eq. `(1a1)` (`p. 8`, ll. `407-418`): the shear boundary condition has `+k_d u(ℓ,t)`
  instead of `-k_d u(ℓ,t)`, under which the claimed exponential decay `(20a)` fails for
  `u(x,t) = exp(t) sinh(π x / 2) sin(π x / 2)`.
* Section 4.3, Theorem 2, eq. `(20bb)` (`p. 10`, l. `467`): the squared damper coefficients
  `k_a^2, k_v^2` must be linear `k_a, k_v` (see `MastCounterexample.lean` for the disproof).
* Section 5.2, eq. `(NE1)` (`p. 12`, ll. `533-537`): for `u(x,t) = x^2 exp(-2 t)` with
  `k_r = 6, k_d = 4, k_a = 3, k_v = 2`, the homogeneous boundary combinations evaluate to `0`
  rather than `-4 exp(-2 t)` and `2 exp(-2 t)`.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2307_06170

private lemma intervalIntegral_congr_ae_Ioo' {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_congr_ae h,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hab]

/-! ### Section 1: Parameter dependence of the decay rate (Remark 2) and constant embeddings -/

section RemarkTwoAndConstants

/-- At fixed `0 ≤ β₁`, `beamDecayRate β₁ lam` is strictly increasing on `0 ≤ lam`. -/
theorem beamDecayRate_strictMono_lam {β₁ lam₁ lam₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hlam₁ : 0 ≤ lam₁)
    (hlt : lam₁ < lam₂) : beamDecayRate β₁ lam₁ < beamDecayRate β₁ lam₂ := by
  rw [beamDecayRate_def, beamDecayRate_def]
  have hd₁ : 0 < 1 + β₁ * lam₁ := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ₁ hlam₁)
  have hd₂ : 0 < 1 + β₁ * lam₂ :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ₁ (hlam₁.trans hlt.le))
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith

/-- At fixed `0 < lam`, `beamDecayRate β₁ lam` is antitone in `β₁ ≥ 0`. -/
theorem beamDecayRate_antitone_betaOne {β₁ β₁' lam : ℝ} (hβ₁ : 0 ≤ β₁) (hle : β₁ ≤ β₁')
    (hlam : 0 < lam) : beamDecayRate β₁' lam ≤ beamDecayRate β₁ lam := by
  rw [beamDecayRate_def, beamDecayRate_def]
  have hd₁ : 0 < 1 + β₁ * lam := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ₁ hlam.le)
  exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two hlam.le) hd₁ (by nlinarith)

/-- At fixed `0 < lam` and `0 < ℓ, ρ₁, r₀`, increasing any upper damping bound (`μ₁`, `k_a`,
`k_v`) weakens the worst-case rate `beamDecayRate (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam`. -/
theorem beamDecayRate_antitone_damping {ℓ ρ₁ r₀ μ₁ μ₁' k_a k_a' k_v k_v' lam : ℝ} (hℓ : 0 < ℓ)
    (hρ₁ : 0 < ρ₁) (hr₀ : 0 < r₀) (hμ₁ : 0 ≤ μ₁) (hμle : μ₁ ≤ μ₁') (hka : 0 ≤ k_a)
    (hkale : k_a ≤ k_a') (hkv : 0 ≤ k_v) (hkvle : k_v ≤ k_v') (hlam : 0 < lam) :
    beamDecayRate (beamBetaOne ℓ ρ₁ r₀ μ₁' k_a' k_v') lam ≤
      beamDecayRate (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam := by
  refine beamDecayRate_antitone_betaOne (beamBetaOne_pos hℓ hρ₁ hr₀ hμ₁ hka hkv).le ?_ hlam
  rw [beamBetaOne_def, beamBetaOne_def]
  have hs : 0 < Real.sqrt (ρ₁ * r₀) := Real.sqrt_pos.2 (mul_pos hρ₁ hr₀)
  refine mul_le_mul_of_nonneg_left ?_ (beamBetaZero_pos hℓ hρ₁ hr₀).le
  gcongr

private lemma memLp_const_top_Ioo (ℓ c : ℝ) : MemLp (fun _ : ℝ ↦ c) ∞ (volume.restrict (Ioo 0 ℓ)) :=
  memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (Eventually.of_forall fun _ ↦ le_rfl)

/-- Canonical embedding of a constant scalar `c : ℝ` into `L^∞(0, ℓ)`. -/
def constLpTop (ℓ c : ℝ) : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)) :=
  (memLp_const_top_Ioo ℓ c).toLp (fun _ ↦ c)

/-- Almost everywhere on `(0, ℓ)`, `constLpTop ℓ c` takes the constant value `c`. -/
theorem coeFn_constLpTop (ℓ c : ℝ) :
    (constLpTop ℓ c : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)] fun _ ↦ c :=
  (memLp_const_top_Ioo ℓ c).coeFn_toLp

private lemma exists_constWkpTwo {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) :
    ∃ w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2,
      ((Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)] fun _ ↦ c) ∧
      (∀ x : Icc 0 ℓ, W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 w) x = c) ∧
      (∀ x : Icc 0 ℓ, Wkp.derivIntervalRepresentativeL hℓ w x = 0) ∧
      W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) = 0 ∧
      beamRightValueL hℓ w = c ∧ beamRightDerivL hℓ w = 0 := by
  obtain ⟨w₄, hw0, -, hw2, -, -, hc0, hc1, -, -⟩ :=
    Wkp.exists_four_of_contDiffOn_Icc (p := 2) hℓ
      (contDiffOn_const : ContDiffOn ℝ 4 (fun _ : ℝ ↦ c) (Icc 0 ℓ))
  set w := Wkp.toW2pL 0 ℓ 2 w₄
  have hd1 : ∀ x : Icc 0 ℓ, Wkp.derivIntervalRepresentativeL hℓ w x = 0 := fun x ↦ by
    rw [hc1 x]
    exact (hasDerivWithinAt_const x.1 (Icc 0 ℓ) c).derivWithin (uniqueDiffOn_Icc hℓ x.1 x.2)
  have hd2 : W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) = 0 := by
    apply Lp.ext
    have hzero2 : iteratedDeriv 2 (fun _ : ℝ ↦ c) = fun _ ↦ 0 := by
      ext x; simp [iteratedDeriv_succ]
    filter_upwards [Wkp.value_secondDerivW2pL w₄ ▸ hzero2 ▸ hw2,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 ℓ))] with x hx hz
    rw [hx, hz, Pi.zero_apply]
  exact ⟨w, by rwa [Wkp.value_toW2pL], hc0, hd1, hd2,
    by rw [beamRightValueL_apply, hc0], by rw [beamRightDerivL_apply, hd1]⟩

/-- Canonical constant function `x ↦ c` in `W^{2,2}(0, ℓ)` (constructed from `C^4([0, ℓ])`). -/
def constWkpTwo {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 :=
  (exists_constWkpTwo hℓ c).choose

/-- Almost everywhere on `(0, ℓ)`, `Wkp.value 2 (constWkpTwo hℓ c)` equals `c`. -/
theorem value_constWkpTwo_ae {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) :
    (Wkp.value 2 (constWkpTwo hℓ c) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)] fun _ ↦ c :=
  (exists_constWkpTwo hℓ c).choose_spec.1

/-- On `[0, ℓ]`, the continuous representative of `constWkpTwo hℓ c` equals `c`. -/
@[grind =]
theorem intervalRepresentativeL_constWkpTwo {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) (x : Icc 0 ℓ) :
    W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 (constWkpTwo hℓ c)) x = c :=
  (exists_constWkpTwo hℓ c).choose_spec.2.1 x

/-- On `[0, ℓ]`, the derivative continuous representative of `constWkpTwo hℓ c` equals `0`. -/
@[grind =]
theorem derivIntervalRepresentativeL_constWkpTwo {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) (x : Icc 0 ℓ) :
    Wkp.derivIntervalRepresentativeL hℓ (constWkpTwo hℓ c) x = 0 :=
  (exists_constWkpTwo hℓ c).choose_spec.2.2.1 x

/-- The weak second derivative of `constWkpTwo hℓ c` vanishes. -/
@[grind =]
theorem secondDeriv_constWkpTwo {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) :
    W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (constWkpTwo hℓ c)) = 0 :=
  (exists_constWkpTwo hℓ c).choose_spec.2.2.2.1

/-- Right-endpoint value of `constWkpTwo hℓ c` equals `c`. -/
@[grind =]
theorem beamRightValueL_constWkpTwo {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) :
    beamRightValueL hℓ (constWkpTwo hℓ c) = c :=
  (exists_constWkpTwo hℓ c).choose_spec.2.2.2.2.1

/-- Right-endpoint derivative of `constWkpTwo hℓ c` equals `0`. -/
@[grind =]
theorem beamRightDerivL_constWkpTwo {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) :
    beamRightDerivL hℓ (constWkpTwo hℓ c) = 0 :=
  (exists_constWkpTwo hℓ c).choose_spec.2.2.2.2.2

/-- Fourth weak derivative of `beamBendingMoment hℓ (constWkpTwo hℓ c) w` equals
`c * fourthDeriv(w)` almost everywhere on `(0, ℓ)`. -/
theorem gradient_derivW1pL_beamBendingMoment_const {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ)
    (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) :
    (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamBendingMoment hℓ (constWkpTwo hℓ c) w)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 ℓ)] fun x ↦
        c * W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (Wkp.secondDerivW2pL 0 ℓ 2 w)) x := by
  rw [beamBendingMoment_apply]
  filter_upwards [Wkp.gradient_derivW1pL_intervalMulTwoBL_ae hℓ (constWkpTwo hℓ c)
    (Wkp.secondDerivW2pL 0 ℓ 2 w),
    secondDeriv_constWkpTwo hℓ c ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 ℓ))] with x hleib h0
  rw [hleib, h0, Pi.zero_apply, derivIntervalRepresentativeL_constWkpTwo,
    intervalRepresentativeL_constWkpTwo]
  ring

/-- Right-endpoint shear trace of `beamBendingMoment hℓ (constWkpTwo hℓ c) w` equals
`c * w'''(ℓ)`. -/
theorem beamRightDerivL_beamBendingMoment_const {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ)
    (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) :
    beamRightDerivL hℓ (beamBendingMoment hℓ (constWkpTwo hℓ c) w) =
      c * beamRightDerivL hℓ (Wkp.secondDerivW2pL 0 ℓ 2 w) := by
  rw [beamRightDerivL_apply, beamBendingMoment_apply,
    Wkp.derivIntervalRepresentativeL_intervalMulTwoBL, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, ContinuousMap.mul_apply, derivIntervalRepresentativeL_constWkpTwo,
    intervalRepresentativeL_constWkpTwo, ← beamRightDerivL_apply]
  ring

/-- Right-endpoint bending moment of `beamBendingMoment hℓ (constWkpTwo hℓ c) w` equals
`c * w''(ℓ)`. -/
theorem beamRightValueL_beamBendingMoment_const {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ)
    (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) :
    beamRightValueL hℓ (beamBendingMoment hℓ (constWkpTwo hℓ c) w) =
      c * beamRightValueL hℓ (Wkp.secondDerivW2pL 0 ℓ 2 w) := by
  rw [beamRightValueL_beamBendingMoment, beamRightValueL_constWkpTwo]

end RemarkTwoAndConstants

/-! ### Section 2: Section 4.2 spring cantilever (`1a1` sign discrepancy & sharp repair) -/

section SpringCantilever

section TypoDef
variable {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) (ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
  (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (k_r k_d : ℝ)
  (u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)))
  (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
  (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
  (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T)))

/-- Solution predicate for system `(1a1)` with the sign-reversed shear boundary condition
`(-(r u_{xx})_x)(ℓ, t) = +k_d u(ℓ, t)` (matching `Bound-control_paper_F_2_.tex`, l. 412). -/
def IsSignTypoSpringCantileverSolution : Prop :=
  HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1 ∧
  HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1 ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), u_t t ∈ Wkp.clampedSubmodule hℓ 2) ∧
  (∀ t : Icc 0 T, beamDispTrace hT u u_t t ∈ Wkp.clampedSubmodule hℓ 2) ∧
  beamDispTrace hT u u_t ⟨0, left_mem_Icc.2 hT.le⟩ = u₀ ∧
  beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩ = u₁ ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ),
    ρ x * u_tt t x + μ x * Wkp.value 2 (u_t t) x +
      W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamBendingMoment hℓ r (u t))) x = 0) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T),
    -beamRightValueL hℓ (beamBendingMoment hℓ r (u t)) =
      k_r * beamRightDerivL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t))) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T),
    -beamRightDerivL hℓ (beamBendingMoment hℓ r (u t)) =
      k_d * beamRightValueL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)))

theorem isSignTypoSpringCantileverSolution_iff :
    IsSignTypoSpringCantileverSolution hℓ hT ρ μ r k_r k_d u₀ u₁ u u_t u_tt ↔
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1 ∧
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), u_t t ∈ Wkp.clampedSubmodule hℓ 2) ∧
      (∀ t : Icc 0 T, beamDispTrace hT u u_t t ∈ Wkp.clampedSubmodule hℓ 2) ∧
      beamDispTrace hT u u_t ⟨0, left_mem_Icc.2 hT.le⟩ = u₀ ∧
      beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩ = u₁ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ),
        ρ x * u_tt t x + μ x * Wkp.value 2 (u_t t) x +
          W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamBendingMoment hℓ r (u t))) x = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        -beamRightValueL hℓ (beamBendingMoment hℓ r (u t)) =
          k_r * beamRightDerivL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        -beamRightDerivL hℓ (beamBendingMoment hℓ r (u t)) =
          k_d * beamRightValueL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t))) :=
  Iff.rfl

end TypoDef

private lemma contDiff_sinh_mul_sin (a : ℝ) :
    ContDiff ℝ 4 (fun x : ℝ ↦ Real.sinh (a * x) * Real.sin (a * x)) :=
  (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_sinh_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sinh (a * y)) (a * Real.cosh (a * x)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  convert hd.sinh using 1; ring

private lemma hasDerivAt_cosh_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cosh (a * y)) (a * Real.sinh (a * x)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  convert hd.cosh using 1; ring

private lemma hasDerivAt_sin_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (a * y)) (a * Real.cos (a * x)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  convert hd.sin using 1; ring

private lemma hasDerivAt_cos_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (a * y)) (-(a * Real.sin (a * x))) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  convert hd.cos using 1; ring

private lemma hasDerivAt_cosh_mul_sin (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cosh (a * y) * Real.sin (a * y))
      (a * Real.sinh (a * x) * Real.sin (a * x) + a * Real.cosh (a * x) * Real.cos (a * x)) x := by
  convert (hasDerivAt_cosh_mul a x).mul (hasDerivAt_sin_mul a x) using 1; ring

private lemma hasDerivAt_sinh_mul_cos (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sinh (a * y) * Real.cos (a * y))
      (a * Real.cosh (a * x) * Real.cos (a * x) - a * Real.sinh (a * x) * Real.sin (a * x)) x := by
  convert (hasDerivAt_sinh_mul a x).mul (hasDerivAt_cos_mul a x) using 1; ring

private lemma deriv_sinh_mul_sin (a : ℝ) :
    deriv (fun x : ℝ ↦ Real.sinh (a * x) * Real.sin (a * x)) =
      fun x ↦ a * (Real.cosh (a * x) * Real.sin (a * x) +
        Real.sinh (a * x) * Real.cos (a * x)) := by
  ext x
  have hd : HasDerivAt (fun y : ℝ ↦ Real.sinh (a * y) * Real.sin (a * y))
      (a * (Real.cosh (a * x) * Real.sin (a * x) + Real.sinh (a * x) * Real.cos (a * x))) x := by
    convert (hasDerivAt_sinh_mul a x).mul (hasDerivAt_sin_mul a x) using 1; ring
  exact hd.deriv

private lemma deriv2_sinh_mul_sin (a : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ Real.sinh (a * x) * Real.sin (a * x)) =
      fun x ↦ 2 * a ^ 2 * Real.cosh (a * x) * Real.cos (a * x) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_sinh_mul_sin]
  have hd : HasDerivAt
      (fun y : ℝ ↦ a * (Real.cosh (a * y) * Real.sin (a * y) +
        Real.sinh (a * y) * Real.cos (a * y)))
      (2 * a ^ 2 * Real.cosh (a * x) * Real.cos (a * x)) x := by
    convert ((hasDerivAt_cosh_mul_sin a x).add (hasDerivAt_sinh_mul_cos a x)).const_mul a using 1
    ring
  exact hd.deriv

private lemma deriv3_sinh_mul_sin (a : ℝ) :
    iteratedDeriv 3 (fun x : ℝ ↦ Real.sinh (a * x) * Real.sin (a * x)) =
      fun x ↦ 2 * a ^ 3 * (Real.sinh (a * x) * Real.cos (a * x) -
        Real.cosh (a * x) * Real.sin (a * x)) := by
  ext x
  rw [iteratedDeriv_succ, deriv2_sinh_mul_sin]
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * a ^ 2 * Real.cosh (a * y) * Real.cos (a * y))
      (2 * a ^ 3 * (Real.sinh (a * x) * Real.cos (a * x) - Real.cosh (a * x) * Real.sin (a * x)))
      x := by
    convert (((hasDerivAt_cosh_mul a x).const_mul (2 * a ^ 2)).mul (hasDerivAt_cos_mul a x))
      using 1
    ring
  exact hd.deriv

private lemma deriv4_sinh_mul_sin (a : ℝ) :
    iteratedDeriv 4 (fun x : ℝ ↦ Real.sinh (a * x) * Real.sin (a * x)) =
      fun x ↦ -4 * a ^ 4 * (Real.sinh (a * x) * Real.sin (a * x)) := by
  ext x
  rw [iteratedDeriv_succ, deriv3_sinh_mul_sin]
  have hd : HasDerivAt
      (fun y : ℝ ↦ 2 * a ^ 3 *
        (Real.sinh (a * y) * Real.cos (a * y) - Real.cosh (a * y) * Real.sin (a * y)))
      (-4 * a ^ 4 * (Real.sinh (a * x) * Real.sin (a * x))) x := by
    convert ((hasDerivAt_sinh_mul_cos a x).sub (hasDerivAt_cosh_mul_sin a x)).const_mul (2 * a ^ 3)
      using 1
    ring
  exact hd.deriv

private lemma derivWithin_exp_real {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin Real.exp (Icc 0 T) t = Real.exp t :=
  (Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma iteratedDerivWithin_two_exp_real {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin 2 Real.exp (Icc 0 T) t = Real.exp t := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr (fun _ hs ↦ derivWithin_exp_real hT hs) (derivWithin_exp_real hT ht)]
  exact derivWithin_exp_real hT ht

private lemma beamStateEnergy_smul_eq {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (k_r k_d c : ℝ) (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamStateEnergy hℓ ρ r k_r k_d (c • w) (c • v) =
      c ^ 2 * beamStateEnergy hℓ ρ r k_r k_d w v := by
  rw [beamStateEnergy_def, beamStateEnergy_def]
  have hgr : W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (c • w)) =
      c • W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) := by
    rw [map_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  rw [hgr]
  simp only [map_smul, smul_eq_mul]
  have hL_smul : (fun x ↦ ρ x * ((c • v) x) ^ 2 + Wkp.value 2 r x *
      ((c • W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w)) x) ^ 2) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun x ↦ c ^ 2 * (ρ x * (v x) ^ 2 + Wkp.value 2 r x *
        (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) := by
    filter_upwards [Lp.coeFn_smul c v,
      Lp.coeFn_smul c (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w))] with x h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [intervalIntegral_congr_ae_Ioo' hℓ.le hL_smul, intervalIntegral.integral_const_mul]
  ring

/-- **Disproof of Section 4.2 (`eq. 1a1` sign typo):** under the printed boundary condition
`(-(r u_{xx})_x)(ℓ, t) = +k_d u(ℓ, t)` in eq. `(1a1)`, there exist parameters satisfying all
conditions `(2)` (`ℓ = 1`, `ρ = 1`, `r = 1`, `μ = π^4 / 4 - 1 > 0`, `k_r = 0`, `k_d > 0`,
`k_a = k_v = 0`) and a smooth regular solution `u(x, t) = exp(t) sinh(π x / 2) sin(π x / 2)`
whose total energy `(4)` satisfies `E(t) = exp(2 t) E(0) > E(0)` for all `t > 0`, falsifying
`(20a)` for every admissible `λ` once `T` is sufficiently large. -/
theorem exists_signTypoSpringCantilever_violating_energyDecay :
    ∃ (ρ μ : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1)))
      (r : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) (μ₀ k_d : ℝ),
      0 < μ₀ ∧ 0 < k_d ∧
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), (1 : ℝ) ≤ ρ x ∧ ρ x ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), (1 : ℝ) ≤ Wkp.value 2 r x ∧ Wkp.value 2 r x ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), μ₀ ≤ μ x ∧ μ x ≤ μ₀) ∧
      ∀ lam, 0 < lam → lam < min (1 / beamBetaZero 1 1 1) (μ₀ / (2 * 1)) →
        ∃ (T : ℝ) (hT : 0 < T)
          (u₀ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
          (u₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
          (u : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4) 2
            (volume.restrict (Ioo 0 T)))
          (u_t : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) 2
            (volume.restrict (Ioo 0 T)))
          (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) 2
            (volume.restrict (Ioo 0 T))),
          IsSignTypoSpringCantileverSolution zero_lt_one hT ρ μ r 0 k_d u₀ u₁ u u_t u_tt ∧
          0 < beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt 0 ∧
          (∀ t ∈ Icc 0 T,
            beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt t =
              Real.exp (2 * t) * beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt 0) ∧
          (∀ t ∈ Ioc 0 T,
            beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt 0 <
              beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt t) ∧
          beamDecayFactor (beamBetaZero 1 1 1) (beamBetaOneCantilever 1 1 1 μ₀) lam *
            Real.exp (-beamDecayRate (beamBetaOneCantilever 1 1 1 μ₀) lam * T) *
            beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt 0 <
              beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt T := by
  let a : ℝ := Real.pi / 2
  let μ₀ : ℝ := Real.pi ^ 4 / 4 - 1
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hμ₀_pos : 0 < μ₀ := by
    dsimp [μ₀]
    have hsq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hpow : (81 : ℝ) < Real.pi ^ 4 := by
      have h1 : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
      rw [h1]; nlinarith
    linarith
  let k_d : ℝ := Real.pi ^ 3 / 4 * (Real.cosh a / Real.sinh a)
  have hsh_pos : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha_pos
  have hkd_pos : 0 < k_d := by
    dsimp [k_d]; exact mul_pos (div_pos (pow_pos Real.pi_pos 3) (by norm_num))
      (div_pos (Real.cosh_pos a) hsh_pos)
  let ρ : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1)) := constLpTop 1 1
  let μ : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1)) := constLpTop 1 μ₀
  let r : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 := constWkpTwo zero_lt_one 1
  have hρ_bds : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), (1 : ℝ) ≤ ρ x ∧ ρ x ≤ 1 :=
    (coeFn_constLpTop 1 1).mono fun _ hx ↦ ⟨hx.ge, hx.le⟩
  have hr_bds : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      (1 : ℝ) ≤ Wkp.value 2 r x ∧ Wkp.value 2 r x ≤ 1 :=
    (value_constWkpTwo_ae zero_lt_one 1).mono fun _ hx ↦ ⟨hx.ge, hx.le⟩
  have hμ_bds : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), μ₀ ≤ μ x ∧ μ x ≤ μ₀ :=
    (coeFn_constLpTop 1 μ₀).mono fun _ hx ↦ ⟨hx.ge, hx.le⟩
  let f : ℝ → ℝ := fun x ↦ Real.sinh (a * x) * Real.sin (a * x)
  have hf_cd : ContDiff ℝ 4 f := contDiff_sinh_mul_sin a
  obtain ⟨w₄, hw0, _, _, _, hw4, hc0, hc1, hc2, hc3⟩ :=
    Wkp.exists_four_of_contDiffOn_Icc (p := 2) zero_lt_one hf_cd.contDiffOn
  let w₂ := Wkp.toW2pL 0 1 2 w₄
  let d₂ := Wkp.secondDerivW2pL 0 1 2 w₄
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc1_eq : ∀ x : Icc (0 : ℝ) 1, Wkp.derivIntervalRepresentativeL zero_lt_one w₂ x =
      deriv f x.1 := fun x ↦ by
    rw [hc1 x, ← iteratedDerivWithin_one,
      iteratedDerivWithin_eq_iteratedDeriv hud (hf_cd.contDiffAt.of_le (by norm_num)) x.2,
      iteratedDeriv_one]
  have hc2_eq : ∀ x : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 d₂) x =
        iteratedDeriv 2 f x.1 := fun x ↦
    (hc2 x).trans (iteratedDerivWithin_eq_iteratedDeriv hud
      (hf_cd.contDiffAt.of_le (by norm_num)) x.2)
  have hc3_eq : ∀ x : Icc (0 : ℝ) 1, Wkp.derivIntervalRepresentativeL zero_lt_one d₂ x =
      iteratedDeriv 3 f x.1 := fun x ↦
    (hc3 x).trans (iteratedDerivWithin_eq_iteratedDeriv hud
      (hf_cd.contDiffAt.of_le (by norm_num)) x.2)
  have hw_clamp : w₂ ∈ Wkp.clampedSubmodule zero_lt_one 2 := by
    rw [Wkp.mem_clampedSubmodule_iff, hc0 ⟨0, left_mem_Icc.2 zero_le_one⟩,
      hc1_eq ⟨0, left_mem_Icc.2 zero_le_one⟩, deriv_sinh_mul_sin]
    simp [f]
  have hw_rv : beamRightValueL zero_lt_one w₂ = Real.sinh a := by
    rw [beamRightValueL_apply, hc0 ⟨1, right_mem_Icc.2 zero_le_one⟩]
    simp [f, a]
  have hbm_rv : beamRightValueL zero_lt_one (beamBendingMoment zero_lt_one r w₄) = 0 := by
    rw [beamRightValueL_beamBendingMoment_const, beamRightValueL_apply, hc2_eq,
      deriv2_sinh_mul_sin]
    simp [a]
  have hbm_rd : beamRightDerivL zero_lt_one (beamBendingMoment zero_lt_one r w₄) =
      -k_d * Real.sinh a := by
    rw [beamRightDerivL_beamBendingMoment_const, beamRightDerivL_apply, hc3_eq,
      deriv3_sinh_mul_sin]
    dsimp [k_d, a]
    have hne : Real.sinh (Real.pi / 2) ≠ 0 := hsh_pos.ne'
    simp only [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_sub, mul_one]
    field_simp [hne]; ring
  have hbm_fourth :
      (W1p.gradient (Wkp.derivW1pL 0 1 2 (beamBendingMoment zero_lt_one r w₄)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ -(Real.pi ^ 4 / 4) * Wkp.value 2 w₂ x := by
    have ha4 : 4 * a ^ 4 = Real.pi ^ 4 / 4 := by dsimp [a]; ring
    filter_upwards [gradient_derivW1pL_beamBendingMoment_const zero_lt_one 1 w₄, hw4, hw0]
      with x h1 hx4 hx0
    rw [h1, hx4, deriv4_sinh_mul_sin, Wkp.value_toW2pL, hx0]
    dsimp [f]
    calc
      1 * (-4 * a ^ 4 * (Real.sinh (a * x) * Real.sin (a * x)))
          = -(4 * a ^ 4) * (Real.sinh (a * x) * Real.sin (a * x)) := by ring
      _ = -(Real.pi ^ 4 / 4) * (Real.sinh (a * x) * Real.sin (a * x)) := by rw [ha4]
  refine ⟨ρ, μ, r, μ₀, k_d, hμ₀_pos, hkd_pos, hρ_bds, hr_bds, hμ_bds, ?_⟩
  intro lam hlam₀ hlam₁
  have hlam_β : lam < 1 / beamBetaZero 1 1 1 := (lt_min_iff.1 hlam₁).1
  set Md := beamDecayFactor (beamBetaZero 1 1 1) (beamBetaOneCantilever 1 1 1 μ₀) lam
  have hMd_pos : 0 < Md :=
    beamDecayFactor_pos (beamBetaZero_pos zero_lt_one zero_lt_one zero_lt_one)
      (beamBetaOneCantilever_pos zero_lt_one zero_lt_one zero_lt_one hμ₀_pos.le).le hlam₀ hlam_β
  let T : ℝ := max 1 (Real.log Md + 1)
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hT_gt : Real.log Md < T := (lt_add_one (Real.log Md)).trans_le (le_max_right 1 _)
  let u₀ := w₂
  let u₁ := Wkp.value 2 w₂
  have hψ : ContDiffOn ℝ 2 Real.exp (Icc 0 T) := Real.contDiff_exp.contDiffOn
  let u := separableBeamU w₄ Real.exp hψ
  let u_t := separableBeamUt hT w₄ Real.exp hψ
  let u_tt := separableBeamUtt hT w₄ Real.exp hψ
  have hsol : IsSignTypoSpringCantileverSolution zero_lt_one hT ρ μ r 0 k_d u₀ u₁ u u_t u_tt := by
    rw [isSignTypoSpringCantileverSolution_iff]
    refine ⟨hasWeakLineDerivOn_separableBeamU hT w₄ Real.exp hψ,
      hasWeakLineDerivOn_separableBeamUt hT w₄ Real.exp hψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [coeFn_separableBeamUt hT w₄ Real.exp hψ] with t ht
      rw [ht]; exact Submodule.smul_mem _ _ hw_clamp
    · intro s; rw [beamDispTrace_separableBeamU]; exact Submodule.smul_mem _ _ hw_clamp
    · rw [beamDispTrace_separableBeamU]; dsimp [u₀, w₂]; rw [Real.exp_zero, one_smul]
    · rw [beamVelTrace_separableBeamUt, derivWithin_exp_real hT (left_mem_Icc.2 hT.le),
        Real.exp_zero, one_smul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, coeFn_separableBeamU w₄ Real.exp hψ,
        coeFn_separableBeamUt hT w₄ Real.exp hψ, coeFn_separableBeamUtt hT w₄ Real.exp hψ]
        with t htI hu hut hutt
      have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self htI
      have hfourth_t :
          (W1p.gradient (Wkp.derivW1pL 0 1 2 (beamBendingMoment zero_lt_one r (u t))) : ℝ → ℝ)
            =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            fun x ↦ -(Real.pi ^ 4 / 4 * Real.exp t) * Wkp.value 2 w₂ x := by
        rw [hu, map_smul, map_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
        filter_upwards [hbm_fourth, Lp.coeFn_smul (Real.exp t)
          (W1p.gradient (Wkp.derivW1pL 0 1 2 (beamBendingMoment zero_lt_one r w₄)))]
          with x h4 hsm
        rw [hsm, Pi.smul_apply, smul_eq_mul, h4]; ring
      rw [hutt, hut, Wkp.value_smul, derivWithin_exp_real hT ht_Icc,
        iteratedDerivWithin_two_exp_real hT ht_Icc]
      filter_upwards [coeFn_constLpTop 1 1, coeFn_constLpTop 1 μ₀,
        Lp.coeFn_smul (Real.exp t) (Wkp.value 2 w₂), hfourth_t] with x hρx hμx hsm h4
      have hρx' : ρ x = 1 := hρx
      have hμx' : μ x = μ₀ := hμx
      rw [hρx', hμx', hsm, Pi.smul_apply, smul_eq_mul, h4]
      dsimp [u₀, w₂, μ₀]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, coeFn_separableBeamU w₄ Real.exp hψ]
        with t _ hu
      rw [hu, map_smul, map_smul, smul_eq_mul, hbm_rv]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, coeFn_separableBeamU w₄ Real.exp hψ]
        with t htI hu
      have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self htI
      rw [hu, projIcc_of_mem hT.le ht_Icc, beamDispTrace_separableBeamU]
      change -(beamRightDerivL zero_lt_one (beamBendingMoment zero_lt_one r (Real.exp t • w₄))) =
        k_d * beamRightValueL zero_lt_one (Real.exp t • w₂)
      simp only [map_smul, smul_eq_mul, hbm_rd, hw_rv]; ring
  have hE0_pos : 0 < beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt 0 := by
    rw [beamTotalEnergy_zero, beamDispTrace_separableBeamU, beamVelTrace_separableBeamUt,
      derivWithin_exp_real hT (left_mem_Icc.2 hT.le), Real.exp_zero, one_smul, one_smul,
      beamStateEnergy_def]
    have hbulk : 0 ≤ ∫ x in (0 : ℝ)..1, (ρ x * (Wkp.value 2 w₂ x) ^ 2 +
        Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂) x) ^ 2) := by
      rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hρ_bds, hr_bds] with x hρx hrx
      exact add_nonneg (mul_nonneg (zero_le_one.trans hρx.1) (sq_nonneg _))
        (mul_nonneg (zero_le_one.trans hrx.1) (sq_nonneg _))
    have htip : 0 < 1 / 2 * k_d * (beamRightValueL zero_lt_one w₂) ^ 2 := by
      rw [hw_rv]; positivity
    linarith
  have hEt_eq : ∀ t ∈ Icc 0 T, beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt t =
      Real.exp (2 * t) * beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt 0 := by
    intro t ht
    rw [beamTotalEnergy_def, beamTotalEnergy_zero, projIcc_of_mem hT.le ht,
      beamDispTrace_separableBeamU, beamVelTrace_separableBeamUt,
      beamDispTrace_separableBeamU, beamVelTrace_separableBeamUt,
      derivWithin_exp_real hT ht, derivWithin_exp_real hT (left_mem_Icc.2 hT.le),
      Real.exp_zero, one_smul, one_smul, beamStateEnergy_smul_eq,
      ← Real.exp_nat_mul]
    ring_nf
  have hEt_gt : ∀ t ∈ Ioc 0 T, beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt 0 <
      beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt t := fun t ht ↦ by
    rw [hEt_eq t (Ioc_subset_Icc_self ht)]
    have hexp1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith [ht.1])
    exact lt_mul_of_one_lt_left hE0_pos hexp1
  have hfail : Md * Real.exp (-beamDecayRate (beamBetaOneCantilever 1 1 1 μ₀) lam * T) *
      beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt 0 <
      beamTotalEnergy zero_lt_one hT ρ r 0 k_d u u_t u_tt T := by
    rw [hEt_eq T (right_mem_Icc.2 hT.le)]
    refine mul_lt_mul_of_pos_right ?_ hE0_pos
    have hsig_pos : 0 < beamDecayRate (beamBetaOneCantilever 1 1 1 μ₀) lam :=
      beamDecayRate_pos
        (beamBetaOneCantilever_pos zero_lt_one zero_lt_one zero_lt_one hμ₀_pos.le).le hlam₀
    have hexp_sig : Real.exp (-beamDecayRate (beamBetaOneCantilever 1 1 1 μ₀) lam * T) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hMd_lt : Md < Real.exp T := (Real.log_lt_iff_lt_exp hMd_pos).mp hT_gt
    have hT_le_2T : Real.exp T ≤ Real.exp (2 * T) := Real.exp_le_exp.mpr (by linarith)
    calc Md * Real.exp (-beamDecayRate (beamBetaOneCantilever 1 1 1 μ₀) lam * T)
        < Md * 1 := mul_lt_mul_of_pos_left hexp_sig hMd_pos
      _ = Md := mul_one Md
      _ < Real.exp T := hMd_lt
      _ ≤ Real.exp (2 * T) := hT_le_2T
  exact ⟨T, hT, u₀, u₁, u, u_t, u_tt, hsol, hE0_pos, hEt_eq, hEt_gt, hfail⟩

/-- **Repaired Section 4.2 theorem (`eq. 20a` with physical shear sign `-k_d u(ℓ, t)`):**
for any regular weak solution of `(1)` with vanishing boundary dampers (`k_a = k_v = 0`) and
arbitrary nonnegative spring constants (`k_r, k_d ≥ 0`), the sharpened exponential energy decay
estimate `(20a)` holds with total mechanical energy `(4)` and comparison constant
`beamBetaOneCantilever ℓ ρ₁ r₀ μ₁`. -/
theorem beamTotalEnergy_le_exp_decay_spring_cantilever {ℓ T ρ₀ ρ₁ r₀ μ₀ μ₁ k_r k_d lam : ℝ}
    {hℓ : 0 < ℓ} {hT : 0 < T} {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))}
    {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d 0 0 u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hlam₀ : 0 < lam)
    (hlam₁ : lam < min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
      beamDecayFactor (beamBetaZero ℓ ρ₁ r₀) (beamBetaOneCantilever ℓ ρ₁ r₀ μ₁) lam *
        Real.exp (-beamDecayRate (beamBetaOneCantilever ℓ ρ₁ r₀ μ₁) lam * t) *
        beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt 0 := by
  obtain ⟨hlam_β, hlam_μ⟩ := lt_min_iff.1 hlam₁
  have hρ₁ : 0 < ρ₁ := pos_of_ae_restrict_Ioo hℓ hρ₀ hρ
  have hμ₀_pos : 0 < μ₀ :=
    (div_pos_iff_of_pos_right (mul_pos zero_lt_two hρ₁)).mp (hlam₀.trans hlam_μ)
  have hμ₁ : 0 ≤ μ₁ := nonneg_of_ae_restrict_Ioo hℓ hμ₀_pos.le hμ
  have hμ' : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x ∧ μ x ≤ μ₁ :=
    hμ.mono fun _ hx ↦ ⟨hμ₀_pos.le.trans hx.1, hx.2⟩
  have hgap : 2 * lam * ρ₁ ≤ μ₀ := by
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hρ₁)).mp hlam_μ.le]
  refine beamTotalEnergy_le_exp_of_lyapunov_dissipation
    (beamBetaZero_pos hℓ hρ₁ hr₀) (beamBetaZero_le_beamBetaOneCantilever hℓ hρ₁ hr₀ hμ₁)
    hlam₀ hlam_β
    (continuousOn_beamLyapunovFunctional hℓ hT ρ μ r k_r k_d 0 0 lam u u_t u_tt)
    (hasWeakLineDerivOn_beamLyapunovFunctional lam hsol)
    (fun s hs ↦ by
      obtain ⟨hl, hu⟩ := beamLyapunovFunctional_bounds_cantilever hsol hρ₀ hρ hr₀ hr hμ' hkr hkd
        hlam₀.le hs
      rw [mul_comm lam] at hl hu; exact ⟨hl, hu⟩)
    (Eventually.of_forall fun s ↦ ?_) ht
  have hint_nonneg :
      0 ≤ ∫ x in (0 : ℝ)..ℓ, (μ x - 2 * lam * ρ x) * (Wkp.value 2 (u_t s) x) ^ 2 := by
    rw [integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hρ, hμ] with x ⟨_, hρ_up⟩ ⟨hμ_low, _⟩
    have hmul : 2 * lam * ρ x ≤ 2 * lam * ρ₁ :=
      mul_le_mul_of_nonneg_left hρ_up (mul_nonneg zero_le_two hlam₀.le)
    exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Existential penalty form of `beamTotalEnergy_le_exp_decay_spring_cantilever` under `0 < μ₀`. -/
theorem exists_penalty_beamTotalEnergy_le_exp_decay_spring_cantilever
    {ℓ T ρ₀ ρ₁ r₀ μ₀ μ₁ k_r k_d : ℝ} {hℓ : 0 < ℓ} {hT : 0 < T}
    {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d 0 0 u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ₀ : 0 < μ₀) (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) :
    ∃ lam, 0 < lam ∧ lam < min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)) ∧
      ∀ t ∈ Icc 0 T,
        beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
          beamDecayFactor (beamBetaZero ℓ ρ₁ r₀) (beamBetaOneCantilever ℓ ρ₁ r₀ μ₁) lam *
            Real.exp (-beamDecayRate (beamBetaOneCantilever ℓ ρ₁ r₀ μ₁) lam * t) *
            beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt 0 := by
  have hM : 0 < min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)) :=
    beamPenaltyUpper_pos hℓ hρ₀ hρ hr₀ hμ₀
  exact ⟨min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)) / 2, half_pos hM, half_lt_self hM,
    fun _ ht ↦ beamTotalEnergy_le_exp_decay_spring_cantilever hsol hρ₀ hρ hr₀ hr hμ hkr hkd
      (half_pos hM) (half_lt_self hM) ht⟩

end SpringCantilever

/-! ### Section 3: Section 4.3 undamped mast control (`Theorem 2` repaired & witness) -/

section UndampedMast

section MastDefs
variable {ℓ T : ℝ}

/-- Infimum of the linear boundary damping quadratic form
`k_a * (v₂(s)'(ℓ))^2 + k_v * (v₂(s)(ℓ))^2` over `s ∈ [0, T]`. -/
def beamMastInfBound (hℓ : 0 < ℓ)
    (v₂ : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)) (k_a k_v : ℝ) : ℝ :=
  sInf ((fun s : Icc 0 T ↦
    k_a * (beamRightDerivL hℓ (v₂ s)) ^ 2 + k_v * (beamRightValueL hℓ (v₂ s)) ^ 2) '' univ)

theorem beamMastInfBound_def (hℓ : 0 < ℓ)
    (v₂ : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)) (k_a k_v : ℝ) :
    beamMastInfBound hℓ v₂ k_a k_v = sInf ((fun s : Icc 0 T ↦
      k_a * (beamRightDerivL hℓ (v₂ s)) ^ 2 + k_v * (beamRightValueL hℓ (v₂ s)) ^ 2) '' univ) :=
  (rfl)

/-- Canonical `L^∞(0, T; L^2(0, ℓ))` norm of the beam velocity `u_t`. -/
def beamVelLinfNorm (hT : 0 < T)
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hut : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1) :
    ℝ :=
  ‖(memLp_top_of_hasWeakLineDerivOn hT hut).toLp ((Wkp.valueL 2).compLp u_t)‖

theorem beamVelLinfNorm_def (hT : 0 < T)
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hut : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1) :
    beamVelLinfNorm hT hut =
      ‖(memLp_top_of_hasWeakLineDerivOn hT hut).toLp ((Wkp.valueL 2).compLp u_t)‖ :=
  (rfl)

end MastDefs

private lemma integral_sq_value_le_sq_beamVelLinfNorm {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hut : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∫ x in (0 : ℝ)..ℓ, (Wkp.value 2 (u_t t) x) ^ 2 ≤ (beamVelLinfNorm hT hut) ^ 2 := by
  rw [beamVelLinfNorm_def, norm_toLp_memLp_top_of_hasWeakLineDerivOn hT hut]
  filter_upwards [bochnerIntervalTrace_ae_eq hT hut, (Wkp.valueL 2).coeFn_compLp' u_t,
    ae_restrict_mem measurableSet_Ioo] with t htr hval htI
  have hL2 : Wkp.value 2 (u_t t) =
      bochnerIntervalTrace hT ((Wkp.valueL 2).compLp u_t) u_tt (projIcc 0 T hT.le t) := by
    rw [← htr, hval, Wkp.valueL_apply]
  have hint : ∫ x in (0 : ℝ)..ℓ, (Wkp.value 2 (u_t t) x) ^ 2 = ‖Wkp.value 2 (u_t t)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.value 2 (u_t t)), integral_of_le hℓ.le,
      integral_Ioc_eq_integral_Ioo]
    congr 1; ext x; rw [Real.norm_eq_abs, sq_abs]
  rw [hint, hL2]
  have hnb := (bochnerIntervalTrace hT ((Wkp.valueL 2).compLp u_t) u_tt).norm_coe_le_norm
    (projIcc 0 T hT.le t)
  have h01 : 0 ≤ ‖bochnerIntervalTrace hT ((Wkp.valueL 2).compLp u_t) u_tt
      (projIcc 0 T hT.le t)‖ := norm_nonneg _
  have h02 : 0 ≤ ‖bochnerIntervalTrace hT ((Wkp.valueL 2).compLp u_t) u_tt‖ := norm_nonneg _
  exact sq_le_sq' (by linarith) hnb

/-- **Repaired Theorem 2 (general a.e. lower bound):** for a regular weak solution of `(1bb)` with
constant mass `m > 0`, constant flexural rigidity `EI > 0`, zero internal damping `μ = 0`, zero
springs `k_r = k_d = 0`, and nonnegative dampers `k_a, k_v ≥ 0`, if `c₀` satisfies
`c₀ ≤ k_a (u_t'(ℓ, t))^2 + k_v (u_t(ℓ, t))^2` a.e. on `(0, T)` and
`0 < lam < min (1 / β₀) (c₀ / (2 m ‖u_t‖_{L^∞(0,T;L^2)}^2))`, then
`E(t) ≤ M_d exp(-σ t) E(0)` for all `t ∈ [0, T]`. -/
theorem beamTotalEnergy_le_exp_decay_undamped_mast_ae
    {ℓ T m EI k_a k_v c₀ lam : ℝ} {hℓ : 0 < ℓ} {hT : 0 < T} (hm : 0 < m) (hEI : 0 < EI)
    {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hsol : IsRegularWeakSolution hℓ hT (constLpTop ℓ m) (constLpTop ℓ 0)
      (constWkpTwo hℓ EI) 0 0 k_a k_v u₀ u₁ u u_t u_tt)
    (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v)
    (hc₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      c₀ ≤ k_a * (beamRightDerivL hℓ (u_t t)) ^ 2 + k_v * (beamRightValueL hℓ (u_t t)) ^ 2)
    (hlam₀ : 0 < lam)
    (hlam₁ : lam < min (1 / beamBetaZero ℓ m EI)
      (c₀ / (2 * m * (beamVelLinfNorm hT ((isRegularWeakSolution_iff hℓ hT (constLpTop ℓ m)
        (constLpTop ℓ 0) (constWkpTwo hℓ EI) 0 0 k_a k_v u₀ u₁ u u_t u_tt).mp
        hsol).2.1) ^ 2)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT (constLpTop ℓ m) (constWkpTwo hℓ EI) 0 0 u u_t u_tt t ≤
      beamDecayFactor (beamBetaZero ℓ m EI) (beamBetaOne ℓ m EI 0 k_a k_v) lam *
        Real.exp (-beamDecayRate (beamBetaOne ℓ m EI 0 k_a k_v) lam * t) *
        beamTotalEnergy hℓ hT (constLpTop ℓ m) (constWkpTwo hℓ EI) 0 0 u u_t u_tt 0 := by
  have hut := ((isRegularWeakSolution_iff hℓ hT (constLpTop ℓ m) (constLpTop ℓ 0)
    (constWkpTwo hℓ EI) 0 0 k_a k_v u₀ u₁ u u_t u_tt).mp hsol).2.1
  obtain ⟨hlam_β, hlam_v⟩ := lt_min_iff.1 hlam₁
  set V := beamVelLinfNorm hT hut
  have hden_pos : 0 < 2 * m * V ^ 2 := by
    by_contra hle
    have hz : 2 * m * V ^ 2 = 0 :=
      le_antisymm (not_lt.1 hle) (mul_nonneg (mul_nonneg zero_le_two hm.le) (sq_nonneg V))
    rw [hz, div_zero] at hlam_v
    linarith
  have hlam_c₀ : 2 * lam * m * V ^ 2 ≤ c₀ := by
    have hlt := (lt_div_iff₀ hden_pos).mp hlam_v
    linarith
  have hρ_bds : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), m ≤ constLpTop ℓ m x ∧ constLpTop ℓ m x ≤ m :=
    (coeFn_constLpTop ℓ m).mono fun _ hx ↦ ⟨hx.ge, hx.le⟩
  have hr_bds : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), EI ≤ Wkp.value 2 (constWkpTwo hℓ EI) x :=
    (value_constWkpTwo_ae hℓ EI).mono fun _ hx ↦ hx.ge
  have hμ_bds : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ),
      (0 : ℝ) ≤ constLpTop ℓ 0 x ∧ constLpTop ℓ 0 x ≤ 0 :=
    (coeFn_constLpTop ℓ 0).mono fun _ hx ↦ ⟨hx.ge, hx.le⟩
  refine beamTotalEnergy_le_exp_of_lyapunov_dissipation
    (beamBetaZero_pos hℓ hm hEI) (beamBetaZero_le_beamBetaOne hℓ hm hEI le_rfl hka hkv)
    hlam₀ hlam_β
    (continuousOn_beamLyapunovFunctional hℓ hT (constLpTop ℓ m) (constLpTop ℓ 0)
      (constWkpTwo hℓ EI) 0 0 k_a k_v lam u u_t u_tt)
    (hasWeakLineDerivOn_beamLyapunovFunctional lam hsol)
    (fun s hs ↦ by
      obtain ⟨hl, hu⟩ := beamLyapunovFunctional_bounds hsol hm hρ_bds hEI hr_bds hμ_bds le_rfl
        le_rfl hka hkv hlam₀.le hs
      rw [mul_comm lam] at hl hu; exact ⟨hl, hu⟩) ?_ ht
  filter_upwards [integral_sq_value_le_sq_beamVelLinfNorm hℓ hT hut, hc₀] with s hVs hc₀s
  have hμ_zero : ∫ x in (0 : ℝ)..ℓ, (constLpTop ℓ 0 x - 2 * lam * constLpTop ℓ m x) *
      (Wkp.value 2 (u_t s) x) ^ 2 =
      -2 * lam * m * ∫ x in (0 : ℝ)..ℓ, (Wkp.value 2 (u_t s) x) ^ 2 := by
    have hae : (fun x ↦ (constLpTop ℓ 0 x - 2 * lam * constLpTop ℓ m x) *
        (Wkp.value 2 (u_t s) x) ^ 2) =ᵐ[volume.restrict (Ioo 0 ℓ)]
        fun x ↦ (-2 * lam * m) * (Wkp.value 2 (u_t s) x) ^ 2 := by
      filter_upwards [coeFn_constLpTop ℓ 0, coeFn_constLpTop ℓ m] with x h0 hm_x
      rw [h0, hm_x]; ring
    rw [intervalIntegral_congr_ae_Ioo' hℓ.le hae, intervalIntegral.integral_const_mul]
  rw [hμ_zero]
  have hsq : 2 * lam * m * ∫ x in (0 : ℝ)..ℓ, (Wkp.value 2 (u_t s) x) ^ 2 ≤ 2 * lam * m * V ^ 2 :=
    mul_le_mul_of_nonneg_left hVs (mul_nonneg (mul_nonneg zero_le_two hlam₀.le) hm.le)
  linarith

/-- **Repaired Theorem 2 (continuous velocity `[0, T]` infimum form):** matching `(22b)` and the
repaired `(20bb)` bound with linear weights `k_a, k_v` on `v₂ : C([0, T], W^{2,2}(0, ℓ))`. -/
theorem beamTotalEnergy_le_exp_decay_undamped_mast
    {ℓ T m EI k_a k_v lam : ℝ} {hℓ : 0 < ℓ} {hT : 0 < T} (hm : 0 < m) (hEI : 0 < EI)
    {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hsol : IsRegularWeakSolution hℓ hT (constLpTop ℓ m) (constLpTop ℓ 0)
      (constWkpTwo hℓ EI) 0 0 k_a k_v u₀ u₁ u u_t u_tt)
    (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v)
    {v₂ : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)}
    (hv₂ : (u_t : ℝ → Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo 0 T)]
      fun s ↦ v₂ (projIcc 0 T hT.le s))
    (hlam₀ : 0 < lam)
    (hlam₁ : lam < min (1 / beamBetaZero ℓ m EI)
      (beamMastInfBound hℓ v₂ k_a k_v /
        (2 * m * (beamVelLinfNorm hT ((isRegularWeakSolution_iff hℓ hT (constLpTop ℓ m)
          (constLpTop ℓ 0) (constWkpTwo hℓ EI) 0 0 k_a k_v u₀ u₁ u u_t u_tt).mp
          hsol).2.1) ^ 2)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT (constLpTop ℓ m) (constWkpTwo hℓ EI) 0 0 u u_t u_tt t ≤
      beamDecayFactor (beamBetaZero ℓ m EI) (beamBetaOne ℓ m EI 0 k_a k_v) lam *
        Real.exp (-beamDecayRate (beamBetaOne ℓ m EI 0 k_a k_v) lam * t) *
        beamTotalEnergy hℓ hT (constLpTop ℓ m) (constWkpTwo hℓ EI) 0 0 u u_t u_tt 0 := by
  have hbdd : BddBelow ((fun s : Icc 0 T ↦
      k_a * (beamRightDerivL hℓ (v₂ s)) ^ 2 + k_v * (beamRightValueL hℓ (v₂ s)) ^ 2) '' univ) :=
    ⟨0, fun _ ⟨s, _, hs⟩ ↦ hs ▸ add_nonneg (mul_nonneg hka (sq_nonneg _))
      (mul_nonneg hkv (sq_nonneg _))⟩
  have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      beamMastInfBound hℓ v₂ k_a k_v ≤
        k_a * (beamRightDerivL hℓ (u_t s)) ^ 2 + k_v * (beamRightValueL hℓ (u_t s)) ^ 2 := by
    filter_upwards [hv₂, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    rw [hs, projIcc_of_mem hT.le (Ioo_subset_Icc_self hsI), beamMastInfBound_def]
    exact csInf_le hbdd ⟨⟨s, Ioo_subset_Icc_self hsI⟩, mem_univ _, rfl⟩
  exact beamTotalEnergy_le_exp_decay_undamped_mast_ae hm hEI hsol hka hkv hae hlam₀ hlam₁ ht

private lemma beamMastInfBound_pos_of_cont {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
    {k_a k_v : ℝ} (hka : 0 < k_a) (hkv : 0 < k_v)
    {v₂ : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)}
    (had : ∀ s : Icc 0 T,
      0 < (beamRightDerivL hℓ (v₂ s)) ^ 2 + (beamRightValueL hℓ (v₂ s)) ^ 2) :
    0 < beamMastInfBound hℓ v₂ k_a k_v := by
  let g : Icc 0 T → ℝ := fun s ↦
    k_a * (beamRightDerivL hℓ (v₂ s)) ^ 2 + k_v * (beamRightValueL hℓ (v₂ s)) ^ 2
  have hg_cont : Continuous g :=
    (continuous_const.mul (((beamRightDerivL hℓ).continuous.comp v₂.continuous).pow 2)).add
      (continuous_const.mul (((beamRightValueL hℓ).continuous.comp v₂.continuous).pow 2))
  have hne : (univ : Set (Icc 0 T)).Nonempty := ⟨⟨0, left_mem_Icc.2 hT.le⟩, mem_univ _⟩
  obtain ⟨s₀, -, hs₀⟩ := (isCompact_univ : IsCompact (univ : Set (Icc 0 T))).exists_isMinOn hne
    hg_cont.continuousOn
  have hle : g s₀ ≤ beamMastInfBound hℓ v₂ k_a k_v := by
    rw [beamMastInfBound_def]
    exact le_csInf (hne.image g) fun _ ⟨s, _, hs⟩ ↦ hs ▸ hs₀ (mem_univ s)
  have hg0 : 0 < g s₀ := by
    have had0 := had s₀
    rcases lt_or_ge 0 ((beamRightDerivL hℓ (v₂ s₀)) ^ 2) with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mul_pos hka h1) (mul_nonneg hkv.le (sq_nonneg _))
    · have h2 : 0 < (beamRightValueL hℓ (v₂ s₀)) ^ 2 := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hka.le (sq_nonneg _)) (mul_pos hkv h2)
  exact hg0.trans_le hle

private lemma beamVelLinfNorm_pos_of_boundary_pos {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hut : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1)
    {v₂ : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)}
    (hv₂ : (u_t : ℝ → Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo 0 T)]
      fun s ↦ v₂ (projIcc 0 T hT.le s))
    (had : ∀ s : Icc 0 T,
      0 < (beamRightDerivL hℓ (v₂ s)) ^ 2 + (beamRightValueL hℓ (v₂ s)) ^ 2) :
    0 < beamVelLinfNorm hT hut := by
  by_contra hle
  have hz : beamVelLinfNorm hT hut = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
  have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ∫ x in (0 : ℝ)..ℓ, (Wkp.value 2 (u_t s) x) ^ 2 ≤ 0 :=
    (integral_sq_value_le_sq_beamVelLinfNorm hℓ hT hut).mono fun s hs ↦ by
      rw [hz, zero_pow two_ne_zero] at hs; exact hs
  have hne : (ae (volume.restrict (Ioo 0 T))).NeBot :=
    ae_neBot.2 <| mt Measure.restrict_eq_zero.mp <|
      isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.2 hT)
  obtain ⟨s, hsI, hs_eq, hs_le⟩ := hne.nonempty_of_mem
    ((ae_restrict_mem measurableSet_Ioo).and (hv₂.and hae))
  set w := v₂ (projIcc 0 T hT.le s)
  have hs_le' : ∫ x in (0 : ℝ)..ℓ, (Wkp.value 2 w x) ^ 2 ≤ 0 := by
    have hs_eq' : u_t s = w := hs_eq
    simpa only [hs_eq'] using hs_le
  have hw_int : ∫ x in (0 : ℝ)..ℓ, (Wkp.value 2 w x) ^ 2 = 0 := by
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..ℓ, (Wkp.value 2 w x) ^ 2 := by
      rw [integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
      exact integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact le_antisymm hs_le' hnonneg
  have hval_zero : (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)] 0 := by
    rw [integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo] at hw_int
    have hint : Integrable (fun x ↦ (Wkp.value 2 w x) ^ 2) (volume.restrict (Ioo 0 ℓ)) :=
      (Lp.memLp (Wkp.value 2 w)).integrable_sq
    have hsq0 : (fun x ↦ (Wkp.value 2 w x) ^ 2) =ᵐ[volume.restrict (Ioo 0 ℓ)] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint).mp hw_int
    exact hsq0.mono fun _ hx ↦ sq_eq_zero_iff.mp hx
  have hrep_zero : W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 w) = 0 := by
    refine (W1p.intervalRepresentativeL_eq_iff hℓ (Wkp.lowerOrder 1 w) 0).2 ?_
    rw [Wkp.value_lowerOrder_one]; exact hval_zero
  have hd_zero : Wkp.derivIntervalRepresentativeL hℓ w = 0 := by
    have hcont : ContinuousOn (fun x ↦ Wkp.derivIntervalRepresentativeL hℓ w (projIcc 0 ℓ hℓ.le x))
        (Icc 0 ℓ) :=
      ((Wkp.derivIntervalRepresentativeL hℓ w).continuous.comp continuous_projIcc).continuousOn
    have hzero_on : EqOn (fun x ↦ Wkp.derivIntervalRepresentativeL hℓ w (projIcc 0 ℓ hℓ.le x)) 0
        (Ioo 0 ℓ) := fun x hx ↦ by
      have hid := (Wkp.hasDerivAt_intervalRepresentativeL hℓ w hx).deriv
      have h0 : deriv (fun y ↦ W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 w)
          (projIcc 0 ℓ hℓ.le y)) x = 0 := by
        have hconst : (fun y ↦ W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 w)
            (projIcc 0 ℓ hℓ.le y)) = fun _ ↦ (0 : ℝ) := by
          ext y; rw [hrep_zero, ContinuousMap.zero_apply]
        rw [hconst, deriv_const]
      rw [h0] at hid
      simpa only [projIcc_of_mem hℓ.le (Ioo_subset_Icc_self hx), Pi.zero_apply] using hid.symm
    have hcl := hzero_on.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo hℓ.ne).ge
    ext x
    rw [ContinuousMap.zero_apply]
    simpa only [projIcc_of_mem hℓ.le x.2, Pi.zero_apply, Subtype.coe_eta] using hcl x.2
  have hrv : beamRightValueL hℓ w = 0 := by rw [beamRightValueL_apply, hrep_zero]; rfl
  have hrd : beamRightDerivL hℓ w = 0 := by rw [beamRightDerivL_apply, hd_zero]; rfl
  have hpos := had (projIcc 0 T hT.le s)
  rw [hrd, hrv] at hpos; linarith

/-- **Existential penalty form of Repaired Theorem 2:** when `k_a, k_v > 0` and `(ad-1b)` holds
along a continuous velocity curve `v₂ : C([0, T], W^{2,2}(0, ℓ))` matching `u_t` a.e. on `(0, T)`,
there exists `lam` strictly in the repaired `(20bb)` range establishing `(22b)`. -/
theorem exists_penalty_beamTotalEnergy_le_exp_decay_undamped_mast
    {ℓ T m EI k_a k_v : ℝ} {hℓ : 0 < ℓ} {hT : 0 < T} (hm : 0 < m) (hEI : 0 < EI)
    {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hsol : IsRegularWeakSolution hℓ hT (constLpTop ℓ m) (constLpTop ℓ 0)
      (constWkpTwo hℓ EI) 0 0 k_a k_v u₀ u₁ u u_t u_tt)
    (hka : 0 < k_a) (hkv : 0 < k_v)
    {v₂ : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)}
    (hv₂ : (u_t : ℝ → Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo 0 T)]
      fun s ↦ v₂ (projIcc 0 T hT.le s))
    (had : ∀ s : Icc 0 T,
      0 < (beamRightDerivL hℓ (v₂ s)) ^ 2 + (beamRightValueL hℓ (v₂ s)) ^ 2) :
    ∃ lam, 0 < lam ∧
      lam < min (1 / beamBetaZero ℓ m EI)
        (beamMastInfBound hℓ v₂ k_a k_v /
          (2 * m * (beamVelLinfNorm hT ((isRegularWeakSolution_iff hℓ hT (constLpTop ℓ m)
            (constLpTop ℓ 0) (constWkpTwo hℓ EI) 0 0 k_a k_v u₀ u₁ u u_t u_tt).mp
            hsol).2.1) ^ 2)) ∧
      ∀ t ∈ Icc 0 T,
        beamTotalEnergy hℓ hT (constLpTop ℓ m) (constWkpTwo hℓ EI) 0 0 u u_t u_tt t ≤
          beamDecayFactor (beamBetaZero ℓ m EI) (beamBetaOne ℓ m EI 0 k_a k_v) lam *
            Real.exp (-beamDecayRate (beamBetaOne ℓ m EI 0 k_a k_v) lam * t) *
            beamTotalEnergy hℓ hT (constLpTop ℓ m) (constWkpTwo hℓ EI) 0 0 u u_t u_tt 0 := by
  have hut := ((isRegularWeakSolution_iff hℓ hT (constLpTop ℓ m) (constLpTop ℓ 0)
    (constWkpTwo hℓ EI) 0 0 k_a k_v u₀ u₁ u u_t u_tt).mp hsol).2.1
  have hinf := beamMastInfBound_pos_of_cont hℓ hT hka hkv had
  have hvel := beamVelLinfNorm_pos_of_boundary_pos hℓ hT hut hv₂ had
  have hup : 0 < min (1 / beamBetaZero ℓ m EI)
      (beamMastInfBound hℓ v₂ k_a k_v / (2 * m * (beamVelLinfNorm hT hut) ^ 2)) :=
    lt_min (one_div_pos.2 (beamBetaZero_pos hℓ hm hEI))
      (div_pos hinf (mul_pos (mul_pos zero_lt_two hm) (sq_pos_of_pos hvel)))
  exact ⟨_ / 2, half_pos hup, half_lt_self hup, fun _ ht ↦
    beamTotalEnergy_le_exp_decay_undamped_mast hm hEI hsol hka.le hkv.le hv₂ (half_pos hup)
      (half_lt_self hup) ht⟩

private lemma sin_one_gt_seven_tenths : (7 / 10 : ℝ) < Real.sin 1 := by
  have h1 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
  have h2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin : Real.sqrt 2 / 2 < Real.sin 1 := by
    simpa only [Real.sin_pi_div_four] using
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], h2⟩ h1
  have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

private lemma cos_one_pos : 0 < Real.cos 1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩

private lemma cos_one_le : Real.cos 1 ≤ 53 / 96 := by
  have hb := Real.cos_bound (x := (1 : ℝ)) (by norm_num)
  linarith [(abs_le.1 hb).2]

private lemma sinh_one_mul_cos_lt_cosh_one_mul_sin :
    Real.sinh 1 * Real.cos 1 < Real.cosh 1 * Real.sin 1 := by
  have hsh_lt_ch : Real.sinh 1 < Real.cosh 1 := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-1)]
  have h1 : Real.sinh 1 * Real.cos 1 ≤ Real.cosh 1 * (53 / 96) :=
    mul_le_mul hsh_lt_ch.le cos_one_le cos_one_pos.le (Real.cosh_pos 1).le
  have h2 : Real.cosh 1 * (53 / 96) < Real.cosh 1 * (7 / 10) :=
    mul_lt_mul_of_pos_left (by norm_num) (Real.cosh_pos 1)
  have h3 : Real.cosh 1 * (7 / 10) < Real.cosh 1 * Real.sin 1 :=
    mul_lt_mul_of_pos_left sin_one_gt_seven_tenths (Real.cosh_pos 1)
  exact (h1.trans_lt h2).trans h3

/-- **Non-vacuity witness for Repaired Theorem 2 (`eqs. 1bb`, `ad-1b`, `22b`, `20bb`):**
on `(0, 1) × (0, 1)` with `m = 1`, `EI = 1`, `μ = 0`, positive boundary dampers `k_a, k_v > 0`,
and the smooth real separable trajectory `u(x, t) = exp(-2 t) sinh(x) sin(x)`, all hypotheses
of `exists_penalty_beamTotalEnergy_le_exp_decay_undamped_mast` hold jointly with strictly positive
initial energy `0 < E(0)`. -/
theorem exists_undampedMast_regularWeakSolution_pos_energy :
    ∃ (k_a k_v : ℝ) (u₀ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
      (u₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
      (u : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
      (u_t : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
      (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
      (v₂ : C(Icc (0 : ℝ) 1, Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)),
      0 < k_a ∧ 0 < k_v ∧
      ∃ (hsol : IsRegularWeakSolution zero_lt_one zero_lt_one (constLpTop 1 1) (constLpTop 1 0)
        (constWkpTwo zero_lt_one 1) 0 0 k_a k_v u₀ u₁ u u_t u_tt),
        ((u_t : ℝ → Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun s ↦ v₂ (projIcc 0 1 zero_le_one s)) ∧
        (∀ s : Icc (0 : ℝ) 1,
          0 < (beamRightDerivL zero_lt_one (v₂ s)) ^ 2 +
            (beamRightValueL zero_lt_one (v₂ s)) ^ 2) ∧
        0 < beamTotalEnergy zero_lt_one zero_lt_one (constLpTop 1 1) (constWkpTwo zero_lt_one 1)
          0 0 u u_t u_tt 0 ∧
        ∃ lam, 0 < lam ∧
          lam < min (1 / beamBetaZero 1 1 1)
            (beamMastInfBound zero_lt_one v₂ k_a k_v /
              (2 * 1 * (beamVelLinfNorm zero_lt_one ((isRegularWeakSolution_iff zero_lt_one
                zero_lt_one (constLpTop 1 1) (constLpTop 1 0) (constWkpTwo zero_lt_one 1)
                0 0 k_a k_v u₀ u₁ u u_t u_tt).mp hsol).2.1) ^ 2)) ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            beamTotalEnergy zero_lt_one zero_lt_one (constLpTop 1 1) (constWkpTwo zero_lt_one 1)
              0 0 u u_t u_tt t ≤
              beamDecayFactor (beamBetaZero 1 1 1) (beamBetaOne 1 1 1 0 k_a k_v) lam *
                Real.exp (-beamDecayRate (beamBetaOne 1 1 1 0 k_a k_v) lam * t) *
                beamTotalEnergy zero_lt_one zero_lt_one (constLpTop 1 1) (constWkpTwo zero_lt_one 1)
                  0 0 u u_t u_tt 0 := by
  let f : ℝ → ℝ := fun x ↦ Real.sinh x * Real.sin x
  have hf_cd : ContDiff ℝ 4 f := by
    simpa only [one_mul] using contDiff_sinh_mul_sin 1
  obtain ⟨w₄, hw0, _, _, _, hw4, hc0, hc1, hc2, hc3⟩ :=
    Wkp.exists_four_of_contDiffOn_Icc (p := 2) zero_lt_one hf_cd.contDiffOn
  let w₂ := Wkp.toW2pL 0 1 2 w₄
  let d₂ := Wkp.secondDerivW2pL 0 1 2 w₄
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc1_eq : ∀ x : Icc (0 : ℝ) 1, Wkp.derivIntervalRepresentativeL zero_lt_one w₂ x =
      deriv f x.1 := fun x ↦ by
    rw [hc1 x, ← iteratedDerivWithin_one,
      iteratedDerivWithin_eq_iteratedDeriv hud (hf_cd.contDiffAt.of_le (by norm_num)) x.2,
      iteratedDeriv_one]
  have hc2_eq : ∀ x : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 d₂) x =
        iteratedDeriv 2 f x.1 := fun x ↦
    (hc2 x).trans (iteratedDerivWithin_eq_iteratedDeriv hud
      (hf_cd.contDiffAt.of_le (by norm_num)) x.2)
  have hc3_eq : ∀ x : Icc (0 : ℝ) 1, Wkp.derivIntervalRepresentativeL zero_lt_one d₂ x =
      iteratedDeriv 3 f x.1 := fun x ↦
    (hc3 x).trans (iteratedDerivWithin_eq_iteratedDeriv hud
      (hf_cd.contDiffAt.of_le (by norm_num)) x.2)
  have hw_clamp : w₂ ∈ Wkp.clampedSubmodule zero_lt_one 2 := by
    rw [Wkp.mem_clampedSubmodule_iff, hc0 ⟨0, left_mem_Icc.2 zero_le_one⟩,
      hc1_eq ⟨0, left_mem_Icc.2 zero_le_one⟩]
    have hd := deriv_sinh_mul_sin 1
    simp only [one_mul] at hd
    rw [hd]; simp [f]
  have hw_rv : beamRightValueL zero_lt_one w₂ = Real.sinh 1 * Real.sin 1 := by
    rw [beamRightValueL_apply, hc0 ⟨1, right_mem_Icc.2 zero_le_one⟩]
  have hw_rd : beamRightDerivL zero_lt_one w₂ =
      Real.cosh 1 * Real.sin 1 + Real.sinh 1 * Real.cos 1 := by
    rw [beamRightDerivL_apply, hc1_eq ⟨1, right_mem_Icc.2 zero_le_one⟩]
    have hd := deriv_sinh_mul_sin 1
    simp only [one_mul] at hd
    rw [hd]
  have hw_rv_pos : 0 < beamRightValueL zero_lt_one w₂ := by
    rw [hw_rv]
    exact mul_pos (Real.sinh_pos_iff.mpr zero_lt_one) (by linarith [sin_one_gt_seven_tenths])
  have hw_rd_pos : 0 < beamRightDerivL zero_lt_one w₂ := by
    rw [hw_rd]
    exact add_pos (mul_pos (Real.cosh_pos 1) (by linarith [sin_one_gt_seven_tenths]))
      (mul_pos (Real.sinh_pos_iff.mpr zero_lt_one) cos_one_pos)
  have hbm_rv : beamRightValueL zero_lt_one
      (beamBendingMoment zero_lt_one (constWkpTwo zero_lt_one 1) w₄) =
      2 * Real.cosh 1 * Real.cos 1 := by
    rw [beamRightValueL_beamBendingMoment_const, beamRightValueL_apply, hc2_eq]
    have hd2 := deriv2_sinh_mul_sin 1
    simp only [one_mul, one_pow, mul_one] at hd2
    rw [hd2]; ring
  have hbm_rd : beamRightDerivL zero_lt_one
      (beamBendingMoment zero_lt_one (constWkpTwo zero_lt_one 1) w₄) =
      2 * (Real.sinh 1 * Real.cos 1 - Real.cosh 1 * Real.sin 1) := by
    rw [beamRightDerivL_beamBendingMoment_const, beamRightDerivL_apply, hc3_eq]
    have hd3 := deriv3_sinh_mul_sin 1
    simp only [one_mul, one_pow, mul_one] at hd3
    rw [hd3]; ring
  let k_a : ℝ := (2 * Real.cosh 1 * Real.cos 1) / (2 * beamRightDerivL zero_lt_one w₂)
  let k_v : ℝ := (2 * (Real.cosh 1 * Real.sin 1 - Real.sinh 1 * Real.cos 1)) /
    (2 * beamRightValueL zero_lt_one w₂)
  have hka_pos : 0 < k_a :=
    div_pos (mul_pos (mul_pos zero_lt_two (Real.cosh_pos 1)) cos_one_pos)
      (mul_pos zero_lt_two hw_rd_pos)
  have hkv_pos : 0 < k_v :=
    div_pos (mul_pos zero_lt_two (sub_pos.2 sinh_one_mul_cos_lt_cosh_one_mul_sin))
      (mul_pos zero_lt_two hw_rv_pos)
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
  have hψ : ContDiffOn ℝ 2 ψ (Icc 0 1) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hdψ : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin ψ (Icc 0 1) t = -2 * ψ t := fun t ht ↦ by
    have hmul : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    have hd : HasDerivAt ψ (-2 * Real.exp (-2 * t)) t := by
      convert hmul.exp using 1; ring
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hd2ψ : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 ψ (Icc 0 1) t = 4 * ψ t := fun t ht ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hdψ (hdψ t ht)]
    have hmul : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    have hd1 : HasDerivAt ψ (-2 * Real.exp (-2 * t)) t := by
      convert hmul.exp using 1; ring
    have hd : HasDerivAt (fun s ↦ -2 * ψ s) (4 * Real.exp (-2 * t)) t := by
      convert hd1.const_mul (-2 : ℝ) using 1; ring
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  let u₀ := w₂
  let u₁ := (-2 : ℝ) • Wkp.value 2 w₂
  let u := separableBeamU w₄ ψ hψ
  let u_t := separableBeamUt zero_lt_one w₄ ψ hψ
  let u_tt := separableBeamUtt zero_lt_one w₄ ψ hψ
  let v₂ : C(Icc (0 : ℝ) 1, Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :=
    ⟨fun s ↦ (-2 * ψ s.1) • w₂,
      (continuous_const.mul ((hψ.continuousOn.comp_continuous continuous_subtype_val
        Subtype.prop))).smul continuous_const⟩
  have hv₂ :
      (u_t : ℝ → Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun s ↦ v₂ (projIcc 0 1 zero_le_one s) := by
    filter_upwards [coeFn_separableBeamUt zero_lt_one w₄ ψ hψ,
      ae_restrict_mem measurableSet_Ioo] with s hs hsI
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hsI
    rw [hs, projIcc_of_mem zero_le_one hs_Icc, hdψ s hs_Icc]; rfl
  have had : ∀ s : Icc (0 : ℝ) 1,
      0 < (beamRightDerivL zero_lt_one (v₂ s)) ^ 2 + (beamRightValueL zero_lt_one (v₂ s)) ^ 2 :=
    fun s ↦ by
      dsimp [v₂]
      simp only [map_smul, smul_eq_mul]
      have hψ_pos : 0 < ψ s.1 := Real.exp_pos _
      have h1 : 0 < (-2 * ψ s.1 * beamRightValueL zero_lt_one w₂) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hψ_pos.ne') hw_rv_pos.ne')
      linarith [sq_nonneg (-2 * ψ s.1 * beamRightDerivL zero_lt_one w₂)]
  have hbm_fourth :
      (W1p.gradient (Wkp.derivW1pL 0 1 2 (beamBendingMoment zero_lt_one
        (constWkpTwo zero_lt_one 1) w₄)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ -4 * Wkp.value 2 w₂ x := by
    have hd4 := deriv4_sinh_mul_sin 1
    simp only [one_mul, one_pow] at hd4
    filter_upwards [gradient_derivW1pL_beamBendingMoment_const zero_lt_one 1 w₄, hw4, hw0]
      with x h1 hx4 hx0
    rw [h1, hx4, hd4, Wkp.value_toW2pL, hx0]; dsimp [f]; ring
  have hsol : IsRegularWeakSolution zero_lt_one zero_lt_one (constLpTop 1 1) (constLpTop 1 0)
      (constWkpTwo zero_lt_one 1) 0 0 k_a k_v u₀ u₁ u u_t u_tt := by
    rw [isRegularWeakSolution_iff]
    refine ⟨hasWeakLineDerivOn_separableBeamU zero_lt_one w₄ ψ hψ,
      hasWeakLineDerivOn_separableBeamUt zero_lt_one w₄ ψ hψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [coeFn_separableBeamUt zero_lt_one w₄ ψ hψ] with t ht
      rw [ht]; exact Submodule.smul_mem _ _ hw_clamp
    · intro s; rw [beamDispTrace_separableBeamU]; exact Submodule.smul_mem _ _ hw_clamp
    · rw [beamDispTrace_separableBeamU]; dsimp [ψ, u₀, w₂]; rw [mul_zero, Real.exp_zero, one_smul]
    · rw [beamVelTrace_separableBeamUt, hdψ 0 (left_mem_Icc.2 zero_le_one)]
      dsimp [ψ, u₁, w₂]; rw [mul_zero, Real.exp_zero, mul_one]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, coeFn_separableBeamU w₄ ψ hψ,
        coeFn_separableBeamUt zero_lt_one w₄ ψ hψ, coeFn_separableBeamUtt zero_lt_one w₄ ψ hψ]
        with t htI hu hut hutt
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self htI
      have hfourth_t :
          (W1p.gradient (Wkp.derivW1pL 0 1 2 (beamBendingMoment zero_lt_one
            (constWkpTwo zero_lt_one 1) (u t))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            fun x ↦ (-4 * ψ t) * Wkp.value 2 w₂ x := by
        rw [hu, map_smul, map_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
        filter_upwards [hbm_fourth, Lp.coeFn_smul (ψ t)
          (W1p.gradient (Wkp.derivW1pL 0 1 2
            (beamBendingMoment zero_lt_one (constWkpTwo zero_lt_one 1) w₄)))] with x h4 hsm
        rw [hsm, Pi.smul_apply, smul_eq_mul, h4]; ring
      rw [hutt, hut, Wkp.value_smul, hdψ t ht_Icc, hd2ψ t ht_Icc]
      filter_upwards [coeFn_constLpTop 1 1, coeFn_constLpTop 1 0,
        Lp.coeFn_smul (4 * ψ t) (Wkp.value 2 w₂), hfourth_t] with x h1 h0 hsm h4
      have h1' : constLpTop 1 1 x = 1 := h1
      have h0' : constLpTop 1 0 x = 0 := h0
      rw [h1', h0', hsm, Pi.smul_apply, smul_eq_mul, h4]
      dsimp [w₂]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, coeFn_separableBeamU w₄ ψ hψ,
        coeFn_separableBeamUt zero_lt_one w₄ ψ hψ] with t htI hu hut
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self htI
      rw [hu, hut, projIcc_of_mem zero_le_one ht_Icc, beamDispTrace_separableBeamU]
      simp only [map_smul, smul_eq_mul, hbm_rv, hdψ t ht_Icc]
      dsimp [k_a]
      have hne : beamRightDerivL zero_lt_one w₂ ≠ 0 := hw_rd_pos.ne'
      field_simp [hne]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, coeFn_separableBeamU w₄ ψ hψ,
        coeFn_separableBeamUt zero_lt_one w₄ ψ hψ] with t htI hu hut
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self htI
      rw [hu, hut, projIcc_of_mem zero_le_one ht_Icc, beamDispTrace_separableBeamU]
      simp only [map_smul, smul_eq_mul, hbm_rd, hdψ t ht_Icc]
      dsimp [k_v]
      have hne : beamRightValueL zero_lt_one w₂ ≠ 0 := hw_rv_pos.ne'
      field_simp [hne]; ring
  have hE0_pos : 0 < beamTotalEnergy zero_lt_one zero_lt_one (constLpTop 1 1)
      (constWkpTwo zero_lt_one 1) 0 0 u u_t u_tt 0 := by
    rw [beamTotalEnergy_zero, beamDispTrace_separableBeamU, beamVelTrace_separableBeamUt,
      hdψ 0 (left_mem_Icc.2 zero_le_one)]
    dsimp [ψ]
    rw [mul_zero, Real.exp_zero, one_smul, beamStateEnergy_def]
    have hw_int : (beamRightValueL zero_lt_one w₂) ^ 2 ≤
        (1 - 0) ^ 3 / 3 * ∫ s in (0 : ℝ)..1, (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂) s) ^ 2 := by
      rw [beamRightValueL_apply]
      exact Wkp.sq_intervalRepresentativeL_right_le_of_mem_clampedSubmodule zero_lt_one hw_clamp
    have hsec_pos : 0 < ∫ s in (0 : ℝ)..1, (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂) s) ^ 2 := by
      have : 0 < (beamRightValueL zero_lt_one w₂) ^ 2 := sq_pos_of_pos hw_rv_pos
      linarith
    have hbend_eq :
        ∫ x in (0 : ℝ)..1, (constLpTop 1 1 x * ((-2 * (1 : ℝ)) • Wkp.value 2 w₂) x ^ 2 +
          Wkp.value 2 (constWkpTwo zero_lt_one 1) x *
            (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂) x) ^ 2) =
        (∫ x in (0 : ℝ)..1, 4 * (Wkp.value 2 w₂ x) ^ 2) +
          ∫ x in (0 : ℝ)..1, (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂) x) ^ 2 := by
      have hae : (fun x ↦ constLpTop 1 1 x * ((-2 * (1 : ℝ)) • Wkp.value 2 w₂) x ^ 2 +
          Wkp.value 2 (constWkpTwo zero_lt_one 1) x *
            (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂) x) ^ 2) =ᵐ[volume.restrict (Ioo 0 1)]
          fun x ↦ 4 * (Wkp.value 2 w₂ x) ^ 2 + (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂) x) ^ 2 := by
        filter_upwards [coeFn_constLpTop 1 1, value_constWkpTwo_ae zero_lt_one 1,
          Lp.coeFn_smul (-2 * (1 : ℝ)) (Wkp.value 2 w₂)] with x hρx hrx hsm
        rw [hρx, hrx, hsm, Pi.smul_apply, smul_eq_mul]; ring
      rw [intervalIntegral_congr_ae_Ioo' zero_le_one hae, intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
          ((Lp.memLp (Wkp.value 2 w₂)).integrable_sq.const_mul 4))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
          (Lp.memLp (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂))).integrable_sq)]
    have hval_nn : 0 ≤ ∫ x in (0 : ℝ)..1, 4 * (Wkp.value 2 w₂ x) ^ 2 := by
      rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ by positivity)
    change 0 < (1 / 2 * ∫ x in (0 : ℝ)..1,
      (constLpTop 1 1 x * ((-2 * (1 : ℝ)) • Wkp.value 2 w₂) x ^ 2 +
        Wkp.value 2 (constWkpTwo zero_lt_one 1) x *
          (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂) x) ^ 2)) +
      1 / 2 * 0 * (beamRightDerivL zero_lt_one w₂) ^ 2 +
      1 / 2 * 0 * (beamRightValueL zero_lt_one w₂) ^ 2
    rw [hbend_eq]
    linarith
  obtain ⟨lam, hlam₀, hlam₁, hdec⟩ := exists_penalty_beamTotalEnergy_le_exp_decay_undamped_mast
    zero_lt_one zero_lt_one hsol hka_pos hkv_pos hv₂ had
  exact ⟨k_a, k_v, u₀, u₁, u, u_t, u_tt, v₂, hka_pos, hkv_pos, hsol, hv₂, had, hE0_pos,
    lam, hlam₀, hlam₁, hdec⟩

end UndampedMast

/-! ### Section 4: Section 5.2 numerical test boundary mismatch (`eq. NE1`) -/

section NumericalTestMismatch

/-- **Boundary-combination discrepancy in Section 5.2 (`eq. NE1`, ll. 533-537):** for the
benchmark trajectory `u(x, t) = x^2 exp(-2 t)` on `(0, 1)` with `k_r = 6`, `k_d = 4`, `k_a = 3`,
`k_v = 2`, the homogeneous right-endpoint boundary combinations evaluate identically to `0`, whereas
eq. `(NE1)` equates them to `-4 exp(-2 t)` and `2 exp(-2 t)`. -/
theorem testProblem_boundary_mismatch (t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x s ↦ x ^ 2 * Real.exp (-2 * s)
    let ux : ℝ → ℝ → ℝ := fun x s ↦ 2 * x * Real.exp (-2 * s)
    let ut : ℝ → ℝ → ℝ := fun x s ↦ -2 * x ^ 2 * Real.exp (-2 * s)
    let uxt : ℝ → ℝ → ℝ := fun x s ↦ -4 * x * Real.exp (-2 * s)
    6 * ux 1 t + 3 * uxt 1 t = 0 ∧ 6 * ux 1 t + 3 * uxt 1 t ≠ -4 * Real.exp (-2 * t) ∧
    4 * u 1 t + 2 * ut 1 t = 0 ∧ 4 * u 1 t + 2 * ut 1 t ≠ 2 * Real.exp (-2 * t) := by
  dsimp only
  have hexp : Real.exp (-2 * t) ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨by ring, fun h ↦ hexp ?_, by ring, fun h ↦ hexp ?_⟩ <;> linarith

end NumericalTestMismatch

end Papers.arxiv_2307_06170
end
