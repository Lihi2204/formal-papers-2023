module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemdar Hasanov, "Exponential stability of
   Euler-Bernoulli beam under boundary controls in rotation and angular velocity",
   arXiv:2307.01518 (v1), https://arxiv.org/abs/2307.01518v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2307_01518.ExponentialStability

/-!
# Constant-Coefficient Beams, Physical Parameters, and Damped Eigenmode Witness (`Section 4`)

This module formalizes the constant-coefficient Euler-Bernoulli beam specialization `(25)`–`(26)`,
the rectangular cross-section beam parameterization `(27)`, and a concrete, closed-form damped
Euler-Bernoulli beam solution with strictly positive interior and boundary damping and positive
initial energy (`arXiv:2307.01518v1`).

## Main declarations

* `Papers.arxiv_2307_01518.uniformBeam`: canonical uniform Euler-Bernoulli beam constructor
  with constant mass density `m > 0`, flexural rigidity `r > 0`, and viscous damping `μ = γ m`.
* `Papers.arxiv_2307_01518.betaOne_uniformBeam`: simplified equivalence constant `(26)` for a
  uniform beam.
* `Papers.arxiv_2307_01518.rectangularBeam`: uniform beam constructed from rectangular
  cross-section width `b > 0`, height `h > 0`, mass density `ρ > 0`, Young's modulus `E > 0`,
  and damping proportionality `γ ≥ 0` (`(27)`).
* `Papers.arxiv_2307_01518.repettoBeam`: physical benchmark beam from `(27)`.
* `Papers.arxiv_2307_01518.dampedFundamentalBeam`,
  `Papers.arxiv_2307_01518.dampedFundamentalMode`: concrete non-degenerate damped beam and
  closed-form mode `u(x, t) = e^{-t} sin x` satisfying all hypotheses of `IsBeamSolution` and
  `exponential_stability` with `ℰ(0) > 0` and `γ, k_r⁻, k_a⁻, k_r⁺, k_a⁺ > 0`.

## Source correspondence

* Section 4: constant-coefficient beam `(25)`, simplified parameters `(26)`, rectangular-beam
  physical parameterization `(27)` (citing Repetto et al., 2012), and Table 1 parameter
  configurations.

## Formalization Notes

* In Section 4 (`AH-arXiv-Decay2023_F3_.tex`, line 488), equation `(26)` writes
  `(ℓ / (2 r)) (k_a⁻ + k_a⁺)` instead of `(ℓ / r) (k_a⁻ + k_a⁺)` when expanding
  `(ℓ² / 2) √(m / r) · (1 / √(m r)) · (2 / ℓ) (k_a⁻ + k_a⁺)` from `(12)`; `betaOne_uniformBeam`
  proves the exact identity `β₁ = β₀ (1 + ℓ² √(m / r) γ) + (ℓ / r) (k_a⁻ + k_a⁺)`.
* In Section 4 (`AH-arXiv-Decay2023_F3_.tex`, lines 505–506), rounded two-decimal approximations are
  displayed for the physical quantities in `(27)` (`S = b h ≈ 1.51 × 10⁻⁶`,
  `I = b h³ / 12 ≈ 0.1 × 10⁻¹²`, `m = ρ S ≈ 2.14 × 10⁻³`, `r = E I ≈ 0.31 × 10⁻³`), and
  `μ = 0.22` corresponds to `γ = 100` rather than `γ ∈ [0.01, 10]`; `rectangularBeam` defines the
  exact unrounded algebraic quantities `S = b h`, `I = b h³ / 12`, `m = ρ S`, `r = E I`, and
  `μ = γ m`.
-/

@[expose] public section

namespace Papers.arxiv_2307_01518

open MeasureTheory Set Filter Function
open scoped Topology Interval

/-- Construct a uniform (constant-coefficient) `EulerBernoulliBeam` (`(25)`) with length `ℓ > 0`,
constant mass per unit length `m > 0`, constant flexural rigidity `r > 0`, viscous damping
constant `γ ≥ 0` (`μ = γ m`), and non-negative boundary controls `k_r⁻, k_a⁻, k_r⁺, k_a⁺`. -/
noncomputable def uniformBeam
    (len m r gamma krLeft kaLeft krRight kaRight : ℝ)
    (hlen : 0 < len) (hm : 0 < m) (hr : 0 < r) (hgamma : 0 ≤ gamma)
    (hkl : 0 ≤ krLeft) (hkal : 0 ≤ kaLeft) (hkr : 0 ≤ krRight) (hkar : 0 ≤ kaRight)
    (hctrl : 0 < gamma + krLeft + kaLeft + krRight + kaRight) : EulerBernoulliBeam where
  len := len
  mass := fun _ ↦ m
  rigidity := fun _ ↦ r
  damping := fun _ ↦ gamma * m
  massMin := m
  massMax := m
  rigidityMin := r
  rigidityMax := r
  dampingMin := gamma * m
  dampingMax := gamma * m
  gamma := gamma
  krLeft := krLeft
  kaLeft := kaLeft
  krRight := krRight
  kaRight := kaRight
  len_pos := hlen
  mass_contDiff := contDiff_const
  rigidity_contDiff := contDiff_const
  damping_contDiff := contDiff_const
  massMin_pos := hm
  mass_bounds := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  rigidityMin_pos := hr
  rigidity_bounds := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  dampingMin_nonneg := mul_nonneg hgamma hm.le
  damping_bounds := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  gamma_nonneg := hgamma
  damping_eq := fun _ _ ↦ rfl
  dampingMin_eq := rfl
  krLeft_nonneg := hkl
  kaLeft_nonneg := hkal
  krRight_nonneg := hkr
  kaRight_nonneg := hkar
  control_pos := hctrl

/-- **Equation `(26)`**: Simplified formula for `β₁` on a uniform beam with constant `m, r` and
`μ = γ m`:
`β₁ = β₀ (1 + ℓ² √(m / r) γ) + (ℓ / r) (k_a⁻ + k_a⁺)`. -/
theorem betaOne_uniformBeam
    (len m r gamma krLeft kaLeft krRight kaRight : ℝ)
    (hlen : 0 < len) (hm : 0 < m) (hr : 0 < r) (hgamma : 0 ≤ gamma)
    (hkl : 0 ≤ krLeft) (hkal : 0 ≤ kaLeft) (hkr : 0 ≤ krRight) (hkar : 0 ≤ kaRight)
    (hctrl : 0 < gamma + krLeft + kaLeft + krRight + kaRight) :
    let B := uniformBeam len m r gamma krLeft kaLeft krRight kaRight
      hlen hm hr hgamma hkl hkal hkr hkar hctrl
    betaOne B =
      betaZero B * (1 + len ^ 2 * Real.sqrt (m / r) * gamma) +
        (len / r) * (kaLeft + kaRight) := by
  intro B
  have hβ0 : betaZero B = (len ^ 2 / 2) * Real.sqrt (m / r) := rfl
  rw [betaOne_def, hβ0]
  change (len ^ 2 / 2) * Real.sqrt (m / r) *
      (1 + 1 / Real.sqrt (m * r) * (len ^ 2 * (gamma * m) + 2 / len * (kaLeft + kaRight))) =
    (len ^ 2 / 2) * Real.sqrt (m / r) * (1 + len ^ 2 * Real.sqrt (m / r) * gamma) +
      (len / r) * (kaLeft + kaRight)
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm).ne'
  have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hlen_ne : len ≠ 0 := hlen.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hsm_sq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have hsr_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  rw [Real.sqrt_div hm.le r, Real.sqrt_mul hm.le r]
  have h1 : Real.sqrt m / Real.sqrt r * (1 / (Real.sqrt m * Real.sqrt r)) *
      (len ^ 2 * (gamma * m)) =
      Real.sqrt m / Real.sqrt r * (len ^ 2 * (Real.sqrt m / Real.sqrt r) * gamma) := by
    calc
      Real.sqrt m / Real.sqrt r * (1 / (Real.sqrt m * Real.sqrt r)) *
          (len ^ 2 * (gamma * m))
        = (Real.sqrt m / Real.sqrt r) * len ^ 2 * gamma *
            (m / (Real.sqrt m * Real.sqrt r)) := by ring
      _ = (Real.sqrt m / Real.sqrt r) * len ^ 2 * gamma *
            ((Real.sqrt m * Real.sqrt m) / (Real.sqrt m * Real.sqrt r)) := by rw [hsm_sq]
      _ = Real.sqrt m / Real.sqrt r * (len ^ 2 * (Real.sqrt m / Real.sqrt r) * gamma) := by
            field_simp
  have h2 : (len ^ 2 / 2) * (Real.sqrt m / Real.sqrt r) *
      (1 / (Real.sqrt m * Real.sqrt r) * (2 / len * (kaLeft + kaRight))) =
      (len / r) * (kaLeft + kaRight) := by
    calc
      (len ^ 2 / 2) * (Real.sqrt m / Real.sqrt r) *
          (1 / (Real.sqrt m * Real.sqrt r) * (2 / len * (kaLeft + kaRight)))
        = (len ^ 2 / 2) * (2 / len) * (kaLeft + kaRight) *
            (Real.sqrt m / (Real.sqrt m * (Real.sqrt r * Real.sqrt r))) := by ring
      _ = (len ^ 2 / 2) * (2 / len) * (kaLeft + kaRight) *
            (Real.sqrt m / (Real.sqrt m * r)) := by rw [hsr_sq]
      _ = (len / r) * (kaLeft + kaRight) := by
            field_simp
  calc
    (len ^ 2 / 2) * (Real.sqrt m / Real.sqrt r) *
        (1 + 1 / (Real.sqrt m * Real.sqrt r) *
          (len ^ 2 * (gamma * m) + 2 / len * (kaLeft + kaRight)))
      = (len ^ 2 / 2) * (Real.sqrt m / Real.sqrt r) +
          (len ^ 2 / 2) * (Real.sqrt m / Real.sqrt r * (1 / (Real.sqrt m * Real.sqrt r)) *
            (len ^ 2 * (gamma * m))) +
          (len ^ 2 / 2) * (Real.sqrt m / Real.sqrt r) *
            (1 / (Real.sqrt m * Real.sqrt r) * (2 / len * (kaLeft + kaRight))) := by ring
    _ = (len ^ 2 / 2) * (Real.sqrt m / Real.sqrt r) +
          (len ^ 2 / 2) * (Real.sqrt m / Real.sqrt r *
            (len ^ 2 * (Real.sqrt m / Real.sqrt r) * gamma)) +
          (len / r) * (kaLeft + kaRight) := by rw [h1, h2]
    _ = (len ^ 2 / 2) * (Real.sqrt m / Real.sqrt r) *
          (1 + len ^ 2 * (Real.sqrt m / Real.sqrt r) * gamma) +
        (len / r) * (kaLeft + kaRight) := by ring

/-- Rectangular cross-section uniform Euler-Bernoulli beam (`(27)`): cross-sectional area
`S = b h`, second moment of area `I = b h³ / 12`, linear mass density `m = ρ S`, and flexural
rigidity `r = E I`. -/
noncomputable def rectangularBeam
    (len width height density youngModulus gamma krLeft kaLeft krRight kaRight : ℝ)
    (hlen : 0 < len) (hwidth : 0 < width) (hheight : 0 < height)
    (hdens : 0 < density) (hyoung : 0 < youngModulus) (hgamma : 0 ≤ gamma)
    (hkl : 0 ≤ krLeft) (hkal : 0 ≤ kaLeft) (hkr : 0 ≤ krRight) (hkar : 0 ≤ kaRight)
    (hctrl : 0 < gamma + krLeft + kaLeft + krRight + kaRight) : EulerBernoulliBeam :=
  uniformBeam len
    (density * (width * height))
    (youngModulus * (width * height ^ 3 / 12))
    gamma krLeft kaLeft krRight kaRight
    hlen (by positivity) (by positivity) hgamma hkl hkal hkr hkar hctrl

/-- Physical benchmark beam from `(27)` (`ℓ = 0.502`, `b = 1.7 × 10⁻³`, `h = 0.89 × 10⁻³`,
`ρ = 1.42 × 10³`, `E = 3.1 × 10⁹`) for any damping parameter `γ > 0` and non-negative boundary
dampers `k_a⁻, k_a⁺ ≥ 0`. -/
noncomputable def repettoBeam (gamma kaLeft kaRight : ℝ)
    (hgamma : 0 < gamma) (hkal : 0 ≤ kaLeft) (hkar : 0 ≤ kaRight) : EulerBernoulliBeam :=
  rectangularBeam 0.502 (1.7e-3) (0.89e-3) (1.42e3) (3.1e9) gamma 0 kaLeft 0 kaRight
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hgamma.le le_rfl hkal le_rfl hkar (by linarith)

/-- Concrete non-degenerate damped uniform beam (`ℓ = π`, `m = 1`, `r = 1`, `γ = 2`, `μ = 2`,
`k_r⁻ = k_a⁻ = k_r⁺ = k_a⁺ = 1`) admitting an exact closed-form damped fundamental mode. -/
noncomputable def dampedFundamentalBeam : EulerBernoulliBeam :=
  uniformBeam Real.pi 1 1 2 1 1 1 1
    Real.pi_pos zero_lt_one zero_lt_one (by norm_num)
    zero_le_one zero_le_one zero_le_one zero_le_one (by norm_num)

/-- Closed-form damped fundamental mode `u(x, t) = e^{-t} sin x` on `[0, π] × [0, 1]`. -/
noncomputable def dampedFundamentalMode (x t : ℝ) : ℝ :=
  Real.exp (-t) * Real.sin x

private lemma dx_dampedFundamentalMode (x t : ℝ) :
    dx dampedFundamentalMode x t = Real.exp (-t) * Real.cos x := by
  have h1 : HasDerivAt (fun y ↦ dampedFundamentalMode y t) (Real.exp (-t) * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul (Real.exp (-t))
  exact h1.deriv

private lemma dxx_dampedFundamentalMode (x t : ℝ) :
    dxx dampedFundamentalMode x t = -(Real.exp (-t) * Real.sin x) := by
  have hfun : (fun y ↦ dx dampedFundamentalMode y t) = fun y ↦ Real.exp (-t) * Real.cos y := by
    ext y; exact dx_dampedFundamentalMode y t
  rw [dxx_def, hfun]
  have h1 : HasDerivAt (fun y ↦ Real.exp (-t) * Real.cos y) (-(Real.exp (-t) * Real.sin x)) x := by
    simpa [mul_neg] using (Real.hasDerivAt_cos x).const_mul (Real.exp (-t))
  exact h1.deriv

private lemma dt_dampedFundamentalMode (x t : ℝ) :
    dt dampedFundamentalMode x t = -(Real.exp (-t) * Real.sin x) := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h1 : HasDerivAt (fun s ↦ dampedFundamentalMode x s) (-(Real.exp (-t) * Real.sin x)) t := by
    simpa [dampedFundamentalMode, neg_mul] using hexp.mul_const (Real.sin x)
  exact h1.deriv

private lemma dtt_dampedFundamentalMode (x t : ℝ) :
    dtt dampedFundamentalMode x t = Real.exp (-t) * Real.sin x := by
  have hfun : (fun s ↦ dt dampedFundamentalMode x s) = fun s ↦ -(Real.exp (-s) * Real.sin x) := by
    ext s; exact dt_dampedFundamentalMode x s
  rw [dtt_def, hfun]
  have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h1 : HasDerivAt (fun s ↦ -(Real.exp (-s) * Real.sin x)) (Real.exp (-t) * Real.sin x) t := by
    convert (hexp.mul_const (Real.sin x)).neg using 1
    ring
  exact h1.deriv

private lemma dxt_dampedFundamentalMode (x t : ℝ) :
    dxt dampedFundamentalMode x t = -(Real.exp (-t) * Real.cos x) := by
  have hfun : (fun s ↦ dx dampedFundamentalMode x s) = fun s ↦ Real.exp (-s) * Real.cos x := by
    ext s; exact dx_dampedFundamentalMode x s
  rw [dxt_def, hfun]
  have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h1 : HasDerivAt (fun s ↦ Real.exp (-s) * Real.cos x) (-(Real.exp (-t) * Real.cos x)) t := by
    simpa [neg_mul] using hexp.mul_const (Real.cos x)
  exact h1.deriv

/-- Joint non-vacuity witness: `dampedFundamentalMode` is a regular `C⁴` solution of
`dampedFundamentalBeam` on `[0, π] × [0, 1]` with strictly positive initial energy `ℰ(0) > 0`
and strictly positive interior and boundary damping parameters. -/
theorem dampedFundamentalMode_isBeamSolution :
    IsBeamSolution dampedFundamentalBeam 1
      (fun x ↦ Real.sin x) (fun x ↦ -Real.sin x) dampedFundamentalMode ∧
    0 < initialEnergy dampedFundamentalBeam (fun x ↦ Real.sin x) (fun x ↦ -Real.sin x) := by
  have hu_cd : ContDiff ℝ 4 (uncurry dampedFundamentalMode) := by
    have hexp : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ Real.exp (-p.2)) :=
      Real.contDiff_exp.comp contDiff_snd.neg
    have hsin : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ Real.sin p.1) :=
      Real.contDiff_sin.comp contDiff_fst
    exact hexp.mul hsin
  have hpde : ∀ x ∈ Icc 0 dampedFundamentalBeam.len, ∀ t ∈ Icc (0 : ℝ) 1,
      dampedFundamentalBeam.mass x * dtt dampedFundamentalMode x t +
        dampedFundamentalBeam.damping x * dt dampedFundamentalMode x t +
        deriv (fun y ↦ deriv (fun z ↦
          dampedFundamentalBeam.rigidity z * dxx dampedFundamentalMode z t) y) x = 0 := by
    intro x _ t _
    have hrig : (fun z ↦ dampedFundamentalBeam.rigidity z * dxx dampedFundamentalMode z t) =
        fun z ↦ -(Real.exp (-t) * Real.sin z) := by
      ext z
      change 1 * dxx dampedFundamentalMode z t = _
      rw [dxx_dampedFundamentalMode, one_mul]
    have hd1 : deriv (fun z ↦
        dampedFundamentalBeam.rigidity z * dxx dampedFundamentalMode z t) =
        fun y ↦ -(Real.exp (-t) * Real.cos y) := by
      rw [hrig]
      ext y
      have h := ((Real.hasDerivAt_sin y).const_mul (Real.exp (-t))).neg
      simp
    have hd2 : deriv (fun y ↦ deriv (fun z ↦
        dampedFundamentalBeam.rigidity z * dxx dampedFundamentalMode z t) y) x =
        Real.exp (-t) * Real.sin x := by
      rw [hd1]
      have h := (((Real.hasDerivAt_cos x).const_mul (Real.exp (-t))).neg)
      simp [mul_neg]
    have hm_eq : dampedFundamentalBeam.mass x = 1 := rfl
    have hμ_eq : dampedFundamentalBeam.damping x = 2 := by
      change (2 : ℝ) * 1 = 2
      norm_num
    rw [hm_eq, hμ_eq, dtt_dampedFundamentalMode, dt_dampedFundamentalMode, hd2]
    ring
  have hic : ∀ x ∈ Icc 0 dampedFundamentalBeam.len,
      dampedFundamentalMode x 0 = Real.sin x ∧ dt dampedFundamentalMode x 0 = -Real.sin x := by
    intro x _
    refine ⟨?_, ?_⟩
    · simp [dampedFundamentalMode]
    · rw [dt_dampedFundamentalMode]
      simp
  have hbc : ∀ t ∈ Icc (0 : ℝ) 1,
      dampedFundamentalMode 0 t = 0 ∧
      bendingMoment dampedFundamentalBeam.rigidity dampedFundamentalMode 0 t =
        -dampedFundamentalBeam.krLeft * dx dampedFundamentalMode 0 t -
          dampedFundamentalBeam.kaLeft * dxt dampedFundamentalMode 0 t ∧
      dampedFundamentalMode dampedFundamentalBeam.len t = 0 ∧
      bendingMoment dampedFundamentalBeam.rigidity dampedFundamentalMode
          dampedFundamentalBeam.len t =
        dampedFundamentalBeam.krRight * dx dampedFundamentalMode dampedFundamentalBeam.len t +
          dampedFundamentalBeam.kaRight *
            dxt dampedFundamentalMode dampedFundamentalBeam.len t := by
    intro t _
    have hlen_eq : dampedFundamentalBeam.len = Real.pi := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [dampedFundamentalMode]
    · rw [bendingMoment_def]
      change -(1 * dxx dampedFundamentalMode 0 t) =
        -1 * dx dampedFundamentalMode 0 t - 1 * dxt dampedFundamentalMode 0 t
      rw [dxx_dampedFundamentalMode, dx_dampedFundamentalMode, dxt_dampedFundamentalMode]
      simp
    · rw [hlen_eq]
      simp [dampedFundamentalMode]
    · rw [bendingMoment_def, hlen_eq]
      change -(1 * dxx dampedFundamentalMode Real.pi t) =
        1 * dx dampedFundamentalMode Real.pi t + 1 * dxt dampedFundamentalMode Real.pi t
      rw [dxx_dampedFundamentalMode, dx_dampedFundamentalMode, dxt_dampedFundamentalMode]
      simp
  have hsol : IsBeamSolution dampedFundamentalBeam 1
      (fun x ↦ Real.sin x) (fun x ↦ -Real.sin x) dampedFundamentalMode :=
    ⟨zero_lt_one, hu_cd, Real.contDiff_sin, Real.continuous_sin.neg, hpde, hic, hbc⟩
  have hE0_pos :
      0 < initialEnergy dampedFundamentalBeam (fun x ↦ Real.sin x) (fun x ↦ -Real.sin x) := by
    rw [initialEnergy_def]
    have hlen_eq : dampedFundamentalBeam.len = Real.pi := rfl
    have hd0 : deriv (fun x ↦ Real.sin x) 0 = 1 := by
      simp [(Real.hasDerivAt_sin 0).deriv]
    have hdpi : deriv (fun x ↦ Real.sin x) Real.pi = -1 := by
      simp [(Real.hasDerivAt_sin Real.pi).deriv]
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..Real.pi,
        (dampedFundamentalBeam.mass x * (-Real.sin x) ^ 2 +
          dampedFundamentalBeam.rigidity x * (deriv (deriv fun x ↦ Real.sin x) x) ^ 2) := by
      apply intervalIntegral.integral_nonneg Real.pi_pos.le
      intro x hx
      have hm := dampedFundamentalBeam.mass_nonneg hx
      have hr := dampedFundamentalBeam.rigidity_nonneg hx
      positivity
    rw [hlen_eq, hd0, hdpi]
    change 0 < (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..Real.pi,
        (dampedFundamentalBeam.mass x * (-Real.sin x) ^ 2 +
          dampedFundamentalBeam.rigidity x * (deriv (deriv fun x ↦ Real.sin x) x) ^ 2)) +
      (1 / 2 : ℝ) * 1 * 1 ^ 2 + (1 / 2 : ℝ) * 1 * (-1) ^ 2
    linarith
  exact ⟨hsol, hE0_pos⟩

end Papers.arxiv_2307_01518
