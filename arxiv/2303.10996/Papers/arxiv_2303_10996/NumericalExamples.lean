module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Ashyani, Yu-Heng Wu, Huan-Wei Hsu,
   Torbjörn E. M. Nordling, "An analysis of $\mathbb{P}$-invariance and dynamical compensation
   properties from a control perspective", arXiv:2303.10996 (v1),
   https://arxiv.org/abs/2303.10996v1, DOI: https://doi.org/10.1186/s12859-024-05718-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10996.NonInvariance
import Mathlib.Tactic

/-!
# Numerical Simulation Benchmarks and Exact Eigenvalue Verification

This module formalizes Section 4 (`\label{Numerical_simulation}`, Eqs. (30)–(35)) of
Ashyani, Wu, Hsu, and Nordling (`arXiv:2303.10996v1`), proving the exact equilibrium coordinates,
saddle eigenvalues at `E₁`, Jacobian trace/determinant/discriminant at `E₂`, Hurwitz and nonlinear
local asymptotic stability at `E₂`, saddle instability at `E₁`, non-global stability on `ℝ²` and
the nonnegative orthant, 3-decimal-place numerical approximations, and Section 4 invariance
properties on the open positive orthant `(0, ∞)²` for all four parameter regimes:

1. Nominal regime: `b = 0.3, d = 0.01, c = 2, r = 11, l = 0.7, s = 0.25` (Eqs. (30)–(32)).
2. Six-fold gain increase: `s = 1.5` (Eq. (33)), preserving `E₁`, `y₂`, and all eigenvalues while
   scaling `z₂` by `1/6`, and exhibiting exact dynamical compensation `z(t) ↦ (1/6) z(t)`.
3. Two-fold growth-rate increase: `b = 0.6` (Eq. (34)), where `b` fails $\mathbb{P}$-invariance
   and dynamical compensation on `(0, ∞)²`.
4. Two-fold integral-rate increase: `c = 4` (Eq. (35)), where `c` fails $\mathbb{P}$-invariance
   and dynamical compensation on `(0, ∞)²`.

## Main declarations

- `nominalParams`, `nominalRef`, `nominalDist`: nominal parameters (`b = 3/10, c = 2, l = 7/10,
  s = 1/4, r = 11, d = 1/100`).
- `nominal_exact_analysis`, `nominal_decimal_bounds`, `nominal_nonlinear_stability`:
  exact, rounded, and nonlinear stability verification of Eq. (32).
- `scaledS_exact_analysis`: exact & rounded verification of Eq. (33).
- `scaledB_exact_analysis`: exact & rounded verification of Eq. (34).
- `scaledC_exact_analysis`: exact & rounded verification of Eq. (35).
- `section4_invariance_benchmarks`: positive dynamical compensation for `s = 0.25 → 1.5` and
  non-$\mathbb{P}$-invariance / non-DC for `b` and `c` on the positive orthant `(0, ∞)²`
  under the Section 4 step benchmark `(r₀, d₀) = (11, 0.01) → (r₁, d₁) = (13.75, 5)`.

## Source correspondence

- `elsarticle-template-num_single_column.tex`, Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10996

open Set Filter Topology

/-- Nominal parameters `b = 0.3, c = 2, l = 0.7, s = 0.25` (Eq. (30)). -/
noncomputable def nominalParams : AdaptivePI where
  b := 3 / 10
  c := 2
  l := 7 / 10
  s := 1 / 4

/-- Nominal constant reference input `r(0) = 11` (Eq. (30)). -/
def nominalRef : ℝ := 11

/-- Nominal constant disturbance `d(0) = 0.01` (Eq. (30)). -/
noncomputable def nominalDist : ℝ := 1 / 100

/-- All four parameter variants in Section 4 satisfy `P.IsPositive` and `P.l < 1`. -/
theorem section4_params_valid :
    (nominalParams.IsPositive ∧ nominalParams.l < 1) ∧
    (({ nominalParams with s := 3 / 2 }).IsPositive ∧
      ({ nominalParams with s := 3 / 2 }).l < 1) ∧
    (({ nominalParams with b := 3 / 5 }).IsPositive ∧
      ({ nominalParams with b := 3 / 5 }).l < 1) ∧
    (({ nominalParams with c := 4 }).IsPositive ∧
      ({ nominalParams with c := 4 }).l < 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [AdaptivePI.isPositive_iff, nominalParams] <;> norm_num

/-- Exact vector-field formula for the nominal parameters (Eq. (31)):
`dy/dt = 0.3 y + 0.01 + s z (7.7 - y)`, `dz/dt = -2 z (11 - y)`. -/
theorem nominal_field_eq (s y z : ℝ) :
    adaptivePIField { nominalParams with s := s } nominalRef nominalDist (y, z) =
      ((3 / 10 : ℝ) * y + 1 / 100 + s * z * (77 / 10 - y), -2 * z * (11 - y)) := by
  refine Prod.ext ?_ ?_
  · simp only [adaptivePIField_fst, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [adaptivePIField_snd, nominalParams, nominalRef, nominalDist]

/-- Case 1 (nominal `s = 0.25`, Eq. (32)): exact equilibria `E₁ = (-1/30, 0)`,
`E₂ = (11, 662/165)`, saddle eigenvalues `{3/10, -331/15}` at `E₁`, trace `-116/165`,
determinant `331/50`, discriminant `-707462/27225 < 0`, and Hurwitz stability of `J(E₂)`. -/
theorem nominal_exact_analysis :
    equilibrium1 nominalParams nominalDist = (-1 / 30, 0) ∧
    equilibrium2 nominalParams nominalRef nominalDist = (11, 662 / 165) ∧
    (∀ μ : ℂ,
      ((adaptivePIJacobian nominalParams nominalRef
        (equilibrium1 nominalParams nominalDist).1
        (equilibrium1 nominalParams nominalDist).2).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((3 / 10 : ℝ) : ℂ) ∨ μ = ((-331 / 15 : ℝ) : ℂ)) ∧
    tauE2 nominalParams nominalRef nominalDist = -116 / 165 ∧
    deltaE2 nominalParams nominalRef nominalDist = 331 / 50 ∧
    (tauE2 nominalParams nominalRef nominalDist) ^ 2 -
      4 * deltaE2 nominalParams nominalRef nominalDist = -707462 / 27225 ∧
    (adaptivePIJacobian nominalParams nominalRef
      (equilibrium2 nominalParams nominalRef nominalDist).1
      (equilibrium2 nominalParams nominalRef nominalDist).2).IsHurwitzStable := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [equilibrium1_def, nominalParams, nominalDist]
    ext <;> norm_num
  · simp only [equilibrium2_def, nominalParams, nominalRef, nominalDist]
    ext <;> norm_num
  · intro μ
    rw [eigenvalues_E1 nominalParams (by norm_num [nominalParams])]
    simp only [nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [tauE2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [deltaE2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [tauE2_def, deltaE2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · exact isHurwitzStable_adaptivePIJacobian_E2 nominalParams
      section4_params_valid.1.1 section4_params_valid.1.2 (by norm_num [nominalRef])
      (by norm_num [nominalDist])

/-- Nonlinear dynamical properties of the nominal Section 4 benchmark system:
`E₁ = (-1/30, 0)` is Lyapunov unstable (saddle), `E₂ = (11, 662/165)` is locally asymptotically
stable, and `E₂` is neither globally asymptotically stable on `ℝ²` nor on the nonnegative
orthant `[0, ∞)²`. -/
theorem nominal_nonlinear_stability :
    ¬ ODE.IsLyapunovStable (adaptivePIField nominalParams nominalRef nominalDist)
        (equilibrium1 nominalParams nominalDist) ∧
    ODE.IsLocallyAsymptoticallyStable (adaptivePIField nominalParams nominalRef nominalDist)
      (equilibrium2 nominalParams nominalRef nominalDist) ∧
    ¬ ODE.IsGloballyAsymptoticallyStableIn (adaptivePIField nominalParams nominalRef nominalDist)
        univ (equilibrium2 nominalParams nominalRef nominalDist) ∧
    ¬ ODE.IsGloballyAsymptoticallyStableIn (adaptivePIField nominalParams nominalRef nominalDist)
        (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (equilibrium2 nominalParams nominalRef nominalDist) := by
  have hP := section4_params_valid.1.1
  have hl := section4_params_valid.1.2
  have hb : 0 < nominalParams.b := by norm_num [nominalParams]
  have hc : 0 < nominalParams.c := by norm_num [nominalParams]
  have hr : 0 < nominalRef := by norm_num [nominalRef]
  have hd : 0 < nominalDist := by norm_num [nominalDist]
  exact ⟨not_isLyapunovStable_E1 nominalParams hb hc hr hd,
    isLocallyAsymptoticallyStable_E2 nominalParams hP hl hr hd,
    not_isGloballyAsymptoticallyStable_E2 nominalParams hP hl hr hd,
    not_isGloballyAsymptoticallyStable_E2_nonneg nominalParams hP hd⟩

/-- Case 1 (nominal `s = 0.25`, Eq. (32)): verification of the 3-decimal rounded values
`E₁ ≈ (-0.033, 0)`, `E₂ ≈ (11.000, 4.012)`, `λ(E₁) ≈ {0.300, -22.067}`, and
`λ(E₂) ≈ -0.351 ± 2.549 i` to within `10⁻³`. -/
theorem nominal_decimal_bounds :
    |(equilibrium1 nominalParams nominalDist).1 - (-33 / 1000 : ℝ)| < 1 / 1000 ∧
    |(equilibrium2 nominalParams nominalRef nominalDist).2 - (4012 / 1000 : ℝ)| < 1 / 1000 ∧
    |(-nominalParams.c * (nominalDist + nominalParams.b * nominalRef) / nominalParams.b) -
      (-22067 / 1000 : ℝ)| < 1 / 1000 ∧
    |(tauE2 nominalParams nominalRef nominalDist / 2) - (-351 / 1000 : ℝ)| < 1 / 1000 ∧
    |(Real.sqrt (4 * deltaE2 nominalParams nominalRef nominalDist -
      (tauE2 nominalParams nominalRef nominalDist) ^ 2) / 2) - (2549 / 1000 : ℝ)| < 1 / 1000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [equilibrium1_def, nominalParams, nominalDist]
    norm_num
  · simp only [equilibrium2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [tauE2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · have hval :
        4 * deltaE2 nominalParams nominalRef nominalDist -
          (tauE2 nominalParams nominalRef nominalDist) ^ 2 = 707462 / 27225 := by
      simp only [tauE2_def, deltaE2_def, nominalParams, nominalRef, nominalDist]
      norm_num
    rw [hval, abs_lt]
    constructor
    · have hlo : ((2548 / 500 : ℝ)) ^ 2 < 707462 / 27225 := by norm_num
      have hsq : (2548 / 500 : ℝ) < Real.sqrt (707462 / 27225) :=
        Real.lt_sqrt_of_sq_lt hlo
      linarith
    · have hhi : (707462 / 27225 : ℝ) < (2550 / 500) ^ 2 := by norm_num
      have hsq : Real.sqrt (707462 / 27225) < 2550 / 500 :=
        (Real.sqrt_lt' (by norm_num)).mpr hhi
      linarith

/-- Case 2 (`s = 1.5`, Eq. (33)): `E₁ = (-1/30, 0)`, `E₂ = (11, 331/495) ≈ (11.000, 0.669)`,
saddle eigenvalues `{3/10, -331/15}`, while `τ`, `δ`, and all eigenvalues remain identical to
the nominal `s = 0.25` system. -/
theorem scaledS_exact_analysis :
    let Ps := { nominalParams with s := 3 / 2 }
    equilibrium1 Ps nominalDist = (-1 / 30, 0) ∧
    equilibrium2 Ps nominalRef nominalDist = (11, 331 / 495) ∧
    |(equilibrium2 Ps nominalRef nominalDist).2 - (669 / 1000 : ℝ)| < 1 / 1000 ∧
    (∀ μ : ℂ,
      ((adaptivePIJacobian Ps nominalRef
        (equilibrium1 Ps nominalDist).1
        (equilibrium1 Ps nominalDist).2).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((3 / 10 : ℝ) : ℂ) ∨ μ = ((-331 / 15 : ℝ) : ℂ)) ∧
    tauE2 Ps nominalRef nominalDist = tauE2 nominalParams nominalRef nominalDist ∧
    deltaE2 Ps nominalRef nominalDist = deltaE2 nominalParams nominalRef nominalDist ∧
    (adaptivePIJacobian Ps nominalRef
      (equilibrium2 Ps nominalRef nominalDist).1
      (equilibrium2 Ps nominalRef nominalDist).2).IsHurwitzStable := by
  intro Ps
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Ps, equilibrium1_def, nominalParams, nominalDist]
    ext <;> norm_num
  · simp only [Ps, equilibrium2_def, nominalParams, nominalRef, nominalDist]
    ext <;> norm_num
  · simp only [Ps, equilibrium2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · intro μ
    rw [eigenvalues_E1 Ps (by norm_num [Ps, nominalParams])]
    simp only [Ps, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [Ps, tauE2_def, nominalParams]
  · simp only [Ps, deltaE2_def, nominalParams]
  · exact isHurwitzStable_adaptivePIJacobian_E2 Ps
      section4_params_valid.2.1.1 section4_params_valid.2.1.2 (by norm_num [nominalRef])
      (by norm_num [nominalDist])

/-- Case 3 (`b = 0.6`, Eq. (34)): `E₁ = (-1/60, 0) ≈ (-0.017, 0)`,
`E₂ = (11, 1322/165) ≈ (11.000, 8.012)`, `λ(E₁) = {3/5, -661/30} ≈ {0.6, -22.033}`,
`τ = -463/330`, `δ = 661/50`, `λ(E₂) ≈ -0.701 ± 3.568 i`, and `J(E₂)` is Hurwitz stable. -/
theorem scaledB_exact_analysis :
    let Pb := { nominalParams with b := 3 / 5 }
    equilibrium1 Pb nominalDist = (-1 / 60, 0) ∧
    equilibrium2 Pb nominalRef nominalDist = (11, 1322 / 165) ∧
    (∀ μ : ℂ,
      ((adaptivePIJacobian Pb nominalRef
        (equilibrium1 Pb nominalDist).1
        (equilibrium1 Pb nominalDist).2).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((3 / 5 : ℝ) : ℂ) ∨ μ = ((-661 / 30 : ℝ) : ℂ)) ∧
    tauE2 Pb nominalRef nominalDist = -463 / 330 ∧
    deltaE2 Pb nominalRef nominalDist = 661 / 50 ∧
    |(equilibrium1 Pb nominalDist).1 - (-17 / 1000 : ℝ)| < 1 / 1000 ∧
    |(equilibrium2 Pb nominalRef nominalDist).2 - (8012 / 1000 : ℝ)| < 1 / 1000 ∧
    |(-Pb.c * (nominalDist + Pb.b * nominalRef) / Pb.b) - (-22033 / 1000 : ℝ)| < 1 / 1000 ∧
    |(tauE2 Pb nominalRef nominalDist / 2) - (-701 / 1000 : ℝ)| < 1 / 1000 ∧
    |(Real.sqrt (4 * deltaE2 Pb nominalRef nominalDist -
      (tauE2 Pb nominalRef nominalDist) ^ 2) / 2) - (3568 / 1000 : ℝ)| < 1 / 1000 ∧
    (adaptivePIJacobian Pb nominalRef
      (equilibrium2 Pb nominalRef nominalDist).1
      (equilibrium2 Pb nominalRef nominalDist).2).IsHurwitzStable := by
  intro Pb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pb, equilibrium1_def, nominalParams, nominalDist]
    ext <;> norm_num
  · simp only [Pb, equilibrium2_def, nominalParams, nominalRef, nominalDist]
    ext <;> norm_num
  · intro μ
    rw [eigenvalues_E1 Pb (by norm_num [Pb, nominalParams])]
    simp only [Pb, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [Pb, tauE2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [Pb, deltaE2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [Pb, equilibrium1_def, nominalParams, nominalDist]
    norm_num
  · simp only [Pb, equilibrium2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [Pb, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [Pb, tauE2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · have hval :
        4 * deltaE2 Pb nominalRef nominalDist -
          (tauE2 Pb nominalRef nominalDist) ^ 2 = 5544263 / 108900 := by
      simp only [Pb, tauE2_def, deltaE2_def, nominalParams, nominalRef, nominalDist]
      norm_num
    rw [hval, abs_lt]
    constructor
    · have hlo : ((7134 / 1000 : ℝ)) ^ 2 < 5544263 / 108900 := by norm_num
      have hsq : (7134 / 1000 : ℝ) < Real.sqrt (5544263 / 108900) :=
        Real.lt_sqrt_of_sq_lt hlo
      linarith
    · have hhi : (5544263 / 108900 : ℝ) < (7138 / 1000) ^ 2 := by norm_num
      have hsq : Real.sqrt (5544263 / 108900) < 7138 / 1000 :=
        (Real.sqrt_lt' (by norm_num)).mpr hhi
      linarith
  · exact isHurwitzStable_adaptivePIJacobian_E2 Pb
      section4_params_valid.2.2.1.1 section4_params_valid.2.2.1.2 (by norm_num [nominalRef])
      (by norm_num [nominalDist])

/-- Case 4 (`c = 4`, Eq. (35)): `E₁ = (-1/30, 0)`, `E₂ = (11, 662/165)`,
`λ(E₁) = {3/10, -662/15} ≈ {0.300, -44.133}`, `τ = -116/165`, `δ = 331/25`,
`λ(E₂) ≈ -0.351 ± 3.622 i`, and `J(E₂)` is Hurwitz stable. -/
theorem scaledC_exact_analysis :
    let Pc := { nominalParams with c := 4 }
    equilibrium1 Pc nominalDist = (-1 / 30, 0) ∧
    equilibrium2 Pc nominalRef nominalDist = (11, 662 / 165) ∧
    (∀ μ : ℂ,
      ((adaptivePIJacobian Pc nominalRef
        (equilibrium1 Pc nominalDist).1
        (equilibrium1 Pc nominalDist).2).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((3 / 10 : ℝ) : ℂ) ∨ μ = ((-662 / 15 : ℝ) : ℂ)) ∧
    tauE2 Pc nominalRef nominalDist = -116 / 165 ∧
    deltaE2 Pc nominalRef nominalDist = 331 / 25 ∧
    |(-Pc.c * (nominalDist + Pc.b * nominalRef) / Pc.b) - (-44133 / 1000 : ℝ)| < 1 / 1000 ∧
    |(tauE2 Pc nominalRef nominalDist / 2) - (-351 / 1000 : ℝ)| < 1 / 1000 ∧
    |(Real.sqrt (4 * deltaE2 Pc nominalRef nominalDist -
      (tauE2 Pc nominalRef nominalDist) ^ 2) / 2) - (3622 / 1000 : ℝ)| < 1 / 1000 ∧
    (adaptivePIJacobian Pc nominalRef
      (equilibrium2 Pc nominalRef nominalDist).1
      (equilibrium2 Pc nominalRef nominalDist).2).IsHurwitzStable := by
  intro Pc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pc, equilibrium1_def, nominalParams, nominalDist]
    ext <;> norm_num
  · simp only [Pc, equilibrium2_def, nominalParams, nominalRef, nominalDist]
    ext <;> norm_num
  · intro μ
    rw [eigenvalues_E1 Pc (by norm_num [Pc, nominalParams])]
    simp only [Pc, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [Pc, tauE2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [Pc, deltaE2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [Pc, nominalParams, nominalRef, nominalDist]
    norm_num
  · simp only [Pc, tauE2_def, nominalParams, nominalRef, nominalDist]
    norm_num
  · have hval :
        4 * deltaE2 Pc nominalRef nominalDist -
          (tauE2 Pc nominalRef nominalDist) ^ 2 = 1428380 / 27225 := by
      simp only [Pc, tauE2_def, deltaE2_def, nominalParams, nominalRef, nominalDist]
      norm_num
    rw [hval, abs_lt]
    constructor
    · have hlo : ((3621 / 500 : ℝ)) ^ 2 < 1428380 / 27225 := by norm_num
      have hsq : (3621 / 500 : ℝ) < Real.sqrt (1428380 / 27225) :=
        Real.lt_sqrt_of_sq_lt hlo
      linarith
    · have hhi : (1428380 / 27225 : ℝ) < (3623 / 500) ^ 2 := by norm_num
      have hsq : Real.sqrt (1428380 / 27225) < 3623 / 500 :=
        (Real.sqrt_lt' (by norm_num)).mpr hhi
      linarith
  · exact isHurwitzStable_adaptivePIJacobian_E2 Pc
      section4_params_valid.2.2.2.1 section4_params_valid.2.2.2.2 (by norm_num [nominalRef])
      (by norm_num [nominalDist])

/-- Section 4 invariance and dynamical-compensation benchmarks on the positive orthant
`Ω₊ = (0, ∞) × (0, ∞)` for the nominal parameters `b = 0.3, c = 2, l = 0.7, s = 0.25`:
1. Scaling `s = 0.25 → 1.5` gives exact dynamical compensation `(y(t), (1/6) z(t))` for arbitrary
   time-varying inputs `(r(t), d(t))`.
2. Changing `b` from `1` to `0.3` fails $\mathbb{P}$-invariance on `(0, ∞)²`.
3. Changing `c` from `1` to `2` fails $\mathbb{P}$-invariance on `(0, ∞)²` in both the `(y, z)`
   output-`z` and `(z, y)` output-`y` formulations.
4. Under the Section 4 step benchmark `(r₀, d₀) = (11, 0.01) → (r₁, d₁) = (13.75, 5)` from steady
   state `E₂(r₀, d₀)`, neither `b = 0.3` vs `0.6` nor `c = 2` vs `4` can produce matching output
   trajectories `y₁ =ᶠ[𝓝 0] y₂`. -/
theorem section4_invariance_benchmarks :
    (∀ (r d y z : ℝ → ℝ),
      IsAdaptivePISol nominalParams r d y z →
      (y 0, z 0) = equilibrium2 nominalParams nominalRef nominalDist →
      IsAdaptivePISol { nominalParams with s := 3 / 2 } r d y (fun t ↦ (1 / 6 : ℝ) * z t) ∧
        (y 0, (1 / 6 : ℝ) * z 0) =
          equilibrium2 { nominalParams with s := 3 / 2 } nominalRef nominalDist) ∧
    (∀ (η : ℝ × ℝ → ℝ × ℝ) (η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      ¬ IsPEquivariantOn
        (adaptivePISystemB nominalParams.c nominalParams.l nominalParams.s nominalRef nominalDist)
        1 nominalParams.b (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) η η') ∧
    (∀ (η : ℝ × ℝ → ℝ × ℝ) (η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      ¬ IsPEquivariantOn
        (adaptivePISystemC_zOutput nominalParams.b nominalParams.l nominalParams.s
          nominalRef nominalDist)
        1 nominalParams.c (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) η η') ∧
    (∀ (η : ℝ × ℝ → ℝ × ℝ) (η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      ¬ IsPEquivariantOn
        (adaptivePISystemC_yOutput nominalParams.b nominalParams.l nominalParams.s
          nominalRef nominalDist)
        1 nominalParams.c (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) η η') ∧
    (∀ (y₁ z₁ y₂ z₂ : ℝ → ℝ),
      IsAdaptivePISol nominalParams (fun _ ↦ 55 / 4) (fun _ ↦ 5) y₁ z₁ →
      IsAdaptivePISol { nominalParams with b := 3 / 5 } (fun _ ↦ 55 / 4) (fun _ ↦ 5) y₂ z₂ →
      (y₁ 0, z₁ 0) = equilibrium2 nominalParams nominalRef nominalDist →
      (y₂ 0, z₂ 0) = equilibrium2 { nominalParams with b := 3 / 5 } nominalRef nominalDist →
      ¬ (y₁ =ᶠ[𝓝 (0 : ℝ)] y₂)) ∧
    (∀ (y₁ z₁ y₂ z₂ : ℝ → ℝ),
      IsAdaptivePISol ⟨3 / 10, 2, 7 / 10, 1 / 4⟩ (fun _ ↦ 55 / 4) (fun _ ↦ 5) y₁ z₁ →
      IsAdaptivePISol ⟨3 / 10, 4, 7 / 10, 1 / 4⟩ (fun _ ↦ 55 / 4) (fun _ ↦ 5) y₂ z₂ →
      (y₁ 0, z₁ 0) = equilibrium2 ⟨3 / 10, 2, 7 / 10, 1 / 4⟩ nominalRef nominalDist →
      (y₂ 0, z₂ 0) = equilibrium2 ⟨3 / 10, 4, 7 / 10, 1 / 4⟩ nominalRef nominalDist →
      ¬ (y₁ =ᶠ[𝓝 (0 : ℝ)] y₂)) := by
  have hpos_open : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hpos_ne : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).Nonempty :=
    ⟨(1, 1), ⟨zero_lt_one, zero_lt_one⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r d y z hsol hinit
    have h := adaptivePI_dynamicalCompensation_s_between nominalParams
      (by norm_num [nominalParams]) (by norm_num : (3 / 2 : ℝ) ≠ 0)
      (by norm_num [nominalRef]) (by norm_num [nominalParams]) hsol hinit
    have hratio : nominalParams.s / (3 / 2 : ℝ) = 1 / 6 := by norm_num [nominalParams]
    simpa only [hratio] using h
  · intro η η'
    exact not_isPEquivariant_b_of_nonempty nominalParams.c nominalParams.l nominalParams.s
      nominalRef nominalDist nominalParams.b (by norm_num [nominalParams])
      (by norm_num [nominalParams]) (by norm_num [nominalParams]) hpos_open hpos_ne
  · intro η η'
    exact not_isPEquivariant_c_zOutput_of_nonempty nominalParams.b nominalParams.l nominalParams.s
      nominalRef nominalDist nominalParams.c (by norm_num [nominalParams])
      (by norm_num [nominalParams]) (by norm_num [nominalParams])
      (by norm_num [nominalParams]) hpos_open hpos_ne
  · intro η η'
    exact not_isPEquivariant_c_yOutput_of_nonempty nominalParams.b nominalParams.l nominalParams.s
      nominalRef nominalDist nominalParams.c (by norm_num [nominalParams])
      (by norm_num [nominalParams]) hpos_open hpos_ne
  · intro y₁ z₁ y₂ z₂ h1 h2 hi1 hi2 hy_eq
    have heq := not_dynamicalCompensation_b_of_eq2 nominalParams (3 / 5) nominalRef nominalDist
      (55 / 4) 5 (by norm_num [nominalParams]) (by norm_num [nominalParams])
      (by norm_num [nominalParams]) (by norm_num [nominalRef]) (by norm_num [nominalRef])
      h1 h2 hi1 hi2 hy_eq
    norm_num [nominalParams] at heq
  · intro y₁ z₁ y₂ z₂ h1 h2 hi1 hi2 hy_eq
    have heq := not_dynamicalCompensation_c_of_eq2 (3 / 10) (7 / 10) (1 / 4) 2 4
      nominalRef nominalDist (55 / 4) 5 (by norm_num) (by norm_num [nominalRef])
      (by norm_num) (by norm_num [nominalRef, nominalDist])
      (by norm_num [nominalRef]) (by norm_num [nominalRef])
      h1 h2 hi1 hi2 hy_eq
    norm_num at heq

end Papers.arxiv_2303_10996
