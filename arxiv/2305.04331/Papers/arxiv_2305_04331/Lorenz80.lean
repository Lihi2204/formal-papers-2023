module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, Kaushik
   Srinivasan, and James C. McWilliams, "The High-Frequency and Rare Events Barriers to Neural
   Closures of Atmospheric Dynamics", arXiv:2305.04331 (v3), https://arxiv.org/abs/2305.04331.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Nine-Dimensional Lorenz 1980 Model, Flow Well-Posedness, and Two-Lobe Symmetry

This module formalizes the nine-dimensional 1980 Lorenz atmospheric primitive-equation truncation
studied in Mickaël D. Chekroun, Honghu Liu, Kaushik Srinivasan, and James C. McWilliams,
*The High-Frequency and Rare Events Barriers to Neural Closures of Atmospheric Dynamics*
(`arXiv:2305.04331v3`), together with its autonomous flow theory, structural rotational advection
orthogonality, two-lobe involution symmetry, Hadley-subspace invariance, and unforced Klein-four
symmetry.

## Main declarations

* `Papers.arxiv_2305_04331.nextMode`, `Papers.arxiv_2305_04331.prevMode`: cyclic triad index
  shifts on `Fin 3` realizing the three ordered mode triples `(0, 1, 2)`, `(1, 2, 0)`, and
  `(2, 0, 1)`.
* `Papers.arxiv_2305_04331.L80Params`, `Papers.arxiv_2305_04331.L80Params.HasPosWavenumbers`,
  `Papers.arxiv_2305_04331.L80Params.IsModeOneSymmetric`: physical parameter record for the Lorenz
  1980 system, positive modal wavenumber predicate, and mode-1 symmetric orography/forcing
  predicate.
* `Papers.arxiv_2305_04331.hlfForcingF1`, `Papers.arxiv_2305_04331.slowChaosForcingF1`,
  `Papers.arxiv_2305_04331.benchmarkL80Params`: exact rational forcing amplitudes for the
  high-low frequency (`F₁ = 0.3027`) and slow chaotic (`F₁ = 6.97 × 10⁻²`) regimes and a concrete
  non-degenerate Lorenz 1980 parameter instantiation satisfying `∑ i, a i * b i = 0`.
* `Papers.arxiv_2305_04331.l80RhsX`, `Papers.arxiv_2305_04331.l80RhsY`,
  `Papers.arxiv_2305_04331.l80RhsZ`, `Papers.arxiv_2305_04331.l80VecX`,
  `Papers.arxiv_2305_04331.l80VecY`, `Papers.arxiv_2305_04331.l80VecZ`: exact modal right-hand
  sides and wavenumber-divided vector-field components of the Lorenz 1980 ODEs.
* `Papers.arxiv_2305_04331.L80PhaseSpace`, `Papers.arxiv_2305_04331.mkPhase`,
  `Papers.arxiv_2305_04331.phaseX`, `Papers.arxiv_2305_04331.phaseY`,
  `Papers.arxiv_2305_04331.phaseZ`, `Papers.arxiv_2305_04331.l80VectorField`,
  `Papers.arxiv_2305_04331.contDiff_l80VectorField`: nine-dimensional Euclidean `L²` phase space,
  smoothness (`C^∞`) of the autonomous vector field, and component projections.
* `Papers.arxiv_2305_04331.IsL80Solution`,
  `Papers.arxiv_2305_04331.isL80Solution_iff_hasDerivAt_l80VectorField`,
  `Papers.arxiv_2305_04331.exists_maximal_l80IntegralCurve`,
  `Papers.arxiv_2305_04331.eqOn_Ici_of_isL80Solution`: unweighted modal ODE solution predicate,
  equivalence with nine-dimensional integral curves under nonvanishing wavenumbers, maximal
  open-interval flow existence and uniqueness with compact escape, and forward uniqueness on
  `[0, ∞)`.
* `Papers.arxiv_2305_04331.sum_rotationalSelfAdvection_eq_zero`,
  `Papers.arxiv_2305_04331.sum_heightRotationalAdvection_eq_zero`: universal cancellation of the
  rotational self-advection quadratic forms in the streamfunction and height equations.
* `Papers.arxiv_2305_04331.lobeInvolution`, `Papers.arxiv_2305_04331.l80Involution`,
  `Papers.arxiv_2305_04331.l80VectorField_l80Involution`,
  `Papers.arxiv_2305_04331.IsL80Solution.lobeInvolution`,
  `Papers.arxiv_2305_04331.IsHadleyModeOne`, `Papers.arxiv_2305_04331.IsHadleyState`,
  `Papers.arxiv_2305_04331.modeTwoInvolution`,
  `Papers.arxiv_2305_04331.modeThreeInvolution`: linear isometric two-lobe involution
  `(u₀, u₁, u₂) ↦ (u₀, -u₁, -u₂)`, equivariance under mode-1 symmetric orography and forcing,
  invariance of the mode-1 Hadley subspace, full Klein-four equivariance when `h = 0` and `F = 0`,
  and symmetry-breaking sharpness under nonzero `F₁`.

## Source correspondence

* `L80_arXiv_v3.tex`:
  * Section II (`\label{Sec_sensitivity}`), Eq. (1) (`\label{Eq_L9D}`) and Eq. (6)
    (`\label{Eq_low-passNN}`): cyclic mode triples (`nextMode`, `prevMode`), parameters
    (`L80Params`), unweighted right-hand sides (`l80RhsX`, `l80RhsY`, `l80RhsZ`), divided
    autonomous vector field (`l80VectorField`), ODE solutions (`IsL80Solution`), smoothness
    (`contDiff_l80VectorField`), maximal flow existence (`exists_maximal_l80IntegralCurve`), and
    forward uniqueness (`eqOn_Ici_of_isL80Solution`).
  * Sections II–IV (`\label{Sec_sensitivity}`, `\label{Sec_slow_erg}`, `\label{Sec_highfreq}`),
    Fig. 4 (`\label{Fig_sojourn}`), Fig. 7 (`\label{Fig_timeseries}`), and Appendix A
    (`\label{Sect_Appendix_HLF}`): forcing regimes `hlfForcingF1` (`F₁ = 0.3027`) and
    `slowChaosForcingF1` (`F₁ = 6.97 × 10⁻²`), `benchmarkL80Params`, and exact two-lobe attractor
    symmetry (`lobeInvolution`, `l80Involution`, `IsL80Solution.lobeInvolution`).
-/

@[expose] public section

open Filter Function Set Topology
open scoped ContDiff

namespace Papers.arxiv_2305_04331

/-! ### 1. Cyclic Triad Indices on `Fin 3` -/

/-- Next modal index in the cyclic triad order `(0, 1, 2) ↦ (1, 2, 0)` on `Fin 3`. -/
def nextMode (i : Fin 3) : Fin 3 := i + 1

/-- Previous modal index in the cyclic triad order `(0, 1, 2) ↦ (2, 0, 1)` on `Fin 3`. -/
def prevMode (i : Fin 3) : Fin 3 := i + 2

/-- Definitional unfolding of `nextMode`. -/
theorem nextMode_def (i : Fin 3) : nextMode i = i + 1 := rfl

/-- Definitional unfolding of `prevMode`. -/
theorem prevMode_def (i : Fin 3) : prevMode i = i + 2 := rfl

@[simp, grind =] theorem nextMode_zero : nextMode 0 = 1 := rfl
@[simp, grind =] theorem nextMode_one : nextMode 1 = 2 := rfl
@[simp, grind =] theorem nextMode_two : nextMode 2 = 0 := rfl

@[simp, grind =] theorem prevMode_zero : prevMode 0 = 2 := rfl
@[simp, grind =] theorem prevMode_one : prevMode 1 = 0 := rfl
@[simp, grind =] theorem prevMode_two : prevMode 2 = 1 := rfl

@[simp, grind =]
theorem nextMode_prevMode (i : Fin 3) : nextMode (prevMode i) = i := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem prevMode_nextMode (i : Fin 3) : prevMode (nextMode i) = i := by
  fin_cases i <;> rfl

/-- `nextMode` is a bijection on the three Lorenz Fourier modes. -/
theorem bijective_nextMode : Function.Bijective nextMode :=
  ⟨Function.LeftInverse.injective prevMode_nextMode,
    Function.RightInverse.surjective nextMode_prevMode⟩

/-- `prevMode` is a bijection on the three Lorenz Fourier modes. -/
theorem bijective_prevMode : Function.Bijective prevMode :=
  ⟨Function.LeftInverse.injective nextMode_prevMode,
    Function.RightInverse.surjective prevMode_nextMode⟩

/-! ### 2. Lorenz 1980 Parameters, Forcing Regimes, and Concrete Benchmark Instantiation -/

/-- Physical parameters `(a, b, h, F, c, ν₀, g₀, κ₀)` of the nine-dimensional Lorenz 1980
atmospheric primitive-equation truncation across three low-wavenumber Fourier modes. -/
@[ext]
structure L80Params where
  /-- Squared horizontal modal wavenumber factors `a = (a₁, a₂, a₃)`. -/
  a : EuclideanSpace ℝ (Fin 3)
  /-- Nonlinear triad interaction coefficients `b = (b₁, b₂, b₃)`. -/
  b : EuclideanSpace ℝ (Fin 3)
  /-- Orographic height amplitudes `h = (h₁, h₂, h₃)`. -/
  h : EuclideanSpace ℝ (Fin 3)
  /-- External thermal/height forcing amplitudes `F = (F₁, F₂, F₃)`. -/
  F : EuclideanSpace ℝ (Fin 3)
  /-- Rotational (Coriolis) coupling coefficient `c`. -/
  c : ℝ
  /-- Viscous momentum damping coefficient `ν₀`. -/
  nu0 : ℝ
  /-- Gravitational / static-stability coefficient `g₀`. -/
  g0 : ℝ
  /-- Newtonian thermal / height damping coefficient `κ₀`. -/
  kappa0 : ℝ

/-- Strict positivity of all three modal wavenumber factors `aᵢ > 0`. -/
def L80Params.HasPosWavenumbers (p : L80Params) : Prop :=
  ∀ i : Fin 3, 0 < p.a i

/-- Definitional unfolding of `L80Params.HasPosWavenumbers`. -/
theorem L80Params.hasPosWavenumbers_def (p : L80Params) :
    p.HasPosWavenumbers = ∀ i : Fin 3, 0 < p.a i := rfl

@[simp, grind =]
theorem L80Params.hasPosWavenumbers_iff (p : L80Params) :
    p.HasPosWavenumbers ↔ ∀ i : Fin 3, 0 < p.a i := Iff.rfl

/-- Positive modal wavenumbers are everywhere nonzero, permitting division of the `x` and `y`
equations by `aᵢ`. -/
theorem L80Params.HasPosWavenumbers.a_ne_zero {p : L80Params} (hp : p.HasPosWavenumbers)
    (i : Fin 3) : p.a i ≠ 0 :=
  (hp i).ne'

/-- Mode-1 symmetry of the inhomogeneous terms: both orography `h` and external forcing `F`
vanish on the second and third modes (`i = 1, 2`), while `h 0` and `F 0` may be arbitrary. -/
def L80Params.IsModeOneSymmetric (p : L80Params) : Prop :=
  p.h 1 = 0 ∧ p.h 2 = 0 ∧ p.F 1 = 0 ∧ p.F 2 = 0

/-- Definitional unfolding of `L80Params.IsModeOneSymmetric`. -/
theorem L80Params.isModeOneSymmetric_def (p : L80Params) :
    p.IsModeOneSymmetric = (p.h 1 = 0 ∧ p.h 2 = 0 ∧ p.F 1 = 0 ∧ p.F 2 = 0) := rfl

@[simp, grind =]
theorem L80Params.isModeOneSymmetric_iff (p : L80Params) :
    p.IsModeOneSymmetric ↔ p.h 1 = 0 ∧ p.h 2 = 0 ∧ p.F 1 = 0 ∧ p.F 2 = 0 := Iff.rfl

/-- Mode-1 forcing amplitude `F₁ = 0.3027` generating the multiscale high-low frequency (HLF)
regime with spontaneous inertia-gravity wave bursts and exponential lobe sojourn tails. -/
noncomputable def hlfForcingF1 : ℝ := 3027 / 10000

/-- Definitional unfolding of `hlfForcingF1`. -/
theorem hlfForcingF1_def : hlfForcingF1 = 3027 / 10000 := rfl

/-- The high-low frequency forcing amplitude `hlfForcingF1` is strictly positive. -/
theorem hlfForcingF1_pos : 0 < hlfForcingF1 := by
  rw [hlfForcingF1_def]; norm_num

/-- Mode-1 forcing amplitude `F₁ = 6.97 × 10⁻²` generating the slow chaotic regime devoid of
high-frequency inertia-gravity wave oscillations. -/
noncomputable def slowChaosForcingF1 : ℝ := 697 / 10000

/-- Definitional unfolding of `slowChaosForcingF1`. -/
theorem slowChaosForcingF1_def : slowChaosForcingF1 = 697 / 10000 := rfl

/-- The slow-chaos forcing amplitude `slowChaosForcingF1` is strictly positive. -/
theorem slowChaosForcingF1_pos : 0 < slowChaosForcingF1 := by
  rw [slowChaosForcingF1_def]; norm_num

/-- The slow-chaos forcing amplitude is strictly smaller than the HLF forcing amplitude. -/
theorem slowChaosForcingF1_lt_hlfForcingF1 : slowChaosForcingF1 < hlfForcingF1 := by
  rw [slowChaosForcingF1_def, hlfForcingF1_def]; norm_num

/-- Concrete non-degenerate Lorenz 1980 parameter set in the HLF forcing regime with positive
wavenumbers `a = (1, 1, 3)`, energy-conserving triad weights `b = (0, 1, -1/3)`, mode-1 orography
`h = (-1, 0, 0)`, mode-1 forcing `F = (0.3027, 0, 0)`, and positive rotation/dissipation. -/
noncomputable def benchmarkL80Params : L80Params where
  a := WithLp.toLp 2 ![1, 1, 3]
  b := WithLp.toLp 2 ![0, 1, -1 / 3]
  h := WithLp.toLp 2 ![-1, 0, 0]
  F := WithLp.toLp 2 ![hlfForcingF1, 0, 0]
  c := 1
  nu0 := 1 / 10
  g0 := 1
  kappa0 := 1 / 10

@[simp, grind =] theorem benchmarkL80Params_a : benchmarkL80Params.a = WithLp.toLp 2 ![1, 1, 3] :=
  rfl
@[simp, grind =]
theorem benchmarkL80Params_b : benchmarkL80Params.b = WithLp.toLp 2 ![0, 1, -1 / 3] := rfl
@[simp, grind =]
theorem benchmarkL80Params_h : benchmarkL80Params.h = WithLp.toLp 2 ![-1, 0, 0] := rfl
@[simp, grind =]
theorem benchmarkL80Params_F : benchmarkL80Params.F = WithLp.toLp 2 ![hlfForcingF1, 0, 0] := rfl
@[simp, grind =] theorem benchmarkL80Params_c : benchmarkL80Params.c = 1 := rfl
@[simp, grind =] theorem benchmarkL80Params_nu0 : benchmarkL80Params.nu0 = 1 / 10 := rfl
@[simp, grind =] theorem benchmarkL80Params_g0 : benchmarkL80Params.g0 = 1 := rfl
@[simp, grind =] theorem benchmarkL80Params_kappa0 : benchmarkL80Params.kappa0 = 1 / 10 := rfl

/-- `benchmarkL80Params` has strictly positive modal wavenumbers. -/
theorem hasPosWavenumbers_benchmarkL80Params : benchmarkL80Params.HasPosWavenumbers := by
  intro i; fin_cases i <;> simp

/-- `benchmarkL80Params` satisfies mode-1 orography and forcing symmetry. -/
theorem isModeOneSymmetric_benchmarkL80Params : benchmarkL80Params.IsModeOneSymmetric := by
  simp

/-- `benchmarkL80Params` satisfies the Lorenz triad conservation relation `∑ᵢ aᵢ bᵢ = 0`. -/
theorem sum_a_mul_b_benchmarkL80Params :
    ∑ i : Fin 3, benchmarkL80Params.a i * benchmarkL80Params.b i = 0 := by
  rw [Fin.sum_univ_three]; simp; norm_num

/-- `benchmarkL80Params` has nonvanishing Coriolis coupling `c ≠ 0`. -/
theorem c_ne_zero_benchmarkL80Params : benchmarkL80Params.c ≠ 0 := by simp

/-- `benchmarkL80Params` has strictly positive viscous damping `ν₀ > 0`. -/
theorem nu0_pos_benchmarkL80Params : 0 < benchmarkL80Params.nu0 := by simp

/-- `benchmarkL80Params` has strictly positive gravitational parameter `g₀ > 0`. -/
theorem g0_pos_benchmarkL80Params : 0 < benchmarkL80Params.g0 := by simp

/-- `benchmarkL80Params` has strictly positive thermal damping `κ₀ > 0`. -/
theorem kappa0_pos_benchmarkL80Params : 0 < benchmarkL80Params.kappa0 := by simp

/-! ### 3. Lorenz 1980 Modal Right-Hand Sides, 9D Phase Space, Smoothness, and ODE Flow -/

/-- Unweighted right-hand side of the divergent velocity equation `aᵢ dxᵢ/dt = l80RhsXᵢ(x, y, z)`
in the Lorenz 1980 system. -/
noncomputable def l80RhsX (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    -p.nu0 * (p.a i) ^ 2 * x i -
      p.c * (p.a i - p.a (prevMode i)) * x (nextMode i) * y (prevMode i) +
      p.c * (p.a i - p.a (nextMode i)) * y (nextMode i) * x (prevMode i) +
      p.a i * p.b i * x (nextMode i) * x (prevMode i) -
      2 * p.c ^ 2 * y (nextMode i) * y (prevMode i) +
      p.a i * (y i - z i)

/-- Definitional unfolding of `l80RhsX`. -/
theorem l80RhsX_def (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) :
    l80RhsX p x y z = WithLp.toLp 2 fun i ↦
      -p.nu0 * (p.a i) ^ 2 * x i -
        p.c * (p.a i - p.a (prevMode i)) * x (nextMode i) * y (prevMode i) +
        p.c * (p.a i - p.a (nextMode i)) * y (nextMode i) * x (prevMode i) +
        p.a i * p.b i * x (nextMode i) * x (prevMode i) -
        2 * p.c ^ 2 * y (nextMode i) * y (prevMode i) +
        p.a i * (y i - z i) := rfl

@[simp, grind =]
theorem l80RhsX_apply (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    l80RhsX p x y z i =
      -p.nu0 * (p.a i) ^ 2 * x i -
        p.c * (p.a i - p.a (prevMode i)) * x (nextMode i) * y (prevMode i) +
        p.c * (p.a i - p.a (nextMode i)) * y (nextMode i) * x (prevMode i) +
        p.a i * p.b i * x (nextMode i) * x (prevMode i) -
        2 * p.c ^ 2 * y (nextMode i) * y (prevMode i) +
        p.a i * (y i - z i) := rfl

/-- Unweighted right-hand side of the rotational streamfunction equation
`aᵢ dyᵢ/dt = l80RhsYᵢ(x, y)` in the Lorenz 1980 system. -/
noncomputable def l80RhsY (p : L80Params) (x y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    -p.a (prevMode i) * p.b (prevMode i) * x (nextMode i) * y (prevMode i) -
      p.a (nextMode i) * p.b (nextMode i) * y (nextMode i) * x (prevMode i) +
      p.c * (p.a (prevMode i) - p.a (nextMode i)) * y (nextMode i) * y (prevMode i) -
      p.a i * x i -
      p.nu0 * (p.a i) ^ 2 * y i

/-- Definitional unfolding of `l80RhsY`. -/
theorem l80RhsY_def (p : L80Params) (x y : EuclideanSpace ℝ (Fin 3)) :
    l80RhsY p x y = WithLp.toLp 2 fun i ↦
      -p.a (prevMode i) * p.b (prevMode i) * x (nextMode i) * y (prevMode i) -
        p.a (nextMode i) * p.b (nextMode i) * y (nextMode i) * x (prevMode i) +
        p.c * (p.a (prevMode i) - p.a (nextMode i)) * y (nextMode i) * y (prevMode i) -
        p.a i * x i -
        p.nu0 * (p.a i) ^ 2 * y i := rfl

@[simp, grind =]
theorem l80RhsY_apply (p : L80Params) (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    l80RhsY p x y i =
      -p.a (prevMode i) * p.b (prevMode i) * x (nextMode i) * y (prevMode i) -
        p.a (nextMode i) * p.b (nextMode i) * y (nextMode i) * x (prevMode i) +
        p.c * (p.a (prevMode i) - p.a (nextMode i)) * y (nextMode i) * y (prevMode i) -
        p.a i * x i -
        p.nu0 * (p.a i) ^ 2 * y i := rfl

/-- Right-hand side of the free-surface / thermal height equation `dzᵢ/dt = l80RhsZᵢ(x, y, z)`
in the Lorenz 1980 system. -/
noncomputable def l80RhsZ (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    p.g0 * p.a i * x i -
      p.b (prevMode i) * x (nextMode i) * (z (prevMode i) - p.h (prevMode i)) -
      p.b (nextMode i) * (z (nextMode i) - p.h (nextMode i)) * x (prevMode i) +
      p.c * y (nextMode i) * (z (prevMode i) - p.h (prevMode i)) -
      p.c * (z (nextMode i) - p.h (nextMode i)) * y (prevMode i) -
      p.kappa0 * p.a i * z i +
      p.F i

/-- Definitional unfolding of `l80RhsZ`. -/
theorem l80RhsZ_def (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) :
    l80RhsZ p x y z = WithLp.toLp 2 fun i ↦
      p.g0 * p.a i * x i -
        p.b (prevMode i) * x (nextMode i) * (z (prevMode i) - p.h (prevMode i)) -
        p.b (nextMode i) * (z (nextMode i) - p.h (nextMode i)) * x (prevMode i) +
        p.c * y (nextMode i) * (z (prevMode i) - p.h (prevMode i)) -
        p.c * (z (nextMode i) - p.h (nextMode i)) * y (prevMode i) -
        p.kappa0 * p.a i * z i +
        p.F i := rfl

@[simp, grind =]
theorem l80RhsZ_apply (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    l80RhsZ p x y z i =
      p.g0 * p.a i * x i -
        p.b (prevMode i) * x (nextMode i) * (z (prevMode i) - p.h (prevMode i)) -
        p.b (nextMode i) * (z (nextMode i) - p.h (nextMode i)) * x (prevMode i) +
        p.c * y (nextMode i) * (z (prevMode i) - p.h (prevMode i)) -
        p.c * (z (nextMode i) - p.h (nextMode i)) * y (prevMode i) -
        p.kappa0 * p.a i * z i +
        p.F i := rfl

/-- Wavenumber-divided `x`-component `aᵢ⁻¹ l80RhsXᵢ(x, y, z)` of the autonomous Lorenz 1980
vector field. -/
noncomputable def l80VecX (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (p.a i)⁻¹ * l80RhsX p x y z i

/-- Definitional unfolding of `l80VecX`. -/
theorem l80VecX_def (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) :
    l80VecX p x y z = WithLp.toLp 2 fun i ↦ (p.a i)⁻¹ * l80RhsX p x y z i := rfl

@[simp, grind =]
theorem l80VecX_apply (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    l80VecX p x y z i = (p.a i)⁻¹ * l80RhsX p x y z i := rfl

/-- Wavenumber-divided `y`-component `aᵢ⁻¹ l80RhsYᵢ(x, y)` of the autonomous Lorenz 1980
vector field. -/
noncomputable def l80VecY (p : L80Params) (x y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (p.a i)⁻¹ * l80RhsY p x y i

/-- Definitional unfolding of `l80VecY`. -/
theorem l80VecY_def (p : L80Params) (x y : EuclideanSpace ℝ (Fin 3)) :
    l80VecY p x y = WithLp.toLp 2 fun i ↦ (p.a i)⁻¹ * l80RhsY p x y i := rfl

@[simp, grind =]
theorem l80VecY_apply (p : L80Params) (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    l80VecY p x y i = (p.a i)⁻¹ * l80RhsY p x y i := rfl

/-- `z`-component `l80RhsZ(x, y, z)` of the autonomous Lorenz 1980 vector field. -/
noncomputable def l80VecZ (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  l80RhsZ p x y z

/-- Definitional unfolding of `l80VecZ`. -/
theorem l80VecZ_def (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) :
    l80VecZ p x y z = l80RhsZ p x y z := rfl

@[simp, grind =]
theorem l80VecZ_apply (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    l80VecZ p x y z i = l80RhsZ p x y z i := rfl

/-- Nine-dimensional Euclidean `L²` phase space `ℝ³ ×_2 (ℝ³ ×_2 ℝ³)` carrying state triples
`(x, y, z)` of the Lorenz 1980 model. -/
abbrev L80PhaseSpace : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin 3) × WithLp 2 (EuclideanSpace ℝ (Fin 3) ×
    EuclideanSpace ℝ (Fin 3)))

/-- Bundles modal vectors `(x, y, z)` into a nine-dimensional phase-space point. -/
def mkPhase (x y z : EuclideanSpace ℝ (Fin 3)) : L80PhaseSpace :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (y, z))

/-- Extracts the divergent velocity component `x ∈ ℝ³` from a phase-space state. -/
def phaseX (u : L80PhaseSpace) : EuclideanSpace ℝ (Fin 3) := (WithLp.ofLp u).1

/-- Extracts the rotational streamfunction component `y ∈ ℝ³` from a phase-space state. -/
def phaseY (u : L80PhaseSpace) : EuclideanSpace ℝ (Fin 3) := (WithLp.ofLp (WithLp.ofLp u).2).1

/-- Extracts the height component `z ∈ ℝ³` from a phase-space state. -/
def phaseZ (u : L80PhaseSpace) : EuclideanSpace ℝ (Fin 3) := (WithLp.ofLp (WithLp.ofLp u).2).2

/-- Definitional unfolding of `mkPhase`. -/
theorem mkPhase_def (x y z : EuclideanSpace ℝ (Fin 3)) :
    mkPhase x y z = WithLp.toLp 2 (x, WithLp.toLp 2 (y, z)) := rfl

/-- Definitional unfolding of `phaseX`. -/
theorem phaseX_def (u : L80PhaseSpace) : phaseX u = (WithLp.ofLp u).1 := rfl

/-- Definitional unfolding of `phaseY`. -/
theorem phaseY_def (u : L80PhaseSpace) : phaseY u = (WithLp.ofLp (WithLp.ofLp u).2).1 := rfl

/-- Definitional unfolding of `phaseZ`. -/
theorem phaseZ_def (u : L80PhaseSpace) : phaseZ u = (WithLp.ofLp (WithLp.ofLp u).2).2 := rfl

@[simp, grind =] theorem phaseX_mkPhase (x y z : EuclideanSpace ℝ (Fin 3)) :
    phaseX (mkPhase x y z) = x := rfl
@[simp, grind =] theorem phaseY_mkPhase (x y z : EuclideanSpace ℝ (Fin 3)) :
    phaseY (mkPhase x y z) = y := rfl
@[simp, grind =] theorem phaseZ_mkPhase (x y z : EuclideanSpace ℝ (Fin 3)) :
    phaseZ (mkPhase x y z) = z := rfl
@[simp, grind =] theorem mkPhase_phase (u : L80PhaseSpace) :
    mkPhase (phaseX u) (phaseY u) (phaseZ u) = u := rfl

/-- Extensionality of `L80PhaseSpace` states across `(phaseX, phaseY, phaseZ)`. -/
theorem phase_ext {u v : L80PhaseSpace} (hx : phaseX u = phaseX v) (hy : phaseY u = phaseY v)
    (hz : phaseZ u = phaseZ v) : u = v := by
  rw [← mkPhase_phase u, ← mkPhase_phase v, hx, hy, hz]

@[simp, grind =]
theorem mkPhase_inj {x₁ y₁ z₁ x₂ y₂ z₂ : EuclideanSpace ℝ (Fin 3)} :
    mkPhase x₁ y₁ z₁ = mkPhase x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg phaseX h, by simpa using congrArg phaseY h,
    by simpa using congrArg phaseZ h⟩, fun ⟨hx, hy, hz⟩ ↦ by rw [hx, hy, hz]⟩

@[simp, grind =] theorem phaseX_zero : phaseX 0 = 0 := rfl
@[simp, grind =] theorem phaseY_zero : phaseY 0 = 0 := rfl
@[simp, grind =] theorem phaseZ_zero : phaseZ 0 = 0 := rfl
@[simp, grind =] theorem mkPhase_zero : mkPhase 0 0 0 = 0 := rfl

@[simp, grind =] theorem phaseX_add (u v : L80PhaseSpace) : phaseX (u + v) = phaseX u + phaseX v :=
  rfl
@[simp, grind =] theorem phaseY_add (u v : L80PhaseSpace) : phaseY (u + v) = phaseY u + phaseY v :=
  rfl
@[simp, grind =] theorem phaseZ_add (u v : L80PhaseSpace) : phaseZ (u + v) = phaseZ u + phaseZ v :=
  rfl
@[simp, grind =]
theorem mkPhase_add (x₁ y₁ z₁ x₂ y₂ z₂ : EuclideanSpace ℝ (Fin 3)) :
    mkPhase (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) = mkPhase x₁ y₁ z₁ + mkPhase x₂ y₂ z₂ := rfl

@[simp, grind =] theorem phaseX_neg (u : L80PhaseSpace) : phaseX (-u) = -phaseX u := rfl
@[simp, grind =] theorem phaseY_neg (u : L80PhaseSpace) : phaseY (-u) = -phaseY u := rfl
@[simp, grind =] theorem phaseZ_neg (u : L80PhaseSpace) : phaseZ (-u) = -phaseZ u := rfl
@[simp, grind =] theorem mkPhase_neg (x y z : EuclideanSpace ℝ (Fin 3)) :
    mkPhase (-x) (-y) (-z) = -mkPhase x y z := rfl

@[simp, grind =] theorem phaseX_sub (u v : L80PhaseSpace) : phaseX (u - v) = phaseX u - phaseX v :=
  rfl
@[simp, grind =] theorem phaseY_sub (u v : L80PhaseSpace) : phaseY (u - v) = phaseY u - phaseY v :=
  rfl
@[simp, grind =] theorem phaseZ_sub (u v : L80PhaseSpace) : phaseZ (u - v) = phaseZ u - phaseZ v :=
  rfl

@[simp, grind =] theorem phaseX_smul (r : ℝ) (u : L80PhaseSpace) :
    phaseX (r • u) = r • phaseX u := rfl
@[simp, grind =] theorem phaseY_smul (r : ℝ) (u : L80PhaseSpace) :
    phaseY (r • u) = r • phaseY u := rfl
@[simp, grind =] theorem phaseZ_smul (r : ℝ) (u : L80PhaseSpace) :
    phaseZ (r • u) = r • phaseZ u := rfl

/-- Euclidean `L²` norm-squared decomposition on `L80PhaseSpace`. -/
theorem norm_phase_sq (u : L80PhaseSpace) :
    ‖u‖ ^ 2 = ‖phaseX u‖ ^ 2 + ‖phaseY u‖ ^ 2 + ‖phaseZ u‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  dsimp only [phaseX, phaseY, phaseZ, WithLp.fst, WithLp.snd]
  ring

/-- Euclidean `L²` norm-squared of `mkPhase x y z`. -/
theorem norm_mkPhase_sq (x y z : EuclideanSpace ℝ (Fin 3)) :
    ‖mkPhase x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  simpa using norm_phase_sq (mkPhase x y z)

/-- Autonomous nine-dimensional vector field of the Lorenz 1980 system on `L80PhaseSpace`. -/
noncomputable def l80VectorField (p : L80Params) (u : L80PhaseSpace) : L80PhaseSpace :=
  mkPhase (l80VecX p (phaseX u) (phaseY u) (phaseZ u))
    (l80VecY p (phaseX u) (phaseY u))
    (l80VecZ p (phaseX u) (phaseY u) (phaseZ u))

/-- Definitional unfolding of `l80VectorField`. -/
theorem l80VectorField_def (p : L80Params) (u : L80PhaseSpace) :
    l80VectorField p u = mkPhase (l80VecX p (phaseX u) (phaseY u) (phaseZ u))
      (l80VecY p (phaseX u) (phaseY u))
      (l80VecZ p (phaseX u) (phaseY u) (phaseZ u)) := rfl

@[simp, grind =]
theorem phaseX_l80VectorField (p : L80Params) (u : L80PhaseSpace) :
    phaseX (l80VectorField p u) = l80VecX p (phaseX u) (phaseY u) (phaseZ u) := rfl

@[simp, grind =]
theorem phaseY_l80VectorField (p : L80Params) (u : L80PhaseSpace) :
    phaseY (l80VectorField p u) = l80VecY p (phaseX u) (phaseY u) := rfl

@[simp, grind =]
theorem phaseZ_l80VectorField (p : L80Params) (u : L80PhaseSpace) :
    phaseZ (l80VectorField p u) = l80VecZ p (phaseX u) (phaseY u) (phaseZ u) := rfl

@[simp, grind =]
theorem l80VectorField_mkPhase (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) :
    l80VectorField p (mkPhase x y z) =
      mkPhase (l80VecX p x y z) (l80VecY p x y) (l80VecZ p x y z) := rfl

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

private noncomputable def phaseXCLM : L80PhaseSpace →L[ℝ] E3 :=
  (ContinuousLinearMap.fst ℝ E3 (WithLp 2 (E3 × E3))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 (WithLp 2 (E3 × E3))).toContinuousLinearMap

private noncomputable def phaseYCLM : L80PhaseSpace →L[ℝ] E3 :=
  (ContinuousLinearMap.fst ℝ E3 E3).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ E3 (WithLp 2 (E3 × E3))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E3 (WithLp 2 (E3 × E3))).toContinuousLinearMap))

private noncomputable def phaseZCLM : L80PhaseSpace →L[ℝ] E3 :=
  (ContinuousLinearMap.snd ℝ E3 E3).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ E3 (WithLp 2 (E3 × E3))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E3 (WithLp 2 (E3 × E3))).toContinuousLinearMap))

private noncomputable def toLpFin3CLM : (Fin 3 → ℝ) →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap

private noncomputable def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (β := fun _ : Fin 3 ↦ ℝ) i

private lemma contDiff_coord_e3 (i : Fin 3) : ContDiff ℝ ⊤ (fun v : E3 ↦ v i) :=
  (coordCLM i).contDiff

private lemma contDiff_toLp_fin3 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : Fin 3 → α → ℝ} (hf : ∀ i, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun a ↦ (WithLp.toLp 2 (fun i ↦ f i a) : E3)) :=
  toLpFin3CLM.contDiff.comp (contDiff_pi.mpr hf)

private lemma contDiff_mkPhase {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {fx fy fz : α → E3} (hx : ContDiff ℝ ⊤ fx) (hy : ContDiff ℝ ⊤ fy) (hz : ContDiff ℝ ⊤ fz) :
    ContDiff ℝ ⊤ (fun a ↦ mkPhase (fx a) (fy a) (fz a)) := by
  have hyz : ContDiff ℝ ⊤ (fun a ↦ WithLp.toLp 2 (fy a, fz a)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3).symm.contDiff.comp (hy.prodMk hz)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 (WithLp 2 (E3 × E3))).symm.contDiff.comp
    (hx.prodMk hyz)

/-- The nine-dimensional Lorenz 1980 vector field is `C^∞` smooth on `L80PhaseSpace`. -/
theorem contDiff_l80VectorField (p : L80Params) : ContDiff ℝ ⊤ (l80VectorField p) := by
  have hx_i : ∀ i, ContDiff ℝ ⊤ (fun u : L80PhaseSpace ↦ phaseX u i) := fun i ↦
    (contDiff_coord_e3 i).comp phaseXCLM.contDiff
  have hy_i : ∀ i, ContDiff ℝ ⊤ (fun u : L80PhaseSpace ↦ phaseY u i) := fun i ↦
    (contDiff_coord_e3 i).comp phaseYCLM.contDiff
  have hz_i : ∀ i, ContDiff ℝ ⊤ (fun u : L80PhaseSpace ↦ phaseZ u i) := fun i ↦
    (contDiff_coord_e3 i).comp phaseZCLM.contDiff
  have hvx : ContDiff ℝ ⊤ (fun u : L80PhaseSpace ↦ l80VecX p (phaseX u) (phaseY u) (phaseZ u)) := by
    refine contDiff_toLp_fin3 fun i ↦ contDiff_const.mul ?_
    refine (((((contDiff_const.mul (hx_i i)).sub
      ((contDiff_const.mul (hx_i (nextMode i))).mul (hy_i (prevMode i)))).add
      ((contDiff_const.mul (hy_i (nextMode i))).mul (hx_i (prevMode i)))).add
      ((contDiff_const.mul (hx_i (nextMode i))).mul (hx_i (prevMode i)))).sub
      ((contDiff_const.mul (hy_i (nextMode i))).mul (hy_i (prevMode i)))).add
      (contDiff_const.mul ((hy_i i).sub (hz_i i)))
  have hvy : ContDiff ℝ ⊤ (fun u : L80PhaseSpace ↦ l80VecY p (phaseX u) (phaseY u)) := by
    refine contDiff_toLp_fin3 fun i ↦ contDiff_const.mul ?_
    refine (((((contDiff_const.mul (hx_i (nextMode i))).mul (hy_i (prevMode i))).sub
      ((contDiff_const.mul (hy_i (nextMode i))).mul (hx_i (prevMode i)))).add
      ((contDiff_const.mul (hy_i (nextMode i))).mul (hy_i (prevMode i)))).sub
      (contDiff_const.mul (hx_i i))).sub (contDiff_const.mul (hy_i i))
  have hvz : ContDiff ℝ ⊤ (fun u : L80PhaseSpace ↦ l80VecZ p (phaseX u) (phaseY u) (phaseZ u)) := by
    refine contDiff_toLp_fin3 fun i ↦ ?_
    refine ((((((contDiff_const.mul (hx_i i)).sub
      ((contDiff_const.mul (hx_i (nextMode i))).mul ((hz_i (prevMode i)).sub contDiff_const))).sub
      ((contDiff_const.mul ((hz_i (nextMode i)).sub contDiff_const)).mul (hx_i (prevMode i)))).add
      ((contDiff_const.mul (hy_i (nextMode i))).mul ((hz_i (prevMode i)).sub contDiff_const))).sub
      ((contDiff_const.mul ((hz_i (nextMode i)).sub contDiff_const)).mul (hy_i (prevMode i)))).sub
      (contDiff_const.mul (hz_i i))).add contDiff_const
  exact contDiff_mkPhase hvx hvy hvz

/-- Global differentiable solution `(x, y, z) : ℝ → ℝ³ × ℝ³ × ℝ³` of the unweighted Lorenz 1980
modal differential equations on `ℝ`. -/
def IsL80Solution (p : L80Params) (x y z : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Differentiable ℝ x ∧ Differentiable ℝ y ∧ Differentiable ℝ z ∧
    (∀ t i, p.a i * deriv (fun s ↦ x s i) t = l80RhsX p (x t) (y t) (z t) i) ∧
    (∀ t i, p.a i * deriv (fun s ↦ y s i) t = l80RhsY p (x t) (y t) i) ∧
    (∀ t i, deriv (fun s ↦ z s i) t = l80RhsZ p (x t) (y t) (z t) i)

/-- Definitional unfolding of `IsL80Solution`. -/
theorem isL80Solution_def (p : L80Params) (x y z : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsL80Solution p x y z =
      (Differentiable ℝ x ∧ Differentiable ℝ y ∧ Differentiable ℝ z ∧
        (∀ t i, p.a i * deriv (fun s ↦ x s i) t = l80RhsX p (x t) (y t) (z t) i) ∧
        (∀ t i, p.a i * deriv (fun s ↦ y s i) t = l80RhsY p (x t) (y t) i) ∧
        (∀ t i, deriv (fun s ↦ z s i) t = l80RhsZ p (x t) (y t) (z t) i)) := rfl

@[simp, grind =]
theorem isL80Solution_iff (p : L80Params) (x y z : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsL80Solution p x y z ↔
      Differentiable ℝ x ∧ Differentiable ℝ y ∧ Differentiable ℝ z ∧
        (∀ t i, p.a i * deriv (fun s ↦ x s i) t = l80RhsX p (x t) (y t) (z t) i) ∧
        (∀ t i, p.a i * deriv (fun s ↦ y s i) t = l80RhsY p (x t) (y t) i) ∧
        (∀ t i, deriv (fun s ↦ z s i) t = l80RhsZ p (x t) (y t) (z t) i) := Iff.rfl

private lemma hasDerivAt_e3_iff {f : ℝ → E3} {v : E3} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (v i) t := by
  constructor
  · intro hf i
    exact (coordCLM i).hasFDerivAt.comp_hasDerivAt t hf
  · intro hf
    let e0 : E3 := WithLp.toLp 2 ![1, 0, 0]
    let e1 : E3 := WithLp.toLp 2 ![0, 1, 0]
    let e2 : E3 := WithLp.toLp 2 ![0, 0, 1]
    have hdecomp : ∀ w : E3, w 0 • e0 + w 1 • e1 + w 2 • e2 = w := fun w ↦ by
      ext i; fin_cases i <;> simp [e0, e1, e2]
    have hsum : HasDerivAt (fun s ↦ f s 0 • e0 + f s 1 • e1 + f s 2 • e2)
        (v 0 • e0 + v 1 • e1 + v 2 • e2) t :=
      (((hf 0).smul_const e0).add ((hf 1).smul_const e1)).add ((hf 2).smul_const e2)
    simpa only [hdecomp] using hsum

private lemma hasDerivAt_mkPhase_iff {x y z : ℝ → E3} {vx vy vz : E3} {t : ℝ} :
    HasDerivAt (fun s ↦ mkPhase (x s) (y s) (z s)) (mkPhase vx vy vz) t ↔
      HasDerivAt x vx t ∧ HasDerivAt y vy t ∧ HasDerivAt z vz t := by
  constructor
  · intro h
    exact ⟨phaseXCLM.hasFDerivAt.comp_hasDerivAt t h,
      phaseYCLM.hasFDerivAt.comp_hasDerivAt t h,
      phaseZCLM.hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨hx, hy, hz⟩
    have hyz : HasDerivAt (fun s ↦ WithLp.toLp 2 (y s, z s)) (WithLp.toLp 2 (vy, vz)) t :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt t (hy.prodMk hz)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3
        (WithLp 2 (E3 × E3))).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t (hx.prodMk hyz)

/-- When every modal wavenumber `aᵢ` is nonzero, `(x, y, z)` solves the unweighted Lorenz 1980
ODEs if and only if `t ↦ mkPhase (x t) (y t) (z t)` is everywhere an integral curve of
`l80VectorField p`. -/
theorem isL80Solution_iff_hasDerivAt_l80VectorField {p : L80Params} (ha : ∀ i, p.a i ≠ 0)
    (x y z : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsL80Solution p x y z ↔
      ∀ t, HasDerivAt (fun s ↦ mkPhase (x s) (y s) (z s))
        (l80VectorField p (mkPhase (x t) (y t) (z t))) t := by
  constructor
  · rintro ⟨hdx, hdy, hdz, hrx, hry, hrz⟩ t
    rw [l80VectorField_mkPhase, hasDerivAt_mkPhase_iff]
    refine ⟨hasDerivAt_e3_iff.mpr fun i ↦ ?_, hasDerivAt_e3_iff.mpr fun i ↦ ?_,
      hasDerivAt_e3_iff.mpr fun i ↦ ?_⟩
    · have hdi : HasDerivAt (fun s ↦ x s i) (deriv (fun s ↦ x s i) t) t :=
        ((coordCLM i).differentiableAt.comp t (hdx t)).hasDerivAt
      have hval : deriv (fun s ↦ x s i) t = l80VecX p (x t) (y t) (z t) i := by
        rw [l80VecX_apply, ← hrx t i, inv_mul_cancel_left₀ (ha i)]
      rwa [hval] at hdi
    · have hdi : HasDerivAt (fun s ↦ y s i) (deriv (fun s ↦ y s i) t) t :=
        ((coordCLM i).differentiableAt.comp t (hdy t)).hasDerivAt
      have hval : deriv (fun s ↦ y s i) t = l80VecY p (x t) (y t) i := by
        rw [l80VecY_apply, ← hry t i, inv_mul_cancel_left₀ (ha i)]
      rwa [hval] at hdi
    · have hdi : HasDerivAt (fun s ↦ z s i) (deriv (fun s ↦ z s i) t) t :=
        ((coordCLM i).differentiableAt.comp t (hdz t)).hasDerivAt
      rwa [hrz t i, ← l80VecZ_apply] at hdi
  · intro hderiv
    have hcomp : ∀ t, HasDerivAt x (l80VecX p (x t) (y t) (z t)) t ∧
        HasDerivAt y (l80VecY p (x t) (y t)) t ∧
        HasDerivAt z (l80VecZ p (x t) (y t) (z t)) t := fun t ↦
      hasDerivAt_mkPhase_iff.mp (by simpa using hderiv t)
    refine ⟨fun t ↦ (hcomp t).1.differentiableAt, fun t ↦ (hcomp t).2.1.differentiableAt,
      fun t ↦ (hcomp t).2.2.differentiableAt, fun t i ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_⟩
    · rw [(hasDerivAt_e3_iff.mp (hcomp t).1 i).deriv, l80VecX_apply, mul_inv_cancel_left₀ (ha i)]
    · rw [(hasDerivAt_e3_iff.mp (hcomp t).2.1 i).deriv, l80VecY_apply,
        mul_inv_cancel_left₀ (ha i)]
    · rw [(hasDerivAt_e3_iff.mp (hcomp t).2.2 i).deriv, l80VecZ_apply]

/-- Maximal open-interval integral curve existence, uniqueness, and finite-time compact escape for
the nine-dimensional Lorenz 1980 vector field starting from any `u₀ : L80PhaseSpace`. -/
theorem exists_maximal_l80IntegralCurve (p : L80Params) (u₀ : L80PhaseSpace) :
    ∃ (J : Set ℝ) (γ : ℝ → L80PhaseSpace),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = u₀ ∧
      (∀ t ∈ J, HasDerivAt γ (l80VectorField p (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → L80PhaseSpace), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
        δ 0 = u₀ → (∀ t ∈ I, HasDerivAt δ (l80VectorField p (δ t)) t) →
        I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → L80PhaseSpace), 0 < T → δ 0 = u₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (l80VectorField p (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set L80PhaseSpace, IsCompact K → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) := by
  have hv : ContDiffOn ℝ 1 (l80VectorField p) univ :=
    ((contDiff_l80VectorField p).of_le (by simp)).contDiffOn
  obtain ⟨J, γ, hJo, hJord, h0J, hγ0, hsol, huniqI, huniqT, hesc⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv (mem_univ u₀)
  refine ⟨J, γ, hJo, hJord, h0J, hγ0, fun t ht ↦ (hsol t ht).2,
    fun I δ hIo hIord h0I hδ0 hδ ↦ huniqI I δ hIo hIord h0I hδ0 (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩),
    fun T δ hT hδ0 hδ ↦ huniqT T δ hT hδ0 (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩),
    fun hbdd K hK ↦ hesc hbdd K hK (subset_univ K)⟩

/-- Forward uniqueness on `[0, ∞)` for integral curves of `l80VectorField p`. -/
theorem eqOn_Ici_l80VectorField (p : L80Params) {γ₁ γ₂ : ℝ → L80PhaseSpace}
    (hγ₁ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ₁ (l80VectorField p (γ₁ t)) (Ici 0) t)
    (hγ₂ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ₂ (l80VectorField p (γ₂ t)) (Ici 0) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ
    (((contDiff_l80VectorField p).of_le (by simp)).contDiffOn)
    (fun t ht ↦ ⟨mem_univ _, hγ₁ t ht⟩)
    (fun t ht ↦ ⟨mem_univ _, hγ₂ t ht⟩) h0

/-- Forward uniqueness on `[0, ∞)` for solutions of the Lorenz 1980 ODEs with nonvanishing modal
wavenumbers `∀ i, p.a i ≠ 0`. -/
theorem eqOn_Ici_of_isL80Solution {p : L80Params} (ha : ∀ i, p.a i ≠ 0)
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsL80Solution p x₁ y₁ z₁) (h₂ : IsL80Solution p x₂ y₂ z₂)
    (hx0 : x₁ 0 = x₂ 0) (hy0 : y₁ 0 = y₂ 0) (hz0 : z₁ 0 = z₂ 0) :
    EqOn x₁ x₂ (Ici 0) ∧ EqOn y₁ y₂ (Ici 0) ∧ EqOn z₁ z₂ (Ici 0) := by
  have hd₁ := (isL80Solution_iff_hasDerivAt_l80VectorField ha x₁ y₁ z₁).mp h₁
  have hd₂ := (isL80Solution_iff_hasDerivAt_l80VectorField ha x₂ y₂ z₂).mp h₂
  have heq : EqOn (fun t ↦ mkPhase (x₁ t) (y₁ t) (z₁ t))
      (fun t ↦ mkPhase (x₂ t) (y₂ t) (z₂ t)) (Ici 0) :=
    eqOn_Ici_l80VectorField p (fun t _ ↦ (hd₁ t).hasDerivWithinAt)
      (fun t _ ↦ (hd₂ t).hasDerivWithinAt) (by rw [hx0, hy0, hz0])
  exact ⟨fun t ht ↦ (mkPhase_inj.mp (heq ht)).1,
    fun t ht ↦ (mkPhase_inj.mp (heq ht)).2.1,
    fun t ht ↦ (mkPhase_inj.mp (heq ht)).2.2⟩

/-- Global two-sided uniqueness on `ℝ` for solutions of the Lorenz 1980 ODEs with nonvanishing
modal wavenumbers `∀ i, p.a i ≠ 0`. -/
theorem eq_of_isL80Solution {p : L80Params} (ha : ∀ i, p.a i ≠ 0)
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsL80Solution p x₁ y₁ z₁) (h₂ : IsL80Solution p x₂ y₂ z₂)
    (hx0 : x₁ 0 = x₂ 0) (hy0 : y₁ 0 = y₂ 0) (hz0 : z₁ 0 = z₂ 0) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  obtain ⟨J, γ, -, -, -, -, -, huniqI, -, -⟩ :=
    exists_maximal_l80IntegralCurve p (mkPhase (x₁ 0) (y₁ 0) (z₁ 0))
  have hd₁ := (isL80Solution_iff_hasDerivAt_l80VectorField ha x₁ y₁ z₁).mp h₁
  have hd₂ := (isL80Solution_iff_hasDerivAt_l80VectorField ha x₂ y₂ z₂).mp h₂
  have heq₁ := (huniqI univ (fun t ↦ mkPhase (x₁ t) (y₁ t) (z₁ t))
    isOpen_univ ordConnected_univ (mem_univ 0) rfl (fun t _ ↦ hd₁ t)).2
  have heq₂ := (huniqI univ (fun t ↦ mkPhase (x₂ t) (y₂ t) (z₂ t))
    isOpen_univ ordConnected_univ (mem_univ 0) (by rw [hx0, hy0, hz0]) (fun t _ ↦ hd₂ t)).2
  have hall : ∀ t, mkPhase (x₁ t) (y₁ t) (z₁ t) = mkPhase (x₂ t) (y₂ t) (z₂ t) := fun t ↦
    (heq₁ (mem_univ t)).trans (heq₂ (mem_univ t)).symm
  exact ⟨funext fun t ↦ (mkPhase_inj.mp (hall t)).1,
    funext fun t ↦ (mkPhase_inj.mp (hall t)).2.1,
    funext fun t ↦ (mkPhase_inj.mp (hall t)).2.2⟩

/-! ### 4. Structural Advection Orthogonality, Two-Lobe Symmetry, and Hadley Subspace -/

/-- Universal orthogonality of the rotational self-advection term in the streamfunction equation:
`∑ᵢ c (a_{prev(i)} - a_{next(i)}) y_{next(i)} y_{prev(i)} yᵢ = 0` for all `a, y ∈ ℝ³` and `c ∈ ℝ`.
-/
theorem sum_rotationalSelfAdvection_eq_zero (a y : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    ∑ i : Fin 3, c * (a (prevMode i) - a (nextMode i)) * y (nextMode i) * y (prevMode i) * y i =
      0 := by
  rw [Fin.sum_univ_three]
  simp only [nextMode_zero, nextMode_one, nextMode_two, prevMode_zero, prevMode_one, prevMode_two]
  ring

/-- Universal orthogonality of the rotational height-advection term against `z - h` across the
three cyclic Fourier modes. -/
theorem sum_heightRotationalAdvection_eq_zero (y z h : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    ∑ i : Fin 3, (z i - h i) *
      (c * y (nextMode i) * (z (prevMode i) - h (prevMode i)) -
        c * (z (nextMode i) - h (nextMode i)) * y (prevMode i)) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [nextMode_zero, nextMode_one, nextMode_two, prevMode_zero, prevMode_one, prevMode_two]
  ring

/-- Linear isometric coordinate reflection preserving mode `m : Fin 3` and negating the remaining
two modes on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def modeSignInvolution (m : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := WithLp.toLp 2 fun i ↦ (if i = m then (1 : ℝ) else -1) * u i
  invFun u := WithLp.toLp 2 fun i ↦ (if i = m then (1 : ℝ) else -1) * u i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' r u := by ext i; simp [mul_left_comm]
  left_inv u := by
    ext i
    change (if i = m then (1 : ℝ) else -1) * ((if i = m then 1 else -1) * u i) = u i
    split_ifs <;> ring
  right_inv u := by
    ext i
    change (if i = m then (1 : ℝ) else -1) * ((if i = m then 1 else -1) * u i) = u i
    split_ifs <;> ring
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((if i = m then (1 : ℝ) else -1) * u i) ^ 2 = u i ^ 2
    split_ifs <;> ring

/-- Diagonal nine-dimensional linear isometric lift of an `ℝ³` linear isometry across `(x, y, z)`
on `L80PhaseSpace`. -/
noncomputable def liftPhaseInvolution
    (σ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    L80PhaseSpace ≃ₗᵢ[ℝ] L80PhaseSpace where
  toFun u := mkPhase (σ (phaseX u)) (σ (phaseY u)) (σ (phaseZ u))
  invFun u := mkPhase (σ.symm (phaseX u)) (σ.symm (phaseY u)) (σ.symm (phaseZ u))
  map_add' u v := by simp [map_add]
  map_smul' r u := by apply phase_ext <;> simp [map_smul]
  left_inv u := by apply phase_ext <;> simp
  right_inv u := by apply phase_ext <;> simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_phase_sq, norm_phase_sq]
    simp

private lemma modeSign_triad (m i : Fin 3) :
    (if nextMode i = m then (1 : ℝ) else -1) * (if prevMode i = m then (1 : ℝ) else -1) =
      (if i = m then (1 : ℝ) else -1) := by
  fin_cases m <;> fin_cases i <;> norm_num

/-- Linear isometric mode-1 lobe involution `(u₀, u₁, u₂) ↦ (u₀, -u₁, -u₂)` on
`EuclideanSpace ℝ (Fin 3)` exchanging the two lobes of the Lorenz 1980 attractor. -/
noncomputable def lobeInvolution : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  modeSignInvolution 0

/-- Definitional coordinate formula for `lobeInvolution`. -/
theorem lobeInvolution_def (u : EuclideanSpace ℝ (Fin 3)) :
    lobeInvolution u = WithLp.toLp 2 fun i ↦ (if i = 0 then (1 : ℝ) else -1) * u i := rfl

@[simp, grind =]
theorem lobeInvolution_apply_zero (u : EuclideanSpace ℝ (Fin 3)) : lobeInvolution u 0 = u 0 := by
  change (if (0 : Fin 3) = 0 then (1 : ℝ) else -1) * u 0 = u 0; simp

@[simp, grind =]
theorem lobeInvolution_apply_one (u : EuclideanSpace ℝ (Fin 3)) : lobeInvolution u 1 = -u 1 := by
  change (if (1 : Fin 3) = 0 then (1 : ℝ) else -1) * u 1 = -u 1; simp

@[simp, grind =]
theorem lobeInvolution_apply_two (u : EuclideanSpace ℝ (Fin 3)) : lobeInvolution u 2 = -u 2 := by
  change (if (2 : Fin 3) = 0 then (1 : ℝ) else -1) * u 2 = -u 2; simp

@[simp, grind =]
theorem lobeInvolution_apply_lobeInvolution (u : EuclideanSpace ℝ (Fin 3)) :
    lobeInvolution (lobeInvolution u) = u :=
  (modeSignInvolution 0).left_inv u

@[simp, grind =]
theorem lobeInvolution_symm : lobeInvolution.symm = lobeInvolution := by
  ext1 u; exact lobeInvolution.injective (by simp)

/-- Nine-dimensional linear isometric two-lobe involution acting diagonally via `lobeInvolution`
on `(x, y, z)` in `L80PhaseSpace`. -/
noncomputable def l80Involution : L80PhaseSpace ≃ₗᵢ[ℝ] L80PhaseSpace :=
  liftPhaseInvolution lobeInvolution

/-- Definitional action of `l80Involution` via `(phaseX, phaseY, phaseZ)`. -/
theorem l80Involution_def (u : L80PhaseSpace) :
    l80Involution u =
      mkPhase (lobeInvolution (phaseX u)) (lobeInvolution (phaseY u))
        (lobeInvolution (phaseZ u)) := rfl

@[simp, grind =] theorem phaseX_l80Involution (u : L80PhaseSpace) :
    phaseX (l80Involution u) = lobeInvolution (phaseX u) := rfl
@[simp, grind =] theorem phaseY_l80Involution (u : L80PhaseSpace) :
    phaseY (l80Involution u) = lobeInvolution (phaseY u) := rfl
@[simp, grind =] theorem phaseZ_l80Involution (u : L80PhaseSpace) :
    phaseZ (l80Involution u) = lobeInvolution (phaseZ u) := rfl
@[simp, grind =] theorem l80Involution_mkPhase (x y z : EuclideanSpace ℝ (Fin 3)) :
    l80Involution (mkPhase x y z) =
      mkPhase (lobeInvolution x) (lobeInvolution y) (lobeInvolution z) := rfl

@[simp, grind =]
theorem l80Involution_apply_l80Involution (u : L80PhaseSpace) :
    l80Involution (l80Involution u) = u := by
  apply phase_ext <;> simp

@[simp, grind =]
theorem l80Involution_symm : l80Involution.symm = l80Involution := by
  ext1 u; exact l80Involution.injective (by simp)

private lemma l80RhsX_modeSignInvolution (m : Fin 3) (p : L80Params) (x y z : E3) :
    l80RhsX p (modeSignInvolution m x) (modeSignInvolution m y) (modeSignInvolution m z) =
      modeSignInvolution m (l80RhsX p x y z) := by
  ext i
  let s : Fin 3 → ℝ := fun k ↦ if k = m then 1 else -1
  change l80RhsX p (modeSignInvolution m x) (modeSignInvolution m y) (modeSignInvolution m z) i =
    s i * l80RhsX p x y z i
  simp only [l80RhsX_apply]
  change -p.nu0 * p.a i ^ 2 * (s i * x i) -
      p.c * (p.a i - p.a (prevMode i)) * (s (nextMode i) * x (nextMode i)) *
        (s (prevMode i) * y (prevMode i)) +
      p.c * (p.a i - p.a (nextMode i)) * (s (nextMode i) * y (nextMode i)) *
        (s (prevMode i) * x (prevMode i)) +
      p.a i * p.b i * (s (nextMode i) * x (nextMode i)) * (s (prevMode i) * x (prevMode i)) -
      2 * p.c ^ 2 * (s (nextMode i) * y (nextMode i)) * (s (prevMode i) * y (prevMode i)) +
      p.a i * (s i * y i - s i * z i) = _
  have ht : s (nextMode i) * s (prevMode i) = s i := modeSign_triad m i
  linear_combination
    (-p.c * (p.a i - p.a (prevMode i)) * x (nextMode i) * y (prevMode i) +
      p.c * (p.a i - p.a (nextMode i)) * y (nextMode i) * x (prevMode i) +
      p.a i * p.b i * x (nextMode i) * x (prevMode i) -
      2 * p.c ^ 2 * y (nextMode i) * y (prevMode i)) * ht

private lemma l80RhsY_modeSignInvolution (m : Fin 3) (p : L80Params) (x y : E3) :
    l80RhsY p (modeSignInvolution m x) (modeSignInvolution m y) =
      modeSignInvolution m (l80RhsY p x y) := by
  ext i
  let s : Fin 3 → ℝ := fun k ↦ if k = m then 1 else -1
  change l80RhsY p (modeSignInvolution m x) (modeSignInvolution m y) i =
    s i * l80RhsY p x y i
  simp only [l80RhsY_apply]
  change -p.a (prevMode i) * p.b (prevMode i) * (s (nextMode i) * x (nextMode i)) *
        (s (prevMode i) * y (prevMode i)) -
      p.a (nextMode i) * p.b (nextMode i) * (s (nextMode i) * y (nextMode i)) *
        (s (prevMode i) * x (prevMode i)) +
      p.c * (p.a (prevMode i) - p.a (nextMode i)) * (s (nextMode i) * y (nextMode i)) *
        (s (prevMode i) * y (prevMode i)) -
      p.a i * (s i * x i) -
      p.nu0 * p.a i ^ 2 * (s i * y i) = _
  have ht : s (nextMode i) * s (prevMode i) = s i := modeSign_triad m i
  linear_combination
    (-p.a (prevMode i) * p.b (prevMode i) * x (nextMode i) * y (prevMode i) -
      p.a (nextMode i) * p.b (nextMode i) * y (nextMode i) * x (prevMode i) +
      p.c * (p.a (prevMode i) - p.a (nextMode i)) * y (nextMode i) * y (prevMode i)) * ht

private lemma l80RhsZ_modeSignInvolution (m : Fin 3) {p : L80Params}
    (hh : modeSignInvolution m p.h = p.h) (hF : modeSignInvolution m p.F = p.F) (x y z : E3) :
    l80RhsZ p (modeSignInvolution m x) (modeSignInvolution m y) (modeSignInvolution m z) =
      modeSignInvolution m (l80RhsZ p x y z) := by
  let s : Fin 3 → ℝ := fun k ↦ if k = m then 1 else -1
  have hh_i : ∀ j, p.h j = s j * p.h j := fun j ↦ (congrArg (fun v : E3 ↦ v j) hh).symm
  have hF_i : ∀ j, p.F j = s j * p.F j := fun j ↦ (congrArg (fun v : E3 ↦ v j) hF).symm
  ext i
  change l80RhsZ p (modeSignInvolution m x) (modeSignInvolution m y) (modeSignInvolution m z) i =
    s i * l80RhsZ p x y z i
  simp only [l80RhsZ_apply]
  change p.g0 * p.a i * (s i * x i) -
      p.b (prevMode i) * (s (nextMode i) * x (nextMode i)) *
        (s (prevMode i) * z (prevMode i) - p.h (prevMode i)) -
      p.b (nextMode i) * (s (nextMode i) * z (nextMode i) - p.h (nextMode i)) *
        (s (prevMode i) * x (prevMode i)) +
      p.c * (s (nextMode i) * y (nextMode i)) *
        (s (prevMode i) * z (prevMode i) - p.h (prevMode i)) -
      p.c * (s (nextMode i) * z (nextMode i) - p.h (nextMode i)) *
        (s (prevMode i) * y (prevMode i)) -
      p.kappa0 * p.a i * (s i * z i) + p.F i = _
  have ht : s (nextMode i) * s (prevMode i) = s i := modeSign_triad m i
  linear_combination
    (-p.b (prevMode i) * x (nextMode i) * (z (prevMode i) - p.h (prevMode i)) -
      p.b (nextMode i) * (z (nextMode i) - p.h (nextMode i)) * x (prevMode i) +
      p.c * y (nextMode i) * (z (prevMode i) - p.h (prevMode i)) -
      p.c * (z (nextMode i) - p.h (nextMode i)) * y (prevMode i)) * ht +
    (p.b (prevMode i) * s (nextMode i) * x (nextMode i) -
      p.c * s (nextMode i) * y (nextMode i)) * hh_i (prevMode i) +
    (p.b (nextMode i) * s (prevMode i) * x (prevMode i) +
      p.c * s (prevMode i) * y (prevMode i)) * hh_i (nextMode i) + hF_i i

private lemma l80VectorField_liftModeSignInvolution (m : Fin 3) {p : L80Params}
    (hh : modeSignInvolution m p.h = p.h) (hF : modeSignInvolution m p.F = p.F)
    (u : L80PhaseSpace) :
    l80VectorField p (liftPhaseInvolution (modeSignInvolution m) u) =
      liftPhaseInvolution (modeSignInvolution m) (l80VectorField p u) := by
  let s : Fin 3 → ℝ := fun k ↦ if k = m then 1 else -1
  apply phase_ext
  · ext i
    change (p.a i)⁻¹ * l80RhsX p (modeSignInvolution m (phaseX u))
        (modeSignInvolution m (phaseY u)) (modeSignInvolution m (phaseZ u)) i =
      s i * ((p.a i)⁻¹ * l80RhsX p (phaseX u) (phaseY u) (phaseZ u) i)
    rw [l80RhsX_modeSignInvolution]
    change (p.a i)⁻¹ * (s i * l80RhsX p (phaseX u) (phaseY u) (phaseZ u) i) = _
    ring
  · ext i
    change (p.a i)⁻¹ * l80RhsY p (modeSignInvolution m (phaseX u))
        (modeSignInvolution m (phaseY u)) i =
      s i * ((p.a i)⁻¹ * l80RhsY p (phaseX u) (phaseY u) i)
    rw [l80RhsY_modeSignInvolution]
    change (p.a i)⁻¹ * (s i * l80RhsY p (phaseX u) (phaseY u) i) = _
    ring
  · exact l80RhsZ_modeSignInvolution m hh hF (phaseX u) (phaseY u) (phaseZ u)

private lemma isL80Solution_modeSignInvolution (m : Fin 3) {p : L80Params}
    (hh : modeSignInvolution m p.h = p.h) (hF : modeSignInvolution m p.F = p.F)
    {x y z : ℝ → E3} (hsol : IsL80Solution p x y z) :
    IsL80Solution p (fun t ↦ modeSignInvolution m (x t)) (fun t ↦ modeSignInvolution m (y t))
      (fun t ↦ modeSignInvolution m (z t)) := by
  rcases hsol with ⟨hdx, hdy, hdz, hrx, hry, hrz⟩
  let s : Fin 3 → ℝ := fun k ↦ if k = m then 1 else -1
  let σCLM : E3 →L[ℝ] E3 := (modeSignInvolution m).toLinearIsometry.toContinuousLinearMap
  have hderiv_scale : ∀ (f : ℝ → E3) (hf : Differentiable ℝ f) (t : ℝ) (i : Fin 3),
      deriv (fun r ↦ (modeSignInvolution m (f r)) i) t = s i * deriv (fun r ↦ f r i) t := by
    intro f hf t i
    have hfi : HasDerivAt (fun r ↦ f r i) (deriv (fun r ↦ f r i) t) t :=
      ((coordCLM i).differentiableAt.comp t (hf t)).hasDerivAt
    exact (hfi.const_mul (s i)).deriv
  refine ⟨σCLM.differentiable.comp hdx, σCLM.differentiable.comp hdy, σCLM.differentiable.comp hdz,
    fun t i ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_⟩
  · rw [hderiv_scale x hdx t i, l80RhsX_modeSignInvolution]
    change p.a i * (s i * deriv (fun r ↦ x r i) t) = s i * l80RhsX p (x t) (y t) (z t) i
    rw [← hrx t i]; ring
  · rw [hderiv_scale y hdy t i, l80RhsY_modeSignInvolution]
    change p.a i * (s i * deriv (fun r ↦ y r i) t) = s i * l80RhsY p (x t) (y t) i
    rw [← hry t i]; ring
  · rw [hderiv_scale z hdz t i, l80RhsZ_modeSignInvolution m hh hF]
    change s i * deriv (fun r ↦ z r i) t = s i * l80RhsZ p (x t) (y t) (z t) i
    rw [hrz t i]

/-- Exact `lobeInvolution` equivariance of `l80RhsX` for all parameters `p : L80Params`. -/
theorem l80RhsX_lobeInvolution (p : L80Params) (x y z : EuclideanSpace ℝ (Fin 3)) :
    l80RhsX p (lobeInvolution x) (lobeInvolution y) (lobeInvolution z) =
      lobeInvolution (l80RhsX p x y z) :=
  l80RhsX_modeSignInvolution 0 p x y z

/-- Exact `lobeInvolution` equivariance of `l80RhsY` for all parameters `p : L80Params`. -/
theorem l80RhsY_lobeInvolution (p : L80Params) (x y : EuclideanSpace ℝ (Fin 3)) :
    l80RhsY p (lobeInvolution x) (lobeInvolution y) = lobeInvolution (l80RhsY p x y) :=
  l80RhsY_modeSignInvolution 0 p x y

private lemma lobeInvolution_h_F_of_isModeOneSymmetric {p : L80Params}
    (hp : p.IsModeOneSymmetric) : lobeInvolution p.h = p.h ∧ lobeInvolution p.F = p.F := by
  rcases hp with ⟨hh1, hh2, hF1, hF2⟩
  refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [*])

/-- Exact `lobeInvolution` equivariance of `l80RhsZ` whenever `p.IsModeOneSymmetric` (for
arbitrary mode-1 orography `p.h 0` and forcing `p.F 0`). -/
theorem l80RhsZ_lobeInvolution {p : L80Params} (hp : p.IsModeOneSymmetric)
    (x y z : EuclideanSpace ℝ (Fin 3)) :
    l80RhsZ p (lobeInvolution x) (lobeInvolution y) (lobeInvolution z) =
      lobeInvolution (l80RhsZ p x y z) := by
  obtain ⟨hh, hF⟩ := lobeInvolution_h_F_of_isModeOneSymmetric hp
  exact l80RhsZ_modeSignInvolution 0 hh hF x y z

/-- Exact `l80Involution` equivariance of the nine-dimensional Lorenz 1980 vector field whenever
`p.IsModeOneSymmetric`. -/
theorem l80VectorField_l80Involution {p : L80Params} (hp : p.IsModeOneSymmetric)
    (u : L80PhaseSpace) :
    l80VectorField p (l80Involution u) = l80Involution (l80VectorField p u) := by
  obtain ⟨hh, hF⟩ := lobeInvolution_h_F_of_isModeOneSymmetric hp
  exact l80VectorField_liftModeSignInvolution 0 hh hF u

/-- Two-lobe trajectory symmetry: under `p.IsModeOneSymmetric`, applying `lobeInvolution` to a
Lorenz 1980 solution `(x, y, z)` yields another Lorenz 1980 solution. -/
theorem IsL80Solution.lobeInvolution {p : L80Params} (hp : p.IsModeOneSymmetric)
    {x y z : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsL80Solution p x y z) :
    IsL80Solution p (fun t ↦ Papers.arxiv_2305_04331.lobeInvolution (x t))
      (fun t ↦ Papers.arxiv_2305_04331.lobeInvolution (y t))
      (fun t ↦ Papers.arxiv_2305_04331.lobeInvolution (z t)) := by
  obtain ⟨hh, hF⟩ := lobeInvolution_h_F_of_isModeOneSymmetric hp
  exact isL80Solution_modeSignInvolution 0 hh hF hsol

/-- Membership in the pure mode-1 subspace `{u ∈ ℝ³ | u₁ = 0 ∧ u₂ = 0}`. -/
def IsHadleyModeOne (u : EuclideanSpace ℝ (Fin 3)) : Prop :=
  u 1 = 0 ∧ u 2 = 0

/-- Definitional unfolding of `IsHadleyModeOne`. -/
theorem isHadleyModeOne_def (u : EuclideanSpace ℝ (Fin 3)) :
    IsHadleyModeOne u = (u 1 = 0 ∧ u 2 = 0) := rfl

@[simp, grind =]
theorem isHadleyModeOne_iff (u : EuclideanSpace ℝ (Fin 3)) :
    IsHadleyModeOne u ↔ u 1 = 0 ∧ u 2 = 0 := Iff.rfl

/-- `lobeInvolution` fixes `u ∈ ℝ³` if and only if `u` lies in the pure mode-1 subspace
`u 1 = 0 ∧ u 2 = 0`. -/
theorem lobeInvolution_eq_self_iff (u : EuclideanSpace ℝ (Fin 3)) :
    lobeInvolution u = u ↔ IsHadleyModeOne u := by
  constructor
  · intro h
    have h1 : -u 1 = u 1 := by simpa using congrArg (fun v : E3 ↦ v 1) h
    have h2 : -u 2 = u 2 := by simpa using congrArg (fun v : E3 ↦ v 2) h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    ext i; fin_cases i <;> simp [*]

/-- Membership of a nine-dimensional phase-space point in the three-dimensional mode-1 Hadley
subspace `(x₁, x₂, y₁, y₂, z₁, z₂) = 0`. -/
def IsHadleyState (u : L80PhaseSpace) : Prop :=
  IsHadleyModeOne (phaseX u) ∧ IsHadleyModeOne (phaseY u) ∧ IsHadleyModeOne (phaseZ u)

/-- Definitional unfolding of `IsHadleyState`. -/
theorem isHadleyState_def (u : L80PhaseSpace) :
    IsHadleyState u =
      (IsHadleyModeOne (phaseX u) ∧ IsHadleyModeOne (phaseY u) ∧ IsHadleyModeOne (phaseZ u)) :=
  rfl

@[simp, grind =]
theorem isHadleyState_iff (u : L80PhaseSpace) :
    IsHadleyState u ↔
      IsHadleyModeOne (phaseX u) ∧ IsHadleyModeOne (phaseY u) ∧ IsHadleyModeOne (phaseZ u) :=
  Iff.rfl

/-- `l80Involution` fixes `u : L80PhaseSpace` if and only if `u` belongs to the mode-1 Hadley
subspace. -/
theorem l80Involution_eq_self_iff (u : L80PhaseSpace) :
    l80Involution u = u ↔ IsHadleyState u := by
  constructor
  · intro h
    exact ⟨(lobeInvolution_eq_self_iff _).mp (by simpa using congrArg phaseX h),
      (lobeInvolution_eq_self_iff _).mp (by simpa using congrArg phaseY h),
      (lobeInvolution_eq_self_iff _).mp (by simpa using congrArg phaseZ h)⟩
  · rintro ⟨hx, hy, hz⟩
    apply phase_ext
    · simpa using (lobeInvolution_eq_self_iff _).mpr hx
    · simpa using (lobeInvolution_eq_self_iff _).mpr hy
    · simpa using (lobeInvolution_eq_self_iff _).mpr hz

/-- Under `p.IsModeOneSymmetric`, the Lorenz 1980 vector field is tangent to the mode-1 Hadley
subspace. -/
theorem isHadleyState_l80VectorField {p : L80Params} (hp : p.IsModeOneSymmetric)
    {u : L80PhaseSpace} (hu : IsHadleyState u) :
    IsHadleyState (l80VectorField p u) := by
  rw [← l80Involution_eq_self_iff] at hu ⊢
  rw [← l80VectorField_l80Involution hp, hu]

/-- Exact flow invariance of the mode-1 Hadley subspace: under `p.IsModeOneSymmetric` and
nonvanishing modal wavenumbers `∀ i, p.a i ≠ 0`, any solution starting in the mode-1 Hadley
subspace at `t = 0` remains in the mode-1 Hadley subspace for all `t : ℝ`. -/
theorem IsL80Solution.isHadleyModeOne_of_zero {p : L80Params} (hp : p.IsModeOneSymmetric)
    (ha : ∀ i, p.a i ≠ 0) {x y z : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsL80Solution p x y z)
    (hx0 : IsHadleyModeOne (x 0)) (hy0 : IsHadleyModeOne (y 0)) (hz0 : IsHadleyModeOne (z 0))
    (t : ℝ) :
    IsHadleyModeOne (x t) ∧ IsHadleyModeOne (y t) ∧ IsHadleyModeOne (z t) := by
  have hsym := hsol.lobeInvolution hp
  obtain ⟨heqx, heqy, heqz⟩ := eq_of_isL80Solution ha hsym hsol
    ((lobeInvolution_eq_self_iff _).mpr hx0)
    ((lobeInvolution_eq_self_iff _).mpr hy0)
    ((lobeInvolution_eq_self_iff _).mpr hz0)
  exact ⟨(lobeInvolution_eq_self_iff _).mp (congrFun heqx t),
    (lobeInvolution_eq_self_iff _).mp (congrFun heqy t),
    (lobeInvolution_eq_self_iff _).mp (congrFun heqz t)⟩

/-! ### 5. Full Klein-Four Sign-Flip Equivariance in the Unforced Flat-Orography Limit -/

/-- Linear isometric mode-2 sign-flip involution `(u₀, u₁, u₂) ↦ (-u₀, u₁, -u₂)` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def modeTwoInvolution : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  modeSignInvolution 1

/-- Linear isometric mode-3 sign-flip involution `(u₀, u₁, u₂) ↦ (-u₀, -u₁, u₂)` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def modeThreeInvolution :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  modeSignInvolution 2

/-- Definitional coordinate formula for `modeTwoInvolution`. -/
theorem modeTwoInvolution_def (u : EuclideanSpace ℝ (Fin 3)) :
    modeTwoInvolution u = WithLp.toLp 2 fun i ↦ (if i = 1 then (1 : ℝ) else -1) * u i := rfl

/-- Definitional coordinate formula for `modeThreeInvolution`. -/
theorem modeThreeInvolution_def (u : EuclideanSpace ℝ (Fin 3)) :
    modeThreeInvolution u = WithLp.toLp 2 fun i ↦ (if i = 2 then (1 : ℝ) else -1) * u i := rfl

@[simp, grind =]
theorem modeTwoInvolution_apply_zero (u : EuclideanSpace ℝ (Fin 3)) :
    modeTwoInvolution u 0 = -u 0 := by
  change (if (0 : Fin 3) = 1 then (1 : ℝ) else -1) * u 0 = -u 0; simp

@[simp, grind =]
theorem modeTwoInvolution_apply_one (u : EuclideanSpace ℝ (Fin 3)) :
    modeTwoInvolution u 1 = u 1 := by
  change (if (1 : Fin 3) = 1 then (1 : ℝ) else -1) * u 1 = u 1; simp

@[simp, grind =]
theorem modeTwoInvolution_apply_two (u : EuclideanSpace ℝ (Fin 3)) :
    modeTwoInvolution u 2 = -u 2 := by
  change (if (2 : Fin 3) = 1 then (1 : ℝ) else -1) * u 2 = -u 2; simp

@[simp, grind =]
theorem modeThreeInvolution_apply_zero (u : EuclideanSpace ℝ (Fin 3)) :
    modeThreeInvolution u 0 = -u 0 := by
  change (if (0 : Fin 3) = 2 then (1 : ℝ) else -1) * u 0 = -u 0; simp

@[simp, grind =]
theorem modeThreeInvolution_apply_one (u : EuclideanSpace ℝ (Fin 3)) :
    modeThreeInvolution u 1 = -u 1 := by
  change (if (1 : Fin 3) = 2 then (1 : ℝ) else -1) * u 1 = -u 1; simp

@[simp, grind =]
theorem modeThreeInvolution_apply_two (u : EuclideanSpace ℝ (Fin 3)) :
    modeThreeInvolution u 2 = u 2 := by
  change (if (2 : Fin 3) = 2 then (1 : ℝ) else -1) * u 2 = u 2; simp

@[simp, grind =]
theorem modeTwoInvolution_apply_modeTwoInvolution (u : EuclideanSpace ℝ (Fin 3)) :
    modeTwoInvolution (modeTwoInvolution u) = u :=
  (modeSignInvolution 1).left_inv u

@[simp, grind =]
theorem modeThreeInvolution_apply_modeThreeInvolution (u : EuclideanSpace ℝ (Fin 3)) :
    modeThreeInvolution (modeThreeInvolution u) = u :=
  (modeSignInvolution 2).left_inv u

@[simp, grind =]
theorem modeTwoInvolution_symm : modeTwoInvolution.symm = modeTwoInvolution := by
  ext1 u; exact modeTwoInvolution.injective (by simp)

@[simp, grind =]
theorem modeThreeInvolution_symm : modeThreeInvolution.symm = modeThreeInvolution := by
  ext1 u; exact modeThreeInvolution.injective (by simp)

/-- Klein-four group relation: composing `lobeInvolution` and `modeTwoInvolution` produces
`modeThreeInvolution`. -/
@[simp, grind =]
theorem lobeInvolution_apply_modeTwoInvolution (u : EuclideanSpace ℝ (Fin 3)) :
    lobeInvolution (modeTwoInvolution u) = modeThreeInvolution u := by
  ext i; fin_cases i <;> simp

/-- Klein-four commutativity: composing `modeTwoInvolution` and `lobeInvolution` also produces
`modeThreeInvolution`. -/
@[simp, grind =]
theorem modeTwoInvolution_apply_lobeInvolution (u : EuclideanSpace ℝ (Fin 3)) :
    modeTwoInvolution (lobeInvolution u) = modeThreeInvolution u := by
  ext i; fin_cases i <;> simp

/-- Nine-dimensional linear isometric lift of `modeTwoInvolution` to `L80PhaseSpace`. -/
noncomputable def l80ModeTwoInvolution : L80PhaseSpace ≃ₗᵢ[ℝ] L80PhaseSpace :=
  liftPhaseInvolution modeTwoInvolution

/-- Nine-dimensional linear isometric lift of `modeThreeInvolution` to `L80PhaseSpace`. -/
noncomputable def l80ModeThreeInvolution : L80PhaseSpace ≃ₗᵢ[ℝ] L80PhaseSpace :=
  liftPhaseInvolution modeThreeInvolution

@[simp, grind =] theorem phaseX_l80ModeTwoInvolution (u : L80PhaseSpace) :
    phaseX (l80ModeTwoInvolution u) = modeTwoInvolution (phaseX u) := rfl
@[simp, grind =] theorem phaseY_l80ModeTwoInvolution (u : L80PhaseSpace) :
    phaseY (l80ModeTwoInvolution u) = modeTwoInvolution (phaseY u) := rfl
@[simp, grind =] theorem phaseZ_l80ModeTwoInvolution (u : L80PhaseSpace) :
    phaseZ (l80ModeTwoInvolution u) = modeTwoInvolution (phaseZ u) := rfl
@[simp, grind =] theorem l80ModeTwoInvolution_mkPhase (x y z : EuclideanSpace ℝ (Fin 3)) :
    l80ModeTwoInvolution (mkPhase x y z) =
      mkPhase (modeTwoInvolution x) (modeTwoInvolution y) (modeTwoInvolution z) := rfl

@[simp, grind =] theorem phaseX_l80ModeThreeInvolution (u : L80PhaseSpace) :
    phaseX (l80ModeThreeInvolution u) = modeThreeInvolution (phaseX u) := rfl
@[simp, grind =] theorem phaseY_l80ModeThreeInvolution (u : L80PhaseSpace) :
    phaseY (l80ModeThreeInvolution u) = modeThreeInvolution (phaseY u) := rfl
@[simp, grind =] theorem phaseZ_l80ModeThreeInvolution (u : L80PhaseSpace) :
    phaseZ (l80ModeThreeInvolution u) = modeThreeInvolution (phaseZ u) := rfl
@[simp, grind =] theorem l80ModeThreeInvolution_mkPhase (x y z : EuclideanSpace ℝ (Fin 3)) :
    l80ModeThreeInvolution (mkPhase x y z) =
      mkPhase (modeThreeInvolution x) (modeThreeInvolution y) (modeThreeInvolution z) := rfl

@[simp, grind =]
theorem l80ModeTwoInvolution_apply_l80ModeTwoInvolution (u : L80PhaseSpace) :
    l80ModeTwoInvolution (l80ModeTwoInvolution u) = u := by
  apply phase_ext <;> simp

@[simp, grind =]
theorem l80ModeThreeInvolution_apply_l80ModeThreeInvolution (u : L80PhaseSpace) :
    l80ModeThreeInvolution (l80ModeThreeInvolution u) = u := by
  apply phase_ext <;> simp

@[simp, grind =]
theorem l80Involution_apply_l80ModeTwoInvolution (u : L80PhaseSpace) :
    l80Involution (l80ModeTwoInvolution u) = l80ModeThreeInvolution u := by
  apply phase_ext <;> simp

/-- When `p.h = 0` and `p.F = 0`, the nine-dimensional Lorenz 1980 vector field is equivariant
under the full Klein four-group `{id, l80Involution, l80ModeTwoInvolution, l80ModeThreeInvolution}`.
-/
theorem l80VectorField_kleinFour_equivariant {p : L80Params} (hh : p.h = 0) (hF : p.F = 0)
    (u : L80PhaseSpace) :
    l80VectorField p (l80Involution u) = l80Involution (l80VectorField p u) ∧
      l80VectorField p (l80ModeTwoInvolution u) = l80ModeTwoInvolution (l80VectorField p u) ∧
      l80VectorField p (l80ModeThreeInvolution u) =
        l80ModeThreeInvolution (l80VectorField p u) :=
  ⟨l80VectorField_liftModeSignInvolution 0 (by simp [hh]) (by simp [hF]) u,
    l80VectorField_liftModeSignInvolution 1 (by simp [hh]) (by simp [hF]) u,
    l80VectorField_liftModeSignInvolution 2 (by simp [hh]) (by simp [hF]) u⟩

/-- Trajectory equivariance under `modeTwoInvolution` when `p.h = 0` and `p.F = 0`. -/
theorem IsL80Solution.modeTwoInvolution {p : L80Params} (hh : p.h = 0) (hF : p.F = 0)
    {x y z : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsL80Solution p x y z) :
    IsL80Solution p (fun t ↦ Papers.arxiv_2305_04331.modeTwoInvolution (x t))
      (fun t ↦ Papers.arxiv_2305_04331.modeTwoInvolution (y t))
      (fun t ↦ Papers.arxiv_2305_04331.modeTwoInvolution (z t)) :=
  isL80Solution_modeSignInvolution 1 (by simp [hh]) (by simp [hF]) hsol

/-- Trajectory equivariance under `modeThreeInvolution` when `p.h = 0` and `p.F = 0`. -/
theorem IsL80Solution.modeThreeInvolution {p : L80Params} (hh : p.h = 0) (hF : p.F = 0)
    {x y z : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsL80Solution p x y z) :
    IsL80Solution p (fun t ↦ Papers.arxiv_2305_04331.modeThreeInvolution (x t))
      (fun t ↦ Papers.arxiv_2305_04331.modeThreeInvolution (y t))
      (fun t ↦ Papers.arxiv_2305_04331.modeThreeInvolution (z t)) :=
  isL80Solution_modeSignInvolution 2 (by simp [hh]) (by simp [hF]) hsol

/-- Concrete symmetry-breaking sharpness on `benchmarkL80Params`: `l80VectorField` is equivariant
under the mode-1 two-lobe involution `l80Involution`, whereas nonzero mode-1 forcing `F₁ = 0.3027`
strictly breaks `l80ModeTwoInvolution` equivariance at the origin. -/
theorem benchmarkL80Params_lobeSymmetry_and_modeTwoBreaking :
    (∀ u, l80VectorField benchmarkL80Params (l80Involution u) =
      l80Involution (l80VectorField benchmarkL80Params u)) ∧
      l80VectorField benchmarkL80Params (l80ModeTwoInvolution 0) ≠
        l80ModeTwoInvolution (l80VectorField benchmarkL80Params 0) := by
  refine ⟨l80VectorField_l80Involution isModeOneSymmetric_benchmarkL80Params, fun h ↦ ?_⟩
  have hz0 : phaseZ (l80VectorField benchmarkL80Params (l80ModeTwoInvolution 0)) 0 =
      phaseZ (l80ModeTwoInvolution (l80VectorField benchmarkL80Params 0)) 0 :=
    congrArg (fun w : L80PhaseSpace ↦ phaseZ w 0) h
  have hlhs : phaseZ (l80VectorField benchmarkL80Params (l80ModeTwoInvolution 0)) 0 =
      hlfForcingF1 := by
    rw [map_zero]; simp
  have hrhs : phaseZ (l80ModeTwoInvolution (l80VectorField benchmarkL80Params 0)) 0 =
      -hlfForcingF1 := by
    simp
  linarith [hlfForcingF1_pos]

end Papers.arxiv_2305_04331
