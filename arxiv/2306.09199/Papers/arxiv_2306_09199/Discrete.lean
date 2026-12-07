module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v2),
   https://arxiv.org/abs/2306.09199v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ConsensusBased.Benchmarks
public import Papers.arxiv_2306_09199.Model
public import Papers.arxiv_2306_09199.Transitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete Boltzmann–Nanbu Scheme and Validation Benchmarks (Sections 5–6)

This module formalizes Sections 5 and 6 of Giacomo Albi, Federica Ferrarese, and Claudia Totzeck,
*Kinetic based optimization enhanced by genetic dynamics* (`arXiv:2306.09199v2`):

1. **Discrete Boltzmann collision step (`(\ref{eq:collision})`)**: time-stepping formula
   `discreteCollisionStep h ε f_lam gain` and its `h = ε` specialization.
2. **Discrete label-switching scheme (`(\ref{eq:lambda_evolution})`)**:
   - Pointwise and spatial density updates `discreteLabelStepF`, `discreteLabelStepL`,
     `discreteLabelSpatialStepF`, `discreteLabelSpatialStepL`, and coupled spatial iteration
     `discreteLabelSpatialIter`, with exact pointwise mass conservation
     (`discreteLabelStep_add`, `discreteLabelSpatialIter_add`), CFL positivity preservation
     (`discreteLabelStepF_nonneg`, `discreteLabelStepL_nonneg`), and geometric convergence to the
     local equilibrium densities (`tendsto_discreteLabelSpatialIter_leader`,
     `tendsto_discreteLabelSpatialIter_follower`).
   - Constant-rate leader-fraction iteration `discreteLeaderFractionIter` and geometric
     convergence to `ρ₁^∞` (`tendsto_discreteLeaderFractionIter`).
3. **Nanbu-type particle update and stopping criteria (Algorithm 1,
   `(\ref{eq:bin_mod_GA_alg})`, and `(\ref{eq:success})`)**: `empiricalConsensusPoint`,
   `nanbuLeaderStep`, `nanbuAgentStep` (with follower `λ = 0` and leader `λ = 1` specializations
   `nanbuAgentStep_follower` and `nanbuAgentStep_leader`), `isStallStep`
   (`‖xHat^{n+1} - xHat^n‖_∞ ≤ δ_stall`), and `isSuccessfulRun` (`‖xHat - xBar‖_∞ ≤ 0.25`).
4. **Translated Rastrigin benchmark objective (Section 6)**: `translatedRastrigin`, bridges
   `translatedRastrigin_eq_sum_rastriginCoord` and `translatedRastrigin_eq_rastriginNormalized` to
   `Optimization.rastriginCoord` and `Optimization.rastriginNormalized`, global nonnegativity
   (`translatedRastrigin_nonneg`), unique global minimizer characterization
   (`translatedRastrigin_eq_zero_iff`), and non-membership of the target `xBar = 1` in the
   initial hypercube `[-4.12, 0]^d` (`rastriginTarget_notMem_initialHypercube`).

## Main declarations

- `Papers.arxiv_2306_09199.discreteCollisionStep`,
  `Papers.arxiv_2306_09199.discreteCollisionStep_eq_gain`: time-discretized Boltzmann collision
  step `(\ref{eq:collision})`.
- `Papers.arxiv_2306_09199.discreteLabelStepF`,
  `Papers.arxiv_2306_09199.discreteLabelStepL`,
  `Papers.arxiv_2306_09199.discreteLabelSpatialStepF`,
  `Papers.arxiv_2306_09199.discreteLabelSpatialStepL`,
  `Papers.arxiv_2306_09199.discreteLabelSpatialIter`,
  `Papers.arxiv_2306_09199.discreteLabelSpatialIter_add`,
  `Papers.arxiv_2306_09199.tendsto_discreteLabelSpatialIter_leader`,
  `Papers.arxiv_2306_09199.tendsto_discreteLabelSpatialIter_follower`,
  `Papers.arxiv_2306_09199.discreteLeaderFractionIter`,
  `Papers.arxiv_2306_09199.tendsto_discreteLeaderFractionIter`: discrete label-switching step
  `(\ref{eq:lambda_evolution})`, mass conservation, positivity, and geometric convergence.
- `Papers.arxiv_2306_09199.empiricalConsensusPoint`,
  `Papers.arxiv_2306_09199.nanbuLeaderStep`, `Papers.arxiv_2306_09199.nanbuAgentStep`,
  `Papers.arxiv_2306_09199.nanbuAgentStep_follower`,
  `Papers.arxiv_2306_09199.nanbuAgentStep_leader`,
  `Papers.arxiv_2306_09199.isStallStep`, `Papers.arxiv_2306_09199.isStallStep_self`,
  `Papers.arxiv_2306_09199.isSuccessfulRun`, `Papers.arxiv_2306_09199.isSuccessfulRun_self`:
  Algorithm 1 empirical estimator, particle updates, and validation criteria.
- `Papers.arxiv_2306_09199.translatedRastrigin`,
  `Papers.arxiv_2306_09199.translatedRastrigin_eq_sum_rastriginCoord`,
  `Papers.arxiv_2306_09199.translatedRastrigin_eq_rastriginNormalized`,
  `Papers.arxiv_2306_09199.translatedRastrigin_nonneg`,
  `Papers.arxiv_2306_09199.translatedRastrigin_eq_zero_iff`,
  `Papers.arxiv_2306_09199.rastriginTarget_notMem_initialHypercube`: translated Rastrigin test
  function, benchmark bridges, global minimizer proof, and initial hypercube separation.

## Source correspondence

- Equations `(\ref{eq:collision})`–`(\ref{eq:bin_mod_GA_alg})` and Algorithm 1 (`AFT_arxiv.tex`,
  Section 5).
- Equation `(\ref{eq:success})` and the translated Rastrigin benchmark
  (`AFT_arxiv.tex`, Section 6).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

/-! ### Time-discretized Boltzmann collision and label-switching schemes -/

/-- Time-discretized Boltzmann collision step `(\ref{eq:collision})`:
`f_λ^{n+1}(x) = (1 - h / ε) f_λ^n(x) + (h / ε) gain(x)`. -/
noncomputable def discreteCollisionStep {d : ℕ} (h ε : ℝ)
    (f gain : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - h / ε) * f x + (h / ε) * gain x

/-- When the time step equals the relaxation scale (`h = ε ≠ 0`), `discreteCollisionStep` reduces
purely to the gain operator `gain(x)`. -/
theorem discreteCollisionStep_eq_gain {d : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (f gain : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discreteCollisionStep ε ε f gain x = gain x := by
  simp [discreteCollisionStep, div_self hε]

/-- Nonnegativity preservation for the discrete Boltzmann collision step under the CFL condition
`0 ≤ h / ε ≤ 1`. -/
theorem discreteCollisionStep_nonneg {d : ℕ} {h ε : ℝ}
    {f gain : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h_nonneg : 0 ≤ h / ε) (h_le : h / ε ≤ 1)
    (hf : 0 ≤ f x) (hgain : 0 ≤ gain x) :
    0 ≤ discreteCollisionStep h ε f gain x := by
  rw [discreteCollisionStep]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h_le) hf) (mul_nonneg h_nonneg hgain)

/-- Exact mass conservation for the discrete Boltzmann collision step: whenever `gain` has the
same total mass as `f`, `discreteCollisionStep h ε f gain` preserves `speciesMass`. -/
theorem speciesMass_discreteCollisionStep {d : ℕ} (h ε : ℝ)
    {f gain : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f volume) (hgain : Integrable gain volume)
    (hmass : speciesMass gain = speciesMass f) :
    speciesMass (discreteCollisionStep h ε f gain) = speciesMass f := by
  rw [speciesMass_def]
  have heq : discreteCollisionStep h ε f gain =
      fun x ↦ (1 - h / ε) * f x + (h / ε) * gain x := rfl
  rw [heq, integral_add (hf.const_mul (1 - h / ε)) (hgain.const_mul (h / ε)),
    integral_const_mul, integral_const_mul, ← speciesMass_def, ← speciesMass_def, hmass]
  ring

/-- Discrete follower label-switching update `(\ref{eq:lambda_evolution})`:
`f₀^{n+1}(x) = (1 - ε π_{F→L}(x)) f₀^n(x) + ε π_{L→F}(x) f₁^n(x)`. -/
def discreteLabelStepF {d : ℕ} (ε : ℝ)
    (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ε * π_FL x) * f₀ x + ε * π_LF x * f₁ x

/-- Discrete leader label-switching update `(\ref{eq:lambda_evolution})`:
`f₁^{n+1}(x) = (1 - ε π_{L→F}(x)) f₁^n(x) + ε π_{F→L}(x) f₀^n(x)`. -/
def discreteLabelStepL {d : ℕ} (ε : ℝ)
    (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ε * π_LF x) * f₁ x + ε * π_FL x * f₀ x

/-- Exact pointwise mass conservation for the discrete label-switching step:
`f₀^{n+1}(x) + f₁^{n+1}(x) = f₀^n(x) + f₁^n(x)`. -/
@[simp]
theorem discreteLabelStep_add {d : ℕ} (ε : ℝ)
    (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteLabelStepF ε π_LF π_FL f₀ f₁ x + discreteLabelStepL ε π_LF π_FL f₀ f₁ x =
      f₀ x + f₁ x := by
  simp only [discreteLabelStepF, discreteLabelStepL]
  ring

/-- Nonnegativity preservation for the discrete follower density under the CFL condition
`ε π_{F→L}(x) ≤ 1` and `0 ≤ ε π_{L→F}(x)`. -/
theorem discreteLabelStepF_nonneg {d : ℕ} {ε : ℝ}
    {π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hFL : ε * π_FL x ≤ 1) (hLF : 0 ≤ ε * π_LF x)
    (hf₀ : 0 ≤ f₀ x) (hf₁ : 0 ≤ f₁ x) :
    0 ≤ discreteLabelStepF ε π_LF π_FL f₀ f₁ x := by
  rw [discreteLabelStepF]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hFL) hf₀) (mul_nonneg hLF hf₁)

/-- Nonnegativity preservation for the discrete leader density under the CFL condition
`ε π_{L→F}(x) ≤ 1` and `0 ≤ ε π_{F→L}(x)`. -/
theorem discreteLabelStepL_nonneg {d : ℕ} {ε : ℝ}
    {π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hLF : ε * π_LF x ≤ 1) (hFL : 0 ≤ ε * π_FL x)
    (hf₀ : 0 ≤ f₀ x) (hf₁ : 0 ≤ f₁ x) :
    0 ≤ discreteLabelStepL ε π_LF π_FL f₀ f₁ x := by
  rw [discreteLabelStepL]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hLF) hf₁) (mul_nonneg hFL hf₀)

/-- Spatial follower density update operator `f₀^{n+1}` for the discrete label-switching scheme
`(\ref{eq:lambda_evolution})`. -/
def discreteLabelSpatialStepF {d : ℕ} (ε : ℝ)
    (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  discreteLabelStepF ε π_LF π_FL f₀ f₁

/-- Spatial leader density update operator `f₁^{n+1}` for the discrete label-switching scheme
`(\ref{eq:lambda_evolution})`. -/
def discreteLabelSpatialStepL {d : ℕ} (ε : ℝ)
    (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  discreteLabelStepL ε π_LF π_FL f₀ f₁

/-- Coupled spatial density iterates `(f₀^n, f₁^n)` of the discrete label-switching scheme
`(\ref{eq:lambda_evolution})` starting from `(f₀, f₁)`. -/
def discreteLabelSpatialIter {d : ℕ} (ε : ℝ)
    (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℕ → (EuclideanSpace ℝ (Fin d) → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ)
  | 0 => (f₀, f₁)
  | n + 1 =>
      let p := discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n
      (discreteLabelSpatialStepF ε π_LF π_FL p.1 p.2,
        discreteLabelSpatialStepL ε π_LF π_FL p.1 p.2)

/-- Exact pointwise total-density conservation `f₀^n(x) + f₁^n(x) = f₀(x) + f₁(x)` along the
coupled spatial label-switching iteration `(\ref{eq:lambda_evolution})`. -/
theorem discreteLabelSpatialIter_add {d : ℕ} (ε : ℝ)
    (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).1 x +
      (discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).2 x =
      f₀ x + f₁ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [discreteLabelSpatialIter, discreteLabelSpatialStepF,
        discreteLabelSpatialStepL, discreteLabelStep_add]
      exact ih

/-- Exact geometric error decay for the spatial leader density iterate `f₁^n(x)` around the
local stationary equilibrium density `ρ₁^∞(x) (f₀(x) + f₁(x))`. -/
theorem discreteLabelSpatialIter_leader_sub_stationary {d : ℕ} {ε : ℝ}
    {π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ}
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hsum : π_LF x + π_FL x ≠ 0) (n : ℕ) :
    (discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).2 x -
        stationaryLeaderFraction (π_LF x) (π_FL x) * (f₀ x + f₁ x) =
      (1 - ε * (π_LF x + π_FL x)) ^ n *
        (f₁ x - stationaryLeaderFraction (π_LF x) (π_FL x) * (f₀ x + f₁ x)) := by
  set g := f₀ x + f₁ x
  set r := stationaryLeaderFraction (π_LF x) (π_FL x)
  induction n with
  | zero => simp [discreteLabelSpatialIter, r, g]
  | succ n ih =>
      have hmass :
          (discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).1 x =
            g - (discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).2 x := by
        linarith [discreteLabelSpatialIter_add ε π_LF π_FL f₀ f₁ n x]
      have hbal :
          ε * π_FL x * (g - r * g) - ε * π_LF x * (r * g) = 0 := by
        dsimp only [r]
        rw [stationaryLeaderFraction_def]
        field_simp [hsum]
        ring
      simp only [discreteLabelSpatialIter, discreteLabelSpatialStepL, discreteLabelStepL,
        pow_succ']
      rw [hmass]
      have hstep :
          (1 - ε * π_LF x) * (discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).2 x +
              ε * π_FL x * (g - (discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).2 x) -
            r * g =
          (1 - ε * (π_LF x + π_FL x)) *
            ((discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).2 x - r * g) := by
        linear_combination hbal
      rw [hstep, ih]
      ring

/-- Pointwise geometric convergence of the discrete spatial leader density iterate `f₁^n(x)` to
`ρ₁^∞(x) (f₀(x) + f₁(x))` whenever `0 < ε (π_LF(x) + π_FL(x)) < 2`. -/
theorem tendsto_discreteLabelSpatialIter_leader {d : ℕ} {ε : ℝ}
    {π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ}
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hpos : 0 < ε * (π_LF x + π_FL x)) (hlt : ε * (π_LF x + π_FL x) < 2) :
    Tendsto (fun n : ℕ ↦ (discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).2 x) atTop
      (𝓝 (stationaryLeaderFraction (π_LF x) (π_FL x) * (f₀ x + f₁ x))) := by
  have hsum : π_LF x + π_FL x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have habs : |1 - ε * (π_LF x + π_FL x)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hpow : Tendsto (fun n : ℕ ↦ (1 - ε * (π_LF x + π_FL x)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  set l := stationaryLeaderFraction (π_LF x) (π_FL x) * (f₀ x + f₁ x)
  have hlim :
      Tendsto (fun n : ℕ ↦ l + (1 - ε * (π_LF x + π_FL x)) ^ n * (f₁ x - l))
        atTop (𝓝 l) := by
    simpa using tendsto_const_nhds.add (hpow.mul_const _)
  refine hlim.congr fun n ↦ ?_
  linarith [discreteLabelSpatialIter_leader_sub_stationary (ε := ε) f₀ f₁ hsum n]

/-- Pointwise geometric convergence of the discrete spatial follower density iterate `f₀^n(x)` to
`ρ₀^∞(x) (f₀(x) + f₁(x))` whenever `0 < ε (π_LF(x) + π_FL(x)) < 2`. -/
theorem tendsto_discreteLabelSpatialIter_follower {d : ℕ} {ε : ℝ}
    {π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ}
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hpos : 0 < ε * (π_LF x + π_FL x)) (hlt : ε * (π_LF x + π_FL x) < 2) :
    Tendsto (fun n : ℕ ↦ (discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).1 x) atTop
      (𝓝 (stationaryFollowerFraction (π_LF x) (π_FL x) * (f₀ x + f₁ x))) := by
  have hsum : π_LF x + π_FL x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hlead := tendsto_discreteLabelSpatialIter_leader (ε := ε) f₀ f₁ hpos hlt
  have hsub :
      Tendsto (fun n : ℕ ↦
        (f₀ x + f₁ x) - (discreteLabelSpatialIter ε π_LF π_FL f₀ f₁ n).2 x)
        atTop (𝓝 ((f₀ x + f₁ x) - stationaryLeaderFraction (π_LF x) (π_FL x) * (f₀ x + f₁ x))) :=
    tendsto_const_nhds.sub hlead
  have hlim_eq :
      (f₀ x + f₁ x) - stationaryLeaderFraction (π_LF x) (π_FL x) * (f₀ x + f₁ x) =
        stationaryFollowerFraction (π_LF x) (π_FL x) * (f₀ x + f₁ x) := by
    have h1 := stationary_fractions_sum_one hsum
    calc
      (f₀ x + f₁ x) - stationaryLeaderFraction (π_LF x) (π_FL x) * (f₀ x + f₁ x)
        = (1 - stationaryLeaderFraction (π_LF x) (π_FL x)) * (f₀ x + f₁ x) := by ring
      _ = stationaryFollowerFraction (π_LF x) (π_FL x) * (f₀ x + f₁ x) := by
            congr 1; linarith
  rw [hlim_eq] at hsub
  refine hsub.congr fun n ↦ ?_
  linarith [discreteLabelSpatialIter_add ε π_LF π_FL f₀ f₁ n x]

/-- Discrete constant-rate leader-fraction iteration
`ρ₁^{n+1} = (1 - ε π_LF) ρ₁^n + ε π_FL (1 - ρ₁^n)` starting from initial leader fraction `ρ₁₀`. -/
def discreteLeaderFractionIter (ε π_LF π_FL ρ₁₀ : ℝ) : ℕ → ℝ
  | 0 => ρ₁₀
  | n + 1 =>
      let r := discreteLeaderFractionIter ε π_LF π_FL ρ₁₀ n
      (1 - ε * π_LF) * r + ε * π_FL * (1 - r)

/-- Exact closed-form error decay for the discrete constant-rate label-switching iteration:
`ρ₁^n - ρ₁^∞ = (1 - ε(π_LF + π_FL))^n (ρ₁₀ - ρ₁^∞)`. -/
theorem discreteLeaderFractionIter_sub_stationary {ε π_LF π_FL ρ₁₀ : ℝ}
    (hsum : π_LF + π_FL ≠ 0) (n : ℕ) :
    discreteLeaderFractionIter ε π_LF π_FL ρ₁₀ n - stationaryLeaderFraction π_LF π_FL =
      (1 - ε * (π_LF + π_FL)) ^ n * (ρ₁₀ - stationaryLeaderFraction π_LF π_FL) := by
  induction n with
  | zero => simp [discreteLeaderFractionIter]
  | succ n ih =>
      simp only [discreteLeaderFractionIter, pow_succ']
      have hbal : ε * π_FL * (1 - stationaryLeaderFraction π_LF π_FL) -
          ε * π_LF * stationaryLeaderFraction π_LF π_FL = 0 := by
        rw [stationaryLeaderFraction_def]
        field_simp [hsum]
        ring
      have hstep :
          (1 - ε * π_LF) * discreteLeaderFractionIter ε π_LF π_FL ρ₁₀ n +
              ε * π_FL * (1 - discreteLeaderFractionIter ε π_LF π_FL ρ₁₀ n) -
            stationaryLeaderFraction π_LF π_FL =
          (1 - ε * (π_LF + π_FL)) *
            (discreteLeaderFractionIter ε π_LF π_FL ρ₁₀ n -
              stationaryLeaderFraction π_LF π_FL) := by
        linear_combination hbal
      rw [hstep, ih]
      ring

/-- Geometric convergence of the discrete label-switching leader fraction `ρ₁^n → ρ₁^∞` as
`n → ∞` whenever `0 < ε (π_LF + π_FL) < 2`. -/
theorem tendsto_discreteLeaderFractionIter {ε π_LF π_FL : ℝ}
    (hpos : 0 < ε * (π_LF + π_FL)) (hlt : ε * (π_LF + π_FL) < 2) (ρ₁₀ : ℝ) :
    Tendsto (discreteLeaderFractionIter ε π_LF π_FL ρ₁₀) atTop
      (𝓝 (stationaryLeaderFraction π_LF π_FL)) := by
  have hsum : π_LF + π_FL ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have habs : |1 - ε * (π_LF + π_FL)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hpow : Tendsto (fun n : ℕ ↦ (1 - ε * (π_LF + π_FL)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hlim :
      Tendsto (fun n : ℕ ↦
        stationaryLeaderFraction π_LF π_FL +
          (1 - ε * (π_LF + π_FL)) ^ n * (ρ₁₀ - stationaryLeaderFraction π_LF π_FL))
        atTop (𝓝 (stationaryLeaderFraction π_LF π_FL)) := by
    simpa using tendsto_const_nhds.add (hpow.mul_const _)
  refine hlim.congr fun n ↦ ?_
  linarith [discreteLeaderFractionIter_sub_stationary (ε := ε) (ρ₁₀ := ρ₁₀) hsum n]

/-! ### Algorithm 1 Nanbu particle update and stopping / success criteria -/

/-- Empirical Gibbs–Boltzmann softmin consensus estimator `xHat^n` computed from an `N`-particle
ensemble `x : Fin N → EuclideanSpace ℝ (Fin d)` at inverse temperature `α` (Algorithm 1, steps 2
and 3(b)). -/
noncomputable def empiricalConsensusPoint {d N : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ConsensusBased.softminPoint E α x

/-- Definitional expansion of `empiricalConsensusPoint`. -/
lemma empiricalConsensusPoint_def {d N : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalConsensusPoint E α x = ConsensusBased.softminPoint E α x :=
  rfl

/-- Nanbu leader position update `y_k^{n+1} = y_k^n + ν_L ε (xHat^n - y_k^n)` in Algorithm 1
(`(\ref{eq:bin_mod_GA_alg})`). -/
noncomputable def nanbuLeaderStep {d : ℕ} (ε ν_L : ℝ)
    (xHat y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y + (ν_L * ε) • (xHat - y)

/-- Nanbu agent position update `x_i^{n+1}` in Algorithm 1 (`(\ref{eq:bin_mod_GA_alg})`) using
the updated leader position `yNext = nanbuLeaderStep ε ν_L xHat y`. -/
noncomputable def nanbuAgentStep {d : ℕ} (kind : DiffusionKind) (ε ν_F ν_L σ_F : ℝ)
    (xHat x y ξ : EuclideanSpace ℝ (Fin d)) (lam : Fin 2) : EuclideanSpace ℝ (Fin d) :=
  let yNext := nanbuLeaderStep ε ν_L xHat y
  x + (ν_F * ε) • (yNext - x) +
    (σ_F * Real.sqrt ε * (1 - (lam : ℝ))) •
      WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp) +
    (ε * ν_L * (lam : ℝ)) • (xHat - x)

/-- Follower specialization (`λ = 0`) of the Algorithm 1 Nanbu agent update
`(\ref{eq:bin_mod_GA_alg})`. -/
@[simp]
theorem nanbuAgentStep_follower {d : ℕ} (kind : DiffusionKind) (ε ν_F ν_L σ_F : ℝ)
    (xHat x y ξ : EuclideanSpace ℝ (Fin d)) :
    nanbuAgentStep kind ε ν_F ν_L σ_F xHat x y ξ 0 =
      x + (ν_F * ε) • (nanbuLeaderStep ε ν_L xHat y - x) +
        (σ_F * Real.sqrt ε) • WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp) := by
  simp [nanbuAgentStep]

/-- Leader specialization (`λ = 1`) of the Algorithm 1 Nanbu agent update
`(\ref{eq:bin_mod_GA_alg})`. -/
@[simp]
theorem nanbuAgentStep_leader {d : ℕ} (kind : DiffusionKind) (ε ν_F ν_L σ_F : ℝ)
    (xHat x y ξ : EuclideanSpace ℝ (Fin d)) :
    nanbuAgentStep kind ε ν_F ν_L σ_F xHat x y ξ 1 =
      x + (ν_F * ε) • (nanbuLeaderStep ε ν_L xHat y - x) +
        (ε * ν_L) • (xHat - x) := by
  simp [nanbuAgentStep]

/-- Algorithm 1 stall criterion `‖xHat^{n+1} - xHat^n‖_∞ ≤ δ_stall` (using the `ℓ^∞` sup-norm on
coordinates of `Fin d`). -/
def isStallStep {d : ℕ} (xHatPrev xHatNext : EuclideanSpace ℝ (Fin d)) (δStall : ℝ) : Prop :=
  ∀ i : Fin d, |xHatNext.ofLp i - xHatPrev.ofLp i| ≤ δStall

/-- Zero displacement `xHatNext = xHatPrev` satisfies the Algorithm 1 stall criterion whenever
`0 ≤ δStall`. -/
theorem isStallStep_self {d : ℕ} (xHat : EuclideanSpace ℝ (Fin d)) {δStall : ℝ}
    (hδ : 0 ≤ δStall) :
    isStallStep xHat xHat δStall := by
  intro i
  simpa using hδ

/-- Section 6 validation success criterion `(\ref{eq:success})`: `‖xHat - xBar‖_∞ ≤ 0.25`. -/
def isSuccessfulRun {d : ℕ} (xHat xBar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, |xHat.ofLp i - xBar.ofLp i| ≤ (1 / 4 : ℝ)

/-- Exact recovery `xHat = xBar` satisfies the Section 6 validation success criterion
`(\ref{eq:success})`. -/
@[simp]
theorem isSuccessfulRun_self {d : ℕ} (xBar : EuclideanSpace ℝ (Fin d)) :
    isSuccessfulRun xBar xBar := by
  intro i
  simp

/-! ### Translated Rastrigin benchmark objective (Section 6) -/

/-- Translated `d`-dimensional Rastrigin benchmark objective from Section 6:
`E(x) = 10 d + ∑_{i=1}^d ((x_i - xBar_i)^2 - 10 cos(2 π (x_i - xBar_i)))`. -/
noncomputable def translatedRastrigin {d : ℕ}
    (xBar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  10 * (d : ℝ) +
    ∑ i : Fin d, ((x.ofLp i - xBar.ofLp i) ^ 2 -
      10 * Real.cos (2 * Real.pi * (x.ofLp i - xBar.ofLp i)))

/-- Coordinate-sum bridge expressing `translatedRastrigin` via `Optimization.rastriginCoord`. -/
theorem translatedRastrigin_eq_sum_rastriginCoord {d : ℕ}
    (xBar x : EuclideanSpace ℝ (Fin d)) :
    translatedRastrigin xBar x =
      ∑ i : Fin d, (Optimization.rastriginCoord (x.ofLp i - xBar.ofLp i) + 10) := by
  rw [translatedRastrigin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [Optimization.rastriginCoord_def]
  ring

/-- Dimension-normalized bridge expressing `translatedRastrigin` in terms of
`Optimization.rastriginNormalized` for `0 < d`. -/
theorem translatedRastrigin_eq_rastriginNormalized {d : ℕ} (hd : 0 < d)
    (xBar x : EuclideanSpace ℝ (Fin d)) :
    translatedRastrigin xBar x =
      (d : ℝ) * (Optimization.rastriginNormalized (x - xBar) + 10) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [translatedRastrigin_eq_sum_rastriginCoord, Optimization.rastriginNormalized_def,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
  congr 1

/-- Global nonnegativity of the translated Rastrigin function: `0 ≤ translatedRastrigin xBar x`
for every `x ∈ ℝ^d`. -/
theorem translatedRastrigin_nonneg {d : ℕ} (xBar x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ translatedRastrigin xBar x := by
  rw [translatedRastrigin]
  have hterm (i : Fin d) :
      0 ≤ (x.ofLp i - xBar.ofLp i) ^ 2 -
        10 * Real.cos (2 * Real.pi * (x.ofLp i - xBar.ofLp i)) + 10 := by
    have hcos : Real.cos (2 * Real.pi * (x.ofLp i - xBar.ofLp i)) ≤ 1 := Real.cos_le_one _
    nlinarith [sq_nonneg (x.ofLp i - xBar.ofLp i)]
  have hsum :
      0 ≤ ∑ i : Fin d,
        ((x.ofLp i - xBar.ofLp i) ^ 2 -
          10 * Real.cos (2 * Real.pi * (x.ofLp i - xBar.ofLp i)) + 10) :=
    Finset.sum_nonneg fun i _ ↦ hterm i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  linarith

/-- At the target shift `x = xBar`, the translated Rastrigin objective vanishes:
`translatedRastrigin xBar xBar = 0`. -/
@[simp]
theorem translatedRastrigin_self {d : ℕ} (xBar : EuclideanSpace ℝ (Fin d)) :
    translatedRastrigin xBar xBar = 0 := by
  simp [translatedRastrigin]
  ring

/-- Unique global minimizer characterization for the translated Rastrigin objective:
`translatedRastrigin xBar x = 0 ↔ x = xBar`. -/
theorem translatedRastrigin_eq_zero_iff {d : ℕ} (xBar x : EuclideanSpace ℝ (Fin d)) :
    translatedRastrigin xBar x = 0 ↔ x = xBar := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ translatedRastrigin_self xBar⟩
  rw [translatedRastrigin] at h0
  have hterm (i : Fin d) :
      0 ≤ (x.ofLp i - xBar.ofLp i) ^ 2 -
        10 * Real.cos (2 * Real.pi * (x.ofLp i - xBar.ofLp i)) + 10 := by
    have hcos : Real.cos (2 * Real.pi * (x.ofLp i - xBar.ofLp i)) ≤ 1 := Real.cos_le_one _
    nlinarith [sq_nonneg (x.ofLp i - xBar.ofLp i)]
  have hsum_eq :
      ∑ i : Fin d,
        ((x.ofLp i - xBar.ofLp i) ^ 2 -
          10 * Real.cos (2 * Real.pi * (x.ofLp i - xBar.ofLp i)) + 10) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i).mp hsum_eq
  ext i
  have hi := hall i (Finset.mem_univ i)
  have hcos : Real.cos (2 * Real.pi * (x.ofLp i - xBar.ofLp i)) ≤ 1 := Real.cos_le_one _
  have hsq_zero : (x.ofLp i - xBar.ofLp i) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.ofLp i - xBar.ofLp i)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- For `0 < d`, the Section 6 Rastrigin global minimizer `xBar = (1, …, 1)` lies strictly outside
the initial hypercube `[-4.12, 0]^d` (`AFT_arxiv.tex:876-880`). -/
theorem rastriginTarget_notMem_initialHypercube {d : ℕ} (hd : 0 < d) :
    (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) ∉
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-4.12 : ℝ) 0} := by
  intro hmem
  have h0 := hmem ⟨0, hd⟩
  simp only [Set.mem_Icc] at h0
  linarith

/-- Symmetric transition rates `π_{L→F} = π_{F→L} = 1 / 5` yield stationary leader fraction
`ρ₁^∞ = 1 / 2`. -/
theorem section6_stationaryLeaderFraction :
    stationaryLeaderFraction (1 / 5 : ℝ) (1 / 5) = 1 / 2 := by
  rw [stationaryLeaderFraction_def]
  norm_num

/-- Symmetric transition rates `π_{L→F} = π_{F→L} = 1 / 5` yield stationary follower fraction
`ρ₀^∞ = 1 / 2`. -/
theorem section6_stationaryFollowerFraction :
    stationaryFollowerFraction (1 / 5 : ℝ) (1 / 5) = 1 / 2 := by
  rw [stationaryFollowerFraction_def]
  norm_num

end Papers.arxiv_2306_09199
