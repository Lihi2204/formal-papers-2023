module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Weidong Mei, Rui Zhang,
   "Multi-Active/Passive-IRS Enabled Wireless Information and Power Transfer: Active IRS
   Deployment and Performance Analysis", arXiv:2301.05469 (v2),
   https://arxiv.org/abs/2301.05469v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05469.WitComparison
public import Papers.arxiv_2301_05469.WitAsymptotics
public import Papers.arxiv_2301_05469.WptOptimization

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section V Numerical Setup Instantiation and Concrete Deployment Witnesses

This module instantiates the full system model and optimization theorems of `arXiv:2301.05469v2`
at the Section V benchmark parameters ($J = 7$, $d_B = 4\text{ m}$, $d_U = 4\text{ m}$,
$d_I = 10\text{ m}$, $\lambda = 0.087\text{ m}$, $\beta_0 = (\lambda / (4\pi))^2$, $\alpha = 2$,
$M = 10$, $N_a = 150$, $P_t = 30\text{ dBm} = 1\text{ W}$,
$P_a = -10\text{ dBm} = 10^{-4}\text{ W}$, $\sigma^2 = -60\text{ dBm} = 10^{-9}\text{ W}$) under
standard Lean axioms, proving:
1. Non-vacuity and strict positivity of all channel gains and constants under the Section V setup.
2. Verification of Case I ($C_a < C_t$) and the passive per-hop attenuation condition
   $N_p \kappa_I < 1$ for all $1 \le N_p \le 1444$.
3. Concrete separation between WIT and WPT optimal AIRS deployments ($l_1^\star < 7 = l_2^\star$ at
   $N_p = 100$) and superiority of the optimal multi-AIRS/PIRS design over both the middle-IRS
   benchmark (Scheme 1) and the all-PIRS benchmark (Scheme 2).
4. An unconditional, non-degenerate end-to-end physical model witness at $N_p = 100$ (`10 × 15` AIRS
   UPA, `10 × 10` PIRS UPAs, `10`-antenna BS ULA, half-wavelength spacing $d = \lambda / 2$, and
   circular complex Gaussian probability measure `complexGaussianMeasure`) connecting the
   stochastic expectation bridges, AIRS power constraint, global upper bounds, and strict
   separation/superiority inequalities.

## Main declarations

* **Section V simulation constants**: `simSurfaceCount`, `simBsAntennas`, `simAirsElements`,
  `simAirsGridX`, `simAirsGridX_def`, `simAirsGridZ`, `simAirsGridZ_def`, `simPirsGrid`,
  `simPirsGrid_def`, `simBsDist`, `simUserDist`, `simInterIrsDist`, `simWavelength`,
  `simPathLossExp`, `simRefPathGain`, `simTxPower`, `simAirsPower`, `simNoiseVar`, `simKappaB`,
  `simKappaI`, `simKappaU`, `simCt`, `simCa`.
* **Parameter verification**: `simRefPathGain_pos`, `simKappaB_eq`, `simKappaI_eq`, `simKappaU_eq`,
  `simCt_eq`, `simCa_eq`, `sim_case1_holds`, `sim_passive_attenuation_lt_one`,
  `simKappaI_bounds`, `simKappaB_bounds`.
* **Concrete deployment and performance witnesses**: `sim_wpt_optimal_index`,
  `sim_wit_optimal_index_Np100`, `sim_wit_wpt_optimal_indices_differ_Np100`,
  `sim_wit_beats_mid_and_allPassive_Np100`, `sim_wpt_beats_mid_and_allPassive_Np100`,
  `sim_nodeDim_eq_airs`, `sim_nodeDim_eq_pirs`, `sim_passive_nodeDim_eq`,
  `sim_physical_model_witness_Np100`.

## Source correspondence

Corresponds to Section V (`\label{Section:results}`, lines 510--535) of
`Deployment_CL_final.tex` (`arXiv:2301.05469v2`), instantiating
the end-to-end physical channel, Gaussian noise, beamforming, and deployment optimization model
of Sections II--IV at $N_p = 100$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05469

/-! ### 1. Section V Simulation Parameters -/

section SimulationConstants

/-- Number of IRS surfaces `J = 7` in Section V. -/
def simSurfaceCount : ℕ := 7

/-- Number of BS antennas `M = 10` in Section V. -/
def simBsAntennas : ℕ := 10

/-- Number of AIRS active reflecting elements `Na = 150` in Section V. -/
def simAirsElements : ℕ := 150

/-- Active IRS horizontal UPA grid dimension `Nx = 10` (`10 × 15 = 150`). -/
def simAirsGridX : ℕ := 10

/-- Definitional unfolding of `simAirsGridX`. -/
theorem simAirsGridX_def : simAirsGridX = 10 := by rfl

/-- Active IRS vertical UPA grid dimension `Nz = 15` (`10 × 15 = 150`). -/
def simAirsGridZ : ℕ := 15

/-- Definitional unfolding of `simAirsGridZ`. -/
theorem simAirsGridZ_def : simAirsGridZ = 15 := by rfl

/-- Passive IRS UPA grid dimension per axis `10` (`10 × 10 = 100` at `Np = 100`). -/
def simPirsGrid : ℕ := 10

/-- Definitional unfolding of `simPirsGrid`. -/
theorem simPirsGrid_def : simPirsGrid = 10 := by rfl

/-- BS-to-IRS 1 distance `dB = 4` m in Section V. -/
def simBsDist : ℝ := 4

/-- IRS `J`-to-user distance `dU = 4` m in Section V. -/
def simUserDist : ℝ := 4

/-- Inter-IRS distance `dI = 10` m in Section V. -/
def simInterIrsDist : ℝ := 10

/-- Carrier wavelength `λ = 0.087` m (at 3.5 GHz) in Section V. -/
noncomputable def simWavelength : ℝ := 87 / 1000

/-- Free-space LoS path-loss exponent `α = 2` in Section V. -/
def simPathLossExp : ℝ := 2

/-- Reference LoS path gain at 1 m: `β₀ = (λ / (4π)) ^ 2`. -/
noncomputable def simRefPathGain : ℝ := (simWavelength / (4 * Real.pi)) ^ 2

/-- BS transmit power `Pt = 30 dBm = 1` W in Section V. -/
def simTxPower : ℝ := 1

/-- Per-element AIRS amplification power budget `Pa = -10 dBm = 10⁻⁴` W in Section V. -/
noncomputable def simAirsPower : ℝ := 1 / 10000

/-- Noise variance `σ² = -60 dBm = 10⁻⁹` W in Section V. -/
noncomputable def simNoiseVar : ℝ := 1 / 1000000000

/-- BS-to-IRS 1 amplitude path gain `κB = pathGain β₀ dB α`. -/
noncomputable def simKappaB : ℝ := pathGain simRefPathGain simBsDist simPathLossExp

/-- Inter-IRS amplitude path gain `κI = pathGain β₀ dI α`. -/
noncomputable def simKappaI : ℝ := pathGain simRefPathGain simInterIrsDist simPathLossExp

/-- IRS `J`-to-user amplitude path gain `κU = pathGain β₀ dU α`. -/
noncomputable def simKappaU : ℝ := pathGain simRefPathGain simUserDist simPathLossExp

/-- BS-side effective power constant `Ct` under Section V parameters. -/
noncomputable def simCt : ℝ := channelConstCt simTxPower simBsAntennas simKappaB

/-- AIRS-side effective power constant `Ca` under Section V parameters. -/
noncomputable def simCa : ℝ := channelConstCa simAirsPower simAirsElements simKappaU

end SimulationConstants

/-! ### 2. Exact Algebraic Evaluation and Regime Verification -/

section SimulationVerification

/-- `simRefPathGain` is strictly positive. -/
theorem simRefPathGain_pos : 0 < simRefPathGain := by
  rw [simRefPathGain, simWavelength]
  positivity

/-- `simKappaB = simWavelength / (16 * π)`. -/
theorem simKappaB_eq : simKappaB = simWavelength / (16 * Real.pi) := by
  rw [simKappaB, pathGain_def, simRefPathGain, simBsDist, simPathLossExp,
    Real.sqrt_sq (by rw [simWavelength]; positivity),
    show (4 : ℝ) ^ ((2 : ℝ) / 2) = 4 by norm_num]
  ring

/-- `simKappaI = simWavelength / (40 * π)`. -/
theorem simKappaI_eq : simKappaI = simWavelength / (40 * Real.pi) := by
  rw [simKappaI, pathGain_def, simRefPathGain, simInterIrsDist, simPathLossExp,
    Real.sqrt_sq (by rw [simWavelength]; positivity),
    show (10 : ℝ) ^ ((2 : ℝ) / 2) = 10 by norm_num]
  ring

/-- `simKappaU = simWavelength / (16 * π)`. -/
theorem simKappaU_eq : simKappaU = simWavelength / (16 * Real.pi) := by
  rw [simKappaU, pathGain_def, simRefPathGain, simUserDist, simPathLossExp,
    Real.sqrt_sq (by rw [simWavelength]; positivity),
    show (4 : ℝ) ^ ((2 : ℝ) / 2) = 4 by norm_num]
  ring

/-- `simCt = (5 / 8) * simRefPathGain`. -/
theorem simCt_eq : simCt = (5 / 8 : ℝ) * simRefPathGain := by
  rw [simCt, channelConstCt_def, simTxPower, simBsAntennas, simKappaB_eq, simRefPathGain]
  push_cast; ring

/-- `simCa = (3 / 3200) * simRefPathGain`. -/
theorem simCa_eq : simCa = (3 / 3200 : ℝ) * simRefPathGain := by
  rw [simCa, channelConstCa_def, simAirsPower, simAirsElements, simKappaU_eq, simRefPathGain]
  push_cast; ring

/-- Case I (`Ca < Ct`) holds under the Section V simulation parameters (`3/3200 < 5/8`). -/
theorem sim_case1_holds : simCa < simCt := by
  rw [simCa_eq, simCt_eq]; linarith [simRefPathGain_pos]

/-- For every `Np ≤ 1444`, the per-hop passive gain `Np * κI < 1` holds in Section V. -/
theorem sim_passive_attenuation_lt_one {Np : ℕ} (hNp : Np ≤ 1444) :
    (Np : ℝ) * simKappaI < 1 := by
  rw [simKappaI_eq, simWavelength]
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hNp_real : (Np : ℝ) ≤ 1444 := by exact_mod_cast hNp
  have hden : 0 < 40 * Real.pi := by linarith
  rw [← mul_div_assoc, div_lt_one hden]
  linarith

/-- Numeric enclosure `69232 / 100000000 < simKappaI` and `simKappaI < 69235 / 100000000`. -/
theorem simKappaI_bounds :
    (69232 / 100000000 : ℝ) < simKappaI ∧ simKappaI < (69235 / 100000000 : ℝ) := by
  rw [simKappaI_eq, simWavelength]
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

/-- Numeric enclosure `173080 / 100000000 < simKappaB` and `simKappaB < 173087 / 100000000`. -/
theorem simKappaB_bounds :
    (173080 / 100000000 : ℝ) < simKappaB ∧ simKappaB < (173087 / 100000000 : ℝ) := by
  rw [simKappaB_eq, simWavelength]
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

end SimulationVerification

/-! ### 3. Concrete WIT vs WPT Deployment Witnesses at `Np = 100` -/

section ConcreteDeploymentWitnesses

private lemma sim_params_pos :
    0 < simKappaB ∧ 0 < simKappaI ∧ 0 < simCa ∧ 0 < simCt ∧ 0 < simNoiseVar ∧
      (100 : ℝ) * simKappaI < 1 ∧
      simCa = (3 / 51200 : ℝ) * (16 * simKappaB) ^ 2 ∧
      simCt = (5 / 128 : ℝ) * (16 * simKappaB) ^ 2 := by
  have hκB_pos : 0 < simKappaB := by linarith [simKappaB_bounds.1]
  have hκI_pos : 0 < simKappaI := by linarith [simKappaI_bounds.1]
  have hCa_pos : 0 < simCa := by rw [simCa_eq]; have := simRefPathGain_pos; positivity
  have hCt_pos : 0 < simCt := by rw [simCt_eq]; have := simRefPathGain_pos; positivity
  have hσ_pos : 0 < simNoiseVar := by rw [simNoiseVar]; norm_num
  exact ⟨hκB_pos, hκI_pos, hCa_pos, hCt_pos, hσ_pos, sim_passive_attenuation_lt_one (by decide),
    by rw [simCa_eq, simKappaB_eq, simRefPathGain]; ring,
    by rw [simCt_eq, simKappaB_eq, simRefPathGain]; ring⟩

private noncomputable def simGammaCrossPoly (a b : ℕ) (kB kI : ℝ) : ℝ :=
  ((3 / 51200 : ℝ) * (16 * kB) ^ 2) * ((5 / 128 : ℝ) * (16 * kB) ^ 2) * (150 : ℝ) *
    ((100 : ℝ) * kI) ^ 12 *
    ((1 / 1000000000 : ℝ) * ((3 / 51200 : ℝ) * (16 * kB) ^ 2) * ((100 : ℝ) * kI) ^ a +
      (1 / 1000000000 : ℝ) * (((5 / 128 : ℝ) * (16 * kB) ^ 2) * ((100 : ℝ) * kI) ^ b +
        (1 / 1000000000 : ℝ)))

private lemma simGammaCrossPoly_strictMono (a : ℕ) {b : ℕ} (hb : 1 ≤ b) {kB₁ kB₂ kI₁ kI₂ : ℝ}
    (hkB1 : 0 < kB₁) (hkB : kB₁ < kB₂) (hkI1 : 0 < kI₁) (hkI : kI₁ < kI₂) :
    simGammaCrossPoly a b kB₁ kI₁ < simGammaCrossPoly a b kB₂ kI₂ := by
  dsimp only [simGammaCrossPoly]
  have hb0 : b ≠ 0 := by omega
  have h1 :
      (1 / 1000000000 : ℝ) * ((3 / 51200 : ℝ) * (16 * kB₁) ^ 2) * ((100 : ℝ) * kI₁) ^ a ≤
        (1 / 1000000000 : ℝ) * ((3 / 51200 : ℝ) * (16 * kB₂) ^ 2) * ((100 : ℝ) * kI₂) ^ a := by
    gcongr
  have h2 :
      (1 / 1000000000 : ℝ) * (((5 / 128 : ℝ) * (16 * kB₁) ^ 2) * ((100 : ℝ) * kI₁) ^ b +
          (1 / 1000000000 : ℝ)) <
        (1 / 1000000000 : ℝ) * (((5 / 128 : ℝ) * (16 * kB₂) ^ 2) * ((100 : ℝ) * kI₂) ^ b +
          (1 / 1000000000 : ℝ)) := by
    gcongr
  have hsum := add_lt_add_of_le_of_lt h1 h2
  gcongr

private lemma sim_gammaOpt_four_lt_five :
    gammaOpt simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount 4 <
      gammaOpt simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount 5 := by
  obtain ⟨hκB_pos, hκI_pos, _, _, _, _, hCa_val, hCt_val⟩ := sim_params_pos
  have hκB_lo := simKappaB_bounds.1
  have hκB_hi := simKappaB_bounds.2
  have hκI_lo := simKappaI_bounds.1
  have hκI_hi := simKappaI_bounds.2
  rw [gammaOpt_def, gammaOpt_def, hCa_val, hCt_val, simAirsElements, simSurfaceCount, simNoiseVar]
  push_cast
  have hd4 : 0 < (1 / 1000000000 : ℝ) * ((3 / 51200 : ℝ) * (16 * simKappaB) ^ 2) *
      ((100 : ℝ) * simKappaI) ^ 6 +
      (1 / 1000000000 : ℝ) * (((5 / 128 : ℝ) * (16 * simKappaB) ^ 2) *
        ((100 : ℝ) * simKappaI) ^ 6 + (1 / 1000000000 : ℝ)) := by positivity
  have hd5 : 0 < (1 / 1000000000 : ℝ) * ((3 / 51200 : ℝ) * (16 * simKappaB) ^ 2) *
      ((100 : ℝ) * simKappaI) ^ 4 +
      (1 / 1000000000 : ℝ) * (((5 / 128 : ℝ) * (16 * simKappaB) ^ 2) *
        ((100 : ℝ) * simKappaI) ^ 8 + (1 / 1000000000 : ℝ)) := by positivity
  rw [div_lt_div_iff₀ hd4 hd5]
  have h_lhs :
      simGammaCrossPoly 4 8 simKappaB simKappaI <
        simGammaCrossPoly 4 8 (173087 / 100000000) (69235 / 100000000) :=
    simGammaCrossPoly_strictMono 4 (by decide) hκB_pos hκB_hi hκI_pos hκI_hi
  have h_rhs :
      simGammaCrossPoly 6 6 (173080 / 100000000) (69232 / 100000000) <
        simGammaCrossPoly 6 6 simKappaB simKappaI :=
    simGammaCrossPoly_strictMono 6 (by decide) (by norm_num) hκB_lo (by norm_num) hκI_lo
  have h_mid :
      simGammaCrossPoly 4 8 (173087 / 100000000) (69235 / 100000000) <
        simGammaCrossPoly 6 6 (173080 / 100000000) (69232 / 100000000) := by
    dsimp only [simGammaCrossPoly]; norm_num
  exact h_lhs.trans (h_mid.trans h_rhs)

/-- In WPT, the optimal AIRS index in Section V is always `l₂⋆ = 7`. -/
theorem sim_wpt_optimal_index : wptOptimalIndex simSurfaceCount = 7 := by
  rw [wptOptimalIndex_def]; rfl

/-- At `Np = 100` under the Section V parameters, the optimal WIT deployment index satisfies
`4 < l₁⋆ < 7` (specifically `l₁⋆ ∈ {5, 6}`), strictly separating WIT from WPT (`l₂⋆ = 7`) and
from the middle-IRS benchmark (`l = 4`). -/
theorem sim_wit_optimal_index_Np100 :
    4 < witOptimalIndex simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount ∧
      witOptimalIndex simCa simCt simNoiseVar simKappaI
        simAirsElements 100 simSurfaceCount < 7 := by
  obtain ⟨hκB_pos, hκI_pos, hCa_pos, hCt_pos, hσ_pos, hlt1, hCa_val, hCt_val⟩ := sim_params_pos
  have hκB_lo := simKappaB_bounds.1
  have hκB_hi := simKappaB_bounds.2
  have hκI_lo := simKappaI_bounds.1
  have hκI_hi := simKappaI_bounds.2
  have hopt_max5 := witOptimalIndex_global_max hCa_pos hCt_pos hσ_pos hκI_pos
    (by decide : 1 ≤ simAirsElements) (by decide : 1 ≤ 100) hlt1
    (by decide : 1 ≤ 5) (by decide : 5 ≤ simSurfaceCount)
  have hopt_max6 := witOptimalIndex_global_max hCa_pos hCt_pos hσ_pos hκI_pos
    (by decide : 1 ≤ simAirsElements) (by decide : 1 ≤ 100) hlt1
    (by decide : 1 ≤ 6) (by decide : 6 ≤ simSurfaceCount)
  set lOpt := witOptimalIndex simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount
  have hlOpt_mem := witOptimalIndex_mem_Icc (σSq := simNoiseVar) (Na := simAirsElements)
    hCa_pos hCt_pos hκI_pos (by decide : 1 ≤ simSurfaceCount) (by decide : 1 ≤ 100) hlt1
  have hγ4_lt_γ5 := sim_gammaOpt_four_lt_five
  have hγ7_lt_γ6 :
      gammaOpt simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount 7 <
        gammaOpt simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount 6 := by
    rw [gammaOpt_def, gammaOpt_def, hCa_val, hCt_val, simAirsElements, simSurfaceCount, simNoiseVar]
    push_cast
    have hd7 : 0 < (1 / 1000000000 : ℝ) * ((3 / 51200 : ℝ) * (16 * simKappaB) ^ 2) *
        ((100 : ℝ) * simKappaI) ^ 0 +
        (1 / 1000000000 : ℝ) * (((5 / 128 : ℝ) * (16 * simKappaB) ^ 2) *
          ((100 : ℝ) * simKappaI) ^ 12 + (1 / 1000000000 : ℝ)) := by positivity
    have hd6 : 0 < (1 / 1000000000 : ℝ) * ((3 / 51200 : ℝ) * (16 * simKappaB) ^ 2) *
        ((100 : ℝ) * simKappaI) ^ 2 +
        (1 / 1000000000 : ℝ) * (((5 / 128 : ℝ) * (16 * simKappaB) ^ 2) *
          ((100 : ℝ) * simKappaI) ^ 10 + (1 / 1000000000 : ℝ)) := by positivity
    rw [div_lt_div_iff₀ hd7 hd6]
    have h_lhs :
        simGammaCrossPoly 2 10 simKappaB simKappaI <
          simGammaCrossPoly 2 10 (173087 / 100000000) (69235 / 100000000) :=
      simGammaCrossPoly_strictMono 2 (by decide) hκB_pos hκB_hi hκI_pos hκI_hi
    have h_rhs :
        simGammaCrossPoly 0 12 (173080 / 100000000) (69232 / 100000000) <
          simGammaCrossPoly 0 12 simKappaB simKappaI :=
      simGammaCrossPoly_strictMono 0 (by decide) (by norm_num) hκB_lo (by norm_num) hκI_lo
    have h_mid :
        simGammaCrossPoly 2 10 (173087 / 100000000) (69235 / 100000000) <
          simGammaCrossPoly 0 12 (173080 / 100000000) (69232 / 100000000) := by
      dsimp only [simGammaCrossPoly]; norm_num
    exact h_lhs.trans (h_mid.trans h_rhs)
  have hne7 : lOpt ≠ 7 := by
    intro h7
    have h7_lt : gammaOpt simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount 7 <
        gammaOpt simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount lOpt :=
      hγ7_lt_γ6.trans_le hopt_max6
    rw [h7] at h7_lt
    exact lt_irrefl _ h7_lt
  have hgt4 : 4 < lOpt := by
    by_contra hle4
    push Not at hle4
    have hle_γ4 : gammaOpt simCa simCt simNoiseVar simKappaI simAirsElements 100
        simSurfaceCount lOpt ≤
        gammaOpt simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount 4 := by
      rcases eq_or_lt_of_le hle4 with heq4 | hlt4
      · rw [heq4]
      · have hanti := witDenomGReal_strictAntiOn_Iic hCa_pos hCt_pos
          (one_ne_zero (α := ℝ)) hκI_pos (by decide : 1 ≤ 100)
          (by decide : 1 ≤ simSurfaceCount) hlt1
        have h4_le_lT : (4 : ℝ) ≤ witContinuousOptIndex simCa simCt simKappaI 100
            simSurfaceCount := by
          rw [witContinuousOptIndex_eq_four_log hκI_pos (by decide : 1 ≤ 100) simSurfaceCount,
            simSurfaceCount, simCa_eq, simCt_eq]
          have hβ := simRefPathGain_pos
          have hratio : ((3 / 3200 : ℝ) * simRefPathGain) / ((5 / 8 : ℝ) * simRefPathGain) =
              (3 / 2000 : ℝ) := by field_simp [hβ.ne']; norm_num
          rw [hratio]
          have hlog_neg : Real.log ((100 : ℝ) * simKappaI) < 0 :=
            Real.log_neg (by linarith) hlt1
          have hlog_num : Real.log (3 / 2000 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
          have hdiv_pos : 0 < Real.log (3 / 2000 : ℝ) / (4 * Real.log ((100 : ℝ) * simKappaI)) :=
            div_pos_of_neg_of_neg hlog_num (by linarith)
          push_cast
          linarith
        rw [gammaOpt_le_gammaOpt_iff_witDenomG_le hCa_pos hCt_pos hσ_pos
          (one_ne_zero (α := ℝ)) hκI_pos (by decide : 1 ≤ simAirsElements)
          (by decide : 1 ≤ 100) hlOpt_mem.1 hlOpt_mem.2
          (by decide : 1 ≤ 4) (by decide : 4 ≤ simSurfaceCount),
          ← witDenomGReal_natCast simCa simCt 1 simKappaI 100 simSurfaceCount (by decide : 1 ≤ 4),
          ← witDenomGReal_natCast simCa simCt 1 simKappaI 100 simSurfaceCount hlOpt_mem.1]
        exact hanti.antitoneOn (le_trans (by exact_mod_cast hle4) h4_le_lT) h4_le_lT
          (by exact_mod_cast hle4)
    exact (hle_γ4.trans_lt hγ4_lt_γ5).not_ge hopt_max5
  exact ⟨hgt4, Nat.lt_of_le_of_ne hlOpt_mem.2 hne7⟩

/-- At `Np = 100` in Section V, the optimal WIT AIRS index differs strictly from the optimal WPT
AIRS index (`l₁⋆ ≠ l₂⋆`). -/
theorem sim_wit_wpt_optimal_indices_differ_Np100 :
    witOptimalIndex simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount ≠
      wptOptimalIndex simSurfaceCount := by
  rw [sim_wpt_optimal_index]
  exact sim_wit_optimal_index_Np100.2.ne

private noncomputable def simPassiveWitPoly (kB kI : ℝ) : ℝ :=
  ((1 : ℝ) + (150 : ℝ) * (1 / 10000 : ℝ)) * (10 : ℝ) * kB ^ 2 * kB ^ 2 *
    (100 : ℝ) ^ 14 * kI ^ 12 *
    ((1 / 1000000000 : ℝ) * ((3 / 51200 : ℝ) * (16 * kB) ^ 2) * ((100 : ℝ) * kI) ^ 4 +
      (1 / 1000000000 : ℝ) * (((5 / 128 : ℝ) * (16 * kB) ^ 2) * ((100 : ℝ) * kI) ^ 8 +
        (1 / 1000000000 : ℝ)))

private noncomputable def simOptWitFivePoly (kB kI : ℝ) : ℝ :=
  ((3 / 51200 : ℝ) * (16 * kB) ^ 2) * ((5 / 128 : ℝ) * (16 * kB) ^ 2) *
    (150 : ℝ) * ((100 : ℝ) * kI) ^ 12 * (1 / 1000000000 : ℝ)

/-- At `Np = 100` in Section V, optimal WIT SNR strictly exceeds both the middle-deployment SNR
(`γ_A^{mid}`) and the all-PIRS benchmark SNR (`γ_P`). -/
theorem sim_wit_beats_mid_and_allPassive_Np100 :
    gammaMidAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount <
        gammaOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount ∧
      gammaPassive simTxPower simAirsPower simNoiseVar simKappaB simKappaI simKappaU
          simBsAntennas simAirsElements 100 simSurfaceCount <
        gammaOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount := by
  obtain ⟨hκB_pos, hκI_pos, hCa_pos, hCt_pos, hσ_pos, hlt1, hCa_val, hCt_val⟩ := sim_params_pos
  have hκB_lo := simKappaB_bounds.1
  have hκB_hi := simKappaB_bounds.2
  have hκI_lo := simKappaI_bounds.1
  have hκI_hi := simKappaI_bounds.2
  have hopt_ge5 := witOptimalIndex_global_max hCa_pos hCt_pos hσ_pos hκI_pos
    (by decide : 1 ≤ simAirsElements) (by decide : 1 ≤ 100) hlt1
    (by decide : 1 ≤ 5) (by decide : 5 ≤ simSurfaceCount)
  have hγ4_lt_γ5 :
      gammaMidAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount <
        gammaOpt simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount 5 := by
    rw [gammaMidAirs_def, simSurfaceCount]
    exact sim_gammaOpt_four_lt_five
  have hγP_lt_γ5 :
      gammaPassive simTxPower simAirsPower simNoiseVar simKappaB simKappaI simKappaU
          simBsAntennas simAirsElements 100 simSurfaceCount <
        gammaOpt simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount 5 := by
    rw [gammaPassive_def, gammaOpt_def, hCa_val, hCt_val, simKappaU_eq, simKappaB_eq,
      simTxPower, simAirsPower, simNoiseVar, simBsAntennas, simAirsElements, simSurfaceCount]
    push_cast
    have hκB_id : simWavelength / (16 * Real.pi) = simKappaB := simKappaB_eq.symm
    rw [hκB_id]
    have hd5 : 0 < (1 / 1000000000 : ℝ) * ((3 / 51200 : ℝ) * (16 * simKappaB) ^ 2) *
        ((100 : ℝ) * simKappaI) ^ 4 +
        (1 / 1000000000 : ℝ) * (((5 / 128 : ℝ) * (16 * simKappaB) ^ 2) *
          ((100 : ℝ) * simKappaI) ^ 8 + (1 / 1000000000 : ℝ)) := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hd5]
    have h_lhs :
        simPassiveWitPoly simKappaB simKappaI <
          simPassiveWitPoly (173087 / 100000000) (69235 / 100000000) := by
      dsimp only [simPassiveWitPoly]; gcongr
    have h_rhs :
        simOptWitFivePoly (173080 / 100000000) (69232 / 100000000) <
          simOptWitFivePoly simKappaB simKappaI := by
      dsimp only [simOptWitFivePoly]; gcongr
    have h_mid :
        simPassiveWitPoly (173087 / 100000000) (69235 / 100000000) <
          simOptWitFivePoly (173080 / 100000000) (69232 / 100000000) := by
      dsimp only [simPassiveWitPoly, simOptWitFivePoly]; norm_num
    exact h_lhs.trans (h_mid.trans h_rhs)
  rw [gammaOptimalAirs_def]
  exact ⟨hγ4_lt_γ5.trans_le hopt_ge5, hγP_lt_γ5.trans_le hopt_ge5⟩

private noncomputable def simPassiveWptPoly (kB kI : ℝ) : ℝ :=
  ((1 : ℝ) + (150 : ℝ) * (1 / 10000 : ℝ)) * (10 : ℝ) * kB ^ 2 * kB ^ 2 *
    (100 : ℝ) ^ 2 * ((100 : ℝ) * kI) ^ 12 *
    (((5 / 128 : ℝ) * (16 * kB) ^ 2) * ((100 : ℝ) * kI) ^ 12 + (1 / 1000000000 : ℝ))

private noncomputable def simOptWptPoly (kB kI : ℝ) : ℝ :=
  ((3 / 51200 : ℝ) * (16 * kB) ^ 2) *
    (((5 / 128 : ℝ) * (16 * kB) ^ 2) * (150 : ℝ) * ((100 : ℝ) * kI) ^ 12 +
      (1 / 1000000000 : ℝ))

/-- At `Np = 100` in Section V, optimal WPT harvested power strictly exceeds both the
middle-deployment power (`Q_A^{mid}`) and the all-PIRS benchmark power (`Q_P`). -/
theorem sim_wpt_beats_mid_and_allPassive_Np100 :
    powerMidAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount <
        powerOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount ∧
      powerPassive simTxPower simAirsPower simKappaB simKappaI simKappaU
          simBsAntennas simAirsElements 100 simSurfaceCount <
        powerOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount := by
  have hmid_lt_opt :
      powerMidAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount <
        powerOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount := by
    obtain ⟨_, hκI_pos, hCa_pos, hCt_pos, hσ_pos, hlt1, _, _⟩ := sim_params_pos
    rw [powerMidAirs_def, powerOptimalAirs_def]
    exact powerOpt_strictMono hCa_pos hCt_pos hσ_pos hκI_pos (by decide : 1 ≤ 100) hlt1
      (by decide : 1 ≤ (simSurfaceCount + 1) / 2)
      (by decide : (simSurfaceCount + 1) / 2 < simSurfaceCount) le_rfl
  have hQP_lt_opt :
      powerPassive simTxPower simAirsPower simKappaB simKappaI simKappaU
          simBsAntennas simAirsElements 100 simSurfaceCount <
        powerOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount := by
    obtain ⟨hκB_pos, hκI_pos, _, _, _, _, hCa_val, hCt_val⟩ := sim_params_pos
    have hκB_lo := simKappaB_bounds.1
    have hκB_hi := simKappaB_bounds.2
    have hκI_lo := simKappaI_bounds.1
    have hκI_hi := simKappaI_bounds.2
    rw [powerPassive_def, powerOptimalAirs_eq, hCa_val, hCt_val, simKappaU_eq, simKappaB_eq,
      simTxPower, simAirsPower, simNoiseVar, simBsAntennas, simAirsElements, simSurfaceCount]
    push_cast
    have hκB_id : simWavelength / (16 * Real.pi) = simKappaB := simKappaB_eq.symm
    rw [hκB_id]
    have hd : 0 < ((5 / 128 : ℝ) * (16 * simKappaB) ^ 2) *
        ((100 : ℝ) * simKappaI) ^ 12 + (1 / 1000000000 : ℝ) := by positivity
    rw [lt_div_iff₀ hd]
    have h_lhs :
        simPassiveWptPoly simKappaB simKappaI <
          simPassiveWptPoly (173087 / 100000000) (69235 / 100000000) := by
      dsimp only [simPassiveWptPoly]; gcongr
    have h_rhs :
        simOptWptPoly (173080 / 100000000) (69232 / 100000000) <
          simOptWptPoly simKappaB simKappaI := by
      dsimp only [simOptWptPoly]; gcongr
    have h_mid :
        simPassiveWptPoly (173087 / 100000000) (69235 / 100000000) <
          simOptWptPoly (173080 / 100000000) (69232 / 100000000) := by
      dsimp only [simPassiveWptPoly, simOptWptPoly]; norm_num
    exact h_lhs.trans (h_mid.trans h_rhs)
  exact ⟨hmid_lt_opt, hQP_lt_opt⟩

end ConcreteDeploymentWitnesses

/-! ### 4. Unconditional End-to-End Physical Model Witness at `Np = 100` -/

section PhysicalModelWitness

open PaperLib

/-- Element count equality `nodeDim l simAirsElements 100 k = simAirsGridX * simAirsGridZ` when
`k = l`. -/
theorem sim_nodeDim_eq_airs {l k : ℕ} (hk : k = l) :
    nodeDim l simAirsElements 100 k = simAirsGridX * simAirsGridZ := by
  subst hk; rw [nodeDim_self, simAirsElements, simAirsGridX, simAirsGridZ]

/-- Element count equality `nodeDim l simAirsElements 100 k = simPirsGrid * simPirsGrid` when
`k ≠ l`. -/
theorem sim_nodeDim_eq_pirs {l k : ℕ} (hk : k ≠ l) :
    nodeDim l simAirsElements 100 k = simPirsGrid * simPirsGrid := by
  rw [nodeDim_of_ne hk, simPirsGrid]

/-- Element count equality `nodeDim 0 0 100 k = simPirsGrid * simPirsGrid` in the all-PIRS
benchmark when `k ≠ 0`. -/
theorem sim_passive_nodeDim_eq {k : ℕ} (hk : k ≠ 0) :
    nodeDim 0 0 100 k = simPirsGrid * simPirsGrid := by
  rw [nodeDim_of_ne hk, simPirsGrid]

private lemma airsReflectedPower_at_optimal {κB κI dB dI lam σ Pa : ℝ}
    (hσ : 0 < σ) (hPa : 0 ≤ Pa) {l Na Np M : ℕ} (hl : 1 ≤ l)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (hsIn : ∀ m, ‖sIn l m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (n : Fin Na) :
    let η : ℝ := Real.sqrt (optimalAmpSq κB κI (σ ^ 2) Pa l Na Np M h01t sIn sOut θ w)
    ∫ ω, ‖airsReflectedSignal κB κI dB dI lam l Na Np M h01t sIn sOut θ w η ω n‖ ^ 2
        ∂(complexGaussianMeasure Na σ) = Pa := by
  intro η
  have hη : η ^ 2 = optimalAmpSq κB κI (σ ^ 2) Pa l Na Np M h01t sIn sOut θ w :=
    Real.sq_sqrt (optimalAmpSq_nonneg hPa (sq_nonneg σ) l Na Np M h01t sIn sOut θ w)
  rw [airsReflectedPower_eq κB κI dB dI lam σ hl h01t hsIn θ w η n, hη, optimalAmpSq_def]
  have hκI : 0 ≤ κI ^ (2 * (l - 1)) := by rw [mul_comm 2, pow_mul]; exact sq_nonneg _
  have hprod : 0 ≤ ∏ k ∈ Finset.Icc 1 (l - 1),
      ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hden : 0 < κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
      (∏ k ∈ Finset.Icc 1 (l - 1),
        ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) + σ ^ 2 := by positivity
  exact div_mul_cancel₀ _ hden.ne'

/-- Unconditional, non-degenerate end-to-end physical model witness at `Np = 100` (`J = 7`,
`M = 10`, `Na = 10 × 15 = 150`, `Np = 10 × 10 = 100`, `d = λ / 2`), instantiating genuine ULA/UPA
steering vectors, unimodular diagonal reflection matrices `phaseDiag`, optimal BS/IRS beamforming
and AIRS amplification, stochastic expectations under `complexGaussianMeasure`, global feasibility
upper bounds, and strict separation/superiority over Schemes 1 and 2. -/
theorem sim_physical_model_witness_Np100 :
    let d : ℝ := simWavelength / 2
    let σ : ℝ := Real.sqrt simNoiseVar
    let h01t : Fin simBsAntennas → ℂ :=
      bsTransmitSteering d simWavelength (Real.pi / 3) simBsAntennas
    let sIn : (l k : ℕ) → Fin (nodeDim l simAirsElements 100 k) → ℂ := fun l k m ↦
      if hk : k = l then
        upaSteeringVec d simWavelength (Real.pi / 4) (Real.pi / 3) simAirsGridX simAirsGridZ
          (Fin.cast (sim_nodeDim_eq_airs hk) m)
      else
        upaSteeringVec d simWavelength (Real.pi / 4) (Real.pi / 3) simPirsGrid simPirsGrid
          (Fin.cast (sim_nodeDim_eq_pirs hk) m)
    let sOut : (l k : ℕ) → Fin (nodeDim l simAirsElements 100 k) → ℂ := fun l k m ↦
      if hk : k = l then
        upaSteeringVec d simWavelength (Real.pi / 6) (Real.pi / 4) simAirsGridX simAirsGridZ
          (Fin.cast (sim_nodeDim_eq_airs hk) m)
      else
        upaSteeringVec d simWavelength (Real.pi / 6) (Real.pi / 4) simPirsGrid simPirsGrid
          (Fin.cast (sim_nodeDim_eq_pirs hk) m)
    let sInP : (k : ℕ) → Fin (nodeDim 0 0 100 k) → ℂ := fun k m ↦
      if hk : k = 0 then
        Fin.elim0 (Fin.cast (by subst hk; exact nodeDim_self 0 0 100) m)
      else
        upaSteeringVec d simWavelength (Real.pi / 4) (Real.pi / 3) simPirsGrid simPirsGrid
          (Fin.cast (sim_passive_nodeDim_eq hk) m)
    let sOutP : (k : ℕ) → Fin (nodeDim 0 0 100 k) → ℂ := fun k m ↦
      if hk : k = 0 then
        Fin.elim0 (Fin.cast (by subst hk; exact nodeDim_self 0 0 100) m)
      else
        upaSteeringVec d simWavelength (Real.pi / 6) (Real.pi / 4) simPirsGrid simPirsGrid
          (Fin.cast (sim_passive_nodeDim_eq hk) m)
    let wOpt : Fin simBsAntennas → ℂ := optimalBsBeam simTxPower h01t
    let wOptP : Fin simBsAntennas → ℂ :=
      optimalBsBeam (simTxPower + (simAirsElements : ℝ) * simAirsPower) h01t
    let θOpt : (l k : ℕ) → Fin (nodeDim l simAirsElements 100 k) → ℝ :=
      fun l k ↦ optimalIrsPhase (sOut l k) (sIn l k)
    let θOptP : (k : ℕ) → Fin (nodeDim 0 0 100 k) → ℝ :=
      fun k ↦ optimalIrsPhase (sOutP k) (sInP k)
    let lOptWit : ℕ :=
      witOptimalIndex simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount
    let lOptWpt : ℕ := wptOptimalIndex simSurfaceCount
    let ηOptWit : ℝ := Real.sqrt (optimalAmpSq simKappaB simKappaI simNoiseVar simAirsPower
      lOptWit simAirsElements 100 simBsAntennas h01t (sIn lOptWit) (sOut lOptWit)
      (θOpt lOptWit) wOpt)
    let ηOptWpt : ℝ := Real.sqrt (optimalAmpSq simKappaB simKappaI simNoiseVar simAirsPower
      lOptWpt simAirsElements 100 simBsAntennas h01t (sIn lOptWpt) (sOut lOptWpt)
      (θOpt lOptWpt) wOpt)
    (0 < simTxPower ∧ 0 < simAirsPower ∧ 0 < simNoiseVar ∧ 0 < σ ∧ 0 < d ∧
      (100 : ℝ) * simKappaI < 1 ∧ simCa < simCt) ∧
    ((∀ m, ‖h01t m‖ = 1) ∧ (∀ l k m, ‖sIn l k m‖ = 1) ∧ (∀ l k m, ‖sOut l k m‖ = 1) ∧
      (∀ k m, ‖sInP k m‖ = 1) ∧ (∀ k m, ‖sOutP k m‖ = 1)) ∧
    ((∀ l k, InformationTheory.IsUnimodularDiag (phaseDiag (θOpt l k))) ∧
      (∀ k, InformationTheory.IsUnimodularDiag (phaseDiag (θOptP k)))) ∧
    ((∑ m, ‖wOpt m‖ ^ 2 = simTxPower) ∧
      (∑ m, ‖wOptP m‖ ^ 2 = simTxPower + (simAirsElements : ℝ) * simAirsPower)) ∧
    (airsPowerConstraint simKappaB simKappaI simNoiseVar simAirsPower lOptWit simAirsElements 100
        simBsAntennas h01t (sIn lOptWit) (sOut lOptWit) (θOpt lOptWit) wOpt ηOptWit ∧
      airsPowerConstraint simKappaB simKappaI simNoiseVar simAirsPower lOptWpt simAirsElements 100
        simBsAntennas h01t (sIn lOptWpt) (sOut lOptWpt) (θOpt lOptWpt) wOpt ηOptWpt) ∧
    ((∀ n : Fin simAirsElements,
        ∫ ω, ‖airsReflectedSignal simKappaB simKappaI simBsDist simInterIrsDist simWavelength
            lOptWit simAirsElements 100 simBsAntennas h01t (sIn lOptWit) (sOut lOptWit)
            (θOpt lOptWit) wOpt ηOptWit ω n‖ ^ 2
          ∂(complexGaussianMeasure simAirsElements σ) = simAirsPower) ∧
      (∀ n : Fin simAirsElements,
        ∫ ω, ‖airsReflectedSignal simKappaB simKappaI simBsDist simInterIrsDist simWavelength
            lOptWpt simAirsElements 100 simBsAntennas h01t (sIn lOptWpt) (sOut lOptWpt)
            (θOpt lOptWpt) wOpt ηOptWpt ω n‖ ^ 2
          ∂(complexGaussianMeasure simAirsElements σ) = simAirsPower)) ∧
    ((∫ ω, ‖receivedDesiredSignal simKappaB simKappaI simKappaU simBsDist simInterIrsDist
          simUserDist simWavelength simSurfaceCount lOptWit simAirsElements 100 simBsAntennas h01t
          (sIn lOptWit) (sOut lOptWit) (θOpt lOptWit) wOpt ηOptWit ω‖ ^ 2
        ∂(complexGaussianMeasure simAirsElements σ)) /
      (∫ ω, ‖receivedNoiseSignal simKappaI simKappaU simInterIrsDist simUserDist simWavelength
          simSurfaceCount lOptWit simAirsElements 100 (sIn lOptWit) (sOut lOptWit)
          (θOpt lOptWit) ηOptWit ω‖ ^ 2
        ∂(complexGaussianMeasure simAirsElements σ)) =
      receivedSnr simKappaB simKappaI simKappaU simBsDist simInterIrsDist simUserDist
        simWavelength simNoiseVar simSurfaceCount lOptWit simAirsElements 100 simBsAntennas h01t
        (sIn lOptWit) (sOut lOptWit) (θOpt lOptWit) wOpt ηOptWit) ∧
    (∫ ω, ‖receivedRfSignal simKappaB simKappaI simKappaU simBsDist simInterIrsDist simUserDist
        simWavelength simSurfaceCount lOptWpt simAirsElements 100 simBsAntennas h01t
        (sIn lOptWpt) (sOut lOptWpt) (θOpt lOptWpt) wOpt ηOptWpt ω‖ ^ 2
      ∂(complexGaussianMeasure simAirsElements σ) =
      receivedPowerWpt simKappaB simKappaI simKappaU simBsDist simInterIrsDist simUserDist
        simWavelength simNoiseVar simSurfaceCount lOptWpt simAirsElements 100 simBsAntennas h01t
        (sIn lOptWpt) (sOut lOptWpt) (θOpt lOptWpt) wOpt ηOptWpt) ∧
    (receivedSnr simKappaB simKappaI simKappaU simBsDist simInterIrsDist simUserDist
        simWavelength simNoiseVar simSurfaceCount lOptWit simAirsElements 100 simBsAntennas h01t
        (sIn lOptWit) (sOut lOptWit) (θOpt lOptWit) wOpt ηOptWit =
      gammaOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount) ∧
    (receivedPowerWpt simKappaB simKappaI simKappaU simBsDist simInterIrsDist simUserDist
        simWavelength simNoiseVar simSurfaceCount lOptWpt simAirsElements 100 simBsAntennas h01t
        (sIn lOptWpt) (sOut lOptWpt) (θOpt lOptWpt) wOpt ηOptWpt =
      powerOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount) ∧
    (allPassiveSnr simKappaB simKappaI simKappaU simBsDist simInterIrsDist simUserDist
        simWavelength simNoiseVar simSurfaceCount 100 simBsAntennas h01t sInP sOutP θOptP wOptP =
      gammaPassive simTxPower simAirsPower simNoiseVar simKappaB simKappaI simKappaU
        simBsAntennas simAirsElements 100 simSurfaceCount) ∧
    (allPassivePowerWpt simKappaB simKappaI simKappaU simBsDist simInterIrsDist simUserDist
        simWavelength simSurfaceCount 100 simBsAntennas h01t sInP sOutP θOptP wOptP =
      powerPassive simTxPower simAirsPower simKappaB simKappaI simKappaU
        simBsAntennas simAirsElements 100 simSurfaceCount) ∧
    (∀ (l : ℕ) (θ : (k : ℕ) → Fin (nodeDim l simAirsElements 100 k) → ℝ)
        (w : Fin simBsAntennas → ℂ) (η : ℝ),
      1 ≤ l → l ≤ simSurfaceCount →
      airsPowerConstraint simKappaB simKappaI simNoiseVar simAirsPower l simAirsElements 100
        simBsAntennas h01t (sIn l) (sOut l) θ w η →
      ∑ m : Fin simBsAntennas, ‖w m‖ ^ 2 ≤ simTxPower →
      receivedSnr simKappaB simKappaI simKappaU simBsDist simInterIrsDist simUserDist
          simWavelength simNoiseVar simSurfaceCount l simAirsElements 100 simBsAntennas h01t
          (sIn l) (sOut l) θ w η ≤
        gammaOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount ∧
      receivedPowerWpt simKappaB simKappaI simKappaU simBsDist simInterIrsDist simUserDist
          simWavelength simNoiseVar simSurfaceCount l simAirsElements 100 simBsAntennas h01t
          (sIn l) (sOut l) θ w η ≤
        powerOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount) ∧
    (4 < lOptWit ∧ lOptWit < 7 ∧ lOptWpt = 7 ∧ lOptWit ≠ lOptWpt) ∧
    (gammaMidAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount <
        gammaOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount ∧
      gammaPassive simTxPower simAirsPower simNoiseVar simKappaB simKappaI simKappaU
          simBsAntennas simAirsElements 100 simSurfaceCount <
        gammaOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount) ∧
    (powerMidAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount <
        powerOptimalAirs simCa simCt simNoiseVar simKappaI simAirsElements 100 simSurfaceCount ∧
      powerPassive simTxPower simAirsPower simKappaB simKappaI simKappaU
          simBsAntennas simAirsElements 100 simSurfaceCount <
        powerOptimalAirs simCa simCt simNoiseVar simKappaI
          simAirsElements 100 simSurfaceCount) := by
  intro d σ h01t sIn sOut sInP sOutP wOpt wOptP θOpt θOptP lOptWit lOptWpt ηOptWit ηOptWpt
  obtain ⟨hκB_pos, hκI_pos, hCa_pos, hCt_pos, hσSq_pos, hlt1, _, _⟩ := sim_params_pos
  have hPt_pos : 0 < simTxPower := by rw [simTxPower]; norm_num
  have hPa_pos : 0 < simAirsPower := by rw [simAirsPower]; norm_num
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσSq_pos
  have hσ_sq : σ ^ 2 = simNoiseVar := Real.sq_sqrt hσSq_pos.le
  have hd_pos : 0 < d := by dsimp only [d]; rw [simWavelength]; norm_num
  have hκU_pos : 0 < simKappaU := by rw [simKappaU_eq, simKappaB_eq.symm]; exact hκB_pos
  have hh01t : ∀ m, ‖h01t m‖ = 1 := fun m ↦ norm_bsTransmitSteering_apply _ _ _ _ m
  have hsIn : ∀ l k m, ‖sIn l k m‖ = 1 := by
    intro l k m; dsimp only [sIn]; split_ifs <;> exact norm_upaSteeringVec_apply _ _ _ _ _ _ _
  have hsOut : ∀ l k m, ‖sOut l k m‖ = 1 := by
    intro l k m; dsimp only [sOut]; split_ifs <;> exact norm_upaSteeringVec_apply _ _ _ _ _ _ _
  have hsInP : ∀ k m, ‖sInP k m‖ = 1 := fun k m ↦ by
    dsimp only [sInP]; split_ifs with hk
    · exact (Fin.cast (by subst hk; exact nodeDim_self 0 0 100) m).elim0
    · exact norm_upaSteeringVec_apply _ _ _ _ _ _ _
  have hsOutP : ∀ k m, ‖sOutP k m‖ = 1 := fun k m ↦ by
    dsimp only [sOutP]; split_ifs with hk
    · exact (Fin.cast (by subst hk; exact nodeDim_self 0 0 100) m).elim0
    · exact norm_upaSteeringVec_apply _ _ _ _ _ _ _
  have hlWit_mem := witOptimalIndex_mem_Icc (σSq := simNoiseVar) (Na := simAirsElements)
    hCa_pos hCt_pos hκI_pos (by decide : 1 ≤ simSurfaceCount) (by decide : 1 ≤ 100) hlt1
  have hlWpt_eq : lOptWpt = 7 := sim_wpt_optimal_index
  have hlWpt_ge : 1 ≤ lOptWpt := by rw [hlWpt_eq]; decide
  have hlWpt_le : lOptWpt ≤ simSurfaceCount := by rw [hlWpt_eq, simSurfaceCount]
  have hηWit_sq := Real.sq_sqrt (optimalAmpSq_nonneg (κB := simKappaB) (κI := simKappaI)
    hPa_pos.le hσSq_pos.le lOptWit simAirsElements 100 simBsAntennas h01t (sIn lOptWit)
    (sOut lOptWit) (θOpt lOptWit) wOpt)
  have hηWpt_sq := Real.sq_sqrt (optimalAmpSq_nonneg (κB := simKappaB) (κI := simKappaI)
    hPa_pos.le hσSq_pos.le lOptWpt simAirsElements 100 simBsAntennas h01t (sIn lOptWpt)
    (sOut lOptWpt) (θOpt lOptWpt) wOpt)
  refine ⟨⟨hPt_pos, hPa_pos, hσSq_pos, hσ_pos, hd_pos, hlt1, sim_case1_holds⟩,
    ⟨hh01t, hsIn, hsOut, hsInP, hsOutP⟩,
    ⟨fun l k ↦ isUnimodularDiag_phaseDiag_optimalIrsPhase (sOut l k) (sIn l k),
      fun k ↦ isUnimodularDiag_phaseDiag_optimalIrsPhase (sOutP k) (sInP k)⟩,
    ⟨optimalBsBeam_normSq hPt_pos.le (by decide : 1 ≤ simBsAntennas) hh01t,
      optimalBsBeam_normSq (by positivity) (by decide : 1 ≤ simBsAntennas) hh01t⟩,
    ⟨airsPowerConstraint_of_sq_eq_optimalAmpSq hσSq_pos lOptWit simAirsElements 100
        simBsAntennas h01t (sIn lOptWit) (sOut lOptWit) (θOpt lOptWit) wOpt hηWit_sq,
      airsPowerConstraint_of_sq_eq_optimalAmpSq hσSq_pos lOptWpt simAirsElements 100
        simBsAntennas h01t (sIn lOptWpt) (sOut lOptWpt) (θOpt lOptWpt) wOpt hηWpt_sq⟩,
    ⟨fun n ↦ ?_, fun n ↦ ?_⟩,
    ?_, ?_, ?_, ?_,
    allPassiveSnr_at_optimal (by decide) (by decide) (by positivity) hh01t hsInP hsOutP,
    allPassivePowerWpt_at_optimal (by decide) (by decide) (by positivity) hh01t hsInP hsOutP,
    ?_,
    ⟨sim_wit_optimal_index_Np100.1, sim_wit_optimal_index_Np100.2, sim_wpt_optimal_index,
      sim_wit_wpt_optimal_indices_differ_Np100⟩,
    sim_wit_beats_mid_and_allPassive_Np100,
    sim_wpt_beats_mid_and_allPassive_Np100⟩
  · have hrefl := airsReflectedPower_at_optimal (κB := simKappaB) (κI := simKappaI)
      (dB := simBsDist) (dI := simInterIrsDist) (lam := simWavelength) hσ_pos hPa_pos.le
      hlWit_mem.1 h01t (sIn lOptWit) (sOut lOptWit) (hsIn lOptWit lOptWit) (θOpt lOptWit) wOpt n
    simpa only [hσ_sq] using hrefl
  · have hrefl := airsReflectedPower_at_optimal (κB := simKappaB) (κI := simKappaI)
      (dB := simBsDist) (dI := simInterIrsDist) (lam := simWavelength) hσ_pos hPa_pos.le
      hlWpt_ge h01t (sIn lOptWpt) (sOut lOptWpt) (hsIn lOptWpt lOptWpt) (θOpt lOptWpt) wOpt n
    simpa only [hσ_sq] using hrefl
  · have hsnr := receivedSignal_snr_eq simKappaB simKappaI simKappaU simBsDist simInterIrsDist
      simUserDist simWavelength σ simSurfaceCount lOptWit simAirsElements 100 simBsAntennas h01t
      (sIn lOptWit) (sOut lOptWit) (θOpt lOptWit) wOpt ηOptWit
    rwa [hσ_sq] at hsnr
  · have hwpt := receivedPowerWpt_eq simKappaB simKappaI simKappaU simBsDist simInterIrsDist
      simUserDist simWavelength σ simSurfaceCount lOptWpt simAirsElements 100 simBsAntennas h01t
      (sIn lOptWpt) (sOut lOptWpt) (θOpt lOptWpt) wOpt ηOptWpt
    rwa [hσ_sq] at hwpt
  · rw [gammaOptimalAirs_def, simCa, simCt]
    exact receivedSnr_at_optimal hσSq_pos hPa_pos.le hPt_pos.le hlWit_mem.1 hlWit_mem.2
      (by decide : 1 ≤ simBsAntennas) hh01t (hsIn lOptWit) (hsOut lOptWit)
  · have hat := receivedPowerWpt_at_optimal (κB := simKappaB) (κI := simKappaI) (κU := simKappaU)
      (dB := simBsDist) (dI := simInterIrsDist) (dU := simUserDist) (lam := simWavelength)
      hσSq_pos.le hPa_pos.le hPt_pos.le hlWpt_ge hlWpt_le (by decide : 1 ≤ simBsAntennas)
      hh01t (hsIn lOptWpt) (hsOut lOptWpt)
    have hlWpt_J : lOptWpt = simSurfaceCount := wptOptimalIndex_def simSurfaceCount
    refine hat.trans ?_
    rw [hlWpt_J, powerOptimalAirs_def, simCa, simCt]
  · intro l θ w η hl hlJ hη hw
    refine ⟨?_, ?_⟩
    · rw [gammaOptimalAirs_def, simCa, simCt]
      exact receivedSnr_le_gammaOpt_witOptimal hσSq_pos hPa_pos hPt_pos hκB_pos.ne' hκI_pos
        hκU_pos.ne' (by decide) (by decide) (by decide) hlt1 hl hlJ hh01t (hsIn l) (hsOut l)
        θ w η hη hw
    · have hle := receivedPowerWpt_le_powerOpt_J (dB := simBsDist) (dI := simInterIrsDist)
        (dU := simUserDist) (lam := simWavelength) hσSq_pos hPa_pos hPt_pos hκB_pos.ne' hκI_pos
        hκU_pos.ne' (by decide) (by decide) (by decide) hlt1 hl hlJ hh01t (hsIn l) (hsOut l)
        θ w η hη hw
      rw [wptOptimalIndex_def] at hle
      rw [powerOptimalAirs_def, simCa, simCt]; exact hle

end PhysicalModelWitness

end Papers.arxiv_2301_05469
