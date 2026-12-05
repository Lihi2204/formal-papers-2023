module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bhoriya, Biswarup Biswas, Harish
   Kumar, Praveen Chandrashekhar, "Entropy Stable Discontinuous Galerkin Schemes for Two-Fluid
   Relativistic Plasma Flow Equations", arXiv:2310.09566, https://arxiv.org/abs/2310.09566v1, DOI:
   https://doi.org/10.1007/s10915-023-02387-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
public import Papers.arxiv_2310_09566.EntropyPair
public import Papers.arxiv_2310_09566.Hyperbolicity

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy-Conservative and Entropy-Stable Numerical Fluxes (`arXiv:2310.09566`)

Formalizes two-point numerical flux definitions (Defs 1–2, ), fluid and
Maxwell EC fluxes (`\eqref{flux_fluid_EC_x}`, `\eqref{flux_maxwell_EC_x}`,
`\eqref{flux_fluid_EC_y}`, `\eqref{flux_maxwell_EC_y}`), 18-component plasma EC fluxes,
entropy-stable LLF and matrix-dissipation fluxes (repaired per Erratum E4), literal Rusanov
fluxes, `C^\infty` smoothness, and non-vacuity witnesses (`main.tex`).

## Main declarations
- **Minkowski & log-mean**: `fluidBeta`, `fluidBeta_pos`, `fluidFourVelSq`,
  `fluidFourVelSq_eq_neg_one`, `avgM_sq_sub_avgGamma_sq_le_neg_one/lt_zero/ne_zero`,
  `avgM_dot_sub_avgGamma_mul_sub`, `fluidSpecificEntropy_sub_eq`.
- **Fluid EC**: `fluidECFluxPrimX/Y`, `fluidECFluxX/Y`, `fluidECFluxX/Y_fluidConsOfPrim`,
  `isConsistentFlux_fluidECFluxX/Y`, `isSymmetricFlux_fluidECFluxX/Y`,
  `isEntropyConservativeFlux_fluidECFluxX/Y`, `contDiffOn_fluidECFluxX/Y`.
- **Maxwell & plasma EC**: `maxwellECFluxX/Y`, `isEntropyConservativeFlux_maxwellECFluxX/Y`,
  `contDiff_maxwellECFluxX/Y`, `plasmaECFluxX/Y`, `isConsistentFlux_plasmaECFluxX/Y`,
  `isSymmetricFlux_plasmaECFluxX/Y`, `isEntropyConservativeFlux_plasmaECFluxX/Y`,
  `isEntropyConservativeFlux_plasmaECFluxX/Y_fluidOnly`, `contDiffOn_plasmaECFluxX/Y`.
- **ES & Rusanov**: `interfaceWaveSpeedX/Y`, `interfaceWaveSpeedX/Y_nonneg`,
  `one_le_interfaceWaveSpeedX/Y`, `plasmaLLFECFluxX/Y`, `isEntropyStableFlux_plasmaLLFECFluxX/Y`,
  `isEntropyStableFlux_plasmaLLFECFluxX/Y_fluidOnly`, `plasmaMatrixESFluxX/Y`,
  `isEntropyStableFlux_plasmaMatrixESFluxX/Y`, `fluidRusanovFluxX/Y`, `plasmaRusanovFluxX/Y`,
  `isConsistentFlux_fluidRusanovFluxX/Y`, `isConsistentFlux_plasmaRusanovFluxX/Y`.
- **Witnesses**: `plasmaECFluxX_samplePlasmaCons_consistent`,
  `plasmaECFluxX_samplePlasmaCons_tadmor_witness`,
  `plasmaLLFECFluxX_samplePlasmaCons_strict_dissipation`,
  `plasmaMatrixESFluxX_samplePlasmaCons_witness`.

## Source correspondence & errata
`main.tex`: Defs 1–2 (775–809), Sec. 3.1.2 (940–977), Sec. 3.1.3
(980–989), Sec. 3.1.4 (992–1020), Sec. 3.2 (1106–1136). Erratum E4 (line 1016): literal scalar
Rusanov fluxes built on `arithmeticMeanFlux` (`fluidRusanovFluxX/Y`, `plasmaRusanovFluxX/Y`) fail
entropy stability under average-wave-speed dissipation; pairing dissipation with `plasmaECFluxX/Y`
(`plasmaLLFECFluxX/Y`) or matrix dissipation (`plasmaMatrixESFluxX/Y`) yields `IsEntropyStableFlux`.
-/

@[expose] public section

namespace Papers.arxiv_2310_09566

open NumericalAnalysis.SummationByParts
open scoped ContDiff Matrix Topology

/-! ### Minkowski and logarithmic-mean algebraic helpers -/
section MinkowskiHelpers

/-- Inverse temperature ratio `\beta = \rho / p` of a fluid primitive state `W`. -/
noncomputable def fluidBeta (W : Fin 5 → ℝ) : ℝ := W 0 / W 4
lemma fluidBeta_def : fluidBeta = fun W ↦ W 0 / W 4 := rfl
@[simp, grind =] lemma fluidBeta_apply (W : Fin 5 → ℝ) : fluidBeta W = W 0 / W 4 := rfl
/-- Strict positivity of `fluidBeta W` on admissible primitive fluid states. -/
theorem fluidBeta_pos {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : 0 < fluidBeta W :=
  div_pos hW.rho_pos hW.p_pos

/-- Minkowski squared norm `(\Gamma v_x)^2 + (\Gamma v_y)^2 + (\Gamma v_z)^2 - \Gamma^2`. -/
noncomputable def fluidFourVelSq (W : Fin 5 → ℝ) : ℝ :=
  (lorentzFactor W * W 1) ^ 2 + (lorentzFactor W * W 2) ^ 2 +
    (lorentzFactor W * W 3) ^ 2 - lorentzFactor W ^ 2
lemma fluidFourVelSq_def : fluidFourVelSq = fun W ↦ (lorentzFactor W * W 1) ^ 2 +
    (lorentzFactor W * W 2) ^ 2 + (lorentzFactor W * W 3) ^ 2 - lorentzFactor W ^ 2 := rfl
@[simp, grind =] lemma fluidFourVelSq_apply (W : Fin 5 → ℝ) : fluidFourVelSq W =
    (lorentzFactor W * W 1) ^ 2 + (lorentzFactor W * W 2) ^ 2 +
      (lorentzFactor W * W 3) ^ 2 - lorentzFactor W ^ 2 := rfl
/-- Minkowski hyperboloid identity `|\Gamma \mathbf{v}|^2 - \Gamma^2 = -1` for admissible `W`. -/
theorem fluidFourVelSq_eq_neg_one {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    fluidFourVelSq W = -1 := by
  have hΓ := one_add_velSq_mul_lorentzFactor_sq hW
  rw [fluidVelSq_apply] at hΓ; rw [fluidFourVelSq_apply]; linarith

private lemma spatialFourVelSq_eq {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    (lorentzFactor W * W 1) ^ 2 + (lorentzFactor W * W 2) ^ 2 +
      (lorentzFactor W * W 3) ^ 2 = lorentzFactor W ^ 2 - 1 := by
  have h := fluidFourVelSq_eq_neg_one hW; rw [fluidFourVelSq_apply] at h; linarith

/-- Mean four-velocity bound `|\overline{\mathbf{M}}|^2 - \overline{\Gamma}^2 \le -1` on
admissible primitive states `WL` and `WR`. -/
theorem avgM_sq_sub_avgGamma_sq_le_neg_one {WL WR : Fin 5 → ℝ}
    (hWL : AdmissibleFluidPrim WL) (hWR : AdmissibleFluidPrim WR) :
    ((lorentzFactor WL * WL 1 + lorentzFactor WR * WR 1) / 2) ^ 2 +
      ((lorentzFactor WL * WL 2 + lorentzFactor WR * WR 2) / 2) ^ 2 +
      ((lorentzFactor WL * WL 3 + lorentzFactor WR * WR 3) / 2) ^ 2 -
      ((lorentzFactor WL + lorentzFactor WR) / 2) ^ 2 ≤ -1 := by
  set ΓL := lorentzFactor WL; set ΓR := lorentzFactor WR
  set MxL := ΓL * WL 1; set MyL := ΓL * WL 2; set MzL := ΓL * WL 3
  set MxR := ΓR * WR 1; set MyR := ΓR * WR 2; set MzR := ΓR * WR 3
  have hL := spatialFourVelSq_eq hWL; have hR := spatialFourVelSq_eq hWR
  set Mdot := MxL * MxR + MyL * MyR + MzL * MzR
  have hlag : Mdot ^ 2 ≤ (MxL ^ 2 + MyL ^ 2 + MzL ^ 2) * (MxR ^ 2 + MyR ^ 2 + MzR ^ 2) := by
    have hid : (MxL ^ 2 + MyL ^ 2 + MzL ^ 2) * (MxR ^ 2 + MyR ^ 2 + MzR ^ 2) - Mdot ^ 2 =
        (MxL * MyR - MyL * MxR) ^ 2 + (MxL * MzR - MzL * MxR) ^ 2 +
          (MyL * MzR - MzL * MyR) ^ 2 := by dsimp only [Mdot]; ring
    nlinarith [sq_nonneg (MxL * MyR - MyL * MxR), sq_nonneg (MxL * MzR - MzL * MxR),
      sq_nonneg (MyL * MzR - MzL * MyR)]
  have hΓsq : (MxL ^ 2 + MyL ^ 2 + MzL ^ 2) * (MxR ^ 2 + MyR ^ 2 + MzR ^ 2) ≤
      (ΓL * ΓR - 1) ^ 2 := by
    rw [hL, hR]; linarith [sq_nonneg (ΓL - ΓR),
      show (ΓL * ΓR - 1) ^ 2 - (ΓL ^ 2 - 1) * (ΓR ^ 2 - 1) = (ΓL - ΓR) ^ 2 by ring]
  have hΓ_nn : 0 ≤ ΓL * ΓR - 1 := by
    have h1 := one_le_lorentzFactor hWL; have h2 := one_le_lorentzFactor hWR
    change 1 ≤ ΓL at h1; change 1 ≤ ΓR at h2; nlinarith
  have hdot : Mdot ≤ ΓL * ΓR - 1 := by
    by_cases hneg : Mdot ≤ 0
    · linarith
    · have hpos : 0 < ΓL * ΓR - 1 + Mdot := by linarith
      nlinarith [hlag.trans hΓsq]
  have hexp : ((MxL + MxR) / 2) ^ 2 + ((MyL + MyR) / 2) ^ 2 + ((MzL + MzR) / 2) ^ 2 -
      ((ΓL + ΓR) / 2) ^ 2 = ((MxL ^ 2 + MyL ^ 2 + MzL ^ 2 - ΓL ^ 2) +
        (MxR ^ 2 + MyR ^ 2 + MzR ^ 2 - ΓR ^ 2) + 2 * (Mdot - ΓL * ΓR)) / 4 := by
    dsimp only [Mdot]; ring
  rw [hexp, hL, hR]; linarith
/-- Strict negativity `|\overline{\mathbf{M}}|^2 - \overline{\Gamma}^2 < 0` on `WL`, `WR`. -/
theorem avgM_sq_sub_avgGamma_sq_lt_zero {WL WR : Fin 5 → ℝ}
    (hWL : AdmissibleFluidPrim WL) (hWR : AdmissibleFluidPrim WR) :
    ((lorentzFactor WL * WL 1 + lorentzFactor WR * WR 1) / 2) ^ 2 +
      ((lorentzFactor WL * WL 2 + lorentzFactor WR * WR 2) / 2) ^ 2 +
      ((lorentzFactor WL * WL 3 + lorentzFactor WR * WR 3) / 2) ^ 2 -
      ((lorentzFactor WL + lorentzFactor WR) / 2) ^ 2 < 0 :=
  lt_of_le_of_lt (avgM_sq_sub_avgGamma_sq_le_neg_one hWL hWR) (by norm_num)
/-- Nonvanishing of `|\overline{\mathbf{M}}|^2 - \overline{\Gamma}^2` on `WL`, `WR`. -/
theorem avgM_sq_sub_avgGamma_sq_ne_zero {WL WR : Fin 5 → ℝ}
    (hWL : AdmissibleFluidPrim WL) (hWR : AdmissibleFluidPrim WR) :
    ((lorentzFactor WL * WL 1 + lorentzFactor WR * WR 1) / 2) ^ 2 +
      ((lorentzFactor WL * WL 2 + lorentzFactor WR * WR 2) / 2) ^ 2 +
      ((lorentzFactor WL * WL 3 + lorentzFactor WR * WR 3) / 2) ^ 2 -
      ((lorentzFactor WL + lorentzFactor WR) / 2) ^ 2 ≠ 0 :=
  (avgM_sq_sub_avgGamma_sq_lt_zero hWL hWR).ne
/-- Orthogonality `\overline{\mathbf{M}} \cdot (\mathbf{M}_R - \mathbf{M}_L) -
\overline{\Gamma}(\Gamma_R - \Gamma_L) = 0` across admissible states `WL` and `WR`. -/
theorem avgM_dot_sub_avgGamma_mul_sub {WL WR : Fin 5 → ℝ}
    (hWL : AdmissibleFluidPrim WL) (hWR : AdmissibleFluidPrim WR) :
    ((lorentzFactor WL * WL 1 + lorentzFactor WR * WR 1) / 2) *
        (lorentzFactor WR * WR 1 - lorentzFactor WL * WL 1) +
      ((lorentzFactor WL * WL 2 + lorentzFactor WR * WR 2) / 2) *
        (lorentzFactor WR * WR 2 - lorentzFactor WL * WL 2) +
      ((lorentzFactor WL * WL 3 + lorentzFactor WR * WR 3) / 2) *
        (lorentzFactor WR * WR 3 - lorentzFactor WL * WL 3) -
      ((lorentzFactor WL + lorentzFactor WR) / 2) * (lorentzFactor WR - lorentzFactor WL) = 0 := by
  have hL := fluidFourVelSq_eq_neg_one hWL; have hR := fluidFourVelSq_eq_neg_one hWR
  rw [fluidFourVelSq_apply] at hL hR
  linarith [show ((lorentzFactor WL * WL 1 + lorentzFactor WR * WR 1) / 2) *
        (lorentzFactor WR * WR 1 - lorentzFactor WL * WL 1) +
      ((lorentzFactor WL * WL 2 + lorentzFactor WR * WR 2) / 2) *
        (lorentzFactor WR * WR 2 - lorentzFactor WL * WL 2) +
      ((lorentzFactor WL * WL 3 + lorentzFactor WR * WR 3) / 2) *
        (lorentzFactor WR * WR 3 - lorentzFactor WL * WL 3) -
      ((lorentzFactor WL + lorentzFactor WR) / 2) * (lorentzFactor WR - lorentzFactor WL) =
      (((lorentzFactor WR * WR 1) ^ 2 + (lorentzFactor WR * WR 2) ^ 2 +
          (lorentzFactor WR * WR 3) ^ 2 - lorentzFactor WR ^ 2) -
        ((lorentzFactor WL * WL 1) ^ 2 + (lorentzFactor WL * WL 2) ^ 2 +
          (lorentzFactor WL * WL 3) ^ 2 - lorentzFactor WL ^ 2)) / 2 by ring]
/-- Jump identity for the specific thermodynamic entropy across admissible `WL` and `WR`. -/
theorem fluidSpecificEntropy_sub_eq (γ : ℝ) {WL WR : Fin 5 → ℝ}
    (hWL : AdmissibleFluidPrim WL) (hWR : AdmissibleFluidPrim WR) :
    fluidSpecificEntropy γ WR - fluidSpecificEntropy γ WL =
      -(Real.log (WR 0 / WR 4) - Real.log (WL 0 / WL 4)) -
        (γ - 1) * (Real.log (WR 0) - Real.log (WL 0)) := by
  rw [fluidSpecificEntropy_eq hWL, fluidSpecificEntropy_eq hWR,
    Real.log_div hWL.rho_pos.ne' hWL.p_pos.ne', Real.log_div hWR.rho_pos.ne' hWR.p_pos.ne']; ring

end MinkowskiHelpers

/-! ### Fluid entropy-conservative fluxes -/
section FluidECFlux

/-- Primitive-variable `x`-directional fluid EC flux (`\eqref{flux_fluid_EC_x}`). -/
noncomputable def fluidECFluxPrimX (γ : ℝ) (WL WR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let avgρ := (WL 0 + WR 0) / 2; let ρln := Real.logMean (WL 0) (WR 0)
  let avgβ := (fluidBeta WL + fluidBeta WR) / 2
  let Lβ := (γ - 1)⁻¹ * (Real.logMean (fluidBeta WL) (fluidBeta WR))⁻¹ + 1
  let ΓL := lorentzFactor WL; let ΓR := lorentzFactor WR; let avgΓ := (ΓL + ΓR) / 2
  let avgMx := (ΓL * WL 1 + ΓR * WR 1) / 2; let avgMy := (ΓL * WL 2 + ΓR * WR 2) / 2
  let avgMz := (ΓL * WL 3 + ΓR * WR 3) / 2; let f5 := (-avgΓ * (Lβ * ρln * avgMx +
    avgMx * avgρ / avgβ)) / (avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgΓ ^ 2)
  ![ρln * avgMx, (1 / avgβ) * ((avgβ * avgMx / avgΓ) * f5 + avgρ),
    (avgMy / avgΓ) * f5, (avgMz / avgΓ) * f5, f5]
lemma fluidECFluxPrimX_def : fluidECFluxPrimX = fun γ WL WR ↦ let avgρ := (WL 0 + WR 0) / 2
    let ρln := Real.logMean (WL 0) (WR 0); let avgβ := (fluidBeta WL + fluidBeta WR) / 2
    let Lβ := (γ - 1)⁻¹ * (Real.logMean (fluidBeta WL) (fluidBeta WR))⁻¹ + 1
    let ΓL := lorentzFactor WL; let ΓR := lorentzFactor WR; let avgΓ := (ΓL + ΓR) / 2
    let avgMx := (ΓL * WL 1 + ΓR * WR 1) / 2; let avgMy := (ΓL * WL 2 + ΓR * WR 2) / 2
    let avgMz := (ΓL * WL 3 + ΓR * WR 3) / 2; let f5 := (-avgΓ * (Lβ * ρln * avgMx +
      avgMx * avgρ / avgβ)) / (avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgΓ ^ 2)
    ![ρln * avgMx, (1 / avgβ) * ((avgβ * avgMx / avgΓ) * f5 + avgρ),
      (avgMy / avgΓ) * f5, (avgMz / avgΓ) * f5, f5] := rfl
@[simp, grind =] lemma fluidECFluxPrimX_apply (γ : ℝ) (WL WR : Fin 5 → ℝ) (k : Fin 5) :
    fluidECFluxPrimX γ WL WR k = (let avgρ := (WL 0 + WR 0) / 2
      let ρln := Real.logMean (WL 0) (WR 0); let avgβ := (fluidBeta WL + fluidBeta WR) / 2
      let Lβ := (γ - 1)⁻¹ * (Real.logMean (fluidBeta WL) (fluidBeta WR))⁻¹ + 1
      let ΓL := lorentzFactor WL; let ΓR := lorentzFactor WR; let avgΓ := (ΓL + ΓR) / 2
      let avgMx := (ΓL * WL 1 + ΓR * WR 1) / 2; let avgMy := (ΓL * WL 2 + ΓR * WR 2) / 2
      let avgMz := (ΓL * WL 3 + ΓR * WR 3) / 2; let f5 := (-avgΓ * (Lβ * ρln * avgMx +
        avgMx * avgρ / avgβ)) / (avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgΓ ^ 2)
      ![ρln * avgMx, (1 / avgβ) * ((avgβ * avgMx / avgΓ) * f5 + avgρ),
        (avgMy / avgΓ) * f5, (avgMz / avgΓ) * f5, f5] k) := rfl
/-- Primitive-variable `y`-directional fluid EC flux (`\eqref{flux_fluid_EC_y}`). -/
noncomputable def fluidECFluxPrimY (γ : ℝ) (WL WR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let avgρ := (WL 0 + WR 0) / 2; let ρln := Real.logMean (WL 0) (WR 0)
  let avgβ := (fluidBeta WL + fluidBeta WR) / 2
  let Lβ := (γ - 1)⁻¹ * (Real.logMean (fluidBeta WL) (fluidBeta WR))⁻¹ + 1
  let ΓL := lorentzFactor WL; let ΓR := lorentzFactor WR; let avgΓ := (ΓL + ΓR) / 2
  let avgMx := (ΓL * WL 1 + ΓR * WR 1) / 2; let avgMy := (ΓL * WL 2 + ΓR * WR 2) / 2
  let avgMz := (ΓL * WL 3 + ΓR * WR 3) / 2; let f5 := (-avgΓ * (Lβ * ρln * avgMy +
    avgMy * avgρ / avgβ)) / (avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgΓ ^ 2)
  ![ρln * avgMy, (avgMx / avgΓ) * f5,
    (1 / avgβ) * ((avgβ * avgMy / avgΓ) * f5 + avgρ), (avgMz / avgΓ) * f5, f5]
lemma fluidECFluxPrimY_def : fluidECFluxPrimY = fun γ WL WR ↦ let avgρ := (WL 0 + WR 0) / 2
    let ρln := Real.logMean (WL 0) (WR 0); let avgβ := (fluidBeta WL + fluidBeta WR) / 2
    let Lβ := (γ - 1)⁻¹ * (Real.logMean (fluidBeta WL) (fluidBeta WR))⁻¹ + 1
    let ΓL := lorentzFactor WL; let ΓR := lorentzFactor WR; let avgΓ := (ΓL + ΓR) / 2
    let avgMx := (ΓL * WL 1 + ΓR * WR 1) / 2; let avgMy := (ΓL * WL 2 + ΓR * WR 2) / 2
    let avgMz := (ΓL * WL 3 + ΓR * WR 3) / 2; let f5 := (-avgΓ * (Lβ * ρln * avgMy +
      avgMy * avgρ / avgβ)) / (avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgΓ ^ 2)
    ![ρln * avgMy, (avgMx / avgΓ) * f5,
      (1 / avgβ) * ((avgβ * avgMy / avgΓ) * f5 + avgρ), (avgMz / avgΓ) * f5, f5] := rfl
@[simp, grind =] lemma fluidECFluxPrimY_apply (γ : ℝ) (WL WR : Fin 5 → ℝ) (k : Fin 5) :
    fluidECFluxPrimY γ WL WR k = (let avgρ := (WL 0 + WR 0) / 2
      let ρln := Real.logMean (WL 0) (WR 0); let avgβ := (fluidBeta WL + fluidBeta WR) / 2
      let Lβ := (γ - 1)⁻¹ * (Real.logMean (fluidBeta WL) (fluidBeta WR))⁻¹ + 1
      let ΓL := lorentzFactor WL; let ΓR := lorentzFactor WR; let avgΓ := (ΓL + ΓR) / 2
      let avgMx := (ΓL * WL 1 + ΓR * WR 1) / 2; let avgMy := (ΓL * WL 2 + ΓR * WR 2) / 2
      let avgMz := (ΓL * WL 3 + ΓR * WR 3) / 2; let f5 := (-avgΓ * (Lβ * ρln * avgMy +
        avgMy * avgρ / avgβ)) / (avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgΓ ^ 2)
      ![ρln * avgMy, (avgMx / avgΓ) * f5,
        (1 / avgβ) * ((avgβ * avgMy / avgΓ) * f5 + avgρ), (avgMz / avgΓ) * f5, f5] k) := rfl
/-- Conservative `x`-directional fluid entropy-conservative flux. -/
noncomputable def fluidECFluxX (γ : ℝ) (UL UR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fluidECFluxPrimX γ (fluidPrimOfCons γ UL) (fluidPrimOfCons γ UR)
lemma fluidECFluxX_def : fluidECFluxX = fun γ UL UR ↦
    fluidECFluxPrimX γ (fluidPrimOfCons γ UL) (fluidPrimOfCons γ UR) := rfl
@[simp, grind =] lemma fluidECFluxX_apply (γ : ℝ) (UL UR : Fin 5 → ℝ) (k : Fin 5) :
    fluidECFluxX γ UL UR k =
      fluidECFluxPrimX γ (fluidPrimOfCons γ UL) (fluidPrimOfCons γ UR) k := rfl
/-- Evaluation of `fluidECFluxX` on conservative images of admissible primitive states. -/
theorem fluidECFluxX_fluidConsOfPrim {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {WL WR : Fin 5 → ℝ} (hWL : AdmissibleFluidPrim WL) (hWR : AdmissibleFluidPrim WR) :
    fluidECFluxX γ (fluidConsOfPrim γ WL) (fluidConsOfPrim γ WR) = fluidECFluxPrimX γ WL WR := by
  simp only [fluidECFluxX_def, fluidPrimOfCons_fluidConsOfPrim hγ hWL,
    fluidPrimOfCons_fluidConsOfPrim hγ hWR]
/-- Conservative `y`-directional fluid entropy-conservative flux. -/
noncomputable def fluidECFluxY (γ : ℝ) (UL UR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fluidECFluxPrimY γ (fluidPrimOfCons γ UL) (fluidPrimOfCons γ UR)
lemma fluidECFluxY_def : fluidECFluxY = fun γ UL UR ↦
    fluidECFluxPrimY γ (fluidPrimOfCons γ UL) (fluidPrimOfCons γ UR) := rfl
@[simp, grind =] lemma fluidECFluxY_apply (γ : ℝ) (UL UR : Fin 5 → ℝ) (k : Fin 5) :
    fluidECFluxY γ UL UR k =
      fluidECFluxPrimY γ (fluidPrimOfCons γ UL) (fluidPrimOfCons γ UR) k := rfl
/-- Evaluation of `fluidECFluxY` on conservative images of admissible primitive states. -/
theorem fluidECFluxY_fluidConsOfPrim {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {WL WR : Fin 5 → ℝ} (hWL : AdmissibleFluidPrim WL) (hWR : AdmissibleFluidPrim WR) :
    fluidECFluxY γ (fluidConsOfPrim γ WL) (fluidConsOfPrim γ WR) = fluidECFluxPrimY γ WL WR := by
  simp only [fluidECFluxY_def, fluidPrimOfCons_fluidConsOfPrim hγ hWL,
    fluidPrimOfCons_fluidConsOfPrim hγ hWR]

private noncomputable def fluidEC_f5 (γ : ℝ) (j : Fin 5) (WL WR : Fin 5 → ℝ) : ℝ :=
  let avgρ := (WL 0 + WR 0) / 2; let ρln := Real.logMean (WL 0) (WR 0)
  let avgβ := (fluidBeta WL + fluidBeta WR) / 2
  let Lβ := (γ - 1)⁻¹ * (Real.logMean (fluidBeta WL) (fluidBeta WR))⁻¹ + 1
  let ΓL := lorentzFactor WL; let ΓR := lorentzFactor WR; let avgΓ := (ΓL + ΓR) / 2
  let avgM : Fin 5 → ℝ := fun i ↦ (ΓL * WL i + ΓR * WR i) / 2
  (-avgΓ * (Lβ * ρln * avgM j + avgM j * avgρ / avgβ)) /
    (avgM 1 ^ 2 + avgM 2 ^ 2 + avgM 3 ^ 2 - avgΓ ^ 2)

private noncomputable def fluidECFluxPrimDir (γ : ℝ) (j : Fin 5) (WL WR : Fin 5 → ℝ) :
    Fin 5 → ℝ :=
  let ρln := Real.logMean (WL 0) (WR 0); let avgβ := (fluidBeta WL + fluidBeta WR) / 2
  let avgΓ := (lorentzFactor WL + lorentzFactor WR) / 2
  let avgM : Fin 5 → ℝ := fun i ↦ (lorentzFactor WL * WL i + lorentzFactor WR * WR i) / 2
  let f5 := fluidEC_f5 γ j WL WR
  fun k ↦ if k = 0 then ρln * avgM j else if k = 4 then f5
    else if k = j then (1 / avgβ) * ((avgβ * avgM j / avgΓ) * f5 + (WL 0 + WR 0) / 2)
    else (avgM k / avgΓ) * f5

private lemma fluidECFluxPrimX_eq_dir (γ : ℝ) : fluidECFluxPrimX γ = fluidECFluxPrimDir γ 1 := by
  funext WL WR; ext k; fin_cases k <;> simp [fluidECFluxPrimX_apply, fluidECFluxPrimDir, fluidEC_f5]

private lemma fluidECFluxPrimY_eq_dir (γ : ℝ) : fluidECFluxPrimY γ = fluidECFluxPrimDir γ 2 := by
  funext WL WR; ext k; fin_cases k <;> simp [fluidECFluxPrimY_apply, fluidECFluxPrimDir, fluidEC_f5]

private lemma fluidECFluxPrimDir_comm (γ : ℝ) (j : Fin 5) (WL WR : Fin 5 → ℝ) :
    fluidECFluxPrimDir γ j WL WR = fluidECFluxPrimDir γ j WR WL := by
  ext k; dsimp only [fluidECFluxPrimDir, fluidEC_f5]
  rw [Real.logMean_comm (WL 0) (WR 0), Real.logMean_comm (fluidBeta WL) (fluidBeta WR)]
  simp only [add_comm]

private lemma fluidECFluxPrimDir_self {γ : ℝ} (hγ : 1 < γ) {j : Fin 5} (hj : j = 1 ∨ j = 2)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    fluidECFluxPrimDir γ j W W = let U := fluidConsOfPrim γ W
      fun k ↦ if k = 4 then U j else U k * W j + if k = j then W 4 else 0 := by
  have hρ := hW.rho_pos.ne'; have hp := hW.p_pos.ne'
  have hΓ_ne := (lorentzFactor_pos hW).ne'; have hγ1 := (sub_pos.mpr hγ).ne'
  have hm := fluidFourVelSq_eq_neg_one hW; rw [fluidFourVelSq_apply] at hm
  have hden : ((lorentzFactor W * W 1 + lorentzFactor W * W 1) / 2) ^ 2 +
      ((lorentzFactor W * W 2 + lorentzFactor W * W 2) / 2) ^ 2 +
      ((lorentzFactor W * W 3 + lorentzFactor W * W 3) / 2) ^ 2 -
      ((lorentzFactor W + lorentzFactor W) / 2) ^ 2 = -1 := by rw [← hm]; ring
  have hf5 : fluidEC_f5 γ j W W = fluidConsOfPrim γ W j := by
    dsimp only [fluidEC_f5]; rw [hden, Real.logMean_self, Real.logMean_self, fluidBeta_apply]
    have hU : fluidConsOfPrim γ W j = W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W j := by
      rcases hj with rfl | rfl
      · exact fluidConsOfPrim_one γ W
      · exact fluidConsOfPrim_two γ W
    rw [hU, rho_mul_fluidEnthalpy hρ, fluidAdiabaticRatio_apply]
    have havg : ∀ x : ℝ, (x + x) / 2 = x := fun x ↦ by ring
    simp_rw [havg]; field_simp [hρ, hp, hγ1]; ring
  ext k; dsimp only [fluidECFluxPrimDir]; rw [hf5]
  rcases hj with rfl | rfl <;> fin_cases k <;>
    simp [Real.logMean_self, fluidBeta_apply, fluidConsOfPrim_zero, fluidConsOfPrim_one,
      fluidConsOfPrim_two, fluidConsOfPrim_three] <;> field_simp [hρ, hp, hΓ_ne]

private lemma fluidEC_tadmor_alg {avgβ avgρ ρln Lβ βL βR ρL ρR
    avgMx avgMy avgMz avgG dMx dMy dMz dG avgMj dMj f5 S1 S2 S3 : ℝ}
    (havgβ : avgβ ≠ 0) (havgΓ : avgG ≠ 0)
    (hden : avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgG ^ 2 ≠ 0)
    (hMj : avgMj * (ρR - ρL) + avgρ * dMj = ρR * (avgMj + dMj / 2) - ρL * (avgMj - dMj / 2))
    (horth : avgMx * dMx + avgMy * dMy + avgMz * dMz - avgG * dG = 0)
    (hf5 : f5 = (-avgG * (Lβ * ρln * avgMj + avgMj * avgρ / avgβ)) /
      (avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgG ^ 2))
    (hS : S1 + S2 + S3 = (avgMx * (βR - βL) + avgβ * dMx) * (avgMx / avgG * f5) +
      (avgMy * (βR - βL) + avgβ * dMy) * (avgMy / avgG * f5) +
      (avgMz * (βR - βL) + avgβ * dMz) * (avgMz / avgG * f5) +
      (avgMj * (βR - βL) + avgβ * dMj) * (avgρ / avgβ)) :
    (Lβ * ρln * (βR - βL) + (ρR - ρL)) * avgMj + S1 + S2 + S3 +
        -(avgG * (βR - βL) + avgβ * dG) * f5 = ρR * (avgMj + dMj / 2) - ρL * (avgMj - dMj / 2) := by
  set den := avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgG ^ 2
  have hf5_eq : den * (f5 / avgG) = -(Lβ * ρln * avgMj + avgMj * avgρ / avgβ) := by
    have hden' : avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgG ^ 2 ≠ 0 := hden
    rw [hf5]; dsimp only [den]; field_simp [hden', havgβ, havgΓ]
  have hid : (Lβ * ρln * (βR - βL) + (ρR - ρL)) * avgMj +
      (avgMx * (βR - βL) + avgβ * dMx) * (avgMx / avgG * f5) +
      (avgMy * (βR - βL) + avgβ * dMy) * (avgMy / avgG * f5) +
      (avgMz * (βR - βL) + avgβ * dMz) * (avgMz / avgG * f5) +
      (avgMj * (βR - βL) + avgβ * dMj) * (avgρ / avgβ) +
      -(avgG * (βR - βL) + avgβ * dG) * f5 = (Lβ * ρln * avgMj + avgMj * avgρ / avgβ) *
        (βR - βL) + (ρR - ρL) * avgMj + avgρ * dMj + (den * (βR - βL) + avgβ *
        (avgMx * dMx + avgMy * dMy + avgMz * dMz - avgG * dG)) * (f5 / avgG) := by
    dsimp only [den]; field_simp [havgβ, havgΓ]; ring
  have hsum : (Lβ * ρln * (βR - βL) + (ρR - ρL)) * avgMj + S1 + S2 + S3 +
      -(avgG * (βR - βL) + avgβ * dG) * f5 = (Lβ * ρln * avgMj + avgMj * avgρ / avgβ) *
        (βR - βL) + (ρR - ρL) * avgMj + avgρ * dMj + (den * (βR - βL) + avgβ *
        (avgMx * dMx + avgMy * dMy + avgMz * dMz - avgG * dG)) * (f5 / avgG) := by
    linear_combination hS + hid
  rw [hsum, horth, mul_zero, add_zero,
    show (den * (βR - βL)) * (f5 / avgG) = (den * (f5 / avgG)) * (βR - βL) by ring, hf5_eq]
  linarith [hMj]

private lemma fluidECFluxPrimDir_tadmor {γ : ℝ} (hγ : 1 < γ) {j : Fin 5} (hj : j = 1 ∨ j = 2)
    {WL WR : Fin 5 → ℝ} (hWL : AdmissibleFluidPrim WL) (hWR : AdmissibleFluidPrim WR) :
    (fluidEntropyVarPrim γ WR - fluidEntropyVarPrim γ WL) ⬝ᵥ fluidECFluxPrimDir γ j WL WR =
      WR 0 * lorentzFactor WR * WR j - WL 0 * lorentzFactor WL * WL j := by
  have hρL := hWL.rho_pos; have hρR := hWR.rho_pos; have hβL := fluidBeta_pos hWL
  have hβR := fluidBeta_pos hWR; have hΓL := lorentzFactor_pos hWL
  have hΓR := lorentzFactor_pos hWR; have hγ1 := (sub_pos.mpr hγ).ne'
  set avgρ := (WL 0 + WR 0) / 2; set ρln := Real.logMean (WL 0) (WR 0)
  set βL := fluidBeta WL; set βR := fluidBeta WR; set avgβ := (βL + βR) / 2
  set βln := Real.logMean βL βR; set Lβ := (γ - 1)⁻¹ * βln⁻¹ + 1
  set ΓL := lorentzFactor WL; set ΓR := lorentzFactor WR; set avgΓ := (ΓL + ΓR) / 2
  set MxL := ΓL * WL 1; set MxR := ΓR * WR 1; set MyL := ΓL * WL 2; set MyR := ΓR * WR 2
  set MzL := ΓL * WL 3; set MzR := ΓR * WR 3
  set avgMx := (MxL + MxR) / 2; set avgMy := (MyL + MyR) / 2; set avgMz := (MzL + MzR) / 2
  have havgβ_ne : avgβ ≠ 0 := (div_pos (add_pos hβL hβR) two_pos).ne'
  have havgΓ_ne : avgΓ ≠ 0 := (div_pos (add_pos hΓL hΓR) two_pos).ne'
  have hβln_ne : βln ≠ 0 := Real.logMean_ne_zero hβL hβR
  have hden_ne : avgMx ^ 2 + avgMy ^ 2 + avgMz ^ 2 - avgΓ ^ 2 ≠ 0 :=
    avgM_sq_sub_avgGamma_sq_ne_zero hWL hWR
  have hlogρ : (Real.log (WR 0) - Real.log (WL 0)) * ρln = WR 0 - WL 0 := by
    have h := Real.sub_log_mul_logMean hρL hρR
    change (Real.log (WL 0) - Real.log (WR 0)) * ρln = WL 0 - WR 0 at h; linarith
  have hlogβ : (Real.log βR - Real.log βL) * βln = βR - βL := by
    have h := Real.sub_log_mul_logMean hβL hβR
    change (Real.log βL - Real.log βR) * βln = βL - βR at h; linarith
  have hV0 : (fluidEntropyVarPrim γ WR 0 - fluidEntropyVarPrim γ WL 0) * ρln =
      Lβ * ρln * (βR - βL) + (WR 0 - WL 0) := by
    simp only [fluidEntropyVarPrim_zero, ← fluidBeta_apply]
    have hs := fluidSpecificEntropy_sub_eq γ hWL hWR
    have hlogβ' : Real.log (WR 0 / WR 4) - Real.log (WL 0 / WL 4) = (βR - βL) / βln := by
      rw [← hlogβ]; change Real.log βR - Real.log βL = _; field_simp [hβln_ne]
    change ((γ - fluidSpecificEntropy γ WR) / (γ - 1) + βR -
        ((γ - fluidSpecificEntropy γ WL) / (γ - 1) + βL)) * ρln = _
    rw [show (γ - fluidSpecificEntropy γ WR) / (γ - 1) + βR -
        ((γ - fluidSpecificEntropy γ WL) / (γ - 1) + βL) =
        -(fluidSpecificEntropy γ WR - fluidSpecificEntropy γ WL) / (γ - 1) + (βR - βL) by ring,
      hs, hlogβ', show (-(-((βR - βL) / βln) - (γ - 1) * (Real.log (WR 0) - Real.log (WL 0))) /
          (γ - 1) + (βR - βL)) * ρln = ((γ - 1)⁻¹ * βln⁻¹ + 1) * ρln * (βR - βL) +
          (Real.log (WR 0) - Real.log (WL 0)) * ρln by field_simp [hγ1, hβln_ne]; ring, hlogρ]
  have hV1 : fluidEntropyVarPrim γ WR 1 - fluidEntropyVarPrim γ WL 1 =
      avgMx * (βR - βL) + avgβ * (MxR - MxL) := by
    simp only [fluidEntropyVarPrim_one, ← fluidBeta_apply]; dsimp only [avgMx]; ring
  have hV2 : fluidEntropyVarPrim γ WR 2 - fluidEntropyVarPrim γ WL 2 =
      avgMy * (βR - βL) + avgβ * (MyR - MyL) := by
    simp only [fluidEntropyVarPrim_two, ← fluidBeta_apply]; dsimp only [avgMy]; ring
  have hV3 : fluidEntropyVarPrim γ WR 3 - fluidEntropyVarPrim γ WL 3 =
      avgMz * (βR - βL) + avgβ * (MzR - MzL) := by
    simp only [fluidEntropyVarPrim_three, ← fluidBeta_apply]; dsimp only [avgMz]; ring
  have hV4 : fluidEntropyVarPrim γ WR 4 - fluidEntropyVarPrim γ WL 4 =
      -(avgΓ * (βR - βL) + avgβ * (ΓR - ΓL)) := by
    simp only [fluidEntropyVarPrim_four, ← fluidBeta_apply]; dsimp only [avgΓ]; ring
  have hdiv : ∀ x f5 : ℝ, (1 / avgβ) * ((avgβ * x / avgΓ) * f5 + avgρ) =
      (x / avgΓ) * f5 + avgρ / avgβ := fun x f5 ↦ by field_simp [havgβ_ne, havgΓ_ne]
  rw [dotProduct, Fin.sum_univ_five]; simp only [Pi.sub_apply]
  rcases hj with rfl | rfl <;>
    (dsimp only [fluidECFluxPrimDir]; simp only [Fin.reduceEq, ↓reduceIte])
  · set f5 := fluidEC_f5 γ 1 WL WR
    change (fluidEntropyVarPrim γ WR 0 - fluidEntropyVarPrim γ WL 0) * (ρln * avgMx) +
        (fluidEntropyVarPrim γ WR 1 - fluidEntropyVarPrim γ WL 1) * ((1 / avgβ) *
          ((avgβ * avgMx / avgΓ) * f5 + avgρ)) + (fluidEntropyVarPrim γ WR 2 -
          fluidEntropyVarPrim γ WL 2) * (avgMy / avgΓ * f5) + (fluidEntropyVarPrim γ WR 3 -
          fluidEntropyVarPrim γ WL 3) * (avgMz / avgΓ * f5) +
        (fluidEntropyVarPrim γ WR 4 - fluidEntropyVarPrim γ WL 4) * f5 = _
    rw [show (fluidEntropyVarPrim γ WR 0 - fluidEntropyVarPrim γ WL 0) * (ρln * avgMx) =
        ((fluidEntropyVarPrim γ WR 0 - fluidEntropyVarPrim γ WL 0) * ρln) * avgMx by ring,
      hV0, hV1, hV2, hV3, hV4]
    have hS_eq : (avgMx * (βR - βL) + avgβ * (MxR - MxL)) * ((1 / avgβ) *
          ((avgβ * avgMx / avgΓ) * f5 + avgρ)) + (avgMy * (βR - βL) + avgβ * (MyR - MyL)) *
          (avgMy / avgΓ * f5) + (avgMz * (βR - βL) + avgβ * (MzR - MzL)) * (avgMz / avgΓ * f5) =
        (avgMx * (βR - βL) + avgβ * (MxR - MxL)) * (avgMx / avgΓ * f5) + (avgMy * (βR - βL) +
          avgβ * (MyR - MyL)) * (avgMy / avgΓ * f5) + (avgMz * (βR - βL) + avgβ * (MzR - MzL)) *
          (avgMz / avgΓ * f5) + (avgMx * (βR - βL) + avgβ * (MxR - MxL)) * (avgρ / avgβ) := by
      rw [hdiv avgMx f5]; ring
    refine (fluidEC_tadmor_alg (avgMj := avgMx) (dMj := MxR - MxL) havgβ_ne havgΓ_ne hden_ne
      (by dsimp only [avgρ, avgMx]; ring) (avgM_dot_sub_avgGamma_mul_sub hWL hWR)
      rfl hS_eq).trans (by dsimp only [avgMx, MxL, MxR]; ring)
  · set f5 := fluidEC_f5 γ 2 WL WR
    change (fluidEntropyVarPrim γ WR 0 - fluidEntropyVarPrim γ WL 0) * (ρln * avgMy) +
        (fluidEntropyVarPrim γ WR 1 - fluidEntropyVarPrim γ WL 1) * (avgMx / avgΓ * f5) +
        (fluidEntropyVarPrim γ WR 2 - fluidEntropyVarPrim γ WL 2) * ((1 / avgβ) *
          ((avgβ * avgMy / avgΓ) * f5 + avgρ)) + (fluidEntropyVarPrim γ WR 3 -
          fluidEntropyVarPrim γ WL 3) * (avgMz / avgΓ * f5) +
        (fluidEntropyVarPrim γ WR 4 - fluidEntropyVarPrim γ WL 4) * f5 = _
    rw [show (fluidEntropyVarPrim γ WR 0 - fluidEntropyVarPrim γ WL 0) * (ρln * avgMy) =
        ((fluidEntropyVarPrim γ WR 0 - fluidEntropyVarPrim γ WL 0) * ρln) * avgMy by ring,
      hV0, hV1, hV2, hV3, hV4]
    have hS_eq : (avgMx * (βR - βL) + avgβ * (MxR - MxL)) * (avgMx / avgΓ * f5) +
        (avgMy * (βR - βL) + avgβ * (MyR - MyL)) * ((1 / avgβ) *
          ((avgβ * avgMy / avgΓ) * f5 + avgρ)) + (avgMz * (βR - βL) + avgβ * (MzR - MzL)) *
          (avgMz / avgΓ * f5) = (avgMx * (βR - βL) + avgβ * (MxR - MxL)) * (avgMx / avgΓ * f5) +
        (avgMy * (βR - βL) + avgβ * (MyR - MyL)) * (avgMy / avgΓ * f5) + (avgMz * (βR - βL) +
          avgβ * (MzR - MzL)) * (avgMz / avgΓ * f5) + (avgMy * (βR - βL) + avgβ * (MyR - MyL)) *
          (avgρ / avgβ) := by rw [hdiv avgMy f5]; ring
    refine (fluidEC_tadmor_alg (avgMj := avgMy) (dMj := MyR - MyL) havgβ_ne havgΓ_ne hden_ne
      (by dsimp only [avgρ, avgMy]; ring) (avgM_dot_sub_avgGamma_mul_sub hWL hWR)
      rfl hS_eq).trans (by dsimp only [avgMy, MyL, MyR]; ring)

/-- Consistency of `fluidECFluxX` with `fluidFluxX` on `admissibleFluidConsSet γ`. -/
theorem isConsistentFlux_fluidECFluxX {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    IsConsistentFlux (admissibleFluidConsSet γ) (fluidFluxX γ) (fluidECFluxX γ) := by
  intro U hU; have hW := admissibleFluidPrim_fluidPrimOfCons hU
  simp only [fluidECFluxX_def, fluidECFluxPrimX_eq_dir]
  rw [fluidECFluxPrimDir_self hγ.1 (Or.inl rfl) hW, fluidFluxX_def]; ext k; fin_cases k <;> simp
/-- Consistency of `fluidECFluxY` with `fluidFluxY` on `admissibleFluidConsSet γ`. -/
theorem isConsistentFlux_fluidECFluxY {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    IsConsistentFlux (admissibleFluidConsSet γ) (fluidFluxY γ) (fluidECFluxY γ) := by
  intro U hU; have hW := admissibleFluidPrim_fluidPrimOfCons hU
  simp only [fluidECFluxY_def, fluidECFluxPrimY_eq_dir]
  rw [fluidECFluxPrimDir_self hγ.1 (Or.inr rfl) hW, fluidFluxY_def]; ext k; fin_cases k <;> simp
/-- Symmetry of `fluidECFluxX` on `admissibleFluidConsSet γ`. -/
theorem isSymmetricFlux_fluidECFluxX (γ : ℝ) :
    IsSymmetricFlux (admissibleFluidConsSet γ) (fluidECFluxX γ) := fun UL _ UR _ ↦ by
  simp only [fluidECFluxX_def, fluidECFluxPrimX_eq_dir]
  exact fluidECFluxPrimDir_comm γ 1 (fluidPrimOfCons γ UL) (fluidPrimOfCons γ UR)
/-- Symmetry of `fluidECFluxY` on `admissibleFluidConsSet γ`. -/
theorem isSymmetricFlux_fluidECFluxY (γ : ℝ) :
    IsSymmetricFlux (admissibleFluidConsSet γ) (fluidECFluxY γ) := fun UL _ UR _ ↦ by
  simp only [fluidECFluxY_def, fluidECFluxPrimY_eq_dir]
  exact fluidECFluxPrimDir_comm γ 2 (fluidPrimOfCons γ UL) (fluidPrimOfCons γ UR)

private lemma isEC_fluidDir_aux {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {j : Fin 5} (hj : j = 1 ∨ j = 2)
    {f : (Fin 5 → ℝ) → Fin 5 → ℝ} {F : (Fin 5 → ℝ) → ℝ}
    {fEC : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ}
    (hcons : IsConsistentFlux (admissibleFluidConsSet γ) f fEC)
    (hsym : IsSymmetricFlux (admissibleFluidConsSet γ) fEC)
    (hfEC : fEC = fun UL UR ↦ fluidECFluxPrimDir γ j (fluidPrimOfCons γ UL) (fluidPrimOfCons γ UR))
    (hpot : ∀ U ∈ admissibleFluidConsSet γ, fluxPotential f F (fluidEntropyVar γ) U =
        fluidPrimOfCons γ U 0 * lorentzFactor (fluidPrimOfCons γ U) * fluidPrimOfCons γ U j) :
    IsEntropyConservativeFlux (admissibleFluidConsSet γ) f F (fluidEntropyVar γ) fEC := by
  refine ⟨hcons, hsym, fun UL hUL UR hUR ↦ ?_⟩
  rw [hpot UL hUL, hpot UR hUR, fluidEntropyVar_def, hfEC]; dsimp only
  have ht := fluidECFluxPrimDir_tadmor hγ.1 hj
    (admissibleFluidPrim_fluidPrimOfCons hUR) (admissibleFluidPrim_fluidPrimOfCons hUL)
  rw [fluidECFluxPrimDir_comm] at ht; exact ht

/-- Entropy conservation of `fluidECFluxX` on `admissibleFluidConsSet γ` for `\gamma \in (1, 2]`. -/
theorem isEntropyConservativeFlux_fluidECFluxX {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    IsEntropyConservativeFlux (admissibleFluidConsSet γ) (fluidFluxX γ) (fluidEntropyFluxX γ)
      (fluidEntropyVar γ) (fluidECFluxX γ) :=
  isEC_fluidDir_aux hγ (Or.inl rfl) (isConsistentFlux_fluidECFluxX hγ)
    (isSymmetricFlux_fluidECFluxX γ) (by funext UL UR; simp only [fluidECFluxX_def,
      fluidECFluxPrimX_eq_dir]) fun U hU ↦ (fluidEntropyPotentialX_eq_fluxPotential hγ.1 hU).symm
/-- Entropy conservation of `fluidECFluxY` on `admissibleFluidConsSet γ` for `\gamma \in (1, 2]`. -/
theorem isEntropyConservativeFlux_fluidECFluxY {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    IsEntropyConservativeFlux (admissibleFluidConsSet γ) (fluidFluxY γ) (fluidEntropyFluxY γ)
      (fluidEntropyVar γ) (fluidECFluxY γ) :=
  isEC_fluidDir_aux hγ (Or.inr rfl) (isConsistentFlux_fluidECFluxY hγ)
    (isSymmetricFlux_fluidECFluxY γ) (by funext UL UR; simp only [fluidECFluxY_def,
      fluidECFluxPrimY_eq_dir]) fun U hU ↦ (fluidEntropyPotentialY_eq_fluxPotential hγ.1 hU).symm

private lemma contDiffOn_top_logMean :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.logMean p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  intro ⟨r, s⟩ ⟨hr, hs⟩
  have heq : (fun p : ℝ × ℝ ↦ Real.logMean p.1 p.2) =ᶠ[𝓝 (r, s)]
      fun p : ℝ × ℝ ↦ p.1 * Real.expDivSubOne (Real.log p.2 - Real.log p.1) := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hr, hs⟩] with p hp
    rw [Real.logMean_eq_mul_expDivSubOne hp.1 hp.2, Real.log_div hp.2.ne' hp.1.ne']
  have hlog : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.log p.2 - Real.log p.1) (r, s) :=
    ((Real.contDiffAt_log.mpr hs.ne').comp (r, s) contDiffAt_snd).sub
      ((Real.contDiffAt_log.mpr hr.ne').comp (r, s) contDiffAt_fst)
  have hexp : ContDiff ℝ ⊤ Real.expDivSubOne :=
    (Real.analyticOnNhd_expDivSubOne (s := Set.univ)).contDiff
  exact ((contDiffAt_fst.mul (hexp.contDiffAt.comp (r, s) hlog)).congr_of_eventuallyEq
    heq).contDiffWithinAt

private lemma contDiffOn_fluidECFluxPrimDir (γ : ℝ) (j : Fin 5) :
    ContDiffOn ℝ ⊤ (Function.uncurry (fluidECFluxPrimDir γ j))
      (admissibleFluidPrimSet ×ˢ admissibleFluidPrimSet) := by
  set S : Set ((Fin 5 → ℝ) × (Fin 5 → ℝ)) := admissibleFluidPrimSet ×ˢ admissibleFluidPrimSet
  have hLi (i : Fin 5) : ContDiffOn ℝ ⊤ (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ p.1 i) S :=
    ((contDiff_apply ℝ _ i).comp contDiff_fst).contDiffOn
  have hRi (i : Fin 5) : ContDiffOn ℝ ⊤ (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ p.2 i) S :=
    ((contDiff_apply ℝ _ i).comp contDiff_snd).contDiffOn
  have hΓL := contDiffOn_lorentzFactor.comp (contDiff_fst.contDiffOn (s := S)) fun _ hp ↦ hp.1
  have hΓR := contDiffOn_lorentzFactor.comp (contDiff_snd.contDiffOn (s := S)) fun _ hp ↦ hp.2
  have hβL := (hLi 0).div (hLi 4) fun _ hp ↦ ((mem_admissibleFluidPrimSet _).mp hp.1).p_pos.ne'
  have hβR := (hRi 0).div (hRi 4) fun _ hp ↦ ((mem_admissibleFluidPrimSet _).mp hp.2).p_pos.ne'
  have hρln := contDiffOn_top_logMean.comp ((hLi 0).prodMk (hRi 0)) fun _ (hp : _ ∈ S) ↦
    ⟨((mem_admissibleFluidPrimSet _).mp hp.1).rho_pos,
      ((mem_admissibleFluidPrimSet _).mp hp.2).rho_pos⟩
  have hβln := contDiffOn_top_logMean.comp (hβL.prodMk hβR) fun _ (hp : _ ∈ S) ↦
    ⟨fluidBeta_pos ((mem_admissibleFluidPrimSet _).mp hp.1),
      fluidBeta_pos ((mem_admissibleFluidPrimSet _).mp hp.2)⟩
  have hβln_ne : ∀ p ∈ S, Real.logMean (fluidBeta p.1) (fluidBeta p.2) ≠ 0 := fun _ hp ↦
    Real.logMean_ne_zero (fluidBeta_pos ((mem_admissibleFluidPrimSet _).mp hp.1))
      (fluidBeta_pos ((mem_admissibleFluidPrimSet _).mp hp.2))
  have hLβ := ((contDiffOn_const (c := (γ - 1)⁻¹)).mul (hβln.inv hβln_ne)).add
    (contDiffOn_const (c := (1 : ℝ)))
  have havgρ := ((hLi 0).add (hRi 0)).div_const 2
  have havgβ := (hβL.add hβR).div_const 2
  have havgβ_ne : ∀ p ∈ S, (fluidBeta p.1 + fluidBeta p.2) / 2 ≠ 0 := fun _ hp ↦ (div_pos
    (add_pos (fluidBeta_pos ((mem_admissibleFluidPrimSet _).mp hp.1))
      (fluidBeta_pos ((mem_admissibleFluidPrimSet _).mp hp.2))) two_pos).ne'
  have havgΓ := (hΓL.add hΓR).div_const 2
  have havgΓ_ne : ∀ p ∈ S, (lorentzFactor p.1 + lorentzFactor p.2) / 2 ≠ 0 := fun _ hp ↦ (div_pos
    (add_pos (lorentzFactor_pos ((mem_admissibleFluidPrimSet _).mp hp.1))
      (lorentzFactor_pos ((mem_admissibleFluidPrimSet _).mp hp.2))) two_pos).ne'
  have havgM (i : Fin 5) := ((hΓL.mul (hLi i)).add (hΓR.mul (hRi i))).div_const 2
  have hdenom := ((((havgM 1).pow 2).add ((havgM 2).pow 2)).add ((havgM 3).pow 2)).sub
    (havgΓ.pow 2)
  have hdenom_ne : ∀ p ∈ S, ((lorentzFactor p.1 * p.1 1 + lorentzFactor p.2 * p.2 1) / 2) ^ 2 +
      ((lorentzFactor p.1 * p.1 2 + lorentzFactor p.2 * p.2 2) / 2) ^ 2 +
      ((lorentzFactor p.1 * p.1 3 + lorentzFactor p.2 * p.2 3) / 2) ^ 2 -
      ((lorentzFactor p.1 + lorentzFactor p.2) / 2) ^ 2 ≠ 0 := fun _ hp ↦
    avgM_sq_sub_avgGamma_sq_ne_zero ((mem_admissibleFluidPrimSet _).mp hp.1)
      ((mem_admissibleFluidPrimSet _).mp hp.2)
  have hf5 : ContDiffOn ℝ ⊤ (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ fluidEC_f5 γ j p.1 p.2) S :=
    (havgΓ.neg.mul (((hLβ.mul hρln).mul (havgM j)).add
      (((havgM j).mul havgρ).div havgβ havgβ_ne))).div hdenom hdenom_ne
  refine contDiffOn_pi.mpr fun k ↦ ?_
  change ContDiffOn ℝ ⊤ (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ fluidECFluxPrimDir γ j p.1 p.2 k) S
  dsimp only [fluidECFluxPrimDir]; split_ifs
  · exact hρln.mul (havgM j)
  · exact hf5
  · exact ((contDiffOn_const (c := (1 : ℝ))).div havgβ havgβ_ne).mul
      ((((havgβ.mul (havgM j)).div havgΓ havgΓ_ne).mul hf5).add havgρ)
  · exact ((havgM k).div havgΓ havgΓ_ne).mul hf5

private lemma contDiffOn_fluidECFluxDir {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) (j : Fin 5) :
    ContDiffOn ℝ ⊤ (Function.uncurry (fluidECFluxPrimDir γ j) ∘
        fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ (fluidPrimOfCons γ p.1, fluidPrimOfCons γ p.2))
      (admissibleFluidConsSet γ ×ˢ admissibleFluidConsSet γ) := by
  set S := admissibleFluidConsSet γ ×ˢ admissibleFluidConsSet γ
  exact (contDiffOn_fluidECFluxPrimDir γ j).comp
    (((contDiffOn_fluidPrimOfCons hγ).comp (contDiff_fst.contDiffOn (s := S)) fun _ hp ↦
      hp.1).prodMk ((contDiffOn_fluidPrimOfCons hγ).comp (contDiff_snd.contDiffOn (s := S))
      fun _ hp ↦ hp.2))
    fun _ hp ↦ ⟨admissibleFluidPrim_fluidPrimOfCons hp.1, admissibleFluidPrim_fluidPrimOfCons hp.2⟩

/-- Smoothness (`C^\infty`) of `fluidECFluxX` on the admissible fluid domain product. -/
theorem contDiffOn_fluidECFluxX {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    ContDiffOn ℝ ⊤ (Function.uncurry (fluidECFluxX γ))
      (admissibleFluidConsSet γ ×ˢ admissibleFluidConsSet γ) := by
  have heq : Function.uncurry (fluidECFluxX γ) = Function.uncurry (fluidECFluxPrimDir γ 1) ∘
      fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ (fluidPrimOfCons γ p.1, fluidPrimOfCons γ p.2) := by
    funext ⟨UL, UR⟩; simp only [Function.comp_apply, Function.uncurry_apply_pair,
      fluidECFluxX_def, fluidECFluxPrimX_eq_dir]
  rw [heq]; exact contDiffOn_fluidECFluxDir hγ 1
/-- Smoothness (`C^\infty`) of `fluidECFluxY` on the admissible fluid domain product. -/
theorem contDiffOn_fluidECFluxY {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    ContDiffOn ℝ ⊤ (Function.uncurry (fluidECFluxY γ))
      (admissibleFluidConsSet γ ×ˢ admissibleFluidConsSet γ) := by
  have heq : Function.uncurry (fluidECFluxY γ) = Function.uncurry (fluidECFluxPrimDir γ 2) ∘
      fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ (fluidPrimOfCons γ p.1, fluidPrimOfCons γ p.2) := by
    funext ⟨UL, UR⟩; simp only [Function.comp_apply, Function.uncurry_apply_pair,
      fluidECFluxY_def, fluidECFluxPrimY_eq_dir]
  rw [heq]; exact contDiffOn_fluidECFluxDir hγ 2

end FluidECFlux

/-! ### Maxwell and complete plasma entropy-conservative fluxes -/
section PlasmaECFlux

/-- Maxwell `x`-directional entropy-conservative central flux (`\eqref{flux_maxwell_EC_x}`). -/
noncomputable def maxwellECFluxX (χ κ : ℝ) (UL UR : Fin 8 → ℝ) : Fin 8 → ℝ :=
  arithmeticMeanFlux (maxwellFluxX χ κ) UL UR
lemma maxwellECFluxX_def : maxwellECFluxX = fun χ κ ↦ arithmeticMeanFlux (maxwellFluxX χ κ) := rfl
@[simp, grind =] lemma maxwellECFluxX_apply (χ κ : ℝ) (UL UR : Fin 8 → ℝ) :
    maxwellECFluxX χ κ UL UR = arithmeticMeanFlux (maxwellFluxX χ κ) UL UR := rfl
/-- Maxwell `y`-directional entropy-conservative central flux (`\eqref{flux_maxwell_EC_y}`). -/
noncomputable def maxwellECFluxY (χ κ : ℝ) (UL UR : Fin 8 → ℝ) : Fin 8 → ℝ :=
  arithmeticMeanFlux (maxwellFluxY χ κ) UL UR
lemma maxwellECFluxY_def : maxwellECFluxY = fun χ κ ↦ arithmeticMeanFlux (maxwellFluxY χ κ) := rfl
@[simp, grind =] lemma maxwellECFluxY_apply (χ κ : ℝ) (UL UR : Fin 8 → ℝ) :
    maxwellECFluxY χ κ UL UR = arithmeticMeanFlux (maxwellFluxY χ κ) UL UR := rfl
/-- Consistency of `maxwellECFluxX` with `maxwellFluxX` on `Set.univ`. -/
theorem isConsistentFlux_maxwellECFluxX (χ κ : ℝ) :
    IsConsistentFlux Set.univ (maxwellFluxX χ κ) (maxwellECFluxX χ κ) :=
  isConsistentFlux_arithmeticMeanFlux Set.univ (maxwellFluxX χ κ)
/-- Consistency of `maxwellECFluxY` with `maxwellFluxY` on `Set.univ`. -/
theorem isConsistentFlux_maxwellECFluxY (χ κ : ℝ) :
    IsConsistentFlux Set.univ (maxwellFluxY χ κ) (maxwellECFluxY χ κ) :=
  isConsistentFlux_arithmeticMeanFlux Set.univ (maxwellFluxY χ κ)
/-- Symmetry of `maxwellECFluxX` on `Set.univ`. -/
theorem isSymmetricFlux_maxwellECFluxX (χ κ : ℝ) : IsSymmetricFlux Set.univ (maxwellECFluxX χ κ) :=
  isSymmetricFlux_arithmeticMeanFlux Set.univ (maxwellFluxX χ κ)
/-- Symmetry of `maxwellECFluxY` on `Set.univ`. -/
theorem isSymmetricFlux_maxwellECFluxY (χ κ : ℝ) : IsSymmetricFlux Set.univ (maxwellECFluxY χ κ) :=
  isSymmetricFlux_arithmeticMeanFlux Set.univ (maxwellFluxY χ κ)

private lemma isEC_maxwell_aux {f : (Fin 8 → ℝ) → Fin 8 → ℝ}
    {F : (Fin 8 → ℝ) → ℝ} (hF : ∀ u, F u = (u ⬝ᵥ f u) / 2)
    (hsym : ∀ u v, u ⬝ᵥ f v = v ⬝ᵥ f u) :
    IsEntropyConservativeFlux Set.univ f F maxwellEntropyVar (arithmeticMeanFlux f) := by
  refine ⟨isConsistentFlux_arithmeticMeanFlux Set.univ f,
    isSymmetricFlux_arithmeticMeanFlux Set.univ f, fun u _ v _ ↦ ?_⟩
  rw [fluxPotential_apply, fluxPotential_apply, maxwellEntropyVar_def]; dsimp only
  rw [hF u, hF v, arithmeticMeanFlux_apply, dotProduct_smul, sub_dotProduct,
    dotProduct_add, dotProduct_add, hsym u v, smul_eq_mul]; ring

/-- Global entropy conservation of `maxwellECFluxX` on `Set.univ`. -/
theorem isEntropyConservativeFlux_maxwellECFluxX (χ κ : ℝ) :
    IsEntropyConservativeFlux Set.univ (maxwellFluxX χ κ) (maxwellEntropyFluxX χ κ)
      maxwellEntropyVar (maxwellECFluxX χ κ) := by
  rw [maxwellECFluxX_def]
  refine isEC_maxwell_aux (fun u ↦ maxwellEntropyFluxX_apply χ κ u) fun u v ↦ ?_
  simp only [dotProduct, Fin.sum_univ_eight, maxwellFluxX_zero, maxwellFluxX_one,
    maxwellFluxX_two, maxwellFluxX_three, maxwellFluxX_four, maxwellFluxX_five,
    maxwellFluxX_six, maxwellFluxX_seven]; ring
/-- Global entropy conservation of `maxwellECFluxY` on `Set.univ`. -/
theorem isEntropyConservativeFlux_maxwellECFluxY (χ κ : ℝ) :
    IsEntropyConservativeFlux Set.univ (maxwellFluxY χ κ) (maxwellEntropyFluxY χ κ)
      maxwellEntropyVar (maxwellECFluxY χ κ) := by
  rw [maxwellECFluxY_def]
  refine isEC_maxwell_aux (fun u ↦ maxwellEntropyFluxY_apply χ κ u) fun u v ↦ ?_
  simp only [dotProduct, Fin.sum_univ_eight, maxwellFluxY_zero, maxwellFluxY_one,
    maxwellFluxY_two, maxwellFluxY_three, maxwellFluxY_four, maxwellFluxY_five,
    maxwellFluxY_six, maxwellFluxY_seven]; ring

private lemma contDiff_arithMean_of_contDiff {m : ℕ} {f : (Fin m → ℝ) → Fin m → ℝ}
    (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (Function.uncurry (arithmeticMeanFlux f)) := by
  have heq : Function.uncurry (arithmeticMeanFlux f) =
      fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ (2⁻¹ : ℝ) • (f p.1 + f p.2) := by
    funext ⟨u, v⟩; simp only [Function.uncurry_apply_pair, arithmeticMeanFlux_apply]
  rw [heq]; exact ((hf.comp contDiff_fst).add (hf.comp contDiff_snd)).const_smul (2⁻¹ : ℝ)

/-- Global smoothness (`C^\infty`) of `maxwellECFluxX`. -/
theorem contDiff_maxwellECFluxX (χ κ : ℝ) : ContDiff ℝ ⊤ (Function.uncurry (maxwellECFluxX χ κ)) :=
  contDiff_arithMean_of_contDiff (contDiff_maxwellFluxX χ κ)
/-- Global smoothness (`C^\infty`) of `maxwellECFluxY`. -/
theorem contDiff_maxwellECFluxY (χ κ : ℝ) : ContDiff ℝ ⊤ (Function.uncurry (maxwellECFluxY χ κ)) :=
  contDiff_arithMean_of_contDiff (contDiff_maxwellFluxY χ κ)

/-- Complete 18-component `x`-directional plasma entropy-conservative numerical flux. -/
noncomputable def plasmaECFluxX (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ) : Fin 18 → ℝ :=
  fin18OfBlocks (fluidECFluxX γi (fluidIonBlock UL) (fluidIonBlock UR))
    (fluidECFluxX γe (fluidElectronBlock UL) (fluidElectronBlock UR))
    (maxwellECFluxX χ κ (maxwellBlock UL) (maxwellBlock UR))
lemma plasmaECFluxX_def : plasmaECFluxX = fun γi γe χ κ UL UR ↦
    fin18OfBlocks (fluidECFluxX γi (fluidIonBlock UL) (fluidIonBlock UR))
      (fluidECFluxX γe (fluidElectronBlock UL) (fluidElectronBlock UR))
      (maxwellECFluxX χ κ (maxwellBlock UL) (maxwellBlock UR)) := rfl
/-- Complete 18-component `y`-directional plasma entropy-conservative numerical flux. -/
noncomputable def plasmaECFluxY (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ) : Fin 18 → ℝ :=
  fin18OfBlocks (fluidECFluxY γi (fluidIonBlock UL) (fluidIonBlock UR))
    (fluidECFluxY γe (fluidElectronBlock UL) (fluidElectronBlock UR))
    (maxwellECFluxY χ κ (maxwellBlock UL) (maxwellBlock UR))
lemma plasmaECFluxY_def : plasmaECFluxY = fun γi γe χ κ UL UR ↦
    fin18OfBlocks (fluidECFluxY γi (fluidIonBlock UL) (fluidIonBlock UR))
      (fluidECFluxY γe (fluidElectronBlock UL) (fluidElectronBlock UR))
      (maxwellECFluxY χ κ (maxwellBlock UL) (maxwellBlock UR)) := rfl
section
variable (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ)
@[simp, grind =] lemma plasmaECFluxX_apply (k : Fin 18) : plasmaECFluxX γi γe χ κ UL UR k =
    fin18OfBlocks (fluidECFluxX γi (fluidIonBlock UL) (fluidIonBlock UR))
      (fluidECFluxX γe (fluidElectronBlock UL) (fluidElectronBlock UR))
      (maxwellECFluxX χ κ (maxwellBlock UL) (maxwellBlock UR)) k := rfl
@[simp, grind =] lemma fluidIonBlock_plasmaECFluxX : fluidIonBlock
    (plasmaECFluxX γi γe χ κ UL UR) = fluidECFluxX γi (fluidIonBlock UL) (fluidIonBlock UR) := by
  simp [plasmaECFluxX_def]
@[simp, grind =] lemma fluidElectronBlock_plasmaECFluxX : fluidElectronBlock
    (plasmaECFluxX γi γe χ κ UL UR) =
    fluidECFluxX γe (fluidElectronBlock UL) (fluidElectronBlock UR) := by simp [plasmaECFluxX_def]
@[simp, grind =] lemma maxwellBlock_plasmaECFluxX : maxwellBlock
    (plasmaECFluxX γi γe χ κ UL UR) = maxwellECFluxX χ κ (maxwellBlock UL) (maxwellBlock UR) := by
  simp [plasmaECFluxX_def]
@[simp, grind =] lemma plasmaECFluxY_apply (k : Fin 18) : plasmaECFluxY γi γe χ κ UL UR k =
    fin18OfBlocks (fluidECFluxY γi (fluidIonBlock UL) (fluidIonBlock UR))
      (fluidECFluxY γe (fluidElectronBlock UL) (fluidElectronBlock UR))
      (maxwellECFluxY χ κ (maxwellBlock UL) (maxwellBlock UR)) k := rfl
@[simp, grind =] lemma fluidIonBlock_plasmaECFluxY : fluidIonBlock (plasmaECFluxY γi γe χ κ UL UR) =
    fluidECFluxY γi (fluidIonBlock UL) (fluidIonBlock UR) := by simp [plasmaECFluxY_def]
@[simp, grind =] lemma fluidElectronBlock_plasmaECFluxY : fluidElectronBlock
    (plasmaECFluxY γi γe χ κ UL UR) =
    fluidECFluxY γe (fluidElectronBlock UL) (fluidElectronBlock UR) := by simp [plasmaECFluxY_def]
@[simp, grind =] lemma maxwellBlock_plasmaECFluxY : maxwellBlock (plasmaECFluxY γi γe χ κ UL UR) =
    maxwellECFluxY χ κ (maxwellBlock UL) (maxwellBlock UR) := by simp [plasmaECFluxY_def]
end

private lemma isConsistentFlux_plasmaBlocks_aux {γi γe : ℝ}
    {fi fe : (Fin 5 → ℝ) → Fin 5 → ℝ} {fm : (Fin 8 → ℝ) → Fin 8 → ℝ}
    {Fi Fe : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ} {Fm : (Fin 8 → ℝ) → (Fin 8 → ℝ) → Fin 8 → ℝ}
    (hi : IsConsistentFlux (admissibleFluidConsSet γi) fi Fi)
    (he : IsConsistentFlux (admissibleFluidConsSet γe) fe Fe)
    (hm : IsConsistentFlux Set.univ fm Fm) : IsConsistentFlux (admissiblePlasmaConsSet γi γe)
      (fun U ↦ fin18OfBlocks (fi (fluidIonBlock U)) (fe (fluidElectronBlock U))
        (fm (maxwellBlock U))) (fun UL UR ↦ fin18OfBlocks (Fi (fluidIonBlock UL)
        (fluidIonBlock UR)) (Fe (fluidElectronBlock UL) (fluidElectronBlock UR))
        (Fm (maxwellBlock UL) (maxwellBlock UR))) := by
  intro U hU; dsimp only; rw [hi.apply hU.1, he.apply hU.2, hm.apply trivial]

private lemma isSymmetricFlux_plasmaBlocks_aux {γi γe : ℝ}
    {Fi Fe : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ} {Fm : (Fin 8 → ℝ) → (Fin 8 → ℝ) → Fin 8 → ℝ}
    (hi : IsSymmetricFlux (admissibleFluidConsSet γi) Fi)
    (he : IsSymmetricFlux (admissibleFluidConsSet γe) Fe) (hm : IsSymmetricFlux Set.univ Fm) :
    IsSymmetricFlux (admissiblePlasmaConsSet γi γe) (fun UL UR ↦ fin18OfBlocks
      (Fi (fluidIonBlock UL) (fluidIonBlock UR))
      (Fe (fluidElectronBlock UL) (fluidElectronBlock UR))
      (Fm (maxwellBlock UL) (maxwellBlock UR))) := by
  intro UL hUL UR hUR; dsimp only
  rw [hi.apply hUL.1 hUR.1, he.apply hUL.2 hUR.2, hm.apply trivial trivial]

/-- Consistency of `plasmaECFluxX` with `plasmaFluxX` on `admissiblePlasmaConsSet`. -/
theorem isConsistentFlux_plasmaECFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) : IsConsistentFlux (admissiblePlasmaConsSet γi γe)
      (plasmaFluxX γi γe χ κ) (plasmaECFluxX γi γe χ κ) := by
  rw [plasmaFluxX_def, plasmaECFluxX_def]; exact isConsistentFlux_plasmaBlocks_aux
    (isConsistentFlux_fluidECFluxX hγi) (isConsistentFlux_fluidECFluxX hγe)
    (isConsistentFlux_maxwellECFluxX χ κ)
/-- Consistency of `plasmaECFluxY` with `plasmaFluxY` on `admissiblePlasmaConsSet`. -/
theorem isConsistentFlux_plasmaECFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) : IsConsistentFlux (admissiblePlasmaConsSet γi γe)
      (plasmaFluxY γi γe χ κ) (plasmaECFluxY γi γe χ κ) := by
  rw [plasmaFluxY_def, plasmaECFluxY_def]; exact isConsistentFlux_plasmaBlocks_aux
    (isConsistentFlux_fluidECFluxY hγi) (isConsistentFlux_fluidECFluxY hγe)
    (isConsistentFlux_maxwellECFluxY χ κ)
/-- Symmetry of `plasmaECFluxX` on `admissiblePlasmaConsSet`. -/
theorem isSymmetricFlux_plasmaECFluxX (γi γe χ κ : ℝ) :
    IsSymmetricFlux (admissiblePlasmaConsSet γi γe) (plasmaECFluxX γi γe χ κ) := by
  rw [plasmaECFluxX_def]; exact isSymmetricFlux_plasmaBlocks_aux (isSymmetricFlux_fluidECFluxX γi)
    (isSymmetricFlux_fluidECFluxX γe) (isSymmetricFlux_maxwellECFluxX χ κ)
/-- Symmetry of `plasmaECFluxY` on `admissiblePlasmaConsSet`. -/
theorem isSymmetricFlux_plasmaECFluxY (γi γe χ κ : ℝ) :
    IsSymmetricFlux (admissiblePlasmaConsSet γi γe) (plasmaECFluxY γi γe χ κ) := by
  rw [plasmaECFluxY_def]; exact isSymmetricFlux_plasmaBlocks_aux (isSymmetricFlux_fluidECFluxY γi)
    (isSymmetricFlux_fluidECFluxY γe) (isSymmetricFlux_maxwellECFluxY χ κ)

private lemma isEC_plasma_aux {γi γe : ℝ} {fp : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {Fp : (Fin 18 → ℝ) → ℝ} {wp : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fECp : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fi fe : (Fin 5 → ℝ) → Fin 5 → ℝ} {Qi Qe : (Fin 5 → ℝ) → ℝ}
    {Fi Fe : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ} {fm : (Fin 8 → ℝ) → Fin 8 → ℝ}
    {Qm : (Fin 8 → ℝ) → ℝ} {wm : (Fin 8 → ℝ) → Fin 8 → ℝ}
    {Fm : (Fin 8 → ℝ) → (Fin 8 → ℝ) → Fin 8 → ℝ}
    (hcons : IsConsistentFlux (admissiblePlasmaConsSet γi γe) fp fECp)
    (hsym : IsSymmetricFlux (admissiblePlasmaConsSet γi γe) fECp)
    (hECi : IsEntropyConservativeFlux (admissibleFluidConsSet γi) fi Qi (fluidEntropyVar γi) Fi)
    (hECe : IsEntropyConservativeFlux (admissibleFluidConsSet γe) fe Qe (fluidEntropyVar γe) Fe)
    (hm_eq : ∀ u v, (wm u - wm v) ⬝ᵥ Fm u v = fluxPotential fm Qm wm u - fluxPotential fm Qm wm v)
    (hwp : wp = fun U ↦ fin18OfBlocks (fluidEntropyVar γi (fluidIonBlock U))
      (fluidEntropyVar γe (fluidElectronBlock U)) (wm (maxwellBlock U)))
    (hfECp : fECp = fun UL UR ↦ fin18OfBlocks (Fi (fluidIonBlock UL) (fluidIonBlock UR))
      (Fe (fluidElectronBlock UL) (fluidElectronBlock UR)) (Fm (maxwellBlock UL) (maxwellBlock UR)))
    (hpot : ∀ U ∈ admissiblePlasmaConsSet γi γe, fluxPotential fp Fp wp U =
        fluxPotential fi Qi (fluidEntropyVar γi) (fluidIonBlock U) +
          fluxPotential fe Qe (fluidEntropyVar γe) (fluidElectronBlock U) +
          fluxPotential fm Qm wm (maxwellBlock U)) :
    IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) fp Fp wp fECp := by
  refine ⟨hcons, hsym, fun UL hUL UR hUR ↦ ?_⟩
  rw [hpot UL hUL, hpot UR hUR, hwp, hfECp]; dsimp only
  rw [fin18OfBlocks_sub, fin18OfBlocks_dotProduct,
    hECi.tadmor_eq hUL.1 hUR.1, hECe.tadmor_eq hUL.2 hUR.2, hm_eq]; ring

/-- Complete `x`-directional entropy conservation of `plasmaECFluxX`. -/
theorem isEntropyConservativeFlux_plasmaECFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) : IsEntropyConservativeFlux
      (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ) (plasmaEntropyFluxX γi γe χ κ)
      (plasmaEntropyVar γi γe) (plasmaECFluxX γi γe χ κ) :=
  isEC_plasma_aux (isConsistentFlux_plasmaECFluxX hγi hγe χ κ)
    (isSymmetricFlux_plasmaECFluxX γi γe χ κ) (isEntropyConservativeFlux_fluidECFluxX hγi)
    (isEntropyConservativeFlux_fluidECFluxX hγe)
    (fun _ _ ↦ (isEntropyConservativeFlux_maxwellECFluxX χ κ).tadmor_eq trivial trivial)
    (by simp only [plasmaEntropyVar_def]) (by simp only [plasmaECFluxX_def]) fun U hU ↦ by
      rw [← plasmaEntropyPotentialX_eq_fluxPotential hγi.1 hγe.1 χ κ hU,
        plasmaEntropyPotentialX_apply, fluidEntropyPotentialX_eq_fluxPotential hγi.1 hU.1,
        fluidEntropyPotentialX_eq_fluxPotential hγe.1 hU.2,
        maxwellEntropyPotentialX_eq_fluxPotential]
/-- Complete `y`-directional entropy conservation of `plasmaECFluxY`. -/
theorem isEntropyConservativeFlux_plasmaECFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) : IsEntropyConservativeFlux
      (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ) (plasmaEntropyFluxY γi γe χ κ)
      (plasmaEntropyVar γi γe) (plasmaECFluxY γi γe χ κ) :=
  isEC_plasma_aux (isConsistentFlux_plasmaECFluxY hγi hγe χ κ)
    (isSymmetricFlux_plasmaECFluxY γi γe χ κ) (isEntropyConservativeFlux_fluidECFluxY hγi)
    (isEntropyConservativeFlux_fluidECFluxY hγe)
    (fun _ _ ↦ (isEntropyConservativeFlux_maxwellECFluxY χ κ).tadmor_eq trivial trivial)
    (by simp only [plasmaEntropyVar_def]) (by simp only [plasmaECFluxY_def]) fun U hU ↦ by
      rw [← plasmaEntropyPotentialY_eq_fluxPotential hγi.1 hγe.1 χ κ hU,
        plasmaEntropyPotentialY_apply, fluidEntropyPotentialY_eq_fluxPotential hγi.1 hU.1,
        fluidEntropyPotentialY_eq_fluxPotential hγe.1 hU.2,
        maxwellEntropyPotentialY_eq_fluxPotential]
/-- Fluid-only `x`-directional entropy conservation of `plasmaECFluxX`. -/
theorem isEntropyConservativeFlux_plasmaECFluxX_fluidOnly {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) : IsEntropyConservativeFlux
      (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ) (plasmaFluidEntropyFluxX γi γe)
      (plasmaFluidEntropyVar γi γe) (plasmaECFluxX γi γe χ κ) :=
  isEC_plasma_aux (isConsistentFlux_plasmaECFluxX hγi hγe χ κ)
    (isSymmetricFlux_plasmaECFluxX γi γe χ κ) (isEntropyConservativeFlux_fluidECFluxX hγi)
    (isEntropyConservativeFlux_fluidECFluxX hγe)
    (fm := maxwellFluxX χ κ) (Qm := fun _ ↦ 0) (wm := fun _ ↦ 0) (Fm := maxwellECFluxX χ κ)
    (fun _ _ ↦ by simp [fluxPotential_apply])
    (by simp only [plasmaFluidEntropyVar_def]) (by simp only [plasmaECFluxX_def]) fun U hU ↦ by
      rw [← plasmaFluidEntropyPotentialX_eq_fluxPotential hγi.1 hγe.1 χ κ hU,
        plasmaFluidEntropyPotentialX_apply, fluidEntropyPotentialX_eq_fluxPotential hγi.1 hU.1,
        fluidEntropyPotentialX_eq_fluxPotential hγe.1 hU.2,
        fluxPotential_apply (maxwellFluxX χ κ) (fun _ ↦ 0) (fun _ ↦ 0),
        zero_dotProduct, sub_zero, add_zero]
/-- Fluid-only `y`-directional entropy conservation of `plasmaECFluxY`. -/
theorem isEntropyConservativeFlux_plasmaECFluxY_fluidOnly {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) : IsEntropyConservativeFlux
      (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ) (plasmaFluidEntropyFluxY γi γe)
      (plasmaFluidEntropyVar γi γe) (plasmaECFluxY γi γe χ κ) :=
  isEC_plasma_aux (isConsistentFlux_plasmaECFluxY hγi hγe χ κ)
    (isSymmetricFlux_plasmaECFluxY γi γe χ κ) (isEntropyConservativeFlux_fluidECFluxY hγi)
    (isEntropyConservativeFlux_fluidECFluxY hγe)
    (fm := maxwellFluxY χ κ) (Qm := fun _ ↦ 0) (wm := fun _ ↦ 0) (Fm := maxwellECFluxY χ κ)
    (fun _ _ ↦ by simp [fluxPotential_apply])
    (by simp only [plasmaFluidEntropyVar_def]) (by simp only [plasmaECFluxY_def]) fun U hU ↦ by
      rw [← plasmaFluidEntropyPotentialY_eq_fluxPotential hγi.1 hγe.1 χ κ hU,
        plasmaFluidEntropyPotentialY_apply, fluidEntropyPotentialY_eq_fluxPotential hγi.1 hU.1,
        fluidEntropyPotentialY_eq_fluxPotential hγe.1 hU.2,
        fluxPotential_apply (maxwellFluxY χ κ) (fun _ ↦ 0) (fun _ ↦ 0),
        zero_dotProduct, sub_zero, add_zero]

private lemma contDiffOn_plasmaECFlux_aux {γi γe : ℝ}
    {Fi Fe : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ} {Fm : (Fin 8 → ℝ) → (Fin 8 → ℝ) → Fin 8 → ℝ}
    (hi : ContDiffOn ℝ ⊤ (Function.uncurry Fi)
      (admissibleFluidConsSet γi ×ˢ admissibleFluidConsSet γi))
    (he : ContDiffOn ℝ ⊤ (Function.uncurry Fe)
      (admissibleFluidConsSet γe ×ˢ admissibleFluidConsSet γe))
    (hm : ContDiff ℝ ⊤ (Function.uncurry Fm)) :
    ContDiffOn ℝ ⊤ (fun p : (Fin 18 → ℝ) × (Fin 18 → ℝ) ↦
      fin18OfBlocks (Fi (fluidIonBlock p.1) (fluidIonBlock p.2))
        (Fe (fluidElectronBlock p.1) (fluidElectronBlock p.2))
        (Fm (maxwellBlock p.1) (maxwellBlock p.2)))
      (admissiblePlasmaConsSet γi γe ×ˢ admissiblePlasmaConsSet γi γe) := by
  set S := admissiblePlasmaConsSet γi γe ×ˢ admissiblePlasmaConsSet γi γe
  have hionB : ContDiff ℝ ⊤ fluidIonBlock :=
    contDiff_pi.mpr fun k ↦ contDiff_apply ℝ _ (⟨k.1, by omega⟩ : Fin 18)
  have heleB : ContDiff ℝ ⊤ fluidElectronBlock :=
    contDiff_pi.mpr fun k ↦ contDiff_apply ℝ _ (⟨k.1 + 5, by omega⟩ : Fin 18)
  have hmaxB : ContDiff ℝ ⊤ maxwellBlock :=
    contDiff_pi.mpr fun k ↦ contDiff_apply ℝ _ (⟨k.1 + 10, by omega⟩ : Fin 18)
  have hfi := hi.comp (((hionB.comp contDiff_fst).prodMk (hionB.comp contDiff_snd)).contDiffOn
    (s := S)) fun _ hp ↦ ⟨hp.1.1, hp.2.1⟩
  have hfe := he.comp (((heleB.comp contDiff_fst).prodMk (heleB.comp contDiff_snd)).contDiffOn
    (s := S)) fun _ hp ↦ ⟨hp.1.2, hp.2.2⟩
  have hfm := hm.contDiffOn.comp
    (((hmaxB.comp contDiff_fst).prodMk (hmaxB.comp contDiff_snd)).contDiffOn (s := S))
    (Set.mapsTo_univ _ _)
  refine contDiffOn_pi.mpr fun k ↦ ?_; simp_rw [fin18OfBlocks_apply]; split_ifs
  · exact contDiffOn_pi.mp hfi ⟨k.1, by omega⟩
  · exact contDiffOn_pi.mp hfe ⟨k.1 - 5, by omega⟩
  · exact contDiffOn_pi.mp hfm ⟨k.1 - 10, by omega⟩
/-- Smoothness (`C^\infty`) of `plasmaECFluxX` on the admissible plasma domain product. -/
theorem contDiffOn_plasmaECFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) : ContDiffOn ℝ ⊤
      (Function.uncurry (plasmaECFluxX γi γe χ κ))
      (admissiblePlasmaConsSet γi γe ×ˢ admissiblePlasmaConsSet γi γe) := by
  have heq : Function.uncurry (plasmaECFluxX γi γe χ κ) = fun p : (Fin 18 → ℝ) × (Fin 18 → ℝ) ↦
      fin18OfBlocks (fluidECFluxX γi (fluidIonBlock p.1) (fluidIonBlock p.2))
        (fluidECFluxX γe (fluidElectronBlock p.1) (fluidElectronBlock p.2))
        (maxwellECFluxX χ κ (maxwellBlock p.1) (maxwellBlock p.2)) := by
    funext ⟨UL, UR⟩; simp only [Function.uncurry_apply_pair, plasmaECFluxX_def]
  rw [heq]; exact contDiffOn_plasmaECFlux_aux (contDiffOn_fluidECFluxX hγi)
    (contDiffOn_fluidECFluxX hγe) (contDiff_maxwellECFluxX χ κ)
/-- Smoothness (`C^\infty`) of `plasmaECFluxY` on the admissible plasma domain product. -/
theorem contDiffOn_plasmaECFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) : ContDiffOn ℝ ⊤
      (Function.uncurry (plasmaECFluxY γi γe χ κ))
      (admissiblePlasmaConsSet γi γe ×ˢ admissiblePlasmaConsSet γi γe) := by
  have heq : Function.uncurry (plasmaECFluxY γi γe χ κ) = fun p : (Fin 18 → ℝ) × (Fin 18 → ℝ) ↦
      fin18OfBlocks (fluidECFluxY γi (fluidIonBlock p.1) (fluidIonBlock p.2))
        (fluidECFluxY γe (fluidElectronBlock p.1) (fluidElectronBlock p.2))
        (maxwellECFluxY χ κ (maxwellBlock p.1) (maxwellBlock p.2)) := by
    funext ⟨UL, UR⟩; simp only [Function.uncurry_apply_pair, plasmaECFluxY_def]
  rw [heq]; exact contDiffOn_plasmaECFlux_aux (contDiffOn_fluidECFluxY hγi)
    (contDiffOn_fluidECFluxY hγe) (contDiff_maxwellECFluxY χ κ)

end PlasmaECFlux

/-! ### Entropy-stable and literal Rusanov fluxes (`def:EC_ES`, repaired per Erratum E4) -/
section EntropyStableAndRusanovFluxes

/-- Maximum `x`-directional interface characteristic wave speed across states `UL` and `UR`. -/
noncomputable def interfaceWaveSpeedX (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ) : ℝ := max
  (Finset.univ.sup' Finset.univ_nonempty fun n : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ UL n|)
  (Finset.univ.sup' Finset.univ_nonempty fun n : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ UR n|)
lemma interfaceWaveSpeedX_def : interfaceWaveSpeedX = fun γi γe χ κ UL UR ↦ max
    (Finset.univ.sup' Finset.univ_nonempty fun n : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ UL n|)
    (Finset.univ.sup' Finset.univ_nonempty fun n : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ UR n|) := rfl
@[simp, grind =] lemma interfaceWaveSpeedX_apply (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ) :
    interfaceWaveSpeedX γi γe χ κ UL UR = max (Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ UL n|) (Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ UR n|) := rfl
/-- Maximum `y`-directional interface characteristic wave speed across states `UL` and `UR`. -/
noncomputable def interfaceWaveSpeedY (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ) : ℝ := max
  (Finset.univ.sup' Finset.univ_nonempty fun n : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ UL n|)
  (Finset.univ.sup' Finset.univ_nonempty fun n : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ UR n|)
lemma interfaceWaveSpeedY_def : interfaceWaveSpeedY = fun γi γe χ κ UL UR ↦ max
    (Finset.univ.sup' Finset.univ_nonempty fun n : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ UL n|)
    (Finset.univ.sup' Finset.univ_nonempty fun n : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ UR n|) := rfl
@[simp, grind =] lemma interfaceWaveSpeedY_apply (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ) :
    interfaceWaveSpeedY γi γe χ κ UL UR = max (Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ UL n|) (Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ UR n|) := rfl

private lemma one_le_sup'_abs_eigvals {ev : Fin 18 → ℝ} (h14 : ev 14 = 1) :
    1 ≤ Finset.univ.sup' Finset.univ_nonempty fun n : Fin 18 ↦ |ev n| := by
  have hle : |ev 14| ≤ Finset.univ.sup' Finset.univ_nonempty fun n : Fin 18 ↦ |ev n| :=
    Finset.le_sup' (fun n : Fin 18 ↦ |ev n|) (Finset.mem_univ 14)
  simpa [h14] using hle

/-- Lower bound `1 ≤ interfaceWaveSpeedX γi γe χ κ UL UR`. -/
theorem one_le_interfaceWaveSpeedX (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ) : 1 ≤
    interfaceWaveSpeedX γi γe χ κ UL UR := by
  rw [interfaceWaveSpeedX_apply]; exact le_max_of_le_left
    (one_le_sup'_abs_eigvals (by simp [plasmaEigvalsX_apply]))
/-- Lower bound `1 ≤ interfaceWaveSpeedY γi γe χ κ UL UR`. -/
theorem one_le_interfaceWaveSpeedY (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ) : 1 ≤
    interfaceWaveSpeedY γi γe χ κ UL UR := by
  rw [interfaceWaveSpeedY_apply]; exact le_max_of_le_left
    (one_le_sup'_abs_eigvals (by simp [plasmaEigvalsY_apply]))
/-- Nonnegativity `0 ≤ interfaceWaveSpeedX γi γe χ κ UL UR`. -/
theorem interfaceWaveSpeedX_nonneg (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ) : 0 ≤
    interfaceWaveSpeedX γi γe χ κ UL UR :=
  zero_le_one.trans (one_le_interfaceWaveSpeedX γi γe χ κ UL UR)
/-- Nonnegativity `0 ≤ interfaceWaveSpeedY γi γe χ κ UL UR`. -/
theorem interfaceWaveSpeedY_nonneg (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ) : 0 ≤
    interfaceWaveSpeedY γi γe χ κ UL UR :=
  zero_le_one.trans (one_le_interfaceWaveSpeedY γi γe χ κ UL UR)
/-- Every `x`-eigenvalue magnitude at `UL` is bounded by `interfaceWaveSpeedX`. -/
theorem abs_plasmaEigvalsX_le_interfaceWaveSpeedX_left (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ)
    (n : Fin 18) : |plasmaEigvalsX γi γe χ κ UL n| ≤ interfaceWaveSpeedX γi γe χ κ UL UR :=
  le_max_of_le_left (Finset.le_sup' (fun k : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ UL k|) (by simp))
/-- Every `x`-eigenvalue magnitude at `UR` is bounded by `interfaceWaveSpeedX`. -/
theorem abs_plasmaEigvalsX_le_interfaceWaveSpeedX_right (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ)
    (n : Fin 18) : |plasmaEigvalsX γi γe χ κ UR n| ≤ interfaceWaveSpeedX γi γe χ κ UL UR :=
  le_max_of_le_right (Finset.le_sup' (fun k : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ UR k|) (by simp))
/-- Every `y`-eigenvalue magnitude at `UL` is bounded by `interfaceWaveSpeedY`. -/
theorem abs_plasmaEigvalsY_le_interfaceWaveSpeedY_left (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ)
    (n : Fin 18) : |plasmaEigvalsY γi γe χ κ UL n| ≤ interfaceWaveSpeedY γi γe χ κ UL UR :=
  le_max_of_le_left (Finset.le_sup' (fun k : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ UL k|) (by simp))
/-- Every `y`-eigenvalue magnitude at `UR` is bounded by `interfaceWaveSpeedY`. -/
theorem abs_plasmaEigvalsY_le_interfaceWaveSpeedY_right (γi γe χ κ : ℝ) (UL UR : Fin 18 → ℝ)
    (n : Fin 18) : |plasmaEigvalsY γi γe χ κ UR n| ≤ interfaceWaveSpeedY γi γe χ κ UL UR :=
  le_max_of_le_right (Finset.le_sup' (fun k : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ UR k|) (by simp))

/-- Entropy-stable `x`-directional Local Lax–Friedrichs flux built on `plasmaECFluxX`. -/
noncomputable def plasmaLLFECFluxX (γi γe χ κ : ℝ) (α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ)
    (UL UR : Fin 18 → ℝ) : Fin 18 → ℝ :=
  plasmaECFluxX γi γe χ κ UL UR - ((α UL UR) / 2) • (UR - UL)
lemma plasmaLLFECFluxX_def : plasmaLLFECFluxX = fun γi γe χ κ α UL UR ↦
    plasmaECFluxX γi γe χ κ UL UR - ((α UL UR) / 2) • (UR - UL) := rfl
@[simp, grind =] lemma plasmaLLFECFluxX_apply (γi γe χ κ : ℝ)
    (α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ) (UL UR : Fin 18 → ℝ) : plasmaLLFECFluxX γi γe χ κ α
      UL UR = plasmaECFluxX γi γe χ κ UL UR - ((α UL UR) / 2) • (UR - UL) := rfl
/-- Entropy-stable `y`-directional Local Lax–Friedrichs flux built on `plasmaECFluxY`. -/
noncomputable def plasmaLLFECFluxY (γi γe χ κ : ℝ) (α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ)
    (UL UR : Fin 18 → ℝ) : Fin 18 → ℝ :=
  plasmaECFluxY γi γe χ κ UL UR - ((α UL UR) / 2) • (UR - UL)
lemma plasmaLLFECFluxY_def : plasmaLLFECFluxY = fun γi γe χ κ α UL UR ↦
    plasmaECFluxY γi γe χ κ UL UR - ((α UL UR) / 2) • (UR - UL) := rfl
@[simp, grind =] lemma plasmaLLFECFluxY_apply (γi γe χ κ : ℝ)
    (α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ) (UL UR : Fin 18 → ℝ) : plasmaLLFECFluxY γi γe χ κ α
      UL UR = plasmaECFluxY γi γe χ κ UL UR - ((α UL UR) / 2) • (UR - UL) := rfl

private lemma isConsistentFlux_llf_aux {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → Fin m → ℝ} {fBase : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ}
    (α : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) (hcons : IsConsistentFlux Ω f fBase) :
    IsConsistentFlux Ω f (fun UL UR ↦ fBase UL UR - ((α UL UR) / 2) • (UR - UL)) := by
  intro U hU; simp [sub_self, smul_zero, sub_zero, hcons.apply hU]

private lemma isEntropyStableFlux_llf_aux {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → Fin m → ℝ} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → Fin m → ℝ} {fEC : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ}
    {α : (Fin m → ℝ) → (Fin m → ℝ) → ℝ} (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    (hmono : ∀ UL ∈ Ω, ∀ UR ∈ Ω, 0 ≤ (w UR - w UL) ⬝ᵥ (UR - UL))
    (hα : ∀ UL ∈ Ω, ∀ UR ∈ Ω, 0 ≤ α UL UR) :
    IsEntropyStableFlux Ω f F w (fun UL UR ↦ fEC UL UR - ((α UL UR) / 2) • (UR - UL)) := by
  refine ⟨isConsistentFlux_llf_aux α hEC.isConsistent, fun UL hUL UR hUR ↦ ?_⟩
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hEC.tadmor_eq_right_sub_left hUL hUR]
  linarith [mul_nonneg (div_nonneg (hα UL hUL UR hUR) two_pos.le) (hmono UL hUL UR hUR)]

/-- Consistency of `plasmaLLFECFluxX` with `plasmaFluxX` on `admissiblePlasmaConsSet`. -/
theorem isConsistentFlux_plasmaLLFECFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) (α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ) : IsConsistentFlux
      (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ) (plasmaLLFECFluxX γi γe χ κ α) :=
  isConsistentFlux_llf_aux α (isConsistentFlux_plasmaECFluxX hγi hγe χ κ)
/-- Consistency of `plasmaLLFECFluxY` with `plasmaFluxY` on `admissiblePlasmaConsSet`. -/
theorem isConsistentFlux_plasmaLLFECFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) (α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ) : IsConsistentFlux
      (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ) (plasmaLLFECFluxY γi γe χ κ α) :=
  isConsistentFlux_llf_aux α (isConsistentFlux_plasmaECFluxY hγi hγe χ κ)
/-- Entropy stability of `plasmaLLFECFluxX` for nonnegative `α` on `admissiblePlasmaConsSet`. -/
theorem isEntropyStableFlux_plasmaLLFECFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) {α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ}
    (hα : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ α UL UR) : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) (plasmaLLFECFluxX γi γe χ κ α) :=
  isEntropyStableFlux_llf_aux (isEntropyConservativeFlux_plasmaECFluxX hγi hγe χ κ)
    (fun UL hUL UR hUR ↦ if h : UL = UR then by simp [h]
      else (plasmaEntropyVar_dot_sub_pos hγi hγe hUL hUR h).le) hα
/-- Entropy stability of `plasmaLLFECFluxY` for nonnegative `α` on `admissiblePlasmaConsSet`. -/
theorem isEntropyStableFlux_plasmaLLFECFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) {α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ}
    (hα : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ α UL UR) : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaEntropyFluxY γi γe χ κ) (plasmaEntropyVar γi γe) (plasmaLLFECFluxY γi γe χ κ α) :=
  isEntropyStableFlux_llf_aux (isEntropyConservativeFlux_plasmaECFluxY hγi hγe χ κ)
    (fun UL hUL UR hUR ↦ if h : UL = UR then by simp [h]
      else (plasmaEntropyVar_dot_sub_pos hγi hγe hUL hUR h).le) hα
/-- Fluid-only entropy stability of `plasmaLLFECFluxX`. -/
theorem isEntropyStableFlux_plasmaLLFECFluxX_fluidOnly {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ)
    {α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ} (hα : ∀ UL ∈ admissiblePlasmaConsSet γi γe,
      ∀ UR ∈ admissiblePlasmaConsSet γi γe, 0 ≤ α UL UR) : IsEntropyStableFlux
      (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ) (plasmaFluidEntropyFluxX γi γe)
      (plasmaFluidEntropyVar γi γe) (plasmaLLFECFluxX γi γe χ κ α) :=
  isEntropyStableFlux_llf_aux (isEntropyConservativeFlux_plasmaECFluxX_fluidOnly hγi hγe χ κ)
    (fun _ hUL _ hUR ↦ plasmaFluidEntropyVar_dot_sub_nonneg hγi hγe hUL hUR) hα
/-- Fluid-only entropy stability of `plasmaLLFECFluxY`. -/
theorem isEntropyStableFlux_plasmaLLFECFluxY_fluidOnly {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ)
    {α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ} (hα : ∀ UL ∈ admissiblePlasmaConsSet γi γe,
      ∀ UR ∈ admissiblePlasmaConsSet γi γe, 0 ≤ α UL UR) : IsEntropyStableFlux
      (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ) (plasmaFluidEntropyFluxY γi γe)
      (plasmaFluidEntropyVar γi γe) (plasmaLLFECFluxY γi γe χ κ α) :=
  isEntropyStableFlux_llf_aux (isEntropyConservativeFlux_plasmaECFluxY_fluidOnly hγi hγe χ κ)
    (fun _ hUL _ hUR ↦ plasmaFluidEntropyVar_dot_sub_nonneg hγi hγe hUL hUR) hα

/-- Matrix-dissipation `x`-directional entropy-stable plasma flux. -/
noncomputable def plasmaMatrixESFluxX (γi γe χ κ : ℝ) (Λ : (Fin 18 → ℝ) → (Fin 18 → ℝ) →
    Matrix (Fin 18) (Fin 18) ℝ) (UL UR : Fin 18 → ℝ) : Fin 18 → ℝ :=
  entropyStableFlux (plasmaEntropyVar γi γe) (plasmaECFluxX γi γe χ κ) Λ UL UR
lemma plasmaMatrixESFluxX_def : plasmaMatrixESFluxX = fun γi γe χ κ Λ ↦
    entropyStableFlux (plasmaEntropyVar γi γe) (plasmaECFluxX γi γe χ κ) Λ := rfl
@[simp, grind =] lemma plasmaMatrixESFluxX_apply (γi γe χ κ : ℝ) (Λ : (Fin 18 → ℝ) →
    (Fin 18 → ℝ) → Matrix (Fin 18) (Fin 18) ℝ) (UL UR : Fin 18 → ℝ) : plasmaMatrixESFluxX γi γe
      χ κ Λ UL UR = plasmaECFluxX γi γe χ κ UL UR -
      (2⁻¹ : ℝ) • (Λ UL UR *ᵥ (plasmaEntropyVar γi γe UR - plasmaEntropyVar γi γe UL)) := rfl
/-- Matrix-dissipation `y`-directional entropy-stable plasma flux. -/
noncomputable def plasmaMatrixESFluxY (γi γe χ κ : ℝ) (Λ : (Fin 18 → ℝ) → (Fin 18 → ℝ) →
    Matrix (Fin 18) (Fin 18) ℝ) (UL UR : Fin 18 → ℝ) : Fin 18 → ℝ :=
  entropyStableFlux (plasmaEntropyVar γi γe) (plasmaECFluxY γi γe χ κ) Λ UL UR
lemma plasmaMatrixESFluxY_def : plasmaMatrixESFluxY = fun γi γe χ κ Λ ↦
    entropyStableFlux (plasmaEntropyVar γi γe) (plasmaECFluxY γi γe χ κ) Λ := rfl
@[simp, grind =] lemma plasmaMatrixESFluxY_apply (γi γe χ κ : ℝ) (Λ : (Fin 18 → ℝ) →
    (Fin 18 → ℝ) → Matrix (Fin 18) (Fin 18) ℝ) (UL UR : Fin 18 → ℝ) : plasmaMatrixESFluxY γi γe
      χ κ Λ UL UR = plasmaECFluxY γi γe χ κ UL UR -
      (2⁻¹ : ℝ) • (Λ UL UR *ᵥ (plasmaEntropyVar γi γe UR - plasmaEntropyVar γi γe UL)) := rfl
/-- Consistency of `plasmaMatrixESFluxX` with `plasmaFluxX` on `admissiblePlasmaConsSet`. -/
theorem isConsistentFlux_plasmaMatrixESFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈
    Set.Ioc 1 2) (χ κ : ℝ) (Λ : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Matrix (Fin 18) (Fin 18) ℝ) :
    IsConsistentFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaMatrixESFluxX γi γe χ κ Λ) :=
  isConsistentFlux_entropyStableFlux Λ (isConsistentFlux_plasmaECFluxX hγi hγe χ κ)
/-- Consistency of `plasmaMatrixESFluxY` with `plasmaFluxY` on `admissiblePlasmaConsSet`. -/
theorem isConsistentFlux_plasmaMatrixESFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈
    Set.Ioc 1 2) (χ κ : ℝ) (Λ : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Matrix (Fin 18) (Fin 18) ℝ) :
    IsConsistentFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaMatrixESFluxY γi γe χ κ Λ) :=
  isConsistentFlux_entropyStableFlux Λ (isConsistentFlux_plasmaECFluxY hγi hγe χ κ)
/-- Entropy stability of `plasmaMatrixESFluxX` for `PosSemidef` dissipation `Λ`. -/
theorem isEntropyStableFlux_plasmaMatrixESFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) {Λ : (Fin 18 → ℝ) → (Fin 18 → ℝ) →
      Matrix (Fin 18) (Fin 18) ℝ} (hΛ : ∀ UL ∈ admissiblePlasmaConsSet γi γe,
      ∀ UR ∈ admissiblePlasmaConsSet γi γe, (Λ UL UR).PosSemidef) : IsEntropyStableFlux
      (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ) (plasmaEntropyFluxX γi γe χ κ)
      (plasmaEntropyVar γi γe) (plasmaMatrixESFluxX γi γe χ κ Λ) :=
  isEntropyStableFlux_entropyStableFlux (isEntropyConservativeFlux_plasmaECFluxX hγi hγe χ κ) hΛ
/-- Entropy stability of `plasmaMatrixESFluxY` for `PosSemidef` dissipation `Λ`. -/
theorem isEntropyStableFlux_plasmaMatrixESFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) {Λ : (Fin 18 → ℝ) → (Fin 18 → ℝ) →
      Matrix (Fin 18) (Fin 18) ℝ} (hΛ : ∀ UL ∈ admissiblePlasmaConsSet γi γe,
      ∀ UR ∈ admissiblePlasmaConsSet γi γe, (Λ UL UR).PosSemidef) : IsEntropyStableFlux
      (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ) (plasmaEntropyFluxY γi γe χ κ)
      (plasmaEntropyVar γi γe) (plasmaMatrixESFluxY γi γe χ κ Λ) :=
  isEntropyStableFlux_entropyStableFlux (isEntropyConservativeFlux_plasmaECFluxY hγi hγe χ κ) hΛ

/-- Literal `x`-directional fluid Rusanov flux built on `arithmeticMeanFlux` (Erratum E4). -/
noncomputable def fluidRusanovFluxX (γ : ℝ) (α : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (UL UR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  arithmeticMeanFlux (fluidFluxX γ) UL UR - ((α UL UR) / 2) • (UR - UL)
lemma fluidRusanovFluxX_def : fluidRusanovFluxX = fun γ α UL UR ↦
    arithmeticMeanFlux (fluidFluxX γ) UL UR - ((α UL UR) / 2) • (UR - UL) := rfl
@[simp, grind =] lemma fluidRusanovFluxX_apply (γ : ℝ) (α : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (UL UR : Fin 5 → ℝ) : fluidRusanovFluxX γ α UL UR =
    (2⁻¹ : ℝ) • (fluidFluxX γ UL + fluidFluxX γ UR) - ((α UL UR) / 2) • (UR - UL) := rfl
/-- Literal `y`-directional fluid Rusanov flux built on `arithmeticMeanFlux` (Erratum E4). -/
noncomputable def fluidRusanovFluxY (γ : ℝ) (α : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (UL UR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  arithmeticMeanFlux (fluidFluxY γ) UL UR - ((α UL UR) / 2) • (UR - UL)
lemma fluidRusanovFluxY_def : fluidRusanovFluxY = fun γ α UL UR ↦
    arithmeticMeanFlux (fluidFluxY γ) UL UR - ((α UL UR) / 2) • (UR - UL) := rfl
@[simp, grind =] lemma fluidRusanovFluxY_apply (γ : ℝ) (α : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (UL UR : Fin 5 → ℝ) : fluidRusanovFluxY γ α UL UR =
    (2⁻¹ : ℝ) • (fluidFluxY γ UL + fluidFluxY γ UR) - ((α UL UR) / 2) • (UR - UL) := rfl
/-- Literal `x`-directional 18-component plasma Rusanov flux (Erratum E4). -/
noncomputable def plasmaRusanovFluxX (γi γe χ κ : ℝ) (α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ)
    (UL UR : Fin 18 → ℝ) : Fin 18 → ℝ :=
  arithmeticMeanFlux (plasmaFluxX γi γe χ κ) UL UR - ((α UL UR) / 2) • (UR - UL)
lemma plasmaRusanovFluxX_def : plasmaRusanovFluxX = fun γi γe χ κ α UL UR ↦
    arithmeticMeanFlux (plasmaFluxX γi γe χ κ) UL UR - ((α UL UR) / 2) • (UR - UL) := rfl
@[simp, grind =] lemma plasmaRusanovFluxX_apply (γi γe χ κ : ℝ) (α : (Fin 18 → ℝ) →
    (Fin 18 → ℝ) → ℝ) (UL UR : Fin 18 → ℝ) : plasmaRusanovFluxX γi γe χ κ α UL UR = (2⁻¹ : ℝ) •
    (plasmaFluxX γi γe χ κ UL + plasmaFluxX γi γe χ κ UR) - ((α UL UR) / 2) • (UR - UL) := rfl
/-- Literal `y`-directional 18-component plasma Rusanov flux (Erratum E4). -/
noncomputable def plasmaRusanovFluxY (γi γe χ κ : ℝ) (α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ)
    (UL UR : Fin 18 → ℝ) : Fin 18 → ℝ :=
  arithmeticMeanFlux (plasmaFluxY γi γe χ κ) UL UR - ((α UL UR) / 2) • (UR - UL)
lemma plasmaRusanovFluxY_def : plasmaRusanovFluxY = fun γi γe χ κ α UL UR ↦
    arithmeticMeanFlux (plasmaFluxY γi γe χ κ) UL UR - ((α UL UR) / 2) • (UR - UL) := rfl
@[simp, grind =] lemma plasmaRusanovFluxY_apply (γi γe χ κ : ℝ) (α : (Fin 18 → ℝ) →
    (Fin 18 → ℝ) → ℝ) (UL UR : Fin 18 → ℝ) : plasmaRusanovFluxY γi γe χ κ α UL UR = (2⁻¹ : ℝ) •
    (plasmaFluxY γi γe χ κ UL + plasmaFluxY γi γe χ κ UR) - ((α UL UR) / 2) • (UR - UL) := rfl
/-- Consistency of `fluidRusanovFluxX` with `fluidFluxX` on any state set `Ω`. -/
theorem isConsistentFlux_fluidRusanovFluxX (Ω : Set (Fin 5 → ℝ)) (γ : ℝ) (α : (Fin 5 → ℝ) →
    (Fin 5 → ℝ) → ℝ) : IsConsistentFlux Ω (fluidFluxX γ) (fluidRusanovFluxX γ α) :=
  isConsistentFlux_llf_aux α (isConsistentFlux_arithmeticMeanFlux Ω (fluidFluxX γ))
/-- Consistency of `fluidRusanovFluxY` with `fluidFluxY` on any state set `Ω`. -/
theorem isConsistentFlux_fluidRusanovFluxY (Ω : Set (Fin 5 → ℝ)) (γ : ℝ) (α : (Fin 5 → ℝ) →
    (Fin 5 → ℝ) → ℝ) : IsConsistentFlux Ω (fluidFluxY γ) (fluidRusanovFluxY γ α) :=
  isConsistentFlux_llf_aux α (isConsistentFlux_arithmeticMeanFlux Ω (fluidFluxY γ))
/-- Consistency of `plasmaRusanovFluxX` with `plasmaFluxX` on any state set `Ω`. -/
theorem isConsistentFlux_plasmaRusanovFluxX (Ω : Set (Fin 18 → ℝ)) (γi γe χ κ : ℝ) (α :
    (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ) : IsConsistentFlux Ω (plasmaFluxX γi γe χ κ)
      (plasmaRusanovFluxX γi γe χ κ α) :=
  isConsistentFlux_llf_aux α (isConsistentFlux_arithmeticMeanFlux Ω (plasmaFluxX γi γe χ κ))
/-- Consistency of `plasmaRusanovFluxY` with `plasmaFluxY` on any state set `Ω`. -/
theorem isConsistentFlux_plasmaRusanovFluxY (Ω : Set (Fin 18 → ℝ)) (γi γe χ κ : ℝ) (α :
    (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ) : IsConsistentFlux Ω (plasmaFluxY γi γe χ κ)
      (plasmaRusanovFluxY γi γe χ κ α) :=
  isConsistentFlux_llf_aux α (isConsistentFlux_arithmeticMeanFlux Ω (plasmaFluxY γi γe χ κ))

end EntropyStableAndRusanovFluxes

/-! ### Non-vacuity witnesses -/
section NonVacuity

private lemma samplePlasmaCons2_mem_and_ne :
    let W₂ : Fin 5 → ℝ := ![2, 0, 0, 0, 2]
    let U₂ := fin18OfBlocks (fluidConsOfPrim (4 / 3) W₂) (fluidConsOfPrim (4 / 3) W₂)
      ![1, 0, 0, 0, 1 / 2, 0, 0, 0]
    U₂ ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) ∧ samplePlasmaCons ≠ U₂ := by
  intro W₂ U₂; have hW₂ : AdmissibleFluidPrim W₂ := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num [W₂]
  refine ⟨?_, ?_⟩
  · rw [mem_admissiblePlasmaConsSet, fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks]
    exact ⟨⟨W₂, hW₂, rfl⟩, ⟨W₂, hW₂, rfl⟩⟩
  · intro heq; have h1 : fluidIonBlock samplePlasmaCons 1 = fluidIonBlock U₂ 1 := by rw [heq]
    rw [samplePlasmaCons_def, fluidIonBlock_fin18OfBlocks, fluidIonBlock_fin18OfBlocks] at h1
    simp only [fluidConsOfPrim_one, sampleFluidPrim_zero, sampleFluidPrim_one,
      fluidEnthalpy_sampleFluidPrim, lorentzFactor_sampleFluidPrim] at h1; norm_num [W₂] at h1
/-- Concrete consistency witness for `plasmaECFluxX` at `samplePlasmaCons` (`0`-entry `3 / 4`). -/
theorem plasmaECFluxX_samplePlasmaCons_consistent : plasmaECFluxX (4 / 3) (4 / 3) 1 1
      samplePlasmaCons samplePlasmaCons = plasmaFluxX (4 / 3) (4 / 3) 1 1 samplePlasmaCons ∧
    plasmaECFluxX (4 / 3) (4 / 3) 1 1 samplePlasmaCons samplePlasmaCons 0 = 3 / 4 := by
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hcons := (isConsistentFlux_plasmaECFluxX hγ hγ 1 1).apply
    samplePlasmaCons_mem_admissiblePlasmaConsSet
  refine ⟨hcons, ?_⟩
  rw [hcons]; change fluidIonBlock (plasmaFluxX (4 / 3) (4 / 3) 1 1 samplePlasmaCons) 0 = 3 / 4
  rw [fluidIonBlock_plasmaFluxX, samplePlasmaCons_def, fluidIonBlock_fin18OfBlocks,
    fluidFluxX_fluidConsOfPrim hγ admissibleFluidPrim_sampleFluidPrim, fluidFluxPrimX_zero,
    fluidConsOfPrim_zero, sampleFluidPrim_zero, sampleFluidPrim_one, lorentzFactor_sampleFluidPrim]
  norm_num
/-- Concrete Tadmor entropy-conservation witness for `plasmaECFluxX` across two distinct states. -/
theorem plasmaECFluxX_samplePlasmaCons_tadmor_witness :
    let W₂ : Fin 5 → ℝ := ![2, 0, 0, 0, 2]
    let U₂ := fin18OfBlocks (fluidConsOfPrim (4 / 3) W₂) (fluidConsOfPrim (4 / 3) W₂)
      ![1, 0, 0, 0, 1 / 2, 0, 0, 0]
    U₂ ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) ∧ samplePlasmaCons ≠ U₂ ∧
      (plasmaEntropyVar (4 / 3) (4 / 3) U₂ - plasmaEntropyVar (4 / 3) (4 / 3) samplePlasmaCons) ⬝ᵥ
        plasmaECFluxX (4 / 3) (4 / 3) 1 1 samplePlasmaCons U₂ = fluxPotential (plasmaFluxX (4 / 3)
          (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3))
          U₂ - fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3)
          1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) samplePlasmaCons := by
  intro W₂ U₂; have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  obtain ⟨hU₂, hne⟩ := samplePlasmaCons2_mem_and_ne
  exact ⟨hU₂, hne, (isEntropyConservativeFlux_plasmaECFluxX hγ hγ 1 1).tadmor_eq_right_sub_left
    samplePlasmaCons_mem_admissiblePlasmaConsSet hU₂⟩
/-- Strict entropy-dissipation witness for `plasmaLLFECFluxX` with `interfaceWaveSpeedX`. -/
theorem plasmaLLFECFluxX_samplePlasmaCons_strict_dissipation :
    let W₂ : Fin 5 → ℝ := ![2, 0, 0, 0, 2]
    let U₂ := fin18OfBlocks (fluidConsOfPrim (4 / 3) W₂) (fluidConsOfPrim (4 / 3) W₂)
      ![1, 0, 0, 0, 1 / 2, 0, 0, 0]
    let α := interfaceWaveSpeedX (4 / 3) (4 / 3) 1 1
    (plasmaEntropyVar (4 / 3) (4 / 3) U₂ - plasmaEntropyVar (4 / 3) (4 / 3) samplePlasmaCons) ⬝ᵥ
      plasmaLLFECFluxX (4 / 3) (4 / 3) 1 1 α samplePlasmaCons U₂ < fluxPotential (plasmaFluxX
        (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3)
        (4 / 3)) U₂ - fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3)
        (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) samplePlasmaCons := by
  intro W₂ U₂ α; have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  obtain ⟨hU₂, hne⟩ := samplePlasmaCons2_mem_and_ne
  have hmono := plasmaEntropyVar_dot_sub_pos hγ hγ samplePlasmaCons_mem_admissiblePlasmaConsSet hU₂
    hne
  have hα_pos : 0 < α samplePlasmaCons U₂ :=
    lt_of_lt_of_le zero_lt_one (one_le_interfaceWaveSpeedX (4 / 3) (4 / 3) 1 1 _ _)
  have heq := (isEntropyConservativeFlux_plasmaECFluxX hγ hγ 1 1).tadmor_eq_right_sub_left
    samplePlasmaCons_mem_admissiblePlasmaConsSet hU₂
  rw [plasmaLLFECFluxX_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul, heq]
  linarith [mul_pos (div_pos hα_pos two_pos) hmono]
/-- Concrete entropy-stability witness for `plasmaMatrixESFluxX` with identity dissipation. -/
theorem plasmaMatrixESFluxX_samplePlasmaCons_witness : IsEntropyStableFlux
    (admissiblePlasmaConsSet (4 / 3) (4 / 3)) (plasmaFluxX (4 / 3) (4 / 3) 1 1)
    (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3))
    (plasmaMatrixESFluxX (4 / 3) (4 / 3) 1 1 fun _ _ ↦ 1) := by
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  exact isEntropyStableFlux_plasmaMatrixESFluxX hγ hγ 1 1 fun _ _ _ _ ↦ Matrix.PosSemidef.one

end NonVacuity

end Papers.arxiv_2310_09566
