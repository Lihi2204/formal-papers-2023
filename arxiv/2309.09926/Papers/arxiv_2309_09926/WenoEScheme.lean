module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09926.CompactonBenchmarks
public import Papers.arxiv_2309_09926.ConvectionWenoZ
public import Papers.arxiv_2309_09926.FluxTruncation
public import Papers.arxiv_2309_09926.IdealWeights
public import Papers.arxiv_2309_09926.LinearKdVBenchmarks
public import Papers.arxiv_2309_09926.ShiftedIndicators

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Full WENO-E Scheme, Fifth-Order Convergence, Erratum 3, and PDE Instantiations

End-to-end formalization of the full fifth-order WENO-E dispersive numerical flux
`wenoEFluxHalf` (unified on the 7-point stencil `{x_{i-2}, ..., x_{i+4}}` via
`wenoEFluxHalfStencil`), mirrored negative-part flux `wenoEFluxMinusHalf`, split dispersion
operator `wenoEDispersionOp`, conservative semidiscretization `wenoESemidiscreteRhs` wired
directly to the fifth-order WENO-Z convection flux `weno5ConvLFHalf` and `wenoEFluxSplitHalfGrid`,
sign-flip symmetries and exact mirror reduction, fifth-order spatial convergence theorems (both
`tripleAvg`, direct physical fluxes, and the full MOL RHS), the $\lambda \to 0$ limit, Erratum 3
disproofs and repaired Section 3.3 theory, and end-to-end instantiations on the Airy, KdV soliton,
and $K(2,2)$ compacton PDEs (`arXiv:2309.09926`, verified under standard Lean axioms).

## Main declarations

- Numerical fluxes, 7-point stencil & MOL scheme: `Papers.arxiv_2309_09926.wenoEFluxHalf`,
  `Papers.arxiv_2309_09926.gHat7Stencil`, `Papers.arxiv_2309_09926.gHat5Stencil`,
  `Papers.arxiv_2309_09926.wenoEWeightStencil`, `Papers.arxiv_2309_09926.wenoEFluxHalfStencil`,
  `Papers.arxiv_2309_09926.wenoEFluxHalfStencil_eq`,
  `Papers.arxiv_2309_09926.wenoEFluxMinusHalf`, `Papers.arxiv_2309_09926.wenoEFluxSplitHalf`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp`,
  `Papers.arxiv_2309_09926.wenoEFluxSplitHalfGrid`,
  `Papers.arxiv_2309_09926.wenoESemidiscreteRhs`,
  `Papers.arxiv_2309_09926.wenoESemidiscreteRhs_sum_Icc`,
  `Papers.arxiv_2309_09926.wenoESemidiscreteRhs_isBigO`,
  `Papers.arxiv_2309_09926.sspRk3Step_wenoE_const`.
- Symmetries & mirror reduction: `Papers.arxiv_2309_09926.fluxCoeffs7_neg_lam`,
  `Papers.arxiv_2309_09926.fluxCoeffs5_neg_lam`, `Papers.arxiv_2309_09926.fluxCoeffs7_neg_step`,
  `Papers.arxiv_2309_09926.fluxCoeffs5_neg_step`,
  `Papers.arxiv_2309_09926.idealWeights_neg_step`,
  `Papers.arxiv_2309_09926.wenoEWeight_reflect`,
  `Papers.arxiv_2309_09926.wenoEWeight_reflect_half`,
  `Papers.arxiv_2309_09926.wenoEFluxMinusHalf_diff_div_cubed_eq_neg_step`.
- Fifth-order spatial convergence & Remark 4.1:
  `Papers.arxiv_2309_09926.wenoEWeight_tripleAvg_shift_sub_linear_isBigO`,
  `Papers.arxiv_2309_09926.wenoEFluxHalf_sub_secondCentralDiff_isBigO`,
  `Papers.arxiv_2309_09926.wenoEFluxHalf_diff_div_cubed_isBigO`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp_tripleAvg_isBigO`,
  `Papers.arxiv_2309_09926.wenoEFluxHalf_direct_diff_div_cubed_isBigO`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp_direct_isBigO`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp_splitting_direct_isBigO`,
  `Papers.arxiv_2309_09926.wenoEFluxHalf_tendsto_poly`.
- Erratum 3 & PDE instantiations: `Papers.arxiv_2309_09926.wenoEFlux_gnw_erratum3`,
  `Papers.arxiv_2309_09926.wenoEWeighted_remainder_erratum3`,
  `Papers.arxiv_2309_09926.fifthOrder_without_sq_weight_rate_erratum3`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp_airySol_isBigO`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp_kdvSolitonEx3_isBigO`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp_compactonK22_interior_isBigO`.

## Source correspondence

`Dispersive_LR.tex`: MOL discretization (lines 175–184),
Section 2.1 (`\label{Gnw}`, line 475; `\label{eqn:Apm}`–`\label{eqn:Bpm}`, lines 487–514),
Algorithm 1 (`\label{alg:Alg_WenoE}`, lines 611–630), Remark 4.1 (lines 640–664), and Section 4
Examples 1, 3, and 5.

## Formalization Notes

**Erratum 3 (`lines 475, 501, 505–511`)** (see also `WenoE2DAndLipschitz.lean` /
`README.md#formalization-notes` for
Erratum 8 on line 184):
1. Line 475 prints `i+1/2` on the right-hand side for both `i ± 1/2`, whereas
   `gHatWeighted` at `0` and `-Δx` differ (`wenoEFlux_gnw_erratum3`).
2. Line 501 factors a uniform `O(Δx^3)` out of `∑ (ω⁺ - d) - ∑ (ω⁻ - d)`, whereas for
   `h(x) = x^6 / 720`, `ω⁺ = ![0, 0, 1]`, `ω⁻ = ![1, 0, 0]`, both factored sums and `bCoeff5`
   vanish identically while the error has a nonzero `(3/8) * Δx^3` term
   (`wenoEWeighted_remainder_erratum3`).
3. Lines 505–511 claim `ω_m^± - d_m = O(Δx^2)` is necessary for fifth-order convergence, whereas
   `ω(lam, Δx) = d(lam, Δx) + Δx * ![1, 0, -1]` achieves fifth-order accuracy despite failing
   `O(Δx^2)` (`fifthOrder_without_sq_weight_rate_erratum3`).
-/

public section

namespace Papers.arxiv_2309_09926

open Filter Matrix Set
open scoped Asymptotics Matrix Topology

/-! ### 1. WENO-E Numerical Fluxes, Dispersion Operator, and MOL / SSP-RK3 Scheme -/

section WenoEFluxDefs

/-- Nonlinear positive WENO-E numerical flux at cell interface `x₀ + Δx / 2` using the
exponential ideal weights `idealWeights lam Δx` and nonlinear WENO-E weights evaluated at
`x₀ + Δx / 2` (uniting the weight and flux evaluations on $\{x_{i-2}, \dots, x_{i+4}\}$). -/
noncomputable def wenoEFluxHalf (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  gHatWeighted (wenoEWeight (idealWeights lam Δx) g (x₀ + Δx / 2) Δx) lam Δx g x₀

/-- Definition lemma for `wenoEFluxHalf`. -/
theorem wenoEFluxHalf_def (lam Δx : ℝ) (g : ℝ → ℝ) :
    wenoEFluxHalf lam Δx g = fun x₀ ↦
      gHatWeighted (wenoEWeight (idealWeights lam Δx) g (x₀ + Δx / 2) Δx) lam Δx g x₀ := by rfl

/-- Evaluation lemma for `wenoEFluxHalf`. -/
@[simp, grind =] theorem wenoEFluxHalf_apply (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    wenoEFluxHalf lam Δx g x₀ =
      gHatWeighted (wenoEWeight (idealWeights lam Δx) g (x₀ + Δx / 2) Δx) lam Δx g x₀ := by rfl

/-- Exact algebraic splitting of `wenoEFluxHalf` into `gHat7` plus weight perturbations. -/
theorem wenoEFluxHalf_eq_gHat7_add_sum_sub {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) (hc0 : fluxCoeffs5 0 lam Δx 0 ≠ 0)
    (hc1 : fluxCoeffs5 1 lam Δx 0 ≠ 0) (hc2 : fluxCoeffs5 2 lam Δx 0 ≠ 0)
    (g : ℝ → ℝ) (x₀ : ℝ) :
    wenoEFluxHalf lam Δx g x₀ =
      gHat7 lam Δx g x₀ +
        ∑ m : Fin 3,
          (wenoEWeight (idealWeights lam Δx) g (x₀ + Δx / 2) Δx m - idealWeights lam Δx m) *
            gHat5 m lam Δx g x₀ :=
  gHatWeighted_eq_gHat7_add_sum_sub hlam hΔx hspan hc0 hc1 hc2 _ g x₀

/-- Seven-point linear dispersion flux $\hat{G}_{i+1/2}$ viewed on stencil vector `v : Fin 7 → ℝ`.
-/
noncomputable def gHat7Stencil (lam Δx : ℝ) (v : Fin 7 → ℝ) : ℝ :=
  ∑ j : Fin 7, fluxCoeffs7 lam Δx j * v j

theorem gHat7Stencil_def (lam Δx : ℝ) (v : Fin 7 → ℝ) :
    gHat7Stencil lam Δx v = ∑ j : Fin 7, fluxCoeffs7 lam Δx j * v j := by rfl

@[simp, grind =] theorem gHat7Stencil_apply (lam Δx : ℝ) (v : Fin 7 → ℝ) :
    gHat7Stencil lam Δx v = ∑ j : Fin 7, fluxCoeffs7 lam Δx j * v j := by rfl

/-- Five-point substencil linear dispersion flux $\hat{G}^{(m)}_{i+1/2}$ on `v : Fin 7 → ℝ`. -/
noncomputable def gHat5Stencil (m : Fin 3) (lam Δx : ℝ) (v : Fin 7 → ℝ) : ℝ :=
  ∑ j : Fin 5, fluxCoeffs5 m lam Δx j * v ⟨m.1 + j.1, by omega⟩

theorem gHat5Stencil_def (m : Fin 3) (lam Δx : ℝ) (v : Fin 7 → ℝ) :
    gHat5Stencil m lam Δx v =
      ∑ j : Fin 5, fluxCoeffs5 m lam Δx j * v ⟨m.1 + j.1, by omega⟩ := by rfl

@[simp, grind =] theorem gHat5Stencil_apply (m : Fin 3) (lam Δx : ℝ) (v : Fin 7 → ℝ) :
    gHat5Stencil m lam Δx v =
      ∑ j : Fin 5, fluxCoeffs5 m lam Δx j * v ⟨m.1 + j.1, by omega⟩ := by rfl

/-- Third-order generalized undivided difference $\mathcal{D}_m^3$ on `v : Fin 7 → ℝ`. -/
noncomputable def divDiff3Stencil (m : Fin 3) (v : Fin 7 → ℝ) : ℝ :=
  ∑ j : Fin 5, dmCoeffs3 m j * v ⟨m.1 + j.1, by omega⟩

/-- Fourth-order generalized undivided difference $\mathcal{D}_m^4$ on `v : Fin 7 → ℝ`. -/
noncomputable def divDiff4Stencil (m : Fin 3) (v : Fin 7 → ℝ) : ℝ :=
  ∑ j : Fin 5, dmCoeffs4 m j * v ⟨m.1 + j.1, by omega⟩

/-- Local $L^1$ smoothness indicator $\beta_m$ on the 7-point stencil vector `v : Fin 7 → ℝ`. -/
noncomputable def betaIndicatorStencil (m : Fin 3) (v : Fin 7 → ℝ) : ℝ :=
  |divDiff3Stencil m v| + |divDiff4Stencil m v|

/-- Global $L^1$ smoothness indicator $\zeta = |\beta_0 - \beta_2|$ on `v : Fin 7 → ℝ`. -/
noncomputable def zetaIndicatorStencil (v : Fin 7 → ℝ) : ℝ :=
  |betaIndicatorStencil 0 v - betaIndicatorStencil 2 v|

/-- WENO-E nonlinear weight $\omega_m$ as a function of the 7-point stencil `v : Fin 7 → ℝ`. -/
noncomputable def wenoEWeightStencil (d : Fin 3 → ℝ) (Δx : ℝ) (v : Fin 7 → ℝ) (m : Fin 3) : ℝ :=
  NumericalAnalysis.FiniteVolume.wenoZWeight (Δx ^ 2) (zetaIndicatorStencil v) d
    (fun k ↦ betaIndicatorStencil k v) m

/-- Positive WENO-E numerical dispersion flux as a 7-variable stencil map `Fin 7 → ℝ → ℝ`. -/
noncomputable def wenoEFluxHalfStencil (lam Δx : ℝ) (v : Fin 7 → ℝ) : ℝ :=
  ∑ m : Fin 3, wenoEWeightStencil (idealWeights lam Δx) Δx v m * gHat5Stencil m lam Δx v

@[simp, grind =] theorem divDiff3Stencil_apply (m : Fin 3) (v : Fin 7 → ℝ) :
    divDiff3Stencil m v = ∑ j : Fin 5, dmCoeffs3 m j * v ⟨m.1 + j.1, by omega⟩ := by rfl

@[simp, grind =] theorem divDiff4Stencil_apply (m : Fin 3) (v : Fin 7 → ℝ) :
    divDiff4Stencil m v = ∑ j : Fin 5, dmCoeffs4 m j * v ⟨m.1 + j.1, by omega⟩ := by rfl

@[simp, grind =] theorem betaIndicatorStencil_apply (m : Fin 3) (v : Fin 7 → ℝ) :
    betaIndicatorStencil m v = |divDiff3Stencil m v| + |divDiff4Stencil m v| := by rfl

@[simp, grind =] theorem zetaIndicatorStencil_apply (v : Fin 7 → ℝ) :
    zetaIndicatorStencil v = |betaIndicatorStencil 0 v - betaIndicatorStencil 2 v| := by rfl

@[simp, grind =] theorem wenoEWeightStencil_apply (d : Fin 3 → ℝ) (Δx : ℝ) (v : Fin 7 → ℝ)
    (m : Fin 3) :
    wenoEWeightStencil d Δx v m = NumericalAnalysis.FiniteVolume.wenoZWeight (Δx ^ 2)
      (zetaIndicatorStencil v) d (fun k ↦ betaIndicatorStencil k v) m := by rfl

@[simp, grind =] theorem wenoEFluxHalfStencil_apply (lam Δx : ℝ) (v : Fin 7 → ℝ) :
    wenoEFluxHalfStencil lam Δx v =
      ∑ m : Fin 3, wenoEWeightStencil (idealWeights lam Δx) Δx v m * gHat5Stencil m lam Δx v := by
  rfl

theorem gHat7Stencil_eq (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    gHat7Stencil lam Δx (fun j ↦ g (x₀ + ((j : ℝ) - 2) * Δx)) = gHat7 lam Δx g x₀ := by
  rw [gHat7Stencil_apply, gHat7_apply]

theorem gHat5Stencil_eq (m : Fin 3) (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    gHat5Stencil m lam Δx (fun j ↦ g (x₀ + ((j : ℝ) - 2) * Δx)) = gHat5 m lam Δx g x₀ := by
  rw [gHat5Stencil_apply, gHat5_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; push_cast; ring

theorem divDiff3Stencil_eq (m : Fin 3) (g : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff3Stencil m (fun j ↦ g (x₀ + ((j : ℝ) - 2) * Δx)) =
      divDiff3 m g (x₀ + Δx / 2) Δx := by
  rw [divDiff3Stencil_apply, divDiff3_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; simp only [subStencilShift_apply]; push_cast; ring

theorem divDiff4Stencil_eq (m : Fin 3) (g : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff4Stencil m (fun j ↦ g (x₀ + ((j : ℝ) - 2) * Δx)) =
      divDiff4 m g (x₀ + Δx / 2) Δx := by
  rw [divDiff4Stencil_apply, divDiff4_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; simp only [subStencilShift_apply]; push_cast; ring

theorem wenoEFluxHalfStencil_eq (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    wenoEFluxHalfStencil lam Δx (fun j ↦ g (x₀ + ((j : ℝ) - 2) * Δx)) =
      wenoEFluxHalf lam Δx g x₀ := by
  have hb : ∀ k : Fin 3,
      betaIndicatorStencil k (fun j ↦ g (x₀ + ((j : ℝ) - 2) * Δx)) =
        betaIndicator k g (x₀ + Δx / 2) Δx := fun k ↦ by
    simp only [betaIndicatorStencil_apply, betaIndicator_def, divDiff3Stencil_eq,
      divDiff4Stencil_eq]
  have hz : zetaIndicatorStencil (fun j ↦ g (x₀ + ((j : ℝ) - 2) * Δx)) =
      zetaIndicator g (x₀ + Δx / 2) Δx := by
    simp only [zetaIndicatorStencil_apply, zetaIndicator_def, hb 0, hb 2]
  have hw : ∀ m : Fin 3,
      wenoEWeightStencil (idealWeights lam Δx) Δx (fun j ↦ g (x₀ + ((j : ℝ) - 2) * Δx)) m =
        wenoEWeight (idealWeights lam Δx) g (x₀ + Δx / 2) Δx m := fun m ↦ by
    simp only [wenoEWeightStencil_apply, wenoEWeight_def, hz, hb]
  rw [wenoEFluxHalfStencil_apply, wenoEFluxHalf_apply, gHatWeighted_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hw m, gHat5Stencil_eq]

/-- Constant-state annihilation of `wenoEFluxHalfStencil` for `lam ≠ 0`, `Δx ≠ 0`. -/
theorem wenoEFluxHalfStencil_const {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) (c : ℝ) :
    wenoEFluxHalfStencil lam Δx (fun _ ↦ c) = 0 := by
  rw [wenoEFluxHalfStencil_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [gHat5Stencil_apply, ← Finset.sum_mul, sum_fluxCoeffs5 m hlam hΔx, zero_mul, mul_zero]

/-- Mirror reflection identity for `gHat7` across the cell interface `x₀ + Δx / 2`. -/
theorem gHat7_reflect (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    gHat7 lam Δx (fun t ↦ g (2 * x₀ + Δx - t)) x₀ =
      ∑ j : Fin 7, fluxCoeffs7 lam Δx j * g (x₀ + (3 - (j : ℝ)) * Δx) := by
  rw [gHat7_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ring

/-- Mirror reflection identity for `gHat5 m` across the cell interface `x₀ + Δx / 2`. -/
theorem gHat5_reflect (m : Fin 3) (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    gHat5 m lam Δx (fun t ↦ g (2 * x₀ + Δx - t)) x₀ =
      ∑ j : Fin 5, fluxCoeffs5 m lam Δx j * g (x₀ + (3 - (m : ℝ) - (j : ℝ)) * Δx) := by
  rw [gHat5_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ring

/-- Mirrored negative-part WENO-E numerical flux $\hat{G}^-_{i + 1/2}$ obtained by reflecting
`gMinus` across the interface `x₀ + Δx / 2`. -/
noncomputable def wenoEFluxMinusHalf (lam Δx : ℝ) (gMinus : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  wenoEFluxHalf lam Δx (fun t ↦ gMinus (2 * x₀ + Δx - t)) x₀

/-- Definition lemma for `wenoEFluxMinusHalf`. -/
theorem wenoEFluxMinusHalf_def (lam Δx : ℝ) (gMinus : ℝ → ℝ) :
    wenoEFluxMinusHalf lam Δx gMinus =
      fun x₀ ↦ wenoEFluxHalf lam Δx (fun t ↦ gMinus (2 * x₀ + Δx - t)) x₀ := by rfl

/-- Evaluation lemma for `wenoEFluxMinusHalf`. -/
@[simp, grind =] theorem wenoEFluxMinusHalf_apply (lam Δx : ℝ) (gMinus : ℝ → ℝ) (x₀ : ℝ) :
    wenoEFluxMinusHalf lam Δx gMinus x₀ =
      wenoEFluxHalf lam Δx (fun t ↦ gMinus (2 * x₀ + Δx - t)) x₀ := by rfl

/-- Total split WENO-E numerical flux $\hat{G}_{i + 1/2} = \hat{G}^+ + \hat{G}^-$. -/
noncomputable def wenoEFluxSplitHalf (lam Δx : ℝ) (gPlus gMinus : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  wenoEFluxHalf lam Δx gPlus x₀ + wenoEFluxMinusHalf lam Δx gMinus x₀

/-- Definition lemma for `wenoEFluxSplitHalf`. -/
theorem wenoEFluxSplitHalf_def (lam Δx : ℝ) (gPlus gMinus : ℝ → ℝ) :
    wenoEFluxSplitHalf lam Δx gPlus gMinus =
      fun x₀ ↦ wenoEFluxHalf lam Δx gPlus x₀ + wenoEFluxMinusHalf lam Δx gMinus x₀ := by rfl

/-- Evaluation lemma for `wenoEFluxSplitHalf`. -/
@[simp, grind =] theorem wenoEFluxSplitHalf_apply (lam Δx : ℝ) (gPlus gMinus : ℝ → ℝ)
    (x₀ : ℝ) :
    wenoEFluxSplitHalf lam Δx gPlus gMinus x₀ =
      wenoEFluxHalf lam Δx gPlus x₀ + wenoEFluxMinusHalf lam Δx gMinus x₀ := by rfl

/-- Conservative third-derivative WENO-E finite difference operator at `x₀`. -/
noncomputable def wenoEDispersionOp (lam Δx : ℝ) (gPlus gMinus : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  (wenoEFluxSplitHalf lam Δx gPlus gMinus x₀ -
    wenoEFluxSplitHalf lam Δx gPlus gMinus (x₀ - Δx)) / Δx ^ 3

/-- Definition lemma for `wenoEDispersionOp`. -/
theorem wenoEDispersionOp_def (lam Δx : ℝ) (gPlus gMinus : ℝ → ℝ) :
    wenoEDispersionOp lam Δx gPlus gMinus = fun x₀ ↦
      (wenoEFluxSplitHalf lam Δx gPlus gMinus x₀ -
        wenoEFluxSplitHalf lam Δx gPlus gMinus (x₀ - Δx)) / Δx ^ 3 := by rfl

/-- Evaluation lemma for `wenoEDispersionOp`. -/
@[simp, grind =] theorem wenoEDispersionOp_apply (lam Δx : ℝ) (gPlus gMinus : ℝ → ℝ) (x₀ : ℝ) :
    wenoEDispersionOp lam Δx gPlus gMinus x₀ =
      (wenoEFluxSplitHalf lam Δx gPlus gMinus x₀ -
        wenoEFluxSplitHalf lam Δx gPlus gMinus (x₀ - Δx)) / Δx ^ 3 := by rfl

/-- Grid-indexed split WENO-E dispersion numerical flux at interface `i + 1/2`. -/
noncomputable def wenoEDispersionFluxGrid (lam Δx x₀ : ℝ) (gPlus gMinus : ℝ → ℝ) (i : ℤ) : ℝ :=
  wenoEFluxSplitHalf lam Δx gPlus gMinus (gridNode x₀ Δx i)

/-- Definition lemma for `wenoEDispersionFluxGrid`. -/
theorem wenoEDispersionFluxGrid_def (lam Δx x₀ : ℝ) (gPlus gMinus : ℝ → ℝ) :
    wenoEDispersionFluxGrid lam Δx x₀ gPlus gMinus =
      fun i ↦ wenoEFluxSplitHalf lam Δx gPlus gMinus (gridNode x₀ Δx i) := by rfl

/-- Evaluation lemma for `wenoEDispersionFluxGrid`. -/
@[simp, grind =] theorem wenoEDispersionFluxGrid_apply (lam Δx x₀ : ℝ) (gPlus gMinus : ℝ → ℝ)
    (i : ℤ) :
    wenoEDispersionFluxGrid lam Δx x₀ gPlus gMinus i =
      wenoEFluxSplitHalf lam Δx gPlus gMinus (gridNode x₀ Δx i) := by rfl

/-- Grid-vector positive WENO-E dispersion flux $\hat{G}^+_{i + 1/2}$ evaluated on `v : ℤ → ℝ`. -/
noncomputable def wenoEFluxHalfGrid (lam Δx : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  wenoEFluxHalfStencil lam Δx (fun j ↦ v (i + (j : ℤ) - 2))

/-- Grid-vector mirrored negative WENO-E dispersion flux $\hat{G}^-_{i + 1/2}$ on `v : ℤ → ℝ`. -/
noncomputable def wenoEFluxMinusHalfGrid (lam Δx : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  wenoEFluxHalfGrid lam Δx (fun k ↦ v (2 * i + 1 - k)) i

/-- Grid-vector total split WENO-E dispersion flux $\hat{G}_{i + 1/2}$ on cell values
`u : ℤ → ℝ` (`Algorithm 1 Step 3`). -/
noncomputable def wenoEFluxSplitHalfGrid (lam Δx : ℝ) (gPlus gMinus : ℝ → ℝ)
    (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  wenoEFluxHalfGrid lam Δx (fun k ↦ gPlus (u k)) i +
    wenoEFluxMinusHalfGrid lam Δx (fun k ↦ gMinus (u k)) i

@[simp, grind =] theorem wenoEFluxHalfGrid_apply (lam Δx : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    wenoEFluxHalfGrid lam Δx v i =
      wenoEFluxHalfStencil lam Δx (fun j ↦ v (i + (j : ℤ) - 2)) := by rfl

@[simp, grind =] theorem wenoEFluxMinusHalfGrid_apply (lam Δx : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    wenoEFluxMinusHalfGrid lam Δx v i =
      wenoEFluxHalfGrid lam Δx (fun k ↦ v (2 * i + 1 - k)) i := by rfl

@[simp, grind =] theorem wenoEFluxSplitHalfGrid_apply (lam Δx : ℝ) (gPlus gMinus : ℝ → ℝ)
    (u : ℤ → ℝ) (i : ℤ) :
    wenoEFluxSplitHalfGrid lam Δx gPlus gMinus u i =
      wenoEFluxHalfGrid lam Δx (fun k ↦ gPlus (u k)) i +
        wenoEFluxMinusHalfGrid lam Δx (fun k ↦ gMinus (u k)) i := by rfl

/-- Constant-state annihilation of `wenoEFluxSplitHalfGrid` for `lam ≠ 0`, `Δx ≠ 0`. -/
theorem wenoEFluxSplitHalfGrid_const {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (gPlus gMinus : ℝ → ℝ) (c : ℝ) (i : ℤ) :
    wenoEFluxSplitHalfGrid lam Δx gPlus gMinus (fun _ ↦ c) i = 0 := by
  rw [wenoEFluxSplitHalfGrid_apply, wenoEFluxMinusHalfGrid_apply, wenoEFluxHalfGrid_apply,
    wenoEFluxHalfGrid_apply, wenoEFluxHalfStencil_const hlam hΔx (gPlus c),
    wenoEFluxHalfStencil_const hlam hΔx (gMinus c), zero_add]

/-- Grid-node identification connecting `wenoEFluxSplitHalfGrid` to `wenoEFluxSplitHalf`. -/
theorem wenoEFluxSplitHalfGrid_gridNode (lam Δx x₀ : ℝ) (gPlus gMinus u : ℝ → ℝ) (i : ℤ) :
    wenoEFluxSplitHalfGrid lam Δx gPlus gMinus (fun k ↦ u (gridNode x₀ Δx k)) i =
      wenoEFluxSplitHalf lam Δx (fun x ↦ gPlus (u x)) (fun x ↦ gMinus (u x))
        (gridNode x₀ Δx i) := by
  have hp : wenoEFluxHalfGrid lam Δx (fun k ↦ gPlus (u (gridNode x₀ Δx k))) i =
      wenoEFluxHalf lam Δx (fun x ↦ gPlus (u x)) (gridNode x₀ Δx i) := by
    rw [wenoEFluxHalfGrid_apply]
    have harg : (fun j : Fin 7 ↦ gPlus (u (gridNode x₀ Δx (i + (j : ℤ) - 2)))) =
        fun j : Fin 7 ↦ gPlus (u (gridNode x₀ Δx i + ((j : ℝ) - 2) * Δx)) := by
      ext j; congr 2; simp only [gridNode_def]; push_cast; ring
    rw [harg]
    exact wenoEFluxHalfStencil_eq lam Δx (fun x ↦ gPlus (u x)) (gridNode x₀ Δx i)
  have hm : wenoEFluxMinusHalfGrid lam Δx (fun k ↦ gMinus (u (gridNode x₀ Δx k))) i =
      wenoEFluxMinusHalf lam Δx (fun x ↦ gMinus (u x)) (gridNode x₀ Δx i) := by
    rw [wenoEFluxMinusHalfGrid_apply, wenoEFluxHalfGrid_apply, wenoEFluxMinusHalf_apply]
    have harg : (fun j : Fin 7 ↦
          gMinus (u (gridNode x₀ Δx (2 * i + 1 - (i + (j : ℤ) - 2))))) =
        fun j : Fin 7 ↦
          gMinus (u (2 * gridNode x₀ Δx i + Δx - (gridNode x₀ Δx i + ((j : ℝ) - 2) * Δx))) := by
      ext j; congr 2; simp only [gridNode_def]; push_cast; ring
    rw [harg]
    exact wenoEFluxHalfStencil_eq lam Δx
      (fun t ↦ gMinus (u (2 * gridNode x₀ Δx i + Δx - t))) (gridNode x₀ Δx i)
  rw [wenoEFluxSplitHalfGrid_apply, wenoEFluxSplitHalf_apply, hp, hm]

/-- Full method-of-lines semidiscrete right-hand side for the WENO-E scheme at grid cell `i`,
combining the fifth-order WENO-Z convection flux `weno5ConvLFHalf` (`Algorithm 1 Step 2(b)`)
with the split fifth-order WENO-E dispersion flux `wenoEFluxSplitHalfGrid`
(`Algorithm 1 Step 3`). -/
noncomputable def wenoESemidiscreteRhs (lam Δx α : ℝ) (f gPlus gMinus : ℝ → ℝ)
    (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  molSemidiscreteRhs Δx (weno5ConvLFHalf (Δx ^ 2) α f u)
    (wenoEFluxSplitHalfGrid lam Δx gPlus gMinus u) i

/-- Definition lemma for `wenoESemidiscreteRhs`. -/
theorem wenoESemidiscreteRhs_def (lam Δx α : ℝ) (f gPlus gMinus : ℝ → ℝ) (u : ℤ → ℝ) :
    wenoESemidiscreteRhs lam Δx α f gPlus gMinus u = fun i ↦
      molSemidiscreteRhs Δx (weno5ConvLFHalf (Δx ^ 2) α f u)
        (wenoEFluxSplitHalfGrid lam Δx gPlus gMinus u) i := by rfl

/-- Evaluation lemma for `wenoESemidiscreteRhs`. -/
@[simp, grind =] theorem wenoESemidiscreteRhs_apply (lam Δx α : ℝ) (f gPlus gMinus : ℝ → ℝ)
    (u : ℤ → ℝ) (i : ℤ) :
    wenoESemidiscreteRhs lam Δx α f gPlus gMinus u i =
      molSemidiscreteRhs Δx (weno5ConvLFHalf (Δx ^ 2) α f u)
        (wenoEFluxSplitHalfGrid lam Δx gPlus gMinus u) i := by rfl

/-- Exact annihilation of constant states by `wenoEFluxHalf` for `lam ≠ 0`, `Δx ≠ 0`. -/
theorem wenoEFluxHalf_const {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) (c x₀ : ℝ) :
    wenoEFluxHalf lam Δx (fun _ ↦ c) x₀ = 0 := by
  rw [wenoEFluxHalf_apply, gHatWeighted_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [gHat5_apply, ← Finset.sum_mul, sum_fluxCoeffs5 m hlam hΔx, zero_mul, mul_zero]

/-- Exact annihilation of constant split fluxes by `wenoEFluxSplitHalf`. -/
theorem wenoEFluxSplitHalf_const {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (c₁ c₂ x₀ : ℝ) :
    wenoEFluxSplitHalf lam Δx (fun _ ↦ c₁) (fun _ ↦ c₂) x₀ = 0 := by
  rw [wenoEFluxSplitHalf_apply, wenoEFluxHalf_const hlam hΔx, wenoEFluxMinusHalf_apply]
  simpa using wenoEFluxHalf_const hlam hΔx c₂ x₀

/-- Exact annihilation of constant states `u ≡ c` by `wenoESemidiscreteRhs`. -/
theorem wenoESemidiscreteRhs_const {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (α : ℝ) (f gPlus gMinus : ℝ → ℝ) (c : ℝ) (i : ℤ) :
    wenoESemidiscreteRhs lam Δx α f gPlus gMinus (fun _ ↦ c) i = 0 := by
  have hε : 0 < Δx ^ 2 := sq_pos_of_ne_zero hΔx
  rw [wenoESemidiscreteRhs_apply, molSemidiscreteRhs_def,
    weno5ConvLFHalf_const hε α f c i, weno5ConvLFHalf_const hε α f c (i - 1),
    wenoEFluxSplitHalfGrid_const hlam hΔx gPlus gMinus c i,
    wenoEFluxSplitHalfGrid_const hlam hΔx gPlus gMinus c (i - 1)]
  ring

/-- Constant-state preservation under one SSP-RK3 time step of the full WENO-E scheme. -/
theorem sspRk3Step_wenoE_const {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (α : ℝ) (f gPlus gMinus : ℝ → ℝ) (c dt : ℝ) :
    sspRk3Step (wenoESemidiscreteRhs lam Δx α f gPlus gMinus) dt (fun _ ↦ c) =
      fun _ ↦ c :=
  sspRk3Step_const (funext (wenoESemidiscreteRhs_const hlam hΔx α f gPlus gMinus c)) dt

/-- Exact conservative telescoping sum of `wenoESemidiscreteRhs` over `[iMin, iMax]`. -/
theorem wenoESemidiscreteRhs_sum_Icc (lam Δx α : ℝ) (f gPlus gMinus : ℝ → ℝ) (u : ℤ → ℝ)
    {iMin iMax : ℤ} (h : iMin ≤ iMax) :
    ∑ i ∈ Finset.Icc iMin iMax, wenoESemidiscreteRhs lam Δx α f gPlus gMinus u i =
      -(weno5ConvLFHalf (Δx ^ 2) α f u iMax - weno5ConvLFHalf (Δx ^ 2) α f u (iMin - 1)) / Δx -
        (wenoEFluxSplitHalfGrid lam Δx gPlus gMinus u iMax -
          wenoEFluxSplitHalfGrid lam Δx gPlus gMinus u (iMin - 1)) / Δx ^ 3 :=
  molSemidiscreteRhs_sum_Icc Δx (weno5ConvLFHalf (Δx ^ 2) α f u)
    (wenoEFluxSplitHalfGrid lam Δx gPlus gMinus u) h

/-- Grid-node identification connecting `wenoESemidiscreteRhs` to `weno5ConvOp` and
`wenoEDispersionOp`. -/
theorem wenoESemidiscreteRhs_gridNode (lam Δx α x₀ : ℝ) (f gPlus gMinus u : ℝ → ℝ) (i : ℤ) :
    wenoESemidiscreteRhs lam Δx α f gPlus gMinus (fun k ↦ u (gridNode x₀ Δx k)) i =
      -weno5ConvOp (Δx ^ 2) α f u (gridNode x₀ Δx i) Δx -
        wenoEDispersionOp lam Δx (fun x ↦ gPlus (u x)) (fun x ↦ gMinus (u x))
          (gridNode x₀ Δx i) := by
  have hpred : gridNode x₀ Δx (i - 1) = gridNode x₀ Δx i - Δx := by
    rw [gridNode_def, gridNode_def, Int.cast_sub, Int.cast_one]; ring
  rw [wenoESemidiscreteRhs_apply, molSemidiscreteRhs_def,
    weno5ConvLFHalf_gridNode, weno5ConvLFHalf_gridNode,
    wenoEFluxSplitHalfGrid_gridNode, wenoEFluxSplitHalfGrid_gridNode,
    weno5ConvOp_apply, wenoEDispersionOp_apply, hpred, neg_div]

end WenoEFluxDefs

/-! ### 2. Sign-Flip Symmetry and Exact Mirror Reduction -/

section SymmetryAndReflection

/-- Sign-flip symmetry `fluxCoeffs7 (-lam) Δx = fluxCoeffs7 lam Δx`. -/
theorem fluxCoeffs7_neg_lam {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) :
    fluxCoeffs7 (-lam) Δx = fluxCoeffs7 lam Δx := by
  let σ : Fin 7 → Fin 7 := ![0, 1, 2, 4, 3, 5, 6]
  let s : Fin 7 → ℝ := ![1, 1, 1, 1, 1, 1, -1]
  have hbasis : ∀ k : Fin 7, expBasis7 (-lam) k = fun t ↦ s k * expBasis7 lam (σ k) t := by
    intro k; ext t; fin_cases k <;>
      simp [σ, s, neg_mul, Real.cos_neg, Real.sin_neg]
  have hsys : (fluxMatrix7 (-lam) Δx)ᵀ *ᵥ fluxCoeffs7 lam Δx = fluxEval7 (-lam) Δx := by
    ext k
    have hk := congrFun (fluxMatrix7_transpose_mulVec_fluxCoeffs7 hlam hΔx hspan) (σ k)
    rw [Matrix.mulVec, dotProduct] at hk ⊢
    simp only [Matrix.transpose_apply, fluxMatrix7_apply] at hk ⊢
    simp_rw [hbasis k, tripleAvg_smul, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ j : Fin 7, tripleAvg Δx (expBasis7 lam (σ k)) (nodes7 Δx j) *
        fluxCoeffs7 lam Δx j = fluxEval7 lam Δx (σ k) from by simpa using hk]
    rw [fluxEval7_apply, fluxEval7_apply, hbasis k, secondCentralDiff_smul]
  have hdet : IsUnit (fluxMatrix7 (-lam) Δx)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_fluxMatrix7_ne_zero (neg_ne_zero.mpr hlam) hΔx
      (by simpa [neg_mul, abs_neg] using hspan))
  calc fluxCoeffs7 (-lam) Δx
      = (fluxMatrix7 (-lam) Δx)ᵀ⁻¹ *ᵥ ((fluxMatrix7 (-lam) Δx)ᵀ *ᵥ fluxCoeffs7 lam Δx) := by
        rw [fluxCoeffs7_def, hsys]
    _ = fluxCoeffs7 lam Δx := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Sign-flip symmetry `fluxCoeffs5 m (-lam) Δx = fluxCoeffs5 m lam Δx`. -/
theorem fluxCoeffs5_neg_lam (m : Fin 3) {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) :
    fluxCoeffs5 m (-lam) Δx = fluxCoeffs5 m lam Δx := by
  let σ : Fin 5 → Fin 5 := ![0, 1, 2, 4, 3]
  have hbasis : ∀ k : Fin 5, expBasis5 (-lam) k = expBasis5 lam (σ k) := by
    intro k; ext t; fin_cases k <;> simp [σ, neg_mul]
  have hsys : (fluxMatrix5 m (-lam) Δx)ᵀ *ᵥ fluxCoeffs5 m lam Δx = fluxEval5 (-lam) Δx := by
    ext k
    have hk := congrFun (fluxMatrix5_transpose_mulVec_fluxCoeffs5 m hlam hΔx) (σ k)
    rw [Matrix.mulVec, dotProduct] at hk ⊢
    simp only [Matrix.transpose_apply, fluxMatrix5_apply] at hk ⊢
    simp_rw [hbasis k]
    rw [hk, fluxEval5_apply, fluxEval5_apply, hbasis k]
  have hdet : IsUnit (fluxMatrix5 m (-lam) Δx)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_fluxMatrix5_ne_zero m (neg_ne_zero.mpr hlam) hΔx)
  calc fluxCoeffs5 m (-lam) Δx
      = (fluxMatrix5 m (-lam) Δx)ᵀ⁻¹ *ᵥ
          ((fluxMatrix5 m (-lam) Δx)ᵀ *ᵥ fluxCoeffs5 m lam Δx) := by
        rw [fluxCoeffs5_def, hsys]
    _ = fluxCoeffs5 m lam Δx := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Step-sign symmetry `fluxCoeffs7 lam (-Δx) = fluxCoeffs7 lam Δx`. -/
theorem fluxCoeffs7_neg_step {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) :
    fluxCoeffs7 lam (-Δx) = fluxCoeffs7 lam Δx := by
  have hspan' : |lam * (-Δx)| ≤ Real.pi / 6 := by simpa [mul_neg, abs_neg] using hspan
  calc fluxCoeffs7 lam (-Δx)
      = fluxCoeffs7 (lam * (-Δx)) 1 := fluxCoeffs7_scale hlam (neg_ne_zero.mpr hΔx) hspan'
    _ = fluxCoeffs7 (-(lam * Δx)) 1 := by ring_nf
    _ = fluxCoeffs7 (lam * Δx) 1 :=
        fluxCoeffs7_neg_lam (mul_ne_zero hlam hΔx) one_ne_zero (by simpa using hspan)
    _ = fluxCoeffs7 lam Δx := (fluxCoeffs7_scale hlam hΔx hspan).symm

/-- Step-sign symmetry `fluxCoeffs5 m lam (-Δx) = fluxCoeffs5 m lam Δx`. -/
theorem fluxCoeffs5_neg_step (m : Fin 3) {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) :
    fluxCoeffs5 m lam (-Δx) = fluxCoeffs5 m lam Δx := by
  calc fluxCoeffs5 m lam (-Δx)
      = fluxCoeffs5 m (lam * (-Δx)) 1 := fluxCoeffs5_scale m hlam (neg_ne_zero.mpr hΔx)
    _ = fluxCoeffs5 m (-(lam * Δx)) 1 := by ring_nf
    _ = fluxCoeffs5 m (lam * Δx) 1 := fluxCoeffs5_neg_lam m (mul_ne_zero hlam hΔx) one_ne_zero
    _ = fluxCoeffs5 m lam Δx := (fluxCoeffs5_scale m hlam hΔx).symm

/-- Step-sign symmetry `idealWeights lam (-Δx) = idealWeights lam Δx`. -/
theorem idealWeights_neg_step {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) :
    idealWeights lam (-Δx) = idealWeights lam Δx := by
  rw [idealWeights_def, idealWeights_def, fluxCoeffs7_neg_step hlam hΔx hspan,
    fluxCoeffs5_neg_step 0 hlam hΔx, fluxCoeffs5_neg_step 1 hlam hΔx,
    fluxCoeffs5_neg_step 2 hlam hΔx]

/-- Unconditional reflection invariance of `wenoEWeight` across the interface `x₀ + Δx / 2`. -/
theorem wenoEWeight_reflect (d : Fin 3 → ℝ) (g : ℝ → ℝ) (x₀ Δx : ℝ) (m : Fin 3) :
    wenoEWeight d (fun t ↦ g (2 * x₀ + Δx - t)) x₀ Δx m =
      wenoEWeight d g (x₀ + Δx) (-Δx) m := by
  have hd3 : ∀ k : Fin 3,
      divDiff3 k (fun t ↦ g (2 * x₀ + Δx - t)) x₀ Δx = divDiff3 k g (x₀ + Δx) (-Δx) := fun k ↦ by
    rw [divDiff3_def, divDiff3_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; ring
  have hd4 : ∀ k : Fin 3,
      divDiff4 k (fun t ↦ g (2 * x₀ + Δx - t)) x₀ Δx = divDiff4 k g (x₀ + Δx) (-Δx) := fun k ↦ by
    rw [divDiff4_def, divDiff4_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; ring
  have hb : ∀ k : Fin 3,
      betaIndicator k (fun t ↦ g (2 * x₀ + Δx - t)) x₀ Δx =
        betaIndicator k g (x₀ + Δx) (-Δx) := fun k ↦ by
    simp only [betaIndicator_def, hd3 k, hd4 k]
  have hz : zetaIndicator (fun t ↦ g (2 * x₀ + Δx - t)) x₀ Δx =
      zetaIndicator g (x₀ + Δx) (-Δx) := by
    simp only [zetaIndicator_def, hb 0, hb 2]
  simp only [wenoEWeight_def, hz, hb, show (-Δx) ^ 2 = Δx ^ 2 by ring]

/-- Unconditional reflection invariance of `wenoEWeight` centered at the half-node interface
`x₀ + Δx / 2`. -/
theorem wenoEWeight_reflect_half (d : Fin 3 → ℝ) (g : ℝ → ℝ) (x₀ Δx : ℝ) (m : Fin 3) :
    wenoEWeight d (fun t ↦ g (2 * x₀ + Δx - t)) (x₀ + Δx / 2) Δx m =
      wenoEWeight d g (x₀ + Δx + (-Δx) / 2) (-Δx) m := by
  have hd3 : ∀ k : Fin 3,
      divDiff3 k (fun t ↦ g (2 * x₀ + Δx - t)) (x₀ + Δx / 2) Δx =
        divDiff3 k g (x₀ + Δx + (-Δx) / 2) (-Δx) := fun k ↦ by
    rw [divDiff3_def, divDiff3_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; ring
  have hd4 : ∀ k : Fin 3,
      divDiff4 k (fun t ↦ g (2 * x₀ + Δx - t)) (x₀ + Δx / 2) Δx =
        divDiff4 k g (x₀ + Δx + (-Δx) / 2) (-Δx) := fun k ↦ by
    rw [divDiff4_def, divDiff4_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; ring
  have hb : ∀ k : Fin 3,
      betaIndicator k (fun t ↦ g (2 * x₀ + Δx - t)) (x₀ + Δx / 2) Δx =
        betaIndicator k g (x₀ + Δx + (-Δx) / 2) (-Δx) := fun k ↦ by
    simp only [betaIndicator_def, hd3 k, hd4 k]
  have hz : zetaIndicator (fun t ↦ g (2 * x₀ + Δx - t)) (x₀ + Δx / 2) Δx =
      zetaIndicator g (x₀ + Δx + (-Δx) / 2) (-Δx) := by
    simp only [zetaIndicator_def, hb 0, hb 2]
  simp only [wenoEWeight_def, hz, hb, show (-Δx) ^ 2 = Δx ^ 2 by ring]

/-- Exact reduction of `wenoEFluxMinusHalf` at `x₀` to `wenoEFluxHalf` with step `-Δx` at
`x₀ + Δx`. -/
theorem wenoEFluxMinusHalf_eq_neg_step {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) (gMinus : ℝ → ℝ) (x₀ : ℝ) :
    wenoEFluxMinusHalf lam Δx gMinus x₀ = wenoEFluxHalf lam (-Δx) gMinus (x₀ + Δx) := by
  rw [wenoEFluxMinusHalf_apply, wenoEFluxHalf_apply, wenoEFluxHalf_apply, gHatWeighted_apply,
    gHatWeighted_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [idealWeights_neg_step hlam hΔx hspan, wenoEWeight_reflect_half, gHat5_reflect, gHat5_apply,
    fluxCoeffs5_neg_step m hlam hΔx]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; ring

/-- Exact reduction of `wenoEFluxMinusHalf` at `x₀ - Δx` to `wenoEFluxHalf` with step `-Δx` at
`x₀`. -/
theorem wenoEFluxMinusHalf_pred_eq_neg_step {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) (gMinus : ℝ → ℝ) (x₀ : ℝ) :
    wenoEFluxMinusHalf lam Δx gMinus (x₀ - Δx) = wenoEFluxHalf lam (-Δx) gMinus x₀ := by
  rw [wenoEFluxMinusHalf_eq_neg_step hlam hΔx hspan, sub_add_cancel]

/-- Exact mirror reduction of the conservative third-order difference of `wenoEFluxMinusHalf`
to `wenoEFluxHalf` with negated step `-Δx`. -/
theorem wenoEFluxMinusHalf_diff_div_cubed_eq_neg_step {lam Δx : ℝ} (hlam : lam ≠ 0)
    (hΔx : Δx ≠ 0) (hspan : |lam * Δx| ≤ Real.pi / 6) (gMinus : ℝ → ℝ) (x₀ : ℝ) :
    (wenoEFluxMinusHalf lam Δx gMinus x₀ - wenoEFluxMinusHalf lam Δx gMinus (x₀ - Δx)) /
        Δx ^ 3 =
      (wenoEFluxHalf lam (-Δx) gMinus x₀ - wenoEFluxHalf lam (-Δx) gMinus (x₀ - (-Δx))) /
        (-Δx) ^ 3 := by
  rw [wenoEFluxMinusHalf_eq_neg_step hlam hΔx hspan,
    wenoEFluxMinusHalf_pred_eq_neg_step hlam hΔx hspan, sub_neg_eq_add,
    show (-Δx) ^ 3 = -(Δx ^ 3) by ring]
  ring

end SymmetryAndReflection

/-! ### 3. Fifth-Order Spatial Convergence Theorems and Remark 4.1 Limit -/

section FifthOrderConvergence

private lemma eventually_ne_and_abs_mul_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 ∧ |c * x| ≤ ε := by
  have hc : Continuous (fun x : ℝ ↦ |c * x|) := by fun_prop
  have ht : Tendsto (fun x : ℝ ↦ |c * x|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.mono fun _ h ↦ h).and (ht.eventually (Iic_mem_nhds hε))

private lemma isBigO_div_pow {N k m : ℕ} (hN : N = k + m) {f : ℝ → ℝ}
    (h : f =O[𝓝[≠] 0] fun Δx ↦ Δx ^ N) :
    (fun Δx ↦ f Δx / Δx ^ m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ k := by
  subst hN; obtain ⟨C, hC⟩ := h.bound; refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, self_mem_nhdsWithin] with Δx hΔx hne
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero m hne)), mul_assoc, ← norm_mul,
    ← pow_add]
  exact hΔx

/-- Unconditional $\mathcal{O}(\Delta x^3)$ convergence of WENO-E nonlinear weights evaluated on
`tripleAvg Δx h` at any moving interface `x₀ + c * Δx`. -/
theorem wenoEWeight_tripleAvg_shift_sub_linear_isBigO {lam : ℝ} (hlam : lam ≠ 0)
    {α β x₀ : ℝ} {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hh : ContDiffOn ℝ 5 h (Set.Ioo α β)) (c : ℝ) (m : Fin 3) :
    (fun Δx : ℝ ↦
        wenoEWeight (idealWeights lam Δx) (tripleAvg Δx h) (x₀ + c * Δx) Δx m -
          idealWeights lam Δx m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 := by
  have hzeta : (fun Δx : ℝ ↦
        zetaIndicator (tripleAvg Δx h) (x₀ + c * Δx) Δx / Δx ^ 2) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 3 :=
    isBigO_div_pow (N := 5) (k := 3) (m := 2) rfl
      (zetaIndicator_tripleAvg_shift_isBigO_pow_five hx₀ hh c)
  obtain ⟨C, hC⟩ := hzeta.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, eventually_idealWeights_simplex hlam, self_mem_nhdsWithin] with
    Δx hΔx ⟨hd0, hdsum⟩ hne
  have hdm_le : idealWeights lam Δx m ≤ 1 :=
    (Finset.single_le_sum (fun k _ ↦ hd0 k) (Finset.mem_univ m)).trans_eq hdsum
  have hq : 0 ≤ zetaIndicator (tripleAvg Δx h) (x₀ + c * Δx) Δx / Δx ^ 2 :=
    div_nonneg (zetaIndicator_nonneg _ _ _) (sq_nonneg Δx)
  have h1 : |wenoEWeight (idealWeights lam Δx) (tripleAvg Δx h) (x₀ + c * Δx) Δx m -
        idealWeights lam Δx m| ≤
      |zetaIndicator (tripleAvg Δx h) (x₀ + c * Δx) Δx / Δx ^ 2| := by
    rw [abs_of_nonneg hq]
    exact (abs_wenoEWeight_sub_linear_le hd0 hdsum (tripleAvg Δx h) (x₀ + c * Δx) hne m).trans
      ((mul_le_mul_of_nonneg_right hdm_le hq).trans_eq (one_mul _))
  simpa only [Real.norm_eq_abs] using h1.trans (by simpa only [Real.norm_eq_abs] using hΔx)

private lemma wenoEFluxHalf_sub_gHat7_isBigO {lam : ℝ} (hlam : lam ≠ 0)
    (y : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (hω : ∀ m : Fin 3, (fun Δx : ℝ ↦
        wenoEWeight (idealWeights lam Δx) (F Δx) (y Δx + Δx / 2) Δx m -
          idealWeights lam Δx m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3)
    (hG5 : ∀ m : Fin 3,
      (fun Δx : ℝ ↦ gHat5 m lam Δx (F Δx) (y Δx) - P Δx) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5) :
    (fun Δx : ℝ ↦ wenoEFluxHalf lam Δx (F Δx) (y Δx) - gHat7 lam Δx (F Δx) (y Δx))
      =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 := by
  have hsum : (fun Δx : ℝ ↦ ∑ m : Fin 3,
        (wenoEWeight (idealWeights lam Δx) (F Δx) (y Δx + Δx / 2) Δx m -
            idealWeights lam Δx m) *
          (gHat5 m lam Δx (F Δx) (y Δx) - P Δx)) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 :=
    isBigO_fun_sum fun m _ ↦
      ((hω m).mul (hG5 m)).congr_right fun Δx ↦ by rw [← pow_add]
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_idealWeights_pos_and_sum_eq_one hlam, self_mem_nhdsWithin] with
    Δx ⟨hdpos, hdsum, hg7⟩ hne
  have hωsum : ∑ m : Fin 3,
      (wenoEWeight (idealWeights lam Δx) (F Δx) (y Δx + Δx / 2) Δx m -
        idealWeights lam Δx m) = 0 := by
    rw [Finset.sum_sub_distrib,
      sum_wenoEWeight_eq_one (fun k ↦ (hdpos k).le) hdsum _ _ hne, hdsum, sub_self]
  rw [wenoEFluxHalf_apply, hg7, gHatWeighted_apply, gHatWeighted_apply]
  calc ∑ m : Fin 3,
        (wenoEWeight (idealWeights lam Δx) (F Δx) (y Δx + Δx / 2) Δx m -
            idealWeights lam Δx m) *
          (gHat5 m lam Δx (F Δx) (y Δx) - P Δx)
      = ∑ m : Fin 3,
          (wenoEWeight (idealWeights lam Δx) (F Δx) (y Δx + Δx / 2) Δx m *
              gHat5 m lam Δx (F Δx) (y Δx) -
            idealWeights lam Δx m * gHat5 m lam Δx (F Δx) (y Δx)) -
          (∑ m : Fin 3,
            (wenoEWeight (idealWeights lam Δx) (F Δx) (y Δx + Δx / 2) Δx m -
              idealWeights lam Δx m)) * P Δx := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [hωsum, zero_mul, sub_zero, Finset.sum_sub_distrib]

/-- Eighth-order truncation expansion of `wenoEFluxHalf` at `x₀ + Δx / 2` for `tripleAvg Δx h`.
-/
theorem wenoEFluxHalf_sub_secondCentralDiff_isBigO {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 8 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ wenoEFluxHalf lam Δx (tripleAvg Δx h) x₀ -
      secondCentralDiff Δx h (x₀ + Δx / 2) - aCoeff7 lam h x₀ * Δx ^ 7) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 8 := by
  have hω : ∀ m : Fin 3, (fun Δx : ℝ ↦
      wenoEWeight (idealWeights lam Δx) (tripleAvg Δx h) (x₀ + Δx / 2) Δx m -
        idealWeights lam Δx m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 := fun m ↦ by
    refine (wenoEWeight_tripleAvg_shift_sub_linear_isBigO hlam hx₀
      (hh.of_le (by norm_num)) (1 / 2) m).congr_left fun Δx ↦ ?_
    rw [show x₀ + (1 / 2 : ℝ) * Δx = x₀ + Δx / 2 by ring]
  have hG5 : ∀ m : Fin 3, (fun Δx : ℝ ↦
      gHat5 m lam Δx (tripleAvg Δx h) x₀ -
        secondCentralDiff Δx h (x₀ + Δx / 2)) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := fun m ↦ by
    have h1 := (gHat5_tripleAvg_err_plus m hlam hx₀ (hh.of_le (by norm_num))).trans
      ((isBigO_pow_le_of_nhds_zero (by omega : 5 ≤ 6)).mono nhdsWithin_le_nhds)
    have h2 : (fun Δx : ℝ ↦ bCoeff5 m lam h x₀ * Δx ^ 5) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 :=
      (Asymptotics.isBigO_refl _ _).const_mul_left _
    exact (h1.add h2).congr_left fun _ ↦ by ring
  exact ((wenoEFluxHalf_sub_gHat7_isBigO hlam (fun _ ↦ x₀) (fun Δx ↦ tripleAvg Δx h)
    (fun Δx ↦ secondCentralDiff Δx h (x₀ + Δx / 2)) hω hG5).add
    (gHat7_tripleAvg_err_plus hlam hx₀ hh)).congr_left fun _ ↦ by ring

/-- Eighth-order truncation expansion of `wenoEFluxHalf` at `x₀ - Δx / 2` for `tripleAvg Δx h`.
-/
theorem wenoEFluxHalf_pred_sub_secondCentralDiff_isBigO {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 8 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ wenoEFluxHalf lam Δx (tripleAvg Δx h) (x₀ - Δx) -
      secondCentralDiff Δx h (x₀ - Δx / 2) - aCoeff7 lam h x₀ * Δx ^ 7) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 8 := by
  have hω : ∀ m : Fin 3, (fun Δx : ℝ ↦
      wenoEWeight (idealWeights lam Δx) (tripleAvg Δx h) (x₀ - Δx + Δx / 2) Δx m -
        idealWeights lam Δx m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 := fun m ↦ by
    refine (wenoEWeight_tripleAvg_shift_sub_linear_isBigO hlam hx₀
      (hh.of_le (by norm_num)) (-1 / 2) m).congr_left fun Δx ↦ ?_
    rw [show x₀ + (-1 / 2 : ℝ) * Δx = x₀ - Δx + Δx / 2 by ring]
  have hG5 : ∀ m : Fin 3, (fun Δx : ℝ ↦
      gHat5 m lam Δx (tripleAvg Δx h) (x₀ - Δx) -
        secondCentralDiff Δx h (x₀ - Δx / 2)) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := fun m ↦ by
    have h1 := (gHat5_tripleAvg_err_minus m hlam hx₀ (hh.of_le (by norm_num))).trans
      ((isBigO_pow_le_of_nhds_zero (by omega : 5 ≤ 6)).mono nhdsWithin_le_nhds)
    have h2 : (fun Δx : ℝ ↦ bCoeff5 m lam h x₀ * Δx ^ 5) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 :=
      (Asymptotics.isBigO_refl _ _).const_mul_left _
    exact (h1.add h2).congr_left fun _ ↦ by ring
  exact ((wenoEFluxHalf_sub_gHat7_isBigO hlam (fun Δx ↦ x₀ - Δx) (fun Δx ↦ tripleAvg Δx h)
    (fun Δx ↦ secondCentralDiff Δx h (x₀ - Δx / 2)) hω hG5).add
    (gHat7_tripleAvg_err_minus hlam hx₀ hh)).congr_left fun _ ↦ by ring

/-- **Fifth-order spatial convergence** of the positive WENO-E flux difference on `tripleAvg Δx h`
for `h ∈ C^8(α, β)`. -/
theorem wenoEFluxHalf_diff_div_cubed_isBigO {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 8 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ (wenoEFluxHalf lam Δx (tripleAvg Δx h) x₀ -
        wenoEFluxHalf lam Δx (tripleAvg Δx h) (x₀ - Δx)) / Δx ^ 3 -
      iteratedDeriv 3 (tripleAvg Δx h) x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
  have hdiff : (fun Δx : ℝ ↦ (wenoEFluxHalf lam Δx (tripleAvg Δx h) x₀ -
      wenoEFluxHalf lam Δx (tripleAvg Δx h) (x₀ - Δx)) - (secondCentralDiff Δx h (x₀ + Δx / 2) -
      secondCentralDiff Δx h (x₀ - Δx / 2))) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 :=
    ((wenoEFluxHalf_sub_secondCentralDiff_isBigO hlam hx₀ hh).sub
      (wenoEFluxHalf_pred_sub_secondCentralDiff_isBigO hlam hx₀ hh)).congr_left fun _ ↦ by ring
  refine (isBigO_div_pow (N := 8) (k := 5) (m := 3) rfl hdiff).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_iteratedDeriv_three_tripleAvg_eq_secondCentralDiff hx₀
    hh.continuousOn] with Δx hΔx
  rw [hΔx]; ring

private lemma tendsto_neg_nhdsWithin_zero :
    Tendsto (fun Δx : ℝ ↦ -Δx) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ h ↦ neg_ne_zero.mpr h)

private lemma neg_pow_isBigO_pow (k : ℕ) :
    (fun Δx : ℝ ↦ (-Δx) ^ k) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ k :=
  Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun Δx ↦ by
    simp only [Real.norm_eq_abs, abs_pow, abs_neg, one_mul, le_rfl])

/-- **Full split fifth-order spatial convergence** of `wenoEDispersionOp` on `tripleAvg Δx hPlus`
and `tripleAvg Δx hMinus` for `hPlus, hMinus ∈ C^8(α, β)`. -/
theorem wenoEDispersionOp_tripleAvg_isBigO {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {hPlus hMinus : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hPlusCont : ContDiffOn ℝ 8 hPlus (Set.Ioo α β))
    (hMinusCont : ContDiffOn ℝ 8 hMinus (Set.Ioo α β)) :
    (fun Δx : ℝ ↦
        wenoEDispersionOp lam Δx (tripleAvg Δx hPlus) (tripleAvg Δx hMinus) x₀ -
          (iteratedDeriv 3 (tripleAvg Δx hPlus) x₀ +
            iteratedDeriv 3 (tripleAvg Δx hMinus) x₀)) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
  have hPlusO := wenoEFluxHalf_diff_div_cubed_isBigO hlam hx₀ hPlusCont
  have hMinusComp : (fun Δx : ℝ ↦
      (wenoEFluxHalf lam (-Δx) (tripleAvg (-Δx) hMinus) x₀ -
        wenoEFluxHalf lam (-Δx) (tripleAvg (-Δx) hMinus) (x₀ - (-Δx))) / (-Δx) ^ 3 -
      iteratedDeriv 3 (tripleAvg (-Δx) hMinus) x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 :=
    ((wenoEFluxHalf_diff_div_cubed_isBigO hlam hx₀ hMinusCont).comp_tendsto
      tendsto_neg_nhdsWithin_zero).trans (neg_pow_isBigO_pow 5)
  have hMinusO : (fun Δx : ℝ ↦
      (wenoEFluxMinusHalf lam Δx (tripleAvg Δx hMinus) x₀ -
        wenoEFluxMinusHalf lam Δx (tripleAvg Δx hMinus) (x₀ - Δx)) / Δx ^ 3 -
      iteratedDeriv 3 (tripleAvg Δx hMinus) x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
    refine hMinusComp.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ne_and_abs_mul_le lam
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))] with Δx ⟨hΔx, hspan⟩
    have hta : tripleAvg (-Δx) hMinus = tripleAvg Δx hMinus := funext (tripleAvg_neg_step Δx hMinus)
    rw [wenoEFluxMinusHalf_diff_div_cubed_eq_neg_step hlam hΔx hspan, hta]
  exact (hPlusO.add hMinusO).congr_left fun Δx ↦ by
    simp only [wenoEDispersionOp_apply, wenoEFluxSplitHalf_apply]
    ring

/-- **Direct physical-flux fifth-order convergence** of `wenoEFluxHalf` for `g ∈ C^8(α, β)`. -/
theorem wenoEFluxHalf_direct_diff_div_cubed_isBigO {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {g : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hg : ContDiffOn ℝ 8 g (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ (wenoEFluxHalf lam Δx g x₀ - wenoEFluxHalf lam Δx g (x₀ - Δx)) / Δx ^ 3 -
      iteratedDeriv 3 g x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
  let Pplus : ℝ → ℝ := fun Δx ↦ iteratedDeriv 2 g x₀ * Δx ^ 2 +
    (1 / 2 : ℝ) * iteratedDeriv 3 g x₀ * Δx ^ 3 + (1 / 12 : ℝ) * iteratedDeriv 4 g x₀ * Δx ^ 4
  let Pminus : ℝ → ℝ := fun Δx ↦ iteratedDeriv 2 g x₀ * Δx ^ 2 -
    (1 / 2 : ℝ) * iteratedDeriv 3 g x₀ * Δx ^ 3 + (1 / 12 : ℝ) * iteratedDeriv 4 g x₀ * Δx ^ 4
  have hω0 : ∀ m : Fin 3, (fun Δx : ℝ ↦
      wenoEWeight (idealWeights lam Δx) g (x₀ + Δx / 2) Δx m - idealWeights lam Δx m) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 3 := fun m ↦ by
    refine (wenoEWeight_shift_sub_linear_isBigO hx₀ (hg.of_le (by norm_num))
      (eventually_idealWeights_simplex hlam) (1 / 2) m).congr_left fun Δx ↦ ?_
    rw [show x₀ + (1 / 2 : ℝ) * Δx = x₀ + Δx / 2 by ring]
  have hω1 : ∀ m : Fin 3, (fun Δx : ℝ ↦
      wenoEWeight (idealWeights lam Δx) g (x₀ - Δx + Δx / 2) Δx m - idealWeights lam Δx m)
      =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 := fun m ↦ by
    refine (wenoEWeight_shift_sub_linear_isBigO hx₀ (hg.of_le (by norm_num))
      (eventually_idealWeights_simplex hlam) (-1 / 2) m).congr_left fun Δx ↦ ?_
    rw [show x₀ + (-1 / 2 : ℝ) * Δx = x₀ - Δx + Δx / 2 by ring]
  have hG5p : ∀ m : Fin 3, (fun Δx : ℝ ↦ gHat5 m lam Δx g x₀ - Pplus Δx) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := fun m ↦
    (((gHat5_direct_err_plus m hlam hx₀ (hg.of_le (by norm_num))).trans
      ((isBigO_pow_le_of_nhds_zero (by omega : 5 ≤ 6)).mono nhdsWithin_le_nhds)).add
      ((Asymptotics.isBigO_refl (fun Δx : ℝ ↦ Δx ^ 5) (𝓝[≠] 0)).const_mul_left
        (bCoeff5 m lam g x₀))).congr_left fun _ ↦ by dsimp [Pplus]; ring
  have hG5m : ∀ m : Fin 3, (fun Δx : ℝ ↦ gHat5 m lam Δx g (x₀ - Δx) - Pminus Δx) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := fun m ↦
    (((gHat5_direct_err_minus m hlam hx₀ (hg.of_le (by norm_num))).trans
      ((isBigO_pow_le_of_nhds_zero (by omega : 5 ≤ 6)).mono nhdsWithin_le_nhds)).add
      ((Asymptotics.isBigO_refl (fun Δx : ℝ ↦ Δx ^ 5) (𝓝[≠] 0)).const_mul_left
        (bCoeff5 m lam g x₀))).congr_left fun _ ↦ by dsimp [Pminus]; ring
  have hsub : (fun Δx : ℝ ↦
      (wenoEFluxHalf lam Δx g x₀ - wenoEFluxHalf lam Δx g (x₀ - Δx)) -
        (gHat7 lam Δx g x₀ - gHat7 lam Δx g (x₀ - Δx))) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 :=
    ((wenoEFluxHalf_sub_gHat7_isBigO hlam (fun _ ↦ x₀) (fun _ ↦ g) Pplus hω0 hG5p).sub
      (wenoEFluxHalf_sub_gHat7_isBigO hlam (fun Δx ↦ x₀ - Δx) (fun _ ↦ g) Pminus hω1
        hG5m)).congr_left fun _ ↦ by ring
  have hpert := isBigO_div_pow (N := 8) (k := 5) (m := 3) rfl hsub
  exact (hpert.add (gHat7_direct_diff_div_cubed_isBigO hlam hx₀ hg)).congr_left fun _ ↦ by
    rw [sub_div]; ring

/-- **Full split direct physical-flux fifth-order convergence** of `wenoEDispersionOp` for
`gPlus, gMinus ∈ C^8(α, β)`. -/
theorem wenoEDispersionOp_direct_isBigO {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {gPlus gMinus : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hgPlus : ContDiffOn ℝ 8 gPlus (Set.Ioo α β))
    (hgMinus : ContDiffOn ℝ 8 gMinus (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ wenoEDispersionOp lam Δx gPlus gMinus x₀ -
      (iteratedDeriv 3 gPlus x₀ + iteratedDeriv 3 gMinus x₀)) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
  have hPlusO := wenoEFluxHalf_direct_diff_div_cubed_isBigO hlam hx₀ hgPlus
  have hMinusComp : (fun Δx : ℝ ↦
      (wenoEFluxHalf lam (-Δx) gMinus x₀ - wenoEFluxHalf lam (-Δx) gMinus (x₀ - (-Δx))) /
        (-Δx) ^ 3 - iteratedDeriv 3 gMinus x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 :=
    ((wenoEFluxHalf_direct_diff_div_cubed_isBigO hlam hx₀ hgMinus).comp_tendsto
      tendsto_neg_nhdsWithin_zero).trans (neg_pow_isBigO_pow 5)
  have hMinusO : (fun Δx : ℝ ↦
      (wenoEFluxMinusHalf lam Δx gMinus x₀ - wenoEFluxMinusHalf lam Δx gMinus (x₀ - Δx)) /
        Δx ^ 3 - iteratedDeriv 3 gMinus x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
    refine hMinusComp.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ne_and_abs_mul_le lam
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))] with Δx ⟨hΔx, hspan⟩
    rw [wenoEFluxMinusHalf_diff_div_cubed_eq_neg_step hlam hΔx hspan]
  exact (hPlusO.add hMinusO).congr_left fun Δx ↦ by
    simp only [wenoEDispersionOp_apply, wenoEFluxSplitHalf_apply]; ring

/-- Fifth-order convergence of `wenoEDispersionOp` under any `IsDispersionFluxSplitting`
`g = gPlus + gMinus` with `gPlus, gMinus ∈ C^8(α, β)`. -/
theorem wenoEDispersionOp_splitting_direct_isBigO {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {g gPlus gMinus : ℝ → ℝ} (hsplit : IsDispersionFluxSplitting g gPlus gMinus)
    (hx₀ : x₀ ∈ Set.Ioo α β) (hgPlus : ContDiffOn ℝ 8 gPlus (Set.Ioo α β))
    (hgMinus : ContDiffOn ℝ 8 gMinus (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ wenoEDispersionOp lam Δx gPlus gMinus x₀ - iteratedDeriv 3 g x₀) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := by
  have hg_eq : g = fun u ↦ gPlus u + gMinus u := funext (isDispersionFluxSplitting_iff.mp hsplit).1
  have hc3p : ContDiffAt ℝ 3 gPlus x₀ :=
    (hgPlus.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hx₀)
  have hc3m : ContDiffAt ℝ 3 gMinus x₀ :=
    (hgMinus.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hx₀)
  have hd3 : iteratedDeriv 3 g x₀ = iteratedDeriv 3 gPlus x₀ + iteratedDeriv 3 gMinus x₀ := by
    rw [hg_eq]; exact iteratedDeriv_add hc3p hc3m
  simpa only [hd3] using wenoEDispersionOp_direct_isBigO hlam hx₀ hgPlus hgMinus

/-- Combined fifth-order spatial convergence of the full MOL WENO-E + WENO-Z semidiscrete
right-hand side `wenoESemidiscreteRhs` evaluated on nodal samples `u (gridNode x₀ Δx k)` at cell
`0` (`gridNode x₀ Δx 0 = x₀`) for `f ∈ C^6`, `gPlus, gMinus ∈ C^8`, and `u ∈ C^8(a, b)`. -/
theorem wenoESemidiscreteRhs_isBigO {lam : ℝ} (hlam : lam ≠ 0) (α : ℝ)
    {a b x₀ : ℝ} {f g gPlus gMinus u : ℝ → ℝ}
    (hsplit : IsDispersionFluxSplitting g gPlus gMinus) (hx₀ : x₀ ∈ Set.Ioo a b)
    (hf : ContDiff ℝ 6 f) (hgPlus : ContDiff ℝ 8 gPlus) (hgMinus : ContDiff ℝ 8 gMinus)
    (hu : ContDiffOn ℝ 8 u (Set.Ioo a b)) :
    (fun Δx : ℝ ↦
        wenoESemidiscreteRhs lam Δx α f gPlus gMinus (fun k ↦ u (gridNode x₀ Δx k)) 0 -
          (-(deriv (fun x ↦ f (u x)) x₀ + iteratedDeriv 3 (fun x ↦ g (u x)) x₀))) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := by
  have hconv := weno5ConvOp_comp_isBigO α hx₀ hf (hu.of_le (by norm_num))
  have hgP : ContDiffOn ℝ 8 (fun x ↦ gPlus (u x)) (Set.Ioo a b) := hgPlus.comp_contDiffOn hu
  have hgM : ContDiffOn ℝ 8 (fun x ↦ gMinus (u x)) (Set.Ioo a b) := hgMinus.comp_contDiffOn hu
  have hdisp := wenoEDispersionOp_direct_isBigO hlam hx₀ hgP hgM
  have hg_eq : (fun x ↦ g (u x)) = (fun x ↦ gPlus (u x)) + (fun x ↦ gMinus (u x)) :=
    funext fun x ↦ (isDispersionFluxSplitting_iff.mp hsplit).1 (u x)
  have hd3 : iteratedDeriv 3 (fun x ↦ g (u x)) x₀ =
      iteratedDeriv 3 (fun x ↦ gPlus (u x)) x₀ + iteratedDeriv 3 (fun x ↦ gMinus (u x)) x₀ := by
    rw [hg_eq]
    exact iteratedDeriv_add ((hgP.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hx₀))
      ((hgM.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hx₀))
  refine (hconv.neg_left.sub hdisp).congr_left fun Δx ↦ ?_
  have h0 : gridNode x₀ Δx 0 = x₀ := by simp [gridNode_def]
  rw [wenoESemidiscreteRhs_gridNode, h0, hd3]
  ring

/-- Frequency limit ($\lambda \to 0$) for fixed `Δx ≠ 0`: `wenoEFluxHalf lam Δx g x₀` converges to
the polynomial substencil flux `gHat5Poly` weighted by `wenoEWeight wenoZIdealWeights` using the
$L^1$ undivided-difference indicators at `x₀ + Δx / 2` (distinct from Remark 4.1's `L²`
Jiang–Shu weights `wenoZDispWeights` in `wenoZDispersionFluxHalf`). -/
theorem wenoEFluxHalf_tendsto_poly {Δx : ℝ} (hΔx : Δx ≠ 0) (g : ℝ → ℝ) (x₀ : ℝ) :
    Tendsto (fun lam ↦ wenoEFluxHalf lam Δx g x₀) (𝓝[≠] 0)
      (𝓝 (∑ m : Fin 3,
        wenoEWeight wenoZIdealWeights g (x₀ + Δx / 2) Δx m * gHat5Poly m Δx g x₀)) := by
  let c : Fin 3 → ℝ := fun l ↦
    1 + zetaIndicator g (x₀ + Δx / 2) Δx / (Δx ^ 2 + betaIndicator l g (x₀ + Δx / 2) Δx)
  have hc_pos : ∀ l : Fin 3, 0 < c l := fun l ↦ by
    have hq : 0 ≤
        zetaIndicator g (x₀ + Δx / 2) Δx / (Δx ^ 2 + betaIndicator l g (x₀ + Δx / 2) Δx) :=
      div_nonneg (zetaIndicator_nonneg _ _ _)
        (add_nonneg (sq_nonneg Δx) (betaIndicator_nonneg _ _ _ _))
    dsimp [c]; linarith
  have hden_ne : ∑ l : Fin 3, wenoZIdealWeights l * c l ≠ 0 :=
    (Finset.sum_pos (fun l _ ↦ mul_pos (wenoZIdealWeights_pos l) (hc_pos l))
      Finset.univ_nonempty).ne'
  have hw_tend : ∀ m : Fin 3,
      Tendsto (fun lam ↦ wenoEWeight (idealWeights lam Δx) g (x₀ + Δx / 2) Δx m) (𝓝[≠] 0)
        (𝓝 (wenoEWeight wenoZIdealWeights g (x₀ + Δx / 2) Δx m)) := fun m ↦ by
    simp only [wenoEWeight_def, NumericalAnalysis.FiniteVolume.wenoZWeight_def,
      NumericalAnalysis.FiniteVolume.wenoZRawWeight_def]
    refine Tendsto.div
      ((idealWeights_tendsto_wenoZIdealWeights_lam hΔx m).mul tendsto_const_nhds)
      (tendsto_finsetSum Finset.univ fun l _ ↦
        (idealWeights_tendsto_wenoZIdealWeights_lam hΔx l).mul tendsto_const_nhds)
      hden_ne
  simp only [wenoEFluxHalf_apply, gHatWeighted_apply]
  exact tendsto_finsetSum Finset.univ fun m _ ↦
    (hw_tend m).mul (gHat5_tendsto_gHat5Poly m hΔx g x₀)

end FifthOrderConvergence

/-! ### 4. Erratum 3 Disproofs and Repaired Section 3.3 Theory -/

section Erratum3

private lemma not_mul_pow_isBigO_pow_succ (k : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun Δx : ℝ ↦ c * Δx ^ k) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ (k + 1)) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  have hle : ∀ᶠ Δx : ℝ in 𝓝[≠] 0, |c| ≤ C * |Δx| := by
    filter_upwards [self_mem_nhdsWithin, hC] with Δx hne hΔx
    have hpow : 0 < |Δx| ^ k := pow_pos (abs_pos.mpr hne) k
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_succ'] at hΔx
    nlinarith
  have h0 : Tendsto (fun Δx : ℝ ↦ C * |Δx|) (𝓝[≠] 0) (𝓝 0) := by
    have hc0 : Continuous (fun Δx : ℝ ↦ C * |Δx|) := by fun_prop
    simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (abs_pos.mpr hc).not_ge (ge_of_tendsto h0 hle)

/-- **Erratum 3, part 1 (`\label{Gnw}`, line 475)**: the printed right-hand side writes `i+1/2`
for both `i ± 1/2`, whereas the fluxes at `0` and `-Δx` differ in both the polynomial WENO-Z limit
(`3 ≠ -3`) and the exponential WENO-E scheme on `tripleAvg Δx (exp (lam * ·))`. -/
theorem wenoEFlux_gnw_erratum3 :
    (∑ m : Fin 3, wenoZIdealWeights m * gHat5Poly m 1 (· ^ 3) 0 = 3 ∧
      ∑ m : Fin 3, wenoZIdealWeights m * gHat5Poly m 1 (· ^ 3) (-1) = -3 ∧
      ∑ m : Fin 3, wenoZIdealWeights m * gHat5Poly m 1 (· ^ 3) 0 ≠
        ∑ m : Fin 3, wenoZIdealWeights m * gHat5Poly m 1 (· ^ 3) (-1)) ∧
    (∀ {lam : ℝ}, lam ≠ 0 → ∀ᶠ Δx in 𝓝[≠] 0,
      let g := tripleAvg Δx (fun t ↦ Real.exp (lam * t))
      gHatWeighted (idealWeights lam Δx) lam Δx g 0 ≠
        gHatWeighted (idealWeights lam Δx) lam Δx g (-Δx)) := by
  have h0 : ∑ m : Fin 3, wenoZIdealWeights m * gHat5Poly m 1 (· ^ 3) 0 = 3 := by
    rw [← gHat7Poly_eq_sum_wenoZIdealWeights_mul_gHat5Poly, gHat7Poly_apply, Fin.sum_univ_seven]
    norm_num [fluxCoeffs7Limit_apply]
  have hm1 : ∑ m : Fin 3, wenoZIdealWeights m * gHat5Poly m 1 (· ^ 3) (-1) = -3 := by
    rw [← gHat7Poly_eq_sum_wenoZIdealWeights_mul_gHat5Poly, gHat7Poly_apply, Fin.sum_univ_seven]
    norm_num [fluxCoeffs7Limit_apply]
  refine ⟨⟨h0, hm1, by rw [h0, hm1]; norm_num⟩, fun {lam} hlam ↦ ?_⟩
  filter_upwards [eventually_idealWeights_pos_and_sum_eq_one hlam,
    eventually_ne_and_abs_mul_le lam (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))] with
    Δx ⟨_, _, hg7⟩ ⟨hΔx, hspan⟩
  dsimp only
  rw [← hg7, ← hg7]
  have hexp3 : expBasis7 lam 3 = fun t ↦ Real.exp (lam * t) := funext (expBasis7_three lam)
  have he0 := exact_fluxCoeffs7_gamma7 hlam hΔx hspan (expBasis7_mem_gamma7 lam 3) 0
  have hem := exact_fluxCoeffs7_gamma7 hlam hΔx hspan (expBasis7_mem_gamma7 lam 3) (-Δx)
  rw [hexp3] at he0 hem
  have he0' : gHat7 lam Δx (tripleAvg Δx (fun t ↦ Real.exp (lam * t))) 0 =
      secondCentralDiff Δx (fun t ↦ Real.exp (lam * t)) (Δx / 2) := by
    simpa only [gHat7_apply, zero_add] using he0
  have hem' : gHat7 lam Δx (tripleAvg Δx (fun t ↦ Real.exp (lam * t))) (-Δx) =
      secondCentralDiff Δx (fun t ↦ Real.exp (lam * t)) (-Δx + Δx / 2) := by
    simpa only [gHat7_apply] using hem
  rw [he0', hem', secondCentralDiff_apply, secondCentralDiff_apply]
  let u := Real.exp (lam * (Δx / 2))
  have h1 : Real.exp (lam * (Δx / 2 + Δx)) = u ^ 3 := by
    rw [show lam * (Δx / 2 + Δx) = lam * (Δx / 2) + lam * (Δx / 2) + lam * (Δx / 2) by ring,
      Real.exp_add, Real.exp_add]; ring
  have h2 : Real.exp (lam * (Δx / 2 - Δx)) = u⁻¹ := by
    rw [show lam * (Δx / 2 - Δx) = -(lam * (Δx / 2)) by ring, Real.exp_neg]
  have h3 : Real.exp (lam * (-Δx + Δx / 2 + Δx)) = u := by
    rw [show lam * (-Δx + Δx / 2 + Δx) = lam * (Δx / 2) by ring]
  have h4 : Real.exp (lam * (-Δx + Δx / 2)) = u⁻¹ := by
    rw [show lam * (-Δx + Δx / 2) = -(lam * (Δx / 2)) by ring, Real.exp_neg]
  have h5 : Real.exp (lam * (-Δx + Δx / 2 - Δx)) = u⁻¹ ^ 3 := by
    rw [show lam * (-Δx + Δx / 2 - Δx) = -(lam * (Δx / 2)) + -(lam * (Δx / 2)) +
      -(lam * (Δx / 2)) by ring, Real.exp_add, Real.exp_add, Real.exp_neg]; ring
  rw [h1, h2, h3, h4, h5]
  intro heq
  have hu : u * u⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
  have hcube : (u - u⁻¹) ^ 3 = 0 := by
    calc (u - u⁻¹) ^ 3
        = (u ^ 3 - 2 * u + u⁻¹) - (u - 2 * u⁻¹ + u⁻¹ ^ 3) +
            3 * (u - u⁻¹) * (1 - u * u⁻¹) := by ring
      _ = 0 := by rw [heq, hu]; ring
  have hsub0 : u = u⁻¹ := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hcube)
  have hinj : lam * (Δx / 2) = -(lam * (Δx / 2)) :=
    Real.exp_injective (by simpa [u, ← Real.exp_neg] using hsub0)
  exact mul_ne_zero hlam (div_ne_zero hΔx two_ne_zero) (by linarith)

/-- **Erratum 3, part 2 (`line 501`)**: for `h(x) = x^6 / 720`, `ω⁺ = ![0, 0, 1]`, and
`ω⁻ = ![1, 0, 0]`, the factored sums and `bCoeff5` vanish identically, yet the remainder retains
a `(3 / 8) * Δx ^ 3` error and fails to be `O(Δx ^ 4)`. -/
theorem wenoEWeighted_remainder_erratum3 {lam : ℝ} (hlam : lam ≠ 0) :
    let h : ℝ → ℝ := fun x ↦ x ^ 6 / 720
    let ωPlus : Fin 3 → ℝ := ![0, 0, 1]
    let ωMinus : Fin 3 → ℝ := ![1, 0, 0]
    (∑ m : Fin 3, ωPlus m = 1 ∧ ∑ m : Fin 3, ωMinus m = 1) ∧
    (∀ m : Fin 3, bCoeff5 m lam h 0 = 0) ∧
    ((fun Δx : ℝ ↦
        ((gHatWeighted ωPlus lam Δx (tripleAvg Δx h) 0 -
            gHatWeighted ωMinus lam Δx (tripleAvg Δx h) (-Δx)) / Δx ^ 3 -
          iteratedDeriv 3 (tripleAvg Δx h) 0) - (3 / 8 : ℝ) * Δx ^ 3) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5) ∧
    ¬ ((fun Δx : ℝ ↦
        (gHatWeighted ωPlus lam Δx (tripleAvg Δx h) 0 -
          gHatWeighted ωMinus lam Δx (tripleAvg Δx h) (-Δx)) / Δx ^ 3 -
        iteratedDeriv 3 (tripleAvg Δx h) 0) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 4) := by
  dsimp only
  let h : ℝ → ℝ := fun x ↦ x ^ 6 / 720
  let ωPlus : Fin 3 → ℝ := ![0, 0, 1]
  let ωMinus : Fin 3 → ℝ := ![1, 0, 0]
  have hsum : ∑ m : Fin 3, ωPlus m = 1 ∧ ∑ m : Fin 3, ωMinus m = 1 := by
    constructor <;> (rw [Fin.sum_univ_three]; norm_num [ωPlus, ωMinus])
  have hderiv : ∀ k : ℕ, iteratedDeriv k h 0 = if k = 6 then 1 else 0 := fun k ↦ by
    dsimp [h]
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
    split_ifs <;> norm_num [Nat.factorial]
  have hb0 : ∀ m : Fin 3, bCoeff5 m lam h 0 = 0 := fun m ↦ by
    fin_cases m <;> simp [bCoeff5_apply, hderiv 3, hderiv 5]
  have hlim : (∑ j : Fin 5, fluxCoeffs5Limit 2 j * tripleAvgMoment 6 (j : ℝ)) -
      (∑ j : Fin 5, fluxCoeffs5Limit 0 j * tripleAvgMoment 6 ((j : ℝ) - 3)) = (3 / 8 : ℝ) := by
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [fluxCoeffs5Limit_apply, tripleAvgMoment_apply, Nat.factorial]
  have hc_diff : ∀ (m : Fin 3) (j : Fin 5),
      (fun Δx : ℝ ↦ fluxCoeffs5 m lam Δx j - fluxCoeffs5Limit m j) =O[𝓝[≠] 0]
        fun Δx ↦ Δx ^ 2 := fun m j ↦ by
    have hstep := (fluxCoeffs5_taylor6_step m hlam j).trans
      ((isBigO_pow_le_of_nhds_zero (by omega : 2 ≤ 6)).mono nhdsWithin_le_nhds)
    have hpow2 : (fun Δx : ℝ ↦ (lam * Δx) ^ 2) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 2 :=
      ((Asymptotics.isBigO_refl (fun Δx : ℝ ↦ Δx ^ 2) _).const_mul_left (lam ^ 2)).congr_left
        fun _ ↦ by ring
    have hpow4 : (fun Δx : ℝ ↦ (lam * Δx) ^ 4) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 2 :=
      (((isBigO_pow_le_of_nhds_zero (by omega : 2 ≤ 4)).mono
        nhdsWithin_le_nhds).const_mul_left (lam ^ 4)).congr_left fun _ ↦ by ring
    let f : ℝ → ℝ := fun z ↦ fluxCoeffs5Approx m z j - fluxCoeffs5Limit m j
    have hf : ∀ z : ℝ, f z = ((16 * f 1 - f 2) / 12) * z ^ 2 + ((f 2 - 4 * f 1) / 12) * z ^ 4 :=
      fun z ↦ by
        fin_cases m <;> fin_cases j <;>
          · dsimp [f]; simp only [fluxCoeffs5Approx_apply, fluxCoeffs5Limit_apply]; ring
    have hpoly : (fun Δx : ℝ ↦ fluxCoeffs5Approx m (lam * Δx) j - fluxCoeffs5Limit m j)
        =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 2 :=
      ((hpow2.const_mul_left ((16 * f 1 - f 2) / 12)).add
        (hpow4.const_mul_left ((f 2 - 4 * f 1) / 12))).congr_left fun Δx ↦ (hf (lam * Δx)).symm
    exact (hstep.add hpoly).congr_left fun _ ↦ by ring
  have hnum : (fun Δx : ℝ ↦
      (gHatWeighted ωPlus lam Δx (tripleAvg Δx h) 0 -
        gHatWeighted ωMinus lam Δx (tripleAvg Δx h) (-Δx)) - (3 / 8 : ℝ) * Δx ^ 6) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 8 := by
    have hO : (fun Δx : ℝ ↦
        (∑ j : Fin 5, (fluxCoeffs5 2 lam Δx j - fluxCoeffs5Limit 2 j) *
          (tripleAvgMoment 6 (j : ℝ) * Δx ^ 6)) -
        (∑ j : Fin 5, (fluxCoeffs5 0 lam Δx j - fluxCoeffs5Limit 0 j) *
          (tripleAvgMoment 6 ((j : ℝ) - 3) * Δx ^ 6))) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 :=
      (isBigO_fun_sum fun j _ ↦ ((hc_diff 2 j).mul
        ((Asymptotics.isBigO_refl (fun Δx : ℝ ↦ Δx ^ 6) _).const_mul_left _)).congr_right
          fun Δx ↦ by ring).sub
      (isBigO_fun_sum fun j _ ↦ ((hc_diff 0 j).mul
        ((Asymptotics.isBigO_refl (fun Δx : ℝ ↦ Δx ^ 6) _).const_mul_left _)).congr_right
          fun Δx ↦ by ring)
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with Δx hΔx
    have hm6 : ∀ s : ℝ, tripleAvg Δx h (s * Δx) = tripleAvgMoment 6 s * Δx ^ 6 := fun s ↦ by
      simpa [h, Nat.factorial] using tripleAvg_pow_div_factorial hΔx 6 s
    have hp : gHatWeighted ωPlus lam Δx (tripleAvg Δx h) 0 =
        ∑ j : Fin 5, fluxCoeffs5 2 lam Δx j * (tripleAvgMoment 6 (j : ℝ) * Δx ^ 6) := by
      simp only [gHatWeighted_apply, Fin.sum_univ_three, ωPlus, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, gHat5_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hm6 (j : ℝ)]; congr 2; simp only [Fin.val_two]; ring
    have hm : gHatWeighted ωMinus lam Δx (tripleAvg Δx h) (-Δx) =
        ∑ j : Fin 5, fluxCoeffs5 0 lam Δx j * (tripleAvgMoment 6 ((j : ℝ) - 3) * Δx ^ 6) := by
      simp only [gHatWeighted_apply, Fin.sum_univ_three, ωMinus, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero, gHat5_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hm6 ((j : ℝ) - 3)]; congr 2; simp only [Fin.val_zero]; ring
    rw [hp, hm, ← hlim, sub_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc]
    ring
  have hmain : (fun Δx : ℝ ↦
      ((gHatWeighted ωPlus lam Δx (tripleAvg Δx h) 0 -
          gHatWeighted ωMinus lam Δx (tripleAvg Δx h) (-Δx)) / Δx ^ 3 -
        iteratedDeriv 3 (tripleAvg Δx h) 0) - (3 / 8 : ℝ) * Δx ^ 3) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := by
    refine (isBigO_div_pow (N := 8) (k := 5) (m := 3) rfl hnum).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with Δx hΔx
    have hid0 : iteratedDeriv 3 (tripleAvg Δx h) 0 = 0 := by
      rw [iteratedDeriv_three_tripleAvg (by dsimp [h]; fun_prop) hΔx 0]
      dsimp [h]; ring
    rw [hid0, sub_zero, sub_div, mul_div_assoc, show Δx ^ 6 / Δx ^ 3 = Δx ^ 3 by
      field_simp [hΔx]]
  refine ⟨hsum, hb0, hmain, fun hO4 ↦ not_mul_pow_isBigO_pow_succ 3 (by norm_num : (3 / 8 : ℝ) ≠ 0)
    ?_⟩
  have h54 : (fun Δx : ℝ ↦ (3 / 8 : ℝ) * Δx ^ 3) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 4 :=
    (hO4.sub (hmain.trans ((isBigO_pow_le_of_nhds_zero (by omega : 4 ≤ 5)).mono
      nhdsWithin_le_nhds))).congr_left fun _ ↦ by ring
  exact h54

/-- **Erratum 3, part 3 (`lines 505–511`)**: `ω_m - d_m = O(Δx^2)` is NOT necessary for
fifth-order accuracy; `ω(lam, Δx) = idealWeights lam Δx + Δx * ![1, 0, -1]` violates the
`O(Δx^2)` rate on `m ∈ {0, 2}` yet achieves unconditional `O(Δx^5)` accuracy for all `h ∈ C^8`.
-/
theorem fifthOrder_without_sq_weight_rate_erratum3 {lam : ℝ} (hlam : lam ≠ 0) :
    let c : Fin 3 → ℝ := ![1, 0, -1]
    let ω : ℝ → Fin 3 → ℝ := fun Δx m ↦ idealWeights lam Δx m + Δx * c m
    (∀ᶠ Δx in 𝓝[≠] 0, (∀ m, 0 < ω Δx m) ∧ ∑ m : Fin 3, ω Δx m = 1) ∧
    (∀ m ∈ ({0, 2} : Finset (Fin 3)),
      ¬ ((fun Δx ↦ ω Δx m - idealWeights lam Δx m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 2)) ∧
    (∀ {α β x₀ : ℝ} {h : ℝ → ℝ}, x₀ ∈ Set.Ioo α β → ContDiffOn ℝ 8 h (Set.Ioo α β) →
      (fun Δx : ℝ ↦
        (gHatWeighted (ω Δx) lam Δx (tripleAvg Δx h) x₀ -
          gHatWeighted (ω Δx) lam Δx (tripleAvg Δx h) (x₀ - Δx)) / Δx ^ 3 -
        iteratedDeriv 3 (tripleAvg Δx h) x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5) := by
  dsimp only
  let c : Fin 3 → ℝ := ![1, 0, -1]
  let ω : ℝ → Fin 3 → ℝ := fun Δx m ↦ idealWeights lam Δx m + Δx * c m
  have hpos_ev : ∀ᶠ Δx in 𝓝[≠] 0, (∀ m, 0 < ω Δx m) ∧ ∑ m : Fin 3, ω Δx m = 1 := by
    have hm : ∀ m : Fin 3, ∀ᶠ Δx in 𝓝[≠] 0, 0 < ω Δx m := fun m ↦ by
      have hid := idealWeights_tendsto_wenoZIdealWeights_step hlam m
      have hc : Tendsto (fun Δx : ℝ ↦ Δx * c m) (𝓝[≠] 0) (𝓝 0) := by
        have hcont : Continuous (fun Δx : ℝ ↦ Δx * c m) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (hid.add hc).eventually (Ioi_mem_nhds (by simpa using wenoZIdealWeights_pos m))
    filter_upwards [eventually_idealWeights_pos_and_sum_eq_one hlam, hm 0, hm 1, hm 2] with
      Δx ⟨_, hdsum, _⟩ h0 h1 h2
    refine ⟨fun m ↦ by fin_cases m <;> assumption, ?_⟩
    have hsum_id : idealWeights lam Δx 0 + idealWeights lam Δx 1 + idealWeights lam Δx 2 = 1 := by
      simpa only [Fin.sum_univ_three] using hdsum
    dsimp only [ω, c]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hnot_O2 : ∀ m ∈ ({0, 2} : Finset (Fin 3)),
      ¬ ((fun Δx ↦ ω Δx m - idealWeights lam Δx m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 2) := by
    intro m hm hO
    have hcne : c m ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> norm_num [c]
    refine not_mul_pow_isBigO_pow_succ 1 hcne ?_
    exact hO.congr_left fun Δx ↦ by simp only [ω, add_sub_cancel_left, pow_one]; ring
  refine ⟨hpos_ev, hnot_O2, fun {α β x₀ h} hx₀ hh ↦ ?_⟩
  have hh7 : ContDiffOn ℝ 7 h (Set.Ioo α β) := hh.of_le (by norm_num)
  have hdiff5 : (fun Δx : ℝ ↦
      ((gHat5 0 lam Δx (tripleAvg Δx h) x₀ - secondCentralDiff Δx h (x₀ + Δx / 2)) -
        (gHat5 0 lam Δx (tripleAvg Δx h) (x₀ - Δx) - secondCentralDiff Δx h (x₀ - Δx / 2))) -
      ((gHat5 2 lam Δx (tripleAvg Δx h) x₀ - secondCentralDiff Δx h (x₀ + Δx / 2)) -
        (gHat5 2 lam Δx (tripleAvg Δx h) (x₀ - Δx) - secondCentralDiff Δx h (x₀ - Δx / 2))))
      =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 7 :=
    ((gHat5_tripleAvg_diff_err_taylor7 0 hlam hx₀ hh7).sub
      (gHat5_tripleAvg_diff_err_taylor7 2 hlam hx₀ hh7)).congr_left fun _ ↦ by
        norm_num
  have hpert : (fun Δx : ℝ ↦
      Δx * ((gHat5 0 lam Δx (tripleAvg Δx h) x₀ - gHat5 0 lam Δx (tripleAvg Δx h) (x₀ - Δx)) -
        (gHat5 2 lam Δx (tripleAvg Δx h) x₀ - gHat5 2 lam Δx (tripleAvg Δx h) (x₀ - Δx))))
      =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 :=
    ((Asymptotics.isBigO_refl (fun Δx : ℝ ↦ Δx) (𝓝[≠] 0)).mul hdiff5).congr
      (fun _ ↦ by ring) (fun _ ↦ by ring)
  have hpert_div := isBigO_div_pow (N := 8) (k := 5) (m := 3) rfl hpert
  refine (hpert_div.add (gHat7_diff_div_cubed_isBigO hlam hx₀ hh)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_idealWeights_pos_and_sum_eq_one hlam] with Δx ⟨_, _, hg7⟩
  rw [gHatWeighted_apply, gHatWeighted_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  have hg7p := hg7 (tripleAvg Δx h) x₀
  have hg7m := hg7 (tripleAvg Δx h) (x₀ - Δx)
  rw [gHatWeighted_apply, Fin.sum_univ_three] at hg7p hg7m
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hg7p, hg7m]; ring

end Erratum3

/-! ### 5. End-to-End Instantiations on Benchmark Dispersive PDEs -/

section BenchmarkInstantiations

/-- End-to-end fifth-order convergence of `wenoEDispersionOp` on the exact linear Airy solution
`airySol` (both unsplit `(airySol t, 0)` and Lax–Friedrichs split) paired with
`isPrototypeDispersiveSol_airySol`. -/
theorem wenoEDispersionOp_airySol_isBigO {lam : ℝ} (hlam : lam ≠ 0) (t x₀ : ℝ) :
    IsPrototypeDispersiveSol (fun _ ↦ 0) id airySol ∧
      (fun Δx : ℝ ↦
        wenoEDispersionOp lam Δx (airySol t) (fun _ ↦ 0) x₀ - (-Real.cos (x₀ + t))) =O[𝓝[≠] 0]
        (fun Δx ↦ Δx ^ 5) ∧
      (∀ α : ℝ, (fun Δx : ℝ ↦
        wenoEDispersionOp lam Δx
          (fun x ↦ NumericalAnalysis.lfFluxPos α (airySol t x) (airySol t x))
          (fun x ↦ NumericalAnalysis.lfFluxNeg α (airySol t x) (airySol t x)) x₀ -
        (-Real.cos (x₀ + t))) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5) := by
  have hx₀ : x₀ ∈ Set.Ioo (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  have hair : ContDiff ℝ 8 (airySol t) := by
    rw [show airySol t = fun x ↦ Real.sin (x + t) from funext (airySol_apply t)]; fun_prop
  have hd3 : iteratedDeriv 3 (airySol t) x₀ = -Real.cos (x₀ + t) := by
    rw [show airySol t = fun x ↦ Real.sin (x + t) from funext (airySol_apply t)]
    have hd := iteratedDeriv_three_sin_linear 1 t x₀
    simp only [one_mul] at hd
    rw [hd]; ring
  refine ⟨isPrototypeDispersiveSol_airySol, ?_, fun α ↦ ?_⟩
  · have hc0 : iteratedDeriv 3 (fun _ : ℝ ↦ (0 : ℝ)) x₀ = 0 := by simp
    have hdir := wenoEDispersionOp_direct_isBigO hlam hx₀ hair.contDiffOn
      (contDiff_const (c := (0 : ℝ))).contDiffOn
    simpa only [hd3, hc0, add_zero] using hdir
  · have hp : ContDiff ℝ 8 (fun x ↦ NumericalAnalysis.lfFluxPos α (airySol t x) (airySol t x)) :=
      (contDiff_lfFluxPos α contDiff_id).comp hair
    have hm : ContDiff ℝ 8 (fun x ↦ NumericalAnalysis.lfFluxNeg α (airySol t x) (airySol t x)) :=
      (contDiff_lfFluxNeg α contDiff_id).comp hair
    have hsum : (fun x ↦ NumericalAnalysis.lfFluxPos α (airySol t x) (airySol t x)) +
        (fun x ↦ NumericalAnalysis.lfFluxNeg α (airySol t x) (airySol t x)) = airySol t :=
      funext fun x ↦ NumericalAnalysis.lfFluxPos_add_lfFluxNeg α (airySol t x) (airySol t x)
    have hdsum :
        iteratedDeriv 3 (fun x ↦ NumericalAnalysis.lfFluxPos α (airySol t x) (airySol t x)) x₀ +
          iteratedDeriv 3 (fun x ↦ NumericalAnalysis.lfFluxNeg α (airySol t x) (airySol t x)) x₀ =
          -Real.cos (x₀ + t) := by
      rw [← iteratedDeriv_add (hp.of_le (by norm_num)).contDiffAt
        (hm.of_le (by norm_num)).contDiffAt, hsum, hd3]
    have hdir := wenoEDispersionOp_direct_isBigO hlam hx₀ hp.contDiffOn hm.contDiffOn
    simpa only [hdsum] using hdir

/-- End-to-end fifth-order convergence of `wenoEDispersionOp` with Lax–Friedrichs splitting on the
exact nonlinear KdV soliton `kdvSolitonEx3`, paired with `isKdVSol_kdvSolitonEx3`. -/
theorem wenoEDispersionOp_kdvSolitonEx3_isBigO {lam : ℝ} (hlam : lam ≠ 0) (α t x₀ : ℝ) :
    IsKdVSol (-6) kdvSolitonEx3 ∧
      (fun Δx : ℝ ↦
        wenoEDispersionOp lam Δx
          (fun x ↦ NumericalAnalysis.lfFluxPos α (kdvSolitonEx3 t x) (kdvSolitonEx3 t x))
          (fun x ↦ NumericalAnalysis.lfFluxNeg α (kdvSolitonEx3 t x) (kdvSolitonEx3 t x)) x₀ -
        iteratedDeriv 3 (kdvSolitonEx3 t) x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
  have hx₀ : x₀ ∈ Set.Ioo (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  have hcosh : ContDiff ℝ 8 (fun x ↦ Real.cosh (x - 4 * t)) :=
    Real.contDiff_cosh.comp (contDiff_id.sub contDiff_const)
  have hkdv : ContDiff ℝ 8 (kdvSolitonEx3 t) := by
    rw [show kdvSolitonEx3 t = fun x ↦ -2 * (Real.cosh (x - 4 * t))⁻¹ ^ 2 from
      funext (kdvSolitonEx3_apply t)]
    exact contDiff_const.mul ((hcosh.inv fun x ↦ (Real.cosh_pos (x - 4 * t)).ne').pow 2)
  have hp : ContDiff ℝ 8
      (fun x ↦ NumericalAnalysis.lfFluxPos α (kdvSolitonEx3 t x) (kdvSolitonEx3 t x)) :=
    (contDiff_lfFluxPos α contDiff_id).comp hkdv
  have hm : ContDiff ℝ 8
      (fun x ↦ NumericalAnalysis.lfFluxNeg α (kdvSolitonEx3 t x) (kdvSolitonEx3 t x)) :=
    (contDiff_lfFluxNeg α contDiff_id).comp hkdv
  have hsum :
      (fun x ↦ NumericalAnalysis.lfFluxPos α (kdvSolitonEx3 t x) (kdvSolitonEx3 t x)) +
        (fun x ↦ NumericalAnalysis.lfFluxNeg α (kdvSolitonEx3 t x) (kdvSolitonEx3 t x)) =
        kdvSolitonEx3 t :=
    funext fun x ↦
      NumericalAnalysis.lfFluxPos_add_lfFluxNeg α (kdvSolitonEx3 t x) (kdvSolitonEx3 t x)
  have hdsum :
      iteratedDeriv 3
          (fun x ↦ NumericalAnalysis.lfFluxPos α (kdvSolitonEx3 t x) (kdvSolitonEx3 t x)) x₀ +
        iteratedDeriv 3
          (fun x ↦ NumericalAnalysis.lfFluxNeg α (kdvSolitonEx3 t x) (kdvSolitonEx3 t x)) x₀ =
        iteratedDeriv 3 (kdvSolitonEx3 t) x₀ := by
    rw [← iteratedDeriv_add (hp.of_le (by norm_num)).contDiffAt
      (hm.of_le (by norm_num)).contDiffAt, hsum]
  refine ⟨isKdVSol_kdvSolitonEx3, ?_⟩
  simpa only [hdsum] using wenoEDispersionOp_direct_isBigO hlam hx₀ hp.contDiffOn hm.contDiffOn

/-- End-to-end fifth-order convergence of `wenoEDispersionOp` on the interior `|x₀ - c * t| < 2π`
of the Rosenau–Hyman $K(2,2)$ compacton `compactonK22 c t x ^ 2`. -/
theorem wenoEDispersionOp_compactonK22_interior_isBigO {lam : ℝ} (hlam : lam ≠ 0)
    {c t x₀ : ℝ} (hx₀ : |x₀ - c * t| < 2 * Real.pi) :
    (fun Δx : ℝ ↦ wenoEDispersionOp lam Δx (fun x ↦ compactonK22 c t x ^ 2) (fun _ ↦ 0) x₀ -
      iteratedDeriv 3 (fun x ↦ compactonK22 c t x ^ 2) x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
  have hx_mem : x₀ ∈ Set.Ioo (c * t - 2 * Real.pi) (c * t + 2 * Real.pi) := by
    have hab := abs_lt.mp hx₀
    exact ⟨by linarith, by linarith⟩
  let φ : ℝ → ℝ := fun x ↦ ((4 * c / 3) * Real.cos ((x - c * t) / 4) ^ 2) ^ 2
  have hφ : ContDiffOn ℝ 8 φ (Set.Ioo (c * t - 2 * Real.pi) (c * t + 2 * Real.pi)) :=
    (by dsimp [φ]; fun_prop : ContDiff ℝ 8 φ).contDiffOn
  have heq : Set.EqOn (fun x ↦ compactonK22 c t x ^ 2) φ
      (Set.Ioo (c * t - 2 * Real.pi) (c * t + 2 * Real.pi)) := fun x hx ↦ by
    dsimp only
    rw [compactonK22_of_abs_le (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
  have hcont : ContDiffOn ℝ 8 (fun x ↦ compactonK22 c t x ^ 2)
      (Set.Ioo (c * t - 2 * Real.pi) (c * t + 2 * Real.pi)) :=
    hφ.congr heq
  have hc0 : iteratedDeriv 3 (fun _ : ℝ ↦ (0 : ℝ)) x₀ = 0 := by simp
  simpa only [hc0, add_zero] using
    wenoEDispersionOp_direct_isBigO hlam hx_mem hcont
      (contDiff_const (c := (0 : ℝ))).contDiffOn

end BenchmarkInstantiations

end Papers.arxiv_2309_09926
