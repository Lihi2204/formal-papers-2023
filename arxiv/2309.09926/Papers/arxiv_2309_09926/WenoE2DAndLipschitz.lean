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

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2309_09926.ConvectionWenoZ
public import Papers.arxiv_2309_09926.WenoEScheme

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Dispersion Flux Lipschitz Continuity, Erratum 8, and 2D WENO-E Convergence

Formalization of:

1. **Lipschitz continuity of numerical dispersion fluxes (`Dispersive_LR.tex:184`)**:
   global `LipschitzWith` bounds on the 7-point and 5-point linear stencil fluxes `gHat7Stencil`
   and `gHat5Stencil`, global Lipschitz bounds on the stencil undivided differences and $L^1$
   smoothness indicators, explicit local `LipschitzOnWith` bounds for the nonlinear WENO-E flux
   `wenoEFluxHalfStencil` on bounded stencil balls `{v : Fin 7 → ℝ | ∀ j, |v j| ≤ R}` (including
   coordinatewise `Function.update` Lipschitz continuity in each argument), and asymptotic
   eventual Lipschitz continuity on `𝓝[≠] 0`.
2. **Erratum 8 (`Dispersive_LR.tex:184`)**:
   refutation of the two typographical errors on line 184 (`(r+s)` variables instead of
   $r + s + 1 = 7$ variables for $r = 2, s = 4$, and consistency $\hat{G}(u,\dots,u) = g(u)$
   instead of $\hat{G}(u,\dots,u) = 0$).
3. **Two-dimensional WENO-E scheme & fifth-order spatial convergence (`lines 162, 674–677,
   785–791`, Remark 4.4 and Example 2)**:
   dimension-by-dimension 2D WENO-E dispersion operator `wenoEDispersionOp2D` and full 2D MOL
   semidiscrete right-hand side `wenoESemidiscreteRhs2D`, constant-state annihilation and SSP-RK3
   preservation, anisotropic `|Δx| ^ 5 + |Δy| ^ 5` and isotropic `O(Δx^5)` spatial convergence
   theorems, and end-to-end verification on Example 2 (`airySol2D`).

## Main declarations

- Lipschitz continuity: `Papers.arxiv_2309_09926.lipschitzWith_gHat7Stencil`,
  `Papers.arxiv_2309_09926.lipschitzWith_gHat5Stencil`,
  `Papers.arxiv_2309_09926.lipschitzOnWith_wenoEFluxHalfStencil`,
  `Papers.arxiv_2309_09926.eventually_lipschitzOnWith_wenoEFluxHalfStencil`,
  `Papers.arxiv_2309_09926.lipschitzOnWith_wenoEFluxHalfStencil_update`.
- Erratum 8: `Papers.arxiv_2309_09926.wenoEFlux_consistency_erratum8`.
- 2D WENO-E scheme & convergence: `Papers.arxiv_2309_09926.wenoEDispersionOp2D`,
  `Papers.arxiv_2309_09926.wenoESemidiscreteRhs2D`,
  `Papers.arxiv_2309_09926.wenoESemidiscreteRhs2D_const`,
  `Papers.arxiv_2309_09926.sspRk3Step_wenoE2D_const`,
  `Papers.arxiv_2309_09926.wenoESemidiscreteRhs2D_gridNode`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp2D_anisotropic`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp2D_splitting_anisotropic`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp2D_direct_isBigO`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp2D_isBigO`,
  `Papers.arxiv_2309_09926.wenoESemidiscreteRhs2D_anisotropic`,
  `Papers.arxiv_2309_09926.wenoEDispersionOp2D_airySol2D_isBigO`.

## Source correspondence

`Dispersive_LR.tex`: dispersion flux regularity and consistency
(Section 2.1, line 184), dimension-by-dimension 2D extension (line 162 and Remark 4.4, lines
674–677), and Example 2 (`\label{example:2D}`, lines 785–791).

## Formalization Notes

**Erratum 8 (`line 184`)**: line 184 states $\hat{G}_{i+1/2} = \hat{G}(u_{i-r},\dots,u_{i+s})$ has
$(r+s)$ variables and satisfies $\hat{G}(u,\dots,u) = g(u)$, whereas for $r=2, s=4$ the stencil has
$r + s + 1 = 7$ nodes and conservative third-derivative consistency gives $\hat{G}(u,\dots,u) = 0$
(`wenoEFlux_consistency_erratum8`).
-/

public section

namespace Papers.arxiv_2309_09926

open Filter Set
open scoped Asymptotics NNReal Topology

/-! ### 1. Lipschitz Continuity of Dispersion Numerical Fluxes (`line 184`) -/

section DispersionLipschitz

/-- Global Lipschitz continuity of the 7-point linear dispersion flux `gHat7Stencil lam Δx`
with respect to the sup-norm metric on `Fin 7 → ℝ`. -/
theorem lipschitzWith_gHat7Stencil (lam Δx : ℝ) :
    LipschitzWith
      (⟨∑ j : Fin 7, |fluxCoeffs7 lam Δx j|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩ : ℝ≥0)
      (gHat7Stencil lam Δx) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_
  rw [Real.dist_eq, gHat7Stencil_apply, gHat7Stencil_apply, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin 7, (fluxCoeffs7 lam Δx j * u j - fluxCoeffs7 lam Δx j * v j)|
      ≤ ∑ j : Fin 7, |fluxCoeffs7 lam Δx j * u j - fluxCoeffs7 lam Δx j * v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 7, |fluxCoeffs7 lam Δx j| * |u j - v j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, abs_mul]
    _ ≤ ∑ j : Fin 7, |fluxCoeffs7 lam Δx j| * dist u v :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [Real.dist_eq] using dist_le_pi_dist u v j) (abs_nonneg _)
    _ = (∑ j : Fin 7, |fluxCoeffs7 lam Δx j|) * dist u v := (Finset.sum_mul _ _ _).symm

/-- Global Lipschitz continuity of the 5-point substencil linear dispersion flux
`gHat5Stencil m lam Δx` on `Fin 7 → ℝ`. -/
theorem lipschitzWith_gHat5Stencil (m : Fin 3) (lam Δx : ℝ) :
    LipschitzWith
      (⟨∑ j : Fin 5, |fluxCoeffs5 m lam Δx j|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩ : ℝ≥0)
      (gHat5Stencil m lam Δx) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_
  rw [Real.dist_eq, gHat5Stencil_apply, gHat5Stencil_apply, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin 5, (fluxCoeffs5 m lam Δx j * u ⟨m.1 + j.1, by omega⟩ -
          fluxCoeffs5 m lam Δx j * v ⟨m.1 + j.1, by omega⟩)|
      ≤ ∑ j : Fin 5, |fluxCoeffs5 m lam Δx j * u ⟨m.1 + j.1, by omega⟩ -
          fluxCoeffs5 m lam Δx j * v ⟨m.1 + j.1, by omega⟩| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 5, |fluxCoeffs5 m lam Δx j| *
          |u ⟨m.1 + j.1, by omega⟩ - v ⟨m.1 + j.1, by omega⟩| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, abs_mul]
    _ ≤ ∑ j : Fin 5, |fluxCoeffs5 m lam Δx j| * dist u v :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [Real.dist_eq] using dist_le_pi_dist u v ⟨m.1 + j.1, by omega⟩)
          (abs_nonneg _)
    _ = (∑ j : Fin 5, |fluxCoeffs5 m lam Δx j|) * dist u v := (Finset.sum_mul _ _ _).symm

private lemma sum_abs_dmCoeffs3_le (m : Fin 3) : ∑ j : Fin 5, |dmCoeffs3 m j| ≤ 24 := by
  rw [Fin.sum_univ_five]
  fin_cases m <;> norm_num [dmCoeffs3_zero, dmCoeffs3_one, dmCoeffs3_two]

private lemma sum_abs_dmCoeffs4_eq (m : Fin 3) : ∑ j : Fin 5, |dmCoeffs4 m j| = 16 := by
  rw [Fin.sum_univ_five]
  norm_num [dmCoeffs4_eq]

private lemma divDiff3Stencil_sub_abs_le (m : Fin 3) (u v : Fin 7 → ℝ) :
    |divDiff3Stencil m u - divDiff3Stencil m v| ≤ 24 * dist u v := by
  rw [divDiff3Stencil_apply, divDiff3Stencil_apply, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin 5, (dmCoeffs3 m j * u ⟨m.1 + j.1, by omega⟩ -
          dmCoeffs3 m j * v ⟨m.1 + j.1, by omega⟩)|
      ≤ ∑ j : Fin 5, |dmCoeffs3 m j| * |u ⟨m.1 + j.1, by omega⟩ - v ⟨m.1 + j.1, by omega⟩| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, abs_mul]
    _ ≤ ∑ j : Fin 5, |dmCoeffs3 m j| * dist u v :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [Real.dist_eq] using dist_le_pi_dist u v ⟨m.1 + j.1, by omega⟩)
          (abs_nonneg _)
    _ = (∑ j : Fin 5, |dmCoeffs3 m j|) * dist u v := (Finset.sum_mul _ _ _).symm
    _ ≤ 24 * dist u v := mul_le_mul_of_nonneg_right (sum_abs_dmCoeffs3_le m) dist_nonneg

private lemma divDiff4Stencil_sub_abs_le (m : Fin 3) (u v : Fin 7 → ℝ) :
    |divDiff4Stencil m u - divDiff4Stencil m v| ≤ 16 * dist u v := by
  rw [divDiff4Stencil_apply, divDiff4Stencil_apply, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin 5, (dmCoeffs4 m j * u ⟨m.1 + j.1, by omega⟩ -
          dmCoeffs4 m j * v ⟨m.1 + j.1, by omega⟩)|
      ≤ ∑ j : Fin 5, |dmCoeffs4 m j| * |u ⟨m.1 + j.1, by omega⟩ - v ⟨m.1 + j.1, by omega⟩| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, abs_mul]
    _ ≤ ∑ j : Fin 5, |dmCoeffs4 m j| * dist u v :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [Real.dist_eq] using dist_le_pi_dist u v ⟨m.1 + j.1, by omega⟩)
          (abs_nonneg _)
    _ = (∑ j : Fin 5, |dmCoeffs4 m j|) * dist u v := (Finset.sum_mul _ _ _).symm
    _ = 16 * dist u v := by rw [sum_abs_dmCoeffs4_eq m]

private lemma betaIndicatorStencil_nonneg (m : Fin 3) (v : Fin 7 → ℝ) :
    0 ≤ betaIndicatorStencil m v := by
  rw [betaIndicatorStencil_apply]; positivity

private lemma betaIndicatorStencil_sub_abs_le (m : Fin 3) (u v : Fin 7 → ℝ) :
    |betaIndicatorStencil m u - betaIndicatorStencil m v| ≤ 40 * dist u v := by
  rw [betaIndicatorStencil_apply, betaIndicatorStencil_apply,
    show (|divDiff3Stencil m u| + |divDiff4Stencil m u|) -
        (|divDiff3Stencil m v| + |divDiff4Stencil m v|) =
      (|divDiff3Stencil m u| - |divDiff3Stencil m v|) +
        (|divDiff4Stencil m u| - |divDiff4Stencil m v|) by ring]
  have h1 := (abs_abs_sub_abs_le (divDiff3Stencil m u) (divDiff3Stencil m v)).trans
    (divDiff3Stencil_sub_abs_le m u v)
  have h2 := (abs_abs_sub_abs_le (divDiff4Stencil m u) (divDiff4Stencil m v)).trans
    (divDiff4Stencil_sub_abs_le m u v)
  linarith [abs_add_le (|divDiff3Stencil m u| - |divDiff3Stencil m v|)
    (|divDiff4Stencil m u| - |divDiff4Stencil m v|)]

private lemma zetaIndicatorStencil_sub_abs_le (u v : Fin 7 → ℝ) :
    |zetaIndicatorStencil u - zetaIndicatorStencil v| ≤ 80 * dist u v := by
  rw [zetaIndicatorStencil_apply, zetaIndicatorStencil_apply]
  have h0 := betaIndicatorStencil_sub_abs_le 0 u v
  have h2 := betaIndicatorStencil_sub_abs_le 2 u v
  have h1 : |(betaIndicatorStencil 0 u - betaIndicatorStencil 2 u) -
        (betaIndicatorStencil 0 v - betaIndicatorStencil 2 v)| ≤ 80 * dist u v := by
    rw [show (betaIndicatorStencil 0 u - betaIndicatorStencil 2 u) -
          (betaIndicatorStencil 0 v - betaIndicatorStencil 2 v) =
        (betaIndicatorStencil 0 u - betaIndicatorStencil 0 v) -
          (betaIndicatorStencil 2 u - betaIndicatorStencil 2 v) by ring]
    exact (abs_sub _ _).trans (by linarith)
  exact (abs_abs_sub_abs_le _ _).trans h1

private lemma betaIndicatorStencil_le_bound (m : Fin 3) {R : ℝ} {v : Fin 7 → ℝ}
    (hv : ∀ j, |v j| ≤ R) : betaIndicatorStencil m v ≤ 40 * R := by
  have h0 : betaIndicatorStencil m (fun _ ↦ 0) = 0 := by
    simp [betaIndicatorStencil_apply, divDiff3Stencil_apply, divDiff4Stencil_apply]
  have hd : dist v (fun _ ↦ 0) ≤ R := by
    have hR : 0 ≤ R := (abs_nonneg (v 0)).trans (hv 0)
    rw [dist_pi_le_iff hR]
    intro j
    simpa only [Real.dist_eq, sub_zero] using hv j
  have hsub := betaIndicatorStencil_sub_abs_le m v (fun _ ↦ 0)
  rw [h0, sub_zero, abs_of_nonneg (betaIndicatorStencil_nonneg m v)] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_left hd (by norm_num))

private lemma zetaIndicatorStencil_le_bound {R : ℝ} {v : Fin 7 → ℝ} (hv : ∀ j, |v j| ≤ R) :
    zetaIndicatorStencil v ≤ 40 * R := by
  rw [zetaIndicatorStencil_apply]
  have h0 := betaIndicatorStencil_nonneg 0 v
  have h2 := betaIndicatorStencil_nonneg 2 v
  have h0R := betaIndicatorStencil_le_bound 0 hv
  have h2R := betaIndicatorStencil_le_bound 2 hv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma wenoEWeightStencil_sub_abs_le {d : Fin 3 → ℝ} (hd0 : ∀ m, 0 ≤ d m)
    (hdsum : ∑ m : Fin 3, d m = 1) {Δx R : ℝ} (hΔx : Δx ≠ 0) (hR : 0 ≤ R)
    {u v : Fin 7 → ℝ} (hv : ∀ j, |v j| ≤ R) (m : Fin 3) :
    |wenoEWeightStencil d Δx u m - wenoEWeightStencil d Δx v m| ≤
      (d m + 1) * (80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v := by
  let ε : ℝ := Δx ^ 2
  let β : Fin 3 → (Fin 7 → ℝ) → ℝ := fun k w ↦ betaIndicatorStencil k w
  let ζ : (Fin 7 → ℝ) → ℝ := zetaIndicatorStencil
  let raw : Fin 3 → (Fin 7 → ℝ) → ℝ := fun k w ↦
    NumericalAnalysis.FiniteVolume.wenoZRawWeight ε (ζ w) d (fun j ↦ β j w) k
  let S : (Fin 7 → ℝ) → ℝ := fun w ↦ ∑ k : Fin 3, raw k w
  have hε : 0 < ε := sq_pos_of_ne_zero hΔx
  have hden_ge : ∀ (k : Fin 3) (w : Fin 7 → ℝ), ε ≤ ε + β k w := fun k w ↦
    le_add_of_nonneg_right (betaIndicatorStencil_nonneg k w)
  have hden_pos : ∀ (k : Fin 3) (w : Fin 7 → ℝ), 0 < ε + β k w := fun k w ↦
    lt_of_lt_of_le hε (hden_ge k w)
  have hζ_nonneg : ∀ w : Fin 7 → ℝ, 0 ≤ ζ w := fun w ↦ by
    dsimp [ζ]; rw [zetaIndicatorStencil_apply]; exact abs_nonneg _
  have hraw_ge : ∀ (k : Fin 3) (w : Fin 7 → ℝ), d k ≤ raw k w := fun k w ↦
    NumericalAnalysis.FiniteVolume.wenoZRawWeight_ge_linear (hd0 k) (hζ_nonneg w) hε
      (betaIndicatorStencil_nonneg k w)
  have hS_ge : ∀ w : Fin 7 → ℝ, 1 ≤ S w := fun w ↦ by
    calc (1 : ℝ) = ∑ k : Fin 3, d k := hdsum.symm
      _ ≤ S w := Finset.sum_le_sum fun k _ ↦ hraw_ge k w
  have hraw_diff : ∀ k : Fin 3,
      |raw k u - raw k v| ≤ d k * (80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v := fun k ↦ by
    have hsplit : ζ u / (ε + β k u) - ζ v / (ε + β k v) =
        (ζ u - ζ v) / (ε + β k u) +
          ζ v * (β k v - β k u) / ((ε + β k u) * (ε + β k v)) := by
      field_simp [(hden_pos k u).ne', (hden_pos k v).ne']; ring
    have ht1 : |(ζ u - ζ v) / (ε + β k u)| ≤ (80 / Δx ^ 2) * dist u v := by
      rw [abs_div, abs_of_pos (hden_pos k u)]
      calc |ζ u - ζ v| / (ε + β k u)
          ≤ (80 * dist u v) / Δx ^ 2 :=
            div_le_div₀ (by positivity) (zetaIndicatorStencil_sub_abs_le u v) hε (hden_ge k u)
        _ = (80 / Δx ^ 2) * dist u v := by ring
    have ht2 : |ζ v * (β k v - β k u) / ((ε + β k u) * (ε + β k v))| ≤
        (1600 * R / Δx ^ 4) * dist u v := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos (hden_pos k u) (hden_pos k v)),
        abs_of_nonneg (hζ_nonneg v)]
      have hnum : ζ v * |β k v - β k u| ≤ (40 * R) * (40 * dist u v) :=
        mul_le_mul (zetaIndicatorStencil_le_bound hv)
          (by rw [abs_sub_comm]; exact betaIndicatorStencil_sub_abs_le k u v)
          (abs_nonneg _) (by positivity)
      have hden4 : Δx ^ 4 ≤ (ε + β k u) * (ε + β k v) := by
        calc Δx ^ 4 = ε * ε := by dsimp [ε]; ring
          _ ≤ (ε + β k u) * (ε + β k v) :=
            mul_le_mul (hden_ge k u) (hden_ge k v) hε.le (hden_pos k u).le
      calc ζ v * |β k v - β k u| / ((ε + β k u) * (ε + β k v))
          ≤ ((40 * R) * (40 * dist u v)) / Δx ^ 4 :=
            div_le_div₀ (by positivity) hnum (pow_pos hε 2 |>.trans_eq (by dsimp [ε]; ring)) hden4
        _ = (1600 * R / Δx ^ 4) * dist u v := by ring
    have hfrac : |ζ u / (ε + β k u) - ζ v / (ε + β k v)| ≤
        (80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v := by
      rw [hsplit]
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    rw [show raw k u - raw k v = d k * (ζ u / (ε + β k u) - ζ v / (ε + β k v)) by
        simp only [raw, NumericalAnalysis.FiniteVolume.wenoZRawWeight_def]; ring,
      abs_mul, abs_of_nonneg (hd0 k)]
    calc d k * |ζ u / (ε + β k u) - ζ v / (ε + β k v)|
        ≤ d k * ((80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v) :=
          mul_le_mul_of_nonneg_left hfrac (hd0 k)
      _ = d k * (80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v := by ring
  have hS_diff : |S u - S v| ≤ (80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v := by
    rw [show S u - S v = ∑ k : Fin 3, (raw k u - raw k v) from (Finset.sum_sub_distrib _ _).symm]
    calc |∑ k : Fin 3, (raw k u - raw k v)|
        ≤ ∑ k : Fin 3, |raw k u - raw k v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 3, d k * (80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v :=
          Finset.sum_le_sum fun k _ ↦ hraw_diff k
      _ = (∑ k : Fin 3, d k) * (80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v := by
          simp_rw [← Finset.sum_mul]
      _ = (80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v := by rw [hdsum, one_mul]
  have hω_eq : wenoEWeightStencil d Δx u m - wenoEWeightStencil d Δx v m =
      ((raw m u - raw m v) - wenoEWeightStencil d Δx v m * (S u - S v)) / S u := by
    have hSu0 : S u ≠ 0 := by linarith [hS_ge u]
    have hSv0 : S v ≠ 0 := by linarith [hS_ge v]
    simp only [wenoEWeightStencil_apply, NumericalAnalysis.FiniteVolume.wenoZWeight_def]
    change raw m u / S u - raw m v / S v =
      ((raw m u - raw m v) - (raw m v / S v) * (S u - S v)) / S u
    field_simp [hSu0, hSv0]; ring
  have hωv_nonneg : 0 ≤ wenoEWeightStencil d Δx v m := by
    rw [wenoEWeightStencil_apply]
    exact NumericalAnalysis.FiniteVolume.wenoZWeight_nonneg hd0 (by rw [hdsum]; exact zero_lt_one)
      (hζ_nonneg v) hε (fun k ↦ betaIndicatorStencil_nonneg k v) m
  have hωv_le : wenoEWeightStencil d Δx v m ≤ 1 := by
    rw [wenoEWeightStencil_apply]
    exact NumericalAnalysis.FiniteVolume.wenoZWeight_le_one hd0 (by rw [hdsum]; exact zero_lt_one)
      (hζ_nonneg v) hε (fun k ↦ betaIndicatorStencil_nonneg k v) m
  rw [hω_eq, abs_div, abs_of_pos (show 0 < S u by linarith [hS_ge u])]
  refine (div_le_self (abs_nonneg _) (hS_ge u)).trans ?_
  calc |(raw m u - raw m v) - wenoEWeightStencil d Δx v m * (S u - S v)|
      ≤ |raw m u - raw m v| + |wenoEWeightStencil d Δx v m * (S u - S v)| := abs_sub _ _
    _ = |raw m u - raw m v| + wenoEWeightStencil d Δx v m * |S u - S v| := by
        rw [abs_mul, abs_of_nonneg hωv_nonneg]
    _ ≤ d m * (80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v +
          1 * ((80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v) :=
        add_le_add (hraw_diff m)
          (mul_le_mul hωv_le hS_diff (abs_nonneg _) zero_le_one)
    _ = (d m + 1) * (80 / Δx ^ 2 + 1600 * R / Δx ^ 4) * dist u v := by ring

/-- Local Lipschitz continuity of the nonlinear WENO-E dispersion flux `wenoEFluxHalfStencil`
on any bounded 7-point stencil ball `{v : Fin 7 → ℝ | ∀ j, |v j| ≤ R}` whenever `Δx ≠ 0` and
`idealWeights lam Δx` lies on the probability simplex (`Dispersive_LR.tex:184`). -/
theorem lipschitzOnWith_wenoEFluxHalfStencil {lam Δx R : ℝ} (hΔx : Δx ≠ 0) (hR : 0 ≤ R)
    (hd0 : ∀ m, 0 ≤ idealWeights lam Δx m) (hdsum : ∑ m : Fin 3, idealWeights lam Δx m = 1) :
    let M : ℝ := ∑ m : Fin 3, ∑ j : Fin 5, |fluxCoeffs5 m lam Δx j|
    let L : ℝ := 80 / Δx ^ 2 + 1600 * R / Δx ^ 4
    LipschitzOnWith (⟨M * (1 + 4 * R * L), by positivity⟩ : ℝ≥0)
      (wenoEFluxHalfStencil lam Δx) {v : Fin 7 → ℝ | ∀ j, |v j| ≤ R} := by
  dsimp only
  let M : ℝ := ∑ m : Fin 3, ∑ j : Fin 5, |fluxCoeffs5 m lam Δx j|
  let L : ℝ := 80 / Δx ^ 2 + 1600 * R / Δx ^ 4
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_
  have huB : ∀ j, |u j| ≤ R := hu
  have hvB : ∀ j, |v j| ≤ R := hv
  have hM : ∀ m : Fin 3, ∑ j : Fin 5, |fluxCoeffs5 m lam Δx j| ≤ M := fun m ↦
    Finset.single_le_sum (f := fun k ↦ ∑ j : Fin 5, |fluxCoeffs5 k lam Δx j|)
      (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)
  have hG_bd : ∀ m : Fin 3, |gHat5Stencil m lam Δx u| ≤ M * R := fun m ↦ by
    rw [gHat5Stencil_apply]
    calc |∑ j : Fin 5, fluxCoeffs5 m lam Δx j * u ⟨m.1 + j.1, by omega⟩|
        ≤ ∑ j : Fin 5, |fluxCoeffs5 m lam Δx j| * |u ⟨m.1 + j.1, by omega⟩| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin 5, |fluxCoeffs5 m lam Δx j| * R :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huB _) (abs_nonneg _)
      _ = (∑ j : Fin 5, |fluxCoeffs5 m lam Δx j|) * R := (Finset.sum_mul _ _ _).symm
      _ ≤ M * R := mul_le_mul_of_nonneg_right (hM m) hR
  have hG_lip : ∀ m : Fin 3, |gHat5Stencil m lam Δx u - gHat5Stencil m lam Δx v| ≤ M * dist u v :=
    fun m ↦ by
      have h5 := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_gHat5Stencil m lam Δx)) u v
      rw [Real.dist_eq] at h5
      exact h5.trans (mul_le_mul_of_nonneg_right (hM m) dist_nonneg)
  have hωv_nonneg : ∀ m : Fin 3, 0 ≤ wenoEWeightStencil (idealWeights lam Δx) Δx v m :=
    fun m ↦ by
      rw [wenoEWeightStencil_apply]
      exact NumericalAnalysis.FiniteVolume.wenoZWeight_nonneg hd0 (by rw [hdsum]; exact zero_lt_one)
        (by rw [zetaIndicatorStencil_apply]; exact abs_nonneg _) (sq_pos_of_ne_zero hΔx)
        (fun k ↦ betaIndicatorStencil_nonneg k v) m
  have hωv_sum : ∑ m : Fin 3, wenoEWeightStencil (idealWeights lam Δx) Δx v m = 1 := by
    simp_rw [wenoEWeightStencil_apply]
    exact NumericalAnalysis.FiniteVolume.sum_wenoZWeight_eq_one hd0
      (by rw [hdsum]; exact zero_lt_one)
      (by rw [zetaIndicatorStencil_apply]; exact abs_nonneg _) (sq_pos_of_ne_zero hΔx)
      (fun k ↦ betaIndicatorStencil_nonneg k v)
  have hω_sum : ∑ m : Fin 3,
      |wenoEWeightStencil (idealWeights lam Δx) Δx u m -
          wenoEWeightStencil (idealWeights lam Δx) Δx v m| ≤
      4 * L * dist u v := by
    calc ∑ m : Fin 3,
          |wenoEWeightStencil (idealWeights lam Δx) Δx u m -
              wenoEWeightStencil (idealWeights lam Δx) Δx v m|
        ≤ ∑ m : Fin 3, (idealWeights lam Δx m + 1) * L * dist u v :=
          Finset.sum_le_sum fun m _ ↦
            wenoEWeightStencil_sub_abs_le hd0 hdsum hΔx hR hvB m
      _ = (∑ m : Fin 3, (idealWeights lam Δx m + 1)) * L * dist u v := by
          simp_rw [← Finset.sum_mul]
      _ = 4 * L * dist u v := by
          rw [Finset.sum_add_distrib, hdsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
  rw [Real.dist_eq, wenoEFluxHalfStencil_apply, wenoEFluxHalfStencil_apply,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ m : Fin 3,
      |wenoEWeightStencil (idealWeights lam Δx) Δx u m * gHat5Stencil m lam Δx u -
          wenoEWeightStencil (idealWeights lam Δx) Δx v m * gHat5Stencil m lam Δx v| ≤
        |wenoEWeightStencil (idealWeights lam Δx) Δx u m -
            wenoEWeightStencil (idealWeights lam Δx) Δx v m| * (M * R) +
          wenoEWeightStencil (idealWeights lam Δx) Δx v m * (M * dist u v) := fun m ↦ by
    rw [show wenoEWeightStencil (idealWeights lam Δx) Δx u m * gHat5Stencil m lam Δx u -
          wenoEWeightStencil (idealWeights lam Δx) Δx v m * gHat5Stencil m lam Δx v =
        (wenoEWeightStencil (idealWeights lam Δx) Δx u m -
            wenoEWeightStencil (idealWeights lam Δx) Δx v m) * gHat5Stencil m lam Δx u +
          wenoEWeightStencil (idealWeights lam Δx) Δx v m *
            (gHat5Stencil m lam Δx u - gHat5Stencil m lam Δx v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hωv_nonneg m)]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hG_bd m) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hG_lip m) (hωv_nonneg m))
  have hMR_nonneg : 0 ≤ M * R := mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hR
  calc |∑ m : Fin 3, (wenoEWeightStencil (idealWeights lam Δx) Δx u m * gHat5Stencil m lam Δx u -
          wenoEWeightStencil (idealWeights lam Δx) Δx v m * gHat5Stencil m lam Δx v)|
      ≤ ∑ m : Fin 3, |wenoEWeightStencil (idealWeights lam Δx) Δx u m * gHat5Stencil m lam Δx u -
          wenoEWeightStencil (idealWeights lam Δx) Δx v m * gHat5Stencil m lam Δx v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin 3, (|wenoEWeightStencil (idealWeights lam Δx) Δx u m -
            wenoEWeightStencil (idealWeights lam Δx) Δx v m| * (M * R) +
          wenoEWeightStencil (idealWeights lam Δx) Δx v m * (M * dist u v)) :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = (∑ m : Fin 3, |wenoEWeightStencil (idealWeights lam Δx) Δx u m -
            wenoEWeightStencil (idealWeights lam Δx) Δx v m|) * (M * R) +
          (∑ m : Fin 3, wenoEWeightStencil (idealWeights lam Δx) Δx v m) * (M * dist u v) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ (4 * L * dist u v) * (M * R) + 1 * (M * dist u v) := by
        rw [hωv_sum]
        exact add_le_add (mul_le_mul_of_nonneg_right hω_sum hMR_nonneg) le_rfl
    _ = (M * (1 + 4 * R * L)) * dist u v := by ring

/-- Eventual local Lipschitz continuity of `wenoEFluxHalfStencil lam Δx` on any bounded stencil
ball as `Δx → 0` for any nonzero tension parameter `lam ≠ 0`. -/
theorem eventually_lipschitzOnWith_wenoEFluxHalfStencil {lam R : ℝ} (hlam : lam ≠ 0) (hR : 0 ≤ R) :
    ∀ᶠ Δx in 𝓝[≠] 0, ∃ K : ℝ≥0,
      LipschitzOnWith K (wenoEFluxHalfStencil lam Δx) {v : Fin 7 → ℝ | ∀ j, |v j| ≤ R} := by
  filter_upwards [eventually_idealWeights_simplex hlam, self_mem_nhdsWithin] with
    Δx ⟨hd0, hdsum⟩ hne
  exact ⟨_, lipschitzOnWith_wenoEFluxHalfStencil hne hR hd0 hdsum⟩

/-- Coordinatewise Lipschitz continuity of `wenoEFluxHalfStencil` in each of its seven stencil
arguments on `[-R, R]` (`Dispersive_LR.tex:184`). -/
theorem lipschitzOnWith_wenoEFluxHalfStencil_update {lam Δx R : ℝ} (hΔx : Δx ≠ 0) (hR : 0 ≤ R)
    (hd0 : ∀ m, 0 ≤ idealWeights lam Δx m) (hdsum : ∑ m : Fin 3, idealWeights lam Δx m = 1)
    (v : Fin 7 → ℝ) (hv : ∀ j, |v j| ≤ R) (j₀ : Fin 7) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun s : ℝ ↦ wenoEFluxHalfStencil lam Δx (Function.update v j₀ s)) (Set.Icc (-R) R) := by
  let M : ℝ := ∑ m : Fin 3, ∑ j : Fin 5, |fluxCoeffs5 m lam Δx j|
  let L : ℝ := 80 / Δx ^ 2 + 1600 * R / Δx ^ 4
  refine ⟨(⟨M * (1 + 4 * R * L), by positivity⟩ : ℝ≥0),
    lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_⟩
  have hsR : |s| ≤ R := abs_le.mpr hs
  have htR : |t| ≤ R := abs_le.mpr ht
  have hus : ∀ j, |Function.update v j₀ s j| ≤ R := fun j ↦ by
    by_cases h : j = j₀
    · subst h; simpa using hsR
    · simpa [h] using hv j
  have hut : ∀ j, |Function.update v j₀ t j| ≤ R := fun j ↦ by
    by_cases h : j = j₀
    · subst h; simpa using htR
    · simpa [h] using hv j
  have hdist : dist (Function.update v j₀ s) (Function.update v j₀ t) ≤ dist s t := by
    rw [dist_pi_le_iff dist_nonneg]
    intro j
    by_cases h : j = j₀
    · subst h; simp
    · simp [h]
  have hlip := (lipschitzOnWith_iff_dist_le_mul.mp
    (lipschitzOnWith_wenoEFluxHalfStencil hΔx hR hd0 hdsum)) _ hus _ hut
  exact hlip.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg _))

end DispersionLipschitz

/-! ### 2. Erratum 8 (`Dispersive_LR.tex:184`) -/

section Erratum8

/-- **Erratum 8 (`Dispersive_LR.tex:184`)**: line 184 describes the numerical dispersion flux
$\hat{G}_{i+1/2} = \hat{G}(u_{i-r},\dots,u_{i+s})$ as having $(r+s)$ variables and being consistent
with $\hat{G}(u,\dots,u) = g(u)$. In fact, for $r = 2, s = 4$, the stencil
$\{i-2,\dots,i+4\}$ has $r + s + 1 = 7$ nodes (`2 + 4 ≠ 7`), and conservative third-derivative
consistency annihilates constant states: $\hat{G}(u,\dots,u) = 0$ (`≠ g(u)` whenever `g u ≠ 0`).
-/
theorem wenoEFlux_consistency_erratum8 {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) :
    (Finset.Icc (-2 : ℤ) 4).card = 7 ∧ (2 : ℕ) + 4 ≠ 7 ∧
      (∀ (g : ℝ → ℝ) (u : ℝ), wenoEFluxHalfStencil lam Δx (fun _ ↦ g u) = 0) ∧
      (∀ (gPlus gMinus : ℝ → ℝ) (u : ℝ) (i : ℤ),
        wenoEFluxSplitHalfGrid lam Δx gPlus gMinus (fun _ ↦ u) i = 0) ∧
      wenoEFluxHalfStencil lam Δx (fun _ ↦ id (1 : ℝ)) ≠ id (1 : ℝ) := by
  refine ⟨by decide, by decide, fun g u ↦ wenoEFluxHalfStencil_const hlam hΔx (g u),
    fun gPlus gMinus u i ↦ wenoEFluxSplitHalfGrid_const hlam hΔx gPlus gMinus u i, ?_⟩
  rw [wenoEFluxHalfStencil_const hlam hΔx]
  norm_num

end Erratum8

/-! ### 3. Two-Dimensional WENO-E Scheme and 2D Fifth-Order Convergence -/

section WenoE2D

/-- Dimension-by-dimension 2D WENO-E dispersion operator approximating
$(g_1(u))_{xxx} + (g_2(u))_{yyy}$ at `(x₀, y₀)` (`Remark 4.4`, line 676). -/
noncomputable def wenoEDispersionOp2D (lam Δx Δy : ℝ)
    (g₁Plus g₁Minus g₂Plus g₂Minus : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : ℝ :=
  wenoEDispersionOp lam Δx (fun x ↦ g₁Plus (u x y₀)) (fun x ↦ g₁Minus (u x y₀)) x₀ +
    wenoEDispersionOp lam Δy (fun y ↦ g₂Plus (u x₀ y)) (fun y ↦ g₂Minus (u x₀ y)) y₀

theorem wenoEDispersionOp2D_def (lam Δx Δy : ℝ) (g₁Plus g₁Minus g₂Plus g₂Minus : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) :
    wenoEDispersionOp2D lam Δx Δy g₁Plus g₁Minus g₂Plus g₂Minus u x₀ y₀ =
      wenoEDispersionOp lam Δx (fun x ↦ g₁Plus (u x y₀)) (fun x ↦ g₁Minus (u x y₀)) x₀ +
        wenoEDispersionOp lam Δy (fun y ↦ g₂Plus (u x₀ y)) (fun y ↦ g₂Minus (u x₀ y)) y₀ := by
  rfl

@[simp, grind =] theorem wenoEDispersionOp2D_apply (lam Δx Δy : ℝ)
    (g₁Plus g₁Minus g₂Plus g₂Minus : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) :
    wenoEDispersionOp2D lam Δx Δy g₁Plus g₁Minus g₂Plus g₂Minus u x₀ y₀ =
      wenoEDispersionOp lam Δx (fun x ↦ g₁Plus (u x y₀)) (fun x ↦ g₁Minus (u x y₀)) x₀ +
        wenoEDispersionOp lam Δy (fun y ↦ g₂Plus (u x₀ y)) (fun y ↦ g₂Minus (u x₀ y)) y₀ := by
  rfl

/-- Full dimension-by-dimension 2D WENO-E + WENO-Z MOL semidiscrete right-hand side on
grid fields `u : ℤ → ℤ → ℝ` (`Remark 4.4` and `line 162`). -/
noncomputable def wenoESemidiscreteRhs2D (lam Δx Δy α₁ α₂ : ℝ)
    (f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus : ℝ → ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  wenoESemidiscreteRhs lam Δx α₁ f₁ g₁Plus g₁Minus (fun k ↦ u k j) i +
    wenoESemidiscreteRhs lam Δy α₂ f₂ g₂Plus g₂Minus (fun l ↦ u i l) j

theorem wenoESemidiscreteRhs2D_def (lam Δx Δy α₁ α₂ : ℝ)
    (f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus : ℝ → ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    wenoESemidiscreteRhs2D lam Δx Δy α₁ α₂ f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus u i j =
      wenoESemidiscreteRhs lam Δx α₁ f₁ g₁Plus g₁Minus (fun k ↦ u k j) i +
        wenoESemidiscreteRhs lam Δy α₂ f₂ g₂Plus g₂Minus (fun l ↦ u i l) j := by rfl

@[simp, grind =] theorem wenoESemidiscreteRhs2D_apply (lam Δx Δy α₁ α₂ : ℝ)
    (f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus : ℝ → ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    wenoESemidiscreteRhs2D lam Δx Δy α₁ α₂ f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus u i j =
      wenoESemidiscreteRhs lam Δx α₁ f₁ g₁Plus g₁Minus (fun k ↦ u k j) i +
        wenoESemidiscreteRhs lam Δy α₂ f₂ g₂Plus g₂Minus (fun l ↦ u i l) j := by rfl

/-- Exact annihilation of constant 2D grid fields by `wenoESemidiscreteRhs2D`. -/
theorem wenoESemidiscreteRhs2D_const {lam Δx Δy : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hΔy : Δy ≠ 0) (α₁ α₂ : ℝ) (f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus : ℝ → ℝ) (c : ℝ)
    (i j : ℤ) :
    wenoESemidiscreteRhs2D lam Δx Δy α₁ α₂ f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus
      (fun _ _ ↦ c) i j = 0 := by
  rw [wenoESemidiscreteRhs2D_apply,
    wenoESemidiscreteRhs_const hlam hΔx α₁ f₁ g₁Plus g₁Minus c i,
    wenoESemidiscreteRhs_const hlam hΔy α₂ f₂ g₂Plus g₂Minus c j, zero_add]

/-- Constant-state preservation under one SSP-RK3 time step of the 2D WENO-E scheme. -/
theorem sspRk3Step_wenoE2D_const {lam Δx Δy : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (α₁ α₂ : ℝ) (f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus : ℝ → ℝ) (c dt : ℝ) :
    sspRk3Step
      (wenoESemidiscreteRhs2D lam Δx Δy α₁ α₂ f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus) dt
      (fun _ _ ↦ c) = fun _ _ ↦ c :=
  sspRk3Step_const (funext fun i ↦ funext fun j ↦
    wenoESemidiscreteRhs2D_const hlam hΔx hΔy α₁ α₂ f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus c i j) dt

/-- Grid-node identification connecting `wenoESemidiscreteRhs2D` to 1D convection operators
`weno5ConvOp` and the 2D dispersion operator `wenoEDispersionOp2D`. -/
theorem wenoESemidiscreteRhs2D_gridNode (lam Δx Δy α₁ α₂ x₀ y₀ : ℝ)
    (f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (i j : ℤ) :
    wenoESemidiscreteRhs2D lam Δx Δy α₁ α₂ f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus
        (fun k l ↦ u (gridNode x₀ Δx k) (gridNode y₀ Δy l)) i j =
      -(weno5ConvOp (Δx ^ 2) α₁ f₁ (fun x ↦ u x (gridNode y₀ Δy j)) (gridNode x₀ Δx i) Δx +
          weno5ConvOp (Δy ^ 2) α₂ f₂ (fun y ↦ u (gridNode x₀ Δx i) y) (gridNode y₀ Δy j) Δy) -
        wenoEDispersionOp2D lam Δx Δy g₁Plus g₁Minus g₂Plus g₂Minus u
          (gridNode x₀ Δx i) (gridNode y₀ Δy j) := by
  rw [wenoESemidiscreteRhs2D_apply,
    wenoESemidiscreteRhs_gridNode (u := fun x ↦ u x (gridNode y₀ Δy j)),
    wenoESemidiscreteRhs_gridNode (u := fun y ↦ u (gridNode x₀ Δx i) y),
    wenoEDispersionOp2D_apply]
  ring

private lemma exists_bound_of_isBigO_pow_five {f : ℝ → ℝ}
    (h : f =O[𝓝[≠] 0] fun Δx : ℝ ↦ Δx ^ 5) :
    ∃ C > 0, ∃ δ > 0, ∀ {Δx : ℝ}, Δx ≠ 0 → |Δx| < δ → |f Δx| ≤ C * |Δx| ^ 5 := by
  obtain ⟨C₀, hC₀⟩ := h.bound
  have hev : ∀ᶠ Δx : ℝ in 𝓝[≠] 0, |f Δx| ≤ max C₀ 1 * |Δx| ^ 5 := by
    filter_upwards [hC₀] with Δx hΔx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hΔx
    exact hΔx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) 5))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨max C₀ 1, by positivity, δ, hδ, fun {Δx} hne hlt ↦ ?_⟩
  exact hball (by simpa only [Real.dist_eq, sub_zero] using hlt) hne

/-- **Anisotropic fifth-order spatial convergence** of `wenoEDispersionOp2D` in `(Δx, Δy)`
with explicit bound `C * (|Δx| ^ 5 + |Δy| ^ 5)`. -/
theorem wenoEDispersionOp2D_anisotropic {lam : ℝ} (hlam : lam ≠ 0) {ax bx ay by' x₀ y₀ : ℝ}
    {g₁Plus g₁Minus g₂Plus g₂Minus : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo ax bx) (hy₀ : y₀ ∈ Set.Ioo ay by')
    (hg₁P : ContDiffOn ℝ 8 (fun x ↦ g₁Plus (u x y₀)) (Set.Ioo ax bx))
    (hg₁M : ContDiffOn ℝ 8 (fun x ↦ g₁Minus (u x y₀)) (Set.Ioo ax bx))
    (hg₂P : ContDiffOn ℝ 8 (fun y ↦ g₂Plus (u x₀ y)) (Set.Ioo ay by'))
    (hg₂M : ContDiffOn ℝ 8 (fun y ↦ g₂Minus (u x₀ y)) (Set.Ioo ay by')) :
    ∃ C > 0, ∃ δ > 0, ∀ {Δx Δy : ℝ},
      Δx ≠ 0 → |Δx| < δ → Δy ≠ 0 → |Δy| < δ →
        |wenoEDispersionOp2D lam Δx Δy g₁Plus g₁Minus g₂Plus g₂Minus u x₀ y₀ -
          ((iteratedDeriv 3 (fun x ↦ g₁Plus (u x y₀)) x₀ +
              iteratedDeriv 3 (fun x ↦ g₁Minus (u x y₀)) x₀) +
            (iteratedDeriv 3 (fun y ↦ g₂Plus (u x₀ y)) y₀ +
              iteratedDeriv 3 (fun y ↦ g₂Minus (u x₀ y)) y₀))| ≤
          C * (|Δx| ^ 5 + |Δy| ^ 5) := by
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hb₁⟩ :=
    exists_bound_of_isBigO_pow_five (wenoEDispersionOp_direct_isBigO hlam hx₀ hg₁P hg₁M)
  obtain ⟨C₂, hC₂, δ₂, hδ₂, hb₂⟩ :=
    exists_bound_of_isBigO_pow_five (wenoEDispersionOp_direct_isBigO hlam hy₀ hg₂P hg₂M)
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun {Δx Δy} hx hxd hy hyd ↦ ?_⟩
  have h1 := (hb₁ hx (lt_of_lt_of_le hxd (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (pow_nonneg (abs_nonneg _) 5))
  have h2 := (hb₂ hy (lt_of_lt_of_le hyd (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg (abs_nonneg _) 5))
  rw [wenoEDispersionOp2D_apply,
    show (wenoEDispersionOp lam Δx (fun x ↦ g₁Plus (u x y₀)) (fun x ↦ g₁Minus (u x y₀)) x₀ +
          wenoEDispersionOp lam Δy (fun y ↦ g₂Plus (u x₀ y)) (fun y ↦ g₂Minus (u x₀ y)) y₀) -
        ((iteratedDeriv 3 (fun x ↦ g₁Plus (u x y₀)) x₀ +
            iteratedDeriv 3 (fun x ↦ g₁Minus (u x y₀)) x₀) +
          (iteratedDeriv 3 (fun y ↦ g₂Plus (u x₀ y)) y₀ +
            iteratedDeriv 3 (fun y ↦ g₂Minus (u x₀ y)) y₀)) =
      (wenoEDispersionOp lam Δx (fun x ↦ g₁Plus (u x y₀)) (fun x ↦ g₁Minus (u x y₀)) x₀ -
        (iteratedDeriv 3 (fun x ↦ g₁Plus (u x y₀)) x₀ +
          iteratedDeriv 3 (fun x ↦ g₁Minus (u x y₀)) x₀)) +
      (wenoEDispersionOp lam Δy (fun y ↦ g₂Plus (u x₀ y)) (fun y ↦ g₂Minus (u x₀ y)) y₀ -
        (iteratedDeriv 3 (fun y ↦ g₂Plus (u x₀ y)) y₀ +
          iteratedDeriv 3 (fun y ↦ g₂Minus (u x₀ y)) y₀)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Anisotropic fifth-order spatial convergence** of `wenoEDispersionOp2D` under any
dispersion flux splittings `g₁ = g₁Plus + g₁Minus` and `g₂ = g₂Plus + g₂Minus`. -/
theorem wenoEDispersionOp2D_splitting_anisotropic {lam : ℝ} (hlam : lam ≠ 0)
    {ax bx ay by' x₀ y₀ : ℝ} {g₁ g₁Plus g₁Minus g₂ g₂Plus g₂Minus : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hs₁ : IsDispersionFluxSplitting g₁ g₁Plus g₁Minus)
    (hs₂ : IsDispersionFluxSplitting g₂ g₂Plus g₂Minus)
    (hx₀ : x₀ ∈ Set.Ioo ax bx) (hy₀ : y₀ ∈ Set.Ioo ay by')
    (hg₁P : ContDiffOn ℝ 8 (fun x ↦ g₁Plus (u x y₀)) (Set.Ioo ax bx))
    (hg₁M : ContDiffOn ℝ 8 (fun x ↦ g₁Minus (u x y₀)) (Set.Ioo ax bx))
    (hg₂P : ContDiffOn ℝ 8 (fun y ↦ g₂Plus (u x₀ y)) (Set.Ioo ay by'))
    (hg₂M : ContDiffOn ℝ 8 (fun y ↦ g₂Minus (u x₀ y)) (Set.Ioo ay by')) :
    ∃ C > 0, ∃ δ > 0, ∀ {Δx Δy : ℝ},
      Δx ≠ 0 → |Δx| < δ → Δy ≠ 0 → |Δy| < δ →
        |wenoEDispersionOp2D lam Δx Δy g₁Plus g₁Minus g₂Plus g₂Minus u x₀ y₀ -
          (iteratedDeriv 3 (fun x ↦ g₁ (u x y₀)) x₀ +
            iteratedDeriv 3 (fun y ↦ g₂ (u x₀ y)) y₀)| ≤
          C * (|Δx| ^ 5 + |Δy| ^ 5) := by
  have hg₁_eq : (fun x ↦ g₁ (u x y₀)) =
      (fun x ↦ g₁Plus (u x y₀)) + (fun x ↦ g₁Minus (u x y₀)) :=
    funext fun x ↦ (isDispersionFluxSplitting_iff.mp hs₁).1 (u x y₀)
  have hg₂_eq : (fun y ↦ g₂ (u x₀ y)) =
      (fun y ↦ g₂Plus (u x₀ y)) + (fun y ↦ g₂Minus (u x₀ y)) :=
    funext fun y ↦ (isDispersionFluxSplitting_iff.mp hs₂).1 (u x₀ y)
  have hd₁ : iteratedDeriv 3 (fun x ↦ g₁ (u x y₀)) x₀ =
      iteratedDeriv 3 (fun x ↦ g₁Plus (u x y₀)) x₀ +
        iteratedDeriv 3 (fun x ↦ g₁Minus (u x y₀)) x₀ := by
    rw [hg₁_eq]
    exact iteratedDeriv_add ((hg₁P.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hx₀))
      ((hg₁M.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hx₀))
  have hd₂ : iteratedDeriv 3 (fun y ↦ g₂ (u x₀ y)) y₀ =
      iteratedDeriv 3 (fun y ↦ g₂Plus (u x₀ y)) y₀ +
        iteratedDeriv 3 (fun y ↦ g₂Minus (u x₀ y)) y₀ := by
    rw [hg₂_eq]
    exact iteratedDeriv_add ((hg₂P.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hy₀))
      ((hg₂M.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hy₀))
  simpa only [hd₁, hd₂] using
    wenoEDispersionOp2D_anisotropic hlam hx₀ hy₀ hg₁P hg₁M hg₂P hg₂M

/-- **Isotropic fifth-order spatial convergence** (`Δy = Δx`) of `wenoEDispersionOp2D` directly
for split fluxes `g₁Plus, g₁Minus ∈ C^8` in `x` and `g₂Plus, g₂Minus ∈ C^8` in `y`. -/
theorem wenoEDispersionOp2D_direct_isBigO {lam : ℝ} (hlam : lam ≠ 0) {ax bx ay by' x₀ y₀ : ℝ}
    {g₁Plus g₁Minus g₂Plus g₂Minus : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo ax bx) (hy₀ : y₀ ∈ Set.Ioo ay by')
    (hg₁P : ContDiffOn ℝ 8 (fun x ↦ g₁Plus (u x y₀)) (Set.Ioo ax bx))
    (hg₁M : ContDiffOn ℝ 8 (fun x ↦ g₁Minus (u x y₀)) (Set.Ioo ax bx))
    (hg₂P : ContDiffOn ℝ 8 (fun y ↦ g₂Plus (u x₀ y)) (Set.Ioo ay by'))
    (hg₂M : ContDiffOn ℝ 8 (fun y ↦ g₂Minus (u x₀ y)) (Set.Ioo ay by')) :
    (fun Δx : ℝ ↦ wenoEDispersionOp2D lam Δx Δx g₁Plus g₁Minus g₂Plus g₂Minus u x₀ y₀ -
      ((iteratedDeriv 3 (fun x ↦ g₁Plus (u x y₀)) x₀ +
          iteratedDeriv 3 (fun x ↦ g₁Minus (u x y₀)) x₀) +
        (iteratedDeriv 3 (fun y ↦ g₂Plus (u x₀ y)) y₀ +
          iteratedDeriv 3 (fun y ↦ g₂Minus (u x₀ y)) y₀))) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
  exact ((wenoEDispersionOp_direct_isBigO hlam hx₀ hg₁P hg₁M).add
    (wenoEDispersionOp_direct_isBigO hlam hy₀ hg₂P hg₂M)).congr_left fun Δx ↦ by
      rw [wenoEDispersionOp2D_apply]; ring

/-- **Isotropic fifth-order spatial convergence** (`Δy = Δx`) of `wenoEDispersionOp2D` on
`𝓝[≠] 0` under dispersion flux splittings. -/
theorem wenoEDispersionOp2D_isBigO {lam : ℝ} (hlam : lam ≠ 0) {ax bx ay by' x₀ y₀ : ℝ}
    {g₁ g₁Plus g₁Minus g₂ g₂Plus g₂Minus : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hs₁ : IsDispersionFluxSplitting g₁ g₁Plus g₁Minus)
    (hs₂ : IsDispersionFluxSplitting g₂ g₂Plus g₂Minus)
    (hx₀ : x₀ ∈ Set.Ioo ax bx) (hy₀ : y₀ ∈ Set.Ioo ay by')
    (hg₁P : ContDiffOn ℝ 8 (fun x ↦ g₁Plus (u x y₀)) (Set.Ioo ax bx))
    (hg₁M : ContDiffOn ℝ 8 (fun x ↦ g₁Minus (u x y₀)) (Set.Ioo ax bx))
    (hg₂P : ContDiffOn ℝ 8 (fun y ↦ g₂Plus (u x₀ y)) (Set.Ioo ay by'))
    (hg₂M : ContDiffOn ℝ 8 (fun y ↦ g₂Minus (u x₀ y)) (Set.Ioo ay by')) :
    (fun Δx : ℝ ↦ wenoEDispersionOp2D lam Δx Δx g₁Plus g₁Minus g₂Plus g₂Minus u x₀ y₀ -
      (iteratedDeriv 3 (fun x ↦ g₁ (u x y₀)) x₀ +
        iteratedDeriv 3 (fun y ↦ g₂ (u x₀ y)) y₀)) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
  have hg₁_eq : (fun x ↦ g₁ (u x y₀)) =
      (fun x ↦ g₁Plus (u x y₀)) + (fun x ↦ g₁Minus (u x y₀)) :=
    funext fun x ↦ (isDispersionFluxSplitting_iff.mp hs₁).1 (u x y₀)
  have hg₂_eq : (fun y ↦ g₂ (u x₀ y)) =
      (fun y ↦ g₂Plus (u x₀ y)) + (fun y ↦ g₂Minus (u x₀ y)) :=
    funext fun y ↦ (isDispersionFluxSplitting_iff.mp hs₂).1 (u x₀ y)
  have hd₁ : iteratedDeriv 3 (fun x ↦ g₁ (u x y₀)) x₀ =
      iteratedDeriv 3 (fun x ↦ g₁Plus (u x y₀)) x₀ +
        iteratedDeriv 3 (fun x ↦ g₁Minus (u x y₀)) x₀ := by
    rw [hg₁_eq]
    exact iteratedDeriv_add ((hg₁P.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hx₀))
      ((hg₁M.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hx₀))
  have hd₂ : iteratedDeriv 3 (fun y ↦ g₂ (u x₀ y)) y₀ =
      iteratedDeriv 3 (fun y ↦ g₂Plus (u x₀ y)) y₀ +
        iteratedDeriv 3 (fun y ↦ g₂Minus (u x₀ y)) y₀ := by
    rw [hg₂_eq]
    exact iteratedDeriv_add ((hg₂P.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hy₀))
      ((hg₂M.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hy₀))
  simpa only [hd₁, hd₂] using
    wenoEDispersionOp2D_direct_isBigO hlam hx₀ hy₀ hg₁P hg₁M hg₂P hg₂M

/-- **Full 2D MOL semidiscrete fifth-order spatial convergence** (`wenoESemidiscreteRhs2D`)
combining 2D WENO-Z convection and 2D WENO-E dispersion with explicit `C * (|Δx|^5 + |Δy|^5)`
error bound. -/
theorem wenoESemidiscreteRhs2D_anisotropic {lam : ℝ} (hlam : lam ≠ 0) (α₁ α₂ : ℝ)
    {ax bx ay by' x₀ y₀ : ℝ} {f₁ g₁ g₁Plus g₁Minus f₂ g₂ g₂Plus g₂Minus : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (hs₁ : IsDispersionFluxSplitting g₁ g₁Plus g₁Minus)
    (hs₂ : IsDispersionFluxSplitting g₂ g₂Plus g₂Minus)
    (hx₀ : x₀ ∈ Set.Ioo ax bx) (hy₀ : y₀ ∈ Set.Ioo ay by')
    (hf₁ : ContDiff ℝ 6 f₁) (hg₁P : ContDiff ℝ 8 g₁Plus) (hg₁M : ContDiff ℝ 8 g₁Minus)
    (hf₂ : ContDiff ℝ 6 f₂) (hg₂P : ContDiff ℝ 8 g₂Plus) (hg₂M : ContDiff ℝ 8 g₂Minus)
    (hux : ContDiffOn ℝ 8 (fun x ↦ u x y₀) (Set.Ioo ax bx))
    (huy : ContDiffOn ℝ 8 (fun y ↦ u x₀ y) (Set.Ioo ay by')) :
    ∃ C > 0, ∃ δ > 0, ∀ {Δx Δy : ℝ},
      Δx ≠ 0 → |Δx| < δ → Δy ≠ 0 → |Δy| < δ →
        |wenoESemidiscreteRhs2D lam Δx Δy α₁ α₂ f₁ g₁Plus g₁Minus f₂ g₂Plus g₂Minus
            (fun k l ↦ u (gridNode x₀ Δx k) (gridNode y₀ Δy l)) 0 0 -
          (-((deriv (fun x ↦ f₁ (u x y₀)) x₀ + iteratedDeriv 3 (fun x ↦ g₁ (u x y₀)) x₀) +
            (deriv (fun y ↦ f₂ (u x₀ y)) y₀ + iteratedDeriv 3 (fun y ↦ g₂ (u x₀ y)) y₀)))| ≤
          C * (|Δx| ^ 5 + |Δy| ^ 5) := by
  have h1 := wenoESemidiscreteRhs_isBigO hlam α₁ hs₁ hx₀ hf₁ hg₁P hg₁M hux
  have h2 := wenoESemidiscreteRhs_isBigO hlam α₂ hs₂ hy₀ hf₂ hg₂P hg₂M huy
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hb₁⟩ := exists_bound_of_isBigO_pow_five h1
  obtain ⟨C₂, hC₂, δ₂, hδ₂, hb₂⟩ := exists_bound_of_isBigO_pow_five h2
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun {Δx Δy} hx hxd hy hyd ↦ ?_⟩
  have h0x : gridNode x₀ Δx 0 = x₀ := by simp [gridNode_def]
  have h0y : gridNode y₀ Δy 0 = y₀ := by simp [gridNode_def]
  have b1 : |wenoESemidiscreteRhs lam Δx α₁ f₁ g₁Plus g₁Minus
        (fun k ↦ u (gridNode x₀ Δx k) y₀) 0 -
      (-(deriv (fun x ↦ f₁ (u x y₀)) x₀ + iteratedDeriv 3 (fun x ↦ g₁ (u x y₀)) x₀))| ≤
      max C₁ C₂ * |Δx| ^ 5 :=
    (hb₁ hx (lt_of_lt_of_le hxd (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (pow_nonneg (abs_nonneg _) 5))
  have b2 : |wenoESemidiscreteRhs lam Δy α₂ f₂ g₂Plus g₂Minus
        (fun l ↦ u x₀ (gridNode y₀ Δy l)) 0 -
      (-(deriv (fun y ↦ f₂ (u x₀ y)) y₀ + iteratedDeriv 3 (fun y ↦ g₂ (u x₀ y)) y₀))| ≤
      max C₁ C₂ * |Δy| ^ 5 :=
    (hb₂ hy (lt_of_lt_of_le hyd (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg (abs_nonneg _) 5))
  rw [wenoESemidiscreteRhs2D_apply, h0x, h0y]
  have hre : (wenoESemidiscreteRhs lam Δx α₁ f₁ g₁Plus g₁Minus
          (fun k ↦ u (gridNode x₀ Δx k) y₀) 0 +
        wenoESemidiscreteRhs lam Δy α₂ f₂ g₂Plus g₂Minus
          (fun l ↦ u x₀ (gridNode y₀ Δy l)) 0) -
      (-((deriv (fun x ↦ f₁ (u x y₀)) x₀ + iteratedDeriv 3 (fun x ↦ g₁ (u x y₀)) x₀) +
        (deriv (fun y ↦ f₂ (u x₀ y)) y₀ + iteratedDeriv 3 (fun y ↦ g₂ (u x₀ y)) y₀))) =
      (wenoESemidiscreteRhs lam Δx α₁ f₁ g₁Plus g₁Minus (fun k ↦ u (gridNode x₀ Δx k) y₀) 0 -
        (-(deriv (fun x ↦ f₁ (u x y₀)) x₀ + iteratedDeriv 3 (fun x ↦ g₁ (u x y₀)) x₀))) +
      (wenoESemidiscreteRhs lam Δy α₂ f₂ g₂Plus g₂Minus (fun l ↦ u x₀ (gridNode y₀ Δy l)) 0 -
        (-(deriv (fun y ↦ f₂ (u x₀ y)) y₀ + iteratedDeriv 3 (fun y ↦ g₂ (u x₀ y)) y₀))) := by
    ring
  rw [hre]
  exact (abs_add_le _ _).trans ((add_le_add b1 b2).trans_eq (by ring))

/-- **End-to-end 2D Example 2 (`\label{example:2D}`, lines 785–791)**: on `airySol2D`,
`IsPrototypeDispersiveSol2D airySol2D` holds and `wenoEDispersionOp2D` (for both unsplit `(id, 0)`
and Lax–Friedrichs split `(lfFluxPos α, lfFluxNeg α)`) achieves fifth-order spatial convergence
to `-2 * Real.cos (x₀ + y₀ + 2 * t)` (both isotropically and anisotropically), while
`wenoESemidiscreteRhs2D` converges at fifth order to `2 * Real.cos (x₀ + y₀ + 2 * t)`. -/
theorem wenoEDispersionOp2D_airySol2D_isBigO {lam : ℝ} (hlam : lam ≠ 0) (t x₀ y₀ : ℝ) :
    IsPrototypeDispersiveSol2D airySol2D ∧
      (fun Δx : ℝ ↦
        wenoEDispersionOp2D lam Δx Δx id (fun _ ↦ 0) id (fun _ ↦ 0) (airySol2D t) x₀ y₀ -
          (-2 * Real.cos (x₀ + y₀ + 2 * t))) =O[𝓝[≠] 0] (fun Δx ↦ Δx ^ 5) ∧
      (∀ α : ℝ, (fun Δx : ℝ ↦
        wenoEDispersionOp2D lam Δx Δx
          (fun u ↦ NumericalAnalysis.lfFluxPos α u u)
          (fun u ↦ NumericalAnalysis.lfFluxNeg α u u)
          (fun u ↦ NumericalAnalysis.lfFluxPos α u u)
          (fun u ↦ NumericalAnalysis.lfFluxNeg α u u)
          (airySol2D t) x₀ y₀ - (-2 * Real.cos (x₀ + y₀ + 2 * t))) =O[𝓝[≠] 0]
        fun Δx ↦ Δx ^ 5) ∧
      (∃ C > 0, ∃ δ > 0, ∀ {Δx Δy : ℝ},
        Δx ≠ 0 → |Δx| < δ → Δy ≠ 0 → |Δy| < δ →
          |wenoESemidiscreteRhs2D lam Δx Δy 0 0 (fun _ ↦ 0) id (fun _ ↦ 0)
              (fun _ ↦ 0) id (fun _ ↦ 0)
              (fun k l ↦ airySol2D t (gridNode x₀ Δx k) (gridNode y₀ Δy l)) 0 0 -
            (2 * Real.cos (x₀ + y₀ + 2 * t))| ≤ C * (|Δx| ^ 5 + |Δy| ^ 5)) := by
  have hx₀ : x₀ ∈ Set.Ioo (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  have hy₀ : y₀ ∈ Set.Ioo (y₀ - 1) (y₀ + 1) := ⟨by linarith, by linarith⟩
  have hairX : ContDiff ℝ 8 (fun x ↦ airySol2D t x y₀) := by
    rw [show (fun x ↦ airySol2D t x y₀) = fun x ↦ Real.sin (x + (y₀ + 2 * t)) from
      funext fun x ↦ by simp only [airySol2D_apply, add_assoc]]
    fun_prop
  have hairY : ContDiff ℝ 8 (fun y ↦ airySol2D t x₀ y) := by
    rw [show (fun y ↦ airySol2D t x₀ y) = fun y ↦ Real.sin (y + (x₀ + 2 * t)) from
      funext fun y ↦ by simp only [airySol2D_apply]; ring_nf]
    fun_prop
  have hdx3 : iteratedDeriv 3 (fun x ↦ airySol2D t x y₀) x₀ = -Real.cos (x₀ + y₀ + 2 * t) := by
    simpa [airySol2D_apply, add_assoc] using iteratedDeriv_three_sin_linear 1 (y₀ + 2 * t) x₀
  have hdy3 : iteratedDeriv 3 (fun y ↦ airySol2D t x₀ y) y₀ = -Real.cos (x₀ + y₀ + 2 * t) := by
    simpa [airySol2D_apply, add_left_comm, add_assoc] using
      iteratedDeriv_three_sin_linear 1 (x₀ + 2 * t) y₀
  have hsum_d3 : iteratedDeriv 3 (fun x ↦ airySol2D t x y₀) x₀ +
      iteratedDeriv 3 (fun y ↦ airySol2D t x₀ y) y₀ = -2 * Real.cos (x₀ + y₀ + 2 * t) := by
    rw [hdx3, hdy3]; ring
  refine ⟨isPrototypeDispersiveSol2D_airySol2D, ?_, fun α ↦ ?_, ?_⟩
  · have h2d := wenoEDispersionOp2D_isBigO hlam isDispersionFluxSplitting_id_zero
      isDispersionFluxSplitting_id_zero hx₀ hy₀ hairX.contDiffOn
      (contDiff_const (c := (0 : ℝ))).contDiffOn hairY.contDiffOn
      (contDiff_const (c := (0 : ℝ))).contDiffOn
    simpa only [id_eq, hsum_d3] using h2d
  · have hpX : ContDiff ℝ 8
        (fun x ↦ NumericalAnalysis.lfFluxPos α (airySol2D t x y₀) (airySol2D t x y₀)) :=
      (contDiff_lfFluxPos α contDiff_id).comp hairX
    have hmX : ContDiff ℝ 8
        (fun x ↦ NumericalAnalysis.lfFluxNeg α (airySol2D t x y₀) (airySol2D t x y₀)) :=
      (contDiff_lfFluxNeg α contDiff_id).comp hairX
    have hpY : ContDiff ℝ 8
        (fun y ↦ NumericalAnalysis.lfFluxPos α (airySol2D t x₀ y) (airySol2D t x₀ y)) :=
      (contDiff_lfFluxPos α contDiff_id).comp hairY
    have hmY : ContDiff ℝ 8
        (fun y ↦ NumericalAnalysis.lfFluxNeg α (airySol2D t x₀ y) (airySol2D t x₀ y)) :=
      (contDiff_lfFluxNeg α contDiff_id).comp hairY
    have hsumX : (fun x ↦ NumericalAnalysis.lfFluxPos α (airySol2D t x y₀) (airySol2D t x y₀)) +
        (fun x ↦ NumericalAnalysis.lfFluxNeg α (airySol2D t x y₀) (airySol2D t x y₀)) =
        fun x ↦ airySol2D t x y₀ :=
      funext fun x ↦
        NumericalAnalysis.lfFluxPos_add_lfFluxNeg α (airySol2D t x y₀) (airySol2D t x y₀)
    have hsumY : (fun y ↦ NumericalAnalysis.lfFluxPos α (airySol2D t x₀ y) (airySol2D t x₀ y)) +
        (fun y ↦ NumericalAnalysis.lfFluxNeg α (airySol2D t x₀ y) (airySol2D t x₀ y)) =
        fun y ↦ airySol2D t x₀ y :=
      funext fun y ↦
        NumericalAnalysis.lfFluxPos_add_lfFluxNeg α (airySol2D t x₀ y) (airySol2D t x₀ y)
    have hdX :
        iteratedDeriv 3
            (fun x ↦ NumericalAnalysis.lfFluxPos α (airySol2D t x y₀) (airySol2D t x y₀)) x₀ +
          iteratedDeriv 3
            (fun x ↦ NumericalAnalysis.lfFluxNeg α (airySol2D t x y₀) (airySol2D t x y₀)) x₀ =
          -Real.cos (x₀ + y₀ + 2 * t) := by
      rw [← iteratedDeriv_add (hpX.of_le (by norm_num)).contDiffAt
        (hmX.of_le (by norm_num)).contDiffAt, hsumX, hdx3]
    have hdY :
        iteratedDeriv 3
            (fun y ↦ NumericalAnalysis.lfFluxPos α (airySol2D t x₀ y) (airySol2D t x₀ y)) y₀ +
          iteratedDeriv 3
            (fun y ↦ NumericalAnalysis.lfFluxNeg α (airySol2D t x₀ y) (airySol2D t x₀ y)) y₀ =
          -Real.cos (x₀ + y₀ + 2 * t) := by
      rw [← iteratedDeriv_add (hpY.of_le (by norm_num)).contDiffAt
        (hmY.of_le (by norm_num)).contDiffAt, hsumY, hdy3]
    have h2d := wenoEDispersionOp2D_direct_isBigO
      (g₁Plus := fun v ↦ NumericalAnalysis.lfFluxPos α v v)
      (g₁Minus := fun v ↦ NumericalAnalysis.lfFluxNeg α v v)
      (g₂Plus := fun v ↦ NumericalAnalysis.lfFluxPos α v v)
      (g₂Minus := fun v ↦ NumericalAnalysis.lfFluxNeg α v v)
      (u := airySol2D t)
      hlam hx₀ hy₀ hpX.contDiffOn hmX.contDiffOn hpY.contDiffOn hmY.contDiffOn
    rw [hdX, hdY, show -Real.cos (x₀ + y₀ + 2 * t) + -Real.cos (x₀ + y₀ + 2 * t) =
      -2 * Real.cos (x₀ + y₀ + 2 * t) by ring] at h2d
    exact h2d
  · have h2d := wenoESemidiscreteRhs2D_anisotropic hlam 0 0
      isDispersionFluxSplitting_id_zero isDispersionFluxSplitting_id_zero
      hx₀ hy₀ (contDiff_const (c := (0 : ℝ))) contDiff_id (contDiff_const (c := (0 : ℝ)))
      (contDiff_const (c := (0 : ℝ))) contDiff_id (contDiff_const (c := (0 : ℝ)))
      hairX.contDiffOn hairY.contDiffOn
    have hdx0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) x₀ = 0 := by simp
    have hdy0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) y₀ = 0 := by simp
    simpa only [id_eq, hdx0, hdy0, zero_add, hdx3, hdy3,
      show -(-Real.cos (x₀ + y₀ + 2 * t) + -Real.cos (x₀ + y₀ + 2 * t)) =
        2 * Real.cos (x₀ + y₀ + 2 * t) by ring] using h2d

end WenoE2D

end Papers.arxiv_2309_09926
