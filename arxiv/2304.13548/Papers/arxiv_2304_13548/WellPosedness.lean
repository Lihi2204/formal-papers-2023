module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahad Al Basir, Jahangir Chowdhury, Delfim
   F. M. Torres, "Dynamics of a Double-Impulsive Control Model of Integrated Pest Management
   Using Perturbation Methods and Floquet Theory", arXiv:2304.13548 (v1),
   https://arxiv.org/abs/2304.13548, DOI: https://doi.org/10.3390/axioms12040391. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13548.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Double-Impulsive Integrated Pest Management Model: Positivity and Global Well-Posedness

This module establishes under standard Lean axioms local Lipschitz regularity and compact-slice
well-posedness of the continuous drift, forward invariance of the nonnegative orthant, strict
positivity and zero-boundary invariance of the crop and susceptible-pest compartments via
integrating-factor identities, unconditional and asymptotic logistic upper bounds on crop biomass,
and global existence and uniqueness of trajectories on `(0, ∞)` for the double-impulsive
integrated pest management (IPM) model of Al Basir, Chowdhury, and Torres (`arXiv:2304.13548v1`).

## Main declarations

- `IPMParams.eqOn_Icc_of_sol`, `IPMParams.exists_sol_on_Icc_of_mem_nonnegOrthant`: local Lipschitz
  uniqueness and global nonnegative existence on any compact inter-impulse interval `[a, b]`.
- `IPMParams.IsSolutionFrom.sliceCurve_mem_nonnegOrthant`,
  `IPMParams.IsSolutionFrom.mem_nonnegOrthant`,
  `IPMParams.IsSolutionFrom.mem_nonnegOrthant_iff_forall_pos`,
  `IPMParams.IsSolution.mem_nonnegOrthant`: forward invariance of `ODE.nonnegOrthant (Fin 5)` on
  `(0, ∞)` and coordinatewise nonnegativity.
- `IPMParams.IsSolutionFrom.crop_eq_mul_exp`, `IPMParams.IsSolutionFrom.crop_pos_of_pos`,
  `IPMParams.IsSolutionFrom.crop_eq_zero_of_eq_zero`,
  `IPMParams.IsSolutionFrom.susceptiblePest_sliceCurve_eq_mul_exp`,
  `IPMParams.IsSolutionFrom.susceptiblePest_eq_mul_exp`,
  `IPMParams.IsSolutionFrom.susceptiblePest_eq_mul_exp_on_Icc`,
  `IPMParams.IsSolutionFrom.susceptiblePest_pos_of_pos`,
  `IPMParams.IsSolutionFrom.susceptiblePest_eq_zero_of_eq_zero`: integrating-factor representations,
  strict positivity, and zero-boundary invariance of `crop` and `susceptiblePest`.
- `IPMParams.IsSolutionFrom.crop_le_max`, `IPMParams.IsSolutionFrom.eventually_crop_le_add_pos`:
  unconditional global upper bound `max (crop X₀) p.k` and eventual logistic upper bound `p.k + ε`
  on crop biomass.
- `IPMParams.IsSolutionFrom.eq_on_Ioi`, `IPMParams.IsSolutionFrom.eqOn_Ioi`,
  `IPMParams.exists_isSolutionFrom`, `IPMParams.existsUnique_on_Ioi_isSolutionFrom`: global
  existence and uniqueness of left-continuous right-limited impulsive solutions on `(0, ∞)` from
  every nonnegative initial state.

## Source correspondence

- `\label{subsec3.1}` (nonnegativity and logistic comparison):
  `IPMParams.IsSolutionFrom.mem_nonnegOrthant`, `IPMParams.IsSolution.mem_nonnegOrthant`,
  `IPMParams.IsSolutionFrom.crop_nonneg`, `IPMParams.IsSolutionFrom.susceptiblePest_nonneg`,
  `IPMParams.IsSolutionFrom.infectedPest_nonneg`, `IPMParams.IsSolutionFrom.biopesticide_nonneg`,
  `IPMParams.IsSolutionFrom.chemPesticide_nonneg`, `IPMParams.IsSolutionFrom.crop_eq_mul_exp`,
  `IPMParams.IsSolutionFrom.crop_pos_of_pos`, `IPMParams.IsSolutionFrom.crop_eq_zero_of_eq_zero`,
  `IPMParams.IsSolutionFrom.susceptiblePest_eq_mul_exp`,
  `IPMParams.IsSolutionFrom.susceptiblePest_eq_mul_exp_on_Icc`,
  `IPMParams.IsSolutionFrom.susceptiblePest_pos_of_pos`,
  `IPMParams.IsSolutionFrom.susceptiblePest_eq_zero_of_eq_zero`,
  `IPMParams.IsSolutionFrom.crop_le_max`, `IPMParams.IsSolutionFrom.eventually_crop_le_add_pos`.
- `\label{mod1}`, `\label{subsec3.1}` (impulsive initial-value problem well-posedness):
  `IPMParams.eqOn_Icc_of_sol`, `IPMParams.exists_sol_on_Icc_of_mem_nonnegOrthant`,
  `IPMParams.IsSolutionFrom.eq_on_Ioi`, `IPMParams.IsSolutionFrom.eqOn_Ioi`,
  `IPMParams.exists_isSolutionFrom`, `IPMParams.existsUnique_on_Ioi_isSolutionFrom`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology intervalIntegral

namespace Papers.arxiv_2304_13548

/-! ## 1. Clamped Drift Lipschitz Regularity and Single-Slice Well-Posedness -/

private theorem add_mem_nonnegOrthant {X Y : State} (hX : X ∈ ODE.nonnegOrthant (Fin 5))
    (hY : Y ∈ ODE.nonnegOrthant (Fin 5)) : X + Y ∈ ODE.nonnegOrthant (Fin 5) := by
  rw [mem_nonnegOrthant_iff] at hX hY ⊢
  simp only [crop_add, susceptiblePest_add, infectedPest_add, biopesticide_add, chemPesticide_add]
  exact ⟨add_nonneg hX.1 hY.1, add_nonneg hX.2.1 hY.2.1, add_nonneg hX.2.2.1 hY.2.2.1,
    add_nonneg hX.2.2.2.1 hY.2.2.2.1, add_nonneg hX.2.2.2.2 hY.2.2.2.2⟩

private theorem abs_coord_le_of_mem_boxCube {R : ℝ} {X : State}
    (hX : X ∈ ODE.boxCube (Fin 5) (-R) R) (i : Fin 5) : |X i| ≤ R :=
  abs_le.mpr (ODE.mem_boxCube_iff.mp hX i)

private theorem abs_mul_sub_mul_le {R D a₁ b₁ a₂ b₂ : ℝ} (ha₁ : |a₁| ≤ R) (hb₂ : |b₂| ≤ R)
    (ha : |a₁ - a₂| ≤ D) (hb : |b₁ - b₂| ≤ D) (hR : 0 ≤ R) :
    |a₁ * b₁ - a₂ * b₂| ≤ 2 * R * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans ha
  have hsplit : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [hsplit]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
    _ ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
    _ ≤ R * D + D * R := add_le_add (mul_le_mul ha₁ hb (abs_nonneg _) hR)
        (mul_le_mul ha hb₂ (abs_nonneg _) hD)
    _ = 2 * R * D := by ring

private noncomputable def driftLipReal (p : IPMParams) (R : ℝ) : ℝ :=
  (|p.r| + |p.r / p.k| * (2 * R) + |p.α| * (2 * R) + |p.φ * p.α| * (2 * R)) +
    (|p.c₁ * p.α| * (2 * R) + |p.lmb| * (2 * R) + |p.d| + |p.m₁| * (2 * R)) +
    (|p.c₂ * p.φ * p.α| * (2 * R) + |p.lmb| * (2 * R) + |p.d + p.δ| + |p.m₂| * (2 * R)) +
    (|p.θ * (p.d + p.δ)| + |p.γ|) + |p.μ|

private theorem driftLipReal_nonneg (p : IPMParams) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ driftLipReal p R := by
  dsimp [driftLipReal]; positivity

private theorem norm_ipmDrift_sub_le_of_mem_boxCube (p : IPMParams) {R : ℝ} (hR : 0 ≤ R)
    {Y Z : State} (hY : Y ∈ ODE.boxCube (Fin 5) (-R) R) (hZ : Z ∈ ODE.boxCube (Fin 5) (-R) R) :
    ‖p.ipmDrift Y - p.ipmDrift Z‖ ≤ driftLipReal p R * ‖Y - Z‖ := by
  let D : ℝ := ‖Y - Z‖
  have hD0 : |crop Y - crop Z| ≤ D := by simpa [D] using abs_crop_le_norm (Y - Z)
  have hD1 : |susceptiblePest Y - susceptiblePest Z| ≤ D := by
    simpa [D] using abs_susceptiblePest_le_norm (Y - Z)
  have hD2 : |infectedPest Y - infectedPest Z| ≤ D := by
    simpa [D] using abs_infectedPest_le_norm (Y - Z)
  have hD3 : |biopesticide Y - biopesticide Z| ≤ D := by
    simpa [D] using abs_biopesticide_le_norm (Y - Z)
  have hD4 : |chemPesticide Y - chemPesticide Z| ≤ D := by
    simpa [D] using abs_chemPesticide_le_norm (Y - Z)
  have hY0 : |crop Y| ≤ R := crop_def Y ▸ abs_coord_le_of_mem_boxCube hY 0
  have hZ0 : |crop Z| ≤ R := crop_def Z ▸ abs_coord_le_of_mem_boxCube hZ 0
  have hY1 : |susceptiblePest Y| ≤ R := susceptiblePest_def Y ▸ abs_coord_le_of_mem_boxCube hY 1
  have hZ1 : |susceptiblePest Z| ≤ R := susceptiblePest_def Z ▸ abs_coord_le_of_mem_boxCube hZ 1
  have hZ2 : |infectedPest Z| ≤ R := infectedPest_def Z ▸ abs_coord_le_of_mem_boxCube hZ 2
  have hZ3 : |biopesticide Z| ≤ R := biopesticide_def Z ▸ abs_coord_le_of_mem_boxCube hZ 3
  have hY4 : |chemPesticide Y| ≤ R := chemPesticide_def Y ▸ abs_coord_le_of_mem_boxCube hY 4
  have hb00 := abs_mul_sub_mul_le hY0 hZ0 hD0 hD0 hR
  have hb01 := abs_mul_sub_mul_le hY0 hZ1 hD0 hD1 hR
  have hb02 := abs_mul_sub_mul_le hY0 hZ2 hD0 hD2 hR
  have hb13 := abs_mul_sub_mul_le hY1 hZ3 hD1 hD3 hR
  have hb41 := abs_mul_sub_mul_le hY4 hZ1 hD4 hD1 hR
  have hb42 := abs_mul_sub_mul_le hY4 hZ2 hD4 hD2 hR
  have hc0 : |crop (p.ipmDrift Y - p.ipmDrift Z)| ≤
      (|p.r| + |p.r / p.k| * (2 * R) + |p.α| * (2 * R) + |p.φ * p.α| * (2 * R)) * D := by
    rw [crop_sub, p.crop_ipmDrift, p.crop_ipmDrift,
      show p.r * crop Y * (1 - crop Y / p.k) - p.α * crop Y * susceptiblePest Y -
          p.φ * p.α * crop Y * infectedPest Y -
          (p.r * crop Z * (1 - crop Z / p.k) - p.α * crop Z * susceptiblePest Z -
            p.φ * p.α * crop Z * infectedPest Z) =
        p.r * (crop Y - crop Z) + (-(p.r / p.k)) * (crop Y * crop Y - crop Z * crop Z) +
          (-p.α) * (crop Y * susceptiblePest Y - crop Z * susceptiblePest Z) +
          (-(p.φ * p.α)) * (crop Y * infectedPest Y - crop Z * infectedPest Z) by ring]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    simp only [abs_mul, abs_neg]
    have h1 := mul_le_mul_of_nonneg_left hD0 (abs_nonneg p.r)
    have h2 := mul_le_mul_of_nonneg_left hb00 (abs_nonneg (p.r / p.k))
    have h3 := mul_le_mul_of_nonneg_left hb01 (abs_nonneg p.α)
    have h4 := mul_le_mul_of_nonneg_left hb02 (by positivity : 0 ≤ |p.φ| * |p.α|)
    linarith
  have hc1 : |susceptiblePest (p.ipmDrift Y - p.ipmDrift Z)| ≤
      (|p.c₁ * p.α| * (2 * R) + |p.lmb| * (2 * R) + |p.d| + |p.m₁| * (2 * R)) * D := by
    rw [susceptiblePest_sub, p.susceptiblePest_ipmDrift, p.susceptiblePest_ipmDrift,
      show p.c₁ * p.α * crop Y * susceptiblePest Y - p.lmb * susceptiblePest Y * biopesticide Y -
          p.d * susceptiblePest Y - p.m₁ * chemPesticide Y * susceptiblePest Y -
          (p.c₁ * p.α * crop Z * susceptiblePest Z - p.lmb * susceptiblePest Z * biopesticide Z -
            p.d * susceptiblePest Z - p.m₁ * chemPesticide Z * susceptiblePest Z) =
        (p.c₁ * p.α) * (crop Y * susceptiblePest Y - crop Z * susceptiblePest Z) +
          (-p.lmb) * (susceptiblePest Y * biopesticide Y - susceptiblePest Z * biopesticide Z) +
          (-p.d) * (susceptiblePest Y - susceptiblePest Z) +
          (-p.m₁) * (chemPesticide Y * susceptiblePest Y - chemPesticide Z * susceptiblePest Z)
        by ring]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    simp only [abs_mul, abs_neg]
    have h1 := mul_le_mul_of_nonneg_left hb01 (by positivity : 0 ≤ |p.c₁| * |p.α|)
    have h2 := mul_le_mul_of_nonneg_left hb13 (by positivity : 0 ≤ |p.lmb|)
    have h3 := mul_le_mul_of_nonneg_left hD1 (by positivity : 0 ≤ |p.d|)
    have h4 := mul_le_mul_of_nonneg_left hb41 (by positivity : 0 ≤ |p.m₁|)
    linarith
  have hc2 : |infectedPest (p.ipmDrift Y - p.ipmDrift Z)| ≤
      (|p.c₂ * p.φ * p.α| * (2 * R) + |p.lmb| * (2 * R) + |p.d + p.δ| + |p.m₂| * (2 * R)) * D := by
    rw [infectedPest_sub, p.infectedPest_ipmDrift, p.infectedPest_ipmDrift,
      show p.c₂ * p.φ * p.α * crop Y * infectedPest Y +
          p.lmb * susceptiblePest Y * biopesticide Y -
          (p.d + p.δ) * infectedPest Y - p.m₂ * chemPesticide Y * infectedPest Y -
          (p.c₂ * p.φ * p.α * crop Z * infectedPest Z +
            p.lmb * susceptiblePest Z * biopesticide Z -
            (p.d + p.δ) * infectedPest Z - p.m₂ * chemPesticide Z * infectedPest Z) =
        (p.c₂ * p.φ * p.α) * (crop Y * infectedPest Y - crop Z * infectedPest Z) +
          p.lmb * (susceptiblePest Y * biopesticide Y - susceptiblePest Z * biopesticide Z) +
          (-(p.d + p.δ)) * (infectedPest Y - infectedPest Z) +
          (-p.m₂) * (chemPesticide Y * infectedPest Y - chemPesticide Z * infectedPest Z) by ring]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    simp only [abs_mul, abs_neg]
    have h1 := mul_le_mul_of_nonneg_left hb02 (by positivity : 0 ≤ |p.c₂| * |p.φ| * |p.α|)
    have h2 := mul_le_mul_of_nonneg_left hb13 (by positivity : 0 ≤ |p.lmb|)
    have h3 := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ |p.d + p.δ|)
    have h4 := mul_le_mul_of_nonneg_left hb42 (by positivity : 0 ≤ |p.m₂|)
    linarith
  have hc3 : |biopesticide (p.ipmDrift Y - p.ipmDrift Z)| ≤
      (|p.θ * (p.d + p.δ)| + |p.γ|) * D := by
    rw [biopesticide_sub, p.biopesticide_ipmDrift, p.biopesticide_ipmDrift,
      show p.θ * (p.d + p.δ) * infectedPest Y - p.γ * biopesticide Y -
          (p.θ * (p.d + p.δ) * infectedPest Z - p.γ * biopesticide Z) =
        (p.θ * (p.d + p.δ)) * (infectedPest Y - infectedPest Z) +
          (-p.γ) * (biopesticide Y - biopesticide Z) by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_neg]
    have h1 := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ |p.θ| * |p.d + p.δ|)
    have h2 := mul_le_mul_of_nonneg_left hD3 (by positivity : 0 ≤ |p.γ|)
    linarith
  have hc4 : |chemPesticide (p.ipmDrift Y - p.ipmDrift Z)| ≤ |p.μ| * D := by
    rw [chemPesticide_sub, p.chemPesticide_ipmDrift, p.chemPesticide_ipmDrift,
      show -p.μ * chemPesticide Y - -p.μ * chemPesticide Z =
        (-p.μ) * (chemPesticide Y - chemPesticide Z) by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hD4 (abs_nonneg p.μ)
  refine (norm_state_le_sum_abs _).trans ?_
  dsimp [driftLipReal, D] at hc0 hc1 hc2 hc3 hc4 ⊢
  linarith

private noncomputable def clampedDrift (p : IPMParams) {R : ℝ} (hRR : -R ≤ R) (X : State) :
    State :=
  p.ipmDrift (ODE.clampCube hRR X)

private theorem lipschitzWith_clampedDrift (p : IPMParams) {R : ℝ} (hR : 0 ≤ R) (hRR : -R ≤ R) :
    LipschitzWith (driftLipReal p R).toNNReal (clampedDrift p hRR) := by
  refine LipschitzWith.of_dist_le_mul fun Y Z ↦ ?_
  rw [Real.coe_toNNReal _ (driftLipReal_nonneg p hR), dist_eq_norm, dist_eq_norm]
  refine (norm_ipmDrift_sub_le_of_mem_boxCube p hR (ODE.clampCube_mem_boxCube hRR Y)
    (ODE.clampCube_mem_boxCube hRR Z)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (driftLipReal_nonneg p hR)
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    (ODE.lipschitzWith_one_clampCube hRR).dist_le_mul Y Z

private theorem clampCube_mem_nonnegOrthant_of_mem {R : ℝ} (hR : 0 ≤ R) (hRR : -R ≤ R)
    {Y : State} (hY : Y ∈ ODE.nonnegOrthant (Fin 5)) :
    ODE.clampCube hRR Y ∈ ODE.nonnegOrthant (Fin 5) := by
  rw [ODE.mem_nonnegOrthant_iff] at hY ⊢
  intro i
  rw [ODE.clampCube_apply]
  rcases le_or_gt (Y i) R with hiR | hiR
  · rw [Set.projIcc_of_mem hRR ⟨by linarith [hY i], hiR⟩]; exact hY i
  · rw [Set.projIcc_of_right_le hRR hiR.le]; exact hR

private theorem clampCube_apply_le_of_nonneg {R : ℝ} (hRR : -R ≤ R)
    {Y : State} (hY : Y ∈ ODE.nonnegOrthant (Fin 5)) (i : Fin 5) :
    ODE.clampCube hRR Y i ≤ Y i := by
  have hYi : 0 ≤ Y i := ODE.mem_nonnegOrthant_iff.mp hY i
  rw [ODE.clampCube_apply]
  rcases le_or_gt (Y i) R with hiR | hiR
  · rw [Set.projIcc_of_mem hRR ⟨by linarith, hiR⟩]
  · rw [Set.projIcc_of_right_le hRR hiR.le]; exact hiR.le

private theorem ipmDrift_inward {p : IPMParams} (hp : p.HasStandingAssumptions)
    {Y : State} (hY : Y ∈ ODE.nonnegOrthant (Fin 5)) (i : Fin 5) (hYi : Y i = 0) :
    0 ≤ p.ipmDrift Y i := by
  rw [mem_nonnegOrthant_iff] at hY
  rcases hY with ⟨_, h1, h2, h3, _⟩
  fin_cases i
  · change 0 ≤ crop (p.ipmDrift Y)
    have hc : crop Y = 0 := hYi
    simp [p.crop_ipmDrift, hc]
  · change 0 ≤ susceptiblePest (p.ipmDrift Y)
    have hs : susceptiblePest Y = 0 := hYi
    simp [p.susceptiblePest_ipmDrift, hs]
  · change 0 ≤ infectedPest (p.ipmDrift Y)
    have hz : infectedPest Y = 0 := hYi
    simp only [p.infectedPest_ipmDrift, hz, mul_zero, zero_add, sub_zero]
    exact mul_nonneg (mul_nonneg hp.lmb_nonneg h1) h3
  · change 0 ≤ biopesticide (p.ipmDrift Y)
    have hv : biopesticide Y = 0 := hYi
    simp only [p.biopesticide_ipmDrift, hv, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg hp.θ_nonneg hp.d_add_δ_nonneg) h2
  · change 0 ≤ chemPesticide (p.ipmDrift Y)
    have hch : chemPesticide Y = 0 := hYi
    simp [p.chemPesticide_ipmDrift, hch]

private theorem clampedDrift_inward {p : IPMParams} (hp : p.HasStandingAssumptions) {R : ℝ}
    (hR : 0 ≤ R) (hRR : -R ≤ R) {Y : State} (hY : Y ∈ ODE.nonnegOrthant (Fin 5))
    (i : Fin 5) (hYi : Y i = 0) : 0 ≤ clampedDrift p hRR Y i := by
  have hclamp_nn : ODE.clampCube hRR Y ∈ ODE.nonnegOrthant (Fin 5) :=
    clampCube_mem_nonnegOrthant_of_mem hR hRR hY
  have hclamp_zero : ODE.clampCube hRR Y i = 0 := by
    rw [ODE.clampCube_apply, hYi, Set.projIcc_of_mem hRR ⟨by linarith, hR⟩]
  exact ipmDrift_inward hp hclamp_nn i hclamp_zero

private theorem mem_boxCube_of_norm_le {R : ℝ} {X : State} (hX : ‖X‖ ≤ R) :
    X ∈ ODE.boxCube (Fin 5) (-R) R := by
  rw [ODE.mem_boxCube_iff]
  intro i
  exact abs_le.mp ((Real.norm_eq_abs (X i) ▸ PiLp.norm_apply_le X i).trans hX)

namespace IPMParams

/-- Any two continuous curves on `[a, b]` solving the smooth autonomous ODE `u' = ipmDrift u` on
`(a, b)` from the same initial state at `a` agree throughout `[a, b]`. -/
theorem eqOn_Icc_of_sol (p : IPMParams) {a b : ℝ} {u₁ u₂ : ℝ → State}
    (hu₁_cont : ContinuousOn u₁ (Icc a b)) (hu₂_cont : ContinuousOn u₂ (Icc a b))
    (hinit : u₁ a = u₂ a)
    (hu₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt u₁ (p.ipmDrift (u₁ t)) t)
    (hu₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt u₂ (p.ipmDrift (u₂ t)) t) :
    EqOn u₁ u₂ (Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₁_cont
    obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₂_cont
    let R : ℝ := max (max R₁ R₂) 0
    have hR : 0 ≤ R := le_max_right _ _
    have hRR : -R ≤ R := by linarith
    have hu₁_box : ∀ t ∈ Icc a b, u₁ t ∈ ODE.boxCube (Fin 5) (-R) R := fun t ht ↦
      mem_boxCube_of_norm_le ((hR₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hu₂_box : ∀ t ∈ Icc a b, u₂ t ∈ ODE.boxCube (Fin 5) (-R) R := fun t ht ↦
      mem_boxCube_of_norm_le ((hR₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _)))
    have hlip := lipschitzWith_clampedDrift p hR hRR
    obtain ⟨w, -, -, -, -, -, hw_uniq⟩ := ODE.existsUnique_sol_on_Icc_of_lipschitz
      (v := fun _ X ↦ clampedDrift p hRR X) hab (fun _ ↦ continuousOn_const)
      (fun _ _ ↦ hlip) (u₁ a)
    have h₁w : EqOn u₁ w (Icc a b) := hw_uniq u₁ hu₁_cont rfl fun t ht ↦ by
      dsimp [clampedDrift]
      rw [ODE.clampCube_eq_self hRR (hu₁_box t (Ioo_subset_Icc_self ht))]
      exact hu₁_deriv t ht
    have h₂w : EqOn u₂ w (Icc a b) := hw_uniq u₂ hu₂_cont hinit.symm fun t ht ↦ by
      dsimp [clampedDrift]
      rw [ODE.clampCube_eq_self hRR (hu₂_box t (Ioo_subset_Icc_self ht))]
      exact hu₂_deriv t ht
    exact fun t ht ↦ (h₁w ht).trans (h₂w ht).symm
  · intro t ht; exact False.elim (hab (ht.1.trans ht.2))

/-- On any compact interval `[a, b]` (`a ≤ b`), every initial state `Y₀ ∈ ODE.nonnegOrthant (Fin 5)`
admits a global continuous trajectory staying in `ODE.nonnegOrthant (Fin 5)` and solving
`u' = ipmDrift u` on `[a, b]`. -/
theorem exists_sol_on_Icc_of_mem_nonnegOrthant {p : IPMParams} (hp : p.HasStandingAssumptions)
    {a b : ℝ} (hab : a ≤ b) {Y₀ : State} (hY₀ : Y₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ u : ℝ → State, ContinuousOn u (Icc a b) ∧ u a = Y₀ ∧
      (∀ t ∈ Icc a b, u t ∈ ODE.nonnegOrthant (Fin 5)) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt u (p.ipmDrift (u t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt u (p.ipmDrift (u t)) t) := by
  have hY₀_coord := mem_nonnegOrthant_iff.mp hY₀
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  let B₀ : ℝ := crop Y₀ + p.r * p.k / 4 * (b - a)
  have hB₀ : 0 ≤ B₀ := by
    dsimp [B₀]; have := hp.r_pos; have := hp.k_pos; have := hY₀_coord.1; positivity
  let B₁ : ℝ := susceptiblePest Y₀ * Real.exp ((p.c₁ * p.α * B₀) * (b - a))
  have hB₁ : 0 ≤ B₁ := mul_nonneg hY₀_coord.2.1 (Real.exp_pos _).le
  let K₂₃ : ℝ := p.c₂ * p.φ * p.α * B₀ + p.lmb * B₁ + p.θ * (p.d + p.δ)
  have hK₂₃ : 0 ≤ K₂₃ := by
    dsimp [K₂₃]
    have := hp.c₂_nonneg; have := hp.φ_nonneg; have := hp.α_nonneg; have := hp.lmb_nonneg
    have := hp.θ_nonneg; have := hp.d_add_δ_nonneg
    positivity
  let B₂₃ : ℝ := (infectedPest Y₀ + biopesticide Y₀) * Real.exp (K₂₃ * (b - a))
  have hB₂₃ : 0 ≤ B₂₃ :=
    mul_nonneg (add_nonneg hY₀_coord.2.2.1 hY₀_coord.2.2.2.1) (Real.exp_pos _).le
  let B₄ : ℝ := chemPesticide Y₀
  have hB₄ : 0 ≤ B₄ := hY₀_coord.2.2.2.2
  let R : ℝ := B₀ + B₁ + B₂₃ + B₄ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRR : -R ≤ R := by linarith
  have hlip := lipschitzWith_clampedDrift p hR hRR
  obtain ⟨u, hu_cont, hua, hu_dIcc, hu_dIoo, -, -⟩ := ODE.existsUnique_sol_on_Icc_of_lipschitz
    (v := fun _ X ↦ clampedDrift p hRR X) hab (fun _ ↦ continuousOn_const) (fun _ _ ↦ hlip) Y₀
  have hu_nn : ∀ t ∈ Icc a b, u t ∈ ODE.nonnegOrthant (Fin 5) :=
    ODE.mem_nonnegOrthant_of_inward hu_cont hu_dIoo (hua ▸ hY₀)
      (fun _ _ Y Z ↦ by
        simpa [Real.coe_toNNReal _ (driftLipReal_nonneg p hR)] using hlip.norm_sub_le Y Z)
      (fun _ _ Y hY i hYi ↦ clampedDrift_inward hp hR hRR hY i hYi)
  -- Step 1: a priori bound `crop (u t) ≤ B₀`
  have hu0_le : ∀ t ∈ Icc a b, crop (u t) ≤ B₀ := by
    let g₀ : ℝ → ℝ := fun t ↦ crop (u t) - p.r * p.k / 4 * (t - a)
    have hg₀_cont : ContinuousOn g₀ (Icc a b) :=
      (continuous_crop.comp_continuousOn hu_cont).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hg₀_anti : AntitoneOn g₀ (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s ↦ crop (clampedDrift p hRR (u s)) - p.r * p.k / 4)
        (convex_Icc a b) hg₀_cont ?_ ?_
      · intro s hs; rw [interior_Icc] at hs
        have hd0 := (hasDerivAt_state_iff.mp (hu_dIoo s hs)).1
        have hlin : HasDerivAt (fun t ↦ p.r * p.k / 4 * (t - a)) (p.r * p.k / 4) s := by
          simpa using ((hasDerivAt_id s).sub_const a).const_mul (p.r * p.k / 4)
        exact (hd0.sub hlin).hasDerivWithinAt
      · intro s hs; rw [interior_Icc] at hs
        let ū := ODE.clampCube hRR (u s)
        have hū_nn := mem_nonnegOrthant_iff.mp (clampCube_mem_nonnegOrthant_of_mem hR hRR
          (hu_nn s (Ioo_subset_Icc_self hs)))
        change crop (p.ipmDrift ū) - p.r * p.k / 4 ≤ 0
        rw [crop_ipmDrift]
        have hquad : p.r * crop ū * (1 - crop ū / p.k) ≤ p.r * p.k / 4 := by
          have hsq : 0 ≤ p.r / p.k * (crop ū - p.k / 2) ^ 2 :=
            mul_nonneg (div_pos hp.r_pos hp.k_pos).le (sq_nonneg _)
          have hid : p.r * p.k / 4 - p.r * crop ū * (1 - crop ū / p.k) =
              p.r / p.k * (crop ū - p.k / 2) ^ 2 := by field_simp [hp.k_ne_zero]; ring
          linarith
        have hsub1 : 0 ≤ p.α * crop ū * susceptiblePest ū :=
          mul_nonneg (mul_nonneg hp.α_nonneg hū_nn.1) hū_nn.2.1
        have hsub2 : 0 ≤ p.φ * p.α * crop ū * infectedPest ū :=
          mul_nonneg (mul_nonneg (mul_nonneg hp.φ_nonneg hp.α_nonneg) hū_nn.1) hū_nn.2.2.1
        linarith
    intro t ht
    have hle := hg₀_anti ⟨le_rfl, hab⟩ ht ht.1
    dsimp [g₀] at hle; rw [hua, sub_self, mul_zero, sub_zero] at hle
    have hstep : p.r * p.k / 4 * (t - a) ≤ p.r * p.k / 4 * (b - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a)
        (by have := hp.r_pos; have := hp.k_pos; positivity)
    dsimp [B₀]; linarith
  -- Step 2: a priori bound `chemPesticide (u t) ≤ B₄`
  have hu4_le : ∀ t ∈ Icc a b, chemPesticide (u t) ≤ B₄ := by
    have hg₄_anti : AntitoneOn (fun t ↦ chemPesticide (u t)) (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s ↦ chemPesticide (clampedDrift p hRR (u s)))
        (convex_Icc a b) (continuous_chemPesticide.comp_continuousOn hu_cont) ?_ ?_
      · intro s hs; rw [interior_Icc] at hs
        exact (hasDerivAt_state_iff.mp (hu_dIoo s hs)).2.2.2.2.hasDerivWithinAt
      · intro s hs; rw [interior_Icc] at hs
        let ū := ODE.clampCube hRR (u s)
        have hū_nn := mem_nonnegOrthant_iff.mp (clampCube_mem_nonnegOrthant_of_mem hR hRR
          (hu_nn s (Ioo_subset_Icc_self hs)))
        change chemPesticide (p.ipmDrift ū) ≤ 0
        rw [chemPesticide_ipmDrift]
        nlinarith [hp.μ_pos, hū_nn.2.2.2.2]
    intro t ht
    simpa [hua, B₄] using hg₄_anti ⟨le_rfl, hab⟩ ht ht.1
  -- Step 3: a priori Grönwall bound `susceptiblePest (u t) ≤ B₁`
  have hu1_le : ∀ t ∈ Icc a b, susceptiblePest (u t) ≤ B₁ := by
    intro t ht
    have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1
      (continuous_susceptiblePest.comp_continuousOn (hu_cont.mono (Icc_subset_Icc_right ht.2)))
      continuousOn_const intervalIntegrable_const
      (fun s hs ↦ (hasDerivAt_state_iff.mp (hu_dIoo s ⟨hs.1, hs.2.trans_le ht.2⟩)).2.1)
      (q := fun _ ↦ p.c₁ * p.α * B₀) ?_
    · dsimp only [Function.comp_apply] at hcmp
      rw [hua, intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a)] at hcmp
      refine hcmp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hY₀_coord.2.1)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a)
        (mul_nonneg (mul_nonneg hp.c₁_nonneg hp.α_nonneg) hB₀)
    · intro s hs
      have hsIcc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      let ū := ODE.clampCube hRR (u s)
      have hū_nn := mem_nonnegOrthant_iff.mp
        (clampCube_mem_nonnegOrthant_of_mem hR hRR (hu_nn s hsIcc))
      have hū0_le : crop ū ≤ B₀ :=
        (clampCube_apply_le_of_nonneg hRR (hu_nn s hsIcc) 0).trans (hu0_le s hsIcc)
      have hū1_le : susceptiblePest ū ≤ susceptiblePest (u s) :=
        clampCube_apply_le_of_nonneg hRR (hu_nn s hsIcc) 1
      change susceptiblePest (p.ipmDrift ū) ≤ (p.c₁ * p.α * B₀) * susceptiblePest (u s)
      rw [susceptiblePest_ipmDrift]
      have h1 : p.c₁ * p.α * crop ū * susceptiblePest ū ≤
          (p.c₁ * p.α * B₀) * susceptiblePest (u s) := by
        calc p.c₁ * p.α * crop ū * susceptiblePest ū
          _ ≤ p.c₁ * p.α * B₀ * susceptiblePest ū :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hū0_le (mul_nonneg hp.c₁_nonneg hp.α_nonneg)) hū_nn.2.1
          _ ≤ (p.c₁ * p.α * B₀) * susceptiblePest (u s) :=
              mul_le_mul_of_nonneg_left hū1_le
                (mul_nonneg (mul_nonneg hp.c₁_nonneg hp.α_nonneg) hB₀)
      have h2 : 0 ≤ p.lmb * susceptiblePest ū * biopesticide ū :=
        mul_nonneg (mul_nonneg hp.lmb_nonneg hū_nn.2.1) hū_nn.2.2.2.1
      have h3 : 0 ≤ p.d * susceptiblePest ū := mul_nonneg hp.d_nonneg hū_nn.2.1
      have h4 : 0 ≤ p.m₁ * chemPesticide ū * susceptiblePest ū :=
        mul_nonneg (mul_nonneg hp.m₁_nonneg hū_nn.2.2.2.2) hū_nn.2.1
      linarith
  -- Step 4: a priori Grönwall bound `infectedPest (u t) + biopesticide (u t) ≤ B₂₃`
  have hu23_le : ∀ t ∈ Icc a b, infectedPest (u t) + biopesticide (u t) ≤ B₂₃ := by
    intro t ht
    have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1
      ((continuous_infectedPest.comp_continuousOn (hu_cont.mono (Icc_subset_Icc_right ht.2))).add
        (continuous_biopesticide.comp_continuousOn (hu_cont.mono (Icc_subset_Icc_right ht.2))))
      continuousOn_const intervalIntegrable_const
      (fun s hs ↦ by
        have hd := hasDerivAt_state_iff.mp (hu_dIoo s ⟨hs.1, hs.2.trans_le ht.2⟩)
        exact hd.2.2.1.add hd.2.2.2.1)
      (q := fun _ ↦ K₂₃) ?_
    · dsimp only [Pi.add_apply, Function.comp_apply] at hcmp
      rw [hua, intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a)] at hcmp
      refine hcmp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (add_nonneg hY₀_coord.2.2.1 hY₀_coord.2.2.2.1))
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK₂₃
    · intro s hs
      have hsIcc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      let ū := ODE.clampCube hRR (u s)
      have hū_nn := mem_nonnegOrthant_iff.mp
        (clampCube_mem_nonnegOrthant_of_mem hR hRR (hu_nn s hsIcc))
      have hū0_le : crop ū ≤ B₀ :=
        (clampCube_apply_le_of_nonneg hRR (hu_nn s hsIcc) 0).trans (hu0_le s hsIcc)
      have hū1_le : susceptiblePest ū ≤ B₁ :=
        (clampCube_apply_le_of_nonneg hRR (hu_nn s hsIcc) 1).trans (hu1_le s hsIcc)
      have hū2_le : infectedPest ū ≤ infectedPest (u s) :=
        clampCube_apply_le_of_nonneg hRR (hu_nn s hsIcc) 2
      have hū3_le : biopesticide ū ≤ biopesticide (u s) :=
        clampCube_apply_le_of_nonneg hRR (hu_nn s hsIcc) 3
      change infectedPest (p.ipmDrift ū) + biopesticide (p.ipmDrift ū) ≤
        K₂₃ * (infectedPest (u s) + biopesticide (u s))
      rw [infectedPest_ipmDrift, biopesticide_ipmDrift]
      have ht1 : p.c₂ * p.φ * p.α * crop ū * infectedPest ū ≤
          (p.c₂ * p.φ * p.α * B₀) * infectedPest ū :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hū0_le
            (mul_nonneg (mul_nonneg hp.c₂_nonneg hp.φ_nonneg) hp.α_nonneg)) hū_nn.2.2.1
      have ht2 : p.lmb * susceptiblePest ū * biopesticide ū ≤ (p.lmb * B₁) * biopesticide ū :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hū1_le hp.lmb_nonneg) hū_nn.2.2.2.1
      have ht3 : 0 ≤ (p.d + p.δ) * infectedPest ū := mul_nonneg hp.d_add_δ_nonneg hū_nn.2.2.1
      have ht4 : 0 ≤ p.m₂ * chemPesticide ū * infectedPest ū :=
        mul_nonneg (mul_nonneg hp.m₂_nonneg hū_nn.2.2.2.2) hū_nn.2.2.1
      have ht5 : 0 ≤ p.γ * biopesticide ū := mul_nonneg hp.γ_nonneg hū_nn.2.2.2.1
      have hK_step : (p.c₂ * p.φ * p.α * B₀ + p.θ * (p.d + p.δ)) * infectedPest ū +
          (p.lmb * B₁) * biopesticide ū ≤ K₂₃ * (infectedPest (u s) + biopesticide (u s)) := by
        have hK_z : p.c₂ * p.φ * p.α * B₀ + p.θ * (p.d + p.δ) ≤ K₂₃ := by
          dsimp [K₂₃]; linarith [mul_nonneg hp.lmb_nonneg hB₁]
        have hK_v : p.lmb * B₁ ≤ K₂₃ := by
          dsimp [K₂₃]
          have := mul_nonneg (mul_nonneg (mul_nonneg hp.c₂_nonneg hp.φ_nonneg) hp.α_nonneg) hB₀
          have := mul_nonneg hp.θ_nonneg hp.d_add_δ_nonneg
          linarith
        calc (p.c₂ * p.φ * p.α * B₀ + p.θ * (p.d + p.δ)) * infectedPest ū +
            (p.lmb * B₁) * biopesticide ū
          _ ≤ K₂₃ * infectedPest ū + K₂₃ * biopesticide ū :=
              add_le_add (mul_le_mul_of_nonneg_right hK_z hū_nn.2.2.1)
                (mul_le_mul_of_nonneg_right hK_v hū_nn.2.2.2.1)
          _ ≤ K₂₃ * infectedPest (u s) + K₂₃ * biopesticide (u s) :=
              add_le_add (mul_le_mul_of_nonneg_left hū2_le hK₂₃)
                (mul_le_mul_of_nonneg_left hū3_le hK₂₃)
          _ = K₂₃ * (infectedPest (u s) + biopesticide (u s)) := by ring
      linarith
  -- Step 5: `u t ∈ ODE.boxCube (Fin 5) (-R) R` on `[a, b]`, so `clampCube` is the identity
  have hu_box : ∀ t ∈ Icc a b, u t ∈ ODE.boxCube (Fin 5) (-R) R := by
    intro t ht
    have hnn := mem_nonnegOrthant_iff.mp (hu_nn t ht)
    rw [ODE.mem_boxCube_iff]
    intro i
    fin_cases i
    · change -R ≤ crop (u t) ∧ crop (u t) ≤ R
      exact ⟨by linarith [hnn.1], (hu0_le t ht).trans (by dsimp [R]; linarith)⟩
    · change -R ≤ susceptiblePest (u t) ∧ susceptiblePest (u t) ≤ R
      exact ⟨by linarith [hnn.2.1], (hu1_le t ht).trans (by dsimp [R]; linarith)⟩
    · change -R ≤ infectedPest (u t) ∧ infectedPest (u t) ≤ R
      exact ⟨by linarith [hnn.2.2.1],
        (by linarith [hu23_le t ht, hnn.2.2.2.1] : infectedPest (u t) ≤ B₂₃).trans
          (by dsimp [R]; linarith)⟩
    · change -R ≤ biopesticide (u t) ∧ biopesticide (u t) ≤ R
      exact ⟨by linarith [hnn.2.2.2.1],
        (by linarith [hu23_le t ht, hnn.2.2.1] : biopesticide (u t) ≤ B₂₃).trans
          (by dsimp [R]; linarith)⟩
    · change -R ≤ chemPesticide (u t) ∧ chemPesticide (u t) ≤ R
      exact ⟨by linarith [hnn.2.2.2.2], (hu4_le t ht).trans (by dsimp [R]; linarith)⟩
  have hclamp_eq : ∀ t ∈ Icc a b, clampedDrift p hRR (u t) = p.ipmDrift (u t) := fun t ht ↦ by
    dsimp [clampedDrift]; rw [ODE.clampCube_eq_self hRR (hu_box t ht)]
  exact ⟨u, hu_cont, hua, hu_nn, fun t ht ↦ hclamp_eq t ht ▸ hu_dIcc t ht,
    fun t ht ↦ hclamp_eq t (Ioo_subset_Icc_self ht) ▸ hu_dIoo t ht⟩

/-! ## 2. Forward Invariance of the Nonnegative Orthant -/

namespace IsSolutionFrom

/-- On every compact inter-impulse slice `[impulseTime k, impulseTime (k + 1)]`, `sliceCurve`
remains in `ODE.nonnegOrthant (Fin 5)` whenever `X₀ ∈ ODE.nonnegOrthant (Fin 5)`. -/
theorem sliceCurve_mem_nonnegOrthant {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) :
    ∀ k : ℕ, ∀ t ∈ Icc (p.impulseTime k) (p.impulseTime (k + 1)),
      p.sliceCurve X₀ X k t ∈ ODE.nonnegOrthant (Fin 5) := by
  intro k
  induction k with
  | zero =>
    let a := p.impulseTime 0
    have hc_cont := hX.continuousOn_sliceCurve hp 0
    obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
    let R : ℝ := max R₀ 0
    have hR : 0 ≤ R := le_max_right _ _
    have hRR : -R ≤ R := by linarith
    have hlip := lipschitzWith_clampedDrift p hR hRR
    refine ODE.mem_nonnegOrthant_of_inward (v := fun _ Y ↦ clampedDrift p hRR Y) hc_cont ?_ ?_
      (fun _ _ Y Z ↦ by
        simpa [Real.coe_toNNReal _ (driftLipReal_nonneg p hR)] using hlip.norm_sub_le Y Z)
      (fun _ _ Y hY i hYi ↦ clampedDrift_inward hp hR hRR hY i hYi)
    · intro t ht
      have hbox : p.sliceCurve X₀ X 0 t ∈ ODE.boxCube (Fin 5) (-R) R :=
        mem_boxCube_of_norm_le ((hR₀ t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
      dsimp [clampedDrift]; rw [ODE.clampCube_eq_self hRR hbox]
      exact hX.hasDerivAt_sliceCurve hp 0 ht
    · simpa [a] using hX₀
  | succ k ih =>
    let a := p.impulseTime (k + 1)
    have hk_lt : p.impulseTime k < a := p.strictMono_impulseTime hp (Nat.lt_succ_self k)
    have hXa_nn : X a ∈ ODE.nonnegOrthant (Fin 5) := by
      have hmem := ih a ⟨hk_lt.le, le_rfl⟩
      rwa [p.sliceCurve_eq_of_ne X₀ X k hk_lt.ne'] at hmem
    have hca_nn : p.sliceCurve X₀ X (k + 1) a ∈ ODE.nonnegOrthant (Fin 5) := by
      rw [p.sliceCurve_left X₀ X (k + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact add_mem_nonnegOrthant hXa_nn (p.impulseJump_mem_nonnegOrthant hp a)
    have hc_cont := hX.continuousOn_sliceCurve hp (k + 1)
    obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
    let R : ℝ := max R₀ 0
    have hR : 0 ≤ R := le_max_right _ _
    have hRR : -R ≤ R := by linarith
    have hlip := lipschitzWith_clampedDrift p hR hRR
    refine ODE.mem_nonnegOrthant_of_inward (v := fun _ Y ↦ clampedDrift p hRR Y) hc_cont ?_ hca_nn
      (fun _ _ Y Z ↦ by
        simpa [Real.coe_toNNReal _ (driftLipReal_nonneg p hR)] using hlip.norm_sub_le Y Z)
      (fun _ _ Y hY i hYi ↦ clampedDrift_inward hp hR hRR hY i hYi)
    intro t ht
    have hbox : p.sliceCurve X₀ X (k + 1) t ∈ ODE.boxCube (Fin 5) (-R) R :=
      mem_boxCube_of_norm_le ((hR₀ t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
    dsimp [clampedDrift]; rw [ODE.clampCube_eq_self hRR hbox]
    exact hX.hasDerivAt_sliceCurve hp (k + 1) ht

/-- Forward invariance of the nonnegative orthant on `(0, ∞)`: any trajectory of the
double-impulsive IPM model with initial right-limit `X₀ ∈ ODE.nonnegOrthant (Fin 5)` remains in
`ODE.nonnegOrthant (Fin 5)` for all `t > 0`. -/
theorem mem_nonnegOrthant {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    X t ∈ ODE.nonnegOrthant (Fin 5) := by
  obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
  rw [← p.sliceCurve_eq_of_mem_Ioc X₀ X k hk]
  exact hX.sliceCurve_mem_nonnegOrthant hp hX₀ k t ⟨hk.1.le, hk.2⟩

/-- Initial nonnegativity `X₀ ∈ ODE.nonnegOrthant (Fin 5)` is equivalent to trajectory
nonnegativity on all of `(0, ∞)`. -/
theorem mem_nonnegOrthant_iff_forall_pos {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) :
    X₀ ∈ ODE.nonnegOrthant (Fin 5) ↔ ∀ t > 0, X t ∈ ODE.nonnegOrthant (Fin 5) :=
  ⟨fun hX₀ _ ht ↦ hX.mem_nonnegOrthant hp hX₀ ht, fun hall ↦
    (ODE.isClosed_nonnegOrthant (Fin 5)).mem_of_tendsto hX.tendsto_zero_right
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hall t ht)⟩

/-- Under standing assumptions and `X₀ ∈ ODE.nonnegOrthant (Fin 5)`, any solution `X` satisfies
`0 ≤ crop (X t)` for all `t > 0`. -/
theorem crop_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) : 0 ≤ crop (X t) :=
  (mem_nonnegOrthant_iff.mp (hX.mem_nonnegOrthant hp hX₀ ht)).1

/-- Under standing assumptions and `X₀ ∈ ODE.nonnegOrthant (Fin 5)`, any solution `X` satisfies
`0 ≤ susceptiblePest (X t)` for all `t > 0`. -/
theorem susceptiblePest_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) : 0 ≤ susceptiblePest (X t) :=
  (mem_nonnegOrthant_iff.mp (hX.mem_nonnegOrthant hp hX₀ ht)).2.1

/-- Under standing assumptions and `X₀ ∈ ODE.nonnegOrthant (Fin 5)`, any solution `X` satisfies
`0 ≤ infectedPest (X t)` for all `t > 0`. -/
theorem infectedPest_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) : 0 ≤ infectedPest (X t) :=
  (mem_nonnegOrthant_iff.mp (hX.mem_nonnegOrthant hp hX₀ ht)).2.2.1

/-- Under standing assumptions and `X₀ ∈ ODE.nonnegOrthant (Fin 5)`, any solution `X` satisfies
`0 ≤ biopesticide (X t)` for all `t > 0`. -/
theorem biopesticide_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) : 0 ≤ biopesticide (X t) :=
  (mem_nonnegOrthant_iff.mp (hX.mem_nonnegOrthant hp hX₀ ht)).2.2.2.1

/-- Under standing assumptions and `X₀ ∈ ODE.nonnegOrthant (Fin 5)`, any solution `X` satisfies
`0 ≤ chemPesticide (X t)` for all `t > 0`. -/
theorem chemPesticide_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) : 0 ≤ chemPesticide (X t) :=
  (mem_nonnegOrthant_iff.mp (hX.mem_nonnegOrthant hp hX₀ ht)).2.2.2.2

end IsSolutionFrom

namespace IsSolution

/-- Forward invariance of `ODE.nonnegOrthant (Fin 5)` for `IsSolution` given a nonnegative
right-limit at `0`. -/
theorem mem_nonnegOrthant {p : IPMParams} (hp : p.HasStandingAssumptions) {X₀ : State}
    {X : ℝ → State} (hX : p.IsSolution X) (h0 : Tendsto X (𝓝[>] 0) (𝓝 X₀))
    (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {t : ℝ} (ht : 0 < t) :
    X t ∈ ODE.nonnegOrthant (Fin 5) := by
  obtain ⟨X₀', hX'⟩ := p.isSolution_iff.mp hX
  have heq : X₀' = X₀ := tendsto_nhds_unique hX'.tendsto_zero_right h0
  exact hX'.mem_nonnegOrthant hp (heq ▸ hX₀) ht

end IsSolution

/-! ## 3. Integrating-Factor Identities, Boundary Invariance, and Crop Upper Bounds -/

private theorem eq_mul_exp_integral_of_hasDerivAt_mul {a b : ℝ} (hab : a ≤ b) {f q : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hq : ContinuousOn q (Ioo a b))
    (hqInt : IntervalIntegrable q volume a b)
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (q t * f t) t) :
    f b = f a * Real.exp (∫ t in a..b, q t) := by
  refine le_antisymm
    (TauCeti.le_mul_exp_integral_of_deriv_le_mul hab hf hq hqInt hf' (fun _ _ ↦ le_rfl)) ?_
  have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hab hf
    (q := fun t ↦ -q t) hq.neg hqInt.neg hf' fun t _ ↦ by linarith
  simpa only [intervalIntegral.integral_neg, neg_neg] using hlow

namespace IsSolutionFrom

private noncomputable def extendZeroState (X₀ : State) (X : ℝ → State) (s : ℝ) : State :=
  if s = 0 then X₀ else X s

private theorem continuousOn_proj_extendZeroState {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {proj : State → ℝ} (hproj : Continuous proj)
    (hcont_pos : ∀ s > 0, ContinuousAt (fun r ↦ proj (X r)) s) (t : ℝ) :
    ContinuousOn (fun s ↦ proj (extendZeroState X₀ X s)) (Icc 0 t) := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
    have hev : (fun r ↦ proj (extendZeroState X₀ X r)) =ᶠ[𝓝[>] 0] fun r ↦ proj (X r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp [extendZeroState, hr.ne']
    change Tendsto (fun r ↦ proj (extendZeroState X₀ X r)) (𝓝[>] 0)
      (𝓝 (proj (extendZeroState X₀ X 0)))
    simp only [extendZeroState, ↓reduceIte]
    exact ((hproj.tendsto X₀).comp hX.tendsto_zero_right).congr' hev.symm
  · have hev : (fun r ↦ proj (extendZeroState X₀ X r)) =ᶠ[𝓝 s] fun r ↦ proj (X r) := by
      filter_upwards [Ioi_mem_nhds hs_pos] with r (hr : 0 < r)
      simp [extendZeroState, hr.ne']
    exact ((hcont_pos s hs_pos).congr hev.symm).continuousWithinAt

/-- Exact exponential integral formula for `crop (X t)` on `(0, ∞)`. -/
theorem crop_eq_mul_exp {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    crop (X t) = crop X₀ * Real.exp (∫ s in 0..t,
      (p.r * (1 - crop (X s) / p.k) - p.α * susceptiblePest (X s) -
        p.φ * p.α * infectedPest (X s))) := by
  let f : ℝ → ℝ := fun s ↦ crop (extendZeroState X₀ X s)
  let q : ℝ → ℝ := fun s ↦
    p.r * (1 - crop (extendZeroState X₀ X s) / p.k) -
      p.α * susceptiblePest (extendZeroState X₀ X s) -
      p.φ * p.α * infectedPest (extendZeroState X₀ X s)
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    continuousOn_proj_extendZeroState hX continuous_crop (fun _ ↦ hX.continuousAt_crop) t
  have hy_cont : ContinuousOn (fun s ↦ susceptiblePest (extendZeroState X₀ X s)) (Icc 0 t) :=
    continuousOn_proj_extendZeroState hX continuous_susceptiblePest
      (fun _ ↦ hX.continuousAt_susceptiblePest) t
  have hz_cont : ContinuousOn (fun s ↦ infectedPest (extendZeroState X₀ X s)) (Icc 0 t) :=
    continuousOn_proj_extendZeroState hX continuous_infectedPest
      (fun _ ↦ hX.continuousAt_infectedPest) t
  have hq_cont : ContinuousOn q (Icc 0 t) := by
    dsimp [q]
    exact ((continuousOn_const.mul (continuousOn_const.sub (hf_cont.div_const p.k))).sub
      (continuousOn_const.mul hy_cont)).sub (continuousOn_const.mul hz_cont)
  have hq_int : IntervalIntegrable q volume 0 t :=
    (uIcc_of_le ht.le ▸ hq_cont).intervalIntegrable
  have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f (q s * f s) s := by
    intro s hs
    have hev : f =ᶠ[𝓝 s] fun r ↦ crop (X r) := by
      filter_upwards [Ioi_mem_nhds hs.1] with r (hr : 0 < r)
      simp [f, extendZeroState, hr.ne']
    have hd := (hX.hasDerivAt_crop hs.1).congr_of_eventuallyEq hev
    convert hd using 1
    simp only [f, q, extendZeroState, hs.1.ne', ↓reduceIte, crop_ipmDrift]
    ring
  have hident := eq_mul_exp_integral_of_hasDerivAt_mul ht.le hf_cont
    (hq_cont.mono Ioo_subset_Icc_self) hq_int hf_deriv
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
      q s = p.r * (1 - crop (X s) / p.k) - p.α * susceptiblePest (X s) -
        p.φ * p.α * infectedPest (X s) := by
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le ht.le] at hs
    simp [q, extendZeroState, hs.1.ne']
  rw [intervalIntegral.integral_congr_ae hae] at hident
  simpa [f, extendZeroState, ht.ne'] using hident

/-- Strict positivity of `crop` on `(0, ∞)` whenever `0 < crop X₀`. -/
theorem crop_pos_of_pos {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) (hx₀ : 0 < crop X₀) {t : ℝ} (ht : 0 < t) :
    0 < crop (X t) := by
  rw [hX.crop_eq_mul_exp ht]
  exact mul_pos hx₀ (Real.exp_pos _)

/-- Zero-boundary invariance of `crop` on `(0, ∞)` whenever `crop X₀ = 0`. -/
theorem crop_eq_zero_of_eq_zero {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) (hx₀ : crop X₀ = 0) {t : ℝ} (ht : 0 < t) :
    crop (X t) = 0 := by
  rw [hX.crop_eq_mul_exp ht, hx₀, zero_mul]

private def susceptiblePestRate (p : IPMParams) (Y : State) : ℝ :=
  p.c₁ * p.α * crop Y - p.lmb * biopesticide Y - p.d - p.m₁ * chemPesticide Y

/-- Exact exponential integral formula for `susceptiblePest` along each inter-impulse slice
`[impulseTime k, impulseTime (k + 1)]`. -/
theorem susceptiblePest_sliceCurve_eq_mul_exp {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc (p.impulseTime k) (p.impulseTime (k + 1))) :
    susceptiblePest (p.sliceCurve X₀ X k t) =
      susceptiblePest (p.sliceCurve X₀ X k (p.impulseTime k)) *
        Real.exp (∫ s in p.impulseTime k..t,
          (p.c₁ * p.α * crop (p.sliceCurve X₀ X k s) -
            p.lmb * biopesticide (p.sliceCurve X₀ X k s) - p.d -
            p.m₁ * chemPesticide (p.sliceCurve X₀ X k s))) := by
  let a := p.impulseTime k
  let c := p.sliceCurve X₀ X k
  have hc_cont : ContinuousOn c (Icc a t) :=
    (hX.continuousOn_sliceCurve hp k).mono (Icc_subset_Icc_right ht.2)
  let q : ℝ → ℝ := fun s ↦ susceptiblePestRate p (c s)
  have hq_cont : ContinuousOn q (Icc a t) := by
    dsimp [q, susceptiblePestRate]
    exact (((continuousOn_const.mul (continuous_crop.comp_continuousOn hc_cont)).sub
      (continuousOn_const.mul (continuous_biopesticide.comp_continuousOn hc_cont))).sub
      continuousOn_const).sub
      (continuousOn_const.mul (continuous_chemPesticide.comp_continuousOn hc_cont))
  have hq_int : IntervalIntegrable q volume a t :=
    (uIcc_of_le ht.1 ▸ hq_cont).intervalIntegrable
  refine eq_mul_exp_integral_of_hasDerivAt_mul ht.1
    (f := fun r ↦ susceptiblePest (c r))
    (continuous_susceptiblePest.comp_continuousOn hc_cont)
    (hq_cont.mono Ioo_subset_Icc_self) hq_int fun s hs ↦ ?_
  have hd := (hasDerivAt_state_iff.mp
    (hX.hasDerivAt_sliceCurve hp k ⟨hs.1, hs.2.trans_le ht.2⟩)).2.1
  have hmul : q s * susceptiblePest (c s) = susceptiblePest (p.ipmDrift (c s)) := by
    dsimp only [q, susceptiblePestRate]; rw [susceptiblePest_ipmDrift]; ring
  change HasDerivAt (fun r ↦ susceptiblePest (c r)) (q s * susceptiblePest (c s)) s
  rwa [hmul]

private theorem intervalIntegrable_and_susceptiblePest_eq_mul_exp {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun s ↦ susceptiblePestRate p (X s)) volume 0 t ∧
      susceptiblePest (X t) = susceptiblePest X₀ *
        Real.exp (∫ s in 0..t, susceptiblePestRate p (X s)) := by
  have hstep : ∀ k : ℕ, ∀ s ∈ Ioc (p.impulseTime k) (p.impulseTime (k + 1)),
      IntervalIntegrable (fun r ↦ susceptiblePestRate p (X r)) volume (p.impulseTime k) s ∧
        susceptiblePest (X s) =
          susceptiblePest (p.sliceCurve X₀ X k (p.impulseTime k)) *
            Real.exp (∫ r in p.impulseTime k..s, susceptiblePestRate p (X r)) := by
    intro k s hs
    let a := p.impulseTime k
    let c := p.sliceCurve X₀ X k
    have hc_cont : ContinuousOn c (Icc a s) :=
      (hX.continuousOn_sliceCurve hp k).mono (Icc_subset_Icc_right hs.2)
    have hqc_cont : ContinuousOn (fun r ↦ susceptiblePestRate p (c r)) (Icc a s) := by
      dsimp [susceptiblePestRate]
      exact (((continuousOn_const.mul (continuous_crop.comp_continuousOn hc_cont)).sub
        (continuousOn_const.mul (continuous_biopesticide.comp_continuousOn hc_cont))).sub
        continuousOn_const).sub
        (continuousOn_const.mul (continuous_chemPesticide.comp_continuousOn hc_cont))
    have hqc_int : IntervalIntegrable (fun r ↦ susceptiblePestRate p (c r)) volume a s :=
      (uIcc_of_le hs.1.le ▸ hqc_cont).intervalIntegrable
    have heq_uIoc : EqOn (fun r ↦ susceptiblePestRate p (c r))
        (fun r ↦ susceptiblePestRate p (X r)) (uIoc a s) := by
      intro r hr
      rw [uIoc_of_le hs.1.le] at hr
      dsimp only [c]
      rw [p.sliceCurve_eq_of_ne X₀ X k hr.1.ne']
    refine ⟨hqc_int.congr heq_uIoc, ?_⟩
    have hident := hX.susceptiblePest_sliceCurve_eq_mul_exp hp k ⟨hs.1.le, hs.2⟩
    rw [p.sliceCurve_eq_of_mem_Ioc X₀ X k hs] at hident
    have hint_eq : (∫ r in a..s, susceptiblePestRate p (c r)) =
        ∫ r in a..s, susceptiblePestRate p (X r) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ heq_uIoc hr)
    exact hident.trans (congrArg _ (congrArg Real.exp hint_eq))
  have hslice : ∀ k : ℕ, ∀ s ∈ Ioc (p.impulseTime k) (p.impulseTime (k + 1)),
      IntervalIntegrable (fun r ↦ susceptiblePestRate p (X r)) volume 0 s ∧
        susceptiblePest (X s) = susceptiblePest X₀ *
          Real.exp (∫ r in 0..s, susceptiblePestRate p (X r)) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      obtain ⟨hint, heq⟩ := hstep 0 s hs
      rw [impulseTime_zero] at hint heq
      rw [sliceCurve_zero_left] at heq
      exact ⟨hint, heq⟩
    | succ k ih =>
      intro s hs
      let a := p.impulseTime (k + 1)
      have hk_lt : p.impulseTime k < a := p.strictMono_impulseTime hp (Nat.lt_succ_self k)
      obtain ⟨ha_int, ha_eq⟩ := ih a ⟨hk_lt, le_rfl⟩
      obtain ⟨has_int, has_eq⟩ := hstep (k + 1) s hs
      refine ⟨ha_int.trans has_int, ?_⟩
      rw [p.sliceCurve_left X₀ X (k + 1)] at has_eq
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, susceptiblePest_add,
        susceptiblePest_impulseJump, add_zero] at has_eq
      change susceptiblePest (X s) =
        susceptiblePest (X a) * Real.exp (∫ r in a..s, susceptiblePestRate p (X r)) at has_eq
      rw [has_eq, ha_eq, mul_assoc, ← Real.exp_add,
        intervalIntegral.integral_add_adjacent_intervals ha_int has_int]
  obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
  exact hslice k t hk

/-- Exact exponential integral formula for `susceptiblePest (X t)` from `0` to `t > 0`. -/
theorem susceptiblePest_eq_mul_exp {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    susceptiblePest (X t) = susceptiblePest X₀ *
      Real.exp (∫ s in 0..t,
        (p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d -
          p.m₁ * chemPesticide (X s))) :=
  (intervalIntegrable_and_susceptiblePest_eq_mul_exp hp hX ht).2

/-- Exact exponential integral formula relating `susceptiblePest (X b)` and `susceptiblePest (X a)`
on any interval `[a, b]` with `0 < a ≤ b`. -/
theorem susceptiblePest_eq_mul_exp_on_Icc {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    susceptiblePest (X b) = susceptiblePest (X a) *
      Real.exp (∫ s in a..b,
        (p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d -
          p.m₁ * chemPesticide (X s))) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨ha_int, ha_eq⟩ := intervalIntegrable_and_susceptiblePest_eq_mul_exp hp hX ha
  obtain ⟨hb_int, hb_eq⟩ := intervalIntegrable_and_susceptiblePest_eq_mul_exp hp hX hb
  have hab_int : IntervalIntegrable (fun s ↦ susceptiblePestRate p (X s)) volume a b :=
    hb_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hb.le]; exact Icc_subset_Icc_left ha.le)
  have hadj := intervalIntegral.integral_add_adjacent_intervals ha_int hab_int
  change susceptiblePest (X b) =
    susceptiblePest (X a) * Real.exp (∫ s in a..b, susceptiblePestRate p (X s))
  rw [hb_eq, ha_eq, ← hadj, Real.exp_add, ← mul_assoc]

/-- Strict positivity of `susceptiblePest` on `(0, ∞)` whenever `0 < susceptiblePest X₀`. -/
theorem susceptiblePest_pos_of_pos {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hy₀ : 0 < susceptiblePest X₀) {t : ℝ} (ht : 0 < t) :
    0 < susceptiblePest (X t) := by
  rw [hX.susceptiblePest_eq_mul_exp hp ht]
  exact mul_pos hy₀ (Real.exp_pos _)

/-- Zero-boundary invariance of `susceptiblePest` on `(0, ∞)` whenever `susceptiblePest X₀ = 0`. -/
theorem susceptiblePest_eq_zero_of_eq_zero {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hy₀ : susceptiblePest X₀ = 0) {t : ℝ} (ht : 0 < t) :
    susceptiblePest (X t) = 0 := by
  rw [hX.susceptiblePest_eq_mul_exp hp ht, hy₀, zero_mul]

private theorem logistic_barrier_on_Icc {p : IPMParams} (hp : p.HasStandingAssumptions)
    {a b B : ℝ} (hkB : p.k ≤ B) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hfa : f a ≤ B)
    (hf_deriv : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hf_ineq : ∀ s ∈ Ioo a b, f' s ≤ p.r * f s * (1 - f s / p.k)) :
    ∀ t ∈ Icc a b, f t ≤ B := by
  intro t ht
  by_contra! hft
  let S : Set ℝ := Icc a t ∩ f ⁻¹' Iic B
  have hS_closed : IsClosed S :=
    (hf_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, hfa⟩
  have hS_bdd : BddAbove S := bddAbove_Icc.mono inter_subset_left
  let s₀ : ℝ := sSup S
  have hs₀ : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀.1.2 fun heq ↦ hft.not_ge (heq ▸ hs₀.2)
  have hanti : AntitoneOn f (Icc s₀ t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc s₀ t)
      (hf_cont.mono (Icc_subset_Icc hs₀.1.1 ht.2)) ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      exact (hf_deriv s ⟨hs₀.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have hs_not : s ∉ S := fun hmem ↦ hs.1.not_ge (le_csSup hS_bdd hmem)
      have hBs : B < f s := by
        by_contra! hle
        exact hs_not ⟨⟨hs₀.1.1.trans hs.1.le, hs.2.le⟩, hle⟩
      have hks : p.k < f s := hkB.trans_lt hBs
      have hdiv : 1 - f s / p.k < 0 := by
        have hgt : 1 < f s / p.k := (one_lt_div hp.k_pos).mpr hks
        linarith
      have hrfs : 0 < p.r * f s := mul_pos hp.r_pos (hp.k_pos.trans hks)
      exact (hf_ineq s ⟨hs₀.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩).trans
        (mul_neg_of_pos_of_neg hrfs hdiv).le
  exact hft.not_ge ((hanti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le).trans hs₀.2)

private theorem hasDerivAt_extendZero_crop {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ crop (extendZeroState X₀ X r)) (crop (p.ipmDrift (X s))) s := by
  have hev : (fun r ↦ crop (extendZeroState X₀ X r)) =ᶠ[𝓝 s] fun r ↦ crop (X r) := by
    filter_upwards [Ioi_mem_nhds hs] with r (hr : 0 < r)
    simp [extendZeroState, hr.ne']
  exact (hX.hasDerivAt_crop hs).congr_of_eventuallyEq hev

private theorem crop_ipmDrift_le_logistic {p : IPMParams} (hp : p.HasStandingAssumptions)
    {Y : State} (hY : Y ∈ ODE.nonnegOrthant (Fin 5)) :
    crop (p.ipmDrift Y) ≤ p.r * crop Y * (1 - crop Y / p.k) := by
  have h := mem_nonnegOrthant_iff.mp hY
  rw [crop_ipmDrift]
  have h1 : 0 ≤ p.α * crop Y * susceptiblePest Y :=
    mul_nonneg (mul_nonneg hp.α_nonneg h.1) h.2.1
  have h2 : 0 ≤ p.φ * p.α * crop Y * infectedPest Y :=
    mul_nonneg (mul_nonneg (mul_nonneg hp.φ_nonneg hp.α_nonneg) h.1) h.2.2.1
  linarith

/-- Unconditional upper bound `crop (X t) ≤ max (crop X₀) p.k` for every nonnegative trajectory on
`(0, ∞)`. -/
theorem crop_le_max {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    crop (X t) ≤ max (crop X₀) p.k := by
  let f : ℝ → ℝ := fun s ↦ crop (extendZeroState X₀ X s)
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    continuousOn_proj_extendZeroState hX continuous_crop (fun _ ↦ hX.continuousAt_crop) t
  have hle := logistic_barrier_on_Icc hp (le_max_right _ _) hf_cont
    (by simp only [f, extendZeroState, ↓reduceIte]; exact le_max_left _ _)
    (fun s hs ↦ hasDerivAt_extendZero_crop hX hs.1)
    (fun s hs ↦ by
      simpa [f, extendZeroState, hs.1.ne'] using
        crop_ipmDrift_le_logistic hp (hX.mem_nonnegOrthant hp hX₀ hs.1))
    t ⟨ht.le, le_rfl⟩
  simpa [f, extendZeroState, ht.ne'] using hle

/-- Asymptotic logistic upper bound: for every `ε > 0` and every nonnegative trajectory `X`,
there exists `T > 0` such that `crop (X t) ≤ p.k + ε` for all `t ≥ T`. -/
theorem eventually_crop_le_add_pos {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∀ t ≥ T, crop (X t) ≤ p.k + ε := by
  let f : ℝ → ℝ := fun s ↦ crop (extendZeroState X₀ X s)
  have hrε : 0 < p.r * ε := mul_pos hp.r_pos hε
  let T : ℝ := max 1 ((crop X₀ - p.k) / (p.r * ε) + 1)
  have hT_ge_one : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge_one
  have hhit : ∃ t₁ ∈ Icc 0 T, f t₁ ≤ p.k + ε := by
    by_contra! hall
    have hf_cont : ContinuousOn f (Icc 0 T) :=
      continuousOn_proj_extendZeroState hX continuous_crop (fun _ ↦ hX.continuousAt_crop) T
    let g : ℝ → ℝ := fun s ↦ f s + p.r * ε * s
    have hg_anti : AntitoneOn g (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s ↦ crop (p.ipmDrift (X s)) + p.r * ε * 1)
        (convex_Icc 0 T) (hf_cont.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
      · intro s hs; rw [interior_Icc] at hs
        exact ((hasDerivAt_extendZero_crop hX hs.1).add
          ((hasDerivAt_id s).const_mul (p.r * ε))).hasDerivWithinAt
      · intro s hs; rw [interior_Icc] at hs
        have hfs_gt : p.k + ε < crop (X s) := by
          simpa [f, extendZeroState, hs.1.ne'] using hall s (Ioo_subset_Icc_self hs)
        have hlog := crop_ipmDrift_le_logistic hp (hX.mem_nonnegOrthant hp hX₀ hs.1)
        have hquad : p.r * crop (X s) * (1 - crop (X s) / p.k) ≤ -p.r * ε := by
          let δ : ℝ := crop (X s) - (p.k + ε)
          have hδ : 0 < δ := sub_pos.mpr hfs_gt
          have hid : -p.r * ε - p.r * crop (X s) * (1 - crop (X s) / p.k) =
              (p.r / p.k) * (p.k * δ + (ε + δ) ^ 2) := by
            dsimp only [δ]; field_simp [hp.k_ne_zero]; ring
          have hpos : 0 < (p.r / p.k) * (p.k * δ + (ε + δ) ^ 2) := by
            have := hp.r_pos; have := hp.k_pos; positivity
          linarith
        simp only [mul_one]; linarith
    have hT_le := hg_anti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    have hg0 : g 0 = crop X₀ := by simp [g, f, extendZeroState]
    have hT_bound : (crop X₀ - p.k) / (p.r * ε) + 1 ≤ T := le_max_right _ _
    have hm : crop X₀ - p.k + p.r * ε ≤ p.r * ε * T := by
      have h1 := mul_le_mul_of_nonneg_left hT_bound hrε.le
      rw [mul_add, mul_div_cancel₀ _ hrε.ne', mul_one] at h1
      exact h1
    have hfT_lt : f T < p.k + ε := by dsimp [g] at hT_le; linarith
    exact (hall T ⟨hT_pos.le, le_rfl⟩).not_gt hfT_lt
  rcases hhit with ⟨t₁, ht₁, hft₁⟩
  refine ⟨T, hT_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have ht₁_le_t : t₁ ≤ t := ht₁.2.trans ht
  have hf_cont : ContinuousOn f (Icc t₁ t) :=
    (continuousOn_proj_extendZeroState hX continuous_crop
      (fun _ ↦ hX.continuousAt_crop) t).mono (Icc_subset_Icc ht₁.1 le_rfl)
  have hle := logistic_barrier_on_Icc hp (by linarith) hf_cont hft₁
    (fun s hs ↦ hasDerivAt_extendZero_crop hX (ht₁.1.trans_lt hs.1))
    (fun s hs ↦ by
      have hs_pos : 0 < s := ht₁.1.trans_lt hs.1
      simpa [f, extendZeroState, hs_pos.ne'] using
        crop_ipmDrift_le_logistic hp (hX.mem_nonnegOrthant hp hX₀ hs_pos))
    t ⟨ht₁_le_t, le_rfl⟩
  simpa [f, extendZeroState, ht_pos.ne'] using hle

/-! ## 4. Global Existence and Uniqueness on `(0, ∞)` -/

/-- Uniqueness on `(0, ∞)` for the double-impulsive IPM system: any two trajectories solving
`IsSolutionFrom X₀` agree at every `t > 0`. -/
theorem eq_on_Ioi {p : IPMParams} (hp : p.HasStandingAssumptions) {X₀ : State}
    {X₁ X₂ : ℝ → State} (h₁ : p.IsSolutionFrom X₀ X₁) (h₂ : p.IsSolutionFrom X₀ X₂)
    {t : ℝ} (ht : 0 < t) : X₁ t = X₂ t := by
  have hslice : ∀ k : ℕ, ∀ s ∈ Ioc (p.impulseTime k) (p.impulseTime (k + 1)), X₁ s = X₂ s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have heq := p.eqOn_Icc_of_sol (h₁.continuousOn_sliceCurve hp 0)
        (h₂.continuousOn_sliceCurve hp 0) (by simp)
        (fun r hr ↦ h₁.hasDerivAt_sliceCurve hp 0 hr)
        (fun r hr ↦ h₂.hasDerivAt_sliceCurve hp 0 hr) ⟨hs.1.le, hs.2⟩
      rwa [p.sliceCurve_eq_of_mem_Ioc X₀ X₁ 0 hs, p.sliceCurve_eq_of_mem_Ioc X₀ X₂ 0 hs] at heq
    | succ k ih =>
      intro s hs
      have hk_lt : p.impulseTime k < p.impulseTime (k + 1) :=
        p.strictMono_impulseTime hp (Nat.lt_succ_self k)
      have hprev : X₁ (p.impulseTime (k + 1)) = X₂ (p.impulseTime (k + 1)) :=
        ih (p.impulseTime (k + 1)) ⟨hk_lt, le_rfl⟩
      have hinit : p.sliceCurve X₀ X₁ (k + 1) (p.impulseTime (k + 1)) =
          p.sliceCurve X₀ X₂ (k + 1) (p.impulseTime (k + 1)) := by
        rw [p.sliceCurve_left X₀ X₁ (k + 1), p.sliceCurve_left X₀ X₂ (k + 1), hprev]
      have heq := p.eqOn_Icc_of_sol (h₁.continuousOn_sliceCurve hp (k + 1))
        (h₂.continuousOn_sliceCurve hp (k + 1)) hinit
        (fun r hr ↦ h₁.hasDerivAt_sliceCurve hp (k + 1) hr)
        (fun r hr ↦ h₂.hasDerivAt_sliceCurve hp (k + 1) hr) ⟨hs.1.le, hs.2⟩
      rwa [p.sliceCurve_eq_of_mem_Ioc X₀ X₁ (k + 1) hs,
        p.sliceCurve_eq_of_mem_Ioc X₀ X₂ (k + 1) hs] at heq
  obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
  exact hslice k t hk

/-- `EqOn` formulation of trajectory uniqueness on `Ioi 0`. -/
theorem eqOn_Ioi {p : IPMParams} (hp : p.HasStandingAssumptions) {X₀ : State}
    {X₁ X₂ : ℝ → State} (h₁ : p.IsSolutionFrom X₀ X₁) (h₂ : p.IsSolutionFrom X₀ X₂) :
    EqOn X₁ X₂ (Ioi 0) :=
  fun _ ht ↦ h₁.eq_on_Ioi hp h₂ ht

end IsSolutionFrom

private noncomputable def solveImpulseSlice {p : IPMParams} (hp : p.HasStandingAssumptions)
    (k : ℕ) (Y : {Y : State // Y ∈ ODE.nonnegOrthant (Fin 5)}) : ℝ → State :=
  Classical.choose (p.exists_sol_on_Icc_of_mem_nonnegOrthant hp
    (p.strictMono_impulseTime hp (Nat.lt_succ_self k)).le Y.2)

private theorem solveImpulseSlice_spec {p : IPMParams} (hp : p.HasStandingAssumptions)
    (k : ℕ) (Y : {Y : State // Y ∈ ODE.nonnegOrthant (Fin 5)}) :
    ContinuousOn (solveImpulseSlice hp k Y) (Icc (p.impulseTime k) (p.impulseTime (k + 1))) ∧
      solveImpulseSlice hp k Y (p.impulseTime k) = Y.1 ∧
      (∀ t ∈ Icc (p.impulseTime k) (p.impulseTime (k + 1)),
        solveImpulseSlice hp k Y t ∈ ODE.nonnegOrthant (Fin 5)) ∧
      (∀ t ∈ Icc (p.impulseTime k) (p.impulseTime (k + 1)),
        HasDerivWithinAt (solveImpulseSlice hp k Y)
          (p.ipmDrift (solveImpulseSlice hp k Y t))
          (Icc (p.impulseTime k) (p.impulseTime (k + 1))) t) ∧
      (∀ t ∈ Ioo (p.impulseTime k) (p.impulseTime (k + 1)),
        HasDerivAt (solveImpulseSlice hp k Y) (p.ipmDrift (solveImpulseSlice hp k Y t)) t) :=
  Classical.choose_spec (p.exists_sol_on_Icc_of_mem_nonnegOrthant hp
    (p.strictMono_impulseTime hp (Nat.lt_succ_self k)).le Y.2)

private noncomputable def impulseSliceInit {p : IPMParams} (hp : p.HasStandingAssumptions)
    (X₀ : State) (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ℕ → {Y : State // Y ∈ ODE.nonnegOrthant (Fin 5)}
  | 0 => ⟨X₀, hX₀⟩
  | k + 1 =>
      let prev := impulseSliceInit hp X₀ hX₀ k
      let b := p.impulseTime (k + 1)
      have hb_mem : b ∈ Icc (p.impulseTime k) b :=
        ⟨(p.strictMono_impulseTime hp (Nat.lt_succ_self k)).le, le_rfl⟩
      ⟨solveImpulseSlice hp k prev b + p.impulseJump b,
        add_mem_nonnegOrthant ((solveImpulseSlice_spec hp k prev).2.2.1 b hb_mem)
          (p.impulseJump_mem_nonnegOrthant hp b)⟩

/-- Global existence on `(0, ∞)` for the double-impulsive IPM system from every initial state
`X₀ ∈ ODE.nonnegOrthant (Fin 5)`. -/
theorem exists_isSolutionFrom {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ X : ℝ → State, p.IsSolutionFrom X₀ X := by
  classical
  let u : ℕ → ℝ → State := fun k ↦ solveImpulseSlice hp k (impulseSliceInit hp X₀ hX₀ k)
  let X : ℝ → State := fun t ↦
    if ht : 0 < t then
      u (Classical.choose (p.existsUnique_mem_Ioc_impulseTime hp ht).exists) t
    else X₀
  have hX_eq : ∀ k : ℕ, ∀ t ∈ Ioc (p.impulseTime k) (p.impulseTime (k + 1)), X t = u k t := by
    intro k t ht
    have ht_pos : 0 < t := (p.impulseTime_nonneg hp k).trans_lt ht.1
    simp only [X, ht_pos, ↓reduceDIte]
    have hex := p.existsUnique_mem_Ioc_impulseTime hp ht_pos
    rw [hex.unique (Classical.choose_spec hex.exists) ht]
  refine ⟨X, p.isSolutionFrom_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · -- Right-limit at `0`
    have ht1 : 0 < p.impulseTime 1 := p.impulseTime_pos_of_pos hp Nat.one_pos
    have hev : X =ᶠ[𝓝[>] 0] u 0 := by
      filter_upwards [Ioo_mem_nhdsGT ht1] with s hs
      exact hX_eq 0 s ⟨by simpa using hs.1, hs.2.le⟩
    have hu0 := solveImpulseSlice_spec hp 0 (impulseSliceInit hp X₀ hX₀ 0)
    have hcont0 : ContinuousWithinAt (u 0) (Ioi 0) 0 :=
      (hu0.1 0 ⟨by simp, ht1.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT ht1) fun s hs ↦ ⟨by simpa using hs.1.le, hs.2.le⟩)
    have hu0_zero : u 0 0 = X₀ := by dsimp only [u]; simpa [impulseSliceInit] using hu0.2.1
    exact (hu0_zero ▸ hcont0.tendsto).congr' hev.symm
  · -- Classical ODE derivative away from `impulseSet`
    intro t ht himp
    obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
    have hlt : t < p.impulseTime (k + 1) := lt_of_le_of_ne hk.2 fun heq ↦
      himp (heq ▸ p.impulseTime_succ_mem_impulseSet k)
    have hev : X =ᶠ[𝓝 t] u k := by
      filter_upwards [Ioo_mem_nhds hk.1 hlt] with s hs
      exact hX_eq k s ⟨hs.1, hs.2.le⟩
    have huk := solveImpulseSlice_spec hp k (impulseSliceInit hp X₀ hX₀ k)
    rw [hX_eq k t hk]
    exact (huk.2.2.2.2 t ⟨hk.1, hlt⟩).congr_of_eventuallyEq hev
  · -- Left-continuity on `(0, ∞)`
    intro t ht
    obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
    have hev : u k =ᶠ[𝓝[≤] t] X := by
      filter_upwards [Ioc_mem_nhdsLE hk.1] with s hs
      exact (hX_eq k s ⟨hs.1, hs.2.trans hk.2⟩).symm
    have huk := solveImpulseSlice_spec hp k (impulseSliceInit hp X₀ hX₀ k)
    have hcont : ContinuousWithinAt (u k) (Iic t) t :=
      (huk.1 t ⟨hk.1.le, hk.2⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioc_mem_nhdsLE hk.1) fun s hs ↦ ⟨hs.1.le, hs.2.trans hk.2⟩)
    rw [ContinuousWithinAt, hX_eq k t hk]
    exact hcont.tendsto.congr' hev
  · -- Right-limit jump condition on `(0, ∞)`
    intro t ht
    obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
    rcases hk.2.lt_or_eq with hlt | rfl
    · have hjump0 : p.impulseJump t = 0 :=
        p.impulseJump_eq_zero_of_not_mem (p.disjoint_Ioo_impulseTime_impulseSet hp k ⟨hk.1, hlt⟩)
      rw [hjump0, add_zero, hX_eq k t hk]
      have hev : u k =ᶠ[𝓝[>] t] X := by
        filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
        exact (hX_eq k s ⟨hk.1.trans hs.1, hs.2.le⟩).symm
      have huk := solveImpulseSlice_spec hp k (impulseSliceInit hp X₀ hX₀ k)
      have hcont : ContinuousWithinAt (u k) (Ioi t) t :=
        (huk.1 t ⟨hk.1.le, hlt.le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsGT hlt) fun s hs ↦ ⟨(hk.1.trans hs.1).le, hs.2.le⟩)
      exact hcont.tendsto.congr' hev
    · let a := p.impulseTime (k + 1)
      let b := p.impulseTime (k + 2)
      have hab : a < b := p.strictMono_impulseTime hp (Nat.lt_succ_self (k + 1))
      have hev : u (k + 1) =ᶠ[𝓝[>] a] X := by
        filter_upwards [Ioo_mem_nhdsGT hab] with s hs
        exact (hX_eq (k + 1) s ⟨hs.1, hs.2.le⟩).symm
      have huk1 := solveImpulseSlice_spec hp (k + 1) (impulseSliceInit hp X₀ hX₀ (k + 1))
      have hcont : ContinuousWithinAt (u (k + 1)) (Ioi a) a :=
        (huk1.1 a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsGT hab) fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
      have hval : u (k + 1) a = X a + p.impulseJump a := by
        dsimp only [u, a]
        rw [huk1.2.1, hX_eq k (p.impulseTime (k + 1)) hk]
        rfl
      exact (hval ▸ hcont.tendsto).congr' hev

/-- Global existence and uniqueness on `(0, ∞)` for the double-impulsive IPM system from every
initial state `X₀ ∈ ODE.nonnegOrthant (Fin 5)`. -/
theorem existsUnique_on_Ioi_isSolutionFrom {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ X : ℝ → State, p.IsSolutionFrom X₀ X ∧
      ∀ Y : ℝ → State, p.IsSolutionFrom X₀ Y → EqOn Y X (Ioi 0) := by
  obtain ⟨X, hX⟩ := p.exists_isSolutionFrom hp hX₀
  exact ⟨X, hX, fun Y hY ↦ hY.eqOn_Ioi hp hX⟩

end IPMParams

end Papers.arxiv_2304_13548
