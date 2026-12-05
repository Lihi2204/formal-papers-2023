module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adeel Muneer, Tobias Schikarski, and Lukas Pflug, "Exact Method of Moments for multi-dimensional
population balance equations", arXiv:2304.10761 (2023-04-21), https://arxiv.org/abs/2304.10761v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_10761.PopulationBalance

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coprecipitation Growth Kinetics and Analytical Characteristics

Lean 4 formalization (under standard Lean axioms) of Section 3 of
Adeel Muneer, Tobias Schikarski, and Lukas Pflug, *Exact Method of Moments for multi-dimensional
population balance equations* (`main.tex`, `arXiv:2304.10761v1`).

## Main declarations

- **Admissible particle shape domain and spherical component volumes (Sections 1, 3, 4)**:
  - `Papers.arxiv_2304_10761.coprecipShapeDomain`,
    `Papers.arxiv_2304_10761.coprecipShapeDomain_def`,
    `Papers.arxiv_2304_10761.mem_coprecipShapeDomain_iff`,
    `Papers.arxiv_2304_10761.measurableSet_coprecipShapeDomain`,
    `Papers.arxiv_2304_10761.nonempty_coprecipShapeDomain`.
  - `Papers.arxiv_2304_10761.sphereTotalVol`, `Papers.arxiv_2304_10761.sphereTotalVol_def`,
    `Papers.arxiv_2304_10761.sphereTotalVol_apply`,
    `Papers.arxiv_2304_10761.sphereTotalVol_pos`.
  - `Papers.arxiv_2304_10761.coprecipComponentVol`,
    `Papers.arxiv_2304_10761.coprecipComponentVol_def`,
    `Papers.arxiv_2304_10761.coprecipComponentVol_zero`,
    `Papers.arxiv_2304_10761.coprecipComponentVol_one`,
    `Papers.arxiv_2304_10761.coprecipComponentVol_zero_add_one`.
  - `Papers.arxiv_2304_10761.coprecipComponentVolOn`,
    `Papers.arxiv_2304_10761.coprecipComponentVolOn_def`,
    `Papers.arxiv_2304_10761.coprecipComponentVolOn_of_mem`,
    `Papers.arxiv_2304_10761.coprecipComponentVolOn_of_notMem`.
- **Volume fraction and coprecipitation growth kinetics (Section 3, Eqs. (6)–(8))**:
  - `Papers.arxiv_2304_10761.volumeFraction`, `Papers.arxiv_2304_10761.volumeFraction_def`,
    `Papers.arxiv_2304_10761.volumeFraction_apply`,
    `Papers.arxiv_2304_10761.hasDerivWithinAt_volumeFraction`.
  - `Papers.arxiv_2304_10761.coprecipRadiusRate`,
    `Papers.arxiv_2304_10761.coprecipRadiusRate_def`,
    `Papers.arxiv_2304_10761.coprecipRadiusRate_apply`,
    `Papers.arxiv_2304_10761.coprecipRadiusRate_zero_exp`,
    `Papers.arxiv_2304_10761.coprecipRadiusRate_neg_one_exp`.
  - `Papers.arxiv_2304_10761.coprecipGrowthRate`,
    `Papers.arxiv_2304_10761.coprecipGrowthRate_def`,
    `Papers.arxiv_2304_10761.coprecipGrowthRate_apply_zero`,
    `Papers.arxiv_2304_10761.coprecipGrowthRate_apply_zero_eq_rpow`,
    `Papers.arxiv_2304_10761.coprecipGrowthRate_apply_one`.
  - `Papers.arxiv_2304_10761.coprecip_radius_and_fraction_deriv`,
    `Papers.arxiv_2304_10761.coprecipGrowthRate_comp_one_nonneg_at_zero`,
    `Papers.arxiv_2304_10761.coprecipGrowthRate_comp_one_nonpos_at_one`.
- **Analytical characteristic flow, cocycle, invariance, and Fréchet derivative
  (Section 3, Eqs. (9)–(10))**:
  - `Papers.arxiv_2304_10761.coprecipRadiusBase`,
    `Papers.arxiv_2304_10761.coprecipRadiusBase_def`,
    `Papers.arxiv_2304_10761.coprecipRadiusBase_apply`,
    `Papers.arxiv_2304_10761.coprecipRadiusBase_self`,
    `Papers.arxiv_2304_10761.coprecipRadiusBase_pos_of_nonneg`.
  - `Papers.arxiv_2304_10761.coprecipCharRadius`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_def`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_apply`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_self`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_pos`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_rpow_one_sub`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_zero_exp`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_neg_one_exp`.
  - `Papers.arxiv_2304_10761.coprecipCharFraction`,
    `Papers.arxiv_2304_10761.coprecipCharFraction_def`,
    `Papers.arxiv_2304_10761.coprecipCharFraction_apply`,
    `Papers.arxiv_2304_10761.coprecipCharFraction_self`.
  - `Papers.arxiv_2304_10761.coprecipCharFlow`, `Papers.arxiv_2304_10761.coprecipCharFlow_def`,
    `Papers.arxiv_2304_10761.coprecipCharFlow_apply_zero`,
    `Papers.arxiv_2304_10761.coprecipCharFlow_apply_one`,
    `Papers.arxiv_2304_10761.coprecipCharFlow_self`.
  - `Papers.arxiv_2304_10761.hasDerivAt_coprecipCharRadius`,
    `Papers.arxiv_2304_10761.hasDerivAt_coprecipCharFraction`,
    `Papers.arxiv_2304_10761.exp_neg_three_integral_eq_rpow_cube`,
    `Papers.arxiv_2304_10761.coprecipCharFlow_comp`,
    `Papers.arxiv_2304_10761.coprecipCharFraction_mem_Icc`,
    `Papers.arxiv_2304_10761.coprecipCharFlow_mem_shapeDomain`,
    `Papers.arxiv_2304_10761.isCharFlowOn_coprecipCharFlow`,
    `Papers.arxiv_2304_10761.hasFDerivAt_coprecipCharRadius`.

## Source correspondence

- `main.tex` (`arXiv:2304.10761v1`):
  - Section 3, Figure 1 & Eqs. (6)–(8) (, ,
    , lines 96–170):
    `Papers.arxiv_2304_10761.volumeFraction`,
    `Papers.arxiv_2304_10761.hasDerivWithinAt_volumeFraction`,
    `Papers.arxiv_2304_10761.coprecipRadiusRate`,
    `Papers.arxiv_2304_10761.coprecipRadiusRate_zero_exp`,
    `Papers.arxiv_2304_10761.coprecipRadiusRate_neg_one_exp`,
    `Papers.arxiv_2304_10761.coprecipGrowthRate`,
    `Papers.arxiv_2304_10761.coprecip_radius_and_fraction_deriv`,
    `Papers.arxiv_2304_10761.coprecipGrowthRate_comp_one_nonneg_at_zero`,
    `Papers.arxiv_2304_10761.coprecipGrowthRate_comp_one_nonpos_at_one`.
  - Section 3, Eqs. (9)–(10) and admissible domain $\mathcal{X} = \mathbb{R}_{\ge x_{\mathrm{n}}}
    \times [0, 1]$ (, , lines 171–185):
    `Papers.arxiv_2304_10761.coprecipShapeDomain`,
    `Papers.arxiv_2304_10761.coprecipCharRadius`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_zero_exp`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_neg_one_exp`,
    `Papers.arxiv_2304_10761.coprecipCharFraction`,
    `Papers.arxiv_2304_10761.coprecipCharFlow`,
    `Papers.arxiv_2304_10761.hasDerivAt_coprecipCharRadius`,
    `Papers.arxiv_2304_10761.hasDerivAt_coprecipCharFraction`,
    `Papers.arxiv_2304_10761.exp_neg_three_integral_eq_rpow_cube`,
    `Papers.arxiv_2304_10761.coprecipCharFlow_comp`,
    `Papers.arxiv_2304_10761.coprecipCharFraction_mem_Icc`,
    `Papers.arxiv_2304_10761.coprecipCharFlow_mem_shapeDomain`,
    `Papers.arxiv_2304_10761.isCharFlowOn_coprecipCharFlow`,
    `Papers.arxiv_2304_10761.hasFDerivAt_coprecipCharRadius`.
  - Section 4, component volume functions (lines 232–233):
    `Papers.arxiv_2304_10761.sphereTotalVol`,
    `Papers.arxiv_2304_10761.coprecipComponentVol`,
    `Papers.arxiv_2304_10761.coprecipComponentVolOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_10761

open Filter Function MeasureTheory Set
open scoped Interval Topology

/-! ### Admissible Shape Domain and Spherical Component Volumes -/

section ShapeDomainAndVolumes

/-- Admissible particle shape domain $\mathcal{X} = \mathbb{R}_{\ge x_{\mathrm{n}}} \times [0, 1]$
in radius-composition coordinates `(x 0, x 1)` with minimal particle radius `xₙ`. -/
def coprecipShapeDomain (xₙ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | xₙ ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

/-- Definitional equality unfolding `coprecipShapeDomain`. -/
theorem coprecipShapeDomain_def (xₙ : ℝ) :
    coprecipShapeDomain xₙ = {x : EuclideanSpace ℝ (Fin 2) | xₙ ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := rfl

/-- Membership characterization for `coprecipShapeDomain`. -/
@[simp, grind =]
theorem mem_coprecipShapeDomain_iff {xₙ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coprecipShapeDomain xₙ ↔ xₙ ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := Iff.rfl

/-- Measurability of `coprecipShapeDomain xₙ`. -/
theorem measurableSet_coprecipShapeDomain (xₙ : ℝ) :
    MeasurableSet (coprecipShapeDomain xₙ) := by
  have h0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hs0 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | xₙ ≤ x 0} :=
    measurableSet_le measurable_const h0
  have hs1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} :=
    measurableSet_le measurable_const h1
  have hs2 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 1} :=
    measurableSet_le h1 measurable_const
  simpa only [coprecipShapeDomain_def, Set.ofPred_and] using hs0.inter (hs1.inter hs2)

/-- `coprecipShapeDomain xₙ` is nonempty for every `xₙ : ℝ`. -/
theorem nonempty_coprecipShapeDomain (xₙ : ℝ) :
    (coprecipShapeDomain xₙ).Nonempty :=
  ⟨!₂[xₙ, 0], by simp⟩

/-- Total volume `(4 / 3) * π * r ^ 3` of a spherical particle of radius `r`. -/
def sphereTotalVol (r : ℝ) : ℝ :=
  (4 / 3) * Real.pi * r ^ 3

/-- Definitional equality unfolding `sphereTotalVol`. -/
theorem sphereTotalVol_def (r : ℝ) :
    sphereTotalVol r = (4 / 3) * Real.pi * r ^ 3 := rfl

/-- Pointwise evaluation formula for `sphereTotalVol`. -/
@[simp, grind =]
theorem sphereTotalVol_apply (r : ℝ) :
    sphereTotalVol r = (4 / 3) * Real.pi * r ^ 3 := rfl

/-- Positivity of `sphereTotalVol r` for `0 < r`. -/
theorem sphereTotalVol_pos {r : ℝ} (hr : 0 < r) :
    0 < sphereTotalVol r := by
  rw [sphereTotalVol_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Component volume function for two-species spherical composite nanoparticles in
radius-composition coordinates `x = (x 0, x 1)`:
`V 0 x = (4 / 3) * π * (x 0) ^ 3 * x 1` and `V 1 x = (4 / 3) * π * (x 0) ^ 3 * (1 - x 1)`. -/
def coprecipComponentVol (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Fin.cases ((4 / 3) * Real.pi * (x 0) ^ 3 * x 1)
    (fun _ ↦ (4 / 3) * Real.pi * (x 0) ^ 3 * (1 - x 1)) i

/-- Definitional equality unfolding `coprecipComponentVol`. -/
theorem coprecipComponentVol_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coprecipComponentVol i x =
      Fin.cases ((4 / 3) * Real.pi * (x 0) ^ 3 * x 1)
        (fun _ ↦ (4 / 3) * Real.pi * (x 0) ^ 3 * (1 - x 1)) i := rfl

/-- First-species component volume `V 0 x = (4 / 3) * π * (x 0) ^ 3 * x 1`. -/
@[simp, grind =]
theorem coprecipComponentVol_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coprecipComponentVol 0 x = (4 / 3) * Real.pi * (x 0) ^ 3 * x 1 := rfl

/-- Second-species component volume `V 1 x = (4 / 3) * π * (x 0) ^ 3 * (1 - x 1)`. -/
@[simp, grind =]
theorem coprecipComponentVol_one (x : EuclideanSpace ℝ (Fin 2)) :
    coprecipComponentVol 1 x = (4 / 3) * Real.pi * (x 0) ^ 3 * (1 - x 1) := rfl

/-- Sum of the two component volumes equals the total spherical particle volume
`(4 / 3) * π * (x 0) ^ 3`. -/
theorem coprecipComponentVol_zero_add_one (x : EuclideanSpace ℝ (Fin 2)) :
    coprecipComponentVol 0 x + coprecipComponentVol 1 x = sphereTotalVol (x 0) := by
  simp only [coprecipComponentVol_zero, coprecipComponentVol_one, sphereTotalVol_apply]
  ring

/-- Zero-extended component volume vanishing outside `coprecipShapeDomain xₙ`, matching the
domain-truncation convention of Definition 2. -/
def coprecipComponentVolOn (xₙ : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (coprecipShapeDomain xₙ).indicator (coprecipComponentVol i) x

/-- Definitional equality unfolding `coprecipComponentVolOn`. -/
theorem coprecipComponentVolOn_def (xₙ : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coprecipComponentVolOn xₙ i x =
      (coprecipShapeDomain xₙ).indicator (coprecipComponentVol i) x := rfl

/-- Evaluation of `coprecipComponentVolOn` inside `coprecipShapeDomain xₙ`. -/
@[simp, grind =]
theorem coprecipComponentVolOn_of_mem {xₙ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ coprecipShapeDomain xₙ) (i : Fin 2) :
    coprecipComponentVolOn xₙ i x = coprecipComponentVol i x :=
  indicator_of_mem hx _

/-- Vanishing of `coprecipComponentVolOn` outside `coprecipShapeDomain xₙ`. -/
@[simp, grind =]
theorem coprecipComponentVolOn_of_notMem {xₙ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ coprecipShapeDomain xₙ) (i : Fin 2) :
    coprecipComponentVolOn xₙ i x = 0 :=
  indicator_of_notMem hx _

end ShapeDomainAndVolumes

/-! ### Volume Fraction and Coprecipitation Growth Kinetics (Section 3, Eqs. (6)–(8)) -/

section GrowthKinetics

/-- Volume fraction (composition) `f = v₁ / (v₁ + v₂)` of the first chemical component in a
two-component particle with component volumes `v₁` and `v₂`. -/
def volumeFraction (v₁ v₂ : ℝ) : ℝ :=
  v₁ / (v₁ + v₂)

/-- Definitional equality unfolding `volumeFraction`. -/
theorem volumeFraction_def (v₁ v₂ : ℝ) :
    volumeFraction v₁ v₂ = v₁ / (v₁ + v₂) := rfl

/-- Pointwise evaluation formula for `volumeFraction`. -/
@[simp, grind =]
theorem volumeFraction_apply (v₁ v₂ : ℝ) :
    volumeFraction v₁ v₂ = v₁ / (v₁ + v₂) := rfl

/-- **Quotient-rule time derivative of volume fraction** (Section 3, Eq. (7)):
if `v₁` and `v₂` have derivatives `dv₁` and `dv₂` within `I` at `t` and `v₁ t + v₂ t ≠ 0`, then
`s ↦ volumeFraction (v₁ s) (v₂ s)` has derivative
`dv₁ / (v₁ t + v₂ t) - volumeFraction (v₁ t) (v₂ t) * ((dv₁ + dv₂) / (v₁ t + v₂ t))` within `I`
at `t`.
-/
theorem hasDerivWithinAt_volumeFraction
    {v₁ v₂ : ℝ → ℝ} {dv₁ dv₂ : ℝ} {I : Set ℝ} {t : ℝ}
    (hv₁ : HasDerivWithinAt v₁ dv₁ I t) (hv₂ : HasDerivWithinAt v₂ dv₂ I t)
    (hne : v₁ t + v₂ t ≠ 0) :
    HasDerivWithinAt (fun s ↦ volumeFraction (v₁ s) (v₂ s))
      (dv₁ / (v₁ t + v₂ t) - volumeFraction (v₁ t) (v₂ t) * ((dv₁ + dv₂) / (v₁ t + v₂ t)))
      I t := by
  have hq := hv₁.div (hv₁.add hv₂) hne
  dsimp only [Pi.div_apply, Pi.add_apply] at hq
  have heq :
      (dv₁ * (v₁ t + v₂ t) - v₁ t * (dv₁ + dv₂)) / (v₁ t + v₂ t) ^ 2 =
        dv₁ / (v₁ t + v₂ t) - volumeFraction (v₁ t) (v₂ t) * ((dv₁ + dv₂) / (v₁ t + v₂ t)) := by
    rw [volumeFraction_apply]
    field_simp
  rwa [heq] at hq

/-- Power-law radial growth rate `(G₁ (c 0) + G₂ (c 1)) * r ^ n` (Section 3, Eq. (6)). -/
def coprecipRadiusRate (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : Fin 2 → ℝ) (r : ℝ) : ℝ :=
  (G₁ (c 0) + G₂ (c 1)) * r ^ n

/-- Definitional equality unfolding `coprecipRadiusRate`. -/
theorem coprecipRadiusRate_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : Fin 2 → ℝ) (r : ℝ) :
    coprecipRadiusRate G₁ G₂ n c r = (G₁ (c 0) + G₂ (c 1)) * r ^ n := rfl

/-- Pointwise evaluation formula for `coprecipRadiusRate`. -/
@[simp, grind =]
theorem coprecipRadiusRate_apply (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : Fin 2 → ℝ) (r : ℝ) :
    coprecipRadiusRate G₁ G₂ n c r = (G₁ (c 0) + G₂ (c 1)) * r ^ n := rfl

/-- Two-dimensional coprecipitation growth kinetics vector field `𝓖(c, x)` on
radius-composition space `EuclideanSpace ℝ (Fin 2)` (Section 3, Eq. (8)):
- radius rate `(G₁ (c 0) + G₂ (c 1)) / (x 0) ^ (-n)`,
- composition rate `(3 * G₁ (c 0) - 3 * (G₁ (c 0) + G₂ (c 1)) * x 1) / (x 0) ^ (1 - n)`. -/
def coprecipGrowthRate (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(G₁ (c 0) + G₂ (c 1)) / (x 0) ^ (-n),
     (3 * G₁ (c 0) - 3 * (G₁ (c 0) + G₂ (c 1)) * x 1) / (x 0) ^ (1 - n)]

/-- Definitional equality unfolding `coprecipGrowthRate`. -/
theorem coprecipGrowthRate_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    coprecipGrowthRate G₁ G₂ n c x =
      !₂[(G₁ (c 0) + G₂ (c 1)) / (x 0) ^ (-n),
         (3 * G₁ (c 0) - 3 * (G₁ (c 0) + G₂ (c 1)) * x 1) / (x 0) ^ (1 - n)] := rfl

/-- First (radius) coordinate of `coprecipGrowthRate`. -/
@[simp, grind =]
theorem coprecipGrowthRate_apply_zero (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    coprecipGrowthRate G₁ G₂ n c x 0 = (G₁ (c 0) + G₂ (c 1)) / (x 0) ^ (-n) := rfl

/-- Equivalence between `(G₁ (c 0) + G₂ (c 1)) / (x 0) ^ (-n)` and `coprecipRadiusRate`
for `0 ≤ x 0`. -/
theorem coprecipGrowthRate_apply_zero_eq_rpow (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : Fin 2 → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) :
    coprecipGrowthRate G₁ G₂ n c x 0 = coprecipRadiusRate G₁ G₂ n c (x 0) := by
  rw [coprecipGrowthRate_apply_zero, coprecipRadiusRate_apply, Real.rpow_neg hx0 n,
    div_inv_eq_mul]

/-- Second (volume-fraction) coordinate of `coprecipGrowthRate`. -/
@[simp, grind =]
theorem coprecipGrowthRate_apply_one (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    coprecipGrowthRate G₁ G₂ n c x 1 =
      (3 * G₁ (c 0) - 3 * (G₁ (c 0) + G₂ (c 1)) * x 1) / (x 0) ^ (1 - n) := rfl

/-- **Physical derivation of coprecipitation growth kinetics** (Section 3, Eqs. (6)–(8)):
at `t ∈ I` with `UniqueDiffWithinAt ℝ I t`, if `r(t) > 0`,
`v₁(s) + v₂(s) = (4 / 3) * π * r(s) ^ 3` on `I`, `v̇₁(t) = 4 * π * r(t) ^ (n + 2) * G₁(c₀)`,
and `v̇₂(t) = 4 * π * r(t) ^ (n + 2) * G₂(c₁)`, then:
1. `ṙ(t) = (G₁(c₀) + G₂(c₁)) * r(t) ^ n`, and
2. `(d/dt)(v₁ / (v₁ + v₂))(t) =`
   `coprecipGrowthRate G₁ G₂ n c !₂[r t, volumeFraction (v₁ t) (v₂ t)] 1`.
-/
theorem coprecip_radius_and_fraction_deriv
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} {c : Fin 2 → ℝ}
    {r v₁ v₂ : ℝ → ℝ} {dr : ℝ} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hr_pos : 0 < r t)
    (hr_deriv : HasDerivWithinAt r dr I t)
    (hvol_sum : ∀ s ∈ I, v₁ s + v₂ s = sphereTotalVol (r s))
    (hv₁_deriv : HasDerivWithinAt v₁ (4 * Real.pi * r t ^ (n + 2) * G₁ (c 0)) I t)
    (hv₂_deriv : HasDerivWithinAt v₂ (4 * Real.pi * r t ^ (n + 2) * G₂ (c 1)) I t) :
    dr = coprecipRadiusRate G₁ G₂ n c (r t) ∧
      HasDerivWithinAt (fun s ↦ volumeFraction (v₁ s) (v₂ s))
        (coprecipGrowthRate G₁ G₂ n c !₂[r t, volumeFraction (v₁ t) (v₂ t)] 1) I t := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr_ne : r t ≠ 0 := hr_pos.ne'
  have hsphere_deriv :
      HasDerivWithinAt (fun s ↦ sphereTotalVol (r s)) (4 * Real.pi * r t ^ 2 * dr) I t := by
    have hp := (hr_deriv.pow 3).const_mul ((4 / 3) * Real.pi)
    dsimp only [Pi.pow_apply] at hp
    have hcoeff : ((4 / 3) * Real.pi) * (3 * r t ^ 2 * dr) = 4 * Real.pi * r t ^ 2 * dr := by ring
    simpa only [sphereTotalVol_def, Nat.add_one_sub_one, Nat.cast_ofNat, hcoeff] using hp
  have hv_sum_deriv :
      HasDerivWithinAt (fun s ↦ v₁ s + v₂ s)
        (4 * Real.pi * r t ^ (n + 2) * G₁ (c 0) + 4 * Real.pi * r t ^ (n + 2) * G₂ (c 1)) I t :=
    hv₁_deriv.add hv₂_deriv
  have hv_sum_deriv' :
      HasDerivWithinAt (fun s ↦ v₁ s + v₂ s) (4 * Real.pi * r t ^ 2 * dr) I t :=
    hsphere_deriv.congr (fun s hs ↦ hvol_sum s hs) (hvol_sum t ht)
  have hvol_eq :
      4 * Real.pi * r t ^ 2 * dr =
        4 * Real.pi * r t ^ (n + 2) * G₁ (c 0) + 4 * Real.pi * r t ^ (n + 2) * G₂ (c 1) :=
    hI.eq_deriv I hv_sum_deriv' hv_sum_deriv
  have hrpow_split : r t ^ (n + 2) = r t ^ n * r t ^ 2 := by
    rw [Real.rpow_add hr_pos, Real.rpow_two]
  have hdr : dr = coprecipRadiusRate G₁ G₂ n c (r t) := by
    rw [coprecipRadiusRate_apply]
    have h4pi : 4 * Real.pi * r t ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ h4pi
    calc 4 * Real.pi * r t ^ 2 * dr
      _ = 4 * Real.pi * r t ^ (n + 2) * G₁ (c 0) + 4 * Real.pi * r t ^ (n + 2) * G₂ (c 1) := hvol_eq
      _ = 4 * Real.pi * (r t ^ n * r t ^ 2) * G₁ (c 0) +
            4 * Real.pi * (r t ^ n * r t ^ 2) * G₂ (c 1) := by rw [hrpow_split]
      _ = 4 * Real.pi * r t ^ 2 * ((G₁ (c 0) + G₂ (c 1)) * r t ^ n) := by ring
  refine ⟨hdr, ?_⟩
  have hsum_t : v₁ t + v₂ t = sphereTotalVol (r t) := hvol_sum t ht
  have hsum_ne : v₁ t + v₂ t ≠ 0 := by
    rw [hsum_t]
    exact (sphereTotalVol_pos hr_pos).ne'
  have hf := hasDerivWithinAt_volumeFraction hv₁_deriv hv₂_deriv hsum_ne
  have hrpow_rel : r t ^ (n + 2) / r t ^ 3 = 1 / r t ^ (1 - n) := by
    have hr3 : r t ^ (3 : ℝ) = r t ^ 3 := Real.rpow_natCast (r t) 3
    rw [← hr3, ← Real.rpow_sub hr_pos, one_div, ← Real.rpow_neg hr_pos.le (1 - n)]
    congr 1
    ring
  have hrate_eq :
      (4 * Real.pi * r t ^ (n + 2) * G₁ (c 0)) / (v₁ t + v₂ t) -
        volumeFraction (v₁ t) (v₂ t) *
          ((4 * Real.pi * r t ^ (n + 2) * G₁ (c 0) + 4 * Real.pi * r t ^ (n + 2) * G₂ (c 1)) /
            (v₁ t + v₂ t)) =
      coprecipGrowthRate G₁ G₂ n c !₂[r t, volumeFraction (v₁ t) (v₂ t)] 1 := by
    rw [coprecipGrowthRate_apply_one, hsum_t, sphereTotalVol_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 :
        (4 * Real.pi * r t ^ (n + 2) * G₁ (c 0)) / ((4 / 3) * Real.pi * r t ^ 3) =
          3 * G₁ (c 0) * (r t ^ (n + 2) / r t ^ 3) := by
      field_simp
    have h2 :
        (4 * Real.pi * r t ^ (n + 2) * G₁ (c 0) + 4 * Real.pi * r t ^ (n + 2) * G₂ (c 1)) /
            ((4 / 3) * Real.pi * r t ^ 3) =
          3 * (G₁ (c 0) + G₂ (c 1)) * (r t ^ (n + 2) / r t ^ 3) := by
      field_simp
    rw [h1, h2, hrpow_rel]
    ring
  rwa [hrate_eq] at hf

/-- At composition `x 1 = 0`, nonnegative growth rates `G₁ (c 0) ≥ 0` on `x 0 > 0` yield
nonnegative composition drift (`coprecipGrowthRate G₁ G₂ n c x 1 ≥ 0`). -/
theorem coprecipGrowthRate_comp_one_nonneg_at_zero
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} {c : Fin 2 → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1 : x 1 = 0) (hG₁ : 0 ≤ G₁ (c 0)) :
    0 ≤ coprecipGrowthRate G₁ G₂ n c x 1 := by
  rw [coprecipGrowthRate_apply_one, hx1]
  have hp : 0 ≤ (x 0) ^ (1 - n) := Real.rpow_nonneg hx0.le _
  have hnum : 0 ≤ 3 * G₁ (c 0) - 3 * (G₁ (c 0) + G₂ (c 1)) * 0 := by linarith
  exact div_nonneg hnum hp

/-- At composition `x 1 = 1`, nonnegative growth rates `G₂ (c 1) ≥ 0` on `x 0 > 0` yield
nonpositive composition drift (`coprecipGrowthRate G₁ G₂ n c x 1 ≤ 0`). -/
theorem coprecipGrowthRate_comp_one_nonpos_at_one
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} {c : Fin 2 → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1 : x 1 = 1) (hG₂ : 0 ≤ G₂ (c 1)) :
    coprecipGrowthRate G₁ G₂ n c x 1 ≤ 0 := by
  rw [coprecipGrowthRate_apply_one, hx1]
  have hp : 0 ≤ (x 0) ^ (1 - n) := Real.rpow_nonneg hx0.le _
  have hnum : 3 * G₁ (c 0) - 3 * (G₁ (c 0) + G₂ (c 1)) * 1 ≤ 0 := by linarith
  exact div_nonpos_of_nonpos_of_nonneg hnum hp

end GrowthKinetics

/-! ### Analytical Characteristics for Coprecipitation Kinetics (Section 3, Eqs. (9)–(10)) -/

section AnalyticalCharacteristics

private lemma continuousOn_intervalIntegral_right {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) :
    ContinuousOn (fun s ↦ ∫ u in a..s, g u) (uIcc a b) := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg
  have hM' : 0 ≤ max M 0 := le_max_right M 0
  have hint_all : ∀ s₁ ∈ uIcc a b, ∀ s₂ ∈ uIcc a b, IntervalIntegrable g volume s₁ s₂ :=
    fun s₁ hs₁ s₂ hs₂ ↦ (hg.mono (uIcc_subset_uIcc hs₁ hs₂)).intervalIntegrable
  rw [Metric.continuousOn_iff]
  intro s₁ hs₁ ε hε
  refine ⟨ε / (max M 0 + 1), by positivity, fun s₂ hs₂ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hsplit : (∫ u in a..s₂, g u) - (∫ u in a..s₁, g u) = ∫ u in s₁..s₂, g u := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_all a left_mem_uIcc s₁ hs₁) (hint_all s₁ hs₁ s₂ hs₂)
    linarith
  rw [hsplit]
  have hle : ‖∫ u in s₁..s₂, g u‖ ≤ (max M 0) * |s₂ - s₁| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦
      (hM u (uIcc_subset_uIcc hs₁ hs₂ (Set.uIoc_subset_uIcc hu))).trans (le_max_left M 0)
  rw [Real.norm_eq_abs] at hle
  calc |∫ u in s₁..s₂, g u|
    _ ≤ max M 0 * |s₂ - s₁| := hle
    _ ≤ max M 0 * (ε / (max M 0 + 1)) := mul_le_mul_of_nonneg_left hdist.le hM'
    _ < (max M 0 + 1) * (ε / (max M 0 + 1)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Transformed radial power base
`x₁ ^ (1 - n) + (1 - n) * ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1))` appearing inside Eq. (9). -/
def coprecipRadiusBase (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t x₁ τ : ℝ) : ℝ :=
  x₁ ^ (1 - n) + (1 - n) * ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1))

/-- Definitional equality unfolding `coprecipRadiusBase`. -/
theorem coprecipRadiusBase_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t x₁ τ : ℝ) :
    coprecipRadiusBase G₁ G₂ n c t x₁ τ =
      x₁ ^ (1 - n) + (1 - n) * ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1)) := rfl

/-- Pointwise evaluation formula for `coprecipRadiusBase`. -/
@[simp, grind =]
theorem coprecipRadiusBase_apply (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t x₁ τ : ℝ) :
    coprecipRadiusBase G₁ G₂ n c t x₁ τ =
      x₁ ^ (1 - n) + (1 - n) * ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1)) := rfl

/-- At `τ = t`, `coprecipRadiusBase` reduces to `x₁ ^ (1 - n)`. -/
theorem coprecipRadiusBase_self (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t x₁ : ℝ) :
    coprecipRadiusBase G₁ G₂ n c t x₁ t = x₁ ^ (1 - n) := by
  simp [coprecipRadiusBase_apply]

/-- Positivity of `coprecipRadiusBase` for `x₁ > 0`, `t ≤ τ`, `n < 1`, and nonnegative
integrated growth rate. -/
theorem coprecipRadiusBase_pos_of_nonneg {G₁ G₂ : ℝ → ℝ} {n : ℝ} {c : ℝ → Fin 2 → ℝ}
    {t x₁ τ : ℝ} (hx₁ : 0 < x₁) (hn : n < 1) (htτ : t ≤ τ)
    (hG_nn : ∀ s ∈ Icc t τ, 0 ≤ G₁ (c s 0) + G₂ (c s 1)) :
    0 < coprecipRadiusBase G₁ G₂ n c t x₁ τ := by
  rw [coprecipRadiusBase_apply]
  have hp : 0 < x₁ ^ (1 - n) := Real.rpow_pos_of_pos hx₁ _
  have hint : 0 ≤ ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1)) :=
    intervalIntegral.integral_nonneg htτ hG_nn
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  positivity

/-- Analytical radial characteristic `ξ₁ᶜ[t, x](τ)` (Section 3, Eq. (9)):
`(x 0 ^ (1 - n) + (1 - n) * ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1))) ^ (1 / (1 - n))`. -/
def coprecipCharRadius (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : ℝ :=
  (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) ^ (1 / (1 - n))

/-- Definitional equality unfolding `coprecipCharRadius`. -/
theorem coprecipCharRadius_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    coprecipCharRadius G₁ G₂ n c t x τ =
      (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) ^ (1 / (1 - n)) := rfl

/-- Pointwise evaluation formula for `coprecipCharRadius`. -/
@[simp, grind =]
theorem coprecipCharRadius_apply (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    coprecipCharRadius G₁ G₂ n c t x τ =
      (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) ^ (1 / (1 - n)) := rfl

/-- Initial identity `coprecipCharRadius G₁ G₂ n c t x t = x 0` for `0 < x 0` and `n ≠ 1`. -/
theorem coprecipCharRadius_self {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1)
    (c : ℝ → Fin 2 → ℝ) (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    coprecipCharRadius G₁ G₂ n c t x t = x 0 := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  rw [coprecipCharRadius_apply, coprecipRadiusBase_self, ← Real.rpow_mul hx0.le,
    mul_one_div_cancel h1n, Real.rpow_one]

/-- Positivity of `coprecipCharRadius` whenever `coprecipRadiusBase` is positive. -/
theorem coprecipCharRadius_pos {G₁ G₂ : ℝ → ℝ} {n : ℝ} {c : ℝ → Fin 2 → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
    (hbase : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) τ) :
    0 < coprecipCharRadius G₁ G₂ n c t x τ :=
  Real.rpow_pos_of_pos hbase _

/-- Power cancellation `(coprecipCharRadius ... τ) ^ (1 - n) = coprecipRadiusBase ... τ` when
`coprecipRadiusBase` is positive and `n ≠ 1`. -/
theorem coprecipCharRadius_rpow_one_sub {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1)
    {c : ℝ → Fin 2 → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
    (hbase : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) τ) :
    (coprecipCharRadius G₁ G₂ n c t x τ) ^ (1 - n) =
      coprecipRadiusBase G₁ G₂ n c t (x 0) τ := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  rw [coprecipCharRadius_apply, ← Real.rpow_mul hbase.le, one_div_mul_cancel h1n, Real.rpow_one]

/-- Analytical volume-fraction characteristic `ξ₂ᶜ[t, x](τ)` (Section 3, Eq. (10)). -/
def coprecipCharFraction (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : ℝ :=
  3 * (∫ ω in t..τ,
    (G₁ (c ω 0) / (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n)) *
      Real.exp (-3 * ∫ η in ω..τ,
        (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n))) +
  x 1 * Real.exp (-3 * ∫ η in t..τ,
    (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n))

/-- Definitional equality unfolding `coprecipCharFraction`. -/
theorem coprecipCharFraction_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    coprecipCharFraction G₁ G₂ n c t x τ =
      3 * (∫ ω in t..τ,
        (G₁ (c ω 0) / (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n)) *
          Real.exp (-3 * ∫ η in ω..τ,
            (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n))) +
      x 1 * Real.exp (-3 * ∫ η in t..τ,
        (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n)) := rfl

/-- Pointwise evaluation formula for `coprecipCharFraction`. -/
@[simp, grind =]
theorem coprecipCharFraction_apply (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    coprecipCharFraction G₁ G₂ n c t x τ =
      3 * (∫ ω in t..τ,
        (G₁ (c ω 0) / (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n)) *
          Real.exp (-3 * ∫ η in ω..τ,
            (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n))) +
      x 1 * Real.exp (-3 * ∫ η in t..τ,
        (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n)) := rfl

/-- Initial identity `coprecipCharFraction G₁ G₂ n c t x t = x 1`. -/
theorem coprecipCharFraction_self (G₁ G₂ : ℝ → ℝ) (n : ℝ)
    (c : ℝ → Fin 2 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coprecipCharFraction G₁ G₂ n c t x t = x 1 := by
  simp [coprecipCharFraction_apply]

/-- Two-dimensional analytical characteristic flow `ξᶜ[t, x](τ)` for coprecipitation kinetics
(Section 3, Eqs. (9)–(10)). -/
def coprecipCharFlow (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[coprecipCharRadius G₁ G₂ n c t x τ, coprecipCharFraction G₁ G₂ n c t x τ]

/-- Definitional equality unfolding `coprecipCharFlow`. -/
theorem coprecipCharFlow_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    coprecipCharFlow G₁ G₂ n c t x τ =
      !₂[coprecipCharRadius G₁ G₂ n c t x τ, coprecipCharFraction G₁ G₂ n c t x τ] := rfl

/-- First (radius) coordinate of `coprecipCharFlow`. -/
@[simp, grind =]
theorem coprecipCharFlow_apply_zero (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    coprecipCharFlow G₁ G₂ n c t x τ 0 = coprecipCharRadius G₁ G₂ n c t x τ := rfl

/-- Second (composition) coordinate of `coprecipCharFlow`. -/
@[simp, grind =]
theorem coprecipCharFlow_apply_one (G₁ G₂ : ℝ → ℝ) (n : ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    coprecipCharFlow G₁ G₂ n c t x τ 1 = coprecipCharFraction G₁ G₂ n c t x τ := rfl

/-- Initial identity `coprecipCharFlow G₁ G₂ n c t x t = x` for `0 < x 0` and `n ≠ 1`. -/
@[simp]
theorem coprecipCharFlow_self {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1)
    (c : ℝ → Fin 2 → ℝ) (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    coprecipCharFlow G₁ G₂ n c t x t = x := by
  ext i
  fin_cases i
  · exact coprecipCharRadius_self hn c t hx0
  · exact coprecipCharFraction_self G₁ G₂ n c t x

/-- **Time derivative of `coprecipCharRadius` (Eq. (9) solves radial ODE (4)/(8))**:
if `n ≠ 1`, `s ↦ G₁ (c s 0) + G₂ (c s 1)` is continuous on `ℝ`, and
`0 < coprecipRadiusBase G₁ G₂ n c t (x 0) τ`, then `s ↦ coprecipCharRadius G₁ G₂ n c t x s`
has derivative `(G₁ (c τ 0) + G₂ (c τ 1)) / (coprecipCharRadius G₁ G₂ n c t x τ) ^ (-n)` at `τ`. -/
theorem hasDerivAt_coprecipCharRadius
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG_cont : Continuous (fun s ↦ G₁ (c s 0) + G₂ (c s 1)))
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
    (hbase : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) τ) :
    HasDerivAt (fun s ↦ coprecipCharRadius G₁ G₂ n c t x s)
      ((G₁ (c τ 0) + G₂ (c τ 1)) / (coprecipCharRadius G₁ G₂ n c t x τ) ^ (-n)) τ := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  have hint : HasDerivAt (fun s ↦ ∫ u in t..s, (G₁ (c u 0) + G₂ (c u 1)))
      (G₁ (c τ 0) + G₂ (c τ 1)) τ :=
    intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable t τ)
      (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
  have hbase_deriv : HasDerivAt (fun s ↦ coprecipRadiusBase G₁ G₂ n c t (x 0) s)
      ((1 - n) * (G₁ (c τ 0) + G₂ (c τ 1))) τ :=
    (hint.const_mul (1 - n)).const_add ((x 0) ^ (1 - n))
  have hrpow := hbase_deriv.rpow_const (p := 1 / (1 - n)) (Or.inl hbase.ne')
  have heq_val :
      ((1 - n) * (G₁ (c τ 0) + G₂ (c τ 1))) * (1 / (1 - n)) *
          (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) ^ (1 / (1 - n) - 1) =
        (G₁ (c τ 0) + G₂ (c τ 1)) / (coprecipCharRadius G₁ G₂ n c t x τ) ^ (-n) := by
    rw [coprecipCharRadius_apply, ← Real.rpow_mul hbase.le]
    have hexp1 : 1 / (1 - n) - 1 = -(1 / (1 - n) * -n) := by field_simp; ring
    rw [hexp1, Real.rpow_neg hbase.le]
    field_simp
  rwa [heq_val] at hrpow

/-- **Time derivative of `coprecipCharFraction` (Eq. (10) solves composition ODE (4)/(8))**:
if `n ≠ 1`, `s ↦ G₁ (c s 0)` and `s ↦ G₂ (c s 1)` are continuous on `ℝ`, and
`0 < coprecipRadiusBase G₁ G₂ n c t (x 0) s` on `uIcc t τ`, then
`s ↦ coprecipCharFraction G₁ G₂ n c t x s` has derivative
`coprecipGrowthRate G₁ G₂ n (c τ) (coprecipCharFlow G₁ G₂ n c t x τ) 1` at `τ`. -/
theorem hasDerivAt_coprecipCharFraction
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
    (hbase_uIcc : ∀ s ∈ uIcc t τ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) s) :
    HasDerivAt (fun s ↦ coprecipCharFraction G₁ G₂ n c t x s)
      (coprecipGrowthRate G₁ G₂ n (c τ) (coprecipCharFlow G₁ G₂ n c t x τ) 1) τ := by
  have hG_sum_cont : Continuous (fun s ↦ G₁ (c s 0) + G₂ (c s 1)) := hG₁_cont.add hG₂_cont
  have hbase_cont : Continuous (fun s ↦ coprecipRadiusBase G₁ G₂ n c t (x 0) s) := by
    refine continuous_const.add (continuous_const.mul ?_)
    exact intervalIntegral.continuous_primitive (fun a b ↦ hG_sum_cont.intervalIntegrable a b) t
  have hbase_τ : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) τ := hbase_uIcc τ right_mem_uIcc
  have hbase_nhds : ∀ᶠ s in 𝓝 τ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) s :=
    ContinuousAt.eventually_lt continuousAt_const hbase_cont.continuousAt hbase_τ
  let rpowTerm : ℝ → ℝ := fun s ↦ (coprecipCharRadius G₁ G₂ n c t x s) ^ (1 - n)
  have hrpowTerm_eq_on : EqOn rpowTerm (coprecipRadiusBase G₁ G₂ n c t (x 0)) (uIcc t τ) :=
    fun s hs ↦ coprecipCharRadius_rpow_one_sub hn (hbase_uIcc s hs)
  have hrpowTerm_ev : rpowTerm =ᶠ[𝓝 τ] coprecipRadiusBase G₁ G₂ n c t (x 0) :=
    hbase_nhds.mono fun s hs ↦ coprecipCharRadius_rpow_one_sub hn hs
  have hrpowTerm_cont_at : ContinuousAt rpowTerm τ :=
    hbase_cont.continuousAt.congr hrpowTerm_ev.symm
  have hrpowTerm_ne_on : ∀ s ∈ uIcc t τ, rpowTerm s ≠ 0 :=
    fun s hs ↦ (hrpowTerm_eq_on hs ▸ hbase_uIcc s hs).ne'
  have hrpowTerm_ne_τ : rpowTerm τ ≠ 0 := hrpowTerm_ne_on τ right_mem_uIcc
  let A : ℝ → ℝ := fun η ↦ (G₁ (c η 0) + G₂ (c η 1)) / rpowTerm η
  let B : ℝ → ℝ := fun ω ↦ G₁ (c ω 0) / rpowTerm ω
  have hA_cont_on : ContinuousOn A (uIcc t τ) :=
    hG_sum_cont.continuousOn.div (hbase_cont.continuousOn.congr hrpowTerm_eq_on) hrpowTerm_ne_on
  have hA_int : ∀ a b, a ∈ uIcc t τ → b ∈ uIcc t τ → IntervalIntegrable A volume a b :=
    fun a b ha hb ↦ (hA_cont_on.mono (uIcc_subset_uIcc ha hb)).intervalIntegrable
  have hA_cont_at : ContinuousAt A τ :=
    hG_sum_cont.continuousAt.div hrpowTerm_cont_at hrpowTerm_ne_τ
  have hB_cont_on : ContinuousOn B (uIcc t τ) :=
    hG₁_cont.continuousOn.div (hbase_cont.continuousOn.congr hrpowTerm_eq_on) hrpowTerm_ne_on
  have hB_cont_at : ContinuousAt B τ :=
    hG₁_cont.continuousAt.div hrpowTerm_cont_at hrpowTerm_ne_τ
  let E : ℝ → ℝ := fun s ↦ Real.exp (-3 * ∫ η in t..s, A η)
  have hE_cont_on : ContinuousOn E (uIcc t τ) :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := (-3 : ℝ))).mul (continuousOn_intervalIntegral_right hA_cont_on))
  have hopen_pos : IsOpen {s : ℝ | 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) s} :=
    isOpen_lt continuous_const hbase_cont
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := isCompact_uIcc.exists_thickening_subset_open hopen_pos hbase_uIcc
  have hthick_all : ∀ s ∈ Metric.ball τ δ, uIcc t s ⊆ Metric.thickening δ (uIcc t τ) := by
    intro s hs u hu
    rcases le_total t τ with htτ | hτt
    · rw [uIcc_of_le htτ]
      rcases le_total t s with hts | hst
      · rw [uIcc_of_le hts] at hu
        rw [Metric.mem_thickening_iff]
        by_cases huτ : u ≤ τ
        · exact ⟨u, ⟨hu.1, huτ⟩, by simpa using hδ_pos⟩
        · push Not at huτ
          refine ⟨τ, ⟨htτ, le_rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huτ)]
          rw [Metric.mem_ball, Real.dist_eq,
            abs_of_pos (sub_pos.mpr (huτ.trans_le hu.2))] at hs
          linarith [hu.2]
      · rw [uIcc_of_ge hst] at hu
        rw [Metric.mem_thickening_iff]
        refine ⟨t, ⟨le_rfl, htτ⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hst.trans htτ)),
          neg_sub] at hs
        linarith [hu.1]
    · rw [uIcc_of_ge hτt]
      rcases le_total s t with hst | hts
      · rw [uIcc_of_ge hst] at hu
        rw [Metric.mem_thickening_iff]
        by_cases hτu : τ ≤ u
        · exact ⟨u, ⟨hτu, hu.2⟩, by simpa using hδ_pos⟩
        · push Not at hτu
          refine ⟨τ, ⟨le_rfl, hτt⟩, ?_⟩
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτu.le), neg_sub]
          rw [Metric.mem_ball, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr (hu.1.trans hτu.le)), neg_sub] at hs
          linarith [hu.1]
      · rw [uIcc_of_le hts] at hu
        rw [Metric.mem_thickening_iff]
        refine ⟨t, ⟨hτt, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτt.trans hts))] at hs
        linarith [hu.2]
  have hball_pos : ∀ s ∈ Metric.ball τ δ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) s :=
    fun s hs ↦ hδ_sub (hthick_all s hs right_mem_uIcc)
  have hA_ball : ContinuousOn A (Metric.ball τ δ) := by
    refine hG_sum_cont.continuousOn.div ?_ ?_
    · exact hbase_cont.continuousOn.congr fun s hs ↦
        coprecipCharRadius_rpow_one_sub hn (hball_pos s hs)
    · intro s hs
      dsimp only [rpowTerm]
      rw [coprecipCharRadius_rpow_one_sub hn (hball_pos s hs)]
      exact (hball_pos s hs).ne'
  have hB_ball : ContinuousOn B (Metric.ball τ δ) := by
    refine hG₁_cont.continuousOn.div ?_ ?_
    · exact hbase_cont.continuousOn.congr fun s hs ↦
        coprecipCharRadius_rpow_one_sub hn (hball_pos s hs)
    · intro s hs
      dsimp only [rpowTerm]
      rw [coprecipCharRadius_rpow_one_sub hn (hball_pos s hs)]
      exact (hball_pos s hs).ne'
  have hE_deriv : HasDerivAt E (-3 * A τ * E τ) τ := by
    have hint : HasDerivAt (fun s ↦ ∫ η in t..s, A η) (A τ) τ :=
      intervalIntegral.integral_hasDerivAt_right (hA_int t τ left_mem_uIcc right_mem_uIcc)
        (hA_ball.stronglyMeasurableAtFilter Metric.isOpen_ball τ (Metric.mem_ball_self hδ_pos))
        hA_cont_at
    have hmul := (hint.const_mul (-3)).exp
    have hcoeff : -3 * A τ * E τ = Real.exp (-3 * ∫ η in t..τ, A η) * (-3 * A τ) := by
      dsimp [E]; ring
    rwa [hcoeff]
  have hE_ne : ∀ s, E s ≠ 0 := fun s ↦ Real.exp_ne_zero _
  let J : ℝ → ℝ := fun s ↦ ∫ ω in t..s, B ω * (E ω)⁻¹
  have hBE_cont_on : ContinuousOn (fun ω ↦ B ω * (E ω)⁻¹) (uIcc t τ) :=
    hB_cont_on.mul (hE_cont_on.inv₀ fun ω _ ↦ hE_ne ω)
  have hBE_cont_at : ContinuousAt (fun ω ↦ B ω * (E ω)⁻¹) τ :=
    hB_cont_at.mul (hE_deriv.continuousAt.inv₀ (hE_ne τ))
  have hA_int_ball : ∀ a ∈ Metric.ball τ δ, ∀ b ∈ Metric.ball τ δ,
      IntervalIntegrable A volume a b := by
    intro a ha b hb
    have hsub : uIcc a b ⊆ Metric.ball τ δ := by
      intro u hu
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
      rcases mem_uIcc.mp hu with ⟨hau, hub⟩ | ⟨hbu, hua⟩ <;>
        exact ⟨by linarith, by linarith⟩
    exact (hA_ball.mono hsub).intervalIntegrable
  have hE_ball : ContinuousOn E (Metric.ball τ δ) := by
    have hint_ball : ContinuousOn (fun s ↦ ∫ η in t..s, A η) (Metric.ball τ δ) := by
      rw [Metric.continuousOn_iff]
      intro s₁ hs₁ ε hε
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
        Metric.nhds_basis_ball.mem_iff.mp (Metric.isOpen_ball.mem_nhds hs₁)
      have hcb_sub : Metric.closedBall s₁ (r₁ / 2) ⊆ Metric.ball τ δ :=
        (Metric.closedBall_subset_ball (half_lt_self hr₁_pos)).trans hr₁_sub
      obtain ⟨M, hM⟩ := (isCompact_closedBall (x := s₁) (r := r₁ / 2)).exists_bound_of_continuousOn
        (hA_ball.mono hcb_sub)
      have hM' : 0 ≤ max M 0 := le_max_right M 0
      refine ⟨min (r₁ / 2) (ε / (max M 0 + 1)), by positivity, fun s₂ hs₂ hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hdist_r : |s₂ - s₁| ≤ r₁ / 2 := (lt_of_lt_of_le hdist (min_le_left _ _)).le
      have hdist_e : |s₂ - s₁| < ε / (max M 0 + 1) :=
        lt_of_lt_of_le hdist (min_le_right _ _)
      have hsplit : (∫ η in t..s₂, A η) - (∫ η in t..s₁, A η) = ∫ η in s₁..s₂, A η := by
        have hA_s₁ : ContinuousOn A (uIcc t s₁) := by
          refine hG_sum_cont.continuousOn.div ?_ ?_
          · exact hbase_cont.continuousOn.congr fun u hu ↦
              coprecipCharRadius_rpow_one_sub hn (hδ_sub (hthick_all s₁ hs₁ hu))
          · intro u hu
            change (coprecipCharRadius G₁ G₂ n c t x u) ^ (1 - n) ≠ 0
            rw [coprecipCharRadius_rpow_one_sub hn (hδ_sub (hthick_all s₁ hs₁ hu))]
            exact (hδ_sub (hthick_all s₁ hs₁ hu)).ne'
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          hA_s₁.intervalIntegrable (hA_int_ball s₁ hs₁ s₂ hs₂)
        linarith
      rw [hsplit]
      have hle : ‖∫ η in s₁..s₂, A η‖ ≤ max M 0 * |s₂ - s₁| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
        have hu_cb : u ∈ Metric.closedBall s₁ (r₁ / 2) := by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          rw [abs_le] at hdist_r
          rcases mem_uIcc.mp (Set.uIoc_subset_uIcc hu) with ⟨hs₁u, hus₂⟩ | ⟨hs₂u, hus₁⟩ <;>
            exact ⟨by linarith, by linarith⟩
        exact (hM u hu_cb).trans (le_max_left M 0)
      rw [Real.norm_eq_abs] at hle
      calc |∫ η in s₁..s₂, A η|
        _ ≤ max M 0 * |s₂ - s₁| := hle
        _ ≤ max M 0 * (ε / (max M 0 + 1)) := mul_le_mul_of_nonneg_left hdist_e.le hM'
        _ < (max M 0 + 1) * (ε / (max M 0 + 1)) := by gcongr; linarith
        _ = ε := mul_div_cancel₀ ε (by linarith)
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := (-3 : ℝ))).mul hint_ball)
  have hBE_ball : ContinuousOn (fun ω ↦ B ω * (E ω)⁻¹) (Metric.ball τ δ) :=
    hB_ball.mul (hE_ball.inv₀ fun ω _ ↦ hE_ne ω)
  have hJ_deriv : HasDerivAt J (B τ * (E τ)⁻¹) τ :=
    intervalIntegral.integral_hasDerivAt_right hBE_cont_on.intervalIntegrable
      (hBE_ball.stronglyMeasurableAtFilter Metric.isOpen_ball τ (Metric.mem_ball_self hδ_pos))
      hBE_cont_at
  have hprod : HasDerivAt (fun s ↦ E s * (3 * J s + x 1))
      ((-3 * A τ * E τ) * (3 * J τ + x 1) + E τ * (3 * (B τ * (E τ)⁻¹))) τ :=
    hE_deriv.mul ((hJ_deriv.const_mul 3).add_const (x 1))
  have hev_eq : (fun s ↦ E s * (3 * J s + x 1)) =ᶠ[𝓝 τ] coprecipCharFraction G₁ G₂ n c t x := by
    filter_upwards [Metric.ball_mem_nhds τ hδ_pos] with s hs
    have hA_ts : ContinuousOn A (uIcc t s) := by
      refine hG_sum_cont.continuousOn.div ?_ ?_
      · exact hbase_cont.continuousOn.congr fun u hu ↦
          coprecipCharRadius_rpow_one_sub hn (hδ_sub (hthick_all s hs hu))
      · intro u hu
        change (coprecipCharRadius G₁ G₂ n c t x u) ^ (1 - n) ≠ 0
        rw [coprecipCharRadius_rpow_one_sub hn (hδ_sub (hthick_all s hs hu))]
        exact (hδ_sub (hthick_all s hs hu)).ne'
    rw [coprecipCharFraction_apply]
    have hj_mul : J s * E s =
        ∫ ω in t..s, B ω * Real.exp (-3 * ∫ η in ω..s, A η) := by
      dsimp only [J]
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun ω hω ↦ ?_
      dsimp only [E]
      rw [mul_assoc, ← Real.exp_neg, ← Real.exp_add]
      congr 2
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hA_ts.mono (uIcc_subset_uIcc left_mem_uIcc hω)).intervalIntegrable (μ := volume))
        ((hA_ts.mono (uIcc_subset_uIcc hω right_mem_uIcc)).intervalIntegrable (μ := volume))
      linarith
    calc E s * (3 * J s + x 1)
      _ = 3 * (J s * E s) + x 1 * E s := by ring
      _ = 3 * (∫ ω in t..s, B ω * Real.exp (-3 * ∫ η in ω..s, A η)) + x 1 * E s := by
          rw [hj_mul]
  have hd_frac := hprod.congr_of_eventuallyEq hev_eq.symm
  have heq_val :
      (-3 * A τ * E τ) * (3 * J τ + x 1) + E τ * (3 * (B τ * (E τ)⁻¹)) =
        coprecipGrowthRate G₁ G₂ n (c τ) (coprecipCharFlow G₁ G₂ n c t x τ) 1 := by
    have hself : E τ * (3 * J τ + x 1) = coprecipCharFraction G₁ G₂ n c t x τ := hev_eq.self_of_nhds
    have hinv_cancel : E τ * (B τ * (E τ)⁻¹) = B τ := by
      rw [mul_left_comm, mul_inv_cancel₀ (hE_ne τ), mul_one]
    calc (-3 * A τ * E τ) * (3 * J τ + x 1) + E τ * (3 * (B τ * (E τ)⁻¹))
      _ = 3 * (E τ * (B τ * (E τ)⁻¹)) - 3 * A τ * (E τ * (3 * J τ + x 1)) := by ring
      _ = 3 * B τ - 3 * A τ * coprecipCharFraction G₁ G₂ n c t x τ := by
          rw [hinv_cancel, hself]
      _ = coprecipGrowthRate G₁ G₂ n (c τ) (coprecipCharFlow G₁ G₂ n c t x τ) 1 := by
          simp only [coprecipGrowthRate_apply_one, coprecipCharFlow_apply_zero,
            coprecipCharFlow_apply_one, B, A, rpowTerm]
          ring
  rwa [heq_val] at hd_frac

/-- **Closed-form integrating-factor identity**:
`exp (-3 * ∫ η in ω..τ, (G₁ (c η 0) + G₂ (c η 1)) /`
`(coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n)) =`
`(coprecipCharRadius G₁ G₂ n c t x ω / coprecipCharRadius G₁ G₂ n c t x τ) ^ 3`
whenever `n ≠ 1`, `s ↦ G₁ (c s 0) + G₂ (c s 1)` is continuous, and `coprecipRadiusBase` is
positive on `uIcc ω τ`. -/
theorem exp_neg_three_integral_eq_rpow_cube
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG_cont : Continuous (fun s ↦ G₁ (c s 0) + G₂ (c s 1)))
    {t ω τ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hbase_uIcc : ∀ s ∈ uIcc ω τ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) s) :
    Real.exp (-3 * ∫ η in ω..τ,
      (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n)) =
      (coprecipCharRadius G₁ G₂ n c t x ω / coprecipCharRadius G₁ G₂ n c t x τ) ^ 3 := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  have hbase_cont : Continuous (fun s ↦ coprecipRadiusBase G₁ G₂ n c t (x 0) s) := by
    refine continuous_const.add (continuous_const.mul ?_)
    exact intervalIntegral.continuous_primitive (fun a b ↦ hG_cont.intervalIntegrable a b) t
  have hbase_deriv : ∀ s ∈ uIcc ω τ,
      HasDerivAt (fun u ↦ coprecipRadiusBase G₁ G₂ n c t (x 0) u)
        ((1 - n) * (G₁ (c s 0) + G₂ (c s 1))) s := by
    intro s _
    have hint : HasDerivAt (fun u ↦ ∫ r in t..u, (G₁ (c r 0) + G₂ (c r 1)))
        (G₁ (c s 0) + G₂ (c s 1)) s :=
      intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable t s)
        (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
    exact (hint.const_mul (1 - n)).const_add ((x 0) ^ (1 - n))
  have hlog_deriv : ∀ s ∈ uIcc ω τ,
      HasDerivAt (fun u ↦ Real.log (coprecipRadiusBase G₁ G₂ n c t (x 0) u))
        ((1 - n) * ((G₁ (c s 0) + G₂ (c s 1)) /
          (coprecipCharRadius G₁ G₂ n c t x s) ^ (1 - n))) s := by
    intro s hs
    have hd := (hbase_deriv s hs).log (hbase_uIcc s hs).ne'
    rw [coprecipCharRadius_rpow_one_sub hn (hbase_uIcc s hs)]
    have heq : ((1 - n) * (G₁ (c s 0) + G₂ (c s 1))) / coprecipRadiusBase G₁ G₂ n c t (x 0) s =
        (1 - n) * ((G₁ (c s 0) + G₂ (c s 1)) / coprecipRadiusBase G₁ G₂ n c t (x 0) s) := by ring
    rwa [heq] at hd
  have hint_cont : ContinuousOn
      (fun s ↦ (1 - n) * ((G₁ (c s 0) + G₂ (c s 1)) /
        (coprecipCharRadius G₁ G₂ n c t x s) ^ (1 - n))) (uIcc ω τ) := by
    refine continuousOn_const.mul (hG_cont.continuousOn.div ?_ ?_)
    · exact hbase_cont.continuousOn.congr fun s hs ↦
        coprecipCharRadius_rpow_one_sub hn (hbase_uIcc s hs)
    · intro s hs
      rw [coprecipCharRadius_rpow_one_sub hn (hbase_uIcc s hs)]
      exact (hbase_uIcc s hs).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    hlog_deriv hint_cont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  have hint_val :
      (∫ η in ω..τ, (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n)) =
        (Real.log (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) -
          Real.log (coprecipRadiusBase G₁ G₂ n c t (x 0) ω)) / (1 - n) := by
    rw [← hftc, mul_div_cancel_left₀ _ h1n]
  have hbase_ω : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) ω := hbase_uIcc ω left_mem_uIcc
  have hbase_τ : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) τ := hbase_uIcc τ right_mem_uIcc
  rw [hint_val]
  have hexp_alg :
      -3 * ((Real.log (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) -
          Real.log (coprecipRadiusBase G₁ G₂ n c t (x 0) ω)) / (1 - n)) =
        ((3 : ℕ) : ℝ) *
            (Real.log (coprecipRadiusBase G₁ G₂ n c t (x 0) ω) * (1 / (1 - n))) +
          -(((3 : ℕ) : ℝ) *
            (Real.log (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) * (1 / (1 - n)))) := by
    norm_num
    field_simp
    ring
  rw [hexp_alg, Real.exp_add, Real.exp_nat_mul, ← Real.rpow_def_of_pos hbase_ω,
    Real.exp_neg, Real.exp_nat_mul, ← Real.rpow_def_of_pos hbase_τ,
    ← div_eq_mul_inv, div_pow, coprecipCharRadius_apply, coprecipCharRadius_apply]

/-- **Exact semigroup / cocycle property** of the analytical coprecipitation characteristic flow
`coprecipCharFlow` (Section 4, line 196):
`coprecipCharFlow G₁ G₂ n c s (coprecipCharFlow G₁ G₂ n c t x s) τ =`
`coprecipCharFlow G₁ G₂ n c t x τ`. -/
theorem coprecipCharFlow_comp
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun r ↦ G₁ (c r 0)))
    (hG₂_cont : Continuous (fun r ↦ G₂ (c r 1)))
    {t s τ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hbase_ts : ∀ η ∈ uIcc t s, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) η)
    (hbase_sτ : ∀ η ∈ uIcc s τ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) η) :
    coprecipCharFlow G₁ G₂ n c s (coprecipCharFlow G₁ G₂ n c t x s) τ =
      coprecipCharFlow G₁ G₂ n c t x τ := by
  have hG_sum_cont : Continuous (fun r ↦ G₁ (c r 0) + G₂ (c r 1)) := hG₁_cont.add hG₂_cont
  have hbase_ts_pt : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) s := hbase_ts s right_mem_uIcc
  have hbase_eq : ∀ η : ℝ,
      coprecipRadiusBase G₁ G₂ n c s (coprecipCharRadius G₁ G₂ n c t x s) η =
        coprecipRadiusBase G₁ G₂ n c t (x 0) η := by
    intro η
    rw [coprecipRadiusBase_apply, coprecipCharRadius_rpow_one_sub hn hbase_ts_pt,
      coprecipRadiusBase_apply, coprecipRadiusBase_apply, add_assoc, ← mul_add,
      intervalIntegral.integral_add_adjacent_intervals
        (hG_sum_cont.intervalIntegrable t s) (hG_sum_cont.intervalIntegrable s η)]
  have hrad_eq : ∀ η : ℝ,
      coprecipCharRadius G₁ G₂ n c s (coprecipCharFlow G₁ G₂ n c t x s) η =
        coprecipCharRadius G₁ G₂ n c t x η := by
    intro η
    rw [coprecipCharRadius_apply, coprecipCharFlow_apply_zero, hbase_eq η, coprecipCharRadius_apply]
  have hbase_cont : Continuous (fun r ↦ coprecipRadiusBase G₁ G₂ n c t (x 0) r) :=
    continuous_const.add (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hG_sum_cont.intervalIntegrable a b) t))
  let A : ℝ → ℝ := fun η ↦
    (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n)
  let B : ℝ → ℝ := fun ω ↦
    G₁ (c ω 0) / (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n)
  have hA_ts : ContinuousOn A (uIcc t s) := by
    refine hG_sum_cont.continuousOn.div ?_ ?_
    · exact hbase_cont.continuousOn.congr fun η hη ↦
        coprecipCharRadius_rpow_one_sub hn (hbase_ts η hη)
    · intro η hη
      rw [coprecipCharRadius_rpow_one_sub hn (hbase_ts η hη)]
      exact (hbase_ts η hη).ne'
  have hA_sτ : ContinuousOn A (uIcc s τ) := by
    refine hG_sum_cont.continuousOn.div ?_ ?_
    · exact hbase_cont.continuousOn.congr fun η hη ↦
        coprecipCharRadius_rpow_one_sub hn (hbase_sτ η hη)
    · intro η hη
      rw [coprecipCharRadius_rpow_one_sub hn (hbase_sτ η hη)]
      exact (hbase_sτ η hη).ne'
  have hB_ts : ContinuousOn B (uIcc t s) := by
    refine hG₁_cont.continuousOn.div ?_ ?_
    · exact hbase_cont.continuousOn.congr fun ω hω ↦
        coprecipCharRadius_rpow_one_sub hn (hbase_ts ω hω)
    · intro ω hω
      rw [coprecipCharRadius_rpow_one_sub hn (hbase_ts ω hω)]
      exact (hbase_ts ω hω).ne'
  have hB_sτ : ContinuousOn B (uIcc s τ) := by
    refine hG₁_cont.continuousOn.div ?_ ?_
    · exact hbase_cont.continuousOn.congr fun ω hω ↦
        coprecipCharRadius_rpow_one_sub hn (hbase_sτ ω hω)
    · intro ω hω
      rw [coprecipCharRadius_rpow_one_sub hn (hbase_sτ ω hω)]
      exact (hbase_sτ ω hω).ne'
  have hE_ts : ContinuousOn (fun ω ↦ Real.exp (-3 * ∫ η in ω..s, A η)) (uIcc t s) := by
    refine (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := (-3 : ℝ))).mul
        ((continuousOn_const (c := ∫ η in t..s, A η)).sub
          (continuousOn_intervalIntegral_right hA_ts)))).congr
      fun ω hω ↦ ?_
    change Real.exp (-3 * ∫ η in ω..s, A η) =
      Real.exp (-3 * ((∫ η in t..s, A η) - ∫ η in t..ω, A η))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hA_ts.mono (uIcc_subset_uIcc left_mem_uIcc hω)).intervalIntegrable (μ := volume))
      ((hA_ts.mono (uIcc_subset_uIcc hω right_mem_uIcc)).intervalIntegrable (μ := volume))
    congr 2; linarith
  have hE_sτ : ContinuousOn (fun ω ↦ Real.exp (-3 * ∫ η in ω..τ, A η)) (uIcc s τ) := by
    refine (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := (-3 : ℝ))).mul
        ((continuousOn_const (c := ∫ η in s..τ, A η)).sub
          (continuousOn_intervalIntegral_right hA_sτ)))).congr
      fun ω hω ↦ ?_
    change Real.exp (-3 * ∫ η in ω..τ, A η) =
      Real.exp (-3 * ((∫ η in s..τ, A η) - ∫ η in s..ω, A η))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hA_sτ.mono (uIcc_subset_uIcc left_mem_uIcc hω)).intervalIntegrable (μ := volume))
      ((hA_sτ.mono (uIcc_subset_uIcc hω right_mem_uIcc)).intervalIntegrable (μ := volume))
    congr 2; linarith
  ext i
  fin_cases i
  · dsimp only [Fin.zero_eta]
    exact hrad_eq τ
  · rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]
    simp only [coprecipCharFlow_apply_one, coprecipCharFraction_apply, hrad_eq]
    change 3 * (∫ ω in s..τ, B ω * Real.exp (-3 * ∫ η in ω..τ, A η)) +
        (3 * (∫ ω in t..s, B ω * Real.exp (-3 * ∫ η in ω..s, A η)) +
          x 1 * Real.exp (-3 * ∫ η in t..s, A η)) *
          Real.exp (-3 * ∫ η in s..τ, A η) =
      3 * (∫ ω in t..τ, B ω * Real.exp (-3 * ∫ η in ω..τ, A η)) +
        x 1 * Real.exp (-3 * ∫ η in t..τ, A η)
    have hexp_tsτ :
        Real.exp (-3 * ∫ η in t..s, A η) * Real.exp (-3 * ∫ η in s..τ, A η) =
          Real.exp (-3 * ∫ η in t..τ, A η) := by
      rw [← Real.exp_add]
      congr 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hA_ts.intervalIntegrable (μ := volume)) (hA_sτ.intervalIntegrable (μ := volume))
      linarith
    have hint_mul :
        (∫ ω in t..s, B ω * Real.exp (-3 * ∫ η in ω..s, A η)) *
            Real.exp (-3 * ∫ η in s..τ, A η) =
          ∫ ω in t..s, B ω * Real.exp (-3 * ∫ η in ω..τ, A η) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun ω hω ↦ ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hA_ts.mono (uIcc_subset_uIcc hω right_mem_uIcc)).intervalIntegrable (μ := volume))
        (hA_sτ.intervalIntegrable (μ := volume))
      linarith
    have hint_ts : IntervalIntegrable (fun ω ↦ B ω * Real.exp (-3 * ∫ η in ω..τ, A η)) volume t s :=
      ((hB_ts.mul (hE_ts.mul continuousOn_const)).congr fun ω hω ↦ by
        change B ω * Real.exp (-3 * ∫ η in ω..τ, A η) =
          B ω * (Real.exp (-3 * ∫ η in ω..s, A η) * Real.exp (-3 * ∫ η in s..τ, A η))
        rw [← Real.exp_add]
        congr 2
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hA_ts.mono (uIcc_subset_uIcc hω right_mem_uIcc)).intervalIntegrable (μ := volume))
          (hA_sτ.intervalIntegrable (μ := volume))
        linarith).intervalIntegrable (μ := volume)
    have hint_sτ : IntervalIntegrable (fun ω ↦ B ω * Real.exp (-3 * ∫ η in ω..τ, A η)) volume s τ :=
      (hB_sτ.mul hE_sτ).intervalIntegrable (μ := volume)
    have hint_split := intervalIntegral.integral_add_adjacent_intervals hint_ts hint_sτ
    calc 3 * (∫ ω in s..τ, B ω * Real.exp (-3 * ∫ η in ω..τ, A η)) +
            (3 * (∫ ω in t..s, B ω * Real.exp (-3 * ∫ η in ω..s, A η)) +
              x 1 * Real.exp (-3 * ∫ η in t..s, A η)) *
              Real.exp (-3 * ∫ η in s..τ, A η)
      _ = 3 * ((∫ ω in t..s, B ω * Real.exp (-3 * ∫ η in ω..τ, A η)) +
            (∫ ω in s..τ, B ω * Real.exp (-3 * ∫ η in ω..τ, A η))) +
            x 1 * (Real.exp (-3 * ∫ η in t..s, A η) * Real.exp (-3 * ∫ η in s..τ, A η)) := by
          rw [add_mul, mul_assoc 3, hint_mul]; ring
      _ = 3 * (∫ ω in t..τ, B ω * Real.exp (-3 * ∫ η in ω..τ, A η)) +
            x 1 * Real.exp (-3 * ∫ η in t..τ, A η) := by
          rw [hint_split, hexp_tsτ]

/-- **Forward invariance of the composition interval `[0, 1]`**: for `t ≤ τ`, `n < 1`,
continuous nonnegative growth rates `G₁, G₂ ≥ 0`, and `x 0 > 0`, `x 1 ∈ [0, 1]`, we have
`coprecipCharFraction G₁ G₂ n c t x τ ∈ Icc 0 1`. -/
theorem coprecipCharFraction_mem_Icc
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n < 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {t τ : ℝ} (htτ : t ≤ τ)
    (hG₁_nn : ∀ s ∈ Icc t τ, 0 ≤ G₁ (c s 0))
    (hG₂_nn : ∀ s ∈ Icc t τ, 0 ≤ G₂ (c s 1))
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) (hx1_0 : 0 ≤ x 1) (hx1_1 : x 1 ≤ 1) :
    coprecipCharFraction G₁ G₂ n c t x τ ∈ Icc 0 1 := by
  have hG_sum_cont : Continuous (fun s ↦ G₁ (c s 0) + G₂ (c s 1)) := hG₁_cont.add hG₂_cont
  have hbase_uIcc : ∀ s ∈ uIcc t τ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) s := by
    intro s hs
    rw [uIcc_of_le htτ] at hs
    exact coprecipRadiusBase_pos_of_nonneg hx0 hn hs.1
      (fun r hr ↦ add_nonneg (hG₁_nn r ⟨hr.1, hr.2.trans hs.2⟩) (hG₂_nn r ⟨hr.1, hr.2.trans hs.2⟩))
  have hbase_cont : Continuous (fun s ↦ coprecipRadiusBase G₁ G₂ n c t (x 0) s) :=
    continuous_const.add (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hG_sum_cont.intervalIntegrable a b) t))
  let A : ℝ → ℝ := fun η ↦
    (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n)
  let B : ℝ → ℝ := fun ω ↦
    G₁ (c ω 0) / (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n)
  have hA_cont : ContinuousOn A (uIcc t τ) := by
    refine hG_sum_cont.continuousOn.div ?_ ?_
    · exact hbase_cont.continuousOn.congr fun η hη ↦
        coprecipCharRadius_rpow_one_sub hn.ne (hbase_uIcc η hη)
    · intro η hη
      rw [coprecipCharRadius_rpow_one_sub hn.ne (hbase_uIcc η hη)]
      exact (hbase_uIcc η hη).ne'
  have hB_cont : ContinuousOn B (uIcc t τ) := by
    refine hG₁_cont.continuousOn.div ?_ ?_
    · exact hbase_cont.continuousOn.congr fun ω hω ↦
        coprecipCharRadius_rpow_one_sub hn.ne (hbase_uIcc ω hω)
    · intro ω hω
      rw [coprecipCharRadius_rpow_one_sub hn.ne (hbase_uIcc ω hω)]
      exact (hbase_uIcc ω hω).ne'
  have hE_cont : ContinuousOn (fun ω ↦ Real.exp (-3 * ∫ η in ω..τ, A η)) (uIcc t τ) := by
    have h1 :
        ContinuousOn (fun ω ↦ (-3 : ℝ) * ((∫ η in t..τ, A η) - ∫ η in t..ω, A η)) (uIcc t τ) :=
      (continuousOn_const (c := (-3 : ℝ))).mul
        ((continuousOn_const (c := ∫ η in t..τ, A η)).sub
          (continuousOn_intervalIntegral_right hA_cont))
    refine (Real.continuous_exp.comp_continuousOn h1).congr fun ω hω ↦ ?_
    change Real.exp (-3 * ∫ η in ω..τ, A η) =
      Real.exp (-3 * ((∫ η in t..τ, A η) - ∫ η in t..ω, A η))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hA_cont.mono (uIcc_subset_uIcc left_mem_uIcc hω)).intervalIntegrable (μ := volume))
      ((hA_cont.mono (uIcc_subset_uIcc hω right_mem_uIcc)).intervalIntegrable (μ := volume))
    congr 2; linarith
  let I_B : ℝ := ∫ ω in t..τ, B ω * Real.exp (-3 * ∫ η in ω..τ, A η)
  let I_A : ℝ := ∫ ω in t..τ, A ω * Real.exp (-3 * ∫ η in ω..τ, A η)
  let E_tτ : ℝ := Real.exp (-3 * ∫ η in t..τ, A η)
  have hfrac_eq : coprecipCharFraction G₁ G₂ n c t x τ = 3 * I_B + x 1 * E_tτ := rfl
  have hlow_int : 0 ≤ I_B := by
    refine intervalIntegral.integral_nonneg htτ fun ω hω ↦ ?_
    have hω' : ω ∈ uIcc t τ := by rwa [uIcc_of_le htτ]
    have hr_nn : 0 ≤ (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n) :=
      Real.rpow_nonneg (coprecipCharRadius_pos (hbase_uIcc ω hω')).le _
    exact mul_nonneg (div_nonneg (hG₁_nn ω hω) hr_nn) (Real.exp_nonneg _)
  have hE_nn : 0 ≤ E_tτ := Real.exp_nonneg _
  have hlow : 0 ≤ coprecipCharFraction G₁ G₂ n c t x τ := by
    rw [hfrac_eq]
    exact add_nonneg (mul_nonneg (by norm_num) hlow_int) (mul_nonneg hx1_0 hE_nn)
  have hdom_int : I_B ≤ I_A := by
    refine intervalIntegral.integral_mono_on htτ (hB_cont.mul hE_cont).intervalIntegrable
      (hA_cont.mul hE_cont).intervalIntegrable fun ω hω ↦ ?_
    have hω' : ω ∈ uIcc t τ := by rwa [uIcc_of_le htτ]
    have hr_nn : 0 ≤ (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n) :=
      Real.rpow_nonneg (coprecipCharRadius_pos (hbase_uIcc ω hω')).le _
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact div_le_div_of_nonneg_right (by linarith [hG₂_nn ω hω]) hr_nn
  have hrτ_pos : 0 < coprecipCharRadius G₁ G₂ n c t x τ :=
    coprecipCharRadius_pos (hbase_uIcc τ right_mem_uIcc)
  have hftc_exp : 3 * I_A = 1 - E_tτ := by
    have hcube_deriv : ∀ ω ∈ uIcc t τ,
        HasDerivAt (fun u ↦ (coprecipCharRadius G₁ G₂ n c t x u) ^ 3 /
          (coprecipCharRadius G₁ G₂ n c t x τ) ^ 3)
          (3 * (A ω * Real.exp (-3 * ∫ η in ω..τ, A η))) ω := by
      intro ω hω
      have hrω_pos : 0 < coprecipCharRadius G₁ G₂ n c t x ω :=
        coprecipCharRadius_pos (hbase_uIcc ω hω)
      have hrd := (hasDerivAt_coprecipCharRadius hn.ne hG_sum_cont (hbase_uIcc ω hω)).pow 3
      have hdiv : HasDerivAt (fun u ↦ (coprecipCharRadius G₁ G₂ n c t x u) ^ 3 /
          (coprecipCharRadius G₁ G₂ n c t x τ) ^ 3)
          ((3 : ℕ) * (coprecipCharRadius G₁ G₂ n c t x ω) ^ (3 - 1) *
            ((G₁ (c ω 0) + G₂ (c ω 1)) / (coprecipCharRadius G₁ G₂ n c t x ω) ^ (-n)) /
            (coprecipCharRadius G₁ G₂ n c t x τ) ^ 3) ω :=
        hrd.div_const ((coprecipCharRadius G₁ G₂ n c t x τ) ^ 3)
      have hexp_cube := exp_neg_three_integral_eq_rpow_cube hn.ne hG_sum_cont
        (fun η hη ↦ hbase_uIcc η (uIcc_subset_uIcc hω right_mem_uIcc hη))
      have hA_eq :
          A ω = (G₁ (c ω 0) + G₂ (c ω 1)) / (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n) :=
        rfl
      have heq_d :
          (3 : ℕ) * (coprecipCharRadius G₁ G₂ n c t x ω) ^ (3 - 1) *
            ((G₁ (c ω 0) + G₂ (c ω 1)) / (coprecipCharRadius G₁ G₂ n c t x ω) ^ (-n)) /
              (coprecipCharRadius G₁ G₂ n c t x τ) ^ 3 =
            3 * (A ω * Real.exp (-3 * ∫ η in ω..τ, A η)) := by
        rw [hexp_cube, hA_eq]
        rw [Real.rpow_neg hrω_pos.le n, div_inv_eq_mul, div_pow, div_eq_mul_inv]
        have hrpow_combine :
            (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n) *
              ((coprecipCharRadius G₁ G₂ n c t x ω) ^ n *
                (coprecipCharRadius G₁ G₂ n c t x ω) ^ 2) =
              (coprecipCharRadius G₁ G₂ n c t x ω) ^ 3 := by
          rw [← mul_assoc, ← Real.rpow_add hrω_pos, sub_add_cancel, Real.rpow_one]
          ring
        have hr1n_ne : (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n) ≠ 0 :=
          (Real.rpow_pos_of_pos hrω_pos _).ne'
        calc (3 : ℕ) * (coprecipCharRadius G₁ G₂ n c t x ω) ^ (3 - 1) *
              ((G₁ (c ω 0) + G₂ (c ω 1)) * (coprecipCharRadius G₁ G₂ n c t x ω) ^ n) *
                ((coprecipCharRadius G₁ G₂ n c t x τ) ^ 3)⁻¹
          _ = 3 * (G₁ (c ω 0) + G₂ (c ω 1)) *
                ((coprecipCharRadius G₁ G₂ n c t x ω) ^ n *
                  (coprecipCharRadius G₁ G₂ n c t x ω) ^ 2) *
                ((coprecipCharRadius G₁ G₂ n c t x τ) ^ 3)⁻¹ := by
              simp only [Nat.cast_ofNat]; ring
          _ = 3 * (G₁ (c ω 0) + G₂ (c ω 1)) *
                (((coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n))⁻¹ *
                  (coprecipCharRadius G₁ G₂ n c t x ω) ^ 3) *
                ((coprecipCharRadius G₁ G₂ n c t x τ) ^ 3)⁻¹ := by
              rw [← hrpow_combine, inv_mul_cancel_left₀ hr1n_ne]
          _ = 3 * ((G₁ (c ω 0) + G₂ (c ω 1)) /
                (coprecipCharRadius G₁ G₂ n c t x ω) ^ (1 - n) *
                ((coprecipCharRadius G₁ G₂ n c t x ω) ^ 3 *
                  ((coprecipCharRadius G₁ G₂ n c t x τ) ^ 3)⁻¹)) := by
              rw [div_eq_mul_inv]; ring
      rwa [heq_d] at hdiv
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcube_deriv
      (continuousOn_const.mul (hA_cont.mul hE_cont)).intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hftc
    have hexp_tτ := exp_neg_three_integral_eq_rpow_cube hn.ne hG_sum_cont hbase_uIcc
    dsimp only [I_A, E_tτ]
    rw [hftc, hexp_tτ, div_pow, div_self (pow_ne_zero 3 hrτ_pos.ne')]
  have hup : coprecipCharFraction G₁ G₂ n c t x τ ≤ 1 := by
    rw [hfrac_eq]
    have hx1E : x 1 * E_tτ ≤ E_tτ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx1_1 hE_nn
    linarith [hdom_int, hftc_exp, hx1E]
  exact ⟨hlow, hup⟩

/-- **Forward invariance of the admissible particle shape domain**
`coprecipShapeDomain xₙ = ℝ_{\ge xₙ} × [0, 1]` for `xₙ > 0`, `n < 1`, `t ≤ τ`, and continuous
nonnegative growth rates `G₁, G₂ ≥ 0`. -/
theorem coprecipCharFlow_mem_shapeDomain
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n < 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {xₙ t τ : ℝ} (hxₙ : 0 < xₙ) (htτ : t ≤ τ)
    (hG₁_nn : ∀ s ∈ Icc t τ, 0 ≤ G₁ (c s 0))
    (hG₂_nn : ∀ s ∈ Icc t τ, 0 ≤ G₂ (c s 1))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ coprecipShapeDomain xₙ) :
    coprecipCharFlow G₁ G₂ n c t x τ ∈ coprecipShapeDomain xₙ := by
  obtain ⟨hx0, hx1_0, hx1_1⟩ := mem_coprecipShapeDomain_iff.mp hx
  have hx0_pos : 0 < x 0 := hxₙ.trans_le hx0
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  have hbase_ge : (x 0) ^ (1 - n) ≤ coprecipRadiusBase G₁ G₂ n c t (x 0) τ := by
    rw [coprecipRadiusBase_apply]
    have hint : 0 ≤ ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1)) :=
      intervalIntegral.integral_nonneg htτ fun s hs ↦ add_nonneg (hG₁_nn s hs) (hG₂_nn s hs)
    linarith [mul_nonneg h1n.le hint]
  have hrad_ge : x 0 ≤ coprecipCharRadius G₁ G₂ n c t x τ := by
    calc x 0 = ((x 0) ^ (1 - n)) ^ (1 / (1 - n)) := by
          rw [← Real.rpow_mul hx0_pos.le, mul_one_div_cancel h1n.ne', Real.rpow_one]
      _ ≤ (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) ^ (1 / (1 - n)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hx0_pos.le _) hbase_ge (by positivity)
      _ = coprecipCharRadius G₁ G₂ n c t x τ := rfl
  have hfrac := coprecipCharFraction_mem_Icc hn hG₁_cont hG₂_cont htτ hG₁_nn hG₂_nn
    hx0_pos hx1_0 hx1_1
  exact mem_coprecipShapeDomain_iff.mpr ⟨hx0.trans hrad_ge, hfrac.1, hfrac.2⟩

/-- **Characteristic-flow verification**: `coprecipCharFlow G₁ G₂ n c` satisfies
`TauCeti.PDE.IsCharFlowOn (fun τ x ↦ coprecipGrowthRate G₁ G₂ n (c τ) x) I U` on any time set `I`
and spatial set `U` where `coprecipRadiusBase` remains positive and `coprecipCharFlow` stays in `U`.
-/
theorem isCharFlowOn_coprecipCharFlow
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_pos : ∀ x ∈ U, 0 < x 0)
    (hinv : ∀ t ∈ I, ∀ x ∈ U, ∀ τ ∈ I, coprecipCharFlow G₁ G₂ n c t x τ ∈ U)
    (hbase_all : ∀ t ∈ I, ∀ x ∈ U, ∀ τ ∈ I, ∀ s ∈ uIcc t τ,
      0 < coprecipRadiusBase G₁ G₂ n c t (x 0) s) :
    TauCeti.PDE.IsCharFlowOn (fun τ x ↦ coprecipGrowthRate G₁ G₂ n (c τ) x) I U
      (coprecipCharFlow G₁ G₂ n c) := by
  have hG_sum_cont : Continuous (fun s ↦ G₁ (c s 0) + G₂ (c s 1)) := hG₁_cont.add hG₂_cont
  refine ⟨fun t _ x hx ↦ coprecipCharFlow_self hn c t (hU_pos x hx), hinv, ?_⟩
  intro t ht x hx τ hτ
  have hd0 : HasDerivAt (fun s ↦ coprecipCharRadius G₁ G₂ n c t x s)
      (coprecipGrowthRate G₁ G₂ n (c τ) (coprecipCharFlow G₁ G₂ n c t x τ) 0) τ := by
    simpa only [coprecipGrowthRate_apply_zero, coprecipCharFlow_apply_zero] using
      hasDerivAt_coprecipCharRadius hn hG_sum_cont (hbase_all t ht x hx τ hτ τ right_mem_uIcc)
  have hd1 := hasDerivAt_coprecipCharFraction hn hG₁_cont hG₂_cont (hbase_all t ht x hx τ hτ)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hsplit : ∀ y : EuclideanSpace ℝ (Fin 2), y = y 0 • e0 + y 1 • e1 := by
    intro y
    ext i
    fin_cases i <;> simp [e0, e1]
  have hd_sum := (hd0.smul_const e0).add (hd1.smul_const e1)
  have hd_vec :
      HasDerivAt (fun s ↦ coprecipCharFlow G₁ G₂ n c t x s)
        (coprecipGrowthRate G₁ G₂ n (c τ) (coprecipCharFlow G₁ G₂ n c t x τ)) τ := by
    rw [← hsplit (coprecipGrowthRate G₁ G₂ n (c τ) (coprecipCharFlow G₁ G₂ n c t x τ))] at hd_sum
    refine hd_sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    change coprecipCharFlow G₁ G₂ n c t x s =
      coprecipCharRadius G₁ G₂ n c t x s • e0 + coprecipCharFraction G₁ G₂ n c t x s • e1
    exact hsplit (coprecipCharFlow G₁ G₂ n c t x s)
  exact hd_vec.hasDerivWithinAt

/-- **Spatial Fréchet derivative of the analytical characteristic radius**
(Section 3, Eq. (9)):
`(fderiv ℝ (fun y ↦ coprecipCharRadius G₁ G₂ n c t y τ) x) =`
`((coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ n) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)`. -/
theorem hasFDerivAt_coprecipCharRadius
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    {t τ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hbase : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) τ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ coprecipCharRadius G₁ G₂ n c t y τ)
      (((coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ n) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  let C₀ : ℝ := (1 - n) * ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1))
  have hr_pow : HasDerivAt (fun r : ℝ ↦ r ^ (1 - n) + C₀) ((1 - n) * (x 0) ^ ((1 - n) - 1)) (x 0) :=
    (Real.hasDerivAt_rpow_const (x := x 0) (p := 1 - n) (Or.inl hx0.ne')).add_const C₀
  have hphi : HasDerivAt (fun r : ℝ ↦ (r ^ (1 - n) + C₀) ^ (1 / (1 - n)))
      (((1 - n) * (x 0) ^ ((1 - n) - 1)) * (1 / (1 - n)) *
        (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) ^ (1 / (1 - n) - 1)) (x 0) :=
    hr_pow.rpow_const (p := 1 / (1 - n)) (Or.inl hbase.ne')
  have hval :
      ((1 - n) * (x 0) ^ ((1 - n) - 1)) * (1 / (1 - n)) *
          (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) ^ (1 / (1 - n) - 1) =
        (coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ n := by
    rw [coprecipCharRadius_apply, Real.div_rpow (Real.rpow_nonneg hbase.le _) hx0.le,
      ← Real.rpow_mul hbase.le,
      div_eq_mul_inv (coprecipRadiusBase G₁ G₂ n c t (x 0) τ ^ (1 / (1 - n) * n)) (x 0 ^ n),
      ← Real.rpow_neg hx0.le n]
    have he1 : 1 / (1 - n) - 1 = (1 / (1 - n)) * n := by field_simp; ring
    have he2 : (1 - n) - 1 = -n := by ring
    rw [he1, he2]
    field_simp
  rw [hval] at hphi
  exact hphi.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt

/-- **Size-independent growth rate specialization (`n = 0`)** (Section 3, line 154):
`coprecipRadiusRate G₁ G₂ 0 c r = G₁ (c 0) + G₂ (c 1)`. -/
theorem coprecipRadiusRate_zero_exp (G₁ G₂ : ℝ → ℝ) (c : Fin 2 → ℝ) (r : ℝ) :
    coprecipRadiusRate G₁ G₂ 0 c r = G₁ (c 0) + G₂ (c 1) := by
  simp [coprecipRadiusRate_apply]

/-- **Diffusion-limited growth rate specialization (`n = -1`)** (Section 3, line 154):
`coprecipRadiusRate G₁ G₂ (-1) c r = (G₁ (c 0) + G₂ (c 1)) / r`. -/
theorem coprecipRadiusRate_neg_one_exp (G₁ G₂ : ℝ → ℝ) (c : Fin 2 → ℝ) (r : ℝ) :
    coprecipRadiusRate G₁ G₂ (-1) c r = (G₁ (c 0) + G₂ (c 1)) / r := by
  rw [coprecipRadiusRate_apply, Real.rpow_neg_one, div_eq_mul_inv]

/-- **Size-independent analytical characteristic radius (`n = 0`)** (Section 3, Eq. (9)):
`coprecipCharRadius G₁ G₂ 0 c t x τ = x 0 + ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1))`. -/
theorem coprecipCharRadius_zero_exp (G₁ G₂ : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    coprecipCharRadius G₁ G₂ 0 c t x τ =
      x 0 + ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1)) := by
  simp [coprecipCharRadius_apply, coprecipRadiusBase_apply]

/-- **Diffusion-limited analytical characteristic radius (`n = -1`)** (Section 3, Eq. (9)):
`coprecipCharRadius G₁ G₂ (-1) c t x τ =`
`Real.sqrt (x 0 ^ 2 + 2 * ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1)))`. -/
theorem coprecipCharRadius_neg_one_exp (G₁ G₂ : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    coprecipCharRadius G₁ G₂ (-1) c t x τ =
      Real.sqrt ((x 0) ^ 2 + 2 * ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1))) := by
  rw [coprecipCharRadius_apply, coprecipRadiusBase_apply, Real.sqrt_eq_rpow]
  norm_num

end AnalyticalCharacteristics

end Papers.arxiv_2304_10761
