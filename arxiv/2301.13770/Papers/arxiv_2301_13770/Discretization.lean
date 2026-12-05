module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Energy-Conserving Neural Network for Turbulence Closure Modeling",
   arXiv:2301.13770, https://arxiv.org/abs/2301.13770. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Burgers and Korteweg–de Vries Discretizations, Weighted Inner Products, and Conservation Laws

Formalizes Section 2.2 and Section 2.5 of van Gastelen, Edeling, and Sanderse
(`arXiv:2301.13770`), establishing continuous and semi-discrete momentum and kinetic-energy
conservation/dissipation laws on periodic one-dimensional domains.

## Main declarations

- Continuous periodic Burgers and KdV laws: `continuousBurgers_momentum_integral`,
  `continuousBurgers_energy_integral`, `continuousBurgers_energy_integral_nonpos`,
  `continuousKdv_momentum_integral`, `continuousKdv_energy_integral`.
- Weighted discrete inner products, momentum, and energy: `weightedInner`, `weightedNormSq`,
  `discreteMomentum`, `discreteEnergy`, `hasDerivAt_discreteMomentum`,
  `hasDerivAt_discreteEnergy`.
- Discrete operators on `ZMod N`: `forwardDiffMatrix`, `varDiffusionMatrix`, `diffusionMatrix`,
  `skewConvMatrix`, `thirdOrderSkewMatrix`, `burgersRHS`, `kdvRHS`, with exact skew-symmetry,
  stencil identities, momentum conservation, and energy balance/dissipation theorems.
- Scaling discrepancy check: `burgersConvective_scaling_counterexample`.

## Source correspondence

- `sections/methodology.tex`:
  - : `continuousBurgers_momentum_integral`.
  - : `continuousBurgers_energy_integral`,
    `continuousBurgers_energy_integral_nonpos`.
  - : `varDiffusionMatrix_mulVec_apply`,
    `dotProduct_varDiffusionMatrix_mulVec`, `sum_varDiffusionMatrix_mulVec`.
  -  & : `burgersRHS`,
    `hasDerivAt_discreteMomentum_burgers`, `hasDerivAt_discreteEnergy_burgers`,
    `burgersRHS_energy_rate_nonpos`.
  -  & : `continuousKdv_momentum_integral`,
    `continuousKdv_energy_integral`, `thirdOrderSkewMatrix`, `kdvRHS`,
    `hasDerivAt_discreteMomentum_kdv`, `hasDerivAt_discreteEnergy_kdv`.

## Formalization Notes

- In `sections/methodology.tex` (line 52), the discrete Burgers convective operator is written with
  prefactor `1 / (3 * h)` instead of `1 / (6 * h)` (missing the central-difference `1 / 2` factor).
  We parameterize `skewConvMatrix` by `c : ℝ` (`c = 1 / 3` vs `c = 1 / 6`), prove skew-symmetry
  and discrete conservation for every `c`, and exhibit `burgersConvective_scaling_counterexample`.
-/

public section

open MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2301_13770

/-! ### Continuous Periodic Burgers and KdV Momentum and Energy Laws -/

section ContinuousLaws

/-- Continuous periodic Burgers momentum conservation: for any `C^1`/differentiable periodic
velocity profile `u` and diffusive flux `ν * u'` on `[a, b]`, the spatial integral of the
Burgers right-hand side vanishes identically. -/
theorem continuousBurgers_momentum_integral {a b : ℝ} {u u' ν diffFlux' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x)
    (hdiff : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ ν y * u' y) (diffFlux' x) x)
    (hcont_conv : ContinuousOn (fun x ↦ u x * u' x) (Set.uIcc a b))
    (hcont_diff : ContinuousOn diffFlux' (Set.uIcc a b))
    (hper_u : u a = u b) (hper_flux : ν a * u' a = ν b * u' b) :
    ∫ x in a..b, (-(u x * u' x) + diffFlux' x) = 0 := by
  let F : ℝ → ℝ := fun y ↦ -(u y ^ 2 / 2) + ν y * u' y
  have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (-(u x * u' x) + diffFlux' x) x := fun x hx ↦ by
    have hsq : HasDerivAt (fun y ↦ -(u y ^ 2 / 2)) (-(u x * u' x)) x := by
      have h2 := ((hu x hx).pow 2).div_const 2
      have hneg := h2.neg
      convert hneg using 1
      ring
    exact hsq.add (hdiff x hx)
  have hint : IntervalIntegrable (fun x ↦ -(u x * u' x) + diffFlux' x) volume a b :=
    (hcont_conv.neg.add hcont_diff).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, hper_u, hper_flux, sub_self]

/-- Continuous periodic Burgers energy identity: integrating `u` against the viscous Burgers
right-hand side on a periodic interval `[a, b]` yields `-∫ x in a..b, ν x * u' x ^ 2`. -/
theorem continuousBurgers_energy_integral {a b : ℝ} {u u' ν diffFlux' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x)
    (hdiff : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ ν y * u' y) (diffFlux' x) x)
    (hcont_u : ContinuousOn u (Set.uIcc a b))
    (hcont_u' : ContinuousOn u' (Set.uIcc a b))
    (hcont_ν : ContinuousOn ν (Set.uIcc a b))
    (hcont_diff : ContinuousOn diffFlux' (Set.uIcc a b))
    (hper_u : u a = u b) (hper_flux : ν a * u' a = ν b * u' b) :
    ∫ x in a..b, u x * (-(u x * u' x) + diffFlux' x) = -∫ x in a..b, ν x * u' x ^ 2 := by
  let G : ℝ → ℝ := fun y ↦ -(u y ^ 3 / 3) + u y * (ν y * u' y)
  let g : ℝ → ℝ := fun x ↦ u x * (-(u x * u' x) + diffFlux' x) + ν x * u' x ^ 2
  have hG : ∀ x ∈ Set.uIcc a b, HasDerivAt G (g x) x := fun x hx ↦ by
    have hcub : HasDerivAt (fun y ↦ -(u y ^ 3 / 3)) (-(u x ^ 2 * u' x)) x := by
      have h3 := ((hu x hx).pow 3).div_const 3
      convert h3.neg using 1
      ring
    have hprod := (hu x hx).mul (hdiff x hx)
    convert hcub.add hprod using 1
    simp only [g]
    ring
  have hg_int : IntervalIntegrable g volume a b := by
    have h1 : ContinuousOn (fun x ↦ u x * (-(u x * u' x) + diffFlux' x)) (Set.uIcc a b) :=
      hcont_u.mul ((hcont_u.mul hcont_u').neg.add hcont_diff)
    have h2 : ContinuousOn (fun x ↦ ν x * u' x ^ 2) (Set.uIcc a b) :=
      hcont_ν.mul (hcont_u'.pow 2)
    exact (h1.add h2).intervalIntegrable
  have hzero : ∫ x in a..b, g x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hg_int]
    simp only [G, hper_u, hper_flux, sub_self]
  have h1_int : IntervalIntegrable (fun x ↦ u x * (-(u x * u' x) + diffFlux' x)) volume a b :=
    (hcont_u.mul ((hcont_u.mul hcont_u').neg.add hcont_diff)).intervalIntegrable
  have h2_int : IntervalIntegrable (fun x ↦ ν x * u' x ^ 2) volume a b :=
    (hcont_ν.mul (hcont_u'.pow 2)).intervalIntegrable
  have hadd : (∫ x in a..b, u x * (-(u x * u' x) + diffFlux' x)) +
      ∫ x in a..b, ν x * u' x ^ 2 = 0 := by
    rw [← intervalIntegral.integral_add h1_int h2_int]
    exact hzero
  linarith

/-- Non-positivity of continuous periodic Burgers energy dissipation for `ν ≥ 0` on `[a, b]`
with `a ≤ b`. -/
theorem continuousBurgers_energy_integral_nonpos {a b : ℝ} (hab : a ≤ b)
    {u u' ν diffFlux' : ℝ → ℝ}
    (hν_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ ν x)
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x)
    (hdiff : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ ν y * u' y) (diffFlux' x) x)
    (hcont_u : ContinuousOn u (Set.uIcc a b))
    (hcont_u' : ContinuousOn u' (Set.uIcc a b))
    (hcont_ν : ContinuousOn ν (Set.uIcc a b))
    (hcont_diff : ContinuousOn diffFlux' (Set.uIcc a b))
    (hper_u : u a = u b) (hper_flux : ν a * u' a = ν b * u' b) :
    ∫ x in a..b, u x * (-(u x * u' x) + diffFlux' x) ≤ 0 := by
  rw [continuousBurgers_energy_integral hu hdiff hcont_u hcont_u' hcont_ν hcont_diff hper_u
    hper_flux]
  have hnonneg : 0 ≤ ∫ x in a..b, ν x * u' x ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x hx ↦ mul_nonneg (hν_nonneg x hx) (sq_nonneg _)
  linarith

/-- Continuous periodic KdV momentum conservation: for any smooth periodic profile `u` on `[a, b]`
and arbitrary parameters `ε, μ : ℝ`, the spatial integral of the KdV right-hand side
`-ε u u' - μ u'''` vanishes identically. -/
theorem continuousKdv_momentum_integral {a b ε μ : ℝ} {u u' u'' u''' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x)
    (hu'' : ∀ x ∈ Set.uIcc a b, HasDerivAt u'' (u''' x) x)
    (hcont_conv : ContinuousOn (fun x ↦ u x * u' x) (Set.uIcc a b))
    (hcont_u''' : ContinuousOn u''' (Set.uIcc a b))
    (hper_u : u a = u b) (hper_u'' : u'' a = u'' b) :
    ∫ x in a..b, (-(ε * (u x * u' x)) - μ * u''' x) = 0 := by
  let F : ℝ → ℝ := fun y ↦ -(ε * (u y ^ 2 / 2)) - μ * u'' y
  have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (-(ε * (u x * u' x)) - μ * u''' x) x :=
    fun x hx ↦ by
      have h1 : HasDerivAt (fun y ↦ -(ε * (u y ^ 2 / 2))) (-(ε * (u x * u' x))) x := by
        have hsq := (((hu x hx).pow 2).div_const 2).const_mul ε
        convert hsq.neg using 1
        ring
      exact h1.sub ((hu'' x hx).const_mul μ)
  have hint : IntervalIntegrable (fun x ↦ -(ε * (u x * u' x)) - μ * u''' x) volume a b :=
    ((continuousOn_const.mul hcont_conv).neg.sub
      (continuousOn_const.mul hcont_u''')).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, hper_u, hper_u'', sub_self]

/-- Continuous periodic KdV kinetic-energy conservation: for any smooth periodic profile `u` on
`[a, b]` and arbitrary parameters `ε, μ : ℝ`, integrating `u` against `-ε u u' - μ u'''` yields
zero identically. -/
theorem continuousKdv_energy_integral {a b ε μ : ℝ} {u u' u'' u''' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.uIcc a b, HasDerivAt u' (u'' x) x)
    (hu'' : ∀ x ∈ Set.uIcc a b, HasDerivAt u'' (u''' x) x)
    (hcont_u : ContinuousOn u (Set.uIcc a b))
    (hcont_u' : ContinuousOn u' (Set.uIcc a b))
    (hcont_u''' : ContinuousOn u''' (Set.uIcc a b))
    (hper_u : u a = u b) (hper_u' : u' a = u' b) (hper_u'' : u'' a = u'' b) :
    ∫ x in a..b, u x * (-(ε * (u x * u' x)) - μ * u''' x) = 0 := by
  let G : ℝ → ℝ := fun y ↦ -(ε * (u y ^ 3 / 3)) - μ * (u y * u'' y - u' y ^ 2 / 2)
  have hG : ∀ x ∈ Set.uIcc a b, HasDerivAt G (u x * (-(ε * (u x * u' x)) - μ * u''' x)) x :=
    fun x hx ↦ by
      have h1 : HasDerivAt (fun y ↦ -(ε * (u y ^ 3 / 3))) (-(ε * (u x ^ 2 * u' x))) x := by
        have hcub := (((hu x hx).pow 3).div_const 3).const_mul ε
        convert hcub.neg using 1
        ring
      have h2 : HasDerivAt (fun y ↦ μ * (u y * u'' y - u' y ^ 2 / 2)) (μ * (u x * u''' x)) x := by
        have hprod := (hu x hx).mul (hu'' x hx)
        have hsq := ((hu' x hx).pow 2).div_const 2
        have hdiff := (hprod.sub hsq).const_mul μ
        convert hdiff using 1
        ring
      convert h1.sub h2 using 1
      ring
  have hint : IntervalIntegrable (fun x ↦ u x * (-(ε * (u x * u' x)) - μ * u''' x)) volume a b :=
    (hcont_u.mul ((continuousOn_const.mul (hcont_u.mul hcont_u')).neg.sub
      (continuousOn_const.mul hcont_u'''))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  simp only [G, hper_u, hper_u', hper_u'', sub_self]

end ContinuousLaws

/-! ### Weighted Discrete Inner Products, Momentum, and Kinetic Energy -/

section WeightedInner

variable {ι : Type*} [Fintype ι]

/-- Diagonal-mass-weighted inner product `(a, b)_ξ = ∑ i, a i * (ξ i * b i)`. -/
def weightedInner (ξ a b : ι → ℝ) : ℝ :=
  ∑ i : ι, a i * (ξ i * b i)

lemma weightedInner_def (ξ a b : ι → ℝ) :
    weightedInner ξ a b = ∑ i : ι, a i * (ξ i * b i) := by rfl

@[simp, grind =]
theorem weightedInner_apply (ξ a b : ι → ℝ) :
    weightedInner ξ a b = ∑ i : ι, a i * (ξ i * b i) := by rfl

theorem weightedInner_eq_dotProduct_diagonal [DecidableEq ι] (ξ a b : ι → ℝ) :
    weightedInner ξ a b = a ⬝ᵥ (Matrix.diagonal ξ *ᵥ b) := by
  simp only [weightedInner_apply, dotProduct, Matrix.mulVec_diagonal]

/-- Weighted squared norm `‖a‖_ξ² = (a, a)_ξ`. -/
def weightedNormSq (ξ a : ι → ℝ) : ℝ :=
  weightedInner ξ a a

lemma weightedNormSq_def (ξ a : ι → ℝ) : weightedNormSq ξ a = weightedInner ξ a a := by rfl

@[simp, grind =]
theorem weightedNormSq_apply (ξ a : ι → ℝ) :
    weightedNormSq ξ a = ∑ i : ι, a i * (ξ i * a i) := by rfl

/-- Discrete momentum `P_ξ(u) = (1, u)_ξ`. -/
def discreteMomentum (ξ u : ι → ℝ) : ℝ :=
  weightedInner ξ (fun _ ↦ 1) u

lemma discreteMomentum_def (ξ u : ι → ℝ) :
    discreteMomentum ξ u = weightedInner ξ (fun _ ↦ 1) u := by rfl

@[simp, grind =]
theorem discreteMomentum_apply (ξ u : ι → ℝ) :
    discreteMomentum ξ u = ∑ i : ι, ξ i * u i := by
  simp only [discreteMomentum_def, weightedInner_apply, one_mul]

/-- Discrete kinetic energy `E_ξ(u) = (1 / 2) ‖u‖_ξ²`. -/
noncomputable def discreteEnergy (ξ u : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * weightedNormSq ξ u

lemma discreteEnergy_def (ξ u : ι → ℝ) :
    discreteEnergy ξ u = (1 / 2 : ℝ) * weightedNormSq ξ u := by rfl

@[simp, grind =]
theorem discreteEnergy_apply (ξ u : ι → ℝ) :
    discreteEnergy ξ u = (1 / 2 : ℝ) * ∑ i : ι, u i * (ξ i * u i) := by rfl

theorem weightedInner_zero_left (ξ b : ι → ℝ) : weightedInner ξ 0 b = 0 := by
  simp [weightedInner_apply]

theorem weightedInner_zero_right (ξ a : ι → ℝ) : weightedInner ξ a 0 = 0 := by
  simp [weightedInner_apply]

theorem weightedInner_comm (ξ a b : ι → ℝ) : weightedInner ξ a b = weightedInner ξ b a := by
  simp only [weightedInner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem weightedInner_add_left (ξ a₁ a₂ b : ι → ℝ) :
    weightedInner ξ (a₁ + a₂) b = weightedInner ξ a₁ b + weightedInner ξ a₂ b := by
  simp only [weightedInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem weightedInner_add_right (ξ a b₁ b₂ : ι → ℝ) :
    weightedInner ξ a (b₁ + b₂) = weightedInner ξ a b₁ + weightedInner ξ a b₂ := by
  rw [weightedInner_comm, weightedInner_add_left, weightedInner_comm ξ b₁ a,
    weightedInner_comm ξ b₂ a]

theorem weightedInner_sub_left (ξ a₁ a₂ b : ι → ℝ) :
    weightedInner ξ (a₁ - a₂) b = weightedInner ξ a₁ b - weightedInner ξ a₂ b := by
  simp only [weightedInner_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem weightedInner_sub_right (ξ a b₁ b₂ : ι → ℝ) :
    weightedInner ξ a (b₁ - b₂) = weightedInner ξ a b₁ - weightedInner ξ a b₂ := by
  rw [weightedInner_comm, weightedInner_sub_left, weightedInner_comm ξ b₁ a,
    weightedInner_comm ξ b₂ a]

theorem weightedInner_smul_left (ξ : ι → ℝ) (c : ℝ) (a b : ι → ℝ) :
    weightedInner ξ (c • a) b = c * weightedInner ξ a b := by
  simp only [weightedInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem weightedInner_smul_right (ξ : ι → ℝ) (c : ℝ) (a b : ι → ℝ) :
    weightedInner ξ a (c • b) = c * weightedInner ξ a b := by
  rw [weightedInner_comm, weightedInner_smul_left, weightedInner_comm]

theorem weightedNormSq_nonneg {ξ : ι → ℝ} (hξ : ∀ i, 0 ≤ ξ i) (a : ι → ℝ) :
    0 ≤ weightedNormSq ξ a := by
  rw [weightedNormSq_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hsq : a i * (ξ i * a i) = ξ i * a i ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg (hξ i) (sq_nonneg _)

theorem discreteEnergy_nonneg {ξ : ι → ℝ} (hξ : ∀ i, 0 ≤ ξ i) (u : ι → ℝ) :
    0 ≤ discreteEnergy ξ u := by
  rw [discreteEnergy_def]
  exact mul_nonneg (by norm_num) (weightedNormSq_nonneg hξ u)

/-- Product rule for discrete momentum along a differentiable trajectory. -/
theorem hasDerivAt_discreteMomentum {ξ : ι → ℝ} {u : ℝ → ι → ℝ} {u' : ι → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ discreteMomentum ξ (u τ)) (weightedInner ξ (fun _ ↦ 1) u') t := by
  have hcomp : ∀ i : ι, HasDerivAt (fun τ ↦ ξ i * u τ i) (ξ i * u' i) t := fun i ↦
    (hasDerivAt_pi.mp hu i).const_mul (ξ i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hcomp i
  simpa only [discreteMomentum_apply, weightedInner_apply, one_mul] using hsum

/-- Product rule for discrete kinetic energy `E_ξ(u) = (1 / 2) ‖u‖_ξ²`. -/
theorem hasDerivAt_discreteEnergy {ξ : ι → ℝ} {u : ℝ → ι → ℝ} {u' : ι → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ discreteEnergy ξ (u τ)) (weightedInner ξ (u t) u') t := by
  have hcomp : ∀ i : ι, HasDerivAt (fun τ ↦ u τ i * (ξ i * u τ i))
      (u' i * (ξ i * u t i) + u t i * (ξ i * u' i)) t := fun i ↦ by
    have hui : HasDerivAt (fun τ ↦ u τ i) (u' i) t := hasDerivAt_pi.mp hu i
    exact hui.mul (hui.const_mul (ξ i))
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hcomp i).const_mul (1 / 2 : ℝ)
  have hderiv : (1 / 2 : ℝ) * ∑ i : ι, (u' i * (ξ i * u t i) + u t i * (ξ i * u' i)) =
      weightedInner ξ (u t) u' := by
    rw [weightedInner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simpa only [discreteEnergy_def, weightedNormSq_apply, hderiv] using hsum

end WeightedInner

/-! ### Discrete Periodic Burgers and KdV Operators on `ZMod N` -/

section DiscreteOperators

variable (N : ℕ) [NeZero N]

/-- Periodic forward first-difference matrix `Q = h⁻¹ * periodicDiffMatrix N` on `ZMod N`. -/
noncomputable def forwardDiffMatrix (h : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  (1 / h) • Matrix.periodicDiffMatrix N

omit [NeZero N] in
lemma forwardDiffMatrix_def (h : ℝ) :
    forwardDiffMatrix N h = (1 / h) • Matrix.periodicDiffMatrix N := by rfl

@[simp, grind =]
theorem forwardDiffMatrix_mulVec_apply (h : ℝ) (u : ZMod N → ℝ) (i : ZMod N) :
    (forwardDiffMatrix N h *ᵥ u) i = (u (i + 1) - u i) / h := by
  rw [forwardDiffMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.periodicDiffMatrix_mulVec, one_div, inv_mul_eq_div]

/-- Variable-viscosity periodic diffusion operator `-Qᵀ diag(ν) Q` on `ZMod N`. -/
noncomputable def varDiffusionMatrix (h : ℝ) (ν : ZMod N → ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  -(forwardDiffMatrix N h)ᵀ * Matrix.diagonal ν * forwardDiffMatrix N h

lemma varDiffusionMatrix_def (h : ℝ) (ν : ZMod N → ℝ) :
    varDiffusionMatrix N h ν =
      -(forwardDiffMatrix N h)ᵀ * Matrix.diagonal ν * forwardDiffMatrix N h := by rfl

/-- Constant-viscosity periodic central-difference diffusion operator `D = -Qᵀ Q` on `ZMod N`. -/
noncomputable def diffusionMatrix (h : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  -(forwardDiffMatrix N h)ᵀ * forwardDiffMatrix N h

lemma diffusionMatrix_def (h : ℝ) :
    diffusionMatrix N h = -(forwardDiffMatrix N h)ᵀ * forwardDiffMatrix N h := by rfl

theorem diffusionMatrix_eq_varDiffusionMatrix_one (h : ℝ) :
    diffusionMatrix N h = varDiffusionMatrix N h (fun _ ↦ 1) := by
  rw [diffusionMatrix_def, varDiffusionMatrix_def]
  simp only [Matrix.diagonal_one, Matrix.mul_one]

theorem diffusionMatrix_eq_smul_periodicLaplacian (h : ℝ) :
    diffusionMatrix N h = -(1 / h ^ 2) • Matrix.periodicLaplacian N := by
  rw [diffusionMatrix_def, forwardDiffMatrix_def, Matrix.transpose_smul, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.periodicLaplacian_def, ← neg_smul]
  congr 1
  ring

private lemma forwardDiffMatrix_transpose_mulVec_apply (h : ℝ) (y : ZMod N → ℝ)
    (i : ZMod N) :
    ((forwardDiffMatrix N h)ᵀ *ᵥ y) i = (y (i - 1) - y i) / h := by
  have hiff : ∀ x : ZMod N, (i = x + 1) ↔ (x = i - 1) := fun x ↦
    ⟨fun hx ↦ by rw [hx, add_sub_cancel_right], fun hx ↦ by rw [hx, sub_add_cancel]⟩
  rw [forwardDiffMatrix_def, Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.periodicDiffMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have h1 : (∑ x : ZMod N, if i = x + 1 then y x else 0) = y (i - 1) := by
    simp_rw [hiff]
    simp
  rw [h1]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Exact three-point variable-viscosity stencil:
`(-Qᵀ diag(ν) Q u)_i = (ν_i (u_{i+1} - u_i) + ν_{i-1} (u_{i-1} - u_i)) / h²`. -/
theorem varDiffusionMatrix_mulVec_apply (h : ℝ) (ν u : ZMod N → ℝ) (i : ZMod N) :
    (varDiffusionMatrix N h ν *ᵥ u) i =
      (ν i * (u (i + 1) - u i) + ν (i - 1) * (u (i - 1) - u i)) / h ^ 2 := by
  rw [varDiffusionMatrix_def, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, Pi.neg_apply,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, forwardDiffMatrix_transpose_mulVec_apply]
  have hsub : ∀ j : ZMod N, (Matrix.diagonal ν *ᵥ (forwardDiffMatrix N h *ᵥ u)) j =
      ν j * ((u (j + 1) - u j) / h) := fun j ↦ by
    rw [Matrix.mulVec_diagonal, forwardDiffMatrix_mulVec_apply]
  rw [hsub (i - 1), hsub i, sub_add_cancel]
  ring

/-- `1ᵀ Qᵀ = 0` and momentum conservation of variable-coefficient discrete diffusion. -/
theorem sum_varDiffusionMatrix_mulVec (h : ℝ) (ν u : ZMod N → ℝ) :
    ∑ i : ZMod N, (varDiffusionMatrix N h ν *ᵥ u) i = 0 := by
  simp_rw [varDiffusionMatrix_mulVec_apply, ← Finset.sum_div]
  have hsum : ∑ i : ZMod N, (ν i * (u (i + 1) - u i) + ν (i - 1) * (u (i - 1) - u i)) = 0 := by
    rw [Finset.sum_add_distrib]
    have hshift : ∑ i : ZMod N, ν (i - 1) * (u (i - 1) - u i) =
        ∑ i : ZMod N, ν i * (u i - u (i + 1)) := by
      have hc := Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i ↦ ν i * (u i - u (i + 1)))
      calc
        ∑ i : ZMod N, ν (i - 1) * (u (i - 1) - u i)
            = ∑ i : ZMod N, ν ((Equiv.subRight (1 : ZMod N)) i) *
                (u ((Equiv.subRight (1 : ZMod N)) i) -
                  u ((Equiv.subRight (1 : ZMod N)) i + 1)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [sub_add_cancel]
        _ = ∑ i : ZMod N, ν i * (u i - u (i + 1)) := hc
    rw [hshift, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by ring
  rw [hsum, zero_div]

/-- Exact variable-viscosity discrete diffusion energy identity:
`u ⬝ᵥ (-Qᵀ diag(ν) Q u) = -∑ i, ν_i (Q u)_i²`. -/
theorem dotProduct_varDiffusionMatrix_mulVec (h : ℝ) (ν u : ZMod N → ℝ) :
    u ⬝ᵥ (varDiffusionMatrix N h ν *ᵥ u) =
      -∑ i : ZMod N, ν i * (forwardDiffMatrix N h *ᵥ u) i ^ 2 := by
  rw [varDiffusionMatrix_def, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal, sq]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Non-positivity of discrete diffusion dissipation when `ν ≥ 0`. -/
theorem dotProduct_varDiffusionMatrix_mulVec_nonpos (h : ℝ) {ν : ZMod N → ℝ}
    (hν : ∀ i, 0 ≤ ν i) (u : ZMod N → ℝ) :
    u ⬝ᵥ (varDiffusionMatrix N h ν *ᵥ u) ≤ 0 := by
  rw [dotProduct_varDiffusionMatrix_mulVec]
  have hnonneg : 0 ≤ ∑ i : ZMod N, ν i * (forwardDiffMatrix N h *ᵥ u) i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν i) (sq_nonneg _)
  linarith

theorem dotProduct_diffusionMatrix_mulVec (h : ℝ) (u : ZMod N → ℝ) :
    u ⬝ᵥ (diffusionMatrix N h *ᵥ u) = -∑ i : ZMod N, (forwardDiffMatrix N h *ᵥ u) i ^ 2 := by
  rw [diffusionMatrix_eq_varDiffusionMatrix_one, dotProduct_varDiffusionMatrix_mulVec]
  simp only [one_mul]

/-- Parameterized skew-symmetric discrete convective operator `C(u)` on `ZMod N`:
`(C(u) v)_i = -(c / h) ((u_{i+1} v_{i+1} - u_{i-1} v_{i-1}) + u_i (v_{i+1} - v_{i-1}))`.
Setting `c = 1 / 6` includes the central-difference `1 / 2` factor consistent with
`-(1 / 2) ∂_x (u²)`, while `c = 1 / 3` matches the doubled prefactor. -/
noncomputable def skewConvMatrix (c h : ℝ) (u : ZMod N → ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  -(c / h) • Matrix.of fun i j ↦
    (if j = i + 1 then u i + u (i + 1) else 0) - (if j = i - 1 then u i + u (i - 1) else 0)

omit [NeZero N] in
lemma skewConvMatrix_def (c h : ℝ) (u : ZMod N → ℝ) :
    skewConvMatrix N c h u = -(c / h) • Matrix.of fun i j ↦
      (if j = i + 1 then u i + u (i + 1) else 0) -
        (if j = i - 1 then u i + u (i - 1) else 0) := by rfl

@[simp, grind =]
theorem skewConvMatrix_mulVec_apply (c h : ℝ) (u v : ZMod N → ℝ) (i : ZMod N) :
    (skewConvMatrix N c h u *ᵥ v) i =
      -(c / h) * (u (i + 1) * v (i + 1) - u (i - 1) * v (i - 1)) -
        (c / h) * u i * (v (i + 1) - v (i - 1)) := by
  rw [skewConvMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct]
  simp_rw [Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit [NeZero N] in
/-- `skewConvMatrix N c h u` is a skew-symmetric matrix: `(C(u))ᵀ = -C(u)`. -/
theorem skewConvMatrix_transpose (c h : ℝ) (u : ZMod N → ℝ) :
    (skewConvMatrix N c h u)ᵀ = -skewConvMatrix N c h u := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewConvMatrix_def, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  have h1 : (i = j + 1) ↔ (j = i - 1) :=
    ⟨fun hx ↦ by rw [hx, add_sub_cancel_right], fun hx ↦ by rw [hx, sub_add_cancel]⟩
  have h2 : (i = j - 1) ↔ (j = i + 1) :=
    ⟨fun hx ↦ by rw [hx, sub_add_cancel], fun hx ↦ by rw [hx, add_sub_cancel_right]⟩
  simp_rw [h1, h2]
  by_cases hp : j = i + 1 <;> by_cases hm : j = i - 1
  · have hj1 : j + 1 = i := by rw [hm, sub_add_cancel]
    have hj2 : j - 1 = i := by rw [hp, add_sub_cancel_right]
    have hij : i + 1 = i - 1 := hp.symm.trans hm
    simp only [hij, ite_eq_left hm, hj1, hj2]
    ring
  · subst hp
    simp [hm]
    ring
  · subst hm
    simp [hp]
    ring
  · simp [hp, hm]

/-- Skew-symmetry energy neutrality: `u ⬝ᵥ (C(u) u) = 0` for any `c, h, u`. -/
theorem dotProduct_skewConvMatrix_mulVec_self (c h : ℝ) (u : ZMod N → ℝ) :
    u ⬝ᵥ (skewConvMatrix N c h u *ᵥ u) = 0 := by
  have hskew : u ⬝ᵥ (skewConvMatrix N c h u *ᵥ u) =
      -(u ⬝ᵥ (skewConvMatrix N c h u *ᵥ u)) := by
    calc
      u ⬝ᵥ (skewConvMatrix N c h u *ᵥ u)
          = (u ᵥ* skewConvMatrix N c h u) ⬝ᵥ u := Matrix.dotProduct_mulVec u _ u
      _ = ((skewConvMatrix N c h u)ᵀ *ᵥ u) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = (-(skewConvMatrix N c h u *ᵥ u)) ⬝ᵥ u := by
              rw [skewConvMatrix_transpose, Matrix.neg_mulVec]
      _ = -(u ⬝ᵥ (skewConvMatrix N c h u *ᵥ u)) := by
              rw [neg_dotProduct, dotProduct_comm]
  linarith

/-- Discrete momentum conservation of the convective term: `∑ i, (C(u) u)_i = 0`. -/
theorem sum_skewConvMatrix_mulVec_self (c h : ℝ) (u : ZMod N → ℝ) :
    ∑ i : ZMod N, (skewConvMatrix N c h u *ᵥ u) i = 0 := by
  simp_rw [skewConvMatrix_mulVec_apply]
  have h1 : ∑ i : ZMod N, (u (i + 1) * u (i + 1) - u (i - 1) * u (i - 1)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hs : ∑ i : ZMod N, u (i + 1) * u (i + 1) = ∑ i : ZMod N, u (i - 1) * u (i - 1) := by
      refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i ↦ u i * u i)).trans ?_
      exact (Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i ↦ u i * u i)).symm
    rw [hs, sub_self]
  have h2 : ∑ i : ZMod N, u i * (u (i + 1) - u (i - 1)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hs : ∑ i : ZMod N, u i * u (i + 1) = ∑ i : ZMod N, u i * u (i - 1) := by
      have ha := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i ↦ u (i - 1) * u i)
      calc
        ∑ i : ZMod N, u i * u (i + 1)
            = ∑ i : ZMod N, u ((Equiv.addRight (1 : ZMod N)) i - 1) *
                u ((Equiv.addRight (1 : ZMod N)) i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [add_sub_cancel_right]
        _ = ∑ i : ZMod N, u (i - 1) * u i := ha
        _ = ∑ i : ZMod N, u i * u (i - 1) := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hs, sub_self]
  have hsplit : ∑ i : ZMod N, (-(c / h) * (u (i + 1) * u (i + 1) - u (i - 1) * u (i - 1)) -
        (c / h) * u i * (u (i + 1) - u (i - 1))) =
      -(c / h) * ∑ i : ZMod N, (u (i + 1) * u (i + 1) - u (i - 1) * u (i - 1)) -
        (c / h) * ∑ i : ZMod N, u i * (u (i + 1) - u (i - 1)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, h1, h2]
  ring

/-- Skew-symmetric third-order central-difference stencil on `ZMod N` for the KdV equation:
`(L_3 u)_i = (-u_{i-2} + 2 u_{i-1} - 2 u_{i+1} + u_{i+2}) / (2 h³)`. -/
noncomputable def thirdOrderSkewMatrix (h : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  (1 / (2 * h ^ 3)) • Matrix.of fun i j ↦
    -(if j = i - 2 then (1 : ℝ) else 0) + 2 * (if j = i - 1 then 1 else 0) -
      2 * (if j = i + 1 then 1 else 0) + (if j = i + 2 then 1 else 0)

omit [NeZero N] in
lemma thirdOrderSkewMatrix_def (h : ℝ) :
    thirdOrderSkewMatrix N h = (1 / (2 * h ^ 3)) • Matrix.of fun i j ↦
      -(if j = i - 2 then (1 : ℝ) else 0) + 2 * (if j = i - 1 then 1 else 0) -
        2 * (if j = i + 1 then 1 else 0) + (if j = i + 2 then 1 else 0) := by rfl

@[simp, grind =]
theorem thirdOrderSkewMatrix_mulVec_apply (h : ℝ) (u : ZMod N → ℝ) (i : ZMod N) :
    (thirdOrderSkewMatrix N h *ᵥ u) i =
      (-u (i - 2) + 2 * u (i - 1) - 2 * u (i + 1) + u (i + 2)) / (2 * h ^ 3) := by
  rw [thirdOrderSkewMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct]
  simp only [Matrix.of_apply, add_mul, sub_mul, neg_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit [NeZero N] in
/-- `thirdOrderSkewMatrix N h` is skew-symmetric: `L_3ᵀ = -L_3`. -/
theorem thirdOrderSkewMatrix_transpose (h : ℝ) :
    (thirdOrderSkewMatrix N h)ᵀ = -thirdOrderSkewMatrix N h := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, thirdOrderSkewMatrix_def,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hm2 : (i = j - 2) ↔ (j = i + 2) :=
    ⟨fun hx ↦ by rw [hx, sub_add_cancel], fun hx ↦ by rw [hx, add_sub_cancel_right]⟩
  have hm1 : (i = j - 1) ↔ (j = i + 1) :=
    ⟨fun hx ↦ by rw [hx, sub_add_cancel], fun hx ↦ by rw [hx, add_sub_cancel_right]⟩
  have hp1 : (i = j + 1) ↔ (j = i - 1) :=
    ⟨fun hx ↦ by rw [hx, add_sub_cancel_right], fun hx ↦ by rw [hx, sub_add_cancel]⟩
  have hp2 : (i = j + 2) ↔ (j = i - 2) :=
    ⟨fun hx ↦ by rw [hx, add_sub_cancel_right], fun hx ↦ by rw [hx, sub_add_cancel]⟩
  simp only [hm2, hm1, hp1, hp2]
  ring

/-- Energy neutrality of the third-order KdV dispersive operator: `u ⬝ᵥ (L_3 u) = 0`. -/
theorem dotProduct_thirdOrderSkewMatrix_mulVec (h : ℝ) (u : ZMod N → ℝ) :
    u ⬝ᵥ (thirdOrderSkewMatrix N h *ᵥ u) = 0 := by
  have hskew : u ⬝ᵥ (thirdOrderSkewMatrix N h *ᵥ u) =
      -(u ⬝ᵥ (thirdOrderSkewMatrix N h *ᵥ u)) := by
    calc
      u ⬝ᵥ (thirdOrderSkewMatrix N h *ᵥ u)
          = (u ᵥ* thirdOrderSkewMatrix N h) ⬝ᵥ u := Matrix.dotProduct_mulVec u _ u
      _ = ((thirdOrderSkewMatrix N h)ᵀ *ᵥ u) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = (-(thirdOrderSkewMatrix N h *ᵥ u)) ⬝ᵥ u := by
              rw [thirdOrderSkewMatrix_transpose, Matrix.neg_mulVec]
      _ = -(u ⬝ᵥ (thirdOrderSkewMatrix N h *ᵥ u)) := by
              rw [neg_dotProduct, dotProduct_comm]
  linarith

/-- Momentum conservation of the third-order KdV operator: `∑ i, (L_3 u)_i = 0`. -/
theorem sum_thirdOrderSkewMatrix_mulVec (h : ℝ) (u : ZMod N → ℝ) :
    ∑ i : ZMod N, (thirdOrderSkewMatrix N h *ᵥ u) i = 0 := by
  simp_rw [thirdOrderSkewMatrix_mulVec_apply, ← Finset.sum_div]
  have hs1 : ∑ i : ZMod N, u (i - 2) = ∑ i : ZMod N, u i :=
    Equiv.sum_comp (Equiv.subRight (2 : ZMod N)) u
  have hs2 : ∑ i : ZMod N, u (i - 1) = ∑ i : ZMod N, u i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) u
  have hs3 : ∑ i : ZMod N, u (i + 1) = ∑ i : ZMod N, u i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) u
  have hs4 : ∑ i : ZMod N, u (i + 2) = ∑ i : ZMod N, u i :=
    Equiv.sum_comp (Equiv.addRight (2 : ZMod N)) u
  have hnum : ∑ i : ZMod N, (-u (i - 2) + 2 * u (i - 1) - 2 * u (i + 1) + u (i + 2)) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hs1, hs2, hs3, hs4]
    ring
  rw [hnum, zero_div]

/-- Semi-discrete periodic Burgers right-hand side `C(u) u + ν D u`. -/
noncomputable def burgersRHS (c h ν : ℝ) (u : ZMod N → ℝ) : ZMod N → ℝ :=
  skewConvMatrix N c h u *ᵥ u + ν • (diffusionMatrix N h *ᵥ u)

lemma burgersRHS_def (c h ν : ℝ) (u : ZMod N → ℝ) :
    burgersRHS N c h ν u = skewConvMatrix N c h u *ᵥ u + ν • (diffusionMatrix N h *ᵥ u) := by rfl

/-- Semi-discrete periodic KdV right-hand side `ε C(u) u - μ L_3 u`. -/
noncomputable def kdvRHS (c ε μ h : ℝ) (u : ZMod N → ℝ) : ZMod N → ℝ :=
  ε • (skewConvMatrix N c h u *ᵥ u) - μ • (thirdOrderSkewMatrix N h *ᵥ u)

lemma kdvRHS_def (c ε μ h : ℝ) (u : ZMod N → ℝ) :
    kdvRHS N c ε μ h u =
      ε • (skewConvMatrix N c h u *ᵥ u) - μ • (thirdOrderSkewMatrix N h *ᵥ u) := by rfl

/-- Semi-discrete periodic Burgers momentum conservation: `dP_h/dt = 0`. -/
theorem hasDerivAt_discreteMomentum_burgers {c h ν : ℝ} {u : ℝ → ZMod N → ℝ} {t : ℝ}
    (hu : HasDerivAt u (burgersRHS N c h ν (u t)) t) :
    HasDerivAt (fun τ ↦ discreteMomentum (fun _ ↦ h) (u τ)) 0 t := by
  have hd := hasDerivAt_discreteMomentum (ξ := fun _ ↦ h) hu
  have hzero : weightedInner (fun _ ↦ h) (fun _ ↦ 1) (burgersRHS N c h ν (u t)) = 0 := by
    rw [weightedInner_apply]
    simp only [burgersRHS_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, mul_add,
      Finset.sum_add_distrib]
    have hc : ∑ i : ZMod N, h * (skewConvMatrix N c h (u t) *ᵥ u t) i = 0 := by
      rw [← Finset.mul_sum, sum_skewConvMatrix_mulVec_self, mul_zero]
    have hdff : ∑ i : ZMod N, h * (ν * (diffusionMatrix N h *ᵥ u t) i) = 0 := by
      have hsm : ∑ i : ZMod N, (diffusionMatrix N h *ᵥ u t) i = 0 := by
        rw [diffusionMatrix_eq_varDiffusionMatrix_one]
        exact sum_varDiffusionMatrix_mulVec N h (fun _ ↦ 1) (u t)
      calc
        ∑ i : ZMod N, h * (ν * (diffusionMatrix N h *ᵥ u t) i)
            = h * ν * ∑ i : ZMod N, (diffusionMatrix N h *ᵥ u t) i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hsm, mul_zero]
    rw [hc, hdff, add_zero]
  simpa only [hzero] using hd

/-- Semi-discrete periodic Burgers kinetic-energy balance: `dE_h/dt = -h ν ‖Q u‖₂²`. -/
theorem hasDerivAt_discreteEnergy_burgers {c h ν : ℝ} {u : ℝ → ZMod N → ℝ} {t : ℝ}
    (hu : HasDerivAt u (burgersRHS N c h ν (u t)) t) :
    HasDerivAt (fun τ ↦ discreteEnergy (fun _ ↦ h) (u τ))
      (-h * ν * ∑ i : ZMod N, (forwardDiffMatrix N h *ᵥ u t) i ^ 2) t := by
  have hd := hasDerivAt_discreteEnergy (ξ := fun _ ↦ h) hu
  have hval : weightedInner (fun _ ↦ h) (u t) (burgersRHS N c h ν (u t)) =
      -h * ν * ∑ i : ZMod N, (forwardDiffMatrix N h *ᵥ u t) i ^ 2 := by
    rw [burgersRHS_def, weightedInner_add_right, weightedInner_smul_right]
    have hw_eq : ∀ v : ZMod N → ℝ, weightedInner (fun _ ↦ h) (u t) v = h * (u t ⬝ᵥ v) :=
      fun v ↦ by
        rw [weightedInner_apply, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hw_eq, hw_eq, dotProduct_skewConvMatrix_mulVec_self, mul_zero, zero_add,
      dotProduct_diffusionMatrix_mulVec]
    ring
  simpa only [hval] using hd

/-- For `h ≥ 0` and `ν ≥ 0`, the Burgers semi-discretization has non-positive energy rate. -/
theorem burgersRHS_energy_rate_nonpos {c h ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν)
    (u : ZMod N → ℝ) :
    weightedInner (fun _ ↦ h) u (burgersRHS N c h ν u) ≤ 0 := by
  rw [burgersRHS_def, weightedInner_add_right, weightedInner_smul_right]
  have hw_eq : ∀ v : ZMod N → ℝ, weightedInner (fun _ ↦ h) u v = h * (u ⬝ᵥ v) := fun v ↦ by
    rw [weightedInner_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hw_eq, hw_eq, dotProduct_skewConvMatrix_mulVec_self, mul_zero, zero_add,
    dotProduct_diffusionMatrix_mulVec]
  have hsq : 0 ≤ ∑ i : ZMod N, (forwardDiffMatrix N h *ᵥ u) i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hprod : 0 ≤ ν * (h * ∑ i : ZMod N, (forwardDiffMatrix N h *ᵥ u) i ^ 2) :=
    mul_nonneg hν (mul_nonneg hh hsq)
  linarith

/-- Semi-discrete periodic KdV momentum conservation: `dP_h/dt = 0` for all parameters `ε, μ`. -/
theorem hasDerivAt_discreteMomentum_kdv {c ε μ h : ℝ} {u : ℝ → ZMod N → ℝ} {t : ℝ}
    (hu : HasDerivAt u (kdvRHS N c ε μ h (u t)) t) :
    HasDerivAt (fun τ ↦ discreteMomentum (fun _ ↦ h) (u τ)) 0 t := by
  have hd := hasDerivAt_discreteMomentum (ξ := fun _ ↦ h) hu
  have hzero : weightedInner (fun _ ↦ h) (fun _ ↦ 1) (kdvRHS N c ε μ h (u t)) = 0 := by
    rw [kdvRHS_def, weightedInner_sub_right, weightedInner_smul_right, weightedInner_smul_right]
    have h1 : weightedInner (fun _ ↦ h) (fun _ ↦ 1) (skewConvMatrix N c h (u t) *ᵥ u t) = 0 := by
      rw [weightedInner_apply]
      simp only [one_mul, ← Finset.mul_sum, sum_skewConvMatrix_mulVec_self, mul_zero]
    have h2 : weightedInner (fun _ ↦ h) (fun _ ↦ 1) (thirdOrderSkewMatrix N h *ᵥ u t) = 0 := by
      rw [weightedInner_apply]
      simp only [one_mul, ← Finset.mul_sum, sum_thirdOrderSkewMatrix_mulVec, mul_zero]
    rw [h1, h2, mul_zero, mul_zero, sub_self]
  simpa only [hzero] using hd

/-- Semi-discrete periodic KdV kinetic-energy conservation: `dE_h/dt = 0` for all parameters
`ε, μ`. -/
theorem hasDerivAt_discreteEnergy_kdv {c ε μ h : ℝ} {u : ℝ → ZMod N → ℝ} {t : ℝ}
    (hu : HasDerivAt u (kdvRHS N c ε μ h (u t)) t) :
    HasDerivAt (fun τ ↦ discreteEnergy (fun _ ↦ h) (u τ)) 0 t := by
  have hd := hasDerivAt_discreteEnergy (ξ := fun _ ↦ h) hu
  have hzero : weightedInner (fun _ ↦ h) (u t) (kdvRHS N c ε μ h (u t)) = 0 := by
    rw [kdvRHS_def, weightedInner_sub_right, weightedInner_smul_right, weightedInner_smul_right]
    have hw_eq : ∀ v : ZMod N → ℝ, weightedInner (fun _ ↦ h) (u t) v = h * (u t ⬝ᵥ v) :=
      fun v ↦ by
        rw [weightedInner_apply, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hw_eq, hw_eq, dotProduct_skewConvMatrix_mulVec_self, dotProduct_thirdOrderSkewMatrix_mulVec,
      mul_zero, mul_zero, mul_zero, sub_self]
  simpa only [hzero] using hd

/-- Convective prefactor scaling witness: on the linear profile `u(x) = x` sampled at spacing
`h = 1` on `ZMod 5`, the exact Burgers convective term `-(1 / 2) ∂_x (u²) = -u u'` at interior
node `i = 2` equals `-2`, whereas `skewConvMatrix` with `c = 1 / 3` evaluates to `-4` and
`c = 1 / 6` recovers `-2`. -/
theorem burgersConvective_scaling_counterexample :
    let u : ZMod 5 → ℝ := fun i ↦ (i.val : ℝ)
    (skewConvMatrix 5 (1 / 3) 1 u *ᵥ u) (2 : ZMod 5) = -4 ∧
      (skewConvMatrix 5 (1 / 6) 1 u *ᵥ u) (2 : ZMod 5) = -2 := by
  intro u
  have hp : (2 : ZMod 5) + 1 = (3 : ZMod 5) := by decide
  have hm : (2 : ZMod 5) - 1 = (1 : ZMod 5) := by decide
  have hv3 : ((3 : ZMod 5).val : ℝ) = 3 := by
    have h : (3 : ZMod 5).val = 3 := by decide
    rw [h]; norm_num
  have hv2 : ((2 : ZMod 5).val : ℝ) = 2 := by
    have h : (2 : ZMod 5).val = 2 := by decide
    rw [h]; norm_num
  have hv1 : ((1 : ZMod 5).val : ℝ) = 1 := by
    have h : (1 : ZMod 5).val = 1 := by decide
    rw [h]; norm_num
  constructor
  · simp only [skewConvMatrix_mulVec_apply, u, hp, hm, hv3, hv2, hv1]
    norm_num
  · simp only [skewConvMatrix_mulVec_apply, u, hp, hm, hv3, hv2, hv1]
    norm_num

end DiscreteOperators

end Papers.arxiv_2301_13770
