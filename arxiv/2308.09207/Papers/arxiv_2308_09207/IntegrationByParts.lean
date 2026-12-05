module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09207.ScoreSubgaussian

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Conditional Score Integration by Parts, Doubly-Robust Bias, and Efficiency Variance Bound

Formalization of the nonparametric average partial effect setup, coordinate score calculus,
integration-by-parts identity, doubly-robust product bias identity and
Cauchy–Schwarz bound, and Appendix E.1 variance bound from Harvey Klyne
and Rajen D. Shah, *Average partial effect estimation using double machine learning*
(`main_aos.tex`).

## Main declarations

- **Core definitions & coordinate calculus**: `coordUpdate`, `coordUpdate_def`,
  `coordUpdate_apply_self`, `coordUpdate_apply_of_ne`, `coordUpdate_apply`, `coordUpdate_self`,
  `coordUpdate_idem`, `coordUpdate_comm`, `coordUpdate_eq_add_smul`; `coordDeriv`,
  `coordDeriv_def`, `coordDeriv_apply`, `coordDeriv_eq_fderiv`, `coordDeriv_coordUpdate`,
  `coordDeriv_mul`, `coordDeriv_sub`; `condGrad`, `condGrad_def`, `condGrad_apply`; `condScore`,
  `condScore_def`, `condScore_apply`, `condScore_eq_univariateScore`,
  `condScore_apply_eq_deriv_log`; `condScore1D`, `condScore1D_def`, `condScore1D_apply`,
  `condScore1D_eq_deriv_log`; `avgPartialEffect`, `avgPartialEffect_def`,
  `avgPartialEffect_apply`, `avgPartialEffect1D`, `avgPartialEffect1D_def`; `apeInfluence`,
  `apeInfluence_def`, `apeInfluence_apply`, `apeInfluence_apply_coord`, `apeInfluence1D`,
  `apeInfluence1D_def`, `apeInfluence1D_apply`; `apeEfficiencyCov`, `apeEfficiencyCov_def`,
  `apeEfficiencyCov_apply`, `isSymm_apeEfficiencyCov`, `posSemidef_apeEfficiencyCov`;
  `coordSplitEquiv`, `coordSplitEquiv_apply`, `coordSplitEquiv_symm_apply_self`,
  `coordSplitEquiv_symm_apply_of_ne`, `coordUpdate_coordSplitEquiv_symm`,
  `measurePreserving_coordSplitEquiv`.
- **Integration by parts & doubly-robust bias**:
  `integral_deriv_add_condScore1D_mul_eq_zero`,
  `integral_deriv_add_condScore1D_mul_eq_zero_of_map`,
  `integral_deriv_add_condScore1D_mul_eq_zero_of_integrable`,
  `integral_coordDeriv_add_condScore_mul_eq_zero`,
  `integral_coordDeriv_add_condScore_mul_eq_zero_of_integrable`;
  `avgPartialEffect_plugin_sub_eq_of_ibp`, `avgPartialEffect_plugin_sub_eq`,
  `sq_avgPartialEffect_plugin_sub_le`, `avgPartialEffect_plugin_sub_eq_zero_of_f_eq`,
  `avgPartialEffect_plugin_sub_eq_zero_of_rho_eq`.
- **Appendix E.1**: `apeEfficiencyVar_1d_eq`,
  `apeEfficiencyVar_1d_le_holder`, `exists_apeEfficiencyVar_1d_le`.

## Source correspondence

- `main_aos.tex`:
  - Section 1.1: `condScore`, `condScore1D`, `condGrad`.
  - Section 2 (`\label{prop:intbyparts}` & lines 317–331): `avgPartialEffect`,
    `integral_deriv_add_condScore1D_mul_eq_zero`,
    `integral_deriv_add_condScore1D_mul_eq_zero_of_map`,
    `integral_coordDeriv_add_condScore_mul_eq_zero`, `avgPartialEffect_plugin_sub_eq`,
    `sq_avgPartialEffect_plugin_sub_le`.
  - Section 2.1 (lines 388–393): `apeInfluence`, `apeEfficiencyCov`.
  - Appendix E.1 (`\label{sec:var_bound}`, lines 2500–2510): `apeEfficiencyVar_1d_eq`,
    `apeEfficiencyVar_1d_le_holder`, `exists_apeEfficiencyVar_1d_le`.

## Formalization Notes

- Appendix E.1 (lines 2502–2503): the source writes `\mathrm{Var}[f'(X, Z)^2]` in place of
  `\mathrm{Var}[f'(X, Z)]`. Formalized with `\mathrm{Var}[f'(X, Z)]` in
  `apeEfficiencyVar_1d_eq`, `apeEfficiencyVar_1d_le_holder`, and `exists_apeEfficiencyVar_1d_le`.
- Appendix E.1 (line 2503): the bound with `C \mathbb{E}|Y - f(X, Z)|^{2+\eta}` holds for fixed
  `P` (`exists_apeEfficiencyVar_1d_le`), while direct Hölder yields exponent `2 / (2 + \eta)`
  (`apeEfficiencyVar_1d_le_holder`).
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory Topology

/-! ### 1. Core Definitions, Coordinate Calculus, and Splitting Equivalence -/

section CoreDefinitions

variable {ι 𝒵 : Type*}

/-- Update coordinate `j` of `x : EuclideanSpace ℝ ι` to `t : ℝ`. -/
noncomputable def coordUpdate (x : EuclideanSpace ℝ ι) (j : ι) (t : ℝ) : EuclideanSpace ℝ ι := by
  classical exact WithLp.toLp 2 (Function.update x.ofLp j t)

/-- Definitional unfolding of `coordUpdate`. -/
theorem coordUpdate_def (x : EuclideanSpace ℝ ι) (j : ι) (t : ℝ) :
    coordUpdate x j t = WithLp.toLp 2 (by classical exact Function.update x.ofLp j t) := by rfl

/-- Evaluating `coordUpdate x j t` at the updated coordinate `j` returns `t`. -/
@[simp, grind =]
theorem coordUpdate_apply_self (x : EuclideanSpace ℝ ι) (j : ι) (t : ℝ) :
    coordUpdate x j t j = t := by classical simp [coordUpdate_def]

/-- Evaluating `coordUpdate x j t` at any coordinate `k ≠ j` returns `x k`. -/
@[simp]
theorem coordUpdate_apply_of_ne (x : EuclideanSpace ℝ ι) {j k : ι} (h : k ≠ j) (t : ℝ) :
    coordUpdate x j t k = x k := by classical simp [coordUpdate_def, h]

/-- Pointwise evaluation of `coordUpdate x j t` with explicit `DecidableEq`. -/
theorem coordUpdate_apply [DecidableEq ι] (x : EuclideanSpace ℝ ι) (j : ι) (t : ℝ) (k : ι) :
    coordUpdate x j t k = if k = j then t else x k := by
  by_cases h : k = j <;> simp [h]

/-- Updating coordinate `j` of `x` to `x j` leaves `x` unchanged. -/
@[simp]
theorem coordUpdate_self (x : EuclideanSpace ℝ ι) (j : ι) : coordUpdate x j (x j) = x := by
  classical ext k; by_cases h : k = j <;> simp [h]

/-- Successive updates on the same coordinate `j` overwrite the first update. -/
@[simp]
theorem coordUpdate_idem (x : EuclideanSpace ℝ ι) (j : ι) (t s : ℝ) :
    coordUpdate (coordUpdate x j t) j s = coordUpdate x j s := by
  classical ext k; by_cases h : k = j <;> simp [h]

/-- Coordinate updates on distinct coordinates `j ≠ k` commute. -/
theorem coordUpdate_comm (x : EuclideanSpace ℝ ι) {j k : ι} (h : j ≠ k) (t s : ℝ) :
    coordUpdate (coordUpdate x j t) k s = coordUpdate (coordUpdate x k s) j t := by
  classical
  ext i
  by_cases hj : i = j
  · subst hj; simp [h]
  · by_cases hk : i = k <;> simp [hj, hk, h.symm]

/-- Additive decomposition of `coordUpdate` along the unit coordinate vector. -/
theorem coordUpdate_eq_add_smul [DecidableEq ι] (x : EuclideanSpace ℝ ι) (j : ι) (t : ℝ) :
    coordUpdate x j t = x + (t - x j) • EuclideanSpace.single j 1 := by
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
  by_cases h : k = j <;> simp [h]

/-- Partial derivative of `h : EuclideanSpace ℝ ι → ℝ` with respect to coordinate `j` at `x`. -/
noncomputable def coordDeriv (j : ι) (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  deriv (fun t : ℝ ↦ h (coordUpdate x j t)) (x j)

/-- Definitional unfolding of `coordDeriv`. -/
theorem coordDeriv_def (j : ι) (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    coordDeriv j h x = deriv (fun t : ℝ ↦ h (coordUpdate x j t)) (x j) := by rfl

/-- Pointwise evaluation of `coordDeriv`. -/
@[simp, grind =]
theorem coordDeriv_apply (j : ι) (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    coordDeriv j h x = deriv (fun t : ℝ ↦ h (coordUpdate x j t)) (x j) := by rfl

/-- Compatibility of `coordDeriv` with `fderiv` when `h` is differentiable at `x`. -/
theorem coordDeriv_eq_fderiv [Finite ι] [DecidableEq ι] {h : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (j : ι) (hh : DifferentiableAt ℝ h x) :
    coordDeriv j h x = fderiv ℝ h x (EuclideanSpace.single j 1) := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  have h_upd : HasDerivAt (fun s : ℝ ↦ coordUpdate x j s) (EuclideanSpace.single j 1) (x j) := by
    have heq : (fun s : ℝ ↦ coordUpdate x j s) =
        fun s ↦ x + (s - x j) • EuclideanSpace.single j 1 :=
      funext (coordUpdate_eq_add_smul x j)
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - x j) • EuclideanSpace.single j (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single j 1) (x j) :=
      ((hasDerivAt_id (x j)).sub_const (x j)).smul_const (EuclideanSpace.single j 1)
    simpa only [one_smul] using h1.const_add x
  rw [coordDeriv_apply]
  have h0 := hh.hasFDerivAt
  rw [← coordUpdate_self x j] at h0
  exact ((h0.comp_hasDerivAt (x j) h_upd).congr_deriv (by rw [coordUpdate_self])).deriv

/-- Evaluating `coordDeriv j h` at `coordUpdate x j t` equals the slice derivative at `t`. -/
theorem coordDeriv_coordUpdate (j : ι) (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (t : ℝ) :
    coordDeriv j h (coordUpdate x j t) = deriv (fun s : ℝ ↦ h (coordUpdate x j s)) t := by
  simp only [coordDeriv_apply, coordUpdate_idem, coordUpdate_apply_self]

/-- Product rule for `coordDeriv` along coordinate `j`. -/
theorem coordDeriv_mul {j : ι} {h₁ h₂ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hh₁ : DifferentiableAt ℝ (fun t : ℝ ↦ h₁ (coordUpdate x j t)) (x j))
    (hh₂ : DifferentiableAt ℝ (fun t : ℝ ↦ h₂ (coordUpdate x j t)) (x j)) :
    coordDeriv j (fun u ↦ h₁ u * h₂ u) x =
      coordDeriv j h₁ x * h₂ x + h₁ x * coordDeriv j h₂ x := by
  simp only [coordDeriv_apply]
  have hmul : (fun t : ℝ ↦ h₁ (coordUpdate x j t) * h₂ (coordUpdate x j t)) =
      (fun t ↦ h₁ (coordUpdate x j t)) * fun t ↦ h₂ (coordUpdate x j t) := rfl
  rw [hmul, (hh₁.hasDerivAt.mul hh₂.hasDerivAt).deriv]
  simp [coordUpdate_self]

/-- Difference rule for `coordDeriv` along coordinate `j`. -/
theorem coordDeriv_sub {j : ι} {h₁ h₂ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hh₁ : DifferentiableAt ℝ (fun t : ℝ ↦ h₁ (coordUpdate x j t)) (x j))
    (hh₂ : DifferentiableAt ℝ (fun t : ℝ ↦ h₂ (coordUpdate x j t)) (x j)) :
    coordDeriv j (fun u ↦ h₁ u - h₂ u) x = coordDeriv j h₁ x - coordDeriv j h₂ x := by
  simp only [coordDeriv_apply]
  exact (hh₁.hasDerivAt.sub hh₂.hasDerivAt).deriv

/-- Conditional gradient `∇_x f(x, z)` in `EuclideanSpace ℝ ι`. -/
noncomputable def condGrad (f : EuclideanSpace ℝ ι → 𝒵 → ℝ) (x : EuclideanSpace ℝ ι)
    (z : 𝒵) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ coordDeriv j (fun u ↦ f u z) x)

/-- Definitional unfolding of `condGrad`. -/
theorem condGrad_def (f : EuclideanSpace ℝ ι → 𝒵 → ℝ) (x : EuclideanSpace ℝ ι) (z : 𝒵) :
    condGrad f x z = WithLp.toLp 2 (fun j ↦ coordDeriv j (fun u ↦ f u z) x) := by rfl

/-- Componentwise evaluation of `condGrad`. -/
@[simp, grind =]
theorem condGrad_apply (f : EuclideanSpace ℝ ι → 𝒵 → ℝ) (x : EuclideanSpace ℝ ι) (z : 𝒵)
    (j : ι) : condGrad f x z j = coordDeriv j (fun u ↦ f u z) x := by rfl

/-- Conditional score function `ρ_P(x, z) = ∇_x p(x | z) / p(x | z)` in `EuclideanSpace ℝ ι`. -/
noncomputable def condScore (p : EuclideanSpace ℝ ι → 𝒵 → ℝ) (x : EuclideanSpace ℝ ι)
    (z : 𝒵) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ coordDeriv j (fun u ↦ p u z) x / p x z)

/-- Definitional unfolding of `condScore`. -/
theorem condScore_def (p : EuclideanSpace ℝ ι → 𝒵 → ℝ) (x : EuclideanSpace ℝ ι) (z : 𝒵) :
    condScore p x z = WithLp.toLp 2 (fun j ↦ coordDeriv j (fun u ↦ p u z) x / p x z) := by rfl

/-- Componentwise evaluation of `condScore`. -/
@[simp, grind =]
theorem condScore_apply (p : EuclideanSpace ℝ ι → 𝒵 → ℝ) (x : EuclideanSpace ℝ ι) (z : 𝒵)
    (j : ι) : condScore p x z j = coordDeriv j (fun u ↦ p u z) x / p x z := by rfl

/-- Slice representation of `condScore` via `univariateScore`. -/
theorem condScore_eq_univariateScore (p : EuclideanSpace ℝ ι → 𝒵 → ℝ) (x : EuclideanSpace ℝ ι)
    (z : 𝒵) (j : ι) :
    condScore p x z j = univariateScore (fun t : ℝ ↦ p (coordUpdate x j t) z) (x j) := by
  rw [condScore_apply, coordDeriv_apply, univariateScore_apply, coordUpdate_self]

/-- Logarithmic-derivative representation of `condScore p x z j` when `0 < p x z`. -/
theorem condScore_apply_eq_deriv_log {p : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {x : EuclideanSpace ℝ ι} {z : 𝒵} {j : ι} (hp_pos : 0 < p x z)
    (hp_diff : DifferentiableAt ℝ (fun t : ℝ ↦ p (coordUpdate x j t) z) (x j)) :
    condScore p x z j = deriv (fun t : ℝ ↦ Real.log (p (coordUpdate x j t) z)) (x j) := by
  rw [condScore_eq_univariateScore]
  exact univariateScore_eq_deriv_log (by rwa [coordUpdate_self]) hp_diff

/-- Univariate conditional score `ρ(x, z) = ∂_x p(x | z) / p(x | z)` on `ℝ × 𝒵`. -/
noncomputable def condScore1D (p : ℝ → 𝒵 → ℝ) (x : ℝ) (z : 𝒵) : ℝ :=
  univariateScore (fun u ↦ p u z) x

/-- Definitional unfolding of `condScore1D`. -/
theorem condScore1D_def (p : ℝ → 𝒵 → ℝ) :
    condScore1D p = fun x z ↦ univariateScore (fun u ↦ p u z) x := by rfl

/-- Pointwise evaluation of `condScore1D`. -/
@[simp, grind =]
theorem condScore1D_apply (p : ℝ → 𝒵 → ℝ) (x : ℝ) (z : 𝒵) :
    condScore1D p x z = univariateScore (fun u ↦ p u z) x := by rfl

/-- Logarithmic-derivative representation of `condScore1D p x z` when `0 < p x z`. -/
theorem condScore1D_eq_deriv_log {p : ℝ → 𝒵 → ℝ} {x : ℝ} {z : 𝒵} (hp_pos : 0 < p x z)
    (hp_diff : DifferentiableAt ℝ (fun u ↦ p u z) x) :
    condScore1D p x z = deriv (fun u ↦ Real.log (p u z)) x :=
  univariateScore_eq_deriv_log hp_pos hp_diff

/-- Average partial effect `θ_P = E_P[∇_x f(X, Z)]` on `Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)`. -/
noncomputable def avgPartialEffect [Fintype ι] [MeasurableSpace 𝒵]
    (P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)) (f : EuclideanSpace ℝ ι → 𝒵 → ℝ) :
    EuclideanSpace ℝ ι :=
  ∫ ω, condGrad f ω.2.1 ω.2.2 ∂P

/-- Definitional unfolding of `avgPartialEffect`. -/
theorem avgPartialEffect_def [Fintype ι] [MeasurableSpace 𝒵]
    (P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)) (f : EuclideanSpace ℝ ι → 𝒵 → ℝ) :
    avgPartialEffect P f = ∫ ω, condGrad f ω.2.1 ω.2.2 ∂P := by rfl

/-- Coordinatewise evaluation of `avgPartialEffect` under coordinate integrability. -/
theorem avgPartialEffect_apply [Fintype ι] [MeasurableSpace 𝒵]
    {P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} {f : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hf : ∀ j, Integrable (fun ω ↦ condGrad f ω.2.1 ω.2.2 j) P) (j : ι) :
    avgPartialEffect P f j = ∫ ω, condGrad f ω.2.1 ω.2.2 j ∂P :=
  eval_integral_piLp hf j

/-- Univariate average partial effect `θ_P = E_P[f'(X, Z)]` on `Measure (ℝ × ℝ × 𝒵)`. -/
noncomputable def avgPartialEffect1D [MeasurableSpace 𝒵]
    (P : Measure (ℝ × ℝ × 𝒵)) (f : ℝ → 𝒵 → ℝ) : ℝ :=
  ∫ ω, deriv (fun u ↦ f u ω.2.2) ω.2.1 ∂P

/-- Definitional unfolding of `avgPartialEffect1D`. -/
theorem avgPartialEffect1D_def [MeasurableSpace 𝒵]
    (P : Measure (ℝ × ℝ × 𝒵)) (f : ℝ → 𝒵 → ℝ) :
    avgPartialEffect1D P f = ∫ ω, deriv (fun u ↦ f u ω.2.2) ω.2.1 ∂P := by rfl

/-- Doubly-robust efficient influence function
`ψ(y, x, z) = ∇_x f(x, z) - (y - f(x, z)) • ρ(x, z) - θ`. -/
noncomputable def apeInfluence (f : EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (ρ : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι)
    (ω : ℝ × EuclideanSpace ℝ ι × 𝒵) : EuclideanSpace ℝ ι :=
  condGrad f ω.2.1 ω.2.2 - (ω.1 - f ω.2.1 ω.2.2) • ρ ω.2.1 ω.2.2 - θ

/-- Definitional unfolding of `apeInfluence`. -/
theorem apeInfluence_def (f : EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (ρ : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    apeInfluence f ρ θ =
      fun ω ↦ condGrad f ω.2.1 ω.2.2 - (ω.1 - f ω.2.1 ω.2.2) • ρ ω.2.1 ω.2.2 - θ := by rfl

/-- Pointwise evaluation of `apeInfluence`. -/
@[simp, grind =]
theorem apeInfluence_apply (f : EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (ρ : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι)
    (ω : ℝ × EuclideanSpace ℝ ι × 𝒵) :
    apeInfluence f ρ θ ω =
      condGrad f ω.2.1 ω.2.2 - (ω.1 - f ω.2.1 ω.2.2) • ρ ω.2.1 ω.2.2 - θ := by rfl

/-- Coordinatewise evaluation of `apeInfluence`. -/
theorem apeInfluence_apply_coord (f : EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (ρ : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι)
    (ω : ℝ × EuclideanSpace ℝ ι × 𝒵) (j : ι) :
    apeInfluence f ρ θ ω j =
      condGrad f ω.2.1 ω.2.2 j - (ω.1 - f ω.2.1 ω.2.2) * ρ ω.2.1 ω.2.2 j - θ j := by rfl

/-- Univariate efficient influence function
`ψ(y, x, z) = ∂_x f(x, z) - (y - f(x, z)) * ρ(x, z) - θ`. -/
noncomputable def apeInfluence1D (f ρ : ℝ → 𝒵 → ℝ) (θ : ℝ) (ω : ℝ × ℝ × 𝒵) : ℝ :=
  deriv (fun u ↦ f u ω.2.2) ω.2.1 - (ω.1 - f ω.2.1 ω.2.2) * ρ ω.2.1 ω.2.2 - θ

/-- Definitional unfolding of `apeInfluence1D`. -/
theorem apeInfluence1D_def (f ρ : ℝ → 𝒵 → ℝ) (θ : ℝ) :
    apeInfluence1D f ρ θ =
      fun ω ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1 - (ω.1 - f ω.2.1 ω.2.2) * ρ ω.2.1 ω.2.2 - θ := by
  rfl

/-- Pointwise evaluation of `apeInfluence1D`. -/
@[simp, grind =]
theorem apeInfluence1D_apply (f ρ : ℝ → 𝒵 → ℝ) (θ : ℝ) (ω : ℝ × ℝ × 𝒵) :
    apeInfluence1D f ρ θ ω =
      deriv (fun u ↦ f u ω.2.2) ω.2.1 - (ω.1 - f ω.2.1 ω.2.2) * ρ ω.2.1 ω.2.2 - θ := by rfl

/-- Efficiency covariance matrix `Σ_P = E_P[ψ(Y, X, Z) ψ(Y, X, Z)ᵀ]`. -/
noncomputable def apeEfficiencyCov [MeasurableSpace 𝒵]
    (P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (ψ : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ ∫ ω, ψ ω a * ψ ω b ∂P

/-- Definitional unfolding of `apeEfficiencyCov`. -/
theorem apeEfficiencyCov_def [MeasurableSpace 𝒵]
    (P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (ψ : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι) :
    apeEfficiencyCov P ψ = Matrix.of fun a b ↦ ∫ ω, ψ ω a * ψ ω b ∂P := by rfl

/-- Entrywise evaluation of `apeEfficiencyCov`. -/
@[simp, grind =]
theorem apeEfficiencyCov_apply [MeasurableSpace 𝒵]
    (P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (ψ : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι) (a b : ι) :
    apeEfficiencyCov P ψ a b = ∫ ω, ψ ω a * ψ ω b ∂P := by rfl

/-- Symmetry of the efficiency covariance matrix `apeEfficiencyCov P ψ`. -/
theorem isSymm_apeEfficiencyCov [MeasurableSpace 𝒵]
    (P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (ψ : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι) :
    (apeEfficiencyCov P ψ).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, apeEfficiencyCov_apply]
  exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)

/-- Positive semidefiniteness of `apeEfficiencyCov P ψ` for `ψ` in `L²(P)`. -/
theorem posSemidef_apeEfficiencyCov [Finite ι] [MeasurableSpace 𝒵]
    {P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)}
    {ψ : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι}
    (hψ : ∀ a, MemLp (fun ω ↦ ψ ω a) 2 P) :
    (apeEfficiencyCov P ψ).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_apeEfficiencyCov P ψ)) fun v ↦ ?_
  have hint : ∀ a b, Integrable (fun ω ↦ v a * (v b * (ψ ω a * ψ ω b))) P := fun a b ↦
    (((hψ a).integrable_mul (hψ b)).const_mul (v b)).const_mul (v a)
  have hsum_eq : star v ⬝ᵥ (apeEfficiencyCov P ψ) *ᵥ v =
      ∫ ω, (∑ a : ι, v a * ψ ω a) ^ 2 ∂P := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, apeEfficiencyCov_apply, Finset.mul_sum]
    have hinner : ∀ a : ι,
        ∑ b : ι, v a * ((∫ ω, ψ ω a * ψ ω b ∂P) * v b) =
          ∫ ω, ∑ b : ι, v a * (v b * (ψ ω a * ψ ω b)) ∂P := fun a ↦ by
      have h1 : ∑ b : ι, v a * ((∫ ω, ψ ω a * ψ ω b ∂P) * v b) =
          ∑ b : ι, ∫ ω, v a * (v b * (ψ ω a * ψ ω b)) ∂P := Finset.sum_congr rfl fun b _ ↦ by
        rw [mul_comm _ (v b), ← integral_const_mul, ← integral_const_mul]
      rw [h1, ← integral_finsetSum _ fun b _ ↦ hint a b]
    simp_rw [hinner]
    rw [← integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; conv_rhs => rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum_eq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Measurable equivalence splitting `EuclideanSpace ℝ ι` into coordinate `j` and
`{i : ι // i ≠ j}`. -/
noncomputable def coordSplitEquiv (j : ι) :
    EuclideanSpace ℝ ι ≃ᵐ ℝ × EuclideanSpace ℝ {i : ι // i ≠ j} where
  toFun x := (x j, WithLp.toLp 2 (fun i : {k : ι // k ≠ j} ↦ x i.1))
  invFun p := by
    classical exact WithLp.toLp 2 fun k ↦ if h : k = j then p.1 else p.2 ⟨k, h⟩
  left_inv x := by classical ext k; by_cases h : k = j <;> simp [h]
  right_inv p := by classical refine Prod.ext (by simp) ?_; ext ⟨k, hk⟩; simp [hk]
  measurable_toFun := by
    refine ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (ι → ℝ))).prodMk ?_
    exact (WithLp.measurable_toLp 2 _).comp
      (Measurable.of_eval fun i ↦ (measurable_pi_apply i.1).comp (WithLp.measurable_ofLp 2 _))
  measurable_invFun := by
    classical
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun k ↦ ?_)
    by_cases h : k = j
    · subst h; simpa using measurable_fst
    · simp only [h, ↓reduceDIte]
      exact ((measurable_pi_apply (⟨k, h⟩ : {i : ι // i ≠ j})).comp
        (WithLp.measurable_ofLp 2 _)).comp measurable_snd

/-- Forward evaluation of `coordSplitEquiv`. -/
@[simp, grind =]
theorem coordSplitEquiv_apply (j : ι) (x : EuclideanSpace ℝ ι) :
    coordSplitEquiv j x = (x j, WithLp.toLp 2 (fun i : {k : ι // k ≠ j} ↦ x i.1)) := by rfl

/-- Inverse evaluation of `coordSplitEquiv` at coordinate `j`. -/
@[simp]
theorem coordSplitEquiv_symm_apply_self (j : ι) (p : ℝ × EuclideanSpace ℝ {i : ι // i ≠ j}) :
    (coordSplitEquiv j).symm p j = p.1 := by classical simp [coordSplitEquiv]

/-- Inverse evaluation of `coordSplitEquiv` off coordinate `j`. -/
@[simp]
theorem coordSplitEquiv_symm_apply_of_ne {j k : ι} (h : k ≠ j)
    (p : ℝ × EuclideanSpace ℝ {i : ι // i ≠ j}) :
    (coordSplitEquiv j).symm p k = p.2 ⟨k, h⟩ := by classical simp [coordSplitEquiv, h]

/-- Updating coordinate `j` of `(coordSplitEquiv j).symm (t, y)` to `s` replaces `t` by `s`. -/
theorem coordUpdate_coordSplitEquiv_symm (j : ι) (t s : ℝ)
    (y : EuclideanSpace ℝ {i : ι // i ≠ j}) :
    coordUpdate ((coordSplitEquiv j).symm (t, y)) j s = (coordSplitEquiv j).symm (s, y) := by
  ext k; by_cases h : k = j <;> simp [h]

/-- Splitting `EuclideanSpace ℝ ι` along coordinate `j` preserves Lebesgue volume. -/
theorem measurePreserving_coordSplitEquiv [Fintype ι] [DecidableEq ι] (j : ι) :
    MeasurePreserving (coordSplitEquiv j) volume (volume.prod volume) := by
  let e : (ι → ℝ) ≃ᵐ ℝ × ({i : ι // i ≠ j} → ℝ) :=
    ((MeasurableEquiv.toLp 2 (ι → ℝ)).trans (coordSplitEquiv j)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 ({i : ι // i ≠ j} → ℝ)).symm)
  have he_symm : MeasurePreserving e.symm (volume.prod volume) volume := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [volume_pi]
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    have hpre : e.symm ⁻¹' Set.pi Set.univ s =
        s j ×ˢ Set.pi Set.univ (fun i : {k : ι // k ≠ j} ↦ s i.1) := by
      ext ⟨t, y⟩
      have hself : e.symm (t, y) j = t := by
        change (coordSplitEquiv j).symm (t, WithLp.toLp 2 y) j = t
        simp
      have hne : ∀ {k : ι} (hk : k ≠ j), e.symm (t, y) k = y ⟨k, hk⟩ := by
        intro k hk
        change (coordSplitEquiv j).symm (t, WithLp.toLp 2 y) k = y ⟨k, hk⟩
        simp [hk]
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h
        exact ⟨hself ▸ h j, fun i ↦ hne i.2 ▸ h i.1⟩
      · rintro ⟨ht, hy⟩ k
        by_cases hk : k = j
        · subst hk; rwa [hself]
        · rw [hne hk]; exact hy ⟨k, hk⟩
    rw [e.symm.map_apply, hpre, Measure.prod_prod, Measure.pi_pi]
    exact (Fintype.prod_eq_mul_prod_subtype_ne (fun k ↦ (volume : Measure ℝ) (s k)) j).symm
  have he : MeasurePreserving e volume (volume.prod volume) := he_symm.symm
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp {i : ι // i ≠ j})
  have hcomp : ⇑(coordSplitEquiv j) =
      Prod.map id (WithLp.toLp 2) ∘ ⇑e ∘ ⇑(MeasurableEquiv.toLp 2 (ι → ℝ)).symm := by
    funext x
    rfl
  rw [hcomp]
  exact h3.comp (he.comp h1)

end CoreDefinitions

/-! ### 2. Integration by Parts -/

section IntegrationByParts

private lemma integral_deriv_add_univariateScore_mul_eq_zero {p g : ℝ → ℝ}
    (hp_diff : Differentiable ℝ p) (hp_pos : ∀ x, 0 < p x) (hg_diff : Differentiable ℝ g)
    (hint : Integrable (fun x ↦ (deriv g x + univariateScore p x * g x) * p x) volume)
    (hbound : ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n ↦ g (b n) * p (b n) - g (a n) * p (a n)) atTop (𝓝 0)) :
    ∫ x, (deriv g x + univariateScore p x * g x) * p x = 0 := by
  rcases hbound with ⟨a, b, ha_bot, hb_top, hlim⟩
  have hderiv : ∀ x, HasDerivAt (fun u ↦ g u * p u)
      ((deriv g x + univariateScore p x * g x) * p x) x := fun x ↦ by
    refine ((hg_diff x).hasDerivAt.mul (hp_diff x).hasDerivAt).congr_deriv ?_
    have hdp : deriv p x = univariateScore p x * p x := by
      rw [univariateScore_apply, div_mul_cancel₀ _ (hp_pos x).ne']
    rw [hdp]; ring
  have hftc : ∀ n, ∫ x in a n..b n, (deriv g x + univariateScore p x * g x) * p x =
      g (b n) * p (b n) - g (a n) * p (a n) := fun n ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint.intervalIntegrable
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral hint ha_bot hb_top)
    (hlim.congr fun n ↦ (hftc n).symm)

private lemma aemeasurable_uncurry_deriv {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [SFinite P_Z] {h : ℝ → 𝒵 → ℝ}
    (hh_aem : AEMeasurable (Function.uncurry h) (volume.prod P_Z))
    (hh_diff : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ h x z)) :
    AEMeasurable (fun xz : ℝ × 𝒵 ↦ deriv (fun u ↦ h u xz.2) xz.1) (volume.prod P_Z) := by
  have hae :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P_Z)).ae hh_diff
  set dq : ℕ → ℝ × 𝒵 → ℝ := fun n xz ↦
    ((n : ℝ) + 1) * (h (xz.1 + 1 / ((n : ℝ) + 1)) xz.2 - h xz.1 xz.2)
  have hdq_aem : ∀ n, AEMeasurable (dq n) (volume.prod P_Z) := fun n ↦ by
    have hshift : MeasurePreserving (fun xz : ℝ × 𝒵 ↦ (xz.1 + 1 / ((n : ℝ) + 1), xz.2))
        (volume.prod P_Z) (volume.prod P_Z) :=
      (measurePreserving_add_right volume (1 / ((n : ℝ) + 1))).prod (MeasurePreserving.id P_Z)
    exact ((hh_aem.comp_quasiMeasurePreserving hshift.quasiMeasurePreserving).sub
      hh_aem).const_mul _
  have hd_tendsto : ∀ᵐ xz : ℝ × 𝒵 ∂(volume.prod P_Z),
      Tendsto (fun n ↦ dq n xz) atTop (𝓝 (deriv (fun u ↦ h u xz.2) xz.1)) := by
    filter_upwards [hae] with xz hxz
    have hstep : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
    refine (((hxz xz.1).hasDerivAt.tendsto_slope_zero).comp hstep).congr fun n ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, one_div, inv_inv, dq]
  exact aemeasurable_of_tendsto_metrizable_ae' (β := ℝ) hdq_aem hd_tendsto

private lemma aemeasurable_uncurry_coordDeriv {ι 𝒵 : Type*} [Fintype ι] [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [SFinite P_Z] {h : EuclideanSpace ℝ ι → 𝒵 → ℝ} (j : ι)
    (hh_aem : AEMeasurable (Function.uncurry h) (volume.prod P_Z))
    (hh_diff : ∀ᵐ z ∂P_Z, ∀ x : EuclideanSpace ℝ ι,
      Differentiable ℝ (fun t : ℝ ↦ h (coordUpdate x j t) z)) :
    AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
      coordDeriv j (fun u ↦ h u xz.2) xz.1) (volume.prod P_Z) := by
  classical
  have hae : ∀ᵐ xz : EuclideanSpace ℝ ι × 𝒵 ∂(volume.prod P_Z),
      Differentiable ℝ (fun t : ℝ ↦ h (coordUpdate xz.1 j t) xz.2) :=
    (Measure.quasiMeasurePreserving_snd.ae hh_diff).mono fun xz hxz ↦ hxz xz.1
  set dq : ℕ → EuclideanSpace ℝ ι × 𝒵 → ℝ := fun n xz ↦
    ((n : ℝ) + 1) * (h (xz.1 + (1 / ((n : ℝ) + 1)) • EuclideanSpace.single j 1) xz.2 -
      h xz.1 xz.2)
  have hdq_aem : ∀ n, AEMeasurable (dq n) (volume.prod P_Z) := fun n ↦ by
    have hshift : MeasurePreserving (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
          (xz.1 + (1 / ((n : ℝ) + 1)) • EuclideanSpace.single j 1, xz.2))
        (volume.prod P_Z) (volume.prod P_Z) :=
      (measurePreserving_add_right volume
        ((1 / ((n : ℝ) + 1)) • EuclideanSpace.single j 1)).prod (MeasurePreserving.id P_Z)
    exact ((hh_aem.comp_quasiMeasurePreserving hshift.quasiMeasurePreserving).sub
      hh_aem).const_mul _
  have hd_tendsto : ∀ᵐ xz : EuclideanSpace ℝ ι × 𝒵 ∂(volume.prod P_Z),
      Tendsto (fun n ↦ dq n xz) atTop (𝓝 (coordDeriv j (fun u ↦ h u xz.2) xz.1)) := by
    filter_upwards [hae] with xz hxz
    have hstep : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
    rw [coordDeriv_apply]
    refine (((hxz (xz.1 j)).hasDerivAt.tendsto_slope_zero).comp hstep).congr fun n ↦ ?_
    have heq : coordUpdate xz.1 j (xz.1 j + (1 / ((n : ℝ) + 1))) =
        xz.1 + (1 / ((n : ℝ) + 1)) • EuclideanSpace.single j 1 := by
      rw [coordUpdate_eq_add_smul]; simp
    simp only [Function.comp_apply, smul_eq_mul, coordUpdate_self, dq]
    rw [heq, one_div, inv_inv]
  exact aemeasurable_of_tendsto_metrizable_ae' (β := ℝ) hdq_aem hd_tendsto

private lemma integrable_and_integral_withDensity_snd {α 𝒵 : Type*} [MeasurableSpace α]
    [MeasurableSpace 𝒵] {P : Measure (ℝ × α × 𝒵)} {P_Z : Measure 𝒵}
    {μ₀ : Measure α} {p : α → 𝒵 → ℝ} {φ : α × 𝒵 → ℝ}
    (hp_aem : AEMeasurable (Function.uncurry p) (μ₀.prod P_Z))
    (hp_nonneg : ∀ᵐ xz ∂(μ₀.prod P_Z), 0 ≤ p xz.1 xz.2)
    (hXZ : P.map Prod.snd =
      (μ₀.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hφ_aem : AEMeasurable φ (μ₀.prod P_Z))
    (hint : Integrable (fun ω : ℝ × α × 𝒵 ↦ φ ω.2) P) :
    Integrable (fun xz : α × 𝒵 ↦ φ xz * p xz.1 xz.2) (μ₀.prod P_Z) ∧
      ∫ ω : ℝ × α × 𝒵, φ ω.2 ∂P = ∫ xz : α × 𝒵, φ xz * p xz.1 xz.2 ∂(μ₀.prod P_Z) := by
  have hp_eq : (fun xz : α × 𝒵 ↦ ENNReal.ofReal (Function.uncurry p xz)) =
      fun xz ↦ ENNReal.ofReal (p xz.1 xz.2) := rfl
  have hp_enn : AEMeasurable (fun xz : α × 𝒵 ↦ ENNReal.ofReal (p xz.1 xz.2)) (μ₀.prod P_Z) :=
    hp_eq ▸ hp_aem.ennreal_ofReal
  set ν := (μ₀.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2))
  have hφ_ν : AEStronglyMeasurable φ ν :=
    (hφ_aem.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
  have hφ_map : AEStronglyMeasurable φ (P.map Prod.snd) := hXZ ▸ hφ_ν
  have hint_ν : Integrable φ ν := by
    rw [← hXZ]
    exact (integrable_map_measure hφ_map measurable_snd.aemeasurable).mpr hint
  have hint_prod : Integrable (fun xz : α × 𝒵 ↦ φ xz * p xz.1 xz.2) (μ₀.prod P_Z) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hp_enn
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_ν
    refine hint_ν.congr ?_
    filter_upwards [hp_nonneg] with xz hxz
    rw [ENNReal.toReal_ofReal hxz, smul_eq_mul, mul_comm]
  refine ⟨hint_prod, ?_⟩
  have heq_map : ∫ ω : ℝ × α × 𝒵, φ ω.2 ∂P = ∫ xz : α × 𝒵, φ xz ∂ν := by
    rw [← hXZ, integral_map measurable_snd.aemeasurable hφ_map]
  rw [heq_map, integral_withDensity_eq_integral_toReal_smul₀ hp_enn
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hp_nonneg] with xz hxz
  rw [ENNReal.toReal_ofReal hxz, smul_eq_mul, mul_comm]

/-- **1D Conditional Integration by Parts (Density-Weighted Form)**:
for `p, g : ℝ → 𝒵 → ℝ` differentiable in `x` with `p > 0` for `P_Z`-a.e. `z`, integrable
`g' p + ρ g p` on `volume.prod P_Z`, and `P_Z`-a.e. boundary vanishing along sequences
`a_n → -∞`, `b_n → +∞` (without measurability assumptions on `z ↦ (a_n, b_n)`),
the total integral vanishes. -/
theorem integral_deriv_add_condScore1D_mul_eq_zero {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [SFinite P_Z] {p g : ℝ → 𝒵 → ℝ}
    (hp_cond : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ p x z) ∧ ∀ x, 0 < p x z)
    (hg_diff : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ g x z))
    (hint : Integrable (fun xz : ℝ × 𝒵 ↦
      (deriv (fun u ↦ g u xz.2) xz.1 + condScore1D p xz.1 xz.2 * g xz.1 xz.2) *
        p xz.1 xz.2) (volume.prod P_Z))
    (hbound : ∀ᵐ z ∂P_Z, ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n ↦ g (b n) z * p (b n) z - g (a n) z * p (a n) z) atTop (𝓝 0)) :
    ∫ xz : ℝ × 𝒵,
      (deriv (fun u ↦ g u xz.2) xz.1 + condScore1D p xz.1 xz.2 * g xz.1 xz.2) *
        p xz.1 xz.2 ∂(volume.prod P_Z) = 0 := by
  rw [integral_prod_symm _ hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hp_cond, hg_diff, hint.prod_left_ae, hbound] with z ⟨hp_d, hp_pos⟩ hg_d hiz hbz
  exact integral_deriv_add_univariateScore_mul_eq_zero hp_d hp_pos hg_d hiz hbz

/-- **1D Conditional Integration by Parts (Joint Measure Form)**:
for `(Y, X, Z) ~ P` on `ℝ × ℝ × 𝒵` whose `(X, Z)` marginal has conditional density `p(x | z)` with
respect to `volume.prod P_Z`, `E_P[g'(X, Z) + ρ_P(X, Z) g(X, Z)] = 0` under differentiability,
integrability, and `P_Z`-a.e. tail cancellation without measurability of `z ↦ (a_n, b_n)`. -/
theorem integral_deriv_add_condScore1D_mul_eq_zero_of_map {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure (ℝ × ℝ × 𝒵)} {P_Z : Measure 𝒵} [SFinite P_Z] {p g : ℝ → 𝒵 → ℝ}
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hg_aem : AEMeasurable (Function.uncurry g) (volume.prod P_Z))
    (hXZ : P.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hp_cond : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ p x z) ∧ ∀ x, 0 < p x z)
    (hg_diff : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ g x z))
    (hint : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦
      deriv (fun u ↦ g u ω.2.2) ω.2.1 + condScore1D p ω.2.1 ω.2.2 * g ω.2.1 ω.2.2) P)
    (hbound : ∀ᵐ z ∂P_Z, ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n ↦ g (b n) z * p (b n) z - g (a n) z * p (a n) z) atTop (𝓝 0)) :
    ∫ ω : ℝ × ℝ × 𝒵,
      (deriv (fun u ↦ g u ω.2.2) ω.2.1 + condScore1D p ω.2.1 ω.2.2 * g ω.2.1 ω.2.2) ∂P = 0 := by
  set φ : ℝ × 𝒵 → ℝ := fun xz ↦
    deriv (fun u ↦ g u xz.2) xz.1 + condScore1D p xz.1 xz.2 * g xz.1 xz.2
  have hdp := aemeasurable_uncurry_deriv hp_aem (hp_cond.mono fun _ h ↦ h.1)
  have hdg := aemeasurable_uncurry_deriv hg_aem hg_diff
  have hφ_aem : AEMeasurable φ (volume.prod P_Z) := by
    have hp' : AEMeasurable (fun xz : ℝ × 𝒵 ↦ p xz.1 xz.2) (volume.prod P_Z) := hp_aem
    have heq : ((fun xz : ℝ × 𝒵 ↦ deriv (fun u ↦ p u xz.2) xz.1) /
        fun xz : ℝ × 𝒵 ↦ p xz.1 xz.2) = fun xz ↦ condScore1D p xz.1 xz.2 :=
      funext fun xz ↦ by simp [condScore1D_apply, univariateScore_apply]
    have hscore : AEMeasurable (fun xz : ℝ × 𝒵 ↦ condScore1D p xz.1 xz.2) (volume.prod P_Z) :=
      heq ▸ hdp.div hp'
    exact hdg.add (hscore.mul hg_aem)
  have hp_nn : ∀ᵐ xz ∂(volume.prod P_Z), 0 ≤ p xz.1 xz.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hp_cond).mono fun xz hxz ↦ (hxz.2 xz.1).le
  obtain ⟨hint_prod, heq_int⟩ :=
    integrable_and_integral_withDensity_snd hp_aem hp_nn hXZ hφ_aem hint
  rw [heq_int]
  exact integral_deriv_add_condScore1D_mul_eq_zero hp_cond hg_diff hint_prod hbound

/-- Automatic boundary-condition corollary of `integral_deriv_add_condScore1D_mul_eq_zero_of_map`:
when `g(X, Z)` is `P`-integrable, continuity of `x ↦ g x z * p x z` guarantees vanishing tail
sequences `a_n → -∞`, `b_n → +∞` via
`exists_tendsto_atBot_atTop_nhds_zero_of_continuous_of_integrable`. -/
theorem integral_deriv_add_condScore1D_mul_eq_zero_of_integrable {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure (ℝ × ℝ × 𝒵)} {P_Z : Measure 𝒵} [SFinite P_Z] {p g : ℝ → 𝒵 → ℝ}
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hg_aem : AEMeasurable (Function.uncurry g) (volume.prod P_Z))
    (hXZ : P.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hp_cond : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ p x z) ∧ ∀ x, 0 < p x z)
    (hg_diff : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ g x z))
    (hg_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ g ω.2.1 ω.2.2) P)
    (hint : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦
      deriv (fun u ↦ g u ω.2.2) ω.2.1 + condScore1D p ω.2.1 ω.2.2 * g ω.2.1 ω.2.2) P) :
    ∫ ω : ℝ × ℝ × 𝒵,
      (deriv (fun u ↦ g u ω.2.2) ω.2.1 + condScore1D p ω.2.1 ω.2.2 * g ω.2.1 ω.2.2) ∂P = 0 := by
  have hp_nn : ∀ᵐ xz ∂(volume.prod P_Z), 0 ≤ p xz.1 xz.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hp_cond).mono fun xz hxz ↦ (hxz.2 xz.1).le
  obtain ⟨hgp_int, -⟩ :=
    integrable_and_integral_withDensity_snd hp_aem hp_nn hXZ hg_aem hg_int
  have hbound : ∀ᵐ z ∂P_Z, ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n ↦ g (b n) z * p (b n) z - g (a n) z * p (a n) z) atTop (𝓝 0) := by
    filter_upwards [hp_cond, hg_diff, hgp_int.prod_left_ae] with z ⟨hp_d, _⟩ hg_d hiz
    obtain ⟨a, b, ha, hb, hfa, hfb⟩ :=
      exists_tendsto_atBot_atTop_nhds_zero_of_continuous_of_integrable
        (hg_d.continuous.mul hp_d.continuous) hiz
    exact ⟨a, b, ha, hb, by
      simpa only [Function.comp_def, Pi.mul_apply, sub_zero] using hfb.sub hfa⟩
  exact integral_deriv_add_condScore1D_mul_eq_zero_of_map hp_aem hg_aem hXZ hp_cond hg_diff
    hint hbound

private noncomputable def coordProdSplitEquiv {ι 𝒵 : Type*} [MeasurableSpace 𝒵] (j : ι) :
    (EuclideanSpace ℝ ι × 𝒵) ≃ᵐ (ℝ × (EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵)) :=
  ((coordSplitEquiv j).prodCongr (MeasurableEquiv.refl 𝒵)).trans MeasurableEquiv.prodAssoc

private lemma measurePreserving_coordProdSplitEquiv {ι 𝒵 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒵] (P_Z : Measure 𝒵) [SFinite P_Z] (j : ι) :
    MeasurePreserving (coordProdSplitEquiv j) (volume.prod P_Z)
      (volume.prod (volume.prod P_Z)) :=
  (measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure (EuclideanSpace ℝ {i : ι // i ≠ j})) P_Z).comp
    ((measurePreserving_coordSplitEquiv j).prod (MeasurePreserving.id P_Z))

private lemma coordProdSplitEquiv_symm_fst {ι 𝒵 : Type*} [MeasurableSpace 𝒵] (j : ι)
    (t : ℝ) (yz : EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵) :
    ((coordProdSplitEquiv j).symm (t, yz)) = ((coordSplitEquiv j).symm (t, yz.1), yz.2) :=
  rfl

/-- **Multivariate Conditional Integration by Parts**:
for `(Y, X, Z) ~ P` on `ℝ × EuclideanSpace ℝ ι × 𝒵` whose `(X, Z)` marginal has conditional
density `p(x | z)` with respect to `volume.prod P_Z`, if `p` and `g` are differentiable along
coordinate `j` for `P_Z`-a.e. `z`, `∇_j g + ρ_{P, j} g` is `P`-integrable, and for
`(volume.prod P_Z)`-a.e. `(x, z)` there exist sequences `a_n → -∞`, `b_n → +∞` along which
`g(x[j ↦ b_n], z) p(x[j ↦ b_n] | z) - g(x[j ↦ a_n], z) p(x[j ↦ a_n] | z) → 0`, then
`E_P[∇_j g(X, Z) + ρ_{P, j}(X, Z) g(X, Z)] = 0`. -/
theorem integral_coordDeriv_add_condScore_mul_eq_zero {ι 𝒵 : Type*} [Fintype ι]
    [MeasurableSpace 𝒵] {P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} {P_Z : Measure 𝒵}
    [SFinite P_Z] {p g : EuclideanSpace ℝ ι → 𝒵 → ℝ} (j : ι)
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hg_aem : AEMeasurable (Function.uncurry g) (volume.prod P_Z))
    (hXZ : P.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hp_cond : ∀ᵐ z ∂P_Z,
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p x z)
    (hg_diff : ∀ᵐ z ∂P_Z,
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ g (coordUpdate x j t) z))
    (hint : Integrable (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      coordDeriv j (fun u ↦ g u ω.2.2) ω.2.1 + condScore p ω.2.1 ω.2.2 j * g ω.2.1 ω.2.2) P)
    (hbound : ∀ᵐ xz : EuclideanSpace ℝ ι × 𝒵 ∂(volume.prod P_Z),
      ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
        Tendsto (fun n ↦
          g (coordUpdate xz.1 j (b n)) xz.2 * p (coordUpdate xz.1 j (b n)) xz.2 -
          g (coordUpdate xz.1 j (a n)) xz.2 * p (coordUpdate xz.1 j (a n)) xz.2) atTop (𝓝 0)) :
    ∫ ω : ℝ × EuclideanSpace ℝ ι × 𝒵,
      (coordDeriv j (fun u ↦ g u ω.2.2) ω.2.1 +
        condScore p ω.2.1 ω.2.2 j * g ω.2.1 ω.2.2) ∂P = 0 := by
  classical
  set φ : EuclideanSpace ℝ ι × 𝒵 → ℝ := fun xz ↦
    coordDeriv j (fun u ↦ g u xz.2) xz.1 + condScore p xz.1 xz.2 j * g xz.1 xz.2
  have hdp := aemeasurable_uncurry_coordDeriv j hp_aem (hp_cond.mono fun _ h ↦ h.1)
  have hdg := aemeasurable_uncurry_coordDeriv j hg_aem hg_diff
  have hφ_aem : AEMeasurable φ (volume.prod P_Z) := by
    have hp' : AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ p xz.1 xz.2) (volume.prod P_Z) :=
      hp_aem
    have heq : ((fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
        coordDeriv j (fun u ↦ p u xz.2) xz.1) / fun xz ↦ p xz.1 xz.2) =
        fun xz ↦ condScore p xz.1 xz.2 j :=
      funext fun xz ↦ by simp [condScore_apply]
    have hscore : AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ condScore p xz.1 xz.2 j)
        (volume.prod P_Z) := heq ▸ hdp.div hp'
    exact hdg.add (hscore.mul hg_aem)
  have hp_nn : ∀ᵐ xz ∂(volume.prod P_Z), 0 ≤ p xz.1 xz.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hp_cond).mono fun xz hxz ↦ (hxz.2 xz.1).le
  obtain ⟨hint_prod, heq_int⟩ :=
    integrable_and_integral_withDensity_snd hp_aem hp_nn hXZ hφ_aem hint
  have he_mp := measurePreserving_coordProdSplitEquiv P_Z j
  let p' : ℝ → (EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵) → ℝ :=
    fun t yz ↦ p ((coordSplitEquiv j).symm (t, yz.1)) yz.2
  let g' : ℝ → (EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵) → ℝ :=
    fun t yz ↦ g ((coordSplitEquiv j).symm (t, yz.1)) yz.2
  have hslice_eq : ∀ t yz,
      φ ((coordProdSplitEquiv j).symm (t, yz)) *
          p ((coordProdSplitEquiv j).symm (t, yz)).1 ((coordProdSplitEquiv j).symm (t, yz)).2 =
        (deriv (fun s ↦ g' s yz) t + condScore1D p' t yz * g' t yz) * p' t yz := by
    intro t yz
    have hdg_s : coordDeriv j (fun u ↦ g u yz.2) ((coordSplitEquiv j).symm (t, yz.1)) =
        deriv (fun s ↦ g' s yz) t := by
      rw [← coordUpdate_coordSplitEquiv_symm j t t yz.1, coordDeriv_coordUpdate]
      exact congrArg (fun fn ↦ deriv fn t)
        (funext fun s ↦ by simp [g', coordUpdate_coordSplitEquiv_symm])
    have hdp_s : coordDeriv j (fun u ↦ p u yz.2) ((coordSplitEquiv j).symm (t, yz.1)) =
        deriv (fun s ↦ p' s yz) t := by
      rw [← coordUpdate_coordSplitEquiv_symm j t t yz.1, coordDeriv_coordUpdate]
      exact congrArg (fun fn ↦ deriv fn t)
        (funext fun s ↦ by simp [p', coordUpdate_coordSplitEquiv_symm])
    rw [coordProdSplitEquiv_symm_fst]
    change (coordDeriv j (fun u ↦ g u yz.2) ((coordSplitEquiv j).symm (t, yz.1)) +
        condScore p ((coordSplitEquiv j).symm (t, yz.1)) yz.2 j * g' t yz) * p' t yz = _
    rw [hdg_s, condScore_apply, hdp_s, condScore1D_apply, univariateScore_apply]
  have hint' : Integrable (fun tyz : ℝ × (EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵) ↦
      (deriv (fun s ↦ g' s tyz.2) tyz.1 + condScore1D p' tyz.1 tyz.2 * g' tyz.1 tyz.2) *
        p' tyz.1 tyz.2) (volume.prod (volume.prod P_Z)) :=
    ((he_mp.symm.integrable_comp_emb (coordProdSplitEquiv j).symm.measurableEmbedding).mpr
      hint_prod).congr (.of_forall fun tyz ↦ hslice_eq tyz.1 tyz.2)
  have hp_cond' : ∀ᵐ yz : EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵 ∂(volume.prod P_Z),
      Differentiable ℝ (fun t : ℝ ↦ p' t yz) ∧ ∀ t : ℝ, 0 < p' t yz := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp_cond] with yz ⟨hpd, hppos⟩
    refine ⟨?_, fun t ↦ hppos _⟩
    have heq : (fun t : ℝ ↦ p' t yz) =
        fun t ↦ p (coordUpdate ((coordSplitEquiv j).symm (0, yz.1)) j t) yz.2 := by
      ext t; simp [p', coordUpdate_coordSplitEquiv_symm]
    rw [heq]; exact hpd _
  have hg_diff' : ∀ᵐ yz : EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵 ∂(volume.prod P_Z),
      Differentiable ℝ (fun t : ℝ ↦ g' t yz) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hg_diff] with yz hgd
    have heq : (fun t : ℝ ↦ g' t yz) =
        fun t ↦ g (coordUpdate ((coordSplitEquiv j).symm (0, yz.1)) j t) yz.2 := by
      ext t; simp [g', coordUpdate_coordSplitEquiv_symm]
    rw [heq]; exact hgd _
  have hbound' : ∀ᵐ yz : EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵 ∂(volume.prod P_Z),
      ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
        Tendsto (fun n ↦ g' (b n) yz * p' (b n) yz - g' (a n) yz * p' (a n) yz) atTop (𝓝 0) := by
    have hpull := Measure.ae_ae_of_ae_prod (he_mp.symm.quasiMeasurePreserving.ae hbound)
    obtain ⟨t₀, ht₀⟩ := hpull.exists
    refine ht₀.mono fun yz hyz ↦ ?_
    simpa only [p', g', coordProdSplitEquiv_symm_fst, coordUpdate_coordSplitEquiv_symm] using hyz
  have heq_trans : ∫ xz : EuclideanSpace ℝ ι × 𝒵, φ xz * p xz.1 xz.2 ∂(volume.prod P_Z) =
      ∫ tyz : ℝ × (EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵),
        (deriv (fun s ↦ g' s tyz.2) tyz.1 + condScore1D p' tyz.1 tyz.2 * g' tyz.1 tyz.2) *
          p' tyz.1 tyz.2 ∂(volume.prod (volume.prod P_Z)) := by
    rw [← he_mp.symm.integral_comp' (fun xz ↦ φ xz * p xz.1 xz.2)]
    exact integral_congr_ae (.of_forall fun tyz ↦ hslice_eq tyz.1 tyz.2)
  rw [heq_int, heq_trans]
  exact integral_deriv_add_condScore1D_mul_eq_zero hp_cond' hg_diff' hint' hbound'

/-- Automatic boundary-condition corollary of `integral_coordDeriv_add_condScore_mul_eq_zero`:
when `g(X, Z)` is `P`-integrable, continuity along coordinate `j` produces vanishing tail
sequences `a_n → -∞`, `b_n → +∞` automatically. -/
theorem integral_coordDeriv_add_condScore_mul_eq_zero_of_integrable {ι 𝒵 : Type*} [Fintype ι]
    [MeasurableSpace 𝒵] {P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} {P_Z : Measure 𝒵}
    [SFinite P_Z] {p g : EuclideanSpace ℝ ι → 𝒵 → ℝ} (j : ι)
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hg_aem : AEMeasurable (Function.uncurry g) (volume.prod P_Z))
    (hXZ : P.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hp_cond : ∀ᵐ z ∂P_Z,
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p x z)
    (hg_diff : ∀ᵐ z ∂P_Z,
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ g (coordUpdate x j t) z))
    (hg_int : Integrable (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ g ω.2.1 ω.2.2) P)
    (hint : Integrable (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      coordDeriv j (fun u ↦ g u ω.2.2) ω.2.1 + condScore p ω.2.1 ω.2.2 j * g ω.2.1 ω.2.2) P) :
    ∫ ω : ℝ × EuclideanSpace ℝ ι × 𝒵,
      (coordDeriv j (fun u ↦ g u ω.2.2) ω.2.1 +
        condScore p ω.2.1 ω.2.2 j * g ω.2.1 ω.2.2) ∂P = 0 := by
  classical
  have hp_nn : ∀ᵐ xz ∂(volume.prod P_Z), 0 ≤ p xz.1 xz.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hp_cond).mono fun xz hxz ↦ (hxz.2 xz.1).le
  obtain ⟨hgp_int, -⟩ :=
    integrable_and_integral_withDensity_snd hp_aem hp_nn hXZ hg_aem hg_int
  have he_mp := measurePreserving_coordProdSplitEquiv P_Z j
  have hgp_slice : Integrable (fun tyz : ℝ × (EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵) ↦
      g ((coordSplitEquiv j).symm (tyz.1, tyz.2.1)) tyz.2.2 *
        p ((coordSplitEquiv j).symm (tyz.1, tyz.2.1)) tyz.2.2) (volume.prod (volume.prod P_Z)) :=
    (he_mp.symm.integrable_comp_emb (coordProdSplitEquiv j).symm.measurableEmbedding).mpr hgp_int
  have hbound_y : ∀ᵐ yz : EuclideanSpace ℝ {i : ι // i ≠ j} × 𝒵 ∂(volume.prod P_Z),
      ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
        Tendsto (fun n ↦
          g ((coordSplitEquiv j).symm (b n, yz.1)) yz.2 *
            p ((coordSplitEquiv j).symm (b n, yz.1)) yz.2 -
          g ((coordSplitEquiv j).symm (a n, yz.1)) yz.2 *
            p ((coordSplitEquiv j).symm (a n, yz.1)) yz.2) atTop (𝓝 0) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp_cond,
      Measure.quasiMeasurePreserving_snd.ae hg_diff, hgp_slice.prod_left_ae]
      with yz ⟨hpd, _⟩ hgd hiz
    have hp_slice : Differentiable ℝ (fun t : ℝ ↦ p ((coordSplitEquiv j).symm (t, yz.1)) yz.2) := by
      have heq : (fun t : ℝ ↦ p ((coordSplitEquiv j).symm (t, yz.1)) yz.2) =
          fun t ↦ p (coordUpdate ((coordSplitEquiv j).symm (0, yz.1)) j t) yz.2 := by
        ext t; simp [coordUpdate_coordSplitEquiv_symm]
      rw [heq]; exact hpd _
    have hg_slice : Differentiable ℝ (fun t : ℝ ↦ g ((coordSplitEquiv j).symm (t, yz.1)) yz.2) := by
      have heq : (fun t : ℝ ↦ g ((coordSplitEquiv j).symm (t, yz.1)) yz.2) =
          fun t ↦ g (coordUpdate ((coordSplitEquiv j).symm (0, yz.1)) j t) yz.2 := by
        ext t; simp [coordUpdate_coordSplitEquiv_symm]
      rw [heq]; exact hgd _
    obtain ⟨a, b, ha, hb, hfa, hfb⟩ :=
      exists_tendsto_atBot_atTop_nhds_zero_of_continuous_of_integrable
        (hg_slice.continuous.mul hp_slice.continuous) hiz
    exact ⟨a, b, ha, hb, by
      simpa only [Function.comp_def, Pi.mul_apply, sub_zero] using hfb.sub hfa⟩
  have hbound : ∀ᵐ xz : EuclideanSpace ℝ ι × 𝒵 ∂(volume.prod P_Z),
      ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
        Tendsto (fun n ↦
          g (coordUpdate xz.1 j (b n)) xz.2 * p (coordUpdate xz.1 j (b n)) xz.2 -
          g (coordUpdate xz.1 j (a n)) xz.2 * p (coordUpdate xz.1 j (a n)) xz.2)
          atTop (𝓝 0) := by
    have hprod := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (EuclideanSpace ℝ {i : ι // i ≠ j})).prod P_Z)).ae hbound_y
    filter_upwards [he_mp.quasiMeasurePreserving.ae hprod] with xz hxz
    rcases hxz with ⟨a, b, ha, hb, hlim⟩
    refine ⟨a, b, ha, hb, ?_⟩
    have hpt : ∀ n,
        g ((coordSplitEquiv j).symm (b n, (coordSplitEquiv j xz.1).2)) xz.2 *
            p ((coordSplitEquiv j).symm (b n, (coordSplitEquiv j xz.1).2)) xz.2 -
          g ((coordSplitEquiv j).symm (a n, (coordSplitEquiv j xz.1).2)) xz.2 *
            p ((coordSplitEquiv j).symm (a n, (coordSplitEquiv j xz.1).2)) xz.2 =
        g (coordUpdate xz.1 j (b n)) xz.2 * p (coordUpdate xz.1 j (b n)) xz.2 -
          g (coordUpdate xz.1 j (a n)) xz.2 * p (coordUpdate xz.1 j (a n)) xz.2 := fun n ↦ by
      have heq : ∀ t, (coordSplitEquiv j).symm (t, (coordSplitEquiv j xz.1).2) =
          coordUpdate xz.1 j t := fun t ↦ by
        ext k; by_cases hk : k = j <;> simp [hk]
      simp_rw [heq]
    exact hlim.congr hpt
  exact integral_coordDeriv_add_condScore_mul_eq_zero j hp_aem hg_aem hXZ hp_cond hg_diff
    hint hbound

end IntegrationByParts

/-! ### 3. Doubly-Robust Product Bias Identity and Cauchy–Schwarz Bound -/

section DoublyRobustBias

private lemma aestronglyMeasurable_comap_snd {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure (ℝ × α × β)} {h : α × β → ℝ}
    (hh : AEMeasurable h (P.map Prod.snd)) :
    AEStronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
      (fun ω : ℝ × α × β ↦ h ω.2) P := by
  let mXZ : MeasurableSpace (ℝ × α × β) := MeasurableSpace.comap Prod.snd inferInstance
  have hmeas_snd : Measurable[mXZ] (Prod.snd : ℝ × α × β → α × β) := fun _ hs ↦ ⟨_, hs, rfl⟩
  refine (hh.measurable_mk.comp hmeas_snd).stronglyMeasurable.aestronglyMeasurable.congr ?_
  exact (ae_of_ae_map measurable_snd.aemeasurable hh.ae_eq_mk).mono fun _ hω ↦ hω.symm

private lemma condExp_sub_eq_zero_of_condExp_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure (ℝ × α × β)} [IsFiniteMeasure P] {f : α → β → ℝ}
    (hY_int : Integrable (fun ω : ℝ × α × β ↦ ω.1) P)
    (hf_aem : AEMeasurable (Function.uncurry f) (P.map Prod.snd))
    (hf_ce : P[fun ω : ℝ × α × β ↦ ω.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
      fun ω ↦ f ω.2.1 ω.2.2) :
    P[fun ω : ℝ × α × β ↦ ω.1 - f ω.2.1 ω.2.2 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] 0 := by
  let mXZ : MeasurableSpace (ℝ × α × β) := MeasurableSpace.comap Prod.snd inferInstance
  have hf_int : Integrable (fun ω : ℝ × α × β ↦ f ω.2.1 ω.2.2) P :=
    integrable_condExp.congr hf_ce
  have hsub := condExp_sub (m := mXZ) hY_int hf_int
  have hf_eq : (fun ω : ℝ × α × β ↦ Function.uncurry f ω.2) = fun ω ↦ f ω.2.1 ω.2.2 := rfl
  have hself := condExp_of_aestronglyMeasurable' measurable_snd.comap_le
    (hf_eq ▸ aestronglyMeasurable_comap_snd hf_aem) hf_int
  have hfn : (fun ω : ℝ × α × β ↦ ω.1 - f ω.2.1 ω.2.2) =
      (fun ω ↦ ω.1) - fun ω ↦ f ω.2.1 ω.2.2 := rfl
  filter_upwards [hsub, hf_ce, hself] with ω h1 h2 h3
  change (P[fun ω' ↦ ω'.1 - f ω'.2.1 ω'.2.2 | mXZ]) ω = 0
  rw [hfn, h1, Pi.sub_apply, h2, h3, sub_self]

private lemma integral_sub_mul_eq_zero_of_condExp_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure (ℝ × α × β)} [IsFiniteMeasure P] {f : α → β → ℝ}
    {h : α × β → ℝ}
    (hY_int : Integrable (fun ω : ℝ × α × β ↦ ω.1) P)
    (hf_aem : AEMeasurable (Function.uncurry f) (P.map Prod.snd))
    (hf_ce : P[fun ω : ℝ × α × β ↦ ω.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
      fun ω ↦ f ω.2.1 ω.2.2)
    (hh_aem : AEMeasurable h (P.map Prod.snd))
    (hint : Integrable (fun ω : ℝ × α × β ↦ (ω.1 - f ω.2.1 ω.2.2) * h ω.2) P) :
    ∫ ω : ℝ × α × β, (ω.1 - f ω.2.1 ω.2.2) * h ω.2 ∂P = 0 := by
  let mXZ : MeasurableSpace (ℝ × α × β) := MeasurableSpace.comap Prod.snd inferInstance
  have hξ_int : Integrable (fun ω : ℝ × α × β ↦ ω.1 - f ω.2.1 ω.2.2) P :=
    hY_int.sub (integrable_condExp.congr hf_ce)
  have hfn : (fun ω : ℝ × α × β ↦ (ω.1 - f ω.2.1 ω.2.2) * h ω.2) =
      (fun ω ↦ ω.1 - f ω.2.1 ω.2.2) * fun ω ↦ h ω.2 := rfl
  have hpull := condExp_mul_of_aestronglyMeasurable_right
    (aestronglyMeasurable_comap_snd hh_aem) (hfn ▸ hint) hξ_int
  rw [← integral_condExp measurable_snd.comap_le]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hpull, condExp_sub_eq_zero_of_condExp_eq hY_int hf_aem hf_ce] with ω h1 h2
  change (P[fun ω' ↦ (ω'.1 - f ω'.2.1 ω'.2.2) * h ω'.2 | mXZ]) ω = 0
  rw [hfn, h1, Pi.mul_apply, h2, Pi.zero_apply, zero_mul]

/-- **Doubly-Robust Product Bias Identity (General IBP Form)**:
given `E_P[Y | X, Z] = f_P(X, Z)` and the integration-by-parts identity connecting
`∇ f_P - ∇ f_hat` to `(f_P - f_hat) • ρ_P`, the bias of the plug-in doubly-robust functional
equals `E_P[(f_P(X, Z) - f_hat(X, Z)) • (ρ_P(X, Z) - ρ_hat(X, Z))]`. -/
theorem avgPartialEffect_plugin_sub_eq_of_ibp {ι 𝒵 : Type*} [Fintype ι] [MeasurableSpace 𝒵]
    {P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} [IsFiniteMeasure P]
    {f_P f_hat : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {ρ_P ρ_hat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hY_int : Integrable (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ω.1) P)
    (hfP_aem : AEMeasurable (Function.uncurry f_P) (P.map Prod.snd))
    (hfP_ce : P[fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ω.1 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] fun ω ↦ f_P ω.2.1 ω.2.2)
    (hρ_hat_aem : ∀ j, AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ ρ_hat xz.1 xz.2 j)
      (P.map Prod.snd))
    (hgrad_P : ∀ j, Integrable (fun ω ↦ condGrad f_P ω.2.1 ω.2.2 j) P)
    (hgrad_hat : ∀ j, Integrable (fun ω ↦ condGrad f_hat ω.2.1 ω.2.2 j) P)
    (hres_P : ∀ j, Integrable (fun ω ↦ (ω.1 - f_P ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j) P)
    (hdiff_hat : ∀ j, Integrable
      (fun ω ↦ (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j) P)
    (hdiff_P : ∀ j, Integrable
      (fun ω ↦ (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_P ω.2.1 ω.2.2 j) P)
    (h_ibp : ∀ j, ∫ ω, (condGrad f_P ω.2.1 ω.2.2 j - condGrad f_hat ω.2.1 ω.2.2 j +
      ρ_P ω.2.1 ω.2.2 j * (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2)) ∂P = 0) :
    ∫ ω, (condGrad f_hat ω.2.1 ω.2.2 - (ω.1 - f_hat ω.2.1 ω.2.2) • ρ_hat ω.2.1 ω.2.2) ∂P -
        avgPartialEffect P f_P =
      ∫ ω, (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) • (ρ_P ω.2.1 ω.2.2 - ρ_hat ω.2.1 ω.2.2) ∂P := by
  have hsplit_l : ∀ j (ω : ℝ × EuclideanSpace ℝ ι × 𝒵),
      (condGrad f_hat ω.2.1 ω.2.2 - (ω.1 - f_hat ω.2.1 ω.2.2) • ρ_hat ω.2.1 ω.2.2) j =
        condGrad f_hat ω.2.1 ω.2.2 j -
          ((ω.1 - f_P ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j +
            (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j) := fun j ω ↦ by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsplit_r : ∀ j (ω : ℝ × EuclideanSpace ℝ ι × 𝒵),
      ((f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) • (ρ_P ω.2.1 ω.2.2 - ρ_hat ω.2.1 ω.2.2)) j =
        (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_P ω.2.1 ω.2.2 j -
          (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j := fun j ω ↦ by
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hint_lhs : ∀ j, Integrable (fun ω ↦
      (condGrad f_hat ω.2.1 ω.2.2 - (ω.1 - f_hat ω.2.1 ω.2.2) • ρ_hat ω.2.1 ω.2.2) j) P :=
    fun j ↦ ((hgrad_hat j).sub ((hres_P j).add (hdiff_hat j))).congr
      (.of_forall fun ω ↦ (hsplit_l j ω).symm)
  have hint_rhs : ∀ j, Integrable (fun ω ↦
      ((f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) • (ρ_P ω.2.1 ω.2.2 - ρ_hat ω.2.1 ω.2.2)) j) P :=
    fun j ↦ ((hdiff_P j).sub (hdiff_hat j)).congr (.of_forall fun ω ↦ (hsplit_r j ω).symm)
  ext j
  rw [PiLp.sub_apply, eval_integral_piLp hint_lhs j, avgPartialEffect_apply hgrad_P j,
    eval_integral_piLp hint_rhs j]
  have hzero_res := integral_sub_mul_eq_zero_of_condExp_eq hY_int hfP_aem hfP_ce
    (hρ_hat_aem j) (hres_P j)
  have heq_l : ∫ ω, (condGrad f_hat ω.2.1 ω.2.2 -
        (ω.1 - f_hat ω.2.1 ω.2.2) • ρ_hat ω.2.1 ω.2.2) j ∂P =
      ∫ ω, condGrad f_hat ω.2.1 ω.2.2 j ∂P -
        ∫ ω, (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j ∂P := by
    have hs1 := integral_sub (hgrad_hat j) ((hres_P j).add (hdiff_hat j))
    have hs2 := integral_add (hres_P j) (hdiff_hat j)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hs1 hs2
    rw [integral_congr_ae (.of_forall (hsplit_l j)), hs1, hs2, hzero_res, zero_add]
  have heq_ibp : ∫ ω, condGrad f_hat ω.2.1 ω.2.2 j ∂P - ∫ ω, condGrad f_P ω.2.1 ω.2.2 j ∂P =
      ∫ ω, (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_P ω.2.1 ω.2.2 j ∂P := by
    have hibp := h_ibp j
    have h1 := integral_add ((hgrad_P j).sub (hgrad_hat j))
      ((hdiff_P j).congr (.of_forall fun ω ↦ mul_comm _ _))
    have h2 := integral_sub (hgrad_P j) (hgrad_hat j)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)] at hibp
    linarith
  have heq_r : ∫ ω, ((f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) •
        (ρ_P ω.2.1 ω.2.2 - ρ_hat ω.2.1 ω.2.2)) j ∂P =
      ∫ ω, (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_P ω.2.1 ω.2.2 j ∂P -
        ∫ ω, (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j ∂P := by
    rw [integral_congr_ae (.of_forall (hsplit_r j)), integral_sub (hdiff_P j) (hdiff_hat j)]
  linarith

/-- **Doubly-Robust Product Bias Identity (Full IBP Version)**:
combines `integral_coordDeriv_add_condScore_mul_eq_zero` applied to `g = f_P - f_hat` with
`avgPartialEffect_plugin_sub_eq_of_ibp`, showing that for `ρ_P = condScore p`,
`E_P[∇ f_hat - (Y - f_hat) ρ_hat] - θ_P = E_P[(f_P - f_hat) • (ρ_P - ρ_hat)]`. -/
theorem avgPartialEffect_plugin_sub_eq {ι 𝒵 : Type*} [Fintype ι] [MeasurableSpace 𝒵]
    {P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} [IsFiniteMeasure P]
    {P_Z : Measure 𝒵} [SFinite P_Z]
    {p f_P f_hat : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {ρ_hat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hY_int : Integrable (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ω.1) P)
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hfP_aem : AEMeasurable (Function.uncurry f_P) (volume.prod P_Z))
    (hf_hat_aem : AEMeasurable (Function.uncurry f_hat) (volume.prod P_Z))
    (hXZ : P.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hfP_ce : P[fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ω.1 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] fun ω ↦ f_P ω.2.1 ω.2.2)
    (hp_cond : ∀ j : ι, ∀ᵐ z ∂P_Z,
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p x z)
    (hfP_diff : ∀ j : ι, ∀ᵐ z ∂P_Z,
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ f_P (coordUpdate x j t) z))
    (hf_hat_diff : ∀ j : ι, ∀ᵐ z ∂P_Z,
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ f_hat (coordUpdate x j t) z))
    (hρ_hat_aem : ∀ j, AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ ρ_hat xz.1 xz.2 j)
      (P.map Prod.snd))
    (hgrad_P : ∀ j, Integrable (fun ω ↦ condGrad f_P ω.2.1 ω.2.2 j) P)
    (hgrad_hat : ∀ j, Integrable (fun ω ↦ condGrad f_hat ω.2.1 ω.2.2 j) P)
    (hres_P : ∀ j, Integrable (fun ω ↦ (ω.1 - f_P ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j) P)
    (hdiff_hat : ∀ j, Integrable
      (fun ω ↦ (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j) P)
    (hdiff_P : ∀ j, Integrable
      (fun ω ↦ (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * condScore p ω.2.1 ω.2.2 j) P)
    (hbound : ∀ j : ι, ∀ᵐ xz : EuclideanSpace ℝ ι × 𝒵 ∂(volume.prod P_Z),
      ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
        Tendsto (fun n ↦
          (f_P (coordUpdate xz.1 j (b n)) xz.2 - f_hat (coordUpdate xz.1 j (b n)) xz.2) *
            p (coordUpdate xz.1 j (b n)) xz.2 -
          (f_P (coordUpdate xz.1 j (a n)) xz.2 - f_hat (coordUpdate xz.1 j (a n)) xz.2) *
            p (coordUpdate xz.1 j (a n)) xz.2) atTop (𝓝 0)) :
    ∫ ω, (condGrad f_hat ω.2.1 ω.2.2 - (ω.1 - f_hat ω.2.1 ω.2.2) • ρ_hat ω.2.1 ω.2.2) ∂P -
        avgPartialEffect P f_P =
      ∫ ω, (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) •
        (condScore p ω.2.1 ω.2.2 - ρ_hat ω.2.1 ω.2.2) ∂P := by
  have hfP_map : AEMeasurable (Function.uncurry f_P) (P.map Prod.snd) := by
    rw [hXZ]; exact hfP_aem.mono_ac (withDensity_absolutelyContinuous _ _)
  let g : EuclideanSpace ℝ ι → 𝒵 → ℝ := fun x z ↦ f_P x z - f_hat x z
  have hg_aem : AEMeasurable (Function.uncurry g) (volume.prod P_Z) := hfP_aem.sub hf_hat_aem
  have h_ibp : ∀ j : ι, ∫ ω, (condGrad f_P ω.2.1 ω.2.2 j - condGrad f_hat ω.2.1 ω.2.2 j +
      condScore p ω.2.1 ω.2.2 j * (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2)) ∂P = 0 := fun j ↦ by
    have hg_diff_j : ∀ᵐ z ∂P_Z,
        ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ g (coordUpdate x j t) z) := by
      filter_upwards [hfP_diff j, hf_hat_diff j] with z h1 h2 x
      exact (h1 x).sub (h2 x)
    have hgrad_ae : (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
        coordDeriv j (fun u ↦ g u ω.2.2) ω.2.1 +
          condScore p ω.2.1 ω.2.2 j * g ω.2.1 ω.2.2) =ᵐ[P]
        fun ω ↦ condGrad f_P ω.2.1 ω.2.2 j - condGrad f_hat ω.2.1 ω.2.2 j +
          condScore p ω.2.1 ω.2.2 j * (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) := by
      have hae_z : ∀ᵐ xz : EuclideanSpace ℝ ι × 𝒵 ∂(volume.prod P_Z),
          (∀ x, Differentiable ℝ (fun t : ℝ ↦ f_P (coordUpdate x j t) xz.2)) ∧
            ∀ x, Differentiable ℝ (fun t : ℝ ↦ f_hat (coordUpdate x j t) xz.2) := by
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hfP_diff j),
          Measure.quasiMeasurePreserving_snd.ae (hf_hat_diff j)] with xz h1 h2
        exact ⟨h1, h2⟩
      have hae_ν : ∀ᵐ xz : EuclideanSpace ℝ ι × 𝒵 ∂(P.map Prod.snd),
          (∀ x, Differentiable ℝ (fun t : ℝ ↦ f_P (coordUpdate x j t) xz.2)) ∧
            ∀ x, Differentiable ℝ (fun t : ℝ ↦ f_hat (coordUpdate x j t) xz.2) := by
        rw [hXZ]; exact (withDensity_absolutelyContinuous _ _) hae_z
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hae_ν] with ω ⟨h1, h2⟩
      simp only [condGrad_apply, g]
      rw [coordDeriv_sub (h1 ω.2.1 (ω.2.1 j)) (h2 ω.2.1 (ω.2.1 j))]
    have hint_ibp : Integrable (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
        coordDeriv j (fun u ↦ g u ω.2.2) ω.2.1 +
          condScore p ω.2.1 ω.2.2 j * g ω.2.1 ω.2.2) P :=
      (((hgrad_P j).sub (hgrad_hat j)).add
        ((hdiff_P j).congr (.of_forall fun ω ↦ mul_comm _ _))).congr hgrad_ae.symm
    have hzero := integral_coordDeriv_add_condScore_mul_eq_zero j hp_aem
      hg_aem hXZ (hp_cond j) hg_diff_j hint_ibp (hbound j)
    rwa [integral_congr_ae hgrad_ae] at hzero
  exact avgPartialEffect_plugin_sub_eq_of_ibp hY_int hfP_map hfP_ce hρ_hat_aem hgrad_P hgrad_hat
    hres_P hdiff_hat hdiff_P h_ibp

/-- **Componentwise Cauchy–Schwarz Squared-Bias Bound**:
given the product-bias representation, each component `j` of the bias squared is bounded by the
product of the conditional-mean MSE and the `j`-th score MSE. -/
theorem sq_avgPartialEffect_plugin_sub_le {ι 𝒵 : Type*} [Fintype ι] [MeasurableSpace 𝒵]
    {P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)}
    {f_P f_hat : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {ρ_P ρ_hat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hf_lp : MemLp (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) 2 P)
    {j : ι}
    (hρ_lp : MemLp (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      ρ_P ω.2.1 ω.2.2 j - ρ_hat ω.2.1 ω.2.2 j) 2 P)
    (hbias : ∫ ω, (condGrad f_hat ω.2.1 ω.2.2 -
        (ω.1 - f_hat ω.2.1 ω.2.2) • ρ_hat ω.2.1 ω.2.2) ∂P - avgPartialEffect P f_P =
      ∫ ω, (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) •
        (ρ_P ω.2.1 ω.2.2 - ρ_hat ω.2.1 ω.2.2) ∂P) :
    ((∫ ω, (condGrad f_hat ω.2.1 ω.2.2 -
        (ω.1 - f_hat ω.2.1 ω.2.2) • ρ_hat ω.2.1 ω.2.2) ∂P - avgPartialEffect P f_P) j) ^ 2 ≤
      (∫ ω, (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) ^ 2 ∂P) *
        (∫ ω, (ρ_P ω.2.1 ω.2.2 j - ρ_hat ω.2.1 ω.2.2 j) ^ 2 ∂P) := by
  rw [hbias]
  let F : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι := fun ω ↦
    (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) • (ρ_P ω.2.1 ω.2.2 - ρ_hat ω.2.1 ω.2.2)
  by_cases hInt : Integrable F P
  · have heval : (∫ ω, F ω ∂P) j = ∫ ω, F ω j ∂P :=
      eval_integral_piLp (fun k ↦ hInt.eval_piLp k) j
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa only [ENNReal.ofReal_ofNat] using hf_lp)
      (by simpa only [ENNReal.ofReal_ofNat] using hρ_lp)
    have h1 : |∫ ω, F ω j ∂P| ≤
        ∫ ω, ‖f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2‖ *
          ‖ρ_P ω.2.1 ω.2.2 j - ρ_hat ω.2.1 ω.2.2 j‖ ∂P := by
      calc |∫ ω, F ω j ∂P|
          = ‖∫ ω, F ω j ∂P‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖F ω j‖ ∂P := norm_integral_le_integral_norm _
        _ = ∫ ω, ‖f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2‖ *
              ‖ρ_P ω.2.1 ω.2.2 j - ρ_hat ω.2.1 ω.2.2 j‖ ∂P := by
            refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            simp [F, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Real.norm_eq_abs]
    have hle : |∫ ω, F ω j ∂P| ≤
        Real.sqrt (∫ ω, (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) ^ 2 ∂P) *
          Real.sqrt (∫ ω, (ρ_P ω.2.1 ω.2.2 j - ρ_hat ω.2.1 ω.2.2 j) ^ 2 ∂P) := by
      refine h1.trans (hcs.trans_eq ?_)
      have hsq1 : (∫ ω, ‖f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ ω, (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) ^ 2 ∂P) := by
        rw [Real.sqrt_eq_rpow]
        exact congrArg (· ^ (1 / (2 : ℝ)))
          (integral_congr_ae (.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))
      have hsq2 : (∫ ω, ‖ρ_P ω.2.1 ω.2.2 j - ρ_hat ω.2.1 ω.2.2 j‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ ω, (ρ_P ω.2.1 ω.2.2 j - ρ_hat ω.2.1 ω.2.2 j) ^ 2 ∂P) := by
        rw [Real.sqrt_eq_rpow]
        exact congrArg (· ^ (1 / (2 : ℝ)))
          (integral_congr_ae (.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))
      rw [hsq1, hsq2]
    rw [heval, ← sq_abs]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
    exact hsq
  · rw [integral_undef hInt]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Zero-bias corollary when the regression estimator is exact (`f_hat = f_P`). -/
theorem avgPartialEffect_plugin_sub_eq_zero_of_f_eq {ι 𝒵 : Type*} [Fintype ι]
    [MeasurableSpace 𝒵] {P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} [IsFiniteMeasure P]
    {f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {ρ_hat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hY_int : Integrable (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ω.1) P)
    (hfP_aem : AEMeasurable (Function.uncurry f_P) (P.map Prod.snd))
    (hfP_ce : P[fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ω.1 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] fun ω ↦ f_P ω.2.1 ω.2.2)
    (hρ_hat_aem : ∀ j, AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ ρ_hat xz.1 xz.2 j)
      (P.map Prod.snd))
    (hgrad_P : ∀ j, Integrable (fun ω ↦ condGrad f_P ω.2.1 ω.2.2 j) P)
    (hres_P : ∀ j, Integrable (fun ω ↦ (ω.1 - f_P ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j) P) :
    ∫ ω, (condGrad f_P ω.2.1 ω.2.2 - (ω.1 - f_P ω.2.1 ω.2.2) • ρ_hat ω.2.1 ω.2.2) ∂P -
        avgPartialEffect P f_P = 0 := by
  have hzero_int : ∀ j, Integrable (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      (f_P ω.2.1 ω.2.2 - f_P ω.2.1 ω.2.2) * ρ_hat ω.2.1 ω.2.2 j) P := fun j ↦
    (integrable_const (0 : ℝ)).congr (.of_forall fun ω ↦ by simp)
  simpa using avgPartialEffect_plugin_sub_eq_of_ibp hY_int hfP_aem hfP_ce hρ_hat_aem
    hgrad_P hgrad_P hres_P hzero_int hzero_int fun j ↦ by simp

/-- Zero-bias corollary when the score estimator is exact (`ρ_hat = ρ_P`). -/
theorem avgPartialEffect_plugin_sub_eq_zero_of_rho_eq {ι 𝒵 : Type*} [Fintype ι]
    [MeasurableSpace 𝒵] {P : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} [IsFiniteMeasure P]
    {f_P f_hat : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {ρ_P : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hY_int : Integrable (fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ω.1) P)
    (hfP_aem : AEMeasurable (Function.uncurry f_P) (P.map Prod.snd))
    (hfP_ce : P[fun ω : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ω.1 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] fun ω ↦ f_P ω.2.1 ω.2.2)
    (hρP_aem : ∀ j, AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ ρ_P xz.1 xz.2 j)
      (P.map Prod.snd))
    (hgrad_P : ∀ j, Integrable (fun ω ↦ condGrad f_P ω.2.1 ω.2.2 j) P)
    (hgrad_hat : ∀ j, Integrable (fun ω ↦ condGrad f_hat ω.2.1 ω.2.2 j) P)
    (hres_P : ∀ j, Integrable (fun ω ↦ (ω.1 - f_P ω.2.1 ω.2.2) * ρ_P ω.2.1 ω.2.2 j) P)
    (hdiff_P : ∀ j, Integrable
      (fun ω ↦ (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2) * ρ_P ω.2.1 ω.2.2 j) P)
    (h_ibp : ∀ j, ∫ ω, (condGrad f_P ω.2.1 ω.2.2 j - condGrad f_hat ω.2.1 ω.2.2 j +
      ρ_P ω.2.1 ω.2.2 j * (f_P ω.2.1 ω.2.2 - f_hat ω.2.1 ω.2.2)) ∂P = 0) :
    ∫ ω, (condGrad f_hat ω.2.1 ω.2.2 - (ω.1 - f_hat ω.2.1 ω.2.2) • ρ_P ω.2.1 ω.2.2) ∂P -
        avgPartialEffect P f_P = 0 := by
  simpa using avgPartialEffect_plugin_sub_eq_of_ibp hY_int hfP_aem hfP_ce hρP_aem
    hgrad_P hgrad_hat hres_P hdiff_P hdiff_P h_ibp

end DoublyRobustBias

/-! ### 4. Appendix E.1: Semiparametric Efficient Variance Bound -/

section VarianceBound

/-- **Univariate Semiparametric Variance Decomposition** (Appendix E.1, lines 2501–2504):
when `E_P[Y | X, Z] = f(X, Z)`, `θ = E_P[f'(X, Z)]`, `f'(X, Z) ∈ L²(P)`, and
`ρ(X, Z) (Y - f(X, Z)) ∈ L²(P)`, the second moment of `apeInfluence1D f ρ θ` decomposes as
`Var[f'(X, Z); P] + E_P[ρ(X, Z) ^ 2 * (Y - f(X, Z)) ^ 2]`. -/
theorem apeEfficiencyVar_1d_eq {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure (ℝ × ℝ × 𝒵)} [IsProbabilityMeasure P] {f ρ : ℝ → 𝒵 → ℝ} {θ : ℝ}
    (hY_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ ω.1) P)
    (hf_aem : AEMeasurable (Function.uncurry f) (P.map Prod.snd))
    (hf_ce : P[fun ω : ℝ × ℝ × 𝒵 ↦ ω.1 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] fun ω ↦ f ω.2.1 ω.2.2)
    (hD_aem : AEMeasurable (fun xz : ℝ × 𝒵 ↦ deriv (fun u ↦ f u xz.2) xz.1) (P.map Prod.snd))
    (hρ_aem : AEMeasurable (Function.uncurry ρ) (P.map Prod.snd))
    (hD_lp : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1) 2 P)
    (hRξ_lp : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ρ ω.2.1 ω.2.2 * (ω.1 - f ω.2.1 ω.2.2)) 2 P)
    (hθ : θ = avgPartialEffect1D P f) :
    ∫ ω, (apeInfluence1D f ρ θ ω) ^ 2 ∂P =
      Var[fun ω : ℝ × ℝ × 𝒵 ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1; P] +
        ∫ ω, ρ ω.2.1 ω.2.2 ^ 2 * (ω.1 - f ω.2.1 ω.2.2) ^ 2 ∂P := by
  let D : ℝ × ℝ × 𝒵 → ℝ := fun ω ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1
  let Rξ : ℝ × ℝ × 𝒵 → ℝ := fun ω ↦ ρ ω.2.1 ω.2.2 * (ω.1 - f ω.2.1 ω.2.2)
  have hDθ_lp : MemLp (fun ω ↦ D ω - θ) 2 P := hD_lp.sub (memLp_const θ)
  have hcross_int : Integrable (fun ω ↦ (D ω - θ) * Rξ ω) P := hDθ_lp.integrable_mul hRξ_lp
  have hcross_zero : ∫ ω, (D ω - θ) * Rξ ω ∂P = 0 := by
    let W : ℝ × 𝒵 → ℝ := fun xz ↦ (deriv (fun u ↦ f u xz.2) xz.1 - θ) * ρ xz.1 xz.2
    have hW_aem : AEMeasurable W (P.map Prod.snd) := (hD_aem.sub_const θ).mul hρ_aem
    have hint_W : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ (ω.1 - f ω.2.1 ω.2.2) * W ω.2) P :=
      hcross_int.congr (.of_forall fun ω ↦ by simp only [W, D, Rξ]; ring)
    have hz := integral_sub_mul_eq_zero_of_condExp_eq hY_int hf_aem hf_ce hW_aem hint_W
    rw [← hz]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp only [W, D, Rξ]; ring)
  have hexp : (fun ω ↦ (apeInfluence1D f ρ θ ω) ^ 2) =
      fun ω ↦ (D ω - θ) ^ 2 - 2 * ((D ω - θ) * Rξ ω) + ρ ω.2.1 ω.2.2 ^ 2 *
        (ω.1 - f ω.2.1 ω.2.2) ^ 2 := by
    ext ω; simp only [apeInfluence1D_apply, D, Rξ]; ring
  have hvar : ∫ ω, (D ω - θ) ^ 2 ∂P = Var[D; P] := by
    rw [variance_eq_integral hD_lp.aemeasurable, hθ, avgPartialEffect1D_def]
  have hRξ_sq : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ ρ ω.2.1 ω.2.2 ^ 2 * (ω.1 - f ω.2.1 ω.2.2) ^ 2) P :=
    hRξ_lp.integrable_sq.congr (.of_forall fun ω ↦ by simp only [mul_pow])
  have h1 := integral_add (hDθ_lp.integrable_sq.sub (hcross_int.const_mul 2)) hRξ_sq
  have h2 := integral_sub hDθ_lp.integrable_sq (hcross_int.const_mul 2)
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [hexp, h1, h2, integral_const_mul, hcross_zero, mul_zero, sub_zero, hvar]

/-- **Hölder Variance Bound with Sub-Gaussian Score** (Appendix E.1, lines 2502–2504):
if `ρ(X, Z)` has `c`-sub-Gaussian MGF under `P` and `|Y - f(X, Z)| ^ (2 + η)` is `P`-integrable
(`η > 0`), then
`E_P[ψ(Y, X, Z) ^ 2] ≤ Var[f'(X, Z); P] + K * (E_P[|Y - f(X, Z)| ^ (2 + η)]) ^ (2 / (2 + η))`
with `K = (2 * Γ((2 + η) / η + 1)) ^ (η / (2 + η)) * (2 * c)`. -/
theorem apeEfficiencyVar_1d_le_holder {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure (ℝ × ℝ × 𝒵)} [IsProbabilityMeasure P] {f ρ : ℝ → 𝒵 → ℝ} {θ η : ℝ}
    {c : ℝ≥0}
    (hY_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ ω.1) P)
    (hf_aem : AEMeasurable (Function.uncurry f) (P.map Prod.snd))
    (hf_ce : P[fun ω : ℝ × ℝ × 𝒵 ↦ ω.1 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] fun ω ↦ f ω.2.1 ω.2.2)
    (hD_aem : AEMeasurable (fun xz : ℝ × 𝒵 ↦ deriv (fun u ↦ f u xz.2) xz.1) (P.map Prod.snd))
    (hρ_aem : AEMeasurable (Function.uncurry ρ) (P.map Prod.snd))
    (hD_lp : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1) 2 P)
    (hρ_sub : HasSubgaussianMGF (fun ω : ℝ × ℝ × 𝒵 ↦ ρ ω.2.1 ω.2.2) c P)
    (hη : 0 < η)
    (hξ_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ |ω.1 - f ω.2.1 ω.2.2| ^ (2 + η)) P)
    (hθ : θ = avgPartialEffect1D P f) :
    ∫ ω, (apeInfluence1D f ρ θ ω) ^ 2 ∂P ≤
      Var[fun ω : ℝ × ℝ × 𝒵 ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1; P] +
        ((2 * Real.Gamma ((2 + η) / η + 1)) ^ (η / (2 + η)) * (2 * (c : ℝ))) *
          (∫ ω, |ω.1 - f ω.2.1 ω.2.2| ^ (2 + η) ∂P) ^ (2 / (2 + η)) := by
  let p : ℝ := (2 + η) / 2
  let q : ℝ := (2 + η) / η
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hpq : q.HolderConjugate p := ⟨by dsimp [p, q]; field_simp; ring, hq_pos, hp_pos⟩
  let R : ℝ × ℝ × 𝒵 → ℝ := fun ω ↦ ρ ω.2.1 ω.2.2
  let ξ : ℝ × ℝ × 𝒵 → ℝ := fun ω ↦ ω.1 - f ω.2.1 ω.2.2
  have hR_2q : MemLp R (ENNReal.ofReal (2 * q)) P := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    exact hρ_sub.memLp ⟨2 * q, by positivity⟩
  have hht_R : ENNReal.HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal (2 * q))
      (ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp; ring⟩
  have hR2_lp : MemLp (fun ω ↦ R ω ^ 2) (ENNReal.ofReal q) P := by
    simpa only [sq] using hR_2q.fun_mul hR_2q
  have hξ_aesm : AEStronglyMeasurable ξ P :=
    hY_int.1.sub (integrable_condExp.congr hf_ce).1
  have hξ2_lp : MemLp (fun ω ↦ ξ ω ^ 2) (ENNReal.ofReal p) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ξ ω ^ 2) P := hξ_aesm.pow 2
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top hmeas,
      ENNReal.toReal_ofReal hp_pos.le]
    have hl_eq : ∫⁻ ω, ‖ξ ω ^ 2‖ₑ ^ p ∂P = ∫⁻ ω, ‖|ξ ω| ^ (2 + η)‖ₑ ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_of_nonneg (sq_nonneg _), Real.eNorm_of_nonneg (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hp_pos.le]
      congr 1
      rw [← sq_abs (ξ ω), ← Real.rpow_natCast |ξ ω| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; dsimp [p]; ring
    rw [hl_eq]
    exact hξ_int.2
  have hht_1 : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity), hpq.inv_add_inv_eq_one,
      ENNReal.ofReal_one, inv_one]⟩
  have hprod_int : Integrable (fun ω ↦ R ω ^ 2 * ξ ω ^ 2) P :=
    memLp_one_iff_integrable.mp (hR2_lp.mul hξ2_lp)
  have hRξ_lp : MemLp (fun ω ↦ R ω * ξ ω) 2 P :=
    (memLp_two_iff_integrable_sq_norm (hρ_sub.aestronglyMeasurable.mul hξ_aesm)).mpr
      (hprod_int.congr (.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, sq_abs]; change R ω ^ 2 * ξ ω ^ 2 = (R ω * ξ ω) ^ 2; ring))
  rw [apeEfficiencyVar_1d_eq hY_int hf_aem hf_ce hD_aem hρ_aem hD_lp hRξ_lp hθ]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ ↦ sq_nonneg _) hR2_lp hξ2_lp
  have hR_bound : (∫ ω, (R ω ^ 2) ^ q ∂P) ^ (1 / q) ≤
      (2 * Real.Gamma ((2 + η) / η + 1)) ^ (η / (2 + η)) * (2 * (c : ℝ)) := by
    have hsub_rpow := hρ_sub.rpow_integral_abs_rpow_le (show 0 < 2 * q by positivity)
    have hpow2 := pow_le_pow_left₀
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hsub_rpow 2
    have hl_eq : ((∫ ω, |R ω| ^ (2 * q) ∂P) ^ (1 / (2 * q))) ^ 2 =
        (∫ ω, (R ω ^ 2) ^ q ∂P) ^ (1 / q) := by
      have hi_eq : (fun ω ↦ |R ω| ^ (2 * q)) = fun ω ↦ (R ω ^ 2) ^ q := funext fun ω ↦ by
        rw [← sq_abs (R ω), ← Real.rpow_natCast |R ω| 2, ← Real.rpow_mul (abs_nonneg _),
          Nat.cast_ofNat]
      rw [hi_eq, ← Real.rpow_natCast ((∫ ω, (R ω ^ 2) ^ q ∂P) ^ (1 / (2 * q))) 2,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _),
        Nat.cast_ofNat]
      congr 1; field_simp [hq_pos.ne']
    have hr_eq : ((2 * Real.Gamma (2 * q / 2 + 1)) ^ (1 / (2 * q)) * √(2 * (c : ℝ))) ^ 2 =
        (2 * Real.Gamma ((2 + η) / η + 1)) ^ (η / (2 + η)) * (2 * (c : ℝ)) := by
      have harg : 2 * q / 2 + 1 = (2 + η) / η + 1 := by dsimp [q]; field_simp [hη.ne']
      have hexp : 1 / (2 * q) * ((2 : ℕ) : ℝ) = η / (2 + η) := by
        dsimp [q]; field_simp [hη.ne']
      rw [mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast ((2 * Real.Gamma (2 * q / 2 + 1)) ^ (1 / (2 * q))) 2,
        ← Real.rpow_mul (by positivity), harg, hexp]
    rwa [hl_eq, hr_eq] at hpow2
  have hξ_eq : (∫ ω, (ξ ω ^ 2) ^ p ∂P) ^ (1 / p) =
      (∫ ω, |ξ ω| ^ (2 + η) ∂P) ^ (2 / (2 + η)) := by
    have hi_eq : (fun ω ↦ (ξ ω ^ 2) ^ p) = fun ω ↦ |ξ ω| ^ (2 + η) := funext fun ω ↦ by
      rw [← sq_abs (ξ ω), ← Real.rpow_natCast |ξ ω| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; dsimp [p]; ring
    have hexp : (1 : ℝ) / p = 2 / (2 + η) := by dsimp [p]; field_simp
    rw [hi_eq, hexp]
  have hle_rhs : (∫ ω, (R ω ^ 2) ^ q ∂P) ^ (1 / q) * (∫ ω, (ξ ω ^ 2) ^ p ∂P) ^ (1 / p) ≤
      ((2 * Real.Gamma ((2 + η) / η + 1)) ^ (η / (2 + η)) * (2 * (c : ℝ))) *
        (∫ ω, |ξ ω| ^ (2 + η) ∂P) ^ (2 / (2 + η)) := by
    rw [hξ_eq]
    exact mul_le_mul_of_nonneg_right hR_bound
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
  linarith [hholder.trans hle_rhs]

/-- Fixed-`P` linear-moment corollary of `apeEfficiencyVar_1d_le_holder` (Appendix E.1,
line 2503): there exists `C > 0` (depending on `P, ρ, f, η`) such that
`E_P[ψ(Y, X, Z) ^ 2] ≤ Var[f'(X, Z); P] + C * E_P[|Y - f(X, Z)| ^ (2 + η)]`. -/
theorem exists_apeEfficiencyVar_1d_le {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure (ℝ × ℝ × 𝒵)} [IsProbabilityMeasure P] {f ρ : ℝ → 𝒵 → ℝ} {θ η : ℝ}
    {c : ℝ≥0}
    (hY_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ ω.1) P)
    (hf_aem : AEMeasurable (Function.uncurry f) (P.map Prod.snd))
    (hf_ce : P[fun ω : ℝ × ℝ × 𝒵 ↦ ω.1 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] fun ω ↦ f ω.2.1 ω.2.2)
    (hD_aem : AEMeasurable (fun xz : ℝ × 𝒵 ↦ deriv (fun u ↦ f u xz.2) xz.1) (P.map Prod.snd))
    (hρ_aem : AEMeasurable (Function.uncurry ρ) (P.map Prod.snd))
    (hD_lp : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1) 2 P)
    (hρ_sub : HasSubgaussianMGF (fun ω : ℝ × ℝ × 𝒵 ↦ ρ ω.2.1 ω.2.2) c P)
    (hη : 0 < η)
    (hξ_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ |ω.1 - f ω.2.1 ω.2.2| ^ (2 + η)) P)
    (hθ : θ = avgPartialEffect1D P f) :
    ∃ C > 0, ∫ ω, (apeInfluence1D f ρ θ ω) ^ 2 ∂P ≤
      Var[fun ω : ℝ × ℝ × 𝒵 ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1; P] +
        C * ∫ ω, |ω.1 - f ω.2.1 ω.2.2| ^ (2 + η) ∂P := by
  have hbase := apeEfficiencyVar_1d_le_holder hY_int hf_aem hf_ce hD_aem hρ_aem hD_lp
    hρ_sub hη hξ_int hθ
  set K : ℝ := (2 * Real.Gamma ((2 + η) / η + 1)) ^ (η / (2 + η)) * (2 * (c : ℝ))
  set M : ℝ := ∫ ω : ℝ × ℝ × 𝒵, |ω.1 - f ω.2.1 ω.2.2| ^ (2 + η) ∂P
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · refine ⟨1, one_pos, ?_⟩
    rw [← hM0, Real.zero_rpow (by positivity), mul_zero] at hbase
    simpa [← hM0] using hbase
  · refine ⟨max 1 (K * M ^ (2 / (2 + η)) / M), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    have hK_le : K * M ^ (2 / (2 + η)) ≤ max 1 (K * M ^ (2 / (2 + η)) / M) * M := by
      calc K * M ^ (2 / (2 + η))
          = (K * M ^ (2 / (2 + η)) / M) * M := (div_mul_cancel₀ _ hM_pos.ne').symm
        _ ≤ max 1 (K * M ^ (2 / (2 + η)) / M) * M :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn
    linarith

end VarianceBound

end Papers.arxiv_2308_09207
