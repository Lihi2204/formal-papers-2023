module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, "Hanging cables and
   spider threads", arXiv:2302.09054 (v1), https://arxiv.org/abs/2302.09054v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Elastic Catenary and Discrete Spring-Mass String Model

Formalizes the discrete spring-mass derivation, continuum equilibrium differential equations,
explicit hyperbolic-quadratic parametrization, zero-compliance inelastic limit, and endpoint
boundary-value system for an elastic hanging cable or spider thread.

## Main declarations

- `Papers.arxiv_2302_09054.hookeForce` and `Papers.arxiv_2302_09054.complianceForce`: Hooke's
  law and compliance formulation for linear springs, together with `series_compliance_add`
  showing that compliances add in series.
- `Papers.arxiv_2302_09054.discrete_string_total_mass_and_compliance`: total series compliance
  $q L$ and total mass $\rho L$ of the discrete spring-mass string model.
- `Papers.arxiv_2302_09054.elasticDimensionlessParam`: dimensionless elasticity parameter
  $\gamma = q \rho L g$.
- `Papers.arxiv_2302_09054.discrete_vertical_force_balance_iff`,
  `Papers.arxiv_2302_09054.discrete_horizontal_force_balance_iff`, and
  `Papers.arxiv_2302_09054.discrete_force_balance_witness`: equivalence between discrete
  vertical/horizontal spring-mass force balance and finite-difference equilibrium equations,
  together with a non-degenerate witness inhabiting their joint hypotheses.
- `Papers.arxiv_2302_09054.elasticX` and `Papers.arxiv_2302_09054.elasticY`: explicit elastic
  catenary parametrization with respect to unstretched arc length $s$, satisfying the stretch
  ratio identity `elasticStretch_eq` and the continuum equilibrium equations
  `elastic_satisfies_hori_integrated` and `elastic_satisfies_verti_integrated`.
- `Papers.arxiv_2302_09054.tendsto_elasticX_zero_compliance` and
  `Papers.arxiv_2302_09054.tendsto_elasticY_zero_compliance`: continuous convergence of the
  elastic catenary to the inelastic arc-length catenary as $\gamma \to 0$.
- `Papers.arxiv_2302_09054.elastic_left_endpoint_iff` and
  `Papers.arxiv_2302_09054.elastic_boundary_system_iff`: exact equivalence between the four
  endpoint conditions and the coupled parameter equations for $(\lambda, s_{\min}, x_{\min},
  y_{\min})$.

## Source correspondence

- `hanging_chains.tex`, Section 4 (,
  lines 664--1000): , , ,
  , , ,
  , ,
  , , ,
  , , , ,
  , and .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09054

open Filter Topology

/-! ### Hooke's law, compliance, and springs in series -/

/-- Restoring force $F = \kappa (\ell - h)$ of a linear spring with Hooke constant $\kappa$,
resting length $h$, and extended length $\ell$. -/
@[expose] public def hookeForce (κ h ℓ : ℝ) : ℝ :=
  κ * (ℓ - h)

/-- Unfolding lemma for `hookeForce`. -/
theorem hookeForce_def (κ h ℓ : ℝ) : hookeForce κ h ℓ = κ * (ℓ - h) :=
  rfl

/-- Evaluation lemma for `hookeForce`. -/
@[simp]
theorem hookeForce_apply (κ h ℓ : ℝ) : hookeForce κ h ℓ = κ * (ℓ - h) :=
  rfl

/-- Restoring force $F = (\ell - h) / c$ of a linear spring with compliance $c = 1 / \kappa$,
resting length $h$, and extended length $\ell$. -/
@[expose] public noncomputable def complianceForce (c h ℓ : ℝ) : ℝ :=
  (ℓ - h) / c

/-- Unfolding lemma for `complianceForce`. -/
theorem complianceForce_def (c h ℓ : ℝ) : complianceForce c h ℓ = (ℓ - h) / c :=
  rfl

/-- Evaluation lemma for `complianceForce`. -/
@[simp]
theorem complianceForce_apply (c h ℓ : ℝ) : complianceForce c h ℓ = (ℓ - h) / c :=
  rfl

/-- Equivalence between Hooke's force law with constant $\kappa$ and the compliance force law
with compliance $\kappa^{-1}$. -/
theorem hookeForce_eq_complianceForce_inv (κ h ℓ : ℝ) :
    hookeForce κ h ℓ = complianceForce κ⁻¹ h ℓ := by
  simp [div_eq_mul_inv, mul_comm]

/-- Additivity of compliances for two linear springs connected in series under a common nonzero
extension $\ell \ne h$. -/
theorem series_compliance_add {c₁ c₂ c h₁ h₂ h ℓ₁ ℓ₂ ℓ : ℝ}
    (h₁_eq : (ℓ₁ - h₁) / c₁ = (ℓ - h) / c)
    (h₂_eq : (ℓ₂ - h₂) / c₂ = (ℓ - h) / c)
    (hh : h = h₁ + h₂) (hℓ : ℓ = ℓ₁ + ℓ₂)
    (hne : ℓ ≠ h) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc : c ≠ 0) :
    c = c₁ + c₂ := by
  have hext₁ : ℓ₁ - h₁ = ((ℓ - h) / c) * c₁ := (div_eq_iff hc₁).mp h₁_eq
  have hext₂ : ℓ₂ - h₂ = ((ℓ - h) / c) * c₂ := (div_eq_iff hc₂).mp h₂_eq
  have hsum : ℓ - h = ((ℓ - h) / c) * (c₁ + c₂) := by
    calc
      ℓ - h = (ℓ₁ - h₁) + (ℓ₂ - h₂) := by linarith
      _ = ((ℓ - h) / c) * c₁ + ((ℓ - h) / c) * c₂ := by rw [hext₁, hext₂]
      _ = ((ℓ - h) / c) * (c₁ + c₂) := by ring
  have hmul : c * (ℓ - h) = (c₁ + c₂) * (ℓ - h) := by
    calc
      c * (ℓ - h) = c * (((ℓ - h) / c) * (c₁ + c₂)) := by
        conv_lhs => rw [hsum]
      _ = (c₁ + c₂) * (((ℓ - h) / c) * c) := by ring
      _ = (c₁ + c₂) * (ℓ - h) := by rw [div_mul_cancel₀ _ hc]
  have hdiff : ℓ - h ≠ 0 := sub_ne_zero.mpr hne
  exact mul_right_cancel₀ hdiff hmul

/-- For a discrete string of $N + 1$ mass points connected by $N \ge 1$ identical springs of
resting length $h$ and unstretched total length $L = N h$, the total series compliance equals
$q L$ and the total mass (with half-masses $\rho h / 2$ at the two endpoints and masses $\rho h$
at the $N - 1$ interior points) equals $\rho L$. -/
theorem discrete_string_total_mass_and_compliance {N : ℕ} (hN : 1 ≤ N) {q ρ h L : ℝ}
    (hL : L = (N : ℝ) * h) :
    (∑ _i ∈ Finset.range N, (q * h)) = q * L ∧
      ρ * h / 2 + (∑ _i ∈ Finset.range (N - 1), (ρ * h)) + ρ * h / 2 = ρ * L := by
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hL]
    ring
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcast, hL]
    ring

/-- Dimensionless elasticity parameter $\gamma = q \rho L g$ measuring the product of linear
compliance density $q$ and total cable weight $\rho L g$. -/
@[expose] public def elasticDimensionlessParam (q ρ L g : ℝ) : ℝ :=
  q * ρ * L * g

/-- Unfolding lemma for `elasticDimensionlessParam`. -/
theorem elasticDimensionlessParam_def (q ρ L g : ℝ) :
    elasticDimensionlessParam q ρ L g = q * ρ * L * g :=
  rfl

/-- Evaluation lemma for `elasticDimensionlessParam`. -/
@[simp]
theorem elasticDimensionlessParam_apply (q ρ L g : ℝ) :
    elasticDimensionlessParam q ρ L g = q * ρ * L * g :=
  rfl

/-- Dividing the dimensionless elasticity parameter $\gamma = q \rho L g$ by the unstretched
length $L \ne 0$ yields $\rho q g$. -/
theorem elasticDimensionlessParam_div_length {q ρ L g : ℝ} (hL : L ≠ 0) :
    elasticDimensionlessParam q ρ L g / L = ρ * q * g := by
  simp only [elasticDimensionlessParam_apply]
  field_simp [hL]

/-! ### Discrete spring-mass string and finite-difference equilibrium -/

/-- Extended Euclidean length $\ell_i = \sqrt{(x_i - x_{i-1})^2 + (y_i - y_{i-1})^2}$ of the
$i$-th spring segment in a discrete mass-point string. -/
@[expose] public noncomputable def discreteSegmentLength (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.sqrt ((x i - x (i - 1)) ^ 2 + (y i - y (i - 1)) ^ 2)

/-- Unfolding lemma for `discreteSegmentLength`. -/
theorem discreteSegmentLength_def (x y : ℕ → ℝ) (i : ℕ) :
    discreteSegmentLength x y i = Real.sqrt ((x i - x (i - 1)) ^ 2 + (y i - y (i - 1)) ^ 2) :=
  rfl

/-- Evaluation lemma for `discreteSegmentLength`. -/
@[simp]
theorem discreteSegmentLength_apply (x y : ℕ → ℝ) (i : ℕ) :
    discreteSegmentLength x y i = Real.sqrt ((x i - x (i - 1)) ^ 2 + (y i - y (i - 1)) ^ 2) :=
  rfl

/-- Every discrete spring segment length is nonnegative. -/
theorem discreteSegmentLength_nonneg (x y : ℕ → ℝ) (i : ℕ) :
    0 ≤ discreteSegmentLength x y i :=
  Real.sqrt_nonneg _

/-- The square of the $i$-th discrete spring segment length equals
$(x_i - x_{i-1})^2 + (y_i - y_{i-1})^2$. -/
theorem discreteSegmentLength_sq (x y : ℕ → ℝ) (i : ℕ) :
    discreteSegmentLength x y i ^ 2 = (x i - x (i - 1)) ^ 2 + (y i - y (i - 1)) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Sine $\sin \alpha_i = (y_i - y_{i-1}) / \ell_i$ of the inclination angle $\alpha_i$ of the
$i$-th discrete spring segment. -/
@[expose] public noncomputable def discreteSinAngle (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  (y i - y (i - 1)) / discreteSegmentLength x y i

/-- Unfolding lemma for `discreteSinAngle`. -/
theorem discreteSinAngle_def (x y : ℕ → ℝ) (i : ℕ) :
    discreteSinAngle x y i = (y i - y (i - 1)) / discreteSegmentLength x y i :=
  rfl

/-- Evaluation lemma for `discreteSinAngle`. -/
@[simp]
theorem discreteSinAngle_apply (x y : ℕ → ℝ) (i : ℕ) :
    discreteSinAngle x y i = (y i - y (i - 1)) / discreteSegmentLength x y i :=
  rfl

/-- Cosine $\cos \alpha_i = (x_i - x_{i-1}) / \ell_i$ of the inclination angle $\alpha_i$ of
the $i$-th discrete spring segment. -/
@[expose] public noncomputable def discreteCosAngle (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  (x i - x (i - 1)) / discreteSegmentLength x y i

/-- Unfolding lemma for `discreteCosAngle`. -/
theorem discreteCosAngle_def (x y : ℕ → ℝ) (i : ℕ) :
    discreteCosAngle x y i = (x i - x (i - 1)) / discreteSegmentLength x y i :=
  rfl

/-- Evaluation lemma for `discreteCosAngle`. -/
@[simp]
theorem discreteCosAngle_apply (x y : ℕ → ℝ) (i : ℕ) :
    discreteCosAngle x y i = (x i - x (i - 1)) / discreteSegmentLength x y i :=
  rfl

/-- Pythagorean identity $\sin^2 \alpha_i + \cos^2 \alpha_i = 1$ for any nondegenerate discrete
spring segment with $\ell_i \ne 0$. -/
theorem discreteSinAngle_sq_add_discreteCosAngle_sq {x y : ℕ → ℝ} {i : ℕ}
    (hℓ : discreteSegmentLength x y i ≠ 0) :
    discreteSinAngle x y i ^ 2 + discreteCosAngle x y i ^ 2 = 1 := by
  simp only [discreteSinAngle_apply, discreteCosAngle_apply]
  rw [div_pow, div_pow, ← add_div, add_comm ((y i - y (i - 1)) ^ 2), ← discreteSegmentLength_sq]
  exact div_self (pow_ne_zero 2 hℓ)

private lemma sqrt_diff_quot_sq {dx dy h : ℝ} (hh : 0 < h) :
    Real.sqrt ((dx / h) ^ 2 + (dy / h) ^ 2) = Real.sqrt (dx ^ 2 + dy ^ 2) / h := by
  have h1 : (dx / h) ^ 2 + (dy / h) ^ 2 = (dx ^ 2 + dy ^ 2) / h ^ 2 := by ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]

/-- Equivalence between the discrete vertical force-balance equation at an interior mass point
and its finite-difference discretization form. -/
theorem discrete_vertical_force_balance_iff {x y : ℕ → ℝ} {i : ℕ} {q ρ g h : ℝ}
    (hq : 0 < q) (hh : 0 < h)
    (hℓ₁ : 0 < discreteSegmentLength x y i)
    (hℓ₂ : 0 < discreteSegmentLength x y (i + 1)) :
    -ρ * g * h -
        ((discreteSegmentLength x y i - h) / (q * h)) * discreteSinAngle x y i +
        ((discreteSegmentLength x y (i + 1) - h) / (q * h)) * discreteSinAngle x y (i + 1) = 0 ↔
      (1 / h) * (((y (i + 1) - y i) / h) *
        (1 - 1 / Real.sqrt (((x (i + 1) - x i) / h) ^ 2 + ((y (i + 1) - y i) / h) ^ 2)) -
        ((y i - y (i - 1)) / h) *
        (1 - 1 / Real.sqrt (((x i - x (i - 1)) / h) ^ 2 + ((y i - y (i - 1)) / h) ^ 2))) =
      ρ * q * g := by
  have hq_ne : q ≠ 0 := hq.ne'
  have hh_ne : h ≠ 0 := hh.ne'
  have hℓ₁_ne : discreteSegmentLength x y i ≠ 0 := hℓ₁.ne'
  have hℓ₂_ne : discreteSegmentLength x y (i + 1) ≠ 0 := hℓ₂.ne'
  have hsq₁ : Real.sqrt (((x i - x (i - 1)) / h) ^ 2 + ((y i - y (i - 1)) / h) ^ 2) =
      discreteSegmentLength x y i / h := by
    rw [sqrt_diff_quot_sq hh, discreteSegmentLength_apply]
  have hsq₂ : Real.sqrt (((x (i + 1) - x i) / h) ^ 2 + ((y (i + 1) - y i) / h) ^ 2) =
      discreteSegmentLength x y (i + 1) / h := by
    rw [sqrt_diff_quot_sq hh, discreteSegmentLength_apply]
    simp only [Nat.add_sub_cancel]
  simp only [discreteSinAngle_apply, Nat.add_sub_cancel] at hℓ₂_ne ⊢
  rw [hsq₁, hsq₂]
  constructor
  · intro hbal
    have hmul := congrArg (fun t ↦ t * (q / h)) hbal
    simp only [zero_mul] at hmul
    calc
      (1 / h) * (((y (i + 1) - y i) / h) * (1 - 1 / (discreteSegmentLength x y (i + 1) / h)) -
          ((y i - y (i - 1)) / h) * (1 - 1 / (discreteSegmentLength x y i / h)))
        = (-ρ * g * h -
            ((discreteSegmentLength x y i - h) / (q * h)) *
              ((y i - y (i - 1)) / discreteSegmentLength x y i) +
            ((discreteSegmentLength x y (i + 1) - h) / (q * h)) *
              ((y (i + 1) - y i) / discreteSegmentLength x y (i + 1))) * (q / h) +
          ρ * q * g := by
          field_simp [hq_ne, hh_ne, hℓ₁_ne, hℓ₂_ne]
          ring
      _ = 0 + ρ * q * g := by rw [hmul]
      _ = ρ * q * g := zero_add _
  · intro hfd
    have hsub : (1 / h) * (((y (i + 1) - y i) / h) *
        (1 - 1 / (discreteSegmentLength x y (i + 1) / h)) -
        ((y i - y (i - 1)) / h) * (1 - 1 / (discreteSegmentLength x y i / h))) -
        ρ * q * g = 0 := sub_eq_zero.mpr hfd
    have hmul := congrArg (fun t ↦ t * (h / q)) hsub
    simp only [zero_mul] at hmul
    calc
      -ρ * g * h -
          ((discreteSegmentLength x y i - h) / (q * h)) *
            ((y i - y (i - 1)) / discreteSegmentLength x y i) +
          ((discreteSegmentLength x y (i + 1) - h) / (q * h)) *
            ((y (i + 1) - y i) / discreteSegmentLength x y (i + 1))
        = ((1 / h) * (((y (i + 1) - y i) / h) *
              (1 - 1 / (discreteSegmentLength x y (i + 1) / h)) -
            ((y i - y (i - 1)) / h) * (1 - 1 / (discreteSegmentLength x y i / h))) -
            ρ * q * g) * (h / q) := by
          field_simp [hq_ne, hh_ne, hℓ₁_ne, hℓ₂_ne]
          ring
      _ = 0 := hmul

/-- Equivalence between the discrete horizontal force-balance equation at an interior mass point
and its finite-difference discretization form. -/
theorem discrete_horizontal_force_balance_iff {x y : ℕ → ℝ} {i : ℕ} {q h : ℝ}
    (hq : 0 < q) (hh : 0 < h)
    (hℓ₁ : 0 < discreteSegmentLength x y i)
    (hℓ₂ : 0 < discreteSegmentLength x y (i + 1)) :
    -((discreteSegmentLength x y i - h) / (q * h)) * discreteCosAngle x y i +
        ((discreteSegmentLength x y (i + 1) - h) / (q * h)) * discreteCosAngle x y (i + 1) = 0 ↔
      (1 / h) * (((x (i + 1) - x i) / h) *
        (1 - 1 / Real.sqrt (((x (i + 1) - x i) / h) ^ 2 + ((y (i + 1) - y i) / h) ^ 2)) -
        ((x i - x (i - 1)) / h) *
        (1 - 1 / Real.sqrt (((x i - x (i - 1)) / h) ^ 2 + ((y i - y (i - 1)) / h) ^ 2))) = 0 := by
  have hq_ne : q ≠ 0 := hq.ne'
  have hh_ne : h ≠ 0 := hh.ne'
  have hℓ₁_ne : discreteSegmentLength x y i ≠ 0 := hℓ₁.ne'
  have hℓ₂_ne : discreteSegmentLength x y (i + 1) ≠ 0 := hℓ₂.ne'
  have hsq₁ : Real.sqrt (((x i - x (i - 1)) / h) ^ 2 + ((y i - y (i - 1)) / h) ^ 2) =
      discreteSegmentLength x y i / h := by
    rw [sqrt_diff_quot_sq hh, discreteSegmentLength_apply]
  have hsq₂ : Real.sqrt (((x (i + 1) - x i) / h) ^ 2 + ((y (i + 1) - y i) / h) ^ 2) =
      discreteSegmentLength x y (i + 1) / h := by
    rw [sqrt_diff_quot_sq hh, discreteSegmentLength_apply]
    simp only [Nat.add_sub_cancel]
  simp only [discreteCosAngle_apply, Nat.add_sub_cancel] at hℓ₂_ne ⊢
  rw [hsq₁, hsq₂]
  constructor
  · intro hbal
    have hmul := congrArg (fun t ↦ t * (q / h)) hbal
    simp only [zero_mul] at hmul
    calc
      (1 / h) * (((x (i + 1) - x i) / h) * (1 - 1 / (discreteSegmentLength x y (i + 1) / h)) -
          ((x i - x (i - 1)) / h) * (1 - 1 / (discreteSegmentLength x y i / h)))
        = (-((discreteSegmentLength x y i - h) / (q * h)) *
              ((x i - x (i - 1)) / discreteSegmentLength x y i) +
            ((discreteSegmentLength x y (i + 1) - h) / (q * h)) *
              ((x (i + 1) - x i) / discreteSegmentLength x y (i + 1))) * (q / h) := by
          field_simp [hq_ne, hh_ne, hℓ₁_ne, hℓ₂_ne]
          ring
      _ = 0 := hmul
  · intro hfd
    have hmul := congrArg (fun t ↦ t * (h / q)) hfd
    simp only [zero_mul] at hmul
    calc
      -((discreteSegmentLength x y i - h) / (q * h)) *
          ((x i - x (i - 1)) / discreteSegmentLength x y i) +
        ((discreteSegmentLength x y (i + 1) - h) / (q * h)) *
          ((x (i + 1) - x i) / discreteSegmentLength x y (i + 1))
        = ((1 / h) * (((x (i + 1) - x i) / h) *
              (1 - 1 / (discreteSegmentLength x y (i + 1) / h)) -
            ((x i - x (i - 1)) / h) * (1 - 1 / (discreteSegmentLength x y i / h)))) * (h / q) := by
          field_simp [hq_ne, hh_ne, hℓ₁_ne, hℓ₂_ne]
          ring
      _ = 0 := hmul

/-- Non-vacuity witness exhibiting a concrete non-degenerate discrete string configuration
unconditionally inhabiting the joint hypotheses of `discrete_vertical_force_balance_iff` and
`discrete_horizontal_force_balance_iff`. -/
theorem discrete_force_balance_witness :
    ∃ (x y : ℕ → ℝ) (i : ℕ) (q h : ℝ),
      0 < q ∧ 0 < h ∧
        0 < discreteSegmentLength x y i ∧ 0 < discreteSegmentLength x y (i + 1) := by
  refine ⟨fun k ↦ (k : ℝ), fun k ↦ ((k : ℝ) - 1) ^ 2, 1, 1, 1 / 2,
    by norm_num, by norm_num, ?_, ?_⟩
  · simp only [discreteSegmentLength_apply]
    exact Real.sqrt_pos.mpr (by norm_num)
  · simp only [discreteSegmentLength_apply]
    exact Real.sqrt_pos.mpr (by norm_num)

/-! ### Explicit elastic catenary parametrization and continuum ODEs -/

/-- Horizontal coordinate $x(s)$ of the elastic catenary as a function of unstretched arc
length $s$. -/
@[expose] public noncomputable def elasticX (γ lam L s_min x_min s : ℝ) : ℝ :=
  x_min + lam * (Real.arsinh ((s - s_min) / lam) + γ * (lam / L) * ((s - s_min) / lam))

/-- Unfolding lemma for `elasticX`. -/
theorem elasticX_def (γ lam L s_min x_min s : ℝ) :
    elasticX γ lam L s_min x_min s =
      x_min + lam * (Real.arsinh ((s - s_min) / lam) + γ * (lam / L) * ((s - s_min) / lam)) :=
  rfl

/-- Evaluation lemma for `elasticX`. -/
@[simp]
theorem elasticX_apply (γ lam L s_min x_min s : ℝ) :
    elasticX γ lam L s_min x_min s =
      x_min + lam * (Real.arsinh ((s - s_min) / lam) + γ * (lam / L) * ((s - s_min) / lam)) :=
  rfl

/-- Vertical coordinate $y(s)$ of the elastic catenary as a function of unstretched arc
length $s$. -/
@[expose] public noncomputable def elasticY (γ lam L s_min y_min s : ℝ) : ℝ :=
  y_min + lam *
    (Real.sqrt (1 + ((s - s_min) / lam) ^ 2) - 1 +
      γ * (lam / L) * ((1 / 2) * ((s - s_min) / lam) ^ 2))

/-- Unfolding lemma for `elasticY`. -/
theorem elasticY_def (γ lam L s_min y_min s : ℝ) :
    elasticY γ lam L s_min y_min s =
      y_min + lam *
        (Real.sqrt (1 + ((s - s_min) / lam) ^ 2) - 1 +
          γ * (lam / L) * ((1 / 2) * ((s - s_min) / lam) ^ 2)) :=
  rfl

/-- Evaluation lemma for `elasticY`. -/
@[simp]
theorem elasticY_apply (γ lam L s_min y_min s : ℝ) :
    elasticY γ lam L s_min y_min s =
      y_min + lam *
        (Real.sqrt (1 + ((s - s_min) / lam) ^ 2) - 1 +
          γ * (lam / L) * ((1 / 2) * ((s - s_min) / lam) ^ 2)) :=
  rfl

/-- At the lowest-point arc-length parameter $s = s_{\min}$, $x(s_{\min}) = x_{\min}$. -/
theorem elasticX_at_sMin (γ lam L s_min x_min : ℝ) :
    elasticX γ lam L s_min x_min s_min = x_min := by
  simp

/-- At the lowest-point arc-length parameter $s = s_{\min}$, $y(s_{\min}) = y_{\min}$. -/
theorem elasticY_at_sMin (γ lam L s_min y_min : ℝ) :
    elasticY γ lam L s_min y_min s_min = y_min := by
  simp

private lemma hasDerivAt_shifted_div (s_min lam s : ℝ) :
    HasDerivAt (fun t ↦ (t - s_min) / lam) (1 / lam) s := by
  simpa using ((hasDerivAt_id s).sub_const s_min).div_const lam

/-- Explicit derivative formula for `elasticX` with respect to unstretched arc length $s$. -/
theorem hasDerivAt_elasticX {γ lam L s_min x_min s : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (elasticX γ lam L s_min x_min)
      (γ * (lam / L) + 1 / Real.sqrt (1 + ((s - s_min) / lam) ^ 2)) s := by
  have hu := hasDerivAt_shifted_div s_min lam s
  have harsinh := hu.arsinh
  have hlin : HasDerivAt (fun t ↦ γ * (lam / L) * ((t - s_min) / lam))
      ((γ * (lam / L)) * (1 / lam)) s :=
    hu.const_mul (γ * (lam / L))
  have hsum := harsinh.add hlin
  have hmul := hsum.const_mul lam
  have hfull := hmul.const_add x_min
  refine hfull.congr_deriv ?_
  simp only [smul_eq_mul, one_div]
  field_simp [hlam]
  ring

/-- Value of `deriv (elasticX γ lam L s_min x_min) s` for $\lambda \ne 0$. -/
theorem deriv_elasticX {γ lam L s_min x_min s : ℝ} (hlam : lam ≠ 0) :
    deriv (elasticX γ lam L s_min x_min) s =
      γ * (lam / L) + 1 / Real.sqrt (1 + ((s - s_min) / lam) ^ 2) :=
  (hasDerivAt_elasticX hlam).deriv

/-- Explicit derivative formula for `elasticY` with respect to unstretched arc length $s$. -/
theorem hasDerivAt_elasticY {γ lam L s_min y_min s : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (elasticY γ lam L s_min y_min)
      ((γ * (lam / L) + 1 / Real.sqrt (1 + ((s - s_min) / lam) ^ 2)) * ((s - s_min) / lam)) s := by
  have hu := hasDerivAt_shifted_div s_min lam s
  have hu_sq : HasDerivAt (fun t ↦ ((t - s_min) / lam) ^ 2)
      (2 * ((s - s_min) / lam) * (1 / lam)) s := by
    have hmul := hu.mul hu
    simp only [← sq] at hmul
    refine hmul.congr_deriv ?_
    ring
  have hrad : HasDerivAt (fun t ↦ 1 + ((t - s_min) / lam) ^ 2)
      (2 * ((s - s_min) / lam) * (1 / lam)) s :=
    hu_sq.const_add 1
  have hrad_ne : 1 + ((s - s_min) / lam) ^ 2 ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (1 + ((t - s_min) / lam) ^ 2))
      ((2 * ((s - s_min) / lam) * (1 / lam)) /
        (2 * Real.sqrt (1 + ((s - s_min) / lam) ^ 2))) s :=
    hrad.sqrt hrad_ne
  have hsqrt_sub : HasDerivAt (fun t ↦ Real.sqrt (1 + ((t - s_min) / lam) ^ 2) - 1)
      ((2 * ((s - s_min) / lam) * (1 / lam)) /
        (2 * Real.sqrt (1 + ((s - s_min) / lam) ^ 2))) s :=
    hsqrt.sub_const 1
  have hquad : HasDerivAt (fun t ↦ γ * (lam / L) * ((1 / 2) * ((t - s_min) / lam) ^ 2))
      ((γ * (lam / L)) * ((1 / 2) * (2 * ((s - s_min) / lam) * (1 / lam)))) s :=
    (hu_sq.const_mul (1 / 2)).const_mul (γ * (lam / L))
  have hfull := ((hsqrt_sub.add hquad).const_mul lam).const_add y_min
  refine hfull.congr_deriv ?_
  have hsqrt_ne : Real.sqrt (1 + ((s - s_min) / lam) ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hlam, hsqrt_ne]
  ring

/-- Value of `deriv (elasticY γ lam L s_min y_min) s` for $\lambda \ne 0$. -/
theorem deriv_elasticY {γ lam L s_min y_min s : ℝ} (hlam : lam ≠ 0) :
    deriv (elasticY γ lam L s_min y_min) s =
      (γ * (lam / L) + 1 / Real.sqrt (1 + ((s - s_min) / lam) ^ 2)) * ((s - s_min) / lam) :=
  (hasDerivAt_elasticY hlam).deriv

/-- At $s = s_{\min}$, the vertical slope $dy / ds$ vanishes. -/
theorem deriv_elasticY_at_sMin {γ lam L s_min y_min : ℝ} (hlam : lam ≠ 0) :
    deriv (elasticY γ lam L s_min y_min) s_min = 0 := by
  rw [deriv_elasticY hlam]
  simp

/-- Stretch factor $R(s) = \sqrt{(dx/ds)^2 + (dy/ds)^2}$ along the elastic catenary. -/
theorem elasticStretch_eq {γ lam L s_min x_min y_min s : ℝ}
    (hγ : 0 ≤ γ) (hlam : 0 < lam) (hL : 0 < L) :
    Real.sqrt ((deriv (elasticX γ lam L s_min x_min) s) ^ 2 +
      (deriv (elasticY γ lam L s_min y_min) s) ^ 2) =
      1 + γ * (lam / L) * Real.sqrt (1 + ((s - s_min) / lam) ^ 2) := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  rw [deriv_elasticX hlam_ne, deriv_elasticY hlam_ne]
  set u : ℝ := (s - s_min) / lam
  set A : ℝ := γ * (lam / L) + 1 / Real.sqrt (1 + u ^ 2)
  have hA_nonneg : 0 ≤ A := by
    have h1 : 0 ≤ γ * (lam / L) := mul_nonneg hγ (div_nonneg hlam.le hL.le)
    have h2 : 0 ≤ 1 / Real.sqrt (1 + u ^ 2) := div_nonneg zero_le_one (Real.sqrt_nonneg _)
    exact add_nonneg h1 h2
  have hsq : A ^ 2 + (A * u) ^ 2 = A ^ 2 * (1 + u ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA_nonneg]
  have hsqrt_ne : Real.sqrt (1 + u ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  dsimp [A]
  field_simp [hsqrt_ne]
  ring

/-- For $\gamma > 0$, $\lambda > 0$, and $L > 0$, the stretch ratio $R(s)$ is strictly greater
than $1$ everywhere along the cable. -/
theorem elasticStretch_gt_one {γ lam L s_min x_min y_min s : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hL : 0 < L) :
    1 < Real.sqrt ((deriv (elasticX γ lam L s_min x_min) s) ^ 2 +
      (deriv (elasticY γ lam L s_min y_min) s) ^ 2) := by
  rw [elasticStretch_eq hγ.le hlam hL]
  have hsqrt_pos : 0 < Real.sqrt (1 + ((s - s_min) / lam) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hterm_pos : 0 < γ * (lam / L) * Real.sqrt (1 + ((s - s_min) / lam) ^ 2) :=
    mul_pos (mul_pos hγ (div_pos hlam hL)) hsqrt_pos
  linarith

/-- The elastic catenary parametrization satisfies the integrated horizontal continuum
equilibrium equation with constant horizontal tension parameter $\mu = \gamma \lambda / L$. -/
theorem elastic_satisfies_hori_integrated {γ lam L s_min x_min y_min s : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hL : 0 < L) :
    deriv (elasticX γ lam L s_min x_min) s *
      (1 - 1 / Real.sqrt ((deriv (elasticX γ lam L s_min x_min) s) ^ 2 +
        (deriv (elasticY γ lam L s_min y_min) s) ^ 2)) =
      γ * lam / L := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hR_gt := elasticStretch_gt_one (s_min := s_min) (x_min := x_min) (y_min := y_min)
    (s := s) hγ hlam hL
  rw [elasticStretch_eq hγ.le hlam hL] at hR_gt ⊢
  rw [deriv_elasticX hlam_ne]
  have hR_ne : 1 + γ * (lam / L) * Real.sqrt (1 + ((s - s_min) / lam) ^ 2) ≠ 0 := by linarith
  have hsqrt_ne : Real.sqrt (1 + ((s - s_min) / lam) ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hL_ne, hR_ne, hsqrt_ne]
  ring

/-- The elastic catenary parametrization satisfies the integrated vertical continuum equilibrium
equation with right-hand side $(\gamma / L)(s - s_{\min})$. -/
theorem elastic_satisfies_verti_integrated {γ lam L s_min x_min y_min s : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hL : 0 < L) :
    deriv (elasticY γ lam L s_min y_min) s *
      (1 - 1 / Real.sqrt ((deriv (elasticX γ lam L s_min x_min) s) ^ 2 +
        (deriv (elasticY γ lam L s_min y_min) s) ^ 2)) =
      (γ / L) * (s - s_min) := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hhori := elastic_satisfies_hori_integrated (s_min := s_min) (x_min := x_min)
    (y_min := y_min) (s := s) hγ hlam hL
  have hdy : deriv (elasticY γ lam L s_min y_min) s =
      deriv (elasticX γ lam L s_min x_min) s * ((s - s_min) / lam) := by
    rw [deriv_elasticX hlam_ne, deriv_elasticY hlam_ne]
  calc
    deriv (elasticY γ lam L s_min y_min) s *
        (1 - 1 / Real.sqrt ((deriv (elasticX γ lam L s_min x_min) s) ^ 2 +
          (deriv (elasticY γ lam L s_min y_min) s) ^ 2))
      = (deriv (elasticX γ lam L s_min x_min) s *
          (1 - 1 / Real.sqrt ((deriv (elasticX γ lam L s_min x_min) s) ^ 2 +
            (deriv (elasticY γ lam L s_min y_min) s) ^ 2))) * ((s - s_min) / lam) := by
        rw [hdy]
        ring
    _ = (γ * lam / L) * ((s - s_min) / lam) := by rw [hhori]
    _ = (γ / L) * (s - s_min) := by
        field_simp [hlam_ne, hL_ne]

/-- Differentiating the integrated horizontal equilibrium equation yields the second-order
horizontal continuum equilibrium ODE with zero right-hand side. -/
theorem hasDerivAt_elastic_hori_ode {γ lam L s_min x_min y_min s : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hL : 0 < L) :
    HasDerivAt (fun t ↦ deriv (elasticX γ lam L s_min x_min) t *
      (1 - 1 / Real.sqrt ((deriv (elasticX γ lam L s_min x_min) t) ^ 2 +
        (deriv (elasticY γ lam L s_min y_min) t) ^ 2))) 0 s := by
  have hcongr : (fun t ↦ deriv (elasticX γ lam L s_min x_min) t *
      (1 - 1 / Real.sqrt ((deriv (elasticX γ lam L s_min x_min) t) ^ 2 +
        (deriv (elasticY γ lam L s_min y_min) t) ^ 2))) = fun _ ↦ γ * lam / L := by
    ext t
    exact elastic_satisfies_hori_integrated hγ hlam hL
  rw [hcongr]
  exact hasDerivAt_const s (γ * lam / L)

/-- Second-order horizontal continuum equilibrium derivative along the elastic catenary. -/
theorem deriv_elastic_hori_ode {γ lam L s_min x_min y_min s : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hL : 0 < L) :
    deriv (fun t ↦ deriv (elasticX γ lam L s_min x_min) t *
      (1 - 1 / Real.sqrt ((deriv (elasticX γ lam L s_min x_min) t) ^ 2 +
        (deriv (elasticY γ lam L s_min y_min) t) ^ 2))) s = 0 :=
  (hasDerivAt_elastic_hori_ode hγ hlam hL).deriv

/-- Differentiating the integrated vertical equilibrium equation yields the second-order
vertical continuum equilibrium ODE with constant right-hand side $\gamma / L$. -/
theorem hasDerivAt_elastic_verti_ode {γ lam L s_min x_min y_min s : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hL : 0 < L) :
    HasDerivAt (fun t ↦ deriv (elasticY γ lam L s_min y_min) t *
      (1 - 1 / Real.sqrt ((deriv (elasticX γ lam L s_min x_min) t) ^ 2 +
        (deriv (elasticY γ lam L s_min y_min) t) ^ 2))) (γ / L) s := by
  have hcongr : (fun t ↦ deriv (elasticY γ lam L s_min y_min) t *
      (1 - 1 / Real.sqrt ((deriv (elasticX γ lam L s_min x_min) t) ^ 2 +
        (deriv (elasticY γ lam L s_min y_min) t) ^ 2))) = fun t ↦ (γ / L) * (t - s_min) := by
    ext t
    exact elastic_satisfies_verti_integrated hγ hlam hL
  rw [hcongr]
  simpa using ((hasDerivAt_id s).sub_const s_min).const_mul (γ / L)

/-- Second-order vertical continuum equilibrium derivative along the elastic catenary. -/
theorem deriv_elastic_verti_ode {γ lam L s_min x_min y_min s : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hL : 0 < L) :
    deriv (fun t ↦ deriv (elasticY γ lam L s_min y_min) t *
      (1 - 1 / Real.sqrt ((deriv (elasticX γ lam L s_min x_min) t) ^ 2 +
        (deriv (elasticY γ lam L s_min y_min) t) ^ 2))) s = γ / L :=
  (hasDerivAt_elastic_verti_ode hγ hlam hL).deriv

/-! ### Zero-compliance limit to the inelastic catenary -/

/-- At $\gamma = 0$, `elasticX` reduces to the inelastic arc-length horizontal parametrization. -/
theorem elasticX_zero_compliance (lam L s_min x_min s : ℝ) :
    elasticX 0 lam L s_min x_min s = x_min + lam * Real.arsinh ((s - s_min) / lam) := by
  simp

/-- At $\gamma = 0$, `elasticY` reduces to the inelastic arc-length vertical parametrization. -/
theorem elasticY_zero_compliance (lam L s_min y_min s : ℝ) :
    elasticY 0 lam L s_min y_min s =
      y_min + lam * (Real.sqrt (1 + ((s - s_min) / lam) ^ 2) - 1) := by
  simp

/-- As $\gamma \to 0$, `elasticX` converges continuously to the inelastic arc-length
parametrization. -/
theorem tendsto_elasticX_zero_compliance (lam L s_min x_min s : ℝ) :
    Tendsto (fun γ ↦ elasticX γ lam L s_min x_min s) (𝓝 0)
      (𝓝 (elasticX 0 lam L s_min x_min s)) := by
  have hcont : Continuous (fun γ ↦ elasticX γ lam L s_min x_min s) := by
    unfold elasticX
    fun_prop
  exact hcont.tendsto 0

/-- As $\gamma \to 0$, `elasticY` converges continuously to the inelastic arc-length
parametrization. -/
theorem tendsto_elasticY_zero_compliance (lam L s_min y_min s : ℝ) :
    Tendsto (fun γ ↦ elasticY γ lam L s_min y_min s) (𝓝 0)
      (𝓝 (elasticY 0 lam L s_min y_min s)) := by
  have hcont : Continuous (fun γ ↦ elasticY γ lam L s_min y_min s) := by
    unfold elasticY
    fun_prop
  exact hcont.tendsto 0

/-- As the linear compliance density $q \to 0$, `elasticX` with $\gamma = q \rho L g$ converges
continuously to the inelastic arc-length parametrization. -/
theorem tendsto_elasticX_zero_complianceDensity (ρ L g lam s_min x_min s : ℝ) :
    Tendsto (fun q ↦ elasticX (elasticDimensionlessParam q ρ L g) lam L s_min x_min s) (𝓝 0)
      (𝓝 (elasticX 0 lam L s_min x_min s)) := by
  have hcont : Continuous
      (fun q ↦ elasticX (elasticDimensionlessParam q ρ L g) lam L s_min x_min s) := by
    unfold elasticX elasticDimensionlessParam
    fun_prop
  simpa using hcont.tendsto 0

/-- As the linear compliance density $q \to 0$, `elasticY` with $\gamma = q \rho L g$ converges
continuously to the inelastic arc-length parametrization. -/
theorem tendsto_elasticY_zero_complianceDensity (ρ L g lam s_min y_min s : ℝ) :
    Tendsto (fun q ↦ elasticY (elasticDimensionlessParam q ρ L g) lam L s_min y_min s) (𝓝 0)
      (𝓝 (elasticY 0 lam L s_min y_min s)) := by
  have hcont : Continuous
      (fun q ↦ elasticY (elasticDimensionlessParam q ρ L g) lam L s_min y_min s) := by
    unfold elasticY elasticDimensionlessParam
    fun_prop
  simpa using hcont.tendsto 0

/-! ### Boundary-value equations for the parameters -/

/-- Exact equivalence between the left-endpoint conditions $x(0) = A$, $y(0) = H$ and the
explicit formulas for $x_{\min}$ and $y_{\min}$. -/
theorem elastic_left_endpoint_iff {γ lam L s_min x_min y_min A H : ℝ}
    (hlam : lam ≠ 0) (hL : L ≠ 0) :
    (elasticX γ lam L s_min x_min 0 = A ∧ elasticY γ lam L s_min y_min 0 = H) ↔
      (x_min = γ * (lam / L) * s_min + A + lam * Real.arsinh (s_min / lam) ∧
        y_min = -γ * (lam / L) ^ 2 * (L / 2) * (s_min / lam) ^ 2 + H -
          lam * (Real.sqrt (1 + (s_min / lam) ^ 2) - 1)) := by
  have h0x : elasticX γ lam L s_min x_min 0 =
      x_min - lam * Real.arsinh (s_min / lam) - γ * (lam / L) * s_min := by
    simp only [elasticX_apply, zero_sub, neg_div, Real.arsinh_neg]
    have hmul : lam * (γ * (lam / L) * -(s_min / lam)) = -(γ * (lam / L) * s_min) := by
      field_simp [hlam]
    linarith
  have h0y : elasticY γ lam L s_min y_min 0 =
      y_min + lam * (Real.sqrt (1 + (s_min / lam) ^ 2) - 1) +
        γ * (lam / L) ^ 2 * (L / 2) * (s_min / lam) ^ 2 := by
    simp only [elasticY_apply, zero_sub, neg_div, neg_sq]
    field_simp [hL]
    ring
  rw [h0x, h0y]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx, hy⟩
    exact ⟨by linarith, by linarith⟩

/-- Exact equivalence between the four endpoint boundary conditions $x(0) = A$, $y(0) = H$,
$x(L) = B$, $y(L) = K$ and the explicit formulas for $(x_{\min}, y_{\min})$ together with the
coupled boundary-value equations for $(\lambda, s_{\min})$. -/
theorem elastic_boundary_system_iff {γ lam L s_min x_min y_min A H B K : ℝ}
    (hlam : lam ≠ 0) (hL : L ≠ 0) :
    (elasticX γ lam L s_min x_min 0 = A ∧ elasticY γ lam L s_min y_min 0 = H ∧
        elasticX γ lam L s_min x_min L = B ∧ elasticY γ lam L s_min y_min L = K) ↔
      ((x_min = γ * (lam / L) * s_min + A + lam * Real.arsinh (s_min / lam) ∧
          y_min = -γ * (lam / L) ^ 2 * (L / 2) * (s_min / lam) ^ 2 + H -
            lam * (Real.sqrt (1 + (s_min / lam) ^ 2) - 1)) ∧
        (γ + Real.arsinh ((L - s_min) / lam) + Real.arsinh (s_min / lam) = (B - A) / lam ∧
          γ * (lam / L) * (1 / 2) * (((L - s_min) / lam) ^ 2 - (s_min / lam) ^ 2) +
            Real.sqrt (1 + ((L - s_min) / lam) ^ 2) -
            Real.sqrt (1 + (s_min / lam) ^ 2) = (K - H) / lam)) := by
  have hdx : elasticX γ lam L s_min x_min L - elasticX γ lam L s_min x_min 0 =
      lam * (γ + Real.arsinh ((L - s_min) / lam) + Real.arsinh (s_min / lam)) := by
    simp only [elasticX_apply, zero_sub, neg_div, Real.arsinh_neg]
    field_simp [hlam, hL]
    ring
  have hdy : elasticY γ lam L s_min y_min L - elasticY γ lam L s_min y_min 0 =
      lam * (γ * (lam / L) * (1 / 2) * (((L - s_min) / lam) ^ 2 - (s_min / lam) ^ 2) +
        Real.sqrt (1 + ((L - s_min) / lam) ^ 2) - Real.sqrt (1 + (s_min / lam) ^ 2)) := by
    simp only [elasticY_apply, zero_sub, neg_div, neg_sq]
    ring
  have hleft := elastic_left_endpoint_iff (γ := γ) (lam := lam) (L := L)
    (s_min := s_min) (x_min := x_min) (y_min := y_min) (A := A) (H := H) hlam hL
  constructor
  · rintro ⟨hx0, hy0, hxL, hyL⟩
    refine ⟨hleft.mp ⟨hx0, hy0⟩, ?_, ?_⟩
    · have h1 : elasticX γ lam L s_min x_min L - elasticX γ lam L s_min x_min 0 = B - A := by
        linarith
      rw [hdx] at h1
      exact (eq_div_iff hlam).mpr (by linarith)
    · have h2 : elasticY γ lam L s_min y_min L - elasticY γ lam L s_min y_min 0 = K - H := by
        linarith
      rw [hdy] at h2
      exact (eq_div_iff hlam).mpr (by linarith)
  · rintro ⟨hxy_min, hbc3, hbc4⟩
    obtain ⟨hx0, hy0⟩ := hleft.mpr hxy_min
    have h1 : lam * (γ + Real.arsinh ((L - s_min) / lam) + Real.arsinh (s_min / lam)) = B - A := by
      have h1' := (eq_div_iff hlam).mp hbc3
      linarith
    have h2 : lam * (γ * (lam / L) * (1 / 2) * (((L - s_min) / lam) ^ 2 - (s_min / lam) ^ 2) +
        Real.sqrt (1 + ((L - s_min) / lam) ^ 2) - Real.sqrt (1 + (s_min / lam) ^ 2)) =
        K - H := by
      have h2' := (eq_div_iff hlam).mp hbc4
      linarith
    rw [← hdx] at h1
    rw [← hdy] at h2
    exact ⟨hx0, hy0, by linarith, by linarith⟩

end Papers.arxiv_2302_09054
