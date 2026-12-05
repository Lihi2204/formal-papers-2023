module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2305_04229/README.md. -/

public import Papers.arxiv_2305_04229.CosmologicalAdSRoots
public import Papers.arxiv_2305_04229.EllipticIntegrals

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Anti-de Sitter Lawden Reduction and Elliptic-Integral Phase

Formalization of the Lawden quadratic-pencil reduction and elliptic-integral phase evaluation
(`Marek_main5.tex:1048-1179`, `(1207)-(1257)`) of Section 4.4.1 of Batic, Nowakowski, and
Abdelhaq, *"New vistas on the Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard
Lean axioms: quadratic factors `S₁, S₂`, pencil discriminant `D̂(λ̂)` and roots `λ̂₁, λ̂₂`,
poles `τ₁ < 0 < τ₂`, decomposition coefficients `A₁, A₂, B₂ > 0, B₁ < 0`, Möbius map `t(r)`,
exact identities for `γ`, `γ - b̃²`, and `Ψ(r)`, closed-form phase `ℐ(r)` matching both the
three biquadratic elliptic/arctan integrals and the radial integral, its radial derivative, and
source discrepancies for `(1122)`, `(1152)`/`(1216)`, and `(1156)`. -/

public section

namespace Papers.arxiv_2305_04229

open Filter MeasureTheory Set Topology intervalIntegral TauCeti
open scoped Real

/-! ### Section 1: Lawden Quadratic Pencil, Poles, and Möbius Parameters -/

/-- First quadratic factor `S₁(τ) = -τ² + (r_A + r_B) τ - r_A r_B = (τ - r_A)(r_B - τ)`. -/
noncomputable def S1_ads (ℓ k lamAbs τ : ℝ) : ℝ :=
  -(τ ^ 2) + (r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs) * τ -
    r_A_ads ℓ k lamAbs * r_B_ads ℓ k lamAbs
theorem S1_ads_def : S1_ads = fun ℓ k lamAbs τ ↦ -(τ ^ 2) +
    (r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs) * τ - r_A_ads ℓ k lamAbs * r_B_ads ℓ k lamAbs := by
  rfl
@[simp, grind =] theorem S1_ads_apply (ℓ k lamAbs τ : ℝ) : S1_ads ℓ k lamAbs τ = -(τ ^ 2) +
    (r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs) * τ - r_A_ads ℓ k lamAbs * r_B_ads ℓ k lamAbs := by
  rfl

/-- Second quadratic factor `S₂(τ) = τ² - 2 a τ + a² + b² = (τ - a)² + b²`. -/
noncomputable def S2_ads (ℓ k lamAbs τ : ℝ) : ℝ :=
  τ ^ 2 - 2 * a_ads ℓ k lamAbs * τ + a_ads ℓ k lamAbs ^ 2 + b_ads ℓ k lamAbs ^ 2
theorem S2_ads_def : S2_ads = fun ℓ k lamAbs τ ↦
    τ ^ 2 - 2 * a_ads ℓ k lamAbs * τ + a_ads ℓ k lamAbs ^ 2 + b_ads ℓ k lamAbs ^ 2 := by rfl
@[simp, grind =] theorem S2_ads_apply (ℓ k lamAbs τ : ℝ) : S2_ads ℓ k lamAbs τ =
    τ ^ 2 - 2 * a_ads ℓ k lamAbs * τ + a_ads ℓ k lamAbs ^ 2 + b_ads ℓ k lamAbs ^ 2 := by rfl

theorem S1_ads_eq_mul (ℓ k lamAbs τ : ℝ) :
    S1_ads ℓ k lamAbs τ = (τ - r_A_ads ℓ k lamAbs) * (r_B_ads ℓ k lamAbs - τ) := by
  rw [S1_ads_apply]; ring

theorem S2_ads_eq_add_sq (ℓ k lamAbs τ : ℝ) :
    S2_ads ℓ k lamAbs τ = (τ - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2 := by
  rw [S2_ads_apply]; ring

/-- Lawden radical `R = √(2 |λ|² Ã⁶ + 64 k²)`. -/
noncomputable def R_lawden_ads (ℓ k lamAbs : ℝ) : ℝ :=
  √(2 * lamAbs ^ 2 * A_turn_ads ℓ k lamAbs ^ 6 + 64 * k ^ 2)
theorem R_lawden_ads_def : R_lawden_ads = fun ℓ k lamAbs ↦
    √(2 * lamAbs ^ 2 * A_turn_ads ℓ k lamAbs ^ 6 + 64 * k ^ 2) := by rfl
@[simp, grind =] theorem R_lawden_ads_apply (ℓ k lamAbs : ℝ) : R_lawden_ads ℓ k lamAbs =
    √(2 * lamAbs ^ 2 * A_turn_ads ℓ k lamAbs ^ 6 + 64 * k ^ 2) := by rfl

/-- Pencil discriminant `D̂(λ̂)` for `S₁ + λ̂ S₂`. -/
noncomputable def D_hat_ads (ℓ k lamAbs lamHat : ℝ) : ℝ :=
  ((r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs) / 2 - a_ads ℓ k lamAbs * lamHat) ^ 2 -
    (lamHat - 1) * ((a_ads ℓ k lamAbs ^ 2 + b_ads ℓ k lamAbs ^ 2) * lamHat -
      r_A_ads ℓ k lamAbs * r_B_ads ℓ k lamAbs)
theorem D_hat_ads_def : D_hat_ads = fun ℓ k lamAbs lamHat ↦
    ((r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs) / 2 - a_ads ℓ k lamAbs * lamHat) ^ 2 -
      (lamHat - 1) * ((a_ads ℓ k lamAbs ^ 2 + b_ads ℓ k lamAbs ^ 2) * lamHat -
        r_A_ads ℓ k lamAbs * r_B_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem D_hat_ads_apply (ℓ k lamAbs lamHat : ℝ) : D_hat_ads ℓ k lamAbs lamHat =
    ((r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs) / 2 - a_ads ℓ k lamAbs * lamHat) ^ 2 -
      (lamHat - 1) * ((a_ads ℓ k lamAbs ^ 2 + b_ads ℓ k lamAbs ^ 2) * lamHat -
        r_A_ads ℓ k lamAbs * r_B_ads ℓ k lamAbs) := by rfl

/-- Positive pencil root `λ̂₁` of `D̂(λ̂) = 0`. -/
noncomputable def lamHat1_ads (ℓ k lamAbs : ℝ) : ℝ :=
  (3 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) + 2 * R_lawden_ads ℓ k lamAbs) /
    (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + 16 * k)
theorem lamHat1_ads_def : lamHat1_ads = fun ℓ k lamAbs ↦
    (3 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) + 2 * R_lawden_ads ℓ k lamAbs) /
      (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + 16 * k) := by rfl
@[simp, grind =] theorem lamHat1_ads_apply (ℓ k lamAbs : ℝ) : lamHat1_ads ℓ k lamAbs =
    (3 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) + 2 * R_lawden_ads ℓ k lamAbs) /
      (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + 16 * k) := by rfl

/-- Negative pencil root `λ̂₂` of `D̂(λ̂) = 0`. -/
noncomputable def lamHat2_ads (ℓ k lamAbs : ℝ) : ℝ :=
  (3 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) - 2 * R_lawden_ads ℓ k lamAbs) /
    (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + 16 * k)
theorem lamHat2_ads_def : lamHat2_ads = fun ℓ k lamAbs ↦
    (3 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) - 2 * R_lawden_ads ℓ k lamAbs) /
      (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + 16 * k) := by rfl
@[simp, grind =] theorem lamHat2_ads_apply (ℓ k lamAbs : ℝ) : lamHat2_ads ℓ k lamAbs =
    (3 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) - 2 * R_lawden_ads ℓ k lamAbs) /
      (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + 16 * k) := by rfl

/-- Negative Lawden pole `τ₁` associated to `λ̂₁`. -/
noncomputable def tau1_ads (ℓ k lamAbs : ℝ) : ℝ :=
  -(A_turn_ads ℓ k lamAbs * (2 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) +
    R_lawden_ads ℓ k lamAbs + 8 * k)) /
    (4 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + R_lawden_ads ℓ k lamAbs - 8 * k))
theorem tau1_ads_def : tau1_ads = fun ℓ k lamAbs ↦
    -(A_turn_ads ℓ k lamAbs * (2 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) +
      R_lawden_ads ℓ k lamAbs + 8 * k)) /
      (4 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + R_lawden_ads ℓ k lamAbs - 8 * k)) := by rfl
@[simp, grind =] theorem tau1_ads_apply (ℓ k lamAbs : ℝ) : tau1_ads ℓ k lamAbs =
    -(A_turn_ads ℓ k lamAbs * (2 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) +
      R_lawden_ads ℓ k lamAbs + 8 * k)) /
      (4 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + R_lawden_ads ℓ k lamAbs - 8 * k)) := by rfl

/-- Positive Lawden pole `τ₂` associated to `λ̂₂`. -/
noncomputable def tau2_ads (ℓ k lamAbs : ℝ) : ℝ :=
  -(A_turn_ads ℓ k lamAbs * (2 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) -
    R_lawden_ads ℓ k lamAbs + 8 * k)) /
    (4 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 - R_lawden_ads ℓ k lamAbs - 8 * k))
theorem tau2_ads_def : tau2_ads = fun ℓ k lamAbs ↦
    -(A_turn_ads ℓ k lamAbs * (2 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) -
      R_lawden_ads ℓ k lamAbs + 8 * k)) /
      (4 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 - R_lawden_ads ℓ k lamAbs - 8 * k)) := by rfl
@[simp, grind =] theorem tau2_ads_apply (ℓ k lamAbs : ℝ) : tau2_ads ℓ k lamAbs =
    -(A_turn_ads ℓ k lamAbs * (2 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3) -
      R_lawden_ads ℓ k lamAbs + 8 * k)) /
      (4 * (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 - R_lawden_ads ℓ k lamAbs - 8 * k)) := by rfl

/-- Lawden coefficient `A₁ > 0` in `S₁(τ) = A₁ (τ - τ₁)² + B₁ (τ - τ₂)²`. -/
noncomputable def A1_ads (ℓ k lamAbs : ℝ) : ℝ :=
  (lamHat2_ads ℓ k lamAbs - lamHat1_ads ℓ k lamAbs * lamHat2_ads ℓ k lamAbs) /
    (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs)
theorem A1_ads_def : A1_ads = fun ℓ k lamAbs ↦
    (lamHat2_ads ℓ k lamAbs - lamHat1_ads ℓ k lamAbs * lamHat2_ads ℓ k lamAbs) /
      (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem A1_ads_apply (ℓ k lamAbs : ℝ) : A1_ads ℓ k lamAbs =
    (lamHat2_ads ℓ k lamAbs - lamHat1_ads ℓ k lamAbs * lamHat2_ads ℓ k lamAbs) /
      (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs) := by rfl

/-- Lawden coefficient `B₁ < 0` in `S₁(τ) = A₁ (τ - τ₁)² + B₁ (τ - τ₂)²`. -/
noncomputable def B1_ads (ℓ k lamAbs : ℝ) : ℝ :=
  (lamHat1_ads ℓ k lamAbs * lamHat2_ads ℓ k lamAbs - lamHat1_ads ℓ k lamAbs) /
    (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs)
theorem B1_ads_def : B1_ads = fun ℓ k lamAbs ↦
    (lamHat1_ads ℓ k lamAbs * lamHat2_ads ℓ k lamAbs - lamHat1_ads ℓ k lamAbs) /
      (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem B1_ads_apply (ℓ k lamAbs : ℝ) : B1_ads ℓ k lamAbs =
    (lamHat1_ads ℓ k lamAbs * lamHat2_ads ℓ k lamAbs - lamHat1_ads ℓ k lamAbs) /
      (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs) := by rfl

/-- Lawden coefficient `A₂ > 0` in `S₂(τ) = A₂ (τ - τ₁)² + B₂ (τ - τ₂)²`. -/
noncomputable def A2_ads (ℓ k lamAbs : ℝ) : ℝ :=
  (lamHat1_ads ℓ k lamAbs - 1) / (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs)
theorem A2_ads_def : A2_ads = fun ℓ k lamAbs ↦
    (lamHat1_ads ℓ k lamAbs - 1) / (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem A2_ads_apply (ℓ k lamAbs : ℝ) : A2_ads ℓ k lamAbs =
    (lamHat1_ads ℓ k lamAbs - 1) / (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs) := by rfl

/-- Lawden coefficient `B₂ > 0` in `S₂(τ) = A₂ (τ - τ₁)² + B₂ (τ - τ₂)²`. -/
noncomputable def B2_ads (ℓ k lamAbs : ℝ) : ℝ :=
  (1 - lamHat2_ads ℓ k lamAbs) / (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs)
theorem B2_ads_def : B2_ads = fun ℓ k lamAbs ↦
    (1 - lamHat2_ads ℓ k lamAbs) / (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem B2_ads_apply (ℓ k lamAbs : ℝ) : B2_ads ℓ k lamAbs =
    (1 - lamHat2_ads ℓ k lamAbs) / (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs) := by rfl

/-- Möbius coordinate transformation `t(r) = (r - τ₂) / (r - τ₁)`. -/
noncomputable def t_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  (r - tau2_ads ℓ k lamAbs) / (r - tau1_ads ℓ k lamAbs)
theorem t_ads_def : t_ads = fun ℓ k lamAbs r ↦
    (r - tau2_ads ℓ k lamAbs) / (r - tau1_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem t_ads_apply (ℓ k lamAbs r : ℝ) : t_ads ℓ k lamAbs r =
    (r - tau2_ads ℓ k lamAbs) / (r - tau1_ads ℓ k lamAbs) := by rfl

/-- Biquadratic scale parameter `ã = √(A₂ / B₂)`. -/
noncomputable def aTilde_ads (ℓ k lamAbs : ℝ) : ℝ := √(A2_ads ℓ k lamAbs / B2_ads ℓ k lamAbs)
theorem aTilde_ads_def : aTilde_ads = fun ℓ k lamAbs ↦
    √(A2_ads ℓ k lamAbs / B2_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem aTilde_ads_apply (ℓ k lamAbs : ℝ) : aTilde_ads ℓ k lamAbs =
    √(A2_ads ℓ k lamAbs / B2_ads ℓ k lamAbs) := by rfl

/-- Turning-point Möbius image `b̃ = √(A₁ / |B₁|)`. -/
noncomputable def bTilde_ads (ℓ k lamAbs : ℝ) : ℝ := √(A1_ads ℓ k lamAbs / |B1_ads ℓ k lamAbs|)
theorem bTilde_ads_def : bTilde_ads = fun ℓ k lamAbs ↦
    √(A1_ads ℓ k lamAbs / |B1_ads ℓ k lamAbs|) := by rfl
@[simp, grind =] theorem bTilde_ads_apply (ℓ k lamAbs : ℝ) : bTilde_ads ℓ k lamAbs =
    √(A1_ads ℓ k lamAbs / |B1_ads ℓ k lamAbs|) := by rfl

/-- Pole parameter `γ = (τ₂ / τ₁)²`. -/
noncomputable def gamma_ads (ℓ k lamAbs : ℝ) : ℝ := (tau2_ads ℓ k lamAbs / tau1_ads ℓ k lamAbs) ^ 2
theorem gamma_ads_def : gamma_ads = fun ℓ k lamAbs ↦
    (tau2_ads ℓ k lamAbs / tau1_ads ℓ k lamAbs) ^ 2 := by rfl
@[simp, grind =] theorem gamma_ads_apply (ℓ k lamAbs : ℝ) : gamma_ads ℓ k lamAbs =
    (tau2_ads ℓ k lamAbs / tau1_ads ℓ k lamAbs) ^ 2 := by rfl

/-- Elliptic modulus `κ̃ = b̃ / √(ã² + b̃²)`. -/
noncomputable def kappaTilde_ads (ℓ k lamAbs : ℝ) : ℝ :=
  bTilde_ads ℓ k lamAbs / √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2)
theorem kappaTilde_ads_def : kappaTilde_ads = fun ℓ k lamAbs ↦
    bTilde_ads ℓ k lamAbs / √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2) := by rfl
@[simp, grind =] theorem kappaTilde_ads_apply (ℓ k lamAbs : ℝ) : kappaTilde_ads ℓ k lamAbs =
    bTilde_ads ℓ k lamAbs / √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2) := by rfl

/-- Elliptic characteristic `ξ̃ = b̃² / (b̃² - γ)`. -/
noncomputable def xiTilde_ads (ℓ k lamAbs : ℝ) : ℝ :=
  bTilde_ads ℓ k lamAbs ^ 2 / (bTilde_ads ℓ k lamAbs ^ 2 - gamma_ads ℓ k lamAbs)
theorem xiTilde_ads_def : xiTilde_ads = fun ℓ k lamAbs ↦
    bTilde_ads ℓ k lamAbs ^ 2 / (bTilde_ads ℓ k lamAbs ^ 2 - gamma_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem xiTilde_ads_apply (ℓ k lamAbs : ℝ) : xiTilde_ads ℓ k lamAbs =
    bTilde_ads ℓ k lamAbs ^ 2 / (bTilde_ads ℓ k lamAbs ^ 2 - gamma_ads ℓ k lamAbs) := by rfl

/-- Elliptic amplitude `φ̃(r) = arccos(t(r) / b̃)`. -/
noncomputable def varphiTilde_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  Real.arccos (t_ads ℓ k lamAbs r / bTilde_ads ℓ k lamAbs)
theorem varphiTilde_ads_def : varphiTilde_ads = fun ℓ k lamAbs r ↦
    Real.arccos (t_ads ℓ k lamAbs r / bTilde_ads ℓ k lamAbs) := by rfl
@[simp, grind =] theorem varphiTilde_ads_apply (ℓ k lamAbs r : ℝ) : varphiTilde_ads ℓ k lamAbs r =
    Real.arccos (t_ads ℓ k lamAbs r / bTilde_ads ℓ k lamAbs) := by rfl

/-- Repaired arctangent argument `Ψ(r) = √(((|λ| Ã³ + 8 k) / (|λ| Ã³ - 8 k)) * S₁(r) / S₂(r))`. -/
noncomputable def Psi_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  √((lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + 8 * k) /
    (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 - 8 * k) *
    (S1_ads ℓ k lamAbs r / S2_ads ℓ k lamAbs r))
theorem Psi_ads_def : Psi_ads = fun ℓ k lamAbs r ↦
    √((lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + 8 * k) /
      (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 - 8 * k) *
      (S1_ads ℓ k lamAbs r / S2_ads ℓ k lamAbs r)) := by rfl
@[simp, grind =] theorem Psi_ads_apply (ℓ k lamAbs r : ℝ) : Psi_ads ℓ k lamAbs r =
    √((lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + 8 * k) /
      (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 - 8 * k) *
      (S1_ads ℓ k lamAbs r / S2_ads ℓ k lamAbs r)) := by rfl

private lemma lawden_basic_bounds {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    let X := lamAbs * A_turn_ads ℓ k lamAbs ^ 3
    let R := R_lawden_ads ℓ k lamAbs
    0 < A_turn_ads ℓ k lamAbs ∧ 8 * k < X ∧ X < 16 * k ∧ 0 < R ∧
      R ^ 2 = 2 * X ^ 2 + 64 * k ^ 2 ∧ X < R ∧ 3 * X < 2 * R ∧ R < X + 8 * k ∧
      R < 2 * X + 8 * k := by
  intro X R
  have hA : 0 < A_turn_ads ℓ k lamAbs := A_turn_ads_pos hℓ hlam
  obtain ⟨hlow, hup⟩ := A_turn_ads_bounds hℓ hk hlam hb1
  have hRpos : 0 < R := by dsimp only [R]; rw [R_lawden_ads_apply]; positivity
  have hR2 : R ^ 2 = 2 * X ^ 2 + 64 * k ^ 2 := by
    dsimp only [R, X]; rw [R_lawden_ads_apply, Real.sq_sqrt (by positivity)]; ring
  refine ⟨hA, hlow, hup, hRpos, hR2, ?_, ?_, ?_, ?_⟩
  · nlinarith [show (0 : ℝ) < X by linarith]
  · nlinarith [show (0 : ℝ) < X by linarith]
  · nlinarith [show (0 : ℝ) < X + 8 * k by linarith]
  · nlinarith [show (0 : ℝ) < 2 * X + 8 * k by linarith]

/-! ### Section 2: Lawden Algebraic Identities and Errata `(1122)`, `(1156)`, `(1152)`/`(1216)` -/

/-- `λ̂₁, λ̂₂` solve `D̂(λ̂) = 0` with `λ̂₂ < 0 < 1 < λ̂₁`, and `τ₁ < 0 < τ₂` with exact
difference `(1113)`. -/
theorem lawden_roots_and_poles {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    D_hat_ads ℓ k lamAbs (lamHat1_ads ℓ k lamAbs) = 0 ∧
      D_hat_ads ℓ k lamAbs (lamHat2_ads ℓ k lamAbs) = 0 ∧
      lamHat2_ads ℓ k lamAbs < 0 ∧ 1 < lamHat1_ads ℓ k lamAbs ∧
      tau1_ads ℓ k lamAbs = (2 * a_ads ℓ k lamAbs * lamHat1_ads ℓ k lamAbs -
        (r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs)) / (2 * (lamHat1_ads ℓ k lamAbs - 1)) ∧
      tau2_ads ℓ k lamAbs = (2 * a_ads ℓ k lamAbs * lamHat2_ads ℓ k lamAbs -
        (r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs)) / (2 * (lamHat2_ads ℓ k lamAbs - 1)) ∧
      tau1_ads ℓ k lamAbs < 0 ∧ 0 < tau2_ads ℓ k lamAbs ∧
      tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs =
        R_lawden_ads ℓ k lamAbs / (2 * lamAbs * A_turn_ads ℓ k lamAbs ^ 2) := by
  obtain ⟨hA, hlow, hup, hRpos, hR2, hXR, h3X2R, _, hR2X8⟩ :=
    lawden_basic_bounds hℓ hk hlam hb1
  obtain ⟨hsum, hprod, hab⟩ := ads_turning_vieta hℓ hk hlam hb1
  set A := A_turn_ads ℓ k lamAbs; set X := lamAbs * A ^ 3; set R := R_lawden_ads ℓ k lamAbs
  have hXpos : 0 < X := by linarith
  have hX16 : 0 < X + 16 * k := by linarith
  have hDform : ∀ lamHat : ℝ, D_hat_ads ℓ k lamAbs lamHat =
      -(A ^ 2 / (16 * X)) * ((X + 16 * k) * lamHat ^ 2 - 6 * X * lamHat + (X - 16 * k)) := by
    intro lamHat; rw [D_hat_ads_apply, hsum, hprod, hab, a_ads_apply]
    change (A / 2 / 2 - -(A / 4) * lamHat) ^ 2 -
        (lamHat - 1) * ((A ^ 2 / 8 + k / (lamAbs * A)) * lamHat -
          (A ^ 2 / 8 - k / (lamAbs * A))) = _
    dsimp only [X]; field_simp [hA.ne', hlam.ne']; ring
  have hD1 : D_hat_ads ℓ k lamAbs (lamHat1_ads ℓ k lamAbs) = 0 := by
    rw [hDform, lamHat1_ads_apply]
    change -(A ^ 2 / (16 * X)) * ((X + 16 * k) * ((3 * X + 2 * R) / (X + 16 * k)) ^ 2 -
      6 * X * ((3 * X + 2 * R) / (X + 16 * k)) + (X - 16 * k)) = 0
    have h0 : (X + 16 * k) * ((3 * X + 2 * R) / (X + 16 * k)) ^ 2 -
        6 * X * ((3 * X + 2 * R) / (X + 16 * k)) + (X - 16 * k) = 0 := by
      field_simp [hX16.ne']; linear_combination 4 * hR2
    rw [h0, mul_zero]
  have hD2 : D_hat_ads ℓ k lamAbs (lamHat2_ads ℓ k lamAbs) = 0 := by
    rw [hDform, lamHat2_ads_apply]
    change -(A ^ 2 / (16 * X)) * ((X + 16 * k) * ((3 * X - 2 * R) / (X + 16 * k)) ^ 2 -
      6 * X * ((3 * X - 2 * R) / (X + 16 * k)) + (X - 16 * k)) = 0
    have h0 : (X + 16 * k) * ((3 * X - 2 * R) / (X + 16 * k)) ^ 2 -
        6 * X * ((3 * X - 2 * R) / (X + 16 * k)) + (X - 16 * k) = 0 := by
      field_simp [hX16.ne']; linear_combination 4 * hR2
    rw [h0, mul_zero]
  have hlam2 : lamHat2_ads ℓ k lamAbs < 0 := by
    rw [lamHat2_ads_apply]; exact div_neg_of_neg_of_pos (by linarith) hX16
  have hlam1 : 1 < lamHat1_ads ℓ k lamAbs := by
    rw [lamHat1_ads_apply, one_lt_div hX16]; linarith
  have hden1 : 0 < X + R - 8 * k := by linarith
  have hden2 : X - R - 8 * k < 0 := by linarith
  have htau1 : tau1_ads ℓ k lamAbs = (2 * a_ads ℓ k lamAbs * lamHat1_ads ℓ k lamAbs -
      (r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs)) / (2 * (lamHat1_ads ℓ k lamAbs - 1)) := by
    rw [tau1_ads_apply, a_ads_apply, hsum, lamHat1_ads_apply]
    change -(A * (2 * X + R + 8 * k)) / (4 * (X + R - 8 * k)) =
      (2 * -(A / 4) * ((3 * X + 2 * R) / (X + 16 * k)) - A / 2) /
        (2 * ((3 * X + 2 * R) / (X + 16 * k) - 1))
    have hnum1 : 2 * -(A / 4) * ((3 * X + 2 * R) / (X + 16 * k)) - A / 2 =
        -(A * (2 * X + R + 8 * k)) / (X + 16 * k) := by
      rw [eq_div_iff hX16.ne']; field_simp [hX16.ne']; ring
    have hden1' : 2 * ((3 * X + 2 * R) / (X + 16 * k) - 1) =
        4 * (X + R - 8 * k) / (X + 16 * k) := by
      rw [eq_div_iff hX16.ne']; field_simp [hX16.ne']; ring
    rw [hnum1, hden1', div_div_div_cancel_right₀ hX16.ne']
  have htau2 : tau2_ads ℓ k lamAbs = (2 * a_ads ℓ k lamAbs * lamHat2_ads ℓ k lamAbs -
      (r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs)) / (2 * (lamHat2_ads ℓ k lamAbs - 1)) := by
    rw [tau2_ads_apply, a_ads_apply, hsum, lamHat2_ads_apply]
    change -(A * (2 * X - R + 8 * k)) / (4 * (X - R - 8 * k)) =
      (2 * -(A / 4) * ((3 * X - 2 * R) / (X + 16 * k)) - A / 2) /
        (2 * ((3 * X - 2 * R) / (X + 16 * k) - 1))
    have hnum2 : 2 * -(A / 4) * ((3 * X - 2 * R) / (X + 16 * k)) - A / 2 =
        -(A * (2 * X - R + 8 * k)) / (X + 16 * k) := by
      rw [eq_div_iff hX16.ne']; field_simp [hX16.ne']; ring
    have hden2' : 2 * ((3 * X - 2 * R) / (X + 16 * k) - 1) =
        4 * (X - R - 8 * k) / (X + 16 * k) := by
      rw [eq_div_iff hX16.ne']; field_simp [hX16.ne']; ring
    rw [hnum2, hden2', div_div_div_cancel_right₀ hX16.ne']
  have ht1neg : tau1_ads ℓ k lamAbs < 0 := by
    rw [tau1_ads_apply]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hA (by linarith))) (by linarith)
  have ht2pos : 0 < tau2_ads ℓ k lamAbs := by
    rw [tau2_ads_apply]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos hA (by linarith))) (by linarith)
  have hdiff : tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs = R / (2 * lamAbs * A ^ 2) := by
    rw [tau2_ads_apply, tau1_ads_apply]
    change -(A * (2 * X - R + 8 * k)) / (4 * (X - R - 8 * k)) -
      -(A * (2 * X + R + 8 * k)) / (4 * (X + R - 8 * k)) = R / (2 * lamAbs * A ^ 2)
    have hkey : (X - R - 8 * k) * (X + R - 8 * k) = -(X * (X + 16 * k)) := by
      linear_combination -hR2
    have hnum : -(A * (2 * X - R + 8 * k)) * (X + R - 8 * k) +
        A * (2 * X + R + 8 * k) * (X - R - 8 * k) = -(2 * A * R * (X + 16 * k)) := by ring
    calc -(A * (2 * X - R + 8 * k)) / (4 * (X - R - 8 * k)) -
          -(A * (2 * X + R + 8 * k)) / (4 * (X + R - 8 * k))
        = (-(A * (2 * X - R + 8 * k)) * (X + R - 8 * k) +
            A * (2 * X + R + 8 * k) * (X - R - 8 * k)) /
          (4 * ((X - R - 8 * k) * (X + R - 8 * k))) := by field_simp [hden1.ne', hden2.ne]; ring
      _ = -(2 * A * R * (X + 16 * k)) / (4 * -(X * (X + 16 * k))) := by rw [hnum, hkey]
      _ = R / (2 * lamAbs * A ^ 2) := by
            dsimp only [X]; field_simp [hlam.ne', hA.ne', hX16.ne']; ring
  exact ⟨hD1, hD2, hlam2, hlam1, htau1, htau2, ht1neg, ht2pos, hdiff⟩

/-- Lawden decompositions `(1080)-(1086)`, explicit formulas `(1097)-(1100)`, and signs
`A₁, A₂, B₂ > 0`, `B₁ < 0`. -/
theorem lawden_decomp_and_signs {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    let X := lamAbs * A_turn_ads ℓ k lamAbs ^ 3
    let R := R_lawden_ads ℓ k lamAbs
    (∀ τ : ℝ, S1_ads ℓ k lamAbs τ + lamHat1_ads ℓ k lamAbs * S2_ads ℓ k lamAbs τ =
        (lamHat1_ads ℓ k lamAbs - 1) * (τ - tau1_ads ℓ k lamAbs) ^ 2) ∧
      (∀ τ : ℝ, S1_ads ℓ k lamAbs τ + lamHat2_ads ℓ k lamAbs * S2_ads ℓ k lamAbs τ =
        (lamHat2_ads ℓ k lamAbs - 1) * (τ - tau2_ads ℓ k lamAbs) ^ 2) ∧
      (∀ τ : ℝ, S1_ads ℓ k lamAbs τ = A1_ads ℓ k lamAbs * (τ - tau1_ads ℓ k lamAbs) ^ 2 +
        B1_ads ℓ k lamAbs * (τ - tau2_ads ℓ k lamAbs) ^ 2) ∧
      (∀ τ : ℝ, S2_ads ℓ k lamAbs τ = A2_ads ℓ k lamAbs * (τ - tau1_ads ℓ k lamAbs) ^ 2 +
        B2_ads ℓ k lamAbs * (τ - tau2_ads ℓ k lamAbs) ^ 2) ∧
      A1_ads ℓ k lamAbs = (2 * R - 3 * X) * (X + R - 8 * k) / (2 * R * (X + 16 * k)) ∧
      B1_ads ℓ k lamAbs = -((3 * X + 2 * R) * (8 * k + R - X) / (2 * R * (X + 16 * k))) ∧
      A2_ads ℓ k lamAbs = (X + R - 8 * k) / (2 * R) ∧
      B2_ads ℓ k lamAbs = (8 * k + R - X) / (2 * R) ∧
      0 < A1_ads ℓ k lamAbs ∧ B1_ads ℓ k lamAbs < 0 ∧
      0 < A2_ads ℓ k lamAbs ∧ 0 < B2_ads ℓ k lamAbs := by
  intro X R
  obtain ⟨_, hlow, _, hRpos, _, hXR, h3X2R, _, _⟩ := lawden_basic_bounds hℓ hk hlam hb1
  obtain ⟨hD1, hD2, hlam2, hlam1, htau1, htau2, _, _, _⟩ :=
    lawden_roots_and_poles hℓ hk hlam hb1
  have hsq_of_D : ∀ lamHat τ : ℝ, lamHat ≠ 1 → D_hat_ads ℓ k lamAbs lamHat = 0 →
      τ = (2 * a_ads ℓ k lamAbs * lamHat - (r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs)) /
        (2 * (lamHat - 1)) →
      ∀ s : ℝ, S1_ads ℓ k lamAbs s + lamHat * S2_ads ℓ k lamAbs s =
        (lamHat - 1) * (s - τ) ^ 2 := fun lamHat τ hne hD hτ s ↦ by
    rw [D_hat_ads_apply] at hD; rw [S1_ads_apply, S2_ads_apply, hτ]
    field_simp [sub_ne_zero.mpr hne]; linear_combination -4 * hD
  have hp1 := hsq_of_D _ _ hlam1.ne' hD1 htau1
  have hp2 := hsq_of_D _ _ (by linarith) hD2 htau2
  have hldiff : lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs ≠ 0 := by linarith
  have hS1 : ∀ τ : ℝ, S1_ads ℓ k lamAbs τ = A1_ads ℓ k lamAbs * (τ - tau1_ads ℓ k lamAbs) ^ 2 +
      B1_ads ℓ k lamAbs * (τ - tau2_ads ℓ k lamAbs) ^ 2 := fun τ ↦ by
    have hlin : (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs) * S1_ads ℓ k lamAbs τ =
        (lamHat2_ads ℓ k lamAbs - lamHat1_ads ℓ k lamAbs * lamHat2_ads ℓ k lamAbs) *
          (τ - tau1_ads ℓ k lamAbs) ^ 2 +
        (lamHat1_ads ℓ k lamAbs * lamHat2_ads ℓ k lamAbs - lamHat1_ads ℓ k lamAbs) *
          (τ - tau2_ads ℓ k lamAbs) ^ 2 := by
      linear_combination lamHat1_ads ℓ k lamAbs * hp2 τ - lamHat2_ads ℓ k lamAbs * hp1 τ
    rw [A1_ads_apply, B1_ads_apply]; field_simp [hldiff]; linarith
  have hS2 : ∀ τ : ℝ, S2_ads ℓ k lamAbs τ = A2_ads ℓ k lamAbs * (τ - tau1_ads ℓ k lamAbs) ^ 2 +
      B2_ads ℓ k lamAbs * (τ - tau2_ads ℓ k lamAbs) ^ 2 := fun τ ↦ by
    have hlin : (lamHat1_ads ℓ k lamAbs - lamHat2_ads ℓ k lamAbs) * S2_ads ℓ k lamAbs τ =
        (lamHat1_ads ℓ k lamAbs - 1) * (τ - tau1_ads ℓ k lamAbs) ^ 2 +
        (1 - lamHat2_ads ℓ k lamAbs) * (τ - tau2_ads ℓ k lamAbs) ^ 2 := by
      linear_combination hp1 τ - hp2 τ
    rw [A2_ads_apply, B2_ads_apply]; field_simp [hldiff]; linarith
  have hX16 : 0 < X + 16 * k := by linarith
  have hA1eq : A1_ads ℓ k lamAbs = (2 * R - 3 * X) * (X + R - 8 * k) / (2 * R * (X + 16 * k)) := by
    rw [A1_ads_apply, lamHat1_ads_apply, lamHat2_ads_apply]
    change ((3 * X - 2 * R) / (X + 16 * k) -
      (3 * X + 2 * R) / (X + 16 * k) * ((3 * X - 2 * R) / (X + 16 * k))) /
      ((3 * X + 2 * R) / (X + 16 * k) - (3 * X - 2 * R) / (X + 16 * k)) = _
    field_simp [hX16.ne', hRpos.ne']; ring
  have hB1eq : B1_ads ℓ k lamAbs = -((3 * X + 2 * R) * (8 * k + R - X) / (2 * R * (X + 16 * k))) :=
    by
    rw [B1_ads_apply, lamHat1_ads_apply, lamHat2_ads_apply]
    change ((3 * X + 2 * R) / (X + 16 * k) * ((3 * X - 2 * R) / (X + 16 * k)) -
      (3 * X + 2 * R) / (X + 16 * k)) /
      ((3 * X + 2 * R) / (X + 16 * k) - (3 * X - 2 * R) / (X + 16 * k)) = _
    field_simp [hX16.ne', hRpos.ne']; ring
  have hA2eq : A2_ads ℓ k lamAbs = (X + R - 8 * k) / (2 * R) := by
    rw [A2_ads_apply, lamHat1_ads_apply, lamHat2_ads_apply]
    change ((3 * X + 2 * R) / (X + 16 * k) - 1) /
      ((3 * X + 2 * R) / (X + 16 * k) - (3 * X - 2 * R) / (X + 16 * k)) = _
    field_simp [hX16.ne', hRpos.ne']; ring
  have hB2eq : B2_ads ℓ k lamAbs = (8 * k + R - X) / (2 * R) := by
    rw [B2_ads_apply, lamHat1_ads_apply, lamHat2_ads_apply]
    change (1 - (3 * X - 2 * R) / (X + 16 * k)) /
      ((3 * X + 2 * R) / (X + 16 * k) - (3 * X - 2 * R) / (X + 16 * k)) = _
    field_simp [hX16.ne', hRpos.ne']; ring
  refine ⟨hp1, hp2, hS1, hS2, hA1eq, hB1eq, hA2eq, hB2eq, ?_, ?_, ?_, ?_⟩
  · rw [hA1eq]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  · rw [hB1eq]
    exact neg_neg_of_pos (div_pos (mul_pos (by linarith) (by linarith)) (by positivity))
  · rw [hA2eq]; exact div_pos (by linarith) (by positivity)
  · rw [hB2eq]; exact div_pos (by linarith) (by positivity)

/-- Möbius transformation properties `(1104)-(1109)`: `S₁, S₂` in `t`, `t(r_A) = -b̃`,
`t(r_B) = b̃`, and `t(r) ∈ (-b̃, b̃)` on `(r_A, r_B)`. -/
theorem mobius_t_properties {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    0 < aTilde_ads ℓ k lamAbs ∧ 0 < bTilde_ads ℓ k lamAbs ∧
      t_ads ℓ k lamAbs (r_A_ads ℓ k lamAbs) = -bTilde_ads ℓ k lamAbs ∧
      t_ads ℓ k lamAbs (r_B_ads ℓ k lamAbs) = bTilde_ads ℓ k lamAbs ∧
      t_ads ℓ k lamAbs (r_A_ads ℓ k lamAbs) + t_ads ℓ k lamAbs (r_B_ads ℓ k lamAbs) = 0 ∧
      (∀ r : ℝ, r ≠ tau1_ads ℓ k lamAbs →
        S1_ads ℓ k lamAbs r = (tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs) ^ 2 *
          (A1_ads ℓ k lamAbs + B1_ads ℓ k lamAbs * t_ads ℓ k lamAbs r ^ 2) /
          (t_ads ℓ k lamAbs r - 1) ^ 2 ∧
        S2_ads ℓ k lamAbs r = (tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs) ^ 2 *
          (A2_ads ℓ k lamAbs + B2_ads ℓ k lamAbs * t_ads ℓ k lamAbs r ^ 2) /
          (t_ads ℓ k lamAbs r - 1) ^ 2) ∧
      (∀ r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs),
        t_ads ℓ k lamAbs r ∈ Set.Ioo (-bTilde_ads ℓ k lamAbs) (bTilde_ads ℓ k lamAbs)) := by
  obtain ⟨_, _, _, _, _, _, ht1neg, ht2pos, _⟩ := lawden_roots_and_poles hℓ hk hlam hb1
  obtain ⟨_, _, hS1, hS2, _, _, _, _, hA1, hB1, hA2, hB2⟩ :=
    lawden_decomp_and_signs hℓ hk hlam hb1
  obtain ⟨hrA, hrmin1, hrmin2⟩ := r_A_pos_lt_r_min_lt_r_B hℓ hk hlam hb1
  have hrAB : r_A_ads ℓ k lamAbs < r_B_ads ℓ k lamAbs := hrmin1.trans hrmin2
  have haT : 0 < aTilde_ads ℓ k lamAbs := by rw [aTilde_ads_apply]; positivity
  have hbT : 0 < bTilde_ads ℓ k lamAbs := by
    rw [bTilde_ads_apply]; exact Real.sqrt_pos.mpr (div_pos hA1 (abs_pos.mpr hB1.ne))
  have hbT2 : bTilde_ads ℓ k lamAbs ^ 2 = A1_ads ℓ k lamAbs / (-B1_ads ℓ k lamAbs) := by
    rw [bTilde_ads_apply, abs_of_neg hB1, Real.sq_sqrt (div_nonneg hA1.le (by linarith))]
  have htdiff : tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs ≠ 0 := by linarith
  have hS_in_t : ∀ r : ℝ, r ≠ tau1_ads ℓ k lamAbs →
      S1_ads ℓ k lamAbs r = (tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs) ^ 2 *
        (A1_ads ℓ k lamAbs + B1_ads ℓ k lamAbs * t_ads ℓ k lamAbs r ^ 2) /
        (t_ads ℓ k lamAbs r - 1) ^ 2 ∧
      S2_ads ℓ k lamAbs r = (tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs) ^ 2 *
        (A2_ads ℓ k lamAbs + B2_ads ℓ k lamAbs * t_ads ℓ k lamAbs r ^ 2) /
        (t_ads ℓ k lamAbs r - 1) ^ 2 := fun r hr ↦ by
    have hrt : r - tau1_ads ℓ k lamAbs ≠ 0 := sub_ne_zero.mpr hr
    have ht1 : t_ads ℓ k lamAbs r - 1 =
        -(tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs) / (r - tau1_ads ℓ k lamAbs) := by
      rw [t_ads_apply]; field_simp [hrt]; ring
    rw [hS1, hS2, ht1, t_ads_apply]
    constructor <;> field_simp [hrt, htdiff]
  have hmono : ∀ u v : ℝ, tau1_ads ℓ k lamAbs < u → u < v →
      t_ads ℓ k lamAbs u < t_ads ℓ k lamAbs v := fun u v hu huv ↦ by
    rw [t_ads_apply, t_ads_apply, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [show 0 < tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs by linarith]
  have ht_sq_root : ∀ r : ℝ, r ≠ tau1_ads ℓ k lamAbs → S1_ads ℓ k lamAbs r = 0 →
      t_ads ℓ k lamAbs r ^ 2 = bTilde_ads ℓ k lamAbs ^ 2 := fun r hr h0 ↦ by
    have hS := (hS_in_t r hr).1; rw [h0] at hS
    have ht1ne : t_ads ℓ k lamAbs r - 1 ≠ 0 := by
      rw [t_ads_apply]; intro h; apply htdiff; field_simp [sub_ne_zero.mpr hr] at h; linarith
    have hnum : A1_ads ℓ k lamAbs + B1_ads ℓ k lamAbs * t_ads ℓ k lamAbs r ^ 2 = 0 := by
      have := (div_eq_zero_iff.mp hS.symm).resolve_right (pow_ne_zero 2 ht1ne)
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 htdiff)
    rw [hbT2, eq_div_iff (neg_ne_zero.mpr hB1.ne)]; linarith
  have htA2 := ht_sq_root _ (ne_of_gt (ht1neg.trans hrA)) (by rw [S1_ads_eq_mul]; ring)
  have htB2 := ht_sq_root _ (ne_of_gt (ht1neg.trans (hrA.trans hrAB))) (by rw [S1_ads_eq_mul]; ring)
  have htAB := hmono _ _ (ht1neg.trans hrA) hrAB
  have htA_eq : t_ads ℓ k lamAbs (r_A_ads ℓ k lamAbs) = -bTilde_ads ℓ k lamAbs := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp htA2 with h | h
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp htB2 with h' | h' <;> linarith
    · exact h
  have htB_eq : t_ads ℓ k lamAbs (r_B_ads ℓ k lamAbs) = bTilde_ads ℓ k lamAbs := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp htB2 with h | h
    · exact h
    · linarith
  refine ⟨haT, hbT, htA_eq, htB_eq, by linarith, hS_in_t, fun r hr ↦ ?_⟩
  exact ⟨htA_eq ▸ hmono _ _ (ht1neg.trans hrA) hr.1,
    htB_eq ▸ hmono _ _ (ht1neg.trans (hrA.trans hr.1)) hr.2⟩

/-- Erratum for the Lawden partial-fraction identity: the printed decomposition omits `t` in the
numerator of the second term; the repaired identity holds identically and yields the exact
three-term decomposition. -/
theorem erratum_ads_1122_and_repaired {τ₁ τ₂ t : ℝ} (hτ₁ : τ₁ ≠ 0) (hdiff : τ₂ - τ₁ ≠ 0)
    (hden : τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2 ≠ 0) :
    (t - 1) / (τ₁ * t - τ₂) =
        (τ₂ - τ₁ * t ^ 2) / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2) -
          (τ₂ - τ₁) * t / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2) ∧
      (t ≠ 1 → (t - 1) / (τ₁ * t - τ₂) ≠
        (τ₂ - τ₁ * t ^ 2) / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2) -
          (τ₂ - τ₁) / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2)) ∧
      (t - 1) / ((τ₂ - τ₁) * (τ₁ * t - τ₂)) =
        1 / (τ₁ * (τ₂ - τ₁)) + τ₂ / τ₁ ^ 3 * (1 / (t ^ 2 - (τ₂ / τ₁) ^ 2)) +
          1 / τ₁ ^ 2 * (t / (t ^ 2 - (τ₂ / τ₁) ^ 2)) := by
  have h1 : τ₁ * t - τ₂ ≠ 0 := fun h ↦ hden (by linear_combination -(τ₁ * t + τ₂) * h)
  have h2 : t ^ 2 - (τ₂ / τ₁) ^ 2 ≠ 0 := fun h ↦ hden (by
    have : τ₁ ^ 2 * t ^ 2 - τ₂ ^ 2 = 0 := by field_simp [hτ₁] at h; linarith
    linarith)
  have hrep : (t - 1) / (τ₁ * t - τ₂) =
      (τ₂ - τ₁ * t ^ 2) / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2) -
        (τ₂ - τ₁) * t / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2) := by
    rw [← sub_div, div_eq_div_iff h1 hden]; ring
  refine ⟨hrep, fun ht1 heq ↦ ?_, ?_⟩
  · rw [hrep] at heq
    have h0 : (τ₂ - τ₁) * (t - 1) / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2) = 0 := by
      have hsub : ((τ₂ - τ₁ * t ^ 2) / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2) -
          (τ₂ - τ₁) / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2)) -
          ((τ₂ - τ₁ * t ^ 2) / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2) -
          (τ₂ - τ₁) * t / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2)) =
          (τ₂ - τ₁) * (t - 1) / (τ₂ ^ 2 - τ₁ ^ 2 * t ^ 2) := by ring
      linarith
    exact div_ne_zero (mul_ne_zero hdiff (sub_ne_zero.mpr ht1)) hden h0
  · have hden' : τ₁ ^ 2 * t ^ 2 - τ₂ ^ 2 ≠ 0 := fun h ↦ hden (by linarith)
    have h1' : t * τ₁ - τ₂ ≠ 0 := by rwa [mul_comm]
    have hden'' : t ^ 2 * τ₁ ^ 2 - τ₂ ^ 2 ≠ 0 := by rw [mul_comm]; exact hden'
    have h2eq : t ^ 2 - (τ₂ / τ₁) ^ 2 = (τ₁ ^ 2 * t ^ 2 - τ₂ ^ 2) / τ₁ ^ 2 := by
      rw [div_pow, sub_div' (pow_ne_zero 2 hτ₁)]; ring
    have hdiv : ∀ a : ℝ, a / ((τ₁ ^ 2 * t ^ 2 - τ₂ ^ 2) / τ₁ ^ 2) =
        a * τ₁ ^ 2 / (τ₁ ^ 2 * t ^ 2 - τ₂ ^ 2) := fun a ↦ by rw [div_div_eq_mul_div]
    rw [h2eq, hdiv, hdiv]
    field_simp [hτ₁, hdiff, h1, h1', hden', hden'']; ring

/-- Exact pole ratio `τ₂ / τ₁ = -(R - 8 k)/(R + 8 k)` and closed forms for `γ`, `b̃²`, `ã²`,
`γ - b̃²`, and `ã² + γ`. -/
theorem lawden_gamma_btilde_exact {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    let X := lamAbs * A_turn_ads ℓ k lamAbs ^ 3
    let R := R_lawden_ads ℓ k lamAbs
    tau2_ads ℓ k lamAbs / tau1_ads ℓ k lamAbs = -((R - 8 * k) / (R + 8 * k)) ∧
      gamma_ads ℓ k lamAbs = (R - 8 * k) ^ 2 / (R + 8 * k) ^ 2 ∧
      gamma_ads ℓ k lamAbs = (16 * k * R - 2 * X ^ 2 - 128 * k ^ 2) ^ 2 / (4 * X ^ 4) ∧
      bTilde_ads ℓ k lamAbs ^ 2 = (X + 8 * k - R) / (X + 8 * k + R) ∧
      aTilde_ads ℓ k lamAbs ^ 2 = (X + R - 8 * k) / (8 * k + R - X) ∧
      gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2 =
        4 * X * (X - 8 * k) * R / ((X + 8 * k + R) * (R + 8 * k) ^ 2) ∧
      aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs =
        4 * X * (X + 8 * k) * R / ((8 * k + R - X) * (R + 8 * k) ^ 2) ∧
      bTilde_ads ℓ k lamAbs ^ 2 < gamma_ads ℓ k lamAbs := by
  intro X R
  obtain ⟨hA, hlow, hup, hRpos, hR2, hXR, _, hRX8, hR2X8⟩ :=
    lawden_basic_bounds hℓ hk hlam hb1
  obtain ⟨_, _, _, _, hA1eq, hB1eq, hA2eq, hB2eq, hA1, hB1, hA2, hB2⟩ :=
    lawden_decomp_and_signs hℓ hk hlam hb1
  have hXpos : 0 < X := by linarith
  have hX16 : 0 < X + 16 * k := by linarith
  have hR8 : 0 < R + 8 * k := by linarith
  have hX8R : 0 < X + 8 * k + R := by linarith
  have h8RX : 0 < 8 * k + R - X := by linarith
  have hrat : tau2_ads ℓ k lamAbs / tau1_ads ℓ k lamAbs = -((R - 8 * k) / (R + 8 * k)) := by
    rw [tau2_ads_apply, tau1_ads_apply]
    change (-(A_turn_ads ℓ k lamAbs * (2 * X - R + 8 * k)) / (4 * (X - R - 8 * k))) /
      (-(A_turn_ads ℓ k lamAbs * (2 * X + R + 8 * k)) / (4 * (X + R - 8 * k))) =
      -((R - 8 * k) / (R + 8 * k))
    have hn : (2 * X - R + 8 * k) * (X + R - 8 * k) = (X + 16 * k) * (R - 8 * k) := by
      linear_combination -hR2
    have hd : (2 * X + R + 8 * k) * (X - R - 8 * k) = -((X + 16 * k) * (R + 8 * k)) := by
      linear_combination -hR2
    calc (-(A_turn_ads ℓ k lamAbs * (2 * X - R + 8 * k)) / (4 * (X - R - 8 * k))) /
          (-(A_turn_ads ℓ k lamAbs * (2 * X + R + 8 * k)) / (4 * (X + R - 8 * k)))
        = ((2 * X - R + 8 * k) * (X + R - 8 * k)) / ((2 * X + R + 8 * k) * (X - R - 8 * k)) := by
            field_simp [hA.ne', (by linarith : X - R - 8 * k ≠ 0),
              (by linarith : X + R - 8 * k ≠ 0), (by linarith : 2 * X + R + 8 * k ≠ 0)]
      _ = ((X + 16 * k) * (R - 8 * k)) / (-((X + 16 * k) * (R + 8 * k))) := by rw [hn, hd]
      _ = -((R - 8 * k) / (R + 8 * k)) := by field_simp [hX16.ne', hR8.ne']
  have hgam1 : gamma_ads ℓ k lamAbs = (R - 8 * k) ^ 2 / (R + 8 * k) ^ 2 := by
    rw [gamma_ads_apply, hrat, neg_sq, div_pow]
  have hgam2 : gamma_ads ℓ k lamAbs = (16 * k * R - 2 * X ^ 2 - 128 * k ^ 2) ^ 2 / (4 * X ^ 4) := by
    rw [hgam1]
    have hinner : (R - 8 * k) / (R + 8 * k) = -(16 * k * R - 2 * X ^ 2 - 128 * k ^ 2) / (2 * X ^ 2)
        := by
      rw [div_eq_div_iff hR8.ne' (by positivity : (2 * X ^ 2 : ℝ) ≠ 0)]
      linear_combination 16 * k * hR2
    calc (R - 8 * k) ^ 2 / (R + 8 * k) ^ 2 = ((R - 8 * k) / (R + 8 * k)) ^ 2 := by rw [div_pow]
      _ = (-(16 * k * R - 2 * X ^ 2 - 128 * k ^ 2) / (2 * X ^ 2)) ^ 2 := by rw [hinner]
      _ = (16 * k * R - 2 * X ^ 2 - 128 * k ^ 2) ^ 2 / (4 * X ^ 4) := by
            rw [div_pow, neg_sq, show (2 * X ^ 2) ^ 2 = 4 * X ^ 4 by ring]
  have hbT2 : bTilde_ads ℓ k lamAbs ^ 2 = (X + 8 * k - R) / (X + 8 * k + R) := by
    rw [bTilde_ads_apply, abs_of_neg hB1, Real.sq_sqrt (div_nonneg hA1.le (by linarith)),
      hA1eq, hB1eq]
    have hn : (2 * R - 3 * X) * (X + R - 8 * k) = (X + 16 * k) * (X + 8 * k - R) := by
      linear_combination 2 * hR2
    have hd : (3 * X + 2 * R) * (8 * k + R - X) = (X + 16 * k) * (X + 8 * k + R) := by
      linear_combination 2 * hR2
    dsimp only [X, R] at hn hd hRpos hX16 hX8R ⊢
    rw [hn, hd]; field_simp [hRpos.ne', hX16.ne', hX8R.ne']
  have haT2 : aTilde_ads ℓ k lamAbs ^ 2 = (X + R - 8 * k) / (8 * k + R - X) := by
    rw [aTilde_ads_apply, Real.sq_sqrt (div_nonneg hA2.le hB2.le), hA2eq, hB2eq]
    dsimp only [X, R] at hRpos h8RX ⊢
    field_simp [hRpos.ne', h8RX.ne']
  have hgb : gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2 =
      4 * X * (X - 8 * k) * R / ((X + 8 * k + R) * (R + 8 * k) ^ 2) := by
    rw [hgam1, hbT2]; field_simp [hR8.ne', hX8R.ne']; linear_combination 2 * R * hR2
  have hag : aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs =
      4 * X * (X + 8 * k) * R / ((8 * k + R - X) * (R + 8 * k) ^ 2) := by
    rw [haT2, hgam1]; field_simp [hR8.ne', h8RX.ne']; linear_combination 2 * R * hR2
  have hgb_pos : 0 < gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2 := by
    rw [hgb]; exact div_pos (mul_pos (mul_pos (by positivity) (by linarith)) hRpos) (by positivity)
  exact ⟨hrat, hgam1, hgam2, hbT2, haT2, hgb, hag, by linarith⟩

/-- Erratum `(1156)`: printed `4 Q₁ R / (Q₂² Q₃² Q₄ Q₅)` strictly exceeds `1`, whereas true
`γ - b̃²` satisfies `0 < γ - b̃² < 1`, refuting `(1156)` for every valid AdS parameter triple. -/
theorem erratum_ads_1156 {ℓ k lamAbs : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    let X := lamAbs * A_turn_ads ℓ k lamAbs ^ 3
    let R := R_lawden_ads ℓ k lamAbs
    let Q1 := X ^ 5 + 56 * k * X ^ 4 + 1280 * k ^ 2 * X ^ 3 + 16384 * k ^ 3 * X ^ 2 +
      131072 * k ^ 4 * X + 524288 * k ^ 5
    let Q2 := X + R - 8 * k
    let Q3 := 2 * X - R + 8 * k
    let Q4 := 3 * X + 2 * R
    let Q5 := 8 * k + R - X
    gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2 < 1 ∧
      1 < 4 * Q1 * R / (Q2 ^ 2 * Q3 ^ 2 * Q4 * Q5) ∧
      gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2 ≠
        4 * Q1 * R / (Q2 ^ 2 * Q3 ^ 2 * Q4 * Q5) := by
  intro X R Q1 Q2 Q3 Q4 Q5
  obtain ⟨_, hlow, hup, hRpos, hR2, hXR, _, hRX8, hR2X8⟩ := lawden_basic_bounds hℓ hk hlam hb1
  obtain ⟨_, hgam1, _, _, _, _, _, _⟩ := lawden_gamma_btilde_exact hℓ hk hlam hb1
  have hXpos : 0 < X := by linarith
  have hlt1 : gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2 < 1 := by
    have hgam_lt : gamma_ads ℓ k lamAbs < 1 := by
      rw [hgam1, div_lt_one (pow_pos (by linarith : 0 < R + 8 * k) 2)]
      nlinarith only [hk, hRpos]
    nlinarith only [hgam_lt, sq_nonneg (bTilde_ads ℓ k lamAbs)]
  have hden_eq : Q2 ^ 2 * Q3 ^ 2 * Q4 * Q5 =
      (X + 16 * k) ^ 3 * (R - 8 * k) ^ 2 * (X + 8 * k + R) := by
    have h23 : Q2 * Q3 = (X + 16 * k) * (R - 8 * k) := by
      dsimp only [Q2, Q3]; linear_combination -hR2
    have h45 : Q4 * Q5 = (X + 16 * k) * (X + 8 * k + R) := by
      dsimp only [Q4, Q5]; linear_combination 2 * hR2
    calc Q2 ^ 2 * Q3 ^ 2 * Q4 * Q5 = (Q2 * Q3) ^ 2 * (Q4 * Q5) := by ring
      _ = ((X + 16 * k) * (R - 8 * k)) ^ 2 * ((X + 16 * k) * (X + 8 * k + R)) := by rw [h23, h45]
      _ = (X + 16 * k) ^ 3 * (R - 8 * k) ^ 2 * (X + 8 * k + R) := by ring
  have hR_gt : X + 4 * k < R := by
    have hsq : (X + 4 * k) ^ 2 < R ^ 2 := by rw [hR2]; nlinarith only [sq_nonneg (X - 4 * k), hk]
    nlinarith only [hsq, hRpos, hXpos, hk]
  have hR8_pos : 0 < R - 8 * k := by linarith only [hlow, hXR]
  have hX16_3 : 0 < (X + 16 * k) ^ 3 := pow_pos (by linarith only [hXpos, hk]) 3
  have hden_pos : 0 < Q2 ^ 2 * Q3 ^ 2 * Q4 * Q5 := by
    rw [hden_eq]
    exact mul_pos (mul_pos hX16_3 (pow_pos hR8_pos 2)) (by linarith only [hXpos, hk, hRpos])
  have hden_lt : Q2 ^ 2 * Q3 ^ 2 * Q4 * Q5 < 2 * X ^ 2 * (X + 16 * k) ^ 3 * (X + 8 * k) := by
    rw [hden_eq]
    have hR8_lt : (R - 8 * k) ^ 2 < X ^ 2 := by nlinarith only [hR8_pos, hRX8]
    have h4 : (R - 8 * k) ^ 2 * (X + 8 * k + R) < X ^ 2 * (2 * (X + 8 * k)) :=
      mul_lt_mul'' hR8_lt (by linarith only [hRX8]) (sq_nonneg _)
        (by linarith only [hXpos, hk, hRpos])
    have h5 := mul_lt_mul_of_pos_left h4 hX16_3
    linarith only [h5, show (X + 16 * k) ^ 3 * (X ^ 2 * (2 * (X + 8 * k))) =
      2 * X ^ 2 * (X + 16 * k) ^ 3 * (X + 8 * k) by ring,
      show (X + 16 * k) ^ 3 * ((R - 8 * k) ^ 2 * (X + 8 * k + R)) =
        (X + 16 * k) ^ 3 * (R - 8 * k) ^ 2 * (X + 8 * k + R) by ring]
  have hnum_gt : 2 * X ^ 2 * (X + 16 * k) ^ 3 * (X + 8 * k) < 4 * Q1 * R := by
    have hQ1pos : 0 < Q1 := by
      have t5 : 0 < X ^ 5 := pow_pos hXpos 5
      have t4 : 0 < k * X ^ 4 := mul_pos hk (pow_pos hXpos 4)
      have t3 : 0 < k ^ 2 * X ^ 3 := mul_pos (pow_pos hk 2) (pow_pos hXpos 3)
      have t2 : 0 < k ^ 3 * X ^ 2 := mul_pos (pow_pos hk 3) (pow_pos hXpos 2)
      have t1 : 0 < k ^ 4 * X := mul_pos (pow_pos hk 4) hXpos
      have t0 : 0 < k ^ 5 := pow_pos hk 5
      dsimp only [Q1]; linarith only [t5, t4, t3, t2, t1, t0]
    have h1 : 4 * Q1 * (X + 4 * k) < 4 * Q1 * R :=
      mul_lt_mul_of_pos_left hR_gt (mul_pos (by norm_num) hQ1pos)
    have hpoly : 4 * Q1 * (X + 4 * k) - 2 * X ^ 2 * (X + 16 * k) ^ 3 * (X + 8 * k) =
        2 * (X ^ 6 + 64 * (k * X ^ 5) + 1856 * (k ^ 2 * X ^ 4) + 32768 * (k ^ 3 * X ^ 3) +
          360448 * (k ^ 4 * X ^ 2) + 2097152 * (k ^ 5 * X) + 4194304 * k ^ 6) := by
      dsimp only [Q1]; ring
    have h2 : 0 < 4 * Q1 * (X + 4 * k) - 2 * X ^ 2 * (X + 16 * k) ^ 3 * (X + 8 * k) := by
      have s6 : 0 < X ^ 6 := pow_pos hXpos 6
      have s5 : 0 < k * X ^ 5 := mul_pos hk (pow_pos hXpos 5)
      have s4 : 0 < k ^ 2 * X ^ 4 := mul_pos (pow_pos hk 2) (pow_pos hXpos 4)
      have s3 : 0 < k ^ 3 * X ^ 3 := mul_pos (pow_pos hk 3) (pow_pos hXpos 3)
      have s2 : 0 < k ^ 4 * X ^ 2 := mul_pos (pow_pos hk 4) (pow_pos hXpos 2)
      have s1 : 0 < k ^ 5 * X := mul_pos (pow_pos hk 5) hXpos
      have s0 : 0 < k ^ 6 := pow_pos hk 6
      rw [hpoly]; linarith only [s6, s5, s4, s3, s2, s1, s0]
    linarith only [h1, h2]
  have hgt1 : 1 < 4 * Q1 * R / (Q2 ^ 2 * Q3 ^ 2 * Q4 * Q5) :=
    (one_lt_div hden_pos).mpr (hden_lt.trans hnum_gt)
  exact ⟨hlt1, hgt1, by linarith only [hlt1, hgt1]⟩

/-- Exact arctangent argument identity `(1152)` (repaired) and universal refutation of the printed
`(1152)`/`(1216)` prefactor on `(r_A, r_B)`. -/
theorem ads_Psi_sq_eq_and_erratum_1152 {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    let X := lamAbs * A_turn_ads ℓ k lamAbs ^ 3
    (aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) *
        (bTilde_ads ℓ k lamAbs ^ 2 - t_ads ℓ k lamAbs r ^ 2) /
        ((gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
          (t_ads ℓ k lamAbs r ^ 2 + aTilde_ads ℓ k lamAbs ^ 2)) =
        (X + 8 * k) / (X - 8 * k) * (S1_ads ℓ k lamAbs r / S2_ads ℓ k lamAbs r) ∧
      √((aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) *
          (bTilde_ads ℓ k lamAbs ^ 2 - t_ads ℓ k lamAbs r ^ 2) /
          ((gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
            (t_ads ℓ k lamAbs r ^ 2 + aTilde_ads ℓ k lamAbs ^ 2))) = Psi_ads ℓ k lamAbs r ∧
      (X + 8 * k) / (X - 8 * k) * (S1_ads ℓ k lamAbs r / S2_ads ℓ k lamAbs r) ≠
        (X ^ 2 - 8 * k * X + 128 * k ^ 2) / (X ^ 2 + 8 * k * X + 128 * k ^ 2) *
          (S1_ads ℓ k lamAbs r / S2_ads ℓ k lamAbs r) := by
  intro X
  obtain ⟨_, hlow, _, hRpos, hR2, hXR, _, _, _⟩ := lawden_basic_bounds hℓ hk hlam hb1
  obtain ⟨_, _, _, _, _, _, ht1neg, ht2pos, _⟩ := lawden_roots_and_poles hℓ hk hlam hb1
  obtain ⟨_, _, _, _, _, hB1eq, _, hB2eq, hA1, hB1, hA2, hB2⟩ :=
    lawden_decomp_and_signs hℓ hk hlam hb1
  obtain ⟨haT, hbT, _, _, _, hS_in_t, _⟩ := mobius_t_properties hℓ hk hlam hb1
  obtain ⟨_, _, _, _, _, hgb, hag, _⟩ := lawden_gamma_btilde_exact hℓ hk hlam hb1
  obtain ⟨hrA, _, _⟩ := r_A_pos_lt_r_min_lt_r_B hℓ hk hlam hb1
  set R := R_lawden_ads ℓ k lamAbs
  have hXpos : 0 < X := by linarith only [hk, hlow]
  have hrt1 : r - tau1_ads ℓ k lamAbs ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (ht1neg.trans (hrA.trans hr.1)))
  obtain ⟨hS1t, hS2t⟩ := hS_in_t r (ne_of_gt (ht1neg.trans (hrA.trans hr.1)))
  have htdiff : tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (ht1neg.trans ht2pos))
  have ht1ne : t_ads ℓ k lamAbs r - 1 ≠ 0 := by
    rw [t_ads_apply]; intro h
    have h0 : r - tau2_ads ℓ k lamAbs = r - tau1_ads ℓ k lamAbs := by
      have := (div_eq_one_iff_eq hrt1).mp (sub_eq_zero.mp h); exact this
    exact htdiff (by linarith only [h0])
  have hS1pos : 0 < S1_ads ℓ k lamAbs r := by
    rw [S1_ads_eq_mul]; exact mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)
  have hS2pos : 0 < S2_ads ℓ k lamAbs r := by
    rw [S2_ads_eq_add_sq]
    have hb0 : 0 < b_ads ℓ k lamAbs := by
      rw [b_ads_apply]; have hA := A_turn_ads_pos hℓ hlam (k := k); positivity
    positivity
  have hSrat : (bTilde_ads ℓ k lamAbs ^ 2 - t_ads ℓ k lamAbs r ^ 2) /
      (t_ads ℓ k lamAbs r ^ 2 + aTilde_ads ℓ k lamAbs ^ 2) =
      B2_ads ℓ k lamAbs / (-B1_ads ℓ k lamAbs) * (S1_ads ℓ k lamAbs r / S2_ads ℓ k lamAbs r) := by
    have hB1ne : B1_ads ℓ k lamAbs ≠ 0 := hB1.ne
    have hB2ne : B2_ads ℓ k lamAbs ≠ 0 := hB2.ne'
    have hA1f : A1_ads ℓ k lamAbs + B1_ads ℓ k lamAbs * t_ads ℓ k lamAbs r ^ 2 =
        (-B1_ads ℓ k lamAbs) * (bTilde_ads ℓ k lamAbs ^ 2 - t_ads ℓ k lamAbs r ^ 2) := by
      rw [bTilde_ads_apply, abs_of_neg hB1,
        Real.sq_sqrt (div_nonneg hA1.le (by linarith only [hB1]))]
      field_simp; ring
    have hA2f : A2_ads ℓ k lamAbs + B2_ads ℓ k lamAbs * t_ads ℓ k lamAbs r ^ 2 =
        B2_ads ℓ k lamAbs * (t_ads ℓ k lamAbs r ^ 2 + aTilde_ads ℓ k lamAbs ^ 2) := by
      rw [aTilde_ads_apply, Real.sq_sqrt (div_nonneg hA2.le hB2.le)]
      field_simp; ring
    rw [hS1t, hS2t, hA1f, hA2f]
    have hta : t_ads ℓ k lamAbs r ^ 2 + aTilde_ads ℓ k lamAbs ^ 2 ≠ 0 := by positivity
    field_simp
  have hpref : (aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) /
      (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
      (B2_ads ℓ k lamAbs / (-B1_ads ℓ k lamAbs)) = (X + 8 * k) / (X - 8 * k) := by
    rw [hag, hgb, hB1eq, hB2eq]
    have h1 : (3 * X + 2 * R) * (8 * k + R - X) = (X + 16 * k) * (X + 8 * k + R) := by
      linear_combination 2 * hR2
    have hX8ne : X - 8 * k ≠ 0 := (sub_pos.mpr hlow).ne'
    have h8RXne : 8 * k + R - X ≠ 0 := (by linarith only [hk, hXR] : 0 < 8 * k + R - X).ne'
    have hX8Rne : X + 8 * k + R ≠ 0 := (by linarith only [hXpos, hk, hRpos] : 0 < X + 8 * k + R).ne'
    have hR8ne : R + 8 * k ≠ 0 := (by linarith only [hk, hRpos] : 0 < R + 8 * k).ne'
    have hX16ne : X + 16 * k ≠ 0 := (by linarith only [hXpos, hk] : 0 < X + 16 * k).ne'
    dsimp only [X, R] at h1 hX8ne h8RXne hX8Rne hR8ne hX16ne hRpos hXpos ⊢
    rw [h1]
    field_simp [hX8ne, h8RXne, hX8Rne, hR8ne, hX16ne, hRpos.ne', hXpos.ne']
  have hmain : (aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) *
      (bTilde_ads ℓ k lamAbs ^ 2 - t_ads ℓ k lamAbs r ^ 2) /
      ((gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
        (t_ads ℓ k lamAbs r ^ 2 + aTilde_ads ℓ k lamAbs ^ 2)) =
      (X + 8 * k) / (X - 8 * k) * (S1_ads ℓ k lamAbs r / S2_ads ℓ k lamAbs r) := by
    calc (aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) *
          (bTilde_ads ℓ k lamAbs ^ 2 - t_ads ℓ k lamAbs r ^ 2) /
          ((gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
            (t_ads ℓ k lamAbs r ^ 2 + aTilde_ads ℓ k lamAbs ^ 2))
        = (aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) /
            (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
            ((bTilde_ads ℓ k lamAbs ^ 2 - t_ads ℓ k lamAbs r ^ 2) /
              (t_ads ℓ k lamAbs r ^ 2 + aTilde_ads ℓ k lamAbs ^ 2)) := by rw [mul_div_mul_comm]
      _ = (aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) /
            (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
            (B2_ads ℓ k lamAbs / (-B1_ads ℓ k lamAbs)) *
            (S1_ads ℓ k lamAbs r / S2_ads ℓ k lamAbs r) := by rw [hSrat]; ring
      _ = (X + 8 * k) / (X - 8 * k) * (S1_ads ℓ k lamAbs r / S2_ads ℓ k lamAbs r) := by rw [hpref]
  refine ⟨hmain, by rw [hmain, Psi_ads_apply], fun heq ↦ ?_⟩
  have h1 : (X + 8 * k) / (X - 8 * k) =
      (X ^ 2 - 8 * k * X + 128 * k ^ 2) / (X ^ 2 + 8 * k * X + 128 * k ^ 2) :=
    mul_right_cancel₀ (div_pos hS1pos hS2pos).ne' heq
  have hgt : 1 < (X + 8 * k) / (X - 8 * k) :=
    (one_lt_div (sub_pos.mpr hlow)).mpr (by linarith only [hk])
  have hlt : (X ^ 2 - 8 * k * X + 128 * k ^ 2) / (X ^ 2 + 8 * k * X + 128 * k ^ 2) < 1 :=
    (div_lt_one (by positivity)).mpr (by nlinarith only [hk, hXpos])
  linarith only [h1, hgt, hlt]

/-! ### Section 3: Closed-Form Phase `ℐ(r)` `(1179)` / Repaired `(1207)` and Derivative -/

/-- Closed-form zero-energy AdS phase `ℐ(r)` (repaired `(1207)` with exact `Ψ_ads`). -/
noncomputable def mathcalI_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  (ℓ / √(2 * lamAbs * |B1_ads ℓ k lamAbs| * B2_ads ℓ k lamAbs)) *
    (TauCeti.Real.legendreF (varphiTilde_ads ℓ k lamAbs r) (kappaTilde_ads ℓ k lamAbs) /
        (tau1_ads ℓ k lamAbs * (tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs) *
          √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2)) -
      tau2_ads ℓ k lamAbs * TauCeti.Real.legendrePi (varphiTilde_ads ℓ k lamAbs r)
        (kappaTilde_ads ℓ k lamAbs) (xiTilde_ads ℓ k lamAbs) /
        (tau1_ads ℓ k lamAbs ^ 3 * (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
          √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2)) -
      Real.arctan (Psi_ads ℓ k lamAbs r) /
        (tau1_ads ℓ k lamAbs ^ 2 *
          √((aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) *
            (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2))))
theorem mathcalI_ads_def : mathcalI_ads = fun ℓ k lamAbs r ↦
    (ℓ / √(2 * lamAbs * |B1_ads ℓ k lamAbs| * B2_ads ℓ k lamAbs)) *
      (TauCeti.Real.legendreF (varphiTilde_ads ℓ k lamAbs r) (kappaTilde_ads ℓ k lamAbs) /
          (tau1_ads ℓ k lamAbs * (tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs) *
            √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2)) -
        tau2_ads ℓ k lamAbs * TauCeti.Real.legendrePi (varphiTilde_ads ℓ k lamAbs r)
          (kappaTilde_ads ℓ k lamAbs) (xiTilde_ads ℓ k lamAbs) /
          (tau1_ads ℓ k lamAbs ^ 3 * (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
            √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2)) -
        Real.arctan (Psi_ads ℓ k lamAbs r) /
          (tau1_ads ℓ k lamAbs ^ 2 *
            √((aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) *
              (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2)))) := by rfl
@[simp, grind =] theorem mathcalI_ads_apply (ℓ k lamAbs r : ℝ) : mathcalI_ads ℓ k lamAbs r =
    (ℓ / √(2 * lamAbs * |B1_ads ℓ k lamAbs| * B2_ads ℓ k lamAbs)) *
      (TauCeti.Real.legendreF (varphiTilde_ads ℓ k lamAbs r) (kappaTilde_ads ℓ k lamAbs) /
          (tau1_ads ℓ k lamAbs * (tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs) *
            √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2)) -
        tau2_ads ℓ k lamAbs * TauCeti.Real.legendrePi (varphiTilde_ads ℓ k lamAbs r)
          (kappaTilde_ads ℓ k lamAbs) (xiTilde_ads ℓ k lamAbs) /
          (tau1_ads ℓ k lamAbs ^ 3 * (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
            √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2)) -
        Real.arctan (Psi_ads ℓ k lamAbs r) /
          (tau1_ads ℓ k lamAbs ^ 2 *
            √((aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) *
              (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2)))) := by rfl

private lemma intervalIntegrable_div_sqrt_sub_right {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ x ∈ Ioo a b, f x = g x / √(b - x)) : IntervalIntegrable f volume a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hi : IntervalIntegrable (fun x : ℝ ↦ C * (b - x) ^ (-1 / 2 : ℝ)) volume a b := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ C * u ^ (-1 / 2 : ℝ)) volume 0 (b - a) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul C
    simpa only [sub_zero, sub_sub_cancel] using (h0.comp_sub_left b).symm
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr <|
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hi).mono' hf.aestronglyMeasurable ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  rw [Real.norm_eq_abs, hfg x hx, abs_div, abs_of_pos (Real.sqrt_pos.mpr hbx), div_eq_mul_inv,
    Real.sqrt_eq_rpow, ← Real.rpow_neg hbx.le, show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using hC x ⟨hx.1.le, hx.2.le⟩) (Real.rpow_nonneg hbx.le _)

private lemma hasDerivAt_of_eq_integral_right {a b t : ℝ} (ht : t ∈ Ioo a b) {f F : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioo a b))
    (hf_int : ∀ u ∈ Ioo a b, IntervalIntegrable f volume u b)
    (hF : ∀ u ∈ Ioo a b, F u = ∫ s in u..b, f s) : HasDerivAt F (-f t) t := by
  set c := (t + b) / 2
  have htc : t < c := by dsimp only [c]; linarith [ht.2]
  have hcb : c < b := by dsimp only [c]; linarith [ht.2]
  have hcm : c ∈ Ioo a b := ⟨ht.1.trans htc, hcb⟩
  have hsub : ∀ u ∈ Ioo a c, F u = (∫ s in c..b, f s) - ∫ s in c..u, f s := fun u hu ↦ by
    have huab : u ∈ Ioo a b := ⟨hu.1, hu.2.trans hcb⟩
    have huc : IntervalIntegrable f volume u c :=
      (hf_cont.mono (fun x hx ↦ by
        rw [uIcc_of_le hu.2.le] at hx
        exact ⟨hu.1.trans_le hx.1, hx.2.trans_lt hcb⟩)).intervalIntegrable
    rw [hF u huab, ← intervalIntegral.integral_add_adjacent_intervals huc (hf_int c hcm),
      intervalIntegral.integral_symm u c]; ring
  have hd : HasDerivAt (fun u ↦ ∫ s in c..u, f s) (f t) t := by
    have hint : IntervalIntegrable f volume c t :=
      (hf_cont.mono (fun x hx ↦ by
        rw [uIcc_of_ge htc.le] at hx
        exact ⟨ht.1.trans_le hx.1, hx.2.trans_lt hcb⟩)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter f (nhds t) volume :=
      hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hf_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  refine ((hd.const_sub (∫ s in c..b, f s)).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioo_mem_nhds ht.1 htc) fun u hu ↦ hsub u hu)).congr_deriv (by ring)

private lemma hasDerivAt_biquad_integrals {aT bT gam t : ℝ} (haT : 0 < aT)
    (hbg : bT ^ 2 < gam) (ht : t ∈ Ioo (-bT) bT) :
    HasDerivAt (fun u ↦ ∫ s in u..bT, 1 / √((aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2)))
        (-(1 / √((aT ^ 2 + t ^ 2) * (bT ^ 2 - t ^ 2)))) t ∧
      HasDerivAt (fun u ↦ ∫ s in u..bT,
          1 / ((s ^ 2 - gam) * √((aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2))))
        (-(1 / ((t ^ 2 - gam) * √((aT ^ 2 + t ^ 2) * (bT ^ 2 - t ^ 2))))) t ∧
      HasDerivAt (fun u ↦ ∫ s in u..bT,
          s / ((s ^ 2 - gam) * √((aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2))))
        (-(t / ((t ^ 2 - gam) * √((aT ^ 2 + t ^ 2) * (bT ^ 2 - t ^ 2))))) t := by
  have hsq_pos : ∀ s ∈ Ioo (-bT) bT, 0 < (aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2) := fun s hs ↦
    mul_pos (by positivity) (by nlinarith only [hs.1, hs.2])
  have hsg_ne : ∀ s ∈ Icc (-bT) bT, s ^ 2 - gam ≠ 0 := fun s hs ↦ by
    have : s ^ 2 ≤ bT ^ 2 := by nlinarith only [hs.1, hs.2]
    linarith only [this, hbg]
  have hden_pos : ∀ u ∈ Ioo (-bT) bT, ∀ s ∈ Icc u bT, 0 < (aT ^ 2 + s ^ 2) * (bT + s) :=
    fun u hu s hs ↦ mul_pos (by positivity) (by linarith only [hu.1, hs.1])
  refine ⟨?_, ?_, ?_⟩
  · refine hasDerivAt_of_eq_integral_right ht ?_ (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
    · exact continuousOn_const.div (by fun_prop) fun s hs ↦ (Real.sqrt_pos.mpr (hsq_pos s hs)).ne'
    · refine intervalIntegrable_div_sqrt_sub_right hu.2 (by fun_prop)
        (g := fun s ↦ 1 / √((aT ^ 2 + s ^ 2) * (bT + s)))
        (continuousOn_const.div (by fun_prop) fun s hs ↦
          (Real.sqrt_pos.mpr (hden_pos u hu s hs)).ne') fun s hs ↦ ?_
      rw [show (aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2) = ((aT ^ 2 + s ^ 2) * (bT + s)) * (bT - s)
        by ring, Real.sqrt_mul (hden_pos u hu s ⟨hs.1.le, hs.2.le⟩).le, div_div]
  · refine hasDerivAt_of_eq_integral_right ht ?_ (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
    · exact continuousOn_const.div (by fun_prop) fun s hs ↦
        mul_ne_zero (hsg_ne s ⟨hs.1.le, hs.2.le⟩) (Real.sqrt_pos.mpr (hsq_pos s hs)).ne'
    · refine intervalIntegrable_div_sqrt_sub_right hu.2 (by fun_prop)
        (g := fun s ↦ 1 / ((s ^ 2 - gam) * √((aT ^ 2 + s ^ 2) * (bT + s))))
        (continuousOn_const.div (by fun_prop) fun s hs ↦
          mul_ne_zero (hsg_ne s ⟨hu.1.le.trans hs.1, hs.2⟩)
            (Real.sqrt_pos.mpr (hden_pos u hu s hs)).ne') fun s hs ↦ ?_
      rw [show (aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2) = ((aT ^ 2 + s ^ 2) * (bT + s)) * (bT - s)
        by ring, Real.sqrt_mul (hden_pos u hu s ⟨hs.1.le, hs.2.le⟩).le, ← mul_assoc, div_div]
  · refine hasDerivAt_of_eq_integral_right ht ?_ (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
    · exact continuousOn_id.div (by fun_prop) fun s hs ↦
        mul_ne_zero (hsg_ne s ⟨hs.1.le, hs.2.le⟩) (Real.sqrt_pos.mpr (hsq_pos s hs)).ne'
    · refine intervalIntegrable_div_sqrt_sub_right hu.2 (by fun_prop)
        (g := fun s ↦ s / ((s ^ 2 - gam) * √((aT ^ 2 + s ^ 2) * (bT + s))))
        (continuousOn_id.div (by fun_prop) fun s hs ↦
          mul_ne_zero (hsg_ne s ⟨hu.1.le.trans hs.1, hs.2⟩)
            (Real.sqrt_pos.mpr (hden_pos u hu s hs)).ne') fun s hs ↦ ?_
      rw [show (aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2) = ((aT ^ 2 + s ^ 2) * (bT + s)) * (bT - s)
        by ring, Real.sqrt_mul (hden_pos u hu s ⟨hs.1.le, hs.2.le⟩).le, ← mul_assoc, div_div]

/-- `mathcalI_ads` matches the three-integral decomposition `(1132)-(1133)` via
`EllipticIntegrals`. -/
theorem mathcalI_ads_eq_biquad_integrals {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    let aT := aTilde_ads ℓ k lamAbs; let bT := bTilde_ads ℓ k lamAbs
    let gam := gamma_ads ℓ k lamAbs; let t1 := tau1_ads ℓ k lamAbs; let t2 := tau2_ads ℓ k lamAbs
    let t := t_ads ℓ k lamAbs r
    mathcalI_ads ℓ k lamAbs r =
      (ℓ / √(2 * lamAbs * |B1_ads ℓ k lamAbs| * B2_ads ℓ k lamAbs)) *
        ((1 / (t1 * (t2 - t1))) *
            (∫ s in t..bT, 1 / √((aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2))) +
          (t2 / t1 ^ 3) *
            (∫ s in t..bT, 1 / ((s ^ 2 - gam) * √((aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2)))) +
          (1 / t1 ^ 2) *
            (∫ s in t..bT, s / ((s ^ 2 - gam) * √((aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2))))) := by
  intro aT bT gam t1 t2 t
  obtain ⟨haT, hbT, _, _, _, _, ht_mem⟩ := mobius_t_properties hℓ hk hlam hb1
  obtain ⟨_, _, _, _, _, _, _, hbg⟩ := lawden_gamma_btilde_exact hℓ hk hlam hb1
  have hPsi := (ads_Psi_sq_eq_and_erratum_1152 hℓ hk hlam hb1 hr).2.1
  dsimp only [aT, bT, gam, t1, t2, t]
  rw [integral_inv_sqrt_biquad_ads haT hbT (ht_mem r hr),
    integral_inv_sub_mul_sqrt_biquad_ads haT hbT hbg (ht_mem r hr),
    integral_id_div_sub_mul_sqrt_biquad_ads haT hbT hbg (ht_mem r hr),
    hPsi, mathcalI_ads_apply, varphiTilde_ads_apply, kappaTilde_ads_apply, xiTilde_ads_apply]
  simp only [← mul_div_mul_comm, mul_neg, one_mul, neg_div, mul_assoc, sub_eq_add_neg]

/-- Radial derivative `dℐ/dr = -ℓ / (r √(-2 |λ| r⁴ + 2 k r - ℓ²))` on `(r_A, r_B)`. -/
theorem hasDerivAt_mathcalI_ads {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    HasDerivAt (mathcalI_ads ℓ k lamAbs)
      (-ℓ / (r * √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)))) r := by
  obtain ⟨_, _, _, _, _, _, ht1neg, ht2pos, _⟩ := lawden_roots_and_poles hℓ hk hlam hb1
  obtain ⟨_, _, _, _, _, _, _, _, hA1, hB1, hA2, hB2⟩ := lawden_decomp_and_signs hℓ hk hlam hb1
  obtain ⟨haT, hbT, _, _, _, hS_in_t, ht_mem⟩ := mobius_t_properties hℓ hk hlam hb1
  obtain ⟨_, _, _, _, _, _, _, hbg⟩ := lawden_gamma_btilde_exact hℓ hk hlam hb1
  obtain ⟨hrA, _, _⟩ := r_A_pos_lt_r_min_lt_r_B hℓ hk hlam hb1
  set aT := aTilde_ads ℓ k lamAbs; set bT := bTilde_ads ℓ k lamAbs
  set gam := gamma_ads ℓ k lamAbs; set t1 := tau1_ads ℓ k lamAbs; set t2 := tau2_ads ℓ k lamAbs
  set K := ℓ / √(2 * lamAbs * |B1_ads ℓ k lamAbs| * B2_ads ℓ k lamAbs)
  let f1 : ℝ → ℝ := fun s ↦ 1 / √((aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2))
  let f2 : ℝ → ℝ := fun s ↦ 1 / ((s ^ 2 - gam) * √((aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2)))
  let f3 : ℝ → ℝ := fun s ↦ s / ((s ^ 2 - gam) * √((aT ^ 2 + s ^ 2) * (bT ^ 2 - s ^ 2)))
  let F1 : ℝ → ℝ := fun u ↦ ∫ s in u..bT, f1 s
  let F2 : ℝ → ℝ := fun u ↦ ∫ s in u..bT, f2 s
  let F3 : ℝ → ℝ := fun u ↦ ∫ s in u..bT, f3 s
  obtain ⟨h1_d, h2_d, h3_d⟩ := hasDerivAt_biquad_integrals haT hbg (ht_mem r hr)
  have hrt1 : r - t1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (ht1neg.trans (hrA.trans hr.1)))
  have htdiff : t2 - t1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (ht1neg.trans ht2pos))
  have ht_d : HasDerivAt (t_ads ℓ k lamAbs) ((t2 - t1) / (r - t1) ^ 2) r := by
    refine ((((hasDerivAt_id r).sub_const t2).div ((hasDerivAt_id r).sub_const t1)
      hrt1).congr_of_eventuallyEq (.of_forall fun u ↦ (t_ads_apply ℓ k lamAbs u).symm)).congr_deriv
      ?_
    simp only [id_eq]; field_simp [hrt1]; ring
  let G : ℝ → ℝ := fun u ↦ K * ((1 / (t1 * (t2 - t1))) * F1 u + (t2 / t1 ^ 3) * F2 u +
    (1 / t1 ^ 2) * F3 u)
  have hG_d : HasDerivAt G (K * ((1 / (t1 * (t2 - t1))) * (-f1 (t_ads ℓ k lamAbs r)) +
      (t2 / t1 ^ 3) * (-f2 (t_ads ℓ k lamAbs r)) + (1 / t1 ^ 2) * (-f3 (t_ads ℓ k lamAbs r))))
      (t_ads ℓ k lamAbs r) := by
    have h1' := h1_d.const_mul (1 / (t1 * (t2 - t1)))
    have h2' := h2_d.const_mul (t2 / t1 ^ 3)
    have h3' := h3_d.const_mul (1 / t1 ^ 2)
    exact ((h1'.add h2').add h3').const_mul K
  have hev : mathcalI_ads ℓ k lamAbs =ᶠ[nhds r] G ∘ t_ads ℓ k lamAbs :=
    Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ by
      simpa only [Function.comp_apply, G, F1, F2, F3, f1, f2, f3] using
        mathcalI_ads_eq_biquad_integrals hℓ hk hlam hb1 hu
  refine ((hG_d.comp r ht_d).congr_of_eventuallyEq hev).congr_deriv ?_
  set tr := t_ads ℓ k lamAbs r
  have htr := ht_mem r hr
  have htsq_lt : tr ^ 2 < gam := by nlinarith only [htr.1, htr.2, hbg]
  have hpf := (erratum_ads_1122_and_repaired (τ₁ := t1) (τ₂ := t2) (t := tr) ht1neg.ne
    htdiff (by
      have hgam : gam = (t2 / t1) ^ 2 := gamma_ads_apply ℓ k lamAbs
      rw [hgam] at htsq_lt
      have hmul : t1 ^ 2 * tr ^ 2 < t2 ^ 2 := by
        have h1 := mul_lt_mul_of_pos_left htsq_lt (sq_pos_of_ne_zero ht1neg.ne)
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 ht1neg.ne)] at h1; exact h1
      linarith only [hmul])).2.2
  have htr1 : tr - 1 = -(t2 - t1) / (r - t1) := by
    dsimp only [tr, t1, t2]; rw [t_ads_apply, div_sub_one hrt1]; ring
  have hrat_r : (tr - 1) / (t1 * tr - t2) = 1 / r := by
    have h2 : t1 * tr - t2 = -r * (t2 - t1) / (r - t1) := by
      dsimp only [tr, t1, t2]; rw [t_ads_apply, mul_div_assoc', div_sub' hrt1]; ring
    have hr0 : r ≠ 0 := (hrA.trans hr.1).ne'
    rw [htr1, h2, div_div_div_cancel_right₀ hrt1]; field_simp
  obtain ⟨hS1t, hS2t⟩ := hS_in_t r (ne_of_gt (ht1neg.trans (hrA.trans hr.1)))
  have hB1ne : B1_ads ℓ k lamAbs ≠ 0 := hB1.ne
  have hB2ne : B2_ads ℓ k lamAbs ≠ 0 := hB2.ne'
  have hA1f : A1_ads ℓ k lamAbs + B1_ads ℓ k lamAbs * tr ^ 2 =
      |B1_ads ℓ k lamAbs| * (bT ^ 2 - tr ^ 2) := by
    dsimp only [bT]; rw [bTilde_ads_apply, abs_of_neg hB1,
      Real.sq_sqrt (div_nonneg hA1.le (by linarith only [hB1]))]; field_simp; ring
  have hA2f : A2_ads ℓ k lamAbs + B2_ads ℓ k lamAbs * tr ^ 2 =
      B2_ads ℓ k lamAbs * (aT ^ 2 + tr ^ 2) := by
    dsimp only [aT]; rw [aTilde_ads_apply, Real.sq_sqrt (div_nonneg hA2.le hB2.le)]
    field_simp
  have ht1_eq : (tr - 1) ^ 2 = (t2 - t1) ^ 2 / (r - t1) ^ 2 := by
    rw [htr1, div_pow, neg_sq]
  have hQeq : -(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) =
      (2 * lamAbs * |B1_ads ℓ k lamAbs| * B2_ads ℓ k lamAbs) *
        ((aT ^ 2 + tr ^ 2) * (bT ^ 2 - tr ^ 2)) * (r - t1) ^ 4 := by
    have hfac : -(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) =
        2 * lamAbs * (S1_ads ℓ k lamAbs r * S2_ads ℓ k lamAbs r) := by
      rw [ads_turning_quartic_factor hℓ hk hlam hb1 r, S1_ads_eq_mul, S2_ads_eq_add_sq]; ring
    rw [hfac, hS1t, hS2t, hA1f, hA2f, ht1_eq]
    field_simp
  have hXpos : 0 < (aT ^ 2 + tr ^ 2) * (bT ^ 2 - tr ^ 2) :=
    mul_pos (by positivity) (by nlinarith only [htr.1, htr.2])
  have hCpos : 0 < 2 * lamAbs * |B1_ads ℓ k lamAbs| * B2_ads ℓ k lamAbs :=
    mul_pos (mul_pos (by positivity) (abs_pos.mpr hB1.ne)) hB2
  have hsqrtQ : √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) =
      √(2 * lamAbs * |B1_ads ℓ k lamAbs| * B2_ads ℓ k lamAbs) *
        √((aT ^ 2 + tr ^ 2) * (bT ^ 2 - tr ^ 2)) * (r - t1) ^ 2 := by
    have hsq4 : √((r - t1) ^ 4) = (r - t1) ^ 2 := by
      rw [show (r - t1) ^ 4 = ((r - t1) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    rw [hQeq, Real.sqrt_mul (mul_nonneg hCpos.le hXpos.le), Real.sqrt_mul hCpos.le, hsq4]
  have hsqX : √((aT ^ 2 + tr ^ 2) * (bT ^ 2 - tr ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
  have htr_comb : (1 / (t1 * (t2 - t1))) * (-f1 tr) + (t2 / t1 ^ 3) * (-f2 tr) +
      (1 / t1 ^ 2) * (-f3 tr) =
      -((t2 - t1)⁻¹ * (1 / r)) / √((aT ^ 2 + tr ^ 2) * (bT ^ 2 - tr ^ 2)) := by
    have hgam_eq : gam = (t2 / t1) ^ 2 := gamma_ads_apply ℓ k lamAbs
    have ht1tr : t1 * tr - t2 ≠ 0 := by
      intro h; have := congrArg (fun x ↦ (tr - 1) / x) h
      rw [div_zero, hrat_r] at this; exact one_div_ne_zero (hrA.trans hr.1).ne' this
    have hpf' : 1 / (t1 * (t2 - t1)) + t2 / t1 ^ 3 * (1 / (tr ^ 2 - gam)) +
        1 / t1 ^ 2 * (tr / (tr ^ 2 - gam)) = (t2 - t1)⁻¹ * (1 / r) := by
      rw [hgam_eq, ← hpf, ← hrat_r]; field_simp [htdiff, ht1tr]
    dsimp only [f1, f2, f3]
    have htsq_ne : tr ^ 2 - gam ≠ 0 := (sub_neg.mpr htsq_lt).ne
    calc 1 / (t1 * (t2 - t1)) * -(1 / √((aT ^ 2 + tr ^ 2) * (bT ^ 2 - tr ^ 2))) +
          t2 / t1 ^ 3 * -(1 / ((tr ^ 2 - gam) * √((aT ^ 2 + tr ^ 2) * (bT ^ 2 - tr ^ 2)))) +
          1 / t1 ^ 2 * -(tr / ((tr ^ 2 - gam) * √((aT ^ 2 + tr ^ 2) * (bT ^ 2 - tr ^ 2))))
        = -(1 / (t1 * (t2 - t1)) + t2 / t1 ^ 3 * (1 / (tr ^ 2 - gam)) +
            1 / t1 ^ 2 * (tr / (tr ^ 2 - gam))) / √((aT ^ 2 + tr ^ 2) * (bT ^ 2 - tr ^ 2)) := by
              field_simp [hsqX, htsq_ne, ht1neg.ne, htdiff]; ring
      _ = -((t2 - t1)⁻¹ * (1 / r)) / √((aT ^ 2 + tr ^ 2) * (bT ^ 2 - tr ^ 2)) := by rw [hpf']
  rw [htr_comb, hsqrtQ]; dsimp only [K]
  have hsqC : √(2 * lamAbs * |B1_ads ℓ k lamAbs| * B2_ads ℓ k lamAbs) ≠ 0 :=
    (Real.sqrt_pos.mpr hCpos).ne'
  field_simp [hsqC, hsqX, htdiff, hrt1, (hrA.trans hr.1).ne']

/-- Original radial integral representation `(1044)`/`(1179)` of `mathcalI_ads`. -/
theorem mathcalI_ads_eq_integral {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    mathcalI_ads ℓ k lamAbs r =
      (ℓ / √(2 * lamAbs)) *
        ∫ τ in r..(r_B_ads ℓ k lamAbs), 1 / (τ * √(S1_ads ℓ k lamAbs τ * S2_ads ℓ k lamAbs τ)) := by
  obtain ⟨_, _, _, _, _, _, ht1neg, _, _⟩ := lawden_roots_and_poles hℓ hk hlam hb1
  obtain ⟨haT, hbT, _, htB, _, _, _⟩ := mobius_t_properties hℓ hk hlam hb1
  obtain ⟨_, _, _, _, _, _, _, hbg⟩ := lawden_gamma_btilde_exact hℓ hk hlam hb1
  obtain ⟨hrA, _, _⟩ := r_A_pos_lt_r_min_lt_r_B hℓ hk hlam hb1
  have hκ2 : kappaTilde_ads ℓ k lamAbs ^ 2 < 1 := by
    rw [kappaTilde_ads_apply, div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
    nlinarith only [sq_pos_of_pos haT]
  have hξ : xiTilde_ads ℓ k lamAbs < 1 := by
    rw [xiTilde_ads_apply]
    exact (div_neg_of_pos_of_neg (sq_pos_of_pos hbT) (sub_neg.mpr hbg)).trans zero_lt_one
  have hI_at_B : mathcalI_ads ℓ k lamAbs (r_B_ads ℓ k lamAbs) = 0 := by
    rw [mathcalI_ads_apply, varphiTilde_ads_apply, htB, div_self hbT.ne', Real.arccos_one,
      TauCeti.Real.legendreF_zero, TauCeti.Real.legendrePi_zero, Psi_ads_apply, S1_ads_eq_mul]
    simp
  have hS1_fn : S1_ads ℓ k lamAbs = fun x ↦ -(x ^ 2) + (r_A_ads ℓ k lamAbs + r_B_ads ℓ k lamAbs) * x
      - r_A_ads ℓ k lamAbs * r_B_ads ℓ k lamAbs := funext fun x ↦ S1_ads_apply ℓ k lamAbs x
  have hS2_fn : S2_ads ℓ k lamAbs = fun x ↦ (x - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2 :=
    funext fun x ↦ S2_ads_eq_add_sq ℓ k lamAbs x
  have hb0 : 0 < b_ads ℓ k lamAbs := by
    rw [b_ads_apply]; have hA := A_turn_ads_pos hℓ hlam (k := k); positivity
  have hcont_I : ∀ u ∈ Set.Icc r (r_B_ads ℓ k lamAbs),
      ContinuousAt (mathcalI_ads ℓ k lamAbs) u := fun u hu ↦ by
    have hct : ContinuousAt (t_ads ℓ k lamAbs) u := by
      have : t_ads ℓ k lamAbs = fun x ↦ (x - tau2_ads ℓ k lamAbs) / (x - tau1_ads ℓ k lamAbs) :=
        funext fun x ↦ t_ads_apply ℓ k lamAbs x
      rw [this]; exact (continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr (ne_of_gt (ht1neg.trans (hrA.trans (hr.1.trans_le hu.1)))))
    have hphi : ContinuousAt (varphiTilde_ads ℓ k lamAbs) u := by
      have : varphiTilde_ads ℓ k lamAbs = fun x ↦
          Real.arccos (t_ads ℓ k lamAbs x / bTilde_ads ℓ k lamAbs) :=
        funext fun x ↦ varphiTilde_ads_apply ℓ k lamAbs x
      rw [this]; exact Real.continuous_arccos.continuousAt.comp (hct.div_const _)
    have hS2pos : 0 < S2_ads ℓ k lamAbs u := by rw [S2_ads_eq_add_sq]; positivity
    have hPsi : ContinuousAt (Psi_ads ℓ k lamAbs) u := by
      have hS1c : ContinuousAt (S1_ads ℓ k lamAbs) u := by rw [hS1_fn]; fun_prop
      have hS2c : ContinuousAt (S2_ads ℓ k lamAbs) u := by rw [hS2_fn]; fun_prop
      have : Psi_ads ℓ k lamAbs = fun x ↦ √((lamAbs * A_turn_ads ℓ k lamAbs ^ 3 + 8 * k) /
          (lamAbs * A_turn_ads ℓ k lamAbs ^ 3 - 8 * k) *
          (S1_ads ℓ k lamAbs x / S2_ads ℓ k lamAbs x)) := funext fun x ↦ Psi_ads_apply ℓ k lamAbs x
      rw [this]
      exact Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.mul (hS1c.div hS2c hS2pos.ne'))
    have hIdef : mathcalI_ads ℓ k lamAbs = fun x ↦
        (ℓ / √(2 * lamAbs * |B1_ads ℓ k lamAbs| * B2_ads ℓ k lamAbs)) *
          (TauCeti.Real.legendreF (varphiTilde_ads ℓ k lamAbs x) (kappaTilde_ads ℓ k lamAbs) /
              (tau1_ads ℓ k lamAbs * (tau2_ads ℓ k lamAbs - tau1_ads ℓ k lamAbs) *
                √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2)) -
            tau2_ads ℓ k lamAbs * TauCeti.Real.legendrePi (varphiTilde_ads ℓ k lamAbs x)
              (kappaTilde_ads ℓ k lamAbs) (xiTilde_ads ℓ k lamAbs) /
              (tau1_ads ℓ k lamAbs ^ 3 * (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2) *
                √(aTilde_ads ℓ k lamAbs ^ 2 + bTilde_ads ℓ k lamAbs ^ 2)) -
            Real.arctan (Psi_ads ℓ k lamAbs x) /
              (tau1_ads ℓ k lamAbs ^ 2 *
                √((aTilde_ads ℓ k lamAbs ^ 2 + gamma_ads ℓ k lamAbs) *
                  (gamma_ads ℓ k lamAbs - bTilde_ads ℓ k lamAbs ^ 2)))) :=
      funext fun x ↦ mathcalI_ads_apply ℓ k lamAbs x
    rw [hIdef]
    exact continuousAt_const.mul ((((TauCeti.Real.continuous_legendreF hκ2).continuousAt.comp hphi
      |>.div_const _).sub ((continuousAt_const.mul
        ((TauCeti.Real.continuous_legendrePi hκ2 hξ).continuousAt.comp hphi)).div_const _)).sub
      ((Real.continuous_arctan.continuousAt.comp hPsi).div_const _))
  let f : ℝ → ℝ := fun τ ↦ (ℓ / √(2 * lamAbs)) *
    (1 / (τ * √(S1_ads ℓ k lamAbs τ * S2_ads ℓ k lamAbs τ)))
  have hf_int : IntervalIntegrable f volume r (r_B_ads ℓ k lamAbs) := by
    refine intervalIntegrable_div_sqrt_sub_right hr.2 ?_
      (g := fun τ ↦ (ℓ / √(2 * lamAbs)) *
        (1 / (τ * √((τ - r_A_ads ℓ k lamAbs) * S2_ads ℓ k lamAbs τ)))) ?_ ?_
    · dsimp only [f]; rw [hS1_fn, hS2_fn]; fun_prop
    · rw [hS2_fn]
      refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.mul (by fun_prop))
        fun τ hτ ↦ mul_ne_zero (hrA.trans (hr.1.trans_le hτ.1)).ne'
          (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (hr.1.trans_le hτ.1)) (by positivity))).ne')
    · intro τ hτ; dsimp only [f]
      have hS2p : 0 < S2_ads ℓ k lamAbs τ := by rw [S2_ads_eq_add_sq]; positivity
      rw [S1_ads_eq_mul, show (τ - r_A_ads ℓ k lamAbs) * (r_B_ads ℓ k lamAbs - τ) *
        S2_ads ℓ k lamAbs τ = ((τ - r_A_ads ℓ k lamAbs) * S2_ads ℓ k lamAbs τ) *
        (r_B_ads ℓ k lamAbs - τ) by ring,
        Real.sqrt_mul (mul_pos (sub_pos.mpr (hr.1.trans hτ.1)) hS2p).le]
      ring
  have hF_d : ∀ τ ∈ Set.Ioo r (r_B_ads ℓ k lamAbs),
      HasDerivAt (fun u ↦ -mathcalI_ads ℓ k lamAbs u) (f τ) τ := fun τ hτ ↦ by
    refine (hasDerivAt_mathcalI_ads hℓ hk hlam hb1 ⟨hr.1.trans hτ.1, hτ.2⟩).neg.congr_deriv ?_
    dsimp only [f]
    have hfac : -(2 * lamAbs * τ ^ 4 - 2 * k * τ + ℓ ^ 2) =
        (2 * lamAbs) * (S1_ads ℓ k lamAbs τ * S2_ads ℓ k lamAbs τ) := by
      rw [ads_turning_quartic_factor hℓ hk hlam hb1 τ, S1_ads_eq_mul, S2_ads_eq_add_sq]; ring
    rw [hfac, Real.sqrt_mul (by positivity : 0 ≤ 2 * lamAbs)]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr.2 hF_d hf_int
    ((hcont_I r ⟨le_rfl, hr.2.le⟩).neg.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont_I (r_B_ads ℓ k lamAbs) ⟨hr.2.le, le_rfl⟩).neg.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [Pi.neg_apply, hI_at_B, neg_zero, zero_sub, neg_neg] at hftc
  simpa only [f, intervalIntegral.integral_const_mul] using hftc.symm

end Papers.arxiv_2305_04229
