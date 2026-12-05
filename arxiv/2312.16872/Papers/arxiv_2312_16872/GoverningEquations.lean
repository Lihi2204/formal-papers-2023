module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Mofidi,
   "Ion Flow Dynamics with Higher-Order Permanent Charge", arXiv:2312.16872 (v1),
   https://arxiv.org/abs/2312.16872v1. Original paper copyright (c) 2023 Hamid Mofidi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quasi-One-Dimensional Poisson–Nernst–Planck Equations and Governing Algebraic Reduction

Formalization of Section 2 of Hamid Mofidi, *"Ion Flow Dynamics with Higher-Order Permanent
Charge"* (`arXiv:2312.16872v1`): dimensional quasi-one-dimensional steady PNP equations and bath
boundary conditions, dimensionless rescaling and classical ideal chemical potential, channel
geometry and cumulative inverse-area integral $H(x)$ (instantiated on exponential horn channels),
and the eleven-equation two-species singular governing algebraic reduction (verified consistent and
inhabited for general regular geometries).

## Main declarations

* `IsDimensionalSteadyPNP`, `HasDimensionalBoundaryValues`, `IsPositiveBathVec`, `ionicCurrent`,
  `IsElectroneutralBath`
* `debyeRatioSq`, `rescaledCoord`, `physicalCoord`, `permanentCharge`, `idealChemPotential`,
  `deriv_idealChemPotential`, `nernstPlanck_flux_idealChemPotential`, `IsDimensionlessSteadyPNP`,
  `HasDimensionlessBoundaryValues`, `isDimensionlessSteadyPNP_iff_rescaled`,
  `hasDimensionlessBoundaryValues_iff_rescaled`
* `ChannelGeometry`, `ChannelGeometry.IsRegular`, `ChannelGeometry.cumInvArea`,
  `ChannelGeometry.alpha`, `ChannelGeometry.beta`, `expHornChannel`, `isRegular_expHornChannel`,
  `cumInvArea_expHornChannel`
* `TwoSpeciesBoundary`, `TwoSpeciesBoundary.IsPhysical`, `GoverningState`, `IsGoverningSolution`,
  `IsGoverningSolution.totalFlux_eq_left`, `IsGoverningSolution.totalFlux_eq_right`,
  `exists_isGoverningSolution_zero`, `currentCoeff`, `totalFluxCoeff`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):

* Section 2.1 (`\label{sec-Quasi1}`, `\eqref{ssPNP}`, `\eqref{ssBV}`, lines 193 & 199):
  `IsDimensionalSteadyPNP`, `HasDimensionalBoundaryValues`, `IsPositiveBathVec`, `ionicCurrent`,
  `IsElectroneutralBath`.
* Section 2.2 (`\label{sec-dimless}`, `\eqref{rescale}`, `\eqref{PNP2}`, `\eqref{BVO}`,
  `\eqref{Q}`, `\eqref{mu-id}`): `debyeRatioSq`, `rescaledCoord`, `physicalCoord`,
  `permanentCharge`, `idealChemPotential`, `IsDimensionlessSteadyPNP`,
  `HasDimensionlessBoundaryValues`, `isDimensionlessSteadyPNP_iff_rescaled`,
  `hasDimensionlessBoundaryValues_iff_rescaled`.
* Section 2.3 (`\label{sec-Gov}`, `\eqref{Matching}`, `\eqref{Matching2}`, `\eqref{Abbrev}`,
  line 378): `ChannelGeometry`, `TwoSpeciesBoundary`, `GoverningState`, `IsGoverningSolution`,
  `currentCoeff`, `totalFluxCoeff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_16872

/-! ### Dimensional Quasi-One-Dimensional Steady PNP Equations -/

/-- Dimensional steady quasi-one-dimensional Poisson–Nernst–Planck equations on `[a₀, b₀]` for
`n` ion species with dielectric profile `εr`, vacuum permittivity `ε₀`, elementary charge `e₀`,
thermal energy `kBT`, cross-sectional area `A`, permanent charge density `Qperm`, valences `z`,
diffusion coefficients `D`, electric potential `Φ`, concentrations `C`, electrochemical potentials
`μ`, and species flux densities `J`. -/
def IsDimensionalSteadyPNP (n : ℕ) (a₀ b₀ ε₀ e₀ kBT : ℝ) (A εr Qperm : ℝ → ℝ)
    (z : Fin n → ℝ) (D : Fin n → ℝ → ℝ) (Φ : ℝ → ℝ) (C μ J : Fin n → ℝ → ℝ) : Prop :=
  ∀ X ∈ Set.Icc a₀ b₀,
    (1 / A X) * deriv (fun Y ↦ εr Y * ε₀ * A Y * deriv Φ Y) X =
        -e₀ * ((∑ s : Fin n, z s * C s X) + Qperm X) ∧
      (∀ k : Fin n, deriv (J k) X = 0) ∧
      (∀ k : Fin n, -J k X = (1 / kBT) * D k X * A X * C k X * deriv (μ k) X)

theorem isDimensionalSteadyPNP_def (n : ℕ) (a₀ b₀ ε₀ e₀ kBT : ℝ) (A εr Qperm : ℝ → ℝ)
    (z : Fin n → ℝ) (D : Fin n → ℝ → ℝ) (Φ : ℝ → ℝ) (C μ J : Fin n → ℝ → ℝ) :
    IsDimensionalSteadyPNP n a₀ b₀ ε₀ e₀ kBT A εr Qperm z D Φ C μ J ↔
      ∀ X ∈ Set.Icc a₀ b₀,
        (1 / A X) * deriv (fun Y ↦ εr Y * ε₀ * A Y * deriv Φ Y) X =
            -e₀ * ((∑ s : Fin n, z s * C s X) + Qperm X) ∧
          (∀ k : Fin n, deriv (J k) X = 0) ∧
          (∀ k : Fin n, -J k X = (1 / kBT) * D k X * A X * C k X * deriv (μ k) X) := by
  rfl

/-- Dimensional Dirichlet bath boundary conditions at `X = a₀` and `X = b₀` with applied voltage
`Vdim` at `a₀`, grounded reference `0` at `b₀`, and bath concentration vectors `Ldim` and
`Rdim`. -/
def HasDimensionalBoundaryValues (n : ℕ) (a₀ b₀ Vdim : ℝ) (Ldim Rdim : Fin n → ℝ)
    (Φ : ℝ → ℝ) (C : Fin n → ℝ → ℝ) : Prop :=
  Φ a₀ = Vdim ∧ Φ b₀ = 0 ∧ ∀ k : Fin n, C k a₀ = Ldim k ∧ C k b₀ = Rdim k

theorem hasDimensionalBoundaryValues_def (n : ℕ) (a₀ b₀ Vdim : ℝ) (Ldim Rdim : Fin n → ℝ)
    (Φ : ℝ → ℝ) (C : Fin n → ℝ → ℝ) :
    HasDimensionalBoundaryValues n a₀ b₀ Vdim Ldim Rdim Φ C ↔
      Φ a₀ = Vdim ∧ Φ b₀ = 0 ∧ ∀ k : Fin n, C k a₀ = Ldim k ∧ C k b₀ = Rdim k := by
  rfl

@[simp, grind =]
theorem hasDimensionalBoundaryValues_iff {n : ℕ} {a₀ b₀ Vdim : ℝ} {Ldim Rdim : Fin n → ℝ}
    {Φ : ℝ → ℝ} {C : Fin n → ℝ → ℝ} :
    HasDimensionalBoundaryValues n a₀ b₀ Vdim Ldim Rdim Φ C ↔
      Φ a₀ = Vdim ∧ Φ b₀ = 0 ∧ ∀ k : Fin n, C k a₀ = Ldim k ∧ C k b₀ = Rdim k := by
  rfl

/-- Strict positivity condition on an `n`-species bath concentration vector. -/
def IsPositiveBathVec {n : ℕ} (Bvec : Fin n → ℝ) : Prop :=
  ∀ k : Fin n, 0 < Bvec k

theorem isPositiveBathVec_def {n : ℕ} (Bvec : Fin n → ℝ) :
    IsPositiveBathVec Bvec ↔ ∀ k : Fin n, 0 < Bvec k := by
  rfl

@[simp, grind =]
theorem isPositiveBathVec_iff {n : ℕ} {Bvec : Fin n → ℝ} :
    IsPositiveBathVec Bvec ↔ ∀ k : Fin n, 0 < Bvec k := by
  rfl

/-- Total ionic electric current `∑ s, z s * J s` carried by species fluxes `J` with valences
`z`. -/
def ionicCurrent {n : ℕ} (z J : Fin n → ℝ) : ℝ :=
  ∑ s : Fin n, z s * J s

theorem ionicCurrent_def {n : ℕ} (z J : Fin n → ℝ) :
    ionicCurrent z J = ∑ s : Fin n, z s * J s := by
  rfl

@[simp, grind =]
theorem ionicCurrent_zero_right {n : ℕ} (z : Fin n → ℝ) : ionicCurrent z 0 = 0 := by
  simp [ionicCurrent]

@[simp, grind =]
theorem ionicCurrent_zero_left {n : ℕ} (J : Fin n → ℝ) : ionicCurrent 0 J = 0 := by
  simp [ionicCurrent]

/-- Linearity of `ionicCurrent` in the flux argument under addition. -/
theorem ionicCurrent_add {n : ℕ} (z J₁ J₂ : Fin n → ℝ) :
    ionicCurrent z (J₁ + J₂) = ionicCurrent z J₁ + ionicCurrent z J₂ := by
  simp [ionicCurrent, mul_add, Finset.sum_add_distrib]

/-- Bath electroneutrality condition `∑ s, z s * Bvec s = 0`. -/
def IsElectroneutralBath {n : ℕ} (z Bvec : Fin n → ℝ) : Prop :=
  ∑ s : Fin n, z s * Bvec s = 0

theorem isElectroneutralBath_def {n : ℕ} (z Bvec : Fin n → ℝ) :
    IsElectroneutralBath z Bvec ↔ ∑ s : Fin n, z s * Bvec s = 0 := by
  rfl

@[simp, grind =]
theorem isElectroneutralBath_iff {n : ℕ} {z Bvec : Fin n → ℝ} :
    IsElectroneutralBath z Bvec ↔ ∑ s : Fin n, z s * Bvec s = 0 := by
  rfl

/-! ### Dimensionless Rescaling, Permanent Charge, and Classical Ideal Potential -/

/-- Squared dimensionless Debye-to-length ratio
`ε² = εr * ε₀ * kBT / (e₀² * (b₀ - a₀)² * C₀)`. -/
def debyeRatioSq (εr ε₀ kBT e₀ a₀ b₀ C₀ : ℝ) : ℝ :=
  εr * ε₀ * kBT / (e₀ ^ 2 * (b₀ - a₀) ^ 2 * C₀)

theorem debyeRatioSq_def (εr ε₀ kBT e₀ a₀ b₀ C₀ : ℝ) :
    debyeRatioSq εr ε₀ kBT e₀ a₀ b₀ C₀ =
      εr * ε₀ * kBT / (e₀ ^ 2 * (b₀ - a₀) ^ 2 * C₀) := by
  rfl

/-- Strict positivity of `debyeRatioSq` when physical constants and channel length are positive
and elementary charge `e₀` is nonzero. -/
theorem debyeRatioSq_pos {εr ε₀ kBT e₀ a₀ b₀ C₀ : ℝ}
    (hεr : 0 < εr) (hε₀ : 0 < ε₀) (hkBT : 0 < kBT) (he₀ : e₀ ≠ 0)
    (hab : a₀ < b₀) (hC₀ : 0 < C₀) :
    0 < debyeRatioSq εr ε₀ kBT e₀ a₀ b₀ C₀ := by
  have hlen : 0 < b₀ - a₀ := sub_pos.mpr hab
  exact div_pos (mul_pos (mul_pos hεr hε₀) hkBT)
    (mul_pos (mul_pos (sq_pos_of_ne_zero he₀) (sq_pos_of_pos hlen)) hC₀)

/-- Dimensionless longitudinal coordinate `x = (X - a₀) / (b₀ - a₀)`. -/
def rescaledCoord (a₀ b₀ X : ℝ) : ℝ :=
  (X - a₀) / (b₀ - a₀)

theorem rescaledCoord_def (a₀ b₀ X : ℝ) : rescaledCoord a₀ b₀ X = (X - a₀) / (b₀ - a₀) := by
  rfl

/-- Physical longitudinal coordinate `X = a₀ + (b₀ - a₀) * x`. -/
def physicalCoord (a₀ b₀ x : ℝ) : ℝ :=
  a₀ + (b₀ - a₀) * x

theorem physicalCoord_def (a₀ b₀ x : ℝ) : physicalCoord a₀ b₀ x = a₀ + (b₀ - a₀) * x := by
  rfl

@[simp, grind =]
theorem physicalCoord_zero (a₀ b₀ : ℝ) : physicalCoord a₀ b₀ 0 = a₀ := by
  simp [physicalCoord]

@[simp, grind =]
theorem physicalCoord_one (a₀ b₀ : ℝ) : physicalCoord a₀ b₀ 1 = b₀ := by
  simp [physicalCoord]

@[simp, grind =]
theorem rescaledCoord_left (a₀ b₀ : ℝ) : rescaledCoord a₀ b₀ a₀ = 0 := by
  simp [rescaledCoord]

/-- Right endpoint `b₀` maps to dimensionless coordinate `1` when `a₀ ≠ b₀`. -/
theorem rescaledCoord_right {a₀ b₀ : ℝ} (hab : a₀ ≠ b₀) : rescaledCoord a₀ b₀ b₀ = 1 :=
  div_self (sub_ne_zero.mpr hab.symm)

/-- `rescaledCoord a₀ b₀` is a left inverse to `physicalCoord a₀ b₀` when `a₀ ≠ b₀`. -/
@[simp, grind =]
theorem rescaledCoord_physicalCoord {a₀ b₀ : ℝ} (hab : a₀ ≠ b₀) (x : ℝ) :
    rescaledCoord a₀ b₀ (physicalCoord a₀ b₀ x) = x := by
  have hsub : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.symm
  simp [rescaledCoord, physicalCoord, mul_div_cancel_left₀ _ hsub]

/-- `physicalCoord a₀ b₀` is a right inverse to `rescaledCoord a₀ b₀` when `a₀ ≠ b₀`. -/
@[simp, grind =]
theorem physicalCoord_rescaledCoord {a₀ b₀ : ℝ} (hab : a₀ ≠ b₀) (X : ℝ) :
    physicalCoord a₀ b₀ (rescaledCoord a₀ b₀ X) = X := by
  have hsub : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.symm
  simp [physicalCoord, rescaledCoord, mul_div_cancel₀ _ hsub]

/-- `physicalCoord a₀ b₀` maps `[0, 1]` onto `[a₀, b₀]` when `a₀ < b₀`. -/
theorem physicalCoord_mem_Icc_iff {a₀ b₀ x : ℝ} (hab : a₀ < b₀) :
    physicalCoord a₀ b₀ x ∈ Set.Icc a₀ b₀ ↔ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hlen : 0 < b₀ - a₀ := sub_pos.mpr hab
  simp only [physicalCoord_def, Set.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨nonneg_of_mul_nonneg_right (by linarith) hlen,
      le_of_mul_le_mul_left (by linarith : (b₀ - a₀) * x ≤ (b₀ - a₀) * 1) hlen⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨by linarith [mul_nonneg hlen.le hx0],
      by linarith [mul_le_mul_of_nonneg_left hx1 hlen.le]⟩⟩

/-- `rescaledCoord a₀ b₀` maps `[a₀, b₀]` onto `[0, 1]` when `a₀ < b₀`. -/
theorem rescaledCoord_mem_Icc_iff {a₀ b₀ X : ℝ} (hab : a₀ < b₀) :
    rescaledCoord a₀ b₀ X ∈ Set.Icc (0 : ℝ) 1 ↔ X ∈ Set.Icc a₀ b₀ := by
  rw [← physicalCoord_mem_Icc_iff hab, physicalCoord_rescaledCoord hab.ne]

private lemma deriv_comp_physicalCoord {a₀ b₀ : ℝ} (hab : a₀ ≠ b₀) (F : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ F (physicalCoord a₀ b₀ y)) x =
      (b₀ - a₀) * deriv F (physicalCoord a₀ b₀ x) := by
  have hsub : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.symm
  have h_phys : ∀ y, HasDerivAt (physicalCoord a₀ b₀) (b₀ - a₀) y := fun y ↦ by
    have h1 : HasDerivAt (fun z ↦ (b₀ - a₀) * z) ((b₀ - a₀) * 1) y :=
      (hasDerivAt_id y).const_mul (b₀ - a₀)
    rw [mul_one] at h1
    exact h1.const_add a₀
  by_cases hF : DifferentiableAt ℝ F (physicalCoord a₀ b₀ x)
  · have hcomp : HasDerivAt (fun y ↦ F (physicalCoord a₀ b₀ y))
        (deriv F (physicalCoord a₀ b₀ x) * (b₀ - a₀)) x :=
      hF.hasDerivAt.comp x (h_phys x)
    rw [hcomp.deriv, mul_comm]
  · rw [deriv_zero_of_not_differentiableAt hF, mul_zero]
    refine deriv_zero_of_not_differentiableAt (fun hg ↦ hF ?_)
    have h_resc : DifferentiableAt ℝ (rescaledCoord a₀ b₀) (physicalCoord a₀ b₀ x) :=
      (differentiableAt_id.sub_const a₀).div_const (b₀ - a₀)
    have hcomp : DifferentiableAt ℝ
        ((fun y ↦ F (physicalCoord a₀ b₀ y)) ∘ rescaledCoord a₀ b₀)
        (physicalCoord a₀ b₀ x) := by
      refine DifferentiableAt.comp (physicalCoord a₀ b₀ x) ?_ h_resc
      simpa [rescaledCoord_physicalCoord hab] using hg
    have heq : ((fun y ↦ F (physicalCoord a₀ b₀ y)) ∘ rescaledCoord a₀ b₀) = F := by
      ext Y
      simp [Function.comp_apply, physicalCoord, rescaledCoord, mul_div_cancel₀ _ hsub]
    rwa [heq] at hcomp

/-- Piecewise-constant dimensionless permanent charge profile equal to `Q₀` on `(a, b)` and `0`
outside `(a, b)`. -/
def permanentCharge (a b Q₀ x : ℝ) : ℝ :=
  if a < x ∧ x < b then Q₀ else 0

theorem permanentCharge_def (a b Q₀ x : ℝ) :
    permanentCharge a b Q₀ x = if a < x ∧ x < b then Q₀ else 0 := by
  rfl

@[simp, grind =]
theorem permanentCharge_zero (a b x : ℝ) : permanentCharge a b 0 x = 0 := by
  simp [permanentCharge]

/-- Inside the permanent-charge region `(a, b)`, `permanentCharge a b Q₀ x` equals `Q₀`. -/
theorem permanentCharge_eq_of_mem_Ioo {a b Q₀ x : ℝ} (hx : x ∈ Set.Ioo a b) :
    permanentCharge a b Q₀ x = Q₀ := by
  simp [permanentCharge, hx.1, hx.2]

/-- To the left of `a`, `permanentCharge a b Q₀ x` vanishes. -/
theorem permanentCharge_eq_zero_of_le_left {a b Q₀ x : ℝ} (hx : x ≤ a) :
    permanentCharge a b Q₀ x = 0 := by
  have hnot : ¬ (a < x) := not_lt_of_ge hx
  simp [permanentCharge, hnot]

/-- On the left bath-neck subinterval `(0, a)`, `permanentCharge a b Q₀ x` vanishes. -/
theorem permanentCharge_eq_zero_of_mem_Ioo_left {a b Q₀ x : ℝ} (hx : x ∈ Set.Ioo 0 a) :
    permanentCharge a b Q₀ x = 0 :=
  permanentCharge_eq_zero_of_le_left hx.2.le

/-- To the right of `b`, `permanentCharge a b Q₀ x` vanishes. -/
theorem permanentCharge_eq_zero_of_le_right {a b Q₀ x : ℝ} (hx : b ≤ x) :
    permanentCharge a b Q₀ x = 0 := by
  have hnot : ¬ (x < b) := not_lt_of_ge hx
  simp [permanentCharge, hnot]

/-- On the right neck-bath subinterval `(b, 1)`, `permanentCharge a b Q₀ x` vanishes. -/
theorem permanentCharge_eq_zero_of_mem_Ioo_right {a b Q₀ x : ℝ} (hx : x ∈ Set.Ioo b 1) :
    permanentCharge a b Q₀ x = 0 :=
  permanentCharge_eq_zero_of_le_right hx.1.le

/-- Dimensionless classical ideal electrochemical potential
`(1 / k_B T) μ_k^{\mathrm{id}}(x) = z_k φ(x) + ln c_k(x)`. -/
def idealChemPotential (z_k : ℝ) (φ c_k : ℝ → ℝ) (x : ℝ) : ℝ :=
  z_k * φ x + Real.log (c_k x)

theorem idealChemPotential_def (z_k : ℝ) (φ c_k : ℝ → ℝ) (x : ℝ) :
    idealChemPotential z_k φ c_k x = z_k * φ x + Real.log (c_k x) := by
  rfl

@[simp, grind =]
theorem idealChemPotential_apply (z_k : ℝ) (φ c_k : ℝ → ℝ) (x : ℝ) :
    idealChemPotential z_k φ c_k x = z_k * φ x + Real.log (c_k x) := by
  rfl

/-- Derivative formula for the dimensionless ideal electrochemical potential when `0 < c_k x`. -/
theorem deriv_idealChemPotential {z_k : ℝ} {φ c_k : ℝ → ℝ} {x : ℝ}
    (hc_pos : 0 < c_k x) (hφ : DifferentiableAt ℝ φ x) (hc : DifferentiableAt ℝ c_k x) :
    deriv (idealChemPotential z_k φ c_k) x = z_k * deriv φ x + deriv c_k x / c_k x :=
  ((hφ.hasDerivAt.const_mul z_k).add (hc.hasDerivAt.log hc_pos.ne')).deriv

/-- Classical Nernst–Planck drift-diffusion flux identity associated with `idealChemPotential`. -/
theorem nernstPlanck_flux_idealChemPotential (z_k : ℝ) (h φ c_k : ℝ → ℝ) {x : ℝ}
    (hc_pos : 0 < c_k x) (hφ : DifferentiableAt ℝ φ x) (hc : DifferentiableAt ℝ c_k x) :
    -h x * c_k x * deriv (idealChemPotential z_k φ c_k) x =
      -h x * (z_k * c_k x * deriv φ x + deriv c_k x) := by
  rw [deriv_idealChemPotential hc_pos hφ hc]
  have hc_ne : c_k x ≠ 0 := hc_pos.ne'
  field_simp [hc_ne]

/-- Dimensionless classical steady quasi-one-dimensional Poisson–Nernst–Planck system on `[0, 1]`
with Debye parameter `ε`, dimensionless cross-section `h`, permanent charge profile `Q`, valences
`z`, dimensionless electric potential `φ`, concentrations `c`, and rescaled species fluxes `J`
(normalized by species diffusion constants so the dimensionless mobility is `1`). -/
def IsDimensionlessSteadyPNP (n : ℕ) (ε : ℝ) (h Q : ℝ → ℝ) (z : Fin n → ℝ)
    (φ : ℝ → ℝ) (c J : Fin n → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1,
    (ε ^ 2 / h x) * deriv (fun y ↦ h y * deriv φ y) x =
        -(∑ s : Fin n, z s * c s x) - Q x ∧
      (∀ k : Fin n, deriv (J k) x = 0) ∧
      (∀ k : Fin n, -J k x = h x * c k x * deriv (idealChemPotential (z k) φ (c k)) x)

theorem isDimensionlessSteadyPNP_def (n : ℕ) (ε : ℝ) (h Q : ℝ → ℝ) (z : Fin n → ℝ)
    (φ : ℝ → ℝ) (c J : Fin n → ℝ → ℝ) :
    IsDimensionlessSteadyPNP n ε h Q z φ c J ↔
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (ε ^ 2 / h x) * deriv (fun y ↦ h y * deriv φ y) x =
            -(∑ s : Fin n, z s * c s x) - Q x ∧
          (∀ k : Fin n, deriv (J k) x = 0) ∧
          (∀ k : Fin n, -J k x = h x * c k x * deriv (idealChemPotential (z k) φ (c k)) x) := by
  rfl

/-- Dimensionless Dirichlet boundary conditions at `x = 0` and `x = 1`. -/
def HasDimensionlessBoundaryValues (n : ℕ) (V : ℝ) (Lvec Rvec : Fin n → ℝ)
    (φ : ℝ → ℝ) (c : Fin n → ℝ → ℝ) : Prop :=
  φ 0 = V ∧ φ 1 = 0 ∧ ∀ k : Fin n, c k 0 = Lvec k ∧ c k 1 = Rvec k

theorem hasDimensionlessBoundaryValues_def (n : ℕ) (V : ℝ) (Lvec Rvec : Fin n → ℝ)
    (φ : ℝ → ℝ) (c : Fin n → ℝ → ℝ) :
    HasDimensionlessBoundaryValues n V Lvec Rvec φ c ↔
      φ 0 = V ∧ φ 1 = 0 ∧ ∀ k : Fin n, c k 0 = Lvec k ∧ c k 1 = Rvec k := by
  rfl

@[simp, grind =]
theorem hasDimensionlessBoundaryValues_iff {n : ℕ} {V : ℝ} {Lvec Rvec : Fin n → ℝ}
    {φ : ℝ → ℝ} {c : Fin n → ℝ → ℝ} :
    HasDimensionlessBoundaryValues n V Lvec Rvec φ c ↔
      φ 0 = V ∧ φ 1 = 0 ∧ ∀ k : Fin n, c k 0 = Lvec k ∧ c k 1 = Rvec k := by
  rfl

private lemma poisson_rescaled_iff {n : ℕ} {a₀ b₀ εr ε₀ e₀ kBT C₀ ε : ℝ}
    (hab : a₀ < b₀) (he₀ : e₀ ≠ 0) (hkBT : kBT ≠ 0) (hC₀ : C₀ ≠ 0)
    (hε : ε ^ 2 = debyeRatioSq εr ε₀ kBT e₀ a₀ b₀ C₀)
    (A Qperm : ℝ → ℝ) (z : Fin n → ℝ) (Φ : ℝ → ℝ) (C : Fin n → ℝ → ℝ) (x : ℝ) :
    (ε ^ 2 / (A (physicalCoord a₀ b₀ x) / (b₀ - a₀) ^ 2)) *
        deriv (fun y ↦ (A (physicalCoord a₀ b₀ y) / (b₀ - a₀) ^ 2) *
          deriv (fun w ↦ (e₀ / kBT) * Φ (physicalCoord a₀ b₀ w)) y) x =
      -(∑ s : Fin n, z s * (C s (physicalCoord a₀ b₀ x) / C₀)) -
        Qperm (physicalCoord a₀ b₀ x) / C₀ ↔
    (1 / A (physicalCoord a₀ b₀ x)) *
        deriv (fun Y ↦ εr * ε₀ * A Y * deriv Φ Y) (physicalCoord a₀ b₀ x) =
      -e₀ * ((∑ s : Fin n, z s * C s (physicalCoord a₀ b₀ x)) +
        Qperm (physicalCoord a₀ b₀ x)) := by
  have hlen : b₀ - a₀ ≠ 0 := (sub_pos.mpr hab).ne'
  have h_inner :
      (fun y ↦ (A (physicalCoord a₀ b₀ y) / (b₀ - a₀) ^ 2) *
          deriv (fun w ↦ (e₀ / kBT) * Φ (physicalCoord a₀ b₀ w)) y) =
        fun y ↦ (e₀ / (kBT * (b₀ - a₀))) *
          (A (physicalCoord a₀ b₀ y) * deriv Φ (physicalCoord a₀ b₀ y)) := by
    ext y
    rw [deriv_const_mul_field, deriv_comp_physicalCoord hab.ne]
    field_simp [hlen, hkBT]
  have hderiv1 :
      deriv (fun y ↦ (A (physicalCoord a₀ b₀ y) / (b₀ - a₀) ^ 2) *
          deriv (fun w ↦ (e₀ / kBT) * Φ (physicalCoord a₀ b₀ w)) y) x =
        (e₀ / kBT) * deriv (fun Y ↦ A Y * deriv Φ Y) (physicalCoord a₀ b₀ x) := by
    rw [h_inner, deriv_const_mul_field,
      deriv_comp_physicalCoord hab.ne (fun Y ↦ A Y * deriv Φ Y) x]
    field_simp [hlen, hkBT]
  have hderiv2 :
      deriv (fun Y ↦ εr * ε₀ * A Y * deriv Φ Y) (physicalCoord a₀ b₀ x) =
        εr * ε₀ * deriv (fun Y ↦ A Y * deriv Φ Y) (physicalCoord a₀ b₀ x) := by
    have heq : (fun Y ↦ εr * ε₀ * A Y * deriv Φ Y) =
        fun Y ↦ (εr * ε₀) * (A Y * deriv Φ Y) := by
      ext Y; ring
    rw [heq, deriv_const_mul_field]
  rw [hderiv1, hderiv2, hε, debyeRatioSq_def]
  have hlhs :
      (εr * ε₀ * kBT / (e₀ ^ 2 * (b₀ - a₀) ^ 2 * C₀) /
          (A (physicalCoord a₀ b₀ x) / (b₀ - a₀) ^ 2)) *
        (e₀ / kBT * deriv (fun Y ↦ A Y * deriv Φ Y) (physicalCoord a₀ b₀ x)) =
      (1 / (e₀ * C₀)) * ((1 / A (physicalCoord a₀ b₀ x)) *
        (εr * ε₀ * deriv (fun Y ↦ A Y * deriv Φ Y) (physicalCoord a₀ b₀ x))) := by
    by_cases hA : A (physicalCoord a₀ b₀ x) = 0
    · simp [hA]
    · field_simp [hlen, he₀, hkBT, hC₀, hA]
  have hrhs :
      -(∑ s : Fin n, z s * (C s (physicalCoord a₀ b₀ x) / C₀)) -
          Qperm (physicalCoord a₀ b₀ x) / C₀ =
        (1 / (e₀ * C₀)) * (-e₀ * ((∑ s : Fin n, z s * C s (physicalCoord a₀ b₀ x)) +
          Qperm (physicalCoord a₀ b₀ x))) := by
    have hsum : (∑ s : Fin n, z s * (C s (physicalCoord a₀ b₀ x) / C₀)) =
        (∑ s : Fin n, z s * C s (physicalCoord a₀ b₀ x)) / C₀ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsum]
    field_simp [he₀, hC₀]
    ring
  rw [hlhs, hrhs]
  exact mul_right_inj' (one_div_ne_zero (mul_ne_zero he₀ hC₀))

private lemma nernstPlanck_rescaled_iff {a₀ b₀ e₀ kBT C₀ Dk z_k : ℝ}
    (hab : a₀ < b₀) (hkBT : kBT ≠ 0) (hC₀ : C₀ ≠ 0) (hdk : Dk ≠ 0)
    (A Φ Ck Jk : ℝ → ℝ) (x : ℝ) :
    -(Jk (physicalCoord a₀ b₀ x) / ((b₀ - a₀) * C₀ * Dk)) =
        (A (physicalCoord a₀ b₀ x) / (b₀ - a₀) ^ 2) *
          (Ck (physicalCoord a₀ b₀ x) / C₀) *
          deriv (idealChemPotential z_k
            (fun y ↦ (e₀ / kBT) * Φ (physicalCoord a₀ b₀ y))
            (fun y ↦ Ck (physicalCoord a₀ b₀ y) / C₀)) x ↔
      -Jk (physicalCoord a₀ b₀ x) =
        (1 / kBT) * Dk * A (physicalCoord a₀ b₀ x) * Ck (physicalCoord a₀ b₀ x) *
          deriv (fun Y ↦ e₀ * z_k * Φ Y + kBT * Real.log (Ck Y / C₀))
            (physicalCoord a₀ b₀ x) := by
  have hlen : b₀ - a₀ ≠ 0 := (sub_pos.mpr hab).ne'
  have hmu :
      (fun y ↦ (1 / kBT) * (e₀ * z_k * Φ (physicalCoord a₀ b₀ y) +
          kBT * Real.log (Ck (physicalCoord a₀ b₀ y) / C₀))) =
        idealChemPotential z_k
          (fun y ↦ (e₀ / kBT) * Φ (physicalCoord a₀ b₀ y))
          (fun y ↦ Ck (physicalCoord a₀ b₀ y) / C₀) := by
    ext y
    simp only [idealChemPotential_apply]
    field_simp [hkBT]
  have hmu_deriv :
      deriv (idealChemPotential z_k
          (fun y ↦ (e₀ / kBT) * Φ (physicalCoord a₀ b₀ y))
          (fun y ↦ Ck (physicalCoord a₀ b₀ y) / C₀)) x =
        ((b₀ - a₀) / kBT) *
          deriv (fun Y ↦ e₀ * z_k * Φ Y + kBT * Real.log (Ck Y / C₀))
            (physicalCoord a₀ b₀ x) := by
    rw [← hmu, deriv_const_mul_field,
      deriv_comp_physicalCoord hab.ne
        (fun Y ↦ e₀ * z_k * Φ Y + kBT * Real.log (Ck Y / C₀)) x]
    ring
  rw [hmu_deriv]
  have hdenom : (b₀ - a₀) * C₀ * Dk ≠ 0 := mul_ne_zero (mul_ne_zero hlen hC₀) hdk
  have hlhs : -(Jk (physicalCoord a₀ b₀ x) / ((b₀ - a₀) * C₀ * Dk)) =
      (1 / ((b₀ - a₀) * C₀ * Dk)) * (-Jk (physicalCoord a₀ b₀ x)) := by ring
  have hrhs :
      (A (physicalCoord a₀ b₀ x) / (b₀ - a₀) ^ 2) * (Ck (physicalCoord a₀ b₀ x) / C₀) *
          (((b₀ - a₀) / kBT) *
            deriv (fun Y ↦ e₀ * z_k * Φ Y + kBT * Real.log (Ck Y / C₀))
              (physicalCoord a₀ b₀ x)) =
        (1 / ((b₀ - a₀) * C₀ * Dk)) *
          ((1 / kBT) * Dk * A (physicalCoord a₀ b₀ x) * Ck (physicalCoord a₀ b₀ x) *
            deriv (fun Y ↦ e₀ * z_k * Φ Y + kBT * Real.log (Ck Y / C₀))
              (physicalCoord a₀ b₀ x)) := by
    field_simp [hlen, hC₀, hkBT, hdk]
  rw [hlhs, hrhs]
  exact mul_right_inj' (one_div_ne_zero hdenom)

/-- Exact equivalence between the dimensionless steady classical PNP equations on `[0, 1]` and the
dimensional steady quasi-one-dimensional PNP equations on `[a₀, b₀]` with spatially constant
relative permittivity `εr`, constant species diffusion coefficients `Dconst k`, and dimensional
ideal electrochemical potential `μ k Y = e₀ * z k * Φ Y + kBT * ln (C k Y / C₀)`. -/
theorem isDimensionlessSteadyPNP_iff_rescaled {n : ℕ} {a₀ b₀ εr ε₀ e₀ kBT C₀ ε : ℝ}
    (hab : a₀ < b₀) (he₀ : e₀ ≠ 0) (hkBT : kBT ≠ 0) (hC₀ : C₀ ≠ 0)
    (hε : ε ^ 2 = debyeRatioSq εr ε₀ kBT e₀ a₀ b₀ C₀)
    {Dconst : Fin n → ℝ} (hD : ∀ k : Fin n, Dconst k ≠ 0)
    (A Qperm : ℝ → ℝ) (z : Fin n → ℝ) (Φ : ℝ → ℝ) (C Jdim : Fin n → ℝ → ℝ) :
    IsDimensionlessSteadyPNP n ε
        (fun x ↦ A (physicalCoord a₀ b₀ x) / (b₀ - a₀) ^ 2)
        (fun x ↦ Qperm (physicalCoord a₀ b₀ x) / C₀)
        z
        (fun x ↦ (e₀ / kBT) * Φ (physicalCoord a₀ b₀ x))
        (fun k x ↦ C k (physicalCoord a₀ b₀ x) / C₀)
        (fun k x ↦ Jdim k (physicalCoord a₀ b₀ x) / ((b₀ - a₀) * C₀ * Dconst k)) ↔
      IsDimensionalSteadyPNP n a₀ b₀ ε₀ e₀ kBT A (fun _ ↦ εr) Qperm z
        (fun k _ ↦ Dconst k) Φ C
        (fun k Y ↦ e₀ * z k * Φ Y + kBT * Real.log (C k Y / C₀)) Jdim := by
  have hlen : b₀ - a₀ ≠ 0 := (sub_pos.mpr hab).ne'
  have h_flux_zero_pt : ∀ (k : Fin n) (x : ℝ),
      deriv (fun y ↦ Jdim k (physicalCoord a₀ b₀ y) / ((b₀ - a₀) * C₀ * Dconst k)) x = 0 ↔
        deriv (Jdim k) (physicalCoord a₀ b₀ x) = 0 := by
    intro k x
    have h_eq : (fun y ↦ Jdim k (physicalCoord a₀ b₀ y) / ((b₀ - a₀) * C₀ * Dconst k)) =
        fun y ↦ (1 / ((b₀ - a₀) * C₀ * Dconst k)) * Jdim k (physicalCoord a₀ b₀ y) := by
      ext y; ring
    rw [h_eq, deriv_const_mul_field, deriv_comp_physicalCoord hab.ne, ← mul_assoc]
    exact mul_eq_zero_iff_left
      (mul_ne_zero (one_div_ne_zero (mul_ne_zero (mul_ne_zero hlen hC₀) (hD k))) hlen)
  constructor
  · intro hdimless X hX
    obtain ⟨h1, h2, h3⟩ :=
      hdimless (rescaledCoord a₀ b₀ X) ((rescaledCoord_mem_Icc_iff hab).mpr hX)
    refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · simpa [physicalCoord_rescaledCoord hab.ne] using
        (poisson_rescaled_iff hab he₀ hkBT hC₀ hε A Qperm z Φ C (rescaledCoord a₀ b₀ X)).mp h1
    · simpa [physicalCoord_rescaledCoord hab.ne] using
        (h_flux_zero_pt k (rescaledCoord a₀ b₀ X)).mp (h2 k)
    · simpa [physicalCoord_rescaledCoord hab.ne] using
        (nernstPlanck_rescaled_iff hab hkBT hC₀ (hD k) A Φ (C k) (Jdim k)
          (rescaledCoord a₀ b₀ X)).mp (h3 k)
  · intro hdim x hx
    obtain ⟨h1, h2, h3⟩ := hdim (physicalCoord a₀ b₀ x) ((physicalCoord_mem_Icc_iff hab).mpr hx)
    exact ⟨(poisson_rescaled_iff hab he₀ hkBT hC₀ hε A Qperm z Φ C x).mpr h1,
      fun k ↦ (h_flux_zero_pt k x).mpr (h2 k),
      fun k ↦ (nernstPlanck_rescaled_iff hab hkBT hC₀ (hD k) A Φ (C k) (Jdim k) x).mpr (h3 k)⟩

/-- Exact equivalence between dimensionless Dirichlet boundary values on `[0, 1]` and dimensional
Dirichlet boundary values on `[a₀, b₀]` under rescaling. -/
theorem hasDimensionlessBoundaryValues_iff_rescaled {n : ℕ} {a₀ b₀ e₀ kBT C₀ Vdim : ℝ}
    (he₀ : e₀ ≠ 0) (hkBT : kBT ≠ 0) (hC₀ : C₀ ≠ 0)
    (Ldim Rdim : Fin n → ℝ) (Φ : ℝ → ℝ) (C : Fin n → ℝ → ℝ) :
    HasDimensionlessBoundaryValues n ((e₀ / kBT) * Vdim)
        (fun k ↦ Ldim k / C₀) (fun k ↦ Rdim k / C₀)
        (fun x ↦ (e₀ / kBT) * Φ (physicalCoord a₀ b₀ x))
        (fun k x ↦ C k (physicalCoord a₀ b₀ x) / C₀) ↔
      HasDimensionalBoundaryValues n a₀ b₀ Vdim Ldim Rdim Φ C := by
  have hscale : e₀ / kBT ≠ 0 := div_ne_zero he₀ hkBT
  simp only [hasDimensionlessBoundaryValues_iff, hasDimensionalBoundaryValues_iff,
    physicalCoord_zero, physicalCoord_one, mul_right_inj' hscale, mul_eq_zero,
    div_left_inj₀ hC₀, hscale, false_or]

/-! ### Channel Geometry and Cumulative Inverse-Area Integral $H(x)$ -/

/-- Geometry of a dimensionless quasi-one-dimensional ion channel on `[0, 1]`, consisting of
interface locations `a` and `b` bounding the permanent-charge region `(a, b)` together with the
dimensionless cross-sectional area profile `crossSection`. -/
@[ext]
structure ChannelGeometry where
  /-- Left endpoint `a` of the permanent-charge region `(a, b)`. -/
  a : ℝ
  /-- Right endpoint `b` of the permanent-charge region `(a, b)`. -/
  b : ℝ
  /-- Dimensionless cross-sectional area profile `h : ℝ → ℝ`. -/
  crossSection : ℝ → ℝ

/-- Regularity conditions on a channel geometry: `0 < a < b < 1`, continuity of `crossSection`
on `[0, 1]`, and strict positivity of `crossSection` on `[0, 1]`. -/
def ChannelGeometry.IsRegular (G : ChannelGeometry) : Prop :=
  0 < G.a ∧ G.a < G.b ∧ G.b < 1 ∧
    ContinuousOn G.crossSection (Set.Icc 0 1) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < G.crossSection s

theorem ChannelGeometry.isRegular_def (G : ChannelGeometry) :
    G.IsRegular ↔
      0 < G.a ∧ G.a < G.b ∧ G.b < 1 ∧
        ContinuousOn G.crossSection (Set.Icc 0 1) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < G.crossSection s := by
  rfl

@[simp, grind =]
theorem ChannelGeometry.isRegular_iff {G : ChannelGeometry} :
    G.IsRegular ↔
      0 < G.a ∧ G.a < G.b ∧ G.b < 1 ∧
        ContinuousOn G.crossSection (Set.Icc 0 1) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < G.crossSection s := by
  rfl

theorem ChannelGeometry.IsRegular.a_pos {G : ChannelGeometry} (hG : G.IsRegular) : 0 < G.a := hG.1
theorem ChannelGeometry.IsRegular.a_lt_b {G : ChannelGeometry} (hG : G.IsRegular) : G.a < G.b :=
  hG.2.1
theorem ChannelGeometry.IsRegular.b_lt_one {G : ChannelGeometry} (hG : G.IsRegular) : G.b < 1 :=
  hG.2.2.1
theorem ChannelGeometry.IsRegular.a_lt_one {G : ChannelGeometry} (hG : G.IsRegular) : G.a < 1 :=
  hG.a_lt_b.trans hG.b_lt_one
theorem ChannelGeometry.IsRegular.b_pos {G : ChannelGeometry} (hG : G.IsRegular) : 0 < G.b :=
  hG.a_pos.trans hG.a_lt_b
theorem ChannelGeometry.IsRegular.a_mem_Icc {G : ChannelGeometry} (hG : G.IsRegular) :
    G.a ∈ Set.Icc (0 : ℝ) 1 := ⟨hG.a_pos.le, hG.a_lt_one.le⟩
theorem ChannelGeometry.IsRegular.b_mem_Icc {G : ChannelGeometry} (hG : G.IsRegular) :
    G.b ∈ Set.Icc (0 : ℝ) 1 := ⟨hG.b_pos.le, hG.b_lt_one.le⟩
theorem ChannelGeometry.IsRegular.continuousOn_crossSection {G : ChannelGeometry}
    (hG : G.IsRegular) : ContinuousOn G.crossSection (Set.Icc 0 1) := hG.2.2.2.1
theorem ChannelGeometry.IsRegular.crossSection_pos {G : ChannelGeometry} (hG : G.IsRegular)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < G.crossSection s := hG.2.2.2.2 s hs
theorem ChannelGeometry.IsRegular.continuousOn_inv_crossSection {G : ChannelGeometry}
    (hG : G.IsRegular) : ContinuousOn (fun s ↦ (G.crossSection s)⁻¹) (Set.Icc 0 1) :=
  hG.continuousOn_crossSection.inv₀ (fun _ hs ↦ (hG.crossSection_pos hs).ne')

/-- Cumulative inverse cross-sectional area integral `H(x) = ∫ s in 0..x, (h(s))⁻¹`. -/
def ChannelGeometry.cumInvArea (G : ChannelGeometry) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, (G.crossSection s)⁻¹

theorem ChannelGeometry.cumInvArea_def (G : ChannelGeometry) (x : ℝ) :
    G.cumInvArea x = ∫ s in (0 : ℝ)..x, (G.crossSection s)⁻¹ := by rfl

/-- Geometric ratio `α = H(a) / H(1)` of cumulative inverse area up to `x = a`. -/
def ChannelGeometry.alpha (G : ChannelGeometry) : ℝ :=
  G.cumInvArea G.a / G.cumInvArea 1

theorem ChannelGeometry.alpha_def (G : ChannelGeometry) :
    G.alpha = G.cumInvArea G.a / G.cumInvArea 1 := by rfl

/-- Geometric ratio `β = H(b) / H(1)` of cumulative inverse area up to `x = b`. -/
def ChannelGeometry.beta (G : ChannelGeometry) : ℝ :=
  G.cumInvArea G.b / G.cumInvArea 1

theorem ChannelGeometry.beta_def (G : ChannelGeometry) :
    G.beta = G.cumInvArea G.b / G.cumInvArea 1 := by rfl

@[simp, grind =]
theorem ChannelGeometry.cumInvArea_zero (G : ChannelGeometry) : G.cumInvArea 0 = 0 := by
  simp [ChannelGeometry.cumInvArea]

/-- `G.cumInvArea` is strictly increasing on `[0, 1]` for any regular channel geometry `G`. -/
theorem ChannelGeometry.cumInvArea_strictMonoOn {G : ChannelGeometry} (hG : G.IsRegular) :
    StrictMonoOn G.cumInvArea (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hcont := hG.continuousOn_inv_crossSection
  have hint_0x : IntervalIntegrable (fun s ↦ (G.crossSection s)⁻¹) MeasureTheory.volume 0 x := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hx.1]
    exact fun s hs ↦ ⟨hs.1, hs.2.trans hx.2⟩
  have hint_xy : IntervalIntegrable (fun s ↦ (G.crossSection s)⁻¹) MeasureTheory.volume x y := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hxy.le]
    exact fun s hs ↦ ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩
  have hsplit : G.cumInvArea y = G.cumInvArea x + ∫ s in x..y, (G.crossSection s)⁻¹ := by
    simpa [ChannelGeometry.cumInvArea] using
      (intervalIntegral.integral_add_adjacent_intervals hint_0x hint_xy).symm
  have hcont_xy : ContinuousOn (fun s ↦ (G.crossSection s)⁻¹) (Set.Icc x y) :=
    hcont.mono fun s hs ↦ ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩
  have hpos : 0 < ∫ s in x..y, (G.crossSection s)⁻¹ := by
    refine intervalIntegral.integral_pos hxy hcont_xy
      (fun s hs ↦ inv_nonneg.mpr (hG.crossSection_pos ⟨hx.1.trans hs.1.le, hs.2.trans hy.2⟩).le) ?_
    exact ⟨x, Set.left_mem_Icc.mpr hxy.le, inv_pos.mpr (hG.crossSection_pos hx)⟩
  linarith

/-- Strict positivity `0 < H(a)` for a regular channel geometry. -/
theorem ChannelGeometry.cumInvArea_a_pos {G : ChannelGeometry} (hG : G.IsRegular) :
    0 < G.cumInvArea G.a := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  simpa using G.cumInvArea_strictMonoOn hG h0 hG.a_mem_Icc hG.a_pos

/-- Strict inequality `H(a) < H(b)` for a regular channel geometry. -/
theorem ChannelGeometry.cumInvArea_a_lt_b {G : ChannelGeometry} (hG : G.IsRegular) :
    G.cumInvArea G.a < G.cumInvArea G.b :=
  G.cumInvArea_strictMonoOn hG hG.a_mem_Icc hG.b_mem_Icc hG.a_lt_b

/-- Strict inequality `H(b) < H(1)` for a regular channel geometry. -/
theorem ChannelGeometry.cumInvArea_b_lt_one {G : ChannelGeometry} (hG : G.IsRegular) :
    G.cumInvArea G.b < G.cumInvArea 1 :=
  G.cumInvArea_strictMonoOn hG hG.b_mem_Icc ⟨zero_le_one, le_rfl⟩ hG.b_lt_one

/-- Strict positivity `0 < H(b)` for a regular channel geometry. -/
theorem ChannelGeometry.cumInvArea_b_pos {G : ChannelGeometry} (hG : G.IsRegular) :
    0 < G.cumInvArea G.b :=
  (G.cumInvArea_a_pos hG).trans (G.cumInvArea_a_lt_b hG)

/-- Strict inequality `H(a) < H(1)` for a regular channel geometry. -/
theorem ChannelGeometry.cumInvArea_a_lt_one {G : ChannelGeometry} (hG : G.IsRegular) :
    G.cumInvArea G.a < G.cumInvArea 1 :=
  (G.cumInvArea_a_lt_b hG).trans (G.cumInvArea_b_lt_one hG)

/-- Strict positivity `0 < H(1)` for a regular channel geometry. -/
theorem ChannelGeometry.cumInvArea_one_pos {G : ChannelGeometry} (hG : G.IsRegular) :
    0 < G.cumInvArea 1 :=
  (G.cumInvArea_b_pos hG).trans (G.cumInvArea_b_lt_one hG)

/-- Strict positivity `0 < α` for a regular channel geometry. -/
theorem ChannelGeometry.alpha_pos {G : ChannelGeometry} (hG : G.IsRegular) : 0 < G.alpha :=
  div_pos (G.cumInvArea_a_pos hG) (G.cumInvArea_one_pos hG)

/-- Strict inequality `α < β` for a regular channel geometry. -/
theorem ChannelGeometry.alpha_lt_beta {G : ChannelGeometry} (hG : G.IsRegular) :
    G.alpha < G.beta :=
  div_lt_div_of_pos_right (G.cumInvArea_a_lt_b hG) (G.cumInvArea_one_pos hG)

/-- Strict inequality `β < 1` for a regular channel geometry. -/
theorem ChannelGeometry.beta_lt_one {G : ChannelGeometry} (hG : G.IsRegular) : G.beta < 1 :=
  (div_lt_one (G.cumInvArea_one_pos hG)).mpr (G.cumInvArea_b_lt_one hG)

/-- Strict inequality `α < 1` for a regular channel geometry. -/
theorem ChannelGeometry.alpha_lt_one {G : ChannelGeometry} (hG : G.IsRegular) : G.alpha < 1 :=
  (G.alpha_lt_beta hG).trans (G.beta_lt_one hG)

/-- Strict positivity `0 < β` for a regular channel geometry. -/
theorem ChannelGeometry.beta_pos {G : ChannelGeometry} (hG : G.IsRegular) : 0 < G.beta :=
  (G.alpha_pos hG).trans (G.alpha_lt_beta hG)

/-- Strict positivity `0 < 1 - α` for a regular channel geometry. -/
theorem ChannelGeometry.one_sub_alpha_pos {G : ChannelGeometry} (hG : G.IsRegular) :
    0 < 1 - G.alpha :=
  sub_pos.mpr (G.alpha_lt_one hG)

/-- Strict positivity `0 < β - α` for a regular channel geometry. -/
theorem ChannelGeometry.beta_sub_alpha_pos {G : ChannelGeometry} (hG : G.IsRegular) :
    0 < G.beta - G.alpha :=
  sub_pos.mpr (G.alpha_lt_beta hG)

/-- Strict positivity `0 < 1 - β` for a regular channel geometry. -/
theorem ChannelGeometry.one_sub_beta_pos {G : ChannelGeometry} (hG : G.IsRegular) :
    0 < 1 - G.beta :=
  sub_pos.mpr (G.beta_lt_one hG)

/-- Identity `α * H(1) = H(a)` for a regular channel geometry. -/
theorem ChannelGeometry.alpha_mul_cumInvArea_one {G : ChannelGeometry} (hG : G.IsRegular) :
    G.alpha * G.cumInvArea 1 = G.cumInvArea G.a :=
  div_mul_cancel₀ (G.cumInvArea G.a) (G.cumInvArea_one_pos hG).ne'

/-- Identity `β * H(1) = H(b)` for a regular channel geometry. -/
theorem ChannelGeometry.beta_mul_cumInvArea_one {G : ChannelGeometry} (hG : G.IsRegular) :
    G.beta * G.cumInvArea 1 = G.cumInvArea G.b :=
  div_mul_cancel₀ (G.cumInvArea G.b) (G.cumInvArea_one_pos hG).ne'

/-- Identity `(1 - α) * H(1) = H(1) - H(a)` for a regular channel geometry. -/
theorem ChannelGeometry.one_sub_alpha_mul_cumInvArea_one {G : ChannelGeometry} (hG : G.IsRegular) :
    (1 - G.alpha) * G.cumInvArea 1 = G.cumInvArea 1 - G.cumInvArea G.a := by
  rw [sub_mul, one_mul, G.alpha_mul_cumInvArea_one hG]

/-- Identity `(1 - β) * H(1) = H(1) - H(b)` for a regular channel geometry. -/
theorem ChannelGeometry.one_sub_beta_mul_cumInvArea_one {G : ChannelGeometry} (hG : G.IsRegular) :
    (1 - G.beta) * G.cumInvArea 1 = G.cumInvArea 1 - G.cumInvArea G.b := by
  rw [sub_mul, one_mul, G.beta_mul_cumInvArea_one hG]

/-- Identity `(β - α) * H(1) = H(b) - H(a)` for a regular channel geometry. -/
theorem ChannelGeometry.beta_sub_alpha_mul_cumInvArea_one {G : ChannelGeometry}
    (hG : G.IsRegular) :
    (G.beta - G.alpha) * G.cumInvArea 1 = G.cumInvArea G.b - G.cumInvArea G.a := by
  rw [sub_mul, G.beta_mul_cumInvArea_one hG, G.alpha_mul_cumInvArea_one hG]

/-- Non-uniform exponential horn channel geometry on `[0, 1]` with cross-section
`s ↦ exp (γ * s)` and permanent-charge endpoints `a` and `b`. -/
def expHornChannel (γ a b : ℝ) : ChannelGeometry where
  a := a
  b := b
  crossSection s := Real.exp (γ * s)

theorem expHornChannel_def (γ a b : ℝ) :
    expHornChannel γ a b = ⟨a, b, fun s ↦ Real.exp (γ * s)⟩ := by rfl

@[simp, grind =]
theorem expHornChannel_a (γ a b : ℝ) : (expHornChannel γ a b).a = a := by rfl

@[simp, grind =]
theorem expHornChannel_b (γ a b : ℝ) : (expHornChannel γ a b).b = b := by rfl

@[simp, grind =]
theorem expHornChannel_crossSection (γ a b s : ℝ) :
    (expHornChannel γ a b).crossSection s = Real.exp (γ * s) := by rfl

/-- `expHornChannel γ a b` is regular for any flare rate `γ : ℝ` and endpoints `0 < a < b < 1`. -/
theorem isRegular_expHornChannel {a b : ℝ} (γ : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (expHornChannel γ a b).IsRegular :=
  ⟨ha, hab, hb, (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun s _ ↦ Real.exp_pos (γ * s)⟩

/-- Closed-form cumulative inverse-area integral `(1 - exp (-γ * x)) / γ` for `expHornChannel`
when `γ ≠ 0`. -/
theorem cumInvArea_expHornChannel {γ : ℝ} (hγ : γ ≠ 0) (a b x : ℝ) :
    (expHornChannel γ a b).cumInvArea x = (1 - Real.exp (-γ * x)) / γ := by
  rw [ChannelGeometry.cumInvArea_def]
  have hfun : (fun s ↦ ((expHornChannel γ a b).crossSection s)⁻¹) =
      fun s ↦ Real.exp (-γ * s) := by
    ext s
    simp [expHornChannel_crossSection, neg_mul, Real.exp_neg]
  rw [hfun]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t ↦ -Real.exp (-γ * t) / γ) (Real.exp (-γ * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun t ↦ -γ * t) (-γ) s := by
      simpa using (hasDerivAt_id s).const_mul (-γ)
    have h2 : HasDerivAt (fun t ↦ -Real.exp (-γ * t) / γ)
        (-(Real.exp (-γ * s) * (-γ)) / γ) s :=
      ((Real.hasDerivAt_exp (-γ * s)).comp s h1).neg.div_const γ
    have hval : -(Real.exp (-γ * s) * (-γ)) / γ = Real.exp (-γ * s) := by field_simp [hγ]
    rwa [hval] at h2
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-γ * s)) MeasureTheory.volume 0 x :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

@[simp, grind =]
theorem cumInvArea_expHornChannel_zero (a b x : ℝ) :
    (expHornChannel 0 a b).cumInvArea x = x := by
  simp [ChannelGeometry.cumInvArea_def]

/-! ### Two-Species Electroneutral Bath Boundary Parameters -/

/-- Two-species electroneutral bath boundary parameters consisting of cation valence `z₁`,
anion valence `z₂`, scaled left and right ionic strengths `L = z₁ L₁ = -z₂ L₂` and
`R = z₁ R₁ = -z₂ R₂`, and dimensionless transmembrane voltage `V`. -/
@[ext]
structure TwoSpeciesBoundary where
  /-- Cation valence `z₁`. -/
  z₁ : ℝ
  /-- Anion valence `z₂`. -/
  z₂ : ℝ
  /-- Scaled left bath charge strength `L = z₁ c₁^L = -z₂ c₂^L`. -/
  L : ℝ
  /-- Scaled right bath charge strength `R = z₁ c₁^R = -z₂ c₂^R`. -/
  R : ℝ
  /-- Dimensionless left-electrode potential `V`. -/
  V : ℝ

/-- Left boundary potential `φ^L = V`. -/
def TwoSpeciesBoundary.φL (B : TwoSpeciesBoundary) : ℝ := B.V

/-- Right boundary potential `φ^R = 0`. -/
def TwoSpeciesBoundary.φR (_B : TwoSpeciesBoundary) : ℝ := 0

/-- Left bath cation concentration `c₁^L = L / z₁`. -/
def TwoSpeciesBoundary.c₁L (B : TwoSpeciesBoundary) : ℝ := B.L / B.z₁

/-- Left bath anion concentration `c₂^L = -L / z₂`. -/
def TwoSpeciesBoundary.c₂L (B : TwoSpeciesBoundary) : ℝ := -B.L / B.z₂

/-- Right bath cation concentration `c₁^R = R / z₁`. -/
def TwoSpeciesBoundary.c₁R (B : TwoSpeciesBoundary) : ℝ := B.R / B.z₁

/-- Right bath anion concentration `c₂^R = -R / z₂`. -/
def TwoSpeciesBoundary.c₂R (B : TwoSpeciesBoundary) : ℝ := -B.R / B.z₂

theorem TwoSpeciesBoundary.φL_def (B : TwoSpeciesBoundary) : B.φL = B.V := by rfl
theorem TwoSpeciesBoundary.φR_def (B : TwoSpeciesBoundary) : B.φR = 0 := by rfl
theorem TwoSpeciesBoundary.c₁L_def (B : TwoSpeciesBoundary) : B.c₁L = B.L / B.z₁ := by rfl
theorem TwoSpeciesBoundary.c₂L_def (B : TwoSpeciesBoundary) : B.c₂L = -B.L / B.z₂ := by rfl
theorem TwoSpeciesBoundary.c₁R_def (B : TwoSpeciesBoundary) : B.c₁R = B.R / B.z₁ := by rfl
theorem TwoSpeciesBoundary.c₂R_def (B : TwoSpeciesBoundary) : B.c₂R = -B.R / B.z₂ := by rfl

@[simp, grind =]
theorem TwoSpeciesBoundary.φL_eq (B : TwoSpeciesBoundary) : B.φL = B.V := by rfl

@[simp, grind =]
theorem TwoSpeciesBoundary.φR_eq (B : TwoSpeciesBoundary) : B.φR = 0 := by rfl

/-- Physical sign conditions on two-species bath parameters: `z₂ < 0 < z₁`, `0 < L`, `0 < R`. -/
def TwoSpeciesBoundary.IsPhysical (B : TwoSpeciesBoundary) : Prop :=
  B.z₂ < 0 ∧ 0 < B.z₁ ∧ 0 < B.L ∧ 0 < B.R

theorem TwoSpeciesBoundary.isPhysical_def (B : TwoSpeciesBoundary) :
    B.IsPhysical ↔ B.z₂ < 0 ∧ 0 < B.z₁ ∧ 0 < B.L ∧ 0 < B.R := by rfl

@[simp, grind =]
theorem TwoSpeciesBoundary.isPhysical_iff {B : TwoSpeciesBoundary} :
    B.IsPhysical ↔ B.z₂ < 0 ∧ 0 < B.z₁ ∧ 0 < B.L ∧ 0 < B.R := by rfl

theorem TwoSpeciesBoundary.IsPhysical.z₂_neg {B : TwoSpeciesBoundary} (hB : B.IsPhysical) :
    B.z₂ < 0 := hB.1
theorem TwoSpeciesBoundary.IsPhysical.z₁_pos {B : TwoSpeciesBoundary} (hB : B.IsPhysical) :
    0 < B.z₁ := hB.2.1
theorem TwoSpeciesBoundary.IsPhysical.L_pos {B : TwoSpeciesBoundary} (hB : B.IsPhysical) :
    0 < B.L := hB.2.2.1
theorem TwoSpeciesBoundary.IsPhysical.R_pos {B : TwoSpeciesBoundary} (hB : B.IsPhysical) :
    0 < B.R := hB.2.2.2

/-- Strict positivity `0 < z₁ - z₂` under physical two-species bath conditions. -/
theorem TwoSpeciesBoundary.z₁_sub_z₂_pos {B : TwoSpeciesBoundary} (hB : B.IsPhysical) :
    0 < B.z₁ - B.z₂ :=
  sub_pos.mpr (hB.z₂_neg.trans hB.z₁_pos)

/-- Strict positivity `0 < c₁^L` under physical two-species bath conditions. -/
theorem TwoSpeciesBoundary.c₁L_pos {B : TwoSpeciesBoundary} (hB : B.IsPhysical) : 0 < B.c₁L :=
  div_pos hB.L_pos hB.z₁_pos

/-- Strict positivity `0 < c₂^L` under physical two-species bath conditions. -/
theorem TwoSpeciesBoundary.c₂L_pos {B : TwoSpeciesBoundary} (hB : B.IsPhysical) : 0 < B.c₂L :=
  div_pos_of_neg_of_neg (neg_neg_of_pos hB.L_pos) hB.z₂_neg

/-- Strict positivity `0 < c₁^R` under physical two-species bath conditions. -/
theorem TwoSpeciesBoundary.c₁R_pos {B : TwoSpeciesBoundary} (hB : B.IsPhysical) : 0 < B.c₁R :=
  div_pos hB.R_pos hB.z₁_pos

/-- Strict positivity `0 < c₂^R` under physical two-species bath conditions. -/
theorem TwoSpeciesBoundary.c₂R_pos {B : TwoSpeciesBoundary} (hB : B.IsPhysical) : 0 < B.c₂R :=
  div_pos_of_neg_of_neg (neg_neg_of_pos hB.R_pos) hB.z₂_neg

/-- Proportionality `c₂^L = -(z₁ / z₂) * c₁^L` when `z₁ ≠ 0`. -/
theorem TwoSpeciesBoundary.c₂L_eq_neg_div_mul_c₁L (B : TwoSpeciesBoundary) (hz₁ : B.z₁ ≠ 0) :
    B.c₂L = -(B.z₁ / B.z₂) * B.c₁L := by
  rw [B.c₂L_def, B.c₁L_def]; field_simp [hz₁]

/-- Proportionality `c₂^R = -(z₁ / z₂) * c₁^R` when `z₁ ≠ 0`. -/
theorem TwoSpeciesBoundary.c₂R_eq_neg_div_mul_c₁R (B : TwoSpeciesBoundary) (hz₁ : B.z₁ ≠ 0) :
    B.c₂R = -(B.z₁ / B.z₂) * B.c₁R := by
  rw [B.c₂R_def, B.c₁R_def]; field_simp [hz₁]

/-- Left bath electroneutrality `z₁ * c₁^L + z₂ * c₂^L = 0` under physical bath conditions. -/
theorem TwoSpeciesBoundary.electroneutral_left {B : TwoSpeciesBoundary} (hB : B.IsPhysical) :
    B.z₁ * B.c₁L + B.z₂ * B.c₂L = 0 := by
  rw [B.c₁L_def, B.c₂L_def]
  have hz₁ : B.z₁ ≠ 0 := hB.z₁_pos.ne'
  have hz₂ : B.z₂ ≠ 0 := hB.z₂_neg.ne
  field_simp [hz₁, hz₂]; ring

/-- Right bath electroneutrality `z₁ * c₁^R + z₂ * c₂^R = 0` under physical bath conditions. -/
theorem TwoSpeciesBoundary.electroneutral_right {B : TwoSpeciesBoundary} (hB : B.IsPhysical) :
    B.z₁ * B.c₁R + B.z₂ * B.c₂R = 0 := by
  rw [B.c₁R_def, B.c₂R_def]
  have hz₁ : B.z₁ ≠ 0 := hB.z₁_pos.ne'
  have hz₂ : B.z₂ ≠ 0 := hB.z₂_neg.ne
  field_simp [hz₁, hz₂]; ring

/-! ### Governing Algebraic State and Layer Matching Expressions -/

/-- Eleven-component state `(φ^a, φ^b, φ^{a,m}, φ^{b,m}, c₁^a, c₂^a, c₁^b, c₂^b, y, J₁, J₂)` of
the singular governing algebraic reduction for a two-species ion channel with piecewise-constant
permanent charge. -/
@[ext]
structure GoverningState where
  /-- Electric potential `φ^a` at `x = a`. -/
  φa : ℝ
  /-- Electric potential `φ^b` at `x = b`. -/
  φb : ℝ
  /-- Middle-layer limiting electric potential `φ^{a,m}` at `x = a⁺`. -/
  φam : ℝ
  /-- Middle-layer limiting electric potential `φ^{b,m}` at `x = b⁻`. -/
  φbm : ℝ
  /-- Cation concentration `c₁^a` at `x = a`. -/
  c₁a : ℝ
  /-- Anion concentration `c₂^a` at `x = a`. -/
  c₂a : ℝ
  /-- Cation concentration `c₁^b` at `x = b`. -/
  c₁b : ℝ
  /-- Anion concentration `c₂^b` at `x = b`. -/
  c₂b : ℝ
  /-- Auxiliary positive transit variable `y` across `(a, b)`. -/
  y : ℝ
  /-- Dimensionless cation flux `J₁`. -/
  J₁ : ℝ
  /-- Dimensionless anion flux `J₂`. -/
  J₂ : ℝ

/-- Left-layer limiting electric potential `φ^{a,l}` at `x = a⁻`. -/
def GoverningState.φal (u : GoverningState) (z₁ z₂ : ℝ) : ℝ :=
  u.φa - (1 / (z₁ - z₂)) * Real.log ((-z₂ * u.c₂a) / (z₁ * u.c₁a))

/-- Right-layer limiting electric potential `φ^{b,r}` at `x = b⁺`. -/
def GoverningState.φbr (u : GoverningState) (z₁ z₂ : ℝ) : ℝ :=
  u.φb - (1 / (z₁ - z₂)) * Real.log ((-z₂ * u.c₂b) / (z₁ * u.c₁b))

/-- Left-layer limiting cation concentration `c₁^{a,l}` at `x = a⁻`. -/
def GoverningState.c₁al (u : GoverningState) (z₁ z₂ : ℝ) : ℝ :=
  (1 / z₁) * (z₁ * u.c₁a) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * u.c₂a) ^ (z₁ / (z₁ - z₂))

/-- Left-layer limiting anion concentration `c₂^{a,l}` at `x = a⁻`. -/
def GoverningState.c₂al (u : GoverningState) (z₁ z₂ : ℝ) : ℝ :=
  -(1 / z₂) * (z₁ * u.c₁a) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * u.c₂a) ^ (z₁ / (z₁ - z₂))

/-- Right-layer limiting cation concentration `c₁^{b,r}` at `x = b⁺`. -/
def GoverningState.c₁br (u : GoverningState) (z₁ z₂ : ℝ) : ℝ :=
  (1 / z₁) * (z₁ * u.c₁b) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * u.c₂b) ^ (z₁ / (z₁ - z₂))

/-- Right-layer limiting anion concentration `c₂^{b,r}` at `x = b⁺`. -/
def GoverningState.c₂br (u : GoverningState) (z₁ z₂ : ℝ) : ℝ :=
  -(1 / z₂) * (z₁ * u.c₁b) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * u.c₂b) ^ (z₁ / (z₁ - z₂))

/-- Middle-layer limiting cation concentration `c₁^{a,m}` at `x = a⁺`. -/
def GoverningState.c₁am (u : GoverningState) (z₁ : ℝ) : ℝ :=
  Real.exp (z₁ * (u.φa - u.φam)) * u.c₁a

/-- Middle-layer limiting cation concentration `c₁^{b,m}` at `x = b⁻`. -/
def GoverningState.c₁bm (u : GoverningState) (z₁ : ℝ) : ℝ :=
  Real.exp (z₁ * (u.φb - u.φbm)) * u.c₁b

theorem GoverningState.φal_def (u : GoverningState) (z₁ z₂ : ℝ) :
    u.φal z₁ z₂ = u.φa - (1 / (z₁ - z₂)) * Real.log ((-z₂ * u.c₂a) / (z₁ * u.c₁a)) := by rfl

theorem GoverningState.φbr_def (u : GoverningState) (z₁ z₂ : ℝ) :
    u.φbr z₁ z₂ = u.φb - (1 / (z₁ - z₂)) * Real.log ((-z₂ * u.c₂b) / (z₁ * u.c₁b)) := by rfl

theorem GoverningState.c₁al_def (u : GoverningState) (z₁ z₂ : ℝ) :
    u.c₁al z₁ z₂ =
      (1 / z₁) * (z₁ * u.c₁a) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * u.c₂a) ^ (z₁ / (z₁ - z₂)) := by rfl

theorem GoverningState.c₂al_def (u : GoverningState) (z₁ z₂ : ℝ) :
    u.c₂al z₁ z₂ =
      -(1 / z₂) * (z₁ * u.c₁a) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * u.c₂a) ^ (z₁ / (z₁ - z₂)) := by rfl

theorem GoverningState.c₁br_def (u : GoverningState) (z₁ z₂ : ℝ) :
    u.c₁br z₁ z₂ =
      (1 / z₁) * (z₁ * u.c₁b) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * u.c₂b) ^ (z₁ / (z₁ - z₂)) := by rfl

theorem GoverningState.c₂br_def (u : GoverningState) (z₁ z₂ : ℝ) :
    u.c₂br z₁ z₂ =
      -(1 / z₂) * (z₁ * u.c₁b) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * u.c₂b) ^ (z₁ / (z₁ - z₂)) := by rfl

theorem GoverningState.c₁am_def (u : GoverningState) (z₁ : ℝ) :
    u.c₁am z₁ = Real.exp (z₁ * (u.φa - u.φam)) * u.c₁a := by rfl

theorem GoverningState.c₁bm_def (u : GoverningState) (z₁ : ℝ) :
    u.c₁bm z₁ = Real.exp (z₁ * (u.φb - u.φbm)) * u.c₁b := by rfl

/-- Strict positivity `0 < c₁^{a,l}` when `z₂ < 0 < z₁`, `0 < c₁^a`, and `0 < c₂^a`. -/
theorem GoverningState.c₁al_pos (u : GoverningState) {z₁ z₂ : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hc₁ : 0 < u.c₁a) (hc₂ : 0 < u.c₂a) :
    0 < u.c₁al z₁ z₂ := by
  rw [u.c₁al_def]
  exact mul_pos (mul_pos (one_div_pos.mpr hz₁) (Real.rpow_pos_of_pos (mul_pos hz₁ hc₁) _))
    (Real.rpow_pos_of_pos (mul_pos (neg_pos.mpr hz₂) hc₂) _)

/-- Strict positivity `0 < c₂^{a,l}` when `z₂ < 0 < z₁`, `0 < c₁^a`, and `0 < c₂^a`. -/
theorem GoverningState.c₂al_pos (u : GoverningState) {z₁ z₂ : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hc₁ : 0 < u.c₁a) (hc₂ : 0 < u.c₂a) :
    0 < u.c₂al z₁ z₂ := by
  rw [u.c₂al_def]
  exact mul_pos
    (mul_pos (neg_pos.mpr (one_div_neg.mpr hz₂)) (Real.rpow_pos_of_pos (mul_pos hz₁ hc₁) _))
    (Real.rpow_pos_of_pos (mul_pos (neg_pos.mpr hz₂) hc₂) _)

/-- Strict positivity `0 < c₁^{b,r}` when `z₂ < 0 < z₁`, `0 < c₁^b`, and `0 < c₂^b`. -/
theorem GoverningState.c₁br_pos (u : GoverningState) {z₁ z₂ : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hc₁ : 0 < u.c₁b) (hc₂ : 0 < u.c₂b) :
    0 < u.c₁br z₁ z₂ := by
  rw [u.c₁br_def]
  exact mul_pos (mul_pos (one_div_pos.mpr hz₁) (Real.rpow_pos_of_pos (mul_pos hz₁ hc₁) _))
    (Real.rpow_pos_of_pos (mul_pos (neg_pos.mpr hz₂) hc₂) _)

/-- Strict positivity `0 < c₂^{b,r}` when `z₂ < 0 < z₁`, `0 < c₁^b`, and `0 < c₂^b`. -/
theorem GoverningState.c₂br_pos (u : GoverningState) {z₁ z₂ : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hc₁ : 0 < u.c₁b) (hc₂ : 0 < u.c₂b) :
    0 < u.c₂br z₁ z₂ := by
  rw [u.c₂br_def]
  exact mul_pos
    (mul_pos (neg_pos.mpr (one_div_neg.mpr hz₂)) (Real.rpow_pos_of_pos (mul_pos hz₁ hc₁) _))
    (Real.rpow_pos_of_pos (mul_pos (neg_pos.mpr hz₂) hc₂) _)

/-- Strict positivity `0 < c₁^{a,m}` when `0 < c₁^a`. -/
theorem GoverningState.c₁am_pos (u : GoverningState) (z₁ : ℝ) (hc₁ : 0 < u.c₁a) :
    0 < u.c₁am z₁ :=
  mul_pos (Real.exp_pos _) hc₁

/-- Strict positivity `0 < c₁^{b,m}` when `0 < c₁^b`. -/
theorem GoverningState.c₁bm_pos (u : GoverningState) (z₁ : ℝ) (hc₁ : 0 < u.c₁b) :
    0 < u.c₁bm z₁ :=
  mul_pos (Real.exp_pos _) hc₁

/-- Proportionality `c₂^{a,l} = -(z₁ / z₂) * c₁^{a,l}` when `z₁ ≠ 0`. -/
theorem GoverningState.c₂al_eq_neg_div_mul_c₁al (u : GoverningState) {z₁ : ℝ} (hz₁ : z₁ ≠ 0)
    (z₂ : ℝ) : u.c₂al z₁ z₂ = -(z₁ / z₂) * u.c₁al z₁ z₂ := by
  rw [u.c₂al_def, u.c₁al_def]; field_simp [hz₁]

/-- Proportionality `c₂^{b,r} = -(z₁ / z₂) * c₁^{b,r}` when `z₁ ≠ 0`. -/
theorem GoverningState.c₂br_eq_neg_div_mul_c₁br (u : GoverningState) {z₁ : ℝ} (hz₁ : z₁ ≠ 0)
    (z₂ : ℝ) : u.c₂br z₁ z₂ = -(z₁ / z₂) * u.c₁br z₁ z₂ := by
  rw [u.c₂br_def, u.c₁br_def]; field_simp [hz₁]

/-- Left-layer electroneutrality `z₁ * c₁^{a,l} + z₂ * c₂^{a,l} = 0` when `z₁ ≠ 0` and `z₂ ≠ 0`. -/
theorem GoverningState.electroneutral_al (u : GoverningState) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    z₁ * u.c₁al z₁ z₂ + z₂ * u.c₂al z₁ z₂ = 0 := by
  rw [u.c₁al_def, u.c₂al_def]; field_simp [hz₁, hz₂]; ring

/-- Right-layer electroneutrality `z₁ * c₁^{b,r} + z₂ * c₂^{b,r} = 0` when `z₁ ≠ 0` and
`z₂ ≠ 0`. -/
theorem GoverningState.electroneutral_br (u : GoverningState) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    z₁ * u.c₁br z₁ z₂ + z₂ * u.c₂br z₁ z₂ = 0 := by
  rw [u.c₁br_def, u.c₂br_def]; field_simp [hz₁, hz₂]; ring

/-- When `-z₂ * c₂^a = z₁ * c₁^a` with `z₁ * c₁^a ≠ 0`, `φ^{a,l}` simplifies to `φ^a`. -/
theorem GoverningState.φal_eq_of_electroneutral (u : GoverningState) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ≠ 0) (hc₁ : u.c₁a ≠ 0) (helec : -z₂ * u.c₂a = z₁ * u.c₁a) :
    u.φal z₁ z₂ = u.φa := by
  rw [u.φal_def, helec, div_self (mul_ne_zero hz₁ hc₁), Real.log_one, mul_zero, sub_zero]

/-- When `-z₂ * c₂^b = z₁ * c₁^b` with `z₁ * c₁^b ≠ 0`, `φ^{b,r}` simplifies to `φ^b`. -/
theorem GoverningState.φbr_eq_of_electroneutral (u : GoverningState) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ≠ 0) (hc₁ : u.c₁b ≠ 0) (helec : -z₂ * u.c₂b = z₁ * u.c₁b) :
    u.φbr z₁ z₂ = u.φb := by
  rw [u.φbr_def, helec, div_self (mul_ne_zero hz₁ hc₁), Real.log_one, mul_zero, sub_zero]

/-- When `-z₂ * c₂^a = z₁ * c₁^a` with `z₂ < 0 < z₁` and `0 < c₁^a`, `c₁^{a,l}` equals `c₁^a`. -/
theorem GoverningState.c₁al_eq_of_electroneutral (u : GoverningState) {z₁ z₂ : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hc₁ : 0 < u.c₁a) (helec : -z₂ * u.c₂a = z₁ * u.c₁a) :
    u.c₁al z₁ z₂ = u.c₁a := by
  have hdiff : z₁ - z₂ ≠ 0 := (sub_pos.mpr (hz₂.trans hz₁)).ne'
  rw [u.c₁al_def, helec, mul_assoc, ← Real.rpow_add (mul_pos hz₁ hc₁)]
  have hexp : -z₂ / (z₁ - z₂) + z₁ / (z₁ - z₂) = 1 := by field_simp [hdiff]; ring
  rw [hexp, Real.rpow_one]; field_simp [hz₁.ne']

/-- When `-z₂ * c₂^b = z₁ * c₁^b` with `z₂ < 0 < z₁` and `0 < c₁^b`, `c₁^{b,r}` equals `c₁^b`. -/
theorem GoverningState.c₁br_eq_of_electroneutral (u : GoverningState) {z₁ z₂ : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hc₁ : 0 < u.c₁b) (helec : -z₂ * u.c₂b = z₁ * u.c₁b) :
    u.c₁br z₁ z₂ = u.c₁b := by
  have hdiff : z₁ - z₂ ≠ 0 := (sub_pos.mpr (hz₂.trans hz₁)).ne'
  rw [u.c₁br_def, helec, mul_assoc, ← Real.rpow_add (mul_pos hz₁ hc₁)]
  have hexp : -z₂ / (z₁ - z₂) + z₁ / (z₁ - z₂) = 1 := by field_simp [hdiff]; ring
  rw [hexp, Real.rpow_one]; field_simp [hz₁.ne']

/-! ### Complete Eleven-Equation Governing Algebraic Reduction -/

/-- Complete governing algebraic system for a two-species quasi-one-dimensional PNP boundary value
problem with channel geometry `G`, electroneutral bath parameters `B`, and permanent charge `Q₀`,
incorporating positivity of concentrations and transit variable `y`, non-degeneracy of the
logarithmic and total-flux denominators, and all eleven matching equations across `[0, a]`,
`[a, b]`, and `[b, 1]`. -/
def IsGoverningSolution (G : ChannelGeometry) (B : TwoSpeciesBoundary) (Q₀ : ℝ)
    (u : GoverningState) : Prop :=
  0 < u.c₁a ∧ 0 < u.c₂a ∧ 0 < u.c₁b ∧ 0 < u.c₂b ∧ 0 < u.y ∧
    Real.log B.c₁L ≠ Real.log (u.c₁al B.z₁ B.z₂) ∧
    Real.log (u.c₁br B.z₁ B.z₂) ≠ Real.log B.c₁R ∧
    Real.log B.c₂L ≠ Real.log (u.c₂al B.z₁ B.z₂) ∧
    Real.log (u.c₂br B.z₁ B.z₂) ≠ Real.log B.c₂R ∧ u.J₁ + u.J₂ ≠ 0 ∧
    B.z₁ * u.c₁a * Real.exp (B.z₁ * (u.φa - u.φam)) +
        B.z₂ * u.c₂a * Real.exp (B.z₂ * (u.φa - u.φam)) + Q₀ = 0 ∧
    B.z₁ * u.c₁b * Real.exp (B.z₁ * (u.φb - u.φbm)) +
        B.z₂ * u.c₂b * Real.exp (B.z₂ * (u.φb - u.φbm)) + Q₀ = 0 ∧
    ((B.z₂ - B.z₁) / B.z₂) * u.c₁al B.z₁ B.z₂ = u.c₁a * Real.exp (B.z₁ * (u.φa - u.φam)) +
        u.c₂a * Real.exp (B.z₂ * (u.φa - u.φam)) + Q₀ * (u.φa - u.φam) ∧
    ((B.z₂ - B.z₁) / B.z₂) * u.c₁br B.z₁ B.z₂ = u.c₁b * Real.exp (B.z₁ * (u.φb - u.φbm)) +
        u.c₂b * Real.exp (B.z₂ * (u.φb - u.φbm)) + Q₀ * (u.φb - u.φbm) ∧
    u.J₁ = ((B.c₁L - u.c₁al B.z₁ B.z₂) / G.cumInvArea G.a) *
        (1 + B.z₁ * (B.φL - u.φal B.z₁ B.z₂) / (Real.log B.c₁L - Real.log (u.c₁al B.z₁ B.z₂))) ∧
    u.J₁ = ((u.c₁br B.z₁ B.z₂ - B.c₁R) / (G.cumInvArea 1 - G.cumInvArea G.b)) *
        (1 + B.z₁ * (u.φbr B.z₁ B.z₂ - B.φR) / (Real.log (u.c₁br B.z₁ B.z₂) - Real.log B.c₁R)) ∧
    u.J₂ = ((B.c₂L - u.c₂al B.z₁ B.z₂) / G.cumInvArea G.a) *
        (1 + B.z₂ * (B.φL - u.φal B.z₁ B.z₂) / (Real.log B.c₂L - Real.log (u.c₂al B.z₁ B.z₂))) ∧
    u.J₂ = ((u.c₂br B.z₁ B.z₂ - B.c₂R) / (G.cumInvArea 1 - G.cumInvArea G.b)) *
        (1 + B.z₂ * (u.φbr B.z₁ B.z₂ - B.φR) / (Real.log (u.c₂br B.z₁ B.z₂) - Real.log B.c₂R)) ∧
    u.φbm = u.φam - (B.z₁ * u.J₁ + B.z₂ * u.J₂) * u.y ∧
    u.c₁bm B.z₁ = Real.exp (B.z₁ * B.z₂ * (u.J₁ + u.J₂) * u.y) * u.c₁am B.z₁ -
        (Q₀ * u.J₁ / (B.z₁ * (u.J₁ + u.J₂))) *
          (1 - Real.exp (B.z₁ * B.z₂ * (u.J₁ + u.J₂) * u.y)) ∧
    u.J₁ + u.J₂ = -(((B.z₁ - B.z₂) * (u.c₁am B.z₁ - u.c₁bm B.z₁) +
        B.z₂ * Q₀ * (u.φam - u.φbm)) / (B.z₂ * (G.cumInvArea G.b - G.cumInvArea G.a)))

theorem isGoverningSolution_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) (Q₀ : ℝ)
    (u : GoverningState) :
    IsGoverningSolution G B Q₀ u ↔
      0 < u.c₁a ∧ 0 < u.c₂a ∧ 0 < u.c₁b ∧ 0 < u.c₂b ∧ 0 < u.y ∧
        Real.log B.c₁L ≠ Real.log (u.c₁al B.z₁ B.z₂) ∧
        Real.log (u.c₁br B.z₁ B.z₂) ≠ Real.log B.c₁R ∧
        Real.log B.c₂L ≠ Real.log (u.c₂al B.z₁ B.z₂) ∧
        Real.log (u.c₂br B.z₁ B.z₂) ≠ Real.log B.c₂R ∧ u.J₁ + u.J₂ ≠ 0 ∧
        B.z₁ * u.c₁a * Real.exp (B.z₁ * (u.φa - u.φam)) +
            B.z₂ * u.c₂a * Real.exp (B.z₂ * (u.φa - u.φam)) + Q₀ = 0 ∧
        B.z₁ * u.c₁b * Real.exp (B.z₁ * (u.φb - u.φbm)) +
            B.z₂ * u.c₂b * Real.exp (B.z₂ * (u.φb - u.φbm)) + Q₀ = 0 ∧
        ((B.z₂ - B.z₁) / B.z₂) * u.c₁al B.z₁ B.z₂ = u.c₁a * Real.exp (B.z₁ * (u.φa - u.φam)) +
            u.c₂a * Real.exp (B.z₂ * (u.φa - u.φam)) + Q₀ * (u.φa - u.φam) ∧
        ((B.z₂ - B.z₁) / B.z₂) * u.c₁br B.z₁ B.z₂ = u.c₁b * Real.exp (B.z₁ * (u.φb - u.φbm)) +
            u.c₂b * Real.exp (B.z₂ * (u.φb - u.φbm)) + Q₀ * (u.φb - u.φbm) ∧
        u.J₁ = ((B.c₁L - u.c₁al B.z₁ B.z₂) / G.cumInvArea G.a) * (1 +
            B.z₁ * (B.φL - u.φal B.z₁ B.z₂) / (Real.log B.c₁L - Real.log (u.c₁al B.z₁ B.z₂))) ∧
        u.J₁ = ((u.c₁br B.z₁ B.z₂ - B.c₁R) / (G.cumInvArea 1 - G.cumInvArea G.b)) * (1 +
            B.z₁ * (u.φbr B.z₁ B.z₂ - B.φR) / (Real.log (u.c₁br B.z₁ B.z₂) - Real.log B.c₁R)) ∧
        u.J₂ = ((B.c₂L - u.c₂al B.z₁ B.z₂) / G.cumInvArea G.a) * (1 +
            B.z₂ * (B.φL - u.φal B.z₁ B.z₂) / (Real.log B.c₂L - Real.log (u.c₂al B.z₁ B.z₂))) ∧
        u.J₂ = ((u.c₂br B.z₁ B.z₂ - B.c₂R) / (G.cumInvArea 1 - G.cumInvArea G.b)) * (1 +
            B.z₂ * (u.φbr B.z₁ B.z₂ - B.φR) / (Real.log (u.c₂br B.z₁ B.z₂) - Real.log B.c₂R)) ∧
        u.φbm = u.φam - (B.z₁ * u.J₁ + B.z₂ * u.J₂) * u.y ∧
        u.c₁bm B.z₁ = Real.exp (B.z₁ * B.z₂ * (u.J₁ + u.J₂) * u.y) * u.c₁am B.z₁ -
            (Q₀ * u.J₁ / (B.z₁ * (u.J₁ + u.J₂))) *
              (1 - Real.exp (B.z₁ * B.z₂ * (u.J₁ + u.J₂) * u.y)) ∧
        u.J₁ + u.J₂ = -(((B.z₁ - B.z₂) * (u.c₁am B.z₁ - u.c₁bm B.z₁) +
            B.z₂ * Q₀ * (u.φam - u.φbm)) / (B.z₂ * (G.cumInvArea G.b - G.cumInvArea G.a))) := by
  rfl

namespace IsGoverningSolution

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary} {Q₀ : ℝ} {u : GoverningState}

theorem c₁a_pos (hu : IsGoverningSolution G B Q₀ u) : 0 < u.c₁a := hu.1
theorem c₂a_pos (hu : IsGoverningSolution G B Q₀ u) : 0 < u.c₂a := hu.2.1
theorem c₁b_pos (hu : IsGoverningSolution G B Q₀ u) : 0 < u.c₁b := hu.2.2.1
theorem c₂b_pos (hu : IsGoverningSolution G B Q₀ u) : 0 < u.c₂b := hu.2.2.2.1
theorem y_pos (hu : IsGoverningSolution G B Q₀ u) : 0 < u.y := hu.2.2.2.2.1
theorem log_c₁L_ne (hu : IsGoverningSolution G B Q₀ u) :
    Real.log B.c₁L ≠ Real.log (u.c₁al B.z₁ B.z₂) := hu.2.2.2.2.2.1
theorem log_c₁br_ne (hu : IsGoverningSolution G B Q₀ u) :
    Real.log (u.c₁br B.z₁ B.z₂) ≠ Real.log B.c₁R := hu.2.2.2.2.2.2.1
theorem log_c₂L_ne (hu : IsGoverningSolution G B Q₀ u) :
    Real.log B.c₂L ≠ Real.log (u.c₂al B.z₁ B.z₂) := hu.2.2.2.2.2.2.2.1
theorem log_c₂br_ne (hu : IsGoverningSolution G B Q₀ u) :
    Real.log (u.c₂br B.z₁ B.z₂) ≠ Real.log B.c₂R := hu.2.2.2.2.2.2.2.2.1
theorem totalFlux_ne_zero (hu : IsGoverningSolution G B Q₀ u) : u.J₁ + u.J₂ ≠ 0 :=
  hu.2.2.2.2.2.2.2.2.2.1
theorem charge_balance_a (hu : IsGoverningSolution G B Q₀ u) :
    B.z₁ * u.c₁a * Real.exp (B.z₁ * (u.φa - u.φam)) +
      B.z₂ * u.c₂a * Real.exp (B.z₂ * (u.φa - u.φam)) + Q₀ = 0 :=
  hu.2.2.2.2.2.2.2.2.2.2.1
theorem charge_balance_b (hu : IsGoverningSolution G B Q₀ u) :
    B.z₁ * u.c₁b * Real.exp (B.z₁ * (u.φb - u.φbm)) +
      B.z₂ * u.c₂b * Real.exp (B.z₂ * (u.φb - u.φbm)) + Q₀ = 0 :=
  hu.2.2.2.2.2.2.2.2.2.2.2.1
theorem matching_conc_a (hu : IsGoverningSolution G B Q₀ u) :
    ((B.z₂ - B.z₁) / B.z₂) * u.c₁al B.z₁ B.z₂ = u.c₁a * Real.exp (B.z₁ * (u.φa - u.φam)) +
      u.c₂a * Real.exp (B.z₂ * (u.φa - u.φam)) + Q₀ * (u.φa - u.φam) :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem matching_conc_b (hu : IsGoverningSolution G B Q₀ u) :
    ((B.z₂ - B.z₁) / B.z₂) * u.c₁br B.z₁ B.z₂ = u.c₁b * Real.exp (B.z₁ * (u.φb - u.φbm)) +
      u.c₂b * Real.exp (B.z₂ * (u.φb - u.φbm)) + Q₀ * (u.φb - u.φbm) :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem J₁_eq_left (hu : IsGoverningSolution G B Q₀ u) :
    u.J₁ = ((B.c₁L - u.c₁al B.z₁ B.z₂) / G.cumInvArea G.a) *
      (1 + B.z₁ * (B.φL - u.φal B.z₁ B.z₂) / (Real.log B.c₁L - Real.log (u.c₁al B.z₁ B.z₂))) :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem J₁_eq_right (hu : IsGoverningSolution G B Q₀ u) :
    u.J₁ = ((u.c₁br B.z₁ B.z₂ - B.c₁R) / (G.cumInvArea 1 - G.cumInvArea G.b)) *
      (1 + B.z₁ * (u.φbr B.z₁ B.z₂ - B.φR) / (Real.log (u.c₁br B.z₁ B.z₂) - Real.log B.c₁R)) :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem J₂_eq_left (hu : IsGoverningSolution G B Q₀ u) :
    u.J₂ = ((B.c₂L - u.c₂al B.z₁ B.z₂) / G.cumInvArea G.a) *
      (1 + B.z₂ * (B.φL - u.φal B.z₁ B.z₂) / (Real.log B.c₂L - Real.log (u.c₂al B.z₁ B.z₂))) :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem J₂_eq_right (hu : IsGoverningSolution G B Q₀ u) :
    u.J₂ = ((u.c₂br B.z₁ B.z₂ - B.c₂R) / (G.cumInvArea 1 - G.cumInvArea G.b)) *
      (1 + B.z₂ * (u.φbr B.z₁ B.z₂ - B.φR) / (Real.log (u.c₂br B.z₁ B.z₂) - Real.log B.c₂R)) :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem φbm_eq (hu : IsGoverningSolution G B Q₀ u) :
    u.φbm = u.φam - (B.z₁ * u.J₁ + B.z₂ * u.J₂) * u.y :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c₁bm_eq (hu : IsGoverningSolution G B Q₀ u) :
    u.c₁bm B.z₁ = Real.exp (B.z₁ * B.z₂ * (u.J₁ + u.J₂) * u.y) * u.c₁am B.z₁ -
      (Q₀ * u.J₁ / (B.z₁ * (u.J₁ + u.J₂))) *
        (1 - Real.exp (B.z₁ * B.z₂ * (u.J₁ + u.J₂) * u.y)) :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem totalFlux_eq_middle (hu : IsGoverningSolution G B Q₀ u) :
    u.J₁ + u.J₂ = -(((B.z₁ - B.z₂) * (u.c₁am B.z₁ - u.c₁bm B.z₁) +
        B.z₂ * Q₀ * (u.φam - u.φbm)) / (B.z₂ * (G.cumInvArea G.b - G.cumInvArea G.a))) :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Total species flux `J₁ + J₂` expressed across the left subinterval `[0, a]` by cancelling the
drift-potential terms between `J₁` and `J₂`. -/
theorem totalFlux_eq_left (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu : IsGoverningSolution G B Q₀ u) :
    u.J₁ + u.J₂ =
      ((B.z₂ - B.z₁) / (B.z₂ * G.cumInvArea G.a)) * (B.c₁L - u.c₁al B.z₁ B.z₂) := by
  have hratio_pos : 0 < -(B.z₁ / B.z₂) :=
    neg_pos.mpr (div_neg_of_pos_of_neg hB.z₁_pos hB.z₂_neg)
  have hc₁L_pos : 0 < B.c₁L := B.c₁L_pos hB
  have hc₁al_pos : 0 < u.c₁al B.z₁ B.z₂ :=
    u.c₁al_pos hB.z₂_neg hB.z₁_pos hu.c₁a_pos hu.c₂a_pos
  have hlog_eq :
      Real.log B.c₂L - Real.log (u.c₂al B.z₁ B.z₂) =
        Real.log B.c₁L - Real.log (u.c₁al B.z₁ B.z₂) := by
    rw [B.c₂L_eq_neg_div_mul_c₁L hB.z₁_pos.ne', u.c₂al_eq_neg_div_mul_c₁al hB.z₁_pos.ne' B.z₂,
      Real.log_mul hratio_pos.ne' hc₁L_pos.ne', Real.log_mul hratio_pos.ne' hc₁al_pos.ne']
    ring
  have hdiff_c :
      B.c₂L - u.c₂al B.z₁ B.z₂ = -(B.z₁ / B.z₂) * (B.c₁L - u.c₁al B.z₁ B.z₂) := by
    rw [B.c₂L_eq_neg_div_mul_c₁L hB.z₁_pos.ne', u.c₂al_eq_neg_div_mul_c₁al hB.z₁_pos.ne' B.z₂]
    ring
  rw [hu.J₁_eq_left, hu.J₂_eq_left, hlog_eq, hdiff_c]
  have hz₂ : B.z₂ ≠ 0 := hB.z₂_neg.ne
  have hHa : G.cumInvArea G.a ≠ 0 := (G.cumInvArea_a_pos hG).ne'
  have hlog_ne : Real.log B.c₁L - Real.log (u.c₁al B.z₁ B.z₂) ≠ 0 :=
    sub_ne_zero.mpr hu.log_c₁L_ne
  field_simp [hz₂, hHa, hlog_ne]; ring

/-- Total species flux `J₁ + J₂` expressed across the right subinterval `[b, 1]` by cancelling the
drift-potential terms between `J₁` and `J₂`. -/
theorem totalFlux_eq_right (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu : IsGoverningSolution G B Q₀ u) :
    u.J₁ + u.J₂ =
      ((B.z₂ - B.z₁) / (B.z₂ * (G.cumInvArea 1 - G.cumInvArea G.b))) *
        (u.c₁br B.z₁ B.z₂ - B.c₁R) := by
  have hratio_pos : 0 < -(B.z₁ / B.z₂) :=
    neg_pos.mpr (div_neg_of_pos_of_neg hB.z₁_pos hB.z₂_neg)
  have hc₁R_pos : 0 < B.c₁R := B.c₁R_pos hB
  have hc₁br_pos : 0 < u.c₁br B.z₁ B.z₂ :=
    u.c₁br_pos hB.z₂_neg hB.z₁_pos hu.c₁b_pos hu.c₂b_pos
  have hlog_eq :
      Real.log (u.c₂br B.z₁ B.z₂) - Real.log B.c₂R =
        Real.log (u.c₁br B.z₁ B.z₂) - Real.log B.c₁R := by
    rw [B.c₂R_eq_neg_div_mul_c₁R hB.z₁_pos.ne', u.c₂br_eq_neg_div_mul_c₁br hB.z₁_pos.ne' B.z₂,
      Real.log_mul hratio_pos.ne' hc₁br_pos.ne', Real.log_mul hratio_pos.ne' hc₁R_pos.ne']
    ring
  have hdiff_c :
      u.c₂br B.z₁ B.z₂ - B.c₂R = -(B.z₁ / B.z₂) * (u.c₁br B.z₁ B.z₂ - B.c₁R) := by
    rw [B.c₂R_eq_neg_div_mul_c₁R hB.z₁_pos.ne', u.c₂br_eq_neg_div_mul_c₁br hB.z₁_pos.ne' B.z₂]
    ring
  rw [hu.J₁_eq_right, hu.J₂_eq_right, hlog_eq, hdiff_c]
  have hz₂ : B.z₂ ≠ 0 := hB.z₂_neg.ne
  have hHb : G.cumInvArea 1 - G.cumInvArea G.b ≠ 0 :=
    (sub_pos.mpr (G.cumInvArea_b_lt_one hG)).ne'
  have hlog_ne : Real.log (u.c₁br B.z₁ B.z₂) - Real.log B.c₁R ≠ 0 :=
    sub_ne_zero.mpr hu.log_c₁br_ne
  field_simp [hz₂, hHb, hlog_ne]; ring

end IsGoverningSolution

private lemma transit_y_pos {H1 zdiff L R α β : ℝ}
    (hH1 : 0 < H1) (hz : 0 < zdiff) (hLR : L ≠ R)
    (h1α : 0 < 1 - α) (hα : 0 < α) (h1β : 0 < 1 - β) (hβ : 0 < β) (hβα : 0 < β - α)
    (hL : 0 < L) (hR : 0 < R) :
    0 < H1 / (zdiff * (L - R)) *
      Real.log (((1 - α) * L + α * R) / ((1 - β) * L + β * R)) := by
  set Ca := (1 - α) * L + α * R
  set Cb := (1 - β) * L + β * R
  have hCa : 0 < Ca := add_pos (mul_pos h1α hL) (mul_pos hα hR)
  have hCb : 0 < Cb := add_pos (mul_pos h1β hL) (mul_pos hβ hR)
  have hdiff : Ca - Cb = (β - α) * (L - R) := by dsimp [Ca, Cb]; ring
  rcases lt_or_gt_of_ne hLR with hlt | hgt
  · have hLR_neg : L - R < 0 := sub_neg.mpr hlt
    have hCa_lt_Cb : Ca < Cb := by linarith [mul_neg_of_pos_of_neg hβα hLR_neg]
    exact mul_pos_of_neg_of_neg
      (div_neg_of_pos_of_neg hH1 (mul_neg_of_pos_of_neg hz hLR_neg))
      (Real.log_neg (div_pos hCa hCb) ((div_lt_one hCb).mpr hCa_lt_Cb))
  · have hLR_pos : 0 < L - R := sub_pos.mpr hgt
    have hCb_lt_Ca : Cb < Ca := by linarith [mul_pos hβα hLR_pos]
    exact mul_pos (div_pos hH1 (mul_pos hz hLR_pos))
      (Real.log_pos ((one_lt_div hCb).mpr hCb_lt_Ca))

/-- Non-vacuity of `IsGoverningSolution`: for any regular channel geometry `G` and any physical
two-species bath `B` with distinct bath strengths `B.L ≠ B.R` and zero applied voltage `B.V = 0`,
the uncharged (`Q₀ = 0`) governing system admits a genuine positive solution `u`. -/
theorem exists_isGoverningSolution_zero {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) (hV : B.V = 0) :
    ∃ u : GoverningState, IsGoverningSolution G B 0 u := by
  let Ca : ℝ := (1 - G.alpha) * B.L + G.alpha * B.R
  let Cb : ℝ := (1 - G.beta) * B.L + G.beta * B.R
  have hCa_pos : 0 < Ca :=
    add_pos (mul_pos (G.one_sub_alpha_pos hG) hB.L_pos) (mul_pos (G.alpha_pos hG) hB.R_pos)
  have hCb_pos : 0 < Cb :=
    add_pos (mul_pos (G.one_sub_beta_pos hG) hB.L_pos) (mul_pos (G.beta_pos hG) hB.R_pos)
  have hz₁_ne : B.z₁ ≠ 0 := hB.z₁_pos.ne'
  have hz₂_ne : B.z₂ ≠ 0 := hB.z₂_neg.ne
  have hdiff_z : 0 < B.z₁ - B.z₂ := B.z₁_sub_z₂_pos hB
  have hH1_pos : 0 < G.cumInvArea 1 := G.cumInvArea_one_pos hG
  have hHa_pos : 0 < G.cumInvArea G.a := G.cumInvArea_a_pos hG
  have hHb_sub_pos : 0 < G.cumInvArea G.b - G.cumInvArea G.a :=
    sub_pos.mpr (G.cumInvArea_a_lt_b hG)
  have hH1_sub_pos : 0 < G.cumInvArea 1 - G.cumInvArea G.b :=
    sub_pos.mpr (G.cumInvArea_b_lt_one hG)
  have hLR_sub : B.L - B.R ≠ 0 := sub_ne_zero.mpr hLR
  let u : GoverningState :=
    { φa := 0, φb := 0, φam := 0, φbm := 0
      c₁a := Ca / B.z₁, c₂a := -Ca / B.z₂, c₁b := Cb / B.z₁, c₂b := -Cb / B.z₂
      y := G.cumInvArea 1 / ((B.z₁ - B.z₂) * (B.L - B.R)) * Real.log (Ca / Cb)
      J₁ := (B.L - B.R) / (B.z₁ * G.cumInvArea 1)
      J₂ := -(B.L - B.R) / (B.z₂ * G.cumInvArea 1) }
  refine ⟨u, ?_⟩
  have hc₁a_pos : 0 < u.c₁a := div_pos hCa_pos hB.z₁_pos
  have hc₂a_pos : 0 < u.c₂a := div_pos_of_neg_of_neg (neg_neg_of_pos hCa_pos) hB.z₂_neg
  have hc₁b_pos : 0 < u.c₁b := div_pos hCb_pos hB.z₁_pos
  have hc₂b_pos : 0 < u.c₂b := div_pos_of_neg_of_neg (neg_neg_of_pos hCb_pos) hB.z₂_neg
  have helec_a : -B.z₂ * u.c₂a = B.z₁ * u.c₁a := by dsimp [u]; field_simp [hz₁_ne, hz₂_ne]
  have helec_b : -B.z₂ * u.c₂b = B.z₁ * u.c₁b := by dsimp [u]; field_simp [hz₁_ne, hz₂_ne]
  have hc₁al_eq : u.c₁al B.z₁ B.z₂ = Ca / B.z₁ :=
    u.c₁al_eq_of_electroneutral hB.z₂_neg hB.z₁_pos hc₁a_pos helec_a
  have hc₁br_eq : u.c₁br B.z₁ B.z₂ = Cb / B.z₁ :=
    u.c₁br_eq_of_electroneutral hB.z₂_neg hB.z₁_pos hc₁b_pos helec_b
  have hc₂al_eq : u.c₂al B.z₁ B.z₂ = -Ca / B.z₂ := by
    rw [u.c₂al_eq_neg_div_mul_c₁al hz₁_ne, hc₁al_eq]; field_simp [hz₁_ne, hz₂_ne]
  have hc₂br_eq : u.c₂br B.z₁ B.z₂ = -Cb / B.z₂ := by
    rw [u.c₂br_eq_neg_div_mul_c₁br hz₁_ne, hc₁br_eq]; field_simp [hz₁_ne, hz₂_ne]
  have hφal_eq : u.φal B.z₁ B.z₂ = 0 := u.φal_eq_of_electroneutral hz₁_ne hc₁a_pos.ne' helec_a
  have hφbr_eq : u.φbr B.z₁ B.z₂ = 0 := u.φbr_eq_of_electroneutral hz₁_ne hc₁b_pos.ne' helec_b
  have hy_pos : 0 < u.y :=
    transit_y_pos hH1_pos hdiff_z hLR (G.one_sub_alpha_pos hG) (G.alpha_pos hG)
      (G.one_sub_beta_pos hG) (G.beta_pos hG) (G.beta_sub_alpha_pos hG) hB.L_pos hB.R_pos
  have hCa_ne_L : B.L ≠ Ca := fun h_eq ↦
    mul_ne_zero (G.alpha_pos hG).ne' hLR_sub (by dsimp [Ca] at h_eq; linarith)
  have hCb_ne_R : Cb ≠ B.R := fun h_eq ↦
    mul_ne_zero (G.one_sub_beta_pos hG).ne' hLR_sub (by dsimp [Cb] at h_eq; linarith)
  have hlog1 : Real.log B.c₁L ≠ Real.log (u.c₁al B.z₁ B.z₂) := fun hlog ↦ by
    rw [B.c₁L_def, hc₁al_eq] at hlog
    exact hCa_ne_L ((div_left_inj₀ hz₁_ne).mp
      (Real.log_injOn_pos (B.c₁L_pos hB) hc₁a_pos hlog))
  have hlog2 : Real.log (u.c₁br B.z₁ B.z₂) ≠ Real.log B.c₁R := fun hlog ↦ by
    rw [B.c₁R_def, hc₁br_eq] at hlog
    exact hCb_ne_R ((div_left_inj₀ hz₁_ne).mp
      (Real.log_injOn_pos hc₁b_pos (B.c₁R_pos hB) hlog))
  have hlog3 : Real.log B.c₂L ≠ Real.log (u.c₂al B.z₁ B.z₂) := fun hlog ↦ by
    rw [B.c₂L_def, hc₂al_eq] at hlog
    exact hCa_ne_L (neg_injective ((div_left_inj₀ hz₂_ne).mp
      (Real.log_injOn_pos (B.c₂L_pos hB) hc₂a_pos hlog)))
  have hlog4 : Real.log (u.c₂br B.z₁ B.z₂) ≠ Real.log B.c₂R := fun hlog ↦ by
    rw [B.c₂R_def, hc₂br_eq] at hlog
    exact hCb_ne_R (neg_injective ((div_left_inj₀ hz₂_ne).mp
      (Real.log_injOn_pos hc₂b_pos (B.c₂R_pos hB) hlog)))
  have hJsum : u.J₁ + u.J₂ =
      (B.z₂ - B.z₁) * (B.L - B.R) / (B.z₁ * B.z₂ * G.cumInvArea 1) := by
    dsimp [u]; field_simp [hz₁_ne, hz₂_ne, hH1_pos.ne']; ring
  have hJsum_ne : u.J₁ + u.J₂ ≠ 0 := by
    rw [hJsum]
    exact div_ne_zero (mul_ne_zero (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)).ne hLR_sub)
      (mul_ne_zero (mul_ne_zero hz₁_ne hz₂_ne) hH1_pos.ne')
  refine ⟨hc₁a_pos, hc₂a_pos, hc₁b_pos, hc₂b_pos, hy_pos,
    hlog1, hlog2, hlog3, hlog4, hJsum_ne,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [u]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, add_zero]
    field_simp [hz₁_ne, hz₂_ne]; ring
  · dsimp [u]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, add_zero]
    field_simp [hz₁_ne, hz₂_ne]; ring
  · rw [hc₁al_eq]; dsimp [u]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, add_zero]
    field_simp [hz₁_ne, hz₂_ne]; ring
  · rw [hc₁br_eq]; dsimp [u]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, add_zero]
    field_simp [hz₁_ne, hz₂_ne]; ring
  · rw [B.c₁L_def, hc₁al_eq, B.φL_eq, hV, hφal_eq]; dsimp [u, Ca]
    rw [G.alpha_def]; simp only [sub_self, mul_zero, zero_div, add_zero, mul_one]
    field_simp [hz₁_ne, hHa_pos.ne', hH1_pos.ne']; ring
  · rw [B.c₁R_def, hc₁br_eq, B.φR_eq, hφbr_eq]; dsimp [u, Cb]
    rw [G.beta_def]; simp only [sub_self, mul_zero, zero_div, add_zero, mul_one]
    field_simp [hz₁_ne, hH1_sub_pos.ne', hH1_pos.ne']; ring
  · rw [B.c₂L_def, hc₂al_eq, B.φL_eq, hV, hφal_eq]; dsimp [u, Ca]
    rw [G.alpha_def]; simp only [sub_self, mul_zero, zero_div, add_zero, mul_one]
    field_simp [hz₂_ne, hHa_pos.ne', hH1_pos.ne']; ring
  · rw [B.c₂R_def, hc₂br_eq, B.φR_eq, hφbr_eq]; dsimp [u, Cb]
    rw [G.beta_def]; simp only [sub_self, mul_zero, zero_div, add_zero, mul_one]
    field_simp [hz₂_ne, hH1_sub_pos.ne', hH1_pos.ne']; ring
  · dsimp [u]; field_simp [hz₁_ne, hz₂_ne, hH1_pos.ne']; ring
  · rw [u.c₁bm_def, u.c₁am_def, hJsum]
    have hexp_arg :
        B.z₁ * B.z₂ * ((B.z₂ - B.z₁) * (B.L - B.R) / (B.z₁ * B.z₂ * G.cumInvArea 1)) * u.y =
          -Real.log (Ca / Cb) := by
      dsimp [u]; field_simp [hz₁_ne, hz₂_ne, hH1_pos.ne', hdiff_z.ne', hLR_sub]; ring
    rw [hexp_arg, Real.exp_neg, Real.exp_log (div_pos hCa_pos hCb_pos)]
    dsimp [u]
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul, zero_mul, zero_div, sub_zero, inv_div]
    field_simp [hCa_pos.ne', hz₁_ne]
  · rw [u.c₁am_def, u.c₁bm_def, hJsum]
    dsimp [u, Ca, Cb]
    rw [G.beta_def, G.alpha_def]
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul, add_zero]
    field_simp [hz₁_ne, hz₂_ne, hH1_pos.ne', hHb_sub_pos.ne']; ring

/-! ### Perturbation Expansion Flux and Current Abbreviations -/

/-- Order-`k` ionic electric current coefficient `I_k = z₁ * J₁_k + z₂ * J₂_k`. -/
def currentCoeff (z₁ z₂ J₁k J₂k : ℝ) : ℝ :=
  z₁ * J₁k + z₂ * J₂k

theorem currentCoeff_def (z₁ z₂ J₁k J₂k : ℝ) :
    currentCoeff z₁ z₂ J₁k J₂k = z₁ * J₁k + z₂ * J₂k := by rfl

@[simp, grind =]
theorem currentCoeff_apply (z₁ z₂ J₁k J₂k : ℝ) :
    currentCoeff z₁ z₂ J₁k J₂k = z₁ * J₁k + z₂ * J₂k := by rfl

/-- Order-`k` total species flux coefficient `T_k = J₁_k + J₂_k`. -/
def totalFluxCoeff (J₁k J₂k : ℝ) : ℝ :=
  J₁k + J₂k

theorem totalFluxCoeff_def (J₁k J₂k : ℝ) : totalFluxCoeff J₁k J₂k = J₁k + J₂k := by rfl

@[simp, grind =]
theorem totalFluxCoeff_apply (J₁k J₂k : ℝ) : totalFluxCoeff J₁k J₂k = J₁k + J₂k := by rfl

end Papers.arxiv_2312_16872

end

end
