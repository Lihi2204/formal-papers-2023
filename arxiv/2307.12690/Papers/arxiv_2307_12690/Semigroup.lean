module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Keddi, Aicha Nemsi, Abdelfeteh Fareh,
   "On the stability of a double porous elastic system with visco-porous dampings",
   arXiv:2307.12690, https://arxiv.org/abs/2307.12690. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12690.Spaces
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Energy Product, Physical Energy, and Energy Hilbert Space

This module constructs the energy product `EnergyProd`, defines the physical energy functional
$E(U)$ and energy inner product `energyInner` on
$$\mathcal{H} = H_0^1(0,\pi) \times L^2(0,\pi) \times H_\ast^1(0,\pi) \times L_\ast^2(0,\pi)
  \times H_\ast^1(0,\pi) \times L_\ast^2(0,\pi)$$
(`arXiv:2307.12690`, Section 1–2), proves equivalence of the physical energy norm with the
standard Sobolev product norm via Remark `Rk1`, and packages $\mathcal{H}$ as
the complete Hilbert space `EnergyState p`.

## Main declarations

* `EnergyProd`, `energy`, `energyInner`, `energy_eq_half_energyInner`: physical energy $E(U)$
  and energy inner product.
* `exists_energy_norm_bounds`: Remark `Rk1` coercivity and upper bound of the
  physical energy quadratic form.
* `EnergyState`, `EnergyState.norm_sq_eq`, `EnergyState.exists_norm_equiv`,
  `EnergyState.toProdEquiv`: Hilbert space $\mathcal{H}$ ($\|U\|_{\mathcal{H}}^2 = 2 E(U)$)
  and continuous linear equivalence to `EnergyProd`.

## Source correspondence

* `main.tex` (`arXiv:2307.12690`):
  - Section 1 (`\label{E}`, lines 272–357) — `energy`, `energyInner`,
    `exists_energy_norm_bounds`, `EnergyState`.
  - Section 2 (lines 487–505) — `EnergyProd`, `EnergyState.instCompleteSpace`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_12690

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Underlying product carrier
`H¹₀(0, π) × L²(0, π) × H¹_*(0, π) × L²_*(0, π) × H¹_*(0, π) × L²_*(0, π)` of the energy space. -/
abbrev EnergyProd :=
  H10Pi × L2Pi × H1StarPi × L2StarPi × H1StarPi × L2StarPi

/-- Elastic displacement component `u ∈ H¹₀(0, π)`. -/
def EnergyProd.u (U : EnergyProd) : H10Pi := U.1

@[simp]
theorem EnergyProd.u_def (U : EnergyProd) : U.u = U.1 := by rfl

/-- Elastic velocity component `v = u_t ∈ L²(0, π)`. -/
def EnergyProd.v (U : EnergyProd) : L2Pi := U.2.1

@[simp]
theorem EnergyProd.v_def (U : EnergyProd) : U.v = U.2.1 := by rfl

/-- First porous volume-fraction component `φ ∈ H¹_*(0, π)`. -/
def EnergyProd.phi (U : EnergyProd) : H1StarPi := U.2.2.1

@[simp]
theorem EnergyProd.phi_def (U : EnergyProd) : U.phi = U.2.2.1 := by rfl

/-- First porous velocity component `ϕ = φ_t ∈ L²_*(0, π)`. -/
def EnergyProd.phiVel (U : EnergyProd) : L2StarPi := U.2.2.2.1

@[simp]
theorem EnergyProd.phiVel_def (U : EnergyProd) : U.phiVel = U.2.2.2.1 := by rfl

/-- Second porous volume-fraction component `ψ ∈ H¹_*(0, π)`. -/
def EnergyProd.psi (U : EnergyProd) : H1StarPi := U.2.2.2.2.1

@[simp]
theorem EnergyProd.psi_def (U : EnergyProd) : U.psi = U.2.2.2.2.1 := by rfl

/-- Second porous velocity component `w = ψ_t ∈ L²_*(0, π)`. -/
def EnergyProd.psiVel (U : EnergyProd) : L2StarPi := U.2.2.2.2.2

@[simp]
theorem EnergyProd.psiVel_def (U : EnergyProd) : U.psiVel = U.2.2.2.2.2 := by rfl

/-- Physical energy functional `E(U)` defined in `\label{E}` (lines 274–281). -/
def energy (p : DoublePorousParams) (U : EnergyProd) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..Real.pi,
    (p.rho * U.v x ^ 2 +
      p.kappa1 * (U.phiVel : L2Pi) x ^ 2 +
      p.kappa2 * (U.psiVel : L2Pi) x ^ 2 +
      p.mu * h10DerivL U.u x ^ 2 +
      p.alpha * h1DerivL (U.phi : H1Pi) x ^ 2 +
      p.gamma * h1DerivL (U.psi : H1Pi) x ^ 2 +
      p.alpha1 * h1ValL (U.phi : H1Pi) x ^ 2 +
      p.alpha2 * h1ValL (U.psi : H1Pi) x ^ 2 +
      2 * p.beta * h1DerivL (U.phi : H1Pi) x * h1DerivL (U.psi : H1Pi) x +
      2 * p.b * h10DerivL U.u x * h1ValL (U.phi : H1Pi) x +
      2 * p.d * h10DerivL U.u x * h1ValL (U.psi : H1Pi) x +
      2 * p.alpha3 * h1ValL (U.phi : H1Pi) x * h1ValL (U.psi : H1Pi) x)

theorem energy_def (p : DoublePorousParams) (U : EnergyProd) :
    energy p U = (1 / 2) * ∫ x in (0 : ℝ)..Real.pi,
      (p.rho * U.v x ^ 2 +
        p.kappa1 * (U.phiVel : L2Pi) x ^ 2 +
        p.kappa2 * (U.psiVel : L2Pi) x ^ 2 +
        p.mu * h10DerivL U.u x ^ 2 +
        p.alpha * h1DerivL (U.phi : H1Pi) x ^ 2 +
        p.gamma * h1DerivL (U.psi : H1Pi) x ^ 2 +
        p.alpha1 * h1ValL (U.phi : H1Pi) x ^ 2 +
        p.alpha2 * h1ValL (U.psi : H1Pi) x ^ 2 +
        2 * p.beta * h1DerivL (U.phi : H1Pi) x * h1DerivL (U.psi : H1Pi) x +
        2 * p.b * h10DerivL U.u x * h1ValL (U.phi : H1Pi) x +
        2 * p.d * h10DerivL U.u x * h1ValL (U.psi : H1Pi) x +
        2 * p.alpha3 * h1ValL (U.phi : H1Pi) x * h1ValL (U.psi : H1Pi) x) := by rfl

/-- Kinetic part of the energy inner product `⟪U, V⟫_ℋ`. -/
def kineticInner (p : DoublePorousParams) (U V : EnergyProd) : ℝ :=
  p.rho * ⟪U.v, V.v⟫_ℝ +
  p.kappa1 * ⟪(U.phiVel : L2Pi), (V.phiVel : L2Pi)⟫_ℝ +
  p.kappa2 * ⟪(U.psiVel : L2Pi), (V.psiVel : L2Pi)⟫_ℝ

theorem kineticInner_def (p : DoublePorousParams) (U V : EnergyProd) :
    kineticInner p U V =
      p.rho * ⟪U.v, V.v⟫_ℝ +
      p.kappa1 * ⟪(U.phiVel : L2Pi), (V.phiVel : L2Pi)⟫_ℝ +
      p.kappa2 * ⟪(U.psiVel : L2Pi), (V.psiVel : L2Pi)⟫_ℝ := by rfl

/-- Potential part of the energy inner product `⟪U, V⟫_ℋ`. -/
def potentialInner (p : DoublePorousParams) (U V : EnergyProd) : ℝ :=
  p.mu * ⟪h10DerivL U.u, h10DerivL V.u⟫_ℝ +
  p.alpha * ⟪h1DerivL (U.phi : H1Pi), h1DerivL (V.phi : H1Pi)⟫_ℝ +
  p.gamma * ⟪h1DerivL (U.psi : H1Pi), h1DerivL (V.psi : H1Pi)⟫_ℝ +
  p.alpha1 * ⟪h1ValL (U.phi : H1Pi), h1ValL (V.phi : H1Pi)⟫_ℝ +
  p.alpha2 * ⟪h1ValL (U.psi : H1Pi), h1ValL (V.psi : H1Pi)⟫_ℝ +
  p.beta * (⟪h1DerivL (U.phi : H1Pi), h1DerivL (V.psi : H1Pi)⟫_ℝ +
            ⟪h1DerivL (U.psi : H1Pi), h1DerivL (V.phi : H1Pi)⟫_ℝ) +
  p.b * (⟪h10DerivL U.u, h1ValL (V.phi : H1Pi)⟫_ℝ +
         ⟪h1ValL (U.phi : H1Pi), h10DerivL V.u⟫_ℝ) +
  p.d * (⟪h10DerivL U.u, h1ValL (V.psi : H1Pi)⟫_ℝ +
         ⟪h1ValL (U.psi : H1Pi), h10DerivL V.u⟫_ℝ) +
  p.alpha3 * (⟪h1ValL (U.phi : H1Pi), h1ValL (V.psi : H1Pi)⟫_ℝ +
              ⟪h1ValL (U.psi : H1Pi), h1ValL (V.phi : H1Pi)⟫_ℝ)

theorem potentialInner_def (p : DoublePorousParams) (U V : EnergyProd) :
    potentialInner p U V =
      p.mu * ⟪h10DerivL U.u, h10DerivL V.u⟫_ℝ +
      p.alpha * ⟪h1DerivL (U.phi : H1Pi), h1DerivL (V.phi : H1Pi)⟫_ℝ +
      p.gamma * ⟪h1DerivL (U.psi : H1Pi), h1DerivL (V.psi : H1Pi)⟫_ℝ +
      p.alpha1 * ⟪h1ValL (U.phi : H1Pi), h1ValL (V.phi : H1Pi)⟫_ℝ +
      p.alpha2 * ⟪h1ValL (U.psi : H1Pi), h1ValL (V.psi : H1Pi)⟫_ℝ +
      p.beta * (⟪h1DerivL (U.phi : H1Pi), h1DerivL (V.psi : H1Pi)⟫_ℝ +
                ⟪h1DerivL (U.psi : H1Pi), h1DerivL (V.phi : H1Pi)⟫_ℝ) +
      p.b * (⟪h10DerivL U.u, h1ValL (V.phi : H1Pi)⟫_ℝ +
             ⟪h1ValL (U.phi : H1Pi), h10DerivL V.u⟫_ℝ) +
      p.d * (⟪h10DerivL U.u, h1ValL (V.psi : H1Pi)⟫_ℝ +
             ⟪h1ValL (U.psi : H1Pi), h10DerivL V.u⟫_ℝ) +
      p.alpha3 * (⟪h1ValL (U.phi : H1Pi), h1ValL (V.psi : H1Pi)⟫_ℝ +
                  ⟪h1ValL (U.psi : H1Pi), h1ValL (V.phi : H1Pi)⟫_ℝ) := by rfl

/-- Physical energy inner product `⟪U, V⟫_ℋ = kineticInner p U V + potentialInner p U V`. -/
def energyInner (p : DoublePorousParams) (U V : EnergyProd) : ℝ :=
  kineticInner p U V + potentialInner p U V

theorem energyInner_def (p : DoublePorousParams) (U V : EnergyProd) :
    energyInner p U V = kineticInner p U V + potentialInner p U V := by rfl

private lemma inner_L2Pi_symm (f g : L2Pi) : ⟪f, g⟫_ℝ = ⟪g, f⟫_ℝ := real_inner_comm g f

private lemma intervalIntegrable_mul_of_mem_L2Pi (f g : L2Pi) :
    IntervalIntegrable (fun x ↦ f x * g x) volume 0 Real.pi := by
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 ?_
  have h := (Lp.memLp f).integrable_mul (Lp.memLp g)
  exact h

private lemma intervalIntegrable_sq_L2Pi (f : L2Pi) :
    IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 Real.pi := by
  simpa only [sq] using intervalIntegrable_mul_of_mem_L2Pi f f

private lemma integral_L2Pi_add_eq (f g : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 Real.pi)
    (hg : IntervalIntegrable g volume 0 Real.pi) :
    (∫ x in (0 : ℝ)..Real.pi, f x) + (∫ x in (0 : ℝ)..Real.pi, g x) =
      ∫ x in (0 : ℝ)..Real.pi, (f x + g x) :=
  (intervalIntegral.integral_add hf hg).symm

private lemma kineticInner_self_eq_integral (p : DoublePorousParams) (U : EnergyProd) :
    kineticInner p U U = ∫ x in (0 : ℝ)..Real.pi,
      (p.rho * U.v x ^ 2 + p.kappa1 * (U.phiVel : L2Pi) x ^ 2 +
        p.kappa2 * (U.psiVel : L2Pi) x ^ 2) := by
  have h1 := (intervalIntegrable_sq_L2Pi U.v).const_mul p.rho
  have h2 := (intervalIntegrable_sq_L2Pi (U.phiVel : L2Pi)).const_mul p.kappa1
  have h3 := (intervalIntegrable_sq_L2Pi (U.psiVel : L2Pi)).const_mul p.kappa2
  dsimp only [kineticInner]
  simp only [real_inner_self_eq_norm_sq, norm_L2Pi_sq_eq_integral,
    ← intervalIntegral.integral_const_mul]
  rw [integral_L2Pi_add_eq _ _ h1 h2, integral_L2Pi_add_eq _ _ (h1.add h2) h3]

private lemma potentialInner_quad_eq_integral (p : DoublePorousParams)
    (du dphi dpsi vphi vpsi : L2Pi) :
    p.mu * ⟪du, du⟫_ℝ +
      p.alpha * ⟪dphi, dphi⟫_ℝ +
      p.gamma * ⟪dpsi, dpsi⟫_ℝ +
      p.alpha1 * ⟪vphi, vphi⟫_ℝ +
      p.alpha2 * ⟪vpsi, vpsi⟫_ℝ +
      p.beta * (⟪dphi, dpsi⟫_ℝ + ⟪dpsi, dphi⟫_ℝ) +
      p.b * (⟪du, vphi⟫_ℝ + ⟪vphi, du⟫_ℝ) +
      p.d * (⟪du, vpsi⟫_ℝ + ⟪vpsi, du⟫_ℝ) +
      p.alpha3 * (⟪vphi, vpsi⟫_ℝ + ⟪vpsi, vphi⟫_ℝ) =
    ∫ x in (0 : ℝ)..Real.pi,
      (p.mu * du x ^ 2 +
        p.alpha * dphi x ^ 2 +
        p.gamma * dpsi x ^ 2 +
        p.alpha1 * vphi x ^ 2 +
        p.alpha2 * vpsi x ^ 2 +
        2 * p.beta * dphi x * dpsi x +
        2 * p.b * du x * vphi x +
        2 * p.d * du x * vpsi x +
        2 * p.alpha3 * vphi x * vpsi x) := by
  have hint (f g : L2Pi) := intervalIntegrable_mul_of_mem_L2Pi f g
  have hsq (f : L2Pi) := intervalIntegrable_sq_L2Pi f
  have hc1 : p.beta * (⟪dphi, dpsi⟫_ℝ + ⟪dpsi, dphi⟫_ℝ) =
      (2 * p.beta) * ∫ x in (0 : ℝ)..Real.pi, dphi x * dpsi x := by
    rw [inner_L2Pi_symm dpsi dphi, inner_L2Pi_eq_integral]
    ring
  have hc2 : p.b * (⟪du, vphi⟫_ℝ + ⟪vphi, du⟫_ℝ) =
      (2 * p.b) * ∫ x in (0 : ℝ)..Real.pi, du x * vphi x := by
    rw [inner_L2Pi_symm vphi du, inner_L2Pi_eq_integral]
    ring
  have hc3 : p.d * (⟪du, vpsi⟫_ℝ + ⟪vpsi, du⟫_ℝ) =
      (2 * p.d) * ∫ x in (0 : ℝ)..Real.pi, du x * vpsi x := by
    rw [inner_L2Pi_symm vpsi du, inner_L2Pi_eq_integral]
    ring
  have hc4 : p.alpha3 * (⟪vphi, vpsi⟫_ℝ + ⟪vpsi, vphi⟫_ℝ) =
      (2 * p.alpha3) * ∫ x in (0 : ℝ)..Real.pi, vphi x * vpsi x := by
    rw [inner_L2Pi_symm vpsi vphi, inner_L2Pi_eq_integral]
    ring
  have i1 := (hsq du).const_mul p.mu
  have i2 := (hsq dphi).const_mul p.alpha
  have i3 := (hsq dpsi).const_mul p.gamma
  have i4 := (hsq vphi).const_mul p.alpha1
  have i5 := (hsq vpsi).const_mul p.alpha2
  have i6 := (hint dphi dpsi).const_mul (2 * p.beta)
  have i7 := (hint du vphi).const_mul (2 * p.b)
  have i8 := (hint du vpsi).const_mul (2 * p.d)
  have i9 := (hint vphi vpsi).const_mul (2 * p.alpha3)
  rw [hc1, hc2, hc3, hc4]
  simp only [real_inner_self_eq_norm_sq, norm_L2Pi_sq_eq_integral,
    ← intervalIntegral.integral_const_mul]
  rw [integral_L2Pi_add_eq _ _ i1 i2,
    integral_L2Pi_add_eq _ _ (i1.add i2) i3,
    integral_L2Pi_add_eq _ _ ((i1.add i2).add i3) i4,
    integral_L2Pi_add_eq _ _ (((i1.add i2).add i3).add i4) i5,
    integral_L2Pi_add_eq _ _ ((((i1.add i2).add i3).add i4).add i5) i6,
    integral_L2Pi_add_eq _ _ (((((i1.add i2).add i3).add i4).add i5).add i6) i7,
    integral_L2Pi_add_eq _ _ ((((((i1.add i2).add i3).add i4).add i5).add i6).add i7) i8,
    integral_L2Pi_add_eq _ _ (((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8) i9]
  refine intervalIntegral.integral_congr fun _ _ ↦ ?_
  ring

private lemma potentialInner_self_eq_integral (p : DoublePorousParams) (U : EnergyProd) :
    potentialInner p U U = ∫ x in (0 : ℝ)..Real.pi,
      (p.mu * h10DerivL U.u x ^ 2 +
        p.alpha * h1DerivL (U.phi : H1Pi) x ^ 2 +
        p.gamma * h1DerivL (U.psi : H1Pi) x ^ 2 +
        p.alpha1 * h1ValL (U.phi : H1Pi) x ^ 2 +
        p.alpha2 * h1ValL (U.psi : H1Pi) x ^ 2 +
        2 * p.beta * h1DerivL (U.phi : H1Pi) x * h1DerivL (U.psi : H1Pi) x +
        2 * p.b * h10DerivL U.u x * h1ValL (U.phi : H1Pi) x +
        2 * p.d * h10DerivL U.u x * h1ValL (U.psi : H1Pi) x +
        2 * p.alpha3 * h1ValL (U.phi : H1Pi) x * h1ValL (U.psi : H1Pi) x) :=
  potentialInner_quad_eq_integral p (h10DerivL U.u) (h1DerivL (U.phi : H1Pi))
    (h1DerivL (U.psi : H1Pi)) (h1ValL (U.phi : H1Pi)) (h1ValL (U.psi : H1Pi))

/-- `E(U) = (1 / 2) ⟪U, U⟫_ℋ`. -/
theorem energy_eq_half_energyInner (p : DoublePorousParams) (U : EnergyProd) :
    energy p U = (1 / 2) * energyInner p U U := by
  have hsq (f : L2Pi) := intervalIntegrable_sq_L2Pi f
  have hint (f g : L2Pi) := intervalIntegrable_mul_of_mem_L2Pi f g
  have hk1 := (hsq U.v).const_mul p.rho
  have hk2 := (hsq (U.phiVel : L2Pi)).const_mul p.kappa1
  have hk3 := (hsq (U.psiVel : L2Pi)).const_mul p.kappa2
  have hkin_int : IntervalIntegrable (fun x ↦
      p.rho * U.v x ^ 2 + p.kappa1 * (U.phiVel : L2Pi) x ^ 2 +
        p.kappa2 * (U.psiVel : L2Pi) x ^ 2) volume 0 Real.pi :=
    (hk1.add hk2).add hk3
  have i1 := (hsq (h10DerivL U.u)).const_mul p.mu
  have i2 := (hsq (h1DerivL (U.phi : H1Pi))).const_mul p.alpha
  have i3 := (hsq (h1DerivL (U.psi : H1Pi))).const_mul p.gamma
  have i4 := (hsq (h1ValL (U.phi : H1Pi))).const_mul p.alpha1
  have i5 := (hsq (h1ValL (U.psi : H1Pi))).const_mul p.alpha2
  have m1 : IntervalIntegrable
      (fun x ↦ (2 * p.beta) * (h1DerivL (U.phi : H1Pi) x * h1DerivL (U.psi : H1Pi) x))
      volume 0 Real.pi := (hint (h1DerivL (U.phi : H1Pi)) (h1DerivL (U.psi : H1Pi))).const_mul _
  have m2 : IntervalIntegrable
      (fun x ↦ (2 * p.b) * (h10DerivL U.u x * h1ValL (U.phi : H1Pi) x))
      volume 0 Real.pi := (hint (h10DerivL U.u) (h1ValL (U.phi : H1Pi))).const_mul _
  have m3 : IntervalIntegrable
      (fun x ↦ (2 * p.d) * (h10DerivL U.u x * h1ValL (U.psi : H1Pi) x))
      volume 0 Real.pi := (hint (h10DerivL U.u) (h1ValL (U.psi : H1Pi))).const_mul _
  have m4 : IntervalIntegrable
      (fun x ↦ (2 * p.alpha3) * (h1ValL (U.phi : H1Pi) x * h1ValL (U.psi : H1Pi) x))
      volume 0 Real.pi := (hint (h1ValL (U.phi : H1Pi)) (h1ValL (U.psi : H1Pi))).const_mul _
  have s1 := (((i1.add i2).add i3).add i4).add i5
  have s2 : IntervalIntegrable (fun x ↦
      2 * p.beta * h1DerivL (U.phi : H1Pi) x * h1DerivL (U.psi : H1Pi) x +
      2 * p.b * h10DerivL U.u x * h1ValL (U.phi : H1Pi) x +
      2 * p.d * h10DerivL U.u x * h1ValL (U.psi : H1Pi) x +
      2 * p.alpha3 * h1ValL (U.phi : H1Pi) x * h1ValL (U.psi : H1Pi) x) volume 0 Real.pi := by
    simpa only [mul_assoc] using ((m1.add m2).add m3).add m4
  have hpot_int : IntervalIntegrable (fun x ↦
      p.mu * h10DerivL U.u x ^ 2 +
        p.alpha * h1DerivL (U.phi : H1Pi) x ^ 2 +
        p.gamma * h1DerivL (U.psi : H1Pi) x ^ 2 +
        p.alpha1 * h1ValL (U.phi : H1Pi) x ^ 2 +
        p.alpha2 * h1ValL (U.psi : H1Pi) x ^ 2 +
        2 * p.beta * h1DerivL (U.phi : H1Pi) x * h1DerivL (U.psi : H1Pi) x +
        2 * p.b * h10DerivL U.u x * h1ValL (U.phi : H1Pi) x +
        2 * p.d * h10DerivL U.u x * h1ValL (U.psi : H1Pi) x +
        2 * p.alpha3 * h1ValL (U.phi : H1Pi) x * h1ValL (U.psi : H1Pi) x) volume 0 Real.pi := by
    simpa only [add_assoc] using s1.add s2
  rw [energyInner, kineticInner_self_eq_integral, potentialInner_self_eq_integral,
    ← intervalIntegral.integral_add hkin_int hpot_int, energy]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

private lemma potentialInner_lower_bound (p : DoublePorousParams) (U : EnergyProd)
    (eps : ℝ) (hpot : ∀ ux phi psi : ℝ,
      eps * (ux ^ 2 + phi ^ 2 + psi ^ 2) ≤
        p.mu * ux ^ 2 + p.alpha1 * phi ^ 2 + p.alpha2 * psi ^ 2 +
          2 * p.b * ux * phi + 2 * p.d * ux * psi + 2 * p.alpha3 * phi * psi) :
    eps * ((∫ x in (0 : ℝ)..Real.pi, h10DerivL U.u x ^ 2) +
        (∫ x in (0 : ℝ)..Real.pi, h1ValL (U.phi : H1Pi) x ^ 2) +
        (∫ x in (0 : ℝ)..Real.pi, h1ValL (U.psi : H1Pi) x ^ 2)) +
      (1 / 2) * (p.alpha - p.beta ^ 2 / p.gamma) *
        (∫ x in (0 : ℝ)..Real.pi, h1DerivL (U.phi : H1Pi) x ^ 2) +
      (1 / 2) * (p.gamma - p.beta ^ 2 / p.alpha) *
        (∫ x in (0 : ℝ)..Real.pi, h1DerivL (U.psi : H1Pi) x ^ 2) ≤
      potentialInner p U U := by
  rw [potentialInner_self_eq_integral]
  have hsq (f : L2Pi) := intervalIntegrable_sq_L2Pi f
  have hint (f g : L2Pi) := intervalIntegrable_mul_of_mem_L2Pi f g
  have ju := hsq (h10DerivL U.u)
  have jp := hsq (h1ValL (U.phi : H1Pi))
  have js := hsq (h1ValL (U.psi : H1Pi))
  have j1 := ((ju.add jp).add js).const_mul eps
  have j2 := (hsq (h1DerivL (U.phi : H1Pi))).const_mul
    ((1 / 2) * (p.alpha - p.beta ^ 2 / p.gamma))
  have j3 := (hsq (h1DerivL (U.psi : H1Pi))).const_mul
    ((1 / 2) * (p.gamma - p.beta ^ 2 / p.alpha))
  have hcomb : eps * ((∫ x in (0 : ℝ)..Real.pi, h10DerivL U.u x ^ 2) +
        (∫ x in (0 : ℝ)..Real.pi, h1ValL (U.phi : H1Pi) x ^ 2) +
        (∫ x in (0 : ℝ)..Real.pi, h1ValL (U.psi : H1Pi) x ^ 2)) +
      (1 / 2) * (p.alpha - p.beta ^ 2 / p.gamma) *
        (∫ x in (0 : ℝ)..Real.pi, h1DerivL (U.phi : H1Pi) x ^ 2) +
      (1 / 2) * (p.gamma - p.beta ^ 2 / p.alpha) *
        (∫ x in (0 : ℝ)..Real.pi, h1DerivL (U.psi : H1Pi) x ^ 2) =
      ∫ x in (0 : ℝ)..Real.pi,
        (eps * (h10DerivL U.u x ^ 2 + h1ValL (U.phi : H1Pi) x ^ 2 +
          h1ValL (U.psi : H1Pi) x ^ 2) +
          (1 / 2) * (p.alpha - p.beta ^ 2 / p.gamma) * h1DerivL (U.phi : H1Pi) x ^ 2 +
          (1 / 2) * (p.gamma - p.beta ^ 2 / p.alpha) * h1DerivL (U.psi : H1Pi) x ^ 2) := by
    rw [← intervalIntegral.integral_add ju jp, ← intervalIntegral.integral_add (ju.add jp) js,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add j1 j2, ← intervalIntegral.integral_add (j1.add j2) j3]
  rw [hcomb]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le ((j1.add j2).add j3) ?_ fun x _ ↦ ?_
  · have i1 := (hsq (h10DerivL U.u)).const_mul p.mu
    have i2 := (hsq (h1DerivL (U.phi : H1Pi))).const_mul p.alpha
    have i3 := (hsq (h1DerivL (U.psi : H1Pi))).const_mul p.gamma
    have i4 := (hsq (h1ValL (U.phi : H1Pi))).const_mul p.alpha1
    have i5 := (hsq (h1ValL (U.psi : H1Pi))).const_mul p.alpha2
    have s1 := (((i1.add i2).add i3).add i4).add i5
    have m1 : IntervalIntegrable
        (fun x ↦ (2 * p.beta) * (h1DerivL (U.phi : H1Pi) x * h1DerivL (U.psi : H1Pi) x))
        volume 0 Real.pi := (hint (h1DerivL (U.phi : H1Pi)) (h1DerivL (U.psi : H1Pi))).const_mul _
    have m2 : IntervalIntegrable
        (fun x ↦ (2 * p.b) * (h10DerivL U.u x * h1ValL (U.phi : H1Pi) x))
        volume 0 Real.pi := (hint (h10DerivL U.u) (h1ValL (U.phi : H1Pi))).const_mul _
    have m3 : IntervalIntegrable
        (fun x ↦ (2 * p.d) * (h10DerivL U.u x * h1ValL (U.psi : H1Pi) x))
        volume 0 Real.pi := (hint (h10DerivL U.u) (h1ValL (U.psi : H1Pi))).const_mul _
    have m4 : IntervalIntegrable
        (fun x ↦ (2 * p.alpha3) * (h1ValL (U.phi : H1Pi) x * h1ValL (U.psi : H1Pi) x))
        volume 0 Real.pi := (hint (h1ValL (U.phi : H1Pi)) (h1ValL (U.psi : H1Pi))).const_mul _
    have s2 : IntervalIntegrable (fun x ↦
        2 * p.beta * h1DerivL (U.phi : H1Pi) x * h1DerivL (U.psi : H1Pi) x +
        2 * p.b * h10DerivL U.u x * h1ValL (U.phi : H1Pi) x +
        2 * p.d * h10DerivL U.u x * h1ValL (U.psi : H1Pi) x +
        2 * p.alpha3 * h1ValL (U.phi : H1Pi) x * h1ValL (U.psi : H1Pi) x) volume 0 Real.pi := by
      simpa only [mul_assoc] using ((m1.add m2).add m3).add m4
    simpa only [add_assoc] using s1.add s2
  · have h1 := hpot (h10DerivL U.u x) (h1ValL (U.phi : H1Pi) x) (h1ValL (U.psi : H1Pi) x)
    have h2 := p.grad_potential_lower_bound
      (h1DerivL (U.phi : H1Pi) x) (h1DerivL (U.psi : H1Pi) x)
    linarith only [h1, h2]

private lemma prod_norm_sq_le_six_mul_sum (U : EnergyProd) :
    ‖U‖ ^ 2 ≤ 6 * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + ‖U.phi‖ ^ 2 +
      ‖U.phiVel‖ ^ 2 + ‖U.psi‖ ^ 2 + ‖U.psiVel‖ ^ 2) := by
  set S : ℝ := ‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + ‖U.phi‖ ^ 2 +
    ‖U.phiVel‖ ^ 2 + ‖U.psi‖ ^ 2 + ‖U.psiVel‖ ^ 2
  have hS : 0 ≤ S := by positivity
  have h1_sq : ‖U.u‖ ^ 2 ≤ S := by
    dsimp only [S]
    linarith only [sq_nonneg ‖U.v‖, sq_nonneg ‖U.phi‖, sq_nonneg ‖U.phiVel‖,
      sq_nonneg ‖U.psi‖, sq_nonneg ‖U.psiVel‖]
  have h2_sq : ‖U.v‖ ^ 2 ≤ S := by
    dsimp only [S]
    linarith only [sq_nonneg ‖U.u‖, sq_nonneg ‖U.phi‖, sq_nonneg ‖U.phiVel‖,
      sq_nonneg ‖U.psi‖, sq_nonneg ‖U.psiVel‖]
  have h3_sq : ‖U.phi‖ ^ 2 ≤ S := by
    dsimp only [S]
    linarith only [sq_nonneg ‖U.u‖, sq_nonneg ‖U.v‖, sq_nonneg ‖U.phiVel‖,
      sq_nonneg ‖U.psi‖, sq_nonneg ‖U.psiVel‖]
  have h4_sq : ‖U.phiVel‖ ^ 2 ≤ S := by
    dsimp only [S]
    linarith only [sq_nonneg ‖U.u‖, sq_nonneg ‖U.v‖, sq_nonneg ‖U.phi‖,
      sq_nonneg ‖U.psi‖, sq_nonneg ‖U.psiVel‖]
  have h5_sq : ‖U.psi‖ ^ 2 ≤ S := by
    dsimp only [S]
    linarith only [sq_nonneg ‖U.u‖, sq_nonneg ‖U.v‖, sq_nonneg ‖U.phi‖,
      sq_nonneg ‖U.phiVel‖, sq_nonneg ‖U.psiVel‖]
  have h6_sq : ‖U.psiVel‖ ^ 2 ≤ S := by
    dsimp only [S]
    linarith only [sq_nonneg ‖U.u‖, sq_nonneg ‖U.v‖, sq_nonneg ‖U.phi‖,
      sq_nonneg ‖U.phiVel‖, sq_nonneg ‖U.psi‖]
  have hmax : ‖U‖ ≤ Real.sqrt S :=
    max_le (Real.le_sqrt_of_sq_le h1_sq)
      (max_le (Real.le_sqrt_of_sq_le h2_sq)
        (max_le (Real.le_sqrt_of_sq_le h3_sq)
          (max_le (Real.le_sqrt_of_sq_le h4_sq)
            (max_le (Real.le_sqrt_of_sq_le h5_sq) (Real.le_sqrt_of_sq_le h6_sq)))))
  have hsq : ‖U‖ ^ 2 ≤ S := by
    calc ‖U‖ ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmax 2
      _ = S := Real.sq_sqrt hS
  linarith only [hsq, hS]

/-- Remark `Rk1` (`\label{Rk1}`, lines 284–357): the physical energy quadratic form is coercive
and bounded above with respect to the canonical product norm on `EnergyProd`. -/
theorem exists_energy_norm_bounds (p : DoublePorousParams) :
    ∃ c_low c_high : ℝ, 0 < c_low ∧ 0 < c_high ∧ ∀ U : EnergyProd,
      c_low * ‖U‖ ^ 2 ≤ energyInner p U U ∧ energyInner p U U ≤ c_high * ‖U‖ ^ 2 := by
  obtain ⟨eps, heps, hpot⟩ := p.exists_eps_coercive
  have ha_sub : 0 < p.alpha - p.beta ^ 2 / p.gamma := by
    have hg := p.gamma_pos
    have hdet := p.minor_alpha_gamma
    rw [sub_pos, div_lt_iff₀ hg]
    linarith only [hdet]
  have hg_sub : 0 < p.gamma - p.beta ^ 2 / p.alpha := by
    have ha := p.alpha_pos
    have hdet := p.minor_alpha_gamma
    rw [sub_pos, div_lt_iff₀ ha]
    linarith only [hdet]
  have ha_schur : 0 < (1 / 4) * (p.alpha - p.beta ^ 2 / p.gamma) := by positivity
  have hg_schur : 0 < (1 / 4) * (p.gamma - p.beta ^ 2 / p.alpha) := by positivity
  have heps_half : 0 < eps / 2 := by positivity
  set c_core : ℝ := min p.rho (min p.kappa1 (min p.kappa2
    (min (eps / 2) (min ((1 / 4) * (p.alpha - p.beta ^ 2 / p.gamma))
      ((1 / 4) * (p.gamma - p.beta ^ 2 / p.alpha))))))
  have hc_core : 0 < c_core :=
    lt_min p.rho_pos (lt_min p.kappa1_pos (lt_min p.kappa2_pos
      (lt_min heps_half (lt_min ha_schur hg_schur))))
  set c_low : ℝ := c_core / 6
  set c_high : ℝ :=
    p.rho + p.kappa1 + p.kappa2 + p.mu + p.alpha + p.gamma + p.alpha1 + p.alpha2 +
      2 * |p.beta| + 2 * |p.b| + 2 * |p.d| + 2 * |p.alpha3| + 1
  have hc_low : 0 < c_low := by positivity
  have hc_high : 0 < c_high := by
    have := p.rho_pos
    have := p.kappa1_pos
    have := p.kappa2_pos
    have := p.mu_pos
    have := p.alpha_pos
    have := p.gamma_pos
    have := p.alpha1_pos
    have := p.alpha2_pos
    have := abs_nonneg p.beta
    have := abs_nonneg p.b
    have := abs_nonneg p.d
    have := abs_nonneg p.alpha3
    positivity
  refine ⟨c_low, c_high, hc_low, hc_high, fun U ↦ ⟨?_, ?_⟩⟩
  · have hpot' := potentialInner_lower_bound p U eps hpot
    have h1 : c_core ≤ p.rho := min_le_left _ _
    have h2 : c_core ≤ p.kappa1 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : c_core ≤ p.kappa2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : c_core ≤ eps / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    have h5 : c_core ≤ (1 / 4) * (p.alpha - p.beta ^ 2 / p.gamma) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have h6 : c_core ≤ (1 / 4) * (p.gamma - p.beta ^ 2 / p.alpha) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hkin : kineticInner p U U =
        p.rho * ‖U.v‖ ^ 2 + p.kappa1 * ‖U.phiVel‖ ^ 2 + p.kappa2 * ‖U.psiVel‖ ^ 2 := by
      dsimp only [kineticInner]
      simp only [real_inner_self_eq_norm_sq]
      rfl
    have hw_u := norm_H10_sq_le_two_mul_deriv_sq U.u
    have hw_phi := norm_H1Star_sq_le_two_mul_deriv_sq U.phi
    have hw_psi := norm_H1Star_sq_le_two_mul_deriv_sq U.psi
    have b1 : c_core * ‖U.v‖ ^ 2 ≤ p.rho * ‖U.v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have b2 : c_core * ‖U.phiVel‖ ^ 2 ≤ p.kappa1 * ‖U.phiVel‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have b3 : c_core * ‖U.psiVel‖ ^ 2 ≤ p.kappa2 * ‖U.psiVel‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have b4 : c_core * ‖U.u‖ ^ 2 ≤ eps * ∫ x in (0 : ℝ)..Real.pi, h10DerivL U.u x ^ 2 := by
      calc c_core * ‖U.u‖ ^ 2 ≤ (eps / 2) * ‖U.u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
        _ ≤ (eps / 2) * (2 * ∫ x in (0 : ℝ)..Real.pi, h10DerivL U.u x ^ 2) :=
            mul_le_mul_of_nonneg_left hw_u (by positivity)
        _ = eps * ∫ x in (0 : ℝ)..Real.pi, h10DerivL U.u x ^ 2 := by ring
    have b5 : c_core * ‖U.phi‖ ^ 2 ≤
        (1 / 2) * (p.alpha - p.beta ^ 2 / p.gamma) *
          ∫ x in (0 : ℝ)..Real.pi, h1DerivL (U.phi : H1Pi) x ^ 2 := by
      calc c_core * ‖U.phi‖ ^ 2 ≤
            ((1 / 4) * (p.alpha - p.beta ^ 2 / p.gamma)) * ‖U.phi‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
        _ ≤ ((1 / 4) * (p.alpha - p.beta ^ 2 / p.gamma)) *
              (2 * ∫ x in (0 : ℝ)..Real.pi, h1DerivL (U.phi : H1Pi) x ^ 2) :=
          mul_le_mul_of_nonneg_left hw_phi (by positivity)
        _ = (1 / 2) * (p.alpha - p.beta ^ 2 / p.gamma) *
              ∫ x in (0 : ℝ)..Real.pi, h1DerivL (U.phi : H1Pi) x ^ 2 := by ring
    have b6 : c_core * ‖U.psi‖ ^ 2 ≤
        (1 / 2) * (p.gamma - p.beta ^ 2 / p.alpha) *
          ∫ x in (0 : ℝ)..Real.pi, h1DerivL (U.psi : H1Pi) x ^ 2 := by
      calc c_core * ‖U.psi‖ ^ 2 ≤
            ((1 / 4) * (p.gamma - p.beta ^ 2 / p.alpha)) * ‖U.psi‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
        _ ≤ ((1 / 4) * (p.gamma - p.beta ^ 2 / p.alpha)) *
              (2 * ∫ x in (0 : ℝ)..Real.pi, h1DerivL (U.psi : H1Pi) x ^ 2) :=
          mul_le_mul_of_nonneg_left hw_psi (by positivity)
        _ = (1 / 2) * (p.gamma - p.beta ^ 2 / p.alpha) *
              ∫ x in (0 : ℝ)..Real.pi, h1DerivL (U.psi : H1Pi) x ^ 2 := by ring
    have hnonneg_val : 0 ≤ eps * ((∫ x in (0 : ℝ)..Real.pi, h1ValL (U.phi : H1Pi) x ^ 2) +
        (∫ x in (0 : ℝ)..Real.pi, h1ValL (U.psi : H1Pi) x ^ 2)) := by
      have h1' : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, h1ValL (U.phi : H1Pi) x ^ 2 :=
        intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _
      have h2' : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, h1ValL (U.psi : H1Pi) x ^ 2 :=
        intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _
      positivity
    have hprod := prod_norm_sq_le_six_mul_sum U
    have hmul : c_low * ‖U‖ ^ 2 ≤ c_core * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + ‖U.phi‖ ^ 2 +
        ‖U.phiVel‖ ^ 2 + ‖U.psi‖ ^ 2 + ‖U.psiVel‖ ^ 2) := by
      dsimp only [c_low]
      have h' : (c_core / 6) * ‖U‖ ^ 2 ≤ (c_core / 6) * (6 * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 +
          ‖U.phi‖ ^ 2 + ‖U.phiVel‖ ^ 2 + ‖U.psi‖ ^ 2 + ‖U.psiVel‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      linarith only [h']
    dsimp only [energyInner]
    linarith only [hmul, b1, b2, b3, b4, b5, b6, hkin, hpot', hnonneg_val]
  · have nu : ‖h10DerivL U.u‖ ≤ ‖U‖ := by
      rw [h10DerivL_apply, h1DerivL_apply]
      exact (TauCeti.W1p.norm_gradient_le (U.u : H1Pi)).trans (le_max_left _ _)
    have nv : ‖U.v‖ ≤ ‖U‖ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have nphi_v : ‖h1ValL (U.phi : H1Pi)‖ ≤ ‖U‖ := by
      rw [h1ValL_apply]
      exact (TauCeti.W1p.norm_value_le (U.phi : H1Pi)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have nphi_d : ‖h1DerivL (U.phi : H1Pi)‖ ≤ ‖U‖ := by
      rw [h1DerivL_apply]
      exact (TauCeti.W1p.norm_gradient_le (U.phi : H1Pi)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have nphiVel : ‖(U.phiVel : L2Pi)‖ ≤ ‖U‖ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have npsi_v : ‖h1ValL (U.psi : H1Pi)‖ ≤ ‖U‖ := by
      rw [h1ValL_apply]
      exact (TauCeti.W1p.norm_value_le (U.psi : H1Pi)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    have npsi_d : ‖h1DerivL (U.psi : H1Pi)‖ ≤ ‖U‖ := by
      rw [h1DerivL_apply]
      exact (TauCeti.W1p.norm_gradient_le (U.psi : H1Pi)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    have npsiVel : ‖(U.psiVel : L2Pi)‖ ≤ ‖U‖ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have ip_le {f g : L2Pi} (hf : ‖f‖ ≤ ‖U‖) (hg : ‖g‖ ≤ ‖U‖) :
        ⟪f, g⟫_ℝ ≤ ‖U‖ ^ 2 := by
      calc ⟪f, g⟫_ℝ ≤ ‖f‖ * ‖g‖ := real_inner_le_norm f g
        _ ≤ ‖U‖ * ‖U‖ := mul_le_mul hf hg (norm_nonneg _) (norm_nonneg _)
        _ = ‖U‖ ^ 2 := (sq ‖U‖).symm
    have ip_abs {f g : L2Pi} (hf : ‖f‖ ≤ ‖U‖) (hg : ‖g‖ ≤ ‖U‖) :
        |⟪f, g⟫_ℝ| ≤ ‖U‖ ^ 2 := by
      calc |⟪f, g⟫_ℝ| ≤ ‖f‖ * ‖g‖ := abs_real_inner_le_norm f g
        _ ≤ ‖U‖ * ‖U‖ := mul_le_mul hf hg (norm_nonneg _) (norm_nonneg _)
        _ = ‖U‖ ^ 2 := (sq ‖U‖).symm
    have t1 : p.rho * ⟪U.v, U.v⟫_ℝ ≤ p.rho * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (ip_le nv nv) p.rho_pos.le
    have t2 : p.kappa1 * ⟪(U.phiVel : L2Pi), (U.phiVel : L2Pi)⟫_ℝ ≤ p.kappa1 * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (ip_le nphiVel nphiVel) p.kappa1_pos.le
    have t3 : p.kappa2 * ⟪(U.psiVel : L2Pi), (U.psiVel : L2Pi)⟫_ℝ ≤ p.kappa2 * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (ip_le npsiVel npsiVel) p.kappa2_pos.le
    have t4 : p.mu * ⟪h10DerivL U.u, h10DerivL U.u⟫_ℝ ≤ p.mu * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (ip_le nu nu) p.mu_pos.le
    have t5 : p.alpha * ⟪h1DerivL (U.phi : H1Pi), h1DerivL (U.phi : H1Pi)⟫_ℝ ≤ p.alpha * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (ip_le nphi_d nphi_d) p.alpha_pos.le
    have t6 : p.gamma * ⟪h1DerivL (U.psi : H1Pi), h1DerivL (U.psi : H1Pi)⟫_ℝ ≤ p.gamma * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (ip_le npsi_d npsi_d) p.gamma_pos.le
    have t7 : p.alpha1 * ⟪h1ValL (U.phi : H1Pi), h1ValL (U.phi : H1Pi)⟫_ℝ ≤ p.alpha1 * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (ip_le nphi_v nphi_v) p.alpha1_pos.le
    have t8 : p.alpha2 * ⟪h1ValL (U.psi : H1Pi), h1ValL (U.psi : H1Pi)⟫_ℝ ≤ p.alpha2 * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (ip_le npsi_v npsi_v) p.alpha2_pos.le
    have t9 : p.beta * (⟪h1DerivL (U.phi : H1Pi), h1DerivL (U.psi : H1Pi)⟫_ℝ +
        ⟪h1DerivL (U.psi : H1Pi), h1DerivL (U.phi : H1Pi)⟫_ℝ) ≤ (2 * |p.beta|) * ‖U‖ ^ 2 := by
      calc p.beta * (⟪h1DerivL (U.phi : H1Pi), h1DerivL (U.psi : H1Pi)⟫_ℝ +
            ⟪h1DerivL (U.psi : H1Pi), h1DerivL (U.phi : H1Pi)⟫_ℝ)
          ≤ |p.beta * (⟪h1DerivL (U.phi : H1Pi), h1DerivL (U.psi : H1Pi)⟫_ℝ +
            ⟪h1DerivL (U.psi : H1Pi), h1DerivL (U.phi : H1Pi)⟫_ℝ)| := le_abs_self _
        _ ≤ |p.beta| * (|⟪h1DerivL (U.phi : H1Pi), h1DerivL (U.psi : H1Pi)⟫_ℝ| +
            |⟪h1DerivL (U.psi : H1Pi), h1DerivL (U.phi : H1Pi)⟫_ℝ|) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ |p.beta| * (‖U‖ ^ 2 + ‖U‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (ip_abs nphi_d npsi_d) (ip_abs npsi_d nphi_d))
            (abs_nonneg _)
        _ = (2 * |p.beta|) * ‖U‖ ^ 2 := by ring
    have t10 : p.b * (⟪h10DerivL U.u, h1ValL (U.phi : H1Pi)⟫_ℝ +
        ⟪h1ValL (U.phi : H1Pi), h10DerivL U.u⟫_ℝ) ≤ (2 * |p.b|) * ‖U‖ ^ 2 := by
      calc p.b * (⟪h10DerivL U.u, h1ValL (U.phi : H1Pi)⟫_ℝ +
            ⟪h1ValL (U.phi : H1Pi), h10DerivL U.u⟫_ℝ)
          ≤ |p.b * (⟪h10DerivL U.u, h1ValL (U.phi : H1Pi)⟫_ℝ +
            ⟪h1ValL (U.phi : H1Pi), h10DerivL U.u⟫_ℝ)| := le_abs_self _
        _ ≤ |p.b| * (|⟪h10DerivL U.u, h1ValL (U.phi : H1Pi)⟫_ℝ| +
            |⟪h1ValL (U.phi : H1Pi), h10DerivL U.u⟫_ℝ|) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ |p.b| * (‖U‖ ^ 2 + ‖U‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (ip_abs nu nphi_v) (ip_abs nphi_v nu))
            (abs_nonneg _)
        _ = (2 * |p.b|) * ‖U‖ ^ 2 := by ring
    have t11 : p.d * (⟪h10DerivL U.u, h1ValL (U.psi : H1Pi)⟫_ℝ +
        ⟪h1ValL (U.psi : H1Pi), h10DerivL U.u⟫_ℝ) ≤ (2 * |p.d|) * ‖U‖ ^ 2 := by
      calc p.d * (⟪h10DerivL U.u, h1ValL (U.psi : H1Pi)⟫_ℝ +
            ⟪h1ValL (U.psi : H1Pi), h10DerivL U.u⟫_ℝ)
          ≤ |p.d * (⟪h10DerivL U.u, h1ValL (U.psi : H1Pi)⟫_ℝ +
            ⟪h1ValL (U.psi : H1Pi), h10DerivL U.u⟫_ℝ)| := le_abs_self _
        _ ≤ |p.d| * (|⟪h10DerivL U.u, h1ValL (U.psi : H1Pi)⟫_ℝ| +
            |⟪h1ValL (U.psi : H1Pi), h10DerivL U.u⟫_ℝ|) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ |p.d| * (‖U‖ ^ 2 + ‖U‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (ip_abs nu npsi_v) (ip_abs npsi_v nu))
            (abs_nonneg _)
        _ = (2 * |p.d|) * ‖U‖ ^ 2 := by ring
    have t12 : p.alpha3 * (⟪h1ValL (U.phi : H1Pi), h1ValL (U.psi : H1Pi)⟫_ℝ +
        ⟪h1ValL (U.psi : H1Pi), h1ValL (U.phi : H1Pi)⟫_ℝ) ≤ (2 * |p.alpha3|) * ‖U‖ ^ 2 := by
      calc p.alpha3 * (⟪h1ValL (U.phi : H1Pi), h1ValL (U.psi : H1Pi)⟫_ℝ +
            ⟪h1ValL (U.psi : H1Pi), h1ValL (U.phi : H1Pi)⟫_ℝ)
          ≤ |p.alpha3 * (⟪h1ValL (U.phi : H1Pi), h1ValL (U.psi : H1Pi)⟫_ℝ +
            ⟪h1ValL (U.psi : H1Pi), h1ValL (U.phi : H1Pi)⟫_ℝ)| := le_abs_self _
        _ ≤ |p.alpha3| * (|⟪h1ValL (U.phi : H1Pi), h1ValL (U.psi : H1Pi)⟫_ℝ| +
            |⟪h1ValL (U.psi : H1Pi), h1ValL (U.phi : H1Pi)⟫_ℝ|) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ |p.alpha3| * (‖U‖ ^ 2 + ‖U‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (ip_abs nphi_v npsi_v) (ip_abs npsi_v nphi_v))
            (abs_nonneg _)
        _ = (2 * |p.alpha3|) * ‖U‖ ^ 2 := by ring
    have hsum_le : energyInner p U U ≤
        (p.rho + p.kappa1 + p.kappa2 + p.mu + p.alpha + p.gamma + p.alpha1 + p.alpha2 +
          2 * |p.beta| + 2 * |p.b| + 2 * |p.d| + 2 * |p.alpha3|) * ‖U‖ ^ 2 := by
      dsimp only [energyInner, kineticInner, potentialInner]
      linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
    have h1_le : (p.rho + p.kappa1 + p.kappa2 + p.mu + p.alpha + p.gamma + p.alpha1 + p.alpha2 +
          2 * |p.beta| + 2 * |p.b| + 2 * |p.d| + 2 * |p.alpha3|) * ‖U‖ ^ 2 ≤ c_high * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp only [c_high]; linarith only) (sq_nonneg ‖U‖)
    linarith only [hsum_le, h1_le]

private lemma kineticInner_symm (p : DoublePorousParams) (U V : EnergyProd) :
    kineticInner p V U = kineticInner p U V := by
  dsimp only [kineticInner]
  rw [inner_L2Pi_symm V.v U.v, inner_L2Pi_symm (V.phiVel : L2Pi) (U.phiVel : L2Pi),
    inner_L2Pi_symm (V.psiVel : L2Pi) (U.psiVel : L2Pi)]

private lemma potentialInner_symm_aux (p : DoublePorousParams)
    (du₁ dphi₁ dpsi₁ vphi₁ vpsi₁ du₂ dphi₂ dpsi₂ vphi₂ vpsi₂ : L2Pi) :
    p.mu * ⟪du₂, du₁⟫_ℝ +
      p.alpha * ⟪dphi₂, dphi₁⟫_ℝ +
      p.gamma * ⟪dpsi₂, dpsi₁⟫_ℝ +
      p.alpha1 * ⟪vphi₂, vphi₁⟫_ℝ +
      p.alpha2 * ⟪vpsi₂, vpsi₁⟫_ℝ +
      p.beta * (⟪dphi₂, dpsi₁⟫_ℝ + ⟪dpsi₂, dphi₁⟫_ℝ) +
      p.b * (⟪du₂, vphi₁⟫_ℝ + ⟪vphi₂, du₁⟫_ℝ) +
      p.d * (⟪du₂, vpsi₁⟫_ℝ + ⟪vpsi₂, du₁⟫_ℝ) +
      p.alpha3 * (⟪vphi₂, vpsi₁⟫_ℝ + ⟪vpsi₂, vphi₁⟫_ℝ) =
    p.mu * ⟪du₁, du₂⟫_ℝ +
      p.alpha * ⟪dphi₁, dphi₂⟫_ℝ +
      p.gamma * ⟪dpsi₁, dpsi₂⟫_ℝ +
      p.alpha1 * ⟪vphi₁, vphi₂⟫_ℝ +
      p.alpha2 * ⟪vpsi₁, vpsi₂⟫_ℝ +
      p.beta * (⟪dphi₁, dpsi₂⟫_ℝ + ⟪dpsi₁, dphi₂⟫_ℝ) +
      p.b * (⟪du₁, vphi₂⟫_ℝ + ⟪vphi₁, du₂⟫_ℝ) +
      p.d * (⟪du₁, vpsi₂⟫_ℝ + ⟪vpsi₁, du₂⟫_ℝ) +
      p.alpha3 * (⟪vphi₁, vpsi₂⟫_ℝ + ⟪vpsi₁, vphi₂⟫_ℝ) := by
  rw [inner_L2Pi_symm du₂ du₁, inner_L2Pi_symm dphi₂ dphi₁, inner_L2Pi_symm dpsi₂ dpsi₁,
    inner_L2Pi_symm vphi₂ vphi₁, inner_L2Pi_symm vpsi₂ vpsi₁,
    inner_L2Pi_symm dphi₂ dpsi₁, inner_L2Pi_symm dpsi₂ dphi₁,
    inner_L2Pi_symm du₂ vphi₁, inner_L2Pi_symm vphi₂ du₁,
    inner_L2Pi_symm du₂ vpsi₁, inner_L2Pi_symm vpsi₂ du₁,
    inner_L2Pi_symm vphi₂ vpsi₁, inner_L2Pi_symm vpsi₂ vphi₁]
  ring

private lemma potentialInner_symm (p : DoublePorousParams) (U V : EnergyProd) :
    potentialInner p V U = potentialInner p U V :=
  potentialInner_symm_aux p (h10DerivL U.u) (h1DerivL (U.phi : H1Pi)) (h1DerivL (U.psi : H1Pi))
    (h1ValL (U.phi : H1Pi)) (h1ValL (U.psi : H1Pi)) (h10DerivL V.u) (h1DerivL (V.phi : H1Pi))
    (h1DerivL (V.psi : H1Pi)) (h1ValL (V.phi : H1Pi)) (h1ValL (V.psi : H1Pi))

theorem energyInner_symm (p : DoublePorousParams) (U V : EnergyProd) :
    energyInner p V U = energyInner p U V := by
  dsimp only [energyInner]
  rw [kineticInner_symm, potentialInner_symm]

theorem energyInner_add_left (p : DoublePorousParams) (U V W : EnergyProd) :
    energyInner p (U + V) W = energyInner p U W + energyInner p V W := by
  dsimp only [energyInner, kineticInner, potentialInner, EnergyProd.u, EnergyProd.v,
    EnergyProd.phi, EnergyProd.phiVel, EnergyProd.psi, EnergyProd.psiVel]
  simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, inner_add_left]
  ring

theorem energyInner_smul_left (p : DoublePorousParams) (U V : EnergyProd) (r : ℝ) :
    energyInner p (r • U) V = r * energyInner p U V := by
  dsimp only [energyInner, kineticInner, potentialInner, EnergyProd.u, EnergyProd.v,
    EnergyProd.phi, EnergyProd.phiVel, EnergyProd.psi, EnergyProd.psiVel]
  simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul, inner_smul_left,
    RCLike.conj_to_real]
  ring

/-- Canonical energy Hilbert space `ℋ` equipped with the physical inner product `energyInner`. -/
@[ext]
structure EnergyState (p : DoublePorousParams) where
  /-- Underlying state tuple `(u, v, φ, ϕ, ψ, w)`. -/
  toProd : EnergyProd

namespace EnergyState

variable (p : DoublePorousParams)

instance : Zero (EnergyState p) := ⟨⟨0⟩⟩
instance : Add (EnergyState p) := ⟨fun U V ↦ ⟨U.toProd + V.toProd⟩⟩
instance : Neg (EnergyState p) := ⟨fun U ↦ ⟨-U.toProd⟩⟩
instance : Sub (EnergyState p) := ⟨fun U V ↦ ⟨U.toProd - V.toProd⟩⟩
instance : SMul ℕ (EnergyState p) := ⟨fun n U ↦ ⟨n • U.toProd⟩⟩
instance : SMul ℤ (EnergyState p) := ⟨fun n U ↦ ⟨n • U.toProd⟩⟩
instance : SMul ℝ (EnergyState p) := ⟨fun r U ↦ ⟨r • U.toProd⟩⟩

@[simp] theorem toProd_zero : (0 : EnergyState p).toProd = 0 := rfl
@[simp] theorem toProd_add (U V : EnergyState p) : (U + V).toProd = U.toProd + V.toProd := rfl
@[simp] theorem toProd_neg (U : EnergyState p) : (-U).toProd = -U.toProd := rfl
@[simp] theorem toProd_sub (U V : EnergyState p) : (U - V).toProd = U.toProd - V.toProd := rfl
@[simp] theorem toProd_nsmul (n : ℕ) (U : EnergyState p) : (n • U).toProd = n • U.toProd := rfl
@[simp] theorem toProd_zsmul (n : ℤ) (U : EnergyState p) : (n • U).toProd = n • U.toProd := rfl
@[simp] theorem toProd_smul (r : ℝ) (U : EnergyState p) : (r • U).toProd = r • U.toProd := rfl

instance : AddCommGroup (EnergyState p) where
  add_assoc U V W := EnergyState.ext (add_assoc U.toProd V.toProd W.toProd)
  zero_add U := EnergyState.ext (zero_add U.toProd)
  add_zero U := EnergyState.ext (add_zero U.toProd)
  nsmul n U := n • U
  nsmul_zero U := EnergyState.ext (zero_nsmul U.toProd)
  nsmul_succ n U := EnergyState.ext (succ_nsmul U.toProd n)
  zsmul n U := n • U
  zsmul_zero' U := EnergyState.ext (zero_zsmul U.toProd)
  zsmul_succ' n U := EnergyState.ext (SubNegMonoid.zsmul_succ' n U.toProd)
  zsmul_neg' n U := EnergyState.ext (SubNegMonoid.zsmul_neg' n U.toProd)
  neg_add_cancel U := EnergyState.ext (neg_add_cancel U.toProd)
  add_comm U V := EnergyState.ext (add_comm U.toProd V.toProd)
  sub_eq_add_neg U V := EnergyState.ext (sub_eq_add_neg U.toProd V.toProd)

instance : Module ℝ (EnergyState p) where
  one_smul U := EnergyState.ext (one_smul ℝ U.toProd)
  mul_smul r s U := EnergyState.ext (mul_smul r s U.toProd)
  smul_zero r := EnergyState.ext (smul_zero r)
  smul_add r U V := EnergyState.ext (smul_add r U.toProd V.toProd)
  add_smul r s U := EnergyState.ext (add_smul r s U.toProd)
  zero_smul U := EnergyState.ext (zero_smul ℝ U.toProd)

instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ (EnergyState p) where
  inner U V := energyInner p U.toProd V.toProd
  conj_inner_symm U V := by
    simp only [RCLike.conj_to_real]
    exact energyInner_symm p U.toProd V.toProd
  re_inner_nonneg U := by
    simp only [RCLike.re_to_real]
    obtain ⟨c_low, _, hc_low, _, hbound⟩ := exists_energy_norm_bounds p
    have h1 := (hbound U.toProd).1
    have h2 : 0 ≤ c_low * ‖U.toProd‖ ^ 2 := by positivity
    linarith only [h1, h2]
  definite U hU := by
    obtain ⟨c_low, _, hc_low, _, hbound⟩ := exists_energy_norm_bounds p
    have h1 := (hbound U.toProd).1
    rw [hU] at h1
    have hsq : ‖U.toProd‖ ^ 2 ≤ 0 := by nlinarith only [h1, hc_low]
    have hnorm : ‖U.toProd‖ = 0 := le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero (le_refl 0) (by simpa using hsq)) (norm_nonneg _)
    exact EnergyState.ext (norm_eq_zero.mp hnorm)
  add_left U V W := energyInner_add_left p U.toProd V.toProd W.toProd
  smul_left U V r := energyInner_smul_left p U.toProd V.toProd r

instance instNormedAddCommGroup : NormedAddCommGroup (EnergyState p) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance instInnerProductSpace : InnerProductSpace ℝ (EnergyState p) :=
  InnerProductSpace.ofCore (instInnerProductSpaceCore p).toCore

@[simp]
theorem inner_eq (U V : EnergyState p) :
    ⟪U, V⟫_ℝ = energyInner p U.toProd V.toProd := rfl

@[simp]
theorem norm_sq_eq (U : EnergyState p) :
    ‖U‖ ^ 2 = 2 * energy p U.toProd := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, energy_eq_half_energyInner]
  ring

/-- Two-sided norm equivalence between `EnergyState p` and the product norm on `EnergyProd`. -/
theorem exists_norm_equiv :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ U : EnergyState p,
      ‖U.toProd‖ ≤ C₁ * ‖U‖ ∧ ‖U‖ ≤ C₂ * ‖U.toProd‖ := by
  obtain ⟨c_low, c_high, hc_low, hc_high, hbound⟩ := exists_energy_norm_bounds p
  refine ⟨Real.sqrt (1 / c_low), Real.sqrt c_high, by positivity, by positivity, fun U ↦ ⟨?_, ?_⟩⟩
  · have h1 := (hbound U.toProd).1
    have hnorm : energyInner p U.toProd U.toProd = ‖U‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq]
    rw [hnorm] at h1
    have hsq : ‖U.toProd‖ ^ 2 ≤ (Real.sqrt (1 / c_low) * ‖U‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc ‖U.toProd‖ ^ 2 = (1 / c_low) * (c_low * ‖U.toProd‖ ^ 2) := by field_simp
        _ ≤ (1 / c_low) * ‖U‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  · have h2 := (hbound U.toProd).2
    have hnorm : energyInner p U.toProd U.toProd = ‖U‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq]
    rw [hnorm] at h2
    have hsq : ‖U‖ ^ 2 ≤ (Real.sqrt c_high * ‖U.toProd‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_high.le]
      exact h2
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

instance instCompleteSpace : CompleteSpace (EnergyState p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨C₁, C₂, hC₁, hC₂, heq⟩ := exists_norm_equiv p
  have hprod_cauchy : CauchySeq (fun n ↦ (u n).toProd) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / C₁) (div_pos hε hC₁)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := (heq (u m - u n)).1
    have h2 : ‖u m - u n‖ < ε / C₁ := by
      simpa only [dist_eq_norm] using hN m hm n hn
    calc ‖(u m).toProd - (u n).toProd‖ = ‖(u m - u n).toProd‖ := rfl
      _ ≤ C₁ * ‖u m - u n‖ := h1
      _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left h2 hC₁
      _ = ε := mul_div_cancel₀ _ hC₁.ne'
  obtain ⟨x_prod, hx⟩ := cauchySeq_tendsto_of_complete hprod_cauchy
  refine ⟨⟨x_prod⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hx (ε / C₂) (div_pos hε hC₂)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 := (heq (u n - ⟨x_prod⟩)).2
  have h2 : ‖(u n).toProd - x_prod‖ < ε / C₂ := by
    simpa only [dist_eq_norm] using hN n hn
  calc ‖u n - ⟨x_prod⟩‖ ≤ C₂ * ‖(u n - ⟨x_prod⟩).toProd‖ := h1
    _ = C₂ * ‖(u n).toProd - x_prod‖ := rfl
    _ < C₂ * (ε / C₂) := mul_lt_mul_of_pos_left h2 hC₂
    _ = ε := mul_div_cancel₀ _ hC₂.ne'

/-- Continuous linear equivalence between `EnergyState p` and `EnergyProd`. -/
def toProdEquiv : EnergyState p ≃L[ℝ] EnergyProd :=
  let h := exists_norm_equiv p
  let lin : EnergyState p ≃ₗ[ℝ] EnergyProd :=
    { toFun := EnergyState.toProd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := EnergyState.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  { lin with
    continuous_toFun :=
      (lin.toLinearMap.mkContinuous h.choose fun U ↦ (h.choose_spec.choose_spec.2.2 U).1).continuous
    continuous_invFun :=
      (lin.symm.toLinearMap.mkContinuous h.choose_spec.choose
        fun V ↦ (h.choose_spec.choose_spec.2.2 ⟨V⟩).2).continuous }

end EnergyState

end Papers.arxiv_2307_12690

end
