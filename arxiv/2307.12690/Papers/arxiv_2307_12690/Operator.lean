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

public import Papers.arxiv_2307_12690.Semigroup

/-!
# Unbounded Double-Porous Differential Operator and Energy Dissipation

This module defines the unbounded matrix differential operator
$\mathcal{A} : D(\mathcal{A}) \subset \mathcal{H} \to \mathcal{H}$ for the
one-dimensional double-porous elastic system with visco-porous dampings (`arXiv:2307.12690`,
Section 2), establishes the exact energy dissipation identity, and proves
dissipativity of $\mathcal{A}$.

## Main declarations

* `OperatorDomainData`, `domainLift`, `operatorFormula`, `doublePorousOperator`: the domain
  $D(\mathcal{A}) = (H^2(0,\pi)\cap H_0^1(0,\pi)) \times H_0^1(0,\pi) \times H_\ast^2(0,\pi)
  \times H_\ast^1(0,\pi) \times H_\ast^2(0,\pi) \times H_\ast^1(0,\pi)$ and operator
  $\mathcal{A}$.
* `inner_doublePorousOperator_self`, `inner_doublePorousOperator_self_le_zero`: Lemma 1 — exact
  dissipation identity and coercive non-positivity.
* `isDissipative_doublePorousOperator`: dissipativity of $\mathcal{A}$ on $\mathcal{H}$.

## Source correspondence

* `main.tex` (`arXiv:2307.12690`):
  - Section 2 (`\label{B1}`, lines 456–485) — `inner_doublePorousOperator_self`,
    `inner_doublePorousOperator_self_le_zero`.
  - Section 2 (`\label{9}`, lines 507–569) — `OperatorDomainData`, `domainLift`,
    `doublePorousOperator`.
  - Section 2 (Theorem 1 proof, lines 634–641) — `isDissipative_doublePorousOperator`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_12690

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureOmegaPiOp :
    IsFiniteMeasure (volume.restrict (omegaPi : Set ℝ)) :=
  ⟨by simp⟩

/-- Canonical embedding `H²(0, π) ∩ H¹₀(0, π) →L[ℝ] H¹₀(0, π)`. -/
def h2DirichletToH10L : H2DirichletPi →L[ℝ] H10Pi :=
  (h2LowerL.comp h2DirichletSubmodule.subtypeL).codRestrict
    (TauCeti.w1p0Submodule volume omegaPi 2).toSubmodule
    fun u ↦ (mem_h2DirichletSubmodule_iff _).mp u.2

theorem h2DirichletToH10L_coe (u : H2DirichletPi) :
    (h2DirichletToH10L u : H1Pi) = h2LowerL (u : H2Pi) := by
  dsimp only [h2DirichletToH10L]
  rfl

theorem h2DirichletToH10L_injective : Function.Injective h2DirichletToH10L := by
  intro u v huv
  have h1 : h2LowerL (u : H2Pi) = h2LowerL (v : H2Pi) := congrArg Subtype.val huv
  rw [h2LowerL_apply, h2LowerL_apply] at h1
  exact Subtype.ext (TauCeti.Wkp.ext_lowerOrder 1 h1)

/-- Canonical embedding `H²_*(0, π) →L[ℝ] H¹_*(0, π)`. -/
def h2StarToH1StarL : H2StarPi →L[ℝ] H1StarPi :=
  (h2LowerL.comp h2StarSubmodule.subtypeL).codRestrict
    h1StarSubmodule fun φ ↦ ((mem_h2StarSubmodule_iff _).mp φ.2).1

theorem h2StarToH1StarL_coe (φ : H2StarPi) :
    (h2StarToH1StarL φ : H1Pi) = h2LowerL (φ : H2Pi) := by
  dsimp only [h2StarToH1StarL]
  rfl

theorem h2StarToH1StarL_injective : Function.Injective h2StarToH1StarL := by
  intro φ ψ hφψ
  have h1 : (h2StarToH1StarL φ : H1Pi) = (h2StarToH1StarL ψ : H1Pi) := congrArg Subtype.val hφψ
  rw [h2StarToH1StarL_coe, h2StarToH1StarL_coe, h2LowerL_apply, h2LowerL_apply] at h1
  exact Subtype.ext (TauCeti.Wkp.ext_lowerOrder 1 h1)

theorem h10ValL_injective : Function.Injective h10ValL := by
  intro u v huv
  rw [h10ValL_apply, h10ValL_apply, h1ValL_apply, h1ValL_apply] at huv
  exact Subtype.ext (TauCeti.W1p.ext_value huv)

theorem h1StarValL_injective : Function.Injective h1StarValL := by
  intro φ ψ hφψ
  have h1 : h1ValL (φ : H1Pi) = h1ValL (ψ : H1Pi) := by
    simpa only [h1StarValL_coe] using congrArg Subtype.val hφψ
  rw [h1ValL_apply, h1ValL_apply] at h1
  exact Subtype.ext (TauCeti.W1p.ext_value h1)

/-- Regularity tuple `(u, v, φ, ϕ, ψ, w)` parameterizing the operator domain `D(𝒜)`:
`(H²(0, π) ∩ H¹₀(0, π)) × H¹₀(0, π) × H²_*(0, π) × H¹_*(0, π) × H²_*(0, π) × H¹_*(0, π)`. -/
abbrev OperatorDomainData :=
  H2DirichletPi × H10Pi × H2StarPi × H1StarPi × H2StarPi × H1StarPi

private def domainLiftProd (d : OperatorDomainData) : EnergyProd :=
  (h2DirichletToH10L d.1,
    h10ValL d.2.1,
    h2StarToH1StarL d.2.2.1,
    h1StarValL d.2.2.2.1,
    h2StarToH1StarL d.2.2.2.2.1,
    h1StarValL d.2.2.2.2.2)

/-- Canonical linear embedding of `OperatorDomainData` into the energy Hilbert space `ℋ`. -/
def domainLift (p : DoublePorousParams) : OperatorDomainData →ₗ[ℝ] EnergyState p where
  toFun d := ⟨domainLiftProd d⟩
  map_add' d₁ d₂ := by
    apply EnergyState.ext
    simp only [EnergyState.toProd_add, domainLiftProd, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
      map_add]
  map_smul' r d := by
    apply EnergyState.ext
    simp only [RingHom.id_apply, EnergyState.toProd_smul, domainLiftProd, Prod.smul_fst,
      Prod.smul_snd, Prod.smul_mk, map_smul]

theorem domainLift_injective (p : DoublePorousParams) : Function.Injective (domainLift p) := by
  intro d₁ d₂ h
  have hp : (domainLift p d₁).toProd = (domainLift p d₂).toProd := congrArg EnergyState.toProd h
  dsimp only [domainLift, LinearMap.coe_mk, AddHom.coe_mk, domainLiftProd] at hp
  have h1 : d₁.1 = d₂.1 := h2DirichletToH10L_injective (congrArg Prod.fst hp)
  have h2 : d₁.2.1 = d₂.2.1 := h10ValL_injective (congrArg (fun x ↦ x.2.1) hp)
  have h3 : d₁.2.2.1 = d₂.2.2.1 := h2StarToH1StarL_injective (congrArg (fun x ↦ x.2.2.1) hp)
  have h4 : d₁.2.2.2.1 = d₂.2.2.2.1 := h1StarValL_injective (congrArg (fun x ↦ x.2.2.2.1) hp)
  have h5 : d₁.2.2.2.2.1 = d₂.2.2.2.2.1 :=
    h2StarToH1StarL_injective (congrArg (fun x ↦ x.2.2.2.2.1) hp)
  have h6 : d₁.2.2.2.2.2 = d₂.2.2.2.2.2 :=
    h1StarValL_injective (congrArg (fun x ↦ x.2.2.2.2.2) hp)
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 (Prod.ext h5 h6))))

theorem domainLift_toProd (p : DoublePorousParams) (d : OperatorDomainData) :
    (domainLift p d).toProd =
      (h2DirichletToH10L d.1,
        h10ValL d.2.1,
        h2StarToH1StarL d.2.2.1,
        h1StarValL d.2.2.2.1,
        h2StarToH1StarL d.2.2.2.2.1,
        h1StarValL d.2.2.2.2.2) := by
  dsimp only [domainLift, domainLiftProd]
  rfl

theorem domainLift_u (p : DoublePorousParams) (d : OperatorDomainData) :
    (domainLift p d).toProd.u = h2DirichletToH10L d.1 := by
  rw [EnergyProd.u_def, domainLift_toProd]

theorem domainLift_v (p : DoublePorousParams) (d : OperatorDomainData) :
    (domainLift p d).toProd.v = h10ValL d.2.1 := by
  rw [EnergyProd.v_def, domainLift_toProd]

theorem domainLift_phi (p : DoublePorousParams) (d : OperatorDomainData) :
    (domainLift p d).toProd.phi = h2StarToH1StarL d.2.2.1 := by
  rw [EnergyProd.phi_def, domainLift_toProd]

theorem domainLift_phiVel (p : DoublePorousParams) (d : OperatorDomainData) :
    (domainLift p d).toProd.phiVel = h1StarValL d.2.2.2.1 := by
  rw [EnergyProd.phiVel_def, domainLift_toProd]

theorem domainLift_psi (p : DoublePorousParams) (d : OperatorDomainData) :
    (domainLift p d).toProd.psi = h2StarToH1StarL d.2.2.2.2.1 := by
  rw [EnergyProd.psi_def, domainLift_toProd]

theorem domainLift_psiVel (p : DoublePorousParams) (d : OperatorDomainData) :
    (domainLift p d).toProd.psiVel = h1StarValL d.2.2.2.2.2 := by
  rw [EnergyProd.psiVel_def, domainLift_toProd]

/-- Integral of `h10DerivL u` on `(0, π)` vanishes for every `u ∈ H¹₀(0, π)`. -/
theorem integral_h10DerivL_eq_zero (u : H10Pi) :
    ∫ x in (0 : ℝ)..Real.pi, h10DerivL u x = 0 := by
  have hibp := integral_H10_mul_deriv_eq_neg u (TauCeti.W1p.const 1 : H1Pi)
  have hconst : h1DerivL (TauCeti.W1p.const 1 : H1Pi) = 0 := by
    rw [h1DerivL_apply]
    exact TauCeti.W1p.gradient_const (mu := volume) (Omega := omegaPi) (p := 2) (1 : ℝ)
  rw [hconst] at hibp
  have hlhs : ∫ x in (0 : ℝ)..Real.pi, h10ValL u x * (0 : L2Pi) x = 0 := by
    rw [← inner_L2Pi_eq_integral, inner_zero_right]
  have hrhs : ∫ x in (0 : ℝ)..Real.pi, h10DerivL u x * h1ValL (TauCeti.W1p.const 1 : H1Pi) x =
      ∫ x in (0 : ℝ)..Real.pi, h10DerivL u x := by
    rw [intervalIntegral_pi_eq_setIntegral, intervalIntegral_pi_eq_setIntegral]
    refine MeasureTheory.integral_congr_ae ?_
    rw [h1ValL_apply, TauCeti.W1p.value_const]
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ)]
      with x hx
    change h10DerivL u x *
        ((Lp.const 2 (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ) : L2Pi) : ℝ → ℝ) x =
      h10DerivL u x
    rw [hx, Function.const_apply, mul_one]
  rw [hlhs, hrhs] at hibp
  linarith only [hibp]

/-- Integral of `h2Deriv2L φ` on `(0, π)` vanishes for every `φ ∈ H²_*(0, π)` by the Neumann
boundary conditions `φ'(0) = φ'(π) = 0`. -/
theorem integral_h2Deriv2L_eq_zero_of_H2Star (φ : H2StarPi) :
    ∫ x in (0 : ℝ)..Real.pi, h2Deriv2L (φ : H2Pi) x = 0 := by
  have hibp := integral_H2Star_deriv2_mul_H1_eq_neg φ (TauCeti.W1p.const 1 : H1Pi)
  have hconst : h1DerivL (TauCeti.W1p.const 1 : H1Pi) = 0 := by
    rw [h1DerivL_apply]
    exact TauCeti.W1p.gradient_const (mu := volume) (Omega := omegaPi) (p := 2) (1 : ℝ)
  rw [hconst] at hibp
  have hrhs : ∫ x in (0 : ℝ)..Real.pi,
      h1DerivL (h2LowerL (φ : H2Pi)) x * (0 : L2Pi) x = 0 := by
    rw [← inner_L2Pi_eq_integral, inner_zero_right]
  have hlhs : ∫ x in (0 : ℝ)..Real.pi,
      h2Deriv2L (φ : H2Pi) x * h1ValL (TauCeti.W1p.const 1 : H1Pi) x =
      ∫ x in (0 : ℝ)..Real.pi, h2Deriv2L (φ : H2Pi) x := by
    rw [intervalIntegral_pi_eq_setIntegral, intervalIntegral_pi_eq_setIntegral]
    refine MeasureTheory.integral_congr_ae ?_
    rw [h1ValL_apply, TauCeti.W1p.value_const]
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ)]
      with x hx
    change h2Deriv2L (φ : H2Pi) x *
        ((Lp.const 2 (volume.restrict (omegaPi : Set ℝ)) (1 : ℝ) : L2Pi) : ℝ → ℝ) x =
      h2Deriv2L (φ : H2Pi) x
    rw [hx, Function.const_apply, mul_one]
  rw [hlhs, hrhs] at hibp
  linarith only [hibp]

private def operatorForce1 (p : DoublePorousParams) (d : OperatorDomainData) : L2StarPi :=
  ⟨(1 / p.kappa1) • (p.alpha • h2Deriv2L (d.2.2.1 : H2Pi) +
      p.beta • h2Deriv2L (d.2.2.2.2.1 : H2Pi) -
      p.b • h10DerivL (h2DirichletToH10L d.1) -
      p.alpha1 • h1ValL (h2LowerL (d.2.2.1 : H2Pi)) -
      p.alpha3 • h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)) -
      p.tau1 • h1ValL (d.2.2.2.1 : H1Pi) -
      p.tau2 • h1ValL (d.2.2.2.2.2 : H1Pi)), by
    rw [mem_l2StarSubmodule_iff, ← integralL2PiL_apply]
    have hd2_1 : ∫ x in (0 : ℝ)..Real.pi, h2Deriv2L (d.2.2.1 : H2Pi) x = 0 :=
      integral_h2Deriv2L_eq_zero_of_H2Star d.2.2.1
    have hd2_2 : ∫ x in (0 : ℝ)..Real.pi, h2Deriv2L (d.2.2.2.2.1 : H2Pi) x = 0 :=
      integral_h2Deriv2L_eq_zero_of_H2Star d.2.2.2.2.1
    have hphi : ∫ x in (0 : ℝ)..Real.pi, h1ValL (h2LowerL (d.2.2.1 : H2Pi)) x = 0 :=
      (mem_h1StarSubmodule_iff _).mp ((mem_h2StarSubmodule_iff _).mp d.2.2.1.2).1
    have hpsi : ∫ x in (0 : ℝ)..Real.pi, h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)) x = 0 :=
      (mem_h1StarSubmodule_iff _).mp ((mem_h2StarSubmodule_iff _).mp d.2.2.2.2.1.2).1
    have hphiV : ∫ x in (0 : ℝ)..Real.pi, h1ValL (d.2.2.2.1 : H1Pi) x = 0 :=
      (mem_h1StarSubmodule_iff _).mp d.2.2.2.1.2
    have hpsiV : ∫ x in (0 : ℝ)..Real.pi, h1ValL (d.2.2.2.2.2 : H1Pi) x = 0 :=
      (mem_h1StarSubmodule_iff _).mp d.2.2.2.2.2.2
    simp only [map_smul, map_sub, map_add, integralL2PiL_apply, hd2_1, hd2_2,
      integral_h10DerivL_eq_zero, hphi, hpsi, hphiV, hpsiV, smul_zero, add_zero, sub_zero]⟩

private def operatorForce2 (p : DoublePorousParams) (d : OperatorDomainData) : L2StarPi :=
  ⟨(1 / p.kappa2) • (p.beta • h2Deriv2L (d.2.2.1 : H2Pi) +
      p.gamma • h2Deriv2L (d.2.2.2.2.1 : H2Pi) -
      p.d • h10DerivL (h2DirichletToH10L d.1) -
      p.alpha3 • h1ValL (h2LowerL (d.2.2.1 : H2Pi)) -
      p.alpha2 • h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)) -
      p.tau3 • h1ValL (d.2.2.2.1 : H1Pi) -
      p.tau4 • h1ValL (d.2.2.2.2.2 : H1Pi)), by
    rw [mem_l2StarSubmodule_iff, ← integralL2PiL_apply]
    have hd2_1 : ∫ x in (0 : ℝ)..Real.pi, h2Deriv2L (d.2.2.1 : H2Pi) x = 0 :=
      integral_h2Deriv2L_eq_zero_of_H2Star d.2.2.1
    have hd2_2 : ∫ x in (0 : ℝ)..Real.pi, h2Deriv2L (d.2.2.2.2.1 : H2Pi) x = 0 :=
      integral_h2Deriv2L_eq_zero_of_H2Star d.2.2.2.2.1
    have hphi : ∫ x in (0 : ℝ)..Real.pi, h1ValL (h2LowerL (d.2.2.1 : H2Pi)) x = 0 :=
      (mem_h1StarSubmodule_iff _).mp ((mem_h2StarSubmodule_iff _).mp d.2.2.1.2).1
    have hpsi : ∫ x in (0 : ℝ)..Real.pi, h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)) x = 0 :=
      (mem_h1StarSubmodule_iff _).mp ((mem_h2StarSubmodule_iff _).mp d.2.2.2.2.1.2).1
    have hphiV : ∫ x in (0 : ℝ)..Real.pi, h1ValL (d.2.2.2.1 : H1Pi) x = 0 :=
      (mem_h1StarSubmodule_iff _).mp d.2.2.2.1.2
    have hpsiV : ∫ x in (0 : ℝ)..Real.pi, h1ValL (d.2.2.2.2.2 : H1Pi) x = 0 :=
      (mem_h1StarSubmodule_iff _).mp d.2.2.2.2.2.2
    simp only [map_smul, map_sub, map_add, integralL2PiL_apply, hd2_1, hd2_2,
      integral_h10DerivL_eq_zero, hphi, hpsi, hphiV, hpsiV, smul_zero, add_zero, sub_zero]⟩

private def operatorFormulaProd (p : DoublePorousParams) (d : OperatorDomainData) : EnergyProd :=
  (d.2.1,
    (1 / p.rho) • (p.mu • h2Deriv2L (d.1 : H2Pi) +
      p.b • h1DerivL (h2LowerL (d.2.2.1 : H2Pi)) +
      p.d • h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi))),
    d.2.2.2.1,
    operatorForce1 p d,
    d.2.2.2.2.2,
    operatorForce2 p d)

/-- Action of the differential operator `𝒜` parameterized on `OperatorDomainData`. -/
def operatorFormula (p : DoublePorousParams) : OperatorDomainData →ₗ[ℝ] EnergyState p where
  toFun d := ⟨operatorFormulaProd p d⟩
  map_add' d₁ d₂ := by
    apply EnergyState.ext
    apply Prod.ext
    · rfl
    apply Prod.ext
    · simp only [EnergyState.toProd_add, operatorFormulaProd, Prod.snd_add, Prod.fst_add,
        Submodule.coe_add, map_add, smul_add]
      module
    apply Prod.ext
    · rfl
    apply Prod.ext
    · apply Subtype.ext
      dsimp only [operatorFormulaProd, operatorForce1]
      simp only [EnergyState.toProd_add, Prod.snd_add, Prod.fst_add, Submodule.coe_add,
        map_add, smul_add, smul_sub]
      module
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp only [operatorFormulaProd, operatorForce2]
      simp only [EnergyState.toProd_add, Prod.snd_add, Prod.fst_add, Submodule.coe_add,
        map_add, smul_add, smul_sub]
      module
  map_smul' r d := by
    apply EnergyState.ext
    apply Prod.ext
    · rfl
    apply Prod.ext
    · simp only [RingHom.id_apply, EnergyState.toProd_smul, operatorFormulaProd, Prod.smul_snd,
        Prod.smul_fst, Submodule.coe_smul, map_smul, smul_add]
      module
    apply Prod.ext
    · rfl
    apply Prod.ext
    · apply Subtype.ext
      dsimp only [operatorFormulaProd, operatorForce1]
      simp only [RingHom.id_apply, EnergyState.toProd_smul, Prod.smul_snd, Prod.smul_fst,
        Submodule.coe_smul, map_smul, smul_add, smul_sub]
      module
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp only [operatorFormulaProd, operatorForce2]
      simp only [RingHom.id_apply, EnergyState.toProd_smul, Prod.smul_snd, Prod.smul_fst,
        Submodule.coe_smul, map_smul, smul_add, smul_sub]
      module

theorem operatorFormula_u (p : DoublePorousParams) (d : OperatorDomainData) :
    (operatorFormula p d).toProd.u = d.2.1 := by
  rw [EnergyProd.u_def]
  dsimp only [operatorFormula, operatorFormulaProd]
  rfl

theorem operatorFormula_v (p : DoublePorousParams) (d : OperatorDomainData) :
    (operatorFormula p d).toProd.v =
      (1 / p.rho) • (p.mu • h2Deriv2L (d.1 : H2Pi) +
        p.b • h1DerivL (h2LowerL (d.2.2.1 : H2Pi)) +
        p.d • h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi))) := by
  rw [EnergyProd.v_def]
  dsimp only [operatorFormula, operatorFormulaProd]
  rfl

theorem operatorFormula_phi (p : DoublePorousParams) (d : OperatorDomainData) :
    (operatorFormula p d).toProd.phi = d.2.2.2.1 := by
  rw [EnergyProd.phi_def]
  dsimp only [operatorFormula, operatorFormulaProd]
  rfl

theorem operatorFormula_phiVel (p : DoublePorousParams) (d : OperatorDomainData) :
    ((operatorFormula p d).toProd.phiVel : L2Pi) =
      (1 / p.kappa1) • (p.alpha • h2Deriv2L (d.2.2.1 : H2Pi) +
        p.beta • h2Deriv2L (d.2.2.2.2.1 : H2Pi) -
        p.b • h10DerivL (h2DirichletToH10L d.1) -
        p.alpha1 • h1ValL (h2LowerL (d.2.2.1 : H2Pi)) -
        p.alpha3 • h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)) -
        p.tau1 • h1ValL (d.2.2.2.1 : H1Pi) -
        p.tau2 • h1ValL (d.2.2.2.2.2 : H1Pi)) := by
  rw [EnergyProd.phiVel_def]
  dsimp only [operatorFormula, operatorFormulaProd, operatorForce1]
  rfl

theorem operatorFormula_psi (p : DoublePorousParams) (d : OperatorDomainData) :
    (operatorFormula p d).toProd.psi = d.2.2.2.2.2 := by
  rw [EnergyProd.psi_def]
  dsimp only [operatorFormula, operatorFormulaProd]
  rfl

theorem operatorFormula_psiVel (p : DoublePorousParams) (d : OperatorDomainData) :
    ((operatorFormula p d).toProd.psiVel : L2Pi) =
      (1 / p.kappa2) • (p.beta • h2Deriv2L (d.2.2.1 : H2Pi) +
        p.gamma • h2Deriv2L (d.2.2.2.2.1 : H2Pi) -
        p.d • h10DerivL (h2DirichletToH10L d.1) -
        p.alpha3 • h1ValL (h2LowerL (d.2.2.1 : H2Pi)) -
        p.alpha2 • h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)) -
        p.tau3 • h1ValL (d.2.2.2.1 : H1Pi) -
        p.tau4 • h1ValL (d.2.2.2.2.2 : H1Pi)) := by
  rw [EnergyProd.psiVel_def]
  dsimp only [operatorFormula, operatorFormulaProd, operatorForce2]
  rfl

/-- The unbounded matrix differential operator `𝒜 : D(𝒜) ⊂ ℋ → ℋ` (`\label{9}`, lines 536–563). -/
def doublePorousOperator (p : DoublePorousParams) : EnergyState p →ₗ.[ℝ] EnergyState p where
  domain := LinearMap.range (domainLift p)
  toFun :=
    (operatorFormula p).comp
      (LinearEquiv.ofInjective (domainLift p) (domainLift_injective p)).symm.toLinearMap

theorem mem_doublePorousOperator_domain_iff (p : DoublePorousParams) (U : EnergyState p) :
    U ∈ (doublePorousOperator p).domain ↔ U ∈ LinearMap.range (domainLift p) := by
  dsimp only [doublePorousOperator]
  rfl

/-- Lift an element `d : OperatorDomainData` into `(doublePorousOperator p).domain`. -/
def operatorDomainMk (p : DoublePorousParams) (d : OperatorDomainData) :
    (doublePorousOperator p).domain :=
  ⟨domainLift p d, (mem_doublePorousOperator_domain_iff p _).mpr (LinearMap.mem_range_self _ d)⟩

@[simp]
theorem operatorDomainMk_coe (p : DoublePorousParams) (d : OperatorDomainData) :
    (operatorDomainMk p d : EnergyState p) = domainLift p d := by
  dsimp only [operatorDomainMk]

theorem doublePorousOperator_apply_domainLift (p : DoublePorousParams) (d : OperatorDomainData) :
    doublePorousOperator p (operatorDomainMk p d) = operatorFormula p d := by
  dsimp only [doublePorousOperator, operatorDomainMk, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg (operatorFormula p)
    ((LinearEquiv.ofInjective (domainLift p) (domainLift_injective p)).symm_apply_apply d)

/-- Every element of `D(𝒜)` arises from a unique tuple in `OperatorDomainData`. -/
theorem exists_operatorDomainMk_eq (p : DoublePorousParams)
    (U : (doublePorousOperator p).domain) :
    ∃ d : OperatorDomainData, U = operatorDomainMk p d := by
  obtain ⟨d, hd⟩ := (mem_doublePorousOperator_domain_iff p U.1).mp U.2
  exact ⟨d, Subtype.ext hd.symm⟩

private lemma domainLift_toProd' (p : DoublePorousParams) (d : OperatorDomainData) :
    (domainLift p d).toProd = domainLiftProd d := rfl

private lemma operatorFormula_toProd' (p : DoublePorousParams) (d : OperatorDomainData) :
    (operatorFormula p d).toProd = operatorFormulaProd p d := rfl

private lemma inner_operatorFormulaProd_v (p : DoublePorousParams) (d : OperatorDomainData) :
    p.rho * ⟪(operatorFormulaProd p d).v, (domainLiftProd d).v⟫_ℝ =
      -p.mu * ⟪h10DerivL (h2DirichletToH10L d.1), h10DerivL d.2.1⟫_ℝ -
        p.b * ⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)), h10DerivL d.2.1⟫_ℝ -
        p.d * ⟪h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h10DerivL d.2.1⟫_ℝ := by
  have hrho : p.rho ≠ 0 := p.rho_pos.ne'
  have hu2_deriv : h10DerivL (h2DirichletToH10L d.1) = h1DerivL (h2LowerL (d.1 : H2Pi)) := by
    rw [h10DerivL_apply]
    exact congrArg h1DerivL (h2DirichletToH10L_coe d.1)
  have hu2_ibp : ⟪h2Deriv2L (d.1 : H2Pi), h10ValL d.2.1⟫_ℝ =
      -⟪h10DerivL (h2DirichletToH10L d.1), h10DerivL d.2.1⟫_ℝ := by
    rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral, integral_H2_deriv2_mul_H10_eq_neg,
      hu2_deriv]
  have hb_ibp : ⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)), h10ValL d.2.1⟫_ℝ =
      -⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)), h10DerivL d.2.1⟫_ℝ := by
    rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral]
    have hibp := integral_H1_mul_H10_deriv_eq_neg (h2LowerL (d.2.2.1 : H2Pi)) d.2.1
    linarith only [hibp]
  have hd_ibp : ⟪h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h10ValL d.2.1⟫_ℝ =
      -⟪h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h10DerivL d.2.1⟫_ℝ := by
    rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral]
    have hibp := integral_H1_mul_H10_deriv_eq_neg (h2LowerL (d.2.2.2.2.1 : H2Pi)) d.2.1
    linarith only [hibp]
  rw [EnergyProd.v_def, EnergyProd.v_def]
  dsimp only [operatorFormulaProd, domainLiftProd]
  simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real, hu2_ibp, hb_ibp, hd_ibp]
  field_simp
  ring

private lemma inner_operatorFormulaProd_phiVel (p : DoublePorousParams) (d : OperatorDomainData) :
    p.kappa1 *
        ⟪((operatorFormulaProd p d).phiVel : L2Pi),
          ((domainLiftProd d).phiVel : L2Pi)⟫_ℝ =
      -p.alpha * ⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.beta * ⟪h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.b * ⟪h10DerivL (h2DirichletToH10L d.1), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.alpha1 * ⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.alpha3 * ⟪h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.tau1 * ⟪h1ValL (d.2.2.2.1 : H1Pi), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.tau2 * ⟪h1ValL (d.2.2.2.2.2 : H1Pi), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ := by
  have hk1 : p.kappa1 ≠ 0 := p.kappa1_pos.ne'
  have hphi2_ibp1 : ⟪h2Deriv2L (d.2.2.1 : H2Pi), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ =
      -⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.1 : H1Pi)⟫_ℝ := by
    rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral, integral_H2Star_deriv2_mul_H1_eq_neg]
  have hpsi2_ibp1 : ⟪h2Deriv2L (d.2.2.2.2.1 : H2Pi), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ =
      -⟪h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.1 : H1Pi)⟫_ℝ := by
    rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral, integral_H2Star_deriv2_mul_H1_eq_neg]
  rw [EnergyProd.phiVel_def, EnergyProd.phiVel_def]
  dsimp only [operatorFormulaProd, domainLiftProd, operatorForce1]
  simp only [h1StarValL_coe, inner_smul_left, inner_sub_left, inner_add_left,
    RCLike.conj_to_real, hphi2_ibp1, hpsi2_ibp1]
  field_simp
  ring

private lemma inner_operatorFormulaProd_phiVel' (p : DoublePorousParams) (d : OperatorDomainData) :
    p.kappa1 *
        ⟪((operatorFormulaProd p d).phiVel : L2Pi),
          ((domainLiftProd d).phiVel : L2Pi)⟫_ℝ =
      -p.alpha * ⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.beta * ⟪h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.b * ⟪h10DerivL (h2DirichletToH10L d.1), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.alpha1 * ⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.alpha3 * ⟪h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.tau1 * ⟪h1ValL (d.2.2.2.1 : H1Pi), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.tau2 * ⟪h1ValL (d.2.2.2.1 : H1Pi), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ :=
  (inner_operatorFormulaProd_phiVel p d).trans
    (congrArg (fun z ↦
      -p.alpha * ⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.beta * ⟪h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.b * ⟪h10DerivL (h2DirichletToH10L d.1), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.alpha1 * ⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.alpha3 * ⟪h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.tau1 * ⟪h1ValL (d.2.2.2.1 : H1Pi), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.tau2 * z) (real_inner_comm _ _))

private lemma inner_operatorFormulaProd_psiVel (p : DoublePorousParams) (d : OperatorDomainData) :
    p.kappa2 *
        ⟪((operatorFormulaProd p d).psiVel : L2Pi),
          ((domainLiftProd d).psiVel : L2Pi)⟫_ℝ =
      -p.beta * ⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.2.2 : H1Pi)⟫_ℝ -
        p.gamma * ⟪h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.2.2 : H1Pi)⟫_ℝ -
        p.d * ⟪h10DerivL (h2DirichletToH10L d.1), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ -
        p.alpha3 * ⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ -
        p.alpha2 * ⟪h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ -
        p.tau3 * ⟪h1ValL (d.2.2.2.1 : H1Pi), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ -
        p.tau4 * ⟪h1ValL (d.2.2.2.2.2 : H1Pi), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ := by
  have hk2 : p.kappa2 ≠ 0 := p.kappa2_pos.ne'
  have hphi2_ibp2 : ⟪h2Deriv2L (d.2.2.1 : H2Pi), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ =
      -⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.2.2 : H1Pi)⟫_ℝ := by
    rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral, integral_H2Star_deriv2_mul_H1_eq_neg]
  have hpsi2_ibp2 : ⟪h2Deriv2L (d.2.2.2.2.1 : H2Pi), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ =
      -⟪h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.2.2 : H1Pi)⟫_ℝ := by
    rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral, integral_H2Star_deriv2_mul_H1_eq_neg]
  rw [EnergyProd.psiVel_def, EnergyProd.psiVel_def]
  dsimp only [operatorFormulaProd, domainLiftProd, operatorForce2]
  simp only [h1StarValL_coe, inner_smul_left, inner_sub_left, inner_add_left,
    RCLike.conj_to_real, hphi2_ibp2, hpsi2_ibp2]
  field_simp
  ring

private lemma potentialInner_of_eq (p : DoublePorousParams) (U V : EnergyProd)
    (u1 u2 dphi1 dphi2 dpsi1 dpsi2 vphi1 vphi2 vpsi1 vpsi2 : L2Pi)
    (hu1 : h10DerivL U.u = u1) (hu2 : h10DerivL V.u = u2)
    (hdphi1 : h1DerivL (U.phi : H1Pi) = dphi1) (hdphi2 : h1DerivL (V.phi : H1Pi) = dphi2)
    (hdpsi1 : h1DerivL (U.psi : H1Pi) = dpsi1) (hdpsi2 : h1DerivL (V.psi : H1Pi) = dpsi2)
    (hvphi1 : h1ValL (U.phi : H1Pi) = vphi1) (hvphi2 : h1ValL (V.phi : H1Pi) = vphi2)
    (hvpsi1 : h1ValL (U.psi : H1Pi) = vpsi1) (hvpsi2 : h1ValL (V.psi : H1Pi) = vpsi2) :
    potentialInner p U V =
      p.mu * ⟪u2, u1⟫_ℝ +
        p.alpha * ⟪dphi2, dphi1⟫_ℝ +
        p.gamma * ⟪dpsi2, dpsi1⟫_ℝ +
        p.alpha1 * ⟪vphi2, vphi1⟫_ℝ +
        p.alpha2 * ⟪vpsi2, vpsi1⟫_ℝ +
        p.beta * (⟪dphi2, dpsi1⟫_ℝ + ⟪dpsi2, dphi1⟫_ℝ) +
        p.b * (⟪u2, vphi1⟫_ℝ + ⟪vphi2, u1⟫_ℝ) +
        p.d * (⟪u2, vpsi1⟫_ℝ + ⟪vpsi2, u1⟫_ℝ) +
        p.alpha3 * (⟪vphi2, vpsi1⟫_ℝ + ⟪vpsi2, vphi1⟫_ℝ) := by
  rw [potentialInner_def, hu1, hu2, hdphi1, hdphi2, hdpsi1, hdpsi2,
    hvphi1, hvphi2, hvpsi1, hvpsi2]
  rw [real_inner_comm u1 u2, real_inner_comm dphi1 dphi2, real_inner_comm dpsi1 dpsi2,
    real_inner_comm vphi1 vphi2, real_inner_comm vpsi1 vpsi2,
    real_inner_comm dphi1 dpsi2, real_inner_comm dpsi1 dphi2,
    real_inner_comm u1 vphi2, real_inner_comm vphi1 u2,
    real_inner_comm u1 vpsi2, real_inner_comm vpsi1 u2,
    real_inner_comm vphi1 vpsi2, real_inner_comm vpsi1 vphi2]
  ring

private lemma potentialInner_operatorFormulaProd (p : DoublePorousParams) (d : OperatorDomainData) :
    potentialInner p (operatorFormulaProd p d) (domainLiftProd d) =
      p.mu * ⟪h10DerivL (h2DirichletToH10L d.1), h10DerivL d.2.1⟫_ℝ +
        p.alpha * ⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.1 : H1Pi)⟫_ℝ +
        p.gamma * ⟪h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.2.2 : H1Pi)⟫_ℝ +
        p.alpha1 * ⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ +
        p.alpha2 * ⟪h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ +
        p.beta * (⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.2.2 : H1Pi)⟫_ℝ +
          ⟪h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1DerivL (d.2.2.2.1 : H1Pi)⟫_ℝ) +
        p.b * (⟪h10DerivL (h2DirichletToH10L d.1), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ +
          ⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)), h10DerivL d.2.1⟫_ℝ) +
        p.d * (⟪h10DerivL (h2DirichletToH10L d.1), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ +
          ⟪h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h10DerivL d.2.1⟫_ℝ) +
        p.alpha3 * (⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ +
          ⟪h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ) :=
  potentialInner_of_eq p (operatorFormulaProd p d) (domainLiftProd d)
    (h10DerivL d.2.1) (h10DerivL (h2DirichletToH10L d.1))
    (h1DerivL (d.2.2.2.1 : H1Pi)) (h1DerivL (h2LowerL (d.2.2.1 : H2Pi)))
    (h1DerivL (d.2.2.2.2.2 : H1Pi)) (h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)))
    (h1ValL (d.2.2.2.1 : H1Pi)) (h1ValL (h2LowerL (d.2.2.1 : H2Pi)))
    (h1ValL (d.2.2.2.2.2 : H1Pi)) (h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)))
    (by rw [EnergyProd.u_def]; rfl) (by rw [EnergyProd.u_def]; rfl)
    (by rw [EnergyProd.phi_def]; rfl)
    (by rw [EnergyProd.phi_def]; exact congrArg h1DerivL (h2StarToH1StarL_coe d.2.2.1))
    (by rw [EnergyProd.psi_def]; rfl)
    (by rw [EnergyProd.psi_def]; exact congrArg h1DerivL (h2StarToH1StarL_coe d.2.2.2.2.1))
    (by rw [EnergyProd.phi_def]; rfl)
    (by rw [EnergyProd.phi_def]; exact congrArg h1ValL (h2StarToH1StarL_coe d.2.2.1))
    (by rw [EnergyProd.psi_def]; rfl)
    (by rw [EnergyProd.psi_def]; exact congrArg h1ValL (h2StarToH1StarL_coe d.2.2.2.2.1))

private lemma dissipation_cancel_alg (p : DoublePorousParams)
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ℝ) :
    (-p.mu * a1 - p.b * a2 - p.d * a3) +
      (-p.alpha * a4 - p.beta * a5 - p.b * a6 - p.alpha1 * a7 - p.alpha3 * a8 -
        p.tau1 * a14 - p.tau2 * a15) +
      (-p.beta * a9 - p.gamma * a10 - p.d * a11 - p.alpha3 * a12 - p.alpha2 * a13 -
        p.tau3 * a15 - p.tau4 * a16) +
      (p.mu * a1 + p.alpha * a4 + p.gamma * a10 + p.alpha1 * a7 + p.alpha2 * a13 +
        p.beta * (a9 + a5) + p.b * (a6 + a2) + p.d * (a11 + a3) +
        p.alpha3 * (a12 + a8)) =
      -p.tau1 * a14 - p.tau4 * a16 - (p.tau2 + p.tau3) * a15 := by
  ring

private lemma energyInner_operatorFormulaProd (p : DoublePorousParams) (d : OperatorDomainData) :
    energyInner p (operatorFormulaProd p d) (domainLiftProd d) =
      -p.tau1 * ⟪h1ValL (d.2.2.2.1 : H1Pi), h1ValL (d.2.2.2.1 : H1Pi)⟫_ℝ -
        p.tau4 * ⟪h1ValL (d.2.2.2.2.2 : H1Pi), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ -
        (p.tau2 + p.tau3) * ⟪h1ValL (d.2.2.2.1 : H1Pi), h1ValL (d.2.2.2.2.2 : H1Pi)⟫_ℝ := by
  rw [energyInner_def, kineticInner_def]
  exact (congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (inner_operatorFormulaProd_v p d)
        (inner_operatorFormulaProd_phiVel' p d))
      (inner_operatorFormulaProd_psiVel p d))
    (potentialInner_operatorFormulaProd p d)).trans
    (dissipation_cancel_alg p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- Exact dissipation identity along `D(𝒜)` (`\label{B1}`, lines 459–463 and 635–640):
`⟪𝒜 U, U⟫_ℋ = - τ₁ ∫₀^π ϕ² - τ₄ ∫₀^π w² - (τ₂ + τ₃) ∫₀^π ϕ w`. -/
theorem inner_doublePorousOperator_self (p : DoublePorousParams)
    (U : (doublePorousOperator p).domain) :
    ⟪doublePorousOperator p U, (U : EnergyState p)⟫_ℝ =
      -p.tau1 * (∫ x in (0 : ℝ)..Real.pi, (U.val.toProd.phiVel : L2Pi) x ^ 2) -
        p.tau4 * (∫ x in (0 : ℝ)..Real.pi, (U.val.toProd.psiVel : L2Pi) x ^ 2) -
        (p.tau2 + p.tau3) * (∫ x in (0 : ℝ)..Real.pi,
          (U.val.toProd.phiVel : L2Pi) x * (U.val.toProd.psiVel : L2Pi) x) := by
  obtain ⟨d, rfl⟩ := exists_operatorDomainMk_eq p U
  have h1 : doublePorousOperator p (operatorDomainMk p d) = ⟨operatorFormulaProd p d⟩ :=
    doublePorousOperator_apply_domainLift p d
  have h2 : (operatorDomainMk p d : EnergyState p) = ⟨domainLiftProd d⟩ :=
    operatorDomainMk_coe p d
  rw [h1, h2, EnergyState.inner_eq]
  have hrhs1 : ((domainLiftProd d).phiVel : L2Pi) = h1ValL (d.2.2.2.1 : H1Pi) := by
    rw [EnergyProd.phiVel_def]
    dsimp only [domainLiftProd]
    exact h1StarValL_coe _
  have hrhs2 : ((domainLiftProd d).psiVel : L2Pi) = h1ValL (d.2.2.2.2.2 : H1Pi) := by
    rw [EnergyProd.psiVel_def]
    dsimp only [domainLiftProd]
    exact h1StarValL_coe _
  rw [show (⟨operatorFormulaProd p d⟩ : EnergyState p).toProd = operatorFormulaProd p d from rfl,
    show (⟨domainLiftProd d⟩ : EnergyState p).toProd = domainLiftProd d from rfl,
    hrhs1, hrhs2, energyInner_operatorFormulaProd,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_L2Pi_sq_eq_integral, norm_L2Pi_sq_eq_integral, inner_L2Pi_eq_integral]

/-- Coercive energy dissipation bound: there exists `c_τ > 0` such that
`⟪𝒜 U, U⟫_ℋ ≤ - c_τ (‖ϕ‖² + ‖w‖²) ≤ 0` for every `U ∈ D(𝒜)`. -/
theorem inner_doublePorousOperator_self_le_zero (p : DoublePorousParams) :
    ∃ cTau : ℝ, 0 < cTau ∧ ∀ U : (doublePorousOperator p).domain,
      ⟪doublePorousOperator p U, (U : EnergyState p)⟫_ℝ ≤
        -cTau * (‖(U.val.toProd.phiVel : L2Pi)‖ ^ 2 + ‖(U.val.toProd.psiVel : L2Pi)‖ ^ 2) := by
  obtain ⟨cTau, hcTau, hquad⟩ := p.damping_quad_lower_bound
  refine ⟨cTau, hcTau, fun U ↦ ?_⟩
  rw [inner_doublePorousOperator_self, norm_L2Pi_sq_eq_integral, norm_L2Pi_sq_eq_integral]
  set f : L2Pi := (U.val.toProd.phiVel : L2Pi)
  set g : L2Pi := (U.val.toProd.psiVel : L2Pi)
  have hf : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 Real.pi := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 ?_
    have h := (Lp.memLp f).integrable_mul (Lp.memLp f)
    simp only [sq]
    exact h
  have hg : IntervalIntegrable (fun x ↦ g x ^ 2) volume 0 Real.pi := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 ?_
    have h := (Lp.memLp g).integrable_mul (Lp.memLp g)
    simp only [sq]
    exact h
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume 0 Real.pi := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 ?_
    exact (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hleft : cTau * ((∫ x in (0 : ℝ)..Real.pi, f x ^ 2) + (∫ x in (0 : ℝ)..Real.pi, g x ^ 2)) =
      ∫ x in (0 : ℝ)..Real.pi, cTau * (f x ^ 2 + g x ^ 2) := by
    rw [← intervalIntegral.integral_add hf hg, ← intervalIntegral.integral_const_mul]
  have hright : p.tau1 * (∫ x in (0 : ℝ)..Real.pi, f x ^ 2) +
      p.tau4 * (∫ x in (0 : ℝ)..Real.pi, g x ^ 2) +
      (p.tau2 + p.tau3) * (∫ x in (0 : ℝ)..Real.pi, f x * g x) =
      ∫ x in (0 : ℝ)..Real.pi, (p.tau1 * f x ^ 2 + p.tau4 * g x ^ 2 +
        (p.tau2 + p.tau3) * (f x * g x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hf.const_mul p.tau1) (hg.const_mul p.tau4),
      ← intervalIntegral.integral_add ((hf.const_mul p.tau1).add (hg.const_mul p.tau4))
        (hfg.const_mul (p.tau2 + p.tau3))]
  have hint := intervalIntegral.integral_mono_on Real.pi_pos.le
    ((hf.add hg).const_mul cTau)
    (((hf.const_mul p.tau1).add (hg.const_mul p.tau4)).add (hfg.const_mul (p.tau2 + p.tau3)))
    fun x _ ↦ by
      have hq := hquad (f x) (g x)
      linarith only [hq]
  have hle' : cTau * ((∫ x in (0 : ℝ)..Real.pi, f x ^ 2) +
      (∫ x in (0 : ℝ)..Real.pi, g x ^ 2)) ≤
      p.tau1 * (∫ x in (0 : ℝ)..Real.pi, f x ^ 2) +
      p.tau4 * (∫ x in (0 : ℝ)..Real.pi, g x ^ 2) +
      (p.tau2 + p.tau3) * (∫ x in (0 : ℝ)..Real.pi, f x * g x) := by
    rw [hleft, hright]
    exact hint
  calc -p.tau1 * (∫ x in (0 : ℝ)..Real.pi, f x ^ 2) -
        p.tau4 * (∫ x in (0 : ℝ)..Real.pi, g x ^ 2) -
        (p.tau2 + p.tau3) * (∫ x in (0 : ℝ)..Real.pi, f x * g x)
      = -(p.tau1 * (∫ x in (0 : ℝ)..Real.pi, f x ^ 2) +
          p.tau4 * (∫ x in (0 : ℝ)..Real.pi, g x ^ 2) +
          (p.tau2 + p.tau3) * (∫ x in (0 : ℝ)..Real.pi, f x * g x)) := by ring
    _ ≤ -(cTau * ((∫ x in (0 : ℝ)..Real.pi, f x ^ 2) +
          (∫ x in (0 : ℝ)..Real.pi, g x ^ 2))) := neg_le_neg hle'
    _ = -cTau * ((∫ x in (0 : ℝ)..Real.pi, f x ^ 2) +
          (∫ x in (0 : ℝ)..Real.pi, g x ^ 2)) := by ring

/-- The operator `𝒜` is dissipative on `ℋ` (Theorem 1 proof, lines 634–641). -/
theorem isDissipative_doublePorousOperator (p : DoublePorousParams) :
    TauCeti.Semigroups.IsDissipative (doublePorousOperator p) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  obtain ⟨cTau, hcTau, hle⟩ := inner_doublePorousOperator_self_le_zero p
  intro U
  have h1 := hle U
  have h2 : 0 ≤ cTau * (‖(U.val.toProd.phiVel : L2Pi)‖ ^ 2 +
      ‖(U.val.toProd.psiVel : L2Pi)‖ ^ 2) := by positivity
  linarith only [h1, h2]

end Papers.arxiv_2307_12690

end
