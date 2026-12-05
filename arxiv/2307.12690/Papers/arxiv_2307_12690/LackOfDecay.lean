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

public import PaperLib.Analysis.Semigroups.GearhartPruss
public import PaperLib.Analysis.Semigroups.HilbertComplexification
public import Papers.arxiv_2307_12690.ExponentialStability

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lack of Exponential Decay (Theorem 3) and Spectral Characterization

This module establishes the necessary condition for uniform exponential stability of the double
porous elastic system (`arXiv:2307.12690`, Section 4, Theorem 3 `\label{THG}`), completing the
exact characterization of uniform exponential stability and exhibiting concrete Case 1
counterexamples to the literal formulations of Remark 3 and Theorem 3.

## Main declarations

* `not_isUniformlyExponentiallyStable_of_not_stableOrUncoupled`,
  `isUniformlyExponentiallyStable_iff_stableOrUncoupled`,
  `not_energy_exp_decay_of_not_stableOrUncoupled`: sharp repair of Theorem 3 —
  uniform exponential stability and exponential energy decay fail whenever
  `¬ (p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled)`, yielding a full iff characterization.
* `not_isUniformlyExponentiallyStable_of_not_isStableRegime_of_beta_ne_zero`,
  `not_energy_exp_decay_of_not_isStableRegime_of_beta_ne_zero`,
  `isUniformlyExponentiallyStable_iff_isStableRegime_of_beta_ne_zero`: verbatim Theorem 3 and
  Theorems 2–3 equivalence under `p.beta ≠ 0` (covering `0 < β`, line 270).
* `equalWaveSpeedWitness_not_isStableRegime_and_stable`: concrete Case 1 counterexample refuting
  literal Theorem 3 at `β = 0` (allowed in line 265 and Remark 3 line 898).
* `remarkHPrimeCounterexample`, `remarkHPrimeCounterexample_fields`,
  `not_remark_H'_literal_of_beta_pos`, `not_remark_H'_literal_beta_zero`,
  `not_isUniformlyExponentiallyStable_remarkHPrimeCounterexample`: concrete Case 1 counterexamples
  refuting both branches of literal Remark 3.

## Source correspondence

* `main.tex` (`arXiv:2307.12690`):
  - Section 3 (`\label{H'}`, lines 879–905) — `remarkHPrimeCounterexample`,
    `not_remark_H'_literal_of_beta_pos`, `not_remark_H'_literal_beta_zero`.
  - Section 4 (`\label{THG}`, lines 1207–1503) —
    `not_isUniformlyExponentiallyStable_of_not_stableOrUncoupled`,
    `isUniformlyExponentiallyStable_iff_stableOrUncoupled`,
    `not_isUniformlyExponentiallyStable_of_not_isStableRegime_of_beta_ne_zero`,
    `equalWaveSpeedWitness_not_isStableRegime_and_stable`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_12690

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureOmegaPiLack :
    IsFiniteMeasure (volume.restrict (omegaPi : Set ℝ)) :=
  ⟨by simp⟩

/-! ### Section 1: Gearhart–Prüss–Huang imaginary-axis lower bound -/

private lemma exists_imag_resolvent_bound_of_stable (p : DoublePorousParams)
    (hstab :
      (doublePorousSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : ℝ) (Z : (doublePorousOperator p).complexifyL2.domain),
      ‖(Z : WithLp 2 (TauCeti.Complexification (EnergyState p)))‖ ≤
        K * ‖((ω : ℂ) * Complex.I) •
          (Z : WithLp 2 (TauCeti.Complexification (EnergyState p))) -
          (doublePorousOperator p).complexifyL2 Z‖ := by
  let S := doublePorousSemigroup p
  have hstab_c : S.complexifyL2.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
    rw [TauCeti.Semigroups.ContractionSemigroup.complexifyL2_toStronglyContinuousSemigroup]
    exact (S.toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_complexifyL2_iff).mpr
      hstab
  have hgp := (S.complexifyL2.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
    S.isComplexLinear_complexifyL2).mp hstab_c
  have hgen :
      S.complexifyL2.toStronglyContinuousSemigroup.complexGenerator
        S.isComplexLinear_complexifyL2 = (doublePorousOperator p).complexifyL2 := by
    simp only [S,
      TauCeti.Semigroups.ContractionSemigroup.complexifyL2_toStronglyContinuousSemigroup,
      TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_complexifyL2,
      doublePorousSemigroup_generator_eq p]
  rw [hgen] at hgp
  obtain ⟨hmem, K, hK⟩ := hgp
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun ω Z ↦ ?_⟩
  let R := LinearPMap.resolvent ((doublePorousOperator p).complexifyL2) ((ω : ℂ) * Complex.I)
  have hres := ((LinearPMap.isResolventAt_iff_forall_mem_graph).mp
    (LinearPMap.isResolventAt_resolvent (hmem ω))).2
    (Z.val, (doublePorousOperator p).complexifyL2 Z)
    ((doublePorousOperator p).complexifyL2.mem_graph Z)
  dsimp only at hres
  calc
    ‖(Z : WithLp 2 (TauCeti.Complexification (EnergyState p)))‖
        = ‖R (((ω : ℂ) * Complex.I) •
            (Z : WithLp 2 (TauCeti.Complexification (EnergyState p))) -
            (doublePorousOperator p).complexifyL2 Z)‖ :=
          congrArg norm hres.symm
    _ ≤ ‖R‖ * ‖((ω : ℂ) * Complex.I) •
            (Z : WithLp 2 (TauCeti.Complexification (EnergyState p))) -
            (doublePorousOperator p).complexifyL2 Z‖ := R.le_opNorm _
    _ ≤ K * ‖((ω : ℂ) * Complex.I) •
            (Z : WithLp 2 (TauCeti.Complexification (EnergyState p))) -
            (doublePorousOperator p).complexifyL2 Z‖ :=
          mul_le_mul_of_nonneg_right (hK ω) (norm_nonneg _)

/-! ### Section 2: Eigenmode subspaces, `L²` norm, and complexified operator action -/

private def sinL2 (n : ℕ) : L2Pi := h1ValL (h2LowerL (sinMode n : H2Pi))

private def cosL2 (n : ℕ) (hn : 1 ≤ n) : L2Pi := h1ValL (h2LowerL (cosMode n hn : H2Pi))

private lemma norm_sinL2_sq (n : ℕ) (hn : 1 ≤ n) : ‖sinL2 n‖ ^ 2 = Real.pi / 2 := by
  rw [sinL2, norm_L2Pi_sq_eq_integral, intervalIntegral_pi_eq_setIntegral]
  have hae : (fun x ↦ h1ValL (h2LowerL (sinMode n : H2Pi)) x ^ 2) =ᵐ[volume.restrict omegaPi]
      fun x ↦ Real.sin ((n : ℝ) * x) ^ 2 := by
    filter_upwards [sinMode_val_ae n] with x hx
    rw [hx]
  rw [MeasureTheory.integral_congr_ae hae, ← intervalIntegral_pi_eq_setIntegral]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [intervalIntegral.integral_comp_mul_left (fun t ↦ Real.sin t ^ 2) hn_ne,
    mul_zero, integral_sin_sq]
  have hsin_pi : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi n
  simp only [Real.sin_zero, zero_mul, hsin_pi, sub_self, sub_zero, zero_add, smul_eq_mul]
  field_simp

private lemma norm_sinL2_pos (n : ℕ) (hn : 1 ≤ n) : 0 < ‖sinL2 n‖ := by
  have hsq : 0 < ‖sinL2 n‖ ^ 2 := by
    rw [norm_sinL2_sq n hn]
    exact half_pos Real.pi_pos
  by_contra hle
  have h0 : ‖sinL2 n‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
  rw [h0] at hsq
  norm_num at hsq

private lemma h10ValL_sinMode (n : ℕ) : h10ValL (h2DirichletToH10L (sinMode n)) = sinL2 n := by
  rw [h10ValL_apply, h2DirichletToH10L_coe, sinL2]

private lemma h10DerivL_sinMode (n : ℕ) (hn : 1 ≤ n) :
    h10DerivL (h2DirichletToH10L (sinMode n)) = (n : ℝ) • cosL2 n hn := by
  rw [h10DerivL_apply, h2DirichletToH10L_coe]
  apply Lp.ext
  filter_upwards [sinMode_deriv_ae n, cosMode_val_ae n hn,
    Lp.coeFn_smul (n : ℝ) (cosL2 n hn)] with x hx1 hx2 hx3
  rw [hx1, hx3, Pi.smul_apply, smul_eq_mul]
  dsimp only [cosL2]
  rw [hx2]

private lemma h2Deriv2L_sinMode (n : ℕ) :
    h2Deriv2L (sinMode n : H2Pi) = -((n : ℝ) ^ 2) • sinL2 n := by
  apply Lp.ext
  filter_upwards [sinMode_deriv2_ae n, sinMode_val_ae n,
    Lp.coeFn_smul (-((n : ℝ) ^ 2)) (sinL2 n)] with x hx1 hx2 hx3
  rw [hx1, hx3, Pi.smul_apply, smul_eq_mul]
  dsimp only [sinL2]
  rw [hx2]

private lemma h1DerivL_cosMode (n : ℕ) (hn : 1 ≤ n) :
    h1DerivL (h2LowerL (cosMode n hn : H2Pi)) = -(n : ℝ) • sinL2 n := by
  apply Lp.ext
  filter_upwards [cosMode_deriv_ae n hn, sinMode_val_ae n,
    Lp.coeFn_smul (-(n : ℝ)) (sinL2 n)] with x hx1 hx2 hx3
  rw [hx1, hx3, Pi.smul_apply, smul_eq_mul]
  dsimp only [sinL2]
  rw [hx2]

private lemma h2Deriv2L_cosMode (n : ℕ) (hn : 1 ≤ n) :
    h2Deriv2L (cosMode n hn : H2Pi) = -((n : ℝ) ^ 2) • cosL2 n hn := by
  apply Lp.ext
  filter_upwards [cosMode_deriv2_ae n hn, cosMode_val_ae n hn,
    Lp.coeFn_smul (-((n : ℝ) ^ 2)) (cosL2 n hn)] with x hx1 hx2 hx3
  rw [hx1, hx3, Pi.smul_apply, smul_eq_mul]
  dsimp only [cosL2]
  rw [hx2]

private lemma h1ValL_cosMode (n : ℕ) (hn : 1 ≤ n) :
    h1ValL (h2LowerL (cosMode n hn : H2Pi)) = cosL2 n hn := rfl

private lemma h1ValL_h2Star_cosMode (n : ℕ) (hn : 1 ≤ n) :
    h1ValL (h2StarToH1StarL (cosMode n hn) : H1Pi) = cosL2 n hn := by
  rw [h2StarToH1StarL_coe, h1ValL_cosMode]

private def modeData (n : ℕ) (hn : 1 ≤ n) (s₁ s₂ s₃ s₄ s₅ s₆ : ℝ) : OperatorDomainData :=
  (s₁ • sinMode n,
   s₂ • h2DirichletToH10L (sinMode n),
   s₃ • cosMode n hn,
   s₄ • h2StarToH1StarL (cosMode n hn),
   s₅ • cosMode n hn,
   s₆ • h2StarToH1StarL (cosMode n hn))

private lemma domainLift_modeData_add (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (s₁ s₂ s₃ s₄ s₅ s₆ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ) :
    domainLift p (modeData n hn s₁ s₂ s₃ s₄ s₅ s₆) +
        domainLift p (modeData n hn t₁ t₂ t₃ t₄ t₅ t₆) =
      domainLift p (modeData n hn (s₁ + t₁) (s₂ + t₂) (s₃ + t₃)
        (s₄ + t₄) (s₅ + t₅) (s₆ + t₆)) := by
  rw [← map_add (domainLift p)]
  congr 1
  dsimp only [modeData]
  simp only [Prod.mk_add_mk, add_smul]

private lemma domainLift_modeData_sub (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (s₁ s₂ s₃ s₄ s₅ s₆ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ) :
    domainLift p (modeData n hn s₁ s₂ s₃ s₄ s₅ s₆) -
        domainLift p (modeData n hn t₁ t₂ t₃ t₄ t₅ t₆) =
      domainLift p (modeData n hn (s₁ - t₁) (s₂ - t₂) (s₃ - t₃)
        (s₄ - t₄) (s₅ - t₅) (s₆ - t₆)) := by
  rw [← map_sub (domainLift p)]
  congr 1
  dsimp only [modeData]
  simp only [Prod.mk_sub_mk, sub_smul]

private lemma domainLift_modeData_smul (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (r s₁ s₂ s₃ s₄ s₅ s₆ : ℝ) :
    r • domainLift p (modeData n hn s₁ s₂ s₃ s₄ s₅ s₆) =
      domainLift p (modeData n hn (r * s₁) (r * s₂) (r * s₃) (r * s₄) (r * s₅) (r * s₆)) := by
  rw [← map_smul (domainLift p)]
  congr 1
  dsimp only [modeData]
  simp only [Prod.smul_mk, smul_smul]

private def operatorModeStep (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (s₁ s₂ s₃ s₄ s₅ s₆ : ℝ) : OperatorDomainData :=
  modeData n hn s₂
    (-(p.mu * (n : ℝ) ^ 2 * s₁ + p.b * (n : ℝ) * s₃ + p.d * (n : ℝ) * s₅) / p.rho)
    s₄
    (-(p.alpha * (n : ℝ) ^ 2 * s₃ + p.beta * (n : ℝ) ^ 2 * s₅ + p.b * (n : ℝ) * s₁ +
      p.alpha1 * s₃ + p.alpha3 * s₅ + p.tau1 * s₄ + p.tau2 * s₆) / p.kappa1)
    s₆
    (-(p.beta * (n : ℝ) ^ 2 * s₃ + p.gamma * (n : ℝ) ^ 2 * s₅ + p.d * (n : ℝ) * s₁ +
      p.alpha3 * s₃ + p.alpha2 * s₅ + p.tau3 * s₄ + p.tau4 * s₆) / p.kappa2)

private lemma operatorFormula_modeData_u (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (s₁ s₂ s₃ s₄ s₅ s₆ : ℝ) :
    (operatorFormula p (modeData n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.u =
      (domainLift p (operatorModeStep p n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.u := by
  rw [operatorFormula_u, domainLift_u]
  dsimp only [operatorModeStep, modeData]
  rw [map_smul]

private lemma operatorFormula_modeData_v (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (s₁ s₂ s₃ s₄ s₅ s₆ : ℝ) :
    (operatorFormula p (modeData n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.v =
      (domainLift p (operatorModeStep p n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.v := by
  have hrho : p.rho ≠ 0 := p.rho_pos.ne'
  rw [operatorFormula_v, domainLift_v]
  dsimp only [operatorModeStep, modeData]
  simp only [Submodule.coe_smul, map_smul]
  rw [h2Deriv2L_sinMode, h1DerivL_cosMode, h10ValL_sinMode]
  simp only [smul_smul]
  rw [← add_smul, ← add_smul, smul_smul]
  congr 1
  field_simp
  ring

private lemma operatorFormula_modeData_phi (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (s₁ s₂ s₃ s₄ s₅ s₆ : ℝ) :
    (operatorFormula p (modeData n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.phi =
      (domainLift p (operatorModeStep p n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.phi := by
  rw [operatorFormula_phi, domainLift_phi]
  dsimp only [operatorModeStep, modeData]
  rw [map_smul]

private lemma operatorFormula_modeData_phiVel (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (s₁ s₂ s₃ s₄ s₅ s₆ : ℝ) :
    (operatorFormula p (modeData n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.phiVel =
      (domainLift p (operatorModeStep p n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.phiVel := by
  have hk1 : p.kappa1 ≠ 0 := p.kappa1_pos.ne'
  apply Subtype.ext
  rw [operatorFormula_phiVel, domainLift_phiVel, h1StarValL_coe]
  dsimp only [operatorModeStep, modeData]
  simp only [Submodule.coe_smul, map_smul]
  rw [h2Deriv2L_cosMode, h10DerivL_sinMode n hn, h1ValL_cosMode, h1ValL_h2Star_cosMode]
  simp only [smul_smul]
  rw [← add_smul, ← sub_smul, ← sub_smul, ← sub_smul, ← sub_smul, ← sub_smul, smul_smul]
  congr 1
  field_simp
  ring

private lemma operatorFormula_modeData_psi (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (s₁ s₂ s₃ s₄ s₅ s₆ : ℝ) :
    (operatorFormula p (modeData n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.psi =
      (domainLift p (operatorModeStep p n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.psi := by
  rw [operatorFormula_psi, domainLift_psi]
  dsimp only [operatorModeStep, modeData]
  rw [map_smul]

private lemma operatorFormula_modeData_psiVel (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (s₁ s₂ s₃ s₄ s₅ s₆ : ℝ) :
    (operatorFormula p (modeData n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.psiVel =
      (domainLift p (operatorModeStep p n hn s₁ s₂ s₃ s₄ s₅ s₆)).toProd.psiVel := by
  have hk2 : p.kappa2 ≠ 0 := p.kappa2_pos.ne'
  apply Subtype.ext
  rw [operatorFormula_psiVel, domainLift_psiVel, h1StarValL_coe]
  dsimp only [operatorModeStep, modeData]
  simp only [Submodule.coe_smul, map_smul]
  rw [h2Deriv2L_cosMode, h10DerivL_sinMode n hn, h1ValL_cosMode, h1ValL_h2Star_cosMode]
  simp only [smul_smul]
  rw [← add_smul, ← sub_smul, ← sub_smul, ← sub_smul, ← sub_smul, ← sub_smul, smul_smul]
  congr 1
  field_simp
  ring

private lemma operatorFormula_modeData (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (s₁ s₂ s₃ s₄ s₅ s₆ : ℝ) :
    operatorFormula p (modeData n hn s₁ s₂ s₃ s₄ s₅ s₆) =
      domainLift p (operatorModeStep p n hn s₁ s₂ s₃ s₄ s₅ s₆) := by
  have hu := operatorFormula_modeData_u p n hn s₁ s₂ s₃ s₄ s₅ s₆
  have hv := operatorFormula_modeData_v p n hn s₁ s₂ s₃ s₄ s₅ s₆
  have hphi := operatorFormula_modeData_phi p n hn s₁ s₂ s₃ s₄ s₅ s₆
  have hphiV := operatorFormula_modeData_phiVel p n hn s₁ s₂ s₃ s₄ s₅ s₆
  have hpsi := operatorFormula_modeData_psi p n hn s₁ s₂ s₃ s₄ s₅ s₆
  have hpsiV := operatorFormula_modeData_psiVel p n hn s₁ s₂ s₃ s₄ s₅ s₆
  simp only [EnergyProd.u_def, EnergyProd.v_def, EnergyProd.phi_def,
    EnergyProd.phiVel_def, EnergyProd.psi_def, EnergyProd.psiVel_def]
    at hu hv hphi hphiV hpsi hpsiV
  exact EnergyState.ext (Prod.ext hu (Prod.ext hv (Prod.ext hphi (Prod.ext hphiV
    (Prod.ext hpsi hpsiV)))))

private def modeVec (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) :
    WithLp 2 (TauCeti.Complexification (EnergyState p)) :=
  WithLp.toLp 2
    ⟨domainLift p (modeData n hn z₁.re z₂.re z₃.re z₄.re z₅.re z₆.re),
     domainLift p (modeData n hn z₁.im z₂.im z₃.im z₄.im z₅.im z₆.im)⟩

private def modeDom (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) : (doublePorousOperator p).complexifyL2.domain :=
  ⟨modeVec p n hn z₁ z₂ z₃ z₄ z₅ z₆,
    (LinearPMap.mem_complexifyL2_domain _ _).mpr
      ⟨(mem_doublePorousOperator_domain_iff p _).mpr
          (LinearMap.mem_range_self (domainLift p) _),
       (mem_doublePorousOperator_domain_iff p _).mpr
          (LinearMap.mem_range_self (domainLift p) _)⟩⟩

private lemma modeVec_sub (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (z₁ z₂ z₃ z₄ z₅ z₆ w₁ w₂ w₃ w₄ w₅ w₆ : ℂ) :
    modeVec p n hn z₁ z₂ z₃ z₄ z₅ z₆ - modeVec p n hn w₁ w₂ w₃ w₄ w₅ w₆ =
      modeVec p n hn (z₁ - w₁) (z₂ - w₂) (z₃ - w₃) (z₄ - w₄) (z₅ - w₅) (z₆ - w₆) := by
  apply WithLp.ofLp_injective 2
  apply TauCeti.Complexification.ext <;>
  · simp only [WithLp.ofLp_sub, TauCeti.Complexification.sub_re,
      TauCeti.Complexification.sub_im, modeVec, WithLp.ofLp_toLp, Complex.sub_re, Complex.sub_im]
    exact domainLift_modeData_sub p n hn _ _ _ _ _ _ _ _ _ _ _ _

private lemma modeVec_smul_re (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (c z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) :
    (c • modeVec p n hn z₁ z₂ z₃ z₄ z₅ z₆).ofLp.re =
      (modeVec p n hn (c * z₁) (c * z₂) (c * z₃) (c * z₄) (c * z₅) (c * z₆)).ofLp.re := by
  simp only [WithLp.ofLp_smul, TauCeti.Complexification.smul_re, modeVec, WithLp.ofLp_toLp,
    Complex.mul_re]
  rw [domainLift_modeData_smul p n hn c.re, domainLift_modeData_smul p n hn c.im,
    domainLift_modeData_sub]

private lemma modeVec_smul_im (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (c z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) :
    (c • modeVec p n hn z₁ z₂ z₃ z₄ z₅ z₆).ofLp.im =
      (modeVec p n hn (c * z₁) (c * z₂) (c * z₃) (c * z₄) (c * z₅) (c * z₆)).ofLp.im := by
  simp only [WithLp.ofLp_smul, TauCeti.Complexification.smul_im, modeVec, WithLp.ofLp_toLp,
    Complex.mul_im]
  rw [domainLift_modeData_smul p n hn c.im, domainLift_modeData_smul p n hn c.re,
    domainLift_modeData_add]
  congr 1; congr 1 <;> exact add_comm _ _

private lemma modeVec_smul (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (c z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) :
    c • modeVec p n hn z₁ z₂ z₃ z₄ z₅ z₆ =
      modeVec p n hn (c * z₁) (c * z₂) (c * z₃) (c * z₄) (c * z₅) (c * z₆) :=
  WithLp.ofLp_injective 2
    (TauCeti.Complexification.ext (modeVec_smul_re p n hn c z₁ z₂ z₃ z₄ z₅ z₆)
      (modeVec_smul_im p n hn c z₁ z₂ z₃ z₄ z₅ z₆))

private lemma complexifyL2_modeDom (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) :
    (doublePorousOperator p).complexifyL2 (modeDom p n hn z₁ z₂ z₃ z₄ z₅ z₆) =
      modeVec p n hn z₂
        (-((p.mu : ℂ) * (n : ℂ) ^ 2 * z₁ + (p.b : ℂ) * (n : ℂ) * z₃ +
          (p.d : ℂ) * (n : ℂ) * z₅) / (p.rho : ℂ))
        z₄
        (-((p.alpha : ℂ) * (n : ℂ) ^ 2 * z₃ + (p.beta : ℂ) * (n : ℂ) ^ 2 * z₅ +
          (p.b : ℂ) * (n : ℂ) * z₁ + (p.alpha1 : ℂ) * z₃ + (p.alpha3 : ℂ) * z₅ +
          (p.tau1 : ℂ) * z₄ + (p.tau2 : ℂ) * z₆) / (p.kappa1 : ℂ))
        z₆
        (-((p.beta : ℂ) * (n : ℂ) ^ 2 * z₃ + (p.gamma : ℂ) * (n : ℂ) ^ 2 * z₅ +
          (p.d : ℂ) * (n : ℂ) * z₁ + (p.alpha3 : ℂ) * z₃ + (p.alpha2 : ℂ) * z₅ +
          (p.tau3 : ℂ) * z₄ + (p.tau4 : ℂ) * z₆) / (p.kappa2 : ℂ)) := by
  apply WithLp.ofLp_injective 2
  apply TauCeti.Complexification.ext
  · rw [LinearPMap.complexifyL2_apply_re]
    have hsub :
        (⟨(modeDom p n hn z₁ z₂ z₃ z₄ z₅ z₆).val.ofLp.re,
          ((LinearPMap.mem_complexifyL2_domain _ _).mp
            (modeDom p n hn z₁ z₂ z₃ z₄ z₅ z₆).property).1⟩ :
          (doublePorousOperator p).domain) =
          operatorDomainMk p (modeData n hn z₁.re z₂.re z₃.re z₄.re z₅.re z₆.re) :=
      Subtype.ext (operatorDomainMk_coe p _).symm
    rw [hsub, doublePorousOperator_apply_domainLift, operatorFormula_modeData]
    simp only [modeVec, operatorModeStep, WithLp.ofLp_toLp, Complex.div_ofReal_re, Complex.neg_re,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, sq]
    norm_num
  · rw [LinearPMap.complexifyL2_apply_im]
    have hsub :
        (⟨(modeDom p n hn z₁ z₂ z₃ z₄ z₅ z₆).val.ofLp.im,
          ((LinearPMap.mem_complexifyL2_domain _ _).mp
            (modeDom p n hn z₁ z₂ z₃ z₄ z₅ z₆).property).2⟩ :
          (doublePorousOperator p).domain) =
          operatorDomainMk p (modeData n hn z₁.im z₂.im z₃.im z₄.im z₅.im z₆.im) :=
      Subtype.ext (operatorDomainMk_coe p _).symm
    rw [hsub, doublePorousOperator_apply_domainLift, operatorFormula_modeData]
    simp only [modeVec, operatorModeStep, WithLp.ofLp_toLp, Complex.div_ofReal_im, Complex.neg_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero, sq]
    norm_num

private lemma norm_modeVec_v_ge (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (heq : ∀ U : EnergyState p, ‖U.toProd‖ ≤ C₁ * ‖U‖) :
    ‖z₂‖ * ‖sinL2 n‖ ≤ C₁ * ‖modeVec p n hn z₁ z₂ z₃ z₄ z₅ z₆‖ := by
  let Z := modeVec p n hn z₁ z₂ z₃ z₄ z₅ z₆
  have hv_re : Z.ofLp.re.toProd.v = z₂.re • sinL2 n := by
    dsimp only [Z, modeVec]
    rw [domainLift_v]
    dsimp only [modeData]
    rw [map_smul, h10ValL_sinMode]
  have hv_im : Z.ofLp.im.toProd.v = z₂.im • sinL2 n := by
    dsimp only [Z, modeVec]
    rw [domainLift_v]
    dsimp only [modeData]
    rw [map_smul, h10ValL_sinMode]
  have hprod_re : ‖Z.ofLp.re.toProd.v‖ ≤ ‖Z.ofLp.re.toProd‖ := by
    rw [EnergyProd.v_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hprod_im : ‖Z.ofLp.im.toProd.v‖ ≤ ‖Z.ofLp.im.toProd‖ := by
    rw [EnergyProd.v_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hle_re : |z₂.re| * ‖sinL2 n‖ ≤ C₁ * ‖Z.ofLp.re‖ := by
    calc |z₂.re| * ‖sinL2 n‖
        = ‖z₂.re • sinL2 n‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖Z.ofLp.re.toProd.v‖ := by rw [hv_re]
      _ ≤ ‖Z.ofLp.re.toProd‖ := hprod_re
      _ ≤ C₁ * ‖Z.ofLp.re‖ := heq _
  have hle_im : |z₂.im| * ‖sinL2 n‖ ≤ C₁ * ‖Z.ofLp.im‖ := by
    calc |z₂.im| * ‖sinL2 n‖
        = ‖z₂.im • sinL2 n‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖Z.ofLp.im.toProd.v‖ := by rw [hv_im]
      _ ≤ ‖Z.ofLp.im.toProd‖ := hprod_im
      _ ≤ C₁ * ‖Z.ofLp.im‖ := heq _
  have hsq : (‖z₂‖ * ‖sinL2 n‖) ^ 2 ≤ (C₁ * ‖Z‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hle_re 2
    have h2 := pow_le_pow_left₀ (by positivity) hle_im 2
    have hsum := add_le_add h1 h2
    have hnorm_z : z₂.re ^ 2 + z₂.im ^ 2 = ‖z₂‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hZsq : ‖Z‖ ^ 2 = ‖Z.ofLp.re‖ ^ 2 + ‖Z.ofLp.im‖ ^ 2 :=
      WithLp.complexification_norm_sq_eq Z
    calc (‖z₂‖ * ‖sinL2 n‖) ^ 2
        = (z₂.re ^ 2 + z₂.im ^ 2) * ‖sinL2 n‖ ^ 2 := by rw [hnorm_z]; ring
      _ = (|z₂.re| * ‖sinL2 n‖) ^ 2 + (|z₂.im| * ‖sinL2 n‖) ^ 2 := by
          simp only [mul_pow, sq_abs]; ring
      _ ≤ (C₁ * ‖Z.ofLp.re‖) ^ 2 + (C₁ * ‖Z.ofLp.im‖) ^ 2 := hsum
      _ = C₁ ^ 2 * (‖Z.ofLp.re‖ ^ 2 + ‖Z.ofLp.im‖ ^ 2) := by ring
      _ = (C₁ * ‖Z‖) ^ 2 := by rw [← hZsq]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma norm_modeVec_only_v_le (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n)
    (f₂ : ℂ) {C₂ : ℝ} (hC₂ : 0 < C₂)
    (heq : ∀ U : EnergyState p, ‖U‖ ≤ C₂ * ‖U.toProd‖) :
    ‖modeVec p n hn 0 f₂ 0 0 0 0‖ ≤ C₂ * ‖f₂‖ * ‖sinL2 n‖ := by
  let F := modeVec p n hn 0 f₂ 0 0 0 0
  have hprod_eq : ∀ s : ℝ, ‖(domainLift p (modeData n hn 0 s 0 0 0 0)).toProd‖ =
      |s| * ‖sinL2 n‖ := by
    intro s
    rw [domainLift_toProd]
    dsimp only [modeData]
    simp only [zero_smul, map_zero, map_smul, Prod.norm_def, norm_zero, max_self,
      norm_smul, Real.norm_eq_abs]
    rw [h10ValL_sinMode]
    simp only [max_eq_left (mul_nonneg (abs_nonneg s) (norm_nonneg (sinL2 n))),
      max_eq_right (mul_nonneg (abs_nonneg s) (norm_nonneg (sinL2 n)))]
  have hre : ‖F.ofLp.re‖ ≤ C₂ * |f₂.re| * ‖sinL2 n‖ := by
    calc ‖F.ofLp.re‖
        ≤ C₂ * ‖F.ofLp.re.toProd‖ := heq _
      _ = C₂ * (|f₂.re| * ‖sinL2 n‖) := by
          simpa [F, modeVec] using congrArg (C₂ * ·) (hprod_eq f₂.re)
      _ = C₂ * |f₂.re| * ‖sinL2 n‖ := by ring
  have him : ‖F.ofLp.im‖ ≤ C₂ * |f₂.im| * ‖sinL2 n‖ := by
    calc ‖F.ofLp.im‖
        ≤ C₂ * ‖F.ofLp.im.toProd‖ := heq _
      _ = C₂ * (|f₂.im| * ‖sinL2 n‖) := by
          simpa [F, modeVec] using congrArg (C₂ * ·) (hprod_eq f₂.im)
      _ = C₂ * |f₂.im| * ‖sinL2 n‖ := by ring
  have hsq : ‖F‖ ^ 2 ≤ (C₂ * ‖f₂‖ * ‖sinL2 n‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hre 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) him 2
    have hsum := add_le_add h1 h2
    have hnorm_f : f₂.re ^ 2 + f₂.im ^ 2 = ‖f₂‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [WithLp.complexification_norm_sq_eq]
    calc ‖F.ofLp.re‖ ^ 2 + ‖F.ofLp.im‖ ^ 2
        ≤ (C₂ * |f₂.re| * ‖sinL2 n‖) ^ 2 + (C₂ * |f₂.im| * ‖sinL2 n‖) ^ 2 := hsum
      _ = C₂ ^ 2 * (f₂.re ^ 2 + f₂.im ^ 2) * ‖sinL2 n‖ ^ 2 := by
          simp only [mul_pow, sq_abs]; ring
      _ = (C₂ * ‖f₂‖ * ‖sinL2 n‖) ^ 2 := by rw [hnorm_f]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-! ### Section 3: Eigenmode cofactors, resolvent inequality, and polynomial asymptotics -/

private def waveRatio (p : DoublePorousParams) : ℝ := Real.sqrt (p.mu / p.rho)

private lemma waveRatio_pos (p : DoublePorousParams) : 0 < waveRatio p :=
  Real.sqrt_pos.mpr (div_pos p.mu_pos p.rho_pos)

private lemma waveRatio_sq (p : DoublePorousParams) : waveRatio p ^ 2 = p.mu / p.rho :=
  Real.sq_sqrt (div_pos p.mu_pos p.rho_pos).le

private def modeFreq (p : DoublePorousParams) (n : ℕ) : ℝ := (n : ℝ) * waveRatio p

private def polyQ2 (p : DoublePorousParams) (n : ℕ) : ℂ :=
  (p.kappa1 : ℂ) * ((modeFreq p n : ℂ) ^ 2) - (p.alpha : ℂ) * (n : ℂ) ^ 2 -
    (p.alpha1 : ℂ) - Complex.I * (modeFreq p n : ℂ) * (p.tau1 : ℂ)

private def polyQ3 (p : DoublePorousParams) (n : ℕ) : ℂ :=
  (p.kappa2 : ℂ) * ((modeFreq p n : ℂ) ^ 2) - (p.gamma : ℂ) * (n : ℂ) ^ 2 -
    (p.alpha2 : ℂ) - Complex.I * (modeFreq p n : ℂ) * (p.tau4 : ℂ)

private def polyQ4 (p : DoublePorousParams) (n : ℕ) : ℂ :=
  -(p.beta : ℂ) * (n : ℂ) ^ 2 - (p.alpha3 : ℂ) -
    Complex.I * (modeFreq p n : ℂ) * (p.tau2 : ℂ)

private def polyQ5 (p : DoublePorousParams) (n : ℕ) : ℂ :=
  -(p.beta : ℂ) * (n : ℂ) ^ 2 - (p.alpha3 : ℂ) -
    Complex.I * (modeFreq p n : ℂ) * (p.tau3 : ℂ)

private def cofactorA (p : DoublePorousParams) (n : ℕ) : ℂ :=
  polyQ2 p n * polyQ3 p n - polyQ4 p n * polyQ5 p n

private def cofactorB (p : DoublePorousParams) (n : ℕ) : ℂ :=
  (p.b : ℂ) * (n : ℂ) * polyQ3 p n - (p.d : ℂ) * (n : ℂ) * polyQ4 p n

private def cofactorC (p : DoublePorousParams) (n : ℕ) : ℂ :=
  (p.d : ℂ) * (n : ℂ) * polyQ2 p n - (p.b : ℂ) * (n : ℂ) * polyQ5 p n

private def cofactorK2 (p : DoublePorousParams) (n : ℕ) : ℂ :=
  (p.b : ℂ) * (n : ℂ) * cofactorB p n + (p.d : ℂ) * (n : ℂ) * cofactorC p n

private lemma imag_smul_sub_modeDom_eq (p : DoublePorousParams) (n : ℕ) (hn : 1 ≤ n) :
    let ω := modeFreq p n
    let A := cofactorA p n
    let B := cofactorB p n
    let C := cofactorC p n
    let Z := modeDom p n hn A (Complex.I * (ω : ℂ) * A) B (Complex.I * (ω : ℂ) * B)
      C (Complex.I * (ω : ℂ) * C)
    ((ω : ℂ) * Complex.I) • (Z : WithLp 2 (TauCeti.Complexification (EnergyState p))) -
      (doublePorousOperator p).complexifyL2 Z =
      modeVec p n hn 0 (cofactorK2 p n / (p.rho : ℂ)) 0 0 0 0 := by
  intro ω A B C Z
  dsimp only [Z]
  change ((ω : ℂ) * Complex.I) • modeVec p n hn A (Complex.I * (ω : ℂ) * A) B
      (Complex.I * (ω : ℂ) * B) C (Complex.I * (ω : ℂ) * C) -
    (doublePorousOperator p).complexifyL2
      (modeDom p n hn A (Complex.I * (ω : ℂ) * A) B (Complex.I * (ω : ℂ) * B)
        C (Complex.I * (ω : ℂ) * C)) = _
  rw [complexifyL2_modeDom, modeVec_smul, modeVec_sub]
  have hrho : (p.rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.rho_pos.ne'
  have hk1 : (p.kappa1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.kappa1_pos.ne'
  have hk2 : (p.kappa2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.kappa2_pos.ne'
  have hωsq : (p.rho : ℂ) * (ω : ℂ) ^ 2 = (p.mu : ℂ) * (n : ℂ) ^ 2 := by
    have hr : (ω : ℂ) ^ 2 = (n : ℂ) ^ 2 * ((p.mu / p.rho : ℝ) : ℂ) := by
      calc (ω : ℂ) ^ 2 = ((modeFreq p n ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = (((n : ℝ) ^ 2 * (waveRatio p ^ 2) : ℝ) : ℂ) := by
            dsimp only [ω, modeFreq]; congr 1; ring
        _ = (n : ℂ) ^ 2 * ((p.mu / p.rho : ℝ) : ℂ) := by
            rw [waveRatio_sq]; push_cast; rfl
    rw [hr, Complex.ofReal_div]
    field_simp
  congr 1
  · ring
  · have hnum : (ω : ℂ) * Complex.I * (Complex.I * (ω : ℂ) * A) * (p.rho : ℂ) +
        ((p.mu : ℂ) * (n : ℂ) ^ 2 * A + (p.b : ℂ) * (n : ℂ) * B +
          (p.d : ℂ) * (n : ℂ) * C) = cofactorK2 p n := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      calc (ω : ℂ) * Complex.I * (Complex.I * (ω : ℂ) * A) * (p.rho : ℂ) +
            ((p.mu : ℂ) * (n : ℂ) ^ 2 * A + (p.b : ℂ) * (n : ℂ) * B +
              (p.d : ℂ) * (n : ℂ) * C)
          = (p.rho : ℂ) * (ω : ℂ) ^ 2 * Complex.I ^ 2 * A +
              (p.mu : ℂ) * (n : ℂ) ^ 2 * A +
              ((p.b : ℂ) * (n : ℂ) * B + (p.d : ℂ) * (n : ℂ) * C) := by ring
        _ = (-(p.rho : ℂ) * (ω : ℂ) ^ 2 + (p.mu : ℂ) * (n : ℂ) ^ 2) * A +
              cofactorK2 p n := by rw [hI]; dsimp only [cofactorK2]; ring
        _ = cofactorK2 p n := by linear_combination -A * hωsq
    field_simp
    linear_combination hnum
  · ring
  · have hnum : (ω : ℂ) * Complex.I * (Complex.I * (ω : ℂ) * B) * (p.kappa1 : ℂ) +
        ((p.alpha : ℂ) * (n : ℂ) ^ 2 * B + (p.beta : ℂ) * (n : ℂ) ^ 2 * C +
          (p.b : ℂ) * (n : ℂ) * A + (p.alpha1 : ℂ) * B + (p.alpha3 : ℂ) * C +
          (p.tau1 : ℂ) * (Complex.I * (ω : ℂ) * B) +
          (p.tau2 : ℂ) * (Complex.I * (ω : ℂ) * C)) = 0 := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      dsimp only [A, B, C, cofactorA, cofactorB, cofactorC]
      calc (ω : ℂ) * Complex.I * (Complex.I * (ω : ℂ) *
            ((p.b : ℂ) * (n : ℂ) * polyQ3 p n - (p.d : ℂ) * (n : ℂ) * polyQ4 p n)) *
            (p.kappa1 : ℂ) +
            ((p.alpha : ℂ) * (n : ℂ) ^ 2 * ((p.b : ℂ) * (n : ℂ) * polyQ3 p n -
                (p.d : ℂ) * (n : ℂ) * polyQ4 p n) +
              (p.beta : ℂ) * (n : ℂ) ^ 2 * ((p.d : ℂ) * (n : ℂ) * polyQ2 p n -
                (p.b : ℂ) * (n : ℂ) * polyQ5 p n) +
              (p.b : ℂ) * (n : ℂ) * (polyQ2 p n * polyQ3 p n - polyQ4 p n * polyQ5 p n) +
              (p.alpha1 : ℂ) * ((p.b : ℂ) * (n : ℂ) * polyQ3 p n -
                (p.d : ℂ) * (n : ℂ) * polyQ4 p n) +
              (p.alpha3 : ℂ) * ((p.d : ℂ) * (n : ℂ) * polyQ2 p n -
                (p.b : ℂ) * (n : ℂ) * polyQ5 p n) +
              (p.tau1 : ℂ) * (Complex.I * (ω : ℂ) * ((p.b : ℂ) * (n : ℂ) * polyQ3 p n -
                (p.d : ℂ) * (n : ℂ) * polyQ4 p n)) +
              (p.tau2 : ℂ) * (Complex.I * (ω : ℂ) * ((p.d : ℂ) * (n : ℂ) * polyQ2 p n -
                (p.b : ℂ) * (n : ℂ) * polyQ5 p n)))
          = ((p.b : ℂ) * (n : ℂ) * polyQ3 p n - (p.d : ℂ) * (n : ℂ) * polyQ4 p n) *
              ((p.kappa1 : ℂ) * (ω : ℂ) ^ 2 * Complex.I ^ 2 + (p.alpha : ℂ) * (n : ℂ) ^ 2 +
                (p.alpha1 : ℂ) + Complex.I * (ω : ℂ) * (p.tau1 : ℂ)) +
            ((p.d : ℂ) * (n : ℂ) * polyQ2 p n - (p.b : ℂ) * (n : ℂ) * polyQ5 p n) *
              ((p.beta : ℂ) * (n : ℂ) ^ 2 + (p.alpha3 : ℂ) +
                Complex.I * (ω : ℂ) * (p.tau2 : ℂ)) +
            (p.b : ℂ) * (n : ℂ) * (polyQ2 p n * polyQ3 p n - polyQ4 p n * polyQ5 p n) := by ring
        _ = 0 := by rw [hI]; dsimp only [polyQ2, polyQ4, ω]; ring
    field_simp
    linear_combination hnum
  · ring
  · have hnum : (ω : ℂ) * Complex.I * (Complex.I * (ω : ℂ) * C) * (p.kappa2 : ℂ) +
        ((p.beta : ℂ) * (n : ℂ) ^ 2 * B + (p.gamma : ℂ) * (n : ℂ) ^ 2 * C +
          (p.d : ℂ) * (n : ℂ) * A + (p.alpha3 : ℂ) * B + (p.alpha2 : ℂ) * C +
          (p.tau3 : ℂ) * (Complex.I * (ω : ℂ) * B) +
          (p.tau4 : ℂ) * (Complex.I * (ω : ℂ) * C)) = 0 := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      dsimp only [A, B, C, cofactorA, cofactorB, cofactorC]
      calc (ω : ℂ) * Complex.I * (Complex.I * (ω : ℂ) *
            ((p.d : ℂ) * (n : ℂ) * polyQ2 p n - (p.b : ℂ) * (n : ℂ) * polyQ5 p n)) *
            (p.kappa2 : ℂ) +
            ((p.beta : ℂ) * (n : ℂ) ^ 2 * ((p.b : ℂ) * (n : ℂ) * polyQ3 p n -
                (p.d : ℂ) * (n : ℂ) * polyQ4 p n) +
              (p.gamma : ℂ) * (n : ℂ) ^ 2 * ((p.d : ℂ) * (n : ℂ) * polyQ2 p n -
                (p.b : ℂ) * (n : ℂ) * polyQ5 p n) +
              (p.d : ℂ) * (n : ℂ) * (polyQ2 p n * polyQ3 p n - polyQ4 p n * polyQ5 p n) +
              (p.alpha3 : ℂ) * ((p.b : ℂ) * (n : ℂ) * polyQ3 p n -
                (p.d : ℂ) * (n : ℂ) * polyQ4 p n) +
              (p.alpha2 : ℂ) * ((p.d : ℂ) * (n : ℂ) * polyQ2 p n -
                (p.b : ℂ) * (n : ℂ) * polyQ5 p n) +
              (p.tau3 : ℂ) * (Complex.I * (ω : ℂ) * ((p.b : ℂ) * (n : ℂ) * polyQ3 p n -
                (p.d : ℂ) * (n : ℂ) * polyQ4 p n)) +
              (p.tau4 : ℂ) * (Complex.I * (ω : ℂ) * ((p.d : ℂ) * (n : ℂ) * polyQ2 p n -
                (p.b : ℂ) * (n : ℂ) * polyQ5 p n)))
          = ((p.d : ℂ) * (n : ℂ) * polyQ2 p n - (p.b : ℂ) * (n : ℂ) * polyQ5 p n) *
              ((p.kappa2 : ℂ) * (ω : ℂ) ^ 2 * Complex.I ^ 2 + (p.gamma : ℂ) * (n : ℂ) ^ 2 +
                (p.alpha2 : ℂ) + Complex.I * (ω : ℂ) * (p.tau4 : ℂ)) +
            ((p.b : ℂ) * (n : ℂ) * polyQ3 p n - (p.d : ℂ) * (n : ℂ) * polyQ4 p n) *
              ((p.beta : ℂ) * (n : ℂ) ^ 2 + (p.alpha3 : ℂ) +
                Complex.I * (ω : ℂ) * (p.tau3 : ℂ)) +
            (p.d : ℂ) * (n : ℂ) * (polyQ2 p n * polyQ3 p n - polyQ4 p n * polyQ5 p n) := by ring
        _ = 0 := by rw [hI]; dsimp only [polyQ3, polyQ5, ω]; ring
    field_simp
    linear_combination hnum

private lemma exists_resolvent_eigenmode_ineq (p : DoublePorousParams)
    (hstab :
      (doublePorousSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ n : ℕ, 1 ≤ n →
      waveRatio p * (n : ℝ) * ‖cofactorA p n‖ ≤ M₀ * ‖cofactorK2 p n‖ := by
  obtain ⟨K, hK, hbound⟩ := exists_imag_resolvent_bound_of_stable p hstab
  obtain ⟨C₁, C₂, hC₁, hC₂, heq⟩ := EnergyState.exists_norm_equiv p
  let M₀ : ℝ := C₁ * K * C₂ / p.rho + 1
  have hM₀ : 0 < M₀ := by
    have hrho := p.rho_pos
    have h1 : 0 ≤ C₁ * K * C₂ / p.rho := by positivity
    linarith
  refine ⟨M₀, hM₀, fun n hn ↦ ?_⟩
  let ω := modeFreq p n
  let A := cofactorA p n
  let B := cofactorB p n
  let C := cofactorC p n
  let Z := modeDom p n hn A (Complex.I * (ω : ℂ) * A) B (Complex.I * (ω : ℂ) * B)
    C (Complex.I * (ω : ℂ) * C)
  have hZ := hbound ω Z
  rw [imag_smul_sub_modeDom_eq p n hn] at hZ
  have hlow := norm_modeVec_v_ge p n hn A (Complex.I * (ω : ℂ) * A) B (Complex.I * (ω : ℂ) * B)
    C (Complex.I * (ω : ℂ) * C) hC₁ (fun U ↦ (heq U).1)
  have hhigh := norm_modeVec_only_v_le p n hn (cofactorK2 p n / (p.rho : ℂ)) hC₂
    (fun U ↦ (heq U).2)
  have hnorm_v : ‖Complex.I * (ω : ℂ) * A‖ = (n : ℝ) * waveRatio p * ‖A‖ := by
    have hω_nn : 0 ≤ ω := mul_nonneg (Nat.cast_nonneg n) (waveRatio_pos p).le
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hω_nn]
    rfl
  have hnorm_f : ‖cofactorK2 p n / (p.rho : ℂ)‖ = ‖cofactorK2 p n‖ / p.rho := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg p.rho_pos.le]
  have hsin_pos : 0 < ‖sinL2 n‖ := norm_sinL2_pos n hn
  have hcomb : (n : ℝ) * waveRatio p * ‖A‖ * ‖sinL2 n‖ ≤
      C₁ * (K * (C₂ * (‖cofactorK2 p n‖ / p.rho) * ‖sinL2 n‖)) := by
    calc (n : ℝ) * waveRatio p * ‖A‖ * ‖sinL2 n‖
        = ‖Complex.I * (ω : ℂ) * A‖ * ‖sinL2 n‖ := by rw [hnorm_v]
      _ ≤ C₁ * ‖(Z : WithLp 2 (TauCeti.Complexification (EnergyState p)))‖ := hlow
      _ ≤ C₁ * (K * ‖modeVec p n hn 0 (cofactorK2 p n / (p.rho : ℂ)) 0 0 0 0‖) :=
          mul_le_mul_of_nonneg_left hZ hC₁.le
      _ ≤ C₁ * (K * (C₂ * ‖cofactorK2 p n / (p.rho : ℂ)‖ * ‖sinL2 n‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhigh hK) hC₁.le
      _ = C₁ * (K * (C₂ * (‖cofactorK2 p n‖ / p.rho) * ‖sinL2 n‖)) := by rw [hnorm_f]
  have hcancel : (n : ℝ) * waveRatio p * ‖A‖ ≤ C₁ * K * C₂ / p.rho * ‖cofactorK2 p n‖ := by
    have h1 : (n : ℝ) * waveRatio p * ‖A‖ * ‖sinL2 n‖ ≤
        (C₁ * K * C₂ / p.rho * ‖cofactorK2 p n‖) * ‖sinL2 n‖ :=
      hcomb.trans_eq (by ring)
    exact le_of_mul_le_mul_right h1 hsin_pos
  have hadd : C₁ * K * C₂ / p.rho * ‖cofactorK2 p n‖ ≤ M₀ * ‖cofactorK2 p n‖ := by
    dsimp only [M₀]
    nlinarith [norm_nonneg (cofactorK2 p n)]
  linarith only [hcancel, hadd]

private lemma polyQ2_eq (p : DoublePorousParams) (n : ℕ) :
    polyQ2 p n = ((p.mu * p.kappa1 / p.rho - p.alpha : ℝ) : ℂ) * (n : ℂ) ^ 2 -
      Complex.I * ((waveRatio p * p.tau1 : ℝ) : ℂ) * (n : ℂ) - (p.alpha1 : ℂ) := by
  have hrho : (p.rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.rho_pos.ne'
  have hsq : ((modeFreq p n : ℂ) ^ 2) = (n : ℂ) ^ 2 * ((p.mu / p.rho : ℝ) : ℂ) := by
    calc ((modeFreq p n : ℂ) ^ 2) = ((modeFreq p n ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = (((n : ℝ) ^ 2 * waveRatio p ^ 2 : ℝ) : ℂ) := by dsimp only [modeFreq]; congr 1; ring
      _ = (n : ℂ) ^ 2 * ((p.mu / p.rho : ℝ) : ℂ) := by rw [waveRatio_sq]; push_cast; rfl
  dsimp only [polyQ2]
  rw [hsq]
  dsimp only [modeFreq]
  push_cast
  field_simp
  ring

private lemma polyQ3_eq (p : DoublePorousParams) (n : ℕ) :
    polyQ3 p n = ((p.mu * p.kappa2 / p.rho - p.gamma : ℝ) : ℂ) * (n : ℂ) ^ 2 -
      Complex.I * ((waveRatio p * p.tau4 : ℝ) : ℂ) * (n : ℂ) - (p.alpha2 : ℂ) := by
  have hrho : (p.rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.rho_pos.ne'
  have hsq : ((modeFreq p n : ℂ) ^ 2) = (n : ℂ) ^ 2 * ((p.mu / p.rho : ℝ) : ℂ) := by
    calc ((modeFreq p n : ℂ) ^ 2) = ((modeFreq p n ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = (((n : ℝ) ^ 2 * waveRatio p ^ 2 : ℝ) : ℂ) := by dsimp only [modeFreq]; congr 1; ring
      _ = (n : ℂ) ^ 2 * ((p.mu / p.rho : ℝ) : ℂ) := by rw [waveRatio_sq]; push_cast; rfl
  dsimp only [polyQ3]
  rw [hsq]
  dsimp only [modeFreq]
  push_cast
  field_simp
  ring

private lemma polyQ4_eq (p : DoublePorousParams) (n : ℕ) :
    polyQ4 p n = -(p.beta : ℂ) * (n : ℂ) ^ 2 -
      Complex.I * ((waveRatio p * p.tau2 : ℝ) : ℂ) * (n : ℂ) - (p.alpha3 : ℂ) := by
  dsimp only [polyQ4, modeFreq]
  push_cast
  ring

private lemma polyQ5_eq (p : DoublePorousParams) (n : ℕ) :
    polyQ5 p n = -(p.beta : ℂ) * (n : ℂ) ^ 2 -
      Complex.I * ((waveRatio p * p.tau3 : ℝ) : ℂ) * (n : ℂ) - (p.alpha3 : ℂ) := by
  dsimp only [polyQ5, modeFreq]
  push_cast
  ring

private def coeffC1 (p : DoublePorousParams) : ℝ :=
  (p.mu * p.kappa1 / p.rho - p.alpha) * p.tau4 +
    (p.mu * p.kappa2 / p.rho - p.gamma) * p.tau1 + p.beta * (p.tau2 + p.tau3)

private def coeffA2 (p : DoublePorousParams) : ℝ :=
  -((p.mu * p.kappa1 / p.rho - p.alpha) * p.alpha2 +
    (p.mu * p.kappa2 / p.rho - p.gamma) * p.alpha1 +
    waveRatio p ^ 2 * p.tau1 * p.tau4 + 2 * p.beta * p.alpha3 -
    waveRatio p ^ 2 * p.tau2 * p.tau3)

private def coeffA1 (p : DoublePorousParams) : ℝ :=
  waveRatio p * (p.tau1 * p.alpha2 + p.alpha1 * p.tau4 - p.alpha3 * (p.tau2 + p.tau3))

private def coeffA0 (p : DoublePorousParams) : ℝ :=
  p.alpha1 * p.alpha2 - p.alpha3 ^ 2

private lemma cofactorA_eq (p : DoublePorousParams) (n : ℕ) :
    cofactorA p n = (p.chi0 : ℂ) * (n : ℂ) ^ 4 -
      Complex.I * ((waveRatio p * coeffC1 p : ℝ) : ℂ) * (n : ℂ) ^ 3 +
      (coeffA2 p : ℂ) * (n : ℂ) ^ 2 + Complex.I * (coeffA1 p : ℂ) * (n : ℂ) +
      (coeffA0 p : ℂ) := by
  dsimp only [cofactorA, coeffC1, coeffA2, coeffA1, coeffA0]
  rw [p.chi0_def, polyQ2_eq, polyQ3_eq, polyQ4_eq, polyQ5_eq]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (((p.mu * p.kappa1 / p.rho - p.alpha : ℂ) * (n : ℂ) ^ 2 -
        Complex.I * ((waveRatio p : ℂ) * p.tau1) * (n : ℂ) - p.alpha1) *
      ((p.mu * p.kappa2 / p.rho - p.gamma : ℂ) * (n : ℂ) ^ 2 -
        Complex.I * ((waveRatio p : ℂ) * p.tau4) * (n : ℂ) - p.alpha2) -
      (-(p.beta : ℂ) * (n : ℂ) ^ 2 - Complex.I * ((waveRatio p : ℂ) * p.tau2) * (n : ℂ) -
        p.alpha3) *
      (-(p.beta : ℂ) * (n : ℂ) ^ 2 - Complex.I * ((waveRatio p : ℂ) * p.tau3) * (n : ℂ) -
        p.alpha3))
        = ((p.mu * p.kappa1 / p.rho - p.alpha : ℂ) * (p.mu * p.kappa2 / p.rho - p.gamma : ℂ) -
              (p.beta : ℂ) ^ 2) * (n : ℂ) ^ 4 -
            Complex.I * ((waveRatio p : ℂ) * ((p.mu * p.kappa1 / p.rho - p.alpha : ℂ) * p.tau4 +
              (p.mu * p.kappa2 / p.rho - p.gamma : ℂ) * p.tau1 +
              (p.beta : ℂ) * (p.tau2 + p.tau3))) * (n : ℂ) ^ 3 +
            (-((p.mu * p.kappa1 / p.rho - p.alpha : ℂ) * p.alpha2 +
              (p.mu * p.kappa2 / p.rho - p.gamma : ℂ) * p.alpha1 -
              Complex.I ^ 2 * (waveRatio p : ℂ) ^ 2 * p.tau1 * p.tau4 +
              2 * p.beta * p.alpha3 +
              Complex.I ^ 2 * (waveRatio p : ℂ) ^ 2 * p.tau2 * p.tau3)) * (n : ℂ) ^ 2 +
            Complex.I * ((waveRatio p : ℂ) * (p.tau1 * p.alpha2 + p.alpha1 * p.tau4 -
              p.alpha3 * (p.tau2 + p.tau3))) * (n : ℂ) +
            (p.alpha1 * p.alpha2 - p.alpha3 ^ 2 : ℂ) := by ring
    _ = _ := by rw [hI]; ring

private lemma cofactorK2_eq (p : DoublePorousParams) (n : ℕ) :
    let r : ℝ := waveRatio p
    let b₃ : ℝ := r * (p.b * p.d * (p.tau2 + p.tau3) - p.b ^ 2 * p.tau4 - p.d ^ 2 * p.tau1)
    let b₂ : ℝ := -(p.d ^ 2 * p.alpha1 + p.b ^ 2 * p.alpha2 - 2 * p.b * p.d * p.alpha3)
    cofactorK2 p n = (p.chi1 : ℂ) * (n : ℂ) ^ 4 + Complex.I * (b₃ : ℂ) * (n : ℂ) ^ 3 +
      (b₂ : ℂ) * (n : ℂ) ^ 2 := by
  dsimp only [cofactorK2, cofactorB, cofactorC]
  rw [p.chi1_def, polyQ2_eq, polyQ3_eq, polyQ4_eq, polyQ5_eq]
  push_cast
  ring

private lemma norm_cofactorK2_le (p : DoublePorousParams) :
    ∃ B₂ B₂' : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₂' ∧
      (∀ n : ℕ, 1 ≤ n → ‖cofactorK2 p n‖ ≤ B₂ * (n : ℝ) ^ 4) ∧
      (p.chi1 = 0 → ∀ n : ℕ, 1 ≤ n → ‖cofactorK2 p n‖ ≤ B₂' * (n : ℝ) ^ 3) := by
  let r : ℝ := waveRatio p
  let b₃ : ℝ := r * (p.b * p.d * (p.tau2 + p.tau3) - p.b ^ 2 * p.tau4 - p.d ^ 2 * p.tau1)
  let b₂ : ℝ := -(p.d ^ 2 * p.alpha1 + p.b ^ 2 * p.alpha2 - 2 * p.b * p.d * p.alpha3)
  refine ⟨|p.chi1| + |b₃| + |b₂|, |b₃| + |b₂|, by positivity, by positivity, ?_, ?_⟩
  · intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by decide)
    have hpow3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by decide)
    rw [cofactorK2_eq]
    calc ‖(p.chi1 : ℂ) * (n : ℂ) ^ 4 + Complex.I * (b₃ : ℂ) * (n : ℂ) ^ 3 +
            (b₂ : ℂ) * (n : ℂ) ^ 2‖
        ≤ ‖(p.chi1 : ℂ) * (n : ℂ) ^ 4 + Complex.I * (b₃ : ℂ) * (n : ℂ) ^ 3‖ +
            ‖(b₂ : ℂ) * (n : ℂ) ^ 2‖ := norm_add_le _ _
      _ ≤ (‖(p.chi1 : ℂ) * (n : ℂ) ^ 4‖ + ‖Complex.I * (b₃ : ℂ) * (n : ℂ) ^ 3‖) +
            ‖(b₂ : ℂ) * (n : ℂ) ^ 2‖ := by
          linarith only [norm_add_le ((p.chi1 : ℂ) * (n : ℂ) ^ 4)
            (Complex.I * (b₃ : ℂ) * (n : ℂ) ^ 3)]
      _ = |p.chi1| * (n : ℝ) ^ 4 + |b₃| * (n : ℝ) ^ 3 + |b₂| * (n : ℝ) ^ 2 := by
          simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_natCast]
      _ ≤ |p.chi1| * (n : ℝ) ^ 4 + |b₃| * (n : ℝ) ^ 4 + |b₂| * (n : ℝ) ^ 4 := by
          gcongr
      _ = (|p.chi1| + |b₃| + |b₂|) * (n : ℝ) ^ 4 := by ring
  · intro hchi1 n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 (by decide)
    rw [cofactorK2_eq, hchi1]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    calc ‖Complex.I * (b₃ : ℂ) * (n : ℂ) ^ 3 + (b₂ : ℂ) * (n : ℂ) ^ 2‖
        ≤ ‖Complex.I * (b₃ : ℂ) * (n : ℂ) ^ 3‖ + ‖(b₂ : ℂ) * (n : ℂ) ^ 2‖ := norm_add_le _ _
      _ = |b₃| * (n : ℝ) ^ 3 + |b₂| * (n : ℝ) ^ 2 := by
          simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_natCast]
      _ ≤ |b₃| * (n : ℝ) ^ 3 + |b₂| * (n : ℝ) ^ 3 := by gcongr
      _ = (|b₃| + |b₂|) * (n : ℝ) ^ 3 := by ring

private lemma not_stable_of_chi0_ne_zero (p : DoublePorousParams) (hchi0 : p.chi0 ≠ 0) :
    ¬ (doublePorousSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  intro hstab
  obtain ⟨M₀, hM₀, hineq⟩ := exists_resolvent_eigenmode_ineq p hstab
  obtain ⟨B₂, _, hB₂_nn, _, hK2_le, _⟩ := norm_cofactorK2_le p
  let r : ℝ := waveRatio p
  let c₁ : ℝ := coeffC1 p
  let a₂ : ℝ := coeffA2 p
  let a₁ : ℝ := coeffA1 p
  let a₀ : ℝ := coeffA0 p
  let B₁ : ℝ := |r * c₁| + |a₂| + |a₁| + |a₀|
  have hr : 0 < r := waveRatio_pos p
  have hc0 : 0 < |p.chi0| := abs_pos.mpr hchi0
  have hrc0 : 0 < r * |p.chi0| := mul_pos hr hc0
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((2 * B₁) / |p.chi0|)
    (max ((2 * M₀ * B₂) / (r * |p.chi0|)) 1))
  have hn1_real : (1 : ℝ) < (n : ℝ) := (le_max_right _ _ |>.trans (le_max_right _ _)).trans_lt hn
  have hn1 : 1 ≤ n := Nat.one_le_cast.mp hn1_real.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hB₁_bound : 2 * B₁ ≤ |p.chi0| * (n : ℝ) := by
    have h1 : (2 * B₁) / |p.chi0| < (n : ℝ) := (le_max_left _ _).trans_lt hn
    exact ((div_lt_iff₀' hc0).mp h1).le
  have hB₂_bound : 2 * M₀ * B₂ < r * |p.chi0| * (n : ℝ) := by
    have h1 : (2 * M₀ * B₂) / (r * |p.chi0|) < (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
    exact (div_lt_iff₀' hrc0).mp h1
  let R₁ : ℂ := -Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3 +
    (a₂ : ℂ) * (n : ℂ) ^ 2 + Complex.I * (a₁ : ℂ) * (n : ℂ) + (a₀ : ℂ)
  have hKA : cofactorA p n = (p.chi0 : ℂ) * (n : ℂ) ^ 4 + R₁ := by
    rw [cofactorA_eq]
    dsimp only [R₁, r, c₁, a₂, a₁, a₀]
    ring
  have hR₁ : ‖R₁‖ ≤ B₁ * (n : ℝ) ^ 3 := by
    have hp0 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1_real.le
    have hp1 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    have hp2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    dsimp only [R₁]
    calc ‖-Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3 + (a₂ : ℂ) * (n : ℂ) ^ 2 +
            Complex.I * (a₁ : ℂ) * (n : ℂ) + (a₀ : ℂ)‖
        ≤ ‖-Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3 + (a₂ : ℂ) * (n : ℂ) ^ 2 +
            Complex.I * (a₁ : ℂ) * (n : ℂ)‖ + ‖(a₀ : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖-Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3 + (a₂ : ℂ) * (n : ℂ) ^ 2‖ +
            ‖Complex.I * (a₁ : ℂ) * (n : ℂ)‖) + ‖(a₀ : ℂ)‖ := by
          linarith only [norm_add_le
            (-Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3 + (a₂ : ℂ) * (n : ℂ) ^ 2)
            (Complex.I * (a₁ : ℂ) * (n : ℂ))]
      _ ≤ (‖-Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3‖ + ‖(a₂ : ℂ) * (n : ℂ) ^ 2‖) +
            ‖Complex.I * (a₁ : ℂ) * (n : ℂ)‖ + ‖(a₀ : ℂ)‖ := by
          linarith only [norm_add_le (-Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3)
            ((a₂ : ℂ) * (n : ℂ) ^ 2)]
      _ = |r * c₁| * (n : ℝ) ^ 3 + |a₂| * (n : ℝ) ^ 2 + |a₁| * (n : ℝ) + |a₀| * 1 := by
          simp only [norm_mul, norm_neg, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_natCast, mul_one, ← abs_mul]
      _ ≤ |r * c₁| * (n : ℝ) ^ 3 + |a₂| * (n : ℝ) ^ 3 + |a₁| * (n : ℝ) ^ 3 +
            |a₀| * (n : ℝ) ^ 3 := by gcongr
      _ = B₁ * (n : ℝ) ^ 3 := by dsimp only [B₁]; ring
  have hnorm_lead : |p.chi0| * (n : ℝ) ^ 4 = ‖(p.chi0 : ℂ) * (n : ℂ) ^ 4‖ := by
    simp [Complex.norm_real]
  have htri : ‖(p.chi0 : ℂ) * (n : ℂ) ^ 4‖ ≤ ‖cofactorA p n‖ + ‖R₁‖ := by
    have hsplit : (p.chi0 : ℂ) * (n : ℂ) ^ 4 = cofactorA p n - R₁ := by rw [hKA]; ring
    rw [hsplit]
    exact norm_sub_le _ _
  have hA_low : (|p.chi0| / 2) * (n : ℝ) ^ 4 ≤ ‖cofactorA p n‖ := by
    have h1 : B₁ * (n : ℝ) ^ 3 ≤ (|p.chi0| / 2) * (n : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hB₁_bound (pow_nonneg hn_pos.le 3)
      linarith only [hmul]
    linarith only [hnorm_lead, htri, hR₁, h1]
  have hmain := hineq n hn1
  have hK2 := hK2_le n hn1
  have hpow4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos hn_pos 4
  have hlhs : (r * |p.chi0| / 2) * (n : ℝ) ^ 5 ≤ r * (n : ℝ) * ‖cofactorA p n‖ := by
    have h := mul_le_mul_of_nonneg_left hA_low (mul_pos hr hn_pos).le
    linarith only [h]
  have hrhs : M₀ * ‖cofactorK2 p n‖ ≤ (M₀ * B₂) * (n : ℝ) ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hK2 hM₀.le
    linarith only [h]
  have h54 : (r * |p.chi0| / 2) * (n : ℝ) ^ 5 ≤ (M₀ * B₂) * (n : ℝ) ^ 4 := by
    dsimp only [r] at hlhs
    linarith only [hlhs, hmain, hrhs]
  have hfinal : (r * |p.chi0| / 2) * (n : ℝ) * (n : ℝ) ^ 4 ≤ (M₀ * B₂) * (n : ℝ) ^ 4 := by
    linarith only [h54]
  have hfin2 : (r * |p.chi0| / 2) * (n : ℝ) ≤ M₀ * B₂ :=
    le_of_mul_le_mul_right hfinal hpow4_pos
  linarith only [hfin2, hB₂_bound]

private lemma not_stable_of_chi0_zero_chi1_zero_not_uncoupled (p : DoublePorousParams)
    (hchi0 : p.chi0 = 0) (hchi1 : p.chi1 = 0) (hunc : ¬ p.IsEqualWaveSpeedUncoupled) :
    ¬ (doublePorousSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  intro hstab
  obtain ⟨M₀, hM₀, hineq⟩ := exists_resolvent_eigenmode_ineq p hstab
  obtain ⟨_, B₂', _, hB₂'_nn, _, hK2_le⟩ := norm_cofactorK2_le p
  have hc1_ne : coeffC1 p ≠ 0 := ((p.case_zero_zero_branch hchi0 hchi1).resolve_left hunc).1
  let r : ℝ := waveRatio p
  let c₁ : ℝ := coeffC1 p
  let B₁' : ℝ := |coeffA2 p| + |coeffA1 p| + |coeffA0 p|
  have hr : 0 < r := waveRatio_pos p
  have hrc1_ne : r * c₁ ≠ 0 := mul_ne_zero hr.ne' hc1_ne
  have hrc1 : 0 < |r * c₁| := abs_pos.mpr hrc1_ne
  have hrrc1 : 0 < r * |r * c₁| := mul_pos hr hrc1
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((2 * B₁') / |r * c₁|)
    (max ((2 * M₀ * B₂') / (r * |r * c₁|)) 1))
  have hn1_real : (1 : ℝ) < (n : ℝ) := (le_max_right _ _ |>.trans (le_max_right _ _)).trans_lt hn
  have hn1 : 1 ≤ n := Nat.one_le_cast.mp hn1_real.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hB₁_bound : 2 * B₁' ≤ |r * c₁| * (n : ℝ) := by
    have h1 : (2 * B₁') / |r * c₁| < (n : ℝ) := (le_max_left _ _).trans_lt hn
    exact ((div_lt_iff₀' hrc1).mp h1).le
  have hB₂_bound : 2 * M₀ * B₂' < r * |r * c₁| * (n : ℝ) := by
    have h1 : (2 * M₀ * B₂') / (r * |r * c₁|) < (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
    exact (div_lt_iff₀' hrrc1).mp h1
  let R₁' : ℂ := (coeffA2 p : ℂ) * (n : ℂ) ^ 2 + Complex.I * (coeffA1 p : ℂ) * (n : ℂ) +
    (coeffA0 p : ℂ)
  have hKA : cofactorA p n = -Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3 + R₁' := by
    rw [cofactorA_eq, hchi0]
    simp only [Complex.ofReal_zero, zero_mul, zero_sub]
    dsimp only [R₁', r, c₁]
    ring
  have hR₁' : ‖R₁'‖ ≤ B₁' * (n : ℝ) ^ 2 := by
    have hp0 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1_real.le
    have hp1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    dsimp only [R₁']
    calc ‖(coeffA2 p : ℂ) * (n : ℂ) ^ 2 + Complex.I * (coeffA1 p : ℂ) * (n : ℂ) +
            (coeffA0 p : ℂ)‖
        ≤ ‖(coeffA2 p : ℂ) * (n : ℂ) ^ 2 + Complex.I * (coeffA1 p : ℂ) * (n : ℂ)‖ +
            ‖(coeffA0 p : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖(coeffA2 p : ℂ) * (n : ℂ) ^ 2‖ + ‖Complex.I * (coeffA1 p : ℂ) * (n : ℂ)‖) +
            ‖(coeffA0 p : ℂ)‖ := by
          linarith only [norm_add_le ((coeffA2 p : ℂ) * (n : ℂ) ^ 2)
            (Complex.I * (coeffA1 p : ℂ) * (n : ℂ))]
      _ = |coeffA2 p| * (n : ℝ) ^ 2 + |coeffA1 p| * (n : ℝ) + |coeffA0 p| * 1 := by
          simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_natCast, mul_one]
      _ ≤ |coeffA2 p| * (n : ℝ) ^ 2 + |coeffA1 p| * (n : ℝ) ^ 2 +
            |coeffA0 p| * (n : ℝ) ^ 2 := by gcongr
      _ = B₁' * (n : ℝ) ^ 2 := by dsimp only [B₁']; ring
  have hnorm_lead : |r * c₁| * (n : ℝ) ^ 3 = ‖-Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3‖ := by
    simp [Complex.norm_real]
  have htri : ‖-Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3‖ ≤ ‖cofactorA p n‖ + ‖R₁'‖ := by
    have hsplit : -Complex.I * ((r * c₁ : ℝ) : ℂ) * (n : ℂ) ^ 3 = cofactorA p n - R₁' := by
      rw [hKA]; ring
    rw [hsplit]
    exact norm_sub_le _ _
  have hA_low : (|r * c₁| / 2) * (n : ℝ) ^ 3 ≤ ‖cofactorA p n‖ := by
    have h1 : B₁' * (n : ℝ) ^ 2 ≤ (|r * c₁| / 2) * (n : ℝ) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right hB₁_bound (pow_nonneg hn_pos.le 2)
      linarith only [hmul]
    linarith only [hnorm_lead, htri, hR₁', h1]
  have hmain := hineq n hn1
  have hK2 := hK2_le hchi1 n hn1
  have hpow3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
  have hlhs : (r * |r * c₁| / 2) * (n : ℝ) ^ 4 ≤ r * (n : ℝ) * ‖cofactorA p n‖ := by
    have h := mul_le_mul_of_nonneg_left hA_low (mul_pos hr hn_pos).le
    linarith only [h]
  have hrhs : M₀ * ‖cofactorK2 p n‖ ≤ (M₀ * B₂') * (n : ℝ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hK2 hM₀.le
    linarith only [h]
  have h43 : (r * |r * c₁| / 2) * (n : ℝ) ^ 4 ≤ (M₀ * B₂') * (n : ℝ) ^ 3 := by
    dsimp only [r] at hlhs
    linarith only [hlhs, hmain, hrhs]
  have hfinal : (r * |r * c₁| / 2) * (n : ℝ) * (n : ℝ) ^ 3 ≤ (M₀ * B₂') * (n : ℝ) ^ 3 := by
    linarith only [h43]
  have hfin2 : (r * |r * c₁| / 2) * (n : ℝ) ≤ M₀ * B₂' := le_of_mul_le_mul_right hfinal hpow3_pos
  linarith only [hfin2, hB₂_bound]

/-! ### Section 4: Sharp Theorem 3 and `remarkHPrimeCounterexample` -/

/-- **Sharp Theorem 3 (`\label{THG}` repair)**: if neither `p.IsStableRegime` (`χ₀ = 0 ∧ χ₁ ≠ 0`)
nor `p.IsEqualWaveSpeedUncoupled` (`β = 0 ∧ μ κ₁ / ρ = α ∧ μ κ₂ / ρ = γ`) holds, then
`doublePorousSemigroup p` is not uniformly exponentially stable on `EnergyState p`. -/
theorem not_isUniformlyExponentiallyStable_of_not_stableOrUncoupled
    (p : DoublePorousParams) (h : ¬ (p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled)) :
    ¬ (doublePorousSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  by_cases hchi0 : p.chi0 = 0
  · have hchi1 : p.chi1 = 0 := by
      by_contra h1
      exact h (Or.inl (p.isStableRegime_iff.mpr ⟨hchi0, h1⟩))
    have hunc : ¬ p.IsEqualWaveSpeedUncoupled := fun hu ↦ h (Or.inr hu)
    exact not_stable_of_chi0_zero_chi1_zero_not_uncoupled p hchi0 hchi1 hunc
  · exact not_stable_of_chi0_ne_zero p hchi0

/-- **Complete spectral characterization of uniform exponential stability (Theorems 2–3)**:
`doublePorousSemigroup p` is uniformly exponentially stable if and only if
`p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled`. -/
theorem isUniformlyExponentiallyStable_iff_stableOrUncoupled (p : DoublePorousParams) :
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      (p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled) := by
  refine ⟨fun hstab ↦ ?_,
    doublePorousSemigroup_isUniformlyExponentiallyStable_of_stableOrUncoupled p⟩
  by_contra hnot
  exact not_isUniformlyExponentiallyStable_of_not_stableOrUncoupled p hnot hstab

/-- **Sharp Theorem 3 (`\label{THG}`, energy-decay negation)**: when
`¬ (p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled)`, there exist no uniform constants `C, ξ > 0`
such that `E(S(t) U₀) ≤ C E(U₀) e^{-ξ t}` for all `U₀ ∈ ℋ` and `t ≥ 0`. -/
theorem not_energy_exp_decay_of_not_stableOrUncoupled (p : DoublePorousParams)
    (h : ¬ (p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled)) :
    ¬ ∃ C xi : ℝ, 0 < C ∧ 0 < xi ∧ ∀ (U₀ : EnergyState p) (t : ℝ), 0 ≤ t →
      energy p
        (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀).toProd) ≤
          C * energy p U₀.toProd * Real.exp (-xi * t) := by
  rintro ⟨C, xi, hC, hxi, hdec⟩
  apply not_isUniformlyExponentiallyStable_of_not_stableOrUncoupled p h
  let M : ℝ := max (Real.sqrt C) 1
  have hM : 1 ≤ M := le_max_right _ _
  have hC_le : C ≤ M ^ 2 := by
    calc C = Real.sqrt C ^ 2 := (Real.sq_sqrt hC.le).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg C) (le_max_left _ _) 2
  have hb : ∀ t : ℝ, 0 ≤ t →
      ‖(doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t‖ ≤
        M * Real.exp (-(xi / 2) * t) := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U₀ ↦ ?_
    have hE := hdec U₀ t ht
    have hsq : ‖(doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀‖ ^ 2 ≤
        (M * Real.exp (-(xi / 2) * t) * ‖U₀‖) ^ 2 := by
      have hU := EnergyState.norm_sq_eq p U₀
      have hUt := EnergyState.norm_sq_eq p
        ((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀)
      have hexp : Real.exp (-xi * t) = Real.exp (-(xi / 2) * t) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hmul : C * ‖U₀‖ ^ 2 * Real.exp (-xi * t) ≤
          M ^ 2 * ‖U₀‖ ^ 2 * Real.exp (-(xi / 2) * t) ^ 2 := by
        rw [← hexp]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)) (Real.exp_pos _).le
      have hring : M ^ 2 * ‖U₀‖ ^ 2 * Real.exp (-(xi / 2) * t) ^ 2 =
          (M * Real.exp (-(xi / 2) * t) * ‖U₀‖) ^ 2 := by ring
      let Ut := (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀
      calc ‖Ut‖ ^ 2
          = 2 * energy p Ut.toProd := hUt
        _ ≤ 2 * (C * energy p U₀.toProd * Real.exp (-xi * t)) :=
            mul_le_mul_of_nonneg_left hE two_pos.le
        _ = C * (2 * energy p U₀.toProd) * Real.exp (-xi * t) := by ring
        _ = C * ‖U₀‖ ^ 2 * Real.exp (-xi * t) := by rw [← hU]
        _ ≤ M ^ 2 * ‖U₀‖ ^ 2 * Real.exp (-(xi / 2) * t) ^ 2 := hmul
        _ = (M * Real.exp (-(xi / 2) * t) * ‖U₀‖) ^ 2 := hring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff]
  exact ⟨xi / 2, half_pos hxi, M,
    TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hM hb⟩

/-- **Theorem 3 (`\label{THG}`, verbatim regime `β ≠ 0`)**: whenever `p.beta ≠ 0` and
`¬ p.IsStableRegime`, `doublePorousSemigroup p` is not uniformly exponentially stable. -/
theorem not_isUniformlyExponentiallyStable_of_not_isStableRegime_of_beta_ne_zero
    (p : DoublePorousParams) (hbeta : p.beta ≠ 0) (h : ¬ p.IsStableRegime) :
    ¬ (doublePorousSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  apply not_isUniformlyExponentiallyStable_of_not_stableOrUncoupled p
  rintro (hs | hu)
  · exact h hs
  · exact hbeta (p.isEqualWaveSpeedUncoupled_iff.mp hu).1

/-- **Theorem 3 (`\label{THG}`, energy-decay negation for `β ≠ 0`)**: whenever `p.beta ≠ 0` and
`¬ p.IsStableRegime`, uniform exponential decay of `E(S(t) U₀)` fails. -/
theorem not_energy_exp_decay_of_not_isStableRegime_of_beta_ne_zero
    (p : DoublePorousParams) (hbeta : p.beta ≠ 0) (h : ¬ p.IsStableRegime) :
    ¬ ∃ C xi : ℝ, 0 < C ∧ 0 < xi ∧ ∀ (U₀ : EnergyState p) (t : ℝ), 0 ≤ t →
      energy p
        (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀).toProd) ≤
          C * energy p U₀.toProd * Real.exp (-xi * t) := by
  apply not_energy_exp_decay_of_not_stableOrUncoupled p
  rintro (hs | hu)
  · exact h hs
  · exact hbeta (p.isEqualWaveSpeedUncoupled_iff.mp hu).1

/-- **Theorems 2–3 combined for `β ≠ 0`**: when `p.beta ≠ 0`, `doublePorousSemigroup p` is
uniformly exponentially stable if and only if `p.IsStableRegime` (`χ₀ = 0 ∧ χ₁ ≠ 0`). -/
theorem isUniformlyExponentiallyStable_iff_isStableRegime_of_beta_ne_zero
    (p : DoublePorousParams) (hbeta : p.beta ≠ 0) :
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      p.IsStableRegime := by
  rw [isUniformlyExponentiallyStable_iff_stableOrUncoupled]
  refine ⟨?_, Or.inl⟩
  rintro (hs | hu)
  · exact hs
  · exact False.elim (hbeta (p.isEqualWaveSpeedUncoupled_iff.mp hu).1)

/-- **Case 1 Erratum Counterexample to Literal Theorem 3 at `β = 0`**:
`DoublePorousParams.equalWaveSpeedWitness` violates `IsStableRegime` (`χ₀ = χ₁ = 0`), yet
`doublePorousSemigroup DoublePorousParams.equalWaveSpeedWitness` is uniformly exponentially
stable. -/
theorem equalWaveSpeedWitness_not_isStableRegime_and_stable :
    ¬ DoublePorousParams.equalWaveSpeedWitness.IsStableRegime ∧
      TauCeti.Semigroups.StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
        (doublePorousSemigroup
          DoublePorousParams.equalWaveSpeedWitness).toStronglyContinuousSemigroup := by
  have hprop := DoublePorousParams.equalWaveSpeedWitness_properties
  refine ⟨fun hs ↦ ?_,
    doublePorousSemigroup_isUniformlyExponentiallyStable_of_stableOrUncoupled _ (Or.inr hprop.1)⟩
  exact (DoublePorousParams.equalWaveSpeedWitness.isStableRegime_iff.mp hs).2 hprop.2.2

/-- Concrete non-degenerate parameter set with `0 < β` (`ρ = κ₁ = κ₂ = β = b = τ₁ = τ₄ = 1`,
`μ = 3`, `α = γ = α₁ = α₂ = 2`, `α₃ = τ₂ = τ₃ = 0`, `d = -1`), demonstrating that the literal
wave-speed ratio condition in Remark 3 is satisfied with `(σ, ω) = (1, 1)` while
`χ₀ = χ₁ = 0` (`¬ IsStableRegime`). -/
def remarkHPrimeCounterexample : DoublePorousParams where
  rho := 1
  kappa1 := 1
  kappa2 := 1
  mu := 3
  alpha := 2
  beta := 1
  gamma := 2
  alpha1 := 2
  alpha2 := 2
  alpha3 := 0
  b := 1
  d := -1
  tau1 := 1
  tau2 := 0
  tau3 := 0
  tau4 := 1
  rho_pos := by norm_num
  kappa1_pos := by norm_num
  kappa2_pos := by norm_num
  mu_pos := by norm_num
  alpha_pos := by norm_num
  gamma_pos := by norm_num
  alpha1_pos := by norm_num
  alpha2_pos := by norm_num
  minor_alpha1_mu := by norm_num
  minor_schur_pos := by norm_num
  minor_alpha_gamma := by norm_num
  coupling_ne_zero := Or.inl one_ne_zero
  tau1_pos := by norm_num
  damping_det_pos := by norm_num

/-- Explicit parameter values of `remarkHPrimeCounterexample`. -/
theorem remarkHPrimeCounterexample_fields :
    remarkHPrimeCounterexample.rho = 1 ∧ remarkHPrimeCounterexample.kappa1 = 1 ∧
      remarkHPrimeCounterexample.kappa2 = 1 ∧ remarkHPrimeCounterexample.mu = 3 ∧
      remarkHPrimeCounterexample.alpha = 2 ∧ remarkHPrimeCounterexample.beta = 1 ∧
      remarkHPrimeCounterexample.gamma = 2 ∧ remarkHPrimeCounterexample.alpha1 = 2 ∧
      remarkHPrimeCounterexample.alpha2 = 2 ∧ remarkHPrimeCounterexample.alpha3 = 0 ∧
      remarkHPrimeCounterexample.b = 1 ∧ remarkHPrimeCounterexample.d = -1 ∧
      remarkHPrimeCounterexample.tau1 = 1 ∧ remarkHPrimeCounterexample.tau2 = 0 ∧
      remarkHPrimeCounterexample.tau3 = 0 ∧ remarkHPrimeCounterexample.tau4 = 1 := by
  simp [remarkHPrimeCounterexample]

private lemma remarkHPrimeCounterexample_not_stableOrUncoupled :
    ¬ (remarkHPrimeCounterexample.IsStableRegime ∨
      remarkHPrimeCounterexample.IsEqualWaveSpeedUncoupled) := by
  rw [remarkHPrimeCounterexample.isStableRegime_or_equalWaveSpeed_iff_exists_multipliers]
  rintro ⟨sigma, omega, hlin, hm1, hm2⟩
  dsimp only [remarkHPrimeCounterexample] at hlin hm1 hm2
  norm_num at hm1
  apply hlin
  linarith

/-- **Case 1 Erratum Counterexample to Literal Remark 3 for `0 < β`**:
`remarkHPrimeCounterexample` has `0 < β`, violates `IsStableRegime` (`χ₀ = χ₁ = 0`), yet
admits nonzero `σ = 1, ω = 1` satisfying `μ/ρ = (σ α + ω β)/(σ κ₁) = (σ β + ω γ)/(ω κ₂)`. -/
theorem not_remark_H'_literal_of_beta_pos :
    0 < remarkHPrimeCounterexample.beta ∧
      ¬ remarkHPrimeCounterexample.IsStableRegime ∧
      ∃ sigma omega : ℝ, sigma ≠ 0 ∧ omega ≠ 0 ∧
        remarkHPrimeCounterexample.mu / remarkHPrimeCounterexample.rho =
          (sigma * remarkHPrimeCounterexample.alpha +
            omega * remarkHPrimeCounterexample.beta) /
            (sigma * remarkHPrimeCounterexample.kappa1) ∧
        remarkHPrimeCounterexample.mu / remarkHPrimeCounterexample.rho =
          (sigma * remarkHPrimeCounterexample.beta +
            omega * remarkHPrimeCounterexample.gamma) /
            (omega * remarkHPrimeCounterexample.kappa2) := by
  refine ⟨by norm_num [remarkHPrimeCounterexample],
    fun h ↦ remarkHPrimeCounterexample_not_stableOrUncoupled (Or.inl h),
    1, 1, one_ne_zero, one_ne_zero, ?_, ?_⟩
  · norm_num [remarkHPrimeCounterexample]
  · norm_num [remarkHPrimeCounterexample]

/-- **Case 1 Erratum Counterexample to Literal Remark 3 at `β = 0`**:
`DoublePorousParams.equalWaveSpeedWitness` has `β = 0` and satisfies `μ/ρ = α/κ₁ ∧ b ≠ 0`
(the literal `\label{H'}` branch at `β = 0`), yet `χ₀ = χ₁ = 0` (`¬ IsStableRegime`). -/
theorem not_remark_H'_literal_beta_zero :
    DoublePorousParams.equalWaveSpeedWitness.beta = 0 ∧
      ((DoublePorousParams.equalWaveSpeedWitness.mu /
          DoublePorousParams.equalWaveSpeedWitness.rho =
          DoublePorousParams.equalWaveSpeedWitness.alpha /
            DoublePorousParams.equalWaveSpeedWitness.kappa1 ∧
          DoublePorousParams.equalWaveSpeedWitness.b ≠ 0) ∨
        (DoublePorousParams.equalWaveSpeedWitness.mu /
            DoublePorousParams.equalWaveSpeedWitness.rho =
            DoublePorousParams.equalWaveSpeedWitness.gamma /
              DoublePorousParams.equalWaveSpeedWitness.kappa2 ∧
          DoublePorousParams.equalWaveSpeedWitness.d ≠ 0)) ∧
      ¬ DoublePorousParams.equalWaveSpeedWitness.IsStableRegime := by
  obtain ⟨hrho, hk1, _, hmu, hal, hb, _, _, _, _, hbc, _, _, _, _, _⟩ :=
    DoublePorousParams.equalWaveSpeedWitness_fields
  have hprop := DoublePorousParams.equalWaveSpeedWitness_properties
  refine ⟨hb, Or.inl ⟨?_, ?_⟩, fun hs ↦ ?_⟩
  · rw [hmu, hrho, hal, hk1]
  · rw [hbc]; exact one_ne_zero
  · exact (DoublePorousParams.equalWaveSpeedWitness.isStableRegime_iff.mp hs).2 hprop.2.2

/-- Moreover, `remarkHPrimeCounterexample` lacks uniform exponential stability (consistent with
`b σ + d ω = 0` for `(σ, ω) = (1, 1)`). -/
theorem not_isUniformlyExponentiallyStable_remarkHPrimeCounterexample :
    ¬ (doublePorousSemigroup
        remarkHPrimeCounterexample).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable
      :=
  not_isUniformlyExponentiallyStable_of_not_stableOrUncoupled remarkHPrimeCounterexample
    remarkHPrimeCounterexample_not_stableOrUncoupled

end Papers.arxiv_2307_12690

end
