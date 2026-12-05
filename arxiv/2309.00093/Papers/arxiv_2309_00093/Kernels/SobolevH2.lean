module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00093.Kernels.SobolevH1

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volterra Integral Operators in $H^2(0, 1)$ and Second-Order Integration by Parts

This module lifts smooth lower- and upper-triangular Volterra operators to $H^2(0, 1)$ and proves
second-order Volterra integration by parts together with exact boundary-derivative and
second-derivative formulas under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_00093.integral_mul_iteratedGradient_H2`,
  `integral_mul_iteratedGradient_H2_zero_right`, `integral_mul_iteratedGradient_H2_left_one`
* `Papers.arxiv_2309_00093.lowerVolterraH2CLM`, `upperVolterraH2CLM`,
  `iteratedGradient_lowerVolterraH2CLM_ae`, `iteratedGradient_upperVolterraH2CLM_ae`
* `Papers.arxiv_2309_00093.backsteppingEquivH2`, `observerBacksteppingEquivH2`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  second-derivative and integration-by-parts identities `\eqref{23}`, `\eqref{24}`,
  `\eqref{equation64}`, `\eqref{equation65}`, `\eqref{equation66}`, `\eqref{2newlabel29}`, and
  `\eqref{2newlabel30}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Real Topology

namespace Papers.arxiv_2309_00093

private abbrev unitIoo : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

private abbrev volIoo : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureVolIooSobH2 : IsFiniteMeasure volIoo := ⟨by simp⟩

private instance instIsFiniteMeasureOpensIooSobH2 :
    IsFiniteMeasure (volume.restrict (unitIoo : Set ℝ)) := ⟨by simp⟩

private theorem ae_imp_Ioo {P : ℝ → Prop} (h : ∀ᵐ x ∂volIoo, P x) :
    ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → P x :=
  (ae_restrict_iff' measurableSet_Ioo).1 h

/-! ### Section 6C: Second-order Volterra integration by parts and $H^2(0, 1)$ operators -/

section H2Volterra

/-- Second-order Volterra integration by parts for a $C^\infty$ scalar test function $\varphi$
against $w \in H^2(0, 1)$ over $[a, b] \subseteq [0, 1]$:
$\int_a^b \varphi(y)\,w''(y)\,dy = \varphi(b)\,w'(b) - \varphi(a)\,w'(a) -
\varphi'(b)\,w(b) + \varphi'(a)\,w(a) + \int_a^b \varphi''(y)\,w(y)\,dy$. -/
theorem integral_mul_iteratedGradient_H2 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ∫ y in a..b, φ y * TauCeti.Wkp.iteratedGradient 1 w y 1 =
      φ b * TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w ⟨b, hb⟩ -
        φ a * TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w ⟨a, ha⟩ -
        deriv φ b *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w) ⟨b, hb⟩ +
        deriv φ a *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w) ⟨a, ha⟩ +
        ∫ y in a..b, deriv (deriv φ) y * TauCeti.Wkp.value 2 w y := by
  let w₀ : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
      (projIcc 0 1 zero_le_one y)
  let w₁ : ℝ → ℝ := fun y ↦
    TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w (projIcc 0 1 zero_le_one y)
  have hsub_uIcc : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.1 hb.2
  have hw₀_ac : AbsolutelyContinuousOnInterval w₀ a b :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 w)).mono hsub_uIcc
  have hw₁_ac : AbsolutelyContinuousOnInterval w₁ a b := by
    have h := (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.derivW1pL 0 1 2 w)).mono hsub_uIcc
    exact h.congr fun y _ ↦ by dsimp [w₁]; rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
  have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
    (hφ.contDiffOn.of_le (by simp)).absolutelyContinuousOnInterval
  have hdφ_ac : AbsolutelyContinuousOnInterval (deriv φ) a b :=
    ((ContDiff.deriv' (n := ∞) hφ).contDiffOn.of_le (by simp)).absolutelyContinuousOnInterval
  have hw₀_der : ∀ᵐ y ∂volume, y ∈ Ι a b → HasDerivAt w₀ (w₁ y) y := by
    have hae := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 w)
    have hgrad := ae_imp_Ioo
      (TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one w)
    filter_upwards [hae, hgrad, volume.ae_ne 1] with y hy_der hy_grad hy1 hyI
    rw [uIoc_of_le hab] at hyI
    have hy01 : y ∈ Ι (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one]; exact ⟨ha.1.trans_lt hyI.1, hyI.2.trans hb.2⟩
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hyI.1, lt_of_le_of_ne (hyI.2.trans hb.2) hy1⟩
    have hg : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y = w₁ y := by
      rw [TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero]
      exact hy_grad hyIoo
    exact (hy_der hy01).congr_deriv hg
  have hw₁_der : ∀ᵐ y ∂volume, y ∈ Ι a b →
      HasDerivAt w₁ (TauCeti.Wkp.iteratedGradient 1 w y 1) y := by
    have hae := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.derivW1pL 0 1 2 w)
    have hgrad := ae_imp_Ioo (TauCeti.Wkp.gradient_derivW1pL_ae w)
    filter_upwards [hae, hgrad, volume.ae_ne 1] with y hy_der hy_grad hy1 hyI
    rw [uIoc_of_le hab] at hyI
    have hy01 : y ∈ Ι (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one]; exact ⟨ha.1.trans_lt hyI.1, hyI.2.trans hb.2⟩
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hyI.1, lt_of_le_of_ne (hyI.2.trans hb.2) hy1⟩
    have hd := (hy_der hy01).congr_deriv (hy_grad hyIoo)
    have hcongr : (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.derivW1pL 0 1 2 w) (projIcc 0 1 zero_le_one t)) = w₁ := by
      ext t; dsimp [w₁]; rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
    rwa [hcongr] at hd
  have hφ_der : ∀ᵐ y ∂volume, y ∈ Ι a b → HasDerivAt φ (deriv φ y) y :=
    Eventually.of_forall fun y _ ↦ (hφ.differentiable (by simp) y).hasDerivAt
  have hdφ_der : ∀ᵐ y ∂volume, y ∈ Ι a b → HasDerivAt (deriv φ) (deriv (deriv φ) y) y :=
    Eventually.of_forall fun y _ ↦
      ((ContDiff.deriv' (n := ∞) hφ).differentiable (by simp) y).hasDerivAt
  have hibp₁ := hφ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hw₁_ac hφ_der hw₁_der
  have hibp₂ := hdφ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hw₀_ac hdφ_der hw₀_der
  have hint_w : ∫ y in a..b, deriv (deriv φ) y * w₀ y =
      ∫ y in a..b, deriv (deriv φ) y * TauCeti.Wkp.value 2 w y := by
    refine intervalIntegral.integral_congr_ae ?_
    have hw_ae : (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volIoo] w₀ := by
      rw [← TauCeti.Wkp.value_firstOrder 1 w]
      exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
    filter_upwards [ae_imp_Ioo hw_ae, volume.ae_ne 1] with y hy hy1 hyI
    rw [uIoc_of_le hab] at hyI
    rw [hy ⟨ha.1.trans_lt hyI.1, lt_of_le_of_ne (hyI.2.trans hb.2) hy1⟩]
  have hw₁_a : w₁ a = TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w ⟨a, ha⟩ := by
    dsimp [w₁]; rw [projIcc_of_mem zero_le_one ha]
  have hw₁_b : w₁ b = TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w ⟨b, hb⟩ := by
    dsimp [w₁]; rw [projIcc_of_mem zero_le_one hb]
  have hw₀_a : w₀ a =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w) ⟨a, ha⟩ := by
    dsimp [w₀]; rw [projIcc_of_mem zero_le_one ha]
  have hw₀_b : w₀ b =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w) ⟨b, hb⟩ := by
    dsimp [w₀]; rw [projIcc_of_mem zero_le_one hb]
  rw [hibp₁, hibp₂, hint_w, hw₁_a, hw₁_b, hw₀_a, hw₀_b]
  ring

/-- Second-order Volterra integration by parts for a smooth kernel slice $y \mapsto K(x, y)$
over $[0, x]$ ($x \in [0, 1]$). -/
theorem integral_mul_iteratedGradient_H2_zero_right {K : ℝ → ℝ → ℝ}
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..x, K x y * TauCeti.Wkp.iteratedGradient 1 w y 1 =
      K x x * TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w ⟨x, hx⟩ -
        K x 0 * TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w
          ⟨0, left_mem_Icc.2 zero_le_one⟩ -
        pderivY K x x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w) ⟨x, hx⟩ +
        pderivY K x 0 *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
            ⟨0, left_mem_Icc.2 zero_le_one⟩ +
        ∫ y in (0 : ℝ)..x, pderivYY K x y * TauCeti.Wkp.value 2 w y := by
  have hslice : ContDiff ℝ ∞ (fun y : ℝ ↦ K x y) := hK.comp (contDiff_const.prodMk contDiff_id)
  have hibp := integral_mul_iteratedGradient_H2 hslice w (left_mem_Icc.2 zero_le_one) hx hx.1
  have hd1 : ∀ y : ℝ, deriv (fun t ↦ K x t) y = pderivY K x y := fun y ↦
    (hasDerivAt_snd_pderivY isOpen_univ (by simp) hK.contDiffOn (mem_univ (x, y))).deriv
  have hd2 : ∀ y : ℝ, deriv (deriv (fun t ↦ K x t)) y = pderivYY K x y := fun y ↦ by
    rw [show deriv (fun t ↦ K x t) = fun t ↦ pderivY K x t from funext hd1, pderivYY_def]
  simp only [hd1, hd2] at hibp
  exact hibp

/-- Second-order Volterra integration by parts for a smooth kernel slice $y \mapsto K(x, y)$
over $[x, 1]$ ($x \in [0, 1]$). -/
theorem integral_mul_iteratedGradient_H2_left_one {K : ℝ → ℝ → ℝ}
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in x..1, K x y * TauCeti.Wkp.iteratedGradient 1 w y 1 =
      K x 1 * TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w
          ⟨1, right_mem_Icc.2 zero_le_one⟩ -
        K x x * TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w ⟨x, hx⟩ -
        pderivY K x 1 *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
            ⟨1, right_mem_Icc.2 zero_le_one⟩ +
        pderivY K x x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w) ⟨x, hx⟩ +
        ∫ y in x..1, pderivYY K x y * TauCeti.Wkp.value 2 w y := by
  have hslice : ContDiff ℝ ∞ (fun y : ℝ ↦ K x y) := hK.comp (contDiff_const.prodMk contDiff_id)
  have hibp := integral_mul_iteratedGradient_H2 hslice w hx (right_mem_Icc.2 zero_le_one) hx.2
  have hd1 : ∀ y : ℝ, deriv (fun t ↦ K x t) y = pderivY K x y := fun y ↦
    (hasDerivAt_snd_pderivY isOpen_univ (by simp) hK.contDiffOn (mem_univ (x, y))).deriv
  have hd2 : ∀ y : ℝ, deriv (deriv (fun t ↦ K x t)) y = pderivYY K x y := fun y ↦ by
    rw [show deriv (fun t ↦ K x t) = fun t ↦ pderivY K x t from funext hd1, pderivYY_def]
  simp only [hd1, hd2] at hibp
  exact hibp

private lemma contDiff_pderivXX {K : ℝ → ℝ → ℝ} (hK : ContDiff ℝ ∞ (Function.uncurry K)) :
    ContDiff ℝ ∞ (Function.uncurry (pderivXX K)) := by
  change ContDiff ℝ ∞ (Function.uncurry (pderivX (pderivX K)))
  exact contDiff_pderivX (contDiff_pderivX hK)

private lemma continuousOn_diag {K : ℝ → ℝ → ℝ} (hK : ContDiff ℝ ∞ (Function.uncurry K)) :
    ContinuousOn (fun x ↦ K x x) (Icc (0 : ℝ) 1) :=
  (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn

private lemma continuousOn_mixDiag {K : ℝ → ℝ → ℝ} (hK : ContDiff ℝ ∞ (Function.uncurry K)) :
    ContinuousOn (fun x ↦ 2 * pderivX K x x + pderivY K x x) (Icc (0 : ℝ) 1) :=
  ((((contDiff_pderivX hK).continuous.const_mul 2).add (contDiff_pderivY hK).continuous).comp
    (continuous_id.prodMk continuous_id)).continuousOn

private def lowerVolterraH1Wkp (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1 :=
  lowerVolterraH1CLM K hK (TauCeti.Wkp.firstOrder 1 w)

private theorem lowerVolterraH1Wkp_eq (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    (lowerVolterraH1Wkp K hK w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) =
      lowerVolterraH1CLM K hK (TauCeti.Wkp.firstOrder 1 w) := rfl

private def lowerVolterraH2Deriv (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    Lp (ℝ →L[ℝ] ℝ) 2 volIoo :=
  let T_diag := diagMulCLM (fun x ↦ K x x) (continuousOn_diag hK)
  let T_mix := diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x) (continuousOn_mixDiag hK) +
    lowerVolterraCLM (pderivXX K) (contDiff_pderivXX hK).continuous
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  smulOne.compLpL 2 volIoo
    (T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)) + T_mix (TauCeti.Wkp.value 2 w))

private theorem lowerVolterraH2_weak (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (TauCeti.Wkp.iteratedGradient 0 (lowerVolterraH1Wkp K hK w))
      (lowerVolterraH2Deriv K hK w) := by
  let T_diag := diagMulCLM (fun x ↦ K x x) (continuousOn_diag hK)
  let D_mix := diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x) (continuousOn_mixDiag hK)
  let V_xx := lowerVolterraCLM (pderivXX K) (contDiff_pderivXX hK).continuous
  let T_mix := D_mix + V_xx
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let D_scalar :=
    T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)) + T_mix (TauCeti.Wkp.value 2 w)
  rw [TauCeti.Wkp.iteratedGradient_zero, lowerVolterraH1Wkp_eq]
  let wRep : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
      (projIcc 0 1 zero_le_one y)
  let wDerivRep : ℝ → ℝ := fun y ↦
    TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w (projIcc 0 1 zero_le_one y)
  have hwRep_cont : Continuous wRep :=
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 w)).continuous.comp continuous_projIcc
  have hwDerivRep_cont : Continuous wDerivRep :=
    (TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w).continuous.comp continuous_projIcc
  have hwRep_ae : wRep =ᵐ[volIoo] (TauCeti.Wkp.value 2 w : ℝ → ℝ) := by
    rw [← TauCeti.Wkp.value_firstOrder 1 w]
    exact (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 w)).symm
  have hwDerivRep_ae : wDerivRep =ᵐ[volIoo]
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) : ℝ → ℝ) := by
    rw [TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero]
    exact (TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one w).symm
  let g₁ : ℝ → ℝ := fun x ↦ K x x * wRep x + ∫ y in (0 : ℝ)..x, pderivX K x y * wRep y
  let g₂ : ℝ → ℝ := fun x ↦
    K x x * wDerivRep x + (2 * pderivX K x x + pderivY K x x) * wRep x +
      ∫ y in (0 : ℝ)..x, pderivXX K x y * wRep y
  have hg₁_cont : Continuous g₁ :=
    ((hK.continuous.comp (continuous_id.prodMk continuous_id)).mul hwRep_cont).add
      (continuous_lowerVolterra_of_continuous (pderivX K) (contDiff_pderivX hK).continuous
        hwRep_cont)
  have hg₂_cont : Continuous g₂ :=
    (((hK.continuous.comp (continuous_id.prodMk continuous_id)).mul hwDerivRep_cont).add
      (((((contDiff_pderivX hK).continuous.const_mul 2).add
        (contDiff_pderivY hK).continuous).comp (continuous_id.prodMk continuous_id)).mul
        hwRep_cont)).add
      (continuous_lowerVolterra_of_continuous (pderivXX K) (contDiff_pderivXX hK).continuous
        hwRep_cont)
  have hg₁_ae : g₁ =ᵐ[volIoo]
      (TauCeti.W1p.gradient (lowerVolterraH1CLM K hK (TauCeti.Wkp.firstOrder 1 w)) : ℝ → ℝ) := by
    filter_upwards [gradient_lowerVolterraH1CLM_ae K hK (TauCeti.Wkp.firstOrder 1 w),
      hwRep_ae, ae_restrict_mem measurableSet_Ioo] with x hgrad hxw hxI
    rw [hgrad, TauCeti.Wkp.value_firstOrder 1 w, ← hxw]; dsimp [g₁]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo hwRep_ae] with y hy hyI
    rw [uIoc_of_le hxI.1.le] at hyI
    rw [hy ⟨hyI.1, hyI.2.trans_lt hxI.2⟩]
  have hg₂_ae : g₂ =ᵐ[volIoo] (D_scalar : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_add
        (T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)))
        (T_mix (TauCeti.Wkp.value 2 w)),
      coeFn_diagMulCLM (fun x ↦ K x x) (continuousOn_diag hK)
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)),
      Lp.coeFn_add (D_mix (TauCeti.Wkp.value 2 w)) (V_xx (TauCeti.Wkp.value 2 w)),
      coeFn_diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x) (continuousOn_mixDiag hK)
        (TauCeti.Wkp.value 2 w),
      coeFn_lowerVolterraCLM (contDiff_pderivXX hK).continuous (TauCeti.Wkp.value 2 w),
      hwRep_ae, hwDerivRep_ae, ae_restrict_mem measurableSet_Ioo]
      with x hadd1 hdiag1 hadd2 hdiag2 hvolt hxw hxw' hxI
    dsimp only [D_scalar, T_diag, T_mix, D_mix, V_xx] at hadd1 hdiag1 hadd2 hdiag2 hvolt ⊢
    rw [hadd1, Pi.add_apply, hdiag1, add_apply, hadd2, Pi.add_apply, hdiag2, hvolt]
    dsimp [g₂]; rw [← hxw, ← hxw']
    have hint : ∫ y in (0 : ℝ)..x, pderivXX K x y * wRep y =
        ∫ y in (0 : ℝ)..x, pderivXX K x y * (TauCeti.Wkp.value 2 w : ℝ → ℝ) y := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_imp_Ioo hwRep_ae] with y hy hyI
      rw [uIoc_of_le hxI.1.le] at hyI
      rw [hy ⟨hyI.1, hyI.2.trans_lt hxI.2⟩]
    rw [hint]; ring
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g₁ (g₂ x) x := fun x hx ↦ by
    have hwRep_der : HasDerivAt wRep (wDerivRep x) x := by
      simpa [wRep, wDerivRep, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)] using
        TauCeti.Wkp.hasDerivAt_intervalRepresentativeL zero_lt_one w hx
    have h1 : HasDerivAt (fun s ↦ K s s * wRep s)
        ((pderivX K x x + pderivY K x x) * wRep x + K x x * wDerivRep x) x :=
      (hasDerivAt_diag_kernel hK x).mul hwRep_der
    have h2 : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..s, pderivX K s y * wRep y)
        (pderivX K x x * wRep x + ∫ y in (0 : ℝ)..x, pderivXX K x y * wRep y) x := by
      simpa [pderivXX_def, pderivX_def] using
        hasDerivAt_volterraKernel_integral (contDiff_pderivX hK) hwRep_cont 0 x
    exact (h1.add h2).congr_deriv (by dsimp [g₂]; ring)
  have hD_ae : (lowerVolterraH2Deriv K hK w : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[volIoo]
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g₂ x) := by
    change (smulOne.compLpL 2 volIoo D_scalar : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[volIoo] _
    filter_upwards [smulOne.coeFn_compLpL (μ := volIoo) (p := 2) D_scalar, hg₂_ae]
      with x hx1 hx2
    rw [hx1, ← hx2]; rfl
  refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hsmul := (hasWeakLineDerivOn_Ioo_of_hasDerivAt hg₁_cont hg₂_cont hd).smul_direction v
  simp only [smul_eq_mul, mul_one] at hsmul
  refine (hsmul.congr_ae hg₁_ae).congr_ae_deriv ?_
  filter_upwards [hD_ae] with x hx
  rw [hx]
  simp [Pi.smul_apply, smul_eq_mul]

/-- Lower Volterra bounded linear operator on $H^2(0, 1)$, sending
$w \mapsto (x \mapsto \int_0^x K(x, y)\,w(y)\,dy)$. -/
def lowerVolterraH2CLM (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K)) :
    TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 →L[ℝ]
      TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        TauCeti.Wkp.mk 0 (lowerVolterraH1Wkp K hK w)
          (lowerVolterraH2Deriv K hK w) (lowerVolterraH2_weak K hK w)
      map_add' := fun u v ↦ by
        apply TauCeti.Wkp.ext 2
        conv_lhs =>
          rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one, lowerVolterraH1Wkp_eq,
            value_lowerVolterraH1CLM, TauCeti.Wkp.value_firstOrder 1,
            ← TauCeti.Wkp.valueL_apply 2, map_add, TauCeti.Wkp.valueL_apply 2,
            TauCeti.Wkp.valueL_apply 2, map_add]
        conv_rhs =>
          rw [← TauCeti.Wkp.valueL_apply 2, map_add, TauCeti.Wkp.valueL_apply 2,
            TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.value_mk, TauCeti.Wkp.value_mk,
            TauCeti.Wkp.value_one, TauCeti.Wkp.value_one, lowerVolterraH1Wkp_eq,
            lowerVolterraH1Wkp_eq, value_lowerVolterraH1CLM, value_lowerVolterraH1CLM,
            TauCeti.Wkp.value_firstOrder 1, TauCeti.Wkp.value_firstOrder 1]
      map_smul' := fun r u ↦ by
        apply TauCeti.Wkp.ext 2
        rw [RingHom.id_apply]
        conv_lhs =>
          rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one, lowerVolterraH1Wkp_eq,
            value_lowerVolterraH1CLM, TauCeti.Wkp.value_firstOrder 1,
            ← TauCeti.Wkp.valueL_apply 2, map_smul, TauCeti.Wkp.valueL_apply 2, map_smul]
        conv_rhs =>
          rw [← TauCeti.Wkp.valueL_apply 2, map_smul, TauCeti.Wkp.valueL_apply 2,
            TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one, lowerVolterraH1Wkp_eq,
            value_lowerVolterraH1CLM, TauCeti.Wkp.value_firstOrder 1] }
    (‖lowerVolterraH1CLM K hK‖ +
      ‖(ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).compLpL 2 volIoo‖ *
        (‖diagMulCLM (fun x ↦ K x x)
            (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn‖ +
          ‖diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x)
              ((((contDiff_pderivX hK).continuous.const_mul 2).add
                (contDiff_pderivY hK).continuous).comp
                (continuous_id.prodMk continuous_id)).continuousOn +
            lowerVolterraCLM (pderivXX K)
              (contDiff_pderivX (contDiff_pderivX hK)).continuous‖))
    fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let hKxx : ContDiff ℝ ∞ (Function.uncurry (pderivXX K)) := by
        change ContDiff ℝ ∞ (Function.uncurry (pderivX (pderivX K)))
        exact contDiff_pderivX (contDiff_pderivX hK)
      let T_diag := diagMulCLM (fun x ↦ K x x)
        (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
      let T_mix := diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x)
          ((((contDiff_pderivX hK).continuous.const_mul 2).add
            (contDiff_pderivY hK).continuous).comp
            (continuous_id.prodMk continuous_id)).continuousOn +
        lowerVolterraCLM (pderivXX K) hKxx.continuous
      let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
      have hfo : TauCeti.Wkp.firstOrder 1 w = TauCeti.Wkp.lowerOrder 1 w := by
        rw [TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero]
      have h1 : ‖lowerVolterraH1Wkp K hK w‖ ≤ ‖lowerVolterraH1CLM K hK‖ * ‖w‖ := by
        change ‖lowerVolterraH1CLM K hK (TauCeti.Wkp.firstOrder 1 w)‖ ≤ _
        rw [hfo]
        exact ((lowerVolterraH1CLM K hK).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_lowerOrder_le 1 w) (norm_nonneg _))
      have hDs : ‖T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)) +
            T_mix (TauCeti.Wkp.value 2 w)‖ ≤ (‖T_diag‖ + ‖T_mix‖) * ‖w‖ := by
        have hgrad : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)‖ ≤ ‖w‖ := by
          rw [hfo]
          exact (TauCeti.W1p.norm_gradient_le _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 w)
        have ha : ‖T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))‖ ≤ ‖T_diag‖ * ‖w‖ :=
          (T_diag.le_opNorm _).trans (mul_le_mul_of_nonneg_left hgrad (norm_nonneg _))
        have hb : ‖T_mix (TauCeti.Wkp.value 2 w)‖ ≤ ‖T_mix‖ * ‖w‖ :=
          (T_mix.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_value_le 2 w) (norm_nonneg _))
        calc ‖T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)) +
                T_mix (TauCeti.Wkp.value 2 w)‖
            ≤ ‖T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))‖ +
                ‖T_mix (TauCeti.Wkp.value 2 w)‖ := norm_add_le _ _
          _ ≤ ‖T_diag‖ * ‖w‖ + ‖T_mix‖ * ‖w‖ := add_le_add ha hb
          _ = (‖T_diag‖ + ‖T_mix‖) * ‖w‖ := by ring
      have h2 : ‖lowerVolterraH2Deriv K hK w‖ ≤
          (‖smulOne.compLpL 2 volIoo‖ * (‖T_diag‖ + ‖T_mix‖)) * ‖w‖ := by
        change ‖smulOne.compLpL 2 volIoo _‖ ≤ _
        exact ((smulOne.compLpL 2 volIoo).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_left hDs (norm_nonneg _)).trans_eq (by ring))
      refine (TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1
        (TauCeti.Wkp.mk 0 (lowerVolterraH1Wkp K hK w) (lowerVolterraH2Deriv K hK w)
          (lowerVolterraH2_weak K hK w))).trans ?_
      rw [TauCeti.Wkp.lowerOrder_mk, TauCeti.Wkp.iteratedGradient_mk]
      linarith

/-- Lower-order first-derivative compatibility of `lowerVolterraH2CLM`. -/
theorem firstOrder_lowerVolterraH2CLM (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    TauCeti.Wkp.firstOrder 1 (lowerVolterraH2CLM K hK w) =
      lowerVolterraH1CLM K hK (TauCeti.Wkp.firstOrder 1 w) := by
  rw [TauCeti.Wkp.firstOrder_succ]
  dsimp only [lowerVolterraH2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.Wkp.lowerOrder_mk 0 _ _ _, lowerVolterraH1Wkp_eq]
  exact TauCeti.Wkp.firstOrder_zero _

/-- Value compatibility of `lowerVolterraH2CLM`. -/
theorem value_lowerVolterraH2CLM (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    TauCeti.Wkp.value 2 (lowerVolterraH2CLM K hK w) =
      lowerVolterraCLM K hK.continuous (TauCeti.Wkp.value 2 w) := by
  rw [← TauCeti.Wkp.value_firstOrder 1, firstOrder_lowerVolterraH2CLM,
    value_lowerVolterraH1CLM, TauCeti.Wkp.value_firstOrder 1]

/-- Second-derivative compatibility of `lowerVolterraH2CLM`. -/
theorem iteratedGradient_lowerVolterraH2CLM_ae (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (lowerVolterraH2CLM K hK w) x 1) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ K x x * TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) x +
        (2 * pderivX K x x + pderivY K x x) * TauCeti.Wkp.value 2 w x +
        ∫ y in (0 : ℝ)..x, pderivXX K x y * TauCeti.Wkp.value 2 w y := by
  let D_diag := diagMulCLM (fun x ↦ K x x) (continuousOn_diag hK)
  let D_mix := diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x) (continuousOn_mixDiag hK)
  let V_xx := lowerVolterraCLM (pderivXX K) (contDiff_pderivXX hK).continuous
  dsimp only [lowerVolterraH2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.Wkp.iteratedGradient_mk]
  dsimp only [lowerVolterraH2Deriv]
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  filter_upwards [smulOne.coeFn_compLpL (μ := volIoo) (p := 2) _,
    Lp.coeFn_add (D_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)))
      ((D_mix + V_xx) (TauCeti.Wkp.value 2 w)),
    coeFn_diagMulCLM (fun x ↦ K x x) (continuousOn_diag hK)
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)),
    Lp.coeFn_add (D_mix (TauCeti.Wkp.value 2 w)) (V_xx (TauCeti.Wkp.value 2 w)),
    coeFn_diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x) (continuousOn_mixDiag hK)
      (TauCeti.Wkp.value 2 w),
    coeFn_lowerVolterraCLM (contDiff_pderivXX hK).continuous (TauCeti.Wkp.value 2 w)]
    with x hsmul hadd1 hdiag1 hadd2 hdiag2 hvolt
  rw [hsmul]; dsimp only [smulOne]
  rw [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
  change (1 : ℝ) • _ = _
  rw [one_smul]
  dsimp only [D_diag, D_mix, V_xx] at hadd1 hdiag1 hadd2 hdiag2 hvolt ⊢
  rw [hadd1, Pi.add_apply, hdiag1, add_apply, hadd2, Pi.add_apply, hdiag2, hvolt]
  ring

/-- Pointwise first-derivative formula for `lowerVolterraH2CLM K hK w` on `[0, 1]`. -/
theorem derivIntervalRepresentativeL_lowerVolterraH2CLM (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one (lowerVolterraH2CLM K hK w) ⟨x, hx⟩ =
      K x x * TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w) ⟨x, hx⟩ +
        ∫ y in (0 : ℝ)..x, pderivX K x y *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
            (projIcc 0 1 zero_le_one y) := by
  let wRep : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
      (projIcc 0 1 zero_le_one y)
  have hwRep_cont : Continuous wRep :=
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 w)).continuous.comp continuous_projIcc
  let g' : ℝ → ℝ := fun s ↦ K s s * wRep s + ∫ y in (0 : ℝ)..s, pderivX K s y * wRep y
  have hg'_cont : ContinuousOn g' (Icc 0 1) :=
    (((hK.continuous.comp (continuous_id.prodMk continuous_id)).mul hwRep_cont).add
      (continuous_lowerVolterra_of_continuous (pderivX K) (contDiff_pderivX hK).continuous
        hwRep_cont)).continuousOn
  have hae : (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 1 2
      (lowerVolterraH2CLM K hK w)) : ℝ → ℝ) =ᵐ[volIoo] g' := by
    rw [TauCeti.Wkp.value_derivW1pL, ← TauCeti.Wkp.firstOrder_zero (TauCeti.Wkp.lowerOrder 1 _),
      ← TauCeti.Wkp.firstOrder_succ, firstOrder_lowerVolterraH2CLM]
    filter_upwards [gradient_lowerVolterraH1CLM_ae K hK (TauCeti.Wkp.firstOrder 1 w),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w),
      ae_restrict_mem measurableSet_Ioo] with s hs hsw hsI
    rw [hs, hsw]
    dsimp [g']; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 w))] with y hy hyI
    rw [uIoc_of_le hsI.1.le] at hyI
    rw [hy ⟨hyI.1, hyI.2.trans_lt hsI.2⟩]
  rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
  simpa [g', wRep, projIcc_of_mem zero_le_one hx] using
    TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
      (TauCeti.Wkp.derivW1pL 0 1 2 (lowerVolterraH2CLM K hK w)) hg'_cont hae hx

/-- Boundary derivative of `lowerVolterraH2CLM K hK w` at $x = 0$:
$(K w)_x(0) = K(0, 0)\,w(0)$. -/
theorem derivIntervalRepresentativeL_lowerVolterraH2CLM_zero (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one (lowerVolterraH2CLM K hK w)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      K 0 0 * TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
        ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
  rw [derivIntervalRepresentativeL_lowerVolterraH2CLM K hK w (left_mem_Icc.2 zero_le_one),
    intervalIntegral.integral_same, add_zero]

private def upperVolterraH1Wkp (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1 :=
  upperVolterraH1CLM K hK (TauCeti.Wkp.firstOrder 1 w)

private theorem upperVolterraH1Wkp_eq (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    (upperVolterraH1Wkp K hK w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) =
      upperVolterraH1CLM K hK (TauCeti.Wkp.firstOrder 1 w) := rfl

private def upperVolterraH2Deriv (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    Lp (ℝ →L[ℝ] ℝ) 2 volIoo :=
  let hKxx : ContDiff ℝ ∞ (Function.uncurry (pderivXX K)) := by
    change ContDiff ℝ ∞ (Function.uncurry (pderivX (pderivX K)))
    exact contDiff_pderivX (contDiff_pderivX hK)
  let T_diag := diagMulCLM (fun x ↦ K x x)
    (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
  let T_mix := -(diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x)
      ((((contDiff_pderivX hK).continuous.const_mul 2).add (contDiff_pderivY hK).continuous).comp
        (continuous_id.prodMk continuous_id)).continuousOn) +
    upperVolterraCLM (pderivXX K) hKxx.continuous
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  smulOne.compLpL 2 volIoo
    (-(T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))) + T_mix (TauCeti.Wkp.value 2 w))

private theorem upperVolterraH2_weak (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (TauCeti.Wkp.iteratedGradient 0 (upperVolterraH1Wkp K hK w))
      (upperVolterraH2Deriv K hK w) := by
  let T_diag := diagMulCLM (fun x ↦ K x x) (continuousOn_diag hK)
  let D_mix := diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x) (continuousOn_mixDiag hK)
  let V_xx := upperVolterraCLM (pderivXX K) (contDiff_pderivXX hK).continuous
  let T_mix := -D_mix + V_xx
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let D_scalar :=
    -(T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))) + T_mix (TauCeti.Wkp.value 2 w)
  rw [TauCeti.Wkp.iteratedGradient_zero, upperVolterraH1Wkp_eq]
  let wRep : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
      (projIcc 0 1 zero_le_one y)
  let wDerivRep : ℝ → ℝ := fun y ↦
    TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w (projIcc 0 1 zero_le_one y)
  have hwRep_cont : Continuous wRep :=
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 w)).continuous.comp continuous_projIcc
  have hwDerivRep_cont : Continuous wDerivRep :=
    (TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w).continuous.comp continuous_projIcc
  have hwRep_ae : wRep =ᵐ[volIoo] (TauCeti.Wkp.value 2 w : ℝ → ℝ) := by
    rw [← TauCeti.Wkp.value_firstOrder 1 w]
    exact (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 w)).symm
  have hwDerivRep_ae : wDerivRep =ᵐ[volIoo]
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) : ℝ → ℝ) := by
    rw [TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero]
    exact (TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one w).symm
  let g₁ : ℝ → ℝ := fun x ↦ -(K x x * wRep x) + ∫ y in x..1, pderivX K x y * wRep y
  let g₂ : ℝ → ℝ := fun x ↦
    -(K x x * wDerivRep x) - (2 * pderivX K x x + pderivY K x x) * wRep x +
      ∫ y in x..1, pderivXX K x y * wRep y
  have hg₁_cont : Continuous g₁ :=
    ((hK.continuous.comp (continuous_id.prodMk continuous_id)).mul hwRep_cont).neg.add
      (continuous_upperVolterra_of_continuous (pderivX K) (contDiff_pderivX hK).continuous
        hwRep_cont)
  have hg₂_cont : Continuous g₂ :=
    ((((hK.continuous.comp (continuous_id.prodMk continuous_id)).mul hwDerivRep_cont).neg).sub
      (((((contDiff_pderivX hK).continuous.const_mul 2).add
        (contDiff_pderivY hK).continuous).comp (continuous_id.prodMk continuous_id)).mul
        hwRep_cont)).add
      (continuous_upperVolterra_of_continuous (pderivXX K) (contDiff_pderivXX hK).continuous
        hwRep_cont)
  have hg₁_ae : g₁ =ᵐ[volIoo]
      (TauCeti.W1p.gradient (upperVolterraH1CLM K hK (TauCeti.Wkp.firstOrder 1 w)) : ℝ → ℝ) := by
    filter_upwards [gradient_upperVolterraH1CLM_ae K hK (TauCeti.Wkp.firstOrder 1 w),
      hwRep_ae, ae_restrict_mem measurableSet_Ioo] with x hgrad hxw hxI
    rw [hgrad, TauCeti.Wkp.value_firstOrder 1 w, ← hxw]; dsimp [g₁]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo hwRep_ae, volume.ae_ne 1] with y hy hy1 hyI
    rw [uIoc_of_le hxI.2.le] at hyI
    rw [hy ⟨hxI.1.trans hyI.1, lt_of_le_of_ne hyI.2 hy1⟩]
  have hg₂_ae : g₂ =ᵐ[volIoo] (D_scalar : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_add
        (-(T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))))
        (T_mix (TauCeti.Wkp.value 2 w)),
      Lp.coeFn_neg (T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))),
      coeFn_diagMulCLM (fun x ↦ K x x) (continuousOn_diag hK)
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)),
      Lp.coeFn_add (-(D_mix (TauCeti.Wkp.value 2 w))) (V_xx (TauCeti.Wkp.value 2 w)),
      Lp.coeFn_neg (D_mix (TauCeti.Wkp.value 2 w)),
      coeFn_diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x) (continuousOn_mixDiag hK)
        (TauCeti.Wkp.value 2 w),
      coeFn_upperVolterraCLM (contDiff_pderivXX hK).continuous (TauCeti.Wkp.value 2 w),
      hwRep_ae, hwDerivRep_ae, ae_restrict_mem measurableSet_Ioo]
      with x hadd1 hneg1 hdiag1 hadd2 hneg2 hdiag2 hvolt hxw hxw' hxI
    dsimp only [D_scalar, T_diag, T_mix, D_mix, V_xx] at *
    rw [hadd1, Pi.add_apply, hneg1, Pi.neg_apply, hdiag1, add_apply, neg_apply, hadd2,
      Pi.add_apply, hneg2, Pi.neg_apply, hdiag2, hvolt]
    dsimp [g₂]; rw [← hxw, ← hxw']
    have hint : ∫ y in x..1, pderivXX K x y * wRep y =
        ∫ y in x..1, pderivXX K x y * (TauCeti.Wkp.value 2 w : ℝ → ℝ) y := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_imp_Ioo hwRep_ae, volume.ae_ne 1] with y hy hy1 hyI
      rw [uIoc_of_le hxI.2.le] at hyI
      rw [hy ⟨hxI.1.trans hyI.1, lt_of_le_of_ne hyI.2 hy1⟩]
    rw [hint]; ring
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g₁ (g₂ x) x := fun x hx ↦ by
    have hwRep_der : HasDerivAt wRep (wDerivRep x) x := by
      simpa [wRep, wDerivRep, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)] using
        TauCeti.Wkp.hasDerivAt_intervalRepresentativeL zero_lt_one w hx
    have h1 : HasDerivAt (fun s ↦ -(K s s * wRep s))
        (-((pderivX K x x + pderivY K x x) * wRep x + K x x * wDerivRep x)) x :=
      ((hasDerivAt_diag_kernel hK x).mul hwRep_der).neg
    have h2 : HasDerivAt (fun s ↦ ∫ y in s..1, pderivX K s y * wRep y)
        (-(pderivX K x x * wRep x) + ∫ y in x..1, pderivXX K x y * wRep y) x := by
      simpa [pderivXX_def, pderivX_def] using
        hasDerivAt_upperVolterra_fun (contDiff_pderivX hK) hwRep_cont x
    exact (h1.add h2).congr_deriv (by dsimp [g₂]; ring)
  have hD_ae : (upperVolterraH2Deriv K hK w : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[volIoo]
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g₂ x) := by
    change (smulOne.compLpL 2 volIoo D_scalar : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[volIoo] _
    filter_upwards [smulOne.coeFn_compLpL (μ := volIoo) (p := 2) D_scalar, hg₂_ae]
      with x hx1 hx2
    rw [hx1, ← hx2]; rfl
  refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hsmul := (hasWeakLineDerivOn_Ioo_of_hasDerivAt hg₁_cont hg₂_cont hd).smul_direction v
  simp only [smul_eq_mul, mul_one] at hsmul
  refine (hsmul.congr_ae hg₁_ae).congr_ae_deriv ?_
  filter_upwards [hD_ae] with x hx
  rw [hx]
  simp [Pi.smul_apply, smul_eq_mul]

/-- Upper Volterra bounded linear operator on $H^2(0, 1)$, sending
$w \mapsto (x \mapsto \int_x^1 K(x, y)\,w(y)\,dy)$. -/
def upperVolterraH2CLM (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K)) :
    TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 →L[ℝ]
      TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        TauCeti.Wkp.mk 0 (upperVolterraH1Wkp K hK w)
          (upperVolterraH2Deriv K hK w) (upperVolterraH2_weak K hK w)
      map_add' := fun u v ↦ by
        apply TauCeti.Wkp.ext 2
        conv_lhs =>
          rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one, upperVolterraH1Wkp_eq,
            value_upperVolterraH1CLM, TauCeti.Wkp.value_firstOrder 1,
            ← TauCeti.Wkp.valueL_apply 2, map_add, TauCeti.Wkp.valueL_apply 2,
            TauCeti.Wkp.valueL_apply 2, map_add]
        conv_rhs =>
          rw [← TauCeti.Wkp.valueL_apply 2, map_add, TauCeti.Wkp.valueL_apply 2,
            TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.value_mk, TauCeti.Wkp.value_mk,
            TauCeti.Wkp.value_one, TauCeti.Wkp.value_one, upperVolterraH1Wkp_eq,
            upperVolterraH1Wkp_eq, value_upperVolterraH1CLM, value_upperVolterraH1CLM,
            TauCeti.Wkp.value_firstOrder 1, TauCeti.Wkp.value_firstOrder 1]
      map_smul' := fun r u ↦ by
        apply TauCeti.Wkp.ext 2
        rw [RingHom.id_apply]
        conv_lhs =>
          rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one, upperVolterraH1Wkp_eq,
            value_upperVolterraH1CLM, TauCeti.Wkp.value_firstOrder 1,
            ← TauCeti.Wkp.valueL_apply 2, map_smul, TauCeti.Wkp.valueL_apply 2, map_smul]
        conv_rhs =>
          rw [← TauCeti.Wkp.valueL_apply 2, map_smul, TauCeti.Wkp.valueL_apply 2,
            TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one, upperVolterraH1Wkp_eq,
            value_upperVolterraH1CLM, TauCeti.Wkp.value_firstOrder 1] }
    (‖upperVolterraH1CLM K hK‖ +
      ‖(ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).compLpL 2 volIoo‖ *
        (‖diagMulCLM (fun x ↦ K x x)
            (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn‖ +
          ‖-(diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x)
              ((((contDiff_pderivX hK).continuous.const_mul 2).add
                (contDiff_pderivY hK).continuous).comp
                (continuous_id.prodMk continuous_id)).continuousOn) +
            upperVolterraCLM (pderivXX K)
              (contDiff_pderivX (contDiff_pderivX hK)).continuous‖))
    fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let hKxx : ContDiff ℝ ∞ (Function.uncurry (pderivXX K)) := by
        change ContDiff ℝ ∞ (Function.uncurry (pderivX (pderivX K)))
        exact contDiff_pderivX (contDiff_pderivX hK)
      let T_diag := diagMulCLM (fun x ↦ K x x)
        (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
      let T_mix := -(diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x)
          ((((contDiff_pderivX hK).continuous.const_mul 2).add
            (contDiff_pderivY hK).continuous).comp
            (continuous_id.prodMk continuous_id)).continuousOn) +
        upperVolterraCLM (pderivXX K) hKxx.continuous
      let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
      have hfo : TauCeti.Wkp.firstOrder 1 w = TauCeti.Wkp.lowerOrder 1 w := by
        rw [TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero]
      have h1 : ‖upperVolterraH1Wkp K hK w‖ ≤ ‖upperVolterraH1CLM K hK‖ * ‖w‖ := by
        change ‖upperVolterraH1CLM K hK (TauCeti.Wkp.firstOrder 1 w)‖ ≤ _
        rw [hfo]
        exact ((upperVolterraH1CLM K hK).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_lowerOrder_le 1 w) (norm_nonneg _))
      have hDs : ‖-(T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))) +
            T_mix (TauCeti.Wkp.value 2 w)‖ ≤ (‖T_diag‖ + ‖T_mix‖) * ‖w‖ := by
        have hgrad : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)‖ ≤ ‖w‖ := by
          rw [hfo]
          exact (TauCeti.W1p.norm_gradient_le _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 w)
        have ha : ‖-(T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)))‖ ≤
            ‖T_diag‖ * ‖w‖ := by
          rw [norm_neg]
          exact (T_diag.le_opNorm _).trans (mul_le_mul_of_nonneg_left hgrad (norm_nonneg _))
        have hb : ‖T_mix (TauCeti.Wkp.value 2 w)‖ ≤ ‖T_mix‖ * ‖w‖ :=
          (T_mix.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_value_le 2 w) (norm_nonneg _))
        calc ‖-(T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))) +
                T_mix (TauCeti.Wkp.value 2 w)‖
            ≤ ‖-(T_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)))‖ +
                ‖T_mix (TauCeti.Wkp.value 2 w)‖ := norm_add_le _ _
          _ ≤ ‖T_diag‖ * ‖w‖ + ‖T_mix‖ * ‖w‖ := add_le_add ha hb
          _ = (‖T_diag‖ + ‖T_mix‖) * ‖w‖ := by ring
      have h2 : ‖upperVolterraH2Deriv K hK w‖ ≤
          (‖smulOne.compLpL 2 volIoo‖ * (‖T_diag‖ + ‖T_mix‖)) * ‖w‖ := by
        change ‖smulOne.compLpL 2 volIoo _‖ ≤ _
        exact ((smulOne.compLpL 2 volIoo).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_left hDs (norm_nonneg _)).trans_eq (by ring))
      refine (TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1
        (TauCeti.Wkp.mk 0 (upperVolterraH1Wkp K hK w) (upperVolterraH2Deriv K hK w)
          (upperVolterraH2_weak K hK w))).trans ?_
      rw [TauCeti.Wkp.lowerOrder_mk, TauCeti.Wkp.iteratedGradient_mk]
      linarith

/-- Lower-order first-derivative compatibility of `upperVolterraH2CLM`. -/
theorem firstOrder_upperVolterraH2CLM (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    TauCeti.Wkp.firstOrder 1 (upperVolterraH2CLM K hK w) =
      upperVolterraH1CLM K hK (TauCeti.Wkp.firstOrder 1 w) := by
  rw [TauCeti.Wkp.firstOrder_succ]
  dsimp only [upperVolterraH2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.Wkp.lowerOrder_mk 0 _ _ _, upperVolterraH1Wkp_eq]
  exact TauCeti.Wkp.firstOrder_zero _

/-- Value compatibility of `upperVolterraH2CLM`. -/
theorem value_upperVolterraH2CLM (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    TauCeti.Wkp.value 2 (upperVolterraH2CLM K hK w) =
      upperVolterraCLM K hK.continuous (TauCeti.Wkp.value 2 w) := by
  rw [← TauCeti.Wkp.value_firstOrder 1, firstOrder_upperVolterraH2CLM,
    value_upperVolterraH1CLM, TauCeti.Wkp.value_firstOrder 1]

/-- Second-derivative compatibility of `upperVolterraH2CLM`. -/
theorem iteratedGradient_upperVolterraH2CLM_ae (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (upperVolterraH2CLM K hK w) x 1) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ -(K x x * TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) x) -
        (2 * pderivX K x x + pderivY K x x) * TauCeti.Wkp.value 2 w x +
        ∫ y in x..1, pderivXX K x y * TauCeti.Wkp.value 2 w y := by
  let D_diag := diagMulCLM (fun x ↦ K x x) (continuousOn_diag hK)
  let D_mix := diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x) (continuousOn_mixDiag hK)
  let V_xx := upperVolterraCLM (pderivXX K) (contDiff_pderivXX hK).continuous
  dsimp only [upperVolterraH2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.Wkp.iteratedGradient_mk]
  dsimp only [upperVolterraH2Deriv]
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  filter_upwards [smulOne.coeFn_compLpL (μ := volIoo) (p := 2) _,
    Lp.coeFn_add (-(D_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))))
      ((-D_mix + V_xx) (TauCeti.Wkp.value 2 w)),
    Lp.coeFn_neg (D_diag (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))),
    coeFn_diagMulCLM (fun x ↦ K x x) (continuousOn_diag hK)
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)),
    Lp.coeFn_add (-(D_mix (TauCeti.Wkp.value 2 w))) (V_xx (TauCeti.Wkp.value 2 w)),
    Lp.coeFn_neg (D_mix (TauCeti.Wkp.value 2 w)),
    coeFn_diagMulCLM (fun x ↦ 2 * pderivX K x x + pderivY K x x) (continuousOn_mixDiag hK)
      (TauCeti.Wkp.value 2 w),
    coeFn_upperVolterraCLM (contDiff_pderivXX hK).continuous (TauCeti.Wkp.value 2 w)]
    with x hsmul hadd1 hneg1 hdiag1 hadd2 hneg2 hdiag2 hvolt
  rw [hsmul]; dsimp only [smulOne]
  rw [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
  change (1 : ℝ) • _ = _
  rw [one_smul]
  dsimp only [D_diag, D_mix, V_xx] at hadd1 hneg1 hdiag1 hadd2 hneg2 hdiag2 hvolt ⊢
  rw [hadd1, Pi.add_apply, hneg1, Pi.neg_apply, hdiag1, add_apply,
    neg_apply, hadd2, Pi.add_apply, hneg2, Pi.neg_apply, hdiag2, hvolt]
  ring

/-- Pointwise first-derivative formula for `upperVolterraH2CLM K hK w` on `[0, 1]`. -/
theorem derivIntervalRepresentativeL_upperVolterraH2CLM (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one (upperVolterraH2CLM K hK w) ⟨x, hx⟩ =
      -(K x x * TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
          ⟨x, hx⟩) +
        ∫ y in x..1, pderivX K x y *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
            (projIcc 0 1 zero_le_one y) := by
  let wRep : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
      (projIcc 0 1 zero_le_one y)
  have hwRep_cont : Continuous wRep :=
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 w)).continuous.comp continuous_projIcc
  let g' : ℝ → ℝ := fun s ↦ -(K s s * wRep s) + ∫ y in s..1, pderivX K s y * wRep y
  have hg'_cont : ContinuousOn g' (Icc 0 1) :=
    (((hK.continuous.comp (continuous_id.prodMk continuous_id)).mul hwRep_cont).neg.add
      (continuous_upperVolterra_of_continuous (pderivX K) (contDiff_pderivX hK).continuous
        hwRep_cont)).continuousOn
  have hae : (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 1 2
      (upperVolterraH2CLM K hK w)) : ℝ → ℝ) =ᵐ[volIoo] g' := by
    rw [TauCeti.Wkp.value_derivW1pL, ← TauCeti.Wkp.firstOrder_zero (TauCeti.Wkp.lowerOrder 1 _),
      ← TauCeti.Wkp.firstOrder_succ, firstOrder_upperVolterraH2CLM]
    filter_upwards [gradient_upperVolterraH1CLM_ae K hK (TauCeti.Wkp.firstOrder 1 w),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w),
      ae_restrict_mem measurableSet_Ioo] with s hs hsw hsI
    rw [hs, hsw]
    dsimp [g']; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 w)), volume.ae_ne 1] with y hy hy1 hyI
    rw [uIoc_of_le hsI.2.le] at hyI
    rw [hy ⟨hsI.1.trans hyI.1, lt_of_le_of_ne hyI.2 hy1⟩]
  rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
  simpa [g', wRep, projIcc_of_mem zero_le_one hx] using
    TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
      (TauCeti.Wkp.derivW1pL 0 1 2 (upperVolterraH2CLM K hK w)) hg'_cont hae hx

/-- Boundary derivative of `upperVolterraH2CLM K hK w` at $x = 1$:
$(K w)_x(1) = -K(1, 1)\,w(1)$. -/
theorem derivIntervalRepresentativeL_upperVolterraH2CLM_one (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one (upperVolterraH2CLM K hK w)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ =
      -(K 1 1 * TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w)
        ⟨1, right_mem_Icc.2 zero_le_one⟩) := by
  rw [derivIntervalRepresentativeL_upperVolterraH2CLM K hK w (right_mem_Icc.2 zero_le_one),
    intervalIntegral.integral_same, add_zero]

/-- Forward/inverse backstepping continuous linear equivalence on $H^2(0, 1)$. -/
@[expose]
def backsteppingEquivH2 (c : ℝ) :
    TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 ≃L[ℝ]
      TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 where
  toLinearEquiv :=
    { toFun := fun w ↦ w - lowerVolterraH2CLM (kernelKa c) (contDiff_kernelKa c) w
      map_add' := fun u v ↦ by rw [map_add]; abel
      map_smul' := fun r u ↦ by rw [map_smul, RingHom.id_apply, smul_sub]
      invFun := fun w ↦ w + lowerVolterraH2CLM (kernelLa c) (contDiff_kernelLa c) w
      left_inv := fun w ↦ by
        apply TauCeti.Wkp.ext 2; dsimp only
        have h1 : TauCeti.Wkp.value 2
              (w - lowerVolterraH2CLM (kernelKa c) (contDiff_kernelKa c) w) =
            TauCeti.Wkp.value 2 w -
              lowerVolterraCLM (kernelKa c) (contDiff_kernelKa c).continuous
                (TauCeti.Wkp.value 2 w) := by
          rw [← TauCeti.Wkp.valueL_apply 2, map_sub, TauCeti.Wkp.valueL_apply 2,
            TauCeti.Wkp.valueL_apply 2, value_lowerVolterraH2CLM]
        rw [← TauCeti.Wkp.valueL_apply 2, map_add, map_sub, TauCeti.Wkp.valueL_apply 2,
          TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.valueL_apply 2, value_lowerVolterraH2CLM,
          value_lowerVolterraH2CLM, h1]
        exact (backsteppingEquivL2 c).left_inv (TauCeti.Wkp.value 2 w)
      right_inv := fun w ↦ by
        apply TauCeti.Wkp.ext 2; dsimp only
        have h1 : TauCeti.Wkp.value 2
              (w + lowerVolterraH2CLM (kernelLa c) (contDiff_kernelLa c) w) =
            TauCeti.Wkp.value 2 w +
              lowerVolterraCLM (kernelLa c) (contDiff_kernelLa c).continuous
                (TauCeti.Wkp.value 2 w) := by
          rw [← TauCeti.Wkp.valueL_apply 2, map_add, TauCeti.Wkp.valueL_apply 2,
            TauCeti.Wkp.valueL_apply 2, value_lowerVolterraH2CLM]
        rw [← TauCeti.Wkp.valueL_apply 2, map_sub, map_add, TauCeti.Wkp.valueL_apply 2,
          TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.valueL_apply 2, value_lowerVolterraH2CLM,
          value_lowerVolterraH2CLM, h1]
        exact (backsteppingEquivL2 c).right_inv (TauCeti.Wkp.value 2 w) }
  continuous_toFun :=
    (ContinuousLinearMap.id ℝ (TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) -
      lowerVolterraH2CLM (kernelKa c) (contDiff_kernelKa c)).continuous
  continuous_invFun :=
    (ContinuousLinearMap.id ℝ (TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) +
      lowerVolterraH2CLM (kernelLa c) (contDiff_kernelLa c)).continuous

/-- Observer backstepping continuous linear equivalence on $H^2(0, 1)$. -/
@[expose]
def observerBacksteppingEquivH2 (c : ℝ) :
    TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 ≃L[ℝ]
      TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 where
  toLinearEquiv :=
    { toFun := fun w ↦ w - upperVolterraH2CLM (kernelKb c) (contDiff_kernelKb c) w
      map_add' := fun u v ↦ by rw [map_add]; abel
      map_smul' := fun r u ↦ by rw [map_smul, RingHom.id_apply, smul_sub]
      invFun := fun w ↦ w + upperVolterraH2CLM (kernelLb c) (contDiff_kernelLb c) w
      left_inv := fun w ↦ by
        apply TauCeti.Wkp.ext 2; dsimp only
        have h1 : TauCeti.Wkp.value 2
              (w - upperVolterraH2CLM (kernelKb c) (contDiff_kernelKb c) w) =
            TauCeti.Wkp.value 2 w -
              upperVolterraCLM (kernelKb c) (contDiff_kernelKb c).continuous
                (TauCeti.Wkp.value 2 w) := by
          rw [← TauCeti.Wkp.valueL_apply 2, map_sub, TauCeti.Wkp.valueL_apply 2,
            TauCeti.Wkp.valueL_apply 2, value_upperVolterraH2CLM]
        rw [← TauCeti.Wkp.valueL_apply 2, map_add, map_sub, TauCeti.Wkp.valueL_apply 2,
          TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.valueL_apply 2, value_upperVolterraH2CLM,
          value_upperVolterraH2CLM, h1]
        exact (observerBacksteppingEquivL2 c).left_inv (TauCeti.Wkp.value 2 w)
      right_inv := fun w ↦ by
        apply TauCeti.Wkp.ext 2; dsimp only
        have h1 : TauCeti.Wkp.value 2
              (w + upperVolterraH2CLM (kernelLb c) (contDiff_kernelLb c) w) =
            TauCeti.Wkp.value 2 w +
              upperVolterraCLM (kernelLb c) (contDiff_kernelLb c).continuous
                (TauCeti.Wkp.value 2 w) := by
          rw [← TauCeti.Wkp.valueL_apply 2, map_add, TauCeti.Wkp.valueL_apply 2,
            TauCeti.Wkp.valueL_apply 2, value_upperVolterraH2CLM]
        rw [← TauCeti.Wkp.valueL_apply 2, map_sub, map_add, TauCeti.Wkp.valueL_apply 2,
          TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.valueL_apply 2, value_upperVolterraH2CLM,
          value_upperVolterraH2CLM, h1]
        exact (observerBacksteppingEquivL2 c).right_inv (TauCeti.Wkp.value 2 w) }
  continuous_toFun :=
    (ContinuousLinearMap.id ℝ (TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) -
      upperVolterraH2CLM (kernelKb c) (contDiff_kernelKb c)).continuous
  continuous_invFun :=
    (ContinuousLinearMap.id ℝ (TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) +
      upperVolterraH2CLM (kernelLb c) (contDiff_kernelLb c)).continuous

theorem backsteppingEquivH2_apply (c : ℝ)
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    backsteppingEquivH2 c w = w - lowerVolterraH2CLM (kernelKa c) (contDiff_kernelKa c) w := rfl

theorem backsteppingEquivH2_symm_apply (c : ℝ)
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    (backsteppingEquivH2 c).symm w =
      w + lowerVolterraH2CLM (kernelLa c) (contDiff_kernelLa c) w := rfl

theorem observerBacksteppingEquivH2_apply (c : ℝ)
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    observerBacksteppingEquivH2 c w =
      w - upperVolterraH2CLM (kernelKb c) (contDiff_kernelKb c) w := rfl

theorem observerBacksteppingEquivH2_symm_apply (c : ℝ)
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    (observerBacksteppingEquivH2 c).symm w =
      w + upperVolterraH2CLM (kernelLb c) (contDiff_kernelLb c) w := rfl

end H2Volterra

end Papers.arxiv_2309_00093

end
